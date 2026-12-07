/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyn Kuketayev, "Connecting Riemannian
   Geometry and Statistical Inference for Correlation Matrices", arXiv:2608.27209,
   https://arxiv.org/abs/2608.27209v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27209.HorizontalWishartChiSquared
public import PaperLib.Geometry.Riemannian.QuotientAffineTaylor
public import PaperLib.Probability.FunctionalLimit.ContinuousMapping

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Asymptotic Distribution of Squared Quotient-Affine Geodesic Distance (Corollary 1)

This module under standard Lean axioms completes the formalization of Section 4 of
Argyn Kuketayev, *"Connecting Riemannian Geometry and Statistical Inference for Correlation
Matrices"*, `arXiv:2608.27209v1` (`paper.tex`, lines 252–289):

* **Two-sample joint CLT**:
  `Papers.arxiv_2608_27209.tendstoInDistribution_twoSampleContrast` establishes the joint
  delta-method central limit theorem `√a_n (R₁ - R₂) →ᵈ DΦ(C)(Z)` with
  `Z ~ multivariateGaussian 0 (wishartCovMatrix C)` under independent Gaussian sampling with common
  correlation matrix `C ∈ Cor_+(p)` and `n₁/(n₁ + n₂) → η ∈ (0, 1)`.
* **Corollary 1 (`paper.tex:277-281`)**:
  `Papers.arxiv_2608_27209.tendstoInDistribution_neff_mul_quotientAffineDist_sq` and its
  general Gaussian location-scale
  (`tendstoInDistribution_neff_mul_quotientAffineDist_sq_locationScale`),
  equal-sample (`n₁ = n₂ = n`, `tendstoInDistribution_equalSample_mul_quotientAffineDist_sq`),
  and bivariate (`p = 2`, `d = 1`, `tendstoInDistribution_neff_mul_bivariate_fisherZ_sq`)
  specializations prove `n_eff · d_Q(R₁, R₂)² →ᵈ 4 χ²_d` with `d = p(p - 1)/2`, discharging
  almost-sure positive definiteness of `sampleCorrMatrix` for `n_r > p` directly from Gaussian
  sampling (`ae_posDef_sampleCorrMatrix`).
* **Joint non-vacuity witness**:
  `Papers.arxiv_2608_27209.witness_corollary1_bivariate` instantiates all joint hypotheses of
  `tendstoInDistribution_twoSampleContrast`, `tendstoInDistribution_neff_mul_quotientAffineDist_sq`,
  and `tendstoInDistribution_neff_mul_bivariate_fisherZ_sq` on a genuine probability space for
  `Fin 2`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_27209

/-! ### 1. Independent Characteristic-Function Sum & Wishart Combination Helpers -/

section Helpers

variable {J n Ω : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Sum of two independent real-valued sequences converging in distribution converges in
distribution to the sum of independent copies of their weak limits. -/
lemma tendstoInDistribution_sum_indep_real
    {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    {μA : Measure ΩA} {μB : Measure ΩB}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    {l : Filter J} [l.IsCountablyGenerated]
    {A B : J → Ω → ℝ} {A₀ : ΩA → ℝ} {B₀ : ΩB → ℝ}
    (hA_indep : ∀ m, IndepFun (A m) (B m) P)
    (hA0_meas : Measurable A₀) (hB0_meas : Measurable B₀)
    (hA : TendstoInDistribution A l A₀ (fun _ ↦ P) μA)
    (hB : TendstoInDistribution B l B₀ (fun _ ↦ P) μB) :
    TendstoInDistribution (fun m ω ↦ A m ω + B m ω) l
      (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2) (fun _ ↦ P) (μA.prod μB) := by
  have hmeas_sum (m : J) : AEMeasurable (fun ω ↦ A m ω + B m ω) P :=
    (hA.forall_aemeasurable m).add (hB.forall_aemeasurable m)
  have hmeas_lim : AEMeasurable (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2) (μA.prod μB) :=
    ((hA0_meas.comp measurable_fst).add (hB0_meas.comp measurable_snd)).aemeasurable
  refine ⟨hmeas_sum, hmeas_lim, Filter.tendsto_iff_seq_tendsto.mpr fun s hs ↦ ?_⟩
  change Tendsto (fun k ↦ (P.map (fun ω ↦ A (s k) ω + B (s k) ω)).toProbabilityMeasure) atTop
    (𝓝 ((μA.prod μB).map (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2)).toProbabilityMeasure)
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hcf_prod : charFun ((μA.prod μB).map (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2)) t =
      charFun (μA.map A₀) t * charFun (μB.map B₀) t := by
    have hmap_eq : (μA.prod μB).map (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2) =
        ((μA.map A₀).prod (μB.map B₀)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
      rw [Measure.map_prod_map _ _ hA0_meas hB0_meas,
        Measure.map_map (by fun_prop) (hA0_meas.prodMap hB0_meas)]
      rfl
    rw [hmap_eq, charFun_map_add_prod_eq_mul]
    rfl
  have hcf_m (m : J) : charFun (P.map (fun ω ↦ A m ω + B m ω)) t =
      charFun (P.map (A m)) t * charFun (P.map (B m)) t :=
    congrFun
      ((hA_indep m).charFun_map_add_eq_mul (hA.forall_aemeasurable m) (hB.forall_aemeasurable m))
      t
  have hlimA : Tendsto (fun m ↦ charFun (P.map (A m)) t) l (𝓝 (charFun (μA.map A₀) t)) := by
    refine Filter.tendsto_iff_seq_tendsto.mpr fun r hr ↦ ?_
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hA.tendsto.comp hr) t
  have hlimB : Tendsto (fun m ↦ charFun (P.map (B m)) t) l (𝓝 (charFun (μB.map B₀) t)) := by
    refine Filter.tendsto_iff_seq_tendsto.mpr fun r hr ↦ ?_
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hB.tendsto.comp hr) t
  change Tendsto (fun k ↦ charFun (P.map (fun ω ↦ A (s k) ω + B (s k) ω)) t) atTop
    (𝓝 (charFun ((μA.prod μB).map (fun p : ΩA × ΩB ↦ A₀ p.1 + B₀ p.2)) t))
  simp_rw [hcf_m]
  rw [hcf_prod]
  exact (hlimA.comp hs).mul (hlimB.comp hs)

/-- Linear combination `√(1 - η) • Z₁ - √η • Z₂` of two independent centered Gaussian vectors with
identical covariance `wishartCovMatrix C` has law `multivariateGaussian 0 (wishartCovMatrix C)`. -/
lemma hasLaw_linearComb_two_indep_wishart (C : Matrix n n ℝ) (hC : C.PosSemidef)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (n × n)) (wishartCovMatrix C)
    HasLaw
      (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)
      (multivariateGaussian (0 : EuclideanSpace ℝ (n × n)) (wishartCovMatrix C))
      (μZ.prod μZ) := by
  intro μZ
  let γ : Measure (EuclideanSpace ℝ (n × n)) :=
    multivariateGaussian 0 (wishartCovMatrix C)
  have : IsProbabilityMeasure γ := inferInstance
  let e_lin : (EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n)) ≃ₗ[ℝ]
      EuclideanSpace ℝ ((n × n) ⊕ (n × n)) :=
    { toFun := fun q ↦ WithLp.toLp 2 (Sum.elim (fun p ↦ q.1.ofLp p) (fun p ↦ q.2.ofLp p))
      invFun := fun w ↦
        (WithLp.toLp 2 fun p ↦ w.ofLp (Sum.inl p), WithLp.toLp 2 fun p ↦ w.ofLp (Sum.inr p))
      left_inv := fun ⟨q₁, q₂⟩ ↦ by ext p <;> rfl
      right_inv := fun w ↦ by ext x; cases x <;> rfl
      map_add' := fun q₁ q₂ ↦ by ext x; cases x <;> rfl
      map_smul' := fun c q ↦ by ext x; cases x <;> rfl }
  let e : (EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n)) ≃L[ℝ]
      EuclideanSpace ℝ ((n × n) ⊕ (n × n)) :=
    e_lin.toContinuousLinearEquiv
  let S_block : Matrix ((n × n) ⊕ (n × n)) ((n × n) ⊕ (n × n)) ℝ :=
    Matrix.fromBlocks (wishartCovMatrix C) 0 0 (wishartCovMatrix C)
  have hW_psd := posSemidef_wishartCovMatrix hC
  have hS_pos : S_block.PosSemidef := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero]
      have hW_sym : (wishartCovMatrix C)ᵀ = wishartCovMatrix C := hW_psd.isHermitian.isSymm
      rw [hW_sym]
    · have hsum_eq {ι : Type _} [Fintype ι] (M : Matrix ι ι ℝ) (y : ι →₀ ℝ) :
          (y.sum fun i xi ↦ y.sum fun j xj ↦ star xi * M i j * xj) =
            ∑ i, ∑ j, star (y i) * M i j * y j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        congr 1
        ext i
        exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      let x₁ : n × n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun p ↦ x (Sum.inl p)
      let x₂ : n × n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun p ↦ x (Sum.inr p)
      have h1 := hW_psd.2 x₁
      have h2 := hW_psd.2 x₂
      rw [hsum_eq (wishartCovMatrix (n := n) C) x₁] at h1
      rw [hsum_eq (wishartCovMatrix (n := n) C) x₂] at h2
      rw [hsum_eq S_block x]
      simp only [S_block, x₁, x₂, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at h1 h2 ⊢
      exact add_nonneg h1 h2
  have he_map : (γ.prod γ).map e = multivariateGaussian 0 S_block := by
    have : IsProbabilityMeasure ((γ.prod γ).map e) :=
      ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    let t₁ : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 fun p ↦ t.ofLp (Sum.inl p)
    let t₂ : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 fun p ↦ t.ofLp (Sum.inr p)
    have hinner_split (q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n)) :
        ⟪(e q : EuclideanSpace ℝ ((n × n) ⊕ (n × n))), t⟫ = ⟪q.1, t₁⟫ + ⟪q.2, t₂⟫ := by
      simp only [e, e_lin, t₁, t₂, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
    have hcf_lhs : charFun ((γ.prod γ).map e) t = charFun γ t₁ * charFun γ t₂ := by
      simp only [charFun_apply]
      rw [integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
      simp_rw [hinner_split, Complex.ofReal_add, add_mul, Complex.exp_add]
      exact integral_prod_mul
        (fun x : EuclideanSpace ℝ (n × n) ↦ Complex.exp ((⟪x, t₁⟫ : ℂ) * Complex.I))
        (fun x : EuclideanSpace ℝ (n × n) ↦ Complex.exp ((⟪x, t₂⟫ : ℂ) * Complex.I))
    have hquad_split : t.ofLp ⬝ᵥ S_block *ᵥ t.ofLp =
        t₁.ofLp ⬝ᵥ (wishartCovMatrix C) *ᵥ t₁.ofLp +
          t₂.ofLp ⬝ᵥ (wishartCovMatrix C) *ᵥ t₂.ofLp := by
      simp only [S_block, t₁, t₂, Fintype.sum_sum_type,
        Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hcf_rhs : charFun (multivariateGaussian 0 S_block) t = charFun γ t₁ * charFun γ t₂ := by
      rw [charFun_multivariateGaussian (hS := hS_pos),
        charFun_multivariateGaussian (hS := hW_psd),
        charFun_multivariateGaussian (hS := hW_psd), hquad_split, ← Complex.exp_add]
      congr 1
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul]
      push_cast
      ring
    exact hcf_lhs.trans hcf_rhs.symm
  let L_comb : Matrix (n × n) ((n × n) ⊕ (n × n)) ℝ :=
    Matrix.of fun p x ↦ match x with
      | Sum.inl q => if p = q then Real.sqrt (1 - η) else 0
      | Sum.inr q => if p = q then -Real.sqrt η else 0
  let L_clm : EuclideanSpace ℝ ((n × n) ⊕ (n × n)) →L[ℝ] EuclideanSpace ℝ (n × n) :=
    L_comb.toEuclideanLin.toContinuousLinearMap
  have hL_cov : L_comb * S_block * L_combᵀ = wishartCovMatrix C := by
    ext p q
    simp only [L_comb, S_block, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, add_zero, zero_add]
    have hsq1 : Real.sqrt (1 - η) * Real.sqrt (1 - η) = 1 - η :=
      Real.mul_self_sqrt (sub_nonneg.mpr hη1)
    have hsq2 : (-Real.sqrt η) * (-Real.sqrt η) = η := by
      rw [neg_mul_neg, Real.mul_self_sqrt hη0]
    calc
      Real.sqrt (1 - η) * wishartCovMatrix C p q * Real.sqrt (1 - η) +
          (-Real.sqrt η) * wishartCovMatrix C p q * (-Real.sqrt η)
          = (Real.sqrt (1 - η) * Real.sqrt (1 - η) + (-Real.sqrt η) * (-Real.sqrt η)) *
              wishartCovMatrix C p q := by ring
      _ = (1 - η + η) * wishartCovMatrix C p q := by rw [hsq1, hsq2]
      _ = wishartCovMatrix C p q := by ring
  have hcomp : (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2) =
      (fun w : EuclideanSpace ℝ ((n × n) ⊕ (n × n)) ↦ L_clm w) ∘ e := by
    ext q p
    simp only [Function.comp_apply, e, e_lin, L_clm, L_comb, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hmap_aff : Measure.map L_clm (multivariateGaussian 0 S_block) =
      multivariateGaussian 0 (wishartCovMatrix C) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ((n × n) ⊕ (n × n))) hS_pos L_comb 0
    simp only [map_zero, add_zero, hL_cov] at h
    exact h
  refine ⟨by fun_prop, ?_⟩
  change (γ.prod γ).map _ = multivariateGaussian 0 (wishartCovMatrix C)
  rw [hcomp, ← Measure.map_map L_clm.measurable e.continuous.measurable, he_map, hmap_aff]

/-- Joint continuity of `Matrix.PosDefMatrix.quotientAffineDist` in both arguments. -/
lemma continuous_quotientAffineDist :
    Continuous (fun p : Matrix.PosDefMatrix n × Matrix.PosDefMatrix n ↦
      Matrix.PosDefMatrix.quotientAffineDist p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  have h1 : Matrix.PosDefMatrix.quotientAffineDist p.1 p.2 ≤
      Matrix.PosDefMatrix.quotientAffineDist p.1 q.1 +
        Matrix.PosDefMatrix.quotientAffineDist q.1 p.2 :=
    Matrix.PosDefMatrix.quotientAffineDist_triangle p.1 q.1 p.2
  have h2 : Matrix.PosDefMatrix.quotientAffineDist q.1 p.2 ≤
      Matrix.PosDefMatrix.quotientAffineDist q.1 q.2 +
        Matrix.PosDefMatrix.quotientAffineDist q.2 p.2 :=
    Matrix.PosDefMatrix.quotientAffineDist_triangle q.1 q.2 p.2
  have h3 : Matrix.PosDefMatrix.quotientAffineDist q.1 q.2 ≤
      Matrix.PosDefMatrix.quotientAffineDist q.1 p.1 +
        Matrix.PosDefMatrix.quotientAffineDist p.1 q.2 :=
    Matrix.PosDefMatrix.quotientAffineDist_triangle q.1 p.1 q.2
  have h4 : Matrix.PosDefMatrix.quotientAffineDist p.1 q.2 ≤
      Matrix.PosDefMatrix.quotientAffineDist p.1 p.2 +
        Matrix.PosDefMatrix.quotientAffineDist p.2 q.2 :=
    Matrix.PosDefMatrix.quotientAffineDist_triangle p.1 p.2 q.2
  have h5 : Matrix.PosDefMatrix.quotientAffineDist p.1 q.1 ≤ dist q.1 p.1 :=
    (Matrix.PosDefMatrix.quotientAffineDist_le_dist p.1 q.1).trans_eq (dist_comm p.1 q.1)
  have h6 : Matrix.PosDefMatrix.quotientAffineDist p.2 q.2 ≤ dist q.2 p.2 :=
    (Matrix.PosDefMatrix.quotientAffineDist_le_dist p.2 q.2).trans_eq (dist_comm p.2 q.2)
  have h7 : Matrix.PosDefMatrix.quotientAffineDist q.1 p.1 ≤ dist q.1 p.1 :=
    Matrix.PosDefMatrix.quotientAffineDist_le_dist q.1 p.1
  rw [Matrix.PosDefMatrix.quotientAffineDist_comm q.2 p.2] at h2
  rw [Real.dist_eq, abs_lt]
  have hq1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have hq2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  constructor <;> linarith

omit [Fintype n] [IsProbabilityMeasure P] in
/-- Nonnegativity of `p(p - 1)/2` over `ℝ` for every finite index type `n`. -/
lemma nonneg_half_card_mul_sub_one (n : Type*) [Fintype n] :
    0 ≤ (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2 := by
  rcases h : Fintype.card n with _ | m
  · simp
  · push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

omit [IsProbabilityMeasure P] in
/-- Almost-everywhere measurability of `quotientAffineDist (R₁ ω) (R₂ ω)` from entrywise
almost-everywhere measurability of `R₁` and `R₂`. -/
lemma aemeasurable_quotientAffineDist
    {R₁ R₂ : Ω → Matrix.PosDefMatrix n}
    (hR₁ : AEMeasurable (fun ω ↦ (R₁ ω : Matrix n n ℝ)) P)
    (hR₂ : AEMeasurable (fun ω ↦ (R₂ ω : Matrix n n ℝ)) P) :
    AEMeasurable (fun ω ↦ Matrix.PosDefMatrix.quotientAffineDist (R₁ ω) (R₂ ω)) P := by
  let emb : Matrix.PosDefMatrix n × Matrix.PosDefMatrix n → (n → n → ℝ) × (n → n → ℝ) :=
    fun p ↦ ((p.1 : Matrix n n ℝ), (p.2 : Matrix n n ℝ))
  have hemb_ind : Topology.IsInducing emb :=
    (Matrix.PosDefMatrix.isEmbedding_coe.prodMap
      Matrix.PosDefMatrix.isEmbedding_coe).isInducing
  have hmeas_borel : @Measurable (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n) ℝ
      (borel (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n)) _
      (fun p ↦ Matrix.PosDefMatrix.quotientAffineDist p.1 p.2) :=
    @measurable_generateFrom _ _ (borel (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n)) _ _
      fun U hU ↦
        MeasurableSpace.measurableSet_generateFrom
          (continuous_quotientAffineDist.isOpen_preimage U hU)
  have hmeas_comap : @Measurable (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n) ℝ
      ((borel ((n → n → ℝ) × (n → n → ℝ))).comap emb) _
      (fun p ↦ Matrix.PosDefMatrix.quotientAffineDist p.1 p.2) := by
    rwa [hemb_ind.comap_borel]
  refine NullMeasurable.aemeasurable fun U hU ↦ ?_
  obtain ⟨S, hS, hSeq⟩ := hmeas_comap hU
  have hpre : (fun ω ↦ Matrix.PosDefMatrix.quotientAffineDist (R₁ ω) (R₂ ω)) ⁻¹' U =
      (fun ω ↦ (((R₁ ω : Matrix n n ℝ) : n → n → ℝ),
        ((R₂ ω : Matrix n n ℝ) : n → n → ℝ))) ⁻¹' S := by
    ext ω
    exact (Set.ext_iff.mp hSeq (R₁ ω, R₂ ω)).symm
  rw [hpre]
  rw [← BorelSpace.measurable_eq (α := (n → n → ℝ) × (n → n → ℝ))] at hS
  have hS' : @MeasurableSet (Matrix n n ℝ × Matrix n n ℝ) Prod.instMeasurableSpace S := hS
  exact (hR₁.prodMk hR₂).nullMeasurable hS'

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- Quotient-affine geodesic distance extended by `0` outside positive-definite matrices.
Whenever `A.PosDef` and `B.PosDef`, this equals
`Matrix.PosDefMatrix.quotientAffineDist ⟨A, hA⟩ ⟨B, hB⟩`. -/
def quotientAffineDistMat (A B : Matrix n n ℝ) : ℝ :=
  by classical exact
    if h : A.PosDef ∧ B.PosDef then
      Matrix.PosDefMatrix.quotientAffineDist ⟨A, h.1⟩ ⟨B, h.2⟩
    else 0

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma quotientAffineDistMat_of_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    quotientAffineDistMat A B = Matrix.PosDefMatrix.quotientAffineDist ⟨A, hA⟩ ⟨B, hB⟩ := by
  classical
  simp [quotientAffineDistMat, hA, hB]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma measurable_quotientAffineDistMat :
    Measurable (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ quotientAffineDistMat p.1 p.2) := by
  let emb : Matrix.PosDefMatrix n × Matrix.PosDefMatrix n → (n → n → ℝ) × (n → n → ℝ) :=
    fun p ↦ ((p.1 : Matrix n n ℝ), (p.2 : Matrix n n ℝ))
  have hemb_ind : Topology.IsInducing emb :=
    (Matrix.PosDefMatrix.isEmbedding_coe.prodMap
      Matrix.PosDefMatrix.isEmbedding_coe).isInducing
  have hmeas_borel : @Measurable (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n) ℝ
      (borel (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n)) _
      (fun p ↦ Matrix.PosDefMatrix.quotientAffineDist p.1 p.2) :=
    @measurable_generateFrom _ _ (borel (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n)) _ _
      fun U hU ↦
        MeasurableSpace.measurableSet_generateFrom
          (continuous_quotientAffineDist.isOpen_preimage U hU)
  have hmeas_comap : @Measurable (Matrix.PosDefMatrix n × Matrix.PosDefMatrix n) ℝ
      ((borel ((n → n → ℝ) × (n → n → ℝ))).comap emb) _
      (fun p ↦ Matrix.PosDefMatrix.quotientAffineDist p.1 p.2) := by
    rwa [hemb_ind.comap_borel]
  let S : Set (Matrix n n ℝ × Matrix n n ℝ) :=
    {A : Matrix n n ℝ | A.PosDef} ×ˢ {B : Matrix n n ℝ | B.PosDef}
  have hS_meas : MeasurableSet S :=
    TauCeti.measurableSet_setOfPred_posDef.prod TauCeti.measurableSet_setOfPred_posDef
  intro U hU
  obtain ⟨T, hT, hTeq⟩ := hmeas_comap hU
  rw [← BorelSpace.measurable_eq (α := (n → n → ℝ) × (n → n → ℝ))] at hT
  have hT' : @MeasurableSet (Matrix n n ℝ × Matrix n n ℝ) Prod.instMeasurableSpace T := hT
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ quotientAffineDistMat p.1 p.2) ⁻¹' U =
        (T ∩ S) ∪ Sᶜ := by
      ext ⟨A, B⟩
      simp only [Set.mem_preimage]
      by_cases hp : A.PosDef ∧ B.PosDef
      · have hval : quotientAffineDistMat A B =
            Matrix.PosDefMatrix.quotientAffineDist ⟨A, hp.1⟩ ⟨B, hp.2⟩ :=
          quotientAffineDistMat_of_posDef hp.1 hp.2
        have hmem : Matrix.PosDefMatrix.quotientAffineDist ⟨A, hp.1⟩ ⟨B, hp.2⟩ ∈ U ↔
            (A, B) ∈ T :=
          (Set.ext_iff.mp hTeq (⟨A, hp.1⟩, ⟨B, hp.2⟩)).symm
        rw [hval, hmem]
        exact ⟨fun h ↦ Or.inl ⟨h, hp⟩, fun h ↦ h.elim And.left fun hc ↦ absurd hp hc⟩
      · have hval : quotientAffineDistMat A B = 0 := by
          classical
          simp [quotientAffineDistMat, hp]
        rw [hval]
        exact ⟨fun _ ↦ Or.inr hp, fun _ ↦ h0⟩
    rw [hpre]
    exact (hT'.inter hS_meas).union hS_meas.compl
  · have hpre : (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ quotientAffineDistMat p.1 p.2) ⁻¹' U =
        T ∩ S := by
      ext ⟨A, B⟩
      simp only [Set.mem_preimage]
      by_cases hp : A.PosDef ∧ B.PosDef
      · have hval : quotientAffineDistMat A B =
            Matrix.PosDefMatrix.quotientAffineDist ⟨A, hp.1⟩ ⟨B, hp.2⟩ :=
          quotientAffineDistMat_of_posDef hp.1 hp.2
        have hmem : Matrix.PosDefMatrix.quotientAffineDist ⟨A, hp.1⟩ ⟨B, hp.2⟩ ∈ U ↔
            (A, B) ∈ T :=
          (Set.ext_iff.mp hTeq (⟨A, hp.1⟩, ⟨B, hp.2⟩)).symm
        rw [hval, hmem]
        exact ⟨fun h ↦ ⟨h, hp⟩, And.left⟩
      · have hval : quotientAffineDistMat A B = 0 := by
          classical
          simp [quotientAffineDistMat, hp]
        rw [hval]
        exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h.2 hp⟩
    rw [hpre]
    exact hT'.inter hS_meas

/-- Uniform stochastic boundedness (tightness) of a sequence converging in distribution. -/
lemma exists_eventually_measureReal_norm_ge_lt
    {F Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {l : Filter J} {X : J → Ω → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ P) P') {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in l, P.real {ω | K ≤ ‖X i ω‖} < η := by
  have hnorm : TendstoInDistribution (fun i ω ↦ ‖X i ω‖) l (fun ω' ↦ ‖Z ω'‖) (fun _ ↦ P) P' :=
    hXZ.continuous_comp continuous_norm
  let μN : ProbabilityMeasure ℝ := ⟨P'.map (fun ω' ↦ ‖Z ω'‖), inferInstance⟩
  let C : ℕ → Set ℝ := fun M ↦ Set.Ici ((M : ℝ) + 1)
  have hC_anti : Antitone C := fun a b hab x (hx : ((b : ℝ) + 1) ≤ x) ↦ by
    change ((a : ℝ) + 1) ≤ x; linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_Ici, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt x; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μN : Measure ℝ) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (s := C) (fun _ ↦ isClosed_Ici.nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μN : Measure ℝ) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun i ↦ (P.map (fun ω ↦ ‖X i ω‖)) (C M)) < ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hnorm.tendsto isClosed_Ici).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hnorm.forall_aemeasurable i) measurableSet_Ici] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

/-- Slutsky's theorem for a deterministic scalar factor `c m → c₀`. -/
lemma tendstoInDistribution_const_mul_real
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.IsCountablyGenerated]
    {c : J → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    {Y : J → Ω → ℝ} {Y₀ : Ω' → ℝ}
    (hY : TendstoInDistribution Y l Y₀ (fun _ ↦ P) P') :
    TendstoInDistribution (fun m ω ↦ c m * Y m ω) l (fun z ↦ c₀ * Y₀ z) (fun _ ↦ P) P' := by
  have h0 : TendstoInDistribution (fun m ω ↦ c₀ * Y m ω) l (fun z ↦ c₀ * Y₀ z) (fun _ ↦ P) P' :=
    hY.continuous_comp (continuous_const_mul c₀)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h0
    (fun m ↦ (measurable_const_mul _).comp_aemeasurable (hY.forall_aemeasurable m)) fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK1, hK_ev⟩ := exists_eventually_measureReal_norm_ge_lt hY hη
  have hK_pos : 0 < K := by linarith
  have hc_ev : ∀ᶠ m in l, |c m - c₀| < ε / (2 * K) := by
    have hlt := (Metric.tendsto_nhds.mp hc) (ε / (2 * K)) (by positivity)
    filter_upwards [hlt] with m hm
    simpa [Real.dist_eq] using hm
  filter_upwards [hK_ev, hc_ev] with m hKm hcm
  have hsub : {ω : Ω | ε ≤ dist (c m * Y m ω) (c₀ * Y m ω)} ⊆ {ω : Ω | K ≤ ‖Y m ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.norm_eq_abs] at hω ⊢
    by_contra hlt
    push Not at hlt
    have h1 : |c m - c₀| * |Y m ω| ≤ (ε / (2 * K)) * K :=
      mul_le_mul hcm.le hlt.le (abs_nonneg _) (by positivity)
    have h2 : (ε / (2 * K)) * K = ε / 2 := by field_simp [hK_pos.ne']
    linarith
  have hle : P.real {ω : Ω | ε ≤ dist (c m * Y m ω) (c₀ * Y m ω)} ≤ P.real {ω : Ω | K ≤ ‖Y m ω‖} :=
    measureReal_mono hsub
  have hnn : 0 ≤ P.real {ω : Ω | ε ≤ dist (c m * Y m ω) (c₀ * Y m ω)} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end Helpers

/-! ### 2. Two-Sample Joint CLT and Corollary 1 -/

section CorollaryOne

variable {J n Ω : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Two-sample joint delta-method CLT**: for two independent i.i.d. sequences `X₁, X₂` from
`multivariateGaussian 0 C` (`C ∈ Cor_+(p)`) and sample sizes `n₁(m), n₂(m) → ∞` with
`n₁(m)/(n₁(m) + n₂(m)) → η ∈ (0, 1)`, the scaled two-sample difference
`√a_m • matToVec (R₁(m) - R₂(m))` converges in distribution to `DΦ(C)(√(1 - η) Z₁ - √η Z₂)`
where `(Z₁, Z₂)` are independent copies of `multivariateGaussian 0 (wishartCovMatrix C)`. -/
theorem tendstoInDistribution_twoSampleContrast
    {l : Filter J} [l.IsCountablyGenerated]
    (C : Matrix.PosDefCorrMatrix n)
    {X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep₁ : iIndepFun X₁ P) (hindep₂ : iIndepFun X₂ P)
    (hident₁ : ∀ k, HasLaw (X₁ k) (multivariateGaussian 0 C.val.val) P)
    (hident₂ : ∀ k, HasLaw (X₂ k) (multivariateGaussian 0 C.val.val) P)
    (hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P)
    {n₁ n₂ : J → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hratio : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) l (𝓝 η)) :
    let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (n × n))
      (wishartCovMatrix (C.val : Matrix n n ℝ))
    TendstoInDistribution
      (fun m ω ↦ Real.sqrt (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ)) •
        (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (sampleCorrMatrix X₂ (n₂ m) ω)))
      l
      (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
          (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2))
      (fun _ ↦ P) (μZ.prod μZ) := by
  intro μZ
  have _ := hη
  let γ : Measure (EuclideanSpace ℝ (n × n)) :=
    multivariateGaussian 0 (wishartCovMatrix (C.val : Matrix n n ℝ))
  have : IsProbabilityMeasure γ := inferInstance
  let Z_id : EuclideanSpace ℝ (n × n) → EuclideanSpace ℝ (n × n) := id
  have hZ_id : HasLaw Z_id γ γ := ⟨aemeasurable_id, Measure.map_id⟩
  have hclt₁ :=
    (tendstoInDistribution_sampleCorrMatrix_multivariateGaussian
      C hindep₁ hident₁ hZ_id).comp_tendsto hn₁
  have hclt₂ :=
    (tendstoInDistribution_sampleCorrMatrix_multivariateGaussian
      C hindep₂ hident₂ hZ_id).comp_tendsto hn₂
  have hratio₂ : Tendsto (fun m ↦ (n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) l (𝓝 (1 - η)) := by
    have hev : ∀ᶠ m in l, (n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)) =
        1 - (n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)) := by
      filter_upwards [hn₁.eventually (Filter.eventually_ge_atTop 1)] with m hm1
      have hpos : 0 < (n₁ m : ℝ) + (n₂ m : ℝ) := by positivity
      field_simp [hpos.ne']
      ring
    exact (tendsto_const_nhds.sub hratio).congr' (hev.mono fun m hm ↦ hm.symm)
  have hsqrt₁ : Tendsto (fun m ↦ Real.sqrt ((n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)))) l
      (𝓝 (Real.sqrt (1 - η))) :=
    (Real.continuous_sqrt.tendsto _).comp hratio₂
  have hsqrt₂ : Tendsto (fun m ↦ -Real.sqrt ((n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)))) l
      (𝓝 (-Real.sqrt η)) :=
    ((Real.continuous_sqrt.tendsto _).comp hratio).neg
  have hmeasR₁ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₁ (n₁ m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₁ k).aemeasurable) (n₁ m)
  have hmeasR₂ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₂ (n₂ m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₂ k).aemeasurable) (n₂ m)
  have hmeas_diff (m : J) :
      AEMeasurable (fun ω ↦ Real.sqrt (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ)) •
        (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (sampleCorrMatrix X₂ (n₂ m) ω))) P :=
    (measurable_const_smul _).comp_aemeasurable ((hmeasR₁ m).sub (hmeasR₂ m))
  have hmeas_lim :
      AEMeasurable (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
          (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)) (γ.prod γ) := by
    fun_prop
  rw [tendstoInDistribution_iff_forall_inner hmeas_diff hmeas_lim]
  intro u
  let A (m : J) (ω : Ω) : ℝ :=
    Real.sqrt ((n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) *
      ⟪Real.sqrt (n₁ m : ℝ) •
        (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (C.val : Matrix n n ℝ)), u⟫
  let B (m : J) (ω : Ω) : ℝ :=
    (-Real.sqrt ((n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)))) *
      ⟪Real.sqrt (n₂ m : ℝ) •
        (matToVec (sampleCorrMatrix X₂ (n₂ m) ω) - matToVec (C.val : Matrix n n ℝ)), u⟫
  let A₀ (z₁ : EuclideanSpace ℝ (n × n)) : ℝ :=
    Real.sqrt (1 - η) * ⟪corrNormalizeFDerivCLM (C.val : Matrix n n ℝ) z₁, u⟫
  let B₀ (z₂ : EuclideanSpace ℝ (n × n)) : ℝ :=
    (-Real.sqrt η) * ⟪corrNormalizeFDerivCLM (C.val : Matrix n n ℝ) z₂, u⟫
  have hA_dist : TendstoInDistribution A l A₀ (fun _ ↦ P) γ :=
    tendstoInDistribution_const_mul_real hsqrt₁
      ((tendstoInDistribution_iff_forall_inner hclt₁.forall_aemeasurable
        hclt₁.aemeasurable_limit).mp hclt₁ u)
  have hB_dist : TendstoInDistribution B l B₀ (fun _ ↦ P) γ :=
    tendstoInDistribution_const_mul_real hsqrt₂
      ((tendstoInDistribution_iff_forall_inner hclt₂.forall_aemeasurable
        hclt₂.aemeasurable_limit).mp hclt₂ u)
  have hAB_indep (m : J) : IndepFun (A m) (B m) P := by
    let φ₁ (m' : J) (seq : ℕ → EuclideanSpace ℝ n) : ℝ :=
      Real.sqrt ((n₂ m' : ℝ) / ((n₁ m' : ℝ) + (n₂ m' : ℝ))) *
        ⟪Real.sqrt (n₁ m' : ℝ) •
          (matToVec (sampleCorrMatrix (fun k _ ↦ seq k) (n₁ m') ()) -
            matToVec (C.val : Matrix n n ℝ)), u⟫
    let φ₂ (m' : J) (seq : ℕ → EuclideanSpace ℝ n) : ℝ :=
      (-Real.sqrt ((n₁ m' : ℝ) / ((n₁ m' : ℝ) + (n₂ m' : ℝ)))) *
        ⟪Real.sqrt (n₂ m' : ℝ) •
          (matToVec (sampleCorrMatrix (fun k _ ↦ seq k) (n₂ m') ()) -
            matToVec (C.val : Matrix n n ℝ)), u⟫
    have hφ_meas (N : ℕ) (c : ℝ) : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦
        c * ⟪Real.sqrt (N : ℝ) •
          (matToVec (sampleCorrMatrix (fun k _ ↦ seq k) N ()) -
            matToVec (C.val : Matrix n n ℝ)), u⟫) := by
      refine measurable_const.mul ((continuous_id.inner continuous_const).measurable.comp
        ((measurable_const_smul _).comp (((WithLp.measurable_toLp 2 _).comp
          (measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_)).sub measurable_const)))
      simp only [sampleCorrMatrix_apply, corrNormalize_apply]
      have hentry (a b : n) : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦
          sampleCovMatrix (fun k _ ↦ seq k) N () a b) := by
        simp only [sampleCovMatrix_apply, sampleMean_apply]
        refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
        have ha : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦ (seq k).ofLp a) :=
          (EuclideanSpace.proj (𝕜 := ℝ) a).measurable.comp (measurable_pi_apply k)
        have hb : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦ (seq k).ofLp b) :=
          (EuclideanSpace.proj (𝕜 := ℝ) b).measurable.comp (measurable_pi_apply k)
        have hma : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦
            (N : ℝ)⁻¹ * ∑ k' ∈ Finset.range N, (seq k').ofLp a) :=
          measurable_const.mul (Finset.measurable_sum _ fun k' _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) a).measurable.comp (measurable_pi_apply k'))
        have hmb : Measurable (fun seq : ℕ → EuclideanSpace ℝ n ↦
            (N : ℝ)⁻¹ * ∑ k' ∈ Finset.range N, (seq k').ofLp b) :=
          measurable_const.mul (Finset.measurable_sum _ fun k' _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) b).measurable.comp (measurable_pi_apply k'))
        exact (ha.sub hma).mul (hb.sub hmb)
      exact (hentry i j).div ((Real.continuous_sqrt.measurable.comp (hentry i i)).mul
        (Real.continuous_sqrt.measurable.comp (hentry j j)))
    exact hindep_samples.comp (hφ_meas (n₁ m) _) (hφ_meas (n₂ m) _)
  have hA0_meas : Measurable A₀ :=
    measurable_const.mul ((continuous_id.inner continuous_const).measurable.comp
      (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)).continuous.measurable)
  have hB0_meas : Measurable B₀ :=
    measurable_const.mul ((continuous_id.inner continuous_const).measurable.comp
      (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)).continuous.measurable)
  have hsum_dist := tendstoInDistribution_sum_indep_real hAB_indep
    hA0_meas hB0_meas hA_dist hB_dist
  have hlim_eq : (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        A₀ q.1 + B₀ q.2) =
      fun q ↦ ⟪corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
        (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2), u⟫ := by
    ext q
    simp only [A₀, B₀, map_sub, map_smul, inner_sub_left, inner_smul_left, conj_trivial]
    ring
  rw [hlim_eq] at hsum_dist
  refine hsum_dist.congr'
    (fun m ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hmeas_diff m))
    ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [hn₁.eventually (Filter.eventually_ge_atTop 1),
    hn₂.eventually (Filter.eventually_ge_atTop 1)] with m hm1 hm2
  refine .of_forall fun ω ↦ ?_
  have hn₁_pos : 0 < (n₁ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn₂_pos : 0 < (n₂ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum_pos : 0 < (n₁ m : ℝ) + (n₂ m : ℝ) := add_pos hn₁_pos hn₂_pos
  have hrate1 : Real.sqrt (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ)) =
      Real.sqrt ((n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) * Real.sqrt (n₁ m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), twoSampleRate_def]
    congr 1
    field_simp [hsum_pos.ne']
  have hrate2 : Real.sqrt (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ)) =
      Real.sqrt ((n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) * Real.sqrt (n₂ m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), twoSampleRate_def]
    congr 1
    field_simp [hsum_pos.ne']
  have hsqrt_symm :
      Real.sqrt ((n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) * Real.sqrt (n₂ m : ℝ) =
        Real.sqrt ((n₂ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) * Real.sqrt (n₁ m : ℝ) := by
    rw [← hrate2, hrate1]
  simp only [A, B, inner_smul_left, conj_trivial, inner_sub_left]
  rw [hrate1, neg_mul,
    ← mul_assoc (Real.sqrt ((n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ)))), hsqrt_symm]
  ring

/-- **Corollary 1** (Kuketayev 2026, Section 4, `paper.tex:277-281`):
For fixed dimension `p = Fintype.card n`, under independent Gaussian sampling with common
correlation matrix `C ∈ Cor_+(p)` and sample sizes `n₁(m), n₂(m) → ∞` satisfying
`n₁(m)/(n₁(m) + n₂(m)) → η ∈ (0, 1)`, the scaled squared quotient-affine distance
`n_eff(m) · d_Q(R₁(m), R₂(m))²` converges in distribution to `4 χ²_d` with `d = p(p - 1)/2`.
Almost-sure positive definiteness of `R₁(m), R₂(m)` for `n₁(m), n₂(m) > p` is proved directly
from Gaussianity via `ae_posDef_sampleCorrMatrix`. -/
theorem tendstoInDistribution_neff_mul_quotientAffineDist_sq
    {l : Filter J} [l.IsCountablyGenerated]
    (C : Matrix.PosDefCorrMatrix n)
    {X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep₁ : iIndepFun X₁ P) (hindep₂ : iIndepFun X₂ P)
    (hident₁ : ∀ k, HasLaw (X₁ k) (multivariateGaussian 0 C.val.val) P)
    (hident₂ : ∀ k, HasLaw (X₂ k) (multivariateGaussian 0 C.val.val) P)
    (hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P)
    {n₁ n₂ : J → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hratio : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) l (𝓝 η)) :
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure
          ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (nonneg_half_card_mul_sub_one n)
    TendstoInDistribution
      (fun m ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
          (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2)
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P)
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (nonneg_half_card_mul_sub_one n)
  let γ : Measure (EuclideanSpace ℝ (n × n)) :=
    multivariateGaussian 0 (wishartCovMatrix (C.val : Matrix n n ℝ))
  have : IsProbabilityMeasure γ := inferInstance
  have hjoint := tendstoInDistribution_twoSampleContrast C hindep₁ hindep₂ hident₁ hident₂
    hindep_samples hn₁ hn₂ hη hratio
  have hvec : Continuous (vecToMat : EuclideanSpace ℝ (n × n) → Matrix n n ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous
  let g_quad : EuclideanSpace ℝ (n × n) → ℝ :=
    fun v ↦ 2 * C.val.quotientAffineMetric (vecToMat v) (vecToMat v)
  have hg_cont : Continuous g_quad := by
    simp only [g_quad, Matrix.PosDefMatrix.quotientAffineMetric_def,
      Matrix.PosDefMatrix.traceMetric_def, Matrix.PosDefMatrix.diagInvMul_def]
    refine continuous_const.mul (Continuous.sub ?_ ?_)
    · exact (((continuous_const.mul hvec).mul continuous_const).mul hvec).matrix_trace
    · refine continuous_const.mul ?_
      have hd : Continuous fun v : EuclideanSpace ℝ (n × n) ↦
          (C.val.val⁻¹ * vecToMat v).diag :=
        continuous_pi fun i ↦ (continuous_const.mul hvec).matrix_elem i i
      have hmul : Continuous fun v : EuclideanSpace ℝ (n × n) ↦
          C.val.scaleInfoMatrix⁻¹ *ᵥ (C.val.val⁻¹ * vecToMat v).diag := by
        unfold Matrix.mulVec dotProduct
        fun_prop
      exact hd.dotProduct hmul
  have hmeasR₁ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₁ (n₁ m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₁ k).aemeasurable) (n₁ m)
  have hmeasR₂ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₂ (n₂ m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₂ k).aemeasurable) (n₂ m)
  have hmeas_quad (m : J) : AEMeasurable
      (fun ω ↦ 2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
        C.val.quotientAffineMetric
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)) P := by
    have hcont_quad : Continuous (fun M : Matrix n n ℝ ↦
        2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) * C.val.quotientAffineMetric M M) := by
      simp only [Matrix.PosDefMatrix.quotientAffineMetric_def,
        Matrix.PosDefMatrix.traceMetric_def, Matrix.PosDefMatrix.diagInvMul_def]
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact (((continuous_const.mul continuous_id).mul continuous_const).mul
          continuous_id).matrix_trace
      · refine continuous_const.mul ?_
        have hd : Continuous fun M : Matrix n n ℝ ↦ (C.val.val⁻¹ * M).diag :=
          continuous_pi fun i ↦ (continuous_const.mul continuous_id).matrix_elem i i
        have hmul : Continuous fun M : Matrix n n ℝ ↦
            C.val.scaleInfoMatrix⁻¹ *ᵥ (C.val.val⁻¹ * M).diag := by
          unfold Matrix.mulVec dotProduct
          fun_prop
        exact hd.dotProduct hmul
    exact hcont_quad.measurable.comp_aemeasurable
      (hvec.measurable.comp_aemeasurable ((hmeasR₁ m).sub (hmeasR₂ m)))
  have hquad_dist : TendstoInDistribution
      (fun m ω ↦ 2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
        C.val.quotientAffineMetric
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω))
      l
      (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        g_quad (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
          (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)))
      (fun _ ↦ P) (γ.prod γ) := by
    have hcomp := hjoint.continuous_comp hg_cont
    refine hcomp.congr' hmeas_quad ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [hn₁.eventually (Filter.eventually_ge_atTop 1),
      hn₂.eventually (Filter.eventually_ge_atTop 1)] with m hm1 hm2
    refine .of_forall fun ω ↦ ?_
    have hn₁_pos : 0 < (n₁ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hn₂_pos : 0 < (n₂ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have ha_pos : 0 < twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) := twoSampleRate_pos hn₁_pos hn₂_pos
    simp only [Function.comp_apply, g_quad, vecToMat_smul, vecToMat_sub, vecToMat_matToVec,
      Matrix.PosDefMatrix.quotientAffineMetric_def, Matrix.PosDefMatrix.traceMetric_def,
      Matrix.PosDefMatrix.diagInvMul_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.diag_smul,
      trace_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    set s := Real.sqrt (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ))
    have hsq : s * s = twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) := Real.mul_self_sqrt ha_pos.le
    set ΔR := sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω
    calc
      2 * (s * (s * (C.val.val⁻¹ * ΔR * C.val.val⁻¹ * ΔR).trace) -
          2 * (s * (s * ((C.val.val⁻¹ * ΔR).diag ⬝ᵥ
            C.val.scaleInfoMatrix⁻¹ *ᵥ (C.val.val⁻¹ * ΔR).diag))))
          = 2 * (s * s) * ((C.val.val⁻¹ * ΔR * C.val.val⁻¹ * ΔR).trace -
            2 * ((C.val.val⁻¹ * ΔR).diag ⬝ᵥ
              C.val.scaleInfoMatrix⁻¹ *ᵥ (C.val.val⁻¹ * ΔR).diag)) := by ring
      _ = 2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
            ((C.val.val⁻¹ * ΔR * C.val.val⁻¹ * ΔR).trace -
            2 * ((C.val.val⁻¹ * ΔR).diag ⬝ᵥ
              C.val.scaleInfoMatrix⁻¹ *ᵥ (C.val.val⁻¹ * ΔR).diag)) := by
          rw [hsq]
  have hlim_law : HasLaw
      (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
        g_quad (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
          (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)))
      ((TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)).map
        (fun x : ℝ ↦ 4 * x))
      (γ.prod γ) := by
    have hZ_comb := hasLaw_linearComb_two_indep_wishart (C.val : Matrix n n ℝ)
      C.val.prop.posSemidef hη.1.le hη.2.le
    have hchi := hasLaw_half_quotientAffineMetric_corrNormalizeFDeriv_wishart C hZ_comb
    have hscale : (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
          g_quad (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
            (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2))) =
        (fun x : ℝ ↦ 4 * x) ∘
          fun q ↦ (1 / 2 : ℝ) * C.val.quotientAffineMetric
            (corrNormalizeFDeriv (C.val : Matrix n n ℝ)
              (vecToMat (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)))
            (corrNormalizeFDeriv (C.val : Matrix n n ℝ)
              (vecToMat (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2))) := by
      ext q
      simp only [Function.comp_apply, g_quad, corrNormalizeFDerivCLM_apply, vecToMat_matToVec]
      ring
    rw [hscale]
    exact ⟨(measurable_const_mul 4).comp_aemeasurable hchi.aemeasurable, by
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul 4).aemeasurable
        hchi.aemeasurable, hchi.map_eq]⟩
  have hquad_to_4chi : TendstoInDistribution
      (fun m ω ↦ 2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
        C.val.quotientAffineMetric
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
          (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω))
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P)
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
    ⟨hquad_dist.forall_aemeasurable, (measurable_const_mul 4).aemeasurable, by
      have ht := hquad_dist.tendsto
      have hp1 : IsProbabilityMeasure ((γ.prod γ).map
          (fun q : EuclideanSpace ℝ (n × n) × EuclideanSpace ℝ (n × n) ↦
            g_quad (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ)
              (Real.sqrt (1 - η) • q.1 - Real.sqrt η • q.2)))) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable hquad_dist.aemeasurable_limit MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hp2 : IsProbabilityMeasure ((TauCeti.Probability.chiSquaredMeasure
          ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)).map
          (fun x : ℝ ↦ 4 * x)) :=
        ⟨by rw [Measure.map_apply (measurable_const_mul (4 : ℝ)) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have heq : (⟨_, hp1⟩ : ProbabilityMeasure ℝ) = ⟨_, hp2⟩ :=
        Subtype.ext hlim_law.map_eq
      rwa [heq] at ht⟩
  have htarget_meas (m : J) : AEMeasurable
      (fun ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
          (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2) P := by
    have hmat_meas : Measurable (fun v : EuclideanSpace ℝ (n × n) ↦ vecToMat v) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).measurable
    have hm₁ : AEMeasurable (fun ω ↦ sampleCorrMatrix X₁ (n₁ m) ω) P := by
      simpa only [Function.comp_def, vecToMat_matToVec] using
        hmat_meas.comp_aemeasurable (hmeasR₁ m)
    have hm₂ : AEMeasurable (fun ω ↦ sampleCorrMatrix X₂ (n₂ m) ω) P := by
      simpa only [Function.comp_def, vecToMat_matToVec] using
        hmat_meas.comp_aemeasurable (hmeasR₂ m)
    exact (measurable_const_mul _).comp_aemeasurable
      ((measurable_quotientAffineDistMat.comp_aemeasurable (hm₁.prodMk hm₂)).pow_const 2)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hquad_to_4chi htarget_meas fun ε hε ↦ ?_
  obtain ⟨δ, hδ, K, hK, htaylor⟩ :=
    Matrix.PosDefMatrix.exists_quotientAffineDist_sq_sub_quotientAffineMetric_le C.val
  let Z_id : EuclideanSpace ℝ (n × n) → EuclideanSpace ℝ (n × n) := id
  have hZ_id : HasLaw Z_id γ γ := ⟨aemeasurable_id, Measure.map_id⟩
  have hclt₁ :=
    (tendstoInDistribution_sampleCorrMatrix_multivariateGaussian C hindep₁ hident₁
      hZ_id).comp_tendsto hn₁
  have hclt₂ :=
    (tendstoInDistribution_sampleCorrMatrix_multivariateGaussian C hindep₂ hident₂
      hZ_id).comp_tendsto hn₂
  have hR₁_ae : ∀ᶠ m in l, ∀ᵐ ω ∂P, (sampleCorrMatrix X₁ (n₁ m) ω).PosDef := by
    filter_upwards [hn₁.eventually (Filter.eventually_gt_atTop (Fintype.card n))] with m hm
    filter_upwards [ae_posDef_sampleCorrMatrix C.val.prop hindep₁ hident₁ hm] with ω hω
    exact hω.1
  have hR₂_ae : ∀ᶠ m in l, ∀ᵐ ω ∂P, (sampleCorrMatrix X₂ (n₂ m) ω).PosDef := by
    filter_upwards [hn₂.eventually (Filter.eventually_gt_atTop (Fintype.card n))] with m hm
    filter_upwards [ae_posDef_sampleCorrMatrix C.val.prop hindep₂ hident₂ hm] with ω hω
    exact hω.1
  rw [Metric.tendsto_nhds]
  intro η_prob hη_prob
  have hcons₁ := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn₁)) hclt₁ hδ
  have hcons₂ := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn₂)) hclt₂ hδ
  obtain ⟨B₁, hB₁_ge1, hB₁_ev⟩ := exists_eventually_measureReal_norm_ge_lt hclt₁
    (by positivity : 0 < η_prob / 4)
  obtain ⟨B₂, hB₂_ge1, hB₂_ev⟩ := exists_eventually_measureReal_norm_ge_lt hclt₂
    (by positivity : 0 < η_prob / 4)
  let c_err : ℝ := ε / (4 * (K + 1))
  have hc_err : 0 < c_err := by positivity
  let M_thr : ℝ := max (B₁ ^ 3 / c_err) (B₂ ^ 3 / c_err)
  have hsqrt₁_top : Tendsto (fun m ↦ Real.sqrt (n₁ m : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn₁)
  have hsqrt₂_top : Tendsto (fun m ↦ Real.sqrt (n₂ m : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn₂)
  filter_upwards [hR₁_ae, hR₂_ae, hn₁.eventually (Filter.eventually_ge_atTop 1),
    hn₂.eventually (Filter.eventually_ge_atTop 1),
    hcons₁.eventually (gt_mem_nhds (by positivity : 0 < η_prob / 4)),
    hcons₂.eventually (gt_mem_nhds (by positivity : 0 < η_prob / 4)),
    hB₁_ev, hB₂_ev,
    hsqrt₁_top.eventually (Filter.eventually_ge_atTop M_thr),
    hsqrt₂_top.eventually (Filter.eventually_ge_atTop M_thr)] with
    m hR₁m hR₂m hm1 hm2 hc₁ hc₂ hb₁ hb₂ hs₁ hs₂
  have hn₁_pos : 0 < (n₁ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn₂_pos : 0 < (n₂ m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt₁_pos : 0 < Real.sqrt (n₁ m : ℝ) := Real.sqrt_pos.mpr hn₁_pos
  have hsqrt₂_pos : 0 < Real.sqrt (n₂ m : ℝ) := Real.sqrt_pos.mpr hn₂_pos
  have ha_le₁ : twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) ≤ (n₁ m : ℝ) := by
    rw [twoSampleRate_def, div_le_iff₀ (add_pos hn₁_pos hn₂_pos)]
    nlinarith
  have ha_le₂ : twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) ≤ (n₂ m : ℝ) := by
    rw [twoSampleRate_def, div_le_iff₀ (add_pos hn₁_pos hn₂_pos)]
    nlinarith
  have ha_nn : 0 ≤ twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) :=
    (twoSampleRate_pos hn₁_pos hn₂_pos).le
  have hnull_meas : P {ω | ¬((sampleCorrMatrix X₁ (n₁ m) ω).PosDef ∧
      (sampleCorrMatrix X₂ (n₂ m) ω).PosDef)} = 0 := by
    rw [← ae_iff]
    filter_upwards [hR₁m, hR₂m] with ω h1 h2
    exact ⟨h1, h2⟩
  have hsub_ae : {ω | ε ≤ dist
        (effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
          quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
            (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2)
        (2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
          C.val.quotientAffineMetric
            (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
            (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω))} ⊆
      ({ω | δ ≤ ‖matToVec (sampleCorrMatrix X₁ (n₁ m) ω) -
          matToVec (C.val : Matrix n n ℝ)‖} ∪
        {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₂ (n₂ m) ω) -
          matToVec (C.val : Matrix n n ℝ)‖} ∪
        {ω | B₁ ≤ ‖Real.sqrt (n₁ m : ℝ) •
          (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (C.val : Matrix n n ℝ))‖} ∪
        {ω | B₂ ≤ ‖Real.sqrt (n₂ m : ℝ) •
          (matToVec (sampleCorrMatrix X₂ (n₂ m) ω) - matToVec (C.val : Matrix n n ℝ))‖}) ∪
      {ω | ¬((sampleCorrMatrix X₁ (n₁ m) ω).PosDef ∧
        (sampleCorrMatrix X₂ (n₂ m) ω).PosDef)} := by
    intro ω hω
    by_cases hgood : (sampleCorrMatrix X₁ (n₁ m) ω).PosDef ∧
        (sampleCorrMatrix X₂ (n₂ m) ω).PosDef
    · left
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rcases hnot with ⟨⟨⟨h1δ, h2δ⟩, h1b⟩, h2b⟩
      let R₁ω : Matrix.PosDefMatrix n := ⟨sampleCorrMatrix X₁ (n₁ m) ω, hgood.1⟩
      let R₂ω : Matrix.PosDefMatrix n := ⟨sampleCorrMatrix X₂ (n₂ m) ω, hgood.2⟩
      have hf₁ : Matrix.PosDefMatrix.frobNorm
          ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ≤ δ := by
        rw [← norm_matToVec_eq_frobNorm, matToVec_sub]
        exact h1δ.le
      have hf₂ : Matrix.PosDefMatrix.frobNorm
          ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ≤ δ := by
        rw [← norm_matToVec_eq_frobNorm, matToVec_sub]
        exact h2δ.le
      have ht := htaylor R₁ω R₂ω hf₁ hf₂
      have hdist_eq : quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
          (sampleCorrMatrix X₂ (n₂ m) ω) =
          Matrix.PosDefMatrix.quotientAffineDist R₁ω R₂ω :=
        quotientAffineDistMat_of_posDef hgood.1 hgood.2
      have hdiff_eq : effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
            quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
              (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2 -
          2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
            C.val.quotientAffineMetric
              (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
              (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω) =
          (2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ)) *
            (Matrix.PosDefMatrix.quotientAffineDist R₁ω R₂ω ^ 2 -
              C.val.quotientAffineMetric
                ((R₁ω : Matrix n n ℝ) - (R₂ω : Matrix n n ℝ))
                ((R₁ω : Matrix n n ℝ) - (R₂ω : Matrix n n ℝ))) := by
        rw [effectiveSampleSize_def, hdist_eq]
        ring
      have hcub_pow₁ : (n₁ m : ℝ) * Matrix.PosDefMatrix.frobNorm
          ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 ≤ c_err := by
        have hnn : 0 ≤ Matrix.PosDefMatrix.frobNorm
            ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) :=
          Matrix.PosDefMatrix.frobNorm_nonneg _
        have hle : Real.sqrt (n₁ m : ℝ) * Matrix.PosDefMatrix.frobNorm
            ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ≤ B₁ := by
          rw [← norm_matToVec_eq_frobNorm, matToVec_sub,
            ← Real.norm_of_nonneg hsqrt₁_pos.le, ← norm_smul]
          exact h1b.le
        have hpow : (Real.sqrt (n₁ m : ℝ) * Matrix.PosDefMatrix.frobNorm
            ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ))) ^ 3 ≤ B₁ ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg hsqrt₁_pos.le hnn) hle 3
        have hB₁_le : B₁ ^ 3 ≤ Real.sqrt (n₁ m : ℝ) * c_err :=
          (div_le_iff₀ hc_err).mp ((le_max_left _ _).trans hs₁)
        set f₁ := Matrix.PosDefMatrix.frobNorm ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ))
        have hident : (Real.sqrt (n₁ m : ℝ) * f₁) ^ 3 =
            Real.sqrt (n₁ m : ℝ) * ((n₁ m : ℝ) * f₁ ^ 3) := by
          calc
            (Real.sqrt (n₁ m : ℝ) * f₁) ^ 3
                = (Real.sqrt (n₁ m : ℝ) * Real.sqrt (n₁ m : ℝ)) *
                    Real.sqrt (n₁ m : ℝ) * f₁ ^ 3 := by ring
            _ = (n₁ m : ℝ) * Real.sqrt (n₁ m : ℝ) * f₁ ^ 3 := by
                  rw [Real.mul_self_sqrt hn₁_pos.le]
            _ = Real.sqrt (n₁ m : ℝ) * ((n₁ m : ℝ) * f₁ ^ 3) := by ring
        rw [hident] at hpow
        exact le_of_mul_le_mul_left (hpow.trans hB₁_le) hsqrt₁_pos
      have hcub_pow₂ : (n₂ m : ℝ) * Matrix.PosDefMatrix.frobNorm
          ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 ≤ c_err := by
        have hnn : 0 ≤ Matrix.PosDefMatrix.frobNorm
            ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) :=
          Matrix.PosDefMatrix.frobNorm_nonneg _
        have hle : Real.sqrt (n₂ m : ℝ) * Matrix.PosDefMatrix.frobNorm
            ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ≤ B₂ := by
          rw [← norm_matToVec_eq_frobNorm, matToVec_sub,
            ← Real.norm_of_nonneg hsqrt₂_pos.le, ← norm_smul]
          exact h2b.le
        have hpow : (Real.sqrt (n₂ m : ℝ) * Matrix.PosDefMatrix.frobNorm
            ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ))) ^ 3 ≤ B₂ ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg hsqrt₂_pos.le hnn) hle 3
        have hB₂_le : B₂ ^ 3 ≤ Real.sqrt (n₂ m : ℝ) * c_err :=
          (div_le_iff₀ hc_err).mp ((le_max_right _ _).trans hs₂)
        set f₂ := Matrix.PosDefMatrix.frobNorm ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ))
        have hident : (Real.sqrt (n₂ m : ℝ) * f₂) ^ 3 =
            Real.sqrt (n₂ m : ℝ) * ((n₂ m : ℝ) * f₂ ^ 3) := by
          calc
            (Real.sqrt (n₂ m : ℝ) * f₂) ^ 3
                = (Real.sqrt (n₂ m : ℝ) * Real.sqrt (n₂ m : ℝ)) *
                    Real.sqrt (n₂ m : ℝ) * f₂ ^ 3 := by ring
            _ = (n₂ m : ℝ) * Real.sqrt (n₂ m : ℝ) * f₂ ^ 3 := by
                  rw [Real.mul_self_sqrt hn₂_pos.le]
            _ = Real.sqrt (n₂ m : ℝ) * ((n₂ m : ℝ) * f₂ ^ 3) := by ring
        rw [hident] at hpow
        exact le_of_mul_le_mul_left (hpow.trans hB₂_le) hsqrt₂_pos
      have hterm₁ : twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) * Matrix.PosDefMatrix.frobNorm
          ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 ≤ c_err :=
        (mul_le_mul_of_nonneg_right ha_le₁ (pow_nonneg
          (Matrix.PosDefMatrix.frobNorm_nonneg _) 3)).trans hcub_pow₁
      have hterm₂ : twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) * Matrix.PosDefMatrix.frobNorm
          ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 ≤ c_err :=
        (mul_le_mul_of_nonneg_right ha_le₂ (pow_nonneg
          (Matrix.PosDefMatrix.frobNorm_nonneg _) 3)).trans hcub_pow₂
      have habs : |effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
            quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
              (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2 -
          2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
            C.val.quotientAffineMetric
              (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)
              (sampleCorrMatrix X₁ (n₁ m) ω - sampleCorrMatrix X₂ (n₂ m) ω)| ≤
          2 * K * (2 * c_err) := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two ha_nn)]
        calc
          2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
              |Matrix.PosDefMatrix.quotientAffineDist R₁ω R₂ω ^ 2 -
                C.val.quotientAffineMetric
                  ((R₁ω : Matrix n n ℝ) - (R₂ω : Matrix n n ℝ))
                  ((R₁ω : Matrix n n ℝ) - (R₂ω : Matrix n n ℝ))|
              ≤ 2 * twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
                  (K * (Matrix.PosDefMatrix.frobNorm
                    ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 +
                    Matrix.PosDefMatrix.frobNorm
                    ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left ht (mul_nonneg zero_le_two ha_nn)
          _ = 2 * K * (twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
                Matrix.PosDefMatrix.frobNorm
                  ((R₁ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3 +
                twoSampleRate (n₁ m : ℝ) (n₂ m : ℝ) *
                Matrix.PosDefMatrix.frobNorm
                  ((R₂ω : Matrix n n ℝ) - (C.val : Matrix n n ℝ)) ^ 3) := by ring
          _ ≤ 2 * K * (c_err + c_err) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂) (mul_nonneg zero_le_two hK)
          _ = 2 * K * (2 * c_err) := by ring
      have hsmall : 2 * K * (2 * c_err) < ε := by
        have hc_eq : 4 * (K + 1) * c_err = ε := by
          dsimp [c_err]; field_simp
        nlinarith [hc_eq, hc_err]
      simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
      linarith
    · exact Or.inr hgood
  have hmono := measureReal_mono (μ := P) hsub_ae
  have hnull_real : P.real {ω | ¬((sampleCorrMatrix X₁ (n₁ m) ω).PosDef ∧
      (sampleCorrMatrix X₂ (n₂ m) ω).PosDef)} = 0 := by
    rw [Measure.real, hnull_meas, ENNReal.toReal_zero]
  have hunion1 := measureReal_union_le (μ := P)
    ({ω | δ ≤ ‖matToVec (sampleCorrMatrix X₁ (n₁ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖} ∪
      {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₂ (n₂ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖} ∪
      {ω | B₁ ≤ ‖Real.sqrt (n₁ m : ℝ) •
        (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (C.val : Matrix n n ℝ))‖} ∪
      {ω | B₂ ≤ ‖Real.sqrt (n₂ m : ℝ) •
        (matToVec (sampleCorrMatrix X₂ (n₂ m) ω) - matToVec (C.val : Matrix n n ℝ))‖})
    {ω | ¬((sampleCorrMatrix X₁ (n₁ m) ω).PosDef ∧
      (sampleCorrMatrix X₂ (n₂ m) ω).PosDef)}
  have hunion2 := measureReal_union_le (μ := P)
    ({ω | δ ≤ ‖matToVec (sampleCorrMatrix X₁ (n₁ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖} ∪
      {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₂ (n₂ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖} ∪
      {ω | B₁ ≤ ‖Real.sqrt (n₁ m : ℝ) •
        (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (C.val : Matrix n n ℝ))‖})
    {ω | B₂ ≤ ‖Real.sqrt (n₂ m : ℝ) •
      (matToVec (sampleCorrMatrix X₂ (n₂ m) ω) - matToVec (C.val : Matrix n n ℝ))‖}
  have hunion3 := measureReal_union_le (μ := P)
    ({ω | δ ≤ ‖matToVec (sampleCorrMatrix X₁ (n₁ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖} ∪
      {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₂ (n₂ m) ω) -
        matToVec (C.val : Matrix n n ℝ)‖})
    {ω | B₁ ≤ ‖Real.sqrt (n₁ m : ℝ) •
      (matToVec (sampleCorrMatrix X₁ (n₁ m) ω) - matToVec (C.val : Matrix n n ℝ))‖}
  have hunion4 := measureReal_union_le (μ := P)
    {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₁ (n₁ m) ω) -
      matToVec (C.val : Matrix n n ℝ)‖}
    {ω | δ ≤ ‖matToVec (sampleCorrMatrix X₂ (n₂ m) ω) -
      matToVec (C.val : Matrix n n ℝ)‖}
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hmono, hunion1, hunion2, hunion3, hunion4, hnull_real, hc₁, hc₂, hb₁, hb₂]

/-- **General Gaussian location-scale Corollary 1**: for independent samples
`Y_{1,k} = μ₁ + diag(σ₁) X_{1,k}` and `Y_{2,k} = μ₂ + diag(σ₂) X_{2,k}` with arbitrary means
`μ₁, μ₂ ∈ ℝ^p`, positive coordinate standard deviations `σ₁, σ₂ > 0`, and common population
correlation matrix `C ∈ Cor_+(p)`, `n_eff(m) · d_Q(R₁(m), R₂(m))² →ᵈ 4 χ²_d`. -/
theorem tendstoInDistribution_neff_mul_quotientAffineDist_sq_locationScale
    {l : Filter J} [l.IsCountablyGenerated]
    (C : Matrix.PosDefCorrMatrix n)
    (μ₁ μ₂ : EuclideanSpace ℝ n) {σ₁ σ₂ : n → ℝ}
    (hσ₁ : ∀ i : n, 0 < σ₁ i) (hσ₂ : ∀ i : n, 0 < σ₂ i)
    {X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep₁ : iIndepFun X₁ P) (hindep₂ : iIndepFun X₂ P)
    (hident₁ : ∀ k, HasLaw (X₁ k) (multivariateGaussian 0 C.val.val) P)
    (hident₂ : ∀ k, HasLaw (X₂ k) (multivariateGaussian 0 C.val.val) P)
    (hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P)
    {n₁ n₂ : J → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hratio : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) l (𝓝 η)) :
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure
          ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (nonneg_half_card_mul_sub_one n)
    TendstoInDistribution
      (fun m ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        quotientAffineDistMat
          (sampleCorrMatrix (fun k ω' ↦ μ₁ + (Matrix.diagonal σ₁).toEuclideanLin (X₁ k ω'))
            (n₁ m) ω)
          (sampleCorrMatrix (fun k ω' ↦ μ₂ + (Matrix.diagonal σ₂).toEuclideanLin (X₂ k ω'))
            (n₂ m) ω) ^ 2)
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P)
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) := by
  simp_rw [sampleCorrMatrix_shift_scale μ₁ hσ₁, sampleCorrMatrix_shift_scale μ₂ hσ₂]
  exact tendstoInDistribution_neff_mul_quotientAffineDist_sq C hindep₁ hindep₂ hident₁ hident₂
    hindep_samples hn₁ hn₂ hη hratio

/-- **Equal-sample specialization (`n₁ = n₂ = n`, Section 4)**: when both samples have equal
size `N(m) → ∞`, `n_eff(m) = N(m)` and `N(m) · d_Q(R₁(m), R₂(m))² →ᵈ 4 χ²_d`. -/
theorem tendstoInDistribution_equalSample_mul_quotientAffineDist_sq
    {l : Filter J} [l.IsCountablyGenerated]
    (C : Matrix.PosDefCorrMatrix n)
    {X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep₁ : iIndepFun X₁ P) (hindep₂ : iIndepFun X₂ P)
    (hident₁ : ∀ k, HasLaw (X₁ k) (multivariateGaussian 0 C.val.val) P)
    (hident₂ : ∀ k, HasLaw (X₂ k) (multivariateGaussian 0 C.val.val) P)
    (hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P)
    {N : J → ℕ} (hN : Tendsto N l atTop) :
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure
          ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (nonneg_half_card_mul_sub_one n)
    TendstoInDistribution
      (fun m ω ↦ (N m : ℝ) *
        quotientAffineDistMat (sampleCorrMatrix X₁ (N m) ω)
          (sampleCorrMatrix X₂ (N m) ω) ^ 2)
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P)
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) := by
  have hratio : Tendsto (fun m ↦ (N m : ℝ) / ((N m : ℝ) + (N m : ℝ))) l (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually (Filter.eventually_ge_atTop 1)] with m hm
    have hpos : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
    ring
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 1) / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (nonneg_half_card_mul_sub_one n)
  have hmain := tendstoInDistribution_neff_mul_quotientAffineDist_sq C hindep₁ hindep₂
    hident₁ hident₂ hindep_samples hN hN ⟨by norm_num, by norm_num⟩ hratio
  have hmeasR₁ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₁ (N m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₁ k).aemeasurable) (N m)
  have hmeasR₂ (m : J) : AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X₂ (N m) ω)) P :=
    aemeasurable_sampleCorrMatrix (fun k ↦ (hident₂ k).aemeasurable) (N m)
  refine hmain.congr' ?_ ?_ (.of_forall fun _ ↦ rfl)
  · intro m
    have hmat_meas : Measurable (fun v : EuclideanSpace ℝ (n × n) ↦ vecToMat v) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).measurable
    have hm₁ : AEMeasurable (fun ω ↦ sampleCorrMatrix X₁ (N m) ω) P := by
      simpa only [Function.comp_def, vecToMat_matToVec] using
        hmat_meas.comp_aemeasurable (hmeasR₁ m)
    have hm₂ : AEMeasurable (fun ω ↦ sampleCorrMatrix X₂ (N m) ω) P := by
      simpa only [Function.comp_def, vecToMat_matToVec] using
        hmat_meas.comp_aemeasurable (hmeasR₂ m)
    exact (measurable_const_mul _).comp_aemeasurable
      ((measurable_quotientAffineDistMat.comp_aemeasurable (hm₁.prodMk hm₂)).pow_const 2)
  · filter_upwards [hN.eventually (Filter.eventually_ge_atTop 1)] with m hm
    refine .of_forall fun ω ↦ ?_
    have hne : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [effectiveSampleSize_eq_self hne]

/-- **Bivariate Fisher-z specialization (`p = 2`, Section 2 & Corollary 1)**:
for `p = 2` (`Fin 2`), `d = 1` and `n_eff(m) · 2 (arctanh r₁(m) - arctanh r₂(m))² →ᵈ 4 χ²_1`,
where `r_s(m) = (sampleCorrMatrix X_s (n_s m)) 0 1` is the empirical sample correlation. -/
theorem tendstoInDistribution_neff_mul_bivariate_fisherZ_sq
    {l : Filter J} [l.IsCountablyGenerated]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hindep₁ : iIndepFun X₁ P) (hindep₂ : iIndepFun X₂ P)
    (hident₁ : ∀ k, HasLaw (X₁ k)
      (multivariateGaussian 0
        (Matrix.PosDefCorrMatrix.bivariate ρ hρ : Matrix (Fin 2) (Fin 2) ℝ)) P)
    (hident₂ : ∀ k, HasLaw (X₂ k)
      (multivariateGaussian 0
        (Matrix.PosDefCorrMatrix.bivariate ρ hρ : Matrix (Fin 2) (Fin 2) ℝ)) P)
    (hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P)
    {n₁ n₂ : J → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hratio : Tendsto (fun m ↦ (n₁ m : ℝ) / ((n₁ m : ℝ) + (n₂ m : ℝ))) l (𝓝 η)) :
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun m ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        (2 * (Real.fisherZ (sampleCorrMatrix X₂ (n₂ m) ω 0 1) -
          Real.fisherZ (sampleCorrMatrix X₁ (n₁ m) ω 0 1)) ^ 2))
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P) (TauCeti.Probability.chiSquaredMeasure 1) := by
  let C := Matrix.PosDefCorrMatrix.bivariate ρ hρ
  have hmain := tendstoInDistribution_neff_mul_quotientAffineDist_sq
    C hindep₁ hindep₂ hident₁ hident₂ hindep_samples hn₁ hn₂ hη hratio
  have h1 : (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2 = 1 := by
    norm_num
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
      (nonneg_half_card_mul_sub_one (Fin 2))
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hmain₁ : TendstoInDistribution
      (fun m ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        quotientAffineDistMat (sampleCorrMatrix X₁ (n₁ m) ω)
          (sampleCorrMatrix X₂ (n₂ m) ω) ^ 2)
      l (fun x : ℝ ↦ 4 * x) (fun _ ↦ P) (TauCeti.Probability.chiSquaredMeasure 1) := by
    refine ⟨hmain.forall_aemeasurable, (measurable_const_mul 4).aemeasurable, ?_⟩
    have ht := hmain.tendsto
    have hp1 : IsProbabilityMeasure ((TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2)).map
        (fun x : ℝ ↦ 4 * x)) :=
      ⟨by rw [Measure.map_apply (measurable_const_mul (4 : ℝ)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hp2 : IsProbabilityMeasure
        ((TauCeti.Probability.chiSquaredMeasure 1).map (fun x : ℝ ↦ 4 * x)) :=
      ⟨by rw [Measure.map_apply (measurable_const_mul (4 : ℝ)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hpm : (⟨_, hp1⟩ : ProbabilityMeasure ℝ) = ⟨_, hp2⟩ :=
      Subtype.ext (by dsimp; rw [h1])
    rwa [hpm] at ht
  have hmeas_entry₁ (m : J) : AEMeasurable (fun ω ↦ sampleCorrMatrix X₁ (n₁ m) ω 0 1) P := by
    have hcomp : (fun ω ↦ sampleCorrMatrix X₁ (n₁ m) ω 0 1) =
        (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), (1 : Fin 2))) ∘
          (fun ω ↦ matToVec (sampleCorrMatrix X₁ (n₁ m) ω)) := rfl
    rw [hcomp]
    exact (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), (1 : Fin 2))).measurable.comp_aemeasurable
      (aemeasurable_sampleCorrMatrix (fun k ↦ (hident₁ k).aemeasurable) (n₁ m))
  have hmeas_entry₂ (m : J) : AEMeasurable (fun ω ↦ sampleCorrMatrix X₂ (n₂ m) ω 0 1) P := by
    have hcomp : (fun ω ↦ sampleCorrMatrix X₂ (n₂ m) ω 0 1) =
        (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), (1 : Fin 2))) ∘
          (fun ω ↦ matToVec (sampleCorrMatrix X₂ (n₂ m) ω)) := rfl
    rw [hcomp]
    exact (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), (1 : Fin 2))).measurable.comp_aemeasurable
      (aemeasurable_sampleCorrMatrix (fun k ↦ (hident₂ k).aemeasurable) (n₂ m))
  have hfisher_meas : Measurable Real.fisherZ := by
    unfold Real.fisherZ
    exact measurable_const.mul
      (Real.measurable_log.comp ((measurable_const.add measurable_id).div
        (measurable_const.sub measurable_id)))
  have htarget_meas (m : J) : AEMeasurable
      (fun ω ↦ effectiveSampleSize (n₁ m : ℝ) (n₂ m : ℝ) *
        (2 * (Real.fisherZ (sampleCorrMatrix X₂ (n₂ m) ω 0 1) -
          Real.fisherZ (sampleCorrMatrix X₁ (n₁ m) ω 0 1)) ^ 2)) P :=
    (measurable_const_mul _).comp_aemeasurable
      ((measurable_const_mul _).comp_aemeasurable
        (((hfisher_meas.comp_aemeasurable (hmeas_entry₂ m)).sub
          (hfisher_meas.comp_aemeasurable (hmeas_entry₁ m))).pow_const 2))
  refine hmain₁.congr' htarget_meas ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards [hn₁.eventually (Filter.eventually_gt_atTop (Fintype.card (Fin 2))),
    hn₂.eventually (Filter.eventually_gt_atTop (Fintype.card (Fin 2)))] with m hm1 hm2
  filter_upwards [ae_posDef_sampleCorrMatrix C.val.prop hindep₁ hident₁ hm1,
    ae_posDef_sampleCorrMatrix C.val.prop hindep₂ hident₂ hm2] with ω hR₁ hR₂
  obtain ⟨hpos₁, hdiag₁⟩ := hR₁
  obtain ⟨hpos₂, hdiag₂⟩ := hR₂
  obtain ⟨hm₁, hmat₁⟩ := posDefCorrMatrix_bivariate_eq_of_posDef hpos₁ (hdiag₁ 0) (hdiag₁ 1)
  obtain ⟨hm₂, hmat₂⟩ := posDefCorrMatrix_bivariate_eq_of_posDef hpos₂ (hdiag₂ 0) (hdiag₂ 1)
  rw [quotientAffineDistMat_of_posDef hpos₁ hpos₂]
  have heq₁ : (⟨sampleCorrMatrix X₁ (n₁ m) ω, hpos₁⟩ : Matrix.PosDefMatrix (Fin 2)) =
      (Matrix.PosDefCorrMatrix.bivariate (sampleCorrMatrix X₁ (n₁ m) ω 0 1) hm₁ :
        Matrix.PosDefMatrix (Fin 2)) :=
    Matrix.PosDefMatrix.ext hmat₁.symm
  have heq₂ : (⟨sampleCorrMatrix X₂ (n₂ m) ω, hpos₂⟩ : Matrix.PosDefMatrix (Fin 2)) =
      (Matrix.PosDefCorrMatrix.bivariate (sampleCorrMatrix X₂ (n₂ m) ω 0 1) hm₂ :
        Matrix.PosDefMatrix (Fin 2)) :=
    Matrix.PosDefMatrix.ext hmat₂.symm
  rw [heq₁, heq₂, bivariateQuotientAffineDist _ _ hm₁ hm₂, mul_pow, Real.sq_sqrt zero_le_two,
    sq_abs]

end CorollaryOne

/-! ### 3. Joint Non-Vacuity Witness for Corollary 1 and Horizontal Dimension on `Fin 2` -/

section Witness

/-- Concrete joint non-vacuity witness on `Fin 2` (`p = 2`, `d = 1`): constructs a genuine
probability space carrying two independent i.i.d. sequences of standard bivariate Gaussian vectors
(`C = I₂ ∈ Cor_+(2)`) and equal sample sizes `n₁(m) = n₂(m) = m + 1` (`η = 1/2`), verifying that
the horizontal subspace has dimension `d = 1`, `sampleCorrMatrix` is a.s. positive definite with
unit diagonal for `m + 1 > 2`, and the joint CLT (`tendstoInDistribution_twoSampleContrast`),
Corollary 1 (`tendstoInDistribution_neff_mul_quotientAffineDist_sq`), and its bivariate Fisher-$z$
specialization (`tendstoInDistribution_neff_mul_bivariate_fisherZ_sq`) all hold. -/
theorem witness_corollary1_bivariate :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Matrix.PosDefCorrMatrix (Fin 2))
      (X₁ X₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (horizSubspace C.val) = 1 ∧
      iIndepFun X₁ P ∧ iIndepFun X₂ P ∧
      (∀ k, HasLaw (X₁ k) (multivariateGaussian 0 C.val.val) P) ∧
      (∀ k, HasLaw (X₂ k) (multivariateGaussian 0 C.val.val) P) ∧
      IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P ∧
      (∀ m, 2 ≤ m → ∀ᵐ ω ∂P,
        (sampleCorrMatrix X₁ (m + 1) ω).PosDef ∧
        (∀ i, sampleCorrMatrix X₁ (m + 1) ω i i = 1) ∧
        (sampleCorrMatrix X₂ (m + 1) ω).PosDef ∧
        (∀ i, sampleCorrMatrix X₂ (m + 1) ω i i = 1)) ∧
      (let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 2))
        (wishartCovMatrix (C.val : Matrix (Fin 2) (Fin 2) ℝ))
      TendstoInDistribution
        (fun m ω ↦ Real.sqrt (twoSampleRate ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)) •
          (matToVec (sampleCorrMatrix X₁ (m + 1) ω) - matToVec (sampleCorrMatrix X₂ (m + 1) ω)))
        atTop
        (fun q : EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
          corrNormalizeFDerivCLM (C.val : Matrix (Fin 2) (Fin 2) ℝ)
            (Real.sqrt (1 - (1 / 2 : ℝ)) • q.1 - Real.sqrt (1 / 2 : ℝ) • q.2))
        (fun _ ↦ P) (μZ.prod μZ)) ∧
      (let _ : IsProbabilityMeasure
          (TauCeti.Probability.chiSquaredMeasure
            ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2)) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
          (nonneg_half_card_mul_sub_one (Fin 2))
      TendstoInDistribution
        (fun m ω ↦ effectiveSampleSize ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) *
          quotientAffineDistMat (sampleCorrMatrix X₁ (m + 1) ω)
            (sampleCorrMatrix X₂ (m + 1) ω) ^ 2)
        atTop (fun x : ℝ ↦ 4 * x) (fun _ ↦ P)
        (TauCeti.Probability.chiSquaredMeasure
          ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2))) ∧
      (let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
      TendstoInDistribution
        (fun m ω ↦ effectiveSampleSize ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ) *
          (2 * (Real.fisherZ (sampleCorrMatrix X₂ (m + 1) ω 0 1) -
            Real.fisherZ (sampleCorrMatrix X₁ (m + 1) ω 0 1)) ^ 2))
        atTop (fun x : ℝ ↦ 4 * x) (fun _ ↦ P) (TauCeti.Probability.chiSquaredMeasure 1)) := by
  let h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let C : Matrix.PosDefCorrMatrix (Fin 2) := Matrix.PosDefCorrMatrix.bivariate 0 h0
  have hd : Module.finrank ℝ (horizSubspace C.val) = 1 := by
    rw [finrank_horizSubspace]
    decide
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (C.val : Matrix (Fin 2) (Fin 2) ℝ)
  have : IsProbabilityMeasure γ := inferInstance
  let μ_seq : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ γ
  have : IsProbabilityMeasure μ_seq := inferInstance
  let Ω := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 2))
  let P : Measure Ω := μ_seq.prod μ_seq
  have hP : IsProbabilityMeasure P := inferInstance
  let X₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω.1 k
  let X₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω.2 k
  have hindep_seq : iIndepFun (fun (k : ℕ) (s : ℕ → EuclideanSpace ℝ (Fin 2)) ↦ s k) μ_seq :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep₁ : iIndepFun X₁ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    have hpre : (⋂ i ∈ s, X₁ i ⁻¹' f i) =
        (⋂ i ∈ s, (fun seq : ℕ → EuclideanSpace ℝ (Fin 2) ↦ seq i) ⁻¹' f i) ×ˢ Set.univ := by
      ext ⟨u, v⟩
      simp only [Set.mem_iInter, Set.mem_preimage, X₁]
      exact ⟨fun h ↦ ⟨Set.mem_iInter₂.mpr h, trivial⟩, fun h ↦ Set.mem_iInter₂.mp h.1⟩
    have hpre_i (i : ℕ) : X₁ i ⁻¹' f i =
        ((fun seq : ℕ → EuclideanSpace ℝ (Fin 2) ↦ seq i) ⁻¹' f i) ×ˢ Set.univ := by
      ext ⟨u, v⟩
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [hpre, Measure.prod_prod, measure_univ, mul_one,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep_seq) s hf]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre_i i, Measure.prod_prod, measure_univ, mul_one]
  have hindep₂ : iIndepFun X₂ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f hf
    have hpre : (⋂ i ∈ s, X₂ i ⁻¹' f i) =
        Set.univ ×ˢ (⋂ i ∈ s, (fun seq : ℕ → EuclideanSpace ℝ (Fin 2) ↦ seq i) ⁻¹' f i) := by
      ext ⟨u, v⟩
      simp only [Set.mem_iInter, Set.mem_preimage, X₂]
      exact ⟨fun h ↦ ⟨trivial, Set.mem_iInter₂.mpr h⟩, fun h ↦ Set.mem_iInter₂.mp h.2⟩
    have hpre_i (i : ℕ) : X₂ i ⁻¹' f i =
        Set.univ ×ˢ ((fun seq : ℕ → EuclideanSpace ℝ (Fin 2) ↦ seq i) ⁻¹' f i) := by
      ext ⟨u, v⟩
      exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep_seq) s hf]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre_i i, Measure.prod_prod, measure_univ, one_mul]
  have hident₁ (k : ℕ) : HasLaw (X₁ k) γ P := by
    refine ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, ?_⟩
    have hcomp : P.map (X₁ k) =
        (P.map Prod.fst).map (fun s : ℕ → EuclideanSpace ℝ (Fin 2) ↦ s k) := by
      rw [Measure.map_map (measurable_pi_apply k) measurable_fst]
      rfl
    rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ γ) k).map_eq]
  have hident₂ (k : ℕ) : HasLaw (X₂ k) γ P := by
    refine ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable, ?_⟩
    have hcomp : P.map (X₂ k) =
        (P.map Prod.snd).map (fun s : ℕ → EuclideanSpace ℝ (Fin 2) ↦ s k) := by
      rw [Measure.map_map (measurable_pi_apply k) measurable_snd]
      rfl
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ γ) k).map_eq]
  have hindep_samples : IndepFun (fun ω k ↦ X₁ k ω) (fun ω k ↦ X₂ k ω) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre : (fun ω k ↦ X₁ k ω) ⁻¹' s ∩ (fun ω k ↦ X₂ k ω) ⁻¹' t = s ×ˢ t := by
      ext ⟨u, v⟩
      exact Iff.rfl
    have hpre₁ : (fun ω k ↦ X₁ k ω) ⁻¹' s = s ×ˢ Set.univ := by
      ext ⟨u, v⟩
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    have hpre₂ : (fun ω k ↦ X₂ k ω) ⁻¹' t = Set.univ ×ˢ t := by
      ext ⟨u, v⟩
      exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    rw [hpre, hpre₁, hpre₂, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hpos_ae (m : ℕ) (hm : 2 ≤ m) : ∀ᵐ ω ∂P,
      (sampleCorrMatrix X₁ (m + 1) ω).PosDef ∧
      (∀ i, sampleCorrMatrix X₁ (m + 1) ω i i = 1) ∧
      (sampleCorrMatrix X₂ (m + 1) ω).PosDef ∧
      (∀ i, sampleCorrMatrix X₂ (m + 1) ω i i = 1) := by
    have hN : Fintype.card (Fin 2) < m + 1 := by simp; omega
    filter_upwards [ae_posDef_sampleCorrMatrix C.val.prop hindep₁ hident₁ hN,
      ae_posDef_sampleCorrMatrix C.val.prop hindep₂ hident₂ hN] with ω h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hn : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) /
      (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hclt := tendstoInDistribution_twoSampleContrast C hindep₁ hindep₂ hident₁ hident₂
    hindep_samples hn hn ⟨by norm_num, by norm_num⟩ hratio
  have hcor1 := tendstoInDistribution_neff_mul_quotientAffineDist_sq C hindep₁ hindep₂
    hident₁ hident₂ hindep_samples hn hn ⟨by norm_num, by norm_num⟩ hratio
  have hcor1_biv := tendstoInDistribution_neff_mul_bivariate_fisherZ_sq 0 h0 hindep₁ hindep₂
    hident₁ hident₂ hindep_samples hn hn ⟨by norm_num, by norm_num⟩ hratio
  exact ⟨Ω, inferInstance, P, hP, C, X₁, X₂, hd, hindep₁, hindep₂, hident₁, hident₂,
    hindep_samples, hpos_ae, hclt, hcor1, hcor1_biv⟩

end Witness

end Papers.arxiv_2608_27209
