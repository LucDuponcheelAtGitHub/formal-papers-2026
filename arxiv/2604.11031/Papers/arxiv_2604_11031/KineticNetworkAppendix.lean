module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkOperators

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Transport Networks: Stieltjes Positivity, Counterexamples, and Spectral Decay

This module formalizes the Hahn–Banach Stieltjes positivity engine, the transmission-operator
positivity (`transmissionOp_nonneg`), and the genuine Section 5 / Appendix A technical lemma
analyses (both sharp positive theorems and counterexamples to the unamended appendix bounds)
under standard Lean axioms for `Papers/arxiv_2604_11031`:

1. **Hahn–Banach Stieltjes positivity and `transmissionOp_nonneg`**:
   `integral_smul_delayVectorMeasure_nonneg`, `delayVectorMeasure_apply_nonneg`, and
   `transmissionOp_nonneg`.
2. **Sharpness counterexample for the uniform resolvent lower bound on `X_+`**:
   `counterexample_appendix_resolvent_lower_bound` proving
   `∀ c > 0, ∃ z ∈ X_+, ‖z‖ = 1 ∧ ‖R(λ, A) z‖ < c` on `networkMaxOp` / `networkTraceG`.
3. **Appendix A Stieltjes Laplace decay (`stieltjesExpCLM`)**:
   (a) `counterexample_appendix_uniform_stieltjes_decay`: for `J = ℕ`, `r _ = 1`, and
       `η j θ = (exp ((j + 1) θ)) • id`, `DelayMeasureAssumptions` and
       `IsPositiveStieltjesFamily` and `varSup η r ≤ 1` all hold, yet for every `λ > 0`,
       `⨆ j, ‖stieltjesExpCLM η r j λ‖ = 1` (never tending to `0`);
   (b) `tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous`: uniform operator-norm decay
       `⨆ j, ‖stieltjesExpCLM η r j λ‖ → 0` under uniform-at-`0` variation equicontinuity
       (in particular whenever `J` is finite);
   (c) `tendsto_delayExpCLM_zero_strong`: unconditional strong convergence `∀ h, ‖delayExpCLM ...
       λ h‖ → 0` as `λ → +∞` under `DelayMeasureAssumptions` alone.

## Main declarations

* `Papers.arxiv_2604_11031.integral_smul_delayVectorMeasure_nonneg`
* `Papers.arxiv_2604_11031.delayVectorMeasure_apply_nonneg`
* `Papers.arxiv_2604_11031.transmissionOp_nonneg`
* `Papers.arxiv_2604_11031.tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous`
* `Papers.arxiv_2604_11031.tendsto_delayExpCLM_zero_strong`
* `Papers.arxiv_2604_11031.counterexample_appendix_uniform_stieltjes_decay`
* `Papers.arxiv_2604_11031.counterexample_appendix_resolvent_lower_bound`

## Source correspondence

* `Yassine_ISS.tex`, Appendix A (lines 1207–1304):
  Appendix technical lemmas on resolvent lower bounds and Laplace–Stieltjes variation decay.

## Formalization notes

Documents and formalizes the genuine counterexamples and sharp repairs for Appendix Lemmas
Appendix Lemma A.1 (eqs. `(A.1)`–`(A.2)`) and Appendix Lemma A.2 (eq. `(A.6)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. Hahn–Banach Stieltjes Positivity and `transmissionOp_nonneg` -/

/-- Positivity of scalar Stieltjes set integrals against `delayVectorMeasure η r j` under
`IsPositiveStieltjesFamily η r`. -/
theorem integral_smul_delayVectorMeasure_nonneg {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 ≤ r j)
    (hbv : ∀ j : J, BoundedVariationOn (η j) (Set.Icc (-(r j)) 0))
    (hpos : IsPositiveStieltjesFamily η r) (j : J) {s : Set ℝ} (hs : MeasurableSet s)
    {ψ : ℝ → ℝ} (hψ_int : IntegrableOn ψ s (delayVectorMeasure η r j).variation)
    (hψ_nn : ∀ θ ∈ s, 0 ≤ ψ θ) {w : VelocitySpace vmin vmax} (hw : 0 ≤ w) :
    0 ≤ (∫ᵛ θ in s, ψ θ ∂•(delayVectorMeasure η r j)) w := by
  let V := VelocitySpace vmin vmax
  let μ := delayVectorMeasure η r j
  set y : V := (∫ᵛ θ in s, ψ θ ∂•μ) w
  by_contra hy_not
  have hK_conv : Convex ℝ {z : V | 0 ≤ z} := fun _ ha _ hb α β hα hβ _ ↦
    show (0 : V) ≤ α • _ + β • _ from add_nonneg (smul_nonneg hα ha) (smul_nonneg hβ hb)
  obtain ⟨f, u, hfu, hyu⟩ :=
    geometric_hahn_banach_closed_point hK_conv isClosed_nonneg hy_not
  have hu_pos : 0 < u := by
    have h0 := hfu 0 (le_rfl : (0 : V) ≤ 0)
    rwa [map_zero] at h0
  let φ : StrongDual ℝ V := -f
  have hφ_pos : ∀ z : V, 0 ≤ z → 0 ≤ φ z := fun z hz ↦ by
    by_contra hneg
    push Not at hneg
    have hpos_f : 0 < f z := neg_lt_zero.mp hneg
    let t : ℝ := (u + 1) / f z
    have ht_nn : 0 ≤ t := div_nonneg (by linarith) hpos_f.le
    have h1 := hfu _ (smul_nonneg ht_nn hz : (0 : V) ≤ t • z)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos_f.ne'] at h1
    linarith
  have hφ_y : φ y < 0 := by change -f y < 0; linarith
  let L : (V →L[ℝ] V) →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.apply ℝ V w)
  let g : ℝ → ℝ := fun θ ↦ L (clampedEta η r j θ)
  have hg_mono : Monotone g := fun θ₁ θ₂ h12 ↦ by
    rw [isPositiveStieltjesFamily_def] at hpos
    have hdiff := hφ_pos _ (hpos j _ _ (le_max_left _ _)
      (max_le_max_left _ (min_le_min_left _ h12))
      (max_le (by linarith [hr j]) (min_le_left _ _)) w hw)
    rw [← clampedEta_def η r j θ₂, ← clampedEta_def η r j θ₁] at hdiff
    rw [sub_apply, map_sub, sub_nonneg] at hdiff
    exact hdiff
  let sf := hg_mono.stieltjesFunction
  have hfin_sf : IsFiniteMeasure sf.measure := by
    apply StieltjesFunction.isFiniteMeasure_of_forall_abs_le
      (C := max |g (-(r j))| |g 0|) sf
    intro θ
    have hlow : g (-(r j)) ≤ sf θ := by
      have heq : g (-(r j)) = g (min θ (-(r j)) - 1) := by
        change L (clampedEta η r j (-(r j))) = L (clampedEta η r j (min θ (-(r j)) - 1))
        rw [clampedEta_of_le η (hr j) le_rfl,
          clampedEta_of_le η (hr j) (by linarith [min_le_right θ (-(r j))])]
      rw [heq]
      exact hg_mono.le_rightLim (by linarith [min_le_left θ (-(r j))])
    have hhigh : sf θ ≤ g 0 := by
      have h1 : sf θ ≤ g (max θ 0 + 1) := hg_mono.rightLim_le (by linarith [le_max_left θ 0])
      have h2 : g (max θ 0 + 1) = g 0 := by
        change L (clampedEta η r j (max θ 0 + 1)) = L (clampedEta η r j 0)
        rw [clampedEta_of_nonneg η (hr j) (by linarith [le_max_right θ 0]),
          clampedEta_of_nonneg η (hr j) le_rfl]
      exact h1.trans_eq h2
    rw [abs_le]
    exact ⟨by linarith [le_abs_self (-g (-(r j))), abs_neg (g (-(r j))),
        le_max_left |g (-(r j))| |g 0|],
      by linarith [le_abs_self (g 0), le_max_right |g (-(r j))| |g 0|]⟩
  let LA : (V →L[ℝ] V) →+ ℝ := L.toLinearMap.toAddMonoidHom
  have hLA : Continuous LA := L.continuous
  have hmeas_eq : μ.mapRange LA hLA = sf.measure.toSignedMeasure := by
    apply VectorMeasure.ext_of_Icc
    intro a b hab
    have hbv_cl := boundedVariationOn_clampedEta_univ (hr j) (hbv j)
    have h_r : L (Function.rightLim (clampedEta η r j) b) = Function.rightLim g b := by
      have : (𝓝[>] b).NeBot := nhdsGT_neBot b
      exact (rightLim_eq_of_tendsto
        ((L.continuous.tendsto _).comp (hbv_cl.tendsto_rightLim b))).symm
    have h_l : L (Function.leftLim (clampedEta η r j) a) = Function.leftLim g a := by
      have : (𝓝[<] a).NeBot := nhdsLT_neBot a
      exact (leftLim_eq_of_tendsto
        ((L.continuous.tendsto _).comp (hbv_cl.tendsto_leftLim a))).symm
    have hsf_l : Function.leftLim sf a = Function.leftLim g a := by
      have : (𝓝[<] a).NeBot := nhdsLT_neBot a
      exact leftLim_rightLim (hg_mono.tendsto_leftLim a)
    have hle_ab : Function.leftLim g a ≤ Function.rightLim g b := by
      have : (𝓝[<] a).NeBot := nhdsLT_neBot a
      have : (𝓝[>] b).NeBot := nhdsGT_neBot b
      exact le_of_tendsto (hg_mono.tendsto_leftLim a)
        (eventually_mem_nhdsWithin.mono fun u hu ↦
          ge_of_tendsto (hg_mono.tendsto_rightLim b)
            (eventually_mem_nhdsWithin.mono fun v hv ↦
              hg_mono ((mem_Iio.mp hu).le.trans (hab.trans (mem_Ioi.mp hv).le))))
    rw [VectorMeasure.mapRange_apply, Measure.toSignedMeasure_apply_measurable measurableSet_Icc,
      Measure.real_def, StieltjesFunction.measure_Icc, hsf_l, Monotone.stieltjesFunction_eq,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle_ab)]
    change L (μ (Set.Icc a b)) = _
    dsimp only [μ]
    rw [delayVectorMeasure_eq_vectorMeasure (hr j) (hbv j),
      BoundedVariationOn.vectorMeasure_Icc hbv_cl hab, map_sub, h_r, h_l]
  have hL_y : L (∫ᵛ θ in s, ψ θ ∂•μ) = ∫ θ in s, ψ θ ∂sf.measure := by
    have hrestrict_int : Integrable ψ (μ.restrict s).variation := by
      rwa [VectorMeasure.variation_restrict hs]
    have h1 := VectorMeasure.continuousLinearMap_apply_integral (C := L) hrestrict_int
      (B := lsmul ℝ ℝ)
    have hmap : (μ.restrict s).transpose ((compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ L) ∘L lsmul ℝ ℝ) =
        ((μ.mapRange LA hLA).restrict s).transpose
          (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip := by
      ext t ht : 1
      apply ContinuousLinearMap.ext
      intro c
      rw [MeasureTheory.transpose_eq_cbmApplyMeasure, MeasureTheory.transpose_eq_cbmApplyMeasure,
        MeasureTheory.cbmApplyMeasure_apply, MeasureTheory.cbmApplyMeasure_apply,
        VectorMeasure.restrict_apply _ hs ht, VectorMeasure.restrict_apply _ hs ht,
        VectorMeasure.mapRange_apply]
      simp only [comp_apply, compL_apply, lsmul_apply, map_smul, smul_eq_mul, lsmul_flip_apply,
        toSpanSingleton_apply]
      exact mul_comm _ _
    have hvar_le' : ((μ.mapRange LA hLA).restrict s).variation ≤
        (‖L‖₊ : ℝ≥0∞) • (μ.restrict s).variation := by
      have hB_le : ‖(compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ L) ∘L
          (lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V))‖₊ ≤ ‖L‖₊ := by
        refine ContinuousLinearMap.opNNNorm_le_bound _ ‖L‖₊ fun c ↦ ?_
        refine ContinuousLinearMap.opNNNorm_le_bound _ (‖L‖₊ * ‖c‖₊) fun T ↦ ?_
        simp only [compL_apply, Function.comp_apply, ContinuousLinearMap.coe_comp,
          lsmul_apply, map_smul, nnNorm_smul]
        calc ‖c‖₊ * ‖L T‖₊ ≤ ‖c‖₊ * (‖L‖₊ * ‖T‖₊) := by gcongr; exact L.le_opNNNorm T
          _ = ‖L‖₊ * ‖c‖₊ * ‖T‖₊ := by ring
      have h0 : (((μ.mapRange LA hLA).restrict s).transpose
          (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip).variation ≤
            ‖L‖₊ • (μ.restrict s).variation := by
        rw [← hmap]
        exact (VectorMeasure.variation_transpose_le _ _).trans (by gcongr)
      rw [VectorMeasure.variation_transpose_lsmul_flip] at h0
      exact h0
    have hdom₁ : DominatedFinMeasAdditive (μ.restrict s).variation
        ⇑(((μ.mapRange LA hLA).restrict s).transpose
          (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
        ‖(compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ L) ∘L
          (lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V))‖ := by
      rw [← hmap]; exact dominatedFinMeasAdditive_cbmApplyMeasure _ _
    have hdom₂ := dominatedFinMeasAdditive_cbmApplyMeasure
      ((μ.mapRange LA hLA).restrict s) (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
    have h2 : ∫ᵛ θ in s, ψ θ ∂<•(sf.measure.toSignedMeasure) = ∫ θ in s, ψ θ ∂sf.measure :=
      VectorMeasure.setIntegral_toSignedMeasure hs
    calc L (∫ᵛ θ in s, ψ θ ∂•μ)
        = ∫ᵛ θ in s, ψ θ ∂[((compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ L) ∘L lsmul ℝ ℝ); μ] := h1
      _ = setToFun (μ.restrict s).variation
            ⇑((μ.restrict s).transpose
              ((compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ L) ∘L lsmul ℝ ℝ))
            (dominatedFinMeasAdditive_cbmApplyMeasure _ _) ψ :=
          VectorMeasure.integral_eq_setToFun
      _ = setToFun (μ.restrict s).variation
            ⇑(((μ.mapRange LA hLA).restrict s).transpose
              (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) hdom₁ ψ :=
          setToFun_congr_left _ hdom₁ (congrArg _ hmap) ψ
      _ = setToFun ((μ.mapRange LA hLA).restrict s).variation
            ⇑(((μ.mapRange LA hLA).restrict s).transpose
              (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) hdom₂ ψ :=
          setToFun_congr_measure_of_integrable (‖L‖₊ : ℝ≥0∞) ENNReal.coe_ne_top
            hvar_le' hdom₁ hdom₂ ψ hrestrict_int
      _ = ∫ᵛ θ in s, ψ θ ∂<•(μ.mapRange LA hLA) :=
          VectorMeasure.integral_eq_setToFun.symm
      _ = ∫ θ in s, ψ θ ∂sf.measure := by rw [hmeas_eq, h2]
  have hnn : 0 ≤ ∫ θ in s, ψ θ ∂sf.measure := setIntegral_nonneg hs hψ_nn
  have hLy_eq : L (∫ᵛ θ in s, ψ θ ∂•μ) = φ y := rfl
  linarith

/-- Positivity of `delayVectorMeasure η r j s` on every measurable set `s`. -/
theorem delayVectorMeasure_apply_nonneg {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 ≤ r j)
    (hbv : ∀ j : J, BoundedVariationOn (η j) (Set.Icc (-(r j)) 0))
    (hpos : IsPositiveStieltjesFamily η r) (j : J) {s : Set ℝ} (hs : MeasurableSet s)
    {w : VelocitySpace vmin vmax} (hw : 0 ≤ w) :
    0 ≤ delayVectorMeasure η r j s w := by
  simpa [VectorMeasure.setIntegral_const] using
    integral_smul_delayVectorMeasure_nonneg hr hbv hpos j hs
      (integrableOn_const (measure_ne_top _ _)) (fun _ _ ↦ zero_le_one) hw

/-- Positivity of the transmission operator $\Lambda$ when $d\eta_j \ge 0$ and $M_{ij} \ge 0$. -/
theorem transmissionOp_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {g : JunctionSpace J vmin vmax} (hg : 0 ≤ g) :
    0 ≤ transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g := by
  have hxi_nn : 0 ≤ xiEndCLM hvmin hl hl_bdd hcoeff 0 g := by
    rw [lp.nonneg_iff] at hg ⊢
    intro j; rw [← Lp.coeFn_nonneg]
    filter_upwards [xiEndCLM_coeFn hvmin hl hl_bdd hcoeff 0 g j,
      (Lp.coeFn_nonneg (g j)).mpr (hg j)] with v hv_eq hgv
    rw [hv_eq, Pi.zero_apply]; exact mul_nonneg (Real.exp_nonneg _) hgv
  have h1 : 0 ≤ routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g := by
    rw [routingXiCLM_apply]
    exact routingCLM_nonneg hM hM_pos hxi_nn
  rw [lp.nonneg_iff] at h1 ⊢
  intro j
  rw [transmissionOp_apply, stieltjesExpCLM_def]
  exact invVelCLM_nonneg hvmin hv
    (integral_smul_delayVectorMeasure_nonneg (fun k ↦ (hr k).le) hη.bv hη_pos j
      measurableSet_Icc
      (by simp only [zero_mul, Real.exp_zero]; exact integrableOn_const (measure_ne_top _ _))
      (fun _ _ ↦ Real.exp_nonneg _)
      (fluxScatterCLM_nonneg hvmin hv hcoeff.β_memLp_top hcoeff.β_nonneg j (h1 j)))

/-! ### 2. Laplace–Stieltjes Decay: Sharp Positive Theorem, Strong Convergence, Counterexample -/

private lemma clampedEta_variation_Ioc_le {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (j : J)
    {ε : ℝ} (hε : 0 < ε) :
    (delayVectorMeasure η r j).variation (Set.Ioc (-ε) 0) ≤
      eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0) := by
  have hbv_cl := boundedVariationOn_clampedEta_univ (hr j).le (hη.bv j)
  rw [delayVectorMeasure_eq_vectorMeasure (hr j).le (hη.bv j)]
  have hsplit : Set.Ioc (-ε) 0 = Set.Ioo (-ε) 0 ∪ {(0 : ℝ)} := by
    ext θ; simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; rcases h2.lt_or_eq with h | rfl
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr rfl
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨by linarith, le_rfl⟩
  have hdisj : Disjoint (Set.Ioo (-ε) 0) {(0 : ℝ)} :=
    disjoint_singleton_right.mpr (fun h ↦ lt_irrefl (0 : ℝ) h.2)
  have hsing : hbv_cl.vectorMeasure.variation {(0 : ℝ)} = 0 := by
    rw [BoundedVariationOn.variation_vectorMeasure_singleton, rightLim_clampedEta_zero η (hr j).le,
      leftLim_clampedEta hr hη j 0, clampedEta_of_mem_Icc η r j ⟨neg_nonpos.mpr (hr j).le, le_rfl⟩,
      sub_self, eNorm_zero]
  rw [hsplit, measure_union hdisj (measurableSet_singleton _), hsing, add_zero]
  exact (hbv_cl.variation_vectorMeasure_Ioo_le).trans (eVariationOn.mono _ Ioo_subset_Icc_self)

private lemma norm_stieltjesExpCLM_le_split {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (j : J)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) :
    ‖stieltjesExpCLM η r j lam‖ ≤
      (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal +
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal * Real.exp (-(lam * ε)) := by
  let μ := delayVectorMeasure η r j
  have hBl : ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by simp [norm_smul]
  have hvar_cl_fin : eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0) < ⊤ :=
    (eVariationOn.mono _ (subset_univ _)).trans_lt
      (lt_top_iff_ne_top.mpr (boundedVariationOn_clampedEta_univ (hr j).le (hη.bv j)))
  have hnorm2_bound : ‖∫ᵛ θ in Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0,
      Real.exp (lam * θ) ∂•μ‖ ≤
      (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal := by
    have h1 := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ) (B := lsmul ℝ ℝ)
      (f := fun θ : ℝ ↦ Real.exp (lam * θ))
      (s := Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0) (C := 1) fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hlam hθ.1.2
    have hvar_eq : μ.variation.real (Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0) ≤
        (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal :=
      ENNReal.toReal_mono hvar_cl_fin.ne
        ((measure_mono inter_subset_right).trans (clampedEta_variation_Ioc_le hr hη j hε))
    refine h1.trans ?_
    calc 1 * ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
          (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
          (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ *
          μ.variation.real (Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0)
        ≤ 1 * 1 * (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBl zero_le_one) hvar_eq
            ENNReal.toReal_nonneg (by positivity)
      _ = (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal := by ring
  rcases lt_or_ge (r j) ε with hrε | hεr
  · have hsub : Set.Icc (-(r j)) 0 = Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0 := by
      ext θ; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      exact ⟨fun h ↦ ⟨h, ⟨by linarith [h.1, hrε], h.2⟩⟩, fun h ↦ h.1⟩
    rw [stieltjesExpCLM_def, hsub]
    refine hnorm2_bound.trans (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg
      (Real.exp_nonneg _)))
  · have hIcc_split : Set.Icc (-(r j)) 0 = Set.Icc (-(r j)) (-ε) ∪ Set.Ioc (-ε) 0 := by
      ext θ; simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; rcases le_or_gt θ (-ε) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (neg_nonpos.mpr hε.le)⟩
        · exact ⟨by linarith, h2⟩
    have hdisj : Disjoint (Set.Icc (-(r j)) (-ε)) (Set.Ioc (-ε) 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hint_s : ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ Set.Icc (-(r j)) 0 →
        μ.IntegrableOn (fun θ : ℝ ↦ Real.exp (lam * θ)) s := fun {s} hs_meas hs ↦ by
      rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
        VectorMeasure.variation_restrict hs_meas]
      exact MeasureTheory.IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) 1
        ((ae_restrict_mem hs_meas).mono fun θ hθ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hlam (hs hθ).2)
    have hsub1 : Set.Icc (-(r j)) (-ε) ⊆ Set.Icc (-(r j)) 0 :=
      fun _ h ↦ ⟨h.1, h.2.trans (neg_nonpos.mpr hε.le)⟩
    have hsub2 : Set.Ioc (-ε) 0 ⊆ Set.Icc (-(r j)) 0 :=
      fun _ h ↦ ⟨by linarith [h.1, hεr], h.2⟩
    have hnorm1 : ‖∫ᵛ θ in Set.Icc (-(r j)) (-ε), Real.exp (lam * θ) ∂•μ‖ ≤
        (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal * Real.exp (-(lam * ε)) := by
      have h1 := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ) (B := lsmul ℝ ℝ)
        (f := fun θ ↦ Real.exp (lam * θ)) (s := Set.Icc (-(r j)) (-ε))
        (C := Real.exp (-(lam * ε))) fun θ hθ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine Real.exp_le_exp.mpr ?_
          linarith [mul_le_mul_of_nonneg_left hθ.2 hlam]
      have hvar_j : μ.variation.real (Set.Icc (-(r j)) (-ε)) ≤
          (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal :=
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
          (ENNReal.toReal_mono (hη.bv j)
            (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))
      refine h1.trans ?_
      calc Real.exp (-(lam * ε)) * ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
              (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
              (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ *
            μ.variation.real (Set.Icc (-(r j)) (-ε))
          ≤ Real.exp (-(lam * ε)) * 1 * (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal :=
            mul_le_mul (mul_le_mul_of_nonneg_left hBl (Real.exp_nonneg _)) hvar_j
              ENNReal.toReal_nonneg (mul_nonneg (Real.exp_nonneg _) zero_le_one)
        _ = (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal * Real.exp (-(lam * ε)) := by ring
    have hnorm2 : ‖∫ᵛ θ in Set.Ioc (-ε) 0, Real.exp (lam * θ) ∂•μ‖ ≤
        (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal := by
      have heq : Set.Ioc (-ε) 0 = Set.Icc (-(r j)) 0 ∩ Set.Ioc (-ε) 0 := by
        ext θ; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
        exact ⟨fun h ↦ ⟨hsub2 h, h⟩, fun h ↦ h.2⟩
      rw [heq]; exact hnorm2_bound
    rw [stieltjesExpCLM_def]
    nth_rw 1 [hIcc_split]
    rw [VectorMeasure.setIntegral_union hdisj measurableSet_Icc measurableSet_Ioc
        (hint_s measurableSet_Icc hsub1) (hint_s measurableSet_Ioc hsub2)]
    exact (norm_add_le _ _).trans (by linarith [hnorm1, hnorm2])

/-- **Uniform Laplace–Stieltjes variation decay (sharp repair of Appendix Lemma A.2)**:
if $\overline{\mathrm{Var}} < \infty$ and the clamped extension `clampedEta η r j` is uniformly
left-continuous in variation at $0$, then
$\sup_{j \in J} \| \int_{-r_j}^0 e^{\lambda \theta}\,d\eta_j(\theta) \| \to 0$ as
$\lambda \to +\infty$. -/
theorem tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous {J : Type*} {r : J → ℝ}
    {vmin vmax : ℝ} (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (hunif : ∀ δ₀ > 0, ∃ ε > 0, ∀ j : J,
      (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal ≤ δ₀) :
    Tendsto (fun lam : ℝ ↦ ⨆ j : J, ‖stieltjesExpCLM η r j lam‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  rcases isEmpty_or_nonempty J with _ | hJ
  · refine ⟨0, fun lam _ ↦ ?_⟩
    simp [hε₀]
  obtain ⟨ε, hε, hvar_ε⟩ := hunif (ε₀ / 2) (half_pos hε₀)
  let Vbar := varSup η r
  have hVbar_nn : 0 ≤ Vbar := le_trans ENNReal.toReal_nonneg (le_varSup hvar_bdd hJ.some)
  rcases eq_or_lt_of_le hVbar_nn with hV0 | hVpos
  · refine ⟨0, fun lam hlam ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    have hsup_le : (⨆ j : J, ‖stieltjesExpCLM η r j lam‖) ≤ ε₀ / 2 := by
      refine ciSup_le fun j ↦ ?_
      calc ‖stieltjesExpCLM η r j lam‖
          ≤ (eVariationOn (clampedEta η r j) (Set.Icc (-ε) 0)).toReal +
            (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal * Real.exp (-(lam * ε)) :=
            norm_stieltjesExpCLM_le_split hr hη j hε hlam
        _ ≤ ε₀ / 2 + Vbar * Real.exp (-(lam * ε)) := by
            gcongr
            · exact hvar_ε j
            · exact le_varSup hvar_bdd j
        _ = ε₀ / 2 := by rw [← hV0, zero_mul, add_zero]
    exact hsup_le.trans_lt (half_lt_self hε₀)
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ Vbar * Real.exp (-(L * ε)) < ε₀ / 2 := by
      let L := max 0 (Real.log (4 * Vbar / ε₀) / ε)
      refine ⟨L, le_max_left _ _, ?_⟩
      have harg : Real.log (4 * Vbar / ε₀) ≤ L * ε := by
        rw [← div_le_iff₀ hε]
        exact le_max_right _ _
      calc Vbar * Real.exp (-(L * ε))
          ≤ Vbar * Real.exp (-Real.log (4 * Vbar / ε₀)) := by gcongr
        _ = Vbar * (ε₀ / (4 * Vbar)) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ = ε₀ / 4 := by field_simp [hVpos.ne']
        _ < ε₀ / 2 := by linarith
    refine ⟨L, fun lam hlam ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    have hsup_le : (⨆ j : J, ‖stieltjesExpCLM η r j lam‖) ≤ ε₀ / 2 + Vbar * Real.exp (-(L * ε)) :=
      ciSup_le fun j ↦
        (norm_stieltjesExpCLM_le_split hr hη j hε (hL.1.trans hlam)).trans <|
          add_le_add (hvar_ε j) (mul_le_mul (le_varSup hvar_bdd j)
            (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlam hε.le)))
            (Real.exp_nonneg _) hVbar_nn)
    linarith

/-- **Finite-index corollary of uniform Laplace–Stieltjes decay**: whenever `J` is finite,
`DelayMeasureAssumptions r vmin vmax η` implies uniform decay of `⨆ j, ‖stieltjesExpCLM η r j λ‖`
to `0` as `λ → +∞`. -/
theorem tendsto_stieltjesExpCLM_zero_of_finite {J : Type*} [Finite J] {r : J → ℝ}
    {vmin vmax : ℝ} (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) :
    Tendsto (fun lam : ℝ ↦ ⨆ j : J, ‖stieltjesExpCLM η r j lam‖) atTop (𝓝 0) := by
  have : Fintype J := Fintype.ofFinite J
  have hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal) := Set.Finite.bddAbove (Set.finite_range _)
  refine tendsto_stieltjesExpCLM_zero_of_uniform_left_continuous hr hη hvar_bdd ?_
  intro δ₀ hδ₀
  have hj : ∀ j : J, ∃ εj > 0, (eVariationOn (clampedEta η r j) (Set.Icc (-εj) 0)).toReal ≤ δ₀ := by
    intro j
    have hbv_cl := boundedVariationOn_clampedEta_univ (hr j).le (hη.bv j)
    have hcont : ContinuousWithinAt (clampedEta η r j) (Set.univ ∩ Set.Iic 0) 0 := by
      have hIic : Set.Iic (0 : ℝ) = insert (0 : ℝ) (Set.Iio 0) := by
        ext x; simp [le_iff_lt_or_eq]
      rw [univ_inter, hIic, continuousWithinAt_insert_self]
      change Tendsto (clampedEta η r j) (𝓝[Set.Iio 0] 0) (𝓝 (clampedEta η r j 0))
      rw [← leftLim_clampedEta hr hη j 0]
      exact hbv_cl.tendsto_leftLim 0
    have ht := hbv_cl.tendsto_eVariationOn_Icc_zero_left hcont
    simp_rw [univ_inter] at ht
    have ht_real : Tendsto (fun y : ℝ ↦ (eVariationOn (clampedEta η r j) (Set.Icc y 0)).toReal)
        (𝓝[<] 0) (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ht.mono_left (nhdsWithin_mono (0 : ℝ) (subset_univ (Set.Iio (0 : ℝ)))))
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h1
    obtain ⟨a, ha_le, ha_neg⟩ := (ht_real.eventually (Iic_mem_nhds hδ₀)
      |>.and self_mem_nhdsWithin).exists
    exact ⟨-a, neg_pos.mpr ha_neg, by simpa using ha_le⟩
  choose εj hεj_pos hεj_le using hj
  rcases isEmpty_or_nonempty J with _ | hJ
  · exact ⟨1, one_pos, fun j ↦ IsEmpty.elim inferInstance j⟩
  let ε := (Finset.univ : Finset J).inf' Finset.univ_nonempty εj
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hεj_pos j
  refine ⟨ε, hε_pos, fun j ↦ ?_⟩
  have hε_le_j : ε ≤ εj j := Finset.inf'_le εj (Finset.mem_univ j)
  have hfin : eVariationOn (clampedEta η r j) (Set.Icc (-(εj j)) 0) < ⊤ :=
    (eVariationOn.mono _ (subset_univ _)).trans_lt
      (lt_top_iff_ne_top.mpr (boundedVariationOn_clampedEta_univ (hr j).le (hη.bv j)))
  exact (ENNReal.toReal_mono hfin.ne
    (eVariationOn.mono _ (Set.Icc_subset_Icc_left (neg_le_neg hε_le_j)))).trans (hεj_le j)

/-- **Unconditional strong convergence of `stieltjesExpCLM`** for each `j ∈ J`:
`‖stieltjesExpCLM η r j lam‖ → 0` as `lam → +∞` under `DelayMeasureAssumptions` alone. -/
theorem tendsto_stieltjesExpCLM_zero_strong {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (j : J) :
    Tendsto (fun lam : ℝ ↦ ‖stieltjesExpCLM η r j lam‖) atTop (𝓝 0) := by
  let r1 : Unit → ℝ := fun _ ↦ r j
  let η1 : Unit → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) := fun _ ↦ η j
  have hbv1 : ∀ _ : Unit, BoundedVariationOn (η1 ()) (Set.Icc (-(r1 ())) 0) := fun _ ↦ hη.bv j
  have h1 := tendsto_stieltjesExpCLM_zero_of_finite (J := Unit) (r := r1)
    (fun _ ↦ hr j) ⟨hbv1, fun _ θ₀ hθ₀ ↦ hη.left_continuous j θ₀ hθ₀⟩
  have heq : ∀ lam : ℝ,
      (⨆ i : Unit, ‖stieltjesExpCLM η1 r1 i lam‖) = ‖stieltjesExpCLM η r j lam‖ := fun lam ↦ by
    have hci : (⨆ i : Unit, ‖stieltjesExpCLM η1 r1 i lam‖) = ‖stieltjesExpCLM η1 r1 () lam‖ :=
      ciSup_unique
    rw [hci]
    have hmeas : delayVectorMeasure η1 r1 () = delayVectorMeasure η r j := by
      rw [delayVectorMeasure_eq_vectorMeasure (hr j).le (hbv1 ()) (η := η1) (r := r1) (j := ()),
        delayVectorMeasure_eq_vectorMeasure (hr j).le (hη.bv j) (η := η) (r := r) (j := j)]
      have h_cl_eq : clampedEta η1 r1 () = clampedEta η r j := by
        ext1 θ; simp only [clampedEta_def, η1, r1]
      apply VectorMeasure.ext_of_Icc
      intro a b hab
      rw [BoundedVariationOn.vectorMeasure_Icc _ hab, BoundedVariationOn.vectorMeasure_Icc _ hab,
        h_cl_eq]
    rw [stieltjesExpCLM_def, stieltjesExpCLM_def, hmeas]
  exact h1.congr heq

/-- **Unconditional strong convergence of `delayExpCLM`**: under `DelayMeasureAssumptions`,
for every `h ∈ JunctionSpace`, `‖delayExpCLM ... lam h‖ → 0` as `lam → +∞`. -/
theorem tendsto_delayExpCLM_zero_strong {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (h : JunctionSpace J vmin vmax) :
    Tendsto (fun lam : ℝ ↦ ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h‖)
      atTop (𝓝 0) := by
  let C_sc := betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin)
  let Vbar := varSup η r
  have h_norm : ∀ lam : ℝ,
      ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h‖ =
        ∑' j : J, ‖invVelCLM hvmin hv
          (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j)))‖ := fun lam ↦ by
    simpa [ENNReal.toReal_one, delayExpCLM_apply] using
      (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
        (delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h)).tsum_eq.symm
  simp_rw [h_norm]
  have hbound : ∀ (lam : ℝ) (j : J), 0 ≤ lam →
      ‖invVelCLM hvmin hv (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j)))‖ ≤
        (Vbar * C_sc) * ‖h j‖ := fun lam j hlam ↦ by
    refine ((invVelCLM hvmin hv).le_opNorm _).trans ?_
    have hst : ‖stieltjesExpCLM η r j lam‖ ≤ Vbar := by
      have hBl : ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
          (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
          (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by simp [norm_smul]
      rw [stieltjesExpCLM_def]
      refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const
        (μ := delayVectorMeasure η r j) (B := lsmul ℝ ℝ) (s := Set.Icc (-(r j)) 0)
        (C := 1) fun θ hθ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hθ.2)).trans ?_
      have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤ Vbar :=
        ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
          (ENNReal.toReal_mono (hη.bv j)
            (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
          (le_varSup hvar_bdd j)
      calc 1 * ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
            (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
            (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ *
            (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0)
          ≤ 1 * 1 * Vbar := mul_le_mul (mul_le_mul_of_nonneg_left hBl zero_le_one) hvar_j
            ENNReal.toReal_nonneg (by positivity)
        _ = Vbar := by ring
    have hfs := (fluxScatterCLM hvmin hv hβ j).le_opNorm (h j) |>.trans
      (mul_le_mul_of_nonneg_right (norm_fluxScatterCLM_le hvmin hv hβ hβ_bdd j) (norm_nonneg _))
    have hmid : ‖stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))‖ ≤
        Vbar * (betaSup vmin vmax β * vmax * (vmax - vmin) * ‖h j‖) :=
      ((stieltjesExpCLM η r j lam).le_opNorm _).trans
        (mul_le_mul hst hfs (norm_nonneg _)
          (le_trans ENNReal.toReal_nonneg (le_varSup hvar_bdd j)))
    refine (mul_le_mul (norm_invVelCLM_le hvmin hv) hmid (norm_nonneg _)
      (inv_nonneg.mpr hvmin.le)).trans_eq ?_
    dsimp [C_sc]; ring
  have hsum_h : Summable (fun j : J ↦ (Vbar * C_sc) * ‖h j‖) := by
    have hs : Summable (fun j : J ↦ ‖h j‖) := by
      simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h).summable
    exact hs.mul_left (Vbar * C_sc)
  have h_tend_j : ∀ j : J,
      Tendsto (fun lam : ℝ ↦ ‖invVelCLM hvmin hv
          (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j)))‖)
        atTop (𝓝 0) := fun j ↦ by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun lam ↦ ((invVelCLM hvmin hv).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((stieltjesExpCLM η r j lam).le_opNorm _) (norm_nonneg _))) ?_
    simpa only [zero_mul, mul_zero] using (tendsto_const_nhds (x := ‖invVelCLM hvmin hv‖)).mul
      ((tendsto_stieltjesExpCLM_zero_strong hr hη j).mul_const
        ‖fluxScatterCLM hvmin hv hβ j (h j)‖)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum_h h_tend_j
    (eventually_ge_atTop (0 : ℝ) |>.mono fun lam hlam j ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound lam j hlam)

private noncomputable def cexEta (j : ℕ) (θ : ℝ) :
    VelocitySpace 1 2 →L[ℝ] VelocitySpace 1 2 :=
  Real.exp (((j : ℝ) + 1) * θ) • ContinuousLinearMap.id ℝ (VelocitySpace 1 2)

private noncomputable def clampedExp (lam θ : ℝ) : ℝ :=
  Real.exp (lam * max (-1) (min 0 θ))

private lemma clampedExp_continuous (lam : ℝ) : Continuous (clampedExp lam) := by
  unfold clampedExp; fun_prop

private lemma clampedExp_bv {lam : ℝ} (hlam : 0 < lam) :
    BoundedVariationOn (clampedExp lam) Set.univ := by
  have h_mono : MonotoneOn (clampedExp lam) Set.univ := fun θ₁ _ θ₂ _ h12 ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (max_le_max_left _ (min_le_min_left _ h12)) hlam.le)
  refine h_mono.boundedVariationOn (C := 1) fun θ _ ↦ ?_
  dsimp only [clampedExp]
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero, Real.exp_le_exp]
  exact mul_nonpos_of_nonneg_of_nonpos hlam.le (max_le (by norm_num) (min_le_left _ _))

private noncomputable def clampedExpMeas (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-1) 0)).withDensity
    (fun θ ↦ ENNReal.ofReal (lam * Real.exp (lam * θ)))

private lemma clampedExpMeas_isFinite (lam : ℝ) : IsFiniteMeasure (clampedExpMeas lam) :=
  MeasureTheory.isFiniteMeasure_withDensity_ofReal
    ((Continuous.integrableOn_Icc (Continuous.mul continuous_const
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))) :
        IntegrableOn (fun θ : ℝ ↦ lam * Real.exp (lam * θ)) (Set.Icc (-1) 0) volume
      ).hasFiniteIntegral)

private lemma clampedExp_vectorMeasure_eq {lam : ℝ} (hlam : 0 < lam) :
    (clampedExp_bv hlam).vectorMeasure =
      @Measure.toSignedMeasure ℝ _ (clampedExpMeas lam) (clampedExpMeas_isFinite lam) := by
  let +nondep : IsFiniteMeasure (clampedExpMeas lam) := clampedExpMeas_isFinite lam
  apply VectorMeasure.ext_of_Icc
  intro x y hxy
  have hf_l : Function.leftLim (clampedExp lam) x = clampedExp lam x :=
    (clampedExp_continuous lam).continuousAt.continuousWithinAt.leftLim_eq
  have hf_r : Function.rightLim (clampedExp lam) y = clampedExp lam y :=
    (clampedExp_continuous lam).continuousAt.continuousWithinAt.rightLim_eq
  rw [BoundedVariationOn.vectorMeasure_Icc (clampedExp_bv hlam) hxy, hf_l, hf_r,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc, Measure.real_def]
  have h_en : clampedExpMeas lam (Set.Icc x y) =
      ENNReal.ofReal (clampedExp lam y - clampedExp lam x) := by
    rw [clampedExpMeas, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have h_nn : ∀ θ : ℝ, 0 ≤ lam * Real.exp (lam * θ) :=
      fun θ ↦ mul_nonneg hlam.le (Real.exp_nonneg _)
    have h_lint : (∫⁻ θ in Set.Icc x y ∩ Set.Icc (-1) 0,
        ENNReal.ofReal (lam * Real.exp (lam * θ))) =
        ENNReal.ofReal (∫ θ in Set.Icc x y ∩ Set.Icc (-1) 0, lam * Real.exp (lam * θ)) :=
      (ofReal_integral_eq_lintegral_ofReal
        ((Continuous.integrableOn_Icc (by fun_prop)).mono_set inter_subset_right)
        (ae_of_all _ h_nn)).symm
    rw [h_lint]
    congr 1
    have h_eq_iv : Set.Icc x y ∩ Set.Icc (-1) 0 = Set.Icc (max (-1) x) (min 0 y) := by
      ext θ; simp only [mem_inter_iff, mem_Icc]; exact ⟨fun h ↦
        ⟨max_le h.2.1 h.1.1, le_min h.2.2 h.1.2⟩,
        fun h ↦ ⟨⟨(le_max_right _ _).trans h.1, h.2.trans (min_le_right _ _)⟩,
          ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩⟩⟩
    rw [h_eq_iv]
    rcases le_or_gt (max (-1) x) (min 0 y) with hle | hgt
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      have hd : ∀ θ ∈ Set.uIcc (max (-1) x) (min 0 y),
          HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * θ)) θ :=
        fun θ _ ↦ by
          have h1 := ((hasDerivAt_id θ).const_mul lam).exp
          simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp only [clampedExp]
      have hx_max : max (-1) (min 0 x) = max (-1) x := by
        have hx_le0 : x ≤ 0 := by linarith [le_max_right (-1 : ℝ) x, hle, min_le_left (0 : ℝ) y]
        rw [min_eq_right hx_le0]
      have hy_min : max (-1) (min 0 y) = min 0 y :=
        max_eq_right (le_trans (le_max_left _ _) hle)
      rw [hx_max, hy_min]
    · have h_empty : Set.Icc (max (-1) x) (min 0 y) = ∅ := Set.Icc_eq_empty_of_lt hgt
      rw [h_empty, setIntegral_empty]
      have h_eq_cl : max (-1) (min 0 y) = max (-1) (min 0 x) := by
        rcases le_or_gt y (-1) with hy1 | hy1
        · have hx1 : x ≤ -1 := hxy.trans hy1
          rw [min_eq_right (hy1.trans (by norm_num)), min_eq_right (hx1.trans (by norm_num)),
            max_eq_left hy1, max_eq_left hx1]
        · have hy0 : 0 ≤ y := by
            by_contra hy_neg; push Not at hy_neg
            rw [min_eq_right hy_neg.le] at hgt
            rcases lt_max_iff.mp hgt with hlt1 | hlt2 <;> linarith
          have hx0 : 0 ≤ x := by
            by_contra hx_neg; push Not at hx_neg
            rw [min_eq_left hy0] at hgt
            rcases lt_max_iff.mp hgt with hlt1 | hlt2 <;> linarith
          rw [min_eq_left hy0, min_eq_left hx0]
      rw [show clampedExp lam y - clampedExp lam x = 0 from
        sub_eq_zero.mpr (congrArg (fun t ↦ Real.exp (lam * t)) h_eq_cl)]
  rw [h_en, ENNReal.toReal_ofReal (sub_nonneg.mpr (by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (max_le_max_left _ (min_le_min_left _ hxy)) hlam.le))]

private lemma integral_lam_exp_mul_exp {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    (∫ θ in Set.Icc (-1) 0, lam * Real.exp (lam * θ) * Real.exp (c * θ)) =
      lam / (lam + c) * (1 - Real.exp (-(lam + c))) := by
  have ha_pos : 0 < lam + c := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  have hfn : (fun θ : ℝ ↦ lam * Real.exp (lam * θ) * Real.exp (c * θ)) =
      fun θ : ℝ ↦ (lam / (lam + c)) * ((lam + c) * Real.exp ((lam + c) * θ)) := funext fun θ ↦ by
    have hex : Real.exp (lam * θ) * Real.exp (c * θ) = Real.exp ((lam + c) * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc lam * Real.exp (lam * θ) * Real.exp (c * θ)
        = lam * (Real.exp (lam * θ) * Real.exp (c * θ)) := by ring
      _ = lam * Real.exp ((lam + c) * θ) := by rw [hex]
      _ = (lam / (lam + c)) * ((lam + c) * Real.exp ((lam + c) * θ)) := by
          field_simp [ha_pos.ne']
  rw [hfn, intervalIntegral.integral_const_mul]
  have hd : ∀ θ ∈ Set.uIcc (-1 : ℝ) 0,
      HasDerivAt (fun s : ℝ ↦ Real.exp ((lam + c) * s))
        ((lam + c) * Real.exp ((lam + c) * θ)) θ := fun θ _ ↦ by
    have h1 := ((hasDerivAt_id θ).const_mul (lam + c)).exp
    simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [mul_zero]

private lemma stieltjesExpCLM_exp_id (j : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hbv : ∀ k : ℕ, BoundedVariationOn (cexEta k) (Set.Icc (-(1 : ℝ)) 0)) :
    stieltjesExpCLM cexEta (fun _ ↦ (1 : ℝ)) j lam =
      (((j : ℝ) + 1) / (lam + (j : ℝ) + 1) * (1 - Real.exp (-(lam + (j : ℝ) + 1)))) •
        ContinuousLinearMap.id ℝ (VelocitySpace 1 2) := by
  let c : ℝ := (j : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  have ha_pos : 0 < lam + c := by linarith
  have hf_cl_bv := clampedExp_bv hlam
  have hbv_cl := boundedVariationOn_clampedEta_univ
    (η := cexEta) (r := fun _ ↦ (1 : ℝ)) (j := j) one_pos.le (hbv j)
  have h_ibp := BoundedVariationOn.setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub
    hf_cl_bv hbv_cl (a := (-1 : ℝ)) (b := 0) (by norm_num)
  have hf_left_eq : Function.leftLim (clampedExp lam) = clampedExp lam :=
    funext fun θ ↦ (clampedExp_continuous lam).continuousAt.continuousWithinAt.leftLim_eq
  have hf_right_eq : Function.rightLim (clampedExp lam) = clampedExp lam :=
    funext fun θ ↦ (clampedExp_continuous lam).continuousAt.continuousWithinAt.rightLim_eq
  have hη_cont : ∀ k : ℕ, Continuous (cexEta k) := fun k ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hη_clamp_cont : Continuous (clampedEta cexEta (fun _ ↦ (1 : ℝ)) j) := by
    have hclamp : Continuous (fun θ : ℝ ↦ max (-((fun _ : ℕ ↦ (1 : ℝ)) j)) (min 0 θ)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hcl_eq : clampedEta cexEta (fun _ ↦ (1 : ℝ)) j =
        fun θ : ℝ ↦ cexEta j (max (-((fun _ : ℕ ↦ (1 : ℝ)) j)) (min 0 θ)) :=
      funext fun θ ↦ clampedEta_def _ _ _ _
    rw [hcl_eq]
    exact (hη_cont j).comp hclamp
  have hη_left_eq : ∀ θ : ℝ, Function.leftLim (clampedEta cexEta (fun _ ↦ (1 : ℝ)) j) θ =
      clampedEta cexEta (fun _ ↦ (1 : ℝ)) j θ :=
    fun θ ↦ hη_clamp_cont.continuousAt.continuousWithinAt.leftLim_eq
  have hη_right_eq : ∀ θ : ℝ, Function.rightLim (clampedEta cexEta (fun _ ↦ (1 : ℝ)) j) θ =
      clampedEta cexEta (fun _ ↦ (1 : ℝ)) j θ :=
    fun θ ↦ hη_clamp_cont.continuousAt.continuousWithinAt.rightLim_eq
  have hcongr_l : stieltjesExpCLM cexEta (fun _ ↦ (1 : ℝ)) j lam =
      ∫ᵛ θ in Set.Icc (-1) 0, (clampedExp lam).leftLim θ ∂•hbv_cl.vectorMeasure := by
    rw [stieltjesExpCLM_def,
      delayVectorMeasure_eq_vectorMeasure (η := cexEta) (r := fun _ ↦ (1 : ℝ)) (j := j)
        one_pos.le (hbv j)]
    refine VectorMeasure.setIntegral_congr_fun fun θ hθ ↦ ?_
    rw [hf_left_eq]; dsimp only [clampedExp]; rw [min_eq_right hθ.2, max_eq_right hθ.1]
  have h_right_term : (∫ᵛ θ in Set.Icc (-1) 0,
        Function.rightLim (clampedEta cexEta (fun _ ↦ (1 : ℝ)) j) θ ∂<•hf_cl_bv.vectorMeasure) =
      (∫ θ in Set.Icc (-1) 0, lam * Real.exp (lam * θ) * Real.exp (c * θ)) •
        ContinuousLinearMap.id ℝ (VelocitySpace 1 2) := by
    let +nondep : IsFiniteMeasure (clampedExpMeas lam) := clampedExpMeas_isFinite lam
    have h_cl_eq : EqOn (Function.rightLim (clampedEta cexEta (fun _ ↦ (1 : ℝ)) j))
        (fun θ ↦ Real.exp (c * θ) • ContinuousLinearMap.id ℝ (VelocitySpace 1 2))
        (Set.Icc (-1) 0) := fun θ hθ ↦ by
      rw [hη_right_eq θ, clampedEta_of_mem_Icc cexEta (fun _ ↦ (1 : ℝ)) j hθ]; rfl
    rw [VectorMeasure.setIntegral_congr_fun h_cl_eq, clampedExp_vectorMeasure_eq hlam,
      VectorMeasure.setIntegral_toSignedMeasure measurableSet_Icc,
      integral_smul_const, clampedExpMeas,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (show AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (lam * Real.exp (lam * θ)))
            ((volume.restrict (Set.Icc (-1) 0)).restrict (Set.Icc (-1) 0)) from
          (Continuous.mul continuous_const
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).measurable.ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
        (fun θ : ℝ ↦ Real.exp (c * θ)) measurableSet_Icc]
    refine congrArg (· • ContinuousLinearMap.id ℝ (VelocitySpace 1 2)) ?_
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
    refine setIntegral_congr_fun (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 0))
      fun θ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hlam.le (Real.exp_nonneg _)), smul_eq_mul]
  have h_bdy0 : clampedExp lam 0 • cexEta j 0 =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (VelocitySpace 1 2) := by
    dsimp only [clampedExp, cexEta]
    rw [min_self (0 : ℝ), max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), mul_zero, mul_zero,
      Real.exp_zero, one_smul]
  have h_bdy1 : clampedExp lam (-1) • cexEta j (-1) =
      Real.exp (-(lam + c)) • ContinuousLinearMap.id ℝ (VelocitySpace 1 2) := by
    dsimp only [clampedExp, cexEta]
    rw [min_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_self (-1 : ℝ), mul_neg, mul_neg,
      mul_one, mul_one, smul_smul, ← Real.exp_add,
      show -lam + -c = -(lam + c) by ring]
  rw [hcongr_l, h_ibp, h_right_term, integral_lam_exp_mul_exp hlam hc_pos, hf_right_eq,
    hf_left_eq, hη_right_eq 0, hη_left_eq (-1),
    clampedEta_of_mem_Icc cexEta (fun _ ↦ (1 : ℝ)) j
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 0),
    clampedEta_of_mem_Icc cexEta (fun _ ↦ (1 : ℝ)) j
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 0),
    h_bdy0, h_bdy1, ← sub_smul, ← sub_smul]
  refine congrArg (· • ContinuousLinearMap.id ℝ (VelocitySpace 1 2)) ?_
  have h_lin : lam + c = lam + (j : ℝ) + 1 := by dsimp [c]; ring
  rw [h_lin]
  field_simp [show lam + (j : ℝ) + 1 ≠ 0 by linarith]
  ring

/-- **Counterexample to unamended Appendix Lemma A.2 (eq. `(A.6)`)**:
with $J = \mathbb{N}$, $r_j = 1$, $V = L^1(1, 2)$, and $\eta_j(\theta) := e^{(j+1)\theta} I_V$ on
$[-1, 0]$, all standing assumptions of Lemma A.2 hold (`DelayMeasureAssumptions`,
`IsPositiveStieltjesFamily`, $\bar{r} = 1 < \infty$, $\overline{\mathrm{Var}} \le 1 < \infty$),
yet for every $\lambda > 0$,
$\sup_{j \in \mathbb{N}} \|\int_{-r_j}^0 e^{\lambda \theta}\,d\eta_j(\theta)\|_{\mathcal{L}(V)}
= 1$,
so the supremum never tends to $0$ as $\lambda \to +\infty$. -/
theorem counterexample_appendix_uniform_stieltjes_decay :
    let vmin : ℝ := 1
    let vmax : ℝ := 2
    let r : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) :=
      fun j θ ↦ Real.exp (((j : ℝ) + 1) * θ) • ContinuousLinearMap.id ℝ _
    (∀ j : ℕ, 0 < r j) ∧
      DelayMeasureAssumptions r vmin vmax η ∧
      IsPositiveStieltjesFamily η r ∧
      BddAbove (Set.range fun j : ℕ ↦ (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal) ∧
      varSup η r ≤ 1 ∧
      ∀ lam : ℝ, 0 < lam → (⨆ j : ℕ, ‖stieltjesExpCLM η r j lam‖) = 1 := by
  intro vmin vmax r η
  have hnt : Nontrivial (VelocitySpace vmin vmax) := by
    have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 (velocityMeasure vmin vmax) := memLp_const 1
    refine ⟨⟨hmem.toLp _, 0, fun h0 ↦ ?_⟩⟩
    have hnorm : ‖hmem.toLp _‖ = 1 := by
      rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
        velocityMeasure_def]
      simp [vmin, vmax]; norm_num
    have h0' : ‖(0 : VelocitySpace vmin vmax)‖ = 0 := norm_zero
    rw [h0, h0'] at hnorm; norm_num at hnorm
  have hid_norm : ‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖ = 1 :=
    ContinuousLinearMap.norm_id
  have hvar_le_1 : ∀ j : ℕ, eVariationOn (η j) (Set.Icc (-1) 0) ≤ 1 := fun j ↦ by
    have hid_enorm : ‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (NNReal.coe_inj.mp (by rw [coe_nnNorm, hid_norm]; norm_num))
    have hη_mono : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
        edist (η j θ₁) (η j θ₂) =
          ENNReal.ofReal (Real.exp (((j : ℝ) + 1) * θ₂) - Real.exp (((j : ℝ) + 1) * θ₁)) :=
      fun θ₁ θ₂ h12 ↦ by
        rw [edist_comm, eDist_eq_eNorm_sub, ← sub_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left h12 (by positivity)))), hid_enorm, mul_one]
    simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
    rintro n u ⟨hu, hu_mem⟩
    have htele : ∀ k : ℕ,
        (∑ i ∈ Finset.range k, edist (η j (u (i + 1))) (η j (u i))) =
          ENNReal.ofReal (Real.exp (((j : ℝ) + 1) * u k) - Real.exp (((j : ℝ) + 1) * u 0)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, edist_comm, hη_mono (u k) (u (k + 1)) (hu (Nat.le_succ k)),
          ← ENNReal.ofReal_add
            (sub_nonneg.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hu (Nat.zero_le k)) (by positivity))))
            (sub_nonneg.mpr (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hu (Nat.le_succ k)) (by positivity))))]
        congr 1; simp only [Nat.succ_eq_add_one]; ring
    rw [htele n]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    simp only [ENNReal.toReal_one]
    have h0 : Real.exp (((j : ℝ) + 1) * u n) ≤ 1 := by
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hu_mem n).2)
    linarith [Real.exp_pos (((j : ℝ) + 1) * u 0)]
  have hbv : ∀ j : ℕ, BoundedVariationOn (η j) (Set.Icc (-1) 0) :=
    fun j ↦ ((hvar_le_1 j).trans_lt ENNReal.one_lt_top).ne
  refine ⟨fun _ ↦ one_pos, ⟨hbv, fun j θ₀ _ ↦ ?_⟩,
    (isPositiveStieltjesFamily_def η r).mpr fun j θ₁ θ₂ _ h12 _ w hw ↦ ?_,
    ⟨1, ?_⟩, ?_, fun lam hlam ↦ ?_⟩
  · exact ((Continuous.continuousAt (by fun_prop :
      Continuous fun θ : ℝ ↦ Real.exp (((j : ℝ) + 1) * θ))).smul
      continuousAt_const).continuousWithinAt
  · rw [sub_apply]
    change 0 ≤ (Real.exp (((j : ℝ) + 1) * θ₂) • ContinuousLinearMap.id ℝ _ w -
      Real.exp (((j : ℝ) + 1) * θ₁) • ContinuousLinearMap.id ℝ _ w)
    rw [← sub_smul, ContinuousLinearMap.id_apply]
    exact smul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h12 (by positivity)))) hw
  · rintro _ ⟨j, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hvar_le_1 j)).trans_eq ENNReal.toReal_one
  · rw [varSup_def]
    refine ciSup_le fun j ↦ ?_
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hvar_le_1 j)).trans_eq ENNReal.toReal_one
  · have hnorm_j : ∀ j : ℕ, ‖stieltjesExpCLM η r j lam‖ =
        ((j : ℝ) + 1) / (lam + (j : ℝ) + 1) * (1 - Real.exp (-(lam + (j : ℝ) + 1))) := by
      intro j
      have hη_eq : η = cexEta := rfl
      have hr_eq : r = fun _ ↦ (1 : ℝ) := rfl
      have hbv' : ∀ k : ℕ, BoundedVariationOn (cexEta k) (Set.Icc (-(1 : ℝ)) 0) := hbv
      rw [hη_eq, hr_eq, stieltjesExpCLM_exp_id j hlam hbv', norm_smul]
      rw [show ‖ContinuousLinearMap.id ℝ (VelocitySpace 1 2)‖ = 1 from hid_norm, mul_one,
        Real.norm_of_nonneg]
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      simpa [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith : -(lam + (j : ℝ) + 1) ≤ 0)
    simp_rw [hnorm_j]
    have hpt_le_one : ∀ k : ℕ,
        ((k : ℝ) + 1) / (lam + (k : ℝ) + 1) * (1 - Real.exp (-(lam + (k : ℝ) + 1))) ≤ 1 := by
      intro k
      have h1 : ((k : ℝ) + 1) / (lam + (k : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have h2_nn : 0 ≤ 1 - Real.exp (-(lam + (k : ℝ) + 1)) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -(lam + (k : ℝ) + 1) ≤ 0)]
      have h2 : 1 - Real.exp (-(lam + (k : ℝ) + 1)) ≤ 1 := by
        linarith [Real.exp_pos (-(lam + (k : ℝ) + 1))]
      exact (mul_le_of_le_one_left h2_nn h1).trans h2
    refine le_antisymm (ciSup_le hpt_le_one) ?_
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlim : Tendsto (fun j : ℕ ↦
        ((j : ℝ) + 1) / (lam + (j : ℝ) + 1) * (1 - Real.exp (-(lam + (j : ℝ) + 1))))
        atTop (𝓝 (1 * (1 - 0))) := by
      refine Tendsto.mul ?_ ((tendsto_const_nhds (x := (1 : ℝ))).sub ?_)
      · have hdiv : ∀ᶠ j : ℕ in atTop,
            ((j : ℝ) + 1) / (lam + (j : ℝ) + 1) =
              (1 + 1 / (j : ℝ)) / (lam / (j : ℝ) + 1 + 1 / (j : ℝ)) :=
          eventually_atTop.mpr ⟨1, fun j hj ↦ by
            have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj)
            field_simp [hjr]⟩
        refine Tendsto.congr' (EventuallyEq.symm hdiv) ?_
        have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hlam_inv : Tendsto (fun j : ℕ ↦ lam / (j : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hratio : Tendsto (fun j : ℕ ↦
            (1 + 1 / (j : ℝ)) / (lam / (j : ℝ) + 1 + 1 / (j : ℝ))) atTop
              (𝓝 ((1 + 0) / (0 + 1 + 0))) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
            ((hlam_inv.add (tendsto_const_nhds (x := (1 : ℝ)))).add hinv) (by norm_num)
        simpa only [add_zero, zero_add, div_one] using hratio
      · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_mono (fun j : ℕ ↦ by linarith [hlam]) tendsto_natCast_atTop_atTop))
    simp only [sub_zero, mul_one] at hlim
    obtain ⟨j, hj⟩ := (hlim.eventually (Metric.ball_mem_nhds 1 hδ)).exists
    have hj_le : 1 - δ < ((j : ℝ) + 1) / (lam + (j : ℝ) + 1) *
        (1 - Real.exp (-(lam + (j : ℝ) + 1))) := by
      rw [Real.dist_eq, abs_lt] at hj; linarith
    have hbdd : BddAbove (Set.range fun j : ℕ ↦
        ((j : ℝ) + 1) / (lam + (j : ℝ) + 1) * (1 - Real.exp (-(lam + (j : ℝ) + 1)))) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact hpt_le_one k⟩
    linarith [le_ciSup hbdd j]

/-! ### 3. Outflow Sharpness Counterexample for `R(λ, A)` (Appendix Lemma A.1) -/

private lemma integral_one_sub_exp_shift_Ioc {ε lam θ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hθ2 : θ ≤ -1 + ε) :
    (∫ σ in Set.Ioc θ (-1 + ε), (-ε⁻¹ * Real.exp ((σ + 1 - ε) * lam))) =
      -((lam * ε)⁻¹ * (1 - Real.exp ((θ + 1 - ε) * lam))) := by
  rw [← intervalIntegral.integral_of_le hθ2]
  have hd : ∀ x ∈ Set.uIcc θ (-1 + ε),
      HasDerivAt (fun s : ℝ ↦ -((lam * ε)⁻¹ * Real.exp ((s + 1 - ε) * lam)))
        (-ε⁻¹ * Real.exp ((x + 1 - ε) * lam)) x := fun x _ ↦ by
    have h_inner : HasDerivAt (fun s : ℝ ↦ (s + 1 - ε) * lam) lam x := by
      have h1 := ((hasDerivAt_id x).add_const (1 - ε)).mul_const lam
      simpa only [id_eq, one_mul, add_sub_assoc] using h1
    have h_exp := (h_inner.exp.const_mul (lam * ε)⁻¹).neg
    convert h_exp using 1
    field_simp [hlam.ne', hε.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hex0 : (-1 + ε + 1 - ε) * lam = 0 := by ring
  rw [hex0, Real.exp_zero, mul_one]
  ring

/-- **Sharpness counterexample to Appendix Lemma A.1
(eqs. `(A.1)–(A.2)`) on `J = ℕ`**: on the infinite kinetic transport network state space
$X = X^{\mathsf{e}} \times X^o$ ($J = \mathbb{N}$, $l_j = r_j = 1$,
$v_{\min} = 1$, $v_{\max} = 2$, $q_j = 0$, $\beta_j = 0$), all standing hypotheses of
Appendix Lemma A.1 hold (`KineticCoeffAssumptions`, $\bar{l}, \bar{r} < \infty$), yet for every
$\lambda > 0$ and every $c > 0$, there exists a state $\zeta = (0, \varphi) \in
D(A) := \ker G \subset D(\tilde{A})$ (supported on edge `0` and zero on `j ≥ 1`) such that
$z := (\lambda I - \tilde{A})\zeta \in X_+$ has $\|z\|_X = 1$, yet
$\|\zeta\|_X = \|R(\lambda, A) z\|_X < c$.
Hence $\inf_{z \in X_+, \|z\| = 1} \|R(\lambda, A) z\|_X = 0$, so the uniform lower bound
eq. `(A.2)` fails (the mass concentrated within distance $\varepsilon$ of the outflow boundary
$\theta = -r_0 = -1$ leaves the domain in time $\varepsilon$). -/
theorem counterexample_appendix_resolvent_lower_bound :
    let vmin : ℝ := 1
    let vmax : ℝ := 2
    let l : ℕ → ℝ := fun _ ↦ 1
    let r : ℕ → ℝ := fun _ ↦ 1
    let hl : ∀ j : ℕ, 0 < l j := fun _ ↦ one_pos
    let hr : ∀ j : ℕ, 0 < r j := fun _ ↦ one_pos
    let q : ℕ → ℝ × ℝ → ℝ := fun _ _ ↦ 0
    let β : ℕ → ℝ × ℝ → ℝ := fun _ _ ↦ 0
    ∃ hcoeff : KineticCoeffAssumptions l vmin vmax q β,
      BddAbove (Set.range l) ∧ BddAbove (Set.range r) ∧
      ∀ (lam : ℝ), 0 < lam → ∀ c > 0,
        ∃ ζ : (networkMaxOp hl hr hcoeff).domain,
          networkTraceG hl hr hcoeff ζ = 0 ∧
          0 ≤ (ζ : NetworkStateSpace ℕ l r vmin vmax) ∧
          0 ≤ lam • (ζ : NetworkStateSpace ℕ l r vmin vmax) - networkMaxOp hl hr hcoeff ζ ∧
          ‖lam • (ζ : NetworkStateSpace ℕ l r vmin vmax) - networkMaxOp hl hr hcoeff ζ‖ = 1 ∧
          ‖(ζ : NetworkStateSpace ℕ l r vmin vmax)‖ < c := by
  intro vmin vmax l r hl hr q β
  have hcoeff : KineticCoeffAssumptions l vmin vmax q β :=
    { q_measurable := fun _ ↦ aestronglyMeasurable_const
      q_bounded := ⟨0, 0, fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
      β_measurable := fun _ ↦ aestronglyMeasurable_const
      β_nonneg := fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl
      β_memLp_top := fun _ ↦ memLp_const 0 }
  refine ⟨hcoeff, ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩, ⟨1, by rintro _ ⟨_, rfl⟩; rfl⟩, ?_⟩
  intro lam hlam c hc
  let ε : ℝ := min (1 / 2) (c / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_c : ε < c := (min_le_right _ _).trans_lt (by linarith)
  have h_one_m : (-1 : ℝ) + ε < 0 := by linarith
  let φ0 : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ≤ -1 + ε then (lam * ε)⁻¹ * (1 - Real.exp ((p.1 + 1 - ε) * lam)) else 0
  let dφ0 : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ≤ -1 + ε then -(ε⁻¹ * Real.exp ((p.1 + 1 - ε) * lam)) else 0
  let z0 : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ -1 + ε then ε⁻¹ else 0
  have hφ0_meas : AEStronglyMeasurable φ0 (historyMeasure 1 vmin vmax) := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ -1 + ε} :=
      measurableSet_le measurable_fst measurable_const
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (lam * ε)⁻¹ * (1 - Real.exp ((p.1 + 1 - ε) * lam))).measurable.ite hm1
      measurable_const).aestronglyMeasurable
  have hdφ0_meas : AEStronglyMeasurable dφ0 (historyMeasure 1 vmin vmax) := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ -1 + ε} :=
      measurableSet_le measurable_fst measurable_const
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -(ε⁻¹ * Real.exp ((p.1 + 1 - ε) * lam))).measurable.ite hm1
      measurable_const).aestronglyMeasurable
  have hz0_meas : AEStronglyMeasurable z0 (historyMeasure 1 vmin vmax) := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ -1 + ε} :=
      measurableSet_le measurable_fst measurable_const
    exact (measurable_const.ite hm1 measurable_const).aestronglyMeasurable
  have hφ0_nn : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo (-1) 0 → 0 ≤ φ0 p ∧ φ0 p ≤ 1 := fun p hp ↦ by
    dsimp only [φ0]
    split_ifs with hle
    · have h_nonpos : (p.1 + 1 - ε) * lam ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
      have h1 : 0 ≤ 1 - Real.exp ((p.1 + 1 - ε) * lam) :=
        sub_nonneg.mpr (by simpa [Real.exp_zero] using Real.exp_le_exp.mpr h_nonpos)
      have h2 : 1 - Real.exp ((p.1 + 1 - ε) * lam) ≤ -((p.1 + 1 - ε) * lam) := by
        linarith [Real.add_one_le_exp ((p.1 + 1 - ε) * lam)]
      have h3 : -((p.1 + 1 - ε) * lam) ≤ lam * ε := by nlinarith [hp.1]
      refine ⟨mul_nonneg (by positivity) h1, ?_⟩
      calc (lam * ε)⁻¹ * (1 - Real.exp ((p.1 + 1 - ε) * lam))
          ≤ (lam * ε)⁻¹ * (lam * ε) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
        _ = 1 := inv_mul_cancel₀ (mul_pos hlam hε_pos).ne'
    · exact ⟨le_rfl, zero_le_one⟩
  have hφ0_mem : MemLp φ0 1 (historyMeasure 1 vmin vmax) := by
    refine MemLp.of_bound hφ0_meas 1 ?_
    filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp
    rw [Real.norm_of_nonneg (hφ0_nn p hp).1]; exact (hφ0_nn p hp).2
  have hdφ0_mem : MemLp dφ0 1 (historyMeasure 1 vmin vmax) := by
    refine MemLp.of_bound hdφ0_meas ε⁻¹ ?_
    filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp
    dsimp only [dφ0]
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))]
      have h_le1 : Real.exp ((p.1 + 1 - ε) * lam) ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le)
      calc ε⁻¹ * Real.exp ((p.1 + 1 - ε) * lam) ≤ ε⁻¹ * 1 := by gcongr
        _ = ε⁻¹ := mul_one _
    · rw [norm_zero]; exact inv_nonneg.mpr hε_pos.le
  have hz0_mem : MemLp z0 1 (historyMeasure 1 vmin vmax) :=
    MemLp.of_bound hz0_meas ε⁻¹ (Eventually.of_forall fun p ↦ by
      dsimp only [z0]; split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · rw [norm_zero]; exact inv_nonneg.mpr hε_pos.le)
  let φ_Lp : HistorySpace ℕ r vmin vmax :=
    lp.single (E := fun j : ℕ ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)))
      1 0 (hφ0_mem.toLp φ0)
  let dφ_Lp : HistorySpace ℕ r vmin vmax :=
    lp.single (E := fun j : ℕ ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)))
      1 0 (hdφ0_mem.toLp dφ0)
  let z_Lp : HistorySpace ℕ r vmin vmax :=
    lp.single (E := fun j : ℕ ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)))
      1 0 (hz0_mem.toLp z0)
  have hrep : IsHistoryACRep φ_Lp 0 dφ_Lp := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · filter_upwards [hφ0_mem.coeFn_toLp,
        ae_history_of_ae_velocity (rj := 1) (Lp.coeFn_zero ℝ 1 (velocityMeasure vmin vmax)),
        ae_history_of_ae_velocity (rj := 1) (ae_slice_eq_of_ae_prod hdφ0_mem.coeFn_toLp),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hpφ hp0 hpd hpin
      have hsub : Set.Ioc p.1 0 ⊆ Set.Icc (-1) 0 := fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩
      have hp0' : ((0 : JunctionSpace ℕ vmin vmax) 0 p.2) = 0 := hp0
      change φ_Lp 0 p = (0 : JunctionSpace ℕ vmin vmax) 0 p.2 -
        ∫ σ in Set.Ioc p.1 0, dφ_Lp 0 (σ, p.2)
      simp only [φ_Lp, dφ_Lp, lp.single_apply_self]
      rw [hpφ, hp0', zero_sub, hpd (Set.Ioc p.1 0) measurableSet_Ioc hsub]
      dsimp only [φ0, dφ0]
      split_ifs with hle
      · have hIoc_split : Set.Ioc p.1 0 = Set.Ioc p.1 (-1 + ε) ∪ Set.Ioc (-1 + ε) 0 := by
          ext σ; simp only [mem_Ioc, mem_union]
          exact ⟨fun h ↦ if hs : σ ≤ -1 + ε then Or.inl ⟨h.1, hs⟩
              else Or.inr ⟨lt_of_not_ge hs, h.2⟩,
            fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans h_one_m.le⟩)
              (fun h2 ↦ ⟨hle.trans_lt h2.1, h2.2⟩)⟩
        have hdisj : Disjoint (Set.Ioc p.1 (-1 + ε)) (Set.Ioc (-1 + ε) 0) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        have h_int1 : IntegrableOn (fun σ ↦ if σ ≤ -1 + ε then
            -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam)) else 0) (Set.Ioc p.1 (-1 + ε)) volume :=
          ((Continuous.integrableOn_Icc (by fun_prop) :
            IntegrableOn (fun σ ↦ -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam))) (Set.Icc p.1 (-1 + ε))
              volume).mono_set Ioc_subset_Icc_self).congr_fun
            (fun σ hσ ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hσ.2)).symm)
            measurableSet_Ioc
        have h_int2 : IntegrableOn (fun σ ↦ if σ ≤ -1 + ε then
            -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam)) else 0) (Set.Ioc (-1 + ε) 0) volume :=
          (integrableOn_zero).congr_fun
            (fun σ hσ ↦ (ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')).symm)
            measurableSet_Ioc
        rw [hIoc_split, setIntegral_union hdisj measurableSet_Ioc h_int1 h_int2]
        have h_i2 : (∫ σ in Set.Ioc (-1 + ε) 0,
            if σ ≤ -1 + ε then -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam)) else 0) = 0 := by
          rw [setIntegral_congr_fun measurableSet_Ioc
            (fun σ hσ ↦ ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')),
            integral_zero]
        have h_i1 : (∫ σ in Set.Ioc p.1 (-1 + ε),
            if σ ≤ -1 + ε then -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam)) else 0) =
            ∫ σ in Set.Ioc p.1 (-1 + ε), -(ε⁻¹ * Real.exp ((σ + 1 - ε) * lam)) :=
          setIntegral_congr_fun measurableSet_Ioc
            fun σ hσ ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hσ.2)
        rw [h_i2, add_zero, h_i1]
        simp_rw [← neg_mul]
        rw [integral_one_sub_exp_shift_Ioc hε_pos hlam hle, neg_neg]
      · rw [setIntegral_congr_fun measurableSet_Ioc (fun σ hσ ↦
          ite_eq_right_iff.mpr fun hle' ↦
            False.elim (not_le_of_gt ((not_le.mp hle).trans hσ.1) hle')),
          integral_zero, neg_zero]
    · filter_upwards [IsHistoryACRep.zero (J := ℕ) (r := r) (vmin := vmin) (vmax := vmax) j]
        with p hp
      change φ_Lp j p = (0 : JunctionSpace ℕ vmin vmax) j p.2 -
        ∫ σ in Set.Ioc p.1 0, dφ_Lp j (σ, p.2)
      rw [show φ_Lp j = 0 from lp.single_apply_ne _ _ _ hj0,
        show dφ_Lp j = 0 from lp.single_apply_ne _ _ _ hj0]
      exact hp
  obtain ⟨hφ_dom, htr_φ, hder_φ⟩ := historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep hr hrep
  let ζ_val : NetworkStateSpace ℕ l r vmin vmax := WithLp.toLp 1 (0, φ_Lp)
  have hζ_mem : ζ_val ∈ (networkMaxOp hl hr hcoeff).domain := by
    rw [mem_networkMaxOp_domain_iff]
    exact ⟨Submodule.zero_mem _, hφ_dom⟩
  let ζ : (networkMaxOp hl hr hcoeff).domain := ⟨ζ_val, hζ_mem⟩
  have h_diff : lam • ζ_val - networkMaxOp hl hr hcoeff ζ = WithLp.toLp 1 (0, z_Lp) := by
    rw [networkMaxOp_apply]
    refine WithLp.ofLp_injective 1 <| Prod.ext ?_ ?_
    · change lam • (0 : EdgeSpace ℕ l vmin vmax) -
        edgeTransportOp hl hcoeff 0 = 0
      rw [smul_zero, LinearPMap.map_zero, sub_zero]
    · change lam • φ_Lp -
          historyShiftOp hr ⟨φ_Lp, by rw [historyShiftOp_domain]; exact hφ_dom⟩ = z_Lp
      rw [historyShiftOp_apply hr ⟨φ_Lp, hφ_dom⟩, hder_φ]
      refine lp.ext <| funext fun j ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj0
      · refine Lp.ext_iff.mpr ?_
        have h0eq : (lam • φ_Lp - dφ_Lp) 0 = lam • hφ0_mem.toLp φ0 - hdφ0_mem.toLp dφ0 := by
          change lam • φ_Lp 0 - dφ_Lp 0 = _
          simp only [φ_Lp, dφ_Lp, lp.single_apply_self]
        have hz0eq : z_Lp 0 = hz0_mem.toLp z0 := by
          simp only [z_Lp, lp.single_apply_self]
        rw [h0eq, hz0eq]
        filter_upwards [Lp.coeFn_sub (lam • hφ0_mem.toLp φ0) (hdφ0_mem.toLp dφ0),
          Lp.coeFn_smul lam (hφ0_mem.toLp φ0), hφ0_mem.coeFn_toLp, hdφ0_mem.coeFn_toLp,
          hz0_mem.coeFn_toLp] with p hsub hsm hpφ hpd hpz
        rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hpφ, hpd, hpz]
        dsimp only [φ0, dφ0, z0]
        split_ifs
        · field_simp [hlam.ne', hε_pos.ne']; ring
        · simp
      · have hj_lhs : (lam • φ_Lp - dφ_Lp) j = 0 := by
          change lam • φ_Lp j - dφ_Lp j = 0
          simp [φ_Lp, dφ_Lp, hj0]
        have hj_rhs : z_Lp j = 0 := by simp [z_Lp, hj0]
        rw [hj_lhs, hj_rhs]
  refine ⟨ζ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [networkTraceG_apply]
    refine WithLp.ofLp_injective 1 <| Prod.ext ?_ htr_φ
    change edgeTraceZero hl 0 = 0
    exact map_zero (edgeTraceZero hl)
  · change (0 : EdgeSpace ℕ l vmin vmax × HistorySpace ℕ r vmin vmax) ≤ (0, φ_Lp)
    refine ⟨le_rfl, ?_⟩
    change (0 : HistorySpace ℕ r vmin vmax) ≤ φ_Lp
    rw [lp.nonneg_iff]; intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [φ_Lp, lp.single_apply_self]
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hφ0_mem.coeFn_toLp,
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp hp_in
      rw [hp, Pi.zero_apply]; exact (hφ0_nn p hp_in).1
    · simp [φ_Lp, hj0]
  · rw [h_diff]
    change (0 : EdgeSpace ℕ l vmin vmax × HistorySpace ℕ r vmin vmax) ≤ (0, z_Lp)
    refine ⟨le_rfl, ?_⟩
    change (0 : HistorySpace ℕ r vmin vmax) ≤ z_Lp
    rw [lp.nonneg_iff]; intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [z_Lp, lp.single_apply_self]
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hz0_mem.coeFn_toLp] with p hpz
      rw [hpz, Pi.zero_apply]; dsimp only [z0]; split_ifs <;> positivity
    · simp [z_Lp, hj0]
  · rw [h_diff, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_add]
    have hnorm_z : ‖z_Lp‖ = ‖hz0_mem.toLp z0‖ := by
      dsimp [z_Lp]
      exact lp.norm_single
        (E := fun j : ℕ ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)))
        zero_lt_one 0 (hz0_mem.toLp z0)
    rw [hnorm_z, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hz0_mem.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hz0_mem.aestronglyMeasurable]
    have hprod : (∫ p : ℝ × ℝ, ‖z0 p‖ ∂(historyMeasure 1 vmin vmax)) =
        (∫ θ in Set.Ioo (-1 : ℝ) 0, if θ ≤ -1 + ε then ε⁻¹ else 0) *
          (∫ _, (1 : ℝ) ∂(velocityMeasure vmin vmax)) := by
      have hfn : (fun p : ℝ × ℝ ↦ ‖z0 p‖) =
          fun p : ℝ × ℝ ↦ (if p.1 ≤ -1 + ε then ε⁻¹ else 0) * (1 : ℝ) := funext fun p ↦ by
        dsimp only [z0]; rw [mul_one]; split_ifs
        · exact Real.norm_of_nonneg (by positivity)
        · exact norm_zero
      rw [hfn, historyMeasure_def]
      exact integral_prod_mul (fun θ : ℝ ↦ if θ ≤ -1 + ε then ε⁻¹ else 0) (fun _ : ℝ ↦ (1 : ℝ))
    rw [hprod]
    have hI1 : (∫ θ in Set.Ioo (-1 : ℝ) 0, if θ ≤ -1 + ε then ε⁻¹ else 0) = 1 := by
      have h_split : Set.Ioc (-1 : ℝ) 0 = Set.Ioc (-1) (-1 + ε) ∪ Set.Ioc (-1 + ε) 0 := by
        ext θ; simp only [mem_Ioc, mem_union]
        exact ⟨fun h ↦ if hs : θ ≤ -1 + ε then Or.inl ⟨h.1, hs⟩
            else Or.inr ⟨lt_of_not_ge hs, h.2⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans h_one_m.le⟩)
            (fun h2 ↦ ⟨(by linarith : (-1 : ℝ) < -1 + ε).trans h2.1, h2.2⟩)⟩
      have hdisj : Disjoint (Set.Ioc (-1 : ℝ) (-1 + ε)) (Set.Ioc (-1 + ε) 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hi1 : IntegrableOn (fun θ ↦ if θ ≤ -1 + ε then ε⁻¹ else 0) (Set.Ioc (-1) (-1 + ε))
          volume :=
        (integrableOn_const (by simp : volume (Set.Ioc (-1 : ℝ) (-1 + ε)) ≠ ⊤)).congr_fun
          (fun θ hθ ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hθ.2)).symm)
          measurableSet_Ioc
      have hi2 : IntegrableOn (fun θ ↦ if θ ≤ -1 + ε then ε⁻¹ else 0) (Set.Ioc (-1 + ε) 0)
          volume :=
        (integrableOn_zero).congr_fun
          (fun θ hσ ↦ (ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')).symm)
          measurableSet_Ioc
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, h_split,
        setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
        setIntegral_congr_fun measurableSet_Ioc
          (fun θ hθ ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hθ.2)),
        setIntegral_congr_fun measurableSet_Ioc
          (fun θ hσ ↦ ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')),
        setIntegral_const, setIntegral_const, smul_zero, add_zero, Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      have hlen : (-1 + ε - (-1 : ℝ)) = ε := by ring
      rw [hlen, mul_inv_cancel₀ hε_pos.ne']
    have hI2 : (∫ _, (1 : ℝ) ∂(velocityMeasure vmin vmax)) = 1 := by
      rw [velocityMeasure_def, setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num [vmin, vmax])]
      norm_num [vmin, vmax]
    rw [hI1, hI2, mul_one]
  · rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_add]
    have hnorm_φ : ‖φ_Lp‖ = ‖hφ0_mem.toLp φ0‖ := by
      dsimp [φ_Lp]
      exact lp.norm_single
        (E := fun j : ℕ ↦ ↥(MeasureTheory.Lp ℝ 1 (historyMeasure (r j) vmin vmax)))
        zero_lt_one 0 (hφ0_mem.toLp φ0)
    rw [hnorm_φ, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hφ0_mem.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hφ0_mem.aestronglyMeasurable]
    have hle_z : (∫ p : ℝ × ℝ, ‖φ0 p‖ ∂(historyMeasure 1 vmin vmax)) ≤
        ∫ p : ℝ × ℝ, (if p.1 ≤ -1 + ε then (1 : ℝ) else 0) ∂(historyMeasure 1 vmin vmax) := by
      refine integral_mono_ae (hφ0_mem.norm.integrable le_rfl) ?_ ?_
      · exact (integrable_const (1 : ℝ)).mono'
          ((measurable_const.ite (measurableSet_le measurable_fst measurable_const)
            measurable_const).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ by split_ifs <;> norm_num)
      · filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp
        rcases le_or_gt p.1 (-1 + ε) with hle | hgt
        · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hle),
            Real.norm_of_nonneg (hφ0_nn p hp).1]
          exact (hφ0_nn p hp).2
        · have h0 : φ0 p = 0 := ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hgt hle')
          rw [h0, ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hgt hle'), norm_zero]
    have hind : (∫ p : ℝ × ℝ, (if p.1 ≤ -1 + ε then (1 : ℝ) else 0) ∂(historyMeasure 1 vmin vmax)) =
        ε := by
      have hprod : (∫ p : ℝ × ℝ, (if p.1 ≤ -1 + ε then (1 : ℝ) else 0)
          ∂(historyMeasure 1 vmin vmax)) =
          (∫ θ in Set.Ioo (-1 : ℝ) 0, if θ ≤ -1 + ε then (1 : ℝ) else 0) *
            (∫ _, (1 : ℝ) ∂(velocityMeasure vmin vmax)) := by
        have hfn : (fun p : ℝ × ℝ ↦ if p.1 ≤ -1 + ε then (1 : ℝ) else 0) =
            fun p : ℝ × ℝ ↦ (if p.1 ≤ -1 + ε then (1 : ℝ) else 0) * (1 : ℝ) :=
          funext fun p ↦ (mul_one _).symm
        rw [hfn, historyMeasure_def]
        exact integral_prod_mul (fun θ : ℝ ↦ if θ ≤ -1 + ε then (1 : ℝ) else 0)
          (fun _ : ℝ ↦ (1 : ℝ))
      have hI1 : (∫ θ in Set.Ioo (-1 : ℝ) 0, if θ ≤ -1 + ε then (1 : ℝ) else 0) = ε := by
        have h_split : Set.Ioc (-1 : ℝ) 0 = Set.Ioc (-1) (-1 + ε) ∪ Set.Ioc (-1 + ε) 0 := by
          ext θ; simp only [mem_Ioc, mem_union]
          exact ⟨fun h ↦ if hs : θ ≤ -1 + ε then Or.inl ⟨h.1, hs⟩
              else Or.inr ⟨lt_of_not_ge hs, h.2⟩,
            fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans h_one_m.le⟩)
              (fun h2 ↦ ⟨(by linarith : (-1 : ℝ) < -1 + ε).trans h2.1, h2.2⟩)⟩
        have hdisj : Disjoint (Set.Ioc (-1 : ℝ) (-1 + ε)) (Set.Ioc (-1 + ε) 0) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        have hi1 : IntegrableOn (fun θ ↦ if θ ≤ -1 + ε then (1 : ℝ) else 0)
            (Set.Ioc (-1) (-1 + ε)) volume :=
          (integrableOn_const (by simp : volume (Set.Ioc (-1 : ℝ) (-1 + ε)) ≠ ⊤)).congr_fun
            (fun θ hθ ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hθ.2)).symm)
            measurableSet_Ioc
        have hi2 : IntegrableOn (fun θ ↦ if θ ≤ -1 + ε then (1 : ℝ) else 0)
            (Set.Ioc (-1 + ε) 0) volume :=
          (integrableOn_zero).congr_fun
            (fun θ hσ ↦ (ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')).symm)
            measurableSet_Ioc
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, h_split,
          setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
          setIntegral_congr_fun measurableSet_Ioc
            (fun θ hθ ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hθ.2)),
          setIntegral_congr_fun measurableSet_Ioc
            (fun θ hσ ↦ ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hσ.1 hle')),
          setIntegral_const, setIntegral_const, smul_zero, add_zero, Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
        ring
      have hI2 : (∫ _, (1 : ℝ) ∂(velocityMeasure vmin vmax)) = 1 := by
        rw [velocityMeasure_def, setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num [vmin, vmax])]
        norm_num [vmin, vmax]
      rw [hprod, hI1, hI2, mul_one]
    linarith [hle_z, hind, hε_lt_c]

end Papers.arxiv_2604_11031

end
