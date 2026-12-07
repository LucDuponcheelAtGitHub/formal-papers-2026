module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.CanonicalReduction
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Exact Finite-Sample Distribution, Almost-Sure MLE Uniqueness, and Moment Theory

Exact joint finite-sample distributions of `(θ̂, α̂²)`, almost-sure existence and uniqueness of the
MLE for `2 ≤ N`, pivotal invariance of `α̂² / α²`, exact moments/MSE formulas, monotonicity and
asymptotics of `b_N`, and the MSE comparison across `{c α̂² : c > 0}` (`arXiv:2609.16976v1`).

## Main declarations

* `Papers.arxiv_2609_16976.alphaSqHat_nonneg`, `ae_pos_alphaSqHat_modelLaw`, `ae_pos_alphaSqHat`,
  `ae_unique_global_maximizer_logLik_modelLaw`, `ae_unique_global_maximizer_logLik`:
  almost-sure global MLE uniqueness for `2 ≤ N` (Theorem 3.1).
* `Papers.arxiv_2609_16976.hasLaw_thetaHat_modelLaw`, `hasLaw_thetaHat_std_modelLaw`,
  `hasLaw_alphaSqHat_scaled_modelLaw`, `indepFun_thetaHat_alphaSqHat_modelLaw`, and process-level
  counterparts `hasLaw_thetaHat`, `hasLaw_alphaSqHat_scaled`, `indepFun_thetaHat_alphaSqHat`:
  exact Gaussian and `χ²_{N-1}` finite-sample laws and independence (Theorem 3.6).
* `Papers.arxiv_2609_16976.map_scaled_alphaSqHat_modelLaw_eq`,
  `map_alphaSqHat_div_alphaSq_invariance`: pivotal invariance (Remark 3.7).
* `Papers.arxiv_2609_16976.integral_alphaSqHat_modelLaw`, `bias_alphaSqHat_modelLaw`,
  `variance_alphaSqHat_modelLaw`, `mse_alphaSqHat_modelLaw`, `integral_alphaHat_modelLaw`,
  `integral_alphaSqTilde_modelLaw`, `variance_alphaSqTilde_modelLaw`, `biasFactor_mem_Ioo`,
  `strictMonoOn_biasFactor`, `tendsto_biasFactor`: exact moments and `b_N` properties
  (Corollary 3.8).
* `Papers.arxiv_2609_16976.mse_const_mul_alphaSqHat_modelLaw`,
  `mse_comparison_chain_modelLaw`: MSE optimality of `(N/(N+1)) α̂²` (Remark 3.11).

## Source correspondence

* Theorem 3.1 (`manuscript.tex:394`): `ae_pos_alphaSqHat`,
  `ae_unique_global_maximizer_logLik` (`2 ≤ N`; see `README.md` `## Formalization Notes`
  for `N = 1`).
* Theorem 3.6 (`manuscript.tex:548`): `hasLaw_thetaHat`, `hasLaw_alphaSqHat_scaled`,
  `indepFun_thetaHat_alphaSqHat`.
* Remark 3.7 (`manuscript.tex:579`): `map_alphaSqHat_div_alphaSq_invariance`.
* Corollary 3.8 (`manuscript.tex:590`): exact moments and `b_N` bounds/limit.
* Remark 3.11 (`manuscript.tex:710`): `mse_comparison_chain_modelLaw`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section ExactDistributions

/-- For any `z : Fin N → ℝ` and `1 ≤ N`, `0 ≤ α̂²(z)`. -/
theorem alphaSqHat_nonneg {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (z : Fin N → ℝ) :
    0 ≤ alphaSqHat h H N z := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ quadResidual h H N z (thetaHat h H N z) := by
    rw [quadResidual_def]
    exact (posDef_mmfbmCovMatrix hh hm hH N).inv.posSemidef.dotProduct_mulVec_nonneg _
  rw [quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z] at hq
  exact nonneg_of_mul_nonneg_right hq hNpos

private lemma measurable_thetaHat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := by
  simp only [thetaHat_def, dotProduct, Matrix.mulVec]
  fun_prop

private lemma measurable_alphaSqHat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := by
  simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]
  fun_prop

private lemma measurable_whitenCentered (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦
      α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N) := by
  fun_prop

private lemma hasLaw_inner_stdGaussian {N : ℕ} {a : EuclideanSpace ℝ (Fin N)} (ha : ‖a‖ = 1) :
    HasLaw (fun v : EuclideanSpace ℝ (Fin N) ↦ ⟪a, v⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ a
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  change (stdGaussian (EuclideanSpace ℝ (Fin N))).map L = gaussianReal 0 1
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, ha]
  norm_num

private lemma lineProj_canon_thetaHat_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : α ≠ 0) (z : EuclideanSpace ℝ (Fin N)) :
    thetaHat h H N z.ofLp =
      θ + (α / Real.sqrt (infoScalar h H N)) *
        ⟪canonUnitVec h H N,
          ((canonLineSubmodule h H N).orthogonalProjectionOnto
            (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)) :
            EuclideanSpace ℝ (Fin N))⟫ := by
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH hN
  set u : EuclideanSpace ℝ (Fin N) := α⁻¹ • (z - θ • obsTimeLp h N)
  have hzu : z - θ • obsTimeLp h N = α • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hα]
  have hV : α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N) = whitenMap h H N u := by
    simp [u, map_smul]
  have hproj : ((canonLineSubmodule h H N).orthogonalProjectionOnto (whitenMap h H N u) :
      EuclideanSpace ℝ (Fin N)) =
      ⟪canonUnitVec h H N, whitenMap h H N u⟫ • canonUnitVec h H N := by
    change (canonLineSubmodule h H N).starProjection (whitenMap h H N u) = _
    rw [canonLineSubmodule_def, Submodule.starProjection_unit_singleton ℝ ha1]
  rw [hV, hproj, real_inner_smul_right, real_inner_self_eq_norm_sq, ha1, one_pow, mul_one]
  linarith [canon_thetaHat_eq hh hm hH hN hzu,
    show α * ⟪canonUnitVec h H N, whitenMap h H N u⟫ / Real.sqrt (infoScalar h H N) =
      (α / Real.sqrt (infoScalar h H N)) * ⟪canonUnitVec h H N, whitenMap h H N u⟫ by ring]

private lemma orthProj_canon_alphaSqHat_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : α ≠ 0) (z : EuclideanSpace ℝ (Fin N)) :
    (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 =
      ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto
        (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))‖ ^ 2 := by
  set u : EuclideanSpace ℝ (Fin N) := α⁻¹ • (z - θ • obsTimeLp h N)
  have hzu : z - θ • obsTimeLp h N = α • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hα]
  have hV : α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N) = whitenMap h H N u := by
    simp [u, map_smul]
  obtain ⟨h1, h2⟩ := canon_alphaSqHat_eq hh hm hH hN hzu
  rw [hV, h1, h2]
  field_simp [hα]

/-- **Theorem 3.6 (part i, canonical law)**: under `modelLaw h H N θ α` (`N ≥ 1`,
`α > 0`), `θ̂ ~ N(θ, α² / d_N)`. -/
theorem hasLaw_thetaHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp)
      (gaussianReal θ (NNReal.mk (thetaVariance h H N α) (thetaVariance_pos hh hm hH hN hα).le))
      (modelLaw h H N θ α) := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hV := hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N θ hα.ne'
  have hinner : HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦
      ⟪canonUnitVec h H N, α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)⟫)
      (gaussianReal 0 1) (modelLaw h H N θ α) :=
    (hasLaw_inner_stdGaussian (norm_canonUnitVec hh hm hH hN)).comp hV
  have haff := gaussianReal_add_const
    (gaussianReal_const_mul hinner (α / Real.sqrt (infoScalar h H N))) θ
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦
      (α / Real.sqrt (infoScalar h H N)) *
        ⟪canonUnitVec h H N, α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)⟫ + θ) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := by
    ext z
    set u : EuclideanSpace ℝ (Fin N) := α⁻¹ • (z - θ • obsTimeLp h N)
    have hzu : z - θ • obsTimeLp h N = α • u := by simp [u, smul_smul, hα.ne']
    have hV_eq : α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N) = whitenMap h H N u := by
      simp [u, map_smul]
    rw [hV_eq]
    have hc := canon_thetaHat_eq hh hm hH hN hzu
    linarith [show α * ⟪canonUnitVec h H N, whitenMap h H N u⟫ / Real.sqrt (infoScalar h H N) =
      (α / Real.sqrt (infoScalar h H N)) * ⟪canonUnitVec h H N, whitenMap h H N u⟫ by ring]
  rw [hfun, mul_zero, zero_add] at haff
  exact
    { aemeasurable := haff.aemeasurable
      map_eq := by
        rw [haff.map_eq]
        congr 1
        ext
        simp [thetaVariance_def, div_pow, Real.sq_sqrt hd.le] }

/-- Standardized drift pivot `√d_N (θ̂ - θ) / α ~ N(0, 1)` under `modelLaw h H N θ α`. -/
theorem hasLaw_thetaHat_std_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦
        Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) / α)
      (gaussianReal 0 1) (modelLaw h H N θ α) := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hraw := hasLaw_thetaHat_modelLaw hh hm hH hN θ hα
  have hsub := gaussianReal_div_const (gaussianReal_const_mul
    (gaussianReal_sub_const hraw θ) (Real.sqrt (infoScalar h H N))) α
  exact
    { aemeasurable := hsub.aemeasurable
      map_eq := by
        rw [hsub.map_eq]
        congr 1
        · simp [sub_self, mul_zero, zero_div]
        · ext
          simp [Real.sq_sqrt hd.le, thetaVariance_def]
          field_simp [hd.ne', hα.ne'] }

/-- **Theorem 3.6 (part ii, canonical law)**: under `modelLaw h H N θ α` (`N ≥ 1`,
`α > 0`), `N α̂² / α² ~ χ²_{N-1}`. -/
theorem hasLaw_alphaSqHat_scaled_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2)
      (chiSquaredMeasure ((N : ℝ) - 1)) (modelLaw h H N θ α) := by
  have hV := hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N θ hα.ne'
  have hnorm := hV.norm_sq_orthogonalProjectionOnto_stdGaussian (canonOrthSubmodule h H N)
  have hdim : (Module.finrank ℝ (canonOrthSubmodule h H N) : ℝ) = (N : ℝ) - 1 := by
    rw [finrank_canonOrthSubmodule hh hm hH hN]
    exact Nat.cast_pred hN
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦
      ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto
        (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))‖ ^ 2) =
      fun z ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 := by
    ext z
    exact (orthProj_canon_alphaSqHat_eq hh hm hH hN θ hα.ne' z).symm
  rw [hdim, hfn] at hnorm
  exact hnorm

/-- Canonical law of the unscaled estimator `α̂²` as `(α² / N) * χ²_{N-1}` under `modelLaw`. -/
theorem hasLaw_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp)
      ((chiSquaredMeasure ((N : ℝ) - 1)).map (fun q ↦ (α ^ 2 / N) * q))
      (modelLaw h H N θ α) := by
  have hscaled := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN θ hα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(measurable_alphaSqHat h H N).aemeasurable, ?_⟩
  have hcomp : ((fun q : ℝ ↦ (α ^ 2 / N) * q) ∘
      fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := by
    ext z; dsimp only [Function.comp_apply]; field_simp [hN0, hα.ne']
  have hm1 : Measurable (fun q : ℝ ↦ (α ^ 2 / N) * q) := measurable_const.mul measurable_id
  have hm2 : Measurable
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) :=
    (measurable_const.mul (measurable_alphaSqHat h H N)).div_const _
  rw [← hcomp, ← Measure.map_map hm1 hm2, hscaled.map_eq]

/-- **Theorem 3.6 (part iii, canonical law)**: under `modelLaw h H N θ α` (`N ≥ 1`,
`α > 0`), `θ̂` and `α̂²` are independent. -/
theorem indepFun_thetaHat_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    IndepFun (fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp)
      (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp)
      (modelLaw h H N θ α) := by
  have hV := hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N θ hα.ne'
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin N)) := fun b ↦
    if b then canonLineSubmodule h H N else canonOrthSubmodule h H N
  have hK : Pairwise fun b₁ b₂ ↦ K b₁ ⟂ K b₂ := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [K, Bool.false_eq_true, ↓reduceIte]
      rw [canonOrthSubmodule_def]
      exact (canonLineSubmodule h H N).isOrtho_orthogonal_left
    · simp only [K, ↓reduceIte, Bool.false_eq_true]
      rw [canonOrthSubmodule_def]
      exact (canonLineSubmodule h H N).isOrtho_orthogonal_right
    · exact absurd rfl hne
  have hind := (hV.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
    (show true ≠ false by decide)
  let f₁ : K true → ℝ := fun v ↦
    θ + (α / Real.sqrt (infoScalar h H N)) * ⟪canonUnitVec h H N, (v : EuclideanSpace ℝ (Fin N))⟫
  let f₂ : K false → ℝ := fun v ↦ (α ^ 2 / N) * ‖v‖ ^ 2
  have hf₁ : Measurable f₁ := by
    refine measurable_const.add (measurable_const.mul ?_)
    exact (Continuous.inner continuous_const continuous_subtype_val).measurable
  have hf₂ : Measurable f₂ := measurable_const.mul (continuous_norm.pow 2).measurable
  have hind' := hind.comp hf₁ hf₂
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (fun z ↦ f₁ ((K true).orthogonalProjectionOnto
      (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)))) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := by
    ext z
    exact (lineProj_canon_thetaHat_eq hh hm hH hN θ hα.ne' z).symm
  have h2 : (fun z ↦ f₂ ((K false).orthogonalProjectionOnto
      (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)))) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := by
    ext z
    change (α ^ 2 / N) * ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto
      (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))‖ ^ 2 = alphaSqHat h H N z.ofLp
    rw [← orthProj_canon_alphaSqHat_eq hh hm hH hN θ hα.ne' z]
    field_simp [hN0, hα.ne']
  change IndepFun (f₁ ∘ fun z ↦ _) (f₂ ∘ fun z ↦ _) _ at hind'
  have heq1 : f₁ ∘ (fun z ↦ (K true).orthogonalProjectionOnto
      (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := h1
  have heq2 : f₂ ∘ (fun z ↦ (K false).orthogonalProjectionOnto
      (α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))) =
      fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := h2
  rwa [heq1, heq2] at hind'

/-- **Theorem 3.6 (part i, process form)**: for the observed process `Z = θ t + α U(t)`,
`θ̂ ~ N(θ, α² / d_N)`. -/
theorem hasLaw_thetaHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω))
      (gaussianReal θ (NNReal.mk (thetaVariance h H N α) (thetaVariance_pos hh hm hH hN hα).le))
      P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hmod := (hasLaw_thetaHat_modelLaw hh hm hH hN θ hα).comp hZ
  have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp) ∘
      gridSampleLp h N (driftedMmfbmProcess θ α B)) =
      fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
    ext ω; rw [Function.comp_apply, gridSampleLp_def]
  rwa [hfn] at hmod

/-- Standardized drift pivot `√d_N (θ̂ - θ) / α ~ N(0, 1)` on the process space `(Ω, P)`. -/
theorem hasLaw_thetaHat_std {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun ω ↦ Real.sqrt (infoScalar h H N) *
        (thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) / α)
      (gaussianReal 0 1) P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hmod := (hasLaw_thetaHat_std_modelLaw hh hm hH hN θ hα).comp hZ
  have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦
        Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) / α) ∘
      gridSampleLp h N (driftedMmfbmProcess θ α B)) =
      fun ω ↦ Real.sqrt (infoScalar h H N) *
        (thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) / α := by
    ext ω; rw [Function.comp_apply, gridSampleLp_def]
  rwa [hfn] at hmod

/-- **Theorem 3.6 (part ii, process form)**: `N α̂² / α² ~ χ²_{N-1}` on `(Ω, P)`. -/
theorem hasLaw_alphaSqHat_scaled {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun ω ↦ (N : ℝ) *
        alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) / α ^ 2)
      (chiSquaredMeasure ((N : ℝ) - 1)) P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hmod := (hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN θ hα).comp hZ
  have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦
        (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) ∘
      gridSampleLp h N (driftedMmfbmProcess θ α B)) =
      fun ω ↦ (N : ℝ) *
        alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) / α ^ 2 := by
    ext ω; rw [Function.comp_apply, gridSampleLp_def]
  rwa [hfn] at hmod

/-- **Theorem 3.6 (part iii, process form)**: `θ̂` and `α̂²` are independent on
`(Ω, P)`. -/
theorem indepFun_thetaHat_alphaSqHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    IndepFun (fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω))
      (fun ω ↦ alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hind := indepFun_thetaHat_alphaSqHat_modelLaw hh hm hH hN θ hα
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) s t hs ht
  have hms := (measurable_thetaHat h H N) hs
  have hmt := (measurable_alphaSqHat h H N) ht
  have hpre : ((fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) ⁻¹' s ∩
      (fun ω ↦ alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) ⁻¹' t) =
      gridSampleLp h N (driftedMmfbmProcess θ α B) ⁻¹'
        ((fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp) ⁻¹' s ∩
          (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) ⁻¹' t) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, gridSampleLp_def]
  have hpre1 : (fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) ⁻¹' s =
      gridSampleLp h N (driftedMmfbmProcess θ α B) ⁻¹'
        ((fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp) ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, gridSampleLp_def]
  have hpre2 :
      (fun ω ↦ alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) ⁻¹' t =
      gridSampleLp h N (driftedMmfbmProcess θ α B) ⁻¹'
        ((fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) ⁻¹' t) := by
    ext ω; simp only [Set.mem_preimage, gridSampleLp_def]
  rw [hpre, hpre1, hpre2, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (hms.inter hmt),
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hms,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hmt, hZ.map_eq]
  exact h1

end ExactDistributions

section AlmostSureMLEAndPivot

/-- For `2 ≤ N` and `α > 0`, `0 < α̂²(z)` holds `modelLaw`-almost surely
(`Theorem 3.1`). -/
theorem ae_pos_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∀ᵐ z ∂(modelLaw h H N θ α), 0 < alphaSqHat h H N z.ofLp := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hae_map : ∀ᵐ y : ℝ ∂((modelLaw h H N θ α).map
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2)), 0 < y := by
    rw [hlaw.map_eq]
    exact ae_pos_chiSquaredMeasure hNpos
  have hae := MeasureTheory.ae_of_ae_map hlaw.aemeasurable hae_map
  filter_upwards [hae] with z hz
  have hmul : 0 < (N : ℝ) * alphaSqHat h H N z.ofLp := by
    have h1 : 0 < ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) * α ^ 2 :=
      mul_pos hz (sq_pos_of_pos hα)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hα).ne'] at h1
  exact pos_of_mul_pos_right hmul hN0.le

/-- **Theorem 3.1 (`N ≥ 2`, process form)**: `0 < α̂²(Z)` holds `P`-almost surely. -/
theorem ae_pos_alphaSqHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂P, 0 < alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hae_map : ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂(Measure.map
      (gridSampleLp h N (driftedMmfbmProcess θ α B)) P), 0 < alphaSqHat h H N z.ofLp := by
    rw [hZ.map_eq]
    exact ae_pos_alphaSqHat_modelLaw hh hm hH hN θ hα
  have hae := MeasureTheory.ae_of_ae_map hZ.aemeasurable hae_map
  filter_upwards [hae] with ω hω
  simpa only [gridSampleLp_def] using hω

/-- **Theorem 3.1 (`N ≥ 2`, canonical law)**: `modelLaw`-almost surely,
`(θ̂, α̂²) ∈ ℝ × (0, ∞)` is the unique global maximizer of `(θ', s') ↦ logLik h H N z θ' s'`. -/
theorem ae_unique_global_maximizer_logLik_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∀ᵐ z ∂(modelLaw h H N θ α),
      0 < alphaSqHat h H N z.ofLp ∧
        ∀ θ' s' : ℝ, 0 < s' →
          logLik h H N z.ofLp θ' s' ≤
            logLik h H N z.ofLp (thetaHat h H N z.ofLp) (alphaSqHat h H N z.ofLp) ∧
          (logLik h H N z.ofLp θ' s' =
              logLik h H N z.ofLp (thetaHat h H N z.ofLp) (alphaSqHat h H N z.ofLp) ↔
            θ' = thetaHat h H N z.ofLp ∧ s' = alphaSqHat h H N z.ofLp) := by
  filter_upwards [ae_pos_alphaSqHat_modelLaw hh hm hH hN θ hα] with z hz
  refine ⟨hz, fun θ' s' hs' ↦ ⟨?_, ?_⟩⟩
  · exact logLik_le_of_pos_alphaSqHat hh hm hH (by omega) hz θ' hs'
  · exact logLik_eq_iff_of_pos_alphaSqHat hh hm hH (by omega) hz θ' hs'

/-- **Theorem 3.1 (`N ≥ 2`, process form)**: `P`-almost surely,
`(θ̂(Z), α̂²(Z)) ∈ ℝ × (0, ∞)` is the unique global maximizer of `logLik`. -/
theorem ae_unique_global_maximizer_logLik {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂P,
      let z := gridSample h N (driftedMmfbmProcess θ α B) ω
      0 < alphaSqHat h H N z ∧
        ∀ θ' s' : ℝ, 0 < s' →
          logLik h H N z θ' s' ≤
            logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) ∧
          (logLik h H N z θ' s' =
              logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) ↔
            θ' = thetaHat h H N z ∧ s' = alphaSqHat h H N z) := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hae_map : ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂(Measure.map
      (gridSampleLp h N (driftedMmfbmProcess θ α B)) P),
      0 < alphaSqHat h H N z.ofLp ∧
        ∀ θ' s' : ℝ, 0 < s' →
          logLik h H N z.ofLp θ' s' ≤
            logLik h H N z.ofLp (thetaHat h H N z.ofLp) (alphaSqHat h H N z.ofLp) ∧
          (logLik h H N z.ofLp θ' s' =
              logLik h H N z.ofLp (thetaHat h H N z.ofLp) (alphaSqHat h H N z.ofLp) ↔
            θ' = thetaHat h H N z.ofLp ∧ s' = alphaSqHat h H N z.ofLp) := by
    rw [hZ.map_eq]
    exact ae_unique_global_maximizer_logLik_modelLaw hh hm hH hN θ hα
  have hae := MeasureTheory.ae_of_ae_map hZ.aemeasurable hae_map
  filter_upwards [hae] with ω hω
  simpa only [gridSampleLp_def] using hω

/-- **Remark 3.7**: the pushforward law of `N α̂² / α²` is `χ²_{N-1}`, independent of
`(θ, h, m, H, α)`. -/
theorem map_scaled_alphaSqHat_modelLaw_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    (modelLaw h H N θ α).map
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) =
      chiSquaredMeasure ((N : ℝ) - 1) :=
  (hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN θ hα).map_eq

/-- **Remark 3.7 (parameter invariance)**: the law of `α̂² / α²` depends on `N` alone and
is invariant across arbitrary parameter configurations `(h₁, m₁, H₁, θ₁, α₁)` and
`(h₂, m₂, H₂, θ₂, α₂)`. -/
theorem map_alphaSqHat_div_alphaSq_invariance
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {H₁ : Fin m₁ → ℝ} {H₂ : Fin m₂ → ℝ} (hH₁ : IsValidHurstVector H₁)
    (hH₂ : IsValidHurstVector H₂) {N : ℕ} (hN : 1 ≤ N) (θ₁ θ₂ : ℝ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (modelLaw h₁ H₁ N θ₁ α₁).map
        (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h₁ H₁ N z.ofLp / α₁ ^ 2) =
      (modelLaw h₂ H₂ N θ₂ α₂).map
        (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h₂ H₂ N z.ofLp / α₂ ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsingle (h : ℝ) (hh : 0 < h) (m : ℕ) (hm : 0 < m) (H : Fin m → ℝ)
      (hH : IsValidHurstVector H) (θ : ℝ) (α : ℝ) (hα : 0 < α) :
      (modelLaw h H N θ α).map
          (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp / α ^ 2) =
        (chiSquaredMeasure ((N : ℝ) - 1)).map (fun q : ℝ ↦ q / N) := by
    have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN θ hα
    have hcomp : ((fun q : ℝ ↦ q / N) ∘
        fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) =
        fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp / α ^ 2 := by
      ext z; dsimp only [Function.comp_apply]; field_simp [hN0, hα.ne']
    have hm1 : Measurable (fun q : ℝ ↦ q / (N : ℝ)) := measurable_id.div_const _
    have hm2 : Measurable
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) :=
      (measurable_const.mul (measurable_alphaSqHat h H N)).div_const _
    rw [← hcomp, ← Measure.map_map hm1 hm2, hlaw.map_eq]
  rw [hsingle h₁ hh₁ m₁ hm₁ H₁ hH₁ θ₁ α₁ hα₁, hsingle h₂ hh₂ m₂ hm₂ H₂ hH₂ θ₂ α₂ hα₂]

end AlmostSureMLEAndPivot

section MomentsAndBiasFactor

private lemma memLp_id_chiSquared {k : ℝ} (hk : 0 < k) :
    MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure k) := by
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
  have hint := (integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)
  have hsq : (fun x : ℝ ↦ id x ^ 2) =ᵐ[chiSquaredMeasure k] fun x : ℝ ↦ x ^ (2 : ℝ) := by
    filter_upwards [ae_nonneg_chiSquaredMeasure k] with x hx
    simp
  exact hint.congr hsq.symm

private lemma integral_sq_chiSquared {k : ℝ} (hk : 0 < k) :
    ∫ x : ℝ, x ^ 2 ∂(chiSquaredMeasure k) = k * (k + 2) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hvar := variance_eq_sub (memLp_id_chiSquared hk)
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [variance_id_chiSquaredMeasure hk.le, integral_id_chiSquaredMeasure hk.le] at hvar
  linarith

/-- Mean of `θ̂` under `modelLaw`: `E[θ̂] = θ` (Theorem 3.6(i)). -/
theorem integral_thetaHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), thetaHat h H N z.ofLp ∂(modelLaw h H N θ α) = θ := by
  have hlaw := hasLaw_thetaHat_modelLaw hh hm hH hN θ hα
  erw [hlaw.integral_eq, integral_id_gaussianReal]

/-- Exact variance of `θ̂` under `modelLaw`: `Var(θ̂) = α² / d_N` (Theorem 3.6(i)). -/
theorem variance_thetaHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp; modelLaw h H N θ α] =
      thetaVariance h H N α := by
  have hlaw := hasLaw_thetaHat_modelLaw hh hm hH hN θ hα
  erw [hlaw.variance_eq, variance_id_gaussianReal]
  rfl

/-- Mean of `θ̂` on `(Ω, P)` (Theorem 3.6(i)). -/
theorem integral_thetaHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫ ω, thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) ∂P = θ := by
  erw [(hasLaw_thetaHat hm hH hB hh hN θ hα).integral_eq, integral_id_gaussianReal]

/-- Exact variance of `θ̂` on `(Ω, P)`: `Var(θ̂) = α² / d_N` (Theorem 3.6(i)). -/
theorem variance_thetaHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω); P] =
      thetaVariance h H N α := by
  erw [(hasLaw_thetaHat hm hH hB hh hN θ hα).variance_eq, variance_id_gaussianReal]
  rfl

/-- **Corollary 3.8**: `E[α̂²] = ((N - 1) / N) α²` under `modelLaw`. -/
theorem integral_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), alphaSqHat h H N z.ofLp ∂(modelLaw h H N θ α) =
      ((N : ℝ) - 1) / (N : ℝ) * α ^ 2 := by
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) =
      (fun q : ℝ ↦ (α ^ 2 / N) * q) ∘
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) := by
    ext z; dsimp only [Function.comp_apply]; field_simp [hN0, hα.ne']
  have hmeas : Measurable (fun q : ℝ ↦ (α ^ 2 / N) * q) := measurable_const.mul measurable_id
  rw [hfn, hlaw.integral_comp hmeas.aestronglyMeasurable, integral_const_mul,
    integral_id_chiSquaredMeasure (by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith)]
  ring

/-- **Corollary 3.8**: `Bias(α̂²) = -α² / N` under `modelLaw`. -/
theorem bias_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    (∫ z : EuclideanSpace ℝ (Fin N), alphaSqHat h H N z.ofLp ∂(modelLaw h H N θ α)) - α ^ 2 =
      -α ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_alphaSqHat_modelLaw hh hm hH hN θ hα]
  field_simp [hN0]
  ring

/-- **Corollary 3.8**: `Var(α̂²) = 2 (N - 1) α⁴ / N²` under `modelLaw`. -/
theorem variance_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp; modelLaw h H N θ α] =
      2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 := by
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) =
      fun z : EuclideanSpace ℝ (Fin N) ↦
        (α ^ 2 / N) * ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) := by
    ext z; field_simp [hN0, hα.ne']
  rw [hfn, variance_const_mul (α ^ 2 / N) _ (modelLaw h H N θ α)]
  rw [hlaw.variance_eq, variance_id_chiSquaredMeasure hN1.le]
  ring

/-- **Corollary 3.8**: `MSE(c * α̂²)` as a quadratic polynomial in `k = c / N`
(`Remark 3.11`). -/
theorem mse_const_mul_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin N), (c * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
        ∂(modelLaw h H N θ α) =
      α ^ 4 * ((c / N) ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) -
        2 * (c / N) * ((N : ℝ) - 1) + 1) := by
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have : IsProbabilityMeasure (chiSquaredMeasure ((N : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hN1.le
  let f : ℝ → ℝ := fun q ↦ α ^ 4 * ((c / N) * q - 1) ^ 2
  have hcomp : (fun z : EuclideanSpace ℝ (Fin N) ↦ (c * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2) =
      f ∘ fun z ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 := by
    ext z; dsimp only [Function.comp_apply, f]
    have hc : c * alphaSqHat h H N z.ofLp - α ^ 2 =
        α ^ 2 * ((c / N) * ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) - 1) := by
      field_simp [hN0, hα.ne']
    rw [hc, mul_pow]
    ring
  rw [hcomp, hlaw.integral_comp (by fun_prop : Continuous f).aestronglyMeasurable]
  have hf_exp : (fun q : ℝ ↦ f q) =
      fun q ↦ α ^ 4 * ((c / N) ^ 2 * q ^ 2 - 2 * (c / N) * q + 1) := by
    ext q; dsimp only [f]; ring
  have hmem := memLp_id_chiSquared hN1
  have hint_sq : Integrable (fun q : ℝ ↦ q ^ 2) (chiSquaredMeasure ((N : ℝ) - 1)) := by
    simpa using hmem.integrable_sq
  have hint_id : Integrable (fun q : ℝ ↦ q) (chiSquaredMeasure ((N : ℝ) - 1)) :=
    hmem.integrable one_le_two
  have hint_add : ∫ q : ℝ, ((c / N) ^ 2 * q ^ 2 - 2 * (c / N) * q + 1)
      ∂(chiSquaredMeasure ((N : ℝ) - 1)) =
      ((c / N) ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) - 2 * (c / N) * ((N : ℝ) - 1) + 1) := by
    have h1 := integral_add (f := fun q : ℝ ↦ (c / N) ^ 2 * q ^ 2 - 2 * (c / N) * q)
      (g := fun _ : ℝ ↦ (1 : ℝ)) ((hint_sq.const_mul _).sub (hint_id.const_mul _))
      (integrable_const _)
    have h2 := integral_sub (f := fun q : ℝ ↦ (c / N) ^ 2 * q ^ 2)
      (g := fun q : ℝ ↦ 2 * (c / N) * q) (hint_sq.const_mul _) (hint_id.const_mul _)
    change ∫ q : ℝ, ((fun q : ℝ ↦ (c / N) ^ 2 * q ^ 2 - 2 * (c / N) * q) q + (1 : ℝ))
      ∂(chiSquaredMeasure ((N : ℝ) - 1)) = _
    rw [h1]
    change (∫ q : ℝ, ((fun q : ℝ ↦ (c / N) ^ 2 * q ^ 2) q -
      (fun q : ℝ ↦ 2 * (c / N) * q) q) ∂(chiSquaredMeasure ((N : ℝ) - 1))) + _ = _
    rw [h2, integral_const_mul, integral_const_mul, integral_sq_chiSquared hN1,
      integral_id_chiSquaredMeasure hN1.le, integral_const, probReal_univ, one_smul]
    ring
  rw [hf_exp, integral_const_mul, hint_add]

/-- **Corollary 3.8**: `MSE(α̂²) = (2N - 1) α⁴ / N²` under `modelLaw`. -/
theorem mse_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), (alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
        ∂(modelLaw h H N θ α) =
      (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmse := mse_const_mul_alphaSqHat_modelLaw hh hm hH hN θ hα 1
  simp only [one_mul] at hmse
  rw [hmse]
  field_simp [hN0]
  ring

/-- **Corollary 3.8**: unbiasedness of `α̃² = (N / (N - 1)) α̂²` under `modelLaw`. -/
theorem integral_alphaSqTilde_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), alphaSqTilde h H N z.ofLp ∂(modelLaw h H N θ α) = α ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  simp_rw [alphaSqTilde_def]
  rw [integral_const_mul, integral_alphaSqHat_modelLaw hh hm hH hN θ hα]
  field_simp [hN0, hN1]

/-- **Corollary 3.8**: `Var(α̃²) = 2 α⁴ / (N - 1)` under `modelLaw`. -/
theorem variance_alphaSqTilde_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ α] =
      2 * α ^ 4 / ((N : ℝ) - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) =
      fun z ↦ ((N : ℝ) / ((N : ℝ) - 1)) * alphaSqHat h H N z.ofLp := by
    ext z; exact alphaSqTilde_def h H N z.ofLp
  rw [hfn, variance_const_mul ((N : ℝ) / ((N : ℝ) - 1)) _ (modelLaw h H N θ α),
    variance_alphaSqHat_modelLaw hh hm hH hN θ hα]
  field_simp [hN0, hN1]

/-- Positivity of the square-root bias factor `b_N` for `2 ≤ N`. -/
theorem biasFactor_pos {N : ℕ} (hN : 2 ≤ N) : 0 < biasFactor N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  rw [biasFactor_def]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hN0))
    (div_pos (Real.Gamma_pos_of_pos (half_pos hN0)) (Real.Gamma_pos_of_pos (half_pos hN1)))

private lemma biasFactor_eq_gammaRatio {N : ℕ} :
    biasFactor N =
      (Real.Gamma (((N : ℝ) - 1) / 2 + 1 / 2) / Real.Gamma (((N : ℝ) - 1) / 2)) /
        Real.sqrt ((N : ℝ) / 2) := by
  have h2 : (2 : ℝ) / (N : ℝ) = ((N : ℝ) / 2)⁻¹ := by ring
  rw [biasFactor_def, show ((N : ℝ) - 1) / 2 + 1 / 2 = (N : ℝ) / 2 by ring,
    h2, Real.sqrt_inv, mul_comm, ← div_eq_mul_inv]

/-- Upper bound `b_N < 1` for `2 ≤ N` (Corollary 3.8). -/
theorem biasFactor_lt_one {N : ℕ} (hN : 2 ≤ N) : biasFactor N < 1 := by
  have hx : 0 < ((N : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hN0 : 0 < (N : ℝ) / 2 := by linarith
  have hup := Real.Gamma_add_div_Gamma_le_rpow hx
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← Real.sqrt_eq_rpow] at hup
  have hlt : Real.sqrt (((N : ℝ) - 1) / 2) < Real.sqrt ((N : ℝ) / 2) :=
    Real.sqrt_lt_sqrt hx.le (by linarith)
  rw [biasFactor_eq_gammaRatio, div_lt_one (Real.sqrt_pos.mpr hN0)]
  exact hup.trans_lt hlt

/-- Membership `b_N ∈ (0, 1)` for `2 ≤ N` (Corollary 3.8). -/
theorem biasFactor_mem_Ioo {N : ℕ} (hN : 2 ≤ N) : biasFactor N ∈ Set.Ioo 0 1 :=
  ⟨biasFactor_pos hN, biasFactor_lt_one hN⟩

/-- Strict monotonicity of `b_N` on `[2, ∞)` (Corollary 3.8: `b_N ↑ 1`). -/
theorem strictMonoOn_biasFactor : StrictMonoOn biasFactor (Set.Ici 2) := by
  let g : ℝ → ℝ := fun x ↦
    Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x) -
      (1 / 2 : ℝ) * Real.log (x + 1 / 2)
  have hpos_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv g x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hreg0 : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k ↦
      ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hreg1 : ∀ k : ℕ, x + 1 / 2 ≠ -(k : ℝ) := fun k ↦
      ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hd1 : HasDerivAt (fun t ↦ Real.log (Real.Gamma (t + 1 / 2)))
        (Real.digamma (x + 1 / 2)) x := by
      simpa [Function.comp_def, id_eq] using
        (Real.hasDerivAt_log_Gamma hreg1).comp x ((hasDerivAt_id x).add_const (1 / 2))
    have hd2 : HasDerivAt (fun t ↦ Real.log (Real.Gamma t)) (Real.digamma x) x :=
      Real.hasDerivAt_log_Gamma hreg0
    have hd3 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (t + 1 / 2))
        ((1 / 2 : ℝ) * ((x + 1 / 2)⁻¹ * 1)) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ t + 1 / 2) 1 x := by
        simpa using (hasDerivAt_id x).add_const (1 / 2)
      exact ((Real.hasDerivAt_log (by linarith)).comp x harg).const_mul (1 / 2)
    have hdg : HasDerivAt g
        (Real.digamma (x + 1 / 2) - Real.digamma x -
          (1 / 2 : ℝ) * ((x + 1 / 2)⁻¹ * 1)) x :=
      (hd1.sub hd2).sub hd3
    rw [hdg.deriv]
    have hconc := Real.strictConcaveOn_digamma_Ioi.2 (Set.mem_Ioi.mpr hx0)
      (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith : x ≠ x + 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 by ring,
      Real.digamma_apply_add_one hreg0] at hconc
    have hrec_lt : 1 / (2 * (x + 1 / 2)) < 1 / (2 * x) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h3eq : (1 / 2 : ℝ) * ((x + 1 / 2)⁻¹ * 1) = 1 / (2 * (x + 1 / 2)) := by
      field_simp
    have hsplit : (1 / 2 : ℝ) * (x.digamma + 1 / x) = 1 / 2 * x.digamma + 1 / (2 * x) := by
      ring
    linarith
  have hg_mono : StrictMonoOn g (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hreg0 : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k ↦
        ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hreg1 : ∀ k : ℕ, x + 1 / 2 ≠ -(k : ℝ) := fun k ↦
        ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h1 := ((Real.hasDerivAt_log_Gamma hreg1).comp x
        ((hasDerivAt_id x).add_const (1 / 2))).continuousAt
      have h2 := (Real.hasDerivAt_log_Gamma hreg0).continuousAt
      have h3 : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t + 1 / 2)) x :=
        continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log (by dsimp; linarith))
      exact ((h1.sub h2).sub h3).continuousWithinAt
    · rw [interior_Ioi]
      exact hpos_deriv
  have hexp_g : ∀ N : ℕ, 2 ≤ N →
      biasFactor N = Real.exp (g (((N : ℝ) - 1) / 2)) := fun N hN ↦ by
    have hx : 0 < ((N : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
    have hx1 : 0 < (((N : ℝ) - 1) / 2 + 1 / 2) := by linarith
    rw [biasFactor_eq_gammaRatio]
    simp only [g, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hx),
      Real.exp_log (Real.Gamma_pos_of_pos hx1)]
    have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (((N : ℝ) - 1) / 2 + 1 / 2)) =
        Real.sqrt ((N : ℝ) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hx1, ← Real.sqrt_eq_rpow]
      congr 1; ring
    rw [hsqrt]
  intro M hM N hN hMN
  have hxM : (((M : ℝ) - 1) / 2) ∈ Set.Ioi (0 : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Set.mem_Ici.mp hM
    exact Set.mem_Ioi.mpr (by linarith)
  have hxN : (((N : ℝ) - 1) / 2) ∈ Set.Ioi (0 : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Set.mem_Ici.mp hN
    exact Set.mem_Ioi.mpr (by linarith)
  have hlt : ((M : ℝ) - 1) / 2 < ((N : ℝ) - 1) / 2 := by
    have : (M : ℝ) < N := Nat.cast_lt.mpr hMN; linarith
  rw [hexp_g M (Set.mem_Ici.mp hM), hexp_g N (Set.mem_Ici.mp hN), Real.exp_lt_exp]
  exact hg_mono hxM hxN hlt

/-- Asymptotic convergence `b_N → 1` as `N → ∞` (Corollary 3.8). -/
theorem tendsto_biasFactor : Tendsto biasFactor atTop (𝓝 1) := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlow_ev : ∀ᶠ N : ℕ in atTop, 1 - 1 / (N : ℝ) ≤ biasFactor N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hx : 0 < ((N : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
    have hlow := Real.mul_rpow_le_Gamma_add_div_Gamma hx
      (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hdiv := div_le_div_of_nonneg_right hlow (Real.sqrt_nonneg ((N : ℝ) / 2))
    rw [← biasFactor_eq_gammaRatio] at hdiv
    have hrpow : (((N : ℝ) - 1) / 2 + 1 / 2) ^ (1 / 2 - 1 : ℝ) =
        (Real.sqrt ((N : ℝ) / 2))⁻¹ := by
      rw [show ((N : ℝ) - 1) / 2 + 1 / 2 = (N : ℝ) / 2 by ring,
        show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [hrpow] at hdiv
    have heq : 1 - 1 / (N : ℝ) =
        (((N : ℝ) - 1) / 2 * (Real.sqrt ((N : ℝ) / 2))⁻¹) / Real.sqrt ((N : ℝ) / 2) := by
      have hs : Real.sqrt ((N : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [eq_div_iff hs, eq_mul_inv_iff_mul_eq₀ hs, mul_assoc, Real.mul_self_sqrt (by positivity)]
      field_simp [hN0.ne']
    exact heq ▸ hdiv
  have hup_ev : ∀ᶠ N : ℕ in atTop, biasFactor N ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (biasFactor_lt_one hN).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow_ev hup_ev

/-- **Corollary 3.8**: `E[α̂] = b_N α` under `modelLaw` (`α̂ := √(α̂²)`). -/
theorem integral_alphaHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), Real.sqrt (alphaSqHat h H N z.ofLp) ∂(modelLaw h H N θ α) =
      biasFactor N * α := by
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp)) =ᵐ[
      modelLaw h H N θ α]
      (fun q : ℝ ↦ (α / Real.sqrt N) * q ^ (1 / 2 : ℝ)) ∘
        fun z ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 := by
    filter_upwards [ae_pos_alphaSqHat_modelLaw hh hm hH hN θ hα] with z hz
    dsimp only [Function.comp_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hα.le,
      Real.sqrt_mul hN0.le]
    field_simp [hN0.ne', hα.ne']
  have hmeas : Measurable (fun q : ℝ ↦ (α / Real.sqrt N) * q ^ (1 / 2 : ℝ)) := by
    fun_prop
  rw [integral_congr_ae hfn, hlaw.integral_comp hmeas.aestronglyMeasurable,
    integral_const_mul, TauCeti.Probability.integral_rpow_chiSquaredMeasure hN1 (by linarith)]
  have h2half : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hsqrt_div : Real.sqrt 2 / Real.sqrt N = Real.sqrt (2 / N) :=
    (Real.sqrt_div zero_le_two N).symm
  rw [h2half, show ((N : ℝ) - 1) / 2 + 1 / 2 = (N : ℝ) / 2 by ring, biasFactor_def]
  calc (α / Real.sqrt N) * (Real.sqrt 2 * Real.Gamma ((N : ℝ) / 2) /
        Real.Gamma (((N : ℝ) - 1) / 2))
      = (Real.sqrt 2 / Real.sqrt N) *
          (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (((N : ℝ) - 1) / 2)) * α := by ring
    _ = Real.sqrt (2 / N) *
          (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (((N : ℝ) - 1) / 2)) * α := by
          rw [hsqrt_div]

/-- Exact unbiased estimator `α̂ / b_N` for `α` (Theorem 3.9). -/
theorem integral_alphaHat_div_biasFactor_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∫ z : EuclideanSpace ℝ (Fin N), Real.sqrt (alphaSqHat h H N z.ofLp) / biasFactor N
        ∂(modelLaw h H N θ α) = α := by
  simp_rw [div_eq_inv_mul]
  rw [integral_const_mul, integral_alphaHat_modelLaw hh hm hH hN θ hα,
    inv_mul_cancel_left₀ (biasFactor_pos hN).ne']

/-- **Remark 3.11**: within `{c α̂² : c ∈ ℝ}`, `MSE(c α̂²)` achieves its unique global
minimum at `c = N / (N + 1)` with exact MSE `2 α⁴ / (N + 1)`. -/
theorem mse_smul_opt_le_mse_const_mul_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin N),
        (((N : ℝ) / ((N : ℝ) + 1)) * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
        ∂(modelLaw h H N θ α) ≤
      ∫ z : EuclideanSpace ℝ (Fin N), (c * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
        ∂(modelLaw h H N θ α) := by
  rw [mse_const_mul_alphaSqHat_modelLaw hh hm hH hN θ hα,
    mse_const_mul_alphaSqHat_modelLaw hh hm hH hN θ hα]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNp : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN1 : 0 ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hdiff :
      ((c / N) ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) - 2 * (c / N) * ((N : ℝ) - 1) + 1) -
        (((((N : ℝ) / ((N : ℝ) + 1)) / N) ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) -
          2 * (((N : ℝ) / ((N : ℝ) + 1)) / N) * ((N : ℝ) - 1) + 1)) =
      ((N : ℝ) - 1) * ((N : ℝ) + 1) * (c / N - 1 / ((N : ℝ) + 1)) ^ 2 := by
    field_simp [hN0, hNp]; ring
  have hnonneg : 0 ≤ ((N : ℝ) - 1) * ((N : ℝ) + 1) * (c / N - 1 / ((N : ℝ) + 1)) ^ 2 := by
    positivity
  exact mul_le_mul_of_nonneg_left (by linarith [hdiff]) (pow_nonneg hα.le 4)

/-- **Remark 3.11**: exact strict MSE ordering
`MSE((N/(N+1)) α̂²) = 2α⁴/(N+1) < MSE(α̂²) = (2N-1)α⁴/N² < Var(α̃²) = 2α⁴/(N-1)`. -/
theorem mse_comparison_chain_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    let mseOpt := ∫ z : EuclideanSpace ℝ (Fin N),
        (((N : ℝ) / ((N : ℝ) + 1)) * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
        ∂(modelLaw h H N θ α)
    let mseMle := ∫ z : EuclideanSpace ℝ (Fin N),
        (alphaSqHat h H N z.ofLp - α ^ 2) ^ 2 ∂(modelLaw h H N θ α)
    let mseUmvu := ∫ z : EuclideanSpace ℝ (Fin N),
        (alphaSqTilde h H N z.ofLp - α ^ 2) ^ 2 ∂(modelLaw h H N θ α)
    mseOpt = 2 * α ^ 4 / ((N : ℝ) + 1) ∧
      mseMle = (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 ∧
      mseUmvu = 2 * α ^ 4 / ((N : ℝ) - 1) ∧
      mseOpt < mseMle ∧ mseMle < mseUmvu := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNp : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have h3N1 : (0 : ℝ) < 3 * (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hOpt : ∫ z : EuclideanSpace ℝ (Fin N),
      (((N : ℝ) / ((N : ℝ) + 1)) * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2
      ∂(modelLaw h H N θ α) = 2 * α ^ 4 / ((N : ℝ) + 1) := by
    rw [mse_const_mul_alphaSqHat_modelLaw hh hm hH hN θ hα]
    field_simp [hN0, hNp]; ring
  have hMle := mse_alphaSqHat_modelLaw hh hm hH hN θ hα
  have hUmvu : ∫ z : EuclideanSpace ℝ (Fin N),
      (alphaSqTilde h H N z.ofLp - α ^ 2) ^ 2 ∂(modelLaw h H N θ α) =
      2 * α ^ 4 / ((N : ℝ) - 1) := by
    have hfn : (fun z : EuclideanSpace ℝ (Fin N) ↦ (alphaSqTilde h H N z.ofLp - α ^ 2) ^ 2) =
        fun z ↦ (((N : ℝ) / ((N : ℝ) - 1)) * alphaSqHat h H N z.ofLp - α ^ 2) ^ 2 := by
      ext z; rw [alphaSqTilde_def]
    rw [hfn, mse_const_mul_alphaSqHat_modelLaw hh hm hH hN θ hα]
    field_simp [hN0, hN1]; ring
  have hlt1 : 2 * α ^ 4 / ((N : ℝ) + 1) < (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 := by
    rw [← sub_pos]
    have : (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 - 2 * α ^ 4 / ((N : ℝ) + 1) =
        α ^ 4 * ((N : ℝ) - 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by
      field_simp [hN0, hNp]; ring
    rw [this]
    positivity
  have hlt2 : (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 < 2 * α ^ 4 / ((N : ℝ) - 1) := by
    rw [← sub_pos]
    have : 2 * α ^ 4 / ((N : ℝ) - 1) - (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4 =
        (3 * (N : ℝ) - 1) * α ^ 4 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
      field_simp [hN0, hN1]; ring
    rw [this]
    positivity
  refine ⟨hOpt, hMle, hUmvu, ?_, ?_⟩
  · dsimp only; rw [hOpt, hMle]; exact hlt1
  · dsimp only; rw [hMle, hUmvu]; exact hlt2

/-- Process-level moments of `α̂²`, `α̂`, and `α̃²` on `(Ω, P)` (Corollary 3.8). -/
theorem process_moments_alphaSqHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    let Z := fun ω ↦ gridSample h N (driftedMmfbmProcess θ α B) ω
    (∫ ω, alphaSqHat h H N (Z ω) ∂P = ((N : ℝ) - 1) / (N : ℝ) * α ^ 2) ∧
      (Var[fun ω ↦ alphaSqHat h H N (Z ω); P] = 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4) ∧
      (∫ ω, (alphaSqHat h H N (Z ω) - α ^ 2) ^ 2 ∂P = (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 * α ^ 4) ∧
      (∫ ω, Real.sqrt (alphaSqHat h H N (Z ω)) ∂P = biasFactor N * α) ∧
      (∫ ω, alphaSqTilde h H N (Z ω) ∂P = α ^ 2) ∧
      (Var[fun ω ↦ alphaSqTilde h H N (Z ω); P] = 2 * α ^ 4 / ((N : ℝ) - 1)) := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← integral_alphaSqHat_modelLaw hh hm hH hN θ hα,
      ← hZ.integral_comp (measurable_alphaSqHat h H N).aestronglyMeasurable, hfn]
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) :=
      measurable_alphaSqHat h H N
    have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← variance_alphaSqHat_modelLaw hh hm hH hN θ hα, ← hZ.map_eq,
      variance_map hmeas.aemeasurable hZ.aemeasurable, hfn]
  · have hmeas : Measurable
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (alphaSqHat h H N z.ofLp - α ^ 2) ^ 2) :=
      ((measurable_alphaSqHat h H N).sub measurable_const).pow_const 2
    have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ (alphaSqHat h H N z.ofLp - α ^ 2) ^ 2) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ (alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2) ^ 2 := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← mse_alphaSqHat_modelLaw hh hm hH hN θ hα,
      ← hZ.integral_comp hmeas.aestronglyMeasurable, hfn]
  · have hmeas : Measurable
        (fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp)) :=
      (measurable_alphaSqHat h H N).sqrt
    have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp)) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ Real.sqrt (alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← integral_alphaHat_modelLaw hh hm hH hN θ hα,
      ← hZ.integral_comp hmeas.aestronglyMeasurable, hfn]
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) := by
      simp only [alphaSqTilde_def]; exact measurable_const.mul (measurable_alphaSqHat h H N)
    have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← integral_alphaSqTilde_modelLaw hh hm hH hN θ hα,
      ← hZ.integral_comp hmeas.aestronglyMeasurable, hfn]
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) := by
      simp only [alphaSqTilde_def]; exact measurable_const.mul (measurable_alphaSqHat h H N)
    have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) ∘
        gridSampleLp h N (driftedMmfbmProcess θ α B)) =
        fun ω ↦ alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) := by
      ext ω; simp only [Function.comp_apply, gridSampleLp_def]
    rw [← variance_alphaSqTilde_modelLaw hh hm hH hN θ hα, ← hZ.map_eq,
      variance_map hmeas.aemeasurable hZ.aemeasurable, hfn]

end MomentsAndBiasFactor

end Papers.arxiv_2609_16976
