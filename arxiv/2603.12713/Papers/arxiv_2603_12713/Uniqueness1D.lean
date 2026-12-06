module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12713.OriginThreshold

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Planar Dynamics: One-Dimensional Equilibrium Reduction and Uniqueness

Formalization of Section 5.2 (uniqueness of the interior equilibrium via one-dimensional reduction
and slope dominance) of `arXiv:2603.12713`, inside `namespace Papers.«arxiv-2603.12713»`.

## Main declarations

* `oneDimResidualG`, `oneDimResidualG_eq_zero_iff`, `isInteriorEquilibrium_iff_oneDimResidualG`,
  `isInteriorEquilibrium_iff_equalization_ratio`, `isInteriorEquilibrium_iff_slopeReductionR`:
  1D reduction residuals `G(W̄)` and `r(W̄)` and equivalence with interior equilibria.
* `ratioCurveDeriv`, `hasDerivAt_ratioCurve`, `ratioCurveDeriv_pos`,
  `hasDerivAt_slopeReductionR`, `strictAntiOn_slopeReductionR_of_slopeDominance`,
  `unique_interiorEquilibrium_of_slopeDominance`: derivative of `P̄(W̄)`, strict antitonicity of
  `r(W̄)` under slope dominance, and interior equilibrium uniqueness.
* `uniqueEquilHillCoeffs`, `uniqueEquilHillCoeffs_unique_equilibrium`, `uniqueEquilFeedback`,
  `uniqueEquilFeedback_existsUnique_interiorEquilibrium`: concrete admissible Hill and standing
  feedback witnesses satisfying slope dominance.

## Source correspondence

* `subsec:uniqueness_1d` (`eq:P_of_W`, `eq:G_def`, `eq:slope_dominance`, `eq:r_def`, `eq:Pprime`,
  `thm:unique_equilibrium_strong`): `oneDimResidualG`, `oneDimResidualG_eq_zero_iff`,
  `ratioCurveDeriv`, `hasDerivAt_ratioCurve`, `ratioCurveDeriv_pos`,
  `hasDerivAt_slopeReductionR`, `strictAntiOn_slopeReductionR_of_slopeDominance`,
  `unique_interiorEquilibrium_of_slopeDominance`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Metric Set Topology
open scoped NNReal

/-! ### Section 5.2: One-Dimensional Equilibrium Reduction and Uniqueness -/

section Uniqueness1D

/-- One-dimensional residual `G(W̄) = λ_R⁻¹(δ * Δ(W̄)) - P̄(W̄)` using the inverse of `λ_R` on
`[0, ∞)`. Meaningful whenever `δ * Δ(W̄) ∈ λ_R '' [0, ∞)` and `λ_R` is strictly decreasing on
`[0, ∞)`. -/
noncomputable def oneDimResidualG (F : LineageFeedback) (δ w : ℝ) : ℝ :=
  Function.invFunOn F.«λR» (Ici 0) (δ * F.diffGap w) - ratioCurve F δ w
/-- Definitional unfolding of `oneDimResidualG`. -/
theorem oneDimResidualG_def (F : LineageFeedback) (δ w : ℝ) : oneDimResidualG F δ w =
    Function.invFunOn F.«λR» (Ici 0) (δ * F.diffGap w) - ratioCurve F δ w := by rfl
/-- Evaluation lemma for `oneDimResidualG`. -/
@[simp, grind =] theorem oneDimResidualG_apply (F : LineageFeedback) (δ w : ℝ) :
    oneDimResidualG F δ w =
      Function.invFunOn F.«λR» (Ici 0) (δ * F.diffGap w) - ratioCurve F δ w := by rfl

/-- Algebraic equivalence between interior equilibria of `reducedField F δ` and the Equalization
and Ratio laws when `0 < δ` and `λ_P(W̄) ≠ 0`. -/
theorem isInteriorEquilibrium_iff_equalization_ratio {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hlamP : F.«λP» z.2 ≠ 0) : IsInteriorEquilibrium F δ z ↔
      0 < z.1 ∧ 0 < z.2 ∧ F.«λR» z.1 = δ * F.diffGap z.2 ∧ z.1 = ratioCurve F δ z.2 := by
  rw [isInteriorEquilibrium_iff, reducedField_apply, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]; constructor
  · rintro ⟨hz₁, hz₂, heq₁, heq₂⟩; have hsum : F.«λP» z.2 * z.1 = δ * z.2 := by linarith
    have hratio : z.1 = ratioCurve F δ z.2 := by rw [ratioCurve_apply, eq_div_iff hlamP]; linarith
    have heq_law : F.«λR» z.1 = δ * F.diffGap z.2 := by
      have h1 : (F.p₁ z.2 - F.p₂ z.2) * (F.«λP» z.2 * z.1) + F.«λR» z.1 * z.2 = 0 := by linarith
      rw [hsum] at h1
      rcases mul_eq_zero.mp (show (F.«λR» z.1 - δ * (F.p₂ z.2 - F.p₁ z.2)) * z.2 = 0 by
          linarith) with h0 | hz2_0
      · rw [LineageFeedback.diffGap_apply]; linarith
      · exact False.elim (hz₂.ne' hz2_0)
    exact ⟨hz₁, hz₂, heq_law, hratio⟩
  · rintro ⟨hz₁, hz₂, heq_law, hratio⟩
    have hmul : F.«λP» z.2 * z.1 = δ * z.2 := by rw [hratio, ratioCurve_apply]; field_simp [hlamP]
    rw [LineageFeedback.diffGap_apply] at heq_law
    exact ⟨hz₁, hz₂, by linear_combination (F.p₁ z.2 - F.p₂ z.2) * hmul + z.2 * heq_law,
      by linear_combination (1 - F.p₁ z.2 + F.p₂ z.2) * hmul - z.2 * heq_law⟩

/-- Equivalence between `slopeReductionR F δ z.2 = 0` (with `z.1 = ratioCurve F δ z.2`) and
interior equilibria of `reducedField F δ` under positivity of `δ` and `λ_P`. -/
theorem isInteriorEquilibrium_iff_slopeReductionR {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hlamP : 0 < F.«λP» z.2) : IsInteriorEquilibrium F δ z ↔
      0 < z.2 ∧ z.1 = ratioCurve F δ z.2 ∧ slopeReductionR F δ z.2 = 0 := by
  rw [isInteriorEquilibrium_iff_equalization_ratio hδ hlamP.ne']; constructor
  · rintro ⟨_, hz₂, heq_law, hratio⟩
    exact ⟨hz₂, hratio, by rw [slopeReductionR_apply, ← hratio, heq_law, sub_self]⟩
  · rintro ⟨hz₂, hratio, hr⟩; rw [slopeReductionR_apply, ← hratio, sub_eq_zero] at hr
    exact ⟨by rw [hratio, ratioCurve_apply]; exact div_pos (mul_pos hδ hz₂) hlamP,
      hz₂, hr.symm, hratio⟩

/-- Equivalence `G(W̄) = 0 ↔ IsInteriorEquilibrium F δ (P̄(W̄), W̄)` under strict antitonicity of
`λ_R` on `[0, ∞)`, positivity of `δ`, `W̄`, `λ_P(W̄)`, and `δ * Δ(W̄) ∈ λ_R '' [0, ∞)`. -/
theorem oneDimResidualG_eq_zero_iff {F : LineageFeedback} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (hlamP : 0 < F.«λP» w) (hanti : StrictAntiOn F.«λR» (Ici 0))
    (hrange : δ * F.diffGap w ∈ F.«λR» '' Ici 0) :
    oneDimResidualG F δ w = 0 ↔ IsInteriorEquilibrium F δ (ratioCurve F δ w, w) := by
  rw [oneDimResidualG_apply, sub_eq_zero, isInteriorEquilibrium_iff_equalization_ratio hδ hlamP.ne']
  have hr_pos : 0 < ratioCurve F δ w := by
    rw [ratioCurve_apply]; exact div_pos (mul_pos hδ hw) hlamP
  exact ⟨fun hinv ↦ ⟨hr_pos, hw, by rw [← hinv]; exact Function.invFunOn_eq hrange, rfl⟩,
    fun ⟨_, _, heq_law, _⟩ ↦ by rw [← heq_law]; exact hanti.injOn.leftInvOn_invFunOn hr_pos.le⟩

/-- Full coordinate equivalence characterizing interior equilibria via `oneDimResidualG`. -/
theorem isInteriorEquilibrium_iff_oneDimResidualG {F : LineageFeedback} {δ : ℝ} {z : ℝ × ℝ}
    (hδ : 0 < δ) (hlamP : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w)
    (hanti : StrictAntiOn F.«λR» (Ici 0)) : IsInteriorEquilibrium F δ z ↔
      0 < z.2 ∧ δ * F.diffGap z.2 ∈ F.«λR» '' Ici 0 ∧
        oneDimResidualG F δ z.2 = 0 ∧ z.1 = ratioCurve F δ z.2 := by
  constructor
  · intro hz; have hlamP_z := hlamP z.2 hz.2.1
    obtain ⟨_, _, heq_law, hratio⟩ :=
      (isInteriorEquilibrium_iff_equalization_ratio hδ hlamP_z.ne').mp hz
    have hrange : δ * F.diffGap z.2 ∈ F.«λR» '' Ici 0 := ⟨z.1, hz.1.le, heq_law⟩
    refine ⟨hz.2.1, hrange, ?_, hratio⟩
    rw [oneDimResidualG_eq_zero_iff hδ hz.2.1 hlamP_z hanti hrange]; simpa [hratio] using hz
  · rintro ⟨hz₂, hrange, hG, hratio⟩
    rw [show z = (ratioCurve F δ z.2, z.2) from Prod.ext hratio rfl]
    exact (oneDimResidualG_eq_zero_iff hδ hz₂ (hlamP z.2 hz₂) hanti hrange).mp hG

/-- Closed-form derivative `P̄'(W̄) = δ * (λ_P(W̄) - W̄ * λ_P'(W̄)) / λ_P(W̄)^2` (`eq:Pprime`). -/
noncomputable def ratioCurveDeriv (F : LineageFeedback) (δ w : ℝ) : ℝ :=
  δ * (F.«λP» w - w * deriv F.«λP» w) / F.«λP» w ^ 2

/-- Definitional unfolding of `ratioCurveDeriv`. -/
theorem ratioCurveDeriv_def (F : LineageFeedback) (δ w : ℝ) : ratioCurveDeriv F δ w =
    δ * (F.«λP» w - w * deriv F.«λP» w) / F.«λP» w ^ 2 := by rfl
/-- Evaluation lemma for `ratioCurveDeriv`. -/
@[simp, grind =] theorem ratioCurveDeriv_apply (F : LineageFeedback) (δ w : ℝ) :
    ratioCurveDeriv F δ w = δ * (F.«λP» w - w * deriv F.«λP» w) / F.«λP» w ^ 2 := by rfl
/-- Derivative of `ratioCurve F δ` at `w` for an explicit `HasDerivAt F.λP lamP' w`. -/
theorem hasDerivAt_ratioCurve_of_hasDerivAt {F : LineageFeedback} {δ w lamP' : ℝ}
    (hlamP : HasDerivAt F.«λP» lamP' w) (hlamP_ne : F.«λP» w ≠ 0) :
    HasDerivAt (ratioCurve F δ) (δ * (F.«λP» w - w * lamP') / F.«λP» w ^ 2) w := by
  have hnum : HasDerivAt (fun t : ℝ ↦ δ * t) δ w := by simpa using (hasDerivAt_id w).const_mul δ
  have hdiv := hnum.div hlamP hlamP_ne
  rw [show (fun t : ℝ ↦ δ * t) / F.«λP» = ratioCurve F δ from
    funext fun t ↦ (ratioCurve_apply F δ t).symm] at hdiv
  exact hdiv.congr_deriv (by ring)
/-- Derivative of `ratioCurve F δ` at `w` equals `ratioCurveDeriv F δ w`. -/
theorem hasDerivAt_ratioCurve {F : LineageFeedback} {δ w : ℝ}
    (hlamP : DifferentiableAt ℝ F.«λP» w) (hlamP_ne : F.«λP» w ≠ 0) :
    HasDerivAt (ratioCurve F δ) (ratioCurveDeriv F δ w) w := by
  rw [ratioCurveDeriv_apply]; exact hasDerivAt_ratioCurve_of_hasDerivAt hlamP.hasDerivAt hlamP_ne
/-- Strict positivity `P̄'(W̄) > 0` for `W̄ > 0` when `0 < δ`, `0 < λ_P(W̄)`, and `λ_P'(W̄) < 0`. -/
theorem ratioCurveDeriv_pos {F : LineageFeedback} {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (hlamP : 0 < F.«λP» w) (hlamP' : deriv F.«λP» w < 0) : 0 < ratioCurveDeriv F δ w := by
  rw [ratioCurveDeriv_apply]; have hmul : w * deriv F.«λP» w < 0 := mul_neg_of_pos_of_neg hw hlamP'
  exact div_pos (mul_pos hδ (by linarith)) (sq_pos_of_pos hlamP)
/-- Exact chain-rule derivative of the 1D reduction residual `r(W̄) = δ * Δ(W̄) - λ_R(P̄(W̄))`. -/
theorem hasDerivAt_slopeReductionR {F : LineageFeedback} {δ w : ℝ} (hp₁ : DifferentiableAt ℝ F.p₁ w)
    (hp₂ : DifferentiableAt ℝ F.p₂ w) (hlamP : DifferentiableAt ℝ F.«λP» w)
    (hlamP_ne : F.«λP» w ≠ 0) (hlamR : DifferentiableAt ℝ F.«λR» (ratioCurve F δ w)) :
    HasDerivAt (slopeReductionR F δ)
      (δ * deriv F.diffGap w - deriv F.«λR» (ratioCurve F δ w) * ratioCurveDeriv F δ w) w := by
  have hΔ : HasDerivAt F.diffGap (deriv F.diffGap w) w := by
    rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F)]
    exact (hp₂.fun_sub hp₁).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ F.«λR» (ratioCurve F δ t))
      (deriv F.«λR» (ratioCurve F δ w) * ratioCurveDeriv F δ w) w :=
    hlamR.hasDerivAt.comp w (hasDerivAt_ratioCurve hlamP hlamP_ne)
  rw [show slopeReductionR F δ = fun t ↦ δ * F.diffGap t - F.«λR» (ratioCurve F δ t) from
    funext (slopeReductionR_apply F δ)]
  exact (hΔ.const_mul δ).fun_sub hcomp
/-- **Strict antitonicity of `r(W̄)` under slope dominance (`thm:unique_equilibrium_strong`)**:
if `0 < δ`, `p₁, p₂, λ_P, λ_R` are differentiable on `(0, ∞)` with `0 < λ_P(W̄)` on `(0, ∞)`, and
`-λ_R'(P̄(W̄)) * P̄'(W̄) < -δ * Δ'(W̄)` for all `W̄ > 0`, then `slopeReductionR F δ` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_slopeReductionR_of_slopeDominance {F : LineageFeedback} {δ : ℝ} (hδ : 0 < δ)
    (hp₁ : DifferentiableOn ℝ F.p₁ (Ioi 0)) (hp₂ : DifferentiableOn ℝ F.p₂ (Ioi 0))
    (hlamP_pos : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w) (hlamP_diff : DifferentiableOn ℝ F.«λP» (Ioi 0))
    (hlamR_diff : DifferentiableOn ℝ F.«λR» (Ioi 0))
    (hdom : ∀ w ∈ Ioi (0 : ℝ),
      -deriv F.«λR» (ratioCurve F δ w) * ratioCurveDeriv F δ w < -δ * deriv F.diffGap w) :
    StrictAntiOn (slopeReductionR F δ) (Ioi 0) := by
  have hr_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt (slopeReductionR F δ)
      (δ * deriv F.diffGap w - deriv F.«λR» (ratioCurve F δ w) * ratioCurveDeriv F δ w) w :=
    fun w hw ↦ by
      have hP_pos : ratioCurve F δ w ∈ Ioi (0 : ℝ) := by
        rw [mem_Ioi, ratioCurve_apply]; exact div_pos (mul_pos hδ hw) (hlamP_pos w hw)
      exact hasDerivAt_slopeReductionR ((hp₁ w hw).differentiableAt (Ioi_mem_nhds hw))
        ((hp₂ w hw).differentiableAt (Ioi_mem_nhds hw))
        ((hlamP_diff w hw).differentiableAt (Ioi_mem_nhds hw)) (hlamP_pos w hw).ne'
        ((hlamR_diff _ hP_pos).differentiableAt (Ioi_mem_nhds hP_pos))
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun w hw ↦ (hr_deriv w hw).continuousAt.continuousWithinAt) fun w hw ↦ ?_
  rw [interior_Ioi] at hw; rw [(hr_deriv w hw).deriv]; linarith [hdom w hw]
/-- **Uniqueness of interior equilibrium (`thm:unique_equilibrium_strong`)**: under the slope
dominance condition on `(0, ∞)`, `reducedField F δ` admits at most one interior equilibrium in
`(0, ∞)²`. -/
theorem unique_interiorEquilibrium_of_slopeDominance {F : LineageFeedback} {δ : ℝ} (hδ : 0 < δ)
    (hp₁ : DifferentiableOn ℝ F.p₁ (Ioi 0)) (hp₂ : DifferentiableOn ℝ F.p₂ (Ioi 0))
    (hlamP_pos : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w) (hlamP_diff : DifferentiableOn ℝ F.«λP» (Ioi 0))
    (hlamR_diff : DifferentiableOn ℝ F.«λR» (Ioi 0))
    (hdom : ∀ w ∈ Ioi (0 : ℝ),
      -deriv F.«λR» (ratioCurve F δ w) * ratioCurveDeriv F δ w < -δ * deriv F.diffGap w) :
    ∀ z₁ z₂ : ℝ × ℝ, IsInteriorEquilibrium F δ z₁ → IsInteriorEquilibrium F δ z₂ →
      z₁ = z₂ := by
  have hanti := strictAntiOn_slopeReductionR_of_slopeDominance hδ hp₁ hp₂ hlamP_pos hlamP_diff
    hlamR_diff hdom
  intro z₁ z₂ hz₁ hz₂
  obtain ⟨hw₁, hr₁_eq, hr₁⟩ :=
    (isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos z₁.2 hz₁.2.1)).mp hz₁
  obtain ⟨hw₂, hr₂_eq, hr₂⟩ :=
    (isInteriorEquilibrium_iff_slopeReductionR hδ (hlamP_pos z₂.2 hz₂.2.1)).mp hz₂
  have hw_eq : z₁.2 = z₂.2 := hanti.injOn hw₁ hw₂ (hr₁.trans hr₂.symm)
  exact Prod.ext (by rw [hr₁_eq, hr₂_eq, hw_eq]) hw_eq
/-! #### Non-Vacuous Witnesses for `thm:unique_equilibrium_strong` -/
/-- Concrete `IsAdmissibleHill` witness (`mᵢ = 1`) satisfying all hypotheses of
`thm:unique_equilibrium_strong` at `δ = 1`: `p̂₁ = 1/8`, `p̂₂ = 1/2`, `λ̂_P = 1`, `λ̂_R = 1/10`,
`k₁ = 1/2`, `k₂ = 1`, `k₃ = 1/2`, `k₄ = 1`. -/
@[expose]
noncomputable def uniqueEquilHillCoeffs : HillCoeffs :=
  ⟨1 / 8, 1 / 2, 1, 1 / 10, 1 / 2, 1, 1 / 2, 1, 1, 1, 1, 1⟩
/-- Admissibility proof for `uniqueEquilHillCoeffs`. -/
instance instIsAdmissibleHillUniqueEquilHillCoeffs : IsAdmissibleHill uniqueEquilHillCoeffs :=
  ⟨by change (0 : ℝ) ≤ 1 / 8; norm_num, by change (0 : ℝ) ≤ 1 / 2; norm_num,
   by change (1 / 8 + 1 / 2 : ℝ) ≤ 1; norm_num,
   by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1 / 10; norm_num,
   by change (0 : ℝ) < 1 / 2; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (0 : ℝ) < 1 / 2; norm_num, by change (0 : ℝ) < 1; norm_num,
   by change (1 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 1; norm_num,
   by change (1 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 1; norm_num⟩
private lemma ueh_p₁ (w : ℝ) : uniqueEquilHillCoeffs.toFeedback.p₁ w = (1 / 8) / (1 + w / 2) := by
  rw [HillCoeffs.toFeedback_p₁, show uniqueEquilHillCoeffs.pHat₁ = 1 / 8 from rfl,
    show uniqueEquilHillCoeffs.k₁ = 1 / 2 from rfl, show uniqueEquilHillCoeffs.m₁ = 1 from rfl,
    hillMap_def]; simp [Real.rpow_one]; ring
private lemma ueh_p₂ (w : ℝ) : uniqueEquilHillCoeffs.toFeedback.p₂ w = (1 / 2) / (1 + w) := by
  rw [HillCoeffs.toFeedback_p₂, show uniqueEquilHillCoeffs.pHat₂ = 1 / 2 from rfl,
    show uniqueEquilHillCoeffs.k₂ = 1 from rfl, show uniqueEquilHillCoeffs.m₂ = 1 from rfl,
    hillMap_def]; simp [Real.rpow_one]
private lemma ueh_lamP (w : ℝ) : uniqueEquilHillCoeffs.toFeedback.«λP» w = 1 / (1 + w / 2) := by
  rw [HillCoeffs.«toFeedback_λP», show uniqueEquilHillCoeffs.«λHatP» = 1 from rfl,
    show uniqueEquilHillCoeffs.k₃ = 1 / 2 from rfl, show uniqueEquilHillCoeffs.m₃ = 1 from rfl,
    hillMap_def]; simp [Real.rpow_one]; ring
/-- Verification that `(uniqueEquilHillCoeffs, δ = 1)` satisfies every hypothesis of
`thm:unique_equilibrium_strong` (`λ_P > 0`, `λ_P' < 0`, `λ_R' < 0`, `Δ ≥ 0`, `Δ' < 0`, `P̄' > 0`,
and global slope dominance on `(0, ∞)`), hence `r` is strictly decreasing and there is at most
one interior equilibrium. -/
theorem uniqueEquilHillCoeffs_unique_equilibrium :
    let F := uniqueEquilHillCoeffs.toFeedback
    (∀ w ∈ Ici (0 : ℝ), 0 ≤ F.diffGap w) ∧
    (∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w ∧ deriv F.«λP» w < 0 ∧
      deriv F.diffGap w < 0 ∧ 0 < ratioCurveDeriv F 1 w ∧
      -deriv F.«λR» (ratioCurve F 1 w) * ratioCurveDeriv F 1 w < -1 * deriv F.diffGap w) ∧
    (∀ p ∈ Ioi (0 : ℝ), deriv F.«λR» p < 0) ∧ StrictAntiOn (slopeReductionR F 1) (Ioi 0) ∧
    (∀ z₁ z₂ : ℝ × ℝ, IsInteriorEquilibrium F 1 z₁ → IsInteriorEquilibrium F 1 z₂ →
      z₁ = z₂) := by
  intro F
  have hΔ_nn : ∀ w ∈ Ici (0 : ℝ), 0 ≤ F.diffGap w := fun w hw ↦ by
    have hw0 : 0 ≤ w := hw
    rw [LineageFeedback.diffGap_apply, ueh_p₁, ueh_p₂, sub_nonneg,
      div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlamP_pos : ∀ w ∈ Ioi (0 : ℝ), 0 < F.«λP» w := fun w hw ↦ by
    have hw0 : 0 < w := hw; rw [ueh_lamP]; positivity
  have hlamP_neg :=
    «deriv_toFeedback_λP_neg» uniqueEquilHillCoeffs (by change (0 : ℝ) < 1; norm_num)
  have hlamR_neg :=
    «deriv_toFeedback_λR_neg» uniqueEquilHillCoeffs (by change (0 : ℝ) < 1 / 10; norm_num)
  have hp₁_diff := (contDiffOn_Ioi_toFeedback_p₁ uniqueEquilHillCoeffs).differentiableOn one_ne_zero
  have hp₂_diff := (contDiffOn_Ioi_toFeedback_p₂ uniqueEquilHillCoeffs).differentiableOn one_ne_zero
  have hlamP_diff := («contDiffOn_Ioi_toFeedback_λP» uniqueEquilHillCoeffs).differentiableOn
    one_ne_zero
  have hlamR_diff := («contDiffOn_Ioi_toFeedback_λR» uniqueEquilHillCoeffs).differentiableOn
    one_ne_zero
  have hΔ_deriv : ∀ w ∈ Ioi (0 : ℝ),
      deriv F.diffGap w = (1 / 8) * (1 / 2) / (1 + w / 2) ^ 2 - (1 / 2) / (1 + w) ^ 2 :=
    fun w hw ↦ by
      have hd1 : HasDerivAt F.p₁ (-(1 / 8) * (1 / 2) / (1 + w / 2) ^ 2) w := by
        rw [HillCoeffs.toFeedback_p₁, show uniqueEquilHillCoeffs.pHat₁ = 1 / 8 from rfl,
          show uniqueEquilHillCoeffs.k₁ = 1 / 2 from rfl,
          show uniqueEquilHillCoeffs.m₁ = 1 from rfl]
        exact (hasDerivAt_hillMap (a := 1 / 8) (k := 1 / 2) (m := 1)
          (by norm_num) hw).congr_deriv (by simp [Real.rpow_one]; ring)
      have hd2 : HasDerivAt F.p₂ (-(1 / 2) / (1 + w) ^ 2) w := by
        rw [HillCoeffs.toFeedback_p₂, show uniqueEquilHillCoeffs.pHat₂ = 1 / 2 from rfl,
          show uniqueEquilHillCoeffs.k₂ = 1 from rfl, show uniqueEquilHillCoeffs.m₂ = 1 from rfl]
        exact (hasDerivAt_hillMap (a := 1 / 2) (k := 1) (m := 1)
          (by norm_num) hw).congr_deriv (by simp [Real.rpow_one])
      rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F),
        (hd2.fun_sub hd1).deriv]; ring
  have hΔ_neg : ∀ w ∈ Ioi (0 : ℝ), deriv F.diffGap w < 0 := fun w hw ↦ by
    have hw0 : 0 < w := hw
    rw [hΔ_deriv w hw, sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hdom : ∀ w ∈ Ioi (0 : ℝ),
      -deriv F.«λR» (ratioCurve F 1 w) * ratioCurveDeriv F 1 w < -1 * deriv F.diffGap w :=
    fun w hw ↦ by
      have hw_pos : 0 < w := hw
      have hP_val : ratioCurve F 1 w = w * (1 + w / 2) := by
        rw [ratioCurve_apply, ueh_lamP]; field_simp [show 1 + w / 2 ≠ 0 by linarith]
      have hlamP_d : deriv F.«λP» w = -(1 / 2) / (1 + w / 2) ^ 2 := by
        rw [HillCoeffs.«toFeedback_λP», show uniqueEquilHillCoeffs.«λHatP» = 1 from rfl,
          show uniqueEquilHillCoeffs.k₃ = 1 / 2 from rfl,
          show uniqueEquilHillCoeffs.m₃ = 1 from rfl, deriv_hillMap (by norm_num) hw_pos]
        simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]; ring_nf
      have hP'_val : ratioCurveDeriv F 1 w = 1 + w := by
        rw [ratioCurveDeriv_apply, ueh_lamP, hlamP_d]
        field_simp [show 1 + w / 2 ≠ 0 by linarith]; ring
      have hP_pos : 0 < ratioCurve F 1 w := by rw [hP_val]; positivity
      have hlamR_d : deriv F.«λR» (ratioCurve F 1 w) = -(1 / 10) / (1 + w + w ^ 2 / 2) ^ 2 := by
        rw [HillCoeffs.«toFeedback_λR», show uniqueEquilHillCoeffs.«λHatR» = 1 / 10 from rfl,
          show uniqueEquilHillCoeffs.k₄ = 1 from rfl, show uniqueEquilHillCoeffs.m₄ = 1 from rfl,
          deriv_hillMap (by norm_num) hP_pos, hP_val]
        simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul, mul_one]; ring_nf
      rw [hlamR_d, hP'_val, hΔ_deriv w hw]
      have hlower : 1 / (4 * (1 + w) ^ 2) ≤
          -1 * ((1 / 8) * (1 / 2) / (1 + w / 2) ^ 2 - (1 / 2) / (1 + w) ^ 2) := by
        rw [show -1 * ((1 / 8) * (1 / 2) / (1 + w / 2) ^ 2 - (1 / 2) / (1 + w) ^ 2) =
            (1 / 2) / (1 + w) ^ 2 - (1 / 16) / (1 + w / 2) ^ 2 by ring, le_sub_iff_add_le,
          show 1 / (4 * (1 + w) ^ 2) + (1 / 16) / (1 + w / 2) ^ 2 =
            (4 * (1 + w / 2) ^ 2 + (1 + w) ^ 2) / (16 * (1 + w) ^ 2 * (1 + w / 2) ^ 2) by
            field_simp [show 1 + w ≠ 0 by linarith, show 1 + w / 2 ≠ 0 by linarith]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg w]
      have hstrict : -(-(1 / 10) / (1 + w + w ^ 2 / 2) ^ 2) * (1 + w) < 1 / (4 * (1 + w) ^ 2) := by
        rw [show -(-(1 / 10) / (1 + w + w ^ 2 / 2) ^ 2) * (1 + w) =
            (1 + w) / (10 * (1 + w + w ^ 2 / 2) ^ 2) by
            field_simp [show 1 + w + w ^ 2 / 2 ≠ 0 by positivity],
          div_lt_div_iff₀ (by positivity) (by positivity)]
        have hw4 : 0 ≤ w ^ 4 := pow_nonneg hw_pos.le 4; nlinarith [sq_nonneg w]
      exact hstrict.trans_le hlower
  exact ⟨hΔ_nn, fun w hw ↦ ⟨hlamP_pos w hw, hlamP_neg w hw, hΔ_neg w hw,
      ratioCurveDeriv_pos one_pos hw (hlamP_pos w hw) (hlamP_neg w hw), hdom w hw⟩,
    hlamR_neg, strictAntiOn_slopeReductionR_of_slopeDominance one_pos hp₁_diff hp₂_diff hlamP_pos
      hlamP_diff hlamR_diff hdom, unique_interiorEquilibrium_of_slopeDominance one_pos hp₁_diff
      hp₂_diff hlamP_pos hlamP_diff hlamR_diff hdom⟩
/-- Concrete bounded, strictly decreasing `C¹` `LineageFeedback` witness (`p₁(w) = (1/8)/(1+w)`,
`p₂(w) = 1/4 + (1/2)/(1+w)`, `λ_P(w) = 1/(1+w)`, `λ_R(p) = 1/2 + (1/10)/(1+p)`) satisfying
`IsStandingFeedback`, all hypotheses of `thm:unique_equilibrium_strong` at `δ = 1`, AND admitting
a unique interior equilibrium `∃! z, IsInteriorEquilibrium uniqueEquilFeedback 1 z`. -/
@[expose]
noncomputable def uniqueEquilFeedback : LineageFeedback where
  p₁ w := (1 / 8 : ℝ) / (1 + w); p₂ w := 1 / 4 + (1 / 2 : ℝ) / (1 + w)
  «λP» w := 1 / (1 + w); «λR» p := 1 / 2 + (1 / 10 : ℝ) / (1 + p)
private lemma uef_p₁ (w : ℝ) : uniqueEquilFeedback.p₁ w = 0 + (1 / 8 : ℝ) / (1 + w) := by
  change (1 / 8 : ℝ) / (1 + w) = 0 + (1 / 8 : ℝ) / (1 + w); ring
private lemma uef_p₂ (w : ℝ) : uniqueEquilFeedback.p₂ w = 1 / 4 + (1 / 2 : ℝ) / (1 + w) := rfl
private lemma uef_lamP (w : ℝ) : uniqueEquilFeedback.«λP» w = 0 + (1 : ℝ) / (1 + w) := by
  change (1 : ℝ) / (1 + w) = 0 + (1 : ℝ) / (1 + w); ring
private lemma uef_lamR (p : ℝ) : uniqueEquilFeedback.«λR» p = 1 / 2 + (1 / 10 : ℝ) / (1 + p) := rfl
private lemma lipschitzOnWith_inv_one_add (a b : ℝ) (ha : 0 ≤ a) :
    LipschitzOnWith ⟨a, ha⟩ (fun x : ℝ ↦ b + a / (1 + x)) (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx1 : 1 ≤ 1 + x := by linarith [mem_Ici.mp hx]
  have hy1 : 1 ≤ 1 + y := by linarith [mem_Ici.mp hy]
  have hden_pos : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  rw [Real.dist_eq, Real.dist_eq, show (b + a / (1 + x)) - (b + a / (1 + y)) =
      a * ((y - x) / ((1 + x) * (1 + y))) by
      field_simp [show 1 + x ≠ 0 by linarith, show 1 + y ≠ 0 by linarith]; ring,
    abs_mul, abs_of_nonneg ha, abs_div, abs_of_pos hden_pos, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (div_le_self (abs_nonneg (x - y)) (one_le_mul_of_one_le_of_one_le hx1 hy1)) ha
/-- Standing feedback proof for `uniqueEquilFeedback`. -/
instance instIsStandingFeedbackUniqueEquilFeedback : IsStandingFeedback uniqueEquilFeedback where
  p₁_nonneg w hw := by have hw0 : 0 ≤ w := hw; rw [uef_p₁, zero_add]; positivity
  p₂_nonneg w hw := by have hw0 : 0 ≤ w := hw; rw [uef_p₂]; positivity
  p₁_add_p₂_le_one w hw := by
    rw [uef_p₁, uef_p₂, zero_add]
    have hinv : 1 / (1 + w) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [mem_Ici.mp hw]) (by linarith [mem_Ici.mp hw])
    nlinarith [show (1 / 8 : ℝ) / (1 + w) + (1 / 4 + (1 / 2) / (1 + w)) =
      1 / 4 + (5 / 8) * (1 / (1 + w)) by ring]
  «λP_nonneg» w hw := by have hw0 : 0 ≤ w := hw; rw [uef_lamP, zero_add]; positivity
  «λR_nonneg» p hp := by have hp0 : 0 ≤ p := hp; rw [uef_lamR]; positivity
  «bdd_λP» := ⟨1, fun w hw ↦ by
    rw [uef_lamP, zero_add]
    exact div_le_one_of_le₀ (by linarith [mem_Ici.mp hw]) (by linarith [mem_Ici.mp hw])⟩
  «bdd_λR» := ⟨3 / 5, fun p hp ↦ by
    rw [uef_lamR]
    have hinv : (1 / 10 : ℝ) / (1 + p) ≤ 1 / 10 :=
      div_le_self (by norm_num) (by linarith [mem_Ici.mp hp])
    linarith⟩
  lip_p₁ := ⟨⟨1 / 8, by norm_num⟩, fun x hx y hy ↦ by
    simpa only [uef_p₁] using lipschitzOnWith_inv_one_add (1 / 8) 0 (by norm_num) hx hy⟩
  lip_p₂ := ⟨⟨1 / 2, by norm_num⟩, fun x hx y hy ↦ by
    simpa only [uef_p₂] using lipschitzOnWith_inv_one_add (1 / 2) (1 / 4) (by norm_num) hx hy⟩
  «lip_λP» := ⟨1, fun x hx y hy ↦ by
    have h := lipschitzOnWith_inv_one_add 1 0 zero_le_one hx hy
    dsimp only at h; rw [← uef_lamP x, ← uef_lamP y] at h
    have h1 : (⟨1, zero_le_one⟩ : ℝ≥0) = 1 := rfl; rw [h1] at h; exact h⟩
  «lip_λR» := ⟨⟨1 / 10, by norm_num⟩, fun x hx y hy ↦ by
    simpa only [uef_lamR] using lipschitzOnWith_inv_one_add (1 / 10) (1 / 2) (by norm_num) hx hy⟩
private lemma hasDerivAt_inv_one_add (a b x : ℝ) (hx : 1 + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ b + a / (1 + t)) (-a / (1 + x) ^ 2) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  exact ((((hden.inv hx).const_mul a).const_add b).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv (by ring)
/-- Existence and uniqueness witness: `uniqueEquilFeedback` at `δ = 1` satisfies every hypothesis of
`thm:unique_equilibrium_strong` and admits a unique interior equilibrium in `(0, ∞)²`. -/
theorem uniqueEquilFeedback_existsUnique_interiorEquilibrium :
    ∃! z : ℝ × ℝ, IsInteriorEquilibrium uniqueEquilFeedback 1 z := by
  have hd : ∀ (a b w : ℝ) (f : ℝ → ℝ) (hf : ∀ t, f t = b + a / (1 + t)),
      0 ≤ w → HasDerivAt f (-a / (1 + w) ^ 2) w := fun a b w f hf hw ↦ by
    simpa only [show (fun t : ℝ ↦ b + a / (1 + t)) = f from funext fun t ↦ (hf t).symm] using
      hasDerivAt_inv_one_add a b w (by linarith)
  have hp₁_d := fun w hw ↦ hd (1 / 8) 0 w uniqueEquilFeedback.p₁ uef_p₁ hw
  have hp₂_d := fun w hw ↦ hd (1 / 2) (1 / 4) w uniqueEquilFeedback.p₂ uef_p₂ hw
  have hlamP_d := fun w hw ↦ hd 1 0 w uniqueEquilFeedback.«λP» uef_lamP hw
  have hlamR_d := fun p hp ↦ hd (1 / 10) (1 / 2) p uniqueEquilFeedback.«λR» uef_lamR hp
  have hlamP_pos : ∀ w ∈ Ioi (0 : ℝ), 0 < uniqueEquilFeedback.«λP» w := fun w hw ↦ by
    have hw0 : 0 < w := hw; rw [uef_lamP, zero_add]; positivity
  have hdom : ∀ w ∈ Ioi (0 : ℝ),
      -deriv uniqueEquilFeedback.«λR» (ratioCurve uniqueEquilFeedback 1 w) *
        ratioCurveDeriv uniqueEquilFeedback 1 w < -1 * deriv uniqueEquilFeedback.diffGap w :=
    fun w hw ↦ by
      have hw_pos : 0 < w := hw
      have hP_val : ratioCurve uniqueEquilFeedback 1 w = w * (1 + w) := by
        rw [ratioCurve_apply, uef_lamP, zero_add]; field_simp [show 1 + w ≠ 0 by linarith]
      have hP_pos : 0 < ratioCurve uniqueEquilFeedback 1 w := by rw [hP_val]; positivity
      have hP'_val : ratioCurveDeriv uniqueEquilFeedback 1 w = 1 + 2 * w := by
        rw [ratioCurveDeriv_apply, (hlamP_d w hw_pos.le).deriv, uef_lamP, zero_add]
        field_simp [show 1 + w ≠ 0 by linarith]; ring
      have hlamR_deriv : deriv uniqueEquilFeedback.«λR» (ratioCurve uniqueEquilFeedback 1 w) =
          -(1 / 10) / (1 + w + w ^ 2) ^ 2 := by
        rw [(hlamR_d _ hP_pos.le).deriv, hP_val]; ring_nf
      have hΔ_deriv : deriv uniqueEquilFeedback.diffGap w = -(3 / 8) / (1 + w) ^ 2 := by
        rw [show uniqueEquilFeedback.diffGap = fun t ↦
            uniqueEquilFeedback.p₂ t - uniqueEquilFeedback.p₁ t from
            funext (LineageFeedback.diffGap_apply uniqueEquilFeedback),
          ((hp₂_d w hw_pos.le).fun_sub (hp₁_d w hw_pos.le)).deriv]; ring
      rw [hlamR_deriv, hP'_val, hΔ_deriv,
        show -(-(1 / 10) / (1 + w + w ^ 2) ^ 2) * (1 + 2 * w) =
          (1 + 2 * w) / (10 * (1 + w + w ^ 2) ^ 2) by
          field_simp [show 1 + w + w ^ 2 ≠ 0 by positivity],
        show -1 * (-(3 / 8) / (1 + w) ^ 2) = 3 / (8 * (1 + w) ^ 2) by
          field_simp [show 1 + w ≠ 0 by positivity],
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hw4 : 0 ≤ w ^ 4 := pow_nonneg hw_pos.le 4; nlinarith [sq_nonneg w]
  have huniq := unique_interiorEquilibrium_of_slopeDominance one_pos
    (fun w hw ↦ (hp₁_d w hw.le).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hp₂_d w hw.le).differentiableAt.differentiableWithinAt) hlamP_pos
    (fun w hw ↦ (hlamP_d w hw.le).differentiableAt.differentiableWithinAt)
    (fun p hp ↦ (hlamR_d p hp.le).differentiableAt.differentiableWithinAt) hdom
  have hr_cont : ContinuousOn (slopeReductionR uniqueEquilFeedback 1) (Icc 0 2) := fun w hw ↦ by
    have hΔ_c := ((hp₂_d w hw.1).fun_sub (hp₁_d w hw.1)).continuousAt
    have hlamP_ne : uniqueEquilFeedback.«λP» w ≠ 0 := by
      rw [uef_lamP, zero_add]; exact (div_pos one_pos (by linarith [hw.1])).ne'
    have hP_c := (hasDerivAt_ratioCurve (δ := 1) (hlamP_d w hw.1).differentiableAt
      hlamP_ne).continuousAt
    have hP_nn : 0 ≤ ratioCurve uniqueEquilFeedback 1 w := by
      rw [ratioCurve_apply, uef_lamP, zero_add]
      exact div_nonneg (mul_nonneg zero_le_one hw.1) (div_nonneg zero_le_one (by linarith [hw.1]))
    rw [show slopeReductionR uniqueEquilFeedback 1 = fun t ↦ 1 * (uniqueEquilFeedback.p₂ t -
        uniqueEquilFeedback.p₁ t) - uniqueEquilFeedback.«λR» (ratioCurve uniqueEquilFeedback 1 t)
      from funext fun t ↦ by rw [slopeReductionR_apply, LineageFeedback.diffGap_apply]]
    exact ((continuousAt_const.mul hΔ_c).sub
      ((hlamR_d _ hP_nn).continuousAt.comp hP_c)).continuousWithinAt
  have hr0 : 0 < slopeReductionR uniqueEquilFeedback 1 0 := by
    rw [slopeReductionR_apply, ratioCurve_zero, LineageFeedback.diffGap_apply,
      uef_p₁, uef_p₂, uef_lamR]; norm_num
  have hr2 : slopeReductionR uniqueEquilFeedback 1 2 < 0 := by
    rw [slopeReductionR_apply, ratioCurve_apply, LineageFeedback.diffGap_apply,
      uef_p₁, uef_p₂, uef_lamP, uef_lamR]; norm_num
  obtain ⟨w, hw_mem, hw_root⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 2 by norm_num) hr_cont ⟨hr2.le, hr0.le⟩
  have hw_pos : 0 < w := lt_of_le_of_ne hw_mem.1 fun h0 ↦ by rw [← h0] at hw_root; linarith
  have heq : IsInteriorEquilibrium uniqueEquilFeedback 1
      (ratioCurve uniqueEquilFeedback 1 w, w) :=
    (isInteriorEquilibrium_iff_slopeReductionR one_pos (hlamP_pos w hw_pos)).mpr
      ⟨hw_pos, rfl, hw_root⟩
  exact ⟨(ratioCurve uniqueEquilFeedback 1 w, w), heq, fun z hz ↦ huniq z _ hz heq⟩

end Uniqueness1D

attribute [nolint defsWithUnderscore]
  oneDimResidualG ratioCurveDeriv uniqueEquilHillCoeffs uniqueEquilFeedback

end Papers.arxiv_2603_12713
end
