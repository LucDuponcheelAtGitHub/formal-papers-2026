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

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_2603_12713.Uniqueness1D

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Planar Dynamics: Compensatory Feedback, Negative Divergence, and Bendixson No-Cycles

Formalization of compensatory feedback, negative divergence, and exclusion of periodic orbits via
Bendixson's criterion (`subsec:comp_feedback_global`, `arXiv:2603.12713`), inside
`namespace Papers.arxiv_2603_12713`.

## Main declarations

* `IsCompensatoryFeedback`, `isCompensatoryFeedback_of_hill_equal_gains`,
  `instIsCompensatoryFeedbackRefHillCoeffs`, `instIsCompensatoryFeedbackCryptHillCoeffs`:
  compensatory feedback class and admissible Hill instances.
* `refHillCoeffs_deriv_diffGap_zero`: boundary counterexample showing `Δ'(0) = 0` for the
  reference Hill family (`m₁ = m₂ = 2`).
* `reducedFieldDivergence`, `reducedFieldDivergence_eq_complex_div`, `reducedFieldDivergence_neg`,
  `reducedFieldDivergence_lt_neg_delta`: exact planar divergence and strict negative bounds
  `∇ · G(P̄, W̄) ≤ -δ < 0` (and `< -δ` for strictly decreasing `λ_P`) on `(0, ∞)²`.
* `not_simpleClosed_tangent_reducedField`, `not_nonconst_periodic_sol_reducedField`,
  `no_cycles_hill`, `no_cycles_refHillCoeffs`, `no_cycles_cryptHillCoeffs`: exclusion of simple
  closed tangent curves and non-constant periodic trajectories in `(0, ∞)²`.

## Source correspondence

* `subsec:comp_feedback_global` (`def:comp_feedback`, `eq:neg_div`, `thm:no_cycles`):
  `IsCompensatoryFeedback`, `reducedFieldDivergence`, `reducedFieldDivergence_neg`,
  `reducedFieldDivergence_lt_neg_delta`, `not_simpleClosed_tangent_reducedField`,
  `not_nonconst_periodic_sol_reducedField`.
-/

public section

namespace Papers.arxiv_2603_12713

open Filter Metric Set Topology
open scoped NNReal

private lemma ueh_p₁ (w : ℝ) : uniqueEquilHillCoeffs.toFeedback.p₁ w = (1 / 8) / (1 + w / 2) := by
  rw [HillCoeffs.toFeedback_p₁, show uniqueEquilHillCoeffs.pHat₁ = 1 / 8 from rfl,
    show uniqueEquilHillCoeffs.k₁ = 1 / 2 from rfl, show uniqueEquilHillCoeffs.m₁ = 1 from rfl,
    hillMap_def]; simp [Real.rpow_one]; ring
private lemma ueh_p₂ (w : ℝ) : uniqueEquilHillCoeffs.toFeedback.p₂ w = (1 / 2) / (1 + w) := by
  rw [HillCoeffs.toFeedback_p₂, show uniqueEquilHillCoeffs.pHat₂ = 1 / 2 from rfl,
    show uniqueEquilHillCoeffs.k₂ = 1 from rfl, show uniqueEquilHillCoeffs.m₂ = 1 from rfl,
    hillMap_def]; simp [Real.rpow_one]

/-! ### Compensatory Feedback, Negative Divergence, and Bendixson No-Cycles -/

section CompensatoryAndBendixson

/-- Compensatory feedback regime (`def:comp_feedback`) on `(0, ∞)`: `p₁` and `p₂` are
differentiable on `(0, ∞)` with `p₁'(W̄) > p₂'(W̄)` (`Δ'(W̄) < 0`) and `p₁(W̄) < p₂(W̄)`
(`Δ(W̄) > 0`) for all `W̄ > 0`. -/
class IsCompensatoryFeedback (F : LineageFeedback) : Prop where
  /-- Differentiability of `p₁` on `(0, ∞)`. -/
  differentiableOn_p₁ : DifferentiableOn ℝ F.p₁ (Ioi 0)
  /-- Differentiability of `p₂` on `(0, ∞)`. -/
  differentiableOn_p₂ : DifferentiableOn ℝ F.p₂ (Ioi 0)
  /-- Strict negativity of `Δ'(W̄) = p₂'(W̄) - p₁'(W̄)` on `(0, ∞)`. -/
  deriv_diffGap_neg : ∀ w ∈ Ioi (0 : ℝ), deriv F.p₂ w < deriv F.p₁ w
  /-- Strict positivity of `Δ(W̄) = p₂(W̄) - p₁(W̄)` on `(0, ∞)`. -/
  diffGap_pos : ∀ w ∈ Ioi (0 : ℝ), F.p₁ w < F.p₂ w

namespace IsCompensatoryFeedback
variable {F : LineageFeedback} [IsCompensatoryFeedback F]
/-- Positivity of `F.diffGap` on `(0, ∞)`. -/
theorem diffGap_pos' : ∀ w ∈ Ioi (0 : ℝ), 0 < F.diffGap w := fun w hw ↦ by
  rw [LineageFeedback.diffGap_apply]; exact sub_pos.mpr (diffGap_pos (F := F) w hw)
/-- Negativity of `deriv F.diffGap` on `(0, ∞)`. -/
theorem deriv_diffGap_neg' : ∀ w ∈ Ioi (0 : ℝ), deriv F.diffGap w < 0 := fun w hw ↦ by
  have hp₁ := (differentiableOn_p₁ (F := F) w hw).differentiableAt (Ioi_mem_nhds hw)
  have hp₂ := (differentiableOn_p₂ (F := F) w hw).differentiableAt (Ioi_mem_nhds hw)
  rw [show F.diffGap = fun t ↦ F.p₂ t - F.p₁ t from funext (LineageFeedback.diffGap_apply F),
    (hp₂.hasDerivAt.fun_sub hp₁.hasDerivAt).deriv]
  exact sub_neg.mpr (deriv_diffGap_neg (F := F) w hw)
end IsCompensatoryFeedback

/-- Any admissible `HillCoeffs` with `p̂₁ < p̂₂`, equal gains `k₁ = k₂`, and equal exponents
`m₁ = m₂` induces a compensatory `LineageFeedback` on `(0, ∞)`. -/
theorem isCompensatoryFeedback_of_hill_equal_gains (c : HillCoeffs) [hc : IsAdmissibleHill c]
    (hp : c.pHat₁ < c.pHat₂) (hk : c.k₁ = c.k₂) (hm : c.m₁ = c.m₂) :
    IsCompensatoryFeedback c.toFeedback where
  differentiableOn_p₁ := (contDiffOn_Ioi_toFeedback_p₁ c).differentiableOn one_ne_zero
  differentiableOn_p₂ := (contDiffOn_Ioi_toFeedback_p₂ c).differentiableOn one_ne_zero
  deriv_diffGap_neg w hw := by
    have hw_pos : 0 < w := hw
    rw [HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂,
      deriv_hillMap hc.k₁_pos hw_pos, deriv_hillMap hc.k₂_pos hw_pos, hk, hm]
    have hfactor : 0 < c.m₂ * c.k₂ ^ c.m₂ * w ^ (c.m₂ - 1) / (1 + (c.k₂ * w) ^ c.m₂) ^ 2 :=
      div_pos (mul_pos (mul_pos (by linarith [hc.one_le_m₂]) (Real.rpow_pos_of_pos hc.k₂_pos c.m₂))
        (Real.rpow_pos_of_pos hw_pos (c.m₂ - 1)))
        (sq_pos_of_pos (by linarith [Real.rpow_nonneg (mul_nonneg hc.k₂_pos.le hw_pos.le) c.m₂]))
    rw [show -c.pHat₂ * c.m₂ * c.k₂ ^ c.m₂ * w ^ (c.m₂ - 1) / (1 + (c.k₂ * w) ^ c.m₂) ^ 2 =
        (-c.pHat₂) * (c.m₂ * c.k₂ ^ c.m₂ * w ^ (c.m₂ - 1) / (1 + (c.k₂ * w) ^ c.m₂) ^ 2) by ring,
      show -c.pHat₁ * c.m₂ * c.k₂ ^ c.m₂ * w ^ (c.m₂ - 1) / (1 + (c.k₂ * w) ^ c.m₂) ^ 2 =
        (-c.pHat₁) * (c.m₂ * c.k₂ ^ c.m₂ * w ^ (c.m₂ - 1) / (1 + (c.k₂ * w) ^ c.m₂) ^ 2) by ring]
    exact mul_lt_mul_of_pos_right (neg_lt_neg hp) hfactor
  diffGap_pos w hw := by
    have hw_pos : 0 < w := hw
    rw [HillCoeffs.toFeedback_p₁, HillCoeffs.toFeedback_p₂, hk, hm, hillMap_def, hillMap_def]
    exact div_lt_div_of_pos_right hp
      (by linarith [Real.rpow_nonneg (mul_nonneg hc.k₂_pos.le hw_pos.le) c.m₂])

/-- Compensatory feedback instance for the reference parameter set `refHillCoeffs`. -/
instance instIsCompensatoryFeedbackRefHillCoeffs :
    IsCompensatoryFeedback refHillCoeffs.toFeedback :=
  isCompensatoryFeedback_of_hill_equal_gains refHillCoeffs
    (by change (1 / 5 : ℝ) < 2 / 5; norm_num) rfl rfl
/-- Compensatory feedback instance for the calibrated crypt parameter set `cryptHillCoeffs`. -/
instance instIsCompensatoryFeedbackCryptHillCoeffs :
    IsCompensatoryFeedback cryptHillCoeffs.toFeedback :=
  isCompensatoryFeedback_of_hill_equal_gains cryptHillCoeffs
    (by change (76603 / 1000000 : ℝ) < 222652 / 1000000; norm_num) rfl rfl
/-- Compensatory feedback instance for `extinctionHillCoeffs`. -/
instance instIsCompensatoryFeedbackExtinctionHillCoeffs :
    IsCompensatoryFeedback extinctionHillCoeffs.toFeedback :=
  isCompensatoryFeedback_of_hill_equal_gains extinctionHillCoeffs
    (by change (1 / 10 : ℝ) < 4 / 5; norm_num) rfl rfl
/-- Compensatory feedback instance for `uniqueEquilHillCoeffs`. -/
instance instIsCompensatoryFeedbackUniqueEquilHillCoeffs :
    IsCompensatoryFeedback uniqueEquilHillCoeffs.toFeedback where
  differentiableOn_p₁ :=
    (contDiffOn_Ioi_toFeedback_p₁ uniqueEquilHillCoeffs).differentiableOn one_ne_zero
  differentiableOn_p₂ :=
    (contDiffOn_Ioi_toFeedback_p₂ uniqueEquilHillCoeffs).differentiableOn one_ne_zero
  deriv_diffGap_neg w hw := by
    have h1 := uniqueEquilHillCoeffs_unique_equilibrium.2.1 w hw
    have hp₁ := ((contDiffOn_Ioi_toFeedback_p₁ uniqueEquilHillCoeffs).differentiableOn
      one_ne_zero w hw).differentiableAt (Ioi_mem_nhds hw)
    have hp₂ := ((contDiffOn_Ioi_toFeedback_p₂ uniqueEquilHillCoeffs).differentiableOn
      one_ne_zero w hw).differentiableAt (Ioi_mem_nhds hw)
    rw [show uniqueEquilHillCoeffs.toFeedback.diffGap =
        fun t ↦ uniqueEquilHillCoeffs.toFeedback.p₂ t - uniqueEquilHillCoeffs.toFeedback.p₁ t
      from funext (LineageFeedback.diffGap_apply uniqueEquilHillCoeffs.toFeedback),
      (hp₂.hasDerivAt.fun_sub hp₁.hasDerivAt).deriv] at h1
    linarith [h1.2.2.1]
  diffGap_pos w hw := by
    rw [ueh_p₁, ueh_p₂, div_lt_div_iff₀ (by linarith [mem_Ioi.mp hw]) (by linarith [mem_Ioi.mp hw])]
    nlinarith [mem_Ioi.mp hw]
private lemma hasDerivAt_hillMap_sq_zero (a : ℝ) : HasDerivAt (hillMap a (1 / 2) 2) 0 0 := by
  have heq : hillMap a (1 / 2) 2 = fun x : ℝ ↦ a / (1 + (x / 2) ^ 2) := by
    ext x; rw [hillMap_def]; norm_cast; ring_nf
  have hden : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + (x / 2) ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).pow 2).const_add 1
  rw [heq]; exact ((hasDerivAt_const (0 : ℝ) a).fun_div hden (by norm_num)).congr_deriv (by ring)
/-- Boundary counterexample witness: for `refHillCoeffs` (`m₁ = m₂ = 2`), the right-hand
derivative of `Δ = p₂ - p₁` at `W̄ = 0` vanishes (`Δ'(0) = 0`), so `Δ'(W̄) < 0` in Table 2
(`tab:params`) fails at `0` while holding on `(0, ∞)`. -/
theorem refHillCoeffs_deriv_diffGap_zero :
    HasDerivWithinAt refHillCoeffs.toFeedback.diffGap 0 (Ici 0) 0 ∧
    deriv refHillCoeffs.toFeedback.diffGap 0 = 0 := by
  have hm1 : refHillCoeffs.m₁ ≠ 1 := by rw [show refHillCoeffs.m₁ = 2 from rfl]; norm_num
  have hm2 : refHillCoeffs.m₂ ≠ 1 := by rw [show refHillCoeffs.m₂ = 2 from rfl]; norm_num
  have hd1 := hasDerivWithinAt_toFeedback_p₁_zero refHillCoeffs
  have hd2 := hasDerivWithinAt_toFeedback_p₂_zero refHillCoeffs
  simp only [hm1, hm2, ↓reduceIte] at hd1 hd2
  have hd_diff : HasDerivWithinAt refHillCoeffs.toFeedback.diffGap 0 (Ici 0) 0 :=
    ((hd2.fun_sub hd1).congr (fun w _ ↦ (LineageFeedback.diffGap_apply _ w).symm)
      (LineageFeedback.diffGap_apply _ 0).symm).congr_deriv (sub_zero 0)
  have h1_full : HasDerivAt refHillCoeffs.toFeedback.p₁ 0 0 := by
    rw [HillCoeffs.toFeedback_p₁, show refHillCoeffs.pHat₁ = 1 / 5 from rfl,
      show refHillCoeffs.k₁ = 1 / 2 from rfl, show refHillCoeffs.m₁ = 2 from rfl]
    exact hasDerivAt_hillMap_sq_zero (1 / 5)
  have h2_full : HasDerivAt refHillCoeffs.toFeedback.p₂ 0 0 := by
    rw [HillCoeffs.toFeedback_p₂, show refHillCoeffs.pHat₂ = 2 / 5 from rfl,
      show refHillCoeffs.k₂ = 1 / 2 from rfl, show refHillCoeffs.m₂ = 2 from rfl]
    exact hasDerivAt_hillMap_sq_zero (2 / 5)
  exact ⟨hd_diff, by
    rw [show refHillCoeffs.toFeedback.diffGap = fun t ↦ refHillCoeffs.toFeedback.p₂ t -
        refHillCoeffs.toFeedback.p₁ t from funext (LineageFeedback.diffGap_apply _),
      (h2_full.fun_sub h1_full).deriv]; norm_num⟩
/-- Exact planar divergence `∇ · G(P̄, W̄) = ∂_P G₁(P̄, W̄) + ∂_W G₂(P̄, W̄)` of
`reducedField F δ` at `z = (P̄, W̄)`. -/
noncomputable def reducedFieldDivergence (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2) +
    (((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
      (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1))
/-- Definitional unfolding of `reducedFieldDivergence`. -/
theorem reducedFieldDivergence_def (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldDivergence F δ z = ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2) +
      (((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
        (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1)) := by rfl
/-- Evaluation lemma for `reducedFieldDivergence`. -/
@[simp, grind =] theorem reducedFieldDivergence_apply (F : LineageFeedback) (δ : ℝ) (z : ℝ × ℝ) :
    reducedFieldDivergence F δ z = ((F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 + deriv F.«λR» z.1 * z.2) +
      (((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
        (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 - (δ + F.«λR» z.1)) := by rfl

private lemma hasFDerivAt_comp_re {f : ℝ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z.re) :
    HasFDerivAt (fun w : ℂ ↦ f w.re) (deriv f z.re • Complex.reCLM) z := by
  simpa only [Function.comp_def, smul_eq_mul] using
    hf.hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
private lemma hasFDerivAt_comp_im {f : ℝ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z.im) :
    HasFDerivAt (fun w : ℂ ↦ f w.im) (deriv f z.im • Complex.imCLM) z := by
  simpa only [Function.comp_def, smul_eq_mul] using
    hf.hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

/-- Identification of `reducedFieldDivergence F δ (z.re, z.im)` with the complexified coordinate
divergence `fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I` used in Bendixson's theorem on `(0, ∞)²`. -/
theorem reducedFieldDivergence_eq_complex_div {F : LineageFeedback} {δ : ℝ} {z : ℂ}
    (hp₁ : DifferentiableAt ℝ F.p₁ z.im) (hp₂ : DifferentiableAt ℝ F.p₂ z.im)
    (hlamP : DifferentiableAt ℝ F.«λP» z.im) (hlamR : DifferentiableAt ℝ F.«λR» z.re) :
    fderiv ℝ (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).1) z 1 +
      fderiv ℝ (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).2) z Complex.I =
      reducedFieldDivergence F δ (z.re, z.im) := by
  have hd1 : HasFDerivAt (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).1) _ z :=
    (((((hasFDerivAt_comp_im hp₁).sub (hasFDerivAt_comp_im hp₂)).mul
        (hasFDerivAt_comp_im hlamP)).mul Complex.reCLM.hasFDerivAt).add
      ((hasFDerivAt_comp_re hlamR).mul Complex.imCLM.hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Complex.reCLM_apply,
          Complex.imCLM_apply, reducedField_fst])
  have hd2 : HasFDerivAt (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).2) _ z :=
    ((((((hasFDerivAt_const (1 : ℝ) z).sub (hasFDerivAt_comp_im hp₁)).add
        (hasFDerivAt_comp_im hp₂)).mul (hasFDerivAt_comp_im hlamP)).mul
        Complex.reCLM.hasFDerivAt).sub
      (((hasFDerivAt_const δ z).add (hasFDerivAt_comp_re hlamR)).mul
        Complex.imCLM.hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Complex.reCLM_apply,
          Complex.imCLM_apply, reducedField_snd])
  rw [hd1.fderiv, hd2.fderiv, reducedFieldDivergence_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, zero_apply, FunLike.coe_sub,
    FunLike.coe_add, FunLike.coe_smul, Pi.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]; ring
private lemma deriv_nonpos_of_antitoneOn_Ioi {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0))
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : deriv f x ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt)
      (Filter.eventually_iff_exists_mem.mpr ⟨Ioi 0 \ {x},
        sdiff_mem_nhdsWithin_compl (Ioi_mem_nhds hx) {x}, fun y hy ↦ ?_⟩)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hy.2 with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hy.1 hx hlt.le))
        (sub_nonpos.mpr hlt.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hx hy.1 hgt.le))
        (sub_nonneg.mpr hgt.le)
  · rw [deriv_zero_of_not_differentiableAt hdiff]

/-- **Negative divergence (`eq:neg_div`)**: under `IsStandingFeedback`, `IsCompensatoryFeedback`,
`0 < δ`, and antitone (in particular strictly decreasing) `λ_P, λ_R` on `(0, ∞)`, the divergence
of `reducedField F δ` satisfies `∇ · G(P̄, W̄) ≤ -δ < 0` on all of `(0, ∞)²`. -/
theorem reducedFieldDivergence_neg {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} (hδ : 0 < δ)
    (hlamP_anti : AntitoneOn F.«λP» (Ioi 0)) (hlamR_anti : AntitoneOn F.«λR» (Ioi 0))
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    reducedFieldDivergence F δ z ≤ -δ ∧ reducedFieldDivergence F δ z < 0 := by
  have hlamP_nn := IsStandingFeedback.«λP_nonneg» (F := F) z.2 hz₂.le
  have hlamR_nn := IsStandingFeedback.«λR_nonneg» (F := F) z.1 hz₁.le
  have hp₁_lt_p₂ := IsCompensatoryFeedback.diffGap_pos (F := F) z.2 hz₂
  have h1mp_pos : 0 < 1 - F.p₁ z.2 + F.p₂ z.2 := by
    have := IsStandingFeedback.p₂_nonneg (F := F) z.2 hz₂.le
    have := IsStandingFeedback.p₂_le_one (F := F) z.2 hz₂.le; linarith
  have ht1 : (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp₁_lt_p₂.le) hlamP_nn
  have ht2 : deriv F.«λR» z.1 * z.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (deriv_nonpos_of_antitoneOn_Ioi hlamR_anti hz₁) hz₂.le
  have ht3 : (deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (IsCompensatoryFeedback.deriv_diffGap_neg (F := F) z.2 hz₂).le) hlamP_nn
  have ht4 : (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1mp_pos.le (deriv_nonpos_of_antitoneOn_Ioi hlamP_anti hz₂)
  have ht34 : ((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
      (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hz₁.le
  rw [reducedFieldDivergence_apply]; exact ⟨by linarith, by linarith⟩

/-- Sharper negative divergence bound `∇ · G(P̄, W̄) < -δ` on `(0, ∞)²` when `λ_P` is strictly
decreasing on `(0, ∞)` (hence strictly positive there) and `λ_R` is antitone on `(0, ∞)`. -/
theorem reducedFieldDivergence_lt_neg_delta {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] (δ : ℝ)
    (hlamP_strict : StrictAntiOn F.«λP» (Ioi 0)) (hlamR_anti : AntitoneOn F.«λR» (Ioi 0))
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    reducedFieldDivergence F δ z < -δ := by
  have hlamP_pos : 0 < F.«λP» z.2 := lt_of_le_of_lt
    (IsStandingFeedback.«λP_nonneg» (F := F) (z.2 + 1) (by change (0 : ℝ) ≤ z.2 + 1; linarith))
    (hlamP_strict hz₂ (by change (0 : ℝ) < z.2 + 1; linarith) (by linarith))
  have hlamR_nn := IsStandingFeedback.«λR_nonneg» (F := F) z.1 hz₁.le
  have hp₁_lt_p₂ := IsCompensatoryFeedback.diffGap_pos (F := F) z.2 hz₂
  have h1mp_pos : 0 < 1 - F.p₁ z.2 + F.p₂ z.2 := by
    have := IsStandingFeedback.p₂_nonneg (F := F) z.2 hz₂.le
    have := IsStandingFeedback.p₂_le_one (F := F) z.2 hz₂.le; linarith
  have ht1 : (F.p₁ z.2 - F.p₂ z.2) * F.«λP» z.2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hp₁_lt_p₂) hlamP_pos
  have ht2 : deriv F.«λR» z.1 * z.2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (deriv_nonpos_of_antitoneOn_Ioi hlamR_anti hz₁) hz₂.le
  have ht3 : (deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 < 0 :=
    mul_neg_of_neg_of_pos
      (sub_neg.mpr (IsCompensatoryFeedback.deriv_diffGap_neg (F := F) z.2 hz₂)) hlamP_pos
  have ht4 : (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1mp_pos.le
      (deriv_nonpos_of_antitoneOn_Ioi hlamP_strict.antitoneOn hz₂)
  have ht34 : ((deriv F.p₂ z.2 - deriv F.p₁ z.2) * F.«λP» z.2 +
      (1 - F.p₁ z.2 + F.p₂ z.2) * deriv F.«λP» z.2) * z.1 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hz₁
  rw [reducedFieldDivergence_apply]; linarith
private lemma filledHull_subset_openQuadrant {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hK_sub : K ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im}) :
    TauCeti.filledHull K ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
  obtain ⟨w₁, hw₁K, hw₁_min⟩ := hK_comp.exists_isMinOn hK_ne Complex.continuous_re.continuousOn
  obtain ⟨w₂, hw₂K, hw₂_min⟩ := hK_comp.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
  have hm₁ : 0 < w₁.re := (hK_sub hw₁K).1; have hm₂ : 0 < w₂.im := (hK_sub hw₂K).2
  let C : Set ℂ := {w : ℂ | w₁.re ≤ w.re ∧ w₂.im ≤ w.im}
  have hC_closed : IsClosed C := (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hC_convex : Convex ℝ C := fun x hx y hy a b _ _ _ ↦ by
    simpa [C, Complex.real_smul] using
      And.intro (by nlinarith [hx.1, hy.1]) (by nlinarith [hx.2, hy.2])
  have hC_sub : C ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im} := fun w hw ↦
    ⟨lt_of_lt_of_le hm₁ hw.1, lt_of_lt_of_le hm₂ hw.2⟩
  have hch : closedConvexHull ℝ K ⊆ C :=
    closedConvexHull_min (fun w hw ↦ ⟨hw₁_min hw, hw₂_min hw⟩) hC_convex hC_closed
  exact (TauCeti.filledHull_subset_closedConvexHull hK_ne).trans (hch.trans hC_sub)
private lemma contDiffOn_complex_reducedField {F : LineageFeedback} (δ : ℝ)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0)) (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0)) :
    let U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
    ContDiffOn ℝ 1 (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).1) U ∧
    ContDiffOn ℝ 1 (fun w : ℂ ↦ (reducedField F δ (w.re, w.im)).2) U := by
  intro U
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have hp₁_U := hp₁_c1.comp him fun _ hw ↦ hw.2; have hp₂_U := hp₂_c1.comp him fun _ hw ↦ hw.2
  have hlamP_U := hlamP_c1.comp him fun _ hw ↦ hw.2
  have hlamR_U := hlamR_c1.comp hre fun _ hw ↦ hw.1
  refine ⟨((((hp₁_U.sub hp₂_U).mul hlamP_U).mul hre).add (hlamR_U.mul him)).congr fun w _ ↦
      (reducedField_fst F δ (w.re, w.im)).symm,
    (((((contDiffOn_const (c := (1 : ℝ)).sub hp₁_U).add hp₂_U).mul hlamP_U).mul hre).sub
      ((contDiffOn_const.add hlamR_U).mul him)).congr fun w _ ↦
      (reducedField_snd F δ (w.re, w.im)).symm⟩
/-- **Bendixson no-cycles (simple closed curve form, `thm:no_cycles`)**: under `IsStandingFeedback`,
`IsCompensatoryFeedback`, `0 < δ`, and `C^1` antitone (in particular strictly decreasing)
`λ_P, λ_R` on `(0, ∞)`, no simple closed absolutely continuous curve in `(0, ∞)²` can be tangent
to `reducedField F δ` almost everywhere on `(a, b)`. -/
theorem not_simpleClosed_tangent_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ : ℝ} (hδ : 0 < δ)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0)) (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamP_anti : AntitoneOn F.«λP» (Ioi 0)) (hlamR_anti : AntitoneOn F.«λR» (Ioi 0))
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hquad : γ '' uIcc a b ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im}) :
    ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
        (reducedField F δ ((γ t).re, (γ t).im)).1 * (deriv γ t).im -
          (reducedField F δ ((γ t).re, (γ t).im)).2 * (deriv γ t).re = 0) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨hX_c1, hY_c1⟩ := contDiffOn_complex_reducedField δ hp₁_c1 hp₂_c1 hlamP_c1 hlamR_c1
  have hdiv : ∀ w ∈ U, fderiv ℝ (fun u : ℂ ↦ (reducedField F δ (u.re, u.im)).1) w 1 +
      fderiv ℝ (fun u : ℂ ↦ (reducedField F δ (u.re, u.im)).2) w Complex.I < 0 := fun w hw ↦ by
    rw [reducedFieldDivergence_eq_complex_div
      (((hp₁_c1.differentiableOn one_ne_zero) w.im hw.2).differentiableAt (Ioi_mem_nhds hw.2))
      (((hp₂_c1.differentiableOn one_ne_zero) w.im hw.2).differentiableAt (Ioi_mem_nhds hw.2))
      (((hlamP_c1.differentiableOn one_ne_zero) w.im hw.2).differentiableAt (Ioi_mem_nhds hw.2))
      (((hlamR_c1.differentiableOn one_ne_zero) w.re hw.1).differentiableAt (Ioi_mem_nhds hw.1))]
    exact (reducedFieldDivergence_neg hδ hlamP_anti hlamR_anti hw.1 hw.2).2
  exact ODE.not_simpleClosed_tangent_of_div_neg hU hX_c1 hY_c1 hdiv hab hγ hclosed hinj
    (filledHull_subset_openQuadrant (isCompact_uIcc.image_of_continuousOn hγ.continuousOn)
      ⟨γ a, ⟨a, left_mem_uIcc, rfl⟩⟩ hquad)
/-- **Bendixson no-cycles (periodic ODE orbit form, `thm:no_cycles`)**: under
`IsStandingFeedback`, `IsCompensatoryFeedback`, `0 < δ`, and `C^1` antitone (in particular strictly
decreasing) `λ_P, λ_R` on `(0, ∞)`, no non-constant `T`-periodic (`0 < T`) solution
`z : ℝ → ℝ × ℝ` of `z'(t) = reducedField F δ (z t)` can remain in `(0, ∞)²`. -/
theorem not_nonconst_periodic_sol_reducedField {F : LineageFeedback} [IsStandingFeedback F]
    [IsCompensatoryFeedback F] {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hp₁_c1 : ContDiffOn ℝ 1 F.p₁ (Ioi 0)) (hp₂_c1 : ContDiffOn ℝ 1 F.p₂ (Ioi 0))
    (hlamP_c1 : ContDiffOn ℝ 1 F.«λP» (Ioi 0)) (hlamR_c1 : ContDiffOn ℝ 1 F.«λR» (Ioi 0))
    (hlamP_anti : AntitoneOn F.«λP» (Ioi 0)) (hlamR_anti : AntitoneOn F.«λR» (Ioi 0))
    {z : ℝ → ℝ × ℝ} (hz_sol : ∀ t : ℝ, HasDerivAt z (reducedField F δ (z t)) t)
    (hz_per : ∀ t : ℝ, z (t + T) = z t) (hz_quad : ∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2)
    (hz_nc : ∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂) : False := by
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_sol t).continuousAt
  let P : AddSubgroup ℝ :=
    { carrier := {p : ℝ | ∀ t : ℝ, z (t + p) = z t}, zero_mem' := fun t ↦ by simp
      add_mem' := fun {p q} hp hq t ↦ by rw [← add_assoc, hq, hp]
      neg_mem' := fun {p} hp t ↦ by
        simpa [← sub_eq_add_neg, sub_add_cancel] using (hp (t - p)).symm }
  have hP_closed : IsClosed (P : Set ℝ) := by
    rw [show (P : Set ℝ) = ⋂ t : ℝ, (fun p : ℝ ↦ z (t + p)) ⁻¹' {z t} by ext p; simp [P]]
    exact isClosed_iInter fun t ↦
      isClosed_singleton.preimage (hz_cont.comp (continuous_const.add continuous_id))
  have hP_bot : P ≠ ⊥ := fun hbot ↦ by
    have hT_mem : T ∈ P := hz_per; rw [hbot, AddSubgroup.mem_bot] at hT_mem; linarith
  obtain ⟨τ, hτ_mem, hτ_min⟩ : ∃ τ : ℝ, IsLeast {p : ℝ | p ∈ P ∧ 0 < p} τ := by
    by_contra hno; obtain ⟨t₁, t₂, hne⟩ := hz_nc
    have hmem : t₂ - t₁ ∈ (P : Set ℝ) := by
      rw [← hP_closed.closure_eq, (AddSubgroup.dense_of_no_min P hP_bot hno).closure_eq]
      exact mem_univ _
    exact hne (by simpa using (hmem t₁).symm)
  have hτ_pos : 0 < τ := hτ_mem.2; let Ω : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hfield_c1 : ContDiffOn ℝ 1 (reducedField F δ) Ω := by
    have hfst_Ω : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1) Ω :=
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn
    have hsnd_Ω : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2) Ω :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn
    have hp₁_Ω := hp₁_c1.comp hsnd_Ω (fun q (hq : q ∈ Ω) ↦ hq.2)
    have hp₂_Ω := hp₂_c1.comp hsnd_Ω (fun q (hq : q ∈ Ω) ↦ hq.2)
    have hlamP_Ω := hlamP_c1.comp hsnd_Ω (fun q (hq : q ∈ Ω) ↦ hq.2)
    have hlamR_Ω := hlamR_c1.comp hfst_Ω (fun q (hq : q ∈ Ω) ↦ hq.1)
    have hc1 := (((hp₁_Ω.sub hp₂_Ω).mul hlamP_Ω).mul hfst_Ω).add (hlamR_Ω.mul hsnd_Ω)
    have hδ_Ω : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ δ) Ω := contDiffOn_const
    have hc2 := ((((contDiffOn_const (c := (1 : ℝ)).sub hp₁_Ω).add hp₂_Ω).mul hlamP_Ω).mul
        hfst_Ω).sub ((hδ_Ω.add hlamR_Ω).mul hsnd_Ω)
    exact (hc1.prodMk hc2).congr fun q _ ↦ (reducedField_apply F δ q).symm
  have hfield_lip : LocallyLipschitzOn Ω (reducedField F δ) := fun q hq ↦
    let ⟨K, U, hU, hK⟩ :=
      (hfield_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hq)).exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  have hper_nat : ∀ (n : ℕ) (t : ℝ), z (t + (n : ℝ) * T) = z t := fun n ↦ by
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hz_per, ih]
  have hz_inj : InjOn z (Ico 0 τ) := by
    intro s hs t ht hst; wlog hle : s ≤ t generalizing s t
    · exact (this ht hs hst.symm (le_of_not_ge hle)).symm
    rcases hle.eq_or_lt with rfl | hlt
    · rfl
    · have hsol_s : ODE.IsGlobalForwardODESol (reducedField F δ) Ω (z s) (fun u ↦ z (u + s)) :=
        ⟨by simp, fun u _ ↦ hz_quad (u + s), fun u _ ↦ ((hz_sol (u + s)).scomp u
          ((hasDerivAt_id u).add_const s) |>.congr_deriv (by simp)).hasDerivWithinAt⟩
      have hsol_t : ODE.IsGlobalForwardODESol (reducedField F δ) Ω (z s) (fun u ↦ z (u + t)) :=
        ⟨by simpa using hst.symm, fun u _ ↦ hz_quad (u + t), fun u _ ↦ ((hz_sol (u + t)).scomp u
          ((hasDerivAt_id u).add_const t) |>.congr_deriv (by simp)).hasDerivWithinAt⟩
      have heq_fwd := ODE.eqOn_Ici_of_locallyLipschitzOn hfield_lip hsol_s hsol_t
      have hmem_P : t - s ∈ P := fun r ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt ((s - r) / T)
        have hmul : s - r < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
        have hstep := heq_fwd (show 0 ≤ r - s + (n : ℝ) * T by linarith); dsimp only at hstep
        rw [show r - s + (n : ℝ) * T + s = r + (n : ℝ) * T by ring,
          show r - s + (n : ℝ) * T + t = r + (t - s) + (n : ℝ) * T by ring,
          hper_nat, hper_nat] at hstep; exact hstep.symm
      have hmin_le : τ ≤ t - s := hτ_min ⟨hmem_P, sub_pos.mpr hlt⟩; linarith [hs.1, ht.2]
  let γ : ℝ → ℂ := fun t ↦ ⟨(z t).1, (z t).2⟩
  have hγ_deriv : ∀ t ∈ Icc 0 τ, HasDerivAt (fun s ↦ (z s).1) (reducedField F δ (z t)).1 t ∧
      HasDerivAt (fun s ↦ (z s).2) (reducedField F δ (z t)).2 t := fun t _ ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_sol t),
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_sol t)⟩
  have hcont_field := hfield_c1.continuousOn.comp_continuous hz_cont fun t ↦ hz_quad t
  have hγ_ac := ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hτ_pos.le hγ_deriv
    (continuous_fst.comp hcont_field).continuousOn (continuous_snd.comp hcont_field).continuousOn
  have hγ_closed : γ 0 = γ τ := by
    have h0 : z τ = z 0 := by simpa using hτ_mem.1 0
    simp [γ, h0]
  have htang : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo 0 τ),
      (reducedField F δ ((γ t).re, (γ t).im)).1 * (deriv γ t).im -
        (reducedField F δ ((γ t).re, (γ t).im)).2 * (deriv γ t).re = 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t ht ↦ ?_
    have hγd : HasDerivAt γ (⟨(reducedField F δ (z t)).1, (reducedField F δ (z t)).2⟩ : ℂ) t :=
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hγ_deriv t (Ioo_subset_Icc_self ht)).1).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hγ_deriv t (Ioo_subset_Icc_self ht)).2).mul_const Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by apply Complex.ext <;> simp [γ])).congr_deriv
        (by apply Complex.ext <;> simp)
    rw [hγd.deriv]; simp only [γ]; ring
  exact not_simpleClosed_tangent_reducedField hδ hp₁_c1 hp₂_c1 hlamP_c1 hlamR_c1
    hlamP_anti hlamR_anti hτ_pos hγ_ac hγ_closed (fun s hs t ht heq ↦
      hz_inj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    (by rintro _ ⟨t, _, rfl⟩; exact hz_quad t) htang

/-- Bendixson no-cycles instantiation for any compensatory `IsAdmissibleHill` parameter set. -/
theorem no_cycles_hill (c : HillCoeffs) [hc : IsAdmissibleHill c]
    [IsCompensatoryFeedback c.toFeedback] {δ : ℝ} (hδ : 0 < δ) :
    (∀ (γ : ℝ → ℂ) (a b : ℝ), a < b → AbsolutelyContinuousOnInterval γ a b →
      γ a = γ b → InjOn γ (Ico a b) → γ '' uIcc a b ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im} →
      ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
          (reducedField c.toFeedback δ ((γ t).re, (γ t).im)).1 * (deriv γ t).im -
            (reducedField c.toFeedback δ ((γ t).re, (γ t).im)).2 * (deriv γ t).re = 0)) ∧
    (∀ (z : ℝ → ℝ × ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt z (reducedField c.toFeedback δ (z t)) t) →
      (∀ t : ℝ, z (t + T) = z t) → (∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2) →
      ¬ ∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂) := by
  have hlamP_anti : AntitoneOn c.toFeedback.«λP» (Ioi 0) :=
    (hillMap_antitoneOn hc.«λHatP_nonneg» hc.k₃_pos.le (by linarith [hc.one_le_m₃])).mono
      Ioi_subset_Ici_self
  have hlamR_anti : AntitoneOn c.toFeedback.«λR» (Ioi 0) :=
    (hillMap_antitoneOn hc.«λHatR_nonneg» hc.k₄_pos.le (by linarith [hc.one_le_m₄])).mono
      Ioi_subset_Ici_self
  exact ⟨fun _ _ _ hab hγ hcl hinj hq ↦ not_simpleClosed_tangent_reducedField hδ
      (contDiffOn_Ioi_toFeedback_p₁ c) (contDiffOn_Ioi_toFeedback_p₂ c)
      («contDiffOn_Ioi_toFeedback_λP» c) («contDiffOn_Ioi_toFeedback_λR» c)
      hlamP_anti hlamR_anti hab hγ hcl hinj hq,
    fun _ _ hT hsol hper hq hnc ↦ not_nonconst_periodic_sol_reducedField hδ hT
      (contDiffOn_Ioi_toFeedback_p₁ c) (contDiffOn_Ioi_toFeedback_p₂ c)
      («contDiffOn_Ioi_toFeedback_λP» c) («contDiffOn_Ioi_toFeedback_λR» c)
      hlamP_anti hlamR_anti hsol hper hq hnc⟩
/-- Concrete Bendixson no-cycles instantiation for `(refHillCoeffs, refDelta)`. -/
theorem no_cycles_refHillCoeffs : (∀ (γ : ℝ → ℂ) (a b : ℝ), a < b →
      AbsolutelyContinuousOnInterval γ a b → γ a = γ b → InjOn γ (Ico a b) →
      γ '' uIcc a b ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im} →
      ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
          (reducedField refHillCoeffs.toFeedback refDelta ((γ t).re, (γ t).im)).1 *
              (deriv γ t).im - (reducedField refHillCoeffs.toFeedback refDelta
                ((γ t).re, (γ t).im)).2 * (deriv γ t).re = 0)) ∧
    (∀ (z : ℝ → ℝ × ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt z (reducedField refHillCoeffs.toFeedback refDelta (z t)) t) →
      (∀ t : ℝ, z (t + T) = z t) → (∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2) →
      ¬ ∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂) :=
  no_cycles_hill refHillCoeffs refDelta_pos
/-- Concrete Bendixson no-cycles instantiation for `(cryptHillCoeffs, cryptDelta)`. -/
theorem no_cycles_cryptHillCoeffs : (∀ (γ : ℝ → ℂ) (a b : ℝ), a < b →
      AbsolutelyContinuousOnInterval γ a b → γ a = γ b → InjOn γ (Ico a b) →
      γ '' uIcc a b ⊆ {w : ℂ | 0 < w.re ∧ 0 < w.im} →
      ¬ (∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
          (reducedField cryptHillCoeffs.toFeedback cryptDelta ((γ t).re, (γ t).im)).1 *
              (deriv γ t).im - (reducedField cryptHillCoeffs.toFeedback cryptDelta
                ((γ t).re, (γ t).im)).2 * (deriv γ t).re = 0)) ∧
    (∀ (z : ℝ → ℝ × ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt z (reducedField cryptHillCoeffs.toFeedback cryptDelta (z t)) t) →
      (∀ t : ℝ, z (t + T) = z t) → (∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2) →
      ¬ ∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂) :=
  no_cycles_hill cryptHillCoeffs cryptDelta_pos
end CompensatoryAndBendixson

attribute [nolint defsWithUnderscore] reducedFieldDivergence

end Papers.arxiv_2603_12713
end
