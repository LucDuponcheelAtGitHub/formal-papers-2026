module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.Compact

/-!
# Boundary-Weight Estimates, One-Dimensional Hardy Inequality, and Continuum `L²` Perturbation

This module formalizes the analytic bounds in Appendix D of Raul Jimenez, Svitlana Mayboroda,
Pavlos Protopapas, Leonid Sarieddine, David N. Spergel, and Pedro Tarancón-Álvarez,
*Physics-Informed Neural Embeddings of PDE Solution Families*, `arXiv:2607.06348v1`, under standard
Lean axioms.

Specifically, we formalize:
1. The quadratic spatial hard-enforcement weight `g(x)` and temporal factor `α(t) = 1 - e^{-t}`,
   together with the lower bound `g(x) ≥ d(x, ∂Ω) / (2L)` and reciprocal bound
   `1 / g(x) ≤ 2L / d(x, ∂Ω)` on `(xMin, xMax)` where `L = xMax - xMin`.
2. The sharp one-dimensional Hardy inequality
   `∫_{xMin}^{xMax} (u(x) / d(x, ∂Ω))^2 dx ≤ 4 ∫_{xMin}^{xMax} u'(x)^2 dx`
   for `C^1` functions vanishing at both endpoints `xMin` and `xMax`.
3. The continuum vector-valued `L²(D)` norm, the space-time quotient bound
   `‖Q_F z‖_{L²(D)} ≤ 4 L ‖∂_x (z / (1 - e^{-t}))‖_{L²(D)}`, and the Euclidean operator-norm
   perturbation bound `‖H - (W⁻¹ Ŵ) Ĥ‖_{L²(D)} ≤ ‖W⁻¹‖₂ ‖Q_F z‖_{L²(D)}`.

## Main declarations

* `Papers.arxiv_2607_06348.boundaryWeight`, `Papers.arxiv_2607_06348.timeWeight`,
  `Papers.arxiv_2607_06348.boundaryDist`: hard-enforcement weights and boundary distance.
* `Papers.arxiv_2607_06348.boundaryDist_pos_of_mem_Ioo`,
  `Papers.arxiv_2607_06348.boundaryDist_le_half_length`,
  `Papers.arxiv_2607_06348.boundaryWeight_ge_boundaryDist_div`,
  `Papers.arxiv_2607_06348.inv_boundaryWeight_le`,
  `Papers.arxiv_2607_06348.timeWeight_ge_mul_div`: boundary-weight and temporal-weight bounds.
* `Papers.arxiv_2607_06348.hardy_half_left`,
  `Papers.arxiv_2607_06348.hardy_inequality_interval`: one-sided and two-endpoint
  one-dimensional Hardy inequalities.
* `Papers.arxiv_2607_06348.continuumL2Norm`,
  `Papers.arxiv_2607_06348.quotientFactor`: continuum `L²` norm and space-time quotient `Q_F z`.
* `Papers.arxiv_2607_06348.quotientFactor_l2_le_hardy`,
  `Papers.arxiv_2607_06348.latent_sub_l2_le`: continuum `L²` bounds on `Q_F z` and latent
  differences.

## Source correspondence

* `paper_NCA.tex` (`Appendix D`, `arXiv:2607.06348v1`):
  * Lines 876, 890–914: `continuumL2Norm`, `timeWeight`, `boundaryWeight`, `latent_sub_l2_le`.
  * Lines 1172–1210: `quotientFactor`, `boundaryDist`, `boundaryDist_le_half_length`,
    `boundaryWeight_ge_boundaryDist_div`, `inv_boundaryWeight_le`.
  * Lines 1221–1253: `hardy_inequality_interval`, `quotientFactor_l2_le_hardy`.

## Formalization Notes

* Appendix D (`paper_NCA.tex`, lines 1257–1270): the singular-time `H¹_x` stability inequality on
  the full cylinder `D = Ω × (0, T)` down to `t = 0` does not hold with a mode-independent constant
  `K_{H¹}`; its counterexample, the unweighted parabolic `H¹_x` stability bound, the positive-time
  window bound on `(xMin, xMax) × (τ, T)`, and the full-cylinder `[0, T]` time-Hardy bound are
  formalized in `Papers.arxiv_2607_06348.BurgersCounterexample` and
  `Papers.arxiv_2607_06348.BurgersStability` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Boundary distance and quadratic hard-enforcement weight bounds -/

/-- Quadratic hard-enforcement spatial boundary weight
`g(x) = ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin))`. -/
@[expose] noncomputable def boundaryWeight (xMin xMax x : ℝ) : ℝ :=
  ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin))

theorem boundaryWeight_def (xMin xMax : ℝ) :
    boundaryWeight xMin xMax =
      fun x ↦ ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin)) :=
  rfl

@[simp]
theorem boundaryWeight_apply (xMin xMax x : ℝ) :
    boundaryWeight xMin xMax x =
      ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin)) :=
  rfl

/-- Temporal hard-enforcement factor `α(t) = 1 - exp(-t)`. -/
@[expose] noncomputable def timeWeight (t : ℝ) : ℝ :=
  1 - Real.exp (-t)

theorem timeWeight_def : timeWeight = fun t ↦ 1 - Real.exp (-t) :=
  rfl

@[simp]
theorem timeWeight_apply (t : ℝ) : timeWeight t = 1 - Real.exp (-t) :=
  rfl

/-- Distance `d(x, ∂Ω) = min(|x - xMin|, |xMax - x|)` to the endpoints of `(xMin, xMax)`. -/
@[expose] noncomputable def boundaryDist (xMin xMax x : ℝ) : ℝ :=
  min |x - xMin| |xMax - x|

theorem boundaryDist_def (xMin xMax : ℝ) :
    boundaryDist xMin xMax = fun x ↦ min |x - xMin| |xMax - x| :=
  rfl

@[simp]
theorem boundaryDist_apply (xMin xMax x : ℝ) :
    boundaryDist xMin xMax x = min |x - xMin| |xMax - x| :=
  rfl

/-- Inside the open interval `(xMin, xMax)`, the distance to the boundary is strictly positive. -/
theorem boundaryDist_pos_of_mem_Ioo {xMin xMax x : ℝ} (hMin : xMin < x) (hMax : x < xMax) :
    0 < boundaryDist xMin xMax x := by
  rw [boundaryDist_apply, lt_min_iff]
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr hMin.ne'), abs_pos.mpr (sub_ne_zero.mpr hMax.ne')⟩

/-- On `(xMin, xMax)`, the distance to the boundary is at most half the interval length
`(xMax - xMin) / 2`. -/
theorem boundaryDist_le_half_length {xMin xMax x : ℝ} (hMin : xMin < x) (hMax : x < xMax) :
    boundaryDist xMin xMax x ≤ (xMax - xMin) / 2 := by
  rw [boundaryDist_apply, abs_of_pos (sub_pos.mpr hMin), abs_of_pos (sub_pos.mpr hMax)]
  rcases le_total (x - xMin) (xMax - x) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- Algebraic identity expressing `boundaryWeight` in terms of `boundaryDist` on `(xMin, xMax)`. -/
theorem boundaryWeight_eq_boundaryDist_mul {xMin xMax x : ℝ} (hMin : xMin < x) (hMax : x < xMax) :
    boundaryWeight xMin xMax x =
      boundaryDist xMin xMax x * ((xMax - xMin) - boundaryDist xMin xMax x) /
        (xMax - xMin) ^ 2 := by
  have hL : xMax - xMin ≠ 0 := sub_ne_zero.mpr (hMin.trans hMax).ne'
  rw [boundaryWeight_apply, boundaryDist_apply, abs_of_pos (sub_pos.mpr hMin),
    abs_of_pos (sub_pos.mpr hMax)]
  rcases le_total (x - xMin) (xMax - x) with h | h
  · rw [min_eq_left h]
    field_simp [hL]
  · rw [min_eq_right h]
    field_simp [hL]
    ring

/-- On `(xMin, xMax)`, the quadratic weight `g(x)` satisfies
`d(x, ∂Ω) / (2 * (xMax - xMin)) ≤ g(x)`. -/
theorem boundaryWeight_ge_boundaryDist_div {xMin xMax x : ℝ} (hMin : xMin < x) (hMax : x < xMax) :
    boundaryDist xMin xMax x / (2 * (xMax - xMin)) ≤ boundaryWeight xMin xMax x := by
  have hL : 0 < xMax - xMin := sub_pos.mpr (hMin.trans hMax)
  have hd_pos : 0 ≤ boundaryDist xMin xMax x := (boundaryDist_pos_of_mem_Ioo hMin hMax).le
  have hd_le : (xMax - xMin) / 2 ≤ (xMax - xMin) - boundaryDist xMin xMax x := by
    linarith [boundaryDist_le_half_length hMin hMax]
  rw [boundaryWeight_eq_boundaryDist_mul hMin hMax]
  have hmul : boundaryDist xMin xMax x * ((xMax - xMin) / 2) ≤
      boundaryDist xMin xMax x * ((xMax - xMin) - boundaryDist xMin xMax x) :=
    mul_le_mul_of_nonneg_left hd_le hd_pos
  have hdiv : boundaryDist xMin xMax x * ((xMax - xMin) / 2) / (xMax - xMin) ^ 2 ≤
      boundaryDist xMin xMax x * ((xMax - xMin) - boundaryDist xMin xMax x) /
        (xMax - xMin) ^ 2 :=
    div_le_div_of_nonneg_right hmul (sq_nonneg _)
  have heq : boundaryDist xMin xMax x / (2 * (xMax - xMin)) =
      boundaryDist xMin xMax x * ((xMax - xMin) / 2) / (xMax - xMin) ^ 2 := by
    field_simp [hL.ne']
  exact heq ▸ hdiv

/-- On `(xMin, xMax)`, the reciprocal quadratic weight satisfies
`(g(x))⁻¹ ≤ 2 * (xMax - xMin) / d(x, ∂Ω)`. -/
theorem inv_boundaryWeight_le {xMin xMax x : ℝ} (hMin : xMin < x) (hMax : x < xMax) :
    (boundaryWeight xMin xMax x)⁻¹ ≤ 2 * (xMax - xMin) / boundaryDist xMin xMax x := by
  have hL : 0 < 2 * (xMax - xMin) := by linarith
  have hd : 0 < boundaryDist xMin xMax x := boundaryDist_pos_of_mem_Ioo hMin hMax
  have hpos : 0 < boundaryDist xMin xMax x / (2 * (xMax - xMin)) := div_pos hd hL
  have hbound := boundaryWeight_ge_boundaryDist_div hMin hMax
  have hinv := inv_anti₀ hpos hbound
  rwa [inv_div] at hinv

/-- For `t > 0`, the temporal factor `timeWeight t = 1 - exp(-t)` is strictly positive. -/
theorem timeWeight_pos {t : ℝ} (ht : 0 < t) : 0 < timeWeight t := by
  rw [timeWeight_apply, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- Derivative of `timeWeight s = 1 - exp(-s)` is `exp(-s)`. -/
theorem hasDerivAt_timeWeight (s : ℝ) : HasDerivAt timeWeight (Real.exp (-s)) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).fun_neg
  have hsub := hexp.const_sub 1
  rw [neg_neg] at hsub
  rwa [← timeWeight_def] at hsub

/-- Concavity secant lower bound `(1 - exp(-T)) * t / T ≤ 1 - exp(-t)` for `0 < t < T`. -/
theorem timeWeight_ge_mul_div {T t : ℝ} (hT : 0 < T) (ht0 : 0 < t) (htT : t < T) :
    timeWeight T * t / T ≤ timeWeight t := by
  have hcont : Continuous timeWeight := by
    rw [timeWeight_def]
    exact continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope timeWeight
    (fun s ↦ Real.exp (-s)) ht0 hcont.continuousOn (fun s _ ↦ hasDerivAt_timeWeight s)
  obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope timeWeight
    (fun s ↦ Real.exp (-s)) htT hcont.continuousOn (fun s _ ↦ hasDerivAt_timeWeight s)
  have htw0 : timeWeight 0 = 0 := by simp
  rw [htw0, sub_zero, sub_zero] at hslope1
  have hexp_lt : Real.exp (-c2) < Real.exp (-c1) :=
    Real.exp_lt_exp.mpr (by linarith [hc1.2, hc2.1])
  rw [hslope1, hslope2] at hexp_lt
  have hmul := (div_lt_div_iff₀ (sub_pos.mpr htT) ht0).mp hexp_lt
  exact (div_le_iff₀ hT).mpr (by linarith)

/-! ### 2. One-dimensional Hardy inequality on `(xMin, xMax)` -/

private theorem mvt_abs_bound_left {a b M : ℝ} {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hM : ∀ x ∈ Ioo a b, |u' x| ≤ M)
    (hua : u a = 0) {x : ℝ} (hx : x ∈ Ioc a b) :
    |u x| ≤ M * (x - a) := by
  have hax : a < x := hx.1
  have hu_ax : ContinuousOn u (Icc a x) := hu.mono (Icc_subset_Icc_right hx.2)
  have hd_ax : ∀ y ∈ Ioo a x, HasDerivAt u (u' y) y :=
    fun y hy ↦ hu' y ⟨hy.1, hy.2.trans_le hx.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' hax hu_ax hd_ax
  have hsub : x - a > 0 := sub_pos.mpr hax
  have hux : u x = u' c * (x - a) := by
    rw [hua, sub_zero] at hslope
    exact ((eq_div_iff hsub.ne').mp hslope).symm
  rw [hux, abs_mul, abs_of_pos hsub]
  exact mul_le_mul_of_nonneg_right (hM c ⟨hc.1, hc.2.trans_le hx.2⟩) hsub.le

/-- **One-sided Hardy inequality on `(a, m)`**: if `u` is continuous on `[a, m]`, differentiable
on `(a, m)` with continuous derivative extension `u'` on `[a, m]`, and vanishes at the left
endpoint `u a = 0`, then `(u x / (x - a)) ^ 2` is integrable on `(a, m)` and
`∫ x in Ioo a m, (u x / (x - a)) ^ 2 ≤ 4 * ∫ x in Ioo a m, (u' x) ^ 2`. -/
theorem hardy_half_left {a m : ℝ} (ham : a < m) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a m))
    (hu' : ∀ x ∈ Ioo a m, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc a m))
    (hua : u a = 0) :
    IntegrableOn (fun x ↦ (u x / (x - a)) ^ 2) (Ioo a m) volume ∧
      ∫ x in Ioo a m, (u x / (x - a)) ^ 2 ≤ 4 * ∫ x in Ioo a m, (u' x) ^ 2 := by
  have hbdd : BddAbove ((fun x ↦ |u' x|) '' Icc a m) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hu'_cont)
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hM : ∀ x ∈ Ioo a m, |u' x| ≤ M := fun x hx ↦
    (hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx))).trans (le_max_left C 0)
  have hquot_bound : ∀ x ∈ Ioo a m, (u x / (x - a)) ^ 2 ≤ M ^ 2 := by
    intro x hx
    have hsub : 0 < x - a := sub_pos.mpr hx.1
    have habs : |u x| ≤ M * (x - a) := mvt_abs_bound_left hu hu' hM hua ⟨hx.1, hx.2.le⟩
    have hdiv : |u x / (x - a)| ≤ M := by
      rw [abs_div, abs_of_pos hsub, div_le_iff₀ hsub]
      exact habs
    calc (u x / (x - a)) ^ 2 = |u x / (x - a)| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hM_nonneg])
  have hquot_cont : ContinuousOn (fun x ↦ (u x / (x - a)) ^ 2) (Ioo a m) := by
    refine ((hu.mono Ioo_subset_Icc_self).div ?_ ?_).pow 2
    · exact continuousOn_id.sub continuousOn_const
    · intro x hx
      exact sub_ne_zero.mpr hx.1.ne'
  have hquot_int : IntegrableOn (fun x ↦ (u x / (x - a)) ^ 2) (Ioo a m) volume := by
    refine IntegrableOn.of_bound (by simp)
      (hquot_cont.aestronglyMeasurable measurableSet_Ioo) (M ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hquot_bound x hx
  have hu'2_cont : ContinuousOn (fun x ↦ (u' x) ^ 2) (Icc a m) := hu'_cont.pow 2
  have hu'2_int_Icc : IntegrableOn (fun x ↦ (u' x) ^ 2) (Icc a m) volume :=
    hu'2_cont.integrableOn_Icc
  refine ⟨hquot_int, ?_⟩
  -- Truncate to `[a + ε, m]` for `0 < ε < m - a` and apply FTC to `F x = -(u x)^2 / (x - a)`.
  have htrunc : ∀ ε : ℝ, 0 < ε → ε < m - a →
      ∫ x in Ioc (a + ε) m, (u x / (x - a)) ^ 2 ≤
        4 * (∫ x in Ioo a m, (u' x) ^ 2) + 2 * M ^ 2 * ε := by
    intro ε hε hεm
    have haε_lt : a + ε < m := by linarith
    have hsub_Icc : Icc (a + ε) m ⊆ Icc a m := Icc_subset_Icc_left (by linarith)
    let F : ℝ → ℝ := fun x ↦ -(u x) ^ 2 / (x - a)
    let f : ℝ → ℝ := fun x ↦ (u x / (x - a)) ^ 2 - 2 * (u x / (x - a)) * u' x
    have hF_cont : ContinuousOn F (Icc (a + ε) m) := by
      refine (((hu.mono hsub_Icc).pow 2).neg).div (continuousOn_id.sub continuousOn_const) ?_
      intro x hx
      have : a < x := by linarith [hx.1]
      exact sub_ne_zero.mpr this.ne'
    have hf_cont : ContinuousOn f (Icc (a + ε) m) := by
      have hq : ContinuousOn (fun x ↦ u x / (x - a)) (Icc (a + ε) m) := by
        refine (hu.mono hsub_Icc).div (continuousOn_id.sub continuousOn_const) ?_
        intro x hx
        have : a < x := by linarith [hx.1]
        exact sub_ne_zero.mpr this.ne'
      exact (hq.pow 2).sub ((continuousOn_const.mul hq).mul (hu'_cont.mono hsub_Icc))
    have hF_deriv : ∀ x ∈ Ioo (a + ε) m, HasDerivAt F (f x) x := by
      intro x hx
      have hx_in : x ∈ Ioo a m := ⟨by linarith [hx.1], hx.2⟩
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hx_in.1.ne'
      have hd_sq : HasDerivAt (fun y ↦ u y * u y) (u' x * u x + u x * u' x) x :=
        (hu' x hx_in).mul (hu' x hx_in)
      have hd_num : HasDerivAt (fun y ↦ -(u y) ^ 2) (-(u' x * u x + u x * u' x)) x := by
        have heq : (fun y ↦ -(u y) ^ 2) = fun y ↦ -(u y * u y) := by
          ext y; ring
        rw [heq]
        exact hd_sq.neg
      have hd_den : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
      have hd_div : HasDerivAt F
          ((-(u' x * u x + u x * u' x) * (x - a) - -(u x) ^ 2 * 1) / (x - a) ^ 2) x :=
        hd_num.div hd_den hne
      refine hd_div.congr_deriv ?_
      dsimp only [f]
      field_simp [hne]
      ring
    have hftc : ∫ x in (a + ε)..m, f x = F m - F (a + ε) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haε_lt.le hF_cont hF_deriv
        (hf_cont.intervalIntegrable_of_Icc haε_lt.le)
    rw [intervalIntegral.integral_of_le haε_lt.le] at hftc
    have hpoint : ∀ x ∈ Ioc (a + ε) m,
        (u x / (x - a)) ^ 2 ≤ 2 * f x + 4 * (u' x) ^ 2 := by
      intro x _
      dsimp only [f]
      have hsq : 0 ≤ (u x / (x - a) - 2 * u' x) ^ 2 := sq_nonneg _
      linarith
    have hq_int_ε : IntegrableOn (fun x ↦ (u x / (x - a)) ^ 2) (Ioc (a + ε) m) volume := by
      have hq_Icc : ContinuousOn (fun x ↦ (u x / (x - a)) ^ 2) (Icc (a + ε) m) := by
        refine ((hu.mono hsub_Icc).div (continuousOn_id.sub continuousOn_const) ?_).pow 2
        intro x hx
        have hax : a < x := by linarith [hx.1]
        exact sub_ne_zero.mpr hax.ne'
      exact hq_Icc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hf_int_ε : IntegrableOn f (Ioc (a + ε) m) volume :=
      hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hu'2_int_ε : IntegrableOn (fun x ↦ (u' x) ^ 2) (Ioc (a + ε) m) volume :=
      (hu'2_cont.mono hsub_Icc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hrhs_int_ε : IntegrableOn (fun x ↦ 2 * f x + 4 * (u' x) ^ 2) (Ioc (a + ε) m) volume :=
      (hf_int_ε.const_mul 2).add (hu'2_int_ε.const_mul 4)
    have hint_le := setIntegral_mono_on hq_int_ε hrhs_int_ε measurableSet_Ioc hpoint
    rw [integral_add (hf_int_ε.const_mul 2) (hu'2_int_ε.const_mul 4),
      integral_const_mul, integral_const_mul, hftc] at hint_le
    have hFm : F m ≤ 0 := by
      dsimp only [F]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sub_pos.mpr ham).le
    have hFaε : -F (a + ε) ≤ M ^ 2 * ε := by
      dsimp only [F]
      have hden : (a + ε) - a = ε := by ring
      rw [hden, neg_div, neg_neg]
      have habs : |u (a + ε)| ≤ M * ((a + ε) - a) :=
        mvt_abs_bound_left hu hu' hM hua ⟨by linarith, haε_lt.le⟩
      rw [hden] at habs
      have hsq : (u (a + ε)) ^ 2 ≤ (M * ε) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hM_nonneg hε.le)])
      calc (u (a + ε)) ^ 2 / ε ≤ (M * ε) ^ 2 / ε := div_le_div_of_nonneg_right hsq hε.le
        _ = M ^ 2 * ε := by field_simp [hε.ne']
    have hF_diff : F m - F (a + ε) ≤ M ^ 2 * ε := by linarith
    have hu'2_mono : ∫ x in Ioc (a + ε) m, (u' x) ^ 2 ≤ ∫ x in Ioo a m, (u' x) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set (hu'2_int_Icc.mono_set Ioc_subset_Icc_self) ?_ ?_
      · exact Eventually.of_forall fun x ↦ sq_nonneg (u' x)
      · exact Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    linarith
  -- Pass to the limit along `ε_n = (m - a) / (n + 2)` via monotone set-integral convergence.
  let s : ℕ → Set ℝ := fun n ↦ Ioc (a + (m - a) / ((n : ℝ) + 2)) m
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Ioc
  have hs_mono : Monotone s := by
    intro n k hnk x hx
    refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (n : ℝ) + 2 ≤ (k : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnk 2
    exact add_le_add_right (div_le_div_of_nonneg_left (sub_pos.mpr ham).le hn2 hle) a
  have hs_union : (⋃ n, s n) = Ioc a m := by
    ext x
    simp only [mem_iUnion, s, mem_Ioc]
    constructor
    · rintro ⟨n, hx1, hx2⟩
      have hpos : 0 < (m - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ham) (by positivity)
      exact ⟨by linarith, hx2⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((m - a) / (x - a))
      refine ⟨n, ?_, hx2⟩
      have hxa : 0 < x - a := sub_pos.mpr hx1
      have hn2 : (m - a) / (x - a) < (n : ℝ) + 2 := lt_trans hn (by linarith)
      have hdiv : (m - a) / ((n : ℝ) + 2) < x - a :=
        (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hxa).mp hn2 |>.trans_eq (mul_comm _ _))
      linarith
  have hq_int_Ioc : IntegrableOn (fun x ↦ (u x / (x - a)) ^ 2) (Ioc a m) volume :=
    hquot_int.congr_set_ae Ioo_ae_eq_Ioc.symm
  have htend_lhs : Tendsto (fun n ↦ ∫ x in s n, (u x / (x - a)) ^ 2) atTop
      (𝓝 (∫ x in Ioc a m, (u x / (x - a)) ^ 2)) := by
    rw [← hs_union]
    exact tendsto_setIntegral_of_monotone hs_meas hs_mono (hs_union.symm ▸ hq_int_Ioc)
  have htend_eps : Tendsto (fun n : ℕ ↦ (m - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_rhs : Tendsto
      (fun n : ℕ ↦ 4 * (∫ x in Ioo a m, (u' x) ^ 2) + 2 * M ^ 2 * ((m - a) / ((n : ℝ) + 2)))
      atTop (𝓝 (4 * ∫ x in Ioo a m, (u' x) ^ 2)) := by
    simpa using tendsto_const_nhds.add (htend_eps.const_mul (2 * M ^ 2))
  have hle_seq : ∀ n : ℕ, ∫ x in s n, (u x / (x - a)) ^ 2 ≤
      4 * (∫ x in Ioo a m, (u' x) ^ 2) + 2 * M ^ 2 * ((m - a) / ((n : ℝ) + 2)) := by
    intro n
    have hε_pos : 0 < (m - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ham) (by positivity)
    have hε_lt : (m - a) / ((n : ℝ) + 2) < m - a :=
      div_lt_self (sub_pos.mpr ham) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact htrunc _ hε_pos hε_lt
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hle_seq)
  rwa [integral_Ioc_eq_integral_Ioo] at hlim

private theorem hardy_combined_interval {xMin xMax : ℝ} (hx : xMin < xMax) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc xMin xMax))
    (hu' : ∀ x ∈ Ioo xMin xMax, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc xMin xMax))
    (hMin : u xMin = 0) (hMax : u xMax = 0) :
    IntegrableOn (fun x ↦ (u x / boundaryDist xMin xMax x) ^ 2) (Ioo xMin xMax) volume ∧
      ∫ x in Ioo xMin xMax, (u x / boundaryDist xMin xMax x) ^ 2 ≤
        4 * ∫ x in Ioo xMin xMax, (u' x) ^ 2 := by
  let m : ℝ := (xMin + xMax) / 2
  have hMin_m : xMin < m := by dsimp [m]; linarith
  have hm_Max : m < xMax := by dsimp [m]; linarith
  -- Left half `(xMin, m)` directly from `hardy_half_left`.
  obtain ⟨hleft_int_raw, hleft_bound_raw⟩ := hardy_half_left hMin_m
    (hu.mono (Icc_subset_Icc_right hm_Max.le))
    (fun x hx' ↦ hu' x ⟨hx'.1, hx'.2.trans hm_Max⟩)
    (hu'_cont.mono (Icc_subset_Icc_right hm_Max.le)) hMin
  let q : ℝ → ℝ := fun x ↦ (u x / boundaryDist xMin xMax x) ^ 2
  have hdist_left : EqOn q (fun x ↦ (u x / (x - xMin)) ^ 2) (Ioo xMin m) := by
    intro x hx'
    dsimp only [q]
    have hxMax : x < xMax := hx'.2.trans hm_Max
    rw [boundaryDist_apply, abs_of_pos (sub_pos.mpr hx'.1), abs_of_pos (sub_pos.mpr hxMax),
      min_eq_left (by dsimp [m] at hx'; linarith [hx'.2])]
  have hleft_int : IntegrableOn q (Ioo xMin m) volume :=
    hleft_int_raw.congr_fun hdist_left.symm measurableSet_Ioo
  have hleft_bound : ∫ x in Ioo xMin m, q x ≤ 4 * ∫ x in Ioo xMin m, (u' x) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hdist_left]
    exact hleft_bound_raw
  -- Right half `(m, xMax)` via reflection `v y = u (xMin + xMax - y)` on `(xMin, m)`.
  let d : ℝ := xMin + xMax
  have hd_sub_m : d - m = m := by dsimp [d, m]; ring
  have hd_sub_Min : d - xMin = xMax := by dsimp [d]; ring
  let v : ℝ → ℝ := fun y ↦ u (d - y)
  let v' : ℝ → ℝ := fun y ↦ -u' (d - y)
  have hmaps : MapsTo (fun y ↦ d - y) (Icc xMin m) (Icc xMin xMax) := fun y hy ↦
    ⟨by dsimp [d, m] at *; linarith [hy.2], by dsimp [d] at *; linarith [hy.1]⟩
  have hv_cont : ContinuousOn v (Icc xMin m) :=
    hu.comp (continuousOn_const.sub continuousOn_id) hmaps
  have hv'_cont : ContinuousOn v' (Icc xMin m) :=
    (hu'_cont.comp (continuousOn_const.sub continuousOn_id) hmaps).neg
  have hv_deriv : ∀ y ∈ Ioo xMin m, HasDerivAt v (v' y) y := by
    intro y hy
    have hdy_in : d - y ∈ Ioo xMin xMax :=
      ⟨by dsimp [d, m] at *; linarith [hy.2], by dsimp [d] at *; linarith [hy.1]⟩
    exact (hu' (d - y) hdy_in).comp_const_sub d y
  have hv_Min : v xMin = 0 := by
    dsimp [v]
    rw [hd_sub_Min, hMax]
  obtain ⟨hright_int_v, hright_bound_v⟩ :=
    hardy_half_left hMin_m hv_cont hv_deriv hv'_cont hv_Min
  -- Transfer integrability and integral from `(xMin, m)` to `(m, xMax)` via `IntervalIntegrable`.
  have hqv_eq : EqOn (fun y ↦ q (d - y)) (fun y ↦ (v y / (y - xMin)) ^ 2) (Ioo xMin m) := by
    intro y hy
    dsimp only [q, v]
    have hdy1 : xMin < d - y := by dsimp [d, m] at *; linarith [hy.2]
    have hdy2 : d - y < xMax := by dsimp [d] at *; linarith [hy.1]
    have hmax_sub : xMax - (d - y) = y - xMin := by dsimp [d]; ring
    rw [boundaryDist_apply, abs_of_pos (sub_pos.mpr hdy1), abs_of_pos (sub_pos.mpr hdy2),
      hmax_sub, min_eq_right (by dsimp [d, m] at *; linarith [hy.2])]
  have hqv_int : IntegrableOn (fun y ↦ q (d - y)) (Ioo xMin m) volume :=
    hright_int_v.congr_fun hqv_eq.symm measurableSet_Ioo
  have hqv_ii : IntervalIntegrable (fun y ↦ q (d - y)) volume xMin m :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hMin_m.le).mpr hqv_int
  have hq_ii_symm : IntervalIntegrable q volume xMax m := by
    have hcomp := hqv_ii.comp_sub_left d
    simpa only [sub_sub_cancel, hd_sub_Min, hd_sub_m] using hcomp
  have hright_int : IntegrableOn q (Ioo m xMax) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hm_Max.le).mp hq_ii_symm.symm
  have hright_q_eq : ∫ x in Ioo m xMax, q x = ∫ y in Ioo xMin m, (v y / (y - xMin)) ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_Max.le]
    have hsub := intervalIntegral.integral_comp_sub_left q d (a := xMin) (b := m)
    rw [hd_sub_m, hd_sub_Min] at hsub
    rw [← hsub, intervalIntegral.integral_of_le hMin_m.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hqv_eq
  have hright_u'2_eq : ∫ y in Ioo xMin m, (v' y) ^ 2 = ∫ x in Ioo m xMax, (u' x) ^ 2 := by
    have hv'2 : (fun y ↦ (v' y) ^ 2) = fun y ↦ (u' (d - y)) ^ 2 := by
      ext y; simp [v']
    rw [hv'2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hMin_m.le,
      intervalIntegral.integral_comp_sub_left (fun x ↦ (u' x) ^ 2) d, hd_sub_m, hd_sub_Min,
      intervalIntegral.integral_of_le hm_Max.le, integral_Ioc_eq_integral_Ioo]
  have hright_bound : ∫ x in Ioo m xMax, q x ≤ 4 * ∫ x in Ioo m xMax, (u' x) ^ 2 := by
    rw [hright_q_eq, ← hright_u'2_eq]
    exact hright_bound_v
  -- Combine `(xMin, m]` and `(m, xMax)` on `(xMin, xMax)`.
  have hunion : Ioo xMin xMax = Ioc xMin m ∪ Ioo m xMax := by
    ext x
    simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact (le_or_gt x m).imp (fun hxm ↦ ⟨h1, hxm⟩) (fun hxm ↦ ⟨hxm, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_lt hm_Max⟩
      · exact ⟨hMin_m.trans h1, h2⟩
  have hdisj : Disjoint (Ioc xMin m) (Ioo m xMax) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hleft_int_Ioc : IntegrableOn q (Ioc xMin m) volume :=
    hleft_int.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hall_int : IntegrableOn q (Ioo xMin xMax) volume := by
    rw [hunion]
    exact hleft_int_Ioc.union hright_int
  have hu'2_int_all : IntegrableOn (fun x ↦ (u' x) ^ 2) (Icc xMin xMax) volume :=
    (hu'_cont.pow 2).integrableOn_Icc
  have hq_split : ∫ x in Ioo xMin xMax, q x =
      (∫ x in Ioo xMin m, q x) + ∫ x in Ioo m xMax, q x := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioo hleft_int_Ioc hright_int,
      integral_Ioc_eq_integral_Ioo]
  have hu'2_split : ∫ x in Ioo xMin xMax, (u' x) ^ 2 =
      (∫ x in Ioo xMin m, (u' x) ^ 2) + ∫ x in Ioo m xMax, (u' x) ^ 2 := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioo
      (hu'2_int_all.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm_Max.le)))
      (hu'2_int_all.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hMin_m.le))),
      integral_Ioc_eq_integral_Ioo]
  exact ⟨hall_int, by linarith⟩

/-- **One-dimensional Hardy inequality on `(xMin, xMax)`**: if `u` is continuous on `[xMin, xMax]`,
differentiable on `(xMin, xMax)` with continuous derivative extension `u'` on `[xMin, xMax]`, and
vanishes at both endpoints `u xMin = 0` and `u xMax = 0`, then
`∫ x in Ioo xMin xMax, (u x / boundaryDist xMin xMax x) ^ 2 ≤ 4 * ∫ x in Ioo xMin xMax, (u' x) ^ 2`.
-/
theorem hardy_inequality_interval {xMin xMax : ℝ} (hx : xMin < xMax) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc xMin xMax))
    (hu' : ∀ x ∈ Ioo xMin xMax, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc xMin xMax))
    (hMin : u xMin = 0) (hMax : u xMax = 0) :
    ∫ x in Ioo xMin xMax, (u x / boundaryDist xMin xMax x) ^ 2 ≤
      4 * ∫ x in Ioo xMin xMax, (u' x) ^ 2 :=
  (hardy_combined_interval hx hu hu' hu'_cont hMin hMax).2

/-- Square-integrability companion to `hardy_inequality_interval`: under the same hypotheses,
`(u x / boundaryDist xMin xMax x) ^ 2` is integrable on `Ioo xMin xMax`. -/
theorem integrableOn_sq_div_boundaryDist {xMin xMax : ℝ} (hx : xMin < xMax) {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Icc xMin xMax))
    (hu' : ∀ x ∈ Ioo xMin xMax, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc xMin xMax))
    (hMin : u xMin = 0) (hMax : u xMax = 0) :
    IntegrableOn (fun x ↦ (u x / boundaryDist xMin xMax x) ^ 2) (Ioo xMin xMax) volume :=
  (hardy_combined_interval hx hu hu' hu'_cont hMin hMax).1

/-! ### 3. Continuum `L²(D)` norm, space-time quotient `Q_F z`, and latent perturbation bound -/

private theorem aestronglyMeasurable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [aestronglyMeasurable_const]
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Continuum vector-valued `L²(ν)` norm `‖H‖_{L²(ν)} = √(∫ ξ, ∑ i, (H ξ i)^2 ∂ν)`. -/
@[expose] noncomputable def continuumL2Norm {α : Type*} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (H : α → Fin n → ℝ) : ℝ :=
  Real.sqrt (∫ ξ, ∑ i : Fin n, (H ξ i) ^ 2 ∂ν)

theorem continuumL2Norm_def {α : Type*} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (H : α → Fin n → ℝ) :
    continuumL2Norm ν H = Real.sqrt (∫ ξ, ∑ i : Fin n, (H ξ i) ^ 2 ∂ν) :=
  rfl

/-- The continuum `L²` norm is always nonnegative. -/
@[simp]
theorem continuumL2Norm_nonneg {α : Type*} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (H : α → Fin n → ℝ) :
    0 ≤ continuumL2Norm ν H :=
  Real.sqrt_nonneg _

/-- Squaring `continuumL2Norm ν H` recovers the Bochner integral of the squared Euclidean norm. -/
@[simp]
theorem continuumL2Norm_sq {α : Type*} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (H : α → Fin n → ℝ) :
    (continuumL2Norm ν H) ^ 2 = ∫ ξ, ∑ i : Fin n, (H ξ i) ^ 2 ∂ν :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Space-time hard-enforcement quotient `Q_F z (x, ω) i = z (x, ω) i / (g(x) * (1 - exp(-t ω)))`.
-/
@[expose] noncomputable def quotientFactor {Ω : Type*} {n : ℕ} (xMin xMax : ℝ) (t : Ω → ℝ)
    (z : ℝ × Ω → Fin n → ℝ) (ξ : ℝ × Ω) (i : Fin n) : ℝ :=
  z ξ i / (boundaryWeight xMin xMax ξ.1 * timeWeight (t ξ.2))

theorem quotientFactor_def {Ω : Type*} {n : ℕ} (xMin xMax : ℝ) (t : Ω → ℝ)
    (z : ℝ × Ω → Fin n → ℝ) :
    quotientFactor xMin xMax t z =
      fun ξ i ↦ z ξ i / (boundaryWeight xMin xMax ξ.1 * timeWeight (t ξ.2)) :=
  rfl

@[simp]
theorem quotientFactor_apply {Ω : Type*} {n : ℕ} (xMin xMax : ℝ) (t : Ω → ℝ)
    (z : ℝ × Ω → Fin n → ℝ) (ξ : ℝ × Ω) (i : Fin n) :
    quotientFactor xMin xMax t z ξ i =
      z ξ i / (boundaryWeight xMin xMax ξ.1 * timeWeight (t ξ.2)) :=
  rfl

/-- Product-measure square-integrability of `quotientFactor`: under the fiberwise `C^1` and
homogeneous Dirichlet boundary hypotheses on `z`, the squared Euclidean norm
`ξ ↦ ∑ i, (quotientFactor xMin xMax t z ξ i) ^ 2` is integrable on
`(volume.restrict (Ioo xMin xMax)).prod μ`, and `quotientFactor xMin xMax t z` is a.e. strongly
measurable. -/
theorem integrable_sq_quotientFactor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} {xMin xMax : ℝ} (hx : xMin < xMax)
    (t : Ω → ℝ) (ht_meas : Measurable t) (ht : ∀ ω, 0 < t ω)
    (z z_x : ℝ × Ω → Fin n → ℝ) (hz_meas : Measurable z)
    (hz_cont : ∀ ω i, ContinuousOn (fun x ↦ z (x, ω) i) (Icc xMin xMax))
    (hz_deriv : ∀ ω i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ z (y, ω) i) (z_x (x, ω) i) x)
    (hz_x_cont : ∀ ω i, ContinuousOn (fun x ↦ z_x (x, ω) i) (Icc xMin xMax))
    (hz_Min : ∀ ω i, z (xMin, ω) i = 0)
    (hz_Max : ∀ ω i, z (xMax, ω) i = 0)
    (hz_x_int : Integrable
      (fun ξ : ℝ × Ω ↦ ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2)
      ((volume.restrict (Ioo xMin xMax)).prod μ)) :
    AEStronglyMeasurable (quotientFactor xMin xMax t z)
        ((volume.restrict (Ioo xMin xMax)).prod μ) ∧
      Integrable (fun ξ : ℝ × Ω ↦ ∑ i : Fin n, (quotientFactor xMin xMax t z ξ i) ^ 2)
        ((volume.restrict (Ioo xMin xMax)).prod μ) ∧
      (∫ ξ, ∑ i : Fin n, (quotientFactor xMin xMax t z ξ i) ^ 2
          ∂((volume.restrict (Ioo xMin xMax)).prod μ)) ≤
        (4 * (xMax - xMin)) ^ 2 *
          ∫ ξ, ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2
            ∂((volume.restrict (Ioo xMin xMax)).prod μ) := by
  let μx : Measure ℝ := volume.restrict (Ioo xMin xMax)
  let volD : Measure (ℝ × Ω) := μx.prod μ
  let L : ℝ := xMax - xMin
  have hL : 0 < L := sub_pos.mpr hx
  let fq : ℝ × Ω → ℝ := fun ξ ↦ ∑ i : Fin n, (quotientFactor xMin xMax t z ξ i) ^ 2
  let fzx : ℝ × Ω → ℝ := fun ξ ↦ ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2
  have hbw_m : Measurable (fun ξ : ℝ × Ω ↦ boundaryWeight xMin xMax ξ.1) := by
    rw [boundaryWeight_def]
    exact (((measurable_fst.sub measurable_const).div_const _).mul
      (measurable_const.sub ((measurable_fst.sub measurable_const).div_const _)))
  have htw_m : Measurable (fun ξ : ℝ × Ω ↦ timeWeight (t ξ.2)) :=
    measurable_const.sub (Real.measurable_exp.comp (ht_meas.comp measurable_snd).neg)
  have hvec_meas : Measurable (quotientFactor xMin xMax t z) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hz_meas).div (hbw_m.mul htw_m)
  have hq_meas : AEStronglyMeasurable fq volD :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp hvec_meas).pow_const 2).aestronglyMeasurable
  -- Fiberwise Hardy estimate and integrability for every fixed `ω : Ω`.
  have hfiber : ∀ ω : Ω, Integrable (fun x ↦ fq (x, ω)) μx ∧
      ∫ x, fq (x, ω) ∂μx ≤ (4 * L) ^ 2 * ∫ x, fzx (x, ω) ∂μx := by
    intro ω
    have htw : 0 < timeWeight (t ω) := timeWeight_pos (ht ω)
    have hcoord : ∀ i : Fin n,
        Integrable (fun x ↦ (quotientFactor xMin xMax t z (x, ω) i) ^ 2) μx ∧
          ∫ x, (quotientFactor xMin xMax t z (x, ω) i) ^ 2 ∂μx ≤
            (4 * L) ^ 2 * ∫ x, (z_x (x, ω) i / timeWeight (t ω)) ^ 2 ∂μx := by
      intro i
      let u : ℝ → ℝ := fun x ↦ z (x, ω) i / timeWeight (t ω)
      let u' : ℝ → ℝ := fun x ↦ z_x (x, ω) i / timeWeight (t ω)
      have hu_cont : ContinuousOn u (Icc xMin xMax) :=
        (hz_cont ω i).div_const (timeWeight (t ω))
      have hu'_cont : ContinuousOn u' (Icc xMin xMax) :=
        (hz_x_cont ω i).div_const (timeWeight (t ω))
      have hu_deriv : ∀ x ∈ Ioo xMin xMax, HasDerivAt u (u' x) x :=
        fun x hxin ↦ (hz_deriv ω i x hxin).div_const (timeWeight (t ω))
      have hu_Min : u xMin = 0 := by simp [u, hz_Min ω i]
      have hu_Max : u xMax = 0 := by simp [u, hz_Max ω i]
      have hu_hardy := hardy_inequality_interval hx hu_cont hu_deriv hu'_cont hu_Min hu_Max
      have hu_int : Integrable (fun x ↦ (u x / boundaryDist xMin xMax x) ^ 2) μx :=
        integrableOn_sq_div_boundaryDist hx hu_cont hu_deriv hu'_cont hu_Min hu_Max
      have hpoint : ∀ x ∈ Ioo xMin xMax,
          (quotientFactor xMin xMax t z (x, ω) i) ^ 2 ≤
            (2 * L) ^ 2 * (u x / boundaryDist xMin xMax x) ^ 2 := by
        intro x hxin
        have hg_pos : 0 < boundaryWeight xMin xMax x :=
          lt_of_lt_of_le (div_pos (boundaryDist_pos_of_mem_Ioo hxin.1 hxin.2) (by linarith))
            (boundaryWeight_ge_boundaryDist_div hxin.1 hxin.2)
        have hg_inv_pos : 0 < (boundaryWeight xMin xMax x)⁻¹ := inv_pos.mpr hg_pos
        have hinv := inv_boundaryWeight_le hxin.1 hxin.2
        have heq : quotientFactor xMin xMax t z (x, ω) i =
            u x * (boundaryWeight xMin xMax x)⁻¹ := by
          dsimp only [quotientFactor, u]
          field_simp [hg_pos.ne', htw.ne']
        rw [heq, ← sq_abs, abs_mul, abs_of_pos hg_inv_pos]
        have habs_le : |u x| * (boundaryWeight xMin xMax x)⁻¹ ≤
            |u x| * (2 * L / boundaryDist xMin xMax x) :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
        have hrhs_eq : (|u x| * (2 * L / boundaryDist xMin xMax x)) ^ 2 =
            (2 * L) ^ 2 * (u x / boundaryDist xMin xMax x) ^ 2 := by
          rw [mul_pow, sq_abs]
          ring
        rw [← hrhs_eq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hg_inv_pos.le),
            abs_of_nonneg (mul_nonneg (abs_nonneg _)
              (div_nonneg (by linarith) (boundaryDist_pos_of_mem_Ioo hxin.1 hxin.2).le))]
          exact habs_le)
      have hbw_cont : ContinuousOn (boundaryWeight xMin xMax) (Ioo xMin xMax) := by
        rw [boundaryWeight_def]
        exact ((continuousOn_id.sub continuousOn_const).div_const _).mul
          (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const _))
      have hq_cont_Ioo : ContinuousOn
          (fun x ↦ (quotientFactor xMin xMax t z (x, ω) i) ^ 2) (Ioo xMin xMax) := by
        change ContinuousOn
          (fun x ↦ (z (x, ω) i / (boundaryWeight xMin xMax x * timeWeight (t ω))) ^ 2)
          (Ioo xMin xMax)
        refine (((hz_cont ω i).mono Ioo_subset_Icc_self).div
          (hbw_cont.mul (continuousOn_const (c := timeWeight (t ω)))) ?_).pow 2
        intro x hxin
        have hg_pos : 0 < boundaryWeight xMin xMax x :=
          lt_of_lt_of_le (div_pos (boundaryDist_pos_of_mem_Ioo hxin.1 hxin.2) (by linarith))
            (boundaryWeight_ge_boundaryDist_div hxin.1 hxin.2)
        exact mul_ne_zero hg_pos.ne' htw.ne'
      have hq_int_i : Integrable (fun x ↦ (quotientFactor xMin xMax t z (x, ω) i) ^ 2) μx := by
        refine (hu_int.const_mul ((2 * L) ^ 2)).mono
          (hq_cont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxin
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hpoint x hxin
      have hq_le_i : ∫ x, (quotientFactor xMin xMax t z (x, ω) i) ^ 2 ∂μx ≤
          (4 * L) ^ 2 * ∫ x, (u' x) ^ 2 ∂μx := by
        have h1 : ∫ x, (quotientFactor xMin xMax t z (x, ω) i) ^ 2 ∂μx ≤
            ∫ x, (2 * L) ^ 2 * (u x / boundaryDist xMin xMax x) ^ 2 ∂μx := by
          refine setIntegral_mono_on hq_int_i (hu_int.const_mul ((2 * L) ^ 2))
            measurableSet_Ioo hpoint
        rw [integral_const_mul] at h1
        have h2 : (2 * L) ^ 2 * ∫ x, (u x / boundaryDist xMin xMax x) ^ 2 ∂μx ≤
            (2 * L) ^ 2 * (4 * ∫ x, (u' x) ^ 2 ∂μx) :=
          mul_le_mul_of_nonneg_left hu_hardy (sq_nonneg _)
        linarith [show (2 * L) ^ 2 * (4 * ∫ x, (u' x) ^ 2 ∂μx) =
          (4 * L) ^ 2 * ∫ x, (u' x) ^ 2 ∂μx by ring]
      exact ⟨hq_int_i, hq_le_i⟩
    have hfq_int : Integrable (fun x ↦ fq (x, ω)) μx :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦ (hcoord i).1
    have hfzx_int : ∀ i : Fin n, Integrable (fun x ↦ (z_x (x, ω) i / timeWeight (t ω)) ^ 2) μx :=
      fun i ↦ (((hz_x_cont ω i).div_const (timeWeight (t ω))).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hsum_le : ∫ x, fq (x, ω) ∂μx ≤ (4 * L) ^ 2 * ∫ x, fzx (x, ω) ∂μx := by
      dsimp only [fq, fzx]
      rw [integral_finset_sum_fun Finset.univ fun i _ ↦ (hcoord i).1,
        integral_finset_sum_fun Finset.univ fun i _ ↦ hfzx_int i, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2
    exact ⟨hfq_int, hsum_le⟩
  have hzx_outer_int : Integrable (fun ω ↦ ∫ x, fzx (x, ω) ∂μx) μ :=
    hz_x_int.integral_prod_right
  have hfq_prod_int : Integrable fq volD := by
    rw [integrable_prod_iff' hq_meas]
    refine ⟨Eventually.of_forall fun ω ↦ (hfiber ω).1, ?_⟩
    refine (hzx_outer_int.const_mul ((4 * L) ^ 2)).mono ?_ ?_
    · have hsm : AEStronglyMeasurable (fun ω ↦ ∫ x, fq (x, ω) ∂μx) μ :=
        hq_meas.prod_swap.integral_prod_right'
      have heq : (fun ω ↦ ∫ x, ‖fq (x, ω)‖ ∂μx) = fun ω ↦ ∫ x, fq (x, ω) ∂μx := by
        ext ω
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [heq]
      exact hsm
    · refine Eventually.of_forall fun ω ↦ ?_
      have hnorm_eq : (∫ x, ‖fq (x, ω)‖ ∂μx) = ∫ x, fq (x, ω) ∂μx :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact (hfiber ω).2
  have hint_le : ∫ ξ, fq ξ ∂volD ≤ (4 * L) ^ 2 * ∫ ξ, fzx ξ ∂volD := by
    rw [integral_prod_symm fq hfq_prod_int, integral_prod_symm fzx hz_x_int,
      ← integral_const_mul]
    exact integral_mono hfq_prod_int.integral_prod_right
      (hzx_outer_int.const_mul ((4 * L) ^ 2)) fun ω ↦ (hfiber ω).2
  exact ⟨hvec_meas.aestronglyMeasurable, hfq_prod_int, hint_le⟩

/-- **Space-time quotient `L²` bound via Hardy's inequality**: on the product domain measure
`volD = (volume.restrict (Ioo xMin xMax)).prod μ`, if `z` and `t` are measurable, each spatial
fiber `x ↦ z (x, ω) i` is `C^1([xMin, xMax])` with spatial derivative `z_x (x, ω) i` and vanishes
at `xMin` and `xMax`, and `t ω > 0`, then
`‖Q_F z‖_{L²(D)} ≤ 4 * (xMax - xMin) * ‖z_x / (1 - exp(-t))‖_{L²(D)}`. -/
theorem quotientFactor_l2_le_hardy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} {xMin xMax : ℝ} (hx : xMin < xMax)
    (t : Ω → ℝ) (ht_meas : Measurable t) (ht : ∀ ω, 0 < t ω)
    (z z_x : ℝ × Ω → Fin n → ℝ) (hz_meas : Measurable z)
    (hz_cont : ∀ ω i, ContinuousOn (fun x ↦ z (x, ω) i) (Icc xMin xMax))
    (hz_deriv : ∀ ω i, ∀ x ∈ Ioo xMin xMax, HasDerivAt (fun y ↦ z (y, ω) i) (z_x (x, ω) i) x)
    (hz_x_cont : ∀ ω i, ContinuousOn (fun x ↦ z_x (x, ω) i) (Icc xMin xMax))
    (hz_Min : ∀ ω i, z (xMin, ω) i = 0)
    (hz_Max : ∀ ω i, z (xMax, ω) i = 0)
    (hz_x_int : Integrable
      (fun ξ : ℝ × Ω ↦ ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2)
      ((volume.restrict (Ioo xMin xMax)).prod μ)) :
    continuumL2Norm ((volume.restrict (Ioo xMin xMax)).prod μ)
        (quotientFactor xMin xMax t z) ≤
      4 * (xMax - xMin) *
        continuumL2Norm ((volume.restrict (Ioo xMin xMax)).prod μ)
          (fun ξ i ↦ z_x ξ i / timeWeight (t ξ.2)) := by
  obtain ⟨_, _, hint_le⟩ := integrable_sq_quotientFactor μ hx t ht_meas ht z z_x hz_meas
    hz_cont hz_deriv hz_x_cont hz_Min hz_Max hz_x_int
  rw [continuumL2Norm_def, continuumL2Norm_def]
  calc Real.sqrt (∫ ξ, ∑ i : Fin n, (quotientFactor xMin xMax t z ξ i) ^ 2
          ∂((volume.restrict (Ioo xMin xMax)).prod μ))
      ≤ Real.sqrt ((4 * (xMax - xMin)) ^ 2 *
          ∫ ξ, ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2
            ∂((volume.restrict (Ioo xMin xMax)).prod μ)) := Real.sqrt_le_sqrt hint_le
    _ = 4 * (xMax - xMin) *
          Real.sqrt (∫ ξ, ∑ i : Fin n, (z_x ξ i / timeWeight (t ξ.2)) ^ 2
            ∂((volume.restrict (Ioo xMin xMax)).prod μ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- **Latent difference `L²(ν)` bound**: if `H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ = W⁻¹ *ᵥ Q_z ξ`
almost everywhere under `ν` and `Q_z` is measurable with square-integrable coordinates, then with
respect to the Euclidean operator norm `‖W⁻¹‖` on `Matrix (Fin n) (Fin n) ℝ`,
`‖H - (W⁻¹ * W_hat) Ĥ‖_{L²(ν)} ≤ ‖W⁻¹‖ * ‖Q_z‖_{L²(ν)}`. -/
theorem latent_sub_l2_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (W W_hat : Matrix (Fin n) (Fin n) ℝ)
    (H H_hat : α → Fin n → ℝ)
    {Q_z : α → Fin n → ℝ} (hQz_meas : AEStronglyMeasurable Q_z ν)
    (hQz_int : Integrable (fun ξ ↦ ∑ i : Fin n, (Q_z ξ i) ^ 2) ν)
    (hrel : ∀ᵐ ξ ∂ν, H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ = W⁻¹ *ᵥ Q_z ξ) :
    continuumL2Norm ν (fun ξ ↦ H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) ≤
      ‖W⁻¹‖ * continuumL2Norm ν Q_z := by
  have hw_meas : AEStronglyMeasurable (fun ξ ↦ ∑ i : Fin n, ((W⁻¹ *ᵥ Q_z ξ) i) ^ 2) ν := by
    refine aestronglyMeasurable_finset_sum_fun Finset.univ fun i _ ↦ ?_
    refine (?_ : AEStronglyMeasurable (fun ξ ↦ (W⁻¹ *ᵥ Q_z ξ) i) ν).pow 2
    have hmulv : (fun ξ ↦ (W⁻¹ *ᵥ Q_z ξ) i) = fun ξ ↦ ∑ j : Fin n, W⁻¹ i j * Q_z ξ j := by
      ext ξ; rfl
    rw [hmulv]
    refine aestronglyMeasurable_finset_sum_fun Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp_aestronglyMeasurable hQz_meas).const_mul (W⁻¹ i j)
  have hdiff_meas : AEStronglyMeasurable
      (fun ξ ↦ ∑ i : Fin n, ((H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) i) ^ 2) ν := by
    refine hw_meas.congr ?_
    filter_upwards [hrel] with ξ hξ
    rw [hξ]
  have hae_le : ∀ᵐ ξ ∂ν,
      (∑ i : Fin n, ((H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) i) ^ 2) ≤
        ‖W⁻¹‖ ^ 2 * ∑ i : Fin n, (Q_z ξ i) ^ 2 := by
    filter_upwards [hrel] with ξ hξ
    rw [hξ]
    let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Q_z ξ)
    let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (W⁻¹ *ᵥ x)
    have hop : ‖y‖ ≤ ‖W⁻¹‖ * ‖x‖ := Matrix.l2_opNorm_mulVec W⁻¹ x
    have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (Q_z ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x, Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin n, ((W⁻¹ *ᵥ Q_z ξ) i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [y, x, Real.norm_eq_abs, sq_abs]
    rw [← hy_sq, ← hx_sq, ← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hop)
  have hdiff_int : Integrable
      (fun ξ ↦ ∑ i : Fin n, ((H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) i) ^ 2) ν := by
    refine (hQz_int.const_mul (‖W⁻¹‖ ^ 2)).mono hdiff_meas ?_
    filter_upwards [hae_le] with ξ hξ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact hξ
  have hint_le : (∫ ξ, ∑ i : Fin n, ((H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) i) ^ 2 ∂ν) ≤
      ‖W⁻¹‖ ^ 2 * ∫ ξ, ∑ i : Fin n, (Q_z ξ i) ^ 2 ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hdiff_int (hQz_int.const_mul (‖W⁻¹‖ ^ 2)) hae_le
  rw [continuumL2Norm_def, continuumL2Norm_def]
  calc Real.sqrt (∫ ξ, ∑ i : Fin n, ((H ξ - (W⁻¹ * W_hat) *ᵥ H_hat ξ) i) ^ 2 ∂ν)
      ≤ Real.sqrt (‖W⁻¹‖ ^ 2 * ∫ ξ, ∑ i : Fin n, (Q_z ξ i) ^ 2 ∂ν) :=
        Real.sqrt_le_sqrt hint_le
    _ = ‖W⁻¹‖ * Real.sqrt (∫ ξ, ∑ i : Fin n, (Q_z ξ i) ^ 2 ∂ν) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end Papers.arxiv_2607_06348
