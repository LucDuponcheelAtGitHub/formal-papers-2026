module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17400.Benchmarks

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Four Source Statement Discrepancies

This module re-exports the benchmark primitives, regime checks, and non-vacuity witnesses of
`Papers.arxiv_2606_17400.Benchmarks` and provides compiling counterexamples on genuine carriers
documenting four statement discrepancies in `arXiv:2606.17400v1` under standard Lean axioms.

## Main declarations

- `huberCost`, `huberCost_pos_of_ne_zero`, `counterexample_lem_FIFW`: strictly positive $C^1$
  convex Huber schedule delay profile satisfying `(C1)--(C2)` with a globally optimal swapped flow
  (with strictly positive optimal objective) violating strict sorting.
- `bimodalDemand`, `counterexample_prop_continuous_SP`: bimodal Lipschitz demand density satisfying
  `(D1)--(D3)` with an interior zero-density plateau $[180, 300]$ between two positive-density
  modes where strict continuous strategyproofness fails for distinct reports.
- `counterexample_lem_width_smoothness`: uniform-density boundary-slot counterexample to the
  unrestricted slot-width smoothness inequality.
- `counterexample_lem_g_concavity`: uniform-density partially filled boundary-slot counterexample
  with negative concavity coefficient $\kappa_g(s_0) < 0$.

## Source correspondence

- `arXiv:2606.17400v1`, source statements `lem:FIFW`, `prop:continuous_SP`,
  `lem:width_smoothness`, and `lem:g_concavity`.
- All four statement discrepancies are documented in `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

/-! ### Private Calculus and Integration Helpers -/

private lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {x₀ C : ℝ}
    (h0 : f x₀ = 0) (hb : ∀ᶠ x in nhds x₀, |f x| ≤ C * (x - x₀) ^ 2) :
    HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun x : ℝ ↦ C * |x - x₀|) (nhds x₀) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦ C * |x - x₀|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa [sub_self, abs_zero, mul_zero] using hcont.tendsto x₀
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlim
  filter_upwards [hb] with x hx
  simp only [h0, sub_zero, smul_zero, Real.norm_eq_abs]
  by_cases hne : x - x₀ = 0
  · simp [hne]
  · have hpos : 0 < |x - x₀| := abs_pos.mpr hne
    calc |x - x₀|⁻¹ * |f x|
        ≤ |x - x₀|⁻¹ * (C * (x - x₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (le_of_lt hpos))
      _ = C * |x - x₀| := by
          rw [← sq_abs (x - x₀), sq]
          field_simp [ne_of_gt hpos]

private lemma integral_tent_eq {a b H : ℝ} (hab : a < b) :
    (∫ θ in a..b, H * (1 - 2 * |θ - (a + b) / 2| / (b - a))) = H * (b - a) / 2 := by
  set m := (a + b) / 2
  set S := b - a
  have hS : 0 < S := sub_pos.mpr hab
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  let f : ℝ → ℝ := fun θ ↦ H * (1 - 2 * |θ - m| / S)
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_const.sub
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).div_const S))
  have hL : (∫ θ in a..m, f θ) = H * S / 4 := by
    have hcongr : ∀ θ ∈ uIcc a m, f θ = (2 * H / S) * (θ - a) := by
      intro θ hθ
      rw [uIcc_of_le ham] at hθ
      dsimp only [f]
      rw [abs_of_nonpos (sub_nonpos.mpr hθ.2)]
      field_simp [hS0]
      dsimp [m, S]; ring
    have hd : ∀ θ ∈ uIcc a m,
        HasDerivAt (fun x ↦ (H / S) * (x - a) ^ 2) ((2 * H / S) * (θ - a)) θ := by
      intro θ _
      have hp : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (θ - a) ^ 1 * 1) θ := by
        simpa [Function.comp_def] using
          (hasDerivAt_pow 2 (θ - a)).comp θ ((hasDerivAt_id θ).sub_const a)
      convert hp.const_mul (H / S) using 1; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a m)]
    have hmS : m - a = S / 2 := by dsimp [m, S]; ring
    rw [hmS, sub_self]; field_simp [hS0]; ring
  have hR : (∫ θ in m..b, f θ) = H * S / 4 := by
    have hcongr : ∀ θ ∈ uIcc m b, f θ = (2 * H / S) * (b - θ) := by
      intro θ hθ
      rw [uIcc_of_le hmb] at hθ
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      field_simp [hS0]
      dsimp [m, S]; ring
    have hd : ∀ θ ∈ uIcc m b,
        HasDerivAt (fun x ↦ -(H / S) * (b - x) ^ 2) ((2 * H / S) * (b - θ)) θ := by
      intro θ _
      have hsub : HasDerivAt (fun x : ℝ ↦ b - x) (-1) θ := by
        simpa using (hasDerivAt_id θ).const_sub b
      have hp : HasDerivAt (fun x : ℝ ↦ (b - x) ^ 2) (2 * (b - θ) ^ 1 * (-1)) θ := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (b - θ)).comp θ hsub
      convert hp.const_mul (-(H / S)) using 1; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable m b)]
    have hbm : b - m = S / 2 := by dsimp [m, S]; ring
    rw [hbm, sub_self]; field_simp [hS0]; ring
  change (∫ θ in a..b, f θ) = H * S / 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable a m) (hf_cont.intervalIntegrable m b), hL, hR]
  ring

private lemma integral_indicator_Ico_const {a b c d v : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    (∫ t in a..b, (Ico c d).indicator (fun _ ↦ v) t) = (d - c) * v := by
  have hint : ∀ x y : ℝ, IntervalIntegrable ((Ico c d).indicator (fun _ ↦ v)) volume x y :=
    fun x y ↦
      ((integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).integrable_indicator
        measurableSet_Ico).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint c d) (hint d b)]
  have hL : (∫ t in a..c, (Ico c d).indicator (fun _ ↦ v) t) = 0 := by
    rw [intervalIntegral.integral_of_le hac, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact Set.indicator_of_notMem (s := Ico c d) (fun h ↦ not_le_of_gt ht.2 h.1) _
  have hR : (∫ t in d..b, (Ico c d).indicator (fun _ ↦ v) t) = 0 := by
    rw [intervalIntegral.integral_of_le hdb]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact Set.indicator_of_notMem (s := Ico c d) (fun h ↦ not_lt_of_ge (le_of_lt ht.1) h.2) _
  have hM : (∫ t in c..d, (Ico c d).indicator (fun _ ↦ v) t) = (d - c) * v := by
    rw [intervalIntegral.integral_of_le hcd, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have heq : EqOn ((Ico c d).indicator (fun _ ↦ v)) (fun _ ↦ v) (Ioo c d) :=
      fun t ht ↦ Set.indicator_of_mem (s := Ico c d) ⟨le_of_lt ht.1, ht.2⟩ _
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le hcd]
  rw [hL, hM, hR, zero_add, add_zero]

private lemma dsoObjective_eq {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase) (t₀ : ℝ)
    (q : Fin g.M → ℝ → ℝ) :
    g.dsoObjective c t₀ q =
      ∑ i : Fin g.M, ∫ t in t₀..(t₀ + T), c.cost (g.slotCenter i.1) t * q i t := rfl

private lemma baselineUniformDemand_integral_mid {a b : ℝ} (ha : 60 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 420) :
    (∫ θ in a..b, baselineUniformDemand.nu θ) = 2 * (b - a) := by
  have hcongr : ∀ θ ∈ uIcc a b, baselineUniformDemand.nu θ = 2 := fun θ hθ ↦ by
    rw [uIcc_of_le hab] at hθ
    change (if θ ∈ Icc (60 : ℝ) 420 then (3 / 2 : ℝ) * 480 / (420 - 60) else 0) = 2
    rw [ite_eq_left ⟨le_trans ha hθ.1, le_trans hθ.2 hb⟩]; norm_num
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma baselineUniformDemand_integral_left {a b : ℝ} (ha : a ≤ 60) (hb1 : 60 ≤ b)
    (hb2 : b ≤ 420) :
    (∫ θ in a..b, baselineUniformDemand.nu θ) = 2 * (b - 60) := by
  have hL : (∫ θ in a..60, baselineUniformDemand.nu θ) = 0 :=
    baselineUniformDemand.integral_nu_eq_zero_of_le_thetaMin ha le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (baselineUniformDemand.intervalIntegrable_nu a 60)
    (baselineUniformDemand.intervalIntegrable_nu 60 b), hL,
    baselineUniformDemand_integral_mid le_rfl hb1 hb2, zero_add]

/-! ### Compiling Counterexamples for Four Source Discrepancies -/

private lemma hasDerivAt_huber (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2)
      (max (-1) (min 1 z)) z := by
  by_cases hgt : 1 < z
  · rw [min_eq_left (le_of_lt hgt), max_eq_right (by norm_num)]
    refine ((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    have hx1 : (1 : ℝ) < x := hx
    rw [abs_of_pos (by linarith), ite_eq_right (not_le.mpr hx1)]
    rfl
  · by_cases hlt : z < -1
    · rw [min_eq_right (by linarith), max_eq_left (le_of_lt hlt)]
      refine ((hasDerivAt_id z).neg.sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with x hx
      have hx1 : x < -1 := hx
      rw [abs_of_neg (by linarith), ite_eq_right (by linarith)]
      rfl
    · have hband : -1 ≤ z ∧ z ≤ 1 := ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩
      rw [min_eq_right hband.2, max_eq_right hband.1]
      rcases eq_or_lt_of_le hband.2 with rfl | hzlt
      · have hzero : HasDerivAt
            (fun x : ℝ ↦ (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) - (x - 1 / 2)) 0 1 := by
          refine hasDerivAt_zero_of_sq_bound (C := 1 / 2) (by norm_num) ?_
          filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with x hx
          have hxgt : (-1 : ℝ) < x := hx
          by_cases habs : |x| ≤ 1
          · rw [ite_eq_left habs, show x ^ 2 / 2 - (x - 1 / 2) = (1 / 2) * (x - 1) ^ 2 by ring,
              abs_of_nonneg (by positivity)]
          · have hx1 : 1 < x := by
              rcases lt_or_ge x 0 with hneg | hnn
              · exfalso; exact habs (by rw [abs_of_neg hneg]; linarith)
              · rw [abs_of_nonneg hnn] at habs; linarith
            rw [ite_eq_right habs, abs_of_pos (by linarith : 0 < x), sub_self, abs_zero]
            positivity
        have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 1 :=
          (hasDerivAt_id (1 : ℝ)).sub_const (1 / 2 : ℝ)
        have hsum := hzero.add hlin
        rw [zero_add] at hsum
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; ring)
      · rcases eq_or_lt_of_le hband.1 with h_eq | hzgt
        · rw [← h_eq]
          have hzero : HasDerivAt
              (fun x : ℝ ↦ (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) - (-x - 1 / 2))
              0 (-1) := by
            refine hasDerivAt_zero_of_sq_bound (C := 1 / 2) (by norm_num) ?_
            filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with x hx
            have hxlt : x < 1 := hx
            by_cases habs : |x| ≤ 1
            · rw [ite_eq_left habs,
                show x ^ 2 / 2 - (-x - 1 / 2) = (1 / 2) * (x - -1) ^ 2 by ring,
                abs_of_nonneg (by positivity)]
            · have hx1 : x < -1 := by
                rcases lt_or_ge x 0 with hneg | hnn
                · rw [abs_of_neg hneg] at habs; linarith
                · exfalso; exact habs (by rw [abs_of_nonneg hnn]; linarith)
              rw [ite_eq_right habs, abs_of_neg (by linarith : x < 0), sub_self, abs_zero]
              positivity
          have hlin : HasDerivAt (fun x : ℝ ↦ -x - 1 / 2) (-1) (-1) :=
            (hasDerivAt_id (-1 : ℝ)).neg.sub_const (1 / 2 : ℝ)
          have hsum := hzero.add hlin
          rw [zero_add] at hsum
          exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; ring)
        · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
            convert (hasDerivAt_pow 2 z).div_const (2 : ℝ) using 1; ring
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hzgt hzlt] with x hx
          exact ite_eq_left (abs_le.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩)

/-- Strictly positive $C^1$ convex Huber schedule delay profile:
$f(z) = z^2/2$ for $|z| \le 1$ and $f(z) = |z| - 1/2$ for $|z| > 1$. Satisfies every axiom
`(C1)--(C2)` of `ScheduleCostBase`, has unique minimum $f(0) = 0$, and is strictly positive on
$\mathbb{R} \setminus \{0\}$, yet is affine on $[1, \infty)$ so strict sorting fails. -/
noncomputable def huberCost : ScheduleCostBase where
  profile z := if |z| ≤ 1 then z ^ 2 / 2 else |z| - 1 / 2
  contDiff_profile := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_huber z).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ ↦ if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) =
      fun z ↦ max (-1) (min 1 z) from funext fun z ↦ (hasDerivAt_huber z).deriv]
    exact continuous_const.max (continuous_const.min continuous_id)
  profile_zero := by norm_num
  profile_nonneg z := by
    split_ifs with h
    · positivity
    · linarith [not_le.mp h]
  convex_profile := by
    have hdiff : Differentiable ℝ (fun x : ℝ ↦ if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) :=
      fun z ↦ (hasDerivAt_huber z).differentiableAt
    have hmono : Monotone (deriv (fun x : ℝ ↦ if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2)) := by
      intro x y hxy
      rw [(hasDerivAt_huber x).deriv, (hasDerivAt_huber y).deriv]
      exact max_le_max_left (-1) (min_le_min_left 1 hxy)
    exact (hmono.monotoneOn _).convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
      (fun x _ ↦ (hdiff x).differentiableWithinAt)

/-- Strict positivity of `huberCost.profile` away from zero: $f(z) > 0$ for every $z \ne 0$. -/
theorem huberCost_pos_of_ne_zero {z : ℝ} (hz : z ≠ 0) : 0 < huberCost.profile z := by
  change 0 < if |z| ≤ 1 then z ^ 2 / 2 else |z| - 1 / 2
  split_ifs with h
  · positivity
  · linarith [not_le.mp h]

/-- Counterexample to `lem:FIFW` under weak convexity `(C1)--(C2)` alone: on the non-degenerate
strictly positive $C^1$ convex Huber profile `huberCost`, `baselineUniformDemand`, and six-slot
grid $M = 6$ ($\Delta = 80$), swapping $[0, 10)$ from slot $0$ with $[27, 37)$ from slot $1$ in
`sortedFlow` preserves feasibility and exact $[\Delta\text{-DSO}]$ objective value (which is
strictly positive), yielding a globally optimal flow with $q(s_0, t) > 0$ on $[27, 37)$ and
$q(s_1, t') > 0$ on $[0, 10)$ that violates almost-everywhere sorting (`optimal_flow_sorted_ae`). -/
theorem counterexample_lem_FIFW :
    let g : SlotGrid 480 := ⟨6, by omega, by norm_num⟩
    ∃ qSwap : Fin g.M → ℝ → ℝ,
      g.IsFeasibleFlow baselineUniformDemand 0 qSwap ∧
      (∀ q, g.IsFeasibleFlow baselineUniformDemand 0 q →
        g.dsoObjective huberCost 0 qSwap ≤ g.dsoObjective huberCost 0 q) ∧
      0 < g.dsoObjective huberCost 0 qSwap ∧
      g.slotCenter 0 < g.slotCenter 1 ∧
      (∀ t ∈ Ico (27 : ℝ) 37, 0 < qSwap ⟨0, g.M_pos⟩ t) ∧
      (∀ t' ∈ Ico (0 : ℝ) 10, 0 < qSwap ⟨1, by dsimp [g]; omega⟩ t') ∧
      ¬ (∃ N ⊆ Ioc (0 : ℝ) (0 + 480), volume N = 0 ∧
        ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
          ∀ ⦃t⦄, t ∈ Ioc 0 (0 + 480) \ N → 0 < qSwap i t →
          ∀ ⦃t'⦄, t' ∈ Ioc 0 (0 + 480) \ N → 0 < qSwap j t' → t ≤ t') := by
  let g : SlotGrid 480 := ⟨6, by omega, by norm_num⟩
  let q0 := g.sortedFlow baselineUniformDemand 0
  let μ := baselineUniformDemand.mu
  let fA : ℝ → ℝ := (Ico (0 : ℝ) 10).indicator (fun _ ↦ μ)
  let fB : ℝ → ℝ := (Ico (27 : ℝ) 37).indicator (fun _ ↦ μ)
  let qSwap : Fin g.M → ℝ → ℝ := fun i t ↦
    if i.1 = 0 then q0 i t - fA t + fB t
    else if i.1 = 1 then q0 i t - fB t + fA t
    else q0 i t
  have hmu : μ = 3 / 2 := rfl
  have hδ : g.delta = 80 := by rw [g.delta_def]; norm_num
  have hs0 : g.slotCenter 0 = 40 := by rw [g.slotCenter_def, hδ]; norm_num
  have hs1 : g.slotCenter 1 = 120 := by rw [g.slotCenter_def, hδ]; norm_num
  have hdem0 : g.slotDemand baselineUniformDemand 0 = 40 := by
    rw [g.slotDemand_def, g.slotLeft_def, g.slotRight_def, hδ]
    norm_num [baselineUniformDemand_integral_left (a := 0) (b := 80)
      (by norm_num) (by norm_num) (by norm_num)]
  have hdem1 : g.slotDemand baselineUniformDemand 1 = 160 := by
    rw [g.slotDemand_def, g.slotLeft_def, g.slotRight_def, hδ]
    norm_num [baselineUniformDemand_integral_mid (a := 80) (b := 160)
      (by norm_num) (by norm_num) (by norm_num)]
  have hW0 : g.slotWidth baselineUniformDemand 0 = 80 / 3 := by
    rw [g.slotWidth_def, hdem0]; change (40 : ℝ) / (3 / 2) = 80 / 3; norm_num
  have hW1 : g.slotWidth baselineUniformDemand 1 = 320 / 3 := by
    rw [g.slotWidth_def, hdem1]; change (160 : ℝ) / (3 / 2) = 320 / 3; norm_num
  have hstart0 : g.slotStart baselineUniformDemand 0 0 = 0 := g.slotStart_zero _ _
  have hend0 : g.slotEnd baselineUniformDemand 0 0 = 80 / 3 := by
    rw [g.slotEnd_eq_slotStart_add, hstart0, hW0, zero_add]
  have hstart1 : g.slotStart baselineUniformDemand 0 1 = 80 / 3 := by rw [← g.slotEnd_def, hend0]
  have hend1 : g.slotEnd baselineUniformDemand 0 1 = 400 / 3 := by
    rw [g.slotEnd_eq_slotStart_add, hstart1, hW1]; norm_num
  have hq0 := g.sortedFlow_isFeasible baselineUniformDemand 0
  have hint_Ico : ∀ a b : ℝ, IntervalIntegrable
      ((Ico a b).indicator (fun _ ↦ μ)) volume 0 (0 + 480) := fun a b ↦
    ((integrableOn_const (hs := measure_Ico_lt_top.ne) (hC := by simp)).integrable_indicator
      measurableSet_Ico).intervalIntegrable
  have hfA_int : IntervalIntegrable fA volume 0 (0 + 480) := hint_Ico 0 10
  have hfB_int : IntervalIntegrable fB volume 0 (0 + 480) := hint_Ico 27 37
  have hfA_nn : ∀ t, 0 ≤ fA t :=
    Set.indicator_nonneg fun _ _ ↦ le_of_lt baselineUniformDemand.mu_pos
  have hfB_nn : ∀ t, 0 ≤ fB t :=
    Set.indicator_nonneg fun _ _ ↦ le_of_lt baselineUniformDemand.mu_pos
  let i0 : Fin g.M := ⟨0, g.M_pos⟩
  let i1 : Fin g.M := ⟨1, by dsimp [g]; omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have hfeas : g.IsFeasibleFlow baselineUniformDemand 0 qSwap := {
    nonneg := fun i t ht ↦ by
      dsimp only [qSwap]
      split_ifs with h0 h1
      · by_cases htA : t ∈ Ico (0 : ℝ) 10
        · have hq0_eq : q0 i t = μ := by
            dsimp only [q0]
            rw [g.sortedFlow_def, h0, hstart0, hend0,
              Set.indicator_of_mem (s := Ico (0 : ℝ) (80 / 3)) ⟨htA.1, by linarith [htA.2]⟩]
          have hfA_eq : fA t = μ := Set.indicator_of_mem htA _
          linarith [hfB_nn t]
        · have hfA_eq : fA t = 0 := Set.indicator_of_notMem htA _
          linarith [hq0.nonneg i t ht, hfB_nn t]
      · by_cases htB : t ∈ Ico (27 : ℝ) 37
        · have hq0_eq : q0 i t = μ := by
            dsimp only [q0]
            rw [g.sortedFlow_def, h1, hstart1, hend1,
              Set.indicator_of_mem (s := Ico (80 / 3 : ℝ) (400 / 3))
                ⟨by linarith [htB.1], by linarith [htB.2]⟩]
          have hfB_eq : fB t = μ := Set.indicator_of_mem htB _
          linarith [hfA_nn t]
        · have hfB_eq : fB t = 0 := Set.indicator_of_notMem htB _
          linarith [hq0.nonneg i t ht, hfA_nn t]
      · exact hq0.nonneg i t ht
    integrable := fun i ↦ by
      dsimp only [qSwap]
      split_ifs
      · exact ((hq0.integrable i).sub hfA_int).add hfB_int
      · exact ((hq0.integrable i).sub hfB_int).add hfA_int
      · exact hq0.integrable i
    cap_le := fun t ht ↦ by
      have hsum : (∑ i : Fin g.M, qSwap i t) = ∑ i : Fin g.M, q0 i t := by
        have hdiff : (∑ i : Fin g.M, (qSwap i t - q0 i t)) = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin g.M)))]
          · rw [Finset.sum_pair hi01]; dsimp only [qSwap, i0, i1]
            simp only [↓reduceIte, one_ne_zero]; ring
          · intro i _ hi
            have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
            have h1 : i.1 ≠ 1 := fun h ↦
              hi (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
            dsimp only [qSwap]; rw [ite_eq_right h0, ite_eq_right h1, sub_self]
        rwa [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
      rw [hsum]; exact hq0.cap_le t ht
    demand_eq := fun i ↦ by
      have hintA : (∫ t in (0 : ℝ)..(0 + 480), fA t) = 10 * μ := by
        rw [zero_add, show fA = (Ico (0 : ℝ) 10).indicator (fun _ ↦ μ) from rfl,
          integral_indicator_Ico_const le_rfl (by norm_num) (by norm_num)]; ring
      have hintB : (∫ t in (0 : ℝ)..(0 + 480), fB t) = 10 * μ := by
        rw [zero_add, show fB = (Ico (27 : ℝ) 37).indicator (fun _ ↦ μ) from rfl,
          integral_indicator_Ico_const (by norm_num) (by norm_num) (by norm_num)]; ring
      dsimp only [qSwap]
      split_ifs
      · rw [intervalIntegral.integral_add ((hq0.integrable i).sub hfA_int) hfB_int,
          intervalIntegral.integral_sub (hq0.integrable i) hfA_int, hintA, hintB, hq0.demand_eq i]
        ring
      · rw [intervalIntegral.integral_add ((hq0.integrable i).sub hfB_int) hfA_int,
          intervalIntegral.integral_sub (hq0.integrable i) hfB_int, hintA, hintB, hq0.demand_eq i]
        ring
      · exact hq0.demand_eq i }
  have hcost_diff : ∀ t : ℝ, t ≤ 37 →
      huberCost.cost (g.slotCenter 1) t - huberCost.cost (g.slotCenter 0) t = 80 := by
    intro t ht
    rw [huberCost.cost_def, huberCost.cost_def, hs0, hs1]
    change (if |120 - t| ≤ 1 then (120 - t) ^ 2 / 2 else |120 - t| - 1 / 2) -
        (if |40 - t| ≤ 1 then (40 - t) ^ 2 / 2 else |40 - t| - 1 / 2) = 80
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  have hobj_eq : g.dsoObjective huberCost 0 qSwap = g.dsoObjective huberCost 0 q0 := by
    rw [dsoObjective_eq, dsoObjective_eq]
    have hc_int : ∀ (k : ℕ) (f : ℝ → ℝ), IntervalIntegrable f volume 0 (0 + 480) →
        IntervalIntegrable (fun t ↦ huberCost.cost (g.slotCenter k) t * f t) volume 0 (0 + 480) :=
      fun k f hf ↦ hf.continuousOn_mul (huberCost.continuous_cost_snd _).continuousOn
    have hdiff_sum : (∑ i : Fin g.M,
        ((∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i.1) t * qSwap i t) -
          (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i.1) t * q0 i t))) = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin g.M)))]
      · rw [Finset.sum_pair hi01]
        have h0_sub : (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i0.1) t *
              qSwap i0 t) -
            (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i0.1) t * q0 i0 t) =
            (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter 0) t * fB t) -
              (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter 0) t * fA t) := by
          have hfun : (fun t ↦ huberCost.cost (g.slotCenter i0.1) t * qSwap i0 t) =
              fun t ↦ huberCost.cost (g.slotCenter 0) t * q0 i0 t -
                huberCost.cost (g.slotCenter 0) t * fA t +
                huberCost.cost (g.slotCenter 0) t * fB t := by
            ext t; dsimp only [qSwap, i0]; rw [ite_eq_left rfl]; ring
          rw [hfun,
            intervalIntegral.integral_add
              ((hc_int 0 _ (hq0.integrable i0)).sub (hc_int 0 _ hfA_int)) (hc_int 0 _ hfB_int),
            intervalIntegral.integral_sub (hc_int 0 _ (hq0.integrable i0)) (hc_int 0 _ hfA_int)]
          dsimp only [i0]; ring
        have h1_sub : (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i1.1) t *
              qSwap i1 t) -
            (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i1.1) t * q0 i1 t) =
            (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter 1) t * fA t) -
              (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter 1) t * fB t) := by
          have hfun : (fun t ↦ huberCost.cost (g.slotCenter i1.1) t * qSwap i1 t) =
              fun t ↦ huberCost.cost (g.slotCenter 1) t * q0 i1 t -
                huberCost.cost (g.slotCenter 1) t * fB t +
                huberCost.cost (g.slotCenter 1) t * fA t := by
            ext t; dsimp only [qSwap, i1]; rw [ite_eq_right (by decide), ite_eq_left rfl]; ring
          rw [hfun,
            intervalIntegral.integral_add
              ((hc_int 1 _ (hq0.integrable i1)).sub (hc_int 1 _ hfB_int)) (hc_int 1 _ hfA_int),
            intervalIntegral.integral_sub (hc_int 1 _ (hq0.integrable i1)) (hc_int 1 _ hfB_int)]
          dsimp only [i1]; ring
        have hAB : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 37 →
            (∫ t in (0 : ℝ)..(0 + 480),
              huberCost.cost (g.slotCenter 1) t * (Ico a b).indicator (fun _ ↦ μ) t) -
            (∫ t in (0 : ℝ)..(0 + 480),
              huberCost.cost (g.slotCenter 0) t * (Ico a b).indicator (fun _ ↦ μ) t) =
            (b - a) * (80 * μ) := by
          intro a b ha hab hb
          rw [← intervalIntegral.integral_sub (hc_int 1 _ (hint_Ico a b))
            (hc_int 0 _ (hint_Ico a b))]
          have hfun : (fun t ↦ huberCost.cost (g.slotCenter 1) t *
                (Ico a b).indicator (fun _ ↦ μ) t -
              huberCost.cost (g.slotCenter 0) t * (Ico a b).indicator (fun _ ↦ μ) t) =
              (Ico a b).indicator (fun _ ↦ 80 * μ) := by
            ext t; by_cases ht : t ∈ Ico a b
            · simp only [Set.indicator_of_mem ht]
              rw [← sub_mul, hcost_diff t (le_trans (le_of_lt ht.2) hb)]
            · simp only [Set.indicator_of_notMem ht, mul_zero, sub_self]
          rw [hfun, zero_add, integral_indicator_Ico_const ha hab (by linarith)]
        have hA := hAB (a := 0) (b := 10) le_rfl (by norm_num) (by norm_num)
        have hB := hAB (a := 27) (b := 37) (by norm_num) (by norm_num) le_rfl
        dsimp only [fA, fB] at h0_sub h1_sub; rw [h0_sub, h1_sub]; linarith
      · intro i _ hi
        have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        have h1 : i.1 ≠ 1 := fun h ↦
          hi (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
        have heq : qSwap i = q0 i := by
          ext t; dsimp only [qSwap]; rw [ite_eq_right h0, ite_eq_right h1]
        rw [heq, sub_self]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hdiff_sum
  have hobj_pos : 0 < g.dsoObjective huberCost 0 qSwap := by
    rw [hobj_eq, dsoObjective_eq]
    have hnonneg : ∀ i : Fin g.M, 0 ≤ ∫ t in (0 : ℝ)..(0 + 480),
        huberCost.cost (g.slotCenter i.1) t * q0 i t := fun i ↦
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (huberCost.cost_nonneg _ _) (hq0.nonneg i t ht)
    have hterm0 : 40 ≤ ∫ t in (0 : ℝ)..(0 + 480),
        huberCost.cost (g.slotCenter i0.1) t * q0 i0 t := by
      have hlb : (∫ t in (0 : ℝ)..(0 + 480), (Ico (0 : ℝ) (80 / 3)).indicator (fun _ ↦ μ) t) ≤
          ∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i0.1) t * q0 i0 t := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hint_Ico 0 (80 / 3))
          ((hq0.integrable i0).continuousOn_mul (huberCost.continuous_cost_snd _).continuousOn)
          fun t _ ↦ ?_
        have hq0_eq : q0 i0 t = (Ico (0 : ℝ) (80 / 3)).indicator (fun _ ↦ μ) t := by
          dsimp only [q0, i0]; rw [g.sortedFlow_def, hstart0, hend0]
        rw [hq0_eq]
        by_cases ht : t ∈ Ico (0 : ℝ) (80 / 3)
        · rw [Set.indicator_of_mem ht]
          have hc1 : 1 ≤ huberCost.cost (g.slotCenter i0.1) t := by
            rw [huberCost.cost_def]; dsimp only [i0]; rw [hs0]
            change 1 ≤ if |40 - t| ≤ 1 then (40 - t) ^ 2 / 2 else |40 - t| - 1 / 2
            rw [abs_of_pos (by linarith [ht.2]), ite_eq_right (by linarith [ht.2])]; linarith [ht.2]
          nlinarith [baselineUniformDemand.mu_pos]
        · rw [Set.indicator_of_notMem ht, mul_zero]
      have hval : (∫ t in (0 : ℝ)..(0 + 480),
          (Ico (0 : ℝ) (80 / 3)).indicator (fun _ ↦ μ) t) = 40 := by
        rw [zero_add, integral_indicator_Ico_const le_rfl (by norm_num) (by norm_num), hmu]
        norm_num
      rwa [hval] at hlb
    have hle_sum : (∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i0.1) t * q0 i0 t) ≤
        ∑ i : Fin g.M, ∫ t in (0 : ℝ)..(0 + 480), huberCost.cost (g.slotCenter i.1) t * q0 i t :=
      Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i0)
    linarith
  have hpos0 : ∀ t ∈ Ico (27 : ℝ) 37, 0 < qSwap i0 t := fun t ht ↦ by
    dsimp only [qSwap, q0, fA, fB, i0]
    rw [ite_eq_left rfl, g.sortedFlow_def, hstart0, hend0,
      Set.indicator_of_notMem (s := Ico (0 : ℝ) (80 / 3)) (fun h ↦ by linarith [ht.1, h.2]),
      Set.indicator_of_notMem (s := Ico (0 : ℝ) 10) (fun h ↦ by linarith [ht.1, h.2]),
      Set.indicator_of_mem ht, hmu]; norm_num
  have hpos1 : ∀ t' ∈ Ico (0 : ℝ) 10, 0 < qSwap i1 t' := fun t' ht' ↦ by
    dsimp only [qSwap, q0, fA, fB, i1]
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, g.sortedFlow_def, hstart1, hend1,
      Set.indicator_of_notMem (s := Ico (80 / 3 : ℝ) (400 / 3)) (fun h ↦ by linarith [ht'.2, h.1]),
      Set.indicator_of_notMem (s := Ico (27 : ℝ) 37) (fun h ↦ by linarith [ht'.2, h.1]),
      Set.indicator_of_mem ht', hmu]; norm_num
  have hnot_ae : ¬ (∃ N ⊆ Ioc (0 : ℝ) (0 + 480), volume N = 0 ∧
      ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
        ∀ ⦃t⦄, t ∈ Ioc 0 (0 + 480) \ N → 0 < qSwap i t →
        ∀ ⦃t'⦄, t' ∈ Ioc 0 (0 + 480) \ N → 0 < qSwap j t' → t ≤ t') := by
    rintro ⟨N, _, hN0, hsort⟩
    have hex : ∀ {a b : ℝ}, a < b → ∃ x ∈ Ioo a b, x ∉ N := fun {a b} hab ↦ by
      by_contra h
      push Not at h
      have hvol : volume (Ioo a b) ≤ volume N := measure_mono h
      rw [Real.volume_Ioo, hN0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol
      linarith
    obtain ⟨t, ht, htN⟩ := hex (a := 27) (b := 37) (by norm_num)
    obtain ⟨t', ht', ht'N⟩ := hex (a := 0) (b := 10) (by norm_num)
    have hle := hsort (i := i0) (j := i1) (by decide)
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htN⟩ (hpos0 t ⟨le_of_lt ht.1, ht.2⟩)
      ⟨⟨ht'.1, by linarith [ht'.2]⟩, ht'N⟩ (hpos1 t' ⟨le_of_lt ht'.1, ht'.2⟩)
    linarith [ht.1, ht'.2]
  exact ⟨qSwap, hfeas, fun q hq ↦ by
      rw [hobj_eq]; exact g.sortedFlow_isOptimal baselineUniformDemand huberCost 0 hq,
    hobj_pos, g.strictMono_slotCenter (by omega), hpos0, hpos1, hnot_ae⟩

private lemma tent_lipschitz (c θ θ' : ℝ) :
    |max (0 : ℝ) (6 - |θ - c| / 10) - max 0 (6 - |θ' - c| / 10)| ≤
      (1 / 10) * |θ - θ'| := by
  have h1 : |max (0 : ℝ) (6 - |θ - c| / 10) - max 0 (6 - |θ' - c| / 10)| ≤
      |(6 - |θ - c| / 10) - (6 - |θ' - c| / 10)| := by
    rw [abs_le]
    have ha := le_abs_self ((6 - |θ - c| / 10) - (6 - |θ' - c| / 10))
    have hb := neg_abs_le ((6 - |θ - c| / 10) - (6 - |θ' - c| / 10))
    constructor <;>
      rcases le_total 0 (6 - |θ - c| / 10) with hL | hL <;>
      rcases le_total 0 (6 - |θ' - c| / 10) with hR | hR <;>
      simp only [max_eq_left, max_eq_right, hL, hR] <;> linarith
  have h2 : |(6 - |θ - c| / 10) - (6 - |θ' - c| / 10)| =
      (1 / 10) * |(|θ' - c| - |θ - c|)| := by
    rw [show (6 - |θ - c| / 10) - (6 - |θ' - c| / 10) = (1 / 10) * (|θ' - c| - |θ - c|) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  have htri := abs_abs_sub_abs_le_abs_sub (θ' - c) (θ - c)
  rw [sub_sub_sub_cancel_right, abs_sub_comm θ' θ] at htri
  linarith [h1, h2, mul_le_mul_of_nonneg_left htri (by norm_num : (0 : ℝ) ≤ 1 / 10)]

/-- Bimodal Lipschitz demand density on $[\theta^-, \theta^+] = [60, 420] \subseteq [0, 480]$ with
$\mu = 3/2$ and $L_\nu = 1/10$: consists of two symmetric triangular modes on $[60, 180]$ and
$[300, 420]$ (each of height $6$ and mass $360$, total mass $720$) separated by a genuine interior
zero-density plateau $[180, 300]$. Satisfies every axiom `(D1)--(D3)` of `DemandDensity`. -/
noncomputable def bimodalDemand : DemandDensity 480 where
  thetaMin := 60
  thetaMax := 420
  thetaMin_nonneg := by norm_num
  thetaMin_lt_thetaMax := by norm_num
  thetaMax_le_T := by norm_num
  nu θ := max 0 (6 - |θ - 120| / 10) + max 0 (6 - |θ - 360| / 10)
  nu_nonneg _ := add_nonneg (le_max_left 0 _) (le_max_left 0 _)
  nu_support θ hθ := by
    have hout : θ < 60 ∨ 420 < θ := by
      by_contra h
      push Not at h
      exact hθ ⟨h.1, h.2⟩
    rcases hout with hlt | hgt
    · rw [abs_of_neg (by linarith : θ - 120 < 0), abs_of_neg (by linarith : θ - 360 < 0),
        max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    · rw [abs_of_pos (by linarith : 0 < θ - 120), abs_of_pos (by linarith : 0 < θ - 360),
        max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  lipConst := 1 / 10
  lipConst_nonneg := by norm_num
  nu_lipschitz θ _ θ' _ := by
    have hzero1 : ∀ x : ℝ, 180 ≤ x → max (0 : ℝ) (6 - |x - 120| / 10) = 0 := fun x hx ↦ by
      rw [abs_of_nonneg (by linarith : 0 ≤ x - 120)]; exact max_eq_left (by linarith)
    have hzero2 : ∀ x : ℝ, x ≤ 300 → max (0 : ℝ) (6 - |x - 360| / 10) = 0 := fun x hx ↦ by
      rw [abs_of_nonpos (by linarith : x - 360 ≤ 0)]; exact max_eq_left (by linarith)
    by_cases hle : θ ≤ 300 ∧ θ' ≤ 300
    · rw [hzero2 θ hle.1, hzero2 θ' hle.2, add_zero, add_zero]
      exact tent_lipschitz 120 θ θ'
    · by_cases hge : 180 ≤ θ ∧ 180 ≤ θ'
      · rw [hzero1 θ hge.1, hzero1 θ' hge.2, zero_add, zero_add]
        exact tent_lipschitz 360 θ θ'
      · have hdist : 120 ≤ |θ - θ'| := by
          by_cases h1 : θ < 180
          · have h2 : 300 < θ' := by
              by_contra h2; exact hle ⟨by linarith, not_lt.mp h2⟩
            rw [abs_of_neg (by linarith)]; linarith
          · have h1' : 180 ≤ θ := not_lt.mp h1
            have h2 : θ' < 180 := by
              by_contra h2; exact hge ⟨h1', not_lt.mp h2⟩
            have h3 : 300 < θ := by
              by_contra h3; exact hle ⟨not_lt.mp h3, by linarith⟩
            rw [abs_of_pos (by linarith)]; linarith
        have hbd : ∀ x : ℝ, 0 ≤ max (0 : ℝ) (6 - |x - 120| / 10) +
              max 0 (6 - |x - 360| / 10) ∧
            max (0 : ℝ) (6 - |x - 120| / 10) + max 0 (6 - |x - 360| / 10) ≤ 6 := by
          intro x
          refine ⟨add_nonneg (le_max_left 0 _) (le_max_left 0 _), ?_⟩
          rcases le_total x 240 with hx | hx
          · rw [hzero2 x (by linarith), add_zero]
            exact max_le (by norm_num) (by linarith [abs_nonneg (x - 120)])
          · rw [hzero1 x (by linarith), zero_add]
            exact max_le (by norm_num) (by linarith [abs_nonneg (x - 360)])
        have hdiff_le : |(max (0 : ℝ) (6 - |θ - 120| / 10) + max 0 (6 - |θ - 360| / 10)) -
            (max 0 (6 - |θ' - 120| / 10) + max 0 (6 - |θ' - 360| / 10))| ≤ 6 :=
          abs_le.mpr ⟨by linarith [(hbd θ).1, (hbd θ').2], by linarith [(hbd θ).2, (hbd θ').1]⟩
        linarith
  mu := 3 / 2
  mu_pos := by norm_num
  binding_capacity := by
    have hcont : ∀ c : ℝ, Continuous (fun θ : ℝ ↦ max (0 : ℝ) (6 - |θ - c| / 10)) := fun c ↦
      continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).abs.div_const 10))
    have htent : ∀ {a b c : ℝ}, a < b → c = (a + b) / 2 → b - a = 120 →
        (∫ θ in a..b, max (0 : ℝ) (6 - |θ - c| / 10)) = 360 := by
      intro a b c hab hc hlen
      have hcongr : ∀ θ ∈ uIcc a b, max (0 : ℝ) (6 - |θ - c| / 10) =
          6 * (1 - 2 * |θ - (a + b) / 2| / (b - a)) := fun θ hθ ↦ by
        rw [uIcc_of_le (le_of_lt hab)] at hθ
        have habs : |θ - c| ≤ 60 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [max_eq_right (by linarith), hc, hlen]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_tent_eq hab, hlen]; norm_num
    have h1 : (∫ θ in (60 : ℝ)..420, max (0 : ℝ) (6 - |θ - 120| / 10)) = 360 := by
      have hR : (∫ θ in (180 : ℝ)..420, max (0 : ℝ) (6 - |θ - 120| / 10)) = 0 := by
        have hcongr : ∀ θ ∈ uIcc (180 : ℝ) 420, max (0 : ℝ) (6 - |θ - 120| / 10) = 0 := by
          intro θ hθ; rw [uIcc_of_le (by norm_num)] at hθ
          rw [abs_of_nonneg (by linarith [hθ.1])]; exact max_eq_left (by linarith [hθ.1])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont 120).intervalIntegrable 60 180) ((hcont 120).intervalIntegrable 180 420),
        htent (by norm_num) (by norm_num) (by norm_num), hR, add_zero]
    have h2 : (∫ θ in (60 : ℝ)..420, max (0 : ℝ) (6 - |θ - 360| / 10)) = 360 := by
      have hL : (∫ θ in (60 : ℝ)..300, max (0 : ℝ) (6 - |θ - 360| / 10)) = 0 := by
        have hcongr : ∀ θ ∈ uIcc (60 : ℝ) 300, max (0 : ℝ) (6 - |θ - 360| / 10) = 0 := by
          intro θ hθ; rw [uIcc_of_le (by norm_num)] at hθ
          rw [abs_of_nonpos (by linarith [hθ.2])]; exact max_eq_left (by linarith [hθ.2])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont 360).intervalIntegrable 60 300) ((hcont 360).intervalIntegrable 300 420),
        hL, htent (by norm_num) (by norm_num) (by norm_num), zero_add]
    rw [intervalIntegral.integral_add ((hcont 120).intervalIntegrable 60 420)
      ((hcont 360).intervalIntegrable 60 420), h1, h2]; norm_num

/-- Counterexample to strict inequality in `prop:continuous_SP` under `(C1)--(C4)` and `(D1)--(D3)`
alone: on `(bimodalDemand, baselineCost)`, positive arrival density occurs on both sides of the
interior zero-density plateau $[180, 300]$ ($\nu(120) = \nu(360) = 6 > 0$), while the distinct
reports $\theta = 200$ and $\hat{\theta} = 280$ in $[180, 300] \subset [\theta^-, \theta^+]$
receive the same arrival time and identical continuous decision cost
$C_0(280; 200) = C_0(200; 200)$. -/
theorem counterexample_prop_continuous_SP :
    0 < bimodalDemand.nu 120 ∧
    0 < bimodalDemand.nu 360 ∧
    (200 : ℝ) ∈ Icc bimodalDemand.thetaMin bimodalDemand.thetaMax ∧
    (280 : ℝ) ∈ Icc bimodalDemand.thetaMin bimodalDemand.thetaMax ∧
    (200 : ℝ) ≠ 280 ∧
    contDecisionCost bimodalDemand baselineCost.toScheduleCostBase
        (contOptStart bimodalDemand baselineCost) 280 200 =
      contDecisionCost bimodalDemand baselineCost.toScheduleCostBase
        (contOptStart bimodalDemand baselineCost) 200 200 := by
  refine ⟨by change (0 : ℝ) < max 0 (6 - |120 - 120| / 10) + max 0 (6 - |120 - 360| / 10); norm_num,
    by change (0 : ℝ) < max 0 (6 - |360 - 120| / 10) + max 0 (6 - |360 - 360| / 10); norm_num,
    by change (200 : ℝ) ∈ Icc 60 420; norm_num,
    by change (280 : ℝ) ∈ Icc 60 420; norm_num, by norm_num, ?_⟩
  have hmid : (∫ u in (200 : ℝ)..280, bimodalDemand.nu u) = 0 := by
    have hcongr : ∀ u ∈ uIcc (200 : ℝ) 280, bimodalDemand.nu u = 0 := by
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      change max (0 : ℝ) (6 - |u - 120| / 10) + max 0 (6 - |u - 360| / 10) = 0
      rw [abs_of_pos (by linarith [hu.1]), abs_of_neg (by linarith [hu.2]),
        max_eq_left (by linarith [hu.1]), max_eq_left (by linarith [hu.2]), add_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hcum_eq : bimodalDemand.cumArrivalOffset 280 = bimodalDemand.cumArrivalOffset 200 := by
    rw [bimodalDemand.cumArrivalOffset_def, bimodalDemand.cumArrivalOffset_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (bimodalDemand.intervalIntegrable_nu bimodalDemand.thetaMin 200)
      (bimodalDemand.intervalIntegrable_nu 200 280)
    rw [hmid, add_zero] at hsplit
    rw [← hsplit]
  have hsub := contDecisionCost_sub bimodalDemand baselineCost.toScheduleCostBase
    (contOptStart bimodalDemand baselineCost) 280 200
  rw [hcum_eq, intervalIntegral.integral_same] at hsub
  linarith

/-- Counterexample to the unrestricted slot-width smoothness inequality `lem:width_smoothness`:
on `baselineUniformDemand` ($L_\nu = 0$) with $M = 10$ ($\Delta = 48$), adjacent active slots
$1$ and $2$ satisfy $d(s_1) = 72 > 0$ and $d(s_2) = 96 > 0$, yet
$|W_\Delta(s_2) - W_\Delta(s_1)| = |64 - 48| = 16 > 0 = L_\nu \Delta^2 / \mu$ because slot $1$
straddles the support boundary $\theta^- = 60$. -/
theorem counterexample_lem_width_smoothness :
    let g : SlotGrid 480 := ⟨10, by omega, by norm_num⟩
    0 < g.slotDemand baselineUniformDemand 1 ∧
    0 < g.slotDemand baselineUniformDemand 2 ∧
    baselineUniformDemand.lipConst * g.delta ^ 2 / baselineUniformDemand.mu <
      |g.slotWidth baselineUniformDemand 2 - g.slotWidth baselineUniformDemand 1| := by
  let g : SlotGrid 480 := ⟨10, by omega, by norm_num⟩
  have hδ : g.delta = 48 := by rw [g.delta_def]; norm_num
  have hdem1 : g.slotDemand baselineUniformDemand 1 = 72 := by
    rw [g.slotDemand_def, g.slotLeft_def, g.slotRight_def, hδ]
    norm_num [baselineUniformDemand_integral_left (a := 48) (b := 96)
      (by norm_num) (by norm_num) (by norm_num)]
  have hdem2 : g.slotDemand baselineUniformDemand 2 = 96 := by
    rw [g.slotDemand_def, g.slotLeft_def, g.slotRight_def, hδ]
    norm_num [baselineUniformDemand_integral_mid (a := 96) (b := 144)
      (by norm_num) (by norm_num) (by norm_num)]
  have hW1 : g.slotWidth baselineUniformDemand 1 = 48 := by
    rw [g.slotWidth_def, hdem1]
    change (72 : ℝ) / (3 / 2) = 48; norm_num
  have hW2 : g.slotWidth baselineUniformDemand 2 = 64 := by
    rw [g.slotWidth_def, hdem2]
    change (96 : ℝ) / (3 / 2) = 64; norm_num
  have hlip : baselineUniformDemand.lipConst = 0 := rfl
  refine ⟨by rw [hdem1]; norm_num, by rw [hdem2]; norm_num, ?_⟩
  rw [hW1, hW2, hlip]
  norm_num

/-- Counterexample to the unrestricted positivity claim in `lem:g_concavity`: on
`(baselineUniformDemand, baselineCost)` (which satisfies all global peakedness and curvature
hypotheses of `lem:g_concavity` and `thm:eps_quadratic_global`) with $M = 7$ ($\Delta = 480/7$),
slot $0$ is active ($d(s_0) = 120/7 > 0$) yet partially filled ($W_\Delta(s_0) = 80/7 < \Delta$),
yielding $\kappa_g(s_0) = -208/245 < 0$. -/
theorem counterexample_lem_g_concavity :
    let g : SlotGrid 480 := ⟨7, by omega, by norm_num⟩
    0 < g.slotDemand baselineUniformDemand 0 ∧
    baselineUniformDemand.peakRate / baselineUniformDemand.mu < 2 ∧
    phi (baselineUniformDemand.peakRate / baselineUniformDemand.mu) <
      baselineCost.ddotMin / baselineCost.ddotMax ∧
    g.kappaG baselineUniformDemand baselineCost 0 < 0 := by
  let g : SlotGrid 480 := ⟨7, by omega, by norm_num⟩
  have hδ : g.delta = 480 / 7 := by rw [g.delta_def]; norm_num
  have hdem0 : g.slotDemand baselineUniformDemand 0 = 120 / 7 := by
    rw [g.slotDemand_def, g.slotLeft_def, g.slotRight_def, hδ]
    have hint := baselineUniformDemand_integral_left (a := 0) (b := 480 / 7)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [hint]
  have hW0 : g.slotWidth baselineUniformDemand 0 = 80 / 7 := by
    rw [g.slotWidth_def, hdem0]
    change (120 / 7 : ℝ) / (3 / 2) = 80 / 7; norm_num
  obtain ⟨hpr_mu, _, hcurv_eq, hphi_eq, _⟩ := baselineUniform_cc_regime
  refine ⟨by rw [hdem0]; norm_num, by rw [hpr_mu]; norm_num,
    by rw [hphi_eq, hcurv_eq]; norm_num, ?_⟩
  rw [g.kappaG_def, hW0, hδ]
  change 2 * (3 / 36000 : ℝ) * (80 / 7) ^ 2 -
      2 * (6 / 36000) * (80 / 7 - 480 / 7) * (2 * (80 / 7) - 480 / 7) < 0
  norm_num

end

end Papers.arxiv_2606_17400
