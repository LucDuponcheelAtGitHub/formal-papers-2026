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

public import Papers.arxiv_2606_17400.ContinuousLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact

/-!
# Efficiency Analysis of Coarse Preference Reporting

This module formalizes Section 5 (`sec:efficiency`) and Appendix B.6 (`app:proof_eff_quadratic`)
of `arXiv:2606.17400v1`:
- The continuous-report DSO benchmark cost $J^*$ (`contOptCost`, `eq:J_star_def`) and the
  preferred-time / departure-time flow identity (`eq:J_flow_identity`:
  `profileStartObj_comp_cumArrivalOffset`, `profileStartObj_id_eq_departure_integral`,
  `contOptCost_eq_departure_integral`).
- The true social schedule delay cost $J^{\mathrm{slot}}(\Delta)$ under truthful slot reporting
  (`SlotGrid.slotSocialCost`, `paper.tex:1865-1869`), its equivalence with the density-weighted
  integral of `SlotGrid.noTollCost` (`SlotGrid.slotSocialCost_eq_sum_noTollCost`), and the
  expected efficiency loss $L^*(\Delta) = J^{\mathrm{slot}}(\Delta) - J^*$
  (`SlotGrid.efficiencyLoss`, `eq:eff_loss_def`).
- Nonnegativity $L^*(\Delta) \ge 0$ (`SlotGrid.efficiencyLossAt_nonneg`,
  `SlotGrid.efficiencyLoss_nonneg`) proved via submodularity of `c.cost` on each slot.
- The $O(\Delta)$ Lipschitz baseline (`SlotGrid.efficiencyLoss_le_linear`, `subsec:eff_linear`).
- The $O(\Delta^2)$ quadratic upper bound (`thm:eff_loss_quadratic`, `eq:eff_loss_quadratic`,
  `eq:C_L_explicit`, `SlotGrid.efficiencyLoss_le_explicit`, `SlotGrid.efficiencyLoss_quadratic`)
  via fluid within-slot centroid reduction, second-order Taylor expansion, continuous start-time
  FOC cancellation, and within-slot symmetry cancellation.

## Main declarations

- `contOptCost`: continuous-report DSO benchmark social cost $J^*$.
- `profileStartObj_comp_cumArrivalOffset`, `profileStartObj_id_eq_departure_integral`,
  `contOptCost_eq_departure_integral`: preferred-time and departure-time flow identities
  (`eq:J_flow_identity`).
- `SlotGrid.slotSocialCost`, `SlotGrid.slotSocialCost_eq_sum_noTollCost`: truthful slot-based
  social cost $J^{\mathrm{slot}}(\Delta)$.
- `SlotGrid.efficiencyLossAt`, `SlotGrid.efficiencyLoss`: efficiency loss $L^*(\Delta)$.
- `SlotGrid.profileStartObj_le_slotSocialCost`, `SlotGrid.efficiencyLossAt_nonneg`,
  `SlotGrid.efficiencyLoss_nonneg`: nonnegativity $L^*(\Delta) \ge 0$.
- `SlotGrid.efficiencyLoss_le_linear`: linear $O(\Delta)$ Lipschitz baseline.
- `effLossConst`, `SlotGrid.efficiencyLoss_le_explicit`, `SlotGrid.efficiencyLoss_quadratic`:
  quadratic $O(\Delta^2)$ efficiency-loss bound with explicit constant $C_L$
  (`thm:eff_loss_quadratic`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 5 (`eq:J_star_def`, `eq:J_flow_identity`, `eq:eff_loss_def`,
  `thm:eff_loss_quadratic`, `eq:eff_loss_quadratic`, `eq:C_L_explicit`), Section 6.2
  (`paper.tex:1865-1869`), and Appendix B.6 (`app:proof_eff_quadratic`, `eq:Jslot_centroid`,
  `eq:DSO_within_slot_sym`, `eq:eff_taylor`, `eq:eff_decomp`, `eq:C_L_def`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

/-! ### Private Integration and Regularity Helpers -/

private lemma profileStartObj_eq {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) :
    profileStartObj d c θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * c.cost (θtilde θ) (a + d.cumArrivalOffset θ) := rfl

private lemma profileStartFoc_eq {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) :
    profileStartFoc d c θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax,
        d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ))) := rfl

private lemma slotCentroid_eq {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotCentroid d t₀ i = (g.slotStart d t₀ i + g.slotEnd d t₀ i) / 2 := rfl

private lemma noTollCost_of_zero {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hw : g.slotWidth d i = 0) (θ : ℝ) :
    g.noTollCost d c t₀ i θ = c.cost θ (g.slotStart d t₀ i) := by
  change (if g.slotWidth d i = 0 then c.cost θ (g.slotStart d t₀ i) else _) = _
  simp only [hw, ↓reduceIte]

private lemma continuous_cost_diag {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase) (a : ℝ) :
    Continuous (fun θ ↦ c.cost θ (a + d.cumArrivalOffset θ)) := by
  have : (fun θ ↦ c.cost θ (a + d.cumArrivalOffset θ)) =
      fun θ ↦ c.profile (θ - (a + d.cumArrivalOffset θ)) := by
    ext θ; exact c.cost_def _ _
  rw [this]
  exact c.continuous_profile.comp
    (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))

private lemma intervalIntegrable_nu_mul_continuous {T : ℝ} (d : DemandDensity T)
    {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    IntervalIntegrable (fun θ ↦ d.nu θ * f θ) volume x y := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := uIcc x y) hf.continuousOn
  rw [intervalIntegrable_iff]
  refine ((d.integrable_nu.const_mul C).integrableOn).mono'
    (d.integrable_nu.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  have hCθ := hC θ (uIoc_subset_uIcc hθ)
  rw [Real.norm_eq_abs] at hCθ ⊢
  rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
  exact mul_le_mul_of_nonneg_right hCθ (d.nu_nonneg θ)

private lemma sum_slot_integral_nu_mul {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i ∈ Finset.range g.M, ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ) =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * f θ := by
  have hint : ∀ x y, IntervalIntegrable (fun θ ↦ d.nu θ * f θ) volume x y :=
    intervalIntegrable_nu_mul_continuous d hf
  have hsplit : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ) =
        ∫ θ in (0 : ℝ)..g.slotLeft k, d.nu θ * f θ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, g.slotRight_eq_slotLeft_succ,
        intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ _)]
  have hL : (∫ θ in (0 : ℝ)..d.thetaMin, d.nu θ * f θ) = 0 := by
    rw [intervalIntegral.integral_of_le d.thetaMin_nonneg, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
    rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.2 hm.1), zero_mul]
  have hR : (∫ θ in d.thetaMax..T, d.nu θ * f θ) = 0 := by
    rw [intervalIntegral.integral_of_le d.thetaMax_le_T]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
    rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.1 hm.2), zero_mul]
  calc (∑ i ∈ Finset.range g.M, ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ)
      = ∫ θ in (0 : ℝ)..g.slotLeft g.M, d.nu θ * f θ := hsplit g.M
    _ = ∫ θ in (0 : ℝ)..T, d.nu θ * f θ := by rw [g.slotLeft_M]
    _ = ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * f θ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 d.thetaMin)
            (hint d.thetaMin T),
          ← intervalIntegral.integral_add_adjacent_intervals (hint d.thetaMin d.thetaMax)
            (hint d.thetaMax T),
          hL, hR, zero_add, add_zero]

private lemma integral_nu_mul_eq_zero_of_slotWidth_eq_zero {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) {i : ℕ} (hw : g.slotWidth d i = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ) = 0 := by
  have hd0 : (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ) = 0 := by
    rw [← g.slotDemand_def]
    rw [g.slotWidth_def, div_eq_zero_iff] at hw
    exact hw.resolve_right (ne_of_gt d.mu_pos)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (s := uIcc (g.slotLeft i) (g.slotRight i)) hf.continuousOn
  have hle : g.slotLeft i ≤ g.slotRight i := g.slotLeft_le_slotRight i
  have habs : |∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ| ≤ 0 := by
    calc |∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * f θ|
        ≤ ∫ θ in g.slotLeft i..g.slotRight i, |d.nu θ * f θ| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * C := by
          refine intervalIntegral.integral_mono_on hle
            (intervalIntegrable_nu_mul_continuous d hf _ _).abs
            ((d.intervalIntegrable_nu _ _).mul_const C) fun θ hθ ↦ ?_
          have hCθ := hC θ (by rwa [uIcc_of_le hle])
          rw [Real.norm_eq_abs] at hCθ
          rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ)]
          exact mul_le_mul_of_nonneg_left hCθ (d.nu_nonneg θ)
      _ = (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ) * C :=
          intervalIntegral.integral_mul_const C _
      _ = 0 := by rw [hd0, zero_mul]
  exact abs_nonpos_iff.mp habs

private lemma slot_integral_nu_comp_cumArrivalOffset {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (t₀ : ℝ) (i : ℕ) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * h (t₀ + d.cumArrivalOffset θ)) =
      d.mu * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, h t := by
  have hg : Continuous (fun u ↦ h (t₀ + u)) := hh.comp (continuous_const.add continuous_id)
  rw [d.integral_nu_comp_cumArrivalOffset hg (g.slotLeft_le_slotRight i),
    g.slotRight_eq_slotLeft_succ, ← g.cumSlotWidth_eq_cumArrivalOffset,
    ← g.cumSlotWidth_eq_cumArrivalOffset]
  congr 1
  have hc := intervalIntegral.integral_comp_add_left h t₀
    (a := g.cumSlotWidth d i) (b := g.cumSlotWidth d (i + 1))
  rw [g.slotEnd_def, g.slotStart_def, g.slotStart_def]
  exact hc

private lemma continuous_integral_cost_snd (c : ScheduleCostBase) (a b : ℝ) :
    Continuous (fun θ ↦ ∫ t in a..b, c.cost θ t) := by
  rcases eq_or_ne a b with rfl | hab_ne
  · simp [continuous_const]
  have hab_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab_ne.symm)
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  set M := max |a| |b|
  set K := Icc (θ₀ - 1 - M) (θ₀ + 1 + M)
  have huc : UniformContinuousOn c.profile K :=
    isCompact_Icc.uniformContinuousOn_of_continuous c.continuous_profile.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * |b - a|)) (div_pos hε (by positivity))
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun θ hθ ↦ ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  have hθ1 : |θ - θ₀| < 1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθδ : |θ - θ₀| < δ := lt_of_lt_of_le hθ (min_le_right _ _)
  have hsub : (∫ t in a..b, c.cost θ t) - (∫ t in a..b, c.cost θ₀ t) =
      ∫ t in a..b, (c.cost θ t - c.cost θ₀ t) :=
    (intervalIntegral.integral_sub (c.continuous_cost_snd θ |>.intervalIntegrable a b)
      (c.continuous_cost_snd θ₀ |>.intervalIntegrable a b)).symm
  rw [hsub]
  have hbound : ∀ t ∈ uIoc a b, ‖c.cost θ t - c.cost θ₀ t‖ ≤ ε / (2 * |b - a|) := by
    intro t ht
    have htIcc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have htM : |t| ≤ M := by
      rw [abs_le]
      rcases le_total a b with hle | hle
      · rw [uIcc_of_le hle] at htIcc
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) htIcc.1),
          le_trans htIcc.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩
      · rw [uIcc_of_ge hle] at htIcc
        exact ⟨le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le b) htIcc.1),
          le_trans htIcc.2 (le_trans (le_abs_self a) (le_max_left _ _))⟩
    have ha1 := abs_lt.mp hθ1
    have ha2 := abs_le.mp htM
    have hm1 : θ - t ∈ K := ⟨by linarith, by linarith⟩
    have hm2 : θ₀ - t ∈ K := ⟨by linarith, by linarith⟩
    have hdist : dist (θ - t) (θ₀ - t) < δ := by
      rwa [Real.dist_eq, sub_sub_sub_cancel_right]
    have hd := hδ (θ - t) hm1 (θ₀ - t) hm2 hdist
    rw [Real.norm_eq_abs, c.cost_def, c.cost_def]
    exact le_of_lt (by simpa [Real.dist_eq] using hd)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint
  calc |∫ t in a..b, (c.cost θ t - c.cost θ₀ t)|
      ≤ (ε / (2 * |b - a|)) * |b - a| := hint
    _ = ε / 2 := by field_simp [ne_of_gt hab_pos]
    _ < ε := half_lt_self hε

private lemma strictMonoOn_cumArrivalOffset_of_nu_pos {T : ℝ} (d : DemandDensity T)
    (hpos : ∀ θ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu θ) :
    StrictMonoOn d.cumArrivalOffset (Icc d.thetaMin d.thetaMax) := by
  intro a ha b hb hab
  set m := (a + b) / 2
  have hmIoo : m ∈ Ioo d.thetaMin d.thetaMax :=
    ⟨by dsimp [m]; linarith [ha.1], by dsimp [m]; linarith [hb.2]⟩
  have hpos_m : 0 < d.nu m := hpos m hmIoo
  have hcont : ContinuousOn d.nu (Icc a b) := d.continuousOn_nu.mono (Icc_subset_Icc ha.1 hb.2)
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    (d.nu m / 2) (half_pos hpos_m)
  set r := min (δ / 2) ((b - a) / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by linarith)
  have hsub : Icc (m - r) (m + r) ⊆ Icc a b := by
    intro x hx
    have hr2 : r ≤ (b - a) / 4 := min_le_right _ _
    exact ⟨by dsimp [m] at hx; linarith [hx.1], by dsimp [m] at hx; linarith [hx.2]⟩
  have hnu_ge : ∀ x ∈ Icc (m - r) (m + r), d.nu m / 2 ≤ d.nu x := by
    intro x hx
    have hdist : dist x m < δ := by
      rw [Real.dist_eq, abs_lt]
      have hr1 : r ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hx.1, hδ_pos], by linarith [hx.2, hδ_pos]⟩
    have := hδ x (hsub hx) hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hint_pos : 0 < ∫ u in a..b, d.nu u := by
    have h1 : a ≤ m - r := (hsub ⟨le_rfl, by linarith⟩).1
    have h2 : m - r ≤ m + r := by linarith
    have h3 : m + r ≤ b := (hsub ⟨by linarith, le_rfl⟩).2
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (d.intervalIntegrable_nu a (m - r)) (d.intervalIntegrable_nu (m - r) b),
      ← intervalIntegral.integral_add_adjacent_intervals
        (d.intervalIntegrable_nu (m - r) (m + r)) (d.intervalIntegrable_nu (m + r) b)]
    have hL : 0 ≤ ∫ u in a..(m - r), d.nu u :=
      intervalIntegral.integral_nonneg h1 (fun u _ ↦ d.nu_nonneg u)
    have hR : 0 ≤ ∫ u in (m + r)..b, d.nu u :=
      intervalIntegral.integral_nonneg h3 (fun u _ ↦ d.nu_nonneg u)
    have hM : (d.nu m / 2) * (2 * r) ≤ ∫ u in (m - r)..(m + r), d.nu u := by
      calc (d.nu m / 2) * (2 * r)
          = ∫ _u in (m - r)..(m + r), (d.nu m / 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in (m - r)..(m + r), d.nu u :=
            intervalIntegral.integral_mono_on h2 intervalIntegrable_const
              (d.intervalIntegrable_nu _ _) hnu_ge
    have : 0 < (d.nu m / 2) * (2 * r) := mul_pos (half_pos hpos_m) (by linarith)
    linarith
  rw [← sub_pos, d.cumArrivalOffset_sub]
  exact mul_pos (one_div_pos.mpr d.mu_pos) hint_pos

private lemma arrivalQuantile_cumArrivalOffset_of_nu_pos {T : ℝ} (d : DemandDensity T)
    (hpos : ∀ θ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu θ)
    {θ : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax) :
    arrivalQuantile d (d.cumArrivalOffset θ) = θ := by
  have hstrict := strictMonoOn_cumArrivalOffset_of_nu_pos d hpos
  have hu : d.cumArrivalOffset θ ∈ Icc 0 T :=
    ⟨d.cumArrivalOffset_nonneg θ, d.cumArrivalOffset_le_T θ⟩
  have hqIcc := arrivalQuantile_mem_Icc d hu
  refine le_antisymm (arrivalQuantile_le_of_le_cumArrivalOffset d hθ le_rfl) ?_
  by_contra hlt
  push Not at hlt
  have hFlt := hstrict hqIcc hθ hlt
  rw [cumArrivalOffset_arrivalQuantile d hu] at hFlt
  exact lt_irrefl _ hFlt

private lemma continuousOn_arrivalQuantile_of_nu_pos {T : ℝ} (d : DemandDensity T)
    (hpos : ∀ θ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu θ) :
    ContinuousOn (arrivalQuantile d) (Icc 0 T) := by
  have hstrict := strictMonoOn_cumArrivalOffset_of_nu_pos d hpos
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  set θ := arrivalQuantile d u
  have hθIcc : θ ∈ Icc d.thetaMin d.thetaMax := arrivalQuantile_mem_Icc d hu
  have hFθ : d.cumArrivalOffset θ = u := cumArrivalOffset_arrivalQuantile d hu
  have hlow : ∃ δ₁ > 0, ∀ v ∈ Icc 0 T, u - δ₁ < v → θ - ε < arrivalQuantile d v := by
    by_cases hmin : d.thetaMin < θ
    · set θ₁ := max d.thetaMin (θ - ε / 2)
      have hθ₁Icc : θ₁ ∈ Icc d.thetaMin d.thetaMax :=
        ⟨le_max_left _ _, le_trans (max_le (le_of_lt d.thetaMin_lt_thetaMax)
          (by linarith [hθIcc.2])) le_rfl⟩
      have hθ₁_lt : θ₁ < θ := max_lt hmin (by linarith)
      have hFlt : d.cumArrivalOffset θ₁ < u := hFθ ▸ hstrict hθ₁Icc hθIcc hθ₁_lt
      refine ⟨u - d.cumArrivalOffset θ₁, sub_pos.mpr hFlt, fun v hv hvu ↦ ?_⟩
      have hle := le_arrivalQuantile_of_cumArrivalOffset_lt d hv.2 (by linarith)
      have : θ - ε < θ₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hqIcc := arrivalQuantile_mem_Icc d hv
      have : θ = d.thetaMin := le_antisymm (not_lt.mp hmin) hθIcc.1
      linarith [hqIcc.1]
  have hhigh : ∃ δ₂ > 0, ∀ v ∈ Icc 0 T, v < u + δ₂ → arrivalQuantile d v < θ + ε := by
    by_cases hmax : θ < d.thetaMax
    · set θ₂ := min d.thetaMax (θ + ε / 2)
      have hθ₂Icc : θ₂ ∈ Icc d.thetaMin d.thetaMax :=
        ⟨le_trans hθIcc.1 (le_min (le_of_lt hmax) (by linarith)), min_le_left _ _⟩
      have hθ_lt : θ < θ₂ := lt_min hmax (by linarith)
      have hFlt : u < d.cumArrivalOffset θ₂ := hFθ ▸ hstrict hθIcc hθ₂Icc hθ_lt
      refine ⟨d.cumArrivalOffset θ₂ - u, sub_pos.mpr hFlt, fun v hv hvu ↦ ?_⟩
      have hle := arrivalQuantile_le_of_le_cumArrivalOffset d hθ₂Icc (by linarith)
      have : θ₂ < θ + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hqIcc := arrivalQuantile_mem_Icc d hv
      have : θ = d.thetaMax := le_antisymm hθIcc.2 (not_lt.mp hmax)
      linarith [hqIcc.2]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlow
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hhigh
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun v hv hvu ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hvu ⊢
  have h1 : u - δ₁ < v := by linarith [hvu.1, min_le_left δ₁ δ₂]
  have h2 : v < u + δ₂ := by linarith [hvu.2, min_le_right δ₁ δ₂]
  exact ⟨by linarith [hδ₁ v hv h1], by linarith [hδ₂ v hv h2]⟩

/-! ### Continuous-DSO Optimal Cost and Flow Identity (`eq:J_star_def`, `eq:J_flow_identity`) -/

/-- Optimal social cost $J^*$ of the continuous-report DSO benchmark (`eq:J_star_def`). -/
@[expose]
noncomputable def contOptCost {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) : ℝ :=
  profileStartObj d c.toScheduleCostBase id (contOptStart d c)

theorem contOptCost_def {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    contOptCost d c = profileStartObj d c.toScheduleCostBase id (contOptStart d c) := rfl

/-- General preferred-time to departure-time pushforward identity (`eq:J_flow_identity`):
for every demand density `d` and continuous arrival-time quantile map `h`,
$\int_{\theta^-}^{\theta^+} \nu(\theta)\,c(h(F(\theta)), a + F(\theta))\,d\theta =
\int_a^{a + T} \mu\,c(h(t - a), t)\,dt$. -/
theorem profileStartObj_comp_cumArrivalOffset {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    {h : ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    profileStartObj d c (fun θ ↦ h (d.cumArrivalOffset θ)) a =
      ∫ t in a..(a + T), d.mu * c.cost (h (t - a)) t := by
  rw [profileStartObj_eq]
  have hg : Continuous (fun u ↦ c.cost (h u) (a + u)) := by
    have : (fun u ↦ c.cost (h u) (a + u)) = fun u ↦ c.profile (h u - (a + u)) := by
      ext u; exact c.cost_def _ _
    rw [this]
    exact c.continuous_profile.comp (hh.sub (continuous_const.add continuous_id))
  rw [d.integral_nu_comp_cumArrivalOffset hg (le_of_lt d.thetaMin_lt_thetaMax),
    d.cumArrivalOffset_of_le_thetaMin le_rfl, d.cumArrivalOffset_of_thetaMax_le le_rfl,
    ← intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun t ↦ d.mu * c.cost (h (t - a)) t) a (a := (0 : ℝ)) (b := T)
  simp only [add_zero, add_sub_cancel_left] at hshift
  exact hshift

/-- Exact flow identity (`eq:J_flow_identity`) for any active-window start time $a$: when
$\nu > 0$ on $(\theta^-, \theta^+)$, the preferred-time social cost equals the departure-time
integral weighted by bottleneck capacity $\mu$. -/
theorem profileStartObj_id_eq_departure_integral {T : ℝ} (d : DemandDensity T)
    (c : ScheduleCostBase) (hpos : ∀ θ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu θ) (a : ℝ) :
    profileStartObj d c id a =
      ∫ t in a..(a + T), d.mu * c.cost (arrivalQuantile d (t - a)) t := by
  let h : ℝ → ℝ := fun u ↦ arrivalQuantile d (min T (max 0 u))
  have hh_cont : Continuous h := by
    refine (continuousOn_arrivalQuantile_of_nu_pos d hpos).comp_continuous
      (continuous_const.min (continuous_const.max continuous_id)) fun u ↦ ?_
    exact ⟨le_min (le_of_lt d.T_pos) (le_max_left 0 u), min_le_left T _⟩
  have hobj_eq : profileStartObj d c id a =
      profileStartObj d c (fun θ ↦ h (d.cumArrivalOffset θ)) a := by
    rw [profileStartObj_eq, profileStartObj_eq]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (le_of_lt d.thetaMin_lt_thetaMax)] at hθ
    have hu : d.cumArrivalOffset θ ∈ Icc 0 T :=
      ⟨d.cumArrivalOffset_nonneg θ, d.cumArrivalOffset_le_T θ⟩
    have hhθ : h (d.cumArrivalOffset θ) = θ := by
      dsimp [h]
      rw [max_eq_right hu.1, min_eq_right hu.2]
      exact arrivalQuantile_cumArrivalOffset_of_nu_pos d hpos hθ
    simp only [id, hhθ]
  rw [hobj_eq, profileStartObj_comp_cumArrivalOffset d c hh_cont a]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith [d.T_pos])] at ht
  have hta : t - a ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  dsimp [h]
  rw [max_eq_right hta.1, min_eq_right hta.2]

/-- Continuous-DSO flow identity (`eq:J_flow_identity`) at the optimal start time $a_0$:
$J^* = \int_{a_0}^{a_0 + T} \mu\,c(\theta_{\mathrm{inv}}(t - a_0), t)\,dt$. -/
theorem contOptCost_eq_departure_integral {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    (hpos : ∀ θ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu θ) :
    contOptCost d c =
      ∫ t in (contOptStart d c)..(contOptStart d c + T),
        d.mu * c.cost (arrivalQuantile d (t - contOptStart d c)) t :=
  profileStartObj_id_eq_departure_integral d c.toScheduleCostBase hpos (contOptStart d c)

/-! ### Slot-Based True Social Cost and Nonnegativity of Efficiency Loss -/

namespace SlotGrid

/-- True social schedule delay cost $J^{\mathrm{slot}}(\Delta)$ under truthful slot reporting
for active-window start time $t_0$ (`paper.tex:1865-1869`). -/
@[expose] noncomputable def slotSocialCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.M,
    if g.slotWidth d i = 0 then 0
    else (1 / g.slotWidth d i) *
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t

theorem slotSocialCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.slotSocialCost d c t₀ =
      ∑ i ∈ Finset.range g.M,
        if g.slotWidth d i = 0 then 0
        else (1 / g.slotWidth d i) *
          ∫ θ in g.slotLeft i..g.slotRight i,
            d.nu θ * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t := rfl

/-- Equivalence between `slotSocialCost` and the density-weighted integral of `noTollCost`
across all slots. -/
theorem slotSocialCost_eq_sum_noTollCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.slotSocialCost d c t₀ =
      ∑ i ∈ Finset.range g.M,
        ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * g.noTollCost d c t₀ i θ := by
  rw [g.slotSocialCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : g.slotWidth d i = 0
  · simp only [hw, ↓reduceIte]
    have heq : (fun θ ↦ d.nu θ * g.noTollCost d c t₀ i θ) =
        fun θ ↦ d.nu θ * c.cost θ (g.slotStart d t₀ i) := by
      ext θ; rw [noTollCost_of_zero g d c t₀ hw]
    rw [heq]
    exact (integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw (c.continuous_cost_fst _)).symm
  · simp only [hw, ↓reduceIte]
    have hw_pos : 0 < g.slotWidth d i := lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [g.noTollCost_of_pos d c t₀ hw_pos θ]
    ring

/-- Efficiency loss $J^{\mathrm{slot}}(\Delta; t_0) - J^*$ evaluated at active-window start time
$t_0$. -/
@[expose] noncomputable def efficiencyLossAt {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) : ℝ :=
  g.slotSocialCost d c.toScheduleCostBase t₀ - contOptCost d c

theorem efficiencyLossAt_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) :
    g.efficiencyLossAt d c t₀ =
      g.slotSocialCost d c.toScheduleCostBase t₀ - contOptCost d c := rfl

/-- Expected efficiency loss $L^*(\Delta) = J^{\mathrm{slot}}(\Delta) - J^*$ at the optimal
slot-DSO start time $\tilde{a}$ (`eq:eff_loss_def`). -/
@[expose] noncomputable def efficiencyLoss {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) : ℝ :=
  g.efficiencyLossAt d c (g.slotOptStart d c)

theorem efficiencyLoss_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.efficiencyLoss d c =
      g.slotSocialCost d c.toScheduleCostBase (g.slotOptStart d c) - contOptCost d c := rfl

/-- For every active-window start time $t_0$, the continuous sorted assignment achieves no higher
social schedule delay cost than the slot-averaged assignment (`eq:eff_loss_def`), proved via
submodularity of `c.cost` within each slot. -/
theorem profileStartObj_le_slotSocialCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    profileStartObj d c id t₀ ≤ g.slotSocialCost d c t₀ := by
  have hcont_diag := continuous_cost_diag d c t₀
  rw [profileStartObj_eq]
  dsimp only [id]
  rw [← sum_slot_integral_nu_mul g d hcont_diag, g.slotSocialCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hw : g.slotWidth d i = 0
  · simp only [hw, ↓reduceIte, integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw hcont_diag,
      le_rfl]
  · simp only [hw, ↓reduceIte]
    have hw_pos : 0 < g.slotWidth d i := lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
    have hd_pos : 0 < g.slotDemand d i := by
      have hmul : g.slotDemand d i = g.slotWidth d i * d.mu := by
        rw [g.slotWidth_def, div_mul_cancel₀ _ (ne_of_gt d.mu_pos)]
      rw [hmul]
      exact mul_pos hw_pos d.mu_pos
    set l := g.slotLeft i
    set r := g.slotRight i
    have hlr : l ≤ r := g.slotLeft_le_slotRight i
    set lhs := ∫ θ in l..r, d.nu θ * c.cost θ (t₀ + d.cumArrivalOffset θ)
    set rhs := (1 / g.slotWidth d i) *
      ∫ θ in l..r, d.nu θ * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t
    suffices hdiff : 0 ≤ 2 * g.slotDemand d i * (rhs - lhs) by nlinarith
    have hmul_rhs : g.slotDemand d i * rhs =
        ∫ θ in l..r, ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ)) := by
      have hcoef : g.slotDemand d i * (1 / g.slotWidth d i) = d.mu := by
        rw [g.slotWidth_def]; field_simp [ne_of_gt d.mu_pos, ne_of_gt hd_pos]
      calc g.slotDemand d i * rhs
          = d.mu * ∫ θ in l..r,
              d.nu θ * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t := by
            dsimp [rhs]; rw [← mul_assoc, hcoef]
        _ = ∫ θ in l..r,
              d.nu θ * (d.mu * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ ↦ by ring
        _ = ∫ θ in l..r,
              d.nu θ * ∫ ψ in l..r, d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [slot_integral_nu_comp_cumArrivalOffset g d t₀ i (c.continuous_cost_snd θ)]
        _ = ∫ θ in l..r, ∫ ψ in l..r,
              d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ)) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [← intervalIntegral.integral_const_mul]
    have hswap : (∫ θ in l..r, ∫ ψ in l..r,
        d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ))) =
        ∫ θ in l..r, ∫ ψ in l..r,
          d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset θ)) := by
      let μ := volume.restrict (Ioc l r)
      have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      let K : ℝ × ℝ → ℝ := fun p ↦ d.nu p.1 * (d.nu p.2 * c.cost p.1 (t₀ + d.cumArrivalOffset p.2))
      have hcont_c : Continuous (fun p : ℝ × ℝ ↦ c.cost p.1 (t₀ + d.cumArrivalOffset p.2)) := by
        have : (fun p : ℝ × ℝ ↦ c.cost p.1 (t₀ + d.cumArrivalOffset p.2)) =
            fun p ↦ c.profile (p.1 - (t₀ + d.cumArrivalOffset p.2)) := by
          ext p; exact c.cost_def _ _
        rw [this]
        exact c.continuous_profile.comp (continuous_fst.sub
          (continuous_const.add (d.continuous_cumArrivalOffset.comp continuous_snd)))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc l r ×ˢ Icc l r) hcont_c.continuousOn
      have hmeas_K : AEStronglyMeasurable K (μ.prod μ) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ d.nu p.1) (μ.prod μ) :=
          d.integrable_nu.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ d.nu p.2) (μ.prod μ) :=
          d.integrable_nu.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact h1.mul (h2.mul hcont_c.aestronglyMeasurable)
      have hint_K : Integrable K (μ.prod μ) := by
        refine (integrable_const (d.peakRate * (d.peakRate * max 0 M))).mono' hmeas_K ?_
        have hae1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc l r :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        have hae2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioc l r :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae1, hae2] with p hp1 hp2
        have hpIcc : p ∈ Icc l r ×ˢ Icc l r := ⟨Ioc_subset_Icc_self hp1, Ioc_subset_Icc_self hp2⟩
        have hMp := hM p hpIcc
        rw [Real.norm_eq_abs] at hMp ⊢
        dsimp [K]
        rw [abs_mul, abs_mul, abs_of_nonneg (d.nu_nonneg p.1), abs_of_nonneg (d.nu_nonneg p.2)]
        have hMnn : |c.cost p.1 (t₀ + d.cumArrivalOffset p.2)| ≤ max 0 M :=
          le_trans hMp (le_max_right 0 M)
        have hinner : d.nu p.2 * |c.cost p.1 (t₀ + d.cumArrivalOffset p.2)| ≤
            d.peakRate * max 0 M :=
          mul_le_mul (d.nu_le_peakRate p.2) hMnn (abs_nonneg _) (le_of_lt d.peakRate_pos)
        exact mul_le_mul (d.nu_le_peakRate p.1) hinner
          (mul_nonneg (d.nu_nonneg p.2) (abs_nonneg _)) (le_of_lt d.peakRate_pos)
      simp only [intervalIntegral.integral_of_le hlr]
      change (∫ θ, ∫ ψ, K (θ, ψ) ∂μ ∂μ) = _
      rw [MeasureTheory.integral_integral_swap hint_K]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp [K]; ring
    have hmul_lhs1 : g.slotDemand d i * lhs =
        ∫ θ in l..r, ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset θ)) := by
      calc g.slotDemand d i * lhs
          = ∫ θ in l..r, (∫ ψ in l..r, d.nu ψ) *
              (d.nu θ * c.cost θ (t₀ + d.cumArrivalOffset θ)) := by
            dsimp [lhs]; rw [g.slotDemand_def, intervalIntegral.integral_const_mul]
        _ = ∫ θ in l..r, ∫ ψ in l..r,
              d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset θ)) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
    have hmul_lhs2 : g.slotDemand d i * lhs =
        ∫ θ in l..r, ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset ψ)) := by
      calc g.slotDemand d i * lhs
          = ∫ θ in l..r, d.nu θ * lhs := by
            rw [intervalIntegral.integral_mul_const, ← g.slotDemand_def]
        _ = ∫ θ in l..r, ∫ ψ in l..r,
              d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset ψ)) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            dsimp [lhs]; rw [← intervalIntegral.integral_const_mul]
    have hint_outer1 : IntervalIntegrable
        (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ)))
        volume l r := by
      have heq : (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ))) =
          fun θ ↦ d.nu θ * (d.mu * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t) := by
        ext θ
        rw [intervalIntegral.integral_const_mul,
          slot_integral_nu_comp_cumArrivalOffset g d t₀ i (c.continuous_cost_snd θ)]
      rw [heq]
      exact intervalIntegrable_nu_mul_continuous d
        (continuous_const.mul (continuous_integral_cost_snd c _ _)) l r
    have hint_outer2 : IntervalIntegrable
        (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset θ)))
        volume l r := by
      have hcont_t : Continuous (fun t ↦ ∫ ψ in l..r, d.nu ψ * c.cost ψ t) := by
        rw [Metric.continuous_iff]
        intro t₀' ε' hε'
        set M := max |l| |r|
        set K := Icc (-M - (t₀' + 1)) (M - (t₀' - 1))
        have huc : UniformContinuousOn c.profile K :=
          isCompact_Icc.uniformContinuousOn_of_continuous c.continuous_profile.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε' / (2 * (g.slotDemand d i + 1)))
          (div_pos hε' (by linarith [hd_pos]))
        refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun t ht ↦ ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have ht1 : |t - t₀'| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
        have htδ : |t - t₀'| < δ := lt_of_lt_of_le ht (min_le_right _ _)
        have hsub : (∫ ψ in l..r, d.nu ψ * c.cost ψ t) - (∫ ψ in l..r, d.nu ψ * c.cost ψ t₀') =
            ∫ ψ in l..r, d.nu ψ * (c.cost ψ t - c.cost ψ t₀') := by
          rw [← intervalIntegral.integral_sub
            (intervalIntegrable_nu_mul_continuous d (c.continuous_cost_fst t) l r)
            (intervalIntegrable_nu_mul_continuous d (c.continuous_cost_fst t₀') l r)]
          refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
        rw [hsub]
        calc |∫ ψ in l..r, d.nu ψ * (c.cost ψ t - c.cost ψ t₀')|
            ≤ ∫ ψ in l..r, |d.nu ψ * (c.cost ψ t - c.cost ψ t₀')| :=
              intervalIntegral.abs_integral_le_integral_abs hlr
          _ ≤ ∫ ψ in l..r, d.nu ψ * (ε' / (2 * (g.slotDemand d i + 1))) := by
              refine intervalIntegral.integral_mono_on hlr
                (intervalIntegrable_nu_mul_continuous d
                  ((c.continuous_cost_fst t).sub (c.continuous_cost_fst t₀')) l r).abs
                ((d.intervalIntegrable_nu l r).mul_const _) fun ψ hψ ↦ ?_
              have hψM : |ψ| ≤ M := by
                rw [abs_le]
                exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le l) hψ.1),
                  le_trans hψ.2 (le_trans (le_abs_self r) (le_max_right _ _))⟩
              have ha1 := abs_lt.mp ht1
              have ha2 := abs_le.mp hψM
              have hm1 : ψ - t ∈ K := ⟨by linarith, by linarith⟩
              have hm2 : ψ - t₀' ∈ K := ⟨by linarith, by linarith⟩
              have hdist : dist (ψ - t) (ψ - t₀') < δ := by
                rw [Real.dist_eq, show (ψ - t) - (ψ - t₀') = -(t - t₀') by ring, abs_neg]
                exact htδ
              have hd := hδ (ψ - t) hm1 (ψ - t₀') hm2 hdist
              rw [abs_mul, abs_of_nonneg (d.nu_nonneg ψ), c.cost_def, c.cost_def]
              exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq] using hd))
                (d.nu_nonneg ψ)
          _ = g.slotDemand d i * (ε' / (2 * (g.slotDemand d i + 1))) := by
              rw [intervalIntegral.integral_mul_const, ← g.slotDemand_def]
          _ < ε' := by
              have hdiv : g.slotDemand d i / (2 * (g.slotDemand d i + 1)) < 1 := by
                rw [div_lt_one (by linarith [hd_pos])]; linarith [hd_pos]
              calc g.slotDemand d i * (ε' / (2 * (g.slotDemand d i + 1)))
                  = (g.slotDemand d i / (2 * (g.slotDemand d i + 1))) * ε' := by ring
                _ < 1 * ε' := mul_lt_mul_of_pos_right hdiv hε'
                _ = ε' := one_mul ε'
      have heq : (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset θ))) =
          fun θ ↦ d.nu θ * ∫ ψ in l..r, d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset θ) := by
        ext θ; rw [intervalIntegral.integral_const_mul]
      rw [heq]
      exact intervalIntegrable_nu_mul_continuous d
        (hcont_t.comp (continuous_const.add d.continuous_cumArrivalOffset)) l r
    have hint_outer3 : IntervalIntegrable
        (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset θ)))
        volume l r := by
      have heq : (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset θ))) =
          fun θ ↦ d.nu θ * (g.slotDemand d i * c.cost θ (t₀ + d.cumArrivalOffset θ)) := by
        ext θ
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
          ← g.slotDemand_def]
      rw [heq]
      exact intervalIntegrable_nu_mul_continuous d (continuous_const.mul hcont_diag) l r
    have hint_outer4 : IntervalIntegrable
        (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset ψ)))
        volume l r := by
      have heq : (fun θ ↦ ∫ ψ in l..r, d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset ψ))) =
          fun θ ↦ d.nu θ * lhs := by
        ext θ; rw [intervalIntegral.integral_const_mul]
      rw [heq]
      exact (d.intervalIntegrable_nu l r).mul_const lhs
    have hcomb : 2 * g.slotDemand d i * (rhs - lhs) =
        ∫ θ in l..r, ∫ ψ in l..r, d.nu θ * d.nu ψ *
          (c.cost θ (t₀ + d.cumArrivalOffset ψ) + c.cost ψ (t₀ + d.cumArrivalOffset θ) -
            c.cost θ (t₀ + d.cumArrivalOffset θ) - c.cost ψ (t₀ + d.cumArrivalOffset ψ)) := by
      have h2 : 2 * g.slotDemand d i * (rhs - lhs) =
          (g.slotDemand d i * rhs + g.slotDemand d i * rhs) -
            (g.slotDemand d i * lhs + g.slotDemand d i * lhs) := by ring
      have hR := congrArg₂ (· + ·) hmul_rhs (hmul_rhs.trans hswap)
      have hL := congrArg₂ (· + ·) hmul_lhs1 hmul_lhs2
      rw [h2, hR, hL,
        ← intervalIntegral.integral_add hint_outer1 hint_outer2,
        ← intervalIntegral.integral_add hint_outer3 hint_outer4,
        ← intervalIntegral.integral_sub (hint_outer1.add hint_outer2) (hint_outer3.add hint_outer4)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hi1 : IntervalIntegrable
          (fun ψ ↦ d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset ψ))) volume l r :=
        (intervalIntegrable_nu_mul_continuous d
          ((c.continuous_cost_snd θ).comp (continuous_const.add d.continuous_cumArrivalOffset))
          l r).const_mul _
      have hi2 : IntervalIntegrable
          (fun ψ ↦ d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset θ))) volume l r :=
        (intervalIntegrable_nu_mul_continuous d
          (c.continuous_cost_fst (t₀ + d.cumArrivalOffset θ)) l r).const_mul _
      have hi3 : IntervalIntegrable
          (fun ψ ↦ d.nu θ * (d.nu ψ * c.cost θ (t₀ + d.cumArrivalOffset θ))) volume l r :=
        ((d.intervalIntegrable_nu l r).mul_const _).const_mul _
      have hi4 : IntervalIntegrable
          (fun ψ ↦ d.nu θ * (d.nu ψ * c.cost ψ (t₀ + d.cumArrivalOffset ψ))) volume l r :=
        (intervalIntegrable_nu_mul_continuous d hcont_diag l r).const_mul _
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add hi3 hi4,
        ← intervalIntegral.integral_sub (hi1.add hi2) (hi3.add hi4)]
      refine intervalIntegral.integral_congr fun ψ _ ↦ by ring
    rw [hcomb]
    refine intervalIntegral.integral_nonneg hlr fun θ _ ↦ ?_
    refine intervalIntegral.integral_nonneg hlr fun ψ _ ↦ ?_
    refine mul_nonneg (mul_nonneg (d.nu_nonneg θ) (d.nu_nonneg ψ)) ?_
    rcases le_total θ ψ with hθψ | hψθ
    · have hF := d.monotone_cumArrivalOffset hθψ
      have hsm := c.cost_submodular hθψ (show t₀ + d.cumArrivalOffset θ ≤
        t₀ + d.cumArrivalOffset ψ by linarith)
      linarith
    · have hF := d.monotone_cumArrivalOffset hψθ
      have hsm := c.cost_submodular hψθ (show t₀ + d.cumArrivalOffset ψ ≤
        t₀ + d.cumArrivalOffset θ by linarith)
      linarith

/-- Nonnegativity of efficiency loss at every active-window start time $t_0$. -/
theorem efficiencyLossAt_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) :
    0 ≤ g.efficiencyLossAt d c t₀ := by
  rw [g.efficiencyLossAt_def, contOptCost_def]
  have h1 := contOptStart_le d c t₀
  have h2 := g.profileStartObj_le_slotSocialCost d c.toScheduleCostBase t₀
  linarith

/-- Nonnegativity of expected efficiency loss $L^*(\Delta) \ge 0$ (`eq:eff_loss_def`). -/
theorem efficiencyLoss_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    0 ≤ g.efficiencyLoss d c :=
  g.efficiencyLossAt_nonneg d c (g.slotOptStart d c)

/-! ### Linear $O(\Delta)$ Lipschitz Baseline (`subsec:eff_linear`) -/

/-- Baseline $O(\Delta)$ efficiency-loss upper bound (`subsec:eff_linear`): using Lipschitz
regularity of the schedule delay profile alone, there exists $C_{\mathrm{lin}} > 0$ depending
only on $(T, d, c)$ such that $L^*(\Delta) \le N \cdot C_{\mathrm{lin}} \cdot \Delta$ for every
uniform slot grid. -/
theorem efficiencyLoss_le_linear {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    ∃ C_lin > 0, ∀ g : SlotGrid T, g.efficiencyLoss d c ≤ d.totalMass * C_lin * g.delta := by
  obtain ⟨L, hL_pos, hL⟩ := c.toScheduleCostBase.exists_lipschitz_on_Icc (-(5 / 2 * T)) (5 / 2 * T)
  refine ⟨L * (1 / 2 + d.peakRate / d.mu),
    mul_pos hL_pos (by linarith [div_pos d.peakRate_pos d.mu_pos]), fun g ↦ ?_⟩
  set a₀ := contOptStart d c
  set a₁ := g.slotOptStart d c
  set K := L * (1 / 2 + d.peakRate / d.mu) * g.delta
  have hΔa : |a₁ - a₀| ≤ g.delta / 2 := g.abs_slotOptStart_sub_contOptStart_le d c
  have ha₀ : a₀ ∈ Icc (-T) T := contOptStart_mem_Icc d c
  have hδT : g.delta ≤ T := by
    rw [g.delta_def]
    exact div_le_self (le_of_lt d.T_pos) (by exact_mod_cast g.M_pos)
  have hcont_diag := continuous_cost_diag d c.toScheduleCostBase a₀
  rw [g.efficiencyLoss_def, contOptCost_def, profileStartObj_eq]
  change g.slotSocialCost d c.toScheduleCostBase a₁ -
      (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) ≤ _
  rw [← sum_slot_integral_nu_mul g d hcont_diag, g.slotSocialCost_def, ← Finset.sum_sub_distrib]
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_eq]
  calc (∑ i ∈ Finset.range g.M,
        ((if g.slotWidth d i = 0 then 0
          else (1 / g.slotWidth d i) *
            ∫ θ in g.slotLeft i..g.slotRight i,
              d.nu θ * ∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
          ∫ θ in g.slotLeft i..g.slotRight i,
            d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)))
      ≤ ∑ i ∈ Finset.range g.M, g.slotDemand d i * K := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiM : i < g.M := Finset.mem_range.mp hi
        by_cases hw : g.slotWidth d i = 0
        · simp only [hw, ↓reduceIte, integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw hcont_diag,
            sub_self]
          have hd0 : g.slotDemand d i = 0 := by
            rw [g.slotWidth_def, div_eq_zero_iff] at hw
            exact hw.resolve_right (ne_of_gt d.mu_pos)
          rw [hd0, zero_mul]
        · simp only [hw, ↓reduceIte]
          have hw_pos : 0 < g.slotWidth d i :=
            lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
          have hlr : g.slotLeft i ≤ g.slotRight i := g.slotLeft_le_slotRight i
          have hrew : (1 / g.slotWidth d i) *
              (∫ θ in g.slotLeft i..g.slotRight i,
                d.nu θ * ∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
              (∫ θ in g.slotLeft i..g.slotRight i,
                d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) =
              ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ *
                ((1 / g.slotWidth d i) *
                  (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
                  c.cost θ (a₀ + d.cumArrivalOffset θ)) := by
            rw [← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_sub
                ((intervalIntegrable_nu_mul_continuous d
                  (continuous_integral_cost_snd c.toScheduleCostBase _ _) _ _).const_mul _)
                (intervalIntegrable_nu_mul_continuous d hcont_diag _ _)]
            refine intervalIntegral.integral_congr fun θ _ ↦ by ring
          rw [hrew]
          calc (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ *
                ((1 / g.slotWidth d i) *
                  (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
                  c.cost θ (a₀ + d.cumArrivalOffset θ)))
              ≤ ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * K := by
                refine intervalIntegral.integral_mono_on hlr
                  (intervalIntegrable_nu_mul_continuous d
                    ((continuous_const.mul
                      (continuous_integral_cost_snd c.toScheduleCostBase _ _)).sub hcont_diag)
                    _ _)
                  ((d.intervalIntegrable_nu _ _).mul_const K) fun θ hθ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ (d.nu_nonneg θ)
                have hθIcc : θ ∈ Icc 0 T := by
                  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg i) (le_of_lt g.delta_pos)) hθ.1,
                    le_trans hθ.2 ?_⟩
                  calc g.slotRight i = ((i + 1 : ℕ) : ℝ) * g.delta := g.slotRight_def i
                    _ ≤ (g.M : ℝ) * g.delta :=
                        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hiM)
                          (le_of_lt g.delta_pos)
                    _ = T := g.M_mul_delta
                have hpt : ∀ t ∈ Icc (g.slotStart d a₁ i) (g.slotEnd d a₁ i),
                    c.cost θ t - c.cost θ (a₀ + d.cumArrivalOffset θ) ≤ K := by
                  intro t ht
                  have hFθ_lo : d.cumArrivalOffset (g.slotLeft i) ≤ d.cumArrivalOffset θ :=
                    d.monotone_cumArrivalOffset hθ.1
                  have hFθ_hi : d.cumArrivalOffset θ ≤ d.cumArrivalOffset (g.slotRight i) :=
                    d.monotone_cumArrivalOffset hθ.2
                  have ht_lo : d.cumArrivalOffset (g.slotLeft i) ≤ t - a₁ := by
                    have := ht.1
                    rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset] at this
                    linarith
                  have ht_hi : t - a₁ ≤ d.cumArrivalOffset (g.slotRight i) := by
                    have := ht.2
                    rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
                      ← g.slotRight_eq_slotLeft_succ] at this
                    linarith
                  have hW_eq : d.cumArrivalOffset (g.slotRight i) -
                      d.cumArrivalOffset (g.slotLeft i) = g.slotWidth d i := by
                    rw [g.slotRight_eq_slotLeft_succ, ← g.slotWidth_eq_cumArrivalOffset_sub]
                  have hdist_F : |(t - a₁) - d.cumArrivalOffset θ| ≤
                      (d.peakRate / d.mu) * g.delta :=
                    le_trans (abs_le.mpr ⟨by linarith, by linarith⟩)
                      (g.slotWidth_le_peakRatio_mul_delta d i)
                  have hdist_t : |t - (a₀ + d.cumArrivalOffset θ)| ≤
                      (1 / 2 + d.peakRate / d.mu) * g.delta := by
                    calc |t - (a₀ + d.cumArrivalOffset θ)|
                        = |(a₁ - a₀) + ((t - a₁) - d.cumArrivalOffset θ)| := by ring_nf
                      _ ≤ |a₁ - a₀| + |(t - a₁) - d.cumArrivalOffset θ| := abs_add_le _ _
                      _ ≤ g.delta / 2 + (d.peakRate / d.mu) * g.delta := add_le_add hΔa hdist_F
                      _ = (1 / 2 + d.peakRate / d.mu) * g.delta := by ring
                  have hball1 : θ - t ∈ Icc (-(5 / 2 * T)) (5 / 2 * T) := by
                    have h1 : 0 ≤ t - a₁ := le_trans (d.cumArrivalOffset_nonneg _) ht_lo
                    have h2 : t - a₁ ≤ T := le_trans ht_hi (d.cumArrivalOffset_le_T _)
                    have ha1 := abs_le.mp hΔa
                    exact ⟨by linarith [hθIcc.1, ha₀.2], by linarith [hθIcc.2, ha₀.1]⟩
                  have hball2 :
                      θ - (a₀ + d.cumArrivalOffset θ) ∈ Icc (-(5 / 2 * T)) (5 / 2 * T) := by
                    have h1 := d.cumArrivalOffset_nonneg θ
                    have h2 := d.cumArrivalOffset_le_T θ
                    exact ⟨by linarith [hθIcc.1, ha₀.2], by linarith [hθIcc.2, ha₀.1]⟩
                  have hlip := hL _ hball1 _ hball2
                  have harg : |(θ - t) - (θ - (a₀ + d.cumArrivalOffset θ))| =
                      |t - (a₀ + d.cumArrivalOffset θ)| := by
                    rw [show (θ - t) - (θ - (a₀ + d.cumArrivalOffset θ)) =
                      -(t - (a₀ + d.cumArrivalOffset θ)) by ring, abs_neg]
                  rw [harg] at hlip
                  calc c.cost θ t - c.cost θ (a₀ + d.cumArrivalOffset θ)
                      ≤ |c.profile (θ - t) - c.profile (θ - (a₀ + d.cumArrivalOffset θ))| := by
                        rw [c.cost_def, c.cost_def]; exact le_abs_self _
                    _ ≤ L * |t - (a₀ + d.cumArrivalOffset θ)| := hlip
                    _ ≤ L * ((1 / 2 + d.peakRate / d.mu) * g.delta) :=
                        mul_le_mul_of_nonneg_left hdist_t (le_of_lt hL_pos)
                    _ = K := by dsimp [K]; ring
                have hint_c : (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) ≤
                    g.slotWidth d i * (c.cost θ (a₀ + d.cumArrivalOffset θ) + K) := by
                  calc (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t)
                      ≤ ∫ _t in g.slotStart d a₁ i..g.slotEnd d a₁ i,
                          (c.cost θ (a₀ + d.cumArrivalOffset θ) + K) :=
                        intervalIntegral.integral_mono_on (g.slotStart_le_slotEnd d a₁ i)
                          ((c.continuous_cost_snd θ).intervalIntegrable _ _)
                          intervalIntegrable_const (fun t ht ↦ by linarith [hpt t ht])
                    _ = g.slotWidth d i * (c.cost θ (a₀ + d.cumArrivalOffset θ) + K) := by
                        rw [intervalIntegral.integral_const, smul_eq_mul, g.slotEnd_sub_slotStart]
                have hdiv : (1 / g.slotWidth d i) *
                    (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) ≤
                    c.cost θ (a₀ + d.cumArrivalOffset θ) + K := by
                  calc (1 / g.slotWidth d i) *
                        (∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t)
                      ≤ (1 / g.slotWidth d i) *
                          (g.slotWidth d i * (c.cost θ (a₀ + d.cumArrivalOffset θ) + K)) :=
                        mul_le_mul_of_nonneg_left hint_c (one_div_nonneg.mpr (le_of_lt hw_pos))
                    _ = c.cost θ (a₀ + d.cumArrivalOffset θ) + K := by
                        field_simp [ne_of_gt hw_pos]
                linarith
            _ = g.slotDemand d i * K := by
                rw [intervalIntegral.integral_mul_const, ← g.slotDemand_def]
    _ = d.totalMass * (L * (1 / 2 + d.peakRate / d.mu)) * g.delta := by
        rw [← Finset.sum_mul, htot]; dsimp [K]; ring

end SlotGrid

/-! ### Quadratic $O(\Delta^2)$ Upper Bound (`thm:eff_loss_quadratic`, `eq:C_L_explicit`) -/

/-- Explicit $\Delta$-independent quadratic efficiency-loss constant $C_L$ (`eq:C_L_explicit`,
Appendix B.6 Steps 1--4), combining the Taylor remainder, within-slot cross sum, and fluid
within-slot uniform variance $\frac{1}{24} \ddot{c}_{\max} (\nu^{\mathrm{peak}}/\mu)^2$. -/
@[expose]
noncomputable def effLossConst {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) : ℝ :=
  (1 / 8) * c.ddotMax * (1 + d.peakRate / d.mu) ^ 2 +
    (1 / 4) * c.ddotMax * (1 + d.peakRate / d.mu) * (d.peakRate / d.mu) +
    (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2

theorem effLossConst_def {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    effLossConst d c =
      (1 / 8) * c.ddotMax * (1 + d.peakRate / d.mu) ^ 2 +
        (1 / 4) * c.ddotMax * (1 + d.peakRate / d.mu) * (d.peakRate / d.mu) +
        (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2 := rfl

theorem effLossConst_pos {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    0 < effLossConst d c := by
  have h1 : 0 < c.ddotMax := c.ddotMax_pos d.T_pos
  have h2 : 0 < d.peakRate / d.mu := div_pos d.peakRate_pos d.mu_pos
  rw [effLossConst_def]
  positivity

namespace SlotGrid

private lemma integral_sub_midpoint_zero (a b : ℝ) :
    (∫ t in a..b, (t - (a + b) / 2)) = 0 := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x ↦ (x - (a + b) / 2) ^ 2 / 2) (t - (a + b) / 2) t := by
    intro t _
    have hp : HasDerivAt (fun x : ℝ ↦ (x - (a + b) / 2) ^ 2)
        (2 * (t - (a + b) / 2) ^ 1 * 1) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 2 (t - (a + b) / 2)).comp t ((hasDerivAt_id t).sub_const ((a + b) / 2))
    convert hp.div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring

private lemma integral_sq_sub_midpoint (a b : ℝ) :
    (∫ t in a..b, (t - (a + b) / 2) ^ 2) = (b - a) ^ 3 / 12 := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x ↦ (x - (a + b) / 2) ^ 3 / 3) ((t - (a + b) / 2) ^ 2) t := by
    intro t _
    have hp : HasDerivAt (fun x : ℝ ↦ (x - (a + b) / 2) ^ 3)
        (3 * (t - (a + b) / 2) ^ (3 - 1) * 1) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 3 (t - (a + b) / 2)).comp t ((hasDerivAt_id t).sub_const ((a + b) / 2))
    convert hp.div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)]
  ring

private lemma slot_centroid_reduction_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) (i : ℕ)
    (hdev : ∀ θ ∈ Icc (g.slotLeft i) (g.slotRight i) ∩ Icc d.thetaMin d.thetaMax,
      ∀ t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i), θ - t ∈ Icc (-T) T) :
    (if g.slotWidth d i = 0 then 0
      else (1 / g.slotWidth d i) *
        ∫ θ in g.slotLeft i..g.slotRight i,
          d.nu θ * ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t) ≤
      (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * c.cost θ (g.slotCentroid d t₀ i)) +
        (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 * g.slotDemand d i := by
  by_cases hw : g.slotWidth d i = 0
  · simp only [hw, ↓reduceIte,
      integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw (c.continuous_cost_fst _)]
    have hd0 : g.slotDemand d i = 0 := by
      rw [g.slotWidth_def, div_eq_zero_iff] at hw
      exact hw.resolve_right (ne_of_gt d.mu_pos)
    rw [hd0, mul_zero, add_zero]
  · simp only [hw, ↓reduceIte]
    have hw_pos : 0 < g.slotWidth d i := lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
    set a := g.slotStart d t₀ i
    set b := g.slotEnd d t₀ i
    set τ := g.slotCentroid d t₀ i
    have hτ : τ = (a + b) / 2 := slotCentroid_eq g d t₀ i
    have hab : a ≤ b := g.slotStart_le_slotEnd d t₀ i
    have hba : b - a = g.slotWidth d i := g.slotEnd_sub_slotStart d t₀ i
    have hW_le : g.slotWidth d i ≤ (d.peakRate / d.mu) * g.delta :=
      g.slotWidth_le_peakRatio_mul_delta d i
    have hpt : ∀ θ ∈ Icc (g.slotLeft i) (g.slotRight i) ∩ Icc d.thetaMin d.thetaMax,
        (1 / g.slotWidth d i) * (∫ t in a..b, c.cost θ t) ≤
        c.cost θ τ + (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 := by
      intro θ hθ
      have hτ_mem : τ ∈ Icc a b := by rw [hτ]; exact ⟨by linarith, by linarith⟩
      have hθτ_mem : θ - τ ∈ Icc (-T) T := hdev θ hθ τ hτ_mem
      have hquad : ∀ t ∈ Icc a b, c.cost θ t ≤ c.cost θ τ - c.profileDeriv (θ - τ) * (t - τ) +
          (c.ddotMax / 2) * (t - τ) ^ 2 := by
        intro t ht
        have htay := (c.profile_taylor_bounds hθτ_mem (hdev θ hθ t ht)).2
        have hdiff : (θ - t) - (θ - τ) = -(t - τ) := by ring
        rw [hdiff, neg_sq] at htay
        rw [c.cost_def, c.cost_def]
        linarith
      have hint_rhs : IntervalIntegrable
          (fun t ↦ c.cost θ τ - c.profileDeriv (θ - τ) * (t - τ) +
            (c.ddotMax / 2) * (t - τ) ^ 2) volume a b :=
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).add
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable
          a b
      have hmono := intervalIntegral.integral_mono_on hab
        ((c.continuous_cost_snd θ).intervalIntegrable a b) hint_rhs (fun t ht ↦ hquad t ht)
      have heval : (∫ t in a..b, (c.cost θ τ - c.profileDeriv (θ - τ) * (t - τ) +
          (c.ddotMax / 2) * (t - τ) ^ 2)) =
          g.slotWidth d i * c.cost θ τ + (c.ddotMax / 2) * (g.slotWidth d i ^ 3 / 12) := by
        have h1 : IntervalIntegrable
            (fun t ↦ c.cost θ τ - c.profileDeriv (θ - τ) * (t - τ)) volume a b :=
          (continuous_const.sub (continuous_const.mul
            (continuous_id.sub continuous_const))).intervalIntegrable a b
        have h1b : IntervalIntegrable
            (fun t ↦ c.profileDeriv (θ - τ) * (t - τ)) volume a b :=
          (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
        have h2 : IntervalIntegrable (fun t ↦ (c.ddotMax / 2) * (t - τ) ^ 2) volume a b :=
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
            a b
        rw [intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_sub intervalIntegrable_const h1b,
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hτ, integral_sub_midpoint_zero a b, integral_sq_sub_midpoint a b, hba]
        ring
      have hdiv : (1 / g.slotWidth d i) * (∫ t in a..b, c.cost θ t) ≤
          c.cost θ τ + (1 / 24) * c.ddotMax * g.slotWidth d i ^ 2 := by
        calc (1 / g.slotWidth d i) * (∫ t in a..b, c.cost θ t)
            ≤ (1 / g.slotWidth d i) *
                (g.slotWidth d i * c.cost θ τ + (c.ddotMax / 2) * (g.slotWidth d i ^ 3 / 12)) :=
              mul_le_mul_of_nonneg_left (heval ▸ hmono) (one_div_nonneg.mpr (le_of_lt hw_pos))
          _ = c.cost θ τ + (1 / 24) * c.ddotMax * g.slotWidth d i ^ 2 := by
              field_simp [ne_of_gt hw_pos]; ring
      have hWsq : g.slotWidth d i ^ 2 ≤ (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 := by
        have := mul_le_mul hW_le hW_le (le_of_lt hw_pos)
          (mul_nonneg (div_nonneg (le_of_lt d.peakRate_pos) (le_of_lt d.mu_pos))
            (le_of_lt g.delta_pos))
        linarith [show ((d.peakRate / d.mu) * g.delta) * ((d.peakRate / d.mu) * g.delta) =
          (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 by ring,
          show g.slotWidth d i * g.slotWidth d i = g.slotWidth d i ^ 2 by ring]
      have hcoeff : 0 ≤ (1 / 24 : ℝ) * c.ddotMax := by linarith [c.ddotMax_pos g.T_pos]
      nlinarith
    rw [← intervalIntegral.integral_const_mul]
    have hrew : (∫ θ in g.slotLeft i..g.slotRight i,
        (1 / g.slotWidth d i) * (d.nu θ * ∫ t in a..b, c.cost θ t)) =
        ∫ θ in g.slotLeft i..g.slotRight i,
          d.nu θ * ((1 / g.slotWidth d i) * ∫ t in a..b, c.cost θ t) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hrew]
    set Cvar := (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2
    calc (∫ θ in g.slotLeft i..g.slotRight i,
          d.nu θ * ((1 / g.slotWidth d i) * ∫ t in a..b, c.cost θ t))
        ≤ ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * (c.cost θ τ + Cvar) := by
          refine intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
            (intervalIntegrable_nu_mul_continuous d
              (continuous_const.mul (continuous_integral_cost_snd c.toScheduleCostBase a b)) _ _)
            (intervalIntegrable_nu_mul_continuous d ((c.continuous_cost_fst τ).add continuous_const)
              _ _)
            fun θ hθ ↦ ?_
          by_cases hsupp : θ ∈ Icc d.thetaMin d.thetaMax
          · exact mul_le_mul_of_nonneg_left (hpt θ ⟨hθ, hsupp⟩) (d.nu_nonneg θ)
          · simp only [d.nu_support θ hsupp, zero_mul, le_refl]
      _ = (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * c.cost θ τ) +
            Cvar * g.slotDemand d i := by
          have hadd : (fun θ ↦ d.nu θ * (c.cost θ τ + Cvar)) =
              fun θ ↦ d.nu θ * c.cost θ τ + d.nu θ * Cvar := by ext θ; ring
          rw [hadd, intervalIntegral.integral_add
            (intervalIntegrable_nu_mul_continuous d (c.continuous_cost_fst τ) _ _)
            ((d.intervalIntegrable_nu _ _).mul_const Cvar),
            intervalIntegral.integral_mul_const, ← g.slotDemand_def, mul_comm Cvar]

/-- Quadratic upper bound on expected efficiency loss with explicit constant $C_L$
(`thm:eff_loss_quadratic`, `eq:C_L_explicit`, Appendix B.6 Steps 1--4): there exists $\Delta_0 > 0$
depending only on $(T, d, c)$ such that $L^*(\Delta) \le N \cdot C_L \cdot \Delta^2$ for every
uniform slot grid with $\Delta \le \Delta_0$. -/
theorem efficiencyLoss_le_explicit {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      g.efficiencyLoss d c ≤ d.totalMass * effLossConst d c * g.delta ^ 2 := by
  obtain ⟨M_gap, hM_lt, hM_bd⟩ := contOptStart_gap_lt_T d c
  set ρ := d.peakRate / d.mu
  have hρ_pos : 0 < ρ := div_pos d.peakRate_pos d.mu_pos
  set Δ₀ := (T - M_gap) / (1 + ρ)
  have hΔ₀_pos : 0 < Δ₀ := div_pos (sub_pos.mpr hM_lt) (by linarith)
  refine ⟨Δ₀, hΔ₀_pos, fun g hδ ↦ ?_⟩
  set a₀ := contOptStart d c
  set a₁ := g.slotOptStart d c
  set Δa := a₁ - a₀
  have hΔa : |Δa| ≤ g.delta / 2 := g.abs_slotOptStart_sub_contOptStart_le d c
  have hδ_gap : (1 / 2 + ρ) * g.delta ≤ T - M_gap := by
    have h1 : (1 / 2 + ρ) * g.delta ≤ (1 + ρ) * g.delta := by nlinarith [g.delta_pos]
    have h2 : (1 + ρ) * g.delta ≤ (1 + ρ) * Δ₀ :=
      mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : (1 + ρ) * Δ₀ = T - M_gap := by
      dsimp [Δ₀]
      have hne : 1 + ρ ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hcont_diag := continuous_cost_diag d c.toScheduleCostBase a₀
  have hcont_foc : Continuous (fun θ ↦ -c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) :=
    (c.continuous_profileDeriv.comp
      (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg
  have hfoc_sum : (∑ i ∈ Finset.range g.M,
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) = 0 := by
    rw [sum_slot_integral_nu_mul g d hcont_foc, ← profileStartFoc_eq]
    exact contOptStart_foc d c
  set C_tay := (1 / 8) * c.ddotMax * (1 + ρ) ^ 2 * g.delta ^ 2
  set C_cross := (1 / 4) * c.ddotMax * (1 + ρ) * ρ * g.delta ^ 2
  set C_var := (1 / 24) * c.ddotMax * ρ ^ 2 * g.delta ^ 2
  have hslot_bound : ∀ i : ℕ,
      (if g.slotWidth d i = 0 then 0
        else (1 / g.slotWidth d i) *
          ∫ θ in g.slotLeft i..g.slotRight i,
            d.nu θ * ∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
        (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) ≤
      Δa * (∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
        (C_tay + C_cross + C_var) * g.slotDemand d i := by
    intro i
    set l := g.slotLeft i
    set r := g.slotRight i
    have hlr : l ≤ r := g.slotLeft_le_slotRight i
    by_cases hne : (Icc l r ∩ Icc d.thetaMin d.thetaMax).Nonempty
    · obtain ⟨θ_act, hθ_act_lr, hθ_act_supp⟩ := hne
      have hdev_t : ∀ θ ∈ Icc l r ∩ Icc d.thetaMin d.thetaMax,
          ∀ t ∈ Icc (g.slotStart d a₁ i) (g.slotEnd d a₁ i), θ - t ∈ Icc (-T) T := by
        intro θ ⟨hθ_lr, hθ_supp⟩ t ht
        set τc := a₀ + d.cumArrivalOffset θ
        have hFθ_lo : d.cumArrivalOffset l ≤ d.cumArrivalOffset θ :=
          d.monotone_cumArrivalOffset hθ_lr.1
        have hFθ_hi : d.cumArrivalOffset θ ≤ d.cumArrivalOffset r :=
          d.monotone_cumArrivalOffset hθ_lr.2
        have ht_lo : d.cumArrivalOffset l ≤ t - a₁ := by
          have := ht.1
          rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset] at this
          linarith
        have ht_hi : t - a₁ ≤ d.cumArrivalOffset r := by
          have := ht.2
          rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
            ← g.slotRight_eq_slotLeft_succ] at this
          linarith
        have hW_eq : d.cumArrivalOffset (g.slotRight i) - d.cumArrivalOffset (g.slotLeft i) =
            g.slotWidth d i := by
          rw [g.slotRight_eq_slotLeft_succ, ← g.slotWidth_eq_cumArrivalOffset_sub]
        have hdist_F : |(t - a₁) - d.cumArrivalOffset θ| ≤ ρ * g.delta := by
          dsimp only [l, r] at ht_lo ht_hi hFθ_lo hFθ_hi
          exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩)
            (g.slotWidth_le_peakRatio_mul_delta d i)
        have hdist_t : |t - τc| ≤ (1 / 2 + ρ) * g.delta := by
          calc |t - τc| = |Δa + ((t - a₁) - d.cumArrivalOffset θ)| := by
                dsimp [τc, Δa]; ring_nf
            _ ≤ |Δa| + |(t - a₁) - d.cumArrivalOffset θ| := abs_add_le _ _
            _ ≤ g.delta / 2 + ρ * g.delta := add_le_add hΔa hdist_F
            _ = (1 / 2 + ρ) * g.delta := by ring
        have hθτc : |θ - τc| ≤ M_gap := hM_bd θ hθ_supp
        have habs : |θ - t| ≤ T := by
          calc |θ - t| = |(θ - τc) + (τc - t)| := by ring_nf
            _ ≤ |θ - τc| + |τc - t| := abs_add_le _ _
            _ = |θ - τc| + |t - τc| := by rw [abs_sub_comm τc t]
            _ ≤ M_gap + (1 / 2 + ρ) * g.delta := add_le_add hθτc hdist_t
            _ ≤ T := by linarith
        exact abs_le.mp habs
      have hstep1 := g.slot_centroid_reduction_le d c a₁ i hdev_t
      set τ₀ := g.slotCentroid d a₀ i
      set τ₁ := g.slotCentroid d a₁ i
      have hτ_shift : τ₁ = τ₀ + Δa := by
        simp only [τ₁, τ₀, slotCentroid_eq, g.slotEnd_def, g.slotStart_def]
        dsimp [Δa]; ring
      have hW_le : g.slotWidth d i ≤ ρ * g.delta := g.slotWidth_le_peakRatio_mul_delta d i
      have hsym_zero : (∫ θ in l..r, d.nu θ * (τ₀ - (a₀ + d.cumArrivalOffset θ))) = 0 := by
        have hh : Continuous (fun t ↦ τ₀ - t) := continuous_const.sub continuous_id
        change (∫ θ in g.slotLeft i..g.slotRight i, d.nu θ * (τ₀ - (a₀ + d.cumArrivalOffset θ))) = 0
        rw [slot_integral_nu_comp_cumArrivalOffset g d a₀ i hh]
        have hneg : (∫ t in g.slotStart d a₀ i..g.slotEnd d a₀ i, (τ₀ - t)) =
            -(∫ t in g.slotStart d a₀ i..g.slotEnd d a₀ i, (t - τ₀)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
        rw [hneg]
        dsimp only [τ₀]
        rw [slotCentroid_eq, integral_sub_midpoint_zero, neg_zero, mul_zero]
      set fp_mid := -c.profileDeriv (g.slotCenter i - τ₀)
      have hmid_mem : g.slotCenter i - τ₀ ∈ Icc (-T) T := by
        set τc_act := a₀ + d.cumArrivalOffset θ_act
        have hτc_lo : g.slotStart d a₀ i ≤ τc_act := by
          rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset]
          linarith [d.monotone_cumArrivalOffset hθ_act_lr.1]
        have hτc_hi : τc_act ≤ g.slotEnd d a₀ i := by
          rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
            ← g.slotRight_eq_slotLeft_succ]
          linarith [d.monotone_cumArrivalOffset hθ_act_lr.2]
        have hW_eq : g.slotEnd d a₀ i - g.slotStart d a₀ i = g.slotWidth d i :=
          g.slotEnd_sub_slotStart d a₀ i
        have hdist_τ : |τ₀ - τc_act| ≤ ρ * g.delta / 2 := by
          have h1 : |τ₀ - τc_act| ≤ g.slotWidth d i / 2 := by
            dsimp only [τ₀]
            rw [slotCentroid_eq, abs_le]
            exact ⟨by linarith, by linarith⟩
          linarith
        have hdist_θ : |θ_act - g.slotCenter i| ≤ g.delta / 2 := by
          dsimp only [l, r] at hθ_act_lr
          rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add] at hθ_act_lr
          rw [abs_le]
          exact ⟨by linarith [hθ_act_lr.1], by linarith [hθ_act_lr.2]⟩
        have hdist_arg : |(θ_act - τc_act) - (g.slotCenter i - τ₀)| ≤ (1 + ρ) * g.delta / 2 := by
          calc |(θ_act - τc_act) - (g.slotCenter i - τ₀)|
              = |(θ_act - g.slotCenter i) + (τ₀ - τc_act)| := by ring_nf
            _ ≤ |θ_act - g.slotCenter i| + |τ₀ - τc_act| := abs_add_le _ _
            _ ≤ g.delta / 2 + ρ * g.delta / 2 := add_le_add hdist_θ hdist_τ
            _ = (1 + ρ) * g.delta / 2 := by ring
        have hhalf : (1 + ρ) * g.delta / 2 ≤ (1 / 2 + ρ) * g.delta := by nlinarith [g.delta_pos]
        have habs : |g.slotCenter i - τ₀| ≤ T := by
          calc |g.slotCenter i - τ₀|
              = |(θ_act - τc_act) + ((g.slotCenter i - τ₀) - (θ_act - τc_act))| := by ring_nf
            _ ≤ |θ_act - τc_act| + |(g.slotCenter i - τ₀) - (θ_act - τc_act)| :=
                abs_add_le _ _
            _ = |θ_act - τc_act| + |(θ_act - τc_act) - (g.slotCenter i - τ₀)| := by
                rw [abs_sub_comm (g.slotCenter i - τ₀)]
            _ ≤ M_gap + (1 / 2 + ρ) * g.delta := add_le_add (hM_bd θ_act hθ_act_supp) (by linarith)
            _ ≤ T := by linarith
        exact abs_le.mp habs
      have hpt : ∀ θ ∈ Icc l r ∩ Icc d.thetaMin d.thetaMax,
          c.cost θ τ₁ - c.cost θ (a₀ + d.cumArrivalOffset θ) ≤
            Δa * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) +
              fp_mid * (τ₀ - (a₀ + d.cumArrivalOffset θ)) + (C_tay + C_cross) := by
        intro θ ⟨hθ_lr, hθ_supp⟩
        set τc := a₀ + d.cumArrivalOffset θ
        have hτc_lo : g.slotStart d a₀ i ≤ τc := by
          rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset]
          linarith [d.monotone_cumArrivalOffset hθ_lr.1]
        have hτc_hi : τc ≤ g.slotEnd d a₀ i := by
          rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
            ← g.slotRight_eq_slotLeft_succ]
          linarith [d.monotone_cumArrivalOffset hθ_lr.2]
        have hW_eq : g.slotEnd d a₀ i - g.slotStart d a₀ i = g.slotWidth d i :=
          g.slotEnd_sub_slotStart d a₀ i
        have hdist_τ : |τ₀ - τc| ≤ ρ * g.delta / 2 := by
          have h1 : |τ₀ - τc| ≤ g.slotWidth d i / 2 := by
            dsimp only [τ₀]
            rw [slotCentroid_eq, abs_le]
            exact ⟨by linarith, by linarith⟩
          linarith
        have hdist_tot : |Δa + (τ₀ - τc)| ≤ (1 + ρ) * g.delta / 2 := by
          calc |Δa + (τ₀ - τc)| ≤ |Δa| + |τ₀ - τc| := abs_add_le _ _
            _ ≤ g.delta / 2 + ρ * g.delta / 2 := add_le_add hΔa hdist_τ
            _ = (1 + ρ) * g.delta / 2 := by ring
        have hrem : (c.ddotMax / 2) * (Δa + (τ₀ - τc)) ^ 2 ≤ C_tay := by
          have hsq : (Δa + (τ₀ - τc)) ^ 2 ≤ ((1 + ρ) * g.delta / 2) ^ 2 := by
            rw [← sq_abs (Δa + (τ₀ - τc))]
            exact pow_le_pow_left₀ (abs_nonneg _) hdist_tot 2
          calc (c.ddotMax / 2) * (Δa + (τ₀ - τc)) ^ 2
              ≤ (c.ddotMax / 2) * ((1 + ρ) * g.delta / 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq
                  (div_nonneg (le_of_lt (c.ddotMax_pos g.T_pos)) (by norm_num))
            _ = C_tay := by dsimp [C_tay]; ring
        have hdist_θ : |θ - g.slotCenter i| ≤ g.delta / 2 := by
          dsimp only [l, r] at hθ_lr
          rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add] at hθ_lr
          rw [abs_le]
          exact ⟨by linarith [hθ_lr.1], by linarith [hθ_lr.2]⟩
        have hdist_arg : |(θ - τc) - (g.slotCenter i - τ₀)| ≤ (1 + ρ) * g.delta / 2 := by
          calc |(θ - τc) - (g.slotCenter i - τ₀)|
              = |(θ - g.slotCenter i) + (τ₀ - τc)| := by ring_nf
            _ ≤ |θ - g.slotCenter i| + |τ₀ - τc| := abs_add_le _ _
            _ ≤ g.delta / 2 + ρ * g.delta / 2 := add_le_add hdist_θ hdist_τ
            _ = (1 + ρ) * g.delta / 2 := by ring
        have hθτc_mem : θ - τc ∈ Icc (-T) T :=
          abs_le.mp (le_trans (hM_bd θ hθ_supp) (le_of_lt hM_lt))
        have hθτ1_mem : θ - τ₁ ∈ Icc (-T) T := by
          have hτ1_int : τ₁ ∈ Icc (g.slotStart d a₁ i) (g.slotEnd d a₁ i) := by
            have hab := g.slotStart_le_slotEnd d a₁ i
            dsimp only [τ₁]; rw [slotCentroid_eq]; exact ⟨by linarith, by linarith⟩
          exact hdev_t θ ⟨hθ_lr, hθ_supp⟩ τ₁ hτ1_int
        have hlip_fp : |(-c.profileDeriv (θ - τc)) - fp_mid| ≤
            c.ddotMax * ((1 + ρ) * g.delta / 2) := by
          have hl := c.abs_profileDeriv_sub_le hmid_mem hθτc_mem
          have hneg : |(-c.profileDeriv (θ - τc)) - fp_mid| =
              |c.profileDeriv (θ - τc) - c.profileDeriv (g.slotCenter i - τ₀)| := by
            dsimp [fp_mid]
            rw [show -c.profileDeriv (θ - τc) - -c.profileDeriv (g.slotCenter i - τ₀) =
              -(c.profileDeriv (θ - τc) - c.profileDeriv (g.slotCenter i - τ₀)) by ring, abs_neg]
          rw [hneg]
          exact le_trans hl (mul_le_mul_of_nonneg_left hdist_arg (le_of_lt (c.ddotMax_pos g.T_pos)))
        have hcross : ((-c.profileDeriv (θ - τc)) - fp_mid) * (τ₀ - τc) ≤ C_cross := by
          calc ((-c.profileDeriv (θ - τc)) - fp_mid) * (τ₀ - τc)
              ≤ |((-c.profileDeriv (θ - τc)) - fp_mid) * (τ₀ - τc)| := le_abs_self _
            _ = |(-c.profileDeriv (θ - τc)) - fp_mid| * |τ₀ - τc| := abs_mul _ _
            _ ≤ (c.ddotMax * ((1 + ρ) * g.delta / 2)) * (ρ * g.delta / 2) :=
                mul_le_mul hlip_fp hdist_τ (abs_nonneg _)
                  (mul_nonneg (le_of_lt (c.ddotMax_pos g.T_pos))
                    (div_nonneg (mul_nonneg (by linarith) (le_of_lt g.delta_pos)) (by norm_num)))
            _ = C_cross := by dsimp [C_cross]; ring
        have htay := (c.profile_taylor_bounds hθτc_mem hθτ1_mem).2
        have hdiff : (θ - τ₁) - (θ - τc) = -(Δa + (τ₀ - τc)) := by rw [hτ_shift]; ring
        rw [hdiff, neg_sq] at htay
        rw [c.cost_def, c.cost_def]
        linarith
      have hstep23 : (∫ θ in l..r, d.nu θ * c.cost θ τ₁) -
          (∫ θ in l..r, d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) ≤
          Δa * (∫ θ in l..r, d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
            (C_tay + C_cross) * g.slotDemand d i := by
        have hsub : (∫ θ in l..r, d.nu θ * c.cost θ τ₁) -
            (∫ θ in l..r, d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) =
            ∫ θ in l..r, d.nu θ * (c.cost θ τ₁ - c.cost θ (a₀ + d.cumArrivalOffset θ)) := by
          rw [← intervalIntegral.integral_sub
            (intervalIntegrable_nu_mul_continuous d (c.continuous_cost_fst τ₁) l r)
            (intervalIntegrable_nu_mul_continuous d hcont_diag l r)]
          refine intervalIntegral.integral_congr fun θ _ ↦ by ring
        rw [hsub]
        have hcont_sym : Continuous (fun θ ↦ τ₀ - (a₀ + d.cumArrivalOffset θ)) :=
          continuous_const.sub (continuous_const.add d.continuous_cumArrivalOffset)
        have hcont_rhs : Continuous (fun θ ↦
            Δa * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) +
              fp_mid * (τ₀ - (a₀ + d.cumArrivalOffset θ)) + (C_tay + C_cross)) :=
          ((continuous_const.mul hcont_foc).add (continuous_const.mul hcont_sym)).add
            continuous_const
        calc (∫ θ in l..r, d.nu θ * (c.cost θ τ₁ - c.cost θ (a₀ + d.cumArrivalOffset θ)))
            ≤ ∫ θ in l..r, d.nu θ *
                (Δa * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) +
                  fp_mid * (τ₀ - (a₀ + d.cumArrivalOffset θ)) + (C_tay + C_cross)) := by
              refine intervalIntegral.integral_mono_on hlr
                (intervalIntegrable_nu_mul_continuous d
                  ((c.continuous_cost_fst τ₁).sub hcont_diag) l r)
                (intervalIntegrable_nu_mul_continuous d hcont_rhs l r) fun θ hθ ↦ ?_
              by_cases hsupp : θ ∈ Icc d.thetaMin d.thetaMax
              · exact mul_le_mul_of_nonneg_left (hpt θ ⟨hθ, hsupp⟩) (d.nu_nonneg θ)
              · simp only [d.nu_support θ hsupp, zero_mul, le_refl]
          _ = Δa * (∫ θ in l..r, d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
                fp_mid * (∫ θ in l..r, d.nu θ * (τ₀ - (a₀ + d.cumArrivalOffset θ))) +
                (C_tay + C_cross) * g.slotDemand d i := by
              have hdecomp : (fun θ ↦ d.nu θ *
                  (Δa * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) +
                    fp_mid * (τ₀ - (a₀ + d.cumArrivalOffset θ)) + (C_tay + C_cross))) =
                  fun θ ↦
                    (Δa * (d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
                      fp_mid * (d.nu θ * (τ₀ - (a₀ + d.cumArrivalOffset θ)))) +
                      (C_tay + C_cross) * d.nu θ := by ext θ; ring
              have hi1 : IntervalIntegrable
                  (fun θ ↦ Δa * (d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))))
                  volume l r := (intervalIntegrable_nu_mul_continuous d hcont_foc l r).const_mul Δa
              have hi2 : IntervalIntegrable
                  (fun θ ↦ fp_mid * (d.nu θ * (τ₀ - (a₀ + d.cumArrivalOffset θ)))) volume l r :=
                (intervalIntegrable_nu_mul_continuous d hcont_sym l r).const_mul fp_mid
              have hi3 : IntervalIntegrable (fun θ ↦ (C_tay + C_cross) * d.nu θ) volume l r :=
                (d.intervalIntegrable_nu l r).const_mul (C_tay + C_cross)
              have hdem : (∫ θ in l..r, d.nu θ) = g.slotDemand d i := rfl
              rw [hdecomp, intervalIntegral.integral_add (hi1.add hi2) hi3,
                intervalIntegral.integral_add hi1 hi2,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const_mul, hdem]
          _ = Δa * (∫ θ in l..r, d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
                (C_tay + C_cross) * g.slotDemand d i := by
              rw [hsym_zero, mul_zero, add_zero]
      have hvar : (1 / 24) * c.ddotMax * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 = C_var := rfl
      rw [hvar] at hstep1
      linarith
    · have hnu0 : ∀ θ ∈ Icc l r, d.nu θ = 0 := fun θ hθ ↦
        d.nu_support θ fun hsupp ↦ hne ⟨θ, hθ, hsupp⟩
      have hdem0 : g.slotDemand d i = 0 := by
        rw [g.slotDemand_def]
        have hcongr : (∫ θ in l..r, d.nu θ) = ∫ _θ in l..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
          rw [uIcc_of_le hlr] at hθ
          exact hnu0 θ hθ
        rw [hcongr, intervalIntegral.integral_zero]
      have hw0 : g.slotWidth d i = 0 := by rw [g.slotWidth_def, hdem0, zero_div]
      dsimp only [l, r]
      rw [ite_eq_left hw0,
        integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw0 hcont_diag,
        integral_nu_mul_eq_zero_of_slotWidth_eq_zero g d hw0 hcont_foc, hdem0]
      norm_num
  rw [g.efficiencyLoss_def, contOptCost_def, profileStartObj_eq]
  change g.slotSocialCost d c.toScheduleCostBase a₁ -
      (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)) ≤ _
  rw [← sum_slot_integral_nu_mul g d hcont_diag, g.slotSocialCost_def, ← Finset.sum_sub_distrib]
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_eq]
  calc (∑ i ∈ Finset.range g.M,
        ((if g.slotWidth d i = 0 then 0
          else (1 / g.slotWidth d i) *
            ∫ θ in g.slotLeft i..g.slotRight i,
              d.nu θ * ∫ t in g.slotStart d a₁ i..g.slotEnd d a₁ i, c.cost θ t) -
          ∫ θ in g.slotLeft i..g.slotRight i,
            d.nu θ * c.cost θ (a₀ + d.cumArrivalOffset θ)))
      ≤ ∑ i ∈ Finset.range g.M,
          (Δa * (∫ θ in g.slotLeft i..g.slotRight i,
            d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
            (C_tay + C_cross + C_var) * g.slotDemand d i) :=
        Finset.sum_le_sum fun i _ ↦ hslot_bound i
    _ = Δa * (∑ i ∈ Finset.range g.M, ∫ θ in g.slotLeft i..g.slotRight i,
          d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) +
          (C_tay + C_cross + C_var) * (∑ i ∈ Finset.range g.M, g.slotDemand d i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = d.totalMass * effLossConst d c * g.delta ^ 2 := by
        rw [hfoc_sum, mul_zero, zero_add, htot, effLossConst_def]
        dsimp [C_tay, C_cross, C_var, ρ]
        ring

/-- Quadratic upper bound on expected efficiency loss (`thm:eff_loss_quadratic`,
`eq:eff_loss_quadratic`): there exists $C_L > 0$ depending only on the primitives $(T, d, c)$
such that $L^*(\Delta) \le N C_L \Delta^2$ for every uniform slot grid. -/
theorem efficiencyLoss_quadratic {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    ∃ C_L > 0, ∀ g : SlotGrid T, g.efficiencyLoss d c ≤ d.totalMass * C_L * g.delta ^ 2 := by
  obtain ⟨C_lin, hC_lin_pos, hlin⟩ := efficiencyLoss_le_linear d c
  obtain ⟨Δ₀, hΔ₀_pos, hexp⟩ := efficiencyLoss_le_explicit d c
  refine ⟨max (effLossConst d c) (C_lin / Δ₀),
    lt_of_lt_of_le (effLossConst_pos d c) (le_max_left _ _), fun g ↦ ?_⟩
  have hnonneg : 0 ≤ d.totalMass := le_of_lt d.totalMass_pos
  have hsq : 0 ≤ g.delta ^ 2 := sq_nonneg g.delta
  by_cases hδ : g.delta ≤ Δ₀
  · have h1 := hexp g hδ
    have h2 : d.totalMass * effLossConst d c * g.delta ^ 2 ≤
        d.totalMass * max (effLossConst d c) (C_lin / Δ₀) * g.delta ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hnonneg) hsq
    linarith
  · have hδ_gt : Δ₀ < g.delta := lt_of_not_ge hδ
    have h1 := hlin g
    have h2 : g.delta ≤ g.delta ^ 2 / Δ₀ := by
      have : Δ₀ * g.delta ≤ g.delta * g.delta :=
        mul_le_mul_of_nonneg_right (le_of_lt hδ_gt) (le_of_lt g.delta_pos)
      rw [le_div_iff₀ hΔ₀_pos]
      linarith [show g.delta * g.delta = g.delta ^ 2 by ring]
    have h3 : d.totalMass * C_lin * g.delta ≤ d.totalMass * (C_lin / Δ₀) * g.delta ^ 2 := by
      have hcoef : 0 ≤ d.totalMass * C_lin :=
        mul_nonneg hnonneg (le_of_lt hC_lin_pos)
      calc d.totalMass * C_lin * g.delta
          ≤ d.totalMass * C_lin * (g.delta ^ 2 / Δ₀) := mul_le_mul_of_nonneg_left h2 hcoef
        _ = d.totalMass * (C_lin / Δ₀) * g.delta ^ 2 := by ring
    have h4 : d.totalMass * (C_lin / Δ₀) * g.delta ^ 2 ≤
        d.totalMass * max (effLossConst d c) (C_lin / Δ₀) * g.delta ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hnonneg) hsq
    linarith

end SlotGrid

end

end Papers.arxiv_2606_17400
