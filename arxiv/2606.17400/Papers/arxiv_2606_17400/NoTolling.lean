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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Role of Tolling: Persistence of Misreporting Incentives Without Tolls

This module formalizes Section 7.2 (`subsec:role_of_tolling`, `eq:cost_NP`, `eq:eps_NP_def`,
`prop:NP_lower_bound`, `eq:eps_NP_bound`) and Appendix B.7 (`app:proof_NP_lower_bound`) of
`arXiv:2606.17400v1`:
- The no-toll strategyproofness parameter $\varepsilon^{*,\mathrm{NT}}(\Delta)$
  (`SlotGrid.noTollEpsParam`, `eq:eps_NP_def`), its nonnegativity
  (`SlotGrid.noTollEpsParam_nonneg`), and its pointwise domination over every misreporting gain
  (`SlotGrid.le_noTollEpsParam`).
- Persistence of a strictly positive $\Delta$-independent misreporting incentive
  $\varepsilon^{*,\mathrm{NT}}(\Delta) \ge c_0 > 0$ for all sufficiently small $\Delta$:
  - `SlotGrid.noTollEpsParam_lower_bound_of_contOptStart`: at the optimal slot-DSO start time
    `g.slotOptStart d c`, for any type $\theta_0 \in [\theta^-, \theta^+] \cap [a_0, a_0 + T]$
    experiencing nonzero continuous schedule delay $a_0 + F(\theta_0) \ne \theta_0$.
  - `SlotGrid.noTollEpsParam_lower_bound_of_peakRate_gt_mu`: unconditionally for every demand
    density with congested peak $\nu^{\mathrm{peak}} > \mu$ (`prop:NP_lower_bound`), proving the
    existence of an active-window type with nonzero continuous schedule delay.
  - `SlotGrid.noTollEpsParam_lower_bound_of_offset` and
    `SlotGrid.noTollEpsParam_lower_bound_of_uniform_centered`: fixed-start-time and symmetric
    uniform-density local-margin lower bounds matching `paper.tex:3324-3376`.

## Main declarations

- `SlotGrid.noTollEpsParam`, `SlotGrid.noTollEpsParam_def`: no-toll strategyproofness parameter
  $\varepsilon^{*,\mathrm{NT}}(\Delta)$ (`eq:eps_NP_def`).
- `SlotGrid.noTollEpsParam_nonneg`, `SlotGrid.le_noTollEpsParam`: basic supremum bounds.
- `SlotGrid.noTollEpsParam_lower_bound_of_contOptStart`: lower bound from any active-window type
  with nonzero continuous schedule delay at `contOptStart d c`.
- `SlotGrid.noTollEpsParam_lower_bound_of_peakRate_gt_mu`: persistence of misreporting incentive
  without tolling for any congested demand density $\nu^{\mathrm{peak}} > \mu$
  (`prop:NP_lower_bound`).
- `SlotGrid.noTollEpsParam_lower_bound_of_offset`,
  `SlotGrid.noTollEpsParam_lower_bound_of_uniform_centered`: fixed-start-time and centered
  uniform-density margin formulas (`paper.tex:3324-3376`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 7.2 (`subsec:role_of_tolling`, `eq:cost_NP`, `eq:eps_NP_def`,
  `prop:NP_lower_bound`, `eq:eps_NP_bound`) and Appendix B.7 (`app:proof_NP_lower_bound`,
  `paper.tex:3302-3386`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter

public section

/-! ### Private Helper Lemmas -/

private lemma profileStartFoc_eq {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) :
    profileStartFoc d c θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax,
        d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ))) := rfl

private lemma noTollCost_of_zero {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hw : g.slotWidth d i = 0) (θ : ℝ) :
    g.noTollCost d c t₀ i θ = c.cost θ (g.slotStart d t₀ i) := by
  change (if g.slotWidth d i = 0 then c.cost θ (g.slotStart d t₀ i) else _) = _
  simp only [hw, ↓reduceIte]

private lemma noTollCost_le_of_forall_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ U : ℝ)
    (hU : ∀ t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i), c.cost θ t ≤ U) :
    g.noTollCost d c t₀ i θ ≤ U := by
  by_cases hw : g.slotWidth d i = 0
  · rw [noTollCost_of_zero g d c t₀ hw]
    exact hU _ ⟨le_rfl, g.slotStart_le_slotEnd d t₀ i⟩
  · have hw_pos : 0 < g.slotWidth d i := lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
    rw [g.noTollCost_of_pos d c t₀ hw_pos]
    have hint : (∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t) ≤
        g.slotWidth d i * U := by
      calc (∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t)
          ≤ ∫ _t in g.slotStart d t₀ i..g.slotEnd d t₀ i, U :=
            intervalIntegral.integral_mono_on (g.slotStart_le_slotEnd d t₀ i)
              ((c.continuous_cost_snd θ).intervalIntegrable _ _) intervalIntegrable_const hU
        _ = g.slotWidth d i * U := by
            rw [intervalIntegral.integral_const, smul_eq_mul, g.slotEnd_sub_slotStart]
    calc (1 / g.slotWidth d i) * (∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t)
        ≤ (1 / g.slotWidth d i) * (g.slotWidth d i * U) :=
          mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr (le_of_lt hw_pos))
      _ = U := by field_simp [ne_of_gt hw_pos]

private lemma le_noTollCost_of_forall_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ L : ℝ)
    (hL : ∀ t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i), L ≤ c.cost θ t) :
    L ≤ g.noTollCost d c t₀ i θ := by
  by_cases hw : g.slotWidth d i = 0
  · rw [noTollCost_of_zero g d c t₀ hw]
    exact hL _ ⟨le_rfl, g.slotStart_le_slotEnd d t₀ i⟩
  · have hw_pos : 0 < g.slotWidth d i := lt_of_le_of_ne (g.slotWidth_nonneg d i) (Ne.symm hw)
    rw [g.noTollCost_of_pos d c t₀ hw_pos]
    have hint : g.slotWidth d i * L ≤
        ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t := by
      calc g.slotWidth d i * L
          = ∫ _t in g.slotStart d t₀ i..g.slotEnd d t₀ i, L := by
            rw [intervalIntegral.integral_const, smul_eq_mul, g.slotEnd_sub_slotStart]
        _ ≤ ∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t :=
            intervalIntegral.integral_mono_on (g.slotStart_le_slotEnd d t₀ i)
              intervalIntegrable_const ((c.continuous_cost_snd θ).intervalIntegrable _ _) hL
    calc L = (1 / g.slotWidth d i) * (g.slotWidth d i * L) := by field_simp [ne_of_gt hw_pos]
      _ ≤ (1 / g.slotWidth d i) * (∫ t in g.slotStart d t₀ i..g.slotEnd d t₀ i, c.cost θ t) :=
          mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr (le_of_lt hw_pos))

private lemma exists_subinterval_ge_of_continuousOn {f : ℝ → ℝ} {a b x m : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hcont : ContinuousOn f (Icc a b)) (hfx : m < f x) :
    ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ ∀ y ∈ Icc u v, (f x + m) / 2 ≤ f y := by
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont x hx ((f x - m) / 2) (by linarith)
  set u := max a (x - δ / 2)
  set v := min b (x + δ / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  refine ⟨u, v, le_max_left a _, huv, min_le_left b _, fun y hy ↦ ?_⟩
  have hyIcc : y ∈ Icc a b := ⟨le_trans (le_max_left a _) hy.1, le_trans hy.2 (min_le_left b _)⟩
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x - δ / 2 ≤ y := le_trans (le_max_right a _) hy.1
    have h2 : y ≤ x + δ / 2 := le_trans hy.2 (min_le_right b _)
    exact ⟨by linarith, by linarith⟩
  have hnear := hδ y hyIcc hdist
  rw [Real.dist_eq, abs_lt] at hnear
  linarith [hnear.1]

private lemma contOptStart_mem_support_window {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    contOptStart d c ∈ Icc (d.thetaMin - T) d.thetaMax := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hnu_int : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ) = d.totalMass := by
    rw [d.binding_capacity, d.totalMass_eq]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    set a := contOptStart d c
    have hδ : 0 < c.profileDeriv (d.thetaMin - T - a) :=
      c.profileDeriv_pos_of_pos d.T_pos (by linarith)
    have hint_foc : IntervalIntegrable
        (fun θ ↦ d.nu θ * (-c.profileDeriv (θ - (a + d.cumArrivalOffset θ))))
        volume d.thetaMin d.thetaMax := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hcont : Continuous
          (fun θ ↦ -c.profileDeriv (θ - (a + d.cumArrivalOffset θ))) :=
        (c.continuous_profileDeriv.comp
          (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc d.thetaMin d.thetaMax) hcont.continuousOn
      refine ((d.integrable_nu.const_mul M).integrableOn).mono'
        (d.integrable_nu.aestronglyMeasurable.restrict.mul hcont.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hMθ := hM θ (Ioc_subset_Icc_self hθ)
      rw [Real.norm_eq_abs] at hMθ ⊢
      rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
      exact mul_le_mul_of_nonneg_right hMθ (d.nu_nonneg θ)
    have hle_neg : profileStartFoc d c.toScheduleCostBase id a ≤
        -(d.totalMass * c.profileDeriv (d.thetaMin - T - a)) := by
      rw [profileStartFoc_eq]
      calc (∫ θ in d.thetaMin..d.thetaMax,
              d.nu θ * (-c.profileDeriv (θ - (a + d.cumArrivalOffset θ))))
          ≤ ∫ θ in d.thetaMin..d.thetaMax,
              d.nu θ * (-c.profileDeriv (d.thetaMin - T - a)) := by
            refine intervalIntegral.integral_mono_on hle hint_foc
              ((d.intervalIntegrable_nu _ _).mul_const _) fun θ hθ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (d.nu_nonneg θ)
            exact neg_le_neg (c.monotone_profileDeriv
              (by linarith [hθ.1, d.cumArrivalOffset_le_T θ]))
        _ = -(d.totalMass * c.profileDeriv (d.thetaMin - T - a)) := by
            rw [intervalIntegral.integral_mul_const, hnu_int]; ring
    have hneg_lt : -(d.totalMass * c.profileDeriv (d.thetaMin - T - a)) < 0 :=
      neg_lt_zero.mpr (mul_pos d.totalMass_pos hδ)
    linarith [contOptStart_foc d c]
  · by_contra hgt
    push Not at hgt
    set a := contOptStart d c
    have hδ : 0 < -c.profileDeriv (d.thetaMax - a) :=
      neg_pos.mpr (c.profileDeriv_neg_of_neg d.T_pos (by linarith))
    have hint_foc : IntervalIntegrable
        (fun θ ↦ d.nu θ * (-c.profileDeriv (θ - (a + d.cumArrivalOffset θ))))
        volume d.thetaMin d.thetaMax := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hcont : Continuous
          (fun θ ↦ -c.profileDeriv (θ - (a + d.cumArrivalOffset θ))) :=
        (c.continuous_profileDeriv.comp
          (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc d.thetaMin d.thetaMax) hcont.continuousOn
      refine ((d.integrable_nu.const_mul M).integrableOn).mono'
        (d.integrable_nu.aestronglyMeasurable.restrict.mul hcont.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hMθ := hM θ (Ioc_subset_Icc_self hθ)
      rw [Real.norm_eq_abs] at hMθ ⊢
      rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
      exact mul_le_mul_of_nonneg_right hMθ (d.nu_nonneg θ)
    have hge_pos : d.totalMass * (-c.profileDeriv (d.thetaMax - a)) ≤
        profileStartFoc d c.toScheduleCostBase id a := by
      rw [profileStartFoc_eq]
      calc d.totalMass * (-c.profileDeriv (d.thetaMax - a))
          = ∫ θ in d.thetaMin..d.thetaMax,
              d.nu θ * (-c.profileDeriv (d.thetaMax - a)) := by
            rw [intervalIntegral.integral_mul_const, hnu_int]
        _ ≤ ∫ θ in d.thetaMin..d.thetaMax,
              d.nu θ * (-c.profileDeriv (θ - (a + d.cumArrivalOffset θ))) := by
            refine intervalIntegral.integral_mono_on hle
              ((d.intervalIntegrable_nu _ _).mul_const _) hint_foc fun θ hθ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (d.nu_nonneg θ)
            exact neg_le_neg (c.monotone_profileDeriv
              (by linarith [hθ.2, d.cumArrivalOffset_nonneg θ]))
    have hpos : 0 < d.totalMass * (-c.profileDeriv (d.thetaMax - a)) :=
      mul_pos d.totalMass_pos hδ
    linarith [contOptStart_foc d c]

private lemma exists_nonzero_delay_in_active_window {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (hcong : d.mu < d.peakRate) :
    ∃ θ₀ ∈ Icc d.thetaMin d.thetaMax,
      θ₀ ∈ Icc (contOptStart d c) (contOptStart d c + T) ∧
        contOptStart d c + d.cumArrivalOffset θ₀ ≠ θ₀ := by
  set a₀ := contOptStart d c
  have ha₀ := contOptStart_mem_support_window d c
  set L := max d.thetaMin a₀
  set R := min d.thetaMax (a₀ + T)
  have hLR : L ≤ R := by
    simp only [L, R, le_min_iff, max_le_iff]
    exact ⟨⟨le_of_lt d.thetaMin_lt_thetaMax, ha₀.2⟩,
      ⟨by linarith [ha₀.1], by linarith [d.T_pos]⟩⟩
  by_contra hno
  push Not at hno
  have heq : ∀ θ ∈ Icc L R, a₀ + d.cumArrivalOffset θ = θ := fun θ hθ ↦
    hno θ ⟨le_trans (le_max_left _ _) hθ.1, le_trans hθ.2 (min_le_left _ _)⟩
      ⟨le_trans (le_max_right _ _) hθ.1, le_trans hθ.2 (min_le_right _ _)⟩
  have hFL : d.cumArrivalOffset L = 0 := by
    rcases le_total a₀ d.thetaMin with h | h
    · have : L = d.thetaMin := max_eq_left h
      rw [this, d.cumArrivalOffset_of_le_thetaMin le_rfl]
    · have hLa : L = a₀ := max_eq_right h
      have h1 := heq L ⟨le_rfl, hLR⟩
      linarith
  have hFR : d.cumArrivalOffset R = T := by
    rcases le_total d.thetaMax (a₀ + T) with h | h
    · have : R = d.thetaMax := min_eq_left h
      rw [this, d.cumArrivalOffset_of_thetaMax_le le_rfl]
    · have hRa : R = a₀ + T := min_eq_right h
      have h1 := heq R ⟨hLR, le_rfl⟩
      linarith
  have hLR_lt : L < R := by
    refine lt_of_le_of_ne hLR fun h_eq ↦ ?_
    have : d.cumArrivalOffset L = d.cumArrivalOffset R := congrArg d.cumArrivalOffset h_eq
    linarith [d.T_pos]
  obtain ⟨θp, hθp_supp, hθp_eq⟩ := d.exists_peakRate
  have hnu_p_pos : 0 < d.nu θp := by rw [hθp_eq]; exact lt_trans d.mu_pos hcong
  have hL_le_p : L ≤ θp := by
    by_contra hlt
    push Not at hlt
    have hmin_lt_L : d.thetaMin < L := lt_of_le_of_lt hθp_supp.1 hlt
    have hcontL : ContinuousOn d.nu (Icc d.thetaMin L) :=
      d.continuousOn_nu.mono (Icc_subset_Icc le_rfl (le_trans hLR (min_le_left _ _)))
    obtain ⟨u, v, hu, huv, hv, hge⟩ := exists_subinterval_ge_of_continuousOn hmin_lt_L
      ⟨hθp_supp.1, le_of_lt hlt⟩ hcontL hnu_p_pos
    have hint_pos : 0 < ∫ x in u..v, d.nu x := by
      have hlb : ((d.nu θp + 0) / 2) * (v - u) ≤ ∫ x in u..v, d.nu x := by
        calc ((d.nu θp + 0) / 2) * (v - u)
            = ∫ _x in u..v, ((d.nu θp + 0) / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ x in u..v, d.nu x :=
              intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const
                (d.intervalIntegrable_nu u v) hge
      have : 0 < ((d.nu θp + 0) / 2) * (v - u) := mul_pos (by linarith) (sub_pos.mpr huv)
      linarith
    have hint_le : (∫ x in u..v, d.nu x) ≤ ∫ x in d.thetaMin..L, d.nu x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (d.intervalIntegrable_nu d.thetaMin u) (d.intervalIntegrable_nu u L),
        ← intervalIntegral.integral_add_adjacent_intervals
          (d.intervalIntegrable_nu u v) (d.intervalIntegrable_nu v L)]
      have h1 : 0 ≤ ∫ x in d.thetaMin..u, d.nu x :=
        intervalIntegral.integral_nonneg hu (fun x _ ↦ d.nu_nonneg x)
      have h2 : 0 ≤ ∫ x in v..L, d.nu x :=
        intervalIntegral.integral_nonneg hv (fun x _ ↦ d.nu_nonneg x)
      linarith
    have hint_zero : (∫ x in d.thetaMin..L, d.nu x) = 0 := by
      have hsub := d.cumArrivalOffset_sub d.thetaMin L
      rw [hFL, d.cumArrivalOffset_of_le_thetaMin le_rfl, sub_self] at hsub
      have hmul := congrArg (d.mu * ·) hsub
      rw [mul_zero, ← mul_assoc, mul_one_div_cancel (ne_of_gt d.mu_pos), one_mul] at hmul
      exact hmul.symm
    linarith
  have hp_le_R : θp ≤ R := by
    by_contra hgt
    push Not at hgt
    have hR_lt_max : R < d.thetaMax := lt_of_lt_of_le hgt hθp_supp.2
    have hcontR : ContinuousOn d.nu (Icc R d.thetaMax) :=
      d.continuousOn_nu.mono (Icc_subset_Icc (le_trans (le_max_left _ _) hLR) le_rfl)
    obtain ⟨u, v, hu, huv, hv, hge⟩ := exists_subinterval_ge_of_continuousOn hR_lt_max
      ⟨le_of_lt hgt, hθp_supp.2⟩ hcontR hnu_p_pos
    have hint_pos : 0 < ∫ x in u..v, d.nu x := by
      have hlb : ((d.nu θp + 0) / 2) * (v - u) ≤ ∫ x in u..v, d.nu x := by
        calc ((d.nu θp + 0) / 2) * (v - u)
            = ∫ _x in u..v, ((d.nu θp + 0) / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ x in u..v, d.nu x :=
              intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const
                (d.intervalIntegrable_nu u v) hge
      have : 0 < ((d.nu θp + 0) / 2) * (v - u) := mul_pos (by linarith) (sub_pos.mpr huv)
      linarith
    have hint_le : (∫ x in u..v, d.nu x) ≤ ∫ x in R..d.thetaMax, d.nu x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (d.intervalIntegrable_nu R u) (d.intervalIntegrable_nu u d.thetaMax),
        ← intervalIntegral.integral_add_adjacent_intervals
          (d.intervalIntegrable_nu u v) (d.intervalIntegrable_nu v d.thetaMax)]
      have h1 : 0 ≤ ∫ x in R..u, d.nu x :=
        intervalIntegral.integral_nonneg hu (fun x _ ↦ d.nu_nonneg x)
      have h2 : 0 ≤ ∫ x in v..d.thetaMax, d.nu x :=
        intervalIntegral.integral_nonneg hv (fun x _ ↦ d.nu_nonneg x)
      linarith
    have hint_zero : (∫ x in R..d.thetaMax, d.nu x) = 0 := by
      have hsub := d.cumArrivalOffset_sub R d.thetaMax
      rw [hFR, d.cumArrivalOffset_of_thetaMax_le le_rfl, sub_self] at hsub
      have hmul := congrArg (d.mu * ·) hsub
      rw [mul_zero, ← mul_assoc, mul_one_div_cancel (ne_of_gt d.mu_pos), one_mul] at hmul
      exact hmul.symm
    linarith
  have hcontLR : ContinuousOn d.nu (Icc L R) :=
    d.continuousOn_nu.mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  obtain ⟨u, v, hu, huv, hv, hge⟩ := exists_subinterval_ge_of_continuousOn hLR_lt
    ⟨hL_le_p, hp_le_R⟩ hcontLR (by rwa [hθp_eq])
  have hint_lb : ((d.nu θp + d.mu) / 2) * (v - u) ≤ ∫ x in u..v, d.nu x := by
    calc ((d.nu θp + d.mu) / 2) * (v - u)
        = ∫ _x in u..v, ((d.nu θp + d.mu) / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in u..v, d.nu x :=
          intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const
            (d.intervalIntegrable_nu u v) hge
  have hint_eq : (∫ x in u..v, d.nu x) = d.mu * (v - u) := by
    have hFu : a₀ + d.cumArrivalOffset u = u := heq u ⟨hu, le_trans (le_of_lt huv) hv⟩
    have hFv : a₀ + d.cumArrivalOffset v = v := heq v ⟨le_trans hu (le_of_lt huv), hv⟩
    have hsub := d.cumArrivalOffset_sub u v
    have hdiff : d.cumArrivalOffset v - d.cumArrivalOffset u = v - u := by linarith
    rw [hdiff] at hsub
    have hmul := congrArg (d.mu * ·) hsub
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt d.mu_pos), one_mul] at hmul
    exact hmul.symm
  rw [hint_eq, hθp_eq] at hint_lb
  nlinarith

/-! ### No-Toll Strategyproofness Parameter and Lower Bounds (`prop:NP_lower_bound`) -/

namespace SlotGrid

/-- No-toll strategyproofness parameter $\varepsilon^{*,\mathrm{NT}}(\Delta)$ (`eq:eps_NP_def`):
supremum of the nonnegative misreporting gain $C^{\mathrm{NT}}_\Delta(r_\Delta(\theta); \theta) -
C^{\mathrm{NT}}_\Delta(s_j; \theta)$ over all true preferred arrival times $\theta \in
[\theta^-, \theta^+]$ and admissible slot reports $j < M$. -/
@[expose] noncomputable def noTollEpsParam {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
    v = max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ)}

theorem noTollEpsParam_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.noTollEpsParam d c t₀ =
      sSup {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
        v = max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ)} := rfl

private lemma bddAbove_noTollGainSet {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    BddAbove {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
      v = max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ)} := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (d.thetaMin - (t₀ + T)) (d.thetaMax - t₀)) c.continuous_profile.continuousOn
  refine ⟨max 0 B, ?_⟩
  rintro v ⟨θ, hθ, j, hj, rfl⟩
  have h1 : g.noTollCost d c t₀ (g.roundIdx θ).1 θ ≤ max 0 B := by
    refine noTollCost_le_of_forall_le g d c t₀ (g.roundIdx θ).1 θ (max 0 B) fun t ht ↦ ?_
    have hi : (g.roundIdx θ).1 < g.M := (g.roundIdx θ).2
    have ht_lo : t₀ ≤ t := le_trans (by simpa using g.monotone_slotStart d t₀ (Nat.zero_le _)) ht.1
    have ht_hi : t ≤ t₀ + T := by
      have hend : g.slotEnd d t₀ (g.roundIdx θ).1 ≤ t₀ + T := by
        rw [g.slotEnd_def, ← g.slotStart_M d t₀]
        exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt hi)
      exact le_trans ht.2 hend
    have hmem : θ - t ∈ Icc (d.thetaMin - (t₀ + T)) (d.thetaMax - t₀) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hBθ := hB (θ - t) hmem
    rw [Real.norm_eq_abs] at hBθ
    rw [c.cost_def]
    exact le_trans (le_abs_self _) (le_trans hBθ (le_max_right 0 B))
  have h2 : 0 ≤ g.noTollCost d c t₀ j θ :=
    le_noTollCost_of_forall_le g d c t₀ j θ 0 fun t _ ↦ c.cost_nonneg θ t
  exact max_le (le_max_left 0 B) (by linarith)

/-- Nonnegativity of the no-toll strategyproofness parameter (`eq:eps_NP_def`). -/
theorem noTollEpsParam_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    0 ≤ g.noTollEpsParam d c t₀ := by
  rw [g.noTollEpsParam_def]
  have hmem : max 0 (g.noTollCost d c t₀ (g.roundIdx d.thetaMin).1 d.thetaMin -
      g.noTollCost d c t₀ 0 d.thetaMin) ∈
      {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
        v = max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ)} :=
    ⟨d.thetaMin, ⟨le_rfl, le_of_lt d.thetaMin_lt_thetaMax⟩, 0, g.M_pos, rfl⟩
  exact le_trans (le_max_left 0 _) (le_csSup (g.bddAbove_noTollGainSet d c t₀) hmem)

/-- Pointwise bound: every no-toll misreporting gain is bounded above by `noTollEpsParam`. -/
theorem le_noTollEpsParam {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax)
    {j : ℕ} (hj : j < g.M) :
    g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ ≤
      g.noTollEpsParam d c t₀ := by
  rw [g.noTollEpsParam_def]
  have hmem : max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ) ∈
      {v : ℝ | ∃ θ ∈ Icc d.thetaMin d.thetaMax, ∃ j < g.M,
        v = max 0 (g.noTollCost d c t₀ (g.roundIdx θ).1 θ - g.noTollCost d c t₀ j θ)} :=
    ⟨θ, hθ, j, hj, rfl⟩
  exact le_trans (le_max_right 0 _) (le_csSup (g.bddAbove_noTollGainSet d c t₀) hmem)

/-- Unified quantitative lower bound for `noTollEpsParam` at any start time `t₁` within `Δ/2`
of a reference start time `t₀` whose active window `[t₀, t₀ + T]` contains a type `θ₀` with
nonzero schedule delay `D = t₀ + F(θ₀) - θ₀ ≠ 0`. -/
private theorem noTollEpsParam_lower_bound_of_near_start {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) {θ₀ : ℝ}
    (hθ₀_supp : θ₀ ∈ Icc d.thetaMin d.thetaMax) (hθ₀_act : θ₀ ∈ Icc t₀ (t₀ + T))
    (hD : t₀ + d.cumArrivalOffset θ₀ - θ₀ ≠ 0) :
    ∃ Δ₀ > 0, ∀ (g : SlotGrid T) (t₁ : ℝ), g.delta ≤ Δ₀ → |t₁ - t₀| ≤ g.delta / 2 →
      c.profile (-(t₀ + d.cumArrivalOffset θ₀ - θ₀)) / 2 ≤
        g.noTollEpsParam d c.toScheduleCostBase t₁ := by
  set D := t₀ + d.cumArrivalOffset θ₀ - θ₀
  set tTarget := t₀ + d.cumArrivalOffset θ₀
  set ρ := d.peakRate / d.mu
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos d.T_pos
  have hρ_pos : 0 < ρ := div_pos d.peakRate_pos d.mu_pos
  have hD_abs_pos : 0 < |D| := abs_pos.mpr hD
  have hnegD_mem : -D ∈ Icc (-T) T := by
    have hF0 : 0 ≤ d.cumArrivalOffset θ₀ := d.cumArrivalOffset_nonneg θ₀
    have hFT : d.cumArrivalOffset θ₀ ≤ T := d.cumArrivalOffset_le_T θ₀
    exact ⟨by dsimp [D]; linarith [hθ₀_act.1, hFT], by dsimp [D]; linarith [hθ₀_act.2, hF0]⟩
  have hf_pos : 0 < c.profile (-D) := by
    have hlow := c.profile_lower_quad (le_of_lt d.T_pos) hnegD_mem
    have hsq : 0 < (-D) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hD)
    have : 0 < c.ddotMin / 2 * (-D) ^ 2 := mul_pos (half_pos c.ddotMin_pos) hsq
    linarith
  obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuous_iff.mp c.continuous_profile (-D)
    (c.profile (-D) / 4) (by linarith)
  set K₂ := 2 * c.ddotMax * (1 / 2 + ρ) ^ 2
  have hK₂_pos : 0 < K₂ := by positivity
  set Δ₀ := min 1 (min (δc / (2 * (1 / 2 + ρ))) (min (T / (1 / 2 + ρ)) (c.profile (-D) / K₂)))
  have hΔ₀_pos : 0 < Δ₀ := lt_min zero_lt_one (lt_min (div_pos hδc_pos (by linarith))
    (lt_min (div_pos d.T_pos (by linarith)) (div_pos hf_pos hK₂_pos)))
  refine ⟨Δ₀, hΔ₀_pos, fun g t₁ hδ ht₁ ↦ ?_⟩
  have hδ1 : g.delta ≤ 1 := le_trans hδ (min_le_left _ _)
  have hδc_bd : g.delta ≤ δc / (2 * (1 / 2 + ρ)) :=
    le_trans hδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδT_bd : g.delta ≤ T / (1 / 2 + ρ) :=
    le_trans hδ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδK₂ : g.delta ≤ c.profile (-D) / K₂ :=
    le_trans hδ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Step 1: lower bound on truthful no-toll cost for slot i = roundIdx θ₀
  set i := (g.roundIdx θ₀).1
  have hθ₀_0T : θ₀ ∈ Icc 0 T :=
    ⟨le_trans d.thetaMin_nonneg hθ₀_supp.1, le_trans hθ₀_supp.2 d.thetaMax_le_T⟩
  have hθ₀_slot : θ₀ ∈ Icc (g.slotLeft i) (g.slotRight i) := by
    have hr := g.abs_sub_roundSlot_le hθ₀_0T
    rw [g.roundSlot_def, abs_le] at hr
    rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htruth : 3 / 4 * c.profile (-D) ≤ g.noTollCost d c.toScheduleCostBase t₁ i θ₀ := by
    refine le_noTollCost_of_forall_le g d c.toScheduleCostBase t₁ i θ₀ _ fun t ht ↦ ?_
    have hF_lo : d.cumArrivalOffset (g.slotLeft i) ≤ d.cumArrivalOffset θ₀ :=
      d.monotone_cumArrivalOffset hθ₀_slot.1
    have hF_hi : d.cumArrivalOffset θ₀ ≤ d.cumArrivalOffset (g.slotRight i) :=
      d.monotone_cumArrivalOffset hθ₀_slot.2
    have ht_lo : d.cumArrivalOffset (g.slotLeft i) ≤ t - t₁ := by
      have := ht.1
      rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset] at this
      linarith
    have ht_hi : t - t₁ ≤ d.cumArrivalOffset (g.slotRight i) := by
      have := ht.2
      rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
        ← g.slotRight_eq_slotLeft_succ] at this
      linarith
    have hW_eq : d.cumArrivalOffset (g.slotRight i) - d.cumArrivalOffset (g.slotLeft i) =
        g.slotWidth d i := by
      rw [g.slotRight_eq_slotLeft_succ, ← g.slotWidth_eq_cumArrivalOffset_sub]
    have hdist_F : |(t - t₁) - d.cumArrivalOffset θ₀| ≤ ρ * g.delta :=
      le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (g.slotWidth_le_peakRatio_mul_delta d i)
    have hdist_t : |t - tTarget| ≤ (1 / 2 + ρ) * g.delta := by
      calc |t - tTarget| = |(t₁ - t₀) + ((t - t₁) - d.cumArrivalOffset θ₀)| := by
            dsimp [tTarget]; ring_nf
        _ ≤ |t₁ - t₀| + |(t - t₁) - d.cumArrivalOffset θ₀| := abs_add_le _ _
        _ ≤ g.delta / 2 + ρ * g.delta := add_le_add ht₁ hdist_F
        _ = (1 / 2 + ρ) * g.delta := by ring
    have hdist_c : dist (θ₀ - t) (-D) < δc := by
      rw [Real.dist_eq, show (θ₀ - t) - (-D) = -(t - tTarget) by dsimp [D, tTarget]; ring,
        abs_neg]
      have hmul := mul_le_mul_of_nonneg_left hδc_bd (by linarith : (0 : ℝ) ≤ 1 / 2 + ρ)
      have heq : (1 / 2 + ρ) * (δc / (2 * (1 / 2 + ρ))) = δc / 2 := by
        have hne : (1 / 2 + ρ) ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have hnear := hδc (θ₀ - t) hdist_c
    rw [Real.dist_eq, abs_lt] at hnear
    rw [c.cost_def]
    linarith [hnear.1]
  -- Step 2: upper bound on near-optimal misreport slot j covering clamped θ₀
  set tNear := max t₁ (min (t₁ + T) θ₀)
  have htNear_mem : tNear ∈ Icc t₁ (t₁ + T) :=
    ⟨le_max_left _ _, max_le (by linarith [d.T_pos]) (min_le_left _ _)⟩
  have htNear_dist : |tNear - θ₀| ≤ g.delta / 2 := by
    have ht1_bounds := abs_le.mp ht₁
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : θ₀ - g.delta / 2 ≤ min (t₁ + T) θ₀ :=
        le_min (by linarith [hθ₀_act.2, ht1_bounds.1]) (by linarith [g.delta_pos])
      have h2 : min (t₁ + T) θ₀ ≤ tNear := le_max_right _ _
      linarith
    · have h1 : t₁ ≤ θ₀ + g.delta / 2 := by linarith [hθ₀_act.1, ht1_bounds.2]
      have h2 : min (t₁ + T) θ₀ ≤ θ₀ + g.delta / 2 :=
        le_trans (min_le_right _ _) (by linarith [g.delta_pos])
      have h3 : tNear ≤ θ₀ + g.delta / 2 := max_le h1 h2
      linarith
  obtain ⟨j, hjM, htj⟩ := g.exists_slot_of_mem_active d htNear_mem
  have hmis : g.noTollCost d c.toScheduleCostBase t₁ j θ₀ ≤ c.profile (-D) / 4 := by
    refine noTollCost_le_of_forall_le g d c.toScheduleCostBase t₁ j θ₀ _ fun t ht ↦ ?_
    have hW_eq : g.slotEnd d t₁ j - g.slotStart d t₁ j = g.slotWidth d j :=
      g.slotEnd_sub_slotStart d t₁ j
    have ht_near_d : |t - tNear| ≤ ρ * g.delta :=
      le_trans (abs_le.mpr ⟨by linarith [ht.1, htj.2], by linarith [ht.2, htj.1]⟩)
        (g.slotWidth_le_peakRatio_mul_delta d j)
    have ht_θ₀ : |θ₀ - t| ≤ (1 / 2 + ρ) * g.delta := by
      rw [abs_sub_comm]
      calc |t - θ₀| = |(t - tNear) + (tNear - θ₀)| := by ring_nf
        _ ≤ |t - tNear| + |tNear - θ₀| := abs_add_le _ _
        _ ≤ ρ * g.delta + g.delta / 2 := add_le_add ht_near_d htNear_dist
        _ = (1 / 2 + ρ) * g.delta := by ring
    have hθ₀_t_mem : θ₀ - t ∈ Icc (-T) T := by
      have h1 : (1 / 2 + ρ) * g.delta ≤ T := by
        have hmul := mul_le_mul_of_nonneg_left hδT_bd (by linarith : (0 : ℝ) ≤ 1 / 2 + ρ)
        have heq : (1 / 2 + ρ) * (T / (1 / 2 + ρ)) = T := by
          have hne : (1 / 2 + ρ) ≠ 0 := by linarith
          field_simp [hne]
        linarith
      exact abs_le.mp (le_trans ht_θ₀ h1)
    have hsq : (θ₀ - t) ^ 2 ≤ ((1 / 2 + ρ) * g.delta) ^ 2 := by
      rw [← sq_abs (θ₀ - t)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht_θ₀ 2
    have hδsq : g.delta ^ 2 ≤ g.delta := by nlinarith [g.delta_pos]
    have hK₂_mul : (K₂ / 4) * g.delta ^ 2 ≤ c.profile (-D) / 4 := by
      have h1 : (K₂ / 4) * g.delta ^ 2 ≤ (K₂ / 4) * g.delta :=
        mul_le_mul_of_nonneg_left hδsq (by positivity : (0 : ℝ) ≤ K₂ / 4)
      have h2 : (K₂ / 4) * g.delta ≤ (K₂ / 4) * (c.profile (-D) / K₂) :=
        mul_le_mul_of_nonneg_left hδK₂ (by positivity : (0 : ℝ) ≤ K₂ / 4)
      have heq : (K₂ / 4) * (c.profile (-D) / K₂) = c.profile (-D) / 4 := by
        field_simp [ne_of_gt hK₂_pos]
      linarith
    rw [c.cost_def]
    calc c.profile (θ₀ - t) ≤ c.ddotMax / 2 * (θ₀ - t) ^ 2 :=
          c.profile_upper_quad (le_of_lt d.T_pos) hθ₀_t_mem
      _ ≤ c.ddotMax / 2 * ((1 / 2 + ρ) * g.delta) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg (le_of_lt hdmax_pos) (by norm_num))
      _ = (K₂ / 4) * g.delta ^ 2 := by dsimp [K₂]; ring
      _ ≤ c.profile (-D) / 4 := hK₂_mul
  have hgain := g.le_noTollEpsParam d c.toScheduleCostBase t₁ hθ₀_supp hjM
  linarith

/-- No-toll misreporting lower bound at the optimal slot-DSO start time `g.slotOptStart d c`
(`prop:NP_lower_bound`, `eq:eps_NP_bound`): if a preferred arrival time $\theta_0 \in
[\theta^-, \theta^+] \cap [a_0, a_0 + T]$ experiences nonzero continuous schedule delay
$a_0 + F(\theta_0) \ne \theta_0$, then $\varepsilon^{*,\mathrm{NT}}(\Delta) \ge
\frac{1}{2} c(\theta_0, a_0 + F(\theta_0)) > 0$ for all sufficiently small $\Delta$. -/
theorem noTollEpsParam_lower_bound_of_contOptStart {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ₀ : ℝ}
    (hθ₀_supp : θ₀ ∈ Icc d.thetaMin d.thetaMax)
    (hθ₀_act : θ₀ ∈ Icc (contOptStart d c) (contOptStart d c + T))
    (hne : contOptStart d c + d.cumArrivalOffset θ₀ ≠ θ₀) :
    ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      c.cost θ₀ (contOptStart d c + d.cumArrivalOffset θ₀) / 2 ≤
        g.noTollEpsParam d c.toScheduleCostBase (g.slotOptStart d c) := by
  have hD : contOptStart d c + d.cumArrivalOffset θ₀ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨Δ₀, hΔ₀_pos, hbound⟩ :=
    noTollEpsParam_lower_bound_of_near_start d c (contOptStart d c) hθ₀_supp hθ₀_act hD
  refine ⟨Δ₀, hΔ₀_pos, fun g hδ ↦ ?_⟩
  have h := hbound g (g.slotOptStart d c) hδ (g.abs_slotOptStart_sub_contOptStart_le d c)
  have harg : -(contOptStart d c + d.cumArrivalOffset θ₀ - θ₀) =
      θ₀ - (contOptStart d c + d.cumArrivalOffset θ₀) := by ring
  rw [c.cost_def, ← harg]
  exact h

/-- Persistence of misreporting incentive without tolling (`prop:NP_lower_bound`,
`eq:eps_NP_bound`): whenever the preferred arrival density has a congested peak
($\nu^{\mathrm{peak}} > \mu$), there exist constants $c_0 > 0$ and $\Delta_0 > 0$ independent of
the slot grid such that $\varepsilon^{*,\mathrm{NT}}(\Delta) \ge c_0$ for every grid with
$\Delta \le \Delta_0$. -/
theorem noTollEpsParam_lower_bound_of_peakRate_gt_mu {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (hcong : d.mu < d.peakRate) :
    ∃ c₀ > 0, ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      c₀ ≤ g.noTollEpsParam d c.toScheduleCostBase (g.slotOptStart d c) := by
  obtain ⟨θ₀, hθ₀_supp, hθ₀_act, hne⟩ := exists_nonzero_delay_in_active_window d c hcong
  set c₀ := c.cost θ₀ (contOptStart d c + d.cumArrivalOffset θ₀) / 2
  have hc₀_pos : 0 < c₀ := by
    have hmem : θ₀ - (contOptStart d c + d.cumArrivalOffset θ₀) ∈ Icc (-T) T :=
      ⟨by linarith [hθ₀_act.1, d.cumArrivalOffset_le_T θ₀],
       by linarith [hθ₀_act.2, d.cumArrivalOffset_nonneg θ₀]⟩
    have hlow := c.profile_lower_quad (le_of_lt d.T_pos) hmem
    have hne' : θ₀ - (contOptStart d c + d.cumArrivalOffset θ₀) ≠ 0 :=
      sub_ne_zero.mpr hne.symm
    have hsq : 0 < (θ₀ - (contOptStart d c + d.cumArrivalOffset θ₀)) ^ 2 := sq_pos_of_ne_zero hne'
    have : 0 < c.ddotMin / 2 * (θ₀ - (contOptStart d c + d.cumArrivalOffset θ₀)) ^ 2 :=
      mul_pos (half_pos c.ddotMin_pos) hsq
    dsimp [c₀]; rw [c.cost_def]; linarith
  obtain ⟨Δ₀, hΔ₀_pos, hbound⟩ :=
    noTollEpsParam_lower_bound_of_contOptStart d c hθ₀_supp hθ₀_act hne
  exact ⟨c₀, hc₀_pos, Δ₀, hΔ₀_pos, hbound⟩

/-- Congested-slot formulation of `prop:NP_lower_bound` (`paper.tex:2135-2146`): if some
slot $s_i$ on a grid `g₀` is strictly congested ($d(s_i) > \mu \Delta$), then
$\nu^{\mathrm{peak}} > \mu$ and therefore $\varepsilon^{*,\mathrm{NT}}(\Delta) \ge c_0 > 0$
for all sufficiently small $\Delta$. -/
theorem noTollEpsParam_lower_bound_of_congested_slot {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (g₀ : SlotGrid T) {i : ℕ}
    (hslot : d.mu * g₀.delta < g₀.slotDemand d i) :
    ∃ c₀ > 0, ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      c₀ ≤ g.noTollEpsParam d c.toScheduleCostBase (g.slotOptStart d c) := by
  have hlt : d.mu * g₀.delta < d.peakRate * g₀.delta :=
    lt_of_lt_of_le hslot (g₀.slotDemand_le_peakRate_mul_delta d i)
  exact noTollEpsParam_lower_bound_of_peakRate_gt_mu d c
    (lt_of_mul_lt_mul_right hlt (le_of_lt g₀.delta_pos))

/-- Fixed-start-time local-margin lower bound (`app:proof_NP_lower_bound`, `paper.tex:3324-3376`):
for any active-window start time $t_0$ and preferred arrival time
$\theta_0 \in [\theta^-, \theta^+] \cap [t_0, t_0 + T]$ with nonzero offset
$D = t_0 + F(\theta_0) - \theta_0 \ne 0$,
$\varepsilon^{*,\mathrm{NT}}(\Delta) \ge \frac{1}{2} f(-D) > 0$ for all sufficiently small
$\Delta$. -/
theorem noTollEpsParam_lower_bound_of_offset {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (t₀ : ℝ) {θ₀ : ℝ}
    (hθ₀_supp : θ₀ ∈ Icc d.thetaMin d.thetaMax) (hθ₀_act : θ₀ ∈ Icc t₀ (t₀ + T))
    (hD : t₀ + d.cumArrivalOffset θ₀ - θ₀ ≠ 0) :
    ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      c.profile (-(t₀ + d.cumArrivalOffset θ₀ - θ₀)) / 2 ≤
        g.noTollEpsParam d c.toScheduleCostBase t₀ := by
  obtain ⟨Δ₀, hΔ₀_pos, hbound⟩ :=
    noTollEpsParam_lower_bound_of_near_start d c t₀ hθ₀_supp hθ₀_act hD
  refine ⟨Δ₀, hΔ₀_pos, fun g hδ ↦ hbound g t₀ hδ ?_⟩
  rw [sub_self, abs_zero]
  exact div_nonneg (le_of_lt g.delta_pos) (by norm_num)

/-- Centered uniform-density specialization (`paper.tex:3308,3325-3376`): when $\nu$ is constant
with load $\lambda = T / S > 1$ on a support $[\theta^-, \theta^+]$ centered at $T/2$ and
$t_0 = 0$, every type $\theta_0 \in [\theta^-, \theta^+] \setminus \{T/2\}$ has offset
$D = (\lambda - 1)(\theta_0 - T/2) \ne 0$, yielding
$\varepsilon^{*,\mathrm{NT}}(\Delta) \ge \frac{1}{2} f(-D) > 0$ for all sufficiently small
$\Delta$. -/
theorem noTollEpsParam_lower_bound_of_uniform_centered {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) (hcenter : d.thetaMin + d.thetaMax = T)
    (hcong : d.supportWidth < T)
    (hunif : ∀ θ ∈ Icc d.thetaMin d.thetaMax, d.nu θ = d.mu * (T / d.supportWidth))
    {θ₀ : ℝ} (hθ₀_supp : θ₀ ∈ Icc d.thetaMin d.thetaMax) (hmargin : θ₀ ≠ T / 2) :
    ∃ Δ₀ > 0, ∀ g : SlotGrid T, g.delta ≤ Δ₀ →
      c.profile (-((T / d.supportWidth - 1) * (θ₀ - T / 2))) / 2 ≤
        g.noTollEpsParam d c.toScheduleCostBase 0 := by
  have hS_pos : 0 < d.supportWidth := d.supportWidth_pos
  have hF_eq : d.cumArrivalOffset θ₀ = (T / d.supportWidth) * (θ₀ - d.thetaMin) := by
    rw [d.cumArrivalOffset_def]
    have hcongr : (∫ u in d.thetaMin..θ₀, d.nu u) =
        ∫ _u in d.thetaMin..θ₀, d.mu * (T / d.supportWidth) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hθ₀_supp.1] at hu
      exact hunif u ⟨hu.1, le_trans hu.2 hθ₀_supp.2⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [ne_of_gt d.mu_pos]
  have hmin_eq : d.thetaMin = (T - d.supportWidth) / 2 := by
    rw [d.supportWidth_def]; linarith
  have hD_eq : 0 + d.cumArrivalOffset θ₀ - θ₀ = (T / d.supportWidth - 1) * (θ₀ - T / 2) := by
    rw [zero_add, hF_eq, hmin_eq]
    field_simp [ne_of_gt hS_pos]
    ring
  have hD_ne : 0 + d.cumArrivalOffset θ₀ - θ₀ ≠ 0 := by
    rw [hD_eq]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hmargin)
    have hgt : 1 < T / d.supportWidth := (one_lt_div hS_pos).mpr hcong
    linarith
  have hθ₀_act : θ₀ ∈ Icc (0 : ℝ) (0 + T) := by
    rw [zero_add]
    exact ⟨le_trans d.thetaMin_nonneg hθ₀_supp.1, le_trans hθ₀_supp.2 d.thetaMax_le_T⟩
  obtain ⟨Δ₀, hΔ₀_pos, hbound⟩ :=
    noTollEpsParam_lower_bound_of_offset d c 0 hθ₀_supp hθ₀_act hD_ne
  rw [hD_eq] at hbound
  exact ⟨Δ₀, hΔ₀_pos, hbound⟩

end SlotGrid

end

end Papers.arxiv_2606_17400
