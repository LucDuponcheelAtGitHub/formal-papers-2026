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

public import Papers.arxiv_2606_17400.StartTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous-Report Limit, Exact Strategyproofness, and Toll Convergence

This module formalizes Section 4.1 (`prop:continuous_SP`, `eq:continuous_SP`) and the uniform
$O(\Delta)$ convergence of the slot-based Pigovian toll to its continuous-report limit
(`sec:discussion`, `paper.tex:2230-2236`), building on the active-window start-time theory in
`StartTime`.

## Main declarations

- `arrivalQuantile`, `contToll`, `contDecisionCost`: continuous-report arrival quantile
  $\theta_{\mathrm{inv}}(u)$, Pigovian toll $p^*_0(t)$, and decision cost
  $C_0(\hat{\theta}; \theta)$.
- `contDecisionCost_le`, `contDecisionCost_lt_of_cumArrivalOffset_ne`,
  `contDecisionCost_lt_of_nu_pos`: exact strategyproofness in the continuous limit
  (`prop:continuous_SP`).
- `SlotGrid.abs_toll_sub_contToll_le`: uniform $O(\Delta)$ convergence of $p^*_\Delta \to p^*_0$
  across the active window as $\Delta \to 0$.

## Source correspondence

- `arXiv:2606.17400v1`, Section 4.1 (`prop:continuous_SP`, `eq:continuous_SP`) and Section 7.2
  (`paper.tex:2230-2236`).

## Formalization Notes

- In `prop:continuous_SP` (`paper.tex:1329-1339`), strict inequality $C_0(\theta; \theta) <
  C_0(\hat{\theta}; \theta)$ for $\hat{\theta} \ne \theta \in [\theta^-, \theta^+]$ is stated under
  `asm:schedule_cost` and `asm:demand_density` alone. Because `(D1)` only requires $\nu \ge 0$ on
  $[\theta^-, \theta^+]$, if $\nu$ vanishes on an open subinterval $(a, b) \subset
  [\theta^-, \theta^+]$ then distinct types $\theta \ne \hat{\theta}$ in $[a, b]$ share the same
  cumulative arrival time $\tau(\hat{\theta}) = \tau(\theta)$ and therefore satisfy
  $C_0(\hat{\theta}; \theta) = C_0(\theta; \theta)$. Weak strategyproofness (`contDecisionCost_le`)
  holds unconditionally, and strict inequality holds whenever $\tau(\hat{\theta}) \ne \tau(\theta)$
  (`contDecisionCost_lt_of_cumArrivalOffset_ne`), in particular for all $\hat{\theta} \ne \theta$ in
  $[\theta^-, \theta^+]$ when $\nu > 0$ on $(\theta^-, \theta^+)$ (`contDecisionCost_lt_of_nu_pos`).
  See README.md (## Formalization Notes).
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter

public section

/-! ### Continuous-Report Pigovian Toll, Exact Strategyproofness, and $O(\Delta)$ Convergence -/

/-- Right-continuous arrival quantile $\theta_{\mathrm{inv}}(u) =
\inf\{\theta \in [\theta^-, \theta^+] \mid u \le F(\theta)\}$ mapping an arrival offset
$u \in [0, T]$ to the preferred arrival time served at $t_0 + u$ in the continuous-DSO
assignment. -/
noncomputable def arrivalQuantile {T : ℝ} (d : DemandDensity T) (u : ℝ) : ℝ :=
  sInf {θ ∈ Icc d.thetaMin d.thetaMax | u ≤ d.cumArrivalOffset θ}

private lemma nonempty_quantileSet {T : ℝ} (d : DemandDensity T) {u : ℝ} (hu : u ≤ T) :
    ({θ ∈ Icc d.thetaMin d.thetaMax | u ≤ d.cumArrivalOffset θ}).Nonempty :=
  ⟨d.thetaMax, ⟨le_of_lt d.thetaMin_lt_thetaMax, le_rfl⟩,
    by simpa [d.cumArrivalOffset_of_thetaMax_le le_rfl] using hu⟩

private lemma bddBelow_quantileSet {T : ℝ} (d : DemandDensity T) (u : ℝ) :
    BddBelow {θ ∈ Icc d.thetaMin d.thetaMax | u ≤ d.cumArrivalOffset θ} :=
  ⟨d.thetaMin, fun _ hθ ↦ hθ.1.1⟩

theorem arrivalQuantile_mem_Icc {T : ℝ} (d : DemandDensity T) {u : ℝ} (hu : u ∈ Icc 0 T) :
    arrivalQuantile d u ∈ Icc d.thetaMin d.thetaMax := by
  refine ⟨le_csInf (nonempty_quantileSet d hu.2) fun θ hθ ↦ hθ.1.1, ?_⟩
  exact csInf_le (bddBelow_quantileSet d u) ⟨⟨le_of_lt d.thetaMin_lt_thetaMax, le_rfl⟩,
    by simpa [d.cumArrivalOffset_of_thetaMax_le le_rfl] using hu.2⟩

theorem monotoneOn_arrivalQuantile {T : ℝ} (d : DemandDensity T) :
    MonotoneOn (arrivalQuantile d) (Icc 0 T) := by
  intro u hu v hv huv
  refine le_csInf (nonempty_quantileSet d hv.2) fun θ hθ ↦ ?_
  exact csInf_le (bddBelow_quantileSet d u) ⟨hθ.1, le_trans huv hθ.2⟩

theorem cumArrivalOffset_arrivalQuantile {T : ℝ} (d : DemandDensity T) {u : ℝ}
    (hu : u ∈ Icc 0 T) :
    d.cumArrivalOffset (arrivalQuantile d u) = u := by
  have hmemIcc := arrivalQuantile_mem_Icc d hu
  have hclosed : IsClosed {θ ∈ Icc d.thetaMin d.thetaMax | u ≤ d.cumArrivalOffset θ} :=
    isClosed_Icc.inter (isClosed_le continuous_const d.continuous_cumArrivalOffset)
  have hmem := hclosed.csInf_mem (nonempty_quantileSet d hu.2) (bddBelow_quantileSet d u)
  have hge : u ≤ d.cumArrivalOffset (arrivalQuantile d u) := hmem.2
  by_contra hne
  have hgt : u < d.cumArrivalOffset (arrivalQuantile d u) := lt_of_le_of_ne hge (Ne.symm hne)
  have hlt_min : d.thetaMin < arrivalQuantile d u := by
    rcases eq_or_lt_of_le hmemIcc.1 with h_eq | hlt
    · exfalso
      rw [← h_eq, d.cumArrivalOffset_of_le_thetaMin le_rfl] at hgt
      linarith [hu.1]
    · exact hlt
  have htarget : u ∈ Icc (d.cumArrivalOffset d.thetaMin)
      (d.cumArrivalOffset (arrivalQuantile d u)) := by
    rw [d.cumArrivalOffset_of_le_thetaMin le_rfl]
    exact ⟨hu.1, le_of_lt hgt⟩
  obtain ⟨ξ, hξ, hFξ⟩ := intermediate_value_Icc (le_of_lt hlt_min)
    d.continuous_cumArrivalOffset.continuousOn htarget
  have hξ_lt : ξ < arrivalQuantile d u := by
    rcases eq_or_lt_of_le hξ.2 with h_eq | hlt
    · exfalso; rw [h_eq] at hFξ; linarith
    · exact hlt
  have hξ_mem : ξ ∈ {θ ∈ Icc d.thetaMin d.thetaMax | u ≤ d.cumArrivalOffset θ} :=
    ⟨⟨hξ.1, le_trans hξ.2 hmemIcc.2⟩, le_of_eq hFξ.symm⟩
  exact not_lt_of_ge (csInf_le (bddBelow_quantileSet d u) hξ_mem) hξ_lt

theorem arrivalQuantile_le_of_le_cumArrivalOffset {T : ℝ} (d : DemandDensity T)
    {θ u : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax) (hu : u ≤ d.cumArrivalOffset θ) :
    arrivalQuantile d u ≤ θ :=
  csInf_le (bddBelow_quantileSet d u) ⟨hθ, hu⟩

theorem le_arrivalQuantile_of_cumArrivalOffset_lt {T : ℝ} (d : DemandDensity T)
    {θ u : ℝ} (hu : u ≤ T) (hlt : d.cumArrivalOffset θ < u) :
    θ ≤ arrivalQuantile d u := by
  refine le_csInf (nonempty_quantileSet d hu) fun ξ hξ ↦ ?_
  by_contra hgt
  push Not at hgt
  have := d.monotone_cumArrivalOffset (le_of_lt hgt)
  linarith [hξ.2]

/-- Continuous-report Pigovian toll $p^*_0(t) = \int_0^{t - t_0} f'(\theta_{\mathrm{inv}}(u) -
(t_0 + u))\,du$ on $[t_0, t_0 + T]$, constructed via the marginal external schedule delay rate
along the continuous-DSO arrival path (`prop:continuous_SP`, `paper.tex:2230-2236`). -/
noncomputable def contToll {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(min T (max 0 (t - t₀))),
    c.profileDeriv (arrivalQuantile d u - (t₀ + u))

/-- Continuous-report decision cost $C_0(\hat{\theta}; \theta) = c(\theta, t_0 + F(\hat{\theta})) +
p^*_0(t_0 + F(\hat{\theta}))$ (`prop:continuous_SP`, `eq:continuous_SP`). -/
noncomputable def contDecisionCost {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ θhat θ : ℝ) : ℝ :=
  c.cost θ (t₀ + d.cumArrivalOffset θhat) + contToll d c t₀ (t₀ + d.cumArrivalOffset θhat)

private lemma intervalIntegrable_contToll_integrand {T : ℝ} (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (fun u ↦ c.profileDeriv (arrivalQuantile d u - (t₀ + u))) volume a b := by
  have hT_nn : 0 ≤ T := le_trans ha.1 ha.2
  have hmeas_q : Measurable (fun u : ℝ ↦ arrivalQuantile d (min T (max 0 u))) := by
    have hmono : Monotone (fun u : ℝ ↦ arrivalQuantile d (min T (max 0 u))) := by
      intro x y hxy
      exact monotoneOn_arrivalQuantile d
        ⟨le_min hT_nn (le_max_left 0 x), min_le_left _ _⟩
        ⟨le_min hT_nn (le_max_left 0 y), min_le_left _ _⟩
        (min_le_min_left T (max_le_max_left 0 hxy))
    exact hmono.measurable
  let htrunc : ℝ → ℝ := fun u ↦
    c.profileDeriv (arrivalQuantile d (min T (max 0 u)) - (t₀ + u))
  have hmeas_tr : Measurable htrunc :=
    c.continuous_profileDeriv.measurable.comp
      (hmeas_q.sub (measurable_const.add measurable_id))
  set B := max (|d.thetaMin - (t₀ + T)| + 1) (|d.thetaMax - t₀| + 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-B) B) c.continuous_profileDeriv.continuousOn
  have hint_tr : IntervalIntegrable htrunc volume a b := by
    rw [intervalIntegrable_iff]
    refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M))).mono'
      hmeas_tr.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    have huIcc : u ∈ Icc 0 T := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hu
    have hqIcc := arrivalQuantile_mem_Icc d
      ⟨le_min hT_nn (le_max_left 0 u), min_le_left T (max 0 u)⟩
    have harg : arrivalQuantile d (min T (max 0 u)) - (t₀ + u) ∈ Icc (-B) B := by
      have h1 : |d.thetaMin - (t₀ + T)| + 1 ≤ B := le_max_left _ _
      have h2 : |d.thetaMax - t₀| + 1 ≤ B := le_max_right _ _
      have ha1 := neg_abs_le (d.thetaMin - (t₀ + T))
      have ha2 := le_abs_self (d.thetaMax - t₀)
      exact ⟨by linarith [hqIcc.1, huIcc.2], by linarith [hqIcc.2, huIcc.1]⟩
    exact hM _ harg
  refine hint_tr.congr fun u hu ↦ ?_
  have huIcc : u ∈ Icc 0 T := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hu
  dsimp [htrunc]
  rw [max_eq_right huIcc.1, min_eq_right huIcc.2]

theorem contDecisionCost_sub {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ θhat θ : ℝ) :
    contDecisionCost d c t₀ θhat θ - contDecisionCost d c t₀ θ θ =
      ∫ u in (d.cumArrivalOffset θ)..(d.cumArrivalOffset θhat),
        (c.profileDeriv (arrivalQuantile d u - (t₀ + u)) - c.profileDeriv (θ - (t₀ + u))) := by
  set u₀ := d.cumArrivalOffset θ
  set u₁ := d.cumArrivalOffset θhat
  have hT_nn : 0 ≤ T := le_trans d.thetaMin_nonneg
    (le_trans (le_of_lt d.thetaMin_lt_thetaMax) d.thetaMax_le_T)
  have hu₀ : u₀ ∈ Icc 0 T := ⟨d.cumArrivalOffset_nonneg θ, d.cumArrivalOffset_le_T θ⟩
  have hu₁ : u₁ ∈ Icc 0 T := ⟨d.cumArrivalOffset_nonneg θhat, d.cumArrivalOffset_le_T θhat⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_nn⟩
  have hint_neg : IntervalIntegrable (fun u ↦ -c.profileDeriv (θ - (t₀ + u))) volume u₀ u₁ :=
    ((c.continuous_profileDeriv.comp
      (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
  have hftc : c.cost θ (t₀ + u₁) - c.cost θ (t₀ + u₀) =
      ∫ u in u₀..u₁, (-c.profileDeriv (θ - (t₀ + u))) := by
    have hd : ∀ u ∈ uIcc u₀ u₁,
        HasDerivAt (fun v ↦ c.cost θ (t₀ + v)) (-c.profileDeriv (θ - (t₀ + u))) u := by
      intro u _
      simpa [Function.comp_def, mul_one] using
        (c.hasDerivAt_cost_snd θ (t₀ + u)).comp u ((hasDerivAt_id u).const_add t₀)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_neg).symm
  have htoll_sub : contToll d c t₀ (t₀ + u₁) - contToll d c t₀ (t₀ + u₀) =
      ∫ u in u₀..u₁, c.profileDeriv (arrivalQuantile d u - (t₀ + u)) := by
    have hm₀ : min T (max 0 ((t₀ + u₀) - t₀)) = u₀ := by
      simp [max_eq_right hu₀.1, min_eq_right hu₀.2]
    have hm₁ : min T (max 0 ((t₀ + u₁) - t₀)) = u₁ := by
      simp [max_eq_right hu₁.1, min_eq_right hu₁.2]
    simp only [contToll, hm₀, hm₁]
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_contToll_integrand d c t₀ h0 hu₁)
      (intervalIntegrable_contToll_integrand d c t₀ h0 hu₀)
  have hcomb : contDecisionCost d c t₀ θhat θ - contDecisionCost d c t₀ θ θ =
      (contToll d c t₀ (t₀ + u₁) - contToll d c t₀ (t₀ + u₀)) +
        (c.cost θ (t₀ + u₁) - c.cost θ (t₀ + u₀)) := by
    dsimp [contDecisionCost, u₀, u₁]; ring
  rw [hcomb, htoll_sub, hftc, ← intervalIntegral.integral_add
    (intervalIntegrable_contToll_integrand d c t₀ hu₀ hu₁) hint_neg]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-- Exact strategyproofness in the continuous-report limit (`prop:continuous_SP`,
`eq:continuous_SP`): for every true preferred arrival time $\theta \in [\theta^-, \theta^+]$ and
every report $\hat{\theta} \in \mathbb{R}$, $C_0(\theta; \theta) \le C_0(\hat{\theta}; \theta)$. -/
theorem contDecisionCost_le {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax) (θhat : ℝ) :
    contDecisionCost d c t₀ θ θ ≤ contDecisionCost d c t₀ θhat θ := by
  suffices h : 0 ≤ contDecisionCost d c t₀ θhat θ - contDecisionCost d c t₀ θ θ by linarith
  rw [contDecisionCost_sub]
  set u₀ := d.cumArrivalOffset θ
  set u₁ := d.cumArrivalOffset θhat
  have hu₁_T : u₁ ≤ T := d.cumArrivalOffset_le_T θhat
  rcases le_total u₀ u₁ with hle | hge
  · rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
    have hq_ge : θ ≤ arrivalQuantile d u :=
      le_arrivalQuantile_of_cumArrivalOffset_lt d (le_trans (le_of_lt hu.2) hu₁_T) hu.1
    have hmono := c.monotone_profileDeriv
      (show θ - (t₀ + u) ≤ arrivalQuantile d u - (t₀ + u) by linarith)
    linarith
  · rw [intervalIntegral.integral_symm, neg_nonneg, intervalIntegral.integral_of_le hge,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonpos measurableSet_Ioo fun u hu ↦ ?_
    have hq_le : arrivalQuantile d u ≤ θ :=
      arrivalQuantile_le_of_le_cumArrivalOffset d hθ (le_of_lt hu.2)
    have hmono := c.monotone_profileDeriv
      (show arrivalQuantile d u - (t₀ + u) ≤ θ - (t₀ + u) by linarith)
    linarith

/-- Strict strategyproofness in the continuous limit whenever $\tau(\hat{\theta}) \ne \tau(\theta)$
(`prop:continuous_SP` repaired, on $\mathcal{T} = [0, T]$): under `ScheduleDelayCost`
(`ddotMin > 0`), any report $\hat{\theta}$ that induces a distinct arrival time
$F(\hat{\theta}) \ne F(\theta)$ incurs a strictly higher generalized cost
$C_0(\theta; \theta) < C_0(\hat{\theta}; \theta)$ at $t_0 = 0$. -/
theorem contDecisionCost_lt_of_cumArrivalOffset_ne {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θ : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax)
    {θhat : ℝ} (hne : d.cumArrivalOffset θhat ≠ d.cumArrivalOffset θ) :
    contDecisionCost d c.toScheduleCostBase 0 θ θ <
      contDecisionCost d c.toScheduleCostBase 0 θhat θ := by
  suffices h : 0 < contDecisionCost d c.toScheduleCostBase 0 θhat θ -
      contDecisionCost d c.toScheduleCostBase 0 θ θ by linarith
  rw [contDecisionCost_sub]
  set u₀ := d.cumArrivalOffset θ
  set u₁ := d.cumArrivalOffset θhat
  have hu₀ : u₀ ∈ Icc 0 T := ⟨d.cumArrivalOffset_nonneg θ, d.cumArrivalOffset_le_T θ⟩
  have hu₁ : u₁ ∈ Icc 0 T := ⟨d.cumArrivalOffset_nonneg θhat, d.cumArrivalOffset_le_T θhat⟩
  have hθ0T : θ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ.1, le_trans hθ.2 d.thetaMax_le_T⟩
  have hslope_pos : 0 < c.ddotMin * (d.mu / d.peakRate) :=
    mul_pos c.ddotMin_pos (div_pos d.mu_pos d.peakRate_pos)
  rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
  · have hint_f : IntervalIntegrable
        (fun u ↦ c.profileDeriv (arrivalQuantile d u - (0 + u)) -
          c.profileDeriv (θ - (0 + u))) volume u₀ u₁ :=
      (intervalIntegrable_contToll_integrand d c.toScheduleCostBase 0 hu₀ hu₁).sub
        ((c.continuous_profileDeriv.comp
          (continuous_const.sub (continuous_const.add continuous_id))).intervalIntegrable _ _)
    have hlow_pt : ∀ u ∈ Ioc u₀ u₁,
        c.ddotMin * (d.mu / d.peakRate) * (u - u₀) ≤
          c.profileDeriv (arrivalQuantile d u - (0 + u)) - c.profileDeriv (θ - (0 + u)) := by
      intro u hu
      have huIcc : u ∈ Icc 0 T := ⟨le_trans hu₀.1 (le_of_lt hu.1), le_trans hu.2 hu₁.2⟩
      have hqIcc := arrivalQuantile_mem_Icc d huIcc
      have hq0T : arrivalQuantile d u ∈ Icc 0 T :=
        ⟨le_trans d.thetaMin_nonneg hqIcc.1, le_trans hqIcc.2 d.thetaMax_le_T⟩
      have hq_ge : θ ≤ arrivalQuantile d u :=
        le_arrivalQuantile_of_cumArrivalOffset_lt d huIcc.2 hu.1
      have hFq : d.cumArrivalOffset (arrivalQuantile d u) = u :=
        cumArrivalOffset_arrivalQuantile d huIcc
      have hlip := d.cumArrivalOffset_sub_le hq_ge
      rw [hFq] at hlip
      have hgap : (d.mu / d.peakRate) * (u - u₀) ≤ arrivalQuantile d u - θ := by
        have h1 : (d.mu / d.peakRate) * ((d.peakRate / d.mu) * (arrivalQuantile d u - θ)) =
            arrivalQuantile d u - θ := by
          field_simp [ne_of_gt d.mu_pos, ne_of_gt d.peakRate_pos]
        calc (d.mu / d.peakRate) * (u - u₀)
            ≤ (d.mu / d.peakRate) * ((d.peakRate / d.mu) * (arrivalQuantile d u - θ)) :=
              mul_le_mul_of_nonneg_left hlip
                (le_of_lt (div_pos d.mu_pos d.peakRate_pos))
          _ = arrivalQuantile d u - θ := h1
      have hθu : θ - (0 + u) ∈ Icc (-T) T :=
        ⟨by linarith [hθ0T.1, huIcc.2], by linarith [hθ0T.2, huIcc.1]⟩
      have hqu : arrivalQuantile d u - (0 + u) ∈ Icc (-T) T :=
        ⟨by linarith [hq0T.1, huIcc.2], by linarith [hq0T.2, huIcc.1]⟩
      have hbnd := (c.profileDeriv_sub_bounds hθu hqu
        (show θ - (0 + u) ≤ arrivalQuantile d u - (0 + u) by linarith)).1
      rw [show (arrivalQuantile d u - (0 + u)) - (θ - (0 + u)) = arrivalQuantile d u - θ by
        ring] at hbnd
      calc c.ddotMin * (d.mu / d.peakRate) * (u - u₀)
          = c.ddotMin * ((d.mu / d.peakRate) * (u - u₀)) := by ring
        _ ≤ c.ddotMin * (arrivalQuantile d u - θ) :=
            mul_le_mul_of_nonneg_left hgap (le_of_lt c.ddotMin_pos)
        _ ≤ c.profileDeriv (arrivalQuantile d u - (0 + u)) - c.profileDeriv (θ - (0 + u)) :=
            hbnd
    have hlin_int : (∫ u in u₀..u₁, c.ddotMin * (d.mu / d.peakRate) * (u - u₀)) =
        c.ddotMin * (d.mu / d.peakRate) * (u₁ - u₀) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc u₀ u₁,
          HasDerivAt (fun v ↦ c.ddotMin * (d.mu / d.peakRate) / 2 * (v - u₀) ^ 2)
            (c.ddotMin * (d.mu / d.peakRate) * (u - u₀)) u := by
        intro u _
        have hp : HasDerivAt (fun v : ℝ ↦ (v - u₀) ^ 2) (2 * (u - u₀) ^ 1 * 1) u := by
          simpa [Function.comp_def] using
            (hasDerivAt_pow 2 (u - u₀)).comp u ((hasDerivAt_id u).sub_const u₀)
        convert hp.const_mul (c.ddotMin * (d.mu / d.peakRate) / 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      ring
    have hmono_int : (∫ u in u₀..u₁, c.ddotMin * (d.mu / d.peakRate) * (u - u₀)) ≤
        ∫ u in u₀..u₁,
          (c.profileDeriv (arrivalQuantile d u - (0 + u)) - c.profileDeriv (θ - (0 + u))) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hlt),
        intervalIntegral.integral_of_le (le_of_lt hlt)]
      refine setIntegral_mono_on
        (((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
          u₀ u₁ |> (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hlt)).mp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hlt)).mp hint_f)
        measurableSet_Ioc hlow_pt
    have hpos_val : 0 < c.ddotMin * (d.mu / d.peakRate) * (u₁ - u₀) ^ 2 / 2 :=
      div_pos (mul_pos hslope_pos (sq_pos_of_pos (sub_pos.mpr hlt))) (by norm_num)
    linarith
  · have hint_f : IntervalIntegrable
        (fun u ↦ c.profileDeriv (arrivalQuantile d u - (0 + u)) -
          c.profileDeriv (θ - (0 + u))) volume u₁ u₀ :=
      (intervalIntegrable_contToll_integrand d c.toScheduleCostBase 0 hu₁ hu₀).sub
        ((c.continuous_profileDeriv.comp
          (continuous_const.sub (continuous_const.add continuous_id))).intervalIntegrable _ _)
    have hlow_pt : ∀ u ∈ Ioo u₁ u₀,
        c.ddotMin * (d.mu / d.peakRate) * (u₀ - u) ≤
          c.profileDeriv (θ - (0 + u)) - c.profileDeriv (arrivalQuantile d u - (0 + u)) := by
      intro u hu
      have huIcc : u ∈ Icc 0 T :=
        ⟨le_trans hu₁.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) hu₀.2⟩
      have hqIcc := arrivalQuantile_mem_Icc d huIcc
      have hq0T : arrivalQuantile d u ∈ Icc 0 T :=
        ⟨le_trans d.thetaMin_nonneg hqIcc.1, le_trans hqIcc.2 d.thetaMax_le_T⟩
      have hq_le : arrivalQuantile d u ≤ θ :=
        arrivalQuantile_le_of_le_cumArrivalOffset d hθ (le_of_lt hu.2)
      have hFq : d.cumArrivalOffset (arrivalQuantile d u) = u :=
        cumArrivalOffset_arrivalQuantile d huIcc
      have hlip := d.cumArrivalOffset_sub_le hq_le
      rw [hFq] at hlip
      have hgap : (d.mu / d.peakRate) * (u₀ - u) ≤ θ - arrivalQuantile d u := by
        have h1 : (d.mu / d.peakRate) * ((d.peakRate / d.mu) * (θ - arrivalQuantile d u)) =
            θ - arrivalQuantile d u := by
          field_simp [ne_of_gt d.mu_pos, ne_of_gt d.peakRate_pos]
        calc (d.mu / d.peakRate) * (u₀ - u)
            ≤ (d.mu / d.peakRate) * ((d.peakRate / d.mu) * (θ - arrivalQuantile d u)) :=
              mul_le_mul_of_nonneg_left hlip
                (le_of_lt (div_pos d.mu_pos d.peakRate_pos))
          _ = θ - arrivalQuantile d u := h1
      have hqu : arrivalQuantile d u - (0 + u) ∈ Icc (-T) T :=
        ⟨by linarith [hq0T.1, huIcc.2], by linarith [hq0T.2, huIcc.1]⟩
      have hθu : θ - (0 + u) ∈ Icc (-T) T :=
        ⟨by linarith [hθ0T.1, huIcc.2], by linarith [hθ0T.2, huIcc.1]⟩
      have hbnd := (c.profileDeriv_sub_bounds hqu hθu
        (show arrivalQuantile d u - (0 + u) ≤ θ - (0 + u) by linarith)).1
      rw [show (θ - (0 + u)) - (arrivalQuantile d u - (0 + u)) = θ - arrivalQuantile d u by
        ring] at hbnd
      calc c.ddotMin * (d.mu / d.peakRate) * (u₀ - u)
          = c.ddotMin * ((d.mu / d.peakRate) * (u₀ - u)) := by ring
        _ ≤ c.ddotMin * (θ - arrivalQuantile d u) :=
            mul_le_mul_of_nonneg_left hgap (le_of_lt c.ddotMin_pos)
        _ ≤ c.profileDeriv (θ - (0 + u)) - c.profileDeriv (arrivalQuantile d u - (0 + u)) :=
            hbnd
    have hlin_int : (∫ u in u₁..u₀, c.ddotMin * (d.mu / d.peakRate) * (u₀ - u)) =
        c.ddotMin * (d.mu / d.peakRate) * (u₀ - u₁) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc u₁ u₀,
          HasDerivAt (fun v ↦ -(c.ddotMin * (d.mu / d.peakRate) / 2 * (u₀ - v) ^ 2))
            (c.ddotMin * (d.mu / d.peakRate) * (u₀ - u)) u := by
        intro u _
        have hsub : HasDerivAt (fun v : ℝ ↦ u₀ - v) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub u₀
        have hp : HasDerivAt (fun v : ℝ ↦ (u₀ - v) ^ 2) (2 * (u₀ - u) ^ 1 * (-1)) u := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (u₀ - u)).comp u hsub
        convert (hp.const_mul (c.ddotMin * (d.mu / d.peakRate) / 2)).neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
      ring
    rw [intervalIntegral.integral_symm]
    have hneg_eq : -(∫ u in u₁..u₀,
        (c.profileDeriv (arrivalQuantile d u - (0 + u)) - c.profileDeriv (θ - (0 + u)))) =
        ∫ u in u₁..u₀,
          (c.profileDeriv (θ - (0 + u)) - c.profileDeriv (arrivalQuantile d u - (0 + u))) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext u; ring
    rw [hneg_eq]
    have hint_rev : IntervalIntegrable
        (fun u ↦ c.profileDeriv (θ - (0 + u)) -
          c.profileDeriv (arrivalQuantile d u - (0 + u))) volume u₁ u₀ := by
      convert hint_f.neg using 1; ext u; dsimp; ring
    have hmono_int : (∫ u in u₁..u₀, c.ddotMin * (d.mu / d.peakRate) * (u₀ - u)) ≤
        ∫ u in u₁..u₀,
          (c.profileDeriv (θ - (0 + u)) - c.profileDeriv (arrivalQuantile d u - (0 + u))) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hgt),
        intervalIntegral.integral_of_le (le_of_lt hgt),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_mono_on
        ((((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
          u₁ u₀ |> (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hgt)).mp)).mono_set
          Ioo_subset_Ioc_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hgt)).mp hint_rev).mono_set
          Ioo_subset_Ioc_self)
        measurableSet_Ioo hlow_pt
    have hpos_val : 0 < c.ddotMin * (d.mu / d.peakRate) * (u₀ - u₁) ^ 2 / 2 :=
      div_pos (mul_pos hslope_pos (sq_pos_of_pos (sub_pos.mpr hgt))) (by norm_num)
    linarith

/-- Strict strategyproofness on $[\theta^-, \theta^+]$ under strictly positive interior density
(`prop:continuous_SP`, on $\mathcal{T} = [0, T]$): when $\nu > 0$ on $(\theta^-, \theta^+)$, $F$ is
strictly increasing on $[\theta^-, \theta^+]$, so $C_0(\theta; \theta) < C_0(\hat{\theta}; \theta)$
for all distinct $\hat{\theta} \ne \theta$ in $[\theta^-, \theta^+]$ at $t_0 = 0$. -/
theorem contDecisionCost_lt_of_nu_pos {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    (hpos : ∀ ξ ∈ Ioo d.thetaMin d.thetaMax, 0 < d.nu ξ)
    {θ θhat : ℝ} (hθ : θ ∈ Icc d.thetaMin d.thetaMax)
    (hθhat : θhat ∈ Icc d.thetaMin d.thetaMax) (hne : θhat ≠ θ) :
    contDecisionCost d c.toScheduleCostBase 0 θ θ <
      contDecisionCost d c.toScheduleCostBase 0 θhat θ := by
  refine contDecisionCost_lt_of_cumArrivalOffset_ne d c hθ ?_
  have hstrict : ∀ a b : ℝ, a ∈ Icc d.thetaMin d.thetaMax →
      b ∈ Icc d.thetaMin d.thetaMax → a < b →
      d.cumArrivalOffset a < d.cumArrivalOffset b := by
    intro a b ha hb hab
    set m := (a + b) / 2
    have hmIoo : m ∈ Ioo d.thetaMin d.thetaMax :=
      ⟨by dsimp [m]; linarith [ha.1], by dsimp [m]; linarith [hb.2]⟩
    have hpos_m : 0 < d.nu m := hpos m hmIoo
    have hcont : ContinuousOn d.nu (Icc a b) :=
      d.continuousOn_nu.mono (Icc_subset_Icc ha.1 hb.2)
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
        rw [Real.dist_eq]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        rw [abs_lt]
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
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (hstrict θhat θ hθhat hθ hlt)
  · exact ne_of_gt (hstrict θ θhat hθ hθhat hgt)

/-- Uniform $O(\Delta)$ convergence of the slot-based managed lane toll $p^*_\Delta$ to the
continuous Pigovian toll $p^*_0$ on $\mathcal{T} = [0, T]$ (Section 7.2, `paper.tex:2230-2236`):
unconditionally for every `DemandDensity T` and `ScheduleDelayCost T`,
$|p^*_\Delta(t) - p^*_0(t)| \le \frac{1}{2} \ddot{c}_{\max} T \Delta$ uniformly for all
$t \in [0, T]$. -/
theorem SlotGrid.abs_toll_sub_contToll_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |g.toll d c.toScheduleCostBase 0 t - contToll d c.toScheduleCostBase 0 t| ≤
      (c.ddotMax * T / 2) * g.delta := by
  have hdmax_pos : 0 < c.ddotMax := c.ddotMax_pos g.T_pos
  have hq_in_slot : ∀ (k : ℕ) (u : ℝ),
      u ∈ Ioo (g.slotStart d 0 k - 0) (g.slotEnd d 0 k - 0) →
        arrivalQuantile d u ∈ Icc (g.slotLeft k) (g.slotRight k) := by
    intro k u hu
    have hL_eq : g.slotStart d 0 k - 0 = d.cumArrivalOffset (g.slotLeft k) := by
      rw [g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset]; ring
    have hR_eq : g.slotEnd d 0 k - 0 = d.cumArrivalOffset (g.slotRight k) := by
      rw [g.slotEnd_def, g.slotStart_def, g.cumSlotWidth_eq_cumArrivalOffset,
        ← g.slotRight_eq_slotLeft_succ]; ring
    have huL : d.cumArrivalOffset (g.slotLeft k) < u := by linarith [hu.1, hL_eq]
    have huR : u < d.cumArrivalOffset (g.slotRight k) := by linarith [hu.2, hR_eq]
    have huT : u ≤ T := le_trans (le_of_lt huR) (d.cumArrivalOffset_le_T _)
    refine ⟨le_arrivalQuantile_of_cumArrivalOffset_lt d huT huL, ?_⟩
    have hFr_pos : 0 < d.cumArrivalOffset (g.slotRight k) :=
      lt_of_le_of_lt (d.cumArrivalOffset_nonneg _) (lt_trans huL huR)
    have hmin_lt : d.thetaMin < g.slotRight k := by
      by_contra hle
      push Not at hle
      rw [d.cumArrivalOffset_of_le_thetaMin hle] at hFr_pos
      exact lt_irrefl _ hFr_pos
    set b := min (g.slotRight k) d.thetaMax
    have hb_mem : b ∈ Icc d.thetaMin d.thetaMax :=
      ⟨le_min (le_of_lt hmin_lt) (le_of_lt d.thetaMin_lt_thetaMax), min_le_right _ _⟩
    have hFb_eq : d.cumArrivalOffset b = d.cumArrivalOffset (g.slotRight k) := by
      by_cases h : g.slotRight k ≤ d.thetaMax
      · simp [b, min_eq_left h]
      · push Not at h
        rw [show b = d.thetaMax from min_eq_right (le_of_lt h),
          d.cumArrivalOffset_of_thetaMax_le le_rfl,
          d.cumArrivalOffset_of_thetaMax_le (le_of_lt h)]
    exact le_trans (arrivalQuantile_le_of_le_cumArrivalOffset d hb_mem
      (hFb_eq ▸ le_of_lt huR)) (min_le_left _ _)
  have hslot_step : ∀ (k : ℕ) (hk : k < g.M) {x : ℝ}
      (hx : x ∈ Icc (g.slotStart d 0 k) (g.slotEnd d 0 k)),
      |(g.toll d c.toScheduleCostBase 0 x -
          g.toll d c.toScheduleCostBase 0 (g.slotStart d 0 k)) -
        (contToll d c.toScheduleCostBase 0 x -
          contToll d c.toScheduleCostBase 0 (g.slotStart d 0 k))| ≤
        (c.ddotMax / 2) * g.delta * (x - g.slotStart d 0 k) := by
    intro k hk x hx
    set tb := g.slotStart d 0 k
    have htb_curr : tb ∈ Icc (g.slotStart d 0 k) (g.slotEnd d 0 k) :=
      ⟨le_rfl, g.slotStart_le_slotEnd d 0 k⟩
    have htb0 : 0 ≤ tb - 0 := by
      have := g.monotone_slotStart d 0 (Nat.zero_le k)
      rw [g.slotStart_zero] at this
      dsimp [tb]; linarith
    have hx0 : 0 ≤ x - 0 := by linarith [hx.1, htb0]
    have hxT : x - 0 ≤ T := by
      have hend : g.slotEnd d 0 k ≤ 0 + T := by
        rw [g.slotEnd_def, ← g.slotStart_M d 0]
        exact g.monotone_slotStart d 0 (Nat.succ_le_of_lt hk)
      linarith [hx.2]
    have htbT : tb - 0 ≤ T := by linarith [hx.1, hxT]
    have htb_le_x : tb - 0 ≤ x - 0 := by linarith [hx.1]
    have hint_sk : IntervalIntegrable
        (fun u ↦ c.profileDeriv (g.slotCenter k - (0 + u))) volume (tb - 0) (x - 0) :=
      (c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).intervalIntegrable _ _
    have hdt_step : g.toll d c.toScheduleCostBase 0 x -
        g.toll d c.toScheduleCostBase 0 tb =
        ∫ u in (tb - 0)..(x - 0), c.profileDeriv (g.slotCenter k - (0 + u)) := by
      rw [g.toll_eq_on_slot d c.toScheduleCostBase 0 hk hx,
        g.toll_eq_on_slot d c.toScheduleCostBase 0 hk htb_curr]
      have hd : ∀ u ∈ uIcc (tb - 0) (x - 0),
          HasDerivAt (fun v ↦ -c.cost (g.slotCenter k) (0 + v))
            (c.profileDeriv (g.slotCenter k - (0 + u))) u := by
        intro u _
        have h1 := (c.hasDerivAt_cost_snd (g.slotCenter k) (0 + u)).comp u
          ((hasDerivAt_id u).const_add 0)
        convert h1.neg using 1 <;> [ext v; skip] <;> simp [Function.comp_def]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sk
      rw [hftc]; ring_nf
    have hct_step : contToll d c.toScheduleCostBase 0 x -
        contToll d c.toScheduleCostBase 0 tb =
        ∫ u in (tb - 0)..(x - 0), c.profileDeriv (arrivalQuantile d u - (0 + u)) := by
      simp only [contToll, max_eq_right hx0, min_eq_right hxT,
        max_eq_right htb0, min_eq_right htbT]
      exact intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_contToll_integrand d c.toScheduleCostBase 0
          ⟨le_rfl, le_of_lt g.T_pos⟩ ⟨hx0, hxT⟩)
        (intervalIntegrable_contToll_integrand d c.toScheduleCostBase 0
          ⟨le_rfl, le_of_lt g.T_pos⟩ ⟨htb0, htbT⟩)
    have hint_ck := intervalIntegrable_contToll_integrand d c.toScheduleCostBase 0
      ⟨htb0, htbT⟩ ⟨hx0, hxT⟩
    rw [hdt_step, hct_step, ← intervalIntegral.integral_sub hint_sk hint_ck]
    calc |∫ u in (tb - 0)..(x - 0),
          (c.profileDeriv (g.slotCenter k - (0 + u)) -
            c.profileDeriv (arrivalQuantile d u - (0 + u)))|
        ≤ ∫ u in (tb - 0)..(x - 0),
            |c.profileDeriv (g.slotCenter k - (0 + u)) -
              c.profileDeriv (arrivalQuantile d u - (0 + u))| :=
          intervalIntegral.abs_integral_le_integral_abs htb_le_x
      _ ≤ ∫ _u in (tb - 0)..(x - 0), (c.ddotMax / 2) * g.delta := by
          rw [intervalIntegral.integral_of_le htb_le_x, intervalIntegral.integral_of_le htb_le_x]
          refine integral_mono_ae ((hint_sk.sub hint_ck).abs.1)
            (intervalIntegrable_const.1) ?_
          have hae : ∀ᵐ u ∂(volume.restrict (Ioc (tb - 0) (x - 0))),
              u ∈ Ioo (tb - 0) (x - 0) := by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [hae] with u hu
          have hu_slot : u ∈ Ioo (g.slotStart d 0 k - 0) (g.slotEnd d 0 k - 0) :=
            ⟨hu.1, lt_of_lt_of_le hu.2 (by linarith [hx.2])⟩
          have hq_mem := hq_in_slot k u hu_slot
          have hdist : |g.slotCenter k - arrivalQuantile d u| ≤ g.delta / 2 := by
            rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add] at hq_mem
            rw [abs_le]
            exact ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩
          have huIcc : u ∈ Icc 0 T :=
            ⟨le_trans htb0 (le_of_lt hu.1), le_trans (le_of_lt hu.2) hxT⟩
          have hq0T : arrivalQuantile d u ∈ Icc 0 T := by
            have hL0 : 0 ≤ g.slotLeft k := by
              rw [g.slotLeft_def]
              exact mul_nonneg (Nat.cast_nonneg k) (le_of_lt g.delta_pos)
            have hRT : g.slotRight k ≤ T := by
              calc g.slotRight k = ((k + 1 : ℕ) : ℝ) * g.delta := g.slotRight_def k
                _ ≤ (g.M : ℝ) * g.delta :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk)
                      (le_of_lt g.delta_pos)
                _ = T := g.M_mul_delta
            exact ⟨le_trans hL0 hq_mem.1, le_trans hq_mem.2 hRT⟩
          have hsc0T := g.slotCenter_mem_Icc hk
          have hqu_mem : arrivalQuantile d u - (0 + u) ∈ Icc (-T) T :=
            ⟨by linarith [hq0T.1, huIcc.2], by linarith [hq0T.2, huIcc.1]⟩
          have hsu_mem : g.slotCenter k - (0 + u) ∈ Icc (-T) T :=
            ⟨by linarith [hsc0T.1, huIcc.2], by linarith [hsc0T.2, huIcc.1]⟩
          have hlip := c.abs_profileDeriv_sub_le hqu_mem hsu_mem
          rw [show (g.slotCenter k - (0 + u)) - (arrivalQuantile d u - (0 + u)) =
            g.slotCenter k - arrivalQuantile d u by ring] at hlip
          calc |c.profileDeriv (g.slotCenter k - (0 + u)) -
                c.profileDeriv (arrivalQuantile d u - (0 + u))|
              ≤ c.ddotMax * |g.slotCenter k - arrivalQuantile d u| := hlip
            _ ≤ c.ddotMax * (g.delta / 2) :=
                mul_le_mul_of_nonneg_left hdist (le_of_lt hdmax_pos)
            _ = (c.ddotMax / 2) * g.delta := by ring
      _ = (c.ddotMax / 2) * g.delta * (x - tb) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hslot_err : ∀ k : ℕ, k < g.M →
      ∀ x ∈ Icc (g.slotStart d 0 k) (g.slotEnd d 0 k),
        |g.toll d c.toScheduleCostBase 0 x - contToll d c.toScheduleCostBase 0 x| ≤
          (c.ddotMax / 2) * g.delta * (x - 0) := by
    intro k
    induction k with
    | zero =>
      intro hk x hx
      have h0 := hslot_step 0 hk hx
      rw [g.slotStart_zero, g.toll_start] at h0
      have hct0 : contToll d c.toScheduleCostBase 0 0 = 0 := by
        simp [contToll, le_of_lt g.T_pos]
      rw [hct0] at h0
      simpa using h0
    | succ k ih =>
      intro hk1 x hx
      have hk : k < g.M := Nat.lt_of_succ_lt hk1
      set tb := g.slotStart d 0 (k + 1)
      have hprev := ih hk tb ⟨g.slotStart_le_slotEnd d 0 k, le_rfl⟩
      have hstep := hslot_step (k + 1) hk1 hx
      calc |g.toll d c.toScheduleCostBase 0 x - contToll d c.toScheduleCostBase 0 x|
          = |(g.toll d c.toScheduleCostBase 0 tb - contToll d c.toScheduleCostBase 0 tb) +
             ((g.toll d c.toScheduleCostBase 0 x - g.toll d c.toScheduleCostBase 0 tb) -
              (contToll d c.toScheduleCostBase 0 x - contToll d c.toScheduleCostBase 0 tb))| := by
              ring_nf
        _ ≤ |g.toll d c.toScheduleCostBase 0 tb - contToll d c.toScheduleCostBase 0 tb| +
            |(g.toll d c.toScheduleCostBase 0 x - g.toll d c.toScheduleCostBase 0 tb) -
             (contToll d c.toScheduleCostBase 0 x - contToll d c.toScheduleCostBase 0 tb)| :=
              abs_add_le _ _
        _ ≤ (c.ddotMax / 2) * g.delta * (tb - 0) + (c.ddotMax / 2) * g.delta * (x - tb) :=
              add_le_add hprev hstep
        _ = (c.ddotMax / 2) * g.delta * (x - 0) := by ring
  have ht' : t ∈ Icc (0 : ℝ) (0 + T) := by simpa using ht
  obtain ⟨k, hkM, htk⟩ := g.exists_slot_of_mem_active d ht'
  have h1 := hslot_err k hkM t htk
  have htT : t - 0 ≤ T := by linarith [ht.2]
  have hcoeff_nn : 0 ≤ (c.ddotMax / 2) * g.delta :=
    mul_nonneg (div_nonneg (le_of_lt hdmax_pos) (by norm_num)) (le_of_lt g.delta_pos)
  calc |g.toll d c.toScheduleCostBase 0 t - contToll d c.toScheduleCostBase 0 t|
      ≤ (c.ddotMax / 2) * g.delta * (t - 0) := h1
    _ ≤ (c.ddotMax / 2) * g.delta * T := mul_le_mul_of_nonneg_left htT hcoeff_nn
    _ = (c.ddotMax * T / 2) * g.delta := by ring

end

end Papers.arxiv_2606_17400
