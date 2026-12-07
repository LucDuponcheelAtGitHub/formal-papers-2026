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

public import Papers.arxiv_2606_17400.DecisionCost

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Active-Window Start-Time Optimization and Perturbation Bound

This module formalizes strategyproofness in the large (`dfn:SP`), the continuous-vs-coarse
active-window start-time theory of Appendix B.6.1 (`app:DSO_start_time`: `eq:a_opt`, `eq:a_FOC`,
`eq:a_Lip`), and right-endpoint vanishing of the slot-based managed lane toll at the optimal
active-period start time (`paper.tex:1025-1026`, `fig:toll_pattern`).

## Main declarations

- `SlotGrid.IsStrategyproof`: strategyproofness in the large (`dfn:SP`).
- `profileStartObj`, `profileStartFoc`, `contOptStart`: continuous-DSO start-time objective
  (`eq:a_opt`), first-order condition (`eq:a_FOC`), and unique optimal start time $a_0$
  (`contOptStart_foc`, `contOptStart_unique`, `contOptStart_le`, `contOptStart_mem_Icc`).
- `SlotGrid.slotStartFoc`, `SlotGrid.slotOptStart`, `SlotGrid.slotOptStart_foc`,
  `SlotGrid.slotOptStart_le`: coarse-report start-time first-order condition and global
  optimality of $\tilde{a}$.
- `SlotGrid.toll_slotOptStart_end`: right-endpoint toll vanishing $p^*_\Delta(\tilde{a} + T) = 0$.
- `SlotGrid.abs_slotOptStart_sub_contOptStart_le`: Lipschitz start-time perturbation bound
  $|\tilde{a} - a_0| \le \Delta / 2$ (`eq:a_Lip`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 3.3 (`paper.tex:1025-1026`, `fig:toll_pattern`), Section 4.1
  (`dfn:SP`, `eq:SP`), and Appendix B.6.1 (`app:DSO_start_time`, `eq:a_opt`, `eq:a_FOC`,
  `eq:a_Lip`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

namespace SlotGrid

/-- Strategyproofness in the large (`dfn:SP`, `eq:SP`): no vehicle with true preferred arrival time
$\theta \in [\theta^-, \theta^+]$ can strictly reduce its continuum decision cost by reporting a
slot $s_j \in \mathcal{S}_\Delta$ other than $r_\Delta(\theta)$. -/
@[expose] def IsStrategyproof {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) : Prop :=
  ∀ θ ∈ Icc d.thetaMin d.thetaMax, ∀ j < g.M,
    g.decisionCost d c t₀ (g.roundIdx θ).1 θ ≤ g.decisionCost d c t₀ j θ

end SlotGrid

/-! ### Continuous-DSO Start Time, First-Order Condition, and Perturbation Bound -/

/-- Sorted schedule delay objective $\int_{\theta^-}^{\theta^+} \nu(\theta)\,
c(\tilde{\theta}(\theta), a + F(\theta))\,d\theta$ for a continuous target profile $\tilde{\theta}$
as a function of the active-window start time $a \in \mathbb{R}$ (`eq:a_opt`). -/
@[expose] noncomputable def profileStartObj {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * c.cost (θtilde θ) (a + d.cumArrivalOffset θ)

/-- First-order residual $\Phi_{\tilde{\theta}}(a) = -\int_{\theta^-}^{\theta^+} \nu(\theta)\,
f'(\tilde{\theta}(\theta) - (a + F(\theta)))\,d\theta = \sum c_t(\tilde{\theta}, \tau^*(a))$
(`eq:a_FOC`). -/
@[expose] noncomputable def profileStartFoc {T : ℝ} (d : DemandDensity T) (c : ScheduleCostBase)
    (θtilde : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ θ in d.thetaMin..d.thetaMax,
    d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)))

private lemma intervalIntegrable_nu_mul_of_continuousOn {T : ℝ} (d : DemandDensity T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc d.thetaMin d.thetaMax)) :
    IntervalIntegrable (fun θ ↦ d.nu θ * h θ) volume d.thetaMin d.thetaMax :=
  (d.continuousOn_nu.mul hh).intervalIntegrable_of_Icc (le_of_lt d.thetaMin_lt_thetaMax)

/-- Strong monotonicity and Lipschitz continuity of `profileStartFoc`: for any continuous target
profile $\tilde{\theta}$ whose deviations at $a$ and $b$ stay within $[-T, T]$, the FOC map
satisfies $N \ddot{c}_{\min} (b - a) \le \Phi(b) - \Phi(a) \le N \ddot{c}_{\max} (b - a)$ for
$a \le b$. -/
theorem profileStartFoc_sub_bounds {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax))
    {a b : ℝ} (hab : a ≤ b)
    (ha_mem : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
      θtilde θ - (a + d.cumArrivalOffset θ) ∈ Icc (-T) T)
    (hb_mem : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
      θtilde θ - (b + d.cumArrivalOffset θ) ∈ Icc (-T) T) :
    d.totalMass * c.ddotMin * (b - a) ≤
        profileStartFoc d c.toScheduleCostBase θtilde b -
          profileStartFoc d c.toScheduleCostBase θtilde a ∧
      profileStartFoc d c.toScheduleCostBase θtilde b -
          profileStartFoc d c.toScheduleCostBase θtilde a ≤
        d.totalMass * c.ddotMax * (b - a) := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hint_a : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  have hint_b : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  have hdiff : profileStartFoc d c.toScheduleCostBase θtilde b -
      profileStartFoc d c.toScheduleCostBase θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
        (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
          c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
    rw [profileStartFoc, profileStartFoc, ← intervalIntegral.integral_sub hint_b hint_a]
    congr 1; ext θ; ring
  rw [hdiff]
  have hint_mid : IntervalIntegrable
      (fun θ ↦ d.nu θ * (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
        c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
      (c.continuous_profileDeriv.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn)))
  constructor
  · have hlow : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMin * (b - a))) ≤
        ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
          (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
      refine intervalIntegral.integral_mono_on hle
        ((d.intervalIntegrable_nu _ _).mul_const _) hint_mid fun θ hθ ↦ ?_
      have h1 : θtilde θ - (b + d.cumArrivalOffset θ) ≤ θtilde θ - (a + d.cumArrivalOffset θ) := by
        linarith
      have hbnd := (c.profileDeriv_sub_bounds (hb_mem θ hθ) (ha_mem θ hθ) h1).1
      rw [show (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (b + d.cumArrivalOffset θ)) = b - a by ring] at hbnd
      exact mul_le_mul_of_nonneg_left hbnd (d.nu_nonneg θ)
    have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMin * (b - a))) =
        d.totalMass * c.ddotMin * (b - a) := by
      rw [intervalIntegral.integral_mul_const, d.totalMass_def]
      ring
    linarith
  · have hhigh : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
          (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))) ≤
        ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMax * (b - a)) := by
      refine intervalIntegral.integral_mono_on hle hint_mid
        ((d.intervalIntegrable_nu _ _).mul_const _) fun θ hθ ↦ ?_
      have h1 : θtilde θ - (b + d.cumArrivalOffset θ) ≤ θtilde θ - (a + d.cumArrivalOffset θ) := by
        linarith
      have hbnd := (c.profileDeriv_sub_bounds (hb_mem θ hθ) (ha_mem θ hθ) h1).2
      rw [show (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (b + d.cumArrivalOffset θ)) = b - a by ring] at hbnd
      exact mul_le_mul_of_nonneg_left hbnd (d.nu_nonneg θ)
    have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (c.ddotMax * (b - a))) =
        d.totalMass * c.ddotMax * (b - a) := by
      rw [intervalIntegral.integral_mul_const, d.totalMass_def]
      ring
    linarith

theorem continuous_profileStartFoc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax)) :
    Continuous (profileStartFoc d c.toScheduleCostBase θtilde) := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hg_cont : ContinuousOn (fun θ ↦ θtilde θ - d.cumArrivalOffset θ)
      (Icc d.thetaMin d.thetaMax) :=
    hcont.sub d.continuous_cumArrivalOffset.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  rw [Metric.continuous_iff]
  intro a ε hε
  set R : ℝ := B + |a| + 1
  have huc : UniformContinuousOn c.profileDeriv (Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous c.continuous_profileDeriv.continuousOn
  set η : ℝ := ε / (d.totalMass + 1)
  have hη : 0 < η := div_pos hε (by linarith [d.totalMass_pos])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun b hba ↦ ?_⟩
  rw [Real.dist_eq] at hba ⊢
  have hba1 : |b - a| ≤ 1 := le_of_lt (lt_of_lt_of_le hba (min_le_left _ _))
  have hbaδ : |b - a| < δ₁ := lt_of_lt_of_le hba (min_le_right _ _)
  have hint : ∀ x : ℝ, IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (x + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax := fun x ↦
    intervalIntegrable_nu_mul_of_continuousOn d
      (c.continuous_profileDeriv.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  have hsub : profileStartFoc d c.toScheduleCostBase θtilde b -
      profileStartFoc d c.toScheduleCostBase θtilde a =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
        (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
          c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
    rw [profileStartFoc, profileStartFoc, ← intervalIntegral.integral_sub (hint b) (hint a)]
    congr 1; ext θ; ring
  have hint_abs : IntervalIntegrable
      (fun θ ↦ d.nu θ * |c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
        c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))|)
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact ((c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
      (c.continuous_profileDeriv.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn)))).abs
  have hpt : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
      d.nu θ * |c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
        c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))| ≤ d.nu θ * η := by
    intro θ hθ
    have hBθ : |θtilde θ - d.cumArrivalOffset θ| ≤ B := by
      simpa [Real.norm_eq_abs] using hB θ hθ
    have hmem_a : θtilde θ - (a + d.cumArrivalOffset θ) ∈ Icc (-R) R := by
      rw [show θtilde θ - (a + d.cumArrivalOffset θ) =
        (θtilde θ - d.cumArrivalOffset θ) - a by ring]
      have h1 : |(θtilde θ - d.cumArrivalOffset θ) - a| ≤ R := by
        calc |(θtilde θ - d.cumArrivalOffset θ) - a|
            ≤ |θtilde θ - d.cumArrivalOffset θ| + |a| := abs_sub _ _
          _ ≤ B + |a| + 1 := by linarith
      exact abs_le.mp h1
    have hmem_b : θtilde θ - (b + d.cumArrivalOffset θ) ∈ Icc (-R) R := by
      rw [show θtilde θ - (b + d.cumArrivalOffset θ) =
        (θtilde θ - d.cumArrivalOffset θ) - a - (b - a) by ring]
      have h1 : |(θtilde θ - d.cumArrivalOffset θ) - a - (b - a)| ≤ R := by
        calc |(θtilde θ - d.cumArrivalOffset θ) - a - (b - a)|
            ≤ |(θtilde θ - d.cumArrivalOffset θ) - a| + |b - a| := abs_sub _ _
          _ ≤ (|θtilde θ - d.cumArrivalOffset θ| + |a|) + 1 := add_le_add (abs_sub _ _) hba1
          _ ≤ R := by dsimp [R]; linarith
      exact abs_le.mp h1
    have hdist : dist (θtilde θ - (a + d.cumArrivalOffset θ))
        (θtilde θ - (b + d.cumArrivalOffset θ)) < δ₁ := by
      rw [Real.dist_eq, show (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (b + d.cumArrivalOffset θ)) = b - a by ring]
      exact hbaδ
    have hη_lt := hδ₁ _ hmem_a _ hmem_b hdist
    rw [Real.dist_eq] at hη_lt
    exact mul_le_mul_of_nonneg_left (le_of_lt hη_lt) (d.nu_nonneg θ)
  have hint_sub : IntervalIntegrable
      (fun θ ↦ d.nu θ * (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
        c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax :=
    intervalIntegrable_nu_mul_of_continuousOn d
      ((c.continuous_profileDeriv.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
        (c.continuous_profileDeriv.comp_continuousOn
          (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))))
  calc |profileStartFoc d c.toScheduleCostBase θtilde b -
        profileStartFoc d c.toScheduleCostBase θtilde a|
      ≤ ∫ θ in d.thetaMin..d.thetaMax,
          |d.nu θ * (c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))| := by
        rw [hsub]; exact intervalIntegral.abs_integral_le_integral_abs hle
    _ = ∫ θ in d.thetaMin..d.thetaMax,
          d.nu θ * |c.profileDeriv (θtilde θ - (a + d.cumArrivalOffset θ)) -
            c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))| := by
        congr 1; ext θ; rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ)]
    _ ≤ ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * η :=
        intervalIntegral.integral_mono_on hle hint_abs ((d.intervalIntegrable_nu _ _).mul_const _)
          hpt
    _ = d.totalMass * η := by rw [intervalIntegral.integral_mul_const, d.totalMass_def]
    _ < (d.totalMass + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
    _ = ε := mul_div_cancel₀ ε (by linarith [d.totalMass_pos])

private lemma profileStartFoc_lt_zero_of_lt_min {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θtilde : ℝ → ℝ}
    (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax)) {b : ℝ}
    (hpos : ∀ θ ∈ Icc d.thetaMin d.thetaMax, 0 < θtilde θ - (b + d.cumArrivalOffset θ)) :
    profileStartFoc d c.toScheduleCostBase θtilde b < 0 := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hne : (Icc d.thetaMin d.thetaMax).Nonempty := ⟨d.thetaMin, left_mem_Icc.mpr hle⟩
  have hfp_cont : ContinuousOn (fun θ ↦ c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))
      (Icc d.thetaMin d.thetaMax) :=
    c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hfp_cont
  set δ := c.profileDeriv (θtilde θ₀ - (b + d.cumArrivalOffset θ₀))
  have hδ_pos : 0 < δ := c.profileDeriv_pos_of_pos d.T_pos (hpos θ₀ hθ₀)
  have hint : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax :=
    intervalIntegrable_nu_mul_of_continuousOn d hfp_cont.neg
  have hmono : (∫ θ in d.thetaMin..d.thetaMax,
        d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))) ≤
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (-δ) := by
    refine intervalIntegral.integral_mono_on hle hint
      ((d.intervalIntegrable_nu _ _).mul_const _) fun θ hθ ↦ ?_
    exact mul_le_mul_of_nonneg_left (neg_le_neg (hmin hθ)) (d.nu_nonneg θ)
  have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * (-δ)) = -(d.totalMass * δ) := by
    rw [intervalIntegral.integral_mul_const, d.totalMass_def]; ring
  have hneg : -(d.totalMass * δ) < 0 := neg_lt_zero.mpr (mul_pos d.totalMass_pos hδ_pos)
  dsimp only [profileStartFoc]
  linarith

private lemma profileStartFoc_pos_of_max_lt {T : ℝ} (d : DemandDensity T)
    (c : ScheduleDelayCost T) {θtilde : ℝ → ℝ}
    (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax)) {b : ℝ}
    (hneg : ∀ θ ∈ Icc d.thetaMin d.thetaMax, θtilde θ - (b + d.cumArrivalOffset θ) < 0) :
    0 < profileStartFoc d c.toScheduleCostBase θtilde b := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hne : (Icc d.thetaMin d.thetaMax).Nonempty := ⟨d.thetaMin, left_mem_Icc.mpr hle⟩
  have hfp_cont : ContinuousOn (fun θ ↦ -c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ)))
      (Icc d.thetaMin d.thetaMax) :=
    (c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hfp_cont
  set δ := -c.profileDeriv (θtilde θ₀ - (b + d.cumArrivalOffset θ₀))
  have hδ_pos : 0 < δ := neg_pos.mpr (c.profileDeriv_neg_of_neg d.T_pos (hneg θ₀ hθ₀))
  have hint : IntervalIntegrable
      (fun θ ↦ d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))))
      volume d.thetaMin d.thetaMax :=
    intervalIntegrable_nu_mul_of_continuousOn d hfp_cont
  have hmono : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * δ) ≤
      ∫ θ in d.thetaMin..d.thetaMax,
        d.nu θ * (-c.profileDeriv (θtilde θ - (b + d.cumArrivalOffset θ))) := by
    refine intervalIntegral.integral_mono_on hle
      ((d.intervalIntegrable_nu _ _).mul_const _) hint fun θ hθ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hmin hθ) (d.nu_nonneg θ)
  have hconst : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ * δ) = d.totalMass * δ := by
    rw [intervalIntegral.integral_mul_const, d.totalMass_def]
  have hpos : 0 < d.totalMass * δ := mul_pos d.totalMass_pos hδ_pos
  dsimp only [profileStartFoc]
  linarith

theorem exists_unique_profileStartRoot {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax))
    (hosc : ∀ θ₁ ∈ Icc d.thetaMin d.thetaMax, ∀ θ₂ ∈ Icc d.thetaMin d.thetaMax,
      |(θtilde θ₁ - d.cumArrivalOffset θ₁) - (θtilde θ₂ - d.cumArrivalOffset θ₂)| ≤ T) :
    ∃! a : ℝ, profileStartFoc d c.toScheduleCostBase θtilde a = 0 := by
  set Φ := profileStartFoc d c.toScheduleCostBase θtilde
  have hΦ_cont : Continuous Φ := continuous_profileStartFoc d c hcont
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hne : (Icc d.thetaMin d.thetaMax).Nonempty := ⟨d.thetaMin, left_mem_Icc.mpr hle⟩
  have hg_cont : ContinuousOn (fun θ ↦ θtilde θ - d.cumArrivalOffset θ)
      (Icc d.thetaMin d.thetaMax) :=
    hcont.sub d.continuous_cumArrivalOffset.continuousOn
  obtain ⟨θ₁, hθ₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  obtain ⟨θ₂, hθ₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  set m := θtilde θ₁ - d.cumArrivalOffset θ₁
  set Mg := θtilde θ₂ - d.cumArrivalOffset θ₂
  have hmMg : m ≤ Mg := hmin hθ₂
  have hgap : Mg - m ≤ T := le_trans (le_abs_self _) (hosc θ₂ hθ₂ θ₁ hθ₁)
  have hmem_of_Icc : ∀ a ∈ Icc m Mg, ∀ θ ∈ Icc d.thetaMin d.thetaMax,
      θtilde θ - (a + d.cumArrivalOffset θ) ∈ Icc (-T) T := by
    intro a ha θ hθ
    have hmθ : m ≤ θtilde θ - d.cumArrivalOffset θ := hmin hθ
    have hθM : θtilde θ - d.cumArrivalOffset θ ≤ Mg := hmax hθ
    rw [show θtilde θ - (a + d.cumArrivalOffset θ) = (θtilde θ - d.cumArrivalOffset θ) - a by ring]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hlow : Φ m ≤ 0 := by
    dsimp only [Φ, profileStartFoc]
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hle fun θ hθ ↦ ?_
    have hmθ : m ≤ θtilde θ - d.cumArrivalOffset θ := hmin hθ
    have hdev : 0 ≤ θtilde θ - (m + d.cumArrivalOffset θ) := by linarith
    have hfp : 0 ≤ c.profileDeriv (θtilde θ - (m + d.cumArrivalOffset θ)) := by
      simpa [c.profileDeriv_zero] using c.monotone_profileDeriv hdev
    have hprod : d.nu θ * (-c.profileDeriv (θtilde θ - (m + d.cumArrivalOffset θ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (d.nu_nonneg θ) (neg_nonpos.mpr hfp)
    linarith
  have hhigh : 0 ≤ Φ Mg := by
    dsimp only [Φ, profileStartFoc]
    refine intervalIntegral.integral_nonneg hle fun θ hθ ↦ ?_
    have hθM : θtilde θ - d.cumArrivalOffset θ ≤ Mg := hmax hθ
    have hdev : θtilde θ - (Mg + d.cumArrivalOffset θ) ≤ 0 := by linarith
    have hfp : c.profileDeriv (θtilde θ - (Mg + d.cumArrivalOffset θ)) ≤ 0 := by
      simpa [c.profileDeriv_zero] using c.monotone_profileDeriv hdev
    exact mul_nonneg (d.nu_nonneg θ) (neg_nonneg.mpr hfp)
  obtain ⟨a₀, ha₀_mem, ha₀⟩ :=
    intermediate_value_Icc hmMg hΦ_cont.continuousOn ⟨hlow, hhigh⟩
  refine ⟨a₀, ha₀, fun b hb ↦ ?_⟩
  have hb_mem : b ∈ Icc m Mg := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hpos : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
          0 < θtilde θ - (b + d.cumArrivalOffset θ) := fun θ hθ ↦ by
        have hmθ : m ≤ θtilde θ - d.cumArrivalOffset θ := hmin hθ
        linarith
      have hΦ_lt := profileStartFoc_lt_zero_of_lt_min d c hcont hpos
      linarith
    · by_contra hgt
      push Not at hgt
      have hneg : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
          θtilde θ - (b + d.cumArrivalOffset θ) < 0 := fun θ hθ ↦ by
        have hθM : θtilde θ - d.cumArrivalOffset θ ≤ Mg := hmax hθ
        linarith
      have hΦ_gt := profileStartFoc_pos_of_max_lt d c hcont hneg
      linarith
  rcases lt_trichotomy b a₀ with hlt | rfl | hgt
  · have hbnd := (profileStartFoc_sub_bounds d c hcont (le_of_lt hlt)
      (hmem_of_Icc b hb_mem) (hmem_of_Icc a₀ ha₀_mem)).1
    change Φ a₀ - Φ b ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith [mul_pos d.totalMass_pos c.ddotMin_pos]
  · rfl
  · have hbnd := (profileStartFoc_sub_bounds d c hcont (le_of_lt hgt)
      (hmem_of_Icc a₀ ha₀_mem) (hmem_of_Icc b hb_mem)).1
    change Φ b - Φ a₀ ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith [mul_pos d.totalMass_pos c.ddotMin_pos]

/-- Any root of `profileStartFoc` globally minimizes `profileStartObj` over all $a \in
\mathbb{R}$. -/
theorem profileStartObj_ge_of_foc_eq_zero {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T)
    {θtilde : ℝ → ℝ} (hcont : ContinuousOn θtilde (Icc d.thetaMin d.thetaMax))
    {a₀ : ℝ} (hfoc : profileStartFoc d c.toScheduleCostBase θtilde a₀ = 0) (a : ℝ) :
    profileStartObj d c.toScheduleCostBase θtilde a₀ ≤
      profileStartObj d c.toScheduleCostBase θtilde a := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hint0 : IntervalIntegrable
      (fun θ ↦ d.nu θ * c.cost (θtilde θ) (a₀ + d.cumArrivalOffset θ))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))
  have hint1 : IntervalIntegrable
      (fun θ ↦ d.nu θ * c.cost (θtilde θ) (a + d.cumArrivalOffset θ))
      volume d.thetaMin d.thetaMax := by
    refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))
  have hsub : profileStartObj d c.toScheduleCostBase θtilde a -
      profileStartObj d c.toScheduleCostBase θtilde a₀ =
      ∫ θ in d.thetaMin..d.thetaMax, d.nu θ *
        (c.cost (θtilde θ) (a + d.cumArrivalOffset θ) -
          c.cost (θtilde θ) (a₀ + d.cumArrivalOffset θ)) := by
    rw [profileStartObj, profileStartObj, ← intervalIntegral.integral_sub hint1 hint0]
    congr 1; ext θ; ring
  suffices h : 0 ≤ profileStartObj d c.toScheduleCostBase θtilde a -
      profileStartObj d c.toScheduleCostBase θtilde a₀ by linarith
  rw [hsub]
  have hlin_zero : (∫ θ in d.thetaMin..d.thetaMax,
      d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)) * (a - a₀))) = 0 := by
    have heq : (fun θ ↦
        d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)) * (a - a₀))) =
        fun θ ↦ (d.nu θ * (-c.profileDeriv (θtilde θ - (a₀ + d.cumArrivalOffset θ)))) *
          (a - a₀) := by
      ext θ; ring
    rw [heq, intervalIntegral.integral_mul_const, ← profileStartFoc, hfoc, zero_mul]
  have hconv_pt : ∀ x y : ℝ, c.profileDeriv x * (y - x) ≤ c.profile y - c.profile x := by
    intro x y
    have hint_f : IntervalIntegrable c.profileDeriv volume x y :=
      c.continuous_profileDeriv.intervalIntegrable x y
    have hftc : (∫ z in x..y, c.profileDeriv z) = c.profile y - c.profile x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ c.hasDerivAt_profile z) hint_f
    rcases le_total x y with hxy | hyx
    · have hmono : (∫ _z in x..y, c.profileDeriv x) ≤ ∫ z in x..y, c.profileDeriv z :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint_f
          fun z hz ↦ c.monotone_profileDeriv hz.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      linarith
    · have hftc' : (∫ z in y..x, c.profileDeriv z) = c.profile x - c.profile y :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ c.hasDerivAt_profile z)
          hint_f.symm
      have hmono : (∫ z in y..x, c.profileDeriv z) ≤ ∫ _z in y..x, c.profileDeriv x :=
        intervalIntegral.integral_mono_on hyx hint_f.symm intervalIntegrable_const
          fun z hz ↦ c.monotone_profileDeriv hz.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc'] at hmono
      linarith
  rw [← hlin_zero]
  refine intervalIntegral.integral_mono_on hle ?_ ?_ fun θ _ ↦ ?_
  · refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact ((c.continuous_profileDeriv.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).neg).mul
      continuousOn_const
  · refine intervalIntegrable_nu_mul_of_continuousOn d ?_
    exact (c.continuous_profile.comp_continuousOn
      (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn))).sub
      (c.continuous_profile.comp_continuousOn
        (hcont.sub (continuousOn_const.add d.continuous_cumArrivalOffset.continuousOn)))
  · refine mul_le_mul_of_nonneg_left ?_ (d.nu_nonneg θ)
    have hcv := hconv_pt (θtilde θ - (a₀ + d.cumArrivalOffset θ))
      (θtilde θ - (a + d.cumArrivalOffset θ))
    have hdiff_z : (θtilde θ - (a + d.cumArrivalOffset θ)) -
        (θtilde θ - (a₀ + d.cumArrivalOffset θ)) = -(a - a₀) := by ring
    rw [hdiff_z] at hcv
    simp only [ScheduleCostBase.cost_def]
    linarith

private lemma id_sub_cumArrivalOffset_osc {T : ℝ} (d : DemandDensity T) :
    ∀ θ₁ ∈ Icc d.thetaMin d.thetaMax, ∀ θ₂ ∈ Icc d.thetaMin d.thetaMax,
      |((id : ℝ → ℝ) θ₁ - d.cumArrivalOffset θ₁) - (id θ₂ - d.cumArrivalOffset θ₂)| ≤ T := by
  intro θ₁ hθ₁ θ₂ hθ₂
  have h1 : θ₁ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ₁.1, le_trans hθ₁.2 d.thetaMax_le_T⟩
  have h2 : θ₂ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ₂.1, le_trans hθ₂.2 d.thetaMax_le_T⟩
  rcases le_total θ₁ θ₂ with hle | hle
  · have hF := d.monotone_cumArrivalOffset hle
    have hF0 := d.cumArrivalOffset_nonneg θ₁
    have hFT := d.cumArrivalOffset_le_T θ₂
    dsimp only [id]
    rw [show (θ₁ - d.cumArrivalOffset θ₁) - (θ₂ - d.cumArrivalOffset θ₂) =
      (d.cumArrivalOffset θ₂ - d.cumArrivalOffset θ₁) - (θ₂ - θ₁) by ring, abs_le]
    exact ⟨by linarith [h1.1, h2.2, hF], by linarith [hFT, hF0, hle]⟩
  · have hF := d.monotone_cumArrivalOffset hle
    have hF0 := d.cumArrivalOffset_nonneg θ₂
    have hFT := d.cumArrivalOffset_le_T θ₁
    dsimp only [id]
    rw [show (θ₁ - d.cumArrivalOffset θ₁) - (θ₂ - d.cumArrivalOffset θ₂) =
      (θ₁ - θ₂) - (d.cumArrivalOffset θ₁ - d.cumArrivalOffset θ₂) by ring, abs_le]
    exact ⟨by linarith [hle, hFT, hF0], by linarith [h2.1, h1.2, hF]⟩

/-- Continuous-DSO optimal start time $a_0$ (`eq:a_opt`, `eq:a_FOC`). -/
noncomputable def contOptStart {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) : ℝ :=
  (exists_unique_profileStartRoot d c continuousOn_id (id_sub_cumArrivalOffset_osc d)).choose

theorem contOptStart_foc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    profileStartFoc d c.toScheduleCostBase id (contOptStart d c) = 0 :=
  (exists_unique_profileStartRoot d c continuousOn_id (id_sub_cumArrivalOffset_osc d)).choose_spec.1

theorem contOptStart_unique {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) {a : ℝ}
    (ha : profileStartFoc d c.toScheduleCostBase id a = 0) :
    a = contOptStart d c :=
  (exists_unique_profileStartRoot d c continuousOn_id
    (id_sub_cumArrivalOffset_osc d)).choose_spec.2 a ha

theorem contOptStart_le {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) (a : ℝ) :
    profileStartObj d c.toScheduleCostBase id (contOptStart d c) ≤
      profileStartObj d c.toScheduleCostBase id a :=
  profileStartObj_ge_of_foc_eq_zero d c continuousOn_id (contOptStart_foc d c) a

/-- Continuous-DSO optimal start time lies in $[-T, T]$ because $\theta \in [0, T]$ and
$F(\theta) \in [0, T]$ on the support. -/
theorem contOptStart_mem_Icc {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    contOptStart d c ∈ Icc (-T) T := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hpos : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
        0 < id θ - (contOptStart d c + d.cumArrivalOffset θ) := fun θ hθ ↦ by
      have h1 : 0 ≤ θ := le_trans d.thetaMin_nonneg hθ.1
      have h2 : d.cumArrivalOffset θ ≤ T := d.cumArrivalOffset_le_T θ
      dsimp only [id]
      linarith
    have hΦ := profileStartFoc_lt_zero_of_lt_min d c continuousOn_id hpos
    linarith [contOptStart_foc d c]
  · by_contra hgt
    push Not at hgt
    have hneg : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
        id θ - (contOptStart d c + d.cumArrivalOffset θ) < 0 := fun θ hθ ↦ by
      have h1 : θ ≤ T := le_trans hθ.2 d.thetaMax_le_T
      have h2 : 0 ≤ d.cumArrivalOffset θ := d.cumArrivalOffset_nonneg θ
      dsimp only [id]
      linarith
    have hΦ := profileStartFoc_pos_of_max_lt d c continuousOn_id hneg
    linarith [contOptStart_foc d c]

/-- Strict oscillation bound on $[\theta^-, \theta^+]$ around `contOptStart`: there exists $M < T$
such that $|\theta - (a_0 + F(\theta))| \le M$ for all $\theta \in [\theta^-, \theta^+]$. -/
theorem contOptStart_gap_lt_T {T : ℝ} (d : DemandDensity T) (c : ScheduleDelayCost T) :
    ∃ M < T, ∀ θ ∈ Icc d.thetaMin d.thetaMax,
      |θ - (contOptStart d c + d.cumArrivalOffset θ)| ≤ M := by
  have hle : d.thetaMin ≤ d.thetaMax := le_of_lt d.thetaMin_lt_thetaMax
  have hne : (Icc d.thetaMin d.thetaMax).Nonempty := ⟨d.thetaMin, left_mem_Icc.mpr hle⟩
  have hg_cont : ContinuousOn (fun θ ↦ θ - d.cumArrivalOffset θ) (Icc d.thetaMin d.thetaMax) :=
    continuousOn_id.sub d.continuous_cumArrivalOffset.continuousOn
  obtain ⟨θ₁, hθ₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  obtain ⟨θ₂, hθ₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  set m := θ₁ - d.cumArrivalOffset θ₁
  set Mg := θ₂ - d.cumArrivalOffset θ₂
  have hm_le_a : m ≤ contOptStart d c := by
    by_contra hlt
    push Not at hlt
    have hpos : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
        0 < id θ - (contOptStart d c + d.cumArrivalOffset θ) := fun θ hθ ↦ by
      have hmθ : m ≤ θ - d.cumArrivalOffset θ := hmin hθ
      dsimp only [id]; linarith
    linarith [profileStartFoc_lt_zero_of_lt_min d c continuousOn_id hpos, contOptStart_foc d c]
  have ha_le_M : contOptStart d c ≤ Mg := by
    by_contra hgt
    push Not at hgt
    have hneg : ∀ θ ∈ Icc d.thetaMin d.thetaMax,
        id θ - (contOptStart d c + d.cumArrivalOffset θ) < 0 := fun θ hθ ↦ by
      have hθM : θ - d.cumArrivalOffset θ ≤ Mg := hmax hθ
      dsimp only [id]; linarith
    linarith [profileStartFoc_pos_of_max_lt d c continuousOn_id hneg, contOptStart_foc d c]
  have hlt_T : Mg - m < T := by
    have h1 : θ₁ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ₁.1, le_trans hθ₁.2 d.thetaMax_le_T⟩
    have h2 : θ₂ ∈ Icc 0 T := ⟨le_trans d.thetaMin_nonneg hθ₂.1, le_trans hθ₂.2 d.thetaMax_le_T⟩
    rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
    · by_cases hgapT : θ₂ - θ₁ < T
      · have hF := d.monotone_cumArrivalOffset (le_of_lt hlt)
        dsimp [Mg, m]; linarith
      · have hθ_eq : θ₂ - θ₁ = T := le_antisymm (by linarith [h1.1, h2.2]) (not_lt.mp hgapT)
        have hθ1_0 : θ₁ = 0 := by linarith [h1.1, h2.2]
        have hθ2_T : θ₂ = T := by linarith [h1.1, h2.2]
        have hF1 : d.cumArrivalOffset θ₁ = 0 := by
          rw [hθ1_0, d.cumArrivalOffset_zero]
        have hF2 : d.cumArrivalOffset θ₂ = T := by
          rw [hθ2_T, d.cumArrivalOffset_T]
        dsimp [Mg, m]; rw [hF1, hF2, hθ1_0, hθ2_T]; linarith [d.T_pos]
    · subst heq; dsimp [Mg, m]; linarith [d.T_pos]
    · have hF0 := d.cumArrivalOffset_nonneg θ₂
      have hFT := d.cumArrivalOffset_le_T θ₁
      dsimp [Mg, m]; linarith
  refine ⟨Mg - m, hlt_T, fun θ hθ ↦ ?_⟩
  have hmθ : m ≤ θ - d.cumArrivalOffset θ := hmin hθ
  have hθM : θ - d.cumArrivalOffset θ ≤ Mg := hmax hθ
  rw [show θ - (contOptStart d c + d.cumArrivalOffset θ) =
    (θ - d.cumArrivalOffset θ) - contOptStart d c by ring, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Slot-based DSO start-time first-order residual
$\sum_{i=0}^{M-1} \int_{\Gamma^*_\Delta(s_i)} \mu\,c_t(s_i, t)\,dt$, which coincides with
$-\int_{\theta^-}^{\theta^+} \nu(\theta) f'(r_\Delta(\theta) - (a + F(\theta)))\,d\theta$ via the
flow change-of-variables identity. -/
noncomputable def SlotGrid.slotStartFoc {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.M,
    d.mu * ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))

theorem SlotGrid.slotStartFoc_sub_bounds {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {a b : ℝ} (hab : a ≤ b)
    (ha_mem : ∀ i < g.M, ∀ u ∈ Icc 0 (g.slotWidth d i),
      g.slotCenter i - (g.slotStart d a i + u) ∈ Icc (-T) T)
    (hb_mem : ∀ i < g.M, ∀ u ∈ Icc 0 (g.slotWidth d i),
      g.slotCenter i - (g.slotStart d b i + u) ∈ Icc (-T) T) :
    d.totalMass * c.ddotMin * (b - a) ≤
        g.slotStartFoc d c.toScheduleCostBase b - g.slotStartFoc d c.toScheduleCostBase a ∧
      g.slotStartFoc d c.toScheduleCostBase b - g.slotStartFoc d c.toScheduleCostBase a ≤
        d.totalMass * c.ddotMax * (b - a) := by
  have hterm : ∀ i : ℕ, d.mu *
      ((∫ t in (g.slotStart d b i)..(g.slotEnd d b i), (-c.profileDeriv (g.slotCenter i - t))) -
        (∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t)))) =
      d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
          c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
    intro i
    have hcb : (∫ t in (g.slotStart d b i)..(g.slotEnd d b i),
        (-c.profileDeriv (g.slotCenter i - t))) =
        ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (-c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d b i)
        (a := (0 : ℝ)) (b := g.slotWidth d i)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
      exact hc.symm
    have hca : (∫ t in (g.slotStart d a i)..(g.slotEnd d a i),
        (-c.profileDeriv (g.slotCenter i - t))) =
        ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (-c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u))) := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d a i)
        (a := (0 : ℝ)) (b := g.slotWidth d i)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
      exact hc.symm
    have hint1 : IntervalIntegrable
        (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
        volume 0 (g.slotWidth d i) :=
      ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)))
        volume 0 (g.slotWidth d i) :=
      ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
    rw [hcb, hca, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; congr 1; ext u; ring
  have hsum_diff : g.slotStartFoc d c.toScheduleCostBase b -
      g.slotStartFoc d c.toScheduleCostBase a =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
          c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
    rw [SlotGrid.slotStartFoc, SlotGrid.slotStartFoc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, hterm i]
  rw [hsum_diff]
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_def, d.binding_capacity]
  constructor
  · calc d.totalMass * c.ddotMin * (b - a)
        = ∑ i ∈ Finset.range g.M, g.slotDemand d i * (c.ddotMin * (b - a)) := by
            rw [← Finset.sum_mul, htot]; ring
      _ ≤ ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
            (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
              c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiM : i < g.M := Finset.mem_range.mp hi
          have hw := g.slotWidth_nonneg d i
          have hint_mid : IntervalIntegrable
              (fun u ↦ c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
              volume 0 (g.slotWidth d i) :=
            ((c.continuous_profileDeriv.comp
              (continuous_const.sub (continuous_const.add continuous_id))).sub
              (c.continuous_profileDeriv.comp
                (continuous_const.sub (continuous_const.add continuous_id)))).intervalIntegrable _ _
          have hmono : (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMin * (b - a)) ≤
              ∫ u in (0 : ℝ)..(g.slotWidth d i),
                (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                  c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))) := by
            refine intervalIntegral.integral_mono_on hw intervalIntegrable_const hint_mid
              fun u hu ↦ ?_
            have hle_u : g.slotCenter i - (g.slotStart d b i + u) ≤
                g.slotCenter i - (g.slotStart d a i + u) := by
              simp only [SlotGrid.slotStart_def]; linarith
            have hbnd := (c.profileDeriv_sub_bounds (hb_mem i hiM u hu)
              (ha_mem i hiM u hu) hle_u).1
            have hdiff_u : (g.slotCenter i - (g.slotStart d a i + u)) -
                (g.slotCenter i - (g.slotStart d b i + u)) = b - a := by
              simp only [SlotGrid.slotStart_def]; ring
            rwa [hdiff_u] at hbnd
          have hconst : d.mu * (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMin * (b - a)) =
              g.slotDemand d i * (c.ddotMin * (b - a)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
            field_simp [ne_of_gt d.mu_pos]
          linarith [mul_le_mul_of_nonneg_left hmono (le_of_lt d.mu_pos)]
  · calc (∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
          (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
            c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u))))
        ≤ ∑ i ∈ Finset.range g.M, g.slotDemand d i * (c.ddotMax * (b - a)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiM : i < g.M := Finset.mem_range.mp hi
          have hw := g.slotWidth_nonneg d i
          have hint_mid : IntervalIntegrable
              (fun u ↦ c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))
              volume 0 (g.slotWidth d i) :=
            ((c.continuous_profileDeriv.comp
              (continuous_const.sub (continuous_const.add continuous_id))).sub
              (c.continuous_profileDeriv.comp
                (continuous_const.sub (continuous_const.add continuous_id)))).intervalIntegrable _ _
          have hmono : (∫ u in (0 : ℝ)..(g.slotWidth d i),
                (c.profileDeriv (g.slotCenter i - (g.slotStart d a i + u)) -
                  c.profileDeriv (g.slotCenter i - (g.slotStart d b i + u)))) ≤
              ∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMax * (b - a) := by
            refine intervalIntegral.integral_mono_on hw hint_mid intervalIntegrable_const
              fun u hu ↦ ?_
            have hle_u : g.slotCenter i - (g.slotStart d b i + u) ≤
                g.slotCenter i - (g.slotStart d a i + u) := by
              simp only [SlotGrid.slotStart_def]; linarith
            have hbnd := (c.profileDeriv_sub_bounds (hb_mem i hiM u hu)
              (ha_mem i hiM u hu) hle_u).2
            have hdiff_u : (g.slotCenter i - (g.slotStart d a i + u)) -
                (g.slotCenter i - (g.slotStart d b i + u)) = b - a := by
              simp only [SlotGrid.slotStart_def]; ring
            rwa [hdiff_u] at hbnd
          have hconst : d.mu * (∫ _u in (0 : ℝ)..(g.slotWidth d i), c.ddotMax * (b - a)) =
              g.slotDemand d i * (c.ddotMax * (b - a)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
            field_simp [ne_of_gt d.mu_pos]
          linarith [mul_le_mul_of_nonneg_left hmono (le_of_lt d.mu_pos)]
      _ = d.totalMass * c.ddotMax * (b - a) := by
          rw [← Finset.sum_mul, htot]; ring

private lemma cumSlotWidth_succ {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.cumSlotWidth d (i + 1) = g.cumSlotWidth d i + g.slotWidth d i := by
  simpa [SlotGrid.slotStart_def, SlotGrid.slotEnd_def] using g.slotEnd_eq_slotStart_add d 0 i

private lemma slotStartFoc_eq_shift {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (a : ℝ) :
    g.slotStartFoc d c a =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a)) := by
  rw [SlotGrid.slotStartFoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := intervalIntegral.integral_comp_add_left
    (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d a i)
    (a := (0 : ℝ)) (b := g.slotWidth d i)
  rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
  rw [← hc]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [SlotGrid.slotStart_def]; ring_nf

private lemma slotStartFoc_interval {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    ∃ m Ms : ℝ, m ≤ Ms ∧
      (∀ a ∈ Icc m Ms, ∀ i < g.M, ∀ u ∈ Icc 0 (g.slotWidth d i),
        g.slotCenter i - (g.slotStart d a i + u) ∈ Icc (-T) T) ∧
      (∀ b < m, g.slotStartFoc d c.toScheduleCostBase b < 0) ∧
      (∀ b > Ms, 0 < g.slotStartFoc d c.toScheduleCostBase b) ∧
      g.slotStartFoc d c.toScheduleCostBase m ≤ 0 ∧
      0 ≤ g.slotStartFoc d c.toScheduleCostBase Ms := by
  let lows : Finset ℝ := (Finset.range g.M).image
    (fun i ↦ g.slotCenter i - g.cumSlotWidth d (i + 1))
  let highs : Finset ℝ := (Finset.range g.M).image
    (fun i ↦ g.slotCenter i - g.cumSlotWidth d i)
  have hne_l : lows.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr g.M_pos, rfl⟩⟩
  have hne_h : highs.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr g.M_pos, rfl⟩⟩
  set m := lows.min' hne_l
  set Ms := highs.max' hne_h
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem lows hne_l)
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem highs hne_h)
  have hi₀ : i₀ < g.M := Finset.mem_range.mp hi₀_mem
  have hj₀ : j₀ < g.M := Finset.mem_range.mp hj₀_mem
  have hcum_nonneg : ∀ k : ℕ, 0 ≤ g.cumSlotWidth d k := by
    intro k
    simpa [SlotGrid.cumSlotWidth_eq_cumArrivalOffset] using
      d.cumArrivalOffset_nonneg (g.slotLeft k)
  have hcum_le : ∀ k : ℕ, k ≤ g.M → g.cumSlotWidth d k ≤ T := fun k hk ↦
    calc g.cumSlotWidth d k
        = d.cumArrivalOffset (g.slotLeft k) := g.cumSlotWidth_eq_cumArrivalOffset d k
      _ ≤ d.cumArrivalOffset (g.slotLeft g.M) := d.monotone_cumArrivalOffset
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (le_of_lt g.delta_pos))
      _ = T := by rw [← g.cumSlotWidth_eq_cumArrivalOffset, g.cumSlotWidth_M d]
  have hcum_mono : Monotone (g.cumSlotWidth d) := fun a b hab ↦ by
    simpa [SlotGrid.slotStart_def] using g.monotone_slotStart d 0 hab
  have hm_le : ∀ i < g.M, ∀ u ∈ Icc 0 (g.slotWidth d i),
      m ≤ g.slotCenter i - (g.cumSlotWidth d i + u) := by
    intro i hi u hu
    have hm1 : m ≤ g.slotCenter i - g.cumSlotWidth d (i + 1) :=
      Finset.min'_le lows _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    have hsucc := cumSlotWidth_succ g d i
    linarith [hu.2]
  have h_le_Ms : ∀ i < g.M, ∀ u ∈ Icc 0 (g.slotWidth d i),
      g.slotCenter i - (g.cumSlotWidth d i + u) ≤ Ms := by
    intro i hi u hu
    have hM1 : g.slotCenter i - g.cumSlotWidth d i ≤ Ms :=
      Finset.le_max' highs _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    linarith [hu.1]
  have hmMs : m ≤ Ms := by
    have := hm_le 0 g.M_pos 0 ⟨le_rfl, g.slotWidth_nonneg d 0⟩
    have := h_le_Ms 0 g.M_pos 0 ⟨le_rfl, g.slotWidth_nonneg d 0⟩
    linarith
  have hgap : Ms - m ≤ T := by
    have hsi := g.slotCenter_mem_Icc hi₀
    have hsj := g.slotCenter_mem_Icc hj₀
    have hci0 := hcum_nonneg (i₀ + 1)
    have hciT := hcum_le (i₀ + 1) (Nat.succ_le_of_lt hi₀)
    have hcj0 := hcum_nonneg j₀
    have hcjT := hcum_le j₀ (le_of_lt hj₀)
    have hm_eq : m = g.slotCenter i₀ - g.cumSlotWidth d (i₀ + 1) := hi₀_eq.symm
    have hMs_eq : Ms = g.slotCenter j₀ - g.cumSlotWidth d j₀ := hj₀_eq.symm
    rw [hm_eq, hMs_eq]
    rcases le_total i₀ j₀ with hij | hji
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · have hsucc := cumSlotWidth_succ g d i₀
        have hwT : g.slotWidth d i₀ ≤ T := by linarith
        linarith
      · have hcmono := hcum_mono (Nat.succ_le_of_lt hlt)
        linarith [hsi.1, hsj.2]
    · have hsc := g.strictMono_slotCenter.monotone hji
      linarith
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_def, d.binding_capacity]
  refine ⟨m, Ms, hmMs, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha i hi u hu
    have h1 := hm_le i hi u hu
    have h2 := h_le_Ms i hi u hu
    rw [show g.slotCenter i - (g.slotStart d a i + u) =
      (g.slotCenter i - (g.cumSlotWidth d i + u)) - a by simp [SlotGrid.slotStart_def]; ring]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  · intro b hb
    rw [slotStartFoc_eq_shift]
    have hδ : 0 < c.profileDeriv (m - b) := c.profileDeriv_pos_of_pos g.T_pos (by linarith)
    calc (∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
            (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b)))
        ≤ ∑ i ∈ Finset.range g.M, d.mu * ∫ _u in (0 : ℝ)..(g.slotWidth d i),
            (-c.profileDeriv (m - b)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiM : i < g.M := Finset.mem_range.mp hi
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt d.mu_pos)
          refine intervalIntegral.integral_mono_on (g.slotWidth_nonneg d i) ?_
            (intervalIntegrable_const (μ := volume)) fun u hu ↦ ?_
          · exact ((c.continuous_profileDeriv.comp
              ((continuous_const.sub (continuous_const.add continuous_id)).sub
                continuous_const)).neg).intervalIntegrable _ _
          · exact neg_le_neg (c.monotone_profileDeriv (by linarith [hm_le i hiM u hu]))
      _ = -(d.totalMass * c.profileDeriv (m - b)) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
          have h1 : ∀ i : ℕ, d.mu * (g.slotDemand d i / d.mu * -c.profileDeriv (m - b)) =
              -(g.slotDemand d i * c.profileDeriv (m - b)) := fun i ↦ by
            field_simp [ne_of_gt d.mu_pos]
          simp_rw [h1, Finset.sum_neg_distrib, ← Finset.sum_mul, htot]
      _ < 0 := neg_lt_zero.mpr (mul_pos d.totalMass_pos hδ)
  · intro b hb
    rw [slotStartFoc_eq_shift]
    have hδ : 0 < -c.profileDeriv (Ms - b) :=
      neg_pos.mpr (c.profileDeriv_neg_of_neg g.T_pos (by linarith))
    calc (0 : ℝ) < d.totalMass * (-c.profileDeriv (Ms - b)) := mul_pos d.totalMass_pos hδ
      _ = ∑ i ∈ Finset.range g.M, d.mu * ∫ _u in (0 : ℝ)..(g.slotWidth d i),
            (-c.profileDeriv (Ms - b)) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
          have h1 : ∀ i : ℕ, d.mu * (g.slotDemand d i / d.mu * -c.profileDeriv (Ms - b)) =
              g.slotDemand d i * (-c.profileDeriv (Ms - b)) := fun i ↦ by
            field_simp [ne_of_gt d.mu_pos]
          simp_rw [h1, ← Finset.sum_mul, htot]
      _ ≤ ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
            (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiM : i < g.M := Finset.mem_range.mp hi
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt d.mu_pos)
          refine intervalIntegral.integral_mono_on (g.slotWidth_nonneg d i)
            (intervalIntegrable_const (μ := volume)) ?_ fun u hu ↦ ?_
          · exact ((c.continuous_profileDeriv.comp
              ((continuous_const.sub (continuous_const.add continuous_id)).sub
                continuous_const)).neg).intervalIntegrable _ _
          · exact neg_le_neg (c.monotone_profileDeriv (by linarith [h_le_Ms i hiM u hu]))
  · rw [slotStartFoc_eq_shift]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hiM : i < g.M := Finset.mem_range.mp hi
    refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt d.mu_pos) ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (g.slotWidth_nonneg d i) fun u hu ↦ ?_
    have harg : 0 ≤ g.slotCenter i - (g.cumSlotWidth d i + u) - m := by linarith [hm_le i hiM u hu]
    have hfp : 0 ≤ c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - m) := by
      simpa [c.profileDeriv_zero] using c.monotone_profileDeriv harg
    linarith
  · rw [slotStartFoc_eq_shift]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hiM : i < g.M := Finset.mem_range.mp hi
    refine mul_nonneg (le_of_lt d.mu_pos) ?_
    refine intervalIntegral.integral_nonneg (g.slotWidth_nonneg d i) fun u hu ↦ ?_
    have harg : g.slotCenter i - (g.cumSlotWidth d i + u) - Ms ≤ 0 := by
      linarith [h_le_Ms i hiM u hu]
    have hfp : c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - Ms) ≤ 0 := by
      simpa [c.profileDeriv_zero] using c.monotone_profileDeriv harg
    linarith

private lemma continuous_slotStartFoc {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    Continuous (g.slotStartFoc d c.toScheduleCostBase) := by
  have hcum_nonneg : ∀ k : ℕ, 0 ≤ g.cumSlotWidth d k := fun k ↦ by
    simpa [SlotGrid.cumSlotWidth_eq_cumArrivalOffset] using
      d.cumArrivalOffset_nonneg (g.slotLeft k)
  have hcum_le : ∀ k : ℕ, k ≤ g.M → g.cumSlotWidth d k ≤ T := fun k hk ↦
    calc g.cumSlotWidth d k
        = d.cumArrivalOffset (g.slotLeft k) := g.cumSlotWidth_eq_cumArrivalOffset d k
      _ ≤ d.cumArrivalOffset (g.slotLeft g.M) := d.monotone_cumArrivalOffset
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (le_of_lt g.delta_pos))
      _ = T := by rw [← g.cumSlotWidth_eq_cumArrivalOffset, g.cumSlotWidth_M d]
  rw [Metric.continuous_iff]
  intro a ε hε
  set R : ℝ := T + |a| + 1
  have huc : UniformContinuousOn c.profileDeriv (Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous c.continuous_profileDeriv.continuousOn
  set η : ℝ := ε / (d.totalMass + 1)
  have hη : 0 < η := div_pos hε (by linarith [d.totalMass_pos])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun b hba ↦ ?_⟩
  rw [Real.dist_eq] at hba ⊢
  have hba1 : |b - a| ≤ 1 := le_of_lt (lt_of_lt_of_le hba (min_le_left _ _))
  have hbaδ : |b - a| < δ₁ := lt_of_lt_of_le hba (min_le_right _ _)
  have htot : (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.totalMass := by
    rw [g.sum_slotDemand, d.totalMass_def, d.binding_capacity]
  rw [slotStartFoc_eq_shift, slotStartFoc_eq_shift, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range g.M,
      |d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
          -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b)) -
        d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
          -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a))| ≤
      g.slotDemand d i * η := by
    intro i hi
    have hiM : i < g.M := Finset.mem_range.mp hi
    have hw := g.slotWidth_nonneg d i
    have hint : ∀ x : ℝ, IntervalIntegrable
        (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - x))
        volume 0 (g.slotWidth d i) := fun x ↦
      ((c.continuous_profileDeriv.comp
        ((continuous_const.sub (continuous_const.add continuous_id)).sub
          continuous_const)).neg).intervalIntegrable _ _
    rw [← mul_sub, abs_mul, abs_of_pos d.mu_pos,
      ← intervalIntegral.integral_sub (hint b) (hint a)]
    have hpt : ∀ u ∈ Icc 0 (g.slotWidth d i),
        |-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
          (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a))| ≤ η := by
      intro u hu
      have hsc := g.slotCenter_mem_Icc hiM
      have hsucc := cumSlotWidth_succ g d i
      have hcu0 : 0 ≤ g.cumSlotWidth d i + u := by linarith [hcum_nonneg i, hu.1]
      have hcuT : g.cumSlotWidth d i + u ≤ T := by
        linarith [hcum_le (i + 1) (Nat.succ_le_of_lt hiM), hu.2]
      have hbd : |g.slotCenter i - (g.cumSlotWidth d i + u)| ≤ T :=
        abs_le.mpr ⟨by linarith [hsc.1], by linarith [hsc.2]⟩
      have hmem_a : g.slotCenter i - (g.cumSlotWidth d i + u) - a ∈ Icc (-R) R := by
        refine abs_le.mp ?_
        calc |g.slotCenter i - (g.cumSlotWidth d i + u) - a|
            ≤ |g.slotCenter i - (g.cumSlotWidth d i + u)| + |a| := abs_sub _ _
          _ ≤ R := by dsimp [R]; linarith
      have hmem_b : g.slotCenter i - (g.cumSlotWidth d i + u) - b ∈ Icc (-R) R := by
        refine abs_le.mp ?_
        rw [show g.slotCenter i - (g.cumSlotWidth d i + u) - b =
          (g.slotCenter i - (g.cumSlotWidth d i + u) - a) - (b - a) by ring]
        calc |g.slotCenter i - (g.cumSlotWidth d i + u) - a - (b - a)|
            ≤ |g.slotCenter i - (g.cumSlotWidth d i + u) - a| + |b - a| := abs_sub _ _
          _ ≤ (|g.slotCenter i - (g.cumSlotWidth d i + u)| + |a|) + 1 :=
              add_le_add (abs_sub _ _) hba1
          _ ≤ R := by dsimp [R]; linarith
      have hdist : dist (g.slotCenter i - (g.cumSlotWidth d i + u) - a)
          (g.slotCenter i - (g.cumSlotWidth d i + u) - b) < δ₁ := by
        rw [Real.dist_eq, show (g.slotCenter i - (g.cumSlotWidth d i + u) - a) -
          (g.slotCenter i - (g.cumSlotWidth d i + u) - b) = b - a by ring]
        exact hbaδ
      have hη_lt := hδ₁ _ hmem_a _ hmem_b hdist
      rw [Real.dist_eq] at hη_lt
      rw [show -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
        (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a)) =
        -(c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
          c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a)) by ring,
        abs_neg, abs_sub_comm]
      exact le_of_lt hη_lt
    have hint_abs : IntervalIntegrable
        (fun u ↦ |-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
          (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a))|)
        volume 0 (g.slotWidth d i) :=
      ((hint b).sub (hint a)).abs
    calc d.mu * |∫ u in (0 : ℝ)..(g.slotWidth d i),
            (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
              (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a)))|
        ≤ d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
            |-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b) -
              (-c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a))| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hw)
            (le_of_lt d.mu_pos)
      _ ≤ d.mu * ∫ _u in (0 : ℝ)..(g.slotWidth d i), η :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hw hint_abs intervalIntegrable_const hpt)
            (le_of_lt d.mu_pos)
      _ = g.slotDemand d i * η := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, SlotGrid.slotWidth_def]
          field_simp [ne_of_gt d.mu_pos]
  calc |∑ i ∈ Finset.range g.M,
          (d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
              -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b)) -
            d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
              -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a)))|
      ≤ ∑ i ∈ Finset.range g.M,
          |d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
              -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - b)) -
            d.mu * (∫ u in (0 : ℝ)..(g.slotWidth d i),
              -c.profileDeriv (g.slotCenter i - (g.cumSlotWidth d i + u) - a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range g.M, g.slotDemand d i * η := Finset.sum_le_sum hterm
    _ = d.totalMass * η := by rw [← Finset.sum_mul, htot]
    _ < (d.totalMass + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
    _ = ε := mul_div_cancel₀ ε (by linarith [d.totalMass_pos])

theorem SlotGrid.exists_unique_slotOptStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    ∃! a : ℝ, g.slotStartFoc d c.toScheduleCostBase a = 0 := by
  set Φ := g.slotStartFoc d c.toScheduleCostBase
  have hΦ_cont : Continuous Φ := continuous_slotStartFoc g d c
  obtain ⟨m, Ms, hmMs, hmem, hlt_m, hgt_M, hlow, hhigh⟩ := slotStartFoc_interval g d c
  obtain ⟨a₀, ha₀_mem, ha₀⟩ := intermediate_value_Icc hmMs hΦ_cont.continuousOn ⟨hlow, hhigh⟩
  refine ⟨a₀, ha₀, fun b hb ↦ ?_⟩
  have hb_mem : b ∈ Icc m Ms := by
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt; linarith [hlt_m b hlt]
    · by_contra hgt; push Not at hgt; linarith [hgt_M b hgt]
  rcases lt_trichotomy b a₀ with hlt | rfl | hgt
  · have hbnd := (g.slotStartFoc_sub_bounds d c (le_of_lt hlt) (hmem b hb_mem) (hmem a₀ ha₀_mem)).1
    change Φ a₀ - Φ b ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith [mul_pos d.totalMass_pos c.ddotMin_pos]
  · rfl
  · have hbnd := (g.slotStartFoc_sub_bounds d c (le_of_lt hgt) (hmem a₀ ha₀_mem) (hmem b hb_mem)).1
    change Φ b - Φ a₀ ≥ _ at hbnd
    rw [ha₀, hb, sub_zero] at hbnd
    exfalso; nlinarith [mul_pos d.totalMass_pos c.ddotMin_pos]

/-- Optimal active-period start time $\tilde{a}$ for the slot-based $\Delta$-DSO problem. -/
noncomputable def SlotGrid.slotOptStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) : ℝ :=
  (g.exists_unique_slotOptStart d c).choose

theorem SlotGrid.slotOptStart_foc {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.slotStartFoc d c.toScheduleCostBase (g.slotOptStart d c) = 0 :=
  (g.exists_unique_slotOptStart d c).choose_spec.1

/-- Global start-time optimality of `slotOptStart` for the sorted $\Delta$-DSO objective
(`eq:a_opt`, `paper.tex:1849`): $\tilde{a} = \mathrm{slotOptStart}$ minimizes
$a \mapsto \mathrm{dsoObjective}(c, a, \mathrm{sortedFlow}(d, a))$ over all $a \in \mathbb{R}$. -/
theorem SlotGrid.slotOptStart_le {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) (a : ℝ) :
    g.dsoObjective c.toScheduleCostBase (g.slotOptStart d c)
        (g.sortedFlow d (g.slotOptStart d c)) ≤
      g.dsoObjective c.toScheduleCostBase a (g.sortedFlow d a) := by
  set a₀ := g.slotOptStart d c
  have hobj_eq : ∀ b : ℝ, g.dsoObjective c.toScheduleCostBase b (g.sortedFlow d b) =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        c.cost (g.slotCenter i) (g.slotStart d b i + u) := by
    intro b
    rw [g.dsoObjective_def]
    have hfin : (∑ i : Fin g.M,
        ∫ t in b..(b + T), c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) =
        ∑ i : Fin g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i.1),
          c.cost (g.slotCenter i.1) (g.slotStart d b i.1 + u) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : b ≤ g.slotStart d b i.1 := by
        simpa using g.monotone_slotStart d b (Nat.zero_le i.1)
      have h1 : g.slotStart d b i.1 ≤ g.slotEnd d b i.1 := g.slotStart_le_slotEnd d b i.1
      have h2 : g.slotEnd d b i.1 ≤ b + T := by
        rw [← g.slotStart_M d b, g.slotEnd_def]
        exact g.monotone_slotStart d b (Nat.succ_le_of_lt i.2)
      have hint_prod : ∀ x y,
          IntervalIntegrable (fun t ↦ c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t)
            volume x y := fun x y ↦
        (((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico).intervalIntegrable).continuousOn_mul
          (c.continuous_cost_snd _).continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_prod b (g.slotStart d b i.1))
          (hint_prod (g.slotStart d b i.1) (b + T)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_prod (g.slotStart d b i.1) (g.slotEnd d b i.1))
          (hint_prod (g.slotEnd d b i.1) (b + T))]
      have hL : (∫ t in b..(g.slotStart d b i.1),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) = 0 := by
        rw [intervalIntegral.integral_of_le h0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_notMem
            (fun (hm : t ∈ Ico (g.slotStart d b i.1) (g.slotEnd d b i.1)) ↦
              not_le_of_gt ht.2 hm.1),
          mul_zero]
      have hR : (∫ t in (g.slotEnd d b i.1)..(b + T),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) = 0 := by
        rw [intervalIntegral.integral_of_le h2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_notMem
            (fun (hm : t ∈ Ico (g.slotStart d b i.1) (g.slotEnd d b i.1)) ↦
              not_lt_of_ge (le_of_lt ht.1) hm.2),
          mul_zero]
      have hM : (∫ t in (g.slotStart d b i.1)..(g.slotEnd d b i.1),
          c.cost (g.slotCenter i.1) t * g.sortedFlow d b i t) =
          d.mu * ∫ t in (g.slotStart d b i.1)..(g.slotEnd d b i.1),
            c.cost (g.slotCenter i.1) t := by
        rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [SlotGrid.sortedFlow_def,
          Set.indicator_of_mem (s := Ico (g.slotStart d b i.1) (g.slotEnd d b i.1))
            ⟨le_of_lt ht.1, ht.2⟩,
          mul_comm]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun t ↦ c.cost (g.slotCenter i.1) t) (g.slotStart d b i.1)
        (a := (0 : ℝ)) (b := g.slotWidth d i.1)
      rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hshift
      rw [hL, hM, hR, zero_add, add_zero, hshift]
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range
      (fun i ↦ d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        c.cost (g.slotCenter i) (g.slotStart d b i + u)) g.M
  have hfoc_eq : g.slotStartFoc d c.toScheduleCostBase a₀ =
      ∑ i ∈ Finset.range g.M, d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (-c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u))) := by
    rw [SlotGrid.slotStartFoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := intervalIntegral.integral_comp_add_left
      (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) (g.slotStart d a₀ i)
      (a := (0 : ℝ)) (b := g.slotWidth d i)
    rw [add_zero, ← g.slotEnd_eq_slotStart_add] at hc
    rw [hc]
  have hconv_pt : ∀ x y : ℝ, c.profileDeriv x * (y - x) ≤ c.profile y - c.profile x := by
    intro x y
    have hint_f : IntervalIntegrable c.profileDeriv volume x y :=
      c.continuous_profileDeriv.intervalIntegrable x y
    have hftc : (∫ z in x..y, c.profileDeriv z) = c.profile y - c.profile x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ c.hasDerivAt_profile z) hint_f
    rcases le_total x y with hxy | hyx
    · have hmono : (∫ _z in x..y, c.profileDeriv x) ≤ ∫ z in x..y, c.profileDeriv z :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint_f
          fun z hz ↦ c.monotone_profileDeriv hz.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      linarith
    · have hftc' : (∫ z in y..x, c.profileDeriv z) = c.profile x - c.profile y :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ c.hasDerivAt_profile z)
          hint_f.symm
      have hmono : (∫ z in y..x, c.profileDeriv z) ≤ ∫ _z in y..x, c.profileDeriv x :=
        intervalIntegral.integral_mono_on hyx hint_f.symm intervalIntegrable_const
          fun z hz ↦ c.monotone_profileDeriv hz.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc'] at hmono
      linarith
  suffices h : 0 ≤ g.dsoObjective c.toScheduleCostBase a (g.sortedFlow d a) -
      g.dsoObjective c.toScheduleCostBase a₀ (g.sortedFlow d a₀) by linarith
  rw [hobj_eq a, hobj_eq a₀, ← Finset.sum_sub_distrib]
  have hlin_zero :
      ∑ i ∈ Finset.range g.M, (a - a₀) * (d.mu * ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (-c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u)))) = 0 := by
    rw [← Finset.mul_sum, ← hfoc_eq, g.slotOptStart_foc d c, mul_zero]
  refine hlin_zero.ge.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hw := g.slotWidth_nonneg d i
  have hint_a : IntervalIntegrable (fun u ↦ c.cost (g.slotCenter i) (g.slotStart d a i + u))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_cost_snd _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_a0 : IntervalIntegrable (fun u ↦ c.cost (g.slotCenter i) (g.slotStart d a₀ i + u))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_cost_snd _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hint_fp : IntervalIntegrable
      (fun u ↦ -c.profileDeriv (g.slotCenter i - (g.slotStart d a₀ i + u)))
      volume 0 (g.slotWidth d i) :=
    ((c.continuous_profileDeriv.comp
      (continuous_const.sub (continuous_const.add continuous_id))).neg).intervalIntegrable _ _
  have hsub_int :
      (∫ u in (0 : ℝ)..(g.slotWidth d i), c.cost (g.slotCenter i) (g.slotStart d a i + u)) -
      (∫ u in (0 : ℝ)..(g.slotWidth d i), c.cost (g.slotCenter i) (g.slotStart d a₀ i + u)) =
      ∫ u in (0 : ℝ)..(g.slotWidth d i),
        (c.cost (g.slotCenter i) (g.slotStart d a i + u) -
          c.cost (g.slotCenter i) (g.slotStart d a₀ i + u)) :=
    (intervalIntegral.integral_sub hint_a hint_a0).symm
  rw [← mul_sub d.mu, hsub_int, mul_left_comm, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt d.mu_pos)
  refine intervalIntegral.integral_mono_on hw (hint_fp.const_mul _) (hint_a.sub hint_a0)
    fun u _ ↦ ?_
  have hcv := hconv_pt
    (g.slotCenter i - (g.slotStart d a₀ i + u))
    (g.slotCenter i - (g.slotStart d a i + u))
  have hdiff_z : (g.slotCenter i - (g.slotStart d a i + u)) -
      (g.slotCenter i - (g.slotStart d a₀ i + u)) = -(a - a₀) := by
    simp only [SlotGrid.slotStart_def]; ring
  rw [hdiff_z] at hcv
  simp only [ScheduleCostBase.cost_def]
  linarith

/-- Right-endpoint vanishing of the slot-based managed lane toll at the optimal active-period
start time $\tilde{a}$ (`paper.tex:1025-1026`, `fig:toll_pattern`):
$p^*_\Delta(\tilde{a} + T) = 0$. -/
theorem SlotGrid.toll_slotOptStart_end {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) :
    g.toll d c.toScheduleCostBase (g.slotOptStart d c) (g.slotOptStart d c + T) = 0 := by
  set a := g.slotOptStart d c
  have hfoc := g.slotOptStart_foc d c
  rw [SlotGrid.slotStartFoc, ← Finset.mul_sum, mul_eq_zero] at hfoc
  have hsum : (∑ i ∈ Finset.range g.M,
      ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))) = 0 :=
    hfoc.resolve_left (ne_of_gt d.mu_pos)
  have hpref : ∀ n : ℕ, n ≤ g.M →
      (∑ i ∈ Finset.range n,
        ∫ t in (g.slotStart d a i)..(g.slotEnd d a i), (-c.profileDeriv (g.slotCenter i - t))) =
      -(g.toll d c.toScheduleCostBase a (g.slotStart d a n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have hn_lt : n < g.M := Nat.lt_of_succ_le hn
      have hint : IntervalIntegrable (fun t ↦ -c.profileDeriv (g.slotCenter n - t))
          volume (g.slotStart d a n) (g.slotEnd d a n) :=
        ((c.continuous_profileDeriv.comp
          (continuous_const.sub continuous_id)).neg).intervalIntegrable _ _
      have hftc : (∫ t in (g.slotStart d a n)..(g.slotEnd d a n),
          (-c.profileDeriv (g.slotCenter n - t))) =
          c.cost (g.slotCenter n) (g.slotEnd d a n) -
            c.cost (g.slotCenter n) (g.slotStart d a n) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ c.hasDerivAt_cost_snd (g.slotCenter n) t) hint
      have hle_slot := g.slotStart_le_slotEnd d a n
      have htoll_l := g.toll_eq_on_slot d c.toScheduleCostBase a hn_lt ⟨le_rfl, hle_slot⟩
      have htoll_r := g.toll_eq_on_slot d c.toScheduleCostBase a hn_lt ⟨hle_slot, le_rfl⟩
      rw [Finset.sum_range_succ, ih (le_of_lt hn_lt), hftc, htoll_l, ← g.slotEnd_def, htoll_r]
      ring
  have hM := hpref g.M le_rfl
  rw [hsum, g.slotStart_M] at hM
  linarith

/-- Lipschitz start-time shift (`eq:a_Lip`, `paper.tex:3154-3160`): the optimal slot-DSO start time
$\tilde{a}$ and the continuous-DSO start time $a_0$ differ by at most $\Delta / 2$. -/
theorem SlotGrid.abs_slotOptStart_sub_contOptStart_le {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) (c : ScheduleDelayCost T) :
    |g.slotOptStart d c - contOptStart d c| ≤ g.delta / 2 := by
  set a₀ := contOptStart d c
  set atilde := g.slotOptStart d c
  have hcont_sum : (∑ i ∈ Finset.range g.M,
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))) = 0 := by
    let ψ : ℝ → ℝ := fun θ ↦ d.nu θ * (-c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ)))
    have hψ_int : ∀ x y, IntervalIntegrable ψ volume x y := by
      intro x y
      have hcont_f : Continuous (fun θ ↦ -c.profileDeriv (θ - (a₀ + d.cumArrivalOffset θ))) :=
        (c.continuous_profileDeriv.comp
          (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg
      obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
        (s := uIcc x y) hcont_f.continuousOn
      rw [intervalIntegrable_iff]
      refine ((d.integrable_nu.const_mul C).integrableOn).mono'
        (d.integrable_nu.aestronglyMeasurable.restrict.mul hcont_f.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      dsimp [ψ]
      have hCθ := hC θ (uIoc_subset_uIcc hθ)
      rw [Real.norm_eq_abs] at hCθ
      rw [abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
      exact mul_le_mul_of_nonneg_right hCθ (d.nu_nonneg θ)
    have hsplit : ∀ k : ℕ, (∑ i ∈ Finset.range k, ∫ θ in g.slotLeft i..g.slotRight i, ψ θ) =
        ∫ θ in (0 : ℝ)..g.slotLeft k, ψ θ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, g.slotRight_eq_slotLeft_succ,
          intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 _) (hψ_int _ _)]
    have h0T : (∫ θ in (0 : ℝ)..T, ψ θ) = ∫ θ in d.thetaMin..d.thetaMax, ψ θ := by
      have hL : (∫ θ in (0 : ℝ)..d.thetaMin, ψ θ) = 0 := by
        rw [intervalIntegral.integral_of_le d.thetaMin_nonneg,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
        dsimp [ψ]
        rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.2 hm.1), zero_mul]
      have hR : (∫ θ in d.thetaMax..T, ψ θ) = 0 := by
        rw [intervalIntegral.integral_of_le d.thetaMax_le_T]
        refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
        dsimp [ψ]
        rw [d.nu_support θ (fun hm ↦ not_le_of_gt hθ.1 hm.2), zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_int 0 d.thetaMin)
          (hψ_int d.thetaMin T),
        ← intervalIntegral.integral_add_adjacent_intervals (hψ_int d.thetaMin d.thetaMax)
          (hψ_int d.thetaMax T),
        hL, hR, zero_add, add_zero]
    calc (∑ i ∈ Finset.range g.M, ∫ θ in g.slotLeft i..g.slotRight i, ψ θ)
        = ∫ θ in (0 : ℝ)..g.slotLeft g.M, ψ θ := hsplit g.M
      _ = ∫ θ in (0 : ℝ)..T, ψ θ := by rw [g.slotLeft_M]
      _ = ∫ θ in d.thetaMin..d.thetaMax, ψ θ := h0T
      _ = profileStartFoc d c.toScheduleCostBase id a₀ := rfl
      _ = 0 := contOptStart_foc d c
  have hslot_eq : ∀ a : ℝ, ∀ i : ℕ,
      d.mu * (∫ t in (g.slotStart d a i)..(g.slotEnd d a i),
        (-c.profileDeriv (g.slotCenter i - t))) =
      ∫ θ in g.slotLeft i..g.slotRight i,
        d.nu θ * (-c.profileDeriv (g.slotCenter i - (a + d.cumArrivalOffset θ))) := by
    intro a i
    have hg_cont : Continuous (fun u ↦ -c.profileDeriv (g.slotCenter i - (a + u))) :=
      (c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add continuous_id))).neg
    rw [d.integral_nu_comp_cumArrivalOffset hg_cont (g.slotLeft_le_slotRight i),
      g.slotRight_eq_slotLeft_succ, ← g.cumSlotWidth_eq_cumArrivalOffset,
      ← g.cumSlotWidth_eq_cumArrivalOffset]
    congr 1
    have hc := intervalIntegral.integral_comp_add_left
      (fun t ↦ -c.profileDeriv (g.slotCenter i - t)) a
      (a := g.cumSlotWidth d i) (b := g.slotWidth d i + g.cumSlotWidth d i)
    have hsucc : g.cumSlotWidth d (i + 1) = g.slotWidth d i + g.cumSlotWidth d i := by
      linarith [cumSlotWidth_succ g d i]
    rw [← hsucc] at hc
    rw [SlotGrid.slotStart_def, SlotGrid.slotEnd_def]
    exact hc.symm
  have hint_nu_cont : ∀ f : ℝ → ℝ, Continuous f → ∀ i : ℕ,
      IntervalIntegrable (fun θ ↦ d.nu θ * f θ) volume (g.slotLeft i) (g.slotRight i) := by
    intro f hf i
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (s := uIcc (g.slotLeft i) (g.slotRight i)) hf.continuousOn
    rw [intervalIntegrable_iff]
    refine ((d.integrable_nu.const_mul C).integrableOn).mono'
      (d.integrable_nu.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC θ (uIoc_subset_uIcc hθ)) (d.nu_nonneg θ)
  have hlow : g.slotStartFoc d c.toScheduleCostBase (a₀ - g.delta / 2) ≤ 0 := by
    rw [SlotGrid.slotStartFoc, ← hcont_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hslot_eq]
    refine intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      fun θ hθ ↦ ?_
    rw [g.slotRight_eq_slotCenter_add] at hθ
    have harg : θ - (a₀ + d.cumArrivalOffset θ) ≤
        g.slotCenter i - (a₀ - g.delta / 2 + d.cumArrivalOffset θ) := by linarith [hθ.2]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (c.monotone_profileDeriv harg)) (d.nu_nonneg θ)
  have hhigh : 0 ≤ g.slotStartFoc d c.toScheduleCostBase (a₀ + g.delta / 2) := by
    rw [SlotGrid.slotStartFoc, ← hcont_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hslot_eq]
    refine intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_id.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      (hint_nu_cont _ ((c.continuous_profileDeriv.comp
        (continuous_const.sub (continuous_const.add d.continuous_cumArrivalOffset))).neg) i)
      fun θ hθ ↦ ?_
    rw [g.slotLeft_eq_slotCenter_sub] at hθ
    have harg : g.slotCenter i - (a₀ + g.delta / 2 + d.cumArrivalOffset θ) ≤
        θ - (a₀ + d.cumArrivalOffset θ) := by linarith [hθ.1]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (c.monotone_profileDeriv harg)) (d.nu_nonneg θ)
  obtain ⟨m, Ms, _, hmem, hlt_m, hgt_M, _, _⟩ := slotStartFoc_interval g d c
  have hatilde_mem : atilde ∈ Icc m Ms := by
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      linarith [hlt_m atilde hlt, g.slotOptStart_foc d c]
    · by_contra hgt; push Not at hgt
      linarith [hgt_M atilde hgt, g.slotOptStart_foc d c]
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hle_a : atilde ≤ a₀ - g.delta / 2 := by linarith
    have h_le_M : a₀ - g.delta / 2 ≤ Ms := by
      by_contra hgt; push Not at hgt
      linarith [hgt_M (a₀ - g.delta / 2) hgt]
    have h_mem_sub : a₀ - g.delta / 2 ∈ Icc m Ms :=
      ⟨le_trans hatilde_mem.1 hle_a, h_le_M⟩
    have hbnd := (g.slotStartFoc_sub_bounds d c hle_a (hmem atilde hatilde_mem)
      (hmem (a₀ - g.delta / 2) h_mem_sub)).1
    rw [g.slotOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (a₀ - g.delta / 2 - atilde) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have hle_a : a₀ + g.delta / 2 ≤ atilde := by linarith
    have hm_le : m ≤ a₀ + g.delta / 2 := by
      by_contra hlt; push Not at hlt
      linarith [hlt_m (a₀ + g.delta / 2) hlt]
    have h_mem_add : a₀ + g.delta / 2 ∈ Icc m Ms :=
      ⟨hm_le, le_trans hle_a hatilde_mem.2⟩
    have hbnd := (g.slotStartFoc_sub_bounds d c hle_a (hmem (a₀ + g.delta / 2) h_mem_add)
      (hmem atilde hatilde_mem)).1
    rw [g.slotOptStart_foc] at hbnd
    have hpos : 0 < d.totalMass * c.ddotMin * (atilde - (a₀ + g.delta / 2)) :=
      mul_pos (mul_pos d.totalMass_pos c.ddotMin_pos) (by linarith)
    linarith

end

end Papers.arxiv_2606_17400
