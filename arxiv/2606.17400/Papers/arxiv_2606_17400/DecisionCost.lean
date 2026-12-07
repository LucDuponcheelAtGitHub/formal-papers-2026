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

public import Papers.arxiv_2606_17400.Mechanism
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Toll Lipschitz Continuity and Within-Slot Mean Cost Evaluation

This module formalizes Section 3.3 (second half) and Section 3.4 of `arXiv:2606.17400v1`:
- Lipschitz continuity of equilibrium generalized costs across slots (`eqCost_lipschitz`) and
  Lipschitz continuity on $[0, T]$ of the managed lane toll $p^*_\Delta(t)$ with constant
  $L_p = \dot{c}_{\max}$ (`lem:toll_Lip`, `toll_lipschitz_window`).
- Individual vehicle decision cost $C_\Delta(s_i; \theta)$ (`decisionCost`), no-toll cost
  $C^{\mathrm{NT}}_\Delta(s_i; \theta)$ (`noTollCost`), and the generalized-cost decomposition
  `decisionCost_eq_eqCost_add_mean` (`eq:C_decomp`).
- Composite midpoint quadrature bound (`abs_integral_sub_compositeMidpointSum_le_of_deriv_lip`)
  for $C^1$ integrands with Lipschitz first derivative — valid across finite curvature kinks
  without additional kink remainder terms — and its specialization to
  `within_slot_mean_error` and `within_slot_mean_error_delta_sq` (`lem:within_slot_mean`).

## Main declarations

- `SlotGrid.eqCost_lipschitz`: $|\lambda^*_\Delta(s_j) - \lambda^*_\Delta(s_i)| \le
  \dot{c}_{\max} |s_j - s_i|$.
- `SlotGrid.toll_lipschitz_window`: $|p^*_\Delta(t) - p^*_\Delta(t')| \le \dot{c}_{\max} |t - t'|$
  on $[0, T]$ (`lem:toll_Lip`).
- `SlotGrid.decisionCost`, `SlotGrid.noTollCost`, `SlotGrid.discreteDecisionCost`: continuum
  tolled, continuum no-toll, and discrete equispaced within-slot decision costs.
- `SlotGrid.within_slot_mean_error`, `SlotGrid.within_slot_mean_error_delta_sq`: uniform
  $\ddot{c}_{\max} / (12 \mu^2)$ and $\frac{1}{12} \ddot{c}_{\max} (\nu^{\mathrm{peak}}/\mu)^2
  \Delta^2$ bounds between discrete and continuous within-slot mean costs (`lem:within_slot_mean`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 3.3--3.4 (`lem:toll_Lip`, `eq:toll_Lip`, `lem:within_slot_mean`,
  `eq:discrete_to_continuous`, `eq:individual_cost`) and Appendix B.2--B.3 (`app:proof_toll_Lip`,
  `app:proof_within_slot_mean`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter PaperLib
open scoped BigOperators

public section

namespace SlotGrid

/-- Lipschitz continuity of equilibrium generalized costs across slots (`app:proof_toll_Lip`,
`paper.tex:2461-2463`): $|\lambda^*_\Delta(s_j) - \lambda^*_\Delta(s_i)| \le \dot{c}_{\max}
|s_j - s_i|$ when active arrivals fill $[0, T]$ (`t₀ = 0`). -/
theorem eqCost_lipschitz {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i j : ℕ} (hi : i < g.M) (hj : j < g.M) :
    |g.eqCost d c.toScheduleCostBase 0 j - g.eqCost d c.toScheduleCostBase 0 i| ≤
      c.cDotMax * |g.slotCenter j - g.slotCenter i| := by
  have step : ∀ k : ℕ, k + 1 < g.M →
      |g.eqCost d c.toScheduleCostBase 0 (k + 1) - g.eqCost d c.toScheduleCostBase 0 k| ≤
        c.cDotMax * g.delta := by
    intro k hk1
    rw [g.eqCost_sub_succ]
    have htb : g.slotEnd d 0 k ∈ Icc 0 T := by
      refine ⟨?_, ?_⟩
      · calc (0 : ℝ) = g.slotStart d 0 0 := (g.slotStart_zero d 0).symm
          _ ≤ g.slotStart d 0 (k + 1) := g.monotone_slotStart d 0 (Nat.zero_le _)
          _ = g.slotEnd d 0 k := rfl
      · calc g.slotEnd d 0 k = g.slotStart d 0 (k + 1) := rfl
          _ ≤ g.slotStart d 0 g.M := g.monotone_slotStart d 0 (le_of_lt hk1)
          _ = T := by simp
    have hlip := c.cost_lipschitz_fst (g.slotCenter_mem_Icc hk1)
      (g.slotCenter_mem_Icc (Nat.lt_succ_self k |>.trans hk1)) htb
    simpa [g.slotCenter_succ, abs_of_pos g.delta_pos] using hlip
  have chain : ∀ a n : ℕ, a + n < g.M →
      |g.eqCost d c.toScheduleCostBase 0 (a + n) - g.eqCost d c.toScheduleCostBase 0 a| ≤
        c.cDotMax * ((n : ℝ) * g.delta) := by
    intro a n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro han
      have h1 := ih (Nat.lt_of_succ_lt han)
      have h2 := step (a + n) han
      calc |g.eqCost d c.toScheduleCostBase 0 (a + n + 1) - g.eqCost d c.toScheduleCostBase 0 a|
          = |(g.eqCost d c.toScheduleCostBase 0 (a + n + 1) -
              g.eqCost d c.toScheduleCostBase 0 (a + n)) +
             (g.eqCost d c.toScheduleCostBase 0 (a + n) -
              g.eqCost d c.toScheduleCostBase 0 a)| := by ring_nf
        _ ≤ |g.eqCost d c.toScheduleCostBase 0 (a + n + 1) -
              g.eqCost d c.toScheduleCostBase 0 (a + n)| +
            |g.eqCost d c.toScheduleCostBase 0 (a + n) -
              g.eqCost d c.toScheduleCostBase 0 a| := abs_add_le _ _
        _ ≤ c.cDotMax * g.delta + c.cDotMax * ((n : ℝ) * g.delta) := add_le_add h2 h1
        _ = c.cDotMax * (((n + 1 : ℕ) : ℝ) * g.delta) := by push_cast; ring
  rcases le_total i j with hij | hji
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hsc : |g.slotCenter (i + n) - g.slotCenter i| = (n : ℝ) * g.delta := by
      rw [g.slotCenter_sub_slotCenter]
      have : ((i + n : ℕ) : ℝ) - (i : ℝ) = (n : ℝ) := by push_cast; ring
      rw [this, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt g.delta_pos))]
    rw [hsc]
    exact chain i n hj
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [abs_sub_comm, abs_sub_comm (g.slotCenter j)]
    have hsc : |g.slotCenter (j + n) - g.slotCenter j| = (n : ℝ) * g.delta := by
      rw [g.slotCenter_sub_slotCenter]
      have : ((j + n : ℕ) : ℝ) - (j : ℝ) = (n : ℝ) := by push_cast; ring
      rw [this, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt g.delta_pos))]
    rw [hsc]
    exact chain j n hi

/-- Lipschitz continuity of the managed lane toll (`lem:toll_Lip`, `eq:toll_Lip`):
under window saturation (`t₀ = 0`), $|p^*_\Delta(t) - p^*_\Delta(t')| \le \dot{c}_{\max} |t - t'|$
for all $t, t' \in [0, T]$. -/
theorem toll_lipschitz_window {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {t t' : ℝ}
    (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) :
    |g.toll d c.toScheduleCostBase 0 t - g.toll d c.toScheduleCostBase 0 t'| ≤
      c.cDotMax * |t - t'| := by
  have hend_le_T : ∀ m : ℕ, m < g.M → g.slotEnd d 0 m ≤ T := by
    intro m hm
    calc g.slotEnd d 0 m = g.slotStart d 0 (m + 1) := g.slotEnd_def d 0 m
      _ ≤ g.slotStart d 0 g.M := g.monotone_slotStart d 0 (Nat.succ_le_of_lt hm)
      _ = T := by simp
  have step_slots : ∀ a n : ℕ, a + n < g.M →
      ∀ x y : ℝ, x ∈ Icc (g.slotStart d 0 a) (g.slotEnd d 0 a) →
        y ∈ Icc (g.slotStart d 0 (a + n)) (g.slotEnd d 0 (a + n)) → x ≤ y →
        |g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 x| ≤
          c.cDotMax * (y - x) := by
    intro a n
    induction n with
    | zero =>
      intro ha x y hx hy hxy
      simp only [Nat.add_zero] at ha hy ⊢
      rw [g.toll_eq_on_slot d c.toScheduleCostBase 0 ha hx,
        g.toll_eq_on_slot d c.toScheduleCostBase 0 ha hy]
      have hxIcc : x ∈ Icc 0 T :=
        ⟨le_trans (by simpa using g.monotone_slotStart d 0 (Nat.zero_le a)) hx.1,
         le_trans hx.2 (hend_le_T a ha)⟩
      have hyIcc : y ∈ Icc 0 T :=
        ⟨le_trans (by simpa using g.monotone_slotStart d 0 (Nat.zero_le a)) hy.1,
         le_trans hy.2 (hend_le_T a ha)⟩
      have hlip := c.cost_lipschitz_snd (g.slotCenter_mem_Icc ha) hxIcc hyIcc
      have heq : |(g.eqCost d c.toScheduleCostBase 0 a - c.cost (g.slotCenter a) y) -
          (g.eqCost d c.toScheduleCostBase 0 a - c.cost (g.slotCenter a) x)| =
          |c.cost (g.slotCenter a) x - c.cost (g.slotCenter a) y| := by
        rw [show (g.eqCost d c.toScheduleCostBase 0 a - c.cost (g.slotCenter a) y) -
          (g.eqCost d c.toScheduleCostBase 0 a - c.cost (g.slotCenter a) x) =
          c.cost (g.slotCenter a) x - c.cost (g.slotCenter a) y by ring]
      rw [heq]
      rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
    | succ n ih =>
      intro han x y hx hy _
      rw [← Nat.add_assoc] at han hy
      set tb := g.slotStart d 0 (a + n + 1)
      have htb_left : tb ∈ Icc (g.slotStart d 0 (a + n)) (g.slotEnd d 0 (a + n)) :=
        ⟨g.slotStart_le_slotEnd d 0 (a + n), le_rfl⟩
      have htb_right : tb ∈ Icc (g.slotStart d 0 (a + n + 1)) (g.slotEnd d 0 (a + n + 1)) :=
        ⟨le_rfl, g.slotStart_le_slotEnd d 0 (a + n + 1)⟩
      have hx_le_tb : x ≤ tb := le_trans hx.2 (g.monotone_slotStart d 0 (by omega))
      have htb_le_y : tb ≤ y := hy.1
      have h1 := ih (Nat.lt_of_succ_lt han) x tb hx htb_left hx_le_tb
      have h2 : |g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 tb| ≤
          c.cDotMax * (y - tb) := by
        rw [g.toll_eq_on_slot d c.toScheduleCostBase 0 han hy,
          g.toll_eq_on_slot d c.toScheduleCostBase 0 han htb_right]
        have htbIcc : tb ∈ Icc 0 T :=
          ⟨le_trans (by simpa using g.monotone_slotStart d 0 (Nat.zero_le _)) htb_right.1,
           le_trans htb_right.2 (hend_le_T _ han)⟩
        have hyIcc : y ∈ Icc 0 T :=
          ⟨le_trans (by simpa using g.monotone_slotStart d 0 (Nat.zero_le _)) hy.1,
           le_trans hy.2 (hend_le_T _ han)⟩
        have hlip := c.cost_lipschitz_snd (g.slotCenter_mem_Icc han) htbIcc hyIcc
        rw [show (g.eqCost d c.toScheduleCostBase 0 (a + n + 1) -
            c.cost (g.slotCenter (a + n + 1)) y) -
            (g.eqCost d c.toScheduleCostBase 0 (a + n + 1) -
            c.cost (g.slotCenter (a + n + 1)) tb) =
            c.cost (g.slotCenter (a + n + 1)) tb - c.cost (g.slotCenter (a + n + 1)) y by ring]
        rwa [abs_sub_comm tb y, abs_of_nonneg (sub_nonneg.mpr htb_le_y)] at hlip
      calc |g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 x|
          = |(g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 tb) +
             (g.toll d c.toScheduleCostBase 0 tb - g.toll d c.toScheduleCostBase 0 x)| := by
              ring_nf
        _ ≤ |g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 tb| +
            |g.toll d c.toScheduleCostBase 0 tb - g.toll d c.toScheduleCostBase 0 x| :=
              abs_add_le _ _
        _ ≤ c.cDotMax * (y - tb) + c.cDotMax * (tb - x) := add_le_add h2 h1
        _ = c.cDotMax * (y - x) := by ring
  have ordered : ∀ x y : ℝ, x ∈ Icc 0 T → y ∈ Icc 0 T → x ≤ y →
      |g.toll d c.toScheduleCostBase 0 y - g.toll d c.toScheduleCostBase 0 x| ≤
        c.cDotMax * (y - x) := by
    intro x y hx hy hxy
    obtain ⟨i, hiM, hxi⟩ := g.exists_slot_of_mem_active d (t₀ := 0) (by simpa using hx)
    obtain ⟨j, hjM, hyj⟩ := g.exists_slot_of_mem_active d (t₀ := 0) (by simpa using hy)
    rcases le_total i j with hij | hji
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact step_slots i n hjM x y hxi hyj hxy
    · rcases eq_or_lt_of_le hji with h_eq | hlt
      · rw [h_eq] at hyj
        exact step_slots i 0 hiM x y hxi (by simpa using hyj) hxy
      · have hy_le_x : y ≤ x :=
          le_trans hyj.2 (le_trans (g.monotone_slotStart d 0 hlt) hxi.1)
        have hxy_eq : x = y := le_antisymm hxy hy_le_x
        rw [hxy_eq]
        simp
  rcases le_total t' t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ordered t' t ht' ht hle
  · rw [abs_sub_comm, abs_sub_comm t t', abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ordered t t' ht ht' hle

/-! ### Individual Vehicle Decision Cost and Within-Slot Mean (`lem:within_slot_mean`) -/

/-- Slot-averaged equilibrium generalized cost $\bar{\lambda}(\Delta) =
M^{-1} \sum_{i=0}^{M-1} \lambda^*_\Delta(s_i)$ (`eq:relative_epsilon`, `paper.tex:1949-1950`). -/
@[expose] noncomputable def avgEqCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) : ℝ :=
  (1 / (g.M : ℝ)) * ∑ i ∈ Finset.range g.M, g.eqCost d c t₀ i

theorem avgEqCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.avgEqCost d c t₀ =
      (1 / (g.M : ℝ)) * ∑ i ∈ Finset.range g.M, g.eqCost d c t₀ i := rfl

/-- Individual vehicle decision cost $C_\Delta(s_i; \theta)$ (`eq:individual_cost`): the
continuous uniform mean of $c(\theta, t) + p^*_\Delta(t)$ over $\Gamma^*_\Delta(s_i)$ when
$W_\Delta(s_i) > 0$, and evaluated at the degenerate point $t^-_\Delta(s_i)$ when
$W_\Delta(s_i) = 0$. -/
@[expose] noncomputable def decisionCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ : ℝ) : ℝ :=
  if g.slotWidth d i = 0 then
    c.cost θ (g.slotStart d t₀ i) + g.toll d c t₀ (g.slotStart d t₀ i)
  else
    (1 / g.slotWidth d i) *
      ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), (c.cost θ t + g.toll d c t₀ t)

theorem decisionCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ : ℝ) :
    g.decisionCost d c t₀ i θ =
      if g.slotWidth d i = 0 then
        c.cost θ (g.slotStart d t₀ i) + g.toll d c t₀ (g.slotStart d t₀ i)
      else
        (1 / g.slotWidth d i) *
          ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), (c.cost θ t + g.toll d c t₀ t) := rfl

/-- No-toll individual vehicle cost $C^{\mathrm{NT}}_\Delta(s_i; \theta)$ (`eq:cost_NP`): the
continuous uniform mean of schedule delay cost $c(\theta, t)$ alone over $\Gamma^*_\Delta(s_i)$. -/
@[expose] noncomputable def noTollCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ : ℝ) : ℝ :=
  if g.slotWidth d i = 0 then
    c.cost θ (g.slotStart d t₀ i)
  else
    (1 / g.slotWidth d i) *
      ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), c.cost θ t

theorem noTollCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (θ : ℝ) :
    g.noTollCost d c t₀ i θ =
      if g.slotWidth d i = 0 then
        c.cost θ (g.slotStart d t₀ i)
      else
        (1 / g.slotWidth d i) *
          ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), c.cost θ t := rfl

theorem decisionCost_of_pos {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hw : 0 < g.slotWidth d i) (θ : ℝ) :
    g.decisionCost d c t₀ i θ =
      (1 / g.slotWidth d i) *
        ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), (c.cost θ t + g.toll d c t₀ t) := by
  rw [g.decisionCost_def d c, ite_eq_right (ne_of_gt hw)]

theorem noTollCost_of_pos {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hw : 0 < g.slotWidth d i) (θ : ℝ) :
    g.noTollCost d c t₀ i θ =
      (1 / g.slotWidth d i) *
        ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), c.cost θ t := by
  rw [g.noTollCost_def d c, ite_eq_right (ne_of_gt hw)]

/-- Decomposition of `decisionCost` on any slot $i < M$ (`eq:C_decomp`, `paper.tex:2806-2814`):
$C_\Delta(s_i; \theta) = \lambda^*_\Delta(s_i) + \frac{1}{W_i}\int_{\Gamma_i} [c(\theta, t) -
c(s_i, t)]\,dt$ for $W_i > 0$, and $\lambda^*_\Delta(s_i) + c(\theta, a_i) - c(s_i, a_i)$ when
$W_i = 0$. -/
theorem decisionCost_eq_eqCost_add_mean {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hi : i < g.M) (θ : ℝ)
    (hw : 0 < g.slotWidth d i) :
    g.decisionCost d c t₀ i θ =
      g.eqCost d c t₀ i +
        (1 / g.slotWidth d i) *
          ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i),
            (c.cost θ t - c.cost (g.slotCenter i) t) := by
  rw [g.decisionCost_of_pos d c t₀ hw]
  have h1 : g.slotStart d t₀ i ≤ g.slotEnd d t₀ i := g.slotStart_le_slotEnd d t₀ i
  have hcongr : ∀ t ∈ uIcc (g.slotStart d t₀ i) (g.slotEnd d t₀ i),
      c.cost θ t + g.toll d c t₀ t =
        g.eqCost d c t₀ i + (c.cost θ t - c.cost (g.slotCenter i) t) := by
    intro t ht
    rw [uIcc_of_le h1] at ht
    rw [g.toll_eq_on_slot d c t₀ hi ht]
    ring
  have hdiff_int : IntervalIntegrable (fun t ↦ c.cost θ t - c.cost (g.slotCenter i) t)
      volume (g.slotStart d t₀ i) (g.slotEnd d t₀ i) :=
    ((c.continuous_cost_snd θ).sub (c.continuous_cost_snd _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add intervalIntegrable_const hdiff_int,
    intervalIntegral.integral_const, smul_eq_mul, g.slotEnd_sub_slotStart]
  field_simp [ne_of_gt hw]

theorem decisionCost_of_zero {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hi : i < g.M) (hw : g.slotWidth d i = 0) (θ : ℝ) :
    g.decisionCost d c t₀ i θ =
      g.eqCost d c t₀ i + c.cost θ (g.slotStart d t₀ i) -
        c.cost (g.slotCenter i) (g.slotStart d t₀ i) := by
  simp only [decisionCost, hw, ↓reduceIte]
  have hmem : g.slotStart d t₀ i ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i) :=
    ⟨le_rfl, g.slotStart_le_slotEnd d t₀ i⟩
  rw [g.toll_eq_on_slot d c t₀ hi hmem]
  ring

private lemma abs_integral_sub_midpoint_le_of_deriv_lip {f f' : ℝ → ℝ} {u v M₂ : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |f' x - f' y| ≤ M₂ * |x - y|) :
    |(∫ x in u..v, f x) - (v - u) * f ((u + v) / 2)| ≤ M₂ * (v - u) ^ 3 / 24 := by
  have hM₂ : 0 ≤ M₂ ∨ u = v := by
    rcases eq_or_lt_of_le huv with h_eq | hlt
    · exact Or.inr h_eq
    · left
      have h := hlip u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩
      have hpos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hlt))
      exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h) hpos
  rcases hM₂ with hM₂_nn | rfl
  · set m : ℝ := (u + v) / 2 with hm
    set h : ℝ := (v - u) / 2 with hh_def
    have hh : 0 ≤ h := by linarith
    have hum : u ≤ m := by linarith
    have hmv : m ≤ v := by linarith
    have hcont : ContinuousOn f (Icc u v) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    have hplus_cont : ContinuousOn (fun t ↦ f (m + t)) (Icc 0 h) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦
        ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    have hminus_cont : ContinuousOn (fun t ↦ f (m - t)) (Icc 0 h) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    have hplus_int : IntervalIntegrable (fun t ↦ f (m + t)) volume 0 h :=
      hplus_cont.intervalIntegrable_of_Icc hh
    have hminus_int : IntervalIntegrable (fun t ↦ f (m - t)) volume 0 h :=
      hminus_cont.intervalIntegrable_of_Icc hh
    have hr_eq : (∫ x in m..v, f x) = ∫ t in (0 : ℝ)..h, f (m + t) := by
      have hc := intervalIntegral.integral_comp_add_left f m (a := (0 : ℝ)) (b := h)
      rw [add_zero, show m + h = v by rw [hm, hh_def]; ring] at hc; exact hc.symm
    have hl_eq : (∫ x in u..m, f x) = ∫ t in (0 : ℝ)..h, f (m - t) := by
      have hc := intervalIntegral.integral_comp_sub_left f m (a := (0 : ℝ)) (b := h)
      rw [sub_zero, show m - h = u by rw [hm, hh_def]; ring] at hc; exact hc.symm
    have hdecomp : (∫ x in u..v, f x) - (v - u) * f m =
        ∫ t in (0 : ℝ)..h, (f (m + t) + f (m - t) - 2 * f m) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.mono (Icc_subset_Icc_right hmv) |>.intervalIntegrable_of_Icc hum)
        (hcont.mono (Icc_subset_Icc_left hum) |>.intervalIntegrable_of_Icc hmv),
        hl_eq, hr_eq,
        intervalIntegral.integral_sub (hplus_int.add hminus_int) intervalIntegrable_const,
        intervalIntegral.integral_add hplus_int hminus_int, intervalIntegral.integral_const,
        smul_eq_mul, hh_def]
      ring
    rw [hdecomp]
    have hsym : ∀ t ∈ Icc (0 : ℝ) h,
        |f (m + t) + f (m - t) - 2 * f m| ≤ M₂ * t ^ 2 := by
      intro t ht
      let G : ℝ → ℝ := fun s ↦ f (m + s) + f (m - s) - 2 * f m
      let G' : ℝ → ℝ := fun s ↦ f' (m + s) - f' (m - s)
      have hGderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt G (G' s) s := by
        intro s hs
        have hm1 : m + s ∈ Icc u v :=
          ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
           by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hm2 : m - s ∈ Icc u v :=
          ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
           by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hd1 : HasDerivAt (fun r ↦ f (m + r)) (f' (m + s)) s := by
          simpa [Function.comp_def, mul_one] using
            (hf (m + s) hm1).comp s ((hasDerivAt_id s).const_add m)
        have hd2 : HasDerivAt (fun r ↦ f (m - r)) (-f' (m - s)) s := by
          have hsub : HasDerivAt (fun r : ℝ ↦ m - r) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub m
          simpa [Function.comp_def, mul_neg_one] using (hf (m - s) hm2).comp s hsub
        simpa [G, G', sub_eq_add_neg] using (hd1.add hd2).sub_const (2 * f m)
      have hG'cont : ContinuousOn G' (Icc 0 t) := by
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        refine ⟨ε / (2 * M₂ + 1), div_pos hε (by linarith), fun r hr hsr ↦ ?_⟩
        rw [Real.dist_eq] at hsr ⊢
        have hm_s1 : m + s ∈ Icc u v := ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
          by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hm_s2 : m - s ∈ Icc u v := ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
          by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hm_r1 : m + r ∈ Icc u v := ⟨by linarith [hr.1, hr.2, ht.2, hm, hh_def],
          by linarith [hr.1, hr.2, ht.2, hm, hh_def]⟩
        have hm_r2 : m - r ∈ Icc u v := ⟨by linarith [hr.1, hr.2, ht.2, hm, hh_def],
          by linarith [hr.1, hr.2, ht.2, hm, hh_def]⟩
        have hl1 := hlip (m + r) hm_r1 (m + s) hm_s1
        have hl2 := hlip (m - r) hm_r2 (m - s) hm_s2
        have heq1 : |(m + r) - (m + s)| = |r - s| := by ring_nf
        have heq2 : |(m - r) - (m - s)| = |r - s| := by
          rw [show (m - r) - (m - s) = -(r - s) by ring, abs_neg]
        rw [heq1] at hl1; rw [heq2] at hl2
        calc |G' r - G' s|
            = |(f' (m + r) - f' (m + s)) - (f' (m - r) - f' (m - s))| := by dsimp [G']; ring_nf
          _ ≤ |f' (m + r) - f' (m + s)| + |f' (m - r) - f' (m - s)| := abs_sub _ _
          _ ≤ 2 * M₂ * |r - s| := by linarith
          _ ≤ (2 * M₂ + 1) * |r - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (2 * M₂ + 1) * (ε / (2 * M₂ + 1)) := mul_lt_mul_of_pos_left hsr (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      have hftc : (∫ s in (0 : ℝ)..t, G' s) = G t - G 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (fun s hs ↦ (hGderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ hGderiv s (Ioo_subset_Icc_self hs))
          (hG'cont.intervalIntegrable_of_Icc ht.1)
      have hG0 : G 0 = 0 := by simp [G]; ring
      rw [hG0, sub_zero] at hftc
      change |G t| ≤ M₂ * t ^ 2
      rw [← hftc]
      have hG'bound : ∀ s ∈ Icc (0 : ℝ) t, |G' s| ≤ 2 * M₂ * s := by
        intro s hs
        have hm1 : m + s ∈ Icc u v := ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
          by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hm2 : m - s ∈ Icc u v := ⟨by linarith [hs.1, hs.2, ht.2, hm, hh_def],
          by linarith [hs.1, hs.2, ht.2, hm, hh_def]⟩
        have hl := hlip (m + s) hm1 (m - s) hm2
        have hdiff_s : |(m + s) - (m - s)| = 2 * s := by
          rw [show (m + s) - (m - s) = 2 * s by ring, abs_of_nonneg (by linarith [hs.1])]
        rw [hdiff_s] at hl
        dsimp [G']; linarith
      have hlin_int : (∫ s in (0 : ℝ)..t, 2 * M₂ * s) = M₂ * t ^ 2 := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ M₂ * r ^ 2) (2 * M₂ * s) s := by
          intro s _
          have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s ^ 1) s := by
            simpa using hasDerivAt_pow 2 s
          convert hp.const_mul M₂ using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul continuous_id).intervalIntegrable 0 t)]
        ring
      calc |∫ s in (0 : ℝ)..t, G' s|
          ≤ ∫ s in (0 : ℝ)..t, |G' s| := intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, 2 * M₂ * s :=
            intervalIntegral.integral_mono_on ht.1 (hG'cont.abs.intervalIntegrable_of_Icc ht.1)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 t) hG'bound
        _ = M₂ * t ^ 2 := hlin_int
    have hquad_int : (∫ t in (0 : ℝ)..h, M₂ * t ^ 2) = M₂ * (v - u) ^ 3 / 24 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) h, HasDerivAt (fun r ↦ M₂ / 3 * r ^ 3) (M₂ * t ^ 2) t := by
        intro t _
        have hp : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * t ^ (3 - 1)) t := by
          simpa using hasDerivAt_pow 3 t
        convert hp.const_mul (M₂ / 3) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h), hh_def]
      ring
    calc |∫ t in (0 : ℝ)..h, (f (m + t) + f (m - t) - 2 * f m)|
        ≤ ∫ t in (0 : ℝ)..h, |f (m + t) + f (m - t) - 2 * f m| :=
          intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ t in (0 : ℝ)..h, M₂ * t ^ 2 :=
          intervalIntegral.integral_mono_on hh
            (((hplus_cont.add hminus_cont).sub
              continuousOn_const).abs.intervalIntegrable_of_Icc hh)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h) hsym
      _ = M₂ * (v - u) ^ 3 / 24 := hquad_int
  · simp

/-- Composite midpoint quadrature error bound on $[a, b]$ ($a \le b$, $N \ge 1$) for any $C^1$
function with $M_2$-Lipschitz derivative, stated on canonical `Quadrature.compositeMidpointSum`:
$|\int_a^b f(x)\,dx - M_N(f; a, b)| \le M_2 (b - a)^3 / (24 N^2)$. -/
theorem abs_integral_sub_compositeMidpointSum_le_of_deriv_lip {f f' : ℝ → ℝ} {a b M₂ : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f' x - f' y| ≤ M₂ * |x - y|) :
    |(∫ x in a..b, f x) - Quadrature.compositeMidpointSum f a b N| ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  set h := (b - a) / N
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hsplit : ∀ k : ℕ, k ≤ N →
      (∫ x in a..(a + (k : ℝ) * h), f x) =
        ∑ j ∈ Finset.range k, ∫ x in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (le_of_lt hk),
        intervalIntegral.integral_add_adjacent_intervals]
      · refine (hcont.mono ?_).intervalIntegrable_of_Icc (by nlinarith)
        intro x hx
        refine ⟨hx.1, le_trans hx.2 ?_⟩
        have : (k : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hk) hh_nn
        have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN0
        linarith
      · refine (hcont.mono ?_).intervalIntegrable_of_Icc (by push_cast; linarith)
        intro x hx
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        refine ⟨le_trans (by nlinarith) hx.1, le_trans hx.2 ?_⟩
        have : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_nn
        have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN0
        linarith
  have haN : a + (N : ℝ) * h = b := by
    dsimp [h]; rw [mul_div_cancel₀ (b - a) hN0]; ring
  have hint_sum : (∫ x in a..b, f x) =
      ∑ j ∈ Finset.range N, ∫ x in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f x := by
    rw [← haN]; exact hsplit N le_rfl
  rw [hint_sum, Quadrature.compositeMidpointSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range N,
        ((∫ x in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f x) -
          h * f (a + ((j : ℝ) + 1 / 2) * h))|
      ≤ ∑ j ∈ Finset.range N,
          |(∫ x in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f x) -
            h * f (a + ((j : ℝ) + 1 / 2) * h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, M₂ * h ^ 3 / 24 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        set u := a + (j : ℝ) * h
        set v := a + ((j + 1 : ℕ) : ℝ) * h
        have huv : u ≤ v := by dsimp [u, v]; push_cast; linarith
        have hvu : h = v - u := by dsimp [u, v]; push_cast; ring
        have hmid : a + ((j : ℝ) + 1 / 2) * h = (u + v) / 2 := by dsimp [u, v]; push_cast; ring
        have hsub : Icc u v ⊆ Icc a b := by
          intro x hx
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          refine ⟨le_trans (by dsimp [u]; nlinarith) hx.1, le_trans hx.2 ?_⟩
          have : ((j + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjlt) hh_nn
          dsimp [v]; linarith [haN]
        rw [hmid, hvu]
        exact abs_integral_sub_midpoint_le_of_deriv_lip huv
          (fun x hx ↦ hf x (hsub hx)) (fun x hx y hy ↦ hlip x (hsub hx) y (hsub hy))
    _ = (N : ℝ) * (M₂ * h ^ 3 / 24) := by simp
    _ = M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) := by
        dsimp [h]; field_simp [hN0]

/-- Discrete equispaced within-slot mean cost $\frac{1}{m}\sum_{k=0}^{m-1}
[c(\theta, \tau_k) + p^*_\Delta(\tau_k)]$ over $m$ vehicles at midpoints $\tau_k = a_i +
(k + 1/2) W_i / m$ (`eq:discrete_to_continuous`), expressed via
`Quadrature.compositeMidpointSum`. -/
@[expose] noncomputable def discreteDecisionCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (m : ℕ) (θ : ℝ) : ℝ :=
  (1 / g.slotWidth d i) *
    Quadrature.compositeMidpointSum (fun t ↦ c.cost θ t + g.toll d c t₀ t)
      (g.slotStart d t₀ i) (g.slotEnd d t₀ i) m

theorem discreteDecisionCost_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) (i : ℕ) (m : ℕ) (θ : ℝ) :
    g.discreteDecisionCost d c t₀ i m θ =
      (1 / g.slotWidth d i) *
        Quadrature.compositeMidpointSum (fun t ↦ c.cost θ t + g.toll d c t₀ t)
          (g.slotStart d t₀ i) (g.slotEnd d t₀ i) m := rfl

theorem discreteDecisionCost_eq_sum {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i : ℕ} (hw : 0 < g.slotWidth d i) {m : ℕ} (hm : 1 ≤ m)
    (θ : ℝ) :
    g.discreteDecisionCost d c t₀ i m θ =
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        (c.cost θ (g.slotStart d t₀ i + ((k : ℝ) + 1 / 2) * (g.slotWidth d i / m)) +
          g.toll d c t₀ (g.slotStart d t₀ i + ((k : ℝ) + 1 / 2) * (g.slotWidth d i / m))) := by
  rw [g.discreteDecisionCost_def d c, Quadrature.compositeMidpointSum_def, g.slotEnd_sub_slotStart]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : g.slotWidth d i ≠ 0 := ne_of_gt hw
  rw [← mul_assoc]
  have h1 : (1 / g.slotWidth d i) * (g.slotWidth d i / (m : ℝ)) = 1 / (m : ℝ) := by
    field_simp [hm0, hw0]
  rw [h1]

/-- Within-slot mean-cost quadrature bound (`lem:within_slot_mean`):
for any active slot $i < M$ on $[0, T]$ (`t₀ = 0`) containing $m \ge 1$ vehicles with $d(s_i) = m$
(so $W_\Delta(s_i) = m / \mu$ and arrival positions $\tau_k = t^-_\Delta(s_i) + (k + 1/2)/\mu$ are
$1/\mu$-spaced) and $\theta \in [0, T]$, the discrete equispaced mean differs from the continuous
mean $C_\Delta(s_i; \theta)$ by at most $\ddot{c}_{\max} / (12 \mu^2)$, across all
curvature kinks of `c` in `[-T, T]`. -/
theorem within_slot_mean_error {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i : ℕ} (hi : i < g.M) {m : ℕ} (hm : 1 ≤ m)
    (hd_eq : g.slotDemand d i = (m : ℝ)) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    |g.discreteDecisionCost d c.toScheduleCostBase 0 i m θ -
        g.decisionCost d c.toScheduleCostBase 0 i θ| ≤
      c.ddotMax / (12 * d.mu ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hw_eq : g.slotWidth d i = (m : ℝ) / d.mu := by rw [slotWidth_def, hd_eq]
  have hw_pos : 0 < g.slotWidth d i := by rw [hw_eq]; exact div_pos hm_pos d.mu_pos
  set a := g.slotStart d 0 i
  set b := g.slotEnd d 0 i
  have hab : a ≤ b := g.slotStart_le_slotEnd d 0 i
  have ha0 : 0 ≤ a := by
    simpa [a] using g.monotone_slotStart d 0 (Nat.zero_le i)
  have hbT : b ≤ T := by
    calc b = g.slotStart d 0 (i + 1) := g.slotEnd_def d 0 i
      _ ≤ g.slotStart d 0 g.M := g.monotone_slotStart d 0 (Nat.succ_le_of_lt hi)
      _ = T := by simp
  have hba : b - a = g.slotWidth d i := g.slotEnd_sub_slotStart d 0 i
  let F : ℝ → ℝ := fun t ↦ c.cost θ t + (g.eqCost d c.toScheduleCostBase 0 i -
    c.cost (g.slotCenter i) t)
  let F' : ℝ → ℝ := fun t ↦ -c.profileDeriv (θ - t) + c.profileDeriv (g.slotCenter i - t)
  have hF_congr : ∀ t ∈ Icc a b, c.cost θ t + g.toll d c.toScheduleCostBase 0 t = F t := by
    intro t ht
    rw [g.toll_eq_on_slot d c.toScheduleCostBase 0 hi ht]
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := by
    intro t _
    have hd1 := c.hasDerivAt_cost_snd θ t
    have hd2 := (c.hasDerivAt_cost_snd (g.slotCenter i) t).const_sub
      (g.eqCost d c.toScheduleCostBase 0 i)
    convert hd1.add hd2 using 1
    dsimp [F']; ring
  have hsc : g.slotCenter i ∈ Icc 0 T := g.slotCenter_mem_Icc hi
  have hmem_sub : ∀ {u v : ℝ}, u ∈ Icc 0 T → v ∈ Icc a b → u - v ∈ Icc (-T) T := by
    intro u v hu hv
    have hv0 : 0 ≤ v := le_trans ha0 hv.1
    have hvT : v ≤ T := le_trans hv.2 hbT
    exact ⟨by linarith [hu.1, hvT], by linarith [hu.2, hv0]⟩
  have hF'_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F' x - F' y| ≤ (2 * c.ddotMax) * |x - y| := by
    intro x hx y hy
    have hl1 := c.abs_profileDeriv_sub_le (hmem_sub hθ hy) (hmem_sub hθ hx)
    have hl2 := c.abs_profileDeriv_sub_le (hmem_sub hsc hy) (hmem_sub hsc hx)
    have hx1 : |(θ - x) - (θ - y)| = |x - y| := by
      rw [show (θ - x) - (θ - y) = -(x - y) by ring, abs_neg]
    have hx2 : |(g.slotCenter i - x) - (g.slotCenter i - y)| = |x - y| := by
      rw [show (g.slotCenter i - x) - (g.slotCenter i - y) = -(x - y) by ring, abs_neg]
    rw [hx1] at hl1; rw [hx2] at hl2
    calc |F' x - F' y|
        = |-(c.profileDeriv (θ - x) - c.profileDeriv (θ - y)) +
            (c.profileDeriv (g.slotCenter i - x) - c.profileDeriv (g.slotCenter i - y))| := by
            dsimp [F']; ring_nf
      _ ≤ |-(c.profileDeriv (θ - x) - c.profileDeriv (θ - y))| +
          |c.profileDeriv (g.slotCenter i - x) - c.profileDeriv (g.slotCenter i - y)| :=
          abs_add_le _ _
      _ = |c.profileDeriv (θ - x) - c.profileDeriv (θ - y)| +
          |c.profileDeriv (g.slotCenter i - x) - c.profileDeriv (g.slotCenter i - y)| := by
          rw [abs_neg]
      _ ≤ c.ddotMax * |x - y| + c.ddotMax * |x - y| := add_le_add hl1 hl2
      _ = (2 * c.ddotMax) * |x - y| := by ring
  have hquad := abs_integral_sub_compositeMidpointSum_le_of_deriv_lip (N := m) hab hm
    hF_deriv hF'_lip
  have hint_eq : (∫ t in a..b, (c.cost θ t + g.toll d c.toScheduleCostBase 0 t)) =
      ∫ t in a..b, F t :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hab] at ht; exact hF_congr t ht
  have hmid_eq : Quadrature.compositeMidpointSum
      (fun t ↦ c.cost θ t + g.toll d c.toScheduleCostBase 0 t) a b m =
      Quadrature.compositeMidpointSum F a b m :=
    Quadrature.compositeMidpointSum_congr hab hF_congr
  rw [discreteDecisionCost, g.decisionCost_of_pos d c.toScheduleCostBase 0 hw_pos,
    ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hw_pos), abs_sub_comm, hint_eq, hmid_eq]
  calc (1 / g.slotWidth d i) * |(∫ x in a..b, F x) - Quadrature.compositeMidpointSum F a b m|
      ≤ (1 / g.slotWidth d i) * ((2 * c.ddotMax) * (b - a) ^ 3 / (24 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hquad (le_of_lt (one_div_pos.mpr hw_pos))
    _ = c.ddotMax / (12 * d.mu ^ 2) := by
        rw [hba, hw_eq]
        have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hmu0 : d.mu ≠ 0 := ne_of_gt d.mu_pos
        field_simp [hm0, hmu0]
        ring

/-- Quadratic-in-$\Delta$ form of `lem:within_slot_mean` (`eq:discrete_to_continuous`,
`paper.tex:2518-2522`): when slot $i$ on $[0, T]$ (`t₀ = 0`) contains $m \ge 1$ vehicles
($1 \le d(s_i) = m \le \nu^{\mathrm{peak}}\Delta$) and $\theta \in [0, T]$,
$|C^{\mathrm{disc}}_\Delta(s_i; \theta) - C_\Delta(s_i; \theta)| \le
\frac{1}{12}\ddot{c}_{\max} (\nu^{\mathrm{peak}}/\mu)^2 \Delta^2$. -/
theorem within_slot_mean_error_delta_sq {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleDelayCost T) {i : ℕ} (hi : i < g.M) {m : ℕ} (hm : 1 ≤ m)
    (hd_eq : g.slotDemand d i = (m : ℝ)) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    |g.discreteDecisionCost d c.toScheduleCostBase 0 i m θ -
        g.decisionCost d c.toScheduleCostBase 0 i θ| ≤
      (c.ddotMax / 12) * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 := by
  have herr := g.within_slot_mean_error d c hi hm hd_eq hθ
  have h1_le : (1 : ℝ) ≤ d.peakRate * g.delta := by
    calc (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      _ = g.slotDemand d i := hd_eq.symm
      _ ≤ d.peakRate * g.delta := g.slotDemand_le_peakRate_mul_delta d i
  have hsq : (1 : ℝ) ≤ (d.peakRate * g.delta) ^ 2 := by nlinarith
  have hcoeff_nn : 0 ≤ c.ddotMax / (12 * d.mu ^ 2) :=
    div_nonneg (le_of_lt (c.ddotMax_pos g.T_pos)) (mul_nonneg (by norm_num) (sq_nonneg d.mu))
  calc |g.discreteDecisionCost d c.toScheduleCostBase 0 i m θ -
        g.decisionCost d c.toScheduleCostBase 0 i θ|
      ≤ c.ddotMax / (12 * d.mu ^ 2) := herr
    _ = (c.ddotMax / (12 * d.mu ^ 2)) * 1 := (mul_one _).symm
    _ ≤ (c.ddotMax / (12 * d.mu ^ 2)) * (d.peakRate * g.delta) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoeff_nn
    _ = (c.ddotMax / 12) * (d.peakRate / d.mu) ^ 2 * g.delta ^ 2 := by
        have hmu0 : d.mu ≠ 0 := ne_of_gt d.mu_pos
        field_simp [hmu0]

end SlotGrid

end

end Papers.arxiv_2606_17400
