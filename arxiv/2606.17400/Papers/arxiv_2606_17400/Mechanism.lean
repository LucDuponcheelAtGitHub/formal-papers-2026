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

public import Papers.arxiv_2606_17400.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slot-Based DSO Mechanism, KKT Duality, and Sorting Property

This module formalizes Section 3.1--3.3 of `arXiv:2606.17400v1`:
- $\Delta$-coarsening (`SlotGrid`) partitioning $[0, T]$ into $M \ge 1$ equal slots of width
  $\Delta = T / M$, with midpoints $s_i = (i + 1/2)\Delta$ and nearest-slot rounding map
  `SlotGrid.roundIdx` / `SlotGrid.roundSlot` satisfying $|\theta - r_\Delta(\theta)| \le \Delta/2$.
- Truthful deterministic slot demands $d(s_i)$, assignment interval widths $W_\Delta(s_i) =
  d(s_i)/\mu$, contiguous interval endpoints $[t^-_\Delta(s_i), t^+_\Delta(s_i)]$, recursive
  equilibrium generalized costs $\lambda^*_\Delta(s_i)$ (`eqCost`), and managed lane toll
  $p^*_\Delta(t)$ (`toll`), including global continuity of `toll`.
- The $[\Delta\text{-DSO}]$ linear program (`IsFeasibleFlow`, `dsoObjective`, `sortedFlow`),
  Karush--Kuhn--Tucker optimality (`kkt_flow_ge`, `kkt_flow_gt_of_strictConvex`), global optimality
  of `sortedFlow` (`sortedFlow_isOptimal`), and the sorting property (`lem:FIFW`,
  `pointwise_swap_improves`, `optimal_flow_sorted_ae`).

## Main declarations

- `SlotGrid`: uniform partition of $[0, T]$ into $M$ slots of width $\Delta = T / M$.
- `SlotGrid.roundIdx`, `SlotGrid.roundSlot`, `SlotGrid.abs_sub_roundSlot_le`: nearest-slot
  rounding map and $\Delta/2$ coarsening bound.
- `SlotGrid.slotDemand`, `SlotGrid.slotWidth`, `SlotGrid.slotStart`, `SlotGrid.slotEnd`:
  deterministic truthful slot demand, interval width $W_\Delta(s_i) = d(s_i)/\mu$, and contiguous
  assignment endpoints.
- `SlotGrid.eqCost`, `SlotGrid.toll`, `SlotGrid.continuous_toll`: recursive KKT equilibrium slot
  costs and continuous managed lane toll.
- `SlotGrid.IsFeasibleFlow`, `SlotGrid.dsoObjective`, `SlotGrid.sortedFlow`: $\Delta$-DSO
  feasibility, objective, and analytical sorted flow.
- `SlotGrid.kkt_flow_ge`, `SlotGrid.sortedFlow_isOptimal`, `SlotGrid.optimal_flow_sorted_ae`:
  KKT optimality and sorting theorem (`lem:FIFW`).

## Source correspondence

- `arXiv:2606.17400v1`, Section 3.1--3.3 (`dfn:coarsening`, `eq:rounding`, `eq:demand`,
  `eq:DSO_obj`--`eq:DSO_nonneg`, `eq:KKT_flow`--`eq:toll_expression`, `lem:FIFW`,
  `eq:flow_analytical`, `eq:lambda_init`, `eq:lambda_recursion`) and Appendix B.1
  (`app:proof_FIFW`).

## Formalization Notes

- In `lem:FIFW` (`paper.tex:952-960`, `2408-2429`), strict sorting is stated under weak convexity
  `(C1)--(C2)` alone; for linear/constant profiles reassignment gives zero objective change, and
  for Lebesgue-integrable flows single-point violations have measure zero. We prove the exact
  pointwise submodular swap inequality under `(C1)--(C2)` (`pointwise_swap_improves`), global KKT
  optimality of `sortedFlow` under `(C1)--(C2)` (`sortedFlow_isOptimal`), and almost-everywhere
  uniqueness/sorting of optimal flows under strict convexity (`optimal_flow_sorted_ae`). See
  `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter
open scoped BigOperators

public section

/-- Uniform $\Delta$-coarsening of the assignment window $[0, T]$ into $M \ge 1$ equally spaced
slots of width $\Delta = T / M$. -/
structure SlotGrid (T : ℝ) where
  /-- Number of time slots $M \ge 1$. -/
  M : ℕ
  /-- Positivity of the number of slots. -/
  M_pos : 0 < M
  /-- Positivity of the assignment window length $T > 0$. -/
  T_pos : 0 < T

namespace SlotGrid

/-- Slot width (coarsening parameter) $\Delta = T / M$. -/
@[expose] noncomputable def delta {T : ℝ} (g : SlotGrid T) : ℝ := T / g.M

theorem delta_def {T : ℝ} (g : SlotGrid T) : g.delta = T / g.M := rfl

theorem M_ne_zero {T : ℝ} (g : SlotGrid T) : (g.M : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp g.M_pos)

theorem delta_pos {T : ℝ} (g : SlotGrid T) : 0 < g.delta :=
  div_pos g.T_pos (Nat.cast_pos.mpr g.M_pos)

@[simp]
theorem M_mul_delta {T : ℝ} (g : SlotGrid T) : (g.M : ℝ) * g.delta = T :=
  mul_div_cancel₀ T g.M_ne_zero

@[simp]
theorem delta_mul_M {T : ℝ} (g : SlotGrid T) : g.delta * (g.M : ℝ) = T := by
  rw [mul_comm, g.M_mul_delta]

/-- Left boundary $i \Delta$ of the $i$-th slot interval. -/
@[expose] noncomputable def slotLeft {T : ℝ} (g : SlotGrid T) (i : ℕ) : ℝ := (i : ℝ) * g.delta

/-- Right boundary $(i + 1) \Delta$ of the $i$-th slot interval. -/
@[expose]
noncomputable def slotRight {T : ℝ} (g : SlotGrid T) (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) * g.delta

/-- Representative midpoint $s_i = (i + 1/2)\Delta$ of slot $i$. -/
@[expose] noncomputable def slotCenter {T : ℝ} (g : SlotGrid T) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1 / 2) * g.delta

theorem slotLeft_def {T : ℝ} (g : SlotGrid T) (i : ℕ) : g.slotLeft i = (i : ℝ) * g.delta := rfl

theorem slotRight_def {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotRight i = ((i + 1 : ℕ) : ℝ) * g.delta := rfl

theorem slotCenter_def {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotCenter i = ((i : ℝ) + 1 / 2) * g.delta := rfl

@[simp]
theorem slotLeft_zero {T : ℝ} (g : SlotGrid T) : g.slotLeft 0 = 0 := by
  rw [g.slotLeft_def]; simp

@[simp]
theorem slotLeft_M {T : ℝ} (g : SlotGrid T) : g.slotLeft g.M = T := g.M_mul_delta

@[simp]
theorem slotRight_eq_slotLeft_succ {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotRight i = g.slotLeft (i + 1) := rfl

theorem slotLeft_eq_slotCenter_sub {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotLeft i = g.slotCenter i - g.delta / 2 := by
  rw [g.slotLeft_def, g.slotCenter_def]; ring

theorem slotRight_eq_slotCenter_add {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotRight i = g.slotCenter i + g.delta / 2 := by
  rw [g.slotRight_def, g.slotCenter_def]; push_cast; ring

theorem slotCenter_succ {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotCenter (i + 1) = g.slotCenter i + g.delta := by
  rw [g.slotCenter_def, g.slotCenter_def]; push_cast; ring

theorem slotCenter_sub_slotCenter {T : ℝ} (g : SlotGrid T) (i j : ℕ) :
    g.slotCenter i - g.slotCenter j = ((i : ℝ) - (j : ℝ)) * g.delta := by
  rw [g.slotCenter_def, g.slotCenter_def]; ring

theorem strictMono_slotCenter {T : ℝ} (g : SlotGrid T) : StrictMono g.slotCenter := by
  intro i j hij
  rw [← sub_pos, g.slotCenter_sub_slotCenter]
  exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hij)) g.delta_pos

theorem slotCenter_mem_Icc {T : ℝ} (g : SlotGrid T) {i : ℕ} (hi : i < g.M) :
    g.slotCenter i ∈ Icc 0 T := by
  have hle : (i : ℝ) + 1 / 2 ≤ g.M := by
    have : (i : ℝ) + 1 ≤ g.M := by exact_mod_cast Nat.succ_le_of_lt hi
    linarith
  refine ⟨mul_nonneg (by positivity) (le_of_lt g.delta_pos), ?_⟩
  calc ((i : ℝ) + 1 / 2) * g.delta ≤ (g.M : ℝ) * g.delta :=
        mul_le_mul_of_nonneg_right hle (le_of_lt g.delta_pos)
    _ = T := g.M_mul_delta

/-- Finite menu $\mathcal{S}_\Delta = \{s_0, \dots, s_{M-1}\}$ of admissible slot reports. -/
noncomputable def slotMenu {T : ℝ} (g : SlotGrid T) : Finset ℝ :=
  (Finset.range g.M).image g.slotCenter

/-- Nearest-slot index `roundIdx g θ ∈ Fin g.M`, clamping `⌊θ / Δ⌋` to `{0, …, M - 1}` (breaking
midpoint ties to the upper slot on `[0, T)` and clamping `θ = T` to `M - 1`). -/
noncomputable def roundIdx {T : ℝ} (g : SlotGrid T) (θ : ℝ) : Fin g.M :=
  ⟨min (g.M - 1) (Int.toNat ⌊θ / g.delta⌋),
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt g.M_pos zero_lt_one)⟩

/-- Nearest-slot rounding map $r_\Delta(\theta) \in \mathcal{S}_\Delta$. -/
@[expose] noncomputable def roundSlot {T : ℝ} (g : SlotGrid T) (θ : ℝ) : ℝ :=
  g.slotCenter (g.roundIdx θ).1

theorem roundSlot_def {T : ℝ} (g : SlotGrid T) (θ : ℝ) :
    g.roundSlot θ = g.slotCenter (g.roundIdx θ).1 := rfl

theorem roundSlot_mem_slotMenu {T : ℝ} (g : SlotGrid T) (θ : ℝ) :
    g.roundSlot θ ∈ g.slotMenu :=
  Finset.mem_image.mpr ⟨(g.roundIdx θ).1, Finset.mem_range.mpr (g.roundIdx θ).2, rfl⟩

theorem roundIdx_of_mem_slot {T : ℝ} (g : SlotGrid T) {i : ℕ} (hi : i < g.M) {θ : ℝ}
    (hθ : θ ∈ Ico (g.slotLeft i) (g.slotRight i)) :
    (g.roundIdx θ).1 = i := by
  have hd : 0 < g.delta := g.delta_pos
  have h1 : (i : ℝ) ≤ θ / g.delta := (le_div_iff₀ hd).mpr hθ.1
  have h2 : θ / g.delta < ((i + 1 : ℕ) : ℝ) := (div_lt_iff₀ hd).mpr hθ.2
  have hfl : ⌊θ / g.delta⌋ = (i : ℤ) := by
    refine Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, ?_⟩
    exact_mod_cast h2
  simp only [roundIdx, hfl, Int.toNat_natCast]
  exact Nat.min_eq_right (Nat.le_sub_one_of_lt hi)

@[simp]
theorem roundIdx_slotCenter {T : ℝ} (g : SlotGrid T) {i : ℕ} (hi : i < g.M) :
    (g.roundIdx (g.slotCenter i)).1 = i := by
  refine g.roundIdx_of_mem_slot hi ⟨?_, ?_⟩
  · rw [g.slotLeft_eq_slotCenter_sub]; linarith [g.delta_pos]
  · rw [g.slotRight_eq_slotCenter_add]; linarith [g.delta_pos]

@[simp]
theorem roundSlot_slotCenter {T : ℝ} (g : SlotGrid T) {i : ℕ} (hi : i < g.M) :
    g.roundSlot (g.slotCenter i) = g.slotCenter i := by
  simp [roundSlot, g.roundIdx_slotCenter hi]

theorem monotone_roundIdx {T : ℝ} (g : SlotGrid T) :
    Monotone (fun θ ↦ (g.roundIdx θ).1) := by
  intro x y hxy
  simp only [roundIdx]
  exact min_le_min_left (g.M - 1) (Int.toNat_le_toNat
    (Int.floor_mono (div_le_div_of_nonneg_right hxy (le_of_lt g.delta_pos))))

theorem monotone_roundSlot {T : ℝ} (g : SlotGrid T) : Monotone g.roundSlot :=
  fun _ _ hxy ↦ g.strictMono_slotCenter.monotone (g.monotone_roundIdx hxy)

/-- Coarsening error bound $|\theta - r_\Delta(\theta)| \le \Delta / 2$ for every $\theta \in
[0, T]$. -/
theorem abs_sub_roundSlot_le {T : ℝ} (g : SlotGrid T) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    |θ - g.roundSlot θ| ≤ g.delta / 2 := by
  have hd : 0 < g.delta := g.delta_pos
  by_cases hlt : θ < T
  · have hq_nonneg : 0 ≤ θ / g.delta := div_nonneg hθ.1 (le_of_lt hd)
    have hq_lt : θ / g.delta < g.M := (div_lt_iff₀ hd).mpr (by simpa [g.M_mul_delta] using hlt)
    set k := Int.toNat ⌊θ / g.delta⌋
    have hfl_nonneg : 0 ≤ ⌊θ / g.delta⌋ := Int.floor_nonneg.mpr hq_nonneg
    have hk_cast : (k : ℤ) = ⌊θ / g.delta⌋ := Int.toNat_of_nonneg hfl_nonneg
    have hk_lt : k < g.M := by
      have : (k : ℝ) ≤ θ / g.delta := by
        calc (k : ℝ) = (⌊θ / g.delta⌋ : ℝ) := by exact_mod_cast hk_cast
          _ ≤ θ / g.delta := Int.floor_le _
      have : (k : ℝ) < g.M := lt_of_le_of_lt this hq_lt
      exact_mod_cast this
    have hmem : θ ∈ Ico (g.slotLeft k) (g.slotRight k) := by
      refine ⟨?_, ?_⟩
      · rw [slotLeft, ← le_div_iff₀ hd]
        calc (k : ℝ) = (⌊θ / g.delta⌋ : ℝ) := by exact_mod_cast hk_cast
          _ ≤ θ / g.delta := Int.floor_le _
      · rw [slotRight, ← div_lt_iff₀ hd]
        calc θ / g.delta < (⌊θ / g.delta⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          _ = ((k + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast congrArg (· + 1) hk_cast.symm
    have hidx : (g.roundIdx θ).1 = k := g.roundIdx_of_mem_slot hk_lt hmem
    rw [roundSlot, hidx, abs_le]
    rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · have hθT : θ = T := le_antisymm hθ.2 (not_lt.mp hlt)
    rw [hθT]
    have hTd : T / g.delta = (g.M : ℝ) := (div_eq_iff (ne_of_gt hd)).mpr g.M_mul_delta.symm
    have hfl : ⌊T / g.delta⌋ = (g.M : ℤ) := by
      rw [hTd]
      exact Int.floor_natCast g.M
    have hidx : (g.roundIdx T).1 = g.M - 1 := by
      simp only [roundIdx, hfl, Int.toNat_natCast]
      exact Nat.min_eq_left (Nat.sub_le g.M 1)
    rw [roundSlot, hidx, slotCenter]
    have hM1 : ((g.M - 1 : ℕ) : ℝ) = (g.M : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt g.M_pos))
    have hMd := g.M_mul_delta
    rw [hM1, abs_le]
    constructor <;> nlinarith [hd, hMd]

/-- `roundSlot` minimizes distance to $\theta$ over all slots in $\mathcal{S}_\Delta$. -/
theorem abs_sub_roundSlot_le_slotCenter {T : ℝ} (g : SlotGrid T) {θ : ℝ} (hθ : θ ∈ Icc 0 T)
    {j : ℕ} (hj : j < g.M) :
    |θ - g.roundSlot θ| ≤ |θ - g.slotCenter j| := by
  have h1 : |θ - g.roundSlot θ| ≤ g.delta / 2 := g.abs_sub_roundSlot_le hθ
  set i := (g.roundIdx θ).1
  by_cases hij : j = i
  · subst hij; exact le_rfl
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hji : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hsc : g.slotCenter j + g.delta ≤ g.roundSlot θ := by
        rw [roundSlot, slotCenter, slotCenter]
        nlinarith [g.delta_pos]
      have hθge : g.roundSlot θ - g.delta / 2 ≤ θ := by
        have := (abs_le.mp h1).1; linarith
      have : g.delta / 2 ≤ θ - g.slotCenter j := by linarith
      exact le_trans h1 (le_trans this (le_abs_self _))
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hsc : g.roundSlot θ + g.delta ≤ g.slotCenter j := by
        rw [roundSlot, slotCenter, slotCenter]
        nlinarith [g.delta_pos]
      have hθle : θ ≤ g.roundSlot θ + g.delta / 2 := by
        have := (abs_le.mp h1).2; linarith
      have : g.delta / 2 ≤ g.slotCenter j - θ := by linarith
      rw [abs_sub_comm θ (g.slotCenter j)]
      exact le_trans h1 (le_trans this (le_abs_self _))

/-! ### Truthful Slot Demand, Assignment Intervals, Equilibrium Cost, and Toll -/

/-- Truthful deterministic slot demand
$d(s_i) = \int_{i\Delta}^{(i+1)\Delta} \nu(\theta)\,d\theta$. -/
@[expose] noncomputable def slotDemand {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) : ℝ :=
  ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ

/-- Assignment interval width $W_\Delta(s_i) = d(s_i) / \mu$. -/
@[expose] noncomputable def slotWidth {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) : ℝ :=
  g.slotDemand d i / d.mu

/-- Cumulative assignment width $\sum_{k < i} W_\Delta(s_k) = F(i\Delta)$ before slot $i$. -/
noncomputable def cumSlotWidth {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, g.slotWidth d k

/-- Start time $t^-_\Delta(s_i) = t_0 + \sum_{k < i} W_\Delta(s_k)$ of slot $i$'s assignment
interval for active-period start time $t_0$. -/
@[expose]
noncomputable def slotStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) : ℝ :=
  t₀ + g.cumSlotWidth d i

/-- End time $t^+_\Delta(s_i) = t^-_\Delta(s_i) + W_\Delta(s_i)$ of slot $i$'s assignment
interval. -/
@[expose]
noncomputable def slotEnd {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) : ℝ :=
  g.slotStart d t₀ (i + 1)

/-- Centroid $\bar{\tau}_i = (t^-_\Delta(s_i) + t^+_\Delta(s_i)) / 2$ of slot $i$'s assignment
interval. -/
@[expose]
noncomputable def slotCentroid {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ)
    (i : ℕ) : ℝ :=
  (g.slotStart d t₀ i + g.slotEnd d t₀ i) / 2

theorem slotCentroid_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ)
    (i : ℕ) :
    g.slotCentroid d t₀ i = (g.slotStart d t₀ i + g.slotEnd d t₀ i) / 2 := rfl

theorem slotDemand_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.slotDemand d i = ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ := rfl

theorem slotWidth_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.slotWidth d i = g.slotDemand d i / d.mu := rfl

theorem slotStart_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotStart d t₀ i = t₀ + g.cumSlotWidth d i := rfl

theorem slotEnd_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotEnd d t₀ i = g.slotStart d t₀ (i + 1) := rfl

theorem slotLeft_le_slotRight {T : ℝ} (g : SlotGrid T) (i : ℕ) :
    g.slotLeft i ≤ g.slotRight i := by
  rw [g.slotLeft_eq_slotCenter_sub, g.slotRight_eq_slotCenter_add]
  linarith [g.delta_pos]

theorem slotDemand_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    0 ≤ g.slotDemand d i :=
  intervalIntegral.integral_nonneg (g.slotLeft_le_slotRight i) (fun θ _ ↦ d.nu_nonneg θ)

theorem slotWidth_nonneg {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    0 ≤ g.slotWidth d i :=
  div_nonneg (g.slotDemand_nonneg d i) (le_of_lt d.mu_pos)

theorem slotDemand_le_peakRate_mul_delta {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.slotDemand d i ≤ d.peakRate * g.delta := by
  calc ∫ θ in g.slotLeft i..g.slotRight i, d.nu θ
      ≤ ∫ _θ in g.slotLeft i..g.slotRight i, d.peakRate :=
        intervalIntegral.integral_mono_on (g.slotLeft_le_slotRight i)
          (d.intervalIntegrable_nu _ _) intervalIntegrable_const (fun θ _ ↦ d.nu_le_peakRate θ)
    _ = d.peakRate * g.delta := by
        rw [intervalIntegral.integral_const, smul_eq_mul, g.slotLeft_eq_slotCenter_sub,
          g.slotRight_eq_slotCenter_add]
        ring

theorem slotWidth_le_peakRatio_mul_delta {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.slotWidth d i ≤ (d.peakRate / d.mu) * g.delta := by
  rw [slotWidth, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (g.slotDemand_le_peakRate_mul_delta d i) (le_of_lt d.mu_pos)

theorem slotWidth_eq_cumArrivalOffset_sub {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (i : ℕ) :
    g.slotWidth d i =
      d.cumArrivalOffset (g.slotLeft (i + 1)) - d.cumArrivalOffset (g.slotLeft i) := by
  rw [d.cumArrivalOffset_sub, slotWidth, slotDemand, g.slotRight_eq_slotLeft_succ]
  ring

@[simp]
theorem cumSlotWidth_eq_cumArrivalOffset {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (i : ℕ) :
    g.cumSlotWidth d i = d.cumArrivalOffset (g.slotLeft i) := by
  induction i with
  | zero => simp [cumSlotWidth]
  | succ i ih =>
    rw [cumSlotWidth, Finset.sum_range_succ, ← cumSlotWidth, ih,
      g.slotWidth_eq_cumArrivalOffset_sub d]
    ring

theorem cumSlotWidth_M {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) :
    g.cumSlotWidth d g.M = T := by
  rw [g.cumSlotWidth_eq_cumArrivalOffset, g.slotLeft_M, d.cumArrivalOffset_T]

theorem sum_slotDemand {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) :
    (∑ i ∈ Finset.range g.M, g.slotDemand d i) = d.mu * T := by
  have h := g.cumSlotWidth_M d
  simp only [cumSlotWidth, slotWidth, ← Finset.sum_div] at h
  rw [mul_comm]
  exact (div_eq_iff (ne_of_gt d.mu_pos)).mp h

@[simp]
theorem slotStart_zero {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) :
    g.slotStart d t₀ 0 = t₀ := by
  rw [g.slotStart_def d, cumSlotWidth, Finset.sum_range_zero, add_zero]

@[simp]
theorem slotStart_M {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) :
    g.slotStart d t₀ g.M = t₀ + T := by
  rw [g.slotStart_def d, g.cumSlotWidth_M d]

theorem slotEnd_sub_slotStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotEnd d t₀ i - g.slotStart d t₀ i = g.slotWidth d i := by
  rw [g.slotEnd_def d, g.slotStart_def d, g.slotStart_def d, cumSlotWidth, Finset.sum_range_succ,
    ← cumSlotWidth]
  ring

theorem slotEnd_eq_slotStart_add {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotEnd d t₀ i = g.slotStart d t₀ i + g.slotWidth d i := by
  linarith [g.slotEnd_sub_slotStart d t₀ i]

theorem slotStart_le_slotEnd {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) (i : ℕ) :
    g.slotStart d t₀ i ≤ g.slotEnd d t₀ i := by
  rw [g.slotEnd_eq_slotStart_add]; linarith [g.slotWidth_nonneg d i]

theorem monotone_slotStart {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) :
    Monotone (g.slotStart d t₀) := by
  intro i j hij
  simp only [slotStart, g.cumSlotWidth_eq_cumArrivalOffset]
  have hle : g.slotLeft i ≤ g.slotLeft j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (le_of_lt g.delta_pos)
  linarith [d.monotone_cumArrivalOffset hle]

/-- Recursive equilibrium generalized cost $\lambda^*_\Delta(s_i)$ (`eq:lambda_init`,
`eq:lambda_recursion`):
$\lambda^*_\Delta(s_0) = c(s_0, t^-_\Delta(s_0))$ and
$\lambda^*_\Delta(s_{i+1}) = \lambda^*_\Delta(s_i) - c(s_i, t^+_\Delta(s_i)) +
c(s_{i+1}, t^-_\Delta(s_{i+1}))$. -/
@[expose]
noncomputable def eqCost {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) : ℕ → ℝ
  | 0 => c.cost (g.slotCenter 0) (g.slotStart d t₀ 0)
  | i + 1 =>
      g.eqCost d c t₀ i - c.cost (g.slotCenter i) (g.slotEnd d t₀ i) +
        c.cost (g.slotCenter (i + 1)) (g.slotStart d t₀ (i + 1))

@[simp]
theorem eqCost_zero {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) :
    g.eqCost d c t₀ 0 = c.cost (g.slotCenter 0) t₀ := by
  change c.cost (g.slotCenter 0) (g.slotStart d t₀ 0) = _
  rw [g.slotStart_zero d t₀]

theorem eqCost_succ {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) (i : ℕ) :
    g.eqCost d c t₀ (i + 1) =
      g.eqCost d c t₀ i - c.cost (g.slotCenter i) (g.slotEnd d t₀ i) +
        c.cost (g.slotCenter (i + 1)) (g.slotStart d t₀ (i + 1)) := rfl

theorem eqCost_sub_succ {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) (i : ℕ) :
    g.eqCost d c t₀ (i + 1) - g.eqCost d c t₀ i =
      c.cost (g.slotCenter (i + 1)) (g.slotEnd d t₀ i) -
        c.cost (g.slotCenter i) (g.slotEnd d t₀ i) := by
  rw [g.eqCost_succ d c, g.slotEnd_def]; ring

/-- Slot assignment map $\sigma(t) \in \{0, \dots, M-1\}$ selecting a slot whose assignment
interval contains $t \in [t_0, t_0 + T]$. -/
noncomputable def activeSlotIdx {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ t : ℝ) : ℕ :=
  if h : ∃ i < g.M, t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i) then Nat.find h else 0

theorem exists_slot_of_mem_active {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) {t₀ t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + T)) :
    ∃ i < g.M, t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i) := by
  by_contra hno
  push Not at hno
  have hgt : ∀ i ≤ g.M, g.slotStart d t₀ i < t := by
    intro i hi
    induction i with
    | zero =>
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exfalso
        exact hno 0 g.M_pos ⟨by simp, by simpa using g.slotStart_le_slotEnd d t₀ 0⟩
      · simpa using hlt
    | succ i ih =>
      have hi_lt : i < g.M := Nat.lt_of_succ_le hi
      have hleft : g.slotStart d t₀ i ≤ t := le_of_lt (ih (le_of_lt hi_lt))
      by_contra hle
      push Not at hle
      exact hno i hi_lt ⟨hleft, hle⟩
  have := hgt g.M le_rfl
  rw [g.slotStart_M] at this
  linarith [ht.2]

theorem activeSlotIdx_spec {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) {t₀ t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + T)) :
    g.activeSlotIdx d t₀ t < g.M ∧
      t ∈ Icc (g.slotStart d t₀ (g.activeSlotIdx d t₀ t))
        (g.slotEnd d t₀ (g.activeSlotIdx d t₀ t)) := by
  have hex := g.exists_slot_of_mem_active d ht
  simp only [activeSlotIdx, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Time-dependent managed lane toll $p^*_\Delta(t)$ (`eq:toll_expression`): equal to
$\lambda^*_\Delta(s_{\sigma(t)}) - c(s_{\sigma(t)}, t)$ on the active window $[t_0, t_0 + T]$,
and extended continuously outside (vanishing at $t = t_0$). -/
@[expose]
noncomputable def toll {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ t : ℝ) : ℝ :=
  if t < t₀ then 0
  else if t ≤ t₀ + T then
    let i := g.activeSlotIdx d t₀ t
    g.eqCost d c t₀ i - c.cost (g.slotCenter i) t
  else
    g.eqCost d c t₀ (g.M - 1) - c.cost (g.slotCenter (g.M - 1)) (t₀ + T)

theorem toll_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ t : ℝ) :
    g.toll d c t₀ t =
      if t < t₀ then 0
      else if t ≤ t₀ + T then
        g.eqCost d c t₀ (g.activeSlotIdx d t₀ t) -
          c.cost (g.slotCenter (g.activeSlotIdx d t₀ t)) t
      else
        g.eqCost d c t₀ (g.M - 1) - c.cost (g.slotCenter (g.M - 1)) (t₀ + T) := rfl

/-- Boundary consistency: if $t$ lies in both slot $i$ and slot $j$'s closed assignment
intervals, then $\lambda^*_\Delta(s_i) - c(s_i, t) = \lambda^*_\Delta(s_j) - c(s_j, t)$, even
when intermediate slots have zero demand ($W_\Delta = 0$). -/
theorem eqCost_sub_cost_congr {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {i j : ℕ} {t : ℝ}
    (hi : t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i))
    (hj : t ∈ Icc (g.slotStart d t₀ j) (g.slotEnd d t₀ j)) :
    g.eqCost d c t₀ i - c.cost (g.slotCenter i) t =
      g.eqCost d c t₀ j - c.cost (g.slotCenter j) t := by
  have step : ∀ a n : ℕ,
      t ∈ Icc (g.slotStart d t₀ a) (g.slotEnd d t₀ a) →
      t ∈ Icc (g.slotStart d t₀ (a + n)) (g.slotEnd d t₀ (a + n)) →
      g.eqCost d c t₀ a - c.cost (g.slotCenter a) t =
        g.eqCost d c t₀ (a + n) - c.cost (g.slotCenter (a + n)) t := by
    intro a n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro ha han
      rw [← Nat.add_assoc] at han ⊢
      have hmid1 : g.slotEnd d t₀ (a + n) ≤ t := han.1
      have hle_end : g.slotEnd d t₀ a ≤ g.slotEnd d t₀ (a + n) :=
        g.monotone_slotStart d t₀ (by omega)
      have ht_eq : t = g.slotEnd d t₀ (a + n) :=
        le_antisymm (le_trans ha.2 hle_end) hmid1
      have hmem_an : t ∈ Icc (g.slotStart d t₀ (a + n)) (g.slotEnd d t₀ (a + n)) := by
        rw [ht_eq]
        exact ⟨g.slotStart_le_slotEnd d t₀ (a + n), le_rfl⟩
      rw [ih ha hmem_an, ht_eq, g.eqCost_succ, g.slotEnd_def]
      ring
  rcases le_total i j with hij | hji
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact step i n hi hj
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hji
    exact (step j n hj hi).symm

/-- Exact toll expression on any slot's assignment interval (`eq:KKT_flow`,
`eq:toll_expression`): $p^*_\Delta(t) = \lambda^*_\Delta(s_i) - c(s_i, t)$ for all
$t \in [t^-_\Delta(s_i), t^+_\Delta(s_i)]$. -/
theorem toll_eq_on_slot {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) {i : ℕ} (hi : i < g.M) {t : ℝ}
    (ht : t ∈ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i)) :
    g.toll d c t₀ t = g.eqCost d c t₀ i - c.cost (g.slotCenter i) t := by
  have ht0 : t₀ ≤ t := le_trans (by simpa using g.monotone_slotStart d t₀ (Nat.zero_le i)) ht.1
  have hend_le : g.slotEnd d t₀ i ≤ t₀ + T := by
    rw [g.slotEnd_def, ← g.slotStart_M d t₀]
    exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt hi)
  have htT : t ≤ t₀ + T := le_trans ht.2 hend_le
  have hnotlt : ¬ t < t₀ := not_lt.mpr ht0
  simp only [toll, hnotlt, htT, ↓reduceIte]
  have hspec := g.activeSlotIdx_spec d ⟨ht0, htT⟩
  exact g.eqCost_sub_cost_congr d c t₀ hspec.2 ht

@[simp]
theorem toll_start {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) :
    g.toll d c t₀ t₀ = 0 := by
  have hmem : t₀ ∈ Icc (g.slotStart d t₀ 0) (g.slotEnd d t₀ 0) :=
    ⟨by simp, by simpa using g.slotStart_le_slotEnd d t₀ 0⟩
  rw [g.toll_eq_on_slot d c t₀ g.M_pos hmem, g.eqCost_zero, sub_self]

/-- Continuity of the managed lane toll $p^*_\Delta(t)$ on $\mathbb{R}$. -/
theorem continuous_toll {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    Continuous (g.toll d c t₀) := by
  have hpref : ∀ n : ℕ, n ≤ g.M →
      ContinuousOn (g.toll d c t₀) (Icc t₀ (g.slotStart d t₀ n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [g.slotStart_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ n ih =>
      intro hn
      have hn_lt : n < g.M := Nat.lt_of_succ_le hn
      have hU : Icc t₀ (g.slotStart d t₀ (n + 1)) =
          Icc t₀ (g.slotStart d t₀ n) ∪ Icc (g.slotStart d t₀ n) (g.slotEnd d t₀ n) := by
        ext t
        simp only [mem_union, mem_Icc, slotEnd_def]
        have h0 : t₀ ≤ g.slotStart d t₀ n := by
          simpa using g.monotone_slotStart d t₀ (Nat.zero_le n)
        have h1 : g.slotStart d t₀ n ≤ g.slotStart d t₀ (n + 1) :=
          g.slotStart_le_slotEnd d t₀ n
        constructor
        · intro ht
          rcases le_total t (g.slotStart d t₀ n) with hle | hge
          · exact Or.inl ⟨ht.1, hle⟩
          · exact Or.inr ⟨hge, ht.2⟩
        · rintro (ht | ht)
          · exact ⟨ht.1, le_trans ht.2 h1⟩
          · exact ⟨le_trans h0 ht.1, ht.2⟩
      rw [hU, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      refine ⟨ih (le_of_lt hn_lt), ?_⟩
      have hcongr : EqOn (g.toll d c t₀)
          (fun t ↦ g.eqCost d c t₀ n - c.cost (g.slotCenter n) t)
          (Icc (g.slotStart d t₀ n) (g.slotEnd d t₀ n)) :=
        fun t ht ↦ g.toll_eq_on_slot d c t₀ hn_lt ht
      exact (continuous_const.sub (c.continuous_cost_snd _)).continuousOn.congr hcongr
  have hmid : ContinuousOn (g.toll d c t₀) (Icc t₀ (t₀ + T)) := by
    simpa [g.slotStart_M] using hpref g.M le_rfl
  have hleft : ContinuousOn (g.toll d c t₀) (Iic t₀) := by
    have hcongr : EqOn (g.toll d c t₀) (fun _ ↦ (0 : ℝ)) (Iic t₀) := by
      intro t ht
      rcases eq_or_lt_of_le ht with h_eq | hlt
      · rw [h_eq]; exact g.toll_start d c t₀
      · simp [toll, hlt]
    exact continuousOn_const.congr hcongr
  have hright : ContinuousOn (g.toll d c t₀) (Ici (t₀ + T)) := by
    set val := g.eqCost d c t₀ (g.M - 1) - c.cost (g.slotCenter (g.M - 1)) (t₀ + T)
    have hcongr : EqOn (g.toll d c t₀) (fun _ ↦ val) (Ici (t₀ + T)) := by
      intro t ht
      rcases eq_or_lt_of_le ht with h_eq | hgt
      · rw [← h_eq]
        have hm1 : g.M - 1 < g.M := Nat.sub_lt g.M_pos zero_lt_one
        have hend : g.slotEnd d t₀ (g.M - 1) = t₀ + T := by
          rw [g.slotEnd_def, Nat.sub_add_cancel g.M_pos, g.slotStart_M]
        have hmem : t₀ + T ∈ Icc (g.slotStart d t₀ (g.M - 1)) (g.slotEnd d t₀ (g.M - 1)) := by
          rw [hend]
          exact ⟨by simpa [hend] using g.slotStart_le_slotEnd d t₀ (g.M - 1), le_rfl⟩
        exact g.toll_eq_on_slot d c t₀ hm1 hmem
      · have hnotlt : ¬ t < t₀ := by linarith [g.T_pos]
        have hnotle : ¬ t ≤ t₀ + T := not_le.mpr hgt
        simp [toll, hnotlt, hnotle, val]
    exact continuousOn_const.congr hcongr
  rw [← continuousOn_univ]
  have huniv : (univ : Set ℝ) = (Iic t₀ ∪ Icc t₀ (t₀ + T)) ∪ Ici (t₀ + T) := by
    ext t
    simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    by_cases h1 : t ≤ t₀
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ t₀ + T
      · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (le_of_not_ge h2)
  rw [huniv,
    continuousOn_union_iff_of_isClosed (isClosed_Iic.union isClosed_Icc) isClosed_Ici,
    continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc]
  exact ⟨⟨hleft, hmid⟩, hright⟩

/-! ### KKT Inequality, $\Delta$-DSO Optimality, and Sorting (`lem:FIFW`) -/

/-- Global KKT inequality (`eq:KKT_flow`): for every slot index $i$ and every active arrival time
$t \in [t_0, t_0 + T]$, $c(s_i, t) + p^*_\Delta(t) \ge \lambda^*_\Delta(s_i)$. -/
theorem kkt_flow_ge {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (c : ScheduleCostBase)
    (t₀ : ℝ) {i : ℕ} {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + T)) :
    g.eqCost d c t₀ i ≤ c.cost (g.slotCenter i) t + g.toll d c t₀ t := by
  obtain ⟨j, hjM, htj⟩ := g.exists_slot_of_mem_active d ht
  rw [g.toll_eq_on_slot d c t₀ hjM htj]
  suffices h : g.eqCost d c t₀ i - g.eqCost d c t₀ j ≤
      c.cost (g.slotCenter i) t - c.cost (g.slotCenter j) t by linarith
  have hge : ∀ a n : ℕ, t ≤ g.slotEnd d t₀ a →
      g.eqCost d c t₀ (a + n) - g.eqCost d c t₀ a ≤
        c.cost (g.slotCenter (a + n)) t - c.cost (g.slotCenter a) t := by
    intro a n hta
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc]
      have hsub := g.eqCost_sub_succ d c t₀ (a + n)
      have htb : t ≤ g.slotEnd d t₀ (a + n) :=
        le_trans hta (g.monotone_slotStart d t₀ (by omega))
      have hs : g.slotCenter (a + n) ≤ g.slotCenter (a + n + 1) :=
        le_of_lt (g.strictMono_slotCenter (Nat.lt_succ_self _))
      have hsm := c.cost_submodular hs htb
      linarith
  have hle : ∀ a n : ℕ, g.slotStart d t₀ (a + n) ≤ t →
      g.eqCost d c t₀ a - g.eqCost d c t₀ (a + n) ≤
        c.cost (g.slotCenter a) t - c.cost (g.slotCenter (a + n)) t := by
    intro a n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro htan
      rw [← Nat.add_assoc] at htan ⊢
      have htb : g.slotEnd d t₀ (a + n) ≤ t := htan
      have hprev : g.slotStart d t₀ (a + n) ≤ t :=
        le_trans (g.slotStart_le_slotEnd d t₀ (a + n)) htan
      have ih' := ih hprev
      have hsub := g.eqCost_sub_succ d c t₀ (a + n)
      have hs : g.slotCenter (a + n) ≤ g.slotCenter (a + n + 1) :=
        le_of_lt (g.strictMono_slotCenter (Nat.lt_succ_self _))
      have hsm := c.cost_submodular hs htb
      linarith
  rcases le_total j i with hji | hij
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hji
    exact hge j n htj.2
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hle i n htj.1

/-- Strict KKT inequality outside slot $i$'s closed assignment interval under strict convexity of
the schedule delay profile. -/
theorem kkt_flow_gt_of_strictConvex {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (hstrict : StrictConvexOn ℝ Set.univ c.profile) (t₀ : ℝ)
    {i : ℕ} {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + T))
    (hnot : t ∉ Icc (g.slotStart d t₀ i) (g.slotEnd d t₀ i)) :
    g.eqCost d c t₀ i < c.cost (g.slotCenter i) t + g.toll d c t₀ t := by
  have hout : t < g.slotStart d t₀ i ∨ g.slotEnd d t₀ i < t := by
    by_contra h
    push Not at h
    exact hnot ⟨h.1, h.2⟩
  rcases hout with hlt | hgt
  · have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := Nat.eq_zero_of_not_pos h0
      subst hi0
      rw [g.slotStart_zero] at hlt
      exact not_lt_of_ge ht.1 hlt
    have hk_ge := g.kkt_flow_ge d c t₀ (i := i - 1) ht
    have hsucc : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
    have hsub := g.eqCost_sub_succ d c t₀ (i - 1)
    rw [hsucc] at hsub
    have htb : t < g.slotEnd d t₀ (i - 1) := by
      rwa [g.slotEnd_def, hsucc]
    have hs : g.slotCenter (i - 1) < g.slotCenter i :=
      g.strictMono_slotCenter (Nat.sub_lt hi_pos zero_lt_one)
    have hsm := c.cost_strictSubmodular_of_strictConvex hstrict hs htb
    linarith
  · have hk_ge := g.kkt_flow_ge d c t₀ (i := i + 1) ht
    have hsub := g.eqCost_sub_succ d c t₀ i
    have hs : g.slotCenter i < g.slotCenter (i + 1) :=
      g.strictMono_slotCenter (Nat.lt_succ_self i)
    have hsm := c.cost_strictSubmodular_of_strictConvex hstrict hs hgt
    linarith

/-- Strict KKT inequality outside slot $i$'s closed assignment interval on $[0, T]$ (`t₀ = 0`)
under strict convexity of `c.profile` on `[-T, T]`. -/
theorem kkt_flow_gt_of_strictConvex_window {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (hstrict : StrictConvexOn ℝ (Icc (-T) T) c.profile)
    {i : ℕ} (hi : i < g.M) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hnot : t ∉ Icc (g.slotStart d 0 i) (g.slotEnd d 0 i)) :
    g.eqCost d c 0 i < c.cost (g.slotCenter i) t + g.toll d c 0 t := by
  have hmem_Icc_sub : ∀ {x y : ℝ}, x ∈ Icc 0 T → y ∈ Icc 0 T → x - y ∈ Icc (-T) T :=
    fun hx hy ↦ ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hout : t < g.slotStart d 0 i ∨ g.slotEnd d 0 i < t := by
    by_contra h
    push Not at h
    exact hnot ⟨h.1, h.2⟩
  rcases hout with hlt | hgt
  · have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := Nat.eq_zero_of_not_pos h0
      subst hi0
      rw [g.slotStart_zero] at hlt
      exact not_lt_of_ge ht.1 hlt
    have hk_ge := g.kkt_flow_ge d c 0 (i := i - 1) (by simpa using ht)
    have hsucc : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
    have hsub := g.eqCost_sub_succ d c 0 (i - 1)
    rw [hsucc] at hsub
    have htb : t < g.slotEnd d 0 (i - 1) := by rwa [g.slotEnd_def, hsucc]
    have hs : g.slotCenter (i - 1) < g.slotCenter i :=
      g.strictMono_slotCenter (Nat.sub_lt hi_pos zero_lt_one)
    have hsc1 : g.slotCenter (i - 1) ∈ Icc 0 T :=
      g.slotCenter_mem_Icc (Nat.lt_trans (Nat.sub_lt hi_pos zero_lt_one) hi)
    have hsc2 : g.slotCenter i ∈ Icc 0 T := g.slotCenter_mem_Icc hi
    have hend_mem : g.slotEnd d 0 (i - 1) ∈ Icc 0 T := by
      refine ⟨?_, ?_⟩
      · rw [g.slotEnd_def, hsucc]
        simpa using g.monotone_slotStart d 0 (Nat.zero_le i)
      · rw [g.slotEnd_def, hsucc]
        simpa [g.slotStart_M d 0] using g.monotone_slotStart d 0 (le_of_lt hi)
    have hsm := c.cost_strictSubmodular_of_strictConvexOn hstrict
      (hmem_Icc_sub hsc1 hend_mem) (hmem_Icc_sub hsc2 ht) hs htb
    linarith
  · have hi1 : i + 1 < g.M := by
      by_contra hge
      have hieq : i + 1 = g.M := Nat.le_antisymm hi (not_lt.mp hge)
      have hendT : g.slotEnd d 0 i = T := by
        rw [g.slotEnd_def, hieq, g.slotStart_M]
        ring
      linarith [ht.2]
    have hk_ge := g.kkt_flow_ge d c 0 (i := i + 1) (by simpa using ht)
    have hsub := g.eqCost_sub_succ d c 0 i
    have hs : g.slotCenter i < g.slotCenter (i + 1) :=
      g.strictMono_slotCenter (Nat.lt_succ_self i)
    have hsc1 : g.slotCenter i ∈ Icc 0 T := g.slotCenter_mem_Icc hi
    have hsc2 : g.slotCenter (i + 1) ∈ Icc 0 T := g.slotCenter_mem_Icc hi1
    have hend_mem : g.slotEnd d 0 i ∈ Icc 0 T := by
      refine ⟨?_, ?_⟩
      · rw [g.slotEnd_def]
        simpa using g.monotone_slotStart d 0 (Nat.zero_le (i + 1))
      · rw [g.slotEnd_def]
        simpa [g.slotStart_M d 0] using g.monotone_slotStart d 0 (le_of_lt hi1)
    have hsm := c.cost_strictSubmodular_of_strictConvexOn hstrict
      (hmem_Icc_sub hsc1 ht) (hmem_Icc_sub hsc2 hend_mem) hs hgt
    linarith

/-- Pointwise submodular swap inequality (`app:proof_FIFW`, `paper.tex:2419-2424`): reassigning
$\delta = \min\{q_1, q_2\} > 0$ units of flow from out-of-order pairs $(s_i, t)$ and $(s_j, t')$
with $s_i < s_j$ and $t' < t$ to $(s_i, t')$ and $(s_j, t)$ weakly lowers total schedule cost, and
strictly lowers it when the profile is strictly convex. -/
theorem pointwise_swap_improves {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase)
    {i j : ℕ} (hij : i < j) {t t' q₁ q₂ : ℝ} (htt' : t' < t) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    min q₁ q₂ * (c.cost (g.slotCenter i) t' + c.cost (g.slotCenter j) t -
        c.cost (g.slotCenter i) t - c.cost (g.slotCenter j) t') ≤ 0 := by
  have hs : g.slotCenter i ≤ g.slotCenter j := le_of_lt (g.strictMono_slotCenter hij)
  have hsm := c.cost_submodular hs (le_of_lt htt')
  have hδ : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  nlinarith

theorem pointwise_swap_strict_improves {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase)
    (hstrict : StrictConvexOn ℝ Set.univ c.profile)
    {i j : ℕ} (hij : i < j) {t t' q₁ q₂ : ℝ} (htt' : t' < t) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    min q₁ q₂ * (c.cost (g.slotCenter i) t' + c.cost (g.slotCenter j) t -
        c.cost (g.slotCenter i) t - c.cost (g.slotCenter j) t') < 0 := by
  have hs : g.slotCenter i < g.slotCenter j := g.strictMono_slotCenter hij
  have hsm := c.cost_strictSubmodular_of_strictConvex hstrict hs htt'
  have hδ : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  nlinarith

theorem pointwise_swap_strict_improves_window {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase)
    (hstrict : StrictConvexOn ℝ (Icc (-T) T) c.profile)
    {i j : ℕ} (hi : i < g.M) (hj : j < g.M) (hij : i < j) {t t' q₁ q₂ : ℝ}
    (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (htt' : t' < t) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    min q₁ q₂ * (c.cost (g.slotCenter i) t' + c.cost (g.slotCenter j) t -
        c.cost (g.slotCenter i) t - c.cost (g.slotCenter j) t') < 0 := by
  have hs : g.slotCenter i < g.slotCenter j := g.strictMono_slotCenter hij
  have hsc1 := g.slotCenter_mem_Icc hi
  have hsc2 := g.slotCenter_mem_Icc hj
  have h1 : g.slotCenter i - t ∈ Icc (-T) T :=
    ⟨by linarith [hsc1.1, ht.2], by linarith [hsc1.2, ht.1]⟩
  have h2 : g.slotCenter j - t' ∈ Icc (-T) T :=
    ⟨by linarith [hsc2.1, ht'.2], by linarith [hsc2.2, ht'.1]⟩
  have hsm := c.cost_strictSubmodular_of_strictConvexOn hstrict h1 h2 hs htt'
  have hδ : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  nlinarith

/-- Feasibility of a slot-based inflow pattern $q : \mathrm{Fin}\,M \to \mathbb{R} \to \mathbb{R}$
for the $[\Delta\text{-DSO}]$ problem on active window $[t_0, t_0 + T]$ (`eq:DSO_cap`--
`eq:DSO_nonneg`). -/
structure IsFeasibleFlow {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ)
    (q : Fin g.M → ℝ → ℝ) : Prop where
  /-- Nonnegativity of flow rates on the active window. -/
  nonneg : ∀ i, ∀ t ∈ Icc t₀ (t₀ + T), 0 ≤ q i t
  /-- Interval integrability of each slot's inflow rate on $[t_0, t_0 + T]$. -/
  integrable : ∀ i, IntervalIntegrable (q i) volume t₀ (t₀ + T)
  /-- Bottleneck capacity constraint $\sum_i q(s_i, t) \le \mu$. -/
  cap_le : ∀ t ∈ Icc t₀ (t₀ + T), (∑ i : Fin g.M, q i t) ≤ d.mu
  /-- Slot demand conservation $\int_{t_0}^{t_0 + T} q(s_i, t)\,dt = d(s_i)$. -/
  demand_eq : ∀ i : Fin g.M, (∫ t in t₀..(t₀ + T), q i t) = g.slotDemand d i.1

/-- Total reported-slot schedule delay cost objective (`eq:DSO_obj`) on $[t_0, t_0 + T]$. -/
@[expose]
noncomputable def dsoObjective {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase) (t₀ : ℝ)
    (q : Fin g.M → ℝ → ℝ) : ℝ :=
  ∑ i : Fin g.M, ∫ t in t₀..(t₀ + T), c.cost (g.slotCenter i.1) t * q i t

theorem dsoObjective_def {T : ℝ} (g : SlotGrid T) (c : ScheduleCostBase) (t₀ : ℝ)
    (q : Fin g.M → ℝ → ℝ) :
    g.dsoObjective c t₀ q =
      ∑ i : Fin g.M, ∫ t in t₀..(t₀ + T), c.cost (g.slotCenter i.1) t * q i t := rfl

/-- Analytical sorted $\Delta$-DSO inflow pattern $q^*_\Delta(s_i, t) = \mu\,\mathbf{1}_{t \in
[t^-_\Delta(s_i), t^+_\Delta(s_i))}$ (`eq:flow_analytical`). Using half-open `[a, b)` intervals
makes slot inflows pointwise disjoint while having identical Lebesgue integrals to `[a, b]`. -/
@[expose] noncomputable def sortedFlow {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ)
    (i : Fin g.M) (t : ℝ) : ℝ :=
  (Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)).indicator (fun _ ↦ d.mu) t

theorem sortedFlow_def {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ)
    (i : Fin g.M) (t : ℝ) :
    g.sortedFlow d t₀ i t =
      (Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)).indicator (fun _ ↦ d.mu) t := rfl

theorem sortedFlow_isFeasible {T : ℝ} (g : SlotGrid T) (d : DemandDensity T) (t₀ : ℝ) :
    g.IsFeasibleFlow d t₀ (g.sortedFlow d t₀) where
  nonneg i t _ := Set.indicator_nonneg (fun _ _ ↦ le_of_lt d.mu_pos) t
  integrable _ :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).intervalIntegrable
  cap_le t ht := by
    by_cases hlt : t < t₀ + T
    · have hex : ∃ i < g.M, t ∈ Ico (g.slotStart d t₀ i) (g.slotEnd d t₀ i) := by
        by_contra hno
        push Not at hno
        have hgt : ∀ i ≤ g.M, g.slotStart d t₀ i ≤ t := by
          intro i hi
          induction i with
          | zero => simpa using ht.1
          | succ i ih =>
            have hi_lt : i < g.M := Nat.lt_of_succ_le hi
            have hleft : g.slotStart d t₀ i ≤ t := ih (le_of_lt hi_lt)
            by_contra hlt_end
            push Not at hlt_end
            exact hno i hi_lt ⟨hleft, hlt_end⟩
        have := hgt g.M le_rfl
        rw [g.slotStart_M] at this
        linarith
      obtain ⟨i₀, hi₀, hmem₀⟩ := hex
      have hsum : (∑ i : Fin g.M, g.sortedFlow d t₀ i t) = g.sortedFlow d t₀ ⟨i₀, hi₀⟩ t := by
        refine Finset.sum_eq_single (⟨i₀, hi₀⟩ : Fin g.M) (fun j _ hjne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)
        simp only [sortedFlow]
        refine Set.indicator_of_notMem
          (fun (hmemj : t ∈ Ico (g.slotStart d t₀ j.1) (g.slotEnd d t₀ j.1)) ↦ hjne ?_) _
        ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hji | hij
        · have : g.slotEnd d t₀ j.1 ≤ g.slotStart d t₀ i₀ := g.monotone_slotStart d t₀ hji
          linarith [hmemj.2, hmem₀.1]
        · have : g.slotEnd d t₀ i₀ ≤ g.slotStart d t₀ j.1 := g.monotone_slotStart d t₀ hij
          linarith [hmem₀.2, hmemj.1]
      rw [hsum, sortedFlow, Set.indicator_of_mem hmem₀]
    · have ht_eq : t = t₀ + T := le_antisymm ht.2 (not_lt.mp hlt)
      rw [ht_eq]
      have hzero : ∀ i : Fin g.M, g.sortedFlow d t₀ i (t₀ + T) = 0 := by
        intro i
        simp only [sortedFlow]
        refine Set.indicator_of_notMem
          (fun (hm : t₀ + T ∈ Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) ↦ ?_) _
        have : g.slotEnd d t₀ i.1 ≤ t₀ + T := by
          rw [← g.slotStart_M d t₀, g.slotEnd_def]
          exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt i.2)
        linarith [hm.2]
      simp [hzero, le_of_lt d.mu_pos]
  demand_eq i := by
    have h0 : t₀ ≤ g.slotStart d t₀ i.1 := by
      simpa using g.monotone_slotStart d t₀ (Nat.zero_le i.1)
    have h1 : g.slotStart d t₀ i.1 ≤ g.slotEnd d t₀ i.1 := g.slotStart_le_slotEnd d t₀ i.1
    have h2 : g.slotEnd d t₀ i.1 ≤ t₀ + T := by
      rw [← g.slotStart_M d t₀, g.slotEnd_def]
      exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt i.2)
    have hint : ∀ a b, IntervalIntegrable (g.sortedFlow d t₀ i) volume a b := fun a b ↦
      ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
        measurableSet_Ico).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₀ (g.slotStart d t₀ i.1))
        (hint (g.slotStart d t₀ i.1) (t₀ + T)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1))
        (hint (g.slotEnd d t₀ i.1) (t₀ + T))]
    have hL : (∫ t in t₀..(g.slotStart d t₀ i.1), g.sortedFlow d t₀ i t) = 0 := by
      rw [intervalIntegral.integral_of_le h0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [sortedFlow]
      exact Set.indicator_of_notMem
        (fun (hm : t ∈ Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) ↦
          not_le_of_gt ht.2 hm.1) _
    have hR : (∫ t in (g.slotEnd d t₀ i.1)..(t₀ + T), g.sortedFlow d t₀ i t) = 0 := by
      rw [intervalIntegral.integral_of_le h2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [sortedFlow]
      exact Set.indicator_of_notMem
        (fun (hm : t ∈ Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) ↦
          not_lt_of_ge (le_of_lt ht.1) hm.2) _
    have hM : (∫ t in (g.slotStart d t₀ i.1)..(g.slotEnd d t₀ i.1), g.sortedFlow d t₀ i t) =
        g.slotDemand d i.1 := by
      rw [intervalIntegral.integral_of_le h1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hcongr : EqOn (g.sortedFlow d t₀ i) (fun _ ↦ d.mu)
          (Ioo (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) := by
        intro t ht
        rw [sortedFlow]
        exact Set.indicator_of_mem (s := Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1))
          ⟨le_of_lt ht.1, ht.2⟩ _
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le h1, g.slotEnd_sub_slotStart, slotWidth,
        div_mul_cancel₀ _ (ne_of_gt d.mu_pos)]
    rw [hL, hM, hR, zero_add, add_zero]

private lemma intervalIntegrable_finset_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma integral_finset_sum_eq {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have hsum := intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 hsum, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma toll_weighted_sum_eq {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d t₀ q) :
    d.mu * (∫ t in t₀..(t₀ + T), g.toll d c t₀ t) =
      ∑ i : Fin g.M, ∫ t in t₀..(t₀ + T), g.toll d c t₀ t * q i t := by
  have h0 : t₀ ≤ t₀ + T := by linarith [g.T_pos]
  have hint_toll : IntervalIntegrable (g.toll d c t₀) volume t₀ (t₀ + T) :=
    (g.continuous_toll d c t₀).intervalIntegrable t₀ (t₀ + T)
  have hint_sum : IntervalIntegrable (fun t ↦ ∑ i : Fin g.M, q i t) volume t₀ (t₀ + T) :=
    intervalIntegrable_finset_sum Finset.univ fun i _ ↦ hq.integrable i
  have htot_q : (∫ t in t₀..(t₀ + T), ∑ i : Fin g.M, q i t) = d.mu * T := by
    rw [integral_finset_sum_eq Finset.univ fun i _ ↦ hq.integrable i]
    calc (∑ i : Fin g.M, ∫ t in t₀..(t₀ + T), q i t)
        = ∑ i : Fin g.M, g.slotDemand d i.1 := Finset.sum_congr rfl fun i _ ↦ hq.demand_eq i
      _ = ∑ i ∈ Finset.range g.M, g.slotDemand d i :=
          Fin.sum_univ_eq_sum_range (g.slotDemand d) g.M
      _ = d.mu * T := g.sum_slotDemand d
  have hslack_int : (∫ t in t₀..(t₀ + T), (d.mu - ∑ i : Fin g.M, q i t)) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sum,
      intervalIntegral.integral_const, smul_eq_mul, htot_q]; ring
  have hslack_nn : 0 ≤ᵐ[volume.restrict (Ioc t₀ (t₀ + T))]
      (fun t ↦ d.mu - ∑ i : Fin g.M, q i t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact sub_nonneg.mpr (hq.cap_le t ⟨le_of_lt ht.1, ht.2⟩)
  have hslack_ae :
      (fun t ↦ d.mu - ∑ i : Fin g.M, q i t) =ᵐ[volume.restrict (Ioc t₀ (t₀ + T))] 0 := by
    rw [intervalIntegral.integral_of_le h0] at hslack_int
    have hfi : IntegrableOn (fun t ↦ d.mu - ∑ i : Fin g.M, q i t) (Ioc t₀ (t₀ + T)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp
        (intervalIntegrable_const.sub hint_sum)
    exact (setIntegral_eq_zero_iff_of_nonneg_ae hslack_nn hfi).mp hslack_int
  have hdiff : (∫ t in t₀..(t₀ + T), g.toll d c t₀ t * (d.mu - ∑ i : Fin g.M, q i t)) = 0 := by
    rw [intervalIntegral.integral_of_le h0]
    refine integral_eq_zero_of_ae ?_
    exact hslack_ae.mono fun t ht ↦ by
      simp only [Pi.zero_apply] at ht ⊢
      rw [ht, mul_zero]
  have hint_tq : ∀ i : Fin g.M,
      IntervalIntegrable (fun t ↦ g.toll d c t₀ t * q i t) volume t₀ (t₀ + T) :=
    fun i ↦ (hq.integrable i).continuousOn_mul (g.continuous_toll d c t₀).continuousOn
  have hint_tq_sum : IntervalIntegrable
      (fun t ↦ ∑ i : Fin g.M, g.toll d c t₀ t * q i t) volume t₀ (t₀ + T) :=
    intervalIntegrable_finset_sum Finset.univ fun i _ ↦ hint_tq i
  have h1 : (∫ t in t₀..(t₀ + T), g.toll d c t₀ t * d.mu) -
      (∫ t in t₀..(t₀ + T), ∑ i : Fin g.M, g.toll d c t₀ t * q i t) = 0 := by
    rw [← intervalIntegral.integral_sub (hint_toll.mul_const d.mu) hint_tq_sum]
    convert hdiff using 2; ext t; rw [← Finset.mul_sum]; ring
  rw [integral_finset_sum_eq Finset.univ (fun i _ ↦ hint_tq i)] at h1
  have h2 : (∫ t in t₀..(t₀ + T), g.toll d c t₀ t * d.mu) =
      d.mu * ∫ t in t₀..(t₀ + T), g.toll d c t₀ t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  linarith

/-- Exact duality identity for the sorted $\Delta$-DSO flow:
$\text{dsoObjective}(q^*_\Delta) + \mu \int_{t_0}^{t_0+T} p^*_\Delta(t)\,dt =
\sum_i \lambda^*_\Delta(s_i) d(s_i)$. -/
theorem sortedFlow_dsoObjective_add_toll {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) :
    g.dsoObjective c t₀ (g.sortedFlow d t₀) +
        d.mu * (∫ t in t₀..(t₀ + T), g.toll d c t₀ t) =
      ∑ i : Fin g.M, g.eqCost d c t₀ i.1 * g.slotDemand d i.1 := by
  have hint_toll : ∀ a b, IntervalIntegrable (g.toll d c t₀) volume a b :=
    fun a b ↦ (g.continuous_toll d c t₀).intervalIntegrable a b
  have hsum_toll : (∫ t in t₀..(t₀ + T), g.toll d c t₀ t) =
      ∑ i ∈ Finset.range g.M,
        ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), g.toll d c t₀ t := by
    have hsplit : ∀ n : ℕ, (∫ t in t₀..(g.slotStart d t₀ n), g.toll d c t₀ t) =
        ∑ i ∈ Finset.range n,
          ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), g.toll d c t₀ t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, ← g.slotEnd_def,
          intervalIntegral.integral_add_adjacent_intervals
            (hint_toll t₀ (g.slotStart d t₀ n))
            (hint_toll (g.slotStart d t₀ n) (g.slotEnd d t₀ n))]
    simpa [g.slotStart_M] using hsplit g.M
  have hsum_fin : (∑ i ∈ Finset.range g.M,
      ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), g.toll d c t₀ t) =
      ∑ i : Fin g.M, ∫ t in (g.slotStart d t₀ i.1)..(g.slotEnd d t₀ i.1), g.toll d c t₀ t :=
    (Fin.sum_univ_eq_sum_range
      (fun i ↦ ∫ t in (g.slotStart d t₀ i)..(g.slotEnd d t₀ i), g.toll d c t₀ t) g.M).symm
  rw [hsum_toll, hsum_fin, Finset.mul_sum, dsoObjective, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : t₀ ≤ g.slotStart d t₀ i.1 := by
    simpa using g.monotone_slotStart d t₀ (Nat.zero_le i.1)
  have h1 : g.slotStart d t₀ i.1 ≤ g.slotEnd d t₀ i.1 := g.slotStart_le_slotEnd d t₀ i.1
  have h2 : g.slotEnd d t₀ i.1 ≤ t₀ + T := by
    rw [← g.slotStart_M d t₀, g.slotEnd_def]
    exact g.monotone_slotStart d t₀ (Nat.succ_le_of_lt i.2)
  have hint_prod : ∀ a b,
      IntervalIntegrable (fun t ↦ c.cost (g.slotCenter i.1) t * g.sortedFlow d t₀ i t)
        volume a b := fun a b ↦
    (((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).intervalIntegrable).continuousOn_mul (c.continuous_cost_snd _).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_prod t₀ (g.slotStart d t₀ i.1))
      (hint_prod (g.slotStart d t₀ i.1) (t₀ + T)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_prod (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1))
      (hint_prod (g.slotEnd d t₀ i.1) (t₀ + T))]
  have hL : (∫ t in t₀..(g.slotStart d t₀ i.1),
      c.cost (g.slotCenter i.1) t * g.sortedFlow d t₀ i t) = 0 := by
    rw [intervalIntegral.integral_of_le h0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [sortedFlow,
      Set.indicator_of_notMem
        (fun (hm : t ∈ Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) ↦
          not_le_of_gt ht.2 hm.1),
      mul_zero]
  have hR : (∫ t in (g.slotEnd d t₀ i.1)..(t₀ + T),
      c.cost (g.slotCenter i.1) t * g.sortedFlow d t₀ i t) = 0 := by
    rw [intervalIntegral.integral_of_le h2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [sortedFlow,
      Set.indicator_of_notMem
        (fun (hm : t ∈ Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1)) ↦
          not_lt_of_ge (le_of_lt ht.1) hm.2),
      mul_zero]
  have hM : (∫ t in (g.slotStart d t₀ i.1)..(g.slotEnd d t₀ i.1),
      c.cost (g.slotCenter i.1) t * g.sortedFlow d t₀ i t) =
      d.mu * ∫ t in (g.slotStart d t₀ i.1)..(g.slotEnd d t₀ i.1),
        c.cost (g.slotCenter i.1) t := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [sortedFlow,
      Set.indicator_of_mem (s := Ico (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1))
        ⟨le_of_lt ht.1, ht.2⟩,
      mul_comm]
  rw [hL, hM, hR, zero_add, add_zero, ← mul_add,
    ← intervalIntegral.integral_add ((c.continuous_cost_snd _).intervalIntegrable _ _)
      (hint_toll _ _)]
  have hcongr : ∀ t ∈ uIcc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1),
      c.cost (g.slotCenter i.1) t + g.toll d c t₀ t = g.eqCost d c t₀ i.1 := by
    intro t ht
    rw [uIcc_of_le h1] at ht
    rw [g.toll_eq_on_slot d c t₀ i.2 ht]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    g.slotEnd_sub_slotStart, slotWidth]
  field_simp [ne_of_gt d.mu_pos]

/-- Global optimality of `sortedFlow` for the $[\Delta\text{-DSO}]$ problem (`eq:DSO_obj`--
`eq:DSO_nonneg`) under weak convexity `(C1)--(C2)`. -/
theorem sortedFlow_isOptimal {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (t₀ : ℝ) {q : Fin g.M → ℝ → ℝ}
    (hq : g.IsFeasibleFlow d t₀ q) :
    g.dsoObjective c t₀ (g.sortedFlow d t₀) ≤ g.dsoObjective c t₀ q := by
  have h0 : t₀ ≤ t₀ + T := by linarith [g.T_pos]
  have htoll_eq := g.toll_weighted_sum_eq d c t₀ hq
  have hlower : (∑ i : Fin g.M, g.eqCost d c t₀ i.1 * g.slotDemand d i.1) ≤
      g.dsoObjective c t₀ q + d.mu * (∫ t in t₀..(t₀ + T), g.toll d c t₀ t) := by
    rw [htoll_eq, dsoObjective, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_c : IntervalIntegrable (fun t ↦ c.cost (g.slotCenter i.1) t * q i t)
        volume t₀ (t₀ + T) :=
      (hq.integrable i).continuousOn_mul (c.continuous_cost_snd _).continuousOn
    have hint_p : IntervalIntegrable (fun t ↦ g.toll d c t₀ t * q i t)
        volume t₀ (t₀ + T) :=
      (hq.integrable i).continuousOn_mul (g.continuous_toll d c t₀).continuousOn
    rw [← intervalIntegral.integral_add hint_c hint_p, ← hq.demand_eq i,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h0
      ((hq.integrable i).const_mul _) (hint_c.add hint_p) fun t ht ↦ ?_
    have hkkt := g.kkt_flow_ge d c t₀ (i := i.1) ht
    have hqnn := hq.nonneg i t ht
    calc g.eqCost d c t₀ i.1 * q i t
        ≤ (c.cost (g.slotCenter i.1) t + g.toll d c t₀ t) * q i t :=
          mul_le_mul_of_nonneg_right hkkt hqnn
      _ = c.cost (g.slotCenter i.1) t * q i t + g.toll d c t₀ t * q i t := add_mul _ _ _
  linarith [g.sortedFlow_dsoObjective_add_toll d c t₀]

private lemma optimal_flow_vanishes_outside_slot_ae_of_kkt {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) (c : ScheduleCostBase) (t₀ : ℝ)
    {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d t₀ q)
    (hopt : g.dsoObjective c t₀ q ≤ g.dsoObjective c t₀ (g.sortedFlow d t₀)) (i : Fin g.M)
    (hkkt_strict : ∀ t ∈ Icc t₀ (t₀ + T),
      t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) →
      g.eqCost d c t₀ i.1 < c.cost (g.slotCenter i.1) t + g.toll d c t₀ t) :
    ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + T))),
      t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) → q i t = 0 := by
  have h0 : t₀ ≤ t₀ + T := by linarith [g.T_pos]
  have htoll_eq := g.toll_weighted_sum_eq d c t₀ hq
  set gap : Fin g.M → ℝ → ℝ := fun j t ↦
    (c.cost (g.slotCenter j.1) t + g.toll d c t₀ t - g.eqCost d c t₀ j.1) * q j t
  have hint_gap : ∀ j : Fin g.M, IntervalIntegrable (gap j) volume t₀ (t₀ + T) := fun j ↦
    (hq.integrable j).continuousOn_mul
      (((c.continuous_cost_snd _).add (g.continuous_toll d c t₀)).sub continuous_const).continuousOn
  have hgap_nonneg : ∀ j : Fin g.M, ∀ t ∈ Icc t₀ (t₀ + T), 0 ≤ gap j t := fun j t ht ↦
    mul_nonneg (sub_nonneg.mpr (g.kkt_flow_ge d c t₀ (i := j.1) ht)) (hq.nonneg j t ht)
  have hgap_int_nonneg : ∀ j : Fin g.M, 0 ≤ ∫ t in t₀..(t₀ + T), gap j t :=
    fun j ↦ intervalIntegral.integral_nonneg h0 (hgap_nonneg j)
  have hsum_gap : (∑ j : Fin g.M, ∫ t in t₀..(t₀ + T), gap j t) ≤ 0 := by
    have heq_j : ∀ j : Fin g.M, (∫ t in t₀..(t₀ + T), gap j t) =
        (∫ t in t₀..(t₀ + T), c.cost (g.slotCenter j.1) t * q j t) +
        (∫ t in t₀..(t₀ + T), g.toll d c t₀ t * q j t) -
        g.eqCost d c t₀ j.1 * g.slotDemand d j.1 := by
      intro j
      have hc : IntervalIntegrable (fun t ↦ c.cost (g.slotCenter j.1) t * q j t)
          volume t₀ (t₀ + T) :=
        (hq.integrable j).continuousOn_mul (c.continuous_cost_snd _).continuousOn
      have hp : IntervalIntegrable (fun t ↦ g.toll d c t₀ t * q j t)
          volume t₀ (t₀ + T) :=
        (hq.integrable j).continuousOn_mul (g.continuous_toll d c t₀).continuousOn
      have he : IntervalIntegrable (fun t ↦ g.eqCost d c t₀ j.1 * q j t)
          volume t₀ (t₀ + T) := (hq.integrable j).const_mul _
      have hg_eq : gap j = fun t ↦ (c.cost (g.slotCenter j.1) t * q j t +
          g.toll d c t₀ t * q j t) - g.eqCost d c t₀ j.1 * q j t := by
        ext t; dsimp [gap]; ring
      rw [hg_eq, intervalIntegral.integral_sub (hc.add hp) he,
        intervalIntegral.integral_add hc hp, intervalIntegral.integral_const_mul, hq.demand_eq j]
    have hsum_eq : (∑ j : Fin g.M, ∫ t in t₀..(t₀ + T), gap j t) =
        g.dsoObjective c t₀ q + d.mu * (∫ t in t₀..(t₀ + T), g.toll d c t₀ t) -
        ∑ j : Fin g.M, g.eqCost d c t₀ j.1 * g.slotDemand d j.1 := by
      simp only [heq_j, Finset.sum_sub_distrib, Finset.sum_add_distrib, dsoObjective, htoll_eq]
    linarith [g.sortedFlow_dsoObjective_add_toll d c t₀]
  have hi_zero : (∫ t in t₀..(t₀ + T), gap i t) = 0 := by
    have hle : (∫ t in t₀..(t₀ + T), gap i t) ≤ ∑ j : Fin g.M, ∫ t in t₀..(t₀ + T), gap j t :=
      Finset.single_le_sum (fun j _ ↦ hgap_int_nonneg j) (Finset.mem_univ i)
    exact le_antisymm (le_trans hle hsum_gap) (hgap_int_nonneg i)
  rw [intervalIntegral.integral_of_le h0] at hi_zero
  have hfi : IntegrableOn (gap i) (Ioc t₀ (t₀ + T)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp (hint_gap i)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc t₀ (t₀ + T))] gap i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hgap_nonneg i t ⟨le_of_lt ht.1, ht.2⟩
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn_ae hfi).mp hi_zero
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ht0 ht_mem hnot
  simp only [gap, Pi.zero_apply, mul_eq_zero] at ht0
  rcases ht0 with hgap0 | hq0
  · exfalso
    have hgt := hkkt_strict t ⟨le_of_lt ht_mem.1, ht_mem.2⟩ hnot
    linarith
  · exact hq0

private lemma optimal_flow_sorted_ae_of_vanishes {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (t₀ : ℝ) {q : Fin g.M → ℝ → ℝ}
    (hvan : ∀ i : Fin g.M, ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + T))),
      t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) → q i t = 0) :
    ∃ N ⊆ Ioc t₀ (t₀ + T), volume N = 0 ∧
      ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
        ∀ ⦃t⦄, t ∈ Ioc t₀ (t₀ + T) \ N → 0 < q i t →
        ∀ ⦃t'⦄, t' ∈ Ioc t₀ (t₀ + T) \ N → 0 < q j t' → t ≤ t' := by
  have hall : ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + T))),
      ∀ i : Fin g.M, t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) → q i t = 0 :=
    ae_all_iff.mpr hvan
  rw [ae_restrict_iff' measurableSet_Ioc] at hall
  set Bad := {t ∈ Ioc t₀ (t₀ + T) |
    ¬ ∀ i : Fin g.M, t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) → q i t = 0}
  have hBad_sub : Bad ⊆ Ioc t₀ (t₀ + T) := fun _ ht ↦ ht.1
  have hBad_null : volume Bad = 0 := by
    rw [ae_iff] at hall
    convert hall using 2
    ext t; dsimp [Bad]; tauto
  refine ⟨Bad, hBad_sub, hBad_null, fun i j hij t ht hqit t' ht' hqjt' ↦ ?_⟩
  have hti : t ∈ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) := by
    by_contra hnot
    have hall_t :
        ∀ k : Fin g.M, t ∉ Icc (g.slotStart d t₀ k.1) (g.slotEnd d t₀ k.1) → q k t = 0 := by
      by_contra hn
      exact ht.2 ⟨ht.1, hn⟩
    exact ne_of_gt hqit (hall_t i hnot)
  have htj : t' ∈ Icc (g.slotStart d t₀ j.1) (g.slotEnd d t₀ j.1) := by
    by_contra hnot
    have hall_t' :
        ∀ k : Fin g.M, t' ∉ Icc (g.slotStart d t₀ k.1) (g.slotEnd d t₀ k.1) → q k t' = 0 := by
      by_contra hn
      exact ht'.2 ⟨ht'.1, hn⟩
    exact ne_of_gt hqjt' (hall_t' j hnot)
  exact le_trans hti.2 (le_trans (g.monotone_slotStart d t₀ hij) htj.1)

/-- Concentration of optimal $\Delta$-DSO flows on their contiguous sorted intervals under strict
convexity. -/
theorem optimal_flow_vanishes_outside_slot_ae {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (hstrict : StrictConvexOn ℝ Set.univ c.profile) (t₀ : ℝ)
    {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d t₀ q)
    (hopt : g.dsoObjective c t₀ q ≤ g.dsoObjective c t₀ (g.sortedFlow d t₀)) (i : Fin g.M) :
    ∀ᵐ t ∂(volume.restrict (Ioc t₀ (t₀ + T))),
      t ∉ Icc (g.slotStart d t₀ i.1) (g.slotEnd d t₀ i.1) → q i t = 0 :=
  g.optimal_flow_vanishes_outside_slot_ae_of_kkt d c t₀ hq hopt i fun _ ht hnot ↦
    g.kkt_flow_gt_of_strictConvex d c hstrict t₀ ht hnot

/-- Concentration of optimal $\Delta$-DSO flows on $[0, T]$ (`t₀ = 0`) under strict convexity
of `c.profile` on `[-T, T]`. -/
theorem optimal_flow_vanishes_outside_slot_ae_window {T : ℝ} (g : SlotGrid T)
    (d : DemandDensity T) (c : ScheduleCostBase)
    (hstrict : StrictConvexOn ℝ (Icc (-T) T) c.profile)
    {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d 0 q)
    (hopt : g.dsoObjective c 0 q ≤ g.dsoObjective c 0 (g.sortedFlow d 0)) (i : Fin g.M) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      t ∉ Icc (g.slotStart d 0 i.1) (g.slotEnd d 0 i.1) → q i t = 0 := by
  have hvan := g.optimal_flow_vanishes_outside_slot_ae_of_kkt d c 0 hq hopt i fun _ ht hnot ↦
    g.kkt_flow_gt_of_strictConvex_window d c hstrict i.2 (by simpa using ht) hnot
  simpa using hvan

/-- Almost-everywhere sorting theorem (`lem:FIFW`): for any optimal feasible flow $q$ under strict
convexity, outside a measure-zero set of arrival times in $(t_0, t_0 + T]$, whenever $i < j$,
$q(s_i, t) > 0$, and $q(s_j, t') > 0$, we have $t \le t'$. -/
theorem optimal_flow_sorted_ae {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (hstrict : StrictConvexOn ℝ Set.univ c.profile) (t₀ : ℝ)
    {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d t₀ q)
    (hopt : g.dsoObjective c t₀ q ≤ g.dsoObjective c t₀ (g.sortedFlow d t₀)) :
    ∃ N ⊆ Ioc t₀ (t₀ + T), volume N = 0 ∧
      ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
        ∀ ⦃t⦄, t ∈ Ioc t₀ (t₀ + T) \ N → 0 < q i t →
        ∀ ⦃t'⦄, t' ∈ Ioc t₀ (t₀ + T) \ N → 0 < q j t' → t ≤ t' :=
  g.optimal_flow_sorted_ae_of_vanishes d t₀ fun i ↦
    g.optimal_flow_vanishes_outside_slot_ae d c hstrict t₀ hq hopt i

/-- Almost-everywhere sorting theorem on $[0, T]$ (`t₀ = 0`, `lem:FIFW`) under strict convexity of
`c.profile` on `[-T, T]`, directly satisfied by `ScheduleDelayCost.strictConvexOn_profile`. -/
theorem optimal_flow_sorted_ae_window {T : ℝ} (g : SlotGrid T) (d : DemandDensity T)
    (c : ScheduleCostBase) (hstrict : StrictConvexOn ℝ (Icc (-T) T) c.profile)
    {q : Fin g.M → ℝ → ℝ} (hq : g.IsFeasibleFlow d 0 q)
    (hopt : g.dsoObjective c 0 q ≤ g.dsoObjective c 0 (g.sortedFlow d 0)) :
    ∃ N ⊆ Ioc 0 T, volume N = 0 ∧
      ∀ ⦃i j : Fin g.M⦄, i.1 < j.1 →
        ∀ ⦃t⦄, t ∈ Ioc 0 T \ N → 0 < q i t →
        ∀ ⦃t'⦄, t' ∈ Ioc 0 T \ N → 0 < q j t' → t ≤ t' := by
  have hres := g.optimal_flow_sorted_ae_of_vanishes d 0 fun i ↦ by
    have hvan := g.optimal_flow_vanishes_outside_slot_ae_window d c hstrict hq hopt i
    simpa using hvan
  simpa using hres

end SlotGrid

end

end Papers.arxiv_2606_17400
