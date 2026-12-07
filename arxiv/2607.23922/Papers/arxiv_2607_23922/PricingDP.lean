module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunbin Cho, Junki Cho, Hakjin Lee, Jaehoon
   Sim, Junghoon Seo, "Scalable No-Stockout Charging Scheduling for Battery Swapping Under
   Time-of-Use Prices", arXiv:2607.23922 (v2), https://arxiv.org/abs/2607.23922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2607_23922.PathDecomposition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced-Cost Step Decomposition and Dynamic-Programming Pricing

This module formalizes the column-generation pricing problem and dynamic-programming recursion of
Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`, Sections 5.3--5.4).

## Main declarations

- `DualMultipliers`: restricted-master dual variables `alpha_k`, `beta_b`, and `mu_{ct} >= 0`.
- `StationInstance.adjSlotCost`, `StationInstance.adjPathCost`, `StationInstance.reducedCost`,
  `StationInstance.stepAdjCost`: dual-adjusted slot cost `w_{ct} = lambda_t e_c + mu_{ct}`,
  adjusted path cost `tilde{C}_{bp}`, and reduced cost `bar{c}_{bp}` (`eq:reduced-cost-paper`).
- `StationInstance.adjPathCost_nonempty_eq`: block-separable step decomposition of `tilde{C}_{bp}`
  for any physical battery path.
- `StationInstance.transitionCost`, `StationInstance.terminalCost`, `StationInstance.predSet`,
  `StationInstance.dpCostWithNhd`, `StationInstance.dpCost`, `StationInstance.bandPredSet`,
  `StationInstance.bandDpCost`: transition cost `phi^b_{ij}`, terminal recharge cost
  `phi^b_{j,dagger}`, predecessor set `E_b(j)`, band-limited neighborhood `N_b(j)`, and DP
  recursion `F_b(j)` (`eq:transition-cost-paper`--`eq:pricing-dp-paper`).
- `StationInstance.dpCost_le_dpCostWithNhd`, `StationInstance.dpCost_le_bandDpCost`,
  `StationInstance.bandDpCost_eq_dpCost_of_card_le`: exhaustive pricing lower-bounds any
  sub-neighborhood (and specifically the `L`-element band-limited) DP recursion and coincides with
  it when `|E_b(j)| <= L`.
- `StationInstance.dpCost_le_partialAdjCost`, `StationInstance.exists_partialPath_dpCost_eq`,
  `StationInstance.min_reducedCost_eq_dp`: exact optimality of exhaustive DP pricing over all
  empty and nonempty admissible battery paths when `A_b^0 = 1`.

## Source correspondence

- Restricted master duals and reduced cost (`sec:price-guided-bpd`, `eq:reduced-cost-paper`):
  `DualMultipliers`, `adjSlotCost`, `adjPathCost`, `reducedCost`.
- Transition costs, predecessor sets, band-limited pricing, and DP recursion
  (`eq:transition-cost-paper`--`eq:pricing-dp-paper`):
  `stepAdjCost`, `adjPathCost_nonempty_eq`, `transitionCost`, `terminalCost`, `predSet`,
  `dpCostWithNhd`, `dpCost`, `dpCost_le_dpCostWithNhd`, `bandPredSet`, `bandDpCost`,
  `dpCost_le_bandDpCost`, `bandDpCost_eq_dpCost_of_card_le`, `dpCost_le_partialAdjCost`,
  `exists_partialPath_dpCost_eq`, `min_reducedCost_eq_dp`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

section PricingDP

/-- `InfSet` instance on `WithTop ℝ` returning `⊤` when no finite real element is present and
`WithTop.some (sInf (WithTop.some ⁻¹' S))` otherwise. -/
noncomputable instance instInfSetWithTopReal : InfSet (WithTop ℝ) where
  sInf S := by
    classical
    exact if (WithTop.some ⁻¹' S).Nonempty then
      WithTop.some (sInf (WithTop.some ⁻¹' S))
    else
      ⊤

/-- Dual multipliers `(alpha, beta, mu)` of the linear relaxation of the restricted path master
===
(`Section 5.3`, `eq:reduced-cost-paper`). -/
structure DualMultipliers (B C K : Type*) where
  /-- Customer-cover equality duals `alpha_k in R`. -/
  alpha : K → ℝ
  /-- One-path-per-battery equality duals `beta_b in R`. -/
  beta : B → ℝ
  /-- Nonnegative charger-capacity duals `mu_{ct} >= 0` (row multipliers `-mu_{ct} <= 0`). -/
  mu : C → ℕ → ℝ
  /-- Nonnegativity `mu_{ct} >= 0`. -/
  hMuNonneg : ∀ c t, 0 ≤ mu c t

namespace StationInstance

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

/-- Dual-adjusted charging-slot cost `w_{ct} = lambda_t * e_c + mu_{ct}` (`Section 5.4`). -/
def adjSlotCost (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    (c : C) (t : ℕ) : ℝ :=
  inst.price t * inst.energy c + duals.mu c t

lemma adjSlotCost_def (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    (c : C) (t : ℕ) :
    inst.adjSlotCost duals c t = inst.price t * inst.energy c + duals.mu c t := by
  unfold adjSlotCost; rfl

/-- Dual-adjusted path cost `tilde{C}_{bp}` excluding the constant `-beta_b` (`Section 5.4`). -/
noncomputable def adjPathCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (p : BatteryPath inst b) : ℝ :=
  inst.pathCost b p - ∑ k ∈ inst.events, duals.alpha k * (pathDelta p k : ℝ) +
    ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots, duals.mu c t * (inst.pathOcc p c t : ℝ)

lemma adjPathCost_def (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (p : BatteryPath inst b) :
    inst.adjPathCost duals b p =
      inst.pathCost b p - ∑ k ∈ inst.events, duals.alpha k * (pathDelta p k : ℝ) +
        ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots, duals.mu c t * (inst.pathOcc p c t : ℝ) := by
  unfold adjPathCost; rfl

/-- Reduced cost `bar{c}_{bp} = tilde{C}_{bp} - beta_b` (`eq:reduced-cost-paper`). -/
noncomputable def reducedCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (p : BatteryPath inst b) : ℝ :=
  inst.adjPathCost duals b p - duals.beta b

lemma reducedCost_def (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (p : BatteryPath inst b) :
    inst.reducedCost duals b p = inst.adjPathCost duals b p - duals.beta b := by
  unfold reducedCost; rfl

lemma adjPathCost_empty_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) :
    inst.adjPathCost duals b BatteryPath.empty = 0 := by
  rw [adjPathCost_def, pathCost_def]
  simp only [pathOcc_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero, pathDelta_def,
    BatteryPath.eventList_empty, List.not_mem_nil, ↓reduceIte, sub_zero, add_zero]

lemma reducedCost_empty_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) :
    inst.reducedCost duals b BatteryPath.empty = -duals.beta b := by
  rw [reducedCost_def, adjPathCost_empty_eq, zero_sub]

/-- Dual-adjusted cost of charging event `k` on charger `c` starting at slot `s`:
`sum_{t = s}^{s + tau_{kbc} - 1} w_{ct}`. -/
def stepAdjCost (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    (b : B) (k : K) (c : C) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico s (s + inst.duration k b c), inst.adjSlotCost duals c t

lemma stepAdjCost_def (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    (b : B) (k : K) (c : C) (s : ℕ) :
    inst.stepAdjCost duals b k c s =
      ∑ t ∈ Finset.Ico s (s + inst.duration k b c), inst.adjSlotCost duals c t := by
  unfold stepAdjCost; rfl

/-- Step-separable decomposition of `tilde{C}_{bp}` (`Section 5.4`): for every nonempty battery
path `p`, `adjPathCost` decomposes into the sum of `-alpha_k` over served events plus the
charging-block costs `stepAdjCost` for served events returning within `Tmax`. -/
theorem adjPathCost_nonempty_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B}
    (hInit : inst.initReady b = 1) (seq : List K) (hNonempty : seq ≠ [])
    (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (charger : K → C) (startSlot : K → ℕ)
    (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂)) :
    inst.adjPathCost duals b
      (BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
        hChainReturn hChargeValid hChain) =
      (∑ k ∈ seq.toFinset, (-duals.alpha k)) +
      ∑ k ∈ seq.toFinset,
        if inst.returnEpoch k ≤ inst.Tmax then
          inst.stepAdjCost duals b k (charger k) (startSlot k)
        else 0 := by
  let p := BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
    hChainReturn hChargeValid hChain
  have hAlphaSum :
      (∑ k ∈ inst.events, duals.alpha k * (pathDelta p k : ℝ)) =
      ∑ k ∈ seq.toFinset, duals.alpha k := by
    have hsub : seq.toFinset ⊆ inst.events := by
      intro k hk
      rw [List.mem_toFinset] at hk
      exact ((mem_compatibleEvents inst).mp (hCompat k hk)).1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [List.mem_toFinset] at hk
      rw [pathDelta_def, BatteryPath.eventList_nonempty, ite_eq_left_iff.mpr (by simp [hk])]
      simp
    · intro k _ hnot
      rw [List.mem_toFinset] at hnot
      rw [pathDelta_def, BatteryPath.eventList_nonempty, ite_eq_right_iff.mpr (by simp [hnot])]
      simp
  have hSlotSum :
      (∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
        inst.adjSlotCost duals c t * (inst.pathOcc p c t : ℝ)) =
      ∑ k ∈ seq.toFinset,
        if inst.returnEpoch k ≤ inst.Tmax then
          inst.stepAdjCost duals b k (charger k) (startSlot k)
        else 0 := by
    have h1 :
        (∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
          inst.adjSlotCost duals c t * (inst.pathOcc p c t : ℝ)) =
        ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
          ∑ k ∈ seq.toFinset,
            if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
              startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
              inst.adjSlotCost duals c t
            else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pathOcc_nonempty]
      split_ifs with hex
      · rcases hex with ⟨k₀, hk₀_seq, hk₀_ret, hk₀_c, hk₀_s1, hk₀_s2⟩
        simp only [Nat.cast_one, mul_one]
        symm
        rw [Finset.sum_eq_single k₀]
        · exact ite_eq_left_iff.mpr fun hnot ↦
            absurd ⟨hk₀_ret, hk₀_c, hk₀_s1, hk₀_s2⟩ hnot
        · intro k hk hkne
          rw [List.mem_toFinset] at hk
          exact ite_eq_right_iff.mpr fun ⟨hret, hc, hs1, hs2⟩ ↦ False.elim
            (path_block_disjoint hSorted hChargeValid hChain hk hk₀_seq hkne hret hk₀_ret
              ⟨hs1, hc ▸ hs2⟩ ⟨hk₀_s1, hk₀_c ▸ hk₀_s2⟩)
        · intro hnot
          exact absurd (List.mem_toFinset.mpr hk₀_seq) hnot
      · simp only [Nat.cast_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [List.mem_toFinset] at hk
        exact ite_eq_right_iff.mpr fun ⟨hret, hc, hs1, hs2⟩ ↦
          False.elim (hex ⟨k, hk, hret, hc, hs1, hs2⟩)
    rw [h1, Finset.sum_comm]
    have hcomm2 :
        (∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers, ∑ k ∈ seq.toFinset,
          if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
            startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
            inst.adjSlotCost duals c t
          else 0) =
        ∑ k ∈ seq.toFinset, ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
          if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
            startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
            inst.adjSlotCost duals c t
          else 0 := by
      have htk :
          (∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers, ∑ k ∈ seq.toFinset,
            if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
              startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
              inst.adjSlotCost duals c t
            else 0) =
          ∑ t ∈ inst.opSlots, ∑ k ∈ seq.toFinset, ∑ c ∈ inst.chargers,
            if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
              startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
              inst.adjSlotCost duals c t
            else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [htk, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [List.mem_toFinset] at hk
    have hinner :
        (∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
          if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
            startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then
            inst.adjSlotCost duals c t
          else 0) =
        ∑ c ∈ inst.chargers,
          ∑ t ∈ inst.opSlots,
            if inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
              t ∈ Finset.Ico (startSlot k) (startSlot k + inst.duration k b c) then
              inst.adjSlotCost duals c t
            else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Finset.mem_Ico]
    rw [hinner]
    by_cases hret : inst.returnEpoch k ≤ inst.Tmax
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hret hnot), stepAdjCost_def]
      have hv := hChargeValid k hk hret
      have hc_mem : charger k ∈ inst.chargers := (inst.mem_compatChargers.mp hv.1).1
      rw [Finset.sum_eq_single (charger k)]
      · have hsub_ico :
            Finset.Ico (startSlot k) (startSlot k + inst.duration k b (charger k)) ⊆
            inst.opSlots := by
          intro t ht
          simp only [Finset.mem_Ico] at ht
          have hfs := (inst.mem_feasibleStarts.mp hv.2).2.2
          rw [mem_opSlots]
          omega
        rw [← Finset.sum_subset hsub_ico]
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hret, rfl, ht⟩ hnot
        · intro t _ hnot
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hnot
      · intro c _ hcne
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1.symm hcne
      · intro hnot; exact absurd hc_mem hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hret)]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hret
  rw [adjPathCost_def, pathCost_def, hAlphaSum, ← hSlotSum]
  have hcombine :
      (∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
        inst.price t * inst.energy c * (inst.pathOcc p c t : ℝ)) +
      (∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
        duals.mu c t * (inst.pathOcc p c t : ℝ)) =
      ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
        inst.adjSlotCost duals c t * (inst.pathOcc p c t : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [adjSlotCost_def]
    ring
  rw [Finset.sum_neg_distrib]
  linarith

/-- Minimum dual-adjusted transition cost `phi^b_{ij}` in `WithTop R` (`eq:transition-cost-paper`),
where `top` represents `+infty` when no compatible charging block fits between `r_i` and `a_j`. -/
noncomputable def transitionCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (i j : K) : WithTop ℝ :=
  (inst.compatChargers b).inf fun c ↦
    ((inst.feasibleStarts i b c).filter (fun s ↦ s + inst.duration i b c ≤ inst.arrival j)).inf
      fun s ↦ (inst.stepAdjCost duals b i c s : WithTop ℝ)

/-- Minimum dual-adjusted terminal recharge cost `phi^b_{j,dagger}` in `WithTop R` (`Section 5.4`),
equal to the cheapest feasible recharge finishing by `Tmax` when `r_j <= Tmax` and `0` otherwise. -/
noncomputable def terminalCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (j : K) : WithTop ℝ :=
  if inst.returnEpoch j ≤ inst.Tmax then
    (inst.compatChargers b).inf fun c ↦
      (inst.feasibleStarts j b c).inf fun s ↦
        (inst.stepAdjCost duals b j c s : WithTop ℝ)
  else (0 : WithTop ℝ)

/-- Exhaustive predecessor set `E_b(j) = {i in V_b : a_i < a_j, phi^b_{ij} < +infty}`
(`Section 5.4`, `eq:544`). -/
noncomputable def predSet (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (j : K) : Finset K :=
  (inst.compatibleEvents b).filter
    (fun i ↦ inst.arrival i < inst.arrival j ∧ inst.transitionCost duals b i j ≠ ⊤)

lemma mem_predSet (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} {i j : K} :
    i ∈ inst.predSet duals b j ↔
      i ∈ inst.compatibleEvents b ∧ inst.arrival i < inst.arrival j ∧
        inst.transitionCost duals b i j ≠ ⊤ := by
  unfold predSet
  simp

/-- Dynamic-programming value function `F_b(j)` over any predecessor neighborhood
`nhd j <= E_b(j)` (`eq:pricing-dp-paper`). -/
noncomputable def dpCostWithNhd (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B)
    (nhd : K → Finset K) (hSub : ∀ j, nhd j ⊆ inst.predSet duals b j) (j : K) : WithTop ℝ :=
  ((-duals.alpha j : ℝ) : WithTop ℝ) +
    min (0 : WithTop ℝ)
      ((nhd j).attach.inf fun i ↦
        inst.dpCostWithNhd duals b nhd hSub i.1 + inst.transitionCost duals b i.1 j)
termination_by inst.arrival j
decreasing_by exact ((inst.mem_predSet duals).mp (hSub j i.2)).2.1

lemma dpCostWithNhd_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B)
    (nhd : K → Finset K) (hSub : ∀ j, nhd j ⊆ inst.predSet duals b j) (j : K) :
    inst.dpCostWithNhd duals b nhd hSub j =
      ((-duals.alpha j : ℝ) : WithTop ℝ) +
        min (0 : WithTop ℝ)
          ((nhd j).inf fun i ↦
            inst.dpCostWithNhd duals b nhd hSub i + inst.transitionCost duals b i j) := by
  rw [dpCostWithNhd]
  congr 2
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun i hi ↦ ?_
    exact Finset.inf_le (Finset.mem_attach (nhd j) ⟨i, hi⟩)
  · refine Finset.le_inf fun i _ ↦ ?_
    exact Finset.inf_le i.2

/-- Exhaustive dynamic-programming value function `F_b(j)` (`nhd = E_b`, `Section 5.4`). -/
noncomputable def dpCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (j : K) : WithTop ℝ :=
  inst.dpCostWithNhd duals b (inst.predSet duals b) (fun _ ↦ Finset.Subset.rfl) j

lemma dpCost_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (j : K) :
    inst.dpCost duals b j =
      ((-duals.alpha j : ℝ) : WithTop ℝ) +
        min (0 : WithTop ℝ)
          ((inst.predSet duals b j).inf fun i ↦
            inst.dpCost duals b i + inst.transitionCost duals b i j) := by
  unfold dpCost
  exact inst.dpCostWithNhd_eq duals b (inst.predSet duals b) (fun _ ↦ Finset.Subset.rfl) j

/-- Band-limited / sub-neighborhood upper bound (`Section 5.4`): exhaustive DP pricing `dpCost`
always achieves a value less than or equal to any restricted-neighborhood recursion
`dpCostWithNhd` (such as the `L`-element predecessor band). -/
theorem dpCost_le_dpCostWithNhd (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B)
    (nhd : K → Finset K) (hSub : ∀ j, nhd j ⊆ inst.predSet duals b j) :
    ∀ j : K, inst.dpCost duals b j ≤ inst.dpCostWithNhd duals b nhd hSub j := by
  intro j
  induction h : inst.arrival j using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rw [dpCost_eq, dpCostWithNhd_eq]
    refine add_le_add_right (min_le_min_left _ ?_) _
    refine Finset.le_inf fun i hi ↦ ?_
    have hlt : inst.arrival i < n := h ▸ ((inst.mem_predSet duals).mp (hSub j hi)).2.1
    calc
      ((inst.predSet duals b j).inf fun i' ↦
          inst.dpCost duals b i' + inst.transitionCost duals b i' j)
        ≤ inst.dpCost duals b i + inst.transitionCost duals b i j :=
          Finset.inf_le (hSub j hi)
      _ ≤ inst.dpCostWithNhd duals b nhd hSub i + inst.transitionCost duals b i j :=
          add_le_add_left (ih (inst.arrival i) hlt i rfl) _

/-- Band-limited predecessor neighborhood `N_b(j)` of size at most `L` (`Section 5.4`): retains
the `L` elements of `E_b(j)` with the largest lexicographic key `(a_i, i)` (and all of `E_b(j)`
when `|E_b(j)| <= L`). -/
noncomputable def bandPredSet [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ) (j : K) : Finset K :=
  (((inst.predSet duals b j).toList.mergeSort (fun i₁ i₂ ↦
      decide (inst.arrival i₂ < inst.arrival i₁ ∨
        (inst.arrival i₂ = inst.arrival i₁ ∧ i₂ ≤ i₁)))).take bandSize).toFinset

lemma bandPredSet_subset_predSet [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ) (j : K) :
    inst.bandPredSet duals b bandSize j ⊆ inst.predSet duals b j := by
  intro i hi
  rw [bandPredSet, List.mem_toFinset] at hi
  exact Finset.mem_toList.mp (List.mem_mergeSort.mp (List.mem_of_mem_take hi))

lemma bandPredSet_eq_predSet_of_card_le [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ) (j : K)
    (hCard : (inst.predSet duals b j).card ≤ bandSize) :
    inst.bandPredSet duals b bandSize j = inst.predSet duals b j := by
  unfold bandPredSet
  have hlen :
      ((inst.predSet duals b j).toList.mergeSort (fun i₁ i₂ ↦
        decide (inst.arrival i₂ < inst.arrival i₁ ∨
          (inst.arrival i₂ = inst.arrival i₁ ∧ i₂ ≤ i₁)))).length ≤ bandSize := by
    rw [List.length_mergeSort, Finset.length_toList]
    exact hCard
  rw [List.take_of_length_le hlen]
  ext i
  simp [List.mem_mergeSort]

/-- Band-limited dynamic-programming value function `F^{band}_b(j)` (`Section 5.4`). -/
noncomputable def bandDpCost [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ) (j : K) : WithTop ℝ :=
  inst.dpCostWithNhd duals b (inst.bandPredSet duals b bandSize)
    (inst.bandPredSet_subset_predSet duals b bandSize) j

/-- Exhaustive DP pricing lower-bounds band-limited DP pricing (`Section 5.4`). -/
theorem dpCost_le_bandDpCost [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ) (j : K) :
    inst.dpCost duals b j ≤ inst.bandDpCost duals b bandSize j :=
  inst.dpCost_le_dpCostWithNhd duals b (inst.bandPredSet duals b bandSize)
    (inst.bandPredSet_subset_predSet duals b bandSize) j

/-- When `|E_b(j)| <= L` for every event `j`, band-limited DP pricing agrees identically with
exhaustive DP pricing (`Section 5.4`). -/
theorem bandDpCost_eq_dpCost_of_card_le [LinearOrder K] (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) (bandSize : ℕ)
    (hCard : ∀ j, (inst.predSet duals b j).card ≤ bandSize) (j : K) :
    inst.bandDpCost duals b bandSize j = inst.dpCost duals b j := by
  induction h : inst.arrival j using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    unfold bandDpCost
    rw [dpCostWithNhd_eq, dpCost_eq, inst.bandPredSet_eq_predSet_of_card_le duals b bandSize j
      (hCard j)]
    congr 2
    refine Finset.inf_congr rfl fun i hi ↦ ?_
    have hlt : inst.arrival i < n := h ▸ ((inst.mem_predSet duals).mp hi).2.1
    change inst.bandDpCost duals b bandSize i + inst.transitionCost duals b i j =
      inst.dpCost duals b i + inst.transitionCost duals b i j
    rw [ih (inst.arrival i) hlt i rfl]

/-- Admissible nonempty prefix path ending at event `j in V_b`, excluding the terminal recharge
after `j` (`Section 5.4`). -/
inductive PartialBatteryPath (inst : StationInstance B C K Pool Class) (b : B) : K → Type _ where
  | single {j : K} (hj : j ∈ inst.compatibleEvents b) : PartialBatteryPath inst b j
  | extend {i j : K} (prev : PartialBatteryPath inst b i)
      (hj : j ∈ inst.compatibleEvents b)
      (hlt : inst.arrival i < inst.arrival j)
      (c : C) (hc : c ∈ inst.compatChargers b)
      (s : ℕ) (hs : s ∈ inst.feasibleStarts i b c)
      (hfin : s + inst.duration i b c ≤ inst.arrival j) :
      PartialBatteryPath inst b j

/-- Dual-adjusted cost of a `PartialBatteryPath` ending at `j`, excluding terminal recharge. -/
def partialAdjCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} :
    ∀ {j : K}, PartialBatteryPath inst b j → ℝ
  | j, .single _ => -duals.alpha j
  | j, .extend (i := i) prev _ _ c _ s _ _ =>
    inst.partialAdjCost duals prev + inst.stepAdjCost duals b i c s - duals.alpha j

lemma transitionCost_le_stepAdjCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} {i j : K}
    {c : C} (hc : c ∈ inst.compatChargers b)
    {s : ℕ} (hs : s ∈ inst.feasibleStarts i b c)
    (hfin : s + inst.duration i b c ≤ inst.arrival j) :
    inst.transitionCost duals b i j ≤ (inst.stepAdjCost duals b i c s : WithTop ℝ) := by
  unfold transitionCost
  calc
    ((inst.compatChargers b).inf fun c' ↦
        ((inst.feasibleStarts i b c').filter
          (fun s' ↦ s' + inst.duration i b c' ≤ inst.arrival j)).inf
          fun s' ↦ (inst.stepAdjCost duals b i c' s' : WithTop ℝ))
      ≤ ((inst.feasibleStarts i b c).filter
          (fun s' ↦ s' + inst.duration i b c ≤ inst.arrival j)).inf
          fun s' ↦ (inst.stepAdjCost duals b i c s' : WithTop ℝ) :=
        Finset.inf_le hc
    _ ≤ (inst.stepAdjCost duals b i c s : WithTop ℝ) :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨hs, hfin⟩)

lemma terminalCost_le_stepAdjCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} {j : K}
    (hret : inst.returnEpoch j ≤ inst.Tmax)
    {c : C} (hc : c ∈ inst.compatChargers b)
    {s : ℕ} (hs : s ∈ inst.feasibleStarts j b c) :
    inst.terminalCost duals b j ≤ (inst.stepAdjCost duals b j c s : WithTop ℝ) := by
  unfold terminalCost
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hret hnot)]
  calc
    ((inst.compatChargers b).inf fun c' ↦
        (inst.feasibleStarts j b c').inf
          fun s' ↦ (inst.stepAdjCost duals b j c' s' : WithTop ℝ))
      ≤ (inst.feasibleStarts j b c).inf
          fun s' ↦ (inst.stepAdjCost duals b j c s' : WithTop ℝ) :=
        Finset.inf_le hc
    _ ≤ (inst.stepAdjCost duals b j c s : WithTop ℝ) :=
        Finset.inf_le hs

/-- Induction in strict arrival order (`Section 5.4`): `F_b(j)` lower-bounds the adjusted cost of
every admissible nonempty prefix path ending at `j`. -/
theorem dpCost_le_partialAdjCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} {j : K}
    (P : PartialBatteryPath inst b j) :
    inst.dpCost duals b j ≤ (inst.partialAdjCost duals P : WithTop ℝ) := by
  induction P with
  | @single j _ =>
    rw [dpCost_eq, partialAdjCost]
    have h0 : min (0 : WithTop ℝ)
        ((inst.predSet duals b j).inf fun i ↦
          inst.dpCost duals b i + inst.transitionCost duals b i j) ≤ (0 : WithTop ℝ) :=
      min_le_left _ _
    calc
      ((-duals.alpha j : ℝ) : WithTop ℝ) +
          min (0 : WithTop ℝ)
            ((inst.predSet duals b j).inf fun i ↦
              inst.dpCost duals b i + inst.transitionCost duals b i j)
        ≤ ((-duals.alpha j : ℝ) : WithTop ℝ) + 0 := add_le_add_right h0 _
      _ = ((-duals.alpha j : ℝ) : WithTop ℝ) := add_zero _
  | @extend i j prev hj hlt c hc s hs hfin ih =>
    rw [dpCost_eq, partialAdjCost]
    have hi_comp : i ∈ inst.compatibleEvents b := by
      cases prev with
      | single hi => exact hi
      | extend _ hi _ _ _ _ _ _ => exact hi
    have htr_le := inst.transitionCost_le_stepAdjCost duals hc hs hfin
    have htr_ne_top : inst.transitionCost duals b i j ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top htr_le
    have hi_pred : i ∈ inst.predSet duals b j :=
      (inst.mem_predSet duals).mpr ⟨hi_comp, hlt, htr_ne_top⟩
    have hinf_le :
        ((inst.predSet duals b j).inf fun i' ↦
          inst.dpCost duals b i' + inst.transitionCost duals b i' j) ≤
        (inst.partialAdjCost duals prev : WithTop ℝ) +
          (inst.stepAdjCost duals b i c s : WithTop ℝ) :=
      le_trans (Finset.inf_le hi_pred) (add_le_add ih htr_le)
    have hmin_le := le_trans (min_le_right (0 : WithTop ℝ) _) hinf_le
    calc
      ((-duals.alpha j : ℝ) : WithTop ℝ) +
          min (0 : WithTop ℝ)
            ((inst.predSet duals b j).inf fun i' ↦
              inst.dpCost duals b i' + inst.transitionCost duals b i' j)
        ≤ ((-duals.alpha j : ℝ) : WithTop ℝ) +
            ((inst.partialAdjCost duals prev : WithTop ℝ) +
              (inst.stepAdjCost duals b i c s : WithTop ℝ)) :=
          add_le_add_right hmin_le _
      _ = ((inst.partialAdjCost duals prev + inst.stepAdjCost duals b i c s -
            duals.alpha j : ℝ) : WithTop ℝ) := by
          norm_cast
          ring

/-- Attainability (`Section 5.4`): whenever `F_b(j) < +infty`, there exists an admissible nonempty
prefix path `P` ending at `j` whose adjusted cost equals `F_b(j)`. -/
theorem exists_partialPath_dpCost_eq (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) {b : B} :
    ∀ {j : K}, j ∈ inst.compatibleEvents b → inst.dpCost duals b j ≠ ⊤ →
      ∃ P : PartialBatteryPath inst b j,
        (inst.partialAdjCost duals P : WithTop ℝ) = inst.dpCost duals b j := by
  intro j
  induction h : inst.arrival j using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    intro hj hne_top
    rw [dpCost_eq] at hne_top ⊢
    set S := inst.predSet duals b j
    set M := S.inf fun i ↦ inst.dpCost duals b i + inst.transitionCost duals b i j
    by_cases hM_nonneg : (0 : WithTop ℝ) ≤ M
    · refine ⟨PartialBatteryPath.single hj, ?_⟩
      rw [partialAdjCost, min_eq_left hM_nonneg, add_zero]
    · have hM_lt : M < (0 : WithTop ℝ) := lt_of_not_ge hM_nonneg
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [M, hemp] at hM_lt
      obtain ⟨i₀, hi₀_S, hi₀_eq⟩ := Finset.exists_mem_eq_inf S hSne
        (fun i ↦ inst.dpCost duals b i + inst.transitionCost duals b i j)
      change M = inst.dpCost duals b i₀ + inst.transitionCost duals b i₀ j at hi₀_eq
      have hi₀_prop := (inst.mem_predSet duals).mp hi₀_S
      have hlt_n : inst.arrival i₀ < n := h ▸ hi₀_prop.2.1
      have hsum_ne_top :
          inst.dpCost duals b i₀ + inst.transitionCost duals b i₀ j ≠ ⊤ := by
        rw [← hi₀_eq]
        exact ne_top_of_lt hM_lt
      have hdp_ne_top : inst.dpCost duals b i₀ ≠ ⊤ :=
        fun htop ↦ hsum_ne_top (by simp [htop])
      obtain ⟨P₀, hP₀⟩ := ih (inst.arrival i₀) hlt_n rfl hi₀_prop.1 hdp_ne_top
      have htr_ne_top : inst.transitionCost duals b i₀ j ≠ ⊤ := hi₀_prop.2.2
      have hCne : (inst.compatChargers b).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [transitionCost, hemp] at htr_ne_top
      obtain ⟨c₀, hc₀, hc₀_eq⟩ := Finset.exists_mem_eq_inf (inst.compatChargers b) hCne
        (fun c ↦ ((inst.feasibleStarts i₀ b c).filter
          (fun s ↦ s + inst.duration i₀ b c ≤ inst.arrival j)).inf
          fun s ↦ (inst.stepAdjCost duals b i₀ c s : WithTop ℝ))
      let F₀ := (inst.feasibleStarts i₀ b c₀).filter
        (fun s ↦ s + inst.duration i₀ b c₀ ≤ inst.arrival j)
      have hF₀ne : F₀.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply htr_ne_top
        simp [transitionCost, hc₀_eq, F₀, hemp]
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_inf F₀ hF₀ne
        (fun s ↦ (inst.stepAdjCost duals b i₀ c₀ s : WithTop ℝ))
      rw [Finset.mem_filter] at hs₀
      refine ⟨PartialBatteryPath.extend P₀ hj hi₀_prop.2.1 c₀ hc₀ s₀ hs₀.1 hs₀.2, ?_⟩
      rw [partialAdjCost, min_eq_right (le_of_lt hM_lt), hi₀_eq, ← hP₀]
      have htr_val :
          inst.transitionCost duals b i₀ j =
          (inst.stepAdjCost duals b i₀ c₀ s₀ : WithTop ℝ) := by
        unfold transitionCost
        rw [hc₀_eq, hs₀_eq]
      rw [htr_val]
      norm_cast
      ring

private def PartialBatteryPath.toList {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K}, PartialBatteryPath inst b j → List K
  | j, .single _ => [j]
  | j, .extend prev _ _ _ _ _ _ _ => prev.toList ++ [j]

private def PartialBatteryPath.toCharger {inst : StationInstance B C K Pool Class} {b : B}
    (cTerm : C) : ∀ {j : K}, PartialBatteryPath inst b j → K → C
  | _, .single _ => fun _ ↦ cTerm
  | _, .extend (i := i) prev _ _ c _ _ _ _ =>
    fun x ↦ if x = i then c else prev.toCharger cTerm x

private def PartialBatteryPath.toStart {inst : StationInstance B C K Pool Class} {b : B}
    (sTerm : ℕ) : ∀ {j : K}, PartialBatteryPath inst b j → K → ℕ
  | _, .single _ => fun _ ↦ sTerm
  | _, .extend (i := i) prev _ _ _ _ s _ _ =>
    fun x ↦ if x = i then s else prev.toStart sTerm x

private lemma PartialBatteryPath.toList_ne_nil {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j), P.toList ≠ []
  | _, .single _ => List.cons_ne_nil _ _
  | _, .extend _ _ _ _ _ _ _ _ => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

private lemma PartialBatteryPath.mem_toList_arrival_le
    {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j) {k : K},
      k ∈ P.toList → inst.arrival k ≤ inst.arrival j ∧ k ∈ inst.compatibleEvents b
  | _, .single hj, k, hk => by
    simp only [PartialBatteryPath.toList, List.mem_singleton] at hk
    subst hk
    exact ⟨le_rfl, hj⟩
  | _, .extend prev hj hlt _ _ _ _ _, k, hk => by
    simp only [PartialBatteryPath.toList, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · have ih := prev.mem_toList_arrival_le hk
      exact ⟨le_trans ih.1 (le_of_lt hlt), ih.2⟩
    · exact ⟨le_rfl, hj⟩

private lemma PartialBatteryPath.toList_pairwise
    {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j),
      P.toList.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂)
  | _, .single _ => List.pairwise_singleton _ _
  | _, .extend prev _ hlt _ _ _ _ _ => by
    rw [PartialBatteryPath.toList, List.pairwise_append]
    refine ⟨prev.toList_pairwise, List.pairwise_singleton _ _, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    simp only [List.mem_singleton] at hk₂
    subst hk₂
    exact lt_of_le_of_lt (prev.mem_toList_arrival_le hk₁).1 hlt

private lemma PartialBatteryPath.last_mem_toList
    {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j), j ∈ P.toList
  | _, .single _ => by simp [PartialBatteryPath.toList]
  | _, .extend _ _ _ _ _ _ _ _ => by simp [PartialBatteryPath.toList]

private def PartialBatteryPath.prefixList {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K}, PartialBatteryPath inst b j → List K
  | _, .single _ => []
  | _, .extend prev _ _ _ _ _ _ _ => prev.toList

private lemma PartialBatteryPath.toList_eq_prefixList_append
    {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j), P.toList = P.prefixList ++ [j]
  | _, .single _ => rfl
  | _, .extend _ _ _ _ _ _ _ _ => rfl

private lemma PartialBatteryPath.mem_prefixList_arrival_lt
    {inst : StationInstance B C K Pool Class} {b : B} :
    ∀ {j : K} (P : PartialBatteryPath inst b j) {x : K},
      x ∈ P.prefixList → inst.arrival x < inst.arrival j
  | _, .single _, _, hx => by cases hx
  | _, .extend prev _ hlt _ _ _ _ _, _, hx =>
    lt_of_le_of_lt (prev.mem_toList_arrival_le hx).1 hlt

private lemma PartialBatteryPath.toCharger_toStart_of_notMem_prefixList
    {inst : StationInstance B C K Pool Class} {b : B}
    (cTerm : C) (sTerm : ℕ) :
    ∀ {j : K} (P : PartialBatteryPath inst b j) (x : K),
      (∀ z ∈ P.prefixList, x ≠ z) →
      P.toCharger cTerm x = cTerm ∧ P.toStart sTerm x = sTerm
  | _, .single _, _, _ => ⟨rfl, rfl⟩
  | _, .extend (i := i) prev _ _ _ _ _ _ _, x, hx => by
    have hxi : x ≠ i := hx i prev.last_mem_toList
    simp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
    exact prev.toCharger_toStart_of_notMem_prefixList cTerm sTerm x
      (fun z hz ↦ hx z (by
        simp only [PartialBatteryPath.prefixList, prev.toList_eq_prefixList_append,
          List.mem_append]
        exact Or.inl hz))

private lemma PartialBatteryPath.toCharger_toStart_last
    {inst : StationInstance B C K Pool Class} {b : B}
    (cTerm : C) (sTerm : ℕ) {j : K} (P : PartialBatteryPath inst b j) :
    P.toCharger cTerm j = cTerm ∧ P.toStart sTerm j = sTerm :=
  P.toCharger_toStart_of_notMem_prefixList cTerm sTerm j
    (fun _ hz heq ↦ Nat.ne_of_lt (P.mem_prefixList_arrival_lt hz) (congrArg inst.arrival heq.symm))

private lemma PartialBatteryPath.toBatteryPath_of_partial
    (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    {b : B} (hInit : inst.initReady b = 1) :
    ∀ {j : K} (P : PartialBatteryPath inst b j)
      (cTerm : C) (sTerm : ℕ),
      (inst.returnEpoch j ≤ inst.Tmax →
        cTerm ∈ inst.compatChargers b ∧ sTerm ∈ inst.feasibleStarts j b cTerm) →
      ∃ p : BatteryPath inst b,
        inst.adjPathCost duals b p =
          inst.partialAdjCost duals P +
          if inst.returnEpoch j ≤ inst.Tmax then inst.stepAdjCost duals b j cTerm sTerm else 0 := by
  intro j P cTerm sTerm hTerm
  have hChains :
      ∀ {k : K} (Q : PartialBatteryPath inst b k),
        Q.toList.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax) ∧
        (∀ x ∈ Q.toList, x ≠ k →
          Q.toCharger cTerm x ∈ inst.compatChargers b ∧
          Q.toStart sTerm x ∈ inst.feasibleStarts x b (Q.toCharger cTerm x)) ∧
        Q.toList.IsChain (fun k₁ k₂ ↦
          Q.toStart sTerm k₁ + inst.duration k₁ b (Q.toCharger cTerm k₁) ≤ inst.arrival k₂) := by
    intro k Q
    induction Q with
    | single _ =>
      refine ⟨List.isChain_singleton _, fun x hx hne ↦ ?_, List.isChain_singleton _⟩
      simp only [PartialBatteryPath.toList, List.mem_singleton] at hx
      exact absurd hx hne
    | @extend i m prev hm hlt c hc s hs hfin ih =>
      rcases ih with ⟨hCR, hCV, hCh⟩
      have hret_i : inst.returnEpoch i ≤ inst.Tmax := by
        have hv := (inst.mem_feasibleStarts.mp hs).2.1
        have hcomp := (mem_compatibleEvents inst).mp hm
        have hm_arr := inst.hArrival m hcomp.1
        have hcomp_i := (mem_compatibleEvents inst).mp
          (prev.mem_toList_arrival_le prev.last_mem_toList).2
        have hdur := inst.hDuration i hcomp_i.1 b (inst.mem_compatBatteries.mp hcomp.2).1
          c (inst.mem_compatChargers.mp hc).1
        omega
      have hgetLast : prev.toList.getLast? = some i := by
        cases prev with
        | single _ => rfl
        | extend _ _ _ _ _ _ _ _ => simp [PartialBatteryPath.toList]
      refine ⟨?_, ?_, ?_⟩
      · rw [PartialBatteryPath.toList, List.isChain_append]
        refine ⟨hCR, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        injection hy with hy
        subst hy
        rw [hgetLast] at hx
        injection hx with hx
        subst hx
        exact hret_i
      · intro x hx hne
        simp only [PartialBatteryPath.toList, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · simp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart]
          by_cases hxi : x = i
          · subst hxi
            simp only [↓reduceIte]
            exact ⟨hc, hs⟩
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
            exact hCV x hx hxi
        · exact absurd rfl hne
      · rw [PartialBatteryPath.toList, List.isChain_append]
        refine ⟨?_, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        · rw [List.isChain_iff_getElem] at hCh ⊢
          intro idx hidx
          have hstep := hCh idx hidx
          have hy_mem : prev.toList[idx + 1] ∈ prev.toList := List.getElem_mem _
          have hxi : prev.toList[idx] ≠ i := by
            intro hxi
            have hy_le := (prev.mem_toList_arrival_le hy_mem).1
            have hlt_pw : inst.arrival prev.toList[idx] < inst.arrival prev.toList[idx + 1] :=
              (List.pairwise_iff_getElem.mp prev.toList_pairwise)
                idx (idx + 1) (by omega) hidx (Nat.lt_succ_self idx)
            rw [hxi] at hlt_pw
            omega
          simp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
          exact hstep
        · injection hy with hy
          subst hy
          rw [hgetLast] at hx
          injection hx with hx
          subst hx
          simp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart, ↓reduceIte]
          exact hfin
  obtain ⟨hCR, hCV, hCh⟩ := hChains P
  have hChargeValid : ∀ k ∈ P.toList, inst.returnEpoch k ≤ inst.Tmax →
      P.toCharger cTerm k ∈ inst.compatChargers b ∧
      P.toStart sTerm k ∈ inst.feasibleStarts k b (P.toCharger cTerm k) := by
    intro k hk hret
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨hcT, hsT⟩ := P.toCharger_toStart_last cTerm sTerm
      rw [hcT, hsT]
      exact hTerm hret
    · exact hCV k hk hkj
  let p := BatteryPath.nonempty hInit P.toList P.toList_ne_nil
    (fun k hk ↦ (P.mem_toList_arrival_le hk).2) P.toList_pairwise
    (P.toCharger cTerm) (P.toStart sTerm) hCR hChargeValid hCh
  refine ⟨p, ?_⟩
  rw [adjPathCost_nonempty_eq]
  have hNodup : P.toList.Nodup :=
    P.toList_pairwise.imp (fun h heq ↦ Nat.ne_of_lt h (congrArg inst.arrival heq))
  have hsum_eq :
      ∀ (f : K → ℝ), (∑ k ∈ P.toList.toFinset, f k) = (P.toList.map f).sum := by
    intro f
    rw [← List.sum_toFinset _ hNodup]
  rw [hsum_eq, hsum_eq]
  have hind :
      ∀ {k : K} (Q : PartialBatteryPath inst b k),
        (Q.toList.map (fun x ↦ -duals.alpha x)).sum +
        (Q.toList.map (fun x ↦
          if inst.returnEpoch x ≤ inst.Tmax then
            inst.stepAdjCost duals b x (Q.toCharger cTerm x) (Q.toStart sTerm x)
          else 0)).sum =
        inst.partialAdjCost duals Q +
        if inst.returnEpoch k ≤ inst.Tmax then
          inst.stepAdjCost duals b k cTerm sTerm
        else 0 := by
    intro k Q
    induction Q with
    | @single m hm =>
      obtain ⟨hcT, hsT⟩ :=
        (PartialBatteryPath.single (inst := inst) (b := b) hm).toCharger_toStart_last cTerm sTerm
      simp only [PartialBatteryPath.toList, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, partialAdjCost, hcT, hsT]
    | @extend i m prev hm hlt c hc s hs hfin ih =>
      have hret_i : inst.returnEpoch i ≤ inst.Tmax := by
        have hv := (inst.mem_feasibleStarts.mp hs).2.1
        have hcomp := (mem_compatibleEvents inst).mp hm
        have hm_arr := inst.hArrival m hcomp.1
        have hcomp_i := (mem_compatibleEvents inst).mp
          (prev.mem_toList_arrival_le prev.last_mem_toList).2
        have hdur := inst.hDuration i hcomp_i.1 b (inst.mem_compatBatteries.mp hcomp.2).1
          c (inst.mem_compatChargers.mp hc).1
        omega
      have hprev_split :
          (prev.toList.map (fun x ↦
            if inst.returnEpoch x ≤ inst.Tmax then
              inst.stepAdjCost duals b x
                ((PartialBatteryPath.extend prev hm hlt c hc s hs hfin).toCharger cTerm x)
                ((PartialBatteryPath.extend prev hm hlt c hc s hs hfin).toStart sTerm x)
            else 0)).sum =
          (prev.prefixList.map (fun x ↦
            if inst.returnEpoch x ≤ inst.Tmax then
              inst.stepAdjCost duals b x (prev.toCharger cTerm x) (prev.toStart sTerm x)
            else 0)).sum +
          inst.stepAdjCost duals b i c s := by
        conv_lhs => rw [prev.toList_eq_prefixList_append]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        congr 1
        · refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
          have hxi : x ≠ i := fun h ↦
            Nat.ne_of_lt (prev.mem_prefixList_arrival_lt hx) (congrArg inst.arrival h)
          dsimp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
        · dsimp only [PartialBatteryPath.toCharger, PartialBatteryPath.toStart]
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hret_i hnot)]
      have hih_split :
          (prev.prefixList.map (fun x ↦ -duals.alpha x)).sum + (-duals.alpha i) +
          (prev.prefixList.map (fun x ↦
            if inst.returnEpoch x ≤ inst.Tmax then
              inst.stepAdjCost duals b x (prev.toCharger cTerm x) (prev.toStart sTerm x)
            else 0)).sum =
          inst.partialAdjCost duals prev := by
        rw [prev.toList_eq_prefixList_append, List.map_append, List.sum_append,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_singleton, List.sum_singleton] at ih
        obtain ⟨hcT, hsT⟩ := prev.toCharger_toStart_last cTerm sTerm
        rw [hcT, hsT, ite_eq_left_iff.mpr (fun hnot ↦ absurd hret_i hnot)] at ih
        linarith
      simp only [PartialBatteryPath.toList, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, partialAdjCost]
      conv_lhs =>
        arg 1
        rw [prev.toList_eq_prefixList_append, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      obtain ⟨hcT, hsT⟩ :=
        (PartialBatteryPath.extend prev hm hlt c hc s hs hfin).toCharger_toStart_last cTerm sTerm
      rw [hcT, hsT, hprev_split]
      linarith
  exact hind P

private lemma batteryPath_to_partial
    (inst : StationInstance B C K Pool Class) (duals : DualMultipliers B C K)
    {b : B} (seq : List K) (hNonempty : seq ≠ [])
    (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (charger : K → C) (startSlot : K → ℕ)
    (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂)) :
    ∃ (j : K) (_ : j ∈ seq) (_ : j ∈ inst.compatibleEvents b)
      (P : PartialBatteryPath inst b j),
      (seq.map (fun x ↦ -duals.alpha x)).sum +
      (seq.map (fun x ↦
        if inst.returnEpoch x ≤ inst.Tmax then
          inst.stepAdjCost duals b x (charger x) (startSlot x)
        else 0)).sum =
      inst.partialAdjCost duals P +
      if inst.returnEpoch j ≤ inst.Tmax then
        inst.stepAdjCost duals b j (charger j) (startSlot j)
      else 0 := by
  have haux :
      ∀ (pref : List K) (j : K),
        (∀ k ∈ pref ++ [j], k ∈ inst.compatibleEvents b) →
        (pref ++ [j]).Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) →
        (pref ++ [j]).IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax) →
        (∀ k ∈ pref ++ [j], inst.returnEpoch k ≤ inst.Tmax →
          charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k)) →
        (pref ++ [j]).IsChain (fun k₁ k₂ ↦
          startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂) →
        ∃ (hj : j ∈ inst.compatibleEvents b) (P : PartialBatteryPath inst b j),
          ((pref ++ [j]).map (fun x ↦ -duals.alpha x)).sum +
          ((pref ++ [j]).map (fun x ↦
            if inst.returnEpoch x ≤ inst.Tmax then
              inst.stepAdjCost duals b x (charger x) (startSlot x)
            else 0)).sum =
          inst.partialAdjCost duals P +
          if inst.returnEpoch j ≤ inst.Tmax then
            inst.stepAdjCost duals b j (charger j) (startSlot j)
          else 0 := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro j hC _ _ _ _
      have hj : j ∈ inst.compatibleEvents b := hC j (by simp)
      refine ⟨hj, PartialBatteryPath.single hj, ?_⟩
      simp only [List.nil_append, List.map_singleton, List.sum_singleton, partialAdjCost]
    | append_singleton pref' i ih =>
      intro j hC hS hCR hCV hCh
      rw [List.pairwise_append] at hS
      rw [List.isChain_append] at hCR hCh
      have hlast_i : i ∈ (pref' ++ [i]).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hhead_j : j ∈ ([j] : List K).head? := rfl
      have hret_i : inst.returnEpoch i ≤ inst.Tmax := hCR.2.2 i hlast_i j hhead_j
      have hfin_ij : startSlot i + inst.duration i b (charger i) ≤ inst.arrival j :=
        hCh.2.2 i hlast_i j hhead_j
      have hlt_ij : inst.arrival i < inst.arrival j := hS.2.2 i (by simp) j (by simp)
      obtain ⟨hi_comp, P₀, hP₀⟩ := ih i
        (fun k hk ↦ hC k (List.mem_append_left _ hk))
        hS.1 hCR.1
        (fun k hk hret ↦ hCV k (List.mem_append_left _ hk) hret)
        hCh.1
      have hcv_i := hCV i (List.mem_append_left _ (by simp)) hret_i
      have hj_comp : j ∈ inst.compatibleEvents b := hC j (by simp)
      refine ⟨hj_comp, PartialBatteryPath.extend P₀ hj_comp hlt_ij
        (charger i) hcv_i.1 (startSlot i) hcv_i.2 hfin_ij, ?_⟩
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        partialAdjCost] at hP₀ ⊢
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hret_i hnot)] at hP₀ ⊢
      linarith
  obtain ⟨pref, j, rfl⟩ : ∃ pref j, seq = pref ++ [j] := by
    induction seq using List.reverseRecOn with
    | nil => exact absurd rfl hNonempty
    | append_singleton pref j _ => exact ⟨pref, j, rfl⟩
  obtain ⟨hj, P, hP⟩ := haux pref j hCompat hSorted hChainReturn hChargeValid hChain
  exact ⟨j, by simp, hj, P, hP⟩

/-- Minimum reduced cost over all empty and nonempty admissible battery paths computed by the
exhaustive dynamic program (`Section 5.4`, `eq:pricing-dp-paper`):
`min { min_{j in V_b} [F_b(j) + phi^b_{j,dagger}], 0 } - beta_b`. -/
noncomputable def minDpReducedCost (inst : StationInstance B C K Pool Class)
    (duals : DualMultipliers B C K) (b : B) : WithTop ℝ :=
  min ((inst.compatibleEvents b).inf fun j ↦
        inst.dpCost duals b j + inst.terminalCost duals b j) (0 : WithTop ℝ) +
    ((-duals.beta b : ℝ) : WithTop ℝ)

/-- Exact DP pricing optimality (`Section 5.4`, `eq:pricing-dp-paper`): when `A_b^0 = 1`, the
exhaustive dynamic-programming value `minDpReducedCost` lower-bounds the reduced cost of every
admissible battery path (both empty and nonempty) and is attained by an admissible battery path. -/
theorem min_reducedCost_eq_dp (inst : StationInstance B C K Pool Class) [Nonempty C]
    (duals : DualMultipliers B C K) {b : B} (hInit : inst.initReady b = 1) :
    (∀ p : BatteryPath inst b,
      inst.minDpReducedCost duals b ≤ (inst.reducedCost duals b p : WithTop ℝ)) ∧
    (∃ p : BatteryPath inst b,
      (inst.reducedCost duals b p : WithTop ℝ) = inst.minDpReducedCost duals b) := by
  classical
  constructor
  · intro p
    cases p with
    | empty =>
      rw [reducedCost_empty_eq, minDpReducedCost]
      have hmin : min ((inst.compatibleEvents b).inf fun j ↦
          inst.dpCost duals b j + inst.terminalCost duals b j) (0 : WithTop ℝ) ≤ (0 : WithTop ℝ) :=
        min_le_right _ _
      calc
        min ((inst.compatibleEvents b).inf fun j ↦
              inst.dpCost duals b j + inst.terminalCost duals b j) (0 : WithTop ℝ) +
            ((-duals.beta b : ℝ) : WithTop ℝ)
          ≤ (0 : WithTop ℝ) + ((-duals.beta b : ℝ) : WithTop ℝ) := add_le_add_left hmin _
        _ = ((-duals.beta b : ℝ) : WithTop ℝ) := zero_add _
    | nonempty _ seq hNonempty hCompat hSorted charger startSlot hChainReturn hChargeValid hChain =>
      obtain ⟨j, hj_mem, hj, P, hP⟩ := batteryPath_to_partial inst duals seq hNonempty
        hCompat hSorted charger startSlot hChainReturn hChargeValid hChain
      have hNodup : seq.Nodup :=
        hSorted.imp (fun h heq ↦ Nat.ne_of_lt h (congrArg inst.arrival heq))
      have hsum_eq :
          ∀ (f : K → ℝ), (∑ k ∈ seq.toFinset, f k) = (seq.map f).sum := by
        intro f
        rw [← List.sum_toFinset _ hNodup]
      have hadj_eq :
          inst.adjPathCost duals b
            (BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
              hChainReturn hChargeValid hChain) =
          inst.partialAdjCost duals P +
          if inst.returnEpoch j ≤ inst.Tmax then
            inst.stepAdjCost duals b j (charger j) (startSlot j)
          else 0 := by
        rw [adjPathCost_nonempty_eq, hsum_eq, hsum_eq, hP]
      have hdp_le := inst.dpCost_le_partialAdjCost duals P
      have hterm_le :
          inst.terminalCost duals b j ≤
            ((if inst.returnEpoch j ≤ inst.Tmax then
              inst.stepAdjCost duals b j (charger j) (startSlot j)
            else 0 : ℝ) : WithTop ℝ) := by
        by_cases hret : inst.returnEpoch j ≤ inst.Tmax
        · simp only [hret, ↓reduceIte]
          have hcv := hChargeValid j hj_mem hret
          exact inst.terminalCost_le_stepAdjCost duals hret hcv.1 hcv.2
        · simp only [terminalCost, hret, ↓reduceIte]
          exact le_rfl
      have htot_le :
          ((inst.compatibleEvents b).inf fun j' ↦
              inst.dpCost duals b j' + inst.terminalCost duals b j') ≤
            (inst.adjPathCost duals b
              (BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
                hChainReturn hChargeValid hChain) : WithTop ℝ) := by
        rw [hadj_eq]
        calc
          ((inst.compatibleEvents b).inf fun j' ↦
              inst.dpCost duals b j' + inst.terminalCost duals b j')
            ≤ inst.dpCost duals b j + inst.terminalCost duals b j := Finset.inf_le hj
          _ ≤ (inst.partialAdjCost duals P : WithTop ℝ) +
              ((if inst.returnEpoch j ≤ inst.Tmax then
                inst.stepAdjCost duals b j (charger j) (startSlot j)
              else 0 : ℝ) : WithTop ℝ) := add_le_add hdp_le hterm_le
          _ = ((inst.partialAdjCost duals P +
                if inst.returnEpoch j ≤ inst.Tmax then
                  inst.stepAdjCost duals b j (charger j) (startSlot j)
                else 0 : ℝ) : WithTop ℝ) := by norm_cast
      rw [reducedCost_def, minDpReducedCost]
      have hmin_le := le_trans (min_le_left _ (0 : WithTop ℝ)) htot_le
      calc
        min ((inst.compatibleEvents b).inf fun j' ↦
              inst.dpCost duals b j' + inst.terminalCost duals b j') (0 : WithTop ℝ) +
            ((-duals.beta b : ℝ) : WithTop ℝ)
          ≤ (inst.adjPathCost duals b _ : WithTop ℝ) + ((-duals.beta b : ℝ) : WithTop ℝ) :=
            add_le_add_left hmin_le _
        _ = ((inst.adjPathCost duals b _ - duals.beta b : ℝ) : WithTop ℝ) := by
            norm_cast
  · set M := (inst.compatibleEvents b).inf fun j ↦
      inst.dpCost duals b j + inst.terminalCost duals b j
    by_cases hM_nonneg : (0 : WithTop ℝ) ≤ M
    · refine ⟨BatteryPath.empty, ?_⟩
      rw [reducedCost_empty_eq, minDpReducedCost, min_eq_right hM_nonneg, zero_add]
    · have hM_lt : M < (0 : WithTop ℝ) := lt_of_not_ge hM_nonneg
      have hVne : (inst.compatibleEvents b).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [M, hemp] at hM_lt
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf (inst.compatibleEvents b) hVne
        (fun j ↦ inst.dpCost duals b j + inst.terminalCost duals b j)
      change M = inst.dpCost duals b j₀ + inst.terminalCost duals b j₀ at hj₀_eq
      have hsum_ne_top :
          inst.dpCost duals b j₀ + inst.terminalCost duals b j₀ ≠ ⊤ := by
        rw [← hj₀_eq]
        exact ne_top_of_lt hM_lt
      have hdp_ne_top : inst.dpCost duals b j₀ ≠ ⊤ :=
        fun htop ↦ hsum_ne_top (by simp [htop])
      have hterm_ne_top : inst.terminalCost duals b j₀ ≠ ⊤ :=
        fun htop ↦ hsum_ne_top (by simp [htop])
      obtain ⟨P₀, hP₀⟩ := inst.exists_partialPath_dpCost_eq duals hj₀ hdp_ne_top
      have hex_term :
          ∃ (cTerm : C) (sTerm : ℕ),
            (inst.returnEpoch j₀ ≤ inst.Tmax →
              cTerm ∈ inst.compatChargers b ∧ sTerm ∈ inst.feasibleStarts j₀ b cTerm) ∧
            ((if inst.returnEpoch j₀ ≤ inst.Tmax then
              inst.stepAdjCost duals b j₀ cTerm sTerm else 0 : ℝ) : WithTop ℝ) =
              inst.terminalCost duals b j₀ := by
        by_cases hret : inst.returnEpoch j₀ ≤ inst.Tmax
        · have hCne : (inst.compatChargers b).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [terminalCost, hret, hemp] at hterm_ne_top
          obtain ⟨c₀, hc₀, hc₀_eq⟩ := Finset.exists_mem_eq_inf (inst.compatChargers b) hCne
            (fun c ↦ (inst.feasibleStarts j₀ b c).inf
              fun s ↦ (inst.stepAdjCost duals b j₀ c s : WithTop ℝ))
          have hFne : (inst.feasibleStarts j₀ b c₀).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hterm_ne_top
            simp [terminalCost, hret, hc₀_eq, hemp]
          obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_inf (inst.feasibleStarts j₀ b c₀) hFne
            (fun s ↦ (inst.stepAdjCost duals b j₀ c₀ s : WithTop ℝ))
          refine ⟨c₀, s₀, fun _ ↦ ⟨hc₀, hs₀⟩, ?_⟩
          simp only [terminalCost, hret, ↓reduceIte, hc₀_eq, hs₀_eq]
        · refine ⟨Classical.arbitrary C, 0, fun h ↦ absurd h hret, ?_⟩
          simp only [terminalCost, hret, ↓reduceIte, WithTop.coe_zero]
      obtain ⟨cTerm, sTerm, hTerm, hTermVal⟩ := hex_term
      obtain ⟨p, hp⟩ := P₀.toBatteryPath_of_partial inst duals hInit cTerm sTerm hTerm
      refine ⟨p, ?_⟩
      rw [reducedCost_def, hp, minDpReducedCost, min_eq_left (le_of_lt hM_lt), hj₀_eq]
      have hadj_top :
          ((inst.partialAdjCost duals P₀ +
              if inst.returnEpoch j₀ ≤ inst.Tmax then
                inst.stepAdjCost duals b j₀ cTerm sTerm
              else 0 : ℝ) : WithTop ℝ) =
          inst.dpCost duals b j₀ + inst.terminalCost duals b j₀ := by
        rw [← hP₀, ← hTermVal]
        norm_cast
      calc
        ((inst.partialAdjCost duals P₀ +
            (if inst.returnEpoch j₀ ≤ inst.Tmax then
              inst.stepAdjCost duals b j₀ cTerm sTerm
            else 0) - duals.beta b : ℝ) : WithTop ℝ)
          = ((inst.partialAdjCost duals P₀ +
              if inst.returnEpoch j₀ ≤ inst.Tmax then
                inst.stepAdjCost duals b j₀ cTerm sTerm
              else 0 : ℝ) : WithTop ℝ) + ((-duals.beta b : ℝ) : WithTop ℝ) := by
              norm_cast
        _ = inst.dpCost duals b j₀ + inst.terminalCost duals b j₀ +
              ((-duals.beta b : ℝ) : WithTop ℝ) := by rw [hadj_top]

/-- Infimum formulation of exact DP pricing (`Section 5.4`, `eq:pricing-dp-paper`). -/
theorem minDpReducedCost_eq_sInf_reducedCost (inst : StationInstance B C K Pool Class) [Nonempty C]
    (duals : DualMultipliers B C K) {b : B} (hInit : inst.initReady b = 1) :
    inst.minDpReducedCost duals b =
      sInf {z : WithTop ℝ | ∃ p : BatteryPath inst b,
        z = (inst.reducedCost duals b p : WithTop ℝ)} := by
  obtain ⟨hLB, p₀, hp₀⟩ := inst.min_reducedCost_eq_dp duals hInit
  rw [← hp₀]
  dsimp only [InfSet.sInf]
  split_ifs with h
  · apply congrArg WithTop.some
    apply le_antisymm
    · refine le_csInf ⟨inst.reducedCost duals b p₀, p₀, rfl⟩ ?_
      rintro r ⟨p, hp⟩
      have hle := hp₀ ▸ hLB p
      rw [← hp] at hle
      change (inst.reducedCost duals b p₀ : WithTop ℝ) ≤ (r : WithTop ℝ) at hle
      exact_mod_cast hle
    · refine csInf_le ⟨inst.reducedCost duals b p₀, ?_⟩ ⟨p₀, rfl⟩
      rintro r ⟨p, hp⟩
      have hle := hp₀ ▸ hLB p
      rw [← hp] at hle
      change (inst.reducedCost duals b p₀ : WithTop ℝ) ≤ (r : WithTop ℝ) at hle
      exact_mod_cast hle
  · exfalso
    exact h ⟨inst.reducedCost duals b p₀, p₀, rfl⟩

end StationInstance

end PricingDP

end Papers.arxiv_2607_23922
