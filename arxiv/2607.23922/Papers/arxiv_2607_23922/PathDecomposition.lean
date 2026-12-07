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

public import Papers.arxiv_2607_23922.Reduction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Battery-Path Reformulation and Set-Partitioning Master Problem

This module formalizes physical battery paths, the Dantzig--Wolfe set-partitioning master
problem, and the restricted path master with artificial cover variables of Cho, Cho, Lee, Sim, and
Seo (`arXiv:2607.23922v2`, Sections 5.1--5.3), proving exact equivalence with Models R and F.

## Main declarations

- `StationInstance.compatibleEvents`: event compatibility set `V_b = {k in K : (k, b) in Y}`.
- `StationInstance.BatteryPath`: feasible complete physical history for a battery `b`.
- `StationInstance.pathDelta`, `StationInstance.pathOcc`, `StationInstance.pathCost`:
  event-coverage indicator `delta_{bpk}`, charger-slot occupancy indicator `q_{bpct}`, and path
  energy cost `C_{bp}`.
- `StationInstance.IsFeasiblePathMaster`, `StationInstance.pathMasterObj`: set-partitioning path
  master problem (`prob:path-master-paper`).
- `StationInstance.IsFeasibleRestrictedMaster`, `StationInstance.restrictedMasterObj`,
  `StationInstance.restrictedMaster_to_pathMaster_of_zero_artificial`: restricted master LP with
  artificial cover variables `u_k >= 0` and zero-artificial acceptance (`Section 5.3`).
- `StationInstance.feasiblePathMaster_to_feasibleR`,
  `StationInstance.feasibleR_to_feasiblePathMaster`, `StationInstance.pathMaster_obj_image_eq`:
  exact equivalence between the path master problem and Models R and F.

## Source correspondence

- Battery paths and path attributes (`sec:price-guided-bpd`, `eq:448`--`eq:480`):
  `compatibleEvents`, `BatteryPath`, `pathDelta`, `pathOcc`, `pathCost`.
- Path master and restricted master (`prob:path-master-paper`, `eq:pm-obj-paper`--
  `eq:pm-domain-paper`, `Section 5.3`):
  `IsFeasiblePathMaster`, `pathMasterObj`, `IsFeasibleRestrictedMaster`, `restrictedMasterObj`,
  `restrictedMaster_to_pathMaster_of_zero_artificial`, `feasiblePathMaster_to_feasibleR`,
  `feasibleR_to_feasiblePathMaster`, `pathMaster_obj_image_eq`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

section PathDecomposition

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

namespace StationInstance

/-- Set `V_b = {k in K : (k, b) in Y}` of events compatible with battery `b`. -/
def compatibleEvents (inst : StationInstance B C K Pool Class) (b : B) : Finset K :=
  inst.events.filter (fun k ↦ b ∈ inst.compatBatteries k)

lemma compatibleEvents_def (inst : StationInstance B C K Pool Class) (b : B) :
    inst.compatibleEvents b = inst.events.filter (fun k ↦ b ∈ inst.compatBatteries k) := by
  unfold compatibleEvents; rfl

@[simp]
lemma mem_compatibleEvents (inst : StationInstance B C K Pool Class) {b : B} {k : K} :
    k ∈ inst.compatibleEvents b ↔ k ∈ inst.events ∧ b ∈ inst.compatBatteries k := by
  rw [compatibleEvents_def]
  simp

/-- A feasible complete history (`BatteryPath`) for physical battery `b` (`sec:price-guided-bpd`,
`eq:448`--`eq:463`): either the empty path (available to every battery) or a nonempty strictly
arrival-ordered event sequence starting from `A_b^0 = 1` with compatible charging blocks for every
non-terminal event and any terminal event returning within the horizon. -/
inductive BatteryPath (inst : StationInstance B C K Pool Class) (b : B) where
  | empty
  | nonempty
      (hInit : inst.initReady b = 1)
      (seq : List K)
      (hNonempty : seq ≠ [])
      (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
      (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
      (charger : K → C)
      (startSlot : K → ℕ)
      (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
      (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
        charger k ∈ inst.compatChargers b ∧
          startSlot k ∈ inst.feasibleStarts k b (charger k))
      (hChain : seq.IsChain (fun k₁ k₂ ↦
        startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂))

/-- Event sequence served by a battery path `p`. -/
def BatteryPath.eventList {inst : StationInstance B C K Pool Class} {b : B} :
    BatteryPath inst b → List K
  | .empty => []
  | .nonempty _ seq _ _ _ _ _ _ _ _ => seq

lemma BatteryPath.eventList_empty {inst : StationInstance B C K Pool Class} {b : B} :
    (BatteryPath.empty : BatteryPath inst b).eventList = [] := by
  unfold BatteryPath.eventList; rfl

lemma BatteryPath.eventList_nonempty {inst : StationInstance B C K Pool Class} {b : B}
    (hInit : inst.initReady b = 1) (seq : List K) (hNonempty : seq ≠ [])
    (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (charger : K → C) (startSlot : K → ℕ)
    (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂)) :
    (BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
      hChainReturn hChargeValid hChain).eventList = seq := by
  unfold BatteryPath.eventList; rfl

lemma BatteryPath.eventList_pairwise {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) :
    p.eventList.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) := by
  cases p with
  | empty => exact List.Pairwise.nil
  | nonempty _ _ _ _ hSorted _ _ _ _ _ => exact hSorted

lemma BatteryPath.eventList_nodup {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) : p.eventList.Nodup :=
  p.eventList_pairwise.imp (fun h heq ↦ Nat.ne_of_lt h (congrArg inst.arrival heq))

lemma BatteryPath.mem_compatibleEvents_of_mem_eventList
    {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) {k : K} (hk : k ∈ p.eventList) :
    k ∈ inst.compatibleEvents b := by
  cases p with
  | empty => cases hk
  | nonempty _ _ _ hCompat _ _ _ _ _ _ => exact hCompat k hk

/-- Event-coverage indicator `delta_{bpk} in {0, 1}` (`eq:468`). -/
def pathDelta {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) (k : K) : ℕ :=
  by
    classical
    exact if k ∈ p.eventList then 1 else 0

lemma pathDelta_def {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) (k : K) :
    pathDelta p k = if k ∈ p.eventList then 1 else 0 := by
  unfold pathDelta
  split_ifs <;> rfl

lemma pathDelta_le_one {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) (k : K) :
    pathDelta p k ≤ 1 := by
  rw [pathDelta_def]
  split_ifs <;> omega

lemma pathDelta_eq_zero_of_not_mem_compat {inst : StationInstance B C K Pool Class} {b : B}
    (p : BatteryPath inst b) {k : K} (hk : k ∉ inst.compatibleEvents b) :
    pathDelta p k = 0 := by
  rw [pathDelta_def, ite_eq_right_iff]
  intro hmem
  exact absurd (p.mem_compatibleEvents_of_mem_eventList hmem) hk

/-- Charger-slot occupancy indicator `q_{bpct} in {0, 1}` (`eq:472`). -/
noncomputable def pathOcc (inst : StationInstance B C K Pool Class) {b : B}
    (p : BatteryPath inst b) (c : C) (t : ℕ) : ℕ :=
  by
    classical
    exact match p with
    | .empty => 0
    | .nonempty _ seq _ _ _ charger startSlot _ _ _ =>
      if ∃ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
          startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then 1 else 0

lemma pathOcc_empty (inst : StationInstance B C K Pool Class) {b : B} (c : C) (t : ℕ) :
    inst.pathOcc (BatteryPath.empty : BatteryPath inst b) c t = 0 := by
  unfold pathOcc; rfl

lemma pathOcc_nonempty (inst : StationInstance B C K Pool Class) {b : B}
    (hInit : inst.initReady b = 1) (seq : List K) (hNonempty : seq ≠ [])
    (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (charger : K → C) (startSlot : K → ℕ)
    (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂))
    (c : C) (t : ℕ) :
    inst.pathOcc (BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
      hChainReturn hChargeValid hChain) c t =
      if ∃ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧
          startSlot k ≤ t ∧ t < startSlot k + inst.duration k b c then 1 else 0 := by
  unfold pathOcc
  dsimp only

/-- Charging energy cost `C_{bp}` of battery path `p` (`eq:479`). -/
noncomputable def pathCost (inst : StationInstance B C K Pool Class) (b : B)
    (p : BatteryPath inst b) : ℝ :=
  ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
    inst.price t * inst.energy c * (inst.pathOcc p c t : ℝ)

lemma pathCost_def (inst : StationInstance B C K Pool Class) (b : B)
    (p : BatteryPath inst b) :
    inst.pathCost b p =
      ∑ c ∈ inst.chargers, ∑ t ∈ inst.opSlots,
        inst.price t * inst.energy c * (inst.pathOcc p c t : ℝ) := by
  unfold pathCost; rfl

/-- Feasibility predicate for the set-partitioning path master problem (`prob:path-master-paper`),
selecting one feasible history `pathOf b` per battery `b in B`. -/
structure IsFeasiblePathMaster (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) : Prop where
  /-- Every swap event `k in K` is covered by a unique battery path (`eq:pm-cover-paper`). -/
  cover : ∀ k ∈ inst.events, ∑ b ∈ inst.batteries, pathDelta (pathOf b) k = 1
  /-- At most one battery occupies charger `c` in slot `t` (`eq:pm-charger-paper`). -/
  chargerCap : ∀ c ∈ inst.chargers, ∀ t ∈ inst.opSlots,
    ∑ b ∈ inst.batteries, inst.pathOcc (pathOf b) c t ≤ 1

/-- Objective function of the path master problem (`eq:pm-obj-paper`). -/
noncomputable def pathMasterObj (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) : ℝ :=
  ∑ b ∈ inst.batteries, inst.pathCost b (pathOf b)

lemma pathMasterObj_def (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) :
    inst.pathMasterObj pathOf = ∑ b ∈ inst.batteries, inst.pathCost b (pathOf b) := by
  unfold pathMasterObj; rfl

/-- Feasibility predicate for the restricted path master LP with generated column subsets
`pool b` and nonnegative artificial cover variables `u_k >= 0` (`Section 5.3`). -/
structure IsFeasibleRestrictedMaster (inst : StationInstance B C K Pool Class)
    (pool : ∀ b, Finset (BatteryPath inst b))
    (z : ∀ b, BatteryPath inst b → ℝ) (u : K → ℝ) : Prop where
  /-- Augmented customer-cover rows `sum_{b, p in pool b} delta_{bpk} z_{bp} + u_k = 1`. -/
  cover : ∀ k ∈ inst.events,
    (∑ b ∈ inst.batteries, ∑ p ∈ pool b, (pathDelta p k : ℝ) * z b p) + u k = 1
  /-- Convexity / one-path row `sum_{p in pool b} z_{bp} = 1` for each battery `b`. -/
  onePath : ∀ b ∈ inst.batteries, ∑ p ∈ pool b, z b p = 1
  /-- Charger capacity across generated columns. -/
  chargerCap : ∀ c ∈ inst.chargers, ∀ t ∈ inst.opSlots,
    ∑ b ∈ inst.batteries, ∑ p ∈ pool b, (inst.pathOcc p c t : ℝ) * z b p ≤ 1
  /-- Nonnegativity of column weights `z_{bp} >= 0`. -/
  zNonneg : ∀ b ∈ inst.batteries, ∀ p ∈ pool b, 0 ≤ z b p
  /-- Nonnegativity of artificial cover variables `u_k >= 0`. -/
  uNonneg : ∀ k ∈ inst.events, 0 ≤ u k

/-- Objective function of the restricted path master with artificial penalty `M > 0`
(`Section 5.3`): `sum_{b, p} C_{bp} z_{bp} + M * sum_{k in K} u_k`. -/
noncomputable def restrictedMasterObj (inst : StationInstance B C K Pool Class)
    (penalty : ℝ) (pool : ∀ b, Finset (BatteryPath inst b))
    (z : ∀ b, BatteryPath inst b → ℝ) (u : K → ℝ) : ℝ :=
  (∑ b ∈ inst.batteries, ∑ p ∈ pool b, inst.pathCost b p * z b p) +
    penalty * ∑ k ∈ inst.events, u k

/-- Final-solution acceptance (`Section 5.3`): any integer restricted-master solution selecting
one path `pathOf b in pool b` per battery (`z b (pathOf b) = 1`) with zero artificial variables
(`u_k = 0`) is feasible in the full path master (`prob:path-master-paper`) with equal cost. -/
theorem restrictedMaster_to_pathMaster_of_zero_artificial
    (inst : StationInstance B C K Pool Class) (penalty : ℝ)
    (pool : ∀ b, Finset (BatteryPath inst b))
    (z : ∀ b, BatteryPath inst b → ℝ) (u : K → ℝ)
    (hRM : inst.IsFeasibleRestrictedMaster pool z u)
    (huZero : ∀ k ∈ inst.events, u k = 0)
    (pathOf : ∀ b, BatteryPath inst b)
    (hSelMem : ∀ b ∈ inst.batteries, pathOf b ∈ pool b)
    (hSelOne : ∀ b ∈ inst.batteries, z b (pathOf b) = 1) :
    inst.IsFeasiblePathMaster pathOf ∧
      inst.restrictedMasterObj penalty pool z u = inst.pathMasterObj pathOf := by
  classical
  have hZeroOther : ∀ b ∈ inst.batteries, ∀ p ∈ pool b, p ≠ pathOf b → z b p = 0 := by
    intro b hb p hp hne
    have hsum := hRM.onePath b hb
    have hle : z b p + z b (pathOf b) ≤ ∑ q ∈ pool b, z b q := by
      rw [← Finset.sum_pair hne]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q hq _ ↦ hRM.zNonneg b hb q hq)
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hp
      · exact hSelMem b hb
    have hzn := hRM.zNonneg b hb p hp
    have hone := hSelOne b hb
    linarith
  have hInner : ∀ (f : ∀ b, BatteryPath inst b → ℝ),
      (∑ b ∈ inst.batteries, ∑ p ∈ pool b, f b p * z b p) =
      ∑ b ∈ inst.batteries, f b (pathOf b) := by
    intro f
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.sum_eq_single (pathOf b)]
    · rw [hSelOne b hb, mul_one]
    · intro p hp hne
      rw [hZeroOther b hb p hp hne, mul_zero]
    · intro hnot
      exact absurd (hSelMem b hb) hnot
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk
    have hc := hRM.cover k hk
    rw [huZero k hk, add_zero, hInner (fun _ p ↦ (pathDelta p k : ℝ))] at hc
    have hc' : ((∑ b ∈ inst.batteries, pathDelta (pathOf b) k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast
      exact hc
    exact Nat.cast_injective hc'
  · intro c hc t ht
    have hcap := hRM.chargerCap c hc t ht
    rw [hInner (fun _ p ↦ (inst.pathOcc p c t : ℝ))] at hcap
    have hcap' :
        ((∑ b ∈ inst.batteries, inst.pathOcc (pathOf b) c t : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) := by
      push_cast
      exact hcap
    exact Nat.cast_le.mp hcap'
  · unfold restrictedMasterObj pathMasterObj
    rw [hInner (fun b p ↦ inst.pathCost b p)]
    have huSum : ∑ k ∈ inst.events, u k = 0 := Finset.sum_eq_zero huZero
    rw [huSum, mul_zero, add_zero]

/-- Service assignment `y` induced by a battery path assignment `pathOf`. -/
def pathToY {inst : StationInstance B C K Pool Class}
    (pathOf : ∀ b, BatteryPath inst b) (k : K) (b : B) : ℕ :=
  pathDelta (pathOf b) k

lemma pathToY_def {inst : StationInstance B C K Pool Class}
    (pathOf : ∀ b, BatteryPath inst b) (k : K) (b : B) :
    pathToY pathOf k b = pathDelta (pathOf b) k := by
  unfold pathToY; rfl

/-- Charging-start assignment `sigma` induced by a battery path assignment `pathOf`. -/
noncomputable def pathToSigma (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (k : K) (b : B) (c : C) (s : ℕ) : ℕ :=
  by
    classical
    exact match pathOf b with
    | .empty => 0
    | .nonempty _ seq _ _ _ charger startSlot _ _ _ =>
      if k ∈ seq ∧ inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧ startSlot k = s then 1 else 0

lemma pathToSigma_def (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (k : K) (b : B) (c : C) (s : ℕ) :
    inst.pathToSigma pathOf k b c s =
      match pathOf b with
      | .empty => 0
      | .nonempty _ seq _ _ _ charger startSlot _ _ _ =>
        if k ∈ seq ∧ inst.returnEpoch k ≤ inst.Tmax ∧ charger k = c ∧ startSlot k = s then 1
        else 0 := by
  unfold pathToSigma
  cases pathOf b with
  | empty => rfl
  | nonempty => dsimp only

/-- Availability trajectory `A` induced by a battery path assignment `pathOf`. -/
noncomputable def pathToAvail (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (b : B) (t : ℕ) : ℝ :=
  (inst.initReady b : ℝ) + (inst.cumCompletions b t (inst.pathToSigma pathOf) : ℝ) -
    (inst.preServiceCount b t (pathToY pathOf) : ℝ)

lemma pathToAvail_def (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (b : B) (t : ℕ) :
    inst.pathToAvail pathOf b t =
      (inst.initReady b : ℝ) + (inst.cumCompletions b t (inst.pathToSigma pathOf) : ℝ) -
        (inst.preServiceCount b t (pathToY pathOf) : ℝ) := by
  unfold pathToAvail; rfl

lemma pairwise_lt_or_gt {inst : StationInstance B C K Pool Class} :
    ∀ {L : List K},
      L.Pairwise (fun x y ↦ inst.arrival x < inst.arrival y) →
      ∀ {x y : K}, x ∈ L → y ∈ L → x ≠ y →
        inst.arrival x < inst.arrival y ∨ inst.arrival y < inst.arrival x
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: tl, hP, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at hP
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hne
      · exact Or.inl (hP.1 y hy)
    · rcases hy with rfl | hy
      · exact Or.inr (hP.1 x hx)
      · exact pairwise_lt_or_gt hP.2 hx hy hne

lemma chain_finish_le_arrival {inst : StationInstance B C K Pool Class} {b : B}
    {charger : K → C} {startSlot : K → ℕ} :
    ∀ {L : List K},
      L.Pairwise (fun x y ↦ inst.arrival x < inst.arrival y) →
      L.IsChain (fun x y ↦ startSlot x + inst.duration x b (charger x) ≤ inst.arrival y) →
      ∀ x ∈ L, ∀ y ∈ L, inst.arrival x < inst.arrival y →
        startSlot x + inst.duration x b (charger x) ≤ inst.arrival y
  | [], _, _, _, hx, _, _, _ => by cases hx
  | [_], _, _, x, hx, y, hy, hlt => by
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    exact absurd hlt (lt_irrefl _)
  | a :: d :: tl, hP, hC, x, hx, y, hy, hlt => by
    rw [List.pairwise_cons] at hP
    rw [List.isChain_cons_cons] at hC
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | rfl | hy
      · exact absurd hlt (lt_irrefl _)
      · exact hC.1
      · have hdy : inst.arrival d < inst.arrival y :=
          (List.pairwise_cons.mp hP.2).1 y hy
        omega
    · rcases hy with hy_eq | hy
      · subst hy_eq
        have hax : inst.arrival y < inst.arrival x := hP.1 x (List.mem_cons.mpr hx)
        omega
      · exact chain_finish_le_arrival hP.2 hC.2 x (List.mem_cons.mpr hx) y
          (List.mem_cons.mpr hy) hlt

lemma path_block_disjoint {inst : StationInstance B C K Pool Class} {b : B}
    {seq : List K}
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    {charger : K → C} {startSlot : K → ℕ}
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂))
    {k₁ k₂ : K} (hk₁ : k₁ ∈ seq) (hk₂ : k₂ ∈ seq) (hne : k₁ ≠ k₂)
    (hr₁ : inst.returnEpoch k₁ ≤ inst.Tmax) (hr₂ : inst.returnEpoch k₂ ≤ inst.Tmax)
    {t : ℕ}
    (ht₁ : startSlot k₁ ≤ t ∧ t < startSlot k₁ + inst.duration k₁ b (charger k₁))
    (ht₂ : startSlot k₂ ≤ t ∧ t < startSlot k₂ + inst.duration k₂ b (charger k₂)) :
    False := by
  rcases pairwise_lt_or_gt hSorted hk₁ hk₂ hne with hlt | hgt
  · have hfin := chain_finish_le_arrival hSorted hChain k₁ hk₁ k₂ hk₂ hlt
    have hv₂ := (inst.mem_feasibleStarts.mp (hChargeValid k₂ hk₂ hr₂).2).2.1
    rw [returnEpoch_def] at hv₂
    omega
  · have hfin := chain_finish_le_arrival hSorted hChain k₂ hk₂ k₁ hk₁ hgt
    have hv₁ := (inst.mem_feasibleStarts.mp (hChargeValid k₁ hk₁ hr₁).2).2.1
    rw [returnEpoch_def] at hv₁
    omega

private lemma chain_prefix_len_le {inst : StationInstance B C K Pool Class} {b : B}
    {charger : K → C} {startSlot : K → ℕ} :
    ∀ {L : List K},
      L.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax) →
      L.IsChain (fun k₁ k₂ ↦
        startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂) →
      ∀ {t : ℕ}, (∀ k ∈ L, inst.arrival k ≤ t) →
        L.length ≤ 1 + (L.filter (fun k ↦ decide (inst.returnEpoch k ≤ inst.Tmax ∧
          startSlot k + inst.duration k b (charger k) ≤ t))).length
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | a :: d :: tl, hCR, hCh, t, hLe => by
    rw [List.isChain_cons_cons] at hCR hCh
    have ha_ret : inst.returnEpoch a ≤ inst.Tmax := hCR.1
    have hd_le : inst.arrival d ≤ t := hLe d (by simp)
    have ha_fin : startSlot a + inst.duration a b (charger a) ≤ t := le_trans hCh.1 hd_le
    have hpred : decide (inst.returnEpoch a ≤ inst.Tmax ∧
        startSlot a + inst.duration a b (charger a) ≤ t) = true :=
      decide_eq_true ⟨ha_ret, ha_fin⟩
    have ih := chain_prefix_len_le hCR.2 hCh.2 (fun k hk ↦ hLe k (by simp [hk]))
    simp only [List.length_cons, List.filter_cons, hpred, ↓reduceIte] at ih ⊢
    omega

private lemma filter_arrival_le_chainReturn {inst : StationInstance B C K Pool Class} :
    ∀ {L : List K} (t : ℕ),
      L.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) →
      L.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax) →
      (L.filter (fun k ↦ decide (inst.arrival k ≤ t))).IsChain
        (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax)
  | [], _, _, _ => List.isChain_nil
  | [x], _, _, _ => by
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  | a :: d :: tl, t, hP, hCR => by
    rw [List.pairwise_cons] at hP
    rw [List.isChain_cons_cons] at hCR
    by_cases ha : inst.arrival a ≤ t
    · have hpa : decide (inst.arrival a ≤ t) = true := decide_eq_true ha
      by_cases hd : inst.arrival d ≤ t
      · have hpd : decide (inst.arrival d ≤ t) = true := decide_eq_true hd
        have ih := filter_arrival_le_chainReturn t hP.2 hCR.2
        simp only [List.filter_cons, hpa, hpd, ↓reduceIte] at ih ⊢
        exact List.isChain_cons_cons.mpr ⟨hCR.1, ih⟩
      · have hnil : ((d :: tl).filter (fun k ↦ decide (inst.arrival k ≤ t))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [hd]
          · have hdx := (List.pairwise_cons.mp hP.2).1 x hx
            simp [show ¬ inst.arrival x ≤ t by omega]
        simp only [List.filter_cons, hpa, hnil, ↓reduceIte, List.isChain_singleton]
    · have hnil : ((a :: d :: tl).filter (fun k ↦ decide (inst.arrival k ≤ t))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [ha]
        · have hax := hP.1 x (List.mem_cons.mpr hx)
          simp [show ¬ inst.arrival x ≤ t by omega]
      rw [hnil]
      exact List.isChain_nil

private lemma filter_arrival_le_chainFinish {inst : StationInstance B C K Pool Class} {b : B}
    {charger : K → C} {startSlot : K → ℕ} :
    ∀ {L : List K} (t : ℕ),
      L.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) →
      L.IsChain (fun k₁ k₂ ↦
        startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂) →
      (L.filter (fun k ↦ decide (inst.arrival k ≤ t))).IsChain
        (fun k₁ k₂ ↦ startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂)
  | [], _, _, _ => List.isChain_nil
  | [x], _, _, _ => by
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  | a :: d :: tl, t, hP, hCh => by
    rw [List.pairwise_cons] at hP
    rw [List.isChain_cons_cons] at hCh
    by_cases ha : inst.arrival a ≤ t
    · have hpa : decide (inst.arrival a ≤ t) = true := decide_eq_true ha
      by_cases hd : inst.arrival d ≤ t
      · have hpd : decide (inst.arrival d ≤ t) = true := decide_eq_true hd
        have ih := filter_arrival_le_chainFinish t hP.2 hCh.2
        simp only [List.filter_cons, hpa, hpd, ↓reduceIte] at ih ⊢
        exact List.isChain_cons_cons.mpr ⟨hCh.1, ih⟩
      · have hnil : ((d :: tl).filter (fun k ↦ decide (inst.arrival k ≤ t))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [hd]
          · have hdx := (List.pairwise_cons.mp hP.2).1 x hx
            simp [show ¬ inst.arrival x ≤ t by omega]
        simp only [List.filter_cons, hpa, hnil, ↓reduceIte, List.isChain_singleton]
    · have hnil : ((a :: d :: tl).filter (fun k ↦ decide (inst.arrival k ≤ t))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [ha]
        · have hax := hP.1 x (List.mem_cons.mpr hx)
          simp [show ¬ inst.arrival x ≤ t by omega]
      rw [hnil]
      exact List.isChain_nil

private lemma list_filter_and_sublist {α : Type*} (p q : α → Bool) :
    ∀ (L : List α), (L.filter (fun a ↦ p a && q a)).Sublist (L.filter p)
  | [] => List.Sublist.slnil
  | a :: tl => by
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp only [Bool.true_and, Bool.false_and, ↓reduceIte]
    · exact list_filter_and_sublist p q tl
    · exact list_filter_and_sublist p q tl
    · exact List.Sublist.cons _ (list_filter_and_sublist p q tl)
    · exact List.Sublist.cons_cons _ (list_filter_and_sublist p q tl)

private lemma pathToY_throughService_eq (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (b : B) (t : ℕ) :
    inst.throughServiceCount b t (pathToY pathOf) =
      ((pathOf b).eventList.filter (fun k ↦ decide (inst.arrival k ≤ t))).length := by
  rw [throughServiceCount_def]
  have hNodup := ((pathOf b).eventList_nodup).filter (fun k ↦ decide (inst.arrival k ≤ t))
  rw [← List.toFinset_card_of_nodup hNodup]
  have hsum :
      (∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ t),
        pathToY pathOf kb.1 b) =
      (inst.feasiblePairs.filter
        (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ t ∧ kb.1 ∈ (pathOf b).eventList)).card := by
    rw [Finset.sum_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    rw [pathToY_def, pathDelta_def]
    split_ifs <;> simp_all
  rw [hsum]
  refine Finset.card_bij (fun kb _ ↦ kb.1) ?_ ?_ ?_
  · intro kb hkb
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hkb ⊢
    exact ⟨hkb.2.2.2, hkb.2.2.1⟩
  · intro kb₁ hkb₁ kb₂ hkb₂ heq
    simp only [mem_filter] at hkb₁ hkb₂
    exact Prod.ext heq (hkb₁.2.1.trans hkb₂.2.1.symm)
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
    have hcompat := (pathOf b).mem_compatibleEvents_of_mem_eventList hk.1
    rw [mem_compatibleEvents] at hcompat
    refine ⟨(k, b), ?_, rfl⟩
    simp only [mem_filter, mem_feasiblePairs]
    exact ⟨⟨hcompat.1, hcompat.2⟩, trivial, hk.2, hk.1⟩

private lemma pathToY_preService_eq (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) (b : B) (t : ℕ) :
    inst.preServiceCount b t (pathToY pathOf) =
      ((pathOf b).eventList.filter (fun k ↦ decide (inst.arrival k < t))).length := by
  rw [preServiceCount_def]
  have hNodup := ((pathOf b).eventList_nodup).filter (fun k ↦ decide (inst.arrival k < t))
  rw [← List.toFinset_card_of_nodup hNodup]
  have hsum :
      (∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t),
        pathToY pathOf kb.1 b) =
      (inst.feasiblePairs.filter
        (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t ∧ kb.1 ∈ (pathOf b).eventList)).card := by
    rw [Finset.sum_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    rw [pathToY_def, pathDelta_def]
    split_ifs <;> simp_all
  rw [hsum]
  refine Finset.card_bij (fun kb _ ↦ kb.1) ?_ ?_ ?_
  · intro kb hkb
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hkb ⊢
    exact ⟨hkb.2.2.2, hkb.2.2.1⟩
  · intro kb₁ hkb₁ kb₂ hkb₂ heq
    simp only [mem_filter] at hkb₁ hkb₂
    exact Prod.ext heq (hkb₁.2.1.trans hkb₂.2.1.symm)
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
    have hcompat := (pathOf b).mem_compatibleEvents_of_mem_eventList hk.1
    rw [mem_compatibleEvents] at hcompat
    refine ⟨(k, b), ?_, rfl⟩
    simp only [mem_filter, mem_feasiblePairs]
    exact ⟨⟨hcompat.1, hcompat.2⟩, trivial, hk.2, hk.1⟩

private lemma pathToSigma_cumCompletions_nonempty (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) {b : B} (hb : b ∈ inst.batteries)
    (hInit : inst.initReady b = 1) (seq : List K) (hNonempty : seq ≠ [])
    (hCompat : ∀ k ∈ seq, k ∈ inst.compatibleEvents b)
    (hSorted : seq.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (charger : K → C) (startSlot : K → ℕ)
    (hChainReturn : seq.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax))
    (hChargeValid : ∀ k ∈ seq, inst.returnEpoch k ≤ inst.Tmax →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k))
    (hChain : seq.IsChain (fun k₁ k₂ ↦
      startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂))
    (hp : pathOf b = BatteryPath.nonempty hInit seq hNonempty hCompat hSorted charger startSlot
      hChainReturn hChargeValid hChain)
    (t : ℕ) :
    inst.cumCompletions b t (inst.pathToSigma pathOf) =
      (seq.filter (fun k ↦ decide (inst.returnEpoch k ≤ inst.Tmax ∧
        startSlot k + inst.duration k b (charger k) ≤ t))).length := by
  have hNodup : seq.Nodup :=
    hSorted.imp (fun h heq ↦ Nat.ne_of_lt h (congrArg inst.arrival heq))
  rw [← List.toFinset_card_of_nodup (hNodup.filter _), cumCompletions_def]
  simp only [chargingComp_def, pathToSigma_def, hp]
  have hcomm :
      (∑ u ∈ Finset.Icc 1 t,
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
          ∑ c ∈ inst.compatChargers b,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
              (fun s ↦ s + inst.duration kb.1 b c = u),
              if kb.1 ∈ seq ∧ inst.returnEpoch kb.1 ≤ inst.Tmax ∧
                charger kb.1 = c ∧ startSlot kb.1 = s then 1 else 0) =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ s ∈ inst.feasibleStarts kb.1 b c,
            if kb.1 ∈ seq ∧ inst.returnEpoch kb.1 ≤ inst.Tmax ∧
              charger kb.1 = c ∧ startSlot kb.1 = s ∧
              s + inst.duration kb.1 b c ≤ t then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kb hkb ↦ ?_
    simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [mem_compatChargers] at hc
    have hdur : 0 < inst.duration kb.1 b c := inst.hDuration kb.1 hkb.1.1.1 b hb c hc.1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Icc]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [hcomm]
  have hinner :
      (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ s ∈ inst.feasibleStarts kb.1 b c,
            if kb.1 ∈ seq ∧ inst.returnEpoch kb.1 ≤ inst.Tmax ∧
              charger kb.1 = c ∧ startSlot kb.1 = s ∧
              s + inst.duration kb.1 b c ≤ t then 1 else 0) =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        if kb.1 ∈ seq ∧ inst.returnEpoch kb.1 ≤ inst.Tmax ∧
          startSlot kb.1 + inst.duration kb.1 b (charger kb.1) ≤ t then 1 else 0 := by
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    by_cases hcond : kb.1 ∈ seq ∧ inst.returnEpoch kb.1 ≤ inst.Tmax ∧
        startSlot kb.1 + inst.duration kb.1 b (charger kb.1) ≤ t
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
      have hv := hChargeValid kb.1 hcond.1 hcond.2.1
      rw [Finset.sum_eq_single (charger kb.1)]
      · rw [Finset.sum_eq_single (startSlot kb.1)]
        · exact ite_eq_left_iff.mpr fun hnot ↦
            absurd ⟨hcond.1, hcond.2.1, rfl, rfl, hcond.2.2⟩ hnot
        · intro s _ hsne
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.1.symm hsne
        · intro hnot; exact absurd hv.2 hnot
      · intro c _ hcne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1.symm hcne
      · intro hnot; exact absurd hv.1 hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd ⟨h.1, h.2.1, h.2.2.1 ▸ h.2.2.2.1 ▸ h.2.2.2.2⟩ hcond
  rw [hinner, ← Finset.card_filter]
  refine Finset.card_bij (fun kb _ ↦ kb.1) ?_ ?_ ?_
  · intro kb hkb
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hkb ⊢
    exact ⟨hkb.2.1, hkb.2.2.1, hkb.2.2.2⟩
  · intro kb₁ hkb₁ kb₂ hkb₂ heq
    simp only [mem_filter] at hkb₁ hkb₂
    exact Prod.ext heq (hkb₁.1.2.trans hkb₂.1.2.symm)
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
    have hcompat := hCompat k hk.1
    rw [mem_compatibleEvents] at hcompat
    refine ⟨(k, b), ?_, rfl⟩
    simp only [mem_filter, mem_returnJobs, mem_feasiblePairs]
    exact ⟨⟨⟨hcompat, hk.2.1⟩, trivial⟩, hk.1, hk.2.1, hk.2.2⟩

private lemma pathToAvail_bounds_and_serve (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) {b : B} (hb : b ∈ inst.batteries)
    (t : ℕ) :
    0 ≤ inst.pathToAvail pathOf b t ∧ inst.pathToAvail pathOf b t ≤ 1 ∧
      (inst.sameEpochService b t (pathToY pathOf) : ℝ) ≤ inst.pathToAvail pathOf b t := by
  rw [pathToAvail_def]
  have hThrough := pathToY_throughService_eq inst pathOf b t
  have hPre := pathToY_preService_eq inst pathOf b t
  have hSplit :=
    inst.throughServiceCount_eq_preServiceCount_add_sameEpochService b t (pathToY pathOf)
  cases hp : pathOf b with
  | empty =>
    have hComp0 : inst.cumCompletions b t (inst.pathToSigma pathOf) = 0 := by
      rw [cumCompletions_def]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [chargingComp_def]
      refine Finset.sum_eq_zero fun kb _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun s _ ↦ ?_
      rw [pathToSigma_def, hp]
    have hPre0 : inst.preServiceCount b t (pathToY pathOf) = 0 := by
      rw [hPre, hp, BatteryPath.eventList_empty]; simp
    have hSame0 : inst.sameEpochService b t (pathToY pathOf) = 0 := by
      have hThrough0 : inst.throughServiceCount b t (pathToY pathOf) = 0 := by
        rw [hThrough, hp, BatteryPath.eventList_empty]; simp
      omega
    have hInitLe : (inst.initReady b : ℝ) ≤ 1 := by exact_mod_cast inst.hInitReady b hb
    rw [hComp0, hPre0, hSame0]
    simp only [Nat.cast_zero, add_zero, sub_zero, Nat.cast_nonneg, true_and]
    exact ⟨hInitLe, trivial⟩
  | nonempty hInit seq hNonempty hCompat hSorted charger startSlot
      hChainReturn hChargeValid hChain =>
    have hComp :=
      pathToSigma_cumCompletions_nonempty inst pathOf hb hInit seq hNonempty
        hCompat hSorted charger startSlot hChainReturn hChargeValid hChain hp t
    have hCompLePre :
        inst.cumCompletions b t (inst.pathToSigma pathOf) ≤
        inst.preServiceCount b t (pathToY pathOf) := by
      rw [hComp, hPre, hp, BatteryPath.eventList_nonempty]
      have hNodup : seq.Nodup :=
        hSorted.imp (fun h heq ↦ Nat.ne_of_lt h (congrArg inst.arrival heq))
      rw [← List.toFinset_card_of_nodup (hNodup.filter _),
        ← List.toFinset_card_of_nodup (hNodup.filter _)]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk ⊢
      have hv := (inst.mem_feasibleStarts.mp (hChargeValid k hk.1 hk.2.1).2).2.1
      have harr :=
        inst.arrival_lt_returnEpoch (inst.mem_compatibleEvents.mp (hCompat k hk.1)).1
      have hdur := inst.hDuration k (inst.mem_compatibleEvents.mp (hCompat k hk.1)).1 b hb
        (charger k) (inst.mem_compatChargers.mp (hChargeValid k hk.1 hk.2.1).1).1
      exact ⟨hk.1, by omega⟩
    have hThroughLe :
        inst.throughServiceCount b t (pathToY pathOf) ≤
        inst.initReady b + inst.cumCompletions b t (inst.pathToSigma pathOf) := by
      rw [hThrough, hComp, hp, BatteryPath.eventList_nonempty, hInit]
      have hCR_sub := filter_arrival_le_chainReturn t hSorted hChainReturn
      have hCh_sub := filter_arrival_le_chainFinish t hSorted hChain
      have hLen := chain_prefix_len_le hCR_sub hCh_sub (fun k hk ↦ by
        simp only [List.mem_filter, decide_eq_true_eq] at hk
        exact hk.2)
      have hFiltSub :
          ((seq.filter (fun k ↦ decide (inst.arrival k ≤ t))).filter
            (fun k ↦ decide (inst.returnEpoch k ≤ inst.Tmax ∧
              startSlot k + inst.duration k b (charger k) ≤ t))).length ≤
          (seq.filter (fun k ↦ decide (inst.returnEpoch k ≤ inst.Tmax ∧
            startSlot k + inst.duration k b (charger k) ≤ t))).length := by
        rw [List.filter_filter]
        exact List.Sublist.length_le (list_filter_and_sublist _ _ seq)
      omega
    have hPreLeThrough :
        inst.preServiceCount b t (pathToY pathOf) ≤
        inst.throughServiceCount b t (pathToY pathOf) := by omega
    have h1 : ((inst.preServiceCount b t (pathToY pathOf) : ℕ) : ℝ) ≤
        (inst.initReady b : ℝ) + (inst.cumCompletions b t (inst.pathToSigma pathOf) : ℝ) := by
      exact_mod_cast le_trans hPreLeThrough hThroughLe
    have h2 : ((inst.initReady b + inst.cumCompletions b t (inst.pathToSigma pathOf) : ℕ) : ℝ) ≤
        ((1 + inst.preServiceCount b t (pathToY pathOf) : ℕ) : ℝ) := by
      exact_mod_cast (show inst.initReady b + inst.cumCompletions b t (inst.pathToSigma pathOf) ≤
        1 + inst.preServiceCount b t (pathToY pathOf) by omega)
    have h3 : ((inst.preServiceCount b t (pathToY pathOf) +
        inst.sameEpochService b t (pathToY pathOf) : ℕ) : ℝ) ≤
        ((inst.initReady b + inst.cumCompletions b t (inst.pathToSigma pathOf) : ℕ) : ℝ) := by
      exact_mod_cast (hSplit ▸ hThroughLe)
    push_cast at h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Forward equivalence (`Section 5.2`): every feasible path assignment `pathOf` induces a
feasible solution `(y, A, sigma)` of Model R (and hence of Model F). -/
theorem feasiblePathMaster_to_feasibleR (inst : StationInstance B C K Pool Class)
    {pathOf : ∀ b, BatteryPath inst b}
    (hPM : inst.IsFeasiblePathMaster pathOf) :
    inst.IsFeasibleR (pathToY pathOf) (inst.pathToAvail pathOf) (inst.pathToSigma pathOf) where
  assign := by
    intro k hk
    rw [← hPM.cover k hk]
    refine Finset.sum_subset (fun b hb ↦ (inst.mem_compatBatteries.mp hb).1) fun b _ hnot ↦ ?_
    rw [pathToY_def]
    refine pathDelta_eq_zero_of_not_mem_compat (pathOf b) fun hcompat ↦ ?_
    rw [mem_compatibleEvents] at hcompat
    exact hnot hcompat.2
  serve b hb t _ := (pathToAvail_bounds_and_serve inst pathOf hb t).2.2
  init b _ := by
    rw [pathToAvail_def, inst.cumCompletions_zero, inst.preServiceCount_zero]
    simp
  availDyn b _ t _ := by
    rw [pathToAvail_def, pathToAvail_def, inst.cumCompletions_succ, inst.preServiceCount_succ,
      inst.throughServiceCount_eq_preServiceCount_add_sameEpochService]
    push_cast
    ring
  start := by
    intro kb hkb
    rw [mem_returnJobs, mem_feasiblePairs] at hkb
    rw [pathToY_def, pathDelta_def]
    cases hp : pathOf kb.2 with
    | empty =>
      rw [BatteryPath.eventList_empty, ite_eq_right_iff.mpr (by simp)]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      rw [pathToSigma_def, hp]
    | nonempty hInit seq hNonempty hCompat hSorted charger startSlot
        hChainReturn hChargeValid hChain =>
      rw [BatteryPath.eventList_nonempty]
      by_cases hk : kb.1 ∈ seq
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hk hnot)]
        have hv := hChargeValid kb.1 hk hkb.2
        rw [Finset.sum_eq_single (charger kb.1)]
        · rw [Finset.sum_eq_single (startSlot kb.1)]
          · rw [pathToSigma_def, hp]
            dsimp only
            exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hk, hkb.2, rfl, rfl⟩ hnot
          · intro s _ hsne
            rw [pathToSigma_def, hp]
            dsimp only
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.symm hsne
          · intro hnot; exact absurd hv.2 hnot
        · intro c _ hcne
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [pathToSigma_def, hp]
          dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1.symm hcne
        · intro hnot; exact absurd hv.1 hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        rw [pathToSigma_def, hp]
        dsimp only
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk
  chargerCap := by
    intro c hc t ht
    have hsigma :
        (∑ b ∈ inst.batteries,
          ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
            c ∈ inst.compatChargers b),
            inst.xHat (inst.pathToSigma pathOf) k b c t) =
        ∑ p ∈ inst.batteries.sigma (fun b ↦ inst.events.filter (fun k ↦
          (k, b) ∈ inst.returnJobs ∧ c ∈ inst.compatChargers b)),
          inst.xHat (inst.pathToSigma pathOf) p.2 p.1 c t := by
      rw [Finset.sum_sigma]
    have hsplit :
        (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
          inst.xHat (inst.pathToSigma pathOf) kb.1 kb.2 c t) =
        ∑ b ∈ inst.batteries,
          ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
            c ∈ inst.compatChargers b),
            inst.xHat (inst.pathToSigma pathOf) k b c t := by
      rw [hsigma]
      symm
      refine Finset.sum_bij (fun (p : Σ _ : B, K) _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, mem_filter] at hp ⊢
        exact ⟨hp.2.2.1, hp.2.2.2⟩
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
      · intro kb hkb
        simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
        refine ⟨⟨kb.2, kb.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, mem_filter, mem_returnJobs, mem_feasiblePairs]
        exact ⟨(inst.mem_compatBatteries.mp hkb.1.1.2).1, hkb.1.1.1, hkb.1, hkb.2⟩
      · intro p _
        rfl
    rw [hsplit]
    refine le_trans (Finset.sum_le_sum fun b _ ↦ ?_) (hPM.chargerCap c hc t ht)
    simp only [xHat_def]
    cases hp : pathOf b with
    | empty =>
      rw [pathOcc_empty]
      refine Nat.le_zero.mpr (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_)
      rw [pathToSigma_def, hp]
    | nonempty hInit seq hNonempty hCompat hSorted charger startSlot
        hChainReturn hChargeValid hChain =>
      rw [pathOcc_nonempty]
      split_ifs with hex
      · rcases hex with ⟨k₀, hk₀_seq, hk₀_ret, hk₀_c, hk₀_s1, hk₀_s2⟩
        have hk₀_comp := hCompat k₀ hk₀_seq
        rw [mem_compatibleEvents] at hk₀_comp
        have hv₀ := hChargeValid k₀ hk₀_seq hk₀_ret
        have hk₀_mem : k₀ ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
            c ∈ inst.compatChargers b) := by
          simp only [mem_filter, mem_returnJobs, mem_feasiblePairs]
          exact ⟨hk₀_comp.1, ⟨hk₀_comp, hk₀_ret⟩, hk₀_c ▸ hv₀.1⟩
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single (startSlot k₀)]
          · rw [pathToSigma_def, hp]
            dsimp only
            split_ifs <;> omega
          · intro s _ hsne
            rw [pathToSigma_def, hp]
            dsimp only
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.symm hsne
          · intro hnot
            exfalso
            apply hnot
            simp only [mem_filter]
            exact ⟨hk₀_c ▸ hv₀.2, hk₀_s1, hk₀_c ▸ hk₀_s2⟩
        · intro k _ hkne
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [pathToSigma_def, hp]
          dsimp only
          exact ite_eq_right_iff.mpr fun ⟨hk_seq, hk_ret, hk_c, hsr⟩ ↦ by
            have hs_mem : s ∈ (inst.feasibleStarts k b c).filter
                (fun s ↦ s ≤ t ∧ t < s + inst.duration k b c) := ‹_›
            simp only [mem_filter] at hs_mem
            exact False.elim
              (path_block_disjoint hSorted hChargeValid hChain hk_seq hk₀_seq hkne hk_ret hk₀_ret
                ⟨hsr ▸ hs_mem.2.1, hk_c ▸ hsr ▸ hs_mem.2.2⟩ ⟨hk₀_s1, hk₀_c ▸ hk₀_s2⟩)
        · intro hnot; exact absurd hk₀_mem hnot
      · refine Nat.le_zero.mpr (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_)
        simp only [mem_filter] at hs
        rw [pathToSigma_def, hp]
        dsimp only
        exact ite_eq_right_iff.mpr fun ⟨hk_seq, hk_ret, hk_c, hsr⟩ ↦ by
          rw [← hsr] at hs
          exact False.elim (hex ⟨k, hk_seq, hk_ret, hk_c, hs.2.1, hs.2.2⟩)
  yBinary kb _ := pathDelta_le_one (pathOf kb.2) kb.1
  sigmaBinary kb _ c _ s _ := by
    rw [pathToSigma_def]
    cases pathOf kb.2 with
    | empty => dsimp only; exact Nat.zero_le 1
    | nonempty => dsimp only; split_ifs <;> omega
  availBounds b hb t _ :=
    ⟨(pathToAvail_bounds_and_serve inst pathOf hb t).1,
     (pathToAvail_bounds_and_serve inst pathOf hb t).2.1⟩

/-- Objective equivalence (`Section 5.2`): the path master objective `pathMasterObj pathOf` equals
the reduced Model R objective `objR (pathToSigma pathOf)`. -/
theorem pathMasterObj_eq_objR_pathToSigma (inst : StationInstance B C K Pool Class)
    (pathOf : ∀ b, BatteryPath inst b) :
    inst.pathMasterObj pathOf = inst.objR (inst.pathToSigma pathOf) := by
  rw [← inst.objF_xHat_eq_objR, pathMasterObj_def, objF_def]
  simp only [pathCost_def]
  rw [Finset.sum_comm (s := inst.batteries) (t := inst.chargers),
    Finset.sum_comm (s := inst.opSlots) (t := inst.chargers)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm (s := inst.batteries) (t := inst.opSlots)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  norm_cast
  have hsigma :
      (∑ b ∈ inst.batteries,
        ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
          c ∈ inst.compatChargers b),
          inst.xHat (inst.pathToSigma pathOf) k b c t) =
      ∑ p ∈ inst.batteries.sigma (fun b ↦ inst.events.filter (fun k ↦
        (k, b) ∈ inst.returnJobs ∧ c ∈ inst.compatChargers b)),
        inst.xHat (inst.pathToSigma pathOf) p.2 p.1 c t := by
    rw [Finset.sum_sigma]
  have hsplit :
      (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
        inst.xHat (inst.pathToSigma pathOf) kb.1 kb.2 c t) =
      ∑ b ∈ inst.batteries,
        ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
          c ∈ inst.compatChargers b),
          inst.xHat (inst.pathToSigma pathOf) k b c t := by
    rw [hsigma]
    symm
    refine Finset.sum_bij (fun (p : Σ _ : B, K) _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, mem_filter] at hp ⊢
      exact ⟨hp.2.2.1, hp.2.2.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro kb hkb
      simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
      refine ⟨⟨kb.2, kb.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, mem_filter, mem_returnJobs, mem_feasiblePairs]
      exact ⟨(inst.mem_compatBatteries.mp hkb.1.1.2).1, hkb.1.1.1, hkb.1, hkb.2⟩
    · intro p _
      rfl
  rw [hsplit]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  symm
  simp only [xHat_def]
  cases hp : pathOf b with
  | empty =>
    rw [pathOcc_empty]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rw [pathToSigma_def, hp]
  | nonempty hInit seq hNonempty hCompat hSorted charger startSlot
      hChainReturn hChargeValid hChain =>
    rw [pathOcc_nonempty]
    split_ifs with hex
    · rcases hex with ⟨k₀, hk₀_seq, hk₀_ret, hk₀_c, hk₀_s1, hk₀_s2⟩
      have hk₀_comp := hCompat k₀ hk₀_seq
      rw [mem_compatibleEvents] at hk₀_comp
      have hv₀ := hChargeValid k₀ hk₀_seq hk₀_ret
      have hk₀_mem : k₀ ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
          c ∈ inst.compatChargers b) := by
        simp only [mem_filter, mem_returnJobs, mem_feasiblePairs]
        exact ⟨hk₀_comp.1, ⟨hk₀_comp, hk₀_ret⟩, hk₀_c ▸ hv₀.1⟩
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single (startSlot k₀)]
        · rw [pathToSigma_def, hp]
          dsimp only
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hk₀_seq, hk₀_ret, hk₀_c, rfl⟩ hnot
        · intro s _ hsne
          rw [pathToSigma_def, hp]
          dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.symm hsne
        · intro hnot
          exfalso
          apply hnot
          simp only [mem_filter]
          exact ⟨hk₀_c ▸ hv₀.2, hk₀_s1, hk₀_c ▸ hk₀_s2⟩
      · intro k _ hkne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [pathToSigma_def, hp]
        dsimp only
        exact ite_eq_right_iff.mpr fun ⟨hk_seq, hk_ret, hk_c, hsr⟩ ↦ by
          have hs_mem : s ∈ (inst.feasibleStarts k b c).filter
              (fun s ↦ s ≤ t ∧ t < s + inst.duration k b c) := ‹_›
          simp only [mem_filter] at hs_mem
          exact False.elim
            (path_block_disjoint hSorted hChargeValid hChain hk_seq hk₀_seq hkne hk_ret hk₀_ret
              ⟨hsr ▸ hs_mem.2.1, hk_c ▸ hsr ▸ hs_mem.2.2⟩ ⟨hk₀_s1, hk₀_c ▸ hk₀_s2⟩)
      · intro hnot; exact absurd hk₀_mem hnot
    · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [mem_filter] at hs
      rw [pathToSigma_def, hp]
      dsimp only
      exact ite_eq_right_iff.mpr fun ⟨hk_seq, hk_ret, hk_c, hsr⟩ ↦ by
        rw [← hsr] at hs
        exact False.elim (hex ⟨k, hk_seq, hk_ret, hk_c, hs.2.1, hs.2.2⟩)

end StationInstance

end PathDecomposition

end Papers.arxiv_2607_23922
