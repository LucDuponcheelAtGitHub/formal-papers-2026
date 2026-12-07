module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2603_26538.ClosedCheck
public import Papers.arxiv_2603_26538.Superpaths
public import Papers.arxiv_2603_26538.Syncpoints
public import Papers.arxiv_2603_26538.VertexPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Cluster Finding Algorithms (Algorithms 2–3) and Theorem 1 (`thm:complexity`)

This module formalizes Algorithms 2–3 (`alg:findallminclust`, `alg:clustercheck`) and Theorem 1
(`thm:complexity`, `main.tex:398-718`) of Ulrich Vogl and Markus Siegle, *Finding Minimal Clusters
in st-DAGs* (`arXiv:2603.26538`), building on reachability precomputation and Algorithm 4
(`ClosedCheck`) in `Papers.arxiv_2603_26538.ClosedCheck` and Section 4.3 pointer/separator
deletion in `Papers.arxiv_2603_26538.Superpaths`.

All algorithms are implemented in `Cslib.Algorithms.Lean.TimeM ℕ`, charging explicit elementary
operations matching the proof of Theorem 1:
* Precomputation (`precomputeReachTimed`): `O(n²)` (`Papers.arxiv_2603_26538.ClosedCheck`).
* `ClosedCheck` (`closedCheckTimed`, Algorithm 4): `O(n²)` (`Papers.arxiv_2603_26538.ClosedCheck`).
* `ClusterCheck` (`clusterCheckTimed`, Algorithm 3): `O(k · n²)` elementary ops across at most
  `2k` forward-backward reachability steps and `k` calls to `ClosedCheck`
  (`main.tex:459-498, 692-707`).
* `FindAllMinClusters` (`findAllMinClustersTimed`, Algorithm 2): calls Algorithm 5 with Section 4.3
  pointers and separators (`computeSuperpathIndexTimed`) on `G^M`, processes relevant MSP-paths in
  bucket-sorted order (`sortByLengthUpToTimed`) with pointer/separator superpath deletion
  (`deleteSuperpathsTimed`), yielding overall runtime `O(k · n² · 2^N)`
  (`main.tex:417-446, 655-718`).

## Main results

* `Papers.arxiv_2603_26538.StDAG.clusterCheckTimed_sound` and `clusterCheckTimed_time_le`:
  soundness and `O(k · n²)` time bound of Algorithm 3 (`ClusterCheck`).
* `Papers.arxiv_2603_26538.StDAG.findAllMinClustersTimed_sound`: every subgraph emitted by
  Algorithm 2 (`FindAllMinClusters`) is a cluster of `G`.
* `Papers.arxiv_2603_26538.StDAG.theorem_complexity` and `theorem_complexity_bigO`:
  Theorem 1 (`thm:complexity`, `main.tex:655-665`), proving the `O(k · n² · 2^N)` runtime
  bound for every nontrivial non-redundant st-DAG.
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean

namespace StDAG

variable {V : Type*} [Fintype V]

/-! ### Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, `main.tex:459-498`) -/

/-- Forward bipartite reachability step from `Xset` into `PY`. -/
noncomputable def fwdStep (G : StDAG V) (PY Xset : Finset V) : Finset V := by
  classical
  exact PY.filter (fun y ↦ ∃ x ∈ Xset, G.Reaches x y)

/-- Backward bipartite reachability step from `Yset` into `SX`. -/
noncomputable def bwdStep (G : StDAG V) (SX Yset : Finset V) : Finset V := by
  classical
  exact SX.filter (fun x ↦ ∃ y ∈ Yset, G.Reaches x y)

/-- Membership in `fwdStep`. -/
@[simp]
theorem mem_fwdStep (G : StDAG V) (PY Xset : Finset V) (y : V) :
    y ∈ G.fwdStep PY Xset ↔ y ∈ PY ∧ ∃ x ∈ Xset, G.Reaches x y := by
  classical
  simp [fwdStep]

/-- Membership in `bwdStep`. -/
@[simp]
theorem mem_bwdStep (G : StDAG V) (SX Yset : Finset V) (x : V) :
    x ∈ G.bwdStep SX Yset ↔ x ∈ SX ∧ ∃ y ∈ Yset, G.Reaches x y := by
  classical
  simp [bwdStep]

/-- Inner forward-backward reachability fixed-point loop of Algorithm 3 (`alg:clustercheck`,
lines 10–23) in `TimeM ℕ`, using precomputed `tables : ReachTables V`. -/
noncomputable def fbReachLoop (G : StDAG V) (tables : ReachTables V) (SX PY : Finset V) :
    ℕ → Finset V → Finset V → TimeM ℕ (Finset V × Finset V)
  | 0, Xset, Yset => pure (Xset, Yset)
  | fuel + 1, Xset, Yset => by
    classical
    exact
      let Ynew := PY.filter (fun y ↦ ∃ x ∈ Xset, y ∈ tables.fwReach x)
      let fwdOps := Xset.card * PY.card + PY.card
      let Xnew :=
        if Ynew = ∅ then Xset else SX.filter (fun x ↦ ∃ y ∈ Ynew, x ∈ tables.bwReach y)
      let bwdOps := if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card
      let stepOps := fwdOps + bwdOps + 1
      if Xnew = Xset ∧ Ynew = Yset then
        ⟨(Xnew, Ynew), stepOps⟩
      else do
        TimeM.tick stepOps
        G.fbReachLoop tables SX PY fuel Xnew Ynew

/-- Bipartite reachability closure predicate on a subset `C ⊆ SX`. -/
private def IsBipClosed (G : StDAG V) (SX PY C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ y ∈ PY, G.Reaches u y → ∀ v ∈ SX, G.Reaches v y → v ∈ C

/-- Exact invariant and step-count bound for `fbReachLoop`. -/
private theorem fbReachLoop_spec (G : StDAG V) (tables : ReachTables V)
    (hfw : tables.fwReach = G.fwReach) (hbw : tables.bwReach = G.bwReach)
    {SX PY Covered : Finset V} {k : ℕ}
    (hSXk : SX.card ≤ k) (hPYk : PY.card ≤ k)
    (hCov : G.IsBipClosed SX PY Covered) :
    ∀ (fuel : ℕ) (Xset Yset : Finset V) (bonus : ℕ),
      1 ≤ bonus →
      (Yset ≠ G.fwdStep PY Xset → 2 ≤ bonus) →
      Xset ⊆ SX →
      Disjoint Xset Covered →
      ((Yset = ∅ ∧ Xset.card = 1) ∨
        (Yset ⊆ G.fwdStep PY Xset ∧ Xset = G.bwdStep SX Yset)) →
      SX.card - Xset.card + bonus ≤ fuel →
      let r := G.fbReachLoop tables SX PY fuel Xset Yset
      Xset ⊆ r.ret.1 ∧
      r.ret.1 ⊆ SX ∧
      Disjoint r.ret.1 Covered ∧
      G.IsBipClosed SX PY r.ret.1 ∧
      (r.ret.2 = ∅ ∨
        (r.ret.2 ⊆ PY ∧
          (∀ x ∈ r.ret.1, ∃ y ∈ r.ret.2, G.Reaches x y) ∧
          (∀ y ∈ r.ret.2, ∃ x ∈ r.ret.1, G.Reaches x y))) ∧
      r.time ≤ (r.ret.1.card - Xset.card + bonus) * (2 * k ^ 2 + 2 * k + 1) := by
  classical
  intro fuel
  have hfwd_eq : ∀ A : Finset V,
      PY.filter (fun y ↦ ∃ x ∈ A, y ∈ tables.fwReach x) = G.fwdStep PY A := by
    intro A; ext y; simp [hfw, fwdStep]
  have hbwd_eq : ∀ B : Finset V,
      SX.filter (fun x ↦ ∃ y ∈ B, x ∈ tables.bwReach y) = G.bwdStep SX B := by
    intro B; ext x; simp [hbw, bwdStep]
  induction fuel with
  | zero =>
    intro _ _ _ hb _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro Xset Yset bonus hb1 hb2 hXsub hXdisj hstate hfuel
    set Ynew := G.fwdStep PY Xset
    set Xnew := if Ynew = ∅ then Xset else G.bwdStep SX Ynew
    set C := 2 * k ^ 2 + 2 * k + 1
    have hstep_cost : (Xset.card * PY.card + PY.card) +
        (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1 ≤ C := by
      have hXc : Xset.card ≤ k := le_trans (Finset.card_le_card hXsub) hSXk
      have hYc : Ynew.card ≤ k :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hPYk
      have h1 : Xset.card * PY.card ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hXc hPYk
      have h2 : Ynew.card * SX.card ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hYc hSXk
      split_ifs <;> omega
    by_cases hYemp : Ynew = ∅
    · have hYset_emp : Yset = ∅ := by
        rcases hstate with ⟨rfl, _⟩ | ⟨hYsub, _⟩
        · rfl
        · exact Finset.subset_empty.1 (hYemp ▸ hYsub)
      have hclosed_X : G.IsBipClosed SX PY Xset := by
        intro u hu y hy huy _ _
        exfalso
        have : y ∈ Ynew := (G.mem_fwdStep PY Xset y).2 ⟨hy, u, hu, huy⟩
        rw [hYemp] at this
        exact Finset.notMem_empty y this
      have hloop_eq : G.fbReachLoop tables SX PY (fuel + 1) Xset Yset =
          ⟨(Xset, ∅), (Xset.card * PY.card + PY.card) + 0 + 1⟩ := by
        unfold fbReachLoop
        dsimp only
        rw [hfwd_eq]
        have hY' : G.fwdStep PY Xset = ∅ := hYemp
        simp [hY', hYset_emp]
      rw [hloop_eq]
      refine ⟨Finset.Subset.rfl, hXsub, hXdisj, hclosed_X, Or.inl rfl, ?_⟩
      dsimp only
      have hstep' : Xset.card * PY.card + PY.card + 0 + 1 ≤ C := by
        simpa [hYemp] using hstep_cost
      exact le_trans hstep' (Nat.le_mul_of_pos_left C (by omega))
    · have hXnew_def : Xnew = G.bwdStep SX Ynew := by simp [Xnew, hYemp]
      have hXnew_sub : Xnew ⊆ SX := by rw [hXnew_def]; exact Finset.filter_subset _ _
      have hX_sub_Xnew : Xset ⊆ Xnew := by
        intro x hx
        rw [hXnew_def, G.mem_bwdStep]
        refine ⟨hXsub hx, ?_⟩
        rcases hstate with ⟨_, hcard1⟩ | ⟨hYsub, hXeq⟩
        · rcases Finset.nonempty_iff_ne_empty.2 hYemp with ⟨y, hy⟩
          rcases ((G.mem_fwdStep PY Xset y).1 hy).2 with ⟨x₀, hx₀, hx₀y⟩
          rcases Finset.card_eq_one.1 hcard1 with ⟨z, hz⟩
          have hx_eq : x = x₀ := by
            have h1 := Finset.mem_singleton.1 (hz ▸ hx)
            have h2 := Finset.mem_singleton.1 (hz ▸ hx₀)
            exact h1.trans h2.symm
          exact ⟨y, hy, hx_eq ▸ hx₀y⟩
        · rw [hXeq, G.mem_bwdStep] at hx
          rcases hx.2 with ⟨y, hy, hxy⟩
          exact ⟨y, hYsub hy, hxy⟩
      have hXnew_disj : Disjoint Xnew Covered := by
        rw [Finset.disjoint_left]
        intro v hv hvCov
        rw [hXnew_def, G.mem_bwdStep] at hv
        rcases hv.2 with ⟨y, hyY, hvy⟩
        rcases (G.mem_fwdStep PY Xset y).1 hyY with ⟨hyPY, u, huX, huy⟩
        have huCov : u ∈ Covered := hCov v hvCov y hyPY hvy u (hXsub huX) huy
        exact Finset.disjoint_left.1 hXdisj huX huCov
      by_cases hstab : Xnew = Xset ∧ Ynew = Yset
      · have hloop_eq : G.fbReachLoop tables SX PY (fuel + 1) Xset Yset =
            ⟨(Xnew, Ynew),
              (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1⟩ := by
          conv_lhs => unfold fbReachLoop
          dsimp only
          rw [hfwd_eq]
          simp only [hbwd_eq]
          change (if Xnew = Xset ∧ Ynew = Yset then
            (⟨(Xnew, Ynew), (Xset.card * PY.card + PY.card) +
              (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1⟩ :
              TimeM ℕ (Finset V × Finset V))
          else _) = _
          have hYset_ne : Yset ≠ ∅ := hstab.2 ▸ hYemp
          simp [hstab, hYset_ne]
        have hstep' :
            (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1 ≤ C := by
          simpa [hYemp] using hstep_cost
        have hclosed_Xnew : G.IsBipClosed SX PY Xnew := by
          intro u hu y hy huy v hv hvy
          have hyY : y ∈ Ynew := (G.mem_fwdStep PY Xset y).2 ⟨hy, u, hstab.1 ▸ hu, huy⟩
          rw [hXnew_def, G.mem_bwdStep]
          exact ⟨hv, y, hyY, hvy⟩
        rw [hloop_eq]
        refine ⟨hX_sub_Xnew, hXnew_sub, hXnew_disj, hclosed_Xnew, Or.inr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact Finset.filter_subset _ _
        · intro x hx
          rw [hXnew_def, G.mem_bwdStep] at hx
          exact hx.2
        · intro y hy
          rcases ((G.mem_fwdStep PY Xset y).1 hy).2 with ⟨x, hx, hxy⟩
          exact ⟨x, hX_sub_Xnew hx, hxy⟩
        · dsimp only
          exact le_trans hstep' (Nat.le_mul_of_pos_left C (by omega))
      · have hYne : Yset ≠ Ynew := by
          intro heq
          apply hstab
          refine ⟨?_, heq.symm⟩
          rcases hstate with ⟨hY0, _⟩ | ⟨_, hXeq⟩
          · exact absurd (heq.symm.trans hY0) hYemp
          · rw [hXnew_def, ← heq, ← hXeq]
        have hb2' : 2 ≤ bonus := hb2 hYne
        have hYnew_sub_fwd : Ynew ⊆ G.fwdStep PY Xnew := by
          intro y hy
          rcases (G.mem_fwdStep PY Xset y).1 hy with ⟨hyPY, x, hx, hxy⟩
          exact (G.mem_fwdStep PY Xnew y).2 ⟨hyPY, x, hX_sub_Xnew hx, hxy⟩
        have hloop_eq : G.fbReachLoop tables SX PY (fuel + 1) Xset Yset =
            (do
              TimeM.tick ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1)
              G.fbReachLoop tables SX PY fuel Xnew Ynew) := by
          conv_lhs => unfold fbReachLoop
          dsimp only
          rw [hfwd_eq]
          simp only [hbwd_eq]
          change (if Xnew = Xset ∧ Ynew = Yset then _
            else do
              TimeM.tick ((Xset.card * PY.card + PY.card) +
                (if Ynew = ∅ then 0 else Ynew.card * SX.card + SX.card) + 1)
              G.fbReachLoop tables SX PY fuel Xnew Ynew) = _
          simp [hstab, hYemp]
        have hstep' :
            (Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1 ≤ C := by
          simpa [hYemp] using hstep_cost
        by_cases hXeq : Xnew = Xset
        · have hYeq_new : Ynew = G.fwdStep PY Xnew := by rw [hXeq]
          have hrec := ih Xnew Ynew 1 le_rfl (fun h ↦ absurd hYeq_new h) hXnew_sub hXnew_disj
            (Or.inr ⟨hYnew_sub_fwd, hXnew_def⟩) (by rw [hXeq]; omega)
          rw [hloop_eq]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          refine ⟨Finset.Subset.trans hX_sub_Xnew hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          have hrt := hrec.2.2.2.2.2
          have hcard_eq : (G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card - Xnew.card =
              (G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card - Xset.card := by rw [hXeq]
          rw [hcard_eq] at hrt
          have hsteps : 1 + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
              Xset.card + 1) ≤
              (G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus := by
            omega
          calc ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1) +
                (G.fbReachLoop tables SX PY fuel Xnew Ynew).time
              ≤ 1 * C + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xset.card + 1) * C := by
                rw [one_mul]; exact Nat.add_le_add hstep' hrt
            _ = (1 + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xset.card + 1)) * C :=
                (Nat.add_mul _ _ _).symm
            _ ≤ ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xset.card + bonus) * C :=
                Nat.mul_le_mul_right C hsteps
        · have hlt : Xset.card < Xnew.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hX_sub_Xnew, Ne.symm hXeq⟩)
          have hXnew_le_SX : Xnew.card ≤ SX.card := Finset.card_le_card hXnew_sub
          have hrec := ih Xnew Ynew 2 (by omega) (fun _ ↦ le_rfl) hXnew_sub hXnew_disj
            (Or.inr ⟨hYnew_sub_fwd, hXnew_def⟩) (by omega)
          rw [hloop_eq]
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          refine ⟨Finset.Subset.trans hX_sub_Xnew hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          have hrt := hrec.2.2.2.2.2
          have hcard2 : Xnew.card ≤ (G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card :=
            Finset.card_le_card hrec.1
          have hsteps : 1 + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
              Xnew.card + 2) ≤
              (G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card - Xset.card + bonus := by
            omega
          calc ((Xset.card * PY.card + PY.card) + (Ynew.card * SX.card + SX.card) + 1) +
                (G.fbReachLoop tables SX PY fuel Xnew Ynew).time
              ≤ 1 * C + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xnew.card + 2) * C := by
                rw [one_mul]; exact Nat.add_le_add hstep' hrt
            _ = (1 + ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xnew.card + 2)) * C :=
                (Nat.add_mul _ _ _).symm
            _ ≤ ((G.fbReachLoop tables SX PY fuel Xnew Ynew).ret.1.card -
                  Xset.card + bonus) * C :=
                Nat.mul_le_mul_right C hsteps

/-- Single closed-check step for a candidate component `(Xset, Yset)`. -/
noncomputable def checkComponentTimed (G : StDAG V) (tables : ReachTables V)
    (Xset Yset : Finset V) : TimeM ℕ (List (Finset V)) := by
  classical
  exact
    if 2 ≤ Xset.card ∧ 2 ≤ Yset.card then
      let res := G.closedCheckTimedWith tables Xset Yset
      ⟨if res.ret = true then [Xset.biUnion tables.fwReach ∩ Yset.biUnion tables.bwReach] else [],
        res.time⟩
    else pure []

/-- Time bound for `checkComponentTimed`. -/
private theorem checkComponentTimed_time_le (G : StDAG V) (Xset Yset : Finset V) :
    (G.checkComponentTimed (G.precomputeReachTimed).ret Xset Yset).time ≤
      8 * (Fintype.card V) ^ 2 := by
  unfold checkComponentTimed
  split_ifs with h2
  · rw [← G.closedCheckTimed_eq Xset Yset]
    exact G.closedCheckTimed_time_le Xset Yset
  · simp

/-- Outer while-loop of Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, lines 5–30) in
`TimeM ℕ`, returning the list of discovered cluster vertex sets. -/
noncomputable def clusterCheckLoop (G : StDAG V) (tables : ReachTables V) (SX PY : Finset V) :
    ℕ → Finset V → TimeM ℕ (List (Finset V))
  | 0, _ => pure []
  | fuel + 1, covered => by
    classical
    exact
      if h : (SX \ covered).Nonempty then do
        let xy ← G.fbReachLoop tables SX PY (SX.card + 2) {h.choose} ∅
        let foundHere ← G.checkComponentTimed tables xy.1 xy.2
        let rest ← G.clusterCheckLoop tables SX PY fuel (covered ∪ xy.1)
        pure (foundHere ++ rest)
      else pure []

/-- **Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, `main.tex:459-498`)** in `TimeM ℕ`
parameterized by precomputed `ReachTables`. -/
noncomputable def clusterCheckTimedWith (G : StDAG V) (tables : ReachTables V)
    (X Y : Finset (V × V)) : TimeM ℕ (List (Finset V)) :=
  G.clusterCheckLoop tables (endVerts X) (startVerts Y) (endVerts X).card ∅

/-- **Algorithm 3 (`ClusterCheck`, `alg:clustercheck`, `main.tex:459-498`)** in `TimeM ℕ`:
partitions `S_X` and `P_Y` into mutually reachable components and returns all closed clusters
between MSPs `X` and `Y`. -/
noncomputable def clusterCheckTimed (G : StDAG V) (X Y : Finset (V × V)) :
    TimeM ℕ (List (Finset V)) :=
  G.clusterCheckTimedWith (G.precomputeReachTimed).ret X Y

/-- Combined soundness and runtime invariant for `clusterCheckLoop`. -/
private theorem clusterCheckLoop_time_and_sound (G : StDAG V) {SX PY : Finset V} {k : ℕ}
    (hSXk : SX.card ≤ k) (hPYk : PY.card ≤ k) :
    ∀ (fuel : ℕ) (covered : Finset V),
      covered ⊆ SX →
      G.IsBipClosed SX PY covered →
      SX.card - covered.card ≤ fuel →
      let r := G.clusterCheckLoop (G.precomputeReachTimed).ret SX PY fuel covered
      ((∀ u ∈ SX, ∀ v ∈ SX, G.predSet u = G.predSet v) →
       (∀ u ∈ PY, ∀ v ∈ PY, G.succSet u = G.succSet v) →
       Disjoint SX PY →
       ∀ V' ∈ r.ret, G.IsCluster V') ∧
      r.time ≤ (SX.card - covered.card) *
        (2 * (2 * k ^ 2 + 2 * k + 1) + 8 * (Fintype.card V) ^ 2) := by
  classical
  have htab := G.precomputeReachTimed_spec
  have hfw : (G.precomputeReachTimed).ret.fwReach = G.fwReach := by rw [htab]
  have hbw : (G.precomputeReachTimed).ret.bwReach = G.bwReach := by rw [htab]
  intro fuel
  induction fuel with
  | zero =>
    intro covered _ _ hfuel
    have heq : SX.card - covered.card = 0 := by omega
    simp [clusterCheckLoop, heq]
  | succ fuel ih =>
    intro covered hcov hclosed hfuel
    unfold clusterCheckLoop
    dsimp only
    split_ifs with hne
    · set x := hne.choose
      have hx_mem : x ∈ SX \ covered := hne.choose_spec
      have hxSX : x ∈ SX := (Finset.mem_sdiff.1 hx_mem).1
      have hxNotCov : x ∉ covered := (Finset.mem_sdiff.1 hx_mem).2
      have hfb := fbReachLoop_spec G (G.precomputeReachTimed).ret hfw hbw hSXk hPYk hclosed
        (SX.card + 2) {x} ∅ 2 (by omega)
        (fun _ ↦ le_rfl) (Finset.singleton_subset_iff.2 hxSX)
        (Finset.disjoint_singleton_left.2 hxNotCov)
        (Or.inl ⟨rfl, Finset.card_singleton x⟩) (by omega)
      set xy := (G.fbReachLoop (G.precomputeReachTimed).ret SX PY (SX.card + 2) {x} ∅).ret
      set Xset := xy.1
      set Yset := xy.2
      have hx_in_X : x ∈ Xset := hfb.1 (Finset.mem_singleton_self x)
      have hXpos : 1 ≤ Xset.card := Finset.card_pos.2 ⟨x, hx_in_X⟩
      have hcov'_sub : covered ∪ Xset ⊆ SX := Finset.union_subset hcov hfb.2.1
      have hcov'_card : (covered ∪ Xset).card = covered.card + Xset.card :=
        Finset.card_union_of_disjoint hfb.2.2.1.symm
      have hcov'_closed : G.IsBipClosed SX PY (covered ∪ Xset) := by
        intro u hu y hy huy v hv hvy
        rcases Finset.mem_union.1 hu with huC | huX
        · exact Finset.mem_union_left _ (hclosed u huC y hy huy v hv hvy)
        · exact Finset.mem_union_right _ (hfb.2.2.2.1 u huX y hy huy v hv hvy)
      have hrec := ih (covered ∪ Xset) hcov'_sub hcov'_closed (by omega)
      set C := 2 * k ^ 2 + 2 * k + 1
      set n := Fintype.card V
      have hfb_time :
          (G.fbReachLoop (G.precomputeReachTimed).ret SX PY (SX.card + 2) {x} ∅).time ≤
            (Xset.card + 1) * C := by
        have h := hfb.2.2.2.2.2
        rw [Finset.card_singleton] at h
        have hcard : (G.fbReachLoop (G.precomputeReachTimed).ret SX PY
            (SX.card + 2) {x} ∅).ret.1.card - 1 + 2 = Xset.card + 1 := by
          change Xset.card - 1 + 2 = Xset.card + 1
          omega
        rw [hcard] at h
        exact h
      have hX_le_rem : Xset.card ≤ SX.card - covered.card := by
        have := Finset.card_le_card hcov'_sub; omega
      constructor
      · intro hSXin hPYout hdisj V' hV'
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append] at hV'
        rcases hV' with hhere | hrest
        · unfold checkComponentTimed at hhere
          split_ifs at hhere with h2
          · dsimp only at hhere
            split_ifs at hhere with hok
            · simp only [List.mem_singleton] at hhere
              rw [hfw, hbw] at hhere
              rcases hfb.2.2.2.2.1 with hY0 | ⟨hYsub, hXY, hYX⟩
              · rw [hY0] at h2; simp at h2
              · have hXin : G.IsInTwins Xset :=
                  ⟨h2.1, fun a ha b hb ↦ hSXin a (hfb.2.1 ha) b (hfb.2.1 hb)⟩
                have hYout : G.IsOutTwins Yset :=
                  ⟨h2.2, fun a ha b hb ↦ hPYout a (hYsub ha) b (hYsub hb)⟩
                have hXYdisj : Disjoint Xset Yset := Disjoint.mono hfb.2.1 hYsub hdisj
                rw [← G.closedCheckTimed_eq Xset Yset] at hok
                have hbv : Xset.biUnion G.fwReach ∩ Yset.biUnion G.bwReach =
                    G.betweenVerts Xset Yset := by
                  ext w; simp [G.mem_betweenVerts]
                rw [hbv] at hhere
                exact hhere ▸ (G.closedCheckTimed_sound hXin hYout hXYdisj hXY hYX hok).2.2
            · simp at hhere
          · simp at hhere
        · exact hrec.1 hSXin hPYout hdisj V' hrest
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have hcc_time : (G.checkComponentTimed (G.precomputeReachTimed).ret Xset Yset).time ≤
            8 * n ^ 2 := G.checkComponentTimed_time_le Xset Yset
        have hlocal : (Xset.card + 1) * C + 8 * n ^ 2 ≤ Xset.card * (2 * C + 8 * n ^ 2) := by
          have h1 : Xset.card + 1 ≤ 2 * Xset.card := by omega
          have h2 : (Xset.card + 1) * C ≤ (2 * Xset.card) * C := Nat.mul_le_mul_right C h1
          have h3 : 8 * n ^ 2 ≤ Xset.card * (8 * n ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
          calc (Xset.card + 1) * C + 8 * n ^ 2
              ≤ (2 * Xset.card) * C + Xset.card * (8 * n ^ 2) := Nat.add_le_add h2 h3
            _ = Xset.card * (2 * C + 8 * n ^ 2) := by ring
        have hrem_split :
            Xset.card + (SX.card - (covered ∪ Xset).card) = SX.card - covered.card := by
          omega
        have hrt := hrec.2
        calc (G.fbReachLoop (G.precomputeReachTimed).ret SX PY (SX.card + 2) {x} ∅).time +
              ((G.checkComponentTimed (G.precomputeReachTimed).ret Xset Yset).time +
                (G.clusterCheckLoop (G.precomputeReachTimed).ret SX PY fuel
                  (covered ∪ Xset)).time)
            ≤ ((Xset.card + 1) * C + 8 * n ^ 2) +
              (SX.card - (covered ∪ Xset).card) * (2 * C + 8 * n ^ 2) := by omega
          _ ≤ Xset.card * (2 * C + 8 * n ^ 2) +
              (SX.card - (covered ∪ Xset).card) * (2 * C + 8 * n ^ 2) :=
              Nat.add_le_add_right hlocal _
          _ = (Xset.card + (SX.card - (covered ∪ Xset).card)) * (2 * C + 8 * n ^ 2) :=
              (Nat.add_mul _ _ _).symm
          _ = (SX.card - covered.card) * (2 * C + 8 * n ^ 2) := by rw [hrem_split]
    · simp only [TimeM.ret_pure, TimeM.time_pure]
      exact ⟨fun _ _ _ _ h ↦ by simp at h, Nat.zero_le _⟩

/-- **Soundness of Algorithm 3 (`ClusterCheck`)**:
For MSPs `X` (FSP/FHSP) and `Y` (FSP/BHSP) with `Disjoint S_X P_Y`, every vertex set emitted
by `clusterCheckTimed G X Y` is a genuine cluster of `G`. -/
theorem clusterCheckTimed_sound (G : StDAG V) {X Y : Finset (V × V)}
    (hXA : G.SyncCondA X) (hYB : G.SyncCondB Y)
    (hdisj : Disjoint (endVerts X) (startVerts Y)) :
    ∀ V' ∈ (G.clusterCheckTimed X Y).ret, G.IsCluster V' := by
  have hSXin : ∀ u ∈ endVerts X, ∀ v ∈ endVerts X, G.predSet u = G.predSet v :=
    fun u hu v hv ↦ by rw [hXA.predSet_eq u hu, hXA.predSet_eq v hv]
  have hPYout : ∀ u ∈ startVerts Y, ∀ v ∈ startVerts Y, G.succSet u = G.succSet v :=
    fun u hu v hv ↦ by rw [hYB.succSet_eq u hu, hYB.succSet_eq v hv]
  have hspec := clusterCheckLoop_time_and_sound G
    (k := max (endVerts X).card (startVerts Y).card)
    (le_max_left _ _) (le_max_right _ _)
    (endVerts X).card ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h) (by simp)
  exact hspec.1 hSXin hPYout hdisj

/-- **Runtime bound of Algorithm 3 (`ClusterCheck`, `main.tex:692-707`)**:
For any MSPs `X, Y ∈ V^M`, `(G.clusterCheckTimed X Y).time ≤ 18 * k * n²` (`O(k · n²)`). -/
theorem clusterCheckTimed_time_le (G : StDAG V) {X Y : Finset (V × V)}
    (hX : G.IsMSP X) (hY : G.IsMSP Y) :
    (G.clusterCheckTimed X Y).time ≤ 18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
  set k := G.maxSyncpointWidth; set n := Fintype.card V
  have hSXk : (endVerts X).card ≤ k := G.card_endVerts_le_maxSyncpointWidth hX
  have hPYk : (startVerts Y).card ≤ k := G.card_startVerts_le_maxSyncpointWidth hY
  have hk_le_n : k ≤ n := G.maxSyncpointWidth_le_card
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 G.nonempty_verts
  have h1 := (clusterCheckLoop_time_and_sound G hSXk hPYk
    (endVerts X).card ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h) (by simp)).2
  simp only [Finset.card_empty, Nat.sub_zero] at h1
  have hk2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk_le_n 2
  have hk_sq : k ≤ n ^ 2 := le_trans hk_le_n (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
  have h1_sq : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
  have hinner : 2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2 ≤ 18 * n ^ 2 := by omega
  calc (G.clusterCheckTimed X Y).time
      ≤ (endVerts X).card * (2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2) := h1
    _ ≤ k * (18 * n ^ 2) := Nat.mul_le_mul hSXk hinner
    _ = 18 * k * n ^ 2 := by ring

/-- Refined `15 * k * n²` bound for Algorithm 3 when `2 ≤ n`. -/
private theorem clusterCheckTimed_time_le_fifteen (G : StDAG V) {X Y : Finset (V × V)}
    (hn2 : 2 ≤ Fintype.card V) (hX : G.IsMSP X) (hY : G.IsMSP Y) :
    (G.clusterCheckTimed X Y).time ≤ 15 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
  set k := G.maxSyncpointWidth; set n := Fintype.card V
  have hSXk : (endVerts X).card ≤ k := G.card_endVerts_le_maxSyncpointWidth hX
  have hPYk : (startVerts Y).card ≤ k := G.card_startVerts_le_maxSyncpointWidth hY
  have hk_le_n : k ≤ n := G.maxSyncpointWidth_le_card
  have h1 := (clusterCheckLoop_time_and_sound G hSXk hPYk
    (endVerts X).card ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h) (by simp)).2
  simp only [Finset.card_empty, Nat.sub_zero] at h1
  have hinner : 2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2 ≤ 15 * n ^ 2 := by nlinarith
  calc (G.clusterCheckTimed X Y).time
      ≤ (endVerts X).card * (2 * (2 * k ^ 2 + 2 * k + 1) + 8 * n ^ 2) := h1
    _ ≤ k * (15 * n ^ 2) := Nat.mul_le_mul hSXk hinner
    _ = 15 * k * n ^ 2 := by ring

/-! ### Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`) & Theorem 1 (`thm:complexity`) -/

/-- Relevance filter for MSP vertex-paths (`main.tex:421-423, 1098`):
length `≥ 2`, starting at an FSP or FHSP (`SyncCondA`), ending at an FSP or BHSP (`SyncCondB`). -/
def IsRelevantMSPPath (G : StDAG V) (p : List G.MSP) : Prop :=
  ∃ hne : p ≠ [],
    2 ≤ p.length ∧
    G.SyncCondA (p.head hne).1 ∧
    G.SyncCondB (p.getLast hne).1

/-- Bucket-sort a list of paths in increasing order of length across `0 .. maxLen`
(matching `main.tex:425-427, 1099`). -/
def sortByLengthUpTo {α : Type*} (maxLen : ℕ) (ps : List (List α)) : List (List α) :=
  (sortByLengthUpToTimed maxLen ps).ret

/-- Guarded single-pair cluster check used inside Algorithm 2 (line 13 of `alg:findallminclust`). -/
noncomputable def checkMSPPairTimed (G : StDAG V) (tables : ReachTables V) (X Y : G.MSP) :
    TimeM ℕ (List (Finset V)) := by
  classical
  exact
    if 2 ≤ (endVerts X.1).card ∧ 2 ≤ (startVerts Y.1).card ∧
        Disjoint (endVerts X.1) (startVerts Y.1) then
      G.clusterCheckTimedWith tables X.1 Y.1
    else pure []

/-- Main loop of Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`, lines 7–19) in
`TimeM ℕ`, processing relevant MSP-paths in order of increasing length with Section 4.3
pointer-and-separator superpath deletion (`deleteSuperpathsTimed`, `main.tex:523-537`). -/
noncomputable def findAllMinClustersLoop (G : StDAG V) [Fintype G.MSP] [DecidableEq G.MSP]
    (tables : ReachTables V) (idx : SuperpathIndex G.MSP)
    (hptrs_len : ∀ q, (idx.downPtrs q).length ≤ Fintype.card G.MSP)
    (allPaths : Finset (List G.MSP)) :
    List (List G.MSP) → Finset (List G.MSP) → TimeM ℕ (List (Finset V))
  | [], _ => pure []
  | p :: ps, deleted => by
    classical
    exact
      if p ∈ deleted then do
        TimeM.tick 1
        G.findAllMinClustersLoop tables idx hptrs_len allPaths ps deleted
      else if hne : p ≠ [] then do
        TimeM.tick 1
        let foundClusters ← G.checkMSPPairTimed tables (p.head hne) (p.getLast hne)
        let deleted' ←
          if foundClusters.isEmpty then pure deleted
          else deleteSuperpathsTimed idx hptrs_len allPaths p deleted
        let rest ← G.findAllMinClustersLoop tables idx hptrs_len allPaths ps deleted'
        pure (foundClusters ++ rest)
      else
        G.findAllMinClustersLoop tables idx hptrs_len allPaths ps deleted

/-- **Algorithm 2 (`FindAllMinClusters`, `alg:findallminclust`, `main.tex:417-446`)** in
`TimeM ℕ`:
1. Precomputes topological order and reachability tables (`O(n²)`).
2. Runs Algorithm 5 augmented with Section 4.3 pointers/separators
   (`computeSuperpathIndexTimed G.mspDigraph`, `O(N · 2^N)`).
3. Filters relevant MSP-paths (FSP/FHSP start to FSP/BHSP end, edge-length `≥ 1`),
   bucket-sorted by increasing length (`sortByLengthUpToTimed`).
4. Sweeps all relevant MSP-paths calling `ClusterCheck` (`Algorithm 3`) and deleting
   superpaths of successful paths via `deleteSuperpathsTimed`. -/
noncomputable def findAllMinClustersTimed (G : StDAG V) : TimeM ℕ (List (Finset V)) := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  exact do
    let tables ← G.precomputeReachTimed
    let idx ← computeSuperpathIndexTimed G.mspDigraph
    if hptrs_len : ∀ q, (idx.downPtrs q).length ≤ Fintype.card G.MSP then
      let allList := Finset.univ.toList.flatMap idx.pathsTo
      let nontrivial := allList.filter (fun p ↦ 2 ≤ p.length)
      let relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
      TimeM.tick (nontrivial.length + relevant.length)
      let ordered ← sortByLengthUpToTimed (Fintype.card G.MSP) relevant
      G.findAllMinClustersLoop tables idx hptrs_len allList.toFinset ordered ∅
    else pure []

/-- Soundness and amortized pointer/separator time bound for `findAllMinClustersLoop`. -/
private theorem findAllMinClustersLoop_spec (G : StDAG V) [Fintype G.MSP] [DecidableEq G.MSP]
    [DecidableRel G.mspDigraph.Adj]
    (allPaths : Finset (List G.MSP))
    (hall_iff : ∀ q, q ∈ allPaths ↔ StDAG.IsVertexPath G.mspDigraph q)
    (C_cc : ℕ)
    (hcc : ∀ X Y : G.MSP,
      (G.checkMSPPairTimed (G.precomputeReachTimed).ret X Y).time ≤ C_cc)
    (ps : List (List G.MSP)) (deleted : Finset (List G.MSP))
    (hdel_sub : deleted ⊆ allPaths)
    (hdel_closed : ∀ d ∈ deleted,
      ∀ q' ∈ (computeSuperpathIndexTimed G.mspDigraph).ret.downPtrs d, q' ∈ deleted)
    (hps_rel : ∀ p ∈ ps, G.IsRelevantMSPPath p)
    (hps_vp : ∀ p ∈ ps, StDAG.IsVertexPath G.mspDigraph p) :
    let idx := (computeSuperpathIndexTimed G.mspDigraph).ret
    let hptrs_len := (computeSuperpathIndexTimed_spec G.mspDigraph G.mspDigraph_acyclic).2.2.2.2.2
    let r := G.findAllMinClustersLoop (G.precomputeReachTimed).ret idx hptrs_len
      allPaths ps deleted
    (∀ V' ∈ r.ret, G.IsCluster V') ∧
    r.time ≤ ps.length * (1 + C_cc) +
      (ps.length + 3 * (ps.map (fun p ↦ (scanBlock p.length (idx.suffixMap p)).length)).sum) +
      (2 * Fintype.card G.MSP + 2) * (allPaths.card - deleted.card) := by
  classical
  induction ps generalizing deleted with
  | nil => simp [findAllMinClustersLoop]
  | cons p ps ih =>
    have hp_rel : G.IsRelevantMSPPath p := hps_rel p List.mem_cons_self
    have hp_vp : StDAG.IsVertexPath G.mspDigraph p := hps_vp p List.mem_cons_self
    have hps_tail_rel : ∀ q ∈ ps, G.IsRelevantMSPPath q :=
      fun q hq ↦ hps_rel q (List.mem_cons_of_mem p hq)
    have hps_tail_vp : ∀ q ∈ ps, StDAG.IsVertexPath G.mspDigraph q :=
      fun q hq ↦ hps_vp q (List.mem_cons_of_mem p hq)
    dsimp only
    rw [findAllMinClustersLoop.eq_def]
    dsimp only
    split_ifs with hpd hne
    · have hrec := ih deleted hdel_sub hdel_closed hps_tail_rel hps_tail_vp
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons,
        List.map_cons, List.sum_cons]
      refine ⟨hrec.1, ?_⟩
      have hrt := hrec.2
      have hmul : (ps.length + 1) * (1 + C_cc) = (1 + C_cc) + ps.length * (1 + C_cc) := by ring
      omega
    · rcases hp_rel with ⟨_, _, hXA, hYB⟩
      set X := p.head hne
      set Y := p.getLast hne
      have hfc_sound : ∀ V' ∈ (G.checkMSPPairTimed (G.precomputeReachTimed).ret X Y).ret,
          G.IsCluster V' := by
        intro V' hV'
        unfold checkMSPPairTimed at hV'
        split_ifs at hV' with hcond
        · exact G.clusterCheckTimed_sound hXA hYB hcond.2.2 V' hV'
        · simp at hV'
      have hfc_time := hcc X Y
      by_cases hemp : (G.checkMSPPairTimed (G.precomputeReachTimed).ret X Y).ret.isEmpty = true
      · have hrec := ih deleted hdel_sub hdel_closed hps_tail_rel hps_tail_vp
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hemp, ↓reduceIte,
          TimeM.ret_pure, TimeM.time_pure, zero_add, List.length_cons, List.map_cons,
          List.sum_cons]
        refine ⟨fun V' hV' ↦ ?_, ?_⟩
        · rcases List.mem_append.1 hV' with h1 | h2
          · exact hfc_sound V' h1
          · exact hrec.1 V' h2
        · have hrt := hrec.2
          have hmul : (ps.length + 1) * (1 + C_cc) = (1 + C_cc) + ps.length * (1 + C_cc) := by
            ring
          omega
      · have hd := deleteSuperpathsTimed_spec G.mspDigraph G.mspDigraph_acyclic allPaths
          hall_iff hp_vp hdel_sub hdel_closed
        set hptrs := (computeSuperpathIndexTimed_spec G.mspDigraph G.mspDigraph_acyclic).2.2.2.2.2
        set del := deleteSuperpathsTimed (computeSuperpathIndexTimed G.mspDigraph).ret
          hptrs allPaths p deleted
        have hrec := ih del.ret hd.2.1 hd.2.2.1 hps_tail_rel hps_tail_vp
        have hdel_le_del' : deleted.card ≤ del.ret.card := by
          refine Finset.card_le_card ?_
          rw [hd.1]
          exact Finset.subset_union_left
        have hdel'_le_all : del.ret.card ≤ allPaths.card := Finset.card_le_card hd.2.1
        have htelescope :
            (2 * Fintype.card G.MSP + 2) * (del.ret.card - deleted.card) +
            (2 * Fintype.card G.MSP + 2) * (allPaths.card - del.ret.card) =
            (2 * Fintype.card G.MSP + 2) * (allPaths.card - deleted.card) := by
          rw [← Nat.mul_add, show (del.ret.card - deleted.card) + (allPaths.card - del.ret.card) =
            allPaths.card - deleted.card by omega]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
          hemp, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]
        refine ⟨fun V' hV' ↦ ?_, ?_⟩
        · rcases List.mem_append.1 hV' with h1 | h2
          · exact hfc_sound V' h1
          · exact hrec.1 V' h2
        · have hrt := hrec.2
          have hdt := hd.2.2.2
          dsimp only [del] at *
          have hmul : (ps.length + 1) * (1 + C_cc) = (1 + C_cc) + ps.length * (1 + C_cc) := by
            ring
          omega
    · rcases hp_rel with ⟨hne', _, _, _⟩
      exact absurd hne' hne

private theorem allList_props (G : StDAG V) [Fintype G.MSP] [DecidableEq G.MSP]
    [DecidableRel G.mspDigraph.Adj] [DecidablePred G.IsRelevantMSPPath] :
    let idx := (computeSuperpathIndexTimed G.mspDigraph).ret
    let allList := Finset.univ.toList.flatMap idx.pathsTo
    let nontrivial := allList.filter (fun p ↦ 2 ≤ p.length)
    let relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
    allList.Nodup ∧
    (∀ q, q ∈ allList.toFinset ↔ StDAG.IsVertexPath G.mspDigraph q) ∧
    nontrivial.length ≤ 2 ^ Fintype.card G.MSP ∧
    allList.toFinset.card ≤ 2 ^ Fintype.card G.MSP ∧
    (∀ p ∈ relevant, p.length ≤ Fintype.card G.MSP) ∧
    (∀ p ∈ relevant, G.IsRelevantMSPPath p) ∧
    (∀ p ∈ relevant, StDAG.IsVertexPath G.mspDigraph p) := by
  classical
  have hspec := computeSuperpathIndexTimed_spec G.mspDigraph G.mspDigraph_acyclic
  have htopo := isTopologicalOrder_dagTopoOrder G.mspDigraph G.mspDigraph_acyclic
  set idx := (computeSuperpathIndexTimed G.mspDigraph).ret
  set allList := Finset.univ.toList.flatMap idx.pathsTo
  set nontrivial := allList.filter (fun p ↦ 2 ≤ p.length)
  set relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
  have hall_nd : allList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ (hspec.1 v).1, ?_⟩
    refine (Finset.nodup_toList Finset.univ).pairwise_of_forall_ne fun u _ v _ huv p hpu hpv ↦ ?_
    have hu := ((hspec.1 u).2 p).1 hpu
    have hv := ((hspec.1 v).2 p).1 hpv
    exact huv (Option.some.inj (hu.2.symm.trans hv.2))
  have hall_iff : ∀ q, q ∈ allList.toFinset ↔ StDAG.IsVertexPath G.mspDigraph q := by
    intro q
    simp only [allList, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact (((hspec.1 v).2 q).1 hv).1
    · intro hq
      refine ⟨q.getLast hq.ne_nil, ((hspec.1 _).2 q).2 ⟨hq, List.getLast?_eq_some_getLast _⟩⟩
  have hvp_le : (allVertexPaths G.mspDigraph).length ≤ 2 ^ Fintype.card G.MSP :=
    le_trans (length_allVertexPaths_le G.mspDigraph G.mspDigraph_acyclic) (Nat.sub_le _ _)
  have hall_card : allList.toFinset.card ≤ 2 ^ Fintype.card G.MSP := by
    have heq : allList.toFinset = (allVertexPaths G.mspDigraph).toFinset := by
      ext q
      rw [hall_iff q, List.mem_toFinset,
        (allVertexPaths_nodup_and_mem G.mspDigraph G.mspDigraph_acyclic).2 q]
    rw [heq]
    exact le_trans (List.toFinset_card_le _) hvp_le
  have hnt_le : nontrivial.length ≤ 2 ^ Fintype.card G.MSP := by
    have hnd : nontrivial.Nodup := hall_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine le_trans (Finset.card_le_card ?_) hall_card
    intro p hp
    exact List.mem_toFinset.2 (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
  refine ⟨hall_nd, hall_iff, hnt_le, hall_card, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp_nt : p ∈ nontrivial := (List.mem_filter.1 hp).1
    have hp_vp : StDAG.IsVertexPath G.mspDigraph p :=
      (hall_iff p).1 (List.mem_toFinset.2 (List.mem_filter.1 hp_nt).1)
    rw [← List.toFinset_card_of_nodup (nodup_of_isVertexPath htopo hp_vp)]
    exact Finset.card_le_univ _
  · exact of_decide_eq_true (List.mem_filter.1 hp).2
  · exact (hall_iff p).1 (List.mem_toFinset.2 (List.mem_filter.1 (List.mem_filter.1 hp).1).1)

/-- **Soundness of Algorithm 2 (`FindAllMinClusters`)**:
Every vertex set emitted by `findAllMinClustersTimed G` induces a genuine cluster of `G`. -/
theorem findAllMinClustersTimed_sound (G : StDAG V) :
    ∀ V' ∈ (G.findAllMinClustersTimed).ret, G.IsCluster V' := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  have hprops := G.allList_props
  set idx := (computeSuperpathIndexTimed G.mspDigraph).ret
  have hptrs_len := (computeSuperpathIndexTimed_spec G.mspDigraph G.mspDigraph_acyclic).2.2.2.2.2
  set allList := Finset.univ.toList.flatMap idx.pathsTo
  set nontrivial := allList.filter (fun p ↦ 2 ≤ p.length)
  set relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
  have hord := sortByLengthUpToTimed_spec (Fintype.card G.MSP) relevant hprops.2.2.2.2.1
  have hcc : ∀ X Y : G.MSP,
      (G.checkMSPPairTimed (G.precomputeReachTimed).ret X Y).time ≤
        18 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
    intro X Y; unfold checkMSPPairTimed
    split_ifs
    · exact G.clusterCheckTimed_time_le X.2 Y.2
    · simp
  have hloop := G.findAllMinClustersLoop_spec allList.toFinset hprops.2.1 _ hcc
    (sortByLengthUpToTimed (Fintype.card G.MSP) relevant).ret ∅
    (Finset.empty_subset _) (fun _ h ↦ by simp at h)
    (fun p hp ↦ hprops.2.2.2.2.2.1 p ((hord.1 p).1 hp))
    (fun p hp ↦ hprops.2.2.2.2.2.2 p ((hord.1 p).1 hp))
  intro V' hV'
  unfold findAllMinClustersTimed at hV'
  simp only [TimeM.ret_bind] at hV'
  split_ifs at hV' with hlen
  · simp only [TimeM.ret_bind] at hV'
    exact hloop.1 V' hV'
  · exact absurd hptrs_len hlen

/-- Every call to `findAllMinClustersTimed` takes strictly positive time. -/
theorem findAllMinClustersTimed_time_pos (G : StDAG V) :
    0 < (G.findAllMinClustersTimed).time := by
  classical
  have hpre : 0 < G.precomputeReachTimed.time := G.precomputeReachTimed_time_pos
  unfold findAllMinClustersTimed
  simp only [TimeM.time_bind]
  omega

/-- **Theorem 1 (`thm:complexity`, `main.tex:655-665`)**:
Given a nontrivial non-redundant st-DAG `G = (V, E)` and its associated MSP-DAG `G^M`,
with `n = |V|`, `N = |V^M|`, and
`k = max { max_{X ∈ V^M} |S_X|, max_{Y ∈ V^M} |P_Y| }`,
the overall runtime of Algorithm 2 (`FindAllMinClusters`) satisfies
`(G.findAllMinClustersTimed).time ≤ 30 * k * n² * 2^N`. -/
theorem theorem_complexity (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    (G.findAllMinClustersTimed).time ≤
      30 * G.maxSyncpointWidth * (Fintype.card V) ^ 2 * 2 ^ G.mspCount := by
  classical
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  set n := Fintype.card V
  set N := G.mspCount
  set k := G.maxSyncpointWidth
  have hcardMSP : Fintype.card G.MSP = N := G.card_msp_eq_mspCount
  have hNk : 1 ≤ k ∧ N < k * n ^ 2 := G.mspCount_lt_width_mul_sq hnr hst
  have hn2 : 2 ≤ n := by
    have : ({G.s, G.t} : Finset V).card ≤ n := Finset.card_le_univ _
    rwa [Finset.card_pair hst] at this
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have hkn2_ge4 : 4 ≤ k * n ^ 2 := by nlinarith
  have hN1_le_kn2 : N + 1 ≤ k * n ^ 2 := by omega
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
  have hNp1_pow : N + 1 ≤ 2 ^ N := by
    clear h4 hkn2_ge4 hN1_le_kn2 hNk hpow hcardMSP
    induction N with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have hprops := G.allList_props
  set idx := (computeSuperpathIndexTimed G.mspDigraph).ret
  have hptrs_len := (computeSuperpathIndexTimed_spec G.mspDigraph G.mspDigraph_acyclic).2.2.2.2.2
  set allList := Finset.univ.toList.flatMap idx.pathsTo
  set nontrivial := allList.filter (fun p ↦ 2 ≤ p.length)
  set relevant := nontrivial.filter (fun p ↦ decide (G.IsRelevantMSPPath p))
  have hord := sortByLengthUpToTimed_spec (Fintype.card G.MSP) relevant hprops.2.2.2.2.1
  set ordered := (sortByLengthUpToTimed (Fintype.card G.MSP) relevant).ret
  have hord_nd : ordered.Nodup := hord.2.2.1 ((hprops.1.filter _).filter _)
  have hcc : ∀ X Y : G.MSP,
      (G.checkMSPPairTimed (G.precomputeReachTimed).ret X Y).time ≤ 15 * k * n ^ 2 := by
    intro X Y; unfold checkMSPPairTimed
    split_ifs
    · exact G.clusterCheckTimed_time_le_fifteen hn2 X.2 Y.2
    · simp
  have hloop := G.findAllMinClustersLoop_spec allList.toFinset hprops.2.1 (15 * k * n ^ 2) hcc
    ordered ∅ (Finset.empty_subset _) (fun _ h ↦ by simp at h)
    (fun p hp ↦ hprops.2.2.2.2.2.1 p ((hord.1 p).1 hp))
    (fun p hp ↦ hprops.2.2.2.2.2.2 p ((hord.1 p).1 hp))
  have hpre : G.precomputeReachTimed.time ≤ 4 * n ^ 2 := G.precomputeReachTimed_time_le_four
  have hidx : (computeSuperpathIndexTimed G.mspDigraph).time ≤ (2 * N + 4) * 2 ^ N := by
    simpa [hcardMSP] using computeSuperpathIndexTimed_time_le G.mspDigraph G.mspDigraph_acyclic
  have hnt_le : nontrivial.length ≤ 2 ^ N := hcardMSP ▸ hprops.2.2.1
  have hrel_le : relevant.length ≤ 2 ^ N := le_trans (List.length_filter_le _ _) hnt_le
  have hall_card : allList.toFinset.card ≤ 2 ^ N := hcardMSP ▸ hprops.2.2.2.1
  have hscan_sum :
      (ordered.map (fun p ↦ (scanBlock p.length (idx.suffixMap p)).length)).sum ≤ N * 2 ^ N := by
    have hsb := sum_scanBlock_length_le G.mspDigraph G.mspDigraph_acyclic allList.toFinset
      hprops.2.1 ordered hord_nd (fun p hp ↦ hprops.2.2.2.2.2.2 p ((hord.1 p).1 hp))
    rw [hcardMSP] at hsb
    exact le_trans hsb (Nat.mul_le_mul_left N hall_card)
  have htime_eq : (G.findAllMinClustersTimed).time =
      G.precomputeReachTimed.time +
      (computeSuperpathIndexTimed G.mspDigraph).time +
      (nontrivial.length + relevant.length +
        (sortByLengthUpToTimed (Fintype.card G.MSP) relevant).time) +
      (G.findAllMinClustersLoop (G.precomputeReachTimed).ret idx hptrs_len
        allList.toFinset ordered ∅).time := by
    unfold findAllMinClustersTimed
    dsimp only
    simp only [TimeM.time_bind]
    split_ifs with hlen
    · simp only [TimeM.time_bind, TimeM.time_tick]
      dsimp only [idx, allList, nontrivial, relevant, ordered]
      omega
    · exact absurd hptrs_len hlen
  rw [htime_eq]
  have ht1 : G.precomputeReachTimed.time ≤ 4 * k * n ^ 2 * 2 ^ N := by
    have : 4 * n ^ 2 ≤ 4 * k * n ^ 2 := by nlinarith
    exact le_trans hpre (le_trans this (Nat.le_mul_of_pos_right _ hpow))
  have ht2 : (computeSuperpathIndexTimed G.mspDigraph).time ≤ 3 * k * n ^ 2 * 2 ^ N := by
    have h1 : 2 * N + 4 ≤ 3 * (k * n ^ 2) := by omega
    exact le_trans hidx (Nat.mul_le_mul_right _ h1 |>.trans_eq (by ring))
  have ht3 : nontrivial.length + relevant.length +
      (sortByLengthUpToTimed (Fintype.card G.MSP) relevant).time ≤ 2 * k * n ^ 2 * 2 ^ N := by
    rw [hord.2.2.2, hcardMSP]
    have h5 : nontrivial.length + relevant.length + (2 * relevant.length + N + 1) ≤
        5 * 2 ^ N := by omega
    have hkn : 5 ≤ 2 * (k * n ^ 2) := by omega
    exact le_trans h5 (Nat.mul_le_mul_right _ hkn |>.trans_eq (by ring))
  have ht4 : (G.findAllMinClustersLoop (G.precomputeReachTimed).ret idx hptrs_len
      allList.toFinset ordered ∅).time ≤ 20 * k * n ^ 2 * 2 ^ N := by
    have hlt := hloop.2
    rw [hord.2.1, Finset.card_empty, Nat.sub_zero,
      show 2 * Fintype.card G.MSP + 2 = 2 * N + 2 by rw [hcardMSP]] at hlt
    have hmul1 : relevant.length * (1 + 15 * k * n ^ 2) ≤ 2 ^ N * (1 + 15 * k * n ^ 2) :=
      Nat.mul_le_mul_right _ hrel_le
    have hmul2 : (2 * N + 2) * allList.toFinset.card ≤ (2 * N + 2) * 2 ^ N :=
      Nat.mul_le_mul_left _ hall_card
    have hsum20 : (1 + 15 * k * n ^ 2) + 1 + 3 * N + (2 * N + 2) ≤ 20 * k * n ^ 2 := by
      rw [mul_assoc 15 k (n ^ 2), mul_assoc 20 k (n ^ 2)]
      omega
    calc _ ≤ relevant.length * (1 + 15 * k * n ^ 2) +
            (relevant.length + 3 * (ordered.map (fun p ↦
              (scanBlock p.length (idx.suffixMap p)).length)).sum) +
            (2 * N + 2) * allList.toFinset.card := hlt
      _ ≤ 2 ^ N * (1 + 15 * k * n ^ 2) + (2 ^ N + 3 * (N * 2 ^ N)) + (2 * N + 2) * 2 ^ N :=
          Nat.add_le_add
            (Nat.add_le_add hmul1 (Nat.add_le_add hrel_le (Nat.mul_le_mul_left 3 hscan_sum)))
            hmul2
      _ = ((1 + 15 * k * n ^ 2) + 1 + 3 * N + (2 * N + 2)) * 2 ^ N := by ring
      _ ≤ (20 * k * n ^ 2) * 2 ^ N := Nat.mul_le_mul_right _ hsum20
      _ = 20 * k * n ^ 2 * 2 ^ N := by ring
  calc _ ≤ 4 * k * n ^ 2 * 2 ^ N + 3 * k * n ^ 2 * 2 ^ N +
        2 * k * n ^ 2 * 2 ^ N + 20 * k * n ^ 2 * 2 ^ N := by omega
    _ = 29 * k * n ^ 2 * 2 ^ N := by ring
    _ ≤ 30 * k * n ^ 2 * 2 ^ N := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- **Theorem 1 (Big-O form, `thm:complexity`, `main.tex:655-665`)**:
There exists a universal constant `C` such that for every finite nontrivial non-redundant
st-DAG `G`, Algorithm 2 (`FindAllMinClusters`) terminates in at most
`C * k * n² * 2^N` operations. -/
theorem theorem_complexity_bigO.{u} :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : StDAG V),
      G.IsNonRedundant → G.s ≠ G.t →
      (G.findAllMinClustersTimed).time ≤
        C * G.maxSyncpointWidth * (Fintype.card V) ^ 2 * 2 ^ G.mspCount :=
  ⟨30, fun G hnr hst ↦ G.theorem_complexity hnr hst⟩

end StDAG

end Papers.arxiv_2603_26538
