module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2604_20457.ChordalPEO

/-!
# Polynomial-Time Edmonds–Karp Minimum `s`-`t` Cut Solver on List Tables

This module implements a self-contained polynomial-time Edmonds–Karp maximum-flow / minimum-cut
solver `edmondsKarpMinCut : List (List ℕ) → List Bool` operating directly on `m × m` binary-encoded
natural capacity matrices (`encList (encList encNat)`) with source `0` and sink `1`.

## Main definitions

* `matGet`, `natMin`, `resCapTable`, `networkOfCapTable`.
* `bfsLayer`, `bfsTable`, `bottleneckTable`, `augmentTable`, `edmondsKarpStep`,
  `edmondsKarpMinCut`.

## Main results

* `edmondsKarpMinCut_isMinCut`: on any capacity matrix `cap` with `2 ≤ cap.length`,
  `edmondsKarpMinCut cap` has length `cap.length` and represents an exact minimum `s`-`t` cut of
  `networkOfCapTable cap` (proved via
  `Cslib.Algorithms.Lean.MaxFlow.Network.shortestAugmentingSeq_length_le` and
  `Flow.isMaxFlow_iff_not_exists_augmentingPath`).
* `computableInPolyTime_edmondsKarpMinCut`:
  `ComputableInPolyTime edmondsKarpMinCut (encList (encList encNat)) encBits`.
-/

public section

namespace Papers.arxiv_2604_20457

open Cslib.Algorithms.Lean.MaxFlow Turing.MultiTapeTM

section TableDefinitions

/-- Entry `(u, v)` of a natural matrix represented as `List (List ℕ)`. -/
def matGet (mat : List (List ℕ)) (u v : ℕ) : ℕ :=
  (mat.getD u []).getD v 0

/-- Minimum of two natural numbers written with `<` for direct binary poly-time certification. -/
def natMin (a b : ℕ) : ℕ :=
  if a < b then a else b

theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; split_ifs <;> omega

/-- Residual capacity `(cap[u][v] - flow[u][v]) + flow[v][u]` on list tables. -/
def resCapTable (cap flow : List (List ℕ)) (u v : ℕ) : ℕ :=
  (matGet cap u v - matGet flow u v) + matGet flow v u

/-- Flow network on `Fin cap.length` with source `0`, sink `1`, and capacities `matGet cap`. -/
def networkOfCapTable (cap : List (List ℕ)) (hm : 2 ≤ cap.length) :
    Network (Fin cap.length) where
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩
  cap u v := matGet cap u.1 v.1

theorem networkOfCapTable_s_val (cap : List (List ℕ)) (hm : 2 ≤ cap.length) :
    (networkOfCapTable cap hm).s.1 = 0 := by rfl

theorem networkOfCapTable_t_val (cap : List (List ℕ)) (hm : 2 ≤ cap.length) :
    (networkOfCapTable cap hm).t.1 = 1 := by rfl

theorem networkOfCapTable_cap_eq (cap : List (List ℕ)) (hm : 2 ≤ cap.length)
    (u v : Fin cap.length) :
    (networkOfCapTable cap hm).cap u v = (cap.getD u.1 []).getD v.1 0 := by rfl

/-- One synchronous BFS layer expansion over `0 .. cap.length - 1`: each undiscovered vertex `v`
with a discovered residual predecessor `u` records `v :: revPath[u]`. -/
def bfsLayer (cap flow : List (List ℕ)) (tbl : List (Option (List ℕ))) :
    List (Option (List ℕ)) :=
  (List.range cap.length).map fun v ↦
    (tbl.getD v none).elim
      (((List.range cap.length).find? fun u ↦
          (tbl.getD u none).isSome && decide (0 < resCapTable cap flow u v)).elim
        none
        fun u ↦ (tbl.getD u none).map (v :: ·))
      some

/-- Run `cap.length - 1` synchronous BFS layers from source `0`. -/
def bfsTable (cap flow : List (List ℕ)) : List (Option (List ℕ)) :=
  let m := cap.length
  let init := listSet (List.replicate m none) 0 (some [0])
  (bfsLayer cap flow)^[m - 1] init

/-- Compute the bottleneck residual capacity along an arc list `arcs`. -/
def bottleneckTable (cap flow : List (List ℕ)) (arcs : List (ℕ × ℕ)) : ℕ :=
  if arcs.isEmpty then 0
  else
    let e₀ := arcs.headD (0, 0)
    arcs.tail.foldl (fun acc e ↦ natMin acc (resCapTable cap flow e.1 e.2))
      (resCapTable cap flow e₀.1 e₀.2)

/-- Augment a flow table along a simple `0`-`1` path `p`, matching `Flow.augmentFun` and clamping
entries to `matGet cap u v` for unconditional size bounds. -/
def augmentTable (cap flow : List (List ℕ)) (p : List ℕ) : List (List ℕ) :=
  let arcs := p.zip p.tail
  let δ := bottleneckTable cap flow arcs
  (List.range cap.length).map fun u ↦
    (List.range cap.length).map fun v ↦
      if arcs.any (fun e ↦ e.1 == u && e.2 == v) then
        natMin (matGet cap u v) (matGet flow u v + (δ - natMin δ (matGet flow v u)))
      else if arcs.any (fun e ↦ e.1 == v && e.2 == u) then
        natMin (matGet cap u v) (matGet flow u v - natMin δ (matGet flow u v))
      else
        natMin (matGet cap u v) (matGet flow u v)

/-- One Edmonds–Karp augmentation step on a flow table: run BFS; if `1` is reached, augment along
the shortest path `rp.reverse`, otherwise leave `flow` unchanged. -/
def edmondsKarpStep (cap flow : List (List ℕ)) : List (List ℕ) :=
  ((bfsTable cap flow).getD 1 none).elim flow fun rp ↦ augmentTable cap flow rp.reverse

/-- Compute a minimum `0`-`1` cut bit-vector by running `m^3` Edmonds–Karp iterations (where
`m = cap.length`) followed by a final residual reachability BFS. -/
def edmondsKarpMinCut (cap : List (List ℕ)) : List Bool :=
  let m := cap.length
  let zeroFlow := List.replicate m (List.replicate m 0)
  let finalFlow := (edmondsKarpStep cap)^[m * m * m] zeroFlow
  let finalBfs := bfsTable cap finalFlow
  (List.range m).map fun v ↦ (finalBfs.getD v none).isSome

end TableDefinitions

section CorrectnessProof

private lemma zip_tail_eq_pathArcs {α : Type*} : ∀ (p : List α), p.zip p.tail = pathArcs p
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    simp only [List.tail_cons, List.zip_cons_cons, pathArcs_cons_cons]
    congr 1
    exact zip_tail_eq_pathArcs (v :: rest)

/-- Equivalence predicate relating a list flow table `flow` to a formal `Network.Flow`. -/
private def RepresentsFlow {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    (flow : List (List ℕ)) (f : (networkOfCapTable cap hm).Flow) : Prop :=
  ∀ u v : Fin cap.length, matGet flow u.1 v.1 = f u v

private lemma resCapTable_eq_resCap {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    {flow : List (List ℕ)} {f : (networkOfCapTable cap hm).Flow}
    (hrep : RepresentsFlow flow f) (u v : Fin cap.length) :
    resCapTable cap flow u.1 v.1 = f.resCap u v := by
  simp only [resCapTable, Network.Flow.resCap, networkOfCapTable, hrep u v, hrep v u]

/-- Lift a list of natural numbers bounded by `m` to `List (Fin m)`. -/
private def liftFinList (m : ℕ) : (l : List ℕ) → (∀ x ∈ l, x < m) → List (Fin m)
  | [], _ => []
  | x :: xs, h => ⟨x, h x (by simp)⟩ :: liftFinList m xs (fun y hy ↦ h y (by simp [hy]))

private lemma map_val_liftFinList (m : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < m) :
    (liftFinList m l h).map Fin.val = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [liftFinList, ih]

private lemma liftFinList_reverse (m : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < m) :
    (liftFinList m l h).reverse =
      liftFinList m l.reverse (fun x hx ↦ h x (List.mem_reverse.mp hx)) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [List.map_reverse, map_val_liftFinList, map_val_liftFinList]

private lemma map_pathArcs_liftFinList (m : ℕ) (p : List ℕ) (hlt : ∀ x ∈ p, x < m) :
    (pathArcs (liftFinList m p hlt)).map (fun e ↦ (e.1.1, e.2.1)) = p.zip p.tail := by
  rw [zip_tail_eq_pathArcs]
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [liftFinList, pathArcs_cons_cons, List.map_cons]
      congr 1
      exact ih (fun z hz ↦ hlt z (by simp [hz]))

/-- Invariant for `d` synchronous BFS layers in `bfsTable`. -/
private def BfsTableInv {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    (f : (networkOfCapTable cap hm).Flow) (d : ℕ) (tbl : List (Option (List ℕ))) : Prop :=
  tbl.length = cap.length ∧
  (∀ v : Fin cap.length,
    (tbl.getD v.1 none).isSome = true ↔ f.resDist v < cap.length ∧ f.resDist v ≤ d) ∧
  (∀ v : Fin cap.length, ∀ rp : List ℕ, tbl.getD v.1 none = some rp →
    ∃ hlt : ∀ x ∈ rp, x < cap.length,
      let p := (liftFinList cap.length rp hlt).reverse
      p.Nodup ∧ p.head? = some (networkOfCapTable cap hm).s ∧ p.getLast? = some v ∧
      (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) ∧
      (pathArcs p).length = f.resDist v)

private lemma bfsTableInv_init {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    (f : (networkOfCapTable cap hm).Flow) :
    BfsTableInv f 0 (listSet (List.replicate cap.length none) 0 (some [0])) := by
  refine ⟨by simp [listSet_length], ?_, ?_⟩
  · intro v
    rw [listSet_getD, List.length_replicate]
    by_cases hv0 : v.1 = 0
    · have hveq : v = (networkOfCapTable cap hm).s := Fin.ext hv0
      subst hveq
      have hs0 : ((networkOfCapTable cap hm).s).1 = 0 := rfl
      rw [hs0]
      simp only [show (0 : ℕ) < cap.length by omega, and_self, ↓reduceIte,
        Option.isSome_some, true_iff]
      rw [f.resDist_source]
      exact ⟨by omega, le_rfl⟩
    · simp only [hv0, false_and, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, v.2, Option.getD_some, Option.isSome_none,
        Bool.false_eq_true, false_iff, not_and]
      intro _ hle
      have hz : f.resDist v = 0 := by omega
      have hvs := f.eq_source_of_resDist_eq_zero hz
      exact hv0 (congrArg Fin.val hvs)
  · intro v rp hget
    rw [listSet_getD, List.length_replicate] at hget
    by_cases hv0 : v.1 = 0
    · simp only [hv0, show (0 : ℕ) < cap.length by omega, and_self, ↓reduceIte, Option.some.injEq]
        at hget
      subst hget
      have hveq : v = (networkOfCapTable cap hm).s := Fin.ext hv0
      subst hveq
      refine ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega, ?_⟩
      have hs_eq : (⟨0, by omega⟩ : Fin cap.length) = (networkOfCapTable cap hm).s := rfl
      simp only [liftFinList, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.nodup_singleton, List.head?_cons, List.getLast?_singleton, pathArcs,
        List.not_mem_nil, false_implies, implies_true, List.length_nil, f.resDist_source,
        hs_eq, and_self]
    · simp only [hv0, false_and, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, v.2, Option.getD_some] at hget
      cases hget

private lemma bfsTableInv_step {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    {flow : List (List ℕ)} {f : (networkOfCapTable cap hm).Flow}
    (hrep : RepresentsFlow flow f) {d : ℕ} {tbl : List (Option (List ℕ))}
    (hinv : BfsTableInv f d tbl) :
    BfsTableInv f (d + 1) (bfsLayer cap flow tbl) := by
  rcases hinv with ⟨hlen, hisSome, hvalid⟩
  have hget_layer (v : Fin cap.length) :
      (bfsLayer cap flow tbl).getD v.1 none =
        (tbl.getD v.1 none).elim
          (((List.range cap.length).find? fun u ↦
              (tbl.getD u none).isSome && decide (0 < resCapTable cap flow u v.1)).elim
            none
            fun u ↦ (tbl.getD u none).map (v.1 :: ·))
          some := by
    simp only [bfsLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.2, Option.map_some, Option.getD_some]
  refine ⟨by simp [bfsLayer], ?_, ?_⟩
  · intro v
    rw [hget_layer v]
    cases htv : tbl.getD v.1 none with
    | some rp =>
      have h1 : f.resDist v < cap.length ∧ f.resDist v ≤ d := (hisSome v).mp (by rw [htv]; rfl)
      simp only [Option.elim_some, Option.isSome_some, true_iff]
      exact ⟨h1.1, Nat.le_succ_of_le h1.2⟩
    | none =>
      have hnot : ¬ (f.resDist v < cap.length ∧ f.resDist v ≤ d) := by
        intro h; have := (hisSome v).mpr h; rw [htv] at this; cases this
      simp only [Option.elim_none]
      cases hfind : (List.range cap.length).find? fun u ↦
          (tbl.getD u none).isSome && decide (0 < resCapTable cap flow u v.1) with
      | none =>
        simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨hlt, hle⟩
        have hdv : f.resDist v = d + 1 := by omega
        obtain ⟨u, hu_dist, hu_pos⟩ := f.exists_pred_of_resDist_eq_succ
          (by simpa [Fintype.card_fin] using (hdv ▸ hlt)) hdv
        have hu_some : (tbl.getD u.1 none).isSome = true :=
          (hisSome u).mpr ⟨by omega, by omega⟩
        have hu_res : 0 < resCapTable cap flow u.1 v.1 := by
          rwa [resCapTable_eq_resCap hrep u v]
        have hfalse := List.find?_eq_none.mp hfind u.1 (List.mem_range.mpr u.2)
        exact hfalse (by simp only [hu_some, hu_res, decide_true, Bool.and_self])
      | some u =>
        have hu_lt : u < cap.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hu_cond := List.find?_some hfind
        obtain ⟨hu_some, hu_pos'⟩ := Bool.and_eq_true_iff.mp hu_cond
        have hu_pos : 0 < f.resCap ⟨u, hu_lt⟩ v := by
          rw [← resCapTable_eq_resCap hrep ⟨u, hu_lt⟩ v]
          exact of_decide_eq_true hu_pos'
        have hu_d := (hisSome ⟨u, hu_lt⟩).mp hu_some
        have hu_reach : f.ResReachable (networkOfCapTable cap hm).s ⟨u, hu_lt⟩ :=
          (f.resDist_lt_card_iff_resReachable ⟨u, hu_lt⟩).mp
            (by simpa [Fintype.card_fin] using hu_d.1)
        have hv_lt : f.resDist v < cap.length := by
          simpa [Fintype.card_fin] using
            (f.resDist_lt_card_iff_resReachable v).mpr (hu_reach.tail hu_pos)
        have hv_le : f.resDist v ≤ d + 1 :=
          (f.resDist_le_add_one_of_pos_resCap hu_pos).trans (Nat.add_le_add_right hu_d.2 1)
        simp only [Option.elim_some, Option.isSome_map, hu_some, true_iff]
        exact ⟨hv_lt, hv_le⟩
  · intro v rp hget
    rw [hget_layer v] at hget
    cases htv : tbl.getD v.1 none with
    | some rp₀ =>
      simp only [htv, Option.elim_some, Option.some.injEq] at hget
      subst hget
      exact hvalid v rp₀ htv
    | none =>
      have hnot : ¬ (f.resDist v < cap.length ∧ f.resDist v ≤ d) := by
        intro h; have := (hisSome v).mpr h; rw [htv] at this; cases this
      simp only [htv, Option.elim_none] at hget
      cases hfind : (List.range cap.length).find? fun u ↦
          (tbl.getD u none).isSome && decide (0 < resCapTable cap flow u v.1) with
      | none =>
        simp only [hfind, Option.elim_none] at hget
        cases hget
      | some u =>
        simp only [hfind, Option.elim_some] at hget
        have hu_lt : u < cap.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hu_cond := List.find?_some hfind
        obtain ⟨hu_some, hu_pos'⟩ := Bool.and_eq_true_iff.mp hu_cond
        have hu_pos : 0 < f.resCap ⟨u, hu_lt⟩ v := by
          rw [← resCapTable_eq_resCap hrep ⟨u, hu_lt⟩ v]
          exact of_decide_eq_true hu_pos'
        cases htu : tbl.getD u none with
        | none =>
          rw [htu] at hu_some
          cases hu_some
        | some rp_u =>
          simp only [htu, Option.map_some, Option.some.injEq] at hget
          subst hget
          obtain ⟨hu_hlt, hu_nd, hu_hd, hu_last, hu_arcs, hu_len⟩ := hvalid ⟨u, hu_lt⟩ rp_u htu
          have hu_d := (hisSome ⟨u, hu_lt⟩).mp hu_some
          have hu_reach : f.ResReachable (networkOfCapTable cap hm).s ⟨u, hu_lt⟩ :=
            (f.resDist_lt_card_iff_resReachable ⟨u, hu_lt⟩).mp
              (by simpa [Fintype.card_fin] using hu_d.1)
          have hv_lt : f.resDist v < cap.length := by
            simpa [Fintype.card_fin] using
              (f.resDist_lt_card_iff_resReachable v).mpr (hu_reach.tail hu_pos)
          have hv_le := f.resDist_le_add_one_of_pos_resCap hu_pos
          have hu_eq_d : f.resDist ⟨u, hu_lt⟩ = d := by omega
          have hv_eq : f.resDist v = d + 1 := by omega
          have hlt' : ∀ x ∈ v.1 :: rp_u, x < cap.length := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact v.2
            · exact hu_hlt x hx'
          refine ⟨hlt', ?_⟩
          set pu := (liftFinList cap.length rp_u hu_hlt).reverse
          have hpu_ne : pu ≠ [] := by intro h; simp [h] at hu_hd
          have hlift_cons : (liftFinList cap.length (v.1 :: rp_u) hlt').reverse = pu ++ [v] := by
            simp [liftFinList, pu]
          rw [hlift_cons]
          have hv_notMem : v ∉ pu := by
            intro hv_in
            have hle_v := f.resDist_mem_le_length_pathArcs hu_hd hu_arcs hv_in
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hu_nd, List.nodup_singleton v, fun a ha b hb hab ↦ by
              subst hab; rw [List.mem_singleton.mp hb] at ha; exact hv_notMem ha⟩
          · rwa [List.head?_append_of_ne_nil _ hpu_ne]
          · simp
          · intro e he
            rw [pathArcs_append_singleton hpu_ne hu_last, List.mem_append,
              List.mem_singleton] at he
            rcases he with he1 | rfl
            · exact hu_arcs e he1
            · exact hu_pos
          · rw [pathArcs_append_singleton hpu_ne hu_last, List.length_append,
              List.length_singleton, hu_len, hu_eq_d, hv_eq]

private lemma bfsTable_inv {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    {flow : List (List ℕ)} {f : (networkOfCapTable cap hm).Flow}
    (hrep : RepresentsFlow flow f) :
    BfsTableInv f (cap.length - 1) (bfsTable cap flow) := by
  unfold bfsTable
  have hloop : ∀ k : ℕ, BfsTableInv f k
      ((bfsLayer cap flow)^[k] (listSet (List.replicate cap.length none) 0 (some [0]))) := by
    intro k
    induction k with
    | zero => exact bfsTableInv_init f
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bfsTableInv_step hrep ih
  exact hloop (cap.length - 1)

private lemma bottleneckTable_eq_bottleneck {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    {flow : List (List ℕ)} {f : (networkOfCapTable cap hm).Flow}
    (hrep : RepresentsFlow flow f) {p : List ℕ} (hlt : ∀ x ∈ p, x < cap.length) :
    bottleneckTable cap flow (p.zip p.tail) = f.bottleneck (liftFinList cap.length p hlt) := by
  have harcs_map := map_pathArcs_liftFinList cap.length p hlt
  have hfold_gen : ∀ (l : List (Fin cap.length × Fin cap.length)) (init : ℕ),
      (l.map fun e ↦ (e.1.1, e.2.1)).foldl
        (fun acc e ↦ natMin acc (resCapTable cap flow e.1 e.2)) init =
      l.foldl (fun acc e ↦ min acc (f.resCap e.1 e.2)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons e es ih =>
      intro init
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, natMin_eq_min,
        resCapTable_eq_resCap hrep e.1 e.2]
      exact ih _
  rw [← harcs_map, bottleneckTable, Network.Flow.bottleneck]
  cases h : pathArcs (liftFinList cap.length p hlt) with
  | nil => simp
  | cons e₀ es =>
    simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, resCapTable_eq_resCap hrep e₀.1 e₀.2]
    exact hfold_gen es (f.resCap e₀.1 e₀.2)

private lemma augmentTable_represents {cap : List (List ℕ)} {hm : 2 ≤ cap.length}
    {flow : List (List ℕ)} {f : (networkOfCapTable cap hm).Flow}
    (hrep : RepresentsFlow flow f) {p : List ℕ} (hlt : ∀ x ∈ p, x < cap.length)
    (hp : f.IsAugmentingPath (liftFinList cap.length p hlt)) :
    RepresentsFlow (augmentTable cap flow p)
      (f.augmentByBottleneck (liftFinList cap.length p hlt) hp) := by
  intro u v
  let pFin := liftFinList cap.length p hlt
  have hmem_iff : ∀ a b : Fin cap.length,
      (p.zip p.tail).any (fun e ↦ e.1 == a.1 && e.2 == b.1) = true ↔ (a, b) ∈ pathArcs pFin := by
    intro a b
    have harcs_map : (pathArcs pFin).map (fun e ↦ (e.1.1, e.2.1)) = p.zip p.tail :=
      map_pathArcs_liftFinList cap.length p hlt
    rw [← harcs_map, List.any_map, List.any_eq_true]
    simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨x, y⟩, hmem, hx, hy⟩
      exact (show (x, y) = (a, b) from Prod.ext (Fin.ext hx) (Fin.ext hy)) ▸ hmem
    · intro hmem
      exact ⟨(a, b), hmem, rfl, rfl⟩
  have hδ : bottleneckTable cap flow (p.zip p.tail) = f.bottleneck pFin :=
    bottleneckTable_eq_bottleneck hrep hlt
  have hle_cap : (f.augmentByBottleneck pFin hp) u v ≤ matGet cap u.1 v.1 :=
    (f.augmentByBottleneck pFin hp).le_cap u v
  simp only [matGet, augmentTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range u.2, List.getElem?_range v.2, Option.map_some, Option.getD_some,
    natMin_eq_min, hδ]
  change (if (p.zip p.tail).any (fun e ↦ e.1 == u.1 && e.2 == v.1) = true then
      min (matGet cap u.1 v.1) (matGet flow u.1 v.1 + (f.bottleneck pFin -
        min (f.bottleneck pFin) (matGet flow v.1 u.1)))
    else if (p.zip p.tail).any (fun e ↦ e.1 == v.1 && e.2 == u.1) = true then
      min (matGet cap u.1 v.1)
        (matGet flow u.1 v.1 - min (f.bottleneck pFin) (matGet flow u.1 v.1))
    else
      min (matGet cap u.1 v.1) (matGet flow u.1 v.1)) =
    f.augmentFun pFin (f.bottleneck pFin) u v
  rw [hrep u v, hrep v u]
  unfold Network.Flow.augmentFun
  by_cases huv : (u, v) ∈ pathArcs pFin
  · have h1 : (p.zip p.tail).any (fun e ↦ e.1 == u.1 && e.2 == v.1) = true :=
      (hmem_iff u v).mpr huv
    simp only [h1, huv, ↓reduceIte]
    have hle' : f u v + (f.bottleneck pFin - min (f.bottleneck pFin) (f v u)) ≤
        matGet cap u.1 v.1 := by
      simpa [Network.Flow.augmentByBottleneck, Network.Flow.augment, Network.Flow.augmentFun, huv]
        using hle_cap
    exact Nat.min_eq_right hle'
  · have h1 : (p.zip p.tail).any (fun e ↦ e.1 == u.1 && e.2 == v.1) ≠ true :=
      fun h ↦ huv ((hmem_iff u v).mp h)
    by_cases hvu : (v, u) ∈ pathArcs pFin
    · have h2 : (p.zip p.tail).any (fun e ↦ e.1 == v.1 && e.2 == u.1) = true :=
        (hmem_iff v u).mpr hvu
      simp only [h1, h2, huv, hvu, ↓reduceIte]
      have hle' : f u v - min (f.bottleneck pFin) (f u v) ≤ matGet cap u.1 v.1 :=
        le_trans (Nat.sub_le _ _) (f.le_cap u v)
      exact Nat.min_eq_right hle'
    · have h2 : (p.zip p.tail).any (fun e ↦ e.1 == v.1 && e.2 == u.1) ≠ true :=
        fun h ↦ hvu ((hmem_iff v u).mp h)
      simp only [h1, h2, huv, hvu, ↓reduceIte]
      exact Nat.min_eq_right (f.le_cap u v)

/-- **Edmonds–Karp min-cut correctness**: for any capacity table `cap` with `2 ≤ cap.length`,
`edmondsKarpMinCut cap` has length `cap.length` and represents an exact minimum `s`-`t` cut of
`networkOfCapTable cap`. -/
theorem edmondsKarpMinCut_isMinCut (cap : List (List ℕ)) (hm : 2 ≤ cap.length) :
    let N := networkOfCapTable cap hm
    let cutBits := edmondsKarpMinCut cap
    cutBits.length = cap.length ∧
    N.IsMinCut (Finset.univ.filter fun v : Fin cap.length ↦ cutBits.getD v.1 false = true) := by
  classical
  let m := cap.length
  let N := networkOfCapTable cap hm
  have hst : N.s ≠ N.t := by
    intro h; have := congrArg Fin.val h; simp [N, networkOfCapTable] at this
  let zeroFlowTable := List.replicate m (List.replicate m 0)
  let flowTable (k : ℕ) : List (List ℕ) := (edmondsKarpStep cap)^[k] zeroFlowTable
  have hstep_exists : ∀ (flow : List (List ℕ)) (f : N.Flow), RepresentsFlow flow f →
      (∃ (p : List (Fin m)) (hp : f.IsShortestAugmentingPath p),
        RepresentsFlow (edmondsKarpStep cap flow) (f.augmentByBottleneck p hp.isAugmentingPath)) ∨
      (¬ (∃ p, f.IsAugmentingPath p) ∧ edmondsKarpStep cap flow = flow) := by
    intro flow f hrep
    have hbfs := bfsTable_inv hrep
    unfold edmondsKarpStep
    cases h1 : (bfsTable cap flow).getD 1 none with
    | none =>
      right
      refine ⟨?_, rfl⟩
      intro ⟨p, hp⟩
      have hreach : f.ResReachable N.s N.t := f.exists_augmentingPath_iff_resReachable.mp ⟨p, hp⟩
      have hlt : f.resDist N.t < m := by
        simpa [Fintype.card_fin] using (f.resDist_lt_card_iff_resReachable N.t).mpr hreach
      have hsome := (hbfs.2.1 N.t).mpr ⟨hlt, by omega⟩
      have h1' : (bfsTable cap flow).getD N.t.1 none = none := h1
      rw [h1'] at hsome
      cases hsome
    | some rp =>
      left
      obtain ⟨hlt_rp, hnd, hhd, hlast, harcs, hlen_eq⟩ := hbfs.2.2 N.t rp h1
      have hlt_rev : ∀ x ∈ rp.reverse, x < m := fun x hx ↦ hlt_rp x (List.mem_reverse.mp hx)
      let pFin := liftFinList m rp.reverse hlt_rev
      have hpFin_eq : pFin = (liftFinList m rp hlt_rp).reverse :=
        (liftFinList_reverse m rp hlt_rp).symm
      have hshort : f.IsShortestAugmentingPath pFin := by
        rw [hpFin_eq]
        exact ⟨⟨hnd, hhd, hlast, harcs⟩, hlen_eq⟩
      refine ⟨pFin, hshort, ?_⟩
      simp only [Option.elim_some]
      exact augmentTable_represents hrep hlt_rev hshort.isAugmentingPath
  have htrace : ∀ k : ℕ, ∃ f : N.Flow, RepresentsFlow (flowTable k) f ∧
      ((¬ ∃ p, f.IsAugmentingPath p) ∨
        ∃ (flows : ℕ → N.Flow) (paths : ℕ → List (Fin m)),
          flows k = f ∧ N.IsShortestAugmentingSeq k flows paths) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Network.Flow.zero N, fun u v ↦ ?_, .inr ⟨fun _ ↦ Network.Flow.zero N, fun _ ↦ [], rfl,
        fun t ht ↦ by omega⟩⟩
      have hu : u.1 < m := u.2
      have hv : v.1 < m := v.2
      simp [flowTable, zeroFlowTable, matGet, List.getD_eq_getElem?_getD,
        hu, hv, Network.Flow.zero]
    | succ k ih =>
      obtain ⟨f, hrep, hcase⟩ := ih
      have hnext_eq : flowTable (k + 1) = edmondsKarpStep cap (flowTable k) :=
        Function.iterate_succ_apply' (edmondsKarpStep cap) k zeroFlowTable
      rw [hnext_eq]
      rcases hstep_exists (flowTable k) f hrep with ⟨p, hp, hrep'⟩ | ⟨hno, heq⟩
      · rcases hcase with hno | ⟨flows, paths, hfk, hseq⟩
        · exact (hno ⟨p, hp.isAugmentingPath⟩).elim
        · let f' := f.augmentByBottleneck p hp.isAugmentingPath
          let flows' (t : ℕ) : N.Flow := if t ≤ k then flows t else f'
          let paths' (t : ℕ) : List (Fin m) := if t < k then paths t else p
          refine ⟨f', hrep', .inr ⟨flows', paths', by simp [flows'], fun t ht ↦ ?_⟩⟩
          by_cases htk : t < k
          · simp only [flows', paths', htk, le_of_lt htk, Nat.succ_le_of_lt htk, ↓reduceIte]
            exact hseq t htk
          · have hteq : t = k := by omega
            subst hteq
            simp only [flows', paths', le_refl, lt_irrefl, show ¬ t + 1 ≤ t by omega,
              ↓reduceIte, hfk]
            exact ⟨hp, rfl⟩
      · rw [heq]
        exact ⟨f, hrep, .inl hno⟩
  obtain ⟨f_fin, hrep_fin, hcase_fin⟩ := htrace (m * m * m)
  have hno_aug : ¬ ∃ p, f_fin.IsAugmentingPath p := by
    rcases hcase_fin with hno | ⟨flows, paths, _, hseq⟩
    · exact hno
    · have hle := N.shortestAugmentingSeq_length_le hst hseq
      have hsym := N.card_symArcs_le_mul_pred
      rw [Fintype.card_fin] at hle hsym
      have h1 : N.symArcs.card * (m / 2) ≤ m * (m - 1) * m :=
        Nat.mul_le_mul hsym (Nat.div_le_self m 2)
      have h2 : m * (m - 1) * m < m * m * m := by
        have hlt1 : m - 1 < m := by omega
        have hlt2 : m * (m - 1) < m * m := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
        exact Nat.mul_lt_mul_of_pos_right hlt2 (by omega)
      dsimp only [m] at hle h1 h2
      omega
  have hbfs_fin := bfsTable_inv hrep_fin
  have hcut_eq :
      (Finset.univ.filter fun v : Fin m ↦ (edmondsKarpMinCut cap).getD v.1 false = true) =
        f_fin.reachableCut := by
    ext v
    have hv : v.1 < cap.length := v.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f_fin.mem_reachableCut_iff]
    dsimp only [edmondsKarpMinCut, m]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some]
    change ((bfsTable cap (flowTable (m * m * m))).getD v.1 none).isSome = true ↔ _
    rw [hbfs_fin.2.1 v, ← f_fin.resDist_lt_card_iff_resReachable v, Fintype.card_fin]
    exact ⟨And.left, fun h ↦ ⟨h, by omega⟩⟩
  refine ⟨by simp [edmondsKarpMinCut], ?_⟩
  rw [hcut_eq]
  exact f_fin.isMinCut_of_value_eq_cutCapacity (f_fin.reachableCut_isCut hno_aug)
    (f_fin.value_eq_cutCapacity_reachableCut hno_aug)

end CorrectnessProof

section PolyTimeCertification

private lemma length_encNat_matGet_le (cap : List (List ℕ)) (u v : ℕ) :
    (encNat (matGet cap u v)).length ≤ (encList (encList encNat) cap).length := by
  unfold matGet
  by_cases hu : u < cap.length
  · have hrow : cap.getD u [] = cap[u] := by simp [List.getD_eq_getElem?_getD, hu]
    rw [hrow]
    have hrow_le : (encList encNat cap[u]).length ≤ (encList (encList encNat) cap).length := by
      have hmem : (encList encNat cap[u]).length ∈
          cap.map (fun r ↦ (encList encNat r).length) :=
        List.mem_map.mpr ⟨cap[u], List.getElem_mem hu, rfl⟩
      exact (List.le_sum_of_mem hmem).trans (sum_length_le_length_encList (encList encNat) cap)
    by_cases hv : v < cap[u].length
    · have hentry : cap[u].getD v 0 = cap[u][v] := by simp [List.getD_eq_getElem?_getD, hv]
      rw [hentry]
      have hentry_le : (encNat cap[u][v]).length ≤ (encList encNat cap[u]).length := by
        have hmem : (encNat cap[u][v]).length ∈ cap[u].map (fun x ↦ (encNat x).length) :=
          List.mem_map.mpr ⟨cap[u][v], List.getElem_mem hv, rfl⟩
        exact (List.le_sum_of_mem hmem).trans (sum_length_le_length_encList encNat cap[u])
      exact hentry_le.trans hrow_le
    · have h0 : cap[u].getD v 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
      rw [h0]
      have hlen0 : (encNat 0).length = 0 := rfl
      omega
  · have hnil : cap.getD u [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu)]
    rw [hnil]
    have hlen0 : (encNat 0).length = 0 := rfl
    rw [List.getD_nil, hlen0]
    exact Nat.zero_le _

private theorem computableInPolyTime_matGet :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ matGet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat := by
  unfold matGet
  let E := encPair (encPair (encList (encList encNat)) encUnary) encUnary
  have hm : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.1.1)
      E (encList (encList encNat)) := by polytime
  have hu : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.1.2) E encUnary := by
    polytime
  have hv : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.2) E encUnary := by
    polytime
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hm hu []) hv 0

theorem computableInPolyTime_natMin :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ natMin p.1 p.2) (encPair encNat encNat) encNat := by
  unfold natMin
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat := by
    polytime
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encNat) encNat := by
    polytime
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_lt' h1 h2) h1 h2

private theorem computableInPolyTime_resCapTable :
    ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
        resCapTable p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encUnary)
        encUnary) encNat := by
  unfold resCapTable
  let EM := encList (encList encNat)
  let E := encPair (encPair (encPair EM EM) encUnary) encUnary
  have hcap : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ p.1.1.1) E EM := by polytime
  have hflow : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ p.1.1.2) E EM := by polytime
  have hu : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ p.1.2) E encUnary := by polytime
  have hv : ComputableInPolyTime
      (fun p : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ p.2) E encUnary := by polytime
  have hcuv := computableInPolyTime_matGet.comp ((hcap.prod hu).prod hv)
  have hfuv := computableInPolyTime_matGet.comp ((hflow.prod hu).prod hv)
  have hfvu := computableInPolyTime_matGet.comp ((hflow.prod hv).prod hu)
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hcuv hfuv) hfvu

private theorem computableInPolyTime_bfsLayer :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (Option (List ℕ)) ↦
        bfsLayer p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encOption (encList encUnary))))
      (encList (encOption (encList encUnary))) := by
  unfold bfsLayer
  let EM := encList (encList encNat)
  let ET := encList (encOption (encList encUnary))
  let EIn := encPair (encPair EM EM) ET
  have hcap : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (Option (List ℕ)) ↦ p.1.1)
      EIn EM := by polytime
  have hrange_v : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (Option (List ℕ)) ↦
        List.range p.1.1.length) EIn (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hcap)
  let EV := encPair EIn encUnary
  have hcap_v : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ ↦ q.1.1.1)
      EV EM := by polytime
  have hflow_v : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ ↦ q.1.1.2)
      EV EM := by polytime
  have htbl_v : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ ↦ q.1.2)
      EV ET := by polytime
  have hv_v : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ ↦ q.2)
      EV encUnary := by polytime
  have htbl_get_v := ComputableInPolyTime.listGetDWithInput htbl_v hv_v none
  have hrange_u : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ ↦
        List.range q.1.1.1.length) EV (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hcap_v)
  let EU := encPair EV encUnary
  have hcap_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦ r.1.1.1.1)
      EU EM := by polytime
  have hflow_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦ r.1.1.1.2)
      EU EM := by polytime
  have htbl_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦ r.1.1.2)
      EU ET := by polytime
  have hv_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦ r.1.2)
      EU encUnary := by polytime
  have hu_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦ r.2)
      EU encUnary := by polytime
  have htest_u : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦
        (r.1.1.2.getD r.2 none).isSome &&
          decide (0 < resCapTable r.1.1.1.1 r.1.1.1.2 r.2 r.1.2)) EU encBool := by
    have hisSome := ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.listGetDWithInput htbl_u hu_u none)
    have hres := computableInPolyTime_resCapTable.comp (((hcap_u.prod hflow_u).prod hu_u).prod hv_u)
    exact ComputableInPolyTime.bool_and' hisSome (ComputableInPolyTime.binary_pos.comp hres)
  have hfind_u := ComputableInPolyTime.findWithInput
    (test := fun (q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) (u : ℕ) ↦
      (q.1.2.getD u none).isSome && decide (0 < resCapTable q.1.1.1 q.1.1.2 u q.2))
    hrange_u htest_u
  have hmap_cons : ComputableInPolyTime
      (fun r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ ↦
        (r.1.1.2.getD r.2 none).map (r.1.2 :: ·)) EU (encOption (encList encUnary)) := by
    have hopt := ComputableInPolyTime.listGetDWithInput htbl_u hu_u none
    have hcons : ComputableInPolyTime
        (fun s : ((((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ) × List ℕ ↦
          s.1.1.2 :: s.2)
        (encPair EU (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.cons' (hv_u.comp (ComputableInPolyTime.fst EU (encList encUnary)))
        (ComputableInPolyTime.snd EU (encList encUnary))
    exact ComputableInPolyTime.optionMapWithInput
      (f := fun (r : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × ℕ)
          (rp : List ℕ) ↦ r.1.2 :: rp)
      hopt hcons
  have hfallback := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) (u : ℕ) ↦
      (q.1.2.getD u none).map (q.2 :: ·))
    hfind_u (ComputableInPolyTime.const none) hmap_cons
  have hsome_body : ComputableInPolyTime
      (fun s : (((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ) × List ℕ ↦
        some s.2)
      (encPair EV (encList encUnary)) (encOption (encList encUnary)) :=
    (ComputableInPolyTime.optionSome (encList encUnary)).comp
      (ComputableInPolyTime.snd EV (encList encUnary))
  have hstep_v := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : ((List (List ℕ) × List (List ℕ)) × List (Option (List ℕ))) × ℕ)
        (rp : List ℕ) ↦ some rp)
    htbl_get_v hfallback hsome_body
  exact ComputableInPolyTime.mapWith hstep_v ComputableInPolyTime.id' hrange_v

private theorem computableInPolyTime_bfsTable :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ bfsTable p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encList encNat)))
      (encList (encOption (encList encUnary))) := by
  unfold bfsTable
  let EM := encList (encList encNat)
  let EIn := encPair EM EM
  let ET := encList (encOption (encList encUnary))
  have hcap : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ p.1) EIn EM := by
    polytime
  have hm : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ p.1.length)
      EIn encUnary := (ComputableInPolyTime.length_list (encList encNat)).comp hcap
  have hcount : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ p.1.length - 1)
      EIn encUnary := ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ) ↦
        listSet (List.replicate p.1.length none) 0 (some [0])) EIn ET :=
    (computableInPolyTime_listSet (encOption (encList encUnary))).comp
      (((ComputableInPolyTime.replicate hm (ComputableInPolyTime.const none)).prod
        (ComputableInPolyTime.const 0)).prod (ComputableInPolyTime.const (some [0])))
  let inv (p : List (List ℕ) × List (List ℕ)) (i : ℕ) (tbl : List (Option (List ℕ))) : Prop :=
    tbl.length = p.1.length ∧
    ∀ o ∈ tbl, ∀ rp, o = some rp → rp.length ≤ i + 1 ∧ ∀ x ∈ rp, x < p.1.length + 1
  let sz (p : List (List ℕ) × List (List ℕ)) : ℕ :=
    p.1.length * (2 * (1 + (p.1.length + 1) * (2 * (p.1.length + 1) + 1)) + 1)
  have hsz_poly : PolyBounded (fun p ↦ (EIn p).length) sz := by
    have hM : PolyBounded (fun p : List (List ℕ) × List (List ℕ) ↦ (EIn p).length)
        (fun p ↦ p.1.length) := hm.polyBounded
    have hM1 := hM.add (.const 1)
    exact hM.mul (((PolyBounded.const 2).mul
      ((PolyBounded.const 1).add (hM1.mul (((PolyBounded.const 2).mul hM1).add (.const 1))))).add
      (.const 1))
  exact (ComputableInPolyTime.iterateWith_spec (encState := ET)
    (step := fun p : List (List ℕ) × List (List ℕ) ↦ bfsLayer p.1 p.2)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_bfsLayer
    inv
    (fun p ↦ by
      refine ⟨by simp [listSet_length], fun o ho rp hq ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hget : (listSet (List.replicate p.1.length none) 0 (some [0])).getD j none =
          (listSet (List.replicate p.1.length none) 0 (some [0]))[j] := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [← hget, listSet_getD, List.length_replicate] at hq
      split_ifs at hq with h
      · have hrp : rp = [0] := (Option.some.inj hq).symm
        subst hrp; simp
      · have hj' : j < p.1.length := by simpa [listSet_length] using hj
        simp [List.getD_eq_getElem?_getD, hj'] at hq)
    (fun p i tbl _ ⟨h1, h2⟩ ↦ by
      refine ⟨by simp [bfsLayer], fun o ho rp hq ↦ ?_⟩
      unfold bfsLayer at ho
      obtain ⟨v, hv_r, hv_eq⟩ := List.mem_map.mp ho
      have hv_lt : v < p.1.length := List.mem_range.mp hv_r
      rw [← hv_eq] at hq
      cases htv : tbl.getD v none with
      | some rp₀ =>
        simp only [htv, Option.elim_some, Option.some.injEq] at hq
        subst hq
        have hmem : some rp₀ ∈ tbl := by
          have hv' : v < tbl.length := by omega
          have hget : tbl.getD v none = tbl[v] := by simp [List.getD_eq_getElem?_getD, hv']
          exact htv ▸ hget ▸ List.getElem_mem hv'
        obtain ⟨hL, hX⟩ := h2 (some rp₀) hmem rp₀ rfl
        exact ⟨by omega, hX⟩
      | none =>
        simp only [htv, Option.elim_none] at hq
        cases hfind : (List.range p.1.length).find? fun u ↦
            (tbl.getD u none).isSome && decide (0 < resCapTable p.1 p.2 u v) with
        | none =>
          rw [hfind] at hq
          simp at hq
        | some u =>
          simp only [hfind, Option.elim_some] at hq
          have hu_lt : u < p.1.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          cases htu : tbl.getD u none with
          | none =>
            rw [htu] at hq
            simp at hq
          | some rp_u =>
            simp only [htu, Option.map_some, Option.some.injEq] at hq
            subst hq
            have hmem : some rp_u ∈ tbl := by
              have hu' : u < tbl.length := by omega
              have hget : tbl.getD u none = tbl[u] := by simp [List.getD_eq_getElem?_getD, hu']
              exact htu ▸ hget ▸ List.getElem_mem hu'
            obtain ⟨hL, hX⟩ := h2 (some rp_u) hmem rp_u rfl
            refine ⟨by simp; omega, fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hX x hx')
    hsz_poly
    (fun p i tbl hi ⟨h1, h2⟩ ↦ by
      rw [length_encList]
      have hsum := List.sum_le_length_nsmul
        (tbl.map fun o ↦ 2 * (encOption (encList encUnary) o).length + 1)
        (2 * (1 + (p.1.length + 1) * (2 * (p.1.length + 1) + 1)) + 1) (by
          intro y hy
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
          cases o with
          | none => enc_len
          | some rp =>
            obtain ⟨hL, hX⟩ := h2 (some rp) ho rp rfl
            have hrp_le : (encList encUnary rp).length ≤
                (p.1.length + 1) * (2 * (p.1.length + 1) + 1) := by
              rw [length_encList]
              have hs := List.sum_le_length_nsmul (rp.map fun a ↦ 2 * (encUnary a).length + 1)
                (2 * (p.1.length + 1) + 1) (by
                  intro z hz
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
                  have := hX a ha; enc_len)
              have hlen_rp : rp.length ≤ p.1.length + 1 := by omega
              calc (rp.map fun a ↦ 2 * (encUnary a).length + 1).sum
                  ≤ rp.length * (2 * (p.1.length + 1) + 1) := by simpa [Nat.mul_comm] using hs
                _ ≤ (p.1.length + 1) * (2 * (p.1.length + 1) + 1) :=
                    Nat.mul_le_mul_right _ hlen_rp
            enc_len)
      dsimp only [sz]
      have hcard : (tbl.map fun o ↦ 2 * (encOption (encList encUnary) o).length + 1).length =
          p.1.length := by simp [h1]
      rw [hcard] at hsum
      simpa [Nat.mul_comm] using hsum)).1

private theorem computableInPolyTime_bottleneckInit :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦
        resCapTable p.1.1 p.1.2 (p.2.headD (0, 0)).1 (p.2.headD (0, 0)).2)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encPair encUnary encUnary))) encNat := by
  let EM := encList (encList encNat)
  let EA := encPair encUnary encUnary
  let EIn := encPair (encPair EM EM) (encList EA)
  have hcf : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.1)
      EIn (encPair EM EM) := ComputableInPolyTime.fst (encPair EM EM) (encList EA)
  have harcs : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.2)
      EIn (encList EA) := ComputableInPolyTime.snd (encPair EM EM) (encList EA)
  have he0 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.2.headD (0, 0))
      EIn EA :=
    (ComputableInPolyTime.headD (encA := EA) (encL := encList EA) (0, 0)).comp harcs
  have he1 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ (p.2.headD (0, 0)).1)
      EIn encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp he0
  have he2 : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ (p.2.headD (0, 0)).2)
      EIn encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp he0
  have h := computableInPolyTime_resCapTable.comp ((hcf.prod he1).prod he2)
  exact h

private theorem computableInPolyTime_bottleneckStep :
    ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × (ℕ × ℕ) ↦
        natMin q.1.2 (resCapTable q.1.1.1 q.1.1.2 q.2.1 q.2.2))
      (encPair (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        (encPair encUnary encUnary)) encNat := by
  let EM := encList (encList encNat)
  let EA := encPair encUnary encUnary
  have h1 := ComputableInPolyTime.fst (encPair (encPair EM EM) encNat) EA
  have h2 := ComputableInPolyTime.snd (encPair (encPair EM EM) encNat) EA
  have hcf' := (ComputableInPolyTime.fst (encPair EM EM) encNat).comp h1
  have hacc' := (ComputableInPolyTime.snd (encPair EM EM) encNat).comp h1
  have he1' := (ComputableInPolyTime.fst encUnary encUnary).comp h2
  have he2' := (ComputableInPolyTime.snd encUnary encUnary).comp h2
  exact computableInPolyTime_natMin.comp
    (hacc'.prod (computableInPolyTime_resCapTable.comp ((hcf'.prod he1').prod he2')))

private theorem computableInPolyTime_bottleneckTable :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦
        bottleneckTable p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList (encPair encUnary encUnary))) encNat := by
  let EM := encList (encList encNat)
  let EA := encPair encUnary encUnary
  let EIn := encPair (encPair EM EM) (encList EA)
  have hcf : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.1)
      EIn (encPair EM EM) := ComputableInPolyTime.fst (encPair EM EM) (encList EA)
  have harcs : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.2)
      EIn (encList EA) := ComputableInPolyTime.snd (encPair EM EM) (encList EA)
  have hcond : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ decide (p.2.isEmpty = true))
      EIn encBool :=
    ((ComputableInPolyTime.listIsEmpty' EA).comp harcs).of_enc_eq fun p ↦
      congrArg encBool (by simp only [Function.comp_apply, Bool.decide_eq_true])
  have htail : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦ p.2.tail)
      EIn (encList EA) := (ComputableInPolyTime.listTail EA).comp harcs
  let inv (p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) (_ : List (ℕ × ℕ)) (acc : ℕ) :
      Prop :=
    acc ≤ resCapTable p.1.1 p.1.2 (p.2.headD (0, 0)).1 (p.2.headD (0, 0)).2
  have hfold : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↦
        p.2.tail.foldl (fun acc e ↦ natMin acc (resCapTable p.1.1 p.1.2 e.1 e.2))
          (resCapTable p.1.1 p.1.2 (p.2.headD (0, 0)).1 (p.2.headD (0, 0)).2))
      EIn encNat :=
    (ComputableInPolyTime.foldlWith_spec (encB := encNat)
      (step := fun (cf : List (List ℕ) × List (List ℕ)) (acc : ℕ) (e : ℕ × ℕ) ↦
        natMin acc (resCapTable cf.1 cf.2 e.1 e.2))
      hcf htail computableInPolyTime_bottleneckInit computableInPolyTime_bottleneckStep inv
      (fun _ ↦ le_rfl)
      (fun _ _ acc e _ hacc ↦ le_trans (by rw [natMin_eq_min]; exact Nat.min_le_left _ _) hacc)
      computableInPolyTime_bottleneckInit.polyBounded_length
      (fun _ _ _ _ hacc ↦ length_encNat_mono hacc)).1
  exact (ComputableInPolyTime.ite_decide hcond (ComputableInPolyTime.const 0) hfold).of_enc_eq
    fun p ↦ by
      unfold bottleneckTable
      rfl

private theorem computableInPolyTime_augmentTable :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ augmentTable p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encUnary))
      (encList (encList encNat)) := by
  unfold augmentTable
  let EM := encList (encList encNat)
  let EIn := encPair (encPair EM EM) (encList encUnary)
  let EA := encPair encUnary encUnary
  have hcf : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ p.1)
      EIn (encPair EM EM) := by polytime
  have hcap : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ p.1.1)
      EIn EM := by polytime
  have hflow : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ p.1.2)
      EIn EM := by polytime
  have hp : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ p.2)
      EIn (encList encUnary) := by polytime
  have harcs : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ p.2.zip p.2.tail)
      EIn (encList EA) :=
    (ComputableInPolyTime.zip encUnary encUnary).comp
      (hp.prod ((ComputableInPolyTime.listTail encUnary).comp hp))
  have hδ : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦
        bottleneckTable p.1.1 p.1.2 (p.2.zip p.2.tail)) EIn encNat :=
    computableInPolyTime_bottleneckTable.comp (hcf.prod harcs)
  -- Bundle `(p, (arcs, δ))` as parameter for the 2D `mapWith`.
  let EPar := encPair EIn (encPair (encList EA) encNat)
  have hpar : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦
        (p, (p.2.zip p.2.tail, bottleneckTable p.1.1 p.1.2 (p.2.zip p.2.tail))))
      EIn EPar := ComputableInPolyTime.id'.prod (harcs.prod hδ)
  have hrange_u : ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ List.range p.1.1.length)
      EIn (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hcap)
  let EU := encPair EPar encUnary
  let EV := encPair EU encUnary
  have hcap_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.1.1.1.1.1) EV EM := by polytime
  have hflow_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.1.1.1.1.2) EV EM := by polytime
  have harcs_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.1) EV (encList EA) := by polytime
  have hδ_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.2) EV encNat := by polytime
  have hu_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.1.2) EV encUnary := by polytime
  have hv_v : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        q.2) EV encUnary := by polytime
  have hcond_fwd : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        decide (q.1.1.2.1.any (fun e ↦ e.1 == q.1.2 && e.2 == q.2) = true)) EV encBool := by
    have htest : ComputableInPolyTime
        (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.1 == r.1.1.2 && r.2.2 == r.1.2) (encPair EV EA) encBool := by
      have he1 : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.1) (encPair EV EA) encUnary := by polytime
      have he2 : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.2) (encPair EV EA) encUnary := by polytime
      have hu' : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.1.1.2) (encPair EV EA) encUnary := by polytime
      have hv' : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.1.2) (encPair EV EA) encUnary := by polytime
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq he1 hu') (ComputableInPolyTime.unary_beq he2 hv')
    convert ComputableInPolyTime.anyWithInput
      (test := fun (q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ)
          (e : ℕ × ℕ) ↦ e.1 == q.1.2 && e.2 == q.2)
      harcs_v htest using 1
    funext q
    simp only [Bool.decide_eq_true]
  have hcond_bwd : ComputableInPolyTime
      (fun q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ ↦
        decide (q.1.1.2.1.any (fun e ↦ e.1 == q.2 && e.2 == q.1.2) = true)) EV encBool := by
    have htest : ComputableInPolyTime
        (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.1 == r.1.2 && r.2.2 == r.1.1.2) (encPair EV EA) encBool := by
      have he1 : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.1) (encPair EV EA) encUnary := by polytime
      have he2 : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.2.2) (encPair EV EA) encUnary := by polytime
      have hu' : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.1.1.2) (encPair EV EA) encUnary := by polytime
      have hv' : ComputableInPolyTime
          (fun r : (((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ) ×
            (ℕ × ℕ) ↦ r.1.2) (encPair EV EA) encUnary := by polytime
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq he1 hv') (ComputableInPolyTime.unary_beq he2 hu')
    convert ComputableInPolyTime.anyWithInput
      (test := fun (q : ((((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ) × ℕ)
          (e : ℕ × ℕ) ↦ e.1 == q.2 && e.2 == q.1.2)
      harcs_v htest using 1
    funext q
    simp only [Bool.decide_eq_true]
  have hcuv := computableInPolyTime_matGet.comp ((hcap_v.prod hu_v).prod hv_v)
  have hfuv := computableInPolyTime_matGet.comp ((hflow_v.prod hu_v).prod hv_v)
  have hfvu := computableInPolyTime_matGet.comp ((hflow_v.prod hv_v).prod hu_v)
  have hbr1 := computableInPolyTime_natMin.comp
    (hcuv.prod (ComputableInPolyTime.binary_add' hfuv
      (ComputableInPolyTime.binary_sub' hδ_v (computableInPolyTime_natMin.comp (hδ_v.prod hfvu)))))
  have hbr2 := computableInPolyTime_natMin.comp
    (hcuv.prod (ComputableInPolyTime.binary_sub' hfuv
      (computableInPolyTime_natMin.comp (hδ_v.prod hfuv))))
  have hbr3 := computableInPolyTime_natMin.comp (hcuv.prod hfuv)
  have hcell := ComputableInPolyTime.ite_decide hcond_fwd hbr1
    (ComputableInPolyTime.ite_decide hcond_bwd hbr2 hbr3)
  have hcap_u : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ ↦
        q.1.1.1.1) EU EM := by polytime
  have hrange_v : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List (List ℕ)) × List ℕ) × (List (ℕ × ℕ) × ℕ)) × ℕ ↦
        List.range q.1.1.1.1.length) EU (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hcap_u)
  have hrow := ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id' hrange_v
  exact ComputableInPolyTime.mapWith hrow hpar hrange_u

private theorem computableInPolyTime_edmondsKarpStep :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ edmondsKarpStep p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encList encNat)))
      (encList (encList encNat)) := by
  unfold edmondsKarpStep
  let EM := encList (encList encNat)
  let EIn := encPair EM EM
  have hflow : ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) ↦ p.2) EIn EM := by
    polytime
  have hopt := ComputableInPolyTime.listGetDWithInput computableInPolyTime_bfsTable
    (ComputableInPolyTime.const 1) none
  have hbody : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × List ℕ ↦ augmentTable q.1.1 q.1.2 q.2.reverse)
      (encPair EIn (encList encUnary)) EM :=
    computableInPolyTime_augmentTable.comp
      ((ComputableInPolyTime.fst EIn (encList encUnary)).prod
        ((ComputableInPolyTime.listReverse encUnary).comp
          (ComputableInPolyTime.snd EIn (encList encUnary))))
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List (List ℕ) × List (List ℕ)) (rp : List ℕ) ↦
      augmentTable p.1 p.2 rp.reverse)
    hopt hflow hbody

/-- **Polynomial-time computability of Edmonds–Karp minimum `s`-`t` cut** on binary-encoded
capacity matrices. -/
theorem computableInPolyTime_edmondsKarpMinCut :
    ComputableInPolyTime edmondsKarpMinCut (encList (encList encNat)) encBits := by
  unfold edmondsKarpMinCut
  let EM := encList (encList encNat)
  have hm : ComputableInPolyTime (fun cap : List (List ℕ) ↦ cap.length) EM encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hcount : ComputableInPolyTime
      (fun cap : List (List ℕ) ↦ cap.length * cap.length * cap.length) EM encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hm hm) hm
  have hinit : ComputableInPolyTime
      (fun cap : List (List ℕ) ↦ List.replicate cap.length (List.replicate cap.length 0)) EM EM :=
    ComputableInPolyTime.replicate hm
      (ComputableInPolyTime.replicate hm (ComputableInPolyTime.const 0))
  -- Size invariant: `flow` is `m × m` with `flow[u][v] ≤ matGet cap u v` for all `u, v < m`.
  let inv (cap : List (List ℕ)) (_ : ℕ) (flow : List (List ℕ)) : Prop :=
    flow.length = cap.length ∧
    ∀ u (hu : u < flow.length), flow[u].length = cap.length ∧
      ∀ v (hv : v < flow[u].length), flow[u][v] ≤ matGet cap u v
  let sz (cap : List (List ℕ)) : ℕ :=
    cap.length * (2 * (cap.length * (2 * (EM cap).length + 1)) + 1)
  have hsz_poly : PolyBounded (fun cap ↦ (EM cap).length) sz := by
    have hM : PolyBounded (fun cap : List (List ℕ) ↦ (EM cap).length) (fun cap ↦ cap.length) :=
      hm.polyBounded
    have hL : PolyBounded (fun cap : List (List ℕ) ↦ (EM cap).length) (fun cap ↦ (EM cap).length) :=
      PolyBounded.self
    exact hM.mul (((PolyBounded.const 2).mul
      (hM.mul (((PolyBounded.const 2).mul hL).add (.const 1)))).add (.const 1))
  have hfinalFlow : ComputableInPolyTime
      (fun cap : List (List ℕ) ↦
        (edmondsKarpStep cap)^[cap.length * cap.length * cap.length]
          (List.replicate cap.length (List.replicate cap.length 0))) EM EM :=
    (ComputableInPolyTime.iterateWith_spec (encState := EM) (step := edmondsKarpStep)
      ComputableInPolyTime.id' hcount hinit computableInPolyTime_edmondsKarpStep
      inv
      (fun cap ↦ ⟨by simp, fun u hu ↦ ⟨by simp [List.getElem_replicate], fun v hv ↦ by
        simp [List.getElem_replicate]⟩⟩)
      (fun cap i flow _ hinv ↦ by
        unfold edmondsKarpStep
        cases hopt : (bfsTable cap flow).getD 1 none with
        | none => exact hinv
        | some rp =>
          simp only [Option.elim_some, augmentTable]
          refine ⟨by simp, fun u hu ↦ ?_⟩
          have hu' : u < cap.length := by simpa using hu
          refine ⟨by simp [List.getElem_map, List.getElem_range], fun v hv ↦ ?_⟩
          have hv' : v < cap.length := by simpa [List.getElem_map, List.getElem_range] using hv
          simp only [List.getElem_map, List.getElem_range, natMin_eq_min]
          split_ifs <;> exact Nat.min_le_left _ _)
      hsz_poly
      (fun cap i flow _ ⟨h1, h2⟩ ↦ by
        rw [length_encList]
        have hsum := List.sum_le_length_nsmul
          (flow.map fun r ↦ 2 * (encList encNat r).length + 1)
          (2 * (cap.length * (2 * (EM cap).length + 1)) + 1) (by
            intro y hy
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
            obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hr
            obtain ⟨hrlen, hru⟩ := h2 u hu
            have hr_le : (encList encNat flow[u]).length ≤
                cap.length * (2 * (EM cap).length + 1) := by
              rw [length_encList]
              have hs := List.sum_le_length_nsmul
                (flow[u].map fun x ↦ 2 * (encNat x).length + 1)
                (2 * (EM cap).length + 1) (by
                  intro z hz
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
                  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
                  have hle1 := length_encNat_mono (hru v hv)
                  have hle2 := length_encNat_matGet_le cap u v
                  have : (encNat flow[u][v]).length ≤ (EM cap).length := hle1.trans hle2
                  omega)
              have hcl : (flow[u].map fun x ↦ 2 * (encNat x).length + 1).length = cap.length := by
                simp [hrlen]
              rw [hcl] at hs
              simpa [Nat.mul_comm] using hs
            omega)
        dsimp only [sz]
        have hcl : (flow.map fun r ↦ 2 * (encList encNat r).length + 1).length = cap.length := by
          simp [h1]
        rw [hcl] at hsum
        simpa [Nat.mul_comm] using hsum)).1
  have hfinalBfs := computableInPolyTime_bfsTable.comp
    (ComputableInPolyTime.id'.prod hfinalFlow)
  have hrange := ComputableInPolyTime.unary_range' hm
  have hcell : ComputableInPolyTime
      (fun q : List (Option (List ℕ)) × ℕ ↦ (q.1.getD q.2 none).isSome)
      (encPair (encList (encOption (encList encUnary))) encUnary) encBool :=
    ComputableInPolyTime.optionIsSome (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) none)
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hcell hfinalBfs hrange)

end PolyTimeCertification

end Papers.arxiv_2604_20457
