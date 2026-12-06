module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow
public import Mathlib.Algebra.Group.Even
public import Papers.arxiv_2607_15260.Characterization
import Batteries.Tactic.Lint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Flow-Based Digraph Reconstruction from Skeleton and Indegree Sequence

This module formalizes Lemma 3.1(2) (`lem:main`) and the algorithmic reconstruction halves of
Theorem 1.1 (`thm:tour-comb`) and Theorem 1.2 (`thm:gendig-comb`) from
Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`).

## Main definitions

* `Papers.arxiv_2607_15260.orientEvenEdges`: computable linear-edge-step Hierholzer-style
  Eulerian orientation of any finite undirected simple graph whose vertices all have even degree.
* `Papers.arxiv_2607_15260.demandNetwork`: the `(n + 2)`-vertex auxiliary `s`-`t` flow network
  (`Cslib.Algorithms.Lean.MaxFlow.Network (Fin (n + 2))`) encoding vertex demands
  `dem(u) = d_out(u) - d_in(u) = deg_S(u) - 2 d(u)` on multiplicity-`1` edges of `S`.
* `Papers.arxiv_2607_15260.orientFromFlow`: converts any saturated integral flow on
  `demandNetwork S d` into a digraph in `EquivClass S d` via `orientEvenEdges`.
* `Papers.arxiv_2607_15260.reconstructDigraph`, `reconstructTournament`: executable
  deterministic polynomial-time algorithms combining `edmondsKarpDense` with `orientFromFlow`.

## Main results

* `Papers.arxiv_2607_15260.orientEvenEdges_spec`: correctness of the Eulerian orientation.
* `Papers.arxiv_2607_15260.demandNetwork_posArcs_card_le`: `demandNetwork S d` has at most
  `2 * S.edgeCount + n` positive-capacity arcs.
* `Papers.arxiv_2607_15260.reconstructDigraph_isSome_iff`,
  `Papers.arxiv_2607_15260.reconstructDigraph_mem_equivClass`,
  `Papers.arxiv_2607_15260.reconstructDigraph_augmentations_le`: Lemma 3.1(2) (`lem:main`
  part 2) with polynomial-time Edmonds–Karp realization (`≤ (n + 2) * (2 * m + n)` augmentations).
* `Papers.arxiv_2607_15260.reconstructTournament_mem`,
  `Papers.arxiv_2607_15260.reconstructTournament_of_tournament`,
  `Papers.arxiv_2607_15260.solve_from_skel_inDeg`,
  `Papers.arxiv_2607_15260.solve_from_tournament_inDeg`: constructive reconstruction solvers
  for **Theorem 1.1** (`thm:tour-comb`) and **Theorem 1.2** (`thm:gendig-comb`).
-/

public section

namespace Papers.arxiv_2607_15260

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section EulerOrientation

/-- A finite symmetric loopless arc set representing the edges of an undirected simple graph on
`Fin n`. -/
structure IsSymmLoopless {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop where
  /-- Symmetry: `(u, v) ∈ E ↔ (v, u) ∈ E`. -/
  symm : ∀ u v : Fin n, (u, v) ∈ E ↔ (v, u) ∈ E
  /-- No self-loops: `(v, v) ∉ E`. -/
  loopless : ∀ v : Fin n, (v, v) ∉ E

/-- Find the smallest neighbor of `u` in `E`, if any. -/
def firstNeighbor {n : ℕ} (E : Finset (Fin n × Fin n)) (u : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide ((u, v) ∈ E)

/-- Find the lexicographically smallest edge `(u, v) ∈ E`, if `E` is nonempty. -/
def firstEdge {n : ℕ} (E : Finset (Fin n × Fin n)) : Option (Fin n × Fin n) :=
  ((List.finRange n).find? fun u => (firstNeighbor E u).isSome).bind fun u =>
    (firstNeighbor E u).map fun v => (u, v)

/-- Delete both orientations `(u, v)` and `(v, u)` of an undirected edge from `E`. -/
def removeUndirEdge {n : ℕ} (E : Finset (Fin n × Fin n)) (u v : Fin n) :
    Finset (Fin n × Fin n) :=
  (E.erase (u, v)).erase (v, u)

/-- Trace and orient a closed trail back to `start`, deleting each traversed undirected edge. -/
def traceTrail (n : ℕ) (start : Fin n) :
    ℕ → Fin n → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) →
      Finset (Fin n × Fin n) × Finset (Fin n × Fin n)
  | 0, _, E, acc => (E, acc)
  | fuel + 1, curr, E, acc =>
    if curr = start then (E, acc)
    else match firstNeighbor E curr with
    | none => (E, acc)
    | some nxt =>
      traceTrail n start fuel nxt (removeUndirEdge E curr nxt) (insert (curr, nxt) acc)

/-- Repeatedly peel and orient closed Eulerian trails from `E` until no edges remain. -/
def orientEvenLoop (n : ℕ) :
    ℕ → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → Finset (Fin n × Fin n)
  | 0, _, acc => acc
  | fuel + 1, E, acc =>
    match firstEdge E with
    | none => acc
    | some (u, v) =>
      let res := traceTrail n u E.card v (removeUndirEdge E u v) (insert (u, v) acc)
      orientEvenLoop n fuel res.1 res.2

/-- Computable Eulerian orientation of an undirected simple graph on `Fin n` with all even
degrees. -/
def orientEvenEdges {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  orientEvenLoop n E.card E ∅

private theorem firstNeighbor_eq_some {n : ℕ} {E : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : firstNeighbor E u = some v) : (u, v) ∈ E := by
  have := List.find?_some h
  simpa using this

private theorem firstNeighbor_eq_none {n : ℕ} {E : Finset (Fin n × Fin n)} {u : Fin n}
    (h : firstNeighbor E u = none) : arcOutDeg E u = 0 := by
  rw [arcOutDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  intro e he he1
  have hmem : (u, e.2) ∈ E := by rw [← he1]; exact he
  have hnone := List.find?_eq_none.mp h e.2 (List.mem_finRange e.2)
  simp [hmem] at hnone

private theorem firstEdge_eq_some {n : ℕ} {E : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : firstEdge E = some (u, v)) : (u, v) ∈ E := by
  simp only [firstEdge, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨u', _, v', hv', heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact firstNeighbor_eq_some hv'

private theorem firstEdge_eq_none {n : ℕ} {E : Finset (Fin n × Fin n)}
    (h : firstEdge E = none) : E = ∅ := by
  by_contra hne
  rcases nonempty_iff_ne_empty.mpr hne with ⟨⟨u, v⟩, huv⟩
  have hsome : (firstNeighbor E u).isSome = true := by
    rcases hfn : firstNeighbor E u with _ | w
    · have h0 := firstNeighbor_eq_none hfn
      have hpos : 0 < arcOutDeg E u := by
        rw [arcOutDeg_eq_card_filter]
        exact card_pos.mpr ⟨(u, v), by simp [huv]⟩
      omega
    · rfl
  rcases hfind : (List.finRange n).find? (fun x => (firstNeighbor E x).isSome) with _ | u'
  · have hnone := List.find?_eq_none.mp hfind u (List.mem_finRange u)
    exact hnone hsome
  · have hu'_some : (firstNeighbor E u').isSome = true := by
      simpa using List.find?_some hfind
    rcases Option.isSome_iff_exists.mp hu'_some with ⟨v', hv'⟩
    have hfe : firstEdge E = some (u', v') := by simp [firstEdge, hfind, hv']
    rw [h] at hfe
    cases hfe

private theorem removeUndirEdge_isSymmLoopless {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsSymmLoopless E) (u v : Fin n) : IsSymmLoopless (removeUndirEdge E u v) where
  symm a b := by
    simp only [removeUndirEdge, mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩, (hE.symm a b).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩, (hE.symm b a).mp h3⟩
  loopless a h := hE.loopless a (mem_of_mem_erase (mem_of_mem_erase h))

private theorem removeUndirEdge_card {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsSymmLoopless E) {u v : Fin n} (huv : (u, v) ∈ E) :
    (removeUndirEdge E u v).card + 2 = E.card := by
  have hne : u ≠ v := fun h => hE.loopless u (h ▸ huv)
  have hvu : (v, u) ∈ E := (hE.symm u v).mp huv
  have hvu' : (v, u) ∈ E.erase (u, v) := mem_erase.mpr ⟨by simp [hne.symm], hvu⟩
  have h1 : (E.erase (u, v)).card + 1 = E.card := card_erase_add_one huv
  have h2 : ((E.erase (u, v)).erase (v, u)).card + 1 = (E.erase (u, v)).card :=
    card_erase_add_one hvu'
  simp only [removeUndirEdge]
  omega

private theorem removeUndirEdge_arcOutDeg {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsSymmLoopless E) {u v : Fin n} (huv : (u, v) ∈ E) (w : Fin n) :
    arcOutDeg (removeUndirEdge E u v) w + (if w = u then 1 else 0) + (if w = v then 1 else 0) =
      arcOutDeg E w := by
  have hne : u ≠ v := fun h => hE.loopless u (h ▸ huv)
  have hvu : (v, u) ∈ E := (hE.symm u v).mp huv
  simp only [arcOutDeg_eq_card_filter, removeUndirEdge]
  have hfilt1 : ((E.erase (u, v)).erase (v, u)).filter (fun e => e.1 = w) =
      ((E.filter fun e => e.1 = w).erase (u, v)).erase (v, u) := by
    ext e; simp only [mem_filter, mem_erase]; tauto
  rw [hfilt1]
  by_cases hwu : w = u
  · subst hwu
    have hmem1 : (w, v) ∈ E.filter (fun e => e.1 = w) := mem_filter.mpr ⟨huv, rfl⟩
    have hnot2 : (v, w) ∉ (E.filter fun e => e.1 = w).erase (w, v) := by
      simp [hne.symm]
    rw [erase_eq_of_notMem hnot2]
    simp only [↓reduceIte, hne, add_zero]
    exact card_erase_add_one hmem1
  · by_cases hwv : w = v
    · subst hwv
      have hnot1 : (u, w) ∉ E.filter (fun e => e.1 = w) := by simp [Ne.symm hwu]
      have hmem2 : (w, u) ∈ E.filter (fun e => e.1 = w) := mem_filter.mpr ⟨hvu, rfl⟩
      rw [erase_eq_of_notMem hnot1]
      simp only [hwu, ↓reduceIte, add_zero]
      exact card_erase_add_one hmem2
    · have hnot1 : (u, v) ∉ E.filter (fun e => e.1 = w) := by simp [Ne.symm hwu]
      have hnot2 : (v, u) ∉ E.filter (fun e => e.1 = w) := by simp [Ne.symm hwv]
      rw [erase_eq_of_notMem hnot1, erase_eq_of_notMem hnot2]
      simp [hwu, hwv]

private theorem arcOutDeg_insert_of_notMem {n : ℕ} {A : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : (u, v) ∉ A) (w : Fin n) :
    arcOutDeg (insert (u, v) A) w = arcOutDeg A w + if w = u then 1 else 0 := by
  simp only [arcOutDeg_eq_card_filter]
  by_cases hwu : w = u
  · subst hwu
    simp [filter_insert, card_insert_of_notMem (by simp [h] : (w, v) ∉ A.filter fun e => e.1 = w)]
  · simp [filter_insert, Ne.symm hwu, hwu]

private theorem arcInDeg_insert_of_notMem {n : ℕ} {A : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : (u, v) ∉ A) (w : Fin n) :
    arcInDeg (insert (u, v) A) w = arcInDeg A w + if w = v then 1 else 0 := by
  simp only [arcInDeg_eq_card_filter]
  by_cases hwv : w = v
  · subst hwv
    simp [filter_insert, card_insert_of_notMem (by simp [h] : (u, w) ∉ A.filter fun e => e.2 = w)]
  · simp [filter_insert, Ne.symm hwv, hwv]

private theorem traceTrail_spec {n : ℕ} (start : Fin n) :
    ∀ (fuel : ℕ) (curr : Fin n) (E acc : Finset (Fin n × Fin n)),
      IsSymmLoopless E →
      E.card ≤ fuel →
      Disjoint E acc →
      Disjoint E (reverseArcs acc) →
      (∀ v, (v, v) ∉ acc) →
      Disjoint acc (reverseArcs acc) →
      (curr = start → ∀ w, Even (arcOutDeg E w)) →
      (curr ≠ start → ∀ w, Odd (arcOutDeg E w) ↔ w = start ∨ w = curr) →
      let res := traceTrail n start fuel curr E acc
      IsSymmLoopless res.1 ∧
        res.1 ⊆ E ∧
        Disjoint res.1 res.2 ∧
        Disjoint res.1 (reverseArcs res.2) ∧
        (∀ v, (v, v) ∉ res.2) ∧
        Disjoint res.2 (reverseArcs res.2) ∧
        res.1 ∪ res.2 ∪ reverseArcs res.2 = E ∪ acc ∪ reverseArcs acc ∧
        (∀ w, Even (arcOutDeg res.1 w)) ∧
        (∀ w, ((arcOutDeg res.2 w : ℤ) - (arcInDeg res.2 w : ℤ)) =
          ((arcOutDeg acc w : ℤ) - (arcInDeg acc w : ℤ)) +
            ((if w = curr then 1 else 0) - (if w = start then 1 else 0)))
  | 0, curr, E, acc, hE, hfuel, hEA, hErA, hAloop, hAasym, heven, hodd => by
    have hE0 : E = ∅ := card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hE0
    have hcs : curr = start := by
      by_contra hne
      have h1 := (hodd hne curr).mpr (.inr rfl)
      simp at h1
    subst hcs
    exact ⟨hE, Subset.rfl, hEA, hErA, hAloop, hAasym, rfl, heven rfl,
      fun w => by simp [traceTrail]⟩
  | fuel + 1, curr, E, acc, hE, hfuel, hEA, hErA, hAloop, hAasym, heven, hodd => by
    simp only [traceTrail]
    by_cases hcs : curr = start
    · subst hcs
      simp only [↓reduceIte]
      exact ⟨hE, Subset.rfl, hEA, hErA, hAloop, hAasym, trivial, heven rfl, fun w => by ring⟩
    · simp only [hcs, ↓reduceIte]
      rcases hfn : firstNeighbor E curr with _ | nxt
      · have h0 := firstNeighbor_eq_none hfn
        have h1 := (hodd hcs curr).mpr (.inr rfl)
        rw [h0] at h1
        exact absurd h1 (by decide)
      · have hedge : (curr, nxt) ∈ E := firstNeighbor_eq_some hfn
        have hne_cn : curr ≠ nxt := fun h => hE.loopless curr (h ▸ hedge)
        have hrev_edge : (nxt, curr) ∈ E := (hE.symm curr nxt).mp hedge
        let E1 := removeUndirEdge E curr nxt
        let acc1 := insert (curr, nxt) acc
        have hE1_sl : IsSymmLoopless E1 := removeUndirEdge_isSymmLoopless hE curr nxt
        have hE1_card : E1.card + 2 = E.card := removeUndirEdge_card hE hedge
        have hE1_sub : E1 ⊆ E := erase_subset _ _ |>.trans (erase_subset _ _)
        have hnot_acc : (curr, nxt) ∉ acc := disjoint_left.mp hEA hedge
        have hnot_racc : (nxt, curr) ∉ acc := fun h =>
          disjoint_left.mp hErA hedge (mem_reverseArcs.mpr h)
        have hE1_A1 : Disjoint E1 acc1 := by
          rw [disjoint_insert_right]
          exact ⟨by simp [E1, removeUndirEdge], hEA.mono_left hE1_sub⟩
        have hE1_rA1 : Disjoint E1 (reverseArcs acc1) := by
          rw [disjoint_left]
          intro e he1 he2
          rw [mem_reverseArcs] at he2
          rcases mem_insert.mp he2 with heq | hmem
          · have : e = (nxt, curr) := Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
            subst this
            simp [E1, removeUndirEdge] at he1
          · exact disjoint_left.mp hErA (hE1_sub he1) (mem_reverseArcs.mpr hmem)
        have hA1_loop : ∀ v, (v, v) ∉ acc1 := by
          intro v hv
          rcases mem_insert.mp hv with heq | hmem
          · exact hne_cn ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
          · exact hAloop v hmem
        have hA1_asym : Disjoint acc1 (reverseArcs acc1) := by
          rw [disjoint_left]
          intro e he1 he2
          rw [mem_reverseArcs] at he2
          rcases mem_insert.mp he1 with rfl | h1
          · rcases mem_insert.mp he2 with h2 | h2
            · exact hne_cn (congrArg Prod.fst h2).symm
            · exact hnot_racc h2
          · rcases mem_insert.mp he2 with h2 | h2
            · have : e = (nxt, curr) := Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
              subst this
              exact hnot_racc h1
            · exact disjoint_left.mp hAasym h1 (mem_reverseArcs.mpr h2)
        have hdeg_rel : ∀ w,
            arcOutDeg E1 w + (if w = curr then 1 else 0) + (if w = nxt then 1 else 0) =
              arcOutDeg E w :=
          removeUndirEdge_arcOutDeg hE hedge
        have hE1_even : nxt = start → ∀ w, Even (arcOutDeg E1 w) := by
          intro hns w
          subst hns
          have hd := hdeg_rel w
          have ho := hodd hcs w
          by_cases hwc : w = curr
          · subst hwc
            have h1 : Odd (arcOutDeg E w) := ho.mpr (.inr rfl)
            have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hne_cn] at hd; omega
            rcases h1 with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          · by_cases hwn : w = nxt
            · subst hwn
              have h1 : Odd (arcOutDeg E w) := ho.mpr (.inl rfl)
              have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hwc] at hd; omega
              rcases h1 with ⟨k, hk⟩
              exact ⟨k, by omega⟩
            · have h1 : ¬ Odd (arcOutDeg E w) := fun h => by
                rcases ho.mp h with rfl | rfl <;> contradiction
              have h2 : arcOutDeg E1 w = arcOutDeg E w := by simp [hwc, hwn] at hd; omega
              rw [h2]
              exact Nat.not_odd_iff_even.mp h1
        have hE1_odd : nxt ≠ start → ∀ w, Odd (arcOutDeg E1 w) ↔ w = start ∨ w = nxt := by
          intro hns w
          have hd := hdeg_rel w
          have ho := hodd hcs w
          by_cases hwc : w = curr
          · subst hwc
            have h1 : Odd (arcOutDeg E w) := ho.mpr (.inr rfl)
            have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hne_cn] at hd; omega
            have hev : Even (arcOutDeg E1 w) := by rcases h1 with ⟨k, hk⟩; exact ⟨k, by omega⟩
            constructor
            · intro h; exact absurd h (Nat.not_odd_iff_even.mpr hev)
            · rintro (rfl | rfl)
              · exact absurd rfl hcs
              · exact absurd rfl hne_cn
          · by_cases hwn : w = nxt
            · subst hwn
              have h1 : ¬ Odd (arcOutDeg E w) := fun h => by
                rcases ho.mp h with rfl | rfl
                · exact hns rfl
                · exact hwc rfl
              have hev : Even (arcOutDeg E w) := Nat.not_odd_iff_even.mp h1
              have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hwc] at hd; omega
              have hodd1 : Odd (arcOutDeg E1 w) := by
                rcases hev with ⟨k, hk⟩
                have hkpos : 0 < k := by omega
                exact ⟨k - 1, by omega⟩
              exact ⟨fun _ => .inr rfl, fun _ => hodd1⟩
            · have h2 : arcOutDeg E1 w = arcOutDeg E w := by simp [hwc, hwn] at hd; omega
              rw [h2, ho]
              simp [hwc, hwn]
        have hrec := traceTrail_spec start fuel nxt E1 acc1 hE1_sl (by omega) hE1_A1 hE1_rA1
          hA1_loop hA1_asym hE1_even hE1_odd
        rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
        refine ⟨r1, r2.trans hE1_sub, r3, r4, r5, r6, ?_, r8, ?_⟩
        · rw [r7]
          ext ⟨a, b⟩
          simp only [E1, acc1, removeUndirEdge, mem_union, mem_erase, mem_insert, mem_reverseArcs,
            ne_eq, Prod.mk.injEq]
          constructor
          · rintro (((⟨_, _, h⟩ | (⟨rfl, rfl⟩ | h))) | (⟨rfl, rfl⟩ | h))
            · exact .inl (.inl h)
            · exact .inl (.inl hedge)
            · exact .inl (.inr h)
            · exact .inl (.inl hrev_edge)
            · exact .inr h
          · rintro ((h | h) | h)
            · by_cases h1 : a = curr ∧ b = nxt
              · exact .inl (.inr (.inl h1))
              · by_cases h2 : a = nxt ∧ b = curr
                · exact .inr (.inl ⟨h2.2, h2.1⟩)
                · exact .inl (.inl ⟨h2, h1, h⟩)
            · exact .inl (.inr (.inr h))
            · exact .inr (.inr h)
        · intro w
          rw [r9 w, arcOutDeg_insert_of_notMem hnot_acc w, arcInDeg_insert_of_notMem hnot_acc w]
          push_cast
          ring

private theorem orientEvenLoop_spec {n : ℕ} :
    ∀ (fuel : ℕ) (E acc : Finset (Fin n × Fin n)),
      IsSymmLoopless E →
      E.card ≤ fuel →
      (∀ w, Even (arcOutDeg E w)) →
      Disjoint E acc →
      Disjoint E (reverseArcs acc) →
      (∀ v, (v, v) ∉ acc) →
      Disjoint acc (reverseArcs acc) →
      IsBalancedArcSet acc →
      let res := orientEvenLoop n fuel E acc
      (∀ v, (v, v) ∉ res) ∧
        Disjoint res (reverseArcs res) ∧
        res ∪ reverseArcs res = E ∪ acc ∪ reverseArcs acc ∧
        IsBalancedArcSet res
  | 0, E, acc, _, hfuel, _, _, _, hAloop, hAasym, hAbal => by
    have hE0 : E = ∅ := card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hE0
    exact ⟨hAloop, hAasym, by simp [orientEvenLoop], hAbal⟩
  | fuel + 1, E, acc, hE, hfuel, heven, hEA, hErA, hAloop, hAasym, hAbal => by
    simp only [orientEvenLoop]
    rcases hfe : firstEdge E with _ | ⟨u, v⟩
    · have hE0 : E = ∅ := firstEdge_eq_none hfe
      subst hE0
      exact ⟨hAloop, hAasym, by simp, hAbal⟩
    · have hedge : (u, v) ∈ E := firstEdge_eq_some hfe
      have hne_uv : u ≠ v := fun h => hE.loopless u (h ▸ hedge)
      have hrev_edge : (v, u) ∈ E := (hE.symm u v).mp hedge
      let E1 := removeUndirEdge E u v
      let acc1 := insert (u, v) acc
      have hE1_sl : IsSymmLoopless E1 := removeUndirEdge_isSymmLoopless hE u v
      have hE1_card : E1.card + 2 = E.card := removeUndirEdge_card hE hedge
      have hE1_sub : E1 ⊆ E := erase_subset _ _ |>.trans (erase_subset _ _)
      have hnot_acc : (u, v) ∉ acc := disjoint_left.mp hEA hedge
      have hnot_racc : (v, u) ∉ acc := fun h =>
        disjoint_left.mp hErA hedge (mem_reverseArcs.mpr h)
      have hE1_A1 : Disjoint E1 acc1 := by
        rw [disjoint_insert_right]
        exact ⟨by simp [E1, removeUndirEdge], hEA.mono_left hE1_sub⟩
      have hE1_rA1 : Disjoint E1 (reverseArcs acc1) := by
        rw [disjoint_left]
        intro e he1 he2
        rw [mem_reverseArcs] at he2
        rcases mem_insert.mp he2 with heq | hmem
        · have : e = (v, u) := Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          subst this
          simp [E1, removeUndirEdge] at he1
        · exact disjoint_left.mp hErA (hE1_sub he1) (mem_reverseArcs.mpr hmem)
      have hA1_loop : ∀ w, (w, w) ∉ acc1 := by
        intro w hw
        rcases mem_insert.mp hw with heq | hmem
        · exact hne_uv ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
        · exact hAloop w hmem
      have hA1_asym : Disjoint acc1 (reverseArcs acc1) := by
        rw [disjoint_left]
        intro e he1 he2
        rw [mem_reverseArcs] at he2
        rcases mem_insert.mp he1 with rfl | h1
        · rcases mem_insert.mp he2 with h2 | h2
          · exact hne_uv (congrArg Prod.fst h2).symm
          · exact hnot_racc h2
        · rcases mem_insert.mp he2 with h2 | h2
          · have : e = (v, u) := Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
            subst this
            exact hnot_racc h1
          · exact disjoint_left.mp hAasym h1 (mem_reverseArcs.mpr h2)
      have hE1_odd : v ≠ u → ∀ w, Odd (arcOutDeg E1 w) ↔ w = u ∨ w = v := by
        intro _ w
        have hd := removeUndirEdge_arcOutDeg hE hedge w
        by_cases hwu : w = u
        · subst hwu
          have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hne_uv] at hd; omega
          rcases heven w with ⟨k, hk⟩
          have hkpos : 0 < k := by omega
          exact ⟨fun _ => .inl rfl, fun _ => ⟨k - 1, by omega⟩⟩
        · by_cases hwv : w = v
          · subst hwv
            have h2 : arcOutDeg E1 w + 1 = arcOutDeg E w := by simp [hwu] at hd; omega
            rcases heven w with ⟨k, hk⟩
            have hkpos : 0 < k := by omega
            exact ⟨fun _ => .inr rfl, fun _ => ⟨k - 1, by omega⟩⟩
          · have h2 : arcOutDeg E1 w = arcOutDeg E w := by simp [hwu, hwv] at hd; omega
            rw [h2]
            exact ⟨fun h => absurd h (Nat.not_odd_iff_even.mpr (heven w)),
              fun h => by rcases h with rfl | rfl <;> contradiction⟩
      have htr := traceTrail_spec u E.card v E1 acc1 hE1_sl (by omega) hE1_A1 hE1_rA1
        hA1_loop hA1_asym (fun h => absurd h hne_uv.symm) hE1_odd
      rcases htr with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
      have htr_bal : IsBalancedArcSet (traceTrail n u E.card v E1 acc1).2 := by
        rw [isBalancedArcSet_iff]
        intro w
        have hdiff := t9 w
        rw [arcOutDeg_insert_of_notMem hnot_acc w, arcInDeg_insert_of_notMem hnot_acc w] at hdiff
        have hb : (arcOutDeg acc w : ℤ) = (arcInDeg acc w : ℤ) := by
          exact_mod_cast (isBalancedArcSet_iff.mp hAbal w).symm
        have hzero : ((arcOutDeg (traceTrail n u E.card v E1 acc1).2 w : ℤ) -
            (arcInDeg (traceTrail n u E.card v E1 acc1).2 w : ℤ)) = 0 := by
          rw [hdiff]
          push_cast
          rw [hb]
          ring
        omega
      have htr_card : (traceTrail n u E.card v E1 acc1).1.card ≤ fuel := by
        have := card_le_card t2
        omega
      have hrec := orientEvenLoop_spec fuel (traceTrail n u E.card v E1 acc1).1
        (traceTrail n u E.card v E1 acc1).2 t1 htr_card t8 t3 t4 t5 t6 htr_bal
      rcases hrec with ⟨r1, r2, r3, r4⟩
      refine ⟨r1, r2, ?_, r4⟩
      rw [r3, t7]
      ext ⟨a, b⟩
      simp only [E1, acc1, removeUndirEdge, mem_union, mem_erase, mem_insert, mem_reverseArcs,
        ne_eq, Prod.mk.injEq]
      constructor
      · rintro (((⟨_, _, h⟩ | (⟨rfl, rfl⟩ | h))) | (⟨rfl, rfl⟩ | h))
        · exact .inl (.inl h)
        · exact .inl (.inl hedge)
        · exact .inl (.inr h)
        · exact .inl (.inl hrev_edge)
        · exact .inr h
      · rintro ((h | h) | h)
        · by_cases h1 : a = u ∧ b = v
          · exact .inl (.inr (.inl h1))
          · by_cases h2 : a = v ∧ b = u
            · exact .inr (.inl ⟨h2.2, h2.1⟩)
            · exact .inl (.inl ⟨h2, h1, h⟩)
        · exact .inl (.inr (.inr h))
        · exact .inr (.inr h)

/-- Correctness of `orientEvenEdges`: every symmetric loopless even-degree graph on `Fin n` is
oriented into a loopless, asymmetric, balanced arc set whose symmetrization recovers `E`. -/
theorem orientEvenEdges_spec {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsSymmLoopless E) (heven : ∀ w : Fin n, Even (arcOutDeg E w)) :
    (∀ v : Fin n, (v, v) ∉ orientEvenEdges E) ∧
      Disjoint (orientEvenEdges E) (reverseArcs (orientEvenEdges E)) ∧
      orientEvenEdges E ∪ reverseArcs (orientEvenEdges E) = E ∧
      IsBalancedArcSet (orientEvenEdges E) := by
  have hemp_rev : reverseArcs (∅ : Finset (Fin n × Fin n)) = ∅ := by ext e; simp
  have h := orientEvenLoop_spec E.card E ∅ hE le_rfl heven (disjoint_empty_right E)
    (by rw [hemp_rev]; exact disjoint_empty_right E) (by simp) (by simp) isBalancedArcSet_empty
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [hemp_rev, union_empty, union_empty] at h3
  exact ⟨h1, h2, h3, h4⟩

/-- `orientEvenEdges E` produces exactly `E.card / 2` directed arcs (`2 * card = E.card`),
matching the linear `O(m)` Euler-tour orientation step of Lemma 3.1(2). -/
theorem two_mul_card_orientEvenEdges_eq {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : IsSymmLoopless E) (heven : ∀ w : Fin n, Even (arcOutDeg E w)) :
    2 * (orientEvenEdges E).card = E.card := by
  have hspec := orientEvenEdges_spec hE heven
  have hcard_rev : (reverseArcs (orientEvenEdges E)).card = (orientEvenEdges E).card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ |>.symm
    · intro e he; exact mem_reverseArcs.mpr he
    · intro e₁ _ e₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro e he; exact ⟨(e.2, e.1), mem_reverseArcs.mp he, rfl⟩
  have hdisj := hspec.2.1
  have hunion := hspec.2.2.1
  calc
    2 * (orientEvenEdges E).card
        = (orientEvenEdges E).card + (reverseArcs (orientEvenEdges E)).card := by
          rw [hcard_rev, two_mul]
    _ = (orientEvenEdges E ∪ reverseArcs (orientEvenEdges E)).card :=
          (card_union_of_disjoint hdisj).symm
    _ = E.card := by rw [hunion]

end EulerOrientation

section DemandNetwork

/-- Embed an original vertex `u : Fin n` into the `(n + 2)`-vertex auxiliary flow network. -/
def origV {n : ℕ} (u : Fin n) : Fin (n + 2) :=
  ⟨u.1, by omega⟩

/-- Source vertex `s` of the `(n + 2)`-vertex auxiliary flow network. -/
def srcV (n : ℕ) : Fin (n + 2) :=
  ⟨n, by omega⟩

/-- Sink vertex `t` of the `(n + 2)`-vertex auxiliary flow network. -/
def snkV (n : ℕ) : Fin (n + 2) :=
  ⟨n + 1, by omega⟩

theorem srcV_ne_snkV (n : ℕ) : srcV n ≠ snkV n := by
  intro h
  have := congrArg Fin.val h
  simp [srcV, snkV] at this

theorem origV_ne_srcV {n : ℕ} (u : Fin n) : origV u ≠ srcV n := by
  intro h
  have := congrArg Fin.val h
  simp [origV, srcV] at this
  omega

theorem origV_ne_snkV {n : ℕ} (u : Fin n) : origV u ≠ snkV n := by
  intro h
  have := congrArg Fin.val h
  simp [origV, snkV] at this
  omega

theorem origV_injective {n : ℕ} : Function.Injective (origV (n := n)) := by
  intro u v h
  exact Fin.ext (congrArg (Fin.val (n := n + 2)) h)

/-- Vertex demand `dem(u) = deg_S(u) - 2 d(u) = d_out(u) - d_in(u)` from Section 3 (L519–523). -/
def demand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) (u : Fin n) : ℤ :=
  (S.deg u : ℤ) - 2 * (d u : ℤ)

/-- Positive part of vertex demand (capacity of `(s, u)`). -/
def posDemand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) (u : Fin n) : ℕ :=
  (demand S d u).toNat

/-- Negative part of vertex demand (capacity of `(u, t)`). -/
def negDemand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) (u : Fin n) : ℕ :=
  (-demand S d u).toNat

/-- Total positive demand across all vertices. -/
def totalPosDemand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) : ℕ :=
  ∑ u : Fin n, posDemand S d u

/-- Total negative demand across all vertices. -/
def totalNegDemand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) : ℕ :=
  ∑ u : Fin n, negDemand S d u

theorem posDemand_sub_negDemand {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) (u : Fin n) :
    (posDemand S d u : ℤ) - (negDemand S d u : ℤ) = demand S d u := by
  simp only [posDemand, negDemand]
  rcases Int.le_total (demand S d u) 0 with h | h <;> omega

theorem totalPosDemand_eq_totalNegDemand_iff {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    totalPosDemand S d = totalNegDemand S d ↔ ∑ u : Fin n, d u = S.edgeCount := by
  have hsum : (totalPosDemand S d : ℤ) - (totalNegDemand S d : ℤ) =
      (2 * S.edgeCount : ℤ) - 2 * (∑ u : Fin n, (d u : ℤ)) := by
    simp only [totalPosDemand, totalNegDemand]
    push_cast
    rw [← sum_sub_distrib]
    have h1 : ∑ u : Fin n, ((posDemand S d u : ℤ) - (negDemand S d u : ℤ)) =
        ∑ u : Fin n, ((S.deg u : ℤ) - 2 * (d u : ℤ)) :=
      sum_congr rfl fun u _ => posDemand_sub_negDemand S d u
    rw [h1, sum_sub_distrib, ← mul_sum]
    have h2 : (∑ u : Fin n, (S.deg u : ℤ)) = (2 * S.edgeCount : ℤ) := by
      exact_mod_cast S.two_mul_edgeCount.symm
    rw [h2]
  have hcast : (∑ u : Fin n, (d u : ℤ)) = ((∑ u : Fin n, d u : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast] at hsum
  omega

/-- The auxiliary `(n + 2)`-vertex `s`-`t` flow network for Lemma 3.1(2) (Section 3, L523). -/
def demandNetwork {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    Network (Fin (n + 2)) where
  s := srcV n
  t := snkV n
  cap x y :=
    if hx : x.1 < n then
      if hy : y.1 < n then
        if S.mult ⟨x.1, hx⟩ ⟨y.1, hy⟩ = 1 then 1 else 0
      else if y = snkV n then negDemand S d ⟨x.1, hx⟩ else 0
    else if x = srcV n then
      if hy : y.1 < n then posDemand S d ⟨y.1, hy⟩ else 0
    else 0

private theorem demandNetwork_cap_orig_orig {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (u v : Fin n) :
    (demandNetwork S d).cap (origV u) (origV v) = if S.mult u v = 1 then 1 else 0 := by
  simp [demandNetwork, origV]

private theorem demandNetwork_cap_src_orig {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (u : Fin n) :
    (demandNetwork S d).cap (srcV n) (origV u) = posDemand S d u := by
  simp [demandNetwork, srcV, origV]

private theorem demandNetwork_cap_orig_snk {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (u : Fin n) :
    (demandNetwork S d).cap (origV u) (snkV n) = negDemand S d u := by
  simp [demandNetwork, origV, snkV]

private theorem demandNetwork_cap_to_src {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (x : Fin (n + 2)) :
    (demandNetwork S d).cap x (srcV n) = 0 := by
  simp [demandNetwork, srcV, snkV]

private theorem demandNetwork_cap_from_snk {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (y : Fin (n + 2)) :
    (demandNetwork S d).cap (snkV n) y = 0 := by
  simp [demandNetwork, snkV, srcV]

private theorem demandNetwork_cap_src_snk {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    (demandNetwork S d).cap (srcV n) (snkV n) = 0 := by
  simp [demandNetwork, srcV, snkV]

private theorem sum_fin_add_two {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (n + 2) → M) :
    ∑ x : Fin (n + 2), g x = (∑ u : Fin n, g (origV u)) + g (srcV n) + g (snkV n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- Size bound for Lemma 3.1(2): `demandNetwork S d` has at most `2 * S.edgeCount + n`
positive-capacity arcs. -/
theorem demandNetwork_posArcs_card_le {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    (demandNetwork S d).posArcs.card ≤ 2 * S.edgeCount + n := by
  let A_int : Finset (Fin (n + 2) × Fin (n + 2)) :=
    (univ.filter fun e : Fin n × Fin n => S.mult e.1 e.2 = 1).image
      fun e => (origV e.1, origV e.2)
  let A_term : Finset (Fin (n + 2) × Fin (n + 2)) :=
    univ.image fun u : Fin n =>
      if 0 < posDemand S d u then (srcV n, origV u) else (origV u, snkV n)
  have hsub : (demandNetwork S d).posArcs ⊆ A_int ∪ A_term := by
    intro ⟨x, y⟩ hxy
    simp only [Network.posArcs, mem_filter, mem_univ, true_and] at hxy
    rcases hxy with ⟨_, hcap⟩
    rw [mem_union]
    by_cases hx : x.1 < n
    · by_cases hy : y.1 < n
      · left
        have hx' : origV ⟨x.1, hx⟩ = x := Fin.ext rfl
        have hy' : origV ⟨y.1, hy⟩ = y := Fin.ext rfl
        rw [← hx', ← hy', demandNetwork_cap_orig_orig] at hcap
        have hm : S.mult ⟨x.1, hx⟩ ⟨y.1, hy⟩ = 1 := by split_ifs at hcap <;> omega
        exact mem_image.mpr ⟨(⟨x.1, hx⟩, ⟨y.1, hy⟩), by simp [hm], Prod.ext hx' hy'⟩
      · right
        have hys : y = snkV n := by
          simp only [demandNetwork, hx, hy, ↓reduceDIte] at hcap
          split_ifs at hcap with h
          · exact h
          · omega
        have hx' : origV ⟨x.1, hx⟩ = x := Fin.ext rfl
        rw [← hx', hys, demandNetwork_cap_orig_snk] at hcap
        have hpos0 : ¬ 0 < posDemand S d ⟨x.1, hx⟩ := by
          simp only [posDemand, negDemand] at hcap ⊢; omega
        refine mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, ?_⟩
        simp only [hpos0, ↓reduceIte]
        exact Prod.ext hx' hys.symm
    · right
      have hxs : x = srcV n := by
        by_contra hne
        simp [demandNetwork, hx, hne] at hcap
      have hy : y.1 < n := by
        by_contra hyn
        simp [demandNetwork, hxs, hyn, srcV] at hcap
      have hy' : origV ⟨y.1, hy⟩ = y := Fin.ext rfl
      rw [hxs, ← hy', demandNetwork_cap_src_orig] at hcap
      refine mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, ?_⟩
      simp only [hcap, ↓reduceIte]
      exact Prod.ext hxs.symm hy'
  have hcard_int : A_int.card ≤ 2 * S.edgeCount := by
    calc A_int.card
        ≤ (univ.filter fun e : Fin n × Fin n => S.mult e.1 e.2 = 1).card := card_image_le
      _ = ∑ u : Fin n, S.simpleDeg u := by
          simp only [Skeleton.simpleDeg_eq_card_filter, card_filter, Fintype.sum_prod_type]
      _ ≤ ∑ u : Fin n, S.deg u := by
          refine sum_le_sum fun u _ => ?_
          rw [S.deg_eq_simpleDeg_add_two_mul_doubleDeg u]
          omega
      _ = 2 * S.edgeCount := S.two_mul_edgeCount.symm
  have hcard_term : A_term.card ≤ n := by
    calc A_term.card ≤ (univ : Finset (Fin n)).card := card_image_le
      _ = n := by simp
  calc (demandNetwork S d).posArcs.card
      ≤ (A_int ∪ A_term).card := card_le_card hsub
    _ ≤ A_int.card + A_term.card := card_union_le _ _
    _ ≤ 2 * S.edgeCount + n := Nat.add_le_add hcard_int hcard_term

/-- Every feasible flow on `demandNetwork S d` has value at most `totalPosDemand S d`. -/
theorem demandNetwork_flow_value_le {n : ℕ} {S : Skeleton (Fin n)} {d : Fin n → ℕ}
    (f : (demandNetwork S d).Flow) :
    f.value ≤ (totalPosDemand S d : ℤ) := by
  have hval : f.value = ∑ u : Fin n, (f (srcV n) (origV u) : ℤ) := by
    rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
    change ∑ y : Fin (n + 2), ((f (srcV n) y : ℤ) - (f y (srcV n) : ℤ)) = _
    rw [sum_fin_add_two]
    have h0 : ∀ x, f x (srcV n) = 0 := fun x =>
      Nat.eq_zero_of_le_zero ((f.le_cap x (srcV n)).trans_eq (demandNetwork_cap_to_src S d x))
    have hsnk : f (srcV n) (snkV n) = 0 :=
      Nat.eq_zero_of_le_zero
        ((f.le_cap (srcV n) (snkV n)).trans_eq (demandNetwork_cap_src_snk S d))
    simp [h0, hsnk]
  rw [hval, totalPosDemand]
  push_cast
  refine sum_le_sum fun u _ => ?_
  exact_mod_cast (f.le_cap (srcV n) (origV u)).trans_eq (demandNetwork_cap_src_orig S d u)

/-- Any digraph `G ∈ EquivClass S d` induces a saturated integral flow on `demandNetwork S d`
with value `totalPosDemand S d`, and forces `totalPosDemand S d = totalNegDemand S d`. -/
theorem exists_saturated_flow_of_mem_equivClass {n : ℕ} {S : Skeleton (Fin n)} {d : Fin n → ℕ}
    {G : Digraph (Fin n)} (hG : G ∈ EquivClass S d) :
    totalPosDemand S d = totalNegDemand S d ∧
      ∃ f : (demandNetwork S d).Flow, f.value = (totalPosDemand S d : ℤ) := by
  classical
  have ⟨hloop, hskel, hindeg⟩ := (mem_equivClass_iff S d G).mp hG
  have hbal_tot : totalPosDemand S d = totalNegDemand S d := by
    rw [totalPosDemand_eq_totalNegDemand_iff, ← hindeg, sum_inDeg_eq_edgeCount, ← hskel,
      skeleton_edgeCount_eq_edgeCount G hloop]
  refine ⟨hbal_tot, ?_⟩
  let fFun : Fin (n + 2) → Fin (n + 2) → ℕ := fun x y =>
    if hx : x.1 < n then
      if hy : y.1 < n then
        if S.mult ⟨x.1, hx⟩ ⟨y.1, hy⟩ = 1 ∧ G.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ then 1 else 0
      else if y = snkV n then negDemand S d ⟨x.1, hx⟩ else 0
    else if x = srcV n then
      if hy : y.1 < n then posDemand S d ⟨y.1, hy⟩ else 0
    else 0
  have hf_le : ∀ x y, fFun x y ≤ (demandNetwork S d).cap x y := by
    intro x y
    simp only [fFun, demandNetwork]
    split_ifs <;> omega
  have hf_cons : ∀ v : Fin (n + 2), v ≠ (demandNetwork S d).s → v ≠ (demandNetwork S d).t →
      ∑ u : Fin (n + 2), fFun u v = ∑ w : Fin (n + 2), fFun v w := by
    intro v hvs hvt
    have hv : v.1 < n := by
      have hs : v.1 ≠ n := fun h => hvs (Fin.ext h)
      have ht : v.1 ≠ n + 1 := fun h => hvt (Fin.ext h)
      omega
    let u₀ : Fin n := ⟨v.1, hv⟩
    have hv_eq : v = origV u₀ := Fin.ext rfl
    rw [hv_eq, sum_fin_add_two, sum_fin_add_two]
    have h1 : ∀ a : Fin n, fFun (origV a) (origV u₀) =
        if S.mult a u₀ = 1 ∧ G.Adj a u₀ then 1 else 0 := fun a => by simp [fFun, origV]
    have h2 : ∀ a : Fin n, fFun (origV u₀) (origV a) =
        if S.mult u₀ a = 1 ∧ G.Adj u₀ a then 1 else 0 := fun a => by simp [fFun, origV]
    have h3 : fFun (srcV n) (origV u₀) = posDemand S d u₀ := by simp [fFun, srcV, origV]
    have h4 : fFun (snkV n) (origV u₀) = 0 := by simp [fFun, snkV, srcV]
    have h5 : fFun (origV u₀) (srcV n) = 0 := by simp [fFun, origV, srcV, snkV]
    have h6 : fFun (origV u₀) (snkV n) = negDemand S d u₀ := by simp [fFun, origV, snkV]
    simp only [h1, h2, h3, h4, h5, h6, add_zero]
    -- Compare `(outDeg₁ - inDeg₁)` with `outDeg - inDeg = demand = posDemand - negDemand`.
    have hdiff :
        ((∑ a : Fin n, if S.mult u₀ a = 1 ∧ G.Adj u₀ a then (1 : ℕ) else 0 : ℕ) : ℤ) -
        ((∑ a : Fin n, if S.mult a u₀ = 1 ∧ G.Adj a u₀ then (1 : ℕ) else 0 : ℕ) : ℤ) =
        (outDeg G u₀ : ℤ) - (inDeg G u₀ : ℤ) := by
      rw [outDeg_eq_sum, inDeg_eq_sum]
      push_cast
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      have hm : S.mult u₀ a = (if G.Adj u₀ a then 1 else 0) + (if G.Adj a u₀ then 1 else 0) := by
        rw [← hskel, skeleton_mult_of_isLoopless G hloop u₀ a]
      rw [S.symm a u₀]
      by_cases h1 : G.Adj u₀ a <;> by_cases h2 : G.Adj a u₀ <;> simp [hm, h1, h2]
    have hdem : (outDeg G u₀ : ℤ) - (inDeg G u₀ : ℤ) = demand S d u₀ := by
      have hsum_deg := inDeg_add_outDeg_eq_skeleton_deg G hloop u₀
      rw [hskel] at hsum_deg
      have hd_eq : inDeg G u₀ = d u₀ := congrFun hindeg u₀
      rw [demand]
      omega
    have hpn := posDemand_sub_negDemand S d u₀
    omega
  refine ⟨⟨fFun, hf_le, hf_cons⟩, ?_⟩
  rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
  change ∑ y : Fin (n + 2), ((fFun (srcV n) y : ℤ) - (fFun y (srcV n) : ℤ)) = _
  rw [sum_fin_add_two]
  have hto : ∀ x, fFun x (srcV n) = 0 := fun x =>
    Nat.eq_zero_of_le_zero ((hf_le x (srcV n)).trans_eq (demandNetwork_cap_to_src S d x))
  have hst : fFun (srcV n) (snkV n) = 0 :=
    Nat.eq_zero_of_le_zero ((hf_le (srcV n) (snkV n)).trans_eq (demandNetwork_cap_src_snk S d))
  have hso : ∀ u : Fin n, fFun (srcV n) (origV u) = posDemand S d u := fun u => by
    simp [fFun, srcV, origV]
  simp [hto, hst, hso, totalPosDemand]

/-- Given a saturated integral flow `f` on `demandNetwork S d`, orient the multiplicity-`2` pairs,
the unit-flow edges, and the remaining zero-flow even-degree subgraph via `orientEvenEdges`. -/
@[expose] def orientFromFlow {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (f : (demandNetwork S d).Flow) : Digraph (Fin n) :=
  let E0 : Finset (Fin n × Fin n) :=
    univ.filter fun e => S.mult e.1 e.2 = 1 ∧ f (origV e.1) (origV e.2) = f (origV e.2) (origV e.1)
  let O0 := orientEvenEdges E0
  { Adj := fun u v =>
      S.mult u v = 2 ∨
      (S.mult u v = 1 ∧ f (origV v) (origV u) < f (origV u) (origV v)) ∨
      (u, v) ∈ O0 }

instance instDecidableRelOrientFromFlow {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (f : (demandNetwork S d).Flow) : DecidableRel (orientFromFlow S d f).Adj := by
  intro u v
  simp only [orientFromFlow]
  infer_instance

/-- Soundness of `orientFromFlow` (Lemma 3.1(2)): any saturated integral flow on
`demandNetwork S d` yields a digraph belonging to `EquivClass S d`. -/
theorem orientFromFlow_mem_equivClass {n : ℕ} {S : Skeleton (Fin n)} {d : Fin n → ℕ}
    (hbal : totalPosDemand S d = totalNegDemand S d)
    (f : (demandNetwork S d).Flow) (hf : f.value = (totalPosDemand S d : ℤ)) :
    orientFromFlow S d f ∈ EquivClass S d := by
  -- Step 1: saturation of every source arc `(srcV, origV u)` and every sink arc `(origV u, snkV)`.
  have hto_src : ∀ x, f x (srcV n) = 0 := fun x =>
    Nat.eq_zero_of_le_zero ((f.le_cap x (srcV n)).trans_eq (demandNetwork_cap_to_src S d x))
  have hfrom_snk : ∀ y, f (snkV n) y = 0 := fun y =>
    Nat.eq_zero_of_le_zero ((f.le_cap (snkV n) y).trans_eq (demandNetwork_cap_from_snk S d y))
  have hst : f (srcV n) (snkV n) = 0 :=
    Nat.eq_zero_of_le_zero
      ((f.le_cap (srcV n) (snkV n)).trans_eq (demandNetwork_cap_src_snk S d))
  have hsrc_sum : ∑ u : Fin n, f (srcV n) (origV u) = totalPosDemand S d := by
    have hval : f.value = ∑ u : Fin n, (f (srcV n) (origV u) : ℤ) := by
      rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
      change ∑ y : Fin (n + 2), ((f (srcV n) y : ℤ) - (f y (srcV n) : ℤ)) = _
      rw [sum_fin_add_two]
      simp [hto_src, hst]
    have hcast : ((∑ u : Fin n, f (srcV n) (origV u) : ℕ) : ℤ) = (totalPosDemand S d : ℤ) := by
      rw [← hf, hval]; push_cast; rfl
    exact_mod_cast hcast
  have hsrc_sat : ∀ u : Fin n, f (srcV n) (origV u) = posDemand S d u := by
    have hle : ∀ u ∈ (univ : Finset (Fin n)), f (srcV n) (origV u) ≤ posDemand S d u := fun u _ =>
      (f.le_cap (srcV n) (origV u)).trans_eq (demandNetwork_cap_src_orig S d u)
    intro u
    exact (sum_eq_sum_iff_of_le hle).mp hsrc_sum u (mem_univ u)
  have hsnk_sum : ∑ u : Fin n, f (origV u) (snkV n) = totalNegDemand S d := by
    -- Cut `univ.erase (snkV n)` separates `srcV` from `snkV`.
    let cutS : Finset (Fin (n + 2)) := univ.erase (snkV n)
    have hcut : (demandNetwork S d).IsCut cutS := by
      refine ⟨?_, ?_⟩
      · exact mem_erase.mpr ⟨srcV_ne_snkV n, mem_univ _⟩
      · exact notMem_erase _ _
    have hcross := f.value_eq_netFlow_across_cut hcut
    have hcompl : (univ : Finset (Fin (n + 2))) \ cutS = {snkV n} := by
      ext x; simp [cutS]
    rw [hcompl] at hcross
    simp only [sum_singleton, hfrom_snk, Nat.cast_zero, sum_const_zero, sub_zero] at hcross
    have hsum_cut : ∑ u ∈ cutS, (f u (snkV n) : ℤ) = ∑ u : Fin n, (f (origV u) (snkV n) : ℤ) := by
      have h1 := sum_fin_add_two (fun x => if x ∈ cutS then (f x (snkV n) : ℤ) else 0)
      rw [← sum_filter] at h1
      have hfilt : univ.filter (fun x => x ∈ cutS) = cutS := by ext x; simp
      rw [hfilt] at h1
      rw [h1]
      have h_in : ∀ u : Fin n, origV u ∈ cutS := fun u =>
        mem_erase.mpr ⟨origV_ne_snkV u, mem_univ _⟩
      simp [h_in, hst, cutS]
    rw [hsum_cut] at hcross
    have hcast : ((∑ u : Fin n, f (origV u) (snkV n) : ℕ) : ℤ) = (totalNegDemand S d : ℤ) := by
      rw [← hbal, ← hf, hcross]; push_cast; rfl
    exact_mod_cast hcast
  have hsnk_sat : ∀ u : Fin n, f (origV u) (snkV n) = negDemand S d u := by
    have hle : ∀ u ∈ (univ : Finset (Fin n)), f (origV u) (snkV n) ≤ negDemand S d u := fun u _ =>
      (f.le_cap (origV u) (snkV n)).trans_eq (demandNetwork_cap_orig_snk S d u)
    intro u
    exact (sum_eq_sum_iff_of_le hle).mp hsnk_sum u (mem_univ u)
  -- Step 2: flow conservation at each original vertex `u : Fin n`.
  have hflow_le1 : ∀ u v : Fin n, f (origV u) (origV v) ≤ if S.mult u v = 1 then 1 else 0 :=
    fun u v => (f.le_cap (origV u) (origV v)).trans_eq (demandNetwork_cap_orig_orig S d u v)
  have hcons_u : ∀ u : Fin n,
      ∑ v : Fin n, ((f (origV u) (origV v) : ℤ) - (f (origV v) (origV u) : ℤ)) =
        demand S d u := by
    intro u
    have hc := f.conserve (origV u) (origV_ne_srcV u) (origV_ne_snkV u)
    rw [sum_fin_add_two, sum_fin_add_two, hsrc_sat u, hfrom_snk, hto_src, hsnk_sat u,
      add_zero] at hc
    have hpn := posDemand_sub_negDemand S d u
    have hsum_int :
        ((∑ v : Fin n, f (origV v) (origV u) : ℕ) : ℤ) + (posDemand S d u : ℤ) =
        ((∑ v : Fin n, f (origV u) (origV v) : ℕ) : ℤ) + (negDemand S d u : ℤ) := by
      exact_mod_cast hc
    rw [sum_sub_distrib]
    push_cast at hsum_int
    linarith
  -- Step 3: show `E0` (unoriented multiplicity-`1` edges) is symmetric, loopless, and even-degree.
  let E0 : Finset (Fin n × Fin n) :=
    univ.filter fun e => S.mult e.1 e.2 = 1 ∧ f (origV e.1) (origV e.2) = f (origV e.2) (origV e.1)
  have hE0_sl : IsSymmLoopless E0 := by
    refine ⟨fun u v => ?_, fun v hv => ?_⟩
    · simp only [E0, mem_filter, mem_univ, true_and, S.symm u v, eq_comm]
    · simp only [E0, mem_filter, mem_univ, true_and, S.loopless v] at hv
      omega
  have hE0_even : ∀ u : Fin n, Even (arcOutDeg E0 u) := by
    intro u
    have hpart : S.simpleDeg u = arcOutDeg E0 u +
        (univ.filter fun v : Fin n =>
          S.mult u v = 1 ∧ f (origV v) (origV u) < f (origV u) (origV v)).card +
        (univ.filter fun v : Fin n =>
          S.mult u v = 1 ∧ f (origV u) (origV v) < f (origV v) (origV u)).card := by
      have houtE0 : arcOutDeg E0 u =
          (univ.filter fun v : Fin n =>
            S.mult u v = 1 ∧ f (origV u) (origV v) = f (origV v) (origV u)).card := by
        rw [arcOutDeg_eq_card_filter]
        refine card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he
          simp only [E0, mem_filter, mem_univ, true_and] at he ⊢
          rw [← he.2]; exact he.1
        · intro e₁ he₁ e₂ he₂ h
          simp only [mem_filter] at he₁ he₂
          exact Prod.ext (he₁.2.trans he₂.2.symm) h
        · intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          exact ⟨(u, v), by simp [E0, hv], rfl⟩
      rw [houtE0, Skeleton.simpleDeg_eq_card_filter, card_filter, card_filter, card_filter,
        card_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hm : S.mult u v = 1
      · rcases lt_trichotomy (f (origV u) (origV v)) (f (origV v) (origV u)) with hlt | heq | hgt
        · simp [hm, hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [hm, heq]
        · simp [hm, hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      · simp [hm]
    have hskew :
        ((univ.filter fun v : Fin n =>
          S.mult u v = 1 ∧ f (origV v) (origV u) < f (origV u) (origV v)).card : ℤ) -
        ((univ.filter fun v : Fin n =>
          S.mult u v = 1 ∧ f (origV u) (origV v) < f (origV v) (origV u)).card : ℤ) =
        demand S d u := by
      rw [← hcons_u u, card_filter, card_filter]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have h1 := hflow_le1 u v
      have h2 := hflow_le1 v u
      rw [S.symm v u] at h2
      by_cases hm : S.mult u v = 1
      · simp only [hm, ↓reduceIte] at h1 h2 ⊢
        have ha : f (origV u) (origV v) = 0 ∨ f (origV u) (origV v) = 1 := by omega
        have hb : f (origV v) (origV u) = 0 ∨ f (origV v) (origV u) = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
      · simp only [hm, ↓reduceIte, Nat.le_zero] at h1 h2
        simp [hm, h1, h2]
    have hdeg := S.deg_eq_simpleDeg_add_two_mul_doubleDeg u
    rw [demand, hdeg] at hskew
    refine ⟨(d u - S.doubleDeg u -
      (univ.filter fun v : Fin n =>
        S.mult u v = 1 ∧ f (origV u) (origV v) < f (origV v) (origV u)).card), ?_⟩
    omega
  -- Step 4: verify `IsLoopless`, `skeleton = S`, and `inDeg = d`.
  have ⟨hO0_loop, hO0_asym, hO0_union, hO0_bal⟩ := orientEvenEdges_spec hE0_sl hE0_even
  let G := orientFromFlow S d f
  rw [mem_equivClass_iff]
  have hG_loop : IsLoopless G := by
    rw [isLoopless_iff]
    intro v hv
    rcases hv with h1 | ⟨h2, _⟩ | h3
    · rw [S.loopless v] at h1; omega
    · rw [S.loopless v] at h2; omega
    · exact hO0_loop v h3
  have hG_skel : skeleton G = S := by
    ext u v
    rw [skeleton_mult_of_isLoopless G hG_loop u v]
    have hle := S.le_two u v
    have hsym := S.symm u v
    have hO0_sub : ∀ a b, (a, b) ∈ orientEvenEdges E0 →
        S.mult a b = 1 ∧ f (origV a) (origV b) = f (origV b) (origV a) := by
      intro a b hab
      have hmem : (a, b) ∈ E0 := by
        rw [← hO0_union]; exact mem_union_left _ hab
      simpa [E0] using hmem
    by_cases h2 : S.mult u v = 2
    · have ha : G.Adj u v := .inl h2
      have hb : G.Adj v u := .inl (by omega)
      simp [ha, hb, h2]
    · by_cases h1 : S.mult u v = 1
      · rcases lt_trichotomy (f (origV u) (origV v)) (f (origV v) (origV u)) with hlt | heq | hgt
        · have ha : ¬ G.Adj u v := by
            rintro (hm | ⟨_, hlt'⟩ | hmem)
            · omega
            · omega
            · have := (hO0_sub u v hmem).2; omega
          have hb : G.Adj v u := .inr (.inl ⟨by omega, hlt⟩)
          simp [ha, hb, h1]
        · have hmemE0 : (u, v) ∈ E0 := by simp [E0, h1, heq]
          rw [← hO0_union, mem_union, mem_reverseArcs] at hmemE0
          rcases hmemE0 with huvO | hvuO
          · have ha : G.Adj u v := .inr (.inr huvO)
            have hnotvu : (v, u) ∉ orientEvenEdges E0 := fun h =>
              disjoint_left.mp hO0_asym huvO (mem_reverseArcs.mpr h)
            have hb : ¬ G.Adj v u := by
              rintro (hm | ⟨_, hlt'⟩ | hmem)
              · omega
              · omega
              · exact hnotvu hmem
            simp [ha, hb, h1]
          · have hb : G.Adj v u := .inr (.inr hvuO)
            have hnotuv : (u, v) ∉ orientEvenEdges E0 := fun h =>
              disjoint_left.mp hO0_asym h (mem_reverseArcs.mpr hvuO)
            have ha : ¬ G.Adj u v := by
              rintro (hm | ⟨_, hlt'⟩ | hmem)
              · omega
              · omega
              · exact hnotuv hmem
            simp [ha, hb, h1]
        · have ha : G.Adj u v := .inr (.inl ⟨h1, hgt⟩)
          have hb : ¬ G.Adj v u := by
            rintro (hm | ⟨_, hlt'⟩ | hmem)
            · omega
            · omega
            · have := (hO0_sub v u hmem).2; omega
          simp [ha, hb, h1]
      · have h0 : S.mult u v = 0 := by omega
        have ha : ¬ G.Adj u v := by
          rintro (hm | ⟨hm, _⟩ | hmem)
          · omega
          · omega
          · have := (hO0_sub u v hmem).1; omega
        have hb : ¬ G.Adj v u := by
          rintro (hm | ⟨hm, _⟩ | hmem)
          · omega
          · omega
          · have := (hO0_sub v u hmem).1; omega
        simp [ha, hb, h0]
  have hG_indeg : inDeg G = d := by
    funext u
    have hO0_in : arcInDeg (orientEvenEdges E0) u =
        (univ.filter fun v : Fin n => (v, u) ∈ orientEvenEdges E0).card := by
      rw [arcInDeg_eq_card_filter]
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro e₁ he₁ e₂ he₂ h
        simp only [mem_filter] at he₁ he₂
        exact Prod.ext h (he₁.2.trans he₂.2.symm)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        exact ⟨(v, u), by simp [hv], rfl⟩
    have hO0_out : arcOutDeg (orientEvenEdges E0) u =
        (univ.filter fun v : Fin n => (u, v) ∈ orientEvenEdges E0).card := by
      rw [arcOutDeg_eq_card_filter]
      refine card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro e₁ he₁ e₂ he₂ h
        simp only [mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) h
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        exact ⟨(u, v), by simp [hv], rfl⟩
    have hO0_sub : ∀ a b, (a, b) ∈ orientEvenEdges E0 →
        S.mult a b = 1 ∧ f (origV a) (origV b) = f (origV b) (origV a) := by
      intro a b hab
      have hmem : (a, b) ∈ E0 := by rw [← hO0_union]; exact mem_union_left _ hab
      simpa [E0] using hmem
    have hout_minus_in : (outDeg G u : ℤ) - (inDeg G u : ℤ) = demand S d u := by
      have hbal_O0 :
          (∑ v : Fin n, ((if (u, v) ∈ orientEvenEdges E0 then (1 : ℤ) else 0) -
            (if (v, u) ∈ orientEvenEdges E0 then 1 else 0))) = 0 := by
        have h0 : (arcOutDeg (orientEvenEdges E0) u : ℤ) -
            (arcInDeg (orientEvenEdges E0) u : ℤ) = 0 := by
          have := isBalancedArcSet_iff.mp hO0_bal u; omega
        rw [hO0_out, hO0_in, card_filter, card_filter] at h0
        push_cast at h0
        rwa [← sum_sub_distrib] at h0
      have hpt : ∀ v : Fin n,
          ((if G.Adj u v then (1 : ℤ) else 0) - (if G.Adj v u then 1 else 0)) =
          ((f (origV u) (origV v) : ℤ) - (f (origV v) (origV u) : ℤ)) +
          ((if (u, v) ∈ orientEvenEdges E0 then (1 : ℤ) else 0) -
            (if (v, u) ∈ orientEvenEdges E0 then 1 else 0)) := by
        intro v
        have h1 := hflow_le1 u v
        have h2 := hflow_le1 v u
        have hsym := S.symm u v
        rw [← hsym] at h2
        by_cases hm2 : S.mult u v = 2
        · have ha : G.Adj u v := .inl hm2
          have hb : G.Adj v u := .inl (by omega)
          have hf1 : f (origV u) (origV v) = 0 := by simpa [hm2] using h1
          have hf2 : f (origV v) (origV u) = 0 := by simpa [hm2] using h2
          have ho1 : (u, v) ∉ orientEvenEdges E0 := fun h => by
            have := (hO0_sub u v h).1; omega
          have ho2 : (v, u) ∉ orientEvenEdges E0 := fun h => by
            have := (hO0_sub v u h).1; omega
          simp [ha, hb, hf1, hf2, ho1, ho2]
        · by_cases hm1 : S.mult u v = 1
          · simp only [hm1, ↓reduceIte] at h1 h2
            have ha01 : f (origV u) (origV v) = 0 ∨ f (origV u) (origV v) = 1 := by omega
            have hb01 : f (origV v) (origV u) = 0 ∨ f (origV v) (origV u) = 1 := by omega
            rcases ha01 with ha01 | ha01 <;> rcases hb01 with hb01 | hb01
            · have ho_adj_uv : G.Adj u v ↔ (u, v) ∈ orientEvenEdges E0 := by
                simp only [G, orientFromFlow, hm1, ha01, hb01, lt_self_iff_false,
                  and_false, false_or, show (1 : ℕ) ≠ 2 by decide]
                exact Iff.rfl
              have ho_adj_vu : G.Adj v u ↔ (v, u) ∈ orientEvenEdges E0 := by
                simp only [G, orientFromFlow, ← hsym, hm1, ha01, hb01, lt_self_iff_false,
                  and_false, false_or, show (1 : ℕ) ≠ 2 by decide]
                exact Iff.rfl
              simp [ha01, hb01, ho_adj_uv, ho_adj_vu]
            · have ho1 : (u, v) ∉ orientEvenEdges E0 := fun h => by
                have := (hO0_sub u v h).2; omega
              have ho2 : (v, u) ∉ orientEvenEdges E0 := fun h => by
                have := (hO0_sub v u h).2; omega
              have ha : ¬ G.Adj u v := by
                rintro (hm | ⟨_, hlt⟩ | hmem)
                · omega
                · omega
                · exact ho1 hmem
              have hb : G.Adj v u := .inr (.inl ⟨by omega, by omega⟩)
              simp [ha, hb, ha01, hb01, ho1, ho2]
            · have ho1 : (u, v) ∉ orientEvenEdges E0 := fun h => by
                have := (hO0_sub u v h).2; omega
              have ho2 : (v, u) ∉ orientEvenEdges E0 := fun h => by
                have := (hO0_sub v u h).2; omega
              have ha : G.Adj u v := .inr (.inl ⟨hm1, by omega⟩)
              have hb : ¬ G.Adj v u := by
                rintro (hm | ⟨_, hlt⟩ | hmem)
                · omega
                · omega
                · exact ho2 hmem
              simp [ha, hb, ha01, hb01, ho1, ho2]
            · have ho_adj_uv : G.Adj u v ↔ (u, v) ∈ orientEvenEdges E0 := by
                simp only [G, orientFromFlow, hm1, ha01, hb01, lt_self_iff_false,
                  and_false, false_or, show (1 : ℕ) ≠ 2 by decide]
                exact Iff.rfl
              have ho_adj_vu : G.Adj v u ↔ (v, u) ∈ orientEvenEdges E0 := by
                simp only [G, orientFromFlow, ← hsym, hm1, ha01, hb01, lt_self_iff_false,
                  and_false, false_or, show (1 : ℕ) ≠ 2 by decide]
                exact Iff.rfl
              simp [ha01, hb01, ho_adj_uv, ho_adj_vu]
          · have hm0 : S.mult u v = 0 := by have := S.le_two u v; omega
            have hf1 : f (origV u) (origV v) = 0 := by simpa [hm0] using h1
            have hf2 : f (origV v) (origV u) = 0 := by simpa [hm0] using h2
            have ho1 : (u, v) ∉ orientEvenEdges E0 := fun h => by
              have := (hO0_sub u v h).1; omega
            have ho2 : (v, u) ∉ orientEvenEdges E0 := fun h => by
              have := (hO0_sub v u h).1; omega
            have ha : ¬ G.Adj u v := by
              rintro (hm | ⟨hm, _⟩ | hmem)
              · omega
              · omega
              · exact ho1 hmem
            have hb : ¬ G.Adj v u := by
              rintro (hm | ⟨hm, _⟩ | hmem)
              · omega
              · omega
              · exact ho2 hmem
            simp [ha, hb, hf1, hf2, ho1, ho2]
      rw [outDeg_eq_sum, inDeg_eq_sum]
      push_cast
      rw [← sum_sub_distrib]
      calc ∑ v : Fin n, ((if G.Adj u v then (1 : ℤ) else 0) - (if G.Adj v u then 1 else 0))
          = ∑ v : Fin n, (((f (origV u) (origV v) : ℤ) - (f (origV v) (origV u) : ℤ)) +
              ((if (u, v) ∈ orientEvenEdges E0 then (1 : ℤ) else 0) -
                (if (v, u) ∈ orientEvenEdges E0 then 1 else 0))) :=
            sum_congr rfl fun v _ => hpt v
        _ = (∑ v : Fin n, ((f (origV u) (origV v) : ℤ) - (f (origV v) (origV u) : ℤ))) +
              (∑ v : Fin n, ((if (u, v) ∈ orientEvenEdges E0 then (1 : ℤ) else 0) -
                (if (v, u) ∈ orientEvenEdges E0 then 1 else 0))) :=
            sum_add_distrib
        _ = demand S d u := by rw [hcons_u u, hbal_O0, add_zero]
    have hsum_deg := inDeg_add_outDeg_eq_skeleton_deg G hG_loop u
    rw [hG_skel] at hsum_deg
    rw [demand] at hout_minus_in
    omega
  exact ⟨hG_loop, hG_skel, hG_indeg⟩

end DemandNetwork

section ReconstructAlgorithms

/-- Parametric black-box reduction for **Lemma 3.1(2)** (`lem:main`): given any `(s,t)`-max-flow
solver `flowSolver` on `(n + 2)`-vertex networks, builds `demandNetwork S d` (with at most
`2 * S.edgeCount + n` positive-capacity arcs), runs `flowSolver` once, and orients the residual
even-degree subgraph via `orientFromFlow`. -/
def reconstructDigraphWith {n : ℕ}
    (flowSolver : (N : Network (Fin (n + 2))) → N.Flow)
    (S : Skeleton (Fin n)) (d : Fin n → ℕ) : Option (Digraph (Fin n)) :=
  if totalPosDemand S d = totalNegDemand S d then
    let f := flowSolver (demandNetwork S d)
    if f.value = (totalPosDemand S d : ℤ) then
      some (orientFromFlow S d f)
    else none
  else none

/-- Soundness of `reconstructDigraphWith` for any feasible flow solver. -/
theorem reconstructDigraphWith_mem_equivClass {n : ℕ}
    {flowSolver : (N : Network (Fin (n + 2))) → N.Flow}
    {S : Skeleton (Fin n)} {d : Fin n → ℕ} {G : Digraph (Fin n)}
    (h : reconstructDigraphWith flowSolver S d = some G) :
    G ∈ EquivClass S d := by
  simp only [reconstructDigraphWith] at h
  split_ifs at h with hbal hsat
  · have hEq : orientFromFlow S d (flowSolver (demandNetwork S d)) = G := Option.some.inj h
    rw [← hEq]
    exact orientFromFlow_mem_equivClass hbal _ hsat

/-- Completeness and soundness of `reconstructDigraphWith` (**Lemma 3.1(2)** black-box form):
for *any* exact max-flow solver on `demandNetwork S d` (a network with `n + 2` vertices and at most
`2 * S.edgeCount + n` positive-capacity arcs), `reconstructDigraphWith flowSolver S d` returns
`some G ∈ EquivClass S d` iff `EquivClass S d` is nonempty. -/
theorem reconstructDigraphWith_isSome_iff {n : ℕ}
    (flowSolver : (N : Network (Fin (n + 2))) → N.Flow)
    (S : Skeleton (Fin n)) (d : Fin n → ℕ)
    (hmax : (flowSolver (demandNetwork S d)).IsMaxFlow) :
    (reconstructDigraphWith flowSolver S d).isSome ↔ (EquivClass S d).Nonempty := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨G, hG⟩
    exact ⟨G, reconstructDigraphWith_mem_equivClass hG⟩
  · rintro ⟨G, hG⟩
    obtain ⟨hbal, f, hf⟩ := exists_saturated_flow_of_mem_equivClass hG
    have hge : (totalPosDemand S d : ℤ) ≤ (flowSolver (demandNetwork S d)).value := by
      rw [← hf]
      exact hmax f
    have hle := demandNetwork_flow_value_le (flowSolver (demandNetwork S d))
    have heq : (flowSolver (demandNetwork S d)).value = (totalPosDemand S d : ℤ) :=
      le_antisymm hle hge
    simp [reconstructDigraphWith, hbal, heq]

/-- The source and sink of `demandNetwork S d` are always distinct (`srcV n ≠ snkV n`). -/
theorem demandNetwork_s_ne_t {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    (demandNetwork S d).s ≠ (demandNetwork S d).t := by
  have hs : (demandNetwork S d).s = srcV n := rfl
  have ht : (demandNetwork S d).t = snkV n := rfl
  rw [hs, ht]
  exact srcV_ne_snkV n

/-- Executable deterministic polynomial-time algorithm for **Lemma 3.1(2)** (`lem:main`):
given a skeleton `S` on `Fin n` and a target indegree sequence `d : Fin n → ℕ`, runs
`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` on `demandNetwork S d` and returns
`some G` with `G ∈ EquivClass S d` if `EquivClass S d` is nonempty, or `none` otherwise. -/
def reconstructDigraph {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    Option (Digraph (Fin n)) :=
  reconstructDigraphWith (fun N => (edmondsKarpDense N).flow) S d

theorem reconstructDigraph_eq_with {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    reconstructDigraph S d = reconstructDigraphWith (fun N => (edmondsKarpDense N).flow) S d := by
  unfold reconstructDigraph
  exact Eq.refl (reconstructDigraphWith (fun N => (edmondsKarpDense N).flow) S d)

/-- Soundness of `reconstructDigraph` (**Lemma 3.1(2)**): whenever it outputs `some G`,
`G` belongs to `EquivClass S d`. -/
theorem reconstructDigraph_mem_equivClass {n : ℕ} {S : Skeleton (Fin n)} {d : Fin n → ℕ}
    {G : Digraph (Fin n)} (h : reconstructDigraph S d = some G) :
    G ∈ EquivClass S d :=
  reconstructDigraphWith_mem_equivClass h

/-- Completeness and soundness of `reconstructDigraph` (**Lemma 3.1(2)**):
`reconstructDigraph S d` returns `some G` iff `EquivClass S d` is nonempty. -/
theorem reconstructDigraph_isSome_iff {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    (reconstructDigraph S d).isSome ↔ (EquivClass S d).Nonempty :=
  reconstructDigraphWith_isSome_iff _ S d
    (edmondsKarpDense_correct (N := demandNetwork S d) (srcV_ne_snkV n)).1

/-- Polynomial augmentation-count bound for `reconstructDigraph` via `edmondsKarpDense`:
at most `(n + 2) * (2 * S.edgeCount + n)` shortest-path augmentations. -/
theorem reconstructDigraph_augmentations_le {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) :
    (edmondsKarpDense (demandNetwork S d)).augmentations ≤ (n + 2) * (2 * S.edgeCount + n) := by
  have h1 := (edmondsKarpDense_correct (N := demandNetwork S d) (srcV_ne_snkV n)).2.2.2.2.2
  have h2 := demandNetwork_posArcs_card_le S d
  exact h1.trans (Nat.mul_le_mul_left (n + 2) h2)

/-- Executable tournament reconstruction from a score sequence `d : Fin n → ℕ`
(specialization of Lemma 3.1(2) to `completeSkeleton (Fin n)`). -/
def reconstructTournament {n : ℕ} (d : Fin n → ℕ) : Option (Digraph (Fin n)) :=
  reconstructDigraph (completeSkeleton (Fin n)) d

/-- Soundness and completeness of `reconstructTournament` (**Theorem 1.1** algorithmic half):
returns a tournament with indegree sequence `d` iff one exists. -/
theorem reconstructTournament_mem {n : ℕ} {d : Fin n → ℕ} {T : Digraph (Fin n)}
    [DecidableRel T.Adj] (h : reconstructTournament d = some T) :
    IsTournament T ∧ inDeg T = d := by
  have hmem := reconstructDigraph_mem_equivClass h
  have ⟨hloop, hskel, hind⟩ := (mem_equivClass_iff (completeSkeleton (Fin n)) d T).mp hmem
  exact ⟨(isTournament_iff_skeleton_eq_complete T).mpr ⟨hloop, hskel⟩, hind⟩

theorem reconstructTournament_of_tournament {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) :
    ∃ (T' : Digraph (Fin n)) (_ : DecidableRel T'.Adj),
      reconstructTournament (inDeg T) = some T' ∧ IsTournament T' ∧ inDeg T' = inDeg T := by
  have hskel := ((isTournament_iff_skeleton_eq_complete T).mp hT).2
  have hne : (EquivClass (completeSkeleton (Fin n)) (inDeg T)).Nonempty :=
    ⟨T, (mem_equivClass_iff _ _ T).mpr ⟨hT.loopless, hskel, rfl⟩⟩
  have hsome := (reconstructDigraph_isSome_iff (completeSkeleton (Fin n)) (inDeg T)).mpr hne
  rcases Option.isSome_iff_exists.mp hsome with ⟨T', hT'⟩
  classical
  have ⟨ht', hind'⟩ := reconstructTournament_mem hT'
  exact ⟨T', inferInstance, hT', ht', hind'⟩

/-- **Theorem 1.2** (`thm:gendig-comb`, parametric black-box max-flow form): given *any* exact
`(s,t)`-max-flow solver `flowSolver` on `demandNetwork (skeleton G) (inDeg G)` (which has
`n + 2` vertices and at most `2 * edgeCount G + n` positive-capacity arcs), any
cycle-reversal-invariant digraph problem `P` on `Fin n` is computed from `(skeleton G, inDeg G)`
by running `reconstructDigraphWith flowSolver` once and evaluating `P` on the reconstructed
representative. -/
theorem solve_from_skel_inDeg_with {n : ℕ} {β : Type*}
    (flowSolver : (N : Network (Fin (n + 2))) → N.Flow)
    {P : Digraph (Fin n) → β} (hP : IsCycleReversalInvariant P)
    {G : Digraph (Fin n)} [DecidableRel G.Adj] (hG : IsLoopless G)
    (hmax : (flowSolver (demandNetwork (skeleton G) (inDeg G))).IsMaxFlow) :
    ∃ G' : Digraph (Fin n),
      reconstructDigraphWith flowSolver (skeleton G) (inDeg G) = some G' ∧ P G' = P G := by
  classical
  have hne : (EquivClass (skeleton G) (inDeg G)).Nonempty :=
    ⟨G, (mem_equivClass_iff _ _ G).mpr ⟨hG, rfl, rfl⟩⟩
  have hsome :=
    (reconstructDigraphWith_isSome_iff flowSolver (skeleton G) (inDeg G) hmax).mpr hne
  rcases Option.isSome_iff_exists.mp hsome with ⟨G', hG'⟩
  have hmem := (mem_equivClass_iff _ _ G').mp (reconstructDigraphWith_mem_equivClass hG')
  have hequiv : SkelIndegEquiv G' G := ⟨hmem.1, hG, hmem.2.1, hmem.2.2⟩
  have hcrev : CycleReversible G' G := (skelIndegEquiv_iff_cycleReversible hmem.1).mp hequiv
  have hclosed : ∀ ⦃H₁ H₂ : Digraph (Fin n)⦄, IsLoopless H₁ → ReversesCycle H₁ H₂ → IsLoopless H₂ :=
    fun _ _ h1 hr => (reversesCycle_skelIndegEquiv h1 hr).loopless₂
  exact ⟨G', hG', hP.of_cycleReversible hclosed hmem.1 hcrev⟩

/-- **Theorem 1.2** (`thm:gendig-comb`, combined characterization and constructive solver):
any cycle-reversal-invariant digraph problem `P` on `Fin n` is computed from `(skeleton G, inDeg G)`
by running `reconstructDigraph` and evaluating `P` on the reconstructed representative. -/
theorem solve_from_skel_inDeg {n : ℕ} {β : Type*} {P : Digraph (Fin n) → β}
    (hP : IsCycleReversalInvariant P) {G : Digraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsLoopless G) :
    ∃ G' : Digraph (Fin n),
      reconstructDigraph (skeleton G) (inDeg G) = some G' ∧ P G' = P G := by
  rw [reconstructDigraph_eq_with]
  exact solve_from_skel_inDeg_with (fun N => (edmondsKarpDense N).flow) hP hG
    (edmondsKarpDense_correct (N := demandNetwork (skeleton G) (inDeg G)) (srcV_ne_snkV n)).1

/-- **Theorem 1.1** (`thm:tour-comb`, parametric black-box max-flow form): given *any* exact
`(s,t)`-max-flow solver `flowSolver` on `demandNetwork (completeSkeleton (Fin n)) (inDeg T)`,
any cycle-reversal-invariant tournament problem `P` on `Fin n` is computed from `inDeg T` alone
by running `reconstructDigraphWith flowSolver (completeSkeleton (Fin n)) (inDeg T)` once and
evaluating `P` on the reconstructed tournament. -/
theorem solve_from_tournament_inDeg_with {n : ℕ} {β : Type*}
    (flowSolver : (N : Network (Fin (n + 2))) → N.Flow)
    {P : Digraph (Fin n) → β} (hP : IsCycleReversalInvariantOn {T | IsTournament T} P)
    {T : Digraph (Fin n)} [DecidableRel T.Adj] (hT : IsTournament T)
    (hmax : (flowSolver (demandNetwork (completeSkeleton (Fin n)) (inDeg T))).IsMaxFlow) :
    ∃ T' : Digraph (Fin n),
      reconstructDigraphWith flowSolver (completeSkeleton (Fin n)) (inDeg T) = some T' ∧
        P T' = P T := by
  classical
  have hskel := ((isTournament_iff_skeleton_eq_complete T).mp hT).2
  have hne : (EquivClass (completeSkeleton (Fin n)) (inDeg T)).Nonempty :=
    ⟨T, (mem_equivClass_iff _ _ T).mpr ⟨hT.loopless, hskel, rfl⟩⟩
  have hsome := (reconstructDigraphWith_isSome_iff flowSolver
    (completeSkeleton (Fin n)) (inDeg T) hmax).mpr hne
  rcases Option.isSome_iff_exists.mp hsome with ⟨T', hT'⟩
  have hmem := (mem_equivClass_iff _ _ T').mp (reconstructDigraphWith_mem_equivClass hT')
  have hT'tour : IsTournament T' :=
    (isTournament_iff_skeleton_eq_complete T').mpr ⟨hmem.1, hmem.2.1⟩
  have hcrev : CycleReversible T' T :=
    (tournament_inDeg_eq_iff_cycleReversible hT'tour hT).mp hmem.2.2
  have hclosed :
      ∀ ⦃H₁ H₂ : Digraph (Fin n)⦄, IsTournament H₁ → ReversesCycle H₁ H₂ → IsTournament H₂ := by
    intro H₁ H₂ h1 hr
    have heq := reversesCycle_skelIndegEquiv h1.loopless hr
    have hs1 := ((isTournament_iff_skeleton_eq_complete H₁).mp h1).2
    exact (isTournament_iff_skeleton_eq_complete H₂).mpr
      ⟨heq.loopless₂, heq.skeleton_eq.symm.trans hs1⟩
  exact ⟨T', hT', hP.of_cycleReversible hclosed hT'tour hcrev⟩

/-- **Theorem 1.1** (`thm:tour-comb`, combined characterization and constructive solver):
any cycle-reversal-invariant tournament problem `P` on `Fin n` is computed from `inDeg T` alone
by running `reconstructTournament` and evaluating `P` on the reconstructed representative. -/
theorem solve_from_tournament_inDeg {n : ℕ} {β : Type*} {P : Digraph (Fin n) → β}
    (hP : IsCycleReversalInvariantOn {T | IsTournament T} P)
    {T : Digraph (Fin n)} [DecidableRel T.Adj] (hT : IsTournament T) :
    ∃ T' : Digraph (Fin n),
      reconstructTournament (inDeg T) = some T' ∧ P T' = P T := by
  rw [reconstructTournament, reconstructDigraph_eq_with]
  exact solve_from_tournament_inDeg_with (fun N => (edmondsKarpDense N).flow) hP hT
    (edmondsKarpDense_correct
      (N := demandNetwork (completeSkeleton (Fin n)) (inDeg T)) (srcV_ne_snkV n)).1

/-- Uniform Word-RAM polynomial-time execution of the `(s,t)`-max-flow subroutine on
`demandNetwork S d`: there exists one flat `Basis.exact` Word-RAM program running in
`≤ C * (n + 3) ^ 5` steps that computes a maximum flow `f` on `demandNetwork S d` at every
fitting word width `w` (`B = max 1 (max (2 * S.edgeCount) (2 * ∑ u, d u))`). -/
theorem demandNetwork_wordRAM_maxFlow :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Cslib.WordRAM.Program .exact R,
      ∀ {n : ℕ} (S : Skeleton (Fin n)) (d : Fin n → ℕ) (w : ℕ),
        let B := max 1 (max (2 * S.edgeCount) (2 * ∑ u : Fin n, d u))
        Cslib.WordRAM.Fits w (Cslib.Algorithms.WordRAM.EdmondsKarp.ekWorkspace (n + 2)) →
        Cslib.WordRAM.Fits w (Cslib.Algorithms.WordRAM.EdmondsKarp.ekBound (n + 2) B) →
        ∃ (y : Cslib.WordRAM.Data R) (steps res : ℕ) (f : (demandNetwork S d).Flow),
          Cslib.WordRAM.Runs w prog
            (Cslib.WordRAM.State.init
              (Cslib.Algorithms.WordRAM.EdmondsKarp.encodeFlowInput (demandNetwork S d)))
            ⟨pc, y⟩ steps ∧
          Cslib.WordRAM.step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 3) ^ 5 ∧
          (∀ u v : Fin (n + 2),
            y.mem (Cslib.Algorithms.WordRAM.EdmondsKarp.ekFlowAddr (n + 2) u.1 v.1) = f u v) ∧
          f.IsMaxFlow := by
  obtain ⟨R, C, pc, hC, prog, hprog⟩ :=
    Cslib.Algorithms.WordRAM.EdmondsKarp.exists_edmondsKarp_program
  refine ⟨R, C, pc, hC, prog, fun {n} S d w hw1 hw2 => ?_⟩
  let B := max 1 (max (2 * S.edgeCount) (2 * ∑ u : Fin n, d u))
  have hcap : ∀ x y : Fin (n + 2), (demandNetwork S d).cap x y ≤ B := by
    intro x y
    have hdeg_le : ∀ u : Fin n, S.deg u ≤ 2 * S.edgeCount := fun u =>
      (Finset.single_le_sum (fun v _ => Nat.zero_le (S.deg v))
        (Finset.mem_univ u)).trans_eq S.two_mul_edgeCount.symm
    have hdu_le : ∀ u : Fin n, d u ≤ ∑ v : Fin n, d v := fun u =>
      Finset.single_le_sum (fun v _ => Nat.zero_le (d v)) (Finset.mem_univ u)
    have hpos : ∀ u : Fin n, posDemand S d u ≤ B := fun u => by
      have h := hdeg_le u; simp only [posDemand, demand, B]; omega
    have hneg : ∀ u : Fin n, negDemand S d u ≤ B := fun u => by
      have h := hdu_le u; simp only [negDemand, demand, B]; omega
    dsimp only [demandNetwork]; split_ifs
    { exact le_max_left _ _ }; { exact Nat.zero_le _ }; { exact hneg _ }
    { exact Nat.zero_le _ }; { exact hpos _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }
  obtain ⟨y, steps, res, f, hruns, hhalt, hsteps, hmem, hfmax, _⟩ :=
    hprog (demandNetwork S d) B w (demandNetwork_s_ne_t S d) hcap hw1 hw2
  exact ⟨y, steps, res, f, hruns, hhalt, by simpa [Nat.add_assoc] using hsteps, hmem, hfmax⟩

end ReconstructAlgorithms

attribute [nolint defsWithUnderscore] demand demandNetwork firstEdge firstNeighbor
  instDecidableRelOrientFromFlow negDemand orientEvenEdges orientEvenLoop orientFromFlow origV
  posDemand reconstructDigraph reconstructDigraphWith reconstructTournament removeUndirEdge snkV
  srcV totalNegDemand totalPosDemand traceTrail

end Papers.arxiv_2607_15260
