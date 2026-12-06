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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Batteries.Tactic.Lint
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Digraph Skeletons, Score Sequences, Cuts, and Cycle Reversals

This module sets up the foundational combinatorial objects from Section 2 (`sec:prelims`) and
Section 3 of Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`).

## Main definitions

* `Papers.arxiv_2607_15260.IsLoopless`: a `Digraph V` without self-loops.
* `Papers.arxiv_2607_15260.Skeleton`: a loopless undirected multigraph with edge multiplicities
  in `{0, 1, 2}` (modeling the underlying undirected skeleton `S` of a simple digraph).
* `Papers.arxiv_2607_15260.skeleton`, `completeSkeleton`, `inDeg`, `outDeg`, `edgeCount`:
  skeleton, indegree sequence, outdegree sequence, and arc count of a finite digraph.
* `Papers.arxiv_2607_15260.EquivClass`, `SkelIndegEquiv`: the equivalence class `G[S, d]` and
  equivalence relation `G₁ ~ G₂` of loopless digraphs sharing skeleton and indegree sequence.
* `Papers.arxiv_2607_15260.IsTournament`, `IsKCloseToTournament`: tournaments and digraphs
  `k`-close to a tournament.
* `Papers.arxiv_2607_15260.inCut`, `outCut`, `cutProfile`: directed incoming/outgoing cut sizes
  and cut profile.
* `Papers.arxiv_2607_15260.IsDirectedCycle`, `ReversesCycle`, `CycleReversible`,
  `ReversesDisjointCycles`, `IsCycleReversalInvariant`: directed cycles, valid single/sequential
  and simultaneous edge-disjoint cycle reversals, and cycle-reversal invariance.

## Main results

* `Papers.arxiv_2607_15260.inCut_eq_outCut_compl`, `inCut_singleton`, `outCut_add_inCut`,
  `outCut_sub_inCut`: fundamental cut identities (Equations (6)–(7) of `main.tex`).
* `Papers.arxiv_2607_15260.isTournament_iff_skeleton_eq_complete`: tournaments are precisely
  loopless digraphs whose skeleton is the complete simple graph.
-/

public section

namespace Papers.arxiv_2607_15260

open Finset

section BasicDigraph

variable {V : Type*}

/-- A digraph is loopless if it has no self-loops. -/
def IsLoopless (G : Digraph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

theorem isLoopless_iff {G : Digraph V} : IsLoopless G ↔ ∀ v : V, ¬ G.Adj v v :=
  Iff.rfl

theorem IsLoopless.irrefl {G : Digraph V} (h : IsLoopless G) (v : V) : ¬ G.Adj v v :=
  h v

/-- A loopless undirected multigraph with edge multiplicities in `{0, 1, 2}`, representing the
underlying skeleton of a simple loopless digraph (where parallel edges correspond to directed
`2`-cycles). -/
@[ext]
structure Skeleton (V : Type*) where
  /-- Number of undirected edges between `u` and `v`. -/
  mult : V → V → ℕ
  /-- Symmetry of undirected edge multiplicity. -/
  symm : ∀ u v, mult u v = mult v u
  /-- Absence of self-loops. -/
  loopless : ∀ v, mult v v = 0
  /-- At most two parallel edges between any pair of vertices. -/
  le_two : ∀ u v, mult u v ≤ 2

/-- The complete simple skeleton on `V` (multiplicity `1` between every distinct pair). -/
def completeSkeleton (V : Type*) [DecidableEq V] : Skeleton V where
  mult u v := if u = v then 0 else 1
  symm u v := by by_cases h : u = v <;> simp [h, eq_comm]
  loopless v := by simp
  le_two u v := by split_ifs <;> omega

@[simp]
theorem completeSkeleton_mult [DecidableEq V] (u v : V) :
    (completeSkeleton V).mult u v = if u = v then 0 else 1 := by rfl

/-- Convert a Mathlib `SimpleGraph V` into a `Skeleton V` with multiplicities in `{0, 1}`. -/
def skeletonOfSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] : Skeleton V where
  mult u v := if H.Adj u v then 1 else 0
  symm u v := by simp [H.adj_comm]
  loopless v := by simp
  le_two u v := by split_ifs <;> omega

@[simp]
theorem skeletonOfSimpleGraph_mult (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (skeletonOfSimpleGraph H).mult u v = if H.Adj u v then 1 else 0 := by rfl

/-- A skeleton is simple if it has no parallel edges (`mult u v ≤ 1` for all `u, v`). -/
def Skeleton.IsSimple (S : Skeleton V) : Prop :=
  ∀ u v, S.mult u v ≤ 1

/-- The underlying simple graph of a skeleton (forgetting multiplicities above `1`). -/
def Skeleton.toSimpleGraph (S : Skeleton V) : SimpleGraph V where
  Adj u v := 0 < S.mult u v
  symm := ⟨fun u v h => by rwa [S.symm]⟩
  loopless := ⟨fun v => by simp [S.loopless]⟩

/-- The simple-edge subgraph of a skeleton consisting of pairs of multiplicity `1`. -/
def Skeleton.simplePart (S : Skeleton V) : SimpleGraph V where
  Adj u v := S.mult u v = 1
  symm := ⟨fun u v h => by rwa [S.symm]⟩
  loopless := ⟨fun v => by simp [S.loopless]⟩

/-- The underlying skeleton of a loopless digraph `G`: multiplicity `2` for directed `2`-cycles,
`1` for asymmetric arcs, and `0` for non-edges. -/
def skeleton [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] : Skeleton V where
  mult u v :=
    if u = v then 0 else (if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h, add_comm]
  loopless v := by simp
  le_two u v := by split_ifs <;> omega

@[simp]
theorem skeleton_mult_of_ne [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    (skeleton G).mult u v = (if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0) := by
  simp [skeleton, huv]

theorem skeleton_mult_of_isLoopless [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsLoopless G) (u v : V) :
    (skeleton G).mult u v = (if G.Adj u v then 1 else 0) + (if G.Adj v u then 1 else 0) := by
  by_cases huv : u = v
  · subst huv
    simp [skeleton, hG u]
  · simp [skeleton, huv]

/-- A loopless digraph is a tournament if every pair of distinct vertices is joined by exactly
one directed arc. -/
structure IsTournament (G : Digraph V) : Prop where
  /-- Absence of self-loops. -/
  loopless : IsLoopless G
  /-- Every distinct pair of vertices has exactly one directed arc between them. -/
  complete : ∀ u v : V, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

theorem IsTournament.asymm {G : Digraph V} (hT : IsTournament G) {u v : V}
    (h1 : G.Adj u v) (h2 : G.Adj v u) : False := by
  by_cases huv : u = v
  · subst huv; exact hT.loopless u h1
  · exact (hT.complete u v huv).mp h1 h2

theorem isTournament_iff_skeleton_eq_complete [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    IsTournament G ↔ IsLoopless G ∧ skeleton G = completeSkeleton V := by
  constructor
  · rintro ⟨hloop, htour⟩
    refine ⟨hloop, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [skeleton, completeSkeleton]
    · rw [skeleton_mult_of_ne G huv]
      simp only [completeSkeleton, huv, ↓reduceIte]
      have h := htour u v huv
      by_cases h1 : G.Adj u v
      · have h2 : ¬ G.Adj v u := h.mp h1
        simp [h1, h2]
      · have h2 : G.Adj v u := by tauto
        simp [h1, h2]
  · rintro ⟨hloop, hskel⟩
    refine ⟨hloop, fun u v huv => ?_⟩
    have h := congrArg (fun S => S.mult u v) hskel
    rw [skeleton_mult_of_ne G huv] at h
    simp only [completeSkeleton, huv, ↓reduceIte] at h
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v u <;> simp_all

end BasicDigraph

section SkeletonFinite

variable {V : Type*} [Fintype V]

/-- Degree of vertex `v` in a skeleton `S` (counting parallel edges with multiplicity). -/
def Skeleton.deg (S : Skeleton V) (v : V) : ℕ :=
  ∑ u : V, S.mult v u

theorem Skeleton.deg_eq_sum (S : Skeleton V) (v : V) :
    S.deg v = ∑ u : V, S.mult v u := by rfl

/-- Number of multiplicity-`2` neighbors of `v` in a skeleton `S`. -/
def Skeleton.doubleDeg (S : Skeleton V) (v : V) : ℕ :=
  (univ.filter fun u : V => S.mult v u = 2).card

/-- Number of multiplicity-`1` neighbors of `v` in a skeleton `S`. -/
def Skeleton.simpleDeg (S : Skeleton V) (v : V) : ℕ :=
  (univ.filter fun u : V => S.mult v u = 1).card

theorem Skeleton.simpleDeg_eq_card_filter (S : Skeleton V) (v : V) :
    S.simpleDeg v = (univ.filter fun u : V => S.mult v u = 1).card := by rfl

theorem Skeleton.deg_eq_simpleDeg_add_two_mul_doubleDeg (S : Skeleton V) (v : V) :
    S.deg v = S.simpleDeg v + 2 * S.doubleDeg v := by
  have hpart :
      ∑ u : V, S.mult v u =
        ∑ u : V, ((if S.mult v u = 1 then 1 else 0) + 2 * (if S.mult v u = 2 then 1 else 0)) := by
    refine sum_congr rfl fun u _ => ?_
    have hle := S.le_two v u
    interval_cases (S.mult v u) <;> simp
  rw [Skeleton.deg, hpart, sum_add_distrib, ← mul_sum]
  simp [Skeleton.simpleDeg, Skeleton.doubleDeg]

/-- Number of edges (with multiplicity) in a skeleton `S`. -/
def Skeleton.edgeCount (S : Skeleton V) : ℕ :=
  (∑ v : V, S.deg v) / 2

theorem Skeleton.two_mul_edgeCount (S : Skeleton V) :
    2 * S.edgeCount = ∑ v : V, S.deg v := by
  classical
  have heven : Even (∑ v : V, S.deg v) := by
    have hpair : ∑ v : V, S.deg v = ∑ p : V × V, S.mult p.1 p.2 := by
      simp only [Skeleton.deg, Fintype.sum_prod_type]
    rw [hpair]
    have h1 : ∑ p : V × V, S.mult p.1 p.2 =
        ∑ p ∈ univ.filter (fun p : V × V => p.1 ≠ p.2), S.mult p.1 p.2 := by
      rw [← sum_filter_add_sum_filter_not univ (fun p : V × V => p.1 ≠ p.2)]
      have hzero : ∑ p ∈ univ.filter (fun p : V × V => ¬ p.1 ≠ p.2), S.mult p.1 p.2 = 0 := by
        refine sum_eq_zero fun p hp => ?_
        simp only [mem_filter, mem_univ, true_and, not_not] at hp
        rw [hp, S.loopless]
      omega
    rw [h1]
    let f := Fintype.equivFin V
    have hsplit :
        ∑ p ∈ univ.filter (fun p : V × V => p.1 ≠ p.2), S.mult p.1 p.2 =
          (∑ p ∈ univ.filter (fun p : V × V => f p.1 < f p.2), S.mult p.1 p.2) +
          (∑ p ∈ univ.filter (fun p : V × V => f p.2 < f p.1), S.mult p.1 p.2) := by
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext ⟨a, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro hne
          exact lt_or_gt_of_ne fun h => hne (f.injective h)
        · rintro (h | h) heq
          · subst heq; exact lt_irrefl _ h
          · subst heq; exact lt_irrefl _ h
      · rw [disjoint_left]
        intro p hp1 hp2
        simp only [mem_filter, mem_univ, true_and] at hp1 hp2
        exact lt_asymm hp1 hp2
    have hswap :
        ∑ p ∈ univ.filter (fun p : V × V => f p.2 < f p.1), S.mult p.1 p.2 =
          ∑ p ∈ univ.filter (fun p : V × V => f p.1 < f p.2), S.mult p.1 p.2 := by
      refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simpa [mem_filter] using hp
      · intro p₁ _ p₂ _ h; ext <;> simp_all
      · intro p hp; exact ⟨(p.2, p.1), by simpa [mem_filter] using hp, rfl⟩
      · intro p _; exact S.symm p.1 p.2
    rw [hsplit, hswap]
    exact ⟨_, rfl⟩
  rcases heven with ⟨k, hk⟩
  rw [Skeleton.edgeCount, hk]
  omega

/-- Indegree of vertex `v` in a finite digraph `G`. -/
def inDeg (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (univ.filter fun u : V => G.Adj u v).card

/-- Outdegree of vertex `v` in a finite digraph `G`. -/
def outDeg (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (univ.filter fun u : V => G.Adj v u).card

/-- Total number of directed arcs in a finite digraph `G`. -/
def edgeCount (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  (univ.filter fun e : V × V => G.Adj e.1 e.2).card

theorem inDeg_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDeg G v = (univ.filter fun u : V => G.Adj u v).card := by rfl

theorem outDeg_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDeg G v = (univ.filter fun u : V => G.Adj v u).card := by rfl

theorem inDeg_eq_sum (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDeg G v = ∑ u : V, if G.Adj u v then 1 else 0 := by
  simp [inDeg]

theorem outDeg_eq_sum (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDeg G v = ∑ u : V, if G.Adj v u then 1 else 0 := by
  simp [outDeg]

theorem sum_inDeg_eq_edgeCount (G : Digraph V) [DecidableRel G.Adj] :
    ∑ v : V, inDeg G v = edgeCount G := by
  simp only [inDeg_eq_sum, edgeCount, card_filter, Fintype.sum_prod_type]
  exact sum_comm

theorem sum_outDeg_eq_edgeCount (G : Digraph V) [DecidableRel G.Adj] :
    ∑ v : V, outDeg G v = edgeCount G := by
  simp only [outDeg_eq_sum, edgeCount, card_filter, Fintype.sum_prod_type]

/-- The directed arc set of a finite digraph `G`. -/
def arcFinset (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2

@[simp]
theorem mem_arcFinset {G : Digraph V} [DecidableRel G.Adj] {e : V × V} :
    e ∈ arcFinset G ↔ G.Adj e.1 e.2 := by
  simp [arcFinset]

theorem card_arcFinset (G : Digraph V) [DecidableRel G.Adj] :
    (arcFinset G).card = edgeCount G := by
  simp [arcFinset, edgeCount]

/-- A digraph `G` is `k`-close to a tournament if it can be obtained by deleting at most `k` arcs
from some tournament `T` on the same vertex set. -/
def IsKCloseToTournament (k : ℕ) (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (T : Digraph V) (_ : DecidableRel T.Adj),
    IsTournament T ∧ G ≤ T ∧ edgeCount T - edgeCount G ≤ k

theorem isKCloseToTournament_iff {k : ℕ} {G : Digraph V} [DecidableRel G.Adj] :
    IsKCloseToTournament k G ↔
      ∃ (T : Digraph V) (_ : DecidableRel T.Adj),
        IsTournament T ∧ G ≤ T ∧ edgeCount T - edgeCount G ≤ k :=
  Iff.rfl

theorem isKCloseToTournament_isLoopless {k : ℕ} {G : Digraph V} [DecidableRel G.Adj]
    (hG : IsKCloseToTournament k G) : IsLoopless G := by
  rcases hG with ⟨T, _, hT, hle, _⟩
  exact fun v hv => hT.1 v (hle hv)

end SkeletonFinite

section FiniteDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Undirected cut size of `U` in a skeleton `S` (counting parallel edges with multiplicity). -/
def Skeleton.undirCut (S : Skeleton V) (U : Finset V) : ℕ :=
  ∑ u ∈ U, ∑ v ∈ Uᶜ, S.mult u v

theorem Skeleton.undirCut_eq_sum (S : Skeleton V) (U : Finset V) :
    S.undirCut U = ∑ u ∈ U, ∑ v ∈ Uᶜ, S.mult u v := by rfl

theorem Skeleton.undirCut_compl (S : Skeleton V) (U : Finset V) :
    S.undirCut Uᶜ = S.undirCut U := by
  simp only [Skeleton.undirCut, compl_compl]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => S.symm v u

theorem Skeleton.undirCut_singleton (S : Skeleton V) (v : V) :
    S.undirCut {v} = S.deg v := by
  simp only [Skeleton.undirCut, sum_singleton, Skeleton.deg]
  have h : (∑ u : V, S.mult v u) = S.mult v v + ∑ u ∈ ({v} : Finset V)ᶜ, S.mult v u := by
    rw [← add_sum_erase _ _ (mem_univ v)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    simp [eq_comm]
  rw [S.loopless v, zero_add] at h
  exact h.symm

theorem Skeleton.undirCut_pair (S : Skeleton V) {u v : V} (huv : u ≠ v) :
    S.undirCut {u, v} + 2 * S.mult u v = S.deg u + S.deg v := by
  have hU : S.undirCut {u, v} =
      (∑ w ∈ ({u, v} : Finset V)ᶜ, S.mult u w) + ∑ w ∈ ({u, v} : Finset V)ᶜ, S.mult v w := by
    simp [Skeleton.undirCut, sum_pair huv]
  have hu : S.deg u = S.mult u v + ∑ w ∈ ({u, v} : Finset V)ᶜ, S.mult u w := by
    rw [Skeleton.deg]
    have hsplit : (univ : Finset V) = insert u (insert v ({u, v} : Finset V)ᶜ) := by
      ext w
      by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2]
    rw [hsplit, sum_insert, sum_insert, S.loopless u, zero_add]
    · simp
    · simp [huv]
  have hv : S.deg v = S.mult v u + ∑ w ∈ ({u, v} : Finset V)ᶜ, S.mult v w := by
    rw [Skeleton.deg]
    have hsplit : (univ : Finset V) = insert v (insert u ({u, v} : Finset V)ᶜ) := by
      ext w
      by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2]
    rw [hsplit, sum_insert, sum_insert, S.loopless v, zero_add]
    · simp
    · simp [huv.symm]
  rw [hU, hu, hv, S.symm v u]
  omega

theorem inDeg_add_outDeg_eq_skeleton_deg (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsLoopless G) (v : V) :
    inDeg G v + outDeg G v = (skeleton G).deg v := by
  rw [inDeg_eq_sum, outDeg_eq_sum, Skeleton.deg, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [skeleton_mult_of_isLoopless G hG v u, add_comm]

theorem skeleton_edgeCount_eq_edgeCount (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsLoopless G) :
    (skeleton G).edgeCount = edgeCount G := by
  have h2 := (skeleton G).two_mul_edgeCount
  have hsum : ∑ v : V, (skeleton G).deg v = 2 * edgeCount G := by
    have : ∑ v : V, (skeleton G).deg v = ∑ v : V, (inDeg G v + outDeg G v) :=
      sum_congr rfl fun v _ => (inDeg_add_outDeg_eq_skeleton_deg G hG v).symm
    rw [this, sum_add_distrib, sum_inDeg_eq_edgeCount, sum_outDeg_eq_edgeCount, two_mul]
  omega

/-- The equivalence class `G[S, d]` of all loopless digraphs on `V` with skeleton `S` and
indegree sequence `d`. -/
def EquivClass (S : Skeleton V) (d : V → ℕ) : Set (Digraph V) :=
  {G | ∃ _ : DecidableRel G.Adj, IsLoopless G ∧ skeleton G = S ∧ inDeg G = d}

theorem mem_equivClass_iff (S : Skeleton V) (d : V → ℕ) (G : Digraph V) [DecidableRel G.Adj] :
    G ∈ EquivClass S d ↔ IsLoopless G ∧ skeleton G = S ∧ inDeg G = d := by
  constructor
  · rintro ⟨inst, hloop, hS, hd⟩
    refine ⟨hloop, ?_, ?_⟩
    · convert hS
    · convert hd
  · intro h
    exact ⟨inferInstance, h⟩

/-- Two loopless digraphs are equivalent (`G₁ ~ G₂`) iff they have the same skeleton and indegree
sequence. -/
structure SkelIndegEquiv (G₁ G₂ : Digraph V) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : Prop where
  /-- First digraph is loopless. -/
  loopless₁ : IsLoopless G₁
  /-- Second digraph is loopless. -/
  loopless₂ : IsLoopless G₂
  /-- Both digraphs share the same skeleton. -/
  skeleton_eq : skeleton G₁ = skeleton G₂
  /-- Both digraphs share the same indegree sequence. -/
  inDeg_eq : inDeg G₁ = inDeg G₂

theorem skelIndegEquiv_refl {G : Digraph V} [DecidableRel G.Adj] (hG : IsLoopless G) :
    SkelIndegEquiv G G :=
  ⟨hG, hG, rfl, rfl⟩

theorem skelIndegEquiv_symm {G₁ G₂ : Digraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : SkelIndegEquiv G₁ G₂) : SkelIndegEquiv G₂ G₁ :=
  ⟨h.loopless₂, h.loopless₁, h.skeleton_eq.symm, h.inDeg_eq.symm⟩

theorem skelIndegEquiv_trans {G₁ G₂ G₃ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : SkelIndegEquiv G₁ G₂) (h₂₃ : SkelIndegEquiv G₂ G₃) :
    SkelIndegEquiv G₁ G₃ :=
  ⟨h₁₂.loopless₁, h₂₃.loopless₂, h₁₂.skeleton_eq.trans h₂₃.skeleton_eq,
    h₁₂.inDeg_eq.trans h₂₃.inDeg_eq⟩

omit [DecidableEq V] in
theorem isTournament_edgeCount (T : Digraph V) [DecidableRel T.Adj] (hT : IsTournament T) :
    2 * edgeCount T = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hskel := (isTournament_iff_skeleton_eq_complete T).mp hT
  have h1 := skeleton_edgeCount_eq_edgeCount T hT.1
  have h2 := (skeleton T).two_mul_edgeCount
  rw [h1, hskel.2] at h2
  rw [h2]
  have hdeg : ∀ v : V, (completeSkeleton V).deg v = Fintype.card V - 1 := by
    intro v
    simp only [Skeleton.deg, completeSkeleton]
    have hsum :
        (∑ u : V, if v = u then (0 : ℕ) else 1) = (univ.filter fun u : V => v ≠ u).card := by
      simp [card_filter, ite_not]
    rw [hsum]
    have hfilt : (univ.filter fun u : V => v ≠ u) = univ.erase v := by
      ext u; simp [eq_comm]
    rw [hfilt, card_erase_of_mem (mem_univ v), card_univ]
  simp [hdeg]

theorem isKCloseToTournament_skeleton_isSimple {k : ℕ} {G : Digraph V} [DecidableRel G.Adj]
    (hG : IsKCloseToTournament k G) : (skeleton G).IsSimple := by
  rcases hG with ⟨T, _, hT, hle, _⟩
  intro u v
  by_cases huv : u = v
  · subst huv; simp [skeleton]
  · rw [skeleton_mult_of_ne G huv]
    by_cases h1 : G.Adj u v
    · have h2 : ¬ G.Adj v u := fun hvu => (hT.2 u v huv).mp (hle h1) (hle hvu)
      simp [h1, h2]
    · by_cases h2 : G.Adj v u <;> simp [h1, h2]

/-- The directed incoming cut size `inCut G U`: number of arcs `(u, v)` with `u ∉ U` and
`v ∈ U`. -/
def inCut (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ u ∈ Uᶜ, ∑ v ∈ U, if G.Adj u v then 1 else 0

theorem inCut_eq_sum (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) :
    inCut G U = ∑ u ∈ Uᶜ, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by rfl

/-- The directed outgoing cut size `outCut G U`: number of arcs `(u, v)` with `u ∈ U` and
`v ∉ U`. -/
def outCut (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ u ∈ U, ∑ v ∈ Uᶜ, if G.Adj u v then 1 else 0

/-- The cut profile of a digraph `G` maps every vertex subset `U` to its incoming cut size. -/
def cutProfile (G : Digraph V) [DecidableRel G.Adj] : Finset V → ℕ :=
  inCut G

@[simp]
theorem cutProfile_apply (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) :
    cutProfile G U = inCut G U := by rfl

@[simp]
theorem inCut_empty (G : Digraph V) [DecidableRel G.Adj] : inCut G ∅ = 0 := by
  simp [inCut]

@[simp]
theorem inCut_univ (G : Digraph V) [DecidableRel G.Adj] : inCut G univ = 0 := by
  simp [inCut]

@[simp]
theorem outCut_empty (G : Digraph V) [DecidableRel G.Adj] : outCut G ∅ = 0 := by
  simp [outCut]

@[simp]
theorem outCut_univ (G : Digraph V) [DecidableRel G.Adj] : outCut G univ = 0 := by
  simp [outCut]

theorem inCut_eq_outCut_compl (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) :
    inCut G U = outCut G Uᶜ := by
  simp [inCut, outCut]

theorem outCut_eq_inCut_compl (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) :
    outCut G U = inCut G Uᶜ := by
  simp [inCut, outCut]

theorem outCut_singleton (G : Digraph V) [DecidableRel G.Adj] (hG : IsLoopless G) (v : V) :
    outCut G {v} = outDeg G v := by
  rw [outCut, outDeg_eq_sum, sum_singleton]
  have h : (∑ u : V, if G.Adj v u then (1 : ℕ) else 0) =
      (if G.Adj v v then 1 else 0) + ∑ u ∈ ({v} : Finset V)ᶜ, if G.Adj v u then 1 else 0 := by
    rw [← add_sum_erase _ _ (mem_univ v)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    simp [eq_comm]
  simp only [hG v, ↓reduceIte, zero_add] at h
  exact h.symm

theorem inCut_singleton (G : Digraph V) [DecidableRel G.Adj] (hG : IsLoopless G) (v : V) :
    inCut G {v} = inDeg G v := by
  simp only [inCut, sum_singleton, inDeg_eq_sum]
  have h : (∑ u : V, if G.Adj u v then (1 : ℕ) else 0) =
      (if G.Adj v v then 1 else 0) + ∑ u ∈ ({v} : Finset V)ᶜ, if G.Adj u v then 1 else 0 := by
    rw [← add_sum_erase _ _ (mem_univ v)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext u; simp [eq_comm]
  simp only [hG v, ↓reduceIte, zero_add] at h
  exact h.symm

/-- Equation (6) of `main.tex`: `outCut G U + inCut G U = (skeleton G).undirCut U`. -/
theorem outCut_add_inCut (G : Digraph V) [DecidableRel G.Adj] (hG : IsLoopless G) (U : Finset V) :
    outCut G U + inCut G U = (skeleton G).undirCut U := by
  simp only [outCut, inCut, Skeleton.undirCut]
  rw [sum_comm (s := Uᶜ) (t := U), ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  exact (skeleton_mult_of_isLoopless G hG u v).symm

/-- Equation (7) of `main.tex`:
`outCut G U - inCut G U = ∑ v ∈ U, (outDeg G v - inDeg G v)`. -/
theorem outCut_sub_inCut (G : Digraph V) [DecidableRel G.Adj] (U : Finset V) :
    (outCut G U : ℤ) - (inCut G U : ℤ) =
      ∑ v ∈ U, ((outDeg G v : ℤ) - (inDeg G v : ℤ)) := by
  have hout : ∑ v ∈ U, outDeg G v =
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) + outCut G U := by
    simp only [outDeg_eq_sum, outCut]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (sum_add_sum_compl U fun v => if G.Adj u v then 1 else 0).symm
  have hin : ∑ v ∈ U, inDeg G v =
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) + inCut G U := by
    simp only [inDeg_eq_sum, inCut]
    rw [sum_comm (s := U) (t := U), sum_comm (s := Uᶜ) (t := U), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    exact (sum_add_sum_compl U fun u => if G.Adj u v then 1 else 0).symm
  rw [sum_sub_distrib]
  have h1 : (∑ v ∈ U, (outDeg G v : ℤ)) = ((∑ v ∈ U, outDeg G v : ℕ) : ℤ) := by
    push_cast; rfl
  have h2 : (∑ v ∈ U, (inDeg G v : ℤ)) = ((∑ v ∈ U, inDeg G v : ℕ) : ℤ) := by
    push_cast; rfl
  rw [h1, h2, hout, hin]
  push_cast
  ring

/-- For a tournament `T`, `inCut T U` depends only on `|U|` and `∑ v ∈ U, inDeg T v`:
`2 * inCut T U + |U| * (|U| - 1) = 2 * ∑ v ∈ U, inDeg T v`. -/
theorem tournament_two_mul_inCut_add (T : Digraph V) [DecidableRel T.Adj] (hT : IsTournament T)
    (U : Finset V) :
    2 * inCut T U + U.card * (U.card - 1) = 2 * ∑ v ∈ U, inDeg T v := by
  have hin : ∑ v ∈ U, inDeg T v =
      (∑ u ∈ U, ∑ v ∈ U, if T.Adj u v then 1 else 0) + inCut T U := by
    simp only [inDeg_eq_sum, inCut]
    rw [sum_comm (s := U) (t := U), sum_comm (s := Uᶜ) (t := U), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    exact (sum_add_sum_compl U fun u => if T.Adj u v then 1 else 0).symm
  have hinside :
      2 * (∑ u ∈ U, ∑ v ∈ U, if T.Adj u v then 1 else 0) = U.card * (U.card - 1) := by
    have hsum :
        (∑ u ∈ U, ∑ v ∈ U, if T.Adj u v then (1 : ℕ) else 0) +
        (∑ u ∈ U, ∑ v ∈ U, if T.Adj v u then 1 else 0) =
        ∑ u ∈ U, ∑ v ∈ U, if u = v then 0 else 1 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp [hT.1 u]
      · have h := hT.2 u v huv
        by_cases h1 : T.Adj u v
        · have h2 : ¬ T.Adj v u := h.mp h1
          simp [huv, h1, h2]
        · have h2 : T.Adj v u := by tauto
          simp [huv, h1, h2]
    have hcomm :
        (∑ u ∈ U, ∑ v ∈ U, if T.Adj v u then (1 : ℕ) else 0) =
        ∑ u ∈ U, ∑ v ∈ U, if T.Adj u v then 1 else 0 := sum_comm
    have hdiag : (∑ u ∈ U, ∑ v ∈ U, if u = v then (0 : ℕ) else 1) = U.card * (U.card - 1) := by
      have hinner : ∀ u ∈ U, (∑ v ∈ U, if u = v then (0 : ℕ) else 1) = U.card - 1 := by
        intro u hu
        rw [← add_sum_erase _ _ hu]
        simp only [↓reduceIte, zero_add]
        have h1 : ∑ v ∈ U.erase u, (if u = v then (0 : ℕ) else 1) =
            ∑ _v ∈ U.erase u, (1 : ℕ) := by
          refine sum_congr rfl fun v hv => ?_
          simp [Ne.symm (mem_erase.mp hv).1]
        rw [h1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hu]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
    omega
  omega

end FiniteDecidable

section CycleReversal

variable {V : Type*}

/-- Reverse every arc `(u, v) ↦ (v, u)` in an arc finset. -/
def reverseArcs [DecidableEq V] (R : Finset (V × V)) : Finset (V × V) :=
  R.image Prod.swap

@[simp]
theorem mem_reverseArcs [DecidableEq V] {R : Finset (V × V)} {e : V × V} :
    e ∈ reverseArcs R ↔ (e.2, e.1) ∈ R := by
  simp only [reverseArcs, mem_image, Prod.exists, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact hab
  · intro h
    exact ⟨e.2, e.1, h, rfl⟩

/-- Consecutive directed arcs around a cyclic vertex list `[v₀, v₁, ..., v_{k-1}]`
(including the closing arc `(v_{k-1}, v₀)`). -/
def cycleArcs : List V → List (V × V)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])

@[simp]
theorem cycleArcs_nil : cycleArcs ([] : List V) = [] := by rfl

@[simp]
theorem cycleArcs_cons (v : V) (vs : List V) :
    cycleArcs (v :: vs) = (v :: vs).zip (vs ++ [v]) := by rfl

/-- A nonempty vertex list `c` is a simple directed cycle in `G` if it has length at least `2`,
no duplicate vertices, and every consecutive cyclic pair `(u, v)` is an arc of `G`. -/
structure IsDirectedCycle (G : Digraph V) (c : List V) : Prop where
  /-- Cycle length is at least `2`. -/
  two_le_length : 2 ≤ c.length
  /-- All vertices on the cycle are distinct. -/
  nodup : c.Nodup
  /-- Every consecutive cyclic pair is an arc of `G`. -/
  adj : ∀ e ∈ cycleArcs c, G.Adj e.1 e.2

/-- Reversing the arcs of a subset `R ⊆ arcFinset G` produces a digraph `G'` without creating
parallel arcs. -/
structure IsArcSetReversal [Fintype V] [DecidableEq V] (G G' : Digraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (R : Finset (V × V)) : Prop where
  /-- Every flipped arc belongs to `G`. -/
  subset : R ⊆ arcFinset G
  /-- Reversed arcs do not collide with unflipped arcs of `G`. -/
  disjoint_rev : Disjoint (arcFinset G \ R) (reverseArcs R)
  /-- The resulting arc set is `(arcFinset G \ R) ∪ reverseArcs R`. -/
  arcFinset_eq : arcFinset G' = (arcFinset G \ R) ∪ reverseArcs R

/-- `ReversesCycle G G'` holds if `G'` is obtained from `G` by reversing a single simple directed
cycle in `G` (without creating parallel arcs). -/
def ReversesCycle [Fintype V] [DecidableEq V] (G G' : Digraph V) : Prop :=
  ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel G'.Adj) (c : List V),
    IsDirectedCycle G c ∧ IsArcSetReversal G G' (cycleArcs c).toFinset

theorem reversesCycle_iff [Fintype V] [DecidableEq V] {G G' : Digraph V} :
    ReversesCycle G G' ↔
      ∃ (_ : DecidableRel G.Adj) (_ : DecidableRel G'.Adj) (c : List V),
        IsDirectedCycle G c ∧ IsArcSetReversal G G' (cycleArcs c).toFinset :=
  Iff.rfl

/-- `CycleReversible G₁ G₂` holds if `G₂` can be obtained from `G₁` by reversing a finite sequence
of (possibly overlapping) simple directed cycles. -/
@[expose] def CycleReversible [Fintype V] [DecidableEq V] (G₁ G₂ : Digraph V) : Prop :=
  Relation.ReflTransGen ReversesCycle G₁ G₂

/-- `ReversesDisjointCycles G₁ G₂` holds if there is a finite list of pairwise edge-disjoint
simple directed cycles in `G₁` whose simultaneous reversal yields `G₂`. -/
def ReversesDisjointCycles [Fintype V] [DecidableEq V] (G₁ G₂ : Digraph V) : Prop :=
  ∃ (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj) (cs : List (List V)),
    (∀ c ∈ cs, IsDirectedCycle G₁ c) ∧
    cs.Pairwise (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset) ∧
    IsArcSetReversal G₁ G₂ (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅)

theorem reversesDisjointCycles_iff [Fintype V] [DecidableEq V] {G₁ G₂ : Digraph V} :
    ReversesDisjointCycles G₁ G₂ ↔
      ∃ (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj) (cs : List (List V)),
        (∀ c ∈ cs, IsDirectedCycle G₁ c) ∧
        cs.Pairwise (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset) ∧
        IsArcSetReversal G₁ G₂ (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅) :=
  Iff.rfl

/-- A digraph property/problem `P : Digraph V → β` is invariant under cycle reversal on a class
`C : Set (Digraph V)` if reversing any single valid directed cycle inside `C` preserves `P`. -/
def IsCycleReversalInvariantOn [Fintype V] [DecidableEq V] {β : Type*}
    (C : Set (Digraph V)) (P : Digraph V → β) : Prop :=
  ∀ ⦃G₁ G₂ : Digraph V⦄, G₁ ∈ C → G₂ ∈ C → ReversesCycle G₁ G₂ → P G₁ = P G₂

theorem isCycleReversalInvariantOn_iff [Fintype V] [DecidableEq V] {β : Type*}
    {C : Set (Digraph V)} {P : Digraph V → β} :
    IsCycleReversalInvariantOn C P ↔
      ∀ ⦃G₁ G₂ : Digraph V⦄, G₁ ∈ C → G₂ ∈ C → ReversesCycle G₁ G₂ → P G₁ = P G₂ :=
  Iff.rfl

/-- A digraph property/problem `P : Digraph V → β` is invariant under cycle reversal on all
loopless digraphs. -/
@[expose] def IsCycleReversalInvariant [Fintype V] [DecidableEq V] {β : Type*}
    (P : Digraph V → β) : Prop :=
  IsCycleReversalInvariantOn {G | IsLoopless G} P

theorem isCycleReversalInvariant_iff [Fintype V] [DecidableEq V] {β : Type*}
    {P : Digraph V → β} :
    IsCycleReversalInvariant P ↔
      ∀ ⦃G₁ G₂ : Digraph V⦄, IsLoopless G₁ → IsLoopless G₂ → ReversesCycle G₁ G₂ → P G₁ = P G₂ :=
  Iff.rfl

theorem IsCycleReversalInvariantOn.of_cycleReversible [Fintype V] [DecidableEq V] {β : Type*}
    {C : Set (Digraph V)} {P : Digraph V → β} (hP : IsCycleReversalInvariantOn C P)
    (hclosed : ∀ ⦃G₁ G₂⦄, G₁ ∈ C → ReversesCycle G₁ G₂ → G₂ ∈ C)
    {G₁ G₂ : Digraph V} (hG₁ : G₁ ∈ C) (hrev : CycleReversible G₁ G₂) :
    P G₁ = P G₂ := by
  induction hrev with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hb : b ∈ C := by
      clear ih hbc
      induction hab with
      | refl => exact hG₁
      | tail _ hstep ih' => exact hclosed ih' hstep
    exact ih.trans (hP hb (hclosed hb hbc) hbc)

end CycleReversal

attribute [nolint defsWithUnderscore] CycleReversible EquivClass IsCycleReversalInvariant
  IsCycleReversalInvariantOn IsKCloseToTournament IsLoopless ReversesCycle ReversesDisjointCycles
  Skeleton.IsSimple Skeleton.deg Skeleton.doubleDeg Skeleton.edgeCount Skeleton.mult
  Skeleton.simpleDeg Skeleton.simplePart Skeleton.toSimpleGraph Skeleton.undirCut arcFinset
  completeSkeleton cutProfile cycleArcs edgeCount inCut inDeg outCut outDeg reverseArcs skeleton
  skeletonOfSimpleGraph

end Papers.arxiv_2607_15260
