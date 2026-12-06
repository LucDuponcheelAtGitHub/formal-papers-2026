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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Max
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Cluster Vertex Deletion on Chordal Graphs

This module introduces the weighted graph optimization primitives used throughout our
formalization of Yixin Cao and Peng Li, *Cluster Vertex Deletion on Chordal Graphs*
(`arXiv:2604.20457`), built on Mathlib's `SimpleGraph`,
`Cslib.Algorithms.Lean.Submodular.IsSubmodular`, and `TauCeti.IsSubmodular`.

## Main definitions

* `setWeight`: rational vertex-set weight `w(X) = ∑ v ∈ X, w v`.
* `closedNeighborFinset`, `openNeighborFinset`: closed and open neighborhoods `N[X]` and `N(X)`
  of a finite vertex set `X`.
* `IsClusterGraph`: predicate that every connected component of `G` is a clique (proved equivalent
  to `P₃`-freeness / adjacency transitivity `isClusterGraph_iff_adj_trans`).
* `IsClusterSolution`: predicate that `G[S]` is a cluster graph.
* `IsClusterOf`: predicate that `C` is a cluster (nonempty isolated clique / connected component)
  of `G[S]`.
* `IsClusterSolutionWith`: predicate that `S` is a cluster solution containing `X` with no edges
  between `X` and `S \ X` (equivalent to `X` being a cluster of `S` when `X` is a nonempty clique,
  and to `IsClusterSolution G S` when `X = ∅`).
* `maxCliqueWeight`: maximum weight `ω(G, w)` of a clique in `G`.
* `maxClusterWeight`: maximum weight `ψ(G, w)` of an induced cluster subgraph of `G`.
* `minClusterDeletionWeight`: minimum weight of a cluster vertex deletion set `D` of `G`.
* `clusterWeightWith`: maximum weight `g(X)` of a solution of `G` in which `X` appears as a
  cluster.
* `IsSupermodular`: supermodularity `f(X) + f(Y) ≤ f(X ∪ Y) + f(X ∩ Y)` for rational set
  functions.

## Main results

* `isClusterSolutionWith_iff_isClusterOf`: equivalence between `IsClusterSolutionWith` and
  having `X` as a cluster when `X` is a nonempty clique.
* `minClusterDeletionWeight_add_maxClusterWeight`: duality
  `cvd(G, w) + ψ(G, w) = w(V(G))`.
* `clusterWeightWith_eq_add_maxClusterWeightOn`: for any clique `X`,
  `g(X) = w(X) + ψ(G - N[X])`.
* `maxClusterWeightOn_biUnion_of_no_edges`: additivity of `ψ` across vertex partitions with no
  cross edges.
* `isSupermodular_iff_isSubmodular_neg`: equivalence with `Cslib`'s `IsSubmodular` via negation.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph

section BasicDefs

variable {V : Type*}

/-- Rational weight `w(X) = ∑ v ∈ X, w v` of a finite vertex set `X`. -/
def setWeight (w : V → ℚ) (X : Finset V) : ℚ :=
  ∑ v ∈ X, w v

theorem setWeight_eq (w : V → ℚ) (X : Finset V) : setWeight w X = ∑ v ∈ X, w v := by
  rfl

@[simp]
theorem setWeight_empty (w : V → ℚ) : setWeight w ∅ = 0 := by
  simp [setWeight]

@[simp]
theorem setWeight_singleton (w : V → ℚ) (v : V) : setWeight w {v} = w v := by
  simp [setWeight]

theorem setWeight_union_of_disjoint [DecidableEq V] (w : V → ℚ) {A B : Finset V}
    (h : Disjoint A B) : setWeight w (A ∪ B) = setWeight w A + setWeight w B :=
  Finset.sum_union h

theorem setWeight_sdiff_add_inter [DecidableEq V] (w : V → ℚ) (A B : Finset V) :
    setWeight w (A \ B) + setWeight w (A ∩ B) = setWeight w A := by
  rw [← setWeight_union_of_disjoint w (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
    Finset.sdiff_union_inter]

theorem setWeight_union_add_inter [DecidableEq V] (w : V → ℚ) (A B : Finset V) :
    setWeight w (A ∪ B) + setWeight w (A ∩ B) = setWeight w A + setWeight w B :=
  Finset.sum_union_inter

theorem setWeight_compl_add [Fintype V] [DecidableEq V] (w : V → ℚ) (S : Finset V) :
    setWeight w Sᶜ + setWeight w S = setWeight w Finset.univ := by
  rw [← setWeight_union_of_disjoint w disjoint_compl_left]
  congr 1
  ext v; simp

theorem setWeight_biUnion [DecidableEq V] {ι : Type*} (w : V → ℚ) (s : Finset ι)
    (f : ι → Finset V) (hd : (s : Set ι).PairwiseDisjoint f) :
    setWeight w (s.biUnion f) = ∑ i ∈ s, setWeight w (f i) :=
  Finset.sum_biUnion hd

theorem setWeight_insert_of_notMem [DecidableEq V] (w : V → ℚ) {v : V} {S : Finset V}
    (hv : v ∉ S) : setWeight w (insert v S) = w v + setWeight w S :=
  Finset.sum_insert hv

theorem setWeight_map {W : Type*} (w : W → ℚ) (f : V ↪ W) (S : Finset V) :
    setWeight w (S.map f) = setWeight (w ∘ f) S := by
  simp [setWeight, Finset.sum_map]

theorem setWeight_le_of_subset_of_nonneg {w : V → ℚ}
    (hw : ∀ v, 0 ≤ w v) {A B : Finset V} (hAB : A ⊆ B) :
    setWeight w A ≤ setWeight w B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun v _ _ ↦ hw v

/-- Closed neighborhood `N[X] = X ∪ {u | ∃ v ∈ X, G.Adj v u}` of a finite vertex set `X`. -/
noncomputable def closedNeighborFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ u ∈ X ∨ ∃ v ∈ X, G.Adj v u

/-- Open neighborhood `N(X) = N[X] \ X` of a finite vertex set `X`. -/
noncomputable def openNeighborFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset V := by
  classical
  exact (closedNeighborFinset G X) \ X

theorem mem_closedNeighborFinset [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V} :
    u ∈ closedNeighborFinset G X ↔ u ∈ X ∨ ∃ v ∈ X, G.Adj v u := by
  classical
  simp [closedNeighborFinset]

theorem mem_openNeighborFinset [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V} :
    u ∈ openNeighborFinset G X ↔ u ∉ X ∧ ∃ v ∈ X, G.Adj v u := by
  classical
  simp only [openNeighborFinset, Finset.mem_sdiff, mem_closedNeighborFinset]
  tauto

theorem subset_closedNeighborFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    X ⊆ closedNeighborFinset G X :=
  fun _ hu ↦ mem_closedNeighborFinset.mpr (.inl hu)

@[simp]
theorem closedNeighborFinset_empty [Fintype V] (G : SimpleGraph V) :
    closedNeighborFinset G ∅ = ∅ := by
  ext u; simp [mem_closedNeighborFinset]

@[simp]
theorem openNeighborFinset_empty [Fintype V] (G : SimpleGraph V) :
    openNeighborFinset G ∅ = ∅ := by
  ext u; simp [mem_openNeighborFinset]

theorem closedNeighborFinset_mono [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
    (hXY : X ⊆ Y) : closedNeighborFinset G X ⊆ closedNeighborFinset G Y := by
  intro u hu
  rcases mem_closedNeighborFinset.mp hu with huX | ⟨v, hvX, hadj⟩
  · exact mem_closedNeighborFinset.mpr (.inl (hXY huX))
  · exact mem_closedNeighborFinset.mpr (.inr ⟨v, hXY hvX, hadj⟩)

theorem disjoint_openNeighborFinset_iff [Fintype V] {G : SimpleGraph V} {X S : Finset V} :
    Disjoint (openNeighborFinset G X) S ↔ ∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ X := by
  rw [Finset.disjoint_left]
  refine ⟨fun h u hu v hv hadj ↦ ?_, fun h v hvN hvS ↦ ?_⟩
  · by_contra hvX
    exact h (mem_openNeighborFinset.mpr ⟨hvX, u, hu, hadj⟩) hv
  · obtain ⟨hvX, u, huX, hadj⟩ := mem_openNeighborFinset.mp hvN
    exact hvX (h u huX v hvS hadj)

/-- A simple graph `G` is a *cluster graph* if every connected component of `G` is a clique
(equivalently, `G` is `P₃`-free / adjacency is transitive up to equality). -/
def IsClusterGraph (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, G.IsClique c.supp

/-- Characterization of cluster graphs as `P₃`-free graphs (`a ~ b ~ c → a = c ∨ a ~ c`). -/
theorem isClusterGraph_iff_adj_trans {G : SimpleGraph V} :
    IsClusterGraph G ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c := by
  constructor
  · intro h a b c hab hbc
    rcases eq_or_ne a c with rfl | hne
    · exact .inl rfl
    · refine .inr (h (G.connectedComponentMk a) (by simp) ?_ hne)
      change G.connectedComponentMk c = G.connectedComponentMk a
      exact ConnectedComponent.sound (hab.reachable.trans hbc.reachable).symm
  · intro h c u hu v hv hne
    have hreach : G.Reachable u v :=
      ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨p⟩ := hreach
    have hstep : ∀ {x y : V} (q : G.Walk x y), x = y ∨ G.Adj x y := by
      intro x y q
      induction q with
      | nil => exact .inl rfl
      | @cons x z y hxz _ ih =>
        rcases ih with rfl | hzy
        · exact .inr hxz
        · exact h hxz hzy
    exact (hstep p).resolve_left hne

/-- A vertex subset `S` is a *solution* (of maximum-weight induced cluster subgraph) if `G[S]` is
a cluster graph (`P₃`-free / disjoint union of cliques). -/
def IsClusterSolution (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsClusterGraph (G.induce (S : Set V))

theorem isClusterSolution_iff {G : SimpleGraph V} {S : Finset V} :
    IsClusterSolution G S ↔
      ∀ ⦃a b c : V⦄, a ∈ S → b ∈ S → c ∈ S → G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c := by
  rw [IsClusterSolution, isClusterGraph_iff_adj_trans]
  constructor
  · intro h a b c ha hb hc hab hbc
    rcases h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc with heq | hadj
    · exact .inl (congrArg Subtype.val heq)
    · exact .inr hadj
  · intro h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
    rcases h ha hb hc hab hbc with heq | hadj
    · exact .inl (Subtype.ext heq)
    · exact .inr hadj

@[simp]
theorem isClusterSolution_empty (G : SimpleGraph V) : IsClusterSolution G ∅ := by
  rw [isClusterSolution_iff]; intro a _ _ ha; exact (Finset.notMem_empty a ha).elim

theorem IsClusterSolution.subset {G : SimpleGraph V} {S T : Finset V}
    (hS : IsClusterSolution G S) (hTS : T ⊆ S) : IsClusterSolution G T := by
  rw [isClusterSolution_iff] at hS ⊢
  intro a b c ha hb hc hab hbc
  exact hS (hTS ha) (hTS hb) (hTS hc) hab hbc

theorem IsClusterSolution.of_isClique {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) : IsClusterSolution G C := by
  rw [isClusterSolution_iff]
  intro a _ c ha _ hc _ _
  rcases eq_or_ne a c with rfl | hne
  · exact .inl rfl
  · exact .inr (hC ha hc hne)

theorem IsClusterSolution.union_of_no_edges [DecidableEq V] {G : SimpleGraph V} {S₁ S₂ : Finset V}
    (h₁ : IsClusterSolution G S₁) (h₂ : IsClusterSolution G S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) : IsClusterSolution G (S₁ ∪ S₂) := by
  rw [isClusterSolution_iff] at h₁ h₂ ⊢
  intro a b c ha hb hc hab hbc
  rcases Finset.mem_union.mp hb with hb₁ | hb₂
  · have ha₁ : a ∈ S₁ := (Finset.mem_union.mp ha).resolve_right fun ha₂ ↦ hno b hb₁ a ha₂ hab.symm
    have hc₁ : c ∈ S₁ := (Finset.mem_union.mp hc).resolve_right fun hc₂ ↦ hno b hb₁ c hc₂ hbc
    exact h₁ ha₁ hb₁ hc₁ hab hbc
  · have ha₂ : a ∈ S₂ := (Finset.mem_union.mp ha).resolve_left fun ha₁ ↦ hno a ha₁ b hb₂ hab
    have hc₂ : c ∈ S₂ := (Finset.mem_union.mp hc).resolve_left fun hc₁ ↦ hno c hc₁ b hb₂ hbc.symm
    exact h₂ ha₂ hb₂ hc₂ hab hbc

theorem isClusterSolution_biUnion_of_no_edges [DecidableEq V] {ι : Type*} {G : SimpleGraph V}
    {s : Finset ι} {f : ι → Finset V}
    (hsol : ∀ i ∈ s, IsClusterSolution G (f i))
    (hno : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ f i, ∀ v ∈ f j, ¬ G.Adj u v) :
    IsClusterSolution G (s.biUnion f) := by
  rw [isClusterSolution_iff]
  intro a b c ha hb hc hab hbc
  obtain ⟨ib, hib, hbf⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨ia, hia, haf⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨ic, hic, hcf⟩ := Finset.mem_biUnion.mp hc
  have haib : ia = ib := by
    by_contra hne
    exact hno ia hia ib hib hne a haf b hbf hab
  have hcib : ic = ib := by
    by_contra hne
    exact hno ib hib ic hic (Ne.symm hne) b hbf c hcf hbc
  rw [haib] at haf
  rw [hcib] at hcf
  exact isClusterSolution_iff.mp (hsol ib hib) haf hbf hcf hab hbc

/-- `C` is a *cluster* (connected component) of a solution `S` in `G` if `C` is a nonempty clique
contained in `S` with no edges to `S \ C`. -/
def IsClusterOf (G : SimpleGraph V) (S C : Finset V) : Prop :=
  C ⊆ S ∧ C.Nonempty ∧ G.IsClique (C : Set V) ∧ ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C

theorem isClusterOf_iff {G : SimpleGraph V} {S C : Finset V} :
    IsClusterOf G S C ↔
      C ⊆ S ∧ C.Nonempty ∧ G.IsClique (C : Set V) ∧ ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C :=
  Iff.rfl

theorem IsClusterOf.subset {G : SimpleGraph V} {S C : Finset V} (h : IsClusterOf G S C) :
    C ⊆ S := h.1

theorem IsClusterOf.nonempty {G : SimpleGraph V} {S C : Finset V} (h : IsClusterOf G S C) :
    C.Nonempty := h.2.1

theorem IsClusterOf.isClique {G : SimpleGraph V} {S C : Finset V} (h : IsClusterOf G S C) :
    G.IsClique (C : Set V) := h.2.2.1

theorem IsClusterOf.closed {G : SimpleGraph V} {S C : Finset V} (h : IsClusterOf G S C) :
    ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C := h.2.2.2

theorem IsClusterOf.disjoint_of_ne {G : SimpleGraph V} {S C₁ C₂ : Finset V}
    (h₁ : IsClusterOf G S C₁) (h₂ : IsClusterOf G S C₂) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext y
  constructor
  · intro hy₁
    rcases eq_or_ne x y with rfl | hxy
    · exact hx₂
    · exact h₂.2.2.2 x hx₂ y (h₁.1 hy₁) (h₁.2.2.1 hx₁ hy₁ hxy)
  · intro hy₂
    rcases eq_or_ne x y with rfl | hxy
    · exact hx₁
    · exact h₁.2.2.2 x hx₁ y (h₂.1 hy₂) (h₂.2.2.1 hx₂ hy₂ hxy)

theorem IsClusterOf.no_adj_of_ne {G : SimpleGraph V} {S C₁ C₂ : Finset V}
    (h₁ : IsClusterOf G S C₁) (h₂ : IsClusterOf G S C₂) (hne : C₁ ≠ C₂)
    {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) : ¬ G.Adj u v := by
  intro hadj
  have hv₁ : v ∈ C₁ := h₁.2.2.2 u hu v (h₂.1 hv) hadj
  exact Finset.disjoint_left.mp (h₁.disjoint_of_ne h₂ hne) hv₁ hv

/-- For a cluster solution `S`, the unique cluster of `S` containing `v ∈ S` is
`{u ∈ S | u = v ∨ G.Adj v u}`. -/
noncomputable def clusterContaining (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter fun u ↦ u = v ∨ G.Adj v u

theorem mem_clusterContaining {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ clusterContaining G S v ↔ u ∈ S ∧ (u = v ∨ G.Adj v u) := by
  classical
  simp [clusterContaining]

theorem isClusterOf_clusterContaining {G : SimpleGraph V} {S : Finset V}
    (hS : IsClusterSolution G S) {v : V} (hv : v ∈ S) :
    IsClusterOf G S (clusterContaining G S v) := by
  have hvC : v ∈ clusterContaining G S v := mem_clusterContaining.mpr ⟨hv, .inl rfl⟩
  refine ⟨fun u hu ↦ (mem_clusterContaining.mp hu).1, ⟨v, hvC⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨haS, ha'⟩ := mem_clusterContaining.mp ha
    obtain ⟨hbS, hb'⟩ := mem_clusterContaining.mp hb
    rcases ha' with rfl | hva
    · exact hb'.resolve_left hab.symm
    · rcases hb' with rfl | hvb
      · exact hva.symm
      · exact (isClusterSolution_iff.mp hS haS hv hbS hva.symm hvb).resolve_left hab
  · intro a ha b hbS hab
    obtain ⟨haS, ha'⟩ := mem_clusterContaining.mp ha
    refine mem_clusterContaining.mpr ⟨hbS, ?_⟩
    rcases ha' with rfl | hva
    · exact .inr hab
    · rcases isClusterSolution_iff.mp hS hv haS hbS hva hab with rfl | hvb
      · exact .inl rfl
      · exact .inr hvb

theorem IsClusterOf.eq_clusterContaining {G : SimpleGraph V} {S C : Finset V}
    (hS : IsClusterSolution G S) (hC : IsClusterOf G S C) {v : V} (hv : v ∈ C) :
    C = clusterContaining G S v := by
  by_contra hne
  have hdisj := hC.disjoint_of_ne (isClusterOf_clusterContaining hS (hC.1 hv)) hne
  exact Finset.disjoint_left.mp hdisj hv (mem_clusterContaining.mpr ⟨hC.1 hv, .inl rfl⟩)

/-- The finite set of all clusters of a solution `S` in `G`. -/
noncomputable def clustersOf (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.image (clusterContaining G S)

theorem mem_clustersOf_iff {G : SimpleGraph V} {S : Finset V}
    (hS : IsClusterSolution G S) {C : Finset V} :
    C ∈ clustersOf G S ↔ IsClusterOf G S C := by
  classical
  constructor
  · intro hmem
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hmem
    exact isClusterOf_clusterContaining hS hvS
  · intro hC
    obtain ⟨v, hvC⟩ := hC.2.1
    exact Finset.mem_image.mpr ⟨v, hC.1 hvC, (hC.eq_clusterContaining hS hvC).symm⟩

theorem biUnion_clustersOf [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsClusterSolution G S) : (clustersOf G S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨C, hC, hvC⟩
    exact ((mem_clustersOf_iff hS).mp hC).1 hvC
  · intro hvS
    exact ⟨clusterContaining G S v,
      (mem_clustersOf_iff hS).mpr (isClusterOf_clusterContaining hS hvS),
      mem_clusterContaining.mpr ⟨hvS, .inl rfl⟩⟩

theorem pairwiseDisjoint_clustersOf {G : SimpleGraph V} {S : Finset V}
    (hS : IsClusterSolution G S) : ((clustersOf G S) : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ h₁ C₂ h₂ hne
  exact ((mem_clustersOf_iff hS).mp h₁).disjoint_of_ne ((mem_clustersOf_iff hS).mp h₂) hne

theorem setWeight_eq_sum_clustersOf {G : SimpleGraph V} {S : Finset V}
    (hS : IsClusterSolution G S) (w : V → ℚ) :
    setWeight w S = ∑ C ∈ clustersOf G S, setWeight w C := by
  classical
  conv_lhs => rw [← biUnion_clustersOf hS]
  exact setWeight_biUnion w (clustersOf G S) id (pairwiseDisjoint_clustersOf hS)

/-- `S` is a cluster solution of `G` with distinguished cluster `X` (a clique): `S` is a cluster
solution, `X ⊆ S`, and no vertex of `S \ X` is adjacent to `X`. When `X` is a nonempty clique,
this is equivalent to `X` being a cluster of `S`; when `X = ∅`, it reduces to
`IsClusterSolution G S`. -/
def IsClusterSolutionWith [Fintype V] (G : SimpleGraph V) (X S : Finset V) : Prop :=
  IsClusterSolution G S ∧ X ⊆ S ∧ Disjoint (openNeighborFinset G X) S

theorem isClusterSolutionWith_iff [Fintype V] {G : SimpleGraph V} {X S : Finset V} :
    IsClusterSolutionWith G X S ↔
      IsClusterSolution G S ∧ X ⊆ S ∧ ∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ X := by
  rw [IsClusterSolutionWith, disjoint_openNeighborFinset_iff]

theorem IsClusterSolutionWith.isClusterSolution [Fintype V] {G : SimpleGraph V} {X S : Finset V}
    (h : IsClusterSolutionWith G X S) : IsClusterSolution G S := h.1

theorem IsClusterSolutionWith.subset [Fintype V] {G : SimpleGraph V} {X S : Finset V}
    (h : IsClusterSolutionWith G X S) : X ⊆ S := h.2.1

theorem IsClusterSolutionWith.closed [Fintype V] {G : SimpleGraph V} {X S : Finset V}
    (h : IsClusterSolutionWith G X S) : ∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ X :=
  (isClusterSolutionWith_iff.mp h).2.2

theorem isClusterSolutionWith_empty_iff [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    IsClusterSolutionWith G ∅ S ↔ IsClusterSolution G S := by
  simp [IsClusterSolutionWith]

theorem isClusterSolutionWith_iff_isClusterOf [Fintype V] {G : SimpleGraph V} {X S : Finset V}
    (hX : G.IsClique (X : Set V)) (hne : X.Nonempty) :
    IsClusterSolutionWith G X S ↔ IsClusterSolution G S ∧ IsClusterOf G S X := by
  rw [isClusterSolutionWith_iff, isClusterOf_iff]
  tauto

theorem isClusterSolutionWith_self [Fintype V] {G : SimpleGraph V} {X : Finset V}
    (hX : G.IsClique (X : Set V)) : IsClusterSolutionWith G X X :=
  isClusterSolutionWith_iff.mpr ⟨IsClusterSolution.of_isClique hX, Finset.Subset.rfl,
    fun _ _ _ hv _ ↦ hv⟩

end BasicDefs

section Optima

variable {V : Type*}

/-- Maximum weight `ω(G, w)` of a clique in `G` (including the empty clique of weight `0`). -/
noncomputable def maxCliqueWeight [Fintype V] (G : SimpleGraph V) (w : V → ℚ) : ℚ := by
  classical
  let s : Finset (Finset V) := Finset.univ.filter fun C ↦ G.IsClique (C : Set V)
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  exact (s.image (setWeight w)).max' (hne.image _)

theorem setWeight_le_maxCliqueWeight [Fintype V] {G : SimpleGraph V} {w : V → ℚ} {C : Finset V}
    (hC : G.IsClique (C : Set V)) : setWeight w C ≤ maxCliqueWeight G w := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩, rfl⟩)

theorem exists_optimal_clique [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    ∃ C : Finset V, G.IsClique (C : Set V) ∧ setWeight w C = maxCliqueWeight G w := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.univ.filter fun C : Finset V ↦ G.IsClique (C : Set V)).image (setWeight w))
    (Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ _)
  obtain ⟨C, hC, hwC⟩ := Finset.mem_image.mp hmem
  exact ⟨C, (Finset.mem_filter.mp hC).2, hwC⟩

theorem maxCliqueWeight_nonneg [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    0 ≤ maxCliqueWeight G w := by
  simpa using setWeight_le_maxCliqueWeight (G := G) (w := w) (C := ∅) (by simp)

/-- Maximum weight `ψ(G, w)` of an induced cluster subgraph of `G`. -/
noncomputable def maxClusterWeight [Fintype V] (G : SimpleGraph V) (w : V → ℚ) : ℚ := by
  classical
  let s : Finset (Finset V) := Finset.univ.filter fun S ↦ IsClusterSolution G S
  have hne : s.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClusterSolution_empty G⟩⟩
  exact (s.image (setWeight w)).max' (hne.image _)

theorem setWeight_le_maxClusterWeight [Fintype V] {G : SimpleGraph V} {w : V → ℚ} {S : Finset V}
    (hS : IsClusterSolution G S) : setWeight w S ≤ maxClusterWeight G w := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)

theorem exists_optimal_clusterSolution [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    ∃ S : Finset V, IsClusterSolution G S ∧ setWeight w S = maxClusterWeight G w := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.univ.filter fun S : Finset V ↦ IsClusterSolution G S).image (setWeight w))
    (Finset.Nonempty.image
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClusterSolution_empty G⟩⟩ _)
  obtain ⟨S, hS, hwS⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hwS⟩

theorem maxClusterWeight_nonneg [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    0 ≤ maxClusterWeight G w := by
  simpa using setWeight_le_maxClusterWeight (G := G) (w := w) (isClusterSolution_empty G)

/-- Minimum weight of a cluster vertex deletion set `D` of `G` (a set whose deletion leaves a
cluster graph). -/
noncomputable def minClusterDeletionWeight [Fintype V] (G : SimpleGraph V) (w : V → ℚ) : ℚ := by
  classical
  let s : Finset (Finset V) :=
    Finset.univ.filter fun D ↦ IsClusterGraph (G.induce (D : Set V)ᶜ)
  have hne : s.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isClusterGraph_iff_adj_trans.mpr fun a _ _ _ _ ↦ by
      exact (a.2 (Finset.mem_univ a.1)).elim⟩⟩
  exact (s.image (setWeight w)).min' (hne.image _)

private lemma isClusterSolution_compl_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} : IsClusterSolution G Dᶜ ↔ IsClusterGraph (G.induce (D : Set V)ᶜ) := by
  rw [IsClusterSolution, Finset.coe_compl]

theorem minClusterDeletionWeight_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → ℚ}
    {D : Finset V} (hD : IsClusterSolution G Dᶜ) :
    minClusterDeletionWeight G w ≤ setWeight w D := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClusterSolution_compl_iff.mp hD⟩, rfl⟩)

theorem exists_optimal_clusterDeletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℚ) :
    ∃ D : Finset V, IsClusterSolution G Dᶜ ∧ setWeight w D = minClusterDeletionWeight G w := by
  classical
  let s : Finset (Finset V) :=
    Finset.univ.filter fun D ↦ IsClusterGraph (G.induce (D : Set V)ᶜ)
  have hne : s.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isClusterGraph_iff_adj_trans.mpr fun a _ _ _ _ ↦ by
      exact (a.2 (Finset.mem_univ a.1)).elim⟩⟩
  have hmem := Finset.min'_mem (s.image (setWeight w)) (hne.image _)
  obtain ⟨D, hD, hwD⟩ := Finset.mem_image.mp hmem
  exact ⟨D, isClusterSolution_compl_iff.mpr (Finset.mem_filter.mp hD).2, hwD⟩

/-- Duality between cluster vertex deletion and maximum-weight induced cluster subgraph:
`cvd(G, w) + ψ(G, w) = w(V(G))`. -/
theorem minClusterDeletionWeight_add_maxClusterWeight [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    minClusterDeletionWeight G w + maxClusterWeight G w = setWeight w Finset.univ := by
  classical
  obtain ⟨S, hS, hwS⟩ := exists_optimal_clusterSolution G w
  obtain ⟨D, hD, hwD⟩ := exists_optimal_clusterDeletion G w
  have hle1 : minClusterDeletionWeight G w + maxClusterWeight G w ≤ setWeight w Finset.univ := by
    have h1 := minClusterDeletionWeight_le (G := G) (w := w) (D := Sᶜ) (by simpa using hS)
    have h2 := setWeight_compl_add w S
    linarith
  have hle2 : setWeight w Finset.univ ≤ minClusterDeletionWeight G w + maxClusterWeight G w := by
    have h1 := setWeight_le_maxClusterWeight (G := G) (w := w) hD
    have h2 := setWeight_compl_add w D
    linarith
  exact le_antisymm hle1 hle2

/-- Maximum weight `g(X)` of a cluster solution of `G` in which `X` appears as a cluster
(returns `0` if no such solution exists, e.g. if `X` is not a clique). -/
noncomputable def clusterWeightWith [Fintype V] (G : SimpleGraph V) (w : V → ℚ) (X : Finset V) :
    ℚ := by
  classical
  let s : Finset (Finset V) := Finset.univ.filter fun S ↦ IsClusterSolutionWith G X S
  exact if h : s.Nonempty then (s.image (setWeight w)).max' (h.image _) else 0

theorem setWeight_le_clusterWeightWith [Fintype V] {G : SimpleGraph V} {w : V → ℚ}
    {X S : Finset V} (hS : IsClusterSolutionWith G X S) :
    setWeight w S ≤ clusterWeightWith G w X := by
  classical
  have hne : (Finset.univ.filter fun T ↦ IsClusterSolutionWith G X T).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  simp only [clusterWeightWith, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)

theorem exists_optimal_clusterSolutionWith [Fintype V] {G : SimpleGraph V} (w : V → ℚ)
    {X : Finset V} (hX : G.IsClique (X : Set V)) :
    ∃ S : Finset V, IsClusterSolutionWith G X S ∧ setWeight w S = clusterWeightWith G w X := by
  classical
  have hne : (Finset.univ.filter fun T ↦ IsClusterSolutionWith G X T).Nonempty :=
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClusterSolutionWith_self hX⟩⟩
  simp only [clusterWeightWith, hne, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.univ.filter fun T ↦ IsClusterSolutionWith G X T).image (setWeight w))
    (hne.image _)
  obtain ⟨S, hS, hwS⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hwS⟩

theorem clusterWeightWith_empty [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    clusterWeightWith G w ∅ = maxClusterWeight G w := by
  classical
  obtain ⟨S₁, hS₁, hw₁⟩ := exists_optimal_clusterSolutionWith w (G := G) (X := ∅) (by simp)
  obtain ⟨S₂, hS₂, hw₂⟩ := exists_optimal_clusterSolution G w
  have h1 : clusterWeightWith G w ∅ ≤ maxClusterWeight G w := by
    rw [← hw₁]; exact setWeight_le_maxClusterWeight hS₁.1
  have h2 : maxClusterWeight G w ≤ clusterWeightWith G w ∅ := by
    rw [← hw₂]; exact setWeight_le_clusterWeightWith (isClusterSolutionWith_empty_iff.mpr hS₂)
  exact le_antisymm h1 h2

/-- Maximum weight of a cluster solution contained in a subset `U ⊆ V`, i.e., `ψ(G[U], w)`. -/
noncomputable def maxClusterWeightOn (G : SimpleGraph V) (w : V → ℚ) (U : Finset V) : ℚ :=
  maxClusterWeight (G.induce (U : Set V)) (fun v ↦ w v.1)

/-- Maximum weight of a clique contained in a subset `U ⊆ V`, i.e., `ω(G[U], w)`. -/
noncomputable def maxCliqueWeightOn (G : SimpleGraph V) (w : V → ℚ) (U : Finset V) : ℚ :=
  maxCliqueWeight (G.induce (U : Set V)) (fun v ↦ w v.1)

theorem setWeight_le_maxClusterWeightOn {G : SimpleGraph V} {w : V → ℚ} {U S : Finset V}
    (hSU : S ⊆ U) (hS : IsClusterSolution G S) :
    setWeight w S ≤ maxClusterWeightOn G w U := by
  classical
  let S' : Finset (U : Set V) := S.subtype (· ∈ U)
  have hS' : IsClusterSolution (G.induce (U : Set V)) S' := by
    rw [isClusterSolution_iff] at hS ⊢
    intro a b c ha hb hc hab hbc
    rcases hS (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) (Finset.mem_subtype.mp hc)
      hab hbc with heq | hadj
    · exact .inl (Subtype.ext heq)
    · exact .inr hadj
  have hwt : setWeight (fun v : (U : Set V) ↦ w v.1) S' = setWeight w S := by
    simp only [setWeight, S']
    refine Finset.sum_bij (fun a _ ↦ a.1) (fun a ha ↦ Finset.mem_subtype.mp ha)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hSU hb⟩, Finset.mem_subtype.mpr hb, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hwt, maxClusterWeightOn]
  exact setWeight_le_maxClusterWeight hS'

theorem exists_optimal_clusterSolutionOn (G : SimpleGraph V) (w : V → ℚ) (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ IsClusterSolution G S ∧
      setWeight w S = maxClusterWeightOn G w U := by
  classical
  obtain ⟨S', hS', hwS'⟩ := exists_optimal_clusterSolution (G.induce (U : Set V)) (fun v ↦ w v.1)
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSU : S ⊆ U := by
    intro x hx
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact hv
  have hS : IsClusterSolution G S := by
    rw [isClusterSolution_iff] at hS' ⊢
    intro a b c ha hb hc hab hbc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
    rcases hS' ha' hb' hc' hab hbc with heq | hadj
    · exact .inl (congrArg Subtype.val heq)
    · exact .inr hadj
  refine ⟨S, hSU, hS, ?_⟩
  rw [maxClusterWeightOn, ← hwS', setWeight_map]; rfl

theorem setWeight_le_maxCliqueWeightOn {G : SimpleGraph V} {w : V → ℚ} {U C : Finset V}
    (hCU : C ⊆ U) (hC : G.IsClique (C : Set V)) :
    setWeight w C ≤ maxCliqueWeightOn G w U := by
  classical
  let C' : Finset (U : Set V) := C.subtype (· ∈ U)
  have hC' : (G.induce (U : Set V)).IsClique (C' : Set (U : Set V)) := by
    intro a ha b hb hne
    exact hC (Finset.mem_subtype.mp (Finset.mem_coe.mp ha))
      (Finset.mem_subtype.mp (Finset.mem_coe.mp hb)) (Subtype.coe_ne_coe.mpr hne)
  have hwt : setWeight (fun v : (U : Set V) ↦ w v.1) C' = setWeight w C := by
    simp only [setWeight, C']
    refine Finset.sum_bij (fun a _ ↦ a.1) (fun a ha ↦ Finset.mem_subtype.mp ha)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hCU hb⟩, Finset.mem_subtype.mpr hb, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hwt, maxCliqueWeightOn]
  exact setWeight_le_maxCliqueWeight hC'

theorem exists_optimal_cliqueOn (G : SimpleGraph V) (w : V → ℚ) (U : Finset V) :
    ∃ C : Finset V, C ⊆ U ∧ G.IsClique (C : Set V) ∧
      setWeight w C = maxCliqueWeightOn G w U := by
  classical
  obtain ⟨C', hC', hwC'⟩ := exists_optimal_clique (G.induce (U : Set V)) (fun v ↦ w v.1)
  let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact hv
  have hC : G.IsClique (C : Set V) := by
    intro a ha b hb hne
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact hC' ha' hb' (fun h ↦ hne (congrArg Subtype.val h))
  refine ⟨C, hCU, hC, ?_⟩
  rw [maxCliqueWeightOn, ← hwC', setWeight_map]; rfl

theorem maxClusterWeightOn_univ [Fintype V] (G : SimpleGraph V) (w : V → ℚ) :
    maxClusterWeightOn G w Finset.univ = maxClusterWeight G w := by
  obtain ⟨S₁, -, hS₁, hw₁⟩ := exists_optimal_clusterSolutionOn G w Finset.univ
  obtain ⟨S₂, hS₂, hw₂⟩ := exists_optimal_clusterSolution G w
  exact le_antisymm (hw₁ ▸ setWeight_le_maxClusterWeight hS₁)
    (hw₂ ▸ setWeight_le_maxClusterWeightOn (Finset.subset_univ S₂) hS₂)

@[simp]
theorem maxClusterWeightOn_empty (G : SimpleGraph V) (w : V → ℚ) :
    maxClusterWeightOn G w ∅ = 0 := by
  obtain ⟨S, hSsub, _, hw⟩ := exists_optimal_clusterSolutionOn G w ∅
  rw [Finset.subset_empty.mp hSsub, setWeight_empty] at hw
  exact hw.symm

theorem maxClusterWeightOn_mono {G : SimpleGraph V} (w : V → ℚ) {U₁ U₂ : Finset V}
    (hsub : U₁ ⊆ U₂) : maxClusterWeightOn G w U₁ ≤ maxClusterWeightOn G w U₂ := by
  obtain ⟨S, hSU₁, hS, hw⟩ := exists_optimal_clusterSolutionOn G w U₁
  rw [← hw]
  exact setWeight_le_maxClusterWeightOn (hSU₁.trans hsub) hS

/-- For any clique `X`, `g(X) = w(X) + ψ(G - N[X])`. -/
theorem clusterWeightWith_eq_add_maxClusterWeightOn [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℚ) {X : Finset V} (hX : G.IsClique (X : Set V)) :
    clusterWeightWith G w X =
      setWeight w X + maxClusterWeightOn G w (Finset.univ \ closedNeighborFinset G X) := by
  obtain ⟨S, hS, hwS⟩ := exists_optimal_clusterSolutionWith w hX
  obtain ⟨T, hTsub, hTsol, hwT⟩ :=
    exists_optimal_clusterSolutionOn G w (Finset.univ \ closedNeighborFinset G X)
  have hle1 : clusterWeightWith G w X ≤
      setWeight w X + maxClusterWeightOn G w (Finset.univ \ closedNeighborFinset G X) := by
    have hSX_sub : S \ X ⊆ Finset.univ \ closedNeighborFinset G X := by
      intro v hv
      obtain ⟨hvS, hvX⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvN ↦ ?_⟩
      rcases mem_closedNeighborFinset.mp hvN with h | ⟨u, huX, hadj⟩
      · exact hvX h
      · exact hvX ((isClusterSolutionWith_iff.mp hS).2.2 u huX v hvS hadj)
    have hSX_sol : IsClusterSolution G (S \ X) := hS.1.subset Finset.sdiff_subset
    have hwt : setWeight w S = setWeight w X + setWeight w (S \ X) := by
      have := setWeight_sdiff_add_inter w S X
      rw [Finset.inter_eq_right.mpr hS.2.1] at this
      linarith
    rw [← hwS, hwt]
    linarith [setWeight_le_maxClusterWeightOn (w := w) hSX_sub hSX_sol]
  have hle2 : setWeight w X + maxClusterWeightOn G w (Finset.univ \ closedNeighborFinset G X) ≤
      clusterWeightWith G w X := by
    have hdisj : Disjoint X T := Finset.disjoint_left.mpr fun v hvX hvT ↦
      (Finset.mem_sdiff.mp (hTsub hvT)).2 (subset_closedNeighborFinset G X hvX)
    have hno : ∀ u ∈ X, ∀ v ∈ T, ¬ G.Adj u v := fun u huX v hvT hadj ↦
      (Finset.mem_sdiff.mp (hTsub hvT)).2 (mem_closedNeighborFinset.mpr (.inr ⟨u, huX, hadj⟩))
    have hXT : IsClusterSolutionWith G X (X ∪ T) := by
      refine isClusterSolutionWith_iff.mpr
        ⟨(IsClusterSolution.of_isClique hX).union_of_no_edges hTsol hno,
          Finset.subset_union_left, fun u huX v hvXT hadj ↦ ?_⟩
      rcases Finset.mem_union.mp hvXT with hvX | hvT
      · exact hvX
      · exact (hno u huX v hvT hadj).elim
    have hwt : setWeight w (X ∪ T) = setWeight w X + setWeight w T :=
      setWeight_union_of_disjoint w hdisj
    linarith [setWeight_le_clusterWeightWith (w := w) hXT]
  exact le_antisymm hle1 hle2

/-- Additivity of `ψ` across a finite family of pairwise disjoint vertex subsets with no cross
edges. -/
theorem maxClusterWeightOn_biUnion_of_no_edges [DecidableEq V] {ι : Type*}
    {G : SimpleGraph V} (w : V → ℚ) {s : Finset ι} {f : ι → Finset V}
    (hdisj : (s : Set ι).PairwiseDisjoint f)
    (hno : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ f i, ∀ v ∈ f j, ¬ G.Adj u v) :
    maxClusterWeightOn G w (s.biUnion f) = ∑ i ∈ s, maxClusterWeightOn G w (f i) := by
  obtain ⟨S, hSsub, hSsol, hwS⟩ := exists_optimal_clusterSolutionOn G w (s.biUnion f)
  have hle1 : maxClusterWeightOn G w (s.biUnion f) ≤ ∑ i ∈ s, maxClusterWeightOn G w (f i) := by
    have hpart : S = s.biUnion fun i ↦ S ∩ f i := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun hv ↦ let ⟨i, hi, hvf⟩ := Finset.mem_biUnion.mp (hSsub hv); ⟨i, hi, hv, hvf⟩,
        fun ⟨_, _, hv, _⟩ ↦ hv⟩
    have hpd : (s : Set ι).PairwiseDisjoint fun i ↦ S ∩ f i := fun i hi j hj hne ↦
      (hdisj hi hj hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← hwS, hpart, setWeight_biUnion w s _ hpd]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact setWeight_le_maxClusterWeightOn Finset.inter_subset_right
      (hSsol.subset Finset.inter_subset_left)
  have hle2 : ∑ i ∈ s, maxClusterWeightOn G w (f i) ≤ maxClusterWeightOn G w (s.biUnion f) := by
    choose opt hopt_sub hopt_sol hopt_wt using
      fun i : ι ↦ exists_optimal_clusterSolutionOn G w (f i)
    have hpd : (s : Set ι).PairwiseDisjoint opt := fun i hi j hj hne ↦
      (hdisj hi hj hne).mono (hopt_sub i) (hopt_sub j)
    have hno' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ opt i, ∀ v ∈ opt j, ¬ G.Adj u v :=
      fun i hi j hj hne u hu v hv ↦ hno i hi j hj hne u (hopt_sub i hu) v (hopt_sub j hv)
    have hUsol : IsClusterSolution G (s.biUnion opt) :=
      isClusterSolution_biUnion_of_no_edges (fun i _ ↦ hopt_sol i) hno'
    have hUsub : s.biUnion opt ⊆ s.biUnion f := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i, hi, hopt_sub i hvi⟩
    calc ∑ i ∈ s, maxClusterWeightOn G w (f i)
        = ∑ i ∈ s, setWeight w (opt i) := Finset.sum_congr rfl fun i _ ↦ (hopt_wt i).symm
      _ = setWeight w (s.biUnion opt) := (setWeight_biUnion w s opt hpd).symm
      _ ≤ maxClusterWeightOn G w (s.biUnion f) := setWeight_le_maxClusterWeightOn hUsub hUsol
  exact le_antisymm hle1 hle2

/-- When `U` is a clique in `G`, every cluster solution inside `U` is itself a clique, so
`ψ(G[U], w) = ω(G[U], w)`. -/
theorem maxClusterWeightOn_eq_maxCliqueWeightOn_of_isClique {G : SimpleGraph V} (w : V → ℚ)
    {U : Finset V} (hU : G.IsClique (U : Set V)) :
    maxClusterWeightOn G w U = maxCliqueWeightOn G w U := by
  obtain ⟨S, hSU, _, hwS⟩ := exists_optimal_clusterSolutionOn G w U
  obtain ⟨C, hCU, hC, hwC⟩ := exists_optimal_cliqueOn G w U
  have h1 : maxClusterWeightOn G w U ≤ maxCliqueWeightOn G w U := by
    rw [← hwS]
    exact setWeight_le_maxCliqueWeightOn hSU (hU.subset (Finset.coe_subset.mpr hSU))
  have h2 : maxCliqueWeightOn G w U ≤ maxClusterWeightOn G w U := by
    rw [← hwC]
    exact setWeight_le_maxClusterWeightOn hCU (IsClusterSolution.of_isClique hC)
  exact le_antisymm h1 h2

/-- When `U` is a clique and all weights on `U` are nonnegative,
`ψ(G[U], w) = ω(G[U], w) = w(U)`. -/
theorem maxClusterWeightOn_eq_setWeight_of_isClique_nonneg {G : SimpleGraph V}
    {w : V → ℚ} {U : Finset V} (hU : G.IsClique (U : Set V))
    (hw : ∀ v ∈ U, 0 ≤ w v) : maxClusterWeightOn G w U = setWeight w U := by
  obtain ⟨S, hSU, _, hwS⟩ := exists_optimal_clusterSolutionOn G w U
  have hle1 : maxClusterWeightOn G w U ≤ setWeight w U := by
    rw [← hwS]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSU fun v hv _ ↦ hw v hv
  have hle2 : setWeight w U ≤ maxClusterWeightOn G w U :=
    setWeight_le_maxClusterWeightOn Finset.Subset.rfl (IsClusterSolution.of_isClique hU)
  exact le_antisymm hle1 hle2

/-- Scaling all weights by a positive rational `c > 0` scales `maxClusterWeight` by `c`. -/
theorem maxClusterWeight_smul [Fintype V] {G : SimpleGraph V} {w : V → ℚ} {c : ℚ} (hc : 0 < c) :
    maxClusterWeight G (fun v ↦ c * w v) = c * maxClusterWeight G w := by
  have hwt (S : Finset V) : setWeight (fun v ↦ c * w v) S = c * setWeight w S := by
    simp [setWeight, Finset.mul_sum]
  obtain ⟨S₁, hS₁, hw₁⟩ := exists_optimal_clusterSolution G (fun v ↦ c * w v)
  obtain ⟨S₂, hS₂, hw₂⟩ := exists_optimal_clusterSolution G w
  have hle1 : maxClusterWeight G (fun v ↦ c * w v) ≤ c * maxClusterWeight G w := by
    rw [← hw₁, hwt]
    exact mul_le_mul_of_nonneg_left (setWeight_le_maxClusterWeight hS₁) hc.le
  have hle2 : c * maxClusterWeight G w ≤ maxClusterWeight G (fun v ↦ c * w v) := by
    rw [← hw₂, ← hwt]
    exact setWeight_le_maxClusterWeight hS₂
  exact le_antisymm hle1 hle2

/-- Scaling all weights by a positive rational `c > 0` scales `maxClusterWeightOn` by `c`. -/
theorem maxClusterWeightOn_smul {G : SimpleGraph V} {w : V → ℚ} {U : Finset V} {c : ℚ}
    (hc : 0 < c) :
    maxClusterWeightOn G (fun v ↦ c * w v) U = c * maxClusterWeightOn G w U :=
  maxClusterWeight_smul hc

end Optima

section Supermodularity

/-- A rational set function `f : Finset α → ℚ` is *supermodular* if
`f(X) + f(Y) ≤ f(X ∪ Y) + f(X ∩ Y)` for all `X, Y : Finset α`. -/
def IsSupermodular {α : Type*} [DecidableEq α] (f : Finset α → ℚ) : Prop :=
  ∀ X Y : Finset α, f X + f Y ≤ f (X ∪ Y) + f (X ∩ Y)

theorem isSupermodular_iff {α : Type*} [DecidableEq α] {f : Finset α → ℚ} :
    IsSupermodular f ↔ ∀ X Y : Finset α, f X + f Y ≤ f (X ∪ Y) + f (X ∩ Y) :=
  Iff.rfl

/-- `f` is supermodular if and only if `-f` is submodular in `Cslib.Algorithms.Lean.Submodular`. -/
theorem isSupermodular_iff_isSubmodular_neg {α : Type*} [DecidableEq α] {f : Finset α → ℚ} :
    IsSupermodular f ↔ Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun X ↦ -f X) := by
  constructor
  · intro hf X Y
    have := hf X Y
    linarith
  · intro hf X Y
    have := hf X Y
    linarith

/-- `f` is supermodular if and only if `-f` is submodular in `TauCeti.IsSubmodular`. -/
theorem isSupermodular_iff_tauCeti_isSubmodular_neg {α : Type*} [DecidableEq α]
    {f : Finset α → ℚ} :
    IsSupermodular f ↔ TauCeti.IsSubmodular (fun X : Finset α ↦ -f X) := by
  rw [TauCeti.isSubmodular_def]
  constructor
  · intro hf X Y
    have := hf X Y
    change -f (X ∪ Y) + -f (X ∩ Y) ≤ -f X + -f Y
    linarith
  · intro hf X Y
    have h : -f (X ∪ Y) + -f (X ∩ Y) ≤ -f X + -f Y := hf X Y
    linarith

end Supermodularity

end Papers.arxiv_2604_20457
