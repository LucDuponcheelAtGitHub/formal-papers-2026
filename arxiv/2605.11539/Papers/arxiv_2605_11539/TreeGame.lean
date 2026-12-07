module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.Basic

import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# The $d$-ary Tree, Parity Isoperimetry, and Rooted Animal Bounds

This module formalizes the combinatorial tree foundations of the noisy min-max game on the
infinite $d$-ary tree $\mathbb{T}_d$ studied by Angel, Ray, and Spinka (`arXiv:2605.11539v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.TreeVertex`, `treeRoot`, `vertexHeight`, `treeChild`, `treeChildren`,
  `IsEvenVertex`, `IsOddVertex`, `treeLevel`, `treeBall`, `dAryTreeGraph`, `isTree_dAryTreeGraph`:
  the infinite $d$-ary tree $\mathbb{T}_d$ as a `SimpleGraph` and its tree structure.
* `Papers.arxiv_2605_11539.childBoundary`, `extVertexBoundary`, `compTopmost`,
  `evenTopCompCount`, `oddTopCompCount`: child boundary $\partial^* A$, external vertex boundary
  $\partial A$, and component topmost-vertex parity counts $k_{\mathrm{e}}, k_{\mathrm{o}}$.
* `Papers.arxiv_2605_11539.card_childBoundary_even`, `card_childBoundary_odd`,
  `card_extVertexBoundary_even_of_connected`, `card_extVertexBoundary_odd_of_connected`,
  `card_childBoundary_even_ge`, `card_childBoundary_odd_ge`: parity-isoperimetric identities and
  inequalities on $\mathbb{T}_d$.
* `Papers.arxiv_2605_11539.rootedConnectedFinsets`, `card_rootedConnectedFinsets_le`:
  rooted connected subsets of $\mathbb{T}_d$ of size $k$ and the $(e d)^k$ counting bound.

## Source correspondence

* Section 1 & Section 1.2 (`minmax_tree.tex`, lines 43–61, 229–238): the infinite $d$-ary tree
  $\mathbb{T}_d$, vertex levels, parity, and finite balls $B_m$.
* Section 4 (`minmax_tree.tex`, line 579) & Section 4.3 (`minmax_tree.tex`, lines 762–809):
  rooted connected animal bound $(ed)^k$ and the parity-isoperimetric lemmas (`lem:parity-iso`,
  `lem:parity-iso*`, `lem:parity-iso**`) on $\mathbb{T}_d$.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2605_11539

/-! ### 1. The Infinite $d$-ary Tree and its `SimpleGraph` Structure -/

/-- A vertex of the infinite $d$-ary tree $\mathbb{T}_d$, represented as the finite word of child
indices along the path from the root. -/
abbrev TreeVertex (d : ℕ) : Type := List (Fin d)

/-- The root vertex $\rho$ of $\mathbb{T}_d$. -/
def treeRoot (d : ℕ) : TreeVertex d := []

theorem treeRoot_def (d : ℕ) : treeRoot d = [] := by rfl

/-- The height (distance from the root) $|v|$ of a vertex $v \in \mathbb{T}_d$. -/
def vertexHeight {d : ℕ} (v : TreeVertex d) : ℕ := v.length

theorem vertexHeight_def {d : ℕ} (v : TreeVertex d) : vertexHeight v = v.length := by rfl

@[simp, grind =]
theorem vertexHeight_treeRoot (d : ℕ) : vertexHeight (treeRoot d) = 0 := by rfl

theorem eq_treeRoot_iff_vertexHeight_eq_zero {d : ℕ} {v : TreeVertex d} :
    v = treeRoot d ↔ vertexHeight v = 0 := by
  simp [treeRoot_def, vertexHeight_def]

/-- The $i$-th child of $v \in \mathbb{T}_d$, obtained by appending $i$ to the address of $v$. -/
def treeChild {d : ℕ} (v : TreeVertex d) (i : Fin d) : TreeVertex d := v ++ [i]

theorem treeChild_def {d : ℕ} (v : TreeVertex d) (i : Fin d) : treeChild v i = v ++ [i] := by rfl

@[simp, grind =]
theorem vertexHeight_treeChild {d : ℕ} (v : TreeVertex d) (i : Fin d) :
    vertexHeight (treeChild v i) = vertexHeight v + 1 := by
  simp [vertexHeight, treeChild]

theorem treeChild_ne_treeRoot {d : ℕ} (v : TreeVertex d) (i : Fin d) :
    treeChild v i ≠ treeRoot d := by
  simp [treeChild, treeRoot]

theorem treeChild_injective {d : ℕ} (v : TreeVertex d) : Function.Injective (treeChild v) := by
  intro i j h
  simpa [treeChild] using h

theorem treeChild_inj {d : ℕ} {u v : TreeVertex d} {i j : Fin d} :
    treeChild u i = treeChild v j ↔ u = v ∧ i = j := by
  simp [treeChild]

/-- Every non-root vertex $v \neq \rho$ is uniquely of the form `treeChild u i`. -/
theorem eq_treeChild_of_ne_treeRoot {d : ℕ} {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    ∃ u : TreeVertex d, ∃ i : Fin d, v = treeChild u i := by
  have hv' : v ≠ [] := by simpa [treeRoot_def] using hv
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hv') with ⟨i, u', hu'⟩
  refine ⟨u'.reverse, i, ?_⟩
  have hrev := congrArg List.reverse hu'
  simpa [treeChild] using hrev

/-- The parent of a vertex $v \in \mathbb{T}_d$ (mapping the root to itself). -/
def treeParent {d : ℕ} (v : TreeVertex d) : TreeVertex d := v.dropLast

theorem treeParent_def {d : ℕ} (v : TreeVertex d) : treeParent v = v.dropLast := by rfl

@[simp, grind =]
theorem treeParent_treeRoot (d : ℕ) : treeParent (treeRoot d) = treeRoot d := by rfl

@[simp, grind =]
theorem treeParent_treeChild {d : ℕ} (v : TreeVertex d) (i : Fin d) :
    treeParent (treeChild v i) = v := by
  simp [treeParent, treeChild]

theorem vertexHeight_treeParent {d : ℕ} {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    vertexHeight (treeParent v) + 1 = vertexHeight v := by
  obtain ⟨u, i, rfl⟩ := eq_treeChild_of_ne_treeRoot hv
  simp

theorem exists_treeChild_treeParent {d : ℕ} {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    ∃ i : Fin d, v = treeChild (treeParent v) i := by
  obtain ⟨u, i, rfl⟩ := eq_treeChild_of_ne_treeRoot hv
  exact ⟨i, by simp⟩

/-- The finite set $N(v)$ of children of $v \in \mathbb{T}_d$. -/
def treeChildren {d : ℕ} (v : TreeVertex d) : Finset (TreeVertex d) :=
  Finset.univ.image (treeChild v)

theorem treeChildren_def {d : ℕ} (v : TreeVertex d) :
    treeChildren v = Finset.univ.image (treeChild v) := by rfl

@[simp, grind =]
theorem mem_treeChildren_iff {d : ℕ} {v u : TreeVertex d} :
    u ∈ treeChildren v ↔ ∃ i : Fin d, u = treeChild v i := by
  simp [treeChildren, eq_comm]

@[simp, grind =]
theorem card_treeChildren {d : ℕ} (v : TreeVertex d) : (treeChildren v).card = d := by
  rw [treeChildren, Finset.card_image_of_injective _ (treeChild_injective v), Finset.card_univ,
    Fintype.card_fin]

theorem treeRoot_notMem_treeChildren {d : ℕ} (v : TreeVertex d) :
    treeRoot d ∉ treeChildren v := by
  rw [mem_treeChildren_iff]
  rintro ⟨i, hi⟩
  exact treeChild_ne_treeRoot v i hi.symm

theorem treeParent_of_mem_treeChildren {d : ℕ} {v u : TreeVertex d} (hu : u ∈ treeChildren v) :
    treeParent u = v := by
  rcases mem_treeChildren_iff.mp hu with ⟨i, rfl⟩
  exact treeParent_treeChild v i

theorem disjoint_treeChildren {d : ℕ} {u v : TreeVertex d} (huv : u ≠ v) :
    Disjoint (treeChildren u) (treeChildren v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases mem_treeChildren_iff.mp hwu with ⟨i, rfl⟩
  rcases mem_treeChildren_iff.mp hwv with ⟨j, hj⟩
  exact huv (treeChild_inj.mp hj).1

/-- A vertex $v \in \mathbb{T}_d$ is even if its height $|v|$ is even. -/
def IsEvenVertex {d : ℕ} (v : TreeVertex d) : Prop := Even (vertexHeight v)

@[simp, grind =]
theorem isEvenVertex_iff {d : ℕ} {v : TreeVertex d} :
    IsEvenVertex v ↔ Even (vertexHeight v) := by rfl

/-- A vertex $v \in \mathbb{T}_d$ is odd if its height $|v|$ is odd. -/
def IsOddVertex {d : ℕ} (v : TreeVertex d) : Prop := Odd (vertexHeight v)

@[simp, grind =]
theorem isOddVertex_iff {d : ℕ} {v : TreeVertex d} :
    IsOddVertex v ↔ Odd (vertexHeight v) := by rfl

instance instDecidablePredIsEvenVertex (d : ℕ) : DecidablePred (@IsEvenVertex d) :=
  fun v ↦ by
    rw [isEvenVertex_iff]
    infer_instance

instance instDecidablePredIsOddVertex (d : ℕ) : DecidablePred (@IsOddVertex d) :=
  fun v ↦ by
    rw [isOddVertex_iff]
    infer_instance

theorem isEvenVertex_treeRoot (d : ℕ) : IsEvenVertex (treeRoot d) := by
  simp [IsEvenVertex]

theorem not_isOddVertex_treeRoot (d : ℕ) : ¬IsOddVertex (treeRoot d) := by
  simp [IsOddVertex]

theorem not_isEvenVertex_iff {d : ℕ} {v : TreeVertex d} :
    ¬IsEvenVertex v ↔ IsOddVertex v :=
  Nat.not_even_iff_odd

theorem not_isOddVertex_iff {d : ℕ} {v : TreeVertex d} :
    ¬IsOddVertex v ↔ IsEvenVertex v :=
  Nat.not_odd_iff_even

theorem isEvenVertex_or_isOddVertex {d : ℕ} (v : TreeVertex d) :
    IsEvenVertex v ∨ IsOddVertex v :=
  Nat.even_or_odd (vertexHeight v)

theorem isEvenVertex_treeChild_iff {d : ℕ} {v : TreeVertex d} {i : Fin d} :
    IsEvenVertex (treeChild v i) ↔ IsOddVertex v := by
  simp [IsEvenVertex, IsOddVertex, Nat.even_add_one, ← Nat.not_even_iff_odd]

theorem isOddVertex_treeChild_iff {d : ℕ} {v : TreeVertex d} {i : Fin d} :
    IsOddVertex (treeChild v i) ↔ IsEvenVertex v := by
  simp [IsEvenVertex, IsOddVertex, Nat.odd_add_one, ← Nat.not_odd_iff_even]

/-- Level $L_m$ of $\mathbb{T}_d$, consisting of all vertices at height $m$. -/
def treeLevel (d : ℕ) : ℕ → Finset (TreeVertex d)
  | 0 => {treeRoot d}
  | m + 1 => (treeLevel d m).biUnion treeChildren

@[simp, grind =]
theorem treeLevel_zero (d : ℕ) : treeLevel d 0 = {treeRoot d} := by rfl

theorem treeLevel_succ (d m : ℕ) :
    treeLevel d (m + 1) = (treeLevel d m).biUnion treeChildren := by rfl

@[simp, grind =]
theorem mem_treeLevel_iff {d m : ℕ} {v : TreeVertex d} :
    v ∈ treeLevel d m ↔ vertexHeight v = m := by
  induction m generalizing v with
  | zero =>
    rw [treeLevel_zero, Finset.mem_singleton, eq_treeRoot_iff_vertexHeight_eq_zero]
  | succ m ih =>
    rw [treeLevel_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hv⟩
      rcases mem_treeChildren_iff.mp hv with ⟨i, rfl⟩
      rw [vertexHeight_treeChild, ih.mp hu]
    · intro hv
      have hne : v ≠ treeRoot d := by
        rw [ne_eq, eq_treeRoot_iff_vertexHeight_eq_zero, hv]
        exact Nat.succ_ne_zero m
      obtain ⟨u, i, rfl⟩ := eq_treeChild_of_ne_treeRoot hne
      have hu : vertexHeight u = m := by simpa using hv
      exact ⟨u, ih.mpr hu, mem_treeChildren_iff.mpr ⟨i, rfl⟩⟩

@[simp, grind =]
theorem card_treeLevel (d m : ℕ) : (treeLevel d m).card = d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [treeLevel_succ, Finset.card_biUnion]
    · simp [ih, pow_succ]
    · intro u _ v _ huv
      exact disjoint_treeChildren huv

/-- The ball $B_m$ of radius $m$ around the root in $\mathbb{T}_d$. -/
def treeBall (d m : ℕ) : Finset (TreeVertex d) :=
  (Finset.range (m + 1)).biUnion (treeLevel d)

theorem treeBall_def (d m : ℕ) :
    treeBall d m = (Finset.range (m + 1)).biUnion (treeLevel d) := by rfl

@[simp, grind =]
theorem mem_treeBall_iff {d m : ℕ} {v : TreeVertex d} :
    v ∈ treeBall d m ↔ vertexHeight v ≤ m := by
  rw [treeBall_def, Finset.mem_biUnion]
  simp

theorem treeRoot_mem_treeBall (d m : ℕ) : treeRoot d ∈ treeBall d m := by
  simp

/-- The infinite $d$-ary tree $\mathbb{T}_d$ as a `SimpleGraph`. -/
def dAryTreeGraph (d : ℕ) : SimpleGraph (TreeVertex d) where
  Adj u v := (∃ i : Fin d, v = treeChild u i) ∨ (∃ i : Fin d, u = treeChild v i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    · have := congrArg vertexHeight hi
      simp at this⟩

@[simp, grind =]
theorem dAryTreeGraph_adj_iff {d : ℕ} {u v : TreeVertex d} :
    (dAryTreeGraph d).Adj u v ↔
      (∃ i : Fin d, v = treeChild u i) ∨ (∃ i : Fin d, u = treeChild v i) := by rfl

instance instDecidableRelDAryTreeGraphAdj (d : ℕ) : DecidableRel (dAryTreeGraph d).Adj :=
  fun u v ↦ by
    rw [dAryTreeGraph_adj_iff]
    infer_instance

theorem dAryTreeGraph_adj_treeChild {d : ℕ} (v : TreeVertex d) (i : Fin d) :
    (dAryTreeGraph d).Adj v (treeChild v i) :=
  Or.inl ⟨i, rfl⟩

theorem dAryTreeGraph_adj_treeParent {d : ℕ} {v : TreeVertex d} (hv : v ≠ treeRoot d) :
    (dAryTreeGraph d).Adj (treeParent v) v := by
  obtain ⟨i, hi⟩ := exists_treeChild_treeParent hv
  exact Or.inl ⟨i, hi⟩

theorem dAryTreeGraph_adj_height {d : ℕ} {u v : TreeVertex d}
    (h : (dAryTreeGraph d).Adj u v) :
    vertexHeight v = vertexHeight u + 1 ∨ vertexHeight u = vertexHeight v + 1 := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl (vertexHeight_treeChild u i)
  · exact Or.inr (vertexHeight_treeChild v i)

theorem eq_treeParent_of_adj_of_height_le {d : ℕ} {u v : TreeVertex d}
    (hadj : (dAryTreeGraph d).Adj v u) (hle : vertexHeight u ≤ vertexHeight v) :
    u = treeParent v ∧ v ≠ treeRoot d := by
  rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp at hle
  · exact ⟨(treeParent_treeChild u i).symm, treeChild_ne_treeRoot u i⟩

private theorem reachable_treeRoot {d : ℕ} (v : TreeVertex d) :
    (dAryTreeGraph d).Reachable (treeRoot d) v := by
  induction v using List.reverseRecOn with
  | nil => exact Reachable.refl _
  | append_singleton u i ih =>
    exact ih.trans (Adj.reachable (dAryTreeGraph_adj_treeChild u i))

theorem connected_dAryTreeGraph (d : ℕ) : (dAryTreeGraph d).Connected where
  preconnected u v := (reachable_treeRoot u).symm.trans (reachable_treeRoot v)
  nonempty := ⟨treeRoot d⟩

theorem isAcyclic_dAryTreeGraph (d : ℕ) : (dAryTreeGraph d).IsAcyclic := by
  intro v₀ c hc
  have hsupp : c.support.toFinset.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ :=
    c.support.toFinset.exists_max_image vertexHeight hsupp
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' : (dAryTreeGraph d).Walk w w := c.rotate w hw_supp
  have hc' : c'.IsCycle := hc.rotate hw_supp
  have hnil : ¬c'.Nil := hc'.not_nil
  have hsnd_mem : c'.snd ∈ c.support.toFinset := by
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw_supp]
    exact c'.getVert_mem_support 1
  have hpen_mem : c'.penultimate ∈ c.support.toFinset := by
    rw [List.mem_toFinset, ← Walk.mem_support_rotate_iff c w hw_supp]
    exact c'.getVert_mem_support (c'.length - 1)
  have hsnd := eq_treeParent_of_adj_of_height_le (c'.adj_snd hnil) (hw_max _ hsnd_mem)
  have hpen :=
    eq_treeParent_of_adj_of_height_le (c'.adj_penultimate hnil).symm (hw_max _ hpen_mem)
  exact hc'.snd_ne_penultimate (hsnd.1.trans hpen.1.symm)

/-- The infinite $d$-ary tree $\mathbb{T}_d$ is a tree (connected and acyclic). -/
theorem isTree_dAryTreeGraph (d : ℕ) : (dAryTreeGraph d).IsTree :=
  ⟨connected_dAryTreeGraph d, isAcyclic_dAryTreeGraph d⟩

/-! ### 2. Boundaries, Connected Subsets, Isoperimetry, and Rooted Animal Bound -/

/-- The child boundary $\partial^* A := N(A) \setminus A$ of a finite vertex set $A$. -/
def childBoundary {d : ℕ} (A : Finset (TreeVertex d)) : Finset (TreeVertex d) :=
  A.biUnion treeChildren \ A

theorem childBoundary_def {d : ℕ} (A : Finset (TreeVertex d)) :
    childBoundary A = A.biUnion treeChildren \ A := by rfl

@[simp, grind =]
theorem mem_childBoundary_iff {d : ℕ} {A : Finset (TreeVertex d)} {u : TreeVertex d} :
    u ∈ childBoundary A ↔ u ∉ A ∧ ∃ v ∈ A, u ∈ treeChildren v := by
  simp [childBoundary_def, and_comm]

theorem mem_childBoundary_iff_parent {d : ℕ} {A : Finset (TreeVertex d)} {u : TreeVertex d} :
    u ∈ childBoundary A ↔ u ∉ A ∧ u ≠ treeRoot d ∧ treeParent u ∈ A := by
  rw [mem_childBoundary_iff]
  constructor
  · rintro ⟨huA, v, hvA, huv⟩
    rcases mem_treeChildren_iff.mp huv with ⟨i, rfl⟩
    exact ⟨huA, treeChild_ne_treeRoot v i, by simpa using hvA⟩
  · rintro ⟨huA, hne, hp⟩
    obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
    exact ⟨huA, treeParent u, hp, mem_treeChildren_iff.mpr ⟨i, hi⟩⟩

/-- The external vertex boundary $\partial A := \{u \notin A \mid \exists v \in A, u \sim v\}$. -/
def extVertexBoundary {d : ℕ} (A : Finset (TreeVertex d)) : Finset (TreeVertex d) :=
  childBoundary A ∪ ((A.erase (treeRoot d)).image treeParent \ A)

theorem extVertexBoundary_def {d : ℕ} (A : Finset (TreeVertex d)) :
    extVertexBoundary A = childBoundary A ∪ ((A.erase (treeRoot d)).image treeParent \ A) := by rfl

@[simp, grind =]
theorem mem_extVertexBoundary_iff {d : ℕ} {A : Finset (TreeVertex d)} {u : TreeVertex d} :
    u ∈ extVertexBoundary A ↔ u ∉ A ∧ ∃ v ∈ A, (dAryTreeGraph d).Adj v u := by
  rw [extVertexBoundary_def, Finset.mem_union, mem_childBoundary_iff, Finset.mem_sdiff,
    Finset.mem_image]
  constructor
  · rintro (⟨huA, v, hvA, huv⟩ | ⟨⟨v, hv, rfl⟩, huA⟩)
    · rcases mem_treeChildren_iff.mp huv with ⟨i, rfl⟩
      exact ⟨huA, v, hvA, dAryTreeGraph_adj_treeChild v i⟩
    · rw [Finset.mem_erase] at hv
      exact ⟨huA, v, hv.2, (dAryTreeGraph_adj_treeParent hv.1).symm⟩
  · rintro ⟨huA, v, hvA, hadj⟩
    rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨huA, v, hvA, mem_treeChildren_iff.mpr ⟨i, rfl⟩⟩
    · refine Or.inr ⟨⟨treeChild u i, ?_, treeParent_treeChild u i⟩, huA⟩
      exact Finset.mem_erase.mpr ⟨treeChild_ne_treeRoot u i, hvA⟩

/-- Canonical walk from any prefix `u` (`u <+: v`) down to `v` in `dAryTreeGraph d`. -/
private def prefixWalk {d : ℕ} :
    ∀ (u s : List (Fin d)), (dAryTreeGraph d).Walk u (u ++ s)
  | u, [] => (Walk.nil : (dAryTreeGraph d).Walk u u).copy rfl (by simp)
  | u, i :: s =>
      (Walk.cons (dAryTreeGraph_adj_treeChild u i)
        ((prefixWalk (u ++ [i]) s).copy (treeChild_def u i).symm rfl)).copy
        rfl (by simp [List.append_assoc])

private theorem prefixWalk_length_le {d : ℕ} (u s : List (Fin d)) :
    ∀ w ∈ (prefixWalk u s).support, u.length ≤ w.length := by
  induction s generalizing u with
  | nil =>
    intro w hw
    simp only [prefixWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
  | cons i s ih =>
    intro w hw
    rw [prefixWalk, Walk.support_copy, Walk.support_cons, Walk.support_copy, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact le_rfl
    · exact (Nat.le_succ _).trans (by simpa using ih (u ++ [i]) w hw')

private theorem prefixWalk_isPath {d : ℕ} (u s : List (Fin d)) :
    (prefixWalk u s).IsPath := by
  rw [Walk.isPath_def]
  induction s generalizing u with
  | nil => simp [prefixWalk]
  | cons i s ih =>
    rw [prefixWalk, Walk.support_copy, Walk.support_cons, Walk.support_copy, List.nodup_cons]
    refine ⟨fun hu_mem ↦ ?_, ih (u ++ [i])⟩
    have hle := prefixWalk_length_le (u ++ [i]) s u hu_mem
    simp at hle

/-- The unique path from the root to `v` visits exactly the prefixes of `v`. -/
theorem mem_support_root_path_iff_prefix {d : ℕ} {v w : TreeVertex d}
    {p : (dAryTreeGraph d).Walk (treeRoot d) v} (hp : p.IsPath) :
    w ∈ p.support ↔ w <+: v := by
  let q : (dAryTreeGraph d).Walk (treeRoot d) v :=
    (prefixWalk ([] : List (Fin d)) v).copy (treeRoot_def d).symm (List.nil_append v)
  have hq : q.IsPath := by
    change ((prefixWalk ([] : List (Fin d)) v).copy _ _).IsPath
    rw [Walk.isPath_copy]
    exact prefixWalk_isPath [] v
  have hpq : p = q :=
    Subtype.ext_iff.mp ((isAcyclic_dAryTreeGraph d).subsingleton_path (treeRoot d) v |>.elim
      ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq]
  change w ∈ ((prefixWalk ([] : List (Fin d)) v).copy _ _).support ↔ w <+: v
  rw [Walk.support_copy]
  suffices ∀ (u s : List (Fin d)), w ∈ (prefixWalk u s).support ↔ u <+: w ∧ w <+: u ++ s by
    simpa [List.nil_prefix] using this [] v
  intro u s
  induction s generalizing u with
  | nil =>
    simp only [prefixWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton, List.append_nil]
    exact ⟨fun h ↦ h ▸ ⟨List.prefix_rfl, List.prefix_rfl⟩,
      fun ⟨h1, h2⟩ ↦ h2.eq_of_length (le_antisymm h2.length_le h1.length_le)⟩
  | cons i s ih =>
    rw [prefixWalk, Walk.support_copy, Walk.support_cons, Walk.support_copy, List.mem_cons,
      ih (u ++ [i])]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨List.prefix_rfl, ⟨i :: s, rfl⟩⟩
      · refine ⟨(List.prefix_append u [i]).trans h1, ?_⟩
        simpa [List.append_assoc] using h2
    · rintro ⟨⟨t, rfl⟩, h2⟩
      rcases t with _ | ⟨j, t'⟩
      · simp
      · right
        have hj : j = i := by
          have h2' : j :: t' <+: i :: s := by
            simpa [List.append_assoc] using (List.prefix_append_right_inj u).mp h2
          exact (List.cons_prefix_cons.mp h2').1
        subst hj
        refine ⟨⟨t', by simp [List.append_assoc]⟩, ?_⟩
        simpa [List.append_assoc] using h2

/-- If two vertices in an induced subgraph `induce A` are joined by a walk in `induce A`, then
every vertex along the unique path between them in `dAryTreeGraph d` belongs to `A`. -/
theorem mem_of_reachable_induce {d : ℕ} {A : Finset (TreeVertex d)}
    {u v : (A : Set (TreeVertex d))}
    (hreach : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Reachable u v)
    {p : (dAryTreeGraph d).Walk u.1 v.1} (hp : p.IsPath) {w : TreeVertex d}
    (hw : w ∈ p.support) : w ∈ A := by
  classical
  obtain ⟨q_ind⟩ := hreach
  let qA := q_ind.toPath
  let emb : (dAryTreeGraph d).induce (A : Set (TreeVertex d)) ↪g dAryTreeGraph d :=
    SimpleGraph.Embedding.induce (A : Set (TreeVertex d))
  let q : (dAryTreeGraph d).Walk u.1 v.1 := (qA.1.map emb.toHom).copy rfl rfl
  have hq : q.IsPath := by
    change ((qA.1.map emb.toHom).copy rfl rfl).IsPath
    rw [Walk.isPath_copy]
    exact qA.2.map emb.injective
  have hpq : p = q :=
    Subtype.ext_iff.mp
      ((isAcyclic_dAryTreeGraph d).subsingleton_path u.1 v.1 |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq] at hw
  change w ∈ ((qA.1.map emb.toHom).copy rfl rfl).support at hw
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
  rcases hw with ⟨x, _, rfl⟩
  exact x.2

/-- If `A` is connected in `dAryTreeGraph d` and contains the root, then `A` is downward-closed
under taking prefixes (ancestors). -/
theorem prefix_mem_of_connected_of_treeRoot_mem {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected)
    {u v : TreeVertex d} (hv : v ∈ A) (hpref : u <+: v) : u ∈ A := by
  let rA : (A : Set (TreeVertex d)) := ⟨treeRoot d, hroot⟩
  let vA : (A : Set (TreeVertex d)) := ⟨v, hv⟩
  have hreach := hconn.preconnected rA vA
  let p : (dAryTreeGraph d).Walk (treeRoot d) v :=
    (prefixWalk ([] : List (Fin d)) v).copy (treeRoot_def d).symm (List.nil_append v)
  have hp : p.IsPath := by
    change ((prefixWalk ([] : List (Fin d)) v).copy _ _).IsPath
    rw [Walk.isPath_copy]
    exact prefixWalk_isPath [] v
  have hu_supp : u ∈ p.support := (mem_support_root_path_iff_prefix hp).mpr hpref
  exact mem_of_reachable_induce hreach hp hu_supp

theorem treeParent_mem_of_connected_of_treeRoot_mem {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected)
    {v : TreeVertex d} (hv : v ∈ A) : treeParent v ∈ A := by
  by_cases hne : v = treeRoot d
  · subst hne
    simpa using hroot
  · obtain ⟨u, i, rfl⟩ := eq_treeChild_of_ne_treeRoot hne
    rw [treeParent_treeChild]
    exact prefix_mem_of_connected_of_treeRoot_mem hroot hconn hv ⟨[i], rfl⟩

/-- If `A` is connected and contains the root, its external vertex boundary equals its child
boundary: $\partial A = \partial^* A$. -/
theorem extVertexBoundary_eq_childBoundary_of_connected {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected) :
    extVertexBoundary A = childBoundary A := by
  ext u
  rw [extVertexBoundary_def, Finset.mem_union, or_iff_left_iff_imp, Finset.mem_sdiff,
    Finset.mem_image]
  rintro ⟨⟨v, hv, rfl⟩, huA⟩
  rw [Finset.mem_erase] at hv
  exact (huA (treeParent_mem_of_connected_of_treeRoot_mem hroot hconn hv.2)).elim

private noncomputable def compFinset {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    Finset (TreeVertex d) := by
  classical
  exact A.filter (fun v ↦ ∃ hv : v ∈ A,
    ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk ⟨v, hv⟩ = C)

private theorem mem_compFinset_iff {d : ℕ} {A : Finset (TreeVertex d)}
    {C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent}
    {v : TreeVertex d} :
    v ∈ compFinset A C ↔ ∃ hv : v ∈ A,
      ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  simp only [compFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨hv, hC⟩ ↦ ⟨hv, hv, hC⟩⟩

private theorem compFinset_nonempty {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    (compFinset A C).Nonempty := by
  induction C using ConnectedComponent.ind with
  | h x =>
    exact ⟨x.1, mem_compFinset_iff.mpr ⟨x.2, rfl⟩⟩

private theorem existsUnique_topmost_in_comp {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    ∃! u : TreeVertex d, u ∈ compFinset A C ∧ (u = treeRoot d ∨ treeParent u ∉ A) := by
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (compFinset A C).exists_min_image vertexHeight (compFinset_nonempty A C)
  obtain ⟨huA, huC⟩ := mem_compFinset_iff.mp hu_mem
  have hu_top : u = treeRoot d ∨ treeParent u ∉ A := by
    by_cases hroot : u = treeRoot d
    · exact Or.inl hroot
    · refine Or.inr (fun hpA ↦ ?_)
      have hadj : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Adj
          ⟨treeParent u, hpA⟩ ⟨u, huA⟩ := dAryTreeGraph_adj_treeParent hroot
      have hpC : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk
          ⟨treeParent u, hpA⟩ = C := ConnectedComponent.sound hadj.reachable |>.trans huC
      have hle := hu_min (treeParent u) (mem_compFinset_iff.mpr ⟨hpA, hpC⟩)
      have hlt := vertexHeight_treeParent hroot
      omega
  refine ⟨u, ⟨hu_mem, hu_top⟩, ?_⟩
  rintro v ⟨hv_mem, hv_top⟩
  obtain ⟨hvA, hvC⟩ := mem_compFinset_iff.mp hv_mem
  by_contra hvu
  have hreach : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Reachable
      ⟨u, huA⟩ ⟨v, hvA⟩ := ConnectedComponent.exact (huC.trans hvC.symm)
  obtain ⟨p, hp, _⟩ := (isTree_dAryTreeGraph d).existsUnique_path u v
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨z, hz_mem, hz_max⟩ := p.support.toFinset.exists_max_image vertexHeight hsupp_ne
  have hz_supp : z ∈ p.support := List.mem_toFinset.mp hz_mem
  have hz_end : z = u ∨ z = v := by
    by_contra hnot_end
    push Not at hnot_end
    obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hz_supp
    have hp₁_nnil : ¬p₁.Nil := Walk.not_nil_of_ne hnot_end.1.symm
    have hp₂_nnil : ¬p₂.Nil := Walk.not_nil_of_ne hnot_end.2
    have hadj1 : (dAryTreeGraph d).Adj z p₁.penultimate := (p₁.adj_penultimate hp₁_nnil).symm
    have hadj2 : (dAryTreeGraph d).Adj z p₂.snd := p₂.adj_snd hp₂_nnil
    have hmem1 : p₁.penultimate ∈ p.support := by
      rw [hp_eq]
      exact Walk.support_subset_support_append_left _ _ (p₁.getVert_mem_support (p₁.length - 1))
    have hmem2 : p₂.snd ∈ p.support := by
      rw [hp_eq]
      exact Walk.support_subset_support_append_right _ _ (p₂.getVert_mem_support 1)
    have h1 := eq_treeParent_of_adj_of_height_le hadj1 (hz_max _ (List.mem_toFinset.mpr hmem1))
    have h2 := eq_treeParent_of_adj_of_height_le hadj2 (hz_max _ (List.mem_toFinset.mpr hmem2))
    have heq : p₁.penultimate = p₂.snd := h1.1.trans h2.1.symm
    have hnodup : p.support.Nodup := hp.support_nodup
    rw [hp_eq, Walk.support_append] at hnodup
    have hp₁_mem : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
    have hp₂_tail : p₂.snd ∈ p₂.support.tail := by
      cases p₂ with
      | nil => exact (hp₂_nnil Walk.Nil.nil).elim
      | cons hadj q => simp [Walk.snd]
    rw [List.nodup_append] at hnodup
    exact hnodup.2.2 _ hp₁_mem _ (heq ▸ hp₂_tail) rfl
  have hnil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hvu)
  rcases hz_end with rfl | rfl
  · have hsnd_mem : p.snd ∈ p.support.toFinset :=
      List.mem_toFinset.mpr (p.getVert_mem_support 1)
    have hsnd := eq_treeParent_of_adj_of_height_le (p.adj_snd hnil) (hz_max _ hsnd_mem)
    have hp_in_A : treeParent z ∈ A :=
      hsnd.1 ▸ mem_of_reachable_induce hreach hp (p.getVert_mem_support 1)
    rcases hu_top with hroot | hp_not_A
    · exact hsnd.2 hroot
    · exact hp_not_A hp_in_A
  · have hpen_mem : p.penultimate ∈ p.support.toFinset :=
      List.mem_toFinset.mpr (p.getVert_mem_support (p.length - 1))
    have hpen :=
      eq_treeParent_of_adj_of_height_le (p.adj_penultimate hnil).symm (hz_max _ hpen_mem)
    have hp_in_A : treeParent z ∈ A :=
      hpen.1 ▸ mem_of_reachable_induce hreach hp (p.getVert_mem_support (p.length - 1))
    rcases hv_top with hroot | hp_not_A
    · exact hpen.2 hroot
    · exact hp_not_A hp_in_A

/-- The unique topmost (minimum-height) vertex of a connected component `C` of the subgraph of
$\mathbb{T}_d$ induced by $A$. -/
noncomputable def compTopmost {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    TreeVertex d :=
  (existsUnique_topmost_in_comp A C).choose

theorem compTopmost_mem {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    compTopmost A C ∈ A :=
  (mem_compFinset_iff.mp (existsUnique_topmost_in_comp A C).choose_spec.1.1).1

theorem connectedComponentMk_compTopmost {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk
      ⟨compTopmost A C, compTopmost_mem A C⟩ = C :=
  (mem_compFinset_iff.mp (existsUnique_topmost_in_comp A C).choose_spec.1.1).2

theorem compTopmost_parent_notMem {d : ℕ} (A : Finset (TreeVertex d))
    (C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent) :
    compTopmost A C = treeRoot d ∨ treeParent (compTopmost A C) ∉ A :=
  (existsUnique_topmost_in_comp A C).choose_spec.1.2

theorem compTopmost_eq_iff {d : ℕ} {A : Finset (TreeVertex d)}
    {C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent}
    {u : TreeVertex d} :
    compTopmost A C = u ↔
      ∃ hu : u ∈ A,
        ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk ⟨u, hu⟩ = C ∧
        (u = treeRoot d ∨ treeParent u ∉ A) := by
  constructor
  · rintro rfl
    exact ⟨compTopmost_mem A C, connectedComponentMk_compTopmost A C, compTopmost_parent_notMem A C⟩
  · rintro ⟨hu, hC, htop⟩
    exact ((existsUnique_topmost_in_comp A C).choose_spec.2 u
      ⟨mem_compFinset_iff.mpr ⟨hu, hC⟩, htop⟩).symm

theorem vertexHeight_compTopmost_le {d : ℕ} {A : Finset (TreeVertex d)}
    {C : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent}
    {v : TreeVertex d} (hv : v ∈ A)
    (hC : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk ⟨v, hv⟩ = C) :
    vertexHeight (compTopmost A C) ≤ vertexHeight v := by
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (compFinset A C).exists_min_image vertexHeight (compFinset_nonempty A C)
  obtain ⟨huA, huC⟩ := mem_compFinset_iff.mp hu_mem
  have hu_top : u = treeRoot d ∨ treeParent u ∉ A := by
    by_cases hroot : u = treeRoot d
    · exact Or.inl hroot
    · refine Or.inr (fun hpA ↦ ?_)
      have hadj : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Adj
          ⟨treeParent u, hpA⟩ ⟨u, huA⟩ := dAryTreeGraph_adj_treeParent hroot
      have hpC : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk
          ⟨treeParent u, hpA⟩ = C := ConnectedComponent.sound hadj.reachable |>.trans huC
      have hle := hu_min (treeParent u) (mem_compFinset_iff.mpr ⟨hpA, hpC⟩)
      have hlt := vertexHeight_treeParent hroot
      omega
  have heq : compTopmost A C = u := compTopmost_eq_iff.mpr ⟨huA, huC, hu_top⟩
  rw [heq]
  exact hu_min v (mem_compFinset_iff.mpr ⟨hv, hC⟩)

/-- Number $k_{\mathrm{e}}$ of connected components of $A$ whose topmost element is even. -/
noncomputable def evenTopCompCount {d : ℕ} (A : Finset (TreeVertex d)) : ℕ := by
  classical
  let _ := Fintype.ofFinite ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent
  exact (Finset.univ.filter (fun C ↦ IsEvenVertex (compTopmost A C))).card

/-- Number $k_{\mathrm{o}}$ of connected components of $A$ whose topmost element is odd. -/
noncomputable def oddTopCompCount {d : ℕ} (A : Finset (TreeVertex d)) : ℕ := by
  classical
  let _ := Fintype.ofFinite ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent
  exact (Finset.univ.filter (fun C ↦ IsOddVertex (compTopmost A C))).card

private theorem topCompCount_eq_card_orphan {d : ℕ} (A : Finset (TreeVertex d))
    (P : TreeVertex d → Prop) [DecidablePred P] :
    (by
      classical
      let _ :=
        Fintype.ofFinite ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent
      exact (Finset.univ.filter (fun C ↦ P (compTopmost A C))).card) =
      (A.filter (fun u ↦ P u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card := by
  classical
  let _ := Fintype.ofFinite ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).ConnectedComponent
  refine Finset.card_bij (fun C _ ↦ compTopmost A C) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨compTopmost_mem A C, hC.2, compTopmost_parent_notMem A C⟩
  · intro C₁ _ C₂ _ h
    have h₁ := connectedComponentMk_compTopmost A C₁
    have h₂ := connectedComponentMk_compTopmost A C₂
    rw [← h₁, ← h₂]
    congr 1
    exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_filter] at hu
    let C := ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).connectedComponentMk ⟨u, hu.1⟩
    have htop : compTopmost A C = u := compTopmost_eq_iff.mpr ⟨hu.1, rfl, hu.2.2⟩
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, htop.symm ▸ hu.2.1⟩, htop⟩

private theorem card_childBoundary_parity {d : ℕ} (A : Finset (TreeVertex d))
    (P Q : TreeVertex d → Prop) [DecidablePred P] [DecidablePred Q]
    (hchild : ∀ v i, Q v → P (treeChild v i))
    (hpar : ∀ v i, P (treeChild v i) → Q v) :
    (((childBoundary A).filter P).card : ℤ) =
      (d : ℤ) * ((A.filter Q).card : ℤ) - ((A.filter P).card : ℤ) +
        ((A.filter (fun u ↦ P u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card : ℤ) := by
  classical
  let A_Q := A.filter Q
  let A_P := A.filter P
  let B_P := (childBoundary A).filter P
  let P_in := A_P.filter (fun u ↦ u ≠ treeRoot d ∧ treeParent u ∈ A)
  let P_out := A_P.filter (fun u ↦ u = treeRoot d ∨ treeParent u ∉ A)
  have hpart : A_P.card = P_in.card + P_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [A_P, P_in, P_out, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_filter]
      intro u _ h1 h2
      tauto
  have hbi : (A_Q.biUnion treeChildren).card = d * A_Q.card := by
    rw [Finset.card_biUnion]
    · simp [mul_comm]
    · intro u _ v _ huv
      exact disjoint_treeChildren huv
  have hsplit : A_Q.biUnion treeChildren = B_P ∪ P_in := by
    ext u
    simp only [A_Q, A_P, B_P, P_in, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_filter, mem_childBoundary_iff_parent]
    constructor
    · rintro ⟨v, ⟨hvA, hvQ⟩, huv⟩
      rcases mem_treeChildren_iff.mp huv with ⟨i, rfl⟩
      have huP : P (treeChild v i) := hchild v i hvQ
      by_cases huA : treeChild v i ∈ A
      · exact Or.inr ⟨⟨huA, huP⟩, treeChild_ne_treeRoot v i, by simpa using hvA⟩
      · exact Or.inl ⟨⟨huA, treeChild_ne_treeRoot v i, by simpa using hvA⟩, huP⟩
    · rintro (⟨⟨_, hne, hpA⟩, huP⟩ | ⟨⟨_, huP⟩, hne, hpA⟩) <;>
      · obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
        have hpQ : Q (treeParent u) := hpar _ i (hi ▸ huP)
        exact ⟨treeParent u, ⟨hpA, hpQ⟩, mem_treeChildren_iff.mpr ⟨i, hi⟩⟩
  have hdisj : Disjoint B_P P_in := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_filter, mem_childBoundary_iff] at hu1
    rw [Finset.mem_filter, Finset.mem_filter] at hu2
    exact hu1.1.1 hu2.1.1
  have hcard_bi : B_P.card + P_in.card = d * A_Q.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hbi]
  have hpout : P_out = A.filter (fun u ↦ P u ∧ (u = treeRoot d ∨ treeParent u ∉ A)) := by
    ext u
    simp only [P_out, A_P, Finset.mem_filter]
    tauto
  rw [← hpout]
  change (B_P.card : ℤ) = (d : ℤ) * (A_Q.card : ℤ) - (A_P.card : ℤ) + (P_out.card : ℤ)
  omega

/-- Parity-isoperimetric identity for the even child boundary $\partial^* A \cap \mathrm{Even}$. -/
theorem card_childBoundary_even {d : ℕ} (A : Finset (TreeVertex d)) :
    (((childBoundary A).filter IsEvenVertex).card : ℤ) =
      (d : ℤ) * ((A.filter IsOddVertex).card : ℤ) -
        ((A.filter IsEvenVertex).card : ℤ) + (evenTopCompCount A : ℤ) := by
  have h1 := card_childBoundary_parity A IsEvenVertex IsOddVertex
    (fun v i h ↦ isEvenVertex_treeChild_iff.mpr h)
    (fun v i h ↦ isEvenVertex_treeChild_iff.mp h)
  have h2 := topCompCount_eq_card_orphan A IsEvenVertex
  have h3 : evenTopCompCount A =
      (A.filter (fun u ↦ IsEvenVertex u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card := by
    simpa [evenTopCompCount] using h2
  rw [h3]
  exact h1

/-- Parity-isoperimetric identity for the odd child boundary $\partial^* A \cap \mathrm{Odd}$. -/
theorem card_childBoundary_odd {d : ℕ} (A : Finset (TreeVertex d)) :
    (((childBoundary A).filter IsOddVertex).card : ℤ) =
      (d : ℤ) * ((A.filter IsEvenVertex).card : ℤ) -
        ((A.filter IsOddVertex).card : ℤ) + (oddTopCompCount A : ℤ) := by
  have h1 := card_childBoundary_parity A IsOddVertex IsEvenVertex
    (fun v i h ↦ isOddVertex_treeChild_iff.mpr h)
    (fun v i h ↦ isOddVertex_treeChild_iff.mp h)
  have h2 := topCompCount_eq_card_orphan A IsOddVertex
  have h3 : oddTopCompCount A =
      (A.filter (fun u ↦ IsOddVertex u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card := by
    simpa [oddTopCompCount] using h2
  rw [h3]
  exact h1

theorem evenTopCompCount_eq_one_of_connected {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected) :
    evenTopCompCount A = 1 := by
  have h1 : evenTopCompCount A =
      (A.filter (fun u ↦ IsEvenVertex u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card := by
    simpa [evenTopCompCount] using topCompCount_eq_card_orphan A IsEvenVertex
  rw [h1]
  have hsub : A.filter (fun u ↦ IsEvenVertex u ∧ (u = treeRoot d ∨ treeParent u ∉ A)) =
      {treeRoot d} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨huA, _, rfl | hp⟩
      · rfl
      · exact (hp (treeParent_mem_of_connected_of_treeRoot_mem hroot hconn huA)).elim
    · rintro rfl
      exact ⟨hroot, isEvenVertex_treeRoot d, Or.inl rfl⟩
  rw [hsub, Finset.card_singleton]

theorem oddTopCompCount_eq_zero_of_connected {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected) :
    oddTopCompCount A = 0 := by
  have h1 : oddTopCompCount A =
      (A.filter (fun u ↦ IsOddVertex u ∧ (u = treeRoot d ∨ treeParent u ∉ A))).card := by
    simpa [oddTopCompCount] using topCompCount_eq_card_orphan A IsOddVertex
  rw [h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u huA ⟨hu_odd, rfl | hp⟩
  · exact not_isOddVertex_treeRoot d hu_odd
  · exact hp (treeParent_mem_of_connected_of_treeRoot_mem hroot hconn huA)

/-- Parity-isoperimetric identity for the even external vertex boundary of a finite connected set
containing the root:
$|\partial A \cap \mathrm{Even}| = d|A \cap \mathrm{Odd}| - |A \cap \mathrm{Even}| + 1$. -/
theorem card_extVertexBoundary_even_of_connected {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected) :
    (((extVertexBoundary A).filter IsEvenVertex).card : ℤ) =
      (d : ℤ) * ((A.filter IsOddVertex).card : ℤ) -
        ((A.filter IsEvenVertex).card : ℤ) + 1 := by
  rw [extVertexBoundary_eq_childBoundary_of_connected hroot hconn, card_childBoundary_even,
    evenTopCompCount_eq_one_of_connected hroot hconn]
  norm_num

/-- Parity-isoperimetric identity for the odd external vertex boundary of a finite connected set
containing the root:
$|\partial A \cap \mathrm{Odd}| = d|A \cap \mathrm{Even}| - |A \cap \mathrm{Odd}|$. -/
theorem card_extVertexBoundary_odd_of_connected {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A)
    (hconn : ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected) :
    (((extVertexBoundary A).filter IsOddVertex).card : ℤ) =
      (d : ℤ) * ((A.filter IsEvenVertex).card : ℤ) -
        ((A.filter IsOddVertex).card : ℤ) := by
  rw [extVertexBoundary_eq_childBoundary_of_connected hroot hconn, card_childBoundary_odd,
    oddTopCompCount_eq_zero_of_connected hroot hconn]
  simp

private theorem card_even_add_card_odd {d : ℕ} (A : Finset (TreeVertex d)) :
    (A.filter IsEvenVertex).card + (A.filter IsOddVertex).card = A.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hv ↦ (isEvenVertex_or_isOddVertex v).imp (fun he ↦ ⟨hv, he⟩) (fun ho ↦ ⟨hv, ho⟩)⟩
  · rw [Finset.disjoint_filter]
    intro v _ he ho
    exact not_isOddVertex_iff.mpr he ho

/-- Parity-isoperimetric inequality when every even vertex of $A$ has a child in $A$:
$|\partial^* A \cap \mathrm{Even}| \ge (d - 1)|A \cap \mathrm{Odd}| \ge \frac{1}{2}(d - 1)|A|$. -/
theorem card_childBoundary_even_ge {d : ℕ} {A : Finset (TreeVertex d)}
    (hchild : ∀ v ∈ A, IsEvenVertex v → (treeChildren v ∩ A).Nonempty) :
    ((d : ℝ) - 1) * ((A.filter IsOddVertex).card : ℝ) ≤
        (((childBoundary A).filter IsEvenVertex).card : ℝ) ∧
      (((d : ℝ) - 1) / 2) * (A.card : ℝ) ≤
        ((d : ℝ) - 1) * ((A.filter IsOddVertex).card : ℝ) := by
  classical
  have hchoose : ∀ v : A.filter IsEvenVertex, ∃ u ∈ A.filter IsOddVertex, u ∈ treeChildren v.1 := by
    intro ⟨v, hv⟩
    rw [Finset.mem_filter] at hv
    obtain ⟨u, hu⟩ := hchild v hv.1 hv.2
    rw [Finset.mem_inter] at hu
    rcases mem_treeChildren_iff.mp hu.1 with ⟨i, rfl⟩
    exact ⟨treeChild v i,
      Finset.mem_filter.mpr ⟨hu.2, isOddVertex_treeChild_iff.mpr hv.2⟩, hu.1⟩
  choose f hf_mem hf_child using hchoose
  let g : TreeVertex d → TreeVertex d :=
    fun v ↦ if hv : v ∈ A.filter IsEvenVertex then f ⟨v, hv⟩ else treeRoot d
  have hle_card : (A.filter IsEvenVertex).card ≤ (A.filter IsOddVertex).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro v hv
      have hv' : v ∈ A.filter IsEvenVertex := hv
      change g v ∈ (A.filter IsOddVertex : Set (TreeVertex d))
      simp only [g, dite_eq_left hv']
      exact hf_mem ⟨v, hv'⟩
    · intro u hu v hv huv
      have hu' : u ∈ A.filter IsEvenVertex := hu
      have hv' : v ∈ A.filter IsEvenVertex := hv
      change g u = g v at huv
      simp only [g, dite_eq_left hu', dite_eq_left hv'] at huv
      have hp1 := treeParent_of_mem_treeChildren (hf_child ⟨u, hu'⟩)
      have hp2 := treeParent_of_mem_treeChildren (hf_child ⟨v, hv'⟩)
      exact hp1.symm.trans ((congrArg treeParent huv).trans hp2)
  have hsum := card_even_add_card_odd A
  have hid := card_childBoundary_even A
  constructor
  · have h1 : ((d : ℤ) - 1) * ((A.filter IsOddVertex).card : ℤ) ≤
        (((childBoundary A).filter IsEvenVertex).card : ℤ) := by
      have hk : (0 : ℤ) ≤ (evenTopCompCount A : ℤ) := Nat.cast_nonneg _
      have hle_z : ((A.filter IsEvenVertex).card : ℤ) ≤ ((A.filter IsOddVertex).card : ℤ) :=
        Nat.cast_le.mpr hle_card
      linarith
    exact_mod_cast h1
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hA_even : A.filter IsEvenVertex = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨u, hu⟩ := hchild v hv.1 hv.2
        rcases mem_treeChildren_iff.mp (Finset.mem_inter.mp hu).1 with ⟨i, _⟩
        exact Fin.elim0 i
      have hA_odd : A.filter IsOddVertex = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        rcases v with _ | ⟨i, _⟩
        · exact not_isOddVertex_treeRoot 0 hv.2
        · exact Fin.elim0 i
      have hA : A.card = 0 := by
        rw [← hsum, hA_even, hA_odd]
        simp
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA
      simp [hA_empty]
    · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        linarith
      have hcard_r : (A.card : ℝ) ≤ 2 * ((A.filter IsOddVertex).card : ℝ) := by
        have : A.card ≤ 2 * (A.filter IsOddVertex).card := by omega
        exact_mod_cast this
      nlinarith

/-- Parity-isoperimetric inequality when every odd vertex of $A$ has a child in $A$:
$|\partial^* A \cap \mathrm{Odd}| \ge (d - 1)|A \cap \mathrm{Even}| \ge \frac{1}{2}(d - 1)|A|$ for
$d \ge 1$. -/
theorem card_childBoundary_odd_ge {d : ℕ} (hd : 1 ≤ d) {A : Finset (TreeVertex d)}
    (hchild : ∀ v ∈ A, IsOddVertex v → (treeChildren v ∩ A).Nonempty) :
    ((d : ℝ) - 1) * ((A.filter IsEvenVertex).card : ℝ) ≤
        (((childBoundary A).filter IsOddVertex).card : ℝ) ∧
      (((d : ℝ) - 1) / 2) * (A.card : ℝ) ≤
        ((d : ℝ) - 1) * ((A.filter IsEvenVertex).card : ℝ) := by
  classical
  have hchoose : ∀ v : A.filter IsOddVertex, ∃ u ∈ A.filter IsEvenVertex, u ∈ treeChildren v.1 := by
    intro ⟨v, hv⟩
    rw [Finset.mem_filter] at hv
    obtain ⟨u, hu⟩ := hchild v hv.1 hv.2
    rw [Finset.mem_inter] at hu
    rcases mem_treeChildren_iff.mp hu.1 with ⟨i, rfl⟩
    exact ⟨treeChild v i,
      Finset.mem_filter.mpr ⟨hu.2, isEvenVertex_treeChild_iff.mpr hv.2⟩, hu.1⟩
  choose f hf_mem hf_child using hchoose
  let g : TreeVertex d → TreeVertex d :=
    fun v ↦ if hv : v ∈ A.filter IsOddVertex then f ⟨v, hv⟩ else treeRoot d
  have hle_card : (A.filter IsOddVertex).card ≤ (A.filter IsEvenVertex).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro v hv
      have hv' : v ∈ A.filter IsOddVertex := hv
      change g v ∈ (A.filter IsEvenVertex : Set (TreeVertex d))
      simp only [g, dite_eq_left hv']
      exact hf_mem ⟨v, hv'⟩
    · intro u hu v hv huv
      have hu' : u ∈ A.filter IsOddVertex := hu
      have hv' : v ∈ A.filter IsOddVertex := hv
      change g u = g v at huv
      simp only [g, dite_eq_left hu', dite_eq_left hv'] at huv
      have hp1 := treeParent_of_mem_treeChildren (hf_child ⟨u, hu'⟩)
      have hp2 := treeParent_of_mem_treeChildren (hf_child ⟨v, hv'⟩)
      exact hp1.symm.trans ((congrArg treeParent huv).trans hp2)
  have hsum := card_even_add_card_odd A
  have hid := card_childBoundary_odd A
  constructor
  · have h1 : ((d : ℤ) - 1) * ((A.filter IsEvenVertex).card : ℤ) ≤
        (((childBoundary A).filter IsOddVertex).card : ℤ) := by
      have hk : (0 : ℤ) ≤ (oddTopCompCount A : ℤ) := Nat.cast_nonneg _
      have hle_z : ((A.filter IsOddVertex).card : ℤ) ≤ ((A.filter IsEvenVertex).card : ℤ) :=
        Nat.cast_le.mpr hle_card
      linarith
    exact_mod_cast h1
  · have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hcard_r : (A.card : ℝ) ≤ 2 * ((A.filter IsEvenVertex).card : ℝ) := by
      have : A.card ≤ 2 * (A.filter IsEvenVertex).card := by omega
      exact_mod_cast this
    nlinarith

/-- Finite set of all connected subsets $A \subset \mathbb{T}_d$ of size $k$ containing $\rho$. -/
noncomputable def rootedConnectedFinsets (d k : ℕ) : Finset (Finset (TreeVertex d)) := by
  classical
  exact (treeBall d k).powersetCard k |>.filter (fun A ↦
    treeRoot d ∈ A ∧ ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected)

@[simp, grind =]
theorem mem_rootedConnectedFinsets_iff {d k : ℕ} {A : Finset (TreeVertex d)} :
    A ∈ rootedConnectedFinsets d k ↔
      treeRoot d ∈ A ∧ A.card = k ∧
        ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected := by
  classical
  simp only [rootedConnectedFinsets, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hroot, hconn⟩
    exact ⟨hroot, hcard, hconn⟩
  · rintro ⟨hroot, hcard, hconn⟩
    refine ⟨⟨fun v hv ↦ ?_, hcard⟩, hroot, hconn⟩
    rw [mem_treeBall_iff]
    have hpref_sub : (v.inits.toFinset : Finset (TreeVertex d)) ⊆ A := by
      intro u hu
      rw [List.mem_toFinset, List.mem_inits] at hu
      exact prefix_mem_of_connected_of_treeRoot_mem hroot hconn hv hu
    have hcard_inits : v.inits.toFinset.card = v.length + 1 := by
      rw [List.toFinset_card_of_nodup, List.length_inits]
      rw [List.nodup_iff_injective_get]
      intro i j hij
      have hlen : (v.inits.get i).length = (v.inits.get j).length := congrArg List.length hij
      simp only [List.get_eq_getElem, List.getElem_inits, List.length_take] at hlen
      have hi : (i : ℕ) < v.length + 1 := by simpa [List.length_inits] using i.2
      have hj : (j : ℕ) < v.length + 1 := by simpa [List.length_inits] using j.2
      ext
      omega
    have hle := Finset.card_le_card hpref_sub
    rw [hcard_inits, hcard] at hle
    exact Nat.le_of_succ_le hle

private def ShortlexVertex (d : ℕ) : Type := Lex (ℕ × List (Fin d))

private instance instLinearOrderShortlexVertex (d : ℕ) : LinearOrder (ShortlexVertex d) :=
  inferInstanceAs (LinearOrder (Lex (ℕ × List (Fin d))))

private def toShortlex {d : ℕ} (v : TreeVertex d) : ShortlexVertex d :=
  toLex (v.length, v)

private def ofShortlex {d : ℕ} (x : ShortlexVertex d) : TreeVertex d :=
  (ofLex x).2

private theorem toShortlex_injective (d : ℕ) : Function.Injective (@toShortlex d) := by
  intro u v h
  exact (Prod.mk.inj (congrArg ofLex h)).2

private theorem toShortlex_lt_of_height_lt {d : ℕ} {u v : TreeVertex d}
    (h : vertexHeight u < vertexHeight v) : toShortlex u < toShortlex v :=
  Prod.Lex.left _ _ h

private noncomputable def reconstructSeq {d k : ℕ} (S : Finset (Fin k × Fin d)) :
    (m : ℕ) → Finset (ShortlexVertex d)
  | 0 => {toShortlex (treeRoot d)}
  | m + 1 =>
      let prev := reconstructSeq S m
      let cands : Finset (ShortlexVertex d) :=
        ((Finset.univ.filter (fun p : Fin k × Fin d ↦ p ∈ S ∧ (p.1 : ℕ) < prev.card)).biUnion
          (fun p ↦
            if hp : (p.1 : ℕ) < prev.card then
              {toShortlex (treeChild (ofShortlex (prev.orderEmbOfFin rfl ⟨p.1, hp⟩)) p.2)}
            else ∅)) \ prev
      if hne : cands.Nonempty then insert (cands.min' hne) prev else prev

/-- The number of connected subsets of $\mathbb{T}_d$ of size $k$ containing the root is at most
$(e \cdot d)^k$ for $d \ge 1$. -/
theorem card_rootedConnectedFinsets_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ((rootedConnectedFinsets d k).card : ℝ) ≤ (Real.exp 1 * (d : ℝ)) ^ k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : rootedConnectedFinsets d 0 = ∅ := by
      ext A
      simp only [mem_rootedConnectedFinsets_iff, Finset.notMem_empty, iff_false, not_and]
      intro hroot hcard _
      exact Finset.card_ne_zero_of_mem hroot hcard
    simp [hemp]
  · let embShort : TreeVertex d ↪ ShortlexVertex d := ⟨toShortlex, toShortlex_injective d⟩
    let encode : (A : Finset (TreeVertex d)) → A ∈ rootedConnectedFinsets d k →
        Finset (Fin k × Fin d) := fun A hA ↦
      let hcardS : (A.map embShort).card = k := by
        rw [Finset.card_map, (mem_rootedConnectedFinsets_iff.mp hA).2.1]
      let e := (A.map embShort).orderEmbOfFin hcardS
      Finset.univ.filter (fun p : Fin k × Fin d ↦ treeChild (ofShortlex (e p.1)) p.2 ∈ A)
    have hencode_mem : ∀ A (hA : A ∈ rootedConnectedFinsets d k),
        encode A hA ∈ (Finset.univ : Finset (Fin k × Fin d)).powersetCard (k - 1) := by
      intro A hA
      obtain ⟨hroot, hcard, hconn⟩ := mem_rootedConnectedFinsets_iff.mp hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      let hcardS : (A.map embShort).card = k := (Finset.card_map _).trans hcard
      let e := (A.map embShort).orderEmbOfFin hcardS
      have hbij : (encode A hA).card = (A.erase (treeRoot d)).card := by
        refine Finset.card_bij (fun p _ ↦ treeChild (ofShortlex (e p.1)) p.2) ?_ ?_ ?_
        · intro p hp
          dsimp [encode] at hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_erase.mpr ⟨treeChild_ne_treeRoot _ _, hp.2⟩
        · intro p₁ _ p₂ _ heq
          obtain ⟨h1, h2⟩ := treeChild_inj.mp heq
          have he1 : e p₁.1 ∈ A.map embShort := Finset.orderEmbOfFin_mem _ hcardS p₁.1
          have he2 : e p₂.1 ∈ A.map embShort := Finset.orderEmbOfFin_mem _ hcardS p₂.1
          rcases Finset.mem_map.mp he1 with ⟨u₁, _, hu₁⟩
          rcases Finset.mem_map.mp he2 with ⟨u₂, _, hu₂⟩
          have hshort : e p₁.1 = e p₂.1 := by
            rw [← hu₁, ← hu₂]
            dsimp [embShort] at hu₁ hu₂ ⊢
            have hou₁ : ofShortlex (e p₁.1) = u₁ := by rw [← hu₁]; rfl
            have hou₂ : ofShortlex (e p₂.1) = u₂ := by rw [← hu₂]; rfl
            rw [hou₁, hou₂] at h1
            rw [h1]
          exact Prod.ext (e.injective hshort) h2
        · intro w hw
          rw [Finset.mem_erase] at hw
          obtain ⟨hne, hwA⟩ := hw
          have hpA : treeParent w ∈ A :=
            treeParent_mem_of_connected_of_treeRoot_mem hroot hconn hwA
          obtain ⟨c, hc⟩ := exists_treeChild_treeParent hne
          have hp_mem : embShort (treeParent w) ∈ A.map embShort :=
            Finset.mem_map.mpr ⟨treeParent w, hpA, rfl⟩
          have hrange : embShort (treeParent w) ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hp_mem
          rcases hrange with ⟨i, hi⟩
          have hoi : ofShortlex (e i) = treeParent w := by rw [hi]; rfl
          refine ⟨(i, c), ?_, ?_⟩
          · dsimp [encode]
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [hoi, ← hc]; exact hwA⟩
          · rw [hoi, ← hc]
      rw [hbij, Finset.card_erase_of_mem hroot, hcard]
    have hreconstruct : ∀ A (hA : A ∈ rootedConnectedFinsets d k) (m : ℕ), m < k →
        reconstructSeq (encode A hA) m =
          (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) ≤ m)).image
            ((A.map embShort).orderEmbOfFin
              ((Finset.card_map _).trans (mem_rootedConnectedFinsets_iff.mp hA).2.1)) := by
      intro A hA m hm
      obtain ⟨hroot, hcard, hconn⟩ := mem_rootedConnectedFinsets_iff.mp hA
      let hcardS : (A.map embShort).card = k := (Finset.card_map _).trans hcard
      let e := (A.map embShort).orderEmbOfFin hcardS
      have he0 : e ⟨0, hk⟩ = toShortlex (treeRoot d) := by
        change (A.map embShort).orderEmbOfFin hcardS ⟨0, hk⟩ = _
        rw [Finset.orderEmbOfFin_zero (s := A.map embShort) hcardS hk]
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_map.mpr ⟨treeRoot d, hroot, rfl⟩)
        · obtain ⟨v, hvA, hv_eq⟩ := Finset.mem_map.mp (Finset.min'_mem (A.map embShort) _)
          rw [← hv_eq]
          dsimp [embShort]
          by_cases hv0 : v = treeRoot d
          · rw [hv0]
          · have hpos : 0 < vertexHeight v :=
              Nat.pos_of_ne_zero (mt eq_treeRoot_iff_vertexHeight_eq_zero.mpr hv0)
            exact le_of_lt (toShortlex_lt_of_height_lt (by simpa using hpos))
      induction m with
      | zero =>
        simp only [reconstructSeq]
        ext x
        simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.le_zero]
        constructor
        · rintro rfl
          exact ⟨⟨0, hk⟩, rfl, he0⟩
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
          rw [hj0, he0]
      | succ m ih =>
        have hm_lt : m < k := Nat.lt_of_succ_lt hm
        have ih_m := ih hm_lt
        let prev := reconstructSeq (encode A hA) m
        have hprev_card : prev.card = m + 1 := by
          dsimp [prev]
          rw [ih_m, Finset.card_image_of_injective _ e.injective]
          have hbij_fin : (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) ≤ m)).card =
              (Finset.range (m + 1)).card := by
            refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_filter] at hj
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
            · intro j₁ _ j₂ _ h
              exact Fin.ext h
            · intro r hr
              rw [Finset.mem_range] at hr
              exact ⟨⟨r, lt_trans hr hm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩
          rw [hbij_fin, Finset.card_range]
        have hprev_emb : ∀ (r : ℕ) (hr : r < prev.card) (hrk : r < k),
            prev.orderEmbOfFin rfl ⟨r, hr⟩ = e ⟨r, hrk⟩ := by
          intro r hr hrk
          let g : Fin prev.card ↪o ShortlexVertex d :=
            { toFun := fun idx ↦ e ⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩
              inj' := fun a b hab ↦ by
                have h1 : (⟨a.1, lt_of_lt_of_le a.2 (by omega)⟩ : Fin k) ≤
                    ⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ := e.le_iff_le.mp hab.le
                have h2 : (⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ : Fin k) ≤
                    ⟨a.1, lt_of_lt_of_le a.2 (by omega)⟩ := e.le_iff_le.mp hab.symm.le
                exact Fin.ext (le_antisymm h1 h2)
              map_rel_iff' := fun {a b} ↦ by
                change e ⟨a.1, _⟩ ≤ e ⟨b.1, _⟩ ↔ a ≤ b
                rw [e.le_iff_le]
                exact Iff.rfl }
          have hg_mem : ∀ idx : Fin prev.card, g idx ∈ prev := by
            intro idx
            change e ⟨idx.1, _⟩ ∈ reconstructSeq (encode A hA) m
            rw [ih_m, Finset.mem_image]
            have hidx : (idx : ℕ) ≤ m := by
              have hlt := idx.isLt
              omega
            exact ⟨⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩, rfl⟩
          have hguniq : g = prev.orderEmbOfFin rfl :=
            Finset.orderEmbOfFin_unique' (rfl : prev.card = prev.card) hg_mem
          have hval := congrFun (congrArg DFunLike.coe hguniq.symm) ⟨r, hr⟩
          refine hval.trans ?_
          change e ⟨r, _⟩ = e ⟨r, hrk⟩
          rfl
        dsimp only [reconstructSeq]
        let cands : Finset (ShortlexVertex d) :=
          ((Finset.univ.filter (fun p : Fin k × Fin d ↦
            p ∈ encode A hA ∧ (p.1 : ℕ) < prev.card)).biUnion
            (fun p ↦
              if hp : (p.1 : ℕ) < prev.card then
                {toShortlex (treeChild (ofShortlex (prev.orderEmbOfFin rfl ⟨p.1, hp⟩)) p.2)}
              else ∅)) \ prev
        have hcands_sub : ∀ x ∈ cands, ∃ j : Fin k, m + 1 ≤ (j : ℕ) ∧ x = e j := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_biUnion] at hx
          rcases hx with ⟨⟨p, hp_filt, hx_ite⟩, hx_not_prev⟩
          rw [Finset.mem_filter] at hp_filt
          obtain ⟨_, hp_enc, hp_lt⟩ := hp_filt
          rw [dite_eq_left hp_lt, Finset.mem_singleton] at hx_ite
          rw [hprev_emb p.1 hp_lt p.1.2] at hx_ite
          have hp_idx : (⟨(p.1 : ℕ), p.1.2⟩ : Fin k) = p.1 := Fin.ext rfl
          rw [hp_idx] at hx_ite
          dsimp [encode] at hp_enc
          rw [Finset.mem_filter] at hp_enc
          have hx_in_map : x ∈ A.map embShort := by
            rw [hx_ite]
            exact Finset.mem_map.mpr ⟨_, hp_enc.2, rfl⟩
          have hrange : x ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hx_in_map
          rcases hrange with ⟨j, hj⟩
          refine ⟨j, ?_, hj.symm⟩
          by_contra hle_m
          apply hx_not_prev
          dsimp [prev]
          rw [ih_m, Finset.mem_image]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hj⟩
        have hem1_mem : e ⟨m + 1, hm⟩ ∈ cands := by
          have he_in_map : e ⟨m + 1, hm⟩ ∈ A.map embShort :=
            Finset.orderEmbOfFin_mem _ hcardS ⟨m + 1, hm⟩
          rcases Finset.mem_map.mp he_in_map with ⟨w, hwA, hw_eq⟩
          have hw_ne_root : w ≠ treeRoot d := by
            intro hwr
            subst hwr
            dsimp [embShort] at hw_eq
            rw [← he0] at hw_eq
            have h0eq := e.injective hw_eq.symm
            have : m + 1 = 0 := Fin.ext_iff.mp h0eq
            omega
          have hpA : treeParent w ∈ A :=
            treeParent_mem_of_connected_of_treeRoot_mem hroot hconn hwA
          obtain ⟨c, hc⟩ := exists_treeChild_treeParent hw_ne_root
          have hp_lt_w : toShortlex (treeParent w) < e ⟨m + 1, hm⟩ := by
            rw [← hw_eq]
            apply toShortlex_lt_of_height_lt
            have := vertexHeight_treeParent hw_ne_root
            omega
          have hp_range : toShortlex (treeParent w) ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_map.mpr ⟨treeParent w, hpA, rfl⟩
          rcases hp_range with ⟨i, hi⟩
          have hi_lt : i < ⟨m + 1, hm⟩ := e.lt_iff_lt.mp (hi ▸ hp_lt_w)
          have hi_lt_card : (i : ℕ) < prev.card := by
            rw [hprev_card]
            exact hi_lt
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_biUnion.mpr ⟨(i, c), ?_, ?_⟩, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, hi_lt_card⟩
            dsimp [encode]
            rw [Finset.mem_filter]
            have hoi : ofShortlex (e i) = treeParent w := by rw [hi]; rfl
            exact ⟨Finset.mem_univ _, by rw [hoi, ← hc]; exact hwA⟩
          · rw [dite_eq_left hi_lt_card, Finset.mem_singleton, hprev_emb i hi_lt_card i.2]
            have hi_eq : (⟨(i : ℕ), i.2⟩ : Fin k) = i := Fin.ext rfl
            rw [hi_eq]
            have hoi : ofShortlex (e i) = treeParent w := by rw [hi]; rfl
            rw [hoi, ← hc]
            exact hw_eq.symm
          · dsimp [prev]
            rw [ih_m, Finset.mem_image]
            rintro ⟨j, hj, hjeq⟩
            rw [Finset.mem_filter] at hj
            have hj_eq := e.injective hjeq
            have : (j : ℕ) = m + 1 := Fin.ext_iff.mp hj_eq
            omega
        have hcands_ne : cands.Nonempty := ⟨e ⟨m + 1, hm⟩, hem1_mem⟩
        have hcands_min : cands.min' hcands_ne = e ⟨m + 1, hm⟩ := by
          apply le_antisymm
          · exact Finset.min'_le cands _ hem1_mem
          · obtain ⟨j, hj_ge, hj_eq⟩ := hcands_sub _ (Finset.min'_mem cands hcands_ne)
            rw [hj_eq, e.le_iff_le]
            exact Fin.le_iff_val_le_val.mpr hj_ge
        change (if hne : cands.Nonempty then insert (cands.min' hne) prev else prev) = _
        rw [dite_eq_left hcands_ne, hcands_min]
        dsimp [prev]
        rw [ih_m]
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩
          · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.of_le_succ hj with hle | heq
          · exact Or.inr ⟨j, hle, rfl⟩
          · left
            congr 1
            exact Fin.ext (by simp [heq])
    have hcard_le_choose : (rootedConnectedFinsets d k).card ≤ (k * d).choose (k - 1) := by
      have hcard_pow :
          ((Finset.univ : Finset (Fin k × Fin d)).powersetCard (k - 1)).card =
            (k * d).choose (k - 1) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
      rw [← hcard_pow]
      let encFn : Finset (TreeVertex d) → Finset (Fin k × Fin d) :=
        fun A ↦ if hA : A ∈ rootedConnectedFinsets d k then encode A hA else ∅
      refine Finset.card_le_card_of_injOn encFn ?_ ?_
      · intro A hA
        have hA' : A ∈ rootedConnectedFinsets d k := hA
        change encFn A ∈ _
        simp only [encFn, dite_eq_left hA']
        exact hencode_mem A hA'
      · intro A₁ hA₁ A₂ hA₂ heq
        have hA₁' : A₁ ∈ rootedConnectedFinsets d k := hA₁
        have hA₂' : A₂ ∈ rootedConnectedFinsets d k := hA₂
        change encFn A₁ = encFn A₂ at heq
        simp only [encFn, dite_eq_left hA₁', dite_eq_left hA₂'] at heq
        have hkm1 : k - 1 < k := Nat.sub_lt hk Nat.one_pos
        have hr1 := hreconstruct A₁ hA₁' (k - 1) hkm1
        have hr2 := hreconstruct A₂ hA₂' (k - 1) hkm1
        rw [heq] at hr1
        have hmap_eq : A₁.map embShort = A₂.map embShort := by
          have hall : ∀ (A : Finset (TreeVertex d)) (hA : A ∈ rootedConnectedFinsets d k),
              (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) ≤ k - 1)).image
                ((A.map embShort).orderEmbOfFin
                  ((Finset.card_map _).trans (mem_rootedConnectedFinsets_iff.mp hA).2.1)) =
                A.map embShort := by
            intro A hA
            have hfilt : Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) ≤ k - 1) = Finset.univ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Nat.le_sub_one_of_lt j.isLt
            rw [hfilt]
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            change x ∈ Set.range ((A.map embShort).orderEmbOfFin _) ↔ x ∈ A.map embShort
            rw [Finset.range_orderEmbOfFin]
            rfl
          rw [← hall A₁ hA₁', ← hr1, hr2, hall A₂ hA₂']
        exact Finset.map_injective embShort hmap_eq
    have hchoose_nat : (k * d).choose (k - 1) * k.factorial ≤ d ^ k * k ^ k := by
      have hkf : k.factorial = k * (k - 1).factorial := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      calc (k * d).choose (k - 1) * k.factorial
        _ = k * ((k - 1).factorial * (k * d).choose (k - 1)) := by
            rw [hkf]
            ring
        _ = k * (k * d).descFactorial (k - 1) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ k * (k * d) ^ (k - 1) :=
            Nat.mul_le_mul_left k (Nat.descFactorial_le_pow (k * d) (k - 1))
        _ = d ^ (k - 1) * (k * k ^ (k - 1)) := by
            rw [mul_pow]
            ring
        _ = d ^ (k - 1) * k ^ k := by
            congr 1
            cases k with
            | zero => omega
            | succ m => simp [pow_succ, mul_comm]
        _ ≤ d ^ k * k ^ k := by
            refine Nat.mul_le_mul_right (k ^ k) ?_
            calc d ^ (k - 1) = d ^ (k - 1) * 1 := (mul_one _).symm
              _ ≤ d ^ (k - 1) * d := Nat.mul_le_mul_left _ hd
              _ = d ^ k := by
                  cases k with
                  | zero => omega
                  | succ m => simp [pow_succ]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hexp : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
      calc ((k : ℝ) ^ k) / (k.factorial : ℝ)
        _ ≤ Real.exp (k : ℝ) := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
        _ = (Real.exp 1) ^ k := by
            rw [← Real.exp_nat_mul, mul_one]
    calc ((rootedConnectedFinsets d k).card : ℝ)
      _ ≤ ((k * d).choose (k - 1) : ℝ) := Nat.cast_le.mpr hcard_le_choose
      _ ≤ ((d : ℝ) ^ k * (k : ℝ) ^ k) / (k.factorial : ℝ) := by
          rw [le_div_iff₀ hfac_pos]
          exact_mod_cast hchoose_nat
      _ = (d : ℝ) ^ k * (((k : ℝ) ^ k) / (k.factorial : ℝ)) := mul_div_assoc _ _ _
      _ ≤ (d : ℝ) ^ k * (Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg (Nat.cast_nonneg d) k)
      _ = (Real.exp 1 * (d : ℝ)) ^ k := by
          rw [mul_comm, mul_pow]

end Papers.arxiv_2605_11539
