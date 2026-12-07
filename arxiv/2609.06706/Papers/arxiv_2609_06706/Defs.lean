module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Algebra.BigOperators.Group.List.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Rainbow Paths in Directed Graphs

This module defines the paper-specific combinatorial notions for Chase Wilson's
"Rainbow paths in directed graphs" (`arXiv:2609.06706`) on top of the canonical
`Digraph`, `Digraph.IsDirectedPath`, `Digraph.IsRegularOfDegree`, and
`Digraph.robustOutNeighborhood` carriers:

- Proper arc colorings (`IsProperArcColoring`), rainbow directed paths (`IsRainbowPath`,
  `IsRainbowPathFromTo`), path arcs, path colors, and path length.
- Color- and vertex-restricted subdigraphs (`subdigraphColors`, `restrictVC`, `usedColors`,
  `outDegreeVC`).
- External robust out-expanders (`IsRobustExtOutExpander`), matching Section 3 of the paper
  where `|RN^+_{ν, G}(U) \ U| ≥ ν n`.
- Rearrangeable subsets of finite groups (`IsRearrangeable`) and their Cayley digraphs
  (`cayleyDigraph`, `cayleyColor`).
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section ArcColoring

variable {V α : Type*}

/-- An arc coloring `c : V → V → α` of a directed graph `G` is **proper** if all outgoing arcs
from any vertex have pairwise distinct colors and all incoming arcs into any vertex have
pairwise distinct colors. -/
def IsProperArcColoring (G : Digraph V) (c : V → V → α) : Prop :=
  (∀ ⦃v u₁ u₂ : V⦄, G.Adj v u₁ → G.Adj v u₂ → c v u₁ = c v u₂ → u₁ = u₂) ∧
  (∀ ⦃u₁ u₂ v : V⦄, G.Adj u₁ v → G.Adj u₂ v → c u₁ v = c u₂ v → u₁ = u₂)

/-- Definitional unfolding of `IsProperArcColoring`. -/
lemma isProperArcColoring_def (G : Digraph V) (c : V → V → α) :
    IsProperArcColoring G c =
      ((∀ ⦃v u₁ u₂ : V⦄, G.Adj v u₁ → G.Adj v u₂ → c v u₁ = c v u₂ → u₁ = u₂) ∧
       (∀ ⦃u₁ u₂ v : V⦄, G.Adj u₁ v → G.Adj u₂ v → c u₁ v = c u₂ v → u₁ = u₂)) := by rfl

/-- Characterization of `IsProperArcColoring`. -/
@[simp] theorem isProperArcColoring_iff {G : Digraph V} {c : V → V → α} :
    IsProperArcColoring G c ↔
      (∀ ⦃v u₁ u₂ : V⦄, G.Adj v u₁ → G.Adj v u₂ → c v u₁ = c v u₂ → u₁ = u₂) ∧
      (∀ ⦃u₁ u₂ v : V⦄, G.Adj u₁ v → G.Adj u₂ v → c u₁ v = c u₂ v → u₁ = u₂) := by rfl

/-- Out-edges from a fixed vertex have distinct colors under a proper arc coloring. -/
theorem IsProperArcColoring.out_inj {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) {v u₁ u₂ : V} (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (heq : c v u₁ = c v u₂) : u₁ = u₂ :=
  hc.1 h₁ h₂ heq

/-- In-edges into a fixed vertex have distinct colors under a proper arc coloring. -/
theorem IsProperArcColoring.in_inj {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) {u₁ u₂ v : V} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v)
    (heq : c u₁ v = c u₂ v) : u₁ = u₂ :=
  hc.2 h₁ h₂ heq

/-- A proper arc coloring restricts to any subdigraph `H ≤ G`. -/
theorem IsProperArcColoring.anti {H G : Digraph V} {c : V → V → α}
    (hle : H ≤ G) (hc : IsProperArcColoring G c) : IsProperArcColoring H c :=
  ⟨fun _ _ _ h₁ h₂ heq ↦ hc.1 (hle h₁) (hle h₂) heq,
   fun _ _ _ h₁ h₂ heq ↦ hc.2 (hle h₁) (hle h₂) heq⟩

/-- A proper arc coloring restricts to any induced subdigraph `G.induce S`. -/
theorem IsProperArcColoring.induce {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) (S : Set V) :
    IsProperArcColoring (G.induce S) (fun u v ↦ c u.1 v.1) :=
  ⟨fun _ _ _ h₁ h₂ heq ↦ Subtype.ext (hc.1 (Digraph.induce_adj.mp h₁)
      (Digraph.induce_adj.mp h₂) heq),
   fun _ _ _ h₁ h₂ heq ↦ Subtype.ext (hc.2 (Digraph.induce_adj.mp h₁)
      (Digraph.induce_adj.mp h₂) heq)⟩

end ArcColoring

section PathAndRainbow

variable {V α : Type*}

/-- The list of directed arcs along a vertex list `P`. -/
def pathArcs (P : List V) : List (V × V) :=
  P.zip P.tail

/-- Definitional unfolding of `pathArcs`. -/
lemma pathArcs_def (P : List V) : pathArcs P = P.zip P.tail := by rfl

/-- The empty list has no arcs. -/
@[simp] theorem pathArcs_nil : pathArcs ([] : List V) = [] := by rfl

/-- A singleton path has no arcs. -/
@[simp] theorem pathArcs_singleton (v : V) : pathArcs [v] = [] := by rfl

/-- Arcs of a list with at least two vertices. -/
@[simp] theorem pathArcs_cons_cons (u v : V) (t : List V) :
    pathArcs (u :: v :: t) = (u, v) :: pathArcs (v :: t) := by rfl

/-- The number of arcs in a vertex list `P` is `P.length - 1`. -/
@[simp] theorem length_pathArcs (P : List V) : (pathArcs P).length = P.length - 1 := by
  cases P with
  | nil => rfl
  | cons u t =>
    simp [pathArcs_def, List.length_zip]

/-- The edge length of a vertex list `P` (number of directed arcs). -/
def pathLength (P : List V) : ℕ :=
  P.length - 1

/-- Definitional unfolding of `pathLength`. -/
lemma pathLength_def (P : List V) : pathLength P = P.length - 1 := by rfl

/-- The edge length of a singleton path is `0`. -/
@[simp] theorem pathLength_singleton (v : V) : pathLength [v] = 0 := by rfl

/-- Prepending a vertex to a nonempty list increases `pathLength` by `1`. -/
@[simp] theorem pathLength_cons_cons (u v : V) (t : List V) :
    pathLength (u :: v :: t) = pathLength (v :: t) + 1 := by
  simp [pathLength_def]

/-- Appending one vertex to a nonempty list increases `pathLength` by `1`. -/
theorem pathLength_concat {P : List V} (hP : P ≠ []) (u : V) :
    pathLength (P ++ [u]) = pathLength P + 1 := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP
  simp only [pathLength_def, List.length_append, List.length_singleton]
  omega

/-- The list of arc colors along a vertex list `P`. -/
def pathColors (c : V → V → α) (P : List V) : List α :=
  (pathArcs P).map fun e ↦ c e.1 e.2

/-- Definitional unfolding of `pathColors`. -/
lemma pathColors_def (c : V → V → α) (P : List V) :
    pathColors c P = (pathArcs P).map fun e ↦ c e.1 e.2 := by rfl

/-- The empty list has no colors. -/
@[simp] theorem pathColors_nil (c : V → V → α) : pathColors c [] = [] := by rfl

/-- A singleton path has no colors. -/
@[simp] theorem pathColors_singleton (c : V → V → α) (v : V) : pathColors c [v] = [] := by rfl

/-- Colors of a list with at least two vertices. -/
@[simp] theorem pathColors_cons_cons (c : V → V → α) (u v : V) (t : List V) :
    pathColors c (u :: v :: t) = c u v :: pathColors c (v :: t) := by rfl

/-- The number of color entries along `P` equals `pathLength P`. -/
@[simp] theorem length_pathColors (c : V → V → α) (P : List V) :
    (pathColors c P).length = pathLength P := by
  simp [pathColors_def, pathLength_def]

/-- Arcs of `P ++ [u]` when `P` ends at `v`. -/
theorem pathArcs_append_singleton {P : List V} {v : V} (hlast : P.getLast? = some v) (u : V) :
    pathArcs (P ++ [u]) = pathArcs P ++ [(v, u)] := by
  induction P with
  | nil => simp at hlast
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      rfl
    | cons b t' =>
      rw [List.getLast?_cons_cons] at hlast
      have hih := ih hlast
      simp only [List.cons_append, pathArcs_cons_cons] at hih ⊢
      rw [hih]

/-- Colors of `P ++ [u]` when `P` ends at `v`. -/
theorem pathColors_append_singleton (c : V → V → α) {P : List V} {v : V}
    (hlast : P.getLast? = some v) (u : V) :
    pathColors c (P ++ [u]) = pathColors c P ++ [c v u] := by
  simp [pathColors_def, pathArcs_append_singleton hlast u]

/-- Arcs of `P ++ Q.tail` when `P` ends at `v` and `Q` starts at `v`. -/
theorem pathArcs_append_tail {P Q : List V} {v : V}
    (hP : P.getLast? = some v) (hQ : Q.head? = some v) :
    pathArcs (P ++ Q.tail) = pathArcs P ++ pathArcs Q := by
  induction Q generalizing P v with
  | nil => simp at hQ
  | cons q₀ qt ih =>
    simp only [List.head?_cons, Option.some.injEq] at hQ
    subst hQ
    cases qt with
    | nil => simp
    | cons q₁ qt' =>
      have h1 : P ++ q₁ :: qt' = (P ++ [q₁]) ++ (q₁ :: qt').tail := by simp
      rw [List.tail_cons, h1]
      have hlast' : (P ++ [q₁]).getLast? = some q₁ := by simp
      rw [ih hlast' rfl, pathArcs_append_singleton hP q₁]
      simp [List.append_assoc]

/-- Colors of `P ++ Q.tail` when `P` ends at `v` and `Q` starts at `v`. -/
theorem pathColors_append_tail (c : V → V → α) {P Q : List V} {v : V}
    (hP : P.getLast? = some v) (hQ : Q.head? = some v) :
    pathColors c (P ++ Q.tail) = pathColors c P ++ pathColors c Q := by
  simp [pathColors_def, pathArcs_append_tail hP hQ]

/-- Arcs of a prefix `P.take k` form a prefix (hence sublist) of `pathArcs P`. -/
theorem pathArcs_take_sublist (P : List V) (k : ℕ) :
    (pathArcs (P.take k)).Sublist (pathArcs P) := by
  induction P generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases t with
      | nil => simp
      | cons b t' =>
        cases k' with
        | zero => simp
        | succ k'' =>
          simp only [List.take_succ_cons, pathArcs_cons_cons]
          exact List.Sublist.cons_cons (a, b) (ih (k'' + 1))

/-- Colors of a prefix `P.take k` form a sublist of `pathColors c P`. -/
theorem pathColors_take_sublist (c : V → V → α) (P : List V) (k : ℕ) :
    (pathColors c (P.take k)).Sublist (pathColors c P) :=
  (pathArcs_take_sublist P k).map _

/-- Arcs of a suffix `P.drop k` form a sublist of `pathArcs P`. -/
theorem pathArcs_drop_sublist (P : List V) (k : ℕ) :
    (pathArcs (P.drop k)).Sublist (pathArcs P) := by
  induction P generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases t with
      | nil => simp
      | cons b t' =>
        simp only [List.drop_succ_cons, pathArcs_cons_cons]
        exact List.Sublist.cons (a, b) (ih k')

/-- Colors of a suffix `P.drop k` form a sublist of `pathColors c P`. -/
theorem pathColors_drop_sublist (c : V → V → α) (P : List V) (k : ℕ) :
    (pathColors c (P.drop k)).Sublist (pathColors c P) :=
  (pathArcs_drop_sublist P k).map _

/-- Every arc in `pathArcs P` is an arc of `G` when `P.IsChain G.Adj`. -/
theorem mem_pathArcs_adj {G : Digraph V} {P : List V} (hchain : P.IsChain G.Adj)
    {e : V × V} (he : e ∈ pathArcs P) : G.Adj e.1 e.2 := by
  induction P with
  | nil => simp at he
  | cons a t ih =>
    cases t with
    | nil => simp at he
    | cons b t' =>
      rw [List.isChain_cons_cons] at hchain
      simp only [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hchain.1
      · exact ih hchain.2 he'

/-- Both endpoints of any arc in `pathArcs P` belong to `P`. -/
theorem mem_pathArcs_mem {P : List V} {e : V × V} (he : e ∈ pathArcs P) :
    e.1 ∈ P ∧ e.2 ∈ P := by
  induction P with
  | nil => simp at he
  | cons a t ih =>
    cases t with
    | nil => simp at he
    | cons b t' =>
      simp only [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih he'
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- Mapping arcs along `f : W → V`. -/
theorem pathArcs_map {W : Type*} (f : W → V) (P : List W) :
    pathArcs (P.map f) = (pathArcs P).map fun e ↦ (f e.1, f e.2) := by
  induction P with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.map_cons, pathArcs_cons_cons] at ih ⊢
      rw [ih]

/-- Mapping path colors along `f : W → V`. -/
theorem pathColors_map {W : Type*} (c : V → V → α) (f : W → V) (P : List W) :
    pathColors c (P.map f) = pathColors (fun x y ↦ c (f x) (f y)) P := by
  simp [pathColors_def, pathArcs_map, List.map_map]

/-- A list `P : List V` is a **rainbow directed path** in `(G, c)` if it is a directed path in `G`
whose arc colors are pairwise distinct. -/
def IsRainbowPath (G : Digraph V) (c : V → V → α) (P : List V) : Prop :=
  G.IsDirectedPath P ∧ (pathColors c P).Nodup

/-- Definitional unfolding of `IsRainbowPath`. -/
lemma isRainbowPath_def (G : Digraph V) (c : V → V → α) (P : List V) :
    IsRainbowPath G c P = (G.IsDirectedPath P ∧ (pathColors c P).Nodup) := by rfl

/-- Characterization of `IsRainbowPath`. -/
@[simp] theorem isRainbowPath_iff {G : Digraph V} {c : V → V → α} {P : List V} :
    IsRainbowPath G c P ↔ G.IsDirectedPath P ∧ (pathColors c P).Nodup := by rfl

/-- Any singleton path is a rainbow path. -/
theorem isRainbowPath_singleton (G : Digraph V) (c : V → V → α) (v : V) :
    IsRainbowPath G c [v] :=
  ⟨G.isDirectedPath_singleton v, List.nodup_nil⟩

/-- Rainbow paths are preserved under subdigraph inclusion `G₁ ≤ G₂`. -/
theorem IsRainbowPath.mono {G₁ G₂ : Digraph V} {c : V → V → α} (hle : G₁ ≤ G₂) {P : List V}
    (hP : IsRainbowPath G₁ c P) : IsRainbowPath G₂ c P :=
  ⟨hP.1.mono hle, hP.2⟩

/-- Any nonempty prefix `P.take k` (`1 ≤ k`) of a rainbow path is a rainbow path. -/
theorem IsRainbowPath.take {G : Digraph V} {c : V → V → α} {P : List V}
    (hP : IsRainbowPath G c P) {k : ℕ} (hk : 1 ≤ k) : IsRainbowPath G c (P.take k) :=
  ⟨hP.1.take hk, hP.2.sublist (pathColors_take_sublist c P k)⟩

/-- Any nonempty suffix `P.drop k` (`k < P.length`) of a rainbow path is a rainbow path. -/
theorem IsRainbowPath.drop {G : Digraph V} {c : V → V → α} {P : List V}
    (hP : IsRainbowPath G c P) {k : ℕ} (hk : k < P.length) : IsRainbowPath G c (P.drop k) :=
  ⟨hP.1.drop hk, hP.2.sublist (pathColors_drop_sublist c P k)⟩

/-- Mapping a rainbow path in `G.induce S` along `Subtype.val` yields a rainbow path in `G`. -/
theorem IsRainbowPath.map_subtypeVal {G : Digraph V} {c : V → V → α} {S : Set V} {P : List S}
    (hP : IsRainbowPath (G.induce S) (fun u v ↦ c u.1 v.1) P) :
    IsRainbowPath G c (P.map Subtype.val) := by
  refine ⟨hP.1.map_subtypeVal, ?_⟩
  rw [pathColors_map]
  exact hP.2

/-- Extending a rainbow path `P` ending at `v` by one arc `(v, u)` of a fresh color gives a
rainbow path `P ++ [u]`. -/
theorem IsRainbowPath.append_singleton {G : Digraph V} {c : V → V → α} {P : List V} {v u : V}
    (hP : IsRainbowPath G c P) (hlast : P.getLast? = some v) (hadj : G.Adj v u)
    (hu : u ∉ P) (hcol : c v u ∉ pathColors c P) :
    IsRainbowPath G c (P ++ [u]) := by
  have hne : P ++ [u] ≠ [] := by simp
  have hnd : (P ++ [u]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hP.1.nodup, List.nodup_singleton u, fun x hx y hy ↦ by
      simp only [List.mem_singleton] at hy; subst hy; exact fun h ↦ hu (h ▸ hx)⟩
  have hchain : (P ++ [u]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hP.1.isChain, List.isChain_singleton u, fun x hx y hy ↦ ?_⟩
    have hx' : v = x := by simpa [hlast] using hx
    have hy' : u = y := by simpa using hy
    rw [← hx', ← hy']
    exact hadj
  have hcol_nd : (pathColors c (P ++ [u])).Nodup := by
    rw [pathColors_append_singleton c hlast u, List.nodup_append]
    exact ⟨hP.2, List.nodup_singleton _, fun x hx y hy ↦ by
      simp only [List.mem_singleton] at hy; subst hy; exact fun h ↦ hcol (h ▸ hx)⟩
  exact ⟨⟨hne, hnd, hchain⟩, hcol_nd⟩

/-- A list `P : List V` is a **rainbow directed path from `u` to `v`** in `(G, c)`. -/
def IsRainbowPathFromTo (G : Digraph V) (c : V → V → α) (P : List V) (u v : V) : Prop :=
  G.IsDirectedPathFromTo P u v ∧ (pathColors c P).Nodup

/-- Definitional unfolding of `IsRainbowPathFromTo`. -/
lemma isRainbowPathFromTo_def (G : Digraph V) (c : V → V → α) (P : List V) (u v : V) :
    IsRainbowPathFromTo G c P u v =
      (G.IsDirectedPathFromTo P u v ∧ (pathColors c P).Nodup) := by rfl

/-- Characterization of `IsRainbowPathFromTo`. -/
@[simp] theorem isRainbowPathFromTo_iff {G : Digraph V} {c : V → V → α} {P : List V} {u v : V} :
    IsRainbowPathFromTo G c P u v ↔
      G.IsDirectedPathFromTo P u v ∧ (pathColors c P).Nodup := by rfl

/-- Extract `IsRainbowPath` from `IsRainbowPathFromTo`. -/
theorem IsRainbowPathFromTo.isRainbowPath {G : Digraph V} {c : V → V → α} {P : List V} {u v : V}
    (hP : IsRainbowPathFromTo G c P u v) : IsRainbowPath G c P :=
  ⟨hP.1.isDirectedPath, hP.2⟩

/-- Concatenating two vertex-tail-disjoint and color-disjoint rainbow paths yields a rainbow
path. -/
theorem IsRainbowPathFromTo.append_tail {G : Digraph V} {c : V → V → α} {P Q : List V}
    {u v w : V} (hP : IsRainbowPathFromTo G c P u v) (hQ : IsRainbowPathFromTo G c Q v w)
    (hvdisj : List.Disjoint P Q.tail)
    (hcdisj : List.Disjoint (pathColors c P) (pathColors c Q)) :
    IsRainbowPathFromTo G c (P ++ Q.tail) u w := by
  refine ⟨hP.1.append_tail hQ.1 hvdisj, ?_⟩
  rw [pathColors_append_tail c hP.1.getLast?_eq hQ.1.head?_eq, List.nodup_append]
  exact ⟨hP.2, hQ.2, List.disjoint_iff_ne.mp hcdisj⟩

/-- The length of `P ++ Q.tail` is the sum of the lengths of `P` and `Q` (when `P, Q ≠ []`). -/
theorem pathLength_append_tail {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) :
    pathLength (P ++ Q.tail) = pathLength P + pathLength Q := by
  have h1 : 0 < P.length := List.length_pos_iff.mpr hP
  have h2 : 0 < Q.length := List.length_pos_iff.mpr hQ
  simp only [pathLength_def, List.length_append, List.length_tail]
  omega

end PathAndRainbow

section SubdigraphsAndDegrees

variable {V α : Type*}

/-- The spanning subdigraph of `G` keeping only arcs whose color lies in `C₀`. -/
def subdigraphColors (G : Digraph V) (c : V → V → α) (C₀ : Set α) : Digraph V where
  Adj u v := G.Adj u v ∧ c u v ∈ C₀

/-- Definitional unfolding of `subdigraphColors`. -/
lemma subdigraphColors_def (G : Digraph V) (c : V → V → α) (C₀ : Set α) :
    subdigraphColors G c C₀ = ⟨fun u v ↦ G.Adj u v ∧ c u v ∈ C₀⟩ := by rfl

/-- Adjacency in `subdigraphColors G c C₀`. -/
@[simp] theorem subdigraphColors_adj {G : Digraph V} {c : V → V → α} {C₀ : Set α} {u v : V} :
    (subdigraphColors G c C₀).Adj u v ↔ G.Adj u v ∧ c u v ∈ C₀ := by rfl

/-- `subdigraphColors G c C₀` is a subdigraph of `G`. -/
theorem subdigraphColors_le (G : Digraph V) (c : V → V → α) (C₀ : Set α) :
    subdigraphColors G c C₀ ≤ G :=
  fun _ _ h ↦ h.1

/-- `subdigraphColors G c C₀` inherits looplessness from `G`. -/
theorem isLoopless_subdigraphColors {G : Digraph V} (h : G.IsLoopless) (c : V → V → α)
    (C₀ : Set α) : (subdigraphColors G c C₀).IsLoopless :=
  h.anti (subdigraphColors_le G c C₀)

/-- The paper's notation `G[V₀, C₀]`: the subdigraph induced on `V₀` keeping only arcs whose
color lies in `C₀`. -/
def restrictVC (G : Digraph V) (c : V → V → α) (V₀ : Set V) (C₀ : Set α) : Digraph V₀ :=
  (subdigraphColors G c C₀).induce V₀

/-- Definitional unfolding of `restrictVC`. -/
lemma restrictVC_def (G : Digraph V) (c : V → V → α) (V₀ : Set V) (C₀ : Set α) :
    restrictVC G c V₀ C₀ = (subdigraphColors G c C₀).induce V₀ := by rfl

/-- Adjacency in `restrictVC G c V₀ C₀`. -/
@[simp] theorem restrictVC_adj {G : Digraph V} {c : V → V → α} {V₀ : Set V} {C₀ : Set α}
    {u v : V₀} :
    (restrictVC G c V₀ C₀).Adj u v ↔ G.Adj u.1 v.1 ∧ c u.1 v.1 ∈ C₀ := by
  rw [restrictVC_def, Digraph.induce_adj, subdigraphColors_adj]

/-- `restrictVC G c V₀ C₀` inherits looplessness from `G`. -/
theorem isLoopless_restrictVC {G : Digraph V} (h : G.IsLoopless) (c : V → V → α)
    (V₀ : Set V) (C₀ : Set α) : (restrictVC G c V₀ C₀).IsLoopless :=
  (isLoopless_subdigraphColors h c C₀).induce V₀

/-- `restrictVC G c V₀ C₀` inherits proper arc coloring from `G`. -/
theorem IsProperArcColoring.restrictVC {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) (V₀ : Set V) (C₀ : Set α) :
    IsProperArcColoring (restrictVC G c V₀ C₀) (fun u v ↦ c u.1 v.1) :=
  (hc.anti (subdigraphColors_le G c C₀)).induce V₀

/-- The finite set of colors appearing on arcs of a finite digraph `G` (`C(G)` in the paper). -/
noncomputable def usedColors [Fintype V] (G : Digraph V) (c : V → V → α) : Finset α := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V ↦ G.Adj e.1 e.2).image
    fun e ↦ c e.1 e.2

/-- Membership characterization of `usedColors G c`. -/
@[simp] theorem mem_usedColors_iff [Fintype V] {G : Digraph V} {c : V → V → α} {a : α} :
    a ∈ usedColors G c ↔ ∃ u v : V, G.Adj u v ∧ c u v = a := by
  classical
  simp only [usedColors, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]

/-- The paper's notation `deg^+(v, V₀; C₀)`: number of out-neighbors `w ∈ V₀` of `v` such that
`c v w ∈ C₀`. -/
noncomputable def outDegreeVC [Fintype V] (G : Digraph V) (c : V → V → α) (v : V)
    (V₀ : Set V) (C₀ : Set α) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ w ∈ V₀ ∧ c v w ∈ C₀).card

/-- Characterization of `outDegreeVC` via `Set.ncard`. -/
theorem outDegreeVC_eq_ncard [Fintype V] (G : Digraph V) (c : V → V → α) (v : V)
    (V₀ : Set V) (C₀ : Set α) :
    outDegreeVC G c v V₀ C₀ = ({w : V | G.Adj v w ∧ w ∈ V₀ ∧ c v w ∈ C₀}).ncard := by
  classical
  unfold outDegreeVC
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- For `v ∈ V₀`, the out-degree of `v` in `restrictVC G c V₀ C₀` equals `outDegreeVC`. -/
theorem outDegree_restrictVC [Fintype V] (G : Digraph V) (c : V → V → α) (V₀ : Set V)
    (C₀ : Set α) [Fintype V₀] (v : V₀) :
    (restrictVC G c V₀ C₀).outDegree v = outDegreeVC G c v.1 V₀ C₀ := by
  classical
  rw [Digraph.outDegree_eq_ncard, outDegreeVC_eq_ncard]
  rw [← Set.ncard_image_of_injective ((restrictVC G c V₀ C₀).outNeighborSet v)
    Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, restrictVC_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w', hw'⟩, ⟨hadj, hcol⟩, rfl⟩
    exact ⟨hadj, hw', hcol⟩
  · rintro ⟨hadj, hw', hcol⟩
    exact ⟨⟨w, hw'⟩, ⟨hadj, hcol⟩, rfl⟩

/-- Removing a finite set `F` of forbidden colors reduces a vertex's out-degree in a properly
arc-colored digraph by at most `#F`. -/
theorem outDegree_subdigraphColors_compl_ge [Fintype V] {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) (F : Finset α) (v : V) :
    G.outDegree v - F.card ≤ (subdigraphColors G c (F : Set α)ᶜ).outDegree v := by
  classical
  have hG : G.outDegree v = (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_coe_finset]
    congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]
  have hS : (subdigraphColors G c (F : Set α)ᶜ).outDegree v =
      (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ c v w ∉ F).card := by
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_coe_finset]
    congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]
  rw [hG, hS]
  set A := Finset.univ.filter fun w : V ↦ G.Adj v w
  set B := Finset.univ.filter fun w : V ↦ G.Adj v w ∧ c v w ∈ F
  set C := Finset.univ.filter fun w : V ↦ G.Adj v w ∧ c v w ∉ F
  have hpart : A.card = B.card + C.card := by
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro w hwB hwC
      simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hwB hwC
      exact hwC.2 hwB.2
    have hunion : A = B ∪ C := by
      ext w
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hB : B.card ≤ F.card := by
    have himg : (B.image (c v)).card = B.card := by
      apply Finset.card_image_of_injOn
      intro w₁ hw₁ w₂ hw₂ heq
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hc.out_inj hw₁.1 hw₂.1 heq
    rw [← himg]
    apply Finset.card_le_card
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw.2
  omega

end SubdigraphsAndDegrees

section RobustExpander

variable {V : Type*} [Fintype V]

/-- A finite directed graph `G` on `V` is a **robust `(ν, τ)`-out-expander** (in the sense of
Section 3 of `arXiv:2609.06706`) if every vertex subset `U : Finset V` with
`τ |V| ≤ |U| ≤ (1 - τ) |V|` satisfies `|RN^+_{ν, G}(U) \ U| ≥ ν |V|`. -/
def IsRobustExtOutExpander (G : Digraph V) (ν τ : ℝ) : Prop :=
  ∀ U : Finset V,
    τ * (Fintype.card V : ℝ) ≤ (#U : ℝ) →
    (#U : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    ν * (Fintype.card V : ℝ) ≤ (((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard : ℝ)

/-- Definitional unfolding of `IsRobustExtOutExpander`. -/
lemma isRobustExtOutExpander_def (G : Digraph V) (ν τ : ℝ) :
    IsRobustExtOutExpander G ν τ =
      ∀ U : Finset V,
        τ * (Fintype.card V : ℝ) ≤ (#U : ℝ) →
        (#U : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        ν * (Fintype.card V : ℝ) ≤
          (((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard : ℝ) := by rfl

/-- Characterization of `IsRobustExtOutExpander`. -/
@[simp] theorem isRobustExtOutExpander_iff {G : Digraph V} {ν τ : ℝ} :
    IsRobustExtOutExpander G ν τ ↔
      ∀ U : Finset V,
        τ * (Fintype.card V : ℝ) ≤ (#U : ℝ) →
        (#U : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        ν * (Fintype.card V : ℝ) ≤
          (((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard : ℝ) := by rfl

/-- `IsRobustExtOutExpander` is monotone in `G` and `τ`, and antitone in `ν`. -/
theorem IsRobustExtOutExpander.mono {G₁ G₂ : Digraph V} {ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : IsRobustExtOutExpander G₁ ν₁ τ₁) (hG : G₁ ≤ G₂) (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    IsRobustExtOutExpander G₂ ν₂ τ₂ := by
  intro U hlow hhigh
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have h1 : ν₁ * (Fintype.card V : ℝ) ≤
      (((G₁.robustOutNeighborhood ν₁ U : Set V) \ (U : Set V)).ncard : ℝ) :=
    h U (le_trans (mul_le_mul_of_nonneg_right hτ hn) hlow)
      (le_trans hhigh (mul_le_mul_of_nonneg_right (by linarith) hn))
  have hsub : (G₁.robustOutNeighborhood ν₁ U : Set V) \ (U : Set V) ⊆
      (G₂.robustOutNeighborhood ν₂ U : Set V) \ (U : Set V) :=
    Set.sdiff_subset_sdiff_left (Finset.coe_subset.mpr
      (Digraph.robustOutNeighborhood_mono hG hν Subset.rfl))
  have h2 : (((G₁.robustOutNeighborhood ν₁ U : Set V) \ (U : Set V)).ncard : ℝ) ≤
      (((G₂.robustOutNeighborhood ν₂ U : Set V) \ (U : Set V)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
  exact le_trans (mul_le_mul_of_nonneg_right hν hn) (le_trans h1 h2)

/-- Every `Digraph.IsRobustOutExpander` from `PaperLib` is also an `IsRobustExtOutExpander`. -/
theorem isRobustExtOutExpander_of_isRobustOutExpander {G : Digraph V} {ν τ : ℝ}
    (h : G.IsRobustOutExpander ν τ) : IsRobustExtOutExpander G ν τ := by
  classical
  intro U hlow hhigh
  have h1 : (#U : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(G.robustOutNeighborhood ν U) : ℝ) :=
    (Digraph.isRobustOutExpander_iff.mp h) U hlow hhigh
  have hdiff : ((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard =
      #(G.robustOutNeighborhood ν U \ U) := by
    rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  have hcard : #(G.robustOutNeighborhood ν U) ≤
      #(G.robustOutNeighborhood ν U \ U) + #U := by
    have hsub : G.robustOutNeighborhood ν U ⊆ (G.robustOutNeighborhood ν U \ U) ∪ U := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Finset.mem_union_right _ hxU
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [hdiff]
  have hcardR : (#(G.robustOutNeighborhood ν U) : ℝ) ≤
      (#(G.robustOutNeighborhood ν U \ U) : ℝ) + (#U : ℝ) := by
    exact_mod_cast hcard
  linarith

end RobustExpander

section GroupsAndCayley

variable {Γ : Type*} [Group Γ]

/-- A finite subset `S` of a group `Γ` is **rearrangeable** if there is an ordering
`L = [s₁, ..., s_k]` of `S` whose partial products `∏_{i=1}^j s_i` (`1 ≤ j ≤ k`) are all
distinct. -/
def IsRearrangeable (S : Finset Γ) : Prop :=
  ∃ L : List Γ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
    ((List.range L.length).map fun j ↦ (L.take (j + 1)).prod).Nodup

/-- Definitional unfolding of `IsRearrangeable`. -/
lemma isRearrangeable_def (S : Finset Γ) :
    IsRearrangeable S =
      ∃ L : List Γ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
        ((List.range L.length).map fun j ↦ (L.take (j + 1)).prod).Nodup := by rfl

/-- Characterization of `IsRearrangeable`. -/
@[simp] theorem isRearrangeable_iff {S : Finset Γ} :
    IsRearrangeable S ↔
      ∃ L : List Γ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
        ((List.range L.length).map fun j ↦ (L.take (j + 1)).prod).Nodup := by rfl

/-- The empty subset of any group is rearrangeable. -/
theorem isRearrangeable_empty : IsRearrangeable (∅ : Finset Γ) :=
  ⟨[], List.nodup_nil, fun x ↦ by simp, by simp⟩

/-- The directed Cayley graph `Cay(Γ, S)` with arcs `(g, g * s)` for `g ∈ Γ, s ∈ S`. -/
def cayleyDigraph (S : Finset Γ) : Digraph Γ where
  Adj g h := g⁻¹ * h ∈ S

/-- Definitional unfolding of `cayleyDigraph`. -/
lemma cayleyDigraph_def (S : Finset Γ) :
    cayleyDigraph S = ⟨fun g h ↦ g⁻¹ * h ∈ S⟩ := by rfl

/-- Adjacency in `cayleyDigraph S`. -/
@[simp] theorem cayleyDigraph_adj {S : Finset Γ} {g h : Γ} :
    (cayleyDigraph S).Adj g h ↔ g⁻¹ * h ∈ S := by rfl

/-- Canonical edge coloring of `Cay(Γ, S)` assigning color `s = g⁻¹ * h` to arc `(g, g * s)`. -/
def cayleyColor (g h : Γ) : Γ := g⁻¹ * h

/-- Definitional unfolding of `cayleyColor`. -/
lemma cayleyColor_def (g h : Γ) : cayleyColor g h = g⁻¹ * h := by rfl

/-- Evaluation of `cayleyColor`. -/
@[simp] theorem cayleyColor_apply (g h : Γ) : cayleyColor g h = g⁻¹ * h := by rfl

/-- `cayleyDigraph S` is loopless whenever `1 ∉ S`. -/
theorem isLoopless_cayleyDigraph {S : Finset Γ} (h1 : (1 : Γ) ∉ S) :
    (cayleyDigraph S).IsLoopless := by
  intro g h
  simp only [cayleyDigraph_adj, inv_mul_cancel] at h
  exact h1 h

/-- `cayleyColor` is a proper arc coloring of `cayleyDigraph S`. -/
theorem isProperArcColoring_cayleyDigraph (S : Finset Γ) :
    IsProperArcColoring (cayleyDigraph S) cayleyColor := by
  refine ⟨fun v u₁ u₂ _ _ heq ↦ ?_, fun u₁ u₂ v _ _ heq ↦ ?_⟩
  · simpa [cayleyColor] using heq
  · simp only [cayleyColor_apply] at heq
    exact inv_injective (mul_right_cancel heq)

/-- For a finite group `Γ`, `cayleyDigraph S` is `#S`-regular. -/
theorem isRegularOfDegree_cayleyDigraph [Fintype Γ] (S : Finset Γ) :
    (cayleyDigraph S).IsRegularOfDegree S.card := by
  classical
  intro g
  constructor
  · rw [Digraph.outDegree_eq_ncard]
    have hset : (cayleyDigraph S).outNeighborSet g = (fun s ↦ g * s) '' (S : Set Γ) := by
      ext h
      simp only [Digraph.mem_outNeighborSet_iff, cayleyDigraph_adj, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hh; exact ⟨g⁻¹ * h, hh, mul_inv_cancel_left g h⟩
      · rintro ⟨s, hs, rfl⟩; simpa using hs
    rw [hset, Set.ncard_image_of_injective _ (mul_right_injective g), Set.ncard_coe_finset]
  · rw [Digraph.inDegree_eq_ncard]
    have hset : (cayleyDigraph S).inNeighborSet g = (fun s ↦ g * s⁻¹) '' (S : Set Γ) := by
      ext h
      simp only [Digraph.mem_inNeighborSet_iff, cayleyDigraph_adj, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hh
        refine ⟨h⁻¹ * g, hh, ?_⟩
        simp [mul_inv_rev]
      · rintro ⟨s, hs, rfl⟩
        simp [mul_inv_rev, hs]
    have hinj : Function.Injective (fun s : Γ ↦ g * s⁻¹) := fun s₁ s₂ h ↦
      inv_injective (mul_left_cancel h)
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- Telescoping identity for a vertex list `P` starting at `g`: the `j`-th vertex after `g`
equals `g` times the `j`-th partial product of `pathColors cayleyColor P`. -/
theorem getElem_eq_mul_prod_pathColors_cayley {P : List Γ} {g : Γ} (hhead : P.head? = some g)
    {j : ℕ} (hj : j < (pathColors cayleyColor P).length) :
    g * ((pathColors cayleyColor P).take (j + 1)).prod =
      P[j + 1]'(by simp only [length_pathColors, pathLength_def] at hj; omega) := by
  induction P generalizing g j with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil => simp at hj
    | cons b t' =>
      cases j with
      | zero =>
        simp [cayleyColor]
      | succ j' =>
        simp only [pathColors_cons_cons, List.take_succ_cons, List.prod_cons, cayleyColor_apply]
        rw [← mul_assoc, mul_inv_cancel_left]
        have hj' : j' < (pathColors cayleyColor (b :: t')).length := by
          simp only [pathColors_cons_cons, List.length_cons] at hj
          omega
        exact ih rfl hj'

/-- A rainbow path `P` in `cayleyDigraph S` yields a rearrangeable subset `S' ⊆ S` of size
`pathLength P`. -/
theorem exists_isRearrangeable_of_isRainbowPath_cayley {S : Finset Γ}
    {P : List Γ} (hP : IsRainbowPath (cayleyDigraph S) cayleyColor P) :
    ∃ S' : Finset Γ, S' ⊆ S ∧ S'.card = pathLength P ∧ IsRearrangeable S' := by
  classical
  set L := pathColors cayleyColor P
  refine ⟨L.toFinset, ?_, ?_, L, hP.2, fun x ↦ by simp, ?_⟩
  · intro s hs
    rw [List.mem_toFinset] at hs
    simp only [L, pathColors_def, List.mem_map] at hs
    rcases hs with ⟨e, he, rfl⟩
    exact mem_pathArcs_adj hP.1.isChain he
  · rw [List.toFinset_card_of_nodup hP.2, length_pathColors]
  · cases P with
    | nil => exact absurd rfl hP.1.ne_nil
    | cons g t =>
      rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ heq
      have hlen : (List.range L.length).length = L.length := List.length_range
      have hi₁ : i₁ < L.length := by simpa [List.length_map, hlen] using i₁.isLt
      have hi₂ : i₂ < L.length := by simpa [List.length_map, hlen] using i₂.isLt
      simp only [List.getElem_map, List.getElem_range] at heq
      have h1 := getElem_eq_mul_prod_pathColors_cayley (P := g :: t) (g := g) rfl hi₁
      have h2 := getElem_eq_mul_prod_pathColors_cayley (P := g :: t) (g := g) rfl hi₂
      have hLlen : L.length = t.length := by
        simp [L, length_pathColors, pathLength_def]
      have hlt₁ : i₁.1 + 1 < (g :: t).length := by simp; omega
      have hlt₂ : i₂.1 + 1 < (g :: t).length := by simp; omega
      have hv : (g :: t)[i₁.1 + 1]'hlt₁ = (g :: t)[i₂.1 + 1]'hlt₂ := by
        rw [← h1, ← h2, heq]
      have hinj := List.nodup_iff_injective_getElem.mp hP.1.nodup
      have hidx : (⟨i₁.1 + 1, hlt₁⟩ : Fin (g :: t).length) = ⟨i₂.1 + 1, hlt₂⟩ := hinj hv
      have : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)

end GroupsAndCayley

end

end Papers.arxiv_2609_06706
