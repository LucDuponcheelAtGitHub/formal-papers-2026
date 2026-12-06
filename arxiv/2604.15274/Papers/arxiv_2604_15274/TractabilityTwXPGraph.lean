module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.ComplexityDefs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Separator-Component Graph Model and Enumerators for Treewidth `XP` (`arXiv:2604.15274`)

This module defines the indexed mixed-graph primitives, BFS connected components, sorted separator
enumerator `xpSubsets`, coloring enumerator `xpColorings`, and the size-graded separator-component
dynamic programming algorithms (`xpGoodTD`, `xpAllHasTD`, `xpGoodCol`, `xpAllDP`,
`xpCheckWidthAndColor`) for **Corollary 16** (`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`) under
standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».xpEdgeBool`, `xpArcBool`, `xpUndirAdj`, `xpComp`, `xpInsert`,
  `xpSubsets`, `xpColorings`, `xpExtendCol`, `xpValidExt`, `xpProperOn`: indexed separator-DP
  primitives.
* `Papers.«arxiv-2604.15274».xpGoodTD`, `xpAllHasTD`, `xpGoodCol`, `xpAllDP`, `xpCappedBudget`,
  `xpCheckWidthAndColor`: joint width-detection and mixed-coloring separator-component DP.
* `Papers.«arxiv-2604.15274».xpGraph`, `IsSortedSubset`, `xpComplSet`, `xpReachable`: index-space
  graph model on `Fin G.vertices.dedup.length`.

## Main results

* `Papers.«arxiv-2604.15274».mem_xpComp_iff`, `xpComp_child_subset`: exact BFS component and child
  component shrink specifications.
* `Papers.«arxiv-2604.15274».xpSubsets_complete`, `xpColorings_complete`: exhaustiveness and
  duplicate-freedom in the zero-truncation regime.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib

/-! ### 1. Indexed Mixed-Graph Primitives and Separator-Component DP Definitions -/

/-- Undirected-edge test between deduplicated vertex indices `i, j` in `V = G.vertices.dedup`. -/
@[expose]
def xpEdgeBool (G : MixedGraphInstance) (V : List ℕ) (i j : ℕ) : Bool :=
  let u := V.getD i 0
  let v := V.getD j 0
  decide (u ≠ v) && (decide ((u, v) ∈ G.edges) || decide ((v, u) ∈ G.edges)) &&
    !decide ((u, v) ∈ G.arcs) && !decide ((v, u) ∈ G.arcs)

/-- Directed-arc test from index `i` to index `j` in `V = G.vertices.dedup`. -/
@[expose]
def xpArcBool (G : MixedGraphInstance) (V : List ℕ) (i j : ℕ) : Bool :=
  let u := V.getD i 0
  let v := V.getD j 0
  decide (u ≠ v) && decide ((u, v) ∈ G.arcs)

/-- Underlying undirected adjacency test between indices `i, j` in `V`. -/
@[expose]
def xpUndirAdj (G : MixedGraphInstance) (V : List ℕ) (i j : ℕ) : Bool :=
  xpEdgeBool G V i j || xpArcBool G V i j || xpArcBool G V j i

/-- One BFS expansion step inside `{0, ..., V.length - 1} \ S`. -/
@[expose]
def xpCompRound (G : MixedGraphInstance) (V : List ℕ) (S : List ℕ) (reach : List ℕ) : List ℕ :=
  (List.range V.length).filter fun z ↦
    decide (z ∈ reach) ||
      (!decide (z ∈ S) && reach.any fun y ↦ xpUndirAdj G V y z)

/-- Connected component of index `u` in `G \ S`, strictly increasing in `0 .. V.length - 1`.
Returns `[]` when `u ≥ V.length` or `u ∈ S`. -/
@[expose]
def xpComp (G : MixedGraphInstance) (V : List ℕ) (S : List ℕ) (u : ℕ) : List ℕ :=
  if decide (u < V.length) && !decide (u ∈ S) then
    (List.range V.length).foldl (fun reach _ ↦ xpCompRound G V S reach) [u]
  else []

/-- Sorted insertion of `v < n` into `S`, keeping elements strictly increasing in `0 .. n - 1`. -/
@[expose]
def xpInsert (n : ℕ) (S : List ℕ) (v : ℕ) : List ℕ :=
  (List.range n).filter fun u ↦ decide (u = v) || decide (u ∈ S)

/-- Strictly increasing lists of elements `< n` of length `≤ w + 1`, capped at length `P`. -/
@[expose]
def xpSubsets (n w P : ℕ) : List (List ℕ) :=
  (List.range (w + 1)).foldl
    (fun acc r ↦
      let cur := acc.filter fun S ↦ decide (S.length = r)
      let ext := cur.flatMap fun S ↦
        ((List.range n).filter fun u ↦
          if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
      (acc ++ ext).take P)
    [[]]

/-- All color tuples `φ : List ℕ` of length `S.length` with entries `< k`, capped at length `P`. -/
@[expose]
def xpColorings (k : ℕ) (S : List ℕ) (P : ℕ) : List (List ℕ) :=
  S.foldl (fun acc _ ↦ (acc.flatMap fun φ ↦ (List.range k).map fun c ↦ φ ++ [c]).take P) [[]]

/-- Extends coloring `φ` on separator `S` by assigning color `cv` to `v`, evaluated along `S₁`. -/
@[expose]
def xpExtendCol (S φ : List ℕ) (v cv : ℕ) (S₁ : List ℕ) : List ℕ :=
  S₁.map fun x ↦ if decide (x = v) then cv else φ.getD (S.idxOf x) 0

theorem xpExtendCol_eq (S φ : List ℕ) (v cv : ℕ) (S₁ : List ℕ) :
    xpExtendCol S φ v cv S₁ =
      S₁.map fun x ↦ if decide (x = v) then cv else φ.getD (S.idxOf x) 0 := rfl

@[simp]
theorem length_xpExtendCol (S φ : List ℕ) (v cv : ℕ) (S₁ : List ℕ) :
    (xpExtendCol S φ v cv S₁).length = S₁.length := List.length_map _

theorem getElem_xpExtendCol (S φ : List ℕ) (v cv : ℕ) (S₁ : List ℕ) (i : ℕ)
    (hi : i < (xpExtendCol S φ v cv S₁).length) :
    (xpExtendCol S φ v cv S₁)[i] =
      if decide (S₁[i]'(length_xpExtendCol S φ v cv S₁ ▸ hi) = v) then cv
      else φ.getD (S.idxOf (S₁[i]'(length_xpExtendCol S φ v cv S₁ ▸ hi))) 0 := by
  unfold xpExtendCol
  exact List.getElem_map _

/-- Checks whether assigning color `cv` to `v` respects all edges and arcs between `S₀` and `v`. -/
@[expose]
def xpValidExt (G : MixedGraphInstance) (V S φ S₀ : List ℕ) (v cv : ℕ) : Bool :=
  S₀.all fun s ↦
    let cs := φ.getD (S.idxOf s) 0
    (!xpEdgeBool G V s v || decide (cs ≠ cv)) &&
      (!xpArcBool G V s v || decide (cs < cv)) &&
      (!xpArcBool G V v s || decide (cv < cs))

theorem xpValidExt_eq_true_iff (G : MixedGraphInstance) (V S φ S₀ : List ℕ) (v cv : ℕ) :
    xpValidExt G V S φ S₀ v cv = true ↔
      ∀ s ∈ S₀,
        let cs := φ.getD (S.idxOf s) 0
        (xpEdgeBool G V s v = true → cs ≠ cv) ∧
        (xpArcBool G V s v = true → cs < cv) ∧
        (xpArcBool G V v s = true → cv < cs) := by
  unfold xpValidExt
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, decide_eq_true_eq, imp_iff_not_or, ne_eq, and_assoc]

/-- Checks whether coloring `φ` (aligned with `S`) is proper on the induced subgraph `G[S]`. -/
@[expose]
def xpProperOn (G : MixedGraphInstance) (V S φ : List ℕ) : Bool :=
  (List.range S.length).all fun i ↦
    (List.range S.length).all fun j ↦
      let si := S.getD i 0
      let sj := S.getD j 0
      let ci := φ.getD i 0
      let cj := φ.getD j 0
      (!xpEdgeBool G V si sj || decide (ci ≠ cj)) &&
        (!xpArcBool G V si sj || decide (ci < cj))

theorem xpProperOn_eq_true_iff_getD (G : MixedGraphInstance) (V S φ : List ℕ) :
    xpProperOn G V S φ = true ↔
      ∀ i < S.length, ∀ j < S.length,
        (xpEdgeBool G V (S.getD i 0) (S.getD j 0) = true → φ.getD i 0 ≠ φ.getD j 0) ∧
        (xpArcBool G V (S.getD i 0) (S.getD j 0) = true → φ.getD i 0 < φ.getD j 0) := by
  unfold xpProperOn
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, imp_iff_not_or]

/-- Size-graded separator-decomposition table `xpGoodTD` storing `(S, u)` pairs for width `w`. -/
@[expose]
def xpGoodTD (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) : List (List ℕ × ℕ) :=
  let subs := xpSubsets V.length w P
  (List.range V.length).foldl
    (fun good idx ↦
      let sz := idx + 1
      let newly := subs.flatMap fun S ↦
        ((List.range V.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp G V S u
            decide (C.headD V.length = u) && decide (C.length = sz) &&
              let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
              decide (S₀.length ≤ w) &&
                C.any fun v ↦
                  let S₁ := xpInsert V.length S₀ v
                  (C.filter fun z ↦
                    decide (z ≠ v) && decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                      decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
      (good ++ newly).take P)
    []

/-- True iff every component of `G` has a width-`w` separator decomposition in `xpGoodTD`. -/
@[expose]
def xpAllHasTD (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) : Bool :=
  let good := xpGoodTD G V w P
  ((List.range V.length).filter fun u ↦ decide ((xpComp G V [] u).headD V.length = u)).all fun u ↦
    decide (([], u) ∈ good)

theorem xpAllHasTD_eq_true_iff (G : MixedGraphInstance) (V : List ℕ) (w P : ℕ) :
    xpAllHasTD G V w P = true ↔
      ∀ u < V.length, (xpComp G V [] u).headD V.length = u → ([], u) ∈ xpGoodTD G V w P := by
  unfold xpAllHasTD
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq, and_imp]

/-- Size-graded coloring DP table `xpGoodCol` storing `((S, u), φ)` triples for width `w`. -/
@[expose]
def xpGoodCol (G : MixedGraphInstance) (V : List ℕ) (k w P : ℕ) :
    List ((List ℕ × ℕ) × List ℕ) :=
  let subs := xpSubsets V.length w P
  (List.range V.length).foldl
    (fun good idx ↦
      let sz := idx + 1
      let newly := subs.flatMap fun S ↦
        let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
        ((List.range V.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp G V S u
            decide (C.headD V.length = u) && decide (C.length = sz)).flatMap fun u ↦
          let C := xpComp G V S u
          let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
          if decide (S₀.length ≤ w) then
            (cols.filter fun φ ↦
              C.any fun v ↦
                (List.range k).any fun cv ↦
                  xpValidExt G V S φ S₀ v cv &&
                    let S₁ := xpInsert V.length S₀ v
                    let φ₁ := xpExtendCol S φ v cv S₁
                    (C.filter fun z ↦
                      decide (z ≠ v) &&
                        decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                        decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
          else []
      (good ++ newly).take P)
    []

/-- True iff every connected component of `G` is `k`-colorable under the width-`w` coloring DP. -/
@[expose]
def xpAllDP (G : MixedGraphInstance) (V : List ℕ) (k w P : ℕ) : Bool :=
  let good := xpGoodCol G V k w P
  ((List.range V.length).filter fun u ↦ decide ((xpComp G V [] u).headD V.length = u)).all fun u ↦
    decide ((([], u), []) ∈ good)

theorem xpAllDP_eq_true_iff (G : MixedGraphInstance) (V : List ℕ) (k w P : ℕ) :
    xpAllDP G V k w P = true ↔
      ∀ u < V.length, (xpComp G V [] u).headD V.length = u →
        (([], u), []) ∈ xpGoodCol G V k w P := by
  unfold xpAllDP
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq, and_imp]

/-- Capped color budget `min (|V| + 1) k` for a `MixedColoringInstance`. -/
@[expose]
def xpCappedBudget (x : MixedColoringInstance) : ℕ :=
  min (x.graph.vertices.length + 1) x.k

theorem xpCappedBudget_eq (x : MixedColoringInstance) :
    xpCappedBudget x = min (x.graph.vertices.length + 1) x.k := rfl

/-- Combined per-width check returning `(xpAllHasTD, xpAllDP)` for width `w` and budget `P`. -/
@[expose]
def xpCheckWidthAndColor (x : MixedColoringInstance) (w P : ℕ) : Bool × Bool :=
  let V := x.graph.vertices.dedup
  let k := xpCappedBudget x
  (xpAllHasTD x.graph V w P, xpAllDP x.graph V k w P)

theorem xpCheckWidthAndColor_eq (x : MixedColoringInstance) (w P : ℕ) :
    xpCheckWidthAndColor x w P =
      (xpAllHasTD x.graph x.graph.vertices.dedup w P,
        xpAllDP x.graph x.graph.vertices.dedup (xpCappedBudget x) w P) := rfl

/-! ### 2. Index-Space Graph Model and BFS Component Specification -/

/-- Canonical vertex-index bijection `Fin G.vertices.dedup.length ≃ {v // v ∈ G.vertices}`. -/
@[expose]
def xpVertEquiv (G : MixedGraphInstance) :
    Fin G.vertices.dedup.length ≃ {v // v ∈ G.vertices} where
  toFun i := ⟨G.vertices.dedup[i.1], List.mem_dedup.mp (List.getElem_mem i.2)⟩
  invFun v := ⟨G.vertices.dedup.idxOf v.1, List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr v.2)⟩
  left_inv i := by
    apply Fin.ext
    have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem i.2)
    exact (List.Nodup.getElem_inj_iff G.vertices.nodup_dedup).mp (List.getElem_idxOf hlt)
  right_inv v := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr v.2))

/-- Mixed graph transported to `Fin G.vertices.dedup.length` via `xpVertEquiv`. -/
@[expose]
def xpGraph (G : MixedGraphInstance) : MixedGraph (Fin G.vertices.dedup.length) where
  edgeGraph := G.toMixedGraph.edgeGraph.comap (xpVertEquiv G)
  arcGraph := { Adj := fun i j ↦ G.toMixedGraph.Arc (xpVertEquiv G i) (xpVertEquiv G j) }
  arc_loopless := PaperLib.Digraph.isLoopless_iff.mpr fun _ h ↦
    PaperLib.Digraph.isLoopless_iff.mp G.toMixedGraph.arc_loopless _ h
  disjoint_edge_arc := fun he ha ↦ G.toMixedGraph.disjoint_edge_arc he ha

theorem xpGraph_colorable_iff (G : MixedGraphInstance) (k : ℕ) :
    (xpGraph G).Colorable k ↔ G.toMixedGraph.Colorable k := by
  constructor
  · rintro ⟨c⟩
    exact ⟨{
      color := fun v ↦ c.color ((xpVertEquiv G).symm v)
      valid_edge := fun {u v} he ↦ c.valid_edge (by
        change G.toMixedGraph.Edge (xpVertEquiv G ((xpVertEquiv G).symm u))
          (xpVertEquiv G ((xpVertEquiv G).symm v))
        simpa using he)
      valid_arc := fun {u v} ha ↦ c.valid_arc (by
        change G.toMixedGraph.Arc (xpVertEquiv G ((xpVertEquiv G).symm u))
          (xpVertEquiv G ((xpVertEquiv G).symm v))
        simpa using ha) }⟩
  · rintro ⟨c⟩
    exact ⟨{
      color := fun i ↦ c.color (xpVertEquiv G i)
      valid_edge := fun he ↦ c.valid_edge he
      valid_arc := fun ha ↦ c.valid_arc ha }⟩

theorem xpEdgeBool_eq_true_iff (G : MixedGraphInstance)
    (i j : Fin G.vertices.dedup.length) :
    xpEdgeBool G G.vertices.dedup i.1 j.1 = true ↔ (xpGraph G).Edge i j := by
  change xpEdgeBool G G.vertices.dedup i.1 j.1 = true ↔
    G.toMixedGraph.Edge (xpVertEquiv G i) (xpVertEquiv G j)
  unfold xpEdgeBool
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2,
    Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, MixedGraphInstance.toMixedGraph_edge_iff,
    xpVertEquiv, Equiv.coe_fn_mk, Subtype.ext_iff, ne_eq]
  tauto

theorem xpArcBool_eq_true_iff (G : MixedGraphInstance)
    (i j : Fin G.vertices.dedup.length) :
    xpArcBool G G.vertices.dedup i.1 j.1 = true ↔ (xpGraph G).Arc i j := by
  change xpArcBool G G.vertices.dedup i.1 j.1 = true ↔
    G.toMixedGraph.Arc (xpVertEquiv G i) (xpVertEquiv G j)
  unfold xpArcBool
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2,
    Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, MixedGraphInstance.toMixedGraph_arc_iff,
    xpVertEquiv, Equiv.coe_fn_mk, Subtype.ext_iff, ne_eq]

theorem xpUndirAdj_eq_true_iff (G : MixedGraphInstance)
    (i j : Fin G.vertices.dedup.length) :
    xpUndirAdj G G.vertices.dedup i.1 j.1 = true ↔ (xpGraph G).underlyingGraph.Adj i j := by
  unfold xpUndirAdj
  rw [Bool.or_eq_true, Bool.or_eq_true, xpEdgeBool_eq_true_iff, xpArcBool_eq_true_iff,
    xpArcBool_eq_true_iff, MixedGraph.underlyingGraph_adj]
  tauto

/-- Predicate for strictly increasing lists of indices `< n`. -/
@[expose]
def IsSortedSubset (n : ℕ) (S : List ℕ) : Prop :=
  S.Pairwise (· < ·) ∧ ∀ x ∈ S, x < n

theorem isSortedSubset_filter_range {n : ℕ} (p : ℕ → Bool) :
    IsSortedSubset n ((List.range n).filter p) :=
  ⟨List.pairwise_lt_range.filter p, fun _ hx ↦ List.mem_range.mp (List.mem_filter.mp hx).1⟩

theorem IsSortedSubset.nodup {n : ℕ} {S : List ℕ} (h : IsSortedSubset n S) : S.Nodup :=
  h.1.imp fun hlt ↦ Nat.ne_of_lt hlt

theorem IsSortedSubset.filter {n : ℕ} {S : List ℕ} (h : IsSortedSubset n S) (p : ℕ → Bool) :
    IsSortedSubset n (S.filter p) :=
  ⟨h.1.filter p, fun x hx ↦ h.2 x (List.mem_of_mem_filter hx)⟩

theorem isSortedSubset_eq_of_mem_iff {n : ℕ} {S₁ S₂ : List ℕ}
    (h₁ : IsSortedSubset n S₁) (h₂ : IsSortedSubset n S₂)
    (hmem : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ := by
  have hgen : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hm
      cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hm b).mpr List.mem_cons_self) (List.not_mem_nil)
    | cons a xs ih =>
      intro l₂ hp1 hp2 hm
      cases l₂ with
      | nil => exact absurd ((hm a).mp List.mem_cons_self) (List.not_mem_nil)
      | cons b ys =>
        have hp1' := List.pairwise_cons.mp hp1
        have hp2' := List.pairwise_cons.mp hp2
        have hab : a = b := by
          have ha : a ∈ b :: ys := (hm a).mp List.mem_cons_self
          have hb : b ∈ a :: xs := (hm b).mpr List.mem_cons_self
          rcases List.mem_cons.mp ha with rfl | hays
          · rfl
          · rcases List.mem_cons.mp hb with rfl | hbxs
            · rfl
            · have := hp1'.1 b hbxs; have := hp2'.1 a hays; omega
        subst hab
        congr 1
        refine ih ys hp1'.2 hp2'.2 fun x ↦ ?_
        constructor
        · intro hx
          have hne : x ≠ a := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ (hp1'.1 x hx)
          exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
        · intro hx
          have hne : x ≠ a := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ (hp2'.1 x hx)
          exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne
  exact hgen S₁ S₂ h₁.1 h₂.1 hmem

theorem isSortedSubset_xpInsert {n : ℕ} (S : List ℕ) (v : ℕ) :
    IsSortedSubset n (xpInsert n S v) :=
  isSortedSubset_filter_range _

theorem mem_xpInsert_iff {n : ℕ} {S : List ℕ} {v : ℕ}
    (hS : ∀ x ∈ S, x < n) (hv : v < n) (x : ℕ) :
    x ∈ xpInsert n S v ↔ x = v ∨ x ∈ S := by
  unfold xpInsert
  simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h ↦ h.2
  · rintro (rfl | hx)
    · exact ⟨hv, Or.inl rfl⟩
    · exact ⟨hS x hx, Or.inr hx⟩

theorem length_xpInsert_of_not_mem {n : ℕ} {S : List ℕ} {v : ℕ}
    (hS : IsSortedSubset n S) (hv : v < n) (hnv : v ∉ S) :
    (xpInsert n S v).length = S.length + 1 := by
  have hnd1 : (xpInsert n S v).Nodup := (isSortedSubset_xpInsert S v).nodup
  have hnd2 : (v :: S).Nodup := List.nodup_cons.mpr ⟨hnv, hS.nodup⟩
  have hperm : (xpInsert n S v).Perm (v :: S) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ by
      rw [mem_xpInsert_iff hS.2 hv, List.mem_cons]
  simpa using hperm.length_eq

/-- Set of vertex indices in `Fin G.vertices.dedup.length` outside `S`. -/
@[expose]
def xpComplSet (G : MixedGraphInstance) (S : List ℕ) : Set (Fin G.vertices.dedup.length) :=
  {i | i.1 ∉ S}

/-- Reachability in `(xpGraph G).underlyingGraph.induce (xpComplSet G S)`. -/
@[expose]
def xpReachable (G : MixedGraphInstance) (S : List ℕ)
    (u z : Fin G.vertices.dedup.length) : Prop :=
  ∃ (hu : u ∈ xpComplSet G S) (hz : z ∈ xpComplSet G S),
    ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Reachable ⟨u, hu⟩ ⟨z, hz⟩

private def xpCompAt (G : MixedGraphInstance) (V S : List ℕ) (u r : ℕ) : List ℕ :=
  (List.range r).foldl (fun reach _ ↦ xpCompRound G V S reach) [u]

private theorem xpCompAt_lt {G : MixedGraphInstance} {S : List ℕ}
    {u : ℕ} (hu : u < G.vertices.dedup.length) (huS : u ∉ S) (r : ℕ) :
    ∀ z ∈ xpCompAt G G.vertices.dedup S u r, z < G.vertices.dedup.length ∧ z ∉ S := by
  induction r with
  | zero =>
    intro z hz
    simp only [xpCompAt, List.range_zero, List.foldl_nil, List.mem_singleton] at hz
    subst hz; exact ⟨hu, huS⟩
  | succ r ih =>
    intro z hz
    have heq : xpCompAt G G.vertices.dedup S u (r + 1) =
        xpCompRound G G.vertices.dedup S (xpCompAt G G.vertices.dedup S u r) := by
      simp [xpCompAt, List.range_succ, List.foldl_append]
    rw [heq] at hz
    unfold xpCompRound at hz
    simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hz
    rcases hz.2 with h1 | ⟨h2, _⟩
    · exact ih z h1
    · exact ⟨hz.1, h2⟩

private theorem mem_xpCompAt_iff {G : MixedGraphInstance} {S : List ℕ}
    (u : Fin G.vertices.dedup.length) (huS : u.1 ∉ S) (r : ℕ)
    (z : Fin G.vertices.dedup.length) :
    z.1 ∈ xpCompAt G G.vertices.dedup S u.1 r ↔
      ∃ (hzS : z.1 ∉ S)
        (w : ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Walk ⟨u, huS⟩ ⟨z, hzS⟩),
        w.length ≤ r := by
  induction r generalizing z with
  | zero =>
    simp only [xpCompAt, List.range_zero, List.foldl_nil, List.mem_singleton, Nat.le_zero]
    constructor
    · intro h
      have hzu : z = u := Fin.ext h
      subst hzu
      exact ⟨huS, SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨_, w, hw⟩
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
  | succ r ih =>
    have heq : xpCompAt G G.vertices.dedup S u.1 (r + 1) =
        xpCompRound G G.vertices.dedup S (xpCompAt G G.vertices.dedup S u.1 r) := by
      simp [xpCompAt, List.range_succ, List.foldl_append]
    rw [heq]
    unfold xpCompRound
    simp only [List.mem_filter, List.mem_range, z.2, true_and, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true]
    constructor
    · rintro (hprev | ⟨hzS, y, hy, hadj⟩)
      · obtain ⟨hzS, w, hw⟩ := (ih z).mp hprev
        exact ⟨hzS, w, hw.trans (Nat.le_succ r)⟩
      · have hy_lt := (xpCompAt_lt u.2 huS r y hy).1
        obtain ⟨hyS, w, hw⟩ := (ih ⟨y, hy_lt⟩).mp hy
        have hadj' : ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Adj
            ⟨⟨y, hy_lt⟩, hyS⟩ ⟨z, hzS⟩ :=
          (xpUndirAdj_eq_true_iff G ⟨y, hy_lt⟩ z).mp hadj
        exact ⟨hzS, w.concat hadj', by rw [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨hzS, w, hw⟩
      by_cases hle : w.length ≤ r
      · exact Or.inl ((ih z).mpr ⟨hzS, w, hle⟩)
      · right
        refine ⟨hzS, ?_⟩
        have hpos : 0 < w.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
        cases hrev : w.reverse with
        | nil => simp [hrev] at hpos
        | @cons _ y _ hadj rest =>
          have hlen_rest : rest.length ≤ r := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          refine ⟨y.1.1, (ih y.1).mpr ⟨y.2, rest.reverse, by
            rw [SimpleGraph.Walk.length_reverse]; exact hlen_rest⟩, ?_⟩
          exact (xpUndirAdj_eq_true_iff G y.1 z).mpr hadj.symm

theorem isSortedSubset_xpComp (G : MixedGraphInstance) (S : List ℕ) (u : ℕ) :
    IsSortedSubset G.vertices.dedup.length (xpComp G G.vertices.dedup S u) := by
  unfold xpComp
  split_ifs with h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    cases hn : G.vertices.dedup.length with
    | zero => omega
    | succ m =>
      have heq : (List.range (m + 1)).foldl
          (fun reach _ ↦ xpCompRound G G.vertices.dedup S reach) [u] =
          xpCompRound G G.vertices.dedup S ((List.range m).foldl
            (fun reach _ ↦ xpCompRound G G.vertices.dedup S reach) [u]) := by
        simp [List.range_succ, List.foldl_append]
      rw [heq]
      have hsub := isSortedSubset_filter_range (n := G.vertices.dedup.length)
        (fun z ↦ decide (z ∈ (List.range m).foldl
            (fun reach _ ↦ xpCompRound G G.vertices.dedup S reach) [u]) ||
          (!decide (z ∈ S) && ((List.range m).foldl
            (fun reach _ ↦ xpCompRound G G.vertices.dedup S reach) [u]).any
            fun y ↦ xpUndirAdj G G.vertices.dedup y z))
      simpa [xpCompRound, hn] using hsub
  · exact ⟨List.Pairwise.nil, fun _ hm ↦ nomatch hm⟩

theorem mem_xpComp_iff {G : MixedGraphInstance} {S : List ℕ}
    (u : Fin G.vertices.dedup.length) (huS : u.1 ∉ S) (z : ℕ) :
    z ∈ xpComp G G.vertices.dedup S u.1 ↔
      ∃ hz : z < G.vertices.dedup.length, xpReachable G S u ⟨z, hz⟩ := by
  unfold xpComp
  simp only [decide_eq_true u.2, decide_eq_false huS, Bool.not_false, Bool.and_self, ↓reduceIte]
  constructor
  · intro hz
    have hlt := (xpCompAt_lt u.2 huS G.vertices.dedup.length z hz).1
    obtain ⟨hzS, w, _⟩ := (mem_xpCompAt_iff u huS G.vertices.dedup.length ⟨z, hlt⟩).mp hz
    exact ⟨hlt, huS, hzS, ⟨w⟩⟩
  · rintro ⟨hz, _, hzS, ⟨w⟩⟩
    classical
    refine (mem_xpCompAt_iff u huS G.vertices.dedup.length ⟨z, hz⟩).mpr ⟨hzS, w.toPath.1, ?_⟩
    have hnd := w.toPath.2.support_nodup
    have hcard := hnd.length_le_card.trans (by
      simpa [Fintype.card_fin] using
        Fintype.card_le_of_injective
          (Subtype.val : ↑(xpComplSet G S) → Fin G.vertices.dedup.length)
          Subtype.val_injective)
    rw [SimpleGraph.Walk.length_support] at hcard
    omega

theorem self_mem_xpComp {G : MixedGraphInstance} {S : List ℕ}
    (u : Fin G.vertices.dedup.length) (huS : u.1 ∉ S) :
    u.1 ∈ xpComp G G.vertices.dedup S u.1 :=
  (mem_xpComp_iff u huS u.1).mpr ⟨u.2, huS, huS, SimpleGraph.Reachable.refl _⟩

theorem xpComp_eq_of_mem {G : MixedGraphInstance} {S : List ℕ}
    {u z : Fin G.vertices.dedup.length} (huS : u.1 ∉ S)
    (hz : z.1 ∈ xpComp G G.vertices.dedup S u.1) :
    xpComp G G.vertices.dedup S z.1 = xpComp G G.vertices.dedup S u.1 := by
  obtain ⟨_, _, hzS, hreach⟩ := (mem_xpComp_iff u huS z.1).mp hz
  refine isSortedSubset_eq_of_mem_iff (isSortedSubset_xpComp G S z.1)
    (isSortedSubset_xpComp G S u.1) fun w ↦ ?_
  rw [mem_xpComp_iff z hzS, mem_xpComp_iff u huS]
  exact ⟨fun ⟨hw, _, hwS, hr⟩ ↦ ⟨hw, huS, hwS, hreach.trans hr⟩,
    fun ⟨hw, _, hwS, hr⟩ ↦ ⟨hw, hzS, hwS, hreach.symm.trans hr⟩⟩

theorem xpComp_headD_mem {G : MixedGraphInstance} {S : List ℕ}
    (u : Fin G.vertices.dedup.length) (huS : u.1 ∉ S) :
    (xpComp G G.vertices.dedup S u.1).headD G.vertices.dedup.length ∈
      xpComp G G.vertices.dedup S u.1 := by
  have hmem := self_mem_xpComp u huS
  cases h : xpComp G G.vertices.dedup S u.1 with
  | nil => rw [h] at hmem; exact nomatch hmem
  | cons a _ => exact List.mem_cons_self

theorem xpComp_headD_fixed {G : MixedGraphInstance} {S : List ℕ}
    (u : Fin G.vertices.dedup.length) (huS : u.1 ∉ S) :
    let r := (xpComp G G.vertices.dedup S u.1).headD G.vertices.dedup.length
    r < G.vertices.dedup.length ∧ r ∉ S ∧
      xpComp G G.vertices.dedup S r = xpComp G G.vertices.dedup S u.1 ∧
      (xpComp G G.vertices.dedup S r).headD G.vertices.dedup.length = r := by
  have hr_mem := xpComp_headD_mem u huS
  obtain ⟨hr_lt, _, hrS, _⟩ := (mem_xpComp_iff u huS _).mp hr_mem
  have heq := xpComp_eq_of_mem (z := ⟨_, hr_lt⟩) huS hr_mem
  exact ⟨hr_lt, hrS, heq, by rw [heq]⟩

/-- Splitting a component `C = xpComp G V S u` at `v ∈ C` over `S₁ = xpInsert n (S ∩ N(C)) v`
keeps every child component strictly inside `C \ {v}`. -/
theorem xpComp_child_subset {G : MixedGraphInstance} {S : List ℕ}
    (hS : IsSortedSubset G.vertices.dedup.length S)
    {u : Fin G.vertices.dedup.length} (huS : u.1 ∉ S)
    {v z : Fin G.vertices.dedup.length}
    (hvC : v.1 ∈ xpComp G G.vertices.dedup S u.1)
    (hzC : z.1 ∈ xpComp G G.vertices.dedup S u.1) (hzv : z ≠ v) :
    let V := G.vertices.dedup
    let C := xpComp G V S u.1
    let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
    let S₁ := xpInsert V.length S₀ v.1
    z.1 ∉ S₁ ∧
      (∀ w ∈ xpComp G V S₁ z.1, w ∈ C ∧ w ≠ v.1) ∧
      (xpComp G V S₁ z.1).length < C.length := by
  let V := G.vertices.dedup
  let C := xpComp G V S u.1
  let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
  let S₁ := xpInsert V.length S₀ v.1
  have hS₀ : IsSortedSubset V.length S₀ := hS.filter _
  have hzS : z.1 ∉ S := (mem_xpComp_iff u huS z.1).mp hzC |>.2.2.1
  have hzS₁ : z.1 ∉ S₁ := by
    rw [mem_xpInsert_iff hS₀.2 v.2]
    rintro (heq | hmem)
    · exact hzv (Fin.ext heq)
    · exact hzS (List.mem_of_mem_filter hmem)
  have hsub : ∀ w ∈ xpComp G V S₁ z.1, w ∈ C ∧ w ≠ v.1 := by
    intro w hw
    obtain ⟨hw_lt, _, hwS₁, ⟨p⟩⟩ := (mem_xpComp_iff z hzS₁ w).mp hw
    have hwalk : ∀ {a b : {i : Fin V.length // i ∈ xpComplSet G S₁}}
        (q : ((xpGraph G).underlyingGraph.induce (xpComplSet G S₁)).Walk a b),
        a.1.1 ∈ C → b.1.1 ∈ C ∧ b.1.1 ≠ v.1 := by
      intro a b q
      induction q with
      | @nil a =>
        intro ha
        refine ⟨ha, fun heq ↦ a.2 ?_⟩
        exact (mem_xpInsert_iff hS₀.2 v.2 a.1.1).mpr (Or.inl heq)
      | @cons x y d hadj rest ih =>
        intro hx
        have hy_notS : y.1.1 ∉ S := by
          intro hyS
          apply y.2
          rw [mem_xpInsert_iff hS₀.2 v.2 y.1.1]
          right
          refine List.mem_filter.mpr ⟨hyS, List.any_eq_true.mpr ⟨x.1.1, hx, ?_⟩⟩
          exact (xpUndirAdj_eq_true_iff G y.1 x.1).mpr hadj.symm
        have hyC : y.1.1 ∈ C := by
          obtain ⟨_, _, hxS, hrx⟩ := (mem_xpComp_iff u huS x.1.1).mp hx
          have hadj_ind : ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Adj
              ⟨x.1, hxS⟩ ⟨y.1, hy_notS⟩ := hadj
          exact (mem_xpComp_iff u huS y.1.1).mpr ⟨y.1.2, huS, hy_notS,
            hrx.trans hadj_ind.reachable⟩
        exact ih hyC
    exact hwalk p hzC
  have hlt_len : (xpComp G V S₁ z.1).length < C.length := by
    have hnd1 := (isSortedSubset_xpComp G S₁ z.1).nodup
    have hnd2 := (isSortedSubset_xpComp G S u.1).nodup
    have hss : (xpComp G V S₁ z.1).toFinset ⊂ C.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw ↦ List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw)).1, fun heq ↦ ?_⟩
      have hv_in : v.1 ∈ xpComp G V S₁ z.1 := by
        rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact hvC
      exact (hsub v.1 hv_in).2 rfl
    have hc := Finset.card_lt_card hss
    rwa [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hc
  exact ⟨hzS₁, hsub, hlt_len⟩

/-! ### 3. Exhaustiveness and Unconditional Invariants of `xpSubsets` and `xpColorings` -/

private theorem getLastD_cons_eq_getLast (a : ℕ) (as : List ℕ) :
    (a :: as).getLastD 0 = (a :: as).getLast (List.cons_ne_nil a as) := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem xpSubsets_complete {n w P : ℕ} (hP : (n + 1) ^ (w + 1) ≤ P) :
    (xpSubsets n w P).Nodup ∧
      (∀ S : List ℕ, S ∈ xpSubsets n w P ↔ IsSortedSubset n S ∧ S.length ≤ w + 1) := by
  let step : List (List ℕ) → ℕ → List (List ℕ) := fun acc r ↦
    let cur := acc.filter fun S ↦ decide (S.length = r)
    let ext := cur.flatMap fun S ↦
      ((List.range n).filter fun u ↦
        if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
    (acc ++ ext).take P
  have hpref : ∀ t ≤ w + 1,
      let acc := (List.range t).foldl step [[]]
      acc.Nodup ∧ acc.length ≤ (n + 1) ^ t ∧
        (∀ S : List ℕ, S ∈ acc ↔ IsSortedSubset n S ∧ S.length ≤ t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨List.nodup_singleton [], by simp, fun S ↦ ?_⟩
      simp only [List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      exact ⟨fun h ↦ by subst h; exact ⟨⟨List.Pairwise.nil, fun _ hm ↦ nomatch hm⟩, rfl⟩,
        fun h ↦ h.2⟩
    | succ t ih =>
      obtain ⟨hnd, hlen, hmem⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range t).foldl step [[]]
      set cur := acc.filter fun S ↦ decide (S.length = t)
      set ext := cur.flatMap fun S ↦
        ((List.range n).filter fun u ↦
          if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
      have hmem_ext : ∀ S' : List ℕ, S' ∈ ext ↔ IsSortedSubset n S' ∧ S'.length = t + 1 := by
        intro S'
        simp only [ext, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq, cur]
        constructor
        · rintro ⟨S, ⟨hS_acc, hS_len⟩, u, ⟨hu_lt, hu_gt⟩, rfl⟩
          obtain ⟨hS_ss, _⟩ := (hmem S).mp hS_acc
          refine ⟨⟨List.pairwise_append.mpr ⟨hS_ss.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩,
            by simp [hS_len]⟩
          · intro x hx y hy
            rw [List.mem_singleton.mp hy]
            cases hS_eq : S with
            | nil => rw [hS_eq] at hx; exact nomatch hx
            | cons a as =>
              simp only [hS_eq, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hu_gt
              have hlast : (a :: as).getLast (List.cons_ne_nil a as) = (a :: as).getLastD 0 :=
                (getLastD_cons_eq_getLast a as).symm
              have hle : x ≤ (a :: as).getLast (List.cons_ne_nil a as) := by
                have hsplit := List.dropLast_append_getLast (List.cons_ne_nil a as)
                have hp := hS_ss.1
                rw [hS_eq, ← hsplit] at hx hp
                rcases List.mem_append.mp hx with h1 | h2
                · exact Nat.le_of_lt ((List.pairwise_append.mp hp).2.2 x h1 _ List.mem_cons_self)
                · exact Nat.le_of_eq (List.mem_singleton.mp h2)
              omega
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hS_ss.2 x h1
            · rw [List.mem_singleton.mp h2]; exact hu_lt
        · rintro ⟨hS'_ss, hS'_len⟩
          have hne : S' ≠ [] := fun h ↦ by simp [h] at hS'_len
          let S := S'.dropLast
          let u := S'.getLast hne
          have hsplit : S ++ [u] = S' := List.dropLast_append_getLast hne
          have hS_len : S.length = t := by simp [S, hS'_len]
          have hS_ss : IsSortedSubset n S := by
            have hp := hS'_ss.1
            rw [← hsplit] at hp
            refine ⟨(List.pairwise_append.mp hp).1, fun x hx ↦
              hS'_ss.2 x (hsplit ▸ List.mem_append_left _ hx)⟩
          have hu_lt : u < n := hS'_ss.2 u (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
          refine ⟨S, ⟨(hmem S).mpr ⟨hS_ss, hS_len.le⟩, hS_len⟩, u, ⟨hu_lt, ?_⟩, hsplit⟩
          cases hS_eq : S with
          | nil => simp
          | cons a as =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            have hp := hS'_ss.1
            rw [← hsplit, hS_eq] at hp
            have hlast_mem : (a :: as).getLastD 0 ∈ a :: as := by
              rw [getLastD_cons_eq_getLast]
              exact List.getLast_mem _
            exact (List.pairwise_append.mp hp).2.2 _ hlast_mem u List.mem_cons_self
      have hnd_ext : ext.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun S _ ↦ ((List.nodup_range.filter _).map fun a b hab ↦ ?_), ?_⟩
        · simpa using hab
        · refine (hnd.filter _).imp_of_mem fun {S₁ S₂} _ _ hne x hx1 hx2 ↦ ?_
          obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨u₂, _, heq⟩ := List.mem_map.mp hx2
          exact hne (List.append_inj_left' heq rfl).symm
      have hnd_app : (acc ++ ext).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, hnd_ext, fun a ha b hb hab ↦ ?_⟩
        subst hab
        have h1 := ((hmem a).mp ha).2
        have h2 := ((hmem_ext a).mp hb).2
        omega
      have hext_len : ext.length ≤ n * acc.length := by
        have h1 : ext.length ≤ cur.length * n := by
          unfold ext
          rw [List.length_flatMap]
          have hgen : ∀ l : List (List ℕ),
              (l.map fun S ↦ (((List.range n).filter fun u ↦
                if S.isEmpty then true else decide (S.getLastD 0 < u)).map
                  fun u ↦ S ++ [u]).length).sum ≤ l.length * n := by
            intro l; induction l with
            | nil => simp
            | cons a xs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map] at ih ⊢
              have hfl : ((List.range n).filter fun u ↦
                  if a.isEmpty then true else decide (a.getLastD 0 < u)).length ≤ n :=
                (List.length_filter_le _ _).trans (by rw [List.length_range])
              nlinarith
          exact hgen cur
        have h2 : cur.length ≤ acc.length := List.length_filter_le _ _
        calc ext.length ≤ cur.length * n := h1
          _ ≤ acc.length * n := Nat.mul_le_mul_right n h2
          _ = n * acc.length := Nat.mul_comm _ _
      have happ_len : (acc ++ ext).length ≤ (n + 1) ^ (t + 1) := by
        rw [List.length_append, pow_succ', Nat.add_mul, one_mul]
        have h2 : n * acc.length ≤ n * (n + 1) ^ t := Nat.mul_le_mul_left n hlen
        omega
      have hP_t : (acc ++ ext).length ≤ P :=
        happ_len.trans ((Nat.pow_le_pow_right (Nat.succ_pos n) ht).trans hP)
      have htake_eq : (acc ++ ext).take P = acc ++ ext := List.take_of_length_le hP_t
      dsimp only [step]
      rw [htake_eq]
      refine ⟨hnd_app, happ_len, fun S' ↦ ?_⟩
      rw [List.mem_append, hmem, hmem_ext]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with hlt | heq
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, heq⟩
  obtain ⟨hnd, _, hmem⟩ := hpref (w + 1) le_rfl
  exact ⟨hnd, hmem⟩

theorem xpColorings_complete {k : ℕ} {S : List ℕ} {P : ℕ} (hP : k ^ S.length ≤ P) :
    (xpColorings k S P).Nodup ∧
      ∀ φ : List ℕ, φ ∈ xpColorings k S P ↔ φ.length = S.length ∧ ∀ c ∈ φ, c < k := by
  unfold xpColorings
  by_cases hk0 : k = 0
  · subst hk0
    cases hS : S with
    | nil =>
      simp only [List.foldl_nil, List.length_nil]
      refine ⟨List.nodup_singleton [], fun φ ↦ ?_⟩
      simp only [List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ hm ↦ nomatch hm⟩, fun h ↦ h.1⟩
    | cons a xs =>
      have hfold_nil : ∀ l : List ℕ,
          l.foldl (fun acc _ ↦
            (acc.flatMap fun φ ↦ (List.range 0).map fun c ↦ φ ++ [c]).take P) [] = [] := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simpa [List.foldl_cons] using ih
      have hstep0 : ([[]] : List (List ℕ)).flatMap
          (fun φ ↦ (List.range 0).map fun c ↦ φ ++ [c]) = [] := rfl
      rw [List.foldl_cons, hstep0, List.take_nil, hfold_nil]
      refine ⟨List.nodup_nil, fun φ ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hl hall
      cases φ with
      | nil => simp at hl
      | cons c _ => exact Nat.not_lt_zero c (hall c List.mem_cons_self)
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hgen_pos : ∀ (l : List ℕ) (hPl : k ^ l.length ≤ P),
        let res := l.foldl (fun acc _ ↦
          (acc.flatMap fun φ ↦ (List.range k).map fun c ↦ φ ++ [c]).take P) [[]]
        res.Nodup ∧ res.length = k ^ l.length ∧
          ∀ φ : List ℕ, φ ∈ res ↔ φ.length = l.length ∧ ∀ c ∈ φ, c < k := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _
        simp only [List.foldl_nil, List.length_nil, pow_zero]
        refine ⟨List.nodup_singleton [], rfl, fun φ ↦ ?_⟩
        simp only [List.mem_singleton, List.length_eq_zero_iff]
        exact ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ hm ↦ nomatch hm⟩, fun h ↦ h.1⟩
      | append_singleton xs a ih =>
        intro hPl
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hPl_xs : k ^ xs.length ≤ P :=
          (Nat.pow_le_pow_right hk (by simp)).trans hPl
        obtain ⟨hnd, hlen, hmem⟩ := ih hPl_xs
        set acc := xs.foldl (fun acc _ ↦
          (acc.flatMap fun φ ↦ (List.range k).map fun c ↦ φ ++ [c]).take P) [[]]
        set next := acc.flatMap fun φ ↦ (List.range k).map fun c ↦ φ ++ [c]
        have hnext_len : next.length = k ^ (xs ++ [a]).length := by
          unfold next
          rw [List.length_flatMap, List.length_append, List.length_singleton, pow_succ, ← hlen]
          have hsum : ∀ m : List (List ℕ),
              (m.map fun φ ↦ ((List.range k).map fun c ↦ φ ++ [c]).length).sum =
                m.length * k := by
            intro m; induction m with
            | nil => simp
            | cons _ rest _ => simp [Nat.succ_mul, Nat.add_comm]
          exact hsum acc
        have htake : next.take P = next := List.take_of_length_le (hnext_len.le.trans hPl)
        rw [htake]
        have hnd_next : next.Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun φ _ ↦ List.nodup_range.map fun c₁ c₂ h ↦ by simpa using h, ?_⟩
          refine hnd.imp_of_mem fun {φ₁ φ₂} _ _ hne x h1 h2 ↦ ?_
          obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨c₂, _, heq⟩ := List.mem_map.mp h2
          exact hne (List.append_inj_left' heq rfl).symm
        refine ⟨hnd_next, hnext_len, fun φ ↦ ?_⟩
        simp only [next, List.mem_flatMap, List.mem_map, List.mem_range, List.length_append,
          List.length_singleton]
        constructor
        · rintro ⟨φ₀, hφ₀, c, hc, rfl⟩
          obtain ⟨hl0, hc0⟩ := (hmem φ₀).mp hφ₀
          refine ⟨by simp [hl0], fun d hd ↦ ?_⟩
          rcases List.mem_append.mp hd with h1 | h2
          · exact hc0 d h1
          · rw [List.mem_singleton.mp h2]; exact hc
        · rintro ⟨hl, hc⟩
          have hne : φ ≠ [] := fun h ↦ by simp [h] at hl
          refine ⟨φ.dropLast, (hmem _).mpr ⟨by simp [hl], fun d hd ↦
            hc d (List.dropLast_subset φ hd)⟩, φ.getLast hne,
            hc _ (List.getLast_mem hne), List.dropLast_append_getLast hne⟩
    obtain ⟨h1, _, h3⟩ := hgen_pos S hP
    exact ⟨h1, h3⟩

theorem xpSubsets_inv_uncond (n w P : ℕ) :
    ∀ S ∈ xpSubsets n w P, IsSortedSubset n S ∧ S.length ≤ w + 1 := by
  let step : List (List ℕ) → ℕ → List (List ℕ) := fun acc r ↦
    let cur := acc.filter fun S ↦ decide (S.length = r)
    let ext := cur.flatMap fun S ↦
      ((List.range n).filter fun u ↦
        if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
    (acc ++ ext).take P
  have hpref : ∀ t, ∀ S ∈ (List.range t).foldl step [[]], IsSortedSubset n S ∧ S.length ≤ t := by
    intro t; induction t with
    | zero =>
      intro S hS; simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hS
      subst hS; exact ⟨⟨List.Pairwise.nil, fun _ h ↦ nomatch h⟩, le_rfl⟩
    | succ t ih =>
      intro S' hS'
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hS'
      have hmem := List.mem_of_mem_take hS'
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨a, b⟩ := ih S' h1; exact ⟨a, b.trans (Nat.le_succ t)⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at h2
        obtain ⟨S, ⟨hS, hSl⟩, u, ⟨hu, hgt⟩, rfl⟩ := h2
        obtain ⟨hSs, _⟩ := ih S hS
        refine ⟨⟨List.pairwise_append.mpr ⟨hSs.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩,
          by simp [hSl]⟩
        · intro x hx y hy
          rw [List.mem_singleton.mp hy]
          cases hSe : S with
          | nil => rw [hSe] at hx; exact nomatch hx
          | cons a as =>
            simp only [hSe, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hgt
            have hlast : (a :: as).getLast (List.cons_ne_nil a as) = (a :: as).getLastD 0 :=
              (getLastD_cons_eq_getLast a as).symm
            have hle : x ≤ (a :: as).getLast (List.cons_ne_nil a as) := by
              have hsplit := List.dropLast_append_getLast (List.cons_ne_nil a as)
              have hp := hSs.1
              rw [hSe, ← hsplit] at hx hp
              rcases List.mem_append.mp hx with h1' | h2'
              · exact Nat.le_of_lt ((List.pairwise_append.mp hp).2.2 x h1' _ List.mem_cons_self)
              · exact Nat.le_of_eq (List.mem_singleton.mp h2')
            omega
        · intro x hx
          rcases List.mem_append.mp hx with h1' | h2'
          · exact hSs.2 x h1'
          · rw [List.mem_singleton.mp h2']; exact hu
  exact hpref (w + 1)

theorem xpColorings_inv_uncond (k : ℕ) (S : List ℕ) (P : ℕ) :
    ∀ φ ∈ xpColorings k S P, φ.length = S.length ∧ ∀ c ∈ φ, c < k := by
  unfold xpColorings
  induction S using List.reverseRecOn with
  | nil =>
    intro φ hφ; simp only [List.foldl_nil, List.mem_singleton] at hφ
    subst hφ; exact ⟨rfl, fun _ h ↦ nomatch h⟩
  | append_singleton xs a ih =>
    intro φ hφ
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hφ
    have hm := List.mem_of_mem_take hφ
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
    obtain ⟨φ₀, hφ₀, c, hc, rfl⟩ := hm
    obtain ⟨hl0, hc0⟩ := ih φ₀ hφ₀
    refine ⟨by simp [hl0], fun d hd ↦ ?_⟩
    rcases List.mem_append.mp hd with h1 | h2
    · exact hc0 d h1
    · rw [List.mem_singleton.mp h2]; exact hc

end Papers.arxiv_2604_15274
