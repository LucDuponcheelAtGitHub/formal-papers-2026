module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Combinatorics.Digraph.OutStarPacking
import PaperLib.Combinatorics.Digraph.Saturation

/-!
# Directed Mantel Theorem and Unit-Distance Digraph Extremal Ratios

This module develops the extremal combinatorics of directed-triangle-free digraphs and finite
Euclidean unit-distance digraphs for Anubhab Ghosal and Dmitry Tsarev, *On the largest size of
sum-free sets in symmetric regions* (`arXiv:2607.07991`):

1. **Directed-triangle-free digraphs (`IsDirectedTriangleFree`)**:
   absence of directed 3-cycles `x → y → z → x`, downward monotonicity under spanning subdigraphs
   and vertex-induced subdigraphs, arc-reversal invariance, equivalence with distinct-vertex
   3-cycle avoidance on loopless digraphs, finite decidability, the Boolean 2-coloring
   bipartite sufficient condition, and concrete positive and negative witnesses on `Fin 3`.
2. **Brown–Harary directed Mantel theorem**:
   every finite directed-triangle-free digraph `G` on `V` has at most
   `2 * (Fintype.card V ^ 2 / 4)` directed arcs (`arcCount_le_two_mul_sq_div_four`),
   together with real-cast floor (`arcCount_cast_le_two_mul_floor`) and half-square
   (`arcCount_cast_le_sq_div_two`) formulations, and exact sharpness for every `n : ℕ` via
   the balanced complete bipartite bidirected digraph `balancedBipartiteDigraph n`.
3. **Finite Euclidean unit-distance digraphs and extremal triangle-free ratio**:
   unit-distance digraphs `IsUnitDistanceDigraph V G` on `V : Finset (EuclideanSpace ℝ
   (Fin d))`, maximum spanning directed-triangle-free arc count `maxTriangleFreeArcCount G`
   ($\bar{t}(G)$) with attainment, and the extremal infimum ratio `unitDistTriangleFreeRatio
   d` ($G(d)$), together with nonemptiness and lower boundedness for `1 ≤ d`, greatest-lower-bound
   characterization, upper bound `≤ 1`, and the exact one-dimensional evaluation
   `unitDistTriangleFreeRatio 1 = 1`.

## Main declarations

- `IsDirectedTriangleFree`, `isDirectedTriangleFree_iff`,
  `not_isDirectedTriangleFree_iff`, `IsDirectedTriangleFree.isLoopless`,
  `IsDirectedTriangleFree.anti`, `IsDirectedTriangleFree.induce`,
  `isDirectedTriangleFree_reverse_iff`,
  `isDirectedTriangleFree_iff_distinct_of_isLoopless`,
  `instDecidableIsDirectedTriangleFree`,
  `isDirectedTriangleFree_of_twoColoring`,
  `directedCycleThree`, `exists_fin_three_isDirectedTriangleFree_and_not`
- `outDegree_add_inDegree_le_card_of_adj`,
  `arcCount_le_two_mul_sq_div_four`, `arcCount_cast_le_two_mul_floor`,
  `arcCount_cast_le_sq_div_two`
- `balancedBipartiteDigraph`, `isLoopless_balancedBipartiteDigraph`,
  `isDirectedTriangleFree_balancedBipartiteDigraph`,
  `arcCount_balancedBipartiteDigraph`
- `IsUnitDistanceDigraph`, `IsUnitDistanceDigraph.isLoopless`,
  `IsUnitDistanceDigraph.anti`
- `maxTriangleFreeArcCount`, `exists_le_isDirectedTriangleFree_arcCount_eq`,
  `maxTriangleFreeArcCount_le_arcCount`, `arcCount_le_maxTriangleFreeArcCount`,
  `maxTriangleFreeArcCount_eq_arcCount_of_isDirectedTriangleFree`
- `unitDistTriangleFreeRatio`, `unitDistTriangleFreeRatio_le`,
  `le_unitDistTriangleFreeRatio_iff`, `unitDistTriangleFreeRatio_le_one`,
  `IsUnitDistanceDigraph.isDirectedTriangleFree_one`,
  `unitDistTriangleFreeRatio_one`

## Source correspondence

- `main.tex` (`arXiv:2607.07991`):
  - §1, lines 217–220 (unit-distance digraphs in `ℝ^d`, $\bar{t}(G)$, and $G(d)$):
    `IsUnitDistanceDigraph`, `maxTriangleFreeArcCount`,
    `unitDistTriangleFreeRatio`, and their structural/extremal API.
  - §2.2, `\label{lem:digraph-no-triangle}` (lines 300–310, Brown–Harary directed Mantel bound):
    `IsDirectedTriangleFree`, `arcCount_le_two_mul_sq_div_four`,
    `arcCount_cast_le_two_mul_floor`, `arcCount_cast_le_sq_div_two`, and sharpness
    witness `balancedBipartiteDigraph`.

-/

@[expose] public section

namespace Papers.arxiv_2607_07991

open Digraph Finset

/-! ### 1. Directed-triangle-free digraphs -/

section DirectedTriangleFree

variable {V : Type*}

/-- A digraph `G` is directed-triangle-free if it has no directed 3-cycle `x → y → z → x`. -/
def IsDirectedTriangleFree (G : Digraph V) : Prop :=
  ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → ¬ G.Adj z x

/-- Definitional unfolding of `IsDirectedTriangleFree`. -/
lemma isDirectedTriangleFree_def (G : Digraph V) :
    IsDirectedTriangleFree G = ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → ¬ G.Adj z x := rfl

/-- A digraph is directed-triangle-free if and only if no three vertices `x, y, z` satisfy
`G.Adj x y`, `G.Adj y z`, and `G.Adj z x`. -/
@[grind =]
theorem isDirectedTriangleFree_iff {G : Digraph V} :
    IsDirectedTriangleFree G ↔ ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj y z → ¬ G.Adj z x := .rfl

/-- A digraph fails to be directed-triangle-free if and only if it contains three vertices
`x, y, z` forming a directed triangle `x → y → z → x`. -/
theorem not_isDirectedTriangleFree_iff {G : Digraph V} :
    ¬ IsDirectedTriangleFree G ↔ ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x := by
  rw [isDirectedTriangleFree_def]
  push Not
  rfl

/-- The empty digraph `⊥` is directed-triangle-free. -/
@[simp]
theorem isDirectedTriangleFree_bot : IsDirectedTriangleFree (⊥ : Digraph V) :=
  fun _ _ _ h _ _ ↦ h

/-- Every directed-triangle-free digraph is loopless, since a self-loop `v → v` forms a degenerate
directed 3-cycle `v → v → v → v`. -/
theorem IsDirectedTriangleFree.isLoopless {G : Digraph V} (h : IsDirectedTriangleFree G) :
    G.IsLoopless :=
  isLoopless_iff.mpr fun _ hv ↦ h hv hv hv

/-- Being directed-triangle-free is downward closed under spanning subdigraph inclusion. -/
theorem IsDirectedTriangleFree.anti {H G : Digraph V} (hle : H ≤ G)
    (h : IsDirectedTriangleFree G) : IsDirectedTriangleFree H :=
  fun _ _ _ hxy hyz hzx ↦ h (hle hxy) (hle hyz) (hle hzx)

/-- Every vertex-induced subdigraph of a directed-triangle-free digraph is directed-triangle-free.
-/
theorem IsDirectedTriangleFree.induce {G : Digraph V} (h : IsDirectedTriangleFree G) (S : Set V) :
    IsDirectedTriangleFree (G.induce S) :=
  fun _ _ _ hxy hyz hzx ↦ h (induce_adj.mp hxy) (induce_adj.mp hyz) (induce_adj.mp hzx)

/-- Arc reversal preserves and reflects being directed-triangle-free. -/
@[simp]
theorem isDirectedTriangleFree_reverse_iff {G : Digraph V} :
    IsDirectedTriangleFree G.reverse ↔ IsDirectedTriangleFree G :=
  ⟨fun h _ _ _ hxy hyz hzx ↦ h hzx hyz hxy, fun h _ _ _ hxy hyz hzx ↦ h hzx hyz hxy⟩

/-- On a loopless digraph, `IsDirectedTriangleFree` is equivalent to forbidding directed triangles
on pairwise distinct triples of vertices. -/
theorem isDirectedTriangleFree_iff_distinct_of_isLoopless {G : Digraph V} (hloop : G.IsLoopless) :
    IsDirectedTriangleFree G ↔
      ∀ ⦃x y z : V⦄, x ≠ y → y ≠ z → z ≠ x → G.Adj x y → G.Adj y z → ¬ G.Adj z x :=
  ⟨fun h _ _ _ _ _ _ hxy hyz hzx ↦ h hxy hyz hzx,
    fun h _ _ _ hxy hyz hzx ↦
      h (hloop.ne_of_adj hxy) (hloop.ne_of_adj hyz) (hloop.ne_of_adj hzx) hxy hyz hzx⟩

/-- Finite decidability of `IsDirectedTriangleFree` when adjacency is decidable. -/
instance instDecidableIsDirectedTriangleFree [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    Decidable (IsDirectedTriangleFree G) :=
  decidable_of_iff (∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    ⟨fun h _ _ _ ↦ h _ _ _, fun h x y z ↦ @h x y z⟩

/-- Any digraph admitting a proper 2-coloring `f : V → Bool` of its arcs is bipartite and hence
directed-triangle-free. -/
theorem isDirectedTriangleFree_of_twoColoring {G : Digraph V} (f : V → Bool)
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) : IsDirectedTriangleFree G := by
  intro x y z hxy hyz hzx
  have h1 := hf hxy
  have h2 := hf hyz
  have h3 := hf hzx
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> simp_all

/-- The directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedCycleThree : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

/-- Definitional unfolding of `directedCycleThree`. -/
lemma directedCycleThree_def :
    directedCycleThree =
      ⟨fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩ := rfl

@[simp, grind =]
theorem directedCycleThree_adj (i j : Fin 3) :
    directedCycleThree.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := .rfl

/-- Decidable adjacency on `directedCycleThree`. -/
instance instDecidableRelDirectedCycleThreeAdj : DecidableRel directedCycleThree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))

/-- `directedCycleThree` is loopless. -/
theorem isLoopless_directedCycleThree : directedCycleThree.IsLoopless := by
  rw [isLoopless_iff]
  decide

/-- `directedCycleThree` is oriented (asymmetric). -/
theorem isOriented_directedCycleThree : directedCycleThree.IsOriented := by
  rw [isOriented_iff]
  intro u v
  revert u v
  decide

/-- `directedCycleThree` is not directed-triangle-free, as `0 → 1 → 2 → 0` is a directed triangle.
-/
theorem not_isDirectedTriangleFree_directedCycleThree :
    ¬ IsDirectedTriangleFree directedCycleThree := by
  decide

/-- Concrete positive and negative witnesses on `Fin 3`: the transitive tournament on `Fin 3` is
loopless, oriented, nonempty, and directed-triangle-free, whereas `directedCycleThree` is loopless
and oriented but not directed-triangle-free. -/
theorem exists_fin_three_isDirectedTriangleFree_and_not :
    (∃ G : Digraph (Fin 3), G ≠ ⊥ ∧ G.IsLoopless ∧ G.IsOriented ∧ IsDirectedTriangleFree G) ∧
      ∃ H : Digraph (Fin 3), H.IsLoopless ∧ H.IsOriented ∧ ¬ IsDirectedTriangleFree H := by
  refine ⟨⟨⟨fun i j ↦ i < j⟩, ?_, ?_, ?_, ?_⟩,
    ⟨directedCycleThree, isLoopless_directedCycleThree, isOriented_directedCycleThree,
      not_isDirectedTriangleFree_directedCycleThree⟩⟩
  · intro hbot
    have hadj : (⟨fun i j : Fin 3 ↦ i < j⟩ : Digraph (Fin 3)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · exact isLoopless_iff.mpr fun _ ↦ lt_irrefl _
  · exact isOriented_iff.mpr fun _ _ ↦ lt_asymm
  · exact fun _ _ _ hxy hyz hzx ↦ lt_irrefl _ ((hxy.trans hyz).trans hzx)

end DirectedTriangleFree

/-! ### 2. Brown–Harary Directed Mantel Theorem and Sharpness -/

section Mantel

/-- In a finite directed-triangle-free digraph `G`, whenever `G.Adj x y` holds, no vertex `z` can
simultaneously satisfy `G.Adj y z` and `G.Adj z x`; hence `G.outDegree y + G.inDegree x ≤
Fintype.card V`. -/
theorem outDegree_add_inDegree_le_card_of_adj {V : Type*} [Fintype V] {G : Digraph V}
    (htri : IsDirectedTriangleFree G) {x y : V} (hxy : G.Adj x y) :
    G.outDegree y + G.inDegree x ≤ Fintype.card V := by
  classical
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  have hdisj : Disjoint (univ.filter fun z ↦ G.Adj y z) (univ.filter fun z ↦ G.Adj z x) :=
    Finset.disjoint_filter.mpr fun _ _ hyz hzx ↦ htri hxy hyz hzx
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

private lemma choose_two_le_two_mul_sq_div_four (n : ℕ) :
    n.choose 2 ≤ 2 * (n ^ 2 / 4) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hsq : (2 * k) ^ 2 = 4 * (k * k) := by ring
    have hmul : 2 * k * (2 * k - 1) ≤ 4 * (k * k) := by
      calc 2 * k * (2 * k - 1) ≤ 2 * k * (2 * k) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 4 * (k * k) := by ring
    omega
  · have hsq : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hprod : (2 * k + 1) * (2 * k) = 2 * (2 * (k * k) + k) := by ring
    rw [hsub, hprod, hsq]
    omega

private lemma two_mul_sub_two_add_sub_two_sq_div_four {n : ℕ} (hn : 2 ≤ n) :
    2 * n - 2 + 2 * ((n - 2) ^ 2 / 4) = 2 * (n ^ 2 / 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 2 + m - 2 = m := by omega
  have hsq : (2 + m) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
  rw [hsub, hsq]
  omega

/-- **Brown–Harary directed Mantel theorem**: every finite directed-triangle-free digraph
`G` on `V` has at most `2 * (Fintype.card V ^ 2 / 4)` directed arcs. -/
theorem arcCount_le_two_mul_sq_div_four.{u} {V : Type u} [Fintype V] (G : Digraph V)
    (htri : IsDirectedTriangleFree G) :
    G.arcCount ≤ 2 * (Fintype.card V ^ 2 / 4) := by
  suffices h : ∀ (n : ℕ) (W : Type u) [Fintype W] (D : Digraph W),
      Fintype.card W = n → IsDirectedTriangleFree D →
        D.arcCount ≤ 2 * (n ^ 2 / 4) from
    h (Fintype.card V) V G rfl htri
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ D hcard hDtri
    classical
    have hDloop : D.IsLoopless := hDtri.isLoopless
    by_cases hor : D.IsOriented
    · exact (hor.arcCount_le_choose_two).trans
        (hcard ▸ choose_two_le_two_mul_sq_div_four n)
    · rw [isOriented_iff] at hor
      push Not at hor
      obtain ⟨x, y, hxy, hyx⟩ := hor
      have hne : x ≠ y := hDloop.ne_of_adj hxy
      let S : Finset W := {x, y}
      let T : Set W := (S : Set W)
      have hScard : #S = 2 := Finset.card_pair hne
      have hn2 : 2 ≤ n := by
        rw [← hcard, ← hScard]
        exact Finset.card_le_univ S
      have hloss : D.arcCount + (D.induce T).arcCount =
          (D.deleteVertices T).arcCount + ∑ v ∈ S, (D.outDegree v + D.inDegree v) :=
        arcCount_add_arcCount_induce_eq D S
      have hdel : (D.deleteVertices T).arcCount = (D.induce Tᶜ).arcCount :=
        arcCount_deleteVertices_eq_arcCount_induce D T
      have hsumS : ∑ v ∈ S, (D.outDegree v + D.inDegree v) =
          (D.outDegree x + D.inDegree x) + (D.outDegree y + D.inDegree y) :=
        Finset.sum_pair hne
      have hind2 : 2 ≤ (D.induce T).arcCount := by
        rw [arcCount_eq_card_filter]
        let ux : T := ⟨x, by simp [T, S]⟩
        let uy : T := ⟨y, by simp [T, S]⟩
        have huxy : (ux, uy) ≠ (uy, ux) := fun heq ↦ hne (congrArg Subtype.val (Prod.mk.inj heq).1)
        have hsub : ({(ux, uy), (uy, ux)} : Finset (T × T)) ⊆
            univ.filter (fun p ↦ (D.induce T).Adj p.1 p.2) := by
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [ux, uy, hxy, hyx]
        calc 2 = #({(ux, uy), (uy, ux)} : Finset (T × T)) := (Finset.card_pair huxy).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hcard_compl : Fintype.card ↥(Tᶜ) = n - 2 := by
        rw [Fintype.card_compl_set]
        simp [T, hcard, hScard]
      have hih : (D.induce Tᶜ).arcCount ≤ 2 * ((n - 2) ^ 2 / 4) :=
        ih (n - 2) (by omega) ↥(Tᶜ) (D.induce Tᶜ) hcard_compl (hDtri.induce _)
      have hdeg1 : D.outDegree y + D.inDegree x ≤ n :=
        hcard ▸ outDegree_add_inDegree_le_card_of_adj hDtri hxy
      have hdeg2 : D.outDegree x + D.inDegree y ≤ n :=
        hcard ▸ outDegree_add_inDegree_le_card_of_adj hDtri hyx
      have hstep : D.arcCount ≤ 2 * n - 2 + 2 * ((n - 2) ^ 2 / 4) := by omega
      exact hstep.trans_eq (two_mul_sub_two_add_sub_two_sq_div_four hn2)

private lemma natFloor_sq_div_four (n : ℕ) :
    ⌊(n : ℝ) ^ 2 / 4⌋₊ = n ^ 2 / 4 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdiv := Nat.div_add_mod (n ^ 2) 4
  have hmod : n ^ 2 % 4 < 4 := Nat.mod_lt _ (by positivity)
  have hdivR : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) + ((n ^ 2 % 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast hdiv
  have hmodR : ((n ^ 2 % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod
  have hmod0 : (0 : ℝ) ≤ ((n ^ 2 % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- Real-valued floor companion to `arcCount_le_two_mul_sq_div_four`: every finite
directed-triangle-free digraph `G` satisfies `(G.arcCount : ℝ) ≤ 2 * ⌊|V|^2 / 4⌋₊`. -/
theorem arcCount_cast_le_two_mul_floor {V : Type*} [Fintype V] (G : Digraph V)
    (htri : IsDirectedTriangleFree G) :
    (G.arcCount : ℝ) ≤ 2 * (⌊(Fintype.card V : ℝ) ^ 2 / 4⌋₊ : ℝ) := by
  rw [natFloor_sq_div_four]
  exact_mod_cast arcCount_le_two_mul_sq_div_four G htri

/-- Real-valued half-square companion to `arcCount_le_two_mul_sq_div_four`: every finite
directed-triangle-free digraph `G` satisfies `(G.arcCount : ℝ) ≤ |V|^2 / 2`. -/
theorem arcCount_cast_le_sq_div_two {V : Type*} [Fintype V] (G : Digraph V)
    (htri : IsDirectedTriangleFree G) :
    (G.arcCount : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  have hfloor := arcCount_cast_le_two_mul_floor G htri
  have hle : (⌊(Fintype.card V : ℝ) ^ 2 / 4⌋₊ : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 :=
    Nat.floor_le (by positivity)
  linarith

/-- The balanced complete bipartite bidirected digraph on `Fin n`, with parts
`{i | i.1 < n / 2}` and `{i | n / 2 ≤ i.1}` and arcs in both directions across the cut. -/
def balancedBipartiteDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.1 < n / 2) ≠ (j.1 < n / 2)

/-- Definitional unfolding of `balancedBipartiteDigraph`. -/
lemma balancedBipartiteDigraph_def (n : ℕ) :
    balancedBipartiteDigraph n = ⟨fun i j : Fin n ↦ (i.1 < n / 2) ≠ (j.1 < n / 2)⟩ := rfl

@[simp, grind =]
theorem balancedBipartiteDigraph_adj (n : ℕ) (i j : Fin n) :
    (balancedBipartiteDigraph n).Adj i j ↔ (i.1 < n / 2) ≠ (j.1 < n / 2) := .rfl

/-- `balancedBipartiteDigraph n` is loopless for every `n : ℕ`. -/
theorem isLoopless_balancedBipartiteDigraph (n : ℕ) :
    (balancedBipartiteDigraph n).IsLoopless :=
  isLoopless_iff.mpr fun _ h ↦ h rfl

/-- `balancedBipartiteDigraph n` is directed-triangle-free for every `n : ℕ`. -/
theorem isDirectedTriangleFree_balancedBipartiteDigraph (n : ℕ) :
    IsDirectedTriangleFree (balancedBipartiteDigraph n) := by
  refine isDirectedTriangleFree_of_twoColoring (fun i : Fin n ↦ decide (i.1 < n / 2)) ?_
  intro i j hij heq
  exact hij (propext (decide_eq_decide.mp heq))

/-- Exact arc count of `balancedBipartiteDigraph n`, attaining the Brown–Harary Mantel bound
`2 * (n ^ 2 / 4)` for every `n : ℕ`. -/
theorem arcCount_balancedBipartiteDigraph (n : ℕ) :
    (balancedBipartiteDigraph n).arcCount = 2 * (n ^ 2 / 4) := by
  classical
  rw [arcCount_eq_card_filter]
  let L : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < n / 2
  let R : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ i.1 < n / 2
  have hL : #L = n / 2 := by
    have himg : L = univ.image (Fin.castLE (Nat.div_le_self n 2)) := by
      ext i
      simp only [L, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hLR_sum : #L + #R = n := by
    have hdisjLR : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunionLR : L ∪ R = univ := by
      ext i
      simp only [L, R, mem_union, mem_filter, mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisjLR, hunionLR, Finset.card_fin]
  have hR : #R = n - n / 2 := by omega
  have hdisj : Disjoint (L ×ˢ R) (R ×ˢ L) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
  have hset : (univ.filter fun p : Fin n × Fin n ↦ (balancedBipartiteDigraph n).Adj p.1 p.2) =
      (L ×ˢ R) ∪ (R ×ˢ L) := by
    ext ⟨i, j⟩
    simp only [balancedBipartiteDigraph_adj, ne_eq, L, R, mem_union, mem_product, mem_filter,
      mem_univ, true_and]
    by_cases hi : i.1 < n / 2 <;> by_cases hj : j.1 < n / 2 <;> simp [hi, hj]
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, hL, hR]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hsq : (2 * k) ^ 2 = 4 * (k * k) := by ring
    have hdiv : 2 * k / 2 = k := by omega
    have hsub : 2 * k - k = k := by omega
    rw [hsq, hdiv, hsub]
    omega
  · have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsq, hdiv, hsub]
    have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
    omega

end Mantel

/-! ### 3. Unit-Distance Digraphs, $\bar{t}(G)$, and $G(d)$ -/

section UnitDistanceDigraph

/-- A digraph `G` on a finite point set `V ⊆ ℝ^d` is a unit-distance digraph if every directed arc
connects two points at Euclidean distance `1`. -/
def IsUnitDistanceDigraph {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    ‖(u : EuclideanSpace ℝ (Fin d)) - (v : EuclideanSpace ℝ (Fin d))‖ = 1

/-- Definitional unfolding of `IsUnitDistanceDigraph`. -/
lemma isUnitDistanceDigraph_def {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V) :
    IsUnitDistanceDigraph V G =
      ∀ ⦃u v : V⦄, G.Adj u v →
        ‖(u : EuclideanSpace ℝ (Fin d)) - (v : EuclideanSpace ℝ (Fin d))‖ = 1 := rfl

@[simp, grind =]
theorem isUnitDistanceDigraph_iff {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {G : Digraph V} :
    IsUnitDistanceDigraph V G ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ‖(u : EuclideanSpace ℝ (Fin d)) - (v : EuclideanSpace ℝ (Fin d))‖ = 1 := .rfl

/-- Every unit-distance digraph in `EuclideanSpace ℝ (Fin d)` is loopless. -/
theorem IsUnitDistanceDigraph.isLoopless {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {G : Digraph V} (h : IsUnitDistanceDigraph V G) : G.IsLoopless := by
  rw [isLoopless_iff]
  intro v hv
  have hnorm := h hv
  simp at hnorm

/-- Being a unit-distance digraph on `V` is downward closed under spanning subdigraph inclusion. -/
theorem IsUnitDistanceDigraph.anti {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {H G : Digraph V} (hle : H ≤ G) (h : IsUnitDistanceDigraph V G) :
    IsUnitDistanceDigraph V H :=
  fun _ _ huv ↦ h (hle huv)

/-- The maximum number of arcs $\bar{t}(G)$ in a spanning directed-triangle-free subdigraph of a
finite digraph `G`. -/
noncomputable def maxTriangleFreeArcCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  sSup {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsDirectedTriangleFree H ∧ H.arcCount = k}

/-- Definitional unfolding of `maxTriangleFreeArcCount`. -/
lemma maxTriangleFreeArcCount_def {V : Type*} [Fintype V] (G : Digraph V) :
    maxTriangleFreeArcCount G =
      sSup {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsDirectedTriangleFree H ∧ H.arcCount = k} := rfl

/-- `0` belongs to the set of directed-triangle-free spanning subdigraph arc counts of `G`,
witnessed by `⊥`. -/
theorem zero_mem_triangleFreeArcCounts {V : Type*} [Fintype V] (G : Digraph V) :
    0 ∈ {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsDirectedTriangleFree H ∧ H.arcCount = k} :=
  ⟨⊥, bot_le, isDirectedTriangleFree_bot, arcCount_bot⟩

/-- The set of arc counts of spanning directed-triangle-free subdigraphs of `G` is nonempty. -/
theorem triangleFreeArcCounts_nonempty {V : Type*} [Fintype V] (G : Digraph V) :
    {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsDirectedTriangleFree H ∧ H.arcCount = k}.Nonempty :=
  ⟨0, zero_mem_triangleFreeArcCounts G⟩

/-- The set of arc counts of spanning directed-triangle-free subdigraphs of `G` is bounded above by
`G.arcCount`. -/
theorem triangleFreeArcCounts_bddAbove {V : Type*} [Fintype V] (G : Digraph V) :
    BddAbove {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsDirectedTriangleFree H ∧ H.arcCount = k} :=
  ⟨G.arcCount, fun _ ⟨_, hle, _, hk⟩ ↦ hk ▸ arcCount_mono hle⟩

/-- Every finite digraph `G` admits a spanning directed-triangle-free subdigraph `H ≤ G` attaining
`H.arcCount = maxTriangleFreeArcCount G`. -/
theorem exists_le_isDirectedTriangleFree_arcCount_eq {V : Type*} [Fintype V] (G : Digraph V) :
    ∃ H ≤ G, IsDirectedTriangleFree H ∧ H.arcCount = maxTriangleFreeArcCount G :=
  Nat.sSup_mem (triangleFreeArcCounts_nonempty G) (triangleFreeArcCounts_bddAbove G)

/-- `maxTriangleFreeArcCount G` never exceeds `G.arcCount`. -/
theorem maxTriangleFreeArcCount_le_arcCount {V : Type*} [Fintype V] (G : Digraph V) :
    maxTriangleFreeArcCount G ≤ G.arcCount := by
  obtain ⟨H, hle, _, hk⟩ := exists_le_isDirectedTriangleFree_arcCount_eq G
  exact hk ▸ arcCount_mono hle

/-- Every spanning directed-triangle-free subdigraph `H ≤ G` has `H.arcCount ≤
maxTriangleFreeArcCount G`. -/
theorem arcCount_le_maxTriangleFreeArcCount {V : Type*} [Fintype V] {H G : Digraph V}
    (hle : H ≤ G) (htri : IsDirectedTriangleFree H) :
    H.arcCount ≤ maxTriangleFreeArcCount G :=
  le_csSup (triangleFreeArcCounts_bddAbove G) ⟨H, hle, htri, rfl⟩

/-- When `G` itself is directed-triangle-free, `maxTriangleFreeArcCount G = G.arcCount`. -/
@[simp]
theorem maxTriangleFreeArcCount_eq_arcCount_of_isDirectedTriangleFree {V : Type*} [Fintype V]
    {G : Digraph V} (htri : IsDirectedTriangleFree G) :
    maxTriangleFreeArcCount G = G.arcCount :=
  le_antisymm (maxTriangleFreeArcCount_le_arcCount G)
    (arcCount_le_maxTriangleFreeArcCount le_rfl htri)

/-- The extremal infimum ratio $G(d)$ of `(maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ)` over
all finite unit-distance digraphs `G` in `EuclideanSpace ℝ (Fin d)` with `0 < G.arcCount`. -/
noncomputable def unitDistTriangleFreeRatio (d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
    IsUnitDistanceDigraph V G ∧ 0 < G.arcCount ∧
      (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) = r}

/-- Definitional unfolding of `unitDistTriangleFreeRatio`. -/
lemma unitDistTriangleFreeRatio_def (d : ℕ) :
    unitDistTriangleFreeRatio d =
      sInf {r : ℝ | ∃ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
        IsUnitDistanceDigraph V G ∧ 0 < G.arcCount ∧
          (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) = r} := rfl

/-- The defining set of ratios for `unitDistTriangleFreeRatio d` is bounded below by `0`. -/
theorem unitDistTriangleFreeRatioSet_bddBelow (d : ℕ) :
    BddBelow {r : ℝ | ∃ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
      IsUnitDistanceDigraph V G ∧ 0 < G.arcCount ∧
        (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) = r} :=
  ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩

/-- For `1 ≤ d`, `1` belongs to the defining ratio set of `unitDistTriangleFreeRatio d`, witnessed
by the two-vertex unit-distance digraph `{0, e₀}` with a single directed arc `0 → e₀`. -/
theorem one_mem_unitDistTriangleFreeRatioSet {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) ∈ {r : ℝ | ∃ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
      IsUnitDistanceDigraph V G ∧ 0 < G.arcCount ∧
        (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) = r} := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, hd⟩
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := by
    intro heq
    have : ‖e₀‖ = 0 := by rw [← heq, norm_zero]
    linarith
  let V : Finset (EuclideanSpace ℝ (Fin d)) := {0, e₀}
  let p₀ : V := ⟨0, by simp [V]⟩
  let p₁ : V := ⟨e₀, by simp [V]⟩
  have hp_ne : p₀ ≠ p₁ := fun heq ↦ hne (congrArg Subtype.val heq)
  let G : Digraph V := ⟨fun u v ↦ u = p₀ ∧ v = p₁⟩
  have hunit : IsUnitDistanceDigraph V G := by
    rintro u v ⟨rfl, rfl⟩
    simpa [p₀, p₁] using he₀_norm
  have hpos : 0 < G.arcCount := arcCount_pos_iff.mpr ⟨p₀, p₁, rfl, rfl⟩
  have htri : IsDirectedTriangleFree G := by
    rintro x y z ⟨_, rfl⟩ ⟨hy0, _⟩ _
    exact hp_ne hy0.symm
  refine ⟨V, G, hunit, hpos, ?_⟩
  rw [maxTriangleFreeArcCount_eq_arcCount_of_isDirectedTriangleFree htri,
    div_self (Nat.cast_ne_zero.mpr hpos.ne')]

/-- For `1 ≤ d`, the defining set of ratios for `unitDistTriangleFreeRatio d` is nonempty. -/
theorem unitDistTriangleFreeRatioSet_nonempty {d : ℕ} (hd : 1 ≤ d) :
    {r : ℝ | ∃ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
      IsUnitDistanceDigraph V G ∧ 0 < G.arcCount ∧
        (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) = r}.Nonempty :=
  ⟨1, one_mem_unitDistTriangleFreeRatioSet hd⟩

/-- For every finite unit-distance digraph `G` in `EuclideanSpace ℝ (Fin d)` with `0 < G.arcCount`,
`unitDistTriangleFreeRatio d` bounds `(maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ)` from
below. -/
theorem unitDistTriangleFreeRatio_le {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {G : Digraph V} (hunit : IsUnitDistanceDigraph V G) (hpos : 0 < G.arcCount) :
    unitDistTriangleFreeRatio d ≤ (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) :=
  csInf_le (unitDistTriangleFreeRatioSet_bddBelow d) ⟨V, G, hunit, hpos, rfl⟩

/-- Greatest-lower-bound characterization of `unitDistTriangleFreeRatio d` for `1 ≤ d`. -/
theorem le_unitDistTriangleFreeRatio_iff {d : ℕ} (hd : 1 ≤ d) {c : ℝ} :
    c ≤ unitDistTriangleFreeRatio d ↔
      ∀ (V : Finset (EuclideanSpace ℝ (Fin d))) (G : Digraph V),
        IsUnitDistanceDigraph V G → 0 < G.arcCount →
          c ≤ (maxTriangleFreeArcCount G : ℝ) / (G.arcCount : ℝ) := by
  refine ⟨fun hc V G hunit hpos ↦ hc.trans (unitDistTriangleFreeRatio_le hunit hpos), fun h ↦ ?_⟩
  refine le_csInf (unitDistTriangleFreeRatioSet_nonempty hd) ?_
  rintro _ ⟨V, G, hunit, hpos, rfl⟩
  exact h V G hunit hpos

/-- For `1 ≤ d`, `unitDistTriangleFreeRatio d ≤ 1`. -/
theorem unitDistTriangleFreeRatio_le_one {d : ℕ} (hd : 1 ≤ d) :
    unitDistTriangleFreeRatio d ≤ 1 :=
  csInf_le (unitDistTriangleFreeRatioSet_bddBelow d) (one_mem_unitDistTriangleFreeRatioSet hd)

/-- Every finite unit-distance digraph in `EuclideanSpace ℝ (Fin 1)` is bipartite (properly
2-colored by the parity of `⌊u 0⌋`) and therefore directed-triangle-free. -/
theorem IsUnitDistanceDigraph.isDirectedTriangleFree_one
    {V : Finset (EuclideanSpace ℝ (Fin 1))} {G : Digraph V}
    (hunit : IsUnitDistanceDigraph V G) : IsDirectedTriangleFree G := by
  refine isDirectedTriangleFree_of_twoColoring
    (fun u : V ↦ decide (⌊(u : EuclideanSpace ℝ (Fin 1)) 0⌋ % 2 = 0)) ?_
  intro u v huv heq
  have hnorm : ‖(u : EuclideanSpace ℝ (Fin 1)) - (v : EuclideanSpace ℝ (Fin 1))‖ = 1 := hunit huv
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hnorm
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hnorm
  have hmod_iff : ⌊(u : EuclideanSpace ℝ (Fin 1)) 0⌋ % 2 = 0 ↔
      ⌊(v : EuclideanSpace ℝ (Fin 1)) 0⌋ % 2 = 0 := decide_eq_decide.mp heq
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hnorm with hdiff | hdiff
  · have hu : (u : EuclideanSpace ℝ (Fin 1)) 0 = (v : EuclideanSpace ℝ (Fin 1)) 0 + 1 := by
      linarith
    rw [hu, Int.floor_add_one] at hmod_iff
    omega
  · have hv : (v : EuclideanSpace ℝ (Fin 1)) 0 = (u : EuclideanSpace ℝ (Fin 1)) 0 + 1 := by
      linarith
    rw [hv, Int.floor_add_one] at hmod_iff
    omega

/-- Exact one-dimensional benchmark: `unitDistTriangleFreeRatio 1 = 1`. -/
theorem unitDistTriangleFreeRatio_one : unitDistTriangleFreeRatio 1 = 1 := by
  refine le_antisymm (unitDistTriangleFreeRatio_le_one (le_refl 1)) ?_
  rw [le_unitDistTriangleFreeRatio_iff (le_refl 1)]
  intro V G hunit hpos
  rw [maxTriangleFreeArcCount_eq_arcCount_of_isDirectedTriangleFree
      hunit.isDirectedTriangleFree_one,
    div_self (Nat.cast_ne_zero.mpr hpos.ne')]

end UnitDistanceDigraph

end Papers.arxiv_2607_07991
