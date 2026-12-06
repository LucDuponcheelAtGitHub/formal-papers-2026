module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonuniqueness of Optimal Weights on General Graphs (Remark 5.6)

Formalizes Remark 5.6 (*Nonuniqueness on general graphs*, Section 5.2) of Qing Xia,
*Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `nonUniquenessGraph`: the six-vertex connected graph on `{x, y, a, b, c, d}` with edge set
  `{xy, xa, xb, ab, yc, yd}`, having bridge / tree-like edge `xy`, triangle `xab`, and leaves
  `c, d` attached at `y`.
* `nonUniquenessWeight`: the continuous family `w^{(s)}` (`s ∈ [1, 2]`) with `w_{xy} = 2`,
  `w_{ab} = s`, and `w_e = 1` on `xa, xb, yc, yd`.
* Exact Lin–Lu–Yau curvatures under `w^{(s)}`: `κ(x, y) = 0`, `κ(y, c) = κ(y, d) = 1 / 2`,
  `κ(x, a) = κ(x, b) = 1 / (s + 1)`, and `κ(a, b) = 2 - 1 / (s + 1)`.
* `llyDistortion_nonUniquenessGraph`: `DN_LLY(G) = 2`, and the normalized optimal weights
  contain the nontrivial continuum `{w^{(s)} : 1 ≤ s ≤ 2}`.

## Source correspondence

Corresponds to Section 5.2, Remark 5.6 ("Nonuniqueness on general graphs", lines 1575–1649) of
the staged source paper (`arXiv:2609.12125`).

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Graph Construction and Structural Properties -/

section GraphConstruction

/-- Vertex set `{x, y, a, b, c, d}` of the six-vertex nonuniqueness example graph. -/
inductive NonUniquenessVertex : Type
  | x | y | a | b | c | d
  deriving DecidableEq, Repr

/-- `NonUniquenessVertex` is finite of cardinality `6`. -/
instance instFintypeNonUniquenessVertex : Fintype NonUniquenessVertex :=
  let toFin6 : NonUniquenessVertex → Fin 6
    | .x => 0 | .y => 1 | .a => 2 | .b => 3 | .c => 4 | .d => 5
  let ofFin6 : Fin 6 → NonUniquenessVertex
    | 0 => .x | 1 => .y | 2 => .a | 3 => .b | 4 => .c | 5 => .d
  Fintype.ofEquiv (Fin 6)
    ⟨ofFin6, toFin6,
      by rintro ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega,
      by intro v; cases v <;> rfl⟩

/-- `NonUniquenessVertex` is nonempty. -/
instance instNonemptyNonUniquenessVertex : Nonempty NonUniquenessVertex := ⟨.x⟩

/-- The six-vertex simple graph on `{x, y, a, b, c, d}` with edge set
`{xy, xa, xb, ab, yc, yd}`. -/
def nonUniquenessGraph : SimpleGraph NonUniquenessVertex where
  Adj u v :=
    s(u, v) = s(.x, .y) ∨ s(u, v) = s(.x, .a) ∨ s(u, v) = s(.x, .b) ∨
      s(u, v) = s(.a, .b) ∨ s(u, v) = s(.y, .c) ∨ s(u, v) = s(.y, .d)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

lemma nonUniquenessGraph_def (u v : NonUniquenessVertex) :
    nonUniquenessGraph.Adj u v =
      (s(u, v) = s(.x, .y) ∨ s(u, v) = s(.x, .a) ∨ s(u, v) = s(.x, .b) ∨
        s(u, v) = s(.a, .b) ∨ s(u, v) = s(.y, .c) ∨ s(u, v) = s(.y, .d)) := by rfl

@[simp, grind =] lemma nonUniquenessGraph_adj (u v : NonUniquenessVertex) :
    nonUniquenessGraph.Adj u v ↔
      s(u, v) = s(.x, .y) ∨ s(u, v) = s(.x, .a) ∨ s(u, v) = s(.x, .b) ∨
        s(u, v) = s(.a, .b) ∨ s(u, v) = s(.y, .c) ∨ s(u, v) = s(.y, .d) := Iff.rfl

/-- Adjacency in `nonUniquenessGraph` is decidable. -/
scoped instance instDecidableRelNonUniquenessGraphAdj : DecidableRel nonUniquenessGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (nonUniquenessGraph_adj u v)

/-- `nonUniquenessGraph` is connected. -/
theorem nonUniquenessGraph_connected : nonUniquenessGraph.Connected := by
  have hreach : ∀ v : NonUniquenessVertex, nonUniquenessGraph.Reachable .x v := by
    have hxy : nonUniquenessGraph.Adj .x .y := by decide
    rintro (_ | _ | _ | _ | _ | _)
    · exact Reachable.refl (.x : NonUniquenessVertex)
    · exact hxy.reachable
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact hxy.reachable.trans (Adj.reachable (by decide))
    · exact hxy.reachable.trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The edge `s(.x, .y)` is a bridge in `nonUniquenessGraph`. -/
theorem nonUniquenessGraph_isBridge_xy : nonUniquenessGraph.IsBridge s(.x, .y) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  let side : NonUniquenessVertex → Bool
    | .x | .a | .b => true | .y | .c | .d => false
  have hside : ∀ {u v : NonUniquenessVertex},
      (nonUniquenessGraph.deleteEdges {s(.x, .y)}).Walk u v → side u = side v := fun q ↦ by
    induction q with
    | nil => rfl
    | @cons u v _ hstep _ ih =>
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
      cases u <;> cases v
      all_goals first
        | (exfalso; revert hadj; decide)
        | exact ih | exact absurd rfl hne | exact absurd Sym2.eq_swap hne
  have h := hside p; simp [side] at h

/-- The bridge `s(.x, .y)` is a tree-like edge of `nonUniquenessGraph`. -/
theorem nonUniquenessGraph_isTreeLikeEdge_xy : nonUniquenessGraph.IsTreeLikeEdge .x .y :=
  isTreeLikeEdge_of_isBridge (by decide) nonUniquenessGraph_isBridge_xy

private lemma neighborFinset_x : nonUniquenessGraph.neighborFinset .x = {.y, .a, .b} := by
  ext z
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases z <;> decide

private lemma neighborFinset_y : nonUniquenessGraph.neighborFinset .y = {.x, .c, .d} := by
  ext z
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases z <;> decide

private lemma neighborFinset_a : nonUniquenessGraph.neighborFinset .a = {.x, .b} := by
  ext z
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases z <;> decide

private lemma neighborFinset_b : nonUniquenessGraph.neighborFinset .b = {.x, .a} := by
  ext z
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases z <;> decide

private lemma neighborFinset_c : nonUniquenessGraph.neighborFinset .c = {.y} := by
  ext z; simp only [mem_neighborFinset, Finset.mem_singleton]; cases z <;> decide

private lemma neighborFinset_d : nonUniquenessGraph.neighborFinset .d = {.y} := by
  ext z; simp only [mem_neighborFinset, Finset.mem_singleton]; cases z <;> decide

theorem nonUniquenessGraph_degree_x : nonUniquenessGraph.degree .x = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_x]; decide

theorem nonUniquenessGraph_degree_y : nonUniquenessGraph.degree .y = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_y]; decide

theorem nonUniquenessGraph_degree_a : nonUniquenessGraph.degree .a = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_a]; decide

theorem nonUniquenessGraph_degree_b : nonUniquenessGraph.degree .b = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_b]; decide

theorem nonUniquenessGraph_degree_c : nonUniquenessGraph.degree .c = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_c]; decide

theorem nonUniquenessGraph_degree_d : nonUniquenessGraph.degree .d = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_d]; decide

theorem nonUniquenessGraph_isLeaf_c : nonUniquenessGraph.IsLeaf .c :=
  nonUniquenessGraph.isLeaf_iff_degree_eq_one.2 nonUniquenessGraph_degree_c

theorem nonUniquenessGraph_isLeaf_d : nonUniquenessGraph.IsLeaf .d :=
  nonUniquenessGraph.isLeaf_iff_degree_eq_one.2 nonUniquenessGraph_degree_d

end GraphConstruction

/-! ### 2. The Weight Family `w^{(s)}` -/

section WeightFamily

/-- Edge weights `w^{(s)}` on `nonUniquenessGraph`: `2` on `xy`, `s` on `ab`, and `1` on
`xa`, `xb`, `yc`, `yd`. -/
def nonUniquenessWeight (s : ℝ) (e : nonUniquenessGraph.edgeSet) : ℝ :=
  if e.1 = s(.x, .y) then 2 else if e.1 = s(.a, .b) then s else 1

lemma nonUniquenessWeight_def (s : ℝ) (e : nonUniquenessGraph.edgeSet) :
    nonUniquenessWeight s e =
      if e.1 = s(.x, .y) then 2 else if e.1 = s(.a, .b) then s else 1 := by rfl

@[simp, grind =] lemma nonUniquenessWeight_xy (s : ℝ) :
    nonUniquenessWeight s ⟨s(.x, .y), by decide⟩ = 2 := by rw [nonUniquenessWeight_def]; simp

@[simp, grind =] lemma nonUniquenessWeight_ab (s : ℝ) :
    nonUniquenessWeight s ⟨s(.a, .b), by decide⟩ = s := by rw [nonUniquenessWeight_def]; simp

@[simp, grind =] lemma nonUniquenessWeight_xa (s : ℝ) :
    nonUniquenessWeight s ⟨s(.x, .a), by decide⟩ = 1 := by rw [nonUniquenessWeight_def]; simp

@[simp, grind =] lemma nonUniquenessWeight_xb (s : ℝ) :
    nonUniquenessWeight s ⟨s(.x, .b), by decide⟩ = 1 := by rw [nonUniquenessWeight_def]; simp

@[simp, grind =] lemma nonUniquenessWeight_yc (s : ℝ) :
    nonUniquenessWeight s ⟨s(.y, .c), by decide⟩ = 1 := by rw [nonUniquenessWeight_def]; simp

@[simp, grind =] lemma nonUniquenessWeight_yd (s : ℝ) :
    nonUniquenessWeight s ⟨s(.y, .d), by decide⟩ = 1 := by rw [nonUniquenessWeight_def]; simp

/-- For `0 < s`, `nonUniquenessWeight s` is a positive edge-set weight. -/
theorem isPosEdgeSetWeight_nonUniquenessWeight {s : ℝ} (hs : 0 < s) :
    nonUniquenessGraph.IsPosEdgeSetWeight (nonUniquenessWeight s) :=
  (nonUniquenessGraph.isPosEdgeSetWeight_iff _).2 fun _ ↦ by
    rw [nonUniquenessWeight_def]; split_ifs <;> linarith

private lemma edgeWeightedDegree_x (w : nonUniquenessGraph.edgeSet → ℝ) :
    nonUniquenessGraph.edgeWeightedDegree w .x =
      w ⟨s(.x, .y), by decide⟩ + w ⟨s(.x, .a), by decide⟩ + w ⟨s(.x, .b), by decide⟩ := by
  rw [edgeWeightedDegree_def, neighborFinset_x, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .x .y),
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .x .a),
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .x .b)]
  ring

private lemma edgeWeightedDegree_y (w : nonUniquenessGraph.edgeSet → ℝ) :
    nonUniquenessGraph.edgeWeightedDegree w .y =
      w ⟨s(.x, .y), by decide⟩ + w ⟨s(.y, .c), by decide⟩ + w ⟨s(.y, .d), by decide⟩ := by
  rw [edgeWeightedDegree_def, neighborFinset_y, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, nonUniquenessGraph.edgeWeightFun_symm,
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .x .y),
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .y .c),
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .y .d)]
  ring

private lemma edgeWeightedDegree_nw_x (s : ℝ) :
    nonUniquenessGraph.edgeWeightedDegree (nonUniquenessWeight s) .x = 4 := by
  rw [edgeWeightedDegree_x]; simp; norm_num

private lemma edgeWeightedDegree_nw_y (s : ℝ) :
    nonUniquenessGraph.edgeWeightedDegree (nonUniquenessWeight s) .y = 4 := by
  rw [edgeWeightedDegree_y]; simp; norm_num

private lemma edgeWeightedDegree_nw_a (s : ℝ) :
    nonUniquenessGraph.edgeWeightedDegree (nonUniquenessWeight s) .a = s + 1 := by
  rw [edgeWeightedDegree_def, neighborFinset_a, Finset.sum_insert (by decide),
    Finset.sum_singleton, nonUniquenessGraph.edgeWeightFun_symm _ .a .x,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .a),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .a .b),
    nonUniquenessWeight_xa, nonUniquenessWeight_ab]
  ring

private lemma edgeWeightedDegree_nw_b (s : ℝ) :
    nonUniquenessGraph.edgeWeightedDegree (nonUniquenessWeight s) .b = s + 1 := by
  rw [edgeWeightedDegree_def, neighborFinset_b, Finset.sum_insert (by decide),
    Finset.sum_singleton, nonUniquenessGraph.edgeWeightFun_symm _ .b .x,
    nonUniquenessGraph.edgeWeightFun_symm _ .b .a,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .b),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .a .b),
    nonUniquenessWeight_xb, nonUniquenessWeight_ab]
  ring

end WeightFamily

/-! ### 3. Exact Lin–Lu–Yau Curvatures of `w^{(s)}` -/

section CurvatureCalculations

private lemma normWeightedLaplacian_x (s : ℝ) (f : NonUniquenessVertex → ℝ) :
    nonUniquenessGraph.normWeightedLaplacian (nonUniquenessWeight s) f .x =
      (2 * (f .y - f .x) + (f .a - f .x) + (f .b - f .x)) / 4 := by
  rw [normWeightedLaplacian_def, edgeWeightedDegree_nw_x, neighborFinset_x,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .y),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .a),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .b),
    nonUniquenessWeight_xy, nonUniquenessWeight_xa, nonUniquenessWeight_xb]
  ring

private lemma normWeightedLaplacian_a (s : ℝ) (f : NonUniquenessVertex → ℝ) :
    nonUniquenessGraph.normWeightedLaplacian (nonUniquenessWeight s) f .a =
      ((f .x - f .a) + s * (f .b - f .a)) / (s + 1) := by
  rw [normWeightedLaplacian_def, edgeWeightedDegree_nw_a, neighborFinset_a,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    nonUniquenessGraph.edgeWeightFun_symm _ .a .x,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .a),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .a .b),
    nonUniquenessWeight_xa, nonUniquenessWeight_ab]
  ring

private lemma normWeightedLaplacian_b (s : ℝ) (f : NonUniquenessVertex → ℝ) :
    nonUniquenessGraph.normWeightedLaplacian (nonUniquenessWeight s) f .b =
      ((f .x - f .b) + s * (f .a - f .b)) / (s + 1) := by
  rw [normWeightedLaplacian_def, edgeWeightedDegree_nw_b, neighborFinset_b,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    nonUniquenessGraph.edgeWeightFun_symm _ .b .x, nonUniquenessGraph.edgeWeightFun_symm _ .b .a,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .b),
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .a .b),
    nonUniquenessWeight_xb, nonUniquenessWeight_ab]
  ring

/-- Weighted Lin–Lu–Yau curvature on `s(.x, .y)` is `0`. -/
theorem nonUniquenessWeight_curv_xy {s : ℝ} (hs : 0 < s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .x .y = 0 := by
  rw [treeLike_curvature_formula (isPosEdgeSetWeight_nonUniquenessWeight hs)
    nonUniquenessGraph_isTreeLikeEdge_xy,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .x .y),
    nonUniquenessWeight_xy, edgeWeightedDegree_nw_x, edgeWeightedDegree_nw_y]
  norm_num

/-- Weighted Lin–Lu–Yau curvature on `s(.y, .c)` is `1 / 2`. -/
theorem nonUniquenessWeight_curv_yc {s : ℝ} (hs : 0 < s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .y .c = 1 / 2 := by
  rw [weightedLinLuYau_comm, (leaf_curvature_formula (isPosEdgeSetWeight_nonUniquenessWeight hs)
    nonUniquenessGraph_isLeaf_c (by decide)).1, nonUniquenessGraph.edgeWeightFun_symm,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .y .c),
    nonUniquenessWeight_yc, edgeWeightedDegree_nw_y]
  norm_num

/-- Weighted Lin–Lu–Yau curvature on `s(.y, .d)` is `1 / 2`. -/
theorem nonUniquenessWeight_curv_yd {s : ℝ} (hs : 0 < s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .y .d = 1 / 2 := by
  rw [weightedLinLuYau_comm, (leaf_curvature_formula (isPosEdgeSetWeight_nonUniquenessWeight hs)
    nonUniquenessGraph_isLeaf_d (by decide)).1, nonUniquenessGraph.edgeWeightFun_symm,
    nonUniquenessGraph.edgeWeightFun_of_adj _ (by decide : nonUniquenessGraph.Adj .y .d),
    nonUniquenessWeight_yd, edgeWeightedDegree_nw_y]
  norm_num

/-- Weighted Lin–Lu–Yau curvature on `s(.x, .a)` is `1 / (s + 1)` for `1 / 3 ≤ s`. -/
theorem nonUniquenessWeight_curv_xa {s : ℝ} (hs : 1 / 3 ≤ s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .x .a = 1 / (s + 1) := by
  have hs0 : 0 < s := by linarith
  have hs1 : (s + 1 : ℝ) ≠ 0 := by linarith
  have hw := isPosEdgeSetWeight_nonUniquenessWeight hs0
  refine le_antisymm ?_ ?_
  · let f : NonUniquenessVertex → ℝ
      | .x => 0 | .a => 1 | .b => 1 | .y => -1 | .c => -2 | .d => -2
    have hlip : ∀ u v, nonUniquenessGraph.Adj u v → |f u - f v| ≤ 1 := fun u v huv ↦ by
      cases u <;> cases v <;> simp only [nonUniquenessGraph_adj, Sym2.eq_iff,
        reduceCtorEq, and_self, or_self, and_false, and_true] at huv
      all_goals (dsimp only [f]; norm_num)
    have hle := weightedLinLuYau_le_of_potential hw (by decide : nonUniquenessGraph.Adj .x .a)
      hlip (by dsimp only [f]; norm_num)
    rw [normWeightedLaplacian_x, normWeightedLaplacian_a] at hle
    dsimp only [f] at hle
    refine hle.trans_eq ?_; field_simp [hs1]; ring
  · refine le_weightedLinLuYau_of_forall_potential hw (by decide) fun f hlip hdiff ↦ ?_
    have hyx : -1 ≤ f .y - f .x := (abs_le.1 (hlip .y .x (by decide))).1
    have hbx : f .b - f .x ≤ 1 := (abs_le.1 (hlip .b .x (by decide))).2
    have h01 : 0 ≤ (f .y - f .x + 1) / 2 := by linarith
    have h02 : 0 ≤ (f .b - f .a) * (1 - 3 * s) / (4 * (s + 1)) :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
    rw [normWeightedLaplacian_x, normWeightedLaplacian_a]
    have hid :
        (2 * (f .y - f .x) + (f .a - f .x) + (f .b - f .x)) / 4 -
            ((f .x - f .a) + s * (f .b - f .a)) / (s + 1) - 1 / (s + 1) =
          (f .y - f .x + 1) / 2 + (f .b - f .a) * (1 - 3 * s) / (4 * (s + 1)) := by
      have hax : f .a = f .x + 1 := by linarith
      rw [hax]; field_simp [hs1]; ring
    linarith

private def swapABFun : NonUniquenessVertex → NonUniquenessVertex
  | .a => .b | .b => .a | v => v

private def swapAB : nonUniquenessGraph ≃g nonUniquenessGraph where
  toFun := swapABFun
  invFun := swapABFun
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun v ↦ by cases v <;> rfl
  map_rel_iff' := by intro u v; cases u <;> cases v <;> decide

private lemma nonUniquenessWeight_comp_swapAB (s : ℝ) :
    nonUniquenessWeight s ∘ swapAB.mapEdgeSet = nonUniquenessWeight s := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change nonUniquenessWeight s ⟨s(swapABFun u, swapABFun v), _⟩ =
      nonUniquenessWeight s ⟨s(u, v), he⟩
    rw [nonUniquenessWeight_def, nonUniquenessWeight_def]
    cases u <;> cases v <;> simp [swapABFun, Sym2.eq_swap]

/-- Weighted Lin–Lu–Yau curvature on `s(.x, .b)` is `1 / (s + 1)` for `1 / 3 ≤ s`. -/
theorem nonUniquenessWeight_curv_xb {s : ℝ} (hs : 1 / 3 ≤ s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .x .b = 1 / (s + 1) := by
  have h := swapAB.weightedLinLuYau_eq (nonUniquenessWeight s) .x .a
  change nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s ∘ swapAB.mapEdgeSet) .x .a =
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .x .b at h
  rw [nonUniquenessWeight_comp_swapAB] at h
  exact h.symm.trans (nonUniquenessWeight_curv_xa hs)

/-- Weighted Lin–Lu–Yau curvature on `s(.a, .b)` is `2 - 1 / (s + 1)`. -/
theorem nonUniquenessWeight_curv_ab {s : ℝ} (hs : 0 < s) :
    nonUniquenessGraph.weightedLinLuYau (nonUniquenessWeight s) .a .b = 2 - 1 / (s + 1) := by
  have hs1 : (s + 1 : ℝ) ≠ 0 := by linarith
  have hw := isPosEdgeSetWeight_nonUniquenessWeight hs
  have heq : ∀ f : NonUniquenessVertex → ℝ, f .b - f .a = 1 →
      nonUniquenessGraph.normWeightedLaplacian (nonUniquenessWeight s) f .a -
        nonUniquenessGraph.normWeightedLaplacian (nonUniquenessWeight s) f .b =
        2 - 1 / (s + 1) := fun f hdiff ↦ by
    rw [normWeightedLaplacian_a, normWeightedLaplacian_b]
    have hfb : f .b = f .a + 1 := by linarith
    rw [hfb]; field_simp [hs1]; ring
  refine le_antisymm ?_ (le_weightedLinLuYau_of_forall_potential hw (by decide) fun f _ hdiff ↦
    (heq f hdiff).ge)
  let f : NonUniquenessVertex → ℝ
    | .b => 1 | _ => 0
  have hlip : ∀ u v, nonUniquenessGraph.Adj u v → |f u - f v| ≤ 1 := fun u v huv ↦ by
    cases u <;> cases v <;> simp only [nonUniquenessGraph_adj, Sym2.eq_iff,
      reduceCtorEq, and_self, or_self, and_false, and_true] at huv
    all_goals (dsimp only [f]; norm_num)
  have hdiff : f .b - f .a = 1 := by dsimp only [f]; norm_num
  exact (weightedLinLuYau_le_of_potential hw (by decide : nonUniquenessGraph.Adj .a .b)
    hlip hdiff).trans_eq (heq f hdiff)

end CurvatureCalculations

/-! ### 4. Distortion and Nonuniqueness of Optimal Weights -/

section DistortionAndNonuniqueness

/-- Every `nonUniquenessWeight s` with `s ∈ [1, 2]` is admissible. -/
theorem isAdmissibleWeight_nonUniquenessWeight {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    IsAdmissibleWeight nonUniquenessGraph (nonUniquenessWeight s) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hs3 : 1 / 3 ≤ s := by linarith [hs.1]
  have hlt : 1 / (s + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [hs.1]) (by linarith [hs.1])
  rw [isAdmissibleWeight_iff]
  refine ⟨isPosEdgeSetWeight_nonUniquenessWeight hs0, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [nonUniquenessGraph.edgeWeightedLinLuYau_mk _ he]
    cases u <;> cases v
    all_goals try (exfalso; revert he; decide)
    · rw [nonUniquenessWeight_curv_xy hs0]
    · rw [nonUniquenessWeight_curv_xa hs3]; positivity
    · rw [nonUniquenessWeight_curv_xb hs3]; positivity
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_xy hs0]
    · rw [nonUniquenessWeight_curv_yc hs0]; norm_num
    · rw [nonUniquenessWeight_curv_yd hs0]; norm_num
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_xa hs3]; positivity
    · rw [nonUniquenessWeight_curv_ab hs0]; linarith
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_xb hs3]; positivity
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_ab hs0]; linarith
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_yc hs0]; norm_num
    · rw [weightedLinLuYau_comm, nonUniquenessWeight_curv_yd hs0]; norm_num

/-- Every `nonUniquenessWeight s` with `s ∈ [1, 2]` is normalized (`inf_e w_e = 1`). -/
theorem isNormalizedWeight_nonUniquenessWeight {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    IsNormalizedWeight nonUniquenessGraph (nonUniquenessWeight s) := by
  rw [isNormalizedWeight_iff]
  refine ⟨isPosEdgeSetWeight_nonUniquenessWeight (by linarith [hs.1]), fun _ ↦ ?_⟩
  refine IsLeast.csInf_eq ⟨⟨⟨s(.x, .a), by decide⟩, nonUniquenessWeight_xa s⟩, ?_⟩
  rintro _ ⟨e, rfl⟩; rw [nonUniquenessWeight_def]; split_ifs <;> linarith [hs.1]

/-- Every `nonUniquenessWeight s` with `s ∈ [1, 2]` has distortion `2`. -/
theorem weightDistortion_nonUniquenessWeight {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    weightDistortion nonUniquenessGraph (nonUniquenessWeight s) = 2 := by
  have hne : Nonempty nonUniquenessGraph.edgeSet := ⟨⟨s(.x, .y), by decide⟩⟩
  have hsup_ub : ∀ r ∈ Set.range (nonUniquenessWeight s), r ≤ 2 := by
    rintro _ ⟨e, rfl⟩; rw [nonUniquenessWeight_def]; split_ifs <;> linarith [hs.2]
  have hsup_eq : sSup (Set.range (nonUniquenessWeight s)) = 2 :=
    IsGreatest.csSup_eq ⟨⟨⟨s(.x, .y), by decide⟩, nonUniquenessWeight_xy s⟩, hsup_ub⟩
  rw [weightDistortion_eq_sSup_of_normalized (isNormalizedWeight_nonUniquenessWeight hs)
    ⟨2, hsup_ub⟩, hsup_eq]
  rfl

/-- Every admissible positive edge weight on `nonUniquenessGraph` has distortion at least `2`. -/
theorem two_le_weightDistortion_of_isAdmissibleWeight {w : nonUniquenessGraph.edgeSet → ℝ}
    (hw : IsAdmissibleWeight nonUniquenessGraph w) :
    (2 : EReal) ≤ weightDistortion nonUniquenessGraph w := by
  obtain ⟨hw_pos, hw_curv⟩ := (isAdmissibleWeight_iff nonUniquenessGraph w).1 hw
  have hne : Nonempty nonUniquenessGraph.edgeSet := ⟨⟨s(.x, .y), by decide⟩⟩
  obtain ⟨hb, hm_pos⟩ := weightDistortion_lt_top_iff.1 (weightDistortion_lt_top_of_finite hw_pos)
  set m : ℝ := sInf (Set.range w)
  set M : ℝ := sSup (Set.range w)
  have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw_pos.nonneg e⟩
  have hm_le (e : nonUniquenessGraph.edgeSet) : m ≤ w e := csInf_le hbb ⟨e, rfl⟩
  have hcurv : 0 ≤ nonUniquenessGraph.weightedLinLuYau w .x .y := by
    rw [← nonUniquenessGraph.edgeWeightedLinLuYau_mk w (by decide : nonUniquenessGraph.Adj .x .y)]
    exact hw_curv _
  rw [treeLike_curvature_nonneg_iff hw_pos nonUniquenessGraph_isTreeLikeEdge_xy,
    nonUniquenessGraph.edgeWeightFun_of_adj w (by decide : nonUniquenessGraph.Adj .x .y),
    edgeWeightedDegree_x, edgeWeightedDegree_y] at hcurv
  have hdx_lb : 2 * m ≤ w ⟨s(.x, .a), by decide⟩ + w ⟨s(.x, .b), by decide⟩ := by
    linarith [hm_le ⟨s(.x, .a), by decide⟩, hm_le ⟨s(.x, .b), by decide⟩]
  have hdy_lb : 2 * m ≤ w ⟨s(.y, .c), by decide⟩ + w ⟨s(.y, .d), by decide⟩ := by
    linarith [hm_le ⟨s(.y, .c), by decide⟩, hm_le ⟨s(.y, .d), by decide⟩]
  have hmul : (2 * m) ^ 2 ≤ (w ⟨s(.x, .y), by decide⟩) ^ 2 := by
    have h1 : (2 * m) * (2 * m) ≤
        (w ⟨s(.x, .a), by decide⟩ + w ⟨s(.x, .b), by decide⟩) *
          (w ⟨s(.y, .c), by decide⟩ + w ⟨s(.y, .d), by decide⟩) :=
      mul_le_mul hdx_lb hdy_lb (by linarith) (by linarith)
    nlinarith
  have hw_le_M : w ⟨s(.x, .y), by decide⟩ ≤ M := le_csSup hb ⟨⟨s(.x, .y), by decide⟩, rfl⟩
  have hw_pos' : 0 < w ⟨s(.x, .y), by decide⟩ := hw_pos.pos _
  have hsum : 0 < M + 2 * m := by linarith
  have h2m_le_M : 2 * m ≤ M := by nlinarith
  rw [weightDistortion_of_bddAbove_pos_sInf hb hm_pos]
  change ((2 : ℝ) : EReal) ≤ ((M / m : ℝ) : EReal)
  exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hm_pos).2 (by linarith))

/-- The Lin–Lu–Yau curvature-distortion number of `nonUniquenessGraph` is `2`. -/
theorem llyDistortion_nonUniquenessGraph : llyDistortion nonUniquenessGraph = 2 := by
  have hne : Nonempty nonUniquenessGraph.edgeSet := ⟨⟨s(.x, .y), by decide⟩⟩
  refine le_antisymm ?_ (le_llyDistortion_iff.2 fun _ hw ↦
    two_le_weightDistortion_of_isAdmissibleWeight hw)
  have hs1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  calc llyDistortion nonUniquenessGraph
      ≤ weightDistortion nonUniquenessGraph (nonUniquenessWeight 1) :=
        llyDistortion_le_of_admissible (isAdmissibleWeight_nonUniquenessWeight hs1)
    _ = 2 := weightDistortion_nonUniquenessWeight hs1

/-- Every `nonUniquenessWeight s` with `s ∈ [1, 2]` is an optimal weight on
`nonUniquenessGraph`. -/
theorem isOptimalWeight_nonUniquenessWeight {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    IsOptimalWeight nonUniquenessGraph (nonUniquenessWeight s) :=
  (isOptimalWeight_iff _ _).2 ⟨isAdmissibleWeight_nonUniquenessWeight hs,
    (weightDistortion_nonUniquenessWeight hs).trans llyDistortion_nonUniquenessGraph.symm⟩

/-- Different parameters `s ≠ s'` produce distinct weights `nonUniquenessWeight s`. -/
theorem nonUniquenessWeight_injective : Function.Injective nonUniquenessWeight := fun _ _ h ↦ by
  simpa using congrFun h ⟨s(.a, .b), by decide⟩

end DistortionAndNonuniqueness

end Papers.arxiv_2609_12125
