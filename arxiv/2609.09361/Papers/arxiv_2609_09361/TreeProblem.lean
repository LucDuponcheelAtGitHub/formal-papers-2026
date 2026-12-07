module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hierarchical Optimization Problem over Rooted Tree Networks

Formalizes the bidirectional rooted tree network model, node-level hierarchical optimization
problem, level-wise chain multi-layer reformulation, and disjoint problem specialization from
Section 2 and Section 3.1 of `arXiv:2609.09361v2` (*Communication-efficient ADMM over Hierarchical
Networks*).

## Main declarations

- **Tree hierarchy**: `treeDepth`, `nodeDepth`, `LevelVertex`, `ChildVertex`, `IsParentNode`,
  `IsLeafNode`, `NonRootVertex`, `treeDepth_ge_two`.
- **Variables, constraints, and problem structure**: `LevelVarIdx`, `LevelSpace`, `LayerEdgeIdx`,
  `LayerDualSpace`, `HierOptProblem`, `nodeProj`, `nodeInj`, `edgeMatrixA`, `edgeMatrixB`,
  `levelMatrixA`, `levelMatrixB`, `levelVectorC`, `levelCost`, `totalObj`.
- **Feasibility and reformulation equivalence**: `HierOptProblem.IsNodeFeasible`,
  `HierOptProblem.IsLevelFeasible`, `isLevelFeasible_iff_isNodeFeasible`, `IsOptimal`,
  `convexOn_levelCost`, `convexOn_totalObj`.
- **Disjoint problem specialization**: `disjointProblem`, `disjointProblem_edge_eq_iff`,
  `disjointProblem_isNodeFeasible_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.09361v2`):
- Section `\ref{sec:tree-opt}` (`\eqref{eq:prob-tree-opt}`): `HierOptProblem`, `totalObj`,
  `HierOptProblem.IsNodeFeasible`, `IsOptimal`.
- Section `\ref{sec:app}` (`\eqref{prob:disjoint}`): `disjointProblem`,
  `disjointProblem_edge_eq_iff`, `disjointProblem_isNodeFeasible_iff`.
- Section `\ref{sec:lagrangian}` (`\eqref{prob:chain_mul_block_opt}`): `levelMatrixA`,
  `levelMatrixB`, `levelVectorC`, `levelCost`, `isLevelFeasible_iff_isNodeFeasible`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

/-! ### 1. Rooted Tree Network and Level Structure -/

section TreeHierarchy

variable {V : Type*}

/-- Maximum graph distance from `root` in a finite tree `G`. -/
@[expose] noncomputable def maxTreeDist [Fintype V] (G : SimpleGraph V) (root : V) : ℕ :=
  Finset.univ.sup (fun v : V ↦ G.dist root v)

/-- Definitional unfolding of `maxTreeDist`. -/
theorem maxTreeDist_def [Fintype V] (G : SimpleGraph V) (root : V) :
    maxTreeDist G root = Finset.univ.sup (fun v : V ↦ G.dist root v) := rfl

/-- Total number of levels `D` of the rooted tree `(G, root)` (1-based count). -/
@[expose] noncomputable def treeDepth [Fintype V] (G : SimpleGraph V) (root : V) : ℕ :=
  maxTreeDist G root + 1

/-- Definitional unfolding of `treeDepth`. -/
theorem treeDepth_def [Fintype V] (G : SimpleGraph V) (root : V) :
    treeDepth G root = maxTreeDist G root + 1 := rfl

/-- Every vertex has distance at most `maxTreeDist G root`. -/
theorem dist_le_maxTreeDist [Fintype V] (G : SimpleGraph V) (root v : V) :
    G.dist root v ≤ maxTreeDist G root :=
  Finset.le_sup (Finset.mem_univ v)

/-- Every vertex has distance strictly less than `treeDepth G root`. -/
theorem dist_lt_treeDepth [Fintype V] (G : SimpleGraph V) (root v : V) :
    G.dist root v < treeDepth G root :=
  Nat.lt_succ_of_le (dist_le_maxTreeDist G root v)

/-- `treeDepth` is always at least `1`. -/
theorem one_le_treeDepth [Fintype V] (G : SimpleGraph V) (root : V) :
    1 ≤ treeDepth G root :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- In a nontrivial finite tree, `treeDepth G root ≥ 2` so `treeDepth G root - 1 ≥ 1`. -/
theorem two_le_treeDepth [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V) [Nontrivial V] :
    2 ≤ treeDepth G root := by
  obtain ⟨v, hv⟩ := exists_ne root
  have hpos : 0 < G.dist root v := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
    · exact hv h.symm
    · exact h (hG.connected root v)
  have hle : 1 ≤ maxTreeDist G root := hpos.trans_le (dist_le_maxTreeDist G root v)
  exact Nat.succ_le_succ hle

/-- Zero-based depth index `Fin (treeDepth G root)` of a vertex `v`. -/
@[expose] noncomputable def nodeDepth [Fintype V] (G : SimpleGraph V) (root v : V) :
    Fin (treeDepth G root) :=
  ⟨G.dist root v, dist_lt_treeDepth G root v⟩

/-- Definitional unfolding of `nodeDepth`. -/
theorem nodeDepth_def [Fintype V] (G : SimpleGraph V) (root v : V) :
    (nodeDepth G root v : ℕ) = G.dist root v := rfl

@[simp, grind =]
theorem nodeDepth_root [Fintype V] (G : SimpleGraph V) (root : V) :
    (nodeDepth G root root : ℕ) = 0 := by
  simp [nodeDepth_def]

/-- Type of vertices at zero-based level `d : Fin (treeDepth G root)`. -/
abbrev LevelVertex [Fintype V] (G : SimpleGraph V) (root : V) (d : Fin (treeDepth G root)) :
    Type _ :=
  {v : V // G.dist root v = d.1}

/-- The root vertex as a `LevelVertex` at depth `0`. -/
@[expose] noncomputable def rootLevelVertex [Fintype V] (G : SimpleGraph V) (root : V) :
    LevelVertex G root ⟨0, one_le_treeDepth G root⟩ :=
  ⟨root, SimpleGraph.dist_self⟩

/-- At level `0`, every `LevelVertex` equals `rootLevelVertex`. -/
theorem levelVertex_zero_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (v : LevelVertex G root ⟨0, one_le_treeDepth G root⟩) :
    v = rootLevelVertex G root := by
  ext
  rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp v.2 with h | h
  · exact h.symm
  · exact absurd (hG.connected root v.1) h

/-- Every non-root vertex `w ≠ root` has `0 < G.dist root w`. -/
theorem dist_pos_of_ne {G : SimpleGraph V} (hG : G.IsTree) {root w : V} (hw : w ≠ root) :
    0 < G.dist root w := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
  · exact hw h.symm
  · exact h (hG.connected root w)

/-- Type of non-root vertices (in bijection with parent-child edges of the tree). -/
abbrev NonRootVertex (V : Type*) (root : V) : Type _ := {w : V // w ≠ root}

/-- The parent of a non-root vertex `w` in the rooted tree `(G, root)`. -/
@[expose] noncomputable def parentOf {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (w : NonRootVertex V root) : V :=
  hG.rootParent root w.1

/-- Definitional unfolding of `parentOf`. -/
theorem parentOf_def {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (w : NonRootVertex V root) :
    parentOf hG root w = hG.rootParent root w.1 := rfl

/-- Graph distance from `root` to `parentOf w` plus `1` equals `G.dist root w`. -/
theorem dist_parentOf_add_one {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (w : NonRootVertex V root) :
    G.dist root (parentOf hG root w) + 1 = G.dist root w.1 := by
  rw [parentOf_def, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := root)]
  exact hG.dist_rootParent_add_one w.2

/-- If `w` lies at level `k.succ` (`k : Fin (treeDepth G root - 1)`), then `w ≠ root`. -/
theorem ne_root_of_dist_eq_succ [Fintype V] {G : SimpleGraph V} (root : V)
    {k : Fin (treeDepth G root - 1)} {w : V} (hw : G.dist root w = k.1 + 1) :
    w ≠ root := by
  intro h; subst h; simp at hw

/-- If `w` lies at level `k.succ`, then `parentOf w` lies at level `k.castSucc`. -/
theorem dist_parentOf_of_dist_eq_succ [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    G.dist root (hG.rootParent root w.1) = k.castSucc.1 := by
  have hne : w.1 ≠ root := ne_root_of_dist_eq_succ root w.2
  have h := hG.dist_rootParent_add_one hne
  rw [SimpleGraph.dist_comm (u := hG.rootParent root w.1) (v := root),
    SimpleGraph.dist_comm (u := w.1) (v := root)] at h
  have hw2 : G.dist root w.1 = k.1 + 1 := w.2
  change G.dist root (hG.rootParent root w.1) = k.1
  omega

/-- The parent `LevelVertex` at level `k.castSucc` of a level-`k.succ` vertex `w`. -/
@[expose] noncomputable def parentLevelVertex [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    LevelVertex G root k.castSucc :=
  ⟨hG.rootParent root w.1, dist_parentOf_of_dist_eq_succ hG root w⟩

/-- Definitional unfolding of `parentLevelVertex`. -/
theorem parentLevelVertex_val [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    (parentLevelVertex hG root w).1 = hG.rootParent root w.1 := rfl

/-- Children of vertex `u : V` in `(G, root)` (`\mathcal{C}_{d,i}` in the paper). -/
abbrev ChildVertex {G : SimpleGraph V} (hG : G.IsTree) (root u : V) : Type _ :=
  {w : V // w ≠ root ∧ hG.rootParent root w = u}

/-- Predicate asserting that `u` is a parent node (has at least one child). -/
@[expose] def IsParentNode {G : SimpleGraph V} (hG : G.IsTree) (root u : V) : Prop :=
  Nonempty (ChildVertex hG root u)

/-- Predicate asserting that `u` is a leaf node (has no children). -/
@[expose] def IsLeafNode {G : SimpleGraph V} (hG : G.IsTree) (root u : V) : Prop :=
  IsEmpty (ChildVertex hG root u)

/-- Every vertex is either a parent node or a leaf node. -/
theorem isParentNode_or_isLeafNode {G : SimpleGraph V} (hG : G.IsTree) (root u : V) :
    IsParentNode hG root u ∨ IsLeafNode hG root u := by
  by_cases h : Nonempty (ChildVertex hG root u)
  · exact Or.inl h
  · exact Or.inr (not_nonempty_iff.mp h)

/-- A vertex `u` cannot be both a parent node and a leaf node. -/
theorem not_isParentNode_and_isLeafNode {G : SimpleGraph V} (hG : G.IsTree) (root u : V) :
    ¬ (IsParentNode hG root u ∧ IsLeafNode hG root u) := by
  rintro ⟨⟨c⟩, hle⟩
  exact hle.false c

/-- Every child of a level-`k.castSucc` vertex `u` lies at level `k.succ`. -/
theorem dist_child_of_dist_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {k : Fin (treeDepth G root - 1)} (u : LevelVertex G root k.castSucc)
    (w : ChildVertex hG root u.1) :
    G.dist root w.1 = k.succ.1 := by
  have hne : w.1 ≠ root := w.2.1
  have hpar : hG.rootParent root w.1 = u.1 := w.2.2
  have h := hG.dist_rootParent_add_one hne
  rw [hpar, SimpleGraph.dist_comm (u := u.1) (v := root),
    SimpleGraph.dist_comm (u := w.1) (v := root)] at h
  have hu : G.dist root u.1 = k.1 := u.2
  change G.dist root w.1 = k.1 + 1
  omega

/-- In a nontrivial tree, the root node is always a parent node (`\mathcal{L}_1 = \emptyset`). -/
theorem isParentNode_root {G : SimpleGraph V} (hG : G.IsTree) (root : V) [Nontrivial V] :
    IsParentNode hG root root := by
  obtain ⟨v, hv⟩ := exists_ne root
  have hdist : 0 < G.dist root v := dist_pos_of_ne hG hv
  let u := (hG.rootParent root)^[G.dist root v - 1] v
  have hdu : G.dist u root = 1 := by
    suffices ∀ m z, G.dist z root = m + 1 →
        G.dist ((hG.rootParent root)^[m] z) root = 1 by
      exact this (G.dist root v - 1) v (by rw [SimpleGraph.dist_comm]; omega)
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
      intro z hz
      have hne : z ≠ root := by
        intro h; subst h; simp at hz
      have hstep := hG.dist_rootParent_add_one hne
      rw [Function.iterate_succ_apply]
      exact ih (hG.rootParent root z) (by omega)
  have hne_u : u ≠ root := by
    intro h
    have hz : G.dist u root = 0 := by rw [h, SimpleGraph.dist_self]
    omega
  have hp_dist := hG.dist_rootParent_add_one hne_u
  have hp_zero : G.dist (hG.rootParent root u) root = 0 := by omega
  have hp_root : hG.rootParent root u = root := by
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hp_zero with h | h
    · exact h
    · exact absurd (hG.connected (hG.rootParent root u) root) h
  exact ⟨⟨u, hne_u, hp_root⟩⟩

/-- No vertex at the deepest level `Fin.last (treeDepth G root - 1)` has any children. -/
theorem isLeafNode_of_dist_eq_max [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {u : V} (hu : G.dist root u = maxTreeDist G root) :
    IsLeafNode hG root u := by
  refine ⟨fun w ↦ ?_⟩
  have hwne : w.1 ≠ root := w.2.1
  have hwp : hG.rootParent root w.1 = u := w.2.2
  have hstep := dist_parentOf_add_one hG root ⟨w.1, hwne⟩
  rw [parentOf_def] at hstep
  change G.dist root (hG.rootParent root w.1) + 1 = G.dist root w.1 at hstep
  rw [hwp, hu] at hstep
  have hle := dist_le_maxTreeDist G root w.1
  omega

end TreeHierarchy

/-! ### 2. Index Types, Euclidean Spaces, and Hierarchical Problem Structure -/

section ProblemDef

variable {V : Type*} [Fintype V]

/-- Variable index type at depth `d : Fin (treeDepth G root)`: pairs `(v, j)` where `v` is a
vertex at depth `d` and `j : Fin (n v)`. -/
abbrev LevelVarIdx (n : V → ℕ) (G : SimpleGraph V) (root : V)
    (d : Fin (treeDepth G root)) : Type _ :=
  Σ v : LevelVertex G root d, Fin (n v.1)

/-- Euclidean decision-variable space at depth `d` (`\mathbb{R}^{n_d}`). -/
abbrev LevelSpace (n : V → ℕ) (G : SimpleGraph V) (root : V)
    (d : Fin (treeDepth G root)) : Type _ :=
  EuclideanSpace ℝ (LevelVarIdx n G root d)

/-- Constraint index type at layer `k : Fin (treeDepth G root - 1)` (between levels `k` and
`k + 1`): pairs `(w, r)` where `w` is a vertex at depth `k + 1` and `r : Fin (s w)`. -/
abbrev LayerEdgeIdx {G : SimpleGraph V} (root : V) (s : NonRootVertex V root → ℕ)
    (k : Fin (treeDepth G root - 1)) : Type _ :=
  Σ w : LevelVertex G root k.succ, Fin (s ⟨w.1, ne_root_of_dist_eq_succ root w.2⟩)

/-- Euclidean dual / constraint-residual space at layer `k` (`\mathbb{R}^{s_k}`). -/
abbrev LayerDualSpace {G : SimpleGraph V} (root : V) (s : NonRootVertex V root → ℕ)
    (k : Fin (treeDepth G root - 1)) : Type _ :=
  EuclideanSpace ℝ (LayerEdgeIdx root s k)

/-- Projection extracting node `v`'s decision vector `x_{d,v} ∈ ℝ^{n v}` from the level vector
`x_d`. -/
noncomputable def nodeProj (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (v : LevelVertex G root d) :
    LevelSpace n G root d →L[ℝ] EuclideanSpace ℝ (Fin (n v.1)) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x.ofLp ⟨v, j⟩)
    map_add' := fun _ _ ↦ by ext j; rfl
    map_smul' := fun _ _ ↦ by ext j; rfl
    cont := by
      have h1 : Continuous (fun (x : LevelSpace n G root d) (j : Fin (n v.1)) ↦
          x.ofLp ⟨v, j⟩) :=
        continuous_pi fun j ↦
          PiLp.continuous_apply 2 (fun (_ : LevelVarIdx n G root d) ↦ ℝ) ⟨v, j⟩
      exact (PiLp.continuous_toLp (p := 2) (β := fun (_ : Fin (n v.1)) ↦ ℝ)).comp h1 }

@[simp, grind =]
theorem nodeProj_apply (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (v : LevelVertex G root d)
    (x : LevelSpace n G root d) (j : Fin (n v.1)) :
    nodeProj n G root v x j = x ⟨v, j⟩ := by
  unfold nodeProj; rfl

/-- Zero-padding injection embedding node `v`'s decision vector `u ∈ ℝ^{n v}` into `LevelSpace`
at depth `d`. -/
noncomputable def nodeInj (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (v : LevelVertex G root d) :
    EuclideanSpace ℝ (Fin (n v.1)) →L[ℝ] LevelSpace n G root d :=
  let _ : DecidableEq V := Classical.decEq V
  { toFun := fun u ↦ WithLp.toLp 2 (fun ⟨v', j⟩ ↦ if h : v' = v then u (h ▸ j) else 0)
    map_add' := fun x y ↦ by
      ext ⟨v', j⟩
      by_cases h : v' = v
      · subst h; simp
      · simp [h]
    map_smul' := fun a x ↦ by
      ext ⟨v', j⟩
      by_cases h : v' = v
      · subst h; simp
      · simp [h]
    cont := by
      have h1 : Continuous (fun (u : EuclideanSpace ℝ (Fin (n v.1)))
          (p : LevelVarIdx n G root d) ↦ if h : p.1 = v then u (h ▸ p.2) else 0) := by
        refine continuous_pi fun ⟨v', j⟩ ↦ ?_
        by_cases h : v' = v
        · subst h; simp only [↓reduceDIte]
          exact PiLp.continuous_apply 2 (fun (_ : Fin (n v'.1)) ↦ ℝ) j
        · simp only [h, ↓reduceDIte]; exact continuous_const
      exact (PiLp.continuous_toLp (p := 2)
        (β := fun (_ : LevelVarIdx n G root d) ↦ ℝ)).comp h1 }

@[simp]
theorem nodeProj_nodeInj_self (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (v : LevelVertex G root d) (u : EuclideanSpace ℝ (Fin (n v.1))) :
    nodeProj n G root v (nodeInj n G root v u) = u := by
  classical
  ext j; unfold nodeInj; simp

@[simp]
theorem nodeProj_nodeInj_of_ne (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} {v v' : LevelVertex G root d} (h : v' ≠ v)
    (u : EuclideanSpace ℝ (Fin (n v.1))) :
    nodeProj n G root v' (nodeInj n G root v u) = 0 := by
  classical
  ext j; unfold nodeInj; simp [h]

/-- Replacing node `v`'s component of `x` with `u`, leaving all other nodes at depth `d` fixed. -/
noncomputable def updateNode (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (x : LevelSpace n G root d) (v : LevelVertex G root d)
    (u : EuclideanSpace ℝ (Fin (n v.1))) : LevelSpace n G root d :=
  let _ : DecidableEq V := Classical.decEq V
  WithLp.toLp 2 (fun ⟨v', j⟩ ↦ if h : v' = v then u (h ▸ j) else x ⟨v', j⟩)

@[simp]
theorem nodeProj_updateNode_self (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (x : LevelSpace n G root d) (v : LevelVertex G root d)
    (u : EuclideanSpace ℝ (Fin (n v.1))) :
    nodeProj n G root v (updateNode n G root x v u) = u := by
  classical
  ext j; unfold updateNode; simp

@[simp]
theorem nodeProj_updateNode_of_ne (n : V → ℕ) (G : SimpleGraph V) (root : V)
    {d : Fin (treeDepth G root)} (x : LevelSpace n G root d) {v v' : LevelVertex G root d}
    (h : v' ≠ v) (u : EuclideanSpace ℝ (Fin (n v.1))) :
    nodeProj n G root v' (updateNode n G root x v u) = nodeProj n G root v' x := by
  classical
  ext j; unfold updateNode; simp [h]

/-- Inner product decomposition across nodes at level `d`. -/
theorem inner_levelSpace_eq_sum (n : V → ℕ) (G : SimpleGraph V) (root : V)
    (d : Fin (treeDepth G root)) (x z : LevelSpace n G root d) :
    ⟪x, z⟫_ℝ = ∑ v : LevelVertex G root d, ⟪nodeProj n G root v x, nodeProj n G root v z⟫_ℝ := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nodeProj_apply]
  rw [← Fintype.sum_sigma']

/-- Squared Euclidean norm decomposition across nodes at level `d`. -/
theorem norm_sq_levelSpace_eq_sum (n : V → ℕ) (G : SimpleGraph V) (root : V)
    (d : Fin (treeDepth G root)) (x : LevelSpace n G root d) :
    ‖x‖ ^ 2 = ∑ v : LevelVertex G root d, ‖nodeProj n G root v x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_levelSpace_eq_sum n G root d x x

/-- A hierarchical convex optimization problem over the finite rooted tree `(G, hG, root)`,
matching Problem `(1)` in `arXiv:2609.09361`. -/
structure HierOptProblem (V : Type*)
    (G : SimpleGraph V) (hG : G.IsTree) (root : V) where
  /-- Decision variable dimension `n_{d,i}` at each node `v`. -/
  nodeDim : V → ℕ
  /-- Number of scalar constraints `s_{d,ij}` on each parent-child edge (indexed by child `w`). -/
  edgeDim : NonRootVertex V root → ℕ
  /-- Local finite-valued cost function `f_{d,i} : ℝ^{n_{d,i}} → ℝ` at each node `v`. -/
  cost : ∀ v : V, EuclideanSpace ℝ (Fin (nodeDim v)) → ℝ
  /-- Convexity of each local cost function `f_{d,i}`. -/
  cost_convex : ∀ v : V, ConvexOn ℝ Set.univ (cost v)
  /-- Parent-side constraint matrix `A_{d,ij}` on the edge to non-root child `w`. -/
  matA : ∀ w : NonRootVertex V root,
    Matrix (Fin (edgeDim w)) (Fin (nodeDim (parentOf hG root w))) ℝ
  /-- Child-side constraint matrix `B_{d,ij}` on the edge to non-root child `w`. -/
  matB : ∀ w : NonRootVertex V root, Matrix (Fin (edgeDim w)) (Fin (nodeDim w.1)) ℝ
  /-- Constraint right-hand side vector `c_{d,ij}` on the edge to non-root child `w`. -/
  rhsC : ∀ w : NonRootVertex V root, EuclideanSpace ℝ (Fin (edgeDim w))

namespace HierOptProblem

variable {G : SimpleGraph V} {hG : G.IsTree} {root : V} (P : HierOptProblem V G hG root)

/-- Level-wise primal vector tuple `x : ∀ d, LevelSpace P.nodeDim G root d`. -/
abbrev PrimalVec : Type _ := ∀ d : Fin (treeDepth G root), LevelSpace P.nodeDim G root d

/-- Level-wise dual vector tuple `y : ∀ k, LayerDualSpace root P.edgeDim k`. -/
abbrev DualVec : Type _ := ∀ k : Fin (treeDepth G root - 1), LayerDualSpace root P.edgeDim k

/-- Node-level projection `(x)_{d,v}` from a full primal variable tuple `x`. -/
noncomputable def primalAt (x : P.PrimalVec) {d : Fin (treeDepth G root)}
    (v : LevelVertex G root d) : EuclideanSpace ℝ (Fin (P.nodeDim v.1)) :=
  nodeProj P.nodeDim G root v (x d)

/-- Definitional unfolding of `primalAt`. -/
theorem primalAt_def (x : P.PrimalVec) {d : Fin (treeDepth G root)}
    (v : LevelVertex G root d) :
    P.primalAt x v = nodeProj P.nodeDim G root v (x d) := by
  unfold primalAt; rfl

/-- Node-level objective `f_v` at vertex `v`. -/
noncomputable def nodeCost (v : V) : EuclideanSpace ℝ (Fin (P.nodeDim v)) → ℝ := P.cost v

/-- Level-wise cost `f_d(x_d) = ∑_{v ∈ V_d} f_{d,v}(x_{d,v})`. -/
noncomputable def levelCost (d : Fin (treeDepth G root))
    (xd : LevelSpace P.nodeDim G root d) : ℝ :=
  ∑ v : LevelVertex G root d, P.cost v.1 (nodeProj P.nodeDim G root v xd)

/-- Definitional unfolding of `levelCost`. -/
theorem levelCost_def (d : Fin (treeDepth G root)) (xd : LevelSpace P.nodeDim G root d) :
    P.levelCost d xd =
      ∑ v : LevelVertex G root d, P.cost v.1 (nodeProj P.nodeDim G root v xd) := by
  unfold levelCost; rfl

/-- Total global objective `J(x) = ∑_{d=1}^D f_d(x_d)`. -/
noncomputable def totalObj (x : P.PrimalVec) : ℝ :=
  ∑ d : Fin (treeDepth G root), P.levelCost d (x d)

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def (x : P.PrimalVec) :
    P.totalObj x = ∑ d : Fin (treeDepth G root), P.levelCost d (x d) := by
  unfold totalObj; rfl

/-- Each `levelCost d` is convex on `Set.univ`. -/
theorem convexOn_levelCost (d : Fin (treeDepth G root)) :
    ConvexOn ℝ Set.univ (P.levelCost d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  unfold levelCost
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  simpa only [smul_eq_mul] using
    (P.cost_convex v.1).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- `totalObj` is convex on `Set.univ`. -/
theorem convexOn_totalObj : ConvexOn ℝ Set.univ P.totalObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (P.convexOn_levelCost d).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Helper: extract the `LayerEdgeIdx` edge non-root vertex witness. -/
@[expose] def edgeNonRoot {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    NonRootVertex V root :=
  ⟨w.1, ne_root_of_dist_eq_succ root w.2⟩

/-- Underlying vertex of `edgeNonRoot w`. -/
@[simp, grind =]
theorem edgeNonRoot_val {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    (edgeNonRoot w).1 = w.1 := rfl

/-- Parent of `edgeNonRoot w` equals the underlying vertex of `parentLevelVertex hG root w`. -/
theorem parentOf_edgeNonRoot {k : Fin (treeDepth G root - 1)} (w : LevelVertex G root k.succ) :
    parentOf hG root (edgeNonRoot w) = (parentLevelVertex hG root w).1 := rfl

/-- Layer-wise right-hand side vector `c_d` in `LayerDualSpace root k`. -/
noncomputable def levelVectorC (k : Fin (treeDepth G root - 1)) :
    LayerDualSpace root P.edgeDim k :=
  WithLp.toLp 2 (fun ⟨w, r⟩ ↦ P.rhsC (edgeNonRoot w) r)

/-- Coordinate evaluation of `levelVectorC`. -/
@[simp, grind =]
theorem levelVectorC_apply (k : Fin (treeDepth G root - 1))
    (w : LevelVertex G root k.succ) (r : Fin (P.edgeDim (edgeNonRoot w))) :
    P.levelVectorC k ⟨w, r⟩ = P.rhsC (edgeNonRoot w) r := by
  unfold levelVectorC; rfl

section LayerMatrices

variable [DecidableEq V]

/-- Layer-wise parent matrix `A_d` mapping `LevelSpace k.castSucc` to `LayerDualSpace root k`,
with zero columns on leaf nodes at level `k.castSucc`. -/
noncomputable def levelMatrixA (k : Fin (treeDepth G root - 1)) :
    Matrix (LayerEdgeIdx root P.edgeDim k) (LevelVarIdx P.nodeDim G root k.castSucc) ℝ :=
  Matrix.of fun ⟨w, r⟩ ⟨v, j⟩ ↦
    if h : v = parentLevelVertex hG root w then
      P.matA (edgeNonRoot w) r (by
        have hp : parentOf hG root (edgeNonRoot w) = v.1 := by
          rw [h, parentLevelVertex_val, parentOf_def]; rfl
        exact cast (congrArg (fun z ↦ Fin (P.nodeDim z)) hp.symm) j)
    else 0

/-- Layer-wise child matrix `B_d` mapping `LevelSpace k.succ` to `LayerDualSpace root k`. -/
noncomputable def levelMatrixB (k : Fin (treeDepth G root - 1)) :
    Matrix (LayerEdgeIdx root P.edgeDim k) (LevelVarIdx P.nodeDim G root k.succ) ℝ :=
  Matrix.of fun ⟨w, r⟩ ⟨u, j⟩ ↦
    if h : u = w then
      P.matB (edgeNonRoot w) r (cast (congrArg (fun z ↦ Fin (P.nodeDim z.1)) h) j)
    else 0

/-- Evaluation of `(levelMatrixA k).toEuclideanLin x` at edge `w` equals
`A_{p,w} x_{p}` as a Euclidean vector. -/
theorem toEuclideanLin_levelMatrixA_apply (k : Fin (treeDepth G root - 1))
    (x : LevelSpace P.nodeDim G root k.castSucc) (w : LevelVertex G root k.succ)
    (r : Fin (P.edgeDim (edgeNonRoot w))) :
    (P.levelMatrixA k).toEuclideanLin x ⟨w, r⟩ =
      ((P.matA (edgeNonRoot w)).toEuclideanLin
        (WithLp.toLp 2 (fun j ↦ x ⟨parentLevelVertex hG root w,
          cast (congrArg (fun z ↦ Fin (P.nodeDim z))
            (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j⟩))) r := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, levelMatrixA, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (parentLevelVertex hG root w)]
  · simp only [↓reduceDIte]
    have hpar : parentOf hG root (edgeNonRoot w) = (parentLevelVertex hG root w).1 := by
      rw [parentOf_def, parentLevelVertex_val]; rfl
    refine Finset.sum_equiv (Fin.castOrderIso (congrArg P.nodeDim hpar)).toEquiv
      (by simp) (fun j _ ↦ ?_)
    cases hpar; rfl
  · intro v _ hv
    simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluation of `(levelMatrixB k).toEuclideanLin x` at edge `w` equals `B_{p,w} x_w`. -/
theorem toEuclideanLin_levelMatrixB_apply (k : Fin (treeDepth G root - 1))
    (x : LevelSpace P.nodeDim G root k.succ) (w : LevelVertex G root k.succ)
    (r : Fin (P.edgeDim (edgeNonRoot w))) :
    (P.levelMatrixB k).toEuclideanLin x ⟨w, r⟩ =
      (P.matB (edgeNonRoot w)).toEuclideanLin (nodeProj P.nodeDim G root w x) r := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, levelMatrixB, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single w]
  · simp only [↓reduceDIte]
    rfl
  · intro u _ hu
    simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Node-level edge feasibility predicate `\eqref{eq:tree-cstr}`: every parent-child edge
satisfies `A_{d,ij} x_{d,i} + B_{d,ij} x_{d+1,j} = c_{d,ij}`. -/
def IsNodeFeasible (x : P.PrimalVec) : Prop :=
  ∀ (k : Fin (treeDepth G root - 1)) (w : LevelVertex G root k.succ)
    (r : Fin (P.edgeDim (edgeNonRoot w))),
      (P.levelMatrixA k).toEuclideanLin (x k.castSucc) ⟨w, r⟩ +
        (P.levelMatrixB k).toEuclideanLin (x k.succ) ⟨w, r⟩ =
      P.levelVectorC k ⟨w, r⟩

/-- Definitional unfolding of `IsNodeFeasible`. -/
theorem isNodeFeasible_def (x : P.PrimalVec) :
    P.IsNodeFeasible x ↔
      ∀ (k : Fin (treeDepth G root - 1)) (w : LevelVertex G root k.succ)
        (r : Fin (P.edgeDim (edgeNonRoot w))),
          (P.levelMatrixA k).toEuclideanLin (x k.castSucc) ⟨w, r⟩ +
            (P.levelMatrixB k).toEuclideanLin (x k.succ) ⟨w, r⟩ =
          P.levelVectorC k ⟨w, r⟩ := by
  unfold IsNodeFeasible; exact Iff.rfl

/-- Level-wise chain constraint feasibility predicate `\eqref{prob:chain_cstr}`:
`A_d x_d + B_d x_{d+1} = c_d` for all `d = 1, ..., D - 1`. -/
def IsLevelFeasible (x : P.PrimalVec) : Prop :=
  ∀ k : Fin (treeDepth G root - 1),
    (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
      (P.levelMatrixB k).toEuclideanLin (x k.succ) = P.levelVectorC k

/-- Definitional unfolding of `IsLevelFeasible`. -/
theorem isLevelFeasible_def (x : P.PrimalVec) :
    P.IsLevelFeasible x ↔
      ∀ k : Fin (treeDepth G root - 1),
        (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x k.succ) = P.levelVectorC k := by
  unfold IsLevelFeasible; exact Iff.rfl

/-- Equivalence between node-wise feasibility `\eqref{eq:tree-cstr}` and level-wise chain
feasibility `\eqref{prob:chain_cstr}`. -/
theorem isLevelFeasible_iff_isNodeFeasible (x : P.PrimalVec) :
    P.IsLevelFeasible x ↔ P.IsNodeFeasible x := by
  classical
  unfold IsLevelFeasible IsNodeFeasible
  constructor
  · intro h k w r
    have hk := congrFun (congrArg WithLp.ofLp (h k)) ⟨w, r⟩
    simpa only [PiLp.add_apply] using hk
  · intro h k
    ext ⟨w, r⟩
    exact h k w r

/-- Convexity of the feasible set `{x | P.IsLevelFeasible x}`. -/
theorem convex_isLevelFeasible : Convex ℝ {x : P.PrimalVec | P.IsLevelFeasible x} := by
  classical
  intro x hx y hy a b ha hb hab k
  have h1 := hx k
  have h2 := hy k
  change (P.levelMatrixA k).toEuclideanLin (a • x k.castSucc + b • y k.castSucc) +
      (P.levelMatrixB k).toEuclideanLin (a • x k.succ + b • y k.succ) = P.levelVectorC k
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  calc a • (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
        b • (P.levelMatrixA k).toEuclideanLin (y k.castSucc) +
        (a • (P.levelMatrixB k).toEuclideanLin (x k.succ) +
          b • (P.levelMatrixB k).toEuclideanLin (y k.succ))
      = a • ((P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x k.succ)) +
        b • ((P.levelMatrixA k).toEuclideanLin (y k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (y k.succ)) := by module
    _ = a • P.levelVectorC k + b • P.levelVectorC k := by rw [h1, h2]
    _ = (a + b) • P.levelVectorC k := (add_smul a b _).symm
    _ = P.levelVectorC k := by rw [hab, one_smul]

/-- Global optimality predicate for the hierarchical optimization problem `\eqref{eq:prob-tree-opt}`
and its equivalent multi-layer chain reformulation `\eqref{prob:chain_mul_block_opt}`. -/
def IsOptimal (xStar : P.PrimalVec) : Prop :=
  P.IsLevelFeasible xStar ∧ ∀ x : P.PrimalVec, P.IsLevelFeasible x → P.totalObj xStar ≤ P.totalObj x

/-- Definitional unfolding of `IsOptimal`. -/
theorem isOptimal_def (xStar : P.PrimalVec) :
    P.IsOptimal xStar ↔
      P.IsLevelFeasible xStar ∧ ∀ x : P.PrimalVec, P.IsLevelFeasible x →
        P.totalObj xStar ≤ P.totalObj x := by
  unfold IsOptimal; exact Iff.rfl

/-- Explicit single-edge coordinate evaluation of `levelMatrixA` and `levelMatrixB` showing
that `IsNodeFeasible` matches `A_{d,ij} x_{d,i} + B_{d,ij} x_{d+1,j} = c_{d,ij}`. -/
theorem isNodeFeasible_iff_edge (x : P.PrimalVec) :
    P.IsNodeFeasible x ↔
      ∀ (k : Fin (treeDepth G root - 1)) (w : LevelVertex G root k.succ),
        (P.matA (edgeNonRoot w)).toEuclideanLin
          (WithLp.toLp 2 (fun j ↦ x k.castSucc ⟨parentLevelVertex hG root w,
            cast (congrArg (fun z ↦ Fin (P.nodeDim z))
              (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j⟩)) +
        (P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w) =
          P.rhsC (edgeNonRoot w) := by
  classical
  unfold IsNodeFeasible
  constructor
  · intro h k w
    ext r
    have hr := h k w r
    rw [toEuclideanLin_levelMatrixA_apply, toEuclideanLin_levelMatrixB_apply] at hr
    have hpr : P.primalAt x w = nodeProj P.nodeDim G root w (x k.succ) := P.primalAt_def x w
    change ((P.matA (edgeNonRoot w)).toEuclideanLin _) r +
        ((P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w)) r = P.rhsC (edgeNonRoot w) r
    rw [hpr]
    simpa [levelVectorC] using hr
  · intro h k w r
    rw [toEuclideanLin_levelMatrixA_apply, toEuclideanLin_levelMatrixB_apply]
    have hw := h k w
    have hcon := congrFun (congrArg WithLp.ofLp hw) r
    have hpr : P.primalAt x w = nodeProj P.nodeDim G root w (x k.succ) := P.primalAt_def x w
    change ((P.matA (edgeNonRoot w)).toEuclideanLin _) r +
        ((P.matB (edgeNonRoot w)).toEuclideanLin (P.primalAt x w)) r =
      P.rhsC (edgeNonRoot w) r at hcon
    rw [hpr] at hcon
    simpa [levelVectorC] using hcon

end LayerMatrices

end HierOptProblem

end ProblemDef

/-! ### 3. Disjoint Problem Specialization (Section 2.2) -/

section DisjointProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Child-indexed variable coordinates for a disjoint problem: parent variable `x_u` is the
concatenation of `(x_w)_{w ∈ ChildVertex hG root u}`, while leaf nodes keep their local
dimension `leafDim u`. -/
noncomputable def disjointDim {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (v : V) : ℕ :=
  @ite ℕ (IsLeafNode hG root v) (Classical.propDecidable _) (leafDim v)
    (∑ w : ChildVertex hG root v, disjointDim hG root leafDim w.1)
termination_by maxTreeDist G root - G.dist root v
decreasing_by
  have hne : w.1 ≠ root := w.2.1
  have hpar : hG.rootParent root w.1 = v := w.2.2
  have hstep := hG.dist_rootParent_add_one hne
  rw [hpar, SimpleGraph.dist_comm (u := v) (v := root),
    SimpleGraph.dist_comm (u := w.1) (v := root)] at hstep
  have hle := dist_le_maxTreeDist G root w.1
  omega

/-- Canonical equivalence decomposing a parent's disjoint coordinate space `Fin (disjointDim u)`
into child blocks `Σ w : ChildVertex hG root u, Fin (disjointDim w.1)`. -/
noncomputable def disjointChildEquiv {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (u : V) (hnu : ¬ IsLeafNode hG root u) :
    (Σ w : ChildVertex hG root u, Fin (disjointDim hG root leafDim w.1)) ≃
      Fin (disjointDim hG root leafDim u) := by
  have hunf : disjointDim hG root leafDim u =
      ∑ w : ChildVertex hG root u, disjointDim hG root leafDim w.1 := by
    conv_lhs => unfold disjointDim
    exact @ite_eq_right_iff ℕ (IsLeafNode hG root u) (Classical.propDecidable _) _ _ |>.mpr
      fun h ↦ absurd h hnu
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_sigma, hunf]
  refine Finset.sum_congr rfl fun w _ ↦ Fintype.card_fin _

/-- For a non-leaf node `u` and child `w`, the selector matrix `A_{u,w}` extracts the
`w`-block of `x_u` according to `disjointChildEquiv`. -/
noncomputable def disjointMatA {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (w : NonRootVertex V root) :
    Matrix (Fin (disjointDim hG root leafDim w.1))
      (Fin (disjointDim hG root leafDim (parentOf hG root w))) ℝ :=
  let u := parentOf hG root w
  let hnu : ¬ IsLeafNode hG root u := fun hle ↦ hle.false ⟨w.1, w.2, rfl⟩
  let e := disjointChildEquiv hG root leafDim u hnu
  let cw : ChildVertex hG root u := ⟨w.1, w.2, rfl⟩
  Matrix.of fun r j ↦ if e ⟨cw, r⟩ = j then 1 else 0

/-- For a disjoint problem, `B_{u,w} = -I_{n_w}`. -/
noncomputable def disjointMatB {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (w : NonRootVertex V root) :
    Matrix (Fin (disjointDim hG root leafDim w.1)) (Fin (disjointDim hG root leafDim w.1)) ℝ :=
  -1

/-- Disjoint hierarchical optimization problem `\eqref{prob:disjoint}` (`Section \ref{sec:app}`).
-/
@[expose] noncomputable def disjointProblem {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ)
    (cost : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)) → ℝ)
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (cost v)) :
    HierOptProblem V G hG root where
  nodeDim := disjointDim hG root leafDim
  edgeDim w := disjointDim hG root leafDim w.1
  cost := cost
  cost_convex := hconv
  matA := disjointMatA hG root leafDim
  matB := disjointMatB hG root leafDim
  rhsC _ := 0

/-- Applying `(disjointMatA w)` to parent vector `xu` extracts the `w`-block via
`disjointChildEquiv`. -/
theorem disjointMatA_mulVec {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (w : NonRootVertex V root)
    (xu : EuclideanSpace ℝ (Fin (disjointDim hG root leafDim (parentOf hG root w))))
    (r : Fin (disjointDim hG root leafDim w.1)) :
    (disjointMatA hG root leafDim w).toEuclideanLin xu r =
      xu (disjointChildEquiv hG root leafDim (parentOf hG root w)
        (fun hle ↦ hle.false ⟨w.1, w.2, rfl⟩) ⟨⟨w.1, w.2, rfl⟩, r⟩) := by
  unfold disjointMatA
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (disjointChildEquiv hG root leafDim (parentOf hG root w)
    (fun hle ↦ hle.false ⟨w.1, w.2, rfl⟩) ⟨⟨w.1, w.2, rfl⟩, r⟩)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Applying `(disjointMatB w)` to child vector `xw` negates `xw`. -/
theorem disjointMatB_mulVec {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (w : NonRootVertex V root)
    (xw : EuclideanSpace ℝ (Fin (disjointDim hG root leafDim w.1))) :
    (disjointMatB hG root leafDim w).toEuclideanLin xw = -xw := by
  ext r
  unfold disjointMatB
  change ((Matrix.toLpLin 2 2 (-1 : Matrix (Fin (disjointDim hG root leafDim w.1))
    (Fin (disjointDim hG root leafDim w.1)) ℝ)) xw) r = -xw r
  rw [Matrix.toLpLin_apply, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- In `disjointProblem`, the edge constraint `A_{u,w} x_u + B_{u,w} x_w = 0` holds if and only
if the child vector `x_w` equals the `w`-block of `x_u`. -/
theorem disjointProblem_edge_eq_iff {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ)
    (cost : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)) → ℝ)
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (cost v))
    (w : NonRootVertex V root)
    (xu : EuclideanSpace ℝ (Fin (disjointDim hG root leafDim (parentOf hG root w))))
    (xw : EuclideanSpace ℝ (Fin (disjointDim hG root leafDim w.1))) :
    (disjointProblem hG root leafDim cost hconv).matA w *ᵥ xu.ofLp +
        (disjointProblem hG root leafDim cost hconv).matB w *ᵥ xw.ofLp = 0 ↔
      ∀ r, xw r = xu (disjointChildEquiv hG root leafDim (parentOf hG root w)
        (fun hle ↦ hle.false ⟨w.1, w.2, rfl⟩) ⟨⟨w.1, w.2, rfl⟩, r⟩) := by
  change disjointMatA hG root leafDim w *ᵥ xu.ofLp +
      disjointMatB hG root leafDim w *ᵥ xw.ofLp = 0 ↔ _
  unfold disjointMatB
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec]
  constructor
  · intro h r
    have hr := congrFun h r
    have hA : ((disjointMatA hG root leafDim w) *ᵥ xu.ofLp) r =
        (disjointMatA hG root leafDim w).toEuclideanLin xu r := rfl
    change (disjointMatA hG root leafDim w *ᵥ xu.ofLp) r + (-xw.ofLp) r = 0 at hr
    rw [hA, disjointMatA_mulVec, Pi.neg_apply] at hr
    linarith
  · intro h
    ext r
    have hA : ((disjointMatA hG root leafDim w) *ᵥ xu.ofLp) r =
        (disjointMatA hG root leafDim w).toEuclideanLin xu r := rfl
    change (disjointMatA hG root leafDim w *ᵥ xu.ofLp) r + (-xw.ofLp) r = 0
    rw [hA, disjointMatA_mulVec, Pi.neg_apply, h r]
    ring

/-- The stacked selector matrix `[A_{d,ij}]_{j ∈ \mathcal{C}_{d,i}}` for any parent node `u` is a
permutation matrix (bijection of rows and columns via `disjointChildEquiv`). -/
theorem disjointMatA_stacked_eq_perm {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ) (u : V) (hnu : ¬ IsLeafNode hG root u)
    (w : ChildVertex hG root u) (r : Fin (disjointDim hG root leafDim w.1))
    (j : Fin (disjointDim hG root leafDim u)) :
    disjointMatA hG root leafDim ⟨w.1, w.2.1⟩ r
        (cast (congrArg (fun z ↦ Fin (disjointDim hG root leafDim z)) w.2.2.symm) j) =
      if disjointChildEquiv hG root leafDim u hnu ⟨w, r⟩ = j then 1 else 0 := by
  rcases w with ⟨w, hw1, rfl⟩
  unfold disjointMatA
  dsimp only [Matrix.of_apply]
  rfl

/-- Level-wise feasibility of `disjointProblem` holds iff every parent's decision vector equals
the concatenation of its children's decision vectors. -/
theorem disjointProblem_isNodeFeasible_iff {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    (leafDim : V → ℕ)
    (cost : ∀ v : V, EuclideanSpace ℝ (Fin (disjointDim hG root leafDim v)) → ℝ)
    (hconv : ∀ v : V, ConvexOn ℝ Set.univ (cost v))
    (x : (disjointProblem hG root leafDim cost hconv).PrimalVec) :
    (disjointProblem hG root leafDim cost hconv).IsNodeFeasible x ↔
      ∀ (k : Fin (treeDepth G root - 1)) (w : LevelVertex G root k.succ)
        (r : Fin (disjointDim hG root leafDim w.1)),
        (disjointProblem hG root leafDim cost hconv).primalAt x w r =
          x k.castSucc ⟨parentLevelVertex hG root w,
            cast (congrArg (fun z ↦ Fin (disjointDim hG root leafDim z))
              (by rw [parentOf_def, parentLevelVertex_val]; rfl))
            (disjointChildEquiv hG root leafDim
              (parentOf hG root (HierOptProblem.edgeNonRoot w))
              (fun hle ↦ hle.false ⟨w.1, ne_root_of_dist_eq_succ root w.2, rfl⟩)
              ⟨⟨w.1, ne_root_of_dist_eq_succ root w.2, rfl⟩, r⟩)⟩ := by
  let P := disjointProblem hG root leafDim cost hconv
  rw [P.isNodeFeasible_iff_edge]
  refine forall₂_congr fun k w ↦ ?_
  have hB : ∀ r, (P.matB (HierOptProblem.edgeNonRoot w)).toEuclideanLin (P.primalAt x w) r =
      - P.primalAt x w r := fun r ↦
    congrFun (congrArg WithLp.ofLp
      (disjointMatB_mulVec hG root leafDim (HierOptProblem.edgeNonRoot w) (P.primalAt x w))) r
  have hA : ∀ r, (P.matA (HierOptProblem.edgeNonRoot w)).toEuclideanLin
      (WithLp.toLp 2 (fun j ↦ x k.castSucc ⟨parentLevelVertex hG root w,
        cast (congrArg (fun z ↦ Fin (P.nodeDim z))
          (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j⟩)) r =
      x k.castSucc ⟨parentLevelVertex hG root w,
        cast (congrArg (fun z ↦ Fin (disjointDim hG root leafDim z))
          (by rw [parentOf_def, parentLevelVertex_val]; rfl))
        (disjointChildEquiv hG root leafDim
          (parentOf hG root (HierOptProblem.edgeNonRoot w))
          (fun hle ↦ hle.false ⟨w.1, ne_root_of_dist_eq_succ root w.2, rfl⟩)
          ⟨⟨w.1, ne_root_of_dist_eq_succ root w.2, rfl⟩, r⟩)⟩ := fun r ↦ by
    exact disjointMatA_mulVec hG root leafDim (HierOptProblem.edgeNonRoot w)
      (WithLp.toLp 2 (fun j ↦ x k.castSucc ⟨parentLevelVertex hG root w,
        cast (congrArg (fun z ↦ Fin (P.nodeDim z))
          (by rw [parentOf_def, parentLevelVertex_val]; rfl)) j⟩)) r
  constructor
  · intro hw r
    have hr := congrFun (congrArg WithLp.ofLp hw) r
    change ((P.matA (HierOptProblem.edgeNonRoot w)).toEuclideanLin _) r +
        ((P.matB (HierOptProblem.edgeNonRoot w)).toEuclideanLin (P.primalAt x w)) r =
      P.rhsC (HierOptProblem.edgeNonRoot w) r at hr
    rw [hA r, hB r] at hr
    have hC : P.rhsC (HierOptProblem.edgeNonRoot w) r = 0 := rfl
    linarith
  · intro hr
    ext r
    change ((P.matA (HierOptProblem.edgeNonRoot w)).toEuclideanLin _) r +
        ((P.matB (HierOptProblem.edgeNonRoot w)).toEuclideanLin (P.primalAt x w)) r =
      P.rhsC (HierOptProblem.edgeNonRoot w) r
    rw [hA r, hB r, hr r]
    change _ = (0 : ℝ)
    ring

end DisjointProblem

end Papers.arxiv_2609_09361
