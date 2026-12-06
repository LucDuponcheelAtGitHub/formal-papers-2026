module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Lexing Ying,
   "Variational inference and density estimation with non-negative tensor of hierarchical tucker
   format", arXiv:2606.23949 (v1), https://arxiv.org/abs/2606.23949v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.BranchContraction

/-!
# Complete Binary Tree Structure and Dyadic Variable Partitions

Formalization of the complete binary tree graph of depth `L`, dyadic variable bipartitions, and
the branch-to-dyadic bridge from Section 2 (`sec:alg`) and Figure 1 (`fig: NHT`) of Xun Tang,
Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with non-negative
tensor of hierarchical tucker format* (`arXiv:2606.23949v1`,
`main.tex`).

## Main declarations

* **Complete binary tree (`Papers.arxiv_2606_23949`)**: `BinaryTreeNode`, `binaryRoot`,
  `binaryLeftChild`, `binaryRightChild`, `binaryParent`, `completeBinaryTree`,
  `card_binaryTreeNode`, `card_edgeFinset_completeBinaryTree`, `isTree_completeBinaryTree`,
  `binaryLeaves`, `binaryLeafEquiv`, `neighborFinset_binaryRoot`, `degree_binaryRoot`,
  `neighborFinset_middle`, `degree_middle`, `neighborFinset_leaf`, `degree_leaf`,
  `binaryLeaves_eq_leaves`.
* **Dyadic partitions & branch bridge (`Papers.arxiv_2606_23949`)**: `dyadicBlock`,
  `mem_dyadicBlock_iff_bounds`, `dyadicBlock_zero`, `dyadicBlock_last`, `dyadicBlock_partition`,
  `dyadicBlock_split`, `dyadicBlock_split_disjoint`, `mem_splitSide_parent_iff`,
  `image_binaryLeafEquiv_splitSide_parent`, `image_binaryLeafEquiv_parent_splitSide`,
  `middle_branch_dyadic_bridge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* `\label{fig: NHT}` (lines 84–89) & Section 2 Notation (lines 147–156): complete binary tree and
  leaf degrees (`completeBinaryTree`, `isTree_completeBinaryTree`, `binaryLeaves_eq_leaves`).
* `\label{eqn: bipartition}` (lines 149–156): `dyadicBlock`, `dyadicBlock_partition`,
  `dyadicBlock_split`, `middle_branch_dyadic_bridge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23949

/-! ### 1. Complete Binary Tree of Depth `L` -/

section CompleteBinaryTree
/-- Node of a complete binary tree of depth `L`, at level `l : Fin (L + 1)` and `k : Fin (2 ^ l.1)`.
-/
abbrev BinaryTreeNode (L : ℕ) : Type := Σ l : Fin (L + 1), Fin (2 ^ l.1)
private lemma binaryTreeNode_ext {L : ℕ} {u v : BinaryTreeNode L} (hl : u.1.1 = v.1.1)
    (hk : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨⟨l₁, _⟩, ⟨k₁, _⟩⟩; rcases v with ⟨⟨l₂, _⟩, ⟨k₂, _⟩⟩
  dsimp only at hl hk; subst hl hk; rfl
private lemma binaryTreeNode_level_ne {L : ℕ} {u v : BinaryTreeNode L} (h : u.1.1 ≠ v.1.1) :
    u ≠ v := fun heq ↦ h (congrArg (fun z : BinaryTreeNode L ↦ z.1.1) heq)
/-- Root node `⟨0, 0⟩` of the complete binary tree of depth `L`. -/
def binaryRoot (L : ℕ) : BinaryTreeNode L := ⟨0, 0⟩
/-- Definitional expansion of `binaryRoot`. -/
theorem binaryRoot_def (L : ℕ) : binaryRoot L = ⟨0, 0⟩ := rfl
@[simp, grind =] theorem binaryRoot_level (L : ℕ) : (binaryRoot L).1.1 = 0 := rfl
@[simp, grind =] theorem binaryRoot_idx (L : ℕ) : (binaryRoot L).2.1 = 0 := rfl
/-- Characterization of equality with `binaryRoot L` in terms of level `0`. -/
theorem eq_binaryRoot_iff {L : ℕ} {u : BinaryTreeNode L} : u = binaryRoot L ↔ u.1.1 = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun hl ↦ binaryTreeNode_ext hl (by
    have hk : u.2.1 < 1 := by simpa [hl] using u.2.isLt
    rw [binaryRoot_idx]; omega)⟩
/-- Left child `⟨l + 1, 2 * k⟩` of node `u = ⟨l, k⟩` when `l < L`. -/
def binaryLeftChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) : BinaryTreeNode L :=
  ⟨⟨u.1.1 + 1, by omega⟩,
    ⟨2 * u.2.1, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left u.2.isLt (by omega)⟩⟩
/-- Definitional expansion of `binaryLeftChild`. -/
theorem binaryLeftChild_def {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    binaryLeftChild u h = ⟨⟨u.1.1 + 1, by omega⟩,
      ⟨2 * u.2.1, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left u.2.isLt (by omega)⟩⟩ := rfl
@[simp, grind =] theorem binaryLeftChild_level {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (binaryLeftChild u h).1.1 = u.1.1 + 1 := rfl
@[simp, grind =] theorem binaryLeftChild_idx {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (binaryLeftChild u h).2.1 = 2 * u.2.1 := rfl
/-- Right child `⟨l + 1, 2 * k + 1⟩` of node `u = ⟨l, k⟩` when `l < L`. -/
def binaryRightChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) : BinaryTreeNode L :=
  ⟨⟨u.1.1 + 1, by omega⟩, ⟨2 * u.2.1 + 1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩
/-- Definitional expansion of `binaryRightChild`. -/
theorem binaryRightChild_def {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    binaryRightChild u h = ⟨⟨u.1.1 + 1, by omega⟩,
      ⟨2 * u.2.1 + 1, by rw [pow_succ']; have := u.2.isLt; omega⟩⟩ := rfl
@[simp, grind =] theorem binaryRightChild_level {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (binaryRightChild u h).1.1 = u.1.1 + 1 := rfl
@[simp, grind =] theorem binaryRightChild_idx {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (binaryRightChild u h).2.1 = 2 * u.2.1 + 1 := rfl
/-- Parent `⟨l - 1, k / 2⟩` of a non-root node `u = ⟨l, k⟩` (`0 < l`). -/
def binaryParent {L : ℕ} (u : BinaryTreeNode L) (h : 0 < u.1.1) : BinaryTreeNode L :=
  ⟨⟨u.1.1 - 1, by omega⟩, ⟨u.2.1 / 2, by
    have hp : 2 ^ u.1.1 = 2 * 2 ^ (u.1.1 - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]
    exact Nat.div_lt_of_lt_mul (hp ▸ u.2.isLt)⟩⟩
/-- Definitional expansion of `binaryParent`. -/
theorem binaryParent_def {L : ℕ} (u : BinaryTreeNode L) (h : 0 < u.1.1) :
    binaryParent u h = ⟨⟨u.1.1 - 1, by omega⟩, ⟨u.2.1 / 2, by
      have hp : 2 ^ u.1.1 = 2 * 2 ^ (u.1.1 - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]
      exact Nat.div_lt_of_lt_mul (hp ▸ u.2.isLt)⟩⟩ := rfl
@[simp, grind =] theorem binaryParent_level {L : ℕ} (u : BinaryTreeNode L) (h : 0 < u.1.1) :
    (binaryParent u h).1.1 = u.1.1 - 1 := rfl
@[simp, grind =] theorem binaryParent_idx {L : ℕ} (u : BinaryTreeNode L) (h : 0 < u.1.1) :
    (binaryParent u h).2.1 = u.2.1 / 2 := rfl
@[simp] theorem binaryParent_binaryLeftChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    binaryParent (binaryLeftChild u h) (by simp) = u := binaryTreeNode_ext (by simp) (by simp)
@[simp] theorem binaryParent_binaryRightChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    binaryParent (binaryRightChild u h) (by simp) = u :=
  binaryTreeNode_ext (by simp) (by simp; omega)
/-- Left and right children of any node are distinct. -/
theorem binaryLeftChild_ne_binaryRightChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    binaryLeftChild u h ≠ binaryRightChild u h := fun heq ↦ by
  have hk := congrArg (fun z : BinaryTreeNode L ↦ z.2.1) heq; simp at hk
/-- Every non-root node is either the left or right child of its parent. -/
theorem binaryNode_eq_left_or_right_of_parent {L : ℕ} {v : BinaryTreeNode L} (hv : 0 < v.1.1) :
    have hp : (binaryParent v hv).1.1 < L := by have := v.1.isLt; rw [binaryParent_level]; omega
    v = binaryLeftChild (binaryParent v hv) hp ∨ v = binaryRightChild (binaryParent v hv) hp := by
  intro hp; rcases Nat.mod_two_eq_zero_or_one v.2.1 with h0 | h1
  · exact Or.inl (binaryTreeNode_ext (by rw [binaryLeftChild_level, binaryParent_level]; omega)
      (by rw [binaryLeftChild_idx, binaryParent_idx]; omega))
  · exact Or.inr (binaryTreeNode_ext (by rw [binaryRightChild_level, binaryParent_level]; omega)
      (by rw [binaryRightChild_idx, binaryParent_idx]; omega))
/-- Complete binary tree of depth `L` on `BinaryTreeNode L`. -/
def completeBinaryTree (L : ℕ) : SimpleGraph (BinaryTreeNode L) where
  Adj u v := (∃ h : u.1.1 < L, v = binaryLeftChild u h ∨ v = binaryRightChild u h) ∨
    (∃ h : v.1.1 < L, u = binaryLeftChild v h ∨ u = binaryRightChild v h)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, heq | heq⟩ | ⟨_, heq | heq⟩ <;>
      exact absurd (congrArg (fun z : BinaryTreeNode L ↦ z.1.1) heq) (by simp)⟩
/-- Definitional expansion of adjacency in `completeBinaryTree`. -/
theorem completeBinaryTree_def (L : ℕ) (u v : BinaryTreeNode L) :
    (completeBinaryTree L).Adj u v ↔
      (∃ h : u.1.1 < L, v = binaryLeftChild u h ∨ v = binaryRightChild u h) ∨
      (∃ h : v.1.1 < L, u = binaryLeftChild v h ∨ u = binaryRightChild v h) := Iff.rfl
/-- Decidability of adjacency in `completeBinaryTree L`. -/
instance instDecidableRelCompleteBinaryTreeAdj (L : ℕ) :
    DecidableRel (completeBinaryTree L).Adj := fun u v ↦
  decidable_of_iff
    ((if h : u.1.1 < L then v = binaryLeftChild u h ∨ v = binaryRightChild u h else False) ∨
     (if h : v.1.1 < L then u = binaryLeftChild v h ∨ u = binaryRightChild v h else False))
    (by
      rw [completeBinaryTree_def]; refine ⟨?_, ?_⟩
      · rintro (h1 | h2)
        · split_ifs at h1 with hu; exact Or.inl ⟨hu, h1⟩
        · split_ifs at h2 with hv; exact Or.inr ⟨hv, h2⟩
      · rintro (⟨hu, h1⟩ | ⟨hv, h2⟩) <;> [exact Or.inl (by simp [hu, h1]);
          exact Or.inr (by simp [hv, h2])])
/-- Every node `u` (`u.1.1 < L`) is adjacent to its left child. -/
theorem adj_binaryLeftChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (completeBinaryTree L).Adj u (binaryLeftChild u h) := Or.inl ⟨h, Or.inl rfl⟩
/-- Every node `u` (`u.1.1 < L`) is adjacent to its right child. -/
theorem adj_binaryRightChild {L : ℕ} (u : BinaryTreeNode L) (h : u.1.1 < L) :
    (completeBinaryTree L).Adj u (binaryRightChild u h) := Or.inl ⟨h, Or.inr rfl⟩
/-- Every non-root node `u` (`0 < u.1.1`) is adjacent to its parent `binaryParent u h`. -/
theorem adj_binaryParent {L : ℕ} (u : BinaryTreeNode L) (h : 0 < u.1.1) :
    (completeBinaryTree L).Adj (binaryParent u h) u := by
  have hp : (binaryParent u h).1.1 < L := by have := u.1.isLt; rw [binaryParent_level]; omega
  exact (binaryNode_eq_left_or_right_of_parent h).elim (fun hL ↦ Or.inl ⟨hp, Or.inl hL⟩)
    fun hR ↦ Or.inl ⟨hp, Or.inr hR⟩
/-- Characterization of neighbors of `u` in `completeBinaryTree L` as children or parent of `u`. -/
theorem completeBinaryTree_adj_iff_child_or_parent {L : ℕ} {u v : BinaryTreeNode L} :
    (completeBinaryTree L).Adj u v ↔
      (∃ h : u.1.1 < L, v = binaryLeftChild u h ∨ v = binaryRightChild u h) ∨
      (∃ h : 0 < u.1.1, v = binaryParent u h) := by
  rw [completeBinaryTree_def]; refine ⟨?_, ?_⟩
  · rintro (⟨h, h1⟩ | ⟨hv, rfl | rfl⟩)
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨by simp, (binaryParent_binaryLeftChild v hv).symm⟩
    · exact Or.inr ⟨by simp, (binaryParent_binaryRightChild v hv).symm⟩
  · rintro (⟨h, h1⟩ | ⟨h0, rfl⟩)
    · exact Or.inl ⟨h, h1⟩
    · exact (adj_binaryParent u h0).symm
private lemma reachable_binaryRoot {L : ℕ} : ∀ (k : ℕ) (u : BinaryTreeNode L),
    u.1.1 = k → (completeBinaryTree L).Reachable u (binaryRoot L)
  | 0, u, hu => by rw [eq_binaryRoot_iff.mpr hu]
  | k + 1, u, hu => (adj_binaryParent u (by omega)).symm.reachable.trans
      (reachable_binaryRoot k (binaryParent u (by omega)) (by rw [binaryParent_level]; omega))
/-- `completeBinaryTree L` is connected for all `L : ℕ`. -/
theorem connected_completeBinaryTree (L : ℕ) : (completeBinaryTree L).Connected :=
  ⟨fun u v ↦ (reachable_binaryRoot u.1.1 u rfl).trans (reachable_binaryRoot v.1.1 v rfl).symm⟩
/-- Total vertex count `2 ^ (L + 1) - 1` of `BinaryTreeNode L`. -/
theorem card_binaryTreeNode (L : ℕ) : Fintype.card (BinaryTreeNode L) = 2 ^ (L + 1) - 1 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ', pow_succ']; have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by omega); omega
/-- Edge count relation
`(completeBinaryTree L).edgeFinset.card + 1 = Fintype.card (BinaryTreeNode L)`. -/
theorem card_edgeFinset_completeBinaryTree (L : ℕ) :
    (completeBinaryTree L).edgeFinset.card + 1 = Fintype.card (BinaryTreeNode L) := by
  rw [← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ (binaryRoot L))]; congr 1
  refine Eq.symm <| Finset.card_bij
    (fun v hv ↦ s(binaryParent v (by
      have hne := (Finset.mem_erase.mp hv).1
      by_contra hle; exact hne (eq_binaryRoot_iff.mpr (by omega))), v))
    (fun v _ ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact adj_binaryParent v _)
    (fun v₁ hv₁ v₂ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, hvv⟩ | ⟨hp1, hp2⟩
      · exact hvv
      · have hl1 := congrArg (fun z : BinaryTreeNode L ↦ z.1.1) hp1
        have hl2 := congrArg (fun z : BinaryTreeNode L ↦ z.1.1) hp2
        simp only [binaryParent_level] at hl1 hl2
        have hpos : 0 < v₁.1.1 := by
          have hne := (Finset.mem_erase.mp hv₁).1
          by_contra hle; exact hne (eq_binaryRoot_iff.mpr (by omega))
        omega)
    (fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, completeBinaryTree_adj_iff_child_or_parent] at he
      rcases he with ⟨hu, rfl | rfl⟩ | ⟨hu, rfl⟩
      · exact ⟨binaryLeftChild u hu, Finset.mem_erase.mpr
          ⟨binaryTreeNode_level_ne (by simp), Finset.mem_univ _⟩, by simp⟩
      · exact ⟨binaryRightChild u hu, Finset.mem_erase.mpr
          ⟨binaryTreeNode_level_ne (by simp), Finset.mem_univ _⟩, by simp⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨binaryTreeNode_level_ne
          (by rw [binaryRoot_level]; omega), Finset.mem_univ _⟩, Sym2.eq_swap⟩)
/-- `completeBinaryTree L` is a finite tree for every depth `L : ℕ`. -/
theorem isTree_completeBinaryTree (L : ℕ) : (completeBinaryTree L).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  exact ⟨connected_completeBinaryTree L, card_edgeFinset_completeBinaryTree L⟩
/-- Leaf finset of `completeBinaryTree L`, consisting of all nodes at level `Fin.last L`. -/
def binaryLeaves (L : ℕ) : Finset (BinaryTreeNode L) :=
  Finset.univ.filter fun u ↦ u.1 = Fin.last L
/-- Definitional expansion of `binaryLeaves`. -/
theorem binaryLeaves_def (L : ℕ) :
    binaryLeaves L = Finset.univ.filter fun u ↦ u.1 = Fin.last L := rfl
@[simp, grind =] theorem mem_binaryLeaves_iff {L : ℕ} {u : BinaryTreeNode L} :
    u ∈ binaryLeaves L ↔ u.1 = Fin.last L := by simp [binaryLeaves_def]
/-- Characterization of non-membership in `binaryLeaves L` as `u.1.1 < L`. -/
theorem notMem_binaryLeaves_iff {L : ℕ} {u : BinaryTreeNode L} :
    u ∉ binaryLeaves L ↔ u.1.1 < L := by
  rw [mem_binaryLeaves_iff, Fin.ext_iff, Fin.val_last]; have hlt := u.1.isLt; omega
/-- Canonical bijection between `binaryLeaves L` and `Fin (2 ^ L)`. -/
def binaryLeafEquiv (L : ℕ) : binaryLeaves L ≃ Fin (2 ^ L) where
  toFun u := ⟨u.1.2.1, by
    have h : u.1.1.1 = L := by
      have hm := mem_binaryLeaves_iff.mp u.2; rwa [Fin.ext_iff, Fin.val_last] at hm
    simpa [h] using u.1.2.isLt⟩
  invFun k := ⟨⟨Fin.last L, k⟩, mem_binaryLeaves_iff.mpr rfl⟩
  left_inv := fun ⟨⟨⟨l, _⟩, _⟩, hu⟩ ↦ by
    have hlL : l = L := by simpa [mem_binaryLeaves_iff, Fin.ext_iff] using hu
    subst hlL; rfl
  right_inv _ := rfl
@[simp, grind =] theorem binaryLeafEquiv_apply_val {L : ℕ} (u : binaryLeaves L) :
    (binaryLeafEquiv L u).1 = u.1.2.1 := rfl
@[simp, grind =] theorem binaryLeafEquiv_symm_apply {L : ℕ} (k : Fin (2 ^ L)) :
    ((binaryLeafEquiv L).symm k).1 = ⟨Fin.last L, k⟩ := rfl
/-- Number of leaves `(binaryLeaves L).card = 2 ^ L`. -/
theorem card_binaryLeaves (L : ℕ) : (binaryLeaves L).card = 2 ^ L := by
  rw [← Fintype.card_coe (binaryLeaves L)]
  exact (Fintype.card_congr (binaryLeafEquiv L)).trans (Fintype.card_fin _)
/-- Neighbor finset of the root `binaryRoot L` when `1 ≤ L`. -/
theorem neighborFinset_binaryRoot {L : ℕ} (hL : 1 ≤ L) :
    (completeBinaryTree L).neighborFinset (binaryRoot L) =
      {binaryLeftChild (binaryRoot L) hL, binaryRightChild (binaryRoot L) hL} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, completeBinaryTree_adj_iff_child_or_parent]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun hv ↦ Or.inl ⟨hL, hv⟩⟩
  rintro (⟨_, hv⟩ | ⟨h0, _⟩)
  · exact hv
  · simp at h0
/-- For `1 ≤ L`, the root `binaryRoot L` has exact degree `2`. -/
theorem degree_binaryRoot {L : ℕ} (hL : 1 ≤ L) :
    (completeBinaryTree L).degree (binaryRoot L) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_binaryRoot hL]
  exact Finset.card_pair (binaryLeftChild_ne_binaryRightChild _ hL)
/-- For `L = 0`, the unique vertex `binaryRoot 0` has degree `0`. -/
theorem degree_binaryRoot_zero : (completeBinaryTree 0).degree (binaryRoot 0) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext v; rw [SimpleGraph.mem_neighborFinset, completeBinaryTree_adj_iff_child_or_parent]
  simp only [Finset.notMem_empty, iff_false]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h
/-- Neighbor finset of a middle node `q` (`0 < q.1.1` and `q.1.1 < L`). -/
theorem neighborFinset_middle {L : ℕ} {q : BinaryTreeNode L} (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    (completeBinaryTree L).neighborFinset q =
      {binaryParent q h0, binaryLeftChild q hL, binaryRightChild q hL} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, completeBinaryTree_adj_iff_child_or_parent]
  simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨?_, ?_⟩
  · rintro (⟨_, hv⟩ | ⟨_, hv⟩)
    · exact Or.inr hv
    · exact Or.inl hv
  · rintro (hv | hv)
    · exact Or.inr ⟨h0, hv⟩
    · exact Or.inl ⟨hL, hv⟩
/-- Any middle node `q` (`0 < q.1.1` and `q.1.1 < L`) has exact degree `3`. -/
theorem degree_middle {L : ℕ} {q : BinaryTreeNode L} (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    (completeBinaryTree L).degree q = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_middle h0 hL]
  have hp_not : binaryParent q h0 ∉
      ({binaryLeftChild q hL, binaryRightChild q hL} : Finset (BinaryTreeNode L)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h2)
    · exact binaryTreeNode_level_ne (u := binaryParent q h0) (v := binaryLeftChild q hL)
        (by simp) h1
    · exact binaryTreeNode_level_ne (u := binaryParent q h0) (v := binaryRightChild q hL)
        (by simp) h2
  rw [Finset.card_insert_of_notMem hp_not,
    Finset.card_pair (binaryLeftChild_ne_binaryRightChild q hL)]
/-- Neighbor finset of a leaf node `q ∈ binaryLeaves L` when `1 ≤ L`. -/
theorem neighborFinset_leaf {L : ℕ} {q : BinaryTreeNode L} (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    have h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    (completeBinaryTree L).neighborFinset q = {binaryParent q h0} := by
  intro h0; ext v
  rw [SimpleGraph.mem_neighborFinset, completeBinaryTree_adj_iff_child_or_parent,
    Finset.mem_singleton]
  refine ⟨?_, fun hv ↦ Or.inr ⟨h0, hv⟩⟩; rintro (⟨hlt, _⟩ | ⟨_, hv⟩)
  · have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  · exact hv
/-- For `1 ≤ L`, every leaf node `q ∈ binaryLeaves L` has exact degree `1`. -/
theorem degree_leaf {L : ℕ} {q : BinaryTreeNode L} (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    (completeBinaryTree L).degree q = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_leaf hL hq, Finset.card_singleton]
/-- For `1 ≤ L`, `binaryLeaves L` coincides with `(completeBinaryTree L).leaves`. -/
theorem binaryLeaves_eq_leaves {L : ℕ} (hL : 1 ≤ L) :
    binaryLeaves L = (completeBinaryTree L).leaves := by
  ext q; rw [SimpleGraph.mem_leaves_iff]; refine ⟨degree_leaf hL, fun hdeg ↦ ?_⟩
  by_contra hnot; have hqL : q.1.1 < L := notMem_binaryLeaves_iff.mp hnot
  rcases Nat.eq_zero_or_pos q.1.1 with h0 | h0
  · rw [eq_binaryRoot_iff.mpr h0, degree_binaryRoot hL] at hdeg; omega
  · rw [degree_middle h0 hqL] at hdeg; omega
end CompleteBinaryTree

/-! ### 2. Dyadic Variable Partitions and Branch-to-Dyadic Bridge -/

section DyadicPartitions
/-- Dyadic variable block `I^{(l)}_k` at level `l : Fin (L + 1)` and position `k : Fin (2 ^ l.1)`.
-/
def dyadicBlock (L : ℕ) (l : Fin (L + 1)) (k : Fin (2 ^ l.1)) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun i ↦ i.1 / 2 ^ (L - l.1) = k.1
/-- Definitional expansion of `dyadicBlock`. -/
theorem dyadicBlock_def (L : ℕ) (l : Fin (L + 1)) (k : Fin (2 ^ l.1)) :
    dyadicBlock L l k = Finset.univ.filter fun i ↦ i.1 / 2 ^ (L - l.1) = k.1 := rfl
@[simp, grind =] theorem mem_dyadicBlock_iff {L : ℕ} {l : Fin (L + 1)} {k : Fin (2 ^ l.1)}
    {i : Fin (2 ^ L)} : i ∈ dyadicBlock L l k ↔ i.1 / 2 ^ (L - l.1) = k.1 := by
  simp [dyadicBlock_def]
/-- Half-open interval characterization `2 ^ (L - l) * k ≤ i < 2 ^ (L - l) * (k + 1)` for
`dyadicBlock L l k`. -/
theorem mem_dyadicBlock_iff_bounds {L : ℕ} {l : Fin (L + 1)} {k : Fin (2 ^ l.1)}
    {i : Fin (2 ^ L)} :
    i ∈ dyadicBlock L l k ↔ 2 ^ (L - l.1) * k.1 ≤ i.1 ∧ i.1 < 2 ^ (L - l.1) * (k.1 + 1) := by
  rw [mem_dyadicBlock_iff]; have hpos : 0 < 2 ^ (L - l.1) := Nat.two_pow_pos _
  refine ⟨fun h ↦ ?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · have hdiv := Nat.div_add_mod i.1 (2 ^ (L - l.1))
    have hmod := Nat.mod_lt i.1 hpos; rw [h] at hdiv; rw [mul_add, mul_one]; omega
  · rw [mul_add, mul_one] at hlt; exact Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm])
/-- At level `0`, `dyadicBlock L 0 0` covers all variables `Finset.univ`. -/
theorem dyadicBlock_zero (L : ℕ) : dyadicBlock L 0 0 = Finset.univ := by
  ext i; simp only [mem_dyadicBlock_iff, Fin.val_zero, tsub_zero, Finset.mem_univ, iff_true]
  exact Nat.div_eq_of_lt i.isLt
/-- At leaf level `Fin.last L`, `dyadicBlock L (Fin.last L) k` is the singleton `{k}`. -/
theorem dyadicBlock_last (L : ℕ) (k : Fin (2 ^ L)) : dyadicBlock L (Fin.last L) k = {k} := by
  ext i; simp [Fin.ext_iff]
/-- Blocks at any fixed level `l` are pairwise disjoint and cover `Finset.univ`. -/
theorem dyadicBlock_partition (L : ℕ) (l : Fin (L + 1)) :
    (Set.univ : Set (Fin (2 ^ l.1))).PairwiseDisjoint (dyadicBlock L l) ∧
      Finset.univ.biUnion (fun k : Fin (2 ^ l.1) ↦ dyadicBlock L l k) = Finset.univ := by
  refine ⟨fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_, ?_⟩
  · rw [mem_dyadicBlock_iff] at hi₁ hi₂; exact hne (Fin.ext (hi₁.symm.trans hi₂))
  · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_dyadicBlock_iff, iff_true]
    have hpow : 2 ^ L = 2 ^ (L - l.1) * 2 ^ l.1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp l.isLt)]
    exact ⟨⟨i.1 / 2 ^ (L - l.1), Nat.div_lt_of_lt_mul (hpow ▸ i.isLt)⟩, rfl⟩
/-- Splitting a dyadic block at level `l < L` into its left and right child blocks at `l + 1`. -/
theorem dyadicBlock_split {L : ℕ} (l : Fin (L + 1)) (hl : l.1 < L) (k : Fin (2 ^ l.1)) :
    let l' : Fin (L + 1) := ⟨l.1 + 1, by omega⟩
    let kL : Fin (2 ^ l'.1) := ⟨2 * k.1, by rw [pow_succ']; have := k.isLt; omega⟩
    let kR : Fin (2 ^ l'.1) := ⟨2 * k.1 + 1, by rw [pow_succ']; have := k.isLt; omega⟩
    dyadicBlock L l k = dyadicBlock L l' kL ∪ dyadicBlock L l' kR := by
  intro l' kL kR; ext i; simp only [mem_dyadicBlock_iff, Finset.mem_union]
  have hpow : 2 ^ (L - l.1) = 2 ^ (L - (l.1 + 1)) * 2 := by
    rw [← pow_succ, show L - (l.1 + 1) + 1 = L - l.1 by omega]
  have hdiv : i.1 / 2 ^ (L - l.1) = (i.1 / 2 ^ (L - (l.1 + 1))) / 2 := by
    rw [hpow, Nat.div_div_eq_div_mul]
  change i.1 / 2 ^ (L - l.1) = k.1 ↔
    i.1 / 2 ^ (L - (l.1 + 1)) = 2 * k.1 ∨ i.1 / 2 ^ (L - (l.1 + 1)) = 2 * k.1 + 1
  rw [hdiv]; omega
/-- The two child dyadic blocks in `dyadicBlock_split` are disjoint. -/
theorem dyadicBlock_split_disjoint {L : ℕ} (l : Fin (L + 1)) (hl : l.1 < L) (k : Fin (2 ^ l.1)) :
    let l' : Fin (L + 1) := ⟨l.1 + 1, by omega⟩
    let kL : Fin (2 ^ l'.1) := ⟨2 * k.1, by rw [pow_succ']; have := k.isLt; omega⟩
    let kR : Fin (2 ^ l'.1) := ⟨2 * k.1 + 1, by rw [pow_succ']; have := k.isLt; omega⟩
    Disjoint (dyadicBlock L l' kL) (dyadicBlock L l' kR) := by
  intro l' kL kR; rw [Finset.disjoint_left]; intro i h1 h2
  rw [mem_dyadicBlock_iff] at h1 h2; dsimp only [kL, kR] at h1 h2; omega
private lemma step_splitSide {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {a b x y : V}
    (hab : T.Adj a b) (hx : x ∈ hT.splitSide a b) (hxy : T.Adj x y) (hyb : y ≠ b) :
    y ∈ hT.splitSide a b := by
  by_contra hnot
  have hy_swap : y ∈ hT.splitSide b a := by rwa [← hT.compl_splitSide hab]
  exact hyb (hT.eq_endpoints_of_adj_of_mem_splitSide hab hxy hx hy_swap).2
private lemma binaryRoot_mem_splitSide_parent_aux {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    ∀ k : ℕ, ∀ z : BinaryTreeNode L,
      z ∈ (isTree_completeBinaryTree L).splitSide (binaryParent q hq) q →
      z.1.1 ≤ (binaryParent q hq).1.1 → z.1.1 = k →
      binaryRoot L ∈ (isTree_completeBinaryTree L).splitSide (binaryParent q hq) q
  | 0, z, hz, _, hzk => by rwa [eq_binaryRoot_iff.mpr hzk] at hz
  | k + 1, z, hz, hle, hzk => by
    have h0 : 0 < z.1.1 := by omega
    rw [binaryParent_level] at hle
    exact binaryRoot_mem_splitSide_parent_aux hq k (binaryParent z h0)
      (step_splitSide (isTree_completeBinaryTree L) (adj_binaryParent q hq) hz
        (adj_binaryParent z h0).symm (binaryTreeNode_level_ne (by rw [binaryParent_level]; omega)))
      (by rw [binaryParent_level, binaryParent_level]; omega) (by rw [binaryParent_level]; omega)
private lemma div_pow_parent {L : ℕ} {q w : BinaryTreeNode L} (hw : 0 < w.1.1)
    (hle : q.1.1 ≤ (binaryParent w hw).1.1) :
    (binaryParent w hw).2.1 / 2 ^ ((binaryParent w hw).1.1 - q.1.1) =
      w.2.1 / 2 ^ (w.1.1 - q.1.1) := by
  simp only [binaryParent_level, binaryParent_idx] at hle ⊢
  rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ,
    show w.1.1 - 1 - q.1.1 + 1 = w.1.1 - q.1.1 by omega]
private lemma mem_splitSide_of_desc {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    ∀ d : ℕ, ∀ w : BinaryTreeNode L,
      q.1.1 ≤ w.1.1 → w.2.1 / 2 ^ (w.1.1 - q.1.1) = q.2.1 → w.1.1 - q.1.1 = d →
      w ∈ (isTree_completeBinaryTree L).splitSide q (binaryParent q hq)
  | 0, w, hle, hdiv, hd => by
    have heq : w = q :=
      binaryTreeNode_ext (by omega) (by simpa [show w.1.1 - q.1.1 = 0 by omega] using hdiv)
    rw [heq]; exact (isTree_completeBinaryTree L).self_mem_splitSide q (binaryParent q hq)
  | d + 1, w, _, hdiv, hd => by
    have hw0 : 0 < w.1.1 := by omega
    have hple : q.1.1 ≤ (binaryParent w hw0).1.1 := by rw [binaryParent_level]; omega
    exact step_splitSide (isTree_completeBinaryTree L) (adj_binaryParent q hq).symm
      (mem_splitSide_of_desc hq d (binaryParent w hw0) hple ((div_pow_parent hw0 hple).trans hdiv)
        (by rw [binaryParent_level]; omega))
      (adj_binaryParent w hw0) (binaryTreeNode_level_ne (by rw [binaryParent_level]; omega))
private lemma mem_parent_splitSide_of_not_desc {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    ∀ k : ℕ, ∀ w : BinaryTreeNode L,
      ¬ (q.1.1 ≤ w.1.1 ∧ w.2.1 / 2 ^ (w.1.1 - q.1.1) = q.2.1) → w.1.1 = k →
      w ∈ (isTree_completeBinaryTree L).splitSide (binaryParent q hq) q
  | 0, w, _, hw0 => by
    rw [eq_binaryRoot_iff.mpr hw0]
    exact binaryRoot_mem_splitSide_parent_aux hq (binaryParent q hq).1.1 (binaryParent q hq)
      ((isTree_completeBinaryTree L).self_mem_splitSide _ _) le_rfl rfl
  | k + 1, w, hnot, hwk => by
    have hw0 : 0 < w.1.1 := by omega
    have hpnot : ¬ (q.1.1 ≤ (binaryParent w hw0).1.1 ∧
        (binaryParent w hw0).2.1 / 2 ^ ((binaryParent w hw0).1.1 - q.1.1) = q.2.1) := by
      rintro ⟨hple, hpdiv⟩; have hple' : q.1.1 ≤ w.1.1 - 1 := by rwa [binaryParent_level] at hple
      exact hnot ⟨by omega, (div_pow_parent hw0 hple).symm.trans hpdiv⟩
    exact step_splitSide (isTree_completeBinaryTree L) (adj_binaryParent q hq)
      (mem_parent_splitSide_of_not_desc hq k (binaryParent w hw0) hpnot
        (by rw [binaryParent_level]; omega))
      (adj_binaryParent w hw0) (fun heq ↦ hnot ⟨by rw [heq], by rw [heq]; simp⟩)
/-- Exact characterization of the `q`-side of `s(binaryParent q hq, q)` in `completeBinaryTree L`:
`w` lies on the `q`-side iff `w` is a descendant of `q`. -/
theorem mem_splitSide_parent_iff {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1)
    {w : BinaryTreeNode L} :
    w ∈ (isTree_completeBinaryTree L).splitSide q (binaryParent q hq) ↔
      q.1.1 ≤ w.1.1 ∧ w.2.1 / 2 ^ (w.1.1 - q.1.1) = q.2.1 := by
  refine ⟨fun hw ↦ ?_, fun ⟨hle, hdiv⟩ ↦ mem_splitSide_of_desc hq (w.1.1 - q.1.1) w hle hdiv rfl⟩
  by_contra hnot
  exact Set.disjoint_left.mp
    ((isTree_completeBinaryTree L).disjoint_splitSide (adj_binaryParent q hq).symm)
    hw (mem_parent_splitSide_of_not_desc hq w.1.1 w hnot rfl)
/-- On `binaryLeaves L`, belonging to `splitSide q (binaryParent q hq)` is equivalent to mapping
into `dyadicBlock L q.1 q.2` under `binaryLeafEquiv L`. -/
theorem mem_splitSide_parent_leaf_iff {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1)
    (w : binaryLeaves L) :
    w.1 ∈ (isTree_completeBinaryTree L).splitSide q (binaryParent q hq) ↔
      binaryLeafEquiv L w ∈ dyadicBlock L q.1 q.2 := by
  rw [mem_splitSide_parent_iff hq, mem_dyadicBlock_iff, binaryLeafEquiv_apply_val]
  have hwL : w.1.1.1 = L := by
    have hm := mem_binaryLeaves_iff.mp w.2; rwa [Fin.ext_iff, Fin.val_last] at hm
  have hqL : q.1.1 ≤ L := Nat.lt_succ_iff.mp q.1.isLt
  simp [hwL, hqL]
/-- On `binaryLeaves L`, belonging to `splitSide (binaryParent q hq) q` is equivalent to mapping
into `Finset.univ \ dyadicBlock L q.1 q.2` under `binaryLeafEquiv L`. -/
theorem mem_parent_splitSide_leaf_iff {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1)
    (w : binaryLeaves L) :
    w.1 ∈ (isTree_completeBinaryTree L).splitSide (binaryParent q hq) q ↔
      binaryLeafEquiv L w ∈ Finset.univ \ dyadicBlock L q.1 q.2 := by
  rw [← (isTree_completeBinaryTree L).compl_splitSide (adj_binaryParent q hq).symm,
    Set.mem_compl_iff, mem_splitSide_parent_leaf_iff hq w]; simp
/-- **Branch-to-Dyadic Bridge (subtree side)**: leaves on `q`'s side of `s(binaryParent q hq, q)`
transport under `binaryLeafEquiv L` to `dyadicBlock L q.1 q.2`. -/
theorem image_binaryLeafEquiv_splitSide_parent {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    (Finset.univ.filter fun w : binaryLeaves L ↦
        w.1 ∈ (completeBinaryTree L).edgeSide q (binaryParent q hq)).image
      (binaryLeafEquiv L) = dyadicBlock L q.1 q.2 := by
  ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
      (adj_binaryParent q hq).symm]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact (mem_splitSide_parent_leaf_iff hq w).mp hw,
    fun hi ↦ ⟨(binaryLeafEquiv L).symm i, by
      rw [mem_splitSide_parent_leaf_iff hq, (binaryLeafEquiv L).apply_symm_apply i]; exact hi,
      (binaryLeafEquiv L).apply_symm_apply i⟩⟩
/-- **Branch-to-Dyadic Bridge (parent side)**: leaves on the parent side of
`s(binaryParent q hq, q)` transport under `binaryLeafEquiv L` to
`Finset.univ \ dyadicBlock L q.1 q.2`. -/
theorem image_binaryLeafEquiv_parent_splitSide {L : ℕ} {q : BinaryTreeNode L} (hq : 0 < q.1.1) :
    (Finset.univ.filter fun w : binaryLeaves L ↦
        w.1 ∈ (completeBinaryTree L).edgeSide (binaryParent q hq) q).image
      (binaryLeafEquiv L) = Finset.univ \ dyadicBlock L q.1 q.2 := by
  ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
      (adj_binaryParent q hq)]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact (mem_parent_splitSide_leaf_iff hq w).mp hw,
    fun hi ↦ ⟨(binaryLeafEquiv L).symm i, by
      rw [mem_parent_splitSide_leaf_iff hq, (binaryLeafEquiv L).apply_symm_apply i]; exact hi,
      (binaryLeafEquiv L).apply_symm_apply i⟩⟩
/-- **Middle-Node Branch-to-Dyadic Bridge**: at a middle node `q` (`0 < q.1.1` and `q.1.1 < L`),
the external leaf sets on the left child `a`, right child `b`, and parent `f` sides map under
`binaryLeafEquiv L` to `dyadicBlock L a.1 a.2`, `dyadicBlock L b.1 b.2`, and
`Finset.univ \ dyadicBlock L q.1 q.2`. -/
theorem middle_branch_dyadic_bridge {L : ℕ} {q : BinaryTreeNode L} (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) :
    let a := binaryLeftChild q hL; let b := binaryRightChild q hL; let f := binaryParent q h0
    (Finset.univ.filter fun w : binaryLeaves L ↦
        w.1 ∈ (completeBinaryTree L).edgeSide a q).image (binaryLeafEquiv L) =
      dyadicBlock L a.1 a.2 ∧
    (Finset.univ.filter fun w : binaryLeaves L ↦
        w.1 ∈ (completeBinaryTree L).edgeSide b q).image (binaryLeafEquiv L) =
      dyadicBlock L b.1 b.2 ∧
    (Finset.univ.filter fun w : binaryLeaves L ↦
        w.1 ∈ (completeBinaryTree L).edgeSide f q).image (binaryLeafEquiv L) =
      Finset.univ \ dyadicBlock L q.1 q.2 := by
  intro a b f
  have h1 := image_binaryLeafEquiv_splitSide_parent (L := L) (q := a) (by simp [a])
  have h2 := image_binaryLeafEquiv_splitSide_parent (L := L) (q := b) (by simp [b])
  rw [binaryParent_binaryLeftChild q hL] at h1; rw [binaryParent_binaryRightChild q hL] at h2
  exact ⟨h1, h2, image_binaryLeafEquiv_parent_splitSide h0⟩

end DyadicPartitions

end Papers.arxiv_2606_23949
