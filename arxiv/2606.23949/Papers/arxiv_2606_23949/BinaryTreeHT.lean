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

public import Papers.arxiv_2606_23949.BinaryTreeStructure
public import Papers.arxiv_2606_23949.NonnegTensorTrain

/-!
# Hierarchical Tucker Ansatz on Complete Binary Trees

Formalization of the hierarchical Tucker (HT) ansatz on `completeBinaryTree L`, unfolding and
middle/root/leaf node factorizations, and storage consistency with `nhtBinaryStorage` from
Section 2 (`sec:alg`, `sec: HT`) of Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference
and density estimation with non-negative tensor of hierarchical tucker format*
(`arXiv:2606.23949v1`, `main.tex`).

## Main declarations

* **Complete binary HT ansatz (`Papers.arxiv_2606_23949`)**: `CompleteBinaryHT`, `parentEdge`,
  `parentEdge_def`, `leftChildEdge`, `leftChildEdge_def`, `rightChildEdge`, `rightChildEdge_def`,
  `CompleteBinaryHT.evalTensor`, `CompleteBinaryHT.subtreeEval`, `CompleteBinaryHT.parentSideEval`,
  `CompleteBinaryHT.middleBond`, `CompleteBinaryHT.middleBond_def`,
  `CompleteBinaryHT.middleBond_of_left`, `CompleteBinaryHT.middleBond_of_right`,
  `CompleteBinaryHT.middleBond_of_parent`, `CompleteBinaryHT.middleCore`,
  `CompleteBinaryHT.leafCore`, `CompleteBinaryHT.rootBond`, `CompleteBinaryHT.rootBond_def`,
  `CompleteBinaryHT.rootBond_of_left`, `CompleteBinaryHT.rootBond_of_right`,
  `CompleteBinaryHT.rootCore`, `CompleteBinaryHT.leftIncEdge`, `CompleteBinaryHT.rightIncEdge`,
  `CompleteBinaryHT.parentIncEdge`, `CompleteBinaryHT.otherVertex_leftIncEdge`,
  `CompleteBinaryHT.otherVertex_rightIncEdge`, `CompleteBinaryHT.otherVertex_parentIncEdge`,
  `CompleteBinaryHT.middleIncEquiv`, `CompleteBinaryHT.rootIncEquiv`,
  `CompleteBinaryHT.leafIncEquiv`, `CompleteBinaryHT.middleBondEquiv`,
  `CompleteBinaryHT.middleBondEquiv_apply`, `CompleteBinaryHT.rootBondEquiv`,
  `CompleteBinaryHT.rootBondEquiv_apply`, `CompleteBinaryHT.leafBondEquiv`,
  `CompleteBinaryHT.leafBondEquiv_apply`, `CompleteBinaryHT.unfolding_factorization`,
  `CompleteBinaryHT.subtreeEval_middle`, `CompleteBinaryHT.subtreeEval_leaf`,
  `CompleteBinaryHT.middle_node_factorization`, `CompleteBinaryHT.root_node_factorization`,
  `CompleteBinaryHT.evalTensor_nonneg`, `CompleteBinaryHT.evalTensor_pos`,
  `storageCount_completeBinaryHT`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* `\label{sec: HT}`, `\label{eqn: htn forward map}` (lines 162–178):
  `CompleteBinaryHT`, `CompleteBinaryHT.unfolding_factorization`,
  `CompleteBinaryHT.middle_node_factorization`, `CompleteBinaryHT.root_node_factorization`,
  `storageCount_completeBinaryHT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23949

/-! ### 1. Hierarchical Tucker Ansatz on `completeBinaryTree L` -/

section HierarchicalTucker
private lemma binaryTreeNode_level_ne {L : ℕ} {u v : BinaryTreeNode L} (h : u.1.1 ≠ v.1.1) :
    u ≠ v := fun heq ↦ h (congrArg (fun z : BinaryTreeNode L ↦ z.1.1) heq)
/-- Hierarchical Tucker tensor network on `completeBinaryTree L` with leaf mode size `n`,
edge bond ranks `rank`, and scalars `R`. -/
abbrev CompleteBinaryHT (L n : ℕ) (rank : (completeBinaryTree L).edgeSet → ℕ) (R : Type*) :
    Type _ :=
  TreeTensorNetwork.TreeTensor (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank R
/-- The parent edge `s(binaryParent q hq, q)` of a non-root node `q` (`0 < q.1.1`). -/
def parentEdge {L : ℕ} (q : BinaryTreeNode L) (hq : 0 < q.1.1) : (completeBinaryTree L).edgeSet :=
  ⟨s(binaryParent q hq, q), adj_binaryParent q hq⟩
/-- Definitional expansion of `parentEdge`. -/
theorem parentEdge_def {L : ℕ} (q : BinaryTreeNode L) (hq : 0 < q.1.1) :
    parentEdge q hq = ⟨s(binaryParent q hq, q), adj_binaryParent q hq⟩ := rfl
@[simp, grind =] theorem parentEdge_val {L : ℕ} (q : BinaryTreeNode L) (hq : 0 < q.1.1) :
    (parentEdge q hq).1 = s(binaryParent q hq, q) := rfl
/-- The left-child edge of node `q` (`q.1.1 < L`). -/
def leftChildEdge {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (completeBinaryTree L).edgeSet := parentEdge (binaryLeftChild q hL) (by simp)
/-- Definitional expansion of `leftChildEdge`. -/
theorem leftChildEdge_def {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    leftChildEdge q hL = parentEdge (binaryLeftChild q hL) (by simp) := rfl
@[simp, grind =] theorem leftChildEdge_val {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (leftChildEdge q hL).1 = s(q, binaryLeftChild q hL) := by simp [leftChildEdge_def]
@[simp] theorem parentEdge_binaryLeftChild {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L)
    (h0 : 0 < (binaryLeftChild q hL).1.1) :
    parentEdge (binaryLeftChild q hL) h0 = leftChildEdge q hL := rfl
/-- The right-child edge of node `q` (`q.1.1 < L`). -/
def rightChildEdge {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (completeBinaryTree L).edgeSet := parentEdge (binaryRightChild q hL) (by simp)
/-- Definitional expansion of `rightChildEdge`. -/
theorem rightChildEdge_def {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    rightChildEdge q hL = parentEdge (binaryRightChild q hL) (by simp) := rfl
@[simp, grind =] theorem rightChildEdge_val {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (rightChildEdge q hL).1 = s(q, binaryRightChild q hL) := by simp [rightChildEdge_def]
@[simp] theorem parentEdge_binaryRightChild {L : ℕ} (q : BinaryTreeNode L) (hL : q.1.1 < L)
    (h0 : 0 < (binaryRightChild q hL).1.1) :
    parentEdge (binaryRightChild q hL) h0 = rightChildEdge q hL := rfl

namespace CompleteBinaryHT

section EvalAndSlices
variable {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ} {R : Type*}
/-- Evaluate a `CompleteBinaryHT` tensor network on `i : Fin (2 ^ L) → Fin n`. -/
def evalTensor [CommSemiring R] (C : CompleteBinaryHT L n rank R) (i : Fin (2 ^ L) → Fin n) : R :=
  C.eval (fun q ↦ i (binaryLeafEquiv L q))
/-- Definitional expansion of `CompleteBinaryHT.evalTensor`. -/
theorem evalTensor_def [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (i : Fin (2 ^ L) → Fin n) : C.evalTensor i = C.eval (fun q ↦ i (binaryLeafEquiv L q)) := rfl
@[simp, grind =] theorem evalTensor_apply [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (i : Fin (2 ^ L) → Fin n) : C.evalTensor i = C.eval (fun q ↦ i (binaryLeafEquiv L q)) := rfl
/-- Subtree branch contraction `C_q(i_q, γ)` on the `q`-side of `parentEdge q hq`. -/
noncomputable def subtreeEval [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (hq : 0 < q.1.1) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q hq))) : R :=
  TreeTensorNetwork.TreeTensor.subtreeEval C q (binaryParent q hq)
    (adj_binaryParent q hq).symm
    (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ)
    (TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
      (Vext := binaryLeaves L) q (binaryParent q hq) (fun w ↦ i (binaryLeafEquiv L w)))
/-- Definitional expansion of `CompleteBinaryHT.subtreeEval`. -/
theorem subtreeEval_def [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (hq : 0 < q.1.1) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q hq))) :
    C.subtreeEval q hq i γ =
      TreeTensorNetwork.TreeTensor.subtreeEval C q (binaryParent q hq)
        (adj_binaryParent q hq).symm
        (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ)
        (TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
          (Vext := binaryLeaves L) q (binaryParent q hq) (fun w ↦ i (binaryLeafEquiv L w))) :=
  rfl
/-- Locality of `C.subtreeEval q hq i γ` to `dyadicBlock L q.1 q.2`. -/
theorem subtreeEval_eq_of_eqOn [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    {q : BinaryTreeNode L} (hq : 0 < q.1.1) {i₁ i₂ : Fin (2 ^ L) → Fin n}
    (hi : ∀ j ∈ dyadicBlock L q.1 q.2, i₁ j = i₂ j) (γ : Fin (rank (parentEdge q hq))) :
    C.subtreeEval q hq i₁ γ = C.subtreeEval q hq i₂ γ := by
  refine congrArg
    (TreeTensorNetwork.TreeTensor.subtreeEval C q (binaryParent q hq)
      (adj_binaryParent q hq).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ))
    (funext fun w ↦ hi _ ((mem_splitSide_parent_leaf_iff hq w.1).mp ?_))
  exact (TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
    (adj_binaryParent q hq).symm).mp w.2
/-- Complement contraction `C_f(γ, i_f)` on the `binaryParent q hq` side of `parentEdge q hq`. -/
noncomputable def parentSideEval [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (hq : 0 < q.1.1) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q hq))) : R :=
  TreeTensorNetwork.TreeTensor.subtreeEval C (binaryParent q hq) q
    (adj_binaryParent q hq) γ
    (TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
      (Vext := binaryLeaves L) (binaryParent q hq) q (fun w ↦ i (binaryLeafEquiv L w)))
/-- Definitional expansion of `CompleteBinaryHT.parentSideEval`. -/
theorem parentSideEval_def [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (hq : 0 < q.1.1) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q hq))) :
    C.parentSideEval q hq i γ =
      TreeTensorNetwork.TreeTensor.subtreeEval C (binaryParent q hq) q
        (adj_binaryParent q hq) γ
        (TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
          (Vext := binaryLeaves L) (binaryParent q hq) q (fun w ↦ i (binaryLeafEquiv L w))) :=
  rfl
/-- Locality of `C.parentSideEval q hq i γ` to `Finset.univ \ dyadicBlock L q.1 q.2`. -/
theorem parentSideEval_eq_of_eqOn [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    {q : BinaryTreeNode L} (hq : 0 < q.1.1) {i₁ i₂ : Fin (2 ^ L) → Fin n}
    (hi : ∀ j ∈ Finset.univ \ dyadicBlock L q.1 q.2, i₁ j = i₂ j)
    (γ : Fin (rank (parentEdge q hq))) :
    C.parentSideEval q hq i₁ γ = C.parentSideEval q hq i₂ γ := by
  refine congrArg
    (TreeTensorNetwork.TreeTensor.subtreeEval C (binaryParent q hq) q (adj_binaryParent q hq) γ)
    (funext fun w ↦ hi _ ((mem_parent_splitSide_leaf_iff hq w.1).mp ?_))
  exact (TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
    (adj_binaryParent q hq)).mp w.2
private lemma mem_neighbor_middle_cases {q : BinaryTreeNode L} (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (w : (completeBinaryTree L).neighborSet q) :
    w.1 = binaryLeftChild q hL ∨ w.1 = binaryRightChild q hL ∨ w.1 = binaryParent q h0 := by
  have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q w.1).mpr w.2
  rw [neighborFinset_middle h0 hL] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  tauto
/-- Assemble the incident bond assignment at middle node `q` from child bonds `α, β` and parent
bond `γ`. -/
def middleBond (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) (e : (completeBinaryTree L).incidenceSet q) :
    Fin (rank ⟨e.1, e.2.1⟩) :=
  let he : e.1 = s(q, (TreeTensorNetwork.otherVertex q e).1) :=
    (TreeTensorNetwork.incidentEdge_otherVertex q e).symm
  if ha : (TreeTensorNetwork.otherVertex q e).1 = binaryLeftChild q hL then
    Fin.cast (congrArg rank (Subtype.ext (by rw [he, ha, leftChildEdge_val])).symm) α
  else if hb : (TreeTensorNetwork.otherVertex q e).1 = binaryRightChild q hL then
    Fin.cast (congrArg rank (Subtype.ext (by rw [he, hb, rightChildEdge_val])).symm) β
  else
    Fin.cast (congrArg rank (Subtype.ext (by
      rcases mem_neighbor_middle_cases h0 hL (TreeTensorNetwork.otherVertex q e) with ha' | hb' | hf
      · exact (ha ha').elim
      · exact (hb hb').elim
      · rw [he, hf, parentEdge_val, Sym2.eq_swap])).symm) γ
/-- Definitional expansion of `CompleteBinaryHT.middleBond`. -/
theorem middleBond_def (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) (e : (completeBinaryTree L).incidenceSet q) :
    middleBond q h0 hL α β γ e =
      let he : e.1 = s(q, (TreeTensorNetwork.otherVertex q e).1) :=
        (TreeTensorNetwork.incidentEdge_otherVertex q e).symm
      if ha : (TreeTensorNetwork.otherVertex q e).1 = binaryLeftChild q hL then
        Fin.cast (congrArg rank (Subtype.ext (by rw [he, ha, leftChildEdge_val])).symm) α
      else if hb : (TreeTensorNetwork.otherVertex q e).1 = binaryRightChild q hL then
        Fin.cast (congrArg rank (Subtype.ext (by rw [he, hb, rightChildEdge_val])).symm) β
      else
        Fin.cast (congrArg rank (Subtype.ext (by
          rcases mem_neighbor_middle_cases h0 hL (TreeTensorNetwork.otherVertex q e) with
            ha' | hb' | hf
          · exact (ha ha').elim
          · exact (hb hb').elim
          · rw [he, hf, parentEdge_val, Sym2.eq_swap])).symm) γ := rfl
/-- At the left-child incident edge, `middleBond` reduces to `α` (up to `Fin.cast`). -/
@[simp, grind =] theorem middleBond_of_left {q : BinaryTreeNode L} (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) {e : (completeBinaryTree L).incidenceSet q}
    (ha : (TreeTensorNetwork.otherVertex q e).1 = binaryLeftChild q hL) :
    middleBond q h0 hL α β γ e =
      Fin.cast (congrArg rank (Subtype.ext (by
        rw [← TreeTensorNetwork.incidentEdge_otherVertex q e,
          TreeTensorNetwork.incidentEdge_val, ha, leftChildEdge_val])).symm) α := by
  rw [middleBond_def]; simp [ha]
/-- At the right-child incident edge, `middleBond` reduces to `β` (up to `Fin.cast`). -/
@[simp, grind =] theorem middleBond_of_right {q : BinaryTreeNode L} (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) {e : (completeBinaryTree L).incidenceSet q}
    (hb : (TreeTensorNetwork.otherVertex q e).1 = binaryRightChild q hL) :
    middleBond q h0 hL α β γ e =
      Fin.cast (congrArg rank (Subtype.ext (by
        rw [← TreeTensorNetwork.incidentEdge_otherVertex q e,
          TreeTensorNetwork.incidentEdge_val, hb, rightChildEdge_val])).symm) β := by
  rw [middleBond_def]; simp [hb, (binaryLeftChild_ne_binaryRightChild q hL).symm]
/-- At the parent incident edge, `middleBond` reduces to `γ` (up to `Fin.cast`). -/
@[simp, grind =] theorem middleBond_of_parent {q : BinaryTreeNode L} (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) {e : (completeBinaryTree L).incidenceSet q}
    (hf : (TreeTensorNetwork.otherVertex q e).1 = binaryParent q h0) :
    middleBond q h0 hL α β γ e =
      Fin.cast (congrArg rank (Subtype.ext (by
        rw [← TreeTensorNetwork.incidentEdge_otherVertex q e,
          TreeTensorNetwork.incidentEdge_val, hf, parentEdge_val, Sym2.eq_swap])).symm) γ := by
  have hna : binaryParent q h0 ≠ binaryLeftChild q hL := binaryTreeNode_level_ne (by simp)
  have hnb : binaryParent q h0 ≠ binaryRightChild q hL := binaryTreeNode_level_ne (by simp)
  rw [middleBond_def]; simp [hf, hna, hnb]
/-- Middle-node 3-way core `F_q(α, β, γ)` at `q` (`0 < q.1.1` and `q.1.1 < L`). -/
def middleCore (C : CompleteBinaryHT L n rank R) (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) (α : Fin (rank (leftChildEdge q hL)))
    (β : Fin (rank (rightChildEdge q hL))) (γ : Fin (rank (parentEdge q h0))) : R :=
  C.intSlice q (fun hmem ↦ (notMem_binaryLeaves_iff.mpr hL) hmem) (middleBond q h0 hL α β γ)
/-- Definitional expansion of `CompleteBinaryHT.middleCore`. -/
theorem middleCore_def (C : CompleteBinaryHT L n rank R) (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) (α : Fin (rank (leftChildEdge q hL)))
    (β : Fin (rank (rightChildEdge q hL))) (γ : Fin (rank (parentEdge q h0))) :
    C.middleCore q h0 hL α β γ = C.intSlice q (fun hmem ↦ (notMem_binaryLeaves_iff.mpr hL) hmem)
      (middleBond q h0 hL α β γ) := rfl
/-- Leaf-node core `F_q(s, γ)` at a leaf `q ∈ binaryLeaves L` when `1 ≤ L`. -/
def leafCore (C : CompleteBinaryHT L n rank R) (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L) (s : Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) : R :=
  C.extSlice q hq s fun e ↦ Fin.cast (congrArg rank (Subtype.ext (by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    rw [parentEdge_val, Sym2.eq_swap, ← hw, ← TreeTensorNetwork.incidentEdge_val,
      TreeTensorNetwork.incidentEdge_otherVertex])).symm) γ
/-- Definitional expansion of `CompleteBinaryHT.leafCore`. -/
theorem leafCore_def (C : CompleteBinaryHT L n rank R) (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L) (s : Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) :
    C.leafCore q hL hq s γ = C.extSlice q hq s fun e ↦ Fin.cast (congrArg rank (Subtype.ext (by
      have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
        (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
      rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
      rw [parentEdge_val, Sym2.eq_swap, ← hw, ← TreeTensorNetwork.incidentEdge_val,
        TreeTensorNetwork.incidentEdge_otherVertex])).symm) γ := rfl
/-- Assemble the incident bond assignment at `binaryRoot L` (`1 ≤ L`) from child bonds `α, β`. -/
def rootBond {L : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ} (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (e : (completeBinaryTree L).incidenceSet (binaryRoot L)) : Fin (rank ⟨e.1, e.2.1⟩) :=
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  let he : e.1 = s(binaryRoot L, (TreeTensorNetwork.otherVertex (binaryRoot L) e).1) :=
    (TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e).symm
  if ha : (TreeTensorNetwork.otherVertex (binaryRoot L) e).1 = binaryLeftChild (binaryRoot L) hL'
  then Fin.cast (congrArg rank (Subtype.ext (by rw [he, ha, leftChildEdge_val])).symm) α
  else Fin.cast (congrArg rank (Subtype.ext (by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L)
      (TreeTensorNetwork.otherVertex (binaryRoot L) e).1).mpr
        (TreeTensorNetwork.otherVertex (binaryRoot L) e).2
    rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ha' | hb
    · exact (ha ha').elim
    · rw [he, hb, rightChildEdge_val])).symm) β
/-- Definitional expansion of `CompleteBinaryHT.rootBond`. -/
theorem rootBond_def {L : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ} (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (e : (completeBinaryTree L).incidenceSet (binaryRoot L)) :
    rootBond hL α β e =
      let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
      let he : e.1 = s(binaryRoot L, (TreeTensorNetwork.otherVertex (binaryRoot L) e).1) :=
        (TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e).symm
      if ha : (TreeTensorNetwork.otherVertex (binaryRoot L) e).1 =
          binaryLeftChild (binaryRoot L) hL' then
        Fin.cast (congrArg rank (Subtype.ext (by rw [he, ha, leftChildEdge_val])).symm) α
      else Fin.cast (congrArg rank (Subtype.ext (by
        have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L)
          (TreeTensorNetwork.otherVertex (binaryRoot L) e).1).mpr
            (TreeTensorNetwork.otherVertex (binaryRoot L) e).2
        rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with ha' | hb
        · exact (ha ha').elim
        · rw [he, hb, rightChildEdge_val])).symm) β := rfl
/-- At the left-child incident edge of `binaryRoot L`, `rootBond` reduces to `α`. -/
@[simp, grind =] theorem rootBond_of_left {L : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    {e : (completeBinaryTree L).incidenceSet (binaryRoot L)}
    (ha : (TreeTensorNetwork.otherVertex (binaryRoot L) e).1 =
      binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) :
    rootBond hL α β e =
      Fin.cast (congrArg rank (Subtype.ext (by
        rw [← TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e,
          TreeTensorNetwork.incidentEdge_val, ha, leftChildEdge_val])).symm) α := by
  rw [rootBond_def]; simp [ha]
/-- At the right-child incident edge of `binaryRoot L`, `rootBond` reduces to `β`. -/
@[simp, grind =] theorem rootBond_of_right {L : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    {e : (completeBinaryTree L).incidenceSet (binaryRoot L)}
    (hb : (TreeTensorNetwork.otherVertex (binaryRoot L) e).1 =
      binaryRightChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) :
    rootBond hL α β e =
      Fin.cast (congrArg rank (Subtype.ext (by
        rw [← TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e,
          TreeTensorNetwork.incidentEdge_val, hb, rightChildEdge_val])).symm) β := by
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  rw [rootBond_def]; simp [hb, (binaryLeftChild_ne_binaryRightChild (binaryRoot L) hL').symm]
/-- Root-node 2-way core `F_r(α, β)` at `binaryRoot L` when `1 ≤ L`. -/
def rootCore (C : CompleteBinaryHT L n rank R) (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) : R :=
  C.intSlice (binaryRoot L) (by rw [notMem_binaryLeaves_iff]; simp; omega) (rootBond hL α β)
/-- Definitional expansion of `CompleteBinaryHT.rootCore`. -/
theorem rootCore_def (C : CompleteBinaryHT L n rank R) (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) :
    C.rootCore hL α β = C.intSlice (binaryRoot L)
      (by rw [notMem_binaryLeaves_iff]; simp; omega) (rootBond hL α β) := rfl
end EvalAndSlices

section OrthogonalAndIncidence
variable {L : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}

private lemma otherVertex_eq_of_eq {q w : BinaryTreeNode L} (hw : (completeBinaryTree L).Adj q w)
    (e : (completeBinaryTree L).incidenceSet q) (he : e.1 = s(q, w)) :
    (TreeTensorNetwork.otherVertex q e).1 = w := by
  let v : (completeBinaryTree L).neighborSet q :=
    ⟨w, (SimpleGraph.mem_neighborSet (completeBinaryTree L) q w).mpr hw⟩
  have he' : e = ⟨(TreeTensorNetwork.incidentEdge q v).1,
      (completeBinaryTree L).mem_incidence_iff_neighbor.mpr v.2⟩ := Subtype.ext he
  rw [he']; exact congrArg Subtype.val (TreeTensorNetwork.otherVertex_incidentEdge q v)

/-- Left-child incident edge at node `q` (`q.1.1 < L`), lifted from `leftChildEdge q hL`. -/
def leftIncEdge (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (completeBinaryTree L).incidenceSet q :=
  ⟨(leftChildEdge q hL).1, (leftChildEdge q hL).2, by
    rw [leftChildEdge_val]; exact Sym2.mem_mk_left _ _⟩

/-- Right-child incident edge at node `q` (`q.1.1 < L`), lifted from `rightChildEdge q hL`. -/
def rightIncEdge (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (completeBinaryTree L).incidenceSet q :=
  ⟨(rightChildEdge q hL).1, (rightChildEdge q hL).2, by
    rw [rightChildEdge_val]; exact Sym2.mem_mk_left _ _⟩

/-- Parent incident edge at non-root node `q` (`0 < q.1.1`), lifted from `parentEdge q h0`. -/
def parentIncEdge (q : BinaryTreeNode L) (h0 : 0 < q.1.1) :
    (completeBinaryTree L).incidenceSet q :=
  ⟨(parentEdge q h0).1, (parentEdge q h0).2, by rw [parentEdge_val]; exact Sym2.mem_mk_right _ _⟩

/-- The opposite endpoint of `leftIncEdge q hL` is `binaryLeftChild q hL`. -/
theorem otherVertex_leftIncEdge (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (TreeTensorNetwork.otherVertex q (leftIncEdge q hL)).1 = binaryLeftChild q hL :=
  otherVertex_eq_of_eq (adj_binaryLeftChild q hL) _ (leftChildEdge_val q hL)

/-- The opposite endpoint of `rightIncEdge q hL` is `binaryRightChild q hL`. -/
theorem otherVertex_rightIncEdge (q : BinaryTreeNode L) (hL : q.1.1 < L) :
    (TreeTensorNetwork.otherVertex q (rightIncEdge q hL)).1 = binaryRightChild q hL :=
  otherVertex_eq_of_eq (adj_binaryRightChild q hL) _ (rightChildEdge_val q hL)

/-- The opposite endpoint of `parentIncEdge q h0` is `binaryParent q h0`. -/
theorem otherVertex_parentIncEdge (q : BinaryTreeNode L) (h0 : 0 < q.1.1) :
    (TreeTensorNetwork.otherVertex q (parentIncEdge q h0)).1 = binaryParent q h0 :=
  otherVertex_eq_of_eq (adj_binaryParent q h0).symm _ ((parentEdge_val q h0).trans Sym2.eq_swap)

/-- Bijection `Fin 3 ≃ (completeBinaryTree L).incidenceSet q` enumerating `(left, right, parent)`
incident edges at a middle node `q` (`0 < q.1.1` and `q.1.1 < L`). -/
def middleIncEquiv (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    Fin 3 ≃ (completeBinaryTree L).incidenceSet q where
  toFun | 0 => leftIncEdge q hL | 1 => rightIncEdge q hL | 2 => parentIncEdge q h0
  invFun e :=
    if (TreeTensorNetwork.otherVertex q e).1 = binaryLeftChild q hL then 0
    else if (TreeTensorNetwork.otherVertex q e).1 = binaryRightChild q hL then 1 else 2
  left_inv i := by
    have hoa := otherVertex_leftIncEdge q hL
    have hob := otherVertex_rightIncEdge q hL
    have hof := otherVertex_parentIncEdge q h0
    have hna : binaryParent q h0 ≠ binaryLeftChild q hL := binaryTreeNode_level_ne (by simp)
    have hnb : binaryParent q h0 ≠ binaryRightChild q hL := binaryTreeNode_level_ne (by simp)
    fin_cases i <;> simp [hoa, hob, hof, (binaryLeftChild_ne_binaryRightChild q hL).symm, hna, hnb]
  right_inv e := by
    have hna : binaryParent q h0 ≠ binaryLeftChild q hL := binaryTreeNode_level_ne (by simp)
    have hnb : binaryParent q h0 ≠ binaryRightChild q hL := binaryTreeNode_level_ne (by simp)
    rcases mem_neighbor_middle_cases h0 hL (TreeTensorNetwork.otherVertex q e) with ha | hb | hf
    · simp only [ha, ↓reduceIte]
      exact Subtype.ext ((leftChildEdge_val q hL).trans (by
        rw [← ha, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex]))
    · simp only [hb, (binaryLeftChild_ne_binaryRightChild q hL).symm, ↓reduceIte]
      exact Subtype.ext ((rightChildEdge_val q hL).trans (by
        rw [← hb, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex]))
    · simp only [hf, hna, hnb, ↓reduceIte]
      exact Subtype.ext ((parentEdge_val q h0).trans (Sym2.eq_swap.trans (by
        rw [← hf, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex])))

/-- Left-child incident edge evaluation of `CompleteBinaryHT.middleIncEquiv` at `0`. -/
@[simp, grind =] theorem middleIncEquiv_zero (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) : middleIncEquiv q h0 hL 0 = leftIncEdge q hL := rfl

/-- Right-child incident edge evaluation of `CompleteBinaryHT.middleIncEquiv` at `1`. -/
@[simp, grind =] theorem middleIncEquiv_one (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) : middleIncEquiv q h0 hL 1 = rightIncEdge q hL := rfl

/-- Parent incident edge evaluation of `CompleteBinaryHT.middleIncEquiv` at `2`. -/
@[simp, grind =] theorem middleIncEquiv_two (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) : middleIncEquiv q h0 hL 2 = parentIncEdge q h0 := rfl

/-- Bijection `Fin 2 ≃ (completeBinaryTree L).incidenceSet (binaryRoot L)` enumerating the left and
right child edges at the root when `1 ≤ L`. -/
def rootIncEquiv (hL : 1 ≤ L) :
    Fin 2 ≃ (completeBinaryTree L).incidenceSet (binaryRoot L) where
  toFun
    | 0 => leftIncEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)
    | 1 => rightIncEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)
  invFun e := if (TreeTensorNetwork.otherVertex (binaryRoot L) e).1 =
    binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL) then 0 else 1
  left_inv i := by
    let hLr : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
    have hoa := otherVertex_leftIncEdge (binaryRoot L) hLr
    have hob := otherVertex_rightIncEdge (binaryRoot L) hLr
    fin_cases i <;> simp [hoa, hob, (binaryLeftChild_ne_binaryRightChild _ hLr).symm]
  right_inv e := by
    let hLr : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L)
      (TreeTensorNetwork.otherVertex (binaryRoot L) e).1).mpr
        (TreeTensorNetwork.otherVertex (binaryRoot L) e).2
    rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ha | hb
    · simp only [ha, ↓reduceIte]
      exact Subtype.ext ((leftChildEdge_val _ hLr).trans (by
        rw [← ha, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex]))
    · simp only [hb, (binaryLeftChild_ne_binaryRightChild _ hLr).symm, ↓reduceIte]
      exact Subtype.ext ((rightChildEdge_val _ hLr).trans (by
        rw [← hb, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex]))

/-- Left-child incident edge evaluation of `CompleteBinaryHT.rootIncEquiv` at `0`. -/
@[simp, grind =] theorem rootIncEquiv_zero (hL : 1 ≤ L) :
    rootIncEquiv hL 0 = leftIncEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL) := rfl

/-- Right-child incident edge evaluation of `CompleteBinaryHT.rootIncEquiv` at `1`. -/
@[simp, grind =] theorem rootIncEquiv_one (hL : 1 ≤ L) :
    rootIncEquiv hL 1 = rightIncEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL) := rfl

/-- Bijection `Unit ≃ (completeBinaryTree L).incidenceSet q` picking out the unique parent
incident edge at a leaf `q ∈ binaryLeaves L` (`1 ≤ L`). -/
def leafIncEquiv (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    Unit ≃ (completeBinaryTree L).incidenceSet q where
  toFun _ := parentIncEdge q (by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)
  invFun _ := ()
  left_inv := fun () ↦ rfl
  right_inv e := by
    have h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    exact Subtype.ext ((parentEdge_val q h0).trans (Sym2.eq_swap.trans (by
      rw [← hw, ← TreeTensorNetwork.incidentEdge_val, TreeTensorNetwork.incidentEdge_otherVertex])))

/-- Parent incident edge evaluation of `CompleteBinaryHT.leafIncEquiv`. -/
@[simp, grind =] theorem leafIncEquiv_apply (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L) (u : Unit) :
    leafIncEquiv q hL hq u = parentIncEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega) := rfl

/-- Bijection between `(α, β, γ)` bond triples and incident bond assignments at middle node `q`. -/
def middleBondEquiv (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    (Fin (rank (leftChildEdge q hL)) × Fin (rank (rightChildEdge q hL)) ×
      Fin (rank (parentEdge q h0))) ≃
      ((e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) where
  toFun p := middleBond q h0 hL p.1 p.2.1 p.2.2
  invFun θ := (θ (leftIncEdge q hL), θ (rightIncEdge q hL), θ (parentIncEdge q h0))
  left_inv := fun ⟨α, β, γ⟩ ↦ by
    dsimp only
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · erw [middleBond_of_left h0 hL α β γ (otherVertex_leftIncEdge q hL), Fin.val_cast]; rfl
    · erw [middleBond_of_right h0 hL α β γ (otherVertex_rightIncEdge q hL), Fin.val_cast]; rfl
    · erw [middleBond_of_parent h0 hL α β γ (otherVertex_parentIncEdge q h0), Fin.val_cast]; rfl
  right_inv θ := funext fun e ↦ Fin.ext <| by
    dsimp only
    rcases mem_neighbor_middle_cases h0 hL (TreeTensorNetwork.otherVertex q e) with ha | hb | hf
    · have he : e = leftIncEdge q hL := Subtype.ext
        ((TreeTensorNetwork.incidentEdge_otherVertex q e).symm.trans
          (by rw [TreeTensorNetwork.incidentEdge_val, ha]; exact (leftChildEdge_val q hL).symm))
      subst he; erw [middleBond_of_left h0 hL _ _ _ (otherVertex_leftIncEdge q hL), Fin.val_cast]
    · have he : e = rightIncEdge q hL := Subtype.ext
        ((TreeTensorNetwork.incidentEdge_otherVertex q e).symm.trans
          (by rw [TreeTensorNetwork.incidentEdge_val, hb]; exact (rightChildEdge_val q hL).symm))
      subst he
      erw [middleBond_of_right h0 hL _ _ _ (otherVertex_rightIncEdge q hL), Fin.val_cast]
    · have he : e = parentIncEdge q h0 := Subtype.ext
        ((TreeTensorNetwork.incidentEdge_otherVertex q e).symm.trans
          (by rw [TreeTensorNetwork.incidentEdge_val, hf, Sym2.eq_swap]
              exact (parentEdge_val q h0).symm))
      subst he
      erw [middleBond_of_parent h0 hL _ _ _ (otherVertex_parentIncEdge q h0), Fin.val_cast]

/-- Forward evaluation of `CompleteBinaryHT.middleBondEquiv` on `(α, β, γ)`. -/
@[simp, grind =] theorem middleBondEquiv_apply (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (hL : q.1.1 < L) (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) :
    middleBondEquiv (rank := rank) q h0 hL (α, β, γ) = middleBond q h0 hL α β γ := rfl

/-- Bijection between `(α, β)` child bond pairs and incident bond assignments at `binaryRoot L`. -/
def rootBondEquiv (hL : 1 ≤ L) :
    (Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))) ×
      Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) ≃
      ((e : (completeBinaryTree L).incidenceSet (binaryRoot L)) → Fin (rank ⟨e.1, e.2.1⟩)) where
  toFun p := rootBond hL p.1 p.2
  invFun θ :=
    let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
    (θ (leftIncEdge (binaryRoot L) hL'), θ (rightIncEdge (binaryRoot L) hL'))
  left_inv := fun ⟨α, β⟩ ↦ by
    dsimp only
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · erw [rootBond_of_left hL α β (otherVertex_leftIncEdge (binaryRoot L) _), Fin.val_cast]; rfl
    · erw [rootBond_of_right hL α β (otherVertex_rightIncEdge (binaryRoot L) _), Fin.val_cast]; rfl
  right_inv θ := funext fun e ↦ Fin.ext <| by
    dsimp only
    let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L)
      (TreeTensorNetwork.otherVertex (binaryRoot L) e).1).mpr
        (TreeTensorNetwork.otherVertex (binaryRoot L) e).2
    rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ha | hb
    · have he : e = leftIncEdge (binaryRoot L) hL' := Subtype.ext
        ((TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e).symm.trans
          (by rw [TreeTensorNetwork.incidentEdge_val, ha]; exact (leftChildEdge_val _ hL').symm))
      subst he
      erw [rootBond_of_left hL _ _ (otherVertex_leftIncEdge (binaryRoot L) hL'), Fin.val_cast]
    · have he : e = rightIncEdge (binaryRoot L) hL' := Subtype.ext
        ((TreeTensorNetwork.incidentEdge_otherVertex (binaryRoot L) e).symm.trans
          (by rw [TreeTensorNetwork.incidentEdge_val, hb]; exact (rightChildEdge_val _ hL').symm))
      subst he
      erw [rootBond_of_right hL _ _ (otherVertex_rightIncEdge (binaryRoot L) hL'), Fin.val_cast]

/-- Forward evaluation of `CompleteBinaryHT.rootBondEquiv` on `(α, β)`. -/
@[simp, grind =] theorem rootBondEquiv_apply (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) :
    rootBondEquiv (rank := rank) hL (α, β) = rootBond hL α β := rfl

/-- Bijection between parent-edge bond indices and incident bond assignments at leaf `q`. -/
def leafBondEquiv (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) :
    Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))) ≃
      ((e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) where
  toFun γ e := Fin.cast (congrArg rank (Subtype.ext (by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    rw [parentEdge_val, Sym2.eq_swap, ← hw, ← TreeTensorNetwork.incidentEdge_val,
      TreeTensorNetwork.incidentEdge_otherVertex])).symm) γ
  invFun θ := θ (parentIncEdge q (by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))
  left_inv γ := Fin.ext (by simp)
  right_inv θ := funext fun e ↦ Fin.ext <| by
    dsimp only
    have h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    have he : e = parentIncEdge q h0 := Subtype.ext
      ((TreeTensorNetwork.incidentEdge_otherVertex q e).symm.trans
        (by rw [TreeTensorNetwork.incidentEdge_val, hw, Sym2.eq_swap]
            exact (parentEdge_val q h0).symm))
    subst he; rfl

/-- Forward evaluation of `CompleteBinaryHT.leafBondEquiv` on `γ` at incident edge `e`. -/
@[simp, grind =] theorem leafBondEquiv_apply (q : BinaryTreeNode L) (hL : 1 ≤ L)
    (hq : q ∈ binaryLeaves L)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))))
    (e : (completeBinaryTree L).incidenceSet q) :
    leafBondEquiv (rank := rank) q hL hq γ e =
      Fin.cast (congrArg rank (Subtype.ext (by
        have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
          (TreeTensorNetwork.otherVertex q e).1).mpr (TreeTensorNetwork.otherVertex q e).2
        rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
        rw [parentEdge_val, Sym2.eq_swap, ← hw, ← TreeTensorNetwork.incidentEdge_val,
          TreeTensorNetwork.incidentEdge_otherVertex])).symm) γ := rfl

end OrthogonalAndIncidence

section Factorizations
variable {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ} {R : Type*}
private lemma subtreeEval_cast_eq [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    {v₁ v₂ k₁ k₂ : BinaryTreeNode L} (h₁ : (completeBinaryTree L).Adj v₁ k₁)
    (h₂ : (completeBinaryTree L).Adj v₂ k₂) (hv : v₁ = v₂) (hk : k₁ = k₂)
    (i₁ : (w : TreeTensorNetwork.sideExt (completeBinaryTree L) (binaryLeaves L) v₁ k₁) → Fin n)
    (i₂ : (w : TreeTensorNetwork.sideExt (completeBinaryTree L) (binaryLeaves L) v₂ k₂) → Fin n)
    (hi : ∀ w₁ w₂, w₁.1 = w₂.1 → i₁ w₁ = i₂ w₂)
    (γ₁ : Fin (rank ⟨s(v₁, k₁), h₁⟩)) (γ₂ : Fin (rank ⟨s(v₂, k₂), h₂⟩)) (hγ : γ₁.1 = γ₂.1) :
    TreeTensorNetwork.TreeTensor.subtreeEval C v₁ k₁ h₁ γ₁ i₁ =
      TreeTensorNetwork.TreeTensor.subtreeEval C v₂ k₂ h₂ γ₂ i₂ := by
  subst hv hk
  have hi' : i₁ = i₂ := funext fun w ↦ hi w w rfl
  subst hi'
  congr 1; exact Fin.ext hγ
/-- **Hierarchical Tucker Edge-Unfolding Factorization**: across any non-root node `q`'s parent
edge `s(binaryParent q hq, q)`, `C.evalTensor i` factors into the sum over `γ : Fin (rank e)` of
`C.subtreeEval q hq i γ * C.parentSideEval q hq i γ`. -/
theorem unfolding_factorization [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (hq : 0 < q.1.1) (i : Fin (2 ^ L) → Fin n) :
    C.evalTensor i =
      ∑ γ : Fin (rank (parentEdge q hq)), C.subtreeEval q hq i γ * C.parentSideEval q hq i γ := by
  rw [evalTensor_def, C.eval_eq_sum_subtreeEval (isTree_completeBinaryTree L)
    (adj_binaryParent q hq) (fun w ↦ i (binaryLeafEquiv L w))]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [mul_comm]
  exact congrArg₂ (· * ·)
    (subtreeEval_cast_eq C _ _ rfl rfl _ _ (fun _ _ h ↦ by simp [h]) _ _ rfl) rfl
/-- Leaf base case for `CompleteBinaryHT.subtreeEval`: for `1 ≤ L` and `q ∈ binaryLeaves L`,
`C.subtreeEval q h0 i γ = C.leafCore q hL hq (i (binaryLeafEquiv L ⟨q, hq⟩)) γ`. -/
theorem subtreeEval_leaf [CommSemiring R] (C : CompleteBinaryHT L n rank R) (hL : 1 ≤ L)
    {q : BinaryTreeNode L} (hq : q ∈ binaryLeaves L) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) :
    C.subtreeEval q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega) i γ =
      C.leafCore q hL hq (i (binaryLeafEquiv L ⟨q, hq⟩)) γ := by
  have h0 : 0 < q.1.1 := by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  rw [subtreeEval_def, C.subtreeEval_of_degree_eq_one (isTree_completeBinaryTree L)
    (adj_binaryParent q h0).symm (degree_leaf hL hq),
    TreeTensorNetwork.restrictSideNodePhys_of_mem _ _ _ hq, leafCore_def,
    TreeTensorNetwork.TreeTensor.extSlice_apply]
  congr 1
/-- **Hierarchical Tucker Middle-Node Forward Factorization**: at any middle node `q`
(`0 < q.1.1` and `q.1.1 < L`), `C.evalTensor i` factors into summing
`C_a(i_a, α) * C_b(i_b, β) * F_q(α, β, γ) * C_f(γ, i_f)` over all internal bond indices `α, β, γ`.
-/
theorem middle_node_factorization [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) (i : Fin (2 ^ L) → Fin n) :
    C.evalTensor i =
      ∑ α : Fin (rank (leftChildEdge q hL)), ∑ β : Fin (rank (rightChildEdge q hL)),
        ∑ γ : Fin (rank (parentEdge q h0)),
          C.subtreeEval (binaryLeftChild q hL) (by simp) i α *
            C.subtreeEval (binaryRightChild q hL) (by simp) i β *
            C.middleCore q h0 hL α β γ * C.parentSideEval q h0 i γ := by
  classical
  let i' : (w : binaryLeaves L) → Fin n := fun w ↦ i (binaryLeafEquiv L w)
  rw [evalTensor_def, C.eval_eq_sum_node_prod_subtreeEval_neighbor (isTree_completeBinaryTree L)
    q i', ← (middleBondEquiv (rank := rank) q h0 hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [middleBondEquiv_apply]
  let va : (completeBinaryTree L).neighborSet q :=
    ⟨binaryLeftChild q hL, (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryLeftChild q hL)⟩
  let vb : (completeBinaryTree L).neighborSet q :=
    ⟨binaryRightChild q hL, (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryRightChild q hL)⟩
  let vf : (completeBinaryTree L).neighborSet q :=
    ⟨binaryParent q h0, (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryParent q h0).symm⟩
  have hne_ab : va ≠ vb := fun h ↦ binaryLeftChild_ne_binaryRightChild q hL (congrArg Subtype.val h)
  have hne_af : va ≠ vf := fun h ↦ binaryTreeNode_level_ne
    (u := va.1) (v := vf.1) (by simp [va, vf]; omega) (congrArg Subtype.val h)
  have hne_bf : vb ≠ vf := fun h ↦ binaryTreeNode_level_ne
    (u := vb.1) (v := vf.1) (by simp [vb, vf]; omega) (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ((completeBinaryTree L).neighborSet q)) = {va, vb, vf} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mem_neighbor_middle_cases h0 hL v with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  rw [huniv, Finset.prod_insert (by simp [hne_ab, hne_af]),
    Finset.prod_insert (by simp [hne_bf]), Finset.prod_singleton]
  have hcore : C.nodeCoreEval q i' (middleBond q h0 hL α β γ) = C.middleCore q h0 hL α β γ := by
    simp [i', TreeTensorNetwork.TreeTensor.nodeCoreEval_apply, notMem_binaryLeaves_iff.mpr hL,
      middleCore_def]
  have hova : (TreeTensorNetwork.otherVertex q
      ((TreeTensorNetwork.incidenceEquivNeighbor q).symm va)).1 = binaryLeftChild q hL := by
    rw [← TreeTensorNetwork.incidenceEquivNeighbor_apply, Equiv.apply_symm_apply]
  have hovb : (TreeTensorNetwork.otherVertex q
      ((TreeTensorNetwork.incidenceEquivNeighbor q).symm vb)).1 = binaryRightChild q hL := by
    rw [← TreeTensorNetwork.incidenceEquivNeighbor_apply, Equiv.apply_symm_apply]
  have hovf : (TreeTensorNetwork.otherVertex q
      ((TreeTensorNetwork.incidenceEquivNeighbor q).symm vf)).1 = binaryParent q h0 := by
    rw [← TreeTensorNetwork.incidenceEquivNeighbor_apply, Equiv.apply_symm_apply]
  have hsa : TreeTensorNetwork.TreeTensor.subtreeEval C va.1 q
      ((completeBinaryTree L).mem_neighborSet q va.1 |>.mp va.2).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
        (middleBond q h0 hL α β γ ((TreeTensorNetwork.incidenceEquivNeighbor q).symm va)))
      (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        va.1 q i') = C.subtreeEval (binaryLeftChild q hL) (by simp) i α := by
    refine Eq.trans ?_ (subtreeEval_def C (binaryLeftChild q hL) (by simp) i α).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryLeftChild q hL).symm _ _
      (fun _ _ h ↦ by simp [i', h]) _ _
      (by rw [Fin.val_cast, middleBond_of_left _ _ _ _ _ hova, Fin.val_cast]; rfl)
  have hsb : TreeTensorNetwork.TreeTensor.subtreeEval C vb.1 q
      ((completeBinaryTree L).mem_neighborSet q vb.1 |>.mp vb.2).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
        (middleBond q h0 hL α β γ ((TreeTensorNetwork.incidenceEquivNeighbor q).symm vb)))
      (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        vb.1 q i') = C.subtreeEval (binaryRightChild q hL) (by simp) i β := by
    refine Eq.trans ?_ (subtreeEval_def C (binaryRightChild q hL) (by simp) i β).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryRightChild q hL).symm _ _
      (fun _ _ h ↦ by simp [i', h]) _ _
      (by rw [Fin.val_cast, middleBond_of_right _ _ _ _ _ hovb, Fin.val_cast]; rfl)
  have hsf : TreeTensorNetwork.TreeTensor.subtreeEval C vf.1 q
      ((completeBinaryTree L).mem_neighborSet q vf.1 |>.mp vf.2).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
        (middleBond q h0 hL α β γ ((TreeTensorNetwork.incidenceEquivNeighbor q).symm vf)))
      (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        vf.1 q i') = C.parentSideEval q h0 i γ := by
    refine Eq.trans ?_ (parentSideEval_def C q h0 i γ).symm
    exact subtreeEval_cast_eq C _ _ rfl rfl _ _ (fun _ _ h ↦ by simp [i', h]) _ _
      (by rw [Fin.val_cast, middleBond_of_parent _ _ _ _ _ hovf, Fin.val_cast])
  rw [hcore, hsa, hsb, hsf]; ring
/-- **Root-Node Forward Factorization**: for `1 ≤ L`, `C.evalTensor i` factors at `binaryRoot L`
into summing `C.subtreeEval a _ i α * C.subtreeEval b _ i β * C.rootCore hL α β` over the two
root-incident child bonds `α` and `β`. -/
theorem root_node_factorization [CommSemiring R] (C : CompleteBinaryHT L n rank R) (hL : 1 ≤ L)
    (i : Fin (2 ^ L) → Fin n) :
    C.evalTensor i =
      ∑ α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))),
        ∑ β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))),
          C.subtreeEval (binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
              (by simp) i α *
            C.subtreeEval (binaryRightChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL))
              (by simp) i β * C.rootCore hL α β := by
  classical
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  let i' : (w : binaryLeaves L) → Fin n := fun w ↦ i (binaryLeafEquiv L w)
  rw [evalTensor_def, C.eval_eq_sum_node_prod_subtreeEval_neighbor (isTree_completeBinaryTree L)
    (binaryRoot L) i', ← (rootBondEquiv (rank := rank) hL).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [rootBondEquiv_apply]
  let va : (completeBinaryTree L).neighborSet (binaryRoot L) :=
    ⟨binaryLeftChild (binaryRoot L) hL',
      (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryLeftChild (binaryRoot L) hL')⟩
  let vb : (completeBinaryTree L).neighborSet (binaryRoot L) :=
    ⟨binaryRightChild (binaryRoot L) hL',
      (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryRightChild (binaryRoot L) hL')⟩
  have hne_ab : va ≠ vb := fun h ↦
    binaryLeftChild_ne_binaryRightChild (binaryRoot L) hL' (congrArg Subtype.val h)
  have huniv :
      (Finset.univ : Finset ((completeBinaryTree L).neighborSet (binaryRoot L))) = {va, vb} := by
    ext v
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L) v.1).mpr v.2
    rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hw.imp Subtype.ext Subtype.ext
  rw [huniv, Finset.prod_pair hne_ab]
  have hcore : C.nodeCoreEval (binaryRoot L) i' (rootBond hL α β) = C.rootCore hL α β := by
    have hnot : binaryRoot L ∉ binaryLeaves L := by rw [notMem_binaryLeaves_iff]; simp; omega
    simp [i', TreeTensorNetwork.TreeTensor.nodeCoreEval_apply, hnot, rootCore_def]
  have hova : (TreeTensorNetwork.otherVertex (binaryRoot L)
      ((TreeTensorNetwork.incidenceEquivNeighbor (binaryRoot L)).symm va)).1 =
      binaryLeftChild (binaryRoot L) hL' := by
    rw [← TreeTensorNetwork.incidenceEquivNeighbor_apply, Equiv.apply_symm_apply]
  have hovb : (TreeTensorNetwork.otherVertex (binaryRoot L)
      ((TreeTensorNetwork.incidenceEquivNeighbor (binaryRoot L)).symm vb)).1 =
      binaryRightChild (binaryRoot L) hL' := by
    rw [← TreeTensorNetwork.incidenceEquivNeighbor_apply, Equiv.apply_symm_apply]
  have hsa : TreeTensorNetwork.TreeTensor.subtreeEval C va.1 (binaryRoot L)
      ((completeBinaryTree L).mem_neighborSet (binaryRoot L) va.1 |>.mp va.2).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
        (rootBond hL α β ((TreeTensorNetwork.incidenceEquivNeighbor (binaryRoot L)).symm va)))
      (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        va.1 (binaryRoot L) i') =
      C.subtreeEval (binaryLeftChild (binaryRoot L) hL') (by simp) i α := by
    refine Eq.trans ?_
      (subtreeEval_def C (binaryLeftChild (binaryRoot L) hL') (by simp) i α).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryLeftChild (binaryRoot L) hL').symm
      _ _ (fun _ _ h ↦ by simp [i', h]) _ _
      (by rw [Fin.val_cast, rootBond_of_left _ _ _ hova, Fin.val_cast]; rfl)
  have hsb : TreeTensorNetwork.TreeTensor.subtreeEval C vb.1 (binaryRoot L)
      ((completeBinaryTree L).mem_neighborSet (binaryRoot L) vb.1 |>.mp vb.2).symm
      (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
        (rootBond hL α β ((TreeTensorNetwork.incidenceEquivNeighbor (binaryRoot L)).symm vb)))
      (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        vb.1 (binaryRoot L) i') =
      C.subtreeEval (binaryRightChild (binaryRoot L) hL') (by simp) i β := by
    refine Eq.trans ?_
      (subtreeEval_def C (binaryRightChild (binaryRoot L) hL') (by simp) i β).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryRightChild (binaryRoot L) hL').symm
      _ _ (fun _ _ h ↦ by simp [i', h]) _ _
      (by rw [Fin.val_cast, rootBond_of_right _ _ _ hovb, Fin.val_cast]; rfl)
  rw [hcore, hsa, hsb]; ring
/-- **Recursive Subtree Contraction at a Middle Node**: for `0 < q.1.1` and `q.1.1 < L`,
`C.subtreeEval q h0 i γ` factors into summing
`C.subtreeEval a _ i α * C.subtreeEval b _ i β * C.middleCore q h0 hL α β γ` over the two child
bonds `α, β`. -/
theorem subtreeEval_middle [CommSemiring R] (C : CompleteBinaryHT L n rank R)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) (i : Fin (2 ^ L) → Fin n)
    (γ : Fin (rank (parentEdge q h0))) :
    C.subtreeEval q h0 i γ =
      ∑ α : Fin (rank (leftChildEdge q hL)), ∑ β : Fin (rank (rightChildEdge q hL)),
        C.subtreeEval (binaryLeftChild q hL) (by simp) i α *
          C.subtreeEval (binaryRightChild q hL) (by simp) i β *
          C.middleCore q h0 hL α β γ := by
  classical
  let i' : (w : binaryLeaves L) → Fin n := fun w ↦ i (binaryLeafEquiv L w)
  have hne : binaryRightChild q hL ≠ binaryLeftChild q hL :=
    (binaryLeftChild_ne_binaryRightChild q hL).symm
  have hna : binaryParent q h0 ≠ binaryLeftChild q hL := binaryTreeNode_level_ne (by simp)
  have hnb : binaryParent q h0 ≠ binaryRightChild q hL := binaryTreeNode_level_ne (by simp)
  let Child :=
    {u : BinaryTreeNode L // u ∈ (completeBinaryTree L).neighborSet q \ {binaryParent q h0}}
  let ua : Child := ⟨binaryLeftChild q hL,
    (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryLeftChild q hL), hna.symm⟩
  let ub : Child := ⟨binaryRightChild q hL,
    (SimpleGraph.mem_neighborSet _ _ _).mpr (adj_binaryRightChild q hL), hnb.symm⟩
  have hua_ne_ub : ua ≠ ub := fun h ↦ hne (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset Child) = {ua, ub} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mem_neighbor_middle_cases h0 hL ⟨u.1, u.2.1⟩ with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
    · exact (u.2.2 h).elim
  let mkδ (p : Fin (rank (leftChildEdge q hL)) × Fin (rank (rightChildEdge q hL)))
      (u : Child) :
      Fin (rank ⟨s(u.1, q), ((completeBinaryTree L).mem_neighborSet q u.1).mp u.2.1 |>.symm⟩) :=
    if hu : u.1 = binaryLeftChild q hL then
      Fin.cast (congrArg rank (Subtype.ext (by
        dsimp only; rw [leftChildEdge_val, hu, Sym2.eq_swap]))) p.1
    else
      Fin.cast (congrArg rank (Subtype.ext (by
        rcases mem_neighbor_middle_cases h0 hL ⟨u.1, u.2.1⟩ with ha | hb | hf
        · exact (hu ha).elim
        · have hb' : u.1 = binaryRightChild q hL := hb
          dsimp only; rw [rightChildEdge_val, hb', Sym2.eq_swap]
        · exact (u.2.2 hf).elim))) p.2
  rw [subtreeEval_def, C.subtreeEval_eq_sum_prod (isTree_completeBinaryTree L)
    (adj_binaryParent q h0).symm (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ)
    (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
      q (binaryParent q h0) i')]
  let P := Fin (rank (leftChildEdge q hL)) × Fin (rank (rightChildEdge q hL))
  have hbij :
      (∑ δ : (u : Child) →
          Fin (rank ⟨s(u.1, q), ((completeBinaryTree L).mem_neighborSet q u.1).mp u.2.1 |>.symm⟩),
        C.core q
          (TreeTensorNetwork.restrictSideNodePhys (binaryLeaves L) (fun _ ↦ n) q
            ((completeBinaryTree L).self_mem_edgeSide q (binaryParent q h0))
            (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
              q (binaryParent q h0) i'))
          (TreeTensorNetwork.glueIncidenceBond (adj_binaryParent q h0).symm
            (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ) δ) *
          ∏ u : Child, TreeTensorNetwork.TreeTensor.subtreeEval C u.1 q
            ((completeBinaryTree L).mem_neighborSet q u.1 |>.mp u.2.1).symm (δ u)
            (fun w ↦ TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
              (Vext := binaryLeaves L) q (binaryParent q h0) i'
              ⟨w.1, TreeTensorNetwork.edgeSide_subset_of_adj (isTree_completeBinaryTree L)
                (adj_binaryParent q h0) u.2.1 u.2.2 w.2⟩)) =
      ∑ p : P,
        C.core q
          (TreeTensorNetwork.restrictSideNodePhys (binaryLeaves L) (fun _ ↦ n) q
            ((completeBinaryTree L).self_mem_edgeSide q (binaryParent q h0))
            (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
              q (binaryParent q h0) i'))
          (TreeTensorNetwork.glueIncidenceBond (adj_binaryParent q h0).symm
            (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ) (mkδ p)) *
          ∏ u : Child, TreeTensorNetwork.TreeTensor.subtreeEval C u.1 q
            ((completeBinaryTree L).mem_neighborSet q u.1 |>.mp u.2.1).symm (mkδ p u)
            (fun w ↦ TreeTensorNetwork.restrictSide (T := completeBinaryTree L)
              (Vext := binaryLeaves L) q (binaryParent q h0) i'
              ⟨w.1, TreeTensorNetwork.edgeSide_subset_of_adj (isTree_completeBinaryTree L)
                (adj_binaryParent q h0) u.2.1 u.2.2 w.2⟩) := by
    refine (Finset.sum_bij (fun p _ ↦ mkδ p) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ by
        have h1 := congrArg (fun g ↦ (g ua).1) h; have h2 := congrArg (fun g ↦ (g ub).1) h
        simp only [mkδ, ua, ub, ↓reduceDIte, hne, Fin.val_cast] at h1 h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun δ _ ↦ ⟨(Fin.cast (congrArg rank (Subtype.ext
            ((leftChildEdge_val q hL).trans Sym2.eq_swap).symm)) (δ ua),
          Fin.cast (congrArg rank (Subtype.ext
            ((rightChildEdge_val q hL).trans Sym2.eq_swap).symm)) (δ ub)),
        Finset.mem_univ _, funext fun u ↦ Fin.ext (by
          dsimp only [mkδ]
          rcases mem_neighbor_middle_cases h0 hL ⟨u.1, u.2.1⟩ with ha | hb | hf
          · have hu : u = ua := Subtype.ext ha; subst hu; simp [ua]
          · have hu : u = ub := Subtype.ext hb; subst hu; simp [ub, hne]
          · exact (u.2.2 hf).elim)⟩)
      (fun _ _ ↦ rfl)).symm
  have hglue : ∀ (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
      (e : (completeBinaryTree L).incidenceSet q),
      TreeTensorNetwork.glueIncidenceBond (adj_binaryParent q h0).symm
        (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ) (mkδ (α, β)) e =
        middleBond q h0 hL α β γ e := fun α β e ↦ Fin.ext (by
    rcases mem_neighbor_middle_cases h0 hL (TreeTensorNetwork.otherVertex q e) with ha | hb | hf
    · have hne_f : (TreeTensorNetwork.otherVertex q e).1 ≠ binaryParent q h0 := by
        rw [ha]; exact hna.symm
      rw [TreeTensorNetwork.glueIncidenceBond_child_val _ _ _ hne_f,
        middleBond_of_left h0 hL α β γ ha]
      simp [mkδ, ha]
    · have hne_f : (TreeTensorNetwork.otherVertex q e).1 ≠ binaryParent q h0 := by
        rw [hb]; exact hnb.symm
      rw [TreeTensorNetwork.glueIncidenceBond_child_val _ _ _ hne_f,
        middleBond_of_right h0 hL α β γ hb]
      simp [mkδ, hb, hne]
    · have he : e.1 = s(q, binaryParent q h0) :=
        (TreeTensorNetwork.incidentEdge_otherVertex q e).symm.trans (by
          rw [TreeTensorNetwork.incidentEdge_val, hf])
      rw [TreeTensorNetwork.glueIncidenceBond_bridge _ _ _ he,
        middleBond_of_parent h0 hL α β γ hf, Fin.val_cast, Fin.val_cast])
  rw [hbij]; dsimp only [P]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [huniv, Finset.prod_pair hua_ne_ub]
  have hcore : C.core q
      (TreeTensorNetwork.restrictSideNodePhys (binaryLeaves L) (fun _ ↦ n) q
        ((completeBinaryTree L).self_mem_edgeSide q (binaryParent q h0))
        (TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
          q (binaryParent q h0) i'))
      (TreeTensorNetwork.glueIncidenceBond (adj_binaryParent q h0).symm
        (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap)) γ) (mkδ (α, β))) =
      C.middleCore q h0 hL α β γ := by
    rw [TreeTensorNetwork.restrictSideNodePhys_of_notMem _ _ _ (notMem_binaryLeaves_iff.mpr hL),
      middleCore_def, TreeTensorNetwork.TreeTensor.intSlice_apply]
    congr 1; funext e; exact hglue α β e
  have hsa : TreeTensorNetwork.TreeTensor.subtreeEval C ua.1 q
      ((completeBinaryTree L).mem_neighborSet q ua.1 |>.mp ua.2.1).symm (mkδ (α, β) ua)
      (fun w ↦ TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        q (binaryParent q h0) i'
        ⟨w.1, TreeTensorNetwork.edgeSide_subset_of_adj (isTree_completeBinaryTree L)
          (adj_binaryParent q h0) ua.2.1 ua.2.2 w.2⟩) =
      C.subtreeEval (binaryLeftChild q hL) (by simp) i α := by
    refine Eq.trans ?_ (subtreeEval_def C (binaryLeftChild q hL) (by simp) i α).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryLeftChild q hL).symm _ _
      (fun _ _ h ↦ by simp [i', h]) _ _ (by simp [mkδ, ua]; rfl)
  have hsb : TreeTensorNetwork.TreeTensor.subtreeEval C ub.1 q
      ((completeBinaryTree L).mem_neighborSet q ub.1 |>.mp ub.2.1).symm (mkδ (α, β) ub)
      (fun w ↦ TreeTensorNetwork.restrictSide (T := completeBinaryTree L) (Vext := binaryLeaves L)
        q (binaryParent q h0) i'
        ⟨w.1, TreeTensorNetwork.edgeSide_subset_of_adj (isTree_completeBinaryTree L)
          (adj_binaryParent q h0) ub.2.1 ub.2.2 w.2⟩) =
      C.subtreeEval (binaryRightChild q hL) (by simp) i β := by
    refine Eq.trans ?_ (subtreeEval_def C (binaryRightChild q hL) (by simp) i β).symm
    exact subtreeEval_cast_eq C _ _ rfl (binaryParent_binaryRightChild q hL).symm _ _
      (fun _ _ h ↦ by simp [i', h]) _ _ (by simp [mkδ, ub, hne]; rfl)
  rw [hcore, hsa, hsb]; ring
/-- Nonnegativity of `C.evalTensor` when all core entries are nonnegative. -/
theorem evalTensor_nonneg [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {C : CompleteBinaryHT L n rank R} (hC : ∀ q p β, 0 ≤ C.core q p β)
    (i : Fin (2 ^ L) → Fin n) : 0 ≤ C.evalTensor i :=
  C.eval_nonneg hC _
/-- Strict positivity of `C.evalTensor` when all core entries and edge bond ranks are positive. -/
theorem evalTensor_pos [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {C : CompleteBinaryHT L n rank R} (hC : ∀ q p β, 0 < C.core q p β)
    (hr : ∀ e, 0 < rank e) (i : Fin (2 ^ L) → Fin n) : 0 < C.evalTensor i :=
  C.eval_pos hC hr _
end Factorizations

end CompleteBinaryHT
/-- **Storage Complexity Consistency**: for `1 ≤ L` and uniform bond rank `ρ`, the total scalar
parameter count `TreeTensorNetwork.storageCount` of `CompleteBinaryHT L n (fun _ ↦ ρ)` equals
`nhtBinaryStorage L n ρ = 2 ^ L * n * ρ + (2 ^ L - 2) * ρ ^ 3 + ρ ^ 2`. -/
theorem storageCount_completeBinaryHT {L n ρ : ℕ} (hL : 1 ≤ L) :
    TreeTensorNetwork.storageCount (completeBinaryTree L) (binaryLeaves L)
      (fun _ ↦ n) (fun _ ↦ ρ) = nhtBinaryStorage L n ρ := by
  rw [TreeTensorNetwork.storageCount_def, nhtBinaryStorage_def]
  let middleNodes : Finset (BinaryTreeNode L) := Finset.univ.filter fun q ↦ 0 < q.1.1 ∧ q.1.1 < L
  have hroot_not_leaf : binaryRoot L ∉ binaryLeaves L := by
    rw [notMem_binaryLeaves_iff]; simp; omega
  have hdisj_rl := Finset.disjoint_singleton_left.mpr hroot_not_leaf
  have hdisj_rm : Disjoint ({binaryRoot L} : Finset (BinaryTreeNode L)) middleNodes := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]; rintro ⟨_, h0, _⟩; simp at h0
  have hdisj_lm : Disjoint (binaryLeaves L) middleNodes := by
    rw [Finset.disjoint_left]; intro q hq hm
    rw [mem_binaryLeaves_iff, Fin.ext_iff, Fin.val_last] at hq
    simp only [middleNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega
  have huniv : (Finset.univ : Finset (BinaryTreeNode L)) =
      {binaryRoot L} ∪ binaryLeaves L ∪ middleNodes := by
    ext q; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, mem_binaryLeaves_iff,
      Fin.ext_iff, Fin.val_last, middleNodes, Finset.mem_filter, true_and, true_iff]
    rcases Nat.eq_zero_or_pos q.1.1 with h0 | h0
    · exact Or.inl (Or.inl (eq_binaryRoot_iff.mpr h0))
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp q.1.isLt) with hqL | hqL
      · exact Or.inl (Or.inr hqL)
      · exact Or.inr ⟨h0, hqL⟩
  have hterm : ∀ q : BinaryTreeNode L, (if _hq : q ∈ binaryLeaves L then n else 1) *
      (∏ _e : (completeBinaryTree L).incidenceSet q, ρ) =
      (if q ∈ binaryLeaves L then n else 1) * ρ ^ (completeBinaryTree L).degree q := fun q ↦ by
    rw [dite_eq_ite, Finset.prod_const, Finset.card_univ, SimpleGraph.card_incidenceSet_eq_degree]
  simp_rw [hterm]
  rw [huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_rm, hdisj_lm⟩),
    Finset.sum_union hdisj_rl, Finset.sum_singleton]
  have hroot_sum : (if binaryRoot L ∈ binaryLeaves L then n else 1) *
      ρ ^ (completeBinaryTree L).degree (binaryRoot L) = ρ ^ 2 := by
    simp [hroot_not_leaf, degree_binaryRoot hL]
  have hleaf_sum : ∑ q ∈ binaryLeaves L,
      (if q ∈ binaryLeaves L then n else 1) * ρ ^ (completeBinaryTree L).degree q =
      2 ^ L * n * ρ := by
    have hle : ∀ q ∈ binaryLeaves L,
        (if q ∈ binaryLeaves L then n else 1) * ρ ^ (completeBinaryTree L).degree q = n * ρ :=
      fun q hq ↦ by simp [hq, degree_leaf hL hq]
    rw [Finset.sum_congr rfl hle, Finset.sum_const, card_binaryLeaves, smul_eq_mul]; ring
  have hmid_card : middleNodes.card = 2 ^ L - 2 := by
    have htot : Fintype.card (BinaryTreeNode L) =
        ({binaryRoot L} : Finset (BinaryTreeNode L)).card +
          (binaryLeaves L).card + middleNodes.card := by
      rw [← Finset.card_univ, huniv,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_rm, hdisj_lm⟩),
        Finset.card_union_of_disjoint hdisj_rl]
    rw [card_binaryTreeNode, Finset.card_singleton, card_binaryLeaves, pow_succ'] at htot
    have hp : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL; omega
  have hmid_sum : ∑ q ∈ middleNodes,
      (if q ∈ binaryLeaves L then n else 1) * ρ ^ (completeBinaryTree L).degree q =
      (2 ^ L - 2) * ρ ^ 3 := by
    have hme : ∀ q ∈ middleNodes,
        (if q ∈ binaryLeaves L then n else 1) * ρ ^ (completeBinaryTree L).degree q = ρ ^ 3 :=
      fun q hq ↦ by
        have hq' := (Finset.mem_filter.mp hq).2
        simp [notMem_binaryLeaves_iff.mpr hq'.2, degree_middle hq'.1 hq'.2]
    rw [Finset.sum_congr rfl hme, Finset.sum_const, hmid_card, smul_eq_mul]
  rw [hroot_sum, hleaf_sum, hmid_sum]; ring
end HierarchicalTucker

end Papers.arxiv_2606_23949
