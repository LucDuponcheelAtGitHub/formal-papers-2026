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

public import Papers.arxiv_2606_23949.StageOneInterpolation

/-!
# Stage-One Signed Negative-Entry Witness and SVD Transpose Errata Counterexample

Formalization of concrete Stage-1 interpolation witnesses from Section 2.1 and
Appendix A of Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational
inference and density estimation with non-negative tensor of hierarchical tucker format*
(`arXiv:2606.23949v1`, `main.tex`), proved under standard Lean
axioms:

1. A strictly positive `3 × 3` target tensor `posTargetThree` whose rank-2 canonical Stage-1
   interpolant attains `-3 < 0` at a non-pivot entry
   (`evalTensor_stageOneBinaryHT_posTargetThree_neg`), showing why Stage-1 interpolation alone
   cannot guarantee non-negativity.
2. An exact rank-2 skew-symmetric `2 × 2` counterexample `skewTargetTwo` demonstrating the root-side
   transpose discrepancy (`literalRootFactor D = D.sigmaMatrix * D.Vᵀ` produces `-P ≠ P`, whereas
   `svdRootFactor D = D.V * D.sigmaMatrixᵀ` recovers `P` identically).

## Main declarations

* **Signed negative-entry witness (`Papers.arxiv_2606_23949`)**: `posTargetThree`,
  `posTargetThree_pos`, `firstTwoBinaryPivots`, `evalTensor_stageOneBinaryHT_posTargetThree_neg`.
* **Root-side SVD transpose counterexample (`Papers.arxiv_2606_23949`)**: `literalRootFactor`,
  `literalRootFactor_def`, `literalEdgeFactor`, `literalEdgeFactor_of_isTreeParent`,
  `literalEdgeFactor_of_not_isTreeParent`, `literalStageOneBinaryHT`, `literalStageOneBinaryHT_def`,
  `skewTargetTwo`, `idBinaryPivots`, `skewSVD`,
  `evalTensor_literalStageOneBinaryHT_skew_eq_neg`, `evalTensor_stageOneBinaryHTOfSVD_skew_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* Section 2.1 (`\label{sec: HT}`, line 200): `posTargetThree`, `posTargetThree_pos`,
  `firstTwoBinaryPivots`, `evalTensor_stageOneBinaryHT_posTargetThree_neg`.
* Section 2.1 (line 186) & Appendix A (line 540): `literalRootFactor`, `literalEdgeFactor`,
  `literalStageOneBinaryHT`, `skewTargetTwo`, `evalTensor_literalStageOneBinaryHT_skew_eq_neg`,
  `evalTensor_stageOneBinaryHTOfSVD_skew_eq`.

## Formalization Notes

In `main.tex` (`arXiv:2606.23949v1`, Section 2.1 line 186 and
Appendix A line 540), for an edge `e = (q, v)` where `v` is the parent of `q` and
`Z_{(q, v)} = U \Sigma W^\top`, the text sets `A_{q \to v} = U` and `A_{v \to q} = \Sigma W^\top`
(and `A_{v \to q} = W^\top` when `q` is the parent of `v`), while using `(pivot × bond)` mode
products `(A_a \otimes A_b \otimes A_f) F_q = B_q` and
`A_q F_q = B_q`. Because every factor in `A_q` maps bond indices to
pivot indices (`Z_{(q, v)} = A_{q \to v} A_{v \to q}^\top`), the root-toward-leaf factor must be
`W \Sigma` (`D.V * D.sigmaMatrixᵀ`, and `D.V` when `q` is the parent of `v`) rather than the
un-transposed `\Sigma W^\top` (`D.sigmaMatrix * D.Vᵀ`). On `skewTargetTwo = [[0, 1], [-1, 0]]` with
identity pivots, `literalStageOneBinaryHT` produces `-skewTargetTwo ≠ skewTargetTwo`
(`evalTensor_literalStageOneBinaryHT_skew_eq_neg`), whereas `stageOneBinaryHTOfSVD` recovers
`skewTargetTwo` (`evalTensor_stageOneBinaryHTOfSVD_skew_eq`).
-/

public section

namespace Papers.arxiv_2606_23949

open TreeTensorNetwork
open scoped Matrix

/-! ### 1. Depth-One Binary Helpers and Strictly Positive Negative-Entry Witness -/

private lemma binaryTreeNode_one_cases (q : BinaryTreeNode 1) :
    q = binaryRoot 1 ∨ q = (binaryLeafEquiv 1).symm 0 ∨ q = (binaryLeafEquiv 1).symm 1 := by
  rcases q with ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
  interval_cases l
  · interval_cases k; exact Or.inl rfl
  · interval_cases k
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma mem_edgeSide_other_leaf {q v : BinaryTreeNode 1}
    (hadj : (completeBinaryTree 1).Adj q v)
    (hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q) (k : Fin 2)
    (hqk : q ≠ (binaryLeafEquiv 1).symm k) :
    ((binaryLeafEquiv 1).symm k).1 ∈ (completeBinaryTree 1).edgeSide v q := by
  rw [mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree 1) hadj.symm,
    ← (isTree_completeBinaryTree 1).compl_splitSide hadj, Set.mem_compl_iff]
  intro hm
  have hq0 : 0 < q.1.1 := by
    rcases binaryTreeNode_one_cases q with rfl | rfl | rfl
    · exact absurd hp (not_isTreeParent_root _ _ _)
    · decide
    · decide
  have hv_eq : v = binaryParent q hq0 := (isTreeParent_completeBinaryTree_iff hq0).mp hp
  rw [hv_eq, mem_splitSide_parent_iff hq0] at hm
  rcases binaryTreeNode_one_cases q with rfl | rfl | rfl
  · exact absurd hp (not_isTreeParent_root _ _ _)
  · fin_cases k
    · exact absurd rfl hqk
    · revert hm; decide
  · fin_cases k
    · revert hm; decide
    · exact absurd rfl hqk

private lemma depthOne_spliceSide_child {n r : ℕ}
    (piv : EdgePivots (completeBinaryTree 1) (isTree_completeBinaryTree 1)
      (binaryLeaves 1) (fun _ ↦ n) (fun _ ↦ r))
    {q v : BinaryTreeNode 1} (hadj : (completeBinaryTree 1).Adj q v)
    (hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q) (s t : Fin r) :
    let i' := spliceSide (isTree_completeBinaryTree 1) hadj
      (piv.pivots hadj s) (piv.pivots hadj.symm (Fin.cast (by simp) t))
    if hq : q = (binaryLeafEquiv 1).symm 0 then
      toDyadicIdx i' 0 = piv.pivots hadj s ⟨(binaryLeafEquiv 1).symm 0,
        hq ▸ (completeBinaryTree 1).self_mem_edgeSide q v⟩ ∧
      toDyadicIdx i' 1 = piv.pivots hadj.symm (Fin.cast (by simp) t)
        ⟨(binaryLeafEquiv 1).symm 1, mem_edgeSide_other_leaf hadj hp 1 (hq ▸ by decide)⟩
    else
      have hq1 : q = (binaryLeafEquiv 1).symm 1 := by
        rcases binaryTreeNode_one_cases q with rfl | rfl | rfl
        · exact absurd hp (not_isTreeParent_root _ _ _)
        · exact absurd rfl hq
        · rfl
      toDyadicIdx i' 0 = piv.pivots hadj.symm (Fin.cast (by simp) t)
        ⟨(binaryLeafEquiv 1).symm 0, mem_edgeSide_other_leaf hadj hp 0 (hq1 ▸ by decide)⟩ ∧
      toDyadicIdx i' 1 = piv.pivots hadj s ⟨(binaryLeafEquiv 1).symm 1,
        hq1 ▸ (completeBinaryTree 1).self_mem_edgeSide q v⟩ := by
  intro i'
  rcases binaryTreeNode_one_cases q with rfl | rfl | rfl
  · exact absurd hp (not_isTreeParent_root _ _ _)
  · rw [dite_eq_left rfl]
    refine ⟨?_, ?_⟩
    · have hm : ((binaryLeafEquiv 1).symm 0).1 ∈ (completeBinaryTree 1).edgeSide _ v :=
        (completeBinaryTree 1).self_mem_edgeSide _ v
      rw [toDyadicIdx_def]; exact spliceSide_of_mem (isTree_completeBinaryTree 1) hadj _ _ hm
    · have hm := (mem_edgeSide_swap_iff_notMem (isTree_completeBinaryTree 1) hadj).mp
        (mem_edgeSide_other_leaf hadj hp 1 (by decide))
      rw [toDyadicIdx_def]; exact spliceSide_of_notMem (isTree_completeBinaryTree 1) hadj _ _ hm
  · rw [dite_eq_right fun h ↦ absurd h (by decide)]
    refine ⟨?_, ?_⟩
    · have hm := (mem_edgeSide_swap_iff_notMem (isTree_completeBinaryTree 1) hadj).mp
        (mem_edgeSide_other_leaf hadj hp 0 (by decide))
      rw [toDyadicIdx_def]; exact spliceSide_of_notMem (isTree_completeBinaryTree 1) hadj _ _ hm
    · have hm : ((binaryLeafEquiv 1).symm 1).1 ∈ (completeBinaryTree 1).edgeSide _ v :=
        (completeBinaryTree 1).self_mem_edgeSide _ v
      rw [toDyadicIdx_def]; exact spliceSide_of_mem (isTree_completeBinaryTree 1) hadj _ _ hm

private noncomputable def mkDepthOneHT {n r : ℕ}
    (coreA coreB : Fin n → Fin r → ℝ) (coreR : Fin r → Fin r → ℝ) :
    CompleteBinaryHT 1 n (fun _ ↦ r) ℝ :=
  TreeTensor.ofCore fun q p β ↦
    if hq : q ∈ binaryLeaves 1 then
      let h0 : 0 < q.1.1 := by
        have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
      let γ := β ⟨s(binaryParent q h0, q), adj_binaryParent q h0, Sym2.mem_mk_right _ _⟩
      if q.2.1 = 0 then coreA (nodePhysEquivOfMem hq p) γ else coreB (nodePhysEquivOfMem hq p) γ
    else
      let h1 : q.1.1 < 1 := notMem_binaryLeaves_iff.mp hq
      let α := β ⟨s(q, binaryLeftChild q h1), adj_binaryLeftChild q h1, Sym2.mem_mk_left _ _⟩
      let β' := β ⟨s(q, binaryRightChild q h1), adj_binaryRightChild q h1, Sym2.mem_mk_left _ _⟩
      coreR α β'

private lemma core_mkDepthOneHT {n r : ℕ} (coreA coreB : Fin n → Fin r → ℝ)
    (coreR : Fin r → Fin r → ℝ) (q : BinaryTreeNode 1)
    (p : NodePhys (binaryLeaves 1) (fun _ ↦ n) q)
    (β : (e : (completeBinaryTree 1).incidenceSet q) → Fin r) :
    (mkDepthOneHT coreA coreB coreR).core q p β =
      if hq : q ∈ binaryLeaves 1 then
        let h0 : 0 < q.1.1 := by
          have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
        let γ := β ⟨s(binaryParent q h0, q), adj_binaryParent q h0, Sym2.mem_mk_right _ _⟩
        if q.2.1 = 0 then coreA (nodePhysEquivOfMem hq p) γ
        else coreB (nodePhysEquivOfMem hq p) γ
      else
        let h1 : q.1.1 < 1 := notMem_binaryLeaves_iff.mp hq
        let α := β ⟨s(q, binaryLeftChild q h1), adj_binaryLeftChild q h1, Sym2.mem_mk_left _ _⟩
        let β' := β ⟨s(q, binaryRightChild q h1), adj_binaryRightChild q h1, Sym2.mem_mk_left _ _⟩
        coreR α β' := by
  rw [mkDepthOneHT, TreeTensor.core_ofCore]

private lemma otherVertex_eq_of_eq_one {q w : BinaryTreeNode 1}
    (hw : (completeBinaryTree 1).Adj q w) (e : (completeBinaryTree 1).incidenceSet q)
    (he : e.1 = s(q, w)) : (otherVertex q e).1 = w := by
  let v : (completeBinaryTree 1).neighborSet q :=
    ⟨w, (SimpleGraph.mem_neighborSet (completeBinaryTree 1) q w).mpr hw⟩
  have he' : e = ⟨(incidentEdge q v).1,
      (completeBinaryTree 1).mem_incidence_iff_neighbor.mpr v.2⟩ := Subtype.ext he
  rw [he']; exact congrArg Subtype.val (otherVertex_incidentEdge q v)

private lemma evalTensor_mkDepthOneHT {n r : ℕ}
    (coreA coreB : Fin n → Fin r → ℝ) (coreR : Fin r → Fin r → ℝ) (i : Fin (2 ^ 1) → Fin n) :
    (mkDepthOneHT coreA coreB coreR).evalTensor i =
      ∑ α : Fin r, ∑ β : Fin r, coreA (i 0) α * coreB (i 1) β * coreR α β := by
  let C := mkDepthOneHT coreA coreB coreR
  have ha : binaryLeftChild (binaryRoot 1) (by rw [binaryRoot_level]; decide) ∈ binaryLeaves 1 :=
    mem_binaryLeaves_iff.mpr rfl
  have hb : binaryRightChild (binaryRoot 1) (by rw [binaryRoot_level]; decide) ∈ binaryLeaves 1 :=
    mem_binaryLeaves_iff.mpr rfl
  rw [C.root_node_factorization (by decide)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [C.subtreeEval_leaf (by decide) ha i α, C.subtreeEval_leaf (by decide) hb i β]
  have hca : C.leafCore _ (by decide) ha (i 0) α = coreA (i 0) α := by
    rw [CompleteBinaryHT.leafCore_def, TreeTensor.extSlice_apply]
    dsimp only [C]; rw [core_mkDepthOneHT, dite_eq_left ha]
    simp [Equiv.apply_symm_apply, binaryLeftChild_idx]
  have hcb : C.leafCore _ (by decide) hb (i 1) β = coreB (i 1) β := by
    rw [CompleteBinaryHT.leafCore_def, TreeTensor.extSlice_apply]
    dsimp only [C]; rw [core_mkDepthOneHT, dite_eq_left hb]
    simp [Equiv.apply_symm_apply, binaryRightChild_idx]
  have hcr : C.rootCore (by decide) α β = coreR α β := by
    have hnot : binaryRoot 1 ∉ binaryLeaves 1 := by rw [notMem_binaryLeaves_iff]; decide
    rw [CompleteBinaryHT.rootCore_def, TreeTensor.intSlice_apply]
    dsimp only [C]; rw [core_mkDepthOneHT, dite_eq_right fun h ↦ (hnot h).elim]
    have hlt : (binaryRoot 1).1.1 < 1 := notMem_binaryLeaves_iff.mp hnot
    let eL : (completeBinaryTree 1).incidenceSet (binaryRoot 1) :=
      ⟨s(binaryRoot 1, binaryLeftChild (binaryRoot 1) hlt),
        adj_binaryLeftChild _ hlt, Sym2.mem_mk_left _ _⟩
    let eR : (completeBinaryTree 1).incidenceSet (binaryRoot 1) :=
      ⟨s(binaryRoot 1, binaryRightChild (binaryRoot 1) hlt),
        adj_binaryRightChild _ hlt, Sym2.mem_mk_left _ _⟩
    have hov_l : (otherVertex (binaryRoot 1) eL).1 = binaryLeftChild (binaryRoot 1) hlt :=
      otherVertex_eq_of_eq_one (adj_binaryLeftChild (binaryRoot 1) hlt) eL rfl
    have hov_r : (otherVertex (binaryRoot 1) eR).1 = binaryRightChild (binaryRoot 1) hlt :=
      otherVertex_eq_of_eq_one (adj_binaryRightChild (binaryRoot 1) hlt) eR rfl
    have hl : (CompleteBinaryHT.rootBond (rank := fun _ ↦ r)
        (by decide) α β eL).1 = α.1 := by
      have h := CompleteBinaryHT.rootBond_of_left (rank := fun _ ↦ r)
        (by decide) α β (e := eL) hov_l
      exact (congrArg Fin.val h).trans (Fin.val_cast _ _)
    have hr : (CompleteBinaryHT.rootBond (rank := fun _ ↦ r)
        (by decide) α β eR).1 = β.1 := by
      have h := CompleteBinaryHT.rootBond_of_right (rank := fun _ ↦ r)
        (by decide) α β (e := eR) hov_r
      exact (congrArg Fin.val h).trans (Fin.val_cast _ _)
    exact congrArg₂ coreR (Fin.ext hl) (Fin.ext hr)
  have hia : binaryLeafEquiv 1 ⟨_, ha⟩ = 0 := by
    rw [Fin.ext_iff, binaryLeafEquiv_apply_val]; rfl
  have hib : binaryLeafEquiv 1 ⟨_, hb⟩ = 1 := by
    rw [Fin.ext_iff, binaryLeafEquiv_apply_val]; rfl
  rw [hia, hib, hca, hcb, hcr]

private lemma leaf_incidence_unique (k : Fin 2)
    (e : (completeBinaryTree 1).incidenceSet ((binaryLeafEquiv 1).symm k).1) :
    e = ⟨s(binaryParent ((binaryLeafEquiv 1).symm k).1 (by fin_cases k <;> decide),
      ((binaryLeafEquiv 1).symm k).1),
      adj_binaryParent _ (by fin_cases k <;> decide), Sym2.mem_mk_right _ _⟩ := by
  let qk := ((binaryLeafEquiv 1).symm k).1
  have hk : qk ∈ binaryLeaves 1 := ((binaryLeafEquiv 1).symm k).2
  have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree 1) qk
    (otherVertex qk e).1).mpr (otherVertex qk e).2
  rw [neighborFinset_leaf (by decide) hk, Finset.mem_singleton] at hw
  apply Subtype.ext
  rw [← incidentEdge_otherVertex qk e, incidentEdge_val, hw, Sym2.eq_swap]

section SignedNegativeEntryWitness

/-- Strictly positive `3 × 3` target tensor on `Fin (2 ^ 1) → Fin 3` given by
`[[1, 1, 3], [1, 2, 1], [1, 4, 1]]`. -/
def posTargetThree (i : Fin (2 ^ 1) → Fin 3) : ℝ :=
  ![![1, 1, 3], ![1, 2, 1], ![1, 4, 1]] (i 0) (i 1)

/-- Every entry of `posTargetThree` is strictly positive (`≥ 1 > 0`). -/
theorem posTargetThree_pos (i : Fin (2 ^ 1) → Fin 3) : 0 < posTargetThree i := by
  dsimp only [posTargetThree]
  generalize hi0 : i 0 = a; generalize hi1 : i 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- Rank-2 pivot selection `{0, 1}` on both leaves of `completeBinaryTree 1` with physical
dimension `3`. -/
noncomputable def firstTwoBinaryPivots :
    EdgePivots (completeBinaryTree 1) (isTree_completeBinaryTree 1)
      (binaryLeaves 1) (fun _ ↦ 3) (fun _ ↦ 2) where
  pivots _ s _ := s.castSucc

private noncomputable def signedWitnessTrueHT : CompleteBinaryHT 1 3 (fun _ ↦ 2) ℝ :=
  mkDepthOneHT
    (fun s α ↦ ![![(1 : ℝ), 1], ![1, 2], ![1, 4]] s α)
    (fun s β ↦ ![![(1 : ℝ), 0], ![0, 1], ![5, -2]] s β)
    (fun α β ↦ if α = β then 1 else 0)

private lemma evalTensor_signedWitnessTrueHT (i : Fin (2 ^ 1) → Fin 3) :
    signedWitnessTrueHT.evalTensor i =
      ![![(1 : ℝ), 1, 3], ![1, 2, 1], ![1, 4, -3]] (i 0) (i 1) := by
  rw [signedWitnessTrueHT, evalTensor_mkDepthOneHT]
  simp only [Fin.sum_univ_two]
  generalize hi0 : i 0 = a; generalize hi1 : i 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

private lemma signedWitnessTrueHT_eqOn_pivots {i : Fin (2 ^ 1) → Fin 3}
    (h : i 0 ≠ 2 ∨ i 1 ≠ 2) :
    posTargetThree i = signedWitnessTrueHT.evalTensor i := by
  rw [evalTensor_signedWitnessTrueHT]
  dsimp only [posTargetThree]
  generalize hi0 : i 0 = a; generalize hi1 : i 1 = b
  fin_cases a <;> fin_cases b <;> simp_all

private lemma pivotSkeleton_signedWitnessTrueHT_child {q v : BinaryTreeNode 1}
    (hadj : (completeBinaryTree 1).Adj q v)
    (hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q) :
    pivotSkeleton signedWitnessTrueHT.eval firstTwoBinaryPivots hadj =
      Matrix.of ![![1, 1], ![1, 2]] := by
  ext s t
  rw [pivotSkeleton_apply, ← evalTensor_comp_binaryLeafEquiv signedWitnessTrueHT]
  dsimp only [Matrix.of_apply]
  rw [evalTensor_signedWitnessTrueHT]
  have hgl := depthOne_spliceSide_child firstTwoBinaryPivots hadj hp s t
  split_ifs at hgl with hq
  · rw [hgl.1, hgl.2]; dsimp only [firstTwoBinaryPivots]; fin_cases s <;> fin_cases t <;> norm_num
  · rw [hgl.1, hgl.2]; dsimp only [firstTwoBinaryPivots]; fin_cases s <;> fin_cases t <;> norm_num

/-- **Signed Non-Pivot Negative-Entry Witness**: although `posTargetThree` is strictly positive
everywhere on `Fin 2 → Fin 3`, its rank-2 Stage-1 interpolant on pivots `{0, 1} × {0, 1}` evaluates
at `(2, 2)` to `-3 < 0`. -/
theorem evalTensor_stageOneBinaryHT_posTargetThree_neg :
    (stageOneBinaryHT posTargetThree firstTwoBinaryPivots).evalTensor ![2, 2] = -3 ∧
      (stageOneBinaryHT posTargetThree firstTwoBinaryPivots).evalTensor ![2, 2] < 0 := by
  have hskel_eq : ∀ {u v : BinaryTreeNode 1} (hadj : (completeBinaryTree 1).Adj u v),
      pivotSkeleton (fun i' ↦ posTargetThree (toDyadicIdx i')) firstTwoBinaryPivots hadj =
        pivotSkeleton signedWitnessTrueHT.eval firstTwoBinaryPivots hadj := by
    intro u v hadj; ext s t
    rw [pivotSkeleton_apply, pivotSkeleton_apply,
      ← evalTensor_comp_binaryLeafEquiv signedWitnessTrueHT]
    refine signedWitnessTrueHT_eqOn_pivots (Or.inl ?_)
    by_cases hm : ((binaryLeafEquiv 1).symm 0).1 ∈ (completeBinaryTree 1).edgeSide u v
    · rw [toDyadicIdx_def, spliceSide_of_mem (isTree_completeBinaryTree 1) hadj _ _ hm]
      dsimp only [firstTwoBinaryPivots]; fin_cases s <;> decide
    · rw [toDyadicIdx_def, spliceSide_of_notMem (isTree_completeBinaryTree 1) hadj _ _ hm]
      dsimp only [firstTwoBinaryPivots]; fin_cases t <;> simp [Fin.ext_iff]
  have hrhs_eq : ttnPivotRHS (fun i' ↦ posTargetThree (toDyadicIdx i')) firstTwoBinaryPivots =
      ttnPivotRHS signedWitnessTrueHT.eval firstTwoBinaryPivots := by
    funext q p α; rw [ttnPivotRHS_apply, ttnPivotRHS_apply,
      ← evalTensor_comp_binaryLeafEquiv signedWitnessTrueHT]
    by_cases hq0 : q = (binaryLeafEquiv 1).symm 0
    · refine signedWitnessTrueHT_eqOn_pivots (Or.inr ?_)
      have hne : ((binaryLeafEquiv 1).symm 1).1 ≠ q := by
        rw [hq0]; intro h; exact absurd (congrArg (fun z : BinaryTreeNode 1 ↦ z.2.1) h) (by decide)
      obtain ⟨v, hv, -⟩ := existsUnique_neighbor_mem_edgeSide (isTree_completeBinaryTree 1) hne
      rw [toDyadicIdx_def]
      rw [glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1)
        (fun _ ↦ 3) firstTwoBinaryPivots q p α v ⟨(binaryLeafEquiv 1).symm 1, hv⟩]
      dsimp only [firstTwoBinaryPivots]; generalize hidx : Fin.cast _ (α _) = idx
      fin_cases idx <;> decide
    · refine signedWitnessTrueHT_eqOn_pivots (Or.inl ?_)
      obtain ⟨v, hv, -⟩ :=
        existsUnique_neighbor_mem_edgeSide (isTree_completeBinaryTree 1) (Ne.symm hq0)
      rw [toDyadicIdx_def]
      rw [glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1)
        (fun _ ↦ 3) firstTwoBinaryPivots q p α v ⟨(binaryLeafEquiv 1).symm 0, hv⟩]
      dsimp only [firstTwoBinaryPivots]; generalize hidx : Fin.cast _ (α _) = idx
      fin_cases idx <;> decide
  have hcf : ∀ {u v} (h : (completeBinaryTree 1).Adj u v),
      canonicalEdgeFactor (isTree_completeBinaryTree 1) (binaryRoot 1)
        (fun i' ↦ posTargetThree (toDyadicIdx i')) firstTwoBinaryPivots h =
      canonicalEdgeFactor (isTree_completeBinaryTree 1) (binaryRoot 1)
        signedWitnessTrueHT.eval firstTwoBinaryPivots h := by
    intro u v h
    rw [canonicalEdgeFactor_def, canonicalEdgeFactor_def]
    exact svdEdgeFactor_congr (isTree_completeBinaryTree 1) (binaryRoot 1)
      (fun h' ↦ congrArg Matrix.canonicalFullSVD (hskel_eq h')) h
  have hnet_eq : stageOneBinaryHT posTargetThree firstTwoBinaryPivots =
      stageOneBinaryHT signedWitnessTrueHT.evalTensor firstTwoBinaryPivots := by
    refine TreeTensor.core_ext fun q p β ↦ ?_
    rw [stageOneBinaryHT_def, stageOneTTN_def, core_stageOneTTNOfEdgeFactors,
      stageOneBinaryHT_def, stageOneTTN_def, core_stageOneTTNOfEdgeFactors,
      evalTensor_comp_binaryLeafEquiv signedWitnessTrueHT]
    refine congrFun (congrArg₂ Matrix.multilinearContract ?_ (congrFun (congrFun hrhs_eq q) p)) β
    funext e; simp only [edgeGaugeMatrixByDir_apply, hcf]
  have hdet : ∀ {u v : BinaryTreeNode 1} (h : (completeBinaryTree 1).Adj u v),
      IsUnit (pivotSkeleton signedWitnessTrueHT.eval firstTwoBinaryPivots h).det := by
    intro u v h
    have hp := isTreeParent_iff_not_symm (isTree_completeBinaryTree 1) (binaryRoot 1) h
    by_cases hvu : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v u
    · rw [pivotSkeleton_signedWitnessTrueHT_child h hvu]
      exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
    · have htr := transpose_pivotSkeleton signedWitnessTrueHT.eval firstTwoBinaryPivots h.symm
      rw [pivotSkeleton_signedWitnessTrueHT_child h.symm (hp.mpr hvu)] at htr
      have hmat : pivotSkeleton signedWitnessTrueHT.eval firstTwoBinaryPivots h =
          (Matrix.of ![![(1 : ℝ), 1], ![1, 2]])ᵀ := by
        ext s t; simpa [Matrix.reindex_apply] using (congrFun (congrFun htr s) t).symm
      rw [hmat, Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
  have hrec := congr_fun
    (evalTensor_stageOneBinaryHT_eq signedWitnessTrueHT firstTwoBinaryPivots hdet) ![2, 2]
  rw [hnet_eq, hrec, evalTensor_signedWitnessTrueHT]; norm_num

end SignedNegativeEntryWitness

/-! ### 2. Compile-Checked Counterexample for Root-Side SVD Transpose Discrepancy -/

section TransposeErrataCounterexample

/-- Un-transposed root-side factor `D.sigmaMatrix * D.Vᵀ` (`\Sigma W^\top`), contrasting with the
consistent `(pivot × bond)` factor `svdRootFactor D = D.V * D.sigmaMatrixᵀ` (`W \Sigma`). -/
def literalRootFactor {r : ℕ} (D : Matrix.FullSVD r r) : Matrix (Fin r) (Fin r) ℝ :=
  D.sigmaMatrix * D.Vᵀ

/-- Definitional expansion of `literalRootFactor`. -/
theorem literalRootFactor_def {r : ℕ} (D : Matrix.FullSVD r r) :
    literalRootFactor D = D.sigmaMatrix * D.Vᵀ := by rfl

/-- Edge factor assignment using the un-transposed `literalRootFactor` on the root side. -/
noncomputable def literalEdgeFactor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r₀ : V)
    {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) :
    Matrix (Fin (rank ⟨s(u, v), hadj⟩)) (Fin (rank ⟨s(u, v), hadj⟩)) ℝ := by
  classical
  exact if isTreeParent hT r₀ v u then svdLeafFactor (svd hadj)
    else
      let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
        (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
      (literalRootFactor (svd hadj.symm)).reindex iso iso

/-- Reduction of `literalEdgeFactor` on a leaf-toward-parent edge (`isTreeParent hT r₀ v u`). -/
theorem literalEdgeFactor_of_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) (hp : isTreeParent hT r₀ v u) :
    literalEdgeFactor hT r₀ svd hadj = svdLeafFactor (svd hadj) := by
  dsimp only [literalEdgeFactor]; exact ite_eq_left hp

/-- Reduction of `literalEdgeFactor` on a parent-toward-leaf edge (`¬ isTreeParent hT r₀ v u`). -/
theorem literalEdgeFactor_of_not_isTreeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r₀ : V) {rank : T.edgeSet → ℕ}
    (svd : ∀ {q v : V} (hadj : T.Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩))
    {u v : V} (hadj : T.Adj u v) (hnp : ¬ isTreeParent hT r₀ v u) :
    literalEdgeFactor hT r₀ svd hadj =
      let iso := finCongr (congrArg rank (Subtype.ext Sym2.eq_swap :
        (⟨s(v, u), hadj.symm⟩ : T.edgeSet) = ⟨s(u, v), hadj⟩))
      (literalRootFactor (svd hadj.symm)).reindex iso iso := by
  dsimp only [literalEdgeFactor]; exact ite_eq_right fun h ↦ (hnp h).elim

/-- Stage-1 `CompleteBinaryHT` assembly using `literalEdgeFactor`. -/
noncomputable def literalStageOneBinaryHT {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)) :
    CompleteBinaryHT L n rank ℝ :=
  stageOneTTNOfEdgeFactors (fun i' ↦ P (toDyadicIdx i')) piv
    (literalEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd)

/-- Definitional expansion of `literalStageOneBinaryHT`. -/
theorem literalStageOneBinaryHT_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (P : (Fin (2 ^ L) → Fin n) → ℝ)
    (piv : EdgePivots (completeBinaryTree L) (isTree_completeBinaryTree L)
      (binaryLeaves L) (fun _ ↦ n) rank)
    (svd : ∀ {q v : BinaryTreeNode L} (hadj : (completeBinaryTree L).Adj q v),
      Matrix.FullSVD (rank ⟨s(q, v), hadj⟩) (rank ⟨s(q, v), hadj⟩)) :
    literalStageOneBinaryHT P piv svd =
      stageOneTTNOfEdgeFactors (fun i' ↦ P (toDyadicIdx i')) piv
        (literalEdgeFactor (isTree_completeBinaryTree L) (binaryRoot L) svd) := by rfl

/-- Skew-symmetric `2 × 2` target tensor `P = [[0, 1], [-1, 0]]` on `Fin (2 ^ 1) → Fin 2`. -/
def skewTargetTwo (i : Fin (2 ^ 1) → Fin 2) : ℝ :=
  ![![0, 1], ![-1, 0]] (i 0) (i 1)

/-- Identity pivot selection on both leaves of `completeBinaryTree 1` with physical dimension `2`.
-/
noncomputable def idBinaryPivots :
    EdgePivots (completeBinaryTree 1) (isTree_completeBinaryTree 1)
      (binaryLeaves 1) (fun _ ↦ 2) (fun _ ↦ 2) where
  pivots _ s _ := s

/-- Explicit full SVD family for `skewTargetTwo` with orthogonal `U`, `s = ![1, 1]`, and orthogonal
`V` (`U₀ = I, V₀ = J` on leaf `0` and `U₁ = J, V₁ = I` on leaf `1`, where `J = !![0, -1; 1, 0]`).
-/
def skewSVD {q v : BinaryTreeNode 1} (_ : (completeBinaryTree 1).Adj q v) : Matrix.FullSVD 2 2 where
  U := if q = (binaryLeafEquiv 1).symm 0 then 1 else Matrix.of ![![0, -1], ![1, 0]]
  s := ![1, 1]
  V := if q = (binaryLeafEquiv 1).symm 0 then Matrix.of ![![0, -1], ![1, 0]] else 1

private lemma pivotSkeleton_skewTargetTwo_child {q v : BinaryTreeNode 1}
    (hadj : (completeBinaryTree 1).Adj q v)
    (hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q) :
    pivotSkeleton (fun i' ↦ skewTargetTwo (toDyadicIdx i')) idBinaryPivots hadj =
      if q = (binaryLeafEquiv 1).symm 0 then Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
      else Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
  ext s t; rw [pivotSkeleton_apply]
  have hgl := depthOne_spliceSide_child idBinaryPivots hadj hp s t
  dsimp only [skewTargetTwo]
  split_ifs at hgl with hq
  · rw [ite_eq_left hq, hgl.1, hgl.2]; dsimp only [idBinaryPivots, Matrix.of_apply]
    fin_cases s <;> fin_cases t <;> rfl
  · rw [ite_eq_right fun h ↦ (hq h).elim, hgl.1, hgl.2]
    dsimp only [idBinaryPivots, Matrix.of_apply]; fin_cases s <;> fin_cases t <;> rfl

private lemma skewSVD_sigmaMatrix {q v : BinaryTreeNode 1} (h : (completeBinaryTree 1).Adj q v) :
    (skewSVD h).sigmaMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.sigmaMatrix_apply, skewSVD]

private lemma skewSVD_isFullSVD {q v : BinaryTreeNode 1}
    (hadj : (completeBinaryTree 1).Adj q v)
    (hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q) :
    (skewSVD hadj).IsFullSVD (pivotSkeleton (fun i' ↦ skewTargetTwo (toDyadicIdx i'))
      idBinaryPivots hadj) := by
  rw [pivotSkeleton_skewTargetTwo_child hadj hp, Matrix.FullSVD.isFullSVD_iff]
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num [skewSVD],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [skewSVD], ?_⟩
  · dsimp only [skewSVD]
    by_cases hq : q = (binaryLeafEquiv 1).symm 0
    · rw [ite_eq_left hq, Matrix.mem_orthogonalGroup_iff]
      simp
    · rw [ite_eq_right fun h ↦ (hq h).elim, Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp only [skewSVD]
    by_cases hq : q = (binaryLeafEquiv 1).symm 0
    · rw [ite_eq_left hq, Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [ite_eq_right fun h ↦ (hq h).elim, Matrix.mem_orthogonalGroup_iff]
      simp
  · ext s t; rw [Matrix.FullSVD.eval_def, skewSVD_sigmaMatrix, Matrix.mul_one]
    dsimp only [skewSVD]
    by_cases hq : q = (binaryLeafEquiv 1).symm 0
    · rw [ite_eq_left hq]; fin_cases s <;> fin_cases t <;> simp [hq]
    · rw [ite_eq_right fun h ↦ (hq h).elim]; fin_cases s <;> fin_cases t <;> simp [hq]

private noncomputable def skewRankTwoHT : CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ :=
  mkDepthOneHT
    (fun s α ↦ if s = α then 1 else 0)
    (fun s β ↦ if s = β then 1 else 0)
    (fun α β ↦ ![![(0 : ℝ), 1], ![-1, 0]] α β)

private lemma evalTensor_skewRankTwoHT : skewRankTwoHT.evalTensor = skewTargetTwo := by
  ext i; rw [skewRankTwoHT, evalTensor_mkDepthOneHT]
  simp only [Fin.sum_univ_two, skewTargetTwo]
  generalize hi0 : i 0 = a; generalize hi1 : i 1 = b; fin_cases a <;> fin_cases b <;> norm_num

/-- **Repaired Recovery on Skew-Symmetric Tensor**: using the consistent `(pivot × bond)` factor
`svdRootFactor D = D.V * D.sigmaMatrixᵀ`, `stageOneBinaryHTOfSVD` recovers `skewTargetTwo`
identically. -/
theorem evalTensor_stageOneBinaryHTOfSVD_skew_eq :
    (stageOneBinaryHTOfSVD (rank := fun _ ↦ 2) skewTargetTwo idBinaryPivots
      (fun {q v} h ↦ skewSVD (q := q) (v := v) h)).evalTensor = skewTargetTwo := by
  have hfull : ∀ {q v : BinaryTreeNode 1} (h' : (completeBinaryTree 1).Adj q v),
      isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v q →
      (skewSVD h').IsFullSVD (pivotSkeleton skewRankTwoHT.eval idBinaryPivots h') := by
    intro q v h' hp'
    rw [← evalTensor_comp_binaryLeafEquiv skewRankTwoHT, evalTensor_skewRankTwoHT]
    exact skewSVD_isFullSVD h' hp'
  have hdet : ∀ {u v : BinaryTreeNode 1} (h : (completeBinaryTree 1).Adj u v),
      IsUnit (pivotSkeleton skewRankTwoHT.eval idBinaryPivots h).det := by
    intro u v h
    rw [← evalTensor_comp_binaryLeafEquiv skewRankTwoHT, evalTensor_skewRankTwoHT]
    have hp := isTreeParent_iff_not_symm (isTree_completeBinaryTree 1) (binaryRoot 1) h
    by_cases hvu : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v u
    · rw [pivotSkeleton_skewTargetTwo_child h hvu]
      by_cases hu : u = (binaryLeafEquiv 1).symm 0
      · rw [ite_eq_left hu]; exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
      · rw [ite_eq_right fun h' ↦ (hu h').elim]
        exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
    · have htr := transpose_pivotSkeleton (fun i' ↦ skewTargetTwo (toDyadicIdx i'))
        idBinaryPivots h.symm
      rw [pivotSkeleton_skewTargetTwo_child h.symm (hp.mpr hvu)] at htr
      by_cases hv : v = (binaryLeafEquiv 1).symm 0
      · rw [ite_eq_left hv] at htr
        have hmat : pivotSkeleton (fun i' ↦ skewTargetTwo (toDyadicIdx i')) idBinaryPivots h =
            (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]])ᵀ := by
          ext a b; simpa [Matrix.reindex_apply] using (congrFun (congrFun htr a) b).symm
        rw [hmat, Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
      · rw [ite_eq_right fun h' ↦ (hv h').elim] at htr
        have hmat : pivotSkeleton (fun i' ↦ skewTargetTwo (toDyadicIdx i')) idBinaryPivots h =
            (Matrix.of ![![(0 : ℝ), -1], ![1, 0]])ᵀ := by
          ext a b; simpa [Matrix.reindex_apply] using (congrFun (congrFun htr a) b).symm
        rw [hmat, Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
  have h1 := evalTensor_stageOneBinaryHTOfSVD_eq skewRankTwoHT idBinaryPivots
    (fun {q v} h ↦ skewSVD (q := q) (v := v) h) hfull hdet
  rw [← evalTensor_skewRankTwoHT]
  exact h1.2.2.2

private noncomputable def negSkewRankTwoHT : CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ :=
  mkDepthOneHT
    (fun s α ↦ if s = α then -1 else 0)
    (fun s β ↦ ![![(0 : ℝ), -1], ![1, 0]] s β)
    (fun α β ↦ if α = β then 1 else 0)

private noncomputable def literalSkewEdgeFactor {u v : BinaryTreeNode 1}
    (h : (completeBinaryTree 1).Adj u v) : Matrix (Fin 2) (Fin 2) ℝ :=
  literalEdgeFactor (rank := fun _ ↦ 2) (isTree_completeBinaryTree 1) (binaryRoot 1)
    (fun {q w} h' ↦ skewSVD (q := q) (v := w) h') h

private lemma binaryParent_eq_root {q : BinaryTreeNode 1} (hq : q ∈ binaryLeaves 1) :
    binaryParent q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega) =
      binaryRoot 1 := by
  have hm := mem_binaryLeaves_iff.mp hq
  exact eq_binaryRoot_iff.mpr (by simp [binaryParent_level, congrArg Fin.val hm])

private lemma leaf_stageOne_skew_eq (k : Fin 2)
    (p : NodePhys (binaryLeaves 1) (fun _ ↦ 2) ((binaryLeafEquiv 1).symm k).1)
    (α : ((completeBinaryTree 1).incidenceSet ((binaryLeafEquiv 1).symm k).1) → Fin 2) :
    let qk := ((binaryLeafEquiv 1).symm k).1
    Matrix.multilinearContract (edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor qk)
        (negSkewRankTwoHT.core qk p) α =
      ttnPivotRHS (fun i' ↦ skewTargetTwo (toDyadicIdx i')) idBinaryPivots qk p α := by
  intro qk
  rw [Matrix.multilinearContract_apply, ttnPivotRHS_apply]
  have hk : qk ∈ binaryLeaves 1 := ((binaryLeafEquiv 1).symm k).2
  have h0_pos : 0 < qk.1.1 := by fin_cases k <;> decide
  let e0 : (completeBinaryTree 1).incidenceSet qk :=
    ⟨s(binaryParent qk h0_pos, qk), adj_binaryParent qk h0_pos, Sym2.mem_mk_right _ _⟩
  have huniv : ∀ e : (completeBinaryTree 1).incidenceSet qk, e = e0 := leaf_incidence_unique k
  have hsum : (∑ β : (completeBinaryTree 1).incidenceSet qk → Fin 2,
      (∏ e, edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor qk e (α e) (β e)) *
        negSkewRankTwoHT.core qk p β) =
      ∑ γ : Fin 2,
        edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor qk e0 (α e0) γ *
          negSkewRankTwoHT.core qk p (fun _ ↦ γ) := by
    let eqv : ((completeBinaryTree 1).incidenceSet qk → Fin 2) ≃ Fin 2 :=
      { toFun := fun β ↦ β e0, invFun := fun γ _ ↦ γ,
        left_inv := fun β ↦ funext fun e ↦ by rw [huniv e], right_inv := fun _ ↦ rfl }
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (eqv.sum_comp (fun γ ↦
      edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor qk e0 (α e0) γ *
        negSkewRankTwoHT.core qk p (fun _ ↦ γ)))
    rw [Finset.prod_eq_single e0 (fun e _ he ↦ absurd (huniv e) he)
      (fun h ↦ absurd (Finset.mem_univ e0) h)]
    exact congrArg (edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor qk e0
        (α e0) (eqv β) * ·)
      (congrArg (negSkewRankTwoHT.core qk p) (funext fun e ↦ by simp [eqv, huniv e]))
  rw [hsum]
  have hov : (otherVertex qk e0).1 = binaryRoot 1 := by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree 1) qk
      (otherVertex qk e0).1).mpr (otherVertex qk e0).2
    rw [neighborFinset_leaf (by decide) hk, Finset.mem_singleton] at hw
    exact hw.trans (binaryParent_eq_root hk)
  have hnp : ¬ isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) qk
      (otherVertex qk e0).1 := by
    rw [hov]; exact not_isTreeParent_root _ _ _
  have hself : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
      idBinaryPivots qk p α ((binaryLeafEquiv 1).symm k) = nodePhysEquivOfMem hk p :=
    glueNodeExtIdx_of_self (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
      idBinaryPivots hk p α
  simp_rw [negSkewRankTwoHT, core_mkDepthOneHT, dite_eq_left hk, edgeGaugeMatrixByDir_apply]
  dsimp only [literalSkewEdgeFactor]; rw [literalEdgeFactor_of_not_isTreeParent _ _ _ _ hnp]
  simp_rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp only [skewTargetTwo]; rw [toDyadicIdx_def, toDyadicIdx_def]
  have hpar_eq : binaryParent qk h0_pos = binaryRoot 1 := binaryParent_eq_root hk
  have hadj_rt : (completeBinaryTree 1).Adj qk (binaryRoot 1) :=
    hpar_eq ▸ (adj_binaryParent qk h0_pos).symm
  let v_rt : (completeBinaryTree 1).neighborSet qk := ⟨binaryRoot 1, hadj_rt⟩
  have he_rt : (incidenceEquivNeighbor qk).symm v_rt = e0 := huniv _
  have hrt_pa : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) (binaryRoot 1) qk := by
    convert isTreeParent_binaryParent qk h0_pos using 1; exact hpar_eq.symm
  fin_cases k
  · have hother : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α ((binaryLeafEquiv 1).symm 1) = α e0 := by
      have hm : ((binaryLeafEquiv 1).symm 1).1 ∈
          (completeBinaryTree 1).edgeSide (binaryRoot 1) qk :=
        mem_edgeSide_other_leaf hadj_rt hrt_pa 1 (by decide)
      rw [glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α v_rt ⟨(binaryLeafEquiv 1).symm 1, hm⟩]
      dsimp only [idBinaryPivots]; exact congrArg α he_rt
    have hself' : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α ((binaryLeafEquiv 1).symm 0) = nodePhysEquivOfMem hk p := hself
    have hqk0 : qk = (binaryLeafEquiv 1).symm 0 := rfl
    have hqk0' : qk.2.1 = 0 := rfl
    rw [hself', hother]
    generalize nodePhysEquivOfMem hk p = s; generalize α e0 = g
    fin_cases s <;> fin_cases g <;>
      simp [Fin.sum_univ_two, literalRootFactor_def, skewSVD, Matrix.mul_apply,
        Matrix.FullSVD.sigmaMatrix_apply, hqk0, hqk0']
  · have hother : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α ((binaryLeafEquiv 1).symm 0) = α e0 := by
      have hm : ((binaryLeafEquiv 1).symm 0).1 ∈
          (completeBinaryTree 1).edgeSide (binaryRoot 1) qk :=
        mem_edgeSide_other_leaf hadj_rt hrt_pa 0 (by decide)
      rw [glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α v_rt ⟨(binaryLeafEquiv 1).symm 0, hm⟩]
      dsimp only [idBinaryPivots]; exact congrArg α he_rt
    have hself' : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
        idBinaryPivots qk p α ((binaryLeafEquiv 1).symm 1) = nodePhysEquivOfMem hk p := hself
    have hqk1 : qk ≠ (binaryLeafEquiv 1).symm 0 := by decide
    have hqk1' : qk.2.1 ≠ 0 := by decide
    rw [hother, hself']
    generalize nodePhysEquivOfMem hk p = s; generalize α e0 = g
    fin_cases s <;> fin_cases g <;>
      simp [Fin.sum_univ_two, literalRootFactor_def, skewSVD, Matrix.mul_apply,
        Matrix.FullSVD.sigmaMatrix_apply, hqk1, hqk1']

/-- **Errata Counterexample (`Σ Wᵀ` vs `W Σ`)**: using the un-transposed `literalRootFactor D =
D.sigmaMatrix * D.Vᵀ` on `skewTargetTwo` with `idBinaryPivots` and `skewSVD` produces
`\tilde{P} = -P ≠ P`. -/
theorem evalTensor_literalStageOneBinaryHT_skew_eq_neg :
    (literalStageOneBinaryHT (rank := fun _ ↦ 2) skewTargetTwo idBinaryPivots
        (fun {q v} h ↦ skewSVD (q := q) (v := v) h)).evalTensor = -skewTargetTwo ∧
      (literalStageOneBinaryHT (rank := fun _ ↦ 2) skewTargetTwo idBinaryPivots
        (fun {q v} h ↦ skewSVD (q := q) (v := v) h)).evalTensor ≠ skewTargetTwo := by
  have heval_neg : negSkewRankTwoHT.evalTensor = -skewTargetTwo := by
    ext i; rw [negSkewRankTwoHT, evalTensor_mkDepthOneHT]
    simp only [Fin.sum_univ_two, skewTargetTwo, Pi.neg_apply]
    generalize hi0 : i 0 = a; generalize hi1 : i 1 = b; fin_cases a <;> fin_cases b <;> norm_num
  have hlit : literalStageOneBinaryHT (rank := fun _ ↦ 2) skewTargetTwo idBinaryPivots
      (fun {q v} h ↦ skewSVD (q := q) (v := v) h) = negSkewRankTwoHT := by
    have hA_unit : ∀ {u v : BinaryTreeNode 1} (h : (completeBinaryTree 1).Adj u v),
        IsUnit (literalSkewEdgeFactor h).det := by
      intro u v h; dsimp only [literalSkewEdgeFactor]
      by_cases hp : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) v u
      · rw [literalEdgeFactor_of_isTreeParent _ _ _ h hp, svdLeafFactor_def]
        dsimp only [skewSVD]
        by_cases hu : u = (binaryLeafEquiv 1).symm 0
        · rw [ite_eq_left hu, Matrix.det_one]; exact isUnit_one
        · rw [ite_eq_right fun h' ↦ (hu h').elim]
          exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
      · rw [literalEdgeFactor_of_not_isTreeParent _ _ _ h hp, Matrix.det_reindex_self,
          literalRootFactor_def, skewSVD_sigmaMatrix, Matrix.one_mul, Matrix.det_transpose]
        dsimp only [skewSVD]
        by_cases hv : v = (binaryLeafEquiv 1).symm 0
        · rw [ite_eq_left hv]
          exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two])
        · rw [ite_eq_right fun h' ↦ (hv h').elim, Matrix.det_one]; exact isUnit_one
    rw [literalStageOneBinaryHT_def]
    refine (stageOneTTNOfEdgeFactors_unique (rank := fun _ ↦ 2)
      (fun i' ↦ skewTargetTwo (toDyadicIdx i')) idBinaryPivots
      (A := literalSkewEdgeFactor) hA_unit
      fun q ↦ (isStageOneNodeSolution_def _ _ _ _ _).mpr fun p ↦ ?_).symm
    ext α
    rcases binaryTreeNode_one_cases q with rfl | rfl | rfl
    · have hnot : binaryRoot 1 ∉ binaryLeaves 1 := by rw [notMem_binaryLeaves_iff]; decide
      rw [Matrix.multilinearContract_apply, ttnPivotRHS_apply]
      let eL : (completeBinaryTree 1).incidenceSet (binaryRoot 1) :=
        ⟨s(binaryRoot 1, binaryLeftChild (binaryRoot 1) (by decide)),
          adj_binaryLeftChild _ (by decide), Sym2.mem_mk_left _ _⟩
      let eR : (completeBinaryTree 1).incidenceSet (binaryRoot 1) :=
        ⟨s(binaryRoot 1, binaryRightChild (binaryRoot 1) (by decide)),
          adj_binaryRightChild _ (by decide), Sym2.mem_mk_left _ _⟩
      have hne_lr : eL ≠ eR := fun h ↦ by
        have hv : (otherVertex (binaryRoot 1) eL).1 = (otherVertex (binaryRoot 1) eR).1 := by
          rw [h]
        have hl := otherVertex_eq_of_eq_one (adj_binaryLeftChild (binaryRoot 1) (by decide)) eL rfl
        have hr := otherVertex_eq_of_eq_one (adj_binaryRightChild (binaryRoot 1) (by decide)) eR rfl
        rw [hl, hr] at hv
        exact binaryLeftChild_ne_binaryRightChild (binaryRoot 1) (by decide) hv
      let eqv : ((completeBinaryTree 1).incidenceSet (binaryRoot 1) → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun β ↦ (β eL, β eR)
          invFun := fun ab e ↦ if e = eL then ab.1 else ab.2
          left_inv := fun β ↦ funext fun e ↦ by
            have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree 1) (binaryRoot 1)
              (otherVertex (binaryRoot 1) e).1).mpr (otherVertex (binaryRoot 1) e).2
            rw [neighborFinset_binaryRoot (by decide), Finset.mem_insert,
              Finset.mem_singleton] at hw
            rcases hw with h1 | h2
            · have he : e = eL := Subtype.ext ((incidentEdge_otherVertex _ e).symm.trans
                (by rw [incidentEdge_val, h1]))
              subst he; simp
            · have he : e = eR := Subtype.ext ((incidentEdge_otherVertex _ e).symm.trans
                (by rw [incidentEdge_val, h2]))
              subst he; simp [hne_lr.symm]
          right_inv := fun ab ↦ by ext <;> simp [hne_lr.symm] }
      have hA_L : edgeGaugeMatrixByDir (rank := fun _ ↦ 2)
          literalSkewEdgeFactor (binaryRoot 1) eL = 1 := by
        rw [edgeGaugeMatrixByDir_apply]; dsimp only [literalSkewEdgeFactor]
        have hovL := otherVertex_eq_of_eq_one (adj_binaryLeftChild (binaryRoot 1) (by decide))
          eL rfl
        have hpL : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) (binaryRoot 1)
            (otherVertex (binaryRoot 1) eL).1 :=
          (isTreeParent_iff_not_symm (isTree_completeBinaryTree 1) (binaryRoot 1)
            (otherVertex (binaryRoot 1) eL).2).mpr (not_isTreeParent_root _ _ _)
        rw [literalEdgeFactor_of_isTreeParent _ _ _ _ hpL, svdLeafFactor_def]
        dsimp only [skewSVD]
        rw [ite_eq_left (hovL ▸ rfl)]
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hA_R : edgeGaugeMatrixByDir (rank := fun _ ↦ 2)
          literalSkewEdgeFactor (binaryRoot 1) eR =
          Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
        rw [edgeGaugeMatrixByDir_apply]; dsimp only [literalSkewEdgeFactor]
        have hovR := otherVertex_eq_of_eq_one (adj_binaryRightChild (binaryRoot 1) (by decide))
          eR rfl
        have hpR : isTreeParent (isTree_completeBinaryTree 1) (binaryRoot 1) (binaryRoot 1)
            (otherVertex (binaryRoot 1) eR).1 :=
          (isTreeParent_iff_not_symm (isTree_completeBinaryTree 1) (binaryRoot 1)
            (otherVertex (binaryRoot 1) eR).2).mpr (not_isTreeParent_root _ _ _)
        rw [literalEdgeFactor_of_isTreeParent _ _ _ _ hpR, svdLeafFactor_def]
        dsimp only [skewSVD]
        have hne0 : (otherVertex (binaryRoot 1) eR).1 ≠ (binaryLeafEquiv 1).symm 0 := by
          rw [hovR]; decide
        rw [ite_eq_right fun h ↦ hne0 h]
        ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hprod : ∀ β : (completeBinaryTree 1).incidenceSet (binaryRoot 1) → Fin 2,
          (∏ e : (completeBinaryTree 1).incidenceSet (binaryRoot 1),
            edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor (binaryRoot 1) e
              (α e) (β e)) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) (α eL) (β eL) *
              (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) (α eR) (β eR) := by
        intro β
        have hpair : (Finset.univ : Finset ((completeBinaryTree 1).incidenceSet (binaryRoot 1))) =
            {eL, eR} := by
          ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree 1) (binaryRoot 1)
            (otherVertex (binaryRoot 1) e).1).mpr (otherVertex (binaryRoot 1) e).2
          rw [neighborFinset_binaryRoot (by decide), Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with h1 | h2
          · left; exact Subtype.ext ((incidentEdge_otherVertex _ e).symm.trans
              (by rw [incidentEdge_val, h1]))
          · right; exact Subtype.ext ((incidentEdge_otherVertex _ e).symm.trans
              (by rw [incidentEdge_val, h2]))
        rw [hpair, Finset.prod_pair hne_lr, hA_L, hA_R]
      have hsum : (∑ β : (completeBinaryTree 1).incidenceSet (binaryRoot 1) → Fin 2,
          (∏ e, edgeGaugeMatrixByDir (rank := fun _ ↦ 2) literalSkewEdgeFactor (binaryRoot 1) e
            (α e) (β e)) * negSkewRankTwoHT.core (binaryRoot 1) p β) =
          ∑ x : Fin 2 × Fin 2,
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) (α eL) x.1 *
              (Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) (α eR) x.2) *
              negSkewRankTwoHT.core (binaryRoot 1) p (eqv.symm x) :=
        Fintype.sum_equiv eqv _ _ fun β ↦ by rw [hprod β, eqv.symm_apply_apply]; rfl
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [negSkewRankTwoHT, core_mkDepthOneHT, dite_eq_right fun h ↦ (hnot h).elim]
      have h0 : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
          idBinaryPivots (binaryRoot 1) p α ((binaryLeafEquiv 1).symm 0) = α eL := by
        have hg := glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1)
          (fun _ ↦ 2) idBinaryPivots (binaryRoot 1) p α
          ⟨binaryLeftChild (binaryRoot 1) (by decide), adj_binaryLeftChild _ (by decide)⟩
          ⟨(binaryLeafEquiv 1).symm 0, (completeBinaryTree 1).self_mem_edgeSide _ _⟩
        dsimp only [idBinaryPivots] at hg
        exact hg.trans (congrArg α (Subtype.ext (incidenceEquivNeighbor_symm_apply_val _ _)))
      have h1 : glueNodeExtIdx (isTree_completeBinaryTree 1) (binaryLeaves 1) (fun _ ↦ 2)
          idBinaryPivots (binaryRoot 1) p α ((binaryLeafEquiv 1).symm 1) = α eR := by
        have hg := glueNodeExtIdx_of_mem_edgeSide (isTree_completeBinaryTree 1) (binaryLeaves 1)
          (fun _ ↦ 2) idBinaryPivots (binaryRoot 1) p α
          ⟨binaryRightChild (binaryRoot 1) (by decide), adj_binaryRightChild _ (by decide)⟩
          ⟨(binaryLeafEquiv 1).symm 1, (completeBinaryTree 1).self_mem_edgeSide _ _⟩
        dsimp only [idBinaryPivots] at hg
        exact hg.trans (congrArg α (Subtype.ext (incidenceEquivNeighbor_symm_apply_val _ _)))
      have hL_eq : ∀ a b : Fin 2, eqv.symm (a, b) ⟨s(binaryRoot 1,
          binaryLeftChild (binaryRoot 1) (notMem_binaryLeaves_iff.mp hnot)),
          adj_binaryLeftChild (binaryRoot 1) (notMem_binaryLeaves_iff.mp hnot),
          Sym2.mem_mk_left _ _⟩ = a := fun a b ↦ by
        simp only [eqv, Equiv.coe_fn_symm_mk]; split_ifs with h
        · rfl
        · exact absurd (Subtype.ext rfl) h
      have hR_eq : ∀ a b : Fin 2, eqv.symm (a, b) ⟨s(binaryRoot 1,
          binaryRightChild (binaryRoot 1) (notMem_binaryLeaves_iff.mp hnot)),
          adj_binaryRightChild (binaryRoot 1) (notMem_binaryLeaves_iff.mp hnot),
          Sym2.mem_mk_left _ _⟩ = b := fun a b ↦ by
        simp only [eqv, Equiv.coe_fn_symm_mk]; split_ifs with h
        · exact absurd (show eR = eL from h) hne_lr.symm
        · rfl
      simp_rw [hL_eq, hR_eq]
      dsimp only [skewTargetTwo]; rw [toDyadicIdx_def, toDyadicIdx_def, h0, h1]
      simp only [Fin.sum_univ_two, Matrix.one_apply]
      generalize α eL = a; generalize α eR = b
      fin_cases a <;> fin_cases b <;> norm_num
    · exact leaf_stageOne_skew_eq 0 p α
    · exact leaf_stageOne_skew_eq 1 p α
  have heq : (literalStageOneBinaryHT (rank := fun _ ↦ 2) skewTargetTwo idBinaryPivots
      (fun {q v} h ↦ skewSVD (q := q) (v := v) h)).evalTensor = -skewTargetTwo := by
    rw [hlit, heval_neg]
  refine ⟨heq, fun hne ↦ ?_⟩
  have h01 := congr_fun (heq.symm.trans hne) ![0, 1]
  dsimp only [Pi.neg_apply, skewTargetTwo] at h01
  norm_num at h01

end TransposeErrataCounterexample

end Papers.arxiv_2606_23949
