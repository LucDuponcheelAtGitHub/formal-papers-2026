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

public import Papers.arxiv_2606_23949.BinaryTreeHT

/-!
# Concrete Complete Binary HT Rank-2 Witnesses (`d = 4` and `d = 8`)

Formalization of concrete strictly positive rank-2 `CompleteBinaryHT` witnesses for `d = 4` and
`d = 8`, exact evaluations, storage count consistency, and rank-1 impossibility proofs matching
Figure 1 (`fig: NHT`) of Xun Tang, Haoxuan Chen, and Lexing Ying, *Variational inference and density
estimation with non-negative tensor of hierarchical tucker format* (`arXiv:2606.23949v1`,
`main.tex`).

## Main declarations

* **Concrete `d = 4` and `d = 8` witnesses (`Papers.arxiv_2606_23949`)**: `posBinaryHTWitness`,
  `posBinaryHTWitness_core_pos`, `evalTensor_posBinaryHTWitness_pos`, `binaryHTWitnessFour`,
  `evalTensor_binaryHTWitnessFour_zero`, `evalTensor_binaryHTWitnessFour_split`,
  `not_exists_rank_one_binaryHTWitnessFour`, `storageCount_binaryHTWitnessFour`,
  `binaryHTWitnessEight`, `evalTensor_binaryHTWitnessEight_zero`,
  `evalTensor_binaryHTWitnessEight_split`, `not_exists_rank_one_binaryHTWitnessEight`,
  `storageCount_binaryHTWitnessEight`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* `\label{fig: NHT}` (lines 84–89) and Section 2.1 (`\label{sec: HT}`, lines 162–178):
  concrete `d = 4` (`L = 2`) and `d = 8` (`L = 3`) rank-2 witnesses (`binaryHTWitnessFour`,
  `binaryHTWitnessEight`) and rank-1 separation theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23949

/-! ### 1. Concrete Complete Binary HT Witnesses (`d = 4` and `d = 8`, Fig. 1) -/

section ConcreteWitnesses
private lemma otherVertex_eq_of_eq {L : ℕ} {q w : BinaryTreeNode L}
    (hw : (completeBinaryTree L).Adj q w) (e : (completeBinaryTree L).incidenceSet q)
    (he : e.1 = s(q, w)) : (TreeTensorNetwork.otherVertex q e).1 = w := by
  let v : (completeBinaryTree L).neighborSet q :=
    ⟨w, (SimpleGraph.mem_neighborSet (completeBinaryTree L) q w).mpr hw⟩
  have he' : e = ⟨(TreeTensorNetwork.incidentEdge q v).1,
      (completeBinaryTree L).mem_incidence_iff_neighbor.mpr v.2⟩ := Subtype.ext he
  rw [he']; exact congrArg Subtype.val (TreeTensorNetwork.otherVertex_incidentEdge q v)

/-- Uniform family of strictly positive rank-2 complete binary HT tensors of depth `L` and
physical dimension `2`. -/
noncomputable def posBinaryHTWitness (L : ℕ) : CompleteBinaryHT L 2 (fun _ ↦ 2) ℝ :=
  TreeTensorNetwork.TreeTensor.ofExtInt
    (fun q s θ ↦ if h0 : 0 < q.1.1.1 then
      if s = θ ⟨(parentEdge q.1 h0).1, (parentEdge q.1 h0).2,
          by rw [parentEdge_val]; exact Sym2.mem_mk_right _ _⟩ then 2 else 1
      else if s = 0 then 2 else 1)
    (fun q θ ↦
      have hL : q.1.1.1 < L := notMem_binaryLeaves_iff.mp q.2
      let α := θ ⟨(leftChildEdge q.1 hL).1, (leftChildEdge q.1 hL).2,
        by rw [leftChildEdge_val]; exact Sym2.mem_mk_left _ _⟩
      let β := θ ⟨(rightChildEdge q.1 hL).1, (rightChildEdge q.1 hL).2,
        by rw [rightChildEdge_val]; exact Sym2.mem_mk_left _ _⟩
      if h0 : 0 < q.1.1.1 then
        let γ := θ ⟨(parentEdge q.1 h0).1, (parentEdge q.1 h0).2,
          by rw [parentEdge_val]; exact Sym2.mem_mk_right _ _⟩
        if α = γ ∧ β = γ then 2 else 1
      else if α = β then 2 else 1)
/-- Every core entry of `posBinaryHTWitness L` is strictly positive (`≥ 1 > 0`). -/
theorem posBinaryHTWitness_core_pos (L : ℕ) (q : BinaryTreeNode L)
    (p : TreeTensorNetwork.NodePhys (binaryLeaves L) (fun _ ↦ 2) q)
    (β : (e : (completeBinaryTree L).incidenceSet q) → Fin 2) :
    0 < (posBinaryHTWitness L).core q p β := by
  by_cases hq : q ∈ binaryLeaves L
  · rw [posBinaryHTWitness, TreeTensorNetwork.TreeTensor.core_ofExtInt_of_mem _ _ hq]
    dsimp only; split_ifs <;> norm_num
  · rw [posBinaryHTWitness, TreeTensorNetwork.TreeTensor.core_ofExtInt_of_notMem _ _ hq]
    dsimp only; split_ifs <;> norm_num
/-- Every tensor entry `(posBinaryHTWitness L).evalTensor i` is strictly positive (`> 0`). -/
theorem evalTensor_posBinaryHTWitness_pos (L : ℕ) (i : Fin (2 ^ L) → Fin 2) :
    0 < (posBinaryHTWitness L).evalTensor i :=
  CompleteBinaryHT.evalTensor_pos (posBinaryHTWitness_core_pos L) (fun _ ↦ by norm_num) i
private lemma leafCore_posBinaryHTWitness {L : ℕ} (hL : 1 ≤ L) {q : BinaryTreeNode L}
    (hq : q ∈ binaryLeaves L) (s γ : Fin 2) :
    (posBinaryHTWitness L).leafCore q hL hq s γ = if s = γ then 2 else 1 := by
  have h0 : 0 < q.1.1 := by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  rw [CompleteBinaryHT.leafCore_def, TreeTensorNetwork.TreeTensor.extSlice_apply,
    posBinaryHTWitness, TreeTensorNetwork.TreeTensor.core_ofExtInt_of_mem _ _ hq]
  simp [h0]
private lemma middleCore_posBinaryHTWitness {L : ℕ} {q : BinaryTreeNode L}
    (h0 : 0 < q.1.1) (hL : q.1.1 < L) (α β γ : Fin 2) :
    (posBinaryHTWitness L).middleCore q h0 hL α β γ = if α = γ ∧ β = γ then 2 else 1 := by
  rw [CompleteBinaryHT.middleCore_def, TreeTensorNetwork.TreeTensor.intSlice_apply,
    posBinaryHTWitness,
    TreeTensorNetwork.TreeTensor.core_ofExtInt_of_notMem _ _ (notMem_binaryLeaves_iff.mpr hL)]
  dsimp only; simp only [h0, ↓reduceDIte]
  have hov_l := otherVertex_eq_of_eq (adj_binaryLeftChild q hL)
    ⟨(leftChildEdge q hL).1, (leftChildEdge q hL).2,
      by rw [leftChildEdge_val]; exact Sym2.mem_mk_left _ _⟩ (leftChildEdge_val q hL)
  have hov_r := otherVertex_eq_of_eq (adj_binaryRightChild q hL)
    ⟨(rightChildEdge q hL).1, (rightChildEdge q hL).2,
      by rw [rightChildEdge_val]; exact Sym2.mem_mk_left _ _⟩ (rightChildEdge_val q hL)
  have hov_p := otherVertex_eq_of_eq (adj_binaryParent q h0).symm
    ⟨(parentEdge q h0).1, (parentEdge q h0).2,
      by rw [parentEdge_val]; exact Sym2.mem_mk_right _ _⟩
    ((parentEdge_val q h0).trans Sym2.eq_swap)
  erw [CompleteBinaryHT.middleBond_of_left (rank := fun _ ↦ 2) h0 hL α β γ hov_l,
    CompleteBinaryHT.middleBond_of_right (rank := fun _ ↦ 2) h0 hL α β γ hov_r,
    CompleteBinaryHT.middleBond_of_parent (rank := fun _ ↦ 2) h0 hL α β γ hov_p]
  simp [Fin.ext_iff]
private lemma rootCore_posBinaryHTWitness {L : ℕ} (hL : 1 ≤ L) (α β : Fin 2) :
    (posBinaryHTWitness L).rootCore hL α β = if α = β then 2 else 1 := by
  have hnot : binaryRoot L ∉ binaryLeaves L := by rw [notMem_binaryLeaves_iff]; simp; omega
  rw [CompleteBinaryHT.rootCore_def, TreeTensorNetwork.TreeTensor.intSlice_apply,
    posBinaryHTWitness, TreeTensorNetwork.TreeTensor.core_ofExtInt_of_notMem _ _ hnot]
  dsimp only; have h0 : ¬ (0 < (binaryRoot L).1.1) := by simp
  simp only [h0, ↓reduceDIte]
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  have hov_l := otherVertex_eq_of_eq (adj_binaryLeftChild (binaryRoot L) hL')
    ⟨(leftChildEdge (binaryRoot L) hL').1, (leftChildEdge (binaryRoot L) hL').2,
      by rw [leftChildEdge_val]; exact Sym2.mem_mk_left _ _⟩
    (leftChildEdge_val (binaryRoot L) hL')
  have hov_r := otherVertex_eq_of_eq (adj_binaryRightChild (binaryRoot L) hL')
    ⟨(rightChildEdge (binaryRoot L) hL').1, (rightChildEdge (binaryRoot L) hL').2,
      by rw [rightChildEdge_val]; exact Sym2.mem_mk_left _ _⟩
    (rightChildEdge_val (binaryRoot L) hL')
  erw [CompleteBinaryHT.rootBond_of_left (rank := fun _ ↦ 2) hL α β hov_l,
    CompleteBinaryHT.rootBond_of_right (rank := fun _ ↦ 2) hL α β hov_r]
  simp [Fin.ext_iff]
private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private lemma pair_sum_const (s γ : Fin 2) :
    (∑ α : Fin 2, ∑ β : Fin 2, (if s = α then (2 : ℝ) else 1) * (if s = β then (2 : ℝ) else 1) *
      (if α = γ ∧ β = γ then (2 : ℝ) else 1)) = if γ = s then 13 else 10 := by
  rcases finTwo_cases s with rfl | rfl <;> rcases finTwo_cases γ with rfl | rfl <;>
    simp [Fin.sum_univ_two] <;> norm_num
private lemma subtreeEval_posBinaryHTWitness_pair_const {L : ℕ} (hL : 2 ≤ L)
    {q : BinaryTreeNode L} (hqL : q.1.1 = L - 1) {i : Fin (2 ^ L) → Fin 2} {s : Fin 2}
    (hi : ∀ j ∈ dyadicBlock L q.1 q.2, i j = s) (γ : Fin 2) :
    have h0 : 0 < q.1.1 := by omega
    (posBinaryHTWitness L).subtreeEval q h0 i γ = if γ = s then 13 else 10 := by
  intro h0; have hlt : q.1.1 < L := by omega
  let a := binaryLeftChild q hlt; let b := binaryRightChild q hlt
  have ha_leaf : a ∈ binaryLeaves L := by
    rw [mem_binaryLeaves_iff, Fin.ext_iff, Fin.val_last]; simp [a, hqL]; omega
  have hb_leaf : b ∈ binaryLeaves L := by
    rw [mem_binaryLeaves_iff, Fin.ext_iff, Fin.val_last]; simp [b, hqL]; omega
  have hpow : 2 ^ (L - q.1.1) = 2 := by rw [hqL, show L - (L - 1) = 1 by omega, pow_one]
  have ha_mem : binaryLeafEquiv L ⟨a, ha_leaf⟩ ∈ dyadicBlock L q.1 q.2 := by
    rw [mem_dyadicBlock_iff, binaryLeafEquiv_apply_val, hpow]; simp [a]
  have hb_mem : binaryLeafEquiv L ⟨b, hb_leaf⟩ ∈ dyadicBlock L q.1 q.2 := by
    rw [mem_dyadicBlock_iff, binaryLeafEquiv_apply_val, hpow]; simp [b]; omega
  rw [CompleteBinaryHT.subtreeEval_middle _ q h0 hlt]
  refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_)
    (pair_sum_const s γ)
  rw [CompleteBinaryHT.subtreeEval_leaf _ (by omega) ha_leaf,
    CompleteBinaryHT.subtreeEval_leaf _ (by omega) hb_leaf,
    leafCore_posBinaryHTWitness (by omega) ha_leaf, leafCore_posBinaryHTWitness (by omega) hb_leaf,
    middleCore_posBinaryHTWitness h0 hlt, hi _ ha_mem, hi _ hb_mem]
private lemma evalTensor_posBinaryHTWitness_root_cut {L : ℕ} (hL : 1 ≤ L) {c₀ c₁ : ℝ}
    {i : Fin (2 ^ L) → Fin 2} (s₀ s₁ : Fin 2)
    (hsubL : ∀ α : Fin 2, (posBinaryHTWitness L).subtreeEval
      (binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) (by simp) i α =
      if α = s₀ then c₁ else c₀)
    (hsubR : ∀ β : Fin 2, (posBinaryHTWitness L).subtreeEval
      (binaryRightChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) (by simp) i β =
      if β = s₁ then c₁ else c₀) :
    (posBinaryHTWitness L).evalTensor i =
      if s₀ = s₁ then 2 * c₁ ^ 2 + 2 * c₁ * c₀ + 2 * c₀ ^ 2
      else c₁ ^ 2 + 4 * c₁ * c₀ + c₀ ^ 2 := by
  rw [CompleteBinaryHT.root_node_factorization _ hL]
  simp_rw [hsubL, hsubR, rootCore_posBinaryHTWitness]
  rcases finTwo_cases s₀ with rfl | rfl <;> rcases finTwo_cases s₁ with rfl | rfl <;>
    simp [Fin.sum_univ_two] <;> ring
private lemma mem_dyadicBlock_root_left_iff {L : ℕ} (hL : 1 ≤ L) {j : Fin (2 ^ L)} :
    j ∈ dyadicBlock L (binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)).1
      (binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)).2 ↔
      j.1 < 2 ^ (L - 1) := by
  rw [mem_dyadicBlock_iff]
  change j.1 / 2 ^ (L - 1) = 0 ↔ j.1 < 2 ^ (L - 1)
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
private lemma mem_dyadicBlock_root_right_iff {L : ℕ} (hL : 1 ≤ L) {j : Fin (2 ^ L)} :
    j ∈ dyadicBlock L (binaryRightChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)).1
      (binaryRightChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)).2 ↔
      2 ^ (L - 1) ≤ j.1 := by
  rw [mem_dyadicBlock_iff]
  change j.1 / 2 ^ (L - 1) = 1 ↔ 2 ^ (L - 1) ≤ j.1
  have hpow : 2 ^ L = 2 ^ (L - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hL]
  have hj : j.1 < 2 ^ (L - 1) * 2 := hpow ▸ j.isLt
  refine ⟨fun h ↦ ?_, fun hle ↦ Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  have hdiv := Nat.div_add_mod j.1 (2 ^ (L - 1)); rw [h] at hdiv; omega
private lemma not_exists_rank_one_of_root_cut {L m : ℕ} (hL : 1 ≤ L) (hm : 2 ^ (L - 1) = m)
    (C : CompleteBinaryHT L 2 (fun _ ↦ 2) ℝ) {s₀₀ s₀₁ s₁₀ s₁₁ : ℝ}
    (h00 : C.evalTensor (fun _ ↦ 0) = s₀₀)
    (h01 : C.evalTensor (fun j ↦ if j.1 < m then 1 else 0) = s₀₁)
    (h10 : C.evalTensor (fun j ↦ if j.1 < m then 0 else 1) = s₁₀)
    (h11 : C.evalTensor (fun _ ↦ 1) = s₁₁) (hne : s₀₀ * s₁₁ ≠ s₀₁ * s₁₀) :
    ¬ ∃ M : CompleteBinaryHT L 2 (fun _ ↦ 1) ℝ, M.evalTensor = C.evalTensor := by
  rintro ⟨M, hM⟩
  let qL := binaryLeftChild (binaryRoot L) (by rw [binaryRoot_level]; exact hL)
  have hqL : 0 < qL.1.1 := by simp [qL]
  let i₀₀ : Fin (2 ^ L) → Fin 2 := fun _ ↦ 0
  let i₀₁ : Fin (2 ^ L) → Fin 2 := fun j ↦ if j.1 < m then 1 else 0
  let i₁₀ : Fin (2 ^ L) → Fin 2 := fun j ↦ if j.1 < m then 0 else 1
  let i₁₁ : Fin (2 ^ L) → Fin 2 := fun _ ↦ 1
  have hminor := M.eval_mul_eval_eq_of_rank_eq_one (isTree_completeBinaryTree L)
    (adj_binaryParent qL hqL) rfl
    (i₀₀ := fun w ↦ i₀₀ (binaryLeafEquiv L w)) (i₀₁ := fun w ↦ i₀₁ (binaryLeafEquiv L w))
    (i₁₀ := fun w ↦ i₁₀ (binaryLeafEquiv L w)) (i₁₁ := fun w ↦ i₁₁ (binaryLeafEquiv L w))
    (fun w hw ↦ by
      rw [TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
        (adj_binaryParent qL hqL)] at hw
      have hj := (Finset.mem_sdiff.mp ((mem_parent_splitSide_leaf_iff hqL w).mp hw)).2
      rw [mem_dyadicBlock_root_left_iff hL, hm] at hj
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hj).symm)
    (fun w hw ↦ by
      rw [TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
        (adj_binaryParent qL hqL)] at hw
      have hj := (Finset.mem_sdiff.mp ((mem_parent_splitSide_leaf_iff hqL w).mp hw)).2
      rw [mem_dyadicBlock_root_left_iff hL, hm] at hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hj)
    (fun w hw ↦ by
      rw [TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
        (adj_binaryParent qL hqL).symm] at hw
      have hj := (mem_splitSide_parent_leaf_iff hqL w).mp hw
      rw [mem_dyadicBlock_root_left_iff hL, hm] at hj
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hj h).symm)
    (fun w hw ↦ by
      rw [TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide (isTree_completeBinaryTree L)
        (adj_binaryParent qL hqL).symm] at hw
      have hj := (mem_splitSide_parent_leaf_iff hqL w).mp hw
      rw [mem_dyadicBlock_root_left_iff hL, hm] at hj
      exact ite_eq_left_iff.mpr fun h ↦ absurd hj h)
  change M.evalTensor i₀₀ * M.evalTensor i₁₁ = M.evalTensor i₀₁ * M.evalTensor i₁₀ at hminor
  rw [hM, h00, h11, h01, h10] at hminor; exact hne hminor
/-- Rank-2 complete binary HT witness at depth `L = 2` (`d = 4` leaves, mode dimension `2`). -/
noncomputable def binaryHTWitnessFour : CompleteBinaryHT 2 2 (fun _ ↦ 2) ℝ := posBinaryHTWitness 2
/-- Storage count consistency for `binaryHTWitnessFour`:
`storageCount = 36 = nhtBinaryStorage 2 2 2`. -/
theorem storageCount_binaryHTWitnessFour :
    TreeTensorNetwork.storageCount (completeBinaryTree 2) (binaryLeaves 2)
      (fun _ ↦ 2) (fun _ ↦ 2) = 36 ∧
    TreeTensorNetwork.storageCount (completeBinaryTree 2) (binaryLeaves 2)
      (fun _ ↦ 2) (fun _ ↦ 2) = nhtBinaryStorage 2 2 2 := by
  rw [storageCount_completeBinaryHT (by omega : 1 ≤ 2), nhtBinaryStorage_def]; norm_num
private lemma evalTensor_binaryHTWitnessFour_half {i : Fin (2 ^ 2) → Fin 2} (s₀ s₁ : Fin 2)
    (hL : ∀ j : Fin (2 ^ 2), j.1 < 2 → i j = s₀) (hR : ∀ j : Fin (2 ^ 2), 2 ≤ j.1 → i j = s₁) :
    binaryHTWitnessFour.evalTensor i = if s₀ = s₁ then 798 else 789 := by
  rw [binaryHTWitnessFour, evalTensor_posBinaryHTWitness_root_cut (by omega : 1 ≤ 2) s₀ s₁
    (subtreeEval_posBinaryHTWitness_pair_const (by omega) (by simp)
      fun j hj ↦ hL j (by simpa using (mem_dyadicBlock_root_left_iff (by omega : 1 ≤ 2)).mp hj))
    (subtreeEval_posBinaryHTWitness_pair_const (by omega) (by simp)
      fun j hj ↦ hR j (by simpa using (mem_dyadicBlock_root_right_iff (by omega : 1 ≤ 2)).mp hj))]
  split_ifs <;> norm_num
/-- Exact evaluation of `binaryHTWitnessFour` on `fun _ ↦ 0` (`= 798`). -/
theorem evalTensor_binaryHTWitnessFour_zero : binaryHTWitnessFour.evalTensor (fun _ ↦ 0) = 798 := by
  simpa using evalTensor_binaryHTWitnessFour_half 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Exact evaluation of `binaryHTWitnessFour` on `fun j ↦ if j.1 < 2 then 0 else 1` (`= 789`). -/
theorem evalTensor_binaryHTWitnessFour_split :
    binaryHTWitnessFour.evalTensor (fun j ↦ if j.1 < 2 then 0 else 1) = 789 := by
  simpa using evalTensor_binaryHTWitnessFour_half (i := fun j ↦ if j.1 < 2 then 0 else 1) 0 1
    (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h)
    (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
/-- Rank-1 impossibility witness for `d = 4`: no rank-1 complete binary HT tensor of depth `2`
can agree with `binaryHTWitnessFour.evalTensor`. -/
theorem not_exists_rank_one_binaryHTWitnessFour :
    ¬ ∃ M : CompleteBinaryHT 2 2 (fun _ ↦ 1) ℝ, M.evalTensor = binaryHTWitnessFour.evalTensor := by
  refine not_exists_rank_one_of_root_cut (m := 2) (by omega : 1 ≤ 2) rfl (s₀₁ := 789) (s₁₁ := 798)
    binaryHTWitnessFour evalTensor_binaryHTWitnessFour_zero ?_
    evalTensor_binaryHTWitnessFour_split ?_ (by norm_num)
  · rw [evalTensor_binaryHTWitnessFour_half (i := fun j ↦ if j.1 < 2 then 1 else 0) 1 0
      (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h)
      (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega)]; norm_num
  · rw [evalTensor_binaryHTWitnessFour_half 1 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]; norm_num
/-- Rank-2 complete binary HT witness at depth `L = 3` (`d = 8` leaves, mode dimension `2`,
matching the `d = 8` complete binary tree structure of Figure 1). -/
noncomputable def binaryHTWitnessEight : CompleteBinaryHT 3 2 (fun _ ↦ 2) ℝ := posBinaryHTWitness 3
/-- Storage count consistency for `binaryHTWitnessEight`:
`storageCount = 84 = nhtBinaryStorage 3 2 2`. -/
theorem storageCount_binaryHTWitnessEight :
    TreeTensorNetwork.storageCount (completeBinaryTree 3) (binaryLeaves 3)
      (fun _ ↦ 2) (fun _ ↦ 2) = 84 ∧
    TreeTensorNetwork.storageCount (completeBinaryTree 3) (binaryLeaves 3)
      (fun _ ↦ 2) (fun _ ↦ 2) = nhtBinaryStorage 3 2 2 := by
  rw [storageCount_completeBinaryHT (by omega : 1 ≤ 3), nhtBinaryStorage_def]; norm_num
private lemma subtreeEval_binaryHTWitnessEight_const {i : Fin (2 ^ 3) → Fin 2} (s : Fin 2)
    (q : BinaryTreeNode 3) (hq1 : q.1.1 = 1) (hi : ∀ j ∈ dyadicBlock 3 q.1 q.2, i j = s)
    (γ : Fin 2) :
    (posBinaryHTWitness 3).subtreeEval q (by omega) i γ = if γ = s then 698 else 629 := by
  have hlt : q.1.1 < 3 := by omega
  let a := binaryLeftChild q hlt; let b := binaryRightChild q hlt
  have hsub_a : ∀ α : Fin 2, (posBinaryHTWitness 3).subtreeEval a (by simp [a]) i α =
      if α = s then 13 else 10 :=
    subtreeEval_posBinaryHTWitness_pair_const (by omega : 2 ≤ 3) (by simp [a, hq1]) fun j hj ↦
      hi j (by
        rw [mem_dyadicBlock_iff] at hj ⊢
        have hpow : 2 ^ (3 - q.1.1) = 2 ^ (3 - a.1.1) * 2 := by
          rw [← pow_succ, show 3 - a.1.1 + 1 = 3 - q.1.1 by simp [a, hq1]]
        rw [hpow, ← Nat.div_div_eq_div_mul, hj]; simp [a])
  have hsub_b : ∀ β : Fin 2, (posBinaryHTWitness 3).subtreeEval b (by simp [b]) i β =
      if β = s then 13 else 10 :=
    subtreeEval_posBinaryHTWitness_pair_const (by omega : 2 ≤ 3) (by simp [b, hq1]) fun j hj ↦
      hi j (by
        rw [mem_dyadicBlock_iff] at hj ⊢
        have hpow : 2 ^ (3 - q.1.1) = 2 ^ (3 - b.1.1) * 2 := by
          rw [← pow_succ, show 3 - b.1.1 + 1 = 3 - q.1.1 by simp [b, hq1]]
        rw [hpow, ← Nat.div_div_eq_div_mul, hj]; simp [b]; omega)
  rw [CompleteBinaryHT.subtreeEval_middle _ q (by omega) hlt]
  have hterm : ∀ α β : Fin 2,
      (posBinaryHTWitness 3).subtreeEval (binaryLeftChild q hlt) (by simp) i α *
        (posBinaryHTWitness 3).subtreeEval (binaryRightChild q hlt) (by simp) i β *
        (posBinaryHTWitness 3).middleCore q (by omega) hlt α β γ =
      (if α = s then (13 : ℝ) else 10) * (if β = s then 13 else 10) *
        (if α = γ ∧ β = γ then 2 else 1) := fun α β ↦ by
    rw [hsub_a α, hsub_b β, middleCore_posBinaryHTWitness (by omega) hlt]
  rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm α β]
  rcases finTwo_cases s with rfl | rfl <;> rcases finTwo_cases γ with rfl | rfl <;>
    simp [Fin.sum_univ_two] <;> norm_num
private lemma evalTensor_binaryHTWitnessEight_half {i : Fin (2 ^ 3) → Fin 2} (s₀ s₁ : Fin 2)
    (hL : ∀ j : Fin (2 ^ 3), j.1 < 4 → i j = s₀) (hR : ∀ j : Fin (2 ^ 3), 4 ≤ j.1 → i j = s₁) :
    binaryHTWitnessEight.evalTensor i = if s₀ = s₁ then 2643774 else 2639013 := by
  rw [binaryHTWitnessEight, evalTensor_posBinaryHTWitness_root_cut (by omega : 1 ≤ 3) s₀ s₁
    (subtreeEval_binaryHTWitnessEight_const s₀ _ (by simp)
      fun j hj ↦ hL j (by simpa using (mem_dyadicBlock_root_left_iff (by omega : 1 ≤ 3)).mp hj))
    (subtreeEval_binaryHTWitnessEight_const s₁ _ (by simp)
      fun j hj ↦ hR j (by simpa using (mem_dyadicBlock_root_right_iff (by omega : 1 ≤ 3)).mp hj))]
  split_ifs <;> norm_num
/-- Exact evaluation of `binaryHTWitnessEight` on `fun _ ↦ 0` (`= 2643774`). -/
theorem evalTensor_binaryHTWitnessEight_zero :
    binaryHTWitnessEight.evalTensor (fun _ ↦ 0) = 2643774 := by
  simpa using evalTensor_binaryHTWitnessEight_half 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Exact evaluation of `binaryHTWitnessEight` on `fun j ↦ if j.1 < 4 then 0 else 1` (`= 2639013`).
-/
theorem evalTensor_binaryHTWitnessEight_split :
    binaryHTWitnessEight.evalTensor (fun j ↦ if j.1 < 4 then 0 else 1) = 2639013 := by
  simpa using evalTensor_binaryHTWitnessEight_half (i := fun j ↦ if j.1 < 4 then 0 else 1) 0 1
    (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h)
    (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
/-- Rank-1 impossibility witness for `d = 8`: no rank-1 complete binary HT tensor of depth `3`
can agree with `binaryHTWitnessEight.evalTensor`. -/
theorem not_exists_rank_one_binaryHTWitnessEight :
    ¬ ∃ M : CompleteBinaryHT 3 2 (fun _ ↦ 1) ℝ, M.evalTensor = binaryHTWitnessEight.evalTensor := by
  refine not_exists_rank_one_of_root_cut (m := 4) (by omega : 1 ≤ 3) rfl (s₀₁ := 2639013)
    (s₁₁ := 2643774) binaryHTWitnessEight evalTensor_binaryHTWitnessEight_zero ?_
    evalTensor_binaryHTWitnessEight_split ?_ (by norm_num)
  · rw [evalTensor_binaryHTWitnessEight_half (i := fun j ↦ if j.1 < 4 then 1 else 0) 1 0
      (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h)
      (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega)]; norm_num
  · rw [evalTensor_binaryHTWitnessEight_half 1 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2606_23949
