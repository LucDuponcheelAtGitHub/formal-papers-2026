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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

/-!
# Non-Negative Matrix Factorization, Non-Negative Tensor Trains, and Parameter Comparisons

Formalization of Section 1, Section 1.1, the $\mathcal{O}(d r^3 + d n r)$ hierarchical Tucker
storage bound (Section 2.1), and the Section 3.3 parameter-count comparisons of Xun Tang, Haoxuan
Chen, and Lexing Ying, *Variational inference and density estimation with non-negative tensor of
hierarchical tucker format* (`arXiv:2606.23949v1`, `main.tex`).

## Main declarations

* **Tensor-train partition function & boundary slices (`Papers.arxiv_2606_23949`)**:
  `ttSumSliceMat`, `ttPartitionChain`,
  `sum_prefixMat_eq_ttPartitionChain`,
  `sum_eval_eq_ttPartitionChain`,
  `slice_zero_eq_row`, `slice_last_eq_col`,
  `ttInteriorChain`,
  `eval_eq_row_mul_interior_mul_col`,
  `ttInteriorPartitionChain`,
  `sum_eval_eq_row_mul_interior_mul_col`.
* **Bivariate NMF & non-negative tensor trains (`Papers.arxiv_2606_23949`)**:
  `nmfMatrix`, `nmfMatrix_nonneg`, `nmfMatrix_pos`,
  `nmfStorageCount`, `nmfStorageCount_lt_sq`, `IsNonnegTTCores`,
  `IsPosTTCores`, `isNonnegTTCores_of_isPosTTCores`,
  `prefixMat_nonneg_of_isNonnegTTCores`, `eval_nonneg_of_isNonnegTTCores`,
  `prefixMat_pos_of_isPosTTCores`, `eval_pos_of_isPosTTCores`,
  `ttSumSliceMat_nonneg_of_isNonnegTTCores`,
  `ttPartitionChain_nonneg_of_isNonnegTTCores`,
  `sum_eval_nonneg_of_isNonnegTTCores`, `sum_eval_pos_of_isPosTTCores`,
  `ttUniformRank`, `nmfToTT`, `eval_nmfToTT`,
  `isNonnegTTCores_nmfToTT_iff`.
* **Parameter counts & Section 3.3 ablation comparison (`Papers.arxiv_2606_23949`)**:
  `ttUniformStorage`, `ttUniformStorage_two`, `ttUniformStorage_eq`,
  `nhtBinaryStorage`, `nhtBinaryStorage_eq_level_sum`,
  `nhtBinaryStorage_le`, `nhtBinaryStorage_ablation`,
  `ttUniformStorage_ablation_ten`, `ttUniformStorage_ablation_fourteen`,
  `ttUniformStorage_ablation_ten_lt_nht`, `nhtBinaryStorage_ablation_lt_fourteen`,
  `nhtBinaryStorage_le_ttUniformStorage_add`,
  `nhtBinaryStorage_le_ttUniformStorage_of_one_le`,
  `nhtBinaryStorage_le_ttUniformStorage_of_two_le`,
  `nhtBinaryStorage_le_ttUniformStorage_of_rank_le`,
  `exists_lt_nhtBinaryStorage_of_cube_le`.
* **Concrete non-vacuity and sign-problem witnesses (`Papers.arxiv_2606_23949`)**:
  `exists_nmfMatrix_pos_fin_two`, `exists_nmfMatrix_neg_entry_fin_two`,
  `exists_nmfStorageCount_lt_sq`, `exists_pos_ntt_fin_two`,
  `exists_neg_eval_tt_fin_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* Section 1.1 (`Non-negativity in low-rank representation`, lines 91–94):
  `nmfMatrix`, `nmfMatrix_nonneg`, `nmfMatrix_pos`,
  `nmfStorageCount`, `nmfStorageCount_lt_sq`,
  `exists_nmfMatrix_pos_fin_two`, `exists_nmfMatrix_neg_entry_fin_two`,
  `exists_nmfStorageCount_lt_sq`.
* Section 1.1 (`Tensor network representations`, Eq. `\label{eqn: TT}`, lines 97–100):
  `slice_zero_eq_row`, `slice_last_eq_col`,
  `ttInteriorChain`,
  `eval_eq_row_mul_interior_mul_col`.
* Section 1.1 (`Tensor network representations`, Eq. `\label{eqn: TT Z}`, lines 101–106):
  `ttSumSliceMat`, `ttPartitionChain`,
  `sum_prefixMat_eq_ttPartitionChain`,
  `sum_eval_eq_ttPartitionChain`,
  `ttInteriorPartitionChain`,
  `sum_eval_eq_row_mul_interior_mul_col`.
* Section 1.1 (`Non-negative tensor works`, lines 110–111):
  `IsNonnegTTCores`, `IsPosTTCores`,
  `isNonnegTTCores_of_isPosTTCores`, `eval_nonneg_of_isNonnegTTCores`,
  `eval_pos_of_isPosTTCores`, `sum_eval_nonneg_of_isNonnegTTCores`,
  `sum_eval_pos_of_isPosTTCores`, `nmfToTT`, `eval_nmfToTT`,
  `isNonnegTTCores_nmfToTT_iff`, `exists_pos_ntt_fin_two`,
  `exists_neg_eval_tt_fin_two`.
* Section 1.1 & Section 2.1 (lines 114, 171) and Section 3.3 (`\label{sec: ablation}`, lines
  464–466): `ttUniformStorage`, `ttUniformStorage_two`,
  `ttUniformStorage_eq`, `nhtBinaryStorage`,
  `nhtBinaryStorage_eq_level_sum`, `nhtBinaryStorage_le`,
  `nhtBinaryStorage_ablation`, `ttUniformStorage_ablation_ten`,
  `ttUniformStorage_ablation_fourteen`,
  `ttUniformStorage_ablation_ten_lt_nht`, `nhtBinaryStorage_ablation_lt_fourteen`,
  `nhtBinaryStorage_le_ttUniformStorage_add`,
  `nhtBinaryStorage_le_ttUniformStorage_of_one_le`,
  `nhtBinaryStorage_le_ttUniformStorage_of_two_le`,
  `nhtBinaryStorage_le_ttUniformStorage_of_rank_le`,
  `exists_lt_nhtBinaryStorage_of_cube_le`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Tensor-train partition function contraction and boundary slices -/

namespace Papers.arxiv_2606_23949

open TensorTrain TensorTrain.TTDecomposition

section PartitionChain
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]

/-- Sum of lateral matrix slices `∑ s, T.slice p s` of core `p` over physical index `s`. -/
def ttSumSliceMat (T : TTDecomposition d n r R) (p : Fin d) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
      (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R :=
  ∑ s : Fin (n p), T.slice p s

/-- Definitional expansion of `ttSumSliceMat`. -/
theorem ttSumSliceMat_def (T : TTDecomposition d n r R) (p : Fin d) :
    ttSumSliceMat T p = ∑ s : Fin (n p), T.slice p s := by rfl

/-- Entrywise evaluation of `ttSumSliceMat`. -/
@[simp, grind =] theorem ttSumSliceMat_apply (T : TTDecomposition d n r R) (p : Fin d)
    (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    ttSumSliceMat T p α β = ∑ s : Fin (n p), T.cores p α s β := by
  simp [ttSumSliceMat_def, Matrix.sum_apply, slice_apply]

/-- Left-prefix product `∏_{p < k} ttSumSliceMat T p` of slice sums for `k ≤ d`. -/
def ttPartitionChain (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => 1
  | k + 1, hk => ttPartitionChain T k (Nat.le_of_succ_le hk) * ttSumSliceMat T ⟨k, hk⟩

/-- Base case `k = 0` of `ttPartitionChain`. -/
@[simp, grind =] theorem ttPartitionChain_zero (T : TTDecomposition d n r R) (h₀ : 0 ≤ d) :
    ttPartitionChain T 0 h₀ = 1 := by rfl

/-- Step equation `k + 1` of `ttPartitionChain`. -/
@[simp, grind =] theorem ttPartitionChain_succ (T : TTDecomposition d n r R) (k : ℕ)
    (hk : k + 1 ≤ d) :
    ttPartitionChain T (k + 1) hk =
      ttPartitionChain T k (Nat.le_of_succ_le hk) * ttSumSliceMat T ⟨k, hk⟩ := by rfl

private def prefixSubChain (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : {p : Fin d // p.1 < k}) → Fin (n p.1)) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, u =>
      prefixSubChain T k (Nat.le_of_succ_le hk) (fun p ↦ u ⟨p.1, Nat.lt_succ_of_lt p.2⟩) *
        T.slice ⟨k, hk⟩ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)

private lemma prefixSubChain_restrict (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) :
    prefixSubChain T k hk (fun p ↦ i p.1) = T.prefixMat k hk i := by
  induction k with
  | zero => rw [prefixMat_zero, prefixSubChain]
  | succ k ih =>
    rw [prefixMat_succ, prefixSubChain, ih (Nat.le_of_succ_le hk)]

private def prefixStepEquiv (d : ℕ) (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    (((p : {p : Fin d // p.1 < k}) → Fin (n p.1)) × Fin (n ⟨k, hk⟩)) ≃
      ((p : {p : Fin d // p.1 < k + 1}) → Fin (n p.1)) where
  toFun vs p :=
    if h : p.1 = ⟨k, hk⟩ then h ▸ vs.2
    else vs.1 ⟨p.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2) (fun heq ↦ h (Fin.ext heq))⟩
  invFun u := (fun p ↦ u ⟨p.1, Nat.lt_succ_of_lt p.2⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  left_inv vs := by
    refine Prod.ext (funext fun p ↦ ?_) ?_
    · have hne : p.1 ≠ ⟨k, hk⟩ := fun h ↦ by have hv := congrArg Fin.val h; exact absurd hv p.2.ne
      simp [hne]
    · simp
  right_inv u := by
    funext p
    by_cases h : p.1 = ⟨k, hk⟩
    · have hp : p = ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ := Subtype.ext h
      subst hp; simp
    · dsimp only; rw [dite_eq_right h]

private lemma sum_prefixSubChain (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    ∑ u : (p : {p : Fin d // p.1 < k}) → Fin (n p.1), prefixSubChain T k hk u =
      ttPartitionChain T k hk := by
  induction k with
  | zero =>
    have hempty : IsEmpty {p : Fin d // p.1 < 0} := ⟨fun p ↦ Nat.not_lt_zero _ p.2⟩
    rw [Finset.univ_unique, Finset.sum_singleton, prefixSubChain, ttPartitionChain_zero]
  | succ k ih =>
    have hsplit :
        ∑ u : (p : {p : Fin d // p.1 < k + 1}) → Fin (n p.1), prefixSubChain T (k + 1) hk u =
          ∑ vs : ((p : {p : Fin d // p.1 < k}) → Fin (n p.1)) × Fin (n ⟨k, hk⟩),
            prefixSubChain T (k + 1) hk (prefixStepEquiv d n k hk vs) :=
      (Fintype.sum_equiv (prefixStepEquiv d n k hk) _ _ fun _ ↦ rfl).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hterm :
        ∀ (v : (p : {p : Fin d // p.1 < k}) → Fin (n p.1)) (s : Fin (n ⟨k, hk⟩)),
          prefixSubChain T (k + 1) hk (prefixStepEquiv d n k hk (v, s)) =
            prefixSubChain T k (Nat.le_of_succ_le hk) v * T.slice ⟨k, hk⟩ s := by
      intro v s
      rw [prefixSubChain]
      have hv : (fun p : {p : Fin d // p.1 < k} ↦
          prefixStepEquiv d n k hk (v, s) ⟨p.1, Nat.lt_succ_of_lt p.2⟩) = v := by
        funext p
        have hne : p.1 ≠ ⟨k, hk⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; exact absurd hval p.2.ne
        simp [prefixStepEquiv, hne]
      have hs : prefixStepEquiv d n k hk (v, s) ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ = s := by
        simp [prefixStepEquiv]
      rw [hv, hs]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun v _ ↦ (Matrix.mul_sum _ _ _).symm), ← Matrix.sum_mul,
      ih (Nat.le_of_succ_le hk), ← ttSumSliceMat_def, ← ttPartitionChain_succ]

/-- Summing the full prefix matrix chain `T.prefixMat d le_rfl i` over all multi-indices `i` equals
the `O(d)`-step matrix product `ttPartitionChain T d le_rfl`. -/
theorem sum_prefixMat_eq_ttPartitionChain (T : TTDecomposition d n r R) :
    ∑ i : (p : Fin d) → Fin (n p), T.prefixMat d le_rfl i = ttPartitionChain T d le_rfl := by
  let e : ((p : Fin d) → Fin (n p)) ≃ ((p : {p : Fin d // p.1 < d}) → Fin (n p.1)) :=
    { toFun := fun i p ↦ i p.1
      invFun := fun u p ↦ u ⟨p, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc ∑ i : (p : Fin d) → Fin (n p), T.prefixMat d le_rfl i
      = ∑ i : (p : Fin d) → Fin (n p), prefixSubChain T d le_rfl (e i) := by
          refine Finset.sum_congr rfl fun i _ ↦ (prefixSubChain_restrict T d le_rfl i).symm
    _ = ∑ u : (p : {p : Fin d // p.1 < d}) → Fin (n p.1), prefixSubChain T d le_rfl u :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ttPartitionChain T d le_rfl := sum_prefixSubChain T d le_rfl

/-- Partition function contraction identity: summing `T.eval i` over all multi-indices `i` equals
the `(0, 0)` entry of `ttPartitionChain T d le_rfl`, evaluating the normalizing constant in `O(d)`
matrix multiplications. -/
theorem sum_eval_eq_ttPartitionChain [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) :
    ∑ i : (p : Fin d) → Fin (n p), T.eval i =
      ttPartitionChain T d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  have hmat := congr_fun (congr_fun (sum_prefixMat_eq_ttPartitionChain T)
    ⟨0, NeZero.pos (r 0)⟩) ⟨0, NeZero.pos (r (Fin.last d))⟩
  simpa only [Matrix.sum_apply, eval_def] using hmat

end PartitionChain

section BoundarySlices
variable {d' : ℕ} {n : Fin (d' + 1) → ℕ} {r : Fin (d' + 2) → ℕ} {R : Type*}

/-- When `r 0 = 1`, the left-boundary slice `T.slice 0 s` reindexed along `r 0 = 1` is a `1 × r 1`
row vector matrix. -/
theorem slice_zero_eq_row (T : TTDecomposition (d' + 1) n r R) (hr0 : r 0 = 1) (s : Fin (n 0)) :
    (T.slice 0 s).submatrix (finCongr hr0).symm id =
      Matrix.of fun (_ : Fin 1) β ↦ T.cores 0 ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ s β := by
  ext α β
  have hidx : (finCongr hr0).symm α = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ :=
    Subsingleton.elim (α := Fin (r 0)) (h := by rw [hr0]; infer_instance) _ _
  erw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, slice_apply, hidx]
  rfl

/-- When `r (Fin.last (d' + 1)) = 1`, the right-boundary slice `T.slice (Fin.last d') s` reindexed
along `r (Fin.last (d' + 1)) = 1` is an `r_{d'} × 1` column vector matrix. -/
theorem slice_last_eq_col (T : TTDecomposition (d' + 1) n r R)
    (hrd : r (Fin.last (d' + 1)) = 1) (s : Fin (n (Fin.last d'))) :
    (T.slice (Fin.last d') s).submatrix id (finCongr hrd).symm =
      Matrix.of fun α (_ : Fin 1) ↦
        T.cores (Fin.last d') α s ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ := by
  ext α β
  have hidx : (finCongr hrd).symm β = ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ :=
    Subsingleton.elim (α := Fin (r (Fin.last (d' + 1)))) (h := by rw [hrd]; infer_instance) _ _
  rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, slice_apply, hidx]

section SumBoundarySlices
variable [Semiring R]

/-- When `r 0 = 1`, the summed left-boundary slice `ttSumSliceMat T 0` reindexes to a `1 × r 1` row
vector matrix. -/
theorem ttSumSliceMat_zero_eq_row (T : TTDecomposition (d' + 1) n r R) (hr0 : r 0 = 1) :
    (ttSumSliceMat T 0).submatrix (finCongr hr0).symm id =
      Matrix.of fun (_ : Fin 1) β ↦
        ∑ s : Fin (n 0), T.cores 0 ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ s β := by
  ext α β
  have hidx : (finCongr hr0).symm α = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ :=
    Subsingleton.elim (α := Fin (r 0)) (h := by rw [hr0]; infer_instance) _ _
  erw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, ttSumSliceMat_apply, hidx]
  rfl

/-- When `r (Fin.last (d' + 1)) = 1`, the summed right-boundary slice
`ttSumSliceMat T (Fin.last d')` reindexes to an `r_{d'} × 1` column vector matrix. -/
theorem ttSumSliceMat_last_eq_col (T : TTDecomposition (d' + 1) n r R)
    (hrd : r (Fin.last (d' + 1)) = 1) :
    (ttSumSliceMat T (Fin.last d')).submatrix id (finCongr hrd).symm =
      Matrix.of fun α (_ : Fin 1) ↦
        ∑ s : Fin (n (Fin.last d')), T.cores (Fin.last d') α s ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ := by
  ext α β
  have hidx : (finCongr hrd).symm β = ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ :=
    Subsingleton.elim (α := Fin (r (Fin.last (d' + 1)))) (h := by rw [hrd]; infer_instance) _ _
  rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, ttSumSliceMat_apply, hidx]

end SumBoundarySlices

end BoundarySlices

section BoundaryFactorization
variable {d' : ℕ} {n : Fin (d' + 2) → ℕ} {r : Fin (d' + 3) → ℕ} {R : Type*} [Semiring R]

/-- Interior matrix chain `G_1[:, i_1, :] * ⋯ * G_k[:, i_k, :]` for `k ≤ d'`, starting past the
left boundary mode `0`. -/
def ttInteriorChain (T : TTDecomposition (d' + 2) n r R) :
    (k : ℕ) → (hk : k ≤ d') → ((p : Fin (d' + 2)) → Fin (n p)) →
      Matrix (Fin (r ⟨1, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, i =>
      ttInteriorChain T k (Nat.le_of_succ_le hk) i *
        T.slice ⟨k + 1, by omega⟩ (i ⟨k + 1, by omega⟩)

/-- Base case `k = 0` of `ttInteriorChain`. -/
@[simp, grind =] theorem ttInteriorChain_zero (T : TTDecomposition (d' + 2) n r R) (h₀ : 0 ≤ d')
    (i : (p : Fin (d' + 2)) → Fin (n p)) : ttInteriorChain T 0 h₀ i = 1 := by rfl

/-- Step equation `k + 1` of `ttInteriorChain`. -/
@[simp, grind =] theorem ttInteriorChain_succ (T : TTDecomposition (d' + 2) n r R) (k : ℕ)
    (hk : k + 1 ≤ d') (i : (p : Fin (d' + 2)) → Fin (n p)) :
    ttInteriorChain T (k + 1) hk i =
      ttInteriorChain T k (Nat.le_of_succ_le hk) i *
        T.slice ⟨k + 1, by omega⟩ (i ⟨k + 1, by omega⟩) := by rfl

private lemma prefixMat_succ_eq_slice_zero_mul_interior (T : TTDecomposition (d' + 2) n r R)
    (k : ℕ) (hk : k ≤ d') (i : (p : Fin (d' + 2)) → Fin (n p)) :
    T.prefixMat (k + 1) (by omega) i =
      T.slice ⟨0, by omega⟩ (i ⟨0, by omega⟩) * ttInteriorChain T k hk i := by
  induction k with
  | zero =>
    rw [prefixMat_succ, prefixMat_zero, Matrix.one_mul, ttInteriorChain_zero, Matrix.mul_one]
  | succ k ih =>
    rw [prefixMat_succ, ih (Nat.le_of_succ_le hk), ttInteriorChain_succ, Matrix.mul_assoc]

/-- Boundary-interior-boundary factorization of `T.eval i` for `d = d' + 2` with unit boundary
ranks `r 0 = 1` and `r (Fin.last (d' + 2)) = 1`: a `1 × r_1` row vector times the interior matrix
chain times an `r_{d'+1} × 1` column vector. -/
theorem eval_eq_row_mul_interior_mul_col [NeZero (r 0)] [NeZero (r (Fin.last (d' + 2)))]
    (T : TTDecomposition (d' + 2) n r R) (hr0 : r 0 = 1)
    (hrd : r (Fin.last (d' + 2)) = 1) (i : (p : Fin (d' + 2)) → Fin (n p)) :
    T.eval i =
      ((T.slice ⟨0, by omega⟩ (i ⟨0, by omega⟩)).submatrix (finCongr hr0).symm id *
        ttInteriorChain T d' le_rfl i *
        (T.slice ⟨d' + 1, by omega⟩ (i ⟨d' + 1, by omega⟩)).submatrix id
          (finCongr hrd).symm) 0 0 := by
  have hpref :
      T.prefixMat (d' + 2) le_rfl i =
        T.slice ⟨0, by omega⟩ (i ⟨0, by omega⟩) * ttInteriorChain T d' le_rfl i *
          T.slice ⟨d' + 1, by omega⟩ (i ⟨d' + 1, by omega⟩) := by
    rw [prefixMat_succ, prefixMat_succ_eq_slice_zero_mul_interior T d' le_rfl i]
  have hrow : (finCongr hr0).symm (0 : Fin 1) = ⟨0, NeZero.pos (r 0)⟩ :=
    Subsingleton.elim (α := Fin (r 0)) (h := by rw [hr0]; infer_instance) _ _
  have hcol : (finCongr hrd).symm (0 : Fin 1) = ⟨0, NeZero.pos (r (Fin.last (d' + 2)))⟩ :=
    Subsingleton.elim (α := Fin (r (Fin.last (d' + 2)))) (h := by rw [hrd]; infer_instance) _ _
  have hL : ∀ j₁ : Fin (r ⟨1, by omega⟩),
      (T.slice ⟨0, by omega⟩ (i ⟨0, by omega⟩)).submatrix (finCongr hr0).symm id 0 j₁ =
        T.slice ⟨0, by omega⟩ (i ⟨0, by omega⟩) ⟨0, NeZero.pos (r 0)⟩ j₁ := fun j₁ ↦ by
    erw [Matrix.submatrix_apply, id_eq, hrow]; rfl
  rw [eval_def, hpref]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·)
    (Finset.sum_congr rfl fun j₁ _ ↦ congrArg (· * _) (hL j₁).symm) ?_
  erw [Matrix.submatrix_apply, id_eq, hcol]

/-- Interior slice-sum matrix chain `∏_{p=1}^{k} ttSumSliceMat T p` for `k ≤ d'`. -/
def ttInteriorPartitionChain (T : TTDecomposition (d' + 2) n r R) :
    (k : ℕ) → (hk : k ≤ d') →
      Matrix (Fin (r ⟨1, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) R
  | 0, _ => 1
  | k + 1, hk =>
      ttInteriorPartitionChain T k (Nat.le_of_succ_le hk) *
        ttSumSliceMat T ⟨k + 1, by omega⟩

/-- Base case `k = 0` of `ttInteriorPartitionChain`. -/
@[simp, grind =] theorem ttInteriorPartitionChain_zero (T : TTDecomposition (d' + 2) n r R)
    (h₀ : 0 ≤ d') : ttInteriorPartitionChain T 0 h₀ = 1 := by rfl

/-- Step equation `k + 1` of `ttInteriorPartitionChain`. -/
@[simp, grind =] theorem ttInteriorPartitionChain_succ (T : TTDecomposition (d' + 2) n r R)
    (k : ℕ) (hk : k + 1 ≤ d') :
    ttInteriorPartitionChain T (k + 1) hk =
      ttInteriorPartitionChain T k (Nat.le_of_succ_le hk) *
        ttSumSliceMat T ⟨k + 1, by omega⟩ := by rfl

private lemma ttPartitionChain_succ_eq_sumSlice_zero_mul_interior
    (T : TTDecomposition (d' + 2) n r R) (k : ℕ) (hk : k ≤ d') :
    ttPartitionChain T (k + 1) (by omega) =
      ttSumSliceMat T ⟨0, by omega⟩ * ttInteriorPartitionChain T k hk := by
  induction k with
  | zero =>
    rw [ttPartitionChain_succ, ttPartitionChain_zero, Matrix.one_mul,
      ttInteriorPartitionChain_zero, Matrix.mul_one]
  | succ k ih =>
    rw [ttPartitionChain_succ, ih (Nat.le_of_succ_le hk), ttInteriorPartitionChain_succ,
      Matrix.mul_assoc]

/-- Boundary-interior-boundary partition-function factorization for `d = d' + 2` with unit boundary
ranks `r 0 = 1` and `r (Fin.last (d' + 2)) = 1`: summing `T.eval i` equals the product of the
`1 × r_1` summed row vector, the interior slice-sum matrix chain, and the `r_{d'+1} × 1` summed
column vector. -/
theorem sum_eval_eq_row_mul_interior_mul_col [NeZero (r 0)] [NeZero (r (Fin.last (d' + 2)))]
    (T : TTDecomposition (d' + 2) n r R) (hr0 : r 0 = 1) (hrd : r (Fin.last (d' + 2)) = 1) :
    ∑ i : (p : Fin (d' + 2)) → Fin (n p), T.eval i =
      ((ttSumSliceMat T ⟨0, by omega⟩).submatrix (finCongr hr0).symm id *
        ttInteriorPartitionChain T d' le_rfl *
        (ttSumSliceMat T ⟨d' + 1, by omega⟩).submatrix id (finCongr hrd).symm) 0 0 := by
  have hchain :
      ttPartitionChain T (d' + 2) le_rfl =
        ttSumSliceMat T ⟨0, by omega⟩ * ttInteriorPartitionChain T d' le_rfl *
          ttSumSliceMat T ⟨d' + 1, by omega⟩ := by
    rw [ttPartitionChain_succ, ttPartitionChain_succ_eq_sumSlice_zero_mul_interior T d' le_rfl]
  have hrow : (finCongr hr0).symm (0 : Fin 1) = ⟨0, NeZero.pos (r 0)⟩ :=
    Subsingleton.elim (α := Fin (r 0)) (h := by rw [hr0]; infer_instance) _ _
  have hcol : (finCongr hrd).symm (0 : Fin 1) = ⟨0, NeZero.pos (r (Fin.last (d' + 2)))⟩ :=
    Subsingleton.elim (α := Fin (r (Fin.last (d' + 2)))) (h := by rw [hrd]; infer_instance) _ _
  have hL : ∀ j₁ : Fin (r ⟨1, by omega⟩),
      (ttSumSliceMat T ⟨0, by omega⟩).submatrix (finCongr hr0).symm id 0 j₁ =
        ttSumSliceMat T ⟨0, by omega⟩ ⟨0, NeZero.pos (r 0)⟩ j₁ := fun j₁ ↦ by
    erw [Matrix.submatrix_apply, id_eq, hrow]; rfl
  rw [sum_eval_eq_ttPartitionChain T, hchain]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·)
    (Finset.sum_congr rfl fun j₁ _ ↦ congrArg (· * _) (hL j₁).symm) ?_
  erw [Matrix.submatrix_apply, id_eq, hcol]

end BoundaryFactorization

/-! ### 2. Bivariate non-negative matrix factorization and non-negative tensor trains -/

open scoped Matrix

section NMF

/-- Bivariate low-rank matrix factorization `U * Vᵀ` for `n × r` matrices `U` and `V`. -/
def nmfMatrix {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ := U * Vᵀ

/-- Definitional expansion of `nmfMatrix`. -/
theorem nmfMatrix_def {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) : nmfMatrix U V = U * Vᵀ := by rfl

/-- Entrywise evaluation of `nmfMatrix`. -/
@[simp, grind =] theorem nmfMatrix_apply {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ)
    (i j : Fin n) : nmfMatrix U V i j = ∑ α : Fin r, U i α * V j α := by
  simp [nmfMatrix_def, Matrix.mul_apply]

/-- Nonnegativity of `U * Vᵀ` from entrywise nonnegativity of `U` and `V`. -/
theorem nmfMatrix_nonneg {n r : ℕ} {U V : Matrix (Fin n) (Fin r) ℝ}
    (hU : ∀ i α, 0 ≤ U i α) (hV : ∀ j α, 0 ≤ V j α) : ∀ i j, 0 ≤ nmfMatrix U V i j := by
  intro i j
  rw [nmfMatrix_apply]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hU i α) (hV j α)

/-- Strict positivity of `U * Vᵀ` when `0 < r` and `U`, `V` have strictly positive entries. -/
theorem nmfMatrix_pos {n r : ℕ} {U V : Matrix (Fin n) (Fin r) ℝ} (hr : 0 < r)
    (hU : ∀ i α, 0 < U i α) (hV : ∀ j α, 0 < V j α) : ∀ i j, 0 < nmfMatrix U V i j := by
  intro i j
  rw [nmfMatrix_apply]
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Finset.sum_pos (fun α _ ↦ mul_pos (hU i α) (hV j α)) Finset.univ_nonempty

/-- Scalar storage cost `2 * n * r` for storing two `n × r` NMF factors `U` and `V`. -/
def nmfStorageCount (n r : ℕ) : ℕ := 2 * n * r

/-- Definitional expansion of `nmfStorageCount`. -/
theorem nmfStorageCount_def (n r : ℕ) : nmfStorageCount n r = 2 * n * r := by rfl

/-- For `0 < n`, storing the `n × r` NMF factors takes strictly fewer parameters than storing the
full `n × n` matrix if and only if `2 * r < n`. -/
theorem nmfStorageCount_lt_sq {n r : ℕ} (hn : 0 < n) :
    nmfStorageCount n r < n ^ 2 ↔ 2 * r < n := by
  rw [nmfStorageCount_def, show 2 * n * r = (2 * r) * n by ring, sq]
  exact Nat.mul_lt_mul_right hn

end NMF

section NonnegTT

/-- Entrywise nonnegativity predicate for a real tensor-train decomposition's cores. -/
def IsNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) : Prop :=
  ∀ p α s β, 0 ≤ T.cores p α s β

/-- Definitional expansion of `IsNonnegTTCores`. -/
theorem isNonnegTTCores_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) :
    IsNonnegTTCores T ↔ ∀ p α s β, 0 ≤ T.cores p α s β := Iff.rfl

/-- Simplification equivalence for `IsNonnegTTCores`. -/
@[simp, grind =] theorem isNonnegTTCores_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) :
    IsNonnegTTCores T ↔ ∀ p α s β, 0 ≤ T.cores p α s β := Iff.rfl

/-- Entrywise strict positivity predicate for a real tensor-train decomposition's cores. -/
def IsPosTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) : Prop :=
  ∀ p α s β, 0 < T.cores p α s β

/-- Definitional expansion of `IsPosTTCores`. -/
theorem isPosTTCores_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) :
    IsPosTTCores T ↔ ∀ p α s β, 0 < T.cores p α s β := Iff.rfl

/-- Simplification equivalence for `IsPosTTCores`. -/
@[simp, grind =] theorem isPosTTCores_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d n r ℝ) :
    IsPosTTCores T ↔ ∀ p α s β, 0 < T.cores p α s β := Iff.rfl

/-- Strictly positive TT cores are entrywise nonnegative. -/
theorem isNonnegTTCores_of_isPosTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T : TensorTrain.TTDecomposition d n r ℝ} (hT : IsPosTTCores T) : IsNonnegTTCores T :=
  fun p α s β ↦ le_of_lt (hT p α s β)

/-- Every prefix contraction matrix of a nonnegative TT decomposition is entrywise nonnegative. -/
theorem prefixMat_nonneg_of_isNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T : TensorTrain.TTDecomposition d n r ℝ} (hT : IsNonnegTTCores T) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩))
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) : 0 ≤ T.prefixMat k hk i α β := by
  induction k with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun γ _ ↦ mul_nonneg (ih (Nat.le_of_succ_le hk) γ) ?_
    rw [TensorTrain.TTDecomposition.slice_apply]
    exact hT ⟨k, hk⟩ γ (i ⟨k, hk⟩) β

/-- A nonnegative tensor-train decomposition evaluates entrywise nonnegatively across the full
multi-index grid. -/
theorem eval_nonneg_of_isNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {T : TensorTrain.TTDecomposition d n r ℝ}
    (hT : IsNonnegTTCores T) (i : (p : Fin d) → Fin (n p)) : 0 ≤ T.eval i := by
  rw [TensorTrain.TTDecomposition.eval_def]
  exact prefixMat_nonneg_of_isNonnegTTCores hT d le_rfl i _ _

/-- For `1 ≤ k ≤ d` and nonzero bond ranks, every prefix contraction matrix of a strictly positive
TT decomposition is entrywise strictly positive. -/
theorem prefixMat_pos_of_isPosTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [∀ m : Fin (d + 1), NeZero (r m)] {T : TensorTrain.TTDecomposition d n r ℝ}
    (hT : IsPosTTCores T) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    0 < T.prefixMat k hk i α β := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        TensorTrain.TTDecomposition.slice_apply]
      exact hT ⟨0, hk⟩ α (i ⟨0, hk⟩) β
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hne : Nonempty (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) :=
        ⟨⟨0, NeZero.pos (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)⟩⟩
      refine Finset.sum_pos (fun γ _ ↦ mul_pos (ih hkpos (Nat.le_of_succ_le hk) γ) ?_)
        Finset.univ_nonempty
      rw [TensorTrain.TTDecomposition.slice_apply]
      exact hT ⟨k, hk⟩ γ (i ⟨k, hk⟩) β

/-- Under nonzero bond ranks, a strictly positive TT decomposition evaluates strictly positively at
every multi-index. -/
theorem eval_pos_of_isPosTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [∀ m : Fin (d + 1), NeZero (r m)] {T : TensorTrain.TTDecomposition d n r ℝ}
    (hT : IsPosTTCores T) (i : (p : Fin d) → Fin (n p)) : 0 < T.eval i := by
  rw [TensorTrain.TTDecomposition.eval_def]
  cases d with
  | zero =>
    have h0 : (⟨0, NeZero.pos (r 0)⟩ : Fin (r 0)) =
        ⟨0, NeZero.pos (r (Fin.last 0))⟩ := rfl
    rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply, ite_eq_left]
    · exact zero_lt_one
    · exact h0
  | succ d' =>
    exact prefixMat_pos_of_isPosTTCores hT (Nat.succ_pos d') le_rfl i _ _

/-- Each summed slice matrix `ttSumSliceMat T p` of a nonnegative TT decomposition is entrywise
nonnegative. -/
theorem ttSumSliceMat_nonneg_of_isNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T : TensorTrain.TTDecomposition d n r ℝ} (hT : IsNonnegTTCores T) (p : Fin d)
    (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) : 0 ≤ ttSumSliceMat T p α β := by
  rw [ttSumSliceMat_apply]
  exact Finset.sum_nonneg fun s _ ↦ hT p α s β

/-- Every partition-chain matrix `ttPartitionChain T k hk` of a nonnegative TT decomposition is
entrywise nonnegative. -/
theorem ttPartitionChain_nonneg_of_isNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {T : TensorTrain.TTDecomposition d n r ℝ} (hT : IsNonnegTTCores T) (k : ℕ) (hk : k ≤ d)
    (α : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    0 ≤ ttPartitionChain T k hk α β := by
  induction k with
  | zero =>
    rw [ttPartitionChain_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [ttPartitionChain_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (ih (Nat.le_of_succ_le hk) γ)
        (ttSumSliceMat_nonneg_of_isNonnegTTCores hT ⟨k, hk⟩ γ β)

/-- The partition function `Z = ∑ i, T.eval i` of a nonnegative TT decomposition is nonnegative. -/
theorem sum_eval_nonneg_of_isNonnegTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {T : TensorTrain.TTDecomposition d n r ℝ}
    (hT : IsNonnegTTCores T) : 0 ≤ ∑ i : (p : Fin d) → Fin (n p), T.eval i := by
  rw [sum_eval_eq_ttPartitionChain T]
  exact ttPartitionChain_nonneg_of_isNonnegTTCores hT d le_rfl _ _

/-- Under nonzero bond ranks and nonzero mode dimensions, the partition function `Z = ∑ i, T.eval i`
of a strictly positive TT decomposition is strictly positive. -/
theorem sum_eval_pos_of_isPosTTCores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [∀ m : Fin (d + 1), NeZero (r m)] [∀ p : Fin d, NeZero (n p)]
    {T : TensorTrain.TTDecomposition d n r ℝ} (hT : IsPosTTCores T) :
    0 < ∑ i : (p : Fin d) → Fin (n p), T.eval i := by
  have hne : Nonempty ((p : Fin d) → Fin (n p)) := ⟨fun p ↦ ⟨0, NeZero.pos (n p)⟩⟩
  exact Finset.sum_pos (fun i _ ↦ eval_pos_of_isPosTTCores hT i) Finset.univ_nonempty

end NonnegTT

section NMFBridge

/-- Uniform interior bond-rank profile `r` with unit boundary ranks `1` at bonds `0` and `d`. -/
def ttUniformRank (d r : ℕ) (k : Fin (d + 1)) : ℕ := if k.1 = 0 ∨ k.1 = d then 1 else r

/-- Definitional expansion of `ttUniformRank`. -/
theorem ttUniformRank_def (d r : ℕ) (k : Fin (d + 1)) :
    ttUniformRank d r k = if k.1 = 0 ∨ k.1 = d then 1 else r := by rfl

/-- Left boundary value of `ttUniformRank` is `1`. -/
@[simp, grind =] theorem ttUniformRank_zero (d r : ℕ) : ttUniformRank d r 0 = 1 := by
  simp [ttUniformRank_def]

/-- Right boundary value of `ttUniformRank` is `1`. -/
@[simp, grind =] theorem ttUniformRank_last (d r : ℕ) : ttUniformRank d r (Fin.last d) = 1 := by
  simp [ttUniformRank_def]

/-- Interior value of `ttUniformRank` for `0 < k < d`. -/
theorem ttUniformRank_interior {d r : ℕ} {k : Fin (d + 1)} (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) :
    ttUniformRank d r k = r := by
  simp [ttUniformRank_def, hk0, hkd]

/-- Left boundary rank of `ttUniformRank` is nonzero. -/
instance instNeZeroTtUniformRankZero (d r : ℕ) : NeZero (ttUniformRank d r 0) :=
  ⟨by simp⟩

/-- Right boundary rank of `ttUniformRank` is nonzero. -/
instance instNeZeroTtUniformRankLast (d r : ℕ) : NeZero (ttUniformRank d r (Fin.last d)) :=
  ⟨by simp⟩

/-- Embedding a bivariate matrix factorization `U * Vᵀ` as a `d = 2` tensor-train decomposition
with bond profile `ttUniformRank 2 r`. -/
def nmfToTT {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) :
    TensorTrain.TTDecomposition 2 (fun _ ↦ n) (ttUniformRank 2 r) ℝ where
  cores p α s β :=
    match p with
    | ⟨0, _⟩ => U s (Fin.cast rfl β)
    | ⟨1, _⟩ => V s (Fin.cast rfl α)

/-- Evaluating `nmfToTT U V` at `(i 0, i 1)` recovers `nmfMatrix U V (i 0) (i 1)`. -/
theorem eval_nmfToTT {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) (i : Fin 2 → Fin n) :
    (nmfToTT U V).eval i = nmfMatrix U V (i 0) (i 1) := by
  rw [TensorTrain.TTDecomposition.eval_def,
    TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero,
    Matrix.one_mul, Matrix.mul_apply, nmfMatrix_apply]
  refine Fintype.sum_equiv (finCongr (show ttUniformRank 2 r ⟨1, by omega⟩ = r by rfl)) _ _
    fun γ ↦ ?_
  simp only [TensorTrain.TTDecomposition.slice_apply, nmfToTT]
  rfl

/-- `nmfToTT U V` has nonnegative TT cores if and only if both `U` and `V` are entrywise
nonnegative. -/
theorem isNonnegTTCores_nmfToTT_iff {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) :
    IsNonnegTTCores (nmfToTT U V) ↔ (∀ i α, 0 ≤ U i α) ∧ (∀ j α, 0 ≤ V j α) := by
  constructor
  · intro h
    refine ⟨fun i α ↦ ?_, fun j α ↦ ?_⟩
    · have hp := h 0 ⟨0, by simp [ttUniformRank_def]⟩ i (Fin.cast rfl α)
      simp only [nmfToTT] at hp; exact hp
    · have hp := h 1 (Fin.cast rfl α) j ⟨0, by simp [ttUniformRank_def]⟩
      simp only [nmfToTT] at hp; exact hp
  · rintro ⟨hU, hV⟩ p α s β
    fin_cases p
    · simpa [nmfToTT] using hU s _
    · simpa [nmfToTT] using hV s _

end NMFBridge

/-! ### 3. Parameter counts and Section 3.3 comparison -/

section StorageComparison

/-- Scalar parameter count of a uniform order-`d`, mode-size-`n`, interior-rank-`r` tensor-train
decomposition with unit boundary ranks `1` at `k = 0` and `k = d`. -/
def ttUniformStorage (d n r : ℕ) : ℕ :=
  TensorTrain.storageCount d (fun _ ↦ n) (fun k ↦ if k.1 = 0 ∨ k.1 = d then 1 else r)

/-- Definitional expansion of `ttUniformStorage`. -/
theorem ttUniformStorage_def (d n r : ℕ) :
    ttUniformStorage d n r =
      TensorTrain.storageCount d (fun _ ↦ n) (fun k ↦ if k.1 = 0 ∨ k.1 = d then 1 else r) := by
  rfl

/-- At `d = 2`, `ttUniformStorage 2 n r` coincides with `nmfStorageCount n r = 2 * n * r`. -/
theorem ttUniformStorage_two (n r : ℕ) : ttUniformStorage 2 n r = nmfStorageCount n r := by
  rw [ttUniformStorage_def, TensorTrain.storageCount_def, Fin.sum_univ_two, nmfStorageCount_def]
  simp; ring

/-- Exact closed form for uniform tensor-train parameter count when `2 ≤ d`:
`2 * n * r + (d - 2) * n * r ^ 2`. -/
theorem ttUniformStorage_eq {d n r : ℕ} (hd : 2 ≤ d) :
    ttUniformStorage d n r = 2 * n * r + (d - 2) * n * r ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [ttUniformStorage_def, TensorTrain.storageCount_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hzero :
      (if (0 : Fin (m + 2)).castSucc.1 = 0 ∨ (0 : Fin (m + 2)).castSucc.1 = m + 2 then 1 else r) *
        n * (if (0 : Fin (m + 2)).succ.1 = 0 ∨ (0 : Fin (m + 2)).succ.1 = m + 2 then 1 else r) =
        n * r := by
    simp
  have hlast :
      (if (Fin.last m).succ.castSucc.1 = 0 ∨ (Fin.last m).succ.castSucc.1 = m + 2 then 1 else r) *
        n * (if (Fin.last m).succ.succ.1 = 0 ∨ (Fin.last m).succ.succ.1 = m + 2 then 1 else r) =
        n * r := by
    simp; ring
  have hmid :
      ∀ k : Fin m,
        (if k.castSucc.succ.castSucc.1 = 0 ∨ k.castSucc.succ.castSucc.1 = m + 2 then 1 else r) *
          n * (if k.castSucc.succ.succ.1 = 0 ∨ k.castSucc.succ.succ.1 = m + 2 then 1 else r) =
          n * r ^ 2 := by
    intro k
    have h1 : k.castSucc.succ.castSucc.1 ≠ 0 ∧ k.castSucc.succ.castSucc.1 ≠ m + 2 := by
      simp; omega
    have h2 : k.castSucc.succ.succ.1 ≠ 0 ∧ k.castSucc.succ.succ.1 ≠ m + 2 := by
      simp; omega
    simp only [h1.1, h1.2, h2.1, h2.2, or_self, ↓reduceIte]
    ring
  rw [hzero, hlast]
  simp_rw [hmid]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.add_sub_cancel]
  ring

/-- Scalar parameter count of a complete binary-tree hierarchical Tucker (NHT) decomposition of
depth `L` (`d = 2 ^ L` leaves of size `n × r`, `2 ^ L - 2` middle nodes of size `r × r × r`, and
`1` root node of size `r × r`). -/
def nhtBinaryStorage (L n r : ℕ) : ℕ :=
  2 ^ L * n * r + (2 ^ L - 2) * r ^ 3 + r ^ 2

/-- Definitional expansion of `nhtBinaryStorage`. -/
theorem nhtBinaryStorage_def (L n r : ℕ) :
    nhtBinaryStorage L n r = 2 ^ L * n * r + (2 ^ L - 2) * r ^ 3 + r ^ 2 := by rfl

private lemma sum_pow_two_Ico {L : ℕ} (hL : 1 ≤ L) :
    ∑ l ∈ Finset.Ico 1 L, 2 ^ l = 2 ^ L - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1),
      ih (by omega)]
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ k + 1)
    rw [pow_succ']
    omega

/-- Level-by-level decomposition of `nhtBinaryStorage L n r` for `1 ≤ L` into the `r ^ 2` root
parameters, `∑_{l=1}^{L-1} 2 ^ l * r ^ 3` middle-node parameters, and `2 ^ L * n * r` leaf
parameters. -/
theorem nhtBinaryStorage_eq_level_sum {L n r : ℕ} (hL : 1 ≤ L) :
    nhtBinaryStorage L n r = r ^ 2 + (∑ l ∈ Finset.Ico 1 L, 2 ^ l * r ^ 3) + 2 ^ L * n * r := by
  rw [nhtBinaryStorage_def, ← Finset.sum_mul, sum_pow_two_Ico hL]
  ring

/-- The `O(d * r ^ 3 + d * n * r)` upper bound for complete binary-tree NHT parameter count at
depth `1 ≤ L` (`d = 2 ^ L`). -/
theorem nhtBinaryStorage_le {L n r : ℕ} (hL : 1 ≤ L) :
    nhtBinaryStorage L n r ≤ 2 ^ L * r ^ 3 + 2 ^ L * n * r := by
  have h2 : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hL
  have hr23 : r ^ 2 ≤ r ^ 3 := by
    cases r with
    | zero => simp
    | succ r' =>
      calc (r' + 1) ^ 2 = (r' + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (r' + 1) ^ 2 * (r' + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (r' + 1) ^ 3 := by ring
  calc nhtBinaryStorage L n r
      = 2 ^ L * n * r + (2 ^ L - 2) * r ^ 3 + r ^ 2 := nhtBinaryStorage_def L n r
    _ ≤ 2 ^ L * n * r + (2 ^ L - 2) * r ^ 3 + r ^ 3 := by omega
    _ = 2 ^ L * n * r + (2 ^ L - 2 + 1) * r ^ 3 := by ring
    _ ≤ 2 ^ L * n * r + 2 ^ L * r ^ 3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = 2 ^ L * r ^ 3 + 2 ^ L * n * r := by ring

/-- Exact NHT parameter count `91924` at the Section 3.3 ablation setting (`d = 32` i.e. `L = 5`,
`n = 21`, `ρ_HT = 14`). -/
theorem nhtBinaryStorage_ablation : nhtBinaryStorage 5 21 14 = 91924 := by
  rw [nhtBinaryStorage_def]; norm_num

/-- Exact uniform TT parameter count `63420` at the Section 3.3 ablation setting (`d = 32`,
`n = 21`, `ρ_TT = 10`). -/
theorem ttUniformStorage_ablation_ten : ttUniformStorage 32 21 10 = 63420 := by
  rw [ttUniformStorage_eq (by omega)]; norm_num

/-- Exact uniform TT parameter count `124068` at the Section 3.3 ablation setting (`d = 32`,
`n = 21`, `ρ_TT = 14`). -/
theorem ttUniformStorage_ablation_fourteen : ttUniformStorage 32 21 14 = 124068 := by
  rw [ttUniformStorage_eq (by omega)]; norm_num

/-- At Section 3.3 ablation parameters (`d = 32`, `n = 21`), the `ρ_TT = 10` NTT ansatz has
strictly fewer parameters than the `ρ_HT = 14` NHT ansatz (`63420 < 91924`). -/
theorem ttUniformStorage_ablation_ten_lt_nht :
    ttUniformStorage 32 21 10 < nhtBinaryStorage 5 21 14 := by
  rw [ttUniformStorage_ablation_ten, nhtBinaryStorage_ablation]; norm_num

/-- At Section 3.3 ablation parameters (`d = 32`, `n = 21`), the `ρ_HT = 14` NHT ansatz has
strictly fewer parameters than the equal-rank `ρ_TT = 14` NTT ansatz (`91924 < 124068`). -/
theorem nhtBinaryStorage_ablation_lt_fourteen :
    nhtBinaryStorage 5 21 14 < ttUniformStorage 32 21 14 := by
  rw [nhtBinaryStorage_ablation, ttUniformStorage_ablation_fourteen]; norm_num

/-- General leading-order comparison for `1 ≤ L`: whenever `ρHT ^ 3 ≤ n * ρTT ^ 2`, NHT storage
is bounded by TT storage plus the leaf and root remainder `2 ^ L * n * ρHT + ρHT ^ 2`. -/
theorem nhtBinaryStorage_le_ttUniformStorage_add {L n ρHT ρTT : ℕ} (hL : 1 ≤ L)
    (hdom : ρHT ^ 3 ≤ n * ρTT ^ 2) :
    nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT + 2 ^ L * n * ρHT + ρHT ^ 2 := by
  have hd : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hL
  rw [nhtBinaryStorage_def, ttUniformStorage_eq hd]
  have hmid : (2 ^ L - 2) * ρHT ^ 3 ≤ (2 ^ L - 2) * n * ρTT ^ 2 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hdom
  omega

/-- Full parameter comparison for `1 ≤ L`: if `ρHT ^ 3 ≤ n * ρTT ^ 2` and the leaf-and-root terms
satisfy `2 ^ L * n * ρHT + ρHT ^ 2 ≤ 2 * n * ρTT`, then NHT uses at most as many parameters as
TT. -/
theorem nhtBinaryStorage_le_ttUniformStorage_of_one_le {L n ρHT ρTT : ℕ} (hL : 1 ≤ L)
    (hdom : ρHT ^ 3 ≤ n * ρTT ^ 2) (hbd : 2 ^ L * n * ρHT + ρHT ^ 2 ≤ 2 * n * ρTT) :
    nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT := by
  have hd : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hL
  rw [nhtBinaryStorage_def, ttUniformStorage_eq hd]
  have hmid : (2 ^ L - 2) * ρHT ^ 3 ≤ (2 ^ L - 2) * n * ρTT ^ 2 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hdom
  omega

private lemma pow_two_mul_split {L a : ℕ} (h2 : 2 ≤ 2 ^ L) :
    2 ^ L * a = 2 * a + (2 ^ L - 2) * a := by
  calc 2 ^ L * a = (2 + (2 ^ L - 2)) * a := by rw [Nat.add_sub_of_le h2]
    _ = 2 * a + (2 ^ L - 2) * a := by ring

/-- Full parameter comparison for `2 ≤ L` (`d ≥ 4`): if `ρHT ^ 3 + 2 * n * ρHT + ρHT ^ 2 ≤
n * ρTT ^ 2`, then NHT uses at most as many parameters as TT (applicable directly at the Section 3.3
equal-rank parameters `L = 5, n = 21, ρHT = ρTT = 14`). -/
theorem nhtBinaryStorage_le_ttUniformStorage_of_two_le {L n ρHT ρTT : ℕ} (hL : 2 ≤ L)
    (hdom : ρHT ^ 3 + 2 * n * ρHT + ρHT ^ 2 ≤ n * ρTT ^ 2) :
    nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT := by
  have hd : 4 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hL
  rw [nhtBinaryStorage_def, ttUniformStorage_eq (by omega : 2 ≤ 2 ^ L)]
  have hleaf : 2 * n * ρHT ≤ (2 ^ L - 2) * (n * ρHT) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hroot : ρHT ^ 2 ≤ (2 ^ L - 2) * ρHT ^ 2 := by
    simpa using Nat.mul_le_mul_right (ρHT ^ 2) (by omega : 1 ≤ 2 ^ L - 2)
  have hbound :
      (2 ^ L - 2) * (ρHT ^ 3 + 2 * n * ρHT + ρHT ^ 2) ≤ (2 ^ L - 2) * n * ρTT ^ 2 := by
    rw [Nat.mul_assoc (2 ^ L - 2) n (ρTT ^ 2)]; exact Nat.mul_le_mul_left _ hdom
  have hexp : 2 ^ L * n * ρHT = 2 * n * ρHT + (2 ^ L - 2) * (n * ρHT) := by
    rw [mul_assoc, pow_two_mul_split (by omega : 2 ≤ 2 ^ L)]; ring
  calc 2 ^ L * n * ρHT + (2 ^ L - 2) * ρHT ^ 3 + ρHT ^ 2
      = 2 * n * ρHT + (2 ^ L - 2) * (n * ρHT) + (2 ^ L - 2) * ρHT ^ 3 + ρHT ^ 2 := by omega
    _ ≤ (2 ^ L - 2) * (n * ρHT) + (2 ^ L - 2) * (n * ρHT) + (2 ^ L - 2) * ρHT ^ 3 +
          (2 ^ L - 2) * ρHT ^ 2 := by omega
    _ = (2 ^ L - 2) * (ρHT ^ 3 + 2 * n * ρHT + ρHT ^ 2) := by ring
    _ ≤ (2 ^ L - 2) * n * ρTT ^ 2 := hbound
    _ ≤ 2 * n * ρTT + (2 ^ L - 2) * n * ρTT ^ 2 := Nat.le_add_left _ _

/-- Sharper parameter comparison for `2 ≤ L` when `ρHT ≤ ρTT`: assuming `ρHT ^ 3 + n * ρHT +
ρHT ^ 2 ≤ n * ρTT ^ 2` suffices for `nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT`. -/
theorem nhtBinaryStorage_le_ttUniformStorage_of_rank_le {L n ρHT ρTT : ℕ} (hL : 2 ≤ L)
    (hr : ρHT ≤ ρTT) (hdom : ρHT ^ 3 + n * ρHT + ρHT ^ 2 ≤ n * ρTT ^ 2) :
    nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT := by
  have hd : 4 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hL
  rw [nhtBinaryStorage_def, ttUniformStorage_eq (by omega : 2 ≤ 2 ^ L)]
  have h2nr : 2 * n * ρHT ≤ 2 * n * ρTT := Nat.mul_le_mul_left _ hr
  have hroot : ρHT ^ 2 ≤ (2 ^ L - 2) * ρHT ^ 2 := by
    simpa using Nat.mul_le_mul_right (ρHT ^ 2) (by omega : 1 ≤ 2 ^ L - 2)
  have hbound :
      (2 ^ L - 2) * (ρHT ^ 3 + n * ρHT + ρHT ^ 2) ≤ (2 ^ L - 2) * n * ρTT ^ 2 := by
    rw [Nat.mul_assoc (2 ^ L - 2) n (ρTT ^ 2)]; exact Nat.mul_le_mul_left _ hdom
  have hexp : 2 ^ L * n * ρHT = 2 * n * ρHT + (2 ^ L - 2) * (n * ρHT) := by
    rw [mul_assoc, pow_two_mul_split (by omega : 2 ≤ 2 ^ L)]; ring
  calc 2 ^ L * n * ρHT + (2 ^ L - 2) * ρHT ^ 3 + ρHT ^ 2
      = 2 * n * ρHT + ((2 ^ L - 2) * (n * ρHT) + (2 ^ L - 2) * ρHT ^ 3 + ρHT ^ 2) := by omega
    _ ≤ 2 * n * ρTT + ((2 ^ L - 2) * (n * ρHT) + (2 ^ L - 2) * ρHT ^ 3 +
          (2 ^ L - 2) * ρHT ^ 2) := by omega
    _ = 2 * n * ρTT + (2 ^ L - 2) * (ρHT ^ 3 + n * ρHT + ρHT ^ 2) := by ring
    _ ≤ 2 * n * ρTT + (2 ^ L - 2) * n * ρTT ^ 2 := Nat.add_le_add_left hbound _

/-- Sharpness witness showing that `1 ≤ L` and `ρHT ^ 3 ≤ n * ρTT ^ 2` alone do not force
`nhtBinaryStorage L n ρHT ≤ ttUniformStorage (2 ^ L) n ρTT`: at `L = 5, n = 21, ρHT = 14,
ρTT = 12`, `14 ^ 3 ≤ 21 * 12 ^ 2` (`2744 ≤ 3024`) while `91224 < 91924`. -/
theorem exists_lt_nhtBinaryStorage_of_cube_le :
    ∃ L n ρHT ρTT : ℕ, 1 ≤ L ∧ ρHT ^ 3 ≤ n * ρTT ^ 2 ∧
      ttUniformStorage (2 ^ L) n ρTT < nhtBinaryStorage L n ρHT := by
  refine ⟨5, 21, 14, 12, by omega, by norm_num, ?_⟩
  rw [nhtBinaryStorage_def, ttUniformStorage_eq (by norm_num : 2 ≤ 2 ^ 5)]
  norm_num

end StorageComparison

/-! ### 4. Concrete non-vacuity and sign-problem witnesses -/

section Witnesses

/-- Positive NMF non-vacuity witness on `d = 2, n = 2`: nonnegative `2 × 2` factors `U, V` produce
a strictly positive, non-constant matrix `nmfMatrix U V` with
`nmfMatrix U V 0 0 ≠ nmfMatrix U V 1 0`. -/
theorem exists_nmfMatrix_pos_fin_two :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i α, 0 ≤ U i α) ∧ (∀ j α, 0 ≤ V j α) ∧
      (∀ i j, 0 < nmfMatrix U V i j) ∧ nmfMatrix U V 0 0 ≠ nmfMatrix U V 1 0 := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i α ↦ if i = α then 2 else 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j α ↦ (j.1 + 1 : ℝ) * (α.1 + 1 : ℝ)
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · intro i α; dsimp [U]; split_ifs <;> norm_num
  · intro j α; dsimp [V]; positivity
  · exact nmfMatrix_pos (by omega : 0 < 2)
      (fun i α ↦ by dsimp [U]; split_ifs <;> norm_num)
      (fun j α ↦ by dsimp [V]; positivity)
  · simp [U, V, nmfMatrix_apply, Fin.sum_univ_two]; norm_num

/-- Sign-problem counterexample for unconstrained NMF on `d = 2, n = 2`: without nonnegativity of
the factors `U, V`, `nmfMatrix U V` can take negative entries. -/
theorem exists_nmfMatrix_neg_entry_fin_two :
    ∃ U V : Matrix (Fin 2) (Fin 1) ℝ, nmfMatrix U V 0 1 < 0 := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else -1
  refine ⟨U, V, ?_⟩
  simp [U, V, nmfMatrix_apply]

/-- Concrete NMF parameter-reduction witness: at `n = 3, r = 1`, `nmfStorageCount 3 1 < 3 ^ 2`
(`6 < 9`). -/
theorem exists_nmfStorageCount_lt_sq :
    ∃ n r : ℕ, 0 < n ∧ nmfStorageCount n r < n ^ 2 := by
  refine ⟨3, 1, by omega, ?_⟩
  exact (nmfStorageCount_lt_sq (by omega : 0 < 3)).mpr (by omega)

/-- Positive rank-2 non-negative tensor-train (NTT) non-vacuity witness on `d = 2, n = 2`:
an explicit `2`-mode TT decomposition of interior rank `2` with strictly positive cores, strictly
positive non-constant evaluations, and exact partition-function equality
`∑ i, T.eval i = ttPartitionChain T 2 le_rfl 0 0` (`= 21`). -/
theorem exists_pos_ntt_fin_two :
    ∃ T : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) (ttUniformRank 2 2) ℝ,
      IsPosTTCores T ∧ IsNonnegTTCores T ∧
      (∀ i, 0 < T.eval i) ∧
      T.eval (fun _ ↦ 0) ≠ T.eval (fun _ ↦ 1) ∧
      ∑ i : (p : Fin 2) → Fin 2, T.eval i =
        ttPartitionChain T 2 le_rfl
          ⟨0, NeZero.pos (ttUniformRank 2 2 0)⟩ ⟨0, NeZero.pos (ttUniformRank 2 2 (Fin.last 2))⟩ ∧
      ∑ i : (p : Fin 2) → Fin 2, T.eval i = 21 := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s β ↦ if s = β then 2 else 1
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun s α ↦ if s = 0 then (if α = 0 then 1 else 2) else (if α = 0 then 3 else 1)
  let T := nmfToTT U V
  have hpos : IsPosTTCores T := by
    intro p α s β
    fin_cases p
    · dsimp [T, nmfToTT, U]; split_ifs <;> norm_num
    · dsimp [T, nmfToTT, V]; split_ifs <;> norm_num
  have hnonneg : IsNonnegTTCores T := isNonnegTTCores_of_isPosTTCores hpos
  have heval_pos : ∀ i, 0 < T.eval i := fun i ↦ by
    rw [eval_nmfToTT]
    exact nmfMatrix_pos (by omega : 0 < 2)
      (fun s β ↦ by dsimp [U]; split_ifs <;> norm_num)
      (fun s α ↦ by dsimp [V]; split_ifs <;> norm_num) _ _
  have hne : T.eval (fun _ ↦ 0) ≠ T.eval (fun _ ↦ 1) := by
    rw [eval_nmfToTT, eval_nmfToTT]
    simp [U, V, nmfMatrix_apply, Fin.sum_univ_two]
  have hsum : ∑ i : (p : Fin 2) → Fin 2, T.eval i = 21 := by
    have hsplit :
        ∑ i : (p : Fin 2) → Fin 2, T.eval i =
          ∑ a : Fin 2, ∑ b : Fin 2, nmfMatrix U V a b := by
      let e : Fin 2 × Fin 2 ≃ ((p : Fin 2) → Fin 2) :=
        { toFun := fun ab p ↦ if p = 0 then ab.1 else ab.2
          invFun := fun i ↦ (i 0, i 1)
          left_inv := fun _ ↦ rfl
          right_inv := fun i ↦ funext fun p ↦ by fin_cases p <;> rfl }
      rw [← Fintype.sum_equiv e (fun ab ↦ nmfMatrix U V ab.1 ab.2) (fun i ↦ T.eval i)
        fun ab ↦ by rw [show T = nmfToTT U V from rfl, eval_nmfToTT]; simp [e],
        Fintype.sum_prod_type]
    rw [hsplit]
    simp [U, V, nmfMatrix_apply, Fin.sum_univ_two]; norm_num
  exact ⟨T, hpos, hnonneg, heval_pos, hne, sum_eval_eq_ttPartitionChain T, hsum⟩

/-- Sign-problem counterexample for unconstrained TT decompositions on `d = 2, n = 2`: when
`IsNonnegTTCores T` fails, `T.eval` can attain negative entries. -/
theorem exists_neg_eval_tt_fin_two :
    ∃ (T : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) (ttUniformRank 2 1) ℝ)
      (i : (p : Fin 2) → Fin 2), ¬ IsNonnegTTCores T ∧ T.eval i < 0 := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else -1
  let T := nmfToTT U V
  refine ⟨T, (fun p ↦ if p = 0 then 0 else 1), ?_, ?_⟩
  · intro h
    have h0 : 0 ≤ V 1 0 := ((isNonnegTTCores_nmfToTT_iff U V).mp h).2 1 0
    simp [V] at h0; norm_num at h0
  · rw [eval_nmfToTT]
    simp [U, V, nmfMatrix_apply]

end Witnesses

end Papers.arxiv_2606_23949
