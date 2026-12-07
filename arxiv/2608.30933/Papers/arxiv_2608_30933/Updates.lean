module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Factorisation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Goldfarb–Idnani Active-Set Factorisation Updates: Insertion and Deletion

Formalization of Section 6 (`sections/s6_updates.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`): orthogonal column insertion, full-column-rank
maintenance, cancellation-free Householder reflections under both textbook and Givens-matching
sign conventions, column deletion via sequential symmetric planar reflections, degenerate
row-exchange step up to sign, and packed upper-triangular column-major storage offsets.

## Main declarations

- **Column insertion & bordered triangular factor**: `Papers.arxiv_2608_30933.appendCol`,
  `borderUpper`, `borderUpper_isUpperTriangular`, `det_borderUpper`, `isUnit_borderUpper_iff`,
  `insertBlockW`, `insertBlockW_transpose_mul_self`, `insertBlockW_isSymm`,
  `splitJ1_mul_insertBlockW`, `splitJ2_mul_insertBlockW`, `transpose_mul_appendCol`,
  `isGIInvariant_insert`.
- **Full column rank maintenance**: `lt_of_giVecZ_ne_zero`, `giVecD2_ne_zero_iff_giVecZ_ne_zero`,
  `norm_giVecD2_eq_abs_of_insert`, `insert_full_column_rank`.
- **Explicit Householder insertion & cancellation cure**: `nzSign`, `nzSign_eq_householderPhase`,
  `zero_sign_fails_householder_zero_head`, `householder_textbook_sign`, `householderInsertTau`,
  `householderInsertNu`, `householderInsertAlpha`, `householderInsertV1`, `householderInsertVec`,
  `householderInsertV1_eq_nocancel`, `householderInsertBeta_eq_two_dotProduct`,
  `householderInsertW2`, `householderInsertW2_isSymm`, `householderInsertW2_transpose_mul_self`,
  `householderInsertW2_mulVec`, `insertJ`, `insertR`, `isGIInvariant_householderInsert`,
  `splitJ1_insertJ`, `isUnit_insertR`.
- **Column deletion, planar reflection chase & packed offsets**: `deleteCol`, `shiftedR`,
  `shiftedR_eq_zero_of_lt`, `shiftedR_eq_zero_of_lt_left`, `refl2Hypot`, `refl2Cos`, `refl2Sin`,
  `refl2Block`, `refl2Block_isSymm`, `refl2Block_mul_self`, `refl2Block_transpose_mul_self`,
  `refl2Block_mulVec_pair`, `swapBlock2`, `swapBlock2_degenerate_step`, `planeReflMatrix`,
  `planeReflMatrix_isSymm`, `planeReflMatrix_transpose_mul_self`, `deleteChaseJ`, `deleteChaseR`,
  `isGIInvariant_delete`, `injective_deleteCol`, `isUnit_deleteChaseR`, `packedUpperOffset`,
  `packedUpperOffset_lt`, `packedUpperOffset_injective_on_upper`, `packedUpperOffset_bijective`.

## Source correspondence

Anchored to Section 6 (`sections/s6_updates.tex`):
- Section 6.1 (Insertion): `appendCol`, `borderUpper`,
  `borderUpper_isUpperTriangular`, `det_borderUpper`, `isUnit_borderUpper_iff`, `insertBlockW`,
  `insertBlockW_transpose_mul_self`, `splitJ1_mul_insertBlockW`, `transpose_mul_appendCol`,
  `isGIInvariant_insert`.
- Proposition 6.1: `lt_of_giVecZ_ne_zero`, `giVecD2_ne_zero_iff_giVecZ_ne_zero`,
  `norm_giVecD2_eq_abs_of_insert`, `insert_full_column_rank`.
- Section 6.1 (Householder reflection), Remark 6.1: `nzSign`,
  `nzSign_eq_householderPhase`, `zero_sign_fails_householder_zero_head`,
  `householder_textbook_sign`, `householderInsertTau`, `householderInsertNu`,
  `householderInsertNu_eq_norm`, `abs_add_householderInsertNu_pos`, `householderInsertAlpha`,
  `householderInsertV1`, `householderInsertV1_eq_nocancel`, `householderInsertVec`,
  `householderInsertBeta_eq_two_dotProduct`, `householderInsertW2`, `insertJ`, `insertR`,
  `isGIInvariant_householderInsert`, `isUnit_insertR`.
- Section 6.2 (Deletion), Remarks 6.3–6.4: `deleteCol`, `shiftedR`, `shiftedR_eq_zero_of_lt`,
  `shiftedR_eq_zero_of_lt_left`, `refl2Hypot`, `refl2Block`, `refl2Block_isSymm`,
  `refl2Block_transpose_mul_self`, `refl2Block_mulVec_pair`, `swapBlock2`,
  `swapBlock2_degenerate_step`, `planeReflMatrix`, `deleteChaseJ`, `deleteChaseR`,
  `isGIInvariant_delete`, `injective_deleteCol`, `isUnit_deleteChaseR`, `packedUpperOffset`,
  `packedUpperOffset_lt`, `packedUpperOffset_injective_on_upper`, `packedUpperOffset_bijective`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma sum_fin_split {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) : ∑ i : Fin n, f i =
    (∑ i : Fin k, f (Fin.castLE hkn i)) + ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]; congr 1
private lemma dotProduct_mulVec_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma isUnit_of_mul_eq_one_left {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A * B = 1) : IsUnit B := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
private lemma mul_transpose_of_transpose_mul {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) : W * Wᵀ = 1 := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_of_mul_eq_one_left hW)
  rw [← Matrix.inv_eq_left_inv hW, Matrix.mul_nonsing_inv W hdet]
private lemma norm_sq_toLp_eq_sum {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
private lemma norm_toLp_eq_sqrt_sum {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
  rw [← norm_sq_toLp_eq_sum, Real.sqrt_sq (norm_nonneg _)]
private lemma norm_toLp_mulVec_of_transpose_mul_self {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : Wᵀ * W = 1) (v : Fin m → ℝ) : ‖WithLp.toLp 2 (W *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (W *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_sq_toLp_eq_sum, norm_sq_toLp_eq_sum]
    have hdot : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec_transpose, mulVec_mulVec, hW, one_mulVec]
    simpa only [dotProduct, sq] using hdot
  nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ v)), norm_nonneg (WithLp.toLp 2 v)]
end Helpers

/-! ### 1. Column Insertion, Bordered Triangular Factor, and Rank Maintenance -/

section InsertionBasic
variable {n k : ℕ}

/-- Appending an entering normal `nStar : Fin n → ℝ` as the final column of `A` (`A' = [A  n_*]`).
-/
def appendCol (A : Matrix (Fin n) (Fin k) ℝ) (nStar : Fin n → ℝ) :
    Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i ↦ Fin.snoc (A i) (nStar i)
lemma appendCol_def (A : Matrix (Fin n) (Fin k) ℝ) (nStar : Fin n → ℝ) :
    appendCol A nStar = Matrix.of fun i ↦ Fin.snoc (A i) (nStar i) := by rfl
@[simp, grind =] lemma appendCol_apply_castSucc (A : Matrix (Fin n) (Fin k) ℝ)
    (nStar : Fin n → ℝ) (i : Fin n) (j : Fin k) :
    appendCol A nStar i j.castSucc = A i j := by simp [appendCol_def]
@[simp, grind =] lemma appendCol_apply_last (A : Matrix (Fin n) (Fin k) ℝ)
    (nStar : Fin n → ℝ) (i : Fin n) :
    appendCol A nStar i (Fin.last k) = nStar i := by simp [appendCol_def]
/-- Restricting `appendCol A nStar` to its leading `k` columns recovers `A`. -/
@[simp, grind =] theorem submatrix_appendCol_castSucc (A : Matrix (Fin n) (Fin k) ℝ)
    (nStar : Fin n → ℝ) : (appendCol A nStar).submatrix id Fin.castSucc = A := by ext i j; simp

/-- Bordered `(k + 1) × (k + 1)` matrix `[R, d₁; 0, α]` produced by insertion (`eq:insert2`). -/
def borderUpper (R : Matrix (Fin k) (Fin k) ℝ) (d1 : Fin k → ℝ) (α : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (R i) (d1 i)) (Fin.snoc 0 α))
lemma borderUpper_def (R : Matrix (Fin k) (Fin k) ℝ) (d1 : Fin k → ℝ) (α : ℝ) :
    borderUpper R d1 α =
      Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (R i) (d1 i)) (Fin.snoc 0 α)) := by rfl
@[simp, grind =] lemma borderUpper_castSucc_castSucc (R : Matrix (Fin k) (Fin k) ℝ)
    (d1 : Fin k → ℝ) (α : ℝ) (i j : Fin k) :
    borderUpper R d1 α i.castSucc j.castSucc = R i j := by simp [borderUpper_def]
@[simp, grind =] lemma borderUpper_castSucc_last (R : Matrix (Fin k) (Fin k) ℝ)
    (d1 : Fin k → ℝ) (α : ℝ) (i : Fin k) :
    borderUpper R d1 α i.castSucc (Fin.last k) = d1 i := by simp [borderUpper_def]
@[simp, grind =] lemma borderUpper_last_castSucc (R : Matrix (Fin k) (Fin k) ℝ)
    (d1 : Fin k → ℝ) (α : ℝ) (j : Fin k) :
    borderUpper R d1 α (Fin.last k) j.castSucc = 0 := by simp [borderUpper_def]
@[simp, grind =] lemma borderUpper_last_last (R : Matrix (Fin k) (Fin k) ℝ)
    (d1 : Fin k → ℝ) (α : ℝ) : borderUpper R d1 α (Fin.last k) (Fin.last k) = α := by
  simp [borderUpper_def]

/-- When `R` is upper triangular, `borderUpper R d1 α` is upper triangular of order `k + 1`. -/
theorem borderUpper_isUpperTriangular {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.IsUpperTriangular)
    (d1 : Fin k → ℝ) (α : ℝ) : (borderUpper R d1 α).IsUpperTriangular := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast _ => simp
  | cast _ =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
    | cast _ =>
      simp only [borderUpper_castSucc_castSucc]; exact hR (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Determinant of the bordered factor: `(borderUpper R d1 α).det = R.det * α`. -/
@[simp, grind =] theorem det_borderUpper (R : Matrix (Fin k) (Fin k) ℝ) (d1 : Fin k → ℝ)
    (α : ℝ) : (borderUpper R d1 α).det = R.det * α := by
  have hsub : (borderUpper R d1 α).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = R := by
    ext i j; simp
  rw [Matrix.det_succ_row _ (Fin.last k),
    Finset.sum_eq_single (Fin.last k) (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [hsub, borderUpper_last_last, Fin.val_last,
      Even.neg_one_pow (⟨k, rfl⟩ : Even (k + k)), one_mul, mul_comm]
  · obtain ⟨_, rfl⟩ := Fin.eq_castSucc_of_ne_last hj; simp

/-- `borderUpper R d1 α` is invertible (`IsUnit`) if and only if `R` is invertible and `α ≠ 0`. -/
theorem isUnit_borderUpper_iff (R : Matrix (Fin k) (Fin k) ℝ) (d1 : Fin k → ℝ) (α : ℝ) :
    IsUnit (borderUpper R d1 α) ↔ IsUnit R ∧ α ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_borderUpper,
    IsUnit.mul_iff, isUnit_iff_ne_zero (a := α)]

/-- Block-diagonal orthogonal factor `W = diag(I_k, W₂) ∈ ℝ^{n × n}` for insertion (`eq:insert2`).
-/
def insertBlockW (_hk1 : k + 1 ≤ n) (W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < k then
      if hj : j.1 < k then (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hj : j.1 < k then 0 else W₂ ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
lemma insertBlockW_def (hk1 : k + 1 ≤ n) (W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    insertBlockW hk1 W₂ = Matrix.of fun i j ↦
      if hi : i.1 < k then
        if hj : j.1 < k then (1 : Matrix (Fin k) (Fin k) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if hj : j.1 < k then 0 else W₂ ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ := by rfl

@[simp, grind =] theorem insertBlockW_one (hk1 : k + 1 ≤ n) :
    insertBlockW hk1 (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) = 1 := by
  ext i j; simp only [insertBlockW_def, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all; omega

/-- Product rule `(insertBlockW hk1 U)ᵀ * insertBlockW hk1 V = insertBlockW hk1 (Uᵀ * V)`. -/
theorem insertBlockW_transpose_mul (hk1 : k + 1 ≤ n)
    (U V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    (insertBlockW hk1 U)ᵀ * insertBlockW hk1 V = insertBlockW hk1 (Uᵀ * V) := by
  have hkn : k ≤ n := Nat.le_of_succ_le hk1
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, insertBlockW_def, Matrix.of_apply]
  rw [sum_fin_split hkn]
  have hk : ∀ l : Fin k, (Fin.castLE hkn l).1 < k := fun l ↦ l.isLt
  have hnk : ∀ l : Fin (n - k), ¬ (⟨k + l.1, by omega⟩ : Fin n).1 < k := fun l ↦ by dsimp; omega
  split_ifs with hi hj hj'
  · simp only [hk, hnk, ↓reduceDIte, mul_zero, Finset.sum_const_zero, add_zero]
    have h1 := congrFun (congrFun (Matrix.one_mul (1 : Matrix (Fin k) (Fin k) ℝ)) ⟨i.1, hi⟩)
      ⟨j.1, hj⟩
    rw [Matrix.mul_apply] at h1; refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h1
    rw [show (⟨(Fin.castLE hkn l).1, hk l⟩ : Fin k) = l from Fin.ext rfl]
    exact congrArg (· * (1 : Matrix (Fin k) (Fin k) ℝ) l ⟨j.1, hj⟩)
      (by simpa using congrFun (congrFun (Matrix.transpose_one (n := Fin k) (α := ℝ)) ⟨i.1, hi⟩) l)
  · simp [hnk]
  · simp [hnk]
  · simp only [hk, hnk, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 2 <;> exact Fin.ext (by simp)

/-- When `W₂ᵀ * W₂ = 1`, `W = insertBlockW hk1 W₂` is orthogonal (`Wᵀ * W = 1`). -/
theorem insertBlockW_transpose_mul_self (hk1 : k + 1 ≤ n)
    {W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hW₂ : W₂ᵀ * W₂ = 1) :
    (insertBlockW hk1 W₂)ᵀ * insertBlockW hk1 W₂ = 1 := by
  rw [insertBlockW_transpose_mul, hW₂, insertBlockW_one]

/-- When `W₂` is symmetric, `insertBlockW hk1 W₂` is symmetric. -/
theorem insertBlockW_isSymm (hk1 : k + 1 ≤ n)
    {W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hW₂ : W₂.IsSymm) :
    (insertBlockW hk1 W₂).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, insertBlockW_def, Matrix.of_apply]
  split_ifs with hj hi hi'
  · simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  · rfl
  · rfl
  · exact hW₂.apply ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩

private lemma mul_insertBlockW_eq_joinCols (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    J * insertBlockW hk1 W₂ = joinCols (Nat.le_of_succ_le hk1) (splitJ1 (Nat.le_of_succ_le hk1) J)
      (splitJ2 (Nat.le_of_succ_le hk1) J * W₂) := by
  have hkn : k ≤ n := Nat.le_of_succ_le hk1
  ext i j; rw [Matrix.mul_apply, joinCols_def, Matrix.of_apply, sum_fin_split hkn]
  have hnk : ∀ l : Fin (n - k), ¬ (⟨k + l.1, by omega⟩ : Fin n).1 < k := fun l ↦ by dsimp; omega
  have hl : ∀ l : Fin k, (Fin.castLE hkn l).1 < k := fun l ↦ l.isLt
  split_ifs with hj
  · simp only [insertBlockW_def, Matrix.of_apply, hl, hnk, hj, ↓reduceDIte, mul_zero,
      Finset.sum_const_zero, add_zero]
    have h1 := congrFun (congrFun (Matrix.mul_one (splitJ1 hkn J)) i) ⟨j.1, hj⟩
    rw [Matrix.mul_apply] at h1; refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h1
    rw [show (⟨(Fin.castLE hkn l).1, hl l⟩ : Fin k) = l from Fin.ext rfl, splitJ1_apply]
  · simp only [insertBlockW_def, Matrix.of_apply, hl, hnk, hj, ↓reduceDIte, mul_zero,
      Finset.sum_const_zero, zero_add, Matrix.mul_apply, splitJ2_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 2; exact Fin.ext (by dsimp; omega)

/-- Post-multiplying `J` by `insertBlockW hk1 W₂` leaves the leading `k` columns `J₁` untouched. -/
@[simp, grind =] theorem splitJ1_mul_insertBlockW (hk1 : k + 1 ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    splitJ1 (Nat.le_of_succ_le hk1) (J * insertBlockW hk1 W₂) =
      splitJ1 (Nat.le_of_succ_le hk1) J := by rw [mul_insertBlockW_eq_joinCols, splitJ1_joinCols]

/-- Post-multiplying `J` by `insertBlockW hk1 W₂` maps the trailing columns `J₂` to `J₂ * W₂`. -/
@[simp, grind =] theorem splitJ2_mul_insertBlockW (hk1 : k + 1 ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    splitJ2 (Nat.le_of_succ_le hk1) (J * insertBlockW hk1 W₂) =
      splitJ2 (Nat.le_of_succ_le hk1) J * W₂ := by
  rw [mul_insertBlockW_eq_joinCols, splitJ2_joinCols]

/-- Pre-update bordered block structure `Jᵀ * [A  n_*] = [R, d₁; 0, d₂]` (`eq:insert1`). -/
theorem transpose_mul_appendCol {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (h : IsGIInvariant hkn G A J R)
    (nStar : Fin n → ℝ) (i : Fin n) (j : Fin (k + 1)) :
    (Jᵀ * appendCol A nStar) i j =
      if hi : i.1 < k then
        Fin.lastCases (giVecD1 hkn J nStar ⟨i.1, hi⟩) (fun j' ↦ R ⟨i.1, hi⟩ j') j
      else Fin.lastCases (giVecD2 hkn J nStar ⟨i.1 - k, by omega⟩) (fun _ ↦ 0) j := by
  induction j using Fin.lastCases with
  | last =>
    split_ifs with hi
    · simp [Matrix.mul_apply, giVecD1_eq_giVecD_castLE, giVecD_def, mulVec, dotProduct, Fin.castLE]
    · have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simp [Matrix.mul_apply, giVecD2_eq_giVecD_natAdd, giVecD_def, mulVec, dotProduct, hidx]
  | cast j' =>
    have hA : (Jᵀ * appendCol A nStar) i j'.castSucc = (Jᵀ * A) i j' := by simp [Matrix.mul_apply]
    rw [hA, ((isGIInvariant_iff hkn G A J R).mp h).2.2 i j']; split_ifs <;> simp

/-- **General orthogonal insertion (`eq:insert2`)**: if `(J, R)` satisfies `IsGIInvariant` at
size `k` (`k + 1 ≤ n`), and `W₂` satisfies `W₂ᵀ * W₂ = 1` and `W₂ᵀ *ᵥ d₂ = (α, 0, …, 0)`, then
`(J * insertBlockW hk1 W₂, borderUpper R d₁ α)` satisfies `IsGIInvariant` for `appendCol A nStar`.
-/
theorem isGIInvariant_insert (hk1 : k + 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant (Nat.le_of_succ_le hk1) G A J R) (nStar : Fin n → ℝ)
    {W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hW₂ : W₂ᵀ * W₂ = 1) {α : ℝ}
    (hd₂ : W₂ᵀ *ᵥ giVecD2 (Nat.le_of_succ_le hk1) J nStar =
      fun j : Fin (n - k) ↦ if (j : ℕ) = 0 then α else 0) :
    IsGIInvariant hk1 G (appendCol A nStar) (J * insertBlockW hk1 W₂)
      (borderUpper R (giVecD1 (Nat.le_of_succ_le hk1) J nStar) α) := by
  let hkn : k ≤ n := Nat.le_of_succ_le hk1
  let d1 := giVecD1 hkn J nStar
  let J' := J * insertBlockW hk1 W₂
  rw [isGIInvariant_iff]
  refine ⟨h.postMul_orthogonal (insertBlockW_transpose_mul_self hk1 hW₂),
    borderUpper_isUpperTriangular h.isUpperTriangular d1 α, fun i j ↦ ?_⟩
  have hrow_v : ∀ v : Fin n → ℝ, (J'ᵀ *ᵥ v) i =
      if hi : i.1 < k then ((splitJ1 hkn J)ᵀ *ᵥ v) ⟨i.1, hi⟩
      else (W₂ᵀ *ᵥ ((splitJ2 hkn J)ᵀ *ᵥ v)) ⟨i.1 - k, by omega⟩ := fun v ↦ by
    split_ifs with hi
    · have hentry : (J'ᵀ *ᵥ v) i = ((splitJ1 hkn J')ᵀ *ᵥ v) ⟨i.1, hi⟩ := by
        simp [mulVec, dotProduct, splitJ1_apply]
      rw [hentry, show J' = J * insertBlockW hk1 W₂ from rfl, splitJ1_mul_insertBlockW]
    · have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have hentry : (J'ᵀ *ᵥ v) i = ((splitJ2 hkn J')ᵀ *ᵥ v) ⟨i.1 - k, by omega⟩ := by
        conv_lhs => rw [← hidx]
        simp [mulVec, dotProduct, splitJ2_apply]
      rw [hentry, show J' = J * insertBlockW hk1 W₂ from rfl, splitJ2_mul_insertBlockW,
        Matrix.transpose_mul, ← mulVec_mulVec]
  induction j using Fin.lastCases with
  | last =>
    have hN : (J'ᵀ * appendCol A nStar) i (Fin.last k) = (J'ᵀ *ᵥ nStar) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hN, hrow_v nStar, ← giVecD2_def, hd₂]
    split_ifs with hi hi1 hi1'
    · rw [show (⟨i.1, hi1⟩ : Fin (k + 1)) = (⟨i.1, hi⟩ : Fin k).castSucc from Fin.ext rfl,
        borderUpper_castSucc_last, giVecD1_def]
    · exfalso; omega
    · have hik : i.1 = k := by omega
      rw [show (⟨i.1, hi1'⟩ : Fin (k + 1)) = Fin.last k from Fin.ext hik, borderUpper_last_last]
      simp [hik]
    · simp [show i.1 - k ≠ 0 by omega]
  | cast j' =>
    have hA : (J'ᵀ * appendCol A nStar) i j'.castSucc = (J'ᵀ *ᵥ fun r ↦ A r j') i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hA, hrow_v (fun r ↦ A r j')]
    have h1 : ∀ hi : i.1 < k, ((splitJ1 hkn J)ᵀ *ᵥ fun r ↦ A r j') ⟨i.1, hi⟩ = R ⟨i.1, hi⟩ j' :=
      fun hi ↦ by
        simpa [Matrix.mul_apply, mulVec, dotProduct] using
          congrFun (congrFun (splitJ1_transpose_mul_A h) ⟨i.1, hi⟩) j'
    have h2 : (splitJ2 hkn J)ᵀ *ᵥ (fun r ↦ A r j') = 0 := by
      ext r; simpa [Matrix.mul_apply, mulVec, dotProduct] using
        congrFun (congrFun (splitJ2_transpose_mul_A h) r) j'
    split_ifs with hi hi1 hi1'
    · rw [h1 hi, show (⟨i.1, hi1⟩ : Fin (k + 1)) = (⟨i.1, hi⟩ : Fin k).castSucc from Fin.ext rfl,
        borderUpper_castSucc_castSucc]
    · exfalso; omega
    · have hik : i.1 = k := by omega
      rw [h2, mulVec_zero, Pi.zero_apply,
        show (⟨i.1, hi1'⟩ : Fin (k + 1)) = Fin.last k from Fin.ext hik,
        borderUpper_last_castSucc]
    · rw [h2, mulVec_zero, Pi.zero_apply]

/-- Whenever the primal step direction `z = giVecZ hkn J nStar` is nonzero, `k < n` (`k + 1 ≤ n`).
-/
theorem lt_of_giVecZ_ne_zero {hkn : k ≤ n} {J : Matrix (Fin n) (Fin n) ℝ} {nStar : Fin n → ℝ}
    (hz : giVecZ hkn J nStar ≠ 0) : k < n := by
  by_contra hle; have hnk : n - k = 0 := by omega
  apply hz; rw [giVecZ_def]; ext i; simp only [mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (Fin.cast hnk j)

/-- Under `IsGIInvariant`, `giVecD2 hkn J nStar ≠ 0 ↔ giVecZ hkn J nStar ≠ 0` (`prop:rank`). -/
theorem giVecD2_ne_zero_iff_giVecZ_ne_zero {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    giVecD2 hkn J nStar ≠ 0 ↔ giVecZ hkn J nStar ≠ 0 := by
  refine not_congr ⟨fun hd ↦ by rw [giVecZ_def, hd, mulVec_zero], fun hz ↦ ?_⟩
  have hmul : ((splitJ2 hkn J)ᵀ * G) *ᵥ giVecZ hkn J nStar = giVecD2 hkn J nStar := by
    rw [giVecZ_def, mulVec_mulVec, splitJ2_transpose_mul_G_mul_splitJ2 h, one_mulVec]
  rw [← hmul, hz, mulVec_zero]

/-- Norm identity `|α| = ‖d₂‖` for any orthogonal compression `W₂ᵀ *ᵥ d₂ = α e₁`. -/
theorem norm_giVecD2_eq_abs_of_insert (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (nStar : Fin n → ℝ) {W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hW₂ : W₂ᵀ * W₂ = 1)
    {α : ℝ} (hd₂ : W₂ᵀ *ᵥ giVecD2 (Nat.le_of_succ_le hk1) J nStar =
      fun j : Fin (n - k) ↦ if (j : ℕ) = 0 then α else 0) :
    |α| = ‖WithLp.toLp 2 (giVecD2 (Nat.le_of_succ_le hk1) J nStar)‖ := by
  have hWT : W₂ᵀᵀ * W₂ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_transpose_of_transpose_mul hW₂
  have hnorm := norm_toLp_mulVec_of_transpose_mul_self hWT
    (giVecD2 (Nat.le_of_succ_le hk1) J nStar)
  rw [hd₂] at hnorm; have h0 : 0 < n - k := by omega
  have hlhs : ‖WithLp.toLp 2 (fun j : Fin (n - k) ↦ if (j : ℕ) = 0 then α else 0)‖ = |α| := by
    rw [norm_toLp_eq_sqrt_sum, Finset.sum_eq_single ⟨0, h0⟩]
    · simp [Real.sqrt_sq_eq_abs]
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h0' ↦ hj (Fin.ext h0')]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact hlhs.symm.trans hnorm

/-- **Full column rank is maintained (`prop:rank`)**: when `(J, R)` satisfies `IsGIInvariant` with
`IsUnit R` and `giVecZ hkn J nStar ≠ 0`, any orthogonal compression `W₂ᵀ *ᵥ d₂ = α e₁` yields
`|α| = ‖d₂‖ > 0`, `α ≠ 0`, nonsingular `R' = borderUpper R d₁ α`, positive-definite dual Hessian
`(A')ᵀ G⁻¹ A'`, injective `(A').mulVec`, and `Matrix.rank A' = k + 1` for `A' = appendCol A nStar`.
-/
theorem insert_full_column_rank (hk1 : k + 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant (Nat.le_of_succ_le hk1) G A J R) (hR : IsUnit R)
    {nStar : Fin n → ℝ} (hz : giVecZ (Nat.le_of_succ_le hk1) J nStar ≠ 0)
    {W₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hW₂ : W₂ᵀ * W₂ = 1) {α : ℝ}
    (hd₂ : W₂ᵀ *ᵥ giVecD2 (Nat.le_of_succ_le hk1) J nStar =
      fun j : Fin (n - k) ↦ if (j : ℕ) = 0 then α else 0) :
    |α| = ‖WithLp.toLp 2 (giVecD2 (Nat.le_of_succ_le hk1) J nStar)‖ ∧
      0 < |α| ∧ α ≠ 0 ∧ IsUnit (borderUpper R (giVecD1 (Nat.le_of_succ_le hk1) J nStar) α) ∧
      ((appendCol A nStar)ᵀ * G⁻¹ * appendCol A nStar).PosDef ∧
      Function.Injective (appendCol A nStar).mulVec ∧ (appendCol A nStar).rank = k + 1 := by
  let hkn : k ≤ n := Nat.le_of_succ_le hk1
  have habs : |α| = ‖WithLp.toLp 2 (giVecD2 hkn J nStar)‖ :=
    norm_giVecD2_eq_abs_of_insert hk1 J nStar hW₂ hd₂
  have hd2_ne : giVecD2 hkn J nStar ≠ 0 := (giVecD2_ne_zero_iff_giVecZ_ne_zero h nStar).mpr hz
  have hpos : 0 < |α| := habs ▸ norm_pos_iff.mpr fun h0 ↦ hd2_ne (congrArg WithLp.ofLp h0)
  have hα : α ≠ 0 := abs_pos.mp hpos
  have hR' : IsUnit (borderUpper R (giVecD1 hkn J nStar) α) :=
    (isUnit_borderUpper_iff R _ α).mpr ⟨hR, hα⟩
  have hinj : Function.Injective (appendCol A nStar).mulVec :=
    ((isGIInvariant_insert hk1 h nStar hW₂ hd₂).isUnit_R_iff_injective).mp hR'
  have hpd : ((appendCol A nStar)ᵀ * G⁻¹ * appendCol A nStar).PosDef := by
    rw [← dualHessian_def]; exact posDef_dualHessian_of_injective h.posDef hinj
  have hrank : (appendCol A nStar).rank = k + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  exact ⟨habs, hpos, hα, hR', hpd, hinj, hrank⟩
end InsertionBasic

/-! ### 2. Explicit Householder Insertion and Cancellation Cure (`eq:householder`, `eq:nocancel`) -/

section HouseholderInsertion
/-- Nonvanishing sign `nzSign x = 1` if `0 ≤ x` and `-1` if `x < 0` (`nzSign 0 = 1`), matching
`Matrix.householderPhase` on `ℝ` and avoiding zero-division / degeneracy at `x = 0`. -/
noncomputable def nzSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
lemma nzSign_def (x : ℝ) : nzSign x = if 0 ≤ x then 1 else -1 := by rfl
@[simp, grind =] lemma nzSign_zero : nzSign 0 = 1 := by simp [nzSign_def]
lemma nzSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : nzSign x = 1 := by simp [nzSign_def, hx]
lemma nzSign_of_neg {x : ℝ} (hx : x < 0) : nzSign x = -1 := by simp [nzSign_def, not_le.mpr hx]

/-- `nzSign x` always belongs to `{1, -1}`. -/
theorem nzSign_eq_one_or_neg_one (x : ℝ) : nzSign x = 1 ∨ nzSign x = -1 := by
  by_cases hx : 0 ≤ x
  · exact Or.inl (nzSign_of_nonneg hx)
  · exact Or.inr (nzSign_of_neg (not_le.mp hx))

@[simp, grind =] lemma nzSign_mul_self (x : ℝ) : nzSign x * nzSign x = 1 := by
  rcases nzSign_eq_one_or_neg_one x with h | h <;> simp [h]
@[simp, grind =] lemma abs_nzSign (x : ℝ) : |nzSign x| = 1 := by
  rcases nzSign_eq_one_or_neg_one x with h | h <;> simp [h]
lemma nzSign_ne_zero (x : ℝ) : nzSign x ≠ 0 := by
  rcases nzSign_eq_one_or_neg_one x with h | h <;> norm_num [h]
@[simp, grind =] lemma nzSign_mul_self_val (x : ℝ) : nzSign x * x = |x| := by
  by_cases hx : 0 ≤ x
  · rw [nzSign_of_nonneg hx, one_mul, abs_of_nonneg hx]
  · have hlt : x < 0 := not_le.mp hx; rw [nzSign_of_neg hlt, neg_one_mul, abs_of_neg hlt]
@[simp, grind =] lemma mul_nzSign_self (x : ℝ) : x * nzSign x = |x| := by
  rw [mul_comm, nzSign_mul_self_val]
@[simp, grind =] lemma nzSign_mul_abs (x : ℝ) : nzSign x * |x| = x := by
  by_cases hx : 0 ≤ x
  · rw [nzSign_of_nonneg hx, one_mul, abs_of_nonneg hx]
  · have hlt : x < 0 := not_le.mp hx; rw [nzSign_of_neg hlt, neg_one_mul, abs_of_neg hlt, neg_neg]

/-- On `ℝ`, `nzSign` agrees identically with `Matrix.householderPhase`. -/
theorem nzSign_eq_householderPhase (x : ℝ) : nzSign x = Matrix.householderPhase x := by
  rw [nzSign_def, Matrix.householderPhase_def]; split_ifs with hx hx0 hx0'
  · rfl
  · change 1 = x / ‖x‖
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_le_of_ne hx (Ne.symm hx0)), div_self hx0]
  · exfalso; linarith
  · change -1 = x / ‖x‖
    rw [Real.norm_eq_abs, abs_of_neg (not_le.mp hx), div_neg, div_self hx0']

/-- **Sharpness of `nzSign 0 = 1` vs. naive zero-at-zero sign `SignType.sign` (`rem:sign`)**:
replacing `nzSign` by `(SignType.sign x : ℝ)` (which vanishes at `0`) at `d₂ = (0, 1) ∈ ℝ²` yields
`α = 0`, makes `(-(SignType.sign (d₂ 0) : ℝ) * τ) / (|d₂ 0| + ν) = 0`, and causes the Householder
reflection of `v = d₂ - α e₁ = d₂` to map `d₂` to `(0, -1)` rather than annihilating entry `1`. -/
theorem zero_sign_fails_householder_zero_head :
    let d₂ : Fin 2 → ℝ := ![0, 1]
    let s0 : ℝ := (SignType.sign (d₂ 0) : ℝ)
    d₂ 0 = 0 ∧ d₂ ≠ 0 ∧ s0 * ‖WithLp.toLp 2 d₂‖ = 0 ∧
      (-s0 * ((d₂ 1) ^ 2)) / (|d₂ 0| + ‖WithLp.toLp 2 d₂‖) = 0 ∧
      Matrix.householder (WithLp.toLp 2 (d₂ - (s0 * ‖WithLp.toLp 2 d₂‖) •
        Pi.single 0 1)) *ᵥ d₂ = ![0, -1] := by
  intro d₂ s0; have hs0 : s0 = 0 := by simp [s0, d₂]
  refine ⟨rfl, fun h ↦ by simpa [d₂] using congrFun h 1, by simp [hs0], by simp [hs0], ?_⟩
  rw [show d₂ - (s0 * ‖WithLp.toLp 2 d₂‖) • Pi.single 0 1 = d₂ by simp [hs0]]
  have hself := congrArg WithLp.ofLp (Matrix.householder_toEuclideanLin_self (WithLp.toLp 2 d₂))
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at hself
  rw [hself]; ext i; fin_cases i <;> simp [d₂]

/-- **Textbook sign convention (`rem:sign`)**: `Matrix.householderElimVec 0 (WithLp.toLp 2 d₂)`
compresses `d₂` onto `α e₁` with `α = -nzSign (d₂ 0) * ‖d₂‖` and `v₁ = d₂ 0 + nzSign (d₂ 0) * ‖d₂‖`.
-/
theorem householder_textbook_sign {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    let dL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 d₂
    let vL := Matrix.householderElimVec 0 dL
    let α := -nzSign (d₂ 0) * ‖dL‖
    vL.ofLp 0 = d₂ 0 + nzSign (d₂ 0) * ‖dL‖ ∧ (Matrix.householder vL).IsSymm ∧
      (Matrix.householder vL)ᵀ * Matrix.householder vL = 1 ∧
      Matrix.householder vL *ᵥ d₂ = fun j : Fin (m + 1) ↦ if (j : ℕ) = 0 then α else 0 := by
  intro dL vL α
  have htarget : Matrix.householderTarget 0 dL = α := by
    rw [Matrix.householderTarget_def, ← nzSign_eq_householderPhase]; rfl
  have hv0 : vL.ofLp 0 = d₂ 0 + nzSign (d₂ 0) * ‖dL‖ := by
    simp only [vL, Matrix.householderElimVec_def, htarget, α]
    change d₂ 0 - (-nzSign (d₂ 0) * ‖dL‖) * (1 : ℝ) = _; ring
  have hsymm : (Matrix.householder vL).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_householder vL)
  have heq := congrArg WithLp.ofLp (Matrix.householder_householderElimVec_toEuclideanLin 0 dL)
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, htarget] at heq
  refine ⟨hv0, hsymm, by rw [hsymm.eq, Matrix.householder_mul_self], ?_⟩
  rw [heq]; ext j; cases j using Fin.cases <;> simp

/-- Trailing squared norm `τ = ∑_{j=1}^m (d₂)_j²` (`rem:sign`). -/
def householderInsertTau {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : ℝ := ∑ j : Fin m, (d₂ j.succ) ^ 2
lemma householderInsertTau_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertTau d₂ = ∑ j : Fin m, (d₂ j.succ) ^ 2 := by rfl
lemma householderInsertTau_nonneg {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : 0 ≤ householderInsertTau d₂ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean norm `ν = √((d₂)_0² + τ)` (`rem:sign`). -/
noncomputable def householderInsertNu {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt ((d₂ 0) ^ 2 + householderInsertTau d₂)
lemma householderInsertNu_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertNu d₂ = Real.sqrt ((d₂ 0) ^ 2 + householderInsertTau d₂) := by rfl

/-- `ν = householderInsertNu d₂` equals the Euclidean norm `‖WithLp.toLp 2 d₂‖`. -/
theorem householderInsertNu_eq_norm {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertNu d₂ = ‖WithLp.toLp 2 d₂‖ := by
  rw [householderInsertNu_def, householderInsertTau_def, norm_toLp_eq_sqrt_sum, Fin.sum_univ_succ]

lemma householderInsertNu_sq {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    (householderInsertNu d₂) ^ 2 = (d₂ 0) ^ 2 + householderInsertTau d₂ :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (householderInsertTau_nonneg d₂))

/-- When `d₂ ≠ 0`, the denominator `|d₂ 0| + ν` in `eq:nocancel` is strictly positive. -/
theorem abs_add_householderInsertNu_pos {m : ℕ} {d₂ : Fin (m + 1) → ℝ} (hd₂ : d₂ ≠ 0) :
    0 < |d₂ 0| + householderInsertNu d₂ := by
  have hpos : 0 < householderInsertNu d₂ := by
    rw [householderInsertNu_eq_norm]; exact norm_pos_iff.mpr fun h0 ↦ hd₂ (congrArg WithLp.ofLp h0)
  linarith [abs_nonneg (d₂ 0)]

/-- Reference Givens-matching target scalar `α = nzSign (d₂ 0) * ν` (`rem:sign`). -/
noncomputable def householderInsertAlpha {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : ℝ :=
  nzSign (d₂ 0) * householderInsertNu d₂
lemma householderInsertAlpha_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertAlpha d₂ = nzSign (d₂ 0) * householderInsertNu d₂ := by rfl
@[simp, grind =] lemma abs_householderInsertAlpha {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    |householderInsertAlpha d₂| = ‖WithLp.toLp 2 d₂‖ := by
  rw [householderInsertAlpha_def, abs_mul, abs_nzSign, one_mul, householderInsertNu_eq_norm,
    abs_of_nonneg (norm_nonneg _)]

/-- Cancellation-free leading reflector entry `v₁ = (-nzSign (d₂ 0) * τ) / (|d₂ 0| + ν)`
(`eq:nocancel`), equal to `0` when `d₂ = 0`. -/
noncomputable def householderInsertV1 {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : ℝ :=
  (-nzSign (d₂ 0) * householderInsertTau d₂) / (|d₂ 0| + householderInsertNu d₂)
lemma householderInsertV1_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : householderInsertV1 d₂ =
    (-nzSign (d₂ 0) * householderInsertTau d₂) / (|d₂ 0| + householderInsertNu d₂) := by rfl

/-- **Cancellation-free algebraic identity (`eq:nocancel`)**: for all `d₂ : Fin (m + 1) → ℝ`,
`v₁ = (-nzSign (d₂ 0) * τ) / (|d₂ 0| + ν)` equals `d₂ 0 - nzSign (d₂ 0) * ν`. -/
theorem householderInsertV1_eq_nocancel {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertV1 d₂ = d₂ 0 - householderInsertAlpha d₂ := by
  by_cases hd₂ : d₂ = 0
  · subst hd₂; simp [householderInsertV1_def, householderInsertAlpha_def, householderInsertNu_def,
      householderInsertTau_def]
  · have hden : |d₂ 0| + householderInsertNu d₂ ≠ 0 := (abs_add_householderInsertNu_pos hd₂).ne'
    rw [householderInsertV1_def, householderInsertAlpha_def, div_eq_iff hden]
    have htau : householderInsertTau d₂ = (householderInsertNu d₂) ^ 2 - (d₂ 0) ^ 2 := by
      linarith [householderInsertNu_sq d₂]
    have hs1 : d₂ 0 * |d₂ 0| = nzSign (d₂ 0) * (d₂ 0) ^ 2 := by
      rcases nzSign_eq_one_or_neg_one (d₂ 0) with hs | hs
      · rw [abs_of_nonneg (by by_contra hlt; linarith [nzSign_of_neg (not_le.mp hlt)]), hs]; ring
      · rw [abs_of_neg (by by_contra hge; linarith [nzSign_of_nonneg (not_lt.mp hge)]), hs]; ring
    rw [htau]
    calc -nzSign (d₂ 0) * ((householderInsertNu d₂) ^ 2 - (d₂ 0) ^ 2)
        = nzSign (d₂ 0) * (d₂ 0) ^ 2 - nzSign (d₂ 0) * (householderInsertNu d₂) ^ 2 := by ring
      _ = d₂ 0 * |d₂ 0| + d₂ 0 * householderInsertNu d₂ -
            (nzSign (d₂ 0) * |d₂ 0|) * householderInsertNu d₂ -
            nzSign (d₂ 0) * (householderInsertNu d₂) ^ 2 := by
          rw [← hs1, nzSign_mul_abs (d₂ 0)]; ring
      _ = (d₂ 0 - nzSign (d₂ 0) * householderInsertNu d₂) *
            (|d₂ 0| + householderInsertNu d₂) := by ring

/-- Cancellation-free Householder reflector `v = (v₁, (d₂)_{2:})` (`rem:sign`). -/
noncomputable def householderInsertVec {m : ℕ} (d₂ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (householderInsertV1 d₂) (fun j ↦ d₂ j.succ)
lemma householderInsertVec_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertVec d₂ = Fin.cons (householderInsertV1 d₂) (fun j ↦ d₂ j.succ) := by rfl
@[simp, grind =] lemma householderInsertVec_zero {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertVec d₂ 0 = householderInsertV1 d₂ := by rfl
@[simp, grind =] lemma householderInsertVec_succ {m : ℕ} (d₂ : Fin (m + 1) → ℝ) (j : Fin m) :
    householderInsertVec d₂ j.succ = d₂ j.succ := by rfl

/-- `householderInsertVec d₂ = d₂ - α e₁` (`eq:householder`). -/
theorem householderInsertVec_eq_sub {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertVec d₂ = d₂ - householderInsertAlpha d₂ • Pi.single 0 1 := by
  ext j; cases j using Fin.cases with
  | zero => simp [householderInsertV1_eq_nocancel]
  | succ _ => simp

/-- Squared-norm and Householder denominator identity `β = vᵀ v = τ + v₁² = 2 (vᵀ d₂)`
(`eq:householder`, `rem:sign`). -/
theorem householderInsertBeta_eq_two_dotProduct {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    let v := householderInsertVec d₂
    v ⬝ᵥ v = householderInsertTau d₂ + (householderInsertV1 d₂) ^ 2 ∧
      v ⬝ᵥ v = 2 * (v ⬝ᵥ d₂) := by
  intro v
  have htau : v ⬝ᵥ v = householderInsertTau d₂ + (householderInsertV1 d₂) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_succ, v, householderInsertVec_zero,
      householderInsertVec_succ, householderInsertTau_def, ← sq]; ring
  have hvd : v ⬝ᵥ d₂ = householderInsertV1 d₂ * d₂ 0 + householderInsertTau d₂ := by
    simp only [dotProduct, Fin.sum_univ_succ, v, householderInsertVec_zero,
      householderInsertVec_succ, householderInsertTau_def, ← sq]
  refine ⟨htau, ?_⟩
  rw [htau, hvd, householderInsertV1_eq_nocancel, householderInsertAlpha_def]
  have hss : nzSign (d₂ 0) ^ 2 = 1 := by rw [sq, nzSign_mul_self]
  calc householderInsertTau d₂ + (d₂ 0 - nzSign (d₂ 0) * householderInsertNu d₂) ^ 2
      = householderInsertTau d₂ + (d₂ 0) ^ 2 -
          2 * d₂ 0 * nzSign (d₂ 0) * householderInsertNu d₂ +
          nzSign (d₂ 0) ^ 2 * (householderInsertNu d₂) ^ 2 := by ring
    _ = 2 * ((d₂ 0 - nzSign (d₂ 0) * householderInsertNu d₂) * d₂ 0 +
          householderInsertTau d₂) := by rw [hss, householderInsertNu_sq d₂]; ring

/-- Reference Householder matrix `W₂ = I - (2 / β) v vᵀ` (`eq:householder`) using `v`. -/
noncomputable def householderInsertW2 {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.householder (WithLp.toLp 2 (householderInsertVec d₂))
lemma householderInsertW2_def {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertW2 d₂ = Matrix.householder (WithLp.toLp 2 (householderInsertVec d₂)) := by rfl

/-- `householderInsertW2 d₂` is symmetric (`W₂ᵀ = W₂`). -/
theorem householderInsertW2_isSymm {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    (householderInsertW2 d₂).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_householder _)

/-- `householderInsertW2 d₂` is orthogonal (`W₂ᵀ * W₂ = 1`). -/
theorem householderInsertW2_transpose_mul_self {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    (householderInsertW2 d₂)ᵀ * householderInsertW2 d₂ = 1 := by
  rw [(householderInsertW2_isSymm d₂).eq, householderInsertW2_def, Matrix.householder_mul_self]

/-- `householderInsertW2 d₂` maps `d₂` to `α e₁ = (nzSign (d₂ 0) * ν, 0, …, 0)` (`eq:householder`).
-/
theorem householderInsertW2_mulVec {m : ℕ} (d₂ : Fin (m + 1) → ℝ) :
    householderInsertW2 d₂ *ᵥ d₂ =
      fun j : Fin (m + 1) ↦ if (j : ℕ) = 0 then householderInsertAlpha d₂ else 0 := by
  let v := householderInsertVec d₂
  let vL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
  have htarget : (householderInsertAlpha d₂ • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) =
      fun j : Fin (m + 1) ↦ if (j : ℕ) = 0 then householderInsertAlpha d₂ else 0 := by
    ext j; cases j using Fin.cases <;> simp
  rw [← htarget]; by_cases hv : v = 0
  · have hsub := householderInsertVec_eq_sub d₂
    rw [show householderInsertVec d₂ = 0 from hv] at hsub
    rw [householderInsertW2_def,
      show WithLp.toLp 2 (householderInsertVec d₂) = 0 from by ext j; exact congrFun hv j,
      Matrix.householder_zero, one_mulVec]
    exact sub_eq_zero.mp hsub.symm
  · have hvL : vL ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hbeta : ‖vL‖ ^ 2 = v ⬝ᵥ v := by rw [norm_sq_toLp_eq_sum]; simp [dotProduct, sq]
    have h2vd : v ⬝ᵥ v = 2 * (v ⬝ᵥ d₂) := (householderInsertBeta_eq_two_dotProduct d₂).2
    have hpos : v ⬝ᵥ v ≠ 0 := hbeta ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hvL)
    rw [householderInsertW2_def, Matrix.householder_of_ne_zero hvL, sub_mulVec, one_mulVec,
      smul_mulVec, vecMulVec_mulVec, star_trivial, WithLp.ofLp_toLp, hbeta]
    have hcoeff : (2 / (v ⬝ᵥ v) : ℝ) • (MulOpposite.op (v ⬝ᵥ d₂) • v) = v := by
      ext j; simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        smul_eq_mul]
      have h1 : 2 / (v ⬝ᵥ v) * (v ⬝ᵥ d₂) = 1 := by
        rw [h2vd]; field_simp [show v ⬝ᵥ d₂ ≠ 0 from fun h0 ↦ hpos (by rw [h2vd, h0, mul_zero])]
      calc 2 / (v ⬝ᵥ v) * (v j * (v ⬝ᵥ d₂)) = (2 / (v ⬝ᵥ v) * (v ⬝ᵥ d₂)) * v j := by ring
        _ = v j := by rw [h1, one_mul]
    rw [hcoeff, show v = d₂ - householderInsertAlpha d₂ • Pi.single 0 1 from
      householderInsertVec_eq_sub d₂, sub_sub_cancel]

/-- Constructive `W₂ ∈ ℝ^{(n - k) × (n - k)}` compressing `d₂` during active-set insertion. -/
noncomputable def insertHouseholderBlock {n k : ℕ} (hk1 : k + 1 ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  Matrix.reindex (finCongr (show (n - k - 1) + 1 = n - k by omega))
    (finCongr (show (n - k - 1) + 1 = n - k by omega))
    (householderInsertW2 (giVecD2 (Nat.le_of_succ_le hk1) J nStar ∘
      finCongr (show (n - k - 1) + 1 = n - k by omega)))

/-- Constructive updated factor `J' = J * diag(I_k, W₂)` after active-set insertion. -/
noncomputable def insertJ {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (nStar : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  J * insertBlockW hk1 (insertHouseholderBlock hk1 J nStar)
lemma insertJ_def {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (nStar : Fin n → ℝ) :
    insertJ hk1 J nStar = J * insertBlockW hk1 (insertHouseholderBlock hk1 J nStar) := by rfl

/-- Constructive updated upper-triangular factor `R' = [R, d₁; 0, α]` after active-set insertion. -/
noncomputable def insertR {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (nStar : Fin n → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  borderUpper R (giVecD1 (Nat.le_of_succ_le hk1) J nStar)
    (householderInsertAlpha (giVecD2 (Nat.le_of_succ_le hk1) J nStar ∘
      finCongr (show (n - k - 1) + 1 = n - k by omega)))
lemma insertR_def {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (nStar : Fin n → ℝ) :
    insertR hk1 J R nStar = borderUpper R (giVecD1 (Nat.le_of_succ_le hk1) J nStar)
      (householderInsertAlpha (giVecD2 (Nat.le_of_succ_le hk1) J nStar ∘
        finCongr (show (n - k - 1) + 1 = n - k by omega))) := by rfl

private lemma insertHouseholderBlock_props {n k : ℕ} (hk1 : k + 1 ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    (insertHouseholderBlock hk1 J nStar).IsSymm ∧
      (insertHouseholderBlock hk1 J nStar)ᵀ * insertHouseholderBlock hk1 J nStar = 1 ∧
      (insertHouseholderBlock hk1 J nStar)ᵀ *ᵥ giVecD2 (Nat.le_of_succ_le hk1) J nStar =
        fun j : Fin (n - k) ↦
          if (j : ℕ) = 0 then
            householderInsertAlpha (giVecD2 (Nat.le_of_succ_le hk1) J nStar ∘
              finCongr (show (n - k - 1) + 1 = n - k by omega))
          else 0 := by
  let e : Fin ((n - k - 1) + 1) ≃ Fin (n - k) := finCongr (by omega)
  let d' : Fin ((n - k - 1) + 1) → ℝ := giVecD2 (Nat.le_of_succ_le hk1) J nStar ∘ e
  have hdef : insertHouseholderBlock hk1 J nStar = Matrix.reindex e e (householderInsertW2 d') :=
    rfl
  have hsymm : (insertHouseholderBlock hk1 J nStar).IsSymm := by
    rw [Matrix.IsSymm, hdef, Matrix.transpose_reindex, (householderInsertW2_isSymm d').eq]
  have horth : (insertHouseholderBlock hk1 J nStar)ᵀ * insertHouseholderBlock hk1 J nStar = 1 := by
    rw [hsymm.eq, hdef]
    change (Matrix.reindexAlgEquiv ℝ ℝ e) (householderInsertW2 d') *
      (Matrix.reindexAlgEquiv ℝ ℝ e) (householderInsertW2 d') = 1
    rw [← map_mul, householderInsertW2_def, Matrix.householder_mul_self, map_one]
  refine ⟨hsymm, horth, ?_⟩
  rw [hsymm.eq, hdef]; ext j
  have hact := congrFun (householderInsertW2_mulVec d') (e.symm j)
  rw [mulVec, dotProduct] at hact ⊢; rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  have hsum : ∑ l : Fin ((n - k - 1) + 1),
      (Matrix.reindex e e (householderInsertW2 d')) j (e l) *
        giVecD2 (Nat.le_of_succ_le hk1) J nStar (e l) =
      ∑ l : Fin ((n - k - 1) + 1), householderInsertW2 d' (e.symm j) l * d' l :=
    Finset.sum_congr rfl fun l _ ↦ by simp [d', Matrix.reindex_apply]
  rw [hsum, hact]; exact if_congr Iff.rfl rfl rfl

/-- Constructive Householder insertion preserves `IsGIInvariant` (`eq:insert2`, `eq:householder`,
`eq:nocancel`). -/
theorem isGIInvariant_householderInsert {n k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant (Nat.le_of_succ_le hk1) G A J R) (nStar : Fin n → ℝ) :
    IsGIInvariant hk1 G (appendCol A nStar) (insertJ hk1 J nStar) (insertR hk1 J R nStar) := by
  obtain ⟨_, horth, hd₂⟩ := insertHouseholderBlock_props hk1 J nStar
  exact isGIInvariant_insert hk1 h nStar horth hd₂

/-- Constructive Householder insertion leaves the leading `k` columns of `J` untouched. -/
@[simp, grind =] theorem splitJ1_insertJ {n k : ℕ} (hk1 : k + 1 ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    splitJ1 (Nat.le_of_succ_le hk1) (insertJ hk1 J nStar) =
      splitJ1 (Nat.le_of_succ_le hk1) J := splitJ1_mul_insertBlockW hk1 J _

/-- Constructive Householder insertion yields nonsingular `insertR hk1 J R nStar` whenever
`IsUnit R` and `giVecZ hkn J nStar ≠ 0` (`prop:rank`). -/
theorem isUnit_insertR {n k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant (Nat.le_of_succ_le hk1) G A J R) (hR : IsUnit R)
    {nStar : Fin n → ℝ} (hz : giVecZ (Nat.le_of_succ_le hk1) J nStar ≠ 0) :
    IsUnit (insertR hk1 J R nStar) := by
  obtain ⟨_, horth, hd₂⟩ := insertHouseholderBlock_props hk1 J nStar
  exact (insert_full_column_rank hk1 h hR hz horth hd₂).2.2.2.1
end HouseholderInsertion

/-! ### 3. Column Deletion, Planar Reflection Chase, and Packed Offsets (`ssec:delete`) -/

section Deletion
/-- Deleting column `p : Fin (k + 1)` from `A : Matrix (Fin n) (Fin (k + 1)) ℝ` (`ssec:delete`). -/
def deleteCol {n k : ℕ} (A : Matrix (Fin n) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    Matrix (Fin n) (Fin k) ℝ := A.submatrix id p.succAbove
lemma deleteCol_def {n k : ℕ} (A : Matrix (Fin n) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    deleteCol A p = A.submatrix id p.succAbove := by rfl
@[simp, grind =] lemma deleteCol_apply {n k : ℕ} (A : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (p : Fin (k + 1)) (i : Fin n) (j : Fin k) : deleteCol A p i j = A i (p.succAbove j) := by rfl

/-- Shifted `(k + 1) × k` upper-Hessenberg matrix `R̃` obtained by deleting column `p` of `R`
(`ssec:delete`). -/
def shiftedR {k : ℕ} (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    Matrix (Fin (k + 1)) (Fin k) ℝ := R.submatrix id p.succAbove
lemma shiftedR_def {k : ℕ} (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    shiftedR R p = R.submatrix id p.succAbove := by rfl
@[simp, grind =] lemma shiftedR_apply {k : ℕ} (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (p : Fin (k + 1)) (i : Fin (k + 1)) (j : Fin k) :
    shiftedR R p i j = R i (p.succAbove j) := by rfl

/-- Upper-Hessenberg sparsity of `shiftedR R p`: when `R` is upper triangular,
`(shiftedR R p)_{i j} = 0` whenever `j + 1 < i` (`ssec:delete`). -/
theorem shiftedR_eq_zero_of_lt {k : ℕ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hR : R.IsUpperTriangular) (p : Fin (k + 1)) {i : Fin (k + 1)} {j : Fin k}
    (hij : j.1 + 1 < i.1) : shiftedR R p i j = 0 := by
  rw [shiftedR_apply]
  have hle : (p.succAbove j : ℕ) ≤ j.1 + 1 := by
    by_cases hjp : j.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p j hjp, Fin.val_castSucc]; omega
    · rw [Fin.succAbove_of_le_castSucc p j (not_lt.mp hjp), Fin.val_succ]
  exact hR (Fin.lt_def.mpr (lt_of_le_of_lt hle hij))

/-- Leading-column triangularity of `shiftedR R p`: for columns `j < p` strictly to the left of the
deleted column, `(shiftedR R p)_{i j} = 0` whenever `j < i` (`ssec:delete`). -/
theorem shiftedR_eq_zero_of_lt_left {k : ℕ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hR : R.IsUpperTriangular) {p : Fin (k + 1)} {i : Fin (k + 1)} {j : Fin k}
    (hjp : j.1 < p.1) (hij : j.1 < i.1) : shiftedR R p i j = 0 := by
  rw [shiftedR_apply, Fin.succAbove_of_castSucc_lt p j (Fin.lt_def.mpr hjp)]
  exact hR (Fin.lt_def.mpr hij)

/-- Signed hypotenuse `h = nzSign x * √(x² + y²)` of the `2 × 2` symmetric reflection (`eq:refl2`).
-/
noncomputable def refl2Hypot (x y : ℝ) : ℝ := nzSign x * Real.sqrt (x ^ 2 + y ^ 2)
lemma refl2Hypot_def (x y : ℝ) : refl2Hypot x y = nzSign x * Real.sqrt (x ^ 2 + y ^ 2) := by rfl
@[grind =] theorem refl2Hypot_eq_zero_iff (x y : ℝ) :
    refl2Hypot x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [refl2Hypot_def, mul_eq_zero, or_iff_right (nzSign_ne_zero x),
    Real.sqrt_eq_zero (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩

/-- Cosine-like parameter `c = x / h` (`1` at `x = y = 0`) of `refl2Block` (`eq:refl2`). -/
noncomputable def refl2Cos (x y : ℝ) : ℝ := if x = 0 ∧ y = 0 then 1 else x / refl2Hypot x y
lemma refl2Cos_def (x y : ℝ) :
    refl2Cos x y = if x = 0 ∧ y = 0 then 1 else x / refl2Hypot x y := by rfl

/-- Sine-like parameter `s = y / h` (`0` at `x = y = 0`) of `refl2Block` (`eq:refl2`). -/
noncomputable def refl2Sin (x y : ℝ) : ℝ := if x = 0 ∧ y = 0 then 0 else y / refl2Hypot x y
lemma refl2Sin_def (x y : ℝ) :
    refl2Sin x y = if x = 0 ∧ y = 0 then 0 else y / refl2Hypot x y := by rfl

/-- Symmetric `2 × 2` planar reflection `W^{(2)} = [c, s; s, -c]` (`eq:refl2`), guarded at
`x = y = 0` by `[1, 0; 0, -1]` so symmetry, orthogonality, and `[x, y] ↦ [h, 0]` hold everywhere. -/
noncomputable def refl2Block (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then refl2Cos x y else refl2Sin x y)
    else (if j = 0 then refl2Sin x y else -refl2Cos x y)
lemma refl2Block_def (x y : ℝ) : refl2Block x y = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then refl2Cos x y else refl2Sin x y)
    else (if j = 0 then refl2Sin x y else -refl2Cos x y) := by rfl

private lemma refl2_cs_props (x y : ℝ) :
    (refl2Cos x y) ^ 2 + (refl2Sin x y) ^ 2 = 1 ∧
      refl2Cos x y * x + refl2Sin x y * y = refl2Hypot x y ∧
      refl2Sin x y * x - refl2Cos x y * y = 0 := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩; simp [refl2Cos, refl2Sin, refl2Hypot_def]
  · have hh : refl2Hypot x y ≠ 0 := (refl2Hypot_eq_zero_iff x y).not.mpr hxy
    have hh_sq : (refl2Hypot x y) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [refl2Hypot_def, mul_pow, sq (nzSign x), nzSign_mul_self, one_mul,
        Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    rw [show refl2Cos x y = x / refl2Hypot x y by simp [refl2Cos, hxy],
      show refl2Sin x y = y / refl2Hypot x y by simp [refl2Sin, hxy]]
    refine ⟨?_, ?_, by ring⟩
    · rw [div_pow, div_pow, ← add_div, hh_sq, div_self (by rw [← hh_sq]; exact pow_ne_zero 2 hh)]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hh_sq, sq,
        mul_div_cancel_right₀ _ hh]

/-- Every `refl2Block x y` is symmetric (`(refl2Block x y)ᵀ = refl2Block x y`). -/
theorem refl2Block_isSymm (x y : ℝ) : (refl2Block x y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [refl2Block]

/-- Every `refl2Block x y` is involutive (`refl2Block x y * refl2Block x y = 1`). -/
@[simp, grind =] theorem refl2Block_mul_self (x y : ℝ) : refl2Block x y * refl2Block x y = 1 := by
  obtain ⟨hcs, -, -⟩ := refl2_cs_props x y
  have h00 : refl2Block x y 0 0 = refl2Cos x y := by rfl
  have h01 : refl2Block x y 0 1 = refl2Sin x y := by rfl
  have h10 : refl2Block x y 1 0 = refl2Sin x y := by rfl
  have h11 : refl2Block x y 1 1 = -refl2Cos x y := by rfl
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    h00, h01, h10, h11, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Every `refl2Block x y` is orthogonal (`(refl2Block x y)ᵀ * refl2Block x y = 1`). -/
theorem refl2Block_transpose_mul_self (x y : ℝ) : (refl2Block x y)ᵀ * refl2Block x y = 1 := by
  rw [(refl2Block_isSymm x y).eq, refl2Block_mul_self]

/-- `refl2Block x y` compresses `![x, y]` onto `![refl2Hypot x y, 0]` (`eq:refl2`). -/
@[simp, grind =] theorem refl2Block_mulVec_pair (x y : ℝ) :
    refl2Block x y *ᵥ ![x, y] = ![refl2Hypot x y, 0] := by
  obtain ⟨-, h1, h2⟩ := refl2_cs_props x y
  ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i
  · simpa [refl2Block] using h1
  · simpa [refl2Block, sub_eq_add_neg, neg_mul] using h2

/-- Plain `2 × 2` row/column exchange `[0, 1; 1, 0]` used in the degenerate deletion step `x = 0`
(`ssec:delete`, Remark *The degenerate step*). -/
def swapBlock2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
lemma swapBlock2_def : swapBlock2 = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

/-- `swapBlock2` is symmetric, orthogonal, and maps `![0, y]` to `![y, 0]`; when `x = 0` and
`y ≠ 0`, `refl2Block 0 y` and `swapBlock2` differ by a sign-diagonal matrix (nontrivial when
`y < 0`, per Remark *The degenerate step*). -/
theorem swapBlock2_degenerate_step (y : ℝ) :
    swapBlock2.IsSymm ∧ swapBlock2ᵀ * swapBlock2 = 1 ∧ swapBlock2 *ᵥ ![0, y] = ![y, 0] ∧
      (y ≠ 0 → ∃ S : Matrix (Fin 2) (Fin 2) ℝ, IsSignDiag S ∧
        refl2Block 0 y = S * swapBlock2 ∧ (y < 0 → S ≠ 1)) := by
  have hsymm : swapBlock2.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapBlock2_def]
  have horth : swapBlock2ᵀ * swapBlock2 = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [swapBlock2_def]
  have hact : swapBlock2 *ᵥ ![0, y] = ![y, 0] := by
    ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp [swapBlock2_def]
  refine ⟨hsymm, horth, hact, fun hy ↦ ?_⟩
  let s : ℝ := nzSign y
  have hdiv : y / refl2Hypot 0 y = s := by
    rw [refl2Hypot_def, nzSign_zero, one_mul, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, div_self hy]; simp [s, nzSign_of_neg hlt]
    · rw [abs_of_pos hgt, div_self hy]; simp [s, nzSign_of_nonneg hgt.le]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s, s]
  refine ⟨S, (isSignDiag_iff S).mpr ⟨![s, s], fun i ↦ ?_, rfl⟩, ?_, fun hlt hS1 ↦ ?_⟩
  · fin_cases i <;> simpa using nzSign_eq_one_or_neg_one y
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, swapBlock2_def, refl2Block, refl2Cos, refl2Sin, hy, hdiv, Matrix.diagonal_mul]
  · have h00 := congrFun (congrFun hS1 0) 0
    simp only [S, s, nzSign_of_neg hlt, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.one_apply_eq] at h00; norm_num at h00

/-- Planar symmetric reflection matrix `planeReflMatrix j hj x y ∈ ℝ^{m × m}` acting as
`refl2Block x y` on rows/columns `j` and `j + 1` and as `1` elsewhere (`eq:refl2`). -/
noncomputable def planeReflMatrix {m : ℕ} (j : ℕ) (_hj : j + 1 < m) (x y : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = j then
      if c.1 = j then refl2Block x y 0 0 else if c.1 = j + 1 then refl2Block x y 0 1 else 0
    else if r.1 = j + 1 then
      if c.1 = j then refl2Block x y 1 0 else if c.1 = j + 1 then refl2Block x y 1 1 else 0
    else if r = c then 1 else 0

lemma planeReflMatrix_def {m : ℕ} (j : ℕ) (hj : j + 1 < m) (x y : ℝ) :
    planeReflMatrix j hj x y = Matrix.of fun r c ↦
      if r.1 = j then
        if c.1 = j then refl2Block x y 0 0 else if c.1 = j + 1 then refl2Block x y 0 1 else 0
      else if r.1 = j + 1 then
        if c.1 = j then refl2Block x y 1 0 else if c.1 = j + 1 then refl2Block x y 1 1 else 0
      else if r = c then 1 else 0 := by rfl

/-- `planeReflMatrix j hj x y` is symmetric. -/
theorem planeReflMatrix_isSymm {m : ℕ} (j : ℕ) (hj : j + 1 < m) (x y : ℝ) :
    (planeReflMatrix j hj x y).IsSymm := by
  have hB := refl2Block_isSymm x y
  ext r c; simp only [Matrix.transpose_apply, planeReflMatrix_def, Matrix.of_apply]
  by_cases hr0 : r.1 = j
  · by_cases hc0 : c.1 = j
    · simp [hr0, hc0]
    · by_cases hc1 : c.1 = j + 1
      · simp [hr0, hc1, hB.apply 0 1]
      · simp [hr0, hc0, hc1, show c ≠ r from fun h ↦ hc0 (h ▸ hr0)]
  · by_cases hr1 : r.1 = j + 1
    · by_cases hc0 : c.1 = j
      · simp [hr1, hc0, hB.apply 1 0]
      · by_cases hc1 : c.1 = j + 1
        · simp [hr1, hc1]
        · simp [hr1, hc0, hc1, show c ≠ r from fun h ↦ hc1 (h ▸ hr1)]
    · by_cases hc0 : c.1 = j
      · simp [hr0, hr1, hc0, show r ≠ c from fun h ↦ hr0 (h ▸ hc0)]
      · by_cases hc1 : c.1 = j + 1
        · simp [hr0, hr1, hc1, show r ≠ c from fun h ↦ hr1 (h ▸ hc1)]
        · simp [hr0, hr1, hc0, hc1, eq_comm]

private lemma planeReflMatrix_mulVec {m : ℕ} (j : ℕ) (hj : j + 1 < m) (x y : ℝ)
    (v : Fin m → ℝ) (r : Fin m) :
    (planeReflMatrix j hj x y *ᵥ v) r =
      if r.1 = j then refl2Block x y 0 0 * v ⟨j, by omega⟩ + refl2Block x y 0 1 * v ⟨j + 1, hj⟩
      else if r.1 = j + 1 then
        refl2Block x y 1 0 * v ⟨j, by omega⟩ + refl2Block x y 1 1 * v ⟨j + 1, hj⟩
      else v r := by
  let u0 : Fin m := ⟨j, by omega⟩
  let u1 : Fin m := ⟨j + 1, hj⟩
  have hu01 : u0 ≠ u1 := fun h ↦ by have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
  have herase : ∀ (hr : r.1 = j ∨ r.1 = j + 1),
      ∑ z ∈ (Finset.univ.erase u0).erase u1, planeReflMatrix j hj x y r z * v z = 0 := fun hr ↦
    Finset.sum_eq_zero fun z hz ↦ by
      have hz1 : z.1 ≠ j + 1 := fun h ↦ (Finset.mem_erase.mp hz).1 (Fin.ext h)
      have hz0 : z.1 ≠ j := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Fin.ext h)
      rcases hr with h0 | h1
      · simp [planeReflMatrix_def, h0, hz0, hz1]
      · simp [planeReflMatrix_def, h1, hz0, hz1]
  rw [mulVec, dotProduct]; split_ifs with hr0 hr1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ u1⟩),
      herase (Or.inl hr0), add_zero]
    simp [planeReflMatrix_def, hr0, u0, u1]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ u1⟩),
      herase (Or.inr hr1), add_zero]
    simp [planeReflMatrix_def, hr1, u0, u1]
  · rw [Finset.sum_eq_single r]
    · simp [planeReflMatrix_def, hr0, hr1]
    · intro z _ hzr; simp [planeReflMatrix_def, hr0, hr1, hzr.symm]
    · exact fun h ↦ absurd (Finset.mem_univ r) h

/-- `planeReflMatrix j hj x y` is orthogonal (`Wᵀ * W = 1`). -/
theorem planeReflMatrix_transpose_mul_self {m : ℕ} (j : ℕ) (hj : j + 1 < m) (x y : ℝ) :
    (planeReflMatrix j hj x y)ᵀ * planeReflMatrix j hj x y = 1 := by
  rw [(planeReflMatrix_isSymm j hj x y).eq]
  apply Matrix.ext_of_mulVec_single; intro c
  let v : Fin m → ℝ := Pi.single c 1
  let B := refl2Block x y
  have hB : B * B = 1 := refl2Block_mul_self x y
  rw [← mulVec_mulVec, one_mulVec]
  change (planeReflMatrix j hj x y *ᵥ (planeReflMatrix j hj x y *ᵥ v)) = v
  ext r; rw [planeReflMatrix_mulVec]
  have hB00 := congrFun (congrFun hB 0) 0; have hB01 := congrFun (congrFun hB 0) 1
  have hB10 := congrFun (congrFun hB 1) 0; have hB11 := congrFun (congrFun hB 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hB00 hB01 hB10 hB11
  simp only [Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero,
    ↓reduceIte] at hB00 hB01 hB10 hB11
  have hv0 : (planeReflMatrix j hj x y *ᵥ v) ⟨j, by omega⟩ =
      B 0 0 * v ⟨j, by omega⟩ + B 0 1 * v ⟨j + 1, hj⟩ := by rw [planeReflMatrix_mulVec]; simp [B]
  have hv1 : (planeReflMatrix j hj x y *ᵥ v) ⟨j + 1, hj⟩ =
      B 1 0 * v ⟨j, by omega⟩ + B 1 1 * v ⟨j + 1, hj⟩ := by rw [planeReflMatrix_mulVec]; simp [B]
  split_ifs with hr0 hr1
  · have hr_eq : r = ⟨j, by omega⟩ := Fin.ext hr0
    rw [hv0, hv1, hr_eq]; dsimp only [B] at hB00 hB01 ⊢
    linear_combination v ⟨j, by omega⟩ * hB00 + v ⟨j + 1, hj⟩ * hB01
  · have hr_eq : r = ⟨j + 1, hj⟩ := Fin.ext hr1
    rw [hv0, hv1, hr_eq]; dsimp only [B] at hB10 hB11 ⊢
    linear_combination v ⟨j, by omega⟩ * hB10 + v ⟨j + 1, hj⟩ * hB11
  · rw [planeReflMatrix_mulVec]; simp [hr0, hr1]

private lemma planeReflMatrix_mul_row {m c : ℕ} (j : ℕ) (hj : j + 1 < m) (x y : ℝ)
    (M : Matrix (Fin m) (Fin c) ℝ) (r : Fin m) (col : Fin c) :
    (planeReflMatrix j hj x y * M) r col =
      if r.1 = j then
        refl2Block x y 0 0 * M ⟨j, by omega⟩ col + refl2Block x y 0 1 * M ⟨j + 1, hj⟩ col
      else if r.1 = j + 1 then
        refl2Block x y 1 0 * M ⟨j, by omega⟩ col + refl2Block x y 1 1 * M ⟨j + 1, hj⟩ col
      else M r col := by
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    planeReflMatrix_mulVec j hj x y (fun i ↦ M i col) r

/-- Sequential chase of `t` symmetric planar reflections starting at column `p.1` on `(J, M)`,
where `M : Matrix (Fin (k + 1)) (Fin k) ℝ` holds the evolving upper-Hessenberg factor
(`ssec:delete`). -/
noncomputable def deleteChaseAux {n k : ℕ} (hk1 : k + 1 ≤ n) (p : Fin (k + 1)) :
    ∀ t : ℕ, p.1 + t ≤ k → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (k + 1)) (Fin k) ℝ →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (k + 1)) (Fin k) ℝ
  | 0, _, J, M => (J, M)
  | t + 1, ht, J, M =>
    let prev := deleteChaseAux hk1 p t (by omega) J M
    let j : ℕ := p.1 + t
    let x := prev.2 ⟨j, by omega⟩ ⟨j, by omega⟩
    let y := prev.2 ⟨j + 1, by omega⟩ ⟨j, by omega⟩
    (prev.1 * planeReflMatrix j (by omega) x y, planeReflMatrix j (by omega) x y * prev.2)

/-- Updated factor `J'` after deleting column `p` via `k - p.1` symmetric planar reflections
(`ssec:delete`). -/
noncomputable def deleteChaseJ {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  (deleteChaseAux hk1 p (k - p.1) (by omega) J (shiftedR R p)).1
lemma deleteChaseJ_def {n k : ℕ} (hk1 : k + 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    deleteChaseJ hk1 J R p =
      (deleteChaseAux hk1 p (k - p.1) (by omega) J (shiftedR R p)).1 := by rfl

/-- Updated `k × k` upper-triangular factor `R'` (leading `k` rows after the `k - p.1` planar
reflection chase on `shiftedR R p`) after deleting column `p` (`ssec:delete`). -/
noncomputable def deleteChaseR {k : ℕ} (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (p : Fin (k + 1)) : Matrix (Fin k) (Fin k) ℝ :=
  (deleteChaseAux (Nat.le_refl (k + 1)) p (k - p.1) (by omega)
    (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (shiftedR R p)).2.submatrix Fin.castSucc id
lemma deleteChaseR_def {k : ℕ} (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (p : Fin (k + 1)) :
    deleteChaseR R p = (deleteChaseAux (Nat.le_refl (k + 1)) p (k - p.1) (by omega)
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (shiftedR R p)).2.submatrix Fin.castSucc id := by
  rfl

private lemma deleteChaseAux_snd_indep {n₁ n₂ k : ℕ} (hk1₁ : k + 1 ≤ n₁) (hk1₂ : k + 1 ≤ n₂)
    (p : Fin (k + 1)) : ∀ (t : ℕ) (ht : p.1 + t ≤ k)
    (J₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (J₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ),
    (deleteChaseAux hk1₁ p t ht J₁ M).2 = (deleteChaseAux hk1₂ p t ht J₂ M).2
  | 0, _, _, _, _ => rfl
  | t + 1, _, J₁, J₂, M => by
    dsimp only [deleteChaseAux]; rw [deleteChaseAux_snd_indep hk1₁ hk1₂ p t (by omega) J₁ J₂ M]

private lemma planeReflMatrix_compat {n k : ℕ} (hk1 : k + 1 ≤ n) (j : ℕ) (hj : j + 1 < k + 1)
    (x y : ℝ) {A' : Matrix (Fin n) (Fin k) ℝ} {J_t : Matrix (Fin n) (Fin n) ℝ}
    {M_t : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hJM : ∀ (i : Fin n) (col : Fin k),
      (J_tᵀ * A') i col = if hi : i.1 < k + 1 then M_t ⟨i.1, hi⟩ col else 0)
    (i : Fin n) (col : Fin k) :
    ((J_t * planeReflMatrix (m := n) j (by omega) x y)ᵀ * A') i col =
      if hi : i.1 < k + 1 then (planeReflMatrix j hj x y * M_t) ⟨i.1, hi⟩ col else 0 := by
  have hj_n : j + 1 < n := by omega
  have hWL : ((J_t * planeReflMatrix (m := n) j hj_n x y)ᵀ * A') i col =
      (planeReflMatrix (m := n) j hj_n x y * (J_tᵀ * A')) i col := by
    rw [Matrix.transpose_mul, (planeReflMatrix_isSymm (m := n) j hj_n x y).eq, Matrix.mul_assoc]
  rw [hWL, planeReflMatrix_mul_row]
  by_cases hi0 : i.1 = j
  · simp only [hi0, show j < k + 1 by omega, hj, ↓reduceIte, ↓reduceDIte,
      planeReflMatrix_mul_row, hJM]
  · by_cases hi1 : i.1 = j + 1
    · simp only [hi1, show j + 1 ≠ j by omega, show j < k + 1 by omega, hj, ↓reduceIte,
        ↓reduceDIte, planeReflMatrix_mul_row, hJM]
    · simp only [hi0, hi1, ↓reduceIte, hJM]
      split_ifs with hi_lt
      · simp [planeReflMatrix_mul_row, hi0, hi1]
      · rfl

private lemma deleteChaseAux_loop_inv {n k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsGIInvariant hk1 G A J R) (p : Fin (k + 1)) :
    ∀ (t : ℕ) (ht : p.1 + t ≤ k),
      let st := deleteChaseAux hk1 p t ht J (shiftedR R p)
      st.1ᵀ * G * st.1 = 1 ∧
        (∀ (r : Fin (k + 1)) (c : Fin k), c.1 + 1 < r.1 → st.2 r c = 0) ∧
        (∀ (r : Fin (k + 1)) (c : Fin k), c.1 < p.1 + t → c.1 < r.1 → st.2 r c = 0) ∧
        (∀ (i : Fin n) (c : Fin k),
          (st.1ᵀ * deleteCol A p) i c = if hi : i.1 < k + 1 then st.2 ⟨i.1, hi⟩ c else 0)
  | 0, _ => by
    refine ⟨h.inv1, fun r c hrc ↦ shiftedR_eq_zero_of_lt h.isUpperTriangular p hrc,
      fun r c _ hcr ↦ shiftedR_eq_zero_of_lt_left h.isUpperTriangular (by omega) hcr,
      fun i c ↦ ?_⟩
    change (Jᵀ * deleteCol A p) i c = if hi : i.1 < k + 1 then shiftedR R p ⟨i.1, hi⟩ c else 0
    rw [show (Jᵀ * deleteCol A p) i c = (Jᵀ * A) i (p.succAbove c) by simp [Matrix.mul_apply],
      ((isGIInvariant_iff hk1 G A J R).mp h).2.2 i (p.succAbove c)]
    split_ifs <;> rfl
  | t + 1, ht => by
    obtain ⟨horth, hhess, htri, hJM⟩ := deleteChaseAux_loop_inv hk1 h p t (by omega)
    let prev := deleteChaseAux hk1 p t (by omega) J (shiftedR R p)
    let j : ℕ := p.1 + t
    have hj_k1 : j + 1 < k + 1 := by omega
    have hj_n : j + 1 < n := by omega
    have hne10 : j + 1 ≠ j := by omega
    let x := prev.2 ⟨j, by omega⟩ ⟨j, by omega⟩
    let y := prev.2 ⟨j + 1, hj_k1⟩ ⟨j, by omega⟩
    let Wn := planeReflMatrix j hj_n x y
    let Wk := planeReflMatrix j hj_k1 x y
    have horth' : (prev.1 * Wn)ᵀ * G * (prev.1 * Wn) = 1 := by
      calc (prev.1 * Wn)ᵀ * G * (prev.1 * Wn)
          = Wnᵀ * (prev.1ᵀ * G * prev.1) * Wn := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [horth, Matrix.mul_one, planeReflMatrix_transpose_mul_self j hj_n x y]
    have hhess' : ∀ (r : Fin (k + 1)) (c : Fin k), c.1 + 1 < r.1 → (Wk * prev.2) r c = 0 := by
      intro r c hrc; rw [planeReflMatrix_mul_row]
      by_cases hr0 : r.1 = j
      · have h1 : prev.2 ⟨j, by omega⟩ c = 0 := hhess _ _ (by dsimp; omega)
        have h2 : prev.2 ⟨j + 1, hj_k1⟩ c = 0 := hhess _ _ (by dsimp; omega)
        simp only [hr0, ↓reduceIte, h1, h2]; ring
      · by_cases hr1 : r.1 = j + 1
        · have hcj : c.1 < p.1 + t := by dsimp [j] at hr1; omega
          have h1 : prev.2 ⟨j, by omega⟩ c = 0 := htri _ _ hcj (by dsimp [j] at hcj ⊢; omega)
          have h2 : prev.2 ⟨j + 1, hj_k1⟩ c = 0 := hhess _ _ (by dsimp; omega)
          simp only [hr1, hne10, ↓reduceIte, h1, h2]; ring
        · simp only [hr0, hr1, ↓reduceIte]; exact hhess r c hrc
    have htri' : ∀ (r : Fin (k + 1)) (c : Fin k),
        c.1 < p.1 + (t + 1) → c.1 < r.1 → (Wk * prev.2) r c = 0 := by
      intro r c hc hcr
      by_cases hrc2 : c.1 + 1 < r.1
      · exact hhess' r c hrc2
      · by_cases hcj : c.1 = j
        · rw [planeReflMatrix_mul_row]
          simp only [show r.1 = j + 1 by omega, hne10, ↓reduceIte,
            show c = ⟨j, by omega⟩ from Fin.ext hcj]
          have hann := congrFun (refl2Block_mulVec_pair x y) 1
          rw [mulVec, dotProduct, Fin.sum_univ_two] at hann; simpa [x, y] using hann
        · have hc_lt : c.1 < p.1 + t := by dsimp [j] at hcj; omega
          have hr1 : r.1 ≠ j + 1 := by change r.1 ≠ p.1 + t + 1; omega
          rw [planeReflMatrix_mul_row]
          by_cases hr0 : r.1 = j
          · have h1 : prev.2 ⟨j, by omega⟩ c = 0 := htri _ _ hc_lt (by dsimp [j]; omega)
            have h2 : prev.2 ⟨j + 1, hj_k1⟩ c = 0 := htri _ _ hc_lt (by dsimp [j]; omega)
            simp only [hr0, ↓reduceIte, h1, h2]; ring
          · simp only [hr0, hr1, ↓reduceIte]; exact htri r c hc_lt hcr
    exact ⟨horth', hhess', htri', planeReflMatrix_compat hk1 j hj_k1 x y hJM⟩

/-- **Deletion preserves `IsGIInvariant` (`ssec:delete`, `eq:refl2`)**: if `(J, R)` satisfies
`IsGIInvariant` at size `k + 1 ≤ n`, then `(deleteChaseJ hk1 J R p, deleteChaseR R p)` satisfies
`IsGIInvariant` at size `k` for `deleteCol A p`. -/
theorem isGIInvariant_delete {n k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsGIInvariant hk1 G A J R) (p : Fin (k + 1)) :
    IsGIInvariant (Nat.le_of_succ_le hk1) G (deleteCol A p)
      (deleteChaseJ hk1 J R p) (deleteChaseR R p) := by
  obtain ⟨horth, _, htri, hJM⟩ := deleteChaseAux_loop_inv hk1 h p (k - p.1) (by omega)
  have hR_eq : deleteChaseR R p =
      (deleteChaseAux hk1 p (k - p.1) (by omega) J (shiftedR R p)).2.submatrix Fin.castSucc id := by
    rw [deleteChaseR_def]; congr 1
    exact deleteChaseAux_snd_indep (Nat.le_refl (k + 1)) hk1 p (k - p.1) (by omega) _ _ _
  rw [isGIInvariant_iff]; refine ⟨horth, ?_, fun i c ↦ ?_⟩
  · intro r col hcr; rw [hR_eq, Matrix.submatrix_apply]
    exact htri r.castSucc col (by omega) (by simpa using hcr)
  · rw [deleteChaseJ_def, hJM i c]; split_ifs with hik1 hik
    · rw [hR_eq, show (⟨i.1, hik1⟩ : Fin (k + 1)) = (⟨i.1, hik⟩ : Fin k).castSucc from Fin.ext rfl,
        Matrix.submatrix_apply, id_eq]
    · exact htri ⟨i.1, hik1⟩ c (by omega) (by dsimp; omega)
    · exfalso; omega
    · rfl

/-- Deleting a column preserves full column rank (`Function.Injective (deleteCol A p).mulVec`). -/
theorem injective_deleteCol {n k : ℕ} {A : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hA : Function.Injective A.mulVec) (p : Fin (k + 1)) :
    Function.Injective (deleteCol A p).mulVec := by
  intro u v huv
  have hmul : ∀ w : Fin k → ℝ, A *ᵥ p.insertNth 0 w = deleteCol A p *ᵥ w := fun w ↦ by
    ext i; simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ p]
  have heq : p.insertNth 0 u = p.insertNth 0 v := hA (by rw [hmul u, hmul v, huv])
  ext j; simpa using congrFun heq (p.succAbove j)

/-- Whenever `(J, R)` satisfies `IsGIInvariant` with `IsUnit R`, the downdated `k × k` factor
`deleteChaseR R p` is nonsingular (`IsUnit (deleteChaseR R p)`). -/
theorem isUnit_deleteChaseR {n k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsGIInvariant hk1 G A J R) (hR : IsUnit R) (p : Fin (k + 1)) :
    IsUnit (deleteChaseR R p) :=
  (isGIInvariant_delete hk1 h p).isUnit_R_iff_injective.mpr
    (injective_deleteCol (h.isUnit_R_iff_injective.mp hR) p)

/-- Packed column-major upper-triangular storage offset `j * (j + 1) / 2 + i` for `i ≤ j`
(`ssec:delete`, Remark *Where the storage cost lands*). -/
def packedUpperOffset (i j : ℕ) : ℕ := j * (j + 1) / 2 + i
lemma packedUpperOffset_def (i j : ℕ) : packedUpperOffset i j = j * (j + 1) / 2 + i := by rfl

private lemma tri_succ (j : ℕ) : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [tri_succ m]; omega

/-- Every upper-triangular index `(i, j)` with `i ≤ j < k` maps into the contiguous leading block
`[0, k * (k + 1) / 2)` (`ssec:delete`, Remark *Where the storage cost lands*). -/
theorem packedUpperOffset_lt {i j k : ℕ} (hij : i ≤ j) (hjk : j < k) :
    packedUpperOffset i j < k * (k + 1) / 2 := by
  have hle : (j + 1) * (j + 2) / 2 ≤ k * (k + 1) / 2 := tri_mono hjk
  rw [tri_succ j] at hle; rw [packedUpperOffset_def]; omega

/-- `packedUpperOffset` is injective on `{(i, j) | i ≤ j}`. -/
theorem packedUpperOffset_injective_on_upper {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : packedUpperOffset i₁ j₁ = packedUpperOffset i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hlt1 := packedUpperOffset_lt h₁ hlt
      have hge2 : j₂ * (j₂ + 1) / 2 ≤ packedUpperOffset i₂ j₂ := by
        rw [packedUpperOffset_def]; omega
      omega
    · rfl
    · have hlt2 := packedUpperOffset_lt h₂ hgt
      have hge1 : j₁ * (j₁ + 1) / 2 ≤ packedUpperOffset i₁ j₁ := by
        rw [packedUpperOffset_def]; omega
      omega
  subst hj; rw [packedUpperOffset_def, packedUpperOffset_def] at heq; exact ⟨by omega, rfl⟩

private lemma packedUpperOffset_exists :
    ∀ k m, m < k * (k + 1) / 2 → ∃ i j : ℕ, i ≤ j ∧ j < k ∧ packedUpperOffset i j = m
  | 0, _, hm => by simp at hm
  | k' + 1, m, hm => by
    rw [tri_succ k'] at hm; by_cases hmk : m < k' * (k' + 1) / 2
    · obtain ⟨i, j, hij, hjk, rfl⟩ := packedUpperOffset_exists k' m hmk
      exact ⟨i, j, hij, Nat.lt_succ_of_lt hjk, rfl⟩
    · exact ⟨m - k' * (k' + 1) / 2, k', by omega, Nat.lt_succ_self k',
        by rw [packedUpperOffset_def]; omega⟩

/-- `packedUpperOffset` restricts to a bijection from the `k × k` upper-triangular index set
`{p : Fin k × Fin k // p.1 ≤ p.2}` onto `Fin (k * (k + 1) / 2)` (`ssec:delete`, Remark *Where the
storage cost lands*). -/
theorem packedUpperOffset_bijective (k : ℕ) :
    Function.Bijective (fun p : {q : Fin k × Fin k // q.1 ≤ q.2} ↦
      (⟨packedUpperOffset p.1.1.1 p.1.2.1, packedUpperOffset_lt p.2 p.1.2.isLt⟩ :
        Fin (k * (k + 1) / 2))) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨hi, hj⟩ := packedUpperOffset_injective_on_upper p₁.2 p₂.2 (congrArg Fin.val hp)
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
  · obtain ⟨i, j, hij, hjk, hmj⟩ := packedUpperOffset_exists k y.1 y.isLt
    exact ⟨⟨(⟨i, lt_of_le_of_lt hij hjk⟩, ⟨j, hjk⟩), hij⟩, Fin.ext hmj⟩
end Deletion

end Papers.arxiv_2608_30933
