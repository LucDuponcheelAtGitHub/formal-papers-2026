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

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.ExtendedFloat
public import Papers.arxiv_2608_30933.Problem
import TauCeti.Analysis.Matrix.LDL

/-!
# Goldfarb–Idnani Active-Set Factorisation: Invariants, Block Structure, and Exact Invariance

Formalization of Section 3 (`sections/s3_factorisation.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`).

## Main declarations

- **Sign diagonals & splitting**: `Papers.arxiv_2608_30933.IsSignDiag`, `IsSignDiag.mul_self`,
  `IsSignDiag.isSymm`, `IsSignDiag.isUnit`, `IsSignDiag.inv_eq_self`,
  `IsSignDiag.mem_orthogonalGroup`, `splitJ1`, `splitJ2`, `joinCols`,
  `splitJ1_mul_transpose_add_splitJ2`.
- **Invariants, cold start, & folded QR**: `IsGIInvariant`, `IsGIInvariant.isUnit_J`,
  `IsGIInvariant.posDef`, `IsGIInvariant.mul_transpose_eq_inv`,
  `IsGIInvariant.isUnit_R_iff_injective`, `IsGIInvariant.postMul_orthogonal`,
  `exists_choleskyUpper`, `coldStartCholeskyUpper`, `coldStartJ`, `isGIInvariant_coldStart`,
  `splitJ1_transpose_mul_A`, `splitJ2_transpose_mul_A`, `splitJ1_transpose_mul_G_mul_splitJ1`,
  `splitJ1_transpose_mul_G_mul_splitJ2`, `splitJ2_transpose_mul_G_mul_splitJ2`,
  `isGIInvariant_of_foldedQR`.
- **Block meaning & freedom**: `R_transpose_mul_R_eq_dualHessian`,
  `upperTriangular_gram_unique_up_to_sign`, `range_splitJ2_eq_ker_transpose`,
  `splitJ2_col_dotProduct_G_mulVec`, `splitJ1_eq_inv_mul_A_mul_inv`,
  `range_splitJ1_eq_range_inv_mul_A`, `range_splitJ1_iff_G_orthogonal_ker_transpose`,
  `splitJ1_mul_transpose_eq`, `reducedInvHessian_eq_splitJ2_mul_transpose`,
  `isGIInvariant_transform`, `eq_transform_of_isGIInvariant`.
- **Search directions & IEEE-754 invariance**: `giVecD`, `giVecD1`, `giVecD2`, `giVecZ`,
  `giVecR`, `giVecR_eq_closed`, `giVecZ_eq_closed`, `giVecZ_eq_of_isGIInvariant`,
  `giVecR_eq_of_isGIInvariant`, `rnBinade_sign_mul`, `rnBinade_mul_sign`,
  `isBinaryFloat_sign_mul_iff`, `sumWith`, `dotWith`, `mulVecWith`, `backSubWith`,
  `mulVec_backSubWith_id`, `rnSum`, `rnDot`, `rnMulVec`, `rnBackSub`, `isBinaryFloat_rnDot`,
  `isBinaryFloat_rnBackSub`, `rnDot_sign_mul_left`, `rnDot_sign_mul_right`, `rnDot_sign_cancel`,
  `rnMulVec_sign_diag_left`, `rnBackSub_sign_invariant`, `rnGiVecD1_sign_flip`,
  `rnGiVecZ_sign_flip`, `rnGiVecR_sign_flip`, `extSum`, `extDot`, `extMulVec`, `extBackSub`,
  `extGiVecD1_sign_flip`, `extGiVecZ_sign_flip`, `extGiVecR_sign_flip`.

## Source correspondence

Anchored to Section 3 (`sections/s3_factorisation.tex`):
- Section 3.1, Remark 2.1, Remark 3.1: `IsGIInvariant`, `splitJ1`, `splitJ2`, `joinCols`,
  `coldStartCholeskyUpper`, `coldStartJ`, `isGIInvariant_coldStart`,
  `IsGIInvariant.postMul_orthogonal`, `isGIInvariant_of_foldedQR`.
- Proposition 3.1: `R_transpose_mul_R_eq_dualHessian`, `upperTriangular_gram_unique_up_to_sign`,
  `range_splitJ2_eq_ker_transpose`, `splitJ2_col_dotProduct_G_mulVec`,
  `splitJ1_eq_inv_mul_A_mul_inv`, `range_splitJ1_eq_range_inv_mul_A`,
  `range_splitJ1_iff_G_orthogonal_ker_transpose`, `splitJ1_mul_transpose_eq`,
  `reducedInvHessian_eq_splitJ2_mul_transpose`.
- Section 3.2, Proposition 3.2: `isGIInvariant_transform`, `eq_transform_of_isGIInvariant`,
  `giVecD`, `giVecD1`, `giVecD2`, `giVecZ`, `giVecR`, `giVecR_eq_closed`,
  `giVecZ_eq_closed`, `giVecZ_eq_of_isGIInvariant`, `giVecR_eq_of_isGIInvariant`,
  `rnBinade_sign_mul`, `rnDot`, `rnMulVec`, `rnBackSub`, `rnGiVecD1_sign_flip`,
  `rnGiVecZ_sign_flip`, `rnGiVecR_sign_flip`, `extGiVecD1_sign_flip`, `extGiVecZ_sign_flip`,
  `extGiVecR_sign_flip` (and `FactorisationIEEE.lean` for signed-zero IEEE-754-2019).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma sum_fin_split {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) : ∑ i : Fin n, f i =
    (∑ i : Fin k, f (Fin.castLE hkn i)) + ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]; congr 1
private lemma mulVec_dotProduct_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma dotProduct_mulVec_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma submatrix_transpose_mul_mul_submatrix {n a b : ℕ} (J G : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin a → Fin n) (g : Fin b → Fin n) :
    (J.submatrix id f)ᵀ * G * (J.submatrix id g) = (Jᵀ * G * J).submatrix f g := by
  ext i j; simp [Matrix.mul_apply, Finset.sum_mul]
private lemma inv_transpose_mul_self {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    (Rᵀ * R)⁻¹ = R⁻¹ * R⁻¹ᵀ := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  exact Matrix.inv_eq_right_inv (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R,
    Matrix.mul_nonsing_inv R hdet, Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul R hdet, Matrix.transpose_one])
private lemma isUnit_of_mul_eq_one_left {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A * B = 1) : IsUnit B := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
private lemma isSymm_of_inv_eq_mul_transpose {n : ℕ} {G J : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hinv : J * Jᵀ = G⁻¹) : G.IsSymm := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := by rw [← hinv, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc Gᵀ = Gᵀ * ((G⁻¹)ᵀ * G) := by rw [hinvT, Matrix.nonsing_inv_mul G hdetG, Matrix.mul_one]
    _ = G := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hdetG,
        Matrix.transpose_one, Matrix.one_mul]
private lemma inv_transpose_mul_eq_inv {n : ℕ} {G J : Matrix (Fin n) (Fin n) ℝ}
    (hinv : J * Jᵀ = G⁻¹) : (G⁻¹)ᵀ = G⁻¹ := by
  rw [← hinv, Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma inv_mul_cancel_transpose {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    R⁻¹ᵀ * Rᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR),
    Matrix.transpose_one]
private def blockDiag {n k : ℕ} (_hkn : k ≤ n) (S : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < k then (if hj : j.1 < k then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
    else (if hj : j.1 < k then 0 else V ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩)
private lemma blockDiag_one {n k : ℕ} (hkn : k ≤ n) : blockDiag hkn (1 : Matrix (Fin k) (Fin k) ℝ)
    (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) = 1 := by
  ext i j; simp only [blockDiag, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all; omega
private lemma blockDiag_transpose_mul_self {n k : ℕ} (hkn : k ≤ n) (S : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    (blockDiag hkn S V)ᵀ * blockDiag hkn S V = blockDiag hkn (Sᵀ * S) (Vᵀ * V) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, blockDiag, Matrix.of_apply]
  rw [sum_fin_split hkn]
  have hk : ∀ l : Fin k, (Fin.castLE hkn l).1 < k := fun l ↦ l.isLt
  have hnk : ∀ l : Fin (n - k), ¬ (⟨k + l.1, by omega⟩ : Fin n).1 < k := fun l ↦ by dsimp; omega
  split_ifs with hi hj hj'
  · simp [hnk, Fin.val_castLE]
  · simp [hnk]
  · simp [hnk]
  · simp only [hk, hnk, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 2 <;> exact Fin.ext (by simp)
end Helpers

/-! ### 1. Sign-Diagonal Matrices and Block Splitting -/

section SignDiagAndSplit
/-- A square matrix `S : Matrix (Fin k) (Fin k) ℝ` is sign-diagonal if it is diagonal with
diagonal entries in `{1, -1}`. -/
def IsSignDiag {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ s : Fin k → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s
lemma isSignDiag_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    IsSignDiag S = (∃ s : Fin k → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s) := by rfl
@[grind =] lemma isSignDiag_iff {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    IsSignDiag S ↔ ∃ s : Fin k → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s := by
      exact Iff.rfl
/-- The identity matrix is sign-diagonal. -/
theorem isSignDiag_one {k : ℕ} : IsSignDiag (1 : Matrix (Fin k) (Fin k) ℝ) :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, Matrix.diagonal_one.symm⟩
section SignDiagAPI
variable {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
/-- Every sign-diagonal matrix is an involution (`S * S = 1`). -/
theorem IsSignDiag.mul_self (hS : IsSignDiag S) : S * S = 1 := by
  obtain ⟨s, hs, rfl⟩ := hS; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; rcases hs i with h | h <;> simp [h]
/-- Every sign-diagonal matrix is symmetric (`S.IsSymm`). -/
theorem IsSignDiag.isSymm (hS : IsSignDiag S) : S.IsSymm := by
  obtain ⟨s, _, rfl⟩ := hS; exact Matrix.diagonal_transpose s
/-- Every sign-diagonal matrix is invertible (`IsUnit S`). -/
theorem IsSignDiag.isUnit (hS : IsSignDiag S) : IsUnit S := isUnit_of_mul_eq_one_left hS.mul_self
/-- Every sign-diagonal matrix equals its own inverse (`S⁻¹ = S`). -/
theorem IsSignDiag.inv_eq_self (hS : IsSignDiag S) : S⁻¹ = S := Matrix.inv_eq_right_inv hS.mul_self
/-- Every sign-diagonal matrix lies in `Matrix.orthogonalGroup (Fin k) ℝ`. -/
theorem IsSignDiag.mem_orthogonalGroup (hS : IsSignDiag S) :
    S ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, hS.isSymm.eq, hS.mul_self]
/-- Every sign-diagonal matrix is upper triangular. -/
theorem IsSignDiag.isUpperTriangular (hS : IsSignDiag S) : S.IsUpperTriangular := by
  obtain ⟨s, _, rfl⟩ := hS; exact Matrix.blockTriangular_diagonal s
end SignDiagAPI

section SplitDefs
variable {n k : ℕ}
/-- Leading `n × k` column block `J₁` of `J : Matrix (Fin n) (Fin n) ℝ` for `k ≤ n`. -/
def splitJ1 (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  J.submatrix id (Fin.castLE hkn)
lemma splitJ1_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    splitJ1 hkn J = J.submatrix id (Fin.castLE hkn) := by rfl
@[simp, grind =] lemma splitJ1_apply (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (j : Fin k) : splitJ1 hkn J i j = J i (Fin.castLE hkn j) := by rfl
/-- Trailing `n × (n - k)` column block `J₂` of `J : Matrix (Fin n) (Fin n) ℝ` for `k ≤ n`. -/
def splitJ2 (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (n - k)) ℝ :=
  J.submatrix id (fun j ↦ ⟨k + j.1, by omega⟩)
lemma splitJ2_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    splitJ2 hkn J = J.submatrix id (fun j ↦ ⟨k + j.1, by omega⟩) := by rfl
@[simp, grind =] lemma splitJ2_apply (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (j : Fin (n - k)) : splitJ2 hkn J i j = J i ⟨k + j.1, by omega⟩ := by rfl
/-- Horizontal concatenation `[B₁ B₂] : Matrix (Fin n) (Fin n) ℝ` for `k ≤ n`. -/
def joinCols (_hkn : k ≤ n) (B₁ : Matrix (Fin n) (Fin k) ℝ) (B₂ : Matrix (Fin n) (Fin (n - k)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : j.1 < k then B₁ i ⟨j.1, h⟩ else B₂ i ⟨j.1 - k, by omega⟩
lemma joinCols_def (hkn : k ≤ n) (B₁ : Matrix (Fin n) (Fin k) ℝ)
    (B₂ : Matrix (Fin n) (Fin (n - k)) ℝ) : joinCols hkn B₁ B₂ =
      Matrix.of fun i j ↦ if h : j.1 < k then B₁ i ⟨j.1, h⟩ else B₂ i ⟨j.1 - k, by omega⟩ := by rfl
@[simp, grind =] lemma splitJ1_joinCols (hkn : k ≤ n) (B₁ : Matrix (Fin n) (Fin k) ℝ)
    (B₂ : Matrix (Fin n) (Fin (n - k)) ℝ) : splitJ1 hkn (joinCols hkn B₁ B₂) = B₁ := by
  ext i j; simp [joinCols_def, j.isLt]
@[simp, grind =] lemma splitJ2_joinCols (hkn : k ≤ n) (B₁ : Matrix (Fin n) (Fin k) ℝ)
    (B₂ : Matrix (Fin n) (Fin (n - k)) ℝ) : splitJ2 hkn (joinCols hkn B₁ B₂) = B₂ := by
  ext i j; simp only [splitJ2_apply, joinCols_def, Matrix.of_apply]
  split_ifs
  · omega
  · exact congrArg (B₂ i) (Fin.ext (by dsimp; omega))
/-- Splitting and re-joining column blocks recovers `J`. -/
theorem joinCols_split (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    joinCols hkn (splitJ1 hkn J) (splitJ2 hkn J) = J := by
  ext i j; simp only [joinCols_def, Matrix.of_apply]; split_ifs with hj
  · exact congrArg (J i) (Fin.ext rfl)
  · exact congrArg (J i) (Fin.ext (by dsimp; omega))
/-- Outer-product partition identity: `J₁ * J₁ᵀ + J₂ * J₂ᵀ = J * Jᵀ`. -/
theorem splitJ1_mul_transpose_add_splitJ2 (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    splitJ1 hkn J * (splitJ1 hkn J)ᵀ + splitJ2 hkn J * (splitJ2 hkn J)ᵀ = J * Jᵀ := by
  ext i l; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitJ1_apply,
    splitJ2_apply]; exact (sum_fin_split hkn fun m ↦ J i m * J l m).symm
private lemma mul_blockDiag_eq_joinCols (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    J * blockDiag hkn S V = joinCols hkn (splitJ1 hkn J * S) (splitJ2 hkn J * V) := by
  ext i j; rw [Matrix.mul_apply, joinCols_def, Matrix.of_apply, sum_fin_split hkn]
  have hnk : ∀ l : Fin (n - k), ¬ (⟨k + l.1, by omega⟩ : Fin n).1 < k := fun l ↦ by dsimp; omega
  split_ifs with hj <;> simp [blockDiag, hnk, hj, Matrix.mul_apply, Fin.val_castLE]
end SplitDefs
end SignDiagAndSplit

/-! ### 2. Goldfarb–Idnani Matrix Invariants, Cold Start, and Folded QR -/

section InvariantsAndColdStart
/-- The Goldfarb–Idnani matrix invariants on `(J, R)`: `Jᵀ * G * J = 1`, `R.IsUpperTriangular`,
`(splitJ1 hkn J)ᵀ * A = R`, and `(splitJ2 hkn J)ᵀ * A = 0` (i.e. `Jᵀ * A = [R; 0]`). -/
def IsGIInvariant {n k : ℕ} (hkn : k ≤ n) (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Jᵀ * G * J = 1 ∧ R.IsUpperTriangular ∧ (splitJ1 hkn J)ᵀ * A = R ∧ (splitJ2 hkn J)ᵀ * A = 0
lemma isGIInvariant_def {n k : ℕ} (hkn : k ≤ n) (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) : IsGIInvariant hkn G A J R = (Jᵀ * G * J = 1 ∧
      R.IsUpperTriangular ∧ (splitJ1 hkn J)ᵀ * A = R ∧ (splitJ2 hkn J)ᵀ * A = 0) := by rfl
/-- Entrywise characterization of `IsGIInvariant`. -/
@[grind =] theorem isGIInvariant_iff {n k : ℕ} (hkn : k ≤ n) (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    IsGIInvariant hkn G A J R ↔ Jᵀ * G * J = 1 ∧ R.IsUpperTriangular ∧
      ∀ (i : Fin n) (j : Fin k), (Jᵀ * A) i j = if h : (i : ℕ) < k then R ⟨i, h⟩ j else 0 := by
  rw [isGIInvariant_def]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩ i j; split_ifs with hi
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, splitJ1_apply] using
        congrFun (congrFun h1 ⟨i.1, hi⟩) j
    · simpa [Matrix.mul_apply, Matrix.transpose_apply, splitJ2_apply,
        show k + (i.1 - k) = i.1 by omega] using congrFun (congrFun h2 ⟨i.1 - k, by omega⟩) j
  · intro h; exact ⟨by ext i j; simpa [Matrix.mul_apply, Matrix.transpose_apply, splitJ1_apply,
        i.isLt] using h (Fin.castLE hkn i) j,
      by ext i j; have hnot : ¬ (k + i.1 < k) := by omega
         simpa [Matrix.mul_apply, Matrix.transpose_apply, splitJ2_apply, hnot] using
           h ⟨k + i.1, by omega⟩ j⟩

section InvariantAPI
variable {n k : ℕ} {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
/-- First invariant `Jᵀ * G * J = 1`. -/
theorem IsGIInvariant.inv1 (h : IsGIInvariant hkn G A J R) : Jᵀ * G * J = 1 := h.1
/-- Upper triangularity of `R` from `IsGIInvariant`. -/
theorem IsGIInvariant.isUpperTriangular (h : IsGIInvariant hkn G A J R) :
    R.IsUpperTriangular := h.2.1
/-- Leading block relation `J₁ᵀ * A = R`. -/
theorem splitJ1_transpose_mul_A (h : IsGIInvariant hkn G A J R) :
    (splitJ1 hkn J)ᵀ * A = R := h.2.2.1
/-- Trailing block relation `J₂ᵀ * A = 0`. -/
theorem splitJ2_transpose_mul_A (h : IsGIInvariant hkn G A J R) :
    (splitJ2 hkn J)ᵀ * A = 0 := h.2.2.2
/-- Invertibility `IsUnit J` from `IsGIInvariant`. -/
theorem IsGIInvariant.isUnit_J (h : IsGIInvariant hkn G A J R) : IsUnit J :=
  isUnit_of_mul_eq_one_left h.1
/-- Invertibility `IsUnit G` from `IsGIInvariant`. -/
theorem IsGIInvariant.isUnit_G (h : IsGIInvariant hkn G A J R) : IsUnit G := by
  have hdet : Jᵀ.det * G.det * J.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, h.1, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
/-- Factorized inverse `J * Jᵀ = G⁻¹` from `IsGIInvariant`. -/
theorem IsGIInvariant.mul_transpose_eq_inv (h : IsGIInvariant hkn G A J R) : J * Jᵀ = G⁻¹ := by
  have hdetJ : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp h.isUnit_J
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [Matrix.mul_assoc, ← Matrix.inv_eq_left_inv h.1, Matrix.mul_nonsing_inv J hdetJ]
/-- Positive definiteness of `G` follows directly from `Jᵀ * G * J = 1`. -/
theorem IsGIInvariant.posDef (h : IsGIInvariant hkn G A J R) : G.PosDef := by
  have hdetJ : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp h.isUnit_J
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_of_inv_eq_mul_transpose h.isUnit_G h.mul_transpose_eq_inv)) fun x hx ↦ ?_
  have hGeq : G = J⁻¹ᵀ * J⁻¹ := by
    calc G = (J * J⁻¹)ᵀ * G * (J * J⁻¹) := by
          rw [Matrix.mul_nonsing_inv J hdetJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = J⁻¹ᵀ * (Jᵀ * G * J) * J⁻¹ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J⁻¹ᵀ * J⁻¹ := by rw [h.1, Matrix.mul_one]
  rw [star_trivial, hGeq, ← mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
  refine Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ?_
  by_contra! hle
  exact hx (by rw [← one_mulVec x, ← Matrix.mul_nonsing_inv J hdetJ, ← mulVec_mulVec,
    show J⁻¹ *ᵥ x = 0 from funext fun i ↦
      mul_self_eq_zero.mp (le_antisymm (hle i (Finset.mem_univ i)) (mul_self_nonneg _)),
    mulVec_zero])
/-- `J₁ * J₁ᵀ + J₂ * J₂ᵀ = G⁻¹` under `IsGIInvariant`. -/
theorem splitJ1_mul_transpose_add_splitJ2_eq_inv (h : IsGIInvariant hkn G A J R) :
    splitJ1 hkn J * (splitJ1 hkn J)ᵀ + splitJ2 hkn J * (splitJ2 hkn J)ᵀ = G⁻¹ := by
  rw [splitJ1_mul_transpose_add_splitJ2, h.mul_transpose_eq_inv]
/-- `J₁ᵀ * G * J₁ = 1` under `IsGIInvariant`. -/
theorem splitJ1_transpose_mul_G_mul_splitJ1 (h : IsGIInvariant hkn G A J R) :
    (splitJ1 hkn J)ᵀ * G * splitJ1 hkn J = 1 := by
  rw [splitJ1_def, submatrix_transpose_mul_mul_submatrix, h.1]; ext i j
  simp [Matrix.one_apply, Fin.ext_iff]
/-- `J₁ᵀ * G * J₂ = 0` under `IsGIInvariant`. -/
theorem splitJ1_transpose_mul_G_mul_splitJ2 (h : IsGIInvariant hkn G A J R) :
    (splitJ1 hkn J)ᵀ * G * splitJ2 hkn J = 0 := by
  rw [splitJ1_def, splitJ2_def, submatrix_transpose_mul_mul_submatrix, h.1]; ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs with heq
  · have hval := congrArg Fin.val heq; dsimp at hval; omega
  · rfl
/-- `J₂ᵀ * G * J₂ = 1` under `IsGIInvariant`. -/
theorem splitJ2_transpose_mul_G_mul_splitJ2 (h : IsGIInvariant hkn G A J R) :
    (splitJ2 hkn J)ᵀ * G * splitJ2 hkn J = 1 := by
  rw [splitJ2_def, submatrix_transpose_mul_mul_submatrix, h.1]; ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs with h1 h2 h2 <;> first | rfl | omega
/-- Under `IsGIInvariant`, `IsUnit R ↔ Function.Injective A.mulVec`. -/
theorem IsGIInvariant.isUnit_R_iff_injective (h : IsGIInvariant hkn G A J R) :
    IsUnit R ↔ Function.Injective A.mulVec := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hJT : Function.Injective Jᵀ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (by simpa [Matrix.isUnit_iff_isUnit_det] using h.isUnit_J)
  have heq : ∀ v : Fin k → ℝ, (R *ᵥ v = 0) ↔ (Jᵀ *ᵥ (A *ᵥ v) = 0) := fun v ↦ by
    rw [mulVec_mulVec]; have hi := ((isGIInvariant_iff hkn G A J R).mp h).2.2
    refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv ↦ funext fun i ↦ ?_⟩
    · simp only [mulVec, dotProduct, Pi.zero_apply, hi i]
      split_ifs with hik
      · exact congrFun hv ⟨i.1, hik⟩
      · simp
    · simpa [mulVec, dotProduct, hi (Fin.castLE hkn i), i.isLt] using
        congrFun hv (Fin.castLE hkn i)
  refine ⟨fun hR u v huv ↦ hR ?_, fun hA u v huv ↦ hA (hJT ?_)⟩
  · rw [← sub_eq_zero, ← mulVec_sub, heq, mulVec_sub, huv, sub_self, mulVec_zero]
  · rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, ← heq, mulVec_sub, huv, sub_self]
/-- Post-multiplying `J` by orthogonal `W` (`Wᵀ * W = 1`) preserves `Jᵀ * G * J = 1`. -/
theorem IsGIInvariant.postMul_orthogonal (h : IsGIInvariant hkn G A J R)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ * W = 1) : (J * W)ᵀ * G * (J * W) = 1 := by
  calc (J * W)ᵀ * G * (J * W) = Wᵀ * (Jᵀ * G * J) * W := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h.1, Matrix.mul_one, hW]
/-- Post-multiplying `J` by orthogonal `W` preserves `IsGIInvariant` when `R'` restores
`Jᵀ * A = [R'; 0]`. -/
theorem IsGIInvariant.postMul_orthogonal_invariant (h : IsGIInvariant hkn G A J R)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ * W = 1) {R' : Matrix (Fin k) (Fin k) ℝ}
    (hR' : R'.IsUpperTriangular) (h1 : (splitJ1 hkn (J * W))ᵀ * A = R')
    (h2 : (splitJ2 hkn (J * W))ᵀ * A = 0) : IsGIInvariant hkn G A (J * W) R' :=
  ⟨h.postMul_orthogonal hW, hR', h1, h2⟩
end InvariantAPI

/-- Existence of an upper-triangular Cholesky factor `R_G` with positive diagonal for `G.PosDef`. -/
theorem exists_choleskyUpper {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = G := by
  cases n with
  | zero => exact ⟨1, blockTriangular_one, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    obtain ⟨B, hBtri, hBpos, hBB⟩ := hG.exists_isUpperTriangular_conjTranspose_mul_self_eq
    exact ⟨B, hBtri, hBpos, by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBB⟩
/-- Upper-triangular Cholesky factor `R_G` of a positive-definite matrix `G`. -/
noncomputable def coldStartCholeskyUpper {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : Matrix (Fin n) (Fin n) ℝ := (exists_choleskyUpper hG).choose
lemma isUpperTriangular_coldStartCholeskyUpper {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (coldStartCholeskyUpper hG).IsUpperTriangular :=
  (exists_choleskyUpper hG).choose_spec.1
lemma coldStartCholeskyUpper_diag_pos {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (i : Fin n) : 0 < coldStartCholeskyUpper hG i i := (exists_choleskyUpper hG).choose_spec.2.1 i
/-- `R_Gᵀ * R_G = G` for `R_G = coldStartCholeskyUpper hG`. -/
theorem coldStartCholeskyUpper_transpose_mul_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (coldStartCholeskyUpper hG)ᵀ * coldStartCholeskyUpper hG = G :=
  (exists_choleskyUpper hG).choose_spec.2.2
/-- Invertibility of `coldStartCholeskyUpper hG`. -/
theorem isUnit_coldStartCholeskyUpper {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IsUnit (coldStartCholeskyUpper hG) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_coldStartCholeskyUpper hG)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (coldStartCholeskyUpper_diag_pos hG i).ne'
/-- Cold-start factor `J₀ = R_G⁻¹`. -/
noncomputable def coldStartJ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    Matrix (Fin n) (Fin n) ℝ := (coldStartCholeskyUpper hG)⁻¹
lemma coldStartJ_def {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    coldStartJ hG = (coldStartCholeskyUpper hG)⁻¹ := by rfl
/-- `coldStartJ hG` is upper triangular. -/
theorem isUpperTriangular_coldStartJ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    (coldStartJ hG).IsUpperTriangular := by
  let _ : Invertible (coldStartCholeskyUpper hG) := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_coldStartCholeskyUpper hG))
  rw [coldStartJ_def]
  exact Matrix.blockTriangular_inv_of_blockTriangular (isUpperTriangular_coldStartCholeskyUpper hG)
/-- Folded QR relation (`rem:fold`): `J = R_G⁻¹ * Q` satisfies `IsGIInvariant` when
`R_Gᵀ * R_G = G`, `Q ∈ Matrix.unitaryGroup (Fin n) ℝ`, and `Qᵀ * (R_G⁻¹ᵀ * A) = [R; 0]`. -/
theorem isGIInvariant_of_foldedQR {n k : ℕ} (hkn : k ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {R_G Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hRG_unit : IsUnit R_G) (hRG : R_Gᵀ * R_G = G)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) (hRtri : R.IsUpperTriangular)
    (hQR : ∀ (i : Fin n) (j : Fin k),
      (Qᵀ * (R_G⁻¹ᵀ * A)) i j = if h : (i : ℕ) < k then R ⟨i, h⟩ j else 0) :
    IsGIInvariant hkn G A (R_G⁻¹ * Q) R := by
  have hQorth : Qᵀ * Q = 1 := by simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hdet : IsUnit R_G.det := (Matrix.isUnit_iff_isUnit_det R_G).mp hRG_unit
  rw [isGIInvariant_iff]; refine ⟨?_, hRtri, fun i j ↦ ?_⟩
  · calc (R_G⁻¹ * Q)ᵀ * G * (R_G⁻¹ * Q) = Qᵀ * ((R_G * R_G⁻¹)ᵀ * (R_G * R_G⁻¹)) * Q := by
          rw [← hRG]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv R_G hdet, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one, hQorth]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc]; exact hQR i j
/-- Cold-start invariant `(coldStartJ hG)ᵀ * G * coldStartJ hG = 1`. -/
theorem coldStartJ_transpose_mul_G_mul_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (coldStartJ hG)ᵀ * G * coldStartJ hG = 1 := by
  have h := isGIInvariant_of_foldedQR (Nat.zero_le n) (G := G)
    (A := (0 : Matrix (Fin n) (Fin 0) ℝ)) (isUnit_coldStartCholeskyUpper hG)
    (coldStartCholeskyUpper_transpose_mul_self hG)
    (Submonoid.one_mem (Matrix.unitaryGroup (Fin n) ℝ)) (R := 0) (fun i _ _ ↦ Fin.elim0 i)
    (fun _ j ↦ Fin.elim0 j)
  simpa [coldStartJ_def] using h.1
/-- Cold-start full invariant when `k = 0`. -/
theorem isGIInvariant_coldStart {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin n) (Fin 0) ℝ) (R₀ : Matrix (Fin 0) (Fin 0) ℝ) :
    IsGIInvariant (Nat.zero_le n) G A (coldStartJ hG) R₀ :=
  ⟨coldStartJ_transpose_mul_G_mul_self hG, fun i ↦ Fin.elim0 i,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
/-- Cold-start inverse identity `coldStartJ hG * (coldStartJ hG)ᵀ = G⁻¹`. -/
theorem coldStartJ_mul_transpose_eq_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    coldStartJ hG * (coldStartJ hG)ᵀ = G⁻¹ :=
  (isGIInvariant_coldStart hG (0 : Matrix (Fin n) (Fin 0) ℝ) 0).mul_transpose_eq_inv
end InvariantsAndColdStart

/-! ### 3. Block Meanings and Cholesky Uniqueness -/

section BlockMeaning
variable {n k : ℕ} {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
/-- `Rᵀ * R = Aᵀ * G⁻¹ * A` from `IsGIInvariant`. -/
theorem R_transpose_mul_R_eq (h : IsGIInvariant hkn G A J R) : Rᵀ * R = Aᵀ * G⁻¹ * A := by
  rw [← splitJ1_transpose_mul_A h, Matrix.transpose_mul]
  have h2 : Aᵀ * (splitJ2 hkn J * (splitJ2 hkn J)ᵀ) * A = 0 := by
    calc Aᵀ * (splitJ2 hkn J * (splitJ2 hkn J)ᵀ) * A
        = ((splitJ2 hkn J)ᵀ * A)ᵀ * ((splitJ2 hkn J)ᵀ * A) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [splitJ2_transpose_mul_A h, Matrix.transpose_zero, Matrix.zero_mul]
  calc (Aᵀ * (splitJ1 hkn J)ᵀᵀ) * ((splitJ1 hkn J)ᵀ * A)
      = Aᵀ * (splitJ1 hkn J * (splitJ1 hkn J)ᵀ) * A +
          Aᵀ * (splitJ2 hkn J * (splitJ2 hkn J)ᵀ) * A := by
        rw [h2, add_zero]; simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Aᵀ * G⁻¹ * A := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, splitJ1_mul_transpose_add_splitJ2_eq_inv h]
/-- `Rᵀ * R = dualHessian G A` from `IsGIInvariant`. -/
theorem R_transpose_mul_R_eq_dualHessian (h : IsGIInvariant hkn G A J R) :
    Rᵀ * R = dualHessian G A := by rw [dualHessian_def]; exact R_transpose_mul_R_eq h
/-- Two invertible upper-triangular matrices with the same Gram matrix `R₁ᵀ * R₁ = R₂ᵀ * R₂`
differ on the left by a sign-diagonal matrix `S` (`R₂ = S * R₁`). -/
theorem upperTriangular_gram_unique_up_to_sign {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular) (hgram : R₁ᵀ * R₁ = R₂ᵀ * R₂)
    (hunit : IsUnit R₁) : ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiag S ∧ R₂ = S * R₁ := by
  have hdet₁ : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hunit
  let _ : Invertible R₁ := Matrix.invertibleOfIsUnitDet R₁ hdet₁
  let S : Matrix (Fin k) (Fin k) ℝ := R₂ * R₁⁻¹
  have hS_upper : S.IsUpperTriangular := hR₂.mul (Matrix.blockTriangular_inv_of_blockTriangular hR₁)
  have hSS : Sᵀ * S = 1 := by
    calc Sᵀ * S = R₁⁻¹ᵀ * (R₂ᵀ * R₂) * R₁⁻¹ := by
          simp only [S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (R₁ * R₁⁻¹)ᵀ * (R₁ * R₁⁻¹) := by
          rw [← hgram]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv R₁ hdet₁, Matrix.transpose_one, Matrix.one_mul]
  let _ : Invertible S := invertibleOfLeftInverse S Sᵀ hSS
  have hSt_upper : Sᵀ.IsUpperTriangular := by
    rw [← Matrix.inv_eq_left_inv hSS]; exact Matrix.blockTriangular_inv_of_blockTriangular hS_upper
  have hdiag : S = Matrix.diagonal (fun i ↦ S i i) := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [Matrix.diagonal_apply_ne _ hij.ne]; simpa [Matrix.transpose_apply] using hSt_upper hij
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij.ne']; exact hS_upper hij
  have hsign : ∀ i, S i i = 1 ∨ S i i = -1 := fun i ↦ by
    have hii := congrFun (congrFun hSS i) i
    rw [hdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] at hii; exact mul_self_eq_one_iff.mp hii
  refine ⟨S, ⟨fun i ↦ S i i, hsign, hdiag⟩, ?_⟩
  dsimp only [S]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R₁ hdet₁, Matrix.mul_one]
private lemma inv_mul_A_eq_splitJ1_mul_R (h : IsGIInvariant hkn G A J R) :
    G⁻¹ * A = splitJ1 hkn J * R := by
  rw [← splitJ1_mul_transpose_add_splitJ2_eq_inv h, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, splitJ1_transpose_mul_A h, splitJ2_transpose_mul_A h, Matrix.mul_zero,
    add_zero]
/-- `J₁ = G⁻¹ * A * R⁻¹` when `R` is invertible. -/
theorem splitJ1_eq_inv_mul_A_mul_inv (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) :
    splitJ1 hkn J = G⁻¹ * A * R⁻¹ := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [← Matrix.mul_one (splitJ1 hkn J), ← Matrix.mul_nonsing_inv R hdet, ← Matrix.mul_assoc,
    ← inv_mul_A_eq_splitJ1_mul_R h]
/-- `range(J₁) = range(G⁻¹ * A)` when `R` is invertible. -/
theorem range_splitJ1_eq_range_inv_mul_A (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) :
    LinearMap.range (splitJ1 hkn J).mulVecLin = LinearMap.range (G⁻¹ * A).mulVecLin := by
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨R⁻¹ *ᵥ w, by rw [mulVec_mulVec, ← splitJ1_eq_inv_mul_A_mul_inv h hR, hw]⟩,
    fun ⟨w, hw⟩ ↦ ⟨R *ᵥ w, by rw [mulVec_mulVec, ← inv_mul_A_eq_splitJ1_mul_R h, hw]⟩⟩
/-- `range(J₂) = ker(Aᵀ)` when `R` is invertible. -/
theorem range_splitJ2_eq_ker_transpose (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) :
    LinearMap.range (splitJ2 hkn J).mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulVec_mulVec, ← Matrix.transpose_transpose (Aᵀ * splitJ2 hkn J), Matrix.transpose_mul,
      Matrix.transpose_transpose, splitJ2_transpose_mul_A h, Matrix.transpose_zero, zero_mulVec]
  · intro hv; have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp h.isUnit_G
    have hinvT : (G⁻¹)ᵀ = G⁻¹ := inv_transpose_mul_eq_inv h.mul_transpose_eq_inv
    let w : Fin n → ℝ := Jᵀ *ᵥ (G *ᵥ v)
    have hJw : J *ᵥ w = v := by simp only [w, mulVec_mulVec, ← Matrix.mul_assoc,
      h.mul_transpose_eq_inv, Matrix.nonsing_inv_mul G hdetG, one_mulVec]
    have hw1 : (splitJ1 hkn J)ᵀ *ᵥ (G *ᵥ v) = 0 := by
      rw [splitJ1_eq_inv_mul_A_mul_inv h hR, Matrix.transpose_mul, Matrix.transpose_mul, hinvT,
        mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul G hdetG,
        Matrix.mul_one, ← mulVec_mulVec, hv, mulVec_zero]
    refine ⟨fun j ↦ w ⟨k + j.1, by omega⟩, ?_⟩; conv_rhs => rw [← hJw]
    ext i; simp only [mulVec, dotProduct]; rw [sum_fin_split hkn]
    have hzero : ∑ l : Fin k, J i (Fin.castLE hkn l) * w (Fin.castLE hkn l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hl : w (Fin.castLE hkn l) = 0 := congrFun hw1 l; rw [hl, mul_zero]
    rw [hzero, zero_add]; rfl
/-- The columns of `J₂` are `G`-orthonormal. -/
theorem splitJ2_col_dotProduct_G_mulVec (h : IsGIInvariant hkn G A J R) (j₁ j₂ : Fin (n - k)) :
    (splitJ2 hkn J).col j₁ ⬝ᵥ (G *ᵥ (splitJ2 hkn J).col j₂) = if j₁ = j₂ then 1 else 0 := by
  have hcol : ∀ j, (splitJ2 hkn J).col j = splitJ2 hkn J *ᵥ Pi.single j 1 := fun j ↦ by ext i; simp
  rw [hcol j₁, hcol j₂, mulVec_dotProduct_transpose, mulVec_mulVec, mulVec_mulVec,
    splitJ2_transpose_mul_G_mul_splitJ2 h, one_mulVec, single_dotProduct, one_mul, Pi.single_apply]
/-- `range(J₁)` is the `G`-orthogonal complement of `ker(Aᵀ)`. -/
theorem range_splitJ1_iff_G_orthogonal_ker_transpose (h : IsGIInvariant hkn G A J R)
    (hR : IsUnit R) (u : Fin n → ℝ) :
    u ∈ LinearMap.range (splitJ1 hkn J).mulVecLin ↔
      ∀ v ∈ LinearMap.ker Aᵀ.mulVecLin, u ⬝ᵥ (G *ᵥ v) = 0 := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp h.isUnit_G
  have hsymmG : G.IsSymm := isSymm_of_inv_eq_mul_transpose h.isUnit_G h.mul_transpose_eq_inv
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := inv_transpose_mul_eq_inv h.mul_transpose_eq_inv
  constructor
  · intro hu v hv; rw [range_splitJ1_eq_range_inv_mul_A h hR, LinearMap.mem_range] at hu
    obtain ⟨w, rfl⟩ := hu; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    calc ((G⁻¹ * A) *ᵥ w) ⬝ᵥ (G *ᵥ v) = (G⁻¹ *ᵥ (A *ᵥ w)) ⬝ᵥ (G *ᵥ v) := by rw [← mulVec_mulVec]
      _ = w ⬝ᵥ (Aᵀ *ᵥ v) := by rw [mulVec_dotProduct_transpose, hinvT, mulVec_mulVec,
          Matrix.nonsing_inv_mul G hdetG, one_mulVec, mulVec_dotProduct_transpose]
      _ = 0 := by rw [hv, dotProduct_zero]
  · intro horth
    have hJ2 : (splitJ2 hkn J)ᵀ *ᵥ (G *ᵥ u) = 0 := by
      ext j; have hj := horth ((splitJ2 hkn J).col j) (by
        rw [← range_splitJ2_eq_ker_transpose h hR, LinearMap.mem_range]
        exact ⟨Pi.single j 1, by ext i; simp⟩)
      have hcol : (splitJ2 hkn J).col j = splitJ2 hkn J *ᵥ Pi.single j 1 := by ext i; simp
      rwa [hcol, dotProduct_mulVec_transpose, hsymmG.eq, dotProduct_mulVec_transpose,
        dotProduct_single, mul_one] at hj
    have hu_id : G⁻¹ *ᵥ (G *ᵥ u) = u := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul G hdetG, one_mulVec]
    rw [← splitJ1_mul_transpose_add_splitJ2_eq_inv h, add_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, hJ2, mulVec_zero, add_zero] at hu_id
    exact LinearMap.mem_range.mpr ⟨(splitJ1 hkn J)ᵀ *ᵥ (G *ᵥ u), hu_id⟩
/-- `J₁ * J₁ᵀ = G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹`. -/
theorem splitJ1_mul_transpose_eq (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) :
    splitJ1 hkn J * (splitJ1 hkn J)ᵀ = G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹ := by
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := inv_transpose_mul_eq_inv h.mul_transpose_eq_inv
  calc splitJ1 hkn J * (splitJ1 hkn J)ᵀ
      = (G⁻¹ * A * R⁻¹) * (G⁻¹ * A * R⁻¹)ᵀ := by rw [splitJ1_eq_inv_mul_A_mul_inv h hR]
    _ = G⁻¹ * A * (R⁻¹ * R⁻¹ᵀ) * Aᵀ * (G⁻¹)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹ := by
        rw [← inv_transpose_mul_self hR, hinvT, R_transpose_mul_R_eq h]
/-- Reduced inverse Hessian (`eq:reduced`):
`J₂ * J₂ᵀ = G⁻¹ - G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹`. -/
theorem reducedInvHessian_eq_splitJ2_mul_transpose (h : IsGIInvariant hkn G A J R)
    (hR : IsUnit R) :
    splitJ2 hkn J * (splitJ2 hkn J)ᵀ = G⁻¹ - G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹ := by
  rw [← splitJ1_mul_transpose_eq h hR]
  exact eq_sub_of_add_eq' (splitJ1_mul_transpose_add_splitJ2_eq_inv h)
end BlockMeaning

/-! ### 4. Freedom of Representation (`eq:freedom`) -/

section NonUniqueness
variable {n k : ℕ} {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J J' : Matrix (Fin n) (Fin n) ℝ} {R R' : Matrix (Fin k) (Fin k) ℝ}
/-- Forward invariance of `(J₁, J₂, R) ↦ (J₁ * S, J₂ * V, S * R)` for `IsSignDiag S` and
orthogonal `V` (`Vᵀ * V = 1`). -/
theorem isGIInvariant_transform (h : IsGIInvariant hkn G A J R)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S)
    {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hV : Vᵀ * V = 1) :
    IsGIInvariant hkn G A (joinCols hkn (splitJ1 hkn J * S) (splitJ2 hkn J * V)) (S * R) := by
  have hW : (blockDiag hkn S V)ᵀ * blockDiag hkn S V = 1 := by
    rw [blockDiag_transpose_mul_self, hS.isSymm.eq, hS.mul_self, hV, blockDiag_one]
  rw [← mul_blockDiag_eq_joinCols]
  refine h.postMul_orthogonal_invariant hW (hS.isUpperTriangular.mul h.isUpperTriangular) ?_ ?_
  · rw [mul_blockDiag_eq_joinCols, splitJ1_joinCols, Matrix.transpose_mul, Matrix.mul_assoc,
      splitJ1_transpose_mul_A h, hS.isSymm.eq]
  · rw [mul_blockDiag_eq_joinCols, splitJ2_joinCols, Matrix.transpose_mul, Matrix.mul_assoc,
      splitJ2_transpose_mul_A h, Matrix.mul_zero]
/-- Converse characterization (`eq:freedom`): any two pairs `(J, R)` and `(J', R')` satisfying
`IsGIInvariant` with invertible `R` satisfy `R' = S * R`, `J₁' = J₁ * S`, `J₂' = J₂ * V` for
sign-diagonal `S` and orthogonal `V` (`Vᵀ * V = 1`). -/
theorem eq_transform_of_isGIInvariant (h : IsGIInvariant hkn G A J R)
    (h' : IsGIInvariant hkn G A J' R') (hR : IsUnit R) :
    ∃ (S : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ),
      IsSignDiag S ∧ Vᵀ * V = 1 ∧ R' = S * R ∧
        splitJ1 hkn J' = splitJ1 hkn J * S ∧ splitJ2 hkn J' = splitJ2 hkn J * V := by
  have hgram : Rᵀ * R = R'ᵀ * R' := by rw [R_transpose_mul_R_eq h, R_transpose_mul_R_eq h']
  obtain ⟨S, hS, hR'eq⟩ :=
    upperTriangular_gram_unique_up_to_sign h.isUpperTriangular h'.isUpperTriangular hgram hR
  have hR'unit : IsUnit R' := by rw [hR'eq]; exact hS.isUnit.mul hR
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hR'inv : R'⁻¹ = R⁻¹ * S := Matrix.inv_eq_right_inv (by
    rw [hR'eq, Matrix.mul_assoc, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv R hdetR,
      Matrix.one_mul, hS.mul_self])
  have hJ1 : splitJ1 hkn J' = splitJ1 hkn J * S := by
    rw [splitJ1_eq_inv_mul_A_mul_inv h' hR'unit, hR'inv, ← Matrix.mul_assoc,
      ← splitJ1_eq_inv_mul_A_mul_inv h hR]
  let V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := (splitJ2 hkn J)ᵀ * G * splitJ2 hkn J'
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp h.isUnit_G
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := inv_transpose_mul_eq_inv h.mul_transpose_eq_inv
  have hJ1G2 : (splitJ1 hkn J)ᵀ * G * splitJ2 hkn J' = 0 := by
    rw [splitJ1_eq_inv_mul_A_mul_inv h hR]
    simp only [Matrix.transpose_mul, hinvT, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul G hdetG, Matrix.one_mul,
      ← Matrix.transpose_transpose (Aᵀ * splitJ2 hkn J'), Matrix.transpose_mul,
      Matrix.transpose_transpose, splitJ2_transpose_mul_A h', Matrix.transpose_zero,
      Matrix.mul_zero]
  have hJ2 : splitJ2 hkn J' = splitJ2 hkn J * V := by
    calc splitJ2 hkn J' = (G⁻¹ * G) * splitJ2 hkn J' := by
          rw [Matrix.nonsing_inv_mul G hdetG, Matrix.one_mul]
      _ = splitJ1 hkn J * ((splitJ1 hkn J)ᵀ * G * splitJ2 hkn J') +
            splitJ2 hkn J * ((splitJ2 hkn J)ᵀ * G * splitJ2 hkn J') := by
          rw [← splitJ1_mul_transpose_add_splitJ2_eq_inv h]
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = splitJ2 hkn J * V := by rw [hJ1G2, Matrix.mul_zero, zero_add]
  have hV : Vᵀ * V = 1 := by
    calc Vᵀ * V = (splitJ2 hkn J * V)ᵀ * G * (splitJ2 hkn J * V) := by
          conv_lhs => rw [← Matrix.mul_one Vᵀ, ← splitJ2_transpose_mul_G_mul_splitJ2 h]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hJ2, splitJ2_transpose_mul_G_mul_splitJ2 h']
  exact ⟨S, V, hS, hV, hR'eq, hJ1, hJ2⟩
end NonUniqueness

/-! ### 5. Search Directions, Closed Forms, and Representation Independence -/

section SearchDirections
variable {n k : ℕ}
/-- Full transformed direction `d = Jᵀ *ᵥ nStar`. -/
noncomputable def giVecD (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) : Fin n → ℝ :=
  Jᵀ *ᵥ nStar
lemma giVecD_def (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    giVecD J nStar = Jᵀ *ᵥ nStar := by rfl
@[simp, grind =] lemma giVecD_zero (J : Matrix (Fin n) (Fin n) ℝ) : giVecD J 0 = 0 := by
  simp [giVecD_def]
/-- Leading `k`-vector `d₁ = J₁ᵀ *ᵥ nStar`. -/
noncomputable def giVecD1 (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    Fin k → ℝ := (splitJ1 hkn J)ᵀ *ᵥ nStar
lemma giVecD1_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    giVecD1 hkn J nStar = (splitJ1 hkn J)ᵀ *ᵥ nStar := by rfl
@[simp, grind =] lemma giVecD1_zero (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    giVecD1 hkn J 0 = 0 := by simp [giVecD1_def]
/-- Trailing `(n - k)`-vector `d₂ = J₂ᵀ *ᵥ nStar`. -/
noncomputable def giVecD2 (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    Fin (n - k) → ℝ := (splitJ2 hkn J)ᵀ *ᵥ nStar
lemma giVecD2_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    giVecD2 hkn J nStar = (splitJ2 hkn J)ᵀ *ᵥ nStar := by rfl
@[simp, grind =] lemma giVecD2_zero (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    giVecD2 hkn J 0 = 0 := by simp [giVecD2_def]
/-- Primal step direction `z = J₂ *ᵥ d₂`. -/
noncomputable def giVecZ (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    Fin n → ℝ := splitJ2 hkn J *ᵥ giVecD2 hkn J nStar
lemma giVecZ_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar = splitJ2 hkn J *ᵥ giVecD2 hkn J nStar := by rfl
@[simp, grind =] lemma giVecZ_zero (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) :
    giVecZ hkn J 0 = 0 := by simp [giVecZ_def]
/-- Dual multiplier step direction `r = R⁻¹ *ᵥ d₁`. -/
noncomputable def giVecR (hkn : k ≤ n) (R : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) : Fin k → ℝ := R⁻¹ *ᵥ giVecD1 hkn J nStar
lemma giVecR_def (hkn : k ≤ n) (R : Matrix (Fin k) (Fin k) ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (nStar : Fin n → ℝ) : giVecR hkn R J nStar = R⁻¹ *ᵥ giVecD1 hkn J nStar := by rfl
@[simp, grind =] lemma giVecR_zero (hkn : k ≤ n) (R : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) : giVecR hkn R J 0 = 0 := by simp [giVecR_def]
/-- Coordinate identification: `giVecD1` equals the first `k` entries of `giVecD`. -/
theorem giVecD1_eq_giVecD_castLE (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ)
    (i : Fin k) : giVecD1 hkn J nStar i = giVecD J nStar (Fin.castLE hkn i) := by rfl
/-- Coordinate identification: `giVecD2` equals the trailing `n - k` entries of `giVecD`. -/
theorem giVecD2_eq_giVecD_natAdd (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ)
    (j : Fin (n - k)) : giVecD2 hkn J nStar j = giVecD J nStar ⟨k + j.1, by omega⟩ := by rfl

section ClosedForms
variable {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J Jhat : Matrix (Fin n) (Fin n) ℝ} {R Rhat : Matrix (Fin k) (Fin k) ℝ}
private lemma isUnit_of_isGIInvariant_eq (h : IsGIInvariant hkn G A J R)
    (hhat : IsGIInvariant hkn G A Jhat Rhat) (hR : IsUnit R) : IsUnit Rhat := by
  have hgram : Rhatᵀ * Rhat = Rᵀ * R := by rw [R_transpose_mul_R_eq hhat, R_transpose_mul_R_eq h]
  have hdet : Rhat.det * Rhat.det = R.det * R.det := by
    have := congrArg Matrix.det hgram; simpa [Matrix.det_mul, Matrix.det_transpose] using this
  have hne : Rhat.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet
    exact ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero (mul_self_eq_zero.mp hdet.symm)
  exact (Matrix.isUnit_iff_isUnit_det Rhat).mpr (isUnit_iff_ne_zero.mpr hne)
/-- Closed form (`eq:rclosed`): `r = (Aᵀ * G⁻¹ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (G⁻¹ *ᵥ nStar))`. -/
theorem giVecR_eq_closed (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    giVecR hkn R J nStar = (Aᵀ * G⁻¹ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (G⁻¹ *ᵥ nStar)) := by
  have hinvT : (G⁻¹)ᵀ = G⁻¹ := inv_transpose_mul_eq_inv h.mul_transpose_eq_inv
  have hAT : Aᵀ *ᵥ (G⁻¹ *ᵥ nStar) = Rᵀ *ᵥ giVecD1 hkn J nStar := by
    calc Aᵀ *ᵥ (G⁻¹ *ᵥ nStar) = (G⁻¹ * A)ᵀ *ᵥ nStar := by
          rw [mulVec_mulVec, Matrix.transpose_mul, hinvT]
      _ = (splitJ1 hkn J * R)ᵀ *ᵥ nStar := by rw [inv_mul_A_eq_splitJ1_mul_R h]
      _ = Rᵀ *ᵥ giVecD1 hkn J nStar := by rw [Matrix.transpose_mul, ← mulVec_mulVec]; rfl
  rw [giVecR_def, hAT, ← R_transpose_mul_R_eq h, inv_transpose_mul_self hR, mulVec_mulVec,
    Matrix.mul_assoc, inv_mul_cancel_transpose hR, Matrix.mul_one]
/-- Closed form (`eq:zclosed`): `z = (G⁻¹ - G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹) *ᵥ nStar`. -/
theorem giVecZ_eq_closed (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar = (G⁻¹ - G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹) *ᵥ nStar := by
  rw [giVecZ_def, giVecD2_def, mulVec_mulVec, reducedInvHessian_eq_splitJ2_mul_transpose h hR]
/-- Representation independence for `z`. -/
theorem giVecZ_eq_of_isGIInvariant (h : IsGIInvariant hkn G A J R)
    (hhat : IsGIInvariant hkn G A Jhat Rhat) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    giVecZ hkn Jhat nStar = giVecZ hkn J nStar := by
  rw [giVecZ_eq_closed hhat (isUnit_of_isGIInvariant_eq h hhat hR), giVecZ_eq_closed h hR]
/-- Representation independence for `r`. -/
theorem giVecR_eq_of_isGIInvariant (h : IsGIInvariant hkn G A J R)
    (hhat : IsGIInvariant hkn G A Jhat Rhat) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    giVecR hkn Rhat Jhat nStar = giVecR hkn R J nStar := by
  rw [giVecR_eq_closed hhat (isUnit_of_isGIInvariant_eq h hhat hR), giVecR_eq_closed h hR]
end ClosedForms
end SearchDirections

/-! ### 6. IEEE-754 Exact Sign-Flip Invariance -/

section IEEESignFlip
/-- Left-to-right summation evaluated with unary rounding map `fl : ℝ → ℝ`. -/
noncomputable def sumWith (fl : ℝ → ℝ) : {m : ℕ} → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => fl (sumWith fl (Fin.init x) + x (Fin.last _))
/-- Inner product evaluated with unary rounding map `fl : ℝ → ℝ`. -/
noncomputable def dotWith (fl : ℝ → ℝ) {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  sumWith fl fun i ↦ fl (x i * y i)
/-- Matrix-vector product evaluated rowwise via `dotWith fl`. -/
noncomputable def mulVecWith (fl : ℝ → ℝ) {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin r → ℝ) : Fin m → ℝ := fun i ↦ dotWith fl (M i) v
/-- Single back-substitution update step at row `i` evaluated with rounding map `fl`. -/
noncomputable def backSubStepWith (fl : ℝ → ℝ) {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (b x : Fin k → ℝ) (i : Fin k) : ℝ :=
  fl (fl (b i - sumWith fl fun t : Fin (k - (i.1 + 1)) ↦
    fl (R i ⟨(i.1 + 1) + t.1, by omega⟩ * x ⟨(i.1 + 1) + t.1, by omega⟩)) / R i i)
/-- Recursive back-substitution sweep from row `k - 1` down to `k - m` evaluated with `fl`. -/
noncomputable def backSubIterWith (fl : ℝ → ℝ) {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) : ℕ → (Fin k → ℝ)
  | 0 => fun _ ↦ 0
  | m + 1 => let x := backSubIterWith fl R b m; if h : m < k then
      Function.update x ⟨k - 1 - m, by omega⟩ (backSubStepWith fl R b x ⟨k - 1 - m, by omega⟩)
    else x
/-- Upper-triangular back-substitution solving `R *ᵥ x = b` evaluated with rounding map `fl`. -/
noncomputable def backSubWith (fl : ℝ → ℝ) {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) : Fin k → ℝ := backSubIterWith fl R b k
/-- With exact arithmetic (`fl = id`), `sumWith id` equals `∑ i, x i`. -/
theorem sumWith_id : ∀ {m : ℕ} (x : Fin m → ℝ), sumWith id x = ∑ i : Fin m, x i
  | 0, _ => by simp [sumWith]
  | 1, _ => by simp [sumWith]
  | m + 2, x => by
      change sumWith id (Fin.init x) + x (Fin.last (m + 1)) = _
      rw [sumWith_id (Fin.init x)]; conv_rhs => rw [Fin.sum_univ_castSucc]
      exact congrArg (· + x (Fin.last (m + 1))) (Finset.sum_congr rfl fun _ _ ↦ rfl)
/-- With exact arithmetic (`fl = id`), `dotWith id` equals `x ⬝ᵥ y`. -/
theorem dotWith_id {m : ℕ} (x y : Fin m → ℝ) : dotWith id x y = x ⬝ᵥ y := sumWith_id _
/-- With exact arithmetic (`fl = id`), `mulVecWith id M v` equals `M *ᵥ v`. -/
theorem mulVecWith_id {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) :
    mulVecWith id M v = M *ᵥ v := by ext i; exact dotWith_id (M i) v
private lemma sumWith_sign_mul {fl : ℝ → ℝ} (hfl : ∀ z, fl (-z) = -fl z) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : ∀ {m : ℕ} (x : Fin m → ℝ),
    sumWith fl (fun i ↦ s * x i) = s * sumWith fl x
  | 0, _ => by simp [sumWith]
  | 1, _ => by simp [sumWith]
  | m + 2, x => by
      change fl (sumWith fl (Fin.init fun i ↦ s * x i) + s * x (Fin.last (m + 1))) =
        s * fl (sumWith fl (Fin.init x) + x (Fin.last (m + 1)))
      rw [show Fin.init (fun i : Fin (m + 2) ↦ s * x i) = fun i ↦ s * Fin.init x i from rfl,
        sumWith_sign_mul hfl hs (Fin.init x), ← mul_add]
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, neg_one_mul, hfl]
private lemma sum_fin_split_at {k : ℕ} (i : Fin k) (f : Fin k → ℝ) : ∑ l : Fin k, f l =
    (∑ l : Fin i.1, f ⟨l.1, by omega⟩) + f i +
      ∑ t : Fin (k - (i.1 + 1)), f ⟨(i.1 + 1) + t.1, by omega⟩ := by
  rw [sum_fin_split (i.isLt : i.1 + 1 ≤ k)]; congr 1; rw [Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl
private lemma backSubIterWith_id_spec {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.IsUpperTriangular) (hdiag : ∀ i, R i i ≠ 0) (b : Fin k → ℝ) :
    ∀ m, m ≤ k → ∀ j : Fin k, k - m ≤ j.1 → (R *ᵥ backSubIterWith id R b m) j = b j
  | 0, _, j, hj => by omega
  | m + 1, hm, j, hj => by
    let x := backSubIterWith id R b m; have hlt : m < k := by omega
    let idx : Fin k := ⟨k - 1 - m, by omega⟩
    have hx_eq : backSubIterWith id R b (m + 1) =
        Function.update x idx (backSubStepWith id R b x idx) := by
      simp [backSubIterWith, hlt, x, idx]
    rw [hx_eq]; by_cases hj_idx : j = idx
    · rw [hj_idx]; simp only [mulVec, dotProduct]; rw [sum_fin_split_at idx]
      have hlow : ∑ l : Fin idx.1, R idx ⟨l.1, by omega⟩ *
          Function.update x idx (backSubStepWith id R b x idx) ⟨l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [hR (by simp [Fin.lt_def, l.isLt] : (⟨l.1, by omega⟩ : Fin k) < idx), zero_mul]
      have hhi : ∑ t : Fin (k - (idx.1 + 1)), R idx ⟨(idx.1 + 1) + t.1, by omega⟩ *
          Function.update x idx (backSubStepWith id R b x idx) ⟨(idx.1 + 1) + t.1, by omega⟩ =
          sumWith id fun t : Fin (k - (idx.1 + 1)) ↦
            R idx ⟨(idx.1 + 1) + t.1, by omega⟩ * x ⟨(idx.1 + 1) + t.1, by omega⟩ := by
        rw [sumWith_id]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      rw [hlow, zero_add, hhi, Function.update_self]
      change R idx idx * ((b idx - sumWith id fun t : Fin (k - (idx.1 + 1)) ↦
        R idx ⟨(idx.1 + 1) + t.1, by omega⟩ * x ⟨(idx.1 + 1) + t.1, by omega⟩) / R idx idx) +
          _ = b idx
      rw [mul_div_cancel₀ _ (hdiag idx), sub_add_cancel]
    · have hj_ne : j.1 ≠ idx.1 := fun h ↦ hj_idx (Fin.ext h)
      have hj_gt : k - m ≤ j.1 := by change j.1 ≠ k - 1 - m at hj_ne; omega
      have hrow : ∑ l : Fin k, R j l * Function.update x idx (backSubStepWith id R b x idx) l =
          ∑ l : Fin k, R j l * x l := Finset.sum_congr rfl fun l _ ↦ by
        by_cases hl : l = idx
        · rw [hl, hR (by simp [Fin.lt_def, idx]; omega), zero_mul, zero_mul]
        · rw [Function.update_of_ne hl]
      change (∑ l : Fin k, R j l * Function.update x idx (backSubStepWith id R b x idx) l) = b j
      rw [hrow]; exact backSubIterWith_id_spec hR hdiag b m (by omega) j hj_gt
/-- Soundness check: with exact arithmetic (`fl = id`), upper-triangular `R` with nonzero diagonal
satisfies `R *ᵥ backSubWith id R b = b`. -/
theorem mulVec_backSubWith_id {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.IsUpperTriangular) (hdiag : ∀ i, R i i ≠ 0) (b : Fin k → ℝ) :
    R *ᵥ backSubWith id R b = b := by
  ext j; exact backSubIterWith_id_spec hR hdiag b k le_rfl j (by simp)
/-- With exact arithmetic (`fl = id`), invertible upper-triangular `R` satisfies
`backSubWith id R b = R⁻¹ *ᵥ b`. -/
theorem backSubWith_id_eq_inv_mulVec {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.IsUpperTriangular) (hunit : IsUnit R) (b : Fin k → ℝ) :
    backSubWith id R b = R⁻¹ *ᵥ b := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hunit
  have hdiag : ∀ i, R i i ≠ 0 := fun i ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_of_isUpperTriangular hR] at hunit
    exact Finset.prod_ne_zero_iff.mp hunit i (Finset.mem_univ i)
  rw [← one_mulVec (backSubWith id R b), ← Matrix.nonsing_inv_mul R hdet, ← mulVec_mulVec,
    mulVec_backSubWith_id hR hdiag b]

section RN
variable (p : ℕ)
/-- Multiplying by `s ∈ {1, -1}` commutes with `FloatingPoint.rnBinade p`. -/
theorem rnBinade_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    FloatingPoint.rnBinade p (s * x) = s * FloatingPoint.rnBinade p x := by
  rcases hs with rfl | rfl <;> simp [FloatingPoint.rnBinade_neg]
/-- Right-multiplying by `s ∈ {1, -1}` commutes with `FloatingPoint.rnBinade p`. -/
theorem rnBinade_mul_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    FloatingPoint.rnBinade p (x * s) = FloatingPoint.rnBinade p x * s := by
  rw [mul_comm, rnBinade_sign_mul p hs, mul_comm]
/-- Multiplying by `s ∈ {1, -1}` preserves membership in `FloatingPoint.IsBinaryFloat p`. -/
theorem isBinaryFloat_sign_mul_iff {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    FloatingPoint.IsBinaryFloat p (s * x) ↔ FloatingPoint.IsBinaryFloat p x := by
  rcases hs with rfl | rfl <;> simp [FloatingPoint.isBinaryFloat_neg_iff]
/-- IEEE-754 left-to-right rounded summation under `FloatingPoint.rnBinade p`. -/
noncomputable def rnSum {m : ℕ} (x : Fin m → ℝ) : ℝ := sumWith (FloatingPoint.rnBinade p) x
lemma rnSum_def {m : ℕ} (x : Fin m → ℝ) : rnSum p x = sumWith (FloatingPoint.rnBinade p) x := by rfl
/-- IEEE-754 rounded inner product under `FloatingPoint.rnBinade p`. -/
noncomputable def rnDot {m : ℕ} (x y : Fin m → ℝ) : ℝ := dotWith (FloatingPoint.rnBinade p) x y
lemma rnDot_def {m : ℕ} (x y : Fin m → ℝ) :
    rnDot p x y = dotWith (FloatingPoint.rnBinade p) x y := by rfl
/-- IEEE-754 rounded matrix-vector product under `FloatingPoint.rnBinade p`. -/
noncomputable def rnMulVec {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) : Fin m → ℝ :=
  mulVecWith (FloatingPoint.rnBinade p) M v
lemma rnMulVec_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) :
    rnMulVec p M v = mulVecWith (FloatingPoint.rnBinade p) M v := by rfl
/-- IEEE-754 rounded upper-triangular back-substitution under `FloatingPoint.rnBinade p`. -/
noncomputable def rnBackSub {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) : Fin k → ℝ :=
  backSubWith (FloatingPoint.rnBinade p) R b
lemma rnBackSub_def {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    rnBackSub p R b = backSubWith (FloatingPoint.rnBinade p) R b := by rfl
private lemma isBinaryFloat_sumWith_rnBinade (hp : 1 ≤ p) : ∀ {m : ℕ} (x : Fin m → ℝ),
    (∀ i, FloatingPoint.IsBinaryFloat p (x i)) →
      FloatingPoint.IsBinaryFloat p (sumWith (FloatingPoint.rnBinade p) x)
  | 0, _, _ => FloatingPoint.isBinaryFloat_zero p
  | 1, _x, hx => hx 0
  | _ + 2, _, _ => FloatingPoint.isBinaryFloat_rnBinade hp _
/-- Every IEEE-754 rounded inner product lies on the binary precision-`p` grid when `1 ≤ p`. -/
theorem isBinaryFloat_rnDot (hp : 1 ≤ p) {m : ℕ} (x y : Fin m → ℝ) :
    FloatingPoint.IsBinaryFloat p (rnDot p x y) :=
  isBinaryFloat_sumWith_rnBinade p hp _ fun _ ↦ FloatingPoint.isBinaryFloat_rnBinade hp _
/-- Every entry of `rnBackSub p R b` lies on the binary precision-`p` grid when `1 ≤ p`. -/
theorem isBinaryFloat_rnBackSub (hp : 1 ≤ p) {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (b : Fin k → ℝ) (i : Fin k) : FloatingPoint.IsBinaryFloat p (rnBackSub p R b i) := by
  suffices h : ∀ m j, FloatingPoint.IsBinaryFloat p
      (backSubIterWith (FloatingPoint.rnBinade p) R b m j) from h k i
  intro m; induction m with
  | zero => intro j; exact FloatingPoint.isBinaryFloat_zero p
  | succ r ih =>
    intro j; dsimp only [backSubIterWith]; split_ifs with hr
    · by_cases hj : j = ⟨k - 1 - r, by omega⟩
      · rw [hj, Function.update_self]; exact FloatingPoint.isBinaryFloat_rnBinade hp _
      · rw [Function.update_of_ne hj]; exact ih j
    · exact ih j
/-- Exact sign pull-out on the left of `rnDot`. -/
theorem rnDot_sign_mul_left {m : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) (x y : Fin m → ℝ) :
    rnDot p (fun i ↦ s * x i) y = s * rnDot p x y := by
  have hprod : (fun i ↦ FloatingPoint.rnBinade p ((s * x i) * y i)) =
      fun i ↦ s * FloatingPoint.rnBinade p (x i * y i) := by
    ext i; rw [mul_assoc, rnBinade_sign_mul p hs]
  change sumWith (FloatingPoint.rnBinade p) _ = s * sumWith (FloatingPoint.rnBinade p) _
  rw [hprod]; exact sumWith_sign_mul (FloatingPoint.rnBinade_neg p) hs _
/-- Exact sign pull-out on the right of `rnDot`. -/
theorem rnDot_sign_mul_right {m : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) (x y : Fin m → ℝ) :
    rnDot p x (fun i ↦ s * y i) = s * rnDot p x y := by
  have hcomm : ∀ a b : Fin m → ℝ, rnDot p a b = rnDot p b a := fun a b ↦ by
    change sumWith (FloatingPoint.rnBinade p) _ = sumWith (FloatingPoint.rnBinade p) _
    congr 1; ext i; rw [mul_comm]
  rw [hcomm x, rnDot_sign_mul_left p hs, hcomm]
/-- Exact paired sign-cancellation in `rnDot`. -/
theorem rnDot_sign_cancel {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (x y : Fin m → ℝ) : rnDot p (fun i ↦ s i * x i) (fun i ↦ s i * y i) = rnDot p x y := by
  change sumWith (FloatingPoint.rnBinade p) _ = sumWith (FloatingPoint.rnBinade p) _
  congr 1; ext i; have hsq : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
  rw [show (s i * x i) * (s i * y i) = (s i * s i) * (x i * y i) by ring, hsq, one_mul]
/-- Exact IEEE-754 sign-diagonal scaling on the left of `rnMulVec`. -/
theorem rnMulVec_sign_diag_left {m r : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsSignDiag S)
    (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) :
    rnMulVec p (S * M) v = S *ᵥ rnMulVec p M v := by
  obtain ⟨s, hs, rfl⟩ := hS; ext i; rw [Matrix.mulVec_diagonal]
  have hrow : (Matrix.diagonal s * M) i = fun j ↦ s i * M i j := by ext j; rw [Matrix.diagonal_mul]
  change dotWith (FloatingPoint.rnBinade p) ((Matrix.diagonal s * M) i) v =
    s i * dotWith (FloatingPoint.rnBinade p) (M i) v
  rw [hrow]; exact rnDot_sign_mul_left p (hs i) (M i) v
/-- Exact IEEE-754 sign-flip invariance of upper-triangular back-substitution. -/
theorem rnBackSub_sign_invariant {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S)
    (R : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    rnBackSub p (S * R) (S *ᵥ b) = rnBackSub p R b := by
  obtain ⟨s, hs, rfl⟩ := hS
  suffices h : ∀ m, backSubIterWith (FloatingPoint.rnBinade p) (Matrix.diagonal s * R)
      (Matrix.diagonal s *ᵥ b) m = backSubIterWith (FloatingPoint.rnBinade p) R b m by
    rw [rnBackSub_def, rnBackSub_def, backSubWith]; exact h k
  intro m; induction m with
  | zero => rfl
  | succ r ih =>
    dsimp only [backSubIterWith]; rw [ih]; split_ifs with hr
    · congr 1; let idx : Fin k := ⟨k - 1 - r, by omega⟩
      let x := backSubIterWith (FloatingPoint.rnBinade p) R b r
      have hs_idx := hs idx; have hsne : s idx ≠ 0 := by rcases hs_idx with h | h <;> norm_num [h]
      have hfn : (fun t : Fin (k - (idx.1 + 1)) ↦ FloatingPoint.rnBinade p
            ((Matrix.diagonal s * R) idx ⟨(idx.1 + 1) + t.1, by omega⟩ *
              x ⟨(idx.1 + 1) + t.1, by omega⟩)) =
          fun t : Fin (k - (idx.1 + 1)) ↦ s idx * FloatingPoint.rnBinade p
            (R idx ⟨(idx.1 + 1) + t.1, by omega⟩ * x ⟨(idx.1 + 1) + t.1, by omega⟩) := by
        ext t; rw [Matrix.diagonal_mul, mul_assoc, rnBinade_sign_mul p hs_idx]
      dsimp only [backSubStepWith]
      rw [hfn, sumWith_sign_mul (FloatingPoint.rnBinade_neg p) hs_idx, Matrix.mulVec_diagonal,
        Matrix.diagonal_mul, ← mul_sub, rnBinade_sign_mul p hs_idx, mul_div_mul_left _ _ hsne]
    · rfl
/-- Exact IEEE-754 sign-flip transformation of `d₁ = J₁ᵀ *ᵥ nStar`. -/
theorem rnGiVecD1_sign_flip {n k : ℕ} (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S) (nStar : Fin n → ℝ) :
    rnMulVec p (splitJ1 hkn J * S)ᵀ nStar = S *ᵥ rnMulVec p (splitJ1 hkn J)ᵀ nStar := by
  rw [Matrix.transpose_mul, hS.isSymm.eq]; exact rnMulVec_sign_diag_left p hS (splitJ1 hkn J)ᵀ nStar
/-- Exact IEEE-754 sign-flip invariance of `z = J₂ *ᵥ (J₂ᵀ *ᵥ nStar)` under any sign-diagonal
column flip `V` of `J₂` (including `V = 1`). -/
theorem rnGiVecZ_sign_flip {n k : ℕ} (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hV : IsSignDiag V) (nStar : Fin n → ℝ) :
    rnMulVec p (splitJ2 hkn J * V) (rnMulVec p (splitJ2 hkn J * V)ᵀ nStar) =
      rnMulVec p (splitJ2 hkn J) (rnMulVec p (splitJ2 hkn J)ᵀ nStar) := by
  have hV' := hV; obtain ⟨v, hv, rfl⟩ := hV
  have hd2 : rnMulVec p (splitJ2 hkn J * Matrix.diagonal v)ᵀ nStar =
      Matrix.diagonal v *ᵥ rnMulVec p (splitJ2 hkn J)ᵀ nStar := by
    rw [Matrix.transpose_mul, hV'.isSymm.eq]
    exact rnMulVec_sign_diag_left p hV' (splitJ2 hkn J)ᵀ nStar
  rw [hd2]; ext i
  have hrow : (splitJ2 hkn J * Matrix.diagonal v) i = fun j ↦ v j * splitJ2 hkn J i j := by
    ext j; rw [Matrix.mul_diagonal, mul_comm]
  have hvec : Matrix.diagonal v *ᵥ rnMulVec p (splitJ2 hkn J)ᵀ nStar =
      fun j ↦ v j * rnMulVec p (splitJ2 hkn J)ᵀ nStar j := by
    ext j; rw [Matrix.mulVec_diagonal]
  change dotWith (FloatingPoint.rnBinade p) ((splitJ2 hkn J * Matrix.diagonal v) i) _ =
    dotWith (FloatingPoint.rnBinade p) (splitJ2 hkn J i) _
  rw [hrow, hvec]; exact rnDot_sign_cancel p hv _ _
/-- Exact IEEE-754 sign-flip invariance of `r` under `(J₁, R) ↦ (J₁ * S, S * R)`. -/
theorem rnGiVecR_sign_flip {n k : ℕ} (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S)
    (nStar : Fin n → ℝ) :
    rnBackSub p (S * R) (rnMulVec p (splitJ1 hkn J * S)ᵀ nStar) =
      rnBackSub p R (rnMulVec p (splitJ1 hkn J)ᵀ nStar) := by
  rw [rnGiVecD1_sign_flip p hkn J hS nStar, rnBackSub_sign_invariant p hS R]
end RN

/-! #### Extended IEEE-754 Arithmetic (`ExtFloat`: Overflow, Subnormal Underflow, and NaN) -/

section ExtIEEE
open FloatingPoint

/-- Sign action on `ExtFloat`: leaves `x` unchanged for `s = 1`, negates for `s = -1`. -/
noncomputable def extSignAct (s : ℝ) (x : ExtFloat) : ExtFloat := if s = 1 then x else x.extNeg

@[simp] lemma extSignAct_one (x : ExtFloat) : extSignAct 1 x = x := by simp [extSignAct]
@[simp] lemma extSignAct_neg_one (x : ExtFloat) : extSignAct (-1) x = x.extNeg := by
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simp [extSignAct, h]
lemma extSignAct_finite {s : ℝ} (hs : s = 1 ∨ s = -1) (y : ℝ) :
    extSignAct s (.finite y) = .finite (s * y) := by
  rcases hs with rfl | rfl <;> simp

private lemma extAdd_extNeg (fmt : BinaryFormat) (a b : ExtFloat) :
    extAdd fmt a.extNeg b.extNeg = (extAdd fmt a b).extNeg := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _
  · simp only [ExtFloat.extNeg_finite, extAdd_finite_finite]
    rw [show -x + -y = -(x + y) by ring, rnFormat_neg]
  · simp
  · simp
  · simp
  · by_cases h : s₁ = s₂ <;> simp [h]
  · simp
  · simp
  · simp
  · simp

private lemma extSub_extNeg (fmt : BinaryFormat) (a b : ExtFloat) :
    extSub fmt a.extNeg b.extNeg = (extSub fmt a b).extNeg := by
  rw [extSub_eq_extAdd_extNeg, extSub_eq_extAdd_extNeg, extAdd_extNeg]

private lemma extMul_extNeg_left (fmt : BinaryFormat) (a b : ExtFloat) :
    extMul fmt a.extNeg b = (extMul fmt a b).extNeg := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _
  · simp only [ExtFloat.extNeg_finite, extMul_finite_finite]
    rw [show -x * y = -(x * y) by ring, rnFormat_neg]
  · simp only [ExtFloat.extNeg_finite, extMul_finite_inf]
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h.ne, h, not_lt.mpr (neg_pos.mpr h).le, Bool.xor_comm]
    · simp
    · simp [h.ne', not_lt.mpr h.le, neg_neg_of_pos h, Bool.xor_comm]
  · simp
  · simp only [ExtFloat.extNeg_inf, extMul_inf_finite]
    by_cases hy : y = 0 <;> simp [hy]
  · simp [Bool.xor_comm]
  · simp
  · simp
  · simp
  · simp

private lemma extMul_extNeg_right (fmt : BinaryFormat) (a b : ExtFloat) :
    extMul fmt a b.extNeg = (extMul fmt a b).extNeg := by
  rw [extMul_comm, extMul_extNeg_left, extMul_comm]

private lemma extMul_extNeg_extNeg (fmt : BinaryFormat) (a b : ExtFloat) :
    extMul fmt a.extNeg b.extNeg = extMul fmt a b := by
  rw [extMul_extNeg_left, extMul_extNeg_right, ExtFloat.extNeg_extNeg]

private lemma extDiv_extNeg_extNeg (fmt : BinaryFormat) {a b : ExtFloat} (hb : b ≠ .finite 0) :
    extDiv fmt a.extNeg b.extNeg = extDiv fmt a b := by
  rcases a with x | s₁ | _ <;> rcases b with y | s₂ | _
  · have hy : y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    simp only [ExtFloat.extNeg_finite, extDiv_finite_finite, neg_ne_zero.mpr hy, hy, ↓reduceIte]
    rw [neg_div_neg_eq]
  · simp
  · simp
  · have hy : y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    simp only [ExtFloat.extNeg_inf, ExtFloat.extNeg_finite, extDiv_inf_finite]
    rcases lt_trichotomy y 0 with h | rfl | h
    · simp [h, not_lt.mpr (neg_pos.mpr h).le]
    · exact absurd rfl hy
    · simp [not_lt.mpr h.le, neg_neg_of_pos h]
  · simp
  · simp
  · simp
  · simp
  · simp

/-- Left-to-right `ExtFloat` summation in IEEE-754 binary format `fmt`. -/
noncomputable def extSum (fmt : BinaryFormat) : {m : ℕ} → (Fin m → ExtFloat) → ExtFloat
  | 0, _ => .finite 0
  | 1, x => x 0
  | _ + 2, x => extAdd fmt (extSum fmt (Fin.init x)) (x (Fin.last _))

/-- `ExtFloat` inner product in IEEE-754 binary format `fmt`. -/
noncomputable def extDot (fmt : BinaryFormat) {m : ℕ} (x y : Fin m → ExtFloat) : ExtFloat :=
  extSum fmt fun i ↦ extMul fmt (x i) (y i)

/-- `ExtFloat` matrix-vector product in IEEE-754 binary format `fmt`. -/
noncomputable def extMulVec (fmt : BinaryFormat) {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ExtFloat) (v : Fin r → ExtFloat) : Fin m → ExtFloat :=
  fun i ↦ extDot fmt (M i) v

/-- Single back-substitution update step in `ExtFloat` arithmetic for format `fmt`. -/
noncomputable def extBackSubStep (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b x : Fin k → ExtFloat) (i : Fin k) : ExtFloat :=
  extDiv fmt
    (extSub fmt (b i) (extSum fmt fun t : Fin (k - (i.1 + 1)) ↦
      extMul fmt (R i ⟨(i.1 + 1) + t.1, by omega⟩) (x ⟨(i.1 + 1) + t.1, by omega⟩)))
    (R i i)

/-- Recursive back-substitution sweep in `ExtFloat` arithmetic for format `fmt`. -/
noncomputable def extBackSubIter (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b : Fin k → ExtFloat) : ℕ → (Fin k → ExtFloat)
  | 0 => fun _ ↦ .finite 0
  | m + 1 => let x := extBackSubIter fmt R b m; if h : m < k then
      Function.update x ⟨k - 1 - m, by omega⟩
        (extBackSubStep fmt R b x ⟨k - 1 - m, by omega⟩)
    else x

/-- Upper-triangular back-substitution in `ExtFloat` arithmetic for format `fmt`. -/
noncomputable def extBackSub (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b : Fin k → ExtFloat) : Fin k → ExtFloat :=
  extBackSubIter fmt R b k

lemma extSum_zero (fmt : BinaryFormat) (x : Fin 0 → ExtFloat) :
    extSum fmt x = .finite 0 := by rfl

lemma extSum_one (fmt : BinaryFormat) (x : Fin 1 → ExtFloat) :
    extSum fmt x = x 0 := by rfl

lemma extSum_add_two (fmt : BinaryFormat) {m : ℕ} (x : Fin (m + 2) → ExtFloat) :
    extSum fmt x = extAdd fmt (extSum fmt (Fin.init x)) (x (Fin.last _)) := by rfl

lemma extDot_eq (fmt : BinaryFormat) {m : ℕ} (x y : Fin m → ExtFloat) :
    extDot fmt x y = extSum fmt fun i ↦ extMul fmt (x i) (y i) := by rfl

lemma extMulVec_apply (fmt : BinaryFormat) {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ExtFloat) (v : Fin r → ExtFloat) (i : Fin m) :
    extMulVec fmt M v i = extDot fmt (M i) v := by rfl

lemma extBackSubStep_eq (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b x : Fin k → ExtFloat) (i : Fin k) :
    extBackSubStep fmt R b x i = extDiv fmt
      (extSub fmt (b i) (extSum fmt fun t : Fin (k - (i.1 + 1)) ↦
        extMul fmt (R i ⟨(i.1 + 1) + t.1, by omega⟩) (x ⟨(i.1 + 1) + t.1, by omega⟩)))
      (R i i) := by rfl

lemma extBackSubIter_zero (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b : Fin k → ExtFloat) :
    extBackSubIter fmt R b 0 = fun _ ↦ .finite 0 := by rfl

lemma extBackSubIter_succ (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b : Fin k → ExtFloat) (m : ℕ) :
    extBackSubIter fmt R b (m + 1) =
      let x := extBackSubIter fmt R b m
      if h : m < k then
        Function.update x ⟨k - 1 - m, by omega⟩
          (extBackSubStep fmt R b x ⟨k - 1 - m, by omega⟩)
      else x := by rfl

lemma extBackSub_eq (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ExtFloat) (b : Fin k → ExtFloat) :
    extBackSub fmt R b = extBackSubIter fmt R b k := by rfl

private lemma extSum_extNeg (fmt : BinaryFormat) : ∀ {m : ℕ} (x : Fin m → ExtFloat),
    extSum fmt (fun i ↦ (x i).extNeg) = (extSum fmt x).extNeg
  | 0, _ => by simp [extSum]
  | 1, _ => by simp [extSum]
  | m + 2, x => by
    change extAdd fmt (extSum fmt (Fin.init fun i ↦ (x i).extNeg))
        (x (Fin.last (m + 1))).extNeg =
      (extAdd fmt (extSum fmt (Fin.init x)) (x (Fin.last (m + 1)))).extNeg
    rw [show Fin.init (fun i : Fin (m + 2) ↦ (x i).extNeg) =
        fun i ↦ (Fin.init x i).extNeg from rfl,
      extSum_extNeg fmt (Fin.init x), extAdd_extNeg]

lemma extSum_signAct (fmt : BinaryFormat) {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ}
    (x : Fin m → ExtFloat) :
    extSum fmt (fun i ↦ extSignAct s (x i)) = extSignAct s (extSum fmt x) := by
  rcases hs with rfl | rfl
  · simp
  · simp [extSum_extNeg]

/-- Exact `ExtFloat` sign pull-out on the left of `extDot`. -/
theorem extDot_signAct_left (fmt : BinaryFormat) {m : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x y : Fin m → ExtFloat) :
    extDot fmt (fun i ↦ extSignAct s (x i)) y = extSignAct s (extDot fmt x y) := by
  rcases hs with rfl | rfl
  · simp
  · unfold extDot
    simp only [extSignAct_neg_one, extMul_extNeg_left]
    exact extSum_extNeg fmt _

/-- Exact `ExtFloat` paired sign-cancellation in `extDot` (including `±∞`, subnormals, `NaN`). -/
theorem extDot_signAct_cancel (fmt : BinaryFormat) {m : ℕ} {s : Fin m → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x y : Fin m → ExtFloat) :
    extDot fmt (fun i ↦ extSignAct (s i) (x i)) (fun i ↦ extSignAct (s i) (y i)) =
      extDot fmt x y := by
  unfold extDot; congr 1; ext i
  rcases hs i with h | h <;> simp [h, extMul_extNeg_extNeg]

/-- Exact `ExtFloat` sign-diagonal scaling on the left of `extMulVec`. -/
theorem extMulVec_sign_diag_left (fmt : BinaryFormat) {m r : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsSignDiag S) (M : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin r → ℝ) :
    extMulVec fmt ((S * M).map ExtFloat.finite) (ExtFloat.finite ∘ v) =
      fun i ↦ extSignAct (if S i i = 1 then 1 else -1)
        (extMulVec fmt (M.map ExtFloat.finite) (ExtFloat.finite ∘ v) i) := by
  obtain ⟨s, hs, rfl⟩ := hS; ext i
  have hs_diag : (if Matrix.diagonal s i i = 1 then (1 : ℝ) else -1) = s i := by
    rcases hs i with h | h <;> simp [h]; norm_num
  rw [hs_diag]
  have hrow : (fun j ↦ ((Matrix.diagonal s * M).map ExtFloat.finite) i j) =
      fun j ↦ extSignAct (s i) ((M.map ExtFloat.finite) i j) := by
    ext j; simp [Matrix.diagonal_mul, extSignAct_finite (hs i)]
  change extDot fmt (fun j ↦ ((Matrix.diagonal s * M).map ExtFloat.finite) i j) _ = _
  rw [hrow]; exact extDot_signAct_left fmt (hs i) _ _

/-- Exact `ExtFloat` sign-flip invariance of back-substitution in IEEE-754 format `fmt`
(handling overflow to `±∞`, subnormal underflow/flush-to-zero, and `NaN`). -/
theorem extBackSub_sign_invariant (fmt : BinaryFormat) {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S) (R : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i, R i i ≠ 0) (b : Fin k → ExtFloat) :
    extBackSub fmt ((S * R).map ExtFloat.finite)
        (fun i ↦ extSignAct (if S i i = 1 then 1 else -1) (b i)) =
      extBackSub fmt (R.map ExtFloat.finite) b := by
  obtain ⟨s, hs, rfl⟩ := hS
  have hs_diag : ∀ i, (if Matrix.diagonal s i i = 1 then (1 : ℝ) else -1) = s i := fun i ↦ by
    rcases hs i with h | h <;> simp [h]; norm_num
  simp_rw [hs_diag]
  suffices h : ∀ m,
      extBackSubIter fmt ((Matrix.diagonal s * R).map ExtFloat.finite)
        (fun i ↦ extSignAct (s i) (b i)) m =
      extBackSubIter fmt (R.map ExtFloat.finite) b m by
    exact h k
  intro m; induction m with
  | zero => rfl
  | succ r ih =>
    dsimp only [extBackSubIter]; rw [ih]; split_ifs with hr
    · congr 1
      let idx : Fin k := ⟨k - 1 - r, by omega⟩
      let x := extBackSubIter fmt (R.map ExtFloat.finite) b r
      have hsub : (extSub fmt (extSignAct (s idx) (b idx))
            (extSum fmt fun t : Fin (k - (idx.1 + 1)) ↦
              extMul fmt (((Matrix.diagonal s * R).map ExtFloat.finite) idx
                ⟨(idx.1 + 1) + t.1, by omega⟩) (x ⟨(idx.1 + 1) + t.1, by omega⟩))) =
          extSignAct (s idx) (extSub fmt (b idx) (extSum fmt fun t : Fin (k - (idx.1 + 1)) ↦
            extMul fmt ((R.map ExtFloat.finite) idx ⟨(idx.1 + 1) + t.1, by omega⟩)
              (x ⟨(idx.1 + 1) + t.1, by omega⟩))) := by
        have hfn : (fun t : Fin (k - (idx.1 + 1)) ↦
              extMul fmt (((Matrix.diagonal s * R).map ExtFloat.finite) idx
                ⟨(idx.1 + 1) + t.1, by omega⟩) (x ⟨(idx.1 + 1) + t.1, by omega⟩)) =
            fun t : Fin (k - (idx.1 + 1)) ↦
              extSignAct (s idx) (extMul fmt ((R.map ExtFloat.finite) idx
                ⟨(idx.1 + 1) + t.1, by omega⟩) (x ⟨(idx.1 + 1) + t.1, by omega⟩)) := by
          ext t; rcases hs idx with h | h
          · simp [h, Matrix.diagonal_mul]
          · simp only [Matrix.map_apply, Matrix.diagonal_mul, h, neg_one_mul, extSignAct_neg_one]
            rw [← ExtFloat.extNeg_finite]
            exact extMul_extNeg_left fmt (ExtFloat.finite _) _
        rw [hfn, extSum_signAct fmt (hs idx)]
        rcases hs idx with h | h <;> simp [h, extSub_extNeg]
      dsimp only [extBackSubStep]
      rw [hsub]; simp only [Matrix.map_apply, Matrix.diagonal_mul]
      change extDiv fmt _ (ExtFloat.finite (s idx * R idx idx)) = _
      rcases hs idx with h | h
      · simp [h]; rfl
      · simp only [h, extSignAct_neg_one, neg_one_mul]
        rw [← ExtFloat.extNeg_finite]
        have hne : ExtFloat.finite (R idx idx) ≠ .finite 0 := by simp [hdiag idx]
        exact extDiv_extNeg_extNeg fmt hne
    · rfl

/-- Exact `ExtFloat` sign-flip transformation of `d₁ = J₁ᵀ *ᵥ nStar` in IEEE-754 format `fmt`. -/
theorem extGiVecD1_sign_flip (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S)
    (nStar : Fin n → ℝ) :
    extMulVec fmt ((splitJ1 hkn J * S)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar) =
      fun i ↦ extSignAct (if S i i = 1 then 1 else -1)
        (extMulVec fmt ((splitJ1 hkn J)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar) i) := by
  rw [Matrix.transpose_mul, hS.isSymm.eq]
  exact extMulVec_sign_diag_left fmt hS (splitJ1 hkn J)ᵀ nStar

/-- Exact `ExtFloat` sign-flip invariance of `z = J₂ *ᵥ (J₂ᵀ *ᵥ nStar)` in IEEE-754 format `fmt`
(covering overflow to `±∞`, subnormal underflow/flush-to-zero, and `NaN`). -/
theorem extGiVecZ_sign_flip (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hV : IsSignDiag V) (nStar : Fin n → ℝ) :
    extMulVec fmt ((splitJ2 hkn J * V).map ExtFloat.finite)
        (extMulVec fmt ((splitJ2 hkn J * V)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar)) =
      extMulVec fmt ((splitJ2 hkn J).map ExtFloat.finite)
        (extMulVec fmt ((splitJ2 hkn J)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar)) := by
  have hV' := hV; obtain ⟨v, hv, rfl⟩ := hV
  have hd2 : extMulVec fmt ((splitJ2 hkn J * Matrix.diagonal v)ᵀ.map ExtFloat.finite)
        (ExtFloat.finite ∘ nStar) =
      fun j ↦ extSignAct (v j)
        (extMulVec fmt ((splitJ2 hkn J)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar) j) := by
    rw [Matrix.transpose_mul, hV'.isSymm.eq]
    have hmul := extMulVec_sign_diag_left fmt hV' (splitJ2 hkn J)ᵀ nStar
    ext j; rw [hmul]
    rcases hv j with h | h
    · simp [h]
    · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [hd2]; ext i
  have hrow : (fun j ↦ ((splitJ2 hkn J * Matrix.diagonal v).map ExtFloat.finite) i j) =
      fun j ↦ extSignAct (v j) (((splitJ2 hkn J).map ExtFloat.finite) i j) := by
    ext j; simp [Matrix.mul_diagonal, extSignAct_finite (hv j), mul_comm]
  change extDot fmt (fun j ↦ ((splitJ2 hkn J * Matrix.diagonal v).map ExtFloat.finite) i j) _ = _
  rw [hrow]; exact extDot_signAct_cancel fmt hv _ _

/-- Exact `ExtFloat` sign-flip invariance of `r` under `(J₁, R) ↦ (J₁ * S, S * R)` in IEEE-754
format `fmt` (e.g. `binary64Format`), covering overflow, subnormal underflow, and `NaN`. -/
theorem extGiVecR_sign_flip (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i, R i i ≠ 0) {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S)
    (nStar : Fin n → ℝ) :
    extBackSub fmt ((S * R).map ExtFloat.finite)
        (extMulVec fmt ((splitJ1 hkn J * S)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar)) =
      extBackSub fmt (R.map ExtFloat.finite)
        (extMulVec fmt ((splitJ1 hkn J)ᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar)) := by
  rw [extGiVecD1_sign_flip fmt hkn J hS nStar]
  exact extBackSub_sign_invariant fmt hS R hdiag _
end ExtIEEE

end IEEESignFlip

end Papers.arxiv_2608_30933
