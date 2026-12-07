module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.PairingsAndTransforms
public import Papers.arxiv_2607_00231.RecurrenceDefs

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Existence, Uniqueness, Bi-Orthogonality, and Tail Identities

Degree bounds, monicity, algebraic and unit-circle bi-orthogonality, uniqueness, norm-product
identities for `polyP`, `polyQ`, `polyR`, and `polyS`, zero-evaluation and derivative identities
at $z = 0$, the determinant of `matrixB`, Fourier evaluations of `gCoeff` and `hCoeff`, and
lower-triangular / LDU basis factorizations, following Gharakhloo and Witte (`arXiv:2607.00231v1`).
All results in this module are proved under standard Lean axioms.

## Main declarations

* `unnormPolyP_natDegree_le`, `unnormPolyP_coeff_self`, `polyP_monic`, `polyP_natDegree`, and
  analogues for `Q`, `R`, `S`: degree bounds, leading coefficients, and monicity.
* `slantedPairingPQ_unnormPolyP_X_pow`, `slantedPairingPQ_polyP_X_pow`,
  `slantedPairingPQ_X_pow_unnormPolyQ`, `slantedPairingPQ_X_pow_polyQ`,
  `slantedPairingPQ_polyP_polyQ`, `eq_polyP_of_orth`, `eq_polyQ_of_orth`, `detD_eq_prod_normH`,
  and `RS` / circle-integral analogues: Theorems 1 and
  2.
* `unnormPolyQ_eval_zero`, `polyQ_eval_zero`, `unnormPolyQ_derivative_eval_zero`,
  `circDetD_eq_mul_polyQ_derivative_zero`, `unnormPolyS_eval_zero`, `polyS_eval_zero`,
  `unnormPolyS_derivative_eval_zero`, `polyS_derivative_eval_zero`, `polyS_two_mul_eval_zero`,
  `polyS_two_mul_sub_one_eval_zero`, `polyS_two_mul_derivative_eval_zero`,
  `polyS_two_mul_sub_one_derivative_eval_zero`, `matrixB_det_eq_genericWeightDet`,
  `slantedPairingPQ_unnormPolyP_one_shift_two`, `slantedPairingPQ_unnormPolyP_one_shift_four`,
  `gCoeff_eq_circleFourierCoeff`, `hCoeff_eq_circleFourierCoeff`.
* `coeffMatP`, `coeffMatQ`, `coeff_polyP_lower_triangular`,
  `coeffMatQ_mul_momentMatD_mul_coeffMatP_transpose`, `momentMatD_eq_ldu`,
  `exists_sum_polyP_eq`, `exists_sum_polyQ_eq`.

## Source correspondence

* Section 1 Eqs. (6)--(19), Eq. (36),
  Eq. (38); Section 4 Eq. (157); Section 6 Eq. (193),
  Eq. (194); Section 8.
-/

public section

namespace Papers.arxiv_2607_00231

open Polynomial Matrix

/-! ### Linear Functionals and Bordered Determinant Helpers -/

section LinearDeterminants

private lemma linearMap_unnormPolyP {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ)
    (L : Polynomial R →ₗ[R] R) :
    L (unnormPolyP w r n) = (Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else L (Polynomial.X ^ (k : ℕ))).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else L (Polynomial.X ^ (k : ℕ))
  rw [unnormPolyP_def, Matrix.det_succ_row (unnormMatP w r n) (Fin.last n),
    Matrix.det_succ_row M (Fin.last n), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdet : ((unnormMatP w r n).submatrix (Fin.last n).succAbove k.succAbove).det =
      Polynomial.C (M.submatrix (Fin.last n).succAbove k.succAbove).det := by
    rw [RingHom.map_det]; congr 1; ext i j; simp [M, RingHom.mapMatrix_apply]
  rw [show unnormMatP w r n (Fin.last n) k = Polynomial.X ^ (k : ℕ) by simp,
    show M (Fin.last n) k = L (Polynomial.X ^ (k : ℕ)) by simp [M], hdet, Fin.val_last,
    show (-1 : Polynomial R) ^ (n + (k : ℕ)) * Polynomial.X ^ (k : ℕ) *
      Polynomial.C (M.submatrix (Fin.last n).succAbove k.succAbove).det =
      ((-1 : R) ^ (n + (k : ℕ)) * (M.submatrix (Fin.last n).succAbove k.succAbove).det) •
        Polynomial.X ^ (k : ℕ) by
      rw [Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]; ring,
    L.map_smul, smul_eq_mul]; ring

private lemma linearMap_unnormPolyQ {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ)
    (L : Polynomial R →ₗ[R] R) :
    L (unnormPolyQ w r n) = (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else L (Polynomial.X ^ (j : ℕ))).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else L (Polynomial.X ^ (j : ℕ))
  rw [unnormPolyQ_def, Matrix.det_succ_column (unnormMatQ w r n) (Fin.last n),
    Matrix.det_succ_column M (Fin.last n), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdet : ((unnormMatQ w r n).submatrix j.succAbove (Fin.last n).succAbove).det =
      Polynomial.C (M.submatrix j.succAbove (Fin.last n).succAbove).det := by
    rw [RingHom.map_det]; congr 1; ext i k; simp [M, RingHom.mapMatrix_apply]
  rw [show unnormMatQ w r n j (Fin.last n) = Polynomial.X ^ (j : ℕ) by simp,
    show M j (Fin.last n) = L (Polynomial.X ^ (j : ℕ)) by simp [M], hdet, Fin.val_last,
    show (-1 : Polynomial R) ^ ((j : ℕ) + n) * Polynomial.X ^ (j : ℕ) *
      Polynomial.C (M.submatrix j.succAbove (Fin.last n).succAbove).det =
      ((-1 : R) ^ ((j : ℕ) + n) * (M.submatrix j.succAbove (Fin.last n).succAbove).det) •
        Polynomial.X ^ (j : ℕ) by
      rw [Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]; ring,
    L.map_smul, smul_eq_mul]; ring

private lemma det_lastRow_single {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hlast : ∀ k : Fin (n + 1), M (Fin.last n) k = if (k : ℕ) = n then 1 else 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : R) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hlast (Fin.last n), Fin.val_last, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      hsign, one_mul, one_mul, Fin.succAbove_last]
  · intro k _ hk; simp [hlast k, show (k : ℕ) ≠ n from fun h ↦ hk (Fin.ext (by simp [h]))]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma det_lastCol_single_entry {R : Type*} [CommRing R] {n : ℕ}
    (A : Fin (n + 1) → ℕ → R) (i₀ : Fin (n + 1)) :
    (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then A j k else if (i₀ : ℕ) = (j : ℕ) then 1 else 0).det =
      (-1 : R) ^ ((i₀ : ℕ) + n) * (Matrix.of fun j k : Fin n ↦ A (i₀.succAbove j) k).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then A j k else if (i₀ : ℕ) = (j : ℕ) then 1 else 0
  rw [Matrix.det_succ_column M (Fin.last n), Finset.sum_eq_single i₀]
  · have hsub : M.submatrix i₀.succAbove (Fin.last n).succAbove =
        Matrix.of fun j k : Fin n ↦ A (i₀.succAbove j) k := by ext j k; simp [M, k.isLt]
    rw [show M i₀ (Fin.last n) = 1 by simp [M], hsub, Fin.val_last, mul_one]
  · intro j _ hj; simp [M, show (i₀ : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma det_move_last_row_to_zero {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h0 : ∀ k : Fin (n + 1), N 0 k = M (Fin.last n) k)
    (hsucc : ∀ (j : Fin n) (k : Fin (n + 1)), N j.succ k = M j.castSucc k) :
    M.det = (-1 : R) ^ n * N.det := by
  rw [Matrix.det_succ_row M (Fin.last n), Matrix.det_succ_row_zero N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : M.submatrix (Fin.last n).succAbove k.succAbove =
      N.submatrix Fin.succ k.succAbove := by ext i j; simp [Fin.succAbove_last, hsucc]
  rw [h0 k, hsub, Fin.val_last, pow_add]; ring

private lemma slantedPairingPQ_linearMap_left {R : Type*} [CommRing R]
    (w : ℤ → R) (r : ℤ) (g : Polynomial R) :
    ∃ L : Polynomial R →ₗ[R] R, ∀ f, L f = slantedPairingPQ w r f g :=
  ⟨⟨⟨fun f ↦ slantedPairingPQ w r f g, fun f₁ f₂ ↦ slantedPairingPQ_add_left w r f₁ f₂ g⟩,
    fun c f ↦ slantedPairingPQ_smul_left w r c f g⟩, fun _ ↦ rfl⟩

private lemma slantedPairingPQ_linearMap_right {R : Type*} [CommRing R]
    (w : ℤ → R) (r : ℤ) (f : Polynomial R) :
    ∃ L : Polynomial R →ₗ[R] R, ∀ g, L g = slantedPairingPQ w r f g :=
  ⟨⟨⟨fun g ↦ slantedPairingPQ w r f g, fun g₁ g₂ ↦ slantedPairingPQ_add_right w r f g₁ g₂⟩,
    fun c g ↦ slantedPairingPQ_smul_right w r c f g⟩, fun _ ↦ rfl⟩

end LinearDeterminants

/-! ### Degree Bounds, Leading Coefficients, and Monicity -/

section DegreeAndMonic

section CommRingDegree

variable {R : Type*} [CommRing R]

private lemma coeff_unnormPolyP_eq_det (w : ℤ → R) (r : ℤ) (n m : ℕ) :
    (unnormPolyP w r n).coeff m = (Matrix.of fun j k : Fin (n + 1) ↦
      if (j : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if m = (k : ℕ) then 1 else 0).det := by
  simpa [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] using
    linearMap_unnormPolyP w r n (Polynomial.lcoeff R m)

/-- The degree-$n$ coefficient of `unnormPolyP w r n` is `detD w r n`. -/
theorem unnormPolyP_coeff_self (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyP w r n).coeff n = detD w r n := by
  rw [coeff_unnormPolyP_eq_det, det_lastRow_single _ (fun k ↦ by simp [eq_comm]), detD_def]
  congr 1; ext j k; simp [j.isLt]

/-- Upper bound `(unnormPolyP w r n).natDegree ≤ n`. -/
theorem unnormPolyP_natDegree_le (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyP w r n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [coeff_unnormPolyP_eq_det]
    exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) fun k ↦ by simp [show m ≠ (k : ℕ) by omega]

private lemma coeff_unnormPolyQ_eq_det (w : ℤ → R) (r : ℤ) (n m : ℕ) :
    (unnormPolyQ w r n).coeff m = (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r)
      else if m = (j : ℕ) then 1 else 0).det := by
  simpa [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] using
    linearMap_unnormPolyQ w r n (Polynomial.lcoeff R m)

/-- The degree-$n$ coefficient of `unnormPolyQ w r n` is `detD w r n`. -/
theorem unnormPolyQ_coeff_self (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyQ w r n).coeff n = detD w r n := by
  rw [coeff_unnormPolyQ_eq_det, ← Matrix.det_transpose,
    det_lastRow_single _ (fun j ↦ by simp [eq_comm]), ← Matrix.det_transpose, detD_def]
  congr 1; ext j k
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, momentMatD_apply,
    Fin.val_castSucc, k.isLt, ↓reduceIte]

/-- Upper bound `(unnormPolyQ w r n).natDegree ≤ n`. -/
theorem unnormPolyQ_natDegree_le (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyQ w r n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [coeff_unnormPolyQ_eq_det]
    exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun j ↦
      by simp [show m ≠ (j : ℕ) by omega]

/-- The degree-$n$ coefficient of `unnormPolyR w s n` is `detE w s n`. -/
theorem unnormPolyR_coeff_self (w : ℤ → R) (s : ℤ) (n : ℕ) :
    (unnormPolyR w s n).coeff n = detE w s n := by
  rw [unnormPolyR_eq_unnormPolyQ_neg, detE_eq_detD_neg, unnormPolyQ_coeff_self]

/-- Upper bound `(unnormPolyR w s n).natDegree ≤ n`. -/
theorem unnormPolyR_natDegree_le (w : ℤ → R) (s : ℤ) (n : ℕ) :
    (unnormPolyR w s n).natDegree ≤ n :=
  unnormPolyR_eq_unnormPolyQ_neg w s n ▸ unnormPolyQ_natDegree_le _ _ _

/-- The degree-$n$ coefficient of `unnormPolyS w s n` is `detE w s n`. -/
theorem unnormPolyS_coeff_self (w : ℤ → R) (s : ℤ) (n : ℕ) :
    (unnormPolyS w s n).coeff n = detE w s n := by
  rw [unnormPolyS_eq_unnormPolyP_neg, detE_eq_detD_neg, unnormPolyP_coeff_self]

/-- Upper bound `(unnormPolyS w s n).natDegree ≤ n`. -/
theorem unnormPolyS_natDegree_le (w : ℤ → R) (s : ℤ) (n : ℕ) :
    (unnormPolyS w s n).natDegree ≤ n :=
  unnormPolyS_eq_unnormPolyP_neg w s n ▸ unnormPolyP_natDegree_le _ _ _

end CommRingDegree

section FieldDegree

variable {K : Type*} [Field K]

/-- Upper bound `(polyP w r n).natDegree ≤ n`. -/
theorem polyP_natDegree_le (w : ℤ → K) (r : ℤ) (n : ℕ) : (polyP w r n).natDegree ≤ n :=
  (polyP_def w r n ▸ Polynomial.natDegree_smul_le _ _).trans (unnormPolyP_natDegree_le w r n)

/-- Leading degree-$n$ coefficient of `polyP w r n` is `1` when `detD w r n ≠ 0`. -/
theorem polyP_coeff_self {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) :
    (polyP w r n).coeff n = 1 := by
  rw [polyP_def, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, unnormPolyP_coeff_self,
    inv_mul_cancel₀ hD]

/-- Monicity of `polyP w r n` when `detD w r n ≠ 0`. -/
theorem polyP_monic {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) : (polyP w r n).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one n (polyP_natDegree_le _ _ _)
    (polyP_coeff_self hD)

/-- Exact degree `(polyP w r n).natDegree = n` when `detD w r n ≠ 0`. -/
theorem polyP_natDegree {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) :
    (polyP w r n).natDegree = n :=
  le_antisymm (polyP_natDegree_le _ _ _)
    (Polynomial.le_natDegree_of_ne_zero (by rw [polyP_coeff_self hD]; exact one_ne_zero))

/-- Upper bound `(polyQ w r n).natDegree ≤ n`. -/
theorem polyQ_natDegree_le (w : ℤ → K) (r : ℤ) (n : ℕ) : (polyQ w r n).natDegree ≤ n :=
  (polyQ_def w r n ▸ Polynomial.natDegree_smul_le _ _).trans (unnormPolyQ_natDegree_le w r n)

/-- Leading degree-$n$ coefficient of `polyQ w r n` is `1` when `detD w r n ≠ 0`. -/
theorem polyQ_coeff_self {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) :
    (polyQ w r n).coeff n = 1 := by
  rw [polyQ_def, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, unnormPolyQ_coeff_self,
    inv_mul_cancel₀ hD]

/-- Monicity of `polyQ w r n` when `detD w r n ≠ 0`. -/
theorem polyQ_monic {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) : (polyQ w r n).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one n (polyQ_natDegree_le _ _ _)
    (polyQ_coeff_self hD)

/-- Exact degree `(polyQ w r n).natDegree = n` when `detD w r n ≠ 0`. -/
theorem polyQ_natDegree {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) :
    (polyQ w r n).natDegree = n :=
  le_antisymm (polyQ_natDegree_le _ _ _)
    (Polynomial.le_natDegree_of_ne_zero (by rw [polyQ_coeff_self hD]; exact one_ne_zero))

/-- Upper bound `(polyR w s n).natDegree ≤ n`. -/
theorem polyR_natDegree_le (w : ℤ → K) (s : ℤ) (n : ℕ) : (polyR w s n).natDegree ≤ n :=
  polyR_eq_polyQ_neg w s n ▸ polyQ_natDegree_le _ _ _

/-- Leading degree-$n$ coefficient of `polyR w s n` is `1` when `detE w s n ≠ 0`. -/
theorem polyR_coeff_self {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) :
    (polyR w s n).coeff n = 1 :=
  polyR_eq_polyQ_neg w s n ▸ polyQ_coeff_self (detE_eq_detD_neg w s n ▸ hE)

/-- Monicity of `polyR w s n` when `detE w s n ≠ 0`. -/
theorem polyR_monic {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) : (polyR w s n).Monic :=
  polyR_eq_polyQ_neg w s n ▸ polyQ_monic (detE_eq_detD_neg w s n ▸ hE)

/-- Exact degree `(polyR w s n).natDegree = n` when `detE w s n ≠ 0`. -/
theorem polyR_natDegree {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) :
    (polyR w s n).natDegree = n :=
  polyR_eq_polyQ_neg w s n ▸ polyQ_natDegree (detE_eq_detD_neg w s n ▸ hE)

/-- Upper bound `(polyS w s n).natDegree ≤ n`. -/
theorem polyS_natDegree_le (w : ℤ → K) (s : ℤ) (n : ℕ) : (polyS w s n).natDegree ≤ n :=
  polyS_eq_polyP_neg w s n ▸ polyP_natDegree_le _ _ _

/-- Leading degree-$n$ coefficient of `polyS w s n` is `1` when `detE w s n ≠ 0`. -/
theorem polyS_coeff_self {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) :
    (polyS w s n).coeff n = 1 :=
  polyS_eq_polyP_neg w s n ▸ polyP_coeff_self (detE_eq_detD_neg w s n ▸ hE)

/-- Monicity of `polyS w s n` when `detE w s n ≠ 0`. -/
theorem polyS_monic {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) : (polyS w s n).Monic :=
  polyS_eq_polyP_neg w s n ▸ polyP_monic (detE_eq_detD_neg w s n ▸ hE)

/-- Exact degree `(polyS w s n).natDegree = n` when `detE w s n ≠ 0`. -/
theorem polyS_natDegree {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) :
    (polyS w s n).natDegree = n :=
  polyS_eq_polyP_neg w s n ▸ polyP_natDegree (detE_eq_detD_neg w s n ▸ hE)

end FieldDegree

end DegreeAndMonic

/-! ### Orthogonality, Uniqueness, and Norm Products -/

section Orthogonality

private lemma slantedPairingPQ_sum_left {R ι : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (s : Finset ι) (f : ι → Polynomial R) (g : Polynomial R) :
    slantedPairingPQ w r (∑ i ∈ s, f i) g = ∑ i ∈ s, slantedPairingPQ w r (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, slantedPairingPQ_add_left, ih]

private lemma slantedPairingPQ_sum_right {R ι : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (s : Finset ι) (f : Polynomial R) (g : ι → Polynomial R) :
    slantedPairingPQ w r f (∑ i ∈ s, g i) = ∑ i ∈ s, slantedPairingPQ w r f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, slantedPairingPQ_add_right, ih]

private lemma poly_eq_sum_fin {K : Type*} [Field K] {d : Polynomial K} {n : ℕ}
    (hd : ∀ k ≥ n, d.coeff k = 0) : d = ∑ k : Fin n, d.coeff k • Polynomial.X ^ (k : ℕ) := by
  ext m; conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk; simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
        show m ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [hd m (Nat.le_of_not_lt hm), Finset.sum_eq_zero]
    intro k _; simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
      show m ≠ (k : ℕ) from fun h ↦ hm (h ▸ k.isLt)]

private lemma poly_sub_eq_sum_fin {K : Type*} [Field K] {f P : Polynomial K} {n : ℕ}
    (hfmon : f.Monic) (hfdeg : f.natDegree = n) (hPdeg : P.natDegree ≤ n)
    (hPlead : P.coeff n = 1) :
    f - P = ∑ k : Fin n, (f - P).coeff k • Polynomial.X ^ (k : ℕ) := by
  refine poly_eq_sum_fin fun k hk ↦ ?_
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [show f.coeff n = 1 from hfdeg ▸ hfmon.leadingCoeff, hPlead, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hfdeg.symm ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hgt), sub_zero]

section PQOrthogonality

/-- Algebraic monomial orthogonality of `unnormPolyP w r n` for `m ≤ n`. -/
theorem slantedPairingPQ_unnormPolyP_X_pow {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    {n m : ℕ} (hm : m ≤ n) :
    slantedPairingPQ w r (unnormPolyP w r n) (Polynomial.X ^ m) =
      if m = n then detD w r (n + 1) else 0 := by
  obtain ⟨L, hL⟩ := slantedPairingPQ_linearMap_left w r (Polynomial.X ^ m)
  rw [← hL, linearMap_unnormPolyP]; simp only [hL, slantedPairingPQ_X_pow]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, detD_def]; congr 1; ext j k
    by_cases hj : (j : ℕ) < m <;> simp [hj, show ¬(j : ℕ) < m → (j : ℕ) = m by omega]
  · simp only [hmn, ↓reduceIte]
    exact Matrix.det_zero_of_row_eq (i := ⟨m, by omega⟩) (j := Fin.last n)
      (Fin.ne_of_val_ne (by simp; omega)) (funext fun k ↦ by simp [lt_of_le_of_ne hm hmn])

/-- Algebraic monomial orthogonality of `polyP w r n` for `m ≤ n` when `detD w r n ≠ 0`. -/
theorem slantedPairingPQ_polyP_X_pow {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    slantedPairingPQ w r (polyP w r n) (Polynomial.X ^ m) =
      if m = n then normH w r n else 0 := by
  rw [polyP_def, slantedPairingPQ_smul_left, slantedPairingPQ_unnormPolyP_X_pow w r hm]
  split_ifs
  · rw [normH_def]; field_simp [hD]
  · rw [mul_zero]

/-- Algebraic monomial orthogonality of `unnormPolyQ w r n` for `m ≤ n`. -/
theorem slantedPairingPQ_X_pow_unnormPolyQ {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    {n m : ℕ} (hm : m ≤ n) :
    slantedPairingPQ w r (Polynomial.X ^ m) (unnormPolyQ w r n) =
      if m = n then detD w r (n + 1) else 0 := by
  obtain ⟨L, hL⟩ := slantedPairingPQ_linearMap_right w r (Polynomial.X ^ m)
  rw [← hL, linearMap_unnormPolyQ]; simp only [hL, slantedPairingPQ_X_pow]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, detD_def]; congr 1; ext j k
    by_cases hk : (k : ℕ) < m <;> simp [hk, show ¬(k : ℕ) < m → (k : ℕ) = m by omega]
  · simp only [hmn, ↓reduceIte]; rw [← Matrix.det_transpose]
    exact Matrix.det_zero_of_row_eq (i := ⟨m, by omega⟩) (j := Fin.last n)
      (Fin.ne_of_val_ne (by simp; omega)) (funext fun j ↦ by simp [lt_of_le_of_ne hm hmn])

/-- Algebraic monomial orthogonality of `polyQ w r n` for `m ≤ n` when `detD w r n ≠ 0`. -/
theorem slantedPairingPQ_X_pow_polyQ {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    slantedPairingPQ w r (Polynomial.X ^ m) (polyQ w r n) =
      if m = n then normH w r n else 0 := by
  rw [polyQ_def, slantedPairingPQ_smul_right, slantedPairingPQ_X_pow_unnormPolyQ w r hm]
  split_ifs
  · rw [normH_def]; field_simp [hD]
  · rw [mul_zero]

/-- Orthogonality of `polyP w r n` against polynomials of degree strictly less than `n`. -/
theorem slantedPairingPQ_polyP_of_natDegree_lt {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {g : Polynomial K} (hg : g.natDegree < n) :
    slantedPairingPQ w r (polyP w r n) g = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
  rw [slantedPairingPQ_sum_right]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right,
    slantedPairingPQ_polyP_X_pow hD (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]

/-- Orthogonality of `polyQ w r n` against polynomials of degree strictly less than `n`. -/
theorem slantedPairingPQ_of_natDegree_lt_polyQ {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {f : Polynomial K} (hf : f.natDegree < n) :
    slantedPairingPQ w r f (polyQ w r n) = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
  rw [slantedPairingPQ_sum_left]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_left,
    slantedPairingPQ_X_pow_polyQ hD (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]

/-- Algebraic bi-orthogonality of `polyP w r m` and `polyQ w r n`. -/
theorem slantedPairingPQ_polyP_polyQ {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {m n : ℕ}
    (hm : detD w r m ≠ 0) (hn : detD w r n ≠ 0) :
    slantedPairingPQ w r (polyP w r m) (polyQ w r n) = if m = n then normH w r n else 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
    exact slantedPairingPQ_of_natDegree_lt_polyQ hn ((polyP_natDegree_le w r m).trans_lt hlt)
  · simp only [↓reduceIte]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (polyQ w r m)
      ((polyQ_natDegree_le w r m).trans_lt (Nat.lt_succ_self m))]
    rw [slantedPairingPQ_sum_right, Finset.sum_eq_single m]
    · rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right,
        slantedPairingPQ_polyP_X_pow hm le_rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        polyQ_coeff_self hm, one_mul]
    · intro j hj hjm; rw [Finset.mem_range] at hj
      rw [← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right,
        slantedPairingPQ_polyP_X_pow hm (by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjm), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
    exact slantedPairingPQ_polyP_of_natDegree_lt hm ((polyQ_natDegree_le w r n).trans_lt hgt)

/-- Uniqueness of `polyP w r n` from monicity, degree `n`, and monomial orthogonality. -/
theorem eq_polyP_of_orth {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {f : Polynomial K} (hmon : f.Monic) (hdeg : f.natDegree = n)
    (horth : ∀ m < n, slantedPairingPQ w r f (Polynomial.X ^ m) = 0) : f = polyP w r n := by
  let d : Polynomial K := f - polyP w r n
  have hd_sum : d = ∑ k : Fin n, d.coeff k • Polynomial.X ^ (k : ℕ) :=
    poly_sub_eq_sum_fin hmon hdeg (polyP_natDegree_le w r n) (polyP_coeff_self hD)
  have hmul : (momentMatD w r n).mulVec (fun k : Fin n ↦ d.coeff k) = 0 := by
    ext m; have hm : (m : ℕ) < n := m.isLt
    have h0 : slantedPairingPQ w r d (Polynomial.X ^ (m : ℕ)) = 0 := by
      rw [show d = f - polyP w r n from rfl, sub_eq_add_neg, slantedPairingPQ_add_left,
        ← neg_one_smul K (polyP w r n), slantedPairingPQ_smul_left, horth m hm,
        slantedPairingPQ_polyP_X_pow hD hm.le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne), mul_zero, add_zero]
    rw [hd_sum, slantedPairingPQ_sum_left] at h0
    simpa [slantedPairingPQ_smul_left, slantedPairingPQ_X_pow, Matrix.mulVec, dotProduct,
      momentMatD_apply, mul_comm] using h0
  have hv := Matrix.mulVec_injective_of_det_ne_zero (by rwa [← detD_def])
    (hmul.trans (Matrix.mulVec_zero _).symm)
  exact sub_eq_zero.mp (show d = 0 by
    rw [hd_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp [congr_fun hv k])

/-- Uniqueness of `polyQ w r n` from monicity, degree `n`, and monomial orthogonality. -/
theorem eq_polyQ_of_orth {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r n ≠ 0) {g : Polynomial K} (hmon : g.Monic) (hdeg : g.natDegree = n)
    (horth : ∀ m < n, slantedPairingPQ w r (Polynomial.X ^ m) g = 0) : g = polyQ w r n := by
  let d : Polynomial K := g - polyQ w r n
  have hd_sum : d = ∑ j : Fin n, d.coeff j • Polynomial.X ^ (j : ℕ) :=
    poly_sub_eq_sum_fin hmon hdeg (polyQ_natDegree_le w r n) (polyQ_coeff_self hD)
  have hmul : (momentMatD w r n)ᵀ.mulVec (fun j : Fin n ↦ d.coeff j) = 0 := by
    ext m; have hm : (m : ℕ) < n := m.isLt
    have h0 : slantedPairingPQ w r (Polynomial.X ^ (m : ℕ)) d = 0 := by
      rw [show d = g - polyQ w r n from rfl, sub_eq_add_neg, slantedPairingPQ_add_right,
        ← neg_one_smul K (polyQ w r n), slantedPairingPQ_smul_right, horth m hm,
        slantedPairingPQ_X_pow_polyQ hD hm.le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne), mul_zero, add_zero]
    rw [hd_sum, slantedPairingPQ_sum_right] at h0
    simpa [slantedPairingPQ_smul_right, slantedPairingPQ_X_pow, Matrix.mulVec, dotProduct,
      momentMatD_apply, mul_comm] using h0
  have hv := Matrix.mulVec_injective_of_det_ne_zero
    (by rwa [Matrix.det_transpose, ← detD_def]) (hmul.trans (Matrix.mulVec_zero _).symm)
  exact sub_eq_zero.mp (show d = 0 by
    rw [hd_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp [congr_fun hv j])

/-- Product formula $D_n^{(r)} = \prod_{\ell=0}^{n-1} h_\ell^{(r)}$ when `detD w r l ≠ 0`. -/
theorem detD_eq_prod_normH {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : ∀ l < n, detD w r l ≠ 0) : detD w r n = ∏ l ∈ Finset.range n, normH w r l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih (fun l hl ↦ hD l (Nat.lt_succ_of_lt hl)), normH_def,
      mul_div_cancel₀ _ (hD n (Nat.lt_succ_self n))]

/-- Nonvanishing of `detD w r n` when `detD w r l ≠ 0` and `normH w r l ≠ 0` (`l < n`). -/
theorem detD_ne_zero_of_forall_normH_ne_zero {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : ∀ l < n, detD w r l ≠ 0) (hh : ∀ l < n, normH w r l ≠ 0) : detD w r n ≠ 0 :=
  (detD_eq_prod_normH hD).symm ▸
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hh l (Finset.mem_range.mp hl)

/-- Unit-circle integral monomial orthogonality of `polyP (circleMoment w) r n`. -/
theorem circleSlantedPairingPQ_polyP_X_pow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : detD (circleMoment w) r n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    circleSlantedPairingPQ w r (polyP (circleMoment w) r n) (Polynomial.X ^ m) =
      if m = n then normH (circleMoment w) r n else 0 :=
  (circleSlantedPairingPQ_eq_slantedPairingPQ hw _ _ _).trans (slantedPairingPQ_polyP_X_pow hD hm)

/-- Unit-circle integral monomial orthogonality of `polyQ (circleMoment w) r n`. -/
theorem circleSlantedPairingPQ_X_pow_polyQ {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {n : ℕ} (hD : detD (circleMoment w) r n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    circleSlantedPairingPQ w r (Polynomial.X ^ m) (polyQ (circleMoment w) r n) =
      if m = n then normH (circleMoment w) r n else 0 :=
  (circleSlantedPairingPQ_eq_slantedPairingPQ hw _ _ _).trans (slantedPairingPQ_X_pow_polyQ hD hm)

/-- Unit-circle integral bi-orthogonality of `polyP` and `polyQ`. -/
theorem circleSlantedPairingPQ_polyP_polyQ {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {r : ℤ} {m n : ℕ} (hm : detD (circleMoment w) r m ≠ 0)
    (hn : detD (circleMoment w) r n ≠ 0) :
    circleSlantedPairingPQ w r (polyP (circleMoment w) r m) (polyQ (circleMoment w) r n) =
      if m = n then normH (circleMoment w) r n else 0 :=
  (circleSlantedPairingPQ_eq_slantedPairingPQ hw _ _ _).trans (slantedPairingPQ_polyP_polyQ hm hn)

end PQOrthogonality

section RSOrthogonality

/-- Algebraic monomial orthogonality of `unnormPolyR w s n` for `m ≤ n`. -/
theorem slantedPairingRS_unnormPolyR_X_pow {R : Type*} [CommRing R] (w : ℤ → R) (s : ℤ)
    {n m : ℕ} (hm : m ≤ n) :
    slantedPairingRS w s (unnormPolyR w s n) (Polynomial.X ^ m) =
      if m = n then detE w s (n + 1) else 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, unnormPolyR_eq_unnormPolyQ_neg, detE_eq_detD_neg]
  exact slantedPairingPQ_X_pow_unnormPolyQ _ _ hm

/-- Algebraic monomial orthogonality of `polyR w s n` for `m ≤ n` when `detE w s n ≠ 0`. -/
theorem slantedPairingRS_polyR_X_pow {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : detE w s n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    slantedPairingRS w s (polyR w s n) (Polynomial.X ^ m) = if m = n then normG w s n else 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, polyR_eq_polyQ_neg, normG_eq_normH_neg]
  exact slantedPairingPQ_X_pow_polyQ (detE_eq_detD_neg w s n ▸ hE) hm

/-- Algebraic monomial orthogonality of `unnormPolyS w s n` for `m ≤ n`. -/
theorem slantedPairingRS_X_pow_unnormPolyS {R : Type*} [CommRing R] (w : ℤ → R) (s : ℤ)
    {n m : ℕ} (hm : m ≤ n) :
    slantedPairingRS w s (Polynomial.X ^ m) (unnormPolyS w s n) =
      if m = n then detE w s (n + 1) else 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, unnormPolyS_eq_unnormPolyP_neg, detE_eq_detD_neg]
  exact slantedPairingPQ_unnormPolyP_X_pow _ _ hm

/-- Algebraic monomial orthogonality of `polyS w s n` for `m ≤ n` when `detE w s n ≠ 0`. -/
theorem slantedPairingRS_X_pow_polyS {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : detE w s n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    slantedPairingRS w s (Polynomial.X ^ m) (polyS w s n) = if m = n then normG w s n else 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, polyS_eq_polyP_neg, normG_eq_normH_neg]
  exact slantedPairingPQ_polyP_X_pow (detE_eq_detD_neg w s n ▸ hE) hm

/-- Algebraic bi-orthogonality of `polyR w s m` and `polyS w s n`. -/
theorem slantedPairingRS_polyR_polyS {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m n : ℕ}
    (hm : detE w s m ≠ 0) (hn : detE w s n ≠ 0) :
    slantedPairingRS w s (polyR w s m) (polyS w s n) = if m = n then normG w s n else 0 := by
  rw [slantedPairingRS_eq_slantedPairingPQ_neg, polyR_eq_polyQ_neg, polyS_eq_polyP_neg,
    normG_eq_normH_neg]
  have h := slantedPairingPQ_polyP_polyQ (detE_eq_detD_neg w s n ▸ hn)
    (detE_eq_detD_neg w s m ▸ hm)
  by_cases hmn : m = n
  · subst hmn; simpa using h
  · simpa [hmn, Ne.symm hmn] using h

/-- Uniqueness of `polyR w s n` from monicity, degree `n`, and monomial orthogonality. -/
theorem eq_polyR_of_orth {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : detE w s n ≠ 0) {f : Polynomial K} (hmon : f.Monic) (hdeg : f.natDegree = n)
    (horth : ∀ m < n, slantedPairingRS w s f (Polynomial.X ^ m) = 0) : f = polyR w s n :=
  (polyR_eq_polyQ_neg w s n).symm ▸ eq_polyQ_of_orth (detE_eq_detD_neg w s n ▸ hE) hmon hdeg
    fun m hm ↦ by simpa [slantedPairingRS_eq_slantedPairingPQ_neg] using horth m hm

/-- Uniqueness of `polyS w s n` from monicity, degree `n`, and monomial orthogonality. -/
theorem eq_polyS_of_orth {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : detE w s n ≠ 0) {g : Polynomial K} (hmon : g.Monic) (hdeg : g.natDegree = n)
    (horth : ∀ m < n, slantedPairingRS w s (Polynomial.X ^ m) g = 0) : g = polyS w s n :=
  (polyS_eq_polyP_neg w s n).symm ▸ eq_polyP_of_orth (detE_eq_detD_neg w s n ▸ hE) hmon hdeg
    fun m hm ↦ by simpa [slantedPairingRS_eq_slantedPairingPQ_neg] using horth m hm

/-- Product formula $E_n^{(s)} = \prod_{\ell=0}^{n-1} g_\ell^{(s)}$ when `detE w s l ≠ 0`. -/
theorem detE_eq_prod_normG {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : ∀ l < n, detE w s l ≠ 0) : detE w s n = ∏ l ∈ Finset.range n, normG w s l := by
  rw [detE_eq_detD_neg]; simp_rw [normG_eq_normH_neg]
  exact detD_eq_prod_normH fun l hl ↦ detE_eq_detD_neg w s l ▸ hE l hl

/-- Nonvanishing of `detE w s n` when `detE w s l ≠ 0` and `normG w s l ≠ 0` (`l < n`). -/
theorem detE_ne_zero_of_forall_normG_ne_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hE : ∀ l < n, detE w s l ≠ 0) (hg : ∀ l < n, normG w s l ≠ 0) : detE w s n ≠ 0 :=
  (detE_eq_prod_normG hE).symm ▸
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hg l (Finset.mem_range.mp hl)

/-- Unit-circle integral monomial orthogonality of `polyR (circleMoment w) s n`. -/
theorem circleSlantedPairingRS_polyR_X_pow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} {n : ℕ} (hE : detE (circleMoment w) s n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    circleSlantedPairingRS w s (polyR (circleMoment w) s n) (Polynomial.X ^ m) =
      if m = n then normG (circleMoment w) s n else 0 :=
  (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).trans (slantedPairingRS_polyR_X_pow hE hm)

/-- Unit-circle integral monomial orthogonality of `polyS (circleMoment w) s n`. -/
theorem circleSlantedPairingRS_X_pow_polyS {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} {n : ℕ} (hE : detE (circleMoment w) s n ≠ 0) {m : ℕ} (hm : m ≤ n) :
    circleSlantedPairingRS w s (Polynomial.X ^ m) (polyS (circleMoment w) s n) =
      if m = n then normG (circleMoment w) s n else 0 :=
  (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).trans (slantedPairingRS_X_pow_polyS hE hm)

/-- Unit-circle integral bi-orthogonality of `polyR` and `polyS`. -/
theorem circleSlantedPairingRS_polyR_polyS {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    {s : ℤ} {m n : ℕ} (hm : detE (circleMoment w) s m ≠ 0)
    (hn : detE (circleMoment w) s n ≠ 0) :
    circleSlantedPairingRS w s (polyR (circleMoment w) s m) (polyS (circleMoment w) s n) =
      if m = n then normG (circleMoment w) s n else 0 :=
  (circleSlantedPairingRS_eq_slantedPairingRS hw _ _ _).trans (slantedPairingRS_polyR_polyS hm hn)

end RSOrthogonality

end Orthogonality

/-! ### Zero Evaluations, Derivatives, `matrixB` Determinant, and Fourier Coefficients -/

section ZeroValuesAndFourier

private lemma det_lastCol_row1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n + 1) → ℕ → R) (B : Matrix (Fin n) (Fin n) R)
    (h0 : ∀ (j k : Fin n), (j : ℕ) = 0 → A 0 k = B j k)
    (hsucc : ∀ (j k : Fin n), (j : ℕ) ≠ 0 → A ⟨(j : ℕ) + 1, by omega⟩ k = B j k) :
    (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then A j k else if 1 = (j : ℕ) then 1 else 0).det =
      (-1 : R) ^ (n + 1) * B.det := by
  let row1 : Fin (n + 1) := ⟨1, by omega⟩
  have h := det_lastCol_single_entry A row1
  have hsub : (Matrix.of fun j k : Fin n ↦ A (row1.succAbove j) k) = B := by
    ext j k; simp only [Matrix.of_apply]
    by_cases hj : (j : ℕ) = 0
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by omega)),
        show j.castSucc = 0 from Fin.ext hj, h0 j k hj]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by omega)),
        show j.succ = ⟨(j : ℕ) + 1, by omega⟩ from Fin.ext (by simp), hsucc j k hj]
  rw [hsub, show (row1 : ℕ) + n = n + 1 by simp [row1, add_comm]] at h; simpa [row1] using h

/-- Constant term `(unnormPolyQ w r n).eval 0 = (-1) ^ n * detD w (r + 2) n`. -/
theorem unnormPolyQ_eval_zero {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) (n : ℕ) :
    (unnormPolyQ w r n).eval 0 = (-1 : R) ^ n * detD w (r + 2) n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_unnormPolyQ_eq_det]
  have h := det_lastCol_single_entry (fun (j : Fin (n + 1)) (k : ℕ) ↦
    w (2 * (j : ℤ) - (k : ℤ) + r)) 0
  have hsub : (Matrix.of fun j k : Fin n ↦ w (2 * ((0 : Fin (n + 1)).succAbove j : ℤ) -
      (k : ℤ) + r)) = momentMatD w (r + 2) n := by
    ext j k; simp [momentMatD_apply]; congr 1; ring
  rw [hsub, ← detD_def] at h; simp only [Fin.val_zero, zero_add] at h; rw [← h]; congr 2

/-- Constant term of `polyQ w r n` when `detD w r n ≠ 0`. -/
theorem polyQ_eval_zero {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : detD w r n ≠ 0) :
    (polyQ w r n).eval 0 = (-1 : K) ^ n * detD w (r + 2) n / detD w r n := by
  rw [polyQ_eval, unnormPolyQ_eval_zero]; field_simp [hD]

/-- Derivative at `z = 0` of `unnormPolyQ w r n` for `1 ≤ n`. -/
theorem unnormPolyQ_derivative_eval_zero {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (unnormPolyQ w r n).derivative.eval 0 = (-1 : R) ^ (n + 1) * circDetD w (r + 4) n := by
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Nat.cast_zero,
    zero_add, mul_one, coeff_unnormPolyQ_eq_det]
  rw [det_lastCol_row1 hn (fun (j : Fin (n + 1)) (k : ℕ) ↦ w (2 * (j : ℤ) - (k : ℤ) + r))
    (circMatD w (r + 4) n) (fun j k hj ↦ by simp [circMatD_apply, hj]; congr 1; ring)
    (fun j k hj ↦ by simp [circMatD_apply, hj]; congr 1; ring), ← circDetD_def]

/-- Derivative at `z = 0` of `polyQ w r n` for `1 ≤ n` when `detD w r n ≠ 0`. -/
theorem polyQ_derivative_eval_zero {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hD : detD w r n ≠ 0) :
    (polyQ w r n).derivative.eval 0 = (-1 : K) ^ (n + 1) * circDetD w (r + 4) n / detD w r n := by
  rw [polyQ_def, Polynomial.derivative_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, unnormPolyQ_derivative_eval_zero w r hn]; field_simp [hD]

/-- Expression of $\overset{\circ}{D}_n^{(r)}$ in terms of $Q'_n(0; r - 4)$. -/
theorem circDetD_eq_mul_polyQ_derivative_zero {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hD : detD w (r - 4) n ≠ 0) :
    circDetD w r n =
      (-1 : K) ^ (n + 1) * detD w (r - 4) n * (polyQ w (r - 4) n).derivative.eval 0 := by
  rw [polyQ_derivative_eval_zero hn hD, show r - 4 + 4 = r by ring]
  have hsq : ((-1 : K) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (n + 1) * 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
  field_simp [hD]; rw [hsq, mul_one]

private lemma coeff_unnormPolyS_eq_det {R : Type*} [CommRing R] (w : ℤ → R) (s : ℤ) (n m : ℕ) :
    (unnormPolyS w s n).coeff m = (Matrix.of fun j k : Fin (n + 1) ↦
      if (k : ℕ) < n then w ((j : ℤ) - 2 * (k : ℤ) + s)
      else if m = (j : ℕ) then 1 else 0).det := by
  rw [unnormPolyS_eq_unnormPolyP_neg, coeff_unnormPolyP_eq_det, ← Matrix.det_transpose]
  congr 1; ext j k; simp only [Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> first | (congr 1; ring) | rfl

/-- Constant term `(unnormPolyS w s n).eval 0 = (-1) ^ n * detE w (s + 1) n`. -/
theorem unnormPolyS_eval_zero {R : Type*} [CommRing R] (w : ℤ → R) (s : ℤ) (n : ℕ) :
    (unnormPolyS w s n).eval 0 = (-1 : R) ^ n * detE w (s + 1) n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_unnormPolyS_eq_det]
  have h := det_lastCol_single_entry (fun (j : Fin (n + 1)) (k : ℕ) ↦
    w ((j : ℤ) - 2 * (k : ℤ) + s)) 0
  have hsub : (Matrix.of fun j k : Fin n ↦ w (((0 : Fin (n + 1)).succAbove j : ℤ) -
      2 * (k : ℤ) + s)) = momentMatE w (s + 1) n := by
    ext j k; simp [momentMatE_apply]; congr 1; ring
  rw [hsub, ← detE_def] at h; simp only [Fin.val_zero, zero_add] at h; rw [← h]; congr 2

/-- Constant term of `polyS w s n` when `detE w s n ≠ 0`. -/
theorem polyS_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ} (hE : detE w s n ≠ 0) :
    (polyS w s n).eval 0 = (-1 : K) ^ n * detE w (s + 1) n / detE w s n := by
  rw [polyS_eval, unnormPolyS_eval_zero]; field_simp [hE]

/-- Derivative at `z = 0` of `unnormPolyS w s n` for `1 ≤ n`. -/
theorem unnormPolyS_derivative_eval_zero {R : Type*} [CommRing R] (w : ℤ → R) (s : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (unnormPolyS w s n).derivative.eval 0 = (-1 : R) ^ (n + 1) * hatDetE w s n := by
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Nat.cast_zero,
    zero_add, mul_one, coeff_unnormPolyS_eq_det]
  rw [det_lastCol_row1 hn (fun (j : Fin (n + 1)) (k : ℕ) ↦ w ((j : ℤ) - 2 * (k : ℤ) + s))
    (hatMatE w s n) (fun j k hj ↦ by simp [hatMatE_apply, hj]; congr 1; ring)
    (fun j k hj ↦ by simp [hatMatE_apply, hj]; congr 1; ring), ← hatDetE_def]

/-- Derivative at `z = 0` of `polyS w s n` for `1 ≤ n` when `detE w s n ≠ 0`. -/
theorem polyS_derivative_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hE : detE w s n ≠ 0) :
    (polyS w s n).derivative.eval 0 = (-1 : K) ^ (n + 1) * hatDetE w s n / detE w s n := by
  rw [polyS_def, Polynomial.derivative_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, unnormPolyS_derivative_eval_zero w s hn]; field_simp [hE]

/-- Evaluation $S_{2m}(0; s) = E_{2m}^{(s+1)} / E_{2m}^{(s)}$. -/
theorem polyS_two_mul_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hE : detE w s (2 * m) ≠ 0) :
    (polyS w s (2 * m)).eval 0 = detE w (s + 1) (2 * m) / detE w s (2 * m) := by
  rw [polyS_eval_zero hE, pow_mul]; norm_num

/-- Evaluation $S_{2m-1}(0; s) = -E_{2m-1}^{(s+1)} / E_{2m-1}^{(s)}$ for `1 ≤ m`. -/
theorem polyS_two_mul_sub_one_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE : detE w s (2 * m - 1) ≠ 0) :
    (polyS w s (2 * m - 1)).eval 0 = -detE w (s + 1) (2 * m - 1) / detE w s (2 * m - 1) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  rw [polyS_eval_zero hE, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num

/-- Derivative evaluation $S'_{2m}(0; s) = -\widehat{E}_{2m}^{(s)} / E_{2m}^{(s)}$ (`1 ≤ m`). -/
theorem polyS_two_mul_derivative_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE : detE w s (2 * m) ≠ 0) :
    (polyS w s (2 * m)).derivative.eval 0 = -hatDetE w s (2 * m) / detE w s (2 * m) := by
  rw [polyS_derivative_eval_zero (by omega) hE, pow_add, pow_mul]; norm_num

/-- Value $S'_{2m-1}(0; s) = \widehat{E}_{2m-1}^{(s)} / E_{2m-1}^{(s)}$ for `1 ≤ m`. -/
theorem polyS_two_mul_sub_one_derivative_eval_zero {K : Type*} [Field K] {w : ℤ → K} {s : ℤ}
    {m : ℕ} (hm : 1 ≤ m) (hE : detE w s (2 * m - 1) ≠ 0) :
    (polyS w s (2 * m - 1)).derivative.eval 0 =
      hatDetE w s (2 * m - 1) / detE w s (2 * m - 1) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  rw [polyS_derivative_eval_zero (by omega) hE, show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega,
    pow_mul]; norm_num

/-- Determinant identity for `matrixB w s m` in terms of `genericWeightDet w s m`. -/
theorem matrixB_det_eq_genericWeightDet {K : Type*} [Field K] {w : ℤ → K} {s : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hE1 : detE w s (2 * m) ≠ 0) (hE2 : detE w s (2 * m - 1) ≠ 0) :
    (matrixB w s m).det = -2 * normG w s (2 * m - 2) * genericWeightDet w s m := by
  rw [matrixB_det, genericWeightDet_def, polyS_two_mul_eval_zero hE1,
    polyS_two_mul_sub_one_derivative_eval_zero hm hE2,
    polyS_two_mul_sub_one_eval_zero hm hE2, polyS_two_mul_derivative_eval_zero hm hE1]
  field_simp [hE1, hE2]

/-- Shifted constant pairing `slantedPairingPQ w (r - 2) (unnormPolyP w r n) 1`. -/
theorem slantedPairingPQ_unnormPolyP_one_shift_two {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (n : ℕ) :
    slantedPairingPQ w (r - 2) (unnormPolyP w r n) 1 = (-1 : R) ^ n * detD w (r - 2) (n + 1) := by
  obtain ⟨L, hL⟩ := slantedPairingPQ_linearMap_left w (r - 2) (1 : Polynomial R)
  rw [← hL, linearMap_unnormPolyP]; simp only [hL, show (1 : Polynomial R) = X ^ 0 by simp,
    slantedPairingPQ_X_pow]
  rw [det_move_last_row_to_zero _ (momentMatD w (r - 2) (n + 1)), ← detD_def]
  · intro k; simp [momentMatD_apply]
  · intro j k; simp [momentMatD_apply, j.isLt]; congr 1; ring

/-- Shifted constant pairing `slantedPairingPQ w (r - 4) (unnormPolyP w r n) 1`. -/
theorem slantedPairingPQ_unnormPolyP_one_shift_four {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (n : ℕ) :
    slantedPairingPQ w (r - 4) (unnormPolyP w r n) 1 = (-1 : R) ^ n * circDetD w r (n + 1) := by
  obtain ⟨L, hL⟩ := slantedPairingPQ_linearMap_left w (r - 4) (1 : Polynomial R)
  rw [← hL, linearMap_unnormPolyP]; simp only [hL, show (1 : Polynomial R) = X ^ 0 by simp,
    slantedPairingPQ_X_pow]
  rw [det_move_last_row_to_zero _ (circMatD w r (n + 1)), ← circDetD_def]
  · intro k; simp [circMatD_apply]; congr 1; ring
  · intro j k; simp [circMatD_apply, j.isLt]; congr 1; ring

private lemma circleFourierCoeff_polyP_shift (w : ℂ → ℂ) (r s : ℤ) (n : ℕ) :
    Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (s - r)) 0 =
      circleSlantedPairingPQ w (r - s) (polyP (circleMoment w) r n) 1 := by
  rw [circleSlantedPairingPQ_def]; congr 1; ext ζ; simp [show -(r - s) = s - r by ring]

/-- Fourier integral formula for `gCoeff (circleMoment w) r n`. -/
theorem gCoeff_eq_circleFourierCoeff {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hD : detD (circleMoment w) r n ≠ 0) :
    gCoeff (circleMoment w) r n = -2 * Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (2 - r)) 0 := by
  rw [circleFourierCoeff_polyP_shift, circleSlantedPairingPQ_eq_slantedPairingPQ hw, polyP_def,
    slantedPairingPQ_smul_left, slantedPairingPQ_unnormPolyP_one_shift_two, gCoeff_def]
  field_simp [hD]

/-- Fourier integral formula for `hCoeff (circleMoment w) r n`. -/
theorem hCoeff_eq_circleFourierCoeff {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {r : ℤ} {n : ℕ}
    (hD : detD (circleMoment w) r n ≠ 0) :
    hCoeff (circleMoment w) r n = -2 * Complex.circleFourierCoeff
      (fun ζ ↦ (polyP (circleMoment w) r n).eval ζ * w ζ * ζ ^ (4 - r)) 0 := by
  rw [circleFourierCoeff_polyP_shift, circleSlantedPairingPQ_eq_slantedPairingPQ hw, polyP_def,
    slantedPairingPQ_smul_left, slantedPairingPQ_unnormPolyP_one_shift_four, hCoeff_def]
  field_simp [hD]

end ZeroValuesAndFourier

/-! ### Basis Expansions and Lower-Triangular LDU Factorization -/

section BasisAndLDU

variable {K : Type*} [Field K]

/-- Vanishing of higher-index coefficients of `polyP`, giving lower triangularity. -/
theorem coeff_polyP_lower_triangular (w : ℤ → K) (r : ℤ) {j k : ℕ} (hjk : j < k) :
    (polyP w r j).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le w r j).trans_lt hjk)

/-- Vanishing of higher-index coefficients of `polyQ`, giving lower triangularity. -/
theorem coeff_polyQ_lower_triangular (w : ℤ → K) (r : ℤ) {j k : ℕ} (hjk : j < k) :
    (polyQ w r j).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((polyQ_natDegree_le w r j).trans_lt hjk)

/-- Lower-triangular coefficient matrix of `polyP w r 0, ..., polyP w r (n - 1)`. -/
noncomputable def coeffMatP (w : ℤ → K) (r : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k : Fin n ↦ (polyP w r j).coeff k

/-- Definitional formula for `coeffMatP`. -/
theorem coeffMatP_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    coeffMatP w r n = Matrix.of fun j k : Fin n ↦ (polyP w r j).coeff k := by unfold coeffMatP; rfl

/-- Entrywise evaluation of `coeffMatP`. -/
@[simp, grind =] theorem coeffMatP_apply (w : ℤ → K) (r : ℤ) {n : ℕ} (j k : Fin n) :
    coeffMatP w r n j k = (polyP w r j).coeff k := by unfold coeffMatP; rfl

/-- Lower-triangular coefficient matrix of `polyQ w r 0, ..., polyQ w r (n - 1)`. -/
noncomputable def coeffMatQ (w : ℤ → K) (r : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k : Fin n ↦ (polyQ w r j).coeff k

/-- Definitional formula for `coeffMatQ`. -/
theorem coeffMatQ_def (w : ℤ → K) (r : ℤ) (n : ℕ) :
    coeffMatQ w r n = Matrix.of fun j k : Fin n ↦ (polyQ w r j).coeff k := by unfold coeffMatQ; rfl

/-- Entrywise evaluation of `coeffMatQ`. -/
@[simp, grind =] theorem coeffMatQ_apply (w : ℤ → K) (r : ℤ) {n : ℕ} (j k : Fin n) :
    coeffMatQ w r n j k = (polyQ w r j).coeff k := by unfold coeffMatQ; rfl

/-- `coeffMatP w r n` is lower triangular. -/
theorem coeffMatP_isLowerTriangular (w : ℤ → K) (r : ℤ) (n : ℕ) :
    (coeffMatP w r n).IsLowerTriangular := fun _ _ h ↦ coeff_polyP_lower_triangular w r h

/-- `coeffMatQ w r n` is lower triangular. -/
theorem coeffMatQ_isLowerTriangular (w : ℤ → K) (r : ℤ) (n : ℕ) :
    (coeffMatQ w r n).IsLowerTriangular := fun _ _ h ↦ coeff_polyQ_lower_triangular w r h

/-- Determinant `(coeffMatP w r n).det = 1` when `detD w r j ≠ 0` for all `j < n`. -/
theorem coeffMatP_det {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : ∀ j < n, detD w r j ≠ 0) :
    (coeffMatP w r n).det = 1 :=
  (Matrix.det_of_isLowerTriangular _ (coeffMatP_isLowerTriangular w r n)).trans
    (Finset.prod_eq_one fun j _ ↦ by simp [polyP_coeff_self (hD j j.isLt)])

/-- Determinant `(coeffMatQ w r n).det = 1` when `detD w r j ≠ 0` for all `j < n`. -/
theorem coeffMatQ_det {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : ∀ j < n, detD w r j ≠ 0) :
    (coeffMatQ w r n).det = 1 :=
  (Matrix.det_of_isLowerTriangular _ (coeffMatQ_isLowerTriangular w r n)).trans
    (Finset.prod_eq_one fun j _ ↦ by simp [polyQ_coeff_self (hD j j.isLt)])

/-- Row action of the $Q$-coefficient matrix on slanted moments. -/
theorem sum_coeff_polyQ_mul_moment {w : ℤ → K} {r : ℤ} {m j k : ℕ} (hj : j < m) (hk : k ≤ j)
    (hD : detD w r j ≠ 0) :
    ∑ l : Fin m, (polyQ w r j).coeff l * w (2 * (l : ℤ) - (k : ℤ) + r) =
      if k = j then normH w r j else 0 := by
  have hQ : polyQ w r j = ∑ l : Fin m, (polyQ w r j).coeff l • Polynomial.X ^ (l : ℕ) :=
    poly_eq_sum_fin fun l hl ↦ coeff_polyQ_lower_triangular w r (by omega)
  have hp := slantedPairingPQ_X_pow_polyQ hD hk
  conv_lhs at hp => rw [hQ, slantedPairingPQ_sum_right]
  simpa [slantedPairingPQ_smul_right, slantedPairingPQ_X_pow] using hp

/-- Two-sided diagonalization `coeffMatQ * momentMatD * coeffMatPᵀ = diagonal normH`. -/
theorem coeffMatQ_mul_momentMatD_mul_coeffMatP_transpose {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : ∀ j < n, detD w r j ≠ 0) :
    coeffMatQ w r n * momentMatD w r n * (coeffMatP w r n)ᵀ =
      Matrix.diagonal (fun j : Fin n ↦ normH w r j) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coeffMatQ_apply, coeffMatP_apply,
    momentMatD_apply, Matrix.diagonal_apply]
  have hP : polyP w r k = ∑ l : Fin n, (polyP w r k).coeff l • Polynomial.X ^ (l : ℕ) :=
    poly_eq_sum_fin fun l hl ↦ coeff_polyP_lower_triangular w r (by omega)
  have hQ : polyQ w r j = ∑ l : Fin n, (polyQ w r j).coeff l • Polynomial.X ^ (l : ℕ) :=
    poly_eq_sum_fin fun l hl ↦ coeff_polyQ_lower_triangular w r (by omega)
  have hPQ := slantedPairingPQ_polyP_polyQ (hD k k.isLt) (hD j j.isLt)
  conv_lhs at hPQ =>
    rw [hP, hQ, slantedPairingPQ_sum_left]; arg 2; ext l
    rw [slantedPairingPQ_smul_left, slantedPairingPQ_sum_right]
  simp only [slantedPairingPQ_smul_right, slantedPairingPQ_X_pow] at hPQ
  calc
    ∑ l : Fin n, (∑ a : Fin n, (polyQ w r j).coeff a * w (2 * (a : ℤ) - (l : ℤ) + r)) *
        (polyP w r k).coeff l = ∑ l : Fin n, (polyP w r k).coeff l *
          ∑ a : Fin n, (polyQ w r j).coeff a * w (2 * (a : ℤ) - (l : ℤ) + r) :=
        Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = if j = k then normH w r j else 0 := by simpa [Fin.ext_iff, eq_comm] using hPQ

/-- LDU decomposition of the slanted moment matrix `momentMatD w r n`. -/
theorem momentMatD_eq_ldu {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : ∀ j < n, detD w r j ≠ 0) :
    momentMatD w r n = (coeffMatQ w r n)⁻¹ *
      Matrix.diagonal (fun j : Fin n ↦ normH w r j) * ((coeffMatP w r n)ᵀ)⁻¹ := by
  have hQu : IsUnit (coeffMatQ w r n).det := coeffMatQ_det hD ▸ isUnit_one
  have hPu : IsUnit ((coeffMatP w r n)ᵀ).det :=
    (Matrix.det_transpose (coeffMatP w r n)).symm ▸ coeffMatP_det hD ▸ isUnit_one
  rw [← coeffMatQ_mul_momentMatD_mul_coeffMatP_transpose hD,
    Matrix.mul_assoc (coeffMatQ w r n)⁻¹, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]

private lemma exists_sum_monic_basis_eq {P : ℕ → Polynomial K} {n : ℕ}
    (hdeg : ∀ j ≤ n, (P j).natDegree ≤ j) (hlead : ∀ j ≤ n, (P j).coeff j = 1)
    {f : Polynomial K} (hf : f.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → K, f = ∑ j : Fin (n + 1), c j • P j := by
  suffices h : ∀ d ≤ n, ∀ g : Polynomial K, g.natDegree ≤ d →
      ∃ c : Fin (n + 1) → K, g = ∑ j : Fin (n + 1), c j • P j from h n le_rfl f hf
  intro d; induction d with
  | zero =>
    intro _ g hg; refine ⟨fun j ↦ if (j : ℕ) = 0 then g.coeff 0 else 0, ?_⟩
    have hP0 : P 0 = 1 := by
      ext m; cases m with
      | zero => simp [hlead 0 (Nat.zero_le n)]
      | succ k => simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((hdeg 0 (Nat.zero_le n)).trans_lt (Nat.succ_pos k)), Polynomial.coeff_one]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, ↓reduceIte, hP0, Polynomial.smul_eq_C_mul, mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hg
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ d ih =>
    intro hd g hg; let q : Polynomial K := g - g.coeff (d + 1) • P (d + 1)
    have hq_deg : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · rw [hlead (d + 1) hd, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg (d + 1) hd).trans_lt hgt),
          mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hd) q hq_deg
    let idx : Fin (n + 1) := ⟨d + 1, Nat.lt_succ_of_le hd⟩
    refine ⟨fun j ↦ c j + (if j = idx then g.coeff (d + 1) else 0), ?_⟩
    have hterm : ∀ j : Fin (n + 1), (c j + (if j = idx then g.coeff (d + 1) else 0)) • P j =
        c j • P j + (if j = idx then g.coeff (d + 1) • P (d + 1) else 0) := fun j ↦ by
      split_ifs with h <;> simp [h, idx, add_smul]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [← hc, q]

/-- Any polynomial of degree at most `n` lies in the span of `polyP w r 0, ..., polyP w r n`. -/
theorem exists_sum_polyP_eq {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n, detD w r j ≠ 0)
    {f : Polynomial K} (hf : f.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → K, f = ∑ j : Fin (n + 1), c j • polyP w r j :=
  exists_sum_monic_basis_eq (fun j _ ↦ polyP_natDegree_le w r j)
    (fun j hj ↦ polyP_coeff_self (hD j hj)) hf

/-- Any polynomial of degree at most `n` lies in the span of `polyQ w r 0, ..., polyQ w r n`. -/
theorem exists_sum_polyQ_eq {w : ℤ → K} {r : ℤ} {n : ℕ} (hD : ∀ j ≤ n, detD w r j ≠ 0)
    {f : Polynomial K} (hf : f.natDegree ≤ n) :
    ∃ c : Fin (n + 1) → K, f = ∑ j : Fin (n + 1), c j • polyQ w r j :=
  exists_sum_monic_basis_eq (fun j _ ↦ polyQ_natDegree_le w r j)
    (fun j hj ↦ polyQ_coeff_self (hD j hj)) hf

end BasisAndLDU

end Papers.arxiv_2607_00231
