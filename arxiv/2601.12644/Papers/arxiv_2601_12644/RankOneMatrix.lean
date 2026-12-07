module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Fernando Fernández Espinosa, Maritza Liliana Arciniegas Torres, and Camilo Andrés Acevedo
Cadena, "On Some Properties of Matrices with Entries Defined by Products of k-Fibonacci and
k-Lucas Numbers", arXiv:2601.12644 (v2), https://arxiv.org/abs/2601.12644. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Rank-One-Plus-Scalar Matrix Algebra, Spectrum, Energy, and Directed-Multigraph Bridge

General algebraic, spectral, and energy theory for rank-one perturbations of scalar matrices
`c • 1 + Matrix.vecMulVec u v` over commutative rings, integral domains, fields, and `ℝ`, together
with a bridge to finite `DirectedMultigraph` adjacency matrices, directed-multigraph energy, and
directed-multigraph spectral radius.

## Main declarations

* **Powers of rank-one and rank-one-plus-scalar matrices**:
  `Papers.arxiv_2601_12644.vecMulVec_mul_vecMulVec_eq_smul`,
  `Papers.arxiv_2601_12644.vecMulVec_pow_succ`,
  `Papers.arxiv_2601_12644.vecMulVec_pow_of_pos`,
  `Papers.arxiv_2601_12644.commute_smul_one_vecMulVec`,
  `Papers.arxiv_2601_12644.smul_one_add_vecMulVec_pow`,
  `Papers.arxiv_2601_12644.smul_one_add_vecMulVec_pow_eq_div`.
* **Characteristic polynomial and determinant**:
  `Papers.arxiv_2601_12644.charpoly_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.splits_charpoly_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.det_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.det_smul_one_add_vecMulVec_sub_smul`.
* **Sherman–Morrison inversion**:
  `Papers.arxiv_2601_12644.isUnit_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.inv_smul_one_add_vecMulVec`.
* **Spectrum, root multiplicities, spectral radius, and matrix energy**:
  `Papers.arxiv_2601_12644.roots_charpoly_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.rootMultiplicity_left_charpoly_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.rootMultiplicity_right_charpoly_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.isRoot_charpoly_smul_one_add_vecMulVec_iff`,
  `Papers.arxiv_2601_12644.mem_spectrum_smul_one_add_vecMulVec_iff`,
  `Papers.arxiv_2601_12644.realSpectralRadius_eq_max_norm_roots`,
  `Papers.arxiv_2601_12644.realSpectralRadius_smul_one_add_vecMulVec`,
  `Papers.arxiv_2601_12644.charpolyEnergy_smul_one_add_vecMulVec`.
* **Directed-multigraph adjacency matrix, energy, and spectral radius**:
  `Papers.arxiv_2601_12644.dirMultigraphAdjMatrix`,
  `Papers.arxiv_2601_12644.dirMultigraphOfNatMatrix`,
  `Papers.arxiv_2601_12644.dirMultigraphEnergy`,
  `Papers.arxiv_2601_12644.dirMultigraphEnergy_eq_charpolyEnergy_of_splits`,
  `Papers.arxiv_2601_12644.dirMultigraphEnergy_ofNatMatrix_eq_charpolyEnergy`,
  `Papers.arxiv_2601_12644.dirMultigraphSpectralRadius`,
  `Papers.arxiv_2601_12644.dirMultigraphSpectralRadius_ofNatMatrix`.

## Source correspondence

Formalizes the general rank-one-plus-scalar matrix and directed-multigraph spectral machinery
underlying `main.tex` (`arXiv:2601.12644v2`):
* Preliminaries on spectral radius and graph energy (lines 388–400):
  `realSpectralRadius_eq_max_norm_roots`, `dirMultigraphAdjMatrix`, `dirMultigraphOfNatMatrix`,
  `dirMultigraphEnergy`, `dirMultigraphSpectralRadius`,
  `dirMultigraphEnergy_eq_charpolyEnergy_of_splits`,
  `dirMultigraphEnergy_ofNatMatrix_eq_charpolyEnergy`.
* Determinant via rank-one-plus-diagonal decomposition:
  `det_smul_one_add_vecMulVec`, `det_smul_one_add_vecMulVec_sub_smul`.
* Characteristic polynomial, eigenvalues, multiplicities, spectral radius, and energy
  (`\label{eigegen}` and corollaries): `charpoly_smul_one_add_vecMulVec`,
  `roots_charpoly_smul_one_add_vecMulVec`,
  `rootMultiplicity_left_charpoly_smul_one_add_vecMulVec`,
  `rootMultiplicity_right_charpoly_smul_one_add_vecMulVec`,
  `isRoot_charpoly_smul_one_add_vecMulVec_iff`,
  `mem_spectrum_smul_one_add_vecMulVec_iff`,
  `realSpectralRadius_smul_one_add_vecMulVec`, `charpolyEnergy_smul_one_add_vecMulVec`.
* Rank-one powers and powers of `c • 1 + vecMulVec u v`: `vecMulVec_mul_vecMulVec_eq_smul`,
  `vecMulVec_pow_succ`,
  `vecMulVec_pow_of_pos`, `commute_smul_one_vecMulVec`, `smul_one_add_vecMulVec_pow`,
  `smul_one_add_vecMulVec_pow_eq_div`.
* Sherman–Morrison inversion:
  `isUnit_smul_one_add_vecMulVec`, `inv_smul_one_add_vecMulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12644

open scoped Polynomial Matrix

/-! ### 1. Powers of a Rank-One Matrix -/

section RankOnePowers

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The product of two rank-one matrices `Matrix.vecMulVec u₁ v₁` and `Matrix.vecMulVec u₂ v₂`
equals `(v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂`. -/
theorem vecMulVec_mul_vecMulVec_eq_smul (u₁ v₁ u₂ v₂ : ι → R) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

variable [DecidableEq ι]

/-- Every positive successor power `(Matrix.vecMulVec u v) ^ (m + 1)` of a rank-one matrix
equals `(v ⬝ᵥ u) ^ m • Matrix.vecMulVec u v`. -/
theorem vecMulVec_pow_succ (u v : ι → R) (m : ℕ) :
    (Matrix.vecMulVec u v) ^ (m + 1) = (v ⬝ᵥ u) ^ m • Matrix.vecMulVec u v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.smul_mul, vecMulVec_mul_vecMulVec_eq_smul, smul_smul, ← pow_succ]

/-- For `1 ≤ m`, `(Matrix.vecMulVec u v) ^ m = (v ⬝ᵥ u) ^ (m - 1) • Matrix.vecMulVec u v`. -/
theorem vecMulVec_pow_of_pos (u v : ι → R) {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.vecMulVec u v) ^ m = (v ⬝ᵥ u) ^ (m - 1) • Matrix.vecMulVec u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact vecMulVec_pow_succ u v k

end RankOnePowers

/-! ### 2. Powers of `c • 1 + Matrix.vecMulVec u v` -/

section ScalarPlusRankOnePowers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A scalar multiple of the identity matrix commutes with any rank-one matrix
`Matrix.vecMulVec u v`. -/
theorem commute_smul_one_vecMulVec {R : Type*} [CommSemiring R] (c : R) (u v : ι → R) :
    Commute (c • (1 : Matrix ι ι R)) (Matrix.vecMulVec u v) := by
  simp [Commute, SemiconjBy]

/-- Division-free geometric-sum formula for all natural powers `(c • 1 + vecMulVec u v) ^ m` over
any commutative semiring `R`. -/
theorem smul_one_add_vecMulVec_pow {R : Type*} [CommSemiring R] (c : R) (u v : ι → R) (m : ℕ) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v) ^ m =
      c ^ m • (1 : Matrix ι ι R) +
        (∑ i ∈ Finset.range m, (c + v ⬝ᵥ u) ^ i * c ^ (m - 1 - i)) •
          Matrix.vecMulVec u v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      vecMulVec_mul_vecMulVec_eq_smul, smul_smul]
    set S : R := ∑ i ∈ Finset.range m, (c + v ⬝ᵥ u) ^ i * c ^ (m - 1 - i)
    have hpow : c * c ^ m = c ^ (m + 1) := (pow_succ' c m).symm
    have hsum :
        ∑ i ∈ Finset.range (m + 1), (c + v ⬝ᵥ u) ^ i * c ^ (m + 1 - 1 - i) =
          c ^ m + (c + v ⬝ᵥ u) * S := by
      simp only [Nat.add_sub_cancel, S]
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : m - (i + 1) = m - 1 - i := by omega
      rw [hsub, pow_succ', mul_assoc]
    have hcoeff : c ^ m + (c * S + S * (v ⬝ᵥ u)) = c ^ m + (c + v ⬝ᵥ u) * S := by
      rw [add_mul, mul_comm (v ⬝ᵥ u) S]
    rw [hpow, hsum, ← hcoeff, add_smul, add_smul, add_assoc]

/-- Closed-form field formula for all natural powers `(c • 1 + vecMulVec u v) ^ m` when
`v ⬝ᵥ u ≠ 0`. -/
theorem smul_one_add_vecMulVec_pow_eq_div {K : Type*} [Field K] (c : K) {u v : ι → K}
    (hvu : v ⬝ᵥ u ≠ 0) (m : ℕ) :
    (c • (1 : Matrix ι ι K) + Matrix.vecMulVec u v) ^ m =
      c ^ m • (1 : Matrix ι ι K) +
        (((c + v ⬝ᵥ u) ^ m - c ^ m) / (v ⬝ᵥ u)) • Matrix.vecMulVec u v := by
  rw [smul_one_add_vecMulVec_pow]
  have hne : c + v ⬝ᵥ u ≠ c := by
    intro h
    exact hvu (by linear_combination h)
  rw [geom₂_sum hne m, add_sub_cancel_left]

end ScalarPlusRankOnePowers

/-! ### 3. Characteristic Polynomial and Determinant of `c • 1 + Matrix.vecMulVec u v` -/

section CharpolyAndDet

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Characteristic polynomial of `c • 1 + Matrix.vecMulVec u v` over any commutative ring `R`
with `[Nonempty ι]`. -/
theorem charpoly_smul_one_add_vecMulVec [Nonempty ι] (c : R) (u v : ι → R) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly =
      (Polynomial.X - Polynomial.C c) ^ (Fintype.card ι - 1) *
        (Polynomial.X - Polynomial.C (c + v ⬝ᵥ u)) := by
  have hmat : c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v =
      Matrix.vecMulVec u v - Matrix.scalar ι (-c) := by
    ext i j
    by_cases h : i = j <;> simp [h, sub_neg_eq_add, add_comm]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : (Polynomial.X : R[X]) ^ Fintype.card ι =
      Polynomial.X ^ (Fintype.card ι - 1) * Polynomial.X := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard]
    rw [pow_add, pow_one]
  rw [hmat, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, hpow, dotProduct_comm,
    Polynomial.smul_eq_C_mul]
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, map_neg, map_add, ← sub_eq_add_neg]
  ring

/-- Over any commutative ring `R`, the characteristic polynomial of
`c • 1 + Matrix.vecMulVec u v` splits into linear factors. -/
theorem splits_charpoly_smul_one_add_vecMulVec (c : R) (u v : ι → R) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly.Splits := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Polynomial.Splits.one]
  · rw [charpoly_smul_one_add_vecMulVec]
    exact ((Polynomial.Splits.X_sub_C c).pow _).mul (Polynomial.Splits.X_sub_C _)

/-- Determinant of `c • 1 + Matrix.vecMulVec u v` over any commutative ring `R` with
`[Nonempty ι]`. -/
theorem det_smul_one_add_vecMulVec [Nonempty ι] (c : R) (u v : ι → R) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).det =
      c ^ (Fintype.card ι - 1) * (c + v ⬝ᵥ u) := by
  let M : Matrix ι ι R := c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v
  have hev := Matrix.eval_charpoly M 0
  have hdet0 : (Matrix.scalar ι (0 : R) - M).det = (-1 : R) ^ Fintype.card ι * M.det := by
    have h0 : Matrix.scalar ι (0 : R) - M = -M := by simp
    rw [h0, Matrix.det_neg]
  have heval : M.charpoly.eval 0 =
      (-1 : R) ^ Fintype.card ι * (c ^ (Fintype.card ι - 1) * (c + v ⬝ᵥ u)) := by
    rw [charpoly_smul_one_add_vecMulVec]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    calc (-c) ^ (Fintype.card ι - 1) * (-(c + v ⬝ᵥ u))
        = ((-1 : R) * c) ^ (Fintype.card ι - 1) * ((-1 : R) * (c + v ⬝ᵥ u)) := by ring
      _ = (-1 : R) ^ (Fintype.card ι - 1 + 1) * (c ^ (Fintype.card ι - 1) * (c + v ⬝ᵥ u)) := by
          rw [mul_pow, pow_succ]; ring
      _ = (-1 : R) ^ Fintype.card ι * (c ^ (Fintype.card ι - 1) * (c + v ⬝ᵥ u)) := by
          rw [Nat.sub_add_cancel hcard]
  have hmul := congrArg ((-1 : R) ^ Fintype.card ι * ·) (hdet0.symm.trans (hev.symm.trans heval))
  simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using hmul

/-- Determinant of the characteristic pencil `(c • 1 + Matrix.vecMulVec u v) - lam • 1` over
any commutative ring `R` with `[Nonempty ι]`. -/
theorem det_smul_one_add_vecMulVec_sub_smul [Nonempty ι] (c lam : R) (u v : ι → R) :
    ((c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v) - lam • (1 : Matrix ι ι R)).det =
      -(c - lam) ^ (Fintype.card ι - 1) * (lam - (c + v ⬝ᵥ u)) := by
  have hmat :
      (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v) - lam • (1 : Matrix ι ι R) =
        (c - lam) • (1 : Matrix ι ι R) + Matrix.vecMulVec u v := by
    rw [sub_smul]; abel
  rw [hmat, det_smul_one_add_vecMulVec]
  ring

end CharpolyAndDet

/-! ### 4. Inverse of `c • 1 + Matrix.vecMulVec u v` (Sherman–Morrison) -/

section ShermanMorrisonInverse

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private lemma isUnit_smul_one {c : K} (hc : c ≠ 0) : IsUnit (c • (1 : Matrix ι ι K)) :=
  ⟨⟨c • 1, c⁻¹ • 1,
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc,
      one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]⟩, rfl⟩

private lemma inv_smul_one {c : K} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι K))⁻¹ = c⁻¹ • (1 : Matrix ι ι K) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma one_add_dot_inv_smul_one {c : K} (hc : c ≠ 0) (u v : ι → K) :
    1 + v ⬝ᵥ ((c • (1 : Matrix ι ι K))⁻¹ *ᵥ u) = c⁻¹ * (c + v ⬝ᵥ u) := by
  rw [inv_smul_one hc, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    mul_add, inv_mul_cancel₀ hc]

/-- Invertibility of `c • 1 + Matrix.vecMulVec u v` over a field `K` when `c ≠ 0` and
`c + v ⬝ᵥ u ≠ 0`. -/
theorem isUnit_smul_one_add_vecMulVec {c : K} {u v : ι → K} (hc : c ≠ 0)
    (hlam : c + v ⬝ᵥ u ≠ 0) :
    IsUnit (c • (1 : Matrix ι ι K) + Matrix.vecMulVec u v) := by
  rw [Matrix.sherman_morrison_isUnit_iff (isUnit_smul_one hc), one_add_dot_inv_smul_one hc]
  exact mul_ne_zero (inv_ne_zero hc) hlam

/-- Sherman–Morrison inverse formula for `c • 1 + Matrix.vecMulVec u v` over a field `K` when
`c ≠ 0` and `c + v ⬝ᵥ u ≠ 0`. -/
theorem inv_smul_one_add_vecMulVec {c : K} {u v : ι → K} (hc : c ≠ 0)
    (hlam : c + v ⬝ᵥ u ≠ 0) :
    (c • (1 : Matrix ι ι K) + Matrix.vecMulVec u v)⁻¹ =
      c⁻¹ • (1 : Matrix ι ι K) - (c * (c + v ⬝ᵥ u))⁻¹ • Matrix.vecMulVec u v := by
  have hd : 1 + v ⬝ᵥ ((c • (1 : Matrix ι ι K))⁻¹ *ᵥ u) ≠ 0 := by
    rw [one_add_dot_inv_smul_one hc]
    exact mul_ne_zero (inv_ne_zero hc) hlam
  rw [Matrix.sherman_morrison_inv (isUnit_smul_one hc) hd, one_add_dot_inv_smul_one hc,
    inv_smul_one hc]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, smul_smul]
  congr 2
  field_simp [hc, hlam]

end ShermanMorrisonInverse

/-! ### 5. Spectrum, Eigenvalues, Spectral Radius, and Matrix Energy -/

section SpectrumAndEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiset of roots of the characteristic polynomial of `c • 1 + Matrix.vecMulVec u v` over
any integral domain `R` with `[Nonempty ι]`. -/
theorem roots_charpoly_smul_one_add_vecMulVec {R : Type*} [CommRing R] [IsDomain R] [Nonempty ι]
    (c : R) (u v : ι → R) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly.roots =
      (Fintype.card ι - 1) • {c} + {c + v ⬝ᵥ u} := by
  rw [charpoly_smul_one_add_vecMulVec]
  have h1 : (Polynomial.X - Polynomial.C c) ^ (Fintype.card ι - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C c).pow _).ne_zero
  have h2 : Polynomial.X - Polynomial.C (c + v ⬝ᵥ u) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-- When `v ⬝ᵥ u ≠ 0`, the scalar `c` has algebraic multiplicity `Fintype.card ι - 1` as a root
of `(c • 1 + Matrix.vecMulVec u v).charpoly`. -/
theorem rootMultiplicity_left_charpoly_smul_one_add_vecMulVec {R : Type*} [CommRing R] [IsDomain R]
    [Nonempty ι] (c : R) {u v : ι → R} (hvu : v ⬝ᵥ u ≠ 0) :
    Polynomial.rootMultiplicity c (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly =
      Fintype.card ι - 1 := by
  classical
  have hne : c + v ⬝ᵥ u ≠ c := fun h ↦ hvu (by linear_combination h)
  rw [← Polynomial.count_roots, roots_charpoly_smul_one_add_vecMulVec, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_singleton_self, Multiset.count_singleton,
    ite_eq_right hne.symm, mul_one, add_zero]

/-- When `v ⬝ᵥ u ≠ 0`, the eigenvalue `c + v ⬝ᵥ u` has algebraic multiplicity `1` as a root of
`(c • 1 + Matrix.vecMulVec u v).charpoly`. -/
theorem rootMultiplicity_right_charpoly_smul_one_add_vecMulVec {R : Type*} [CommRing R]
    [IsDomain R] [Nonempty ι] (c : R) {u v : ι → R} (hvu : v ⬝ᵥ u ≠ 0) :
    Polynomial.rootMultiplicity (c + v ⬝ᵥ u)
        (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly = 1 := by
  classical
  have hne : c + v ⬝ᵥ u ≠ c := fun h ↦ hvu (by linear_combination h)
  rw [← Polynomial.count_roots, roots_charpoly_smul_one_add_vecMulVec, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne, mul_zero, zero_add,
    Multiset.count_singleton_self]

/-- For `2 ≤ Fintype.card ι`, a scalar `μ` in an integral domain `R` is a root of the
characteristic polynomial of `c • 1 + Matrix.vecMulVec u v` if and only if `μ = c` or
`μ = c + v ⬝ᵥ u`. -/
theorem isRoot_charpoly_smul_one_add_vecMulVec_iff {R : Type*} [CommRing R] [IsDomain R]
    (hι : 2 ≤ Fintype.card ι) (c : R) (u v : ι → R) (μ : R) :
    (c • (1 : Matrix ι ι R) + Matrix.vecMulVec u v).charpoly.IsRoot μ ↔
      μ = c ∨ μ = c + v ⬝ᵥ u := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpos : Fintype.card ι - 1 ≠ 0 := by omega
  rw [Polynomial.IsRoot, charpoly_smul_one_add_vecMulVec]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff hpos, sub_eq_zero]

/-- For `2 ≤ Fintype.card ι`, the spectrum of `c • 1 + Matrix.vecMulVec u v` over any field `K`
consists precisely of `c` and `c + v ⬝ᵥ u`. -/
theorem mem_spectrum_smul_one_add_vecMulVec_iff {K : Type*} [Field K]
    (hι : 2 ≤ Fintype.card ι) (c : K) (u v : ι → K) (μ : K) :
    μ ∈ spectrum K (c • (1 : Matrix ι ι K) + Matrix.vecMulVec u v) ↔
      μ = c ∨ μ = c + v ⬝ᵥ u :=
  Matrix.mem_spectrum_iff_isRoot_charpoly.trans
    (isRoot_charpoly_smul_one_add_vecMulVec_iff hι c u v μ)

/-- On any nonempty finite index type `ι`, the real spectral radius `A.realSpectralRadius`
equals the maximum modulus `‖z‖` over all complex eigenvalues `z` (roots of
`(A.map Complex.ofRealHom).charpoly`). -/
theorem realSpectralRadius_eq_max_norm_roots [Nonempty ι] (A : Matrix ι ι ℝ) :
    let rootsNorm := ((A.map Complex.ofRealHom : Matrix ι ι ℂ).charpoly.roots.map norm).toFinset
    ∃ hne : rootsNorm.Nonempty, A.realSpectralRadius = rootsNorm.sup' hne id := by
  classical
  let Aℂ : Matrix ι ι ℂ := A.map Complex.ofRealHom
  have hsplit : Aℂ.charpoly.Splits := IsAlgClosed.splits Aℂ.charpoly
  have hcard : 0 < Aℂ.charpoly.roots.card := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_pos
  obtain ⟨z₀, hz₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hne : ((Aℂ.charpoly.roots.map norm).toFinset).Nonempty :=
    ⟨‖z₀‖, Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z₀, hz₀, rfl⟩)⟩
  refine ⟨hne, ?_⟩
  set M : ℝ := ((Aℂ.charpoly.roots.map norm).toFinset).sup' hne id
  have hM_nonneg : 0 ≤ M := by
    refine le_trans (norm_nonneg z₀) ?_
    exact Finset.le_sup' id (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z₀, hz₀, rfl⟩))
  have hle : spectralRadius ℂ Aℂ ≤ ENNReal.ofReal M := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hroot : z ∈ Aℂ.charpoly.roots := by
      rw [Polynomial.mem_roots Aℂ.charpoly_monic.ne_zero]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    have hmem : ‖z‖ ∈ (Aℂ.charpoly.roots.map norm).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hroot, rfl⟩)
    have hzn : ‖z‖ ≤ M := Finset.le_sup' id hmem
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hzn
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    Finset.exists_mem_eq_sup' hne id
  obtain ⟨z, hz_root, hznorm⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hr_mem)
  have hz_spec : z ∈ spectrum ℂ Aℂ :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz_root)
  have hge : ENNReal.ofReal M ≤ spectralRadius ℂ Aℂ := by
    change M = id r at hr_eq
    rw [hr_eq, id_eq, ← hznorm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
      spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ Aℂ) ↦ (‖w‖₊ : ENNReal)) z hz_spec
  have hrad : spectralRadius ℂ Aℂ = ENNReal.ofReal M := le_antisymm hle hge
  rw [Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ Aℂ).toReal = M
  rw [hrad, ENNReal.toReal_ofReal hM_nonneg]

/-- For a nonempty finite index type `ι` with `0 ≤ c` and `0 ≤ v ⬝ᵥ u`, the real spectral radius
of `c • 1 + Matrix.vecMulVec u v : Matrix ι ι ℝ` equals `c + v ⬝ᵥ u`. -/
theorem realSpectralRadius_smul_one_add_vecMulVec [Nonempty ι] {c : ℝ} {u v : ι → ℝ}
    (hc : 0 ≤ c) (hvu : 0 ≤ v ⬝ᵥ u) :
    (c • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec u v).realSpectralRadius = c + v ⬝ᵥ u := by
  let M : Matrix ι ι ℝ := c • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec u v
  let Mℂ : Matrix ι ι ℂ := M.map Complex.ofRealHom
  have hMℂ : Mℂ = (c : ℂ) • (1 : Matrix ι ι ℂ) +
      Matrix.vecMulVec (Complex.ofRealHom ∘ u) (Complex.ofRealHom ∘ v) := by
    ext i j
    by_cases h : i = j <;> simp [Mℂ, M, h, Matrix.vecMulVec_apply]
  have hdot : (Complex.ofRealHom ∘ v) ⬝ᵥ (Complex.ofRealHom ∘ u) = ((v ⬝ᵥ u : ℝ) : ℂ) := by
    simp [dotProduct]
  have hcp : Mℂ.charpoly =
      (Polynomial.X - Polynomial.C (c : ℂ)) ^ (Fintype.card ι - 1) *
        (Polynomial.X - Polynomial.C ((c + v ⬝ᵥ u : ℝ) : ℂ)) := by
    rw [hMℂ, charpoly_smul_one_add_vecMulVec, hdot, Complex.ofReal_add]
  have hmem : ((c + v ⬝ᵥ u : ℝ) : ℂ) ∈ spectrum ℂ Mℂ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp]
    simp
  have hspec_le : ∀ z ∈ spectrum ℂ Mℂ, (‖z‖₊ : ENNReal) ≤ ENNReal.ofReal (c + v ⬝ᵥ u) := by
    intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp] at hz
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · have hzc : z = (c : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
      rw [hzc, Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg hc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hzc : z = ((c + v ⬝ᵥ u : ℝ) : ℂ) := sub_eq_zero.mp h2
      rw [hzc, Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hc hvu)]
  have hrad : spectralRadius ℂ Mℂ = ENNReal.ofReal (c + v ⬝ᵥ u) := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le hspec_le) ?_
    refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ Mℂ) ↦ (‖z‖₊ : ENNReal))
      ((c + v ⬝ᵥ u : ℝ) : ℂ) hmem)
    rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hc hvu)]
  rw [Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ Mℂ).toReal = c + v ⬝ᵥ u
  rw [hrad, ENNReal.toReal_ofReal (add_nonneg hc hvu)]

/-- For `0 ≤ c` and `0 ≤ v ⬝ᵥ u`, the characteristic-polynomial energy of
`c • 1 + Matrix.vecMulVec u v : Matrix ι ι ℝ` equals `(Fintype.card ι : ℝ) * c + v ⬝ᵥ u`. -/
theorem charpolyEnergy_smul_one_add_vecMulVec {c : ℝ} {u v : ι → ℝ} (hc : 0 ≤ c)
    (hvu : 0 ≤ v ⬝ᵥ u) :
    (c • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec u v).charpolyEnergy =
      (Fintype.card ι : ℝ) * c + v ⬝ᵥ u := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hM : c • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec u v = 0 := Subsingleton.elim _ _
    have hdot : v ⬝ᵥ u = 0 := by simp [dotProduct]
    rw [hM, Matrix.charpolyEnergy_zero, Fintype.card_eq_zero, hdot]
    simp
  · rw [Matrix.charpolyEnergy_def, roots_charpoly_smul_one_add_vecMulVec, Multiset.map_add,
      Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul,
      abs_of_nonneg hc, abs_of_nonneg (add_nonneg hc hvu)]
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [Nat.cast_sub hcard, Nat.cast_one]
    ring

end SpectrumAndEnergy

/-! ### 6. Directed-Multigraph Adjacency Matrix, Spectral Radius, and Energy Bridge -/

section DirectedMultigraphBridge

section Adjacency

variable {V E : Type*}

/-- The adjacency matrix of a directed multigraph `G` with coefficients in a semiring `R`: the
`(u, v)`-entry counts the directed edges in `G` with source `u` and target `v`. -/
def dirMultigraphAdjMatrix (R : Type*) [Semiring R] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : Matrix V V R :=
  Matrix.of fun u v ↦ ((Finset.univ.filter fun e : E ↦ G.src e = u ∧ G.tgt e = v).card : R)

/-- Definitional expansion of `dirMultigraphAdjMatrix`. -/
theorem dirMultigraphAdjMatrix_def (R : Type*) [Semiring R] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    dirMultigraphAdjMatrix R G =
      Matrix.of fun u v ↦
        ((Finset.univ.filter fun e : E ↦ G.src e = u ∧ G.tgt e = v).card : R) := by
  rfl

/-- Entrywise evaluation of `dirMultigraphAdjMatrix`. -/
@[simp, grind =]
theorem dirMultigraphAdjMatrix_apply (R : Type*) [Semiring R] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (u v : V) :
    dirMultigraphAdjMatrix R G u v =
      ((Finset.univ.filter fun e : E ↦ G.src e = u ∧ G.tgt e = v).card : R) := by
  rfl

/-- Mapping the entries of `dirMultigraphAdjMatrix R G` along a semiring homomorphism `f : R →+* S`
yields `dirMultigraphAdjMatrix S G`. -/
theorem map_dirMultigraphAdjMatrix {R S : Type*} [Semiring R] [Semiring S] [Fintype E]
    [DecidableEq V] (G : DirectedMultigraph V E) (f : R →+* S) :
    (dirMultigraphAdjMatrix R G).map f = dirMultigraphAdjMatrix S G := by
  ext u v
  simp

/-- The canonical directed multigraph associated to an `ℕ`-valued square matrix `M`, having
`M u v` parallel directed edges from `u` to `v`. -/
def dirMultigraphOfNatMatrix (M : Matrix V V ℕ) :
    DirectedMultigraph V (Σ p : V × V, Fin (M p.1 p.2)) where
  src e := e.1.1
  tgt e := e.1.2

/-- Definitional expansion of `dirMultigraphOfNatMatrix`. -/
theorem dirMultigraphOfNatMatrix_def (M : Matrix V V ℕ) :
    dirMultigraphOfNatMatrix M = ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩ := by
  rfl

/-- The source vertex of an edge in `dirMultigraphOfNatMatrix M`. -/
@[simp, grind =]
theorem dirMultigraphOfNatMatrix_src (M : Matrix V V ℕ) (e : Σ p : V × V, Fin (M p.1 p.2)) :
    (dirMultigraphOfNatMatrix M).src e = e.1.1 := by
  rfl

/-- The target vertex of an edge in `dirMultigraphOfNatMatrix M`. -/
@[simp, grind =]
theorem dirMultigraphOfNatMatrix_tgt (M : Matrix V V ℕ) (e : Σ p : V × V, Fin (M p.1 p.2)) :
    (dirMultigraphOfNatMatrix M).tgt e = e.1.2 := by
  rfl

/-- Over any semiring `R`, the adjacency matrix of `dirMultigraphOfNatMatrix M` equals
`M.map (Nat.cast : ℕ → R)`. -/
@[simp, grind =]
theorem dirMultigraphAdjMatrix_ofNatMatrix (R : Type*) [Semiring R] [Fintype V] [DecidableEq V]
    (M : Matrix V V ℕ) :
    dirMultigraphAdjMatrix R (dirMultigraphOfNatMatrix M) = M.map (Nat.cast : ℕ → R) := by
  ext u v
  rw [dirMultigraphAdjMatrix_apply, Matrix.map_apply]
  congr 1
  rw [← Fintype.card_fin (M u v), ← Finset.card_univ]
  refine (Finset.card_bij (fun i _ ↦ (⟨(u, v), i⟩ : Σ p : V × V, Fin (M p.1 p.2)))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
    (fun i₁ _ i₂ _ h ↦ ?_) (fun e he ↦ ?_)).symm
  · cases h
    rfl
  · rcases e with ⟨⟨a, b⟩, i⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨rfl, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩

end Adjacency

section EnergyAndSpectralRadius

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- The **energy** of a finite directed multigraph `G`, defined as the sum of the moduli of the
complex eigenvalues (roots of the characteristic polynomial of `dirMultigraphAdjMatrix ℂ G`),
counted with algebraic multiplicity. -/
noncomputable def dirMultigraphEnergy [Fintype E] (G : DirectedMultigraph V E) : ℝ :=
  (((dirMultigraphAdjMatrix ℂ G).charpoly.roots).map norm).sum

/-- Definitional expansion of `dirMultigraphEnergy`. -/
theorem dirMultigraphEnergy_def [Fintype E] (G : DirectedMultigraph V E) :
    dirMultigraphEnergy G = (((dirMultigraphAdjMatrix ℂ G).charpoly.roots).map norm).sum := by
  rfl

/-- The energy of any finite directed multigraph is nonnegative. -/
theorem dirMultigraphEnergy_nonneg [Fintype E] (G : DirectedMultigraph V E) :
    0 ≤ dirMultigraphEnergy G := by
  rw [dirMultigraphEnergy_def]
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
  exact norm_nonneg z

/-- When the real characteristic polynomial `(dirMultigraphAdjMatrix ℝ G).charpoly` splits over
`ℝ`, `dirMultigraphEnergy G` coincides with `(dirMultigraphAdjMatrix ℝ G).charpolyEnergy`. -/
theorem dirMultigraphEnergy_eq_charpolyEnergy_of_splits [Fintype E] (G : DirectedMultigraph V E)
    (hs : (dirMultigraphAdjMatrix ℝ G).charpoly.Splits) :
    dirMultigraphEnergy G = (dirMultigraphAdjMatrix ℝ G).charpolyEnergy := by
  rw [dirMultigraphEnergy_def, Matrix.charpolyEnergy_def]
  have hC : dirMultigraphAdjMatrix ℂ G =
      (dirMultigraphAdjMatrix ℝ G).map (algebraMap ℝ ℂ) :=
    (map_dirMultigraphAdjMatrix G (algebraMap ℝ ℂ)).symm
  rw [hC, Matrix.charpoly_map, hs.roots_map (algebraMap ℝ ℂ), Multiset.map_map]
  have hfn : (norm ∘ (algebraMap ℝ ℂ : ℝ → ℂ)) = abs := by
    ext x
    simp
  rw [hfn]

/-- When `(M.map (Nat.cast : ℕ → ℝ)).charpoly` splits over `ℝ`, the energy of the directed
multigraph `dirMultigraphOfNatMatrix M` coincides with the characteristic-polynomial energy of
`M.map (Nat.cast : ℕ → ℝ)`. -/
theorem dirMultigraphEnergy_ofNatMatrix_eq_charpolyEnergy (M : Matrix V V ℕ)
    (hs : (M.map (Nat.cast : ℕ → ℝ)).charpoly.Splits) :
    dirMultigraphEnergy (dirMultigraphOfNatMatrix M) =
      (M.map (Nat.cast : ℕ → ℝ)).charpolyEnergy := by
  have hs' : (dirMultigraphAdjMatrix ℝ (dirMultigraphOfNatMatrix M)).charpoly.Splits := by
    simpa [dirMultigraphAdjMatrix_ofNatMatrix] using hs
  rw [dirMultigraphEnergy_eq_charpolyEnergy_of_splits (dirMultigraphOfNatMatrix M) hs',
    dirMultigraphAdjMatrix_ofNatMatrix]

/-- The **spectral radius** of a finite directed multigraph `G`, defined as the real spectral
radius `(dirMultigraphAdjMatrix ℝ G).realSpectralRadius` of its adjacency matrix. -/
noncomputable def dirMultigraphSpectralRadius [Fintype E] (G : DirectedMultigraph V E) : ℝ :=
  (dirMultigraphAdjMatrix ℝ G).realSpectralRadius

/-- Definitional expansion of `dirMultigraphSpectralRadius`. -/
theorem dirMultigraphSpectralRadius_def [Fintype E] (G : DirectedMultigraph V E) :
    dirMultigraphSpectralRadius G = (dirMultigraphAdjMatrix ℝ G).realSpectralRadius := by
  rfl

/-- The spectral radius of any finite directed multigraph is nonnegative. -/
theorem dirMultigraphSpectralRadius_nonneg [Fintype E] (G : DirectedMultigraph V E) :
    0 ≤ dirMultigraphSpectralRadius G := by
  rw [dirMultigraphSpectralRadius_def]
  exact Matrix.realSpectralRadius_nonneg _

/-- The spectral radius of `dirMultigraphOfNatMatrix M` equals the real spectral radius of
`M.map (Nat.cast : ℕ → ℝ)`. -/
theorem dirMultigraphSpectralRadius_ofNatMatrix (M : Matrix V V ℕ) :
    dirMultigraphSpectralRadius (dirMultigraphOfNatMatrix M) =
      (M.map (Nat.cast : ℕ → ℝ)).realSpectralRadius := by
  rw [dirMultigraphSpectralRadius_def, dirMultigraphAdjMatrix_ofNatMatrix]

end EnergyAndSpectralRadius

end DirectedMultigraphBridge

end Papers.arxiv_2601_12644
