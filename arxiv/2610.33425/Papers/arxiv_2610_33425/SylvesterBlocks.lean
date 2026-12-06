module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Sylvester Eigenvalue Criteria, Twisted Jordan Intertwiners, and Commutative Annihilators

This module formalizes the linear-algebraic Sylvester and Jordan-block dimension formulas for
`arXiv:2610.33425v1` (Section 3, Lemma 3.1, and Section 4, Eq. (4.5),
and the commutative zero-locus fiber dimension):

1. **Unique solvability of `A * X + X * B = C`**:
   `existsUnique_sylvester_add_iff_not_hasEigenvalue` characterizes unique solvability of
   `A * X + X * B = C` over an algebraically closed field by disjointness of the eigenvalues of
   `A` and `-B`, combining `Matrix.existsUnique_sylvester_of_isCoprime_charpoly` with an explicit
   rank-one outer-product eigenvector kernel construction when `A` and `-B` share an eigenvalue.
2. **Twisted Sylvester subspaces on single Jordan blocks**:
   `twistedSylvesterKer q A B` (`{Q | Q * B = q • (A * Q)}`), vanishing
   `twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne` when `q * μ ≠ ν`, the explicit
   upper-Toeplitz parameterization `twistedSylvesterKerUpperJordanBlockEquiv` onto
   `Fin (min m n) → K` when `q ≠ 0` and `ν = q * μ`, and the closed-form dimension formula
   `finrank_twistedSylvesterKer_upperJordanBlock`.
3. **Block decomposition and similarity invariance on Jordan normal matrices**:
   `matBlockEquiv`, its restriction `twistedSylvesterKerJordanNormalEquiv`
   to `Matrix.jordanNormalMatrix`, the double-sum dimension formula
   `finrank_twistedSylvesterKer_jordanNormalMatrix`, and similarity invariance
   `finrank_twistedSylvesterKer_eq_of_isSimilar` (covering both `q`-commutants and ordinary
   commutants `q = 1`).
4. **Two-sided matrix annihilators (`commAnnihilatorKer`)**:
   `commAnnihilatorKer X` (`{Y | X * Y = 0 ∧ Y * X = 0}`), its explicit `K`-linear
   isomorphism `commAnnihilatorKerEquiv` with
   `((Fin d → K) ⧸ LinearMap.range X.mulVecLin) →ₗ[K] LinearMap.ker X.mulVecLin`, and the exact
   dimension formula `finrank_commAnnihilatorKer` (`(d - X.rank) ^ 2`).

## Main declarations

* `not_hasEigenvalue_of_existsUnique_sylvester_add`,
  `existsUnique_sylvester_add_iff_not_hasEigenvalue`.
* `twistedSylvesterKer`, `twistedSylvesterKer_def`,
  `mem_twistedSylvesterKer_iff`,
  `twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne`,
  `finrank_twistedSylvesterKer_upperJordanBlock_of_ne`,
  `twistedSylvesterKerUpperJordanBlockEquiv`,
  `finrank_twistedSylvesterKer_upperJordanBlock`.
* `matBlockEquiv`, `twistedSylvesterKerSigmaBlockDiagEquiv`,
  `twistedSylvesterKerJordanNormalEquiv`,
  `finrank_twistedSylvesterKer_jordanNormalMatrix`,
  `twistedSylvesterKerConjEquiv`,
  `finrank_twistedSylvesterKer_eq_of_isSimilar`.
* `commAnnihilatorKer`, `commAnnihilatorKer_def`,
  `mem_commAnnihilatorKer_iff`, `commAnnihilatorKerEquiv`,
  `finrank_commAnnihilatorKer`.

## Source correspondence

* Section 3, Lemma 3.1 (lines 158–160):
  `existsUnique_sylvester_add_iff_not_hasEigenvalue`.
* Section 4, Case 1 / Case 1' / Case 2 / Case 2' block decompositions and Eq. (4.1),
  Eq. (4.18) (lines 247–249, 307–365, 383–409):
  `twistedSylvesterKer`, `twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne`,
  `twistedSylvesterKerUpperJordanBlockEquiv`,
  `finrank_twistedSylvesterKer_upperJordanBlock`, `matBlockEquiv`,
  `twistedSylvesterKerJordanNormalEquiv`,
  `finrank_twistedSylvesterKer_jordanNormalMatrix`,
  `finrank_twistedSylvesterKer_eq_of_isSimilar`.
* Section 4, Proof of commutative case theorem (lines 428–435):
  `commAnnihilatorKer`, `commAnnihilatorKerEquiv`,
  `finrank_commAnnihilatorKer`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped Polynomial

namespace Papers.arxiv_2610_33425

/-! ### 1. Eigenvalue criterion for unique solvability of `A * X + X * B = C` -/

section SylvesterEigenvalueCriterion

private lemma hasEigenvalue_mulVecLin_iff_isRoot_charpoly {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (μ : K) :
    Module.End.HasEigenvalue M.mulVecLin μ ↔ M.charpoly.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]

private lemma exists_eigenvector_of_hasEigenvalue {K ι : Type*} [Field K] [Fintype ι]
    {M : Matrix ι ι K} {μ : K} (h : Module.End.HasEigenvalue M.mulVecLin μ) :
    ∃ u : ι → K, M *ᵥ u = μ • u ∧ u ≠ 0 := by
  have hne : Module.End.eigenspace M.mulVecLin μ ≠ ⊥ := Module.End.hasEigenvalue_iff.mp h
  have hex : ∃ u ∈ Module.End.eigenspace M.mulVecLin μ, u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_bot_iff.mpr fun u hu ↦ (Submodule.mem_bot K).mpr (hall u hu))
  obtain ⟨u, hu_mem, hu_ne⟩ := hex
  exact ⟨u, Module.End.mem_eigenspace_iff.mp hu_mem, hu_ne⟩

/-- Over any field `K`, if `A * X + X * B = C` admits a unique solution `X : Matrix ι₁ ι₂ K` for
every `C` (in particular for `C = 0`), then `A` and `-B` share no eigenvalue `μ : K`. -/
theorem not_hasEigenvalue_of_existsUnique_sylvester_add {K ι₁ ι₂ : Type*} [Field K]
    [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ K} {B : Matrix ι₂ ι₂ K}
    (huniq : ∀ C : Matrix ι₁ ι₂ K, ∃! X : Matrix ι₁ ι₂ K, A * X + X * B = C) (μ : K) :
    ¬ (Module.End.HasEigenvalue A.mulVecLin μ ∧ Module.End.HasEigenvalue (-B).mulVecLin μ) := by
  classical
  rintro ⟨hA, hB⟩
  have hBT : Module.End.HasEigenvalue (-B)ᵀ.mulVecLin μ := by
    rw [hasEigenvalue_mulVecLin_iff_isRoot_charpoly, Matrix.charpoly_transpose,
      ← hasEigenvalue_mulVecLin_iff_isRoot_charpoly]
    exact hB
  obtain ⟨u, hu, hu_ne⟩ := exists_eigenvector_of_hasEigenvalue hA
  obtain ⟨v, hv, hv_ne⟩ := exists_eigenvector_of_hasEigenvalue hBT
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
  let X : Matrix ι₁ ι₂ K := Matrix.of fun i j ↦ u i * v j
  have hX_ne : X ≠ 0 := by
    intro h0
    have hval : u i₀ * v j₀ = 0 := congr_fun₂ h0 i₀ j₀
    exact mul_ne_zero hi₀ hj₀ hval
  have hAX : A * X = μ • X := by
    ext i j
    simp only [X, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ k : ι₁, A i k * (u k * v j)
        = (∑ k : ι₁, A i k * u k) * v j := by
            rw [sum_mul]
            exact sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = (A *ᵥ u) i * v j := rfl
      _ = μ * (u i * v j) := by rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hXB : X * B = -(μ • X) := by
    ext i j
    simp only [X, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hvj : ∑ l : ι₂, B l j * v l = -(μ * v j) := by
      have hneg := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply, neg_mul,
        sum_neg_distrib, Pi.smul_apply, smul_eq_mul] at hneg
      exact neg_eq_iff_eq_neg.mp hneg
    calc
      ∑ l : ι₂, u i * v l * B l j
        = u i * ∑ l : ι₂, B l j * v l := by
            rw [mul_sum]
            refine sum_congr rfl fun l _ ↦ ?_
            ring
      _ = -(μ * (u i * v j)) := by rw [hvj]; ring
  have hsol : A * X + X * B = 0 := by
    rw [hAX, hXB, add_neg_cancel]
  have hzero : A * (0 : Matrix ι₁ ι₂ K) + (0 : Matrix ι₁ ι₂ K) * B = 0 := by simp
  exact hX_ne ((huniq 0).unique hsol hzero)

/-- **Sylvester unique-solvability criterion over algebraically closed fields**: for square
matrices `A : Matrix ι₁ ι₁ K` and `B : Matrix ι₂ ι₂ K` over an
algebraically closed field `K`, the Sylvester equation `A * X + X * B = C` has a unique solution
`X` for every `C` if and only if `A` and `-B` share no eigenvalue. -/
theorem existsUnique_sylvester_add_iff_not_hasEigenvalue {K ι₁ ι₂ : Type*} [Field K]
    [IsAlgClosed K] [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ K) (B : Matrix ι₂ ι₂ K) :
    (∀ C : Matrix ι₁ ι₂ K, ∃! X : Matrix ι₁ ι₂ K, A * X + X * B = C) ↔
      ∀ μ : K,
        ¬ (Module.End.HasEigenvalue A.mulVecLin μ ∧ Module.End.HasEigenvalue (-B).mulVecLin μ) := by
  classical
  refine ⟨not_hasEigenvalue_of_existsUnique_sylvester_add, fun hdisj C ↦ ?_⟩
  have hcop : IsCoprime A.charpoly (-B).charpoly := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
    intro μ
    by_contra hboth
    push Not at hboth
    simp only [Polynomial.coe_aeval_eq_eval] at hboth
    exact hdisj μ ⟨(hasEigenvalue_mulVecLin_iff_isRoot_charpoly A μ).mpr hboth.1,
      (hasEigenvalue_mulVecLin_iff_isRoot_charpoly (-B) μ).mpr hboth.2⟩
  simpa only [Matrix.mul_neg, sub_neg_eq_add] using
    Matrix.existsUnique_sylvester_of_isCoprime_charpoly A (-B) hcop C

end SylvesterEigenvalueCriterion

/-! ### 2. Twisted Sylvester subspaces on single upper Jordan blocks -/

section TwistedSylvesterSingleBlock

/-- The `q`-twisted Sylvester intertwiner submodule `{Q | Q * B = q • (A * Q)}` inside
`Matrix (Fin m) (Fin n) R`. For `A = B = J`, this is `{Q | Q * J - q • (J * Q) = 0}`, and at
`q = 1` it specializes to the commutant `{C | C * J = J * C}`. -/
def twistedSylvesterKer {m n : ℕ} {R : Type*} [CommSemiring R] (q : R)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Submodule R (Matrix (Fin m) (Fin n) R) where
  carrier := {Q | Q * B = q • (A * Q)}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y) * B = q • (A * (X + Y))
    rw [Matrix.add_mul, Matrix.mul_add, smul_add, hX, hY]
  smul_mem' c {X} hX := by
    change (c • X) * B = q • (A * (c • X))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm q c, hX]

/-- Definitional carrier formula for `twistedSylvesterKer`. -/
theorem twistedSylvesterKer_def {m n : ℕ} {R : Type*} [CommSemiring R] (q : R)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (twistedSylvesterKer q A B : Set (Matrix (Fin m) (Fin n) R)) =
      {Q | Q * B = q • (A * Q)} := by
  rfl

/-- Membership characterization for `twistedSylvesterKer`. -/
@[simp, grind =]
theorem mem_twistedSylvesterKer_iff {m n : ℕ} {R : Type*} [CommSemiring R] {q : R}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    {Q : Matrix (Fin m) (Fin n) R} :
    Q ∈ twistedSylvesterKer q A B ↔ Q * B = q • (A * Q) := by
  rfl

section Field

variable {K : Type*} [Field K]

/-- When `q * μ ≠ ν`, the `q`-twisted Sylvester subspace between `upperJordanBlock m μ` and
`upperJordanBlock n ν` is trivial (`⊥`). -/
theorem twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne (m n : ℕ) {q μ ν : K}
    (hne : q * μ ≠ ν) :
    twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n ν) = ⊥ := by
  rw [eq_bot_iff]
  intro Q hQ
  rw [mem_twistedSylvesterKer_iff] at hQ
  let A' : Matrix (Fin m) (Fin m) K := q • upperJordanBlock m μ
  let B' : Matrix (Fin n) (Fin n) K := upperJordanBlock n ν
  have hA'_tri : A'.IsUpperTriangular := by
    intro i j hij
    change q * upperJordanBlock m μ i j = 0
    rw [upperJordanBlock_isUpperTriangular m μ hij, mul_zero]
  have hB'_tri : B'.IsUpperTriangular := upperJordanBlock_isUpperTriangular n ν
  have hA'_char : A'.charpoly = (Polynomial.X - Polynomial.C (q * μ)) ^ m := by
    rw [Matrix.charpoly_of_isUpperTriangular A' hA'_tri]
    simp [A']
  have hB'_char : B'.charpoly = (Polynomial.X - Polynomial.C ν) ^ n := by
    rw [Matrix.charpoly_of_isUpperTriangular B' hB'_tri]
    simp [B']
  have hlin_cop : IsCoprime (Polynomial.X - Polynomial.C (q * μ))
      (Polynomial.X - Polynomial.C ν) := by
    have hsub : ν - q * μ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨Polynomial.C (ν - q * μ)⁻¹, -Polynomial.C (ν - q * μ)⁻¹, ?_⟩
    calc
      Polynomial.C (ν - q * μ)⁻¹ * (Polynomial.X - Polynomial.C (q * μ)) +
          -Polynomial.C (ν - q * μ)⁻¹ * (Polynomial.X - Polynomial.C ν)
        = Polynomial.C ((ν - q * μ)⁻¹ * (ν - q * μ)) := by
            simp only [map_mul, map_sub]
            ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, Polynomial.C_1]
  have hcop : IsCoprime A'.charpoly B'.charpoly := by
    rw [hA'_char, hB'_char]
    exact hlin_cop.pow
  have hsylv : sylvesterMap A' B' Q = 0 := by
    rw [sylvesterMap_apply]
    change (q • upperJordanBlock m μ) * Q - Q * B' = 0
    rw [Matrix.smul_mul, ← hQ, sub_self]
  have hinj := (bijective_sylvesterMap_of_isCoprime_charpoly A' B' hcop).1
  exact (Submodule.mem_bot K).mpr (hinj (hsylv.trans (map_zero _).symm))

/-- When `q * μ ≠ ν`, `twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n ν)` has
dimension `0`. -/
theorem finrank_twistedSylvesterKer_upperJordanBlock_of_ne (m n : ℕ) {q μ ν : K}
    (hne : q * μ ≠ ν) :
    Module.finrank K (twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n ν)) = 0 := by
  rw [twistedSylvesterKer_upperJordanBlock_eq_bot_of_ne m n hne, finrank_bot]

private lemma mem_twistedSylvesterKer_upperJordanBlock_iff_shift (m n : ℕ) (q μ : K)
    (Q : Matrix (Fin m) (Fin n) K) :
    Q ∈ twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n (q * μ)) ↔
      Q * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) =
        q • ((TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K) * Q) := by
  rw [mem_twistedSylvesterKer_iff, upperJordanBlock_def, upperJordanBlock_def, Matrix.mul_add,
    Matrix.add_mul, smul_add]
  have hleft : Q * Matrix.scalar (Fin n) (q * μ) = (q * μ) • Q := by
    ext i j
    simp [Matrix.scalar_apply, mul_comm]
  have hright : q • (Matrix.scalar (Fin m) μ * Q) = (q * μ) • Q := by
    ext i j
    simp [Matrix.scalar_apply, mul_assoc]
  rw [hleft, hright, add_left_cancel_iff]

private lemma mul_superdiagonalShift_apply {m n : ℕ} (Q : Matrix (Fin m) (Fin n) K)
    (i : Fin m) (j : Fin n) :
    (Q * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K)) i j =
      if hj : 0 < (j : ℕ) then Q i ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · let l₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [sum_eq_single l₀]
    · have hjl : (j : ℕ) = (l₀ : ℕ) + 1 := by dsimp [l₀]; omega
      conv_lhs =>
        rw [TauCeti.superdiagonalShift_apply]
        simp only [hjl, ↓reduceIte, mul_one]
    · intro l _ hl
      have hjl : (j : ℕ) ≠ (l : ℕ) + 1 := by
        intro heq
        apply hl
        apply Fin.ext
        dsimp [l₀]
        omega
      rw [TauCeti.superdiagonalShift_apply]
      simp only [hjl, ↓reduceIte, mul_zero]
    · intro hmem
      exact False.elim (hmem (mem_univ l₀))
  · refine sum_eq_zero fun l _ ↦ ?_
    have hjl : (j : ℕ) ≠ (l : ℕ) + 1 := by omega
    rw [TauCeti.superdiagonalShift_apply]
    simp only [hjl, ↓reduceIte, mul_zero]

private lemma superdiagonalShift_mul_apply {m n : ℕ} (Q : Matrix (Fin m) (Fin n) K)
    (i : Fin m) (j : Fin n) :
    ((TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K) * Q) i j =
      if hi : (i : ℕ) + 1 < m then Q ⟨(i : ℕ) + 1, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · let k₀ : Fin m := ⟨(i : ℕ) + 1, hi⟩
    rw [sum_eq_single k₀]
    · rw [TauCeti.superdiagonalShift_apply]
      simp only [k₀, ↓reduceIte, one_mul]
    · intro k _ hk
      have hik : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hk (Fin.ext heq)
      rw [TauCeti.superdiagonalShift_apply]
      simp only [hik, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (mem_univ k₀))
  · refine sum_eq_zero fun k _ ↦ ?_
    have hik : (k : ℕ) ≠ (i : ℕ) + 1 := by
      have := k.isLt
      omega
    rw [TauCeti.superdiagonalShift_apply]
    simp only [hik, ↓reduceIte, zero_mul]

private noncomputable def twistedJordanMat {m n : ℕ} (q : K) (w : Fin (min m n) → K) :
    Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - (i : ℕ) then
      q⁻¹ ^ (i : ℕ) * w ⟨(j : ℕ) - (i : ℕ) - (n - min m n), by have := j.isLt; omega⟩
    else 0

private lemma twistedJordanMat_mem {m n : ℕ} {q : K} (hq : q ≠ 0) (μ : K)
    (w : Fin (min m n) → K) :
    twistedJordanMat q w ∈
      twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n (q * μ)) := by
  rw [mem_twistedSylvesterKer_upperJordanBlock_iff_shift]
  ext i j
  rw [mul_superdiagonalShift_apply, Matrix.smul_apply, smul_eq_mul, superdiagonalShift_mul_apply]
  by_cases hj : 0 < (j : ℕ)
  · simp only [hj, ↓reduceDIte]
    by_cases hi : (i : ℕ) + 1 < m
    · simp only [hi, ↓reduceDIte]
      dsimp only [twistedJordanMat, Matrix.of_apply]
      by_cases hcond : (i : ℕ) + 1 ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - ((i : ℕ) + 1)
      · have hcondL : (i : ℕ) ≤ (j : ℕ) - 1 ∧ n - min m n ≤ (j : ℕ) - 1 - (i : ℕ) := by omega
        simp only [hcondL, hcond, and_self, ↓reduceDIte]
        have hidx :
            (⟨(j : ℕ) - 1 - (i : ℕ) - (n - min m n), by have := j.isLt; omega⟩ : Fin (min m n)) =
              ⟨(j : ℕ) - ((i : ℕ) + 1) - (n - min m n), by have := j.isLt; omega⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hidx, pow_succ, ← mul_assoc, ← mul_assoc, mul_comm q (q⁻¹ ^ (i : ℕ)),
          mul_assoc (q⁻¹ ^ (i : ℕ)) q q⁻¹, mul_inv_cancel₀ hq, mul_one]
      · have hcondL : ¬ ((i : ℕ) ≤ (j : ℕ) - 1 ∧ n - min m n ≤ (j : ℕ) - 1 - (i : ℕ)) := by
          omega
        simp only [hcondL, hcond, ↓reduceDIte, mul_zero]
    · simp only [hi, ↓reduceDIte, mul_zero]
      dsimp only [twistedJordanMat, Matrix.of_apply]
      have hcondL : ¬ ((i : ℕ) ≤ (j : ℕ) - 1 ∧ n - min m n ≤ (j : ℕ) - 1 - (i : ℕ)) := by
        have := i.isLt
        have := j.isLt
        omega
      simp only [hcondL, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]
    by_cases hi : (i : ℕ) + 1 < m
    · simp only [hi, ↓reduceDIte]
      dsimp only [twistedJordanMat, Matrix.of_apply]
      have hcondR : ¬ ((i : ℕ) + 1 ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - ((i : ℕ) + 1)) := by
        omega
      simp only [hcondR, ↓reduceDIte, mul_zero]
    · simp only [hi, ↓reduceDIte, mul_zero]

private lemma shift_intertwiner_diag_pow {m n : ℕ} {q : K} (hq : q ≠ 0)
    {Q : Matrix (Fin m) (Fin n) K}
    (hshift : Q * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) =
      q • ((TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K) * Q)) :
    ∀ (k d : ℕ) (hk : k < m) (hkd : k + d < n),
      Q ⟨k, hk⟩ ⟨k + d, hkd⟩ = q⁻¹ ^ k * Q ⟨0, by omega⟩ ⟨d, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro d hk hkd
    have hj : (⟨0 + d, hkd⟩ : Fin n) = ⟨d, by omega⟩ := Fin.ext (Nat.zero_add d)
    rw [hj, pow_zero, one_mul]
  | succ k ih =>
    intro d hk hkd
    have hentry := congr_fun₂ hshift ⟨k, by omega⟩ ⟨k + 1 + d, hkd⟩
    rw [mul_superdiagonalShift_apply, Matrix.smul_apply, smul_eq_mul,
      superdiagonalShift_mul_apply] at hentry
    have hjpos : 0 < k + 1 + d := by omega
    have hilt : k + 1 < m := hk
    simp only [hjpos, hilt, ↓reduceDIte] at hentry
    have hj_sub : (⟨k + 1 + d - 1, by omega⟩ : Fin n) = ⟨k + d, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    rw [hj_sub] at hentry
    have hstep : Q ⟨k + 1, hk⟩ ⟨k + 1 + d, hkd⟩ = q⁻¹ * Q ⟨k, by omega⟩ ⟨k + d, by omega⟩ := by
      calc
        Q ⟨k + 1, hk⟩ ⟨k + 1 + d, hkd⟩
          = q⁻¹ * (q * Q ⟨k + 1, hk⟩ ⟨k + 1 + d, hkd⟩) := by
              rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
        _ = q⁻¹ * Q ⟨k, by omega⟩ ⟨k + d, by omega⟩ := by rw [← hentry]
    rw [hstep, ih d (by omega) (by omega), pow_succ', mul_assoc]

private lemma shift_intertwiner_eq_zero_of_lt {m n : ℕ} {q : K} (hq : q ≠ 0)
    {Q : Matrix (Fin m) (Fin n) K}
    (hshift : Q * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) =
      q • ((TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K) * Q)) :
    ∀ (j_val : ℕ) (i : Fin m) (j : Fin n), (j : ℕ) = j_val → (j : ℕ) < (i : ℕ) → Q i j = 0 := by
  intro j_val
  induction j_val with
  | zero =>
    intro i j hj hlt
    have hi_lt : (i : ℕ) - 1 < m := by have := i.isLt; omega
    have hentry := congr_fun₂ hshift ⟨(i : ℕ) - 1, hi_lt⟩ j
    rw [mul_superdiagonalShift_apply, Matrix.smul_apply, smul_eq_mul,
      superdiagonalShift_mul_apply] at hentry
    have hj0 : ¬ (0 < (j : ℕ)) := by omega
    have hi1 : ((⟨(i : ℕ) - 1, hi_lt⟩ : Fin m) : ℕ) + 1 < m := by
      dsimp only
      have := i.isLt
      omega
    simp only [hj0, hi1, ↓reduceDIte] at hentry
    have hi_eq : (⟨((⟨(i : ℕ) - 1, hi_lt⟩ : Fin m) : ℕ) + 1, hi1⟩ : Fin m) = i := by
      apply Fin.ext
      dsimp only
      omega
    rw [hi_eq] at hentry
    exact (mul_eq_zero.mp hentry.symm).resolve_left hq
  | succ j_val ih =>
    intro i j hj hlt
    have hi_lt : (i : ℕ) - 1 < m := by have := i.isLt; omega
    have hentry := congr_fun₂ hshift ⟨(i : ℕ) - 1, hi_lt⟩ j
    rw [mul_superdiagonalShift_apply, Matrix.smul_apply, smul_eq_mul,
      superdiagonalShift_mul_apply] at hentry
    have hjpos : 0 < (j : ℕ) := by omega
    have hi1 : ((⟨(i : ℕ) - 1, hi_lt⟩ : Fin m) : ℕ) + 1 < m := by
      dsimp only
      have := i.isLt
      omega
    simp only [hjpos, hi1, ↓reduceDIte] at hentry
    have hi_eq : (⟨((⟨(i : ℕ) - 1, hi_lt⟩ : Fin m) : ℕ) + 1, hi1⟩ : Fin m) = i := by
      apply Fin.ext
      dsimp only
      omega
    rw [hi_eq] at hentry
    have hprev : Q ⟨(i : ℕ) - 1, hi_lt⟩ ⟨(j : ℕ) - 1, by omega⟩ = 0 :=
      ih ⟨(i : ℕ) - 1, hi_lt⟩ ⟨(j : ℕ) - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    rw [hprev] at hentry
    exact (mul_eq_zero.mp hentry.symm).resolve_left hq

/-- **Explicit parameterization of `twistedSylvesterKer` on matching Jordan blocks**: for `q ≠ 0`,
restricting a matrix `Q` solving `Q * upperJordanBlock n (q * μ) = q • (upperJordanBlock m μ * Q)`
to the rightmost `min m n` entries of its top row defines a `K`-linear isomorphism onto
`Fin (min m n) → K`. -/
noncomputable def twistedSylvesterKerUpperJordanBlockEquiv {q : K} (hq : q ≠ 0)
    (m n : ℕ) (μ : K) :
    twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n (q * μ)) ≃ₗ[K]
      (Fin (min m n) → K) where
  toFun Q t :=
    Q.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le t.2 (min_le_left m n))⟩
      ⟨n - min m n + t.1, by have := t.2; omega⟩
  invFun w := ⟨twistedJordanMat q w, twistedJordanMat_mem hq μ w⟩
  left_inv Q := by
    apply Subtype.ext
    have hshift := (mem_twistedSylvesterKer_upperJordanBlock_iff_shift m n q μ Q.1).mp Q.2
    ext i j
    dsimp only [twistedJordanMat, Matrix.of_apply]
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · by_cases hband : n - min m n ≤ (j : ℕ) - (i : ℕ)
      · have hcond : (i : ℕ) ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - (i : ℕ) := ⟨hij, hband⟩
        simp only [hcond, and_self, ↓reduceDIte]
        let d := (j : ℕ) - (i : ℕ)
        have hjd : (i : ℕ) + d < n := by have := j.isLt; omega
        have hj_eq : j = ⟨(i : ℕ) + d, hjd⟩ := by apply Fin.ext; dsimp [d]; omega
        have hd_eq :
            (⟨d, by omega⟩ : Fin n) =
              ⟨n - min m n + ((j : ℕ) - (i : ℕ) - (n - min m n)), by have := j.isLt; omega⟩ := by
          apply Fin.ext
          dsimp [d]
          omega
        conv_rhs => rw [hj_eq, shift_intertwiner_diag_pow hq hshift i.1 d i.isLt hjd, hd_eq]
      · have hcond : ¬ ((i : ℕ) ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - (i : ℕ)) :=
          fun h ↦ hband h.2
        simp only [hcond, ↓reduceDIte]
        let d := (j : ℕ) - (i : ℕ)
        have hm_lt_n : m < n := by omega
        have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hlast_col : (m - 1) + d + 1 < n := by omega
        have hentry :=
          congr_fun₂ hshift ⟨m - 1, by omega⟩ ⟨(m - 1) + d + 1, hlast_col⟩
        rw [mul_superdiagonalShift_apply, Matrix.smul_apply, smul_eq_mul,
          superdiagonalShift_mul_apply] at hentry
        have hjpos : 0 < (m - 1) + d + 1 := by omega
        have hi_not : ¬ (((⟨m - 1, by omega⟩ : Fin m) : ℕ) + 1 < m) := by
          dsimp only
          omega
        simp only [hjpos, hi_not, ↓reduceDIte, mul_zero] at hentry
        have hj_sub : (⟨(m - 1) + d + 1 - 1, by omega⟩ : Fin n) = ⟨(m - 1) + d, by omega⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hj_sub, shift_intertwiner_diag_pow hq hshift (m - 1) d (by omega) (by omega)] at hentry
        have hqpow : q⁻¹ ^ (m - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hq)
        have htop0 : Q.1 ⟨0, by omega⟩ ⟨d, by omega⟩ = 0 :=
          (mul_eq_zero.mp hentry).resolve_left hqpow
        have hjd : (i : ℕ) + d < n := by have := j.isLt; omega
        have hj_eq : j = ⟨(i : ℕ) + d, hjd⟩ := by apply Fin.ext; dsimp [d]; omega
        rw [hj_eq, shift_intertwiner_diag_pow hq hshift i.1 d i.isLt hjd, htop0, mul_zero]
    · have hcond : ¬ ((i : ℕ) ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - (i : ℕ)) :=
        fun h ↦ hij h.1
      simp only [hcond, ↓reduceDIte]
      exact (shift_intertwiner_eq_zero_of_lt hq hshift j.1 i j rfl (by omega)).symm
  right_inv w := by
    ext t
    dsimp only [twistedJordanMat, Matrix.of_apply]
    have hcond : 0 ≤ n - min m n + (t : ℕ) ∧ n - min m n ≤ (n - min m n + (t : ℕ)) - 0 := by
      omega
    simp only [hcond, and_self, ↓reduceDIte, pow_zero, one_mul]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `twistedSylvesterKerUpperJordanBlockEquiv`. -/
@[simp, grind =]
theorem twistedSylvesterKerUpperJordanBlockEquiv_apply {q : K} (hq : q ≠ 0) (m n : ℕ) (μ : K)
    (Q : twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n (q * μ)))
    (t : Fin (min m n)) :
    twistedSylvesterKerUpperJordanBlockEquiv hq m n μ Q t =
      Q.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le t.2 (min_le_left m n))⟩
        ⟨n - min m n + t.1, by have := t.2; omega⟩ := by
  rfl

/-- Inverse evaluation of `twistedSylvesterKerUpperJordanBlockEquiv`. -/
@[simp, grind =]
theorem twistedSylvesterKerUpperJordanBlockEquiv_symm_apply {q : K} (hq : q ≠ 0) (m n : ℕ)
    (μ : K) (w : Fin (min m n) → K) (i : Fin m) (j : Fin n) :
    ((twistedSylvesterKerUpperJordanBlockEquiv hq m n μ).symm w).1 i j =
      if h : (i : ℕ) ≤ (j : ℕ) ∧ n - min m n ≤ (j : ℕ) - (i : ℕ) then
        q⁻¹ ^ (i : ℕ) * w ⟨(j : ℕ) - (i : ℕ) - (n - min m n), by have := j.isLt; omega⟩
      else 0 := by
  rfl

/-- **Exact dimension of `twistedSylvesterKer` on single upper Jordan blocks**: for `q ≠ 0`,
`dim_K {Q | Q * J_n(ν) = q • (J_m(μ) * Q)} = min m n` when `ν = q * μ` and `0` otherwise. -/
theorem finrank_twistedSylvesterKer_upperJordanBlock [DecidableEq K] {q : K} (hq : q ≠ 0)
    (m n : ℕ) (μ ν : K) :
    Module.finrank K (twistedSylvesterKer q (upperJordanBlock m μ) (upperJordanBlock n ν)) =
      if ν = q * μ then min m n else 0 := by
  by_cases hν : ν = q * μ
  · subst hν
    simp only [↓reduceIte]
    exact (twistedSylvesterKerUpperJordanBlockEquiv hq m n μ).finrank_eq.trans
      (Module.finrank_fin_fun K)
  · simp only [hν, ↓reduceIte]
    exact finrank_twistedSylvesterKer_upperJordanBlock_of_ne m n (Ne.symm hν)

end Field

end TwistedSylvesterSingleBlock

/-! ### 3. Block decomposition on Jordan normal matrices and similarity invariance -/

section BlockDecompositionAndSimilarity

/-- Block-matrix decomposition of `Matrix (Fin d) (Fin d) R` into `(a, b)`-blocks of size
`r a × r b` along `finSigmaFinEquiv.trans (finCongr hsum)`. -/
def matBlockEquiv {p d : ℕ} {R : Type*} [Semiring R] (r : Fin p → ℕ) (hsum : ∑ i, r i = d) :
    Matrix (Fin d) (Fin d) R ≃ₗ[R] (∀ a b : Fin p, Matrix (Fin (r a)) (Fin (r b)) R) where
  toFun Q a b :=
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    Matrix.of fun i j ↦ Q (e ⟨a, i⟩) (e ⟨b, j⟩)
  invFun B :=
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    Matrix.of fun x y ↦ B (e.symm x).1 (e.symm y).1 (e.symm x).2 (e.symm y).2
  left_inv Q := by
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    ext x y
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective y
    dsimp only [Matrix.of_apply]
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv B := by
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    ext a b i j
    dsimp only [Matrix.of_apply]
    change B (e.symm (e ⟨a, i⟩)).1 (e.symm (e ⟨b, j⟩)).1
      (e.symm (e ⟨a, i⟩)).2 (e.symm (e ⟨b, j⟩)).2 = B a b i j
    rw [e.symm_apply_apply, e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `matBlockEquiv` on entries. -/
@[simp, grind =]
theorem matBlockEquiv_apply {p d : ℕ} {R : Type*} [Semiring R] (r : Fin p → ℕ)
    (hsum : ∑ i, r i = d) (Q : Matrix (Fin d) (Fin d) R) (a b : Fin p)
    (i : Fin (r a)) (j : Fin (r b)) :
    matBlockEquiv r hsum Q a b i j =
      Q (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) := by
  rfl

/-- Inverse entry evaluation of `matBlockEquiv` at block-indexed coordinates. -/
@[simp, grind =]
theorem matBlockEquiv_symm_apply_block {p d : ℕ} {R : Type*} [Semiring R] (r : Fin p → ℕ)
    (hsum : ∑ i, r i = d) (B : ∀ a b : Fin p, Matrix (Fin (r a)) (Fin (r b)) R)
    (a b : Fin p) (i : Fin (r a)) (j : Fin (r b)) :
    (matBlockEquiv r hsum).symm B (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) =
      B a b i j := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  change B (e.symm (e ⟨a, i⟩)).1 (e.symm (e ⟨b, j⟩)).1
    (e.symm (e ⟨a, i⟩)).2 (e.symm (e ⟨b, j⟩)).2 = B a b i j
  rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma matBlockEquiv_mul_sigmaBlockDiag {p d : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = d) (Q : Matrix (Fin d) (Fin d) R)
    (D : ∀ a, Matrix (Fin (r a)) (Fin (r a)) R) (a b : Fin p) :
    matBlockEquiv r hsum (Q * sigmaBlockDiag r hsum D) a b =
      matBlockEquiv r hsum Q a b * D b := by
  let e : (Σ c : Fin p, Fin (r c)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  ext i j
  rw [matBlockEquiv_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma,
    sum_eq_single b]
  · refine sum_congr rfl fun l _ ↦ ?_
    change Q (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, l⟩)) *
      sigmaBlockDiag r hsum D (Fin.cast hsum (finSigmaFinEquiv ⟨b, l⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) =
      matBlockEquiv r hsum Q a b i l * D b l j
    rw [sigmaBlockDiag_apply_same, matBlockEquiv_apply]
  · intro c _ hcb
    refine sum_eq_zero fun l _ ↦ ?_
    change Q (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨c, l⟩)) *
      sigmaBlockDiag r hsum D (Fin.cast hsum (finSigmaFinEquiv ⟨c, l⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) = 0
    rw [sigmaBlockDiag_apply_ne r hsum D hcb, mul_zero]
  · intro hmem
    exact False.elim (hmem (mem_univ b))

private lemma matBlockEquiv_sigmaBlockDiag_mul {p d : ℕ} {R : Type*} [Semiring R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (D : ∀ a, Matrix (Fin (r a)) (Fin (r a)) R) (Q : Matrix (Fin d) (Fin d) R) (a b : Fin p) :
    matBlockEquiv r hsum (sigmaBlockDiag r hsum D * Q) a b =
      D a * matBlockEquiv r hsum Q a b := by
  let e : (Σ c : Fin p, Fin (r c)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  ext i j
  rw [matBlockEquiv_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma,
    sum_eq_single a]
  · refine sum_congr rfl fun k _ ↦ ?_
    change sigmaBlockDiag r hsum D (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨a, k⟩)) *
      Q (Fin.cast hsum (finSigmaFinEquiv ⟨a, k⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) =
      D a i k * matBlockEquiv r hsum Q a b k j
    rw [sigmaBlockDiag_apply_same, matBlockEquiv_apply]
  · intro c _ hca
    refine sum_eq_zero fun k _ ↦ ?_
    change sigmaBlockDiag r hsum D (Fin.cast hsum (finSigmaFinEquiv ⟨a, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨c, k⟩)) *
      Q (Fin.cast hsum (finSigmaFinEquiv ⟨c, k⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨b, j⟩)) = 0
    rw [sigmaBlockDiag_apply_ne r hsum D hca.symm, zero_mul]
  · intro hmem
    exact False.elim (hmem (mem_univ a))

/-- Block decomposition of `twistedSylvesterKer` across two block-diagonal matrices
`sigmaBlockDiag r hsum A` and `sigmaBlockDiag r hsum B`. -/
def twistedSylvesterKerSigmaBlockDiagEquiv {p d : ℕ} {R : Type*} [CommSemiring R]
    (q : R) (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (A B : ∀ a, Matrix (Fin (r a)) (Fin (r a)) R) :
    twistedSylvesterKer q (sigmaBlockDiag r hsum A) (sigmaBlockDiag r hsum B) ≃ₗ[R]
      ∀ a b : Fin p, twistedSylvesterKer q (A a) (B b) where
  toFun Q a b :=
    ⟨matBlockEquiv r hsum Q.1 a b, by
      rw [mem_twistedSylvesterKer_iff, ← matBlockEquiv_mul_sigmaBlockDiag, Q.2,
        map_smul, Pi.smul_apply, Pi.smul_apply, matBlockEquiv_sigmaBlockDiag_mul]⟩
  invFun M :=
    ⟨(matBlockEquiv r hsum).symm (fun a b ↦ (M a b).1), by
      rw [mem_twistedSylvesterKer_iff]
      apply (matBlockEquiv r hsum).injective
      ext a b i j
      have hleft := matBlockEquiv_mul_sigmaBlockDiag r hsum
        ((matBlockEquiv r hsum).symm (fun a b ↦ (M a b).1)) B a b
      have hright := matBlockEquiv_sigmaBlockDiag_mul r hsum A
        ((matBlockEquiv r hsum).symm (fun a b ↦ (M a b).1)) a b
      rw [LinearEquiv.apply_symm_apply] at hleft hright
      have hM : (M a b).1 * B b = q • (A a * (M a b).1) := (M a b).2
      have h1 := congr_fun₂ hleft i j
      have h2 := congr_fun₂ hM i j
      have h3 := congr_fun₂ hright i j
      rw [matBlockEquiv_apply] at h3
      rw [h1, h2]
      exact congrArg (q * ·) h3.symm⟩
  left_inv Q := Subtype.ext ((matBlockEquiv r hsum).symm_apply_apply Q.1)
  right_inv M := by
    ext a b i j
    have heq := (matBlockEquiv r hsum).apply_symm_apply (fun a b ↦ (M a b).1)
    exact congr_fun₂ (congr_fun₂ heq a b) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Block decomposition of `twistedSylvesterKer` on `jordanNormalMatrix`**: `matBlockEquiv r hsum`
restricts to an `R`-linear equivalence between `twistedSylvesterKer q J J` and the product of
pairwise block intertwiner spaces `twistedSylvesterKer q J_{r_a}(μ_a) J_{r_b}(μ_b)`. -/
def twistedSylvesterKerJordanNormalEquiv {p d : ℕ} {R : Type*} [CommSemiring R]
    (q : R) (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = d) :
    twistedSylvesterKer q (jordanNormalMatrix r μ hsum) (jordanNormalMatrix r μ hsum) ≃ₗ[R]
      ∀ a b : Fin p,
        twistedSylvesterKer q (upperJordanBlock (r a) (μ a)) (upperJordanBlock (r b) (μ b)) :=
  twistedSylvesterKerSigmaBlockDiagEquiv q r hsum
    (fun a ↦ upperJordanBlock (r a) (μ a)) (fun b ↦ upperJordanBlock (r b) (μ b))

/-- Forward evaluation of `twistedSylvesterKerJordanNormalEquiv` agrees with
`matBlockEquiv`. -/
@[simp, grind =]
theorem twistedSylvesterKerJordanNormalEquiv_apply {p d : ℕ} {R : Type*} [CommSemiring R]
    (q : R) (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = d)
    (Q : twistedSylvesterKer q (jordanNormalMatrix r μ hsum) (jordanNormalMatrix r μ hsum))
    (a b : Fin p) :
    (twistedSylvesterKerJordanNormalEquiv q r μ hsum Q a b).1 =
      matBlockEquiv r hsum Q.1 a b := by
  rfl

/-- **Exact dimension of `twistedSylvesterKer` on `jordanNormalMatrix`**: over any field `K` and
for any `q ≠ 0`, `dim_K {Q | Q * J = q • (J * Q)}` equals
`∑ a, ∑ b, if μ b = q * μ a then min (r a) (r b) else 0`. -/
theorem finrank_twistedSylvesterKer_jordanNormalMatrix {p d : ℕ} {K : Type*} [Field K]
    [DecidableEq K] {q : K} (hq : q ≠ 0) (r : Fin p → ℕ) (μ : Fin p → K)
    (hsum : ∑ i, r i = d) :
    Module.finrank K
        (twistedSylvesterKer q (jordanNormalMatrix r μ hsum) (jordanNormalMatrix r μ hsum)) =
      ∑ a : Fin p, ∑ b : Fin p, if μ b = q * μ a then min (r a) (r b) else 0 := by
  rw [(twistedSylvesterKerJordanNormalEquiv q r μ hsum).finrank_eq,
    Module.finrank_pi_fintype]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Module.finrank_pi_fintype]
  refine sum_congr rfl fun b _ ↦ ?_
  exact finrank_twistedSylvesterKer_upperJordanBlock hq (r a) (r b) (μ a) (μ b)

/-- Unit-conjugation equivalence `Q ↦ P.val * Q * R.inv` between `twistedSylvesterKer` submodules
associated to similar matrices `P.val * A * P.inv = A'` and `R.val * B * R.inv = B'`. -/
def twistedSylvesterKerConjEquiv {m n : ℕ} {S : Type*} [CommSemiring S] (q : S)
    {A A' : Matrix (Fin m) (Fin m) S} {B B' : Matrix (Fin n) (Fin n) S}
    (P : (Matrix (Fin m) (Fin m) S)ˣ) (R : (Matrix (Fin n) (Fin n) S)ˣ)
    (hP : P.val * A * P.inv = A') (hR : R.val * B * R.inv = B') :
    twistedSylvesterKer q A B ≃ₗ[S] twistedSylvesterKer q A' B' where
  toFun Q :=
    ⟨P.val * Q.1 * R.inv, by
      rw [mem_twistedSylvesterKer_iff, ← hP, ← hR]
      have hQ : Q.1 * B = q • (A * Q.1) := Q.2
      have hL :
          P.val * Q.1 * R.inv * (R.val * B * R.inv) = P.val * (Q.1 * B) * R.inv := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc R.inv R.val _, R.inv_val, Matrix.one_mul]
      have hR' :
          P.val * A * P.inv * (P.val * Q.1 * R.inv) = P.val * (A * Q.1) * R.inv := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc P.inv P.val _, P.inv_val, Matrix.one_mul]
      rw [hL, hR', hQ, Matrix.mul_smul, Matrix.smul_mul]⟩
  invFun Q' :=
    ⟨P.inv * Q'.1 * R.val, by
      rw [mem_twistedSylvesterKer_iff]
      let M : Matrix (Fin m) (Fin n) S := Q'.1
      have hM : M * B' = q • (A' * M) := Q'.2
      rw [← hP, ← hR] at hM
      change P.inv * M * R.val * B = q • (A * (P.inv * M * R.val))
      have hL :
          P.inv * M * R.val * B =
            P.inv * (M * (R.val * B * R.inv)) * R.val := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [R.inv_val, Matrix.mul_one]
      have hR' :
          A * (P.inv * M * R.val) =
            P.inv * (P.val * A * P.inv * M) * R.val := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P.inv P.val _, P.inv_val, Matrix.one_mul]
      rw [hL, hR', hM, Matrix.mul_smul, Matrix.smul_mul]⟩
  left_inv Q := Subtype.ext (by
    change P.inv * (P.val * Q.1 * R.inv) * R.val = Q.1
    calc
      P.inv * (P.val * Q.1 * R.inv) * R.val
        = (P.inv * P.val) * Q.1 * (R.inv * R.val) := by simp only [Matrix.mul_assoc]
      _ = Q.1 := by rw [P.inv_val, R.inv_val, Matrix.one_mul, Matrix.mul_one])
  right_inv Q' := Subtype.ext (by
    change P.val * (P.inv * Q'.1 * R.val) * R.inv = Q'.1
    calc
      P.val * (P.inv * Q'.1 * R.val) * R.inv
        = (P.val * P.inv) * Q'.1 * (R.val * R.inv) := by simp only [Matrix.mul_assoc]
      _ = Q'.1 := by rw [P.val_inv, R.val_inv, Matrix.one_mul, Matrix.mul_one])
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])

/-- Forward evaluation of `twistedSylvesterKerConjEquiv`. -/
@[simp, grind =]
theorem twistedSylvesterKerConjEquiv_apply {m n : ℕ} {S : Type*} [CommSemiring S] (q : S)
    {A A' : Matrix (Fin m) (Fin m) S} {B B' : Matrix (Fin n) (Fin n) S}
    (P : (Matrix (Fin m) (Fin m) S)ˣ) (R : (Matrix (Fin n) (Fin n) S)ˣ)
    (hP : P.val * A * P.inv = A') (hR : R.val * B * R.inv = B')
    (Q : twistedSylvesterKer q A B) :
    (twistedSylvesterKerConjEquiv q P R hP hR Q).1 = P.val * Q.1 * R.inv := by
  rfl

/-- **Similarity invariance of `dim_K (twistedSylvesterKer q Y Y)`**: if `Y` is similar to `J`,
then `twistedSylvesterKer q Y Y` and `twistedSylvesterKer q J J` have equal `K`-dimension. -/
theorem finrank_twistedSylvesterKer_eq_of_isSimilar {d : ℕ} {K : Type*} [Field K] (q : K)
    {Y J : Matrix (Fin d) (Fin d) K} (hsim : Y.IsSimilar J) :
    Module.finrank K (twistedSylvesterKer q Y Y) =
      Module.finrank K (twistedSylvesterKer q J J) := by
  obtain ⟨P, hP⟩ := isSimilar_iff.mp hsim
  exact (twistedSylvesterKerConjEquiv q P P hP hP).finrank_eq

end BlockDecompositionAndSimilarity

/-! ### 4. Two-sided commutative annihilator subspace and rank-nullity dimension -/

section CommAnnihilator

/-- The two-sided annihilator submodule `{Y | X * Y = 0 ∧ Y * X = 0}` inside
`Matrix (Fin d) (Fin d) R`, parametrizing the fiber over `X` of the commuting zero locus
`{(X, Y) | X * Y = 0 ∧ Y * X = 0}`. -/
def commAnnihilatorKer {d : ℕ} {R : Type*} [CommSemiring R]
    (X : Matrix (Fin d) (Fin d) R) : Submodule R (Matrix (Fin d) (Fin d) R) where
  carrier := {Y | X * Y = 0 ∧ Y * X = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_add, hA.1, hB.1, add_zero]
    · rw [Matrix.add_mul, hA.2, hB.2, add_zero]
  smul_mem' c {A} hA := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, hA.1, smul_zero]
    · rw [Matrix.smul_mul, hA.2, smul_zero]

/-- Definitional carrier formula for `commAnnihilatorKer`. -/
theorem commAnnihilatorKer_def {d : ℕ} {R : Type*} [CommSemiring R]
    (X : Matrix (Fin d) (Fin d) R) :
    (commAnnihilatorKer X : Set (Matrix (Fin d) (Fin d) R)) =
      {Y | X * Y = 0 ∧ Y * X = 0} := by
  rfl

/-- Membership characterization for `commAnnihilatorKer`. -/
@[simp, grind =]
theorem mem_commAnnihilatorKer_iff {d : ℕ} {R : Type*} [CommSemiring R]
    {X Y : Matrix (Fin d) (Fin d) R} :
    Y ∈ commAnnihilatorKer X ↔ X * Y = 0 ∧ Y * X = 0 := by
  rfl

private def commAnnihilatorToHom {d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin d) (Fin d) R) (Y : commAnnihilatorKer X) :
    ((Fin d → R) ⧸ LinearMap.range X.mulVecLin) →ₗ[R] LinearMap.ker X.mulVecLin :=
  let g : (Fin d → R) →ₗ[R] LinearMap.ker X.mulVecLin :=
    LinearMap.codRestrict (LinearMap.ker X.mulVecLin) Y.1.mulVecLin fun v ↦ by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← mulVecLin_mul, Y.2.1, mulVecLin_zero,
        LinearMap.zero_apply]
  (LinearMap.range X.mulVecLin).liftQ g fun w hw ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Y.1.mulVecLin (X.mulVecLin u) = 0
    rw [← LinearMap.comp_apply, ← mulVecLin_mul, Y.2.2, mulVecLin_zero, LinearMap.zero_apply]

/-- **Explicit linear equivalence for `commAnnihilatorKer X`**: a matrix `Y` satisfies
`X * Y = 0` and `Y * X = 0` if and only if `Y.mulVecLin` vanishes on `range X.mulVecLin` and lands
in `ker X.mulVecLin`, inducing an `R`-linear isomorphism
`commAnnihilatorKer X ≃ₗ[R] (((Fin d → R) ⧸ range X.mulVecLin) →ₗ[R] ker X.mulVecLin)`. -/
def commAnnihilatorKerEquiv {d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin d) (Fin d) R) :
    commAnnihilatorKer X ≃ₗ[R]
      (((Fin d → R) ⧸ LinearMap.range X.mulVecLin) →ₗ[R] LinearMap.ker X.mulVecLin) where
  toFun := commAnnihilatorToHom X
  invFun L :=
    ⟨LinearMap.toMatrixAlgEquiv'
        ((LinearMap.ker X.mulVecLin).subtype ∘ₗ L ∘ₗ (LinearMap.range X.mulVecLin).mkQ), by
      set g : Module.End R (Fin d → R) :=
        (LinearMap.ker X.mulVecLin).subtype ∘ₗ L ∘ₗ (LinearMap.range X.mulVecLin).mkQ
      set Y : Matrix (Fin d) (Fin d) R := LinearMap.toMatrixAlgEquiv' g
      have hY : Y.mulVecLin = g := by
        change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' g) = g
        exact LinearMap.toMatrixAlgEquiv'.symm_apply_apply g
      rw [mem_commAnnihilatorKer_iff]
      refine ⟨?_, ?_⟩
      · apply Matrix.toLinAlgEquiv'.injective
        rw [map_zero]
        apply LinearMap.ext
        intro v
        change (X * Y).mulVecLin v = 0
        rw [mulVecLin_mul, LinearMap.comp_apply, hY]
        exact LinearMap.mem_ker.mp (L ((LinearMap.range X.mulVecLin).mkQ v)).2
      · apply Matrix.toLinAlgEquiv'.injective
        rw [map_zero]
        apply LinearMap.ext
        intro u
        change (Y * X).mulVecLin u = 0
        rw [mulVecLin_mul, LinearMap.comp_apply, hY]
        dsimp only [g, LinearMap.comp_apply, Submodule.coe_subtype]
        have hmk : (LinearMap.range X.mulVecLin).mkQ (X.mulVecLin u) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact LinearMap.mem_range_self X.mulVecLin u
        rw [hmk, map_zero, ZeroMemClass.coe_zero]⟩
  left_inv Y := by
    apply Subtype.ext
    apply Matrix.toLinAlgEquiv'.injective
    change LinearMap.toMatrixAlgEquiv'.symm
      (LinearMap.toMatrixAlgEquiv' _) = Y.1.mulVecLin
    rw [AlgEquiv.symm_apply_apply]
    apply LinearMap.ext
    intro v
    rfl
  right_inv L := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    apply Subtype.ext
    let g : Module.End R (Fin d → R) :=
      (LinearMap.ker X.mulVecLin).subtype ∘ₗ L ∘ₗ (LinearMap.range X.mulVecLin).mkQ
    have hY : (LinearMap.toMatrixAlgEquiv' g : Matrix (Fin d) (Fin d) R).mulVecLin = g :=
      LinearMap.toMatrixAlgEquiv'.symm_apply_apply g
    change (LinearMap.toMatrixAlgEquiv' g : Matrix (Fin d) (Fin d) R).mulVecLin v =
      (L (Submodule.Quotient.mk v)).1
    rw [hY]
    rfl
  map_add' Y₁ Y₂ := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    apply Subtype.ext
    change (Y₁.1 + Y₂.1) *ᵥ v = Y₁.1 *ᵥ v + Y₂.1 *ᵥ v
    exact Matrix.add_mulVec Y₁.1 Y₂.1 v
  map_smul' c Y := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    apply Subtype.ext
    change (c • Y.1) *ᵥ v = c • (Y.1 *ᵥ v)
    exact Matrix.smul_mulVec c Y.1 v

/-- Evaluation of `Matrix.commAnnihilatorKerEquiv X Y` on a quotient class
`Submodule.Quotient.mk v` produces `Y.1 *ᵥ v` inside `ker X.mulVecLin`. -/
@[simp, grind =]
theorem commAnnihilatorKerEquiv_apply_mk {d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin d) (Fin d) R) (Y : commAnnihilatorKer X) (v : Fin d → R) :
    ((commAnnihilatorKerEquiv X Y) (Submodule.Quotient.mk v)).1 = Y.1 *ᵥ v := by
  rfl

/-- **Exact dimension of the two-sided commutative annihilator**: over any field `K` and for any
`X : Matrix (Fin d) (Fin d) K`, `dim_K {Y | X * Y = 0 ∧ Y * X = 0} = (d - X.rank) ^ 2`. -/
theorem finrank_commAnnihilatorKer {d : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin d) (Fin d) K) :
    Module.finrank K (commAnnihilatorKer X) = (d - X.rank) ^ 2 := by
  rw [(commAnnihilatorKerEquiv X).finrank_eq, Module.finrank_linearMap]
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range X.mulVecLin)
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at hquot hrn
  have hrank : Module.finrank K (LinearMap.range X.mulVecLin) = X.rank := rfl
  rw [hrank] at hquot hrn
  have hq_dim : Module.finrank K ((Fin d → K) ⧸ LinearMap.range X.mulVecLin) = d - X.rank := by
    omega
  have hk_dim : Module.finrank K (LinearMap.ker X.mulVecLin) = d - X.rank := by
    omega
  rw [hq_dim, hk_dim, sq]

end CommAnnihilator

attribute [nolint defsWithUnderscore]
  twistedSylvesterKer
  twistedSylvesterKerUpperJordanBlockEquiv
  matBlockEquiv
  twistedSylvesterKerSigmaBlockDiagEquiv
  twistedSylvesterKerJordanNormalEquiv
  twistedSylvesterKerConjEquiv
  commAnnihilatorKer
  commAnnihilatorKerEquiv

end Papers.arxiv_2610_33425
