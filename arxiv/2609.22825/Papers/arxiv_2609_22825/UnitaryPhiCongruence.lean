module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Yue Xin, "The
   $ϕ$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization",
   arXiv:2609.22825, https://arxiv.org/abs/2609.22825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22825.Defs
public import Papers.arxiv_2609_22825.SchurAndNormal
public import Papers.arxiv_2609_22825.UnitaryEquiv
public import Papers.arxiv_2609_22825.PureAutonneTakagi
public import PaperLib.LinearAlgebra.Quaternion.SkewHermitian

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring


/-!
# Unitary $\phi$-Congruence and $\phi$-HSH Decomposition

This module formalizes Section 4 of Cailing Yao, Bingzhe Hou, and Yue Xin,
*The $\phi$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization*
(`arXiv:2609.22825`), characterizing unitary $\phi$-congruence for $\phi$-Hermitian and general
quaternionic matrices when $\phi \in \mathbb{S}$ is a pure-imaginary unit quaternion, together
with the $\phi$-HSH decomposition $A = S + K$.

## Main declarations

* `complex_conj_mul_unitaryEquiv_of_unitaryCongruent`: Lemma 4.1 (`\cite{Kh2006}`),
  if $A, B \in M_n(\mathbb{C})$ are unitarily congruent, then $A_L = \overline{A} A$ and
  $B_L = \overline{B} B$ (as well as $A_R = A \overline{A}$ and $B_R = B \overline{B}$) are
  unitarily equivalent.
* `areUnitaryEquiv_phiConj_mul_of_areUnitaryPhiCongruent`: Proposition 4.2 (line 1150), if
  $A, B \in M_n(\mathbb{H})$ are unitarily $\phi$-congruent for $\phi \in \mathbb{S}$, then
  $A_L = \overline{A}^{\phi} A$ and $B_L = \overline{B}^{\phi} B$ (and $A_R, B_R$) are unitarily
  equivalent.
* `complex_isStarNormal_conj_mul_of_conjugateNormal`: Lemma 4.3 (`\cite{Kh2006}`),
  if $A \in M_n(\mathbb{C})$ is conjugate-normal, then $A_L = \overline{A} A$ and
  $A_R = A \overline{A}$ are normal.
* `isStarNormal_phiConj_mul_of_isPhiConjugateNormal`: Proposition 4.4, if
  $A \in M_n(\mathbb{H})$ is $\phi$-conjugate normal for $\phi \in \mathbb{S}$, then
  $A_L = \overline{A}^{\phi} A$ and $A_R = A \overline{A}^{\phi}$ are normal.
* `exists_isStarNormal_phiConj_mul_not_isPhiConjugateNormal`: Remark 4.5 (line 1180), explicit
  $2 \times 2$ counterexamples showing normality of $A_L$ and $A_R$ does not imply $\phi$-conjugate
  normality.
* `exists_unitary_skewHermitian_diagonal_nonneg_imI`: Lemma 4.6 (`\cite{HZ}`)
  and Remark 4.7, unitary diagonalization of skew-Hermitian quaternionic
  matrices with entries $k_t \mathbf{i}$ ($k_t \ge 0$).
* `isPhiHermitian_iff_skewHermitian_leftScalarMul`: Lemma 4.8, for
  $\phi \in \mathbb{S}$, $A$ is $\phi$-Hermitian if and only if $\phi A$ is skew-Hermitian.
* `tfae_areUnitaryPhiCongruent_of_isPhiHermitian`: Theorem 4.9, seven equivalent
  characterizations of unitary $\phi$-congruence for $\phi$-Hermitian matrices when
  $\phi \in \mathbb{S}$.
* `exists_real_poly_phiConjTranspose_mul_eq`: Lemma 4.10 (line 1352), polynomial representation
  $(A \overline{A}^{\phi})^* = Q(A \overline{A}^{\phi})$ with $\deg Q \le 2n - 1$.
* `areUnitaryPhiCongruent_of_isPhiHermitian_of_arePhiSimilar`: Proposition 4.11 (line 1382),
  $\phi$-similar $\phi$-Hermitian matrices for $\phi \in \mathbb{S}$ are unitarily
  $\phi$-congruent.
* `IsPhiHSHDecomposition`, `isPhiHSHDecomposition_parts`,
  `isPhiHSHDecomposition_unique`: Definition 4.12 (line 1394) and uniqueness of the $\phi$-HSH
  decomposition $A = S + K$ for $\phi \in \mathbb{S}$.
* `isPhiConjugateNormal_iff_phiHermitianPart_comm`,
  `phiHermitianPart_comm_of_areUnitaryPhiCongruent`: Theorem 4.13 (line 1397), characterizing
  $\phi$-conjugate normality via $S \overline{K}^{\phi} = K \overline{S}^{\phi}$ and invariance
  under unitary $\phi$-congruence.
* `tfae_areUnitaryPhiCongruent_phiHSH`: Theorem 4.14, characterizing unitary
  $\phi$-congruence via unitary $\phi$-congruence or $\phi$-similarity of the $\phi$-HSH pairs
  $\{S_1, K_1\}$ and $\{S_2, K_2\}$.

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 4 (`lines 1141–1433`): Lemma 4.1, Proposition 4.2 (line 1150),
    Lemma 4.3, Proposition 4.4, Remark 4.5 (line 1180),
    Lemma 4.6, Remark 4.7, Lemma 4.8,
    Theorem 4.9, Lemma 4.10 (line 1352), Proposition 4.11 (line 1382),
    Definition 4.12 (line 1394), Theorem 4.13 (line 1397), and Theorem 4.14.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2609_22825

/-! ### Complex and quaternionic preliminaries on $A_L$ and $A_R$ -/

section PreliminaryALAndAR

private theorem complex_map_star_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  refine Matrix.ext fun i k ↦ ?_
  simp [Matrix.mul_apply]

private theorem complex_map_star_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    (A.map star)ᴴ = Aᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.conjTranspose_apply]

private theorem complex_transpose_map_star {m n : Type*} (A : Matrix m n ℂ) :
    Aᵀ.map star = Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.conjTranspose_apply]

private theorem complex_map_star_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    U.map star ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  refine ⟨?_, ?_⟩
  · have h1 : (Uᴴ * U).map star = (1 : Matrix n n ℂ).map star := congrArg (·.map star) hU.1
    rw [complex_map_star_mul] at h1
    have hU_inv : Uᴴ.map star = Uᵀ := by
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.conjTranspose_apply]
    have h1_star : (1 : Matrix n n ℂ).map star = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hU_inv, h1_star, ← complex_map_star_conjTranspose] at h1
    exact h1
  · have h2 : (U * Uᴴ).map star = (1 : Matrix n n ℂ).map star := congrArg (·.map star) hU.2
    rw [complex_map_star_mul] at h2
    have hU_inv : Uᴴ.map star = Uᵀ := by
      refine Matrix.ext fun i j ↦ ?_
      simp [Matrix.conjTranspose_apply]
    have h1_star : (1 : Matrix n n ℂ).map star = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hU_inv, h1_star, ← complex_map_star_conjTranspose] at h2
    exact h2

/-- Lemma 4.1 (`\cite{Kh2006}`): for complex matrices $A, B \in M_n(\mathbb{C})$, if
$A$ and $B$ are unitarily congruent ($U A U^T = B$ for some $U \in \mathrm{U}_n(\mathbb{C})$), then
$A_L = \overline{A} A$ and $B_L = \overline{B} B$ (as well as $A_R = A \overline{A}$ and
$B_R = B \overline{B}$) are unitarily equivalent. -/
theorem complex_conj_mul_unitaryEquiv_of_unitaryCongruent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hcong : ∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᵀ = B) :
    (∃ W ∈ unitary (Matrix n n ℂ),
        W * (A.map star * A) * Wᴴ = B.map star * B) ∧
      (∃ W ∈ unitary (Matrix n n ℂ),
        W * (A * A.map star) * Wᴴ = B * B.map star) := by
  obtain ⟨U, hU, rfl⟩ := hcong
  have hU_mul : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU
  have hU_star : U.map star ∈ unitary (Matrix n n ℂ) := complex_map_star_mem_unitary hU
  have hUT_star : Uᵀ.map star = Uᴴ := complex_transpose_map_star U
  have hU_star_H : (U.map star)ᴴ = Uᵀ := complex_map_star_conjTranspose U
  have hUT_mul : Uᵀ * U.map star = 1 := by
    rw [← hU_star_H]
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU_star.1
  refine ⟨⟨U.map star, hU_star, ?_⟩, ⟨U, hU, ?_⟩⟩
  · calc
      U.map star * (A.map star * A) * (U.map star)ᴴ
          = U.map star * A.map star * 1 * A * Uᵀ := by
            rw [hU_star_H, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U.map star * A.map star * (Uᴴ * U) * A * Uᵀ := by rw [hU_mul.1]
      _ = (U.map star * A.map star * Uᵀ.map star) * (U * A * Uᵀ) := by
            rw [hUT_star]
            simp only [Matrix.mul_assoc]
      _ = (U * A * Uᵀ).map star * (U * A * Uᵀ) := by
            rw [complex_map_star_mul, complex_map_star_mul]
  · calc
      U * (A * A.map star) * Uᴴ
          = U * A * 1 * A.map star * Uᴴ := by
            rw [Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * A * (Uᵀ * U.map star) * A.map star * Uᴴ := by rw [hUT_mul]
      _ = (U * A * Uᵀ) * (U.map star * A.map star * Uᵀ.map star) := by
            rw [hUT_star]
            simp only [Matrix.mul_assoc]
      _ = (U * A * Uᵀ) * (U * A * Uᵀ).map star := by
            rw [complex_map_star_mul, complex_map_star_mul]

/-- Proposition (line 1150): for $\phi \in \mathbb{S}$ and $A, B \in M_n(\mathbb{H})$, if $A$ and
$B$ are unitarily $\phi$-congruent (`AreUnitaryPhiCongruent φ A B`), then
$A_L = \overline{A}^{\phi} A$ and $B_L = \overline{B}^{\phi} B$ (and likewise
$A_R = A \overline{A}^{\phi}$ and $B_R = B \overline{B}^{\phi}$) are unitarily equivalent
(`AreUnitaryEquiv`). -/
theorem areUnitaryEquiv_phiConj_mul_of_areUnitaryPhiCongruent {n : Type*} [Fintype n]
    [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions)
    {A B : Matrix n n ℍ[ℝ]} (hAB : AreUnitaryPhiCongruent φ A B) :
    AreUnitaryEquiv (phiConj φ A * A) (phiConj φ B * B) ∧
      AreUnitaryEquiv (A * phiConj φ A) (B * phiConj φ B) := by
  obtain ⟨U, hU, rfl⟩ := hAB
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hU_mul : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU
  have hphiU_unit : phiConj φ U ∈ unitary (Matrix n n ℍ[ℝ]) := phiConj_mem_unitary hunit hU
  have hphiU_H : (phiConj φ U)ᴴ = phiConjTranspose φ U := phiConj_conjTranspose φ U
  have hphi_phiUT : phiConj φ (phiConjTranspose φ U) = Uᴴ := by
    rw [phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ]
  have hphiUT_phiU : phiConjTranspose φ U * phiConj φ U = 1 := by
    rw [← hphiU_H]
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hphiU_unit.1
  refine ⟨⟨phiConj φ U, hphiU_unit, ?_⟩, ⟨U, hU, ?_⟩⟩
  · calc
      phiConj φ U * (phiConj φ A * A) * (phiConj φ U)ᴴ
          = phiConj φ U * phiConj φ A * 1 * A * phiConjTranspose φ U := by
            rw [hphiU_H, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = phiConj φ U * phiConj φ A * (Uᴴ * U) * A * phiConjTranspose φ U := by rw [hU_mul.1]
      _ = (phiConj φ U * phiConj φ A * phiConj φ (phiConjTranspose φ U)) *
            (U * A * phiConjTranspose φ U) := by
          rw [hphi_phiUT]
          simp only [Matrix.mul_assoc]
      _ = phiConj φ (U * A * phiConjTranspose φ U) * (U * A * phiConjTranspose φ U) := by
          rw [phiConj_mul hunit, phiConj_mul hunit]
  · calc
      U * (A * phiConj φ A) * Uᴴ
          = U * A * 1 * phiConj φ A * Uᴴ := by
            rw [Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * A * (phiConjTranspose φ U * phiConj φ U) * phiConj φ A * Uᴴ := by
            rw [hphiUT_phiU]
      _ = (U * A * phiConjTranspose φ U) *
            (phiConj φ U * phiConj φ A * phiConj φ (phiConjTranspose φ U)) := by
          rw [hphi_phiUT]
          simp only [Matrix.mul_assoc]
      _ = (U * A * phiConjTranspose φ U) * phiConj φ (U * A * phiConjTranspose φ U) := by
          rw [phiConj_mul hunit, phiConj_mul hunit]

/-- Lemma 4.3 (`\cite{Kh2006}`): if $A \in M_n(\mathbb{C})$ is conjugate-normal
($\overline{A^* A} = A A^*$), then $A_L = \overline{A} A$ and $A_R = A \overline{A}$ are normal
(`IsStarNormal`). -/
theorem complex_isStarNormal_conj_mul_of_conjugateNormal {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : (Aᴴ * A).map star = A * Aᴴ) :
    IsStarNormal (A.map star * A) ∧ IsStarNormal (A * A.map star) := by
  have hinv : ∀ M : Matrix n n ℂ, (M.map star).map star = M := fun M ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp
  have hH_star : ∀ M : Matrix n n ℂ, Mᴴ.map star = Mᵀ := fun M ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.conjTranspose_apply]
  have h1 : Aᵀ * A.map star = A * Aᴴ := by
    have h := hA
    rwa [complex_map_star_mul, hH_star] at h
  have h2 : (A * Aᴴ).map star = A.map star * Aᵀ := by
    rw [complex_map_star_mul, hH_star]
  have h3 : Aᴴ * A = (A * Aᴴ).map star := by
    have hstar := congrArg (·.map star) hA
    rw [hinv] at hstar
    exact hstar
  refine ⟨?_, ?_⟩
  · rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
    calc
      (A.map star * A)ᴴ * (A.map star * A)
          = Aᴴ * (A.map star)ᴴ * A.map star * A := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * (Aᵀ * A.map star) * A := by
            rw [complex_map_star_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A) * (Aᴴ * A) := by
            rw [h1]
            simp only [Matrix.mul_assoc]
      _ = (A * Aᴴ).map star * (A * Aᴴ).map star := by rw [h3]
      _ = A.map star * (Aᵀ * A.map star) * Aᵀ := by
            rw [h2]
            simp only [Matrix.mul_assoc]
      _ = (A.map star * A) * (A.map star * A)ᴴ := by
            rw [h1, ← complex_map_star_conjTranspose]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
    calc
      (A * A.map star)ᴴ * (A * A.map star)
          = (A.map star)ᴴ * Aᴴ * A * A.map star := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᵀ * (Aᴴ * A) * A.map star := by
            rw [complex_map_star_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = Aᵀ * (A * Aᴴ).map star * A.map star := by rw [h3]
      _ = (Aᵀ * A.map star) * (Aᵀ * A.map star) := by
            rw [h2]
            simp only [Matrix.mul_assoc]
      _ = (A * Aᴴ) * (A * Aᴴ) := by rw [h1]
      _ = A * (Aᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * (A.map star * Aᵀ) * Aᴴ := by rw [h3, h2]
      _ = (A * A.map star) * (A * A.map star)ᴴ := by
            rw [← complex_map_star_conjTranspose]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Proposition 4.4: if $\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$ is
$\phi$-conjugate normal (`IsPhiConjugateNormal φ A`), then $A_L = \overline{A}^{\phi} A$ and
$A_R = A \overline{A}^{\phi}$ are normal (`IsStarNormal`). -/
theorem isStarNormal_phiConj_mul_of_isPhiConjugateNormal {n : Type*} [Fintype n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions) {A : Matrix n n ℍ[ℝ]}
    (hA : IsPhiConjugateNormal φ A) :
    IsStarNormal (phiConj φ A * A) ∧ IsStarNormal (A * phiConj φ A) := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have h1 : phiConjTranspose φ A * phiConj φ A = A * Aᴴ := by
    have h := (isPhiConjugateNormal_iff φ A).mp hA
    rwa [phiConj_mul hunit, ← phiConjTranspose_def] at h
  have h2 : phiConj φ A * phiConjTranspose φ A = Aᴴ * A := by
    have h := congrArg (phiConj φ) h1
    rw [phiConj_mul hunit, phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ,
      phiConj_mul hunit, ← phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ] at h
    exact h.symm
  rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
    isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
  refine ⟨?_, ?_⟩
  · calc
      (phiConj φ A * A)ᴴ * (phiConj φ A * A)
          = Aᴴ * phiConjTranspose φ A * phiConj φ A * A := by
            simp only [Matrix.conjTranspose_mul, phiConj_conjTranspose, Matrix.mul_assoc]
      _ = Aᴴ * (phiConjTranspose φ A * phiConj φ A) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (A * Aᴴ) * A := by rw [h1]
      _ = (Aᴴ * A) * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = (phiConj φ A * phiConjTranspose φ A) * (phiConj φ A * phiConjTranspose φ A) := by
            rw [h2]
      _ = phiConj φ A * (phiConjTranspose φ A * phiConj φ A) * phiConjTranspose φ A := by
            simp only [Matrix.mul_assoc]
      _ = phiConj φ A * (A * Aᴴ) * phiConjTranspose φ A := by rw [h1]
      _ = (phiConj φ A * A) * (phiConj φ A * A)ᴴ := by
            simp only [Matrix.conjTranspose_mul, phiConj_conjTranspose, Matrix.mul_assoc]
  · calc
      (A * phiConj φ A)ᴴ * (A * phiConj φ A)
          = phiConjTranspose φ A * Aᴴ * A * phiConj φ A := by
            simp only [Matrix.conjTranspose_mul, phiConj_conjTranspose, Matrix.mul_assoc]
      _ = phiConjTranspose φ A * (Aᴴ * A) * phiConj φ A := by simp only [Matrix.mul_assoc]
      _ = phiConjTranspose φ A * (phiConj φ A * phiConjTranspose φ A) * phiConj φ A := by
            rw [h2]
      _ = (phiConjTranspose φ A * phiConj φ A) * (phiConjTranspose φ A * phiConj φ A) := by
            simp only [Matrix.mul_assoc]
      _ = (A * Aᴴ) * (A * Aᴴ) := by rw [h1]
      _ = A * (Aᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * (phiConj φ A * phiConjTranspose φ A) * Aᴴ := by rw [h2]
      _ = (A * phiConj φ A) * (A * phiConj φ A)ᴴ := by
            simp only [Matrix.conjTranspose_mul, phiConj_conjTranspose, Matrix.mul_assoc]

/-- Remark (line 1180): for $\phi \in \mathbb{S}$, the normality of $A_L = \overline{A}^{\phi} A$
and $A_R = A \overline{A}^{\phi}$ does not imply that $A$ is $\phi$-conjugate normal, as shown by
$A_1 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and
$A_2 = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}$. -/
theorem exists_isStarNormal_phiConj_mul_not_isPhiConjugateNormal {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) :
    let A₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0
    IsStarNormal (phiConj φ A₁ * A₁) ∧ IsStarNormal (A₁ * phiConj φ A₁) ∧
      ¬ IsPhiConjugateNormal φ A₁ ∧
    IsStarNormal (phiConj φ A₂ * A₂) ∧ IsStarNormal (A₂ * phiConj φ A₂) ∧
      ¬ IsPhiConjugateNormal φ A₂ := by
  intro A₁ A₂
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hA₁_L : phiConj φ A₁ * A₁ = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [A₁, Matrix.mul_apply, phiConj_apply]
  have hA₁_R : A₁ * phiConj φ A₁ = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [A₁, Matrix.mul_apply, phiConj_apply]
  have h2_coe : ((2 : ℝ) : ℍ[ℝ]) = 2 := rfl
  have htwo_conj : star φ * (2 : ℍ[ℝ]) * φ = 2 := by
    have hcomm : ((2 : ℝ) : ℍ[ℝ]) * φ = φ * ((2 : ℝ) : ℍ[ℝ]) := by ext <;> simp <;> ring
    calc
      star φ * (2 : ℍ[ℝ]) * φ = star φ * (((2 : ℝ) : ℍ[ℝ]) * φ) := by rw [← h2_coe, mul_assoc]
      _ = star φ * (φ * ((2 : ℝ) : ℍ[ℝ])) := by rw [hcomm]
      _ = (star φ * φ) * ((2 : ℝ) : ℍ[ℝ]) := by rw [← mul_assoc]
      _ = 2 := by rw [star_mul_self_of_mem_unitQuaternions hunit, one_mul, h2_coe]
  have hA₂_L : phiConj φ A₂ * A₂ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [A₂, Matrix.mul_apply, phiConj_apply, Algebra.smul_def, htwo_conj, h2_coe,
        star_mul_self_of_mem_unitQuaternions hunit]
  have hA₂_R : A₂ * phiConj φ A₂ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [A₂, Matrix.mul_apply, phiConj_apply, Algebra.smul_def, htwo_conj, h2_coe,
        star_mul_self_of_mem_unitQuaternions hunit]
  have hzero_norm : IsStarNormal (0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
    rw [isStarNormal_iff, Commute, SemiconjBy]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA₁_L]; exact hzero_norm
  · rw [hA₁_R]; exact hzero_norm
  · intro hnorm
    rw [isPhiConjugateNormal_iff] at hnorm
    have h00 := congr_fun₂ hnorm 0 0
    simp [A₁, Matrix.mul_apply, Matrix.conjTranspose_apply, phiConj_apply] at h00
  · rw [hA₂_L]
    rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
    simp
  · rw [hA₂_R]
    rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
    simp
  · intro hnorm
    rw [isPhiConjugateNormal_iff] at hnorm
    have h00 := congr_fun₂ hnorm 0 0
    simp only [A₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fin.sum_univ_two, phiConj_apply] at h00
    norm_num at h00
    have h4 : (4 : ℍ[ℝ]) = 1 := by
      calc
        (4 : ℍ[ℝ]) = (φ * star φ) * 4 * (φ * star φ) := by
          rw [mul_star_self_of_mem_unitQuaternions hunit, one_mul, mul_one]
        _ = φ * (star φ * 4 * φ) * star φ := by simp only [mul_assoc]
        _ = φ * 1 * star φ := by rw [h00]
        _ = 1 := by rw [mul_one, mul_star_self_of_mem_unitQuaternions hunit]
    have h4' : ((4 : ℝ) : ℍ[ℝ]) = ((1 : ℝ) : ℍ[ℝ]) := by
      norm_num at h4 ⊢
      exact h4
    have h4'' : (4 : ℝ) = 1 := Quaternion.coe_inj.mp h4'
    norm_num at h4''

end PreliminaryALAndAR

/-! ### Skew-Hermitian canonical form and Theorem 4.9 -/

section Theorem8181

/-- Lemma 4.6 (`\cite{HZ}`) and Remark 4.7: every
skew-Hermitian quaternionic matrix $A \in M_n(\mathbb{H})$ ($A^* = -A$) is unitarily equivalent to
$\mathrm{diag}(k_1 \mathbf{i}, \dots, k_n \mathbf{i})$ with $k_t \ge 0$ for all $1 \le t \le n$. -/
theorem exists_unitary_skewHermitian_diagonal_nonneg_imI {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} (hA : Aᴴ = -A) :
    ∃ (U : Matrix n n ℍ[ℝ]) (k : n → ℝ),
      U ∈ unitary (Matrix n n ℍ[ℝ]) ∧ (∀ t : n, 0 ≤ k t) ∧
        U * A * Uᴴ = Matrix.diagImI k := by
  obtain ⟨U, k, hk, hUAU⟩ := Matrix.exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI hA
  refine ⟨U.1ᴴ, k, ?_, hk, ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h1 : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
    have h2 : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.2
    exact ⟨h2, h1⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hUAU

/-- Lemma 4.8: for $\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$, $A$ is
$\phi$-Hermitian (`IsPhiHermitian φ A`) if and only if $\phi A$ (`leftScalarMul φ A`) is
skew-Hermitian (`(leftScalarMul φ A)ᴴ = -leftScalarMul φ A`). -/
theorem isPhiHermitian_iff_skewHermitian_leftScalarMul {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix n n ℍ[ℝ]) :
    IsPhiHermitian φ A ↔ (leftScalarMul φ A)ᴴ = -leftScalarMul φ A := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  rw [isPhiHermitian_iff_phiConj_eq_conjTranspose]
  constructor
  · intro hA
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ hA i j
    simp only [phiConj_apply, Matrix.conjTranspose_apply, leftScalarMul_apply, star_mul, hstar,
      Matrix.neg_apply] at hij ⊢
    calc
      star (A j i) * (-φ) = (-φ * A i j * φ) * (-φ) := by rw [hij]
      _ = (-φ) * A i j * (φ * (-φ)) := by simp only [mul_assoc]
      _ = (-φ) * A i j * 1 := by
            have h1 : φ * (-φ) = 1 := by
              rw [← hstar]
              exact mul_star_self_of_mem_unitQuaternions hunit
            rw [h1]
      _ = -(φ * A i j) := by rw [mul_one, neg_mul]
  · intro hskew
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ hskew i j
    simp only [phiConj_apply, Matrix.conjTranspose_apply, leftScalarMul_apply, star_mul, hstar,
      Matrix.neg_apply] at hij ⊢
    calc
      -φ * A i j * φ = -(φ * A i j) * φ := by rw [neg_mul]
      _ = (star (A j i) * (-φ)) * φ := by rw [← hij]
      _ = star (A j i) * (star φ * φ) := by rw [← hstar, mul_assoc]
      _ = star (A j i) := by rw [star_mul_self_of_mem_unitQuaternions hunit, mul_one]

/-- Helper: if two nonnegative real diagonal matrices $D_1 = \mathrm{diag}(\sigma_i^2)$ and
$D_2 = \mathrm{diag}(\tau_i^2)$ are unitarily equivalent over $\mathbb{H}$, then there exists a
permutation $\pi : \mathrm{Fin}\ n \simeq \mathrm{Fin}\ n$ such that $\tau_j = \sigma_{\pi(j)}$
for all $j$. -/
private theorem exists_perm_of_unitaryEquiv_diag_sq {n : ℕ} {σ τ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hτ : ∀ i, 0 ≤ τ i)
    (heq : AreUnitaryEquiv
      (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ]))
      (Matrix.diagonal fun i ↦ ((τ i ^ 2 : ℝ) : ℍ[ℝ]))) :
    ∃ π : Fin n ≃ Fin n, ∀ j : Fin n, τ j = σ (π j) := by
  classical
  obtain ⟨W, hW, hWD⟩ := heq
  have hW_mul : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hW
  set D₁ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])
  set D₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((τ i ^ 2 : ℝ) : ℍ[ℝ])
  have hWDW : W * D₁ = D₂ * W := by
    calc
      W * D₁ = (W * D₁ * Wᴴ) * W := by simp only [Matrix.mul_assoc, hW_mul.1, Matrix.mul_one]
      _ = D₂ * W := by rw [hWD]
  have hzero : ∀ (j i : Fin n), σ i ≠ τ j → W j i = 0 := by
    intro j i hne
    have hentry := congr_fun₂ hWDW j i
    simp only [D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hcomm : ∀ (r : ℝ) (q : ℍ[ℝ]), q * (r : ℍ[ℝ]) = (r : ℍ[ℝ]) * q := fun r q ↦ by
      ext <;> simp <;> ring
    rw [hcomm (σ i ^ 2) (W j i)] at hentry
    have hdiff : (((τ j ^ 2 - σ i ^ 2 : ℝ)) : ℍ[ℝ]) * W j i = 0 := by
      rw [Quaternion.coe_sub, sub_mul, hentry, sub_self]
    have hsq_ne : τ j ^ 2 - σ i ^ 2 ≠ 0 := by
      intro h0
      have hsq : τ j ^ 2 = σ i ^ 2 := sub_eq_zero.mp h0
      apply hne
      nlinarith [hσ i, hτ j]
    have hcoe_ne : (((τ j ^ 2 - σ i ^ 2 : ℝ)) : ℍ[ℝ]) ≠ 0 :=
      fun h0 ↦ hsq_ne (Quaternion.coe_inj.mp h0)
    exact (mul_eq_zero.mp hdiff).resolve_left hcoe_ne
  have hcard : ∀ r : ℝ,
      (Finset.univ.filter fun i : Fin n ↦ σ i = r).card =
        (Finset.univ.filter fun j : Fin n ↦ τ j = r).card := by
    intro r
    let E := Finset.univ.filter fun i : Fin n ↦ σ i = r
    let F := Finset.univ.filter fun j : Fin n ↦ τ j = r
    have hsum_re : ∀ (s : Finset (Fin n)) (g : Fin n → ℍ[ℝ]),
        (∑ k ∈ s, g k).re = ∑ k ∈ s, (g k).re := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hmul_star_re : ∀ q : ℍ[ℝ], (q * star q).re = Quaternion.normSq q := fun q ↦ by
      simp [Quaternion.normSq_def']
      ring
    have hstar_mul_re : ∀ q : ℍ[ℝ], (star q * q).re = Quaternion.normSq q := fun q ↦ by
      rw [Quaternion.star_mul_self]
      rfl
    have hsumE : (E.card : ℝ) = ∑ i ∈ E, ∑ j ∈ F, Quaternion.normSq (W j i) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 : (Wᴴ * W) i i = 1 := by simp [hW_mul.1]
      have hre : ((Wᴴ * W) i i).re = 1 := by simp [h1]
      rw [Nat.cast_one]
      calc
        (1 : ℝ) = ((Wᴴ * W) i i).re := hre.symm
        _ = ∑ j : Fin n, Quaternion.normSq (W j i) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsum_re, hstar_mul_re]
        _ = ∑ j ∈ F, Quaternion.normSq (W j i) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjF ↦ ?_
              have hτj : τ j ≠ r := by simpa [F] using hjF
              have hσi : σ i = r := (Finset.mem_filter.mp hi).2
              rw [hzero j i (by rw [hσi]; exact Ne.symm hτj), map_zero]
    have hsumF : (F.card : ℝ) = ∑ j ∈ F, ∑ i ∈ E, Quaternion.normSq (W j i) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h1 : (W * Wᴴ) j j = 1 := by simp [hW_mul.2]
      have hre : ((W * Wᴴ) j j).re = 1 := by simp [h1]
      rw [Nat.cast_one]
      calc
        (1 : ℝ) = ((W * Wᴴ) j j).re := hre.symm
        _ = ∑ i : Fin n, Quaternion.normSq (W j i) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsum_re, hmul_star_re]
        _ = ∑ i ∈ E, Quaternion.normSq (W j i) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiE ↦ ?_
              have hσi : σ i ≠ r := by simpa [E] using hiE
              have hτj : τ j = r := (Finset.mem_filter.mp hj).2
              rw [hzero j i (by rw [hτj]; exact hσi), map_zero]
    have hswap :
        ∑ i ∈ E, ∑ j ∈ F, Quaternion.normSq (W j i) =
          ∑ j ∈ F, ∑ i ∈ E, Quaternion.normSq (W j i) := Finset.sum_comm
    exact Nat.cast_injective (hsumE.trans (hswap.trans hsumF.symm))
  have hex_fiber : ∀ r : ℝ,
      Nonempty ((Finset.univ.filter fun j : Fin n ↦ τ j = r) ≃
        (Finset.univ.filter fun i : Fin n ↦ σ i = r)) := fun r ↦
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hcard r).symm)⟩
  let f : ∀ r : ℝ,
      (Finset.univ.filter fun j : Fin n ↦ τ j = r) ≃
        (Finset.univ.filter fun i : Fin n ↦ σ i = r) := fun r ↦ Classical.choice (hex_fiber r)
  have hfib_left : ∀ (r₁ r₂ : ℝ) (hr : r₁ = r₂)
      (x : Finset.univ.filter fun j : Fin n ↦ τ j = r₂),
      ((f r₁).symm ⟨(f r₂ x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp (f r₂ x).2).2).trans hr.symm⟩⟩).1 = x.1 := by
    intro r₁ r₂ hr x
    subst hr
    simp
  have hfib_right : ∀ (r₁ r₂ : ℝ) (hr : r₁ = r₂)
      (y : Finset.univ.filter fun i : Fin n ↦ σ i = r₂),
      (f r₁ ⟨((f r₂).symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp ((f r₂).symm y).2).2).trans hr.symm⟩⟩).1 = y.1 := by
    intro r₁ r₂ hr y
    subst hr
    simp
  refine ⟨
    { toFun := fun j ↦ (f (τ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).1
      invFun := fun i ↦ ((f (σ i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).1
      left_inv := fun j ↦ by
        have hj := (f (τ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).2
        exact hfib_left _ _ (Finset.mem_filter.mp hj).2
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      right_inv := fun i ↦ by
        have hi := ((f (σ i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).2
        exact hfib_right _ _ (Finset.mem_filter.mp hi).2
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ },
    fun j ↦ ?_⟩
  have hj := (f (τ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).2
  exact ((Finset.mem_filter.mp hj).2).symm

/-- Theorem 4.9: for $\phi \in \mathbb{S}$ and two $\phi$-Hermitian matrices
$A, B \in M_n(\mathbb{H})$, the following seven statements are equivalent:
(1) $A$ and $B$ are unitarily $\phi$-congruent;
(2) $A_L = \overline{A}^{\phi} A$ and $B_L = \overline{B}^{\phi} B$ are unitarily equivalent;
(3) $A_R = A \overline{A}^{\phi}$ and $B_R = B \overline{B}^{\phi}$ are unitarily equivalent;
(4) $\{A_L, A_L^*\}$ and $\{B_L, B_L^*\}$ are unitarily equivalent;
(5) $\{A_L, A_L^*\}$ and $\{B_L, B_L^*\}$ are similar;
(6) $\{A_R, A_R^*\}$ and $\{B_R, B_R^*\}$ are unitarily equivalent;
(7) $\{A_R, A_R^*\}$ and $\{B_R, B_R^*\}$ are similar. -/
theorem tfae_areUnitaryPhiCongruent_of_isPhiHermitian {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A B : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiHermitian φ A) (hB : IsPhiHermitian φ B) :
    let AL := phiConj φ A * A
    let BL := phiConj φ B * B
    let AR := A * phiConj φ A
    let BR := B * phiConj φ B
    List.TFAE [
      AreUnitaryPhiCongruent φ A B,
      AreUnitaryEquiv AL BL,
      AreUnitaryEquiv AR BR,
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * AL * Uᴴ = BL ∧ U * ALᴴ * Uᴴ = BLᴴ,
      ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        P * Q = 1 ∧ Q * P = 1 ∧ P * AL * Q = BL ∧ P * ALᴴ * Q = BLᴴ,
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * AR * Uᴴ = BR ∧ U * ARᴴ * Uᴴ = BRᴴ,
      ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        P * Q = 1 ∧ Q * P = 1 ∧ P * AR * Q = BR ∧ P * ARᴴ * Q = BRᴴ
    ] := by
  intro AL BL AR BR
  have hunit : φ ∈ unitQuaternions := hφ.1
  have h12 : AreUnitaryPhiCongruent φ A B → AreUnitaryEquiv AL BL := fun h ↦
    (areUnitaryEquiv_phiConj_mul_of_areUnitaryPhiCongruent hφ h).1
  have h13 : AreUnitaryPhiCongruent φ A B → AreUnitaryEquiv AR BR := fun h ↦
    (areUnitaryEquiv_phiConj_mul_of_areUnitaryPhiCongruent hφ h).2
  have h245 := areUnitaryEquiv_iff_star_pair_similar AL BL
  have h367 := areUnitaryEquiv_iff_star_pair_similar AR BR
  have hdiag_AL : ∀ (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (U : Matrix (Fin n) (Fin n) ℍ[ℝ])
      (σ : Fin n → ℝ),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →
      M = U * Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ])) * phiConjTranspose φ U →
      AreUnitaryEquiv (phiConj φ M * M) (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) := by
    intro M U σ hU hM
    have hU_mul : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
      simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU
    set S : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ])
    have hphiS : phiConj φ S = S := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [S, Matrix.diagonal_apply_eq, phiConj_apply]
        have hcomm : (σ i : ℍ[ℝ]) * φ = φ * (σ i : ℍ[ℝ]) := by ext <;> simp <;> ring
        calc
          star φ * (σ i : ℍ[ℝ]) * φ = star φ * ((σ i : ℍ[ℝ]) * φ) := by rw [mul_assoc]
          _ = star φ * (φ * (σ i : ℍ[ℝ])) := by rw [hcomm]
          _ = (star φ * φ) * (σ i : ℍ[ℝ]) := by rw [← mul_assoc]
          _ = (σ i : ℍ[ℝ]) := by
                rw [star_mul_self_of_mem_unitQuaternions hunit, one_mul]
      · simp [S, hij]
    have hphiUT : phiConj φ (phiConjTranspose φ U) = Uᴴ := by
      rw [phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ]
    have hML : phiConj φ M * M =
        phiConj φ U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) * (phiConj φ U)ᴴ := by
      calc
        phiConj φ M * M
            = (phiConj φ U * phiConj φ S * phiConj φ (phiConjTranspose φ U)) *
                (U * S * phiConjTranspose φ U) := by
              rw [hM, phiConj_mul hunit, phiConj_mul hunit]
        _ = phiConj φ U * S * (Uᴴ * U) * S * phiConjTranspose φ U := by
              rw [hphiS, hphiUT]
              simp only [Matrix.mul_assoc]
        _ = phiConj φ U * (S * S) * (phiConj φ U)ᴴ := by
              rw [hU_mul.1, Matrix.mul_one, phiConj_conjTranspose]
              simp only [Matrix.mul_assoc]
        _ = phiConj φ U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) * (phiConj φ U)ᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hS_sq : (Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ]) * (σ i : ℍ[ℝ])) =
                  Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ]) :=
                congrArg Matrix.diagonal (funext fun i ↦ by rw [← Quaternion.coe_mul, sq])
              rw [hS_sq]
    exact AreUnitaryEquiv.symm ⟨phiConj φ U, phiConj_mem_unitary hunit hU, hML.symm⟩
  have hdiag_AR : ∀ (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (U : Matrix (Fin n) (Fin n) ℍ[ℝ])
      (σ : Fin n → ℝ),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →
      M = U * Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ])) * phiConjTranspose φ U →
      AreUnitaryEquiv (M * phiConj φ M) (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) := by
    intro M U σ hU hM
    have hphiU_H : (phiConj φ U)ᴴ = phiConjTranspose φ U := phiConj_conjTranspose φ U
    have hphiUT_phiU : phiConjTranspose φ U * phiConj φ U = 1 := by
      rw [← hphiU_H]
      simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using
        (phiConj_mem_unitary hunit hU).1
    set S : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ])
    have hphiS : phiConj φ S = S := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [S, Matrix.diagonal_apply_eq, phiConj_apply]
        have hcomm : (σ i : ℍ[ℝ]) * φ = φ * (σ i : ℍ[ℝ]) := by ext <;> simp <;> ring
        calc
          star φ * (σ i : ℍ[ℝ]) * φ = star φ * ((σ i : ℍ[ℝ]) * φ) := by rw [mul_assoc]
          _ = star φ * (φ * (σ i : ℍ[ℝ])) := by rw [hcomm]
          _ = (star φ * φ) * (σ i : ℍ[ℝ]) := by rw [← mul_assoc]
          _ = (σ i : ℍ[ℝ]) := by
                rw [star_mul_self_of_mem_unitQuaternions hunit, one_mul]
      · simp [S, hij]
    have hphiUT : phiConj φ (phiConjTranspose φ U) = Uᴴ := by
      rw [phiConjTranspose_def, phiConj_phiConj_of_mem_pure hφ]
    have hMR : M * phiConj φ M =
        U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) * Uᴴ := by
      calc
        M * phiConj φ M
            = (U * S * phiConjTranspose φ U) *
                (phiConj φ U * phiConj φ S * phiConj φ (phiConjTranspose φ U)) := by
              rw [hM, phiConj_mul hunit, phiConj_mul hunit]
        _ = U * S * (phiConjTranspose φ U * phiConj φ U) * S * Uᴴ := by
              rw [hphiS, hphiUT]
              simp only [Matrix.mul_assoc]
        _ = U * (S * S) * Uᴴ := by
              rw [hphiUT_phiU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ])) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hS_sq : (Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ]) * (σ i : ℍ[ℝ])) =
                  Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ]) :=
                congrArg Matrix.diagonal (funext fun i ↦ by rw [← Quaternion.coe_mul, sq])
              rw [hS_sq]
    exact AreUnitaryEquiv.symm ⟨U, hU, hMR.symm⟩
  have hfrom_diag : ∀ {U V : Matrix (Fin n) (Fin n) ℍ[ℝ]} {σ τ : Fin n → ℝ},
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →
      V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →
      (∀ i, 0 ≤ σ i) → (∀ i, 0 ≤ τ i) →
      A = U * Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ])) * phiConjTranspose φ U →
      B = V * Matrix.diagonal (fun i ↦ (τ i : ℍ[ℝ])) * phiConjTranspose φ V →
      AreUnitaryEquiv
        (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℍ[ℝ]))
        (Matrix.diagonal fun i ↦ ((τ i ^ 2 : ℝ) : ℍ[ℝ])) →
      AreUnitaryPhiCongruent φ A B := by
    intro U V σ τ hU hV hσ hτ hA_eq hB_eq hsq
    obtain ⟨π, hπ⟩ := exists_perm_of_unitaryEquiv_diag_sq hσ hτ hsq
    let P : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i j ↦ if π i = j then 1 else 0
    have hP_unit : P ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
      refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
      · simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single (π.symm i)]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hk
          have hki : π k ≠ i := fun h ↦ hk (π.symm_apply_eq.mpr h.symm).symm
          simp [hki]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single (π i)]
        · by_cases hij : i = j
          · subst hij; simp
          · have hpi : π j ≠ π i := π.injective.ne (Ne.symm hij)
            simp [hij, hpi]
        · intro k _ hk
          simp [Ne.symm hk]
        · intro h0; exact absurd (Finset.mem_univ _) h0
    have hP_phiUT : phiConjTranspose φ P = Pᴴ := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [P, phiConjTranspose_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      split_ifs with h
      · simp [star_mul_self_of_mem_unitQuaternions hunit]
      · simp
    have hP_diag : P * Matrix.diagonal (fun i ↦ (σ i : ℍ[ℝ])) * phiConjTranspose φ P =
        Matrix.diagonal fun i ↦ (τ i : ℍ[ℝ]) := by
      rw [hP_phiUT]
      refine Matrix.ext fun i j ↦ ?_
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (π i)]
      · rw [Finset.sum_eq_single (π i)]
        · simp only [↓reduceIte, one_mul]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, star_one, mul_one]
            exact congrArg (fun r : ℝ ↦ (r : ℍ[ℝ])) (hπ i).symm
          · have hpi : π j ≠ π i := π.injective.ne (Ne.symm hij)
            simp [hij, hpi]
        · intro k _ hk
          simp [Ne.symm hk]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro l _ hl
        simp [Ne.symm hl]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ]
    have h1 : AreUnitaryEquiv (leftScalarMul φ A)
        (leftScalarMul φ (Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ]))) :=
      ((areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ _ _).mp
        ⟨U, hU, hA_eq.symm⟩).symm
    have h2 : AreUnitaryEquiv
        (leftScalarMul φ (Matrix.diagonal fun i ↦ (σ i : ℍ[ℝ])))
        (leftScalarMul φ (Matrix.diagonal fun i ↦ (τ i : ℍ[ℝ]))) :=
      (areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ _ _).mp
        ⟨P, hP_unit, hP_diag⟩
    have h3 : AreUnitaryEquiv
        (leftScalarMul φ (Matrix.diagonal fun i ↦ (τ i : ℍ[ℝ])))
        (leftScalarMul φ B) :=
      (areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ _ _).mp
        ⟨V, hV, hB_eq.symm⟩
    exact h1.trans (h2.trans h3)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h245.1.mp
  tfae_have 4 → 5 := h245.2.mp
  tfae_have 5 → 2 := fun h ↦ h245.1.mpr (h245.2.mpr h)
  tfae_have 1 → 3 := h13
  tfae_have 3 → 6 := h367.1.mp
  tfae_have 6 → 7 := h367.2.mp
  tfae_have 7 → 3 := fun h ↦ h367.1.mpr (h367.2.mpr h)
  tfae_have 2 → 1 := by
    intro hAL_BL
    obtain ⟨U, σ, hU, hσ, hA_eq, _⟩ := autonneTakagi_of_isPhiHermitian hφ hA
    obtain ⟨V, τ, hV, hτ, hB_eq, _⟩ := autonneTakagi_of_isPhiHermitian hφ hB
    exact hfrom_diag hU hV hσ hτ hA_eq hB_eq
      ((hdiag_AL A U σ hU hA_eq).symm.trans (hAL_BL.trans (hdiag_AL B V τ hV hB_eq)))
  tfae_have 3 → 1 := by
    intro hAR_BR
    obtain ⟨U, σ, hU, hσ, hA_eq, _⟩ := autonneTakagi_of_isPhiHermitian hφ hA
    obtain ⟨V, τ, hV, hτ, hB_eq, _⟩ := autonneTakagi_of_isPhiHermitian hφ hB
    exact hfrom_diag hU hV hσ hτ hA_eq hB_eq
      ((hdiag_AR A U σ hU hA_eq).symm.trans (hAR_BR.trans (hdiag_AR B V τ hV hB_eq)))
  tfae_finish

end Theorem8181

/-! ### Polynomial criterion, $\phi$-similar $\phi$-Hermitian matrices, and $\phi$-HSH form -/

section PhiHSHDecomposition

/-- Lemma (line 1352): if $\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$ is $\phi$-conjugate
normal (`IsPhiConjugateNormal φ A`), then there exists a real-coefficient polynomial
$Q \in \mathbb{R}[X]$ of degree at most $2n - 1$ such that
$(A \overline{A}^{\phi})^* = Q(A \overline{A}^{\phi})$. -/
theorem exists_real_poly_phiConjTranspose_mul_eq {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiConjugateNormal φ A) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 2 * n - 1 ∧
      (A * phiConj φ A)ᴴ = Polynomial.aeval (A * phiConj φ A) Q :=
  (isStarNormal_iff_exists_real_poly_conjTranspose_eq (A * phiConj φ A)).mp
    (isStarNormal_phiConj_mul_of_isPhiConjugateNormal hφ hA).2

/-- Proposition (line 1382): if $\phi \in \mathbb{S}$ and two $\phi$-Hermitian matrices
$A, B \in M_n(\mathbb{H})$ are $\phi$-similar (`ArePhiSimilar φ A B`), then they are unitarily
$\phi$-congruent (`AreUnitaryPhiCongruent φ A B`). -/
theorem areUnitaryPhiCongruent_of_isPhiHermitian_of_arePhiSimilar {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A B : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiHermitian φ A) (hB : IsPhiHermitian φ B)
    (hsim : ArePhiSimilar φ A B) :
    AreUnitaryPhiCongruent φ A B := by
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hAR_norm : IsStarNormal (A * phiConj φ A) :=
    (isStarNormal_phiConj_mul_of_isPhiConjugateNormal hφ (hA.isPhiConjugateNormal hφ)).2
  have hBR_norm : IsStarNormal (B * phiConj φ B) :=
    (isStarNormal_phiConj_mul_of_isPhiConjugateNormal hφ (hB.isPhiConjugateNormal hφ)).2
  obtain ⟨P, Q, hPQ, hQP, hPAQ⟩ := hsim
  have hsim_AR : AreQuatSimilar (A * phiConj φ A) (B * phiConj φ B) := by
    refine ⟨P, Q, hPQ, hQP, ?_⟩
    have hphi_PAQ : phiConj φ P * phiConj φ A * phiConj φ (phiConj φ Q) = phiConj φ B := by
      rw [← hPAQ, phiConj_mul hunit, phiConj_mul hunit]
    rw [phiConj_phiConj_of_mem_pure hφ] at hphi_PAQ
    calc
      P * (A * phiConj φ A) * Q
          = P * A * 1 * phiConj φ A * Q := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * A * (phiConj φ Q * phiConj φ P) * phiConj φ A * Q := by
            rw [(phiConj_inv hunit hPQ hQP).2]
      _ = (P * A * phiConj φ Q) * (phiConj φ P * phiConj φ A * Q) := by
            simp only [Matrix.mul_assoc]
      _ = B * phiConj φ B := by rw [hPAQ, hphi_PAQ]
  have heq_AR : AreUnitaryEquiv (A * phiConj φ A) (B * phiConj φ B) :=
    hsim_AR.areUnitaryEquiv_of_isStarNormal hAR_norm hBR_norm
  exact ((tfae_areUnitaryPhiCongruent_of_isPhiHermitian hφ hA hB).out 1 3).mpr heq_AR

/-- Definition (line 1394): $A = S + K$ is the $\phi$-HSH decomposition of $A \in M_n(\mathbb{H})$
if $S$ is $\phi$-Hermitian and $K$ is skew $\phi$-Hermitian. -/
@[nolint defsWithUnderscore]
def IsPhiHSHDecomposition {n : Type*} (φ : ℍ[ℝ]) (A S K : Matrix n n ℍ[ℝ]) : Prop :=
  IsPhiHermitian φ S ∧ IsSkewPhiHermitian φ K ∧ A = S + K

/-- Defining formula for `IsPhiHSHDecomposition`. -/
theorem isPhiHSHDecomposition_def {n : Type*} (φ : ℍ[ℝ]) (A S K : Matrix n n ℍ[ℝ]) :
    IsPhiHSHDecomposition φ A S K =
      (IsPhiHermitian φ S ∧ IsSkewPhiHermitian φ K ∧ A = S + K) := by rfl

@[simp, grind =]
theorem isPhiHSHDecomposition_iff {n : Type*} (φ : ℍ[ℝ]) (A S K : Matrix n n ℍ[ℝ]) :
    IsPhiHSHDecomposition φ A S K ↔
      IsPhiHermitian φ S ∧ IsSkewPhiHermitian φ K ∧ A = S + K := Iff.rfl

/-- For $\phi \in \mathbb{S}$, `(phiHermitianPart φ A, skewPhiHermitianPart φ A)` is a
$\phi$-HSH decomposition of `A`. -/
theorem isPhiHSHDecomposition_parts {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix n n ℍ[ℝ]) :
    IsPhiHSHDecomposition φ A (phiHermitianPart φ A) (skewPhiHermitianPart φ A) :=
  ⟨isPhiHermitian_phiHermitianPart hφ A, isSkewPhiHermitian_skewPhiHermitianPart hφ A,
    (phiHermitianPart_add_skewPhiHermitianPart φ A).symm⟩

/-- Uniqueness of the $\phi$-HSH decomposition: any $\phi$-HSH decomposition $A = S + K$ has
$S = \text{phiHermitianPart } \phi\ A$ and $K = \text{skewPhiHermitianPart } \phi\ A$. -/
theorem isPhiHSHDecomposition_unique {n : Type*} {φ : ℍ[ℝ]} {A S K : Matrix n n ℍ[ℝ]}
    (h : IsPhiHSHDecomposition φ A S K) :
    S = phiHermitianPart φ A ∧ K = skewPhiHermitianPart φ A := by
  obtain ⟨hS, hK, rfl⟩ := h
  have hstar : phiConjTranspose φ (S + K) = S - K := by
    rw [phiConjTranspose_add, ← hS, neg_eq_iff_eq_neg.mp hK.symm, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [phiHermitianPart_def, hstar]
    have hadd : (S + K) + (S - K) = (2 : ℝ) • S := by
      rw [add_add_sub_cancel, ← two_smul ℝ S]
    rw [hadd, smul_smul]
    norm_num
  · rw [skewPhiHermitianPart_def, hstar]
    have hsub : (S + K) - (S - K) = (2 : ℝ) • K := by
      rw [add_sub_sub_cancel, ← two_smul ℝ K]
    rw [hsub, smul_smul]
    norm_num

/-- Theorem (line 1397, part 1): for $\phi \in \mathbb{S}$ and $A \in M_n(\mathbb{H})$ with
$\phi$-HSH decomposition $A = S + K$ (`S = phiHermitianPart φ A`, `K = skewPhiHermitianPart φ A`),
$A$ is $\phi$-conjugate normal if and only if $S \overline{K}^{\phi} = K \overline{S}^{\phi}$. -/
theorem isPhiConjugateNormal_iff_phiHermitianPart_comm {n : Type*} [Fintype n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions) (A : Matrix n n ℍ[ℝ]) :
    let S := phiHermitianPart φ A
    let K := skewPhiHermitianPart φ A
    IsPhiConjugateNormal φ A ↔ S * phiConj φ K = K * phiConj φ S := by
  intro S K
  have hA : S + K = A := phiHermitianPart_add_skewPhiHermitianPart φ A
  have hS : IsPhiHermitian φ S := isPhiHermitian_phiHermitianPart hφ A
  have hK : IsSkewPhiHermitian φ K := isSkewPhiHermitian_skewPhiHermitianPart hφ A
  have hS_star : Sᴴ = phiConj φ S :=
    ((isPhiHermitian_iff_phiConj_eq_conjTranspose φ S).mp hS).symm
  have hK_star : Kᴴ = -phiConj φ K :=
    neg_eq_iff_eq_neg.mp ((isSkewPhiHermitian_iff_phiConj_eq_neg_conjTranspose φ K).mp hK).symm
  have hS_phiStar : phiConjTranspose φ S = S := hS.symm
  have hK_phiStar : phiConjTranspose φ K = -K := neg_eq_iff_eq_neg.mp hK.symm
  have hLHS : phiConj φ (Aᴴ * A) =
      S * phiConj φ S + S * phiConj φ K - K * phiConj φ S - K * phiConj φ K := by
    rw [← hA, Matrix.conjTranspose_add, phiConj_mul hφ.1, phiConj_add, phiConj_add,
      ← phiConjTranspose_def, ← phiConjTranspose_def, hS_phiStar, hK_phiStar,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul]
    abel
  have hRHS : A * Aᴴ =
      S * phiConj φ S - S * phiConj φ K + K * phiConj φ S - K * phiConj φ K := by
    rw [← hA, Matrix.conjTranspose_add, hS_star, hK_star, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg]
    abel
  rw [isPhiConjugateNormal_iff, hLHS, hRHS]
  constructor
  · intro heq
    have hdiff : S * phiConj φ K - K * phiConj φ S = -(S * phiConj φ K - K * phiConj φ S) := by
      have h1 : (S * phiConj φ S + S * phiConj φ K - K * phiConj φ S - K * phiConj φ K) -
          (S * phiConj φ S - K * phiConj φ K) =
          (S * phiConj φ S - S * phiConj φ K + K * phiConj φ S - K * phiConj φ K) -
          (S * phiConj φ S - K * phiConj φ K) := by rw [heq]
      have h2 : S * phiConj φ K - K * phiConj φ S = -S * phiConj φ K + K * phiConj φ S := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
      calc
        S * phiConj φ K - K * phiConj φ S = -S * phiConj φ K + K * phiConj φ S := h2
        _ = -(S * phiConj φ K) + K * phiConj φ S := by rw [Matrix.neg_mul]
        _ = -(S * phiConj φ K - K * phiConj φ S) := by rw [sub_eq_add_neg, neg_add, neg_neg]
    have htwo : (2 : ℝ) • (S * phiConj φ K - K * phiConj φ S) = 0 := by
      rw [two_smul]
      nth_rw 2 [hdiff]
      exact add_neg_cancel _
    have hzero : S * phiConj φ K - K * phiConj φ S = 0 := by
      have h3 := congrArg (((2 : ℝ)⁻¹ : ℝ) • ·) htwo
      rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul, smul_zero] at h3
      exact h3
    exact sub_eq_zero.mp hzero
  · intro hcomm
    rw [hcomm]
    abel

/-- Theorem (line 1397, part 2): the commutation relation
$S \overline{K}^{\phi} = K \overline{S}^{\phi}$ is preserved under unitary $\phi$-congruence
($S_1 = U^* S \overline{U}^{\phi}$, $K_1 = U^* K \overline{U}^{\phi}$ for
$U \in \mathrm{U}_n(\mathbb{H})$). -/
theorem phiHermitianPart_comm_of_areUnitaryPhiCongruent {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ pureUnitQuaternions) {S K U : Matrix n n ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ]))
    (hcomm : S * phiConj φ K = K * phiConj φ S) :
    let S₁ := Uᴴ * S * phiConj φ U
    let K₁ := Uᴴ * K * phiConj φ U
    S₁ * phiConj φ K₁ = K₁ * phiConj φ S₁ := by
  intro S₁ K₁
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hphi_S₁ : phiConj φ S₁ = phiConjTranspose φ U * phiConj φ S * U := by
    dsimp only [S₁]
    rw [phiConj_mul hunit, phiConj_mul hunit, ← phiConjTranspose_def,
      phiConj_phiConj_of_mem_pure hφ]
  have hphi_K₁ : phiConj φ K₁ = phiConjTranspose φ U * phiConj φ K * U := by
    dsimp only [K₁]
    rw [phiConj_mul hunit, phiConj_mul hunit, ← phiConjTranspose_def,
      phiConj_phiConj_of_mem_pure hφ]
  have hphiU_H : (phiConj φ U)ᴴ = phiConjTranspose φ U := phiConj_conjTranspose φ U
  have hphiU_phiUT : phiConj φ U * phiConjTranspose φ U = 1 := by
    rw [← hphiU_H]
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using
      (phiConj_mem_unitary hunit hU).2
  calc
    S₁ * phiConj φ K₁
        = (Uᴴ * S * phiConj φ U) * (phiConjTranspose φ U * phiConj φ K * U) := by
          rw [hphi_K₁]
    _ = Uᴴ * S * (phiConj φ U * phiConjTranspose φ U) * phiConj φ K * U := by
          simp only [Matrix.mul_assoc]
    _ = Uᴴ * (S * phiConj φ K) * U := by
          rw [hphiU_phiUT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Uᴴ * (K * phiConj φ S) * U := by rw [hcomm]
    _ = Uᴴ * K * (phiConj φ U * phiConjTranspose φ U) * phiConj φ S * U := by
          rw [hphiU_phiUT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (Uᴴ * K * phiConj φ U) * (phiConjTranspose φ U * phiConj φ S * U) := by
          simp only [Matrix.mul_assoc]
    _ = K₁ * phiConj φ S₁ := by rw [hphi_S₁]

/-- Theorem 4.14: for $\phi \in \mathbb{S}$ and quaternionic matrices
$A, B \in M_n(\mathbb{H})$ with $\phi$-HSH decompositions $A = S_1 + K_1$ and $B = S_2 + K_2$,
the following three statements are equivalent:
(1) $A$ and $B$ are unitarily $\phi$-congruent;
(2) $\{S_1, K_1\}$ and $\{S_2, K_2\}$ are unitarily $\phi$-congruent;
(3) $\{S_1, K_1\}$ and $\{S_2, K_2\}$ are $\phi$-similar. -/
theorem tfae_areUnitaryPhiCongruent_phiHSH {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    let S₁ := phiHermitianPart φ A
    let K₁ := skewPhiHermitianPart φ A
    let S₂ := phiHermitianPart φ B
    let K₂ := skewPhiHermitianPart φ B
    List.TFAE [
      AreUnitaryPhiCongruent φ A B,
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
        U * S₁ * phiConjTranspose φ U = S₂ ∧ U * K₁ * phiConjTranspose φ U = K₂,
      ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        P * Q = 1 ∧ Q * P = 1 ∧ P * S₁ * phiConj φ Q = S₂ ∧ P * K₁ * phiConj φ Q = K₂
    ] := by
  intro S₁ K₁ S₂ K₂
  have hunit : φ ∈ unitQuaternions := hφ.1
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hsq : φ * φ = -1 := by simpa [sq] using sq_eq_neg_one_of_mem_pureUnitQuaternions hφ
  have hA : S₁ + K₁ = A := phiHermitianPart_add_skewPhiHermitianPart φ A
  have hB : S₂ + K₂ = B := phiHermitianPart_add_skewPhiHermitianPart φ B
  have hS₁ : IsPhiHermitian φ S₁ := isPhiHermitian_phiHermitianPart hφ A
  have hK₁ : IsSkewPhiHermitian φ K₁ := isSkewPhiHermitian_skewPhiHermitianPart hφ A
  have hS₂ : IsPhiHermitian φ S₂ := isPhiHermitian_phiHermitianPart hφ B
  have hK₂ : IsSkewPhiHermitian φ K₂ := isSkewPhiHermitian_skewPhiHermitianPart hφ B
  tfae_have 1 → 2 := by
    rintro ⟨U, hU, rfl⟩
    have hU_phiStar : phiConjTranspose φ (U * A * phiConjTranspose φ U) =
        U * phiConjTranspose φ A * phiConjTranspose φ U := by
      rw [phiConjTranspose_mul hunit, phiConjTranspose_mul hunit,
        phiConjTranspose_phiConjTranspose_of_mem_pure hφ, Matrix.mul_assoc]
    refine ⟨U, hU, ?_, ?_⟩
    · dsimp only [S₁, S₂]
      rw [phiHermitianPart_def, phiHermitianPart_def, hU_phiStar, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul]
    · dsimp only [K₁, K₂]
      rw [skewPhiHermitianPart_def, skewPhiHermitianPart_def, hU_phiStar, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  tfae_have 2 → 3 := by
    rintro ⟨U, hU, hS, hK⟩
    have hU_mul : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
      simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hU
    refine ⟨U, Uᴴ, hU_mul.2, hU_mul.1, ?_, ?_⟩
    · rwa [phiConjTranspose_def] at hS
    · rwa [phiConjTranspose_def] at hK
  tfae_have 3 → 1 := by
    rintro ⟨P, Q, hPQ, hQP, hPS, hPK⟩
    have hleft_assoc : ∀ (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]),
        leftScalarMul φ (X * Y) = leftScalarMul φ X * Y := fun X Y ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [leftScalarMul_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have hleft_mul : ∀ (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]),
        leftScalarMul φ (X * Y) = phiConj φ X * leftScalarMul φ Y := fun X Y ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [leftScalarMul_apply, Matrix.mul_apply, phiConj_apply, Finset.mul_sum, hstar]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      symm
      calc
        (-φ * X i k * φ) * (φ * Y k j)
            = -φ * X i k * (φ * φ) * Y k j := by simp only [neg_mul, mul_assoc]
        _ = -φ * X i k * (-1) * Y k j := by rw [hsq]
        _ = φ * (X i k * Y k j) := by
          simp only [neg_mul, mul_neg, one_mul, neg_neg, mul_assoc]
    have hPAQ : P * A * phiConj φ Q = B := by
      rw [← hA, ← hB, Matrix.mul_add, Matrix.add_mul, hPS, hPK]
    have hPA_star_Q : P * phiConjTranspose φ A * phiConj φ Q = phiConjTranspose φ B := by
      have hA_phiStar : phiConjTranspose φ A = S₁ - K₁ := by
        rw [← hA, phiConjTranspose_add, ← hS₁, neg_eq_iff_eq_neg.mp hK₁.symm, sub_eq_add_neg]
      have hB_phiStar : phiConjTranspose φ B = S₂ - K₂ := by
        rw [← hB, phiConjTranspose_add, ← hS₂, neg_eq_iff_eq_neg.mp hK₂.symm, sub_eq_add_neg]
      rw [hA_phiStar, hB_phiStar, Matrix.mul_sub, Matrix.sub_mul, hPS, hPK]
    have hleft_phiStar : ∀ M : Matrix (Fin n) (Fin n) ℍ[ℝ],
        leftScalarMul φ (phiConjTranspose φ M) = -(leftScalarMul φ M)ᴴ := fun M ↦ by
      refine Matrix.ext fun i j ↦ ?_
      simp only [leftScalarMul_apply, phiConjTranspose_apply, Matrix.conjTranspose_apply,
        Matrix.neg_apply, star_mul, hstar]
      calc
        φ * (-φ * star (M j i) * φ) = (φ * (-φ)) * star (M j i) * φ := by simp only [mul_assoc]
        _ = star (M j i) * φ := by
              have h1 : φ * (-φ) = 1 := by
                rw [← hstar]
                exact mul_star_self_of_mem_unitQuaternions hunit
              rw [h1, one_mul]
        _ = -(star (M j i) * (-φ)) := by simp only [mul_neg, neg_neg]
    have hsim_gen : ∀ (M N : Matrix (Fin n) (Fin n) ℍ[ℝ]),
        P * M * phiConj φ Q = N →
        phiConj φ P * leftScalarMul φ M * phiConj φ Q = leftScalarMul φ N := fun M N hMN ↦ by
      have h1 : leftScalarMul φ ((P * M) * phiConj φ Q) = leftScalarMul φ N :=
        congrArg (leftScalarMul φ) hMN
      rwa [hleft_assoc (P * M) (phiConj φ Q), hleft_mul P M] at h1
    have hsim_A : phiConj φ P * leftScalarMul φ A * phiConj φ Q = leftScalarMul φ B :=
      hsim_gen A B hPAQ
    have hsim_A_star :
        phiConj φ P * (leftScalarMul φ A)ᴴ * phiConj φ Q = (leftScalarMul φ B)ᴴ := by
      have h1 := hsim_gen (phiConjTranspose φ A) (phiConjTranspose φ B) hPA_star_Q
      rw [hleft_phiStar A, hleft_phiStar B, Matrix.mul_neg, Matrix.neg_mul] at h1
      exact neg_injective h1
    obtain ⟨hPQ', hQP'⟩ := phiConj_inv hunit hPQ hQP
    have heq_phi : AreUnitaryEquiv (leftScalarMul φ A) (leftScalarMul φ B) :=
      (areUnitaryEquiv_iff_star_pair_similar _ _).1.mpr
        ((areUnitaryEquiv_iff_star_pair_similar _ _).2.mpr
          ⟨phiConj φ P, phiConj φ Q, hPQ', hQP', hsim_A, hsim_A_star⟩)
    exact (areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ A B).mpr heq_phi
  tfae_finish

end PhiHSHDecomposition

end Papers.arxiv_2609_22825
