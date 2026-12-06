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
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.SVD
public import TauCeti.Analysis.Quaternion.UnitaryMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Unitary Equivalence Criteria for Complex and Quaternionic Matrices

This module formalizes Section 2 (lines 151–556) of Cailing Yao, Bingzhe Hou, and
Yue Xin, *The $\phi$-conjugation of quaternionic matrices and generalized Autonne-Takagi
factorization* (`arXiv:2609.22825`). Quaternionic Schur triangularization and normal
diagonalization (Section 3, lines 614–647) are formalized in
`Papers.arxiv_2609_22825.SchurAndNormal`.

## Main declarations

* `complex_unitaryEquiv_iff_star_pair_similar`: Proposition 2.1 (`\cite{Kh2003}`),
  characterizing unitary equivalence of complex matrices $A, B \in M_n(\mathbb{C})$ via unitary
  equivalence or similarity of $\{A, A^*\}$ and $\{B, B^*\}$.
* `areUnitaryEquiv_iff_star_pair_similar`, `areUnitaryEquiv_iff_star_pair_similar_general`:
  Theorem 2.2, characterizing unitary equivalence of quaternionic matrices
  $A, B \in M_n(\mathbb{H})$ via simultaneous similarity of $\{A, A^*\}$ and $\{B, B^*\}$.
* `exists_real_poly_eval_eq_star`: Lemma 2.3, constructing a real polynomial
  $p \in \mathbb{R}[X]$ of degree at most $2n - 1$ satisfying $p(\lambda_i) = \overline{\lambda_i}$
  for given $\lambda_1, \dots, \lambda_n \in \mathbb{C}$.
* `isStarNormal_iff_exists_real_poly_conjTranspose_eq`: Proposition 2.4,
  characterizing normal quaternionic matrices by $A^* = p(A)$ for $p \in \mathbb{R}[X]$ of
  degree at most $2n - 1$.
* `AreQuatSimilar.areUnitaryEquiv_of_isStarNormal`: Corollary 2.5, similar normal
  quaternionic matrices are unitarily equivalent.
* `areUnitaryEquiv_iff_hermitian_skewHermitian_pair_similar`: Theorem 2.6,
  characterizing unitary equivalence of $A, B \in M_n(\mathbb{H})$ via simultaneous similarity of
  their Hermitian and skew-Hermitian parts $\{H_1, H_2\}$ and $\{G_1, G_2\}$.

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 2 (lines 151–556): Proposition 2.1, Theorem 2.2,
    Lemma 2.3, Proposition 2.4, Corollary 2.5, and
    Theorem 2.6.
-/

public section

open scoped Quaternion Matrix ComplexOrder

namespace Papers.arxiv_2609_22825

/-! ### Auxiliary lemmas for polynomial evaluation and reindexing -/

section Helpers

private theorem complex_mem_unitary_of_conjTranspose_mul_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] {U : Matrix n n ℂ} (h : Uᴴ * U = 1) :
    U ∈ unitary (Matrix n n ℂ) := by
  rw [mem_unitary_iff_conjTranspose_mul]
  exact ⟨h, complex_mul_eq_one_comm h⟩

private theorem aeval_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {P Q : Matrix n n ℍ[ℝ]} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (p : Polynomial ℝ) :
    Polynomial.aeval (P * A * Q) p = P * Polynomial.aeval A p * Q := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul]
    congr 1
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPQ]
    | succ k ih =>
      calc
        (P * A * Q) ^ (k + 1) = (P * A * Q) ^ k * (P * A * Q) := pow_succ _ k
        _ = (P * A ^ k * Q) * (P * A * Q) := by rw [ih]
        _ = P * A ^ k * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
        _ = P * (A ^ k * A) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * A ^ (k + 1) * Q := by rw [pow_succ]

private theorem coeComplex_pow_quat (z : ℂ) (k : ℕ) :
    ((z : ℂ) : ℍ[ℝ]) ^ k = ((z ^ k : ℂ) : ℍ[ℝ]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext <;> simp

private theorem aeval_diagonal_coeComplex {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ])) p =
      Matrix.diagonal fun i ↦ ((Polynomial.aeval (d i) p : ℂ) : ℍ[ℝ]) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Matrix.diagonal_add]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, coeComplex_pow_quat]
      ext <;> simp
    · simp [hij]

private theorem conjTranspose_eq_aeval_of_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} {d : n → ℂ} {p : Polynomial ℝ}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ]))
    (hUAU : U * A * Uᴴ = Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]))
    (hp : ∀ i, Polynomial.aeval (d i) p = star (d i)) :
    Aᴴ = Polynomial.aeval A p := by
  rw [mem_unitary_iff_conjTranspose_mul] at hU
  set D : Matrix n n ℍ[ℝ] := Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ])
  have hA_eq : A = Uᴴ * D * U := by
    calc
      A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * D * U := by rw [hUAU]
  have hD_star : Dᴴ = Matrix.diagonal fun i ↦ ((Polynomial.aeval (d i) p : ℂ) : ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply_eq, Pi.star_def, hp]
      ext <;> simp
    · simp [D, hij, Ne.symm hij]
  calc
    Aᴴ = (Uᴴ * D * U)ᴴ := by rw [hA_eq]
    _ = Uᴴ * Dᴴ * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Uᴴ * Polynomial.aeval D p * U := by rw [hD_star, ← aeval_diagonal_coeComplex]
    _ = Polynomial.aeval (Uᴴ * D * U) p := (aeval_conj_of_mul_eq_one D hU.1 hU.2 p).symm
    _ = Polynomial.aeval A p := by rw [← hA_eq]

private theorem aeval_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (p : Polynomial ℝ) :
    Polynomial.aeval A p * A = A * Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, Matrix.add_mul, Matrix.mul_add, ihp, ihq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul]
    congr 1
    exact (pow_succ A k).symm.trans (pow_succ' A k)

private theorem reindex_one_quat {m n : Type*} [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    Matrix.reindex e e (1 : Matrix m m ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.symm.injective.ne hij]

private theorem reindex_conjTranspose_quat {m n : Type*} (e₁ : m ≃ n) (e₂ : m ≃ n)
    (A : Matrix m m ℍ[ℝ]) :
    (Matrix.reindex e₁ e₂ A)ᴴ = Matrix.reindex e₂ e₁ Aᴴ :=
  Matrix.ext fun _ _ ↦ rfl

private theorem reindex_mul_quat {m n : Type*} [Fintype m] [Fintype n]
    (e₁ e₂ e₃ : m ≃ n) (A B : Matrix m m ℍ[ℝ]) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) :=
  Matrix.ext fun i j ↦ e₂.symm.sum_comp fun k ↦ A (e₁.symm i) k * B k (e₃.symm j)

private theorem reindex_symm_reindex_quat {m n : Type*} (e : m ≃ n) (A : Matrix m m ℍ[ℝ]) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
  refine Matrix.ext fun _ _ ↦ ?_
  simp

end Helpers

/-! ### Proposition 2.1 and Theorem 2.2: Simultaneous similarity of
$\{A, A^*\}$ and $\{B, B^*\}$ -/

section UnitaryEquivStarPair

/-- Proposition 2.1 (`\cite{Kh2003}`): for any two complex matrices
$A, B \in M_n(\mathbb{C})$, the following are equivalent:
(1) $A$ and $B$ are unitarily equivalent;
(2) $\{A, A^*\}$ and $\{B, B^*\}$ are unitarily equivalent;
(3) $\{A, A^*\}$ and $\{B, B^*\}$ are similar. -/
theorem complex_unitaryEquiv_iff_star_pair_similar {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    ((∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B) ↔
        (∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ)) ∧
      ((∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ) ↔
        ∃ P Q : Matrix n n ℂ, P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B ∧ P * Aᴴ * Q = Bᴴ) := by
  have h12 : (∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B) ↔
      (∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ) := by
    refine ⟨?_, fun ⟨U, hU, hAB, _⟩ ↦ ⟨U, hU, hAB⟩⟩
    rintro ⟨U, hU, hAB⟩
    refine ⟨U, hU, hAB, ?_⟩
    calc
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Bᴴ := by rw [hAB]
  have h23 : (∃ U ∈ unitary (Matrix n n ℂ), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ) ↔
      ∃ P Q : Matrix n n ℂ, P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B ∧ P * Aᴴ * Q = Bᴴ := by
    constructor
    · rintro ⟨U, hU, hAB, hAB'⟩
      rw [mem_unitary_iff_conjTranspose_mul] at hU
      exact ⟨U, Uᴴ, hU.2, hU.1, hAB, hAB'⟩
    · rintro ⟨P, Q, hPQ, hQP, hPAQ, hPA'Q⟩
      rw [← h12]
      have hPQ' : Qᴴ * Pᴴ = 1 := by
        calc
          Qᴴ * Pᴴ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
          _ = 1 := by rw [hPQ, Matrix.conjTranspose_one]
      have hQP' : Pᴴ * Qᴴ = 1 := by
        calc
          Pᴴ * Qᴴ = (Q * P)ᴴ := (Matrix.conjTranspose_mul Q P).symm
          _ = 1 := by rw [hQP, Matrix.conjTranspose_one]
      have hcommM : (Pᴴ * P) * A = A * (Pᴴ * P) := by
        have h1 : Qᴴ * Aᴴ * Pᴴ = P * Aᴴ * Q := by
          calc
            Qᴴ * Aᴴ * Pᴴ = (P * A * Q)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = Bᴴ := by rw [hPAQ]
            _ = P * Aᴴ * Q := hPA'Q.symm
        have h2 : Aᴴ * (Pᴴ * P) = (Pᴴ * P) * Aᴴ := by
          calc
            Aᴴ * (Pᴴ * P) = (Pᴴ * Qᴴ) * Aᴴ * (Pᴴ * P) := by rw [hQP', Matrix.one_mul]
            _ = Pᴴ * (Qᴴ * Aᴴ * Pᴴ) * P := by simp only [Matrix.mul_assoc]
            _ = Pᴴ * (P * Aᴴ * Q) * P := by rw [h1]
            _ = (Pᴴ * P) * Aᴴ * (Q * P) := by simp only [Matrix.mul_assoc]
            _ = (Pᴴ * P) * Aᴴ := by rw [hQP, Matrix.mul_one]
        calc
          (Pᴴ * P) * A = (Aᴴ * (Pᴴ * P))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          _ = ((Pᴴ * P) * Aᴴ)ᴴ := by rw [h2]
          _ = A * (Pᴴ * P) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      set M : Matrix n n ℂ := Pᴴ * P
      have hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self P
      let V : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
      have hV_unit : V ∈ unitary (Matrix n n ℂ) := hM.eigenvectorUnitary.property
      rw [mem_unitary_iff_conjTranspose_mul] at hV_unit
      let d : n → ℝ := hM.eigenvalues
      have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ Matrix.eigenvalues_conjTranspose_mul_self_nonneg P i
      have hM_spec : M = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ := by
        simpa [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hM.spectral_theorem
      have hMQQ' : M * (Q * Qᴴ) = 1 := by
        calc
          (Pᴴ * P) * (Q * Qᴴ) = Pᴴ * (P * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
          _ = Pᴴ * Qᴴ := by rw [hPQ, Matrix.mul_one]
          _ = 1 := hQP'
      have hd_ne_zero : ∀ i, d i ≠ 0 := by
        intro i hdi
        have hdiag_inv :
            Matrix.diagonal (fun j ↦ (d j : ℂ)) * (Vᴴ * (Q * Qᴴ) * V) = 1 := by
          calc
            Matrix.diagonal (fun j ↦ (d j : ℂ)) * (Vᴴ * (Q * Qᴴ) * V)
                = (Vᴴ * V) * Matrix.diagonal (fun j ↦ (d j : ℂ)) * (Vᴴ * (Q * Qᴴ) * V) := by
              rw [hV_unit.1, Matrix.one_mul]
            _ = Vᴴ * (V * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Vᴴ) * (Q * Qᴴ) * V := by
              simp only [Matrix.mul_assoc]
            _ = Vᴴ * (M * (Q * Qᴴ)) * V := by rw [← hM_spec]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hMQQ', Matrix.mul_one, hV_unit.1]
        have h10 : (Matrix.diagonal (fun j ↦ (d j : ℂ)) * (Vᴴ * (Q * Qᴴ) * V)) i i = 1 := by
          rw [hdiag_inv, Matrix.one_apply_eq]
        simp only [Matrix.diagonal_mul, hdi, Complex.ofReal_zero, zero_mul] at h10
        exact zero_ne_one h10
      have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_le_of_ne (hd_nonneg i) (Ne.symm (hd_ne_zero i))
      let s : n → ℝ := fun i ↦ Real.sqrt (d i)
      have hs_sq : ∀ i, s i * s i = d i := fun i ↦ Real.mul_self_sqrt (hd_nonneg i)
      have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hd_pos i)).ne'
      let H : Matrix n n ℂ := V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ
      let Hinv : Matrix n n ℂ := V * Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * Vᴴ
      have hHH : H * H = M := by
        have hdiag : Matrix.diagonal (fun i ↦ (s i : ℂ)) * Matrix.diagonal (fun i ↦ (s i : ℂ)) =
            Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
          rw [Matrix.diagonal_mul_diagonal]
          refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
          rw [← Complex.ofReal_mul, hs_sq i]
        calc
          H * H = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) * (Vᴴ * V)) *
              Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ := by simp only [H, Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) *
              Matrix.diagonal (fun i ↦ (s i : ℂ))) * Vᴴ := by
            rw [hV_unit.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = M := by rw [hdiag, ← hM_spec]
      have hH_Hinv : H * Hinv = 1 := by
        have hdiag : Matrix.diagonal (fun i ↦ (s i : ℂ)) *
            Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          refine Matrix.ext fun i j ↦ ?_
          by_cases hij : i = j
          · subst hij
            simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hs_ne i)]
          · simp [hij]
        calc
          H * Hinv = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) * (Vᴴ * V)) *
              Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * Vᴴ := by
            simp only [H, Hinv, Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) *
              Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ))) * Vᴴ := by
            rw [hV_unit.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hdiag, Matrix.mul_one, hV_unit.2]
      have hHinv_H : Hinv * H = 1 := by
        calc
          Hinv * H = V * Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ := by
            simp only [H, Hinv, Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) *
              Matrix.diagonal (fun i ↦ (s i : ℂ))) * Vᴴ := by
            rw [hV_unit.1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
          _ = V * 1 * Vᴴ := by
            congr 2
            refine Matrix.ext fun i j ↦ ?_
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
                Matrix.one_apply_eq]
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (hs_ne i),
                Complex.ofReal_one]
            · simp [hij]
          _ = 1 := by rw [Matrix.mul_one, hV_unit.2]
      have hHinv_herm : Hinvᴴ = Hinv := by
        simp only [Hinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Pi.star_def, map_inv₀, Complex.star_def,
          Complex.conj_ofReal, Matrix.mul_assoc]
      have hHA : H * A = A * H := by
        let A' : Matrix n n ℂ := Vᴴ * A * V
        have hDA' : Matrix.diagonal (fun i ↦ (d i : ℂ)) * A' =
            A' * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
          calc
            Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᴴ * A * V)
                = (Vᴴ * V) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᴴ * A * V) := by
              rw [hV_unit.1, Matrix.one_mul]
            _ = Vᴴ * (M * A) * V := by rw [hM_spec]; simp only [Matrix.mul_assoc]
            _ = Vᴴ * (A * M) * V := by rw [hcommM]
            _ = (Vᴴ * A * V) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᴴ * V) := by
              rw [hM_spec]; simp only [Matrix.mul_assoc]
            _ = A' * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
              rw [hV_unit.1, Matrix.mul_one]
        have hsA' : Matrix.diagonal (fun i ↦ (s i : ℂ)) * A' =
            A' * Matrix.diagonal (fun i ↦ (s i : ℂ)) := by
          refine Matrix.ext fun i j ↦ ?_
          have hij := congr_fun₂ hDA' i j
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
          by_cases hAij : A' i j = 0
          · simp [hAij]
          · have hd_eq : (d i : ℂ) = (d j : ℂ) :=
              mul_right_cancel₀ hAij (hij.trans (mul_comm _ _))
            have hd_eq_r : d i = d j := Complex.ofReal_injective hd_eq
            simp only [s, hd_eq_r]
            exact mul_comm _ _
        calc
          H * A = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) * A') * Vᴴ := by
            simp only [H, A', Matrix.mul_assoc]
            rw [hV_unit.2, Matrix.mul_one]
          _ = V * (A' * Matrix.diagonal (fun i ↦ (s i : ℂ))) * Vᴴ := by rw [hsA']
          _ = 1 * (A * H) := by
            simp only [H, A', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc V, hV_unit.2]
          _ = A * H := Matrix.one_mul _
      have hHinvA : Hinv * A = A * Hinv := by
        calc
          Hinv * A = Hinv * A * (H * Hinv) := by rw [hH_Hinv, Matrix.mul_one]
          _ = Hinv * (A * H) * Hinv := by simp only [Matrix.mul_assoc]
          _ = Hinv * (H * A) * Hinv := by rw [hHA]
          _ = (Hinv * H) * A * Hinv := by simp only [Matrix.mul_assoc]
          _ = A * Hinv := by rw [hHinv_H, Matrix.one_mul]
      let U : Matrix n n ℂ := P * Hinv
      have hU_unit : U ∈ unitary (Matrix n n ℂ) := by
        apply complex_mem_unitary_of_conjTranspose_mul_eq_one
        calc
          Uᴴ * U = Hinvᴴ * (Pᴴ * P) * Hinv := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Hinv * (H * H) * Hinv := by rw [hHinv_herm, hHH]
          _ = (Hinv * H) * (H * Hinv) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hHinv_H, hH_Hinv, Matrix.mul_one]
      have hHinv_sq : Hinv * Hinv = Q * Qᴴ := by
        calc
          Hinv * Hinv = (Hinv * Hinv) * (M * (Q * Qᴴ)) := by rw [hMQQ', Matrix.mul_one]
          _ = (Hinv * (Hinv * H) * H) * (Q * Qᴴ) := by rw [← hHH]; simp only [Matrix.mul_assoc]
          _ = Q * Qᴴ := by rw [hHinv_H, Matrix.mul_one, hHinv_H, Matrix.one_mul]
      refine ⟨U, hU_unit, ?_⟩
      calc
        U * A * Uᴴ = P * (Hinv * A) * Hinvᴴ * Pᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = P * (A * Hinv) * Hinv * Pᴴ := by rw [hHinvA, hHinv_herm]
        _ = P * A * (Hinv * Hinv) * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = (P * A * Q) * (Qᴴ * Pᴴ) := by rw [hHinv_sq]; simp only [Matrix.mul_assoc]
        _ = B := by rw [hPAQ, hPQ', Matrix.mul_one]
  exact ⟨h12, h23⟩

/-- Theorem 2.2: for any two quaternionic matrices $A, B \in M_n(\mathbb{H})$, the
following are equivalent:
(1) $A$ and $B$ are unitarily equivalent (`AreUnitaryEquiv A B`);
(2) $\{A, A^*\}$ and $\{B, B^*\}$ are unitarily equivalent;
(3) $\{A, A^*\}$ and $\{B, B^*\}$ are similar. -/
theorem areUnitaryEquiv_iff_star_pair_similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (AreUnitaryEquiv A B ↔
        (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ)) ∧
      ((∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ) ↔
        ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
          P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B ∧ P * Aᴴ * Q = Bᴴ) := by
  have h12 : AreUnitaryEquiv A B ↔
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ := by
    refine ⟨?_, fun ⟨U, hU, hAB, _⟩ ↦ ⟨U, hU, hAB⟩⟩
    rintro ⟨U, hU, hAB⟩
    refine ⟨U, hU, hAB, ?_⟩
    calc
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Bᴴ := by rw [hAB]
  have h23 : (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * A * Uᴴ = B ∧ U * Aᴴ * Uᴴ = Bᴴ) ↔
      ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B ∧ P * Aᴴ * Q = Bᴴ := by
    constructor
    · rintro ⟨U, hU, hAB, hAB'⟩
      rw [mem_unitary_iff_conjTranspose_mul] at hU
      exact ⟨U, Uᴴ, hU.2, hU.1, hAB, hAB'⟩
    · rintro ⟨P, Q, hPQ, hQP, hPAQ, hPA'Q⟩
      rw [← h12]
      have hPQ' : Qᴴ * Pᴴ = 1 := by
        calc
          Qᴴ * Pᴴ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
          _ = 1 := by rw [hPQ, Matrix.conjTranspose_one]
      have hQP' : Pᴴ * Qᴴ = 1 := by
        calc
          Pᴴ * Qᴴ = (Q * P)ᴴ := (Matrix.conjTranspose_mul Q P).symm
          _ = 1 := by rw [hQP, Matrix.conjTranspose_one]
      have hcommM : (Pᴴ * P) * A = A * (Pᴴ * P) := by
        have h1 : Qᴴ * Aᴴ * Pᴴ = P * Aᴴ * Q := by
          calc
            Qᴴ * Aᴴ * Pᴴ = (P * A * Q)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = Bᴴ := by rw [hPAQ]
            _ = P * Aᴴ * Q := hPA'Q.symm
        have h2 : Aᴴ * (Pᴴ * P) = (Pᴴ * P) * Aᴴ := by
          calc
            Aᴴ * (Pᴴ * P) = (Pᴴ * Qᴴ) * Aᴴ * (Pᴴ * P) := by rw [hQP', Matrix.one_mul]
            _ = Pᴴ * (Qᴴ * Aᴴ * Pᴴ) * P := by simp only [Matrix.mul_assoc]
            _ = Pᴴ * (P * Aᴴ * Q) * P := by rw [h1]
            _ = (Pᴴ * P) * Aᴴ * (Q * P) := by simp only [Matrix.mul_assoc]
            _ = (Pᴴ * P) * Aᴴ := by rw [hQP, Matrix.mul_one]
        calc
          (Pᴴ * P) * A = (Aᴴ * (Pᴴ * P))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          _ = ((Pᴴ * P) * Aᴴ)ᴴ := by rw [h2]
          _ = A * (Pᴴ * P) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      set M : Matrix (Fin n) (Fin n) ℍ[ℝ] := Pᴴ * P
      have hM_psd : M.quatToComplex.PosSemidef := by
        rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_conjTranspose]
        exact Matrix.posSemidef_conjTranspose_mul_self P.quatToComplex
      obtain ⟨H, hH_herm, hH_psd, hHH⟩ :=
        Matrix.exists_isHermitian_mul_self_of_posSemidef_quatToComplex (H := M) hM_psd
      have hHHA : (H * H) * A = A * (H * H) := by rw [← hHH]; exact hcommM
      have hHA : H * A = A * H := by
        apply Matrix.quatToComplex_injective
        rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_mul]
        have hHHA_c : (H.quatToComplex * H.quatToComplex) * A.quatToComplex =
            A.quatToComplex * (H.quatToComplex * H.quatToComplex) := by
          rw [← Matrix.quatToComplex_mul, ← Matrix.quatToComplex_mul, ← Matrix.quatToComplex_mul,
            hHHA]
        have hHc_herm : H.quatToComplex.IsHermitian :=
          Matrix.isHermitian_quatToComplex_iff.mpr hH_herm
        let V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
          (hHc_herm.eigenvectorUnitary : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
        have hV_unit : V ∈ unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
          hHc_herm.eigenvectorUnitary.property
        rw [mem_unitary_iff_conjTranspose_mul] at hV_unit
        let d : Fin n ⊕ Fin n → ℝ := hHc_herm.eigenvalues
        have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hH_psd.eigenvalues_nonneg i
        have hHc_spec : H.quatToComplex = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ := by
          simpa [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Function.comp_def] using hHc_herm.spectral_theorem
        let Ac' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Vᴴ * A.quatToComplex * V
        have hDsq : H.quatToComplex * H.quatToComplex =
            V * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) * Vᴴ := by
          calc
            H.quatToComplex * H.quatToComplex
                = V * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᴴ * V) *
                    Matrix.diagonal (fun i ↦ (d i : ℂ)) * Vᴴ := by
              rw [hHc_spec]; simp only [Matrix.mul_assoc]
            _ = V * (Matrix.diagonal (fun i ↦ (d i : ℂ)) *
                    Matrix.diagonal (fun i ↦ (d i : ℂ))) * Vᴴ := by
              rw [hV_unit.1, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
            _ = V * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) * Vᴴ := by
              congr 2
              refine Matrix.ext fun i j ↦ ?_
              by_cases hij : i = j <;> simp [hij]
        have hDsq_comm : Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) * Ac' =
            Ac' * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) := by
          calc
            Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) * Ac'
                = (Vᴴ * V) * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) *
                    (Vᴴ * A.quatToComplex * V) := by
              rw [hV_unit.1, Matrix.one_mul]
            _ = Vᴴ * ((H.quatToComplex * H.quatToComplex) * A.quatToComplex) * V := by
              rw [hDsq]; simp only [Matrix.mul_assoc]
            _ = Vᴴ * (A.quatToComplex * (H.quatToComplex * H.quatToComplex)) * V := by
              rw [hHHA_c]
            _ = (Vᴴ * A.quatToComplex * V) * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) *
                  (Vᴴ * V) := by
              rw [hDsq]; simp only [Matrix.mul_assoc]
            _ = Ac' * Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) := by
              rw [hV_unit.1, Matrix.mul_one]
        have hD_comm : Matrix.diagonal (fun i ↦ (d i : ℂ)) * Ac' =
            Ac' * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
          refine Matrix.ext fun i j ↦ ?_
          have hij := congr_fun₂ hDsq_comm i j
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
          by_cases hAij : Ac' i j = 0
          · simp [hAij]
          · have hsq_c : (d i : ℂ) * (d i : ℂ) = (d j : ℂ) * (d j : ℂ) :=
              mul_right_cancel₀ hAij (hij.trans (mul_comm _ _))
            have hsq_r : d i * d i = d j * d j :=
              Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hsq_c)
            have hdi_dj : d i = d j := by
              have h1 := hd_nonneg i
              have h2 := hd_nonneg j
              nlinarith
            simp only [d, hdi_dj]
            exact mul_comm _ _
        calc
          H.quatToComplex * A.quatToComplex
              = V * (Matrix.diagonal (fun i ↦ (d i : ℂ)) * Ac') * Vᴴ := by
            rw [hHc_spec]
            simp only [Ac', Matrix.mul_assoc]
            rw [hV_unit.2, Matrix.mul_one]
          _ = V * (Ac' * Matrix.diagonal (fun i ↦ (d i : ℂ))) * Vᴴ := by rw [hD_comm]
          _ = 1 * (A.quatToComplex * H.quatToComplex) := by
            rw [hHc_spec]
            simp only [Ac', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc V, hV_unit.2]
          _ = A.quatToComplex * H.quatToComplex := Matrix.one_mul _
      have hMQQ' : M * (Q * Qᴴ) = 1 := by
        calc
          (Pᴴ * P) * (Q * Qᴴ) = Pᴴ * (P * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
          _ = Pᴴ * Qᴴ := by rw [hPQ, Matrix.mul_one]
          _ = 1 := hQP'
      let Hinv : Matrix (Fin n) (Fin n) ℍ[ℝ] := H * (Q * Qᴴ)
      have hH_Hinv : H * Hinv = 1 := by
        calc
          H * (H * (Q * Qᴴ)) = (H * H) * (Q * Qᴴ) := by simp only [Matrix.mul_assoc]
          _ = M * (Q * Qᴴ) := by rw [← hHH]
          _ = 1 := hMQQ'
      have hHinv_H : Hinv * H = 1 := quat_mul_eq_one_comm hH_Hinv
      have hHinv_herm : Hinvᴴ = Hinv := by
        have h1 : Hinvᴴ = (Q * Qᴴ) * H := by
          calc
            (H * (Q * Qᴴ))ᴴ = (Q * Qᴴ)ᴴ * Hᴴ := Matrix.conjTranspose_mul H (Q * Qᴴ)
            _ = (Q * Qᴴ) * H := by
              rw [hH_herm.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [h1]
        calc
          (Q * Qᴴ) * H = (Hinv * H) * ((Q * Qᴴ) * H) := by rw [hHinv_H, Matrix.one_mul]
          _ = Hinv * ((H * (Q * Qᴴ)) * H) := by simp only [Matrix.mul_assoc]
          _ = Hinv := by rw [hHinv_H, Matrix.mul_one]
      have hHinvA : Hinv * A = A * Hinv := by
        calc
          Hinv * A = Hinv * A * (H * Hinv) := by rw [hH_Hinv, Matrix.mul_one]
          _ = Hinv * (A * H) * Hinv := by simp only [Matrix.mul_assoc]
          _ = Hinv * (H * A) * Hinv := by rw [hHA]
          _ = (Hinv * H) * A * Hinv := by simp only [Matrix.mul_assoc]
          _ = A * Hinv := by rw [hHinv_H, Matrix.one_mul]
      let U : Matrix (Fin n) (Fin n) ℍ[ℝ] := P * Hinv
      have hU_unit : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
        apply quat_mem_unitary_of_conjTranspose_mul_eq_one
        calc
          Uᴴ * U = Hinvᴴ * M * Hinv := by
            simp only [U, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Hinv * (H * H) * Hinv := by rw [hHinv_herm, hHH]
          _ = (Hinv * H) * (H * Hinv) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hHinv_H, hH_Hinv, Matrix.mul_one]
      have hHinv_sq : Hinv * Hinv = Q * Qᴴ := by
        calc
          Hinv * Hinv = (Hinv * Hinv) * (M * (Q * Qᴴ)) := by rw [hMQQ', Matrix.mul_one]
          _ = (Hinv * (Hinv * H) * H) * (Q * Qᴴ) := by rw [hHH]; simp only [Matrix.mul_assoc]
          _ = Q * Qᴴ := by rw [hHinv_H, Matrix.mul_one, hHinv_H, Matrix.one_mul]
      refine ⟨U, hU_unit, ?_⟩
      calc
        U * A * Uᴴ = P * (Hinv * A) * Hinvᴴ * Pᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = P * (A * Hinv) * Hinv * Pᴴ := by rw [hHinvA, hHinv_herm]
        _ = P * A * (Hinv * Hinv) * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = (P * A * Q) * (Qᴴ * Pᴴ) := by rw [hHinv_sq]; simp only [Matrix.mul_assoc]
        _ = B := by rw [hPAQ, hPQ', Matrix.mul_one]
  exact ⟨h12, h23⟩

/-- General index-type version of Theorem 2.2 over any finite type `m`. -/
theorem areUnitaryEquiv_iff_star_pair_similar_general {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℍ[ℝ]) :
    AreUnitaryEquiv A B ↔
      ∃ P Q : Matrix m m ℍ[ℝ], P * Q = 1 ∧ Q * P = 1 ∧ P * A * Q = B ∧ P * Aᴴ * Q = Bᴴ := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  constructor
  · rintro ⟨U, hU, hAB⟩
    rw [mem_unitary_iff_conjTranspose_mul] at hU
    refine ⟨U, Uᴴ, hU.2, hU.1, hAB, ?_⟩
    calc
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Bᴴ := by rw [hAB]
  · rintro ⟨P, Q, hPQ, hQP, hPAQ, hPA'Q⟩
    let A' := Matrix.reindex e e A
    let B' := Matrix.reindex e e B
    let P' := Matrix.reindex e e P
    let Q' := Matrix.reindex e e Q
    have hPQ' : P' * Q' = 1 := by rw [reindex_mul_quat, hPQ, reindex_one_quat]
    have hQP' : Q' * P' = 1 := by rw [reindex_mul_quat, hQP, reindex_one_quat]
    have hPAQ' : P' * A' * Q' = B' := by rw [reindex_mul_quat, reindex_mul_quat, hPAQ]
    have hPA'Q' : P' * A'ᴴ * Q' = B'ᴴ := by
      simp only [A', B', P', Q', reindex_conjTranspose_quat, reindex_mul_quat, hPA'Q]
    obtain ⟨U', hU', hU'B'⟩ :=
      (areUnitaryEquiv_iff_star_pair_similar A' B').1.mpr
        ((areUnitaryEquiv_iff_star_pair_similar A' B').2.mpr ⟨P', Q', hPQ', hQP', hPAQ', hPA'Q'⟩)
    let U : Matrix m m ℍ[ℝ] := Matrix.reindex e.symm e.symm U'
    rw [mem_unitary_iff_conjTranspose_mul] at hU'
    have hU_unit : U ∈ unitary (Matrix m m ℍ[ℝ]) := by
      rw [mem_unitary_iff_conjTranspose_mul]
      refine ⟨?_, ?_⟩
      · simp only [U, reindex_conjTranspose_quat, reindex_mul_quat, hU'.1, reindex_one_quat]
      · simp only [U, reindex_conjTranspose_quat, reindex_mul_quat, hU'.2, reindex_one_quat]
    refine ⟨U, hU_unit, ?_⟩
    have h1 : Matrix.reindex e.symm e.symm (U' * A' * U'ᴴ) = Matrix.reindex e.symm e.symm B' :=
      congrArg (Matrix.reindex e.symm e.symm) hU'B'
    have h2 : Matrix.reindex e.symm e.symm (U' * A' * U'ᴴ) = U * A * Uᴴ := by
      calc
        Matrix.reindex e.symm e.symm (U' * A' * U'ᴴ)
            = Matrix.reindex e.symm e.symm U' *
                Matrix.reindex e.symm e.symm (Matrix.reindex e e A) *
                (Matrix.reindex e.symm e.symm U')ᴴ := by
          simp only [A', reindex_conjTranspose_quat, reindex_mul_quat]
        _ = U * A * Uᴴ := by simp only [U, reindex_symm_reindex_quat]
    have h3 : Matrix.reindex e.symm e.symm B' = B := reindex_symm_reindex_quat e B
    rwa [h2, h3] at h1

end UnitaryEquivStarPair

/-! ### Lemma 2.3: Real polynomial interpolating complex conjugation -/

section RealPolyConjugation

/-- Lemma 2.3: given $\lambda_1, \dots, \lambda_n \in \mathbb{C}$, there exists a
real-coefficient polynomial $p \in \mathbb{R}[X]$ of degree at most $2n - 1$ such that
$p(\lambda_i) = \overline{\lambda_i}$ for all $1 \le i \le n$. -/
theorem exists_real_poly_eval_eq_star (n : ℕ) (lam : Fin n → ℂ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * n - 1 ∧
      ∀ i : Fin n, Polynomial.aeval (lam i) p = star (lam i) := by
  classical
  let S1 : Finset ℂ := Finset.univ.image lam
  let S2 : Finset ℂ := Finset.univ.image (fun i ↦ star (lam i))
  let S : Finset ℂ := S1 ∪ S2
  have hS_card : S.card ≤ 2 * n := by
    calc
      S.card ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ n + n := Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ = 2 * n := (two_mul n).symm
  have hS_conj : ∀ z ∈ S, star z ∈ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
      rw [star_star]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  let pC : Polynomial ℂ := Lagrange.interpolate S id star
  have hpC_deg : pC.degree < S.card := Lagrange.degree_interpolate_lt star (Set.injOn_id _)
  have hpC_eval : ∀ z ∈ S, pC.eval z = star z := fun z hz ↦
    Lagrange.eval_interpolate_at_node star (Set.injOn_id _) hz
  have hpC_map : pC.map (starRingEnd ℂ) = pC := by
    refine Lagrange.eq_interpolate_of_eval_eq star (Set.injOn_id _) ?_ ?_
    · exact lt_of_le_of_lt Polynomial.degree_map_le hpC_deg
    · intro z hz
      simp only [id_eq]
      rw [Polynomial.eval_map]
      have heval_star : pC.eval₂ (starRingEnd ℂ) z = star (pC.eval (star z)) := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, star_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [star_pow, star_mul, mul_comm]
      rw [heval_star, hpC_eval (star z) (hS_conj z hz), star_star]
  have hpC_im : ∀ k : ℕ, (pC.coeff k).im = 0 := by
    intro k
    have hk := congrArg (fun q : Polynomial ℂ ↦ q.coeff k) hpC_map
    rw [Polynomial.coeff_map, starRingEnd_apply] at hk
    have hconj_im : (star (pC.coeff k)).im = (pC.coeff k).im := congrArg Complex.im hk
    simp only [Complex.star_def, Complex.conj_im] at hconj_im
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, pC.natDegree = N := ⟨pC.natDegree, rfl⟩
  let p : Polynomial ℝ :=
    ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (pC.coeff k).re
  have hp_map : p.map (algebraMap ℝ ℂ) = pC := by
    ext k
    rw [Polynomial.coeff_map, Complex.coe_algebraMap]
    dsimp only [p]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single k
        (fun x _ hxk ↦ Finsupp.single_eq_of_ne hxk.symm)
        (fun hk' ↦ absurd hk hk'), Finsupp.single_eq_same]
      exact Complex.ext rfl (hpC_im k).symm
    · rw [Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (fun h ↦ hk (by subst h; exact hx)),
        Complex.ofReal_zero]
      have hk' : pC.natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk
        omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hk').symm
  have hp_natDeg : p.natDegree ≤ 2 * n - 1 := by
    have hp_le_N : p.natDegree ≤ N :=
      (Polynomial.natDegree_sum_le _ _).trans
        (Finset.sup_le fun k hk ↦
          (Polynomial.natDegree_monomial_le _).trans
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h2 : N ≤ S.card - 1 := by
      rcases Finset.eq_empty_or_nonempty S with hS0 | _
      · have hpC0 : pC = 0 := by simp [pC, hS0]
        rw [← hN, hpC0, Polynomial.natDegree_zero]
        omega
      · by_cases hp0 : pC = 0
        · rw [← hN, hp0, Polynomial.natDegree_zero]
          omega
        · have hlt : pC.natDegree < S.card :=
            (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hpC_deg
          omega
    omega
  refine ⟨p, hp_natDeg, fun i ↦ ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hp_map]
  exact hpC_eval (lam i) (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))

end RealPolyConjugation

/-! ### Proposition 2.4, Corollary 2.5, and Theorem 2.6 -/

section NormalPolynomialAndApplications

/-- Proposition 2.4: $A \in M_n(\mathbb{H})$ is normal (`IsStarNormal A`) if
and only if there exists a real polynomial $p \in \mathbb{R}[X]$ of degree at most $2n - 1$
such that $A^* = p(A)$. -/
theorem isStarNormal_iff_exists_real_poly_conjTranspose_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsStarNormal A ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * n - 1 ∧ Aᴴ = Polynomial.aeval A p := by
  constructor
  · intro hA
    obtain ⟨U, d, hU, _, hUAU⟩ := (isStarNormal_iff_exists_unitary_diagonal A).mp hA
    obtain ⟨p, hp_deg, hp_eval⟩ := exists_real_poly_eval_eq_star n d
    exact ⟨p, hp_deg, conjTranspose_eq_aeval_of_unitary_diagonal hU hUAU hp_eval⟩
  · rintro ⟨p, _, hpA⟩
    rw [isStarNormal_quat_iff, hpA]
    exact aeval_mul_self A p

/-- Corollary 2.5: if two normal quaternionic matrices
$A, B \in M_n(\mathbb{H})$ are similar (`AreQuatSimilar A B`), then they are unitarily equivalent
(`AreUnitaryEquiv A B`). -/
theorem AreQuatSimilar.areUnitaryEquiv_of_isStarNormal {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : IsStarNormal A) (hB : IsStarNormal B)
    (hsim : AreQuatSimilar A B) :
    AreUnitaryEquiv A B := by
  obtain ⟨P, Q, hPQ, hQP, hPAQ⟩ := hsim
  obtain ⟨U, d, hU, hd_im, hUAU⟩ := (isStarNormal_iff_exists_unitary_diagonal A).mp hA
  obtain ⟨V, e, hV, he_im, hVBV⟩ := (isStarNormal_iff_exists_unitary_diagonal B).mp hB
  have hU_mul := (mem_unitary_iff_conjTranspose_mul U).mp hU
  have hV_mul := (mem_unitary_iff_conjTranspose_mul V).mp hV
  set DA : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ])
  set DB : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((e i : ℂ) : ℍ[ℝ])
  have he_in_d : ∀ j : Fin n, ∃ i : Fin n, e j = d i := by
    intro j
    have hej_DB : ((e j : ℂ) : ℍ[ℝ]) ∈ DB.rightEigenvalues := by
      simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff]
      refine ⟨Pi.single j 1, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 j
        simp at this
      · funext r
        by_cases hrj : r = j
        · subst hrj; simp [DB]
        · simp [DB, hrj]
    have hej_B : ((e j : ℂ) : ℍ[ℝ]) ∈ B.rightEigenvalues := by
      rwa [← hVBV, Matrix.rightEigenvalues_conj_of_mul_eq_one B hV_mul.2 hV_mul.1] at hej_DB
    have hej_A : ((e j : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues := by
      rwa [← hPAQ, Matrix.rightEigenvalues_conj_of_mul_eq_one A hPQ hQP] at hej_B
    have hej_DA : ((e j : ℂ) : ℍ[ℝ]) ∈ DA.rightEigenvalues := by
      rw [← hUAU, Matrix.rightEigenvalues_conj_of_mul_eq_one A hU_mul.2 hU_mul.1]
      exact hej_A
    simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hej_DA
    obtain ⟨v, hv0, hv⟩ := hej_DA
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, v i0 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv0 (funext h0)
    have hrow := congr_fun hv i0
    simp only [DA, Matrix.mulVec_diagonal] at hrow
    have hsim_scal : Quaternion.IsQuatSimilar ((d i0 : ℂ) : ℍ[ℝ]) ((e j : ℂ) : ℍ[ℝ]) := by
      rw [Quaternion.isQuatSimilar_iff]
      refine ⟨v i0, hi0, ?_⟩
      calc
        ((e j : ℂ) : ℍ[ℝ]) = (v i0)⁻¹ * (v i0 * ((e j : ℂ) : ℍ[ℝ])) := by
          rw [← mul_assoc, inv_mul_cancel₀ hi0, one_mul]
        _ = (v i0)⁻¹ * (((d i0 : ℂ) : ℍ[ℝ]) * v i0) := by rw [hrow]
        _ = (v i0)⁻¹ * ((d i0 : ℂ) : ℍ[ℝ]) * v i0 := by rw [mul_assoc]
    have h1 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (hd_im i0) hsim_scal
    have h2 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (he_im j)
      (Quaternion.IsQuatSimilar.refl ((e j : ℂ) : ℍ[ℝ]))
    exact ⟨i0, h2.trans h1.symm⟩
  obtain ⟨p, _, hp_eval⟩ := exists_real_poly_eval_eq_star n d
  have hA_poly : Aᴴ = Polynomial.aeval A p :=
    conjTranspose_eq_aeval_of_unitary_diagonal hU hUAU hp_eval
  have hB_poly : Bᴴ = Polynomial.aeval B p := by
    refine conjTranspose_eq_aeval_of_unitary_diagonal hV hVBV fun j ↦ ?_
    obtain ⟨i0, hi0⟩ := he_in_d j
    rw [hi0, hp_eval i0]
  have hPA'Q : P * Aᴴ * Q = Bᴴ := by
    calc
      P * Aᴴ * Q = P * Polynomial.aeval A p * Q := by rw [hA_poly]
      _ = Polynomial.aeval (P * A * Q) p := (aeval_conj_of_mul_eq_one A hPQ hQP p).symm
      _ = Polynomial.aeval B p := by rw [hPAQ]
      _ = Bᴴ := hB_poly.symm
  exact (areUnitaryEquiv_iff_star_pair_similar A B).1.mpr
    ((areUnitaryEquiv_iff_star_pair_similar A B).2.mpr ⟨P, Q, hPQ, hQP, hPAQ, hPA'Q⟩)

/-- Theorem 2.6: for $A, B \in M_n(\mathbb{H})$ with Cartesian decompositions
$A = H_1 + H_2$ and $B = G_1 + G_2$ into Hermitian and skew-Hermitian parts
$H_1 = \frac{1}{2}(A + A^*)$, $H_2 = \frac{1}{2}(A - A^*)$,
$G_1 = \frac{1}{2}(B + B^*)$, $G_2 = \frac{1}{2}(B - B^*)$, the following are equivalent:
(1) $A$ and $B$ are unitarily equivalent;
(2) $\{H_1, H_2\}$ and $\{G_1, G_2\}$ are unitarily equivalent;
(3) $\{H_1, H_2\}$ and $\{G_1, G_2\}$ are similar. -/
theorem areUnitaryEquiv_iff_hermitian_skewHermitian_pair_similar {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    let H₁ := ((2 : ℝ)⁻¹ : ℝ) • (A + Aᴴ)
    let H₂ := ((2 : ℝ)⁻¹ : ℝ) • (A - Aᴴ)
    let G₁ := ((2 : ℝ)⁻¹ : ℝ) • (B + Bᴴ)
    let G₂ := ((2 : ℝ)⁻¹ : ℝ) • (B - Bᴴ)
    (AreUnitaryEquiv A B ↔
        (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
          U * H₁ * Uᴴ = G₁ ∧ U * H₂ * Uᴴ = G₂)) ∧
      ((∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
          U * H₁ * Uᴴ = G₁ ∧ U * H₂ * Uᴴ = G₂) ↔
        ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
          P * Q = 1 ∧ Q * P = 1 ∧ P * H₁ * Q = G₁ ∧ P * H₂ * Q = G₂) := by
  intro H₁ H₂ G₁ G₂
  have hH_add : H₁ + H₂ = A := by
    dsimp only [H₁, H₂]; rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ A, smul_smul]; norm_num
  have hH_sub : H₁ - H₂ = Aᴴ := by
    dsimp only [H₁, H₂]; rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ Aᴴ, smul_smul]; norm_num
  have hG_add : G₁ + G₂ = B := by
    dsimp only [G₁, G₂]; rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ B, smul_smul]; norm_num
  have hG_sub : G₁ - G₂ = Bᴴ := by
    dsimp only [G₁, G₂]; rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ Bᴴ, smul_smul]; norm_num
  have h12 : AreUnitaryEquiv A B ↔
      ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * H₁ * Uᴴ = G₁ ∧ U * H₂ * Uᴴ = G₂ := by
    constructor
    · rintro ⟨U, hU, hAB⟩
      have hAB' : U * Aᴴ * Uᴴ = Bᴴ := by
        calc
          U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          _ = Bᴴ := by rw [hAB]
      refine ⟨U, hU, ?_, ?_⟩
      · dsimp only [H₁, G₁]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hAB, hAB']
      · dsimp only [H₂, G₂]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hAB, hAB']
    · rintro ⟨U, hU, h1, h2⟩
      refine ⟨U, hU, ?_⟩
      rw [← hH_add, Matrix.mul_add, Matrix.add_mul, h1, h2, hG_add]
  have h23 : (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]), U * H₁ * Uᴴ = G₁ ∧ U * H₂ * Uᴴ = G₂) ↔
      ∃ P Q : Matrix (Fin n) (Fin n) ℍ[ℝ],
        P * Q = 1 ∧ Q * P = 1 ∧ P * H₁ * Q = G₁ ∧ P * H₂ * Q = G₂ := by
    constructor
    · rintro ⟨U, hU, h1, h2⟩
      rw [mem_unitary_iff_conjTranspose_mul] at hU
      exact ⟨U, Uᴴ, hU.2, hU.1, h1, h2⟩
    · rintro ⟨P, Q, hPQ, hQP, h1, h2⟩
      rw [← h12]
      have hPAQ : P * A * Q = B := by
        rw [← hH_add, Matrix.mul_add, Matrix.add_mul, h1, h2, hG_add]
      have hPA'Q : P * Aᴴ * Q = Bᴴ := by
        rw [← hH_sub, Matrix.mul_sub, Matrix.sub_mul, h1, h2, hG_sub]
      exact (areUnitaryEquiv_iff_star_pair_similar A B).1.mpr
        ((areUnitaryEquiv_iff_star_pair_similar A B).2.mpr ⟨P, Q, hPQ, hQP, hPAQ, hPA'Q⟩)
  exact ⟨h12, h23⟩

end NormalPolynomialAndApplications

end Papers.arxiv_2609_22825
