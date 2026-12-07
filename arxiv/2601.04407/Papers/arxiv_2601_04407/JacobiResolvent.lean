module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Jacobi Matrix Resolvent, Continued Fractions, and Spectral Residues

Jacobi matrix resolvent continued fraction identity via Schur-complement block inversion, spectral
simplicity, nonvanishing first eigenvector component, strict Cauchy interlacing of trailing
submatrices, spectral partial-fraction expansion, residue and derivative formulas, and second-order
perturbative eigenvalue expansion.

## Main declarations
* `IsStrictJacobiParams`, `jacobiCFDenom`, `jacobiResolvent`, `jacobiMatrix_mulVec_apply`,
  `jacobiMatrix_submatrix_add`, `det_smul_one_sub_jacobiMatrix`,
  `isUnit_smul_one_sub_jacobiMatrix_iff`,
  `det_smul_one_sub_jacobiMatrix_eq_zero_iff_eigenvaluesInc`,
  `det_smul_one_sub_jacobiMatrix_succ`
* `jacobiResolvent_zero_zero_eq_inv_cfDenom`,
  `jacobiResolvent_zero_zero_eq_inv_cfDenom_of_im_ne_zero`
* `jacobi_eigenvector_zero_ne_zero`, `jacobi_eigenvalues_injective`,
  `jacobi_eigenvalues_strictMono`, `jacobi_eigenvalue_not_mem_trailing`,
  `jacobi_strict_interlacing`
* `jacobiResolvent_zero_zero_spectral`, `jacobiResolvent_residue`,
  `hasDerivAt_inv_jacobiResolvent_zero_zero`, `deriv_jacobiCFDenom_eq_inv_sq`
* `jacobiPerturbativeEigenvalue`,
  `jacobiPerturbativeEigenvalue_zero`, `jacobi_eigenvalue_perturbative_bound`,
  `jacobi_eigenvalue_perturbative_isBigO`

## Source correspondence
Corresponds to `arXiv:2601.04407v3`: `\label{def:jacobi_matrix}`, and
`\label{eq:residue_derivative}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2601_04407

open Filter Matrix Topology
open scoped Matrix

noncomputable section

/-! ### Section 1: Jacobi Parameters, Backward CF Denominator, and Resolvent -/

/-- Strict positivity of the `N - 1` off-diagonal Jacobi parameters `b 1, ..., b (N - 1)`. -/
def IsStrictJacobiParams (b : ℕ → ℝ) (N : ℕ) : Prop := ∀ k, 1 ≤ k → k < N → 0 < b k

theorem isStrictJacobiParams_iff (b : ℕ → ℝ) (N : ℕ) :
    IsStrictJacobiParams b N ↔ ∀ k, 1 ≤ k → k < N → 0 < b k := by
  unfold IsStrictJacobiParams; exact Iff.rfl

/-- Backward continued-fraction denominator `D_0(z)` of an `N × N` Jacobi matrix `(a, b)`. -/
@[expose] def jacobiCFDenom (a b : ℕ → ℝ) : (N : ℕ) → ℂ → ℂ
  | 0, _ => 1
  | 1, z => z - (a 0 : ℂ)
  | N + 2, z => z - (a 0 : ℂ) -
      ((b 1 : ℂ) ^ 2) / jacobiCFDenom (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (N + 1) z

@[simp] theorem jacobiCFDenom_zero (a b : ℕ → ℝ) (z : ℂ) : jacobiCFDenom a b 0 z = 1 := rfl
@[simp] theorem jacobiCFDenom_one (a b : ℕ → ℝ) (z : ℂ) :
    jacobiCFDenom a b 1 z = z - (a 0 : ℂ) := rfl
@[simp] theorem jacobiCFDenom_succ_succ (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    jacobiCFDenom a b (N + 2) z = z - (a 0 : ℂ) -
      ((b 1 : ℂ) ^ 2) / jacobiCFDenom (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (N + 1) z := rfl

/-- Congruence of `jacobiCFDenom` when diagonal and off-diagonal sequences agree below `N`. -/
theorem jacobiCFDenom_congr :
    ∀ (N : ℕ) {a₁ b₁ a₂ b₂ : ℕ → ℝ} (z : ℂ),
      (∀ k < N, a₁ k = a₂ k) → (∀ k, 1 ≤ k → k < N → b₁ k = b₂ k) →
      jacobiCFDenom a₁ b₁ N z = jacobiCFDenom a₂ b₂ N z
  | 0, _, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, ha, _ => by simp [ha 0 (by omega)]
  | m + 2, _, _, _, _, z, ha, hb => by
    simp only [jacobiCFDenom_succ_succ, ha 0 (by omega), hb 1 le_rfl (by omega)]
    congr 2; exact jacobiCFDenom_congr (m + 1) z (fun k hk ↦ ha (k + 1) (by omega))
      (fun k hk1 hkm ↦ hb (k + 1) (by omega) (by omega))

/-- Shifting the leading diagonal entry `a 0` by `δ` shifts `jacobiCFDenom` by `-δ`. -/
theorem jacobiCFDenom_shift_head (a b : ℕ → ℝ) (N : ℕ) (δ : ℝ) (z : ℂ) (hN : 1 ≤ N) :
    jacobiCFDenom (fun k ↦ if k = 0 then a 0 + δ else a k) b N z =
      jacobiCFDenom a b N z - (δ : ℂ) := by
  match N with
  | 0 => omega
  | 1 => simp [jacobiCFDenom_one]; ring
  | m + 2 =>
    have htail : (fun k ↦ (fun j ↦ if j = 0 then a 0 + δ else a j) (k + 1)) =
        fun k ↦ a (k + 1) := funext fun _ ↦ by simp
    simp only [jacobiCFDenom_succ_succ, ↓reduceIte, htail]; push_cast; ring

/-- Complex resolvent `(z * I - J)⁻¹` of the `N × N` real symmetric Jacobi matrix `J(a, b)`. -/
def jacobiResolvent (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (z • (1 : Matrix (Fin N) (Fin N) ℂ) - (Polynomial.jacobiMatrix a b N).map Complex.ofReal)⁻¹

private lemma sum_fin_ite_val {N : ℕ} (m : ℕ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if (j : ℕ) = m then f j else 0) = if h : m < N then f ⟨m, h⟩ else 0 := by
  by_cases h : m < N
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨m, h⟩ (fun j _ hj ↦ ite_eq_right fun h' ↦
      hj (Fin.ext h')) (by simp)]; simp
  · rw [dite_eq_right h]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Three-term matrix-vector product formula for `Polynomial.jacobiMatrix`. -/
theorem jacobiMatrix_mulVec_apply (a b : ℕ → ℝ) {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    (Polynomial.jacobiMatrix a b N *ᵥ v) i =
      (if h : 0 < i.1 then b i.1 * v ⟨i.1 - 1, by omega⟩ else 0) + a i.1 * v i +
        (if h : i.1 + 1 < N then b (i.1 + 1) * v ⟨i.1 + 1, h⟩ else 0) := by
  have hsplit : (Polynomial.jacobiMatrix a b N *ᵥ v) i =
      (∑ j : Fin N, if (j : ℕ) + 1 = i.1 then b i.1 * v j else 0) +
      (∑ j : Fin N, if (j : ℕ) = i.1 then a i.1 * v j else 0) +
      (∑ j : Fin N, if (j : ℕ) = i.1 + 1 then b j.1 * v j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [mulVec, dotProduct, Polynomial.jacobiMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases he : (i : ℕ) = (j : ℕ)
    · simp [he]
    · by_cases hup : (i : ℕ) + 1 = (j : ℕ)
      · simp [he, hup, show (j : ℕ) ≠ i.1 by omega, show (j : ℕ) + 1 ≠ i.1 by omega]
      · by_cases hdn : (j : ℕ) + 1 = (i : ℕ) <;>
          simp [he, hup, hdn, show (j : ℕ) ≠ i.1 by omega, show (j : ℕ) ≠ i.1 + 1 by omega]
  rw [hsplit, sum_fin_ite_val i.1, dite_eq_left i.2, sum_fin_ite_val (i.1 + 1)]
  congr 2; by_cases h : 0 < i.1
  · have hs := sum_fin_ite_val (i.1 - 1) (fun j : Fin N ↦ b i.1 * v j)
    rw [dite_eq_left (by omega)] at hs; rw [dite_eq_left h, ← hs]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [show (j : ℕ) + 1 = i.1 ↔ (j : ℕ) = i.1 - 1 by omega]
  · rw [dite_eq_right h]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Trailing `(N - k) × (N - k)` principal submatrix of a Jacobi matrix. -/
theorem jacobiMatrix_submatrix_add (a b : ℕ → ℝ) (N k : ℕ) :
    (Polynomial.jacobiMatrix a b N).submatrix
        (fun j : Fin (N - k) ↦ (⟨j.1 + k, by omega⟩ : Fin N))
        (fun j : Fin (N - k) ↦ (⟨j.1 + k, by omega⟩ : Fin N)) =
      Polynomial.jacobiMatrix (fun j ↦ a (j + k)) (fun j ↦ b (j + k)) (N - k) := by
  ext i j; simp only [submatrix_apply, Polynomial.jacobiMatrix_apply,
    show (i : ℕ) + k = (j : ℕ) + k ↔ (i : ℕ) = (j : ℕ) by omega,
    show (i : ℕ) + k + 1 = (j : ℕ) + k ↔ (i : ℕ) + 1 = (j : ℕ) by omega,
    show (j : ℕ) + k + 1 = (i : ℕ) + k ↔ (j : ℕ) + 1 = (i : ℕ) by omega]

private lemma jacobiMatrix_submatrix_succ (a b : ℕ → ℝ) (N : ℕ) :
    (Polynomial.jacobiMatrix a b (N + 1)).submatrix Fin.succ Fin.succ =
      Polynomial.jacobiMatrix (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N := by
  ext i j; simp only [submatrix_apply, Polynomial.jacobiMatrix_apply, Fin.val_succ,
    show (i : ℕ) + 1 = (j : ℕ) + 1 ↔ (i : ℕ) = (j : ℕ) by omega,
    show (i : ℕ) + 1 + 1 = (j : ℕ) + 1 ↔ (i : ℕ) + 1 = (j : ℕ) by omega,
    show (j : ℕ) + 1 + 1 = (i : ℕ) + 1 ↔ (j : ℕ) + 1 = (i : ℕ) by omega]

private lemma jacobiMatrix_zero_succ (a b : ℕ → ℝ) {N : ℕ} [NeZero N] (j : Fin N) :
    Polynomial.jacobiMatrix a b (N + 1) 0 j.succ = if j = 0 then b 1 else 0 := by
  by_cases hj : j = 0
  · subst hj; rw [Polynomial.jacobiMatrix_apply_succ_right _ _ (by rw [Fin.val_succ, Fin.val_zero,
      Fin.val_zero]), ite_eq_left rfl, Fin.val_succ, Fin.val_zero, zero_add]
  · have hj' : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
    rw [Polynomial.jacobiMatrix_apply_eq_zero _ _ (by simp) (by simp [hj']) (by simp),
      ite_eq_right hj]

/-! ### Section 2: Spectral Factorization and 2×2 Block Schur Inversion -/

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma eigenvaluesInc_eq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i =
      hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) := by
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def]

private lemma eigenvalues_eq_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    hA.eigenvalues k = hA.eigenvaluesInc
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm k).rev := by
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def]

private lemma spectral_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (z : ℂ) :
    let Uc : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℝ).map Complex.ofReal
    Uc * Ucᵀ = 1 ∧ Ucᵀ * Uc = 1 ∧
      z • (1 : Matrix n n ℂ) - A.map Complex.ofReal =
        Uc * Matrix.diagonal (fun k : n ↦ z - (hA.eigenvalues k : ℂ)) * Ucᵀ := by
  intro Uc
  have lift : ∀ {M N : Matrix n n ℝ}, M * N = 1 →
      M.map Complex.ofReal * N.map Complex.ofReal = 1 := fun h ↦ by
    have h2 := congrArg (Matrix.map · Complex.ofReal) h
    rwa [map_ofReal_mul, map_ofReal_one] at h2
  have hUU : Uc * Ucᵀ = 1 := by
    rw [← Matrix.transpose_map]; exact lift (by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hU'U : Ucᵀ * Uc = 1 := by
    rw [← Matrix.transpose_map]; exact lift (by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hspec : A.map Complex.ofReal =
      Uc * Matrix.diagonal (fun k : n ↦ (hA.eigenvalues k : ℂ)) * Ucᵀ := by
    have hs := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    have h2 := congrArg (Matrix.map · Complex.ofReal) hs
    rw [map_ofReal_mul, map_ofReal_mul, Matrix.transpose_map,
      Matrix.diagonal_map Complex.ofReal_zero] at h2
    simpa [Uc, Function.comp_def] using h2
  refine ⟨hUU, hU'U, ?_⟩
  rw [hspec, show z • (1 : Matrix n n ℂ) = Uc * Matrix.diagonal (fun _ ↦ z) * Ucᵀ by
    rw [show Matrix.diagonal (fun _ : n ↦ z) = z • (1 : Matrix n n ℂ) by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply], Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU], ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp

/-- Characteristic determinant of `z • I - J` in terms of the eigenvalues of `J`. -/
theorem det_smul_one_sub_jacobiMatrix (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Polynomial.jacobiMatrix a b N).map Complex.ofReal).det =
      ∏ k : Fin N, (z - ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ)) := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  obtain ⟨hUU, _, hfac⟩ := spectral_smul_one_sub hJ z
  set Uc := (hJ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal
  have hdetU : Uc.det * Uc.det = 1 := by
    rw [← Matrix.det_one (n := Fin N), ← hUU, Matrix.det_mul, Matrix.det_transpose]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hdetU, one_mul,
    Matrix.det_diagonal]

/-- `z • I - J` is invertible iff `z` is not an eigenvalue of `J`. -/
theorem isUnit_smul_one_sub_jacobiMatrix_iff (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Polynomial.jacobiMatrix a b N).map Complex.ofReal) ↔
      ∀ k : Fin N, z ≠ ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_smul_one_sub_jacobiMatrix,
    Finset.prod_ne_zero_iff]; simp [sub_ne_zero]

/-- `det (x • I - J) = 0` for real `x` iff `x` belongs to `eigenvaluesInc` of `J`. -/
theorem det_smul_one_sub_jacobiMatrix_eq_zero_iff_eigenvaluesInc (a b : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Polynomial.jacobiMatrix a b N).map Complex.ofReal).det = 0 ↔
      ∃ m : Fin (Fintype.card (Fin N)),
        x = (Polynomial.jacobiMatrix_isHermitian a b N).eigenvaluesInc m := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  rw [det_smul_one_sub_jacobiMatrix, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨((Fintype.equivOfCardEq
      (Fintype.card_fin (Fintype.card (Fin N)))).symm k).rev, by
    rw [← eigenvalues_eq_eigenvaluesInc hJ k]; exact Complex.ofReal_injective (sub_eq_zero.mp hk)⟩,
    fun ⟨m, hm⟩ ↦ ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) m.rev,
      Finset.mem_univ _, by rw [← eigenvaluesInc_eq_eigenvalues hJ m, ← hm, sub_self]⟩⟩

/-- Off the real axis (`z.im ≠ 0`), `z • I - J` is always invertible. -/
theorem isUnit_smul_one_sub_jacobiMatrix_of_im_ne_zero (a b : ℕ → ℝ) (N : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (Polynomial.jacobiMatrix a b N).map Complex.ofReal) :=
  (isUnit_smul_one_sub_jacobiMatrix_iff a b N z).mpr fun _ h ↦ hz (by rw [h]; simp)

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | j
    · fin_cases i; rfl
    · rfl
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

private lemma jacobi_schur_block (a b : ℕ → ℝ) (N : ℕ) [NeZero N] (z : ℂ)
    (hD : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (Polynomial.jacobiMatrix (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).map Complex.ofReal)) :
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      z • 1 - (Polynomial.jacobiMatrix a b (N + 1)).map Complex.ofReal
    let D : Matrix (Fin N) (Fin N) ℂ :=
      z • 1 - (Polynomial.jacobiMatrix (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).map
        Complex.ofReal
    let s : ℂ := z - (a 0 : ℂ) -
      ((b 1 : ℂ) ^ 2) * jacobiResolvent (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N z 0 0
    M.det = D.det * s ∧ (IsUnit M → s ≠ 0 ∧ jacobiResolvent a b (N + 1) z 0 0 = s⁻¹) := by
  intro M D s
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ z - (a 0 : ℂ)
  let B : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ j ↦ if j = 0 then -(b 1 : ℂ) else 0
  let C : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then -(b 1 : ℂ) else 0
  have hsub : M.submatrix (finOneSumEquiv N) (finOneSumEquiv N) = Matrix.fromBlocks A B C D := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · fin_cases i; fin_cases j; simp [M, A, finOneSumEquiv]
    · fin_cases i
      simp only [submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₁₂, M, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, Matrix.of_apply, smul_eq_mul, (Fin.succ_ne_zero j).symm, ↓reduceIte,
        mul_zero, zero_sub, jacobiMatrix_zero_succ]
      split_ifs <;> simp
    · fin_cases j
      have hsym : Polynomial.jacobiMatrix a b (N + 1) i.succ 0 =
          Polynomial.jacobiMatrix a b (N + 1) 0 i.succ :=
        congrFun (congrFun (Polynomial.jacobiMatrix_isSymm a b (N + 1)).eq 0) i.succ
      simp only [submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₂₁, M, C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, Matrix.of_apply, smul_eq_mul, Fin.succ_ne_zero i, ↓reduceIte, mul_zero,
        zero_sub, hsym, jacobiMatrix_zero_succ]
      split_ifs <;> simp
    · have h := congrFun (congrFun (jacobiMatrix_submatrix_succ a b N) i) j
      simp only [submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        fromBlocks_apply₂₂, M, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, Fin.succ_inj, smul_eq_mul]
      simpa only [submatrix_apply] using congrArg (fun x : ℝ ↦ z * (if i = j then 1 else 0) - x) h
  have hS00 : (A - B * D⁻¹ * C) 0 0 = s := by
    have hBC : (B * D⁻¹ * C) 0 0 = ((b 1 : ℂ) ^ 2) * D⁻¹ 0 0 := by
      simp only [Matrix.mul_apply, B, C, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin N) (fun k _ hk ↦ by simp [hk]) (by simp),
        Finset.sum_eq_single (0 : Fin N) (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [sq]; ring
    rw [Matrix.sub_apply, hBC]; simp [A, s, jacobiResolvent, D]
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hdet : M.det = D.det * s := by
    have hB : B * D⁻¹ * D = B := Matrix.nonsing_inv_mul_cancel_right D B hDdet
    have h1 := Matrix.det_fromBlocks_of_mul_eq_left₂₂ A C hB
    rwa [← hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one, hS00] at h1
  refine ⟨hdet, fun hM ↦ ?_⟩
  have hs0 : s ≠ 0 := by
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    rw [hdet] at hMdet
    exact isUnit_iff_ne_zero.mp (IsUnit.mul_iff.mp hMdet).2
  let : Invertible D := hD.invertible
  have hS' : (A - B * ⅟D * C) 0 0 = s := by rw [Matrix.invOf_eq_nonsing_inv, hS00]
  have hS : IsUnit (A - B * ⅟D * C) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hS']
    exact isUnit_iff_ne_zero.mpr hs0
  let : Invertible (A - B * ⅟D * C) := hS.invertible
  let : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  have h00 : M⁻¹ 0 0 = (⅟(A - B * ⅟D * C)) 0 0 := by
    have h1 : M⁻¹ 0 0 = (Matrix.fromBlocks A B C D)⁻¹ (Sum.inl 0) (Sum.inl 0) := by
      rw [← hsub, Matrix.inv_submatrix_equiv]; rfl
    rw [h1, ← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D),
      Matrix.invOf_fromBlocks₂₂_eq A B C D]
    rfl
  have hSmul : s * (⅟(A - B * ⅟D * C)) 0 0 = 1 := by
    have h1 := congrFun (congrFun (mul_invOf_self (A - B * ⅟D * C)) 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_one, hS'] at h1
  refine ⟨hs0, ?_⟩
  dsimp only [jacobiResolvent]; change M⁻¹ 0 0 = s⁻¹; rw [h00]
  exact eq_inv_of_mul_eq_one_right hSmul

/-- One-step Schur complement determinant formula for an `(N + 1) × (N + 1)` Jacobi matrix. -/
theorem det_smul_one_sub_jacobiMatrix_succ (a b : ℕ → ℝ) (N : ℕ) [NeZero N] (z : ℂ)
    (hD : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (Polynomial.jacobiMatrix (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).map Complex.ofReal)) :
    (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (Polynomial.jacobiMatrix a b (N + 1)).map Complex.ofReal).det =
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).map
          Complex.ofReal).det *
        (z - (a 0 : ℂ) -
          ((b 1 : ℂ) ^ 2) * jacobiResolvent (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N z 0 0) :=
  (jacobi_schur_block a b N z hD).1

/-! ### Section 3: Resolvent-CF Identity, Spectral Simplicity, and Residues -/

private lemma tail_isUnit_shift {n : ℕ} {a b : ℕ → ℝ} {z : ℂ}
    (hu : ∀ k, 1 ≤ k → k < n + 2 →
      IsUnit (z • (1 : Matrix (Fin (n + 2 - k)) (Fin (n + 2 - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + k)) (fun j ↦ b (j + k)) (n + 2 - k)).map
          Complex.ofReal)) :
    ∀ k, k < n + 1 →
      IsUnit (z • (1 : Matrix (Fin (n + 1 - k)) (Fin (n + 1 - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + k + 1)) (fun j ↦ b (j + k + 1)) (n + 1 - k)).map
          Complex.ofReal) := fun k hk ↦ by
  have h := hu (k + 1) (by omega) (by omega)
  have hsub : n + 2 - (k + 1) = n + 1 - k := by omega
  have ha : (fun j ↦ a (j + (k + 1))) = fun j ↦ a (j + k + 1) := funext fun j ↦ by rw [add_assoc]
  have hb : (fun j ↦ b (j + (k + 1))) = fun j ↦ b (j + k + 1) := funext fun j ↦ by rw [add_assoc]
  rw [ha, hb] at h; exact hsub ▸ h

private lemma jacobiResolvent_zero_zero_eq_inv_cfDenom_aux :
    ∀ (N : ℕ) (a b : ℕ → ℝ) (z : ℂ),
      (∀ k, k < N → IsUnit (z • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + k)) (fun j ↦ b (j + k)) (N - k)).map
          Complex.ofReal)) →
      ∀ (hN : 0 < N),
        jacobiCFDenom a b N z ≠ 0 ∧
        jacobiResolvent a b N z ⟨0, hN⟩ ⟨0, hN⟩ = (jacobiCFDenom a b N z)⁻¹
  | 0, _, _, _, _, hN => absurd hN (by omega)
  | 1, a, b, z, hu, _ => by
    set M : Matrix (Fin 1) (Fin 1) ℂ :=
      z • 1 - (Polynomial.jacobiMatrix a b 1).map Complex.ofReal
    have hdet : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (by simpa [M] using hu 0 (by omega))
    have hmul : (z - (a 0 : ℂ)) * M⁻¹ 0 0 = 1 := by
      simpa [M, Matrix.mul_apply, Fin.sum_univ_one] using
        congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
    exact ⟨by simpa using left_ne_zero_of_mul_eq_one hmul, by
      dsimp only [jacobiResolvent]; rw [jacobiCFDenom_one]; exact eq_inv_of_mul_eq_one_right hmul⟩
  | n + 2, a, b, z, hu, _ => by
    have hu' := tail_isUnit_shift fun k _ hk ↦ hu k hk
    obtain ⟨_, hIH⟩ := jacobiResolvent_zero_zero_eq_inv_cfDenom_aux
      (n + 1) (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) z hu' (by omega)
    have hIH' : jacobiResolvent (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) (n + 1) z 0 0 =
        (jacobiCFDenom (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) (n + 1) z)⁻¹ := hIH
    have hstep := (jacobi_schur_block a b (n + 1) z (by simpa using hu' 0 (by omega))).2
      (by simpa using hu 0 (by omega))
    rw [hIH', ← div_eq_mul_inv] at hstep; exact hstep

/-- **Resolvent-continued fraction identity**: when every trailing principal submatrix of `zI - J`
is invertible, `[(zI - J)⁻¹]₀₀ = (jacobiCFDenom a b N z)⁻¹` and the denominator is nonzero. -/
theorem jacobiResolvent_zero_zero_eq_inv_cfDenom (a b : ℕ → ℝ) {N : ℕ} [NeZero N] {z : ℂ}
    (hu : ∀ k, k < N → IsUnit (z • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
      (Polynomial.jacobiMatrix (fun j ↦ a (j + k)) (fun j ↦ b (j + k)) (N - k)).map
        Complex.ofReal)) :
    jacobiCFDenom a b N z ≠ 0 ∧ jacobiResolvent a b N z 0 0 = (jacobiCFDenom a b N z)⁻¹ :=
  jacobiResolvent_zero_zero_eq_inv_cfDenom_aux N a b z hu (Nat.pos_of_ne_zero (NeZero.ne N))

/-- Off the real axis (`z.im ≠ 0`), every trailing submatrix of `zI - J` is invertible and the
`(0, 0)` resolvent equals `(jacobiCFDenom a b N z)⁻¹`. -/
theorem jacobiResolvent_zero_zero_eq_inv_cfDenom_of_im_ne_zero (a b : ℕ → ℝ) {N : ℕ} [NeZero N]
    {z : ℂ} (hz : z.im ≠ 0) :
    jacobiCFDenom a b N z ≠ 0 ∧ jacobiResolvent a b N z 0 0 = (jacobiCFDenom a b N z)⁻¹ :=
  jacobiResolvent_zero_zero_eq_inv_cfDenom a b fun _ _ ↦
    isUnit_smul_one_sub_jacobiMatrix_of_im_ne_zero _ _ _ hz

/-- Every nonzero eigenvector of a Jacobi matrix with nonzero off-diagonals has `v 0 ≠ 0`. -/
theorem jacobi_eigenvector_zero_ne_zero {a b : ℕ → ℝ} {N : ℕ} [NeZero N]
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) {lam : ℝ} {v : Fin N → ℝ}
    (hv : Polynomial.jacobiMatrix a b N *ᵥ v = lam • v) (hne : v ≠ 0) : v 0 ≠ 0 := by
  intro hv0; have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hall : ∀ m (hm : m < N), v ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; match m with
      | 0 => exact hv0
      | 1 =>
        have hrow := congrFun hv ⟨0, hN⟩
        rw [jacobiMatrix_mulVec_apply, dite_eq_right (by simp), dite_eq_left (by simpa using hm)]
          at hrow
        simp only [zero_add, Pi.smul_apply, smul_eq_mul, show v ⟨0, hN⟩ = 0 from hv0,
          mul_zero] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb 1 le_rfl hm)
      | k + 2 =>
        have hrow := congrFun hv ⟨k + 1, by omega⟩
        rw [jacobiMatrix_mulVec_apply, dite_eq_left (by simp), dite_eq_left (by simpa using hm)]
          at hrow
        simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, ih k (by omega) (by omega),
          ih (k + 1) (by omega) (by omega), mul_zero, zero_add] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb (k + 2) (by omega) hm)
  exact hne (funext fun i ↦ hall i.1 i.2)

/-- For a Jacobi matrix with nonzero off-diagonals, all eigenvalues are simple (`Injective`). -/
theorem jacobi_eigenvalues_injective {a b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) :
    Function.Injective (Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues := by
  cases N with
  | zero => intro i; exact i.elim0
  | succ n =>
    set hJ := Polynomial.jacobiMatrix_isHermitian a b (n + 1)
    intro i j hij; by_contra hne
    let w : Fin (n + 1) → ℝ :=
      hJ.eigenvectorBasis j 0 • ⇑(hJ.eigenvectorBasis i) -
      hJ.eigenvectorBasis i 0 • ⇑(hJ.eigenvectorBasis j)
    have hw_eig : Polynomial.jacobiMatrix a b (n + 1) *ᵥ w = hJ.eigenvalues i • w := by
      dsimp only [w]
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hJ.mulVec_eigenvectorBasis,
        hJ.mulVec_eigenvectorBasis, hij, smul_sub, smul_comm (hJ.eigenvectorBasis j 0),
        smul_comm (hJ.eigenvectorBasis i 0)]
    have hw_zero : w = 0 := by
      by_contra hwn
      exact jacobi_eigenvector_zero_ne_zero hb hw_eig hwn
        (by simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have hinner : inner ℝ (hJ.eigenvectorBasis i)
        ((hJ.eigenvectorBasis j 0) • hJ.eigenvectorBasis i -
          (hJ.eigenvectorBasis i 0) • hJ.eigenvectorBasis j) = 0 := by
      rw [show (hJ.eigenvectorBasis j 0) • hJ.eigenvectorBasis i -
          (hJ.eigenvectorBasis i 0) • hJ.eigenvectorBasis j = 0 from
        WithLp.ofLp_injective 2 hw_zero, inner_zero_right]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hJ.eigenvectorBasis.orthonormal.1 i, one_pow, hJ.eigenvectorBasis.orthonormal.2 hne,
      mul_one, mul_zero, sub_zero] at hinner
    exact jacobi_eigenvector_zero_ne_zero hb (hJ.mulVec_eigenvectorBasis j)
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hJ.eigenvectorBasis.orthonormal.ne_zero j)) hinner

/-- Eigenvalues of a Jacobi matrix with nonzero off-diagonals are strictly increasing. -/
theorem jacobi_eigenvalues_strictMono {a b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) :
    StrictMono (Polynomial.jacobiMatrix_isHermitian a b N).eigenvaluesInc := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  refine hJ.eigenvaluesInc_mono.strictMono_of_injective fun i j hij ↦ ?_
  rw [eigenvaluesInc_eq_eigenvalues hJ i, eigenvaluesInc_eq_eigenvalues hJ j] at hij
  exact Fin.rev_injective ((Fintype.equivOfCardEq (Fintype.card_fin _)).injective
    (jacobi_eigenvalues_injective hb hij))

/-- No eigenvalue of a strict `(N + 1) × (N + 1)` Jacobi matrix is an eigenvalue of its trailing
`N × N` principal submatrix. -/
theorem jacobi_eigenvalue_not_mem_trailing {a b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ k, 1 ≤ k → k < N + 1 → b k ≠ 0) (i : Fin (Fintype.card (Fin (N + 1))))
    (j : Fin (Fintype.card (Fin N))) :
    (Polynomial.jacobiMatrix_isHermitian a b (N + 1)).eigenvaluesInc i ≠
      (Polynomial.jacobiMatrix_isHermitian
        (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) N).eigenvaluesInc j := by
  cases N with
  | zero => exact j.elim0
  | succ m =>
    intro heq
    set J := Polynomial.jacobiMatrix a b (m + 2)
    set J' := Polynomial.jacobiMatrix (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1)
    set hJ := Polynomial.jacobiMatrix_isHermitian a b (m + 2)
    set hJ' := Polynomial.jacobiMatrix_isHermitian (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1)
    let i' : Fin (m + 2) := Fintype.equivOfCardEq (Fintype.card_fin _) i.rev
    let j' : Fin (m + 1) := Fintype.equivOfCardEq (Fintype.card_fin _) j.rev
    have heq' : hJ.eigenvalues i' = hJ'.eigenvalues j' := by
      rwa [eigenvaluesInc_eq_eigenvalues hJ i, eigenvaluesInc_eq_eigenvalues hJ' j] at heq
    let v : Fin (m + 2) → ℝ := ⇑(hJ.eigenvectorBasis i')
    let w : Fin (m + 1) → ℝ := ⇑(hJ'.eigenvectorBasis j')
    have hv : J *ᵥ v = hJ.eigenvalues i' • v := hJ.mulVec_eigenvectorBasis i'
    have hw : J' *ᵥ w = hJ.eigenvalues i' • w := heq' ▸ hJ'.mulVec_eigenvectorBasis j'
    have hrel : J' *ᵥ (v ∘ Fin.succ) - hJ.eigenvalues i' • (v ∘ Fin.succ) =
        -(b 1 * v 0) • (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
      ext r
      have hrow : J r.succ 0 * v 0 + (J' *ᵥ (v ∘ Fin.succ)) r = hJ.eigenvalues i' * v r.succ := by
        have h1 := congrFun hv r.succ
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have hsub : ∀ c : Fin (m + 1), J r.succ c.succ = J' r c := fun c ↦
          congrFun (congrFun (jacobiMatrix_submatrix_succ a b (m + 1)) r) c
        simpa only [hsub, Function.comp_apply] using h1
      have hcol : J r.succ 0 = (b 1) * (Pi.single 0 1 : Fin (m + 1) → ℝ) r := by
        have hsym : J r.succ 0 = J 0 r.succ :=
          congrFun (congrFun (Polynomial.jacobiMatrix_isSymm a b (m + 2)).eq 0) r.succ
        rw [hsym]; dsimp only [J]; rw [jacobiMatrix_zero_succ]; by_cases hr : r = 0 <;> simp [hr]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [hcol] at hrow; linarith
    have hdot0 : w ⬝ᵥ (J' *ᵥ (v ∘ Fin.succ) - hJ.eigenvalues i' • (v ∘ Fin.succ)) = 0 := by
      have hsym : w ᵥ* J' = J' *ᵥ w := by
        rw [← vecMul_transpose, (Polynomial.jacobiMatrix_isSymm _ _ _).eq]
      rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hsym, hw, smul_dotProduct,
        smul_eq_mul, sub_self]
    rw [hrel, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, neg_mul, neg_eq_zero]
      at hdot0
    have hv0 : v 0 ≠ 0 := jacobi_eigenvector_zero_ne_zero hb hv
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hJ.eigenvectorBasis.orthonormal.ne_zero i'))
    have hw0 : w 0 ≠ 0 := jacobi_eigenvector_zero_ne_zero (fun k hk1 hkm ↦ hb (k + 1) (by omega)
      (by omega)) (hJ'.mulVec_eigenvectorBasis j')
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hJ'.eigenvectorBasis.orthonormal.ne_zero j'))
    exact mul_ne_zero (mul_ne_zero (hb 1 le_rfl (by omega)) hv0) hw0 hdot0

/-- **Strict Cauchy interlacing for strict Jacobi matrices**: the eigenvalues of the trailing
`N × N` submatrix strictly interlace those of the `(N + 1) × (N + 1)` Jacobi matrix. -/
theorem jacobi_strict_interlacing {a b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ k, 1 ≤ k → k < N + 1 → b k ≠ 0) (k : Fin (Fintype.card (Fin N))) :
    (Polynomial.jacobiMatrix_isHermitian a b (N + 1)).eigenvaluesInc
        (Fin.cast (by simp) k.castSucc) <
      (Polynomial.jacobiMatrix_isHermitian
        (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).eigenvaluesInc k ∧
    (Polynomial.jacobiMatrix_isHermitian
        (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N).eigenvaluesInc k <
      (Polynomial.jacobiMatrix_isHermitian a b (N + 1)).eigenvaluesInc
        (Fin.cast (by simp) k.succ) := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b (N + 1)
  set hJ' := Polynomial.jacobiMatrix_isHermitian (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) N
  let f : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective N⟩
  have hinter := Matrix.Interlaces.submatrix hJ f
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr
    (jacobiMatrix_submatrix_succ a b N) (hJ.submatrix f) hJ'
  have hlo := hinter.le_eigenvaluesInc k; have hhi := hinter.eigenvaluesInc_le k
  rw [hcongr] at hlo hhi
  rw [show Fin.castLE hinter.card_le k = Fin.cast (by simp) k.castSucc from Fin.ext (by simp)]
    at hlo
  rw [show (⟨k.1 + (Fintype.card (Fin (N + 1)) - Fintype.card (Fin N)),
      by have := k.2; simp at *; omega⟩ : Fin (Fintype.card (Fin (N + 1)))) =
      Fin.cast (by simp) k.succ from Fin.ext (by simp)] at hhi
  exact ⟨lt_of_le_of_ne hlo (jacobi_eigenvalue_not_mem_trailing hb _ k),
    lt_of_le_of_ne hhi (jacobi_eigenvalue_not_mem_trailing hb _ k).symm⟩

/-- **Spectral partial-fraction expansion** of the `(0, 0)` resolvent away from eigenvalues. -/
theorem jacobiResolvent_zero_zero_spectral (a b : ℕ → ℝ) {N : ℕ} [NeZero N] {z : ℂ}
    (hz : ∀ k : Fin N, z ≠ ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ)) :
    jacobiResolvent a b N z 0 0 =
      ∑ k : Fin N,
        ((((Polynomial.jacobiMatrix_isHermitian a b N).eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ) /
          (z - ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ)) := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  obtain ⟨hUU, hU'U, hfactor⟩ := spectral_smul_one_sub hJ z
  set Uc := (hJ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal
  let D := Matrix.diagonal fun k : Fin N ↦ z - (hJ.eigenvalues k : ℂ)
  let Dinv := Matrix.diagonal fun k : Fin N ↦ (z - (hJ.eigenvalues k : ℂ))⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))
    · rfl
  have hmul : (Uc * D * Ucᵀ) * (Uc * Dinv * Ucᵀ) = 1 := by
    calc (Uc * D * Ucᵀ) * (Uc * Dinv * Ucᵀ)
        = Uc * D * (Ucᵀ * Uc) * Dinv * Ucᵀ := by simp only [Matrix.mul_assoc]
      _ = Uc * (D * Dinv) * Ucᵀ := by rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hUU]
  dsimp only [jacobiResolvent]; rw [hfactor, Matrix.inv_eq_right_inv hmul]
  simp only [Matrix.mul_apply, Dinv, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Uc, Matrix.map_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, sq, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- **Residue formula**: for a strict Jacobi matrix, the residue of `G₀₀(z)` at eigenvalue `E_k`
equals `(ψ_k 0)^2 > 0`. -/
theorem jacobiResolvent_residue {a b : ℕ → ℝ} {N : ℕ} [NeZero N]
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) (k : Fin N) :
    0 < ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvectorBasis k 0) ^ 2 ∧
    Tendsto (fun z : ℂ ↦
        (z - ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ)) *
          jacobiResolvent a b N z 0 0)
      (𝓝[≠] ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ))
      (𝓝 ((((Polynomial.jacobiMatrix_isHermitian a b N).eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ)) := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  have hψ0 : hJ.eigenvectorBasis k 0 ≠ 0 :=
    jacobi_eigenvector_zero_ne_zero hb (hJ.mulVec_eigenvectorBasis k)
      ((WithLp.ofLp_eq_zero 2).ne.mpr (hJ.eigenvectorBasis.orthonormal.ne_zero k))
  refine ⟨sq_pos_of_ne_zero hψ0, ?_⟩
  set Ek : ℂ := (hJ.eigenvalues k : ℂ)
  let term (j : Fin N) (z : ℂ) : ℂ :=
    (z - Ek) * ((((hJ.eigenvectorBasis j 0) ^ 2 : ℝ) : ℂ) / (z - (hJ.eigenvalues j : ℂ)))
  have hne_ej : ∀ j ∈ Finset.univ.erase k, Ek - (hJ.eigenvalues j : ℂ) ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1
      (jacobi_eigenvalues_injective hb (Complex.ofReal_injective h)).symm
  have havoid : (⋂ j ∈ Finset.univ.erase k, {(hJ.eigenvalues j : ℂ)}ᶜ) ∈ 𝓝 Ek :=
    (Filter.biInter_finset_mem _).mpr fun j hj ↦
      isOpen_compl_singleton.mem_nhds (sub_ne_zero.mp (hne_ej j hj))
  have hev : ∀ᶠ z in 𝓝[≠] Ek, (z - Ek) * jacobiResolvent a b N z 0 0 =
      (((hJ.eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ) + ∑ j ∈ Finset.univ.erase k, term j z := by
    filter_upwards [nhdsWithin_le_nhds havoid, self_mem_nhdsWithin] with z hz_av hz_ne
    have hz_all : ∀ j : Fin N, z ≠ (hJ.eigenvalues j : ℂ) := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; exact hz_ne
      · exact Set.mem_iInter₂.mp hz_av j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
    rw [jacobiResolvent_zero_zero_spectral a b hz_all, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), mul_div_cancel₀ _ (sub_ne_zero.mpr hz_ne)]
  have hsum : Tendsto (fun z : ℂ ↦ ∑ j ∈ Finset.univ.erase k, term j z) (𝓝[≠] Ek) (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _j ∈ Finset.univ.erase k, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hc : ContinuousAt (term j) Ek := (continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (hne_ej j hj))
    simpa [term] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℂ ↦ (((hJ.eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ) +
      ∑ j ∈ Finset.univ.erase k, term j z)
      (𝓝[≠] Ek) (𝓝 ((((hJ.eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ))) := by
    simpa using tendsto_const_nhds.add hsum
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Derivative at every eigenvalue `E_k` of a strict Jacobi matrix of the analytic extension
of `(G₀₀(z))⁻¹` (set to `0` at the pole `z = E_k`): `(G₀₀⁻¹)'(E_k) = ((ψ_k 0)^2)⁻¹`. -/
theorem hasDerivAt_inv_jacobiResolvent_zero_zero {a b : ℕ → ℝ} {N : ℕ} [NeZero N]
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) (k : Fin N) :
    HasDerivAt
      (Function.update (fun z : ℂ ↦ (jacobiResolvent a b N z 0 0)⁻¹)
        ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ) 0)
      ((((Polynomial.jacobiMatrix_isHermitian a b N).eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ)⁻¹
      ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ) := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N
  set Ek : ℂ := (hJ.eigenvalues k : ℂ)
  obtain ⟨hpos, hres⟩ := jacobiResolvent_residue hb k
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hres.inv₀ (Complex.ofReal_ne_zero.mpr hpos.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z ≠ Ek := hz
  simp only [slope_def_field, Function.update_of_ne hzne, Function.update_self, sub_zero,
    div_eq_inv_mul, mul_inv, Ek]

private lemma continuousAt_jacobiCFDenom_of_isUnit :
    ∀ (N : ℕ) (a b : ℕ → ℝ) (z : ℂ),
      (∀ k, k < N → IsUnit (z • (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + k)) (fun j ↦ b (j + k)) (N - k)).map
          Complex.ofReal)) → ContinuousAt (jacobiCFDenom a b N) z
  | 0, _, _, _, _ => continuousAt_const
  | 1, _, _, _, _ => continuousAt_id.sub continuousAt_const
  | n + 2, _, _, z, hu =>
    have hu' := tail_isUnit_shift fun k _ hk ↦ hu k hk
    (continuousAt_id.sub continuousAt_const).sub
      (continuousAt_const.div (continuousAt_jacobiCFDenom_of_isUnit (n + 1) _ _ z hu')
        (jacobiResolvent_zero_zero_eq_inv_cfDenom _ _ hu').1)

/-- **Backward-recurrence derivative residue formula**: when all proper trailing submatrices
`1 ≤ m < N` are invertible at `E_k`, `deriv (jacobiCFDenom a b N) E_k = ((ψ_k 0)^2)⁻¹`. -/
theorem deriv_jacobiCFDenom_eq_inv_sq {a b : ℕ → ℝ} {N : ℕ} [NeZero N]
    (hb : ∀ k, 1 ≤ k → k < N → b k ≠ 0) (k : Fin N)
    (htail : ∀ m, 1 ≤ m → m < N →
      IsUnit (((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ) •
        (1 : Matrix (Fin (N - m)) (Fin (N - m)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + m)) (fun j ↦ b (j + m)) (N - m)).map
          Complex.ofReal)) :
    deriv (jacobiCFDenom a b N) ((Polynomial.jacobiMatrix_isHermitian a b N).eigenvalues k : ℂ) =
      ((((Polynomial.jacobiMatrix_isHermitian a b N).eigenvectorBasis k 0) ^ 2 : ℝ) : ℂ)⁻¹ := by
  set hJ := Polynomial.jacobiMatrix_isHermitian a b N; set Ek : ℂ := (hJ.eigenvalues k : ℂ)
  set invExt : ℂ → ℂ := Function.update (fun z : ℂ ↦ (jacobiResolvent a b N z 0 0)⁻¹) Ek 0
  have hderiv := hasDerivAt_inv_jacobiResolvent_zero_zero (a := a) hb k
  have hall : ∀ᶠ z in 𝓝[≠] Ek, ∀ m : Fin N,
      IsUnit (z • (1 : Matrix (Fin (N - m.1)) (Fin (N - m.1)) ℂ) -
        (Polynomial.jacobiMatrix (fun j ↦ a (j + m.1)) (fun j ↦ b (j + m.1)) (N - m.1)).map
          Complex.ofReal) := by
    rw [Filter.eventually_all]; intro m
    set hJm := Polynomial.jacobiMatrix_isHermitian
      (fun j ↦ a (j + m.1)) (fun j ↦ b (j + m.1)) (N - m.1)
    have hmem : (⋂ r : Fin (N - m.1), {(hJm.eigenvalues r : ℂ)}ᶜ ∩ {Ek}ᶜ) ∈ 𝓝[≠] Ek :=
      Filter.iInter_mem.mpr fun r ↦ Filter.inter_mem (by
        by_cases hre : Ek = (hJm.eigenvalues r : ℂ)
        · rw [← hre]; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hre)) self_mem_nhdsWithin
    exact Filter.mem_of_superset hmem fun z hz ↦
      (isUnit_smul_one_sub_jacobiMatrix_iff _ _ _ z).mpr fun r ↦ (Set.mem_iInter.mp hz r).1
  have hev_eq : jacobiCFDenom a b N =ᶠ[𝓝[≠] Ek] invExt := by
    filter_upwards [hall, self_mem_nhdsWithin] with z hz hzne
    have hze : z ≠ Ek := hzne
    dsimp only [invExt]
    rw [Function.update_of_ne hze,
      (jacobiResolvent_zero_zero_eq_inv_cfDenom a b fun m hm ↦ hz ⟨m, hm⟩).2, inv_inv]
  have hcont_cf : ContinuousAt (jacobiCFDenom a b N) Ek := by
    match N, ‹NeZero N›, htail with
    | 0, h0, _ => exact absurd rfl h0.out
    | 1, _, _ => exact continuousAt_id.sub continuousAt_const
    | n + 2, _, ht =>
      have hu' := tail_isUnit_shift ht
      exact (continuousAt_id.sub continuousAt_const).sub
        (continuousAt_const.div (continuousAt_jacobiCFDenom_of_isUnit (n + 1) _ _ Ek hu')
          (jacobiResolvent_zero_zero_eq_inv_cfDenom _ _ hu').1)
  have hval_cf : jacobiCFDenom a b N Ek = invExt Ek :=
    tendsto_nhds_unique (hcont_cf.tendsto.mono_left nhdsWithin_le_nhds)
      ((hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev_eq.mono fun _ h ↦ h.symm))
  have hev_nhds : jacobiCFDenom a b N =ᶠ[𝓝 Ek] invExt := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hev_eq
    filter_upwards [hev_eq] with z hz; by_cases hze : z = Ek
    · subst hze; exact hval_cf
    · exact hz hze
  exact (hderiv.congr_of_eventuallyEq hev_nhds).deriv

/-! ### Section 4: Second-Order Perturbative Eigenvalue Expansion -/

/-- Second-order Rayleigh–Schrödinger perturbative eigenvalue approximation
`a_k + ε^2 * (b_k^2 / (a_k - a_{k-1}) + b_{k+1}^2 / (a_k - a_{k+1}))` for the scaled Jacobi
matrix `J(a, ε b)` (`eq:eigenvalue_perturbative`). -/
def jacobiPerturbativeEigenvalue (a b : ℕ → ℝ) (N : ℕ) (k : Fin N) (ε : ℝ) : ℝ :=
  a k.1 + ε ^ 2 *
    ((if 0 < k.1 then (b k.1) ^ 2 / (a k.1 - a (k.1 - 1)) else 0) +
     (if k.1 + 1 < N then (b (k.1 + 1)) ^ 2 / (a k.1 - a (k.1 + 1)) else 0))

/-- At `ε = 0`, `jacobiPerturbativeEigenvalue` reduces to the unperturbed diagonal `a k.1`. -/
@[simp] theorem jacobiPerturbativeEigenvalue_zero (a b : ℕ → ℝ) (N : ℕ) (k : Fin N) :
    jacobiPerturbativeEigenvalue a b N k 0 = a k.1 := by
  simp [jacobiPerturbativeEigenvalue]

private lemma jacobiMatrix_zero_eq_diagonal (a : ℕ → ℝ) (N : ℕ) :
    Polynomial.jacobiMatrix a (fun _ ↦ 0) N = Matrix.diagonal (fun i : Fin N ↦ a i.1) := by
  ext i j
  simp only [Polynomial.jacobiMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hij, ite_eq_right hne]; split_ifs <;> rfl

private lemma jacobiMatrix_scaled_sub_diag (a b : ℕ → ℝ) (N : ℕ) (ε : ℝ) :
    Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N - Matrix.diagonal (fun i : Fin N ↦ a i.1) =
      ε • Polynomial.jacobiMatrix (fun _ ↦ 0) b N := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.jacobiMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hij, ite_eq_right hne, ite_eq_right hne]
    split_ifs <;> ring

private lemma jacobiMatrix_scaled_mulVec_apply (a b : ℕ → ℝ) {N : ℕ} (ε : ℝ)
    (v : Fin N → ℝ) (i : Fin N) :
    (Polynomial.jacobiMatrix a (fun j ↦ ε * b j) N *ᵥ v) i =
      a i.1 * v i + ε * (Polynomial.jacobiMatrix (fun _ ↦ 0) b N *ᵥ v) i := by
  rw [jacobiMatrix_mulVec_apply, jacobiMatrix_mulVec_apply, zero_mul, add_zero]
  split_ifs <;> ring

private lemma exists_herm_eigenvalue_dist_le_of_residual {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) {w : Fin N → ℝ} (hw : 1 ≤ ∑ i : Fin N, (w i) ^ 2)
    (μ C_res : ℝ) (hC : 0 ≤ C_res)
    (hres : ∑ m : Fin N, ((H *ᵥ w - μ • w) m) ^ 2 ≤ C_res ^ 2) :
    ∃ (E : ℝ) (v : Fin N → ℝ), v ≠ 0 ∧ H *ᵥ v = E • v ∧ |E - μ| ≤ C_res := by
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw
    linarith
  let b := hH.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
  have hv_sq : 1 ≤ ∑ i : Fin N, ‖b.repr v i‖ ^ 2 := by
    have hparseval := b.sum_sq_norm_inner_right v
    simp_rw [← b.repr_apply_apply] at hparseval
    rw [hparseval, EuclideanSpace.norm_sq_eq]
    simpa [v, Real.norm_eq_abs, sq_abs] using hw
  let r : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (H *ᵥ w - μ • w)
  have hr_repr : ∀ i : Fin N, b.repr r i = (hH.eigenvalues i - μ) * b.repr v i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hinner : ∀ x y : EuclideanSpace ℝ (Fin N), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp :=
      fun x y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, hinner]
    change (⇑(b i)) ⬝ᵥ (H *ᵥ w - μ • w) = (hH.eigenvalues i - μ) * ((⇑(b i)) ⬝ᵥ w)
    have hHsym : Hᵀ = H := by simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq
    rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, hHsym,
      hH.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hparseval_r : ∑ i : Fin N, (hH.eigenvalues i - μ) ^ 2 * ‖b.repr v i‖ ^ 2 =
      ∑ m : Fin N, ((H *ᵥ w - μ • w) m) ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right r
    simp_rw [← b.repr_apply_apply, hr_repr, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [h1, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [r, Real.norm_eq_abs, sq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin N ↦ |hH.eigenvalues i - μ|) hneN
  have hsq : (hH.eigenvalues i₀ - μ) ^ 2 ≤ C_res ^ 2 := by
    calc (hH.eigenvalues i₀ - μ) ^ 2
        ≤ (hH.eigenvalues i₀ - μ) ^ 2 * ∑ i : Fin N, ‖b.repr v i‖ ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg _) hv_sq
      _ = ∑ i : Fin N, (hH.eigenvalues i₀ - μ) ^ 2 * ‖b.repr v i‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin N, (hH.eigenvalues i - μ) ^ 2 * ‖b.repr v i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (by rw [← sq_abs (hH.eigenvalues i₀ - μ), ← sq_abs (hH.eigenvalues i - μ)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2) (sq_nonneg _)
      _ = ∑ m : Fin N, ((H *ᵥ w - μ • w) m) ^ 2 := hparseval_r
      _ ≤ C_res ^ 2 := hres
  refine ⟨hH.eigenvalues i₀, ⇑(b i₀),
    (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero i₀),
    hH.mulVec_eigenvectorBasis i₀, abs_le.mpr (abs_le_of_sq_le_sq' hsq hC)⟩

/-- **Quantitative second-order perturbative eigenvalue bound** (`eq:eigenvalue_perturbative`):
for a Jacobi matrix `J(a, ε b)` with distinct diagonal entries `a_i ≠ a_j` (`i ≠ j`), a
3rd-order Rayleigh–Schrödinger trial vector witnesses an exact eigenpair `(E, v)` within
`C * ε^4` of `jacobiPerturbativeEigenvalue a b N k ε` for all `|ε| ≤ 1`. -/
theorem jacobi_eigenvalue_perturbative_bound (a b : ℕ → ℝ) (N : ℕ) (k : Fin N)
    (ha : ∀ i j : Fin N, i ≠ j → a i.1 ≠ a j.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∃ (E : ℝ) (v : Fin N → ℝ), v ≠ 0 ∧
        Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N *ᵥ v = E • v ∧
        |E - jacobiPerturbativeEigenvalue a b N k ε| ≤ C * ε ^ 4 := by
  let B : Matrix (Fin N) (Fin N) ℝ := Polynomial.jacobiMatrix (fun _ ↦ 0) b N
  let E₂ : ℝ :=
    (if 0 < k.1 then (b k.1) ^ 2 / (a k.1 - a (k.1 - 1)) else 0) +
    (if k.1 + 1 < N then (b (k.1 + 1)) ^ 2 / (a k.1 - a (k.1 + 1)) else 0)
  let R₀ (v : Fin N → ℝ) (i : Fin N) : ℝ := if i = k then 0 else v i / (a k.1 - a i.1)
  let c₀ : Fin N → ℝ := Pi.single k 1
  let c₁ : Fin N → ℝ := R₀ (B *ᵥ c₀)
  let c₂ : Fin N → ℝ := R₀ (B *ᵥ c₁ - E₂ • c₀)
  let c₃ : Fin N → ℝ := R₀ (B *ᵥ c₂ - E₂ • c₁)
  have hR₀_eq : ∀ v : Fin N → ℝ, v k = 0 → ∀ i : Fin N,
      (a i.1 - a k.1) * R₀ v i + v i = 0 := fun v hvk i ↦ by
    dsimp only [R₀]
    by_cases hik : i = k
    · subst hik; simp [hvk]
    · have hdiff : a k.1 - a i.1 ≠ 0 := sub_ne_zero.mpr (ha k i (Ne.symm hik))
      rw [ite_eq_right hik]; field_simp [hdiff]; ring
  have hBc₀_eval : ∀ i : Fin N, (B *ᵥ c₀) i =
      (if 0 < i.1 ∧ i.1 - 1 = k.1 then b i.1 else 0) +
      (if i.1 + 1 < N ∧ i.1 + 1 = k.1 then b (i.1 + 1) else 0) := fun i ↦ by
    rw [jacobiMatrix_mulVec_apply, zero_mul, add_zero]
    have h1 : (if h : 0 < i.1 then b i.1 * c₀ ⟨i.1 - 1, by omega⟩ else 0) =
        if 0 < i.1 ∧ i.1 - 1 = k.1 then b i.1 else 0 := by
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi]
        by_cases he : i.1 - 1 = k.1
        · dsimp only [c₀]
          rw [ite_eq_left ⟨hi, he⟩, show (⟨i.1 - 1, by omega⟩ : Fin N) = k from Fin.ext he,
            Pi.single_eq_same, mul_one]
        · dsimp only [c₀]
          rw [ite_eq_right (fun h ↦ he h.2),
            Pi.single_eq_of_ne (fun h ↦ he (congrArg Fin.val h)), mul_zero]
      · rw [dite_eq_right hi, ite_eq_right (fun h ↦ hi h.1)]
    have h2 : (if h : i.1 + 1 < N then b (i.1 + 1) * c₀ ⟨i.1 + 1, h⟩ else 0) =
        if i.1 + 1 < N ∧ i.1 + 1 = k.1 then b (i.1 + 1) else 0 := by
      by_cases hi : i.1 + 1 < N
      · rw [dite_eq_left hi]
        by_cases he : i.1 + 1 = k.1
        · dsimp only [c₀]
          rw [ite_eq_left ⟨hi, he⟩, show (⟨i.1 + 1, hi⟩ : Fin N) = k from Fin.ext he,
            Pi.single_eq_same, mul_one]
        · dsimp only [c₀]
          rw [ite_eq_right (fun h ↦ he h.2),
            Pi.single_eq_of_ne (fun h ↦ he (congrArg Fin.val h)), mul_zero]
      · rw [dite_eq_right hi, ite_eq_right (fun h ↦ hi h.1)]
    rw [h1, h2]
  have hBc₀_k : (B *ᵥ c₀) k = 0 := by
    rw [hBc₀_eval, ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega), add_zero]
  have hc₁_mod : ∀ i : Fin N, i.1 % 2 = k.1 % 2 → c₁ i = 0 := fun i him ↦ by
    dsimp only [c₁, R₀]
    by_cases hik : i = k
    · simp [hik]
    · rw [ite_eq_right hik, hBc₀_eval, ite_eq_right (fun h ↦ by omega),
        ite_eq_right (fun h ↦ by omega), add_zero, zero_div]
  have hBc₁_k : (B *ᵥ c₁ - E₂ • c₀) k = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      show c₀ k = 1 by dsimp only [c₀]; exact Pi.single_eq_same k 1,
      mul_one, sub_eq_zero, jacobiMatrix_mulVec_apply, zero_mul, add_zero]
    have hleft : (if h : 0 < k.1 then b k.1 * c₁ ⟨k.1 - 1, by omega⟩ else 0) =
        if 0 < k.1 then (b k.1) ^ 2 / (a k.1 - a (k.1 - 1)) else 0 := by
      by_cases hk : 0 < k.1
      · rw [dite_eq_left hk, ite_eq_left hk]
        have hne : (⟨k.1 - 1, by omega⟩ : Fin N) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [c₁, R₀]
        rw [ite_eq_right hne, hBc₀_eval,
          ite_eq_right (fun h ↦ by dsimp at h; omega),
          ite_eq_left (show (⟨k.1 - 1, by omega⟩ : Fin N).1 + 1 < N ∧
            (⟨k.1 - 1, by omega⟩ : Fin N).1 + 1 = k.1 by dsimp; omega), zero_add]
        dsimp only
        rw [show k.1 - 1 + 1 = k.1 by omega]
        ring
      · rw [dite_eq_right hk, ite_eq_right hk]
    have hright : (if h : k.1 + 1 < N then b (k.1 + 1) * c₁ ⟨k.1 + 1, h⟩ else 0) =
        if k.1 + 1 < N then (b (k.1 + 1)) ^ 2 / (a k.1 - a (k.1 + 1)) else 0 := by
      by_cases hk : k.1 + 1 < N
      · rw [dite_eq_left hk, ite_eq_left hk]
        have hne : (⟨k.1 + 1, hk⟩ : Fin N) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [c₁, R₀]
        rw [ite_eq_right hne, hBc₀_eval,
          ite_eq_left (show 0 < (⟨k.1 + 1, hk⟩ : Fin N).1 ∧
            (⟨k.1 + 1, hk⟩ : Fin N).1 - 1 = k.1 by dsimp; omega),
          ite_eq_right (fun h ↦ by dsimp at h; omega), add_zero]
        dsimp only
        ring
      · rw [dite_eq_right hk, ite_eq_right hk]
    rw [hleft, hright]
  have hc₂_mod : ∀ i : Fin N, i.1 % 2 ≠ k.1 % 2 → c₂ i = 0 := fun i him ↦ by
    have hik : i ≠ k := fun h ↦ him (by subst h; rfl)
    have hc₀i : c₀ i = 0 := by dsimp only [c₀]; exact Pi.single_eq_of_ne hik 1
    dsimp only [c₂, R₀]
    rw [ite_eq_right hik, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc₀i, mul_zero, sub_zero,
      jacobiMatrix_mulVec_apply, zero_mul, add_zero]
    have h1 : (if h : 0 < i.1 then b i.1 * c₁ ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi, hc₁_mod _ (by dsimp; omega), mul_zero]
      · rw [dite_eq_right hi]
    have h2 : (if h : i.1 + 1 < N then b (i.1 + 1) * c₁ ⟨i.1 + 1, h⟩ else 0) = 0 := by
      by_cases hi : i.1 + 1 < N
      · rw [dite_eq_left hi, hc₁_mod _ (by dsimp; omega), mul_zero]
      · rw [dite_eq_right hi]
    rw [h1, h2, add_zero, zero_div]
  have hBc₂_k : (B *ᵥ c₂ - E₂ • c₁) k = 0 := by
    have hc₁k : c₁ k = 0 := by simp [c₁, R₀]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc₁k, mul_zero, sub_zero,
      jacobiMatrix_mulVec_apply, zero_mul, add_zero]
    have h1 : (if h : 0 < k.1 then b k.1 * c₂ ⟨k.1 - 1, by omega⟩ else 0) = 0 := by
      by_cases hk : 0 < k.1
      · rw [dite_eq_left hk, hc₂_mod _ (by dsimp; omega), mul_zero]
      · rw [dite_eq_right hk]
    have h2 : (if h : k.1 + 1 < N then b (k.1 + 1) * c₂ ⟨k.1 + 1, h⟩ else 0) = 0 := by
      by_cases hk : k.1 + 1 < N
      · rw [dite_eq_left hk, hc₂_mod _ (by dsimp; omega), mul_zero]
      · rw [dite_eq_right hk]
    rw [h1, h2, add_zero]
  let r₄ : Fin N → ℝ := B *ᵥ c₃ - E₂ • c₂
  let r₅ : Fin N → ℝ := -E₂ • c₃
  let C : ℝ := ∑ m : Fin N, (|r₄ m| + |r₅ m|)
  refine ⟨C, Finset.sum_nonneg fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _), fun ε hε ↦ ?_⟩
  let w : Fin N → ℝ := c₀ + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃
  have hwk : w k = 1 := by
    have hc₁k : c₁ k = 0 := by simp [c₁, R₀]
    have hc₂k : c₂ k = 0 := by simp [c₂, R₀]
    have hc₃k : c₃ k = 0 := by simp [c₃, R₀]
    simp [w, c₀, hc₁k, hc₂k, hc₃k]
  have hw_sq : 1 ≤ ∑ i : Fin N, (w i) ^ 2 := by
    have hle : (w k) ^ 2 ≤ ∑ i : Fin N, (w i) ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    rwa [hwk, one_pow] at hle
  have hres_eq : Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N *ᵥ w -
      jacobiPerturbativeEigenvalue a b N k ε • w = ε ^ 4 • r₄ + ε ^ 5 • r₅ := by
    ext i
    have hBw : (B *ᵥ w) i = (B *ᵥ c₀) i + ε * (B *ᵥ c₁) i + ε ^ 2 * (B *ᵥ c₂) i +
        ε ^ 3 * (B *ᵥ c₃) i := by
      simp only [w, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (a i.1 - a k.1) * c₀ i = 0 := by
      by_cases hik : i = k
      · subst hik; simp
      · simp [c₀, Pi.single_eq_of_ne hik]
    have h1 := hR₀_eq (B *ᵥ c₀) hBc₀_k i
    have h2 := hR₀_eq (B *ᵥ c₁ - E₂ • c₀) hBc₁_k i
    have h3 := hR₀_eq (B *ᵥ c₂ - E₂ • c₁) hBc₂_k i
    change (a i.1 - a k.1) * c₁ i + (B *ᵥ c₀) i = 0 at h1
    change (a i.1 - a k.1) * c₂ i + ((B *ᵥ c₁) i - E₂ * c₀ i) = 0 at h2
    change (a i.1 - a k.1) * c₃ i + ((B *ᵥ c₂) i - E₂ * c₁ i) = 0 at h3
    rw [Pi.sub_apply, jacobiMatrix_scaled_mulVec_apply, hBw, Pi.smul_apply, smul_eq_mul]
    dsimp only [jacobiPerturbativeEigenvalue]
    simp only [w, r₄, r₅, E₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h0 + ε * h1 + ε ^ 2 * h2 + ε ^ 3 * h3
  have hres_sq : ∑ m : Fin N, ((Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N *ᵥ w -
      jacobiPerturbativeEigenvalue a b N k ε • w) m) ^ 2 ≤ (C * ε ^ 4) ^ 2 := by
    have hpt : ∀ m : Fin N, ((Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N *ᵥ w -
        jacobiPerturbativeEigenvalue a b N k ε • w) m) ^ 2 ≤
        ε ^ 8 * (|r₄ m| + |r₅ m|) ^ 2 := fun m ↦ by
      rw [hres_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hfactor : ε ^ 4 * r₄ m + ε ^ 5 * r₅ m = ε ^ 4 * (r₄ m + ε * r₅ m) := by ring
      rw [hfactor, mul_pow, show (ε ^ 4) ^ 2 = ε ^ 8 by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sq_abs (r₄ m + ε * r₅ m)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hmul : |ε| * |r₅ m| ≤ 1 * |r₅ m| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      linarith [abs_add_le (r₄ m) (ε * r₅ m), abs_mul ε (r₅ m)]
    calc ∑ m : Fin N, ((Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N *ᵥ w -
            jacobiPerturbativeEigenvalue a b N k ε • w) m) ^ 2
        ≤ ∑ m : Fin N, ε ^ 8 * (|r₄ m| + |r₅ m|) ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hpt m
      _ = ε ^ 8 * ∑ m : Fin N, (|r₄ m| + |r₅ m|) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ε ^ 8 * C ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_sq_le_sq_sum_of_nonneg fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by positivity)
      _ = (C * ε ^ 4) ^ 2 := by ring
  exact exists_herm_eigenvalue_dist_le_of_residual
    (Polynomial.jacobiMatrix_isHermitian a (fun i ↦ ε * b i) N) hw_sq
    (jacobiPerturbativeEigenvalue a b N k ε) (C * ε ^ 4)
    (mul_nonneg (Finset.sum_nonneg fun m _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by positivity)) hres_sq

open scoped Matrix.Norms.L2Operator in
private lemma exists_jacobi_eigenvaluesInc_lip (a b : ℕ → ℝ) (N : ℕ)
    (hmono : StrictMono (fun i : Fin N ↦ a i.1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ε : ℝ) (m : Fin (Fintype.card (Fin N))),
      |(Polynomial.jacobiMatrix_isHermitian a (fun i ↦ ε * b i) N).eigenvaluesInc m -
        a (Fin.cast (Fintype.card_fin N) m).1| ≤ |ε| * L := by
  let B : Matrix (Fin N) (Fin N) ℝ := Polynomial.jacobiMatrix (fun _ ↦ 0) b N
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i : Fin N ↦ a i.1)
  have hD : D.IsHermitian := by
    dsimp only [D]
    rw [← jacobiMatrix_zero_eq_diagonal a N]
    exact Polynomial.jacobiMatrix_isHermitian a (fun _ ↦ 0) N
  refine ⟨‖B‖, norm_nonneg B, fun ε m ↦ ?_⟩
  have hdiag : hD.eigenvaluesInc m = a (Fin.cast (Fintype.card_fin N) m).1 :=
    Matrix.IsHermitian.eigenvaluesInc_diagonal hmono.monotone hD m
  have hweyl :=
    (Polynomial.jacobiMatrix_isHermitian a (fun i ↦ ε * b i) N).abs_eigenvalues₀_sub_le_norm
      hD m.rev
  rw [← (Polynomial.jacobiMatrix_isHermitian a (fun i ↦ ε * b i) N).eigenvaluesInc_def,
    ← hD.eigenvaluesInc_def, hdiag, jacobiMatrix_scaled_sub_diag, norm_smul, Real.norm_eq_abs]
    at hweyl
  exact hweyl

/-- **Second-order perturbative eigenvalue asymptotics (`O(ε^4)`)** (`eq:eigenvalue_perturbative`):
when the unperturbed diagonal `a 0 < a 1 < ... < a (N - 1)` is strictly increasing, the `k`-th
ascending eigenvalue of `J(a, ε b)` satisfies
`λ_k(J(a, ε b)) - jacobiPerturbativeEigenvalue a b N k ε = O(ε^4)` as `ε → 0`. -/
theorem jacobi_eigenvalue_perturbative_isBigO (a b : ℕ → ℝ) (N : ℕ) (k : Fin N)
    (hmono : StrictMono (fun i : Fin N ↦ a i.1)) :
    (fun ε : ℝ ↦
      (Polynomial.jacobiMatrix_isHermitian a (fun i ↦ ε * b i) N).eigenvaluesInc
        ⟨k.1, by simp⟩ - jacobiPerturbativeEigenvalue a b N k ε) =O[nhds 0]
      (fun ε ↦ ε ^ 4) := by
  have ha : ∀ i j : Fin N, i ≠ j → a i.1 ≠ a j.1 := fun i j hij ↦ hmono.injective.ne hij
  obtain ⟨C, hC0, hC_bd⟩ := jacobi_eigenvalue_perturbative_bound a b N k ha
  obtain ⟨L, hL0, hL_bd⟩ := exists_jacobi_eigenvaluesInc_lip a b N hmono
  let S : Finset (Fin N) := Finset.univ.erase k
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS (fun m ↦ |a m.1 - a k.1|) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro m hm
      exact abs_pos.mpr (sub_ne_zero.mpr (ha m k (Finset.mem_erase.mp hm).1))
    · exact zero_lt_one
  have hδ_le : ∀ m : Fin N, m ≠ k → δ ≤ |a m.1 - a k.1| := fun m hmk ↦ by
    have hm : m ∈ S := Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩
    have hS : S.Nonempty := ⟨m, hm⟩
    dsimp only [δ]; rw [dite_eq_left hS]
    exact Finset.inf'_le (fun r ↦ |a r.1 - a k.1|) hm
  let E₂ : ℝ :=
    (if 0 < k.1 then (b k.1) ^ 2 / (a k.1 - a (k.1 - 1)) else 0) +
    (if k.1 + 1 < N then (b (k.1 + 1)) ^ 2 / (a k.1 - a (k.1 + 1)) else 0)
  let r : ℝ :=
    min 1 (min (δ / (3 * (L + 1))) (min (δ / (3 * (|E₂| + 1))) (δ / (3 * (C + 1)))))
  have hr_pos : 0 < r := lt_min zero_lt_one (lt_min (div_pos hδ_pos (by positivity))
    (lt_min (div_pos hδ_pos (by positivity)) (div_pos hδ_pos (by positivity))))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrL : r * L < δ / 3 := by
    have hr_le : r ≤ δ / (3 * (L + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : r * L ≤ (δ / (3 * (L + 1))) * L := mul_le_mul_of_nonneg_right hr_le hL0
    have hlt : (δ / (3 * (L + 1))) * L < δ / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hmul.trans_lt hlt
  have hrE : r * |E₂| < δ / 3 := by
    have hr_le : r ≤ δ / (3 * (|E₂| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul : r * |E₂| ≤ (δ / (3 * (|E₂| + 1))) * |E₂| :=
      mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
    have hlt : (δ / (3 * (|E₂| + 1))) * |E₂| < δ / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg E₂]
    exact hmul.trans_lt hlt
  have hrC : r * C < δ / 3 := by
    have hr_le : r ≤ δ / (3 * (C + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : r * C ≤ (δ / (3 * (C + 1))) * C := mul_le_mul_of_nonneg_right hr_le hC0
    have hlt : (δ / (3 * (C + 1))) * C < δ / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hmul.trans_lt hlt
  have hev : ∀ᶠ ε : ℝ in nhds 0, |ε| < r := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with ε hε
    exact abs_lt.mpr hε
  refine Asymptotics.IsBigO.of_bound C (hev.mono fun ε hε ↦ ?_)
  have hε1 : |ε| ≤ 1 := hε.le.trans hr1
  have hε2 : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) hε1 (by decide)
  have hε4 : ε ^ 4 ≤ |ε| := by
    rw [show ε ^ 4 = |ε| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact pow_le_of_le_one (abs_nonneg _) hε1 (by decide)
  obtain ⟨E, v, hvne, heig, hE_bd⟩ := hC_bd ε hε1
  have hdet0 : ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (Polynomial.jacobiMatrix a (fun i ↦ ε * b i) N).map Complex.ofReal).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
    · intro hv0
      apply hvne; ext i
      exact Complex.ofReal_injective (congrFun hv0 i)
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hrow := congrFun heig i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
        dotProduct, Matrix.map_apply]
      have heq : (E : ℂ) * (v i : ℂ) -
          ∑ j : Fin N, ((Polynomial.jacobiMatrix a (fun r ↦ ε * b r) N i j : ℝ) : ℂ) *
            (v j : ℂ) = (((E * v i -
              (Polynomial.jacobiMatrix a (fun r ↦ ε * b r) N *ᵥ v) i : ℝ)) : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [heq, hrow, Pi.smul_apply, smul_eq_mul, sub_self, Complex.ofReal_zero]
  obtain ⟨m, hmE⟩ := (det_smul_one_sub_jacobiMatrix_eq_zero_iff_eigenvaluesInc a
    (fun i ↦ ε * b i) N E).mp hdet0
  let j : Fin N := Fin.cast (Fintype.card_fin N) m
  have hjk : j = k := by
    by_contra hne
    have hlip : |E - a j.1| ≤ |ε| * L := by
      simpa [hmE, j] using hL_bd ε m
    have h1 : |E - a j.1| < δ / 3 :=
      hlip.trans_lt ((mul_le_mul_of_nonneg_right hε.le hL0).trans_lt hrL)
    have h2 : |E - jacobiPerturbativeEigenvalue a b N k ε| < δ / 3 := by
      have hC_lt : C * ε ^ 4 ≤ C * |ε| := mul_le_mul_of_nonneg_left hε4 hC0
      have hC_eps : C * |ε| < δ / 3 :=
        (mul_le_mul_of_nonneg_left hε.le hC0).trans_lt (by rw [mul_comm]; exact hrC)
      exact hE_bd.trans_lt (hC_lt.trans_lt hC_eps)
    have h3 : |jacobiPerturbativeEigenvalue a b N k ε - a k.1| < δ / 3 := by
      dsimp only [jacobiPerturbativeEigenvalue]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have hE_le : ε ^ 2 * |E₂| ≤ |ε| * |E₂| := mul_le_mul_of_nonneg_right hε2 (abs_nonneg _)
      exact hE_le.trans_lt ((mul_le_mul_of_nonneg_right hε.le (abs_nonneg _)).trans_lt hrE)
    have htri : |a j.1 - a k.1| ≤ |E - a j.1| + |E - jacobiPerturbativeEigenvalue a b N k ε| +
        |jacobiPerturbativeEigenvalue a b N k ε - a k.1| := by
      have hsum : a j.1 - a k.1 = -(E - a j.1) +
          (E - jacobiPerturbativeEigenvalue a b N k ε) +
          (jacobiPerturbativeEigenvalue a b N k ε - a k.1) := by ring
      rw [hsum]
      linarith [abs_add_le (-(E - a j.1)) (E - jacobiPerturbativeEigenvalue a b N k ε),
        abs_add_le (-(E - a j.1) + (E - jacobiPerturbativeEigenvalue a b N k ε))
          (jacobiPerturbativeEigenvalue a b N k ε - a k.1), abs_neg (E - a j.1)]
    linarith [hδ_le j hne]
  have hm_eq : m = ⟨k.1, by simp⟩ := Fin.ext (by simpa [j] using congrArg Fin.val hjk)
  rw [hm_eq] at hmE
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ε ^ 4), ← hmE]
  exact hE_bd

end

end Papers.arxiv_2601_04407

end
