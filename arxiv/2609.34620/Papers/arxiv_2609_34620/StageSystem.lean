module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Outrata, Aman Rani, "Spectral
   analysis of a class of IRK stage preconditioners for linear wave equations",
   arXiv:2609.34620, https://arxiv.org/abs/2609.34620. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Semi-Discrete Wave IRK Stage Systems and Matrix Pencil Reductions

This module formalizes the semi-discrete wave ODE system, its implicit Runge-Kutta (IRK) stage
linear system and Kronecker stage preconditioners, Butcher's reformulation, simultaneous
diagonalization of symmetric positive-definite matrix pencils, and the Kronecker mode-grouping
block-diagonal reduction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34620.upperNilpotentTwo`, `Papers.arxiv_2609_34620.waveMassMatrix`,
  `Papers.arxiv_2609_34620.waveSpatialMatrix`,
  `Papers.arxiv_2609_34620.waveMassMatrix_mulVec_deriv_eq_iff`: companion block matrices
  $\mathsf{M} = I_2 \otimes M$, $\mathsf{B} = J_2 \otimes M - J_2^\top \otimes E$, and equivalence
  of $\mathsf{M} w_t = \mathsf{B} w + b$ with $M u_{tt} + E u = f$.
* `Papers.arxiv_2609_34620.kroneckerWaveBlock`, `Papers.arxiv_2609_34620.irkStageMatrix`,
  `Papers.arxiv_2609_34620.irkPreconditioner`,
  `Papers.arxiv_2609_34620.irkButcherReformulatedMatrix`: Kronecker stage operators
  $\mathcal{Z}$, $\mathcal{T}$, $\mathcal{P}$, and Butcher's reformulation
  (`irkStageMatrix_eq_mul_irkButcherReformulatedMatrix_mul`,
  `irkStageMatrix_mulVec_eq_iff_reformulated`).
* `Papers.arxiv_2609_34620.IsPencilDiagonalization` and
  `Papers.arxiv_2609_34620.exists_isPencilDiagonalization_of_posDef_isSymm`: matrix pencil
  diagonalization $U^\top M V = \Lambda_M$, $U^\top E V = \Lambda_E$ and simultaneous congruence
  diagonalization for real symmetric positive-definite pencils.
* `Papers.arxiv_2609_34620.modePermMatrix`, `Papers.arxiv_2609_34620.tildeZBlock`, and
  `Papers.arxiv_2609_34620.modePerm_transpose_mul_kroneckerWaveBlock_mul`: mode-grouping
  permutation $\Pi$ and $2s \times 2s$ block-diagonal reduction of $\mathcal{Z}$.
* `Papers.arxiv_2609_34620.modeTransformTwo`, `Papers.arxiv_2609_34620.modeTransformTwoInv`,
  `Papers.arxiv_2609_34620.waveTheta`, `Papers.arxiv_2609_34620.paramStageMatrix`,
  `Papers.arxiv_2609_34620.paramPrecondMatrix`, `Papers.arxiv_2609_34620.paramSystemMatrix`:
  modal similarity transform $F_\lambda$ and $s \times s$ parametric matrices $T_\theta$,
  $P_\theta$, and $X_\theta = P_\theta^{-1} T_\theta$.

## Source correspondence

* Section 1, Eq. (3): `waveMassMatrix`,
  `waveSpatialMatrix`, `waveStateVec`, `waveSourceVec`, `waveMassMatrix_mulVec_deriv_eq_iff`.
* Eq. (4), Eq. (6): `irkStageMatrix`, `irkPreconditioner`,
  `irkButcherReformulatedMatrix`, `irkStageMatrix_eq_mul_irkButcherReformulatedMatrix_mul`,
  `irkStageMatrix_mulVec_eq_iff_reformulated`.
* Eq. (10): `kroneckerWaveBlock`, `kroneckerWaveBlock_eq_mass_mul`,
  `exists_spd_mass_left_inv_factorization_ne`.
* Section 2, Eq. (12): `IsPencilDiagonalization`,
  `exists_isPencilDiagonalization_of_posDef_isSymm`, `genEigenvalue`, `modePermMatrix`,
  `modeAntidiagTwo`, `tildeZBlock`, `modePerm_transpose_mul_kroneckerWaveBlock_mul`,
  `exists_spd_modePerm_inv_exponent_ne`.
* Eq. (13), Eq. (16): `modeTransformTwo`, `modeTransformTwoInv`,
  `waveTheta`, `paramStageMatrix`, `paramPrecondMatrix`, `paramSystemMatrix`.

## Formalization Notes

* In Eq. (10) (`arXiv:2609.34620v1`, Section 2, line 214), the left
  factor is printed with $\mathsf{M}^{-1}$ blocks instead of $\mathsf{M}$ blocks; the repaired
  left factor is $I_s \otimes \mathsf{M}$ (`kroneckerWaveBlock_eq_mass_mul`, disproof witness
  `exists_spd_mass_left_inv_factorization_ne`).
* In Eq. (12) (`arXiv:2609.34620v1`, Section 2, lines 241 and 258), the same extraneous inverse
  exponent appears on
  $\mathrm{diag}(\Lambda_1^{(\mathsf{M})}, \dots, \Lambda_N^{(\mathsf{M})})^{-1}$;
  the repaired left factor is $\mathrm{diag}(\lambda_1^{(M)} I_{2s}, \dots, \lambda_N^{(M)} I_{2s})$
  (`modePerm_transpose_mul_kroneckerWaveBlock_mul`, disproof witness
  `exists_spd_modePerm_inv_exponent_ne`).
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2609_34620

/-! ### Wave Companion Block Matrices and Semi-Discrete Wave ODE Reduction -/

/-- The $2 \times 2$ upper-triangular nilpotent matrix
$J_2 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def upperNilpotentTwo (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem upperNilpotentTwo_def (R : Type*) [Zero R] [One R] :
    upperNilpotentTwo R = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem upperNilpotentTwo_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    upperNilpotentTwo R i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

@[simp]
theorem upperNilpotentTwo_mul_self (R : Type*) [Semiring R] :
    upperNilpotentTwo R * upperNilpotentTwo R = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The $2N \times 2N$ companion mass matrix $\mathsf{M} = I_2 \otimes M$ of a semi-discrete
wave system. -/
def waveMassMatrix {n R : Type*} [Zero R] [One R] [Mul R] (M : Matrix n n R) :
    Matrix (Fin 2 × n) (Fin 2 × n) R :=
  (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ M

theorem waveMassMatrix_def {n R : Type*} [Zero R] [One R] [Mul R] (M : Matrix n n R) :
    waveMassMatrix M = (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ M := by rfl

@[simp, grind =]
theorem waveMassMatrix_apply {n R : Type*} [MulZeroOneClass R] (M : Matrix n n R)
    (ip jq : Fin 2 × n) :
    waveMassMatrix M ip jq = if ip.1 = jq.1 then M ip.2 jq.2 else 0 := by
  rcases ip with ⟨i, p⟩
  rcases jq with ⟨j, q⟩
  simp [waveMassMatrix, Matrix.one_apply]

/-- The $2N \times 2N$ companion spatial matrix $\mathsf{B} = J_2 \otimes M - J_2^\top \otimes E$
with block form $\begin{bmatrix} 0 & M \\ -E & 0 \end{bmatrix}$. -/
def waveSpatialMatrix {n R : Type*} [Ring R] (M E : Matrix n n R) :
    Matrix (Fin 2 × n) (Fin 2 × n) R :=
  upperNilpotentTwo R ⊗ₖ M - (upperNilpotentTwo R)ᵀ ⊗ₖ E

theorem waveSpatialMatrix_def {n R : Type*} [Ring R] (M E : Matrix n n R) :
    waveSpatialMatrix M E = upperNilpotentTwo R ⊗ₖ M - (upperNilpotentTwo R)ᵀ ⊗ₖ E := by rfl

@[simp, grind =]
theorem waveSpatialMatrix_apply {n R : Type*} [Ring R] (M E : Matrix n n R)
    (ip jq : Fin 2 × n) :
    waveSpatialMatrix M E ip jq =
      if ip.1 = 0 ∧ jq.1 = 1 then M ip.2 jq.2
      else if ip.1 = 1 ∧ jq.1 = 0 then -E ip.2 jq.2
      else 0 := by
  rcases ip with ⟨i, p⟩
  rcases jq with ⟨j, q⟩
  fin_cases i <;> fin_cases j <;> simp [waveSpatialMatrix]

/-- Canonical equivalence `(Fin 2 × n) ≃ (n ⊕ n)` sending `(0, k)` to `Sum.inl k` and `(1, k)` to
`Sum.inr k`. -/
def finTwoProdEquivSum (n : Type*) : (Fin 2 × n) ≃ (n ⊕ n) where
  toFun ck := if ck.1 = 0 then Sum.inl ck.2 else Sum.inr ck.2
  invFun s := Sum.elim (fun k ↦ ((0 : Fin 2), k)) (fun k ↦ ((1 : Fin 2), k)) s
  left_inv := by rintro ⟨i, k⟩; fin_cases i <;> rfl
  right_inv := by rintro (k | k) <;> rfl

@[simp, grind =]
theorem finTwoProdEquivSum_apply_zero {n : Type*} (k : n) :
    finTwoProdEquivSum n (0, k) = Sum.inl k := by rfl

@[simp, grind =]
theorem finTwoProdEquivSum_apply_one {n : Type*} (k : n) :
    finTwoProdEquivSum n (1, k) = Sum.inr k := by rfl

@[simp, grind =]
theorem finTwoProdEquivSum_symm_inl {n : Type*} (k : n) :
    (finTwoProdEquivSum n).symm (Sum.inl k) = (0, k) := by rfl

@[simp, grind =]
theorem finTwoProdEquivSum_symm_inr {n : Type*} (k : n) :
    (finTwoProdEquivSum n).symm (Sum.inr k) = (1, k) := by rfl

@[simp]
theorem waveMassMatrix_submatrix_finTwoProdEquivSum {n R : Type*} [MulZeroOneClass R]
    (M : Matrix n n R) :
    (waveMassMatrix M).submatrix (finTwoProdEquivSum n).symm (finTwoProdEquivSum n).symm =
      Matrix.fromBlocks M 0 0 M := by
  ext (p | p) (q | q) <;> simp

@[simp]
theorem waveSpatialMatrix_submatrix_finTwoProdEquivSum {n R : Type*} [Ring R]
    (M E : Matrix n n R) :
    (waveSpatialMatrix M E).submatrix (finTwoProdEquivSum n).symm (finTwoProdEquivSum n).symm =
      Matrix.fromBlocks 0 M (-E) 0 := by
  ext (p | p) (q | q) <;> simp

@[simp]
theorem det_waveMassMatrix {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) :
    (waveMassMatrix M).det = M.det ^ 2 := by
  simp [waveMassMatrix, Matrix.det_kronecker]

@[simp]
theorem isUnit_waveMassMatrix_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) :
    IsUnit (waveMassMatrix M) ↔ IsUnit M := by
  simp [Matrix.isUnit_iff_isUnit_det]

theorem waveMassMatrix_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) :
    (waveMassMatrix M)⁻¹ = waveMassMatrix M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  apply Matrix.inv_eq_right_inv
  rw [waveMassMatrix_def, waveMassMatrix_def, ← Matrix.mul_kronecker_mul, one_mul,
    Matrix.mul_nonsing_inv M hdet, Matrix.one_kronecker_one]

theorem waveMassMatrix_inv_mul_waveSpatialMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {M : Matrix n n R} (E : Matrix n n R) (hM : IsUnit M) :
    (waveMassMatrix M)⁻¹ * waveSpatialMatrix M E =
      upperNilpotentTwo R ⊗ₖ 1 - (upperNilpotentTwo R)ᵀ ⊗ₖ (M⁻¹ * E) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [waveMassMatrix_inv hM, waveMassMatrix_def, waveSpatialMatrix_def, mul_sub,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul,
    Matrix.nonsing_inv_mul M hdet]

/-- First-order companion state vector $w = [u^\top, v^\top]^\top$ on `Fin 2 × n`. -/
def waveStateVec {n R : Type*} (u v : n → R) : Fin 2 × n → R :=
  fun ck ↦ if ck.1 = 0 then u ck.2 else v ck.2

theorem waveStateVec_def {n R : Type*} (u v : n → R) :
    waveStateVec u v = fun ck ↦ if ck.1 = 0 then u ck.2 else v ck.2 := by rfl

@[simp, grind =]
theorem waveStateVec_apply {n R : Type*} (u v : n → R) (ck : Fin 2 × n) :
    waveStateVec u v ck = if ck.1 = 0 then u ck.2 else v ck.2 := by rfl

/-- First-order companion source vector $b = [0^\top, f^\top]^\top$ on `Fin 2 × n`. -/
def waveSourceVec {n R : Type*} [Zero R] (f : n → R) : Fin 2 × n → R :=
  fun ck ↦ if ck.1 = 0 then 0 else f ck.2

theorem waveSourceVec_def {n R : Type*} [Zero R] (f : n → R) :
    waveSourceVec f = fun ck ↦ if ck.1 = 0 then 0 else f ck.2 := by rfl

@[simp, grind =]
theorem waveSourceVec_apply {n R : Type*} [Zero R] (f : n → R) (ck : Fin 2 × n) :
    waveSourceVec f ck = if ck.1 = 0 then 0 else f ck.2 := by rfl

/-- Equivalence between the first-order companion ODE system $\mathsf{M} w_t = \mathsf{B} w + b$
with $v = u_t$, $w = [u^\top, v^\top]^\top$, $b = [0^\top, f^\top]^\top$ and the second-order
semi-discrete wave equation $M v_t + E u = f$. -/
theorem waveMassMatrix_mulVec_deriv_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M E : Matrix n n ℝ) (hM : IsUnit M) (u f : ℝ → n → ℝ) (t : ℝ)
    (hu : ∀ k, DifferentiableAt ℝ (fun s ↦ u s k) t)
    (hdu : ∀ k, DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ u τ k) s) t) :
    let v : ℝ → n → ℝ := fun s k ↦ deriv (fun τ ↦ u τ k) s
    let w : ℝ → Fin 2 × n → ℝ := fun s ↦ waveStateVec (u s) (v s)
    waveMassMatrix M *ᵥ (fun ck ↦ deriv (fun s ↦ w s ck) t) =
        waveSpatialMatrix M E *ᵥ w t + waveSourceVec (f t) ↔
      M *ᵥ (fun k ↦ deriv (fun s ↦ v s k) t) + E *ᵥ u t = f t := by
  intro v w
  have hw0 : ∀ k, HasDerivAt (fun s ↦ w s (0, k)) (v t k) t := by
    intro k
    simpa [w, v] using (hu k).hasDerivAt
  have hw1 : ∀ k, HasDerivAt (fun s ↦ w s (1, k)) (deriv (fun s ↦ v s k) t) t := by
    intro k
    simpa [w, v] using (hdu k).hasDerivAt
  have hderiv0 : ∀ k, deriv (fun s ↦ w s (0, k)) t = v t k := fun k ↦ (hw0 k).deriv
  have hderiv1 : ∀ k, deriv (fun s ↦ w s (1, k)) t = deriv (fun s ↦ v s k) t :=
    fun k ↦ (hw1 k).deriv
  have hWMdet : IsUnit (waveMassMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_waveMassMatrix_iff M).mpr hM)
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  -- Rewrite `M w_t = B w + b` into normal form `w_t = M⁻¹ (B w + b)` using `hM`
  have hlhs_iff :
      waveMassMatrix M *ᵥ (fun ck ↦ deriv (fun s ↦ w s ck) t) =
          waveSpatialMatrix M E *ᵥ w t + waveSourceVec (f t) ↔
        (fun ck ↦ deriv (fun s ↦ w s ck) t) =
          (waveMassMatrix M)⁻¹ *ᵥ (waveSpatialMatrix M E *ᵥ w t + waveSourceVec (f t)) := by
    constructor
    · intro h
      have h' := congr_arg ((waveMassMatrix M)⁻¹ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWMdet, Matrix.one_mulVec] at h'
    · intro h
      have h' := congr_arg (waveMassMatrix M *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hWMdet, Matrix.one_mulVec] at h'
  rw [hlhs_iff, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    waveMassMatrix_inv_mul_waveSpatialMatrix E hM, waveMassMatrix_inv hM]
  have hrhs0 : ∀ p,
      (((upperNilpotentTwo ℝ ⊗ₖ (1 : Matrix n n ℝ) - (upperNilpotentTwo ℝ)ᵀ ⊗ₖ (M⁻¹ * E)) *ᵥ w t) +
        waveMassMatrix M⁻¹ *ᵥ waveSourceVec (f t)) (0, p) = v t p := by
    intro p
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, w]
  have hrhs1 : ∀ p,
      (((upperNilpotentTwo ℝ ⊗ₖ (1 : Matrix n n ℝ) - (upperNilpotentTwo ℝ)ᵀ ⊗ₖ (M⁻¹ * E)) *ᵥ w t) +
        waveMassMatrix M⁻¹ *ᵥ waveSourceVec (f t)) (1, p) =
        -((M⁻¹ * E) *ᵥ u t) p + (M⁻¹ *ᵥ f t) p := by
    intro p
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w]
  constructor
  · intro h
    have hv_eq : (fun k ↦ deriv (fun s ↦ v s k) t) = -((M⁻¹ * E) *ᵥ u t) + M⁻¹ *ᵥ f t := by
      ext p
      have h1 := congr_fun h (1, p)
      rw [hderiv1 p, hrhs1 p] at h1
      exact h1
    have hmul := congr_arg (M *ᵥ ·) hv_eq
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← mul_assoc M M⁻¹ E, Matrix.mul_nonsing_inv M hMdet, one_mul, Matrix.one_mulVec] at hmul
    ext p
    have hp := congr_fun hmul p
    dsimp only [Pi.add_apply, Pi.neg_apply] at hp ⊢
    linarith
  · intro h
    have hmul := congr_arg (M⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec] at hmul
    ext ⟨i, p⟩
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [hderiv0 p, hrhs0 p]
    · simp only [Fin.mk_one]
      rw [hderiv1 p, hrhs1 p]
      have hp := congr_fun hmul p
      dsimp only [Pi.add_apply] at hp
      linarith

/-! ### IRK Stage System, Kronecker Preconditioner, and Butcher Reformulation -/

/-- General Kronecker stage-wave block matrix $\mathcal{Z} = B \otimes \mathsf{M} +
\Gamma \otimes \mathsf{B}$ unifying the IRK stage matrix and preconditioner. -/
def kroneckerWaveBlock {σ n R : Type*} [Ring R] (M E : Matrix n n R) (B Γ : Matrix σ σ R) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R :=
  B ⊗ₖ waveMassMatrix M + Γ ⊗ₖ waveSpatialMatrix M E

theorem kroneckerWaveBlock_def {σ n R : Type*} [Ring R] (M E : Matrix n n R)
    (B Γ : Matrix σ σ R) :
    kroneckerWaveBlock M E B Γ = B ⊗ₖ waveMassMatrix M + Γ ⊗ₖ waveSpatialMatrix M E := by rfl

@[simp, grind =]
theorem kroneckerWaveBlock_apply {σ n R : Type*} [Ring R] (M E : Matrix n n R)
    (B Γ : Matrix σ σ R) (i j : σ × (Fin 2 × n)) :
    kroneckerWaveBlock M E B Γ i j =
      B i.1 j.1 * waveMassMatrix M i.2 j.2 + Γ i.1 j.1 * waveSpatialMatrix M E i.2 j.2 := by rfl

/-- The IRK stage system matrix
$\mathcal{T} = I_s \otimes \mathsf{M} - h_t A \otimes \mathsf{B}$. -/
def irkStageMatrix {σ n R : Type*} [DecidableEq σ] [CommRing R] (M E : Matrix n n R)
    (ht : R) (A : Matrix σ σ R) : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R :=
  (1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M - (ht • A) ⊗ₖ waveSpatialMatrix M E

theorem irkStageMatrix_def {σ n R : Type*} [DecidableEq σ] [CommRing R] (M E : Matrix n n R)
    (ht : R) (A : Matrix σ σ R) :
    irkStageMatrix M E ht A =
      (1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M - (ht • A) ⊗ₖ waveSpatialMatrix M E := by rfl

@[simp, grind =]
theorem irkStageMatrix_apply {σ n R : Type*} [DecidableEq σ] [CommRing R] (M E : Matrix n n R)
    (ht : R) (A : Matrix σ σ R) (i j : σ × (Fin 2 × n)) :
    irkStageMatrix M E ht A i j =
      (1 : Matrix σ σ R) i.1 j.1 * waveMassMatrix M i.2 j.2 -
        (ht * A i.1 j.1) * waveSpatialMatrix M E i.2 j.2 := by rfl

/-- The IRK Kronecker stage preconditioner
$\mathcal{P} = I_s \otimes \mathsf{M} - h_t \tilde{A} \otimes \mathsf{B}$. -/
def irkPreconditioner {σ n R : Type*} [DecidableEq σ] [CommRing R] (M E : Matrix n n R)
    (ht : R) (tildeA : Matrix σ σ R) : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R :=
  (1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M - (ht • tildeA) ⊗ₖ waveSpatialMatrix M E

theorem irkPreconditioner_def {σ n R : Type*} [DecidableEq σ] [CommRing R] (M E : Matrix n n R)
    (ht : R) (tildeA : Matrix σ σ R) :
    irkPreconditioner M E ht tildeA =
      (1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M - (ht • tildeA) ⊗ₖ waveSpatialMatrix M E := by rfl

@[simp, grind =]
theorem irkPreconditioner_apply {σ n R : Type*} [DecidableEq σ] [CommRing R]
    (M E : Matrix n n R) (ht : R) (tildeA : Matrix σ σ R) (i j : σ × (Fin 2 × n)) :
    irkPreconditioner M E ht tildeA i j =
      (1 : Matrix σ σ R) i.1 j.1 * waveMassMatrix M i.2 j.2 -
        (ht * tildeA i.1 j.1) * waveSpatialMatrix M E i.2 j.2 := by rfl

@[simp]
theorem irkStageMatrix_eq_kroneckerWaveBlock {σ n R : Type*} [DecidableEq σ] [CommRing R]
    (M E : Matrix n n R) (ht : R) (A : Matrix σ σ R) :
    irkStageMatrix M E ht A = kroneckerWaveBlock M E 1 (-(ht • A)) := by
  ext i j
  rw [irkStageMatrix_apply, kroneckerWaveBlock_apply]
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem irkPreconditioner_eq_kroneckerWaveBlock {σ n R : Type*} [DecidableEq σ] [CommRing R]
    (M E : Matrix n n R) (ht : R) (tildeA : Matrix σ σ R) :
    irkPreconditioner M E ht tildeA = kroneckerWaveBlock M E 1 (-(ht • tildeA)) := by
  ext i j
  rw [irkPreconditioner_apply, kroneckerWaveBlock_apply]
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Butcher's reformulated stage matrix
$A^{-1} \otimes I_{2N} - h_t I_s \otimes (\mathsf{M}^{-1}\mathsf{B})$. -/
noncomputable def irkButcherReformulatedMatrix {σ n R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [CommRing R] (M E : Matrix n n R) (ht : R) (A : Matrix σ σ R) :
    Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R :=
  A⁻¹ ⊗ₖ 1 - (ht • (1 : Matrix σ σ R)) ⊗ₖ ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E)

theorem irkButcherReformulatedMatrix_def {σ n R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [CommRing R] (M E : Matrix n n R) (ht : R) (A : Matrix σ σ R) :
    irkButcherReformulatedMatrix M E ht A =
      A⁻¹ ⊗ₖ 1 - (ht • (1 : Matrix σ σ R)) ⊗ₖ ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E) := by
  rfl

@[simp, grind =]
theorem irkButcherReformulatedMatrix_apply {σ n R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [CommRing R] (M E : Matrix n n R) (ht : R) (A : Matrix σ σ R)
    (i j : σ × (Fin 2 × n)) :
    irkButcherReformulatedMatrix M E ht A i j =
      A⁻¹ i.1 j.1 * (1 : Matrix (Fin 2 × n) (Fin 2 × n) R) i.2 j.2 -
        (ht * (1 : Matrix σ σ R) i.1 j.1) *
          ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E) i.2 j.2 := by rfl

/-- Butcher's left-mass and right-stage factorization
$(I_s \otimes \mathsf{M})(A^{-1} \otimes I_{2N} - h_t I_s \otimes \mathsf{M}^{-1}\mathsf{B})
(A \otimes I_{2N}) = \mathcal{T}$. -/
theorem irkStageMatrix_eq_mul_irkButcherReformulatedMatrix_mul {σ n R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (E : Matrix n n R) (ht : R) {A : Matrix σ σ R}
    (hM : IsUnit M) (hA : IsUnit A) :
    ((1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M) * irkButcherReformulatedMatrix M E ht A *
        (A ⊗ₖ (1 : Matrix (Fin 2 × n) (Fin 2 × n) R)) =
      irkStageMatrix M E ht A := by
  have hM' : IsUnit (waveMassMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_waveMassMatrix_iff M).mpr hM)
  have hA' : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [irkButcherReformulatedMatrix_def, mul_sub, sub_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, one_mul, mul_one, mul_one, mul_one,
    Matrix.nonsing_inv_mul A hA', Matrix.smul_mul, one_mul,
    ← mul_assoc (waveMassMatrix M), Matrix.mul_nonsing_inv (waveMassMatrix M) hM', one_mul,
    irkStageMatrix_def]

/-- Equivalence between the IRK stage linear system $\mathcal{T} k = b$ and Butcher's
reformulated system $(A^{-1} \otimes I_{2N} - h_t I_s \otimes \mathsf{M}^{-1}\mathsf{B})
((A \otimes I_{2N}) k) = (I_s \otimes \mathsf{M}^{-1}) b$. -/
theorem irkStageMatrix_mulVec_eq_iff_reformulated {σ n R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (E : Matrix n n R) (ht : R) {A : Matrix σ σ R}
    (hM : IsUnit M) (hA : IsUnit A)
    (k b : σ × (Fin 2 × n) → R) :
    irkStageMatrix M E ht A *ᵥ k = b ↔
      irkButcherReformulatedMatrix M E ht A *ᵥ
          ((A ⊗ₖ (1 : Matrix (Fin 2 × n) (Fin 2 × n) R)) *ᵥ k) =
        ((1 : Matrix σ σ R) ⊗ₖ (waveMassMatrix M)⁻¹) *ᵥ b := by
  have hM' : IsUnit (waveMassMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_waveMassMatrix_iff M).mpr hM)
  rw [← irkStageMatrix_eq_mul_irkButcherReformulatedMatrix_mul E ht hM hA]
  set y := irkButcherReformulatedMatrix M E ht A *ᵥ
    ((A ⊗ₖ (1 : Matrix (Fin 2 × n) (Fin 2 × n) R)) *ᵥ k) with hy
  have hlhs :
      ((1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M * irkButcherReformulatedMatrix M E ht A *
          (A ⊗ₖ (1 : Matrix (Fin 2 × n) (Fin 2 × n) R))) *ᵥ k =
        ((1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M) *ᵥ y := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy]
  rw [hlhs]
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul,
      Matrix.nonsing_inv_mul (waveMassMatrix M) hM', Matrix.one_kronecker_one, Matrix.one_mulVec]
  · intro h
    have h1 := congr_arg (((1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M) *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul,
      Matrix.mul_nonsing_inv (waveMassMatrix M) hM', Matrix.one_kronecker_one,
      Matrix.one_mulVec] using h1

/-- Left companion-mass factorization
$\mathcal{Z} = (I_s \otimes \mathsf{M})(B \otimes I_{2N} + \Gamma \otimes
(\mathsf{M}^{-1}\mathsf{B}))$. -/
theorem kroneckerWaveBlock_eq_mass_mul {σ n R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype n] [DecidableEq n] [CommRing R] {M : Matrix n n R} (E : Matrix n n R)
    (B Γ : Matrix σ σ R) (hM : IsUnit M) :
    kroneckerWaveBlock M E B Γ =
      ((1 : Matrix σ σ R) ⊗ₖ waveMassMatrix M) *
        (B ⊗ₖ 1 + Γ ⊗ₖ ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E)) := by
  have hM' : IsUnit (waveMassMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_waveMassMatrix_iff M).mpr hM)
  rw [mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, one_mul, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv (waveMassMatrix M) hM',
    one_mul, kroneckerWaveBlock_def]

private def femMassTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def femStiffTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma posDef_femMassTwo : femMassTwo.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [femMassTwo]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    have hval : star x ⬝ᵥ (femMassTwo *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, femMassTwo]
      ring
    rw [hval]
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma posDef_femStiffTwo : femStiffTwo.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [femStiffTwo]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    have hval : star x ⬝ᵥ (femStiffTwo *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, femStiffTwo]
      ring
    rw [hval]
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-- Concrete $2 \times 2$ real symmetric positive-definite finite-element mass and stiffness
matrices showing that factoring $(I_s \otimes \mathsf{M}^{-1})$ rather than $(I_s \otimes
\mathsf{M})$ on the left of $B \otimes I_{2N} + \Gamma \otimes (\mathsf{M}^{-1}\mathsf{B})$
does not equal $\mathcal{Z}$. -/
theorem exists_spd_mass_left_inv_factorization_ne :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := -1
    IsUnit M ∧ M.PosDef ∧ E.PosDef ∧
      kroneckerWaveBlock M E B Γ ≠
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (waveMassMatrix M)⁻¹) *
          (B ⊗ₖ 1 + Γ ⊗ₖ ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E)) := by
  intro M E B Γ
  have hMpos : M.PosDef := posDef_femMassTwo
  have hEpos : E.PosDef := posDef_femStiffTwo
  have hMunit : IsUnit M := hMpos.isUnit
  refine ⟨hMunit, hMpos, hEpos, ?_⟩
  intro hEq
  have hdetM : M.det = 3 := by
    rw [Matrix.det_fin_two]
    simp [M]
    norm_num
  have hdetWM : (waveMassMatrix M).det = 9 := by
    rw [det_waveMassMatrix, hdetM]
    norm_num
  have hWMunit : IsUnit (waveMassMatrix M).det := by
    rw [hdetWM]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  set Rmat := B ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
    Γ ⊗ₖ ((waveMassMatrix M)⁻¹ * waveSpatialMatrix M E)
  have h2 := congr_arg (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ waveMassMatrix M) * ·) hEq
  have h2R : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ waveMassMatrix M) *
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (waveMassMatrix M)⁻¹) * Rmat) = Rmat := by
    rw [← mul_assoc, ← Matrix.mul_kronecker_mul, one_mul,
      Matrix.mul_nonsing_inv (waveMassMatrix M) hWMunit, Matrix.one_kronecker_one, one_mul]
  have h2L : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ waveMassMatrix M) *
      kroneckerWaveBlock M E B Γ =
      B ⊗ₖ (waveMassMatrix M * waveMassMatrix M) +
        Γ ⊗ₖ (waveMassMatrix M * waveSpatialMatrix M E) := by
    rw [kroneckerWaveBlock_def, mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, one_mul]
  rw [h2L, h2R] at h2
  have hentry := congr_fun (congr_fun h2 (0, (0, 0))) (0, (0, 0))
  have hrhs : Rmat (0, (0, 0)) (0, (0, 0)) = 1 := by
    dsimp only [Rmat]
    rw [waveMassMatrix_inv_mul_waveSpatialMatrix E hMunit]
    simp [B, Γ]
  have hlhs :
      (B ⊗ₖ (waveMassMatrix M * waveMassMatrix M) +
          Γ ⊗ₖ (waveMassMatrix M * waveSpatialMatrix M E))
        (0, (0, 0)) (0, (0, 0)) = 5 := by
    have hM2 : (M * M) 0 0 = 5 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [M]
      norm_num
    have hWM2 : (waveMassMatrix M * waveMassMatrix M) (0, 0) (0, 0) = 5 := by
      rw [waveMassMatrix_def, ← Matrix.mul_kronecker_mul, one_mul]
      simpa using hM2
    have hWMS : (waveMassMatrix M * waveSpatialMatrix M E) (0, 0) (0, 0) = 0 := by
      rw [waveMassMatrix_def, waveSpatialMatrix_def, mul_sub,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    simp [B, Γ, hWM2, hWMS]
  linarith

/-! ### Diagonalizable Matrix Pencils, Real SPD Pencil Theorem, and Mode-Grouping Reduction -/

/-- Simultaneous equivalence diagonalization $U^\top M V = \mathrm{diag}(\lambda^{(M)})$ and
$U^\top E V = \mathrm{diag}(\lambda^{(E)})$ of a matrix pencil $\{M, E\}$ by invertible matrices
$U, V$. -/
structure IsPencilDiagonalization {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M E U V : Matrix n n R) (lamM lamE : n → R) : Prop where
  isUnit_left : IsUnit U
  isUnit_right : IsUnit V
  transpose_mul_mass_mul : Uᵀ * M * V = Matrix.diagonal lamM
  transpose_mul_stiff_mul : Uᵀ * E * V = Matrix.diagonal lamE

theorem isPencilDiagonalization_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M E U V : Matrix n n R) (lamM lamE : n → R) :
    IsPencilDiagonalization M E U V lamM lamE ↔
      IsUnit U ∧ IsUnit V ∧ Uᵀ * M * V = Matrix.diagonal lamM ∧
        Uᵀ * E * V = Matrix.diagonal lamE :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =]
theorem isPencilDiagonalization_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M E U V : Matrix n n R) (lamM lamE : n → R) :
    IsPencilDiagonalization M E U V lamM lamE ↔
      IsUnit U ∧ IsUnit V ∧ Uᵀ * M * V = Matrix.diagonal lamM ∧
        Uᵀ * E * V = Matrix.diagonal lamE :=
  isPencilDiagonalization_def M E U V lamM lamE

theorem IsPencilDiagonalization.isUnit_mass_iff {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M E U V : Matrix n n K} {lamM lamE : n → K}
    (h : IsPencilDiagonalization M E U V lamM lamE) :
    IsUnit M ↔ ∀ k, lamM k ≠ 0 := by
  have hUdet : U.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp h.isUnit_left)
  have hVdet : V.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp h.isUnit_right)
  have hdiag := congr_arg Matrix.det h.transpose_mul_mass_mul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdiag
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hMdet k
    have hprod : ∏ i, lamM i ≠ 0 := by
      rw [← hdiag]
      exact mul_ne_zero (mul_ne_zero hUdet hMdet) hVdet
    exact (Finset.prod_ne_zero_iff.mp hprod) k (Finset.mem_univ k)
  · intro hk hMdet
    rw [hMdet, mul_zero, zero_mul] at hdiag
    have hprod : ∏ i, lamM i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hk k
    exact hprod hdiag.symm

theorem IsPencilDiagonalization.isUnit_stiff_iff {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M E U V : Matrix n n K} {lamM lamE : n → K}
    (h : IsPencilDiagonalization M E U V lamM lamE) :
    IsUnit E ↔ ∀ k, lamE k ≠ 0 := by
  have hUdet : U.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp h.isUnit_left)
  have hVdet : V.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp h.isUnit_right)
  have hdiag := congr_arg Matrix.det h.transpose_mul_stiff_mul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdiag
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hEdet k
    have hprod : ∏ i, lamE i ≠ 0 := by
      rw [← hdiag]
      exact mul_ne_zero (mul_ne_zero hUdet hEdet) hVdet
    exact (Finset.prod_ne_zero_iff.mp hprod) k (Finset.mem_univ k)
  · intro hk hEdet
    rw [hEdet, mul_zero, zero_mul] at hdiag
    have hprod : ∏ i, lamE i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hk k
    exact hprod hdiag.symm

theorem IsPencilDiagonalization.inv_mass_mul_stiff {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M E U V : Matrix n n K} {lamM lamE : n → K}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0) :
    V⁻¹ * (M⁻¹ * E) * V = Matrix.diagonal (fun k ↦ lamE k / lamM k) := by
  have hUdet : IsUnit Uᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp h.isUnit_left
  have hMinv : (Uᵀ * M * V)⁻¹ = V⁻¹ * M⁻¹ * (Uᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc]
  have hdiagInv : (Matrix.diagonal lamM)⁻¹ = Matrix.diagonal (fun k ↦ (lamM k)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hM i)]
    · simp [hij]
  calc
    V⁻¹ * (M⁻¹ * E) * V
      = (V⁻¹ * M⁻¹ * (Uᵀ)⁻¹) * (Uᵀ * E * V) := by
        have hinsert : (Uᵀ)⁻¹ * Uᵀ = 1 := Matrix.nonsing_inv_mul Uᵀ hUdet
        calc
          V⁻¹ * (M⁻¹ * E) * V = V⁻¹ * M⁻¹ * 1 * (E * V) := by simp [mul_assoc]
          _ = V⁻¹ * M⁻¹ * ((Uᵀ)⁻¹ * Uᵀ) * (E * V) := by rw [hinsert]
          _ = (V⁻¹ * M⁻¹ * (Uᵀ)⁻¹) * (Uᵀ * E * V) := by simp [mul_assoc]
    _ = (Matrix.diagonal lamM)⁻¹ * Matrix.diagonal lamE := by
        rw [← hMinv, h.transpose_mul_mass_mul, h.transpose_mul_stiff_mul]
    _ = Matrix.diagonal (fun k ↦ lamE k / lamM k) := by
        rw [hdiagInv, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [div_eq_inv_mul]
        · simp [hij]

/-- The $k$-th generalized eigenvalue $\lambda_k = \lambda_k^{(E)} / \lambda_k^{(M)}$ of a
diagonalized matrix pencil. -/
def genEigenvalue {n K : Type*} [DivisionRing K] (lamM lamE : n → K) (k : n) : K :=
  lamE k / lamM k

theorem genEigenvalue_def {n K : Type*} [DivisionRing K] (lamM lamE : n → K) (k : n) :
    genEigenvalue lamM lamE k = lamE k / lamM k := by rfl

@[simp, grind =]
theorem genEigenvalue_apply {n K : Type*} [DivisionRing K] (lamM lamE : n → K) (k : n) :
    genEigenvalue lamM lamE k = lamE k / lamM k := by rfl

/-- Any real symmetric positive-definite pencil $\{M, E\}$ ($M$ positive-definite and $E$
symmetric) admits a simultaneous congruence diagonalization $V^\top M V = I$ and
$V^\top E V = \mathrm{diag}(\lambda^{(E)})$ with invertible $V$. -/
theorem exists_isPencilDiagonalization_of_posDef_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {M E : Matrix n n ℝ} (hM : M.PosDef) (hE : E.IsSymm) :
    ∃ (V : Matrix n n ℝ) (lamE : n → ℝ),
      IsPencilDiagonalization M E V V (fun _ ↦ 1) lamE := by
  have hMHerm : M.IsHermitian := hM.isHermitian
  let Q₁ : Matrix n n ℝ := hMHerm.eigenvectorUnitary
  have hQ₁_unit : IsUnit Q₁ := Unitary.isUnit_coe
  have hQ₁_star : star Q₁ = Q₁ᵀ := rfl
  have hQ₁_diag : Q₁ᵀ * M * Q₁ = Matrix.diagonal hMHerm.eigenvalues := by
    have hspec := hMHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, ← hQ₁_star] using hspec
  let d : n → ℝ := fun i ↦ (hMHerm.eigenvalues i) ^ (-1 / 2 : ℝ)
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.rpow_pos_of_pos (hM.eigenvalues_pos i) _
  have hd_sq : ∀ i, d i * hMHerm.eigenvalues i * d i = 1 := by
    intro i
    have hpos : 0 < hMHerm.eigenvalues i := hM.eigenvalues_pos i
    calc
      d i * hMHerm.eigenvalues i * d i
        = d i * d i * hMHerm.eigenvalues i := by ring
      _ = (hMHerm.eigenvalues i) ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ)) *
            (hMHerm.eigenvalues i) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hpos, Real.rpow_one]
      _ = (hMHerm.eigenvalues i) ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1) := by
          rw [← Real.rpow_add hpos]
      _ = 1 := by norm_num
  let D : Matrix n n ℝ := Matrix.diagonal d
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact (hd_pos i).ne'
  let S₁ : Matrix n n ℝ := Q₁ * D
  have hS₁_unit : IsUnit S₁ := hQ₁_unit.mul hD_unit
  have hS₁_mass : S₁ᵀ * M * S₁ = 1 := by
    calc
      S₁ᵀ * M * S₁ = Dᵀ * (Q₁ᵀ * M * Q₁) * D := by
        simp [S₁, Matrix.transpose_mul, mul_assoc]
      _ = D * Matrix.diagonal hMHerm.eigenvalues * D := by
        rw [hQ₁_diag, Matrix.diagonal_transpose]
      _ = Matrix.diagonal (fun i ↦ d i * hMHerm.eigenvalues i * d i) := by
        simp [D, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
        simp [hd_sq]
  let E₁ : Matrix n n ℝ := S₁ᵀ * E * S₁
  have hE₁Herm : E₁.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change E₁ᵀ = E₁
    calc
      E₁ᵀ = (S₁ᵀ * E * S₁)ᵀ := rfl
      _ = S₁ᵀ * Eᵀ * S₁ᵀᵀ := by simp [Matrix.transpose_mul, mul_assoc]
      _ = S₁ᵀ * E * S₁ := by rw [hE.eq, Matrix.transpose_transpose]
  let Q₂ : Matrix n n ℝ := hE₁Herm.eigenvectorUnitary
  have hQ₂_unit : IsUnit Q₂ := Unitary.isUnit_coe
  have hQ₂_star : star Q₂ = Q₂ᵀ := rfl
  have hQ₂_diag : Q₂ᵀ * E₁ * Q₂ = Matrix.diagonal hE₁Herm.eigenvalues := by
    have hspec := hE₁Herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, ← hQ₂_star] using hspec
  have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
    rw [← hQ₂_star]
    exact Unitary.coe_star_mul_self hE₁Herm.eigenvectorUnitary
  refine ⟨S₁ * Q₂, hE₁Herm.eigenvalues, hS₁_unit.mul hQ₂_unit, hS₁_unit.mul hQ₂_unit, ?_, ?_⟩
  · calc
      (S₁ * Q₂)ᵀ * M * (S₁ * Q₂) = Q₂ᵀ * (S₁ᵀ * M * S₁) * Q₂ := by
        simp [Matrix.transpose_mul, mul_assoc]
      _ = Q₂ᵀ * Q₂ := by rw [hS₁_mass, mul_one]
      _ = 1 := hQ₂_orth
      _ = Matrix.diagonal (fun _ ↦ 1) := Matrix.diagonal_one.symm
  · calc
      (S₁ * Q₂)ᵀ * E * (S₁ * Q₂) = Q₂ᵀ * E₁ * Q₂ := by
        simp [E₁, Matrix.transpose_mul, mul_assoc]
      _ = Matrix.diagonal hE₁Herm.eigenvalues := hQ₂_diag

/-- For a congruence pencil diagonalization over $\mathbb{R}$, positive semidefiniteness of $E$
implies all stiffness diagonal entries $\lambda_k^{(E)}$ are nonnegative. -/
theorem IsPencilDiagonalization.lamE_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M E V : Matrix n n ℝ} {lamM lamE : n → ℝ}
    (h : IsPencilDiagonalization M E V V lamM lamE) (hE : E.PosSemidef) :
    ∀ k, 0 ≤ lamE k := by
  intro k
  have hdiag : (Matrix.diagonal lamE).PosSemidef := by
    rw [← h.transpose_mul_stiff_mul]
    exact hE.conjTranspose_mul_mul_same V
  have hdot := hdiag.dotProduct_mulVec_nonneg (Pi.single k 1)
  simpa [Matrix.diagonal_mulVec_single, dotProduct_single] using hdot

/-- For a congruence pencil diagonalization over $\mathbb{R}$, positive definiteness of $E$
implies all stiffness diagonal entries $\lambda_k^{(E)}$ are strictly positive. -/
theorem IsPencilDiagonalization.lamE_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M E V : Matrix n n ℝ} {lamM lamE : n → ℝ}
    (h : IsPencilDiagonalization M E V V lamM lamE) (hE : E.PosDef) :
    ∀ k, 0 < lamE k := by
  intro k
  have hdiag : (Matrix.diagonal lamE).PosDef := by
    rw [← h.transpose_mul_stiff_mul]
    have hV : IsUnit V := h.isUnit_right
    have hstar : star V * E * V = Vᵀ * E * V := rfl
    rw [← hstar]
    exact hV.posDef_star_left_conjugate_iff.mpr hE
  have hk_ne : (Pi.single k 1 : n → ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 k
    simp at h1
  have hdot := hdiag.dotProduct_mulVec_pos hk_ne
  simpa [Matrix.diagonal_mulVec_single, dotProduct_single] using hdot

/-- Companion block lift $\mathsf{W} = I_2 \otimes W$ of a spatial matrix $W$. -/
def waveBlockLift {n R : Type*} [Zero R] [One R] [Mul R] (W : Matrix n n R) :
    Matrix (Fin 2 × n) (Fin 2 × n) R :=
  (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ W

theorem waveBlockLift_def {n R : Type*} [Zero R] [One R] [Mul R] (W : Matrix n n R) :
    waveBlockLift W = (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ W := by rfl

@[simp, grind =]
theorem waveBlockLift_apply {n R : Type*} [MulZeroOneClass R] (W : Matrix n n R)
    (ip jq : Fin 2 × n) :
    waveBlockLift W ip jq = if ip.1 = jq.1 then W ip.2 jq.2 else 0 := by
  rcases ip with ⟨i, p⟩
  rcases jq with ⟨j, q⟩
  simp [waveBlockLift, Matrix.one_apply]

/-- Stage-companion Kronecker lift $\mathcal{W} = I_s \otimes (I_2 \otimes W)$ of a spatial
matrix $W$. -/
def stageWaveBlockLift (σ : Type*) {n R : Type*} [DecidableEq σ] [Zero R] [One R] [Mul R]
    (W : Matrix n n R) : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R :=
  (1 : Matrix σ σ R) ⊗ₖ waveBlockLift W

theorem stageWaveBlockLift_def (σ : Type*) {n R : Type*} [DecidableEq σ] [Zero R] [One R] [Mul R]
    (W : Matrix n n R) :
    stageWaveBlockLift σ W = (1 : Matrix σ σ R) ⊗ₖ waveBlockLift W := by rfl

@[simp, grind =]
theorem stageWaveBlockLift_apply (σ : Type*) {n R : Type*} [DecidableEq σ] [MulZeroOneClass R]
    (W : Matrix n n R) (i j : σ × (Fin 2 × n)) :
    stageWaveBlockLift σ W i j =
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then W i.2.2 j.2.2 else 0 := by
  rcases i with ⟨a, c, p⟩
  rcases j with ⟨b, d, q⟩
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [stageWaveBlockLift, hab, hcd]

/-- Mode-grouping index equivalence `((σ × Fin 2) × n) ≃ (σ × (Fin 2 × n))` grouping the $2s$
stage-companion unknowns associated with each spatial mode $k \in n$. -/
def modePermEquiv (σ n : Type*) : ((σ × Fin 2) × n) ≃ (σ × (Fin 2 × n)) :=
  Equiv.prodAssoc σ (Fin 2) n

theorem modePermEquiv_def (σ n : Type*) :
    modePermEquiv σ n = Equiv.prodAssoc σ (Fin 2) n := by rfl

@[simp, grind =]
theorem modePermEquiv_apply (σ n : Type*) (x : (σ × Fin 2) × n) :
    modePermEquiv σ n x = (x.1.1, (x.1.2, x.2)) := by rfl

@[simp, grind =]
theorem modePermEquiv_symm_apply (σ n : Type*) (y : σ × (Fin 2 × n)) :
    (modePermEquiv σ n).symm y = ((y.1, y.2.1), y.2.2) := by rfl

/-- Mode-grouping permutation matrix $\Pi$ reordering columns from `(σ × Fin 2) × n` to
`σ × (Fin 2 × n)`. -/
def modePermMatrix (R σ n : Type*) [Semiring R] [DecidableEq σ] [DecidableEq n] :
    Matrix (σ × (Fin 2 × n)) ((σ × Fin 2) × n) R :=
  (1 : Matrix ((σ × Fin 2) × n) ((σ × Fin 2) × n) R).submatrix (modePermEquiv σ n).symm id

theorem modePermMatrix_def (R σ n : Type*) [Semiring R] [DecidableEq σ] [DecidableEq n] :
    modePermMatrix R σ n =
      (1 : Matrix ((σ × Fin 2) × n) ((σ × Fin 2) × n) R).submatrix
        (modePermEquiv σ n).symm id := by rfl

@[simp, grind =]
theorem modePermMatrix_apply (R σ n : Type*) [Semiring R] [DecidableEq σ] [DecidableEq n]
    (i : σ × (Fin 2 × n)) (j : (σ × Fin 2) × n) :
    modePermMatrix R σ n i j = if (modePermEquiv σ n).symm i = j then 1 else 0 := by
  simp [modePermMatrix, Matrix.one_apply]

@[simp]
theorem transpose_modePermMatrix_mul_self (R σ n : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] :
    (modePermMatrix R σ n)ᵀ * modePermMatrix R σ n = 1 := by
  rw [modePermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (modePermEquiv σ n).symm, one_mul, Matrix.submatrix_id_id]

@[simp]
theorem modePermMatrix_mul_transpose_self (R σ n : Type*) [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] :
    modePermMatrix R σ n * (modePermMatrix R σ n)ᵀ = 1 := by
  have hid : (id : (σ × Fin 2) × n → (σ × Fin 2) × n) = ⇑(Equiv.refl _) := rfl
  rw [modePermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one, hid,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _), one_mul, Matrix.submatrix_one_equiv]

/-- The $2 \times 2$ modal companion matrix $\Lambda_k = \begin{bmatrix} 0 & 1 \\ -\lambda & 0
\end{bmatrix}$. -/
def modeAntidiagTwo {R : Type*} [Ring R] (lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -lam else 0

theorem modeAntidiagTwo_def {R : Type*} [Ring R] (lam : R) :
    modeAntidiagTwo lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -lam else 0 := by rfl

@[simp, grind =]
theorem modeAntidiagTwo_apply {R : Type*} [Ring R] (lam : R) (i j : Fin 2) :
    modeAntidiagTwo lam i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -lam else 0 := by rfl

/-- The $2s \times 2s$ single-mode Kronecker block
$\tilde{Z}_\lambda = B \otimes I_2 + \Gamma \otimes \Lambda_\lambda$. -/
def tildeZBlock {σ R : Type*} [Ring R] (B Γ : Matrix σ σ R) (lam : R) :
    Matrix (σ × Fin 2) (σ × Fin 2) R :=
  B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) + Γ ⊗ₖ modeAntidiagTwo lam

theorem tildeZBlock_def {σ R : Type*} [Ring R] (B Γ : Matrix σ σ R) (lam : R) :
    tildeZBlock B Γ lam = B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) + Γ ⊗ₖ modeAntidiagTwo lam := by rfl

@[simp, grind =]
theorem tildeZBlock_apply {σ R : Type*} [Ring R] (B Γ : Matrix σ σ R) (lam : R)
    (i j : σ × Fin 2) :
    tildeZBlock B Γ lam i j =
      B i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) R) i.2 j.2 +
        Γ i.1 j.1 * modeAntidiagTwo lam i.2 j.2 := by rfl

private lemma mul_modePermMatrix_eq_submatrix {σ n R : Type*} [Semiring R]
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n]
    (X : Matrix (σ × (Fin 2 × n)) (σ × (Fin 2 × n)) R) :
    (modePermMatrix R σ n)ᵀ * X * modePermMatrix R σ n =
      X.submatrix (modePermEquiv σ n) (modePermEquiv σ n) := by
  have hX : X = (X.submatrix (modePermEquiv σ n) (modePermEquiv σ n)).submatrix
      (modePermEquiv σ n).symm (modePermEquiv σ n).symm := by
    ext i j
    simp
  conv_lhs => rw [hX]
  rw [modePermMatrix_def, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (modePermEquiv σ n).symm, one_mul,
    Matrix.submatrix_mul_equiv _ _ _ (modePermEquiv σ n).symm, mul_one]
  ext i j
  simp

/-- Mode-grouping block-diagonalization of $\mathcal{Z}$ into $N$ uncoupled $2s \times 2s$ blocks
$\lambda_k^{(M)} \tilde{Z}_{\lambda_k}$. -/
theorem modePerm_transpose_mul_kroneckerWaveBlock_mul {σ n K : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype n] [DecidableEq n] [Field K]
    {M E U V : Matrix n n K} {lamM lamE : n → K} (B Γ : Matrix σ σ K)
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0) :
    (stageWaveBlockLift σ U * modePermMatrix K σ n)ᵀ * kroneckerWaveBlock M E B Γ *
        (stageWaveBlockLift σ V * modePermMatrix K σ n) =
      Matrix.blockDiagonal (fun k : n ↦ lamM k • (1 : Matrix (σ × Fin 2) (σ × Fin 2) K)) *
        Matrix.blockDiagonal (fun k : n ↦ tildeZBlock B Γ (genEigenvalue lamM lamE k)) := by
  have hUV_mass : (waveBlockLift U)ᵀ * waveMassMatrix M * waveBlockLift V =
      (1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ Matrix.diagonal lamM := by
    rw [waveBlockLift_def, waveMassMatrix_def, waveBlockLift_def,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      one_mul, one_mul, h.transpose_mul_mass_mul]
  have hUV_spat : (waveBlockLift U)ᵀ * waveSpatialMatrix M E * waveBlockLift V =
      upperNilpotentTwo K ⊗ₖ Matrix.diagonal lamM -
        (upperNilpotentTwo K)ᵀ ⊗ₖ Matrix.diagonal lamE := by
    rw [waveBlockLift_def, waveSpatialMatrix_def, waveBlockLift_def,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      mul_sub, sub_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      one_mul, one_mul, mul_one, mul_one,
      h.transpose_mul_mass_mul, h.transpose_mul_stiff_mul]
  have hstage : (stageWaveBlockLift σ U)ᵀ * kroneckerWaveBlock M E B Γ * stageWaveBlockLift σ V =
      B ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ Matrix.diagonal lamM) +
        Γ ⊗ₖ (upperNilpotentTwo K ⊗ₖ Matrix.diagonal lamM -
          (upperNilpotentTwo K)ᵀ ⊗ₖ Matrix.diagonal lamE) := by
    rw [stageWaveBlockLift_def, kroneckerWaveBlock_def, stageWaveBlockLift_def,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      mul_add, add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      one_mul, one_mul, mul_one, mul_one, hUV_mass, hUV_spat]
  calc
    (stageWaveBlockLift σ U * modePermMatrix K σ n)ᵀ * kroneckerWaveBlock M E B Γ *
        (stageWaveBlockLift σ V * modePermMatrix K σ n)
      = (modePermMatrix K σ n)ᵀ *
          ((stageWaveBlockLift σ U)ᵀ * kroneckerWaveBlock M E B Γ * stageWaveBlockLift σ V) *
          modePermMatrix K σ n := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ((stageWaveBlockLift σ U)ᵀ * kroneckerWaveBlock M E B Γ * stageWaveBlockLift σ V).submatrix
          (modePermEquiv σ n) (modePermEquiv σ n) :=
        mul_modePermMatrix_eq_submatrix _
    _ = Matrix.blockDiagonal (fun k : n ↦
          lamM k • tildeZBlock B Γ (genEigenvalue lamM lamE k)) := by
        rw [hstage]
        ext ⟨⟨a, c⟩, k⟩ ⟨⟨b, d⟩, k'⟩
        by_cases hk : k = k'
        · subst hk
          have hmk : lamM k ≠ 0 := hM k
          fin_cases c <;> fin_cases d
          · simp only [Fin.zero_eta, Matrix.submatrix_apply, modePermEquiv_apply,
              Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
              Matrix.diagonal_apply_eq, Matrix.transpose_apply, upperNilpotentTwo_apply,
              Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, tildeZBlock_apply,
              modeAntidiagTwo_apply, genEigenvalue_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
              and_false, false_and]
            ring
          · simp only [Fin.zero_eta, Fin.mk_one, Matrix.submatrix_apply, modePermEquiv_apply,
              Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
              Matrix.diagonal_apply_eq, Matrix.transpose_apply, upperNilpotentTwo_apply,
              Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, tildeZBlock_apply,
              modeAntidiagTwo_apply, genEigenvalue_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
              one_ne_zero, and_self]
            ring
          · simp only [Fin.mk_one, Fin.zero_eta, Matrix.submatrix_apply, modePermEquiv_apply,
              Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
              Matrix.diagonal_apply_eq, Matrix.transpose_apply, upperNilpotentTwo_apply,
              Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, tildeZBlock_apply,
              modeAntidiagTwo_apply, genEigenvalue_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
              and_self, false_and]
            field_simp [hmk]
            ring
          · simp only [Fin.mk_one, Matrix.submatrix_apply, modePermEquiv_apply,
              Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
              Matrix.diagonal_apply_eq, Matrix.transpose_apply, upperNilpotentTwo_apply,
              Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, tildeZBlock_apply,
              modeAntidiagTwo_apply, genEigenvalue_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
              false_and, and_false]
            ring
        · fin_cases c <;> fin_cases d <;>
            simp [Matrix.blockDiagonal_apply, hk]
    _ = Matrix.blockDiagonal (fun k : n ↦ lamM k • (1 : Matrix (σ × Fin 2) (σ × Fin 2) K)) *
          Matrix.blockDiagonal (fun k : n ↦ tildeZBlock B Γ (genEigenvalue lamM lamE k)) := by
        rw [← Matrix.blockDiagonal_mul]
        congr 1
        ext k i j
        rw [Matrix.smul_mul, one_mul]

/-- Concrete $2 \times 2$ real SPD finite-element mass and stiffness matrices with orthogonal
eigenvectors demonstrating that inverting $\lambda_k^{(M)} I_{2s}$ in the mode-grouping block
reduction fails whenever $\lambda_k^{(M)} \neq \pm 1$. -/
theorem exists_spd_modePerm_inv_exponent_ne :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / Real.sqrt 2) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let lamM : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
    let lamE : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 3
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := -1
    M.PosDef ∧ E.PosDef ∧ IsPencilDiagonalization M E U U lamM lamE ∧ (∀ k, lamM k ≠ 0) ∧
      (stageWaveBlockLift (Fin 2) U * modePermMatrix ℝ (Fin 2) (Fin 2))ᵀ *
          kroneckerWaveBlock M E B Γ *
          (stageWaveBlockLift (Fin 2) U * modePermMatrix ℝ (Fin 2) (Fin 2)) ≠
        (Matrix.blockDiagonal
          (fun k : Fin 2 ↦ lamM k • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)))⁻¹ *
          Matrix.blockDiagonal
            (fun k : Fin 2 ↦ tildeZBlock B Γ (genEigenvalue lamM lamE k)) := by
  intro M E U lamM lamE B Γ
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hUT : Uᵀ = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  have hUU : U * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U] <;> field_simp [hsq2_ne] <;> linarith [hsq2]
  have hUunit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨U, hUU⟩
  have hUMU : Uᵀ * M * U = Matrix.diagonal lamM := by
    rw [hUT]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U, M, lamM] <;>
      · field_simp [hsq2_ne]
        linarith [hsq2]
  have hUEU : Uᵀ * E * U = Matrix.diagonal lamE := by
    rw [hUT]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U, E, lamE] <;>
      · field_simp [hsq2_ne]
        linarith [hsq2]
  have hpencil : IsPencilDiagonalization M E U U lamM lamE := ⟨hUunit, hUunit, hUMU, hUEU⟩
  have hlamM_ne : ∀ k, lamM k ≠ 0 := by
    intro k
    fin_cases k <;> simp [lamM]
  refine ⟨posDef_femMassTwo, posDef_femStiffTwo, hpencil, hlamM_ne, ?_⟩
  intro hEq
  rw [modePerm_transpose_mul_kroneckerWaveBlock_mul B Γ hpencil hlamM_ne] at hEq
  set D := Matrix.blockDiagonal
    (fun k : Fin 2 ↦ lamM k • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
  have hD_diag : D = Matrix.diagonal (fun ik : (Fin 2 × Fin 2) × Fin 2 ↦ lamM ik.2) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij
        simp [D]
      · simp [D, hij]
    · simp [D, Matrix.blockDiagonal_apply, hk]
  have hD_inv : D⁻¹ = Matrix.diagonal (fun ik : (Fin 2 × Fin 2) × Fin 2 ↦ (lamM ik.2)⁻¹) := by
    rw [hD_diag]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [mul_inv_cancel₀ (hlamM_ne a.2)]
    · simp [hab]
  have h00 := congr_fun (congr_fun hEq ((0, 0), 0)) ((0, 0), 0)
  rw [hD_inv, hD_diag] at h00
  simp only [Matrix.diagonal_mul, Matrix.blockDiagonal_apply_eq, tildeZBlock_apply,
    modeAntidiagTwo_apply, B, Γ, lamM] at h00
  norm_num at h00

/-! ### Shared $2 \times 2$ Modal Similarity Transform and $s \times s$ Parametric Matrices -/

/-- The $2 \times 2$ modal eigenvector matrix
$F_\lambda = \begin{bmatrix} \mathbf{i} & \lambda^{-1/2} \\ -\mathbf{i} & \lambda^{-1/2}
\end{bmatrix}$ over $\mathbb{C}$. -/
noncomputable def modeTransformTwo (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then Complex.I else -Complex.I) else lam ^ (-1 / 2 : ℂ)

theorem modeTransformTwo_def (lam : ℂ) :
    modeTransformTwo lam =
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then Complex.I else -Complex.I) else lam ^ (-1 / 2 : ℂ) := by rfl

@[simp, grind =]
theorem modeTransformTwo_apply (lam : ℂ) (i j : Fin 2) :
    modeTransformTwo lam i j =
      if j = 0 then (if i = 0 then Complex.I else -Complex.I) else lam ^ (-1 / 2 : ℂ) := by rfl

/-- Explicit inverse $\frac{1}{2}\begin{bmatrix} -\mathbf{i} & \mathbf{i} \\ \lambda^{1/2} &
\lambda^{1/2} \end{bmatrix}$ of $F_\lambda$ for $\lambda \neq 0$. -/
noncomputable def modeTransformTwoInv (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -Complex.I else Complex.I) else lam ^ (1 / 2 : ℂ)

theorem modeTransformTwoInv_def (lam : ℂ) :
    modeTransformTwoInv lam =
      (1 / 2 : ℂ) •
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then -Complex.I else Complex.I) else lam ^ (1 / 2 : ℂ) := by rfl

@[simp, grind =]
theorem modeTransformTwoInv_apply (lam : ℂ) (i j : Fin 2) :
    modeTransformTwoInv lam i j =
      (1 / 2 : ℂ) *
        if i = 0 then (if j = 0 then -Complex.I else Complex.I) else lam ^ (1 / 2 : ℂ) := by rfl

theorem modeTransformTwo_mul_modeTransformTwoInv {lam : ℂ} (hlam : lam ≠ 0) :
    modeTransformTwo lam * modeTransformTwoInv lam = 1 := by
  have hpow : lam ^ (-1 / 2 : ℂ) * lam ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hlam]
    norm_num
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, modeTransformTwo_apply, modeTransformTwoInv_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination (1 / 2 : ℂ) * hpow - (1 / 2 : ℂ) * hI
  · simp only [Fin.zero_eta, Fin.mk_one, modeTransformTwo_apply, modeTransformTwoInv_apply,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination (1 / 2 : ℂ) * hpow + (1 / 2 : ℂ) * hI
  · simp only [Fin.mk_one, Fin.zero_eta, modeTransformTwo_apply, modeTransformTwoInv_apply,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination (1 / 2 : ℂ) * hpow + (1 / 2 : ℂ) * hI
  · simp only [Fin.mk_one, modeTransformTwo_apply, modeTransformTwoInv_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination (1 / 2 : ℂ) * hpow - (1 / 2 : ℂ) * hI

theorem modeTransformTwoInv_mul_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    modeTransformTwoInv lam * modeTransformTwo lam = 1 := by
  have hpow : lam ^ (1 / 2 : ℂ) * lam ^ (-1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hlam]
    norm_num
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, modeTransformTwo_apply, modeTransformTwoInv_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination -hI
  · simp only [Fin.zero_eta, Fin.mk_one, modeTransformTwo_apply, modeTransformTwoInv_apply,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, modeTransformTwo_apply, modeTransformTwoInv_apply,
      Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · simp only [Fin.mk_one, modeTransformTwo_apply, modeTransformTwoInv_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    linear_combination hpow

theorem det_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    (modeTransformTwo lam).det = 2 * Complex.I * lam ^ (-1 / 2 : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [modeTransformTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    Complex.cpow_def_of_ne_zero hlam]
  ring

theorem isUnit_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    IsUnit (modeTransformTwo lam) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_modeTransformTwo hlam, isUnit_iff_ne_zero]
  refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
  exact Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr hlam

theorem inv_modeTransformTwo {lam : ℂ} (hlam : lam ≠ 0) :
    (modeTransformTwo lam)⁻¹ = modeTransformTwoInv lam := by
  have _ : Invertible (modeTransformTwo lam) := (isUnit_modeTransformTwo hlam).invertible
  exact Matrix.inv_eq_right_inv (modeTransformTwo_mul_modeTransformTwoInv hlam)

/-- Wave spectral parameter $\theta = \mathbf{i} h_t \lambda^{1/2}$. -/
noncomputable def waveTheta (ht lam : ℂ) : ℂ :=
  Complex.I * ht * lam ^ (1 / 2 : ℂ)

theorem waveTheta_def (ht lam : ℂ) :
    waveTheta ht lam = Complex.I * ht * lam ^ (1 / 2 : ℂ) := by rfl

@[simp, grind =]
theorem waveTheta_apply (ht lam : ℂ) :
    waveTheta ht lam = Complex.I * ht * lam ^ (1 / 2 : ℂ) := by rfl

/-- Parametric $s \times s$ IRK stage matrix $T_\theta = I_s - \theta A$. -/
def paramStageMatrix {σ : Type*} [DecidableEq σ] (A : Matrix σ σ ℂ) (θ : ℂ) : Matrix σ σ ℂ :=
  1 - θ • A

theorem paramStageMatrix_def {σ : Type*} [DecidableEq σ] (A : Matrix σ σ ℂ) (θ : ℂ) :
    paramStageMatrix A θ = 1 - θ • A := by rfl

@[simp, grind =]
theorem paramStageMatrix_apply {σ : Type*} [DecidableEq σ] (A : Matrix σ σ ℂ) (θ : ℂ)
    (i j : σ) :
    paramStageMatrix A θ i j = (1 : Matrix σ σ ℂ) i j - θ * A i j := by
  simp [paramStageMatrix]

/-- Parametric $s \times s$ IRK preconditioner matrix $P_\theta = I_s - \theta \tilde{A}$. -/
def paramPrecondMatrix {σ : Type*} [DecidableEq σ] (tildeA : Matrix σ σ ℂ) (θ : ℂ) :
    Matrix σ σ ℂ :=
  1 - θ • tildeA

theorem paramPrecondMatrix_def {σ : Type*} [DecidableEq σ] (tildeA : Matrix σ σ ℂ) (θ : ℂ) :
    paramPrecondMatrix tildeA θ = 1 - θ • tildeA := by rfl

@[simp, grind =]
theorem paramPrecondMatrix_apply {σ : Type*} [DecidableEq σ] (tildeA : Matrix σ σ ℂ) (θ : ℂ)
    (i j : σ) :
    paramPrecondMatrix tildeA θ i j = (1 : Matrix σ σ ℂ) i j - θ * tildeA i j := by
  simp [paramPrecondMatrix]

/-- Parametric $s \times s$ preconditioned stage matrix $X_\theta = P_\theta^{-1} T_\theta$. -/
noncomputable def paramSystemMatrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (θ : ℂ) : Matrix σ σ ℂ :=
  (paramPrecondMatrix tildeA θ)⁻¹ * paramStageMatrix A θ

theorem paramSystemMatrix_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (θ : ℂ) :
    paramSystemMatrix A tildeA θ = (paramPrecondMatrix tildeA θ)⁻¹ * paramStageMatrix A θ := by rfl

@[simp, grind =]
theorem paramSystemMatrix_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A tildeA : Matrix σ σ ℂ) (θ : ℂ) (i j : σ) :
    paramSystemMatrix A tildeA θ i j =
      ((paramPrecondMatrix tildeA θ)⁻¹ * paramStageMatrix A θ) i j := by rfl

end Papers.arxiv_2609_34620
