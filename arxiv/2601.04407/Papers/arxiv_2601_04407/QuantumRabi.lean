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

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantum Rabi Model, Parity Selection Rules, and Jaynes-Cummings Dispersive Shift

Formalizes QRM parity-sector tridiagonalization, dressed operators, Stassi-Nori dephasing
protection (matrix and $L^2(\mathbb{R})$), unprotected relaxation, Jaynes-Cummings vacuum Rabi
splitting, and the Koch dispersive shift (`arXiv:2601.04407v3`, Secs. 3.4–3.5, 8.4–8.6, 9.4–9.5,
11.1–11.3).

## Formalization Notes

In `arXiv:2601.04407v3` (with concrete witnesses in `Papers.arxiv_2601_04407.Errata`):
1. `\label{prop:qrm_tridiagonal}` uses the $\hat{\sigma}_z$ parity basis of Secs. 8.6 & 11.1
   (rather than $|\pm\rangle$, which are swapped by $\hat{\Pi}$ and coupled by $\hat{\sigma}_z$).
2. `\label{eq:one_exc_shifts}` reverses the signs of the one-excitation dispersive shifts
   $\pm g_{01}^2 / \Delta_{01}$; the exact signs proved here yield `\label{eq:koch_formula}`.
-/

public section

namespace Papers.arxiv_2601_04407

open Matrix MeasureTheory
open scoped Kronecker

/-! ## Section 1: Pauli Operators and Bosonic Hermite Matrix Elements -/

/-- The Pauli $\sigma_x$ matrix via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- The Pauli $\sigma_z$ matrix via `TauCeti.pauli` ($|e\rangle = e_0$, $|g\rangle = e_1$). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Entrywise formula for `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i ≠ j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]

/-- Entrywise formula for `pauliZ`. -/
theorem pauliZ_apply (i j : Fin 2) : pauliZ i j = if i = j then (-1 : ℂ) ^ (i : ℕ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]

/-- `pauliX` squares to the identity. -/
theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  simpa [pauliX, show (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 by
    simp [dotProduct, Fin.sum_univ_three]] using TauCeti.pauli_mul_self ![1, 0, 0]

/-- `pauliZ` squares to the identity. -/
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  simpa [pauliZ, show (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 by
    simp [dotProduct, Fin.sum_univ_three]] using TauCeti.pauli_mul_self ![0, 0, 1]

/-- Conjugation by `pauliZ` negates `pauliX`: $\sigma_z \sigma_x \sigma_z = -\sigma_x$. -/
theorem pauliZ_mul_pauliX_mul_pauliZ : pauliZ * pauliX * pauliZ = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply, pauliZ_apply]

private lemma integral_hermite_ladder (m n : ℕ) (s : ℝ) (g : ℝ → ℝ)
    (hpt : ∀ x : ℝ, TauCeti.hermiteFunction m x * g x =
      Real.sqrt ((n : ℝ) + 1) * (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n + 1) x) +
      (s * Real.sqrt (n : ℝ)) *
        (TauCeti.hermiteFunction m x * TauCeti.hermiteFunction (n - 1) x)) :
    ∫ x : ℝ, TauCeti.hermiteFunction m x * g x =
      (if m = n + 1 then Real.sqrt (n + 1 : ℝ) else 0) +
        s * (if m + 1 = n then Real.sqrt (n : ℝ) else 0) := by
  have hI k : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction m x *
      TauCeti.hermiteFunction k x) volume :=
    (TauCeti.memLp_two_hermiteFunction m).integrable_mul (TauCeti.memLp_two_hermiteFunction k)
  simp_rw [hpt]; rw [integral_add ((hI _).const_mul _) ((hI _).const_mul _), integral_const_mul,
    integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]
  cases n with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]; split_ifs <;> ring

private lemma sqrt_two_half (a : ℝ) : Real.sqrt 2 * Real.sqrt (a / 2) = Real.sqrt a := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring

/-- Exact position quadrature matrix element on $L^2(\mathbb{R})$ Hermite functions. -/
theorem integral_hermite_mul_sqrtTwo_x_hermite (m n : ℕ) :
    ∫ x : ℝ, TauCeti.hermiteFunction m x * (Real.sqrt 2 * x * TauCeti.hermiteFunction n x) =
      (if m = n + 1 then Real.sqrt (n + 1 : ℝ) else 0) +
        (if m + 1 = n then Real.sqrt (n : ℝ) else 0) := by
  let ψ := TauCeti.hermiteFunction
  simpa using integral_hermite_ladder m n 1 (fun x ↦ Real.sqrt 2 * x * ψ n x) fun x ↦ by
    linear_combination ψ m x * Real.sqrt 2 * TauCeti.mul_hermiteFunction n x +
      ψ m x * ψ (n + 1) x * sqrt_two_half ((n : ℝ) + 1) +
      ψ m x * ψ (n - 1) x * sqrt_two_half (n : ℝ)

/-- Exact momentum quadrature matrix element on $L^2(\mathbb{R})$ Hermite functions. -/
theorem integral_hermite_mul_neg_sqrtTwo_deriv_hermite (m n : ℕ) :
    ∫ x : ℝ, TauCeti.hermiteFunction m x *
        (-(Real.sqrt 2 * deriv (TauCeti.hermiteFunction n) x)) =
      (if m = n + 1 then Real.sqrt (n + 1 : ℝ) else 0) -
        (if m + 1 = n then Real.sqrt (n : ℝ) else 0) := by
  let ψ := TauCeti.hermiteFunction
  rw [integral_hermite_ladder m n (-1) (fun x ↦ -(Real.sqrt 2 * deriv (ψ n) x)) fun x ↦ by
    linear_combination -ψ m x * Real.sqrt 2 * TauCeti.deriv_hermiteFunction n x +
      ψ m x * ψ (n + 1) x * sqrt_two_half ((n : ℝ) + 1) -
      ψ m x * ψ (n - 1) x * sqrt_two_half (n : ℝ)]; ring

/-! ## Section 2: Truncated QRM Hamiltonian, Parity Operator, and Proposition 3.6 -/

/-- Truncated bosonic position operator $\hat{X} = \hat{a} + \hat{a}^\dagger$ on Hermite basis. -/
noncomputable def qrmBosonX (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun m n ↦ ((∫ x : ℝ, TauCeti.hermiteFunction m.1 x *
    (Real.sqrt 2 * x * TauCeti.hermiteFunction n.1 x) : ℝ) : ℂ)

/-- Closed-form matrix elements of `qrmBosonX`. -/
theorem qrmBosonX_apply (N : ℕ) (m n : Fin (N + 1)) :
    qrmBosonX N m n = (if m.1 = n.1 + 1 then (Real.sqrt (n.1 + 1 : ℝ) : ℂ) else 0) +
      (if m.1 + 1 = n.1 then (Real.sqrt (n.1 : ℝ) : ℂ) else 0) := by
  simp only [qrmBosonX, of_apply, integral_hermite_mul_sqrtTwo_x_hermite, Complex.ofReal_add]
  congr 1 <;> split_ifs <;> simp

/-- `qrmBosonX` is Hermitian. -/
theorem isHermitian_qrmBosonX (N : ℕ) : (qrmBosonX N).IsHermitian := by
  ext m n; simp only [conjTranspose_apply, qrmBosonX, of_apply, Complex.star_def,
    Complex.conj_ofReal]; congr 2; ext x; ring

/-- Truncated bosonic momentum operator $\hat{P} = i(\hat{a}^\dagger - \hat{a})$. -/
noncomputable def qrmBosonP (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun m n ↦ Complex.I * ((∫ x : ℝ, TauCeti.hermiteFunction m.1 x *
    (-(Real.sqrt 2 * deriv (TauCeti.hermiteFunction n.1) x)) : ℝ) : ℂ)

/-- Closed-form matrix elements of `qrmBosonP`. -/
theorem qrmBosonP_apply (N : ℕ) (m n : Fin (N + 1)) :
    qrmBosonP N m n = Complex.I * ((if m.1 = n.1 + 1 then (Real.sqrt (n.1 + 1 : ℝ) : ℂ) else 0) -
      (if m.1 + 1 = n.1 then (Real.sqrt (n.1 : ℝ) : ℂ) else 0)) := by
  simp only [qrmBosonP, of_apply, integral_hermite_mul_neg_sqrtTwo_deriv_hermite,
    Complex.ofReal_sub]; congr 2 <;> split_ifs <;> simp

/-- Truncated bosonic number operator $\hat{n} = \hat{a}^\dagger \hat{a}$. -/
def qrmBosonNumber (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := diagonal fun n ↦ (n.1 : ℂ)

/-- Full qubit-resonator position operator $I_2 \otimes \hat{X}$. -/
noncomputable def qrmFullX (N : ℕ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qrmBosonX N

/-- Full qubit-resonator momentum operator $I_2 \otimes \hat{P}$. -/
noncomputable def qrmFullP (N : ℕ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qrmBosonP N

/-- Full qubit $\sigma_z$ operator $\sigma_z \otimes I_{N+1}$. -/
def qrmFullSigmaZ (N : ℕ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  pauliZ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)

/-- Truncated QRM Hamiltonian $\hbar\omega_c(I \otimes \hat{n}) + \frac{\hbar\omega_q}{2}
(\sigma_z \otimes I) + \hbar g(\sigma_x \otimes \hat{X})$ on `Fin 2 × Fin (N + 1)`. -/
noncomputable def qrmHamiltonian (ℏ ωc ωq g : ℝ) (N : ℕ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  ((ℏ * ωc : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qrmBosonNumber N) +
    ((ℏ * ωq / 2 : ℝ) : ℂ) • qrmFullSigmaZ N + ((ℏ * g : ℝ) : ℂ) • (pauliX ⊗ₖ qrmBosonX N)

/-- Truncated QRM parity operator $\Pi = \sigma_z \otimes (-1)^{\hat{n}}$. -/
def qrmParity (N : ℕ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  pauliZ ⊗ₖ diagonal fun n ↦ (-1 : ℂ) ^ n.1

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_mul_of_adj {a b : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = -1 := by
  rcases h with rfl | rfl <;> rw [pow_succ] <;> linear_combination -neg_one_pow_sq _

private lemma qrmParity_eq_diagonal (N : ℕ) :
    qrmParity N = Matrix.diagonal fun p ↦ (-1 : ℂ) ^ (p.1.1 + p.2.1) := by
  ext ⟨q₁, n₁⟩ ⟨q₂, n₂⟩; by_cases h : (q₁, n₁) = (q₂, n₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [qrmParity, pauliZ_apply, pow_add]
  · rw [diagonal_apply_ne _ h]; by_cases hq : q₁ = q₂
    · simp [qrmParity, show n₁ ≠ n₂ from fun hn ↦ h (Prod.ext hq hn)]
    · simp [qrmParity, pauliZ_apply, hq]

private lemma bosonParity_conj_X (N : ℕ) :
    (diagonal fun n : Fin (N + 1) ↦ (-1 : ℂ) ^ n.1) * qrmBosonX N *
      (diagonal fun n : Fin (N + 1) ↦ (-1 : ℂ) ^ n.1) = -qrmBosonX N := by
  ext j k; simp only [diagonal_mul, mul_diagonal, Matrix.neg_apply, qrmBosonX_apply]
  by_cases h1 : j.1 = k.1 + 1
  · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
    linear_combination (Real.sqrt (k.1 + 1 : ℝ) : ℂ) * neg_one_pow_mul_of_adj (Or.inr h1.symm)
  · by_cases h2 : j.1 + 1 = k.1
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      linear_combination (Real.sqrt (k.1 : ℝ) : ℂ) * neg_one_pow_mul_of_adj (Or.inl h2)
    · simp [h1, h2]

private lemma qrmHamiltonian_apply (ℏ ωc ωq g : ℝ) (N : ℕ) (q₁ q₂ : Fin 2) (j k : Fin (N + 1)) :
    qrmHamiltonian ℏ ωc ωq g N (q₁, j) (q₂, k) =
      if j = k then
        if q₁ = q₂ then ((ℏ * ωc * j.1 + (-1 : ℝ) ^ q₁.1 * (ℏ * ωq / 2) : ℝ) : ℂ) else 0
      else if j.1 + 1 = k.1 then if q₁ ≠ q₂ then ((ℏ * g * Real.sqrt k.1 : ℝ) : ℂ) else 0
      else if k.1 + 1 = j.1 then if q₁ ≠ q₂ then ((ℏ * g * Real.sqrt j.1 : ℝ) : ℂ) else 0
      else 0 := by
  simp only [qrmHamiltonian, qrmFullSigmaZ, Matrix.add_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul, qrmBosonNumber, diagonal_apply, qrmBosonX_apply,
    pauliZ_apply, pauliX_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; by_cases hq : q₁ = q₂ <;> simp [hq]; ring
  · by_cases h1 : j.1 + 1 = k.1
    · by_cases hq : q₁ = q₂ <;> simp [hjk, h1, show ¬(j.1 = k.1 + 1) by omega, hq]
    · by_cases h2 : k.1 + 1 = j.1
      · simp only [hjk, h1, ↓reduceIte]; by_cases hq : q₁ = q₂ <;> simp [← h2, hq]
      · simp [hjk, h1, h2, show ¬(j.1 = k.1 + 1) from fun h ↦ h2 h.symm]

/-- The truncated QRM Hamiltonian is Hermitian for all real parameters. -/
theorem isHermitian_qrmHamiltonian (ℏ ωc ωq g : ℝ) (N : ℕ) :
    (qrmHamiltonian ℏ ωc ωq g N).IsHermitian := by
  have hNum : (qrmBosonNumber N).IsHermitian := by
    ext m n; by_cases h : m = n <;> simp [qrmBosonNumber, h, eq_comm]
  change (qrmHamiltonian ℏ ωc ωq g N)ᴴ = qrmHamiltonian ℏ ωc ωq g N
  simp only [qrmHamiltonian, qrmFullSigmaZ, conjTranspose_add, conjTranspose_smul,
    conjTranspose_kronecker, conjTranspose_one, Complex.star_def, Complex.conj_ofReal, pauliX,
    pauliZ, (TauCeti.isHermitian_pauli _).eq, hNum.eq, (isHermitian_qrmBosonX N).eq]

/-- Spectral decomposition of `qrmHamiltonian` via `Matrix.IsHermitian.spectral_theorem`. -/
theorem qrmHamiltonian_spectral_theorem (ℏ ωc ωq g : ℝ) (N : ℕ) :
    let hH := isHermitian_qrmHamiltonian ℏ ωc ωq g N
    qrmHamiltonian ℏ ωc ωq g N = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) :=
  (isHermitian_qrmHamiltonian ℏ ωc ωq g N).spectral_theorem

/-- The QRM parity operator is Hermitian. -/
theorem isHermitian_qrmParity (N : ℕ) : (qrmParity N).IsHermitian := by
  rw [qrmParity_eq_diagonal]; ext p q; by_cases h : p = q <;> simp [h, eq_comm]

/-- The QRM parity operator is an involution: $\Pi^2 = I$. -/
theorem qrmParity_sq_eq_one (N : ℕ) : qrmParity N * qrmParity N = 1 := by
  rw [qrmParity_eq_diagonal, diagonal_mul_diagonal, ← diagonal_one]; congr 1
  ext p; exact neg_one_pow_sq _

/-- The full position operator $\hat{X} = I \otimes (\hat{a} + \hat{a}^\dagger)$ is parity-odd. -/
theorem qrmParity_anticomm_X (N : ℕ) : qrmParity N * qrmFullX N * qrmParity N = -qrmFullX N := by
  rw [qrmParity, qrmFullX, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    pauliZ_mul_pauliZ, bosonParity_conj_X]
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply]

/-- The full qubit operator $\sigma_z \otimes I$ is parity-even. -/
theorem qrmParity_comm_sigmaZ (N : ℕ) :
    qrmParity N * qrmFullSigmaZ N * qrmParity N = qrmFullSigmaZ N := by
  rw [qrmParity, qrmFullSigmaZ, ← mul_kronecker_mul, ← mul_kronecker_mul, pauliZ_mul_pauliZ,
    Matrix.one_mul, Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
  congr 2; ext n; exact neg_one_pow_sq _

/-- Parity conservation: $[\Pi, \hat{H}_{\mathrm{QRM}}] = 0$. -/
theorem qrmParity_comm_qrmHamiltonian (ℏ ωc ωq g : ℝ) (N : ℕ) :
    qrmParity N * qrmHamiltonian ℏ ωc ωq g N = qrmHamiltonian ℏ ωc ωq g N * qrmParity N := by
  have hconj : qrmParity N * qrmHamiltonian ℏ ωc ωq g N * qrmParity N =
      qrmHamiltonian ℏ ωc ωq g N := by
    have hN : qrmParity N * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qrmBosonNumber N) * qrmParity N =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qrmBosonNumber N := by
      rw [qrmParity, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, pauliZ_mul_pauliZ]
      congr 1; simp only [qrmBosonNumber, diagonal_mul_diagonal]; congr 1
      ext n; linear_combination (n.1 : ℂ) * neg_one_pow_sq n.1
    have hX : qrmParity N * (pauliX ⊗ₖ qrmBosonX N) * qrmParity N = pauliX ⊗ₖ qrmBosonX N := by
      rw [qrmParity, ← mul_kronecker_mul, ← mul_kronecker_mul, pauliZ_mul_pauliX_mul_pauliZ,
        bosonParity_conj_X]; ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply]
    simp only [qrmHamiltonian, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hN,
      qrmParity_comm_sigmaZ, hX]
  calc qrmParity N * qrmHamiltonian ℏ ωc ωq g N
      = qrmParity N * qrmHamiltonian ℏ ωc ωq g N * (qrmParity N * qrmParity N) := by
          rw [qrmParity_sq_eq_one, Matrix.mul_one]
    _ = (qrmParity N * qrmHamiltonian ℏ ωc ωq g N * qrmParity N) * qrmParity N := by
          simp only [Matrix.mul_assoc]
    _ = qrmHamiltonian ℏ ωc ωq g N * qrmParity N := by rw [hconj]

/-- Diagonal entries $d_n^{(p)} = \hbar\omega_c n + (-1)^{n+p}\frac{\hbar\omega_q}{2}$ of the
QRM parity Jacobi matrices ($p = 0$ even, $p = 1$ odd). -/
noncomputable def qrmDiag (ℏ ωc ωq : ℝ) (p n : ℕ) : ℝ :=
  ℏ * ωc * (n : ℝ) + (-1 : ℝ) ^ (n + p) * (ℏ * ωq / 2)

/-- Off-diagonal entries $\beta_n = \hbar g \sqrt{n}$ of the QRM parity Jacobi matrices. -/
noncomputable def qrmOffDiag (ℏ g : ℝ) (n : ℕ) : ℝ := ℏ * g * Real.sqrt (n : ℝ)

/-- Parity-sector basis bijection ordering even (`Sum.inl k`) and odd (`Sum.inr k`) states. -/
def paritySectorEquiv (N : ℕ) : (Fin (N + 1) ⊕ Fin (N + 1)) ≃ (Fin 2 × Fin (N + 1)) where
  toFun
    | Sum.inl k => (if Even k.1 then 0 else 1, k)
    | Sum.inr k => (if Even k.1 then 1 else 0, k)
  invFun p := if (p.1 = 0 ↔ Even p.2.1) then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x with | inl k | inr k => by_cases hk : Even k.1 <;> simp [hk]
  right_inv p := by rcases p with ⟨q, k⟩; fin_cases q <;> by_cases hk : Even k.1 <;> simp [hk]

/-- Every even-sector vector (`Sum.inl k`) has parity $+1$ and every odd-sector vector
(`Sum.inr k`) has parity $-1$. -/
theorem qrmParity_mulVec_paritySectorEquiv (N : ℕ) (x : Fin (N + 1) ⊕ Fin (N + 1)) :
    qrmParity N *ᵥ Pi.single (paritySectorEquiv N x) 1 =
      (x.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1)) • Pi.single (paritySectorEquiv N x) 1 := by
  ext r; rw [qrmParity_eq_diagonal, mulVec_diagonal]
  by_cases hr : r = paritySectorEquiv N x
  · subst hr
    cases x with
    | inl k =>
      by_cases hk : Even k.1
      · simp [paritySectorEquiv, hk, hk.neg_one_pow]
      · simp [paritySectorEquiv, hk, pow_add, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk)]
    | inr k =>
      by_cases hk : Even k.1
      · simp [paritySectorEquiv, hk]
      · simp [paritySectorEquiv, hk, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk)]
  · simp [Pi.single_eq_of_ne hr]

/-- **Proposition 3.6 (Tridiagonal Structure of the QRM).** Reindexing `qrmHamiltonian` by
`paritySectorEquiv N` yields the block-diagonal sum of even and odd `Polynomial.jacobiMatrix`. -/
theorem qrmHamiltonian_reindex_paritySectorEquiv (ℏ ωc ωq g : ℝ) (N : ℕ) :
    Matrix.reindex (paritySectorEquiv N).symm (paritySectorEquiv N).symm
        (qrmHamiltonian ℏ ωc ωq g N) =
      Matrix.fromBlocks
        ((Polynomial.jacobiMatrix (qrmDiag ℏ ωc ωq 0) (qrmOffDiag ℏ g) (N + 1)).map
          Complex.ofReal) 0 0
        ((Polynomial.jacobiMatrix (qrmDiag ℏ ωc ωq 1) (qrmOffDiag ℏ g) (N + 1)).map
          Complex.ofReal) := by
  have hpar (a b : ℕ) :
      ((if Even a then (0 : Fin 2) else 1) = if Even b then 0 else 1) ↔ Even (a + b) := by
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Nat.even_add]
  have hsign (a : ℕ) : (-1 : ℝ) ^ (if Even a then (0 : Fin 2) else 1).1 = (-1 : ℝ) ^ a := by
    by_cases ha : Even a; · simp [ha, ha.neg_one_pow]
    · simp [ha, Odd.neg_one_pow (Nat.not_even_iff_odd.mp ha)]
  have hodd (a p₁ p₂ : ℕ) :
      ((if Even (a + p₁) then (0 : Fin 2) else 1) ≠ if Even (a + 1 + p₂) then 0 else 1) ↔
        Even (p₁ + p₂) := by
    rw [ne_eq, hpar, show a + p₁ + (a + 1 + p₂) = 2 * a + (p₁ + p₂) + 1 by omega,
      Nat.even_add_one, Nat.even_add]; simp
  have hstep (p₁ p₂ : ℕ) (j k : Fin (N + 1)) :
      qrmHamiltonian ℏ ωc ωq g N
          (if Even (j.1 + p₁) then 0 else 1, j) (if Even (k.1 + p₂) then 0 else 1, k) =
        if Even (p₁ + p₂) then
          ((Polynomial.jacobiMatrix (qrmDiag ℏ ωc ωq p₁) (qrmOffDiag ℏ g) (N + 1) j k : ℝ) : ℂ)
        else 0 := by
    rw [qrmHamiltonian_apply]; simp only [Polynomial.jacobiMatrix_apply, qrmDiag, qrmOffDiag]
    by_cases hjk : j = k
    · subst hjk
      have heq : ((if Even (j.1 + p₁) then (0 : Fin 2) else 1) =
          if Even (j.1 + p₂) then 0 else 1) ↔ Even (p₁ + p₂) := by
        rw [hpar, show j.1 + p₁ + (j.1 + p₂) = 2 * j.1 + (p₁ + p₂) by omega, Nat.even_add]; simp
      simp only [↓reduceIte, heq, hsign]
    · simp only [hjk, show j.1 ≠ k.1 from fun h ↦ hjk (Fin.ext h), ↓reduceIte]
      by_cases h1 : j.1 + 1 = k.1
      · simp only [h1, ↓reduceIte]; simp only [← h1, hodd]
      · by_cases h2 : k.1 + 1 = j.1
        · simp only [h1, h2, ↓reduceIte]
          have hne : ((if Even (k.1 + 1 + p₁) then (0 : Fin 2) else 1) ≠
              if Even (k.1 + p₂) then 0 else 1) ↔ Even (p₁ + p₂) := by
            rw [ne_comm, hodd, add_comm p₂ p₁]
          simp only [← h2, hne]
        · simp [h1, h2]
  have hflip (k : Fin (N + 1)) :
      (if Even k.1 then (1 : Fin 2) else 0) = if Even (k.1 + 1) then 0 else 1 := by
    by_cases hk : Even k.1 <;> simp [hk, Nat.even_add_one]
  ext x y; rcases x with j | j <;> rcases y with k | k
  · simpa [reindex_apply, submatrix_apply, paritySectorEquiv] using hstep 0 0 j k
  · simpa [reindex_apply, submatrix_apply, paritySectorEquiv, hflip] using hstep 0 1 j k
  · simpa [reindex_apply, submatrix_apply, paritySectorEquiv, hflip] using hstep 1 0 j k
  · simpa [reindex_apply, submatrix_apply, paritySectorEquiv, hflip] using hstep 1 1 j k

/-! ## Section 3: Dressed Operators (Definition 3.7) -/

/-- **Definition 3.7.** Dressed lowering operator
$\hat{O}^+ = \sum_{j > i} \langle E_i | \hat{O} | E_j \rangle |E_i\rangle\langle E_j|$. -/
def dressedLoweringOp {ι : Type*} [Fintype ι] {M : ℕ}
    (ψ : Fin M → (ι → ℂ)) (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
    (star (ψ i) ⬝ᵥ O *ᵥ ψ j) • Matrix.vecMulVec (ψ i) (star (ψ j))

/-- Matrix elements of `dressedLoweringOp` in an orthonormal basis retain only $a < b$. -/
theorem dressedLoweringOp_matrixElem {ι : Type*} [Fintype ι] {M : ℕ}
    (ψ : Fin M → (ι → ℂ)) (hψ : ∀ a b : Fin M, star (ψ a) ⬝ᵥ ψ b = if a = b then 1 else 0)
    (O : Matrix ι ι ℂ) (a b : Fin M) :
    star (ψ a) ⬝ᵥ dressedLoweringOp ψ O *ᵥ ψ b =
      if a < b then star (ψ a) ⬝ᵥ O *ᵥ ψ b else 0 := by
  have hterm (i j : Fin M) :
      star (ψ a) ⬝ᵥ ((star (ψ i) ⬝ᵥ O *ᵥ ψ j) • vecMulVec (ψ i) (star (ψ j))) *ᵥ ψ b =
        (star (ψ i) ⬝ᵥ O *ᵥ ψ j) * (star (ψ a) ⬝ᵥ ψ i) * (star (ψ j) ⬝ᵥ ψ b) := by
    rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  simp only [dressedLoweringOp, sum_mulVec, dotProduct_sum, hterm, hψ]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  by_cases hab : a < b
  · rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) h)]; simp [hab]
  · rw [Finset.sum_eq_zero fun _ hj ↦ by
      simp [show _ ≠ b from fun h ↦ hab (h ▸ (Finset.mem_filter.mp hj).2)]]; simp [hab]

/-- When eigenvalues `E` are monotone, any upward transition (`E b < E a`) vanishes. -/
theorem dressedLoweringOp_eq_zero_of_energy_lt {ι : Type*} [Fintype ι] {M : ℕ}
    (ψ : Fin M → (ι → ℂ)) (E : Fin M → ℝ) (hE : Monotone E)
    (hψ : ∀ a b : Fin M, star (ψ a) ⬝ᵥ ψ b = if a = b then 1 else 0)
    (O : Matrix ι ι ℂ) {a b : Fin M} (hba : E b < E a) :
    star (ψ a) ⬝ᵥ dressedLoweringOp ψ O *ᵥ ψ b = 0 := by
  rw [dressedLoweringOp_matrixElem ψ hψ O a b, ite_eq_right]
  exact fun hab ↦ not_le_of_gt hba (hE hab.le)

/-- Dressed position lowering operator $\hat{X}^+$ on the truncated QRM Hilbert space. -/
noncomputable def dressedXPlus {M : ℕ} (N : ℕ) (ψ : Fin M → (Fin 2 × Fin (N + 1) → ℂ)) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ := dressedLoweringOp ψ (qrmFullX N)

/-- Dressed momentum lowering operator $\hat{P}^+$ on the truncated QRM Hilbert space. -/
noncomputable def dressedPPlus {M : ℕ} (N : ℕ) (ψ : Fin M → (Fin 2 × Fin (N + 1) → ℂ)) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ := dressedLoweringOp ψ (qrmFullP N)

/-! ## Section 4: Parity Selection Rules, Dephasing Protection, and Unprotected Relaxation -/

/-- **General Parity Selection Rule.** For a Hermitian involution $P$, parity-odd $\hat{O}$
($P\hat{O}P = -\hat{O}$), and $P|\psi\rangle = s|\psi\rangle$ ($s = \pm 1$),
$\langle\psi \mid \hat{O} \mid \psi\rangle = 0$. -/
theorem parity_odd_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P O : Matrix ι ι ℂ) (hP_herm : P.IsHermitian) (hP_sq : P * P = 1)
    (hO_odd : P * O * P = -O) (ψ : ι → ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hψ : P *ᵥ ψ = (s : ℂ) • ψ) : star ψ ⬝ᵥ O *ᵥ ψ = 0 := by
  have hs2 : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hPO : (P * P) * O * (P * P) = -(P * O * P) := by
    calc (P * P) * O * (P * P) = P * (P * O * P) * P := by simp only [Matrix.mul_assoc]
      _ = P * (-O) * P := by rw [hO_odd]
      _ = -(P * O * P) := by simp
  have hneg : star ψ ⬝ᵥ O *ᵥ ψ = -(star ψ ⬝ᵥ O *ᵥ ψ) := by
    calc star ψ ⬝ᵥ O *ᵥ ψ = star ψ ⬝ᵥ ((P * P) * O * (P * P)) *ᵥ ψ := by
          rw [hP_sq, one_mul, mul_one]
      _ = -(star (P *ᵥ ψ) ⬝ᵥ O *ᵥ (P *ᵥ ψ)) := by
          rw [hPO, neg_mulVec, dotProduct_neg]; simp only [Matrix.mul_assoc, ← mulVec_mulVec,
            dotProduct_mulVec, star_mulVec, hP_herm.eq]
      _ = -(star ψ ⬝ᵥ O *ᵥ ψ) := by
          rw [hψ]; simp only [star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          linear_combination -(star ψ ⬝ᵥ O *ᵥ ψ) * hs2
  linear_combination (1 / 2 : ℂ) * hneg

/-- **Infinite-Dimensional $L^2(\mathbb{R})$ Parity Selection Rule.** Any eigenstate of
$\Pi = \sigma_z \otimes P_x$ in $L^2(\mathbb{R}; \mathbb{C})^2$ lying in the position-expectation
domain has zero position expectation. -/
theorem l2_parity_odd_position_zero
    (ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hψ : ∀ q : Fin 2, ∀ᵐ x : ℝ, ψ q (-x) = ((-1 : ℂ) ^ (q : ℕ) * (s : ℂ)) * ψ q x)
    (hdom : ∀ q : Fin 2,
      Integrable (fun x : ℝ ↦ star (ψ q x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ q x)) :
    ∫ x : ℝ, (star (ψ 0 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 0 x +
      star (ψ 1 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 1 x) = 0 := by
  let g : Fin 2 → ℝ → ℂ := fun q x ↦ star (ψ q x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ q x
  have hs2 : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hzero (q : Fin 2) : ∫ x : ℝ, g q x = 0 := by
    have hqs : ((-1 : ℂ) ^ (q : ℕ) * (s : ℂ)) * ((-1 : ℂ) ^ (q : ℕ) * (s : ℂ)) = 1 := by
      rw [mul_mul_mul_comm, neg_one_pow_sq, hs2, mul_one]
    have hodd : ∀ᵐ x : ℝ, g q (-x) = -g q x := by
      filter_upwards [hψ q] with x hq
      simp only [g, hq, Complex.star_def, map_mul, map_pow, map_neg, map_one,
        Complex.conj_ofReal, mul_neg, Complex.ofReal_neg]
      linear_combination
        -((starRingEnd ℂ) (ψ q x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ q x) * hqs
    linear_combination (1 / 2 : ℂ) * ((integral_neg_eq_self (g q) volume).symm.trans
      ((integral_congr_ae hodd).trans (integral_neg (g q))))
  rw [show (fun x : ℝ ↦ star (ψ 0 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 0 x +
      star (ψ 1 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 1 x) = fun x ↦ g 0 x + g 1 x by rfl,
    integral_add (hdom 0) (hdom 1), hzero 0, hzero 1, add_zero]

/-- Every qubit-Fock basis vector from `TauCeti.hermiteHilbertBasis` satisfies the
$L^2(\mathbb{R})$ parity eigenstate hypothesis of `l2_parity_odd_position_zero`. -/
theorem hermiteHilbertBasis_l2_parity (q : Fin 2) (n : ℕ) :
    let ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ) :=
      fun r ↦ if r = q then TauCeti.hermiteHilbertBasis ℂ n else 0
    ∀ r : Fin 2, ∀ᵐ x : ℝ,
      ψ r (-x) = ((-1 : ℂ) ^ (r : ℕ) * (((-1 : ℝ) ^ (n + q.1) : ℝ) : ℂ)) * ψ r x := by
  intro ψ r
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  by_cases hrq : r = q
  · subst hrq
    have hcoe : (⇑(TauCeti.hermiteHilbertBasis ℂ n) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ) := by
      simpa [TauCeti.coe_hermiteHilbertBasis] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n
    filter_upwards [hcoe, hqmp.ae_eq_comp hcoe] with x hx hnx
    simp only [Function.comp_apply] at hnx
    simp only [ψ, ↓reduceIte, hx, hnx, TauCeti.hermiteFunction_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, pow_add]
    linear_combination (TauCeti.hermiteFunction n x : ℂ) * (-1 : ℂ) ^ n * (-neg_one_pow_sq r.1)
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
      hqmp.ae_eq_comp (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with x hx hnx
    simp only [Function.comp_apply] at hnx
    simp only [ψ, ite_eq_right hrq, hx, hnx, Pi.zero_apply, mul_zero]

/-- Every qubit-Fock basis vector from `TauCeti.hermiteHilbertBasis` satisfies the domain
integrability hypothesis of `l2_parity_odd_position_zero`. -/
theorem hermiteHilbertBasis_l2_position_integrable (q : Fin 2) (n : ℕ) :
    let ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ) :=
      fun r ↦ if r = q then TauCeti.hermiteHilbertBasis ℂ n else 0
    ∀ r : Fin 2,
      Integrable (fun x : ℝ ↦ star (ψ r x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ r x) := by
  intro ψ r
  by_cases hrq : r = q
  · subst hrq
    have hcoe : (⇑(TauCeti.hermiteHilbertBasis ℂ n) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ) := by
      simpa [TauCeti.coe_hermiteHilbertBasis] using TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n
    have hae : (fun x : ℝ ↦ star (ψ r x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ r x) =ᵐ[volume]
        fun x : ℝ ↦ ((Real.sqrt 2 * (TauCeti.hermiteFunction n x *
          (x * TauCeti.hermiteFunction n x)) : ℝ) : ℂ) := by
      filter_upwards [hcoe] with x hx
      simp only [ψ, ↓reduceIte, hx, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hI (k : ℕ) : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction n x *
        TauCeti.hermiteFunction k x) volume :=
      (TauCeti.memLp_two_hermiteFunction n).integrable_mul (TauCeti.memLp_two_hermiteFunction k)
    have hreal : Integrable (fun x : ℝ ↦ Real.sqrt 2 * (TauCeti.hermiteFunction n x *
        (x * TauCeti.hermiteFunction n x))) volume := by
      have hdecomp : (fun x : ℝ ↦ Real.sqrt 2 * (TauCeti.hermiteFunction n x *
          (x * TauCeti.hermiteFunction n x))) =
          fun x : ℝ ↦ Real.sqrt 2 * (Real.sqrt (((n : ℝ) + 1) / 2) *
            (TauCeti.hermiteFunction n x * TauCeti.hermiteFunction (n + 1) x) +
            Real.sqrt ((n : ℝ) / 2) *
            (TauCeti.hermiteFunction n x * TauCeti.hermiteFunction (n - 1) x)) := by
        ext x; rw [TauCeti.mul_hermiteFunction]; ring
      rw [hdecomp]
      exact (((hI (n + 1)).const_mul _).add ((hI (n - 1)).const_mul _)).const_mul _
    exact hreal.ofReal.congr hae.symm
  · have hae : (fun x : ℝ ↦ star (ψ r x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ r x) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
      have hψ : ψ r = 0 := by simp [ψ, hrq]
      rw [hψ, hx]
      simp
    exact (integrable_zero ℝ ℂ volume).congr hae.symm

/-- Every qubit-Fock basis state satisfies both hypotheses of `l2_parity_odd_position_zero` and
hence has zero position expectation. -/
theorem hermiteHilbertBasis_l2_position_zero (q : Fin 2) (n : ℕ) :
    let ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ) :=
      fun r ↦ if r = q then TauCeti.hermiteHilbertBasis ℂ n else 0
    ∫ x : ℝ, (star (ψ 0 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 0 x +
      star (ψ 1 x) * ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ 1 x) = 0 :=
  l2_parity_odd_position_zero _ ((-1 : ℝ) ^ (n + q.1))
    (by rcases Nat.even_or_odd (n + q.1) with h | h <;> [left; right] <;>
      [exact h.neg_one_pow; exact h.neg_one_pow])
    (hermiteHilbertBasis_l2_parity q n)
    (hermiteHilbertBasis_l2_position_integrable q n)

/-- Pure dephasing rate $\Gamma_\varphi^{(X)} = \frac{1}{2} S_0 |X_{00} - X_{11}|^2$. -/
noncomputable def dephasingRate (S0 : ℝ) (X00 X11 : ℂ) : ℝ := (1 / 2) * S0 * ‖X00 - X11‖ ^ 2

/-- **Stassi-Nori Exact Dephasing Protection.** For any $N$, $S_0$, and parity eigenstates
$|\psi_0\rangle, |\psi_1\rangle$, $X_{00} = X_{11} = 0$ and $\Gamma_\varphi^{(X)} = 0$. -/
theorem stassi_nori_dephasing_protection (S0 : ℝ) (N : ℕ)
    (ψ₀ ψ₁ : Fin 2 × Fin (N + 1) → ℂ) (s₀ s₁ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hψ₀ : qrmParity N *ᵥ ψ₀ = (s₀ : ℂ) • ψ₀) (hψ₁ : qrmParity N *ᵥ ψ₁ = (s₁ : ℂ) • ψ₁) :
    star ψ₀ ⬝ᵥ qrmFullX N *ᵥ ψ₀ = 0 ∧ star ψ₁ ⬝ᵥ qrmFullX N *ᵥ ψ₁ = 0 ∧
      dephasingRate S0 (star ψ₀ ⬝ᵥ qrmFullX N *ᵥ ψ₀) (star ψ₁ ⬝ᵥ qrmFullX N *ᵥ ψ₁) = 0 := by
  have h0 := parity_odd_diag_zero (qrmParity N) (qrmFullX N) (isHermitian_qrmParity N)
    (qrmParity_sq_eq_one N) (qrmParity_anticomm_X N) ψ₀ s₀ hs₀ hψ₀
  have h1 := parity_odd_diag_zero (qrmParity N) (qrmFullX N) (isHermitian_qrmParity N)
    (qrmParity_sq_eq_one N) (qrmParity_anticomm_X N) ψ₁ s₁ hs₁ hψ₁
  exact ⟨h0, h1, by simp [dephasingRate, h0, h1]⟩

/-- **Relaxation Is Not Protected (Bare Pair).**
$\langle g, 0 \mid \hat{X} \mid g, 1 \rangle = 1$. -/
theorem qrm_bare_relaxation_ne_zero (N : ℕ) (hN : 1 ≤ N) :
    let e0 : Fin 2 × Fin (N + 1) := (1, ⟨0, Nat.zero_lt_succ N⟩)
    let e1 : Fin 2 × Fin (N + 1) := (1, ⟨1, Nat.succ_lt_succ hN⟩)
    star (Pi.single e0 (1 : ℂ)) ⬝ᵥ qrmFullX N *ᵥ Pi.single e1 1 = 1 := by
  intro e0 e1; rw [mulVec_single_one, Pi.star_single, single_dotProduct]
  simp [qrmFullX, qrmBosonX_apply, e0, e1]

/-- **Relaxation Is Not Protected (Coupled Resonant QRM).** For $\omega > 0, g > 0$, the resonant
$N = 1$ QRM eigenstates $|\psi_0\rangle$ (odd) and $|\psi_1\rangle$ (even) satisfy
$X_{00} = X_{11} = 0$ while $\langle\psi_0 \mid \hat{X} \mid \psi_1\rangle \neq 0$. -/
theorem qrm_coupled_relaxation_ne_zero (ℏ ω g : ℝ) (hω : 0 < ω) (hg : 0 < g) :
    ∃ (ψ₀ ψ₁ : Fin 2 × Fin 2 → ℂ),
      qrmHamiltonian ℏ ω ω g 1 *ᵥ ψ₀ =
        ((ℏ * ω / 2 - ℏ * Real.sqrt (ω ^ 2 + g ^ 2) : ℝ) : ℂ) • ψ₀ ∧
      qrmHamiltonian ℏ ω ω g 1 *ᵥ ψ₁ = ((ℏ * ω / 2 - ℏ * g : ℝ) : ℂ) • ψ₁ ∧
      qrmParity 1 *ᵥ ψ₀ = ((-1 : ℝ) : ℂ) • ψ₀ ∧ qrmParity 1 *ᵥ ψ₁ = ((1 : ℝ) : ℂ) • ψ₁ ∧
      star ψ₀ ⬝ᵥ qrmFullX 1 *ᵥ ψ₀ = 0 ∧ star ψ₁ ⬝ᵥ qrmFullX 1 *ᵥ ψ₁ = 0 ∧
      star ψ₀ ⬝ᵥ qrmFullX 1 *ᵥ ψ₁ ≠ 0 := by
  let R : ℝ := Real.sqrt (ω ^ 2 + g ^ 2)
  have hRsq : (R : ℂ) ^ 2 = (ω : ℂ) ^ 2 + (g : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ ω ^ 2 + g ^ 2)
  let ψ₀ : Fin 2 × Fin 2 → ℂ := fun p ↦
    if p = (1, 0) then ((R + ω : ℝ) : ℂ) else if p = (0, 1) then (-(g : ℂ)) else 0
  let ψ₁ : Fin 2 × Fin 2 → ℂ := fun p ↦
    if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hP0 : qrmParity 1 *ᵥ ψ₀ = ((-1 : ℝ) : ℂ) • ψ₀ := by
    ext ⟨q, n⟩; rw [qrmParity_eq_diagonal, mulVec_diagonal]; fin_cases q <;> fin_cases n <;>
      simp [ψ₀]
  have hP1 : qrmParity 1 *ᵥ ψ₁ = ((1 : ℝ) : ℂ) • ψ₁ := by
    ext ⟨q, n⟩; rw [qrmParity_eq_diagonal, mulVec_diagonal]; fin_cases q <;> fin_cases n <;>
      simp [ψ₁]
  have hH0 : qrmHamiltonian ℏ ω ω g 1 *ᵥ ψ₀ = ((ℏ * ω / 2 - ℏ * R : ℝ) : ℂ) • ψ₀ := by
    ext ⟨q, n⟩; fin_cases q <;> fin_cases n <;>
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        qrmHamiltonian_apply, Pi.smul_apply, smul_eq_mul, ψ₀] <;> norm_num
    · ring
    · linear_combination (ℏ : ℂ) * hRsq
  have hH1 : qrmHamiltonian ℏ ω ω g 1 *ᵥ ψ₁ = ((ℏ * ω / 2 - ℏ * g : ℝ) : ℂ) • ψ₁ := by
    ext ⟨q, n⟩; fin_cases q <;> fin_cases n <;>
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        qrmHamiltonian_apply, Pi.smul_apply, smul_eq_mul, ψ₁] <;> norm_num <;> ring
  have hprot :=
    stassi_nori_dephasing_protection 0 1 ψ₀ ψ₁ (-1) 1 (Or.inr rfl) (Or.inl rfl) hP0 hP1
  have hX01 : star ψ₀ ⬝ᵥ qrmFullX 1 *ᵥ ψ₁ = -((R + ω + g : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      qrmFullX, kroneckerMap_apply, Matrix.one_apply, qrmBosonX_apply, ψ₀, ψ₁]; norm_num
  exact ⟨ψ₀, ψ₁, hH0, hH1, hP0, hP1, hprot.1, hprot.2.1, by
    rw [hX01, neg_ne_zero, Complex.ofReal_ne_zero]; linarith [Real.sqrt_nonneg (ω ^ 2 + g ^ 2)]⟩

/-! ## Section 5: Jaynes-Cummings Manifolds, Vacuum Rabi Splitting, and Koch Dispersive Shift -/

/-- One-excitation Jaynes-Cummings Hamiltonian $H^{(1)}$ (Eq. `eq:H1`). -/
def jcOneExcitation (ωr ω01 g01 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => ωr | 0, 1 | 1, 0 => g01 | _, _ => ω01

/-- General $n$-excitation Jaynes-Cummings Hamiltonian on $\{|g, n\rangle, |e, n - 1\rangle\}$
for $n \ge 1$. -/
noncomputable def jcManifold (ωr ωq g : ℝ) (n : ℕ) (_hn : 1 ≤ n) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => (n : ℝ) * ωr | 0, 1 | 1, 0 => g * Real.sqrt (n : ℝ)
    | _, _ => ((n - 1 : ℕ) : ℝ) * ωr + ωq

@[simp]
theorem jcManifold_apply (ωr ωq g : ℝ) (n : ℕ) (hn : 1 ≤ n) (i j : Fin 2) :
    jcManifold ωr ωq g n hn i j = match i.1, j.1 with
      | 0, 0 => (n : ℝ) * ωr | 0, 1 | 1, 0 => g * Real.sqrt (n : ℝ)
      | _, _ => ((n - 1 : ℕ) : ℝ) * ωr + ωq := by rfl

/-- At $n = 1$, `jcManifold` reduces to `jcOneExcitation`. -/
theorem jcManifold_one (ωr ω01 g01 : ℝ) :
    jcManifold ωr ω01 g01 1 (le_refl 1) = jcOneExcitation ωr ω01 g01 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jcOneExcitation]

/-- Truncated rotating-wave-approximation Jaynes-Cummings Hamiltonian on `Fin 2 × Fin (N + 1)`
with $|e\rangle = 0$ and $|g\rangle = 1$: bare energies $n\omega_r$ on $|g, n\rangle$ and
$n\omega_r + \omega_q$ on $|e, n\rangle$, and coupling $g\sqrt{n + 1}$ between
$|g, n + 1\rangle$ and $|e, n\rangle$. -/
noncomputable def jcHamiltonian (ωr ωq g : ℝ) (N : ℕ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℝ :=
  Matrix.of fun p₁ p₂ ↦
    if p₁ = p₂ then
      (p₁.2.1 : ℝ) * ωr + if p₁.1 = 0 then ωq else 0
    else if p₁.1 = 1 ∧ p₂.1 = 0 ∧ p₁.2.1 = p₂.2.1 + 1 then
      g * Real.sqrt ((p₂.2.1 : ℝ) + 1)
    else if p₁.1 = 0 ∧ p₂.1 = 1 ∧ p₂.2.1 = p₁.2.1 + 1 then
      g * Real.sqrt ((p₁.2.1 : ℝ) + 1)
    else 0

theorem jcHamiltonian_def (ωr ωq g : ℝ) (N : ℕ) :
    jcHamiltonian ωr ωq g N = Matrix.of fun p₁ p₂ ↦
      if p₁ = p₂ then
        (p₁.2.1 : ℝ) * ωr + if p₁.1 = 0 then ωq else 0
      else if p₁.1 = 1 ∧ p₂.1 = 0 ∧ p₁.2.1 = p₂.2.1 + 1 then
        g * Real.sqrt ((p₂.2.1 : ℝ) + 1)
      else if p₁.1 = 0 ∧ p₂.1 = 1 ∧ p₂.2.1 = p₁.2.1 + 1 then
        g * Real.sqrt ((p₁.2.1 : ℝ) + 1)
      else 0 := by rfl

@[simp]
theorem jcHamiltonian_apply (ωr ωq g : ℝ) (N : ℕ) (p₁ p₂ : Fin 2 × Fin (N + 1)) :
    jcHamiltonian ωr ωq g N p₁ p₂ =
      if p₁ = p₂ then
        (p₁.2.1 : ℝ) * ωr + if p₁.1 = 0 then ωq else 0
      else if p₁.1 = 1 ∧ p₂.1 = 0 ∧ p₁.2.1 = p₂.2.1 + 1 then
        g * Real.sqrt ((p₂.2.1 : ℝ) + 1)
      else if p₁.1 = 0 ∧ p₂.1 = 1 ∧ p₂.2.1 = p₁.2.1 + 1 then
        g * Real.sqrt ((p₁.2.1 : ℝ) + 1)
      else 0 := by rfl

/-- The truncated Jaynes-Cummings Hamiltonian is symmetric (Hermitian). -/
theorem isHermitian_jcHamiltonian (ωr ωq g : ℝ) (N : ℕ) :
    (jcHamiltonian ωr ωq g N).IsHermitian := by
  ext ⟨q₁, m⟩ ⟨q₂, k⟩
  simp only [conjTranspose_apply, star_trivial, jcHamiltonian_apply]
  fin_cases q₁ <;> fin_cases q₂
  · by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp
  · simp
  · by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Total excitation number $N_{\mathrm{exc}} = a^\dagger a + |e\rangle\langle e|$ on
`Fin 2 × Fin (N + 1)` ($|e\rangle = 0$, $|g\rangle = 1$). -/
def jcExcitationNumber {N : ℕ} (p : Fin 2 × Fin (N + 1)) : ℕ :=
  p.2.1 + if p.1 = 0 then 1 else 0

theorem jcExcitationNumber_def (N : ℕ) :
    (jcExcitationNumber : Fin 2 × Fin (N + 1) → ℕ) =
      fun p ↦ p.2.1 + if p.1 = 0 then 1 else 0 := by rfl

@[simp]
theorem jcExcitationNumber_apply {N : ℕ} (p : Fin 2 × Fin (N + 1)) :
    jcExcitationNumber p = p.2.1 + if p.1 = 0 then 1 else 0 := by rfl

/-- $|g, 0\rangle = (1, 0)$ is the unique basis state in `Fin 2 × Fin (N + 1)` with zero
excitations. -/
theorem jcExcitationNumber_eq_zero_iff (N : ℕ) (p : Fin 2 × Fin (N + 1)) :
    jcExcitationNumber p = 0 ↔ p = (1, 0) := by
  rcases p with ⟨q, m⟩
  fin_cases q
  · simp
  · simp [Prod.mk.injEq, Fin.val_eq_zero_iff]

/-- The Jaynes-Cummings Hamiltonian preserves total excitation number. -/
theorem jcHamiltonian_eq_zero_of_excitation_ne (ωr ωq g : ℝ) (N : ℕ)
    {p₁ p₂ : Fin 2 × Fin (N + 1)} (hne : jcExcitationNumber p₁ ≠ jcExcitationNumber p₂) :
    jcHamiltonian ωr ωq g N p₁ p₂ = 0 := by
  rcases p₁ with ⟨q₁, m⟩; rcases p₂ with ⟨q₂, k⟩
  by_cases h1 : (q₁, m) = (q₂, k)
  · exact absurd (congrArg jcExcitationNumber h1) hne
  · simp only [jcHamiltonian_apply, h1, ↓reduceIte]
    split_ifs with h2 h3
    · exfalso; apply hne
      simp [h2.1, h2.2.1, h2.2.2]
    · exfalso; apply hne
      simp [h3.1, h3.2.1, h3.2.2]
    · rfl

/-- **Jaynes-Cummings Ground Eigenstate.** The unique zero-excitation state $|g, 0\rangle$
(`Pi.single (1, 0) 1`) is an exact zero-energy eigenstate of `jcHamiltonian`. -/
theorem jc_ground_eigenstate (ωr ωq g : ℝ) (N : ℕ) :
    jcHamiltonian ωr ωq g N *ᵥ Pi.single (1, 0) 1 = 0 := by
  ext ⟨q, m⟩
  rw [mulVec_single_one, col_apply, Pi.zero_apply, jcHamiltonian_apply]
  fin_cases q
  · simp
  · by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]

/-- For $1 \le n \le N$, the $n$-excitation subspace $\{|g, n\rangle, |e, n - 1\rangle\}$ is
invariant under `jcHamiltonian`, and the restricted $2 \times 2$ block equals `jcManifold`. -/
theorem jcHamiltonian_manifold_block (ωr ωq g : ℝ) (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    let idx : Fin 2 → Fin 2 × Fin (N + 1) := fun i ↦
      if i = 0 then (1, ⟨n, Nat.lt_succ_of_le hnN⟩) else (0, ⟨n - 1, by omega⟩)
    (jcHamiltonian ωr ωq g N).submatrix idx idx = jcManifold ωr ωq g n hn ∧
      ∀ v : Fin 2 → ℝ,
        jcHamiltonian ωr ωq g N *ᵥ (v 0 • Pi.single (idx 0) 1 + v 1 • Pi.single (idx 1) 1) =
          (jcManifold ωr ωq g n hn *ᵥ v) 0 • Pi.single (idx 0) 1 +
            (jcManifold ωr ωq g n hn *ᵥ v) 1 • Pi.single (idx 1) 1 := by
  intro idx
  have hsub_nat : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsub_real : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub_nat
  have hsub : (jcHamiltonian ωr ωq g N).submatrix idx idx = jcManifold ωr ωq g n hn := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [idx, jcHamiltonian_apply, jcManifold_apply, hsub_nat, hsub_real]
  refine ⟨hsub, fun v ↦ ?_⟩
  ext p
  have hne : idx 0 ≠ idx 1 := by simp [idx]
  have hL : (jcHamiltonian ωr ωq g N *ᵥ
        (v 0 • Pi.single (idx 0) (1 : ℝ) + v 1 • Pi.single (idx 1) (1 : ℝ))) p =
      v 0 * jcHamiltonian ωr ωq g N p (idx 0) +
        v 1 * jcHamiltonian ωr ωq g N p (idx 1) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
    simp [smul_eq_mul, mul_comm]
  have hR : (((jcManifold ωr ωq g n hn *ᵥ v) 0 •
          (Pi.single (idx 0) (1 : ℝ) : Fin 2 × Fin (N + 1) → ℝ) +
        (jcManifold ωr ωq g n hn *ᵥ v) 1 •
          (Pi.single (idx 1) (1 : ℝ) : Fin 2 × Fin (N + 1) → ℝ)) p) =
      (jcManifold ωr ωq g n hn 0 0 * v 0 + jcManifold ωr ωq g n hn 0 1 * v 1) *
          (Pi.single (idx 0) (1 : ℝ) : Fin 2 × Fin (N + 1) → ℝ) p +
        (jcManifold ωr ωq g n hn 1 0 * v 0 + jcManifold ωr ωq g n hn 1 1 * v 1) *
          (Pi.single (idx 1) (1 : ℝ) : Fin 2 × Fin (N + 1) → ℝ) p := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  rw [hL, hR]
  by_cases hp0 : p = idx 0
  · subst hp0
    have h00 : jcHamiltonian ωr ωq g N (idx 0) (idx 0) = jcManifold ωr ωq g n hn 0 0 :=
      congrArg (fun M ↦ M 0 0) hsub
    have h01 : jcHamiltonian ωr ωq g N (idx 0) (idx 1) = jcManifold ωr ωq g n hn 0 1 :=
      congrArg (fun M ↦ M 0 1) hsub
    rw [h00, h01]
    simp [hne]
    ring
  · by_cases hp1 : p = idx 1
    · subst hp1
      have h10 : jcHamiltonian ωr ωq g N (idx 1) (idx 0) = jcManifold ωr ωq g n hn 1 0 :=
        congrArg (fun M ↦ M 1 0) hsub
      have h11 : jcHamiltonian ωr ωq g N (idx 1) (idx 1) = jcManifold ωr ωq g n hn 1 1 :=
        congrArg (fun M ↦ M 1 1) hsub
      rw [h10, h11]
      simp [hne.symm]
      ring
    · have hex0 : jcExcitationNumber (idx 0) = n := by simp [idx]
      have hex1 : jcExcitationNumber (idx 1) = n := by
        simp [idx, hsub_nat]
      have hexp : jcExcitationNumber p ≠ n := by
        intro heq
        rcases p with ⟨q, m⟩
        fin_cases q
        · simp at heq
          apply hp1
          refine Prod.ext rfl (Fin.ext ?_)
          simp [idx]
          omega
        · simp at heq
          apply hp0
          refine Prod.ext rfl (Fin.ext ?_)
          simp [idx, heq]
      rw [jcHamiltonian_eq_zero_of_excitation_ne ωr ωq g N (by rw [hex0]; exact hexp),
        jcHamiltonian_eq_zero_of_excitation_ne ωr ωq g N (by rw [hex1]; exact hexp),
        Pi.single_eq_of_ne hp0, Pi.single_eq_of_ne hp1]
      ring

/-- Two-excitation transmon-resonator Hamiltonian $H^{(2)}$ (Eq. `eq:H2`). -/
noncomputable def jcTwoExcitation (ωr ω01 ω12 g01 g12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 2 * ωr | 0, 1 | 1, 0 => Real.sqrt 2 * g01 | 1, 1 => ω01 + ωr
    | 1, 2 | 2, 1 => g12 | 2, 2 => ω01 + ω12 | _, _ => 0

/-- Upper exact eigenvalue $E_+$ of `jcOneExcitation`. -/
noncomputable def jcEigenvaluePlus (ωr ω01 g01 : ℝ) : ℝ :=
  (ωr + ω01) / 2 + Real.sqrt ((ω01 - ωr) ^ 2 + 4 * g01 ^ 2) / 2

/-- Lower exact eigenvalue $E_-$ of `jcOneExcitation`. -/
noncomputable def jcEigenvalueMinus (ωr ω01 g01 : ℝ) : ℝ :=
  (ωr + ω01) / 2 - Real.sqrt ((ω01 - ωr) ^ 2 + 4 * g01 ^ 2) / 2

/-- Exact eigenvalue characterization of `jcOneExcitation`. -/
theorem jcOneExcitation_eigenvalues_iff (ωr ω01 g01 z : ℝ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jcOneExcitation ωr ω01 g01).det = 0 ↔
      z = jcEigenvaluePlus ωr ω01 g01 ∨ z = jcEigenvalueMinus ωr ω01 g01 := by
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jcOneExcitation ωr ω01 g01).det =
      (z - jcEigenvaluePlus ωr ω01 g01) * (z - jcEigenvalueMinus ωr ω01 g01) := by
    simp only [det_fin_two, jcOneExcitation, jcEigenvaluePlus, jcEigenvalueMinus]; norm_num
    linear_combination (1 / 4 : ℝ) *
      Real.sq_sqrt (by positivity : 0 ≤ (ω01 - ωr) ^ 2 + 4 * g01 ^ 2)
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Vacuum Rabi Splitting.** At resonance $\omega_{01} = \omega_r$, $E_+ - E_- = 2|g_{01}|$. -/
theorem jc_vacuum_rabi_splitting (ωr g01 : ℝ) :
    jcEigenvaluePlus ωr ωr g01 - jcEigenvalueMinus ωr ωr g01 = 2 * |g01| := by
  have h4 : Real.sqrt ((ωr - ωr) ^ 2 + 4 * g01 ^ 2) = 2 * |g01| := by
    rw [show (ωr - ωr) ^ 2 + 4 * g01 ^ 2 = (2 * g01) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [jcEigenvaluePlus, jcEigenvalueMinus, h4]; ring

/-- **$n$-Excitation Resonant Dressed States and $\sqrt{n}$ Splitting.** Normalized eigenstates
$(|g, n\rangle \pm |e, n - 1\rangle)/\sqrt{2}$ for $n \ge 1$ with eigenvalues
$n\omega_r \pm g\sqrt{n}$. -/
theorem jc_resonant_eigenstates (ωr g : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    let vP : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let vM : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    vP ⬝ᵥ vP = 1 ∧ vM ⬝ᵥ vM = 1 ∧
      jcManifold ωr ωr g n hn *ᵥ vP = ((n : ℝ) * ωr + g * Real.sqrt (n : ℝ)) • vP ∧
      jcManifold ωr ωr g n hn *ᵥ vM = ((n : ℝ) * ωr - g * Real.sqrt (n : ℝ)) • vM ∧
      |((n : ℝ) * ωr + g * Real.sqrt (n : ℝ)) - ((n : ℝ) * ωr - g * Real.sqrt (n : ℝ))| =
        2 * |g| * Real.sqrt (n : ℝ) := by
  intro vP vM; have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  refine ⟨by simp [dotProduct, Fin.sum_univ_two, vP]; field_simp; linarith,
    by simp [dotProduct, Fin.sum_univ_two, vM]; field_simp; linarith,
    by ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, jcManifold_apply, vP, hsub] <;> ring,
    by ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, jcManifold_apply, vM, hsub] <;> ring,
    by rw [show ((n : ℝ) * ωr + g * Real.sqrt (n : ℝ)) - ((n : ℝ) * ωr - g * Real.sqrt (n : ℝ)) =
        (2 * g) * Real.sqrt (n : ℝ) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg _)]⟩

/-- Adiabatic resonator-like eigenvalue $E_{g,1}$ of `jcOneExcitation`. -/
noncomputable def jcResonatorBranch (ωr ω01 g01 : ℝ) : ℝ :=
  if 0 < ω01 - ωr then jcEigenvalueMinus ωr ω01 g01 else jcEigenvaluePlus ωr ω01 g01

/-- Adiabatic qubit-like eigenvalue $E_{e,0}$ of `jcOneExcitation`. -/
noncomputable def jcQubitBranch (ωr ω01 g01 : ℝ) : ℝ :=
  if 0 < ω01 - ωr then jcEigenvaluePlus ωr ω01 g01 else jcEigenvalueMinus ωr ω01 g01

/-- Quantitative dispersive expansion of $E_{g,1}$ and $E_{e,0}$ with $g_{01}^4/|\Delta_{01}|^3$
remainder bound. -/
theorem jcOneExcitation_dispersive_bound (ωr ω01 g01 : ℝ) (hΔ : ω01 - ωr ≠ 0) :
    (jcResonatorBranch ωr ω01 g01 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        jcOneExcitation ωr ω01 g01).det = 0 ∧
      (jcQubitBranch ωr ω01 g01 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        jcOneExcitation ωr ω01 g01).det = 0 ∧
      |jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / (ω01 - ωr))| ≤
        g01 ^ 4 / |ω01 - ωr| ^ 3 ∧
      |jcQubitBranch ωr ω01 g01 - (ω01 + g01 ^ 2 / (ω01 - ωr))| ≤
        g01 ^ 4 / |ω01 - ωr| ^ 3 := by
  set Δ := ω01 - ωr; set R := Real.sqrt (Δ ^ 2 + 4 * g01 ^ 2)
  have hRsq : R ^ 2 = Δ ^ 2 + 4 * g01 ^ 2 := Real.sq_sqrt (by positivity)
  have hAbsPos : 0 < |Δ| := abs_pos.mpr hΔ
  have hAbsLeR : |Δ| ≤ R := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hDenPos : 0 < |Δ| + R := by linarith
  have hRem : abs ((R - |Δ|) / 2 - g01 ^ 2 / |Δ|) ≤ g01 ^ 4 / |Δ| ^ 3 := by
    have hEq : (R - |Δ|) / 2 - g01 ^ 2 / |Δ| = -(4 * g01 ^ 4 / (|Δ| * (|Δ| + R) ^ 2)) := by
      have := hAbsPos.ne'; have := hDenPos.ne'
      rw [show R - |Δ| = 4 * g01 ^ 2 / (|Δ| + R) by
        field_simp; linear_combination hRsq - sq_abs Δ]
      field_simp; linear_combination -2 * g01 ^ 2 * (hRsq - sq_abs Δ)
    rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
    have hm : 4 * |Δ| ^ 2 ≤ (|Δ| + R) ^ 2 := by nlinarith
    have hden : 4 * |Δ| ^ 3 ≤ |Δ| * (|Δ| + R) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hm hAbsPos.le]
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * g01 ^ 4)
      (by positivity : 0 < 4 * |Δ| ^ 3) hden,
      show 4 * g01 ^ 4 / (4 * |Δ| ^ 3) = g01 ^ 4 / |Δ| ^ 3 by ring]
  have hB1 : |jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / Δ)| ≤ g01 ^ 4 / |Δ| ^ 3 := by
    by_cases h : 0 < Δ
    · rw [show jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / Δ) =
        -((R - |Δ|) / 2 - g01 ^ 2 / |Δ|) by
          simp only [jcResonatorBranch, jcEigenvalueMinus, Δ, h, ↓reduceIte, abs_of_pos h]; ring,
        abs_neg]; exact hRem
    · rw [show jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / Δ) =
        (R - |Δ|) / 2 - g01 ^ 2 / |Δ| by
          simp only [jcResonatorBranch, jcEigenvaluePlus, Δ, h, ↓reduceIte,
            abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hΔ)]; field_simp [hΔ]; ring]; exact hRem
  have hB2 : |jcQubitBranch ωr ω01 g01 - (ω01 + g01 ^ 2 / Δ)| ≤ g01 ^ 4 / |Δ| ^ 3 := by
    have hsum : jcResonatorBranch ωr ω01 g01 + jcQubitBranch ωr ω01 g01 = ωr + ω01 := by
      by_cases h : 0 < Δ <;>
        simp [jcResonatorBranch, jcQubitBranch, jcEigenvaluePlus, jcEigenvalueMinus, Δ, h]
    rw [show jcQubitBranch ωr ω01 g01 - (ω01 + g01 ^ 2 / Δ) =
      -(jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / Δ)) by linarith, abs_neg]; exact hB1
  exact ⟨by by_cases h : 0 < Δ <;>
      simp [jcOneExcitation_eigenvalues_iff, jcResonatorBranch, Δ, h],
    by by_cases h : 0 < Δ <;>
      simp [jcOneExcitation_eigenvalues_iff, jcQubitBranch, Δ, h], hB1, hB2⟩

/-- Cubic characteristic polynomial of `jcTwoExcitation` around $\omega_{01} + \omega_r$. -/
theorem det_jcTwoExcitation_sub (ωr ω01 ω12 g01 g12 δ : ℝ) :
    ((ω01 + ωr + δ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        jcTwoExcitation ωr ω01 ω12 g01 g12).det =
      ((ω01 - ωr) + δ) * δ * (-(ω12 - ωr) + δ) -
        g12 ^ 2 * ((ω01 - ωr) + δ) - 2 * g01 ^ 2 * (-(ω12 - ωr) + δ) := by
  simp only [det_fin_three, jcTwoExcitation]; norm_num
  linear_combination -(g01 ^ 2 * (ωr - ω12 + δ)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- **Dispersive Eigenvalue of $H^{(2)}$.** For $\Delta_{01}, \Delta_{12} \neq 0$ and
$2g_{01}^2 + g_{12}^2 \le M^2 / 16$ ($M = \min(|\Delta_{01}|, |\Delta_{12}|)$), `jcTwoExcitation`
has an eigenvalue $E_{e,1}$ within $7(2g_{01}^2 + g_{12}^2)^2 / M^3$ of the 2nd-order value. -/
theorem jcTwoExcitation_dispersive_eigenvalue (ωr ω01 ω12 g01 g12 : ℝ)
    (hΔ01 : ω01 - ωr ≠ 0) (hΔ12 : ω12 - ωr ≠ 0)
    (hdisp : 2 * g01 ^ 2 + g12 ^ 2 ≤ (min |ω01 - ωr| |ω12 - ωr|) ^ 2 / 16) :
    ∃ (E : ℝ) (v : Fin 3 → ℝ), v ≠ 0 ∧
      jcTwoExcitation ωr ω01 ω12 g01 g12 *ᵥ v = E • v ∧
      |E - (ω01 + ωr + 2 * g01 ^ 2 / (ω01 - ωr) - g12 ^ 2 / (ω12 - ωr))| ≤
        7 * (2 * g01 ^ 2 + g12 ^ 2) ^ 2 / (min |ω01 - ωr| |ω12 - ωr|) ^ 3 := by
  set Δ01 := ω01 - ωr; set Δ12 := ω12 - ωr; set M := min |Δ01| |Δ12|
  set G2 := 2 * g01 ^ 2 + g12 ^ 2; set u := G2 / M
  set δ0 := 2 * g01 ^ 2 / Δ01 - g12 ^ 2 / Δ12; set r := 7 * u ^ 2 / M
  have hMpos : 0 < M := lt_min (abs_pos.mpr hΔ01) (abs_pos.mpr hΔ12)
  have hM1 : M ≤ |Δ01| := min_le_left _ _; have hM2 : M ≤ |Δ12| := min_le_right _ _
  have hu_nn : 0 ≤ u := by positivity
  have hrnn : 0 ≤ r := by positivity
  have hu_le : u ≤ M / 16 := by rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith [hdisp]
  have hG2u : G2 = u * M := by simp only [u]; field_simp [hMpos.ne']
  have hδ0 : |δ0| ≤ u := by
    have ht := abs_sub (2 * g01 ^ 2 / Δ01) (g12 ^ 2 / Δ12)
    rw [abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * g01 ^ 2),
      abs_of_nonneg (sq_nonneg g12)] at ht
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * g01 ^ 2) hMpos hM1,
      div_le_div_of_nonneg_left (sq_nonneg g12) hMpos hM2,
      show 2 * g01 ^ 2 / M + g12 ^ 2 / M = u by simp only [u, G2]; ring]
  have hr_le : r ≤ u / 2 := by rw [div_le_div_iff₀ hMpos (by norm_num)]; nlinarith
  let Q : ℝ → ℝ := fun δ ↦ -(((Δ01 + δ) * δ * (-Δ12 + δ) - g12 ^ 2 * (Δ01 + δ) -
    2 * g01 ^ 2 * (-Δ12 + δ)) / (Δ01 * Δ12))
  have herr (δ : ℝ) (hδ : δ ∈ Set.Icc (δ0 - r) (δ0 + r)) : |Q δ - (δ - δ0)| ≤ r := by
    have hδ0' := abs_le.mp hδ0
    have hδa : |δ| ≤ 3 * u / 2 :=
      abs_le.mpr ⟨by linarith [hδ.1, hδ0'.1, hr_le], by linarith [hδ.2, hδ0'.2, hr_le]⟩
    have hδ2 : δ ^ 2 ≤ 9 * u ^ 2 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
    have h1 : |(G2 * δ - δ ^ 3) / (Δ01 * Δ12)| ≤ (57 / 32) * (u ^ 2 / M) := by
      have hnum : |G2 * δ - δ ^ 3| ≤ (57 / 32) * u ^ 2 * M := by
        have h3 : |δ| ^ 3 ≤ 9 / 32 * u ^ 2 * M := by
          have := mul_le_mul (by linarith : |δ| ≤ M / 8) hδ2 (sq_nonneg δ) (by positivity)
          linarith [show |δ| * δ ^ 2 = |δ| ^ 3 by rw [← sq_abs]; ring]
        have hG : G2 * |δ| ≤ 3 / 2 * u ^ 2 * M := by
          rw [hG2u]; linarith [mul_le_mul_of_nonneg_left hδa (by positivity : 0 ≤ u * M)]
        have ht := abs_sub (G2 * δ) (δ ^ 3)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ G2), abs_pow] at ht; linarith
      have hden : M ^ 2 ≤ |Δ01 * Δ12| := by
        rw [abs_mul, sq]; exact mul_le_mul hM1 hM2 hMpos.le (abs_nonneg _)
      rw [abs_div]; refine (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
      field_simp [hMpos.ne']
    have h2 : |δ ^ 2 / Δ01 - δ ^ 2 / Δ12| ≤ 9 / 2 * (u ^ 2 / M) := by
      have ht := abs_sub (δ ^ 2 / Δ01) (δ ^ 2 / Δ12)
      rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg δ)] at ht
      linarith [div_le_div_of_nonneg_left (sq_nonneg δ) hMpos hM1,
        div_le_div_of_nonneg_left (sq_nonneg δ) hMpos hM2,
        div_le_div_of_nonneg_right hδ2 hMpos.le,
        show 2 * (9 * u ^ 2 / 4 / M) = 9 / 2 * (u ^ 2 / M) by ring]
    rw [show Q δ - (δ - δ0) = (G2 * δ - δ ^ 3) / (Δ01 * Δ12) + (δ ^ 2 / Δ01 - δ ^ 2 / Δ12) by
      simp only [Q, δ0, G2]; field_simp; ring]
    have := abs_add_le ((G2 * δ - δ ^ 3) / (Δ01 * Δ12)) (δ ^ 2 / Δ01 - δ ^ 2 / Δ12)
    have hnn : 0 ≤ u ^ 2 / M := by positivity
    linarith [show r = 7 * (u ^ 2 / M) by ring]
  obtain ⟨δ, hδm, hδr⟩ := intermediate_value_Icc (by linarith : δ0 - r ≤ δ0 + r)
    (by fun_prop : Continuous Q).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q (δ0 - r)) (Q (δ0 + r)) from
      ⟨by linarith [(abs_le.mp (herr (δ0 - r) (Set.left_mem_Icc.mpr (by linarith)))).2],
       by linarith [(abs_le.mp (herr (δ0 + r) (Set.right_mem_Icc.mpr (by linarith)))).1]⟩)
  have hdet0 : ((ω01 + ωr + δ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      jcTwoExcitation ωr ω01 ω12 g01 g12).det = 0 := by
    rw [det_jcTwoExcitation_sub]; simp only [Q, neg_eq_zero, div_eq_zero_iff] at hδr
    exact hδr.resolve_right (mul_ne_zero hΔ01 hΔ12)
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨ω01 + ωr + δ, v, hvne, ?_, ?_⟩
  · rw [sub_mulVec, smul_mulVec, one_mulVec] at hv0; exact (sub_eq_zero.mp hv0).symm
  · have hr_eq : r = 7 * G2 ^ 2 / M ^ 3 := by simp only [r, u]; ring
    simpa [hr_eq, show ω01 + ωr + δ - (ω01 + ωr + 2 * g01 ^ 2 / Δ01 - g12 ^ 2 / Δ12) = δ - δ0 by
      simp only [δ0]; ring] using abs_le.mpr ⟨by linarith [hδm.1], by linarith [hδm.2]⟩

/-- The Koch dispersive shift $\chi = g_{01}^2 / \Delta_{01} - g_{12}^2 / (2\Delta_{12})$. -/
noncomputable def kochDispersiveShift (Δ01 Δ12 g01 g12 : ℝ) : ℝ :=
  g01 ^ 2 / Δ01 - g12 ^ 2 / (2 * Δ12)

/-- **Quantitative Koch Dispersive Shift Bound.** With $E_{g,0} = 0$, the exact shift
$2\chi = (E_{e,1} - E_{e,0}) - E_{g,1}$ agrees with `2 * kochDispersiveShift` up to $O(g^4)$. -/
theorem koch_dispersive_shift_bound (ωr ω01 ω12 g01 g12 : ℝ)
    (hΔ01 : ω01 - ωr ≠ 0) (hΔ12 : ω12 - ωr ≠ 0)
    (hdisp : 2 * g01 ^ 2 + g12 ^ 2 ≤ (min |ω01 - ωr| |ω12 - ωr|) ^ 2 / 16) :
    ∃ (E_e1 : ℝ) (v : Fin 3 → ℝ), v ≠ 0 ∧
      jcTwoExcitation ωr ω01 ω12 g01 g12 *ᵥ v = E_e1 • v ∧
      |((E_e1 - jcQubitBranch ωr ω01 g01) - jcResonatorBranch ωr ω01 g01) -
          2 * kochDispersiveShift (ω01 - ωr) (ω12 - ωr) g01 g12| ≤
        2 * g01 ^ 4 / |ω01 - ωr| ^ 3 +
          7 * (2 * g01 ^ 2 + g12 ^ 2) ^ 2 / (min |ω01 - ωr| |ω12 - ωr|) ^ 3 := by
  obtain ⟨_, _, hB1, hB2⟩ := jcOneExcitation_dispersive_bound ωr ω01 g01 hΔ01
  obtain ⟨E, v, hvne, heig, hB3⟩ :=
    jcTwoExcitation_dispersive_eigenvalue ωr ω01 ω12 g01 g12 hΔ01 hΔ12 hdisp
  set a := E - (ω01 + ωr + 2 * g01 ^ 2 / (ω01 - ωr) - g12 ^ 2 / (ω12 - ωr))
  set b := jcQubitBranch ωr ω01 g01 - (ω01 + g01 ^ 2 / (ω01 - ωr))
  set c := jcResonatorBranch ωr ω01 g01 - (ωr - g01 ^ 2 / (ω01 - ωr))
  refine ⟨E, v, hvne, heig, ?_⟩
  rw [show ((E - jcQubitBranch ωr ω01 g01) - jcResonatorBranch ωr ω01 g01) -
      2 * kochDispersiveShift (ω01 - ωr) (ω12 - ωr) g01 g12 = a - b - c by
    simp only [a, b, c, kochDispersiveShift]; field_simp [hΔ01, hΔ12]; ring]
  linarith [abs_sub (a - b) c, abs_sub a b,
    show 2 * g01 ^ 4 / |ω01 - ωr| ^ 3 =
      g01 ^ 4 / |ω01 - ωr| ^ 3 + g01 ^ 4 / |ω01 - ωr| ^ 3 by ring]

/-- **Asymptotic Koch Dispersive Shift Formula ($O(g^4)$).** Under $(g_{01}, g_{12}) \mapsto
(t g_{01}, t g_{12})$ as $t \to 0$, an exact eigenvalue branch $E_{e,1}(t)$ of $H^{(2)}(t)$
satisfies $(E_{e,1}(t) - E_{e,0}(t)) - E_{g,1}(t) = 2\chi(t) + O(t^4)$. -/
theorem koch_dispersive_shift_isBigO (ωr ω01 ω12 g01 g12 : ℝ)
    (hΔ01 : ω01 - ωr ≠ 0) (hΔ12 : ω12 - ωr ≠ 0) :
    ∃ E_e1 : ℝ → ℝ,
      (∀ᶠ t in nhds (0 : ℝ), ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        jcTwoExcitation ωr ω01 ω12 (t * g01) (t * g12) *ᵥ v = E_e1 t • v) ∧
      (fun t : ℝ ↦
        ((E_e1 t - jcQubitBranch ωr ω01 (t * g01)) - jcResonatorBranch ωr ω01 (t * g01)) -
          2 * kochDispersiveShift (ω01 - ωr) (ω12 - ωr) (t * g01) (t * g12))
        =O[nhds (0 : ℝ)] (fun t : ℝ ↦ t ^ 4) := by
  classical
  set M := min |ω01 - ωr| |ω12 - ωr|
  have hMpos : 0 < M := lt_min (abs_pos.mpr hΔ01) (abs_pos.mpr hΔ12)
  let cond : ℝ → Prop := fun t ↦ 2 * (t * g01) ^ 2 + (t * g12) ^ 2 ≤ M ^ 2 / 16
  let hK (t : ℝ) (ht : cond t) :=
    koch_dispersive_shift_bound ωr ω01 ω12 (t * g01) (t * g12) hΔ01 hΔ12 ht
  let E_e1 : ℝ → ℝ := fun t ↦ if h : cond t then (hK t h).choose else 0
  have hev : ∀ᶠ t in nhds (0 : ℝ), cond t :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (t * g01) ^ 2 + (t * g12) ^ 2).tendsto 0
      |>.eventually (Iio_mem_nhds (by simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]; positivity))).mono fun _ ↦ le_of_lt
  refine ⟨E_e1, hev.mono fun t ht ↦ ?_, Asymptotics.IsBigO.of_bound
    (2 * g01 ^ 4 / |ω01 - ωr| ^ 3 + 7 * (2 * g01 ^ 2 + g12 ^ 2) ^ 2 / M ^ 3)
    (hev.mono fun t ht ↦ ?_)⟩
  · rcases (hK t ht).choose_spec with ⟨v, hvne, heig, _⟩
    exact ⟨v, hvne, by simpa [E_e1, ht] using heig⟩
  · rcases (hK t ht).choose_spec with ⟨_, _, _, hbd⟩
    simp only [E_e1, ht, ↓reduceDIte, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    linarith [show 2 * (t * g01) ^ 4 / |ω01 - ωr| ^ 3 +
      7 * (2 * (t * g01) ^ 2 + (t * g12) ^ 2) ^ 2 / M ^ 3 =
      (2 * g01 ^ 4 / |ω01 - ωr| ^ 3 + 7 * (2 * g01 ^ 2 + g12 ^ 2) ^ 2 / M ^ 3) * t ^ 4 by ring]

end Papers.arxiv_2601_04407
