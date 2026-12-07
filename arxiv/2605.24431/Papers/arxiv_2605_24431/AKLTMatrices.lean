module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "AKLT State is Indeed the Observation Process of a causal Hidden quantum Markov Model",
   arXiv:2605.24431 (v2), https://arxiv.org/abs/2605.24431. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# AKLT Kraus Matrices and Transfer Channel Spectral Theory

This module formalizes the local operator foundations of Section 2 of
Abdessatar Souissi and Amenallah Andolsi, *"AKLT State is Indeed the Observation Process of a
causal Hidden quantum Markov Model"* (`arXiv:2605.24431v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2605_24431.spinOneX`, `Papers.arxiv_2605_24431.spinOneY`,
  `Papers.arxiv_2605_24431.spinOneZ`: the physical spin-1 `𝔰𝔲(2)` generators on
  `Matrix (Fin 3) (Fin 3) ℂ` in the `{|+⟩, |0⟩, |-⟩}` basis.
- `Papers.arxiv_2605_24431.pauliX`, `Papers.arxiv_2605_24431.pauliY`,
  `Papers.arxiv_2605_24431.pauliZ`, `Papers.arxiv_2605_24431.pauliPlus`,
  `Papers.arxiv_2605_24431.pauliMinus`: spin-`1/2` Pauli matrices and ladder operators on
  `Matrix (Fin 2) (Fin 2) ℂ` built from `TauCeti.pauli`.
- `Papers.arxiv_2605_24431.akltA`: the AKLT virtual-to-physical Kraus matrices
  `A_+ = √(2/3) σ^+`, `A_0 = √(1/3) σ^z`, `A_- = -√(2/3) σ^-` (Eq. (1)).
- `Papers.arxiv_2605_24431.akltChannel`: the AKLT transfer channel
  `Φ(Z) = ∑ k, A_k Z A_kᴴ` (Eq. (3)).
- `Papers.arxiv_2605_24431.akltLimitChannel`: the limiting depolarizing channel
  `Φ_∞(M) = (Tr(M) / 2) • 1` (Eq. (4)).

## Main results

- `Papers.arxiv_2605_24431.sum_akltA_mul_conjTranspose` and
  `Papers.arxiv_2605_24431.sum_akltA_conjTranspose_mul`: the AKLT gauge relations
  `∑ k, A_k A_kᴴ = 1` and `∑ k, A_kᴴ A_k = 1`.
- `Papers.arxiv_2605_24431.akltChannel_eq_dual_sum`,
  `Papers.arxiv_2605_24431.adjointMap_akltChannel`, and
  `Papers.arxiv_2605_24431.isQuantumChannel_akltChannel`: Hilbert–Schmidt self-duality and
  bistochastic quantum-channel properties of `akltChannel`.
- `Papers.arxiv_2605_24431.akltChannel_pauliX`, `Papers.arxiv_2605_24431.akltChannel_pauliY`,
  `Papers.arxiv_2605_24431.akltChannel_pauliZ`,
  `Papers.arxiv_2605_24431.akltChannel_iterate_eq`,
  `Papers.arxiv_2605_24431.norm_akltChannel_iterate_sub_akltLimitChannel`, and
  `Papers.arxiv_2605_24431.tendsto_akltChannel_iterate`: Lemma 2.1 and
  exponential operator-norm convergence at rate `1/3` (Eq. (4)).
-/

public section

noncomputable section

open Matrix Complex Filter
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_24431

/-! ### Physical Spin-1 `𝔰𝔲(2)` Generators -/

/-- Spin-1 generator `S^x` on `ℂ³` in the `{|+⟩, |0⟩, |-⟩}` basis (`0 ↦ |+⟩`, `1 ↦ |0⟩`,
`2 ↦ |-⟩`). -/
def spinOneX : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![0, 1, 0; 1, 0, 1; 0, 1, 0]

/-- Definitional expansion of `spinOneX`. -/
theorem spinOneX_def :
    spinOneX = ((Real.sqrt 2 : ℂ)⁻¹) • !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by rfl

/-- Spin-1 generator `S^y` on `ℂ³` in the `{|+⟩, |0⟩, |-⟩}` basis. -/
def spinOneY : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![0, -I, 0; I, 0, -I; 0, I, 0]

/-- Definitional expansion of `spinOneY`. -/
theorem spinOneY_def :
    spinOneY = ((Real.sqrt 2 : ℂ)⁻¹) • !![0, -I, 0; I, 0, -I; 0, I, 0] := by rfl

/-- Spin-1 generator `S^z` on `ℂ³` in the `{|+⟩, |0⟩, |-⟩}` basis. -/
def spinOneZ : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, -1]

/-- Definitional expansion of `spinOneZ`. -/
theorem spinOneZ_def :
    spinOneZ = !![(1 : ℂ), 0, 0; 0, 0, 0; 0, 0, -1] := by rfl

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2)
  field_simp [hne]
  exact hsq.symm

/-- Commutation relation `[S^x, S^y] = i S^z` for the spin-1 representation. -/
theorem spinOneX_mul_sub_mul_spinOneY :
    spinOneX * spinOneY - spinOneY * spinOneX = I • spinOneZ := by
  rw [spinOneX_def, spinOneY_def, spinOneZ_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, ← smul_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Commutation relation `[S^y, S^z] = i S^x` for the spin-1 representation. -/
theorem spinOneY_mul_sub_mul_spinOneZ :
    spinOneY * spinOneZ - spinOneZ * spinOneY = I • spinOneX := by
  rw [spinOneX_def, spinOneY_def, spinOneZ_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    smul_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Commutation relation `[S^z, S^x] = i S^y` for the spin-1 representation. -/
theorem spinOneZ_mul_sub_mul_spinOneX :
    spinOneZ * spinOneX - spinOneX * spinOneZ = I • spinOneY := by
  rw [spinOneX_def, spinOneY_def, spinOneZ_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    smul_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Spin-`1/2` Pauli Matrices and Ladder Operators -/

/-- The Pauli matrix `σ^x` on the virtual qubit space `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Definitional expansion of `pauliX`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl

/-- Explicit `2 × 2` form of `pauliX`. -/
theorem pauliX_eq : pauliX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX_def, TauCeti.pauli_apply]

@[simp] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by simp [pauliX_eq]
@[simp] theorem pauliX_zero_one : pauliX 0 1 = 1 := by simp [pauliX_eq]
@[simp] theorem pauliX_one_zero : pauliX 1 0 = 1 := by simp [pauliX_eq]
@[simp] theorem pauliX_one_one : pauliX 1 1 = 0 := by simp [pauliX_eq]

@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX :=
  (TauCeti.isHermitian_pauli ![1, 0, 0]).eq

@[simp] theorem trace_pauliX : pauliX.trace = 0 :=
  TauCeti.trace_pauli ![1, 0, 0]

/-- The Pauli matrix `σ^y` on the virtual qubit space `ℂ²`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Definitional expansion of `pauliY`. -/
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl

/-- Explicit `2 × 2` form of `pauliY`. -/
theorem pauliY_eq : pauliY = !![(0 : ℂ), -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY_def, TauCeti.pauli_apply]

@[simp] theorem pauliY_zero_zero : pauliY 0 0 = 0 := by simp [pauliY_eq]
@[simp] theorem pauliY_zero_one : pauliY 0 1 = -I := by simp [pauliY_eq]
@[simp] theorem pauliY_one_zero : pauliY 1 0 = I := by simp [pauliY_eq]
@[simp] theorem pauliY_one_one : pauliY 1 1 = 0 := by simp [pauliY_eq]

@[simp] theorem pauliY_conjTranspose : pauliYᴴ = pauliY :=
  (TauCeti.isHermitian_pauli ![0, 1, 0]).eq

@[simp] theorem trace_pauliY : pauliY.trace = 0 :=
  TauCeti.trace_pauli ![0, 1, 0]

/-- The Pauli matrix `σ^z = |↑⟩⟨↑| - |↓⟩⟨↓|` on the virtual qubit space `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Definitional expansion of `pauliZ`. -/
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Explicit `2 × 2` form of `pauliZ`. -/
theorem pauliZ_eq : pauliZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ_def, TauCeti.pauli_apply]

@[simp] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ_eq]
@[simp] theorem pauliZ_zero_one : pauliZ 0 1 = 0 := by simp [pauliZ_eq]
@[simp] theorem pauliZ_one_zero : pauliZ 1 0 = 0 := by simp [pauliZ_eq]
@[simp] theorem pauliZ_one_one : pauliZ 1 1 = -1 := by simp [pauliZ_eq]

@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ :=
  (TauCeti.isHermitian_pauli ![0, 0, 1]).eq

@[simp] theorem trace_pauliZ : pauliZ.trace = 0 :=
  TauCeti.trace_pauli ![0, 0, 1]

/-- Raising operator `σ^+ = (σ^x + i σ^y) / 2 = |↑⟩⟨↓|` on `ℂ²`. -/
def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • (pauliX + I • pauliY)

/-- Definitional expansion of `pauliPlus`. -/
theorem pauliPlus_def : pauliPlus = ((1 / 2 : ℂ)) • (pauliX + I • pauliY) := by rfl

/-- Explicit `2 × 2` form of `pauliPlus`. -/
theorem pauliPlus_eq : pauliPlus = !![(0 : ℂ), 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus_def]; norm_num

/-- Identification of `pauliPlus` with the matrix unit `|↑⟩⟨↓| = Matrix.single 0 1 1`. -/
theorem pauliPlus_eq_single : pauliPlus = Matrix.single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus_eq]

@[simp] theorem pauliPlus_zero_zero : pauliPlus 0 0 = 0 := by simp [pauliPlus_eq]
@[simp] theorem pauliPlus_zero_one : pauliPlus 0 1 = 1 := by simp [pauliPlus_eq]
@[simp] theorem pauliPlus_one_zero : pauliPlus 1 0 = 0 := by simp [pauliPlus_eq]
@[simp] theorem pauliPlus_one_one : pauliPlus 1 1 = 0 := by simp [pauliPlus_eq]

/-- Lowering operator `σ^- = (σ^x - i σ^y) / 2 = |↓⟩⟨↑|` on `ℂ²`. -/
def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • (pauliX - I • pauliY)

/-- Definitional expansion of `pauliMinus`. -/
theorem pauliMinus_def : pauliMinus = ((1 / 2 : ℂ)) • (pauliX - I • pauliY) := by rfl

/-- Explicit `2 × 2` form of `pauliMinus`. -/
theorem pauliMinus_eq : pauliMinus = !![(0 : ℂ), 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMinus_def]; norm_num

/-- Identification of `pauliMinus` with the matrix unit `|↓⟩⟨↑| = Matrix.single 1 0 1`. -/
theorem pauliMinus_eq_single : pauliMinus = Matrix.single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMinus_eq]

@[simp] theorem pauliMinus_zero_zero : pauliMinus 0 0 = 0 := by simp [pauliMinus_eq]
@[simp] theorem pauliMinus_zero_one : pauliMinus 0 1 = 0 := by simp [pauliMinus_eq]
@[simp] theorem pauliMinus_one_zero : pauliMinus 1 0 = 1 := by simp [pauliMinus_eq]
@[simp] theorem pauliMinus_one_one : pauliMinus 1 1 = 0 := by simp [pauliMinus_eq]

@[simp] theorem pauliPlus_conjTranspose : pauliPlusᴴ = pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem pauliMinus_conjTranspose : pauliMinusᴴ = pauliPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem trace_pauliPlus : pauliPlus.trace = 0 := by
  simp [trace_fin_two]

@[simp] theorem trace_pauliMinus : pauliMinus.trace = 0 := by
  simp [trace_fin_two]

/-! ### AKLT Kraus Matrices and Gauge Relations -/

/-- The three AKLT Kraus matrices `A_+ = √(2/3) σ^+`, `A_0 = √(1/3) σ^z`, `A_- = -√(2/3) σ^-`,
indexed by `Fin 3` (`0 ↦ |+⟩`, `1 ↦ |0⟩`, `2 ↦ |-⟩`). -/
def akltA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(Real.sqrt (2 / 3) : ℂ) • pauliPlus,
    (Real.sqrt (1 / 3) : ℂ) • pauliZ,
    -((Real.sqrt (2 / 3) : ℂ) • pauliMinus)]

/-- Definitional expansion of `akltA`. -/
theorem akltA_def :
    akltA = ![(Real.sqrt (2 / 3) : ℂ) • pauliPlus,
      (Real.sqrt (1 / 3) : ℂ) • pauliZ,
      -((Real.sqrt (2 / 3) : ℂ) • pauliMinus)] := by rfl

theorem akltA_zero : akltA 0 = (Real.sqrt (2 / 3) : ℂ) • pauliPlus := by rfl

theorem akltA_one : akltA 1 = (Real.sqrt (1 / 3) : ℂ) • pauliZ := by rfl

theorem akltA_two : akltA 2 = -((Real.sqrt (2 / 3) : ℂ) • pauliMinus) := by rfl

/-- Explicit `2 × 2` form of `A_+ = akltA 0`. -/
theorem akltA_zero_eq : akltA 0 = !![(0 : ℂ), (Real.sqrt (2 / 3) : ℂ); 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [akltA_zero]

/-- Explicit `2 × 2` form of `A_0 = akltA 1`. -/
theorem akltA_one_eq :
    akltA 1 = !![(Real.sqrt (1 / 3) : ℂ), 0; 0, -(Real.sqrt (1 / 3) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [akltA_one]

/-- Explicit `2 × 2` form of `A_- = akltA 2`. -/
theorem akltA_two_eq : akltA 2 = !![(0 : ℂ), 0; -(Real.sqrt (2 / 3) : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [akltA_two]

/-- Every entry of each AKLT matrix has vanishing imaginary part. -/
@[simp]
theorem akltA_im (k : Fin 3) (i j : Fin 2) : (akltA k i j).im = 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [akltA_zero, akltA_one, akltA_two]

/-- Every entry of each AKLT matrix is real. -/
theorem akltA_real (k : Fin 3) (i j : Fin 2) : ((akltA k i j).re : ℂ) = akltA k i j := by
  apply Complex.ext <;> simp

/-- Complex conjugation fixes every entry of `akltA k`. -/
@[simp]
theorem star_akltA_apply (k : Fin 3) (i j : Fin 2) : star (akltA k i j) = akltA k i j := by
  rw [← akltA_real k i j]
  simp

/-- Because `akltA k` has real entries, its conjugate transpose equals its transpose. -/
theorem akltA_conjTranspose_eq_transpose (k : Fin 3) : (akltA k)ᴴ = (akltA k)ᵀ := by
  ext i j
  simp [conjTranspose_apply, transpose_apply]

/-- Adjoint identity `A_+ᴴ = -A_-`. -/
theorem akltA_conjTranspose_zero : (akltA 0)ᴴ = -akltA 2 := by
  simp [akltA_zero, akltA_two, conjTranspose_smul]

/-- Adjoint identity `A_0ᴴ = A_0`. -/
theorem akltA_conjTranspose_one : (akltA 1)ᴴ = akltA 1 := by
  simp [akltA_one, conjTranspose_smul]

/-- Adjoint identity `A_-ᴴ = -A_+`. -/
theorem akltA_conjTranspose_two : (akltA 2)ᴴ = -akltA 0 := by
  simp [akltA_zero, akltA_two, conjTranspose_smul]

/-- Each AKLT Kraus matrix is traceless. -/
@[simp]
theorem trace_akltA (k : Fin 3) : (akltA k).trace = 0 := by
  fin_cases k <;> simp [akltA_zero, akltA_one, akltA_two]

private lemma csqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)

private lemma csqrt_three_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)

private lemma csqrt_three_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 3)

private lemma csqrt_two_div_three_mul_self :
    (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) =
      (2 / 3 : ℂ) := by
  field_simp [csqrt_three_ne_zero]
  rw [csqrt_two_sq, csqrt_three_sq]
  ring

private lemma sqrt_one_third_sq_eq :
    (Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ) = (1 / 3 : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- First AKLT gauge (unitality) relation `∑ k, A_k A_kᴴ = 1`. -/
@[simp]
theorem sum_akltA_mul_conjTranspose : ∑ k : Fin 3, akltA k * (akltA k)ᴴ = 1 := by
  rw [Fin.sum_univ_three, akltA_conjTranspose_zero, akltA_conjTranspose_one,
    akltA_conjTranspose_two, akltA_zero, akltA_one, akltA_two]
  simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sqrt_one_third_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, csqrt_two_div_three_mul_self] <;> norm_num

/-- Second AKLT gauge (isometry / trace-preservation) relation `∑ k, A_kᴴ A_k = 1`. -/
@[simp]
theorem sum_akltA_conjTranspose_mul : ∑ k : Fin 3, (akltA k)ᴴ * akltA k = 1 := by
  rw [Fin.sum_univ_three, akltA_conjTranspose_zero, akltA_conjTranspose_one,
    akltA_conjTranspose_two, akltA_zero, akltA_one, akltA_two]
  simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sqrt_one_third_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, csqrt_two_div_three_mul_self] <;> norm_num

/-! ### AKLT Transfer Channel and Bistochasticity -/

/-- The AKLT transfer channel `Φ(Z) = ∑ k, A_k Z A_kᴴ` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def akltChannel : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel akltA

/-- Definitional expansion of `akltChannel`. -/
theorem akltChannel_def : akltChannel = Matrix.krausChannel akltA := by rfl

/-- Agreement of `akltChannel` with `Matrix.krausChannel akltA`. -/
theorem akltChannel_eq_krausChannel : akltChannel = Matrix.krausChannel akltA := by rfl

/-- Kraus operator-sum evaluation of `akltChannel`. -/
theorem akltChannel_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel Z = ∑ k : Fin 3, akltA k * Z * (akltA k)ᴴ := by
  rw [akltChannel_def, Matrix.krausChannel_apply]

/-- Explicit `2 × 2` entry formula for `akltChannel Z`. -/
theorem akltChannel_eq_of (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel Z =
      !![(1 / 3 : ℂ) * Z 0 0 + (2 / 3 : ℂ) * Z 1 1, -(1 / 3 : ℂ) * Z 0 1;
         -(1 / 3 : ℂ) * Z 1 0, (2 / 3 : ℂ) * Z 0 0 + (1 / 3 : ℂ) * Z 1 1] := by
  rw [akltChannel_apply, Fin.sum_univ_three, akltA_conjTranspose_zero, akltA_conjTranspose_one,
    akltA_conjTranspose_two, akltA_zero, akltA_one, akltA_two]
  simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sqrt_one_third_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; rw [csqrt_two_sq, inv_pow, csqrt_three_sq]; ring
  · ring_nf; rw [csqrt_two_sq, inv_pow, csqrt_three_sq]; ring

/-- Dual Kraus sum representation `akltChannel Z = ∑ k, A_kᴴ Z A_k`. -/
theorem akltChannel_eq_dual_sum (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel Z = ∑ k : Fin 3, (akltA k)ᴴ * Z * akltA k := by
  rw [akltChannel_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    akltA_conjTranspose_zero, akltA_conjTranspose_one, akltA_conjTranspose_two]
  have h0 : akltA 0 * Z * -akltA 2 = -akltA 0 * Z * akltA 2 := by simp
  have h2 : akltA 2 * Z * -akltA 0 = -akltA 2 * Z * akltA 0 := by simp
  rw [h0, h2]
  abel

/-- Hilbert–Schmidt self-duality of `akltChannel`: `Matrix.adjointMap akltChannel = akltChannel`. -/
theorem adjointMap_akltChannel : Matrix.adjointMap akltChannel = akltChannel := by
  ext Z i j
  have htr : (Z * akltChannel (Matrix.single j i 1)).trace =
      (akltChannel Z * Matrix.single j i 1).trace := by
    rw [akltChannel_apply, akltChannel_eq_dual_sum Z, Matrix.mul_sum, Matrix.sum_mul,
      trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc (Z * (akltA k * Matrix.single j i 1 * (akltA k)ᴴ)).trace
        = ((Z * (akltA k * Matrix.single j i 1)) * (akltA k)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((akltA k)ᴴ * Z * (akltA k * Matrix.single j i 1)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (((akltA k)ᴴ * Z * akltA k) * Matrix.single j i 1).trace := by
          simp only [Matrix.mul_assoc]
  rw [Matrix.adjointMap_apply, htr]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]

/-- Unitality of `akltChannel`: `Φ(1) = 1`. -/
@[simp]
theorem akltChannel_one : akltChannel 1 = 1 := by
  simp [akltChannel_apply]

/-- The AKLT transfer channel is a quantum channel (completely positive and trace-preserving). -/
theorem isQuantumChannel_akltChannel : Matrix.IsQuantumChannel akltChannel := by
  rw [akltChannel_eq_krausChannel]
  exact Matrix.isQuantumChannel_krausChannel sum_akltA_conjTranspose_mul

/-- Complete positivity of `akltChannel`. -/
theorem isCompletelyPositive_akltChannel : Matrix.IsCompletelyPositiveMap akltChannel :=
  isQuantumChannel_akltChannel.isCompletelyPositiveMap

/-- Trace preservation of `akltChannel`. -/
theorem isTracePreserving_akltChannel : Matrix.IsTracePreservingMap akltChannel :=
  isQuantumChannel_akltChannel.isTracePreservingMap

/-- Trace invariance `(akltChannel Z).trace = Z.trace`. -/
@[simp]
theorem trace_akltChannel (Z : Matrix (Fin 2) (Fin 2) ℂ) : (akltChannel Z).trace = Z.trace :=
  isTracePreserving_akltChannel Z

/-! ### Spectral Decomposition and Exponential Convergence to `akltLimitChannel` -/

/-- Eigenoperator equation `Φ(σ^x) = -(1/3) σ^x`. -/
theorem akltChannel_pauliX : akltChannel pauliX = (-(1 / 3 : ℂ)) • pauliX := by
  rw [akltChannel_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Eigenoperator equation `Φ(σ^y) = -(1/3) σ^y`. -/
theorem akltChannel_pauliY : akltChannel pauliY = (-(1 / 3 : ℂ)) • pauliY := by
  rw [akltChannel_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Eigenoperator equation `Φ(σ^z) = -(1/3) σ^z`. -/
theorem akltChannel_pauliZ : akltChannel pauliZ = (-(1 / 3 : ℂ)) • pauliZ := by
  rw [akltChannel_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Expansion of any `2 × 2` complex matrix in the orthogonal basis `{1, pauliX, pauliY, pauliZ}`.
-/
theorem matrix_eq_pauli_decomp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ((M.trace / 2 : ℂ)) • 1 +
      (((M * pauliX).trace / 2 : ℂ)) • pauliX +
      (((M * pauliY).trace / 2 : ℂ)) • pauliY +
      (((M * pauliZ).trace / 2 : ℂ)) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two, Matrix.mul_apply]
  · ring
  · linear_combination ((M 0 1 - M 1 0) / 2) * I_sq
  · linear_combination (-(M 0 1 - M 1 0) / 2) * I_sq
  · ring

/-- Uniqueness of coordinates in the basis `{1, pauliX, pauliY, pauliZ}`. -/
theorem pauli_decomp_unique {c₀ c₁ c₂ c₃ : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₁ • pauliX + c₂ • pauliY + c₃ • pauliZ = M) :
    c₀ = M.trace / 2 ∧ c₁ = (M * pauliX).trace / 2 ∧
      c₂ = (M * pauliY).trace / 2 ∧ c₃ = (M * pauliZ).trace / 2 := by
  subst hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [trace_fin_two]
  · simp [trace_fin_two, Matrix.mul_apply]
    ring
  · simp [trace_fin_two, Matrix.mul_apply]
    linear_combination c₂ * I_sq
  · simp [trace_fin_two, Matrix.mul_apply]
    ring

private lemma akltChannel_pow_one (n : ℕ) :
    (akltChannel ^ n) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change akltChannel ((akltChannel ^ k) 1) = 1
    rw [ih, akltChannel_one]

private lemma akltChannel_pow_eigen {P : Matrix (Fin 2) (Fin 2) ℂ} {μ : ℂ}
    (hP : akltChannel P = μ • P) (n : ℕ) :
    (akltChannel ^ n) P = (μ ^ n) • P := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change akltChannel ((akltChannel ^ k) P) = (μ ^ (k + 1)) • P
    rw [ih, map_smul, hP, smul_smul, pow_succ]

/-- Exact `n`-step iterate formula for `akltChannel` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem akltChannel_iterate_eq (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltChannel ^ n) M =
      ((M.trace / 2 : ℂ)) • 1 + ((-(1 / 3 : ℂ)) ^ n) • (M - ((M.trace / 2 : ℂ)) • 1) := by
  have htraceless :
      M - ((M.trace / 2 : ℂ)) • 1 =
        (((M * pauliX).trace / 2 : ℂ)) • pauliX +
        (((M * pauliY).trace / 2 : ℂ)) • pauliY +
        (((M * pauliZ).trace / 2 : ℂ)) • pauliZ := by
    nth_rw 1 [matrix_eq_pauli_decomp M]
    abel
  have hsplit : M = ((M.trace / 2 : ℂ)) • 1 + (M - ((M.trace / 2 : ℂ)) • 1) := by abel
  nth_rw 1 [hsplit]
  rw [map_add, map_smul, akltChannel_pow_one, htraceless]
  simp only [map_add, map_smul,
    akltChannel_pow_eigen akltChannel_pauliX n,
    akltChannel_pow_eigen akltChannel_pauliY n,
    akltChannel_pow_eigen akltChannel_pauliZ n]
  module

/-- Limiting depolarizing channel `Φ_∞(M) = (Tr(M) / 2) • 1` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def akltLimitChannel : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := (M.trace / 2 : ℂ) • 1
  map_add' X Y := by simp [trace_add, add_div, add_smul]
  map_smul' c X := by simp [trace_smul, smul_eq_mul, mul_div_assoc, mul_smul]

/-- Definitional expansion of `akltLimitChannel`. -/
theorem akltLimitChannel_def :
    akltLimitChannel =
      { toFun := fun M ↦ (M.trace / 2 : ℂ) • 1
        map_add' := fun X Y ↦ by simp [trace_add, add_div, add_smul]
        map_smul' := fun c X ↦ by simp [trace_smul, smul_eq_mul, mul_div_assoc, mul_smul] } := by
  rfl

/-- Evaluation of `akltLimitChannel`. -/
@[simp]
theorem akltLimitChannel_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltLimitChannel M = (M.trace / 2 : ℂ) • 1 := by rfl

/-- Unitality of `akltLimitChannel`. -/
theorem akltLimitChannel_one : akltLimitChannel 1 = 1 := by
  simp

/-- Trace invariance `(akltLimitChannel M).trace = M.trace`. -/
theorem trace_akltLimitChannel (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltLimitChannel M).trace = M.trace := by
  simp

/-- Idempotence `Φ_∞ ∘ Φ_∞ = Φ_∞`. -/
@[simp]
theorem akltLimitChannel_comp_self :
    akltLimitChannel.comp akltLimitChannel = akltLimitChannel := by
  ext M i j
  simp

/-- Right absorption `Φ ∘ Φ_∞ = Φ_∞`. -/
@[simp]
theorem akltChannel_comp_akltLimitChannel :
    akltChannel.comp akltLimitChannel = akltLimitChannel := by
  ext M i j
  simp [akltLimitChannel_apply, map_smul, akltChannel_one]

/-- Left absorption `Φ_∞ ∘ Φ = Φ_∞`. -/
@[simp]
theorem akltLimitChannel_comp_akltChannel :
    akltLimitChannel.comp akltChannel = akltLimitChannel := by
  ext M i j
  simp [akltLimitChannel_apply]

/-- The limiting map `akltLimitChannel` is itself a quantum channel. -/
theorem isQuantumChannel_akltLimitChannel : Matrix.IsQuantumChannel akltLimitChannel := by
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![((1 / 2 : ℂ)) • 1, ((1 / 2 : ℂ)) • pauliX, ((1 / 2 : ℂ)) • pauliY, ((1 / 2 : ℂ)) • pauliZ]
  have hkraus : akltLimitChannel = Matrix.krausChannel K := by
    ext M i j
    rw [akltLimitChannel_apply, Matrix.krausChannel_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [K, trace_fin_two, Matrix.mul_apply]
    · linear_combination ((M 1 1) / 4) * I_sq
    · linear_combination (-(M 1 0) / 4) * I_sq
    · linear_combination (-(M 0 1) / 4) * I_sq
    · linear_combination ((M 0 0) / 4) * I_sq
  have hsum : ∑ r : Fin 4, (K r)ᴴ * K r = 1 := by
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply] <;> norm_num
  rw [hkraus]
  exact Matrix.isQuantumChannel_krausChannel hsum

/-- Exact deviation identity `(Φ ^ n) M - Φ_∞ M = (-1/3)^n • (M - Φ_∞ M)`. -/
theorem akltChannel_iterate_sub_akltLimitChannel (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltChannel ^ n) M - akltLimitChannel M =
      ((-(1 / 3 : ℂ)) ^ n) • (M - akltLimitChannel M) := by
  rw [akltChannel_iterate_eq, akltLimitChannel_apply, add_sub_cancel_left]

/-- Exact operator-norm exponential decay rate:
`‖(akltChannel ^ n) M - akltLimitChannel M‖ = (1 / 3)^n * ‖M - akltLimitChannel M‖`. -/
theorem norm_akltChannel_iterate_sub_akltLimitChannel (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(akltChannel ^ n) M - akltLimitChannel M‖ =
      (1 / 3 : ℝ) ^ n * ‖M - akltLimitChannel M‖ := by
  rw [akltChannel_iterate_sub_akltLimitChannel, norm_smul, norm_pow]
  have hnorm : ‖(-(1 / 3 : ℂ))‖ = (1 / 3 : ℝ) := by norm_num
  rw [hnorm]

/-- Convergence of the iterates `(akltChannel ^ n) M` to `akltLimitChannel M` as `n → ∞`. -/
theorem tendsto_akltChannel_iterate (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun n ↦ (akltChannel ^ n) M) atTop (nhds (akltLimitChannel M)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_akltChannel_iterate_sub_akltLimitChannel]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa using hpow.mul_const ‖M - akltLimitChannel M‖

end Papers.arxiv_2605_24431
