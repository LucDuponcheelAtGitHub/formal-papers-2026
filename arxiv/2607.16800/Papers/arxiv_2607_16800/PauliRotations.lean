module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Single-Qubit Pauli Matrices, Rotation Gates, and Inverse Cancellation

This module formalizes single-qubit Pauli matrices, Pauli rotation gates via both closed-form
trigonometric expansion and matrix exponentials, and parameterized forward/inverse Euler rotations
from Section 2 of Hadjidimoulas, Patel, and Kyrillidis, *Identity-Paired Progressive Depth
Training: When Trainability Persists Beyond Expressibility* (`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.pauliI`, `Papers.arxiv_2607_16800.pauliX`,
  `Papers.arxiv_2607_16800.pauliY`, `Papers.arxiv_2607_16800.pauliZ`,
  `Papers.arxiv_2607_16800.matrix_eq_pauli_basis`:
  complex single-qubit Pauli matrices, Hermiticity, involutivity, vanishing trace, multiplicative
  and anticommutation identities, and $2 \times 2$ Pauli basis decomposition.
* `Papers.arxiv_2607_16800.pauliRot`, `Papers.arxiv_2607_16800.pauliRot_eq_exp`,
  `Papers.arxiv_2607_16800.rotX`, `Papers.arxiv_2607_16800.rotY`,
  `Papers.arxiv_2607_16800.rotZ`:
  single-qubit Pauli rotation gates, matrix-exponential equivalence
  $\mathbf{R}_\sigma(\theta) = \exp(-i(\theta/2)\sigma)$, angle addition, $2\pi$ sign-flip and
  $4\pi$ periodicity, adjoint inversion, unitarity, and $\mathrm{SU}(2)$ membership.
* `Papers.arxiv_2607_16800.EulerAngles`, `Papers.arxiv_2607_16800.rotFwd`,
  `Papers.arxiv_2607_16800.rotInv`, `Papers.arxiv_2607_16800.rotFwd_mul_rotInv`,
  `Papers.arxiv_2607_16800.rotInv_mul_rotFwd`,
  `Papers.arxiv_2607_16800.rotInv_eq_conjTranspose_rotFwd`:
  parameterized forward ($YZX$) and inverse ($XZY$) single-qubit Euler rotations, exact two-sided
  cancellation, and adjoint equivalence.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):

* Section 2 Pauli matrices & basis (`IP-PDT_new.tex:308-322`):
  `pauliI`, `pauliX`, `pauliY`, `pauliZ`, `matrix_eq_pauli_basis`.
* Section 2 Pauli rotation gates (, `IP-PDT_new.tex:323-336`):
  `pauliRot`, `pauliRot_eq_exp`, `rotX`, `rotY`, `rotZ`, `pauliRot_add`, `pauliRot_conjTranspose`,
  `pauliRot_add_two_pi`, `pauliRot_add_four_pi`.
* Section 2 parameterized rotations & Lemma 2.1:
  `EulerAngles`, `rotFwd`, `rotInv`, `rotFwd_mul_rotInv`, `rotInv_mul_rotFwd`,
  `rotInv_eq_conjTranspose_rotFwd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_16800

/-! ### 1. Single-Qubit Pauli Matrices over $\mathbb{C}$ -/

/-- The $2 \times 2$ complex identity matrix
$\mathbf{I}_2 \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Definitional unfolding of `pauliI` to the identity matrix $1$. -/
@[simp] lemma pauliI_eq_one : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- The single-qubit Pauli-$X$ matrix $\mathbf{X}$ over $\mathbb{C}$, obtained from
`QuantumInformation.pauliXMat` via `Complex.ofReal`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliXMat.map Complex.ofReal

/-- The single-qubit Pauli-$Y$ matrix $\mathbf{Y}$ over $\mathbb{C}$, reusing
`QuantumInformation.pauliYMat`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliYMat

/-- The single-qubit Pauli-$Z$ matrix $\mathbf{Z}$ over $\mathbb{C}$, obtained from
`QuantumInformation.pauliZMat` via `Complex.ofReal`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal

@[simp] lemma pauliX_apply_zero_zero : pauliX 0 0 = 0 := by simp [pauliX]
@[simp] lemma pauliX_apply_zero_one : pauliX 0 1 = 1 := by simp [pauliX]
@[simp] lemma pauliX_apply_one_zero : pauliX 1 0 = 1 := by simp [pauliX]
@[simp] lemma pauliX_apply_one_one : pauliX 1 1 = 0 := by simp [pauliX]

@[simp] lemma pauliY_apply_zero_zero : pauliY 0 0 = 0 :=
  QuantumInformation.pauliYMat_apply_zero_zero
@[simp] lemma pauliY_apply_zero_one : pauliY 0 1 = -Complex.I :=
  QuantumInformation.pauliYMat_apply_zero_one
@[simp] lemma pauliY_apply_one_zero : pauliY 1 0 = Complex.I :=
  QuantumInformation.pauliYMat_apply_one_zero
@[simp] lemma pauliY_apply_one_one : pauliY 1 1 = 0 :=
  QuantumInformation.pauliYMat_apply_one_one

@[simp] lemma pauliZ_apply_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ]
@[simp] lemma pauliZ_apply_zero_one : pauliZ 0 1 = 0 := by simp [pauliZ]
@[simp] lemma pauliZ_apply_one_zero : pauliZ 1 0 = 0 := by simp [pauliZ]
@[simp] lemma pauliZ_apply_one_one : pauliZ 1 1 = -1 := by simp [pauliZ]

/-- The $2 \times 2$ identity matrix $\mathbf{I}_2$ is Hermitian. -/
lemma pauliI_isHermitian : pauliI.IsHermitian := Matrix.isHermitian_one

/-- The complex Pauli-$X$ matrix is Hermitian ($\mathbf{X}^\dagger = \mathbf{X}$). -/
lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The complex Pauli-$Y$ matrix is Hermitian ($\mathbf{Y}^\dagger = \mathbf{Y}$). -/
lemma pauliY_isHermitian : pauliY.IsHermitian := QuantumInformation.pauliYMat_isHermitian

/-- The complex Pauli-$Z$ matrix is Hermitian ($\mathbf{Z}^\dagger = \mathbf{Z}$). -/
lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := pauliX_isHermitian
@[simp] lemma pauliY_conjTranspose : pauliY.conjTranspose = pauliY := pauliY_isHermitian
@[simp] lemma pauliZ_conjTranspose : pauliZ.conjTranspose = pauliZ := pauliZ_isHermitian

/-- Involutivity of the complex Pauli-$X$ matrix: $\mathbf{X}\mathbf{X} = \mathbf{I}_2$. -/
@[simp] lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Involutivity of the complex Pauli-$Y$ matrix: $\mathbf{Y}\mathbf{Y} = \mathbf{I}_2$. -/
@[simp] lemma pauliY_mul_self : pauliY * pauliY = 1 := QuantumInformation.pauliYMat_mul_self

/-- Involutivity of the complex Pauli-$Z$ matrix: $\mathbf{Z}\mathbf{Z} = \mathbf{I}_2$. -/
@[simp] lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Unitarity of $\mathbf{X} \in \mathrm{U}(2)$. -/
lemma pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliX * pauliX.conjTranspose = 1
  simp

/-- Unitarity of $\mathbf{Y} \in \mathrm{U}(2)$. -/
lemma pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliY * pauliY.conjTranspose = 1
  simp

/-- Unitarity of $\mathbf{Z} \in \mathrm{U}(2)$. -/
lemma pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliZ * pauliZ.conjTranspose = 1
  simp

@[simp] lemma pauliX_trace : pauliX.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
@[simp] lemma pauliY_trace : pauliY.trace = 0 := QuantumInformation.pauliYMat_trace
@[simp] lemma pauliZ_trace : pauliZ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

/-- Pauli product identity $\mathbf{X}\mathbf{Y} = i\mathbf{Z}$. -/
lemma pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ :=
  QuantumInformation.pauliXMat_map_mul_pauliYMat

/-- Pauli product identity $\mathbf{Y}\mathbf{Z} = i\mathbf{X}$. -/
lemma pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX :=
  QuantumInformation.pauliYMat_mul_pauliZMat_map

/-- Pauli product identity $\mathbf{Z}\mathbf{X} = i\mathbf{Y}$. -/
lemma pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY :=
  QuantumInformation.pauliZMat_map_mul_pauliXMat_map

/-- Reversed Pauli product identity $\mathbf{X}\mathbf{Z} = -i\mathbf{Y}$. -/
lemma pauliX_mul_pauliZ : pauliX * pauliZ = -(Complex.I • pauliY) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversed Pauli product identity $\mathbf{Y}\mathbf{X} = -i\mathbf{Z}$. -/
lemma pauliY_mul_pauliX : pauliY * pauliX = -(Complex.I • pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversed Pauli product identity $\mathbf{Z}\mathbf{Y} = -i\mathbf{X}$. -/
lemma pauliZ_mul_pauliY : pauliZ * pauliY = -(Complex.I • pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma pauliX_mul_pauliY_add_pauliY_mul_pauliX :
    pauliX * pauliY + pauliY * pauliX = 0 := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, add_neg_cancel]

@[simp] lemma pauliY_mul_pauliZ_add_pauliZ_mul_pauliY :
    pauliY * pauliZ + pauliZ * pauliY = 0 := by
  rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY, add_neg_cancel]

@[simp] lemma pauliZ_mul_pauliX_add_pauliX_mul_pauliZ :
    pauliZ * pauliX + pauliX * pauliZ = 0 := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, add_neg_cancel]

/-- Every $2 \times 2$ complex matrix decomposes uniquely into a complex linear combination of
$\{\mathbf{I}_2, \mathbf{X}, \mathbf{Y}, \mathbf{Z}\}$. -/
theorem matrix_eq_pauli_basis (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ((M 0 0 + M 1 1) / 2) • pauliI +
        ((M 0 1 + M 1 0) / 2) • pauliX +
        (Complex.I * (M 0 1 - M 1 0) / 2) • pauliY +
        ((M 0 0 - M 1 1) / 2) • pauliZ ∧
      ∀ cI cX cY cZ : ℂ,
        M = cI • pauliI + cX • pauliX + cY • pauliY + cZ • pauliZ →
        cI = (M 0 0 + M 1 1) / 2 ∧ cX = (M 0 1 + M 1 0) / 2 ∧
          cY = Complex.I * (M 0 1 - M 1 0) / 2 ∧ cZ = (M 0 0 - M 1 1) / 2 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination ((M 0 1 - M 1 0) / 2) * hI2
    · linear_combination -((M 0 1 - M 1 0) / 2) * hI2
    · ring
  · intro cI cX cY cZ hM
    have h00 : M 0 0 = cI + cZ := by simpa using congr_fun (congr_fun hM 0) 0
    have h01 : M 0 1 = cX - cY * Complex.I := by
      simpa [sub_eq_add_neg] using congr_fun (congr_fun hM 0) 1
    have h10 : M 1 0 = cX + cY * Complex.I := by simpa using congr_fun (congr_fun hM 1) 0
    have h11 : M 1 1 = cI - cZ := by
      simpa [sub_eq_add_neg] using congr_fun (congr_fun hM 1) 1
    refine ⟨by linear_combination -(h00 + h11) / 2,
      by linear_combination -(h01 + h10) / 2,
      by linear_combination -Complex.I * (h01 - h10) / 2 + cY * hI2,
      by linear_combination -(h00 - h11) / 2⟩

/-! ### 2. Single-Qubit Pauli Rotation Gates and Matrix-Exponential Equivalence -/

/-- Single-qubit rotation gate generated by a matrix $\sigma$ at angle $\theta \in \mathbb{R}$:
$\mathbf{R}_\sigma(\theta) = \cos(\theta/2)\mathbf{I}_2 - i\sin(\theta/2)\sigma$. -/
noncomputable def pauliRot (σ : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • σ

lemma pauliRot_def (σ : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    pauliRot σ θ = (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • σ := rfl

/-- Single-qubit Pauli-$X$ rotation gate $\mathbf{R}_X(\theta)$. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := pauliRot pauliX θ

lemma rotX_def (θ : ℝ) : rotX θ = pauliRot pauliX θ := rfl

/-- Single-qubit Pauli-$Y$ rotation gate $\mathbf{R}_Y(\theta)$. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := pauliRot pauliY θ

lemma rotY_def (θ : ℝ) : rotY θ = pauliRot pauliY θ := rfl

/-- Single-qubit Pauli-$Z$ rotation gate $\mathbf{R}_Z(\theta)$. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := pauliRot pauliZ θ

lemma rotZ_def (θ : ℝ) : rotZ θ = pauliRot pauliZ θ := rfl

open scoped Matrix.Norms.L2Operator in
/-- Matrix-exponential identity for involutive generators: when $\sigma^2 = \mathbf{I}_2$,
$\mathbf{R}_\sigma(\theta) = \exp(-i(\theta/2)\sigma)$. -/
theorem pauliRot_eq_exp {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1) (θ : ℝ) :
    pauliRot σ θ = NormedSpace.exp (-((Complex.I * (θ / 2 : ℂ)) • σ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ((Complex.I / 2 : ℂ)) • σ
  have hsmul : ∀ t : ℝ, t • A = (Complex.I * (t / 2 : ℂ)) • σ := fun t ↦ by
    ext i j; simp [A]; ring
  have hderiv_rot : ∀ t : ℝ, HasDerivAt (pauliRot σ) (-(A * pauliRot σ t)) t := fun t ↦ by
    have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hcos := hhalf.cos.ofReal_comp
    have hsin := hhalf.sin.ofReal_comp.const_mul Complex.I
    have h1 := (hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub (hsin.smul_const σ)
    refine h1.congr_deriv ?_
    dsimp [A, pauliRot]
    simp only [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hσ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (-(Real.sin (t / 2) : ℂ) / 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) * hI2
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ NormedSpace.exp (t • A) * pauliRot σ t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
        (NormedSpace.exp (t • A) * A) t := hasDerivAt_exp_smul_const A t
    refine (hexp.mul (hderiv_rot t)).congr_deriv ?_
    rw [Matrix.mul_neg, mul_assoc, add_neg_cancel]
  have hf_const : ∀ t : ℝ, f t = f 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hf_deriv u).differentiableAt)
      (fun u ↦ (hf_deriv u).deriv) t 0
  have hf0 : f 0 = 1 := by
    simp [f, pauliRot]
  have hθ : NormedSpace.exp (θ • A) * pauliRot σ θ = 1 := (hf_const θ).trans hf0
  rw [← hsmul θ]
  calc
    pauliRot σ θ = NormedSpace.exp (-(θ • A)) * (NormedSpace.exp (θ • A) * pauliRot σ θ) := by
      rw [← mul_assoc, Matrix.exp_neg_mul_exp, one_mul]
    _ = NormedSpace.exp (-(θ • A)) := by rw [hθ, mul_one]

@[simp] lemma rotX_apply_zero_zero (θ : ℝ) : rotX θ 0 0 = Real.cos (θ / 2) := by
  simp [rotX, pauliRot, -Complex.ofReal_cos]

@[simp] lemma rotX_apply_zero_one (θ : ℝ) : rotX θ 0 1 = -Complex.I * Real.sin (θ / 2) := by
  simp [rotX, pauliRot, -Complex.ofReal_sin]

@[simp] lemma rotX_apply_one_zero (θ : ℝ) : rotX θ 1 0 = -Complex.I * Real.sin (θ / 2) := by
  simp [rotX, pauliRot, -Complex.ofReal_sin]

@[simp] lemma rotX_apply_one_one (θ : ℝ) : rotX θ 1 1 = Real.cos (θ / 2) := by
  simp [rotX, pauliRot, -Complex.ofReal_cos]

@[simp] lemma rotY_apply_zero_zero (θ : ℝ) : rotY θ 0 0 = Real.cos (θ / 2) := by
  simp [rotY, pauliRot, -Complex.ofReal_cos]

@[simp] lemma rotY_apply_zero_one (θ : ℝ) : rotY θ 0 1 = -Real.sin (θ / 2) := by
  simp [rotY, pauliRot, -Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Real.sin (θ / 2) : ℂ) * hI2

@[simp] lemma rotY_apply_one_zero (θ : ℝ) : rotY θ 1 0 = Real.sin (θ / 2) := by
  simp [rotY, pauliRot, -Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(Real.sin (θ / 2) : ℂ) * hI2

@[simp] lemma rotY_apply_one_one (θ : ℝ) : rotY θ 1 1 = Real.cos (θ / 2) := by
  simp [rotY, pauliRot, -Complex.ofReal_cos]

@[simp] lemma rotZ_apply_zero_zero (θ : ℝ) :
    rotZ θ 0 0 = Real.cos (θ / 2) - Complex.I * Real.sin (θ / 2) := by
  simp [rotZ, pauliRot, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exponential form of the $(0, 0)$ entry of $\mathbf{R}_Z(\theta)$:
$(\mathbf{R}_Z(\theta))_{0,0} = e^{-i\theta/2}$. -/
lemma rotZ_apply_zero_zero_eq_exp (θ : ℝ) :
    rotZ θ 0 0 = Complex.exp (-Complex.I * (θ / 2)) := by
  rw [rotZ_apply_zero_zero]
  have h : -Complex.I * (θ / 2 : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

@[simp] lemma rotZ_apply_zero_one (θ : ℝ) : rotZ θ 0 1 = 0 := by simp [rotZ, pauliRot]
@[simp] lemma rotZ_apply_one_zero (θ : ℝ) : rotZ θ 1 0 = 0 := by simp [rotZ, pauliRot]

@[simp] lemma rotZ_apply_one_one (θ : ℝ) :
    rotZ θ 1 1 = Real.cos (θ / 2) + Complex.I * Real.sin (θ / 2) := by
  simp [rotZ, pauliRot, sub_neg_eq_add, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exponential form of the $(1, 1)$ entry of $\mathbf{R}_Z(\theta)$:
$(\mathbf{R}_Z(\theta))_{1,1} = e^{i\theta/2}$. -/
lemma rotZ_apply_one_one_eq_exp (θ : ℝ) :
    rotZ θ 1 1 = Complex.exp (Complex.I * (θ / 2)) := by
  rw [rotZ_apply_one_one]
  have h : Complex.I * (θ / 2 : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

@[simp] lemma pauliRot_zero (σ : Matrix (Fin 2) (Fin 2) ℂ) : pauliRot σ 0 = 1 := by
  simp [pauliRot]

@[simp] lemma rotX_zero : rotX 0 = 1 := pauliRot_zero pauliX
@[simp] lemma rotY_zero : rotY 0 = 1 := pauliRot_zero pauliY
@[simp] lemma rotZ_zero : rotZ 0 = 1 := pauliRot_zero pauliZ

/-- Shifting the rotation angle by $2\pi$ negates `pauliRot`:
$\mathbf{R}_\sigma(\theta + 2\pi) = -\mathbf{R}_\sigma(\theta)$. -/
lemma pauliRot_add_two_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    pauliRot σ (θ + 2 * Real.pi) = -pauliRot σ θ := by
  dsimp [pauliRot]
  have hhalf : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  rw [hhalf, Real.cos_add_pi, Real.sin_add_pi]
  ext i j
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

/-- Every `pauliRot` gate is $4\pi$-periodic:
$\mathbf{R}_\sigma(\theta + 4\pi) = \mathbf{R}_\sigma(\theta)$. -/
lemma pauliRot_add_four_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    pauliRot σ (θ + 4 * Real.pi) = pauliRot σ θ := by
  have h : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h, pauliRot_add_two_pi, pauliRot_add_two_pi, neg_neg]

/-- Negating the generator matrix $\sigma$ in `pauliRot` negates the rotation angle:
$\mathbf{R}_{-\sigma}(\theta) = \mathbf{R}_\sigma(-\theta)$. -/
lemma pauliRot_neg_matrix (σ : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    pauliRot (-σ) θ = pauliRot σ (-θ) := by
  dsimp [pauliRot]
  have hhalf : -θ / 2 = -(θ / 2) := by ring
  rw [hhalf, Real.cos_neg, Real.sin_neg]
  ext i j; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- One-parameter group composition law for `pauliRot` when $\sigma^2 = \mathbf{I}_2$:
$\mathbf{R}_\sigma(\theta_1 + \theta_2) =
  \mathbf{R}_\sigma(\theta_1)\mathbf{R}_\sigma(\theta_2)$. -/
lemma pauliRot_add {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1) (θ₁ θ₂ : ℝ) :
    pauliRot σ (θ₁ + θ₂) = pauliRot σ θ₁ * pauliRot σ θ₂ := by
  dsimp [pauliRot]
  have hhalf : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  rw [hhalf, Real.cos_add, Real.sin_add]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hσ,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -(Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) * hI2

/-- Angle addition law for $\mathbf{R}_X$. -/
lemma rotX_add (θ₁ θ₂ : ℝ) : rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂ :=
  pauliRot_add pauliX_mul_self θ₁ θ₂

/-- Angle addition law for $\mathbf{R}_Y$. -/
lemma rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ :=
  pauliRot_add pauliY_mul_self θ₁ θ₂

/-- Angle addition law for $\mathbf{R}_Z$. -/
lemma rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ :=
  pauliRot_add pauliZ_mul_self θ₁ θ₂

/-- Right inverse identity for `pauliRot`:
$\mathbf{R}_\sigma(\theta)\mathbf{R}_\sigma(-\theta) = \mathbf{I}_2$. -/
lemma pauliRot_mul_neg {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1) (θ : ℝ) :
    pauliRot σ θ * pauliRot σ (-θ) = 1 := by
  rw [← pauliRot_add hσ, add_neg_cancel, pauliRot_zero]

/-- Left inverse identity for `pauliRot`:
$\mathbf{R}_\sigma(-\theta)\mathbf{R}_\sigma(\theta) = \mathbf{I}_2$. -/
lemma pauliRot_neg_mul {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ * σ = 1) (θ : ℝ) :
    pauliRot σ (-θ) * pauliRot σ θ = 1 := by
  rw [← pauliRot_add hσ, neg_add_cancel, pauliRot_zero]

@[simp] lemma rotX_mul_neg (θ : ℝ) : rotX θ * rotX (-θ) = 1 := pauliRot_mul_neg pauliX_mul_self θ
@[simp] lemma rotX_neg_mul (θ : ℝ) : rotX (-θ) * rotX θ = 1 := pauliRot_neg_mul pauliX_mul_self θ
@[simp] lemma rotY_mul_neg (θ : ℝ) : rotY θ * rotY (-θ) = 1 := pauliRot_mul_neg pauliY_mul_self θ
@[simp] lemma rotY_neg_mul (θ : ℝ) : rotY (-θ) * rotY θ = 1 := pauliRot_neg_mul pauliY_mul_self θ
@[simp] lemma rotZ_mul_neg (θ : ℝ) : rotZ θ * rotZ (-θ) = 1 := pauliRot_mul_neg pauliZ_mul_self θ
@[simp] lemma rotZ_neg_mul (θ : ℝ) : rotZ (-θ) * rotZ θ = 1 := pauliRot_neg_mul pauliZ_mul_self θ

/-- The conjugate transpose of $\mathbf{R}_\sigma(\theta)$ for Hermitian $\sigma$ negates the
angle: $\mathbf{R}_\sigma(\theta)^\dagger = \mathbf{R}_\sigma(-\theta)$. -/
lemma pauliRot_conjTranspose {σ : Matrix (Fin 2) (Fin 2) ℂ} (hH : σ.IsHermitian) (θ : ℝ) :
    (pauliRot σ θ).conjTranspose = pauliRot σ (-θ) := by
  dsimp [pauliRot]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH.eq]
  have hhalf : -θ / 2 = -(θ / 2) := by ring
  rw [hhalf, Real.cos_neg, Real.sin_neg]
  ext i j; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

@[simp] lemma rotX_conjTranspose (θ : ℝ) : (rotX θ).conjTranspose = rotX (-θ) :=
  pauliRot_conjTranspose pauliX_isHermitian θ

@[simp] lemma rotY_conjTranspose (θ : ℝ) : (rotY θ).conjTranspose = rotY (-θ) :=
  pauliRot_conjTranspose pauliY_isHermitian θ

@[simp] lemma rotZ_conjTranspose (θ : ℝ) : (rotZ θ).conjTranspose = rotZ (-θ) :=
  pauliRot_conjTranspose pauliZ_isHermitian θ

/-- Every rotation gate $\mathbf{R}_\sigma(\theta)$ generated by an involutive Hermitian matrix
$\sigma$ belongs to $\mathrm{U}(2)$. -/
lemma pauliRot_mem_unitaryGroup {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : σ.IsHermitian) (hσ : σ * σ = 1) (θ : ℝ) :
    pauliRot σ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliRot σ θ * (pauliRot σ θ).conjTranspose = 1
  rw [pauliRot_conjTranspose hH, pauliRot_mul_neg hσ]

/-- $\mathbf{R}_X(\theta)$ belongs to the unitary group $\mathrm{U}(2)$. -/
lemma rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauliRot_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self θ

/-- $\mathbf{R}_Y(\theta)$ belongs to the unitary group $\mathrm{U}(2)$. -/
lemma rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauliRot_mem_unitaryGroup pauliY_isHermitian pauliY_mul_self θ

/-- $\mathbf{R}_Z(\theta)$ belongs to the unitary group $\mathrm{U}(2)$. -/
lemma rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauliRot_mem_unitaryGroup pauliZ_isHermitian pauliZ_mul_self θ

@[simp] lemma rotX_det (θ : ℝ) : (rotX θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotX_apply_zero_zero, rotX_apply_zero_one, rotX_apply_one_zero, rotX_apply_one_one]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2

@[simp] lemma rotY_det (θ : ℝ) : (rotY θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotY_apply_zero_zero, rotY_apply_zero_one, rotY_apply_one_zero, rotY_apply_one_one]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs

@[simp] lemma rotZ_det (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotZ_apply_zero_zero, rotZ_apply_zero_one, rotZ_apply_one_zero, rotZ_apply_one_one]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * hI2

/-- $\mathbf{R}_X(\theta)$ belongs to the special unitary group $\mathrm{SU}(2)$. -/
lemma rotX_mem_specialUnitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨rotX_mem_unitaryGroup θ, rotX_det θ⟩

/-- $\mathbf{R}_Y(\theta)$ belongs to the special unitary group $\mathrm{SU}(2)$. -/
lemma rotY_mem_specialUnitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨rotY_mem_unitaryGroup θ, rotY_det θ⟩

/-- $\mathbf{R}_Z(\theta)$ belongs to the special unitary group $\mathrm{SU}(2)$. -/
lemma rotZ_mem_specialUnitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨rotZ_mem_unitaryGroup θ, rotZ_det θ⟩

/-! ### 3. Forward and Inverse Euler Rotations and Single-Qubit Cancellation -/

/-- A triple of single-qubit Euler angles $(\alpha, \beta, \gamma) \in \mathbb{R}^3$, represented
as `Fin 3 → ℝ`. -/
abbrev EulerAngles : Type := Fin 3 → ℝ

/-- The forward single-qubit Euler rotation gate
$\mathbf{R}^{\mathrm{fwd}}(\alpha, \beta, \gamma)
  = \mathbf{R}_Y(\alpha)\mathbf{R}_Z(\beta)\mathbf{R}_X(\gamma)$. -/
noncomputable def rotFwd (θ : EulerAngles) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY (θ 0) * rotZ (θ 1) * rotX (θ 2)

lemma rotFwd_def (θ : EulerAngles) : rotFwd θ = rotY (θ 0) * rotZ (θ 1) * rotX (θ 2) := rfl

/-- The inverse single-qubit Euler rotation gate
$\mathbf{R}^{\mathrm{inv}}(\varphi_0, \varphi_1, \varphi_2)
  = \mathbf{R}_X(-\varphi_2)\mathbf{R}_Z(-\varphi_1)\mathbf{R}_Y(-\varphi_0)$. -/
noncomputable def rotInv (φ : EulerAngles) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotX (-φ 2) * rotZ (-φ 1) * rotY (-φ 0)

lemma rotInv_def (φ : EulerAngles) :
    rotInv φ = rotX (-φ 2) * rotZ (-φ 1) * rotY (-φ 0) := rfl

@[simp] lemma rotFwd_zero : rotFwd 0 = 1 := by simp [rotFwd]
@[simp] lemma rotInv_zero : rotInv 0 = 1 := by simp [rotInv]

/-- Right single-qubit inverse cancellation: for all $\theta = (\alpha, \beta, \gamma) \in
\mathbb{R}^3$, $\mathbf{R}^{\mathrm{fwd}}(\theta)\mathbf{R}^{\mathrm{inv}}(\theta) =
\mathbf{I}_2$. -/
@[simp] theorem rotFwd_mul_rotInv (θ : EulerAngles) : rotFwd θ * rotInv θ = 1 := by
  dsimp [rotFwd, rotInv]
  calc
    rotY (θ 0) * rotZ (θ 1) * rotX (θ 2) * (rotX (-θ 2) * rotZ (-θ 1) * rotY (-θ 0))
      = rotY (θ 0) * rotZ (θ 1) * (rotX (θ 2) * rotX (-θ 2)) * rotZ (-θ 1) * rotY (-θ 0) := by
          simp only [mul_assoc]
    _ = rotY (θ 0) * (rotZ (θ 1) * rotZ (-θ 1)) * rotY (-θ 0) := by
          rw [rotX_mul_neg, mul_one]; simp only [mul_assoc]
    _ = rotY (θ 0) * rotY (-θ 0) := by rw [rotZ_mul_neg, mul_one]
    _ = 1 := rotY_mul_neg (θ 0)

/-- Left single-qubit inverse cancellation: for all $\theta = (\alpha, \beta, \gamma) \in
\mathbb{R}^3$, $\mathbf{R}^{\mathrm{inv}}(\theta)\mathbf{R}^{\mathrm{fwd}}(\theta) =
\mathbf{I}_2$. -/
@[simp] theorem rotInv_mul_rotFwd (θ : EulerAngles) : rotInv θ * rotFwd θ = 1 := by
  dsimp [rotFwd, rotInv]
  calc
    rotX (-θ 2) * rotZ (-θ 1) * rotY (-θ 0) * (rotY (θ 0) * rotZ (θ 1) * rotX (θ 2))
      = rotX (-θ 2) * rotZ (-θ 1) * (rotY (-θ 0) * rotY (θ 0)) * rotZ (θ 1) * rotX (θ 2) := by
          simp only [mul_assoc]
    _ = rotX (-θ 2) * (rotZ (-θ 1) * rotZ (θ 1)) * rotX (θ 2) := by
          rw [rotY_neg_mul, mul_one]; simp only [mul_assoc]
    _ = rotX (-θ 2) * rotX (θ 2) := by rw [rotZ_neg_mul, mul_one]
    _ = 1 := rotX_neg_mul (θ 2)

/-- Adjoint equivalence between $\mathbf{R}^{\mathrm{inv}}$ and $\mathbf{R}^{\mathrm{fwd}}$:
$\mathbf{R}^{\mathrm{inv}}(\theta) = [\mathbf{R}^{\mathrm{fwd}}(\theta)]^\dagger$. -/
theorem rotInv_eq_conjTranspose_rotFwd (θ : EulerAngles) :
    rotInv θ = (rotFwd θ).conjTranspose := by
  dsimp [rotFwd, rotInv]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    rotX_conjTranspose, rotZ_conjTranspose, rotY_conjTranspose, mul_assoc]

/-- The conjugate transpose of $\mathbf{R}^{\mathrm{inv}}(\theta)$ is
$\mathbf{R}^{\mathrm{fwd}}(\theta)$. -/
theorem rotFwd_eq_conjTranspose_rotInv (θ : EulerAngles) :
    rotFwd θ = (rotInv θ).conjTranspose := by
  rw [rotInv_eq_conjTranspose_rotFwd, Matrix.conjTranspose_conjTranspose]

/-- $\mathbf{R}^{\mathrm{fwd}}(\theta)$ belongs to the unitary group $\mathrm{U}(2)$. -/
lemma rotFwd_mem_unitaryGroup (θ : EulerAngles) : rotFwd θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotY_mem_unitaryGroup (θ 0)) (rotZ_mem_unitaryGroup (θ 1)))
    (rotX_mem_unitaryGroup (θ 2))

/-- $\mathbf{R}^{\mathrm{inv}}(\varphi)$ belongs to the unitary group $\mathrm{U}(2)$. -/
lemma rotInv_mem_unitaryGroup (φ : EulerAngles) : rotInv φ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotX_mem_unitaryGroup (-φ 2)) (rotZ_mem_unitaryGroup (-φ 1)))
    (rotY_mem_unitaryGroup (-φ 0))

/-- $\mathbf{R}^{\mathrm{fwd}}(\theta)$ belongs to the special unitary group $\mathrm{SU}(2)$. -/
lemma rotFwd_mem_specialUnitaryGroup (θ : EulerAngles) :
    rotFwd θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (rotY_mem_specialUnitaryGroup (θ 0)) (rotZ_mem_specialUnitaryGroup (θ 1)))
    (rotX_mem_specialUnitaryGroup (θ 2))

/-- $\mathbf{R}^{\mathrm{inv}}(\varphi)$ belongs to the special unitary group $\mathrm{SU}(2)$. -/
lemma rotInv_mem_specialUnitaryGroup (φ : EulerAngles) :
    rotInv φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (rotX_mem_specialUnitaryGroup (-φ 2)) (rotZ_mem_specialUnitaryGroup (-φ 1)))
    (rotY_mem_specialUnitaryGroup (-φ 0))


end Papers.arxiv_2607_16800
