module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Sungil Kwon, Kwame Jyamfi,
Quinten Cole, Isaac Roybal, AJ Garcia, Phil Torrez, and Lawrence Castellano,
"Extended State Observer for Localized Fault Awareness in RF Accelerating Structures",
arXiv:2604.00340 (v3), https://arxiv.org/abs/2604.00340.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complex Baseband RF Cavity Model, Planar Rotation Pencil, and Forward-Euler Discretization

Formalization of the complex envelope and real IQ state-space RF accelerating cavity model from
Section II and the LANSCE 805 MHz side-coupled cavity system parameters from Table I of
Luke S. Baker et al., *Extended State Observer for Localized Fault Awareness in RF Accelerating
Structures*, `arXiv:2604.00340v3`:

1. **Complex-to-IQ real linear isomorphism (`iqEquiv`)**: canonical `ℝ`-linear equivalence
   `ℂ ≃ₗ[ℝ] (Fin 2 → ℝ)` sending `z ↦ ![z.re, z.im]`, preserving the real inner product and mapping
   squared norm `Complex.normSq z` to `iqEquiv z ⬝ᵥ iqEquiv z`.
2. **Rotating-frame complex envelope dynamics**: physical accelerating voltage
   `physicalCavityVoltage`, forward-chain phase-rotated drive `forwardEnvelope`, instantaneous
   cavity detuning `cavityDetuning`, loaded half-bandwidth `loadedHalfBandwidth`, continuous-time
   first-order complex envelope vector field `complexBasebandRhs` and trajectory predicate
   `IsComplexBasebandSol`, and receiver pickup phasor `pickupEnvelope`.
3. **Planar rotation pencil and continuous/discrete IQ state-space models**: skew-symmetric quarter-
   turn generator `iqRotJ`, planar similarity-rotation matrix pencil
   `iqPencil a b = a • 1 + b • iqRotJ` (with multiplication, transpose, determinant, inverse, ray
   identifiability, and exact Schur stability disk criterion `a ^ 2 + b ^ 2 < 1`), exact rotation
   `iqExactRot` vs first-order small-angle approximation `iqSmallAngleRot` (Taylor linearization at
   `0` and exact Euclidean remainder), continuous-time matrices `cavityStateMat`,
   `cavityControlMat`, `cavityMeasMat` and trajectory predicate `IsContBasebandSol` (with exact
   complex-to-IQ equivalence and exponential energy decay `e ^ (-2 * ωHalf * t)` under arbitrary
   time-varying detuning), and
   forward-Euler discrete-time matrices `eulerStateMat`, `eulerControlMat`, step/output maps
   `discreteBasebandStep`, `discreteBasebandOutput`, and trajectory rollout
   `discreteBasebandTrajectory`.
4. **LANSCE 805 MHz physical system parameters**: `lansceSamplingPeriod`, `lansceLoadedQ`,
   `lansceNominalOmega0`, `lansceHalfBandwidth` (`50000 * Real.pi`), nonsingularity of
   `eulerControlMat`, and Schur stability of `eulerStateMat` across `|Δω| ≤ 1e5`.

## Main declarations

- `iqEquiv`, `iqEquiv_dotProduct`, `iqEquiv_dotProduct_self`.
- `physicalCavityVoltage`, `physicalCavityVoltage_eq`, `forwardEnvelope`, `cavityDetuning`,
  `loadedHalfBandwidth`, `complexBasebandRhs`, `IsComplexBasebandSol`, `pickupEnvelope`.
- `iqRotJ`, `iqPencil`, `isSchurStable_iqPencil_iff`, `iqExactRot`, `iqSmallAngleRot`,
  `iqSmallAngleRot_apply_eq_taylor`, `dotProduct_sub_iqSmallAngleRot_self`.
- `cavityStateMat`, `cavityControlMat`, `cavityMeasMat`, `IsContBasebandSol`,
  `isComplexBasebandSol_iff_isContBasebandSol`, `hasDerivAt_normSq_of_isContBasebandSol_hom`,
  `dotProduct_self_eq_exp_of_isContBasebandSol_hom`.
- `eulerStateMat`, `isSchurStable_eulerStateMat_iff`, `eulerControlMat`, `discreteBasebandStep`,
  `discreteBasebandOutput`, `discreteBasebandTrajectory`,
  `discreteBasebandTrajectory_const_zero_disturbance`.
- `lansceSamplingPeriod`, `lansceLoadedQ`, `lansceNominalOmega0`, `lansceHalfBandwidth`,
  `lansceHalfBandwidth_eq`, `isUnit_eulerControlMat_lansce`, `isSchurStable_eulerStateMat_lansce`.

## Source correspondence

- Section II (`IEEE.tex`, lines 207–400):
  - Rotating-frame physical voltage, forward drive drift, detuning, complex envelope ODE, and
    pickup measurement (Eqs. (1)–(3), lines 231–372): `physicalCavityVoltage`, `forwardEnvelope`,
    `cavityDetuning`, `loadedHalfBandwidth`, `complexBasebandRhs`, `IsComplexBasebandSol`,
    `pickupEnvelope`.
  - IQ state-space formulation (Eqs. (4)–(7), lines 374–393) and forward-Euler discrete-time model
    (Eqs. (8)–(9), lines 394–400): `iqEquiv`, `iqRotJ`, `iqPencil`, `iqExactRot`,
    `iqSmallAngleRot`, `cavityStateMat`, `cavityControlMat`, `cavityMeasMat`, `IsContBasebandSol`,
    `eulerStateMat`, `eulerControlMat`, `discreteBasebandStep`, `discreteBasebandOutput`,
    `discreteBasebandTrajectory`.
- Table I (`IEEE.tex`, lines 592–602):
  `lansceSamplingPeriod`, `lansceLoadedQ`, `lansceNominalOmega0`, `lansceHalfBandwidth`,
  `isUnit_eulerControlMat_lansce`, `isSchurStable_eulerStateMat_lansce`.
-/

public section

open Filter PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2604_00340

/-! ### 1. Complex-to-IQ real linear equivalence -/

/-- Canonical `ℝ`-linear isomorphism `ℂ ≃ₗ[ℝ] (Fin 2 → ℝ)` identifying a complex baseband phasor
`z` with its real in-phase and quadrature column vector `![z.re, z.im]`. -/
def iqEquiv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z.re, z.im]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Explicit vector formula `iqEquiv z = ![z.re, z.im]`. -/
theorem iqEquiv_def (z : ℂ) : iqEquiv z = ![z.re, z.im] := by rfl

/-- Explicit inverse formula `iqEquiv.symm v = ⟨v 0, v 1⟩`. -/
theorem iqEquiv_symm_def (v : Fin 2 → ℝ) : iqEquiv.symm v = ⟨v 0, v 1⟩ := by rfl

/-- In-phase (`0`) coordinate of `iqEquiv z`. -/
@[simp, grind =] theorem iqEquiv_apply_zero (z : ℂ) : iqEquiv z 0 = z.re := by rfl

/-- Quadrature (`1`) coordinate of `iqEquiv z`. -/
@[simp, grind =] theorem iqEquiv_apply_one (z : ℂ) : iqEquiv z 1 = z.im := by rfl

/-- Real part of `iqEquiv.symm v`. -/
@[simp, grind =] theorem iqEquiv_symm_re (v : Fin 2 → ℝ) : (iqEquiv.symm v).re = v 0 := by rfl

/-- Imaginary part of `iqEquiv.symm v`. -/
@[simp, grind =] theorem iqEquiv_symm_im (v : Fin 2 → ℝ) : (iqEquiv.symm v).im = v 1 := by rfl

/-- Euclidean dot product of `iqEquiv z` and `iqEquiv w` in terms of real and imaginary parts. -/
theorem iqEquiv_dotProduct (z w : ℂ) :
    iqEquiv z ⬝ᵥ iqEquiv w = z.re * w.re + z.im * w.im := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Squared Euclidean norm `iqEquiv z ⬝ᵥ iqEquiv z` equals `Complex.normSq z`. -/
theorem iqEquiv_dotProduct_self (z : ℂ) : iqEquiv z ⬝ᵥ iqEquiv z = Complex.normSq z := by
  rw [iqEquiv_dotProduct, Complex.normSq_apply]

/-- `iqEquiv z` vanishes if and only if `z = 0`. -/
theorem iqEquiv_eq_zero_iff {z : ℂ} : iqEquiv z = 0 ↔ z = 0 := iqEquiv.map_eq_zero_iff

/-! ### 2. Complex baseband envelope and cavity detuning -/

/-- Physical accelerating cavity voltage `v^cav(t) = Re(V^cav(t) * exp(i * ωRef * t))` associated
with complex baseband envelope `Vcav` in a frame rotating at reference angular frequency `ωRef`. -/
noncomputable def physicalCavityVoltage (ωRef : ℝ) (Vcav : ℝ → ℂ) (t : ℝ) : ℝ :=
  (Vcav t * Complex.exp (Complex.I * ↑(ωRef * t))).re

/-- Definitional unfolding of `physicalCavityVoltage`. -/
theorem physicalCavityVoltage_def (ωRef : ℝ) (Vcav : ℝ → ℂ) (t : ℝ) :
    physicalCavityVoltage ωRef Vcav t =
      (Vcav t * Complex.exp (Complex.I * ↑(ωRef * t))).re := by rfl

/-- In-phase and quadrature carrier expansion
`Re(Vcav(t)) cos(ωRef * t) - Im(Vcav(t)) sin(ωRef * t)` of `physicalCavityVoltage`. -/
theorem physicalCavityVoltage_eq (ωRef : ℝ) (Vcav : ℝ → ℂ) (t : ℝ) :
    physicalCavityVoltage ωRef Vcav t =
      (Vcav t).re * Real.cos (ωRef * t) - (Vcav t).im * Real.sin (ωRef * t) := by
  rw [physicalCavityVoltage_def, mul_comm Complex.I, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Complex baseband forward voltage `exp(i * φFwd) * V` incident on the cavity input coupler after
lumped forward-chain phase rotation `φFwd` of the commanded baseband drive `V`. -/
noncomputable def forwardEnvelope (φFwd : ℝ) (V : ℂ) : ℂ := Complex.exp (Complex.I * ↑φFwd) * V

/-- Definitional unfolding of `forwardEnvelope`. -/
theorem forwardEnvelope_def (φFwd : ℝ) (V : ℂ) :
    forwardEnvelope φFwd V = Complex.exp (Complex.I * ↑φFwd) * V := by rfl

/-- Zero forward phase drift leaves the commanded complex envelope unchanged. -/
@[simp, grind =]
theorem forwardEnvelope_zero (V : ℂ) : forwardEnvelope 0 V = V := by simp [forwardEnvelope_def]

/-- Composition of forward phase drifts corresponds to addition of phase angles. -/
theorem forwardEnvelope_add (φ₁ φ₂ : ℝ) (V : ℂ) :
    forwardEnvelope (φ₁ + φ₂) V = forwardEnvelope φ₁ (forwardEnvelope φ₂ V) := by
  rw [forwardEnvelope_def, forwardEnvelope_def, forwardEnvelope_def, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_assoc]

/-- Lumped forward-chain phase rotation preserves the complex envelope magnitude. -/
@[simp, grind =]
theorem norm_forwardEnvelope (φFwd : ℝ) (V : ℂ) : ‖forwardEnvelope φFwd V‖ = ‖V‖ := by
  rw [forwardEnvelope_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Cavity detuning `Δω = ωr - ωRef` of instantaneous cavity resonance angular frequency `ωr`
relative to the LLRF reference angular frequency `ωRef`. -/
def cavityDetuning (ωr ωRef : ℝ) : ℝ := ωr - ωRef

/-- Definitional unfolding of `cavityDetuning`. -/
theorem cavityDetuning_def (ωr ωRef : ℝ) : cavityDetuning ωr ωRef = ωr - ωRef := by rfl

/-- Zero detuning when the cavity resonance frequency equals the reference frequency. -/
@[simp, grind =]
theorem cavityDetuning_self (ω : ℝ) : cavityDetuning ω ω = 0 := sub_self ω

/-- Cavity detuning vanishes if and only if `ωr = ωRef`. -/
theorem cavityDetuning_eq_zero_iff {ωr ωRef : ℝ} :
    cavityDetuning ωr ωRef = 0 ↔ ωr = ωRef := sub_eq_zero

/-- Loaded cavity half-bandwidth `ω_{1/2} = ω₀ / (2 * QL)` for nominal angular frequency `ω₀`
and loaded quality factor `QL`. -/
noncomputable def loadedHalfBandwidth (ω₀ QL : ℝ) : ℝ := ω₀ / (2 * QL)

/-- Definitional unfolding of `loadedHalfBandwidth`. -/
theorem loadedHalfBandwidth_def (ω₀ QL : ℝ) :
    loadedHalfBandwidth ω₀ QL = ω₀ / (2 * QL) := by rfl

/-- Strictly positive nominal angular frequency and loaded quality factor yield a strictly positive
loaded half-bandwidth. -/
theorem loadedHalfBandwidth_pos {ω₀ QL : ℝ} (hω : 0 < ω₀) (hQ : 0 < QL) :
    0 < loadedHalfBandwidth ω₀ QL := by
  rw [loadedHalfBandwidth_def]; positivity

/-- Nonzero nominal angular frequency and loaded quality factor yield a nonzero loaded
half-bandwidth. -/
theorem loadedHalfBandwidth_ne_zero {ω₀ QL : ℝ} (hω : ω₀ ≠ 0) (hQ : QL ≠ 0) :
    loadedHalfBandwidth ω₀ QL ≠ 0 := by
  rw [loadedHalfBandwidth_def]; exact div_ne_zero hω (mul_ne_zero two_ne_zero hQ)

/-- Right-hand side `(-ωHalf + i * Δω) * Vcav + ωHalf * Vfwd + d` of the rotating-frame first-order
complex baseband cavity envelope differential equation. -/
def complexBasebandRhs (ωHalf Δω : ℝ) (Vfwd d Vcav : ℂ) : ℂ :=
  (-↑ωHalf + Complex.I * ↑Δω) * Vcav + ↑ωHalf * Vfwd + d

/-- Definitional unfolding of `complexBasebandRhs`. -/
theorem complexBasebandRhs_def (ωHalf Δω : ℝ) (Vfwd d Vcav : ℂ) :
    complexBasebandRhs ωHalf Δω Vfwd d Vcav =
      (-↑ωHalf + Complex.I * ↑Δω) * Vcav + ↑ωHalf * Vfwd + d := by rfl

/-- Predicate stating that `Vcav : ℝ → ℂ` is a classical solution on `ℝ` of the rotating-frame
complex baseband cavity differential equation with loaded half-bandwidth `ωHalf`, detuning profile
`Δω`, incident forward envelope `Vfwd`, and complex disturbance `d`. -/
def IsComplexBasebandSol (ωHalf : ℝ) (Δω : ℝ → ℝ) (Vfwd d Vcav : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt Vcav (complexBasebandRhs ωHalf (Δω t) (Vfwd t) (d t) (Vcav t)) t

/-- Definitional unfolding of `IsComplexBasebandSol`. -/
theorem isComplexBasebandSol_def (ωHalf : ℝ) (Δω : ℝ → ℝ) (Vfwd d Vcav : ℝ → ℂ) :
    IsComplexBasebandSol ωHalf Δω Vfwd d Vcav =
      ∀ t, HasDerivAt Vcav (complexBasebandRhs ωHalf (Δω t) (Vfwd t) (d t) (Vcav t)) t := by rfl

/-- Pointwise derivative characterization of `IsComplexBasebandSol`. -/
@[simp, grind =]
theorem isComplexBasebandSol_iff {ωHalf : ℝ} {Δω : ℝ → ℝ} {Vfwd d Vcav : ℝ → ℂ} :
    IsComplexBasebandSol ωHalf Δω Vfwd d Vcav ↔
      ∀ t, HasDerivAt Vcav (complexBasebandRhs ωHalf (Δω t) (Vfwd t) (d t) (Vcav t)) t :=
  Iff.rfl

/-- Receiver-chain baseband pickup measurement `exp(i * φRec) * Vcav + ν` under receiver phase
drift `φRec` and additive measurement noise `ν`. -/
noncomputable def pickupEnvelope (φRec : ℝ) (Vcav ν : ℂ) : ℂ :=
  Complex.exp (Complex.I * ↑φRec) * Vcav + ν

/-- Definitional unfolding of `pickupEnvelope`. -/
theorem pickupEnvelope_def (φRec : ℝ) (Vcav ν : ℂ) :
    pickupEnvelope φRec Vcav ν = Complex.exp (Complex.I * ↑φRec) * Vcav + ν := by rfl

/-- At zero receiver phase drift, the pickup envelope reduces to `Vcav + ν`. -/
@[simp, grind =]
theorem pickupEnvelope_zero_drift (Vcav ν : ℂ) : pickupEnvelope 0 Vcav ν = Vcav + ν := by
  simp [pickupEnvelope_def]

/-! ### 3. Planar rotation pencil and IQ state-space formulation -/

/-- Standard skew-symmetric planar quarter-turn generator `J = ![![0, -1], ![1, 0]]` representing
multiplication by `Complex.I` in real IQ coordinates. -/
def iqRotJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional unfolding of `iqRotJ`. -/
theorem iqRotJ_def : iqRotJ = Matrix.of ![![0, -1], ![1, 0]] := by rfl

/-- `(0, 0)` entry of `iqRotJ`. -/
@[simp, grind =] theorem iqRotJ_zero_zero : iqRotJ 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `iqRotJ`. -/
@[simp, grind =] theorem iqRotJ_zero_one : iqRotJ 0 1 = -1 := by rfl

/-- `(1, 0)` entry of `iqRotJ`. -/
@[simp, grind =] theorem iqRotJ_one_zero : iqRotJ 1 0 = 1 := by rfl

/-- `(1, 1)` entry of `iqRotJ`. -/
@[simp, grind =] theorem iqRotJ_one_one : iqRotJ 1 1 = 0 := by rfl

/-- First component of `iqRotJ *ᵥ v`. -/
@[simp, grind =]
theorem mulVec_iqRotJ_zero (v : Fin 2 → ℝ) : (iqRotJ *ᵥ v) 0 = -v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second component of `iqRotJ *ᵥ v`. -/
@[simp, grind =]
theorem mulVec_iqRotJ_one (v : Fin 2 → ℝ) : (iqRotJ *ᵥ v) 1 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Complex-structure identity `J ^ 2 = -I`, written multiplicatively as `iqRotJ * iqRotJ = -1`. -/
@[simp]
theorem iqRotJ_mul_iqRotJ : iqRotJ * iqRotJ = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Skew-symmetry `iqRotJᵀ = -iqRotJ`. -/
@[simp]
theorem transpose_iqRotJ : iqRotJᵀ = -iqRotJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Unit determinant `iqRotJ.det = 1`. -/
@[simp]
theorem det_iqRotJ : iqRotJ.det = 1 := by simp [Matrix.det_fin_two]

/-- Orthogonality `v ⬝ᵥ (iqRotJ *ᵥ v) = 0` of every planar vector with its quarter-turn image. -/
theorem dotProduct_iqRotJ_mulVec_self (v : Fin 2 → ℝ) : v ⬝ᵥ (iqRotJ *ᵥ v) = 0 := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Quarter-turn rotation `iqRotJ` preserves the planar Euclidean dot product. -/
theorem dotProduct_iqRotJ_mulVec_iqRotJ (u v : Fin 2 → ℝ) :
    (iqRotJ *ᵥ u) ⬝ᵥ (iqRotJ *ᵥ v) = u ⬝ᵥ v := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- `iqEquiv` intertwines multiplication by `Complex.I` with left multiplication by `iqRotJ`. -/
theorem iqEquiv_I_mul (z : ℂ) : iqEquiv (Complex.I * z) = iqRotJ *ᵥ iqEquiv z := by
  ext i; fin_cases i <;> simp

/-- Real two-by-two similarity-rotation matrix pencil `a • 1 + b • iqRotJ` representing
multiplication by `a + i * b` in IQ coordinates. -/
def iqPencil (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := a • 1 + b • iqRotJ

/-- Definitional unfolding of `iqPencil`. -/
theorem iqPencil_def (a b : ℝ) : iqPencil a b = a • 1 + b • iqRotJ := by rfl

/-- With zero skew part `b = 0`, `iqPencil a 0` reduces to the scalar matrix `a • 1`. -/
@[simp]
theorem iqPencil_zero_right (a : ℝ) : iqPencil a 0 = a • 1 := by simp [iqPencil_def]

/-- At `(1, 0)`, `iqPencil 1 0` is the identity matrix. -/
theorem iqPencil_one_zero : iqPencil 1 0 = 1 := by simp

/-- Additive closure of `iqPencil`. -/
theorem iqPencil_add (a₁ b₁ a₂ b₂ : ℝ) :
    iqPencil a₁ b₁ + iqPencil a₂ b₂ = iqPencil (a₁ + a₂) (b₁ + b₂) := by
  rw [iqPencil_def, iqPencil_def, iqPencil_def, add_smul, add_smul]; abel

/-- Subtractive closure of `iqPencil`. -/
theorem iqPencil_sub (a₁ b₁ a₂ b₂ : ℝ) :
    iqPencil a₁ b₁ - iqPencil a₂ b₂ = iqPencil (a₁ - a₂) (b₁ - b₂) := by
  rw [iqPencil_def, iqPencil_def, iqPencil_def, sub_smul, sub_smul]; abel

/-- Scalar-multiplication closure of `iqPencil`. -/
theorem smul_iqPencil (c a b : ℝ) :
    c • iqPencil a b = iqPencil (c * a) (c * b) := by
  rw [iqPencil_def, iqPencil_def, smul_add, smul_smul, smul_smul]

/-- First coordinate of `iqPencil a b *ᵥ v`. -/
@[simp, grind =]
theorem mulVec_iqPencil_zero (a b : ℝ) (v : Fin 2 → ℝ) :
    (iqPencil a b *ᵥ v) 0 = a * v 0 - b * v 1 := by
  simp [iqPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring

/-- Second coordinate of `iqPencil a b *ᵥ v`. -/
@[simp, grind =]
theorem mulVec_iqPencil_one (a b : ℝ) (v : Fin 2 → ℝ) :
    (iqPencil a b *ᵥ v) 1 = a * v 1 + b * v 0 := by
  simp [iqPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Transpose of `iqPencil a b` negates the skew-symmetric coefficient `b`. -/
@[simp]
theorem transpose_iqPencil (a b : ℝ) : (iqPencil a b)ᵀ = iqPencil a (-b) := by
  rw [iqPencil_def, iqPencil_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, transpose_iqRotJ, smul_neg, neg_smul]

/-- Multiplicative closure of `iqPencil` mirroring complex multiplication
`(a + i b)(c + i d) = (a c - b d) + i (a d + b c)`. -/
theorem iqPencil_mul_iqPencil (a b c d : ℝ) :
    iqPencil a b * iqPencil c d = iqPencil (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iqPencil_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Conformal Gram identity `(iqPencil a b)ᵀ * iqPencil a b = (a ^ 2 + b ^ 2) • 1`. -/
theorem transpose_iqPencil_mul_self (a b : ℝ) :
    (iqPencil a b)ᵀ * iqPencil a b = (a ^ 2 + b ^ 2) • 1 := by
  rw [transpose_iqPencil, iqPencil_mul_iqPencil]
  have h1 : a * a - -b * b = a ^ 2 + b ^ 2 := by ring
  have h2 : a * b + -b * a = 0 := by ring
  rw [h1, h2, iqPencil_zero_right]

/-- Conformal scaling of the Euclidean dot product under `iqPencil a b`. -/
theorem dotProduct_iqPencil_mulVec (a b : ℝ) (u v : Fin 2 → ℝ) :
    (iqPencil a b *ᵥ u) ⬝ᵥ (iqPencil a b *ᵥ v) = (a ^ 2 + b ^ 2) * (u ⬝ᵥ v) := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Quadratic form identity `v ⬝ᵥ (iqPencil a b *ᵥ v) = a * (v ⬝ᵥ v)` showing that the skew part
`b • iqRotJ` contributes zero radial power. -/
theorem dotProduct_iqPencil_mulVec_self (a b : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (iqPencil a b *ᵥ v) = a * (v ⬝ᵥ v) := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Determinant `(iqPencil a b).det = a ^ 2 + b ^ 2`. -/
@[simp]
theorem det_iqPencil (a b : ℝ) : (iqPencil a b).det = a ^ 2 + b ^ 2 := by
  simp [iqPencil_def, Matrix.det_fin_two]; ring

/-- `iqPencil a b` is invertible if and only if `(a, b) ≠ (0, 0)`. -/
theorem isUnit_iqPencil_iff {a b : ℝ} :
    IsUnit (iqPencil a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_iqPencil, isUnit_iff_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hab; exact h (by simp [hab.1, hab.2])
  · rcases h with ha | hb <;> positivity

/-- Closed-form matrix inverse `(iqPencil a b)⁻¹ = (a ^ 2 + b ^ 2)⁻¹ • iqPencil a (-b)` whenever
`a ≠ 0 ∨ b ≠ 0`. -/
theorem inv_iqPencil {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    (iqPencil a b)⁻¹ = (a ^ 2 + b ^ 2)⁻¹ • iqPencil a (-b) := by
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases h with ha | hb <;> positivity
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, ← transpose_iqPencil, transpose_iqPencil_mul_self, smul_smul,
    inv_mul_cancel₀ hab, one_smul]

/-- **Ray identifiability of `iqPencil`**: evaluation at any single nonzero vector
`v : Fin 2 → ℝ` uniquely determines both pencil parameters `(a, b)`. -/
theorem iqPencil_eq_iff_of_mulVec_ne_zero {a₁ b₁ a₂ b₂ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    iqPencil a₁ b₁ *ᵥ v = iqPencil a₂ b₂ *ᵥ v ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hsub : iqPencil (a₁ - a₂) (b₁ - b₂) *ᵥ v = 0 := by
    rw [← iqPencil_sub, Matrix.sub_mulVec, sub_eq_zero]
    exact heq
  have hdot : ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) * (v ⬝ᵥ v) = 0 := by
    rw [← dotProduct_iqPencil_mulVec, hsub, zero_dotProduct]
  have hv_pos : 0 < v ⬝ᵥ v := by
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0
      apply hv
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    simp only [dotProduct, Fin.sum_univ_two]
    rcases hv01 with h0 | h1
    · have : 0 < v 0 * v 0 := mul_self_pos.mpr h0
      nlinarith [mul_self_nonneg (v 1)]
    · have : 0 < v 1 * v 1 := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg (v 0)]
  have hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = 0 :=
    (mul_eq_zero.mp hdot).resolve_right hv_pos.ne'
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Exact Schur stability criterion for `iqPencil`**: `iqPencil a b` is discrete-time
Schur stable if and only if `a ^ 2 + b ^ 2 < 1`. -/
theorem isSchurStable_iqPencil_iff (a b : ℝ) :
    (iqPencil a b).IsSchurStable ↔ a ^ 2 + b ^ 2 < 1 := by
  refine ⟨fun hS ↦ ?_, fun hlt ↦ ?_⟩
  · rw [Matrix.isSchurStable_iff] at hS
    have hdet_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) :=
      continuous_id.matrix_det
    have hlim := (hdet_cont.tendsto 0).comp hS
    have hdet0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by simp
    rw [hdet0] at hlim
    have hpow : Tendsto (fun k : ℕ ↦ (a ^ 2 + b ^ 2) ^ k) atTop (𝓝 0) :=
      hlim.congr fun k ↦ by simp [Matrix.det_pow]
    have hnorm := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow
    rwa [Real.norm_of_nonneg (by positivity)] at hnorm
  · rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    refine ⟨1, (1 - (a ^ 2 + b ^ 2)) • 1, Matrix.PosDef.one, ?_, ?_⟩
    · exact Matrix.PosDef.one.smul (sub_pos.mpr hlt)
    · rw [Matrix.steinLinearMap_apply, Matrix.mul_one, transpose_iqPencil_mul_self, sub_smul,
        one_smul]

/-- Exact planar rotation matrix `cos θ • 1 + sin θ • iqRotJ` through angle `θ`. -/
noncomputable def iqExactRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • 1 + Real.sin θ • iqRotJ

/-- Definitional unfolding of `iqExactRot`. -/
theorem iqExactRot_def (θ : ℝ) :
    iqExactRot θ = Real.cos θ • 1 + Real.sin θ • iqRotJ := by rfl

/-- Representation of `iqExactRot` inside `iqPencil`. -/
theorem iqExactRot_eq_iqPencil (θ : ℝ) :
    iqExactRot θ = iqPencil (Real.cos θ) (Real.sin θ) := by rfl

/-- Zero-angle exact rotation is the identity matrix. -/
@[simp]
theorem iqExactRot_zero : iqExactRot 0 = 1 := by simp [iqExactRot_def]

/-- Angle-addition group homomorphism `iqExactRot (θ₁ + θ₂) = iqExactRot θ₁ * iqExactRot θ₂`. -/
theorem iqExactRot_add (θ₁ θ₂ : ℝ) :
    iqExactRot (θ₁ + θ₂) = iqExactRot θ₁ * iqExactRot θ₂ := by
  rw [iqExactRot_eq_iqPencil, iqExactRot_eq_iqPencil, iqExactRot_eq_iqPencil,
    iqPencil_mul_iqPencil, Real.cos_add, Real.sin_add]
  congr 1; ring

/-- Transpose of `iqExactRot θ` equals rotation by `-θ`. -/
@[simp]
theorem transpose_iqExactRot (θ : ℝ) : (iqExactRot θ)ᵀ = iqExactRot (-θ) := by
  rw [iqExactRot_eq_iqPencil, transpose_iqPencil, iqExactRot_eq_iqPencil,
    Real.cos_neg, Real.sin_neg]

/-- Orthogonality `(iqExactRot θ)ᵀ * iqExactRot θ = 1`. -/
theorem transpose_mul_iqExactRot (θ : ℝ) : (iqExactRot θ)ᵀ * iqExactRot θ = 1 := by
  rw [iqExactRot_eq_iqPencil, transpose_iqPencil_mul_self, Real.cos_sq_add_sin_sq, one_smul]

/-- Unit determinant `(iqExactRot θ).det = 1`. -/
@[simp]
theorem det_iqExactRot (θ : ℝ) : (iqExactRot θ).det = 1 := by
  rw [iqExactRot_eq_iqPencil, det_iqPencil, Real.cos_sq_add_sin_sq]

/-- Every exact planar rotation matrix `iqExactRot θ` is invertible. -/
theorem isUnit_iqExactRot (θ : ℝ) : IsUnit (iqExactRot θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_iqExactRot]; exact isUnit_one

/-- Inverse of `iqExactRot θ` equals `iqExactRot (-θ)`. -/
@[simp]
theorem inv_iqExactRot (θ : ℝ) : (iqExactRot θ)⁻¹ = iqExactRot (-θ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← transpose_iqExactRot, transpose_mul_iqExactRot]

/-- `iqExactRot θ` preserves the Euclidean dot product on `Fin 2 → ℝ`. -/
theorem dotProduct_iqExactRot_mulVec (θ : ℝ) (u v : Fin 2 → ℝ) :
    (iqExactRot θ *ᵥ u) ⬝ᵥ (iqExactRot θ *ᵥ v) = u ⬝ᵥ v := by
  rw [iqExactRot_eq_iqPencil, dotProduct_iqPencil_mulVec, Real.cos_sq_add_sin_sq, one_mul]

/-- `iqEquiv` intertwines complex phase rotation `exp(i * θ) * z` with
`iqExactRot θ *ᵥ iqEquiv z`. -/
theorem iqEquiv_exp_I_mul (θ : ℝ) (z : ℂ) :
    iqEquiv (Complex.exp (Complex.I * ↑θ) * z) = iqExactRot θ *ᵥ iqEquiv z := by
  ext i
  fin_cases i <;>
    simp [iqExactRot_eq_iqPencil, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- First-order small-angle planar rotation matrix `R(θ) = I + θ J`. -/
def iqSmallAngleRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1 + θ • iqRotJ

/-- Definitional unfolding of `iqSmallAngleRot`. -/
theorem iqSmallAngleRot_def (θ : ℝ) : iqSmallAngleRot θ = 1 + θ • iqRotJ := by rfl

/-- Representation of `iqSmallAngleRot` as `iqPencil 1 θ`. -/
theorem iqSmallAngleRot_eq_iqPencil (θ : ℝ) : iqSmallAngleRot θ = iqPencil 1 θ := by
  rw [iqSmallAngleRot_def, iqPencil_def, one_smul]

/-- At `θ = 0`, `iqSmallAngleRot 0` is the identity matrix. -/
@[simp]
theorem iqSmallAngleRot_zero : iqSmallAngleRot 0 = 1 := by simp [iqSmallAngleRot_def]

/-- Transpose `(iqSmallAngleRot θ)ᵀ = iqSmallAngleRot (-θ)`. -/
@[simp]
theorem transpose_iqSmallAngleRot (θ : ℝ) :
    (iqSmallAngleRot θ)ᵀ = iqSmallAngleRot (-θ) := by
  rw [iqSmallAngleRot_eq_iqPencil, transpose_iqPencil, ← iqSmallAngleRot_eq_iqPencil]

/-- Gram identity `(iqSmallAngleRot θ)ᵀ * iqSmallAngleRot θ = (1 + θ ^ 2) • 1`. -/
theorem transpose_mul_iqSmallAngleRot (θ : ℝ) :
    (iqSmallAngleRot θ)ᵀ * iqSmallAngleRot θ = (1 + θ ^ 2) • 1 := by
  rw [iqSmallAngleRot_eq_iqPencil, transpose_iqPencil_mul_self, one_pow]

/-- Determinant `(iqSmallAngleRot θ).det = 1 + θ ^ 2`. -/
@[simp]
theorem det_iqSmallAngleRot (θ : ℝ) : (iqSmallAngleRot θ).det = 1 + θ ^ 2 := by
  rw [iqSmallAngleRot_eq_iqPencil, det_iqPencil, one_pow]

/-- Strict positivity `0 < (iqSmallAngleRot θ).det` for every real angle `θ`. -/
theorem det_iqSmallAngleRot_pos (θ : ℝ) : 0 < (iqSmallAngleRot θ).det := by
  rw [det_iqSmallAngleRot]; positivity

/-- Nonsingularity of `iqSmallAngleRot θ` for every `θ : ℝ`. -/
theorem isUnit_iqSmallAngleRot (θ : ℝ) : IsUnit (iqSmallAngleRot θ) := by
  rw [iqSmallAngleRot_eq_iqPencil, isUnit_iqPencil_iff]; exact Or.inl one_ne_zero

/-- Closed-form inverse `(iqSmallAngleRot θ)⁻¹ = (1 + θ ^ 2)⁻¹ • iqSmallAngleRot (-θ)`. -/
theorem inv_iqSmallAngleRot (θ : ℝ) :
    (iqSmallAngleRot θ)⁻¹ = (1 + θ ^ 2)⁻¹ • iqSmallAngleRot (-θ) := by
  rw [iqSmallAngleRot_eq_iqPencil, inv_iqPencil (Or.inl one_ne_zero), one_pow,
    ← iqSmallAngleRot_eq_iqPencil]

/-- Entrywise derivative of `iqExactRot` at `θ = 0` equals the quarter-turn generator `iqRotJ`. -/
theorem hasDerivAt_iqExactRot_zero (i j : Fin 2) :
    HasDerivAt (fun θ ↦ iqExactRot θ i j) (iqRotJ i j) 0 := by
  have hcos : HasDerivAt (fun θ ↦ Real.cos θ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
    simpa [Real.sin_zero] using
      (Real.hasDerivAt_cos 0).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  have hsin : HasDerivAt (fun θ ↦ Real.sin θ * iqRotJ i j) (1 * iqRotJ i j) 0 := by
    simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).mul_const (iqRotJ i j)
  have hsum := hcos.fun_add hsin
  simp only [zero_mul, one_mul, zero_add] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp [iqExactRot_def])

/-- Entrywise first-order Taylor expansion identifying `iqSmallAngleRot θ` with the tangent
linearization of `iqExactRot` at `θ = 0`. -/
theorem iqSmallAngleRot_apply_eq_taylor (θ : ℝ) (i j : Fin 2) :
    iqSmallAngleRot θ i j = iqExactRot 0 i j + θ * deriv (fun s ↦ iqExactRot s i j) 0 := by
  rw [(hasDerivAt_iqExactRot_zero i j).deriv, iqExactRot_zero, iqSmallAngleRot_def]
  simp

/-- Exact squared Euclidean norm of the small-angle rotation error
`(iqExactRot θ - iqSmallAngleRot θ) *ᵥ v`. -/
theorem dotProduct_sub_iqSmallAngleRot_self (θ : ℝ) (v : Fin 2 → ℝ) :
    ((iqExactRot θ - iqSmallAngleRot θ) *ᵥ v) ⬝ᵥ ((iqExactRot θ - iqSmallAngleRot θ) *ᵥ v) =
      ((Real.cos θ - 1) ^ 2 + (Real.sin θ - θ) ^ 2) * (v ⬝ᵥ v) := by
  rw [iqExactRot_eq_iqPencil, iqSmallAngleRot_eq_iqPencil, iqPencil_sub,
    dotProduct_iqPencil_mulVec]

/-! ### Continuous-time IQ cavity state, control, and measurement matrices -/

/-- Continuous-time IQ cavity state matrix `A = Δω • iqRotJ - ωHalf • 1`. -/
def cavityStateMat (ωHalf Δω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Δω • iqRotJ - ωHalf • 1

/-- Definitional unfolding of `cavityStateMat`. -/
theorem cavityStateMat_def (ωHalf Δω : ℝ) :
    cavityStateMat ωHalf Δω = Δω • iqRotJ - ωHalf • 1 := by rfl

/-- Representation of `cavityStateMat` as `iqPencil (-ωHalf) Δω`. -/
theorem cavityStateMat_eq_iqPencil (ωHalf Δω : ℝ) :
    cavityStateMat ωHalf Δω = iqPencil (-ωHalf) Δω := by
  rw [cavityStateMat_def, iqPencil_def, neg_smul, sub_eq_neg_add, add_comm]

/-- Determinant `(cavityStateMat ωHalf Δω).det = ωHalf ^ 2 + Δω ^ 2`. -/
@[simp]
theorem det_cavityStateMat (ωHalf Δω : ℝ) :
    (cavityStateMat ωHalf Δω).det = ωHalf ^ 2 + Δω ^ 2 := by
  rw [cavityStateMat_eq_iqPencil, det_iqPencil, neg_sq]

/-- Quadratic dissipation identity `v ⬝ᵥ (cavityStateMat ωHalf Δω *ᵥ v) = -ωHalf * (v ⬝ᵥ v)`,
independent of the detuning `Δω`. -/
theorem dotProduct_cavityStateMat_mulVec_self (ωHalf Δω : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (cavityStateMat ωHalf Δω *ᵥ v) = -ωHalf * (v ⬝ᵥ v) := by
  rw [cavityStateMat_eq_iqPencil, dotProduct_iqPencil_mulVec_self]

/-- `iqEquiv` intertwines multiplication by `-ωHalf + i * Δω` with `cavityStateMat ωHalf Δω`. -/
theorem iqEquiv_neg_add_I_mul (ωHalf Δω : ℝ) (z : ℂ) :
    iqEquiv ((-↑ωHalf + Complex.I * ↑Δω) * z) = cavityStateMat ωHalf Δω *ᵥ iqEquiv z := by
  ext i; fin_cases i <;> simp [cavityStateMat_eq_iqPencil]

/-- Continuous-time IQ cavity control matrix `B = ωHalf • iqSmallAngleRot φFwd` under small-angle
forward phase drift `φFwd`. -/
def cavityControlMat (ωHalf φFwd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ωHalf • iqSmallAngleRot φFwd

/-- Definitional unfolding of `cavityControlMat`. -/
theorem cavityControlMat_def (ωHalf φFwd : ℝ) :
    cavityControlMat ωHalf φFwd = ωHalf • iqSmallAngleRot φFwd := by rfl

/-- Representation of `cavityControlMat` as `iqPencil ωHalf (ωHalf * φFwd)`. -/
theorem cavityControlMat_eq_iqPencil (ωHalf φFwd : ℝ) :
    cavityControlMat ωHalf φFwd = iqPencil ωHalf (ωHalf * φFwd) := by
  rw [cavityControlMat_def, iqSmallAngleRot_eq_iqPencil, smul_iqPencil, mul_one]

/-- Determinant `(cavityControlMat ωHalf φFwd).det = ωHalf ^ 2 * (1 + φFwd ^ 2)`. -/
@[simp]
theorem det_cavityControlMat (ωHalf φFwd : ℝ) :
    (cavityControlMat ωHalf φFwd).det = ωHalf ^ 2 * (1 + φFwd ^ 2) := by
  rw [cavityControlMat_eq_iqPencil, det_iqPencil]; ring

/-- `cavityControlMat ωHalf φFwd` is invertible if and only if `ωHalf ≠ 0`. -/
theorem isUnit_cavityControlMat_iff {ωHalf φFwd : ℝ} :
    IsUnit (cavityControlMat ωHalf φFwd) ↔ ωHalf ≠ 0 := by
  rw [cavityControlMat_eq_iqPencil, isUnit_iqPencil_iff]
  exact ⟨fun h ↦ h.elim id fun hmul ↦ left_ne_zero_of_mul hmul, Or.inl⟩

/-- Closed-form inverse of `cavityControlMat ωHalf φFwd` for nonzero half-bandwidth `ωHalf ≠ 0`. -/
theorem inv_cavityControlMat {ωHalf : ℝ} (hω : ωHalf ≠ 0) (φFwd : ℝ) :
    (cavityControlMat ωHalf φFwd)⁻¹ =
      (ωHalf * (1 + φFwd ^ 2))⁻¹ • iqSmallAngleRot (-φFwd) := by
  have hden : ωHalf * (1 + φFwd ^ 2) ≠ 0 := mul_ne_zero hω (by positivity)
  refine Matrix.inv_eq_left_inv ?_
  rw [cavityControlMat_def, Matrix.smul_mul, Matrix.mul_smul, ← transpose_iqSmallAngleRot,
    transpose_mul_iqSmallAngleRot, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden,
    one_smul]

/-- Continuous-time and discrete-time IQ pickup measurement matrix `C = iqSmallAngleRot φRec`
under small-angle receiver phase drift `φRec`. -/
def cavityMeasMat (φRec : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := iqSmallAngleRot φRec

/-- Definitional unfolding of `cavityMeasMat`. -/
theorem cavityMeasMat_def (φRec : ℝ) : cavityMeasMat φRec = iqSmallAngleRot φRec := by rfl

/-- Nonsingularity of `cavityMeasMat φRec` for every real receiver phase angle `φRec`. -/
theorem isUnit_cavityMeasMat (φRec : ℝ) : IsUnit (cavityMeasMat φRec) :=
  isUnit_iqSmallAngleRot φRec

/-- Closed-form inverse `(cavityMeasMat φRec)⁻¹ = (1 + φRec ^ 2)⁻¹ • iqSmallAngleRot (-φRec)`. -/
theorem inv_cavityMeasMat (φRec : ℝ) :
    (cavityMeasMat φRec)⁻¹ = (1 + φRec ^ 2)⁻¹ • iqSmallAngleRot (-φRec) :=
  inv_iqSmallAngleRot φRec

/-! ### Continuous-time IQ trajectories, complex equivalence, and Lyapunov energy decay -/

/-- Predicate stating that `x : ℝ → Fin 2 → ℝ` is a classical solution on `ℝ` of the linear
time-varying IQ baseband state equation `x'(t) = A(t) x(t) + B(t) u(t) + d(t)`. -/
def IsContBasebandSol (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u d x : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t + d t) t

/-- Definitional unfolding of `IsContBasebandSol`. -/
theorem isContBasebandSol_def (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u d x : ℝ → Fin 2 → ℝ) :
    IsContBasebandSol A B u d x =
      ∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t + d t) t := by rfl

/-- Pointwise derivative characterization of `IsContBasebandSol`. -/
@[simp, grind =]
theorem isContBasebandSol_iff {A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {u d x : ℝ → Fin 2 → ℝ} :
    IsContBasebandSol A B u d x ↔
      ∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t + d t) t :=
  Iff.rfl

/-- **Exact complex-to-IQ continuous-time equivalence**: `Vcav` solves the rotating-frame complex
envelope ODE with forward-rotated drive `forwardEnvelope (φFwd t) (V t)` if and only if
`t ↦ iqEquiv (Vcav t)` solves the real IQ state-space ODE with state matrix
`cavityStateMat ωHalf (Δω t)` and exact rotation control matrix `ωHalf • iqExactRot (φFwd t)`. -/
theorem isComplexBasebandSol_iff_isContBasebandSol (ωHalf : ℝ) (Δω φFwd : ℝ → ℝ)
    (V d Vcav : ℝ → ℂ) :
    IsComplexBasebandSol ωHalf Δω (fun t ↦ forwardEnvelope (φFwd t) (V t)) d Vcav ↔
      IsContBasebandSol
        (fun t ↦ cavityStateMat ωHalf (Δω t))
        (fun t ↦ ωHalf • iqExactRot (φFwd t))
        (fun t ↦ iqEquiv (V t))
        (fun t ↦ iqEquiv (d t))
        (fun t ↦ iqEquiv (Vcav t)) := by
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := iqEquiv.toContinuousLinearEquiv
  have he : ∀ z : ℂ, e z = iqEquiv z := fun _ ↦ rfl
  rw [isComplexBasebandSol_iff, isContBasebandSol_iff]
  refine forall_congr' fun t ↦ ?_
  have hrhs :
      e (complexBasebandRhs ωHalf (Δω t) (forwardEnvelope (φFwd t) (V t)) (d t) (Vcav t)) =
        cavityStateMat ωHalf (Δω t) *ᵥ iqEquiv (Vcav t) +
          (ωHalf • iqExactRot (φFwd t)) *ᵥ iqEquiv (V t) +
          iqEquiv (d t) := by
    rw [he, complexBasebandRhs_def, map_add, map_add, iqEquiv_neg_add_I_mul, forwardEnvelope_def]
    have hsmul : (↑ωHalf : ℂ) * (Complex.exp (Complex.I * ↑(φFwd t)) * V t) =
        ωHalf • (Complex.exp (Complex.I * ↑(φFwd t)) * V t) := by
      rw [Complex.real_smul]
    rw [hsmul, map_smul, iqEquiv_exp_I_mul, Matrix.smul_mulVec]
  rw [← hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (e.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  · have hback := e.symm.hasFDerivAt.comp_hasDerivAt t h
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hback
    exact hback.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (e.symm_apply_apply (Vcav s)).symm)

/-- Along any unforced, disturbance-free trajectory of `cavityStateMat ωHalf (Δω t)` with arbitrary
time-varying detuning `Δω : ℝ → ℝ`, the squared Euclidean norm `x s ⬝ᵥ x s` has instantaneous time
derivative `-2 * ωHalf * (x t ⬝ᵥ x t)`. -/
theorem hasDerivAt_normSq_of_isContBasebandSol_hom {ωHalf : ℝ} {Δω : ℝ → ℝ}
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsContBasebandSol (fun t ↦ cavityStateMat ωHalf (Δω t)) B 0 0 x) (t : ℝ) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ x s) (-2 * ωHalf * (x t ⬝ᵥ x t)) t := by
  have hxt := isContBasebandSol_iff.mp hx t
  simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero] at hxt
  have hpi := hasDerivAt_pi.mp hxt
  have h0 := (hpi 0).fun_mul (hpi 0)
  have h1 := (hpi 1).fun_mul (hpi 1)
  have hsum := h0.fun_add h1
  have hval :
      (cavityStateMat ωHalf (Δω t) *ᵥ x t) 0 * x t 0 +
        x t 0 * (cavityStateMat ωHalf (Δω t) *ᵥ x t) 0 +
        ((cavityStateMat ωHalf (Δω t) *ᵥ x t) 1 * x t 1 +
          x t 1 * (cavityStateMat ωHalf (Δω t) *ᵥ x t) 1) =
        -2 * ωHalf * (x t ⬝ᵥ x t) := by
    have hdot := dotProduct_cavityStateMat_mulVec_self ωHalf (Δω t) (x t)
    simp only [dotProduct, Fin.sum_univ_two] at hdot ⊢
    linarith
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [dotProduct, Fin.sum_univ_two])

/-- **Exact exponential cavity energy law under arbitrary time-varying detuning**: along any
unforced, disturbance-free trajectory of `cavityStateMat ωHalf (Δω t)`, the squared field amplitude
evolves as `x t ⬝ᵥ x t = exp(-2 * ωHalf * t) * (x 0 ⬝ᵥ x 0)` for all `t : ℝ`. -/
theorem dotProduct_self_eq_exp_of_isContBasebandSol_hom {ωHalf : ℝ} {Δω : ℝ → ℝ}
    {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsContBasebandSol (fun t ↦ cavityStateMat ωHalf (Δω t)) B 0 0 x) (t : ℝ) :
    x t ⬝ᵥ x t = Real.exp (-2 * ωHalf * t) * (x 0 ⬝ᵥ x 0) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * ωHalf * s) * (x s ⬝ᵥ x s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * ωHalf * r))
        (Real.exp (2 * ωHalf * s) * (2 * ωHalf * 1)) s :=
      ((hasDerivAt_id s).const_mul (2 * ωHalf)).exp
    have hnorm := hasDerivAt_normSq_of_isContBasebandSol_hom hx s
    have hprod := hexp.fun_mul hnorm
    have hzero :
        Real.exp (2 * ωHalf * s) * (2 * ωHalf * 1) * (x s ⬝ᵥ x s) +
          Real.exp (2 * ωHalf * s) * (-2 * ωHalf * (x s ⬝ᵥ x s)) = 0 := by ring
    rwa [hzero] at hprod
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = x 0 ⬝ᵥ x 0 := by simp [g]
  rw [hg0] at hconst
  calc x t ⬝ᵥ x t
      = (Real.exp (-2 * ωHalf * t) * Real.exp (2 * ωHalf * t)) * (x t ⬝ᵥ x t) := by
          rw [← Real.exp_add]
          have : -2 * ωHalf * t + 2 * ωHalf * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ = Real.exp (-2 * ωHalf * t) * g t := by dsimp [g]; ring
    _ = Real.exp (-2 * ωHalf * t) * (x 0 ⬝ᵥ x 0) := by rw [hconst]

/-! ### Forward-Euler discrete-time baseband model -/

/-- Forward-Euler discrete-time state transition matrix
`A_k = 1 + Ts • cavityStateMat ωHalf Δω` with sampling period `Ts`. -/
def eulerStateMat (Ts ωHalf Δω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1 + Ts • cavityStateMat ωHalf Δω

/-- Definitional unfolding of `eulerStateMat`. -/
theorem eulerStateMat_def (Ts ωHalf Δω : ℝ) :
    eulerStateMat Ts ωHalf Δω = 1 + Ts • cavityStateMat ωHalf Δω := by rfl

/-- Representation of `eulerStateMat` inside `iqPencil` as
`iqPencil (1 - Ts * ωHalf) (Ts * Δω)`. -/
theorem eulerStateMat_eq_iqPencil (Ts ωHalf Δω : ℝ) :
    eulerStateMat Ts ωHalf Δω = iqPencil (1 - Ts * ωHalf) (Ts * Δω) := by
  rw [eulerStateMat_def, cavityStateMat_eq_iqPencil, iqPencil_one_zero.symm, smul_iqPencil,
    iqPencil_add]
  congr 1 <;> ring

/-- Determinant `(eulerStateMat Ts ωHalf Δω).det = (1 - Ts * ωHalf) ^ 2 + (Ts * Δω) ^ 2`. -/
@[simp]
theorem det_eulerStateMat (Ts ωHalf Δω : ℝ) :
    (eulerStateMat Ts ωHalf Δω).det = (1 - Ts * ωHalf) ^ 2 + (Ts * Δω) ^ 2 := by
  rw [eulerStateMat_eq_iqPencil, det_iqPencil]

/-- **Exact Schur stability region of `eulerStateMat`**: the forward-Euler cavity matrix is
Schur stable if and only if `(1 - Ts * ωHalf) ^ 2 + (Ts * Δω) ^ 2 < 1`. -/
theorem isSchurStable_eulerStateMat_iff (Ts ωHalf Δω : ℝ) :
    (eulerStateMat Ts ωHalf Δω).IsSchurStable ↔
      (1 - Ts * ωHalf) ^ 2 + (Ts * Δω) ^ 2 < 1 := by
  rw [eulerStateMat_eq_iqPencil, isSchurStable_iqPencil_iff]

/-- Forward-Euler discrete-time control input matrix `B_k = Ts • cavityControlMat ωHalf φFwd`. -/
def eulerControlMat (Ts ωHalf φFwd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Ts • cavityControlMat ωHalf φFwd

/-- Definitional unfolding of `eulerControlMat`. -/
theorem eulerControlMat_def (Ts ωHalf φFwd : ℝ) :
    eulerControlMat Ts ωHalf φFwd = Ts • cavityControlMat ωHalf φFwd := by rfl

/-- Determinant `(eulerControlMat Ts ωHalf φFwd).det = (Ts * ωHalf) ^ 2 * (1 + φFwd ^ 2)`. -/
@[simp]
theorem det_eulerControlMat (Ts ωHalf φFwd : ℝ) :
    (eulerControlMat Ts ωHalf φFwd).det = (Ts * ωHalf) ^ 2 * (1 + φFwd ^ 2) := by
  rw [eulerControlMat_def, Matrix.det_smul, Fintype.card_fin, det_cavityControlMat]; ring

/-- `eulerControlMat Ts ωHalf φFwd` is invertible if and only if both `Ts ≠ 0` and `ωHalf ≠ 0`. -/
theorem isUnit_eulerControlMat_iff {Ts ωHalf φFwd : ℝ} :
    IsUnit (eulerControlMat Ts ωHalf φFwd) ↔ Ts ≠ 0 ∧ ωHalf ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eulerControlMat, isUnit_iff_ne_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hTs, hω⟩ ↦ ?_⟩
  · have hprod : Ts * ωHalf ≠ 0 := fun h0 ↦ h (by simp [h0])
    exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩
  · exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hTs hω)) (by positivity)

/-- Closed-form inverse of `eulerControlMat Ts ωHalf φFwd` when `Ts ≠ 0` and `ωHalf ≠ 0`. -/
theorem inv_eulerControlMat {Ts ωHalf : ℝ} (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0) (φFwd : ℝ) :
    (eulerControlMat Ts ωHalf φFwd)⁻¹ =
      (Ts * ωHalf * (1 + φFwd ^ 2))⁻¹ • iqSmallAngleRot (-φFwd) := by
  have hden : Ts * ωHalf * (1 + φFwd ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hTs hω) (by positivity)
  refine Matrix.inv_eq_left_inv ?_
  rw [eulerControlMat_def, cavityControlMat_def, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← transpose_iqSmallAngleRot, transpose_mul_iqSmallAngleRot, smul_smul, smul_smul]
  have h1 : (Ts * ωHalf * (1 + φFwd ^ 2))⁻¹ * ((Ts * ωHalf) * (1 + φFwd ^ 2)) = 1 :=
    inv_mul_cancel₀ hden
  have h2 : (Ts * ωHalf * (1 + φFwd ^ 2))⁻¹ * (Ts * ωHalf) * (1 + φFwd ^ 2) = 1 := by
    rwa [mul_assoc]
  rw [h2, one_smul]

/-- One-step discrete-time IQ cavity state transition `A_k x_k + B_k u_k + d_k`. -/
def discreteBasebandStep (Ak Bk : Matrix (Fin 2) (Fin 2) ℝ) (xk uk dk : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Ak *ᵥ xk + Bk *ᵥ uk + dk

/-- Curried definitional identity for `discreteBasebandStep`. -/
theorem discreteBasebandStep_def (Ak Bk : Matrix (Fin 2) (Fin 2) ℝ) :
    discreteBasebandStep Ak Bk = fun xk uk dk ↦ Ak *ᵥ xk + Bk *ᵥ uk + dk := by rfl

/-- Evaluation formula for `discreteBasebandStep`. -/
@[simp, grind =]
theorem discreteBasebandStep_apply (Ak Bk : Matrix (Fin 2) (Fin 2) ℝ) (xk uk dk : Fin 2 → ℝ) :
    discreteBasebandStep Ak Bk xk uk dk = Ak *ᵥ xk + Bk *ᵥ uk + dk := by rfl

/-- Discrete-time IQ pickup measurement readout `C_k x_k + ν_k`. -/
def discreteBasebandOutput (Ck : Matrix (Fin 2) (Fin 2) ℝ) (xk νk : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Ck *ᵥ xk + νk

/-- Curried definitional identity for `discreteBasebandOutput`. -/
theorem discreteBasebandOutput_def (Ck : Matrix (Fin 2) (Fin 2) ℝ) :
    discreteBasebandOutput Ck = fun xk νk ↦ Ck *ᵥ xk + νk := by rfl

/-- Evaluation formula for `discreteBasebandOutput`. -/
@[simp, grind =]
theorem discreteBasebandOutput_apply (Ck : Matrix (Fin 2) (Fin 2) ℝ) (xk νk : Fin 2 → ℝ) :
    discreteBasebandOutput Ck xk νk = Ck *ᵥ xk + νk := by rfl

/-- Discrete-time IQ cavity state trajectory rolled out from initial state `x₀` under time-varying
matrices `A, B`, additive disturbance sequence `d`, and control input sequence `u`. -/
def discreteBasebandTrajectory (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (d : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  Dynamics.stateRollout (fun k xk uk ↦ discreteBasebandStep (A k) (B k) xk uk (d k)) x₀ u

/-- Definitional unfolding of `discreteBasebandTrajectory` via `PaperLib.Dynamics.stateRollout`. -/
theorem discreteBasebandTrajectory_def (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (d : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    discreteBasebandTrajectory A B d x₀ u =
      Dynamics.stateRollout (fun k xk uk ↦ discreteBasebandStep (A k) (B k) xk uk (d k)) x₀ u :=
  by rfl

/-- Initial state `discreteBasebandTrajectory A B d x₀ u 0 = x₀`. -/
@[simp, grind =]
theorem discreteBasebandTrajectory_zero (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (d : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    discreteBasebandTrajectory A B d x₀ u 0 = x₀ := by rfl

/-- One-step recurrence of `discreteBasebandTrajectory`. -/
@[simp, grind =]
theorem discreteBasebandTrajectory_succ (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (d : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) (k : ℕ) :
    discreteBasebandTrajectory A B d x₀ u (k + 1) =
      discreteBasebandStep (A k) (B k) (discreteBasebandTrajectory A B d x₀ u k) (u k) (d k) :=
    by rfl

/-- For constant `(A, B)` and zero additive disturbance `d = 0`, `discreteBasebandTrajectory`
agrees with the linear trajectory `Matrix.controlTrajectory A B x₀ u`. -/
theorem discreteBasebandTrajectory_const_zero_disturbance (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 2 → ℝ) :
    discreteBasebandTrajectory (fun _ ↦ A) (fun _ ↦ B) 0 x₀ u =
      Matrix.controlTrajectory A B x₀ u := by
  rw [discreteBasebandTrajectory_def, ← Dynamics.stateRollout_linear_eq_controlTrajectory]
  congr 1; ext k xk uk; simp

/-! ### 4. Physical LANSCE 805 MHz side-coupled cavity parameters -/

/-- Digital LLRF sampling period `T_s = 10⁻⁶` s (`1 μs`) for the LANSCE 805 MHz cavity model. -/
noncomputable def lansceSamplingPeriod : ℝ := 1e-6

/-- Definitional unfolding of `lansceSamplingPeriod`. -/
theorem lansceSamplingPeriod_def : lansceSamplingPeriod = 1e-6 := by rfl

/-- Strict positivity of `lansceSamplingPeriod`. -/
theorem lansceSamplingPeriod_pos : 0 < lansceSamplingPeriod := by
  rw [lansceSamplingPeriod_def]; norm_num

/-- Loaded quality factor `Q_L = 1.61 × 10⁴` for the LANSCE 805 MHz side-coupled cavity. -/
noncomputable def lansceLoadedQ : ℝ := 1.61e4

/-- Definitional unfolding of `lansceLoadedQ`. -/
theorem lansceLoadedQ_def : lansceLoadedQ = 1.61e4 := by rfl

/-- Strict positivity of `lansceLoadedQ`. -/
theorem lansceLoadedQ_pos : 0 < lansceLoadedQ := by
  rw [lansceLoadedQ_def]; norm_num

/-- Nominal resonant angular frequency `ω₀ = 2π × 805 × 10⁶` rad/s of the LANSCE 805 MHz
side-coupled cavity. -/
noncomputable def lansceNominalOmega0 : ℝ := 2 * Real.pi * 805e6

/-- Definitional unfolding of `lansceNominalOmega0`. -/
theorem lansceNominalOmega0_def : lansceNominalOmega0 = 2 * Real.pi * 805e6 := by rfl

/-- Strict positivity of `lansceNominalOmega0`. -/
theorem lansceNominalOmega0_pos : 0 < lansceNominalOmega0 := by
  rw [lansceNominalOmega0_def]; positivity

/-- Loaded cavity half-bandwidth `ω_{1/2} = ω₀ / (2 Q_L)` for the LANSCE 805 MHz cavity. -/
noncomputable def lansceHalfBandwidth : ℝ :=
  loadedHalfBandwidth lansceNominalOmega0 lansceLoadedQ

/-- Definitional unfolding of `lansceHalfBandwidth`. -/
theorem lansceHalfBandwidth_def :
    lansceHalfBandwidth = loadedHalfBandwidth lansceNominalOmega0 lansceLoadedQ := by rfl

/-- Exact evaluation `lansceHalfBandwidth = 50000 * Real.pi` rad/s (`25 kHz` half-bandwidth). -/
theorem lansceHalfBandwidth_eq : lansceHalfBandwidth = 50000 * Real.pi := by
  rw [lansceHalfBandwidth_def, loadedHalfBandwidth_def, lansceNominalOmega0_def, lansceLoadedQ_def]
  ring

/-- Strict positivity of `lansceHalfBandwidth`. -/
theorem lansceHalfBandwidth_pos : 0 < lansceHalfBandwidth :=
  loadedHalfBandwidth_pos lansceNominalOmega0_pos lansceLoadedQ_pos

/-- Nonsingularity of the forward-Euler control matrix `eulerControlMat` at the LANSCE 805 MHz
system parameters for every forward-chain phase drift `φFwd : ℝ`. -/
theorem isUnit_eulerControlMat_lansce (φFwd : ℝ) :
    IsUnit (eulerControlMat lansceSamplingPeriod lansceHalfBandwidth φFwd) :=
  isUnit_eulerControlMat_iff.mpr ⟨lansceSamplingPeriod_pos.ne', lansceHalfBandwidth_pos.ne'⟩

/-- Schur stability of the forward-Euler LANSCE 805 MHz cavity state matrix across the detuning
range `|Δω| ≤ 10⁵` rad/s. -/
theorem isSchurStable_eulerStateMat_lansce {Δω : ℝ} (hΔω : |Δω| ≤ 1e5) :
    (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω).IsSchurStable := by
  rw [isSchurStable_eulerStateMat_iff, lansceSamplingPeriod_def, lansceHalfBandwidth_eq]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsq : Δω ^ 2 ≤ (1e5 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg Δω]
  nlinarith

end Papers.arxiv_2604_00340
