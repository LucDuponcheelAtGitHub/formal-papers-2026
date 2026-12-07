module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Spinful Pauli Algebra and Gauge Link Matrices

This module formalizes the Pauli-matrix identities, spinful link matrices `T_μ(θ) = exp(i θ σ_μ)`,
Euler expansions, unitarity/unimodularity properties, commutators, and complex gauge composition
law from Section III of Ghaemi-Dizicheh, Dehdashti, and Nötzel, *Transport in spinful
non-Hermitian gauge lattices* (`arXiv:2610.40317v2`), using standard Lean axioms.

## Main definitions and results

* `SpinAxis`, `SpinAxis.toFin3`, `SpinAxis.unitVec`, `SpinAxis.unitVecC`, `spinLeviCivita`:
  Cartesian spin axes `x, y, z` and orthonormal basis vectors in `ℝ³` and `ℂ³`.
* `pauliMat`, `pauliVec`, `onsiteMatrix`, `onsiteMatrixReal`: Pauli algebra built on
  `TauCeti.pauli`, including `pauliVec_mul_pauliVec`, `pauliVec_sq`, and
  `det_smul_one_add_smul_pauliVec`.
* `pauliExp`, `gaugeMatrix`: spinful link matrices `T_μ(θ) = exp(i θ σ_μ)`, Euler formula
  `gaugeMatrix_eq_cos_add_sin`, unimodularity `det_gaugeMatrix`, inverse `gaugeMatrix_inv`,
  `U(2)`/`SU(2)` membership for real `θ` (`gaugeMatrix_mem_specialUnitaryGroup`), commutator
  `gaugeMatrix_comm_leviCivita`, and non-commutativity criterion `not_commute_of_ne_axis`.
* `compCos`, `compAxisVec`: the complex gauge composition law `gaugeMatrix_mul_gaugeMatrix_vec`,
  `compCos_sq_add_dot_compAxisVec`, `gaugeMatrix_mul_gaugeMatrix_exp`, and the `T_μ⁻¹(θ) T_ν(φ)`
  composition law `gaugeMatrix_inv_mul_gaugeMatrix_exp`.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex
open scoped ComplexConjugate

/-! ### Spin axes and Pauli matrices -/

/-- The three Cartesian spin axes `x`, `y`, `z`. -/
inductive SpinAxis
  | x
  | y
  | z
  deriving DecidableEq, Repr

namespace SpinAxis

/-- Embed `SpinAxis` into `Fin 3`. -/
def toFin3 : SpinAxis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

/-- Project `Fin 3` to `SpinAxis`. -/
def ofFin3 : Fin 3 → SpinAxis
  | 0 => .x
  | 1 => .y
  | 2 => .z

/-- Equivalence between `SpinAxis` and `Fin 3`. -/
def equivFin3 : SpinAxis ≃ Fin 3 where
  toFun := toFin3
  invFun := ofFin3
  left_inv a := by cases a <;> unfold toFin3 ofFin3 <;> rfl
  right_inv i := by fin_cases i <;> unfold toFin3 ofFin3 <;> rfl

instance : Fintype SpinAxis :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Definitional equation for `SpinAxis.toFin3`. -/
theorem toFin3_def :
    toFin3 = fun μ : SpinAxis => match μ with | .x => 0 | .y => 1 | .z => 2 := by
  funext μ
  cases μ <;> unfold toFin3 <;> rfl

@[simp] theorem toFin3_x : toFin3 .x = 0 := by unfold toFin3; rfl
@[simp] theorem toFin3_y : toFin3 .y = 1 := by unfold toFin3; rfl
@[simp] theorem toFin3_z : toFin3 .z = 2 := by unfold toFin3; rfl

/-- `SpinAxis.toFin3` is injective. -/
theorem toFin3_injective : Function.Injective toFin3 :=
  equivFin3.injective

@[simp]
theorem toFin3_inj {μ ν : SpinAxis} : μ.toFin3 = ν.toFin3 ↔ μ = ν :=
  toFin3_injective.eq_iff

/-- Real Cartesian unit vector `e_μ ∈ ℝ³`. -/
def unitVec (μ : SpinAxis) : Fin 3 → ℝ :=
  Pi.single μ.toFin3 1

/-- Definitional equation for `SpinAxis.unitVec`. -/
theorem unitVec_def : unitVec = fun μ : SpinAxis => Pi.single μ.toFin3 (1 : ℝ) := by
  unfold unitVec; rfl

/-- Explicit `Pi.single` formula for `SpinAxis.unitVec`. -/
theorem unitVec_eq (μ : SpinAxis) : μ.unitVec = Pi.single μ.toFin3 1 := by
  unfold unitVec; rfl

@[simp]
theorem unitVec_apply (μ : SpinAxis) (i : Fin 3) :
    μ.unitVec i = if i = μ.toFin3 then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- Complexified Cartesian unit vector `e_μ ∈ ℂ³`. -/
def unitVecC (μ : SpinAxis) : Fin 3 → ℂ :=
  fun i => (μ.unitVec i : ℂ)

/-- Definitional equation for `SpinAxis.unitVecC`. -/
theorem unitVecC_def : unitVecC = fun (μ : SpinAxis) (i : Fin 3) => (μ.unitVec i : ℂ) := by
  unfold unitVecC; rfl

@[simp]
theorem unitVecC_apply (μ : SpinAxis) (i : Fin 3) : μ.unitVecC i = (μ.unitVec i : ℂ) := by
  unfold unitVecC; rfl

@[simp]
theorem unitVec_dot_self (μ : SpinAxis) : μ.unitVec ⬝ᵥ μ.unitVec = 1 := by
  cases μ <;> simp [dotProduct]

/-- Orthonormality of Cartesian basis vectors in `ℝ³`. -/
theorem unitVec_dot_unitVec (μ ν : SpinAxis) :
    μ.unitVec ⬝ᵥ ν.unitVec = if μ = ν then 1 else 0 := by
  cases μ <;> cases ν <;> simp [dotProduct]

@[simp]
theorem unitVecC_dot_self (μ : SpinAxis) : μ.unitVecC ⬝ᵥ μ.unitVecC = 1 := by
  cases μ <;> simp [dotProduct, Fin.sum_univ_three]

/-- Orthonormality of complexified Cartesian basis vectors in `ℂ³`. -/
theorem unitVecC_dot_unitVecC (μ ν : SpinAxis) :
    μ.unitVecC ⬝ᵥ ν.unitVecC = if μ = ν then 1 else 0 := by
  cases μ <;> cases ν <;> simp [dotProduct, Fin.sum_univ_three]

/-- The cross product of two distinct Cartesian unit vectors is nonzero. -/
theorem unitVec_cross_ne_zero {μ ν : SpinAxis} (hμν : μ ≠ ν) :
    μ.unitVec ⨯₃ ν.unitVec ≠ 0 := by
  cases μ <;> cases ν <;> try exact absurd rfl hμν
  all_goals
    intro h
    have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    simp [cross_apply] at hx hy hz

end SpinAxis

/-- Totally antisymmetric Levi-Civita symbol `ε_{μνκ}` on `SpinAxis`. -/
def spinLeviCivita (μ ν κ : SpinAxis) : ℂ :=
  ((μ.unitVec ⨯₃ ν.unitVec) κ.toFin3 : ℂ)

/-- Definitional equation for `spinLeviCivita`. -/
theorem spinLeviCivita_def :
    spinLeviCivita = fun μ ν κ : SpinAxis => ((μ.unitVec ⨯₃ ν.unitVec) κ.toFin3 : ℂ) := by
  unfold spinLeviCivita; rfl

@[simp]
theorem spinLeviCivita_apply (μ ν κ : SpinAxis) :
    spinLeviCivita μ ν κ = ((μ.unitVec ⨯₃ ν.unitVec) κ.toFin3 : ℂ) := by
  unfold spinLeviCivita; rfl

/-- Pauli matrix `σ_μ` for `μ ∈ {x, y, z}`, defined via `TauCeti.pauli`. -/
def pauliMat (μ : SpinAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli μ.unitVec

/-- Definitional equation for `pauliMat`. -/
theorem pauliMat_def : pauliMat = fun μ : SpinAxis => TauCeti.pauli μ.unitVec := by
  unfold pauliMat; rfl

/-- Expression for `pauliMat μ` via `TauCeti.pauli`. -/
theorem pauliMat_eq (μ : SpinAxis) : pauliMat μ = TauCeti.pauli μ.unitVec := by
  unfold pauliMat; rfl

@[simp]
theorem pauliMat_apply (μ : SpinAxis) (i j : Fin 2) :
    pauliMat μ i j = TauCeti.pauli μ.unitVec i j := by
  unfold pauliMat; rfl

/-- Explicit matrix entries of `σ_x`. -/
theorem pauliMat_x : pauliMat .x = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Explicit matrix entries of `σ_y`. -/
theorem pauliMat_y : pauliMat .y = !![0, -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Explicit matrix entries of `σ_z`. -/
theorem pauliMat_z : pauliMat .z = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

@[simp]
theorem pauliMat_mul_self (μ : SpinAxis) : pauliMat μ * pauliMat μ = 1 := by
  rw [pauliMat_eq, TauCeti.pauli_mul_self, SpinAxis.unitVec_dot_self]
  simp

@[simp]
theorem pauliMat_sq (μ : SpinAxis) : pauliMat μ ^ 2 = 1 := by
  rw [sq, pauliMat_mul_self]

/-- Every Pauli matrix `σ_μ` is Hermitian. -/
theorem pauliMat_isHermitian (μ : SpinAxis) : (pauliMat μ).IsHermitian :=
  TauCeti.isHermitian_pauli μ.unitVec

@[simp]
theorem pauliMat_conjTranspose (μ : SpinAxis) : (pauliMat μ)ᴴ = pauliMat μ :=
  (pauliMat_isHermitian μ).eq

@[simp]
theorem pauliMat_trace (μ : SpinAxis) : (pauliMat μ).trace = 0 :=
  TauCeti.trace_pauli μ.unitVec

@[simp]
theorem pauliMat_det (μ : SpinAxis) : (pauliMat μ).det = -1 := by
  rw [pauliMat_eq, TauCeti.det_pauli, SpinAxis.unitVec_dot_self]
  simp

/-- Transpose of a Pauli matrix: `σ_xᵀ = σ_x`, `σ_yᵀ = -σ_y`, `σ_zᵀ = σ_z`. -/
theorem pauliMat_transpose (μ : SpinAxis) :
    (pauliMat μ)ᵀ = if μ = .y then -pauliMat .y else pauliMat μ := by
  cases μ
  · rw [pauliMat_x]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [pauliMat_y]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [pauliMat_z]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Complex linear combination `v · σ = v₀ σ_x + v₁ σ_y + v₂ σ_z` for `v : Fin 3 → ℂ`. -/
def pauliVec (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  v 0 • pauliMat .x + v 1 • pauliMat .y + v 2 • pauliMat .z

/-- Definitional equation for `pauliVec`. -/
theorem pauliVec_def :
    pauliVec = fun v : Fin 3 → ℂ =>
      v 0 • pauliMat .x + v 1 • pauliMat .y + v 2 • pauliMat .z := by
  unfold pauliVec; rfl

/-- Expansion of `pauliVec v` in the Pauli basis. -/
theorem pauliVec_eq (v : Fin 3 → ℂ) :
    pauliVec v = v 0 • pauliMat .x + v 1 • pauliMat .y + v 2 • pauliMat .z := by
  unfold pauliVec; rfl

/-- Explicit `2 × 2` matrix entries of `pauliVec v`. -/
theorem pauliVec_eq_matrix (v : Fin 3 → ℂ) :
    pauliVec v = !![v 2, v 0 - v 1 * I; v 0 + v 1 * I, -v 2] := by
  rw [pauliVec_eq, pauliMat_x, pauliMat_y, pauliMat_z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem pauliVec_zero : pauliVec 0 = 0 := by
  simp [pauliVec_eq]

/-- Additivity of `pauliVec`. -/
theorem pauliVec_add (u v : Fin 3 → ℂ) : pauliVec (u + v) = pauliVec u + pauliVec v := by
  simp only [pauliVec_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Subtraction under `pauliVec`. -/
theorem pauliVec_sub (u v : Fin 3 → ℂ) : pauliVec (u - v) = pauliVec u - pauliVec v := by
  simp only [pauliVec_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Negation under `pauliVec`. -/
theorem pauliVec_neg (v : Fin 3 → ℂ) : pauliVec (-v) = -pauliVec v := by
  simp only [pauliVec_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Complex scalar homogeneity of `pauliVec`. -/
theorem pauliVec_smul (c : ℂ) (v : Fin 3 → ℂ) : pauliVec (c • v) = c • pauliVec v := by
  simp only [pauliVec_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Compatibility of `pauliVec` with `TauCeti.pauli` on real vectors. -/
theorem pauliVec_ofReal (x : Fin 3 → ℝ) :
    pauliVec (fun i => (x i : ℂ)) = TauCeti.pauli x := by
  rw [pauliVec_eq_matrix, TauCeti.pauli_apply]

@[simp]
theorem pauliVec_unitVecC (μ : SpinAxis) : pauliVec μ.unitVecC = pauliMat μ :=
  pauliVec_ofReal μ.unitVec

/-- Product of two Pauli matrices via dot and cross products of unit vectors. -/
theorem pauliMat_mul_pauliMat (μ ν : SpinAxis) :
    pauliMat μ * pauliMat ν =
      ((μ.unitVec ⬝ᵥ ν.unitVec : ℝ) : ℂ) • 1 + I • TauCeti.pauli (μ.unitVec ⨯₃ ν.unitVec) := by
  rw [pauliMat_eq, pauliMat_eq, TauCeti.pauli_mul_pauli]

/-- Commutator `[σ_μ, σ_ν] = 2i ε_{μνκ} σ_κ` via the Levi-Civita sum. -/
theorem pauliMat_comm (μ ν : SpinAxis) :
    pauliMat μ * pauliMat ν - pauliMat ν * pauliMat μ =
      (2 * I) • ∑ κ : SpinAxis, spinLeviCivita μ ν κ • pauliMat κ := by
  rw [pauliMat_eq, pauliMat_eq, TauCeti.pauli_mul_sub_mul_pauli, ← pauliVec_ofReal]
  congr 1
  rw [pauliVec_eq]
  have hsum :
      (∑ κ : SpinAxis, spinLeviCivita μ ν κ • pauliMat κ) =
        spinLeviCivita μ ν .x • pauliMat .x + spinLeviCivita μ ν .y • pauliMat .y +
          spinLeviCivita μ ν .z • pauliMat .z := by
    rw [← Equiv.sum_comp SpinAxis.equivFin3.symm, Fin.sum_univ_three]
    rfl
  rw [hsum]
  simp [spinLeviCivita]

/-- Complex Pauli vector multiplication `(u · σ)(v · σ) = (u · v) I₂ + i (u × v) · σ`. -/
theorem pauliVec_mul_pauliVec (u v : Fin 3 → ℂ) :
    pauliVec u * pauliVec v = (u ⬝ᵥ v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauliVec (u ⨯₃ v) := by
  rw [pauliVec_eq_matrix, pauliVec_eq_matrix, pauliVec_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring_nf <;>
    simp [I_sq] <;> ring

@[simp]
theorem pauliVec_mul_self (h : Fin 3 → ℂ) :
    pauliVec h * pauliVec h = (h ⬝ᵥ h) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliVec_mul_pauliVec, cross_self, pauliVec_zero, smul_zero, add_zero]

@[simp]
theorem pauliVec_sq (h : Fin 3 → ℂ) :
    pauliVec h ^ 2 = (h ⬝ᵥ h) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq, pauliVec_mul_self]

@[simp]
theorem pauliVec_trace (h : Fin 3 → ℂ) : (pauliVec h).trace = 0 := by
  rw [pauliVec_eq_matrix, trace_fin_two]
  simp

/-- Determinant of `a I₂ + b (v · σ)` for complex scalars and complex vector `v`. -/
theorem det_smul_one_add_smul_pauliVec (a b : ℂ) (v : Fin 3 → ℂ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • pauliVec v).det =
      a ^ 2 - b ^ 2 * (v ⬝ᵥ v) := by
  rw [pauliVec_eq_matrix, det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, smul_eq_mul,
    of_apply, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, dotProduct,
    Fin.sum_univ_three]
  norm_num
  linear_combination (b ^ 2 * v 1 ^ 2) * I_sq

@[simp]
theorem pauliVec_det (h : Fin 3 → ℂ) : (pauliVec h).det = -(h ⬝ᵥ h) := by
  have hd := det_smul_one_add_smul_pauliVec 0 1 h
  simpa using hd

/-- Zeeman onsite matrix `V I₂ + B · σ` for complex scalar potential and complex field. -/
def onsiteMatrix (V : ℂ) (B : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  V • 1 + pauliVec B

/-- Real-field Zeeman onsite matrix `V I₂ + B · σ` built on `TauCeti.pauli`. -/
def onsiteMatrixReal (V : ℂ) (B : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  V • 1 + TauCeti.pauli B

/-- Definitional equation for `onsiteMatrix`. -/
theorem onsiteMatrix_def :
    onsiteMatrix = fun (V : ℂ) (B : Fin 3 → ℂ) => V • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      pauliVec B := by
  unfold onsiteMatrix; rfl

@[simp]
theorem onsiteMatrix_apply (V : ℂ) (B : Fin 3 → ℂ) :
    onsiteMatrix V B = V • 1 + pauliVec B := by
  unfold onsiteMatrix; rfl

/-- Definitional equation for `onsiteMatrixReal`. -/
theorem onsiteMatrixReal_def :
    onsiteMatrixReal = fun (V : ℂ) (B : Fin 3 → ℝ) => V • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      TauCeti.pauli B := by
  unfold onsiteMatrixReal; rfl

/-- `onsiteMatrixReal` agrees with `onsiteMatrix` under real-to-complex coercion of `B`. -/
theorem onsiteMatrixReal_eq_onsiteMatrix (V : ℂ) (B : Fin 3 → ℝ) :
    onsiteMatrixReal V B = onsiteMatrix V (fun i => (B i : ℂ)) := by
  unfold onsiteMatrixReal
  rw [onsiteMatrix_apply, pauliVec_ofReal]

/-- Trace of `onsiteMatrix V B`. -/
theorem onsiteMatrix_trace (V : ℂ) (B : Fin 3 → ℂ) : (onsiteMatrix V B).trace = 2 * V := by
  rw [onsiteMatrix_apply, trace_add, trace_smul, trace_one, pauliVec_trace, add_zero,
    smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, mul_comm]

/-- Determinant of `onsiteMatrix V B`. -/
theorem onsiteMatrix_det (V : ℂ) (B : Fin 3 → ℂ) :
    (onsiteMatrix V B).det = V ^ 2 - B ⬝ᵥ B := by
  rw [onsiteMatrix_apply]
  simpa using det_smul_one_add_smul_pauliVec V 1 B

/-- `onsiteMatrixReal V B` is Hermitian when `V` is real. -/
theorem onsiteMatrixReal_isHermitian (V : ℝ) (B : Fin 3 → ℝ) :
    (onsiteMatrixReal (V : ℂ) B).IsHermitian := by
  unfold onsiteMatrixReal
  have hV : ((V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, star_def, conj_ofReal]
  exact hV.add (TauCeti.isHermitian_pauli B)

/-! ### Spinful gauge matrices -/

/-- Matrix exponential `exp(i v · σ)` for a complex 3-vector `v`. -/
noncomputable def pauliExp (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (I • pauliVec v)

/-- Definitional equation for `pauliExp`. -/
theorem pauliExp_def :
    pauliExp = fun v : Fin 3 → ℂ => NormedSpace.exp (I • pauliVec v) := by
  unfold pauliExp; rfl

/-- Unfolding lemma for `pauliExp`. -/
theorem pauliExp_eq (v : Fin 3 → ℂ) : pauliExp v = NormedSpace.exp (I • pauliVec v) := by
  unfold pauliExp; rfl

/-- Spinful gauge link matrix `T_μ(θ) = exp(i θ σ_μ)`. -/
noncomputable def gaugeMatrix (μ : SpinAxis) (θ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * θ) • pauliMat μ)

/-- Definitional equation for `gaugeMatrix`. -/
theorem gaugeMatrix_def :
    gaugeMatrix = fun (μ : SpinAxis) (θ : ℂ) => NormedSpace.exp ((I * θ) • pauliMat μ) := by
  unfold gaugeMatrix; rfl

/-- Unfolding lemma for `gaugeMatrix`. -/
theorem gaugeMatrix_eq (μ : SpinAxis) (θ : ℂ) :
    gaugeMatrix μ θ = NormedSpace.exp ((I * θ) • pauliMat μ) := by
  unfold gaugeMatrix; rfl

/-- `T_μ(θ)` expressed via `pauliExp`. -/
theorem gaugeMatrix_eq_pauliExp (μ : SpinAxis) (θ : ℂ) :
    gaugeMatrix μ θ = pauliExp (θ • μ.unitVecC) := by
  rw [gaugeMatrix_eq, pauliExp_eq, pauliVec_smul, pauliVec_unitVecC, smul_smul]

private theorem exp_smul_of_sq_eq_one (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 1) (γ : ℂ) :
    NormedSpace.exp ((I * γ) • A) = cos γ • 1 + (I * sin γ) • A := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + A)
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 - A)
  have hPQ_add : P + Q = 1 := by
    dsimp [P, Q]; module
  have hPQ_sub : P - Q = A := by
    dsimp [P, Q]; module
  have hPP : P * P = P := by
    dsimp [P]
    rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hQQ : Q * Q = Q := by
    dsimp [Q]
    rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hPQ : P * Q = 0 := by
    dsimp [P, Q]
    rw [smul_mul_smul_comm, mul_sub, add_mul, add_mul, one_mul, mul_one, hA]
    ext i j; simp; ring
  have hQP : Q * P = 0 := by
    dsimp [P, Q]
    rw [smul_mul_smul_comm, mul_add, sub_mul, sub_mul, one_mul, mul_one, hA]
    ext i j; simp
  have hpow : ∀ n : ℕ, ∀ a b : ℂ, (a • P + b • Q) ^ n = (a ^ n) • P + (b ^ n) • Q := by
    intro n a b
    induction n with
    | zero => simpa only [pow_zero, one_smul] using hPQ_add.symm
    | succ k ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add]
      simp only [smul_mul_smul_comm, hPP, hQQ, hPQ, hQP, smul_zero, add_zero, zero_add,
        ← pow_succ]
  have hsum_z :
      HasSum (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹ • (I * γ) ^ n) • P)
        (Complex.exp (I * γ) • P) := by
    have h := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℚ) (I * γ)
      ((NormedSpace.expSeries_radius_eq_top ℚ ℂ).symm ▸ edist_lt_top _ _)).smul_const P
    simpa only [← Complex.exp_eq_exp_ℂ] using h
  have hsum_nz :
      HasSum (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹ • (-(I * γ)) ^ n) • Q)
        (Complex.exp (-(I * γ)) • Q) := by
    have h := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℚ) (-(I * γ))
      ((NormedSpace.expSeries_radius_eq_top ℚ ℂ).symm ▸ edist_lt_top _ _)).smul_const Q
    simpa only [← Complex.exp_eq_exp_ℂ] using h
  have hsum_mat :
      HasSum (fun n : ℕ => (Nat.factorial n : ℚ)⁻¹ • ((I * γ) • P + (-(I * γ)) • Q) ^ n)
        (Complex.exp (I * γ) • P + Complex.exp (-(I * γ)) • Q) := by
    have h := hsum_z.add hsum_nz
    refine h.congr_fun fun n => ?_
    rw [hpow, smul_add]
    ext i j
    simp [Rat.smul_def]
    ring
  have hexp : NormedSpace.exp ((I * γ) • A) =
      Complex.exp (I * γ) • P + Complex.exp (-(I * γ)) • Q := by
    have heq : (I * γ) • A = (I * γ) • P + (-(I * γ)) • Q := by
      rw [← hPQ_sub]; module
    rw [heq, NormedSpace.exp_eq_tsum_rat]
    exact hsum_mat.tsum_eq
  rw [hexp]
  have hc :
      Complex.exp (I * γ) * 2⁻¹ + Complex.exp (-(I * γ)) * 2⁻¹ = cos γ := by
    rw [cos, show I * γ = γ * I by ring, show -(γ * I) = -γ * I by ring]
    ring
  have hs :
      Complex.exp (I * γ) * 2⁻¹ - Complex.exp (-(I * γ)) * 2⁻¹ = I * sin γ := by
    rw [sin, show I * γ = γ * I by ring, show -(γ * I) = -γ * I by ring]
    ring_nf
    simp [I_sq]
    ring
  rw [← hc, ← hs]
  dsimp [P, Q]
  module

/-- Euler formula `exp(i γ n · σ) = cos γ I₂ + i sin γ (n · σ)` whenever `n · n = 1`. -/
theorem pauliExp_of_dot_eq_one {n : Fin 3 → ℂ} (hn : n ⬝ᵥ n = 1) (γ : ℂ) :
    pauliExp (γ • n) = cos γ • 1 + (I * sin γ) • pauliVec n := by
  rw [pauliExp_eq, pauliVec_smul, smul_smul]
  exact exp_smul_of_sq_eq_one (pauliVec n) (by simp [hn]) γ

/-- Euler expansion `T_μ(θ) = cos θ I₂ + i sin θ σ_μ`. -/
theorem gaugeMatrix_eq_cos_add_sin (μ : SpinAxis) (θ : ℂ) :
    gaugeMatrix μ θ = cos θ • 1 + (I * sin θ) • pauliMat μ := by
  rw [gaugeMatrix_eq]
  exact exp_smul_of_sq_eq_one (pauliMat μ) (pauliMat_mul_self μ) θ

@[simp]
theorem det_gaugeMatrix (μ : SpinAxis) (θ : ℂ) : (gaugeMatrix μ θ).det = 1 := by
  rw [gaugeMatrix_eq_cos_add_sin, ← pauliVec_unitVecC]
  rw [det_smul_one_add_smul_pauliVec, SpinAxis.unitVecC_dot_self, mul_one, mul_pow, I_sq]
  linear_combination sin_sq_add_cos_sq θ

@[simp]
theorem gaugeMatrix_zero (μ : SpinAxis) : gaugeMatrix μ 0 = 1 := by
  simp [gaugeMatrix_eq_cos_add_sin]

/-- Additive law `T_μ(θ₁ + θ₂) = T_μ(θ₁) T_μ(θ₂)` on a fixed spin axis. -/
theorem gaugeMatrix_add (μ : SpinAxis) (θ₁ θ₂ : ℂ) :
    gaugeMatrix μ (θ₁ + θ₂) = gaugeMatrix μ θ₁ * gaugeMatrix μ θ₂ := by
  rw [gaugeMatrix_eq, gaugeMatrix_eq, gaugeMatrix_eq, mul_add, add_smul]
  exact Matrix.exp_add_of_commute _ _
    ((Commute.refl (pauliMat μ)).smul_left _ |>.smul_right _)

/-- Inverse of `T_μ(θ)` equals `T_μ(-θ)`. -/
@[simp]
theorem gaugeMatrix_inv (μ : SpinAxis) (θ : ℂ) : (gaugeMatrix μ θ)⁻¹ = gaugeMatrix μ (-θ) := by
  rw [gaugeMatrix_eq, gaugeMatrix_eq, mul_neg, neg_smul, Matrix.exp_neg]

/-- `T_μ(-θ)` equals `(T_μ(θ))⁻¹`. -/
theorem gaugeMatrix_neg (μ : SpinAxis) (θ : ℂ) : gaugeMatrix μ (-θ) = (gaugeMatrix μ θ)⁻¹ :=
  (gaugeMatrix_inv μ θ).symm

/-- Every spinful gauge matrix `T_μ(θ)` is invertible. -/
theorem isUnit_gaugeMatrix (μ : SpinAxis) (θ : ℂ) : IsUnit (gaugeMatrix μ θ) := by
  rw [gaugeMatrix_eq]
  exact Matrix.isUnit_exp _

/-- For real angle `θ`, `(T_μ(θ))ᴴ = T_μ(-θ)`. -/
theorem gaugeMatrix_conjTranspose_real (μ : SpinAxis) (θ : ℝ) :
    (gaugeMatrix μ θ)ᴴ = gaugeMatrix μ (-θ) := by
  simp only [gaugeMatrix_eq, ← Matrix.exp_conjTranspose, conjTranspose_smul,
    pauliMat_conjTranspose, star_def, map_mul, conj_I, conj_ofReal, mul_neg, neg_mul]

/-- For real gauge parameter `θ`, `T_μ(θ)` belongs to the unitary group `U(2)`. -/
theorem gaugeMatrix_mem_unitaryGroup (μ : SpinAxis) (θ : ℝ) :
    gaugeMatrix μ θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, gaugeMatrix_conjTranspose_real,
    ← ofReal_neg, ← gaugeMatrix_add, ← ofReal_add, add_neg_cancel, ofReal_zero,
    gaugeMatrix_zero]

/-- For real gauge parameter `θ`, `T_μ(θ)` belongs to `SU(2)`. -/
theorem gaugeMatrix_mem_specialUnitaryGroup (μ : SpinAxis) (θ : ℝ) :
    gaugeMatrix μ θ ∈ specialUnitaryGroup (Fin 2) ℂ :=
  ⟨gaugeMatrix_mem_unitaryGroup μ θ, det_gaugeMatrix μ θ⟩

/-- Transpose of `T_μ(θ)`. -/
theorem gaugeMatrix_transpose (μ : SpinAxis) (θ : ℂ) :
    (gaugeMatrix μ θ)ᵀ = if μ = .y then gaugeMatrix .y (-θ) else gaugeMatrix μ θ := by
  rw [gaugeMatrix_eq, ← Matrix.exp_transpose, transpose_smul, pauliMat_transpose]
  split_ifs with h
  · subst h
    rw [smul_neg, ← neg_smul, ← mul_neg, ← gaugeMatrix_eq]
  · rw [← gaugeMatrix_eq]

/-- Commutator `[T_μ(θ), T_ν(φ)] = -sin θ sin φ [σ_μ, σ_ν]`. -/
theorem gaugeMatrix_comm (μ ν : SpinAxis) (θ φ : ℂ) :
    gaugeMatrix μ θ * gaugeMatrix ν φ - gaugeMatrix ν φ * gaugeMatrix μ θ =
      -(sin θ * sin φ) • (pauliMat μ * pauliMat ν - pauliMat ν * pauliMat μ) := by
  rw [gaugeMatrix_eq_cos_add_sin, gaugeMatrix_eq_cos_add_sin]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, smul_sub]
  have h1 : (I * sin θ) * (I * sin φ) = -(sin θ * sin φ) := by
    linear_combination (sin θ * sin φ) * I_sq
  have h2 : (I * sin φ) * (I * sin θ) = -(sin θ * sin φ) := by
    linear_combination (sin θ * sin φ) * I_sq
  rw [h1, h2]
  module

/-- Levi-Civita form `[T_μ(θ), T_ν(φ)] = -2i sin θ sin φ ∑_κ ε_{μνκ} σ_κ`. -/
theorem gaugeMatrix_comm_leviCivita (μ ν : SpinAxis) (θ φ : ℂ) :
    gaugeMatrix μ θ * gaugeMatrix ν φ - gaugeMatrix ν φ * gaugeMatrix μ θ =
      -(2 * I * sin θ * sin φ) • ∑ κ : SpinAxis, spinLeviCivita μ ν κ • pauliMat κ := by
  rw [gaugeMatrix_comm, pauliMat_comm, smul_smul]
  congr 1
  ring

/-- Link matrices along the same spin axis always commute. -/
theorem gaugeMatrix_commute_of_eq_axis (μ : SpinAxis) (θ φ : ℂ) :
    Commute (gaugeMatrix μ θ) (gaugeMatrix μ φ) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, gaugeMatrix_comm, sub_self, smul_zero]

/-- Link matrices along distinct axes do not commute whenever `sin θ * sin φ ≠ 0`. -/
theorem not_commute_of_ne_axis {μ ν : SpinAxis} {θ φ : ℂ} (hμν : μ ≠ ν)
    (hsin : sin θ * sin φ ≠ 0) : ¬Commute (gaugeMatrix μ θ) (gaugeMatrix ν φ) := by
  intro hcomm
  have hsub : gaugeMatrix μ θ * gaugeMatrix ν φ - gaugeMatrix ν φ * gaugeMatrix μ θ = 0 :=
    sub_eq_zero.mpr hcomm.eq
  rw [gaugeMatrix_comm, pauliMat_eq, pauliMat_eq, TauCeti.pauli_mul_sub_mul_pauli, smul_smul]
    at hsub
  have hcoef : -(sin θ * sin φ) * (2 * I) ≠ 0 := by
    simp [hsin, I_ne_zero]
  have hp : TauCeti.pauli (μ.unitVec ⨯₃ ν.unitVec) = 0 := (smul_eq_zero.mp hsub).resolve_left hcoef
  have hv : μ.unitVec ⨯₃ ν.unitVec = 0 := by
    apply TauCeti.pauli_injective
    simpa using hp
  exact SpinAxis.unitVec_cross_ne_zero hμν hv

/-! ### Gauge composition law -/

/-- Effective angle cosine `cos γ = cos θ cos φ - (e_μ · e_ν) sin θ sin φ`. -/
noncomputable def compCos (μ ν : SpinAxis) (θ φ : ℂ) : ℂ :=
  cos θ * cos φ - (μ.unitVecC ⬝ᵥ ν.unitVecC) * sin θ * sin φ

/-- Definitional equation for `compCos`. -/
theorem compCos_def :
    compCos = fun (μ ν : SpinAxis) (θ φ : ℂ) =>
      cos θ * cos φ - (μ.unitVecC ⬝ᵥ ν.unitVecC) * sin θ * sin φ := by
  unfold compCos; rfl

@[simp]
theorem compCos_apply (μ ν : SpinAxis) (θ φ : ℂ) :
    compCos μ ν θ φ = cos θ * cos φ - (μ.unitVecC ⬝ᵥ ν.unitVecC) * sin θ * sin φ := by
  unfold compCos; rfl

/-- Effective vector `n sin γ = sin θ cos φ e_μ + cos θ sin φ e_ν - sin θ sin φ (e_μ × e_ν)`. -/
noncomputable def compAxisVec (μ ν : SpinAxis) (θ φ : ℂ) : Fin 3 → ℂ :=
  (sin θ * cos φ) • μ.unitVecC + (cos θ * sin φ) • ν.unitVecC -
    (sin θ * sin φ) • (μ.unitVecC ⨯₃ ν.unitVecC)

/-- Definitional equation for `compAxisVec`. -/
theorem compAxisVec_def :
    compAxisVec = fun (μ ν : SpinAxis) (θ φ : ℂ) =>
      (sin θ * cos φ) • μ.unitVecC + (cos θ * sin φ) • ν.unitVecC -
        (sin θ * sin φ) • (μ.unitVecC ⨯₃ ν.unitVecC) := by
  unfold compAxisVec; rfl

/-- Unfolding lemma for `compAxisVec`. -/
theorem compAxisVec_eq (μ ν : SpinAxis) (θ φ : ℂ) :
    compAxisVec μ ν θ φ = (sin θ * cos φ) • μ.unitVecC + (cos θ * sin φ) • ν.unitVecC -
      (sin θ * sin φ) • (μ.unitVecC ⨯₃ ν.unitVecC) := by
  unfold compAxisVec; rfl

@[simp]
theorem compAxisVec_apply (μ ν : SpinAxis) (θ φ : ℂ) (i : Fin 3) :
    compAxisVec μ ν θ φ i =
      sin θ * cos φ * μ.unitVecC i + cos θ * sin φ * ν.unitVecC i -
        sin θ * sin φ * (μ.unitVecC ⨯₃ ν.unitVecC) i := by
  unfold compAxisVec; rfl

/-- Unconditional Pauli decomposition of `T_μ(θ) T_ν(φ)`. -/
theorem gaugeMatrix_mul_gaugeMatrix_vec (μ ν : SpinAxis) (θ φ : ℂ) :
    gaugeMatrix μ θ * gaugeMatrix ν φ =
      compCos μ ν θ φ • 1 + I • pauliVec (compAxisVec μ ν θ φ) := by
  rw [gaugeMatrix_eq_cos_add_sin, gaugeMatrix_eq_cos_add_sin, ← pauliVec_unitVecC μ,
    ← pauliVec_unitVecC ν]
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, one_mul, mul_one, one_mul, pauliVec_mul_pauliVec, smul_add, smul_smul,
    smul_smul]
  have hI2 : (I * sin θ) * (I * sin φ) = -(sin θ * sin φ) := by
    linear_combination (sin θ * sin φ) * I_sq
  have hI3 : (-(sin θ * sin φ) * I) • pauliVec (μ.unitVecC ⨯₃ ν.unitVecC) =
      -(I * sin θ * sin φ) • pauliVec (μ.unitVecC ⨯₃ ν.unitVecC) := by
    congr 1; ring
  rw [hI2, hI3, compCos_apply, compAxisVec_eq, pauliVec_sub, pauliVec_add, pauliVec_smul,
    pauliVec_smul, pauliVec_smul]
  module

/-- Normalization identity `(cos γ)^2 + (n sin γ) · (n sin γ) = 1`. -/
theorem compCos_sq_add_dot_compAxisVec (μ ν : SpinAxis) (θ φ : ℂ) :
    compCos μ ν θ φ ^ 2 + compAxisVec μ ν θ φ ⬝ᵥ compAxisVec μ ν θ φ = 1 := by
  let u := μ.unitVecC
  let v := ν.unitVecC
  have hu : u ⬝ᵥ u = 1 := SpinAxis.unitVecC_dot_self μ
  have hv : v ⬝ᵥ v = 1 := SpinAxis.unitVecC_dot_self ν
  have hux : u ⬝ᵥ u ⨯₃ v = 0 := dot_self_cross u v
  have hvx : v ⬝ᵥ u ⨯₃ v = 0 := dot_cross_self u v
  have hxx : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [cross_dot_cross, hu, hv, one_mul, dotProduct_comm v u, sq]
  rw [compCos_apply, compAxisVec_eq]
  change (cos θ * cos φ - (u ⬝ᵥ v) * sin θ * sin φ) ^ 2 +
      ((sin θ * cos φ) • u + (cos θ * sin φ) • v - (sin θ * sin φ) • (u ⨯₃ v)) ⬝ᵥ
        ((sin θ * cos φ) • u + (cos θ * sin φ) • v - (sin θ * sin φ) • (u ⨯₃ v)) = 1
  simp only [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hv, hux, hvx, hxx]
  rw [dotProduct_comm v u, dotProduct_comm (u ⨯₃ v) u, hux, dotProduct_comm (u ⨯₃ v) v, hvx]
  linear_combination (cos φ ^ 2 + sin φ ^ 2) * sin_sq_add_cos_sq θ + sin_sq_add_cos_sq φ

/-- Exponential composition law `T_μ(θ) T_ν(φ) = exp(i γ n · σ)`. -/
theorem gaugeMatrix_mul_gaugeMatrix_exp {μ ν : SpinAxis} {θ φ γ : ℂ} {n : Fin 3 → ℂ}
    (hn : n ⬝ᵥ n = 1) (hcos : cos γ = compCos μ ν θ φ)
    (hsin : sin γ • n = compAxisVec μ ν θ φ) :
    gaugeMatrix μ θ * gaugeMatrix ν φ = pauliExp (γ • n) := by
  rw [pauliExp_of_dot_eq_one hn, hcos, ← smul_smul, ← pauliVec_smul, hsin,
    gaugeMatrix_mul_gaugeMatrix_vec]

/-- Pauli decomposition of `T_μ⁻¹(θ) T_ν(φ)` obtained by `θ ↦ -θ`. -/
theorem gaugeMatrix_inv_mul_gaugeMatrix_vec (μ ν : SpinAxis) (θ φ : ℂ) :
    (gaugeMatrix μ θ)⁻¹ * gaugeMatrix ν φ =
      compCos μ ν (-θ) φ • 1 + I • pauliVec (compAxisVec μ ν (-θ) φ) := by
  rw [gaugeMatrix_inv, gaugeMatrix_mul_gaugeMatrix_vec]

/-- Exponential composition law for `T_μ⁻¹(θ) T_ν(φ)`. -/
theorem gaugeMatrix_inv_mul_gaugeMatrix_exp {μ ν : SpinAxis} {θ φ γ : ℂ} {n : Fin 3 → ℂ}
    (hn : n ⬝ᵥ n = 1) (hcos : cos γ = compCos μ ν (-θ) φ)
    (hsin : sin γ • n = compAxisVec μ ν (-θ) φ) :
    (gaugeMatrix μ θ)⁻¹ * gaugeMatrix ν φ = pauliExp (γ • n) := by
  rw [gaugeMatrix_inv]
  exact gaugeMatrix_mul_gaugeMatrix_exp hn hcos hsin

/-- Distinct Pauli matrices anticommute: `σ_μ σ_ν + σ_ν σ_μ = 0` for `μ ≠ ν`. -/
theorem pauliMat_anticomm {μ ν : SpinAxis} (hμν : μ ≠ ν) :
    pauliMat μ * pauliMat ν + pauliMat ν * pauliMat μ = 0 := by
  cases μ <;> cases ν <;> try exact absurd rfl hμν
  all_goals
    simp only [pauliMat_x, pauliMat_y, pauliMat_z]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Any complex 3-vector expands in `{e_μ, e_ν, e_μ × e_ν}` when `μ ≠ ν`. -/
theorem vec3_decomp_of_ne_axis {μ ν : SpinAxis} (hμν : μ ≠ ν) (B : Fin 3 → ℂ) :
    B = (B ⬝ᵥ μ.unitVecC) • μ.unitVecC + (B ⬝ᵥ ν.unitVecC) • ν.unitVecC +
      (B ⬝ᵥ (μ.unitVecC ⨯₃ ν.unitVecC)) • (μ.unitVecC ⨯₃ ν.unitVecC) := by
  cases μ <;> cases ν <;> try exact absurd rfl hμν
  all_goals
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply]

/-- Conjugation by `σ_x` after transpose preserves `σ_x, σ_y` and flips `σ_z`. -/
theorem pauliMat_x_conj_transpose (μ : SpinAxis) :
    pauliMat .x * (pauliMat μ)ᵀ * (pauliMat .x)ᴴ =
      if μ = .z then -pauliMat .z else pauliMat μ := by
  cases μ
  · rw [pauliMat_transpose, pauliMat_conjTranspose, ite_eq_right (by decide),
      ite_eq_right (by decide), pauliMat_x]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [pauliMat_transpose, pauliMat_conjTranspose, ite_eq_left rfl,
      ite_eq_right (by decide), pauliMat_x, pauliMat_y]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [pauliMat_transpose, pauliMat_conjTranspose, ite_eq_right (by decide),
      ite_eq_left rfl, pauliMat_x, pauliMat_z]
    ext i j; fin_cases i <;> fin_cases j <;> simp

end Papers.arxiv_2610_40317
