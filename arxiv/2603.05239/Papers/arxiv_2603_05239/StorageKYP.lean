module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SystemLag
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Storage Functions and Discrete-Time KYP LMIs for State-Space Systems

This module formalizes discrete-time state-space realizations, output shifts, system inversion,
minimality, real and complex trajectories (via `Matrix.ltiOutput`) with observability-based state
decay, gain linear matrix inequalities (LMIs), inverse-system congruence, and available-storage
Discrete-Time Kalman–Yakubovich–Popov (KYP) theorems for `arXiv:2603.05239v2`.

## Main declarations

- `StateSpaceSystem`, `StateSpaceSystem.shiftOutput`, `StateSpaceSystem.invSystem`,
  `StateSpaceSystem.IsMinimal`, `isMinimal_shiftOutput`, `isMinimal_invSystem`.
- `realVecToℂ`, `complexVecToRe`, `complexVecToIm`, `sum_norm_sq_realVecToℂ`, `stateSeq`,
  `outputSeq`, `outputSeq_eq_ltiOutput`, `stateSeqℂ`, `outputSeqℂ`, `outputSeqℂ_eq_ltiOutput`,
  `outputSeqℂ_eq_sum`, `tendsto_stateSeqℂ_zero_of_l2`.
- `maxGainLMI`, `minGainLMI`, `maxGainLMI_isSymm`, `minGainLMI_isSymm`, `quadForm_maxGainLMI_eq`,
  `quadForm_minGainLMI_eq`, `minGainLMI_iff_maxGainLMI_invSystem`.

## Source correspondence

Corresponds to Section II (`sections/results.tex:1-170`, Definitions 1–2 at
`sections/results.tex:12-36`, and Theorem 1 with proof at `sections/results.tex:59-170`) of
Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems
from Data*, `arXiv:2603.05239v2`.

## Formalization Notes

None.
-/

public section

open Filter Matrix PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2603_05239

/-! ### Section 1: State-Space Realizations, Output Shift, Inversion, and Minimality -/

/-- Discrete-time LTI state-space realization `(A, B, C, D)` with `n` states and `m` inputs and
outputs: `x_{k+1} = A x_k + B u_k`, `y_k = C x_k + D u_k`. -/
@[ext]
structure StateSpaceSystem (n m : ℕ) where
  /-- State transition matrix `A`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input matrix `B`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Output matrix `C`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Feedthrough matrix `D`. -/
  D : Matrix (Fin m) (Fin m) ℝ

namespace StateSpaceSystem

variable {n m : ℕ}

/-- Real-axis output shift `sys.shiftOutput α` corresponding to `L - α I`, replacing `D` with
`D - α • 1`. -/
def shiftOutput (sys : StateSpaceSystem n m) (α : ℝ) : StateSpaceSystem n m where
  A := sys.A
  B := sys.B
  C := sys.C
  D := sys.D - α • 1

/-- Definitional unfolding of `StateSpaceSystem.shiftOutput`. -/
theorem shiftOutput_def (sys : StateSpaceSystem n m) (α : ℝ) :
    sys.shiftOutput α = ⟨sys.A, sys.B, sys.C, sys.D - α • 1⟩ := by
  show sys.shiftOutput α = _; rw [shiftOutput]

@[simp, grind =]
lemma shiftOutput_A (sys : StateSpaceSystem n m) (α : ℝ) :
    (sys.shiftOutput α).A = sys.A := by rw [shiftOutput_def sys]

@[simp, grind =]
lemma shiftOutput_B (sys : StateSpaceSystem n m) (α : ℝ) :
    (sys.shiftOutput α).B = sys.B := by rw [shiftOutput_def sys]

@[simp, grind =]
lemma shiftOutput_C (sys : StateSpaceSystem n m) (α : ℝ) :
    (sys.shiftOutput α).C = sys.C := by rw [shiftOutput_def sys]

@[simp, grind =]
lemma shiftOutput_D (sys : StateSpaceSystem n m) (α : ℝ) :
    (sys.shiftOutput α).D = sys.D - α • 1 := by rw [shiftOutput_def sys]

/-- Inverse state-space realization `(A - B D⁻¹ C, B D⁻¹, -D⁻¹ C, D⁻¹)` for invertible `D`. -/
noncomputable def invSystem (sys : StateSpaceSystem n m) : StateSpaceSystem n m where
  A := sys.A - sys.B * sys.D⁻¹ * sys.C
  B := sys.B * sys.D⁻¹
  C := -sys.D⁻¹ * sys.C
  D := sys.D⁻¹

/-- Definitional unfolding of `StateSpaceSystem.invSystem`. -/
theorem invSystem_def (sys : StateSpaceSystem n m) :
    sys.invSystem =
      ⟨sys.A - sys.B * sys.D⁻¹ * sys.C, sys.B * sys.D⁻¹, -sys.D⁻¹ * sys.C, sys.D⁻¹⟩ := by
  show sys.invSystem = _; rw [invSystem]

@[simp, grind =]
lemma invSystem_A (sys : StateSpaceSystem n m) :
    sys.invSystem.A = sys.A - sys.B * sys.D⁻¹ * sys.C := by rw [invSystem_def sys]

@[simp, grind =]
lemma invSystem_B (sys : StateSpaceSystem n m) :
    sys.invSystem.B = sys.B * sys.D⁻¹ := by rw [invSystem_def sys]

@[simp, grind =]
lemma invSystem_C (sys : StateSpaceSystem n m) :
    sys.invSystem.C = -sys.D⁻¹ * sys.C := by rw [invSystem_def sys]

@[simp, grind =]
lemma invSystem_D (sys : StateSpaceSystem n m) :
    sys.invSystem.D = sys.D⁻¹ := by rw [invSystem_def sys]

/-- Double inversion recovers `sys` whenever `sys.D` is invertible. -/
theorem invSystem_invSystem {sys : StateSpaceSystem n m} (hD : IsUnit sys.D) :
    sys.invSystem.invSystem = sys := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D * sys.D⁻¹ = 1 := Matrix.mul_nonsing_inv sys.D hdet
  have hinv : (sys.D⁻¹)⁻¹ = sys.D := Matrix.nonsing_inv_nonsing_inv sys.D hdet
  apply StateSpaceSystem.ext
  · simp only [invSystem_A, invSystem_B, invSystem_C, invSystem_D, hinv, Matrix.neg_mul,
      Matrix.mul_neg, sub_neg_eq_add]
    rw [Matrix.mul_assoc sys.B sys.D⁻¹ sys.D, Matrix.nonsing_inv_mul sys.D hdet, Matrix.mul_one,
      ← Matrix.mul_assoc, sub_add_cancel]
  · simp only [invSystem_B, invSystem_D, hinv]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul sys.D hdet, Matrix.mul_one]
  · simp only [invSystem_C, invSystem_D, hinv, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
  · simp only [invSystem_D, hinv]

/-- Minimality of a state-space realization: `(A, B)` is controllable and `(A, C)` is
observable. -/
def IsMinimal (sys : StateSpaceSystem n m) : Prop :=
  Matrix.IsControllable sys.A sys.B ∧ Matrix.IsObservable sys.A sys.C

/-- Definitional unfolding of `StateSpaceSystem.IsMinimal`. -/
theorem isMinimal_def (sys : StateSpaceSystem n m) :
    sys.IsMinimal = (Matrix.IsControllable sys.A sys.B ∧ Matrix.IsObservable sys.A sys.C) := by
  show sys.IsMinimal = _; rw [IsMinimal]

@[grind =]
lemma isMinimal_iff (sys : StateSpaceSystem n m) :
    sys.IsMinimal ↔ Matrix.IsControllable sys.A sys.B ∧ Matrix.IsObservable sys.A sys.C := by
  rw [isMinimal_def sys]

/-- Output shifting preserves minimality. -/
theorem isMinimal_shiftOutput_iff (sys : StateSpaceSystem n m) (α : ℝ) :
    (sys.shiftOutput α).IsMinimal ↔ sys.IsMinimal := by
  rw [isMinimal_def (sys.shiftOutput α), shiftOutput_A, shiftOutput_B, shiftOutput_C,
    isMinimal_def sys]

/-- Output shifting preserves minimality. -/
theorem isMinimal_shiftOutput {sys : StateSpaceSystem n m} (hmin : sys.IsMinimal) (α : ℝ) :
    (sys.shiftOutput α).IsMinimal := hmin

private lemma isControllable_invSystem_of {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (hCtrl : Matrix.IsControllable sys.A sys.B) :
    Matrix.IsControllable sys.invSystem.A sys.invSystem.B := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D⁻¹ * sys.D = 1 := Matrix.nonsing_inv_mul sys.D hdet
  rw [Matrix.isControllable_iff_forall_exists_control_zero] at hCtrl ⊢
  intro xf
  obtain ⟨N, u, hu⟩ := hCtrl xf
  let x : ℕ → Fin n → ℝ := Matrix.controlTrajectory sys.A sys.B 0 u
  let v : ℕ → Fin m → ℝ := fun k ↦ sys.C *ᵥ x k + sys.D *ᵥ u k
  refine ⟨N, v, ?_⟩
  suffices htraj : ∀ k, Matrix.controlTrajectory sys.invSystem.A sys.invSystem.B 0 v k = x k by
    rw [htraj N]
    exact hu
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih]
    change (sys.A - sys.B * sys.D⁻¹ * sys.C) *ᵥ x k + (sys.B * sys.D⁻¹) *ᵥ v k =
      sys.A *ᵥ x k + sys.B *ᵥ u k
    dsimp [v]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hDD,
      Matrix.mul_one]
    abel

private lemma isObservable_invSystem_of {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (hObs : Matrix.IsObservable sys.A sys.C) :
    Matrix.IsObservable sys.invSystem.A sys.invSystem.C := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D * sys.D⁻¹ = 1 := Matrix.mul_nonsing_inv sys.D hdet
  rw [Matrix.isObservable_iff_forall_eq_zero] at hObs ⊢
  intro x₀ hx
  let x : ℕ → Fin n → ℝ := Matrix.controlTrajectory sys.invSystem.A sys.invSystem.B x₀ 0
  have hCx : ∀ k, sys.C *ᵥ x k = 0 := fun k ↦ by
    have hk := hx k
    rw [← Matrix.mulVec_controlTrajectory_zero_control sys.invSystem.A sys.invSystem.B
      sys.invSystem.C x₀ k] at hk
    change (-sys.D⁻¹ * sys.C) *ᵥ x k = 0 at hk
    have hmul := congrArg (fun z ↦ -sys.D *ᵥ z) hk
    simpa only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← Matrix.mul_assoc, hDD, Matrix.one_mul] using hmul
  have hxpow : ∀ k, x k = (sys.A ^ k) *ᵥ x₀ := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [show x (k + 1) = sys.invSystem.A *ᵥ x k + sys.invSystem.B *ᵥ 0 from rfl,
        Matrix.mulVec_zero, add_zero]
      change (sys.A - sys.B * sys.D⁻¹ * sys.C) *ᵥ x k = (sys.A ^ (k + 1)) *ᵥ x₀
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hCx k, Matrix.mulVec_zero, sub_zero, ih,
        pow_succ', ← Matrix.mulVec_mulVec]
  exact hObs x₀ fun k ↦ by rw [← Matrix.mulVec_mulVec, ← hxpow k, hCx k]

/-- System inversion preserves minimality when `sys.D` is invertible. -/
theorem isMinimal_invSystem_iff {sys : StateSpaceSystem n m} (hD : IsUnit sys.D) :
    sys.invSystem.IsMinimal ↔ sys.IsMinimal := by
  refine ⟨fun ⟨hc, ho⟩ ↦ ?_, fun ⟨hc, ho⟩ ↦
    ⟨isControllable_invSystem_of hD hc, isObservable_invSystem_of hD ho⟩⟩
  have hDinv : IsUnit sys.invSystem.D := by
    simpa [invSystem_D, Matrix.isUnit_nonsing_inv_iff] using hD
  rw [← invSystem_invSystem hD]
  exact ⟨isControllable_invSystem_of hDinv hc, isObservable_invSystem_of hDinv ho⟩

/-- System inversion preserves minimality when `sys.D` is invertible. -/
theorem isMinimal_invSystem {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (hmin : sys.IsMinimal) : sys.invSystem.IsMinimal :=
  (isMinimal_invSystem_iff hD).mpr hmin

end StateSpaceSystem

export StateSpaceSystem (shiftOutput invSystem IsMinimal isMinimal_shiftOutput_iff
  isMinimal_shiftOutput isMinimal_invSystem_iff isMinimal_invSystem)

/-! ### Section 2: Real–Complex Vector Bridges, Trajectories, and Observability Decay -/

section VectorBridges

/-- Embed a real finite-dimensional vector `x : Fin d → ℝ` into `Fin d → ℂ` coordinatewise. -/
def realVecToℂ {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i ↦ (x i : ℂ)

/-- Real part of a complex vector `z : Fin d → ℂ`. -/
def complexVecToRe {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).re

/-- Imaginary part of a complex vector `z : Fin d → ℂ`. -/
def complexVecToIm {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun i ↦ (z i).im

@[simp, grind =]
lemma realVecToℂ_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    realVecToℂ x i = (x i : ℂ) := by rw [realVecToℂ]

@[simp, grind =]
lemma complexVecToRe_apply {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    complexVecToRe z i = (z i).re := by rw [complexVecToRe]

@[simp, grind =]
lemma complexVecToIm_apply {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    complexVecToIm z i = (z i).im := by rw [complexVecToIm]

@[simp]
lemma complexVecToRe_realVecToℂ {d : ℕ} (x : Fin d → ℝ) :
    complexVecToRe (realVecToℂ x) = x := by ext i; simp

@[simp]
lemma complexVecToIm_realVecToℂ {d : ℕ} (x : Fin d → ℝ) :
    complexVecToIm (realVecToℂ x) = 0 := by ext i; simp

@[simp]
lemma realVecToℂ_zero {d : ℕ} : realVecToℂ (0 : Fin d → ℝ) = 0 := by
  ext i; simp

@[simp]
lemma complexVecToRe_zero {d : ℕ} : complexVecToRe (0 : Fin d → ℂ) = 0 := by ext i; simp

@[simp]
lemma complexVecToIm_zero {d : ℕ} : complexVecToIm (0 : Fin d → ℂ) = 0 := by ext i; simp

@[simp]
lemma realVecToℂ_add {d : ℕ} (x y : Fin d → ℝ) :
    realVecToℂ (x + y) = realVecToℂ x + realVecToℂ y := by
  ext i; simp

@[simp]
lemma realVecToℂ_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    realVecToℂ (c • x) = (c : ℂ) • realVecToℂ x := by
  ext i; simp

@[simp]
lemma complexVecToRe_add {d : ℕ} (w z : Fin d → ℂ) :
    complexVecToRe (w + z) = complexVecToRe w + complexVecToRe z := by ext i; simp

@[simp]
lemma complexVecToRe_smul {d : ℕ} (c : ℝ) (z : Fin d → ℂ) :
    complexVecToRe (c • z) = c • complexVecToRe z := by
  ext i; simp

@[simp]
lemma complexVecToIm_add {d : ℕ} (w z : Fin d → ℂ) :
    complexVecToIm (w + z) = complexVecToIm w + complexVecToIm z := by ext i; simp

@[simp]
lemma complexVecToIm_smul {d : ℕ} (c : ℝ) (z : Fin d → ℂ) :
    complexVecToIm (c • z) = c • complexVecToIm z := by
  ext i; simp

/-- Cartesian decomposition of a complex vector into its real and imaginary parts. -/
theorem eq_realVecToℂ_add_I_smul {d : ℕ} (z : Fin d → ℂ) :
    z = realVecToℂ (complexVecToRe z) + Complex.I • realVecToℂ (complexVecToIm z) := by
  ext i
  simp [mul_comm Complex.I]

@[simp]
lemma complexVecToRe_map_ofReal_mulVec {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ)
    (z : Fin d → ℂ) :
    complexVecToRe ((M.map Complex.ofRealHom) *ᵥ z) = M *ᵥ complexVecToRe z := by
  ext i
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma complexVecToIm_map_ofReal_mulVec {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ)
    (z : Fin d → ℂ) :
    complexVecToIm ((M.map Complex.ofRealHom) *ᵥ z) = M *ᵥ complexVecToIm z := by
  ext i
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma realVecToℂ_mulVec {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ) (x : Fin d → ℝ) :
    realVecToℂ (M *ᵥ x) = (M.map Complex.ofRealHom) *ᵥ realVecToℂ x := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Euclidean squared norm of a complex vector decomposed into real and imaginary parts. -/
theorem sum_norm_sq_eq_dotProduct_re_add_im {d : ℕ} (z : Fin d → ℂ) :
    ∑ i : Fin d, ‖z i‖ ^ 2 =
      complexVecToRe z ⬝ᵥ complexVecToRe z + complexVecToIm z ⬝ᵥ complexVecToIm z := by
  simp only [Complex.sq_norm, Complex.normSq_apply, dotProduct, complexVecToRe_apply,
    complexVecToIm_apply, Finset.sum_add_distrib]

/-- Euclidean squared norm of an embedded real vector equals its dot product with itself. -/
theorem sum_norm_sq_realVecToℂ {d : ℕ} (x : Fin d → ℝ) :
    ∑ i : Fin d, ‖realVecToℂ x i‖ ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, pow_two]

end VectorBridges

section Trajectories

variable {n m : ℕ}

/-- Real state trajectory of `sys` starting from `x₀` under input `u`. -/
def stateSeq (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u k

/-- Definitional unfolding of `stateSeq`. -/
theorem stateSeq_def (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    stateSeq sys x₀ u = Matrix.controlTrajectory sys.A sys.B x₀ u := by
  funext k; show stateSeq sys x₀ u k = _; rw [stateSeq]

@[simp, grind =]
lemma stateSeq_zero (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    stateSeq sys x₀ u 0 = x₀ := by rw [stateSeq_def sys]; rfl

@[simp, grind =]
lemma stateSeq_succ (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    stateSeq sys x₀ u (k + 1) = sys.A *ᵥ stateSeq sys x₀ u k + sys.B *ᵥ u k := by
  rw [stateSeq_def sys]; rfl

/-- Real output trajectory `y_k = C x_k + D u_k` of `sys` starting from `x₀` under input `u`. -/
def outputSeq (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    Fin m → ℝ :=
  Matrix.ltiOutput sys.A sys.B sys.C sys.D x₀ u k

/-- Definitional unfolding of `outputSeq`. -/
theorem outputSeq_def (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeq sys x₀ u k = sys.C *ᵥ stateSeq sys x₀ u k + sys.D *ᵥ u k := by
  rw [outputSeq, stateSeq_def]; exact Matrix.ltiOutput_apply sys.A sys.B sys.C sys.D x₀ u k

@[simp, grind =]
lemma outputSeq_apply (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeq sys x₀ u k = sys.C *ᵥ stateSeq sys x₀ u k + sys.D *ᵥ u k :=
  outputSeq_def sys x₀ u k

/-- Bridge theorem identifying `outputSeq` with `Matrix.ltiOutput`. -/
theorem outputSeq_eq_ltiOutput (sys : StateSpaceSystem n m) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    outputSeq sys x₀ u = Matrix.ltiOutput sys.A sys.B sys.C sys.D x₀ u := by
  funext k; show outputSeq sys x₀ u k = _; rw [outputSeq]

lemma outputSeq_add (sys : StateSpaceSystem n m) (x₁ x₂ : Fin n → ℝ)
    (u₁ u₂ : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeq sys (x₁ + x₂) (u₁ + u₂) k = outputSeq sys x₁ u₁ k + outputSeq sys x₂ u₂ k := by
  simp only [outputSeq_apply sys, stateSeq, Matrix.controlTrajectory_add, Pi.add_apply,
    Matrix.mulVec_add]
  abel

lemma outputSeq_smul (sys : StateSpaceSystem n m) (c : ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeq sys (c • x₀) (c • u) k = c • outputSeq sys x₀ u k := by
  simp only [outputSeq_apply sys, stateSeq, Matrix.controlTrajectory_smul, Pi.smul_apply,
    Matrix.mulVec_smul, smul_add]

lemma outputSeq_sub (sys : StateSpaceSystem n m) (x₁ x₂ : Fin n → ℝ)
    (u₁ u₂ : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeq sys (x₁ - x₂) (u₁ - u₂) k = outputSeq sys x₁ u₁ k - outputSeq sys x₂ u₂ k := by
  rw [sub_eq_add_neg, sub_eq_add_neg, outputSeq_add sys,
    show -x₂ = (-1 : ℝ) • x₂ by simp, show -u₂ = (-1 : ℝ) • u₂ by simp,
    outputSeq_smul sys, neg_one_smul, ← sub_eq_add_neg]

/-- Zero-initial-condition complex state trajectory of `sys` under complex input `u`. -/
def stateSeqℂ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) : Fin n → ℂ :=
  Matrix.controlTrajectory (sys.A.map Complex.ofRealHom) (sys.B.map Complex.ofRealHom) 0 u k

/-- Definitional unfolding of `stateSeqℂ`. -/
theorem stateSeqℂ_def (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) :
    stateSeqℂ sys u =
      Matrix.controlTrajectory (sys.A.map Complex.ofRealHom) (sys.B.map Complex.ofRealHom) 0 u := by
  funext k; show stateSeqℂ sys u k = _; rw [stateSeqℂ]

@[simp, grind =]
lemma stateSeqℂ_zero (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) :
    stateSeqℂ sys u 0 = 0 := by rw [stateSeqℂ_def sys]; rfl

@[simp, grind =]
lemma stateSeqℂ_succ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    stateSeqℂ sys u (k + 1) =
      (sys.A.map Complex.ofRealHom) *ᵥ stateSeqℂ sys u k +
        (sys.B.map Complex.ofRealHom) *ᵥ u k := by rw [stateSeqℂ_def sys]; rfl

/-- Zero-initial-condition complex output trajectory `y_k = C x_k + D u_k` of `sys`. -/
def outputSeqℂ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) : Fin m → ℂ :=
  Matrix.ltiOutput (sys.A.map Complex.ofRealHom) (sys.B.map Complex.ofRealHom)
    (sys.C.map Complex.ofRealHom) (sys.D.map Complex.ofRealHom) 0 u k

/-- Definitional unfolding of `outputSeqℂ`. -/
theorem outputSeqℂ_def (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys u k =
      (sys.C.map Complex.ofRealHom) *ᵥ stateSeqℂ sys u k +
        (sys.D.map Complex.ofRealHom) *ᵥ u k := by
  rw [outputSeqℂ, stateSeqℂ_def]
  exact Matrix.ltiOutput_apply (sys.A.map Complex.ofRealHom) (sys.B.map Complex.ofRealHom)
    (sys.C.map Complex.ofRealHom) (sys.D.map Complex.ofRealHom) 0 u k

@[simp, grind =]
lemma outputSeqℂ_apply (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys u k =
      (sys.C.map Complex.ofRealHom) *ᵥ stateSeqℂ sys u k +
        (sys.D.map Complex.ofRealHom) *ᵥ u k :=
  outputSeqℂ_def sys u k

/-- Bridge theorem identifying `outputSeqℂ` with `Matrix.ltiOutput` over `ℂ`. -/
theorem outputSeqℂ_eq_ltiOutput (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) :
    outputSeqℂ sys u =
      Matrix.ltiOutput (sys.A.map Complex.ofRealHom) (sys.B.map Complex.ofRealHom)
        (sys.C.map Complex.ofRealHom) (sys.D.map Complex.ofRealHom) 0 u := by
  funext k; show outputSeqℂ sys u k = _; rw [outputSeqℂ]

@[simp]
lemma stateSeqℂ_realVecToℂ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    stateSeqℂ sys (fun j ↦ realVecToℂ (u j)) k = realVecToℂ (stateSeq sys 0 u k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [stateSeqℂ_succ sys, ih, realVecToℂ_mulVec, realVecToℂ_add, stateSeq_succ sys]

lemma outputSeqℂ_realVecToℂ (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    outputSeqℂ sys (fun j ↦ realVecToℂ (u j)) k = realVecToℂ (outputSeq sys 0 u k) := by
  simp only [outputSeqℂ_apply sys, stateSeqℂ_realVecToℂ sys, realVecToℂ_mulVec, realVecToℂ_add,
    outputSeq_apply sys]

/-- Explicit convolution sum representation of the zero-state output trajectory `outputSeqℂ`. -/
theorem outputSeqℂ_eq_sum (sys : StateSpaceSystem n m) (u : ℕ → Fin m → ℂ) (k : ℕ) :
    outputSeqℂ sys u k =
      (∑ j ∈ Finset.range k,
        ((sys.C * sys.A ^ (k - 1 - j) * sys.B).map Complex.ofRealHom) *ᵥ u j) +
        (sys.D.map Complex.ofRealHom) *ᵥ u k := by
  rw [outputSeqℂ_apply, stateSeqℂ_def, Matrix.controlTrajectory_eq_pow_add_sum,
    Matrix.mulVec_zero, zero_add]
  congr 1
  let Cℂ := sys.C.map Complex.ofRealHom
  let Aℂ := sys.A.map Complex.ofRealHom
  let Bℂ := sys.B.map Complex.ofRealHom
  have hmap : Cℂ *ᵥ ∑ j ∈ Finset.range k, (Aℂ ^ (k - 1 - j) * Bℂ) *ᵥ u j =
      ∑ j ∈ Finset.range k, Cℂ *ᵥ ((Aℂ ^ (k - 1 - j) * Bℂ) *ᵥ u j) :=
    map_sum Cℂ.mulVecLin _ _
  rw [hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  simp only [Aℂ, Bℂ, Cℂ, Matrix.map_mul, Matrix.map_pow]

private lemma tendsto_sum_range_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ℕ) (f : ℕ → ℕ → E)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mulVec {p d : Type*} [Fintype d] {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix p d 𝕜) :
    Continuous (fun v : d → 𝕜 ↦ M *ᵥ v) := by
  classical
  exact M.mulVecLin.toContinuousLinearMap.continuous

private lemma tendsto_mulVec_zero {p d : Type*} [Fintype d] {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix p d 𝕜) {v : ℕ → d → 𝕜} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k ↦ M *ᵥ v k) atTop (𝓝 0) := by
  have h := (continuous_mulVec M).tendsto 0 |>.comp hv
  simpa only [Function.comp_def, Matrix.mulVec_zero] using h

/-- Observability-based state decay for square-summable input–output trajectories: if `(A, C)`
is observable and both `u` and `outputSeqℂ sys u` have summable squared norms, then
`stateSeqℂ sys u k → 0` as `k → ∞`. -/
theorem tendsto_stateSeqℂ_zero_of_l2 {sys : StateSpaceSystem n m}
    (hObs : Matrix.IsObservable sys.A sys.C) {u : ℕ → Fin m → ℂ}
    (hu : Summable (fun k ↦ ‖u k‖ ^ 2))
    (hy : Summable (fun k ↦ ‖outputSeqℂ sys u k‖ ^ 2)) :
    Tendsto (fun k ↦ stateSeqℂ sys u k) atTop (𝓝 0) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto 0).comp hu.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hy0 : Tendsto (fun k ↦ outputSeqℂ sys u k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto 0).comp hy.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := sys.A.map Complex.ofRealHom
  let Bℂ : Matrix (Fin n) (Fin m) ℂ := sys.B.map Complex.ofRealHom
  let Cℂ : Matrix (Fin m) (Fin n) ℂ := sys.C.map Complex.ofRealHom
  let Dℂ : Matrix (Fin m) (Fin m) ℂ := sys.D.map Complex.ofRealHom
  have hobs_j : ∀ j : ℕ,
      Tendsto (fun k ↦ ((sys.C * sys.A ^ j).map Complex.ofRealHom) *ᵥ stateSeqℂ sys u k)
        atTop (𝓝 0) := fun j ↦ by
    have heq : ∀ k,
        ((sys.C * sys.A ^ j).map Complex.ofRealHom) *ᵥ stateSeqℂ sys u k =
          outputSeqℂ sys u (k + j) -
            (Cℂ *ᵥ ∑ i ∈ Finset.range j, (Aℂ ^ (j - 1 - i) * Bℂ) *ᵥ u (k + i) +
              Dℂ *ᵥ u (k + j)) := fun k ↦ by
      have htraj : stateSeqℂ sys u (k + j) =
          (Aℂ ^ j) *ᵥ stateSeqℂ sys u k +
            ∑ i ∈ Finset.range j, (Aℂ ^ (j - 1 - i) * Bℂ) *ᵥ u (k + i) := by
        rw [stateSeqℂ_def, Matrix.controlTrajectory_add_time,
          Matrix.controlTrajectory_eq_pow_add_sum]
      have hout : outputSeqℂ sys u (k + j) = Cℂ *ᵥ stateSeqℂ sys u (k + j) + Dℂ *ᵥ u (k + j) :=
        outputSeqℂ_apply sys u (k + j)
      rw [hout, htraj, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      simp only [Aℂ, Bℂ, Cℂ, Dℂ, Matrix.map_mul, Matrix.map_pow]
      rw [add_assoc, add_sub_cancel_right]
    simp_rw [heq]
    have hyj : Tendsto (fun k ↦ outputSeqℂ sys u (k + j)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat j).mpr hy0
    have hsum : Tendsto
        (fun k ↦ ∑ i ∈ Finset.range j, (Aℂ ^ (j - 1 - i) * Bℂ) *ᵥ u (k + i))
        atTop (𝓝 0) :=
      tendsto_sum_range_zero (Finset.range j)
        (fun i k ↦ (Aℂ ^ (j - 1 - i) * Bℂ) *ᵥ u (k + i)) fun i _ ↦
          tendsto_mulVec_zero (Aℂ ^ (j - 1 - i) * Bℂ) ((tendsto_add_atTop_iff_nat i).mpr hu0)
    have hCsum : Tendsto
        (fun k ↦ Cℂ *ᵥ ∑ i ∈ Finset.range j, (Aℂ ^ (j - 1 - i) * Bℂ) *ᵥ u (k + i))
        atTop (𝓝 0) :=
      tendsto_mulVec_zero Cℂ hsum
    have hDj : Tendsto (fun k ↦ Dℂ *ᵥ u (k + j)) atTop (𝓝 0) :=
      tendsto_mulVec_zero Dℂ ((tendsto_add_atTop_iff_nat j).mpr hu0)
    simpa using hyj.sub (hCsum.add hDj)
  let O := Matrix.observabilityMatrix sys.A sys.C
  let xr : ℕ → Fin n → ℝ := fun k ↦ complexVecToRe (stateSeqℂ sys u k)
  let xi : ℕ → Fin n → ℝ := fun k ↦ complexVecToIm (stateSeqℂ sys u k)
  have hOxr : Tendsto (fun k ↦ O *ᵥ xr k) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro p
    have hp : (fun k ↦ (O *ᵥ xr k) p) =
        fun k ↦ (((sys.C * sys.A ^ (p.1 : ℕ)).map Complex.ofRealHom) *ᵥ
          stateSeqℂ sys u k) p.2 |>.re := by
      ext k
      rw [Matrix.observabilityMatrix_mulVec_apply,
        ← complexVecToRe_map_ofReal_mulVec (sys.C * sys.A ^ (p.1 : ℕ)) (stateSeqℂ sys u k)]
      rfl
    rw [hp]
    have hcoord := (tendsto_pi_nhds.mp (hobs_j p.1)) p.2
    have hre := Complex.reCLM.continuous.tendsto 0 |>.comp hcoord
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.zero_re, Pi.zero_apply] using hre
  have hOxi : Tendsto (fun k ↦ O *ᵥ xi k) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro p
    have hp : (fun k ↦ (O *ᵥ xi k) p) =
        fun k ↦ (((sys.C * sys.A ^ (p.1 : ℕ)).map Complex.ofRealHom) *ᵥ
          stateSeqℂ sys u k) p.2 |>.im := by
      ext k
      rw [Matrix.observabilityMatrix_mulVec_apply,
        ← complexVecToIm_map_ofReal_mulVec (sys.C * sys.A ^ (p.1 : ℕ)) (stateSeqℂ sys u k)]
      rfl
    rw [hp]
    have hcoord := (tendsto_pi_nhds.mp (hobs_j p.1)) p.2
    have him := Complex.imCLM.continuous.tendsto 0 |>.comp hcoord
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.zero_im, Pi.zero_apply] using him
  have hInj : Function.Injective O.mulVec :=
    (Matrix.observabilityRank_eq_card_iff_mulVec_injective sys.A sys.C).mp
      ((Matrix.observabilityRank_eq_card_iff_isObservable sys.A sys.C).mpr hObs)
  have hPos : (Oᵀ * O).PosDef := Matrix.PosDef.conjTranspose_mul_self O hInj
  have hdet : IsUnit (Oᵀ * O).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  let L : Matrix (Fin n) (Fin (Fintype.card (Fin n)) × Fin m) ℝ := (Oᵀ * O)⁻¹ * Oᵀ
  have hLO : ∀ v : Fin n → ℝ, L *ᵥ (O *ᵥ v) = v := fun v ↦ by
    dsimp [L]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((Oᵀ * O)⁻¹) Oᵀ O,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hxr0 : Tendsto xr atTop (𝓝 0) := by
    simpa only [hLO] using tendsto_mulVec_zero L hOxr
  have hxi0 : Tendsto xi atTop (𝓝 0) := by
    simpa only [hLO] using tendsto_mulVec_zero L hOxi
  have hre_cont : Continuous (realVecToℂ : (Fin n → ℝ) → (Fin n → ℂ)) :=
    continuous_pi fun i ↦ Complex.ofRealCLM.continuous.comp (continuous_apply i)
  have hdecomp : (fun k ↦ stateSeqℂ sys u k) =
      fun k ↦ realVecToℂ (xr k) + Complex.I • realVecToℂ (xi k) :=
    funext fun k ↦ eq_realVecToℂ_add_I_smul (stateSeqℂ sys u k)
  rw [hdecomp]
  have h1 : Tendsto (fun k ↦ realVecToℂ (xr k)) atTop (𝓝 0) := by
    have h := hre_cont.tendsto 0 |>.comp hxr0
    simpa only [Function.comp_def, realVecToℂ_zero] using h
  have h2 : Tendsto (fun k ↦ realVecToℂ (xi k)) atTop (𝓝 0) := by
    have h := hre_cont.tendsto 0 |>.comp hxi0
    simpa only [Function.comp_def, realVecToℂ_zero] using h
  simpa only [smul_zero, add_zero] using h1.add (h2.const_smul Complex.I)

end Trajectories

/-! ### Section 3: Gain LMIs, Quadratic Forms, and Inverse-System Congruence -/

section GainLMIs

variable {n m : ℕ}

/-- Discrete-time Bounded Real Lemma / maximum-gain LMI block matrix for `(sys, P, γ)`. -/
def maxGainLMI (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (sys.Aᵀ * P * sys.A - P + sys.Cᵀ * sys.C)
    (sys.Aᵀ * P * sys.B + sys.Cᵀ * sys.D)
    (sys.Bᵀ * P * sys.A + sys.Dᵀ * sys.C)
    (sys.Bᵀ * P * sys.B + sys.Dᵀ * sys.D - (γ ^ 2) • 1)

/-- Definitional unfolding of `maxGainLMI`. -/
theorem maxGainLMI_def (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    maxGainLMI sys P γ =
      Matrix.fromBlocks
        (sys.Aᵀ * P * sys.A - P + sys.Cᵀ * sys.C)
        (sys.Aᵀ * P * sys.B + sys.Cᵀ * sys.D)
        (sys.Bᵀ * P * sys.A + sys.Dᵀ * sys.C)
        (sys.Bᵀ * P * sys.B + sys.Dᵀ * sys.D - (γ ^ 2) • 1) := by
  show maxGainLMI sys P γ = _; rw [maxGainLMI]

/-- Discrete-time minimum-gain LMI block matrix for `(sys, P, ζ)`. -/
def minGainLMI (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (sys.Aᵀ * P * sys.A - P - sys.Cᵀ * sys.C)
    (sys.Aᵀ * P * sys.B - sys.Cᵀ * sys.D)
    (sys.Bᵀ * P * sys.A - sys.Dᵀ * sys.C)
    (sys.Bᵀ * P * sys.B - sys.Dᵀ * sys.D + (ζ ^ 2) • 1)

/-- Definitional unfolding of `minGainLMI`. -/
theorem minGainLMI_def (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ) :
    minGainLMI sys P ζ =
      Matrix.fromBlocks
        (sys.Aᵀ * P * sys.A - P - sys.Cᵀ * sys.C)
        (sys.Aᵀ * P * sys.B - sys.Cᵀ * sys.D)
        (sys.Bᵀ * P * sys.A - sys.Dᵀ * sys.C)
        (sys.Bᵀ * P * sys.B - sys.Dᵀ * sys.D + (ζ ^ 2) • 1) := by
  show minGainLMI sys P ζ = _; rw [minGainLMI]

/-- Symmetry of `maxGainLMI sys P γ` when `P` is symmetric. -/
theorem maxGainLMI_isSymm {sys : StateSpaceSystem n m} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (γ : ℝ) :
    (maxGainLMI sys P γ).IsSymm := by
  rw [Matrix.IsSymm, maxGainLMI_def, Matrix.fromBlocks_transpose]
  ext (i | i) (j | j) <;>
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hP.eq, Matrix.mul_assoc]

/-- Symmetry of `minGainLMI sys P ζ` when `P` is symmetric. -/
theorem minGainLMI_isSymm {sys : StateSpaceSystem n m} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (ζ : ℝ) :
    (minGainLMI sys P ζ).IsSymm := by
  rw [Matrix.IsSymm, minGainLMI_def, Matrix.fromBlocks_transpose]
  ext (i | i) (j | j) <;>
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hP.eq, Matrix.mul_assoc]

private lemma dotProduct_fromBlocks_mulVec
    (M₁₁ : Matrix (Fin n) (Fin n) ℝ) (M₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (M₂₁ : Matrix (Fin m) (Fin n) ℝ) (M₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Sum.elim x u ⬝ᵥ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ Sum.elim x u) =
      x ⬝ᵥ (M₁₁ *ᵥ x) + x ⬝ᵥ (M₁₂ *ᵥ u) + u ⬝ᵥ (M₂₁ *ᵥ x) + u ⬝ᵥ (M₂₂ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, mul_add, Finset.sum_add_distrib]
  ring

private lemma dotProduct_transpose_mul_mulVec {p q r : ℕ}
    (K : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin p) (Fin r) ℝ)
    (v : Fin q → ℝ) (w : Fin r → ℝ) :
    v ⬝ᵥ ((Kᵀ * L) *ᵥ w) = (K *ᵥ v) ⬝ᵥ (L *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_mul_mulVec {p q r : ℕ}
    (K : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin r) ℝ) (v : Fin q → ℝ) (w : Fin r → ℝ) :
    v ⬝ᵥ ((Kᵀ * P * L) *ᵥ w) = (K *ᵥ v) ⬝ᵥ (P *ᵥ (L *ᵥ w)) := by
  rw [Matrix.mul_assoc, dotProduct_transpose_mul_mulVec, Matrix.mulVec_mulVec]

/-- Quadratic form expansion of `maxGainLMI sys P γ` on `(x, u)`. -/
theorem quadForm_maxGainLMI_eq (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Sum.elim x u ⬝ᵥ (maxGainLMI sys P γ *ᵥ Sum.elim x u) =
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        (sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u) - γ ^ 2 * (u ⬝ᵥ u) := by
  rw [maxGainLMI_def, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mulVec]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add]
  ring

/-- Quadratic form expansion of `minGainLMI sys P ζ` on `(x, u)`. -/
theorem quadForm_minGainLMI_eq (sys : StateSpaceSystem n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (ζ : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Sum.elim x u ⬝ᵥ (minGainLMI sys P ζ *ᵥ Sum.elim x u) =
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) -
        (sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u) + ζ ^ 2 * (u ⬝ᵥ u) := by
  rw [minGainLMI_def, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mulVec]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add]
  ring

private lemma neg_lmi_posSemidef_iff {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hM : M.IsSymm) :
    (-M).PosSemidef ↔
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ), Sum.elim x u ⬝ᵥ (M *ᵥ Sum.elim x u) ≤ 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (-M).IsHermitian := hM.neg
  simp only [hHerm, true_and, star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
  refine ⟨fun h x u ↦ h (Sum.elim x u), fun h v ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr v]
  exact h (v ∘ Sum.inl) (v ∘ Sum.inr)

private lemma posSemidef_real_iff {P : Matrix (Fin n) (Fin n) ℝ} :
    P.PosSemidef ↔ P.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  rfl

private lemma invSystem_quadForm_rel {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (Ptilde : Matrix (Fin n) (Fin n) ℝ) {ζ : ℝ} (hζ : ζ ≠ 0)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    let u := sys.invSystem.C *ᵥ x + sys.invSystem.D *ᵥ y
    Sum.elim x u ⬝ᵥ (minGainLMI sys ((ζ ^ 2) • Ptilde) ζ *ᵥ Sum.elim x u) =
      ζ ^ 2 * (Sum.elim x y ⬝ᵥ (maxGainLMI sys.invSystem Ptilde ζ⁻¹ *ᵥ Sum.elim x y)) := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD : sys.D * sys.D⁻¹ = 1 := Matrix.mul_nonsing_inv sys.D hdet
  intro u
  have hAB : sys.A *ᵥ x + sys.B *ᵥ u = sys.invSystem.A *ᵥ x + sys.invSystem.B *ᵥ y := by
    dsimp [u, StateSpaceSystem.invSystem]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_neg]
    abel
  have hCD : sys.C *ᵥ x + sys.D *ᵥ u = y := by
    dsimp [u, StateSpaceSystem.invSystem]
    rw [Matrix.mulVec_add, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDD, Matrix.one_mul,
      Matrix.one_mulVec]
    abel
  rw [quadForm_minGainLMI_eq, quadForm_maxGainLMI_eq, hAB, hCD]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_pow]
  have hu_def : sys.invSystem.C *ᵥ x + sys.invSystem.D *ᵥ y = u := rfl
  rw [hu_def]
  field_simp [hζ]
  ring

private lemma invSystem_u_eq {sys : StateSpaceSystem n m} (hD : IsUnit sys.D)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    u = sys.invSystem.C *ᵥ x + sys.invSystem.D *ᵥ (sys.C *ᵥ x + sys.D *ᵥ u) := by
  have hdet : IsUnit sys.D.det := (Matrix.isUnit_iff_isUnit_det sys.D).mp hD
  have hDD' : sys.D⁻¹ * sys.D = 1 := Matrix.nonsing_inv_mul sys.D hdet
  dsimp [StateSpaceSystem.invSystem]
  simp only [Matrix.mulVec_add, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    hDD', Matrix.one_mulVec]
  abel

/-- Inverse-system block congruence equivalence between the symmetric-matrix minimum-gain LMI
for `sys` at level `ζ ≠ 0` and the symmetric-matrix maximum-gain LMI for `sys.invSystem` at level
`ζ⁻¹` when `sys.D` is invertible. -/
theorem symm_minGainLMI_iff_maxGainLMI_invSystem {sys : StateSpaceSystem n m}
    (hD : IsUnit sys.D) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∃ P, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef) ↔
      (∃ Ptilde, Ptilde.IsSymm ∧ (-maxGainLMI sys.invSystem Ptilde ζ⁻¹).PosSemidef) := by
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
  constructor
  · rintro ⟨P, hPsymm, hLMI⟩
    refine ⟨(ζ⁻¹ ^ 2) • P, hPsymm.smul _, ?_⟩
    rw [neg_lmi_posSemidef_iff (maxGainLMI_isSymm (hPsymm.smul _) _)]
    rw [neg_lmi_posSemidef_iff (minGainLMI_isSymm hPsymm _)] at hLMI
    intro x y
    have hPeq : (ζ ^ 2) • ((ζ⁻¹ ^ 2) • P) = P := by
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, one_smul]
    have hrel := invSystem_quadForm_rel hD ((ζ⁻¹ ^ 2) • P) hζ x y
    rw [hPeq] at hrel
    have hle := hLMI x (sys.invSystem.C *ᵥ x + sys.invSystem.D *ᵥ y)
    rw [hrel] at hle
    exact nonpos_of_mul_nonpos_right hle hζ2
  · rintro ⟨Ptilde, hPsymm, hLMI⟩
    refine ⟨(ζ ^ 2) • Ptilde, hPsymm.smul _, ?_⟩
    rw [neg_lmi_posSemidef_iff (minGainLMI_isSymm (hPsymm.smul _) _)]
    rw [neg_lmi_posSemidef_iff (maxGainLMI_isSymm hPsymm _)] at hLMI
    intro x u
    let y := sys.C *ᵥ x + sys.D *ᵥ u
    have hrel := invSystem_quadForm_rel hD Ptilde hζ x y
    rw [← invSystem_u_eq hD x u] at hrel
    rw [hrel]
    exact mul_nonpos_of_nonneg_of_nonpos hζ2.le (hLMI x y)

/-- Inverse-system block congruence equivalence between the positive-semidefinite minimum-gain
LMI for `sys` at level `ζ > 0` and the positive-semidefinite maximum-gain LMI for `sys.invSystem`
at level `ζ⁻¹` when `sys.D` is invertible. -/
theorem minGainLMI_iff_maxGainLMI_invSystem {sys : StateSpaceSystem n m}
    (hD : IsUnit sys.D) {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ P, P.PosSemidef ∧ (-minGainLMI sys P ζ).PosSemidef) ↔
      (∃ Ptilde, Ptilde.PosSemidef ∧ (-maxGainLMI sys.invSystem Ptilde ζ⁻¹).PosSemidef) := by
  have hζne : ζ ≠ 0 := hζ.ne'
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζne
  have hζinv2 : 0 < ζ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hζne)
  constructor
  · rintro ⟨P, hP, hLMI⟩
    have hPsymm : P.IsSymm := (posSemidef_real_iff.mp hP).1
    refine ⟨(ζ⁻¹ ^ 2) • P, hP.smul hζinv2.le, ?_⟩
    rw [neg_lmi_posSemidef_iff (maxGainLMI_isSymm (hPsymm.smul _) _)]
    rw [neg_lmi_posSemidef_iff (minGainLMI_isSymm hPsymm _)] at hLMI
    intro x y
    have hPeq : (ζ ^ 2) • ((ζ⁻¹ ^ 2) • P) = P := by
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hζne, one_pow, one_smul]
    have hrel := invSystem_quadForm_rel hD ((ζ⁻¹ ^ 2) • P) hζne x y
    rw [hPeq] at hrel
    have hle := hLMI x (sys.invSystem.C *ᵥ x + sys.invSystem.D *ᵥ y)
    rw [hrel] at hle
    exact nonpos_of_mul_nonpos_right hle hζ2
  · rintro ⟨Ptilde, hPtilde, hLMI⟩
    have hPsymm : Ptilde.IsSymm := (posSemidef_real_iff.mp hPtilde).1
    refine ⟨(ζ ^ 2) • Ptilde, hPtilde.smul hζ2.le, ?_⟩
    rw [neg_lmi_posSemidef_iff (minGainLMI_isSymm (hPsymm.smul _) _)]
    rw [neg_lmi_posSemidef_iff (maxGainLMI_isSymm hPsymm _)] at hLMI
    intro x u
    let y := sys.C *ᵥ x + sys.D *ᵥ u
    have hrel := invSystem_quadForm_rel hD Ptilde hζne x y
    rw [← invSystem_u_eq hD x u] at hrel
    rw [hrel]
    exact mul_nonpos_of_nonneg_of_nonpos hζ2.le (hLMI x y)

end GainLMIs

end Papers.arxiv_2603_05239
