module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2607_02937.Diagnostics
public import Papers.arxiv_2607_02937.SpinAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Closed-Form 3D Spiral Model and End-to-End SPIN Preconditioning

This module formalizes the closed-form three-dimensional spiral benchmark, its affine linear
ordinary differential equation, its exact matrix-exponential discrete flow, its rank-2 proper
orthogonal decomposition (POD) initial plane and three-dimensional out-of-span escape, and its
Galerkin reduced-order model wired end-to-end into `spinRun`, `baselineRun`, and `staticRun`,
using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02937».spiralTrajectory`, `Papers.«arxiv-2607.02937».spiralMatrixA`,
  `Papers.«arxiv-2607.02937».spiralDriftVec`,
  `Papers.«arxiv-2607.02937».hasDerivAt_spiralTrajectory`: exact 3D helical trajectory
  `q(t) = (cos t, sin t, α t)ᵀ` and verification of the affine ODE `q'(t) = A q(t) + b`.
* `Papers.«arxiv-2607.02937».spiralFlowMatrix`, `Papers.«arxiv-2607.02937».spiralRotationMatrix`,
  `Papers.«arxiv-2607.02937».spiralFlowMatrix_eq_rotation`,
  `Papers.«arxiv-2607.02937».spiralFOMStep`,
  `Papers.«arxiv-2607.02937».spiralDiscreteTrajectory`: matrix-exponential flow
  `G = exp(dt • A)`, closed-form planar rotation identity, orthogonality and unit determinant,
  and zero time-integration error of the affine discrete flow `q^{k+1} = G q^k + c`.
* `Papers.«arxiv-2607.02937».spiralPhi0`, `Papers.«arxiv-2607.02937».spiralSigma0`,
  `Papers.«arxiv-2607.02937».range_spiralPhi0_eq_span`,
  `Papers.«arxiv-2607.02937».isOutOfSpanSnapshot_spiralPhi0_third`,
  `Papers.«arxiv-2607.02937».exists_spiralTrajectory_not_mem_range`: rank-2 POD basis and
  singular values from two initial snapshots, minor and 3-snapshot determinant formulas,
  exact plane identity `span(Φ₀) = span{q¹, q²}`, third-snapshot out-of-span escape, and
  universal 3D non-coplanarity against any rank-2 subspace.
* `Papers.«arxiv-2607.02937».spiralGalerkinStep`,
  `Papers.«arxiv-2607.02937».spiral_preCorrection_equivalence`,
  `Papers.«arxiv-2607.02937».spiral_firstCorrection_query_eq`,
  `Papers.«arxiv-2607.02937».spiral_benchmark_endToEnd`: Galerkin reduced step, orthogonal
  rotation equivariance, exact trajectory and correction-query agreement between SPIN, baseline,
  and static ROMs prior to the first out-of-span correction together with multi-step rotating
  in-span covariance diagonalization, and unconditional specialization to the benchmark
  parameters.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Section 2.2, Section 4.1 Eqs. `\label{eq:methods_spiral_trajectory}`–
  `\label{eq:methods_spiral_discrete}`, Appendix `\label{app:spiral_details}`, and Table
  `\label{tab:supp_benchmark_parameters}`: `spiralTrajectory`, `spiralMatrixA`, `spiralDriftVec`,
  `spiralAlpha`, `spiralDt`, `spiralT0`, `spiralGammaIn`, `spiralGammaOut`,
  `hasDerivAt_spiralTrajectory`, `spiralFlowMatrix`, `spiralRotationMatrix`,
  `spiralFlowMatrix_eq_rotation`, `spiralStepDrift`, `spiralFOMStep`,
  `spiralFOMStep_spiralTrajectory`, `spiralDiscreteTrajectory`, `spiralDiscreteTrajectory_eq`.
* Section 2.2, Section 4.2 Eq. `\label{eq:methods_initial_plane}`, and Appendix
  `\label{app:spiral_details}` Eqs. `\label{eq:si_spiral_phi0}`–`\label{eq:si_spiral_sigma0}`:
  `spiralTrainPair`, `spiralPhi0`, `spiralSigma0`, `isOrthonormalCols_spiralPhi0`,
  `det_submatrix_trainingSnapshotMat_spiralTrainPair`, `rank_trainingSnapshotMat_spiralTrainPair`,
  `spiralSigma0_pos`, `range_spiralPhi0_eq_span`, `spiralThreeSnapshotMat`,
  `det_spiralThreeSnapshotMat`, `isOutOfSpanSnapshot_spiralPhi0_third`,
  `spiral_benchmark_initial_properties`, `exists_spiralTrajectory_not_mem_range`.
* Section 2.2 Eq. `\label{eq:spiral_covariance_results}`, Section 2.3, Section 4.2 Eqs.
  `\label{eq:methods_spiral_rom}`–`\label{eq:methods_spiral_rom_state}`, Section 4.6 Eq.
  `\label{eq:spiral_rom_initialized_correction_methods}`, and Appendix B.1–B.2:
  `spiralReducedMatrix`, `spiralReducedDrift`, `spiralGalerkinStep`, `mulVec_spiralGalerkinStep`,
  `spiralGalerkinStep_mul_orthogonal`, `spiralGalerkinStep_first_eq_romEncode_second`,
  `spiralROMStep`, `spiralFOMQuery`, `spiralQDEIMSelect`, `spiralInitialIterate`,
  `spiral_preCorrection_equivalence`, `spiral_firstCorrection_query_eq`,
  `spiral_benchmark_endToEnd`.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix

/-! ### 1. Continuous 3D Spiral Trajectory and Affine Linear ODE -/

section ContinuousSpiral

/-- Exact three-dimensional spiral state `q(t) = ![cos t, sin t, α * t]`. -/
noncomputable def spiralTrajectory (α t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos t, Real.sin t, α * t]

theorem spiralTrajectory_def (α t : ℝ) :
    spiralTrajectory α t = ![Real.cos t, Real.sin t, α * t] := by rfl

@[simp, grind =]
theorem spiralTrajectory_apply_zero (α t : ℝ) :
    spiralTrajectory α t 0 = Real.cos t := by rfl

@[simp, grind =]
theorem spiralTrajectory_apply_one (α t : ℝ) :
    spiralTrajectory α t 1 = Real.sin t := by rfl

@[simp, grind =]
theorem spiralTrajectory_apply_two (α t : ℝ) :
    spiralTrajectory α t 2 = α * t := by rfl

@[simp]
theorem spiralTrajectory_zero_time (α : ℝ) :
    spiralTrajectory α 0 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

/-- Infinitesimal generator `A` of planar rotation in the first two coordinates. -/
def spiralMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0

theorem spiralMatrixA_def : spiralMatrixA =
    Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := by rfl

/-- Action of `spiralMatrixA` on any ambient vector `v ∈ ℝ³`. -/
@[simp, grind =]
theorem spiralMatrixA_mulVec (v : Fin 3 → ℝ) :
    spiralMatrixA *ᵥ v = ![-v 1, v 0, 0] := by
  ext i; fin_cases i <;> simp [spiralMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Skew-symmetry `Aᵀ = -A` of the spiral rotation generator. -/
theorem transpose_spiralMatrixA : spiralMatrixAᵀ = -spiralMatrixA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spiralMatrixA_def]

/-- Constant vertical drift vector `b(α) = ![0, 0, α]`. -/
def spiralDriftVec (α : ℝ) : Fin 3 → ℝ := ![0, 0, α]

theorem spiralDriftVec_def (α : ℝ) : spiralDriftVec α = ![0, 0, α] := by rfl

@[simp, grind =]
theorem spiralDriftVec_apply_zero (α : ℝ) : spiralDriftVec α 0 = 0 := by rfl

@[simp, grind =]
theorem spiralDriftVec_apply_one (α : ℝ) : spiralDriftVec α 1 = 0 := by rfl

@[simp, grind =]
theorem spiralDriftVec_apply_two (α : ℝ) : spiralDriftVec α 2 = α := by rfl

/-- Benchmark vertical drift rate `α = 2 / 5` (`0.4`). -/
noncomputable def spiralAlpha : ℝ := 2 / 5
theorem spiralAlpha_def : spiralAlpha = 2 / 5 := by rfl

/-- Benchmark discrete time step `Δt = 7 / 20` (`0.35`). -/
noncomputable def spiralDt : ℝ := 7 / 20
theorem spiralDt_def : spiralDt = 7 / 20 := by rfl

/-- Benchmark initial time `t₀ = 4`. -/
def spiralT0 : ℝ := 4
theorem spiralT0_def : spiralT0 = 4 := by rfl

/-- Benchmark in-span forgetting factor `γ_in = 1 / 10` (`0.1`). -/
noncomputable def spiralGammaIn : ℝ := 1 / 10
theorem spiralGammaIn_def : spiralGammaIn = 1 / 10 := by rfl

/-- Benchmark out-of-span forgetting factor `γ_out = 1`. -/
def spiralGammaOut : ℝ := 1
theorem spiralGammaOut_def : spiralGammaOut = 1 := by rfl

/-- The spiral trajectory `q(t)` satisfies the affine linear ODE `q'(t) = A q(t) + b`. -/
theorem hasDerivAt_spiralTrajectory (α t : ℝ) :
    HasDerivAt (spiralTrajectory α)
      (spiralMatrixA *ᵥ spiralTrajectory α t + spiralDriftVec α) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [spiralMatrixA_mulVec] using Real.hasDerivAt_cos t
  · simpa [spiralMatrixA_mulVec] using Real.hasDerivAt_sin t
  · simpa [spiralMatrixA_mulVec] using (hasDerivAt_id t).const_mul α

/-- Time derivative formula `deriv (spiralTrajectory α) t = A q(t) + b`. -/
theorem deriv_spiralTrajectory (α t : ℝ) :
    deriv (spiralTrajectory α) t =
      spiralMatrixA *ᵥ spiralTrajectory α t + spiralDriftVec α :=
  (hasDerivAt_spiralTrajectory α t).deriv

end ContinuousSpiral

/-! ### 2. Exact Matrix-Exponential Discrete Flow -/

section DiscreteFlow

/-- Matrix-exponential discrete linear propagator `G(dt) := exp(dt • A)`. -/
noncomputable def spiralFlowMatrix (dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (dt • spiralMatrixA)

theorem spiralFlowMatrix_def (dt : ℝ) :
    spiralFlowMatrix dt = NormedSpace.exp (dt • spiralMatrixA) := by rfl

/-- Closed-form planar rotation matrix around the third axis by angle `dt`. -/
noncomputable def spiralRotationMatrix (dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos dt | 0, 1 => -Real.sin dt
    | 1, 0 => Real.sin dt | 1, 1 => Real.cos dt
    | 2, 2 => 1 | _, _ => 0

theorem spiralRotationMatrix_def (dt : ℝ) :
    spiralRotationMatrix dt = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos dt | 0, 1 => -Real.sin dt
      | 1, 0 => Real.sin dt | 1, 1 => Real.cos dt
      | 2, 2 => 1 | _, _ => 0 := by rfl

/-- Action of `spiralRotationMatrix dt` on any vector `v ∈ ℝ³`. -/
@[simp, grind =]
theorem spiralRotationMatrix_mulVec (dt : ℝ) (v : Fin 3 → ℝ) :
    spiralRotationMatrix dt *ᵥ v =
      ![Real.cos dt * v 0 - Real.sin dt * v 1,
        Real.sin dt * v 0 + Real.cos dt * v 1, v 2] := by
  ext i
  fin_cases i
  · simp [spiralRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [spiralRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [spiralRotationMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem spiralRotationMatrix_zero : spiralRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spiralRotationMatrix_def]

theorem spiralRotationMatrix_add (s t : ℝ) :
    spiralRotationMatrix (s + t) = spiralRotationMatrix s * spiralRotationMatrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spiralRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_add, Real.sin_add] <;> ring

theorem transpose_spiralRotationMatrix (dt : ℝ) :
    (spiralRotationMatrix dt)ᵀ = spiralRotationMatrix (-dt) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spiralRotationMatrix_def]

theorem spiralRotationMatrix_mul_neg (dt : ℝ) :
    spiralRotationMatrix dt * spiralRotationMatrix (-dt) = 1 := by
  rw [← spiralRotationMatrix_add, add_neg_cancel, spiralRotationMatrix_zero]

theorem spiralRotationMatrix_neg_mul (dt : ℝ) :
    spiralRotationMatrix (-dt) * spiralRotationMatrix dt = 1 := by
  rw [← spiralRotationMatrix_add, neg_add_cancel, spiralRotationMatrix_zero]

private lemma continuous_spiralRotationMatrix : Continuous spiralRotationMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact continuous_const
  · exact Real.continuous_sin
  · exact Real.continuous_cos
  all_goals exact continuous_const

section MatrixDerivAux

open scoped Matrix.Norms.Operator

private noncomputable def matrixOfCLM :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    3
    fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖f i j‖₊) ≤
          (3 : NNReal) * ‖f‖₊ := Finset.sup_le fun i _ ↦
        (Finset.sum_le_sum fun j _ ↦
          (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)).trans_eq (by simp)
      change ‖Matrix.of f‖ ≤ (3 : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup

private lemma hasDerivAt_spiralRotationMatrix_zero :
    HasDerivAt spiralRotationMatrix spiralMatrixA 0 := by
  have hpi : HasDerivAt (fun t i j ↦ spiralRotationMatrix t i j)
      (fun i j ↦ spiralMatrixA i j) 0 := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [spiralRotationMatrix_def, spiralMatrixA_def] using Real.hasDerivAt_cos 0
    · have hneg : HasDerivAt (fun x ↦ -Real.sin x) (-Real.cos 0) 0 :=
        HasDerivAt.neg (Real.hasDerivAt_sin 0)
      simpa [spiralRotationMatrix_def, spiralMatrixA_def] using hneg
    · exact hasDerivAt_const 0 0
    · simpa [spiralRotationMatrix_def, spiralMatrixA_def] using Real.hasDerivAt_sin 0
    · simpa [spiralRotationMatrix_def, spiralMatrixA_def] using Real.hasDerivAt_cos 0
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 0
    · exact hasDerivAt_const 0 1
  exact matrixOfCLM.hasFDerivAt.comp_hasDerivAt 0 hpi

end MatrixDerivAux

/-- Closed-form evaluation of the matrix exponential `exp(dt • A) = spiralRotationMatrix dt`. -/
theorem spiralFlowMatrix_eq_rotation (dt : ℝ) :
    spiralFlowMatrix dt = spiralRotationMatrix dt := by
  open scoped Matrix.Norms.Operator in
  let u : ℝ → (Matrix (Fin 3) (Fin 3) ℝ)ˣ := fun t ↦
    ⟨spiralRotationMatrix t, spiralRotationMatrix (-t),
      spiralRotationMatrix_mul_neg t, spiralRotationMatrix_neg_mul t⟩
  have hu_cont : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_spiralRotationMatrix, continuous_spiralRotationMatrix.comp continuous_neg⟩
  let φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    { toFun := fun x ↦ u (Multiplicative.toAdd x)
      map_one' := Units.ext spiralRotationMatrix_zero
      map_mul' := fun x y ↦ Units.ext (spiralRotationMatrix_add _ _)
      continuous_toFun := hu_cont.comp continuous_toAdd }
  have hφ_eq := TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ spiralMatrixA
    hasDerivAt_spiralRotationMatrix_zero
  have hval := congrArg Units.val (congrFun (congrArg DFunLike.coe hφ_eq)
    (Multiplicative.ofAdd dt))
  have hrhs : ((TauCeti.expUnitHom spiralMatrixA (Multiplicative.ofAdd dt) :
      (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) = spiralFlowMatrix dt := by
    rw [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe]; rfl
  exact hrhs.symm.trans hval.symm

/-- Orthogonality `G(dt) ∈ O(3)` of the discrete spiral propagator. -/
theorem spiralFlowMatrix_mem_orthogonalGroup (dt : ℝ) :
    spiralFlowMatrix dt ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, spiralFlowMatrix_eq_rotation,
    transpose_spiralRotationMatrix]
  exact spiralRotationMatrix_mul_neg dt

/-- Column orthonormality of `spiralFlowMatrix dt`. -/
theorem isOrthonormalCols_spiralFlowMatrix (dt : ℝ) :
    (spiralFlowMatrix dt).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr
    ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (spiralFlowMatrix_mem_orthogonalGroup dt))

/-- Unit determinant `det(G(dt)) = 1` of the discrete spiral propagator. -/
theorem det_spiralFlowMatrix (dt : ℝ) : (spiralFlowMatrix dt).det = 1 := by
  rw [spiralFlowMatrix_eq_rotation, Matrix.det_fin_three]
  simp only [spiralRotationMatrix_def, Matrix.of_apply]
  linear_combination Real.cos_sq_add_sin_sq dt

/-- Per-step vertical drift vector `c(α, dt) = ![0, 0, α * dt]`. -/
def spiralStepDrift (α dt : ℝ) : Fin 3 → ℝ := ![0, 0, α * dt]

theorem spiralStepDrift_def (α dt : ℝ) : spiralStepDrift α dt = ![0, 0, α * dt] := by rfl

@[simp, grind =]
theorem spiralStepDrift_apply_zero (α dt : ℝ) : spiralStepDrift α dt 0 = 0 := by rfl

@[simp, grind =]
theorem spiralStepDrift_apply_one (α dt : ℝ) : spiralStepDrift α dt 1 = 0 := by rfl

@[simp, grind =]
theorem spiralStepDrift_apply_two (α dt : ℝ) : spiralStepDrift α dt 2 = α * dt := by rfl

/-- Benchmark per-step vertical drift `c = ![0, 0, 7 / 50]` (`0.14`). -/
theorem spiralStepDrift_benchmark :
    spiralStepDrift spiralAlpha spiralDt = ![0, 0, 7 / 50] := by
  ext i; fin_cases i <;> norm_num [spiralStepDrift_def, spiralAlpha_def, spiralDt_def]

/-- Exact discrete full-order affine step `q ↦ G(dt) *ᵥ q + c(α, dt)`. -/
noncomputable def spiralFOMStep (α dt : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spiralFlowMatrix dt *ᵥ q + spiralStepDrift α dt

theorem spiralFOMStep_def (α dt : ℝ) (q : Fin 3 → ℝ) :
    spiralFOMStep α dt q = spiralFlowMatrix dt *ᵥ q + spiralStepDrift α dt := by rfl

/-- Exactness of the discrete flow: advancing `q(t)` by one `spiralFOMStep` lands identically on
`q(t + dt)` with zero time-integration error. -/
theorem spiralFOMStep_spiralTrajectory (α t dt : ℝ) :
    spiralFOMStep α dt (spiralTrajectory α t) = spiralTrajectory α (t + dt) := by
  rw [spiralFOMStep_def, spiralFlowMatrix_eq_rotation, spiralRotationMatrix_mulVec]
  ext i
  fin_cases i
  · change (Real.cos dt * Real.cos t - Real.sin dt * Real.sin t) + 0 = Real.cos (t + dt)
    rw [Real.cos_add]; ring
  · change (Real.sin dt * Real.cos t + Real.cos dt * Real.sin t) + 0 = Real.sin (t + dt)
    rw [Real.sin_add]; ring
  · change α * t + α * dt = α * (t + dt); ring

/-- Discrete full-order trajectory generated by iterating `spiralFOMStep` from `q(t₀)`. -/
noncomputable def spiralDiscreteTrajectory (α t₀ dt : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => spiralTrajectory α t₀
  | k + 1 => spiralFOMStep α dt (spiralDiscreteTrajectory α t₀ dt k)

@[simp, grind =]
theorem spiralDiscreteTrajectory_zero (α t₀ dt : ℝ) :
    spiralDiscreteTrajectory α t₀ dt 0 = spiralTrajectory α t₀ := by rfl

@[simp, grind =]
theorem spiralDiscreteTrajectory_succ (α t₀ dt : ℝ) (k : ℕ) :
    spiralDiscreteTrajectory α t₀ dt (k + 1) =
      spiralFOMStep α dt (spiralDiscreteTrajectory α t₀ dt k) := by rfl

/-- Exactness of the multi-step discrete spiral trajectory at every step `k ∈ ℕ`. -/
theorem spiralDiscreteTrajectory_eq (α t₀ dt : ℝ) (k : ℕ) :
    spiralDiscreteTrajectory α t₀ dt k = spiralTrajectory α (t₀ + k * dt) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spiralDiscreteTrajectory_succ, ih, spiralFOMStep_spiralTrajectory]
    congr 1; push_cast; ring

end DiscreteFlow

/-! ### 3. Rank-2 POD Basis, Initial Plane, and Three-Dimensional Escape -/

section InitialPlaneAndEscape

/-- Two-snapshot offline training pair `(q(t₀ + dt), q(t₀ + 2 * dt))`. -/
noncomputable def spiralTrainPair (α t₀ dt : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![spiralTrajectory α (t₀ + dt), spiralTrajectory α (t₀ + 2 * dt)]

theorem spiralTrainPair_def (α t₀ dt : ℝ) :
    spiralTrainPair α t₀ dt =
      ![spiralTrajectory α (t₀ + dt), spiralTrajectory α (t₀ + 2 * dt)] := by rfl

@[simp, grind =]
theorem spiralTrainPair_zero (α t₀ dt : ℝ) :
    spiralTrainPair α t₀ dt 0 = spiralTrajectory α (t₀ + dt) := by rfl

@[simp, grind =]
theorem spiralTrainPair_one (α t₀ dt : ℝ) :
    spiralTrainPair α t₀ dt 1 = spiralTrajectory α (t₀ + 2 * dt) := by rfl

/-- Initial rank-2 POD basis `Φ₀ ∈ ℝ^{3 × 2}` from `spiralTrainPair` (`qRef = 0`, `d = 1`). -/
noncomputable def spiralPhi0 (α t₀ dt : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  podInitialBasis (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0 (spiralTrainPair α t₀ dt)

theorem spiralPhi0_def (α t₀ dt : ℝ) :
    spiralPhi0 α t₀ dt =
      podInitialBasis (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0 (spiralTrainPair α t₀ dt) := by rfl

/-- Initial rank-2 POD singular values `σ₀ ∈ ℝ²` built from `spiralTrainPair`. -/
noncomputable def spiralSigma0 (α t₀ dt : ℝ) : Fin 2 → ℝ :=
  podInitialSigma (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0 (spiralTrainPair α t₀ dt)

theorem spiralSigma0_def (α t₀ dt : ℝ) :
    spiralSigma0 α t₀ dt =
      podInitialSigma (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0 (spiralTrainPair α t₀ dt) := by rfl

/-- `spiralPhi0` has orthonormal columns. -/
theorem isOrthonormalCols_spiralPhi0 (α t₀ dt : ℝ) :
    (spiralPhi0 α t₀ dt).IsOrthonormalCols :=
  (isPODInitialBasis_canonical (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0
    (spiralTrainPair α t₀ dt)).properties.1

/-- `spiralSigma0` has nonnegative entries. -/
theorem spiralSigma0_nonneg (α t₀ dt : ℝ) (i : Fin 2) :
    0 ≤ spiralSigma0 α t₀ dt i :=
  (isPODInitialBasis_canonical (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0
    (spiralTrainPair α t₀ dt)).properties.2.1 i

/-- `spiralSigma0` is ordered nonincreasingly (`σ₀ 1 ≤ σ₀ 0`). -/
theorem spiralSigma0_antitone (α t₀ dt : ℝ) :
    Antitone (spiralSigma0 α t₀ dt) :=
  (isPODInitialBasis_canonical (by decide : 2 ≤ min 3 2) (fun _ ↦ 1) 0
    (spiralTrainPair α t₀ dt)).properties.2.2

/-- Top `2 × 2` minor determinant identity `det(X_train(0:2, :)) = sin(dt)`. -/
theorem det_submatrix_trainingSnapshotMat_spiralTrainPair (α t₀ dt : ℝ) :
    ((trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).submatrix Fin.castSucc id).det =
      Real.sin dt := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, trainingSnapshotMat_apply, Pi.zero_apply, sub_zero,
    Fin.castSucc_zero, Fin.castSucc_one, spiralTrainPair_zero, spiralTrainPair_one,
    spiralTrajectory_apply_zero, spiralTrajectory_apply_one]
  have hsub : t₀ + 2 * dt - (t₀ + dt) = dt := by ring
  rw [← hsub, Real.sin_sub]; ring

/-- Whenever `sin dt ≠ 0`, the two training snapshots `q¹` and `q²` are linearly independent. -/
theorem linearIndependent_spiralTrainPair {α t₀ dt : ℝ} (hsin : Real.sin dt ≠ 0) :
    LinearIndependent ℝ (spiralTrainPair α t₀ dt) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M2 := (trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).submatrix Fin.castSucc id
  have hmul : M2 *ᵥ c = 0 := by
    ext i
    simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hc i.castSucc
  have hdet : M2.det ≠ 0 := by
    rw [det_submatrix_trainingSnapshotMat_spiralTrainPair]; exact hsin
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective M2).mp (Matrix.rank_of_det_ne_zero hdet)
  exact congrFun (hinj (hmul.trans (Matrix.mulVec_zero M2).symm))

/-- Whenever `sin dt ≠ 0`, the `3 × 2` training snapshot matrix has full column rank `2`. -/
theorem rank_trainingSnapshotMat_spiralTrainPair {α t₀ dt : ℝ} (hsin : Real.sin dt ≠ 0) :
    (trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).rank = 2 := by
  let X := trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)
  refine le_antisymm (Matrix.rank_le_width X) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨Fin.castSucc, Fin.castSucc_injective 2⟩, Equiv.refl (Fin 2) |>.toEmbedding, ?_⟩
  change (X.submatrix Fin.castSucc id).det ≠ 0
  rw [det_submatrix_trainingSnapshotMat_spiralTrainPair]; exact hsin

private lemma diagonal_one_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) * A = A := by
  have hd : Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.one_mul]

private lemma spiralPhi0_thin_factorization (α t₀ dt : ℝ) :
    trainingSnapshotMat 0 (spiralTrainPair α t₀ dt) =
      spiralPhi0 α t₀ dt *
        (Matrix.diagonal (spiralSigma0 α t₀ dt) *
          ((Matrix.canonicalThinSVD (Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
            trainingSnapshotMat 0 (spiralTrainPair α t₀ dt))).castRank
              (by decide : min 3 2 = 2)).Vᵀ) := by
  let M := Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
    trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)
  let D := M.canonicalThinSVD.castRank (by decide : min 3 2 = 2)
  rcases ((Matrix.isOrderedThinSVD_canonicalThinSVD M).1).castRank
    (by decide : min 3 2 = 2) with ⟨_, _, _, heval⟩
  have hU : D.U = spiralPhi0 α t₀ dt := by
    ext i j
    simp [D, M, spiralPhi0_def, podInitialBasis_def, Matrix.canonicalThinSVD_def,
      Matrix.CompactSVD.castRank_U, Matrix.FullSVD.toThin_U]
  have hS : Matrix.diagonal D.s = Matrix.diagonal (spiralSigma0 α t₀ dt) := by
    ext i j
    simp [D, M, spiralSigma0_def, podInitialSigma_def, Matrix.canonicalThinSVD_def,
      Matrix.CompactSVD.castRank_s, Matrix.FullSVD.toThin_s, Matrix.diagonal_apply]
  calc trainingSnapshotMat 0 (spiralTrainPair α t₀ dt) = M := (diagonal_one_mul_eq _).symm
    _ = D.U * (Matrix.diagonal D.s * D.Vᵀ) := by
        rw [heval, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
    _ = spiralPhi0 α t₀ dt * (Matrix.diagonal (spiralSigma0 α t₀ dt) * D.Vᵀ) := by rw [hU, hS]

/-- Whenever `sin dt ≠ 0`, both initial POD singular values `σ₀ 0` and `σ₀ 1` are positive. -/
theorem spiralSigma0_pos {α t₀ dt : ℝ} (hsin : Real.sin dt ≠ 0) (i : Fin 2) :
    0 < spiralSigma0 α t₀ dt i := by
  set M := Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
    trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)
  have hM : M = trainingSnapshotMat 0 (spiralTrainPair α t₀ dt) := diagonal_one_mul_eq _
  have hpos_iff := (Matrix.isOrderedThinSVD_canonicalThinSVD M).singularValues_pos_iff_lt_rank
    (Fin.castLE (by decide : 2 ≤ min 3 2) i)
  have hrank : M.rank = 2 := by rw [hM]; exact rank_trainingSnapshotMat_spiralTrainPair hsin
  have hs_eq : spiralSigma0 α t₀ dt i =
      M.canonicalThinSVD.s (Fin.castLE (by decide : 2 ≤ min 3 2) i) := by
    rw [spiralSigma0_def, podInitialSigma_def, Matrix.canonicalThinSVD_def,
      Matrix.FullSVD.toThin_s]
  rw [hs_eq, hpos_iff, hrank]; exact i.2

private lemma range_trainingSnapshotMat_spiralTrainPair (α t₀ dt : ℝ) :
    LinearMap.range (trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).mulVecLin =
      Submodule.span ℝ
        {spiralTrajectory α (t₀ + dt), spiralTrajectory α (t₀ + 2 * dt)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    have hsum : (trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).mulVecLin c =
        c 0 • spiralTrajectory α (t₀ + dt) + c 1 • spiralTrajectory α (t₀ + 2 * dt) := by
      ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact ⟨![1, 0], by ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![0, 1], by ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- Whenever `sin dt ≠ 0`, the initial POD plane `span(Φ₀)` coincides with `span{q¹, q²}`. -/
theorem range_spiralPhi0_eq_span {α t₀ dt : ℝ} (hsin : Real.sin dt ≠ 0) :
    LinearMap.range (spiralPhi0 α t₀ dt).mulVecLin =
      Submodule.span ℝ
        {spiralTrajectory α (t₀ + dt), spiralTrajectory α (t₀ + 2 * dt)} := by
  have hrank : (trainingSnapshotMat 0 (spiralTrainPair α t₀ dt)).rank = Fintype.card (Fin 2) :=
    (rank_trainingSnapshotMat_spiralTrainPair hsin).trans (Fintype.card_fin 2).symm
  rw [Matrix.range_left_factor_eq hrank (spiralPhi0_thin_factorization α t₀ dt),
    range_trainingSnapshotMat_spiralTrainPair]

/-- Three-snapshot `3 × 3` matrix with columns `q(t₀ + dt)`, `q(t₀ + 2 * dt)`,
and `q(t₀ + 3 * dt)`. -/
noncomputable def spiralThreeSnapshotMat (α t₀ dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => spiralTrajectory α (t₀ + dt) i
    | 1 => spiralTrajectory α (t₀ + 2 * dt) i
    | 2 => spiralTrajectory α (t₀ + 3 * dt) i

theorem spiralThreeSnapshotMat_def (α t₀ dt : ℝ) :
    spiralThreeSnapshotMat α t₀ dt = Matrix.of fun i j ↦
      match j with
      | 0 => spiralTrajectory α (t₀ + dt) i
      | 1 => spiralTrajectory α (t₀ + 2 * dt) i
      | 2 => spiralTrajectory α (t₀ + 3 * dt) i := by rfl

/-- Exact determinant formula `det [q¹, q², q³] = 2 α (t₀ + 2 dt) sin(dt) (1 - cos(dt))`. -/
theorem det_spiralThreeSnapshotMat (α t₀ dt : ℝ) :
    (spiralThreeSnapshotMat α t₀ dt).det =
      2 * α * (t₀ + 2 * dt) * Real.sin dt * (1 - Real.cos dt) := by
  let t₂ : ℝ := t₀ + 2 * dt
  have ht1 : t₀ + dt = t₂ - dt := by dsimp [t₂]; ring
  have ht2 : t₀ + 2 * dt = t₂ := rfl
  have ht3 : t₀ + 3 * dt = t₂ + dt := by dsimp [t₂]; ring
  have h_eq : spiralThreeSnapshotMat α t₀ dt =
      Matrix.of fun i j : Fin 3 ↦
        match j with
        | 0 => spiralTrajectory α (t₂ - dt) i
        | 1 => spiralTrajectory α t₂ i
        | 2 => spiralTrajectory α (t₂ + dt) i := by
    ext i j; fin_cases j <;> simp [spiralThreeSnapshotMat_def, ht1, ht2, ht3]
  rw [h_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, spiralTrajectory_apply_zero, spiralTrajectory_apply_one,
    spiralTrajectory_apply_two, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  change _ = 2 * α * t₂ * Real.sin dt * (1 - Real.cos dt)
  linear_combination 2 * α * t₂ * Real.sin dt * (1 - Real.cos dt) * Real.cos_sq_add_sin_sq t₂

/-- Whenever `α ≠ 0`, `t₀ + 2 * dt ≠ 0`, `sin dt ≠ 0`, and `cos dt ≠ 1`, the third spiral
snapshot `q(t₀ + 3 * dt)` escapes `span(Φ₀)` (`IsOutOfSpanSnapshot`). -/
theorem isOutOfSpanSnapshot_spiralPhi0_third {α t₀ dt : ℝ}
    (hα : α ≠ 0) (ht : t₀ + 2 * dt ≠ 0) (hsin : Real.sin dt ≠ 0) (hcos : Real.cos dt ≠ 1) :
    IsOutOfSpanSnapshot (spiralPhi0 α t₀ dt) (spiralTrajectory α (t₀ + 3 * dt)) := by
  rw [isOutOfSpanSnapshot_iff_not_mem_range (isOrthonormalCols_spiralPhi0 α t₀ dt),
    range_spiralPhi0_eq_span hsin]
  intro hmem
  rcases Submodule.mem_span_pair.mp hmem with ⟨c₀, c₁, hc⟩
  let v : Fin 3 → ℝ := ![c₀, c₁, -1]
  have hmul : spiralThreeSnapshotMat α t₀ dt *ᵥ v = 0 := by
    ext i
    have hi := congrFun hc i
    simp only [spiralThreeSnapshotMat_def, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hdet : (spiralThreeSnapshotMat α t₀ dt).det ≠ 0 := by
    rw [det_spiralThreeSnapshotMat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) ht) hsin)
      (sub_ne_zero.mpr hcos.symm)
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective _).mp (Matrix.rank_of_det_ne_zero hdet)
  have hv2 := congrFun (hinj (hmul.trans (Matrix.mulVec_zero _).symm)) 2
  norm_num [v] at hv2

private lemma sin_spiralDt_pos : 0 < Real.sin spiralDt := by
  rw [spiralDt_def]
  exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private lemma cos_spiralDt_lt_one : Real.cos spiralDt < 1 := by
  rw [spiralDt_def, ← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) (by norm_num)

/-- Unconditional verification of the initial POD basis, singular spectrum, plane identity, and
third-snapshot out-of-span escape on `(spiralAlpha, spiralT0, spiralDt)`. -/
theorem spiral_benchmark_initial_properties :
    let Phi₀ := spiralPhi0 spiralAlpha spiralT0 spiralDt
    let σ₀ := spiralSigma0 spiralAlpha spiralT0 spiralDt
    Phi₀.IsOrthonormalCols ∧ 0 < σ₀ 1 ∧ σ₀ 1 ≤ σ₀ 0 ∧
      LinearMap.range Phi₀.mulVecLin =
        Submodule.span ℝ
          {spiralTrajectory spiralAlpha (spiralT0 + spiralDt),
           spiralTrajectory spiralAlpha (spiralT0 + 2 * spiralDt)} ∧
      IsOutOfSpanSnapshot Phi₀ (spiralTrajectory spiralAlpha (spiralT0 + 3 * spiralDt)) := by
  have hsin : Real.sin spiralDt ≠ 0 := sin_spiralDt_pos.ne'
  have hcos : Real.cos spiralDt ≠ 1 := cos_spiralDt_lt_one.ne
  exact ⟨isOrthonormalCols_spiralPhi0 _ _ _, spiralSigma0_pos hsin 1,
    spiralSigma0_antitone _ _ _ (by decide : (0 : Fin 2) ≤ 1), range_spiralPhi0_eq_span hsin,
    isOutOfSpanSnapshot_spiralPhi0_third (by norm_num [spiralAlpha_def])
      (by norm_num [spiralT0_def, spiralDt_def]) hsin hcos⟩

/-- Universal 3D non-coplanarity: for every `α ≠ 0` and every `3 × 2` matrix `Phi`, the
continuous spiral leaves `range Phi.mulVecLin`. -/
theorem exists_spiralTrajectory_not_mem_range {α : ℝ} (hα : α ≠ 0)
    (Phi : Matrix (Fin 3) (Fin 2) ℝ) :
    ∃ t : ℝ, spiralTrajectory α t ∉ LinearMap.range Phi.mulVecLin := by
  by_contra h_all
  push Not at h_all
  rcases h_all 0 with ⟨c₀, hc₀⟩
  rcases h_all (Real.pi / 2) with ⟨c₁, hc₁⟩
  rcases h_all (2 * Real.pi) with ⟨c₂, hc₂⟩
  let C : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match j with | 0 => c₀ i | 1 => c₁ i | 2 => c₂ i
  let M : Matrix (Fin 3) (Fin 3) ℝ := Phi * C
  have hcol0 : ∀ i, M i 0 = spiralTrajectory α 0 i := fun i ↦ by
    simpa [M, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hc₀ i
  have hcol1 : ∀ i, M i 1 = spiralTrajectory α (Real.pi / 2) i := fun i ↦ by
    simpa [M, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hc₁ i
  have hcol2 : ∀ i, M i 2 = spiralTrajectory α (2 * Real.pi) i := fun i ↦ by
    simpa [M, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hc₂ i
  have hdetM : M.det = 2 * Real.pi * α := by
    rw [Matrix.det_fin_three]
    simp only [hcol0, hcol1, hcol2, spiralTrajectory_apply_zero, spiralTrajectory_apply_one,
      spiralTrajectory_apply_two, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_two_pi, Real.sin_two_pi]
    ring
  have hrank3 : M.rank = 3 := Matrix.rank_of_det_ne_zero <| by
    rw [hdetM]; exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hα
  have hrank2 : M.rank ≤ 2 := (Matrix.rank_mul_le_left Phi C).trans (Matrix.rank_le_width Phi)
  omega

end InitialPlaneAndEscape

/-! ### 4. Spiral Galerkin ROM and End-to-End Wiring into `SpinAlgorithm` -/

section GalerkinAndSpin

/-- Reduced `2 × 2` Galerkin operator `A_r := Φᵀ * G(dt) * Φ`. -/
noncomputable def spiralReducedMatrix (Phi : Matrix (Fin 3) (Fin 2) ℝ) (dt : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Phiᵀ * spiralFlowMatrix dt * Phi

theorem spiralReducedMatrix_def (Phi : Matrix (Fin 3) (Fin 2) ℝ) (dt : ℝ) :
    spiralReducedMatrix Phi dt = Phiᵀ * spiralFlowMatrix dt * Phi := by rfl

/-- Reduced `2`-vector Galerkin drift `c_r := Φᵀ *ᵥ c(α, dt)`. -/
def spiralReducedDrift (Phi : Matrix (Fin 3) (Fin 2) ℝ) (α dt : ℝ) : Fin 2 → ℝ :=
  Phiᵀ *ᵥ spiralStepDrift α dt

theorem spiralReducedDrift_def (Phi : Matrix (Fin 3) (Fin 2) ℝ) (α dt : ℝ) :
    spiralReducedDrift Phi α dt = Phiᵀ *ᵥ spiralStepDrift α dt := by rfl

/-- One step of the Galerkin reduced-order model `a ↦ A_r *ᵥ a + c_r`. -/
noncomputable def spiralGalerkinStep (α dt : ℝ) (Phi : Matrix (Fin 3) (Fin 2) ℝ)
    (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  spiralReducedMatrix Phi dt *ᵥ a + spiralReducedDrift Phi α dt

theorem spiralGalerkinStep_def (α dt : ℝ) (Phi : Matrix (Fin 3) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    spiralGalerkinStep α dt Phi a =
      spiralReducedMatrix Phi dt *ᵥ a + spiralReducedDrift Phi α dt := by rfl

/-- Ambient projection identity: `Φ *ᵥ spiralGalerkinStep α dt Φ a = Φ *ᵥ (Φᵀ *ᵥ FOM(Φ *ᵥ a))`. -/
theorem mulVec_spiralGalerkinStep (α dt : ℝ) (Phi : Matrix (Fin 3) (Fin 2) ℝ)
    (a : Fin 2 → ℝ) :
    Phi *ᵥ spiralGalerkinStep α dt Phi a =
      Phi *ᵥ (Phiᵀ *ᵥ spiralFOMStep α dt (Phi *ᵥ a)) := by
  rw [spiralGalerkinStep_def, spiralReducedMatrix_def, spiralReducedDrift_def,
    spiralFOMStep_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
  congr 1; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Orthogonal basis-rotation equivariance: rotating `Φ ↦ Φ * U` and `a ↦ Uᵀ *ᵥ a` (`U ∈ O(2)`)
commutes with `spiralGalerkinStep`. -/
theorem spiralGalerkinStep_mul_orthogonal (α dt : ℝ) (Phi : Matrix (Fin 3) (Fin 2) ℝ)
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (a : Fin 2 → ℝ) :
    spiralGalerkinStep α dt (Phi * U) (Uᵀ *ᵥ a) =
      Uᵀ *ᵥ spiralGalerkinStep α dt Phi a := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hU
  rw [spiralGalerkinStep_def, spiralGalerkinStep_def, spiralReducedMatrix_def,
    spiralReducedMatrix_def, spiralReducedDrift_def, spiralReducedDrift_def,
    Matrix.mulVec_add, Matrix.transpose_mul]
  congr 1
  · simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]
  · rw [Matrix.mulVec_mulVec]

/-- Spiral `romStep` callback for `SpinAlgorithm` ignoring time index and hyper-reduction mask. -/
noncomputable def spiralROMStep (α dt : ℝ) :
    ℕ → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun _ Phi _ a ↦ spiralGalerkinStep α dt Phi a

theorem spiralROMStep_def (α dt : ℝ) (n : ℕ) (Phi S : Matrix (Fin 3) (Fin 2) ℝ)
    (a : Fin 2 → ℝ) :
    spiralROMStep α dt n Phi S a = spiralGalerkinStep α dt Phi a := by rfl

/-- Spiral `fomQuery` callback advancing an ambient state by one exact `spiralFOMStep`. -/
noncomputable def spiralFOMQuery (α dt : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun _ q ↦ spiralFOMStep α dt q

theorem spiralFOMQuery_def (α dt : ℝ) (n : ℕ) (q : Fin 3 → ℝ) :
    spiralFOMQuery α dt n q = spiralFOMStep α dt q := by rfl

/-- Canonical DEIM selection callback `U ↦ deimSelectionMatrix (deimIndices U)` instantiating the
sample-refresh parameter `qdeimSelect` of `SpinAlgorithm`. -/
noncomputable def spiralQDEIMSelect : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
  fun U ↦ Matrix.deimSelectionMatrix (Matrix.deimIndices U)

theorem spiralQDEIMSelect_def (U : Matrix (Fin 3) (Fin 2) ℝ) :
    spiralQDEIMSelect U = Matrix.deimSelectionMatrix (Matrix.deimIndices U) := by rfl

/-- Initial `AdaptiveROMIterate 3 2 2` at `q¹ = q(t₀ + dt)` encoded in `spiralPhi0`, so that
step `1` of the online Galerkin recursion produces `a² = Φ₀ᵀ q(t₀ + 2 * dt)` and `k = 4` steps
stream `(a², a³, a⁴, a⁵)` and reach `q⁵_ROM`. -/
noncomputable def spiralInitialIterate (α t₀ dt : ℝ) : AdaptiveROMIterate 3 2 2 :=
  let Phi₀ := spiralPhi0 α t₀ dt
  ⟨Phi₀, spiralSigma0 α t₀ dt, spiralQDEIMSelect Phi₀,
    romEncode 0 (fun _ ↦ 1) Phi₀ (spiralTrajectory α (t₀ + dt))⟩

theorem spiralInitialIterate_def (α t₀ dt : ℝ) :
    spiralInitialIterate α t₀ dt =
      ⟨spiralPhi0 α t₀ dt, spiralSigma0 α t₀ dt,
        spiralQDEIMSelect (spiralPhi0 α t₀ dt),
        romEncode 0 (fun _ ↦ 1) (spiralPhi0 α t₀ dt) (spiralTrajectory α (t₀ + dt))⟩ := by
  rfl

private lemma romEncode_zero_one {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (q : Fin N → ℝ) : romEncode 0 (fun _ ↦ 1) Phi q = Phiᵀ *ᵥ q := by
  rw [romEncode_def, sub_zero,
    show Matrix.diagonal (fun _ : Fin N ↦ (1 : ℝ)) = 1 by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
    Matrix.one_mulVec]

/-- Because `q¹ = q(t₀ + dt) ∈ span(Φ₀)` and `q² = G q¹ + c`, one Galerkin step from
`a¹ = Φ₀ᵀ q(t₀ + dt)` produces `a² = Φ₀ᵀ q(t₀ + 2 * dt)` identically whenever `sin dt ≠ 0`. -/
theorem spiralGalerkinStep_first_eq_romEncode_second {α t₀ dt : ℝ} (hsin : Real.sin dt ≠ 0) :
    let Phi₀ := spiralPhi0 α t₀ dt
    spiralGalerkinStep α dt Phi₀
        (romEncode 0 (fun _ ↦ 1) Phi₀ (spiralTrajectory α (t₀ + dt))) =
      romEncode 0 (fun _ ↦ 1) Phi₀ (spiralTrajectory α (t₀ + 2 * dt)) := by
  intro Phi₀
  have hmem : spiralTrajectory α (t₀ + dt) ∈ LinearMap.range Phi₀.mulVecLin := by
    rw [range_spiralPhi0_eq_span hsin]
    exact Submodule.subset_span (Set.mem_insert _ _)
  rcases hmem with ⟨c, hc⟩
  have hc' : Phi₀ *ᵥ c = spiralTrajectory α (t₀ + dt) := hc
  have hproj : Phi₀ *ᵥ (Phi₀ᵀ *ᵥ spiralTrajectory α (t₀ + dt)) =
      spiralTrajectory α (t₀ + dt) := by
    rw [← hc', Matrix.mulVec_mulVec c Phi₀ᵀ Phi₀,
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_spiralPhi0 α t₀ dt), Matrix.one_mulVec]
  rw [romEncode_zero_one, romEncode_zero_one, spiralGalerkinStep_def, spiralReducedMatrix_def,
    spiralReducedDrift_def]
  simp only [← Matrix.mulVec_mulVec]
  rw [hproj, ← Matrix.mulVec_add, ← spiralFOMStep_def, spiralFOMStep_spiralTrajectory,
    show t₀ + dt + dt = t₀ + 2 * dt by ring]

private lemma isDiagScalingInv_one {N : ℕ} :
    IsDiagScalingInv (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) := by
  rw [isDiagScalingInv_iff]; exact fun _ ↦ mul_one 1

private lemma romReconstruct_zero_one {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) : romReconstruct 0 (fun _ ↦ 1) Phi a = Phi *ᵥ a := by
  ext i; simp [romReconstruct_apply]

private lemma qROM_zero_one {N r m : ℕ} (st : AdaptiveROMIterate N r m) :
    st.qROM 0 (fun _ ↦ 1) = st.Phi *ᵥ st.a := by
  rw [AdaptiveROMIterate.qROM_def, romReconstruct_zero_one]

/-- Pre-correction end-to-end equivalence on the 3D spiral: across all steps `k` before the
first out-of-span correction (`∀ j < k, (j + 1) % zs ≠ 0`), `baselineRun` and `staticRun`
coincide, all three runs reconstruct the exact same ambient state `Phi₀ *ᵥ a_static k`, and
`(st_spin.Phi, st_spin.σ)` matches `multiStepInSpanBasisSigma`, diagonalizing
`multiStepReducedCov` in the initial `Phi₀` coordinate frame while preserving `span(Phi₀)`. -/
theorem spiral_preCorrection_equivalence (α dt γIn γOut : ℝ) (hγIn : 0 ≤ γIn) (zs : ℕ)
    {st0 : AdaptiveROMIterate 3 2 2} (hPhi0 : st0.Phi.IsOrthonormalCols)
    {k : ℕ} (hno : ∀ j < k, (j + 1) % zs ≠ 0) :
    let stSpin := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
      (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 k
    let stBase := baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
      (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 k
    let stStat := staticRun (spiralROMStep α dt) st0 k
    let aStream : Fin k → Fin 2 → ℝ := fun j ↦
      (staticRun (spiralROMStep α dt) st0 (j.1 + 1)).a
    stBase = stStat ∧
      stSpin.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat.a ∧
      stBase.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat.a ∧
      stStat.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat.a ∧
      (stSpin.Phi, stSpin.σ) = multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStream ∧
      stSpin.Phi.IsOrthonormalCols ∧
      LinearMap.range stSpin.Phi.mulVecLin = LinearMap.range st0.Phi.mulVecLin ∧
      ∃ U ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        stSpin.Phi = st0.Phi * U ∧
        U * reducedCovariance stSpin.σ * Uᵀ = multiStepReducedCov st0.σ γIn aStream := by
  have hcore : ∀ m, (∀ j < m, (j + 1) % zs ≠ 0) →
      let stSpin := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
        (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 m
      let stBase := baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
        (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 m
      let stStat := staticRun (spiralROMStep α dt) st0 m
      let aStream : Fin m → Fin 2 → ℝ := fun j ↦
        (staticRun (spiralROMStep α dt) st0 (j.1 + 1)).a
      stBase = stStat ∧
        stSpin.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat.a ∧
        (stSpin.Phi, stSpin.σ) = multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStream := by
    intro m hm
    induction m with
    | zero =>
      dsimp only
      rw [spinRun_zero, baselineRun_zero, staticRun_zero, multiStepInSpanBasisSigma_zero,
        qROM_zero_one]
      exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      have hm_curr : (m + 1) % zs ≠ 0 := hm m (Nat.lt_succ_self m)
      obtain ⟨hBaseEq, hqSpin, hMulti⟩ := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
      set stSpinM := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
        (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 m
      set stBaseM := baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
        (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 m
      set stStatM := staticRun (spiralROMStep α dt) st0 m
      let aStreamPrev : Fin m → Fin 2 → ℝ := fun j ↦
        (staticRun (spiralROMStep α dt) st0 (j.1 + 1)).a
      let aStreamSucc : Fin (m + 1) → Fin 2 → ℝ := fun j ↦
        (staticRun (spiralROMStep α dt) st0 (j.1 + 1)).a
      have hStatPhi : stStatM.Phi = st0.Phi :=
        (staticRun_constant_basis 0 (fun _ ↦ 1) (spiralROMStep α dt) st0 m).1
      have hPhiBaseM : stBaseM.Phi.IsOrthonormalCols := by rw [hBaseEq, hStatPhi]; exact hPhi0
      have hBaseStep := baselineStep_constant_between_corrections (qRef := 0)
        isDiagScalingInv_one zs γOut (spiralROMStep α dt) (spiralFOMQuery α dt)
        spiralQDEIMSelect hm_curr hPhiBaseM
      have hBaseSucc : baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
          (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (m + 1) =
          staticRun (spiralROMStep α dt) st0 (m + 1) := by
        rw [baselineRun_succ, staticRun_succ, staticStep_def]
        refine AdaptiveROMIterate.ext ?_ ?_ ?_ ?_ <;> dsimp only
        · exact hBaseStep.1.trans (congrArg AdaptiveROMIterate.Phi hBaseEq)
        · exact hBaseStep.2.1.trans (congrArg AdaptiveROMIterate.σ hBaseEq)
        · exact hBaseStep.2.2.1.trans (congrArg AdaptiveROMIterate.S hBaseEq)
        · rw [hBaseStep.2.2.2, hBaseEq]
      have hFramePrev := multiStepInSpanBasisSigma_eq_initial_frame hPhi0 st0.σ hγIn aStreamPrev
      dsimp only at hFramePrev
      have hPhiM_eq : stSpinM.Phi =
          (multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStreamPrev).1 := congrArg Prod.fst hMulti
      have hSigmaM_eq : stSpinM.σ =
          (multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStreamPrev).2 := congrArg Prod.snd hMulti
      rcases hFramePrev with ⟨hPhiSpinM, _, U, hU, hUM, _⟩
      rw [← hPhiM_eq] at hPhiSpinM hUM
      have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hU
      have haSpinM : stSpinM.a = Uᵀ *ᵥ stStatM.a := by
        have h1 : stSpinM.Phi *ᵥ stSpinM.a = stSpinM.Phi *ᵥ (Uᵀ *ᵥ stStatM.a) := by
          rw [← qROM_zero_one, hqSpin, hUM, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU,
            Matrix.mul_one]
        calc stSpinM.a = projCoeff stSpinM.Phi (stSpinM.Phi *ᵥ stSpinM.a) :=
              (projCoeff_mulVec hPhiSpinM _).symm
          _ = projCoeff stSpinM.Phi (stSpinM.Phi *ᵥ (Uᵀ *ᵥ stStatM.a)) := by rw [h1]
          _ = Uᵀ *ᵥ stStatM.a := projCoeff_mulVec hPhiSpinM _
      let aNextStat : Fin 2 → ℝ := (staticRun (spiralROMStep α dt) st0 (m + 1)).a
      have haPredSpin : spiralROMStep α dt m stSpinM.Phi stSpinM.S stSpinM.a =
          Uᵀ *ᵥ aNextStat := by
        have haNext : aNextStat = spiralGalerkinStep α dt st0.Phi stStatM.a := by
          dsimp [aNextStat]; rw [staticRun_succ, staticStep_def, spiralROMStep_def, hStatPhi]
        rw [spiralROMStep_def, hUM, haSpinM, haNext]
        exact spiralGalerkinStep_mul_orthogonal α dt st0.Phi hU stStatM.a
      have hqPredEq : stSpinM.Phi *ᵥ spiralROMStep α dt m stSpinM.Phi stSpinM.S stSpinM.a =
          st0.Phi *ᵥ aNextStat := by
        rw [haPredSpin, hUM, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one]
      have hSpinSub := spinStep_inSpan_preserves_subspace (qRef := 0) isDiagScalingInv_one zs
        γIn γOut (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect hm_curr hPhiSpinM
      have hqSpinSucc :
          (spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
            (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (m + 1)).qROM
            0 (fun _ ↦ 1) = st0.Phi *ᵥ aNextStat := by
        rw [spinRun_succ, hSpinSub.2.2.2, romReconstruct_zero_one, hqPredEq]
      have hInitEq : Fin.init aStreamSucc = aStreamPrev := rfl
      have hLastEq : aStreamSucc (Fin.last m) = aNextStat := rfl
      have hProjEq : projCoeff stSpinM.Phi (st0.Phi *ᵥ aNextStat) =
          spiralROMStep α dt m stSpinM.Phi stSpinM.S stSpinM.a := by
        rw [← hqPredEq, projCoeff_mulVec hPhiSpinM]
      have hSpinPairSucc :
          ((spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
              (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (m + 1)).Phi,
            (spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
              (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (m + 1)).σ) =
            multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStreamSucc := by
        rw [spinRun_succ, spinStep_def]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_curr]
        dsimp only
        rw [scaledSnapshot_romReconstruct isDiagScalingInv_one, isvdStep_mulVec hPhiSpinM,
          multiStepInSpanBasisSigma_succ_def]
        dsimp only
        rw [hInitEq, hLastEq, ← hPhiM_eq, ← hSigmaM_eq, hProjEq]
      exact ⟨hBaseSucc, hqSpinSucc, hSpinPairSucc⟩
  dsimp only
  obtain ⟨hBaseEq, hqSpin, hMulti⟩ := hcore k hno
  set stSpin := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
    (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 k
  set stStat := staticRun (spiralROMStep α dt) st0 k
  let aStream : Fin k → Fin 2 → ℝ := fun j ↦
    (staticRun (spiralROMStep α dt) st0 (j.1 + 1)).a
  have hqStat : stStat.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat.a := by
    rw [qROM_zero_one, (staticRun_constant_basis 0 (fun _ ↦ 1) (spiralROMStep α dt) st0 k).1]
  have hFrame := multiStepInSpanBasisSigma_eq_initial_frame hPhi0 st0.σ hγIn aStream
  dsimp only at hFrame
  have hPhiEq : stSpin.Phi = (multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStream).1 :=
    congrArg Prod.fst hMulti
  have hSigmaEq : stSpin.σ = (multiStepInSpanBasisSigma st0.Phi st0.σ γIn aStream).2 :=
    congrArg Prod.snd hMulti
  rw [← hPhiEq, ← hSigmaEq] at hFrame
  exact ⟨hBaseEq, hqSpin, hBaseEq ▸ hqStat, hqStat, hMulti, hFrame.1, hFrame.2.1, hFrame.2.2⟩

/-- At the first correction event `n = zs - 1` (`1 ≤ zs`), SPIN and the baseline adaptive ROM
query the exact same full-order correction snapshot `qCorr = spiralFOMStep α dt qROM` and see the
exact same pre-update residual norm `orthoResidualNorm stSpin.Phi qCorr =
orthoResidualNorm st0.Phi qCorr`. -/
theorem spiral_firstCorrection_query_eq (α dt γIn γOut : ℝ) (hγIn : 0 ≤ γIn)
    {zs : ℕ} (hzs : 1 ≤ zs) {st0 : AdaptiveROMIterate 3 2 2}
    (hPhi0 : st0.Phi.IsOrthonormalCols) :
    let k := zs - 1
    let stSpin := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
      (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 k
    let stBase := baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
      (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 k
    let stStat := staticRun (spiralROMStep α dt) st0 k
    let qCorrSpin := spiralFOMQuery α dt k (stSpin.qROM 0 (fun _ ↦ 1))
    let qCorrBase := spiralFOMQuery α dt k (stBase.qROM 0 (fun _ ↦ 1))
    (k + 1) % zs = 0 ∧ stBase.Phi = st0.Phi ∧ stBase.σ = st0.σ ∧
      qCorrSpin = qCorrBase ∧ qCorrSpin = spiralFOMStep α dt (st0.Phi *ᵥ stStat.a) ∧
      orthoResidualNorm stSpin.Phi qCorrSpin = orthoResidualNorm st0.Phi qCorrBase := by
  dsimp only
  have hmod : (zs - 1 + 1) % zs = 0 := by rw [Nat.sub_add_cancel hzs, Nat.mod_self]
  have hno : ∀ j < zs - 1, (j + 1) % zs ≠ 0 := fun j hj ↦ by
    rw [Nat.mod_eq_of_lt (by omega : j + 1 < zs)]; omega
  rcases spiral_preCorrection_equivalence α dt γIn γOut hγIn zs hPhi0 hno with
    ⟨hBaseStat, hqSpin, hqBase, _, _, _, _, U, hU, hSpinU, _⟩
  have hStatConst := staticRun_constant_basis 0 (fun _ ↦ 1) (spiralROMStep α dt) st0 (zs - 1)
  have hqCorrEq : spiralFOMQuery α dt (zs - 1)
        ((spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γIn γOut
          (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (zs - 1)).qROM
          0 (fun _ ↦ 1)) =
      spiralFOMQuery α dt (zs - 1)
        ((baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) zs γOut
          (spiralROMStep α dt) (spiralFOMQuery α dt) spiralQDEIMSelect st0 (zs - 1)).qROM
          0 (fun _ ↦ 1)) := by rw [hqSpin, hqBase]
  refine ⟨hmod, (congrArg AdaptiveROMIterate.Phi hBaseStat).trans hStatConst.1,
    (congrArg AdaptiveROMIterate.σ hBaseStat).trans hStatConst.2.1, hqCorrEq, ?_, ?_⟩
  · rw [spiralFOMQuery_def, hqSpin]
  · rw [hqCorrEq, hSpinU]; exact orthoResidualNorm_mul_orthogonal st0.Phi hU _

/-- Unconditional end-to-end verification on the concrete spiral benchmark
`(spiralAlpha, spiralT0, spiralDt, spiralGammaIn, spiralGammaOut, zs := 5)`: starting at
`q¹ = q(t₀ + dt)`, step `1` lands on `a² = Φ₀ᵀ q(t₀ + 2 * dt)`, steps `1..4` (`k = 4`) stream
`(a², a³, a⁴, a⁵)` and reach `q⁵_ROM`, and step `n = 4` (`(4 + 1) % 5 = 0`) queries
`qCorr = G q⁵_ROM + c`. -/
theorem spiral_benchmark_endToEnd :
    let st0 := spiralInitialIterate spiralAlpha spiralT0 spiralDt
    let stSpin4 := spinRun 0 (fun _ ↦ 1) (fun _ ↦ 1) 5 spiralGammaIn spiralGammaOut
      (spiralROMStep spiralAlpha spiralDt) (spiralFOMQuery spiralAlpha spiralDt)
      spiralQDEIMSelect st0 4
    let stBase4 := baselineRun 0 (fun _ ↦ 1) (fun _ ↦ 1) 5 spiralGammaOut
      (spiralROMStep spiralAlpha spiralDt) (spiralFOMQuery spiralAlpha spiralDt)
      spiralQDEIMSelect st0 4
    let stStat4 := staticRun (spiralROMStep spiralAlpha spiralDt) st0 4
    let aStream4 : Fin 4 → Fin 2 → ℝ := fun j ↦
      (staticRun (spiralROMStep spiralAlpha spiralDt) st0 (j.1 + 1)).a
    let qCorrSpin := spiralFOMQuery spiralAlpha spiralDt 4 (stSpin4.qROM 0 (fun _ ↦ 1))
    let qCorrBase := spiralFOMQuery spiralAlpha spiralDt 4 (stBase4.qROM 0 (fun _ ↦ 1))
    st0.Phi.IsOrthonormalCols ∧ 0 < st0.σ 1 ∧
      IsOutOfSpanSnapshot st0.Phi
        (spiralTrajectory spiralAlpha (spiralT0 + 3 * spiralDt)) ∧
      aStream4 0 =
        romEncode 0 (fun _ ↦ 1) st0.Phi
          (spiralTrajectory spiralAlpha (spiralT0 + 2 * spiralDt)) ∧
      stSpin4.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat4.a ∧
      stBase4.qROM 0 (fun _ ↦ 1) = st0.Phi *ᵥ stStat4.a ∧
      qCorrSpin = qCorrBase ∧
      qCorrSpin = spiralFOMStep spiralAlpha spiralDt (st0.Phi *ᵥ stStat4.a) ∧
      orthoResidualNorm stSpin4.Phi qCorrSpin = orthoResidualNorm st0.Phi qCorrBase ∧
      LinearMap.range stSpin4.Phi.mulVecLin =
        Submodule.span ℝ
          {spiralTrajectory spiralAlpha (spiralT0 + spiralDt),
           spiralTrajectory spiralAlpha (spiralT0 + 2 * spiralDt)} ∧
      (∃ U ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        stSpin4.Phi = st0.Phi * U ∧
        U * reducedCovariance stSpin4.σ * Uᵀ =
          multiStepReducedCov st0.σ spiralGammaIn aStream4) ∧
      spinInSpanCount 5 5 = 4 ∧ spinQueryCount 5 5 = 1 := by
  dsimp only
  have hInit := spiral_benchmark_initial_properties
  have hPhi0 : (spiralInitialIterate spiralAlpha spiralT0 spiralDt).Phi.IsOrthonormalCols :=
    hInit.1
  have hγIn : 0 ≤ spiralGammaIn := by norm_num [spiralGammaIn_def]
  have ha2 :
      (staticRun (spiralROMStep spiralAlpha spiralDt)
        (spiralInitialIterate spiralAlpha spiralT0 spiralDt) 1).a =
      romEncode 0 (fun _ ↦ 1) (spiralPhi0 spiralAlpha spiralT0 spiralDt)
        (spiralTrajectory spiralAlpha (spiralT0 + 2 * spiralDt)) := by
    rw [staticRun_succ, staticRun_zero, staticStep_def, spiralROMStep_def,
      spiralInitialIterate_def]
    exact spiralGalerkinStep_first_eq_romEncode_second sin_spiralDt_pos.ne'
  have hPre := spiral_preCorrection_equivalence spiralAlpha spiralDt spiralGammaIn
    spiralGammaOut hγIn 5 hPhi0 (by decide : ∀ j < 4, (j + 1) % 5 ≠ 0)
  have hCorr := spiral_firstCorrection_query_eq spiralAlpha spiralDt spiralGammaIn
    spiralGammaOut hγIn (by decide : 1 ≤ 5) hPhi0
  refine ⟨hPhi0, hInit.2.1, hInit.2.2.2.2, ha2, hPre.2.1, hPre.2.2.1, hCorr.2.2.2.1,
    hCorr.2.2.2.2.1, hCorr.2.2.2.2.2, hPre.2.2.2.2.2.2.1.trans hInit.2.2.2.1,
    hPre.2.2.2.2.2.2.2, spinInSpanCount_block (by decide : 0 < 5), ?_⟩
  rw [spinQueryCount_eq_div (by decide : 0 < 5)]

end GalerkinAndSpin

end Papers.arxiv_2607_02937
