module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2606_19681.Benchmarks
public import Papers.arxiv_2606_19681.SmallNoiseConsistency

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Numerical Experiments: Example 3 (Anisotropic Double-Gyre Flow)

Formalization of Section 5.3 (Example 3, lines 897–910) of Shingyu Leung's preprint
*A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent Computation in
Stochastic Flows* (`arXiv:2606.19681v1`), together with an unconditional joint pipeline non-vacuity
witness and small-noise consistency verification.

## Main declarations

- **Anisotropic diffusion tensor**: `example3Eig1`, `example3Eig2`, `example3Angle`,
  `example3DiffSqrt`, `example3DiffTensor`, `diffusionTensor_example3DiffSqrt`,
  `example3DiffTensor_loewner_sandwich`, `posDef_example3DiffTensor`,
  `continuous_uncurry_example3DiffSqrt`.
- **Characteristic covariance positivity & anisotropy**:
  `posDef_charCovSol_doubleGyre_aniso`, `eigenvalues₀_charCovSol_doubleGyre_aniso_pos`,
  `logb_anisotropy_charCovSol_doubleGyre_aniso_nonneg`.
- **Dominant diffusion eigenvector & unoriented angle difference modulo `π`**:
  `example3DomDir`, `norm_example3DomDir`, `example3DiffTensor_mulVec_example3DomDir`,
  `example3DiffTensor_toEuclideanLin_example3DomDir`, `eigenvalues₀_zero_example3DiffTensor_eq`,
  `unorientedAngleDiff`, `unorientedAngleDiff_mem_Icc`, `unorientedAngleDiff_neg_left`,
  `unorientedAngleDiff_neg_right`, `unorientedAngleDiff_comm`,
  `unorientedAngleDiff_self_of_norm_one`, `unorientedAngleDiff_eq_pi_div_two_of_inner_zero`.
- **Unconditional joint pipeline & consistency witnesses**:
  `exists_doubleGyre_aniso_pipeline_witness`, `smoothSmallNoiseFlowData_doubleGyre_aniso`,
  `exists_doubleGyre_aniso_consistency_witness`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 5.3
  (Example 3: Double-gyre flow with anisotropic spatially varying uncertainty, lines 897–910).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Spatially and Temporally Varying Anisotropic Diffusion Tensor -/

section Example3Diffusion

/-- First principal diffusion eigenvalue `d₁(x, y) = 1 + (1 / 2) sin²(π x) sin²(π y)`. -/
noncomputable def example3Eig1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 2) * Real.sin (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2

/-- Unfolded function-valued definition of `example3Eig1`. -/
theorem example3Eig1_def :
    example3Eig1 = fun p : EuclideanSpace ℝ (Fin 2) ↦
      1 + (1 / 2) * Real.sin (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 := by
  funext p; rw [example3Eig1]

/-- Pointwise evaluation of `example3Eig1`. -/
theorem example3Eig1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    example3Eig1 p =
      1 + (1 / 2) * Real.sin (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 := by
  rw [example3Eig1]

/-- Second principal diffusion eigenvalue `d₂(x, y) = 1 / 20 + (1 / 20) cos²(π x) sin²(π y)`. -/
noncomputable def example3Eig2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 20) + (1 / 20) * Real.cos (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2

/-- Unfolded function-valued definition of `example3Eig2`. -/
theorem example3Eig2_def :
    example3Eig2 = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 20) + (1 / 20) * Real.cos (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 :=
  by funext p; rw [example3Eig2]

/-- Pointwise evaluation of `example3Eig2`. -/
theorem example3Eig2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    example3Eig2 p =
      (1 / 20) + (1 / 20) * Real.cos (Real.pi * p.ofLp 0) ^ 2 * Real.sin (Real.pi * p.ofLp 1) ^ 2 :=
  by rw [example3Eig2]

/-- Principal diffusion orientation angle
`θ(x, y, t) = (π / 4) sin(π x) cos(π y) + (π / 8) sin(2 π t / T)`. -/
noncomputable def example3Angle (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (Real.pi / 4) * Real.sin (Real.pi * p.ofLp 0) * Real.cos (Real.pi * p.ofLp 1) +
    (Real.pi / 8) * Real.sin (2 * Real.pi * t / T)

/-- Unfolded function-valued definition of `example3Angle`. -/
theorem example3Angle_def (T : ℝ) :
    example3Angle T = fun (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      (Real.pi / 4) * Real.sin (Real.pi * p.ofLp 0) * Real.cos (Real.pi * p.ofLp 1) +
        (Real.pi / 8) * Real.sin (2 * Real.pi * t / T) := by
  funext p t; rw [example3Angle]

/-- Pointwise evaluation of `example3Angle`. -/
theorem example3Angle_apply (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3Angle T p t =
      (Real.pi / 4) * Real.sin (Real.pi * p.ofLp 0) * Real.cos (Real.pi * p.ofLp 1) +
        (Real.pi / 8) * Real.sin (2 * Real.pi * t / T) := by
  rw [example3Angle]

/-- Diffusion coefficient matrix `B(x, t) = R(θ(x, t)) diag(√d₁(x), √d₂(x))`. -/
noncomputable def example3DiffSqrt (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2D (example3Angle T p t) *
    Matrix.diagonal ![Real.sqrt (example3Eig1 p), Real.sqrt (example3Eig2 p)]

/-- Unfolded function-valued definition of `example3DiffSqrt`. -/
theorem example3DiffSqrt_def (T : ℝ) :
    example3DiffSqrt T = fun (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      rotMat2D (example3Angle T p t) *
        Matrix.diagonal ![Real.sqrt (example3Eig1 p), Real.sqrt (example3Eig2 p)] := by
  funext p t; rw [example3DiffSqrt]

/-- Pointwise evaluation of `example3DiffSqrt`. -/
theorem example3DiffSqrt_apply (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DiffSqrt T p t =
      rotMat2D (example3Angle T p t) *
        Matrix.diagonal ![Real.sqrt (example3Eig1 p), Real.sqrt (example3Eig2 p)] := by
  rw [example3DiffSqrt]

/-- Anisotropic diffusion tensor `D(x, t) = R(θ(x, t)) diag(d₁(x), d₂(x)) R(θ(x, t))ᵀ`. -/
noncomputable def example3DiffTensor (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2D (example3Angle T p t) *
    Matrix.diagonal ![example3Eig1 p, example3Eig2 p] * (rotMat2D (example3Angle T p t))ᵀ

/-- Unfolded function-valued definition of `example3DiffTensor`. -/
theorem example3DiffTensor_def (T : ℝ) :
    example3DiffTensor T = fun (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      rotMat2D (example3Angle T p t) *
        Matrix.diagonal ![example3Eig1 p, example3Eig2 p] * (rotMat2D (example3Angle T p t))ᵀ := by
  funext p t; rw [example3DiffTensor]

/-- Pointwise evaluation of `example3DiffTensor`. -/
theorem example3DiffTensor_apply (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DiffTensor T p t =
      rotMat2D (example3Angle T p t) *
        Matrix.diagonal ![example3Eig1 p, example3Eig2 p] * (rotMat2D (example3Angle T p t))ᵀ := by
  rw [example3DiffTensor]

/-- Uniform lower bound `1 ≤ example3Eig1 p`. -/
theorem one_le_example3Eig1 (p : EuclideanSpace ℝ (Fin 2)) : 1 ≤ example3Eig1 p := by
  rw [example3Eig1_apply]
  nlinarith [sq_nonneg (Real.sin (Real.pi * p.ofLp 0)), sq_nonneg (Real.sin (Real.pi * p.ofLp 1))]

/-- Uniform upper bound `example3Eig1 p ≤ 3 / 2`. -/
theorem example3Eig1_le (p : EuclideanSpace ℝ (Fin 2)) : example3Eig1 p ≤ 3 / 2 := by
  rw [example3Eig1_apply]
  nlinarith [Real.sin_sq_le_one (Real.pi * p.ofLp 0), Real.sin_sq_le_one (Real.pi * p.ofLp 1),
    sq_nonneg (Real.sin (Real.pi * p.ofLp 0)), sq_nonneg (Real.sin (Real.pi * p.ofLp 1))]

/-- Uniform interval containment `example3Eig1 p ∈ [1, 3 / 2]`. -/
theorem example3Eig1_mem_Icc (p : EuclideanSpace ℝ (Fin 2)) :
    example3Eig1 p ∈ Icc (1 : ℝ) (3 / 2) :=
  ⟨one_le_example3Eig1 p, example3Eig1_le p⟩

/-- Uniform lower bound `1 / 20 ≤ example3Eig2 p`. -/
theorem one_div_twenty_le_example3Eig2 (p : EuclideanSpace ℝ (Fin 2)) :
    (1 / 20 : ℝ) ≤ example3Eig2 p := by
  rw [example3Eig2_apply]
  nlinarith [sq_nonneg (Real.cos (Real.pi * p.ofLp 0)), sq_nonneg (Real.sin (Real.pi * p.ofLp 1))]

/-- Uniform upper bound `example3Eig2 p ≤ 1 / 10`. -/
theorem example3Eig2_le (p : EuclideanSpace ℝ (Fin 2)) : example3Eig2 p ≤ 1 / 10 := by
  rw [example3Eig2_apply]
  nlinarith [Real.cos_sq_le_one (Real.pi * p.ofLp 0), Real.sin_sq_le_one (Real.pi * p.ofLp 1),
    sq_nonneg (Real.cos (Real.pi * p.ofLp 0)), sq_nonneg (Real.sin (Real.pi * p.ofLp 1))]

/-- Uniform interval containment `example3Eig2 p ∈ [1 / 20, 1 / 10]`. -/
theorem example3Eig2_mem_Icc (p : EuclideanSpace ℝ (Fin 2)) :
    example3Eig2 p ∈ Icc (1 / 20 : ℝ) (1 / 10) :=
  ⟨one_div_twenty_le_example3Eig2 p, example3Eig2_le p⟩

/-- Strict eigenvalue separation `example3Eig2 p < example3Eig1 p` everywhere on `ℝ²`. -/
theorem example3Eig2_lt_example3Eig1 (p : EuclideanSpace ℝ (Fin 2)) :
    example3Eig2 p < example3Eig1 p := by
  linarith [example3Eig2_le p, one_le_example3Eig1 p]

/-- Exact diffusion-tensor identity `B(x, t) B(x, t)ᵀ = D(x, t)` for `example3DiffSqrt`. -/
theorem diffusionTensor_example3DiffSqrt (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    diffusionTensor (example3DiffSqrt T) p t = example3DiffTensor T p t := by
  rw [diffusionTensor_def, example3DiffSqrt_apply, example3DiffTensor_apply]
  set R := rotMat2D (example3Angle T p t)
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![Real.sqrt (example3Eig1 p), Real.sqrt (example3Eig2 p)]
  have hS_symm : Sᵀ = S := Matrix.diagonal_transpose _
  have hS_sq : S * S = Matrix.diagonal ![example3Eig1 p, example3Eig2 p] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · exact Real.mul_self_sqrt (zero_le_one.trans (one_le_example3Eig1 p))
    · exact Real.mul_self_sqrt (le_trans (by norm_num) (one_div_twenty_le_example3Eig2 p))
  calc (R * S) * (R * S)ᵀ
      = (R * S) * (Sᵀ * Rᵀ) := by rw [Matrix.transpose_mul]
    _ = R * (S * S) * Rᵀ := by rw [hS_symm]; noncomm_ring
    _ = R * Matrix.diagonal ![example3Eig1 p, example3Eig2 p] * Rᵀ := by rw [hS_sq]

/-- Uniform Loewner sandwich `(1 / 20) • 1 ≤ D(x, t) ≤ (3 / 2) • 1` for `example3DiffTensor`. -/
theorem example3DiffTensor_loewner_sandwich (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ((1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ example3DiffTensor T p t ∧
      example3DiffTensor T p t ≤ ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [example3DiffTensor_apply]
  exact rotMat2D_diagonal_loewner_sandwich (example3Angle T p t)
    (example3Eig1 p) (example3Eig2 p) (1 / 20) (3 / 2)
    (le_trans (by norm_num) (one_le_example3Eig1 p))
    (one_div_twenty_le_example3Eig2 p)
    (example3Eig1_le p)
    (le_trans (example3Eig2_le p) (by norm_num))

/-- Symmetry of `example3DiffTensor`. -/
theorem isSymm_example3DiffTensor (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (example3DiffTensor T p t).IsSymm := by
  rw [← diffusionTensor_example3DiffSqrt]
  exact isSymm_diffusionTensor (example3DiffSqrt T) p t

/-- Hermitian symmetry of `example3DiffTensor`. -/
theorem isHermitian_example3DiffTensor (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (example3DiffTensor T p t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_example3DiffTensor T p t)

/-- Uniform strict positive definiteness of `example3DiffTensor`. -/
theorem posDef_example3DiffTensor (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (example3DiffTensor T p t).PosDef :=
  (posDef_and_eigenvalues₀_pos_of_smul_one_le (isHermitian_example3DiffTensor T p t)
    (by norm_num : (0 : ℝ) < 1 / 20) (example3DiffTensor_loewner_sandwich T p t).1).1

private lemma continuous_matrix_mul_fin2 {X : Type*} [TopologicalSpace X]
    {P Q : X → Matrix (Fin 2) (Fin 2) ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun x ↦ P x * Q x) :=
  continuous_matrix fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (hP.matrix_elem i k).mul (hQ.matrix_elem k j)

/-- Joint continuity of `example3Eig1`. -/
theorem continuous_example3Eig1 : Continuous example3Eig1 := by
  rw [example3Eig1_def]; fun_prop

/-- Joint continuity of `example3Eig2`. -/
theorem continuous_example3Eig2 : Continuous example3Eig2 := by
  rw [example3Eig2_def]; fun_prop

/-- Joint continuity of `uncurry (example3Angle T)`. -/
theorem continuous_uncurry_example3Angle (T : ℝ) : Continuous (uncurry (example3Angle T)) := by
  have hfn : uncurry (example3Angle T) = fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Real.pi / 4) * Real.sin (Real.pi * q.1.ofLp 0) * Real.cos (Real.pi * q.1.ofLp 1) +
        (Real.pi / 8) * Real.sin (2 * Real.pi * q.2 / T) := by
    ext q; simp [uncurry, example3Angle_apply]
  rw [hfn]; fun_prop

/-- Joint continuity of `uncurry (example3DiffSqrt T)` on `ℝ² × ℝ`. -/
theorem continuous_uncurry_example3DiffSqrt (T : ℝ) :
    Continuous (uncurry (example3DiffSqrt T)) := by
  have hR : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      rotMat2D (example3Angle T q.1 q.2) :=
    (contDiff_rotMat2D 0).continuous.comp (continuous_uncurry_example3Angle T)
  have hS : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Matrix.diagonal ![Real.sqrt (example3Eig1 q.1), Real.sqrt (example3Eig2 q.1)] :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply, ↓reduceIte]
    · exact Real.continuous_sqrt.comp (continuous_example3Eig1.comp continuous_fst)
    · exact continuous_const
    · exact continuous_const
    · exact Real.continuous_sqrt.comp (continuous_example3Eig2.comp continuous_fst)
  have hfn : uncurry (example3DiffSqrt T) = fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      rotMat2D (example3Angle T q.1 q.2) *
        Matrix.diagonal ![Real.sqrt (example3Eig1 q.1), Real.sqrt (example3Eig2 q.1)] := by
    ext q i j; simp [uncurry, example3DiffSqrt_apply]
  rw [hfn]
  exact continuous_matrix_mul_fin2 hR hS

end Example3Diffusion

/-! ### 2. Characteristic Covariance Positivity and Anisotropy Diagnostic -/

section AnisotropicDoubleGyre

/-- Strict positive definiteness of `charCovSol` for the truncated double-gyre flow with
anisotropic diffusion `example3DiffSqrt T` and horizon `0 < T`. -/
theorem posDef_charCovSol_doubleGyre_aniso (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (charCovSol (doubleGyreVelTrunc A eg ω) (example3DiffSqrt T) 0 T hT.le 0 0 x₀ T).PosDef := by
  obtain ⟨hu_cont, hFu_cont, K, _, hu_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  obtain ⟨c, hc, hle⟩ := charCovSol_smul_one_le_of_loewner (B := example3DiffSqrt T) hT
    (by norm_num : (0 : ℝ) < 1 / 20) hu_cont hFu_cont hu_lip
    (continuous_uncurry_example3DiffSqrt T).continuousOn x₀ fun s _ ↦ by
      rw [diffusionTensor_example3DiffSqrt]
      exact (example3DiffTensor_loewner_sandwich T _ s).1
  exact (posDef_and_eigenvalues₀_pos_of_smul_one_le
    (isHermitian_charCovSol (doubleGyreVelTrunc A eg ω) (example3DiffSqrt T)
      0 T hT.le 0 Matrix.isSymm_zero x₀ T)
    hc hle).1

/-- Strict positivity and ordering `0 < λ_min ≤ λ_max` for `charCovSol` in the anisotropic
double-gyre benchmark (`0 < T`). -/
theorem eigenvalues₀_charCovSol_doubleGyre_aniso_pos (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hH : (charCovSol (doubleGyreVelTrunc A eg ω)
      (example3DiffSqrt T) 0 T hT.le 0 0 x₀ T).IsHermitian) :
    0 < hH.eigenvalues₀ ⟨1, by decide⟩ ∧
      hH.eigenvalues₀ ⟨1, by decide⟩ ≤ hH.eigenvalues₀ ⟨0, by decide⟩ := by
  have hpd := posDef_charCovSol_doubleGyre_aniso A eg ω hT x₀
  have hmin_pos : 0 < hH.eigenvalues₀ ⟨1, by decide⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    rw [← hH.eigenvalues_apply_equivOfCardEq ⟨1, by decide⟩]
    exact hpd.eigenvalues_pos (e ⟨1, by decide⟩)
  exact ⟨hmin_pos, hH.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)⟩

/-- Nonnegativity of the base-10 covariance anisotropy diagnostic `log₁₀(λ_max / λ_min) ≥ 0`
in the anisotropic double-gyre benchmark (`0 < T`). -/
theorem logb_anisotropy_charCovSol_doubleGyre_aniso_nonneg (A eg ω : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hH : (charCovSol (doubleGyreVelTrunc A eg ω)
      (example3DiffSqrt T) 0 T hT.le 0 0 x₀ T).IsHermitian) :
    0 ≤ Real.logb 10 (hH.eigenvalues₀ ⟨0, by decide⟩ / hH.eigenvalues₀ ⟨1, by decide⟩) := by
  obtain ⟨hmin_pos, hmin_le_max⟩ := eigenvalues₀_charCovSol_doubleGyre_aniso_pos A eg ω hT x₀ hH
  have hratio : 1 ≤ hH.eigenvalues₀ ⟨0, by decide⟩ / hH.eigenvalues₀ ⟨1, by decide⟩ :=
    (one_le_div hmin_pos).mpr hmin_le_max
  simpa only [Real.logb_one] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) zero_lt_one hratio

end AnisotropicDoubleGyre

/-! ### 3. Dominant Diffusion Direction and Unoriented Angle Difference Modulo `π` -/

section DominantDirectionAndAngle

/-- Dominant local diffusion eigenvector `R(θ(x, t)) e₀ = (cos θ(x, t), sin θ(x, t))`
associated with the larger diffusion eigenvalue `d₁(x) > d₂(x)`. -/
noncomputable def example3DomDir (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (rotMat2D (example3Angle T p t) *ᵥ ![1, 0])

/-- Unfolded function-valued definition of `example3DomDir`. -/
theorem example3DomDir_def (T : ℝ) :
    example3DomDir T = fun (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      WithLp.toLp 2 (rotMat2D (example3Angle T p t) *ᵥ ![1, 0]) := by
  funext p t; rw [example3DomDir]

/-- Pointwise evaluation of `example3DomDir`. -/
theorem example3DomDir_apply (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DomDir T p t = WithLp.toLp 2 (rotMat2D (example3Angle T p t) *ᵥ ![1, 0]) := by
  rw [example3DomDir]

/-- First coordinate of `example3DomDir T p t` equals `cos(example3Angle T p t)`. -/
@[simp]
theorem example3DomDir_zero (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DomDir T p t 0 = Real.cos (example3Angle T p t) := by
  simp [example3DomDir_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `example3DomDir T p t` equals `sin(example3Angle T p t)`. -/
@[simp]
theorem example3DomDir_one (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DomDir T p t 1 = Real.sin (example3Angle T p t) := by
  simp [example3DomDir_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `example3DomDir T p t` is a unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_example3DomDir (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖example3DomDir T p t‖ = 1 := by
  have hsq : ‖example3DomDir T p t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, example3DomDir_zero, example3DomDir_one]
    linear_combination Real.cos_sq_add_sin_sq (example3Angle T p t)
  have hn : 0 ≤ ‖example3DomDir T p t‖ := norm_nonneg _
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- Matrix-vector eigenvector identity `D(x, t) v = d₁(x) v` for `v = example3DomDir T p t`. -/
theorem example3DiffTensor_mulVec_example3DomDir
    (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example3DiffTensor T p t *ᵥ (example3DomDir T p t).ofLp =
      example3Eig1 p • (example3DomDir T p t).ofLp := by
  rw [example3DiffTensor_apply, example3DomDir_apply, WithLp.ofLp_toLp]
  set R := rotMat2D (example3Angle T p t)
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![example3Eig1 p, example3Eig2 p]
  have hRTR : Rᵀ * R = 1 := rotMat2D_transpose_mul (example3Angle T p t)
  have hDe0 : D *ᵥ ![1, 0] = example3Eig1 p • ![1, 0] := by
    ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct]
  calc (R * D * Rᵀ) *ᵥ (R *ᵥ ![1, 0])
      = (R * D) *ᵥ ((Rᵀ * R) *ᵥ ![1, 0]) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = R *ᵥ (D *ᵥ ![1, 0]) := by
          rw [hRTR, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    _ = R *ᵥ (example3Eig1 p • ![1, 0]) := by rw [hDe0]
    _ = example3Eig1 p • (R *ᵥ ![1, 0]) := Matrix.mulVec_smul R (example3Eig1 p) ![1, 0]

/-- Euclidean linear operator eigenvector identity `D(x, t) v = d₁(x) v` for
`v = example3DomDir T p t`. -/
theorem example3DiffTensor_toEuclideanLin_example3DomDir
    (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (example3DiffTensor T p t).toEuclideanLin (example3DomDir T p t) =
      example3Eig1 p • example3DomDir T p t := by
  ext i
  have h := congrFun (example3DiffTensor_mulVec_example3DomDir T p t) i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    PiLp.smul_apply, Pi.smul_apply] using h

/-- The largest eigenvalue of `example3DiffTensor T p t` equals `example3Eig1 p`. -/
theorem eigenvalues₀_zero_example3DiffTensor_eq
    (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (isHermitian_example3DiffTensor T p t).eigenvalues₀ ⟨0, by decide⟩ = example3Eig1 p := by
  set hH := isHermitian_example3DiffTensor T p t
  have hlo : example3Eig1 p ≤ hH.eigenvalues₀ ⟨0, by decide⟩ := by
    have hray := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (example3DomDir T p t)
    rw [example3DiffTensor_toEuclideanLin_example3DomDir, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_example3DomDir] at hray
    simpa only [one_pow, mul_one] using hray
  have hup : hH.eigenvalues₀ ⟨0, by decide⟩ ≤ example3Eig1 p := by
    obtain ⟨e, he_norm, he_eig⟩ := exists_dominantSpreading_eigenvector hH
    have hle : example3DiffTensor T p t ≤
        example3Eig1 p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [example3DiffTensor_apply]
      exact (rotMat2D_diagonal_loewner_sandwich (example3Angle T p t)
        (example3Eig1 p) (example3Eig2 p) (1 / 20) (example3Eig1 p)
        (le_trans (by norm_num) (one_le_example3Eig1 p))
        (one_div_twenty_le_example3Eig2 p)
        le_rfl (example3Eig2_lt_example3Eig1 p).le).2
    have hquad := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg e.ofLp
    have hn : star e.ofLp ⬝ᵥ e.ofLp = 1 := by
      have h2 := congrArg (· ^ 2) he_norm
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [dotProduct, sq] using h2
    have hmul : example3DiffTensor T p t *ᵥ e.ofLp =
        hH.eigenvalues₀ ⟨0, by decide⟩ • e.ofLp := by
      ext i
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) he_eig
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        PiLp.smul_apply, Pi.smul_apply] using hi
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hn, mul_one, mul_one,
      sub_nonneg] at hquad
    exact hquad
  exact le_antisymm hup hlo

/-- Unoriented angle difference modulo `π` between two directions in `ℝ²`, defined by
`arccos(min 1 |⟪v, w⟫|) ∈ [0, π / 2]`. -/
noncomputable def unorientedAngleDiff (v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos (min 1 |⟪v, w⟫_ℝ|)

/-- Unfolded function-valued definition of `unorientedAngleDiff`. -/
theorem unorientedAngleDiff_def :
    unorientedAngleDiff = fun v w : EuclideanSpace ℝ (Fin 2) ↦
      Real.arccos (min 1 |⟪v, w⟫_ℝ|) := by
  funext v w; rw [unorientedAngleDiff]

/-- Pointwise evaluation of `unorientedAngleDiff`. -/
theorem unorientedAngleDiff_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    unorientedAngleDiff v w = Real.arccos (min 1 |⟪v, w⟫_ℝ|) := by
  rw [unorientedAngleDiff]

/-- Range containment `unorientedAngleDiff v w ∈ [0, π / 2]` for all `v, w`. -/
theorem unorientedAngleDiff_mem_Icc (v w : EuclideanSpace ℝ (Fin 2)) :
    unorientedAngleDiff v w ∈ Icc 0 (Real.pi / 2) := by
  rw [unorientedAngleDiff_apply]
  exact ⟨Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr (le_min zero_le_one (abs_nonneg _))⟩

/-- Left sign-invariance modulo `π`: `unorientedAngleDiff (-v) w = unorientedAngleDiff v w`. -/
@[simp]
theorem unorientedAngleDiff_neg_left (v w : EuclideanSpace ℝ (Fin 2)) :
    unorientedAngleDiff (-v) w = unorientedAngleDiff v w := by
  simp only [unorientedAngleDiff_apply, inner_neg_left, abs_neg]

/-- Right sign-invariance modulo `π`: `unorientedAngleDiff v (-w) = unorientedAngleDiff v w`. -/
@[simp]
theorem unorientedAngleDiff_neg_right (v w : EuclideanSpace ℝ (Fin 2)) :
    unorientedAngleDiff v (-w) = unorientedAngleDiff v w := by
  simp only [unorientedAngleDiff_apply, inner_neg_right, abs_neg]

/-- Symmetry: `unorientedAngleDiff v w = unorientedAngleDiff w v`. -/
theorem unorientedAngleDiff_comm (v w : EuclideanSpace ℝ (Fin 2)) :
    unorientedAngleDiff v w = unorientedAngleDiff w v := by
  simp only [unorientedAngleDiff_apply, real_inner_comm]

/-- For unit vectors `‖v‖ = 1` and `‖w‖ = 1`, `unorientedAngleDiff v w = arccos |⟪v, w⟫|`. -/
theorem unorientedAngleDiff_eq_arccos_abs_inner {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    unorientedAngleDiff v w = Real.arccos |⟪v, w⟫_ℝ| := by
  have hcs : |⟪v, w⟫_ℝ| ≤ 1 := by
    calc |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
      _ = 1 := by rw [hv, hw, mul_one]
  rw [unorientedAngleDiff_apply, min_eq_right hcs]

/-- Coinciding unit vectors have zero unoriented angle difference. -/
theorem unorientedAngleDiff_self_of_norm_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    unorientedAngleDiff v v = 0 := by
  rw [unorientedAngleDiff_eq_arccos_abs_inner hv hv, real_inner_self_eq_norm_sq, hv, one_pow,
    abs_one, Real.arccos_one]

/-- Orthogonal vectors have unoriented angle difference equal to `π / 2`. -/
theorem unorientedAngleDiff_eq_pi_div_two_of_inner_zero {v w : EuclideanSpace ℝ (Fin 2)}
    (hvw : ⟪v, w⟫_ℝ = 0) :
    unorientedAngleDiff v w = Real.pi / 2 := by
  rw [unorientedAngleDiff_apply, hvw, abs_zero, min_eq_right zero_le_one, Real.arccos_zero]

/-- Two unit vectors have zero unoriented angle difference if and only if they are collinear
(`v = w` or `v = -w`). -/
theorem unorientedAngleDiff_eq_zero_iff_of_norm_one {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    unorientedAngleDiff v w = 0 ↔ v = w ∨ v = -w := by
  have hcs : |⟪v, w⟫_ℝ| ≤ 1 := by
    calc |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
      _ = 1 := by rw [hv, hw, mul_one]
  have habs : 1 ≤ |⟪v, w⟫_ℝ| ↔ |⟪v, w⟫_ℝ| = 1 :=
    ⟨fun h ↦ le_antisymm hcs h, fun h ↦ h.ge⟩
  rw [unorientedAngleDiff_eq_arccos_abs_inner hv hw, Real.arccos_eq_zero, habs,
    abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · left
      have hsq : ‖v - w‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv, hw, h]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right
      have hsq : ‖v + w‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hv, hw, h]; norm_num
      exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | rfl)
    · left; rw [real_inner_self_eq_norm_sq, hv, one_pow]
    · right; rw [inner_neg_left, real_inner_self_eq_norm_sq, hw, one_pow]

end DominantDirectionAndAngle

/-! ### 4. Unconditional Joint Pipeline Witness and Small-Noise Consistency -/

section PipelineWitness

private lemma abs_mul_sub_mul_le {a₁ b₁ a₂ b₂ Ma Mb : ℝ} (ha : |a₂| ≤ Ma) (hb : |b₁| ≤ Mb) :
    |a₁ * b₁ - a₂ * b₂| ≤ Mb * |a₁ - a₂| + Ma * |b₁ - b₂| := by
  calc |a₁ * b₁ - a₂ * b₂| = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ |a₁ - a₂| * Mb + Ma * |b₁ - b₂| :=
        add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ = Mb * |a₁ - a₂| + Ma * |b₁ - b₂| := by ring

private lemma abs_sqrt_example3Eig1_le (p : EuclideanSpace ℝ (Fin 2)) :
    |Real.sqrt (example3Eig1 p)| ≤ 2 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
    Real.sqrt_le_sqrt (by linarith [example3Eig1_le p] : example3Eig1 p ≤ 2 ^ 2)

private lemma abs_sqrt_example3Eig2_le (p : EuclideanSpace ℝ (Fin 2)) :
    |Real.sqrt (example3Eig2 p)| ≤ 2 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
    Real.sqrt_le_sqrt (by linarith [example3Eig2_le p] : example3Eig2 p ≤ 2 ^ 2)

private lemma example3DiffSqrt_entry (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i k : Fin 2) :
    example3DiffSqrt T p t i k =
      match i, k with
      | 0, 0 => Real.cos (example3Angle T p t) * Real.sqrt (example3Eig1 p)
      | 0, 1 => -(Real.sin (example3Angle T p t) * Real.sqrt (example3Eig2 p))
      | 1, 0 => Real.sin (example3Angle T p t) * Real.sqrt (example3Eig1 p)
      | 1, 1 => Real.cos (example3Angle T p t) * Real.sqrt (example3Eig2 p) := by
  rw [example3DiffSqrt_apply]
  fin_cases i <;> fin_cases k <;>
    simp [rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma abs_example3DiffSqrt_entry_le (T : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i k : Fin 2) :
    |example3DiffSqrt T p t i k| ≤ 2 := by
  have hc := Real.abs_cos_le_one (example3Angle T p t)
  have hs := Real.abs_sin_le_one (example3Angle T p t)
  have h1 := abs_sqrt_example3Eig1_le p
  have h2 := abs_sqrt_example3Eig2_le p
  rw [example3DiffSqrt_entry]
  fin_cases i <;> fin_cases k <;> simp only [abs_neg, abs_mul]
  · exact (mul_le_mul hc h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · exact (mul_le_mul hs h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · exact (mul_le_mul hs h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · exact (mul_le_mul hc h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma abs_example3DiffSqrt_entry_sub_le (T : ℝ) (τ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (i k : Fin 2) :
    |example3DiffSqrt T x τ i k - example3DiffSqrt T y τ i k| ≤
      (Real.pi ^ 2 + Real.pi + (2 * Real.sqrt (1 / 20))⁻¹ * (Real.pi / 5)) * ‖x - y‖ := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsin_pi : ∀ j : Fin 2,
      |Real.sin (Real.pi * x.ofLp j) - Real.sin (Real.pi * y.ofLp j)| ≤ Real.pi * ‖x - y‖ :=
    fun j ↦ (Real.abs_sin_sub_sin_le _ _).trans <| by
      rw [← mul_sub, abs_mul, abs_of_nonneg hpi]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) j) hpi
  have hcos_pi : ∀ j : Fin 2,
      |Real.cos (Real.pi * x.ofLp j) - Real.cos (Real.pi * y.ofLp j)| ≤ Real.pi * ‖x - y‖ :=
    fun j ↦ (Real.abs_cos_sub_cos_le _ _).trans <| by
      rw [← mul_sub, abs_mul, abs_of_nonneg hpi]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) j) hpi
  have hs0_sq : |Real.sin (Real.pi * x.ofLp 0) ^ 2 - Real.sin (Real.pi * y.ofLp 0) ^ 2| ≤
      2 * Real.pi * ‖x - y‖ := by
    simpa only [sq, one_mul] using
      (abs_mul_sub_mul_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans
        (by linarith [hsin_pi 0])
  have hc0_sq : |Real.cos (Real.pi * x.ofLp 0) ^ 2 - Real.cos (Real.pi * y.ofLp 0) ^ 2| ≤
      2 * Real.pi * ‖x - y‖ := by
    simpa only [sq, one_mul] using
      (abs_mul_sub_mul_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans
        (by linarith [hcos_pi 0])
  have hs1_sq : |Real.sin (Real.pi * x.ofLp 1) ^ 2 - Real.sin (Real.pi * y.ofLp 1) ^ 2| ≤
      2 * Real.pi * ‖x - y‖ := by
    simpa only [sq, one_mul] using
      (abs_mul_sub_mul_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans
        (by linarith [hsin_pi 1])
  have hd1 : |example3Eig1 x - example3Eig1 y| ≤ 2 * Real.pi * ‖x - y‖ := by
    rw [example3Eig1_apply, example3Eig1_apply]
    have hsub : (1 + (1 / 2 : ℝ) * Real.sin (Real.pi * x.ofLp 0) ^ 2 *
          Real.sin (Real.pi * x.ofLp 1) ^ 2) -
        (1 + (1 / 2 : ℝ) * Real.sin (Real.pi * y.ofLp 0) ^ 2 *
          Real.sin (Real.pi * y.ofLp 1) ^ 2) =
        (1 / 2 : ℝ) * (Real.sin (Real.pi * x.ofLp 0) ^ 2 * Real.sin (Real.pi * x.ofLp 1) ^ 2 -
          Real.sin (Real.pi * y.ofLp 0) ^ 2 * Real.sin (Real.pi * y.ofLp 1) ^ 2) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
    have hp := abs_mul_sub_mul_le
      (a₁ := Real.sin (Real.pi * x.ofLp 0) ^ 2) (b₁ := Real.sin (Real.pi * x.ofLp 1) ^ 2)
      (a₂ := Real.sin (Real.pi * y.ofLp 0) ^ 2) (b₂ := Real.sin (Real.pi * y.ofLp 1) ^ 2)
      ((abs_of_nonneg (sq_nonneg _)).trans_le (Real.sin_sq_le_one _))
      ((abs_of_nonneg (sq_nonneg _)).trans_le (Real.sin_sq_le_one _))
    linarith
  have hd2 : |example3Eig2 x - example3Eig2 y| ≤ (Real.pi / 5) * ‖x - y‖ := by
    rw [example3Eig2_apply, example3Eig2_apply]
    have hsub : ((1 / 20 : ℝ) + (1 / 20 : ℝ) * Real.cos (Real.pi * x.ofLp 0) ^ 2 *
          Real.sin (Real.pi * x.ofLp 1) ^ 2) -
        ((1 / 20 : ℝ) + (1 / 20 : ℝ) * Real.cos (Real.pi * y.ofLp 0) ^ 2 *
          Real.sin (Real.pi * y.ofLp 1) ^ 2) =
        (1 / 20 : ℝ) * (Real.cos (Real.pi * x.ofLp 0) ^ 2 * Real.sin (Real.pi * x.ofLp 1) ^ 2 -
          Real.cos (Real.pi * y.ofLp 0) ^ 2 * Real.sin (Real.pi * y.ofLp 1) ^ 2) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
    have hp := abs_mul_sub_mul_le
      (a₁ := Real.cos (Real.pi * x.ofLp 0) ^ 2) (b₁ := Real.sin (Real.pi * x.ofLp 1) ^ 2)
      (a₂ := Real.cos (Real.pi * y.ofLp 0) ^ 2) (b₂ := Real.sin (Real.pi * y.ofLp 1) ^ 2)
      ((abs_of_nonneg (sq_nonneg _)).trans_le (Real.cos_sq_le_one _))
      ((abs_of_nonneg (sq_nonneg _)).trans_le (Real.sin_sq_le_one _))
    linarith
  have hsq1 : |Real.sqrt (example3Eig1 x) - Real.sqrt (example3Eig1 y)| ≤ Real.pi * ‖x - y‖ := by
    have h := (abs_sqrt_sub_sqrt_le_of_le zero_lt_one
      (one_le_example3Eig1 x) (one_le_example3Eig1 y)).trans
      (mul_le_mul_of_nonneg_left hd1 (by positivity))
    rw [Real.sqrt_one, mul_one] at h
    exact h.trans_eq (by ring)
  have hsq2 : |Real.sqrt (example3Eig2 x) - Real.sqrt (example3Eig2 y)| ≤
      (2 * Real.sqrt (1 / 20))⁻¹ * (Real.pi / 5) * ‖x - y‖ :=
    ((abs_sqrt_sub_sqrt_le_of_le (by norm_num : (0 : ℝ) < 1 / 20)
      (one_div_twenty_le_example3Eig2 x) (one_div_twenty_le_example3Eig2 y)).trans
      (mul_le_mul_of_nonneg_left hd2 (by positivity))).trans_eq (by ring)
  have hang : |example3Angle T x τ - example3Angle T y τ| ≤ (Real.pi ^ 2 / 2) * ‖x - y‖ := by
    rw [example3Angle_apply, example3Angle_apply]
    have hsub : ((Real.pi / 4) * Real.sin (Real.pi * x.ofLp 0) * Real.cos (Real.pi * x.ofLp 1) +
          (Real.pi / 8) * Real.sin (2 * Real.pi * τ / T)) -
        ((Real.pi / 4) * Real.sin (Real.pi * y.ofLp 0) * Real.cos (Real.pi * y.ofLp 1) +
          (Real.pi / 8) * Real.sin (2 * Real.pi * τ / T)) =
        (Real.pi / 4) * (Real.sin (Real.pi * x.ofLp 0) * Real.cos (Real.pi * x.ofLp 1) -
          Real.sin (Real.pi * y.ofLp 0) * Real.cos (Real.pi * y.ofLp 1)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    have hp := abs_mul_sub_mul_le
      (a₁ := Real.sin (Real.pi * x.ofLp 0)) (b₁ := Real.cos (Real.pi * x.ofLp 1))
      (a₂ := Real.sin (Real.pi * y.ofLp 0)) (b₂ := Real.cos (Real.pi * y.ofLp 1))
      (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    nlinarith [hsin_pi 0, hcos_pi 1]
  have hcos_th := (Real.abs_cos_sub_cos_le (example3Angle T x τ) (example3Angle T y τ)).trans hang
  have hsin_th := (Real.abs_sin_sub_sin_le (example3Angle T x τ) (example3Angle T y τ)).trans hang
  have hbd1 := abs_sqrt_example3Eig1_le x
  have hbd2 := abs_sqrt_example3Eig2_le x
  have hnn1 : 0 ≤ Real.pi * ‖x - y‖ := mul_nonneg hpi (norm_nonneg _)
  have hnn2 : 0 ≤ (2 * Real.sqrt (1 / 20))⁻¹ * (Real.pi / 5) * ‖x - y‖ := by positivity
  rw [example3DiffSqrt_entry, example3DiffSqrt_entry]
  fin_cases i <;> fin_cases k
  · have hp := abs_mul_sub_mul_le
      (a₁ := Real.cos (example3Angle T x τ)) (b₁ := Real.sqrt (example3Eig1 x))
      (a₂ := Real.cos (example3Angle T y τ)) (b₂ := Real.sqrt (example3Eig1 y))
      (Real.abs_cos_le_one _) hbd1
    nlinarith
  · rw [show -(Real.sin (example3Angle T x τ) * Real.sqrt (example3Eig2 x)) -
        -(Real.sin (example3Angle T y τ) * Real.sqrt (example3Eig2 y)) =
        -(Real.sin (example3Angle T x τ) * Real.sqrt (example3Eig2 x) -
          Real.sin (example3Angle T y τ) * Real.sqrt (example3Eig2 y)) by ring, abs_neg]
    have hp := abs_mul_sub_mul_le
      (a₁ := Real.sin (example3Angle T x τ)) (b₁ := Real.sqrt (example3Eig2 x))
      (a₂ := Real.sin (example3Angle T y τ)) (b₂ := Real.sqrt (example3Eig2 y))
      (Real.abs_sin_le_one _) hbd2
    nlinarith
  · have hp := abs_mul_sub_mul_le
      (a₁ := Real.sin (example3Angle T x τ)) (b₁ := Real.sqrt (example3Eig1 x))
      (a₂ := Real.sin (example3Angle T y τ)) (b₂ := Real.sqrt (example3Eig1 y))
      (Real.abs_sin_le_one _) hbd1
    nlinarith
  · have hp := abs_mul_sub_mul_le
      (a₁ := Real.cos (example3Angle T x τ)) (b₁ := Real.sqrt (example3Eig2 x))
      (a₂ := Real.cos (example3Angle T y τ)) (b₂ := Real.sqrt (example3Eig2 y))
      (Real.abs_cos_le_one _) hbd2
    nlinarith

/-- Smooth small-noise flow regularity package (`SmoothSmallNoiseFlowData`) for the truncated
double-gyre velocity `doubleGyreVelTrunc A eg ω` and anisotropic diffusion `example3DiffSqrt T`
on `[0, T]`. -/
theorem smoothSmallNoiseFlowData_doubleGyre_aniso (A eg ω T : ℝ) :
    Nonempty (SmoothSmallNoiseFlowData 2 2 (doubleGyreVelTrunc A eg ω) (example3DiffSqrt T) T) := by
  let u := doubleGyreVelTrunc A eg ω
  obtain ⟨hu_cont, hFu_cont, K, hK_nn, hu_lip⟩ := doubleGyreVelTrunc_regularity A eg ω 0 T
  have hu_cd : ∀ τ ∈ Icc 0 T, ContDiff ℝ 2 (fun x ↦ u x τ) := fun τ _ ↦
    (contDiff_uncurry_doubleGyreVelTrunc A eg ω 2).comp (contDiff_id.prodMk contDiff_const)
  have hFu_bd : ∀ x, ∀ τ ∈ Icc 0 T, ‖fderiv ℝ (fun z ↦ u z τ) x‖ ≤ K := fun x τ hτ ↦
    norm_fderiv_le_of_lip' ℝ hK_nn (.of_forall fun y ↦ hu_lip τ hτ y x)
  have hu3 : ContDiff ℝ 3 (uncurry u) := contDiff_uncurry_doubleGyreVelTrunc A eg ω 3
  let inlCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let compInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))).flip inlCLM
  have hD2_eq : ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x =
        compInl.comp ((fderiv ℝ (fderiv ℝ (uncurry u)) (x, τ)).comp inlCLM) := fun τ x ↦ by
    have h1 : (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) =
        fun z ↦ compInl (fderiv ℝ (uncurry u) (z, τ)) := by
      funext z
      have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w, τ)) inlCLM z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const τ z)
      exact (((hu3.differentiable (by decide)) (z, τ)).hasFDerivAt.comp z hinl).fderiv
    rw [h1]
    have hDf_at : HasFDerivAt (fderiv ℝ (uncurry u))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (x, τ)) (x, τ) :=
      ((hu3.fderiv_right (by decide)).differentiable one_ne_zero (x, τ)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z, τ)) inlCLM x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    exact (compInl.hasFDerivAt.comp x (hDf_at.comp x hinl)).fderiv
  have hD2_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w p.1) z) p.2 := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w p.1) z) p.2) =
        fun p ↦ compInl.comp ((fderiv ℝ (fderiv ℝ (uncurry u)) (p.2, p.1)).comp inlCLM) := by
      funext p; exact hD2_eq p.1 p.2
    rw [hfn]
    have hDf_cont : Continuous (fderiv ℝ (fderiv ℝ (uncurry u))) :=
      (hu3.fderiv_right (by decide)).continuous_fderiv one_ne_zero
    let postComp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
      ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) compInl
    let preInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) × ℝ)
      ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))).flip inlCLM
    exact postComp.continuous.comp
      (preInl.continuous.comp (hDf_cont.comp (continuous_snd.prodMk continuous_fst)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5)).exists_bound_of_continuousOn
    hD2_cont.norm.continuousOn (s := Icc 0 T ×ˢ Metric.closedBall 0 5)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hD2_bd : ∀ x, ∀ τ ∈ Icc 0 T,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x‖ ≤ M := fun x τ hτ ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5
    · exact (le_abs_self _).trans ((hM₀ (τ, x) ⟨hτ, hx⟩).trans (le_max_left M₀ 0))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hzero : (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) =ᶠ[𝓝 x] 0 := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2))
          fun y hy ↦ ?_
        have hy_zero : (fun w ↦ u w τ) =ᶠ[𝓝 y] 0 := by
          refine Filter.mem_of_superset (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2))
            fun z hz ↦ ?_
          have hz4 : dgCutoffBump.rOut ≤ dist z 0 := by
            rw [dist_zero_right]
            have hxy : ‖x - y‖ < 1 / 2 := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hy
            have hyz : ‖y - z‖ < 1 / 2 := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hz
            have htri : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
            have hxz : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
            change (4 : ℝ) ≤ ‖z‖
            linarith
          simp [u, doubleGyreVelTrunc_def, dgCutoffBump.zero_of_le_dist hz4]
        simp [hy_zero.fderiv_eq]
      rw [hzero.fderiv_eq]
      simp [hM_nn]
  exact ⟨{
    u_continuousOn := hu_cont
    u_contDiff_space := hu_cd
    fderiv_u_continuousOn := hFu_cont
    Ku := K
    Ku_nonneg := hK_nn
    fderiv_u_norm_le := hFu_bd
    Mu := M
    Mu_nonneg := hM_nn
    second_fderiv_u_norm_le := hD2_bd
    B_continuousOn := (continuous_uncurry_example3DiffSqrt T).continuousOn
    Bmax := 2
    Bmax_nonneg := by norm_num
    B_entry_le := fun x τ _ i k ↦ abs_example3DiffSqrt_entry_le T x τ i k
    LB := Real.pi ^ 2 + Real.pi + (2 * Real.sqrt (1 / 20))⁻¹ * (Real.pi / 5)
    LB_nonneg := by positivity
    B_entry_lip := fun τ _ x y i k ↦ abs_example3DiffSqrt_entry_sub_le T τ x y i k }⟩

/-- **Unconditional joint pipeline non-vacuity witness for Example 3**: on the truncated double-gyre
flow `doubleGyreVelTrunc dgA dgEps dgOmega` with anisotropic diffusion `example3DiffSqrt 10`,
horizon `T = 10`, and interior initial point `x₀ = (1, 1 / 2)`, the characteristic covariance
`C(t)` is strictly positive definite at `t = 10`, satisfies the characteristic matrix Lyapunov ODE
`IsCharacteristicCovSolution`, agrees with the Eulerian pullback `charCovPullback`, admits a unit
dominant spreading eigenvector `e_max`, and has unoriented angle difference in `[0, π / 2]` against
the local dominant diffusion direction `example3DomDir` at the arrival point. -/
theorem exists_doubleGyre_aniso_pipeline_witness :
    let u := doubleGyreVelTrunc dgA dgEps dgOmega
    let B := example3DiffSqrt 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0.5]
    let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := charCovSol u B 0 10 (by norm_num) 0 0 x₀
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      eulerianCovField u B 0 10 (by norm_num) 0 (fun _ ↦ 0)
    ∃ (hH : (C 10).IsHermitian) (e_max : EuclideanSpace ℝ (Fin 2)),
      (C 10).PosDef ∧
      IsCharacteristicCovSolution u B 0 10 (by norm_num) 0 0 x₀ C ∧
      C 10 = charCovPullback Q u 0 10 0 10 x₀ ∧
      ‖e_max‖ = 1 ∧
      (C 10).toEuclideanLin e_max = (hH.eigenvalues₀ ⟨0, by decide⟩) • e_max ∧
      unorientedAngleDiff e_max (example3DomDir 10 (detFlow u 0 10 0 x₀ 10) 10) ∈
        Icc 0 (Real.pi / 2) := by
  intro u B x₀ C Q
  have hT : (0 : ℝ) < 10 := by norm_num
  have ht₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨le_rfl, hT.le⟩
  have hT_mem : (10 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨hT.le, le_rfl⟩
  obtain ⟨hu_cont, hFu_cont, K, _, hu_lip⟩ := doubleGyreVelTrunc_regularity dgA dgEps dgOmega 0 10
  have hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 10) :=
    (continuous_uncurry_example3DiffSqrt 10).continuousOn
  have hpd : (C 10).PosDef := posDef_charCovSol_doubleGyre_aniso dgA dgEps dgOmega hT x₀
  have hH : (C 10).IsHermitian :=
    isHermitian_charCovSol u B 0 10 hT.le 0 Matrix.isSymm_zero x₀ 10
  have hode : IsCharacteristicCovSolution u B 0 10 hT.le 0 0 x₀ C :=
    isCharacteristicCovSolution_charCovSol ht₀ hu_cont hFu_cont hu_lip hB_cont 0 x₀
  have hpull : C 10 = charCovPullback Q u 0 10 0 10 x₀ :=
    (charCovPullback_eulerianCovField B ht₀ hT_mem hu_cont hu_lip (fun _ ↦ 0) x₀).symm
  obtain ⟨e_max, he_norm, he_eig⟩ := exists_dominantSpreading_eigenvector hH
  have hang : unorientedAngleDiff e_max (example3DomDir 10 (detFlow u 0 10 0 x₀ 10) 10) ∈
      Icc 0 (Real.pi / 2) :=
    unorientedAngleDiff_mem_Icc e_max _
  exact ⟨hH, e_max, hpd, hode, hpull, he_norm, he_eig, hang⟩

/-- **Small-noise SDE realization and asymptotic moment-vFTLE consistency witness for Example 3**:
on `MultiWienerSpace (Fin 2)` with `T = 10` and `x₀ = (1, 1 / 2)`, strong SDE solutions exist for
every noise amplitude `ε` and their PDF-based vFTLE converges at rate `O(ε)` to the Eulerian
pullback moment-vFTLE. -/
theorem exists_doubleGyre_aniso_consistency_witness :
    let u := doubleGyreVelTrunc dgA dgEps dgOmega
    let B := example3DiffSqrt 10
    let T : ℝ≥0 := 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0.5]
    let Q := eulerianCovField u B 0 10 (by norm_num) 0 (fun _ ↦ 0)
    Nonempty (SmoothSmallNoiseFlowData 2 2 u B T) ∧
    TrajectoryInDomain Set.univ u T x₀ ∧
    (∀ ε : ℝ, ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord
        x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε) ∧
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₀ →
      ∀ {Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
          (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord
          x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        |covMatrixVFTLE (TauCeti.covMatrix ((multiWienerMeasure (Fin 2)).map (Xε T))) T -
          momentVFTLE ε (charCovPullback Q u 0 10 0 10 x₀) T| ≤ C_vftle * ε := by
  intro u B T x₀ Q
  have hT10 : (T : ℝ) = 10 := by norm_num [T]
  obtain ⟨hdata⟩ := smoothSmallNoiseFlowData_doubleGyre_aniso dgA dgEps dgOmega 10
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2) k t ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω
  have hproj : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
      (p.2, (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1 : ℝ)) :=
    continuous_snd.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp
      (NNReal.continuous_coe.comp continuous_fst)))
  have hsol : ∀ ε : ℝ, ∃ Xε : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultiSDESolution (multiWienerFiltration (Fin 2)) (multiWienerCoord (κ := Fin 2))
        (multiWienerMeasure (Fin 2)) isFilteredIndepPreBrownian_multiWienerCoord
        x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε := fun ε ↦ by
    refine ⟨sdePicardSolMultiWiener x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε),
      isMultiSDESolution_sdePicardSolMultiWiener x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε)
        ?_ ?_ ?_⟩
    · have hu_cl : uncurry (smallNoiseDrift u T) = fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
          u p.2 (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1) := by
        ext p i; simp [uncurry, smallNoiseDrift_apply]
      rw [hu_cl]
      have hu_on : ContinuousOn (uncurry u) (univ ×ˢ Icc 0 (T : ℝ)) := by
        simpa only [hT10] using hdata.u_continuousOn
      exact hu_on.comp_continuous hproj fun p ↦
        ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1).2⟩
    · intro i k
      have hB_cl : (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 2) ↦
          smallNoiseDiff B T ε p.1 p.2 i k) = fun p ↦
          ε * B p.2 (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1) i k := by
        ext p; simp [smallNoiseDiff_apply]
      rw [hB_cl]
      have hB_on : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 (T : ℝ)) := by
        simpa only [hT10] using hdata.B_continuousOn
      exact continuous_const.mul
        ((hB_on.comp_continuous hproj fun p ↦
          ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg p.1).2⟩).matrix_elem i k)
    · intro _
      refine ⟨hdata.Ku ^ 2 + 4 * ε ^ 2 * hdata.LB ^ 2, by positivity, fun t _ x y ↦ ?_⟩
      set s : ℝ := (Set.projIcc 0 (T : ℝ) T.coe_nonneg t : ℝ)
      have hs : s ∈ Icc (0 : ℝ) 10 := by
        simpa only [hT10] using (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2
      have hdu2 : ‖u x s - u y s‖ ^ 2 ≤ hdata.Ku ^ 2 * ‖x - y‖ ^ 2 := by
        calc ‖u x s - u y s‖ ^ 2 ≤ (hdata.Ku * ‖x - y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hdata.u_lipschitz hs x y) 2
          _ = hdata.Ku ^ 2 * ‖x - y‖ ^ 2 := by ring
      have hdB2 : ∑ i : Fin 2, ∑ k : Fin 2, (ε * B x s i k - ε * B y s i k) ^ 2 ≤
          4 * ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 := by
        have hent : ∀ i k : Fin 2, (ε * B x s i k - ε * B y s i k) ^ 2 ≤
            ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 := fun i k ↦ by
          rw [← mul_sub, mul_pow]
          have hsq : (B x s i k - B y s i k) ^ 2 ≤ (hdata.LB * ‖x - y‖) ^ 2 := by
            rw [← sq_abs (B x s i k - B y s i k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdata.B_entry_lip s hs x y i k) 2
          calc ε ^ 2 * (B x s i k - B y s i k) ^ 2
              ≤ ε ^ 2 * (hdata.LB * ‖x - y‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 := by ring
        calc ∑ i : Fin 2, ∑ k : Fin 2, (ε * B x s i k - ε * B y s i k) ^ 2
            ≤ ∑ _i : Fin 2, ∑ _k : Fin 2, ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hent i k
          _ = 4 * ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [smallNoiseDrift_def, smallNoiseDrift_def]
      simp only [smallNoiseDiff_apply]
      calc ‖u x s - u y s‖ ^ 2 + ∑ i : Fin 2, ∑ k : Fin 2, (ε * B x s i k - ε * B y s i k) ^ 2
          ≤ hdata.Ku ^ 2 * ‖x - y‖ ^ 2 + 4 * ε ^ 2 * hdata.LB ^ 2 * ‖x - y‖ ^ 2 :=
            add_le_add hdu2 hdB2
        _ = (hdata.Ku ^ 2 + 4 * ε ^ 2 * hdata.LB ^ 2) * ‖x - y‖ ^ 2 := by ring
  have hT_pos : (0 : ℝ) < 10 := by norm_num
  let hH := isHermitian_charCovSol u B 0 10 hT_pos.le 0 Matrix.isSymm_zero x₀ 10
  obtain ⟨hmin_pos, hc_le⟩ :=
    eigenvalues₀_charCovSol_doubleGyre_aniso_pos dgA dgEps dgOmega hT_pos x₀ hH
  obtain ⟨ε₀, hε₀, C_vftle, hCv_nn, hvftle⟩ := covMatrixVFTLE_smallNoise_sub_momentVFTLE_le
    (T := (10 : ℝ≥0)) hW_cont hdata hT_pos (hmin_pos.trans_le hc_le)
  have hpull : charCovPullback Q u 0 10 0 10 x₀ =
      charCovSol u B 0 10 hT_pos.le 0 0 x₀ 10 :=
    charCovPullback_eulerianCovField B ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩
      hdata.u_continuousOn (fun τ hτ ↦ hdata.u_lipschitz hτ) (fun _ ↦ 0) x₀
  refine ⟨⟨hdata⟩, trajectoryInDomain_iff.mpr fun _ _ ↦ mem_univ _, hsol,
    ε₀, hε₀, C_vftle, hCv_nn, fun {ε} hε {Xε} hXε ↦ ?_⟩
  rw [hpull]
  simpa only [T, NNReal.coe_ofNat] using
    hvftle x₀ le_rfl hε (by simpa only [T, NNReal.coe_ofNat] using hXε)

end PipelineWitness

end Papers.arxiv_2606_19681
