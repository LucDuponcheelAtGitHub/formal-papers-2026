module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_26381.Algorithm

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Specialization and Nonlinear Benchmark Systems

This module specializes the average block nonlinear Kaczmarz framework to linear systems of
equations and formalizes the performance metrics, residual stopping criterion, and the five
large-scale nonlinear benchmark systems studied in the numerical experiments of Renjie Ding,
Dongling Wang, and Jun Zou, *Average block nonlinear Kaczmarz methods with adaptive momentum for
nonlinear systems of equations*, `arXiv:2603.26381v1`:

1. **Linear system specialization**: the affine residual map `linearSystem A b x = A x - b`, its
   Fréchet derivative, Jacobian matrix, and row component gradients, exact fulfillment of
   `LocalTangentialCone` with zero tangential-cone modulus, characterization of the `x₀`-best
   approximation onto `{z | A z = b}` via `(ker A)ᗮ`, and reduction of `abnkmWeightedStep` on a
   singleton block `{i}` with `ω i = 1`, `α = 1`, `β = 0` to the classical Kaczmarz row projection.
2. **Numerical evaluation metrics and residual termination**: the CPU speed-up ratio `speedUpRatio`
   and the relative-absolute residual stopping predicate `isResidualTerminated`.
3. **Nonlinear benchmark systems**:
   - Modified Rosenbrock system (`modifiedRosenbrock`, `modifiedRosenbrockInit`,
     `modifiedRosenbrockSol`), smooth on `ℝ^{2p}` with verified closed-form root;
   - Extended Cragg–Levy system (`extendedCraggLevy`, `extendedCraggLevyInit`,
     `extendedCraggLevySol`), verified closed-form root, differentiability at the root, and
     nontrivial Jacobian kernel (`ker_fderiv_extendedCraggLevy_sol_ne_bot`) witnessing singularity;
   - Continuous and midpoint-discretized Chandrasekhar H-equation (`chandrasekharIntegralEq`,
     `chandrasekharNode`, `discreteChandrasekhar`, `discreteChandrasekharInit`), residual evaluation
     and differentiability at the zero initial guess;
   - Augmented Rosenbrock system (`augmentedRosenbrock`, `augmentedRosenbrockInit`,
     `augmentedRosenbrockSol`), smooth on `ℝ^{4p}` with verified closed-form root;
   - Extended Powell badly scaled system (`extendedPowell`, `extendedPowellInit`), smooth on
     `ℝ^{2p}` with nonvanishing initial residual for `0 < p`.

## Main declarations

- `NonlinearKaczmarz.linearSystem`, `NonlinearKaczmarz.hasFDerivAt_linearSystem`,
  `NonlinearKaczmarz.fderiv_linearSystem`, `NonlinearKaczmarz.differentiable_linearSystem`,
  `NonlinearKaczmarz.jacobianMatrix_linearSystem`, `NonlinearKaczmarz.compGrad_linearSystem`,
  `NonlinearKaczmarz.localTangentialCone_linearSystem`,
  `NonlinearKaczmarz.linearSystem_minNorm_iff`, `NonlinearKaczmarz.linearSystem_strict_minNorm`,
  `NonlinearKaczmarz.abnkmWeightedStep_linearSystem_singleton`.
- `NonlinearKaczmarz.speedUpRatio`, `NonlinearKaczmarz.one_lt_speedUpRatio_iff`,
  `NonlinearKaczmarz.isResidualTerminated`, `NonlinearKaczmarz.isResidualTerminated_of_eq_zero`.
- `NonlinearKaczmarz.modifiedRosenbrock`, `NonlinearKaczmarz.modifiedRosenbrockInit`,
  `NonlinearKaczmarz.modifiedRosenbrockSol`, `NonlinearKaczmarz.differentiable_modifiedRosenbrock`,
  `NonlinearKaczmarz.modifiedRosenbrock_sol_eq_zero`.
- `NonlinearKaczmarz.extendedCraggLevy`, `NonlinearKaczmarz.extendedCraggLevyInit`,
  `NonlinearKaczmarz.extendedCraggLevySol`, `NonlinearKaczmarz.extendedCraggLevy_sol_eq_zero`,
  `NonlinearKaczmarz.differentiableAt_extendedCraggLevy_sol`,
  `NonlinearKaczmarz.ker_fderiv_extendedCraggLevy_sol_ne_bot`.
- `NonlinearKaczmarz.chandrasekharIntegralEq`, `NonlinearKaczmarz.chandrasekharNode`,
  `NonlinearKaczmarz.chandrasekharNode_pos`, `NonlinearKaczmarz.discreteChandrasekhar`,
  `NonlinearKaczmarz.discreteChandrasekharInit`,
  `NonlinearKaczmarz.discreteChandrasekhar_init_apply`,
  `NonlinearKaczmarz.differentiableAt_discreteChandrasekhar_init`.
- `NonlinearKaczmarz.augmentedRosenbrock`, `NonlinearKaczmarz.augmentedRosenbrockInit`,
  `NonlinearKaczmarz.augmentedRosenbrockSol`,
  `NonlinearKaczmarz.differentiable_augmentedRosenbrock`,
  `NonlinearKaczmarz.augmentedRosenbrock_sol_eq_zero`.
- `NonlinearKaczmarz.extendedPowell`, `NonlinearKaczmarz.extendedPowellInit`,
  `NonlinearKaczmarz.differentiable_extendedPowell`,
  `NonlinearKaczmarz.extendedPowell_init_ne_zero`.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - Section 1 (`Eq. (1.2)`, `ex_article.tex:101`): `NonlinearKaczmarz.linearSystem`,
    `NonlinearKaczmarz.compGrad_linearSystem`,
    `NonlinearKaczmarz.abnkmWeightedStep_linearSystem_singleton`.
  - Section 3 (linear specialization following `Lemma 3.2`, `ex_article.tex:484`):
    `NonlinearKaczmarz.localTangentialCone_linearSystem`,
    `NonlinearKaczmarz.linearSystem_minNorm_iff`,
    `NonlinearKaczmarz.linearSystem_strict_minNorm`.
  - Section 4 (`Eq. (4.1)`, residual stopping rule, `ex_article.tex:970–975`):
    `NonlinearKaczmarz.speedUpRatio`, `NonlinearKaczmarz.one_lt_speedUpRatio_iff`,
    `NonlinearKaczmarz.isResidualTerminated`,
    `NonlinearKaczmarz.isResidualTerminated_of_eq_zero`.
  - Section 4 (`Problem 4.1`, `ex_article.tex:1000–1010`): `NonlinearKaczmarz.modifiedRosenbrock`,
    `NonlinearKaczmarz.modifiedRosenbrockInit`, `NonlinearKaczmarz.modifiedRosenbrockSol`,
    `NonlinearKaczmarz.differentiable_modifiedRosenbrock`,
    `NonlinearKaczmarz.modifiedRosenbrock_sol_eq_zero`.
  - Section 4 (`Problem 4.2`, `ex_article.tex:1071–1085`): `NonlinearKaczmarz.extendedCraggLevy`,
    `NonlinearKaczmarz.extendedCraggLevyInit`, `NonlinearKaczmarz.extendedCraggLevySol`,
    `NonlinearKaczmarz.extendedCraggLevy_sol_eq_zero`,
    `NonlinearKaczmarz.differentiableAt_extendedCraggLevy_sol`,
    `NonlinearKaczmarz.ker_fderiv_extendedCraggLevy_sol_ne_bot`.
  - Section 4 (`Problem 4.3`, `Eq. (4.3)`, `ex_article.tex:1135–1147`):
    `NonlinearKaczmarz.chandrasekharIntegralEq`,
    `NonlinearKaczmarz.chandrasekharNode`, `NonlinearKaczmarz.discreteChandrasekhar`,
    `NonlinearKaczmarz.discreteChandrasekharInit`,
    `NonlinearKaczmarz.discreteChandrasekhar_init_apply`,
    `NonlinearKaczmarz.differentiableAt_discreteChandrasekhar_init`.
  - Section 4 (`Problem 4.4`, `ex_article.tex:1215–1228`):
    `NonlinearKaczmarz.augmentedRosenbrock`,
    `NonlinearKaczmarz.augmentedRosenbrockInit`, `NonlinearKaczmarz.augmentedRosenbrockSol`,
    `NonlinearKaczmarz.differentiable_augmentedRosenbrock`,
    `NonlinearKaczmarz.augmentedRosenbrock_sol_eq_zero`.
  - Section 4 (`Problem 4.5`, `ex_article.tex:1270–1282`): `NonlinearKaczmarz.extendedPowell`,
    `NonlinearKaczmarz.extendedPowellInit`, `NonlinearKaczmarz.differentiable_extendedPowell`,
    `NonlinearKaczmarz.extendedPowell_init_ne_zero`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Linear System Specialization -/

section LinearSpecialization

variable {m n : ℕ}

/-- Affine residual operator $F(x) = A x - b$ associated with a real linear system $A x = b$. -/
noncomputable def linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin x - b

/-- Definitional expansion of `linearSystem`. -/
theorem linearSystem_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    linearSystem A b x = A.toEuclideanLin x - b := by rfl

@[simp]
theorem linearSystem_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    linearSystem A b x i = A.toEuclideanLin x i - b i := by rfl

/-- The Fréchet derivative of `linearSystem A b` at every point `x` is the continuous linear map
induced by `A.toEuclideanLin`. -/
theorem hasFDerivAt_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (linearSystem A b) A.toEuclideanLin.toContinuousLinearMap x :=
  A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const b

/-- Explicit formula for `fderiv ℝ (linearSystem A b) x`. -/
@[simp]
theorem fderiv_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (linearSystem A b) x = A.toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_linearSystem A b x).fderiv

/-- `linearSystem A b` is globally Fréchet differentiable on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (linearSystem A b) :=
  fun x ↦ (hasFDerivAt_linearSystem A b x).differentiableAt

/-- The Jacobian matrix of `linearSystem A b` at every point `x` equals `A`. -/
@[simp]
theorem jacobianMatrix_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (linearSystem A b) x = A := by
  ext i j
  have h := congr_arg (fun y : EuclideanSpace ℝ (Fin m) ↦ y i)
    (toEuclideanLin_jacobianMatrix (linearSystem A b) x (EuclideanSpace.single j 1))
  rw [fderiv_linearSystem, LinearMap.coe_toContinuousLinearMap'] at h
  simpa [Matrix.toLpLin_apply, PiLp.single_apply] using h

/-- The `i`-th component gradient of `linearSystem A b` at `x` equals the transposed `i`-th row
`Aᵀ eᵢ`. -/
@[simp]
theorem compGrad_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    compGrad (linearSystem A b) x i = Aᵀ.toEuclideanLin (EuclideanSpace.single i 1) := by
  rw [compGrad_def, jacobianMatrix_linearSystem]

/-- Every affine system `linearSystem A b` satisfies `LocalTangentialCone` on any closed ball
`Metric.closedBall x₀ δ₀` with `0 < δ₀` and any `0 ≤ η < 1 / 2`, witnessed by component moduli
`ηᵢ = 0` since `F(x) - F(y) - F'(x)(x - y) = 0`. -/
theorem localTangentialCone_linearSystem (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ₀ η : ℝ} (hδ₀ : 0 < δ₀) (hη₀ : 0 ≤ η) (hη : η < 1 / 2) :
    LocalTangentialCone (linearSystem A b) (Metric.closedBall x₀ δ₀) x₀ δ₀ η :=
  { isClosed_D := Metric.isClosed_closedBall
    isBounded_D := Metric.isBounded_closedBall
    x₀_mem_D := Metric.mem_closedBall_self hδ₀.le
    differentiableOn_D := (differentiable_linearSystem A b).differentiableOn
    δ₀_pos := hδ₀
    ball_subset_D := Metric.ball_subset_closedBall
    η_nonneg := hη₀
    η_lt_half := hη
    tangentialCone := fun i ↦ ⟨0, le_rfl, hη₀, fun x _ y _ ↦ by
      rw [fderiv_linearSystem, LinearMap.coe_toContinuousLinearMap', map_sub]
      simp only [linearSystem_apply, PiLp.sub_apply, zero_mul]
      have hzero :
          A.toEuclideanLin x i - b i - (A.toEuclideanLin y i - b i) -
            (A.toEuclideanLin x i - A.toEuclideanLin y i) = 0 := by ring
      rw [hzero, abs_zero]⟩ }

private lemma linearSystem_sub_mem_ker {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {z x_star : EuclideanSpace ℝ (Fin n)}
    (hz : linearSystem A b z = 0) (hxs : linearSystem A b x_star = 0) :
    z - x_star ∈ LinearMap.ker A.toEuclideanLin := by
  rw [linearSystem_def, sub_eq_zero] at hz hxs
  rw [LinearMap.mem_ker, map_sub, hz, hxs, sub_self]

/-- Strict best-approximation property for linear systems: if `linearSystem A b x_star = 0` and
`x_star - x₀ ∈ (ker A)ᗮ`, then every distinct solution `z ≠ x_star` of `linearSystem A b z = 0`
satisfies `‖x_star - x₀‖ < ‖z - x₀‖`. -/
theorem linearSystem_strict_minNorm {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ x_star z : EuclideanSpace ℝ (Fin n)}
    (hxs : linearSystem A b x_star = 0)
    (horth : x_star - x₀ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ)
    (hz : linearSystem A b z = 0) (hne : z ≠ x_star) :
    ‖x_star - x₀‖ < ‖z - x₀‖ := by
  have hker : z - x_star ∈ LinearMap.ker A.toEuclideanLin :=
    linearSystem_sub_mem_ker hz hxs
  have hinner : ⟪z - x_star, x_star - x₀⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth (z - x_star) hker
  have hpyth : ‖z - x₀‖ ^ 2 = ‖z - x_star‖ ^ 2 + ‖x_star - x₀‖ ^ 2 := by
    have hsplit : z - x₀ = (z - x_star) + (x_star - x₀) := by abel
    rw [hsplit, norm_add_sq_real, hinner]
    ring
  have hpos : 0 < ‖z - x_star‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt_sq : ‖x_star - x₀‖ ^ 2 < ‖z - x₀‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x_star - x₀), norm_nonneg (z - x₀)]

/-- Global best-approximation characterization for linear systems: a solution `x_star` of
`linearSystem A b x_star = 0` satisfies `x_star - x₀ ∈ (ker A)ᗮ` if and only if `x_star` minimizes
`‖z - x₀‖` over the entire solution manifold `{z | linearSystem A b z = 0}`. -/
theorem linearSystem_minNorm_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ x_star : EuclideanSpace ℝ (Fin n)}
    (hxs : linearSystem A b x_star = 0) :
    x_star - x₀ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ↔
      ∀ z, linearSystem A b z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖ := by
  constructor
  · intro horth z hz
    rcases eq_or_ne z x_star with rfl | hne
    · exact le_rfl
    · exact (linearSystem_strict_minNorm hxs horth hz hne).le
  · intro hmin
    rw [Submodule.mem_orthogonal]
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    let t : ℝ := -⟪v, x_star - x₀⟫_ℝ / ‖v‖ ^ 2
    have hz_sol : linearSystem A b (x_star + t • v) = 0 := by
      rw [linearSystem_def] at hxs ⊢
      rw [map_add, map_smul, LinearMap.mem_ker.mp hv, smul_zero, add_zero]
      exact hxs
    have hle : ‖x_star - x₀‖ ^ 2 ≤ ‖(x_star - x₀) + t • v‖ ^ 2 := by
      have heq : x_star + t • v - x₀ = (x_star - x₀) + t • v := by abel
      rw [← heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmin (x_star + t • v) hz_sol) 2
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm v (x_star - x₀), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hcomb : 2 * (t * ⟪v, x_star - x₀⟫_ℝ) + t ^ 2 * ‖v‖ ^ 2 =
        -(⟪v, x_star - x₀⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
      dsimp [t]
      field_simp [hv2_pos.ne']
      ring
    rw [add_assoc, hcomb] at hle
    have hnonpos : ⟪v, x_star - x₀⟫_ℝ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
    have hsq_zero : ⟪v, x_star - x₀⟫_ℝ ^ 2 = 0 := by
      have hge : 0 ≤ ⟪v, x_star - x₀⟫_ℝ ^ 2 / ‖v‖ ^ 2 :=
        div_nonneg (sq_nonneg _) hv2_pos.le
      have heq0 : ⟪v, x_star - x₀⟫_ℝ ^ 2 / ‖v‖ ^ 2 = 0 := le_antisymm hnonpos hge
      exact (div_eq_zero_iff.mp heq0).resolve_right hv2_pos.ne'
    exact sq_eq_zero_iff.mp hsq_zero

/-- On a singleton block `{i}` with unit weight `ω i = 1`, step size `α = 1`, and zero momentum
`β = 0`, `abnkmWeightedStep` applied to `linearSystem A b` reduces to the classical Kaczmarz
hyperplane projection `x - (F_i(x) / ‖∇F_i(x)‖^2) • ∇F_i(x)`. -/
theorem abnkmWeightedStep_linearSystem_singleton (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ω : Fin m → ℝ} {i : Fin m} (hω : ω i = 1)
    (x_prev x : EuclideanSpace ℝ (Fin n)) :
    abnkmWeightedStep (linearSystem A b) ω {i} 1 0 x_prev x =
      x - ((linearSystem A b x i) / ‖compGrad (linearSystem A b) x i‖ ^ 2) •
        compGrad (linearSystem A b) x i := by
  rw [abnkmWeightedStep_zero_beta, one_smul, avgBlockDir_def, Finset.sum_singleton, hω, one_mul]

end LinearSpecialization

/-! ### 2. Performance Metrics and Residual Stopping Criterion -/

section MetricsAndStopping

variable {m n : ℕ}

/-- Speed-up ratio $\mathrm{SU} = \mathrm{cpuOther} / \mathrm{cpuAbnkam}$ comparing the CPU runtime
of a baseline method against that of ABNKAm. -/
noncomputable def speedUpRatio (cpuOther cpuAbnkam : ℝ) : ℝ :=
  cpuOther / cpuAbnkam

/-- Definitional expansion of `speedUpRatio`. -/
theorem speedUpRatio_def (cpuOther cpuAbnkam : ℝ) :
    speedUpRatio cpuOther cpuAbnkam = cpuOther / cpuAbnkam := by rfl

/-- When `0 < cpuAbnkam`, the speed-up ratio exceeds `1` if and only if `cpuAbnkam < cpuOther`. -/
theorem one_lt_speedUpRatio_iff {cpuOther cpuAbnkam : ℝ} (hpos : 0 < cpuAbnkam) :
    1 < speedUpRatio cpuOther cpuAbnkam ↔ cpuAbnkam < cpuOther := by
  rw [speedUpRatio_def, one_lt_div hpos]

/-- Combined absolute-relative residual stopping criterion
$\|F(x)\|_2 \le \tau_a + \tau_r \|F(x_0)\|_2$. -/
def isResidualTerminated
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ_a τ_r : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖F x‖ ≤ τ_a + τ_r * ‖F x₀‖

/-- Definitional expansion of `isResidualTerminated`. -/
theorem isResidualTerminated_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ_a τ_r : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    isResidualTerminated F τ_a τ_r x₀ x ↔ ‖F x‖ ≤ τ_a + τ_r * ‖F x₀‖ := by rfl

/-- For nonnegative tolerances `0 ≤ τ_a` and `0 ≤ τ_r`, every exact root `F x = 0` satisfies
`isResidualTerminated F τ_a τ_r x₀ x`. -/
theorem isResidualTerminated_of_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ_a τ_r : ℝ} (hτ_a : 0 ≤ τ_a) (hτ_r : 0 ≤ τ_r)
    (x₀ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : F x = 0) :
    isResidualTerminated F τ_a τ_r x₀ x := by
  rw [isResidualTerminated_def, hx, norm_zero]
  exact add_nonneg hτ_a (mul_nonneg hτ_r (norm_nonneg _))

end MetricsAndStopping

/-! ### 3. Coordinate Differentiability Helper -/

private lemma differentiable_coord {d : ℕ} (j : Fin d) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).differentiable

/-! ### 4. Benchmark 1: Modified Rosenbrock System -/

section ModifiedRosenbrock

/-- The modified Rosenbrock nonlinear operator on `EuclideanSpace ℝ (Fin (2 * p))`, given in
0-based coordinates `j : Fin (2 * p)` by `(1 + exp (- x_j))⁻¹ - 73 / 100` for even `j.1` and
`10 * (x_j - x_{j-1}^2)` for odd `j.1`. -/
noncomputable def modifiedRosenbrock (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * p))) : EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 % 2 = 0 then
      1 / (1 + Real.exp (-x j)) - 73 / 100
    else
      10 * (x j - (x ⟨j.1 - 1, by omega⟩) ^ 2)

/-- Definitional expansion of `modifiedRosenbrock`. -/
theorem modifiedRosenbrock_def (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p))) :
    modifiedRosenbrock p x = WithLp.toLp 2 fun j ↦
      if j.1 % 2 = 0 then 1 / (1 + Real.exp (-x j)) - 73 / 100
      else 10 * (x j - (x ⟨j.1 - 1, by omega⟩) ^ 2) := by rfl

@[simp]
theorem modifiedRosenbrock_apply (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p)))
    (j : Fin (2 * p)) :
    modifiedRosenbrock p x j =
      if j.1 % 2 = 0 then 1 / (1 + Real.exp (-x j)) - 73 / 100
      else 10 * (x j - (x ⟨j.1 - 1, by omega⟩) ^ 2) := by rfl

/-- Standard initial guess for `modifiedRosenbrock p`, equal to `-9 / 5` (`-1.8`) on even 0-based
indices and `-1` on odd 0-based indices. -/
noncomputable def modifiedRosenbrockInit (p : ℕ) : EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then -9 / 5 else -1

/-- Definitional expansion of `modifiedRosenbrockInit`. -/
theorem modifiedRosenbrockInit_def (p : ℕ) :
    modifiedRosenbrockInit p =
      WithLp.toLp 2 fun j : Fin (2 * p) ↦ if j.1 % 2 = 0 then -9 / 5 else -1 := by rfl

@[simp]
theorem modifiedRosenbrockInit_apply (p : ℕ) (j : Fin (2 * p)) :
    modifiedRosenbrockInit p j = if j.1 % 2 = 0 then -9 / 5 else -1 := by rfl

/-- Exact closed-form root of `modifiedRosenbrock p`, equal to `log (73 / 27)` on even 0-based
indices and `(log (73 / 27)) ^ 2` on odd 0-based indices. -/
noncomputable def modifiedRosenbrockSol (p : ℕ) : EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 % 2 = 0 then Real.log (73 / 27) else (Real.log (73 / 27)) ^ 2

/-- Definitional expansion of `modifiedRosenbrockSol`. -/
theorem modifiedRosenbrockSol_def (p : ℕ) :
    modifiedRosenbrockSol p = WithLp.toLp 2 fun j : Fin (2 * p) ↦
      if j.1 % 2 = 0 then Real.log (73 / 27) else (Real.log (73 / 27)) ^ 2 := by rfl

@[simp]
theorem modifiedRosenbrockSol_apply (p : ℕ) (j : Fin (2 * p)) :
    modifiedRosenbrockSol p j =
      if j.1 % 2 = 0 then Real.log (73 / 27) else (Real.log (73 / 27)) ^ 2 := by rfl

/-- `modifiedRosenbrock p` is globally Fréchet differentiable on
`EuclideanSpace ℝ (Fin (2 * p))`. -/
theorem differentiable_modifiedRosenbrock (p : ℕ) :
    Differentiable ℝ (modifiedRosenbrock p) := by
  rw [differentiable_piLp]
  intro j
  by_cases hj : j.1 % 2 = 0
  · simp only [modifiedRosenbrock_apply, ite_eq_left hj, one_div]
    have hden : Differentiable ℝ
        (fun x : EuclideanSpace ℝ (Fin (2 * p)) ↦ 1 + Real.exp (-x j)) :=
      (differentiable_const (1 : ℝ)).add (Real.differentiable_exp.comp (differentiable_coord j).neg)
    exact (hden.fun_inv fun x ↦ by positivity).sub (differentiable_const _)
  · simp only [modifiedRosenbrock_apply, ite_eq_right hj]
    exact (differentiable_const (10 : ℝ)).mul
      ((differentiable_coord j).sub ((differentiable_coord ⟨j.1 - 1, by omega⟩).pow 2))

/-- `modifiedRosenbrockSol p` is an exact root of `modifiedRosenbrock p`. -/
theorem modifiedRosenbrock_sol_eq_zero (p : ℕ) :
    modifiedRosenbrock p (modifiedRosenbrockSol p) = 0 := by
  ext j
  simp only [modifiedRosenbrock_apply, PiLp.zero_apply]
  split_ifs with hj
  · simp only [modifiedRosenbrockSol_apply, hj, ↓reduceIte]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 73 / 27)]
    norm_num
  · have hprev : (j.1 - 1) % 2 = 0 := by omega
    simp only [modifiedRosenbrockSol_apply, hj, hprev, ↓reduceIte]
    ring

end ModifiedRosenbrock

/-! ### 5. Benchmark 2: Extended Cragg–Levy System -/

section ExtendedCraggLevy

/-- The extended Cragg–Levy nonlinear operator on `EuclideanSpace ℝ (Fin (4 * p))`, defined on
blocks of four coordinates (`j.1 % 4 = 0, 1, 2, 3`) by `(exp (x_j) - x_{j+1})^2`,
`10 * (x_j - x_{j+1})^3`, `(tan (x_j - x_{j+1}))^2`, and `x_j - 1`. -/
noncomputable def extendedCraggLevy (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (4 * p))) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦
    if h0 : j.1 % 4 = 0 then
      (Real.exp (x j) - x ⟨j.1 + 1, by omega⟩) ^ 2
    else if h1 : j.1 % 4 = 1 then
      10 * (x j - x ⟨j.1 + 1, by omega⟩) ^ 3
    else if h2 : j.1 % 4 = 2 then
      (Real.tan (x j - x ⟨j.1 + 1, by omega⟩)) ^ 2
    else
      x j - 1

/-- Definitional expansion of `extendedCraggLevy`. -/
theorem extendedCraggLevy_def (p : ℕ) (x : EuclideanSpace ℝ (Fin (4 * p))) :
    extendedCraggLevy p x = WithLp.toLp 2 fun j ↦
      if h0 : j.1 % 4 = 0 then (Real.exp (x j) - x ⟨j.1 + 1, by omega⟩) ^ 2
      else if h1 : j.1 % 4 = 1 then 10 * (x j - x ⟨j.1 + 1, by omega⟩) ^ 3
      else if h2 : j.1 % 4 = 2 then (Real.tan (x j - x ⟨j.1 + 1, by omega⟩)) ^ 2
      else x j - 1 := by rfl

@[simp]
theorem extendedCraggLevy_apply (p : ℕ) (x : EuclideanSpace ℝ (Fin (4 * p)))
    (j : Fin (4 * p)) :
    extendedCraggLevy p x j =
      if h0 : j.1 % 4 = 0 then (Real.exp (x j) - x ⟨j.1 + 1, by omega⟩) ^ 2
      else if h1 : j.1 % 4 = 1 then 10 * (x j - x ⟨j.1 + 1, by omega⟩) ^ 3
      else if h2 : j.1 % 4 = 2 then (Real.tan (x j - x ⟨j.1 + 1, by omega⟩)) ^ 2
      else x j - 1 := by rfl

/-- Initial guess for `extendedCraggLevy p`, equal to `1` when `j.1 % 4 = 0` and `2` otherwise
(clarifying the overlap in `ex_article.tex:1084`, where `x^k = 1` for `k ≡ 1 (mod 4)` and `2` for
`k ≢ 1 (mod 4)`). -/
noncomputable def extendedCraggLevyInit (p : ℕ) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 4 = 0 then 1 else 2

/-- Definitional expansion of `extendedCraggLevyInit`. -/
theorem extendedCraggLevyInit_def (p : ℕ) :
    extendedCraggLevyInit p =
      WithLp.toLp 2 fun j : Fin (4 * p) ↦ if j.1 % 4 = 0 then 1 else 2 := by rfl

@[simp]
theorem extendedCraggLevyInit_apply (p : ℕ) (j : Fin (4 * p)) :
    extendedCraggLevyInit p j = if j.1 % 4 = 0 then 1 else 2 := by rfl

/-- Exact root of `extendedCraggLevy p`, equal to `0` when `j.1 % 4 = 0` and `1` otherwise. -/
noncomputable def extendedCraggLevySol (p : ℕ) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 4 = 0 then 0 else 1

/-- Definitional expansion of `extendedCraggLevySol`. -/
theorem extendedCraggLevySol_def (p : ℕ) :
    extendedCraggLevySol p =
      WithLp.toLp 2 fun j : Fin (4 * p) ↦ if j.1 % 4 = 0 then 0 else 1 := by rfl

@[simp]
theorem extendedCraggLevySol_apply (p : ℕ) (j : Fin (4 * p)) :
    extendedCraggLevySol p j = if j.1 % 4 = 0 then 0 else 1 := by rfl

/-- `extendedCraggLevySol p` is an exact root of `extendedCraggLevy p`. -/
theorem extendedCraggLevy_sol_eq_zero (p : ℕ) :
    extendedCraggLevy p (extendedCraggLevySol p) = 0 := by
  ext j
  simp only [extendedCraggLevy_apply, PiLp.zero_apply]
  split_ifs with h0 h1 h2
  · have hnext : (j.1 + 1) % 4 ≠ 0 := by omega
    simp [h0, hnext]
  · have hnext : (j.1 + 1) % 4 ≠ 0 := by omega
    simp [h0, hnext]
  · have hnext : (j.1 + 1) % 4 ≠ 0 := by omega
    simp [h0, hnext]
  · simp [h0]

/-- `extendedCraggLevy p` is Fréchet differentiable at `extendedCraggLevySol p`. -/
theorem differentiableAt_extendedCraggLevy_sol (p : ℕ) :
    DifferentiableAt ℝ (extendedCraggLevy p) (extendedCraggLevySol p) := by
  rw [differentiableAt_piLp]
  intro j
  by_cases h0 : j.1 % 4 = 0
  · simp only [extendedCraggLevy_apply, dite_eq_left h0]
    exact (((Real.differentiable_exp.comp (differentiable_coord j)).sub
      (differentiable_coord ⟨j.1 + 1, by omega⟩)).pow 2).differentiableAt
  · by_cases h1 : j.1 % 4 = 1
    · simp only [extendedCraggLevy_apply, dite_eq_right h0, dite_eq_left h1]
      exact ((differentiable_const (10 : ℝ)).mul
        (((differentiable_coord j).sub
          (differentiable_coord ⟨j.1 + 1, by omega⟩)).pow 3)).differentiableAt
    · by_cases h2 : j.1 % 4 = 2
      · simp only [extendedCraggLevy_apply, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2,
          Real.tan_eq_sin_div_cos, div_eq_mul_inv]
        let δ : EuclideanSpace ℝ (Fin (4 * p)) → ℝ :=
          fun x ↦ x j - x ⟨j.1 + 1, by omega⟩
        have hδ_diff : DifferentiableAt ℝ δ (extendedCraggLevySol p) :=
          ((differentiable_coord j).sub
            (differentiable_coord ⟨j.1 + 1, by omega⟩)).differentiableAt
        have hnext : (j.1 + 1) % 4 ≠ 0 := by omega
        have hcos : Real.cos (δ (extendedCraggLevySol p)) ≠ 0 := by
          have hδ_val : δ (extendedCraggLevySol p) = 0 := by simp [δ, h0, hnext]
          rw [hδ_val, Real.cos_zero]
          exact one_ne_zero
        have hsin : DifferentiableAt ℝ (fun x ↦ Real.sin (δ x)) (extendedCraggLevySol p) :=
          Real.differentiable_sin.differentiableAt.comp _ hδ_diff
        have hcos_d : DifferentiableAt ℝ (fun x ↦ Real.cos (δ x)) (extendedCraggLevySol p) :=
          Real.differentiable_cos.differentiableAt.comp _ hδ_diff
        exact (hsin.mul (hcos_d.fun_inv hcos)).pow 2
      · simp only [extendedCraggLevy_apply, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
        exact ((differentiable_coord j).sub (differentiable_const 1)).differentiableAt

/-- Singularity of the extended Cragg–Levy benchmark: for `0 < p`, the Jacobian
`fderiv ℝ (extendedCraggLevy p) (extendedCraggLevySol p)` has a nontrivial kernel (witnessed by the
first standard basis vector `EuclideanSpace.single ⟨0, _⟩ 1`). -/
theorem ker_fderiv_extendedCraggLevy_sol_ne_bot {p : ℕ} (hp : 0 < p) :
    LinearMap.ker (fderiv ℝ (extendedCraggLevy p) (extendedCraggLevySol p)).toLinearMap ≠ ⊥ := by
  let x_star := extendedCraggLevySol p
  let i₀ : Fin (4 * p) := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin (4 * p)) := EuclideanSpace.single i₀ 1
  refine (Submodule.ne_bot_iff _).mpr ⟨e₀, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    ext j
    simp only [ContinuousLinearMap.coe_coe, PiLp.zero_apply]
    let γ : ℝ → EuclideanSpace ℝ (Fin (4 * p)) := fun t ↦ x_star + t • e₀
    have hγ0 : γ 0 = x_star := by simp [γ]
    have hγ_deriv : HasDerivAt γ e₀ 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x_star
    let π_j : EuclideanSpace ℝ (Fin (4 * p)) →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (4 * p) ↦ ℝ) j
    have hF_at_γ0 : HasFDerivAt (fun x ↦ extendedCraggLevy p x j)
        (π_j.comp (fderiv ℝ (extendedCraggLevy p) x_star)) (γ 0) := by
      rw [hγ0]
      exact π_j.hasFDerivAt.comp x_star (differentiableAt_extendedCraggLevy_sol p).hasFDerivAt
    have hd1 : HasDerivAt (fun t ↦ extendedCraggLevy p (γ t) j)
        ((fderiv ℝ (extendedCraggLevy p) x_star e₀) j) 0 := by
      simpa [π_j, Function.comp_def] using hF_at_γ0.comp_hasDerivAt 0 hγ_deriv
    have hγ_other : ∀ (t : ℝ) (k : Fin (4 * p)), k.1 ≠ 0 → γ t k = x_star k := by
      intro t k hk
      have hne : k ≠ i₀ := fun h ↦ hk (congr_arg Fin.val h)
      simp [γ, e₀, hne]
    by_cases hj0 : j.1 = 0
    · have hjeq : j = i₀ := Fin.ext hj0
      have hfun : (fun t ↦ extendedCraggLevy p (γ t) j) =
          fun t : ℝ ↦ (Real.exp t - 1) ^ 2 := by
        ext t
        have hmod : j.1 % 4 = 0 := by omega
        have hk1 : γ t ⟨j.1 + 1, by omega⟩ = 1 := by
          rw [hγ_other t ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero j.1)]
          simp [x_star, hj0]
        have hj_val : γ t j = t := by
          subst hjeq
          simp [γ, x_star, e₀, i₀]
        simp [extendedCraggLevy_apply, hmod, hj_val, hk1]
      have hd2 : HasDerivAt (fun t ↦ extendedCraggLevy p (γ t) j) 0 0 := by
        rw [hfun]
        have hsub : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp 0) 0 :=
          (Real.hasDerivAt_exp 0).sub_const (1 : ℝ)
        simpa using hsub.fun_pow 2
      exact hd1.unique hd2
    · have hfun : (fun t ↦ extendedCraggLevy p (γ t) j) =
          fun _ : ℝ ↦ extendedCraggLevy p x_star j := by
        ext t
        simp only [extendedCraggLevy_apply]
        split_ifs with h0 h1 h2
        · rw [hγ_other t j hj0, hγ_other t ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero j.1)]
        · rw [hγ_other t j hj0, hγ_other t ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero j.1)]
        · rw [hγ_other t j hj0, hγ_other t ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero j.1)]
        · rw [hγ_other t j hj0]
      have hd2 : HasDerivAt (fun t ↦ extendedCraggLevy p (γ t) j) 0 0 := by
        rw [hfun]
        exact hasDerivAt_const 0 (extendedCraggLevy p x_star j)
      exact hd1.unique hd2
  · intro he0
    have h1 : e₀ i₀ = 0 := by rw [he0]; rfl
    simp [e₀] at h1

end ExtendedCraggLevy

/-! ### 6. Benchmark 3: Chandrasekhar H-Equation -/

section Chandrasekhar

/-- Continuous Chandrasekhar H-equation predicate on `[0, 1]`:
$H(u) - \left(1 - \frac{c}{2} \int_0^1 \frac{u H(v)}{u + v}\,dv\right)^{-1} = 0$ for all
$u \in [0, 1]$. -/
def chandrasekharIntegralEq (c : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1,
    H u - (1 - (c / 2) * ∫ v in (0 : ℝ)..1, (u * H v) / (u + v))⁻¹ = 0

/-- Definitional expansion of `chandrasekharIntegralEq`. -/
theorem chandrasekharIntegralEq_def (c : ℝ) (H : ℝ → ℝ) :
    chandrasekharIntegralEq c H ↔
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        H u - (1 - (c / 2) * ∫ v in (0 : ℝ)..1, (u * H v) / (u + v))⁻¹ = 0 := by rfl

/-- Composite midpoint quadrature node $t_i = (i + 1/2) / m$ (0-based `i : Fin m`) on `[0, 1]`. -/
noncomputable def chandrasekharNode (m : ℕ) (i : Fin m) : ℝ :=
  ((i.1 : ℝ) + 1 / 2) / (m : ℝ)

/-- Definitional expansion of `chandrasekharNode`. -/
theorem chandrasekharNode_def (m : ℕ) (i : Fin m) :
    chandrasekharNode m i = ((i.1 : ℝ) + 1 / 2) / (m : ℝ) := by rfl

/-- Every midpoint node `chandrasekharNode m i` (`i : Fin m`, hence `0 < m`) is strictly
positive. -/
theorem chandrasekharNode_pos {m : ℕ} (i : Fin m) : 0 < chandrasekharNode m i := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  rw [chandrasekharNode_def]
  positivity

/-- Composite-midpoint discretized Chandrasekhar operator on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def discreteChandrasekhar (m : ℕ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    u i - (1 - (c / (2 * (m : ℝ))) *
      ∑ j : Fin m, (chandrasekharNode m i * u j) /
        (chandrasekharNode m i + chandrasekharNode m j))⁻¹

/-- Definitional expansion of `discreteChandrasekhar`. -/
theorem discreteChandrasekhar_def (m : ℕ) (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    discreteChandrasekhar m c u = WithLp.toLp 2 fun i ↦
      u i - (1 - (c / (2 * (m : ℝ))) *
        ∑ j : Fin m, (chandrasekharNode m i * u j) /
          (chandrasekharNode m i + chandrasekharNode m j))⁻¹ := by rfl

@[simp]
theorem discreteChandrasekhar_apply (m : ℕ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    discreteChandrasekhar m c u i =
      u i - (1 - (c / (2 * (m : ℝ))) *
        ∑ j : Fin m, (chandrasekharNode m i * u j) /
          (chandrasekharNode m i + chandrasekharNode m j))⁻¹ := by rfl

/-- Zero initial guess `x₀ = 0` for the discretized Chandrasekhar H-equation. -/
noncomputable def discreteChandrasekharInit (m : ℕ) : EuclideanSpace ℝ (Fin m) := 0

/-- Definitional expansion of `discreteChandrasekharInit`. -/
theorem discreteChandrasekharInit_def (m : ℕ) :
    discreteChandrasekharInit m = (0 : EuclideanSpace ℝ (Fin m)) := by rfl

@[simp]
theorem discreteChandrasekharInit_apply (m : ℕ) (i : Fin m) :
    discreteChandrasekharInit m i = 0 := by rfl

/-- At the zero initial guess `discreteChandrasekharInit m`, every component of
`discreteChandrasekhar m c` evaluates to `-1`. -/
theorem discreteChandrasekhar_init_apply (m : ℕ) (c : ℝ) (i : Fin m) :
    discreteChandrasekhar m c (discreteChandrasekharInit m) i = -1 := by
  simp

/-- `discreteChandrasekhar m c` is Fréchet differentiable at `discreteChandrasekharInit m`. -/
theorem differentiableAt_discreteChandrasekhar_init (m : ℕ) (c : ℝ) :
    DifferentiableAt ℝ (discreteChandrasekhar m c) (discreteChandrasekharInit m) := by
  rw [differentiableAt_piLp]
  intro i
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
    1 - (c / (2 * (m : ℝ))) *
      ∑ j : Fin m, (chandrasekharNode m i * u j) /
        (chandrasekharNode m i + chandrasekharNode m j)
  have hg_diff : Differentiable ℝ g := by
    refine (differentiable_const (1 : ℝ)).sub ((differentiable_const _).mul ?_)
    refine Differentiable.fun_sum fun j _ ↦ ?_
    simp only [mul_div_right_comm]
    exact (differentiable_const _).mul (differentiable_coord j)
  have hg_ne : g (discreteChandrasekharInit m) ≠ 0 := by
    have hg_val : g (discreteChandrasekharInit m) = 1 := by simp [g]
    rw [hg_val]
    exact one_ne_zero
  exact (differentiable_coord i).differentiableAt.sub (hg_diff.differentiableAt.fun_inv hg_ne)

end Chandrasekhar

/-! ### 7. Benchmark 4: Augmented Rosenbrock System -/

section AugmentedRosenbrock

/-- The augmented Rosenbrock nonlinear operator on `EuclideanSpace ℝ (Fin (4 * p))`, defined on
blocks of four coordinates (`j.1 % 4 = 0, 1, 2, 3`) by `100 * (x_{j+1} - x_j^2)`,
`1 - 4 * x_{j-1}`, `(5 / 4) * x_j - (1 / 4) * x_j^3`, and `x_j`. -/
noncomputable def augmentedRosenbrock (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (4 * p))) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦
    if h0 : j.1 % 4 = 0 then
      100 * (x ⟨j.1 + 1, by omega⟩ - (x j) ^ 2)
    else if h1 : j.1 % 4 = 1 then
      1 - 4 * x ⟨j.1 - 1, by omega⟩
    else if h2 : j.1 % 4 = 2 then
      (5 / 4) * x j - (1 / 4) * (x j) ^ 3
    else
      x j

/-- Definitional expansion of `augmentedRosenbrock`. -/
theorem augmentedRosenbrock_def (p : ℕ) (x : EuclideanSpace ℝ (Fin (4 * p))) :
    augmentedRosenbrock p x = WithLp.toLp 2 fun j ↦
      if h0 : j.1 % 4 = 0 then 100 * (x ⟨j.1 + 1, by omega⟩ - (x j) ^ 2)
      else if h1 : j.1 % 4 = 1 then 1 - 4 * x ⟨j.1 - 1, by omega⟩
      else if h2 : j.1 % 4 = 2 then (5 / 4) * x j - (1 / 4) * (x j) ^ 3
      else x j := by rfl

@[simp]
theorem augmentedRosenbrock_apply (p : ℕ) (x : EuclideanSpace ℝ (Fin (4 * p)))
    (j : Fin (4 * p)) :
    augmentedRosenbrock p x j =
      if h0 : j.1 % 4 = 0 then 100 * (x ⟨j.1 + 1, by omega⟩ - (x j) ^ 2)
      else if h1 : j.1 % 4 = 1 then 1 - 4 * x ⟨j.1 - 1, by omega⟩
      else if h2 : j.1 % 4 = 2 then (5 / 4) * x j - (1 / 4) * (x j) ^ 3
      else x j := by rfl

/-- Initial guess for `augmentedRosenbrock p`, equal to `-6 / 5`, `1`, `-1`, and `20` on
`j.1 % 4 = 0, 1, 2, 3`, respectively. -/
noncomputable def augmentedRosenbrockInit (p : ℕ) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 % 4 = 0 then -6 / 5
    else if j.1 % 4 = 1 then 1
    else if j.1 % 4 = 2 then -1
    else 20

/-- Definitional expansion of `augmentedRosenbrockInit`. -/
theorem augmentedRosenbrockInit_def (p : ℕ) :
    augmentedRosenbrockInit p = WithLp.toLp 2 fun j : Fin (4 * p) ↦
      if j.1 % 4 = 0 then -6 / 5
      else if j.1 % 4 = 1 then 1
      else if j.1 % 4 = 2 then -1
      else 20 := by rfl

@[simp]
theorem augmentedRosenbrockInit_apply (p : ℕ) (j : Fin (4 * p)) :
    augmentedRosenbrockInit p j =
      if j.1 % 4 = 0 then -6 / 5
      else if j.1 % 4 = 1 then 1
      else if j.1 % 4 = 2 then -1
      else 20 := by rfl

/-- Closed-form root of `augmentedRosenbrock p`, equal to `1 / 4`, `1 / 16`, `0`, and `0` on
`j.1 % 4 = 0, 1, 2, 3`, respectively. -/
noncomputable def augmentedRosenbrockSol (p : ℕ) : EuclideanSpace ℝ (Fin (4 * p)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 % 4 = 0 then 1 / 4
    else if j.1 % 4 = 1 then 1 / 16
    else 0

/-- Definitional expansion of `augmentedRosenbrockSol`. -/
theorem augmentedRosenbrockSol_def (p : ℕ) :
    augmentedRosenbrockSol p = WithLp.toLp 2 fun j : Fin (4 * p) ↦
      if j.1 % 4 = 0 then 1 / 4
      else if j.1 % 4 = 1 then 1 / 16
      else 0 := by rfl

@[simp]
theorem augmentedRosenbrockSol_apply (p : ℕ) (j : Fin (4 * p)) :
    augmentedRosenbrockSol p j =
      if j.1 % 4 = 0 then 1 / 4
      else if j.1 % 4 = 1 then 1 / 16
      else 0 := by rfl

/-- `augmentedRosenbrock p` is globally Fréchet differentiable on
`EuclideanSpace ℝ (Fin (4 * p))`. -/
theorem differentiable_augmentedRosenbrock (p : ℕ) :
    Differentiable ℝ (augmentedRosenbrock p) := by
  rw [differentiable_piLp]
  intro j
  by_cases h0 : j.1 % 4 = 0
  · simp only [augmentedRosenbrock_apply, dite_eq_left h0]
    exact (differentiable_const (100 : ℝ)).mul
      ((differentiable_coord ⟨j.1 + 1, by omega⟩).sub ((differentiable_coord j).pow 2))
  · by_cases h1 : j.1 % 4 = 1
    · simp only [augmentedRosenbrock_apply, dite_eq_right h0, dite_eq_left h1]
      exact (differentiable_const (1 : ℝ)).sub
        ((differentiable_const (4 : ℝ)).mul (differentiable_coord ⟨j.1 - 1, by omega⟩))
    · by_cases h2 : j.1 % 4 = 2
      · simp only [augmentedRosenbrock_apply, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
        exact ((differentiable_const (5 / 4 : ℝ)).mul (differentiable_coord j)).sub
          ((differentiable_const (1 / 4 : ℝ)).mul ((differentiable_coord j).pow 3))
      · simp only [augmentedRosenbrock_apply, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
        exact differentiable_coord j

/-- `augmentedRosenbrockSol p` is an exact root of `augmentedRosenbrock p`. -/
theorem augmentedRosenbrock_sol_eq_zero (p : ℕ) :
    augmentedRosenbrock p (augmentedRosenbrockSol p) = 0 := by
  ext j
  simp only [augmentedRosenbrock_apply, PiLp.zero_apply]
  split_ifs with h0 h1 h2
  · have hnext1 : (j.1 + 1) % 4 = 1 := by omega
    simp only [augmentedRosenbrockSol_apply, h0, hnext1, ↓reduceIte]
    norm_num
  · have hprev0 : (j.1 - 1) % 4 = 0 := by omega
    simp only [augmentedRosenbrockSol_apply, hprev0, ↓reduceIte]
    norm_num
  · simp only [augmentedRosenbrockSol_apply, h0, h1, ↓reduceIte]
    norm_num
  · simp [h0, h1]

end AugmentedRosenbrock

/-! ### 8. Benchmark 5: Extended Powell Badly Scaled System -/

section ExtendedPowell

/-- The extended Powell badly scaled nonlinear operator on `EuclideanSpace ℝ (Fin (2 * p))`,
defined on pairs of coordinates by `10000 * x_j * x_{j+1} - 1` for even `j.1` and
`exp (-x_{j-1}) + exp (-x_j) - 10001 / 10000` for odd `j.1`. -/
noncomputable def extendedPowell (p : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * p))) : EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun j ↦
    if h0 : j.1 % 2 = 0 then
      10000 * x j * x ⟨j.1 + 1, by omega⟩ - 1
    else
      Real.exp (-x ⟨j.1 - 1, by omega⟩) + Real.exp (-x j) - 10001 / 10000

/-- Definitional expansion of `extendedPowell`. -/
theorem extendedPowell_def (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p))) :
    extendedPowell p x = WithLp.toLp 2 fun j ↦
      if h0 : j.1 % 2 = 0 then 10000 * x j * x ⟨j.1 + 1, by omega⟩ - 1
      else Real.exp (-x ⟨j.1 - 1, by omega⟩) + Real.exp (-x j) - 10001 / 10000 := by rfl

@[simp]
theorem extendedPowell_apply (p : ℕ) (x : EuclideanSpace ℝ (Fin (2 * p)))
    (j : Fin (2 * p)) :
    extendedPowell p x j =
      if h0 : j.1 % 2 = 0 then 10000 * x j * x ⟨j.1 + 1, by omega⟩ - 1
      else Real.exp (-x ⟨j.1 - 1, by omega⟩) + Real.exp (-x j) - 10001 / 10000 := by rfl

/-- Standard initial guess for `extendedPowell p`, equal to `0` on even 0-based indices and `1` on
odd 0-based indices. -/
noncomputable def extendedPowellInit (p : ℕ) : EuclideanSpace ℝ (Fin (2 * p)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then 0 else 1

/-- Definitional expansion of `extendedPowellInit`. -/
theorem extendedPowellInit_def (p : ℕ) :
    extendedPowellInit p =
      WithLp.toLp 2 fun j : Fin (2 * p) ↦ if j.1 % 2 = 0 then 0 else 1 := by rfl

@[simp]
theorem extendedPowellInit_apply (p : ℕ) (j : Fin (2 * p)) :
    extendedPowellInit p j = if j.1 % 2 = 0 then 0 else 1 := by rfl

/-- `extendedPowell p` is globally Fréchet differentiable on `EuclideanSpace ℝ (Fin (2 * p))`. -/
theorem differentiable_extendedPowell (p : ℕ) :
    Differentiable ℝ (extendedPowell p) := by
  rw [differentiable_piLp]
  intro j
  by_cases h0 : j.1 % 2 = 0
  · simp only [extendedPowell_apply, dite_eq_left h0]
    exact (((differentiable_const (10000 : ℝ)).mul (differentiable_coord j)).mul
      (differentiable_coord ⟨j.1 + 1, by omega⟩)).sub (differentiable_const 1)
  · simp only [extendedPowell_apply, dite_eq_right h0]
    exact ((Real.differentiable_exp.comp (differentiable_coord ⟨j.1 - 1, by omega⟩).neg).add
      (Real.differentiable_exp.comp (differentiable_coord j).neg)).sub (differentiable_const _)

/-- For `0 < p`, the initial guess `extendedPowellInit p` is not a root of `extendedPowell p`. -/
theorem extendedPowell_init_ne_zero {p : ℕ} (hp : 0 < p) :
    extendedPowell p (extendedPowellInit p) ≠ 0 := by
  intro h0
  have hval : extendedPowell p (extendedPowellInit p) ⟨0, by omega⟩ = 0 := by
    rw [h0]
    rfl
  simp at hval

end ExtendedPowell

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
