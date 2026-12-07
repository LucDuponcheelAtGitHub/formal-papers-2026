
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Newey, Jared P. Whitehead,
   "Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation
   with application to parameter estimation", arXiv:2610.02686,
   https://arxiv.org/abs/2610.02686. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02686.NudgingConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lorenz '63 Example and Verification of Standing Assumptions

Formalizes Section 6 of Newey and Whitehead (`arXiv:2610.02686`),
instantiating the continuous data assimilation and parameter-estimation framework on the
three-dimensional Lorenz '63 system with $y$-only observations ($I_h(x, y, z) = (0, y, 0)$) and
unknown Rayleigh parameter $\rho$.

## Main declarations

- `lorenz63F`, `lorenz63DvF`, `lorenz63DρF`, `lorenz63DbvF`: Lorenz '63 vector field
  $F(x, y, z; \rho) = -(\sigma(y - x), x(\rho - z) - y, xy - \beta z)$, state Jacobian $D_v F$,
  parameter derivative $D_\rho F$, and mixed second derivative $D_{v\rho} F$.
- `lorenz63ObsOp`, `lorenz63UnobsOp`, `lorenz63_isOrthogonalObsProj`: orthogonal observation
  projection $I_h$ onto the $y$-coordinate and complement $J_h = I - I_h$.
- `lorenz63_isObservableParam`: verification of $J_h D_\rho F = 0$.
- `lorenz63LF`, `lorenz63_hasTechnicalBounds`: $C^1$ regularity and explicit Lipschitz /
  derivative bounds on closed balls of radii $R > 0$, $R_\rho > 0$.
- `lorenz63PJ`, `lorenz63_unobs_coercive`, `lorenz63_hasJacobianDissipation`: weighted unobserved
  metric $P_J = \mathrm{diag}(\Lambda, 0, 1)$, coercivity on $\mathrm{range}(J_h)$ for
  $\Lambda > Y^2 / (4\sigma\beta)$, and verification of `HasJacobianDissipation`.
- `lorenz63AsympGenOp`, `lorenz63_observable_identifiability`: asymptotic sensitivity generator
  $G = -I_h D_\rho F = (0, x, 0)$ and localized observable identifiability away from $x = 0$.
- `lorenz63_joint_nonvacuity`: simultaneous witness of all standing hypotheses on concrete
  Lorenz '63 parameters ($\sigma = 10$, $\beta = 8/3$, $R = R_\rho = \Lambda = 30$).
- `lorenz63_equilibrium_solution_witnesses`: non-trivial equilibrium trajectory, sensitivity,
  and state transition operator witnesses for Lorenz '63 (`IsDriveSolution`, `IsNudgedSolution`,
  `IsSensitivitySolution`, `IsStateTransitionOp`, and `HasAbsorbingBall`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.02686`, Section 6):
- Vector field, observation operators, Jacobians: `lorenz63F`, `lorenz63ObsOp`, `lorenz63UnobsOp`,
  `lorenz63DvF`, `lorenz63DρF`, `lorenz63DbvF`.
- Verification of Assumptions 2.1, 2.2, 2.4, Lemma 2.1 / Assumption 2.5:
  `lorenz63_isOrthogonalObsProj`, `lorenz63_isObservableParam`, `lorenz63_hasTechnicalBounds`,
  `lorenz63_unobs_coercive`, `lorenz63_hasJacobianDissipation`.
- Observable identifiability identity: `lorenz63AsympGenOp`, `lorenz63_observable_identifiability`.

## Formalization Notes

- In `main.tex` (Section 6, line 1322), the Lorenz '63 Jacobian display writes `-D_vF` before
  the matrix whose entries equal `+D_vF` (consistent with `J_h {D_v F} J_h` at line 1365).
  `lorenz63DvF` defines `+D_vF`, verified as the exact Fréchet derivative in
  `hasFDerivAt_lorenz63F`.
-/

public section

namespace Papers.arxiv_2610_02686

open scoped RealInnerProductSpace

section Lorenz63Operators

/-- Coordinate-wise extensionality helper on `EuclideanSpace ℝ (Fin 3)`. -/
theorem piLp_fin3_eq {u w : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) : u = w := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma sq_le_sq_of_abs_le {x b : ℝ} (hb : 0 ≤ b) (h : |x| ≤ b) :
    x ^ 2 ≤ b ^ 2 := by
  calc
    x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ b ^ 2 := sq_le_sq.2 (by rw [abs_abs, abs_of_nonneg hb]; exact h)

/-- Lorenz '63 vector field `F(x, y, z; ρ) = -(σ (y - x), x (ρ - z) - y, x y - β z)` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def lorenz63F (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(σ * (v 1 - v 0)), -(v 0 * (ρ - v 2) - v 1), -(v 0 * v 1 - β * v 2)]

@[simp]
theorem lorenz63F_apply_zero (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    lorenz63F σ β v ρ 0 = -(σ * (v 1 - v 0)) :=
  rfl

@[simp]
theorem lorenz63F_apply_one (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    lorenz63F σ β v ρ 1 = -(v 0 * (ρ - v 2) - v 1) :=
  rfl

@[simp]
theorem lorenz63F_apply_two (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    lorenz63F σ β v ρ 2 = -(v 0 * v 1 - β * v 2) :=
  rfl

/-- Observation projection `I_h (x, y, z) = (0, y, 0)` onto the second coordinate of
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def lorenz63ObsOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![0, v 1, 0]
      map_add' := fun u v ↦ piLp_fin3_eq (by simp) (by simp) (by simp)
      map_smul' := fun c v ↦ piLp_fin3_eq (by simp) (by simp) (by simp) }

@[simp]
theorem lorenz63ObsOp_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : lorenz63ObsOp v 0 = 0 :=
  rfl

@[simp]
theorem lorenz63ObsOp_apply_one (v : EuclideanSpace ℝ (Fin 3)) : lorenz63ObsOp v 1 = v 1 :=
  rfl

@[simp]
theorem lorenz63ObsOp_apply_two (v : EuclideanSpace ℝ (Fin 3)) : lorenz63ObsOp v 2 = 0 :=
  rfl

/-- Orthogonal complement projection `J_h (x, y, z) = (x, 0, z)` onto the unobserved coordinates
of `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def lorenz63UnobsOp :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0, v 2]
      map_add' := fun u v ↦ piLp_fin3_eq (by simp) (by simp) (by simp)
      map_smul' := fun c v ↦ piLp_fin3_eq (by simp) (by simp) (by simp) }

@[simp]
theorem lorenz63UnobsOp_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : lorenz63UnobsOp v 0 = v 0 :=
  rfl

@[simp]
theorem lorenz63UnobsOp_apply_one (v : EuclideanSpace ℝ (Fin 3)) : lorenz63UnobsOp v 1 = 0 :=
  rfl

@[simp]
theorem lorenz63UnobsOp_apply_two (v : EuclideanSpace ℝ (Fin 3)) : lorenz63UnobsOp v 2 = v 2 :=
  rfl

/-- Squared Euclidean norm of `lorenz63ObsOp v` equals `(v 1) ^ 2`. -/
theorem norm_sq_lorenz63ObsOp (v : EuclideanSpace ℝ (Fin 3)) :
    ‖lorenz63ObsOp v‖ ^ 2 = (v 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Squared Euclidean norm of `lorenz63UnobsOp v` equals `(v 0) ^ 2 + (v 2) ^ 2`. -/
theorem norm_sq_lorenz63UnobsOp (v : EuclideanSpace ℝ (Fin 3)) :
    ‖lorenz63UnobsOp v‖ ^ 2 = (v 0) ^ 2 + (v 2) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Orthogonal projection property for `lorenz63ObsOp` and `lorenz63UnobsOp`. -/
theorem lorenz63_isOrthogonalObsProj :
    IsOrthogonalObsProj lorenz63ObsOp lorenz63UnobsOp where
  idempotent :=
    ContinuousLinearMap.ext fun v ↦ piLp_fin3_eq (by simp) (by simp) (by simp)
  selfAdjoint :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
  comp_eq :=
    ContinuousLinearMap.ext fun v ↦ piLp_fin3_eq (by simp) (by simp) (by simp)

/-- State Jacobian `D_v F(v; ρ)` of the Lorenz '63 vector field. (Note: `main.tex` line 1322
writes `-D_vF` with a stray minus sign before this matrix, whereas line 1365 uses `+D_vF`.) -/
@[expose] noncomputable def lorenz63DvF (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δv ↦
        WithLp.toLp 2 ![σ * δv 0 - σ * δv 1,
          (-ρ + v 2) * δv 0 + δv 1 + v 0 * δv 2,
          -v 1 * δv 0 - v 0 * δv 1 + β * δv 2]
      map_add' := fun u w ↦
        piLp_fin3_eq (by simp; ring) (by simp; ring) (by simp; ring)
      map_smul' := fun c u ↦
        piLp_fin3_eq (by simp; ring) (by simp; ring) (by simp; ring) }

@[simp]
theorem lorenz63DvF_apply_zero (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) :
    lorenz63DvF σ β v ρ δv 0 = σ * δv 0 - σ * δv 1 :=
  rfl

@[simp]
theorem lorenz63DvF_apply_one (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) :
    lorenz63DvF σ β v ρ δv 1 = (-ρ + v 2) * δv 0 + δv 1 + v 0 * δv 2 :=
  rfl

@[simp]
theorem lorenz63DvF_apply_two (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) :
    lorenz63DvF σ β v ρ δv 2 = -v 1 * δv 0 - v 0 * δv 1 + β * δv 2 :=
  rfl

/-- Parameter derivative `D_ρ F(v; ρ)` mapping `δρ ↦ (0, -v 0 * δρ, 0)`. -/
@[expose] noncomputable def lorenz63DρF (v : EuclideanSpace ℝ (Fin 3)) (_ρ : ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δρ ↦ WithLp.toLp 2 ![0, -v 0 * δρ, 0]
      map_add' := fun a b ↦ piLp_fin3_eq (by simp) (by simp; ring) (by simp)
      map_smul' := fun c a ↦ piLp_fin3_eq (by simp) (by simp; ring) (by simp) }

@[simp]
theorem lorenz63DρF_apply_zero (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63DρF v ρ δρ 0 = 0 :=
  rfl

@[simp]
theorem lorenz63DρF_apply_one (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63DρF v ρ δρ 1 = -v 0 * δρ :=
  rfl

@[simp]
theorem lorenz63DρF_apply_two (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63DρF v ρ δρ 2 = 0 :=
  rfl

/-- Mixed second derivative `D_v D_ρ F(v; ρ)` mapping `δv ↦ (δρ ↦ (0, -δv 0 * δρ, 0))`. -/
@[expose] noncomputable def lorenz63DbvF (_v : EuclideanSpace ℝ (Fin 3)) (_ρ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δv ↦ lorenz63DρF δv 0
      map_add' := fun u w ↦
        ContinuousLinearMap.ext fun δρ ↦ piLp_fin3_eq (by simp) (by simp; ring) (by simp)
      map_smul' := fun c u ↦
        ContinuousLinearMap.ext fun δρ ↦ piLp_fin3_eq (by simp) (by simp; ring) (by simp) }

@[simp]
theorem lorenz63DbvF_apply_apply_zero (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) (δρ : ℝ) :
    lorenz63DbvF v ρ δv δρ 0 = 0 :=
  rfl

@[simp]
theorem lorenz63DbvF_apply_apply_one (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) (δρ : ℝ) :
    lorenz63DbvF v ρ δv δρ 1 = -δv 0 * δρ :=
  rfl

@[simp]
theorem lorenz63DbvF_apply_apply_two (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (δv : EuclideanSpace ℝ (Fin 3)) (δρ : ℝ) :
    lorenz63DbvF v ρ δv δρ 2 = 0 :=
  rfl

/-- Observable parameter condition `J_h ∘ D_ρ F(v; ρ) = 0` for the Lorenz '63 system with
`y`-only observations and unknown parameter `ρ`. -/
theorem lorenz63_isObservableParam (B_v : Set (EuclideanSpace ℝ (Fin 3))) (B : Set ℝ) :
    IsObservableParam lorenz63DρF lorenz63UnobsOp B_v B := by
  intro v _ ρ _
  exact ContinuousLinearMap.ext fun δρ ↦ piLp_fin3_eq (by simp) (by simp) (by simp)

end Lorenz63Operators

section Lorenz63Regularity

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |v i| ≤ ‖v‖ := by
  refine le_of_sq_le_sq (norm_nonneg _) ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Fréchet differentiability of `w ↦ lorenz63F σ β w ρ` with derivative `lorenz63DvF σ β v ρ`. -/
theorem hasFDerivAt_lorenz63F (σ β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    HasFDerivAt (fun w ↦ lorenz63F σ β w ρ) (lorenz63DvF σ β v ρ) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hquad : (fun h : EuclideanSpace ℝ (Fin 3) ↦
      lorenz63F σ β (v + h) ρ - lorenz63F σ β v ρ - lorenz63DvF σ β v ρ h) =O[nhds 0]
      (fun h : EuclideanSpace ℝ (Fin 3) ↦ ‖h‖ * ‖h‖) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
    refine le_of_sq_le_sq (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hr0 : (lorenz63F σ β (v + h) ρ - lorenz63F σ β v ρ - lorenz63DvF σ β v ρ h) 0 = 0 := by
      simp; ring
    have hr1 : (lorenz63F σ β (v + h) ρ - lorenz63F σ β v ρ - lorenz63DvF σ β v ρ h) 1 =
        h 0 * h 2 := by
      simp; ring
    have hr2 : (lorenz63F σ β (v + h) ρ - lorenz63F σ β v ρ - lorenz63DvF σ β v ρ h) 2 =
        -h 0 * h 1 := by
      simp; ring
    rw [hr0, hr1, hr2]
    have hh0 : (h 0) ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq_of_abs_le (norm_nonneg h) (abs_coord_le_norm h 0)
    have hh1 : (h 1) ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq_of_abs_le (norm_nonneg h) (abs_coord_le_norm h 1)
    have hh2 : (h 2) ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq_of_abs_le (norm_nonneg h) (abs_coord_le_norm h 2)
    have hp1 : (h 0 * h 2) ^ 2 ≤ (‖h‖ * ‖h‖) ^ 2 := by
      have : (h 0 * h 2) ^ 2 = (h 0) ^ 2 * (h 2) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (h 0), sq_nonneg (h 2), sq_nonneg ‖h‖]
    have hp2 : (-h 0 * h 1) ^ 2 ≤ (‖h‖ * ‖h‖) ^ 2 := by
      have : (-h 0 * h 1) ^ 2 = (h 0) ^ 2 * (h 1) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg ‖h‖]
    nlinarith [sq_nonneg (‖h‖ * ‖h‖)]
  have hlittle : (fun h : EuclideanSpace ℝ (Fin 3) ↦ ‖h‖ * ‖h‖) =o[nhds 0]
      (fun h : EuclideanSpace ℝ (Fin 3) ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨c, hc, fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hquad.trans_isLittleO hlittle

/-- Continuity of the state Jacobian `v ↦ lorenz63DvF σ β v ρ` on any set `B_v`. -/
theorem continuousOn_lorenz63DvF (σ β ρ : ℝ) (B_v : Set (EuclideanSpace ℝ (Fin 3))) :
    ContinuousOn (fun v ↦ lorenz63DvF σ β v ρ) B_v := by
  refine Continuous.continuousOn ?_
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 2 * ‖v‖ + 2 + 1
  have hM : 0 < M := by dsimp [M]; positivity [norm_nonneg v]
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun w hw ↦ ?_⟩
  have hw2 : dist w v < ε / (2 * M) := lt_of_lt_of_le hw (min_le_right _ _)
  rw [dist_eq_norm] at hw2 ⊢
  have hop : ‖lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ‖ ≤ 2 * M * ‖w - v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δv ↦ ?_
    have hM_nonneg : 0 ≤ M * ‖w - v‖ * ‖δv‖ := by positivity [norm_nonneg (w - v), norm_nonneg δv]
    have h0 : |(lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ) δv 0| ≤ M * ‖w - v‖ * ‖δv‖ := by
      simp [hM_nonneg]
    have h1 : |(lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ) δv 1| ≤ M * ‖w - v‖ * ‖δv‖ := by
      have heq : (lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ) δv 1 =
          (w 2 - v 2) * δv 0 + (w 0 - v 0) * δv 2 := by
        simp; ring
      have hc2 : |w 2 - v 2| ≤ ‖w - v‖ := abs_coord_le_norm (w - v) 2
      have hc0 : |w 0 - v 0| ≤ ‖w - v‖ := abs_coord_le_norm (w - v) 0
      have hd0 : |δv 0| ≤ ‖δv‖ := abs_coord_le_norm δv 0
      have hd2 : |δv 2| ≤ ‖δv‖ := abs_coord_le_norm δv 2
      have htri : |(w 2 - v 2) * δv 0 + (w 0 - v 0) * δv 2| ≤
          |w 2 - v 2| * |δv 0| + |w 0 - v 0| * |δv 2| := by
        simpa [abs_mul] using abs_add_le ((w 2 - v 2) * δv 0) ((w 0 - v 0) * δv 2)
      have hmul : |w 2 - v 2| * |δv 0| + |w 0 - v 0| * |δv 2| ≤ 2 * ‖w - v‖ * ‖δv‖ := by
        nlinarith [abs_nonneg (w 2 - v 2), abs_nonneg (w 0 - v 0),
          abs_nonneg (δv 0), abs_nonneg (δv 2)]
      have h2M : (2 : ℝ) ≤ M := by simp [M]; linarith [norm_nonneg v]
      have h2le : 2 * ‖w - v‖ * ‖δv‖ ≤ M * ‖w - v‖ * ‖δv‖ := by gcongr
      rw [heq]
      linarith
    have h2 : |(lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ) δv 2| ≤ M * ‖w - v‖ * ‖δv‖ := by
      have heq : (lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ) δv 2 =
          -((w 1 - v 1) * δv 0 + (w 0 - v 0) * δv 1) := by
        simp; ring
      have hc1 : |w 1 - v 1| ≤ ‖w - v‖ := abs_coord_le_norm (w - v) 1
      have hc0 : |w 0 - v 0| ≤ ‖w - v‖ := abs_coord_le_norm (w - v) 0
      have hd0 : |δv 0| ≤ ‖δv‖ := abs_coord_le_norm δv 0
      have hd1 : |δv 1| ≤ ‖δv‖ := abs_coord_le_norm δv 1
      have htri : |-((w 1 - v 1) * δv 0 + (w 0 - v 0) * δv 1)| ≤
          |w 1 - v 1| * |δv 0| + |w 0 - v 0| * |δv 1| := by
        rw [abs_neg]
        simpa [abs_mul] using abs_add_le ((w 1 - v 1) * δv 0) ((w 0 - v 0) * δv 1)
      have hmul : |w 1 - v 1| * |δv 0| + |w 0 - v 0| * |δv 1| ≤ 2 * ‖w - v‖ * ‖δv‖ := by
        nlinarith [abs_nonneg (w 1 - v 1), abs_nonneg (w 0 - v 0),
          abs_nonneg (δv 0), abs_nonneg (δv 1)]
      have h2M : (2 : ℝ) ≤ M := by simp [M]; linarith [norm_nonneg v]
      have h2le : 2 * ‖w - v‖ * ‖δv‖ ≤ M * ‖w - v‖ * ‖δv‖ := by gcongr
      rw [heq]
      linarith
    refine le_of_sq_le_sq (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hs0 := sq_le_sq_of_abs_le hM_nonneg h0
    have hs1 := sq_le_sq_of_abs_le hM_nonneg h1
    have hs2 := sq_le_sq_of_abs_le hM_nonneg h2
    nlinarith [sq_nonneg (M * ‖w - v‖ * ‖δv‖)]
  calc
    ‖lorenz63DvF σ β w ρ - lorenz63DvF σ β v ρ‖ ≤ 2 * M * ‖w - v‖ := hop
    _ < 2 * M * (ε / (2 * M)) := by gcongr
    _ = ε := by field_simp

/-- Continuity of the mixed second derivative `v ↦ lorenz63DbvF v ρ` on any set `B_v`. -/
theorem continuousOn_lorenz63DbvF (ρ : ℝ) (B_v : Set (EuclideanSpace ℝ (Fin 3))) :
    ContinuousOn (fun v ↦ lorenz63DbvF v ρ) B_v :=
  continuousOn_const

/-- Explicit state-Jacobian Lipschitz constant `L_F` on `closedBall 0 R × closedBall 0 R_ρ`. -/
@[expose] def lorenz63LF (σ β R R_ρ : ℝ) : ℝ :=
  2 * (2 * |σ| + |β| + 2 * R + R_ρ + 1)

theorem lorenz63LF_nonneg (σ β : ℝ) {R R_ρ : ℝ} (hR : 0 ≤ R) (hRρ : 0 ≤ R_ρ) :
    0 ≤ lorenz63LF σ β R R_ρ := by
  unfold lorenz63LF
  positivity [abs_nonneg σ, abs_nonneg β]

/-- Technical regularity and uniform derivative bounds for the Lorenz '63 system on closed balls
of radii `R > 0` and `R_ρ > 0`. -/
theorem lorenz63_hasTechnicalBounds (σ β : ℝ) {R R_ρ : ℝ} (hR : 0 < R) (hRρ : 0 < R_ρ) :
    HasTechnicalBounds (lorenz63F σ β) (lorenz63DvF σ β) lorenz63DρF lorenz63DbvF
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) (Metric.closedBall (0 : ℝ) R_ρ)
      (lorenz63LF σ β R R_ρ) R 1 where
  L_F_nonneg := lorenz63LF_nonneg σ β hR.le hRρ.le
  C_F_nonneg := hR.le
  L_Fb_nonneg := zero_le_one
  hasFDerivAt_state := fun v _ ρ _ ↦ hasFDerivAt_lorenz63F σ β v ρ
  continuousOn_D_vF := fun ρ _ ↦ continuousOn_lorenz63DvF σ β ρ _
  opNorm_D_vF_le := fun v hv ρ hρ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv hρ
    rw [Real.norm_eq_abs] at hρ
    have hv0 : |v 0| ≤ R := (abs_coord_le_norm v 0).trans hv
    have hv1 : |v 1| ≤ R := (abs_coord_le_norm v 1).trans hv
    have hv2 : |v 2| ≤ R := (abs_coord_le_norm v 2).trans hv
    let M : ℝ := 2 * |σ| + |β| + 2 * R + R_ρ + 1
    have hM : 0 ≤ M := by dsimp [M]; positivity [abs_nonneg σ, abs_nonneg β, hR.le, hRρ.le]
    refine ContinuousLinearMap.opNorm_le_bound _
      (lorenz63LF_nonneg σ β hR.le hRρ.le) fun δv ↦ ?_
    have hM_nonneg : 0 ≤ M * ‖δv‖ := by positivity [norm_nonneg δv]
    have hd0 : |δv 0| ≤ ‖δv‖ := abs_coord_le_norm δv 0
    have hd1 : |δv 1| ≤ ‖δv‖ := abs_coord_le_norm δv 1
    have hd2 : |δv 2| ≤ ‖δv‖ := abs_coord_le_norm δv 2
    have hc0 : |lorenz63DvF σ β v ρ δv 0| ≤ M * ‖δv‖ := by
      rw [lorenz63DvF_apply_zero]
      have htri : |σ * δv 0 - σ * δv 1| ≤ |σ| * |δv 0| + |σ| * |δv 1| := by
        simpa [abs_mul] using abs_sub (σ * δv 0) (σ * δv 1)
      have hmul : |σ| * |δv 0| + |σ| * |δv 1| ≤ 2 * |σ| * ‖δv‖ := by
        nlinarith [abs_nonneg σ]
      have h2σ : 2 * |σ| ≤ M := by simp [M]; linarith [abs_nonneg β, hR.le, hRρ.le]
      have hle : 2 * |σ| * ‖δv‖ ≤ M * ‖δv‖ := by gcongr
      linarith
    have hc1 : |lorenz63DvF σ β v ρ δv 1| ≤ M * ‖δv‖ := by
      rw [lorenz63DvF_apply_one]
      have htri : |(-ρ + v 2) * δv 0 + δv 1 + v 0 * δv 2| ≤
          (|ρ| + |v 2|) * |δv 0| + |δv 1| + |v 0| * |δv 2| := by
        have h1 := abs_add_le ((-ρ + v 2) * δv 0 + δv 1) (v 0 * δv 2)
        have h2 := abs_add_le ((-ρ + v 2) * δv 0) (δv 1)
        have h3 := abs_add_le (-ρ) (v 2)
        rw [abs_mul] at h1 h2
        rw [abs_neg] at h3
        nlinarith [abs_nonneg (δv 0)]
      have hmul : (|ρ| + |v 2|) * |δv 0| + |δv 1| + |v 0| * |δv 2| ≤
          (R_ρ + 2 * R + 1) * ‖δv‖ := by
        nlinarith [abs_nonneg ρ, abs_nonneg (v 0), abs_nonneg (v 2),
          abs_nonneg (δv 0), abs_nonneg (δv 2)]
      have hbound : R_ρ + 2 * R + 1 ≤ M := by simp [M]; linarith [abs_nonneg σ, abs_nonneg β]
      have hle : (R_ρ + 2 * R + 1) * ‖δv‖ ≤ M * ‖δv‖ := by gcongr
      linarith
    have hc2 : |lorenz63DvF σ β v ρ δv 2| ≤ M * ‖δv‖ := by
      rw [lorenz63DvF_apply_two]
      have htri : |-v 1 * δv 0 - v 0 * δv 1 + β * δv 2| ≤
          |v 1| * |δv 0| + |v 0| * |δv 1| + |β| * |δv 2| := by
        have h1 := abs_add_le (-v 1 * δv 0 - v 0 * δv 1) (β * δv 2)
        have h2 := abs_sub (-v 1 * δv 0) (v 0 * δv 1)
        rw [abs_mul] at h1
        rw [abs_mul, abs_mul, abs_neg] at h2
        linarith
      have hmul : |v 1| * |δv 0| + |v 0| * |δv 1| + |β| * |δv 2| ≤
          (2 * R + |β|) * ‖δv‖ := by
        nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg β,
          abs_nonneg (δv 0), abs_nonneg (δv 1)]
      have hbound : 2 * R + |β| ≤ M := by simp [M]; linarith [abs_nonneg σ, hRρ.le]
      have hle : (2 * R + |β|) * ‖δv‖ ≤ M * ‖δv‖ := by gcongr
      linarith
    refine le_of_sq_le_sq
      (mul_nonneg (lorenz63LF_nonneg σ β hR.le hRρ.le) (norm_nonneg _)) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hs0 := sq_le_sq_of_abs_le hM_nonneg hc0
    have hs1 := sq_le_sq_of_abs_le hM_nonneg hc1
    have hs2 := sq_le_sq_of_abs_le hM_nonneg hc2
    have hLF : lorenz63LF σ β R R_ρ = 2 * M := rfl
    rw [hLF]
    nlinarith [sq_nonneg (M * ‖δv‖)]
  lipschitz_param := fun v hv a _ b _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hv0 : |v 0| ≤ R := (abs_coord_le_norm v 0).trans hv
    refine le_of_sq_le_sq (mul_nonneg hR.le (norm_nonneg _)) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hc0 : (lorenz63F σ β v b - lorenz63F σ β v a) 0 = 0 := by simp
    have hc1 : (lorenz63F σ β v b - lorenz63F σ β v a) 1 = -v 0 * (b - a) := by simp; ring
    have hc2 : (lorenz63F σ β v b - lorenz63F σ β v a) 2 = 0 := by simp
    have hrhs : (R * ‖b - a‖) ^ 2 = R ^ 2 * (b - a) ^ 2 := by
      rw [Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hc0, hc1, hc2, hrhs]
    have hv0sq : (v 0) ^ 2 ≤ R ^ 2 := sq_le_sq_of_abs_le hR.le hv0
    nlinarith [sq_nonneg (b - a)]
  opNorm_D_bF_le := fun v hv ρ _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hv0 : |v 0| ≤ R := (abs_coord_le_norm v 0).trans hv
    refine ContinuousLinearMap.opNorm_le_bound _ hR.le fun δρ ↦ ?_
    refine le_of_sq_le_sq (mul_nonneg hR.le (norm_nonneg _)) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [lorenz63DρF_apply_zero, lorenz63DρF_apply_one, lorenz63DρF_apply_two,
      mul_pow, Real.norm_eq_abs, sq_abs]
    have hv0sq : (v 0) ^ 2 ≤ R ^ 2 := sq_le_sq_of_abs_le hR.le hv0
    nlinarith [sq_nonneg δρ]
  hasDerivAt_D_bF_comp := fun ρ _ v v' t _ hv' ↦ by
    have heq : (fun s ↦ lorenz63DρF (v s) ρ) = fun s ↦ lorenz63DbvF (v t) ρ (v s) := by
      funext s
      exact ContinuousLinearMap.ext fun δρ ↦ piLp_fin3_eq (by simp) (by simp) (by simp)
    rw [heq]
    exact (lorenz63DbvF (v t) ρ).hasFDerivAt.comp_hasDerivAt t hv'
  opNorm_D_bvF_le := fun v _ ρ _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun δv ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg δv) fun δρ ↦ ?_
    refine le_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [lorenz63DbvF_apply_apply_zero, lorenz63DbvF_apply_apply_one,
      lorenz63DbvF_apply_apply_two, mul_pow, Real.norm_eq_abs, sq_abs]
    have hd0 : (δv 0) ^ 2 ≤ ‖δv‖ ^ 2 :=
      sq_le_sq_of_abs_le (norm_nonneg δv) (abs_coord_le_norm δv 0)
    nlinarith [sq_nonneg δρ]

end Lorenz63Regularity

section Lorenz63DissipationAndIdentifiability

/-- Weighted metric operator `P_J (x, y, z) = (Λ * x, 0, z)` on the unobserved subspace
`range J_h` for the Lorenz '63 system. -/
@[expose] noncomputable def lorenz63PJ (Λ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![Λ * v 0, 0, v 2]
      map_add' := fun u w ↦ piLp_fin3_eq (by simp; ring) (by simp) (by simp)
      map_smul' := fun c u ↦ piLp_fin3_eq (by simp; ring) (by simp) (by simp) }

@[simp]
theorem lorenz63PJ_apply_zero (Λ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenz63PJ Λ v 0 = Λ * v 0 :=
  rfl

@[simp]
theorem lorenz63PJ_apply_one (Λ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenz63PJ Λ v 1 = 0 :=
  rfl

@[simp]
theorem lorenz63PJ_apply_two (Λ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    lorenz63PJ Λ v 2 = v 2 :=
  rfl

/-- Explicit inner-product identity
`⟪P_J (J_h (D_v F(v; ρ) (J_h π))), J_h π⟫ = σ * Λ * (π 0) ^ 2 - v 1 * π 0 * π 2 + β * (π 2) ^ 2`. -/
theorem inner_lorenz63PJ_unobs_DvF (σ β Λ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (π : EuclideanSpace ℝ (Fin 3)) :
    ⟪lorenz63PJ Λ (lorenz63UnobsOp (lorenz63DvF σ β v ρ (lorenz63UnobsOp π))),
      lorenz63UnobsOp π⟫ =
      σ * Λ * (π 0) ^ 2 - v 1 * π 0 * π 2 + β * (π 2) ^ 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Positivity of `γ = σ * Λ + β - Real.sqrt ((σ * Λ - β) ^ 2 + Y ^ 2)` when `σ > 0`, `β > 0`,
and `Λ > Y ^ 2 / (4 * σ * β)`. -/
theorem lorenz63_gamma_pos {σ β Y Λ : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hΛ : Y ^ 2 / (4 * σ * β) < Λ) :
    0 < σ * Λ + β - Real.sqrt ((σ * Λ - β) ^ 2 + Y ^ 2) := by
  have hΛ_pos : 0 < Λ := lt_of_le_of_lt (by positivity) hΛ
  have hsum_pos : 0 < σ * Λ + β := by positivity
  have h4 : Y ^ 2 < Λ * (4 * σ * β) := (div_lt_iff₀ (by positivity)).1 hΛ
  have hsq_lt : (σ * Λ - β) ^ 2 + Y ^ 2 < (σ * Λ + β) ^ 2 := by linarith
  have hsqrt_lt : Real.sqrt ((σ * Λ - β) ^ 2 + Y ^ 2) < σ * Λ + β :=
    (Real.sqrt_lt' hsum_pos).2 hsq_lt
  linarith

/-- Unobserved coercivity bound
`⟪P_J (J_h (D_v F(v; ρ) (J_h π))), J_h π⟫ ≥ (γ / 2) * ‖J_h π‖ ^ 2` for `σ > 0`, `β > 0`,
`|v 1| ≤ Y`, and `Λ > Y ^ 2 / (4 * σ * β)`. -/
theorem lorenz63_unobs_coercive {σ β Y Λ : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hΛ : Y ^ 2 / (4 * σ * β) < Λ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : |v 1| ≤ Y) (ρ : ℝ)
    (π : EuclideanSpace ℝ (Fin 3)) :
    let γ := σ * Λ + β - Real.sqrt ((σ * Λ - β) ^ 2 + Y ^ 2)
    (γ / 2) * ‖lorenz63UnobsOp π‖ ^ 2 ≤
      ⟪lorenz63PJ Λ (lorenz63UnobsOp (lorenz63DvF σ β v ρ (lorenz63UnobsOp π))),
        lorenz63UnobsOp π⟫ := by
  intro γ
  have hγ_pos : 0 < γ := lorenz63_gamma_pos hσ hβ hΛ
  rw [inner_lorenz63PJ_unobs_DvF, norm_sq_lorenz63UnobsOp]
  have hY : 0 ≤ Y := le_trans (abs_nonneg _) hv
  let S : ℝ := Real.sqrt ((σ * Λ - β) ^ 2 + Y ^ 2)
  have hS_sq : S ^ 2 = (σ * Λ - β) ^ 2 + Y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have habs_le_S : |σ * Λ - β| ≤ S := by
    refine le_of_sq_le_sq hS_nonneg ?_
    rw [sq_abs, hS_sq]
    linarith [sq_nonneg Y]
  have hle_S : σ * Λ - β ≤ S := le_trans (le_abs_self _) habs_le_S
  have hneg_le_S : -(σ * Λ - β) ≤ S := le_trans (neg_le_abs _) habs_le_S
  let A : ℝ := σ * Λ - γ / 2
  let B : ℝ := β - γ / 2
  have hA_eq : A = (σ * Λ - β + S) / 2 := by simp [A, γ, S]; ring
  have hB_eq : B = (-(σ * Λ - β) + S) / 2 := by simp [B, γ, S]; ring
  have hAB : A * B = (Y / 2) ^ 2 := by
    rw [hA_eq, hB_eq]
    linear_combination (1 / 4 : ℝ) * hS_sq
  have hA_nonneg : 0 ≤ A := by linarith
  have hB_nonneg : 0 ≤ B := by linarith
  have hcross : -Y * |π 0| * |π 2| ≤ -v 1 * π 0 * π 2 := by
    have h1 : v 1 * π 0 * π 2 ≤ |v 1 * π 0 * π 2| := le_abs_self _
    have h2 : |v 1 * π 0 * π 2| ≤ Y * |π 0| * |π 2| := by
      have hπ0 : 0 ≤ |π 0| := abs_nonneg _
      have hπ2 : 0 ≤ |π 2| := abs_nonneg _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hπ0) hπ2
    linarith
  have hquad : 0 ≤ A * |π 0| ^ 2 - Y * |π 0| * |π 2| + B * |π 2| ^ 2 := by
    by_cases hA0 : A = 0
    · have hY0 : Y = 0 := by
        have hsq0 : (Y / 2) ^ 2 = 0 := by rw [← hAB, hA0, zero_mul]
        nlinarith
      rw [hA0, hY0]
      nlinarith [sq_nonneg |π 2|, hγ_pos]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hid : A * (A * |π 0| ^ 2 - Y * |π 0| * |π 2| + B * |π 2| ^ 2) =
          (A * |π 0| - (Y / 2) * |π 2|) ^ 2 + (A * B - (Y / 2) ^ 2) * |π 2| ^ 2 := by
        ring
      rw [hAB, sub_self, zero_mul, add_zero] at hid
      have hprod_nonneg : 0 ≤ A * (A * |π 0| ^ 2 - Y * |π 0| * |π 2| + B * |π 2| ^ 2) := by
        rw [hid]
        exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hprod_nonneg hA_pos
  have hpi0 : |π 0| ^ 2 = (π 0) ^ 2 := sq_abs _
  have hpi2 : |π 2| ^ 2 = (π 2) ^ 2 := sq_abs _
  rw [hpi0, hpi2] at hquad
  simp only [A, B] at hquad
  linarith

/-- Verification of `HasJacobianDissipation` for the Lorenz '63 system on closed balls of radii
`R > 0`, `R_ρ > 0` whenever `σ > 0`, `β > 0`, and `Λ > R ^ 2 / (4 * σ * β)`. -/
theorem lorenz63_hasJacobianDissipation {σ β R R_ρ Λ : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R) (hRρ : 0 < R_ρ)
    (hΛ : R ^ 2 / (4 * σ * β) < Λ) :
    let L_F := lorenz63LF σ β R R_ρ
    let γ := σ * Λ + β - Real.sqrt ((σ * Λ - β) ^ 2 + R ^ 2)
    HasJacobianDissipation (lorenz63DvF σ β) lorenz63ObsOp
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) (Metric.closedBall (0 : ℝ) R_ρ)
      (L_F + 4 * L_F ^ 2 * (max 1 Λ) ^ 2 / γ + 4 * L_F ^ 2 / γ + γ / 4)
      (γ / 2) (lorenz63ObsOp + lorenz63PJ Λ) (min 1 (min 1 Λ)) (max 1 (max 1 Λ)) := by
  intro L_F γ
  have hΛ_pos : 0 < Λ := lt_of_le_of_lt (by positivity) hΛ
  have htech := lorenz63_hasTechnicalBounds σ β hR hRρ
  refine hasJacobianDissipation_of_unobserved
    (hproj := lorenz63_isOrthogonalObsProj)
    (hDvF := htech.opNorm_D_vF_le)
    (hγ := lorenz63_gamma_pos hσ hβ hΛ)
    (hlamMinJ := lt_min zero_lt_one hΛ_pos)
    (hlamJ_le := (min_le_left 1 Λ).trans (le_max_left 1 Λ))
    (hPJ_symm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring)
    (hPJ_obs := ContinuousLinearMap.ext fun v ↦ piLp_fin3_eq (by simp) (by simp) (by simp))
    (hobs_PJ := ContinuousLinearMap.ext fun v ↦ piLp_fin3_eq (by simp) (by simp) (by simp))
    (hPJ_lower := fun x ↦ by
      rw [norm_sq_lorenz63UnobsOp]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, lorenz63PJ_apply_zero,
        lorenz63PJ_apply_one, lorenz63PJ_apply_two, lorenz63UnobsOp_apply_zero,
        lorenz63UnobsOp_apply_one, lorenz63UnobsOp_apply_two, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero]
      have hmin1 : min 1 Λ ≤ 1 := min_le_left _ _
      have hminΛ : min 1 Λ ≤ Λ := min_le_right _ _
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    (hPJ_upper := fun x ↦ by
      rw [norm_sq_lorenz63UnobsOp]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, lorenz63PJ_apply_zero,
        lorenz63PJ_apply_one, lorenz63PJ_apply_two, lorenz63UnobsOp_apply_zero,
        lorenz63UnobsOp_apply_one, lorenz63UnobsOp_apply_two, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero]
      have hmax1 : (1 : ℝ) ≤ max 1 Λ := le_max_left _ _
      have hmaxΛ : Λ ≤ max 1 Λ := le_max_right _ _
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    (hPJ_norm := fun x ↦ by
      have hmax_nonneg : 0 ≤ max 1 Λ := le_trans zero_le_one (le_max_left _ _)
      refine le_of_sq_le_sq (mul_nonneg hmax_nonneg (norm_nonneg _)) ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, norm_sq_lorenz63UnobsOp]
      simp only [lorenz63PJ_apply_zero, lorenz63PJ_apply_one, lorenz63PJ_apply_two,
        lorenz63UnobsOp_apply_zero, lorenz63UnobsOp_apply_two,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h1sq : (1 : ℝ) ^ 2 ≤ (max 1 Λ) ^ 2 :=
        sq_le_sq_of_abs_le hmax_nonneg
          (by rw [abs_of_nonneg zero_le_one]; exact le_max_left _ _)
      have hΛsq : Λ ^ 2 ≤ (max 1 Λ) ^ 2 :=
        sq_le_sq_of_abs_le hmax_nonneg
          (by rw [abs_of_nonneg hΛ_pos.le]; exact le_max_right _ _)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
    (hPJ_coercive := fun v hv ρ _ x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      have hv1 : |v 1| ≤ R := (abs_coord_le_norm v 1).trans hv
      exact lorenz63_unobs_coercive hσ hβ hΛ hv1 ρ x)

/-- Asymptotic sensitivity generator `G = -I_h D_ρ F(v; ρ)` mapping `δρ ↦ (0, v 0 * δρ, 0)`. -/
@[expose] noncomputable def lorenz63AsympGenOp (v : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(lorenz63ObsOp.comp (lorenz63DρF v ρ))

@[simp]
theorem lorenz63_asympGenOp_apply_zero (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63AsympGenOp v ρ δρ 0 = 0 := by
  simp [lorenz63AsympGenOp]

@[simp]
theorem lorenz63_asympGenOp_apply_one (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63AsympGenOp v ρ δρ 1 = v 0 * δρ := by
  simp [lorenz63AsympGenOp]

@[simp]
theorem lorenz63_asympGenOp_apply_two (v : EuclideanSpace ℝ (Fin 3)) (ρ δρ : ℝ) :
    lorenz63AsympGenOp v ρ δρ 2 = 0 := by
  simp [lorenz63AsympGenOp]

/-- Exact norm identity `‖G† I_h (v - u)‖² = (v 0)² * (v 1 - u 1)²` for the Lorenz '63
asymptotic generator `G = -I_h D_ρ F(v; ρ)`. -/
theorem norm_sq_lorenz63_asympGenOp_adjoint_obs
    (v u : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    ‖(lorenz63AsympGenOp v ρ).adjoint (lorenz63ObsOp (v - u))‖ ^ 2 =
      (v 0) ^ 2 * (v 1 - u 1) ^ 2 := by
  have hadj : (lorenz63AsympGenOp v ρ).adjoint (lorenz63ObsOp (v - u)) =
      v 0 * (v 1 - u 1) := by
    have hinner : ⟪(1 : ℝ), (lorenz63AsympGenOp v ρ).adjoint (lorenz63ObsOp (v - u))⟫ =
        ⟪(lorenz63AsympGenOp v ρ) 1, lorenz63ObsOp (v - u)⟫ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    simp only [RCLike.inner_apply, conj_trivial, mul_one, PiLp.inner_apply, Fin.sum_univ_three,
      lorenz63_asympGenOp_apply_zero, lorenz63_asympGenOp_apply_one,
      lorenz63_asympGenOp_apply_two, lorenz63ObsOp_apply_zero, lorenz63ObsOp_apply_one,
      lorenz63ObsOp_apply_two, PiLp.sub_apply, mul_zero, zero_add, add_zero] at hinner
    rw [hinner, mul_comm]
  rw [hadj, Real.norm_eq_abs, sq_abs]
  ring

/-- Localized observable identifiability inequality for the Lorenz '63 system when
`(v 0)² ≥ x_min²`: `x_min² * (‖I_h (v - u)‖² - ‖I_h (v_star - u)‖²) ≤ ‖G† I_h (v - u)‖²`. -/
theorem lorenz63_observable_identifiability
    (v u v_star : EuclideanSpace ℝ (Fin 3)) (ρ x_min : ℝ)
    (hx : x_min ^ 2 ≤ (v 0) ^ 2) :
    x_min ^ 2 * (‖lorenz63ObsOp (v - u)‖ ^ 2 - ‖lorenz63ObsOp (v_star - u)‖ ^ 2) ≤
      ‖(lorenz63AsympGenOp v ρ).adjoint (lorenz63ObsOp (v - u))‖ ^ 2 := by
  rw [norm_sq_lorenz63_asympGenOp_adjoint_obs, norm_sq_lorenz63ObsOp, norm_sq_lorenz63ObsOp]
  simp only [PiLp.sub_apply]
  have h1 : x_min ^ 2 * (v 1 - u 1) ^ 2 ≤ (v 0) ^ 2 * (v 1 - u 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have h2 : 0 ≤ x_min ^ 2 * (v_star 1 - u 1) ^ 2 := by positivity
  linarith

/-- **Joint non-vacuity witness**: for canonical Lorenz '63 parameters `σ = 10`, `β = 8 / 3`,
`R = 30`, `R_ρ = 30`, and `Λ = 30`, all standing assumptions (`IsOrthogonalObsProj`,
`IsObservableParam`, `HasTechnicalBounds`, `HasJacobianDissipation` with `α > 0`, `μ₀ > 0`,
`0 < lamMin ≤ lamMax`) and localized observable identifiability hold simultaneously on a
non-degenerate interior point `(1, 2, 3)` and `ρ = 28`. -/
theorem lorenz63_joint_nonvacuity :
    ∃ (L_F C_F L_Fb μ₀ α lamMin lamMax : ℝ)
      (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < α ∧ 0 < μ₀ ∧ 0 < lamMin ∧ lamMin ≤ lamMax ∧
      IsOrthogonalObsProj lorenz63ObsOp lorenz63UnobsOp ∧
      IsObservableParam lorenz63DρF lorenz63UnobsOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30) (Metric.closedBall (0 : ℝ) 30) ∧
      HasTechnicalBounds (lorenz63F 10 (8 / 3)) (lorenz63DvF 10 (8 / 3))
        lorenz63DρF lorenz63DbvF
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30) (Metric.closedBall (0 : ℝ) 30)
        L_F C_F L_Fb ∧
      HasJacobianDissipation (lorenz63DvF 10 (8 / 3)) lorenz63ObsOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30) (Metric.closedBall (0 : ℝ) 30)
        μ₀ α P lamMin lamMax ∧
      (WithLp.toLp 2 ![1, 2, 3] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30 ∧
      (28 : ℝ) ∈ Metric.closedBall (0 : ℝ) 30 ∧
      ∀ (u v_star : EuclideanSpace ℝ (Fin 3)),
        1 ^ 2 * (‖lorenz63ObsOp (WithLp.toLp 2 ![1, 2, 3] - u)‖ ^ 2 -
          ‖lorenz63ObsOp (v_star - u)‖ ^ 2) ≤
        ‖(lorenz63AsympGenOp (WithLp.toLp 2 ![1, 2, 3]) 28).adjoint
          (lorenz63ObsOp (WithLp.toLp 2 ![1, 2, 3] - u))‖ ^ 2 := by
  have hσ : (0 : ℝ) < 10 := by norm_num
  have hβ : (0 : ℝ) < 8 / 3 := by norm_num
  have hR : (0 : ℝ) < 30 := by norm_num
  have hRρ : (0 : ℝ) < 30 := by norm_num
  have hΛ : (30 : ℝ) ^ 2 / (4 * 10 * (8 / 3)) < 30 := by norm_num
  let L_F := lorenz63LF 10 (8 / 3) 30 30
  let γ := 10 * 30 + (8 / 3 : ℝ) - Real.sqrt ((10 * 30 - (8 / 3 : ℝ)) ^ 2 + 30 ^ 2)
  have hγ : 0 < γ := lorenz63_gamma_pos hσ hβ hΛ
  have hdiss := lorenz63_hasJacobianDissipation hσ hβ hR hRρ hΛ
  refine ⟨L_F, 30, 1,
    L_F + 4 * L_F ^ 2 * (max 1 (30 : ℝ)) ^ 2 / γ + 4 * L_F ^ 2 / γ + γ / 4,
    γ / 2, min 1 (min 1 30), max 1 (max 1 30), lorenz63ObsOp + lorenz63PJ 30,
    hdiss.alpha_pos, ?_, hdiss.lamMin_pos, hdiss.lamMin_le_lamMax,
    lorenz63_isOrthogonalObsProj,
    lorenz63_isObservableParam _ _,
    lorenz63_hasTechnicalBounds 10 (8 / 3) hR hRρ,
    hdiss, ?_, ?_, fun u v_star ↦
      lorenz63_observable_identifiability _ u v_star 28 1 (by simp)⟩
  · have hLF_nonneg : 0 ≤ L_F := lorenz63LF_nonneg 10 (8 / 3) hR.le hRρ.le
    positivity
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq (by norm_num) ?_
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    norm_num

/-- **Non-zero Lorenz '63 equilibrium solution witnesses**: at the convective equilibrium
`v_eq = (4, 4, 6)` for parameters `σ = 10`, `β = 8 / 3`, `ρ = 7`, and any `μ > 0`, the constant
trajectories `u = v_eq`, `v = v_eq`, the steady-state sensitivity
`W_eq(δρ) = δρ • (4 / (μ + 12), 4 / (μ + 12), 12 / (μ + 12))`, and the matrix exponential
transition operator `Φ(t, s) = exp(-(t - s) (D_v F(v_eq; 7) + μ I_h))` witness
`IsDriveSolution`, `IsNudgedSolution`, `IsSensitivitySolution`, `IsStateTransitionOp`, and
`HasAbsorbingBall` on `closedBall 0 30` with `W_eq ≠ 0` and `v_eq ≠ 0`. -/
theorem lorenz63_equilibrium_solution_witnesses {μ₀ μ : ℝ} (hμ : 0 < μ) :
    let v_eq : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 4, 6]
    let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ v_eq
    let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ v_eq
    ∃ (W : ℝ → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))
      (Φ : ℝ → ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))),
      v_eq ≠ 0 ∧ W 0 ≠ 0 ∧
      IsDriveSolution (lorenz63F 10 (8 / 3)) 7 u ∧
      IsNudgedSolution (lorenz63F 10 (8 / 3)) lorenz63ObsOp μ u 7 (v 7) ∧
      HasAbsorbingBall u v (Metric.closedBall (0 : ℝ) 30) μ₀ 30 ∧
      IsSensitivitySolution (lorenz63DvF 10 (8 / 3)) lorenz63DρF lorenz63ObsOp μ (v 7) 7 W ∧
      IsStateTransitionOp (lorenz63DvF 10 (8 / 3)) lorenz63ObsOp μ (v 7) 7 Φ := by
  intro v_eq u v
  let w_eq : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![4 / (μ + 12), 4 / (μ + 12), 12 / (μ + 12)]
  let W_op : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun δρ ↦ δρ • w_eq
        map_add' := fun a b ↦ by simp [add_smul]
        map_smul' := fun c a ↦ by simp [smul_smul] }
  let W : ℝ → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun _ ↦ W_op
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    lorenz63DvF 10 (8 / 3) v_eq 7 + μ • lorenz63ObsOp
  let Φ : ℝ → ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun t s ↦ NormedSpace.exp (-(t - s) • A)
  have hv_mem : v_eq ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq (by norm_num) ?_
    simp [v_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hF_zero : lorenz63F 10 (8 / 3) v_eq 7 = 0 :=
    piLp_fin3_eq (by simp [v_eq]) (by simp [v_eq]; norm_num) (by simp [v_eq]; norm_num)
  have hμ12 : μ + 12 ≠ 0 := by linarith
  refine ⟨W, Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv0
    have h0 : v_eq 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (fun z ↦ z 0) hv0
    simp [v_eq] at h0
  · intro hW0
    have h0 : W 0 1 0 = 0 := by rw [hW0]; simp
    simp [W, W_op, w_eq] at h0
    have hpos : (0 : ℝ) < 4 / (μ + 12) := by positivity
    linarith
  · intro t _
    convert hasDerivAt_const t v_eq using 1
    rw [hF_zero, neg_zero]
  · intro t _
    convert hasDerivAt_const t v_eq using 1
    simp [u, v, hF_zero]
  · exact ⟨by norm_num, fun _ _ ↦ hv_mem, fun _ _ _ _ _ _ ↦ hv_mem⟩
  · intro t _
    have hsum_zero :
        (lorenz63DvF 10 (8 / 3) (v 7 t) 7).comp (W t) +
          lorenz63DρF (v 7 t) 7 + μ • lorenz63ObsOp.comp (W t) = 0 := by
      refine ContinuousLinearMap.ext fun δρ ↦ piLp_fin3_eq ?_ ?_ ?_
      · simp [W, W_op, w_eq]
      · simp [v, v_eq, W, W_op, w_eq]
        field_simp [hμ12]
        ring
      · suffices h2 : -(4 * (4 / (μ + 12))) - 4 * (4 / (μ + 12)) +
            8 / 3 * (12 / (μ + 12)) = 0 by
          simpa [v, v_eq, W, W_op, w_eq] using Or.inr h2
        field_simp [hμ12]
        ring
    convert hasDerivAt_const t W_op using 1
    rw [hsum_zero, neg_zero]
  · refine ⟨?_, ?_, ?_⟩
    · intro s t _ _
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ - s) 1 t := (hasDerivAt_id' t).sub_const s
      have hexp := (hasDerivAt_exp_smul_const' (-A) (t - s)).scomp t hlin
      convert hexp using 1
      · ext1 τ
        simp only [Function.comp_def, Φ, neg_smul, smul_neg]
      · rw [one_smul, ← ContinuousLinearMap.mul_def]
        change -(A * Φ t s) = -A * NormedSpace.exp ((t - s) • -A)
        rw [← neg_mul]
        congr 2
        simp only [Φ, neg_smul, smul_neg]
    · intro s t _ _
      have hlin : HasDerivAt (fun σ : ℝ ↦ σ - t) 1 s := (hasDerivAt_id' s).sub_const t
      have hexp := (hasDerivAt_exp_smul_const A (s - t)).scomp s hlin
      convert hexp using 1
      · ext1 σ
        simp only [Function.comp_def, Φ, ← neg_sub t σ, neg_smul]
      · rw [one_smul, ← ContinuousLinearMap.mul_def, ← neg_sub t s, neg_smul]
        change Φ t s * A = NormedSpace.exp (-((t - s) • A)) * A
        simp only [Φ, neg_smul]
    · intro s _
      simp [Φ]
      rfl

end Lorenz63DissipationAndIdentifiability

end Papers.arxiv_2610_02686
