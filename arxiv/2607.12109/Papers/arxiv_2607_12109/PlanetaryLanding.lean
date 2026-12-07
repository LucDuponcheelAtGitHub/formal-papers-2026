module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.ProblemSetup

import Papers.arxiv_2607_12109.MainResults
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 3-DoF Planetary Landing Benchmarks

Formalizes the 3-DoF planetary powered-descent optimal control problems (Cases I, Fuel, and II)
from the numerical experiments section of `arXiv:2607.12109v1` (Case IV sinusoidal disturbance
infeasibility is in `Papers.arxiv_2607_12109.DisturbedLanding`):

1. **LTI Planetary Landing Model**: state and actuation matrices `landingA` (`landingA ^ 2 = 0`,
   `exp (t • landingA) = 1 + t • landingA`), Mars gravity `landingGravity`, 45-degree glide-slope
   subspace `landingSubspace` (`landingSubspace ≠ ⊤`), terminal equality `landingRF = id`, the
   three regular OCP instances (`landingEnergyCaseI`, `landingFuel`, `landingEnergyCaseII`), and
   failure of open-interior strict Slater (`HasStrictSlater`) on all of them.
2. **Exact Two-Phase Feasible & Relative-Slater Trajectories**: explicit closed-form two-phase
   parametrization `landingTwoPhaseParam` over `[0, 22]` hitting terminal state `(0, 0)` while
   remaining in `landingSubspace` identically on `[0, 22]` and strictly inside the thrust annulus,
   certifying `IsFeasibleControl`, `HasRelativeSlater`, `(csipFeasSet x0 N).Nonempty`, and exact
   CSIP attainment, finite-sample recovery, and Tikhonov convergence for Case I (`N = 100`), Fuel
   (`N = 100`), and Case II (`N = 200`).

## Main declarations

- `Papers.arxiv_2607_12109.landingA`, `Papers.arxiv_2607_12109.landingB`,
  `Papers.arxiv_2607_12109.landingState`, `Papers.arxiv_2607_12109.landingGravity`,
  `Papers.arxiv_2607_12109.landingSubspace`, `Papers.arxiv_2607_12109.landingRF`,
  `Papers.arxiv_2607_12109.landingA_sq_eq_zero`, `Papers.arxiv_2607_12109.exp_smul_landingA`,
  `Papers.arxiv_2607_12109.landingSubspace_ne_top`,
  `Papers.arxiv_2607_12109.linearVariationOfConstants_landingA_pos`,
  `Papers.arxiv_2607_12109.linearVariationOfConstants_landingA_vel`,
  `Papers.arxiv_2607_12109.intervalIntegrable_landingForcing`.
- `Papers.arxiv_2607_12109.landingX0CaseI`, `Papers.arxiv_2607_12109.landingX0CaseII`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI`, `Papers.arxiv_2607_12109.landingFuel`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI_isRegular`,
  `Papers.arxiv_2607_12109.landingFuel_isRegular`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII_isRegular`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI_not_hasStrictSlater`,
  `Papers.arxiv_2607_12109.landingFuel_not_hasStrictSlater`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII_not_hasStrictSlater`.
- `Papers.arxiv_2607_12109.landingTwoPhaseParam`,
  `Papers.arxiv_2607_12109.stateTrajectory_landingTwoPhase_first`,
  `Papers.arxiv_2607_12109.stateTrajectory_landingTwoPhase_second`,
  `Papers.arxiv_2607_12109.stateTrajectory_landingTwoPhase_terminal`,
  `Papers.arxiv_2607_12109.stateTrajectory_landingTwoPhase_mem_subspace`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI_feasible`,
  `Papers.arxiv_2607_12109.landingFuel_feasible`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII_feasible`,
  `Papers.arxiv_2607_12109.landingEnergyCaseI_csip_recovery`,
  `Papers.arxiv_2607_12109.landingFuel_csip_recovery`,
  `Papers.arxiv_2607_12109.landingEnergyCaseII_csip_recovery`.

## Source correspondence

Anchored to `Numerics.tex` (`arXiv:2607.12109v1`):
- Section 4, Eq. (50)–Eq. (52):
  `landingA`, `landingB`, `landingGravity`, `landingSubspace`, `landingRF`, `landingX0CaseI`.
- Section 4.1, Eq. (53):
  `landingEnergyCaseI`, `landingEnergyCaseI_isRegular`, `landingEnergyCaseI_feasible`,
  `landingEnergyCaseI_csip_recovery`.
- Section 4.2, Eq. (54):
  `landingFuel`, `landingFuel_isRegular`, `landingFuel_feasible`, `landingFuel_csip_recovery`.
- Section 4.3, Eq. (55):
  `landingX0CaseII`, `landingEnergyCaseII`, `landingEnergyCaseII_isRegular`,
  `landingEnergyCaseII_feasible`, `landingEnergyCaseII_csip_recovery`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

/-! ### 1. 3-DoF Planetary Landing LTI System -/

section LandingSystem

/-- Continuous-time state matrix `A ∈ ℝ^{6 × 6}` for 3-DoF planetary landing (`r' = v`, `v' = 0`).
-/
@[expose]
def landingA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 3 = j.1 then 1 else 0

theorem landingA_def :
    landingA = Matrix.of fun i j : Fin 6 ↦ if i.1 + 3 = j.1 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem landingA_apply (i j : Fin 6) :
    landingA i j = if i.1 + 3 = j.1 then 1 else 0 := rfl

/-- Actuation matrix `B ∈ ℝ^{6 × 3}` mapping thrust `u ∈ ℝ³` to velocity derivative (`v' = u`). -/
@[expose]
def landingB : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 3 then 1 else 0

theorem landingB_def :
    landingB = Matrix.of fun (i : Fin 6) (j : Fin 3) ↦ if i.1 = j.1 + 3 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem landingB_apply (i : Fin 6) (j : Fin 3) :
    landingB i j = if i.1 = j.1 + 3 then 1 else 0 := rfl

/-- Packs position `r : Fin 3 → ℝ` and velocity `v : Fin 3 → ℝ` into `EuclideanSpace ℝ (Fin 6)`. -/
@[expose]
noncomputable def landingState (r v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 ↦ if h : i.1 < 3 then r ⟨i.1, h⟩ else v ⟨i.1 - 3, by omega⟩)

theorem landingState_def (r v : Fin 3 → ℝ) :
    landingState r v =
      WithLp.toLp 2 (fun i : Fin 6 ↦ if h : i.1 < 3 then r ⟨i.1, h⟩ else v ⟨i.1 - 3, by omega⟩) :=
  rfl

@[simp] theorem landingState_ofLp_0 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 0 = r 0 := rfl
@[simp] theorem landingState_ofLp_1 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 1 = r 1 := rfl
@[simp] theorem landingState_ofLp_2 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 2 = r 2 := rfl
@[simp] theorem landingState_ofLp_3 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 3 = v 0 := rfl
@[simp] theorem landingState_ofLp_4 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 4 = v 1 := rfl
@[simp] theorem landingState_ofLp_5 (r v : Fin 3 → ℝ) : (landingState r v).ofLp 5 = v 2 := rfl

@[simp]
theorem landingState_zero_zero : landingState 0 0 = 0 := by ext i; fin_cases i <;> simp

/-- Constant gravitational drift `-g = (0, 0, 0, 0, -3.71, 0) ∈ ℝ⁶`. -/
@[expose]
noncomputable def landingGravity : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 ↦ if i = 4 then (-3.71 : ℝ) else 0)

theorem landingGravity_def :
    landingGravity = WithLp.toLp 2 (fun i : Fin 6 ↦ if i = 4 then (-3.71 : ℝ) else 0) := rfl

@[simp]
theorem landingGravity_ofLp (i : Fin 6) :
    landingGravity.ofLp i = if i = 4 then (-3.71 : ℝ) else 0 := rfl

/-- Admissible 45-degree planar descent subspace `𝕏 = {x ∈ ℝ⁶ | x₀ = x₁}` (`r₁ = r₂`). -/
@[expose]
def landingSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) where
  carrier := { x : EuclideanSpace ℝ (Fin 6) | x 0 = x 1 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change (x + y) 0 = (x + y) 1; simp only [PiLp.add_apply]; exact congrArg₂ (· + ·) hx hy
  smul_mem' c {x} hx := by
    change (c • x) 0 = (c • x) 1; simp only [PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) hx

theorem landingSubspace_def :
    (landingSubspace : Set (EuclideanSpace ℝ (Fin 6))) = { x | x 0 = x 1 } := rfl

@[simp, grind =]
theorem mem_landingSubspace_iff {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ landingSubspace ↔ x 0 = x 1 := Iff.rfl

/-- Affine terminal constraint map `r_F = id` enforcing `(r(T), v(T)) = (0, 0)`. -/
@[expose]
noncomputable def landingRF : EuclideanSpace ℝ (Fin 6) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  AffineMap.id ℝ (EuclideanSpace ℝ (Fin 6))

theorem landingRF_def : landingRF = AffineMap.id ℝ (EuclideanSpace ℝ (Fin 6)) := rfl

@[simp, grind =]
theorem landingRF_apply (x : EuclideanSpace ℝ (Fin 6)) : landingRF x = x := rfl

/-- Nilpotency of the double-integrator state matrix: `landingA ^ 2 = 0`. -/
theorem landingA_sq_eq_zero : landingA ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [landingA_apply]; split_ifs <;> first | omega | simp

/-- Closed-form matrix exponential `exp (t • landingA) = 1 + t • landingA`. -/
theorem exp_smul_landingA (t : ℝ) :
    NormedSpace.exp (t • landingA) = 1 + t • landingA := by
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • landingA) ^ n = 0 := fun n hn ↦ by
    rw [smul_pow, ← Nat.sub_add_cancel hn, pow_add landingA (n - 2) 2,
      landingA_sq_eq_zero, mul_zero, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn; simp [hpow n (not_lt.mp (Finset.mem_range.not.mp hn))]

/-- The 45-degree glide-slope subspace `landingSubspace` is a proper subspace (`≠ ⊤`). -/
theorem landingSubspace_ne_top : landingSubspace ≠ ⊤ := by
  intro htop
  have hmem : (WithLp.toLp 2 (fun i : Fin 6 ↦ if i = 0 then (1 : ℝ) else 0)) ∈ landingSubspace := by
    rw [htop]; trivial
  rw [mem_landingSubspace_iff] at hmem; norm_num at hmem

/-- Initial position `r₀ = (400, 400, 300)` for Case I, Fuel, and Case IV. -/
@[expose]
def landingR0CaseI : Fin 3 → ℝ := ![400, 400, 300]
/-- Initial velocity `v₀ = (-10, -10, -75)` for Case I, Fuel, and Case IV. -/
@[expose]
def landingV0CaseI : Fin 3 → ℝ := ![-10, -10, -75]
/-- Initial state `x₀ = (400, 400, 300, -10, -10, -75)` for Case I, Fuel, and Case IV. -/
@[expose]
noncomputable def landingX0CaseI : EuclideanSpace ℝ (Fin 6) :=
  landingState landingR0CaseI landingV0CaseI
/-- Initial position `r₀ = (400, 400, 700)` for Case II. -/
@[expose]
def landingR0CaseII : Fin 3 → ℝ := ![400, 400, 700]
/-- Initial velocity `v₀ = (-10, -10, -105)` for Case II. -/
@[expose]
def landingV0CaseII : Fin 3 → ℝ := ![-10, -10, -105]
/-- Initial state `x₀ = (400, 400, 700, -10, -10, -105)` for Case II. -/
@[expose]
noncomputable def landingX0CaseII : EuclideanSpace ℝ (Fin 6) :=
  landingState landingR0CaseII landingV0CaseII

theorem landingR0CaseI_def : landingR0CaseI = ![400, 400, 300] := rfl
theorem landingV0CaseI_def : landingV0CaseI = ![-10, -10, -75] := rfl
theorem landingX0CaseI_def : landingX0CaseI = landingState landingR0CaseI landingV0CaseI := rfl
theorem landingR0CaseII_def : landingR0CaseII = ![400, 400, 700] := rfl
theorem landingV0CaseII_def : landingV0CaseII = ![-10, -10, -105] := rfl
theorem landingX0CaseII_def : landingX0CaseII = landingState landingR0CaseII landingV0CaseII := rfl

/-- Shared constructor for the 3-DoF planetary landing OCPs (`T = 22`, `ρ₂ = 10`). -/
@[expose]
noncomputable def landingOCP (rho1 : ℝ) (c : ℝ → ℝ) : AnnularLinearOCP 6 3 6 1 where
  T := 22
  A := landingA
  B := landingB
  v := landingGravity
  rF := landingRF
  stateSubspace := landingSubspace
  kappa := norm
  rho1 := rho1
  rho2 := 10
  C := 0
  d := fun _ ↦ 1
  c := c
  cF := 0

/-- Energy-optimal planetary landing OCP, Case I (`T = 22, ρ₁ = 2, ρ₂ = 10, c(s) = s²`). -/
@[expose]
noncomputable def landingEnergyCaseI : AnnularLinearOCP 6 3 6 1 := landingOCP 2 (· ^ 2)
/-- Fuel-optimal planetary landing OCP (`T = 22, ρ₁ = 2, ρ₂ = 10, c(s) = s`). -/
@[expose]
noncomputable def landingFuel : AnnularLinearOCP 6 3 6 1 := landingOCP 2 id
/-- Energy-optimal planetary landing OCP, Case II (`T = 22, ρ₁ = 6.3, ρ₂ = 10, c(s) = s²`). -/
@[expose]
noncomputable def landingEnergyCaseII : AnnularLinearOCP 6 3 6 1 := landingOCP 6.3 (· ^ 2)

theorem landingEnergyCaseI_def : landingEnergyCaseI = landingOCP 2 (· ^ 2) := rfl
theorem landingFuel_def : landingFuel = landingOCP 2 id := rfl
theorem landingEnergyCaseII_def : landingEnergyCaseII = landingOCP 6.3 (· ^ 2) := rfl

@[simp] theorem landingOCP_T (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).T = 22 := rfl
@[simp] theorem landingOCP_A (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).A = landingA := rfl
@[simp] theorem landingOCP_B (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).B = landingB := rfl
@[simp] theorem landingOCP_v (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).v = landingGravity := rfl
@[simp] theorem landingOCP_rF (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).rF = landingRF := rfl
@[simp] theorem landingOCP_stateSubspace (r1 : ℝ) (c : ℝ → ℝ) :
    (landingOCP r1 c).stateSubspace = landingSubspace := rfl
@[simp] theorem landingOCP_rho1 (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).rho1 = r1 := rfl
@[simp] theorem landingOCP_rho2 (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).rho2 = 10 := rfl
@[simp] theorem landingOCP_C (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).C = 0 := rfl
@[simp] theorem landingOCP_d (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).d = fun _ ↦ 1 := rfl
@[simp] theorem landingOCP_kappa (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).kappa = norm := rfl
@[simp] theorem landingOCP_c (r1 : ℝ) (c : ℝ → ℝ) : (landingOCP r1 c).c = c := rfl

@[simp] theorem landingEnergyCaseI_T : landingEnergyCaseI.T = 22 := rfl
@[simp] theorem landingEnergyCaseI_stateSubspace :
    landingEnergyCaseI.stateSubspace = landingSubspace := rfl
@[simp] theorem landingEnergyCaseI_rho1 : landingEnergyCaseI.rho1 = 2 := rfl
@[simp] theorem landingEnergyCaseI_rho2 : landingEnergyCaseI.rho2 = 10 := rfl
@[simp] theorem landingFuel_T : landingFuel.T = 22 := rfl
@[simp] theorem landingFuel_stateSubspace : landingFuel.stateSubspace = landingSubspace := rfl
@[simp] theorem landingFuel_rho1 : landingFuel.rho1 = 2 := rfl
@[simp] theorem landingFuel_rho2 : landingFuel.rho2 = 10 := rfl
@[simp] theorem landingEnergyCaseII_T : landingEnergyCaseII.T = 22 := rfl
@[simp] theorem landingEnergyCaseII_stateSubspace :
    landingEnergyCaseII.stateSubspace = landingSubspace := rfl
@[simp] theorem landingEnergyCaseII_rho1 : landingEnergyCaseII.rho1 = 6.3 := rfl
@[simp] theorem landingEnergyCaseII_rho2 : landingEnergyCaseII.rho2 = 10 := rfl

private lemma norm_sq_euclideanFin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private theorem isRegular_landingOCP {rho1 : ℝ} (h1 : 0 < rho1) (h12 : rho1 < 10)
    {c : ℝ → ℝ} (hc_conv : ConvexOn ℝ (Set.Ici 0) c) (hc_nn : ∀ s ≥ 0, 0 ≤ c s)
    (hc_pos : ∀ s > 0, 0 < c s) (hc_lip : LocallyLipschitzOn (Set.Ici 0) c) :
    (landingOCP rho1 c).IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨by norm_num, by simp, fun M ↦ ⟨M, fun _ hx ↦ hx⟩, ⟨1, ?_⟩, convexOn_univ_norm,
    norm_nonneg, fun _ ↦ norm_pos_iff.mpr, ⟨h1, h12⟩, ?_, hc_conv, hc_nn, hc_pos, hc_lip⟩
  · intro x y
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y)
  · let u0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![rho1, 0, 0]
    have hnorm_sq : ‖u0‖ ^ 2 = rho1 ^ 2 := by rw [norm_sq_euclideanFin3]; simp [u0]
    have hnorm : ‖u0‖ = rho1 := by nlinarith [norm_nonneg u0]
    refine ⟨u0, ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff]; simp [hnorm, h12.le]

private lemma locallyLipschitzOn_sq : LocallyLipschitzOn (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) := by
  intro x _
  refine ⟨⟨2 * (|x| + 1), by positivity⟩, Metric.ball x 1,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos),
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy hz
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  have h1 : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have h2 : |z| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub z x]
  have hsum : |y + z| ≤ 2 * (|x| + 1) := (abs_add_le y z).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Regularity `(4-a)`–`(4-c)` of `landingEnergyCaseI`. -/
theorem landingEnergyCaseI_isRegular : landingEnergyCaseI.IsRegular :=
  isRegular_landingOCP (by norm_num) (by norm_num) (convexOn_pow 2)
    (fun _ _ ↦ sq_nonneg _) (fun _ hs ↦ sq_pos_of_pos hs) locallyLipschitzOn_sq

/-- Regularity `(4-a)`–`(4-c)` of `landingFuel`. -/
theorem landingFuel_isRegular : landingFuel.IsRegular :=
  isRegular_landingOCP (by norm_num) (by norm_num) (convexOn_id (convex_Ici 0))
    (fun _ h ↦ h) (fun _ h ↦ h) LipschitzWith.id.locallyLipschitz.locallyLipschitzOn

/-- Regularity `(4-a)`–`(4-c)` of `landingEnergyCaseII`. -/
theorem landingEnergyCaseII_isRegular : landingEnergyCaseII.IsRegular :=
  isRegular_landingOCP (by norm_num) (by norm_num) (convexOn_pow 2)
    (fun _ _ ↦ sq_nonneg _) (fun _ hs ↦ sq_pos_of_pos hs) locallyLipschitzOn_sq

private theorem not_hasStrictSlater_of_stateSubspace_eq {P : AnnularLinearOCP 6 3 6 1}
    (hsub : P.stateSubspace = landingSubspace) (x0 : EuclideanSpace ℝ (Fin 6)) (N : ℕ) :
    ¬ P.HasStrictSlater x0 N :=
  fun h ↦ landingSubspace_ne_top (hsub ▸ P.stateSubspace_eq_top_of_hasStrictSlater h)

/-- Open-interior strict Slater fails for `landingEnergyCaseI` since `landingSubspace ≠ ⊤`. -/
theorem landingEnergyCaseI_not_hasStrictSlater (x0 : EuclideanSpace ℝ (Fin 6)) (N : ℕ) :
    ¬ landingEnergyCaseI.HasStrictSlater x0 N :=
  not_hasStrictSlater_of_stateSubspace_eq landingEnergyCaseI_stateSubspace x0 N

/-- Open-interior strict Slater fails for `landingFuel` since `landingSubspace ≠ ⊤`. -/
theorem landingFuel_not_hasStrictSlater (x0 : EuclideanSpace ℝ (Fin 6)) (N : ℕ) :
    ¬ landingFuel.HasStrictSlater x0 N :=
  not_hasStrictSlater_of_stateSubspace_eq landingFuel_stateSubspace x0 N

/-- Open-interior strict Slater fails for `landingEnergyCaseII` since `landingSubspace ≠ ⊤`. -/
theorem landingEnergyCaseII_not_hasStrictSlater (x0 : EuclideanSpace ℝ (Fin 6)) (N : ℕ) :
    ¬ landingEnergyCaseII.HasStrictSlater x0 N :=
  not_hasStrictSlater_of_stateSubspace_eq landingEnergyCaseII_stateSubspace x0 N

end LandingSystem

/-! ### 2. Exact Two-Phase Feasible & Relative-Slater Trajectories -/

section TwoPhaseFeasibility

/-- First-phase constant net acceleration `(-2 r₀ - 33 v₀) / 242` on `[0, 11)`. -/
@[expose]
noncomputable def landingTwoPhaseAccelPlus (r0 v0 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (-2 * r0 i - 33 * v0 i) / 242

/-- Second-phase constant net acceleration `(2 r₀ + 11 v₀) / 242` on `[11, 22]`. -/
@[expose]
noncomputable def landingTwoPhaseAccelMinus (r0 v0 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (2 * r0 i + 11 * v0 i) / 242

/-- First-phase constant thrust vector `g + (-2 r₀ - 33 v₀) / 242`. -/
@[expose]
noncomputable def landingTwoPhaseControlPlus (r0 v0 : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ (if i = 1 then (3.71 : ℝ) else 0) + landingTwoPhaseAccelPlus r0 v0 i)

/-- Second-phase constant thrust vector `g + (2 r₀ + 11 v₀) / 242`. -/
@[expose]
noncomputable def landingTwoPhaseControlMinus (r0 v0 : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ (if i = 1 then (3.71 : ℝ) else 0) + landingTwoPhaseAccelMinus r0 v0 i)

theorem landingTwoPhaseAccelPlus_def (r0 v0 : Fin 3 → ℝ) :
    landingTwoPhaseAccelPlus r0 v0 = fun i ↦ (-2 * r0 i - 33 * v0 i) / 242 := rfl

theorem landingTwoPhaseAccelMinus_def (r0 v0 : Fin 3 → ℝ) :
    landingTwoPhaseAccelMinus r0 v0 = fun i ↦ (2 * r0 i + 11 * v0 i) / 242 := rfl

theorem landingTwoPhaseControlPlus_def (r0 v0 : Fin 3 → ℝ) :
    landingTwoPhaseControlPlus r0 v0 =
      WithLp.toLp 2 (fun i ↦ (if i = 1 then (3.71 : ℝ) else 0) +
        landingTwoPhaseAccelPlus r0 v0 i) := rfl

theorem landingTwoPhaseControlMinus_def (r0 v0 : Fin 3 → ℝ) :
    landingTwoPhaseControlMinus r0 v0 =
      WithLp.toLp 2 (fun i ↦ (if i = 1 then (3.71 : ℝ) else 0) +
        landingTwoPhaseAccelMinus r0 v0 i) := rfl

/-- Two-phase discrete parameter `(α, β) : ParamSpace 3 (2 * M)` switching at midpoint `k = M`,
with constant slack `β_k = s_val`. -/
@[expose]
noncomputable def landingTwoPhaseParam (r0 v0 : Fin 3 → ℝ) (M : ℕ) (s_val : ℝ) :
    ParamSpace 3 (2 * M) :=
  (fun k : Fin (2 * M) ↦
    if k.1 < M then landingTwoPhaseControlPlus r0 v0 else landingTwoPhaseControlMinus r0 v0,
    fun _ ↦ s_val)

theorem landingTwoPhaseParam_def (r0 v0 : Fin 3 → ℝ) (M : ℕ) (s_val : ℝ) :
    landingTwoPhaseParam r0 v0 M s_val =
      (fun k : Fin (2 * M) ↦
        if k.1 < M then landingTwoPhaseControlPlus r0 v0 else landingTwoPhaseControlMinus r0 v0,
        fun _ ↦ s_val) := rfl

@[simp]
theorem landingTwoPhaseParam_fst (r0 v0 : Fin 3 → ℝ) (M : ℕ) (s_val : ℝ) (k : Fin (2 * M)) :
    (landingTwoPhaseParam r0 v0 M s_val).1 k =
      if k.1 < M then landingTwoPhaseControlPlus r0 v0 else landingTwoPhaseControlMinus r0 v0 :=
  rfl

@[simp]
theorem landingTwoPhaseParam_snd (r0 v0 : Fin 3 → ℝ) (M : ℕ) (s_val : ℝ) (k : Fin (2 * M)) :
    (landingTwoPhaseParam r0 v0 M s_val).2 k = s_val := rfl

private lemma intervalIntegrable_proj {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin n) :
    IntervalIntegrable (fun s ↦ f s i) volume a b :=
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegral_fun_apply {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin n) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_exp_landingA_mulVec {f : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • landingA) *ᵥ f s) volume 0 t := by
  have hlin : (fun s ↦ NormedSpace.exp ((t - s) • landingA) *ᵥ f s) =
      fun s ↦ f s + (t - s) • (landingA *ᵥ f s) := by
    funext s; rw [exp_smul_landingA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  let L := landingA.mulVecLin.toContinuousLinearMap
  have hLf : IntervalIntegrable (fun s ↦ L (f s)) volume 0 t :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hf.add (hLf.continuousOn_smul ((continuous_const (y := t)).sub continuous_id).continuousOn)

/-- Position component formula for `Matrix.linearVariationOfConstants landingA f 0 x0 t`. -/
theorem linearVariationOfConstants_landingA_pos (f : ℝ → Fin 6 → ℝ)
    (hf0 : ∀ s, f s 0 = 0 ∧ f s 1 = 0 ∧ f s 2 = 0)
    {x0 : Fin 6 → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) (j : Fin 3) :
    Matrix.linearVariationOfConstants landingA f 0 x0 t ⟨j.1, by omega⟩ =
      x0 ⟨j.1, by omega⟩ + t * x0 ⟨j.1 + 3, by omega⟩ +
        ∫ s in (0 : ℝ)..t, (t - s) * f s ⟨j.1 + 3, by omega⟩ := by
  have hsum_A (v : Fin 6 → ℝ) :
      (∑ k : Fin 6, landingA ⟨j.1, by omega⟩ k * v k) = v ⟨j.1 + 3, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j.1 + 3, by omega⟩]
    · simp
    · intro k _ hk; have hne : j.1 + 3 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [Matrix.linearVariationOfConstants_def, Pi.add_apply,
    intervalIntegral_fun_apply (intervalIntegrable_exp_landingA_mulVec hf),
    sub_zero, exp_smul_landingA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hsum_A]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [exp_smul_landingA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hsum_A]
  have hwj : f s ⟨j.1, by omega⟩ = 0 := by fin_cases j <;> simp [hf0 s]
  rw [hwj, zero_add]

/-- Velocity component formula for `Matrix.linearVariationOfConstants landingA f 0 x0 t`. -/
theorem linearVariationOfConstants_landingA_vel (f : ℝ → Fin 6 → ℝ)
    {x0 : Fin 6 → ℝ} {t : ℝ} (hf : IntervalIntegrable f volume 0 t) (j : Fin 3) :
    Matrix.linearVariationOfConstants landingA f 0 x0 t ⟨j.1 + 3, by omega⟩ =
      x0 ⟨j.1 + 3, by omega⟩ + ∫ s in (0 : ℝ)..t, f s ⟨j.1 + 3, by omega⟩ := by
  have hsum_A (v : Fin 6 → ℝ) :
      (∑ k : Fin 6, landingA ⟨j.1 + 3, by omega⟩ k * v k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ (j.1 + 3 + 3 = k.1) := by omega
      simp [hk]
  rw [Matrix.linearVariationOfConstants_def, Pi.add_apply,
    intervalIntegral_fun_apply (intervalIntegrable_exp_landingA_mulVec hf),
    sub_zero, exp_smul_landingA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hsum_A, mul_zero,
    add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [exp_smul_landingA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hsum_A, mul_zero,
    add_zero]

private lemma timeGridStep_twoPhase {M : ℕ} (hM : 0 < M) :
    Dynamics.timeGridStep 0 22 (2 * M) = 11 / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Dynamics.timeGridStep_apply, sub_zero]; push_cast; field_simp [hM0]; ring

private lemma mem_Ico_grid_of_floor {M : ℕ} (hM : 0 < M) {t : ℝ} (ht0 : 0 ≤ t) (ht22 : t < 22) :
    let k := ⌊(t - 0) / Dynamics.timeGridStep 0 22 (2 * M)⌋₊
    k < 2 * M ∧ t ∈ Ico (Dynamics.timeGridNode 0 22 (2 * M) k)
      (Dynamics.timeGridNode 0 22 (2 * M) (k + 1)) := by
  have h2M : 0 < 2 * M := by omega
  have hh := Dynamics.timeGridStep_pos (a := 0) (b := 22) (N := 2 * M) (by norm_num) h2M
  have hnn : 0 ≤ (t - 0) / Dynamics.timeGridStep 0 22 (2 * M) :=
    div_nonneg (sub_nonneg.mpr ht0) hh.le
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.floor_lt hnn, div_lt_iff₀ hh, Dynamics.nat_mul_timeGridStep 0 22 h2M.ne']; linarith
  · rw [Dynamics.timeGridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hh]
    exact Nat.floor_le hnn
  · rw [Dynamics.timeGridNode_apply, ← sub_lt_iff_lt_add', ← div_lt_iff₀ hh,
      Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _

/-- On `[0, 11)`, the two-phase control equals `landingTwoPhaseControlPlus r0 v0`. -/
theorem paramControlFun_landingTwoPhaseParam_lt (r0 v0 : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M)
    (s_val : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 11) :
    paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1 t =
      landingTwoPhaseControlPlus r0 v0 := by
  have h2M : 0 < 2 * M := by omega
  have hh := Dynamics.timeGridStep_pos (a := 0) (b := 22) (N := 2 * M) (by norm_num) h2M
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let k := ⌊(t - 0) / Dynamics.timeGridStep 0 22 (2 * M)⌋₊
  obtain ⟨hk_lt, ht_ico⟩ := mem_Ico_grid_of_floor hM ht.1 (by linarith [ht.2])
  have hk_lt_M : k < M := by
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1) hh.le), div_lt_iff₀ hh,
      timeGridStep_twoPhase hM, sub_zero]
    calc t < 11 := ht.2
      _ = (M : ℝ) * (11 / (M : ℝ)) := by field_simp [hM0]
  rw [paramControlFun_eq_of_mem_Ico (by norm_num) h2M hk_lt _ ht_ico]
  simp only [landingTwoPhaseParam_fst]
  split_ifs with h
  · rfl
  · exact False.elim (h hk_lt_M)

/-- On `[11, 22]`, the two-phase control equals `landingTwoPhaseControlMinus r0 v0`. -/
theorem paramControlFun_landingTwoPhaseParam_ge (r0 v0 : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M)
    (s_val : ℝ) {t : ℝ} (ht : t ∈ Icc (11 : ℝ) 22) :
    paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1 t =
      landingTwoPhaseControlMinus r0 v0 := by
  have h2M : 0 < 2 * M := by omega
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rw [paramControlFun_eq_right (by norm_num) h2M]
    simp [show ¬ (2 * M - 1 < M) by omega]
  · have hh := Dynamics.timeGridStep_pos (a := 0) (b := 22) (N := 2 * M) (by norm_num) h2M
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    let k := ⌊(t - 0) / Dynamics.timeGridStep 0 22 (2 * M)⌋₊
    obtain ⟨hk_lt, ht_ico⟩ := mem_Ico_grid_of_floor hM (by linarith [ht.1]) ht_lt
    have hk_ge_M : M ≤ k := by
      rw [Nat.le_floor_iff (div_nonneg (by linarith [ht.1]) hh.le), le_div_iff₀ hh,
        timeGridStep_twoPhase hM, sub_zero]
      calc (M : ℝ) * (11 / (M : ℝ)) = 11 := by field_simp [hM0]
        _ ≤ t := ht.1
    rw [paramControlFun_eq_of_mem_Ico (by norm_num) h2M hk_lt _ ht_ico]
    simp only [landingTwoPhaseParam_fst]
    split_ifs with h
    · exact False.elim ((not_lt.mpr hk_ge_M) h)
    · rfl

private lemma landingForcing_zero_pos (u : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    (landingB *ᵥ (u s).ofLp + landingGravity.ofLp) 0 = 0 ∧
    (landingB *ᵥ (u s).ofLp + landingGravity.ofLp) 1 = 0 ∧
    (landingB *ᵥ (u s).ofLp + landingGravity.ofLp) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct]

private lemma landingB_mulVec_vel (u : Fin 3 → ℝ) (j : Fin 3) :
    (landingB *ᵥ u) ⟨j.1 + 3, by omega⟩ = u j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; have hne : j.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [landingB_apply, hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma landingForcing_vel_plus (r0 v0 : Fin 3 → ℝ) (j : Fin 3) :
    (landingB *ᵥ (landingTwoPhaseControlPlus r0 v0).ofLp + landingGravity.ofLp)
      ⟨j.1 + 3, by omega⟩ = landingTwoPhaseAccelPlus r0 v0 j := by
  rw [Pi.add_apply, landingB_mulVec_vel]
  fin_cases j <;> simp [landingTwoPhaseControlPlus]

private lemma landingForcing_vel_minus (r0 v0 : Fin 3 → ℝ) (j : Fin 3) :
    (landingB *ᵥ (landingTwoPhaseControlMinus r0 v0).ofLp + landingGravity.ofLp)
      ⟨j.1 + 3, by omega⟩ = landingTwoPhaseAccelMinus r0 v0 j := by
  rw [Pi.add_apply, landingB_mulVec_vel]
  fin_cases j <;> simp [landingTwoPhaseControlMinus]

/-- Interval integrability of the piecewise-constant landing forcing `B u(s) - g` on `[a, b]`. -/
theorem intervalIntegrable_landingForcing {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin 3)) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ landingB *ᵥ (paramControlFun T N α s).ofLp + landingGravity.ofLp)
      volume a b := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 6 → ℝ) :=
    landingB.mulVecLin.toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have h0T : IntervalIntegrable
      (fun s ↦ landingB *ᵥ (paramControlFun T N α s).ofLp + landingGravity.ofLp) volume 0 T :=
    ((isPiecewiseContinuousOn_paramControlFun hT hN α).comp_continuousOn
      (mapsTo_univ _ _) isClosed_univ (L.continuous.add continuous_const).continuousOn
    ).intervalIntegrable hT.le
  exact h0T.mono_set (uIcc_subset_uIcc (by simpa [uIcc_of_le hT.le] using ha)
    (by simpa [uIcc_of_le hT.le] using hb))

private lemma integral_sub_id_const (t a b c : ℝ) :
    ∫ s in a..b, (t - s) * c = c * (t * (b - a) - (b ^ 2 - a ^ 2) / 2) := by
  have h1 : (fun s : ℝ ↦ (t - s) * c) = fun s ↦ t * c - c * s := by funext s; ring
  have h2 : IntervalIntegrable (fun s : ℝ ↦ c * s) volume a b :=
    (continuous_id.intervalIntegrable a b).const_mul c
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

private lemma landingState_ext_eq {f : Fin 6 → ℝ} {r v : Fin 3 → ℝ}
    (hr : ∀ j : Fin 3, f ⟨j.1, by omega⟩ = r j)
    (hv : ∀ j : Fin 3, f ⟨j.1 + 3, by omega⟩ = v j) :
    WithLp.toLp 2 f = landingState r v := by
  apply (WithLp.equiv 2 (Fin 6 → ℝ)).injective
  ext i; fin_cases i <;> [exact hr 0; exact hr 1; exact hr 2; exact hv 0; exact hv 1; exact hv 2]

/-- Closed-form trajectory on `[0, 11]` for the two-phase control. -/
theorem stateTrajectory_landingTwoPhase_first {P : AnnularLinearOCP 6 3 6 1}
    (hA : P.A = landingA) (hB : P.B = landingB) (hv : P.v = landingGravity)
    (r0 v0 : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (s_val : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 11) :
    P.stateTrajectory (landingState r0 v0)
        (paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1) t =
      landingState
        (fun i ↦ r0 i + t * v0 i + (t ^ 2 / 2) * landingTwoPhaseAccelPlus r0 v0 i)
        (fun i ↦ v0 i + t * landingTwoPhaseAccelPlus r0 v0 i) := by
  let u := paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1
  let f : ℝ → Fin 6 → ℝ := fun s ↦ landingB *ᵥ (u s).ofLp + landingGravity.ofLp
  have hf := intervalIntegrable_landingForcing (T := 22) (by norm_num) (by omega)
    (landingTwoPhaseParam r0 v0 M s_val).1 ⟨le_rfl, by norm_num⟩ ⟨ht.1, by linarith [ht.2]⟩
  have heq : ∀ s ∈ uIoo (0 : ℝ) t, ∀ j : Fin 3,
      f s ⟨j.1 + 3, by omega⟩ = landingTwoPhaseAccelPlus r0 v0 j := fun s hs j ↦ by
    rw [uIoo_of_le ht.1] at hs
    have hu_eq :=
      paramControlFun_landingTwoPhaseParam_lt r0 v0 hM s_val ⟨hs.1.le, hs.2.trans_le ht.2⟩
    simp only [f, u, hu_eq, landingForcing_vel_plus]
  rw [AnnularLinearOCP.stateTrajectory_def, hA, hB, hv]
  refine landingState_ext_eq (fun j ↦ ?_) (fun j ↦ ?_)
  · have hpos : ∫ s in (0 : ℝ)..t, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
        (t ^ 2 / 2) * landingTwoPhaseAccelPlus r0 v0 j := by
      have hc : ∫ s in (0 : ℝ)..t, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
          ∫ s in (0 : ℝ)..t, (t - s) * landingTwoPhaseAccelPlus r0 v0 j :=
        intervalIntegral.integral_congr_uIoo fun s hs ↦ by rw [heq s hs j]
      rw [hc, integral_sub_id_const]; ring
    rw [linearVariationOfConstants_landingA_pos f (landingForcing_zero_pos u)
      (x0 := (landingState r0 v0).ofLp) hf j, hpos]
    fin_cases j <;> simp
  · have hvel : ∫ s in (0 : ℝ)..t, f s ⟨j.1 + 3, by omega⟩ =
        t * landingTwoPhaseAccelPlus r0 v0 j := by
      rw [intervalIntegral.integral_congr_uIoo fun s hs ↦ heq s hs j,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [linearVariationOfConstants_landingA_vel f (x0 := (landingState r0 v0).ofLp) hf j, hvel]
    fin_cases j <;> simp

/-- Closed-form trajectory on `[11, 22]` for the two-phase control. -/
theorem stateTrajectory_landingTwoPhase_second {P : AnnularLinearOCP 6 3 6 1}
    (hA : P.A = landingA) (hB : P.B = landingB) (hv : P.v = landingGravity)
    (r0 v0 : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (s_val : ℝ) {t : ℝ} (ht : t ∈ Icc (11 : ℝ) 22) :
    P.stateTrajectory (landingState r0 v0)
        (paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1) t =
      landingState
        (fun i ↦ ((22 - t) ^ 2 / 484) * (2 * r0 i + 11 * v0 i))
        (fun i ↦ ((22 - t) / 242) * (-2 * r0 i - 11 * v0 i)) := by
  let u := paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1
  let f : ℝ → Fin 6 → ℝ := fun s ↦ landingB *ᵥ (u s).ofLp + landingGravity.ofLp
  have ht_mem : t ∈ Icc (0 : ℝ) 22 := ⟨by linarith [ht.1], ht.2⟩
  have hf0t := intervalIntegrable_landingForcing (T := 22) (by norm_num) (by omega)
    (landingTwoPhaseParam r0 v0 M s_val).1 ⟨le_rfl, by norm_num⟩ ht_mem
  have hf011 := intervalIntegrable_landingForcing (T := 22) (a := 0) (b := 11) (by norm_num)
    (by omega) (landingTwoPhaseParam r0 v0 M s_val).1
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hf11t := intervalIntegrable_landingForcing (T := 22) (a := 11) (b := t) (by norm_num)
    (by omega) (landingTwoPhaseParam r0 v0 M s_val).1 ⟨by norm_num, by norm_num⟩ ht_mem
  have hlt_eq : ∀ s ∈ uIoo (0 : ℝ) 11, ∀ j : Fin 3,
      f s ⟨j.1 + 3, by omega⟩ = landingTwoPhaseAccelPlus r0 v0 j := fun s hs j ↦ by
    rw [uIoo_of_le (by norm_num)] at hs
    have hu_eq := paramControlFun_landingTwoPhaseParam_lt r0 v0 hM s_val ⟨hs.1.le, hs.2⟩
    simp only [f, u, hu_eq, landingForcing_vel_plus]
  have hge_eq : ∀ s ∈ uIoo (11 : ℝ) t, ∀ j : Fin 3,
      f s ⟨j.1 + 3, by omega⟩ = landingTwoPhaseAccelMinus r0 v0 j := fun s hs j ↦ by
    rw [uIoo_of_le ht.1] at hs
    have hu_eq :=
      paramControlFun_landingTwoPhaseParam_ge r0 v0 hM s_val ⟨hs.1.le, hs.2.le.trans ht.2⟩
    simp only [f, u, hu_eq, landingForcing_vel_minus]
  rw [AnnularLinearOCP.stateTrajectory_def, hA, hB, hv]
  refine landingState_ext_eq (fun j ↦ ?_) (fun j ↦ ?_)
  · have h011 : IntervalIntegrable (fun s ↦ (t - s) * f s ⟨j.1 + 3, by omega⟩) volume 0 11 :=
      (intervalIntegrable_proj hf011 ⟨j.1 + 3, by omega⟩).continuousOn_smul
        ((continuous_const (y := t)).sub continuous_id).continuousOn
    have h11t : IntervalIntegrable (fun s ↦ (t - s) * f s ⟨j.1 + 3, by omega⟩) volume 11 t :=
      (intervalIntegrable_proj hf11t ⟨j.1 + 3, by omega⟩).continuousOn_smul
        ((continuous_const (y := t)).sub continuous_id).continuousOn
    have h1 : ∫ s in (0 : ℝ)..11, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
        (11 * t - 121 / 2) * landingTwoPhaseAccelPlus r0 v0 j := by
      have hc : ∫ s in (0 : ℝ)..11, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
          ∫ s in (0 : ℝ)..11, (t - s) * landingTwoPhaseAccelPlus r0 v0 j :=
        intervalIntegral.integral_congr_uIoo fun s hs ↦ by rw [hlt_eq s hs j]
      rw [hc, integral_sub_id_const]; ring
    have h2 : ∫ s in (11 : ℝ)..t, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
        ((t - 11) ^ 2 / 2) * landingTwoPhaseAccelMinus r0 v0 j := by
      have hc : ∫ s in (11 : ℝ)..t, (t - s) * f s ⟨j.1 + 3, by omega⟩ =
          ∫ s in (11 : ℝ)..t, (t - s) * landingTwoPhaseAccelMinus r0 v0 j :=
        intervalIntegral.integral_congr_uIoo fun s hs ↦ by rw [hge_eq s hs j]
      rw [hc, integral_sub_id_const]; ring
    rw [linearVariationOfConstants_landingA_pos f (landingForcing_zero_pos u)
      (x0 := (landingState r0 v0).ofLp) hf0t j,
      ← intervalIntegral.integral_add_adjacent_intervals h011 h11t, h1, h2]
    fin_cases j <;> simp [landingTwoPhaseAccelPlus, landingTwoPhaseAccelMinus] <;> ring
  · have h1 : ∫ s in (0 : ℝ)..11, f s ⟨j.1 + 3, by omega⟩ =
        11 * landingTwoPhaseAccelPlus r0 v0 j := by
      rw [intervalIntegral.integral_congr_uIoo fun s hs ↦ hlt_eq s hs j,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ∫ s in (11 : ℝ)..t, f s ⟨j.1 + 3, by omega⟩ =
        (t - 11) * landingTwoPhaseAccelMinus r0 v0 j := by
      rw [intervalIntegral.integral_congr_uIoo fun s hs ↦ hge_eq s hs j,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [linearVariationOfConstants_landingA_vel f (x0 := (landingState r0 v0).ofLp) hf0t j,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_proj hf011 _) (intervalIntegrable_proj hf11t _), h1, h2]
    fin_cases j <;> simp [landingTwoPhaseAccelPlus, landingTwoPhaseAccelMinus] <;> ring

/-- Terminal state `(r(22), v(22)) = 0` for the two-phase control. -/
theorem stateTrajectory_landingTwoPhase_terminal {P : AnnularLinearOCP 6 3 6 1}
    (hA : P.A = landingA) (hB : P.B = landingB) (hv : P.v = landingGravity)
    (r0 v0 : Fin 3 → ℝ) {M : ℕ} (hM : 0 < M) (s_val : ℝ) :
    P.stateTrajectory (landingState r0 v0)
        (paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1) 22 = 0 := by
  rw [stateTrajectory_landingTwoPhase_second hA hB hv r0 v0 hM s_val ⟨by norm_num, le_rfl⟩]
  ext i; fin_cases i <;> simp

/-- Glide-slope invariance: when `r₀ 0 = r₀ 1` and `v₀ 0 = v₀ 1`, the entire two-phase trajectory
over `[0, 22]` stays in `landingSubspace`. -/
theorem stateTrajectory_landingTwoPhase_mem_subspace {P : AnnularLinearOCP 6 3 6 1}
    (hA : P.A = landingA) (hB : P.B = landingB) (hv : P.v = landingGravity)
    {r0 v0 : Fin 3 → ℝ} (hr0 : r0 0 = r0 1) (hv0 : v0 0 = v0 1) {M : ℕ} (hM : 0 < M)
    (s_val : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 22) :
    P.stateTrajectory (landingState r0 v0)
        (paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1) t ∈
      landingSubspace := by
  rw [mem_landingSubspace_iff]
  rcases le_or_gt t 11 with ht11 | ht11
  · rw [stateTrajectory_landingTwoPhase_first hA hB hv r0 v0 hM s_val ⟨ht.1, ht11⟩]
    simp [landingTwoPhaseAccelPlus, hr0, hv0]
  · rw [stateTrajectory_landingTwoPhase_second hA hB hv r0 v0 hM s_val ⟨ht11.le, ht.2⟩]
    simp [hr0, hv0]

private lemma norm_gt_and_lt_of_coords {u : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hb : 0 ≤ b)
    (hlo : a ^ 2 < (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2)
    (hhi : (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 < b ^ 2) :
    a < ‖u‖ ∧ ‖u‖ < b := by
  rw [← norm_sq_euclideanFin3] at hlo hhi
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (norm_nonneg u) hle 2]
  · by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hb hle 2]

/-- Strict thrust annulus bounds `2 < ‖u_+‖ < 9` for Case I / Fuel. -/
theorem norm_landingTwoPhaseControlPlus_caseI :
    2 < ‖landingTwoPhaseControlPlus landingR0CaseI landingV0CaseI‖ ∧
      ‖landingTwoPhaseControlPlus landingR0CaseI landingV0CaseI‖ < 9 := by
  refine norm_gt_and_lt_of_coords (by norm_num) ?_ ?_ <;>
    · simp [landingTwoPhaseControlPlus, landingTwoPhaseAccelPlus, landingR0CaseI, landingV0CaseI]
      norm_num

/-- Strict thrust annulus bounds `2 < ‖u_-‖ < 9` for Case I / Fuel. -/
theorem norm_landingTwoPhaseControlMinus_caseI :
    2 < ‖landingTwoPhaseControlMinus landingR0CaseI landingV0CaseI‖ ∧
      ‖landingTwoPhaseControlMinus landingR0CaseI landingV0CaseI‖ < 9 := by
  refine norm_gt_and_lt_of_coords (by norm_num) ?_ ?_ <;>
    · simp [landingTwoPhaseControlMinus, landingTwoPhaseAccelMinus, landingR0CaseI, landingV0CaseI]
      norm_num

/-- Strict thrust annulus bounds `6.3 < ‖u_+‖ < 9.5` for Case II. -/
theorem norm_landingTwoPhaseControlPlus_caseII :
    6.3 < ‖landingTwoPhaseControlPlus landingR0CaseII landingV0CaseII‖ ∧
      ‖landingTwoPhaseControlPlus landingR0CaseII landingV0CaseII‖ < 9.5 := by
  refine norm_gt_and_lt_of_coords (by norm_num) ?_ ?_ <;>
    · simp [landingTwoPhaseControlPlus, landingTwoPhaseAccelPlus, landingR0CaseII, landingV0CaseII]
      norm_num

/-- Strict thrust annulus bounds `6.3 < ‖u_-‖ < 9.5` for Case II. -/
theorem norm_landingTwoPhaseControlMinus_caseII :
    6.3 < ‖landingTwoPhaseControlMinus landingR0CaseII landingV0CaseII‖ ∧
      ‖landingTwoPhaseControlMinus landingR0CaseII landingV0CaseII‖ < 9.5 := by
  refine norm_gt_and_lt_of_coords (by norm_num) ?_ ?_ <;>
    · simp [landingTwoPhaseControlMinus, landingTwoPhaseAccelMinus, landingR0CaseII,
        landingV0CaseII]; norm_num

private theorem landingTwoPhase_feasible_bundle (rho1 : ℝ) (c : ℝ → ℝ)
    {r0 v0 : Fin 3 → ℝ} (hr0 : r0 0 = r0 1) (hv0 : v0 0 = v0 1)
    {M : ℕ} (hM : 0 < M) {s_val : ℝ} (hs_lo : rho1 < s_val) (hs_hi : s_val < 10)
    (hplus : rho1 < ‖landingTwoPhaseControlPlus r0 v0‖ ∧
      ‖landingTwoPhaseControlPlus r0 v0‖ < s_val)
    (hminus : rho1 < ‖landingTwoPhaseControlMinus r0 v0‖ ∧
      ‖landingTwoPhaseControlMinus r0 v0‖ < s_val) :
    (landingOCP rho1 c).IsFeasibleControl (landingState r0 v0)
        (paramControlFun 22 (2 * M) (landingTwoPhaseParam r0 v0 M s_val).1) ∧
      (landingOCP rho1 c).HasRelativeSlater (landingState r0 v0) (2 * M) ∧
      ((landingOCP rho1 c).csipFeasSet (landingState r0 v0) (2 * M)).Nonempty := by
  let P := landingOCP rho1 c
  let w := landingTwoPhaseParam r0 v0 M s_val
  let u := paramControlFun 22 (2 * M) w.1
  have h2M : 0 < 2 * M := by omega
  have hterm : P.rF (P.stateTrajectory (landingState r0 v0) u P.T) = 0 := by
    rw [landingOCP_T, landingOCP_rF, landingRF_apply,
      stateTrajectory_landingTwoPhase_terminal rfl rfl rfl r0 v0 hM s_val]
  have htraj : ∀ t ∈ Icc 0 P.T, P.stateTrajectory (landingState r0 v0) u t ∈ P.stateSubspace := by
    intro t ht; rw [landingOCP_T] at ht; rw [landingOCP_stateSubspace]
    exact stateTrajectory_landingTwoPhase_mem_subspace rfl rfl rfl hr0 hv0 hM s_val ht
  have hrel : P.HasRelativeSlater (landingState r0 v0) (2 * M) := by
    rw [AnnularLinearOCP.hasRelativeSlater_def]
    refine ⟨w, hterm, htraj, fun k ↦ ⟨hs_lo, hs_hi, fun _ ↦ by simp [P, landingOCP], ?_⟩⟩
    rw [landingOCP_kappa]; simp only [landingTwoPhaseParam_fst, landingTwoPhaseParam_snd, w]
    split_ifs <;> [exact hplus.2; exact hminus.2]
  have hadm : P.IsAdmissibleControl u := by
    rw [AnnularLinearOCP.isAdmissibleControl_iff]
    refine ⟨isPiecewiseContinuousOn_paramControlFun (by norm_num) h2M w.1, fun t _ ↦ ?_⟩
    rw [AnnularLinearOCP.mem_controlConstraintSet_iff, landingOCP_kappa]
    obtain ⟨k, hk⟩ := paramControlFun_mem_range (T := 22) h2M w.1 t
    rw [show u t = w.1 k from hk]
    refine ⟨?_, ?_, fun _ ↦ by simp [P, landingOCP]⟩
    · simp only [landingTwoPhaseParam_fst, w]; split_ifs <;> [exact hplus.1.le; exact hminus.1.le]
    · simp only [landingTwoPhaseParam_fst, w]
      split_ifs <;> [exact (hplus.2.trans hs_hi).le; exact (hminus.2.trans hs_hi).le]
  exact ⟨AnnularLinearOCP.isFeasibleControl_iff.mpr ⟨hadm, hterm, htraj⟩, hrel,
    hrel.nonempty_csipFeasSet⟩

/-- Case I energy-optimal landing (`N = 100`) is feasible, satisfies relative Slater, and has
nonempty CSIP feasible set. -/
theorem landingEnergyCaseI_feasible :
    landingEnergyCaseI.IsFeasibleControl landingX0CaseI
        (paramControlFun 22 100
          (landingTwoPhaseParam landingR0CaseI landingV0CaseI 50 9).1) ∧
      landingEnergyCaseI.HasRelativeSlater landingX0CaseI 100 ∧
      (landingEnergyCaseI.csipFeasSet landingX0CaseI 100).Nonempty :=
  landingTwoPhase_feasible_bundle 2 (· ^ 2) (by simp [landingR0CaseI]) (by simp [landingV0CaseI])
    (M := 50) (by norm_num) (s_val := 9) (by norm_num) (by norm_num)
    norm_landingTwoPhaseControlPlus_caseI norm_landingTwoPhaseControlMinus_caseI

/-- Fuel-optimal landing (`N = 100`) is feasible, satisfies relative Slater, and has nonempty CSIP
feasible set. -/
theorem landingFuel_feasible :
    landingFuel.IsFeasibleControl landingX0CaseI
        (paramControlFun 22 100
          (landingTwoPhaseParam landingR0CaseI landingV0CaseI 50 9).1) ∧
      landingFuel.HasRelativeSlater landingX0CaseI 100 ∧
      (landingFuel.csipFeasSet landingX0CaseI 100).Nonempty :=
  landingTwoPhase_feasible_bundle 2 id (by simp [landingR0CaseI]) (by simp [landingV0CaseI])
    (M := 50) (by norm_num) (s_val := 9) (by norm_num) (by norm_num)
    norm_landingTwoPhaseControlPlus_caseI norm_landingTwoPhaseControlMinus_caseI

/-- Case II energy-optimal landing (`N = 200`) is feasible, satisfies relative Slater, and has
nonempty CSIP feasible set. -/
theorem landingEnergyCaseII_feasible :
    landingEnergyCaseII.IsFeasibleControl landingX0CaseII
        (paramControlFun 22 200
          (landingTwoPhaseParam landingR0CaseII landingV0CaseII 100 9.5).1) ∧
      landingEnergyCaseII.HasRelativeSlater landingX0CaseII 200 ∧
      (landingEnergyCaseII.csipFeasSet landingX0CaseII 200).Nonempty :=
  landingTwoPhase_feasible_bundle 6.3 (· ^ 2) (by simp [landingR0CaseII])
    (by simp [landingV0CaseII]) (M := 100) (by norm_num) (s_val := 9.5) (by norm_num) (by norm_num)
    norm_landingTwoPhaseControlPlus_caseII norm_landingTwoPhaseControlMinus_caseII

end TwoPhaseFeasibility

/-! ### 3. Benchmark CSIP Recovery Instantiations -/

section BenchmarkRecovery

private theorem landing_csip_recovery_of_regular {P : AnnularLinearOCP 6 3 6 1}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin 6)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    (IsCompact (P.csipFeasSet x0 N) ∧ Convex ℝ (P.csipFeasSet x0 N) ∧
      ∃ w ∈ P.csipFeasSet x0 N, IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w ∧
        P.paramObjective x0 N w = P.csipOptimalValue x0 N) ∧
    (LowerSemicontinuousOn (P.sampledValueFn x0 N)
      (Set.pi univ (fun _ : Fin (3 * N + N) ↦ Icc 0 P.T)) ∧
      ∃ T_star ∈ Set.pi univ (fun _ : Fin (3 * N + N) ↦ Icc 0 P.T),
        IsMaxOn (P.sampledValueFn x0 N)
          (Set.pi univ (fun _ : Fin (3 * N + N) ↦ Icc 0 P.T)) T_star ∧
        P.sampledValueFn x0 N T_star = P.csipOptimalValue x0 N) ∧
    (∃! w_star : ParamSpace 3 N,
      w_star ∈ { w ∈ P.csipFeasSet x0 N |
        IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w } ∧
      IsMinOn (canonicalRegularizer 3 N)
        { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (3 * N + N) → ℝ) (w : ℝ → ParamSpace 3 N),
        (∀ ε > 0, T_star ε ∈ Set.pi univ (fun _ : Fin (3 * N + N) ↦ Icc 0 P.T) ∧
          IsMaxOn (P.regSampledValueFn x0 N (canonicalRegularizer 3 N) ε)
            (Set.pi univ (fun _ : Fin (3 * N + N) ↦ Icc 0 P.T)) (T_star ε) ∧
          w ε ∈ P.sampledCsipFeasSet x0 N (T_star ε) ∧
          IsMinOn (P.regParamObjective x0 N (canonicalRegularizer 3 N) ε)
            (P.sampledCsipFeasSet x0 N (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ P.csipFeasSet x0 N) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star)) :=
  ⟨⟨P.csipFeasSet_isCompact hP x0 hN, P.csipFeasSet_convex hP x0 hN,
      P.exists_isMinOn_csipFeasSet hP x0 hN hne⟩,
    ⟨P.lowerSemicontinuousOn_sampledValueFn hP x0 hN hne,
      P.exists_isMaxOn_sampledValueFn_eq_csipOptimalValue hP x0 hN hne⟩,
    tendsto_regCsipMinimizer_canonical hP x0 hN hne⟩

/-- Exact CSIP attainment, finite-sample recovery, and Tikhonov convergence for Case I (`N = 100`).
-/
theorem landingEnergyCaseI_csip_recovery :
    (IsCompact (landingEnergyCaseI.csipFeasSet landingX0CaseI 100) ∧
      Convex ℝ (landingEnergyCaseI.csipFeasSet landingX0CaseI 100) ∧
      ∃ w ∈ landingEnergyCaseI.csipFeasSet landingX0CaseI 100,
        IsMinOn (landingEnergyCaseI.paramObjective landingX0CaseI 100)
          (landingEnergyCaseI.csipFeasSet landingX0CaseI 100) w ∧
        landingEnergyCaseI.paramObjective landingX0CaseI 100 w =
          landingEnergyCaseI.csipOptimalValue landingX0CaseI 100) ∧
    (LowerSemicontinuousOn (landingEnergyCaseI.sampledValueFn landingX0CaseI 100)
      (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingEnergyCaseI.T)) ∧
      ∃ T_star ∈ Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingEnergyCaseI.T),
        IsMaxOn (landingEnergyCaseI.sampledValueFn landingX0CaseI 100)
          (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingEnergyCaseI.T)) T_star ∧
        landingEnergyCaseI.sampledValueFn landingX0CaseI 100 T_star =
          landingEnergyCaseI.csipOptimalValue landingX0CaseI 100) ∧
    (∃! w_star : ParamSpace 3 100,
      w_star ∈ { w ∈ landingEnergyCaseI.csipFeasSet landingX0CaseI 100 |
        IsMinOn (landingEnergyCaseI.paramObjective landingX0CaseI 100)
          (landingEnergyCaseI.csipFeasSet landingX0CaseI 100) w } ∧
      IsMinOn (canonicalRegularizer 3 100)
        { w ∈ landingEnergyCaseI.csipFeasSet landingX0CaseI 100 |
          IsMinOn (landingEnergyCaseI.paramObjective landingX0CaseI 100)
            (landingEnergyCaseI.csipFeasSet landingX0CaseI 100) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (3 * 100 + 100) → ℝ) (w : ℝ → ParamSpace 3 100),
        (∀ ε > 0,
          T_star ε ∈ Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingEnergyCaseI.T) ∧
          IsMaxOn (landingEnergyCaseI.regSampledValueFn landingX0CaseI 100
              (canonicalRegularizer 3 100) ε)
            (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingEnergyCaseI.T))
            (T_star ε) ∧
          w ε ∈ landingEnergyCaseI.sampledCsipFeasSet landingX0CaseI 100 (T_star ε) ∧
          IsMinOn (landingEnergyCaseI.regParamObjective landingX0CaseI 100
              (canonicalRegularizer 3 100) ε)
            (landingEnergyCaseI.sampledCsipFeasSet landingX0CaseI 100 (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ landingEnergyCaseI.csipFeasSet landingX0CaseI 100) ∧
          Tendsto w (𝓝[>] 0) (𝓝 w_star)) :=
  landing_csip_recovery_of_regular landingEnergyCaseI_isRegular landingX0CaseI (N := 100)
    (by norm_num) landingEnergyCaseI_feasible.2.2

/-- Exact CSIP attainment, finite-sample recovery, and Tikhonov convergence for Fuel (`N = 100`). -/
theorem landingFuel_csip_recovery :
    (IsCompact (landingFuel.csipFeasSet landingX0CaseI 100) ∧
      Convex ℝ (landingFuel.csipFeasSet landingX0CaseI 100) ∧
      ∃ w ∈ landingFuel.csipFeasSet landingX0CaseI 100,
        IsMinOn (landingFuel.paramObjective landingX0CaseI 100)
          (landingFuel.csipFeasSet landingX0CaseI 100) w ∧
        landingFuel.paramObjective landingX0CaseI 100 w =
          landingFuel.csipOptimalValue landingX0CaseI 100) ∧
    (LowerSemicontinuousOn (landingFuel.sampledValueFn landingX0CaseI 100)
      (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingFuel.T)) ∧
      ∃ T_star ∈ Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingFuel.T),
        IsMaxOn (landingFuel.sampledValueFn landingX0CaseI 100)
          (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingFuel.T)) T_star ∧
        landingFuel.sampledValueFn landingX0CaseI 100 T_star =
          landingFuel.csipOptimalValue landingX0CaseI 100) ∧
    (∃! w_star : ParamSpace 3 100,
      w_star ∈ { w ∈ landingFuel.csipFeasSet landingX0CaseI 100 |
        IsMinOn (landingFuel.paramObjective landingX0CaseI 100)
          (landingFuel.csipFeasSet landingX0CaseI 100) w } ∧
      IsMinOn (canonicalRegularizer 3 100)
        { w ∈ landingFuel.csipFeasSet landingX0CaseI 100 |
          IsMinOn (landingFuel.paramObjective landingX0CaseI 100)
            (landingFuel.csipFeasSet landingX0CaseI 100) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (3 * 100 + 100) → ℝ) (w : ℝ → ParamSpace 3 100),
        (∀ ε > 0,
          T_star ε ∈ Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingFuel.T) ∧
          IsMaxOn (landingFuel.regSampledValueFn landingX0CaseI 100
              (canonicalRegularizer 3 100) ε)
            (Set.pi univ (fun _ : Fin (3 * 100 + 100) ↦ Icc 0 landingFuel.T))
            (T_star ε) ∧
          w ε ∈ landingFuel.sampledCsipFeasSet landingX0CaseI 100 (T_star ε) ∧
          IsMinOn (landingFuel.regParamObjective landingX0CaseI 100
              (canonicalRegularizer 3 100) ε)
            (landingFuel.sampledCsipFeasSet landingX0CaseI 100 (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ landingFuel.csipFeasSet landingX0CaseI 100) ∧
          Tendsto w (𝓝[>] 0) (𝓝 w_star)) :=
  landing_csip_recovery_of_regular landingFuel_isRegular landingX0CaseI (N := 100)
    (by norm_num) landingFuel_feasible.2.2

/-- Exact CSIP attainment, finite-sample recovery, and Tikhonov convergence for Case II (`N = 200`).
-/
theorem landingEnergyCaseII_csip_recovery :
    (IsCompact (landingEnergyCaseII.csipFeasSet landingX0CaseII 200) ∧
      Convex ℝ (landingEnergyCaseII.csipFeasSet landingX0CaseII 200) ∧
      ∃ w ∈ landingEnergyCaseII.csipFeasSet landingX0CaseII 200,
        IsMinOn (landingEnergyCaseII.paramObjective landingX0CaseII 200)
          (landingEnergyCaseII.csipFeasSet landingX0CaseII 200) w ∧
        landingEnergyCaseII.paramObjective landingX0CaseII 200 w =
          landingEnergyCaseII.csipOptimalValue landingX0CaseII 200) ∧
    (LowerSemicontinuousOn (landingEnergyCaseII.sampledValueFn landingX0CaseII 200)
      (Set.pi univ (fun _ : Fin (3 * 200 + 200) ↦ Icc 0 landingEnergyCaseII.T)) ∧
      ∃ T_star ∈ Set.pi univ (fun _ : Fin (3 * 200 + 200) ↦ Icc 0 landingEnergyCaseII.T),
        IsMaxOn (landingEnergyCaseII.sampledValueFn landingX0CaseII 200)
          (Set.pi univ (fun _ : Fin (3 * 200 + 200) ↦ Icc 0 landingEnergyCaseII.T)) T_star ∧
        landingEnergyCaseII.sampledValueFn landingX0CaseII 200 T_star =
          landingEnergyCaseII.csipOptimalValue landingX0CaseII 200) ∧
    (∃! w_star : ParamSpace 3 200,
      w_star ∈ { w ∈ landingEnergyCaseII.csipFeasSet landingX0CaseII 200 |
        IsMinOn (landingEnergyCaseII.paramObjective landingX0CaseII 200)
          (landingEnergyCaseII.csipFeasSet landingX0CaseII 200) w } ∧
      IsMinOn (canonicalRegularizer 3 200)
        { w ∈ landingEnergyCaseII.csipFeasSet landingX0CaseII 200 |
          IsMinOn (landingEnergyCaseII.paramObjective landingX0CaseII 200)
            (landingEnergyCaseII.csipFeasSet landingX0CaseII 200) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (3 * 200 + 200) → ℝ) (w : ℝ → ParamSpace 3 200),
        (∀ ε > 0,
          T_star ε ∈ Set.pi univ (fun _ : Fin (3 * 200 + 200) ↦ Icc 0 landingEnergyCaseII.T) ∧
          IsMaxOn (landingEnergyCaseII.regSampledValueFn landingX0CaseII 200
              (canonicalRegularizer 3 200) ε)
            (Set.pi univ (fun _ : Fin (3 * 200 + 200) ↦ Icc 0 landingEnergyCaseII.T))
            (T_star ε) ∧
          w ε ∈ landingEnergyCaseII.sampledCsipFeasSet landingX0CaseII 200 (T_star ε) ∧
          IsMinOn (landingEnergyCaseII.regParamObjective landingX0CaseII 200
              (canonicalRegularizer 3 200) ε)
            (landingEnergyCaseII.sampledCsipFeasSet landingX0CaseII 200 (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ landingEnergyCaseII.csipFeasSet landingX0CaseII 200) ∧
          Tendsto w (𝓝[>] 0) (𝓝 w_star)) :=
  landing_csip_recovery_of_regular landingEnergyCaseII_isRegular landingX0CaseII (N := 200)
    (by norm_num) landingEnergyCaseII_feasible.2.2

end BenchmarkRecovery

end Papers.arxiv_2607_12109
