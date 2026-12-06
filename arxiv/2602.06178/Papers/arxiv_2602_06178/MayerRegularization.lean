module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178, https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06178.OptimalControlExistence
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import PaperLib.Optimization.Control.BoxControl

/-!
# Hamiltonian, Adjoint System, and 6D Smooth Mayer Regularization

Defines the Pontryagin control Hamiltonian `(4.4)`, the adjoint system `(4.5)`, and the full
Pontryagin necessary optimality predicate `(4.5)–(4.9)` for `(4.1)–(4.3)`, together with the
smooth $C^1$ compactly supported 6D Mayer regularization (`regularizeAugCtrlField_exists`,
`liftY_norm_lt_and_traj_eq`, and `mayerAdjoint_conditions`) used to derive the Pontryagin
Maximum Principle from `Dynamics.pontryagin_maximum_principle_fixedHorizon`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology Matrix

namespace Papers.arxiv_2602_06178

/-! ## 1. Hamiltonian `(4.4)`, Adjoint System `(4.5)`, and Necessary Conditions `(4.6)–(4.9)` -/

section HamiltonianAndAdjoint

/-- Pontryagin control Hamiltonian `H(X, u, p) = p · f(X, u) - λ₀ (c u² + q u + r I_h)` `(4.4)`. -/
noncomputable def controlHamiltonian (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (u lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  inner ℝ adj (controlledField p X u) - lam0 * (w.c * u ^ 2 + w.q * u + w.r * X 1)

theorem controlHamiltonian_def (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (u lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    controlHamiltonian p w X u lam0 adj =
      inner ℝ adj (controlledField p X u) - lam0 * (w.c * u ^ 2 + w.q * u + w.r * X 1) := rfl

theorem controlHamiltonian_eq_sum (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (u lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    controlHamiltonian p w X u lam0 adj =
      inner ℝ adj (dimlessField p X) - lam0 * w.r * X 1 +
        (adj 4 * u - lam0 * (w.c * u ^ 2 + w.q * u)) := by
  rw [controlHamiltonian_def]
  have hinner : inner ℝ adj (controlledField p X u) =
      inner ℝ adj (dimlessField p X) + u * inner ℝ adj (vec5 0 0 0 0 1) :=
    (inner_add_right _ _ _).trans (congrArg _ (inner_smul_right _ _ _))
  rw [hinner]
  have hinner5 : inner ℝ adj (vec5 0 0 0 0 1) = adj 4 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_five, dotProduct]
  rw [hinner5]
  ring

/-- Equivalence `(4.8) ↔ (4.9)` (`\label{pmp: max}` ↔ `\label{pmp: optimality}`):
maximizing `H(X, u, p)` over `u ∈ [0, u_max]` reduces to maximizing
`p₅ u - λ₀ (c u² + q u)`. -/
theorem controlHamiltonian_le_iff (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (u uStar lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    controlHamiltonian p w X u lam0 adj ≤ controlHamiltonian p w X uStar lam0 adj ↔
      adj 4 * u - lam0 * (w.c * u ^ 2 + w.q * u) ≤
        adj 4 * uStar - lam0 * (w.c * uStar ^ 2 + w.q * uStar) := by
  rw [controlHamiltonian_eq_sum, controlHamiltonian_eq_sum]
  constructor <;> intro h <;> linarith

/-- Right-hand side of the adjoint ODE system `ṗ = -∂H/∂X` `(4.5)` (`\label{pode}`). -/
noncomputable def adjointRHS (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  vec5
    ((adj 0 - adj 1) * p.B_h * X 3 + adj 0 * p.μ_h)
    (adj 1 * (p.γ + p.μ_h) + (adj 2 - adj 3) * p.B_v * X 2 + lam0 * w.r)
    (adj 2 * (-1 + X 4) + (adj 2 - adj 3) * p.B_v * X 1 - adj 4 * p.μ_D * X 4)
    ((adj 0 - adj 1) * p.B_h * X 0 - adj 2 + adj 3 * X 4 - adj 4 * p.μ_D * X 4)
    (adj 2 * X 2 + adj 3 * X 3 -
      adj 4 * p.μ_D * (X 2 + X 3) + adj 4 * p.μ_D)

@[simp] lemma adjointRHS_0 (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    adjointRHS p w X lam0 adj 0 = (adj 0 - adj 1) * p.B_h * X 3 + adj 0 * p.μ_h := rfl

@[simp] lemma adjointRHS_1 (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    adjointRHS p w X lam0 adj 1 =
      adj 1 * (p.γ + p.μ_h) + (adj 2 - adj 3) * p.B_v * X 2 + lam0 * w.r := rfl

@[simp] lemma adjointRHS_2 (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    adjointRHS p w X lam0 adj 2 =
      adj 2 * (-1 + X 4) + (adj 2 - adj 3) * p.B_v * X 1 - adj 4 * p.μ_D * X 4 := rfl

@[simp] lemma adjointRHS_3 (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    adjointRHS p w X lam0 adj 3 =
      (adj 0 - adj 1) * p.B_h * X 0 - adj 2 + adj 3 * X 4 - adj 4 * p.μ_D * X 4 := rfl

@[simp] lemma adjointRHS_4 (p : DimlessParameters) (w : ControlWeights)
    (X : EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : EuclideanSpace ℝ (Fin 5)) :
    adjointRHS p w X lam0 adj 4 =
      adj 2 * X 2 + adj 3 * X 3 - adj 4 * p.μ_D * (X 2 + X 3) + adj 4 * p.μ_D := by
  simp [adjointRHS]

/-- Carathéodory integral solution of the adjoint ODE system `(4.5)` on `[0, T]`. -/
def IsAdjointSolOn (p : DimlessParameters) (w : ControlWeights) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 5)) (lam0 : ℝ) (adj : ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ContinuousOn adj (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, adj t = adj T - ∫ s in t..T, adjointRHS p w (X s) lam0 (adj s)

/-- Complete Pontryagin necessary optimality conditions `(4.5)–(4.9)` for an admissible pair
`(XStar, uStar)` on `[0, T]` with cost multiplier `lam0` and adjoint trajectory `adj`. -/
def IsPontryaginMultiplierOn (p : DimlessParameters) (w : ControlWeights) (T : ℝ)
    (XStar : ℝ → EuclideanSpace ℝ (Fin 5)) (uStar : ℝ → ℝ)
    (lam0 : ℝ) (adj : ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  0 ≤ lam0 ∧
  IsAdjointSolOn p w T XStar lam0 adj ∧
  adj T = vec5 (lam0 * w.a) 0 0 0 0 ∧
  (∀ t ∈ Icc 0 T, lam0 ≠ 0 ∨ adj t ≠ 0) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ u ∈ Icc 0 w.u_max,
    controlHamiltonian p w (XStar t) u lam0 (adj t) ≤
      controlHamiltonian p w (XStar t) (uStar t) lam0 (adj t)

end HamiltonianAndAdjoint

/-! ## 2. Smooth Compactly Supported 6D Mayer Regularization -/

section MayerRegularizationHelpers

lemma toEuclideanLin_adjoint_eq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.adjoint =
      (Matrix.toEuclideanLin Mᵀ).toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro y z
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    LinearMap.coe_toContinuousLinearMap']
  change ∑ j, z.ofLp j * (Mᵀ *ᵥ y.ofLp) j = ∑ j, (M *ᵥ z.ofLp) j * y.ofLp j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private noncomputable def hermiteStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else if x ≤ 1 then (1 - x) ^ 2 * (1 + 2 * x) else 0

private noncomputable def hermiteStepDeriv (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then -6 * x * (1 - x) else 0

private lemma hermiteStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : hermiteStep x = 1 := by
  simp only [hermiteStep, hx, ↓reduceIte]

private lemma hermiteStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : hermiteStep x = 0 := by
  unfold hermiteStep
  split_ifs with h0 h1
  · linarith
  · have : x = 1 := le_antisymm h1 hx; subst this; norm_num
  · rfl

private lemma hasDerivAt_hermiteStep (x : ℝ) : HasDerivAt hermiteStep (hermiteStepDeriv x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hderiv : hermiteStepDeriv x = 0 := by simp only [hermiteStepDeriv, hx0.le, ↓reduceIte]
    rw [hderiv]
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact hermiteStep_of_nonpos hy.le
  · have hderiv : hermiteStepDeriv 0 = 0 := by
      simp only [hermiteStepDeriv, le_refl, ↓reduceIte]
    rw [hderiv, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min (div_pos hc three_pos) zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    have hyc : |y| < c / 3 := lt_of_lt_of_le hy (min_le_left _ _)
    rw [hermiteStep_of_nonpos le_rfl, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs]
    by_cases hy0 : y ≤ 0
    · rw [hermiteStep_of_nonpos hy0, sub_self, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg y)
    · push Not at hy0
      have hy_le1 : y ≤ 1 := (le_abs_self y).trans hy1.le
      have hval : hermiteStep y - 1 = y ^ 2 * (2 * y - 3) := by
        unfold hermiteStep; simp only [not_le.mpr hy0, hy_le1, ↓reduceIte]; ring
      rw [hval, abs_mul, abs_pow]
      have hbound : |2 * y - 3| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith
      calc |y| ^ 2 * |2 * y - 3| ≤ |y| ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
        _ = (3 * |y|) * |y| := by ring
        _ ≤ c * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hderiv : hermiteStepDeriv x = -6 * x * (1 - x) := by
        unfold hermiteStepDeriv; simp only [not_le.mpr hx0, hx1.le, ↓reduceIte]
      rw [hderiv]
      have hpoly : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2 * (1 + 2 * y)) (-6 * x * (1 - x)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) * (-1)) x := by
          refine (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).congr_deriv ?_
          norm_num
        have h2 : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
        convert h1.mul h2 using 1; ring
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      unfold hermiteStep; simp only [not_le.mpr hy.1, hy.2.le, ↓reduceIte]
    · have hderiv : hermiteStepDeriv 1 = 0 := by
        unfold hermiteStepDeriv; norm_num
      rw [hderiv, hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ)
        (lt_min (div_pos hc three_pos) zero_lt_one)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy1 : |y - 1| < 1 := lt_of_lt_of_le hy (min_le_right _ _)
      have hyc : |y - 1| < c / 3 := lt_of_lt_of_le hy (min_le_left _ _)
      rw [hermiteStep_of_one_le le_rfl, smul_zero, sub_zero, Real.norm_eq_abs]
      by_cases hy_ge : 1 ≤ y
      · rw [hermiteStep_of_one_le hy_ge, sub_zero, abs_zero]
        exact mul_nonneg hc.le (abs_nonneg _)
      · push Not at hy_ge
        have hy_pos : 0 < y := by linarith [(abs_lt.mp hy1).1]
        have hval : hermiteStep y - 0 = (y - 1) ^ 2 * (1 + 2 * y) := by
          unfold hermiteStep; simp only [not_le.mpr hy_pos, hy_ge.le, ↓reduceIte]; ring
        rw [hval, abs_mul, abs_pow]
        have hbound : |1 + 2 * y| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith
        calc |y - 1| ^ 2 * |1 + 2 * y| ≤ |y - 1| ^ 2 * 3 :=
              mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
          _ = (3 * |y - 1|) * |y - 1| := by ring
          _ ≤ c * |y - 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (y - 1))
    · have hderiv : hermiteStepDeriv x = 0 := by
        unfold hermiteStepDeriv
        simp only [show ¬(x ≤ 0) by linarith, not_le.mpr hx1, ↓reduceIte]
      rw [hderiv]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact hermiteStep_of_one_le hy.le

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_hermiteStep x).differentiableAt, ?_⟩
  have heq : deriv hermiteStep = hermiteStepDeriv := funext fun x ↦ (hasDerivAt_hermiteStep x).deriv
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx0) fun y hy ↦ by
        simp only [hermiteStepDeriv, hy.le, ↓reduceIte])
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 6), lt_min zero_lt_one (by linarith), fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rw [sub_zero] at hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hyε : |y| < ε / 6 := lt_of_lt_of_le hy (min_le_right _ _)
    have h0 : hermiteStepDeriv 0 = 0 := by
      simp only [hermiteStepDeriv, le_refl, ↓reduceIte]
    rw [h0, sub_zero]
    by_cases hy0 : y ≤ 0
    · simp only [hermiteStepDeriv, hy0, ↓reduceIte, abs_zero]; exact hε
    · push Not at hy0
      have hy_le1 : y ≤ 1 := (le_abs_self y).trans hy1.le
      unfold hermiteStepDeriv
      simp only [not_le.mpr hy0, hy_le1, ↓reduceIte, abs_mul]
      have h1 : |(-6 : ℝ)| = 6 := by norm_num
      have h2 : |1 - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [h1]
      nlinarith [abs_nonneg y]
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hcont : ContinuousAt (fun y : ℝ ↦ -6 * y * (1 - y)) x := by fun_prop
      exact hcont.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦ by
        unfold hermiteStepDeriv; simp only [not_le.mpr hy.1, hy.2.le, ↓reduceIte])
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 6), lt_min zero_lt_one (by linarith), fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hy1 : |y - 1| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have hyε : |y - 1| < ε / 6 := lt_of_lt_of_le hy (min_le_right _ _)
      have h1 : hermiteStepDeriv 1 = 0 := by unfold hermiteStepDeriv; norm_num
      rw [h1, sub_zero]
      by_cases hy_ge : 1 ≤ y
      · by_cases hy_eq : y = 1
        · subst hy_eq; simp [hermiteStepDeriv, hε]
        · have hy_gt : 1 < y := lt_of_le_of_ne hy_ge (Ne.symm hy_eq)
          unfold hermiteStepDeriv
          simp only [show ¬(y ≤ 0) by linarith, not_le.mpr hy_gt, ↓reduceIte, abs_zero]
          exact hε
      · push Not at hy_ge
        have hy_pos : 0 < y := by linarith [(abs_lt.mp hy1).1]
        unfold hermiteStepDeriv
        simp only [not_le.mpr hy_pos, hy_ge.le, ↓reduceIte]
        have hrew : -6 * y * (1 - y) = 6 * y * (y - 1) := by ring
        rw [hrew, abs_mul, abs_mul]
        have h6 : |(6 : ℝ)| = 6 := by norm_num
        have hy_le1 : |y| ≤ 1 := by rw [abs_of_pos hy_pos]; exact hy_ge.le
        rw [h6]
        nlinarith [abs_nonneg (y - 1)]
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx1) fun y hy ↦ by
          unfold hermiteStepDeriv
          simp only [show ¬(y ≤ 0) by linarith [hy.out], not_le.mpr hy.out, ↓reduceIte])

/-- Full un-truncated 6D controlled vector field `F_aug(Y, u)`. -/
noncomputable def augCtrlField (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  vec6
    (controlledField p (proj5 Y) u 0)
    (controlledField p (proj5 Y) u 1)
    (controlledField p (proj5 Y) u 2)
    (controlledField p (proj5 Y) u 3)
    (controlledField p (proj5 Y) u 4)
    (w.c * u ^ 2 + w.q * u + w.r * Y 1)

@[simp] lemma augCtrlField_0 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 0 = controlledField p (proj5 Y) u 0 := rfl
@[simp] lemma augCtrlField_1 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 1 = controlledField p (proj5 Y) u 1 := rfl
@[simp] lemma augCtrlField_2 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 2 = controlledField p (proj5 Y) u 2 := rfl
@[simp] lemma augCtrlField_3 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 3 = controlledField p (proj5 Y) u 3 := rfl
@[simp] lemma augCtrlField_4 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 4 = controlledField p (proj5 Y) u 4 := rfl
@[simp] lemma augCtrlField_5 (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    augCtrlField p w Y u 5 = w.c * u ^ 2 + w.q * u + w.r * Y 1 := rfl

private lemma contDiff_augCtrlField_coord (p : DimlessParameters) (w : ControlWeights)
    (u : ℝ) (i : Fin 6) :
    ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Y u i) := by
  have hc (k : Fin 6) : ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦ Y k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff
  fin_cases i
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦
        controlledField p (vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)) u 0)
    simp only [controlledField_0]
    exact (contDiff_const.mul (contDiff_const.sub (hc 0))).sub
      ((contDiff_const.mul (hc 0)).mul (hc 3))
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦
        controlledField p (vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)) u 1)
    simp only [controlledField_1]
    exact ((contDiff_const.mul (hc 0)).mul (hc 3)).sub (contDiff_const.mul (hc 1))
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦
        controlledField p (vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)) u 2)
    simp only [controlledField_2]
    exact (((hc 2).add (hc 3)).sub ((contDiff_const.mul (hc 2)).mul (hc 1))).sub ((hc 4).mul (hc 2))
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦
        controlledField p (vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)) u 3)
    simp only [controlledField_3]
    exact ((contDiff_const.mul (hc 2)).mul (hc 1)).sub ((hc 4).mul (hc 3))
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦
        controlledField p (vec5 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)) u 4)
    simp only [controlledField_4]
    exact ((((hc 2).add (hc 3)).sub contDiff_const).mul contDiff_const |>.mul (hc 4)).add
      contDiff_const
  · change ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦ w.c * u ^ 2 + w.q * u + w.r * Y 1)
    exact contDiff_const.add (contDiff_const.mul (hc 1))

private lemma contDiff_augCtrlField_state (p : DimlessParameters) (w : ControlWeights) (u : ℝ) :
    ContDiff ℝ 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Y u) := by
  let e : (Fin 6 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  exact e.contDiff.comp (contDiff_pi.mpr (contDiff_augCtrlField_coord p w u))

private lemma continuous_augCtrlField_coord (p : DimlessParameters) (w : ControlWeights)
    (i : Fin 6) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦ augCtrlField p w q.1 q.2 i) := by
  have hcY (k : Fin 6) : Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦ q.1 k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_fst
  have hcu : Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦ q.2) := continuous_snd
  fin_cases i
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        controlledField p (vec5 (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4)) q.2 0)
    simp only [controlledField_0]
    exact (continuous_const.mul (continuous_const.sub (hcY 0))).sub
      ((continuous_const.mul (hcY 0)).mul (hcY 3))
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        controlledField p (vec5 (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4)) q.2 1)
    simp only [controlledField_1]
    exact ((continuous_const.mul (hcY 0)).mul (hcY 3)).sub (continuous_const.mul (hcY 1))
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        controlledField p (vec5 (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4)) q.2 2)
    simp only [controlledField_2]
    exact (((hcY 2).add (hcY 3)).sub ((continuous_const.mul (hcY 2)).mul (hcY 1))).sub
      ((hcY 4).mul (hcY 2))
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        controlledField p (vec5 (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4)) q.2 3)
    simp only [controlledField_3]
    exact ((continuous_const.mul (hcY 2)).mul (hcY 1)).sub ((hcY 4).mul (hcY 3))
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        controlledField p (vec5 (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4)) q.2 4)
    simp only [controlledField_4]
    exact ((((hcY 2).add (hcY 3)).sub continuous_const).mul continuous_const |>.mul (hcY 4)).add
      hcu
  · change Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦
        w.c * q.2 ^ 2 + w.q * q.2 + w.r * q.1 1)
    exact ((continuous_const.mul (hcu.pow 2)).add (continuous_const.mul hcu)).add
      (continuous_const.mul (hcY 1))

private lemma continuous_augCtrlField (p : DimlessParameters) (w : ControlWeights) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 6) × ℝ ↦ augCtrlField p w q.1 q.2) := by
  let e : (Fin 6 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  exact e.continuous.comp (continuous_pi (continuous_augCtrlField_coord p w))

/-- State Jacobian matrix `D_Y F_aug(Y, u)` of the 6D augmented system. -/
noncomputable def augJacobian (p : DimlessParameters) (w : ControlWeights)
    (Y : EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    match i, j with
    | 0, 0 => -(p.μ_h + p.B_h * Y 3)
    | 0, 3 => -(p.B_h * Y 0)
    | 1, 0 => p.B_h * Y 3
    | 1, 1 => -(p.γ + p.μ_h)
    | 1, 3 => p.B_h * Y 0
    | 2, 1 => -(p.B_v * Y 2)
    | 2, 2 => 1 - p.B_v * Y 1 - Y 4
    | 2, 3 => 1
    | 2, 4 => -Y 2
    | 3, 1 => p.B_v * Y 2
    | 3, 2 => p.B_v * Y 1
    | 3, 3 => -Y 4
    | 3, 4 => -Y 3
    | 4, 2 => p.μ_D * Y 4
    | 4, 3 => p.μ_D * Y 4
    | 4, 4 => (Y 2 + Y 3 - 1) * p.μ_D
    | 5, 1 => w.r
    | _, _ => 0

private lemma hasFDerivAt_augCtrlField_state (p : DimlessParameters) (w : ControlWeights)
    (u : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) :
    HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u)
      (Matrix.toEuclideanLin (augJacobian p w Y)).toContinuousLinearMap Y := by
  let pr (k : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hd (k : Fin 6) : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ Z k) (pr k) Y :=
    (pr k).hasFDerivAt
  let d0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (-p.μ_h) • pr 0 - ((p.B_h * Y 3) • pr 0 + (p.B_h * Y 0) • pr 3)
  let d1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    ((p.B_h * Y 3) • pr 0 + (p.B_h * Y 0) • pr 3) - (p.γ + p.μ_h) • pr 1
  let d2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    (pr 2 + pr 3) - ((p.B_v * Y 1) • pr 2 + (p.B_v * Y 2) • pr 1) - (Y 4 • pr 2 + Y 2 • pr 4)
  let d3 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    ((p.B_v * Y 1) • pr 2 + (p.B_v * Y 2) • pr 1) - (Y 4 • pr 3 + Y 3 • pr 4)
  let d4 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
    ((Y 4 * p.μ_D) • (pr 2 + pr 3)) + ((Y 2 + Y 3) * p.μ_D) • pr 4 - p.μ_D • pr 4
  let d5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := w.r • pr 1
  have hc0 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 0) d0 Y := by
    simp only [augCtrlField, vec6_0, controlledField_0, proj5_0, proj5_3]
    have h1 := ((hasFDerivAt_const (1 : ℝ) Y).sub (hd 0)).const_mul p.μ_h
    have h2 := ((hd 0).const_mul p.B_h).mul (hd 3)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d0, add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul, pr]; ring
  have hc1 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 1) d1 Y := by
    simp only [augCtrlField, vec6_1, controlledField_1, proj5_0, proj5_1, proj5_3]
    have h1 := ((hd 0).const_mul p.B_h).mul (hd 3)
    have h2 := (hd 1).const_mul (p.γ + p.μ_h)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d1, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]; ring
  have hc2 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 2) d2 Y := by
    simp only [augCtrlField, vec6_2, controlledField_2, proj5_1, proj5_2, proj5_3, proj5_4]
    have h1 := (hd 2).add (hd 3)
    have h2 := ((hd 2).const_mul p.B_v).mul (hd 1)
    have h3 := (hd 4).mul (hd 2)
    refine ((h1.sub h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d2, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]; ring
  have hc3 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 3) d3 Y := by
    simp only [augCtrlField, vec6_3, controlledField_3, proj5_1, proj5_2, proj5_3, proj5_4]
    have h1 := ((hd 2).const_mul p.B_v).mul (hd 1)
    have h2 := (hd 4).mul (hd 3)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d3, add_apply, sub_apply, smul_apply, smul_eq_mul, pr]; ring
  have hc4 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 4) d4 Y := by
    simp only [augCtrlField, vec6_4, controlledField_4, proj5_2, proj5_3, proj5_4]
    have h1 := (((hd 2).add (hd 3)).sub_const (1 : ℝ)).mul_const p.μ_D |>.mul (hd 4)
    refine (h1.add_const u).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d4, add_apply, sub_apply, Pi.add_apply, smul_apply, smul_eq_mul, pr]; ring
  have hc5 : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 6) ↦ augCtrlField p w Z u 5) d5 Y := by
    simp only [augCtrlField, vec6_5]
    have h1 := ((hd 1).const_mul w.r).const_add (w.c * u ^ 2 + w.q * u)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [d5, smul_apply, smul_eq_mul, pr]
  let rowCLM : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := ![d0, d1, d2, d3, d4, d5]
  have hpi : HasFDerivAt
      (fun Z : EuclideanSpace ℝ (Fin 6) ↦ fun i : Fin 6 ↦ augCtrlField p w Z u i)
      (ContinuousLinearMap.pi rowCLM) Y := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  refine (e.hasFDerivAt.comp Y hpi).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  change ((e (ContinuousLinearMap.pi rowCLM v)).ofLp i) = ((augJacobian p w Y *ᵥ v.ofLp) i)
  fin_cases i <;>
    (dsimp [e, rowCLM, d0, d1, d2, d3, d4, d5, pr, augJacobian];
     simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]) <;>
    ring

lemma augJacobian_transpose_five (p : DimlessParameters) (w : ControlWeights)
    (Y P_vec : EuclideanSpace ℝ (Fin 6)) :
    (Matrix.toEuclideanLin (augJacobian p w Y)ᵀ).toContinuousLinearMap P_vec 5 = 0 := by
  change ((augJacobian p w Y)ᵀ *ᵥ P_vec.ofLp) 5 = 0
  simp only [augJacobian, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_six]
  simp

lemma augJacobian_transpose_castSucc (p : DimlessParameters) (w : ControlWeights)
    (Y P_vec : EuclideanSpace ℝ (Fin 6)) {lam0 : ℝ} (hP5 : P_vec 5 = -lam0) (k : Fin 5) :
    (Matrix.toEuclideanLin (augJacobian p w Y)ᵀ).toContinuousLinearMap P_vec (Fin.castSucc k) =
      -adjointRHS p w (proj5 Y) lam0 (proj5 P_vec) k := by
  change ((augJacobian p w Y)ᵀ *ᵥ P_vec.ofLp) (Fin.castSucc k) =
    -adjointRHS p w (proj5 Y) lam0 (proj5 P_vec) k
  fin_cases k <;>
    (simp only [augJacobian, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
       Fin.sum_univ_six, hP5];
     simp) <;>
    ring

/-- 6D Mayer lift `(X(t), ∫₀ᵗ L(X(s), u(s)) ds)` of a controlled state-control pair `(X, u)`. -/
noncomputable def liftY (w : ControlWeights) (u : ℝ → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  vec6 (X t 0) (X t 1) (X t 2) (X t 3) (X t 4)
    (∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1))

theorem liftY_def (w : ControlWeights) (u : ℝ → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) :
    liftY w u X t = vec6 (X t 0) (X t 1) (X t 2) (X t 3) (X t 4)
      (∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1)) := rfl

/-- Convert a measurable admissible control `u` into an `EkelandControl` on `[0, u_max]`. -/
noncomputable def toEkControl {w : ControlWeights} (hum : 0 ≤ w.u_max) {T : ℝ}
    {u : ℝ → ℝ} (hu_a : IsAdmissibleControl w.u_max T u) :
    Dynamics.EkelandControl 0 T (Icc (0 : ℝ) w.u_max) :=
  Dynamics.EkelandControl.mk (fun t ↦ Set.projIcc 0 w.u_max hum (u t))
    (continuous_projIcc.comp_aestronglyMeasurable hu_a.1)

theorem toEkControl_def {w : ControlWeights} (hum : 0 ≤ w.u_max) {T : ℝ}
    {u : ℝ → ℝ} (hu_a : IsAdmissibleControl w.u_max T u) :
    toEkControl hum hu_a =
      Dynamics.EkelandControl.mk (fun t ↦ Set.projIcc 0 w.u_max hum (u t))
        (continuous_projIcc.comp_aestronglyMeasurable hu_a.1) := rfl

lemma toEkControl_rep_ae {w : ControlWeights} (hum : 0 ≤ w.u_max) {T : ℝ}
    {u : ℝ → ℝ} (hu_a : IsAdmissibleControl w.u_max T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ((toEkControl hum hu_a).rep t : ℝ) = u t := by
  have hrep := Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := T)
    (fun t ↦ Set.projIcc 0 w.u_max hum (u t))
    (continuous_projIcc.comp_aestronglyMeasurable hu_a.1)
  filter_upwards [hrep, hu_a.2] with t hrt hut
  dsimp [toEkControl] at hrt ⊢
  rw [hrt, Set.projIcc_of_mem hum hut]

private lemma continuous_augJacobianOp (p : DimlessParameters) (w : ControlWeights) :
    Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦
      (Matrix.toEuclideanLin (augJacobian p w Y)).toContinuousLinearMap) := by
  let L : Matrix (Fin 6) (Fin 6) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6)) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v; simp [map_add]
      map_smul' := fun c M ↦ by ext v; simp [map_smul] }
  have hM_cont : Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦ augJacobian p w Y) := by
    change Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦
      fun i j : Fin 6 ↦ augJacobian p w Y i j)
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    have hcY (k : Fin 6) : Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦ Y k) :=
      (EuclideanSpace.proj k).continuous
    fin_cases i <;> fin_cases j <;> dsimp [augJacobian]
    · exact (continuous_const.add (continuous_const.mul (hcY 3))).neg
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_const.mul (hcY 0)).neg
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (hcY 3)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (hcY 0)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_const.mul (hcY 2)).neg
    · exact (continuous_const.sub (continuous_const.mul (hcY 1))).sub (hcY 4)
    · exact continuous_const
    · exact (hcY 2).neg
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (hcY 2)
    · exact continuous_const.mul (hcY 1)
    · exact (hcY 4).neg
    · exact (hcY 3).neg
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (hcY 4)
    · exact continuous_const.mul (hcY 4)
    · exact (((hcY 2).add (hcY 3)).sub continuous_const).mul continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  exact L.continuous_of_finiteDimensional.comp hM_cont

private noncomputable def bumpCutoff (R_box : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  hermiteStep (‖Y‖ ^ 2 - R_box ^ 2)

private lemma contDiff_bumpCutoff (R_box : ℝ) : ContDiff ℝ 1 (bumpCutoff R_box) :=
  contDiff_hermiteStep.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

private lemma bumpCutoff_eq_one {R_box : ℝ} (hR_pos : 0 < R_box)
    {Y : EuclideanSpace ℝ (Fin 6)} (hY : ‖Y‖ < R_box) : bumpCutoff R_box Y = 1 := by
  apply hermiteStep_of_nonpos
  have : ‖Y‖ ^ 2 ≤ R_box ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg Y), abs_of_nonneg hR_pos.le]; exact hY.le)
  linarith

private lemma bumpCutoff_eq_zero {R_box : ℝ} (hR_pos : 0 < R_box)
    {Y : EuclideanSpace ℝ (Fin 6)} (hY : R_box + 1 < ‖Y‖) : bumpCutoff R_box Y = 0 := by
  apply hermiteStep_of_one_le
  have : (R_box + 1) ^ 2 ≤ ‖Y‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg Y)]; exact hY.le)
  linarith

private noncomputable def regAugField (p : DimlessParameters) (w : ControlWeights) (R_box : ℝ)
    (q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max) : EuclideanSpace ℝ (Fin 6) :=
  bumpCutoff R_box q.1 • augCtrlField p w q.1 (q.2 : ℝ)

private lemma continuous_bumpCutoff_fst (R_box : ℝ) (w : ControlWeights) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
      bumpCutoff R_box q.1) :=
  (contDiff_bumpCutoff R_box).continuous.comp continuous_fst

private lemma continuous_augCtrlField_sub (p : DimlessParameters) (w : ControlWeights) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
      augCtrlField p w q.1 (q.2 : ℝ)) := by
  have hcomp :
      (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
        augCtrlField p w q.1 (q.2 : ℝ)) =
      (fun x : EuclideanSpace ℝ (Fin 6) × ℝ ↦ augCtrlField p w x.1 x.2) ∘
        (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦ (q.1, (q.2 : ℝ))) := rfl
  rw [hcomp]
  exact (continuous_augCtrlField p w).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private lemma continuous_regAugField (p : DimlessParameters) (w : ControlWeights) (R_box : ℝ) :
    Continuous (regAugField p w R_box) :=
  (continuous_bumpCutoff_fst R_box w).smul (continuous_augCtrlField_sub p w)

private lemma contDiff_regAugField_state (p : DimlessParameters) (w : ControlWeights) (R_box : ℝ)
    (u : Icc (0 : ℝ) w.u_max) :
    ContDiff ℝ 1 (fun Y ↦ regAugField p w R_box (Y, u)) :=
  (contDiff_bumpCutoff R_box).smul (contDiff_augCtrlField_state p w (u : ℝ))

private lemma continuous_fderiv_regAugField_state (p : DimlessParameters) (w : ControlWeights)
    (R_box : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
      fderiv ℝ (fun Y ↦ regAugField p w R_box (Y, q.2)) q.1) := by
  have hfd_eq :
      (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
        fderiv ℝ (fun Y ↦ regAugField p w R_box (Y, q.2)) q.1) =
      fun q ↦ (fderiv ℝ (bumpCutoff R_box) q.1).smulRight (augCtrlField p w q.1 (q.2 : ℝ)) +
        bumpCutoff R_box q.1 •
          (Matrix.toEuclideanLin (augJacobian p w q.1)).toContinuousLinearMap := by
    ext q : 1
    have hfd_χ : HasFDerivAt (bumpCutoff R_box) (fderiv ℝ (bumpCutoff R_box) q.1) q.1 :=
      ((contDiff_bumpCutoff R_box).differentiable one_ne_zero q.1).hasFDerivAt
    have hfd_aug := hasFDerivAt_augCtrlField_state p w (q.2 : ℝ) q.1
    exact ((hfd_χ.smul hfd_aug).fderiv).trans (add_comm _ _)
  rw [hfd_eq]
  have hχ_fd_cont : Continuous (fderiv ℝ (bumpCutoff R_box)) :=
    (contDiff_bumpCutoff R_box).continuous_fderiv one_ne_zero
  have hsmulR : Continuous (fun q : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max ↦
      (fderiv ℝ (bumpCutoff R_box) q.1).smulRight (augCtrlField p w q.1 (q.2 : ℝ))) :=
    (ContinuousLinearMap.smulRightL ℝ
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))).continuous₂.comp
      ((hχ_fd_cont.comp continuous_fst).prodMk
        ((continuous_augCtrlField p w).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))))
  exact hsmulR.add
    (((contDiff_bumpCutoff R_box).continuous.comp continuous_fst).smul
      ((continuous_augJacobianOp p w).comp continuous_fst))

/-- Construct a globally bounded, globally Lipschitz $C^1$ regular vector field `f_reg` agreeing
with `augCtrlField p w` on the open ball `‖Y‖ < R_box`. -/
lemma regularizeAugCtrlField_exists (p : DimlessParameters) {w : ControlWeights}
    (_hum : 0 ≤ w.u_max) {R_box : ℝ} (hR_pos : 0 < R_box) :
    ∃ (f_reg : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max → EuclideanSpace ℝ (Fin 6))
      (M_reg L_reg : ℝ),
      Dynamics.IsRegularControlField f_reg M_reg L_reg ∧
      (∀ Y (u : Icc (0 : ℝ) w.u_max), ‖Y‖ < R_box → f_reg (Y, u) = augCtrlField p w Y (u : ℝ)) ∧
      (∀ Y (v : Icc (0 : ℝ) w.u_max), ‖Y‖ < R_box →
        fderiv ℝ (fun Z ↦ f_reg (Z, v)) Y =
          (Matrix.toEuclideanLin (augJacobian p w Y)).toContinuousLinearMap) := by
  have : CompactSpace (Icc (0 : ℝ) w.u_max) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K_ball : Set (EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) (R_box + 2) ×ˢ univ
  have hK_comp : IsCompact K_ball := (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨M_reg, hM_reg⟩ :=
    hK_comp.exists_bound_of_continuousOn (continuous_regAugField p w R_box).continuousOn
  obtain ⟨L_reg, hL_reg⟩ :=
    hK_comp.exists_bound_of_continuousOn
      (continuous_fderiv_regAugField_state p w R_box).continuousOn
  have hM_nn : 0 ≤ max M_reg 0 := le_max_right _ _
  have hL_nn : 0 ≤ max L_reg 0 := le_max_right _ _
  refine ⟨regAugField p w R_box, max M_reg 0, max L_reg 0,
    ⟨hM_nn, hL_nn, continuous_regAugField p w R_box, contDiff_regAugField_state p w R_box,
      continuous_fderiv_regAugField_state p w R_box, ?_, ?_⟩, ?_, ?_⟩
  · intro Y u
    by_cases hY : ‖Y‖ ≤ R_box + 2
    · exact (hM_reg (Y, u) ⟨by simpa using hY, mem_univ _⟩).trans (le_max_left _ _)
    · push Not at hY
      have h0 : regAugField p w R_box (Y, u) = 0 := by
        change bumpCutoff R_box Y • augCtrlField p w Y (u : ℝ) = 0
        rw [bumpCutoff_eq_zero hR_pos (by linarith), zero_smul]
      rw [h0, norm_zero]; exact hM_nn
  · intro Y u
    by_cases hY : ‖Y‖ ≤ R_box + 2
    · exact (hL_reg (Y, u) ⟨by simpa using hY, mem_univ _⟩).trans (le_max_left _ _)
    · push Not at hY
      have hev : (fun Z ↦ regAugField p w R_box (Z, u)) =ᶠ[𝓝 Y] 0 := by
        filter_upwards [Metric.ball_mem_nhds Y (by linarith : 0 < ‖Y‖ - (R_box + 1))] with Z hZ
        rw [Metric.mem_ball, dist_eq_norm] at hZ
        have hZ_gt : R_box + 1 < ‖Z‖ := by
          have := norm_sub_norm_le Y Z; rw [norm_sub_rev] at this; linarith
        change bumpCutoff R_box Z • augCtrlField p w Z (u : ℝ) = 0
        rw [bumpCutoff_eq_zero hR_pos hZ_gt, zero_smul]
      rw [hev.fderiv_eq]; simp [norm_zero, hL_nn]
  · intro Y u hY
    change bumpCutoff R_box Y • augCtrlField p w Y (u : ℝ) = augCtrlField p w Y (u : ℝ)
    rw [bumpCutoff_eq_one hR_pos hY, one_smul]
  · intro Y v hY
    have hev : (fun Z ↦ regAugField p w R_box (Z, v)) =ᶠ[𝓝 Y]
        (fun Z ↦ augCtrlField p w Z (v : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds Y (sub_pos.mpr hY)] with Z hZ
      rw [Metric.mem_ball, dist_eq_norm] at hZ
      have hZ_lt : ‖Z‖ < R_box := by
        have := norm_sub_norm_le Z Y; linarith
      change bumpCutoff R_box Z • augCtrlField p w Z (v : ℝ) = augCtrlField p w Z (v : ℝ)
      rw [bumpCutoff_eq_one hR_pos hZ_lt, one_smul]
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_augCtrlField_state p w (v : ℝ) Y).fderiv

private lemma runningCost_intervalIntegrable_of_adm {p : DimlessParameters} (hp : p.IsPositive)
    {w : ControlWeights} (hw : w.IsValid) {T : ℝ} (hT : 0 ≤ T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {u : ℝ → ℝ} (hu_adm : IsAdmissibleControl w.u_max T u)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} (hX : IsControlledSolOn p T X₀ u X) :
    IntervalIntegrable (fun s ↦ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
  set M := controlledHorizonBound p X₀ w.u_max T
  have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hw.2.2.2.2.2 hT hX0 hu_adm hX).2
  have hX1_meas : AEStronglyMeasurable (fun s ↦ X s 1) (volume.restrict (Icc 0 T)) :=
    ((EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous
      |>.comp_continuousOn hX.1).aestronglyMeasurable measurableSet_Icc
  have hmeas : AEStronglyMeasurable
      (fun s ↦ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) (volume.restrict (Icc 0 T)) :=
    ((hu_adm.1.pow 2).const_mul w.c).add (hu_adm.1.const_mul w.q) |>.add (hX1_meas.const_mul w.r)
  let B : ℝ := w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M
  have hB : 0 ≤ B := by
    have hM := (controlledHorizonBound_pos hp hX0 hw.2.2.2.2.2 hT).le
    have ⟨hc, hq, hr, _, _, hum⟩ := hw
    positivity
  refine ⟨hmeas, HasFiniteIntegral.mono'
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := B)).2 ?_⟩
  filter_upwards [hu_adm.2, ae_restrict_mem measurableSet_Icc] with s hus hs_Icc
  have ⟨hc, hq, hr, _, _, hum⟩ := hw
  have hX1_nn : 0 ≤ X s 1 := (hX_box s hs_Icc 1).1
  have hX1_le : X s 1 ≤ M := (hX_box s hs_Icc 1).2
  have hu_sq : (u s) ^ 2 ≤ w.u_max ^ 2 := by nlinarith [hus.1, hus.2]
  have hnonneg : 0 ≤ w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1 := by
    nlinarith [hus.1, sq_nonneg (u s)]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  dsimp [B]
  nlinarith [hus.2]

/-- Any admissible controlled pair `(u, X)` lifts to a trajectory of `f_reg` strictly inside
the ball of radius `R_box`. -/
lemma liftY_norm_lt_and_traj_eq {p : DimlessParameters} (hp : p.IsPositive)
    {w : ControlWeights} (hw : w.IsValid) {T : ℝ} (hT : 0 < T)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {f_reg : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max → EuclideanSpace ℝ (Fin 6)}
    {M_reg L_reg : ℝ} (hf_reg : Dynamics.IsRegularControlField f_reg M_reg L_reg)
    (hf_eq_inside : ∀ Y (u : Icc (0 : ℝ) w.u_max),
      ‖Y‖ < 6 * max (controlledHorizonBound p X₀ w.u_max T)
        ((w.c * w.u_max ^ 2 + w.q * w.u_max +
          w.r * controlledHorizonBound p X₀ w.u_max T) * T) + 1 →
      f_reg (Y, u) = augCtrlField p w Y (u : ℝ))
    {u : ℝ → ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hu_a : IsAdmissibleControl w.u_max T u) (hX_s : IsControlledSolOn p T X₀ u X) :
    (∀ t ∈ Icc 0 T,
      ‖liftY w u X t‖ < 6 * max (controlledHorizonBound p X₀ w.u_max T)
        ((w.c * w.u_max ^ 2 + w.q * w.u_max +
          w.r * controlledHorizonBound p X₀ w.u_max T) * T) + 1) ∧
    EqOn (Dynamics.controlTraj hf_reg hT.le (augInit X₀) (toEkControl hw.2.2.2.2.2 hu_a))
      (liftY w u X) (Icc 0 T) := by
  have ⟨hc, hq, hr, _, _, hum⟩ := hw
  set M := controlledHorizonBound p X₀ w.u_max T
  have hM : 0 < M := controlledHorizonBound_pos hp hX0 hum hT.le
  let B₅ : ℝ := (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * T
  have hB₅ : 0 ≤ B₅ := by dsimp [B₅]; positivity
  let R_box : ℝ := 6 * max M B₅ + 1
  have hX_box := (controlledSol_mem_nonnegOrthant_and_boxCube hp hum hT.le hX0 hu_a hX_s).2
  have hint_T := runningCost_intervalIntegrable_of_adm hp hw hT.le hX0 hu_a hX_s
  have hnorm_lt : ∀ t ∈ Icc 0 T, ‖liftY w u X t‖ < R_box := by
    intro t ht
    have hint_t := hint_T.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
    have hy5_nn : 0 ≤ liftY w u X t 5 := by
      dsimp only [liftY]; simp only [vec6_5]; rw [intervalIntegral.integral_of_le ht.1]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hu_a.2,
        ae_restrict_mem measurableSet_Ioc] with s hus hs_Ioc
      have hX1 := (hX_box s ⟨hs_Ioc.1.le, hs_Ioc.2.trans ht.2⟩ 1).1
      nlinarith [hus.1, sq_nonneg (u s)]
    have hy5_le : liftY w u X t 5 ≤ B₅ := by
      dsimp only [liftY]; simp only [vec6_5]
      have hle_t : (∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1)) ≤
          (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * t := by
        rw [intervalIntegral.integral_of_le ht.1]
        have hconst : (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) * t =
            ∫ _ in Ioc 0 t, (w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M) := by
          simp [Measure.real, ENNReal.toReal_ofReal ht.1, mul_comm]
        rw [hconst]
        refine setIntegral_mono_ae_restrict (uIoc_of_le ht.1 ▸ hint_t.1)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hu_a.2,
          ae_restrict_mem measurableSet_Ioc] with s hus hs_Ioc
        have hX1 := (hX_box s ⟨hs_Ioc.1.le, hs_Ioc.2.trans ht.2⟩ 1).2
        have hu_sq : (u s) ^ 2 ≤ w.u_max ^ 2 := by nlinarith [hus.1, hus.2]
        nlinarith [hus.2]
      have hrate : 0 ≤ w.c * w.u_max ^ 2 + w.q * w.u_max + w.r * M := by positivity
      dsimp [B₅]; nlinarith [ht.2]
    have hR_nn : 0 ≤ max M B₅ := hM.le.trans (le_max_left _ _)
    have hcoord_le : ∀ i : Fin 6, |liftY w u X t i| ≤ max M B₅ := by
      intro i
      fin_cases i
      · change |X t 0| ≤ max M B₅
        rw [abs_of_nonneg (hX_box t ht 0).1]; exact (hX_box t ht 0).2.trans (le_max_left _ _)
      · change |X t 1| ≤ max M B₅
        rw [abs_of_nonneg (hX_box t ht 1).1]; exact (hX_box t ht 1).2.trans (le_max_left _ _)
      · change |X t 2| ≤ max M B₅
        rw [abs_of_nonneg (hX_box t ht 2).1]; exact (hX_box t ht 2).2.trans (le_max_left _ _)
      · change |X t 3| ≤ max M B₅
        rw [abs_of_nonneg (hX_box t ht 3).1]; exact (hX_box t ht 3).2.trans (le_max_left _ _)
      · change |X t 4| ≤ max M B₅
        rw [abs_of_nonneg (hX_box t ht 4).1]; exact (hX_box t ht 4).2.trans (le_max_left _ _)
      · change |∫ s in (0 : ℝ)..t, w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1| ≤ max M B₅
        have hy5_nn' : 0 ≤ ∫ s in (0 : ℝ)..t, w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1 := hy5_nn
        rw [abs_of_nonneg hy5_nn']; exact hy5_le.trans (le_max_right _ _)
    have hsq : ‖liftY w u X t‖ ^ 2 ≤ (6 * max M B₅) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_six, Real.norm_eq_abs]
      have hsq_i : ∀ i : Fin 6, |(liftY w u X t) i| ^ 2 ≤ (max M B₅) ^ 2 := fun i ↦ by
        have hi := hcoord_le i
        nlinarith [abs_nonneg (liftY w u X t i), hR_nn]
      have h0 := hsq_i 0
      have h1 := hsq_i 1
      have h2 := hsq_i 2
      have h3 := hsq_i 3
      have h4 := hsq_i 4
      have h5 := hsq_i 5
      nlinarith
    have hnorm_le : ‖liftY w u X t‖ ≤ 6 * max M B₅ := by nlinarith [norm_nonneg (liftY w u X t)]
    dsimp [R_box]; linarith
  refine ⟨hnorm_lt, ?_⟩
  have hcont_lift : ContinuousOn (liftY w u X) (Icc 0 T) := by
    let e : (Fin 6 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
    have hpi : ContinuousOn (fun t ↦ fun i : Fin 6 ↦ liftY w u X t i) (Icc 0 T) := by
      rw [continuousOn_pi]; intro i
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 5)).continuous.comp_continuousOn hX_s.1
      · exact (EuclideanSpace.proj (1 : Fin 5)).continuous.comp_continuousOn hX_s.1
      · exact (EuclideanSpace.proj (2 : Fin 5)).continuous.comp_continuousOn hX_s.1
      · exact (EuclideanSpace.proj (3 : Fin 5)).continuous.comp_continuousOn hX_s.1
      · exact (EuclideanSpace.proj (4 : Fin 5)).continuous.comp_continuousOn hX_s.1
      · change ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w.c * u s ^ 2 + w.q * u s + w.r * X s 1)
          (Icc 0 T)
        have hint_uIcc :
            IntegrableOn (fun s ↦ w.c * u s ^ 2 + w.q * u s + w.r * X s 1) (uIcc 0 T) := by
          rw [uIcc_of_le hT.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hint_T
        have hprim := intervalIntegral.continuousOn_primitive_interval hint_uIcc
        rwa [uIcc_of_le hT.le] at hprim
    exact e.continuous.comp_continuousOn hpi
  refine (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg hT.le hcont_lift ?_).symm
  intro t ht
  have hf_reg_ii := (hf_reg.isCaratheodoryLipschitzOn_control hT.le
    (toEkControl hum hu_a).aestronglyMeasurable_rep).integrableOn_comp hcont_lift
  have hf_reg_t : IntervalIntegrable
      (fun s ↦ f_reg (liftY w u X s, (toEkControl hum hu_a).rep s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_reg_ii.mono_set (Icc_subset_Icc_right ht.2))
  have hcf_ii : IntervalIntegrable (fun s ↦ controlledField p (X s) (u s)) volume 0 t := by
    have hcf_eq : (fun s ↦ controlledField p (X s) (u s)) =
        fun s ↦ ∑ r : Fin 5, (controlledField p (X s) (u s) r) •
          EuclideanSpace.single r (1 : ℝ) := by
      ext s r
      simp [EuclideanSpace.single, WithLp.ofLp_sum, Pi.smul_apply, Pi.single_apply]
    rw [hcf_eq]
    refine IntervalIntegrable.sum (Finset.univ : Finset (Fin 5))
      (f := fun r : Fin 5 ↦ fun s ↦ (controlledField p (X s) (u s) r) •
        EuclideanSpace.single r (1 : ℝ)) fun r _ ↦ ?_
    have hproj_r : IntervalIntegrable
        (fun s ↦ f_reg (liftY w u X s, (toEkControl hum hu_a).rep s) (Fin.castSucc r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((EuclideanSpace.proj (Fin.castSucc r) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hf_reg_t))
    have hproj_cf : IntervalIntegrable (fun s ↦ controlledField p (X s) (u s) r) volume 0 t := by
      refine hproj_r.congr_ae ?_
      have hmem_uIoc : ∀ᵐ s ∂volume.restrict (uIoc 0 t), s ∈ uIoc 0 t :=
        ae_restrict_mem (μ := volume) measurableSet_uIoc
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (uIoc_of_le ht.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        (toEkControl_rep_ae hum hu_a), hmem_uIoc] with s hs hs_uIoc
      rw [uIoc_of_le ht.1] at hs_uIoc
      have hs_Icc : s ∈ Icc 0 T := ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩
      rw [hf_eq_inside _ _ (hnorm_lt s hs_Icc), hs]
      fin_cases r <;> rfl
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hproj_cf).smul_const _)
  ext i
  have hcomm := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
    |>.intervalIntegral_comp_comm (𝕜 := ℝ) hf_reg_t
  rw [WithLp.ofLp_add, Pi.add_apply]
  have h2 : (∫ s in (0 : ℝ)..t, f_reg (liftY w u X s, (toEkControl hum hu_a).rep s)).ofLp i =
      ∫ s in (0 : ℝ)..t, f_reg (liftY w u X s, (toEkControl hum hu_a).rep s) i := hcomm.symm
  rw [h2]
  have hcongr : (∫ s in (0 : ℝ)..t, f_reg (liftY w u X s, (toEkControl hum hu_a).rep s) i) =
      ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) i := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T → ((toEkControl hum hu_a).rep s : ℝ) = u s := by
      rw [← ae_restrict_iff' measurableSet_Icc]
      exact toEkControl_rep_ae hum hu_a
    filter_upwards [hae] with s hs hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hs_Icc : s ∈ Icc 0 T := ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩
    rw [hf_eq_inside _ _ (hnorm_lt s hs_Icc), hs hs_Icc]
  rw [hcongr]
  have hproj_lift : ∀ s, proj5 (liftY w u X s) = X s := fun s ↦ by
    ext r; fin_cases r <;> rfl
  fin_cases i
  · change X t 0 = X₀ 0 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 0
    simp_rw [augCtrlField, hproj_lift]
    change X t 0 = X₀ 0 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 0
    have hX0_i := congrFun (congrArg WithLp.ofLp (hX_s.2 t ht)) 0
    have hcommX := (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hcf_ii
    rw [WithLp.ofLp_add, Pi.add_apply] at hX0_i
    exact hX0_i.trans (congrArg _ hcommX.symm)
  · change X t 1 = X₀ 1 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 1
    simp_rw [augCtrlField, hproj_lift]
    change X t 1 = X₀ 1 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 1
    have hX1_i := congrFun (congrArg WithLp.ofLp (hX_s.2 t ht)) 1
    have hcommX := (EuclideanSpace.proj (1 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hcf_ii
    rw [WithLp.ofLp_add, Pi.add_apply] at hX1_i
    exact hX1_i.trans (congrArg _ hcommX.symm)
  · change X t 2 = X₀ 2 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 2
    simp_rw [augCtrlField, hproj_lift]
    change X t 2 = X₀ 2 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 2
    have hX2_i := congrFun (congrArg WithLp.ofLp (hX_s.2 t ht)) 2
    have hcommX := (EuclideanSpace.proj (2 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hcf_ii
    rw [WithLp.ofLp_add, Pi.add_apply] at hX2_i
    exact hX2_i.trans (congrArg _ hcommX.symm)
  · change X t 3 = X₀ 3 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 3
    simp_rw [augCtrlField, hproj_lift]
    change X t 3 = X₀ 3 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 3
    have hX3_i := congrFun (congrArg WithLp.ofLp (hX_s.2 t ht)) 3
    have hcommX := (EuclideanSpace.proj (3 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hcf_ii
    rw [WithLp.ofLp_add, Pi.add_apply] at hX3_i
    exact hX3_i.trans (congrArg _ hcommX.symm)
  · change X t 4 = X₀ 4 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 4
    simp_rw [augCtrlField, hproj_lift]
    change X t 4 = X₀ 4 + ∫ s in (0 : ℝ)..t, controlledField p (X s) (u s) 4
    have hX4_i := congrFun (congrArg WithLp.ofLp (hX_s.2 t ht)) 4
    have hcommX := (EuclideanSpace.proj (4 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) hcf_ii
    rw [WithLp.ofLp_add, Pi.add_apply] at hX4_i
    exact hX4_i.trans (congrArg _ hcommX.symm)
  · change ∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) =
      0 + ∫ s in (0 : ℝ)..t, augCtrlField p w (liftY w u X s) (u s) 5
    simp_rw [augCtrlField]
    change ∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1) =
      0 + ∫ s in (0 : ℝ)..t, (w.c * (u s) ^ 2 + w.q * u s + w.r * X s 1)
    exact (zero_add _).symm

private lemma continuous_proj5_aux : Continuous proj5 := by
  let e : (Fin 5 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
  have hpi : Continuous (fun Y : EuclideanSpace ℝ (Fin 6) ↦ fun i : Fin 5 ↦ proj5 Y i) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> exact (EuclideanSpace.proj _).continuous
  exact e.continuous.comp hpi

/-- Deduce the 6D terminal value `P(T)` and the 5D backward adjoint integral equation `(4.5)`
from the 6D Mayer Pontryagin conditions. -/
lemma mayerAdjoint_conditions {p : DimlessParameters} {w : ControlWeights}
    {T : ℝ} (hT : 0 < T) (X₀ : EuclideanSpace ℝ (Fin 5))
    {f_reg : EuclideanSpace ℝ (Fin 6) × Icc (0 : ℝ) w.u_max → EuclideanSpace ℝ (Fin 6)}
    {M_reg L_reg R_box : ℝ} (hf_reg : Dynamics.IsRegularControlField f_reg M_reg L_reg)
    (hfderiv_inside : ∀ Y (v : Icc (0 : ℝ) w.u_max), ‖Y‖ < R_box →
      fderiv ℝ (fun Z ↦ f_reg (Z, v)) Y =
        (Matrix.toEuclideanLin (augJacobian p w Y)).toContinuousLinearMap)
    (uStar_ek : Dynamics.EkelandControl 0 T (Icc (0 : ℝ) w.u_max))
    {XStar : ℝ → EuclideanSpace ℝ (Fin 5)} {uStar : ℝ → ℝ}
    (hYStar_eq : EqOn (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek)
      (liftY w uStar XStar) (Icc 0 T))
    (hYStar_lt : ∀ t ∈ Icc 0 T, ‖liftY w uStar XStar t‖ < R_box)
    (lam0 : ℝ) {P : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hp_ac : AbsolutelyContinuousOnInterval P 0 T)
    (hp_sol : ∀ t ∈ Icc 0 T, P t = P T +
      ∫ s in t..T, (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s))
    (htrans : WithLp.toLp 2 (P 0,
        -P T - lam0 • gradient (fun Y : EuclideanSpace ℝ (Fin 6) ↦ Y 5 - w.a * Y 0)
          (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T)) ∈
      VariationalAnalysis.innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' (({augInit X₀} : Set (EuclideanSpace ℝ (Fin 6))) ×ˢ
          (univ : Set (EuclideanSpace ℝ (Fin 6)))))
        (WithLp.toLp 2 (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek 0,
          Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T))) :
    P T = vec6 (lam0 * w.a) 0 0 0 0 (-lam0) ∧
    IsAdjointSolOn p w T XStar lam0 (fun t ↦ proj5 (P t)) := by
  have hL_nn : 0 ≤ max L_reg 0 := le_max_right _ _
  have hL_le : L_reg ≤ max L_reg 0 := le_max_left _ _
  let φ : EuclideanSpace ℝ (Fin 6) → ℝ := fun Y ↦ Y 5 - w.a * Y 0
  have hgrad : gradient φ (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T) =
      vec6 (-w.a) 0 0 0 0 1 := by
    let p5 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (5 : Fin 6)
    let p0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 6)
    have hfd : HasFDerivAt φ (p5 - w.a • p0)
        (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T) := by
      dsimp [φ]
      exact p5.hasFDerivAt.sub (p0.hasFDerivAt.const_mul w.a)
    have hfd_inner : HasFDerivAt φ (innerSL ℝ (vec6 (-w.a) 0 0 0 0 1))
        (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek T) := by
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p5, p0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]; ring
    rw [hfd_inner.hasGradientAt.gradient]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm_apply_apply
      (vec6 (-w.a) 0 0 0 0 1)
  have hPT : P T = vec6 (lam0 * w.a) 0 0 0 0 (-lam0) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(P T) - lam0 • gradient φ _ = 0 at h2
    rw [hgrad] at h2
    ext i
    have hi := congrFun (congrArg WithLp.ofLp h2) i
    fin_cases i <;> simp at hi ⊢ <;> linarith
  have hfderiv_YStar : ∀ t ∈ Icc 0 T, ∀ v : Icc (0 : ℝ) w.u_max,
      fderiv ℝ (fun Z ↦ f_reg (Z, v)) (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek t) =
        (Matrix.toEuclideanLin (augJacobian p w
          (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek t))).toContinuousLinearMap := by
    intro t ht v
    refine hfderiv_inside _ v ?_
    rw [hYStar_eq ht]; exact hYStar_lt t ht
  have hP_cont : ContinuousOn P (Icc 0 T) := hp_ac.continuousOn.mono (by rw [uIcc_of_le hT.le])
  have hadj_ii : ∀ t ∈ Icc 0 T, IntervalIntegrable
      (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s))
      volume t T := by
    intro t ht
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr ?_
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    have hmeas_adj : AEStronglyMeasurable
        (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint)
        (volume.restrict (Icc t T)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 6))).continuous
        |>.comp_aestronglyMeasurable
          (Dynamics.aestronglyMeasurable_controlJacobian hf_reg hT.le (augInit X₀) uStar_ek
            |>.mono_set hsub)
    have hmeas_vec : AEStronglyMeasurable
        (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s))
        (volume.restrict (Icc t T)) :=
      (ContinuousLinearMap.isBoundedBilinearMap
        (ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6)))).continuous
        |>.comp_aestronglyMeasurable
          (hmeas_adj.prodMk ((hP_cont.mono hsub).aestronglyMeasurable measurableSet_Icc))
    obtain ⟨C_P, hC_P⟩ := (isCompact_Icc.image_of_continuousOn hP_cont).isBounded.exists_norm_le
    refine ⟨hmeas_vec, HasFiniteIntegral.mono'
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max L_reg 0 * C_P)).2 ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 : s ∈ Icc 0 T := hsub hs
    have hnorm_adj : ‖(Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint‖ ≤
        max L_reg 0 := by
      rw [LinearIsometryEquiv.norm_map, Dynamics.controlJacobian_def]
      exact (hf_reg.norm_fderiv_le _ _).trans hL_le
    have hnorm_P : ‖P s‖ ≤ C_P := hC_P _ ⟨s, hs0, rfl⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hnorm_adj hnorm_P (norm_nonneg _) hL_nn)
  have hP5 : ∀ t ∈ Icc 0 T, P t 5 = -lam0 := by
    intro t ht
    have hPt := congrFun (congrArg WithLp.ofLp (hp_sol t ht)) 5
    rw [WithLp.ofLp_add, Pi.add_apply] at hPt
    have hcomm := (EuclideanSpace.proj (5 : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (𝕜 := ℝ) (hadj_ii t ht)
    have h2 : (∫ s in t..T,
        (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)).ofLp 5 =
        ∫ s in t..T,
          (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s) 5 :=
      hcomm.symm
    rw [h2, hPT, vec6_5] at hPt
    have hzero_int : (∫ s in t..T,
        (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s) 5) = 0 := by
      have hcongr : ∀ s ∈ uIcc t T,
          (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s) 5 = 0 := by
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        have hs0 : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
        rw [Dynamics.controlJacobian_def, hfderiv_YStar s hs0 _,
          toEuclideanLin_adjoint_eq_transpose, augJacobian_transpose_five]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    change P t 5 = -lam0 + _ at hPt
    linarith
  refine ⟨hPT, continuous_proj5_aux.comp_continuousOn hP_cont, ?_⟩
  intro t ht
  have hadj_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mp (hadj_ii t ht)
  have hrhs_ii : IntervalIntegrable
      (fun s ↦ adjointRHS p w (XStar s) lam0 (proj5 (P s))) volume t T := by
    have hrhs_eq : (fun s ↦ adjointRHS p w (XStar s) lam0 (proj5 (P s))) =
        fun s ↦ ∑ k : Fin 5, (adjointRHS p w (XStar s) lam0 (proj5 (P s)) k) •
          EuclideanSpace.single k (1 : ℝ) := by
      ext s k
      simp [EuclideanSpace.single, WithLp.ofLp_sum, Pi.smul_apply, Pi.single_apply]
    rw [hrhs_eq]
    refine IntervalIntegrable.sum (Finset.univ : Finset (Fin 5))
      (f := fun k : Fin 5 ↦ fun s ↦ (adjointRHS p w (XStar s) lam0 (proj5 (P s)) k) •
        EuclideanSpace.single k (1 : ℝ)) fun k _ ↦ ?_
    have hcomp : IntervalIntegrable
        (fun s ↦ (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)
          (Fin.castSucc k)) volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        ((EuclideanSpace.proj (Fin.castSucc k) :
          EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).integrable_comp hadj_on)
    have hcomp_k : IntervalIntegrable
        (fun s ↦ adjointRHS p w (XStar s) lam0 (proj5 (P s)) k) volume t T := by
      refine hcomp.neg.congr fun s hs ↦ ?_
      change -((Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)
        (Fin.castSucc k)) = _
      rw [uIoc_of_le ht.2] at hs
      have hs0 : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
      have hY_proj :
          proj5 (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek s) = XStar s := by
        rw [hYStar_eq hs0]; ext r; fin_cases r <;> rfl
      rw [Dynamics.controlJacobian_def, hfderiv_YStar s hs0 _,
        toEuclideanLin_adjoint_eq_transpose,
        augJacobian_transpose_castSucc p w _ (P s) (hP5 s hs0) k, hY_proj, neg_neg]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mp hcomp_k).smul_const _)
  ext k
  have hPk := congrFun (congrArg WithLp.ofLp (hp_sol t ht)) (Fin.castSucc k)
  rw [WithLp.ofLp_add, Pi.add_apply] at hPk
  have hcomm6 := (EuclideanSpace.proj (Fin.castSucc k) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).intervalIntegral_comp_comm (𝕜 := ℝ) (hadj_ii t ht)
  have hcomm5 := (EuclideanSpace.proj k :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).intervalIntegral_comp_comm (𝕜 := ℝ) hrhs_ii
  have hadj_k : ∀ s, proj5 (P s) k = P s (Fin.castSucc k) := fun s ↦ by fin_cases k <;> rfl
  dsimp only
  rw [WithLp.ofLp_sub, Pi.sub_apply, hadj_k t, hadj_k T]
  have h2_5 : (∫ s in t..T, adjointRHS p w (XStar s) lam0 (proj5 (P s))).ofLp k =
      ∫ s in t..T, adjointRHS p w (XStar s) lam0 (proj5 (P s)) k := hcomm5.symm
  have h2_6 : (∫ s in t..T,
      (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)).ofLp
        (Fin.castSucc k) =
      ∫ s in t..T,
        (Dynamics.controlJacobian hf_reg hT.le (augInit X₀) uStar_ek s).adjoint (P s)
          (Fin.castSucc k) := hcomm6.symm
  rw [h2_5]
  rw [h2_6] at hPk
  rw [hPk, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.2] at hs
  have hs0 : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
  have hY_proj :
      proj5 (Dynamics.controlTraj hf_reg hT.le (augInit X₀) uStar_ek s) = XStar s := by
    rw [hYStar_eq hs0]; ext r; fin_cases r <;> rfl
  rw [Dynamics.controlJacobian_def, hfderiv_YStar s hs0 _,
    toEuclideanLin_adjoint_eq_transpose,
    augJacobian_transpose_castSucc p w _ (P s) (hP5 s hs0) k, hY_proj]

end MayerRegularizationHelpers

end Papers.arxiv_2602_06178
