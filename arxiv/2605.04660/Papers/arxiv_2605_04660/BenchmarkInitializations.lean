module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2605_04660.EulerGoverning

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Benchmark Initializations, Shu Isentropic Vortex, and Dukowicz Impedance (Section 7)

Formalization of the benchmark initializations and verifications from Section 7 of Xiaoteng Zhang,
Xun Wang, Zhijun Shen, and Chao Yang, *A third-order multi-moment cell-centered Lagrangian scheme
for hydrodynamics with an accurate 2D nodal solver* (`main.tex`):
Shu isentropic vortex, Sod shock tube, Sedov point-source initialization, Saltzman initial mesh
map, triple-point Riemann problem, and Dukowicz-modified acoustic impedance.

## Main declarations

- **Sec. 7.1 (Shu isentropic vortex)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexTemp`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexDensity`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexVelocity`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexPressure`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexState`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexTemp_pos_benchmark`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortex_isentropic`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortexVelocity_div_free`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortex_steady_fderiv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isentropicVortex_steady_benchmark`.
- **Sec. 7.4–7.7 (Sod, Sedov, Saltzman, Triple-point, Dukowicz)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.sodLeftState`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sodRightState`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sod_benchmark_states`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sedovSourcePressure`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sedovSourcePressure_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sedovSourcePressure_totalEnergy`,
  `Papers.arxiv_2605_04660.LagrangianMCV.saltzmanMap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.saltzmanJacobian`,
  `Papers.arxiv_2605_04660.LagrangianMCV.saltzmanJacobianCLM`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hasFDerivAt_saltzmanMap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.saltzmanJacobian_det`,
  `Papers.arxiv_2605_04660.LagrangianMCV.saltzmanJacobian_det_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.triplePointState`,
  `Papers.arxiv_2605_04660.LagrangianMCV.triplePointState_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.dukowiczImpedance`,
  `Papers.arxiv_2605_04660.LagrangianMCV.dukowiczImpedance_pos_iff`,
  `Papers.arxiv_2605_04660.LagrangianMCV.dukowiczImpedance_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.dukowiczImpedance_pos_of_nonneg`.

## Source correspondence

- `main.tex`:
  - Section 7.1 (lines 1930–1969), Section 7.4 (lines 2123–2145), Section 7.5 (lines 2180–2195),
    Section 7.6 (lines 2258–2260), Section 7.7 (lines 2351–2365).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Filter
open scoped Matrix

private abbrev euclCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma norm_sq_e2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ### 1. Section 7.1: Isentropic Vortex (Shu 1997) -/

/-- Temperature profile of the steady Shu isentropic vortex:
`T(x) = 1 - ((γ - 1) * ε^2 / (8 * γ * π^2)) * exp (1 - ‖x‖^2)`. -/
def isentropicVortexTemp (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ((γ - 1) * ε ^ 2 / (8 * γ * Real.pi ^ 2)) * Real.exp (1 - ‖x‖ ^ 2)

/-- Density field `ρ(x) = T(x)^{1 / (γ - 1)}` of the isentropic vortex. -/
def isentropicVortexDensity (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (isentropicVortexTemp γ ε x) ^ (1 / (γ - 1))

/-- Divergence-free swirl velocity field
`v(x) = (ε / (2π)) * exp((1 - ‖x‖^2) / 2) * (-x₁, x₀)` of the isentropic vortex. -/
def isentropicVortexVelocity (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (ε / (2 * Real.pi) * Real.exp ((1 - ‖x‖ ^ 2) / 2)) • WithLp.toLp 2 ![-x 1, x 0]

/-- Pressure field `P(x) = T(x)^{γ / (γ - 1)}` of the isentropic vortex. -/
def isentropicVortexPressure (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (isentropicVortexTemp γ ε x) ^ (γ / (γ - 1))

/-- Conservative 2D Euler state of the isentropic vortex. -/
def isentropicVortexState (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  Euler2D.eulerConservative γ (isentropicVortexDensity γ ε x) (isentropicVortexVelocity ε x)
    (isentropicVortexPressure γ ε x)

theorem isentropicVortexTemp_def (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexTemp γ ε x =
      1 - ((γ - 1) * ε ^ 2 / (8 * γ * Real.pi ^ 2)) * Real.exp (1 - ‖x‖ ^ 2) := by rfl
theorem isentropicVortexDensity_def (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexDensity γ ε x = (isentropicVortexTemp γ ε x) ^ (1 / (γ - 1)) := by rfl
theorem isentropicVortexVelocity_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexVelocity ε x =
      (ε / (2 * Real.pi) * Real.exp ((1 - ‖x‖ ^ 2) / 2)) • WithLp.toLp 2 ![-x 1, x 0] := by rfl
theorem isentropicVortexPressure_def (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexPressure γ ε x = (isentropicVortexTemp γ ε x) ^ (γ / (γ - 1)) := by rfl
theorem isentropicVortexState_def (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexState γ ε x =
      Euler2D.eulerConservative γ (isentropicVortexDensity γ ε x) (isentropicVortexVelocity ε x)
        (isentropicVortexPressure γ ε x) := by rfl
@[simp, grind =] theorem isentropicVortexVelocity_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexVelocity ε x 0 =
      (ε / (2 * Real.pi) * Real.exp ((1 - ‖x‖ ^ 2) / 2)) * (-x 1) := by rfl
@[simp, grind =] theorem isentropicVortexVelocity_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexVelocity ε x 1 =
      (ε / (2 * Real.pi) * Real.exp ((1 - ‖x‖ ^ 2) / 2)) * x 0 := by rfl

/-- Positivity of `isentropicVortexTemp` everywhere on `ℝ^2` for `γ = 7 / 5` and `ε = 5`. -/
theorem isentropicVortexTemp_pos_benchmark (x : EuclideanSpace ℝ (Fin 2)) :
    0 < isentropicVortexTemp (7 / 5) 5 x := by
  rw [isentropicVortexTemp_def]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp3 : Real.exp (1 - ‖x‖ ^ 2) < 3 :=
    (Real.exp_le_exp.mpr (sub_le_self 1 (sq_nonneg ‖x‖))).trans_lt
      (Real.exp_one_lt_d9.trans (by norm_num))
  have hcoef : ((7 / 5 - 1 : ℝ) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2)) <
      ((7 / 5 - 1 : ℝ) * 5 ^ 2 / (8 * (7 / 5) * 3 ^ 2)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have hprod := mul_lt_mul hcoef hexp3.le (Real.exp_pos _) (by positivity)
  linarith

/-- Positivity of `isentropicVortexDensity` whenever `0 < isentropicVortexTemp γ ε x`. -/
theorem isentropicVortexDensity_pos {γ ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < isentropicVortexTemp γ ε x) : 0 < isentropicVortexDensity γ ε x :=
  Real.rpow_pos_of_pos hT _

/-- Positivity of `isentropicVortexPressure` whenever `0 < isentropicVortexTemp γ ε x`. -/
theorem isentropicVortexPressure_pos {γ ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < isentropicVortexTemp γ ε x) : 0 < isentropicVortexPressure γ ε x :=
  Real.rpow_pos_of_pos hT _

/-- Exact isentropy relation `P / ρ ^ γ = 1` for the isentropic vortex when
`0 < isentropicVortexTemp γ ε x`. -/
theorem isentropicVortex_isentropic (γ ε : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < isentropicVortexTemp γ ε x) :
    isentropicVortexPressure γ ε x / isentropicVortexDensity γ ε x ^ γ = 1 := by
  rw [isentropicVortexPressure_def, isentropicVortexDensity_def, ← Real.rpow_mul hT.le,
    show (1 / (γ - 1)) * γ = γ / (γ - 1) by ring]
  exact div_self (Real.rpow_pos_of_pos hT _).ne'

private lemma hasFDerivAt_norm_sq_e2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 * x 0) • euclCoordCLM 0 + (2 * x 1) • euclCoordCLM 1) x := by
  have h0 := (PiLp.hasFDerivAt_apply (p := (2 : ENNReal)) (𝕜 := ℝ)
    (E := fun _ : Fin 2 ↦ ℝ) x 0).pow 2
  have h1 := (PiLp.hasFDerivAt_apply (p := (2 : ENNReal)) (𝕜 := ℝ)
    (E := fun _ : Fin 2 ↦ ℝ) x 1).pow 2
  refine ((h0.add h1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · change ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2; exact norm_sq_e2 y
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      PiLp.proj_apply]; ring

private lemma hasFDerivAt_ivExpHalf (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ((1 - ‖y‖ ^ 2) / 2))
      ((-Real.exp ((1 - ‖x‖ ^ 2) / 2) * x 0) • euclCoordCLM 0 +
        (-Real.exp ((1 - ‖x‖ ^ 2) / 2) * x 1) • euclCoordCLM 1) x := by
  have hexp_arg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2)
      ((-x 0) • euclCoordCLM 0 + (-x 1) • euclCoordCLM 1) x := by
    refine (((hasFDerivAt_norm_sq_e2 x).const_sub 1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring) |>.congr_fderiv ?_
    ext v; simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  refine ((Real.hasDerivAt_exp ((1 - ‖x‖ ^ 2) / 2)).comp_hasFDerivAt x hexp_arg).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring

private def ivDvX (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let k := ε / (2 * Real.pi); let E := Real.exp ((1 - ‖x‖ ^ 2) / 2)
  (k * E * x 0 * x 1) • euclCoordCLM 0 + (k * E * (x 1 ^ 2 - 1)) • euclCoordCLM 1

private def ivDvY (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let k := ε / (2 * Real.pi); let E := Real.exp ((1 - ‖x‖ ^ 2) / 2)
  (k * E * (1 - x 0 ^ 2)) • euclCoordCLM 0 + (-k * E * x 0 * x 1) • euclCoordCLM 1

private lemma hasFDerivAt_isentropicVortexVelocity (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ isentropicVortexVelocity ε y 0) (ivDvX ε x) x ∧
      HasFDerivAt (fun y ↦ isentropicVortexVelocity ε y 1) (ivDvY ε x) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (euclCoordCLM 0) x :=
    PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (euclCoordCLM 1) x :=
    PiLp.hasFDerivAt_apply 2 x 1
  have hE := (hasFDerivAt_ivExpHalf x).const_mul (ε / (2 * Real.pi))
  refine ⟨?_, ?_⟩
  · refine ((hE.mul h1.neg).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [isentropicVortexVelocity_zero])).congr_fderiv ?_
    ext v; simp only [ivDvX, add_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply]; ring
  · refine ((hE.mul h0).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [isentropicVortexVelocity_one])).congr_fderiv ?_
    ext v; simp only [ivDvY, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring

/-- Exact divergence-free property `∂_x v_x + ∂_y v_y = 0` of the Shu isentropic vortex
velocity field. -/
theorem isentropicVortexVelocity_div_free (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ isentropicVortexVelocity ε y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ isentropicVortexVelocity ε y 1) x (EuclideanSpace.single 1 1) = 0 := by
  obtain ⟨hx, hy⟩ := hasFDerivAt_isentropicVortexVelocity ε x
  rw [hx.fderiv, hy.fderiv]
  simp only [ivDvX, ivDvY, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]; ring

private def ivDT (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let k := ε / (2 * Real.pi); let E := Real.exp ((1 - ‖x‖ ^ 2) / 2)
  (((γ - 1) / γ) * k ^ 2 * E ^ 2 * x 0) • euclCoordCLM 0 +
    (((γ - 1) / γ) * k ^ 2 * E ^ 2 * x 1) • euclCoordCLM 1

private def ivStateFDeriv (γ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 4 → ℝ) :=
  let T := isentropicVortexTemp γ ε x; let ρ := isentropicVortexDensity γ ε x
  let vx := isentropicVortexVelocity ε x 0; let vy := isentropicVortexVelocity ε x 1
  let dρ := ((1 / (γ - 1)) * T ^ (1 / (γ - 1) - 1)) • ivDT γ ε x
  let dP := ((γ / (γ - 1)) * ρ) • ivDT γ ε x
  let dU3 := (γ - 1)⁻¹ • dP + ((1 / 2) * (vx ^ 2 + vy ^ 2)) • dρ +
    (ρ * vx) • ivDvX ε x + (ρ * vy) • ivDvY ε x
  ContinuousLinearMap.pi ![dρ, (vx • dρ + ρ • ivDvX ε x), (vy • dρ + ρ • ivDvY ε x), dU3]

private lemma hasFDerivAt_isentropicVortexState {γ : ℝ} (hγ : 1 < γ) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hT : 0 < isentropicVortexTemp γ ε x) :
    HasFDerivAt (isentropicVortexState γ ε) (ivStateFDeriv γ ε x) x := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hE2 : ∀ y : EuclideanSpace ℝ (Fin 2),
      Real.exp (1 - ‖y‖ ^ 2) = Real.exp ((1 - ‖y‖ ^ 2) / 2) ^ 2 := fun y ↦ by
    rw [pow_two (Real.exp ((1 - ‖y‖ ^ 2) / 2)), ← Real.exp_add]; congr 1; ring
  have hT_deriv : HasFDerivAt (isentropicVortexTemp γ ε) (ivDT γ ε x) x := by
    have hE2_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 - ‖y‖ ^ 2))
        ((-2 * Real.exp ((1 - ‖x‖ ^ 2) / 2) ^ 2 * x 0) • euclCoordCLM 0 +
          (-2 * Real.exp ((1 - ‖x‖ ^ 2) / 2) ^ 2 * x 1) • euclCoordCLM 1) x := by
      refine (((hasFDerivAt_ivExpHalf x).pow 2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ hE2 y)).congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        PiLp.proj_apply]; ring
    refine ((hE2_d.const_mul ((γ - 1) * ε ^ 2 / (8 * γ * Real.pi ^ 2))).const_sub
      1).congr_fderiv ?_
    ext v; simp only [ivDT, neg_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    field_simp [hγ0, Real.pi_ne_zero]; ring
  have hρ_deriv : HasFDerivAt (isentropicVortexDensity γ ε)
      (((1 / (γ - 1)) * isentropicVortexTemp γ ε x ^ (1 / (γ - 1) - 1)) • ivDT γ ε x) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hT.ne')).comp_hasFDerivAt x
      hT_deriv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hP_deriv : HasFDerivAt (isentropicVortexPressure γ ε)
      (((γ / (γ - 1)) * isentropicVortexDensity γ ε x) • ivDT γ ε x) x := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl hT.ne')).comp_hasFDerivAt x
      hT_deriv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    rw [show γ / (γ - 1) - 1 = 1 / (γ - 1) by field_simp [hγ1]; ring]; rfl
  obtain ⟨hvx, hvy⟩ := hasFDerivAt_isentropicVortexVelocity ε x
  have hdU3 : HasFDerivAt (fun y ↦ isentropicVortexState γ ε y 3)
      ((γ - 1)⁻¹ • (((γ / (γ - 1)) * isentropicVortexDensity γ ε x) • ivDT γ ε x) +
        ((1 / 2) * (isentropicVortexVelocity ε x 0 ^ 2 + isentropicVortexVelocity ε x 1 ^ 2)) •
          (((1 / (γ - 1)) * isentropicVortexTemp γ ε x ^ (1 / (γ - 1) - 1)) • ivDT γ ε x) +
        (isentropicVortexDensity γ ε x * isentropicVortexVelocity ε x 0) • ivDvX ε x +
        (isentropicVortexDensity γ ε x * isentropicVortexVelocity ε x 1) • ivDvY ε x) x := by
    have hke := ((hρ_deriv.const_mul (1 / 2 : ℝ)).mul ((hvx.pow 2).add (hvy.pow 2)))
    have htot := (hP_deriv.const_mul (γ - 1)⁻¹).add hke
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.add_apply, Pi.mul_apply, isentropicVortexState_def,
        Euler2D.eulerConservative_three, norm_sq_e2]; ring
    · ext v; simp only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]; ring
  refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i
  · exact (hρ_deriv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [isentropicVortexState_def])).congr_fderiv (by ext v; simp [ivStateFDeriv])
  · exact ((hρ_deriv.mul hvx).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [isentropicVortexState_def])).congr_fderiv
      (by ext v; simp [ivStateFDeriv]; ring)
  · exact ((hρ_deriv.mul hvy).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [isentropicVortexState_def])).congr_fderiv
      (by ext v; simp [ivStateFDeriv]; ring)
  · exact hdU3.congr_fderiv (by ext v; simp [ivStateFDeriv])

/-- Pointwise steady 2D compressible Euler PDE satisfaction for the Shu isentropic vortex via
Fréchet derivatives along the coordinate basis vectors: `∂_x F(U) + ∂_y G(U) = 0`. -/
theorem isentropicVortex_steady_fderiv {γ : ℝ} (hγ : 1 < γ) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hT : 0 < isentropicVortexTemp γ ε x) :
    fderiv ℝ (fun y ↦ Euler2D.eulerFluxX γ (isentropicVortexState γ ε y)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ Euler2D.eulerFluxY γ (isentropicVortexState γ ε y)) x
        (EuclideanSpace.single 1 1) = 0 := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρpos : 0 < isentropicVortexDensity γ ε x := isentropicVortexDensity_pos hT
  have hU0 : isentropicVortexState γ ε x 0 ≠ 0 := by
    simp only [isentropicVortexState_def, Euler2D.eulerConservative_zero]; exact hρpos.ne'
  have hFx : HasFDerivAt (fun y ↦ Euler2D.eulerFluxX γ (isentropicVortexState γ ε y))
      ((Euler2D.eulerFluxJacobianX γ
        (isentropicVortexState γ ε x)).mulVecLin.toContinuousLinearMap.comp
          (ivStateFDeriv γ ε x)) x :=
    (Euler2D.hasFDerivAt_eulerFluxX γ hU0).comp x (hasFDerivAt_isentropicVortexState hγ ε hT)
  have hGy : HasFDerivAt (fun y ↦ Euler2D.eulerFluxY γ (isentropicVortexState γ ε y))
      ((Euler2D.eulerFluxJacobianY γ
        (isentropicVortexState γ ε x)).mulVecLin.toContinuousLinearMap.comp
          (ivStateFDeriv γ ε x)) x :=
    (Euler2D.hasFDerivAt_eulerFluxY γ hU0).comp x (hasFDerivAt_isentropicVortexState hγ ε hT)
  rw [hFx.fderiv, hGy.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]
  have hP := Euler2D.eulerPressure_eulerConservative hγ.ne' hρpos.ne'
    (isentropicVortexVelocity ε x) (isentropicVortexPressure γ ε x)
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.zero_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Euler2D.eulerFluxJacobianX_def,
      Euler2D.eulerFluxJacobianY_def, isentropicVortexState_def, Euler2D.eulerConservative_zero,
      Euler2D.eulerConservative_one, Euler2D.eulerConservative_two,
      Euler2D.eulerConservative_three, hP, ivStateFDeriv, ivDT, ivDvX, ivDvY,
      ContinuousLinearMap.pi_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, PiLp.single_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      isentropicVortexVelocity_zero, isentropicVortexVelocity_one, norm_sq_e2]
  · field_simp [hρpos.ne']; ring
  · field_simp [hγ0, hγ1, hρpos.ne']; ring
  · field_simp [hγ0, hγ1, hρpos.ne']; ring
  · field_simp [hγ0, hγ1, hρpos.ne']; ring

/-- Unconditional steady 2D Euler PDE satisfaction and isentropy of the Shu isentropic vortex at
the benchmark parameters `γ = 7 / 5` (`1.4`) and `ε = 5`. -/
theorem isentropicVortex_steady_benchmark (x : EuclideanSpace ℝ (Fin 2)) :
    isentropicVortexPressure (7 / 5) 5 x /
        isentropicVortexDensity (7 / 5) 5 x ^ (7 / 5 : ℝ) = 1 ∧
      fderiv ℝ (fun y ↦ Euler2D.eulerFluxX (7 / 5) (isentropicVortexState (7 / 5) 5 y)) x
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ Euler2D.eulerFluxY (7 / 5) (isentropicVortexState (7 / 5) 5 y)) x
          (EuclideanSpace.single 1 1) = 0 :=
  ⟨isentropicVortex_isentropic (7 / 5) 5 (isentropicVortexTemp_pos_benchmark x),
    isentropicVortex_steady_fderiv (by norm_num) 5 (isentropicVortexTemp_pos_benchmark x)⟩

/-! ### 2. Section 7.4–7.7: Sod, Sedov, Saltzman Mesh Map, Triple-Point, and Dukowicz -/

/-- Left initial conservative state for the Sod shock-tube problem
(`ρ_L = 1, v_L = 0, P_L = 1`). -/
def sodLeftState (γ : ℝ) : Fin 4 → ℝ := Euler2D.eulerConservative γ 1 0 1

/-- Right initial conservative state for the Sod shock-tube problem
(`ρ_R = 1 / 8, v_R = 0, P_R = 1 / 10`). -/
def sodRightState (γ : ℝ) : Fin 4 → ℝ := Euler2D.eulerConservative γ (1 / 8) 0 (1 / 10)
theorem sodLeftState_def (γ : ℝ) : sodLeftState γ = Euler2D.eulerConservative γ 1 0 1 := by rfl
theorem sodRightState_def (γ : ℝ) :
    sodRightState γ = Euler2D.eulerConservative γ (1 / 8) 0 (1 / 10) := by rfl

/-- Primitive-variable verification of the Sod benchmark initial states at `γ = 7 / 5`. -/
theorem sod_benchmark_states :
    Euler2D.eulerDensity (sodLeftState (7 / 5)) = 1 ∧
      Euler2D.eulerVelocity (sodLeftState (7 / 5)) = 0 ∧
      Euler2D.eulerPressure (7 / 5) (sodLeftState (7 / 5)) = 1 ∧
      Euler2D.eulerDensity (sodRightState (7 / 5)) = 1 / 8 ∧
      Euler2D.eulerVelocity (sodRightState (7 / 5)) = 0 ∧
      Euler2D.eulerPressure (7 / 5) (sodRightState (7 / 5)) = 1 / 10 := by
  refine ⟨by simp [sodLeftState_def, Euler2D.eulerDensity_def], ?_, ?_,
    by simp [sodRightState_def, Euler2D.eulerDensity_def], ?_, ?_⟩
  · simpa [sodLeftState_def] using
      Euler2D.eulerVelocity_eulerConservative (7 / 5) one_ne_zero 0 1
  · simpa [sodLeftState_def] using
      Euler2D.eulerPressure_eulerConservative (by norm_num) one_ne_zero 0 1
  · simpa [sodRightState_def] using
      Euler2D.eulerVelocity_eulerConservative (7 / 5) (by norm_num : (1 / 8 : ℝ) ≠ 0) 0 (1 / 10)
  · simpa [sodRightState_def] using
      Euler2D.eulerPressure_eulerConservative (by norm_num) (by norm_num : (1 / 8 : ℝ) ≠ 0) 0
        (1 / 10)

/-- Sedov blast point-source cell pressure `P₀ = (γ - 1) * ρ₀ * (E₀ / vol)`. -/
def sedovSourcePressure (γ ρ₀ E₀ vol : ℝ) : ℝ := (γ - 1) * ρ₀ * (E₀ / vol)
theorem sedovSourcePressure_def (γ ρ₀ E₀ vol : ℝ) :
    sedovSourcePressure γ ρ₀ E₀ vol = (γ - 1) * ρ₀ * (E₀ / vol) := by rfl

/-- Positivity of `sedovSourcePressure` under `1 < γ`, `0 < ρ₀`, `0 < E₀`, and `0 < vol`. -/
theorem sedovSourcePressure_pos {γ ρ₀ E₀ vol : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ₀) (hE : 0 < E₀)
    (hvol : 0 < vol) : 0 < sedovSourcePressure γ ρ₀ E₀ vol :=
  mul_pos (mul_pos (sub_pos.mpr hγ) hρ) (div_pos hE hvol)

/-- Total cell internal energy identity in the Sedov source cell: `vol * e = E₀` (so at
`ρ₀ = 1`, `vol * ρ₀ * e = E₀`, matching `P₀ = (γ - 1) * ρ₀ * E₀ / vol`). -/
theorem sedovSourcePressure_totalEnergy {γ ρ₀ E₀ vol : ℝ} (hγ : γ ≠ 1) (hρ : ρ₀ ≠ 0)
    (hvol : vol ≠ 0) :
    vol * Euler2D.eulerInternalEnergy
        (Euler2D.eulerConservative γ ρ₀ 0 (sedovSourcePressure γ ρ₀ E₀ vol)) = E₀ := by
  have hP := Euler2D.eulerPressure_eulerConservative hγ hρ 0 (sedovSourcePressure γ ρ₀ E₀ vol)
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have he : Euler2D.eulerInternalEnergy
      (Euler2D.eulerConservative γ ρ₀ 0 (sedovSourcePressure γ ρ₀ E₀ vol)) = E₀ / vol := by
    have hPdef : Euler2D.eulerPressure γ
        (Euler2D.eulerConservative γ ρ₀ 0 (sedovSourcePressure γ ρ₀ E₀ vol)) =
        (γ - 1) * ρ₀ * Euler2D.eulerInternalEnergy
          (Euler2D.eulerConservative γ ρ₀ 0 (sedovSourcePressure γ ρ₀ E₀ vol)) := by
      rw [Euler2D.eulerPressure_def, Euler2D.eulerConservative_zero]
    have hmul : (γ - 1) * ρ₀ * Euler2D.eulerInternalEnergy
        (Euler2D.eulerConservative γ ρ₀ 0 (sedovSourcePressure γ ρ₀ E₀ vol)) =
        sedovSourcePressure γ ρ₀ E₀ vol := hPdef ▸ hP
    rw [sedovSourcePressure_def] at hmul
    exact mul_left_cancel₀ (mul_ne_zero hγ1 hρ) hmul
  rw [he]; field_simp [hvol]

/-- Saltzman initial misaligned mesh mapping `φ(x, y) = (x + (0.1 - y) * sin(π x), y)`. -/
def saltzmanMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + ((1 / 10 : ℝ) - x 1) * Real.sin (Real.pi * x 0), x 1]
theorem saltzmanMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    saltzmanMap x =
      WithLp.toLp 2 ![x 0 + ((1 / 10 : ℝ) - x 1) * Real.sin (Real.pi * x 0), x 1] := by rfl
@[simp, grind =] theorem saltzmanMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    saltzmanMap x 0 = x 0 + ((1 / 10 : ℝ) - x 1) * Real.sin (Real.pi * x 0) := by rfl
@[simp, grind =] theorem saltzmanMap_one (x : EuclideanSpace ℝ (Fin 2)) :
    saltzmanMap x 1 = x 1 := by rfl

/-- Jacobian matrix `∂φ / ∂(x, y)` of the Saltzman initial mesh map. -/
def saltzmanJacobian (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![ ![1 + ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0),
        -Real.sin (Real.pi * x 0)], ![0, 1] ]
theorem saltzmanJacobian_def (x : EuclideanSpace ℝ (Fin 2)) :
    saltzmanJacobian x = Matrix.of
      ![ ![1 + ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0),
          -Real.sin (Real.pi * x 0)], ![0, 1] ] := by rfl

/-- Continuous linear map induced by `saltzmanJacobian x` on `EuclideanSpace ℝ (Fin 2)`. -/
def saltzmanJacobianCLM (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2 ((saltzmanJacobian x).mulVec v.ofLp)
    map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun a v ↦ by ext i; simp [Matrix.mulVec_smul]
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (continuous_const.mul ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).add
        (continuous_const.mul ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))) }

/-- Fréchet differentiability of `saltzmanMap` with derivative `saltzmanJacobianCLM`. -/
theorem hasFDerivAt_saltzmanMap (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt saltzmanMap (saltzmanJacobianCLM x) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (euclCoordCLM 0) x :=
    PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (euclCoordCLM 1) x :=
    PiLp.hasFDerivAt_apply 2 x 1
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y 0))
      ((Real.pi * Real.cos (Real.pi * x 0)) • euclCoordCLM 0) x := by
    refine ((Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x
      (h0.const_mul Real.pi)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  have htop : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 0 + ((1 / 10 : ℝ) - y 1) * Real.sin (Real.pi * y 0))
      ((1 + ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0)) • euclCoordCLM 0 +
        (-Real.sin (Real.pi * x 0)) • euclCoordCLM 1) x := by
    refine (h0.add (((hasFDerivAt_const (1 / 10 : ℝ) x).sub h1).mul hsin)).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, Pi.sub_apply, zero_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply]; ring
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ![saltzmanMap y 0, saltzmanMap y 1])
      (ContinuousLinearMap.pi
        ![(1 + ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0)) • euclCoordCLM 0 +
            (-Real.sin (Real.pi * x 0)) • euclCoordCLM 1,
          euclCoordCLM 1]) x := by
    refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i <;> assumption
  have htoLp : HasFDerivAt (WithLp.toLp (p := (2 : ENNReal)) : (Fin 2 → ℝ) → _)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
      ![saltzmanMap x 0, saltzmanMap x 1] := PiLp.hasFDerivAt_toLp 2 _
  refine (htoLp.comp x hpi).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ext i; fin_cases i <;> rfl) |>.congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [saltzmanJacobianCLM, saltzmanJacobian_def, dotProduct, Fin.sum_univ_two]

/-- Closed-form Jacobian determinant of `saltzmanMap`. -/
theorem saltzmanJacobian_det (x : EuclideanSpace ℝ (Fin 2)) :
    (saltzmanJacobian x).det =
      1 + ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0) := by
  rw [saltzmanJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Strict positivity of the Saltzman Jacobian determinant across the strip `0 ≤ y ≤ 0.1`. -/
theorem saltzmanJacobian_det_pos {x : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 ≤ x 1)
    (hy1 : x 1 ≤ 1 / 10) : 0 < (saltzmanJacobian x).det := by
  rw [saltzmanJacobian_det]
  have hc : 0 ≤ (1 / 10 : ℝ) - x 1 := sub_nonneg.mpr hy1
  have h1 : ((1 / 10 : ℝ) - x 1) * Real.pi ≤ (1 / 10 : ℝ) * 4 :=
    mul_le_mul (by linarith) Real.pi_lt_four.le Real.pi_pos.le (by norm_num)
  have h3 : -(((1 / 10 : ℝ) - x 1) * Real.pi) ≤
      ((1 / 10 : ℝ) - x 1) * Real.pi * Real.cos (Real.pi * x 0) := by
    have hmul := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * x 0))
      (mul_nonneg hc Real.pi_pos.le)
    linarith
  linarith

/-- Three-region initial conservative state for the triple-point 2D Riemann problem on
`[0, 7] × [0, 3]` (`x ≤ 1`, `1 < x` & `y ≤ 3/2`, `1 < x` & `3/2 < y`). -/
def triplePointState (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  if x 0 ≤ 1 then Euler2D.eulerConservative γ 1 0 1
  else if x 1 ≤ 3 / 2 then Euler2D.eulerConservative γ 1 0 (1 / 10)
  else Euler2D.eulerConservative γ (1 / 10) 0 (1 / 10)
theorem triplePointState_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePointState γ x =
      if x 0 ≤ 1 then Euler2D.eulerConservative γ 1 0 1
      else if x 1 ≤ 3 / 2 then Euler2D.eulerConservative γ 1 0 (1 / 10)
      else Euler2D.eulerConservative γ (1 / 10) 0 (1 / 10) := by rfl
theorem triplePointState_region1 (γ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≤ 1) :
    triplePointState γ x = Euler2D.eulerConservative γ 1 0 1 := by simp [triplePointState_def, hx]
theorem triplePointState_region2 (γ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 < x 0)
    (hy : x 1 ≤ 3 / 2) :
    triplePointState γ x = Euler2D.eulerConservative γ 1 0 (1 / 10) := by
  simp [triplePointState_def, hx.not_ge, hy]
theorem triplePointState_region3 (γ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 < x 0)
    (hy : 3 / 2 < x 1) :
    triplePointState γ x = Euler2D.eulerConservative γ (1 / 10) 0 (1 / 10) := by
  simp [triplePointState_def, hx.not_ge, hy.not_ge]

/-- Positivity of density and pressure everywhere in `triplePointState` when `γ ≠ 1`. -/
theorem triplePointState_pos {γ : ℝ} (hγ : γ ≠ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < Euler2D.eulerDensity (triplePointState γ x) ∧
      0 < Euler2D.eulerPressure γ (triplePointState γ x) := by
  by_cases hx : x 0 ≤ 1
  · rw [triplePointState_region1 γ hx, Euler2D.eulerDensity_eulerConservative,
      Euler2D.eulerPressure_eulerConservative hγ one_ne_zero]; norm_num
  · have hx1 : 1 < x 0 := lt_of_not_ge hx
    by_cases hy : x 1 ≤ 3 / 2
    · rw [triplePointState_region2 γ hx1 hy, Euler2D.eulerDensity_eulerConservative,
        Euler2D.eulerPressure_eulerConservative hγ one_ne_zero]; norm_num
    · rw [triplePointState_region3 γ hx1 (lt_of_not_ge hy),
        Euler2D.eulerDensity_eulerConservative,
        Euler2D.eulerPressure_eulerConservative hγ (by norm_num)]; norm_num

/-- Dukowicz-modified acoustic impedance (Sec. 7.7):
`α_pt = ρ * (soundSpeed γ ρ P + β * ((γ + 1) / 2) * ⟨v_tilde - v, n⟩)`. -/
def dukowiczImpedance (γ β ρ P : ℝ) (v v_tilde n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ * (Euler2D.soundSpeed γ ρ P + β * ((γ + 1) / 2) * inner ℝ (v_tilde - v) n)
theorem dukowiczImpedance_def (γ β ρ P : ℝ) (v v_tilde n : EuclideanSpace ℝ (Fin 2)) :
    dukowiczImpedance γ β ρ P v v_tilde n =
      ρ * (Euler2D.soundSpeed γ ρ P + β * ((γ + 1) / 2) * inner ℝ (v_tilde - v) n) := by rfl
@[simp, grind =] theorem dukowiczImpedance_zero_beta (γ ρ P : ℝ)
    (v v_tilde n : EuclideanSpace ℝ (Fin 2)) :
    dukowiczImpedance γ 0 ρ P v v_tilde n = Euler2D.acousticImpedance γ ρ P := by
  simp [dukowiczImpedance_def, Euler2D.acousticImpedance_def]

/-- Sharp positivity equivalence for `dukowiczImpedance` when `0 < ρ`. -/
theorem dukowiczImpedance_pos_iff (γ β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (P : ℝ)
    (v v_tilde n : EuclideanSpace ℝ (Fin 2)) :
    0 < dukowiczImpedance γ β ρ P v v_tilde n ↔
      -Euler2D.soundSpeed γ ρ P < β * ((γ + 1) / 2) * inner ℝ (v_tilde - v) n := by
  rw [dukowiczImpedance_def, mul_pos_iff_of_pos_left hρ, neg_lt_iff_pos_add']

/-- Positivity of `dukowiczImpedance` under positive density and wave-speed positivity guard
`-c < β * ((γ + 1) / 2) * ⟨v_tilde - v, n⟩`. -/
theorem dukowiczImpedance_pos (γ β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (P : ℝ)
    (v v_tilde n : EuclideanSpace ℝ (Fin 2))
    (hguard : -Euler2D.soundSpeed γ ρ P < β * ((γ + 1) / 2) * inner ℝ (v_tilde - v) n) :
    0 < dukowiczImpedance γ β ρ P v v_tilde n :=
  (dukowiczImpedance_pos_iff γ β hρ P v v_tilde n).mpr hguard

/-- Positivity and lower bound `Euler2D.acousticImpedance γ ρ P ≤ dukowiczImpedance ...` for
nonnegative `β`, `0 < γ`, `0 < ρ`, `0 < P`, and nonnegative normal velocity jump. -/
theorem dukowiczImpedance_pos_of_nonneg {γ β ρ P : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hρ : 0 < ρ) (hP : 0 < P) {v v_tilde n : EuclideanSpace ℝ (Fin 2)}
    (hn : 0 ≤ inner ℝ (v_tilde - v) n) :
    0 < dukowiczImpedance γ β ρ P v v_tilde n ∧
      Euler2D.acousticImpedance γ ρ P ≤ dukowiczImpedance γ β ρ P v v_tilde n := by
  have hc : 0 < Euler2D.soundSpeed γ ρ P := Euler2D.soundSpeed_pos γ ρ P hγ hρ hP
  have hterm : 0 ≤ β * ((γ + 1) / 2) * inner ℝ (v_tilde - v) n :=
    mul_nonneg (mul_nonneg hβ (by linarith)) hn
  refine ⟨dukowiczImpedance_pos γ β hρ P v v_tilde n (by linarith), ?_⟩
  rw [dukowiczImpedance_def, Euler2D.acousticImpedance_def]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hterm) hρ.le

end LagrangianMCV

end Papers.arxiv_2605_04660

end
