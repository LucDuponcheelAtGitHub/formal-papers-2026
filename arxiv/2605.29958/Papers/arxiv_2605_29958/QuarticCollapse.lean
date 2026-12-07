module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Quartic Collapse (`k = 4`): Matched-Asymptotic Theory

This module formalizes the matched-asymptotic collapse analysis for `k = 4` cooperative
lattice Brownian bees (`arXiv:2605.29958v2`, Sec. 3.5.1):

1. **Exact outer-region PDE** (`outerRescaledDensity`, `exact_outer_pde_iff`): transforming
   `u(x, t) = ε⁻¹ A(x / ε, ε)` with `ε = L(t)` and `μ = -ε^2 L'(t)` turns `u_t = D u_xx + λ u^4`
   into `μ (A + y A_y) - μ ε A_ε = λ A^4 + ε D A_yy`.
2. **Hypergeometric shape integral** (`outerShapeIntegral`): positivity on `(-1, ∞)` and exact
   evaluation `I(r) = ∫_0^1 (1 + r y^3)^(-1/3) dy = ₂F₁(1/3, 1/3; 4/3; -r)` via Pfaff's
   analytic continuation (`Real.ordinaryHypergeometricPfaff`) for `-1 / 2 < r` and the direct
   hypergeometric series on `(-1, 1)`.
3. **Leading-order outer family and classification** (`outerLeadingProfile`, `outerCollapseRate`,
   `eq_outerLeadingProfile_of_ode`): regularity, boundary slope `F₀'(0) = 0`, unit-half-line mass,
   ODE verification `μ₀ (y F₀)' = λ F₀^4`, and complete uniqueness/classification of positive
   solutions on `[0, 1]`.
4. **Collapse scaling laws** (`collapse_halfWidth_eq`, `collapse_peak_density_eq`): integrating
   `-L^2 L' = μ₀` to `L(t) = (3 μ₀ (T - t))^(1/3)` and deriving the `r`-independent peak scaling
   `u(0, t)^(-3) = 3 λ (T - t)`.
5. **Boundary-layer ODE, rescaling, and overlap matching** (`boundaryLayerProfile`,
   `boundaryLayerDensity`, `eq_boundaryLayerProfile_of_ode`, `exact_boundaryLayer_pde_iff`,
   `tendsto_outer_sub_boundaryLayer_overlap`): exact rescaled boundary-layer PDE isolating the
   leading diffusive-advective balance `D H₀'' + μ₀ H₀' = 0` from the `O(ε)` reaction term, unique
   exponential profile `H₀(z) = F_b (1 - exp(-μ₀ z / D))`, and matching in `L^2 ≪ L - x ≪ L`.

## Source correspondence

* Sec. 3.5.1 (`eq:k4_outer_def`--`eq:k4_composite_BL`) of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Exact outer-region PDE (`eq:k4_outer_def`, `eq:k4_outer_exact`) -/

/-- Outer-region density ansatz `u(x, t) = L(t)⁻¹ * A(x / L(t), L(t))` (`eq:k4_outer_def`). -/
noncomputable def outerRescaledDensity (A : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (L t)⁻¹ * A (x / L t) (L t)

theorem outerRescaledDensity_def (A : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    outerRescaledDensity A L x t = (L t)⁻¹ * A (x / L t) (L t) := by rfl

@[simp]
theorem outerRescaledDensity_apply (A : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    outerRescaledDensity A L x t = (L t)⁻¹ * A (x / L t) (L t) := by rfl

private lemma hasDerivAt_uncurry_comp {A : ℝ → ℝ → ℝ} {y ε dy dε Ay Aε t : ℝ}
    {f g : ℝ → ℝ} (hf : HasDerivAt f dy t) (hg : HasDerivAt g dε t)
    (hft : f t = y) (hgt : g t = ε)
    (hA : DifferentiableAt ℝ (Function.uncurry A) (y, ε))
    (hAy : HasDerivAt (fun z ↦ A z ε) Ay y)
    (hAε : HasDerivAt (fun e ↦ A y e) Aε ε) :
    HasDerivAt (fun s ↦ A (f s) (g s)) (dy * Ay + dε * Aε) t := by
  have hL : HasFDerivAt (Function.uncurry A) (fderiv ℝ (Function.uncurry A) (y, ε)) (y, ε) :=
    hA.hasFDerivAt
  have h1 : HasDerivAt (fun z ↦ Function.uncurry A (z, ε))
      (fderiv ℝ (Function.uncurry A) (y, ε) (1, 0)) y :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (f := fun z : ℝ ↦ (z, ε))
      y hL ((hasDerivAt_id' y).prodMk (hasDerivAt_const y ε))
  have h2 : HasDerivAt (fun e ↦ Function.uncurry A (y, e))
      (fderiv ℝ (Function.uncurry A) (y, ε) (0, 1)) ε :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (f := fun e : ℝ ↦ (y, e))
      ε hL ((hasDerivAt_const ε y).prodMk (hasDerivAt_id' ε))
  have hAy_eq : fderiv ℝ (Function.uncurry A) (y, ε) (1, 0) = Ay := h1.unique hAy
  have hAε_eq : fderiv ℝ (Function.uncurry A) (y, ε) (0, 1) = Aε := h2.unique hAε
  have hL' : HasFDerivAt (Function.uncurry A)
      (fderiv ℝ (Function.uncurry A) (y, ε)) (f t, g t) := by
    rwa [hft, hgt]
  have hcomp : HasDerivAt (fun s ↦ Function.uncurry A (f s, g s))
      (fderiv ℝ (Function.uncurry A) (y, ε) (dy, dε)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry A) (f := fun s ↦ (f s, g s))
      t hL' (hf.prodMk hg)
  have hlin : fderiv ℝ (Function.uncurry A) (y, ε) (dy, dε) = dy * Ay + dε * Aε := by
    have hpair : (dy, dε) = dy • (1, (0 : ℝ)) + dε • ((0 : ℝ), 1) := by ext <;> simp
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hAy_eq, hAε_eq]
  simpa [Function.uncurry, hlin] using hcomp

private lemma deriv_comp_mul_left_real (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ f (c * y)) x = c * deriv f (c * x) := by
  simpa [Function.comp_def, smul_eq_mul] using deriv_comp_mul_left c f x

/-- Time derivative of `outerRescaledDensity` in terms of `μ = -(L t)^2 * dL`. -/
theorem hasDerivAt_outerRescaledDensity {A : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x t dL Ay Aε : ℝ} (hL_pos : 0 < L t) (hL : HasDerivAt L dL t)
    (hA : DifferentiableAt ℝ (Function.uncurry A) (x / L t, L t))
    (hAy : HasDerivAt (fun z ↦ A z (L t)) Ay (x / L t))
    (hAε : HasDerivAt (fun e ↦ A (x / L t) e) Aε (L t)) :
    let ε := L t
    let y := x / ε
    let μ := -ε ^ 2 * dL
    HasDerivAt (fun s ↦ outerRescaledDensity A L x s)
      ((μ * (A y ε + y * Ay) - μ * ε * Aε) / ε ^ 4) t := by
  intro ε y μ
  have hε : ε ≠ 0 := hL_pos.ne'
  have hinv : HasDerivAt (fun s ↦ (L s)⁻¹) (-dL / ε ^ 2) t := hL.inv hε
  have hy_deriv : HasDerivAt (fun s ↦ x / L s) (-x * dL / ε ^ 2) t := by
    refine ((hasDerivAt_const t x).div hL hε).congr_deriv ?_
    change (0 * L t - x * dL) / (L t) ^ 2 = -x * dL / ε ^ 2
    ring
  have hA_comp : HasDerivAt (fun s ↦ A (x / L s) (L s))
      ((-x * dL / ε ^ 2) * Ay + dL * Aε) t :=
    hasDerivAt_uncurry_comp hy_deriv hL rfl rfl hA hAy hAε
  refine (hinv.mul hA_comp).congr_deriv ?_
  change (-dL / ε ^ 2) * A y ε + ε⁻¹ * ((-x * dL / ε ^ 2) * Ay + dL * Aε) =
    (μ * (A y ε + y * Ay) - μ * ε * Aε) / ε ^ 4
  dsimp only [μ, y, ε]
  field_simp
  ring

/-- Second spatial derivative of `outerRescaledDensity` at fixed `t`. -/
theorem deriv_deriv_outerRescaledDensity (A : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    deriv (deriv (fun w ↦ outerRescaledDensity A L w t)) x =
      deriv (deriv (fun z ↦ A z (L t))) (x / L t) / (L t) ^ 3 := by
  have h1 : ∀ w, deriv (fun z ↦ outerRescaledDensity A L z t) w =
      (L t)⁻¹ ^ 2 * deriv (fun z ↦ A z (L t)) ((L t)⁻¹ * w) := by
    intro w
    simp only [outerRescaledDensity_apply, div_eq_inv_mul]
    rw [deriv_const_mul_field, deriv_comp_mul_left_real (fun z ↦ A z (L t)) (L t)⁻¹ w]
    ring
  have hfun : deriv (fun z ↦ outerRescaledDensity A L z t) =
      fun w ↦ (L t)⁻¹ ^ 2 * deriv (fun z ↦ A z (L t)) ((L t)⁻¹ * w) := funext h1
  rw [hfun, deriv_const_mul_field,
    deriv_comp_mul_left_real (deriv (fun z ↦ A z (L t))) (L t)⁻¹ x]
  simp only [div_eq_inv_mul]
  ring

/-- **Exact outer-region PDE equivalence** (`eq:k4_outer_exact`):
`u_t - D u_{xx} - λ u^4 = 0` holds iff `μ (A + y A_y) - μ ε A_ε = λ A^4 + ε D A_{yy}`,
where `ε = L(t)`, `y = x / ε`, and `μ = -ε^2 L'(t)`. -/
theorem exact_outer_pde_iff {A : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {D lam x t dL Ay Aε Ayy : ℝ}
    (hL_pos : 0 < L t) (hL : HasDerivAt L dL t)
    (hA : DifferentiableAt ℝ (Function.uncurry A) (x / L t, L t))
    (hAy : HasDerivAt (fun z ↦ A z (L t)) Ay (x / L t))
    (hAε : HasDerivAt (fun e ↦ A (x / L t) e) Aε (L t))
    (hAyy : HasDerivAt (fun z ↦ deriv (fun w ↦ A w (L t)) z) Ayy (x / L t)) :
    HasDerivAt (fun s ↦ outerRescaledDensity A L x s)
      (D * deriv (deriv (fun w ↦ outerRescaledDensity A L w t)) x +
        lam * (outerRescaledDensity A L x t) ^ 4) t ↔
      (-(L t) ^ 2 * dL) * (A (x / L t) (L t) + (x / L t) * Ay) -
        (-(L t) ^ 2 * dL) * L t * Aε =
        lam * (A (x / L t) (L t)) ^ 4 + L t * D * Ayy := by
  set ε := L t
  set y := x / ε
  set μ := -ε ^ 2 * dL
  have hε : ε ≠ 0 := hL_pos.ne'
  have hut := hasDerivAt_outerRescaledDensity hL_pos hL hA hAy hAε
  have huxx : deriv (deriv (fun w ↦ outerRescaledDensity A L w t)) x = Ayy / ε ^ 3 := by
    rw [deriv_deriv_outerRescaledDensity A L x t, hAyy.deriv]
  have hrhs : D * deriv (deriv (fun w ↦ outerRescaledDensity A L w t)) x +
      lam * (outerRescaledDensity A L x t) ^ 4 =
      (lam * (A y ε) ^ 4 + ε * D * Ayy) / ε ^ 4 := by
    rw [huxx, outerRescaledDensity_apply]
    change D * (Ayy / ε ^ 3) + lam * (ε⁻¹ * A y ε) ^ 4 = _
    field_simp
    ring
  rw [hrhs]
  constructor
  · intro hpde
    exact (div_left_inj₀ (pow_ne_zero 4 hε)).mp (hut.unique hpde)
  · intro houter
    change (μ * (A y ε + y * Ay) - μ * ε * Aε) = lam * (A y ε) ^ 4 + ε * D * Ayy at houter
    have heq : (μ * (A y ε + y * Ay) - μ * ε * Aε) / ε ^ 4 =
        (lam * (A y ε) ^ 4 + ε * D * Ayy) / ε ^ 4 := by rw [houter]
    exact heq ▸ hut

/-! ### 2. Hypergeometric Integral `I(r)` (`eq:k4_I_r`) -/

/-- Shape integral `I(r) = ∫_0^1 (1 + r y^3)^(-1/3) dy` (`eq:k4_I_r`). -/
noncomputable def outerShapeIntegral (r : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))

theorem outerShapeIntegral_def (r : ℝ) :
    outerShapeIntegral r = ∫ y in (0 : ℝ)..1, (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by rfl

@[simp]
theorem outerShapeIntegral_zero : outerShapeIntegral 0 = 1 := by
  simp [outerShapeIntegral_def]

private lemma one_add_mul_cube_pos {r y : ℝ} (hr : -1 < r) (hy : y ∈ Icc 0 1) :
    0 < 1 + r * y ^ 3 := by
  have hy3_nonneg : 0 ≤ y ^ 3 := pow_nonneg hy.1 3
  have hy3_le : y ^ 3 ≤ 1 := pow_le_one₀ hy.1 hy.2
  rcases le_or_gt 0 r with hr0 | hr0
  · linarith [mul_nonneg hr0 hy3_nonneg]
  · nlinarith

/-- Positivity of `I(r)` for all `r > -1` (in particular `r ≥ 0`). -/
theorem outerShapeIntegral_pos {r : ℝ} (hr : -1 < r) : 0 < outerShapeIntegral r := by
  rw [outerShapeIntegral_def]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
  · refine ContinuousOn.rpow_const ?_ fun y hy ↦ Or.inl (one_add_mul_cube_pos hr hy).ne'
    exact continuousOn_const.add (continuousOn_const.mul (continuous_pow 3).continuousOn)
  · intro y hy
    exact Real.rpow_nonneg (one_add_mul_cube_pos hr (Ioc_subset_Icc_self hy)).le _
  · simp

private lemma gamma_four_thirds_div_one_third :
    Real.Gamma (4 / 3 : ℝ) / Real.Gamma (1 / 3 : ℝ) = 1 / 3 := by
  have h43 : (4 / 3 : ℝ) = 1 / 3 + 1 := by ring
  have hG : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [h43, Real.Gamma_add_one (by norm_num)]
  field_simp

private lemma integrableOn_rpow_mul_cont {s : ℝ} (hs : -1 < s) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun t ↦ t ^ s * g t) (Icc 0 1) := by
  have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ s) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hs)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hint_on.mul_bdd (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

private lemma integrableOn_one_sub_rpow_mul_cont {s : ℝ} (hs : -1 < s) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun u ↦ (1 - u) ^ s * g u) (Icc 0 1) := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ s) volume 0 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' hs (a := 0) (b := 1)).comp_sub_left
      1).symm
  have hint_on : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ s) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hint_on.mul_bdd (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

private lemma integrableOn_Icc_of_ae_continuous {f_lhs f_rhs : ℝ → ℝ}
    (hcont : ContinuousOn f_rhs (Icc 0 1))
    (heq : ∀ y ∈ Ioc (0 : ℝ) 1, f_lhs y = f_rhs y) :
    IntegrableOn f_lhs (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  refine hcont.integrableOn_Icc.congr_fun_ae ?_
  have hne : ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)), y ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne 0] with y hy _ using hy
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with y hy hy0
  exact (heq y ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2⟩).symm

/-- Exact Pfaff-continued hypergeometric representation of `I(r)` (`eq:k4_I_r`) for all
`r > -1 / 2` (in particular all `r ≥ 0`):
`I(r) = Real.ordinaryHypergeometricPfaff (1 / 3) (1 / 3) (4 / 3) (-r)`. -/
theorem outerShapeIntegral_eq_ordinaryHypergeometricPfaff {r : ℝ} (hr : -(1 / 2 : ℝ) < r) :
    outerShapeIntegral r = Real.ordinaryHypergeometricPfaff (1 / 3) (1 / 3) (4 / 3) (-r) := by
  have hr_gt : -1 < r := by linarith
  have h1r : 0 < 1 + r := by linarith
  set z : ℝ := r / (1 + r)
  have hz_abs : |z| < 1 := by
    rw [abs_div, abs_of_pos h1r, div_lt_one h1r, abs_lt]
    constructor <;> linarith
  have hz_bound : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - z * u := by
    intro u hu
    have hzu : |z * u| < 1 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (abs_nonneg z) hu.2).trans_lt hz_abs
    linarith [(abs_lt.mp hzu).2]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (a := 1) (1 / 3 : ℝ)
    (c := 4 / 3) (x := z) one_pos (by norm_num) hz_abs
  have hEuler_simp :
      ordinaryHypergeometric (1 : ℝ) (1 / 3) (4 / 3) z =
        (1 / 3 : ℝ) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - z * u) ^ (-(1 / 3 : ℝ)) := by
    have hG : Real.Gamma (4 / 3 : ℝ) / (Real.Gamma 1 * Real.Gamma (4 / 3 - 1)) = 1 / 3 := by
      rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by ring, Real.Gamma_one, one_mul,
        gamma_four_thirds_div_one_third]
    rw [heuler, hG]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, show (4 / 3 : ℝ) - 1 - 1 = -(2 / 3 : ℝ) by ring]
  let f : ℝ → ℝ := fun y ↦ 1 - y ^ 3
  let f' : ℝ → ℝ := fun y ↦ -3 * y ^ 2
  let g : ℝ → ℝ := fun u ↦ (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - z * u) ^ (-(1 / 3 : ℝ))
  have hf_cont : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.sub (continuous_pow 3).continuousOn
  have hff' : ∀ y ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivWithinAt f (f' y) (Ioi y) y := by
    intro y _
    refine ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 3 y)).hasDerivWithinAt.congr_deriv ?_
    dsimp [f']; ring
  have hf_img_Ioo : f '' Ioo (min (0 : ℝ) 1) (max 0 1) ⊆ Ioo 0 1 := by
    rintro u ⟨y, hy, rfl⟩
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hy
    have h0 : 0 < y ^ 3 := pow_pos hy.1 3
    have h1 : y ^ 3 < 1 := pow_lt_one₀ hy.1.le hy.2 (by decide)
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hf_img_Icc : f '' uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIcc_of_le zero_le_one]
    rintro u ⟨y, hy, rfl⟩
    have h0 : 0 ≤ y ^ 3 := pow_nonneg hy.1 3
    have h1 : y ^ 3 ≤ 1 := pow_le_one₀ hy.1 hy.2
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hg_cont_Ioo : ContinuousOn g (Ioo 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ Or.inl (sub_ne_zero.mpr hu.2.ne')
    · exact ContinuousOn.rpow_const
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun u hu ↦ Or.inl (hz_bound u (Ioo_subset_Icc_self hu)).ne'
  have hg_int_Icc : IntegrableOn g (Icc 0 1) := by
    refine integrableOn_one_sub_rpow_mul_cont (by norm_num) ?_
    exact ContinuousOn.rpow_const
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun u hu ↦ Or.inl (hz_bound u hu).ne'
  have hcomp_eq : ∀ y ∈ Ioc (0 : ℝ) 1,
      (g ∘ f) y * f' y = -3 * (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hpow : (y ^ 3) ^ (-(2 / 3 : ℝ)) * y ^ 2 = 1 := by
      rw [show y ^ 3 = y ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hy0.le,
        show (3 : ℝ) * (-(2 / 3 : ℝ)) = -2 by ring,
        show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy0,
        show (-2 : ℝ) + 2 = 0 by ring, Real.rpow_zero]
    dsimp [Function.comp_def, g, f']
    rw [show 1 - f y = y ^ 3 by dsimp [f]; ring]
    calc
      ((y ^ 3) ^ (-(2 / 3 : ℝ)) * (1 - z * f y) ^ (-(1 / 3 : ℝ))) * (-3 * y ^ 2)
        = -3 * ((y ^ 3) ^ (-(2 / 3 : ℝ)) * y ^ 2) *
            (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by dsimp [f]; ring
      _ = -3 * (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by rw [hpow, mul_one]
  have hcont_rhs :
      ContinuousOn (fun y ↦ -3 * (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ))) (Icc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun y hy ↦ ?_)
    · exact continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_const.sub (continuous_pow 3).continuousOn))
    · have h0 : 0 ≤ y ^ 3 := pow_nonneg hy.1 3
      have h1 : y ^ 3 ≤ 1 := pow_le_one₀ hy.1 hy.2
      exact Or.inl (hz_bound _ ⟨by linarith, by linarith⟩).ne'
  have hcomp_int := integrableOn_Icc_of_ae_continuous hcont_rhs hcomp_eq
  have hsub := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := 1) hf_cont hff'
    (hg_cont_Ioo.mono hf_img_Ioo) (hg_int_Icc.mono_set hf_img_Icc) hcomp_int
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf0, hf1, intervalIntegral.integral_symm 0 1] at hsub
  have hint_y : (∫ y in (0 : ℝ)..1, (g ∘ f) y * f' y) =
      -3 * ∫ y in (0 : ℝ)..1, (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by
    have hcongr : (∫ y in (0 : ℝ)..1, (g ∘ f) y * f' y) =
        ∫ y in (0 : ℝ)..1, -3 * (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hy
      exact hcomp_eq y hy
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hg_int_eq : (∫ u in (0 : ℝ)..1, g u) =
      3 * ∫ y in (0 : ℝ)..1, (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by linarith
  have harg : -r / (-r - 1) = z := by
    have hne : -r - 1 ≠ 0 := by linarith
    dsimp [z]; field_simp [hne]; ring
  rw [Real.ordinaryHypergeometricPfaff_def, show 1 - -r = 1 + r by ring,
    show (4 / 3 : ℝ) - 1 / 3 = 1 by ring, harg,
    ordinaryHypergeometric_symm (1 / 3 : ℝ) 1 (4 / 3) z, hEuler_simp]
  change outerShapeIntegral r = (1 + r) ^ (-(1 / 3 : ℝ)) * ((1 / 3 : ℝ) * ∫ u in (0 : ℝ)..1, g u)
  have h3int : (1 / 3 : ℝ) * (3 * ∫ y in (0 : ℝ)..1, (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ))) =
      ∫ y in (0 : ℝ)..1, (1 - z * (1 - y ^ 3)) ^ (-(1 / 3 : ℝ)) := by ring
  rw [hg_int_eq, h3int, ← intervalIntegral.integral_const_mul, outerShapeIntegral_def]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  have hbase : 1 - z * (1 - y ^ 3) = (1 + r * y ^ 3) / (1 + r) := by dsimp [z]; field_simp; ring
  have hdiv_nonneg : 0 ≤ (1 + r * y ^ 3) / (1 + r) :=
    (div_pos (one_add_mul_cube_pos hr_gt hy) h1r).le
  rw [hbase, ← Real.mul_rpow h1r.le hdiv_nonneg]
  congr 1
  field_simp

/-- Direct Gauss hypergeometric identity for `I(r)` (`eq:k4_I_r`) on `(-1, 1)`. -/
theorem outerShapeIntegral_eq_ordinaryHypergeometric {r : ℝ} (hr₁ : -1 < r) (hr₂ : r < 1) :
    outerShapeIntegral r = ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) (4 / 3) (-r) := by
  by_cases hr_half : -(1 / 2 : ℝ) < r
  · rw [outerShapeIntegral_eq_ordinaryHypergeometricPfaff hr_half,
      Real.ordinaryHypergeometricPfaff_eq_of_Ioo _ _ (fun n ↦ by positivity)
        (by linarith) (by linarith)]
  · have hxr : |-r| < 1 := by rw [abs_neg, abs_lt]; exact ⟨hr₁, hr₂⟩
    have heuler := Real.ordinaryHypergeometric_eq_euler_integral (a := (1 / 3 : ℝ)) (1 / 3 : ℝ)
      (c := 4 / 3) (x := -r) (by norm_num) (by norm_num) hxr
    have ht_bound : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + r * t := by
      intro t ht
      rcases le_or_gt 0 r with hr0 | hr0
      · linarith [mul_nonneg hr0 ht.1]
      · nlinarith [ht.1, ht.2]
    let f : ℝ → ℝ := fun y ↦ y ^ 3
    let f' : ℝ → ℝ := fun y ↦ 3 * y ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ (-(2 / 3 : ℝ)) * (1 + r * t) ^ (-(1 / 3 : ℝ))
    have hEuler_simp :
        ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) (4 / 3) (-r) =
          (1 / 3 : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
      have hG : Real.Gamma (4 / 3 : ℝ) /
          (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (4 / 3 - 1 / 3)) = 1 / 3 := by
        rw [show (4 / 3 : ℝ) - 1 / 3 = 1 by ring, Real.Gamma_one, mul_one,
          gamma_four_thirds_div_one_third]
      rw [heuler, hG]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (4 / 3 : ℝ) - 1 / 3 - 1 = 0 by ring, Real.rpow_zero, mul_one,
        show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by ring, show 1 - -r * t = 1 + r * t by ring]
    have hf_cont : ContinuousOn f (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuous_pow 3).continuousOn
    have hff' : ∀ y ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivWithinAt f (f' y) (Ioi y) y := by
      intro y _
      simpa [f'] using (hasDerivAt_pow 3 y).hasDerivWithinAt
    have hf_img_Ioo : f '' Ioo (min (0 : ℝ) 1) (max 0 1) ⊆ Ioo 0 1 := by
      rintro t ⟨y, hy, rfl⟩
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hy
      exact ⟨pow_pos hy.1 3, pow_lt_one₀ hy.1.le hy.2 (by norm_num)⟩
    have hf_img_Icc : f '' uIcc (0 : ℝ) 1 ⊆ Icc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      rintro t ⟨y, hy, rfl⟩
      exact ⟨pow_nonneg hy.1 3, pow_le_one₀ hy.1 hy.2⟩
    have hg_cont_Ioo : ContinuousOn g (Ioo 0 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne'
      · exact ContinuousOn.rpow_const
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun t ht ↦ Or.inl (ht_bound t (Ioo_subset_Icc_self ht)).ne'
    have hg_int_Icc : IntegrableOn g (Icc 0 1) := by
      refine integrableOn_rpow_mul_cont (by norm_num) ?_
      exact ContinuousOn.rpow_const
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun t ht ↦ Or.inl (ht_bound t ht).ne'
    have hcomp_eq : ∀ y ∈ Ioc (0 : ℝ) 1,
        (g ∘ f) y * f' y = 3 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have hpow : (y ^ 3) ^ (-(2 / 3 : ℝ)) * y ^ 2 = 1 := by
        rw [show y ^ 3 = y ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hy0.le,
          show (3 : ℝ) * (-(2 / 3 : ℝ)) = -2 by ring,
          show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy0,
          show (-2 : ℝ) + 2 = 0 by ring, Real.rpow_zero]
      dsimp [Function.comp_def, g, f, f']
      calc
        ((y ^ 3) ^ (-(2 / 3 : ℝ)) * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) * (3 * y ^ 2)
          = 3 * ((y ^ 3) ^ (-(2 / 3 : ℝ)) * y ^ 2) * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by ring
        _ = 3 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by rw [hpow, mul_one]
    have hcont_rhs : ContinuousOn (fun y ↦ 3 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) (Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun y hy ↦ ?_)
      · exact continuousOn_const.add (continuousOn_const.mul (continuous_pow 3).continuousOn)
      · exact Or.inl (one_add_mul_cube_pos hr₁ hy).ne'
    have hcomp_int := integrableOn_Icc_of_ae_continuous hcont_rhs hcomp_eq
    have hsub := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := 1) hf_cont hff'
      (hg_cont_Ioo.mono hf_img_Ioo) (hg_int_Icc.mono_set hf_img_Icc) hcomp_int
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]
    rw [hf0, hf1] at hsub
    have hint_y : (∫ y in (0 : ℝ)..1, (g ∘ f) y * f' y) = 3 * outerShapeIntegral r := by
      have hcongr : (∫ y in (0 : ℝ)..1, (g ∘ f) y * f' y) =
          ∫ y in (0 : ℝ)..1, 3 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
        rw [uIoc_of_le zero_le_one] at hy
        exact hcomp_eq y hy
      rw [hcongr, intervalIntegral.integral_const_mul, outerShapeIntegral_def]
    rw [hEuler_simp, ← hsub, hint_y]
    ring

/-! ### 3. Leading-order outer family & uniqueness (`eq:k4_outer_leading`--`eq:k4_mu0`) -/

/-- Leading-order outer density family `F₀(y) = (2 I(r))⁻¹ (1 + r y^3)^(-1/3)` (`eq:k4_F0`). -/
noncomputable def outerLeadingProfile (r y : ℝ) : ℝ :=
  (2 * outerShapeIntegral r)⁻¹ * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))

theorem outerLeadingProfile_def (r y : ℝ) :
    outerLeadingProfile r y =
      (2 * outerShapeIntegral r)⁻¹ * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by rfl

@[simp]
theorem outerLeadingProfile_apply (r y : ℝ) :
    outerLeadingProfile r y =
      (2 * outerShapeIntegral r)⁻¹ * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by rfl

/-- Leading-order collapse rate `μ₀(r) = λ [2 I(r)]^(-3)` (`eq:k4_mu0`). -/
noncomputable def outerCollapseRate (lam r : ℝ) : ℝ :=
  lam * (2 * outerShapeIntegral r) ^ (-3 : ℝ)

theorem outerCollapseRate_def (lam r : ℝ) :
    outerCollapseRate lam r = lam * (2 * outerShapeIntegral r) ^ (-3 : ℝ) := by rfl

@[simp]
theorem outerCollapseRate_apply (lam r : ℝ) :
    outerCollapseRate lam r = lam * (2 * outerShapeIntegral r) ^ (-3 : ℝ) := by rfl

theorem outerCollapseRate_pos {lam r : ℝ} (hlam : 0 < lam) (hr : -1 < r) :
    0 < outerCollapseRate lam r := by
  rw [outerCollapseRate_def]
  exact mul_pos hlam (Real.rpow_pos_of_pos (mul_pos two_pos (outerShapeIntegral_pos hr)) _)

theorem outerLeadingProfile_pos {r y : ℝ} (hr : -1 < r) (hy : y ∈ Icc 0 1) :
    0 < outerLeadingProfile r y := by
  rw [outerLeadingProfile_def]
  exact mul_pos (inv_pos.mpr (mul_pos two_pos (outerShapeIntegral_pos hr)))
    (Real.rpow_pos_of_pos (one_add_mul_cube_pos hr hy) _)

theorem outerLeadingProfile_zero {r : ℝ} :
    outerLeadingProfile r 0 = (2 * outerShapeIntegral r)⁻¹ := by
  simp

theorem outerLeadingProfile_one {r : ℝ} :
    outerLeadingProfile r 1 = (2 * outerShapeIntegral r)⁻¹ * (1 + r) ^ (-(1 / 3 : ℝ)) := by
  simp

/-- `outerLeadingProfile r` is `C^n` (for every `n : WithTop ℕ∞`) on `[0, 1]` when `r > -1`. -/
theorem contDiffOn_outerLeadingProfile {r : ℝ} (hr : -1 < r) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (outerLeadingProfile r) (Icc 0 1) := by
  have hdef : outerLeadingProfile r =
      fun y ↦ (2 * outerShapeIntegral r)⁻¹ * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := rfl
  rw [hdef]
  refine contDiffOn_const.mul ?_
  intro y hy
  have hbase : 0 < 1 + r * y ^ 3 := one_add_mul_cube_pos hr hy
  have hpoly : ContDiffAt ℝ n (fun z : ℝ ↦ 1 + r * z ^ 3) y :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 3))
  exact (Real.contDiffAt_rpow_const_of_ne hbase.ne').comp_contDiffWithinAt y
    hpoly.contDiffWithinAt

/-- Derivative of `outerLeadingProfile r` at any point where `1 + r y^3 > 0`. -/
theorem hasDerivAt_outerLeadingProfile {r y : ℝ} (hry : 0 < 1 + r * y ^ 3) :
    HasDerivAt (outerLeadingProfile r)
      (-(2 * outerShapeIntegral r)⁻¹ * r * y ^ 2 * (1 + r * y ^ 3) ^ (-(4 / 3 : ℝ))) y := by
  have hbase : HasDerivAt (fun z : ℝ ↦ 1 + r * z ^ 3) (3 * r * y ^ 2) y := by
    refine ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 3 y).const_mul r)).congr_deriv ?_
    ring
  have hrpow := hbase.rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hry.ne')
  refine (hrpow.const_mul (2 * outerShapeIntegral r)⁻¹).congr_deriv ?_
  rw [show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by ring]
  ring

/-- Symmetry condition `F₀'(0) = 0` (`Sec. 3.5.1`). -/
@[simp]
theorem deriv_outerLeadingProfile_zero (r : ℝ) : deriv (outerLeadingProfile r) 0 = 0 := by
  have hry : 0 < 1 + r * (0 : ℝ) ^ 3 := by norm_num
  simpa using (hasDerivAt_outerLeadingProfile hry).deriv

/-- Mass normalization `∫_0^1 F₀(y) dy = 1 / 2`. -/
theorem integral_outerLeadingProfile {r : ℝ} (hr : -1 < r) :
    (∫ y in (0 : ℝ)..1, outerLeadingProfile r y) = 1 / 2 := by
  have hI : outerShapeIntegral r ≠ 0 := (outerShapeIntegral_pos hr).ne'
  calc
    (∫ y in (0 : ℝ)..1, outerLeadingProfile r y)
      = (2 * outerShapeIntegral r)⁻¹ * outerShapeIntegral r := by
        simp only [outerLeadingProfile_def, outerShapeIntegral_def,
          intervalIntegral.integral_const_mul]
    _ = 1 / 2 := by field_simp

/-- `outerLeadingProfile r` satisfies the leading-order outer ODE `μ₀ (y F₀)' = λ F₀^4`
(`eq:k4_outer_leading`) on `[0, 1]` with `μ₀ = outerCollapseRate lam r`. -/
theorem outerLeadingProfile_eq_ode {r : ℝ} (hr : -1 < r) (lam : ℝ) {y : ℝ}
    (hy : y ∈ Icc 0 1) :
    outerCollapseRate lam r * deriv (fun z ↦ z * outerLeadingProfile r z) y =
      lam * (outerLeadingProfile r y) ^ 4 := by
  have hI_pos : 0 < 2 * outerShapeIntegral r := mul_pos two_pos (outerShapeIntegral_pos hr)
  have hry : 0 < 1 + r * y ^ 3 := one_add_mul_cube_pos hr hy
  have hyF : HasDerivAt (fun z ↦ z * outerLeadingProfile r z)
      (1 * outerLeadingProfile r y +
        y * (-(2 * outerShapeIntegral r)⁻¹ * r * y ^ 2 * (1 + r * y ^ 3) ^ (-(4 / 3 : ℝ)))) y :=
    (hasDerivAt_id y).mul (hasDerivAt_outerLeadingProfile hry)
  have h13_43 : (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) =
      (1 + r * y ^ 3) ^ (1 : ℝ) * (1 + r * y ^ 3) ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_add hry]; congr 1; ring
  have hderiv_val : deriv (fun z ↦ z * outerLeadingProfile r z) y =
      (2 * outerShapeIntegral r)⁻¹ * (1 + r * y ^ 3) ^ (-(4 / 3 : ℝ)) := by
    rw [hyF.deriv, outerLeadingProfile_apply, h13_43, Real.rpow_one]
    ring
  have hpow4 : ((1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) ^ 4 = (1 + r * y ^ 3) ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast ((1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) 4, ← Real.rpow_mul hry.le]
    congr 1; ring
  have hinv3 : (2 * outerShapeIntegral r) ^ (-3 : ℝ) = ((2 * outerShapeIntegral r)⁻¹) ^ 3 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hI_pos.le,
      Real.rpow_natCast, inv_pow]
  rw [hderiv_val, outerCollapseRate_def, outerLeadingProfile_apply, hinv3, mul_pow, hpow4]
  ring

/-- Antitonicity of `outerLeadingProfile r` on `[0, 1]` when `0 ≤ r`. -/
theorem outerLeadingProfile_antitoneOn {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (outerLeadingProfile r) (Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  rw [outerLeadingProfile_apply, outerLeadingProfile_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (mul_pos two_pos
    (outerShapeIntegral_pos (by linarith)))).le
  have hbase_pos : 0 < 1 + r * y₁ ^ 3 := one_add_mul_cube_pos (by linarith) hy₁
  have hbase_le : 1 + r * y₁ ^ 3 ≤ 1 + r * y₂ ^ 3 := by gcongr; exact hy₁.1
  exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)

/-- **Classification and uniqueness of leading-order outer profiles**:
any continuous positive function `F` on `[0, 1]` that is differentiable on `(0, 1)`, satisfies the
mass condition `∫_0^1 F = 1 / 2`, and solves `μ₀ (y F)' = λ F^4` on `(0, 1)` (`μ₀ > 0`)
coincides on `[0, 1]` with `outerLeadingProfile r` with `μ₀ = outerCollapseRate lam r` for a
unique parameter `r > -1`. -/
theorem eq_outerLeadingProfile_of_ode {F : ℝ → ℝ} {μ₀ lam : ℝ}
    (hμ : 0 < μ₀)
    (hF_cont : ContinuousOn F (Icc 0 1))
    (hF_diff : ∀ y ∈ Ioo 0 1, DifferentiableAt ℝ F y)
    (hF_pos : ∀ y ∈ Icc 0 1, 0 < F y)
    (hF_mass : (∫ y in (0 : ℝ)..1, F y) = 1 / 2)
    (hF_ode : ∀ y ∈ Ioo 0 1, μ₀ * deriv (fun z ↦ z * F z) y = lam * (F y) ^ 4) :
    ∃! r : ℝ, -1 < r ∧ EqOn F (outerLeadingProfile r) (Icc 0 1) ∧
      μ₀ = outerCollapseRate lam r := by
  -- Define `Φ(y) = (y F(y))⁻³ - (λ / μ₀) y⁻³` on `(0, 1)` and show `Φ' = 0`.
  let Φ : ℝ → ℝ := fun y ↦ (y * F y) ^ (-3 : ℝ) - (lam / μ₀) * y ^ (-3 : ℝ)
  have hΦ_deriv : ∀ y ∈ Ioo 0 1, HasDerivAt Φ 0 y := by
    intro y hy
    have hFy_pos : 0 < F y := hF_pos y (Ioo_subset_Icc_self hy)
    have hyF_pos : 0 < y * F y := mul_pos hy.1 hFy_pos
    have hyF_deriv : HasDerivAt (fun z ↦ z * F z) (deriv (fun z ↦ z * F z) y) y :=
      ((differentiableAt_id).mul (hF_diff y hy)).hasDerivAt
    have hode_y : deriv (fun z ↦ z * F z) y = (lam / μ₀) * (F y) ^ 4 := by
      have h := hF_ode y hy
      field_simp [hμ.ne'] at h ⊢
      linarith
    have hterm1 : HasDerivAt (fun z ↦ (z * F z) ^ (-3 : ℝ))
        ((-3 : ℝ) * (y * F y) ^ (-4 : ℝ) * ((lam / μ₀) * (F y) ^ 4)) y := by
      have h := (Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl hyF_pos.ne')).comp y hyF_deriv
      refine h.congr_deriv ?_
      rw [hode_y, show (-3 : ℝ) - 1 = -4 by ring]
    have hterm2 : HasDerivAt (fun z ↦ (lam / μ₀) * z ^ (-3 : ℝ))
        ((lam / μ₀) * ((-3 : ℝ) * y ^ (-4 : ℝ))) y := by
      have h := (Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl hy.1.ne')).const_mul
        (lam / μ₀)
      refine h.congr_deriv ?_
      rw [show (-3 : ℝ) - 1 = -4 by ring]
    refine (hterm1.sub hterm2).congr_deriv ?_
    have hFy4 : (F y) ^ (-4 : ℝ) * (F y) ^ 4 = 1 := by
      rw [show (F y) ^ 4 = (F y) ^ (4 : ℝ) by norm_cast, ← Real.rpow_add hFy_pos,
        show (-4 : ℝ) + 4 = 0 by ring, Real.rpow_zero]
    rw [Real.mul_rpow hy.1.le hFy_pos.le]
    calc
      (-3 : ℝ) * (y ^ (-4 : ℝ) * (F y) ^ (-4 : ℝ)) * ((lam / μ₀) * (F y) ^ 4) -
          lam / μ₀ * (-3 * y ^ (-4 : ℝ))
        = (-3 : ℝ) * (lam / μ₀) * y ^ (-4 : ℝ) * ((F y) ^ (-4 : ℝ) * (F y) ^ 4) +
            3 * (lam / μ₀) * y ^ (-4 : ℝ) := by ring
      _ = 0 := by rw [hFy4]; ring
  have hΦ_const : ∀ y₁ ∈ Ioo 0 1, ∀ y₂ ∈ Ioo 0 1, Φ y₁ = Φ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    rcases eq_or_ne y₁ y₂ with rfl | hne
    · rfl
    · wlog hlt : y₁ < y₂ generalizing y₁ y₂
      · exact (this y₂ hy₂ y₁ hy₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      · have hcont : ContinuousOn Φ (Icc y₁ y₂) := fun y hy ↦
          (hΦ_deriv y ⟨hy₁.1.trans_le hy.1, hy.2.trans_lt hy₂.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Φ 0 hlt hcont
          fun y hy ↦ hΦ_deriv y ⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩
        have hsub0 : (Φ y₂ - Φ y₁) / (y₂ - y₁) = 0 := hc.symm
        rw [div_eq_zero_iff] at hsub0
        rcases hsub0 with h0 | h0
        · linarith
        · exact absurd h0 (sub_ne_zero.mpr hlt.ne')
  set C : ℝ := Φ (1 / 2)
  have hΦ_eq : ∀ y ∈ Ioo 0 1, (F y) ^ (-3 : ℝ) - lam / μ₀ = C * y ^ 3 := by
    intro y hy
    have h := hΦ_const y hy (1 / 2) ⟨by norm_num, by norm_num⟩
    have hFy_pos : 0 < F y := hF_pos y (Ioo_subset_Icc_self hy)
    have hmul : y ^ (-3 : ℝ) * ((F y) ^ (-3 : ℝ) - lam / μ₀) = C := by
      have h1 : Φ y = C := h
      dsimp [Φ] at h1
      rw [Real.mul_rpow hy.1.le hFy_pos.le] at h1
      linarith
    have hcancel : y ^ (3 : ℝ) * y ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add hy.1, show (3 : ℝ) + -3 = 0 by ring, Real.rpow_zero]
    calc
      (F y) ^ (-3 : ℝ) - lam / μ₀
        = (y ^ (3 : ℝ) * y ^ (-3 : ℝ)) * ((F y) ^ (-3 : ℝ) - lam / μ₀) := by rw [hcancel, one_mul]
      _ = C * y ^ (3 : ℝ) := by rw [mul_assoc, hmul, mul_comm]
      _ = C * y ^ 3 := by norm_cast
  have hF_lim0 : Tendsto (fun y ↦ (F y) ^ (-3 : ℝ) - lam / μ₀) (𝓝[>] 0)
      (𝓝 ((F 0) ^ (-3 : ℝ) - lam / μ₀)) := by
    have hF0_pos : 0 < F 0 := hF_pos 0 (left_mem_Icc.mpr zero_le_one)
    have hcont : ContinuousWithinAt (fun y ↦ (F y) ^ (-3 : ℝ) - lam / μ₀) (Icc 0 1) 0 := by
      refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
      exact (Real.continuousAt_rpow_const _ _ (Or.inl hF0_pos.ne')).comp_continuousWithinAt
        (hF_cont 0 (left_mem_Icc.mpr zero_le_one))
    exact (hcont.mono Ioo_subset_Icc_self).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)))
  have hC_lim0 : Tendsto (fun y : ℝ ↦ C * y ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ C * y ^ 3) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun y ↦ (F y) ^ (-3 : ℝ) - lam / μ₀) =ᶠ[𝓝[>] 0] (fun y : ℝ ↦ C * y ^ 3) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    exact hΦ_eq y hy
  have hlim0 : (F 0) ^ (-3 : ℝ) - lam / μ₀ = 0 :=
    tendsto_nhds_unique (hF_lim0.congr' hev_eq) hC_lim0
  have hF0_lam : lam / μ₀ = (F 0) ^ (-3 : ℝ) := by linarith
  have hF_inv3_Ioo : ∀ y ∈ Ioo 0 1, (F y) ^ (-3 : ℝ) = (F 0) ^ (-3 : ℝ) + C * y ^ 3 := by
    intro y hy
    linarith [hΦ_eq y hy]
  have hF_inv3_Icc : ∀ y ∈ Icc 0 1, (F y) ^ (-3 : ℝ) = (F 0) ^ (-3 : ℝ) + C * y ^ 3 := by
    intro y hy
    have hcont1 : ContinuousOn (fun z ↦ (F z) ^ (-3 : ℝ)) (Icc 0 1) := fun z hz ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl (hF_pos z hz).ne')).comp_continuousWithinAt
        (hF_cont z hz)
    have hcont2 : ContinuousOn (fun z : ℝ ↦ (F 0) ^ (-3 : ℝ) + C * z ^ 3) (Icc 0 1) := by fun_prop
    have hcl : closure (Ioo (0 : ℝ) 1) ⊆
        {z ∈ Icc 0 1 | (F z) ^ (-3 : ℝ) = (F 0) ^ (-3 : ℝ) + C * z ^ 3} :=
      (isClosed_Icc.isClosed_eq hcont1 hcont2).closure_subset_iff.mpr
        fun z hz ↦ ⟨Ioo_subset_Icc_self hz, hF_inv3_Ioo z hz⟩
    rw [closure_Ioo zero_ne_one] at hcl
    exact (hcl hy).2
  have hF0_pos : 0 < F 0 := hF_pos 0 (left_mem_Icc.mpr zero_le_one)
  let r : ℝ := C * (F 0) ^ 3
  have hF0_cube : (F 0) ^ (-3 : ℝ) * (F 0) ^ 3 = 1 := by
    rw [show (F 0) ^ 3 = (F 0) ^ (3 : ℝ) by norm_cast, ← Real.rpow_add hF0_pos,
      show (-3 : ℝ) + 3 = 0 by ring, Real.rpow_zero]
  have hr_gt : -1 < r := by
    have h1 := hF_inv3_Icc 1 (right_mem_Icc.mpr zero_le_one)
    have hF1_pos : 0 < F 1 := hF_pos 1 (right_mem_Icc.mpr zero_le_one)
    have h1r : 1 + r = (F 1) ^ (-3 : ℝ) * (F 0) ^ 3 := by
      dsimp [r]; rw [h1, one_pow, mul_one, add_mul, hF0_cube]
    have hpos : 0 < 1 + r := by
      rw [h1r]; exact mul_pos (Real.rpow_pos_of_pos hF1_pos _) (pow_pos hF0_pos 3)
    linarith
  have hF_form : ∀ y ∈ Icc 0 1, F y = F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by
    intro y hy
    have hFy_pos : 0 < F y := hF_pos y hy
    have hy_inv3 : (F y) ^ (-3 : ℝ) = (F 0) ^ (-3 : ℝ) * (1 + r * y ^ 3) := by
      rw [hF_inv3_Icc y hy]
      dsimp [r]
      calc
        (F 0) ^ (-3 : ℝ) + C * y ^ 3
          = (F 0) ^ (-3 : ℝ) + ((F 0) ^ (-3 : ℝ) * (F 0) ^ 3) * (C * y ^ 3) := by
            rw [hF0_cube, one_mul]
        _ = (F 0) ^ (-3 : ℝ) * (1 + C * (F 0) ^ 3 * y ^ 3) := by ring
    have hmul : (F y) ^ (-3 : ℝ) = (F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) := by
      have hry : 0 < 1 + r * y ^ 3 := one_add_mul_cube_pos hr_gt hy
      rw [Real.mul_rpow hF0_pos.le (Real.rpow_nonneg hry.le _), ← Real.rpow_mul hry.le,
        show -(1 / 3 : ℝ) * -3 = 1 by ring, Real.rpow_one, hy_inv3]
    have hpos_rhs : 0 < F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) :=
      mul_pos hF0_pos (Real.rpow_pos_of_pos (one_add_mul_cube_pos hr_gt hy) _)
    calc
      F y = ((F y) ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hFy_pos.le, show (-3 : ℝ) * -(1 / 3 : ℝ) = 1 by ring, Real.rpow_one]
      _ = ((F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) := by rw [hmul]
      _ = F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hpos_rhs.le, show (-3 : ℝ) * -(1 / 3 : ℝ) = 1 by ring, Real.rpow_one]
  have hmass_eq : 1 / 2 = F 0 * outerShapeIntegral r := by
    rw [← hF_mass]
    have hcongr : ∫ y in (0 : ℝ)..1, F y =
        ∫ y in (0 : ℝ)..1, F 0 * (1 + r * y ^ 3) ^ (-(1 / 3 : ℝ)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le zero_le_one] at hy
      exact hF_form y hy
    rw [hcongr, intervalIntegral.integral_const_mul, outerShapeIntegral_def]
  have hI_pos : 0 < outerShapeIntegral r := outerShapeIntegral_pos hr_gt
  have hF0_eq : F 0 = (2 * outerShapeIntegral r)⁻¹ := by
    field_simp [hI_pos.ne'] at hmass_eq ⊢; linarith
  have hF_prof : EqOn F (outerLeadingProfile r) (Icc 0 1) := by
    intro y hy
    rw [hF_form y hy, hF0_eq, outerLeadingProfile_apply]
  have hμ_eq : μ₀ = outerCollapseRate lam r := by
    have hF0_inv3 : (F 0) ^ (-3 : ℝ) = (2 * outerShapeIntegral r) ^ (3 : ℝ) := by
      rw [hF0_eq, ← Real.rpow_neg_one (2 * outerShapeIntegral r),
        ← Real.rpow_mul (mul_pos two_pos hI_pos).le, show (-1 : ℝ) * -3 = 3 by ring]
    have h3 :
        (2 * outerShapeIntegral r) ^ (3 : ℝ) * (2 * outerShapeIntegral r) ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add (mul_pos two_pos hI_pos), add_neg_cancel, Real.rpow_zero]
    rw [outerCollapseRate_def]
    have hlam_eq : lam = μ₀ * (2 * outerShapeIntegral r) ^ (3 : ℝ) := by
      have h := hF0_lam
      rw [hF0_inv3] at h
      field_simp [hμ.ne'] at h
      exact h
    rw [hlam_eq, mul_assoc, h3, mul_one]
  refine ⟨r, ⟨hr_gt, hF_prof, hμ_eq⟩, ?_⟩
  rintro r' ⟨hr'_gt, hF'_prof, _⟩
  have h0 : outerLeadingProfile r' 0 = outerLeadingProfile r 0 :=
    (hF'_prof (left_mem_Icc.mpr zero_le_one)).symm.trans
      (hF_prof (left_mem_Icc.mpr zero_le_one))
  have h1 : outerLeadingProfile r' 1 = outerLeadingProfile r 1 :=
    (hF'_prof (right_mem_Icc.mpr zero_le_one)).symm.trans
      (hF_prof (right_mem_Icc.mpr zero_le_one))
  simp only [outerLeadingProfile_zero] at h0
  simp only [outerLeadingProfile_one] at h1
  rw [h0] at h1
  have hc_pos : 0 < (2 * outerShapeIntegral r)⁻¹ := inv_pos.mpr (mul_pos two_pos hI_pos)
  have hrpow_eq : (1 + r') ^ (-(1 / 3 : ℝ)) = (1 + r) ^ (-(1 / 3 : ℝ)) :=
    mul_left_cancel₀ hc_pos.ne' h1
  have h1r'_pos : 0 < 1 + r' := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hadd : 1 + r' = 1 + r := by
    calc
      1 + r' = ((1 + r') ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) := by
        rw [← Real.rpow_mul h1r'_pos.le, show -(1 / 3 : ℝ) * -3 = 1 by ring, Real.rpow_one]
      _ = ((1 + r) ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) := by rw [hrpow_eq]
      _ = 1 + r := by
        rw [← Real.rpow_mul h1r_pos.le, show -(1 / 3 : ℝ) * -3 = 1 by ring, Real.rpow_one]
  linarith

/-- Corollary for `C¹` profiles on `[0, 1]` solving `μ₀ (y F)' = λ F^4` on `[0, 1]`. -/
theorem eq_outerLeadingProfile_of_contDiffOn_ode {F : ℝ → ℝ} {μ₀ lam : ℝ}
    (hμ : 0 < μ₀)
    (hF_c1 : ContDiffOn ℝ 1 F (Icc 0 1))
    (hF_pos : ∀ y ∈ Icc 0 1, 0 < F y)
    (hF_mass : (∫ y in (0 : ℝ)..1, F y) = 1 / 2)
    (hF_ode : ∀ y ∈ Icc 0 1, μ₀ * deriv (fun z ↦ z * F z) y = lam * (F y) ^ 4) :
    ∃! r : ℝ, -1 < r ∧ EqOn F (outerLeadingProfile r) (Icc 0 1) ∧
      μ₀ = outerCollapseRate lam r := by
  refine eq_outerLeadingProfile_of_ode hμ hF_c1.continuousOn ?_ hF_pos hF_mass
    fun y hy ↦ hF_ode y (Ioo_subset_Icc_self hy)
  intro y hy
  exact (hF_c1.differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).differentiableAt
    (Icc_mem_nhds hy.1 hy.2)

/-- Nonnegative-parameter refinement: when `F 1 ≤ F 0` (in particular when `F` is antitone on
`[0, 1]`), the unique shape parameter satisfies `0 ≤ r`. -/
theorem eq_outerLeadingProfile_of_ode_nonneg {F : ℝ → ℝ} {μ₀ lam : ℝ}
    (hμ : 0 < μ₀)
    (hF_cont : ContinuousOn F (Icc 0 1))
    (hF_diff : ∀ y ∈ Ioo 0 1, DifferentiableAt ℝ F y)
    (hF_pos : ∀ y ∈ Icc 0 1, 0 < F y)
    (hF_mass : (∫ y in (0 : ℝ)..1, F y) = 1 / 2)
    (hF_ode : ∀ y ∈ Ioo 0 1, μ₀ * deriv (fun z ↦ z * F z) y = lam * (F y) ^ 4)
    (hF_mono : F 1 ≤ F 0) :
    ∃! r : ℝ, 0 ≤ r ∧ EqOn F (outerLeadingProfile r) (Icc 0 1) ∧
      μ₀ = outerCollapseRate lam r := by
  obtain ⟨r, ⟨hr_gt, hF_prof, hμ_eq⟩, huniq⟩ :=
    eq_outerLeadingProfile_of_ode hμ hF_cont hF_diff hF_pos hF_mass hF_ode
  have hc_pos : 0 < (2 * outerShapeIntegral r)⁻¹ :=
    inv_pos.mpr (mul_pos two_pos (outerShapeIntegral_pos hr_gt))
  have hle : (1 + r) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    have h1 := hF_prof (right_mem_Icc.mpr zero_le_one)
    have h0 := hF_prof (left_mem_Icc.mpr zero_le_one)
    rw [outerLeadingProfile_one] at h1
    rw [outerLeadingProfile_zero] at h0
    exact le_of_mul_le_mul_left (by linarith : (2 * outerShapeIntegral r)⁻¹ *
      (1 + r) ^ (-(1 / 3 : ℝ)) ≤ (2 * outerShapeIntegral r)⁻¹ * 1) hc_pos
  have hr_nonneg : 0 ≤ r := by
    by_contra hr_lt
    push Not at hr_lt
    have h1r_pos : 0 < 1 + r := by linarith
    have hgt : 1 < (1 + r) ^ (-(1 / 3 : ℝ)) := by
      have := Real.rpow_lt_rpow_of_neg h1r_pos (by linarith : 1 + r < 1)
        (by norm_num : -(1 / 3 : ℝ) < 0)
      simpa using this
    linarith
  refine ⟨r, ⟨hr_nonneg, hF_prof, hμ_eq⟩, ?_⟩
  rintro r' ⟨hr'_nonneg, hF'_prof, hμ'_eq⟩
  exact huniq r' ⟨by linarith, hF'_prof, hμ'_eq⟩

/-! ### 4. Collapse scaling laws (`eq:k4_L_leading`, `eq:k4_peak`) -/

/-- Exact collapse law for the support half-width (`eq:k4_L_leading`):
integrating `-(L t)^2 * L'(t) = μ₀` on `[t₀, T)` with `L(t) → 0` as `t → T⁻` yields
`L(t) = (3 μ₀ (T - t))^(1/3)`. -/
theorem collapse_halfWidth_eq {L : ℝ → ℝ} {t₀ T μ₀ : ℝ}
    (ht₀ : t₀ < T) (hμ : 0 < μ₀)
    (hL_ode : ∀ t ∈ Ico t₀ T, ∃ L' : ℝ, HasDerivWithinAt L L' (Ico t₀ T) t ∧ -(L t) ^ 2 * L' = μ₀)
    (hL_lim : Tendsto L (𝓝[<] T) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ico t₀ T) :
    L t = (3 * μ₀ * (T - t)) ^ (1 / 3 : ℝ) := by
  let g : ℝ → ℝ := fun s ↦ (L s) ^ 3 + 3 * μ₀ * s
  have hg_deriv : ∀ s ∈ Ico t₀ T, HasDerivWithinAt g 0 (Ico t₀ T) s := by
    intro s hs
    obtain ⟨L', hL', hode⟩ := hL_ode s hs
    refine ((hL'.pow 3).add ((hasDerivWithinAt_id s (Ico t₀ T)).const_mul (3 * μ₀))).congr_deriv
      ?_
    calc
      3 * L s ^ 2 * L' + 3 * μ₀ * 1 = -3 * (-(L s) ^ 2 * L') + 3 * μ₀ := by ring
      _ = 0 := by rw [hode]; ring
  have hg_const : ∀ s ∈ Ico t₀ T, g s = g t := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ norm_zero.le) (convex_Ico t₀ T) ht hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hev_const : g =ᶠ[𝓝[<] T] fun _ ↦ g t := by
    filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
    exact hg_const s (Ioo_subset_Ico_self hs)
  have hg_lim : Tendsto g (𝓝[<] T) (𝓝 (3 * μ₀ * T)) := by
    have hL3 : Tendsto (fun s ↦ (L s) ^ 3) (𝓝[<] T) (𝓝 0) := by simpa using hL_lim.pow 3
    have ht_lim : Tendsto (fun s : ℝ ↦ 3 * μ₀ * s) (𝓝[<] T) (𝓝 (3 * μ₀ * T)) :=
      ((continuous_const.mul continuous_id).tendsto T).mono_left nhdsWithin_le_nhds
    simpa [g] using hL3.add ht_lim
  have hg_eq : g t = 3 * μ₀ * T :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hg_lim
  have hL_cube : (L t) ^ 3 = 3 * μ₀ * (T - t) := by dsimp [g] at hg_eq; linarith
  have hL_cube_pos : 0 < (L t) ^ 3 := by
    rw [hL_cube]; exact mul_pos (mul_pos (by norm_num) hμ) (sub_pos.mpr ht.2)
  have hL_pos : 0 < L t := by
    by_contra hle
    push Not at hle
    have : (L t) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (L t)]
    linarith
  calc
    L t = ((L t) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul hL_pos.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by ring, Real.rpow_one]
    _ = (3 * μ₀ * (T - t)) ^ (1 / 3 : ℝ) := by
      rw [show (L t) ^ (3 : ℝ) = (L t) ^ 3 by norm_cast, hL_cube]

/-- `r`-independent peak density collapse law (`eq:k4_peak`):
`u(0, t)^(-3) = 3 λ (T - t)` with `u(0, t) = F₀(0) / L(t)`. -/
theorem collapse_peak_density_eq {r lam μ₀ : ℝ} (hr : -1 < r) (hlam : 0 < lam)
    {L : ℝ → ℝ} {T t : ℝ} (ht : t < T)
    (hμ : μ₀ = outerCollapseRate lam r)
    (hL : L t = (3 * μ₀ * (T - t)) ^ (1 / 3 : ℝ)) :
    (outerLeadingProfile r 0 / L t) ^ (-3 : ℝ) = 3 * lam * (T - t) := by
  have hI_pos : 0 < 2 * outerShapeIntegral r := mul_pos two_pos (outerShapeIntegral_pos hr)
  have hμ_pos : 0 < μ₀ := hμ ▸ outerCollapseRate_pos hlam hr
  have hT_pos : 0 < 3 * μ₀ * (T - t) := mul_pos (mul_pos (by norm_num) hμ_pos) (sub_pos.mpr ht)
  have hL_pos : 0 < L t := hL ▸ Real.rpow_pos_of_pos hT_pos _
  have hL_cube : (L t) ^ (3 : ℝ) = 3 * μ₀ * (T - t) := by
    rw [hL, ← Real.rpow_mul hT_pos.le, show (1 / 3 : ℝ) * 3 = 1 by ring, Real.rpow_one]
  have hF0_pos : 0 < outerLeadingProfile r 0 := by
    rw [outerLeadingProfile_zero]; exact inv_pos.mpr hI_pos
  have hF0_inv3 :
      (outerLeadingProfile r 0) ^ (-3 : ℝ) = (2 * outerShapeIntegral r) ^ (3 : ℝ) := by
    rw [outerLeadingProfile_zero, ← Real.rpow_neg_one, ← Real.rpow_mul hI_pos.le,
      show (-1 : ℝ) * -3 = 3 by ring]
  have hpow_neg3 : (outerLeadingProfile r 0 / L t) ^ (-3 : ℝ) =
      (outerLeadingProfile r 0) ^ (-3 : ℝ) * (L t) ^ (3 : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hF0_pos.le (inv_nonneg.mpr hL_pos.le),
      ← Real.rpow_neg_one, ← Real.rpow_mul hL_pos.le, show (-1 : ℝ) * -3 = 3 by ring]
  have hcancel : (2 * outerShapeIntegral r) ^ (3 : ℝ) *
      (2 * outerShapeIntegral r) ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_add hI_pos, add_neg_cancel, Real.rpow_zero]
  rw [hpow_neg3, hF0_inv3, hL_cube, hμ, outerCollapseRate_def]
  calc
    (2 * outerShapeIntegral r) ^ (3 : ℝ) * (3 * (lam * (2 * outerShapeIntegral r) ^ (-3 : ℝ)) *
        (T - t))
      = 3 * lam * (T - t) *
          ((2 * outerShapeIntegral r) ^ (3 : ℝ) * (2 * outerShapeIntegral r) ^ (-3 : ℝ)) := by
        ring
    _ = 3 * lam * (T - t) := by rw [hcancel, mul_one]

/-- Outer-ansatz peak density form of `eq:k4_peak` using `outerRescaledDensity`. -/
theorem outerRescaledDensity_peak_eq {r lam μ₀ : ℝ} (hr : -1 < r) (hlam : 0 < lam)
    {L : ℝ → ℝ} {T t : ℝ} (ht : t < T)
    (hμ : μ₀ = outerCollapseRate lam r)
    (hL : L t = (3 * μ₀ * (T - t)) ^ (1 / 3 : ℝ)) :
    (outerRescaledDensity (fun y _ ↦ outerLeadingProfile r y) L 0 t) ^ (-3 : ℝ) =
      3 * lam * (T - t) := by
  simpa [outerRescaledDensity_apply, zero_div, div_eq_inv_mul] using
    collapse_peak_density_eq hr hlam ht hμ hL

/-! ### 5. Boundary-layer ODE, rescaling, and overlap (`eq:k4_z`--`eq:k4_composite_BL`) -/

/-- Leading-order boundary-layer profile `H₀(z) = F_b (1 - exp(-μ₀ z / D))` (`eq:k4_H0`). -/
noncomputable def boundaryLayerProfile (D μ₀ Fb z : ℝ) : ℝ :=
  Fb * (1 - Real.exp (-(μ₀ * z / D)))

theorem boundaryLayerProfile_def (D μ₀ Fb z : ℝ) :
    boundaryLayerProfile D μ₀ Fb z = Fb * (1 - Real.exp (-(μ₀ * z / D))) := by rfl

@[simp]
theorem boundaryLayerProfile_apply (D μ₀ Fb z : ℝ) :
    boundaryLayerProfile D μ₀ Fb z = Fb * (1 - Real.exp (-(μ₀ * z / D))) := by rfl

theorem boundaryLayerProfile_zero (D μ₀ Fb : ℝ) :
    boundaryLayerProfile D μ₀ Fb 0 = 0 := by
  simp

theorem tendsto_boundaryLayerProfile_atTop {D μ₀ : ℝ} (hD : 0 < D) (hμ : 0 < μ₀) (Fb : ℝ) :
    Tendsto (boundaryLayerProfile D μ₀ Fb) atTop (𝓝 Fb) := by
  have hexp_arg : Tendsto (fun z : ℝ ↦ -(μ₀ * z / D)) atTop atBot := by
    have hmul : Tendsto (fun z : ℝ ↦ (μ₀ / D) * z) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hμ hD)
    simpa [mul_div_assoc', mul_comm] using tendsto_neg_atBot_iff.mpr hmul
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-(μ₀ * z / D))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexp_arg
  rw [show boundaryLayerProfile D μ₀ Fb = fun z ↦ Fb * (1 - Real.exp (-(μ₀ * z / D))) from
    funext (boundaryLayerProfile_apply D μ₀ Fb)]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul Fb

/-- `boundaryLayerProfile D μ₀ Fb` is `C^n` everywhere for every `n : WithTop ℕ∞`. -/
theorem contDiff_boundaryLayerProfile (D μ₀ Fb : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (boundaryLayerProfile D μ₀ Fb) := by
  have hdef : boundaryLayerProfile D μ₀ Fb =
      fun z ↦ Fb * (1 - Real.exp (-(μ₀ * z / D))) := rfl
  rw [hdef]
  exact contDiff_const.mul (contDiff_const.sub
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const D).neg))

/-- `boundaryLayerProfile` solves the leading boundary-layer ODE `D H₀'' + μ₀ H₀' = 0`
(`eq:k4_H0_ode`). -/
theorem boundaryLayerProfile_ode {D μ₀ : ℝ} (hD : D ≠ 0) (Fb z : ℝ) :
    D * deriv (deriv (boundaryLayerProfile D μ₀ Fb)) z +
      μ₀ * deriv (boundaryLayerProfile D μ₀ Fb) z = 0 := by
  have hderiv1 : ∀ w, deriv (boundaryLayerProfile D μ₀ Fb) w =
      Fb * (μ₀ / D) * Real.exp (-(μ₀ * w / D)) := by
    intro w
    have harg : HasDerivAt (fun t : ℝ ↦ -(μ₀ * t / D)) (-(μ₀ / D)) w := by
      refine (((hasDerivAt_id w).const_mul μ₀ |>.div_const D).neg).congr_deriv ?_
      ring
    refine (((harg.exp).const_sub 1).const_mul Fb).deriv.trans ?_
    ring
  have hderiv2 : deriv (deriv (boundaryLayerProfile D μ₀ Fb)) z =
      -(Fb * (μ₀ / D) ^ 2 * Real.exp (-(μ₀ * z / D))) := by
    have hfun : deriv (boundaryLayerProfile D μ₀ Fb) =
        fun w ↦ Fb * (μ₀ / D) * Real.exp (-(μ₀ * w / D)) := funext hderiv1
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -(μ₀ * t / D)) (-(μ₀ / D)) z := by
      refine (((hasDerivAt_id z).const_mul μ₀ |>.div_const D).neg).congr_deriv ?_
      ring
    refine ((harg.exp).const_mul (Fb * (μ₀ / D))).deriv.trans ?_
    ring
  rw [hderiv1, hderiv2]
  field_simp
  ring

/-- **Uniqueness of the boundary-layer profile** (`eq:k4_H0_ode`--`eq:k4_H0`):
any function continuous on `[0, ∞)` and twice differentiable on `(0, ∞)` satisfying
`D H'' + μ₀ H' = 0` (`D, μ₀ > 0`), `H(0) = 0`, and `H(z) → F_b` as `z → ∞` coincides with
`boundaryLayerProfile D μ₀ F_b` on `[0, ∞)`. -/
theorem eq_boundaryLayerProfile_of_ode {D μ₀ Fb : ℝ} {H : ℝ → ℝ}
    (hD : 0 < D) (hμ : 0 < μ₀)
    (hH_cont : ContinuousOn H (Ici 0))
    (hH_diff : ∀ z ∈ Ioi 0, DifferentiableAt ℝ H z ∧ DifferentiableAt ℝ (deriv H) z)
    (hH_ode : ∀ z ∈ Ioi 0, D * deriv (deriv H) z + μ₀ * deriv H z = 0)
    (hH_zero : H 0 = 0)
    (hH_lim : Tendsto H atTop (𝓝 Fb)) :
    EqOn H (boundaryLayerProfile D μ₀ Fb) (Ici 0) := by
  set C : ℝ := Real.exp (μ₀ / D) * deriv H 1
  have hderiv_eq : ∀ z ∈ Ioi (0 : ℝ), deriv H z = C * Real.exp (-(μ₀ * z / D)) := by
    intro z hz
    have h1 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul (J := Ioi (0 : ℝ))
      ordConnected_Ioi (g := fun _ ↦ -(μ₀ / D)) continuousOn_const (P := deriv H)
      (fun u hu ↦ by
        have hd : HasDerivAt (deriv H) (deriv (deriv H) u) u := (hH_diff u hu).2.hasDerivAt
        have hode : deriv (deriv H) u = -(μ₀ / D) * deriv H u := by
          have h := hH_ode u hu
          field_simp [hD.ne'] at h ⊢
          linarith
        rw [hode] at hd
        exact hd.hasDerivWithinAt)
      (s := 1) (t := z) zero_lt_one hz
    have hint : ∫ _ in (1 : ℝ)..z, -(μ₀ / D) = -(μ₀ / D) * (z - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hint, smul_eq_mul] at h1
    rw [h1]
    dsimp [C]
    calc
      Real.exp (-(μ₀ / D) * (z - 1)) * deriv H 1
        = Real.exp (-(μ₀ * z / D) + μ₀ / D) * deriv H 1 := by congr 2; ring
      _ = (Real.exp (-(μ₀ * z / D)) * Real.exp (μ₀ / D)) * deriv H 1 := by rw [Real.exp_add]
      _ = Real.exp (μ₀ / D) * deriv H 1 * Real.exp (-(μ₀ * z / D)) := by ring
  let q : ℝ → ℝ := fun z ↦ H z + (C * D / μ₀) * Real.exp (-(μ₀ * z / D))
  have hH_expr : ∀ z ∈ Ici (0 : ℝ),
      H z = (C * D / μ₀) * (1 - Real.exp (-(μ₀ * z / D))) := by
    intro z hz
    rcases hz.eq_or_lt with rfl | hz_pos
    · simp [hH_zero]
    · have hq_cont : ContinuousOn q (Icc 0 z) :=
        (hH_cont.mono Icc_subset_Ici_self).add (by fun_prop)
      have hq_deriv : ∀ u ∈ Ioo 0 z, HasDerivAt q 0 u := by
        intro u hu
        have hHu : HasDerivAt H (deriv H u) u := (hH_diff u hu.1).1.hasDerivAt
        have harg : HasDerivAt (fun t : ℝ ↦ -(μ₀ * t / D)) (-(μ₀ / D)) u := by
          refine (((hasDerivAt_id u).const_mul μ₀ |>.div_const D).neg).congr_deriv ?_
          ring
        have hexp : HasDerivAt (fun t : ℝ ↦ (C * D / μ₀) * Real.exp (-(μ₀ * t / D)))
            ((C * D / μ₀) * (Real.exp (-(μ₀ * u / D)) * -(μ₀ / D))) u :=
          (harg.exp).const_mul (C * D / μ₀)
        refine (hHu.add hexp).congr_deriv ?_
        rw [hderiv_eq u hu.1]
        field_simp [hD.ne', hμ.ne']
        ring
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope q 0 hz_pos hq_cont hq_deriv
      have hq_eq : q z = q 0 := by
        have hdiv0 : (q z - q 0) / (z - 0) = 0 := hc.symm
        rw [div_eq_zero_iff] at hdiv0
        rcases hdiv0 with h0 | h0
        · linarith
        · exact absurd h0 (sub_ne_zero.mpr hz_pos.ne')
      dsimp [q] at hq_eq
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, hH_zero, zero_add] at hq_eq
      linarith
  have hev_eq : H =ᶠ[atTop] fun z ↦ (C * D / μ₀) * (1 - Real.exp (-(μ₀ * z / D))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact hH_expr z hz
  have hFb_eq : C * D / μ₀ = Fb :=
    tendsto_nhds_unique (tendsto_boundaryLayerProfile_atTop hD hμ (C * D / μ₀))
      (hH_lim.congr' hev_eq)
  intro z hz
  rw [hH_expr z hz, hFb_eq, boundaryLayerProfile_def]

/-- `ContDiffOn ℝ 2 H (Ici 0)` specialization of `eq_boundaryLayerProfile_of_ode`. -/
theorem eq_boundaryLayerProfile_of_contDiffOn_ode {D μ₀ Fb : ℝ} {H : ℝ → ℝ}
    (hD : 0 < D) (hμ : 0 < μ₀)
    (hH_c2 : ContDiffOn ℝ 2 H (Ici 0))
    (hH_ode : ∀ z ∈ Ioi 0, D * deriv (deriv H) z + μ₀ * deriv H z = 0)
    (hH_zero : H 0 = 0)
    (hH_lim : Tendsto H atTop (𝓝 Fb)) :
    EqOn H (boundaryLayerProfile D μ₀ Fb) (Ici 0) := by
  have hH_Ioi : ContDiffOn ℝ (1 + 1) H (Ioi 0) := by
    have h := hH_c2.mono Ioi_subset_Ici_self
    rwa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
  have hsplit := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hH_Ioi
  refine eq_boundaryLayerProfile_of_ode hD hμ hH_c2.continuousOn ?_ hH_ode hH_zero hH_lim
  intro z hz
  exact ⟨hsplit.1.differentiableAt (Ioi_mem_nhds hz),
    (hsplit.2.2.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)⟩

/-- Boundary-layer ansatz `u(x, t) = L(t)⁻¹ * B((L(t) - x) / L(t)^2, L(t))` (`eq:k4_z`). -/
noncomputable def boundaryLayerDensity (B : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (L t)⁻¹ * B ((L t - x) / (L t) ^ 2) (L t)

theorem boundaryLayerDensity_def (B : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    boundaryLayerDensity B L x t = (L t)⁻¹ * B ((L t - x) / (L t) ^ 2) (L t) := by rfl

@[simp]
theorem boundaryLayerDensity_apply (B : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    boundaryLayerDensity B L x t = (L t)⁻¹ * B ((L t - x) / (L t) ^ 2) (L t) := by rfl

/-- Time derivative of `boundaryLayerDensity` in terms of `μ = -(L t)^2 * dL`. -/
theorem hasDerivAt_boundaryLayerDensity {B : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x t dL Bz Bε : ℝ} (hL_pos : 0 < L t) (hL : HasDerivAt L dL t)
    (hB : DifferentiableAt ℝ (Function.uncurry B) ((L t - x) / (L t) ^ 2, L t))
    (hBz : HasDerivAt (fun w ↦ B w (L t)) Bz ((L t - x) / (L t) ^ 2))
    (hBε : HasDerivAt (fun e ↦ B ((L t - x) / (L t) ^ 2) e) Bε (L t)) :
    let ε := L t
    let z := (ε - x) / ε ^ 2
    let μ := -ε ^ 2 * dL
    HasDerivAt (fun s ↦ boundaryLayerDensity B L x s)
      ((-μ * Bz + ε * μ * (B z ε + 2 * z * Bz) - ε ^ 2 * μ * Bε) / ε ^ 5) t := by
  intro ε z μ
  have hε : ε ≠ 0 := hL_pos.ne'
  have hinv : HasDerivAt (fun s ↦ (L s)⁻¹) (-dL / ε ^ 2) t := hL.inv hε
  have hz_deriv : HasDerivAt (fun s ↦ (L s - x) / (L s) ^ 2)
      (dL * (1 - 2 * ε * z) / ε ^ 2) t := by
    have hnum : HasDerivAt (fun s ↦ L s - x) dL t := hL.sub_const x
    have hden : HasDerivAt (fun s ↦ (L s) ^ 2) (2 * ε * dL) t := by
      refine ((hL.mul hL).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ sq (L s))).congr_deriv ?_
      dsimp [ε]; ring
    refine (hnum.div hden (pow_ne_zero 2 hε)).congr_deriv ?_
    change (dL * ε ^ 2 - (ε - x) * (2 * ε * dL)) / (ε ^ 2) ^ 2 = dL * (1 - 2 * ε * z) / ε ^ 2
    dsimp only [z]
    field_simp
  have hB_comp : HasDerivAt (fun s ↦ B ((L s - x) / (L s) ^ 2) (L s))
      ((dL * (1 - 2 * ε * z) / ε ^ 2) * Bz + dL * Bε) t :=
    hasDerivAt_uncurry_comp hz_deriv hL rfl rfl hB hBz hBε
  refine (hinv.mul hB_comp).congr_deriv ?_
  change (-dL / ε ^ 2) * B z ε + ε⁻¹ * ((dL * (1 - 2 * ε * z) / ε ^ 2) * Bz + dL * Bε) =
    (-μ * Bz + ε * μ * (B z ε + 2 * z * Bz) - ε ^ 2 * μ * Bε) / ε ^ 5
  dsimp only [μ, ε]
  field_simp
  ring

/-- Second spatial derivative of `boundaryLayerDensity` at fixed `t`. -/
theorem deriv_deriv_boundaryLayerDensity (B : ℝ → ℝ → ℝ) {L : ℝ → ℝ} {x t : ℝ}
    (hL_pos : 0 < L t) :
    deriv (deriv (fun w ↦ boundaryLayerDensity B L w t)) x =
      deriv (deriv (fun z ↦ B z (L t))) ((L t - x) / (L t) ^ 2) / (L t) ^ 5 := by
  set ε := L t
  have hε_eq : L t = ε := rfl
  have hε : ε ≠ 0 := hL_pos.ne'
  have hpt : ∀ w, -(ε ^ 2)⁻¹ * w + ε⁻¹ = (ε - w) / ε ^ 2 := by
    intro w; field_simp; ring
  have h1 : ∀ w, deriv (fun u ↦ boundaryLayerDensity B L u t) w =
      -(ε ^ 3)⁻¹ * deriv (fun z ↦ B z ε) ((ε - w) / ε ^ 2) := by
    intro w
    have hcomp : (fun u ↦ boundaryLayerDensity B L u t) =
        fun u ↦ ε⁻¹ * B (-(ε ^ 2)⁻¹ * u + ε⁻¹) ε := by
      ext u; simp only [boundaryLayerDensity_apply, hε_eq]; rw [← hpt u]
    rw [hcomp, deriv_const_mul_field]
    have hshift : (fun u ↦ B (-(ε ^ 2)⁻¹ * u + ε⁻¹) ε) =
        fun u ↦ (fun z ↦ B (z + ε⁻¹) ε) (-(ε ^ 2)⁻¹ * u) := rfl
    rw [hshift, deriv_comp_mul_left_real (fun z ↦ B (z + ε⁻¹) ε) (-(ε ^ 2)⁻¹) w,
      deriv_comp_add_const (fun z ↦ B z ε) ε⁻¹ (-(ε ^ 2)⁻¹ * w), hpt w]
    ring
  have hfun : deriv (fun u ↦ boundaryLayerDensity B L u t) =
      fun w ↦ -(ε ^ 3)⁻¹ * deriv (fun z ↦ B z ε) ((ε - w) / ε ^ 2) := funext h1
  have hshift2 : (fun w ↦ deriv (fun z ↦ B z ε) ((ε - w) / ε ^ 2)) =
      fun w ↦ (fun z ↦ deriv (fun z' ↦ B z' ε) (z + ε⁻¹)) (-(ε ^ 2)⁻¹ * w) := by
    ext w; congr 1; exact (hpt w).symm
  rw [hfun, deriv_const_mul_field, hshift2,
    deriv_comp_mul_left_real (fun z ↦ deriv (fun z' ↦ B z' ε) (z + ε⁻¹)) (-(ε ^ 2)⁻¹) x,
    deriv_comp_add_const (deriv (fun z' ↦ B z' ε)) ε⁻¹ (-(ε ^ 2)⁻¹ * x), hpt x]
  field_simp

/-- **Exact boundary-layer PDE rescaling equivalence** (`eq:k4_z`, `eq:k4_H0_ode`):
under `z = (ε - x) / ε^2` and `u(x, t) = ε⁻¹ B(z, ε)`, `u_t = D u_{xx} + λ u^4` holds iff
`D B_{zz} + μ B_z + ε λ B^4 = ε μ (B + 2 z B_z) - ε^2 μ B_ε`, showing that `D B_{zz} + μ B_z`
is leading order while `λ B^4` enters at `O(ε)`. -/
theorem exact_boundaryLayer_pde_iff {B : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {D lam x t dL Bz Bε Bzz : ℝ}
    (hL_pos : 0 < L t) (hL : HasDerivAt L dL t)
    (hB : DifferentiableAt ℝ (Function.uncurry B) ((L t - x) / (L t) ^ 2, L t))
    (hBz : HasDerivAt (fun w ↦ B w (L t)) Bz ((L t - x) / (L t) ^ 2))
    (hBε : HasDerivAt (fun e ↦ B ((L t - x) / (L t) ^ 2) e) Bε (L t))
    (hBzz : HasDerivAt (fun w ↦ deriv (fun z ↦ B z (L t)) w) Bzz ((L t - x) / (L t) ^ 2)) :
    let ε := L t
    let z := (ε - x) / ε ^ 2
    let μ := -ε ^ 2 * dL
    HasDerivAt (fun s ↦ boundaryLayerDensity B L x s)
      (D * deriv (deriv (fun w ↦ boundaryLayerDensity B L w t)) x +
        lam * (boundaryLayerDensity B L x t) ^ 4) t ↔
      D * Bzz + μ * Bz + ε * lam * (B z ε) ^ 4 =
        ε * μ * (B z ε + 2 * z * Bz) - ε ^ 2 * μ * Bε := by
  intro ε z μ
  have hε : ε ≠ 0 := hL_pos.ne'
  have hut := hasDerivAt_boundaryLayerDensity hL_pos hL hB hBz hBε
  have huxx : deriv (deriv (fun w ↦ boundaryLayerDensity B L w t)) x = Bzz / ε ^ 5 := by
    rw [deriv_deriv_boundaryLayerDensity B hL_pos, hBzz.deriv]
  have hrhs : D * deriv (deriv (fun w ↦ boundaryLayerDensity B L w t)) x +
      lam * (boundaryLayerDensity B L x t) ^ 4 =
      (D * Bzz + ε * lam * (B z ε) ^ 4) / ε ^ 5 := by
    rw [huxx, boundaryLayerDensity_apply]
    change D * (Bzz / ε ^ 5) + lam * (ε⁻¹ * B z ε) ^ 4 = _
    field_simp
  rw [hrhs]
  constructor
  · intro hpde
    have hmul := (div_left_inj₀ (pow_ne_zero 5 hε)).mp (hut.unique hpde)
    linarith
  · intro hbl
    have hmul : (-μ * Bz + ε * μ * (B z ε + 2 * z * Bz) - ε ^ 2 * μ * Bε) =
        D * Bzz + ε * lam * (B z ε) ^ 4 := by linarith
    have heq : (-μ * Bz + ε * μ * (B z ε + 2 * z * Bz) - ε ^ 2 * μ * Bε) / ε ^ 5 =
        (D * Bzz + ε * lam * (B z ε) ^ 4) / ε ^ 5 := by rw [hmul]
    exact heq ▸ hut

/-- **Matched-asymptotic overlap matching** (`eq:k4_composite_outer`, `eq:k4_composite_BL`):
in any regime where `(L - x) / L → 0` and `(L - x) / L^2 → +∞` with `L > 0` eventually, both the
outer leading profile `F₀(x / L)` and the boundary-layer profile `H₀((L - x) / L^2)` converge to
`F_b = F₀(1)`, and their difference converges to `0`. -/
theorem tendsto_outer_sub_boundaryLayer_overlap {α : Type*} {l : Filter α}
    {L x : α → ℝ} {r D lam : ℝ}
    (hr : -1 < r) (hD : 0 < D) (hlam : 0 < lam)
    (hL_pos : ∀ᶠ a in l, 0 < L a)
    (h_outer : Tendsto (fun a ↦ (L a - x a) / L a) l (𝓝 0))
    (h_inner : Tendsto (fun a ↦ (L a - x a) / (L a) ^ 2) l atTop) :
    Tendsto (fun a ↦ outerLeadingProfile r (x a / L a)) l (𝓝 (outerLeadingProfile r 1)) ∧
    Tendsto (fun a ↦ boundaryLayerProfile D (outerCollapseRate lam r)
      (outerLeadingProfile r 1) ((L a - x a) / (L a) ^ 2)) l
      (𝓝 (outerLeadingProfile r 1)) ∧
    Tendsto (fun a ↦ outerLeadingProfile r (x a / L a) -
      boundaryLayerProfile D (outerCollapseRate lam r)
        (outerLeadingProfile r 1) ((L a - x a) / (L a) ^ 2)) l (𝓝 0) := by
  have hy_lim : Tendsto (fun a ↦ x a / L a) l (𝓝 1) := by
    have h1sub : Tendsto (fun a ↦ 1 - (L a - x a) / L a) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_outer
    rw [sub_zero] at h1sub
    refine h1sub.congr' ?_
    filter_upwards [hL_pos] with a ha
    field_simp [ha.ne']
    ring
  have hF_cont : ContinuousAt (outerLeadingProfile r) 1 := by
    have h1r : 0 < 1 + r * (1 : ℝ) ^ 3 := by linarith
    exact (hasDerivAt_outerLeadingProfile h1r).continuousAt
  have h1 : Tendsto (fun a ↦ outerLeadingProfile r (x a / L a)) l
      (𝓝 (outerLeadingProfile r 1)) :=
    hF_cont.tendsto.comp hy_lim
  have h2 : Tendsto (fun a ↦ boundaryLayerProfile D (outerCollapseRate lam r)
      (outerLeadingProfile r 1) ((L a - x a) / (L a) ^ 2)) l
      (𝓝 (outerLeadingProfile r 1)) :=
    (tendsto_boundaryLayerProfile_atTop hD (outerCollapseRate_pos hlam hr)
      (outerLeadingProfile r 1)).comp h_inner
  refine ⟨h1, h2, ?_⟩
  simpa only [sub_self] using h1.sub h2

/-- The overlap hypotheses `L > 0`, `(L - x) / L → 0`, and `(L - x) / L^2 → +∞` automatically
force `L → 0⁺`. -/
theorem tendsto_nhdsWithin_zero_of_overlap {α : Type*} {l : Filter α} {L x : α → ℝ}
    (hL_pos : ∀ᶠ a in l, 0 < L a)
    (h_outer : Tendsto (fun a ↦ (L a - x a) / L a) l (𝓝 0))
    (h_inner : Tendsto (fun a ↦ (L a - x a) / (L a) ^ 2) l atTop) :
    Tendsto L l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, hL_pos⟩
  have hinv : Tendsto (fun a ↦ ((L a - x a) / (L a) ^ 2)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h_inner
  have hprod : Tendsto (fun a ↦ ((L a - x a) / L a) * ((L a - x a) / (L a) ^ 2)⁻¹) l (𝓝 0) := by
    simpa only [mul_zero] using h_outer.mul hinv
  refine hprod.congr' ?_
  have h_pos_inner : ∀ᶠ a in l, 0 < (L a - x a) / (L a) ^ 2 :=
    h_inner.eventually (eventually_gt_atTop 0)
  filter_upwards [hL_pos, h_pos_inner] with a ha hia
  have hdiff_ne : L a - x a ≠ 0 := by
    intro h0
    simp [h0] at hia
  field_simp [ha.ne', hdiff_ne]

end

end Papers.arxiv_2605_29958
