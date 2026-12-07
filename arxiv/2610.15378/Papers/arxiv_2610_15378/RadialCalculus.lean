module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "The sharp constant in the Chang--Marshall inequality", arXiv:2610.15378 (v2),
   https://arxiv.org/abs/2610.15378v2. Original paper copyright (c) 2026 Rupert L. Frank and
   Paata Ivanisvili, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_15378.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial Dilation Calculus and Small-Radius Asymptotics (`arXiv:2610.15378`)

Develops the radial dilation differential calculus and small-radius asymptotics on the open unit
disk `Metric.ball (0 : ℂ) 1` for Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the
Chang--Marshall inequality* (`arXiv:2610.15378v2`).

## Main declarations

* `Complex.radialBoundaryDerivEnergy`, `Complex.radialBoundaryDerivEnergy_def`,
  `Complex.radialBoundaryDerivEnergy_nonneg`, `Complex.deriv_normalizedRadialDilation`,
  `Complex.hasSum_radialBoundaryDerivEnergy`, `Complex.radialBoundaryDerivEnergy_eq_tsum_div`,
  `Complex.radialBoundaryDerivEnergy_pos`,
  `Complex.hasDerivAt_dirichletIntegral_comp_mul_eq_boundaryEnergy`:
  boundary derivative energy $A_r = \int_{\mathbb{T}} \|g_r'\|^2\,\mathrm{d}\mu$, its Parseval
  series representation, positivity, and the radial logarithmic derivative identity
  $r\,\frac{\mathrm{d}}{\mathrm{d}r} D(f(r\,\cdot)) = 2\,D(f(r\,\cdot))\,A_r$.
* `Complex.hasDerivAt_normalizedRadialDilation`,
  `Complex.hasDerivAt_changMarshallFunctional_normalizedRadialDilation`,
  `Complex.integral_exp_mul_norm_sq_normalizedRadialDilation_pos`:
  pointwise radial differential equation $r\,\partial_r g_r = z\,g_r' - A_r\,g_r$ on
  `Metric.closedBall (0 : ℂ) 1`, Leibniz differentiation under the circle integral for the
  Chang--Marshall functional $J(g_r)$, and strict positivity of
  $\int_{\mathbb{T}} e^{\|g_r\|^2}\|g_r\|^2\,\mathrm{d}\mu$.
* `Complex.tendstoUniformlyOn_normalizedRadialDilation_nhdsGT_zero`,
  `Complex.tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero`:
  uniform convergence of $g_r(z)$ on `Metric.closedBall (0 : ℂ) 1` to
  $\frac{a_m}{\|a_m\|}\frac{z^m}{\sqrt{m}}$ as $r \to 0^+$ and the resulting boundary functional
  limit $\lim_{r \downarrow 0} J(g_r) = e^{1/m}$.

## Source correspondence

* `main__CM_.tex` (`arXiv:2610.15378v2`):
  - Section 3 (`\label{sec:radial}`, lines 247--253): `Complex.radialBoundaryDerivEnergy`,
    `Complex.hasSum_radialBoundaryDerivEnergy`, `Complex.radialBoundaryDerivEnergy_eq_tsum_div`,
    `Complex.hasDerivAt_dirichletIntegral_comp_mul_eq_boundaryEnergy`.
  - Section 3 (`\eqref{eq:radial-equation}` and `\eqref{eq:monotonicity}`, lines 255--263):
    `Complex.hasDerivAt_normalizedRadialDilation`,
    `Complex.hasDerivAt_changMarshallFunctional_normalizedRadialDilation`,
    `Complex.integral_exp_mul_norm_sq_normalizedRadialDilation_pos`.
  - Section 3 (`\label{prop:monotonicity}`, lines 225--227 and 272--277):
    `Complex.tendstoUniformlyOn_normalizedRadialDilation_nhdsGT_zero`,
    `Complex.tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal Interval

namespace Complex

/-! ### 1. Boundary Derivative Energy and Dirichlet Radial Derivative -/

section BoundaryDerivEnergy

/-- Boundary derivative energy $A_r = \int_{\mathbb{T}} \|(g_r)'(z)\|^2\,\mathrm{d}\mu(z)$ of the
normalized radial dilation `Complex.normalizedRadialDilation f r` with respect to
`Complex.unitCircleMeasure`. -/
def radialBoundaryDerivEnergy (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ z, ‖deriv (normalizedRadialDilation f r) z‖ ^ 2 ∂unitCircleMeasure

/-- Definitional expansion of `Complex.radialBoundaryDerivEnergy`. -/
theorem radialBoundaryDerivEnergy_def (f : ℂ → ℂ) (r : ℝ) :
    radialBoundaryDerivEnergy f r =
      ∫ z, ‖deriv (normalizedRadialDilation f r) z‖ ^ 2 ∂unitCircleMeasure := by
  rfl

/-- The boundary derivative energy `Complex.radialBoundaryDerivEnergy` is always nonnegative. -/
theorem radialBoundaryDerivEnergy_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ radialBoundaryDerivEnergy f r := by
  rw [radialBoundaryDerivEnergy_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For the zero function, `Complex.radialBoundaryDerivEnergy` vanishes. -/
@[simp, grind =]
theorem radialBoundaryDerivEnergy_zero_left (r : ℝ) :
    radialBoundaryDerivEnergy 0 r = 0 := by
  have hd : normalizedRadialDilation 0 r = fun _ ↦ 0 := by
    ext z; simp [normalizedRadialDilation_def]
  simp [radialBoundaryDerivEnergy_def, hd]

/-- At radius `0`, `Complex.radialBoundaryDerivEnergy` vanishes. -/
@[simp, grind =]
theorem radialBoundaryDerivEnergy_zero_right (f : ℂ → ℂ) :
    radialBoundaryDerivEnergy f 0 = 0 := by
  have hd : normalizedRadialDilation f 0 = fun _ ↦ 0 := by
    ext z; simp [normalizedRadialDilation_def, dirichletIntegral_const]
  simp [radialBoundaryDerivEnergy_def, hd]

/-- Spatial complex derivative of `Complex.normalizedRadialDilation`:
$(g_r)'(z) = (r / \sqrt{D(f(r\,\cdot))})\,f'(r z)$. -/
theorem deriv_normalizedRadialDilation (f : ℂ → ℂ) (r : ℝ) (z : ℂ) :
    deriv (normalizedRadialDilation f r) z =
      ((r / Real.sqrt (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) : ℝ) : ℂ) *
        deriv f ((r : ℂ) * z) := by
  set D : ℝ := dirichletIntegral (fun w ↦ f ((r : ℂ) * w))
  have hfun : normalizedRadialDilation f r =
      fun w : ℂ ↦ (((Real.sqrt D : ℝ)⁻¹ : ℝ) : ℂ) * f ((r : ℂ) * w) := by
    ext w; rw [normalizedRadialDilation_def, div_eq_mul_inv, mul_comm]; push_cast; rfl
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left]; push_cast; ring

private lemma integral_exp_int_mul_I_mul (m : ℤ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℂ) * Complex.I) * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp; field_simp [hpi]
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

private lemma unitCircleParam_pow_mul_star_pow (n k : ℕ) (θ : ℝ) :
    unitCircleParam θ ^ n * star (unitCircleParam θ ^ k) =
      Complex.exp ((((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [unitCircleParam_def, star_pow, ← Complex.exp_nat_mul, star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma fourier_coeff_of_analyticOnNhd {g : ℂ → ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k) =
      diskTaylorCoeff g k * (r : ℂ) ^ k := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    (diskTaylorCoeff g n * ((r : ℂ) * unitCircleParam θ) ^ n) * star (unitCircleParam θ ^ k)
  have hmem : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hr1
  have hsum : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ k)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ‖diskTaylorCoeff g n‖ * r ^ n) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) := by
        dsimp [F]; have huc := continuous_unitCircleParam; fun_prop
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun θ _ ↦ ?_
      dsimp [F]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr0,
        norm_unitCircleParam, one_pow, mul_one, le_refl]
    · exact ae_of_all _ fun _ _ ↦ summable_norm_diskTaylorCoeff_mul_pow hg hr0 hr1
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun θ _ ↦ (hasSum_diskTaylorCoeff_mul_pow_unit hg (hmem θ)).mul_right _
  have hmul := hsum.mul_left ((2 * Real.pi : ℂ)⁻¹)
  have heq : (fun n : ℕ ↦ ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ) =
      fun n : ℕ ↦ if n = k then diskTaylorCoeff g k * (r : ℂ) ^ k else 0 := by
    ext n
    have hFn : (fun θ : ℝ ↦ F n θ) =
        fun θ : ℝ ↦ (diskTaylorCoeff g n * (r : ℂ) ^ n) *
          (unitCircleParam θ ^ n * star (unitCircleParam θ ^ k)) := by
      ext θ; dsimp [F]; rw [mul_pow]; ring
    rw [hFn, intervalIntegral.integral_const_mul, mul_left_comm]
    simp_rw [unitCircleParam_pow_mul_star_pow n k]
    rw [integral_exp_int_mul_I_mul ((n : ℤ) - (k : ℤ))]
    split_ifs with hnk hnk_z
    · obtain rfl : n = k := by omega
      rw [mul_one]
    · exfalso; omega
    · exfalso; omega
    · rw [mul_zero]
  rw [heq] at hmul
  exact hmul.unique (hasSum_ite_eq k (diskTaylorCoeff g k * (r : ℂ) ^ k))

private lemma hasSum_circle_norm_sq_of_analyticOnNhd {g : ℂ → ℂ} {r : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖diskTaylorCoeff g n‖ ^ 2 * r ^ (2 * n))
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2) := by
  have hmem : ∀ θ : ℝ, (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    exact hr1
  have hg_cont : Continuous (fun θ : ℝ ↦ g ((r : ℂ) * unitCircleParam θ)) :=
    hg.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) hmem
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn : ContinuousOn _ (Icc (0 : ℝ) (2 * Real.pi)))
  set M : ℝ := max B 0
  have hM : ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi), ‖g ((r : ℂ) * unitCircleParam θ)‖ ≤ M :=
    fun θ hθ ↦ (hB θ (uIcc_of_le Real.two_pi_pos.le ▸ uIoc_subset_uIcc hθ)).trans (le_max_left _ _)
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    g ((r : ℂ) * unitCircleParam θ) *
      star (diskTaylorCoeff g n * ((r : ℂ) * unitCircleParam θ) ^ n)
  have hnorm_sq : ∀ θ : ℝ, ((‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) =
      g ((r : ℂ) * unitCircleParam θ) * star (g ((r : ℂ) * unitCircleParam θ)) := fun θ ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsum : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ M * (‖diskTaylorCoeff g n‖ * r ^ n)) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) :=
        hg_cont.mul ((continuous_const.mul
          ((continuous_const.mul continuous_unitCircleParam).pow n)).star)
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun θ hθ ↦ ?_
      dsimp [F]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_of_nonneg hr0,
        norm_unitCircleParam, mul_one]
      exact mul_le_mul_of_nonneg_right (hM θ hθ) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    · exact ae_of_all _ fun _ _ ↦ (summable_norm_diskTaylorCoeff_mul_pow hg hr0 hr1).mul_left M
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ _ ↦ ?_
      rw [hnorm_sq θ]
      have hstar : HasSum (fun n : ℕ ↦ star (diskTaylorCoeff g n *
          ((r : ℂ) * unitCircleParam θ) ^ n)) (star (g ((r : ℂ) * unitCircleParam θ))) :=
        Complex.conjCLE.toContinuousLinearMap.hasSum
          (hasSum_diskTaylorCoeff_mul_pow_unit hg (hmem θ))
      exact (hstar.mul_left (g ((r : ℂ) * unitCircleParam θ))).congr_fun fun n ↦ by dsimp [F]
  have hmul := hsum.mul_left ((2 * Real.pi : ℂ)⁻¹)
  have hmul' : HasSum (fun n : ℕ ↦ ((‖diskTaylorCoeff g n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ))
      ((((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) := by
    have hrhs : ((2 * Real.pi : ℂ)⁻¹) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g ((r : ℂ) * unitCircleParam θ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]; push_cast; rfl
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hFn : (fun θ : ℝ ↦ F n θ) =
        fun θ : ℝ ↦ (star (diskTaylorCoeff g n) * (r : ℂ) ^ n) *
          (g ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ n)) := by
      ext θ; dsimp [F]; simp only [mul_pow, map_mul, map_pow, Complex.conj_ofReal]; ring
    rw [hFn, intervalIntegral.integral_const_mul, mul_left_comm,
      fourier_coeff_of_analyticOnNhd hg hr0 hr1 n]
    have hconj : star (diskTaylorCoeff g n) * diskTaylorCoeff g n =
        ((‖diskTaylorCoeff g n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    symm
    calc
      (star (diskTaylorCoeff g n) * (r : ℂ) ^ n) * (diskTaylorCoeff g n * (r : ℂ) ^ n)
          = (star (diskTaylorCoeff g n) * diskTaylorCoeff g n) * ((r : ℂ) ^ n * (r : ℂ) ^ n) := by
              ring
      _ = ((‖diskTaylorCoeff g n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) := by
              rw [hconj, ← pow_add, ← two_mul]; push_cast; rfl
  exact Complex.reCLM.hasSum hmul'

/-- Parseval power-series identity for `Complex.radialBoundaryDerivEnergy`: for `f` analytic and
not identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, and `r ∈ Set.Ioo (0 : ℝ) 1`,
`A_r` is the sum of `n ^ 2 * ‖a_n‖ ^ 2 * r ^ (2 * n) / D(f(r·))`. -/
theorem hasSum_radialBoundaryDerivEnergy {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      ((n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) /
        dirichletIntegral (fun w ↦ f ((r : ℂ) * w)))
      (radialBoundaryDerivEnergy f r) := by
  set D : ℝ := dirichletIntegral (fun w ↦ f ((r : ℂ) * w))
  have hD_pos : 0 < D := dirichletIntegral_comp_mul_pos hf hne hf0 hr
  have hparseval := (hasSum_circle_norm_sq_of_analyticOnNhd hf.deriv hr.1.le hr.2).mul_left
    (r ^ 2 / D)
  have hint_eq : (r ^ 2 / D) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv f ((r : ℂ) * unitCircleParam θ)‖ ^ 2) = radialBoundaryDerivEnergy f r := by
    rw [radialBoundaryDerivEnergy_def, integral_unitCircleMeasure_eq, smul_eq_mul]
    have hpt : (fun θ : ℝ ↦ ‖deriv (normalizedRadialDilation f r) (unitCircleParam θ)‖ ^ 2) =
        fun θ : ℝ ↦ (r ^ 2 / D) * ‖deriv f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 := by
      ext θ
      rw [deriv_normalizedRadialDilation, norm_mul,
        Complex.norm_of_nonneg (div_nonneg hr.1.le (Real.sqrt_nonneg D)),
        mul_pow, div_pow, Real.sq_sqrt hD_pos.le]
    rw [hpt, intervalIntegral.integral_const_mul]
    ring
  rw [hint_eq] at hparseval
  have hcoeff : ∀ n : ℕ, ‖diskTaylorCoeff (deriv f) n‖ =
      (n + 1 : ℝ) * ‖diskTaylorCoeff f (n + 1)‖ := fun n ↦ by
    have hc : diskTaylorCoeff (deriv f) n = (n + 1 : ℂ) * diskTaylorCoeff f (n + 1) := by
      rw [diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_succ', Nat.factorial_succ]
      have hn1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      push_cast
      field_simp [hn1]
    rw [hc, norm_mul,
      show (n + 1 : ℂ) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  let term : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) / D
  have hshift : HasSum (fun n : ℕ ↦ term (n + 1)) (radialBoundaryDerivEnergy f r) := by
    refine hparseval.congr_fun fun n ↦ ?_
    dsimp [term]
    rw [hcoeff n, mul_pow, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; push_cast; ring
  have h0 : ∑ i ∈ Finset.range 1, term i = 0 := by simp [term]
  rw [← sub_zero (radialBoundaryDerivEnergy f r), ← h0] at hshift
  exact (hasSum_nat_add_iff' 1).mp hshift

/-- Series quotient formula for `Complex.radialBoundaryDerivEnergy`: for `f` analytic and not
identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, and `r ∈ Set.Ioo (0 : ℝ) 1`,
`A_r = (∑' n, n ^ 2 * ‖a_n‖ ^ 2 * r ^ (2 * n)) / D(f(r·))`. -/
theorem radialBoundaryDerivEnergy_eq_tsum_div {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialBoundaryDerivEnergy f r =
      (∑' n : ℕ, (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) /
        dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) := by
  rw [← (hasSum_radialBoundaryDerivEnergy hf hne hf0 hr).tsum_eq, tsum_div_const]

/-- Strict positivity of `Complex.radialBoundaryDerivEnergy` for `r ∈ Set.Ioo (0 : ℝ) 1` when `f`
is analytic and not identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`. -/
theorem radialBoundaryDerivEnergy_pos {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < radialBoundaryDerivEnergy f r := by
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  let m : ℕ := analyticOrderNatAt f 0
  have hm_ge : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have hcoeff_ne : diskTaylorCoeff f m ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have hD_pos : 0 < dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) :=
    dirichletIntegral_comp_mul_pos hf hne hf0 hr
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge
  have hterm_pos : 0 < ((m : ℝ) ^ 2 * ‖diskTaylorCoeff f m‖ ^ 2 * r ^ (2 * m)) /
      dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hm_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hcoeff_ne))) (pow_pos hr.1 (2 * m))) hD_pos
  have hsum := hasSum_radialBoundaryDerivEnergy hf hne hf0 hr
  refine (hterm_pos.trans_le (hsum.summable.le_tsum m fun k _ ↦ ?_)).trans_eq hsum.tsum_eq
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (pow_nonneg hr.1.le (2 * k))) hD_pos.le

/-- Radial derivative of the dilated Dirichlet integral in terms of
`Complex.radialBoundaryDerivEnergy`: for `f` analytic and not identically zero on
`Metric.ball (0 : ℂ) 1` with `f 0 = 0`, and `r ∈ Set.Ioo (0 : ℝ) 1`,
`d/dr D(f(r·)) = (2 / r) * D(f(r·)) * A_r`. -/
theorem hasDerivAt_dirichletIntegral_comp_mul_eq_boundaryEnergy {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ dirichletIntegral (fun w ↦ f ((s : ℂ) * w)))
      ((2 / r) * dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) *
        radialBoundaryDerivEnergy f r) r := by
  have hD_pos : 0 < dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) :=
    dirichletIntegral_comp_mul_pos hf hne hf0 hr
  refine (hasDerivAt_dirichletIntegral_comp_mul hf hr).congr_deriv ?_
  rw [radialBoundaryDerivEnergy_eq_tsum_div hf hne hf0 hr, mul_assoc,
    mul_div_cancel₀ _ hD_pos.ne']

end BoundaryDerivEnergy

/-! ### 2. Radial Differential Equation and Functional Derivative -/

section RadialEquation

/-- Pointwise radial differential equation for `Complex.normalizedRadialDilation` on
`Metric.closedBall (0 : ℂ) 1`: for `r ∈ Set.Ioo (0 : ℝ) 1` and `z ∈ Metric.closedBall (0 : ℂ) 1`,
$\partial_r g_r(z) = r^{-1}\bigl(z\,g_r'(z) - A_r\,g_r(z)\bigr)$. -/
theorem hasDerivAt_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasDerivAt (fun s : ℝ ↦ normalizedRadialDilation f s z)
      (((r : ℂ)⁻¹) * (z * deriv (normalizedRadialDilation f r) z -
        (radialBoundaryDerivEnergy f r : ℂ) * normalizedRadialDilation f r z)) r := by
  let D : ℝ → ℝ := fun s ↦ dirichletIntegral (fun w ↦ f ((s : ℂ) * w))
  have hD_pos : 0 < D r := dirichletIntegral_comp_mul_pos hf hne hf0 hr
  have hsqrt_pos : 0 < Real.sqrt (D r) := Real.sqrt_pos.mpr hD_pos
  have hrz_mem : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    calc
      r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz1 hr.1.le
      _ = r := mul_one r
      _ < 1 := hr.2
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z r := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • z) ((1 : ℝ) • z) r := (hasDerivAt_id r).smul_const z
    rwa [one_smul, show (fun s : ℝ ↦ s • z) = fun s : ℝ ↦ (s : ℂ) * z by
      ext s; exact Complex.real_smul] at hsm
  have hf_at : HasDerivAt f (deriv f ((r : ℂ) * z)) ((r : ℂ) * z) :=
    (hf ((r : ℂ) * z) hrz_mem).differentiableAt.hasDerivAt
  have hnum : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((r : ℂ) * z)) r := by
    simpa only [Function.comp_def, smul_eq_mul] using hf_at.scomp r hlin
  have hD_deriv : HasDerivAt D ((2 / r) * D r * radialBoundaryDerivEnergy f r) r :=
    hasDerivAt_dirichletIntegral_comp_mul_eq_boundaryEnergy hf hne hf0 hr
  have hsqrt_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (D s))
      (((2 / r) * D r * radialBoundaryDerivEnergy f r) / (2 * Real.sqrt (D r))) r :=
    hD_deriv.sqrt hD_pos.ne'
  have hinv_deriv := hsqrt_deriv.inv hsqrt_pos.ne'
  have hsmul : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (D s))⁻¹ • f ((s : ℂ) * z))
      ((Real.sqrt (D r))⁻¹ • (z * deriv f ((r : ℂ) * z)) +
        (-(((2 / r) * D r * radialBoundaryDerivEnergy f r) / (2 * Real.sqrt (D r))) /
          Real.sqrt (D r) ^ 2) • f ((r : ℂ) * z)) r :=
    hinv_deriv.smul hnum
  have hfun : (fun s : ℝ ↦ (Real.sqrt (D s))⁻¹ • f ((s : ℂ) * z)) =
      fun s : ℝ ↦ normalizedRadialDilation f s z := by
    ext s; rw [normalizedRadialDilation_def, Complex.real_smul, div_eq_mul_inv, mul_comm]
    push_cast; rfl
  rw [hfun] at hsmul
  refine hsmul.congr_deriv ?_
  rw [deriv_normalizedRadialDilation, normalizedRadialDilation_def,
    Complex.real_smul, Complex.real_smul]
  change (((Real.sqrt (D r))⁻¹ : ℝ) : ℂ) * (z * deriv f ((r : ℂ) * z)) +
      ((-(((2 / r) * D r * radialBoundaryDerivEnergy f r) / (2 * Real.sqrt (D r))) /
        Real.sqrt (D r) ^ 2 : ℝ) : ℂ) * f ((r : ℂ) * z) =
    ((r : ℂ)⁻¹) * (z * (((r / Real.sqrt (D r) : ℝ) : ℂ) * deriv f ((r : ℂ) * z)) -
      (radialBoundaryDerivEnergy f r : ℂ) *
        (f ((r : ℂ) * z) / ((Real.sqrt (D r) : ℝ) : ℂ)))
  have hsq : Real.sqrt (D r) ^ 2 = D r := Real.sq_sqrt hD_pos.le
  have hcoef : -(((2 / r) * D r * radialBoundaryDerivEnergy f r) / (2 * Real.sqrt (D r))) /
      Real.sqrt (D r) ^ 2 = -(radialBoundaryDerivEnergy f r / (r * Real.sqrt (D r))) := by
    rw [hsq]; field_simp [hr.1.ne', hD_pos.ne', hsqrt_pos.ne']
  rw [hcoef]
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hsq_c : ((Real.sqrt (D r) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  push_cast; field_simp [hr_c, hsq_c]; ring

private lemma hasDerivAt_exp_norm_sq {h : ℝ → ℂ} {h' : ℂ} {s : ℝ}
    (hh : HasDerivAt h h' s) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (‖h t‖ ^ 2))
      (Real.exp (‖h s‖ ^ 2) * (2 * (h' * star (h s)).re)) s := by
  have hre : HasDerivAt (fun t : ℝ ↦ (h t).re) h'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hh
  have him : HasDerivAt (fun t : ℝ ↦ (h t).im) h'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hh
  have hnsq_eq : (fun t : ℝ ↦ ‖h t‖ ^ 2) = fun t : ℝ ↦ (h t).re ^ 2 + (h t).im ^ 2 := by
    ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnsq : HasDerivAt (fun t : ℝ ↦ ‖h t‖ ^ 2) (2 * (h' * star (h s)).re) s := by
    rw [hnsq_eq]
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simpa only [Function.comp_def] using (Real.hasDerivAt_exp (‖h s‖ ^ 2)).comp s hnsq

private lemma continuousOn_radialBoundaryDerivEnergy {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < 1) :
    ContinuousOn (fun s : ℝ ↦ radialBoundaryDerivEnergy f s) (Icc r₁ r₂) := by
  have hnum : ContinuousOn
      (fun s : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * s ^ (2 * n))
      (Icc r₁ r₂) := by
    rcases le_or_gt r₁ r₂ with hle | hgt
    · have hr₂0 : 0 ≤ r₂ := hr₁.le.trans hle
      refine continuousOn_tsum (fun n ↦ by fun_prop)
        (summable_sq_mul_norm_sq_diskTaylorCoeff_mul_pow hf hr₂0 hr₂) fun n s hs ↦ ?_
      have hs0 : 0 ≤ s := hr₁.le.trans hs.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs.2 (2 * n)) (by positivity)
    · rw [Icc_eq_empty (not_le.mpr hgt)]
      exact continuousOn_empty _
  have hden : ContinuousOn (fun s : ℝ ↦ dirichletIntegral (fun w ↦ f ((s : ℂ) * w)))
      (Icc r₁ r₂) := by
    intro s hs
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hr₁.trans_le hs.1, hs.2.trans_lt hr₂⟩
    exact (hasDerivAt_dirichletIntegral_comp_mul hf hs_mem).continuousAt.continuousWithinAt
  have hdiv : ContinuousOn
      (fun s : ℝ ↦
        (∑' n : ℕ, (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * s ^ (2 * n)) /
          dirichletIntegral (fun w ↦ f ((s : ℂ) * w)))
      (Icc r₁ r₂) :=
    hnum.div hden fun s hs ↦
      (dirichletIntegral_comp_mul_pos hf hne hf0 ⟨hr₁.trans_le hs.1, hs.2.trans_lt hr₂⟩).ne'
  refine hdiv.congr fun s hs ↦ ?_
  exact radialBoundaryDerivEnergy_eq_tsum_div hf hne hf0 ⟨hr₁.trans_le hs.1, hs.2.trans_lt hr₂⟩

private lemma continuous_normalizedRadialDilation_unitCircleParam {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun θ : ℝ ↦ normalizedRadialDilation f r (unitCircleParam θ)) :=
  (analyticOnNhd_normalizedRadialDilation hf hr).continuousOn.comp_continuous
    continuous_unitCircleParam fun θ ↦
      sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)

private lemma continuous_deriv_normalizedRadialDilation_unitCircleParam {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun θ : ℝ ↦ deriv (normalizedRadialDilation f r) (unitCircleParam θ)) :=
  (analyticOnNhd_normalizedRadialDilation hf hr).deriv.continuousOn.comp_continuous
    continuous_unitCircleParam fun θ ↦
      sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)

private def changMarshallRadialDerivIntegrand (f : ℂ → ℂ) (s θ : ℝ) : ℝ :=
  (2 / s) *
    (Real.exp (‖normalizedRadialDilation f s (unitCircleParam θ)‖ ^ 2) *
      (unitCircleParam θ * deriv (normalizedRadialDilation f s) (unitCircleParam θ) *
        star (normalizedRadialDilation f s (unitCircleParam θ))).re -
      radialBoundaryDerivEnergy f s *
        (Real.exp (‖normalizedRadialDilation f s (unitCircleParam θ)‖ ^ 2) *
          ‖normalizedRadialDilation f s (unitCircleParam θ)‖ ^ 2))

private lemma continuousOn_changMarshallRadialDerivIntegrand {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr₂_lt : r₂ < 1) :
    ContinuousOn (Function.uncurry (changMarshallRadialDerivIntegrand f))
      (Icc r₁ r₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  let K : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hIcc_sub : ∀ s ∈ Icc r₁ r₂, s ∈ Ioo (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hr₁_pos.trans_le hs.1, hs.2.trans_lt hr₂_lt⟩
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircleParam p.2) K (ball (0 : ℂ) 1) := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    have hs' := hIcc_sub s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs'.1.le, norm_unitCircleParam, mul_one]
    exact hs'.2
  have hmul_c : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircleParam p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_unitCircleParam.comp continuous_snd)
  have hf_K : ContinuousOn (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) * unitCircleParam p.2)) K :=
    hf.continuousOn.comp hmul_c.continuousOn hmaps
  have hdf_K : ContinuousOn (fun p : ℝ × ℝ ↦ deriv f ((p.1 : ℂ) * unitCircleParam p.2)) K :=
    hf.deriv.continuousOn.comp hmul_c.continuousOn hmaps
  have hD_Icc : ContinuousOn
      (fun s : ℝ ↦ dirichletIntegral (fun w ↦ f ((s : ℂ) * w))) (Icc r₁ r₂) :=
    fun s hs ↦
      (hasDerivAt_dirichletIntegral_comp_mul hf (hIcc_sub s hs)).continuousAt.continuousWithinAt
  have hsqrt_K : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.sqrt (dirichletIntegral (fun w ↦ f ((p.1 : ℂ) * w)))) K :=
    Real.continuous_sqrt.comp_continuousOn (hD_Icc.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
  have hsqrt_ne : ∀ p ∈ K,
      Real.sqrt (dirichletIntegral (fun w ↦ f ((p.1 : ℂ) * w))) ≠ 0 :=
    fun p hp ↦ (Real.sqrt_pos.mpr
      (dirichletIntegral_comp_mul_pos hf hne hf0 (hIcc_sub p.1 hp.1))).ne'
  have hg_K : ContinuousOn
      (fun p : ℝ × ℝ ↦ normalizedRadialDilation f p.1 (unitCircleParam p.2)) K := by
    have heq : (fun p : ℝ × ℝ ↦ normalizedRadialDilation f p.1 (unitCircleParam p.2)) =
        fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) * unitCircleParam p.2) /
          ((Real.sqrt (dirichletIntegral (fun w ↦ f ((p.1 : ℂ) * w))) : ℝ) : ℂ) := by
      ext p; exact normalizedRadialDilation_def _ _ _
    rw [heq]
    exact hf_K.div (Complex.continuous_ofReal.comp_continuousOn hsqrt_K)
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (hsqrt_ne p hp)
  have hdg_K : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (normalizedRadialDilation f p.1) (unitCircleParam p.2)) K := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (normalizedRadialDilation f p.1) (unitCircleParam p.2)) =
        fun p : ℝ × ℝ ↦
          ((p.1 / Real.sqrt (dirichletIntegral (fun w ↦ f ((p.1 : ℂ) * w))) : ℝ) : ℂ) *
            deriv f ((p.1 : ℂ) * unitCircleParam p.2) := by
      ext p; exact deriv_normalizedRadialDilation _ _ _
    rw [heq]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuous_fst.continuousOn.div hsqrt_K hsqrt_ne)).mul hdf_K
  have hA_K : ContinuousOn (fun p : ℝ × ℝ ↦ radialBoundaryDerivEnergy f p.1) K :=
    (continuousOn_radialBoundaryDerivEnergy hf hne hf0 hr₁_pos hr₂_lt).comp
      continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hs_K : ContinuousOn (fun p : ℝ × ℝ ↦ 2 / p.1) K :=
    continuousOn_const.div continuous_fst.continuousOn fun _ hp ↦ (hr₁_pos.trans_le hp.1.1).ne'
  have huc_K : ContinuousOn (fun p : ℝ × ℝ ↦ unitCircleParam p.2) K :=
    (continuous_unitCircleParam.comp continuous_snd).continuousOn
  have hexp_K : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.exp (‖normalizedRadialDilation f p.1 (unitCircleParam p.2)‖ ^ 2)) K :=
    Real.continuous_exp.comp_continuousOn (hg_K.norm.pow 2)
  have hre_K : ContinuousOn
      (fun p : ℝ × ℝ ↦
        (unitCircleParam p.2 * deriv (normalizedRadialDilation f p.1) (unitCircleParam p.2) *
          star (normalizedRadialDilation f p.1 (unitCircleParam p.2))).re) K :=
    Complex.continuous_re.comp_continuousOn ((huc_K.mul hdg_K).mul hg_K.star)
  exact hs_K.mul ((hexp_K.mul hre_K).sub (hA_K.mul (hexp_K.mul (hg_K.norm.pow 2))))

/-- Radial derivative of the Chang--Marshall functional along normalized radial dilations:
for `f` analytic and not identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, and
`r ∈ Set.Ioo (0 : ℝ) 1`,
$$\frac{\mathrm{d}}{\mathrm{d}r} J(g_r) = \frac{2}{r}\left(
  \int_{\mathbb{T}} e^{\|g_r\|^2}\mathrm{Re}(z\,g_r'\,\overline{g_r})\,\mathrm{d}\mu -
  A_r \int_{\mathbb{T}} e^{\|g_r\|^2}\|g_r\|^2\,\mathrm{d}\mu\right).$$ -/
theorem hasDerivAt_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f s))
      ((2 / r) *
        ((∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
            (z * deriv (normalizedRadialDilation f r) z *
              star (normalizedRadialDilation f r z)).re ∂unitCircleMeasure) -
          radialBoundaryDerivEnergy f r *
            ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
              ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure)) r := by
  let r₁ : ℝ := r / 2
  let r₂ : ℝ := (r + 1) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [hr.1]
  have hr₁_lt : r₁ < r := by dsimp [r₁]; linarith [hr.1]
  have hr_lt₂ : r < r₂ := by dsimp [r₂]; linarith [hr.2]
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith [hr.2]
  have hIcc_sub : ∀ s ∈ Icc r₁ r₂, s ∈ Ioo (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hr₁_pos.trans_le hs.1, hs.2.trans_lt hr₂_lt⟩
  let F : ℝ → ℝ → ℝ := fun s θ ↦
    Real.exp (‖normalizedRadialDilation f s (unitCircleParam θ)‖ ^ 2)
  let F' : ℝ → ℝ → ℝ := changMarshallRadialDerivIntegrand f
  have hF_cont : ∀ s ∈ Ioo (0 : ℝ) 1, Continuous (F s) := fun s hs ↦
    Real.continuous_exp.comp
      ((continuous_normalizedRadialDilation_unitCircleParam hf hs).norm.pow 2)
  have hF'r_cont : Continuous (F' r) := by
    have hg_c := continuous_normalizedRadialDilation_unitCircleParam hf hr
    have hdg_c := continuous_deriv_normalizedRadialDilation_unitCircleParam hf hr
    have huc := continuous_unitCircleParam
    change Continuous (fun θ : ℝ ↦ changMarshallRadialDerivIntegrand f r θ)
    unfold changMarshallRadialDerivIntegrand
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_changMarshallRadialDerivIntegrand hf hne hf0 hr₁_pos hr₂_lt)
  have hderiv_pt : ∀ θ : ℝ, ∀ s ∈ Icc r₁ r₂, HasDerivAt (fun t ↦ F t θ) (F' s θ) s := by
    intro θ s hs
    have hs' := hIcc_sub s hs
    have hz : unitCircleParam θ ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)
    refine (hasDerivAt_exp_norm_sq
      (hasDerivAt_normalizedRadialDilation hf hne hf0 hs' hz)).congr_deriv ?_
    set g : ℂ := normalizedRadialDilation f s (unitCircleParam θ)
    set dg : ℂ := deriv (normalizedRadialDilation f s) (unitCircleParam θ)
    set A : ℝ := radialBoundaryDerivEnergy f s
    change Real.exp (‖g‖ ^ 2) *
        (2 * (((s : ℂ)⁻¹ * (unitCircleParam θ * dg - (A : ℂ) * g)) * star g).re) =
      (2 / s) * (Real.exp (‖g‖ ^ 2) * (unitCircleParam θ * dg * star g).re -
        A * (Real.exp (‖g‖ ^ 2) * ‖g‖ ^ 2))
    have hinv_re : ∀ w : ℂ, (((s : ℂ)⁻¹ * w) * star g).re = (w * star g).re / s := fun w ↦ by
      have hcast : (s : ℂ)⁻¹ * w * star g = ((s⁻¹ : ℝ) : ℂ) * (w * star g) := by
        push_cast; ring
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        div_eq_inv_mul]
    rw [hinv_re, sub_mul, Complex.sub_re]
    have hAg : ((A : ℂ) * g * star g).re = A * ‖g‖ ^ 2 := by
      have hgg : g * star g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_assoc, hgg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hAg]
    field_simp [hs'.1.ne']
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Icc r₁ r₂) (bound := fun _ ↦ B) (Icc_mem_nhds hr₁_lt hr_lt₂)
    (by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact (hF_cont s hs).aestronglyMeasurable)
    ((hF_cont r hr).intervalIntegrable 0 (2 * Real.pi))
    hF'r_cont.aestronglyMeasurable
    (ae_of_all _ fun θ hθ s hs ↦
      hB (s, θ) ⟨hs, uIcc_of_le Real.two_pi_pos.le ▸ uIoc_subset_uIcc hθ⟩)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun θ _ s hs ↦ hderiv_pt θ s hs)).2
  have hmul_deriv := hint_deriv.const_mul (2 * Real.pi)⁻¹
  have hev : (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ) =ᶠ[𝓝 r]
      (fun s : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f s)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact (changMarshallFunctional_eq_of_continuousOn_closedBall
      (analyticOnNhd_normalizedRadialDilation hf hs).continuousOn).symm
  refine (hmul_deriv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  let u₁ : ℂ → ℝ := fun z ↦
    Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
      (z * deriv (normalizedRadialDilation f r) z * star (normalizedRadialDilation f r z)).re
  let u₂ : ℂ → ℝ := fun z ↦
    Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) * ‖normalizedRadialDilation f r z‖ ^ 2
  have hg_r_c := continuous_normalizedRadialDilation_unitCircleParam hf hr
  have hdg_r_c := continuous_deriv_normalizedRadialDilation_unitCircleParam hf hr
  have huc := continuous_unitCircleParam
  have hu₁_int : IntervalIntegrable (fun θ ↦ u₁ (unitCircleParam θ)) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi); dsimp [u₁]; fun_prop
  have hu₂_int : IntervalIntegrable (fun θ ↦ u₂ (unitCircleParam θ)) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi); dsimp [u₂]; fun_prop
  have hF'r_eq : F' r = fun θ ↦
      (2 / r) * (u₁ (unitCircleParam θ) - radialBoundaryDerivEnergy f r * u₂ (unitCircleParam θ)) :=
    rfl
  rw [hF'r_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hu₁_int (hu₂_int.const_mul _),
    intervalIntegral.integral_const_mul,
    integral_unitCircleMeasure_eq u₁, integral_unitCircleMeasure_eq u₂,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Strict positivity of $\int_{\mathbb{T}} e^{\|g_r\|^2}\|g_r\|^2\,\mathrm{d}\mu$ for
`r ∈ Set.Ioo (0 : ℝ) 1` when `f` is analytic and not identically zero on `Metric.ball (0 : ℂ) 1`
with `f 0 = 0`. -/
theorem integral_exp_mul_norm_sq_normalizedRadialDilation_pos {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
      ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure := by
  rw [integral_unitCircleMeasure_eq, smul_eq_mul]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
  have hg_c := continuous_normalizedRadialDilation_unitCircleParam hf hr
  let Φ : ℝ → ℝ := fun θ ↦
    Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2) *
      ‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  refine intervalIntegral.integral_pos Real.two_pi_pos hΦ_cont.continuousOn
    (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  by_contra hnone
  push Not at hnone
  have hg_zero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      normalizedRadialDilation f r (unitCircleParam θ) = 0 := fun θ hθ ↦ by
    have hle := hnone θ hθ
    have hnn : 0 ≤ Φ θ := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have h0 : Φ θ = 0 := le_antisymm hle hnn
    rcases mul_eq_zero.mp h0 with hexp | hsq
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hD_pos : 0 < dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) :=
    dirichletIntegral_comp_mul_pos hf hne hf0 hr
  have hden_ne : ((Real.sqrt (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne'
  have hf_zero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f ((r : ℂ) * unitCircleParam θ) = 0 :=
    fun θ hθ ↦ by
      have hg0 := hg_zero θ hθ; rw [normalizedRadialDilation_def, div_eq_zero_iff] at hg0
      exact hg0.resolve_right hden_ne
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  let m : ℕ := analyticOrderNatAt f 0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have ham_ne : diskTaylorCoeff f m ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have hfour := fourier_coeff_of_analyticOnNhd hf hr.1.le hr.2 m
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ m) = 0 := by
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * unitCircleParam θ) * star (unitCircleParam θ ^ m) =
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.two_pi_pos.le] at hθ; rw [hf_zero θ hθ, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint0, mul_zero] at hfour
  exact mul_ne_zero ham_ne (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr.1.ne')) hfour.symm

end RadialEquation

/-! ### 3. Small-Radius Uniform and Functional Asymptotics -/

section SmallRadiusLimit

private lemma exists_tail_dirichletIntegral_nhdsGT_zero {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hord : analyticOrderAt f 0 = (m : ℕ∞)) :
    ∃ Q : ℝ → ℝ,
      (∀ r ∈ Ioo (0 : ℝ) 1, dirichletIntegral (fun w ↦ f ((r : ℂ) * w)) = r ^ (2 * m) * Q r) ∧
      Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 ((m : ℝ) * ‖diskTaylorCoeff f m‖ ^ 2)) := by
  let Q : ℝ → ℝ := fun r ↦
    ∑' k : ℕ, ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * k)
  refine ⟨Q, fun r hr ↦ ?_, ?_⟩
  · have hsum := hasSum_dirichletIntegral_comp_mul hf ⟨hr.1.le, hr.2⟩
    have hinit : ∑ i ∈ Finset.range m,
        (i : ℝ) * ‖diskTaylorCoeff f i‖ ^ 2 * r ^ (2 * i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [diskTaylorCoeff_eq_zero_of_lt_analyticOrderAt hf hord (Finset.mem_range.mp hi)]
      simp
    have hshift : HasSum
        (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * (k + m)))
        (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) := by
      have hs := (hasSum_nat_add_iff' m).mpr hsum
      rwa [hinit, sub_zero] at hs
    rw [← hshift.tsum_eq]
    have hterm : ∀ k : ℕ,
        ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * (k + m)) =
          r ^ (2 * m) * (((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * k)) :=
      fun k ↦ by rw [show 2 * (k + m) = 2 * m + 2 * k by omega, pow_add]; ring
    simp_rw [hterm, tsum_mul_left]
    rfl
  · have hhalf_summ : Summable
        (fun k : ℕ ↦
          ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * k)) := by
      have hs0 := (hasSum_dirichletIntegral_comp_mul hf
        (r := 1 / 2) ⟨by norm_num, by norm_num⟩).summable
      have hs1 := ((summable_nat_add_iff m).mpr hs0).mul_left (((1 / 2 : ℝ) ^ (2 * m))⁻¹)
      refine hs1.congr fun k ↦ ?_
      rw [show 2 * (k + m) = 2 * m + 2 * k by omega, pow_add]
      have hne_pow : (1 / 2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne_pow]
    have hdom : Tendsto Q (𝓝[>] (0 : ℝ))
        (𝓝 (∑' k : ℕ, if k = 0 then (m : ℝ) * ‖diskTaylorCoeff f m‖ ^ 2 else 0)) := by
      refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
        (f := fun r k ↦ ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * k))
        (g := fun k ↦ if k = 0 then (m : ℝ) * ‖diskTaylorCoeff f m‖ ^ 2 else 0)
        (bound := fun k ↦
          ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * k))
        hhalf_summ ?_ ?_
      · intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [zero_add, mul_zero, pow_zero, mul_one, ↓reduceIte]; exact tendsto_const_nhds
        · simp only [hk.ne', ↓reduceIte]
          have hcont : Continuous
              (fun r : ℝ ↦ ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * r ^ (2 * k)) := by
            fun_prop
          have h0 :
              ((k + m : ℕ) : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 * (0 : ℝ) ^ (2 * k) = 0 := by
            rw [zero_pow (by omega), mul_zero]
          simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr_half⟩ k
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_half.le (2 * k)) (by positivity)
    rwa [tsum_ite_eq] at hdom

/-- Small-radius uniform asymptotics of `Complex.normalizedRadialDilation`: for `f` analytic and
not identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, as $r \to 0^+$, $g_r(z)$ converges
uniformly on `Metric.closedBall (0 : ℂ) 1` to $\frac{a_m}{\|a_m\|}\frac{z^m}{\sqrt{m}}$, where
$m$ is the analytic vanishing order of $f$ at $0$ and $a_m$ is the $m$-th Taylor coefficient. -/
theorem tendstoUniformlyOn_normalizedRadialDilation_nhdsGT_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    TendstoUniformlyOn (fun (r : ℝ) (z : ℂ) ↦ normalizedRadialDilation f r z)
      (fun z : ℂ ↦
        (diskTaylorCoeff f (analyticOrderNatAt f 0) /
          ((‖diskTaylorCoeff f (analyticOrderNatAt f 0)‖ : ℝ) : ℂ)) *
        (z ^ analyticOrderNatAt f 0 /
          ((Real.sqrt (analyticOrderNatAt f 0 : ℝ) : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (Metric.closedBall (0 : ℂ) 1) := by
  let m : ℕ := analyticOrderNatAt f 0
  let am : ℂ := diskTaylorCoeff f m
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  have hm_ge : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have ham_ne : am ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have ham_pos : 0 < ‖am‖ := norm_pos_iff.mpr ham_ne
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  obtain ⟨u, hu_an, hu0, _, hf_eq⟩ := exists_eq_pow_mul_of_analyticOrderAt_eq hf hord
  obtain ⟨Q, hD_eq, hQ_lim⟩ := exists_tail_dirichletIntegral_nhdsGT_zero hf hord
  let c₀ : ℂ := (((Real.sqrt (m : ℝ) * ‖am‖ : ℝ) : ℂ))⁻¹
  have hc₀_pos : 0 < Real.sqrt (m : ℝ) * ‖am‖ := mul_pos hsqrt_m_pos ham_pos
  have hc_lim : Tendsto (fun r : ℝ ↦ (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    have hsq_lim : Tendsto (fun r : ℝ ↦ Real.sqrt (Q r))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (m : ℝ) * ‖am‖)) := by
      have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hQ_lim
      rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq ham_pos.le] at h1
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsq_lim).inv₀
      (Complex.ofReal_ne_zero.mpr hc₀_pos.ne')
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hB_pos : 0 < ‖c₀‖ + 1 := by positivity
  have hε_u : 0 < ε / (2 * (‖c₀‖ + 1)) := div_pos hε (by positivity)
  have hu_cont : ContinuousAt u 0 := (hu_an 0 (mem_ball_self zero_lt_one)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_cont (ε / (2 * (‖c₀‖ + 1))) hε_u
  have hc_bound := (hc_lim.norm).eventually (gt_mem_nhds (lt_add_one ‖c₀‖))
  have hc_close := (Metric.tendsto_nhds.mp hc_lim) (ε / (2 * ‖am‖)) (div_pos hε (by positivity))
  let ρ : ℝ := min (1 / 2) δ
  have hρ_pos : 0 < ρ := lt_min (by norm_num) hδ_pos
  filter_upwards [Ioo_mem_nhdsGT hρ_pos, hc_bound, hc_close] with r hr hr_cb hr_cc z hz
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := by linarith [hr.2.trans_le (min_le_left (1 / 2) δ)]
  have hrδ : r < δ := hr.2.trans_le (min_le_right _ _)
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hrz_norm : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]; nlinarith
  have hrz_ball : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hrz_norm.trans_lt hr1)
  have hg_simp : normalizedRadialDilation f r z =
      (u ((r : ℂ) * z) * (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹) * z ^ m := by
    rw [normalizedRadialDilation_def, hf_eq _ hrz_ball, hD_eq r ⟨hr0, hr1⟩,
      show 2 * m = m * 2 by ring, pow_mul, Real.sqrt_mul (sq_nonneg (r ^ m)),
      Real.sqrt_sq (pow_nonneg hr0.le m), mul_pow]
    have hr_pow_ne : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr0.ne')
    push_cast; field_simp [hr_pow_ne]
  have hL_simp : (am / ((‖am‖ : ℝ) : ℂ)) * (z ^ m / ((Real.sqrt (m : ℝ) : ℝ) : ℂ)) =
      (am * c₀) * z ^ m := by
    dsimp [c₀]
    have ham_c : ((‖am‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ham_pos.ne'
    have hsm_c : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_m_pos.ne'
    push_cast; field_simp [ham_c, hsm_c]
  change dist _ (normalizedRadialDilation f r z) < ε
  rw [dist_comm, dist_eq_norm, hg_simp, hL_simp, ← sub_mul, norm_mul, norm_pow]
  have hzm_le : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
  have hu_dist : ‖u ((r : ℂ) * z) - am‖ < ε / (2 * (‖c₀‖ + 1)) := by
    have hd0 : dist ((r : ℂ) * z) 0 < δ := by rw [dist_zero_right]; exact hrz_norm.trans_lt hrδ
    have hlt := hδ hd0; rwa [hu0, dist_eq_norm] at hlt
  have hsplit : u ((r : ℂ) * z) * (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ - am * c₀ =
      (u ((r : ℂ) * z) - am) * (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ +
        am * ((((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ - c₀) := by ring
  rw [dist_eq_norm] at hr_cc
  have hcoeff_lt : ‖u ((r : ℂ) * z) * (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ - am * c₀‖ < ε := by
    rw [hsplit]
    have h1 : ‖(u ((r : ℂ) * z) - am) * (((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹‖ ≤ ε / 2 := by
      rw [norm_mul]
      calc
        ‖u ((r : ℂ) * z) - am‖ * ‖(((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹‖
            ≤ (ε / (2 * (‖c₀‖ + 1))) * (‖c₀‖ + 1) :=
              mul_le_mul hu_dist.le hr_cb.le (norm_nonneg _) hε_u.le
        _ = ε / 2 := by field_simp [hB_pos.ne']
    have h2 : ‖am * ((((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ - c₀)‖ < ε / 2 := by
      rw [norm_mul]
      calc
        ‖am‖ * ‖(((Real.sqrt (Q r) : ℝ) : ℂ))⁻¹ - c₀‖
            < ‖am‖ * (ε / (2 * ‖am‖)) := mul_lt_mul_of_pos_left hr_cc ham_pos
        _ = ε / 2 := by field_simp [ham_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact (mul_le_of_le_one_right (norm_nonneg _) hzm_le).trans_lt hcoeff_lt

/-- Small-radius limit of the Chang--Marshall functional along normalized radial dilations:
for `f` analytic and not identically zero on `Metric.ball (0 : ℂ) 1` with `f 0 = 0`,
$\lim_{r \downarrow 0} J(g_r) = \exp(1 / m)$, where $m$ is the analytic vanishing order of $f$
at $0$. -/
theorem tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    Tendsto (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)))) := by
  let m : ℕ := analyticOrderNatAt f 0
  let am : ℂ := diskTaylorCoeff f m
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  have hm_ge : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have ham_ne : am ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have ham_pos : 0 < ‖am‖ := norm_pos_iff.mpr ham_ne
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge
  let L : ℂ → ℂ := fun z ↦
    (am / ((‖am‖ : ℝ) : ℂ)) * (z ^ m / ((Real.sqrt (m : ℝ) : ℝ) : ℂ))
  have hL_norm : ∀ θ : ℝ, ‖L (unitCircleParam θ)‖ = 1 / Real.sqrt (m : ℝ) := fun θ ↦ by
    dsimp [L]
    rw [norm_mul, norm_div, norm_div, norm_pow, norm_unitCircleParam, one_pow,
      Complex.norm_of_nonneg (norm_nonneg _), Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      div_self ham_pos.ne', one_mul]
  have hL_norm_sq : ∀ θ : ℝ, ‖L (unitCircleParam θ)‖ ^ 2 = 1 / (m : ℝ) := fun θ ↦ by
    rw [hL_norm θ, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
  have hunif := tendstoUniformlyOn_normalizedRadialDilation_nhdsGT_zero hf hne hf0
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  let R : ℝ := 1 / Real.sqrt (m : ℝ) + 1
  have hΦ_uc : UniformContinuousOn (fun w : ℂ ↦ Real.exp (‖w‖ ^ 2)) (closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
      (Real.continuous_exp.comp (continuous_norm.pow 2)).continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc (ε / 2) (half_pos hε)
  have h_unif_δ := hunif (min δ 1) (lt_min hδ_pos zero_lt_one)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_unif_δ] with r hr hr_u
  have han := analyticOnNhd_normalizedRadialDilation hf hr
  rw [changMarshallFunctional_eq_of_continuousOn_closedBall han.continuousOn]
  have hconst_int : Real.exp (1 / (m : ℝ)) =
      (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), Real.exp (1 / (m : ℝ)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hg_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_exp.comp
      ((continuous_normalizedRadialDilation_unitCircleParam hf hr).norm.pow 2)).intervalIntegrable
      0 (2 * Real.pi)
  have hdiff_eq :
      (2 * Real.pi)⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2)) -
        Real.exp (1 / (m : ℝ)) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2) -
            Real.exp (1 / (m : ℝ))) := by
    conv_lhs => rhs; rw [hconst_int]
    rw [← mul_sub, intervalIntegral.integral_sub hg_int intervalIntegrable_const]
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos),
    ← Real.norm_eq_abs]
  have hpt_le : ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi),
      ‖Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2) -
        Real.exp (1 / (m : ℝ))‖ ≤ ε / 2 := by
    intro θ _
    have hz : unitCircleParam θ ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)
    have hd_min : dist (L (unitCircleParam θ))
        (normalizedRadialDilation f r (unitCircleParam θ)) < min δ 1 := hr_u _ hz
    have hd_δ : dist (normalizedRadialDilation f r (unitCircleParam θ))
        (L (unitCircleParam θ)) < δ := by
      rw [dist_comm]; exact hd_min.trans_le (min_le_left _ _)
    have hd_1 : ‖normalizedRadialDilation f r (unitCircleParam θ) - L (unitCircleParam θ)‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]; exact hd_min.trans_le (min_le_right _ _)
    have hL_mem : L (unitCircleParam θ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, hL_norm θ]; dsimp [R]; linarith
    have hg_mem : normalizedRadialDilation f r (unitCircleParam θ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le
        (normalizedRadialDilation f r (unitCircleParam θ) - L (unitCircleParam θ))
        (L (unitCircleParam θ))
      rw [sub_add_cancel, hL_norm θ] at htri; dsimp [R]; linarith
    have hlt := hδ _ hg_mem _ hL_mem hd_δ
    rw [hL_norm_sq θ, dist_eq_norm] at hlt
    exact hlt.le
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  have hprod_le : (2 * Real.pi)⁻¹ *
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.exp (‖normalizedRadialDilation f r (unitCircleParam θ)‖ ^ 2) -
          Real.exp (1 / (m : ℝ)))‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr Real.two_pi_pos).le).trans_eq ?_
    field_simp [Real.two_pi_pos.ne']
  linarith

end SmallRadiusLimit

end Complex
