module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2603_11449.KernelBounds
public import Papers.arxiv_2603_11449.Operators
public import Papers.arxiv_2603_11449.PoissonKernelCalculus

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2603_11449.Preliminaries

/-!
# First-Order Wirtinger Derivative Estimates and Weighted Schwarz--Pick Bounds

Pointwise modulus estimates for $\partial_z w(z)$ and $\partial_{\bar{z}} w(z)$ of
$(\alpha,\beta)$-harmonic Poisson integrals $w = K_{\alpha,\beta}[f]$ on $\mathbb{D}$ in terms of
$\|f\|_{L^p(\mathbb{T})}$, asymptotic sharpness as $\alpha,\beta \to 0$, a counterexample to a
proposed $p = 2$ extremal family, weighted combined Wirtinger bounds across $1 \le p \le \infty$,
and the classical harmonic Schwarz--Pick lemma under standard Lean axioms.

## Main declarations

- `derivHyperFactor`, `derivHyperLimit`, `derivBoundFnZ`, `derivBoundConstZ`, `derivBoundFnBar`,
  `derivBoundConstBar`, `derivHyperFactor_nonneg`, `derivHyperFactor_le_derivHyperLimit`,
  `derivBoundFnZ_le_derivBoundConstZ`, `derivBoundFnBar_le_derivBoundConstBar`.
- `norm_wirtingerDz_poissonIntegralAB_le`, `norm_wirtingerDz_poissonIntegralAB_le_const`,
  `norm_wirtingerDbar_poissonIntegralAB_le`, `norm_wirtingerDbar_poissonIntegralAB_le_const`,
  `norm_wirtingerDz_poissonIntegralAB_le_top`, `norm_wirtingerDz_poissonIntegralAB_le_const_top`,
  `norm_wirtingerDbar_poissonIntegralAB_le_top`,
  `norm_wirtingerDbar_poissonIntegralAB_le_const_top`.
- `tendsto_derivBoundConstZ_zero`, `tendsto_derivBoundConstBar_zero`, `derivExtremalZ`,
  `derivExtremalBar`, `norm_wirtingerDz_poissonIntegralAB_zero_zero_sharp`,
  `norm_wirtingerDbar_poissonIntegralAB_zero_zero_sharp`, `theorem2ProofExtremal`,
  `derivBoundConstZ_zero_zero_two`, `theorem2_proof_extremal_counterexample`.
- `weighted_wirtinger_poissonIntegralAB_le_one`,
  `weighted_wirtinger_poissonIntegralAB_le_of_one_lt`,
  `weighted_wirtinger_poissonIntegralAB_le_top`, `schwarz_pick_harmonic_of_poissonIntegral`.

## Source correspondence

Corresponds to `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`): Theorem 2, Theorem 5, and
Remark 2.

## Formalization Notes

In the sharpness proof of Theorem 2 in `arXiv:2603.11449`, the candidate extremal family
$f_\rho(e^{is}) = (1 - \rho^2)^{2/(1-p)} (1 + \cos s)^{1/(p-1)} e^{is}$ depends on $\rho$ only via
a scalar multiple that cancels from the normalized derivative ratio. At $p = 2$, this ratio equals
$(1 - \rho^2)^{3/2}(1 + \rho) / \sqrt{3/2} \to 0$ as $\rho \to 1^-$, whereas $C_{0,0,2} = \sqrt{2}$
(`theorem2_proof_extremal_counterexample`). Asymptotic sharpness itself holds via the Hölder
extremal families `derivExtremalZ` and `derivExtremalBar`.
-/

public section

namespace Papers.arxiv_2603_11449

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Hypergeometric Derivative Factors and Constants -/

section Constants

/-- Radial hypergeometric factor
$\bigl({}_2F_1(1 - \frac{(\mathrm{Re}(\alpha+\beta)+2)q}{2},
1 - \frac{(\mathrm{Re}(\alpha+\beta)+2)q}{2}; 1; r^2)\bigr)^{1/q}$. -/
noncomputable def derivHyperFactor (α β : ℂ) (q r : ℝ) : ℝ :=
  (ordinaryHypergeometric (1 - ((α + β).re + 2) * q / 2)
    (1 - ((α + β).re + 2) * q / 2) 1 (r ^ 2)) ^ (1 / q)

/-- Boundary limit constant
$\bigl(\Gamma((\mathrm{Re}(\alpha+\beta)+2)q - 1) /
\Gamma^2(\frac{(\mathrm{Re}(\alpha+\beta)+2)q}{2})\bigr)^{1/q}$. -/
noncomputable def derivHyperLimit (α β : ℂ) (q : ℝ) : ℝ :=
  (Real.Gamma (((α + β).re + 2) * q - 1) /
    (Real.Gamma (((α + β).re + 2) * q / 2)) ^ 2) ^ (1 / q)

/-- Radial coefficient $C_{\alpha,\beta,p}(r)$ for the holomorphic Wirtinger derivative bound. -/
noncomputable def derivBoundFnZ (α β : ℂ) (q r : ℝ) : ℝ :=
  ‖poissonNormConst α β‖ * (‖α + 1‖ + ‖β‖ * r) * derivHyperFactor α β q r

/-- Uniform constant $C_{\alpha,\beta,p}$ for the holomorphic Wirtinger derivative bound. -/
noncomputable def derivBoundConstZ (α β : ℂ) (q : ℝ) : ℝ :=
  ‖poissonNormConst α β‖ * (‖α + 1‖ + ‖β‖) * derivHyperLimit α β q

/-- Radial coefficient $D_{\alpha,\beta,p}(r)$ for the antiholomorphic derivative bound. -/
noncomputable def derivBoundFnBar (α β : ℂ) (q r : ℝ) : ℝ :=
  ‖poissonNormConst α β‖ * (‖β + 1‖ + ‖α‖ * r) * derivHyperFactor α β q r

/-- Uniform constant $D_{\alpha,\beta,p}$ for the antiholomorphic derivative bound. -/
noncomputable def derivBoundConstBar (α β : ℂ) (q : ℝ) : ℝ :=
  ‖poissonNormConst α β‖ * (‖β + 1‖ + ‖α‖) * derivHyperLimit α β q

/-- Defining formula for `derivHyperFactor`. -/
theorem derivHyperFactor_def (α β : ℂ) (q r : ℝ) :
    derivHyperFactor α β q r =
      (ordinaryHypergeometric (1 - ((α + β).re + 2) * q / 2)
        (1 - ((α + β).re + 2) * q / 2) 1 (r ^ 2)) ^ (1 / q) := by rfl

/-- Defining formula for `derivHyperLimit`. -/
theorem derivHyperLimit_def (α β : ℂ) (q : ℝ) :
    derivHyperLimit α β q =
      (Real.Gamma (((α + β).re + 2) * q - 1) /
        (Real.Gamma (((α + β).re + 2) * q / 2)) ^ 2) ^ (1 / q) := by rfl

/-- Defining formula for `derivBoundFnZ`. -/
theorem derivBoundFnZ_def (α β : ℂ) (q r : ℝ) :
    derivBoundFnZ α β q r =
      ‖poissonNormConst α β‖ * (‖α + 1‖ + ‖β‖ * r) * derivHyperFactor α β q r := by rfl

/-- Defining formula for `derivBoundConstZ`. -/
theorem derivBoundConstZ_def (α β : ℂ) (q : ℝ) :
    derivBoundConstZ α β q =
      ‖poissonNormConst α β‖ * (‖α + 1‖ + ‖β‖) * derivHyperLimit α β q := by rfl

/-- Defining formula for `derivBoundFnBar`. -/
theorem derivBoundFnBar_def (α β : ℂ) (q r : ℝ) :
    derivBoundFnBar α β q r =
      ‖poissonNormConst α β‖ * (‖β + 1‖ + ‖α‖ * r) * derivHyperFactor α β q r := by rfl

/-- Defining formula for `derivBoundConstBar`. -/
theorem derivBoundConstBar_def (α β : ℂ) (q : ℝ) :
    derivBoundConstBar α β q =
      ‖poissonNormConst α β‖ * (‖β + 1‖ + ‖α‖) * derivHyperLimit α β q := by rfl

private lemma one_sub_sq_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  have : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  linarith

private lemma ordinaryHypergeometric_one_sub_half_pos {u r : ℝ} (hu : 0 ≤ u) (hr : |r| < 1) :
    0 < ordinaryHypergeometric (1 - u / 2) (1 - u / 2) 1 (r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  have hr2_abs : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  rw [ordinaryHypergeometric_euler_transform_real (1 - u / 2) (1 - u / 2)
      (fun _ ↦ by positivity) hr2_abs,
    show (1 : ℝ) - (1 - u / 2) = u / 2 by ring]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr2) _)
    (ordinaryHypergeometric_pos_of_nonneg (by linarith) (by linarith) zero_lt_one (sq_nonneg r) hr2)

/-- Nonnegativity of `derivHyperFactor` for $\mathrm{Re}(\alpha + \beta) > -1$, $q \ge 0$,
and $|r| < 1$. -/
theorem derivHyperFactor_nonneg {α β : ℂ} (hre : -1 < (α + β).re) {q r : ℝ} (hq : 0 ≤ q)
    (hr : |r| < 1) : 0 ≤ derivHyperFactor α β q r := by
  rw [derivHyperFactor_def]
  exact Real.rpow_nonneg
    (ordinaryHypergeometric_one_sub_half_pos (mul_nonneg (by linarith) hq) hr).le _

/-- Radial upper bound `derivHyperFactor α β q r ≤ derivHyperLimit α β q`. -/
theorem derivHyperFactor_le_derivHyperLimit {α β : ℂ} (hre : -1 < (α + β).re) {q : ℝ}
    (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    derivHyperFactor α β q r ≤ derivHyperLimit α β q := by
  set u : ℝ := ((α + β).re + 2) * q
  have hu1 : 1 < u := by nlinarith
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hle := ordinaryHypergeometric_le_limit_one_Ico (a := 1 - u / 2) (b := 1 - u / 2) (c := 1)
    zero_lt_one (by linarith) (by linarith) (mul_self_nonneg _) (by linarith)
    (⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩ : r ^ 2 ∈ Set.Ico (0 : ℝ) 1)
  rw [Real.Gamma_one, one_mul, show 1 - (1 - u / 2) - (1 - u / 2) = u - 1 by ring,
    show 1 - (1 - u / 2) = u / 2 by ring, ← sq] at hle
  rw [derivHyperFactor_def, derivHyperLimit_def]
  exact Real.rpow_le_rpow (ordinaryHypergeometric_one_sub_half_pos (by linarith) hr_abs).le hle
    (by positivity)

/-- Radial upper bound `derivBoundFnZ α β q r ≤ derivBoundConstZ α β q`. -/
theorem derivBoundFnZ_le_derivBoundConstZ {α β : ℂ} (hre : -1 < (α + β).re) {q : ℝ}
    (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    derivBoundFnZ α β q r ≤ derivBoundConstZ α β q := by
  rw [derivBoundFnZ_def, derivBoundConstZ_def]
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg β, hr.2]) (norm_nonneg _))
    (derivHyperFactor_le_derivHyperLimit hre hq hr)
    (derivHyperFactor_nonneg hre (by linarith) hr_abs)
    (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Radial upper bound `derivBoundFnBar α β q r ≤ derivBoundConstBar α β q`. -/
theorem derivBoundFnBar_le_derivBoundConstBar {α β : ℂ} (hre : -1 < (α + β).re) {q : ℝ}
    (hq : 1 ≤ q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    derivBoundFnBar α β q r ≤ derivBoundConstBar α β q := by
  rw [derivBoundFnBar_def, derivBoundConstBar_def]
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg α, hr.2]) (norm_nonneg _))
    (derivHyperFactor_le_derivHyperLimit hre hq hr)
    (derivHyperFactor_nonneg hre (by linarith) hr_abs)
    (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private lemma tendsto_derivHyperFactor_one_left {α β : ℂ} (hre : -1 < (α + β).re) {q : ℝ}
    (hq : 1 ≤ q) :
    Tendsto (fun r : ℝ ↦ derivHyperFactor α β q r) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (derivHyperLimit α β q)) := by
  set u : ℝ := ((α + β).re + 2) * q; have hu1 : 1 < u := by nlinarith
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    change r ^ 2 < 1; nlinarith [hr.1, hr.2]
  have hlim := (tendsto_ordinaryHypergeometric_one_left (a := 1 - u / 2) (b := 1 - u / 2)
    (c := 1) (fun n ↦ by positivity) (by linarith)).comp hsq
  rw [Real.Gamma_one, one_mul, show 1 - (1 - u / 2) - (1 - u / 2) = u - 1 by ring,
    show 1 - (1 - u / 2) = u / 2 by ring, ← sq] at hlim
  simpa only [Function.comp_def, derivHyperFactor_def, derivHyperLimit_def] using
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).continuousAt.tendsto.comp hlim

end Constants

/-! ### 2. Kernel Derivative Estimates and First-Order Wirtinger Bounds -/

section DerivativeBounds

private lemma norm_exp_neg_mul_I (t : ℝ) : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
  simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-t)

private noncomputable def derivKernelWeight (α β z : ℂ) (t : ℝ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ (α + β).re /
    ‖1 - z * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ ((α + β).re + 2)

private lemma continuous_derivKernelWeight (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (derivKernelWeight α β z) := by
  have hlt : ∀ t : ℝ, ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := fun t ↦ by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hz
  exact Continuous.div continuous_const
    (Continuous.rpow (by fun_prop) continuous_const fun t ↦
      Or.inl (norm_ne_zero_iff.mpr (one_sub_ne_zero (hlt t))))
    fun t ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero (hlt t))) _).ne'

private lemma derivKernelWeight_nonneg (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    0 ≤ derivKernelWeight α β z t :=
  div_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _)
    (Real.rpow_nonneg (norm_nonneg _) _)

private lemma derivKernelWeight_le {α β : ℂ} (hre : -1 < (α + β).re) {z : ℂ} (hz : ‖z‖ < 1)
    (t : ℝ) :
    derivKernelWeight α β z t ≤
      (1 - ‖z‖ ^ 2) ^ (α + β).re / (1 - ‖z‖) ^ ((α + β).re + 2) := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have htri : 1 - ‖z‖ ≤ ‖1 - z * Complex.exp (-(t : ℂ) * Complex.I)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * Complex.exp (-(t : ℂ) * Complex.I))
    rwa [norm_one, norm_mul, norm_exp_neg_mul_I, mul_one] at h
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg h1z2 _)
    (Real.rpow_pos_of_pos h1z _) (Real.rpow_le_rpow h1z.le htri (by linarith))

private lemma memLp_derivKernelWeight {α β : ℂ} (hre : -1 < (α + β).re) {z : ℂ} (hz : ‖z‖ < 1)
    (q : ℝ≥0∞) : MemLp (derivKernelWeight α β z) q circleProbMeasure :=
  MemLp.of_bound (continuous_derivKernelWeight α β hz).aestronglyMeasurable
    ((1 - ‖z‖ ^ 2) ^ (α + β).re / (1 - ‖z‖) ^ ((α + β).re + 2))
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (derivKernelWeight_nonneg α β hz t)]
      exact derivKernelWeight_le hre hz t)

private lemma norm_kernel_deriv_factor_le {α β a b u v w w' : ℂ} (hw : ‖w‖ < 1)
    (huv : ‖u‖ = ‖v‖) (hv : v ≠ 0) (hbv : ‖b‖ = ‖w‖) :
    ‖poissonNormConst α β *
        ((a * u / (v * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) - b * w' / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) *
          uKernel α β w)‖ ≤
      ‖poissonNormConst α β‖ * (‖a‖ + ‖w'‖ * ‖w‖) *
        Real.exp (Real.pi / 2 * |(α - β).im|) *
        ((1 - ‖w‖ ^ 2) ^ (α + β).re / ‖1 - w‖ ^ ((α + β).re + 2)) := by
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hcoeff : ‖a * u / (v * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) -
      b * w' / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ ≤ (‖a‖ + ‖w'‖ * ‖w‖) / (1 - ‖w‖ ^ 2) := by
    calc _ ≤ ‖a * u / (v * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ))‖ +
            ‖b * w' / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖a‖ / (1 - ‖w‖ ^ 2) + ‖w'‖ * ‖w‖ / (1 - ‖w‖ ^ 2) := by
            rw [norm_div, norm_mul, norm_mul, huv, Complex.norm_real,
              Real.norm_of_nonneg h1w2.le, norm_div, norm_mul, hbv,
              Complex.norm_real, Real.norm_of_nonneg h1w2.le]
            congr 1; · field_simp [(norm_pos_iff.mpr hv).ne', h1w2.ne']
            · ring
      _ = (‖a‖ + ‖w'‖ * ‖w‖) / (1 - ‖w‖ ^ 2) := (add_div _ _ _).symm
  have hprod := mul_le_mul hcoeff (norm_uKernel_le α β hw) (norm_nonneg _) (by positivity)
  have hsimp : (‖a‖ + ‖w'‖ * ‖w‖) / (1 - ‖w‖ ^ 2) *
      (Real.exp (Real.pi / 2 * |(α - β).im|) * (1 - ‖w‖ ^ 2) ^ ((α + β).re + 1) /
        ‖1 - w‖ ^ ((α + β).re + 2)) =
      (‖a‖ + ‖w'‖ * ‖w‖) * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ((1 - ‖w‖ ^ 2) ^ (α + β).re / ‖1 - w‖ ^ ((α + β).re + 2)) := by
    rw [Real.rpow_add_one h1w2.ne']; field_simp [h1w2.ne']
  rw [hsimp] at hprod; rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)

private lemma continuous_fderiv_poissonKernelAB_rot (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun t : ℝ ↦
      fderiv ℝ (poissonKernelAB α β) (z * Complex.exp (-(t : ℂ) * Complex.I))) := by
  have hK_cd : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (poissonKernelAB α β) (Metric.ball 0 1) :=
    (contDiffOn_poissonKernelAB α β).of_le le_top
  exact (hK_cd.fderiv_of_isOpen isOpen_ball le_rfl).continuousOn.comp_continuous (by fun_prop)
    fun t ↦ by rw [mem_ball_zero_iff, norm_mul, norm_exp_neg_mul_I, mul_one]; exact hz

private lemma norm_circle_integral_le_derivKernelWeight (α β : ℂ) {f : ℂ → ℂ}
    (hf : MemCircleLp f 1) {z : ℂ} (hz : ‖z‖ < 1) {K : ℝ → ℂ} (hK : Continuous K) {C : ℝ}
    (hbound : ∀ t : ℝ, ‖K t‖ ≤ C * derivKernelWeight α β z t) :
    ‖(2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        K t * f (Complex.exp ((t : ℂ) * Complex.I))‖ ≤
      C * ∫ t, derivKernelWeight α β z t *
        ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) :=
    integrable_circleProbMeasure_iff.mp (memLp_one_iff_integrable.mp (memCircleLp_iff.mp hf))
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦
      derivKernelWeight α β z t * ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)
      volume 0 (2 * Real.pi) :=
    hf_int.norm.continuousOn_mul (continuous_derivKernelWeight α β hz).continuousOn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
    integral_circleProbMeasure, smul_eq_mul, ← mul_assoc, mul_comm C (2 * Real.pi)⁻¹, mul_assoc,
    ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
    Real.two_pi_pos.le).trans (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hf_int.continuousOn_mul hK.continuousOn).norm (hint_rhs.const_mul C) fun t _ ↦ ?_))
    (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)

private lemma norm_wirtingerDz_poissonIntegralAB_le_integral (α β : ℂ) {f : ℂ → ℂ}
    (hf : MemCircleLp f 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ ≤
      ‖poissonNormConst α β‖ * (‖α + 1‖ + ‖β‖ * ‖z‖) *
        Real.exp (Real.pi / 2 * |(α - β).im|) *
        ∫ t, derivKernelWeight α β z t *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
  rw [wirtingerDz_poissonIntegralAB α β hf hz]
  have hcomp := continuous_fderiv_poissonKernelAB_rot α β hz
  have hK : Continuous (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I) *
      TauCeti.wirtingerDeriv (poissonKernelAB α β) (z * Complex.exp (-(t : ℂ) * Complex.I)) 1) := by
    simp_rw [TauCeti.wirtingerDeriv_apply]
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I)).mul <|
      ((hcomp.clm_apply continuous_const).sub
        ((hcomp.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  refine norm_circle_integral_le_derivKernelWeight α β hf hz hK fun t ↦ ?_
  have hzt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]
  have hlt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := hzt ▸ hz
  rw [norm_mul, norm_exp_neg_mul_I, one_mul, ← wirtingerDz_def,
    show poissonKernelAB α β = fun y ↦ poissonNormConst α β * uKernel α β y from
      funext (poissonKernelAB_def α β),
    wirtingerDz_const_mul, wirtingerDz_def, wirtingerDeriv_uKernel_apply_one α β hlt]
  have hst : ‖1 - star (z * Complex.exp (-(t : ℂ) * Complex.I))‖ =
      ‖1 - z * Complex.exp (-(t : ℂ) * Complex.I)‖ := by
    rw [show 1 - star (z * Complex.exp (-(t : ℂ) * Complex.I)) =
      star (1 - z * Complex.exp (-(t : ℂ) * Complex.I)) by simp, norm_star]
  have hpt := norm_kernel_deriv_factor_le (α := α) (β := β) (a := α + 1) (w' := β)
    (b := star (z * Complex.exp (-(t : ℂ) * Complex.I))) hlt hst (one_sub_ne_zero hlt) (norm_star _)
  dsimp only [derivKernelWeight]; rw [hzt] at hpt ⊢; simpa only [mul_comm β] using hpt

private lemma norm_wirtingerDbar_poissonIntegralAB_le_integral (α β : ℂ) {f : ℂ → ℂ}
    (hf : MemCircleLp f 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDbar (poissonIntegralAB α β f) z‖ ≤
      ‖poissonNormConst α β‖ * (‖β + 1‖ + ‖α‖ * ‖z‖) *
        Real.exp (Real.pi / 2 * |(α - β).im|) *
        ∫ t, derivKernelWeight α β z t *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
  rw [wirtingerDbar_poissonIntegralAB α β hf hz]
  have hcomp := continuous_fderiv_poissonKernelAB_rot α β hz
  have hK : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) *
      TauCeti.conjWirtingerDeriv (poissonKernelAB α β)
        (z * Complex.exp (-(t : ℂ) * Complex.I)) 1) := by
    simp_rw [TauCeti.conjWirtingerDeriv_apply]
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)).mul <|
      ((hcomp.clm_apply continuous_const).add
        ((hcomp.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  refine norm_circle_integral_le_derivKernelWeight α β hf hz hK fun t ↦ ?_
  have hzt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]
  have hlt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := hzt ▸ hz
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← wirtingerDbar_def,
    show poissonKernelAB α β = fun y ↦ poissonNormConst α β * uKernel α β y from
      funext (poissonKernelAB_def α β),
    wirtingerDbar_const_mul, wirtingerDbar_def, conjWirtingerDeriv_uKernel_apply_one α β hlt]
  have hst : ‖1 - z * Complex.exp (-(t : ℂ) * Complex.I)‖ =
      ‖1 - star (z * Complex.exp (-(t : ℂ) * Complex.I))‖ := by
    rw [show 1 - star (z * Complex.exp (-(t : ℂ) * Complex.I)) =
      star (1 - z * Complex.exp (-(t : ℂ) * Complex.I)) by simp, norm_star]
  have hpt := norm_kernel_deriv_factor_le (α := α) (β := β) (a := β + 1) (w' := α)
    (b := z * Complex.exp (-(t : ℂ) * Complex.I)) hlt hst (one_sub_star_ne_zero hlt) rfl
  dsimp only [derivKernelWeight]; rw [hzt] at hpt ⊢; simpa only [mul_comm α] using hpt

private lemma integral_derivKernelWeight_rpow (α β : ℂ) (q : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t, (derivKernelWeight α β z t) ^ q ∂circleProbMeasure =
      (1 - ‖z‖ ^ 2) ^ (1 - 2 * q) *
        ordinaryHypergeometric (1 - ((α + β).re + 2) * q / 2)
          (1 - ((α + β).re + 2) * q / 2) 1 (‖z‖ ^ 2) := by
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr_abs : |‖z‖| < 1 := by rw [abs_of_nonneg (norm_nonneg z)]; exact hz
  set u : ℝ := ((α + β).re + 2) * q
  have hfun : ∀ t : ℝ, (derivKernelWeight α β z t) ^ q =
      (1 - ‖z‖ ^ 2) ^ (1 - 2 * q) * ((1 - ‖z‖ ^ 2) ^ (u - 1) /
        ‖1 - (‖z‖ : ℂ) * Complex.exp (((z.arg - t : ℝ) : ℂ) * Complex.I)‖ ^ u) := fun t ↦ by
    have hz_rot : z * Complex.exp (-(t : ℂ) * Complex.I) =
        (‖z‖ : ℂ) * Complex.exp (((z.arg - t : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    dsimp only [derivKernelWeight]
    rw [hz_rot, Real.div_rpow (Real.rpow_nonneg h1z2.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul h1z2.le, ← Real.rpow_mul (norm_nonneg _), ← mul_div_assoc,
      ← Real.rpow_add h1z2]
    congr 2; dsimp only [u]; ring
  rw [integral_circleProbMeasure, smul_eq_mul,
    intervalIntegral.integral_congr fun t _ ↦ hfun t, intervalIntegral.integral_const_mul,
    ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc, ← one_div,
    integral_poisson_weight_rpow_two_pi u ‖z‖ z.arg hr_abs]

private lemma integral_derivKernelWeight_mul_norm_le_holder {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemCircleLp f (ENNReal.ofReal p))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t, derivKernelWeight α β z t *
        ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure ≤
      derivHyperFactor α β q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        circleLpNorm f (ENNReal.ofReal p) := by
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr_abs : |‖z‖| < 1 := by rw [abs_of_nonneg (norm_nonneg z)]; exact hz
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (ae_of_all _ fun t ↦ derivKernelWeight_nonneg α β hz t)
    (ae_of_all _ fun _ ↦ norm_nonneg _)
    (memLp_derivKernelWeight hre hz (ENNReal.ofReal q)) (memCircleLp_iff.mp hf).norm
  have hf_eq : (∫ t, ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ^ p ∂circleProbMeasure) ^ (1 / p) =
      circleLpNorm f (ENNReal.ofReal p) := by
    rw [circleLpNorm_ofReal_eq_integral_rpow hpq.pos (memCircleLp_iff.mp hf).aestronglyMeasurable,
      integral_circleProbMeasure, smul_eq_mul]
  have hW_eq : (∫ t, (derivKernelWeight α β z t) ^ q ∂circleProbMeasure) ^ (1 / q) =
      derivHyperFactor α β q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) := by
    rw [integral_derivKernelWeight_rpow α β q hz,
      Real.mul_rpow (Real.rpow_nonneg h1z2.le _)
        (ordinaryHypergeometric_one_sub_half_pos (mul_nonneg (by linarith) hpq.symm.pos.le)
          hr_abs).le,
      ← Real.rpow_mul h1z2.le, ← derivHyperFactor_def]
    have hexp : (1 - 2 * q) * (1 / q) = -(1 + 1 / p) := by
      have hinv := hpq.inv_add_inv_eq_one
      have hq_ne : q ≠ 0 := hpq.symm.pos.ne'; have hp_ne : p ≠ 0 := hpq.pos.ne'
      field_simp [hq_ne, hp_ne] at hinv ⊢; linarith
    rw [hexp, Real.rpow_neg h1z2.le, mul_comm, ← div_eq_mul_inv]
  rwa [hf_eq, hW_eq] at hhold

private lemma integral_derivKernelWeight_mul_norm_le_top {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t, derivKernelWeight α β z t *
        ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure ≤
      derivHyperFactor α β 1 ‖z‖ / (1 - ‖z‖ ^ 2) * circleLpNorm f ∞ := by
  have hf_mem := memCircleLp_iff.mp hf
  have hae : ∀ᵐ (t : ℝ) ∂circleProbMeasure,
      ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ≤ circleLpNorm f ∞ := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I)))
      (μ := circleProbMeasure)] with t ht
    rw [circleLpNorm_top_eq_eLpNormEssSup hf_mem.aestronglyMeasurable]
    have hfin : eLpNormEssSup (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I)))
        circleProbMeasure ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hf_mem.aestronglyMeasurable]; exact hf_mem.eLpNorm_ne_top
    simpa [ofReal_norm] using ENNReal.toReal_mono hfin ht
  have hf1_int : Integrable (fun t : ℝ ↦ ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)
      circleProbMeasure := (memLp_one_iff_integrable.mp (hf_mem.mono_exponent le_top)).norm
  have hW_int : Integrable (derivKernelWeight α β z) circleProbMeasure :=
    memLp_one_iff_integrable.mp (memLp_derivKernelWeight hre hz 1)
  have hprod_int : Integrable (fun t : ℝ ↦ derivKernelWeight α β z t *
      ‖f (Complex.exp ((t : ℂ) * Complex.I))‖) circleProbMeasure :=
    (hf1_int.const_mul ((1 - ‖z‖ ^ 2) ^ (α + β).re / (1 - ‖z‖) ^ ((α + β).re + 2))).mono'
      ((continuous_derivKernelWeight α β hz).aestronglyMeasurable.mul hf1_int.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (derivKernelWeight_nonneg α β hz t) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (derivKernelWeight_le hre hz t) (norm_nonneg _))
  have hle := integral_mono_ae hprod_int (hW_int.mul_const (circleLpNorm f ∞)) <|
    hae.mono fun t ht ↦ mul_le_mul_of_nonneg_left ht (derivKernelWeight_nonneg α β hz t)
  rw [integral_mul_const] at hle
  have hW1 : ∫ t, derivKernelWeight α β z t ∂circleProbMeasure =
      derivHyperFactor α β 1 ‖z‖ / (1 - ‖z‖ ^ 2) := by
    have hq1 := integral_derivKernelWeight_rpow α β 1 hz
    simp only [Real.rpow_one, mul_one] at hq1
    rw [hq1, derivHyperFactor_def, div_one, Real.rpow_one, mul_one,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, mul_comm, ← div_eq_mul_inv]
  rwa [hW1] at hle

/-- First-order holomorphic Wirtinger derivative bound with radial factor
$C_{\alpha,\beta,p}(|z|)$ for $f \in L^p(\mathbb{T})$, $1 < p < \infty$, and $|z| < 1$. -/
theorem norm_wirtingerDz_poissonIntegralAB_le {α β : ℂ} (hre : -1 < (α + β).re) {f : ℂ → ℂ}
    {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemCircleLp f (ENNReal.ofReal p)) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ ≤
      derivBoundFnZ α β q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f (ENNReal.ofReal p) := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le)
  refine ((norm_wirtingerDz_poissonIntegralAB_le_integral α β hf1 hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_holder hre hpq hf hz)
      (by positivity))).trans_eq ?_
  rw [derivBoundFnZ_def]; ring

/-- Uniform-in-$|z|$ first-order holomorphic Wirtinger derivative bound with constant
$C_{\alpha,\beta,p}$ for $\mathrm{Re}(\alpha + \beta) > -1$, $1 < p < \infty$, and $|z| < 1$. -/
theorem norm_wirtingerDz_poissonIntegralAB_le_const {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemCircleLp f (ENNReal.ofReal p))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ ≤
      derivBoundConstZ α β q / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f (ENNReal.ofReal p) := by
  refine (norm_wirtingerDz_poissonIntegralAB_le hre hpq hf hz).trans ?_
  have hC := derivBoundFnZ_le_derivBoundConstZ hre (Real.holderConjugate_iff.mp hpq.symm).1.le
    (⟨norm_nonneg z, hz⟩ : ‖z‖ ∈ Set.Ico (0 : ℝ) 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _))
    (Real.exp_pos _).le) (circleLpNorm_nonneg _ _)

/-- First-order antiholomorphic Wirtinger derivative bound with radial factor
$D_{\alpha,\beta,p}(|z|)$ for $f \in L^p(\mathbb{T})$, $1 < p < \infty$, and $|z| < 1$. -/
theorem norm_wirtingerDbar_poissonIntegralAB_le {α β : ℂ} (hre : -1 < (α + β).re) {f : ℂ → ℂ}
    {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemCircleLp f (ENNReal.ofReal p)) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖wirtingerDbar (poissonIntegralAB α β f) z‖ ≤
      derivBoundFnBar α β q ‖z‖ / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f (ENNReal.ofReal p) := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le)
  refine ((norm_wirtingerDbar_poissonIntegralAB_le_integral α β hf1 hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_holder hre hpq hf hz)
      (by positivity))).trans_eq ?_
  rw [derivBoundFnBar_def]; ring

/-- Uniform-in-$|z|$ first-order antiholomorphic Wirtinger derivative bound with constant
$D_{\alpha,\beta,p}$ for $\mathrm{Re}(\alpha + \beta) > -1$, $1 < p < \infty$, and $|z| < 1$. -/
theorem norm_wirtingerDbar_poissonIntegralAB_le_const {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q) (hf : MemCircleLp f (ENNReal.ofReal p))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDbar (poissonIntegralAB α β f) z‖ ≤
      derivBoundConstBar α β q / (1 - ‖z‖ ^ 2) ^ (1 + 1 / p) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f (ENNReal.ofReal p) := by
  refine (norm_wirtingerDbar_poissonIntegralAB_le hre hpq hf hz).trans ?_
  have hD := derivBoundFnBar_le_derivBoundConstBar hre (Real.holderConjugate_iff.mp hpq.symm).1.le
    (⟨norm_nonneg z, hz⟩ : ‖z‖ ∈ Set.Ico (0 : ℝ) 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hD (Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _))
    (Real.exp_pos _).le) (circleLpNorm_nonneg _ _)

/-- Endpoint ($p = \infty, q = 1$) holomorphic Wirtinger derivative bound with radial factor
$C_{\alpha,\beta,\infty}(|z|)$ for $f \in L^\infty(\mathbb{T})$ and $|z| < 1$. -/
theorem norm_wirtingerDz_poissonIntegralAB_le_top {α β : ℂ} (hre : -1 < (α + β).re) {f : ℂ → ℂ}
    (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ ≤
      derivBoundFnZ α β 1 ‖z‖ / (1 - ‖z‖ ^ 2) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f ∞ := by
  refine ((norm_wirtingerDz_poissonIntegralAB_le_integral α β (hf.mono_exponent le_top) hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_top hre hf hz)
      (by positivity))).trans_eq ?_
  rw [derivBoundFnZ_def]; ring

/-- Uniform-in-$|z|$ endpoint ($p = \infty, q = 1$) holomorphic Wirtinger derivative bound. -/
theorem norm_wirtingerDz_poissonIntegralAB_le_const_top {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ ≤
      derivBoundConstZ α β 1 / (1 - ‖z‖ ^ 2) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f ∞ := by
  refine (norm_wirtingerDz_poissonIntegralAB_le_top hre hf hz).trans ?_
  have hC := derivBoundFnZ_le_derivBoundConstZ hre le_rfl (⟨norm_nonneg z, hz⟩ : ‖z‖ ∈ Ico 0 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (by nlinarith [norm_nonneg z])) (Real.exp_pos _).le)
    (circleLpNorm_nonneg _ _)

/-- Endpoint ($p = \infty, q = 1$) antiholomorphic Wirtinger derivative bound with radial factor
$D_{\alpha,\beta,\infty}(|z|)$ for $f \in L^\infty(\mathbb{T})$ and $|z| < 1$. -/
theorem norm_wirtingerDbar_poissonIntegralAB_le_top {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDbar (poissonIntegralAB α β f) z‖ ≤
      derivBoundFnBar α β 1 ‖z‖ / (1 - ‖z‖ ^ 2) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f ∞ := by
  refine ((norm_wirtingerDbar_poissonIntegralAB_le_integral α β (hf.mono_exponent le_top) hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_top hre hf hz)
      (by positivity))).trans_eq ?_
  rw [derivBoundFnBar_def]; ring

/-- Uniform-in-$|z|$ endpoint ($p = \infty, q = 1$) antiholomorphic Wirtinger derivative bound. -/
theorem norm_wirtingerDbar_poissonIntegralAB_le_const_top {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDbar (poissonIntegralAB α β f) z‖ ≤
      derivBoundConstBar α β 1 / (1 - ‖z‖ ^ 2) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * circleLpNorm f ∞ := by
  refine (norm_wirtingerDbar_poissonIntegralAB_le_top hre hf hz).trans ?_
  have hD := derivBoundFnBar_le_derivBoundConstBar hre le_rfl (⟨norm_nonneg z, hz⟩ : ‖z‖ ∈ Ico 0 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hD (by nlinarith [norm_nonneg z])) (Real.exp_pos _).le)
    (circleLpNorm_nonneg _ _)

end DerivativeBounds

/-! ### 3. Asymptotic Sharpness as $\alpha, \beta \to 0$ and Counterexample -/

section Sharpness

private lemma continuousAt_norm_poissonNormConst_zero :
    ContinuousAt (fun ab : ℂ × ℂ ↦ ‖poissonNormConst ab.1 ab.2‖) (0, 0) := by
  have hne : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ1 : ContinuousAt (fun ab : ℂ × ℂ ↦ Complex.Gamma (ab.1 + 1)) (0, 0) :=
    (Complex.continuousAt_Gamma _ (by simpa using hne)).comp
      (continuous_fst.add continuous_const).continuousAt
  have hΓ2 : ContinuousAt (fun ab : ℂ × ℂ ↦ Complex.Gamma (ab.2 + 1)) (0, 0) :=
    (Complex.continuousAt_Gamma _ (by simpa using hne)).comp
      (continuous_snd.add continuous_const).continuousAt
  have hΓ12 : ContinuousAt (fun ab : ℂ × ℂ ↦ Complex.Gamma (ab.1 + ab.2 + 1)) (0, 0) :=
    (Complex.continuousAt_Gamma _ (by simpa using hne)).comp
      ((continuous_fst.add continuous_snd).add continuous_const).continuousAt
  have hdiv : ContinuousAt (fun ab : ℂ × ℂ ↦ poissonNormConst ab.1 ab.2) (0, 0) := by
    have heq : (fun ab : ℂ × ℂ ↦ poissonNormConst ab.1 ab.2) = fun ab ↦
        Complex.Gamma (ab.1 + 1) * Complex.Gamma (ab.2 + 1) / Complex.Gamma (ab.1 + ab.2 + 1) :=
      funext fun _ ↦ poissonNormConst_def _ _
    rw [heq]; exact (hΓ1.mul hΓ2).div hΓ12 (by simp [Complex.Gamma_one])
  exact hdiv.norm

private lemma continuousAt_derivHyperLimit_zero {q : ℝ} (hq : 1 ≤ q) :
    ContinuousAt (fun ab : ℂ × ℂ ↦ derivHyperLimit ab.1 ab.2 q) (0, 0) := by
  have hre : Continuous (fun ab : ℂ × ℂ ↦ (ab.1 + ab.2).re) :=
    Complex.continuous_re.comp (continuous_fst.add continuous_snd)
  have hΓ_num : ContinuousAt (fun ab : ℂ × ℂ ↦ Real.Gamma (((ab.1 + ab.2).re + 2) * q - 1))
      (0, 0) :=
    (Real.differentiableAt_Gamma fun m hm ↦ by
      simp only [add_zero, Complex.zero_re, zero_add] at hm
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (((hre.add continuous_const).mul continuous_const).sub continuous_const).continuousAt
  have hΓ_den : ContinuousAt (fun ab : ℂ × ℂ ↦ (Real.Gamma (((ab.1 + ab.2).re + 2) * q / 2)) ^ 2)
      (0, 0) :=
    ((Real.differentiableAt_Gamma fun m hm ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, add_zero, Complex.zero_re, zero_add] at hm
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (((hre.add continuous_const).mul continuous_const).div_const 2).continuousAt).pow 2
  have hden_pos : 0 < (((0 : ℂ) + 0).re + 2) * q / 2 := by simp; linarith
  have heq : (fun ab : ℂ × ℂ ↦ derivHyperLimit ab.1 ab.2 q) = fun ab ↦
      (Real.Gamma (((ab.1 + ab.2).re + 2) * q - 1) /
        (Real.Gamma (((ab.1 + ab.2).re + 2) * q / 2)) ^ 2) ^ (1 / q) :=
    funext fun _ ↦ derivHyperLimit_def _ _ _
  rw [heq]
  exact (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).continuousAt.comp
    (hΓ_num.div hΓ_den (pow_ne_zero 2 (Real.Gamma_pos_of_pos hden_pos).ne'))

/-- Continuity of the holomorphic derivative constant $C_{\alpha,\beta,p}$ at $(\alpha,\beta) =
(0, 0)$ for $q \ge 1$. -/
theorem tendsto_derivBoundConstZ_zero {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun ab : ℂ × ℂ ↦ derivBoundConstZ ab.1 ab.2 q) (𝓝 (0, 0))
      (𝓝 (derivBoundConstZ 0 0 q)) := by
  have hcont : ContinuousAt (fun ab : ℂ × ℂ ↦ derivBoundConstZ ab.1 ab.2 q) (0, 0) := by
    rw [show (fun ab : ℂ × ℂ ↦ derivBoundConstZ ab.1 ab.2 q) = fun ab ↦
      ‖poissonNormConst ab.1 ab.2‖ * (‖ab.1 + 1‖ + ‖ab.2‖) * derivHyperLimit ab.1 ab.2 q from
      funext fun _ ↦ derivBoundConstZ_def _ _ _]
    exact (continuousAt_norm_poissonNormConst_zero.mul
      ((continuous_fst.add continuous_const).norm.add continuous_snd.norm).continuousAt).mul
      (continuousAt_derivHyperLimit_zero hq)
  exact hcont.tendsto

/-- Continuity of the antiholomorphic derivative constant $D_{\alpha,\beta,p}$ at
$(\alpha,\beta) = (0, 0)$ for $q \ge 1$. -/
theorem tendsto_derivBoundConstBar_zero {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun ab : ℂ × ℂ ↦ derivBoundConstBar ab.1 ab.2 q) (𝓝 (0, 0))
      (𝓝 (derivBoundConstBar 0 0 q)) := by
  have hcont : ContinuousAt (fun ab : ℂ × ℂ ↦ derivBoundConstBar ab.1 ab.2 q) (0, 0) := by
    rw [show (fun ab : ℂ × ℂ ↦ derivBoundConstBar ab.1 ab.2 q) = fun ab ↦
      ‖poissonNormConst ab.1 ab.2‖ * (‖ab.2 + 1‖ + ‖ab.1‖) * derivHyperLimit ab.1 ab.2 q from
      funext fun _ ↦ derivBoundConstBar_def _ _ _]
    exact (continuousAt_norm_poissonNormConst_zero.mul
      ((continuous_snd.add continuous_const).norm.add continuous_fst.norm).continuousAt).mul
      (continuousAt_derivHyperLimit_zero hq)
  exact hcont.tendsto

/-- Smooth Hölder extremal boundary family for $\partial_z K_{0,0}[f](r)$. -/
noncomputable def derivExtremalZ (q r : ℝ) (ζ : ℂ) : ℂ :=
  ζ * (1 - (r : ℂ) * star ζ) ^ 2 / ((‖1 - (r : ℂ) * star ζ‖ ^ (2 * q) : ℝ) : ℂ)

/-- Smooth Hölder extremal boundary family for $\partial_{\bar{z}} K_{0,0}[f](r)$. -/
noncomputable def derivExtremalBar (q r : ℝ) (ζ : ℂ) : ℂ :=
  star (derivExtremalZ q r ζ)

/-- Defining formula for `derivExtremalZ`. -/
theorem derivExtremalZ_def (q r : ℝ) (ζ : ℂ) :
    derivExtremalZ q r ζ =
      ζ * (1 - (r : ℂ) * star ζ) ^ 2 / ((‖1 - (r : ℂ) * star ζ‖ ^ (2 * q) : ℝ) : ℂ) := by rfl

/-- Defining formula for `derivExtremalBar`. -/
theorem derivExtremalBar_def (q r : ℝ) (ζ : ℂ) :
    derivExtremalBar q r ζ = star (derivExtremalZ q r ζ) := by rfl

private lemma continuousOn_derivExtremalZ (q : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (derivExtremalZ q r) (Metric.sphere (0 : ℂ) 1) := by
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, 1 - (r : ℂ) * star ζ ≠ 0 := fun ζ hζ ↦
    one_sub_ne_zero (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_star,
      mem_sphere_zero_iff_norm.mp hζ, mul_one]; exact hr.2)
  rw [show derivExtremalZ q r = fun ζ ↦
      ζ * (1 - (r : ℂ) * star ζ) ^ 2 / ((‖1 - (r : ℂ) * star ζ‖ ^ (2 * q) : ℝ) : ℂ) from
    funext (derivExtremalZ_def q r)]
  exact (continuousOn_id.mul
    ((continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).pow 2)).div
    (Complex.continuous_ofReal.comp_continuousOn <| ContinuousOn.rpow
      (continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).norm
      continuousOn_const fun ζ hζ ↦ Or.inl (norm_ne_zero_iff.mpr (hne ζ hζ)))
    fun ζ hζ ↦ Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne ζ hζ)) _).ne'

/-- For $r \in (0, 1)$, `derivExtremalZ q r` lies in $L^p(\mathbb{T})$ for every exponent $p$. -/
theorem memCircleLp_derivExtremalZ (q : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ≥0∞) :
    MemCircleLp (derivExtremalZ q r) p :=
  MemCircleLp.continuousOn_sphere (continuousOn_derivExtremalZ q hr) p

/-- For $r \in (0, 1)$, `derivExtremalBar q r` lies in $L^p(\mathbb{T})$ for every exponent $p$. -/
theorem memCircleLp_derivExtremalBar (q : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ≥0∞) :
    MemCircleLp (derivExtremalBar q r) p :=
  MemCircleLp.continuousOn_sphere
    (Complex.conjCLE.continuous.comp_continuousOn (continuousOn_derivExtremalZ q hr)) p

private lemma poissonNormConst_zero_zero : poissonNormConst 0 0 = 1 := by
  rw [poissonNormConst_def]; simp [Complex.Gamma_one]

private lemma integral_norm_one_sub_rpow_neg_two_q (q : ℝ) {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ (-(2 * q)) =
      (1 - r ^ 2) ^ (1 - 2 * q) * ordinaryHypergeometric (1 - q) (1 - q) 1 (r ^ 2) := by
  have h1r2 := one_sub_sq_pos_of_abs_lt_one hr
  have h := integral_poisson_weight_rpow_two_pi (2 * q) r 0 hr
  have hfun : (fun t : ℝ ↦ (1 - r ^ 2) ^ (2 * q - 1) /
      ‖1 - (r : ℂ) * Complex.exp (((0 - t : ℝ) : ℂ) * Complex.I)‖ ^ (2 * q)) = fun t : ℝ ↦
      (1 - r ^ 2) ^ (2 * q - 1) *
        ‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ (-(2 * q)) := by
    ext t; rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), zero_sub, Complex.ofReal_neg]
  rw [hfun, intervalIntegral.integral_const_mul, one_div,
    show (1 : ℝ) - 2 * q / 2 = 1 - q by ring] at h
  have hpos : 0 < (1 - r ^ 2) ^ (2 * q - 1) := Real.rpow_pos_of_pos h1r2 _
  have hinv : ((1 - r ^ 2) ^ (2 * q - 1))⁻¹ = (1 - r ^ 2) ^ (1 - 2 * q) := by
    rw [← Real.rpow_neg h1r2.le]; congr 1; ring
  rw [← h, ← hinv, ← mul_assoc, mul_comm ((1 - r ^ 2) ^ (2 * q - 1))⁻¹, mul_assoc,
    inv_mul_cancel_left₀ hpos.ne']

private lemma circleLpNorm_derivExtremalZ_eq {p q r : ℝ} (hpq : p.HolderConjugate q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    circleLpNorm (derivExtremalZ q r) (ENNReal.ofReal p) =
      ((1 - r ^ 2) ^ (1 - 2 * q) * ordinaryHypergeometric (1 - q) (1 - q) 1 (r ^ 2)) ^
        (1 / p) := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1.le]; exact hr.2
  rw [circleLpNorm_ofReal_eq_integral_rpow hpq.pos
    (memCircleLp_iff.mp (memCircleLp_derivExtremalZ q hr (ENNReal.ofReal p))).aestronglyMeasurable]
  congr 1; rw [← integral_norm_one_sub_rpow_neg_two_q q hr_abs]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hstar : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-(t : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hnpos : 0 < ‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr <| one_sub_ne_zero (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_exp_neg_mul_I, mul_one]
      exact hr.2)
  rw [derivExtremalZ_def, hstar, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _),
    ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_sub hnpos, ← Real.rpow_mul hnpos.le]
  congr 1
  have hinv := hpq.inv_add_inv_eq_one
  have hp_ne : p ≠ 0 := hpq.pos.ne'; have hq_ne : q ≠ 0 := hpq.symm.pos.ne'
  field_simp [hp_ne, hq_ne] at hinv ⊢; linarith

/-- Strict positivity of `circleLpNorm (derivExtremalZ q r) (ENNReal.ofReal p)`. -/
theorem circleLpNorm_derivExtremalZ_pos {p q r : ℝ} (hpq : p.HolderConjugate q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < circleLpNorm (derivExtremalZ q r) (ENNReal.ofReal p) := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1.le]; exact hr.2
  rw [circleLpNorm_derivExtremalZ_eq hpq hr]
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (one_sub_sq_pos_of_abs_lt_one hr_abs) _)
    (by simpa [show (1 : ℝ) - 2 * q / 2 = 1 - q by ring] using
      ordinaryHypergeometric_one_sub_half_pos (u := 2 * q) (by linarith [hpq.symm.pos]) hr_abs)) _

/-- Strict positivity of `circleLpNorm (derivExtremalBar q r) (ENNReal.ofReal p)`. -/
theorem circleLpNorm_derivExtremalBar_pos {p q r : ℝ} (hpq : p.HolderConjugate q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < circleLpNorm (derivExtremalBar q r) (ENNReal.ofReal p) := by
  rw [show derivExtremalBar q r = fun ζ ↦ star (derivExtremalZ q r ζ) from
    funext (derivExtremalBar_def q r), circleLpNorm_conj]
  exact circleLpNorm_derivExtremalZ_pos hpq hr

private lemma wirtingerDeriv_poissonKernelAB_zero_zero {w : ℂ} (hw : ‖w‖ < 1) :
    TauCeti.wirtingerDeriv (poissonKernelAB 0 0) w 1 = 1 / (1 - w) ^ 2 := by
  rw [← wirtingerDz_def, show poissonKernelAB 0 0 = fun y ↦ poissonNormConst 0 0 * uKernel 0 0 y
      from funext (poissonKernelAB_def 0 0), wirtingerDz_const_mul, poissonNormConst_zero_zero,
    one_mul, wirtingerDz_def, wirtingerDeriv_uKernel_apply_one_expanded 0 0 hw]
  simp

private lemma poissonIntegralAB_zero_zero_conj {f : ℂ → ℂ} (hf : MemCircleLp f 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    poissonIntegralAB 0 0 (fun ζ ↦ star (f ζ)) z = star (poissonIntegralAB 0 0 f z) := by
  rw [poissonIntegralAB_def, poissonIntegralAB_def, Complex.real_smul, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm (star _)]
  congr 1
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_poissonKernelAB_mul 0 0 hf hz)
  change _ = Complex.conjCLE.toContinuousLinearMap _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hwt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hz
  have hreal : star (poissonKernelAB 0 0 (z * Complex.exp (-(t : ℂ) * Complex.I))) =
      poissonKernelAB 0 0 (z * Complex.exp (-(t : ℂ) * Complex.I)) := by
    rw [poissonKernelAB_def, poissonNormConst_zero_zero, one_mul,
      uKernel_eq_of_eq_of_im_zero (α := 0) (β := 0) rfl rfl hwt]; simp
  change _ = star (poissonKernelAB 0 0 (z * Complex.exp (-(t : ℂ) * Complex.I)) *
    f (Complex.exp ((t : ℂ) * Complex.I)))
  rw [star_mul, hreal, mul_comm]

private lemma norm_wirtingerDz_derivExtremalZ_eq {q r : ℝ} (hq : 0 ≤ q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖wirtingerDz (poissonIntegralAB 0 0 (derivExtremalZ q r)) (r : ℂ)‖ =
      (1 - r ^ 2) ^ (1 - 2 * q) * ordinaryHypergeometric (1 - q) (1 - q) 1 (r ^ 2) := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1.le]; exact hr.2
  have hr_norm : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr_abs
  rw [wirtingerDz_poissonIntegralAB 0 0 (memCircleLp_derivExtremalZ q hr 1) hr_norm]
  have hcongr : ∀ t : ℝ, Complex.exp (-(t : ℂ) * Complex.I) *
      TauCeti.wirtingerDeriv (poissonKernelAB 0 0)
        ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) 1 *
      derivExtremalZ q r (Complex.exp ((t : ℂ) * Complex.I)) =
      ((‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ (-(2 * q)) : ℝ) : ℂ) := fun t ↦ by
    have hwt : ‖(r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hr_norm
    have hstar : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-(t : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have h1ne := one_sub_ne_zero hwt
    have hexp_mul : Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [wirtingerDeriv_poissonKernelAB_zero_zero hwt, derivExtremalZ_def, hstar,
      Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv]
    have hden_ne : ((‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ (2 * q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr h1ne) _).ne'
    have hsq_ne : (1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ 2 ≠ 0 := pow_ne_zero 2 h1ne
    calc _ = (Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) *
            ((1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ 2 /
              (1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ 2) *
            ((‖1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ (2 * q) : ℝ) : ℂ)⁻¹ := by
          field_simp [hden_ne, hsq_ne]
      _ = _ := by rw [hexp_mul, div_self hsq_ne, one_mul, one_mul]
  rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t, intervalIntegral.integral_ofReal,
    Complex.real_smul, ← Complex.ofReal_mul, integral_norm_one_sub_rpow_neg_two_q q hr_abs,
    Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg (Real.rpow_nonneg (one_sub_sq_pos_of_abs_lt_one hr_abs).le _)
    (by simpa [show (1 : ℝ) - 2 * q / 2 = 1 - q by ring] using
      (ordinaryHypergeometric_one_sub_half_pos (u := 2 * q) (by linarith) hr_abs).le)

/-- Exact finite-radius attainment of `derivBoundFnZ 0 0 q r` by `derivExtremalZ q r`. -/
theorem norm_wirtingerDz_poissonIntegralAB_zero_zero_derivExtremalZ {p q r : ℝ}
    (hpq : p.HolderConjugate q) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) ^ (1 + 1 / p) *
      ‖wirtingerDz (poissonIntegralAB 0 0 (derivExtremalZ q r)) (r : ℂ)‖ /
      circleLpNorm (derivExtremalZ q r) (ENNReal.ofReal p) = derivBoundFnZ 0 0 q r := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1.le]; exact hr.2
  have h1r2 := one_sub_sq_pos_of_abs_lt_one hr_abs
  have hF_pos : 0 < ordinaryHypergeometric (1 - q) (1 - q) 1 (r ^ 2) := by
    simpa [show (1 : ℝ) - 2 * q / 2 = 1 - q by ring] using
      ordinaryHypergeometric_one_sub_half_pos (u := 2 * q) (by linarith [hpq.symm.pos]) hr_abs
  rw [norm_wirtingerDz_derivExtremalZ_eq hpq.symm.pos.le hr, circleLpNorm_derivExtremalZ_eq hpq hr]
  set A : ℝ := (1 - r ^ 2) ^ (1 - 2 * q) * ordinaryHypergeometric (1 - q) (1 - q) 1 (r ^ 2)
  have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos h1r2 _) hF_pos
  have hdiv : A / A ^ (1 / p) = A ^ (1 / q) := by
    conv_lhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_sub hA_pos]; congr 1; linarith [hpq.inv_add_inv_eq_one, one_div p, one_div q]
  rw [mul_div_assoc, hdiv, Real.mul_rpow (Real.rpow_nonneg h1r2.le _) hF_pos.le,
    ← Real.rpow_mul h1r2.le, ← mul_assoc, ← Real.rpow_add h1r2]
  have hexp : (1 + 1 / p) + (1 - 2 * q) * (1 / q) = 0 := by
    have hinv := hpq.inv_add_inv_eq_one
    have hp_ne : p ≠ 0 := hpq.pos.ne'; have hq_ne : q ≠ 0 := hpq.symm.pos.ne'
    field_simp [hp_ne, hq_ne] at hinv ⊢; linarith
  rw [hexp, Real.rpow_zero, one_mul, derivBoundFnZ_def, poissonNormConst_zero_zero,
    derivHyperFactor_def]
  simp

/-- Exact finite-radius attainment of `derivBoundFnBar 0 0 q r` by `derivExtremalBar q r`. -/
theorem norm_wirtingerDbar_poissonIntegralAB_zero_zero_derivExtremalBar {p q r : ℝ}
    (hpq : p.HolderConjugate q) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) ^ (1 + 1 / p) *
      ‖wirtingerDbar (poissonIntegralAB 0 0 (derivExtremalBar q r)) (r : ℂ)‖ /
      circleLpNorm (derivExtremalBar q r) (ENNReal.ofReal p) = derivBoundFnBar 0 0 q r := by
  have heq : derivExtremalBar q r = fun ζ ↦ star (derivExtremalZ q r ζ) :=
    funext (derivExtremalBar_def q r)
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hev : poissonIntegralAB 0 0 (derivExtremalBar q r) =ᶠ[𝓝 (r : ℂ)]
      fun z ↦ star (poissonIntegralAB 0 0 (derivExtremalZ q r) z) := by
    filter_upwards [isOpen_ball.mem_nhds hr_ball] with z hz
    rw [heq]; exact poissonIntegralAB_zero_zero_conj (memCircleLp_derivExtremalZ q hr 1)
      (mem_ball_zero_iff.mp hz)
  rw [wirtingerDbar_congr_nhds hev, wirtingerDbar_conj, norm_star, heq, circleLpNorm_conj,
    norm_wirtingerDz_poissonIntegralAB_zero_zero_derivExtremalZ hpq hr, derivBoundFnZ_def,
    derivBoundFnBar_def]

/-- Sharpness of $C_{0,0,p}$ along `derivExtremalZ q r` as $r \to 1^-$. -/
theorem norm_wirtingerDz_poissonIntegralAB_zero_zero_sharp {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    Tendsto
      (fun r : ℝ ↦
        (1 - r ^ 2) ^ (1 + 1 / p) *
          ‖wirtingerDz (poissonIntegralAB 0 0 (derivExtremalZ q r)) (r : ℂ)‖ /
          circleLpNorm (derivExtremalZ q r) (ENNReal.ofReal p))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (derivBoundConstZ 0 0 q)) := by
  have hlim := tendsto_derivHyperFactor_one_left (α := 0) (β := 0) (by simp)
    (Real.holderConjugate_iff.mp hpq.symm).1.le
  rw [show derivHyperLimit 0 0 q = derivBoundConstZ 0 0 q by
    rw [derivBoundConstZ_def, poissonNormConst_zero_zero]; simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [norm_wirtingerDz_poissonIntegralAB_zero_zero_derivExtremalZ hpq hr, derivBoundFnZ_def,
    poissonNormConst_zero_zero]; simp

/-- Sharpness of $D_{0,0,p}$ along `derivExtremalBar q r` as $r \to 1^-$. -/
theorem norm_wirtingerDbar_poissonIntegralAB_zero_zero_sharp {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    Tendsto
      (fun r : ℝ ↦
        (1 - r ^ 2) ^ (1 + 1 / p) *
          ‖wirtingerDbar (poissonIntegralAB 0 0 (derivExtremalBar q r)) (r : ℂ)‖ /
          circleLpNorm (derivExtremalBar q r) (ENNReal.ofReal p))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (derivBoundConstBar 0 0 q)) := by
  have hlim := tendsto_derivHyperFactor_one_left (α := 0) (β := 0) (by simp)
    (Real.holderConjugate_iff.mp hpq.symm).1.le
  rw [show derivHyperLimit 0 0 q = derivBoundConstBar 0 0 q by
    rw [derivBoundConstBar_def, poissonNormConst_zero_zero]; simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [norm_wirtingerDbar_poissonIntegralAB_zero_zero_derivExtremalBar hpq hr, derivBoundFnBar_def,
    poissonNormConst_zero_zero]; simp

/-- The $p = 2$ candidate extremal family
$f_\rho(e^{is}) = (1 - \rho^2)^{-2} (1 + \cos s) e^{is}$ evaluated on $\mathbb{C}$. -/
noncomputable def theorem2ProofExtremal (ρ : ℝ) (ζ : ℂ) : ℂ :=
  (((1 - ρ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (1 + (ζ.re : ℂ)) * ζ

/-- Defining formula for `theorem2ProofExtremal`. -/
theorem theorem2ProofExtremal_def (ρ : ℝ) (ζ : ℂ) :
    theorem2ProofExtremal ρ ζ =
      (((1 - ρ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (1 + (ζ.re : ℂ)) * ζ := by rfl

/-- Exact evaluation $C_{0,0,2} = \sqrt{2}$. -/
theorem derivBoundConstZ_zero_zero_two : derivBoundConstZ 0 0 2 = Real.sqrt 2 := by
  rw [derivBoundConstZ_def, poissonNormConst_zero_zero, derivHyperLimit_def]
  have h3 : Real.Gamma 3 = 2 := by
    simpa [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num] using Real.Gamma_nat_eq_factorial 2
  have h2 : Real.Gamma 2 = 1 := by
    simpa [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num] using Real.Gamma_nat_eq_factorial 1
  simp only [zero_add, add_zero, norm_one, norm_zero, Complex.zero_re, one_mul]
  rw [show (2 : ℝ) * 2 - 1 = 3 by norm_num, show (2 : ℝ) * 2 / 2 = 2 by norm_num,
    h3, h2, one_pow, div_one, Real.sqrt_eq_rpow]

private lemma circleLpNorm_base_extremal_two :
    circleLpNorm (fun ζ : ℂ ↦ (1 + (ζ.re : ℂ)) * ζ) (ENNReal.ofReal 2) = Real.sqrt (3 / 2) := by
  have hcont : Continuous (fun ζ : ℂ ↦ (1 + (ζ.re : ℂ)) * ζ) :=
    (continuous_const.add (Complex.continuous_ofReal.comp Complex.continuous_re)).mul continuous_id
  have hmem := MemCircleLp.continuousOn_sphere hcont.continuousOn (ENNReal.ofReal 2)
  rw [circleLpNorm_ofReal_eq_integral_rpow (by norm_num : (0 : ℝ) < 2)
    (memCircleLp_iff.mp hmem).aestronglyMeasurable]
  have hint_eq : (∫ t in (0 : ℝ)..2 * Real.pi,
      ‖(1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
        Complex.exp ((t : ℂ) * Complex.I)‖ ^ (2 : ℝ)) = 3 * Real.pi := by
    let F : ℝ → ℝ := fun t ↦ 3 / 2 * t + 2 * Real.sin t + 1 / 4 * Real.sin (2 * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F
        (‖(1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I)‖ ^ (2 : ℝ)) t := fun t _ ↦ by
      have hnn : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
      rw [Complex.exp_ofReal_mul_I_re, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hnn,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 3 / 2 * x) (3 / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
      have hd3 : HasDerivAt (fun x : ℝ ↦ 1 / 4 * Real.sin (2 * x))
          (1 / 4 * (Real.cos (2 * t) * 2)) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * t)).comp t hlin).const_mul (1 / 4 : ℝ)
      convert (hd1.add ((Real.hasDerivAt_sin t).const_mul 2)).add hd3 using 1
      rw [Real.cos_two_mul]; ring
    have hcont_int : Continuous (fun t : ℝ ↦
        ‖(1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I)‖ ^ (2 : ℝ)) :=
      ((hcont.comp (by fun_prop)).norm).rpow_const fun _ ↦ Or.inr (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_int.intervalIntegrable _ _)]
    have hsin4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
    simp [F, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, hsin4]; ring
  rw [hint_eq, ← Real.sqrt_eq_rpow]; congr 1; field_simp [Real.pi_ne_zero]

private lemma wirtingerDz_base_extremal {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    wirtingerDz (poissonIntegralAB 0 0 (fun ζ : ℂ ↦ (1 + (ζ.re : ℂ)) * ζ)) (ρ : ℂ) =
      1 + (ρ : ℂ) := by
  have hcont : Continuous (fun ζ : ℂ ↦ (1 + (ζ.re : ℂ)) * ζ) :=
    (continuous_const.add (Complex.continuous_ofReal.comp Complex.continuous_re)).mul continuous_id
  have hρ_norm : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.1.le]; exact hρ.2
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
  rw [wirtingerDz_poissonIntegralAB 0 0
    (MemCircleLp.continuousOn_sphere hcont.continuousOn 1) hρ_norm]
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) * Complex.I)
  let x : ℝ → ℂ := fun t ↦ (ρ : ℂ) * u t
  let H : ℝ → ℂ := fun t ↦
    Complex.I * ((1 + (ρ : ℂ)) ^ 2 / (2 * (ρ : ℂ))) * (1 - x t)⁻¹ -
      Complex.I * (1 + (ρ : ℂ)) * Complex.log (1 - x t) -
      Complex.I / 2 * Complex.exp ((t : ℂ) * Complex.I)
  have hx_lt : ∀ t : ℝ, ‖x t‖ < 1 := fun t ↦ by
    dsimp only [x, u]; rw [norm_mul, norm_exp_neg_mul_I, mul_one]; exact hρ_norm
  have h1x_ne : ∀ t : ℝ, 1 - x t ≠ 0 := fun t ↦ one_sub_ne_zero (hx_lt t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun s ↦ H s + (1 + (ρ : ℂ)) * s)
      (u t * TauCeti.wirtingerDeriv (poissonKernelAB 0 0) (x t) 1 *
        ((1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I))) t := fun t _ ↦ by
    have hu_d : HasDerivAt u (-Complex.I * u t) t := by
      simpa [u, mul_comm] using ((hasDerivAt_id t).ofReal_comp.neg.mul_const Complex.I).cexp
    have h1x_d : HasDerivAt (fun s : ℝ ↦ 1 - x s) (Complex.I * x t) t := by
      simpa [x, mul_assoc, mul_left_comm] using (hu_d.const_mul (ρ : ℂ)).const_sub 1
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Complex.log (1 - x s))
        ((1 - x t)⁻¹ * (Complex.I * x t)) t :=
      HasDerivAt.comp t (Complex.hasDerivAt_log (one_sub_mem_slitPlane (hx_lt t))) h1x_d
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    have htot := (((h1x_d.inv (h1x_ne t)).const_mul
        (Complex.I * ((1 + (ρ : ℂ)) ^ 2 / (2 * (ρ : ℂ))))).sub
      (hlog_d.const_mul (Complex.I * (1 + (ρ : ℂ))))).sub
      (hexp_d.const_mul (Complex.I / 2)) |>.add
      (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul (1 + (ρ : ℂ)))
    convert htot using 1
    rw [wirtingerDeriv_poissonKernelAB_zero_zero (hx_lt t)]
    have hre_eq : ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ) =
        (Complex.exp ((t : ℂ) * Complex.I) + u t) / 2 := by
      rw [Complex.re_eq_add_conj, show (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = u t
        from by rw [← Complex.exp_conj]; simp [u]]
    have hexp_inv : u t * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      dsimp only [u]; rw [← Complex.exp_add]; simp
    have h1x_ne_t := h1x_ne t; rw [hre_eq]; dsimp only [x] at h1x_ne_t ⊢
    set e : ℂ := Complex.exp ((t : ℂ) * Complex.I); set ut : ℂ := u t; set R : ℂ := (ρ : ℂ)
    have h1' : 1 - ut * R ≠ 0 := by rwa [mul_comm]
    field_simp [hρ_ne, h1x_ne_t, h1']
    linear_combination (2 + e + ut + 2 * R - R ^ 2 * ut) * hexp_inv +
      (e * (1 - R * ut) ^ 2 + 2 * (1 + R) * R * ut * (1 - R * ut) + (1 + R) ^ 2 * ut) *
        Complex.I_sq
  have hint_cont : Continuous (fun t : ℝ ↦
      u t * TauCeti.wirtingerDeriv (poissonKernelAB 0 0) (x t) 1 *
        ((1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I))) := by
    rw [show (fun t : ℝ ↦ u t * TauCeti.wirtingerDeriv (poissonKernelAB 0 0) (x t) 1 *
        ((1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I))) = fun t ↦ u t * (1 / (1 - x t) ^ 2) *
          ((1 + ((Complex.exp ((t : ℂ) * Complex.I)).re : ℂ)) *
            Complex.exp ((t : ℂ) * Complex.I)) from
      funext fun t ↦ by rw [wirtingerDeriv_poissonKernelAB_zero_zero (hx_lt t)]]
    exact (((by fun_prop : Continuous u).mul (continuous_const.div
      ((continuous_const.sub (by fun_prop : Continuous x)).pow 2)
      fun t ↦ pow_ne_zero 2 (h1x_ne t))).mul (hcont.comp (by fun_prop)))
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable 0 (2 * Real.pi))
  have hH_per : H (2 * Real.pi) = H 0 := by
    have he2 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    have hu2 : u (2 * Real.pi) = 1 := by
      dsimp only [u]; rw [show -((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) by ring, Complex.exp_neg, he2, inv_one]
    have hu0 : u 0 = 1 := by simp [u]
    dsimp only [H, x]; rw [hu2, hu0, he2, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [hval, hH_per, Complex.ofReal_zero, mul_zero, add_zero, add_sub_cancel_left,
    Complex.real_smul, Complex.ofReal_inv]
  push_cast; field_simp [Real.pi_ne_zero]

/-- Counterexample showing that at $p = 2$ the boundary family
$f_\rho(e^{is}) = (1 - \rho^2)^{-2}(1 + \cos s)e^{is}$ satisfies
$(1 - \rho^2)^{1 + 1/2} |\partial_z K_{0,0}[f_\rho](\rho)| / \|f_\rho\|_{L^2(\mathbb{T})} \to 0$
as $\rho \to 1^-$, whereas $C_{0,0,2} = \sqrt{2} > 0$. -/
theorem theorem2_proof_extremal_counterexample :
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      MemCircleLp (theorem2ProofExtremal ρ) (ENNReal.ofReal 2) ∧
        0 < circleLpNorm (theorem2ProofExtremal ρ) (ENNReal.ofReal 2)) ∧
    Tendsto
      (fun ρ : ℝ ↦
        (1 - ρ ^ 2) ^ (1 + 1 / (2 : ℝ)) *
          ‖wirtingerDz (poissonIntegralAB 0 0 (theorem2ProofExtremal ρ)) (ρ : ℂ)‖ /
          circleLpNorm (theorem2ProofExtremal ρ) (ENNReal.ofReal 2))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) ∧
    derivBoundConstZ 0 0 2 = Real.sqrt 2 ∧
    0 < derivBoundConstZ 0 0 2 := by
  have hscale : ∀ ρ : ℝ, theorem2ProofExtremal ρ = fun ζ : ℂ ↦
      (((1 - ρ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((1 + (ζ.re : ℂ)) * ζ) := fun ρ ↦ by
    ext ζ; rw [theorem2ProofExtremal_def]; ring
  have hbase_mem : ∀ ρ : ℝ, MemCircleLp (theorem2ProofExtremal ρ) (ENNReal.ofReal 2) := fun ρ ↦ by
    have hcont : Continuous (theorem2ProofExtremal ρ) := by
      rw [hscale ρ]
      exact continuous_const.mul ((continuous_const.add
        (Complex.continuous_ofReal.comp Complex.continuous_re)).mul continuous_id)
    exact MemCircleLp.continuousOn_sphere hcont.continuousOn _
  have hnorm_eq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      circleLpNorm (theorem2ProofExtremal ρ) (ENNReal.ofReal 2) =
        (1 - ρ ^ 2)⁻¹ ^ 2 * Real.sqrt (3 / 2) := fun ρ _ ↦ by
    rw [hscale ρ, circleLpNorm_const_mul, circleLpNorm_base_extremal_two, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hC2 := derivBoundConstZ_zero_zero_two
  refine ⟨fun ρ hρ ↦ ⟨hbase_mem ρ, ?_⟩, ?_, hC2, by rw [hC2]; positivity⟩
  · rw [hnorm_eq ρ hρ]
    have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    positivity
  · have hlim : Tendsto (fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ (1 + 1 / (2 : ℝ)) * (1 + ρ) /
        Real.sqrt (3 / 2)) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have hcont : Continuous (fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ (1 + 1 / (2 : ℝ)) * (1 + ρ) /
          Real.sqrt (3 / 2)) :=
        (((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)).mul
          (continuous_const.add continuous_id)).div_const _
      have h0 : (1 - (1 : ℝ) ^ 2) ^ (1 + 1 / (2 : ℝ)) * (1 + 1) / Real.sqrt (3 / 2) = 0 := by
        rw [one_pow, sub_self, Real.zero_rpow (by norm_num), zero_mul, zero_div]
      simpa only [h0] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hc_pos : 0 < (1 - ρ ^ 2)⁻¹ ^ 2 := by positivity
    have hpi : poissonIntegralAB 0 0 (theorem2ProofExtremal ρ) = fun z ↦
        (((1 - ρ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
          poissonIntegralAB 0 0 (fun ζ : ℂ ↦ (1 + (ζ.re : ℂ)) * ζ) z := by
      ext z; rw [hscale ρ, poissonIntegralAB_const_mul]
    rw [hpi, wirtingerDz_const_mul, wirtingerDz_base_extremal hρ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hρ.1]), hnorm_eq ρ hρ]
    field_simp [hc_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne']

end Sharpness

/-! ### 4. Weighted Combined Wirtinger Bounds and Classical Schwarz--Pick Lemma -/

section WeightedBounds

private lemma add_norm_mul_pos {a b : ℂ} (ha : a ≠ -1) (r : ℝ) (hr : 0 ≤ r) :
    0 < ‖a + 1‖ + ‖b‖ * r := by
  have h1 : 0 < ‖a + 1‖ := norm_pos_iff.mpr fun h ↦ ha (eq_neg_of_add_eq_zero_left h)
  linarith [mul_nonneg (norm_nonneg b) hr]

private lemma weighted_wirtinger_le_two_integral {α β : ℂ} (hα : α ≠ -1) (hβ : β ≠ -1)
    {f : ℂ → ℂ} (hf : MemCircleLp f 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ / (‖α + 1‖ + ‖β‖ * ‖z‖) +
      ‖wirtingerDbar (poissonIntegralAB α β f) z‖ / (‖β + 1‖ + ‖α‖ * ‖z‖) ≤
      2 * ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ∫ t, derivKernelWeight α β z t *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
  have hz_le : ‖wirtingerDz (poissonIntegralAB α β f) z‖ / (‖α + 1‖ + ‖β‖ * ‖z‖) ≤
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ∫ t, derivKernelWeight α β z t *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
    rw [div_le_iff₀ (add_norm_mul_pos hα ‖z‖ (norm_nonneg z))]
    exact (norm_wirtingerDz_poissonIntegralAB_le_integral α β hf hz).trans_eq (by ring)
  have hbar_le : ‖wirtingerDbar (poissonIntegralAB α β f) z‖ / (‖β + 1‖ + ‖α‖ * ‖z‖) ≤
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ∫ t, derivKernelWeight α β z t *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure := by
    rw [div_le_iff₀ (add_norm_mul_pos hβ ‖z‖ (norm_nonneg z))]
    exact (norm_wirtingerDbar_poissonIntegralAB_le_integral α β hf hz).trans_eq (by ring)
  linarith

/-- Weighted combined Wirtinger derivative bound for $f \in L^1(\mathbb{T})$,
$\mathrm{Re}(\alpha + \beta) > -1$, $\alpha, \beta \ne -1$, and $|z| < 1$. -/
theorem weighted_wirtinger_poissonIntegralAB_le_one {α β : ℂ} (hα : α ≠ -1) (hβ : β ≠ -1)
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} (hf : MemCircleLp f 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ / (‖α + 1‖ + ‖β‖ * ‖z‖) +
      ‖wirtingerDbar (poissonIntegralAB α β f) z‖ / (‖β + 1‖ + ‖α‖ * ‖z‖) ≤
      2 * ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ((1 - ‖z‖ ^ 2) ^ (α + β).re / (1 - ‖z‖) ^ ((α + β).re + 2)) * circleLpNorm f 1 := by
  have hf_int : Integrable (fun t : ℝ ↦ ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)
      circleProbMeasure := (memLp_one_iff_integrable.mp (memCircleLp_iff.mp hf)).norm
  have hprod_int : Integrable (fun t : ℝ ↦ derivKernelWeight α β z t *
      ‖f (Complex.exp ((t : ℂ) * Complex.I))‖) circleProbMeasure :=
    (hf_int.const_mul ((1 - ‖z‖ ^ 2) ^ (α + β).re / (1 - ‖z‖) ^ ((α + β).re + 2))).mono'
      ((continuous_derivKernelWeight α β hz).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (derivKernelWeight_nonneg α β hz t) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (derivKernelWeight_le hre hz t) (norm_nonneg _))
  have hmono := integral_mono hprod_int (hf_int.const_mul _) fun t ↦
    mul_le_mul_of_nonneg_right (derivKernelWeight_le hre hz t) (norm_nonneg _)
  rw [integral_const_mul] at hmono
  have hL1 : ∫ t, ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ∂circleProbMeasure =
      circleLpNorm f 1 := by
    have h := circleLpNorm_eq_integral_rpow (f := f) (p := 1) one_ne_zero (by simp)
      (memCircleLp_iff.mp hf).aestronglyMeasurable
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
    rw [h, integral_circleProbMeasure, smul_eq_mul]
  rw [hL1] at hmono
  exact ((weighted_wirtinger_le_two_integral hα hβ hf hz).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity))).trans_eq (by ring)

/-- Weighted combined Wirtinger derivative bound for $f \in L^p(\mathbb{T})$, $1 < p < \infty$,
$\mathrm{Re}(\alpha + \beta) > -1$, $\alpha, \beta \ne -1$, and $|z| < 1$. -/
theorem weighted_wirtinger_poissonIntegralAB_le_of_one_lt {α β : ℂ} (hα : α ≠ -1) (hβ : β ≠ -1)
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : MemCircleLp f (ENNReal.ofReal p)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ / (‖α + 1‖ + ‖β‖ * ‖z‖) +
      ‖wirtingerDbar (poissonIntegralAB α β f) z‖ / (‖β + 1‖ + ‖α‖ * ‖z‖) ≤
      (2 * ‖poissonNormConst α β‖ * circleLpNorm f (ENNReal.ofReal p) /
        (1 - ‖z‖ ^ 2) ^ (1 + 1 / p)) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * derivHyperFactor α β q ‖z‖ := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.holderConjugate_iff.mp hpq).1.le)
  exact ((weighted_wirtinger_le_two_integral hα hβ hf1 hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_holder hre hpq hf hz)
      (by positivity))).trans_eq (by ring)

/-- Weighted combined Wirtinger derivative bound for $f \in L^\infty(\mathbb{T})$,
$\mathrm{Re}(\alpha + \beta) > -1$, $\alpha, \beta \ne -1$, and $|z| < 1$. -/
theorem weighted_wirtinger_poissonIntegralAB_le_top {α β : ℂ} (hα : α ≠ -1) (hβ : β ≠ -1)
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB α β f) z‖ / (‖α + 1‖ + ‖β‖ * ‖z‖) +
      ‖wirtingerDbar (poissonIntegralAB α β f) z‖ / (‖β + 1‖ + ‖α‖ * ‖z‖) ≤
      (2 * ‖poissonNormConst α β‖ * circleLpNorm f ∞ / (1 - ‖z‖ ^ 2)) *
        Real.exp (Real.pi / 2 * |(α - β).im|) * derivHyperFactor α β 1 ‖z‖ :=
  ((weighted_wirtinger_le_two_integral hα hβ (hf.mono_exponent le_top) hz).trans
    (mul_le_mul_of_nonneg_left (integral_derivKernelWeight_mul_norm_le_top hre hf hz)
      (by positivity))).trans_eq (by ring)

/-- Classical Schwarz--Pick lemma for bounded harmonic Poisson integrals on $\mathbb{D}$:
$|\partial_z w(z)| + |\partial_{\bar{z}} w(z)| \le
\frac{2}{1 - |z|^2} \|f\|_{L^\infty(\mathbb{T})}$. -/
theorem schwarz_pick_harmonic_of_poissonIntegral {f : ℂ → ℂ} (hf : MemCircleLp f ∞)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖wirtingerDz (poissonIntegralAB 0 0 f) z‖ + ‖wirtingerDbar (poissonIntegralAB 0 0 f) z‖ ≤
      (2 / (1 - ‖z‖ ^ 2)) * circleLpNorm f ∞ := by
  have h := weighted_wirtinger_poissonIntegralAB_le_top (α := 0) (β := 0)
    (by norm_num) (by norm_num) (by simp) hf hz
  have hF1 : derivHyperFactor 0 0 1 ‖z‖ = 1 := by
    rw [derivHyperFactor_def, div_one, Real.rpow_one]
    simp only [add_zero, Complex.zero_re, zero_add, mul_one]
    rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, ordinaryHypergeometric_eq_tsum]
    refine (tsum_eq_single 0 fun n hn ↦ ?_).trans (by simp)
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      have hpoch : ∀ k : ℕ, (ascPochhammer ℝ (k + 1)).eval 0 = 0 := fun k ↦ by
        induction k with
        | zero => rw [ascPochhammer_succ_eval]; simp
        | succ k ih => rw [ascPochhammer_succ_eval, ih, zero_mul]
      rw [hpoch m]; simp
  rw [poissonNormConst_zero_zero, hF1] at h
  simp only [zero_add, norm_one, norm_zero, zero_mul, add_zero, div_one, mul_one,
    sub_zero, Complex.zero_im, abs_zero, mul_zero, Real.exp_zero] at h
  exact h.trans_eq (by ring)

end WeightedBounds

end Papers.arxiv_2603_11449
