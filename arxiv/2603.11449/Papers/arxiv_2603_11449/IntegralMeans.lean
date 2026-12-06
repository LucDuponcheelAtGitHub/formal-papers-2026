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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2603_11449.KernelBounds
public import Papers.arxiv_2603_11449.Operators
public import Papers.arxiv_2603_11449.PoissonKernelCalculus

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2603_11449.Preliminaries

/-!
# Integral Mean Estimates for $(\alpha,\beta)$-Harmonic Functions and Their Derivatives

Sharp $L^p$ circular integral mean estimates ($1 \le p < \infty$) for $(\alpha,\beta)$-harmonic
Poisson-type integrals $K_{\alpha,\beta}[f]$, real-kernel $\alpha$-harmonic specializations,
Hardy-space membership $K_{\alpha,\beta}[f] \in h_{\alpha,\beta}^p(\mathbb{D})$, and higher-order
iterated Wirtinger derivatives $\partial_z^k \partial_{\bar{z}}^l K_{\alpha,\beta}[f]$, proved
under standard Lean axioms.

## Main declarations

- **Uniform constant**: `integralMeanBoundConst`, `integralMeanBoundConst_def`,
  `integralMeanBoundConst_pos`.
- **Integral means for $K_{\alpha,\beta}[f]$**: `diskIntegralMean_poissonIntegralAB_le`,
  `diskIntegralMean_poissonIntegralAB_le_uniform`, `diskIntegralMean_poissonIntegralAB_sharp`,
  `diskIntegralMean_poissonIntegralAB_sharp_zero`, `memAlphaBetaHardySpace_poissonIntegralAB`.
- **Real-kernel $\alpha$-harmonic case**: `realKernelNormConst`, `realKernelNormConst_def`,
  `realKernelNormConst_pos`, `poissonNormConst_realKernel_eq`,
  `diskIntegralMean_realKernelAlphaHarmonic_le`, `diskIntegralMean_realKernelAlphaHarmonic_sharp`.
- **Higher-order Wirtinger derivatives**: `diskIntegralMean_iterWirtinger_poissonIntegralAB_le`,
  `diskIntegralMean_iterWirtinger_poissonIntegralAB_le_uniform`.
- **Source discrepancy counterexamples**: `theorem1_moreover_counterexample` (missing factor
  $|c_{\alpha,\beta}|$ in the uniform bound; witness $\alpha = 1/2$, $\beta = -1/2$, $f \equiv 1$,
  $p = 1$, $r = 0$) and `theorem1_sharpness_formula_counterexample` ($K_{\alpha,\beta}[1](z)$ vs.
  $c_{\alpha,\beta}\,{}_2F_1(-\mathrm{Re}(\alpha+\beta)/2,-\mathrm{Re}(\alpha+\beta)/2;1;|z|^2)$
  when $\mathrm{Im}(\alpha)=\mathrm{Im}(\beta)$ but $\alpha \ne \beta$; witness $\alpha = 1$,
  $\beta = 0$, $z = 1/2$).

## Source correspondence

Corresponds to `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`), Section 3:
- Theorem 1 (`\label{Integral mean thm}`, `\eqref{integral_mean_bound}`):
  `integralMeanBoundConst`, `diskIntegralMean_poissonIntegralAB_le`,
  `diskIntegralMean_poissonIntegralAB_le_uniform`, `diskIntegralMean_poissonIntegralAB_sharp`,
  `diskIntegralMean_poissonIntegralAB_sharp_zero`, `memAlphaBetaHardySpace_poissonIntegralAB`.
- Corollary 1 (Long): `realKernelNormConst`, `diskIntegralMean_realKernelAlphaHarmonic_le`,
  `diskIntegralMean_realKernelAlphaHarmonic_sharp`.
- Theorem 3 and Remark 1: `diskIntegralMean_iterWirtinger_poissonIntegralAB_le`,
  `diskIntegralMean_iterWirtinger_poissonIntegralAB_le_uniform`.

## Formalization Notes

Two discrepancies occur in Theorem 1 of `arXiv:2603.11449`:
1. In the uniform "Moreover" bound, the factor $|c_{\alpha,\beta}|$ is omitted before
   $B(\alpha,\beta)$; for $\alpha = 1/2$, $\beta = -1/2$, $f \equiv 1$, $p = 1$, $r = 0$, the
   omitted-factor bound gives $1 < \pi/2 = M_1(0, K_{\alpha,\beta}[f])$
   (`theorem1_moreover_counterexample`). The repaired uniform bound
   `diskIntegralMean_poissonIntegralAB_le_uniform` restores $|c_{\alpha,\beta}|$.
2. In the sharpness argument, the identity
   $w_0(z) = c_{\alpha,\beta}\,{}_2F_1(-\mathrm{Re}(\alpha+\beta)/2,
   -\mathrm{Re}(\alpha+\beta)/2; 1; r^2)$ for $f \equiv 1$ requires $\alpha = \beta$ (real), not
   merely $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$; at $\alpha = 1$, $\beta = 0$, $z = 1/2$,
   $K_{1,0}[1](1/2) = 1 \ne {}_2F_1(-1/2, -1/2; 1; 1/4)$
   (`theorem1_sharpness_formula_counterexample`). Sharpness holds for all $r \in [0, 1)$ when
   $\alpha = \beta \in (-1/2, \infty)$ (`diskIntegralMean_poissonIntegralAB_sharp`), and at
   $r = 0$ whenever $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$
   (`diskIntegralMean_poissonIntegralAB_sharp_zero`).
-/

public section

namespace Papers.arxiv_2603_11449

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Core Hölder–Fubini Integral Mean Engine -/

section IntegralMeanEngine

private lemma norm_mul_exp_ofReal_mul_I {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    ‖(r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma mul_exp_neg_eq_sub (r θ t : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I) := by
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma norm_one_sub_mul_exp_neg (r u : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (((-u : ℝ) : ℂ) * Complex.I)‖ =
      ‖1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ := by
  have hconj : star (1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) =
      1 - (r : ℂ) * Complex.exp (((-u : ℝ) : ℂ) * Complex.I) := by
    rw [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_comm]
  rw [← hconj, norm_star]

private lemma one_sub_le_norm_one_sub_mul_exp {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    1 - r ≤ ‖1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp ((u : ℂ) * Complex.I))
  rwa [norm_one, norm_mul_exp_ofReal_mul_I hr u] at h

private lemma continuous_poissonWeight (s : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun u : ℝ ↦
      (1 - r ^ 2) ^ (s + 1) / ‖1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ ^ (s + 2)) := by
  have hden : ∀ u : ℝ, 0 < ‖1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ := fun u ↦
    lt_of_lt_of_le (sub_pos.mpr hr.2) (one_sub_le_norm_one_sub_mul_exp hr.1 u)
  exact Continuous.div continuous_const
    (Continuous.rpow (by fun_prop) continuous_const fun u ↦ Or.inl (hden u).ne')
    fun u ↦ (Real.rpow_pos_of_pos (hden u) _).ne'

private lemma ordinaryHypergeometric_neg_half_pos {s r : ℝ} (hs : -1 < s)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < ordinaryHypergeometric (-s / 2) (-s / 2) 1 (r ^ 2) := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr2_abs : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  rw [ordinaryHypergeometric_euler_transform_real (-s / 2) (-s / 2) (fun _ ↦ by positivity) hr2_abs]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr2_lt) _)
    (ordinaryHypergeometric_pos_of_nonneg (by linarith) (by linarith) zero_lt_one
      (sq_nonneg r) hr2_lt)

/-- Core Hölder–Fubini integral mean engine shared by the $L^p$ estimates for $K_{\alpha,\beta}[f]$
and its higher-order iterated Wirtinger derivatives. -/
private lemma diskIntegralMean_le_of_poisson_weight_bound {s p r A : ℝ} (hs : -1 < s)
    (hp : 1 ≤ p) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hA : 0 ≤ A) {f g : ℂ → ℂ}
    (hf : MemCircleLp f (ENNReal.ofReal p))
    (hg : AEStronglyMeasurable
      (fun θ : ℝ ↦ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure)
    (hbound : ∀ θ : ℝ,
      ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        A * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
          ((1 - r ^ 2) ^ (s + 1) /
            ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ (s + 2)) *
            ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)) :
    diskIntegralMean (ENNReal.ofReal p) r g ≤
      A * ordinaryHypergeometric (-s / 2) (-s / 2) 1 (r ^ 2) *
        circleLpNorm f (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  let μ : Measure ℝ := circleProbMeasure
  let K : ℝ → ℝ := fun u ↦
    (1 - r ^ 2) ^ (s + 1) / ‖1 - (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ ^ (s + 2)
  let I : ℝ := ordinaryHypergeometric (-s / 2) (-s / 2) 1 (r ^ 2)
  let φ : ℝ → ℝ := fun t ↦ ‖f (Complex.exp ((t : ℂ) * Complex.I))‖
  let G : ℝ → ℝ := fun θ ↦ ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
  let C_K : ℝ := (1 - r ^ 2) ^ (s + 1) / (1 - r) ^ (s + 2)
  have hI_pos : 0 < I := ordinaryHypergeometric_neg_half_pos hs hr
  have hK_pos : ∀ u : ℝ, 0 < K u := fun u ↦
    div_pos (Real.rpow_pos_of_pos h1r2_pos _)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le h1r_pos (one_sub_le_norm_one_sub_mul_exp hr.1 u)) _)
  have hK_le : ∀ u : ℝ, K u ≤ C_K := fun u ↦
    div_le_div_of_nonneg_left (Real.rpow_pos_of_pos h1r2_pos _).le
      (Real.rpow_pos_of_pos h1r_pos _)
      (Real.rpow_le_rpow h1r_pos.le (one_sub_le_norm_one_sub_mul_exp hr.1 u) (by linarith))
  have hK_cont : Continuous K := continuous_poissonWeight s hr
  have hK_int_t : ∀ θ : ℝ, ∫ t, K (θ - t) ∂μ = I := fun θ ↦ by
    have h := integral_poisson_weight_rpow_two_pi (s + 2) r θ hr_abs
    rw [show s + 2 - 1 = s + 1 by ring, show 1 - (s + 2) / 2 = -s / 2 by ring, one_div] at h
    rw [integral_circleProbMeasure, smul_eq_mul]; exact h
  have hK_int_θ : ∀ t : ℝ, ∫ θ, K (θ - t) ∂μ = I := fun t ↦ by
    have heq : (fun θ : ℝ ↦ K (θ - t)) = fun θ : ℝ ↦ K (t - θ) :=
      funext fun θ ↦ by simp only [K, ← norm_one_sub_mul_exp_neg r (t - θ), neg_sub]
    rw [heq, hK_int_t t]
  have hφ_mem : MemLp φ (ENNReal.ofReal p) μ := ((memCircleLp_iff).mp hf).norm
  have hφ_p_int : Integrable (fun t : ℝ ↦ φ t ^ p) μ := by
    simpa [φ, ENNReal.toReal_ofReal hp_pos.le] using
      hφ_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hholder : ∀ θ : ℝ, (∫ t, K (θ - t) * φ t ∂μ) ^ p ≤
      I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ := fun θ ↦ by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul, le_rfl]
    · set q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
      have hq_pos : 0 < q := hpq.symm.pos
      have hKpow : ∀ c : ℝ, Continuous (fun t : ℝ ↦ K (θ - t) ^ c) := fun c ↦
        Continuous.rpow (hK_cont.comp (continuous_const.sub continuous_id)) continuous_const
          fun _ ↦ Or.inl (hK_pos _).ne'
      have hu_mem : MemLp (fun t : ℝ ↦ K (θ - t) ^ (1 / p) * φ t) (ENNReal.ofReal p) μ :=
        (hφ_mem.const_mul (C_K ^ (1 / p))).mono'
          ((hKpow (1 / p)).aestronglyMeasurable.mul hφ_mem.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hK_pos _) _).le
              (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hK_pos _).le (hK_le _) (by positivity)) (norm_nonneg _))
      have hv_mem : MemLp (fun t : ℝ ↦ K (θ - t) ^ (1 / q)) (ENNReal.ofReal q) μ :=
        MemLp.of_bound (hKpow (1 / q)).aestronglyMeasurable (C_K ^ (1 / q))
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hK_pos _) _).le]
            exact Real.rpow_le_rpow (hK_pos _).le (hK_le _) (by positivity))
      have hH := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun _ ↦
          mul_nonneg (Real.rpow_pos_of_pos (hK_pos _) _).le (norm_nonneg _))
        (Eventually.of_forall fun _ ↦ (Real.rpow_pos_of_pos (hK_pos _) _).le) hu_mem hv_mem
      rw [show (fun t : ℝ ↦ K (θ - t) ^ (1 / p) * φ t * K (θ - t) ^ (1 / q)) =
          fun t ↦ K (θ - t) * φ t from funext fun t ↦ by
            rw [show K (θ - t) ^ (1 / p) * φ t * K (θ - t) ^ (1 / q) =
                (K (θ - t) ^ (1 / p) * K (θ - t) ^ (1 / q)) * φ t by ring,
              ← Real.rpow_add (hK_pos _), one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one],
        show (fun t : ℝ ↦ (K (θ - t) ^ (1 / p) * φ t) ^ p) =
          fun t ↦ K (θ - t) * φ t ^ p from funext fun t ↦ by
            rw [Real.mul_rpow (Real.rpow_pos_of_pos (hK_pos _) _).le (norm_nonneg _),
              ← Real.rpow_mul (hK_pos _).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one],
        show (fun t : ℝ ↦ (K (θ - t) ^ (1 / q)) ^ q) = fun t ↦ K (θ - t) from funext fun t ↦ by
            rw [← Real.rpow_mul (hK_pos _).le, one_div_mul_cancel hq_pos.ne', Real.rpow_one],
        hK_int_t θ] at hH
      have hIntp_nn : 0 ≤ ∫ t, K (θ - t) * φ t ^ p ∂μ :=
        integral_nonneg fun _ ↦ mul_nonneg (hK_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
      have hexp : 1 / q * p = p - 1 := by
        rw [one_div, show q⁻¹ = 1 - p⁻¹ by linarith [hpq.inv_add_inv_eq_one], sub_mul, one_mul,
          inv_mul_cancel₀ hp_pos.ne']
      calc (∫ t, K (θ - t) * φ t ∂μ) ^ p
          ≤ ((∫ t, K (θ - t) * φ t ^ p ∂μ) ^ (1 / p) * I ^ (1 / q)) ^ p :=
            Real.rpow_le_rpow
              (integral_nonneg fun _ ↦ mul_nonneg (hK_pos _).le (norm_nonneg _)) hH hp_pos.le
        _ = ((∫ t, K (θ - t) * φ t ^ p ∂μ) ^ (1 / p)) ^ p * (I ^ (1 / q)) ^ p :=
            Real.mul_rpow (Real.rpow_nonneg hIntp_nn _) (Real.rpow_nonneg hI_pos.le _)
        _ = I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ := by
            rw [← Real.rpow_mul hIntp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
              ← Real.rpow_mul hI_pos.le, hexp, mul_comm]
  have hG_pow : ∀ θ : ℝ, G θ ^ p ≤ A ^ p * I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ := fun θ ↦ by
    have hpt : G θ ≤ A * ∫ t, K (θ - t) * φ t ∂μ := by
      simpa only [G, K, φ, μ, integral_circleProbMeasure, smul_eq_mul] using hbound θ
    calc G θ ^ p
        ≤ (A * ∫ t, K (θ - t) * φ t ∂μ) ^ p := Real.rpow_le_rpow (norm_nonneg _) hpt hp_pos.le
      _ = A ^ p * (∫ t, K (θ - t) * φ t ∂μ) ^ p :=
          Real.mul_rpow hA (integral_nonneg fun _ ↦ mul_nonneg (hK_pos _).le (norm_nonneg _))
      _ ≤ A ^ p * (I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ) :=
          mul_le_mul_of_nonneg_left (hholder θ) (Real.rpow_nonneg hA _)
      _ = A ^ p * I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ := by ring
  let F : ℝ × ℝ → ℝ := fun q ↦ K (q.1 - q.2) * φ q.2 ^ p
  have hφ_prod : Integrable (fun q : ℝ × ℝ ↦ φ q.2 ^ p) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hφ_p_int
  have hF_int : Integrable F (μ.prod μ) :=
    (hφ_prod.const_mul C_K).mono'
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hφ_prod.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        have hnn : 0 ≤ φ q.2 ^ p := Real.rpow_nonneg (norm_nonneg _) _
        rw [Real.norm_of_nonneg (mul_nonneg (hK_pos _).le hnn)]
        exact mul_le_mul_of_nonneg_right (hK_le _) hnn)
  have hfubini : (∫ θ, (∫ t, K (θ - t) * φ t ^ p ∂μ) ∂μ) = I * ∫ t, φ t ^ p ∂μ := by
    rw [MeasureTheory.integral_integral_swap hF_int]
    simp_rw [integral_mul_const, hK_int_θ, integral_const_mul]
  have hRHS_int : Integrable (fun θ : ℝ ↦ A ^ p * I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ) μ :=
    hF_int.integral_prod_left.const_mul (A ^ p * I ^ (p - 1))
  have hGp_int : Integrable (fun θ : ℝ ↦ G θ ^ p) μ :=
    hRHS_int.mono' (hg.norm.aemeasurable.pow_const p |>.aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hG_pow θ)
  have hInt_Gp : (∫ θ, G θ ^ p ∂μ) ≤ (A * I) ^ p * ∫ t, φ t ^ p ∂μ := by
    have hI_pow : I ^ (p - 1) * I = I ^ p := by rw [← Real.rpow_add_one hI_pos.ne', sub_add_cancel]
    calc ∫ θ, G θ ^ p ∂μ
        ≤ ∫ θ, A ^ p * I ^ (p - 1) * ∫ t, K (θ - t) * φ t ^ p ∂μ ∂μ :=
          integral_mono hGp_int hRHS_int hG_pow
      _ = (A * I) ^ p * ∫ t, φ t ^ p ∂μ := by
          rw [integral_const_mul, hfubini, Real.mul_rpow hA hI_pos.le, ← hI_pow]; ring
  have hgoal : (∫ θ, G θ ^ p ∂μ) ^ (1 / p) ≤ A * I * (∫ t, φ t ^ p ∂μ) ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hInt_Gp
      (by positivity : 0 ≤ 1 / p)
    rwa [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hA hI_pos.le) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (mul_nonneg hA hI_pos.le), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at h1
  simpa only [G, φ, μ, integral_circleProbMeasure, smul_eq_mul,
    diskIntegralMean_eq_integral_rpow hp_ne ENNReal.ofReal_ne_top r hg,
    circleLpNorm_ofReal_eq_integral_rpow hp_pos ((memCircleLp_iff).mp hf).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le] using hgoal

private lemma memCircleLp_one_of_ofReal {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemCircleLp f (ENNReal.ofReal p)) : MemCircleLp f 1 :=
  hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp)

private lemma intervalIntegral_kernel_mul_le_poissonWeight {s r A : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf1 : MemCircleLp f 1) (θ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H)
    (hH_le : ∀ t : ℝ, H t ≤ A * ((1 - r ^ 2) ^ (s + 1) /
      ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ (s + 2))) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, H t * ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ ≤
      A * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ((1 - r ^ 2) ^ (s + 1) /
          ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ (s + 2)) *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖) := by
  have hφ_int : IntervalIntegrable (fun t : ℝ ↦ ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)
      volume 0 (2 * Real.pi) :=
    (integrable_circleProbMeasure_iff.mp
      (memLp_one_iff_integrable.mp ((memCircleLp_iff).mp hf1))).norm
  have hcont_wK : Continuous (fun t : ℝ ↦ (1 - r ^ 2) ^ (s + 1) /
      ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ (s + 2)) :=
    (continuous_poissonWeight s hr).comp (continuous_const.sub continuous_id)
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hφ_int.continuousOn_mul hH_cont.continuousOn)
    ((hφ_int.continuousOn_mul hcont_wK.continuousOn).const_mul A) fun t _ ↦
      (mul_le_mul_of_nonneg_right (hH_le t) (norm_nonneg _)).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by ring)

end IntegralMeanEngine

/-! ### 2. Uniform Bound Constant $B(\alpha,\beta)$ -/

section UniformBoundConst

/-- The uniform hypergeometric limit constant
$B(\alpha,\beta) = \Gamma(\mathrm{Re}(\alpha+\beta)+1) /
\Gamma(\mathrm{Re}(\alpha+\beta)/2 + 1)^2$. -/
noncomputable def integralMeanBoundConst (α β : ℂ) : ℝ :=
  Real.Gamma ((α + β).re + 1) / (Real.Gamma ((α + β).re / 2 + 1)) ^ 2

/-- Defining formula for `integralMeanBoundConst`. -/
lemma integralMeanBoundConst_def (α β : ℂ) :
    integralMeanBoundConst α β =
      Real.Gamma ((α + β).re + 1) / (Real.Gamma ((α + β).re / 2 + 1)) ^ 2 := by
  rfl

/-- Positivity of $B(\alpha,\beta)$ whenever $\mathrm{Re}(\alpha+\beta) > -1$. -/
lemma integralMeanBoundConst_pos {α β : ℂ} (hre : -1 < (α + β).re) :
    0 < integralMeanBoundConst α β := by
  rw [integralMeanBoundConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)

private lemma ordinaryHypergeometric_le_integralMeanBoundConst {α β : ℂ}
    (hre : -1 < (α + β).re) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ordinaryHypergeometric (-((α + β).re / 2)) (-((α + β).re / 2)) 1 (r ^ 2) ≤
      integralMeanBoundConst α β := by
  have hlim := ordinaryHypergeometric_le_limit_one_Ico
    (a := -((α + β).re / 2)) (b := -((α + β).re / 2)) (c := 1) (r := r ^ 2)
    zero_lt_one (by linarith) (by linarith) (mul_self_nonneg _) (by linarith)
    ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  refine hlim.trans_eq ?_
  rw [integralMeanBoundConst_def, Real.Gamma_one, one_mul,
    show 1 - -((α + β).re / 2) - -((α + β).re / 2) = (α + β).re + 1 by ring,
    show 1 - -((α + β).re / 2) = (α + β).re / 2 + 1 by ring, sq]

end UniformBoundConst

/-! ### 3. Sharp $L^p$ Integral Mean Estimate for $K_{\alpha,\beta}[f]$ -/

section MainIntegralMeanTheorem

private lemma ne_neg_nat_succ_of_re_gt {z : ℂ} (hz : -1 < z.re) :
    ∀ n : ℕ, z ≠ -(n + 1 : ℂ) := fun n h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Sharp $L^p$ circular integral mean estimate for the $(\alpha,\beta)$-harmonic Poisson-type
integral $K_{\alpha,\beta}[f]$ when $\mathrm{Re}(\alpha+\beta) > -1$, $1 \le p < \infty$, and
$r \in [0, 1)$. -/
theorem diskIntegralMean_poissonIntegralAB_le {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p) (hf : MemCircleLp f (ENNReal.ofReal p))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r (poissonIntegralAB α β f) ≤
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ordinaryHypergeometric (-((α + β).re / 2)) (-((α + β).re / 2)) 1 (r ^ 2) *
        circleLpNorm f (ENNReal.ofReal p) := by
  have hf1 : MemCircleLp f 1 := memCircleLp_one_of_ofReal hp hf
  have hcont_w : Continuous (fun θ : ℝ ↦
      poissonIntegralAB α β f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    (contDiffOn_poissonIntegralAB α β hf1).continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul_exp_ofReal_mul_I hr.1 θ]; exact hr.2
  have hres := diskIntegralMean_le_of_poisson_weight_bound (s := (α + β).re) (p := p) (r := r)
    (A := ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|))
    hre hp hr (by positivity) hf hcont_w.aestronglyMeasurable fun θ ↦ ?_
  · simpa only [neg_div] using hres
  · have hzn : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ < 1 := fun t ↦ by
      rw [norm_mul_exp_ofReal_mul_I hr.1]; exact hr.2
    have hcont_K : Continuous (fun t : ℝ ↦
        ‖poissonKernelAB α β ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (-(t : ℂ) * Complex.I))‖) := by
      simp_rw [mul_exp_neg_eq_sub]
      exact Continuous.norm <| (contDiffOn_poissonKernelAB α β).continuousOn.comp_continuous
        (by fun_prop) fun t ↦ mem_ball_zero_iff.mpr (hzn t)
    refine (norm_poissonIntegralAB_le α β f _).trans
      (intervalIntegral_kernel_mul_le_poissonWeight hr hf1 θ hcont_K fun t ↦ ?_)
    rw [mul_exp_neg_eq_sub]
    have hK_le := norm_poissonKernelAB_le α β (hzn t)
    rw [norm_mul_exp_ofReal_mul_I hr.1] at hK_le
    exact hK_le.trans_eq (by ring)

/-- Uniform (radius-independent) $L^p$ integral mean bound for $K_{\alpha,\beta}[f]$ with constant
$|c_{\alpha,\beta}| \exp(\frac{\pi}{2}|\mathrm{Im}(\alpha-\beta)|) B(\alpha,\beta)$. -/
theorem diskIntegralMean_poissonIntegralAB_le_uniform {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p) (hf : MemCircleLp f (ENNReal.ofReal p))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r (poissonIntegralAB α β f) ≤
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        integralMeanBoundConst α β * circleLpNorm f (ENNReal.ofReal p) :=
  (diskIntegralMean_poissonIntegralAB_le hre hp hf hr).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ordinaryHypergeometric_le_integralMeanBoundConst hre hr)
        (by positivity)) (circleLpNorm_nonneg _ _)

/-- Sharpness of the $L^p$ circular integral mean estimate for all $r \in [0, 1)$ when
$\alpha = \beta \in (-1/2, \infty)$ and $f \equiv 1$. -/
theorem diskIntegralMean_poissonIntegralAB_sharp {α : ℝ} (hα : -1 / 2 < α)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r (poissonIntegralAB (α : ℂ) (α : ℂ) (fun _ ↦ 1)) =
      ‖poissonNormConst (α : ℂ) (α : ℂ)‖ *
        Real.exp (Real.pi / 2 * |(((α : ℂ) - (α : ℂ)).im)|) *
        ordinaryHypergeometric (-(((α : ℂ) + (α : ℂ)).re / 2))
          (-(((α : ℂ) + (α : ℂ)).re / 2)) 1 (r ^ 2) *
        circleLpNorm (fun _ ↦ 1) (ENNReal.ofReal p) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hr2_abs : |r ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2]
  set c : ℂ := poissonNormConst (α : ℂ) (α : ℂ) *
    ordinaryHypergeometric (-(α : ℂ)) (-(α : ℂ)) 1 ((r ^ 2 : ℝ) : ℂ)
  have hfun : (fun θ : ℝ ↦
      poissonIntegralAB (α : ℂ) (α : ℂ) (fun _ ↦ 1) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      fun _ : ℝ ↦ c := funext fun θ ↦ by
    have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul_exp_ofReal_mul_I hr.1]; exact hr.2
    rw [poissonIntegralAB_const_one (α : ℂ) (α : ℂ) hz, norm_mul_exp_ofReal_mul_I hr.1]
  have hF_pos : 0 < ordinaryHypergeometric (-α) (-α) 1 (r ^ 2) := by
    simpa only [show -(2 * α) / 2 = -α by ring] using
      ordinaryHypergeometric_neg_half_pos (s := 2 * α) (by linarith) hr
  have hc_norm : ‖c‖ = ‖poissonNormConst (α : ℂ) (α : ℂ)‖ *
      ordinaryHypergeometric (-α) (-α) 1 (r ^ 2) := by
    dsimp only [c]
    rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_one,
      ← ordinaryHypergeometric_ofReal_eq (-α) (-α) 1 (r ^ 2) hr2_abs,
      Complex.norm_real, Real.norm_of_nonneg hF_pos.le]
  rw [diskIntegralMean_def, hfun, ← circleLpNorm_def (fun _ : ℂ ↦ c), circleLpNorm_const c hp_ne,
    hc_norm, circleLpNorm_const (1 : ℂ) hp_ne, norm_one, sub_self, Complex.zero_im, abs_zero,
    mul_zero, Real.exp_zero, mul_one, mul_one,
    show -(((α : ℂ) + (α : ℂ)).re / 2) = -α by simp only [Complex.add_re, Complex.ofReal_re]; ring]

/-- Sharpness of the $L^p$ circular integral mean estimate at $r = 0$ for any $\alpha, \beta \in
\mathbb{C}$ with $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$ and $f \equiv 1$. -/
theorem diskIntegralMean_poissonIntegralAB_sharp_zero {α β : ℂ} (him : α.im = β.im)
    {p : ℝ} (hp : 1 ≤ p) :
    diskIntegralMean (ENNReal.ofReal p) 0 (poissonIntegralAB α β (fun _ ↦ 1)) =
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ordinaryHypergeometric (-((α + β).re / 2)) (-((α + β).re / 2)) 1 ((0 : ℝ) ^ 2) *
        circleLpNorm (fun _ ↦ 1) (ENNReal.ofReal p) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hval : poissonIntegralAB α β (fun _ ↦ 1) 0 = poissonNormConst α β := by
    rw [poissonIntegralAB_const_one α β (by simp), norm_zero, zero_pow two_ne_zero,
      Complex.ofReal_zero, ordinaryHypergeometric_zero, mul_one]
  rw [diskIntegralMean_eq_circleLpNorm,
    show (fun ζ : ℂ ↦ poissonIntegralAB α β (fun _ ↦ 1) (((0 : ℝ) : ℂ) * ζ)) =
      fun _ ↦ poissonNormConst α β from funext fun _ ↦ by simp [hval],
    circleLpNorm_const _ hp_ne, circleLpNorm_const (1 : ℂ) hp_ne, norm_one, zero_pow two_ne_zero,
    ordinaryHypergeometric_zero, show (α - β).im = 0 by simp [him], abs_zero, mul_zero,
    Real.exp_zero]
  ring

/-- For $\mathrm{Re}(\alpha+\beta) > -1$, $1 \le p < \infty$, and $f \in L^p(\mathbb{T})$, the
Poisson-type integral $K_{\alpha,\beta}[f]$ belongs to the $(\alpha,\beta)$-harmonic Hardy space
$h_{\alpha,\beta}^p(\mathbb{D})$. -/
theorem memAlphaBetaHardySpace_poissonIntegralAB {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p) (hf : MemCircleLp f (ENNReal.ofReal p)) :
    MemAlphaBetaHardySpace α β (poissonIntegralAB α β f) (ENNReal.ofReal p) := by
  have hf1 : MemCircleLp f 1 := memCircleLp_one_of_ofReal hp hf
  have hcont : ContinuousOn (poissonIntegralAB α β f) (Metric.ball (0 : ℂ) 1) :=
    (contDiffOn_poissonIntegralAB α β hf1).continuousOn
  rw [memAlphaBetaHardySpace_iff]
  refine ⟨poissonIntegralAB_isAlphaBetaHarmonic α β hf1, memGenHardySpace_iff_diskIntegralMean.mpr
    ⟨(continuousOn_iff_continuous_domRestrict.mp hcont).measurable,
      ENNReal.ofReal_pos.mpr (by linarith),
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        integralMeanBoundConst α β * circleLpNorm f (ENNReal.ofReal p),
      mul_nonneg (mul_nonneg (by positivity) (integralMeanBoundConst_pos hre).le)
        (circleLpNorm_nonneg _ _),
      fun r hr ↦ ⟨?_, diskIntegralMean_poissonIntegralAB_le_uniform hre hp hf hr⟩⟩⟩
  have hcont_r : ContinuousOn (fun ζ : ℂ ↦ poissonIntegralAB α β f ((r : ℂ) * ζ))
      (Metric.sphere (0 : ℂ) 1) :=
    hcont.comp (continuousOn_const.mul continuousOn_id) fun ζ hζ ↦ by
      rw [mem_sphere_zero_iff_norm] at hζ
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, hζ, mul_one]
      exact hr.2
  exact (memCircleLp_iff).mp (MemCircleLp.continuousOn_sphere hcont_r (ENNReal.ofReal p))

/-- Counterexample showing that the factor $|c_{\alpha,\beta}|$ cannot be omitted from the uniform
$L^p$ integral mean bound: for $\alpha = 1/2$, $\beta = -1/2$, $f \equiv 1$, $p = 1$, and $r = 0$,
all Dirichlet hypotheses hold while $\exp(\frac{\pi}{2}|\mathrm{Im}(\alpha-\beta)|) B(\alpha,\beta)
\|f\|_{L^1(\mathbb{T})} = 1 < \pi/2 = M_1(0, K_{\alpha,\beta}[f])$. -/
theorem theorem1_moreover_counterexample :
    ∃ (α β : ℂ) (f : ℂ → ℂ) (p r : ℝ),
      (∀ n : ℕ, α ≠ -(n + 1 : ℂ)) ∧ (∀ n : ℕ, β ≠ -(n + 1 : ℂ)) ∧
      -1 < (α + β).re ∧ ContinuousOn f (Metric.sphere 0 1) ∧ 1 ≤ p ∧
      MemCircleLp f (ENNReal.ofReal p) ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
      SolvesAlphaBetaDirichlet α β (poissonIntegralAB α β f) f ∧
      Real.exp (Real.pi / 2 * |(α - β).im|) * integralMeanBoundConst α β *
        circleLpNorm f (ENNReal.ofReal p) <
        diskIntegralMean (ENNReal.ofReal p) r (poissonIntegralAB α β f) := by
  let α : ℂ := ((1 / 2 : ℝ) : ℂ)
  let β : ℂ := ((-1 / 2 : ℝ) : ℂ)
  have hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ) := ne_neg_nat_succ_of_re_gt (by simp [α]; norm_num)
  have hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ) := ne_neg_nat_succ_of_re_gt (by simp [β]; norm_num)
  have hαβ : α + β = 0 := by simp [α, β]; ring
  have hre : -1 < (α + β).re := by rw [hαβ]; norm_num
  have him : α.im = β.im := by simp [α, β]
  refine ⟨α, β, fun _ ↦ 1, 1, 0, hα, hβ, hre, continuousOn_const, le_rfl,
    MemCircleLp.continuousOn_sphere continuousOn_const _, ⟨le_rfl, zero_lt_one⟩,
    poissonIntegralAB_solvesAlphaBetaDirichlet hα hβ hre continuousOn_const, ?_⟩
  rw [diskIntegralMean_poissonIntegralAB_sharp_zero him le_rfl]
  have hB : integralMeanBoundConst α β = 1 := by
    rw [integralMeanBoundConst_def, hαβ]; simp [Real.Gamma_one]
  have hnorm_c : ‖poissonNormConst α β‖ = Real.pi / 2 := by
    rw [poissonNormConst_def, hαβ, zero_add, Complex.Gamma_one, div_one,
      show α + 1 = (((3 / 2 : ℝ) : ℂ)) by dsimp [α]; push_cast; ring,
      show β + 1 = (((1 / 2 : ℝ) : ℂ)) by dsimp [β]; push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.norm_real,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      mul_assoc, Real.mul_self_sqrt Real.pi_pos.le, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hB, hnorm_c, show (α - β).im = 0 by simp [him], abs_zero, mul_zero, Real.exp_zero,
    zero_pow two_ne_zero, ordinaryHypergeometric_zero,
    circleLpNorm_const (1 : ℂ) (by simp), norm_one]
  linarith [Real.pi_gt_three]

/-- Counterexample showing that for $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$ with $\alpha \ne
\beta$, $K_{\alpha,\beta}[1](z)$ does not in general equal
$c_{\alpha,\beta}\,{}_2F_1(-\mathrm{Re}(\alpha+\beta)/2, -\mathrm{Re}(\alpha+\beta)/2; 1;
|z|^2)$: for $\alpha = 1$, $\beta = 0$, and $z = 1/2$, the left-hand side equals $1$ whereas the
right-hand side is at least $17/16$. -/
theorem theorem1_sharpness_formula_counterexample :
    ∃ (α β z : ℂ),
      (∀ n : ℕ, α ≠ -(n + 1 : ℂ)) ∧ (∀ n : ℕ, β ≠ -(n + 1 : ℂ)) ∧
      -1 < (α + β).re ∧ α.im = β.im ∧ ‖z‖ < 1 ∧
      poissonIntegralAB α β (fun _ ↦ 1) z ≠
        poissonNormConst α β *
          (ordinaryHypergeometric (-((α + β).re / 2)) (-((α + β).re / 2)) 1 (‖z‖ ^ 2) : ℂ) := by
  have hz_half : ‖((1 / 2 : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hz_norm : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [hz_half]; norm_num
  refine ⟨1, 0, ((1 / 2 : ℝ) : ℂ), ne_neg_nat_succ_of_re_gt (by norm_num),
    ne_neg_nat_succ_of_re_gt (by norm_num), by norm_num, rfl, hz_norm, ?_⟩
  have hc : poissonNormConst 1 0 = 1 := by
    rw [poissonNormConst_def, zero_add, add_zero, Complex.Gamma_one, mul_one,
      div_self (Complex.Gamma_ne_zero_of_re_pos (by norm_num))]
  have hlhs : poissonIntegralAB 1 0 (fun _ ↦ 1) ((1 / 2 : ℝ) : ℂ) = 1 := by
    rw [poissonIntegralAB_const_one 1 0 hz_norm, hc, one_mul, hz_half, neg_zero]
    have hw_norm : ‖(((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
    refine (hasSum_ordinaryHypergeometric (-1 : ℂ) 0 1 hw_norm).unique ?_
    convert hasSum_single (0 : ℕ)
      (f := fun n : ℕ ↦ ordinaryHypergeometricCoefficient (-1 : ℂ) 0 1 n *
        (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) ^ n) (fun n hn ↦ by
        have hp0 : (ascPochhammer ℂ n).eval 0 = 0 :=
          (ascPochhammer_eval_eq_zero_iff n (0 : ℂ)).mpr ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
        simp [ordinaryHypergeometricCoefficient, hp0]) using 1
    simp [ordinaryHypergeometricCoefficient]
  rw [hlhs, hc, one_mul, hz_half]
  intro heq
  rw [show ((1 / 2 : ℝ) : ℂ) ^ 2 = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num,
    show -(((1 : ℂ) + 0).re / 2) = -(1 / 2 : ℝ) by norm_num] at heq
  have hsum := hasSum_ordinaryHypergeometric (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 1
    (by rw [Real.norm_of_nonneg (by norm_num)]; norm_num : ‖(1 / 4 : ℝ)‖ < 1)
  have hreal : (1 : ℝ) = ordinaryHypergeometric (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 1 (1 / 4 : ℝ) := by
    apply Complex.ofReal_inj.mp
    have hmap := (hsum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq
    simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hmap
    rw [ordinaryHypergeometric_eq_tsum] at heq
    rw [← hmap, Complex.ofReal_one, heq]
    exact tsum_congr fun n ↦ by simp [ordinaryHypergeometricCoefficient, Complex.real_smul]
  have hge := hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by
    rw [ordinaryHypergeometricCoefficient, mul_assoc ((n.factorial : ℝ)⁻¹)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_self_nonneg _)) (inv_nonneg.mpr (ascPochhammer_pos n (1 : ℝ) zero_lt_one).le))
      (pow_nonneg (by norm_num) n)
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hge
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, ascPochhammer_one,
    Polynomial.eval_one, Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, mul_one] at hge
  norm_num at hge; linarith

end MainIntegralMeanTheorem

/-! ### 4. Real-Kernel $\alpha$-Harmonic Integral Mean Estimates -/

section RealKernelAlphaHarmonic

/-- The normalization constant $c_\alpha = \Gamma(\alpha/2 + 1)^2 / \Gamma(\alpha + 1)$ for
real-kernel $\alpha$-harmonic functions. -/
noncomputable def realKernelNormConst (α : ℝ) : ℝ :=
  Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1)

/-- Defining formula for `realKernelNormConst`. -/
lemma realKernelNormConst_def (α : ℝ) :
    realKernelNormConst α = Real.Gamma (α / 2 + 1) ^ 2 / Real.Gamma (α + 1) := by
  rfl

/-- Positivity of $c_\alpha$ whenever $\alpha > -1$. -/
lemma realKernelNormConst_pos {α : ℝ} (hα : -1 < α) : 0 < realKernelNormConst α := by
  rw [realKernelNormConst_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
    (Real.Gamma_pos_of_pos (by linarith))

/-- Identification of $c_{\alpha/2, \alpha/2}$ with the real constant `realKernelNormConst α`. -/
lemma poissonNormConst_realKernel_eq (α : ℝ) :
    poissonNormConst ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) = (realKernelNormConst α : ℂ) := by
  rw [poissonNormConst_def, realKernelNormConst_def,
    show ((α / 2 : ℝ) : ℂ) + 1 = ((α / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((α / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, sq]

/-- Sharp $L^p$ circular integral mean estimate for real-kernel $\alpha$-harmonic Poisson-type
integrals ($\alpha > -1$, $1 \le p < \infty$, $r \in [0, 1)$). -/
theorem diskIntegralMean_realKernelAlphaHarmonic_le {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p) (hf : MemCircleLp f (ENNReal.ofReal p))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r
        (poissonIntegralAB ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) f) ≤
      realKernelNormConst α * ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2) *
        circleLpNorm f (ENNReal.ofReal p) := by
  have hle := diskIntegralMean_poissonIntegralAB_le
    (α := ((α / 2 : ℝ) : ℂ)) (β := ((α / 2 : ℝ) : ℂ))
    (by simp only [Complex.add_re, Complex.ofReal_re]; linarith) hp hf hr
  rwa [poissonNormConst_realKernel_eq, Complex.norm_real,
    Real.norm_of_nonneg (realKernelNormConst_pos hα).le, sub_self, Complex.zero_im, abs_zero,
    mul_zero, Real.exp_zero, mul_one,
    show -((((α / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ)).re / 2) = -(α / 2) by
      simp only [Complex.add_re, Complex.ofReal_re]; ring] at hle

/-- Sharpness of the $L^p$ circular integral mean estimate for real-kernel $\alpha$-harmonic
functions ($\alpha > -1$, $1 \le p < \infty$, $r \in [0, 1)$) with boundary datum $f \equiv 1$. -/
theorem diskIntegralMean_realKernelAlphaHarmonic_sharp {α : ℝ} (hα : -1 < α)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r
        (poissonIntegralAB ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) (fun _ ↦ 1)) =
      realKernelNormConst α * ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2) *
        circleLpNorm (fun _ ↦ 1) (ENNReal.ofReal p) := by
  have hsharp := diskIntegralMean_poissonIntegralAB_sharp (α := α / 2) (by linarith) hp hr
  rwa [poissonNormConst_realKernel_eq, Complex.norm_real,
    Real.norm_of_nonneg (realKernelNormConst_pos hα).le, sub_self, Complex.zero_im, abs_zero,
    mul_zero, Real.exp_zero, mul_one,
    show -((((α / 2 : ℝ) : ℂ) + ((α / 2 : ℝ) : ℂ)).re / 2) = -(α / 2) by
      simp only [Complex.add_re, Complex.ofReal_re]; ring] at hsharp

end RealKernelAlphaHarmonic

/-! ### 5. Higher-Order Wirtinger Derivative Integral Mean Estimates -/

section HigherOrderIntegralMeans

private lemma contDiffOn_wirtinger_step {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ⊤ w (Metric.ball (0 : ℂ) 1)) (s : ℂ) :
    ContDiffOn ℝ ⊤ (fun z : ℂ ↦ (2 : ℂ)⁻¹ • (fderiv ℝ w z 1 + s • fderiv ℝ w z (Complex.I • 1)))
      (Metric.ball (0 : ℂ) 1) := by
  have hf : ContDiffOn ℝ ⊤ (fderiv ℝ w) (Metric.ball (0 : ℂ) 1) :=
    hw.fderiv_of_isOpen isOpen_ball (by simp)
  exact ((hf.clm_apply contDiffOn_const).add
    ((hf.clm_apply contDiffOn_const).const_smul s)).const_smul (2 : ℂ)⁻¹

private lemma contDiffOn_iterWirtingerDz_iterWirtingerDbar {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ⊤ w (Metric.ball (0 : ℂ) 1)) (k l : ℕ) :
    ContDiffOn ℝ ⊤ (iterWirtingerDz k (iterWirtingerDbar l w)) (Metric.ball (0 : ℂ) 1) := by
  have hdbar : ∀ m : ℕ, ContDiffOn ℝ ⊤ (iterWirtingerDbar m w) (Metric.ball (0 : ℂ) 1) := fun m ↦ by
    induction m with
    | zero => exact (funext (iterWirtingerDbar_zero w)).symm ▸ hw
    | succ m ih =>
      rw [show iterWirtingerDbar (m + 1) w = fun z ↦ (2 : ℂ)⁻¹ •
          (fderiv ℝ (iterWirtingerDbar m w) z 1 +
            Complex.I • fderiv ℝ (iterWirtingerDbar m w) z (Complex.I • 1)) from
        funext fun z ↦ by rw [iterWirtingerDbar_succ, TauCeti.conjWirtingerDeriv_apply]]
      exact contDiffOn_wirtinger_step ih Complex.I
  induction k with
  | zero => exact (funext (iterWirtingerDz_zero _)).symm ▸ hdbar l
  | succ k ih =>
    rw [show iterWirtingerDz (k + 1) (iterWirtingerDbar l w) = fun z ↦ (2 : ℂ)⁻¹ •
        (fderiv ℝ (iterWirtingerDz k (iterWirtingerDbar l w)) z 1 +
          (-Complex.I) • fderiv ℝ (iterWirtingerDz k (iterWirtingerDbar l w)) z (Complex.I • 1))
      from funext fun z ↦ by
        rw [iterWirtingerDz_succ, TauCeti.wirtingerDeriv_apply, neg_smul, ← sub_eq_add_neg]]
    exact contDiffOn_wirtinger_step ih (-Complex.I)

private lemma iterWirtingerDz_const_mul' (k : ℕ) (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDz k (fun w ↦ c * g w) z = c * iterWirtingerDz k g z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iterWirtingerDz_succ, show iterWirtingerDz k (fun w ↦ c * g w) =
        fun w ↦ c * iterWirtingerDz k g w from funext ih,
      ← wirtingerDz_def, wirtingerDz_const_mul, wirtingerDz_def, iterWirtingerDz_succ]

private lemma iterWirtingerDbar_const_mul' (l : ℕ) (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDbar l (fun w ↦ c * g w) z = c * iterWirtingerDbar l g z := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    rw [iterWirtingerDbar_succ, show iterWirtingerDbar l (fun w ↦ c * g w) =
        fun w ↦ c * iterWirtingerDbar l g w from funext ih,
      ← wirtingerDbar_def, wirtingerDbar_const_mul, wirtingerDbar_def, iterWirtingerDbar_succ]

private lemma star_exp_ofReal_mul_I' (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-(t : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma iterWirtinger_poissonKernelAB_rot_eq (α β : ℂ) (k l : ℕ) (r θ t : ℝ) :
    iterWirtingerDz k (iterWirtingerDbar l
        (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I))))
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      poissonNormConst α β * (Complex.exp ((t : ℂ) * Complex.I)) ^ l *
        (Complex.exp (-(t : ℂ) * Complex.I)) ^ k *
        iterWirtingerDz k (iterWirtingerDbar l (uKernel α β))
          ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) := by
  have h1 : (fun w : ℂ ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I))) =
      fun w ↦ poissonNormConst α β * uKernel α β (w * Complex.exp (-(t : ℂ) * Complex.I)) :=
    funext fun w ↦ poissonKernelAB_def α β _
  have h2 : iterWirtingerDbar l
      (fun w ↦ uKernel α β (w * Complex.exp (-(t : ℂ) * Complex.I))) =
      fun w ↦ (Complex.exp ((t : ℂ) * Complex.I)) ^ l *
        iterWirtingerDbar l (uKernel α β) (w * Complex.exp (-(t : ℂ) * Complex.I)) :=
    funext fun w ↦ by
      rw [iterWirtingerDbar_comp_mul_right, ← star_exp_ofReal_mul_I' t, star_star]
  rw [h1, show iterWirtingerDbar l (fun w ↦ poissonNormConst α β *
        uKernel α β (w * Complex.exp (-(t : ℂ) * Complex.I))) =
      fun w ↦ poissonNormConst α β *
        iterWirtingerDbar l (fun y ↦ uKernel α β (y * Complex.exp (-(t : ℂ) * Complex.I))) w
      from funext fun w ↦ iterWirtingerDbar_const_mul' l _ _ w,
    iterWirtingerDz_const_mul', h2, iterWirtingerDz_const_mul', iterWirtingerDz_comp_mul_right,
    mul_exp_neg_eq_sub]
  ring

/-- $L^p$ circular integral mean estimate for higher-order iterated Wirtinger derivatives
$\partial_z^k \partial_{\bar{z}}^l K_{\alpha,\beta}[f]$ when $\mathrm{Re}(\alpha+\beta) > -1$,
$1 \le p < \infty$, and $r \in [0, 1)$. -/
theorem diskIntegralMean_iterWirtinger_poissonIntegralAB_le {α β : ℂ} (hre : -1 < (α + β).re)
    {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p) (hf : MemCircleLp f (ENNReal.ofReal p)) (k l : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r
        (iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f))) ≤
      (‖poissonNormConst α β‖ * uKernelDerivBoundConst α β k l / (1 - r ^ 2) ^ (k + l)) *
        Real.exp (Real.pi / 2 * |(α - β).im|) *
        ordinaryHypergeometric (-((α + β).re / 2)) (-((α + β).re / 2)) 1 (r ^ 2) *
        circleLpNorm f (ENNReal.ofReal p) := by
  have hf1 : MemCircleLp f 1 := memCircleLp_one_of_ofReal hp hf
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcont_g : Continuous (fun θ : ℝ ↦
      iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f))
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    (contDiffOn_iterWirtingerDz_iterWirtingerDbar (contDiffOn_poissonIntegralAB α β hf1)
      k l).continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul_exp_ofReal_mul_I hr.1 θ]; exact hr.2
  let A : ℝ := (‖poissonNormConst α β‖ * uKernelDerivBoundConst α β k l / (1 - r ^ 2) ^ (k + l)) *
    Real.exp (Real.pi / 2 * |(α - β).im|)
  have hA : 0 ≤ A :=
    mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (uKernelDerivBoundConst_nonneg α β k l))
      (pow_nonneg h1r2_pos.le _)) (Real.exp_pos _).le
  have hres := diskIntegralMean_le_of_poisson_weight_bound (s := (α + β).re) (p := p) (r := r)
    (A := A) hre hp hr hA hf hcont_g.aestronglyMeasurable fun θ ↦ ?_
  · simpa only [neg_div] using hres
  · let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let D : ℝ → ℂ := fun t ↦ iterWirtingerDz k (iterWirtingerDbar l
      (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I)))) z
    have hz_norm : ‖z‖ < 1 := by rw [norm_mul_exp_ofReal_mul_I hr.1]; exact hr.2
    have hzn : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ < 1 := fun t ↦ by
      rw [norm_mul_exp_ofReal_mul_I hr.1]; exact hr.2
    have hcont_dK : Continuous (fun t : ℝ ↦ ‖D t‖) := by
      simp_rw [D, z, iterWirtinger_poissonKernelAB_rot_eq]
      have hu_cont := (contDiffOn_iterWirtingerDz_iterWirtingerDbar (contDiffOn_uKernel α β)
        k l).continuousOn.comp_continuous (by fun_prop) fun t ↦ mem_ball_zero_iff.mpr (hzn t)
      exact (((continuous_const.mul (by fun_prop)).mul (by fun_prop)).mul hu_cont).norm
    have hnorm_int : ‖iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f)) z‖ ≤
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
          ‖D t‖ * ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ := by
      rw [iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf1 k l hz_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
      simpa only [D, norm_mul] using intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun t : ℝ ↦ D t * f (Complex.exp ((t : ℂ) * Complex.I))) Real.two_pi_pos.le
    refine hnorm_int.trans
      (intervalIntegral_kernel_mul_le_poissonWeight hr hf1 θ hcont_dK fun t ↦ ?_)
    have hne : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      rw [← star_exp_ofReal_mul_I' t, norm_star, Complex.norm_exp_ofReal_mul_I]
    dsimp only [D, z]
    rw [iterWirtinger_poissonKernelAB_rot_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_exp_ofReal_mul_I, hne, one_pow, one_pow, mul_one, mul_one]
    have hdu := norm_iterWirtingerDz_iterWirtingerDbar_uKernel_le α β k l _ (hzn t)
    have hu := norm_uKernel_le α β (hzn t)
    rw [norm_mul_exp_ofReal_mul_I hr.1] at hdu hu
    have hfac_nn : 0 ≤ uKernelDerivBoundConst α β k l / (1 - r ^ 2) ^ (k + l) :=
      div_nonneg (uKernelDerivBoundConst_nonneg α β k l) (pow_nonneg h1r2_pos.le _)
    have hstep := (hdu.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu hfac_nn)
    exact (mul_le_mul_of_nonneg_left hstep (norm_nonneg _)).trans_eq (by dsimp only [A]; ring)

/-- Uniform $L^p$ circular integral mean estimate for higher-order iterated Wirtinger derivatives
$\partial_z^k \partial_{\bar{z}}^l K_{\alpha,\beta}[f]$ replacing the hypergeometric factor by
$B(\alpha,\beta)$. -/
theorem diskIntegralMean_iterWirtinger_poissonIntegralAB_le_uniform {α β : ℂ}
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemCircleLp f (ENNReal.ofReal p)) (k l : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMean (ENNReal.ofReal p) r
        (iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f))) ≤
      (‖poissonNormConst α β‖ * uKernelDerivBoundConst α β k l / (1 - r ^ 2) ^ (k + l)) *
        Real.exp (Real.pi / 2 * |(α - β).im|) *
        integralMeanBoundConst α β * circleLpNorm f (ENNReal.ofReal p) :=
  (diskIntegralMean_iterWirtinger_poissonIntegralAB_le hre hp hf k l hr).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ordinaryHypergeometric_le_integralMeanBoundConst hre hr)
        (mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _)
          (uKernelDerivBoundConst_nonneg α β k l)) (pow_nonneg (by nlinarith [hr.1, hr.2]) _))
          (Real.exp_pos _).le)) (circleLpNorm_nonneg _ _)

end HigherOrderIntegralMeans

end Papers.arxiv_2603_11449
