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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2603_11449.KernelBounds
public import Papers.arxiv_2603_11449.Operators
public import Papers.arxiv_2603_11449.PoissonKernelCalculus
public import Papers.arxiv_2603_11449.SeriesConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2603_11449.SeriesAndDirichlet

/-!
# Coefficient Estimates for $(\alpha,\beta)$-Harmonic and Classical Harmonic Functions

Bilateral series coefficient estimates for $(\alpha,\beta)$-harmonic Poisson-type integrals
$K_{\alpha,\beta}[f]$ with $f \in L^p(\mathbb{T})$ ($1 \le p \le \infty$), cosine $L^q$ constants
$C_q$, counterexamples to two discrepancies in Theorem 4 of `arXiv:2603.11449`, and the
classical harmonic specialization (Corollary 2, Shi--Li--Lian) with sharpness, all under standard
Lean axioms.

## Main declarations

* **Cosine $L^q$ constants**: `cosLpConst`, `cosLpConst_def`, `cosLpConst_nonneg`,
  `cosLpConst_le_one`, `cosLpConst_ofReal_eq`, `cosLpConst_one`, `cosLpConst_top`.
* **Theorem 4 (repaired)**: `norm_coeff_pos_le`, `norm_coeff_neg_le`, `weighted_coeff_sum_le`,
  `coeff_sum_zero_zero_top_le`.
* **Source discrepancy counterexamples**: `theorem4_part1_missing_abs_counterexample`,
  `theorem4_part2_swapped_params_counterexample`.
* **Corollary 2 (Shi--Li--Lian)**: `abSeries_zero_zero_eq`, `poissonIntegralAB_zero_zero_pow`,
  `poissonIntegralAB_zero_zero_star_pow`, `harmonic_coeff_le`, `harmonic_coeff_pos_eq_of_monomial`,
  `harmonic_coeff_neg_eq_of_conj_monomial`, `harmonic_coeff_sum_le`, `harmonic_coeff_sum_top_le`.

## Source correspondence

Corresponds to `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`), Section 4:
Theorem 4 and Corollary 2 (Shi--Li--Lian harmonic coefficient estimates).

## Formalization Notes

Two discrepancies occur in the statement of Theorem 4 in `arXiv:2603.11449`:
1. In Theorem 4(i), the Pochhammer factors $(\alpha + 1)_k$ and $(\beta + 1)_k$ appear without
   moduli; for $\alpha = -3/2$, $\beta = 2$, $k = 1$, $p = \infty$, $f(\zeta) = \zeta$, the stated
   right-hand side is strictly negative (`theorem4_part1_missing_abs_counterexample`). The repaired
   bounds `norm_coeff_pos_le` and `norm_coeff_neg_le` use $|(\alpha + 1)_k|$ and $|(\beta + 1)_k|$.
2. In Theorem 4(ii), the parameters $\alpha$ and $\beta$ in the left-hand denominators are swapped
   relative to the proof, placing $(\beta + 1)_k$ under $|c_k|$ and $(\alpha + 1)_k$ under
   $|c_{-k}|$ (also without moduli or nonvanishing hypotheses). For $\alpha = 3$, $\beta = 0$,
   $k = 1$, $p = \infty$, $f(\zeta) = \zeta$, the swapped left-hand side equals $4 > 4/\pi$
   (`theorem4_part2_swapped_params_counterexample`). The repaired bound `weighted_coeff_sum_le`
   matches $|(\alpha + 1)_k|$ with $|c_k|$ and $|(\beta + 1)_k|$ with $|c_{-k}|$.
-/

public section

namespace Papers.arxiv_2603_11449

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal Nat Real

/-! ### 1. Cosine $L^q$ Constants -/

section CosineLpConst

/-- The $L^q$ norm $C_q = \bigl(\frac{1}{2\pi} \int_0^{2\pi} |\cos(kt)|^q\,dt\bigr)^{1/q}$
(and its $L^\infty$ limit at $q = \infty$) with respect to `circleProbMeasure`. -/
noncomputable def cosLpConst (k : ℕ) (q : ℝ≥0∞) : ℝ :=
  (MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) q circleProbMeasure).toReal

/-- Defining formula for `cosLpConst`. -/
lemma cosLpConst_def (k : ℕ) (q : ℝ≥0∞) :
    cosLpConst k q =
      (MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) q circleProbMeasure).toReal :=
  by rfl

/-- `cosLpConst k q` is nonnegative. -/
lemma cosLpConst_nonneg (k : ℕ) (q : ℝ≥0∞) : 0 ≤ cosLpConst k q := ENNReal.toReal_nonneg

private lemma continuous_abs_cos_mul_add (k : ℕ) (θ : ℝ) :
    Continuous (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)|) :=
  continuous_abs.comp (Real.continuous_cos.comp
    ((continuous_const.mul continuous_id).add continuous_const))

private lemma eLpNorm_abs_cos_mul_add_le_one (k : ℕ) (θ : ℝ) (q : ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)|) q circleProbMeasure ≤ 1 := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le (le_top : q ≤ ∞)).trans ?_
  rw [eLpNorm_exponent_top (continuous_abs_cos_mul_add k θ).aestronglyMeasurable]
  simpa only [ENNReal.ofReal_one] using
    eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ)) (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_cos_le_one _)

/-- Uniform upper bound $C_q \le 1$ for all $k \in \mathbb{N}$ and $q \in [0, \infty]$. -/
theorem cosLpConst_le_one (k : ℕ) (q : ℝ≥0∞) : cosLpConst k q ≤ 1 := by
  rw [cosLpConst_def]
  have hle : MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) q circleProbMeasure ≤ 1 :=
    by simpa only [add_zero] using eLpNorm_abs_cos_mul_add_le_one k 0 q
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Integral formula for `cosLpConst k (ENNReal.ofReal q)` when $0 < q$. -/
theorem cosLpConst_ofReal_eq (k : ℕ) {q : ℝ} (hq : 0 < q) :
    cosLpConst k (ENNReal.ofReal q) =
      ((2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, |Real.cos ((k : ℝ) * t)| ^ q) ^ (1 / q) := by
  have hcont : Continuous (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) := by
    simpa only [add_zero] using continuous_abs_cos_mul_add k 0
  rw [cosLpConst_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hcont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, integral_circleProbMeasure, smul_eq_mul, one_div]
  simp_rw [Real.norm_eq_abs, abs_abs]

private lemma periodic_abs_cos : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) Real.pi := fun u ↦ by
  dsimp only; rw [Real.cos_add_pi, abs_neg]

private lemma integral_abs_cos_zero_pi : ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| = 2 := by
  have hcont : Continuous (fun u : ℝ ↦ |Real.cos u|) := continuous_abs.comp Real.continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := Real.pi / 2) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ u in (0 : ℝ)..Real.pi / 2, |Real.cos u| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun u hu ↦ by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)]
    simp [integral_cos]
  have h2 : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ -Real.cos u) fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hu
      have hnn : 0 ≤ Real.cos (u - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.cos_sub_pi] at hnn; exact abs_of_nonpos (by linarith)]
    simp [intervalIntegral.integral_neg, integral_cos]
  rw [h1, h2]; norm_num

private lemma integral_abs_cos_nat_mul_pi (n : ℕ) :
    ∫ u in (0 : ℝ)..(n : ℝ) * Real.pi, |Real.cos u| = (n : ℝ) * 2 := by
  have hcont : Continuous (fun u : ℝ ↦ |Real.cos u|) := continuous_abs.comp Real.continuous_cos
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (b := (n : ℝ) * Real.pi)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      ih, periodic_abs_cos.intervalIntegral_add_eq ((n : ℝ) * Real.pi) 0, zero_add,
      integral_abs_cos_zero_pi]; ring

/-- Exact value $C_1 = 2 / \pi$ for every $k \ge 1$. -/
theorem cosLpConst_one {k : ℕ} (hk : 1 ≤ k) : cosLpConst k 1 = 2 / Real.pi := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
    cosLpConst_ofReal_eq k zero_lt_one]
  simp only [Real.rpow_one, div_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun u : ℝ ↦ |Real.cos u|) hk_ne
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    integral_abs_cos_nat_mul_pi (2 * k)]
  push_cast; field_simp [Real.pi_ne_zero, hk_ne]

private lemma eLpNorm_abs_cos_mul_add_top {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)|) ∞ circleProbMeasure = 1 := by
  refine le_antisymm (eLpNorm_abs_cos_mul_add_le_one k θ ∞) ?_
  rw [eLpNorm_exponent_top (continuous_abs_cos_mul_add k θ).aestronglyMeasurable]
  set g : ℝ → ℝ := fun t ↦ |Real.cos ((k : ℝ) * t + θ)|
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  set m : ℤ := ⌊θ / Real.pi⌋ + 1
  set t₀ : ℝ := ((m : ℝ) * Real.pi - θ) / (k : ℝ)
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    have hm1 : θ / Real.pi < (m : ℝ) := by dsimp only [m]; push_cast; exact Int.lt_floor_add_one _
    have hm2 : (m : ℝ) ≤ θ / Real.pi + 1 := by
      dsimp only [m]; push_cast; linarith [Int.floor_le (θ / Real.pi)]
    have h1 := mul_lt_mul_of_pos_right hm1 Real.pi_pos
    have h2 := mul_le_mul_of_nonneg_right hm2 Real.pi_pos.le
    rw [div_mul_cancel₀ _ Real.pi_ne_zero] at h1
    rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero, one_mul] at h2
    exact ⟨div_pos (by linarith) hk_pos, (div_lt_iff₀ hk_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hgt₀ : g t₀ = 1 := by
    dsimp only [g, t₀]
    rw [mul_div_cancel₀ _ hk_pos.ne', sub_add_cancel, Real.cos_int_mul_pi, abs_zpow, abs_neg,
      abs_one, one_zpow]
  by_contra hlt; push Not at hlt
  have hne_top : eLpNormEssSup g circleProbMeasure ≠ ∞ :=
    ne_top_of_lt (hlt.trans ENNReal.one_lt_top)
  have hreal_lt : (eLpNormEssSup g circleProbMeasure).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hlt
  set r : ℝ := ((eLpNormEssSup g circleProbMeasure).toReal + 1) / 2
  have hU_open : IsOpen ({t : ℝ | r < g t} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    (isOpen_lt continuous_const (continuous_abs_cos_mul_add k θ)).inter isOpen_Ioo
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp hU_open t₀ ⟨show r < g t₀ by rw [hgt₀]; dsimp only [r]; linarith, ht₀_mem⟩
  have hmeas_pos : 0 < circleProbMeasure (Metric.ball t₀ δ) := by
    rw [circleProbMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr fun t ht ↦ Set.Ioo_subset_Ioc_self (hball ht).2]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
      (Metric.measure_ball_pos volume t₀ hδ).ne'
  have h_ae : ∀ᵐ t ∂circleProbMeasure, g t < r := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup g circleProbMeasure] with t ht
    have ht' := ENNReal.toReal_mono hne_top ht
    rw [toReal_eNorm, Real.norm_eq_abs, abs_abs] at ht'
    exact ht'.trans_lt (by dsimp only [r]; linarith)
  exact hmeas_pos.ne' (measure_mono_null (fun t ht ↦ show ¬ g t < r from
    not_lt_of_gt (hball ht).1) h_ae)

/-- Exact value $C_\infty = 1$ for every $k \ge 1$. -/
theorem cosLpConst_top {k : ℕ} (hk : 1 ≤ k) : cosLpConst k ∞ = 1 := by
  rw [cosLpConst_def]; have h := eLpNorm_abs_cos_mul_add_top hk 0
  simp only [add_zero] at h; rw [h, ENNReal.toReal_one]

private lemma eLpNorm_abs_cos_mul_add_eq {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) (q : ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)|) q circleProbMeasure =
      MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) q circleProbMeasure := by
  have hcont_θ := continuous_abs_cos_mul_add k θ
  have hcont_0 : Continuous (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) := by
    simpa only [add_zero] using continuous_abs_cos_mul_add k 0
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero hcont_θ.aestronglyMeasurable,
      eLpNorm_exponent_zero hcont_0.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLpNorm_abs_cos_mul_add_top hk θ]
    simpa only [add_zero] using (eLpNorm_abs_cos_mul_add_top hk 0).symm
  have h1 : (MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)|) q
      circleProbMeasure).toReal =
      (MeasureTheory.eLpNorm (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t)|) q
      circleProbMeasure).toReal := by
    rw [toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hcont_θ.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hcont_0.aestronglyMeasurable,
      integral_circleProbMeasure, integral_circleProbMeasure, smul_eq_mul, smul_eq_mul]
    simp_rw [Real.norm_eq_abs, abs_abs]; congr 2
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hper : Function.Periodic (fun u : ℝ ↦ |Real.cos ((k : ℝ) * u)| ^ q.toReal)
        (2 * Real.pi) := fun u ↦ by
      dsimp only
      rw [show (k : ℝ) * (u + 2 * Real.pi) = (k : ℝ) * u + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi]
    have hrew : (fun t : ℝ ↦ |Real.cos ((k : ℝ) * t + θ)| ^ q.toReal) =
        fun t : ℝ ↦ |Real.cos ((k : ℝ) * (t + θ / (k : ℝ)))| ^ q.toReal :=
      funext fun t ↦ by rw [mul_add, mul_div_cancel₀ _ hk_ne]
    rw [hrew, intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ ↦ |Real.cos ((k : ℝ) * u)| ^ q.toReal) (d := θ / (k : ℝ)),
      zero_add, add_comm (2 * Real.pi) (θ / (k : ℝ)),
      hper.intervalIntegral_add_eq (θ / (k : ℝ)) 0, zero_add]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (eLpNorm_abs_cos_mul_add_le_one k θ q))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      simpa only [add_zero] using eLpNorm_abs_cos_mul_add_le_one k 0 q))).mp h1

end CosineLpConst

/-! ### 2. Theorem 4: Coefficient Estimates for $(\alpha,\beta)$-Harmonic Functions -/

section Theorem4

private lemma norm_exp_neg_add_exp_pos (A B : ℝ) :
    ‖Complex.exp (-(A : ℂ) * Complex.I) + Complex.exp ((B : ℂ) * Complex.I)‖ =
      2 * |Real.cos ((A + B) / 2)| := by
  let S : ℝ := (A + B) / 2; let D : ℝ := (B - A) / 2
  have hfac : Complex.exp (-(A : ℂ) * Complex.I) + Complex.exp ((B : ℂ) * Complex.I) =
      Complex.exp ((D : ℂ) * Complex.I) * (((2 * Real.cos S : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      mul_div_cancel₀ _ two_ne_zero, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      add_comm (Complex.exp ((D : ℂ) * Complex.I + (S : ℂ) * Complex.I))]
    congr 1 <;> congr 1 <;> dsimp only [S, D] <;> push_cast <;> ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

private lemma norm_eq_exp_neg_arg_mul (z : ℂ) :
    (‖z‖ : ℂ) = Complex.exp (-(z.arg : ℂ) * Complex.I) * z := by
  calc (‖z‖ : ℂ) = Complex.exp (-(z.arg : ℂ) * Complex.I) *
        ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (-(z.arg : ℂ) * Complex.I) * z := by rw [Complex.norm_mul_exp_arg_mul_I]

private lemma integrable_exp_linear_mul {f : ℂ → ℂ} (hf : MemCircleLp f 1) (a b : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (((a * t + b : ℝ) : ℂ) * Complex.I) *
      f (Complex.exp ((t : ℂ) * Complex.I))) circleProbMeasure :=
  (memLp_one_iff_integrable.mp (memCircleLp_iff.mp hf)).bdd_mul (c := (1 : ℝ))
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add continuous_const)).mul
        continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))

private lemma norm_circleFourierCoeff_add_neg_le {f : ℂ → ℂ} {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (hf : MemCircleLp f p) {k : ℕ} (hk : 1 ≤ k) :
    ‖circleFourierCoeff f (k : ℤ)‖ + ‖circleFourierCoeff f (-(k : ℤ))‖ ≤
      2 * cosLpConst k q * circleLpNorm f p := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent (ENNReal.HolderConjugate.one_le p q)
  set αk : ℝ := (circleFourierCoeff f (k : ℤ)).arg
  set βk : ℝ := -(circleFourierCoeff f (-(k : ℤ))).arg
  have hsum_int : ((‖circleFourierCoeff f (k : ℤ)‖ + ‖circleFourierCoeff f (-(k : ℤ))‖ : ℝ) : ℂ) =
      ∫ t, (Complex.exp (-(((k : ℝ) * t + αk : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((((k : ℝ) * t + βk : ℝ) : ℂ) * Complex.I)) *
          f (Complex.exp ((t : ℂ) * Complex.I)) ∂circleProbMeasure := by
    have hpos_pol : (‖circleFourierCoeff f (k : ℤ)‖ : ℂ) =
        Complex.exp (-(αk : ℂ) * Complex.I) * circleFourierCoeff f (k : ℤ) :=
      norm_eq_exp_neg_arg_mul _
    have hneg_pol : (‖circleFourierCoeff f (-(k : ℤ))‖ : ℂ) =
        Complex.exp ((βk : ℂ) * Complex.I) * circleFourierCoeff f (-(k : ℤ)) := by
      simpa only [βk, Complex.ofReal_neg, neg_neg] using
        norm_eq_exp_neg_arg_mul (circleFourierCoeff f (-(k : ℤ)))
    rw [Complex.ofReal_add, hpos_pol, hneg_pol, circleFourierCoeff_def, circleFourierCoeff_def,
      ← integral_circleProbMeasure, ← integral_circleProbMeasure,
      ← integral_const_mul, ← integral_const_mul]
    have h1 : (fun t : ℝ ↦ Complex.exp (-(αk : ℂ) * Complex.I) *
        (Complex.exp (-((k : ℤ) : ℂ) * t * Complex.I) * f (Complex.exp ((t : ℂ) * Complex.I)))) =
        fun t : ℝ ↦ Complex.exp ((((-(k : ℝ)) * t + (-αk) : ℝ) : ℂ) * Complex.I) *
          f (Complex.exp ((t : ℂ) * Complex.I)) := funext fun t ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : (fun t : ℝ ↦ Complex.exp ((βk : ℂ) * Complex.I) *
        (Complex.exp (-((-(k : ℤ) : ℤ) : ℂ) * t * Complex.I) *
          f (Complex.exp ((t : ℂ) * Complex.I)))) =
        fun t : ℝ ↦ Complex.exp ((((k : ℝ) * t + βk : ℝ) : ℂ) * Complex.I) *
          f (Complex.exp ((t : ℂ) * Complex.I)) := funext fun t ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, h2, ← integral_add (integrable_exp_linear_mul hf1 (-(k : ℝ)) (-αk))
      (integrable_exp_linear_mul hf1 (k : ℝ) βk)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (((-(k : ℝ)) * t + -αk : ℝ) : ℂ) = -(((k : ℝ) * t + αk : ℝ) : ℂ) by push_cast; ring]
    ring
  set θ : ℝ := (αk + βk) / 2
  set g : ℝ → ℝ := fun t ↦ |Real.cos ((k : ℝ) * t + θ)|
  set F : ℝ → ℂ := fun t ↦ f (Complex.exp ((t : ℂ) * Complex.I))
  have hnorm_sum : ‖circleFourierCoeff f (k : ℤ)‖ + ‖circleFourierCoeff f (-(k : ℤ))‖ ≤
      2 * ∫ t, ‖(g • F) t‖ ∂circleProbMeasure := by
    calc ‖circleFourierCoeff f (k : ℤ)‖ + ‖circleFourierCoeff f (-(k : ℤ))‖
        = ‖((‖circleFourierCoeff f (k : ℤ)‖ + ‖circleFourierCoeff f (-(k : ℤ))‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ t, ‖(Complex.exp (-(((k : ℝ) * t + αk : ℝ) : ℂ) * Complex.I) +
            Complex.exp ((((k : ℝ) * t + βk : ℝ) : ℂ) * Complex.I)) * F t‖ ∂circleProbMeasure := by
          rw [hsum_int]; exact norm_integral_le_integral_norm _
      _ = 2 * ∫ t, ‖(g • F) t‖ ∂circleProbMeasure := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, norm_exp_neg_add_exp_pos ((k : ℝ) * t + αk) ((k : ℝ) * t + βk)]
          change _ = 2 * ‖g t • F t‖
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          congr 2; dsimp only [g, θ]; rw [abs_abs]; congr 2; ring
  have hg_cont := continuous_abs_cos_mul_add k θ
  have hf_mem : MemLp F p circleProbMeasure := (memCircleLp_iff).mp hf
  have hholder : eLpNorm (g • F) 1 circleProbMeasure ≤
      eLpNorm g q circleProbMeasure * eLpNorm F p circleProbMeasure :=
    eLpNorm_smul_le_mul_eLpNorm hg_cont.aestronglyMeasurable hf_mem.aestronglyMeasurable
  have hprod_toReal : ∫ t, ‖(g • F) t‖ ∂circleProbMeasure =
      (eLpNorm (g • F) 1 circleProbMeasure).toReal := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top
      (hg_cont.aestronglyMeasurable.smul hf_mem.aestronglyMeasurable)]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
    rfl
  have hle_prod : ∫ t, ‖(g • F) t‖ ∂circleProbMeasure ≤ cosLpConst k q * circleLpNorm f p := by
    rw [hprod_toReal, cosLpConst_def, circleLpNorm_def, ← eLpNorm_abs_cos_mul_add_eq hk θ q,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (eLpNorm_abs_cos_mul_add_le_one k θ q))
      hf_mem.eLpNorm_ne_top) hholder
  exact (hnorm_sum.trans (mul_le_mul_of_nonneg_left hle_prod two_pos.le)).trans_eq (by ring)

/-- Positive-frequency coefficient estimate for $(\alpha,\beta)$-harmonic Poisson integrals (with
modulus on the Pochhammer factor): for $f \in L^p(\mathbb{T})$ ($1 \le p \le \infty$) and a
convergent bilateral series agreeing with $K_{\alpha,\beta}[f]$ on $\mathbb{D}$,
$|c_k| \le |c_{\alpha,\beta}| \frac{|(\alpha+1)_k|}{k!} \|f\|_{L^p(\mathbb{T})}$. -/
theorem norm_coeff_pos_le {α β : ℂ} {f : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemCircleLp f p)
    {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    (heq : Set.EqOn (poissonIntegralAB α β f) (abSeries α β c) (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    ‖c (k : ℤ)‖ ≤
      ‖poissonNormConst α β‖ * (‖(ascPochhammer ℂ k).eval (α + 1)‖ / (k ! : ℝ)) *
        circleLpNorm f p := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent hp
  rw [abSeries_coeff_eq_poissonIntegralABCoeff hf1 hc heq, poissonIntegralABCoeff_nat,
    norm_mul, norm_mul, norm_div, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_circleFourierCoeff_le hf1 (k : ℤ)).trans (circleLpNorm_mono_exponent hp hf))
    (by positivity)

/-- Negative-frequency coefficient estimate for $(\alpha,\beta)$-harmonic Poisson integrals (with
modulus on the Pochhammer factor): for $f \in L^p(\mathbb{T})$ ($1 \le p \le \infty$), $k \ge 1$,
and a convergent bilateral series agreeing with $K_{\alpha,\beta}[f]$ on $\mathbb{D}$,
$|c_{-k}| \le |c_{\alpha,\beta}| \frac{|(\beta+1)_k|}{k!} \|f\|_{L^p(\mathbb{T})}$. -/
theorem norm_coeff_neg_le {α β : ℂ} {f : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemCircleLp f p)
    {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    (heq : Set.EqOn (poissonIntegralAB α β f) (abSeries α β c) (Metric.ball (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖c (-(k : ℤ))‖ ≤
      ‖poissonNormConst α β‖ * (‖(ascPochhammer ℂ k).eval (β + 1)‖ / (k ! : ℝ)) *
        circleLpNorm f p := by
  have hf1 : MemCircleLp f 1 := hf.mono_exponent hp
  rw [abSeries_coeff_eq_poissonIntegralABCoeff hf1 hc heq, poissonIntegralABCoeff_neg α β f hk,
    norm_mul, norm_mul, norm_div, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_circleFourierCoeff_le hf1 (-(k : ℤ))).trans (circleLpNorm_mono_exponent hp hf))
    (by positivity)

/-- Weighted sum estimate for opposite-frequency series coefficients of $(\alpha,\beta)$-harmonic
Poisson integrals: for Hölder conjugate exponents $p, q \in [1, \infty]$, $f \in L^p(\mathbb{T})$,
$k \ge 1$, and nonvanishing Pochhammer factors $(\alpha+1)_k, (\beta+1)_k \ne 0$,
$\frac{k!}{|(\alpha+1)_k|} |c_k| + \frac{k!}{|(\beta+1)_k|} |c_{-k}| \le
2 |c_{\alpha,\beta}| C_q \|f\|_{L^p(\mathbb{T})}$. -/
theorem weighted_coeff_sum_le {α β : ℂ} {f : ℂ → ℂ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hf : MemCircleLp f p) {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    (heq : Set.EqOn (poissonIntegralAB α β f) (abSeries α β c) (Metric.ball (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) (hα : (ascPochhammer ℂ k).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer ℂ k).eval (β + 1) ≠ 0) :
    (k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (α + 1)‖ * ‖c (k : ℤ)‖ +
        (k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (β + 1)‖ * ‖c (-(k : ℤ))‖ ≤
      2 * ‖poissonNormConst α β‖ * cosLpConst k q * circleLpNorm f p := by
  have hc_eq := abSeries_coeff_eq_poissonIntegralABCoeff
    (hf.mono_exponent (ENNReal.HolderConjugate.one_le p q)) hc heq
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpos : (k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (α + 1)‖ * ‖c (k : ℤ)‖ =
      ‖poissonNormConst α β‖ * ‖circleFourierCoeff f (k : ℤ)‖ := by
    rw [hc_eq, poissonIntegralABCoeff_nat, norm_mul, norm_mul, norm_div, Complex.norm_natCast]
    field_simp [hk_ne, norm_ne_zero_iff.mpr hα]
  have hneg : (k ! : ℝ) / ‖(ascPochhammer ℂ k).eval (β + 1)‖ * ‖c (-(k : ℤ))‖ =
      ‖poissonNormConst α β‖ * ‖circleFourierCoeff f (-(k : ℤ))‖ := by
    rw [hc_eq, poissonIntegralABCoeff_neg α β f hk, norm_mul, norm_mul, norm_div,
      Complex.norm_natCast]
    field_simp [hk_ne, norm_ne_zero_iff.mpr hβ]
  rw [hpos, hneg, ← mul_add]
  exact (mul_le_mul_of_nonneg_left (norm_circleFourierCoeff_add_neg_le hpq hf hk)
    (norm_nonneg _)).trans_eq (by ring)

private lemma poissonNormConst_zero_zero : poissonNormConst 0 0 = 1 := by
  simp [poissonNormConst_def]

/-- Special case of the weighted coefficient sum estimate at $\alpha = \beta = 0$ and $p = \infty$:
$|c_k| + |c_{-k}| \le \frac{4}{\pi} \|f\|_\infty$ for every $k \ge 1$. -/
theorem coeff_sum_zero_zero_top_le {f : ℂ → ℂ} (hf : MemCircleLp f ∞) {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c)
    (heq : Set.EqOn (poissonIntegralAB 0 0 f) (abSeries 0 0 c) (Metric.ball (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖c (k : ℤ)‖ + ‖c (-(k : ℤ))‖ ≤ (4 / Real.pi) * circleLpNorm f ∞ := by
  have hpoch : (ascPochhammer ℂ k).eval (0 + 1) = (k ! : ℂ) := by
    rw [zero_add, ascPochhammer_eval_one]
  have hpoch_ne : (ascPochhammer ℂ k).eval (0 + 1) ≠ 0 := by
    rw [hpoch]; exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h := weighted_coeff_sum_le (⟨by simp⟩ : (∞ : ℝ≥0∞).HolderConjugate 1)
    hf hc heq hk hpoch_ne hpoch_ne
  rw [hpoch, Complex.norm_natCast, div_self (Nat.cast_ne_zero.mpr k.factorial_ne_zero),
    one_mul, one_mul, poissonNormConst_zero_zero, norm_one, mul_one, cosLpConst_one hk] at h
  exact h.trans_eq (by ring)

end Theorem4

/-! ### 3. Circle Fourier Coefficients of Monomials and Source Discrepancy Counterexamples -/

section MonomialsAndErrata

private lemma circleFourierCoeff_pow (n : ℕ) (m : ℤ) :
    circleFourierCoeff (fun ζ : ℂ ↦ ζ ^ n) m = if m = (n : ℤ) then 1 else 0 := by
  have h := circleFourierCoeff_one (m - (n : ℤ))
  rw [circleFourierCoeff_def] at h ⊢
  have hfun : (fun t : ℝ ↦ Complex.exp (-(m : ℂ) * t * Complex.I) *
        (Complex.exp ((t : ℂ) * Complex.I)) ^ n) =
      fun t : ℝ ↦ Complex.exp (-((m - (n : ℤ) : ℤ) : ℂ) * t * Complex.I) * (1 : ℂ) :=
    funext fun t ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, mul_one]; congr 1; push_cast; ring
  rw [hfun, h]; simp only [sub_eq_zero]

private lemma circleFourierCoeff_star_pow (n : ℕ) (m : ℤ) :
    circleFourierCoeff (fun ζ : ℂ ↦ (star ζ) ^ n) m = if m = -(n : ℤ) then 1 else 0 := by
  have h := circleFourierCoeff_one (m + (n : ℤ))
  rw [circleFourierCoeff_def] at h ⊢
  have hfun : (fun t : ℝ ↦ Complex.exp (-(m : ℂ) * t * Complex.I) *
        (star (Complex.exp ((t : ℂ) * Complex.I))) ^ n) =
      fun t : ℝ ↦ Complex.exp (-((m + (n : ℤ) : ℤ) : ℂ) * t * Complex.I) * (1 : ℂ) :=
    funext fun t ↦ by
      have hst : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-(t : ℂ) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      rw [hst, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_one]; congr 1; push_cast; ring
  rw [hfun, h]; simp only [show (m + (n : ℤ) = 0) ↔ (m = -(n : ℤ)) by omega]

private lemma circleLpNorm_eq_one_of_norm_eq_one {f : ℂ → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hc : Continuous (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I))))
    (hn : ∀ t : ℝ, ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ = 1) : circleLpNorm f p = 1 := by
  have heq : MeasureTheory.eLpNorm (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I))) p
      circleProbMeasure = MeasureTheory.eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) p circleProbMeasure :=
    eLpNorm_congr_norm_ae hc.aestronglyMeasurable aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun t ↦ by rw [hn t, norm_one])
  rw [circleLpNorm_def, heq, ← circleLpNorm_def (fun _ ↦ 1) p, circleLpNorm_const 1 hp, norm_one]

private lemma circleLpNorm_pow (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    circleLpNorm (fun ζ : ℂ ↦ ζ ^ n) p = 1 :=
  circleLpNorm_eq_one_of_norm_eq_one hp
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).pow n)
    fun t ↦ by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma circleLpNorm_star_pow (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    circleLpNorm (fun ζ : ℂ ↦ (star ζ) ^ n) p = 1 :=
  circleLpNorm_eq_one_of_norm_eq_one hp
    ((continuous_star.comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).pow n)
    fun t ↦ by rw [norm_pow, norm_star, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Counterexample showing that the modulus around the Pochhammer factor $(\alpha + 1)_k$ cannot be
omitted from the positive-frequency coefficient bound: for $\alpha = -3/2$, $\beta = 2$ (satisfying
$\alpha, \beta \notin \mathbb{Z}^-$ and $\alpha + \beta > -1$), $k = 1$, $p = \infty$, and
$f(\zeta) = \zeta$, the un-absoluted right-hand side is strictly negative while $|c_1| \ge 0$. -/
theorem theorem4_part1_missing_abs_counterexample :
    ∃ (α β : ℝ) (f : ℂ → ℂ) (c : ℤ → ℂ) (k : ℕ),
      (∀ n : ℕ, (α : ℂ) ≠ -(n + 1 : ℂ)) ∧
      (∀ n : ℕ, (β : ℂ) ≠ -(n + 1 : ℂ)) ∧
      -1 < α + β ∧ 1 ≤ k ∧ MemCircleLp f ∞ ∧ HasUnitConvergenceRadius c ∧
      Set.EqOn (poissonIntegralAB (α : ℂ) (β : ℂ) f) (abSeries (α : ℂ) (β : ℂ) c)
        (Metric.ball (0 : ℂ) 1) ∧
      ‖poissonNormConst (α : ℂ) (β : ℂ)‖ * ((ascPochhammer ℝ k).eval (α + 1) / (k ! : ℝ)) *
        circleLpNorm f ∞ < ‖c (k : ℤ)‖ := by
  let α : ℝ := -3 / 2; let β : ℝ := 2; let f : ℂ → ℂ := fun ζ ↦ ζ
  let c : ℤ → ℂ := poissonIntegralABCoeff (α : ℂ) (β : ℂ) f
  have hα : ∀ n : ℕ, (α : ℂ) ≠ -(n + 1 : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [α, Complex.ofReal_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re] at hre
    have h2 : (2 * (n + 1) : ℕ) = 3 := by exact_mod_cast (show (2 * (n + 1 : ℝ)) = 3 by linarith)
    omega
  have hβ : ∀ n : ℕ, (β : ℂ) ≠ -(n + 1 : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [β, Complex.ofReal_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hre_ab : -1 < α + β := by dsimp only [α, β]; norm_num
  have hf_inf : MemCircleLp f ∞ := MemCircleLp.continuousOn_sphere continuousOn_id ∞
  have hf1 : MemCircleLp f 1 := hf_inf.mono_exponent le_top
  refine ⟨α, β, f, c, 1, hα, hβ, hre_ab, le_rfl, hf_inf,
    hasUnitConvergenceRadius_poissonIntegralABCoeff (α : ℂ) (β : ℂ) hf1,
    poissonIntegralAB_eqOn_abSeries (α : ℂ) (β : ℂ) hf1, ?_⟩
  have hnorm_pos : 0 < ‖poissonNormConst (α : ℂ) (β : ℂ)‖ :=
    norm_pos_iff.mpr (poissonNormConst_ne_zero hα hβ (by
      simpa only [Complex.add_re, Complex.ofReal_re] using hre_ab))
  have hlp : circleLpNorm f ∞ = 1 := by
    simpa only [f, pow_one] using circleLpNorm_pow 1 ENNReal.top_ne_zero
  have hpoch : (ascPochhammer ℝ 1).eval (α + 1) = -1 / 2 := by
    simp only [ascPochhammer_one, Polynomial.eval_X, α]; norm_num
  rw [hpoch, hlp, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
  exact (mul_neg_of_pos_of_neg hnorm_pos (by norm_num)).trans_le (norm_nonneg _)

/-- Counterexample showing that swapping $(\alpha + 1)_k$ and $(\beta + 1)_k$ in the weighted
coefficient sum bound fails: for $\alpha = 3$, $\beta = 0$, $k = 1$, $p = \infty$, $q = 1$, and
$f(\zeta) = \zeta$, the swapped left-hand side equals $4 > 4 / \pi =
2 |c_{3,0}| C_1 \|f\|_\infty$. -/
theorem theorem4_part2_swapped_params_counterexample :
    ∃ (α β : ℝ) (f : ℂ → ℂ) (c : ℤ → ℂ) (k : ℕ),
      0 ≤ α ∧ 0 ≤ β ∧ -1 < α + β ∧ 1 ≤ k ∧ MemCircleLp f ∞ ∧ HasUnitConvergenceRadius c ∧
      Set.EqOn (poissonIntegralAB (α : ℂ) (β : ℂ) f) (abSeries (α : ℂ) (β : ℂ) c)
        (Metric.ball (0 : ℂ) 1) ∧
      2 * ‖poissonNormConst (α : ℂ) (β : ℂ)‖ * cosLpConst k 1 * circleLpNorm f ∞ <
        (k ! : ℝ) / (ascPochhammer ℝ k).eval (β + 1) * ‖c (k : ℤ)‖ +
          (k ! : ℝ) / (ascPochhammer ℝ k).eval (α + 1) * ‖c (-(k : ℤ))‖ := by
  let α : ℝ := 3; let β : ℝ := 0; let f : ℂ → ℂ := fun ζ ↦ ζ
  let c : ℤ → ℂ := poissonIntegralABCoeff (α : ℂ) (β : ℂ) f
  have hf_inf : MemCircleLp f ∞ := MemCircleLp.continuousOn_sphere continuousOn_id ∞
  have hf1 : MemCircleLp f 1 := hf_inf.mono_exponent le_top
  refine ⟨α, β, f, c, 1, by norm_num, by norm_num, by norm_num, le_rfl, hf_inf,
    hasUnitConvergenceRadius_poissonIntegralABCoeff (α : ℂ) (β : ℂ) hf1,
    poissonIntegralAB_eqOn_abSeries (α : ℂ) (β : ℂ) hf1, ?_⟩
  have hnorm30 : poissonNormConst (α : ℂ) (β : ℂ) = 1 := by
    rw [poissonNormConst_def]
    have hΓ4 : Complex.Gamma ((3 : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    simp only [α, β, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_add, add_zero,
      Complex.Gamma_one, mul_one, div_self hΓ4]
  have hf_pos : circleFourierCoeff f ((1 : ℕ) : ℤ) = 1 := by
    simpa only [f, pow_one, ite_true] using circleFourierCoeff_pow 1 ((1 : ℕ) : ℤ)
  have hf_neg : circleFourierCoeff f (-((1 : ℕ) : ℤ)) = 0 := by
    have h := circleFourierCoeff_pow 1 (-((1 : ℕ) : ℤ))
    simp only [pow_one] at h; rw [h, ite_eq_right_iff.mpr (by omega)]
  have hc1 : ‖c ((1 : ℕ) : ℤ)‖ = 4 := by
    dsimp only [c]; rw [poissonIntegralABCoeff_nat, hnorm30, hf_pos]
    simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, div_one,
      one_mul, mul_one, α, Complex.ofReal_ofNat]; norm_num
  have hcm1 : ‖c (-((1 : ℕ) : ℤ))‖ = 0 := by
    dsimp only [c]; rw [poissonIntegralABCoeff_neg _ _ _ le_rfl, hf_neg, mul_zero, norm_zero]
  have hlp : circleLpNorm f ∞ = 1 := by
    simpa only [f, pow_one] using circleLpNorm_pow 1 ENNReal.top_ne_zero
  rw [hnorm30, norm_one, cosLpConst_one le_rfl, hlp, hc1, hcm1]
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, α, β]
  norm_num
  rw [← mul_div_assoc]; norm_num
  exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])

end MonomialsAndErrata

/-! ### 4. Corollary 2: Shi--Li--Lian Harmonic Coefficient Estimates -/

section Corollary2

private lemma ordinaryHypergeometric_zero_left (b c x : ℂ) :
    ordinaryHypergeometric (0 : ℂ) b c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have h0 : (ascPochhammer ℂ n).eval (0 : ℂ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n (0 : ℂ)).mpr ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
    simp [h0]

/-- At $(\alpha, \beta) = (0, 0)$, the bilateral series `abSeries 0 0 c` reduces to the classical
harmonic power series $\sum_{m=0}^\infty c_m z^m + \sum_{m=1}^\infty c_{-m} \bar{z}^m$. -/
theorem abSeries_zero_zero_eq (c : ℤ → ℂ) (z : ℂ) :
    abSeries 0 0 c z =
      (∑' m : ℕ, c (m : ℤ) * z ^ m) +
        ∑' m : ℕ, c (-(m + 1 : ℤ)) * (star z) ^ (m + 1) := by
  rw [abSeries_def]
  exact congrArg₂ (· + ·)
    (tsum_congr fun m ↦ by rw [abModePos_def, neg_zero, ordinaryHypergeometric_zero_left, one_mul])
    (tsum_congr fun m ↦ by rw [abModeNeg_def, neg_zero, ordinaryHypergeometric_zero_left, one_mul])

private def harmonicCoeffSeq (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then a m.natAbs else star (b m.natAbs)

private lemma harmonicCoeffSeq_nat (a b : ℕ → ℂ) (m : ℕ) :
    harmonicCoeffSeq a b (m : ℤ) = a m := by
  rw [harmonicCoeffSeq, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg m) h,
    Int.natAbs_natCast]

private lemma harmonicCoeffSeq_neg (a b : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    harmonicCoeffSeq a b (-(m : ℤ)) = star (b m) := by
  rw [harmonicCoeffSeq, ite_eq_right_iff.mpr (by omega), Int.natAbs_neg, Int.natAbs_natCast]

private lemma eqOn_abSeries_harmonicCoeffSeq {F : ℂ → ℂ} {a b : ℕ → ℂ}
    (heq : Set.EqOn (poissonIntegralAB 0 0 F)
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn (poissonIntegralAB 0 0 F) (abSeries 0 0 (harmonicCoeffSeq a b))
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [heq hz, abSeries_zero_zero_eq]
  exact congrArg₂ (· + ·) (tsum_congr fun m ↦ by rw [harmonicCoeffSeq_nat])
    (tsum_congr fun m ↦ by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl,
        harmonicCoeffSeq_neg a b (Nat.succ_le_succ (Nat.zero_le m))])

private lemma exists_bound_of_tendsto_zero {u : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m)
    (ht : Tendsto u atTop (𝓝 0)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, u m ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  refine ⟨max 1 (∑ j ∈ Finset.range N, u j), zero_le_one.trans (le_max_left _ _), fun m ↦ ?_⟩
  rcases le_or_gt N m with hm | hm
  · have hlt := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu m)] at hlt
    exact hlt.le.trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_range.mpr hm)).trans
      (le_max_right _ _)

private lemma hasUnitConvergenceRadius_harmonicCoeffSeq {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1))) :
    HasUnitConvergenceRadius (harmonicCoeffSeq a b) := by
  refine HasUnitConvergenceRadius.of_mul_geom_le fun R hR ↦ ?_
  have hR_mem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR.1.le]; exact hR.2
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_of_tendsto_zero
    (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR.1.le m)) (by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
        norm_zero] using (ha (R : ℂ) hR_mem).tendsto_atTop_zero.norm)
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_of_tendsto_zero
    (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR.1.le (m + 1))) (by
      simpa only [norm_mul, norm_pow, norm_star, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
        norm_zero] using (hb (R : ℂ) hR_mem).tendsto_atTop_zero.norm)
  refine ⟨max M₁ M₂, hM₁0.trans (le_max_left _ _), fun m ↦ ⟨?_, ?_⟩⟩
  · rw [harmonicCoeffSeq_nat]; exact (hM₁ m).trans (le_max_left _ _)
  · cases m with
    | zero =>
      rw [Nat.cast_zero, neg_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, harmonicCoeffSeq_nat]
      exact (hM₁ 0).trans (le_max_left _ _)
    | succ m =>
      rw [harmonicCoeffSeq_neg a b (Nat.succ_le_succ (Nat.zero_le m)), norm_star]
      exact (hM₂ m).trans (le_max_right _ _)

private lemma poissonIntegralABCoeff_zero_zero (f : ℂ → ℂ) (m : ℤ) :
    poissonIntegralABCoeff 0 0 f m = circleFourierCoeff f m := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [poissonIntegralABCoeff_nat, poissonNormConst_zero_zero, zero_add, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul, one_mul]
  · have hn : 1 ≤ m.natAbs := by omega
    rw [show m = -(m.natAbs : ℤ) by omega, poissonIntegralABCoeff_neg 0 0 f hn,
      poissonNormConst_zero_zero, zero_add, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr m.natAbs.factorial_ne_zero), one_mul, one_mul]

/-- Exact evaluation of the classical harmonic Poisson integral on monomial boundary data
$F(\zeta) = \zeta^n$: $K_{0,0}[\zeta^n](z) = z^n$ on $\mathbb{D}$. -/
theorem poissonIntegralAB_zero_zero_pow (n : ℕ) :
    Set.EqOn (poissonIntegralAB 0 0 (fun ζ : ℂ ↦ ζ ^ n)) (fun z ↦ z ^ n)
      (Metric.ball (0 : ℂ) 1) := by
  have hf1 : MemCircleLp (fun ζ : ℂ ↦ ζ ^ n) 1 :=
    MemCircleLp.continuousOn_sphere (continuous_pow n).continuousOn 1
  intro z hz
  rw [poissonIntegralAB_eqOn_abSeries 0 0 hf1 hz, abSeries_zero_zero_eq]
  simp_rw [poissonIntegralABCoeff_zero_zero, circleFourierCoeff_pow]
  rw [tsum_eq_single n (fun m hm ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Nat.cast_inj.mp h) hm, zero_mul]),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
  have hneg : ∀ m : ℕ,
      (if (-(m + 1 : ℤ)) = (n : ℤ) then (1 : ℂ) else 0) * (star z) ^ (m + 1) = 0 := fun m ↦ by
    rw [ite_eq_right_iff.mpr (by omega), zero_mul]
  simp_rw [hneg, tsum_zero, add_zero]

/-- Exact evaluation of the classical harmonic Poisson integral on conjugate-monomial boundary data
$F(\zeta) = \bar{\zeta}^n$: $K_{0,0}[\bar{\zeta}^n](z) = \bar{z}^n$ on $\mathbb{D}$. -/
theorem poissonIntegralAB_zero_zero_star_pow (n : ℕ) :
    Set.EqOn (poissonIntegralAB 0 0 (fun ζ : ℂ ↦ (star ζ) ^ n)) (fun z ↦ (star z) ^ n)
      (Metric.ball (0 : ℂ) 1) := by
  have hf1 : MemCircleLp (fun ζ : ℂ ↦ (star ζ) ^ n) 1 :=
    MemCircleLp.continuousOn_sphere (continuous_star.pow n).continuousOn 1
  intro z hz
  rw [poissonIntegralAB_eqOn_abSeries 0 0 hf1 hz, abSeries_zero_zero_eq]
  simp_rw [poissonIntegralABCoeff_zero_zero, circleFourierCoeff_star_pow]
  cases n with
  | zero =>
    rw [tsum_eq_single 0 (fun m hm ↦ by rw [ite_eq_right_iff.mpr (by omega), zero_mul]),
      ite_eq_left_iff.mpr (by omega), one_mul, pow_zero, pow_zero]
    have hneg : ∀ m : ℕ,
        (if (-(m + 1 : ℤ)) = -((0 : ℕ) : ℤ) then (1 : ℂ) else 0) * (star z) ^ (m + 1) = 0 :=
      fun m ↦ by rw [ite_eq_right_iff.mpr (by omega), zero_mul]
    simp_rw [hneg, tsum_zero, add_zero]
  | succ n =>
    have hpos : ∀ m : ℕ,
        (if (m : ℤ) = -((n + 1 : ℕ) : ℤ) then (1 : ℂ) else 0) * z ^ m = 0 := fun m ↦ by
      rw [ite_eq_right_iff.mpr (by omega), zero_mul]
    simp_rw [hpos, tsum_zero, zero_add]
    rw [tsum_eq_single n (fun m hm ↦ by rw [ite_eq_right_iff.mpr (by omega), zero_mul]),
      ite_eq_left_iff.mpr (by omega), one_mul]

/-- Individual coefficient bounds for classical harmonic Poisson integrals (Shi--Li--Lian): for
$F \in L^p(\mathbb{T})$ ($1 \le p \le \infty$) and a harmonic series
$f(z) = \sum_{m=0}^\infty a_m z^m + \sum_{m=1}^\infty \bar{b}_m \bar{z}^m$ agreeing with
$K_{0,0}[F]$ on $\mathbb{D}$, both $|a_n|$ and $|b_n|$ are bounded by $\|F\|_{L^p(\mathbb{T})}$
for every $n \ge 1$. -/
theorem harmonic_coeff_le {F : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hF : MemCircleLp F p)
    {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1)))
    (heq : Set.EqOn (poissonIntegralAB 0 0 F)
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ circleLpNorm F p ∧ ‖b n‖ ≤ circleLpNorm F p := by
  have hc := hasUnitConvergenceRadius_harmonicCoeffSeq ha hb
  have hpoch : (ascPochhammer ℂ n).eval (0 + 1) = (n ! : ℂ) := by
    rw [zero_add, ascPochhammer_eval_one]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  constructor
  · have h := norm_coeff_pos_le hp hF hc (eqOn_abSeries_harmonicCoeffSeq heq) n
    rwa [harmonicCoeffSeq_nat, poissonNormConst_zero_zero, norm_one, hpoch, Complex.norm_natCast,
      div_self hn_ne, one_mul, one_mul] at h
  · have h := norm_coeff_neg_le hp hF hc (eqOn_abSeries_harmonicCoeffSeq heq) hn
    rwa [harmonicCoeffSeq_neg a b hn, norm_star, poissonNormConst_zero_zero, norm_one, hpoch,
      Complex.norm_natCast, div_self hn_ne, one_mul, one_mul] at h

/-- Sharpness of the analytic harmonic coefficient bound: for $F(\zeta) = \zeta^n$ and
$1 \le p \le \infty$, equality $|a_n| = \|F\|_{L^p(\mathbb{T})}$ holds. -/
theorem harmonic_coeff_pos_eq_of_monomial {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1)))
    (heq : Set.EqOn (poissonIntegralAB 0 0 (fun ζ : ℂ ↦ ζ ^ n))
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1)) :
    ‖a n‖ = circleLpNorm (fun ζ : ℂ ↦ ζ ^ n) p := by
  have hf1 : MemCircleLp (fun ζ : ℂ ↦ ζ ^ n) 1 :=
    MemCircleLp.continuousOn_sphere (continuous_pow n).continuousOn 1
  have hseq := congrFun (abSeries_coeff_eq_poissonIntegralABCoeff hf1
    (hasUnitConvergenceRadius_harmonicCoeffSeq ha hb) (eqOn_abSeries_harmonicCoeffSeq heq)) (n : ℤ)
  rw [harmonicCoeffSeq_nat, poissonIntegralABCoeff_zero_zero, circleFourierCoeff_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hseq
  rw [hseq, norm_one, circleLpNorm_pow n (zero_lt_one.trans_le hp).ne']

/-- Sharpness of the antianalytic harmonic coefficient bound: for $F(\zeta) = \bar{\zeta}^n$
($n \ge 1$) and $1 \le p \le \infty$, equality $|b_n| = \|F\|_{L^p(\mathbb{T})}$ holds. -/
theorem harmonic_coeff_neg_eq_of_conj_monomial {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1)))
    (heq : Set.EqOn (poissonIntegralAB 0 0 (fun ζ : ℂ ↦ (star ζ) ^ n))
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1)) :
    ‖b n‖ = circleLpNorm (fun ζ : ℂ ↦ (star ζ) ^ n) p := by
  have hf1 : MemCircleLp (fun ζ : ℂ ↦ (star ζ) ^ n) 1 :=
    MemCircleLp.continuousOn_sphere (continuous_star.pow n).continuousOn 1
  have hseq := congrFun (abSeries_coeff_eq_poissonIntegralABCoeff hf1
    (hasUnitConvergenceRadius_harmonicCoeffSeq ha hb)
    (eqOn_abSeries_harmonicCoeffSeq heq)) (-(n : ℤ))
  rw [harmonicCoeffSeq_neg a b hn, poissonIntegralABCoeff_zero_zero, circleFourierCoeff_star_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hseq
  rw [← norm_star, hseq, norm_one, circleLpNorm_star_pow n (zero_lt_one.trans_le hp).ne']

/-- Coefficient sum estimate for classical harmonic Poisson integrals (Shi--Li--Lian): for Hölder
conjugate exponents $p, q \in [1, \infty]$, $F \in L^p(\mathbb{T})$, and $n \ge 1$,
$|a_n| + |b_n| \le 2 C_q \|F\|_{L^p(\mathbb{T})}$ (where $C_q = \mathrm{cosLpConst}\,n\,q \le 1$
by `cosLpConst_le_one`). -/
theorem harmonic_coeff_sum_le {F : ℂ → ℂ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hF : MemCircleLp F p) {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1)))
    (heq : Set.EqOn (poissonIntegralAB 0 0 F)
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ 2 * cosLpConst n q * circleLpNorm F p := by
  have hpoch : (ascPochhammer ℂ n).eval (0 + 1) = (n ! : ℂ) := by
    rw [zero_add, ascPochhammer_eval_one]
  have hpoch_ne : (ascPochhammer ℂ n).eval (0 + 1) ≠ 0 := by
    rw [hpoch]; exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h := weighted_coeff_sum_le hpq hF (hasUnitConvergenceRadius_harmonicCoeffSeq ha hb)
    (eqOn_abSeries_harmonicCoeffSeq heq) hn hpoch_ne hpoch_ne
  rwa [harmonicCoeffSeq_nat, harmonicCoeffSeq_neg a b hn, norm_star, poissonNormConst_zero_zero,
    norm_one, mul_one, hpoch, Complex.norm_natCast,
    div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul, one_mul] at h

/-- Bounded boundary data case ($p = \infty$) of the classical harmonic coefficient sum estimate:
$|a_n| + |b_n| \le \frac{4}{\pi} \|F\|_\infty$ for every $n \ge 1$. -/
theorem harmonic_coeff_sum_top_le {F : ℂ → ℂ} (hF : MemCircleLp F ∞) {a b : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun m : ℕ ↦ a m * z ^ m))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable (fun m : ℕ ↦ star (b (m + 1)) * (star z) ^ (m + 1)))
    (heq : Set.EqOn (poissonIntegralAB 0 0 F)
      (fun z ↦ (∑' m : ℕ, a m * z ^ m) + ∑' m : ℕ, star (b (m + 1)) * (star z) ^ (m + 1))
      (Metric.ball (0 : ℂ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ (4 / Real.pi) * circleLpNorm F ∞ := by
  have h := coeff_sum_zero_zero_top_le hF (hasUnitConvergenceRadius_harmonicCoeffSeq ha hb)
    (eqOn_abSeries_harmonicCoeffSeq heq) hn
  rwa [harmonicCoeffSeq_nat, harmonicCoeffSeq_neg a b hn, norm_star] at h

end Corollary2

end Papers.arxiv_2603_11449
