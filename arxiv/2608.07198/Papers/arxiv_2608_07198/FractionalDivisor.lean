module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2608_07198.DivisorTools

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Divisor Functions, Newton's Binomial Series, and Exponential Sums

This module formalizes the binomial coefficients $g_k(z)$, Newton's binomial series
$F_\beta(t) = (1 - t)^{-\beta}$ on the open unit disc, the generalized divisor functions $d_z$,
their Dirichlet convolution group law and modulus bounds, and the exponential sum
$S_z(x, \alpha) = \sum_{n \le x} d_z(n)\,e(n\alpha)$ together with its Parseval identity,
following Nicolas Robles, "Heath-Brown identities for fractional powers of $\zeta$"
(`arXiv:2608.07198`).

## Main declarations

- `binomCoeff`, `binomCoeffC`, `binomCoeff_eq_choose_neg`: rising-factorial binomial coefficients
  $g_k(z) = \binom{-z}{k}(-1)^k$.
- `binomSeriesFun`, `differentiableOn_binomSeriesFun`, `hasSum_binomSeriesFun`,
  `summable_norm_binomSeriesFun`, `binomSeriesFun_mul`, `one_sub_mul_binomSeriesFun_one`,
  `binomCoeff_pos_and_le_one`, `abs_binomCoeff_neg_le`, `taylorCoeff_mul_eq_cauchyProduct`:
  properties of $F_\beta(t) = \exp(-\beta \mathrm{Log}(1 - t))$ and its Taylor coefficients.
- `sum_binomCoeff_mul_binomCoeff`, `sum_binomCoeffC_mul_binomCoeffC`: Vandermonde convolution.
- `generalizedDivisor`, `realGeneralizedDivisor`: multiplicative generalized divisor functions
  $d_z$, convolution group law (`generalizedDivisor_mul_generalizedDivisor`,
  `generalizedDivisor_pow_eq`, `generalizedDivisor_mul_neg`), integer specializations
  (`generalizedDivisor_zero`, `generalizedDivisor_one`, `generalizedDivisor_natCast`,
  `generalizedDivisor_neg_one`), and modulus bounds (`abs_realGeneralizedDivisor_le_one`,
  `norm_generalizedDivisor_le_one`, `realGeneralizedDivisor_pos`,
  `abs_realGeneralizedDivisor_neg_prime_pow_le`).
- `expSum`, `expSum_periodic`, `continuous_expSum`, `norm_expSum_le_of_abs_le_one`,
  `integral_norm_expSum_sq`: exponential sum $S_z(x, \alpha)$ and its Parseval identity.

## Source correspondence

`main_HB_fractional.tex` (`arXiv:2608.07198`):
- Eq. (1.1) (`eq:dz-def`), Section 2.3: `generalizedDivisor`, `realGeneralizedDivisor`,
  `expSum`, `expSum_zero_freq`, `expSum_periodic`, `continuous_expSum`,
  `norm_expSum_le_of_abs_le_one`, `integral_norm_expSum_sq`.
- Eq. (2.3) (`eq:gk-def`): `binomCoeff`, `binomCoeffC`,
  `binomCoeff_eq_choose_neg`.
- Lemma 2.7 (`lem:binom`): `binomSeriesFun`, `differentiableOn_binomSeriesFun`,
  `hasSum_binomSeriesFun`, `summable_norm_binomSeriesFun`, `binomSeriesFun_mul`,
  `one_sub_mul_binomSeriesFun_one`, `binomCoeff_pos_and_le_one`, `abs_binomCoeff_neg_le`,
  `taylorCoeff_mul_eq_cauchyProduct`.
- Lemma 2.8 (`lem:dz`): `generalizedDivisor_mul_generalizedDivisor`,
  `generalizedDivisor_mul_generalizedDivisorC`, `realGeneralizedDivisor_mul_realGeneralizedDivisor`,
  `generalizedDivisor_zero`, `generalizedDivisor_one`, `generalizedDivisor_natCast`,
  `generalizedDivisor_neg_one`, `generalizedDivisor_pow_eq`, `generalizedDivisor_mul_neg`,
  `abs_realGeneralizedDivisor_le_one`, `norm_generalizedDivisor_le_one`,
  `realGeneralizedDivisor_pos`, `abs_realGeneralizedDivisor_neg_prime_pow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07198

open Finset Filter
open scoped Topology

/-! ### Rising-factorial binomial coefficients $g_k$ -/

/-- Real rising-factorial binomial coefficient
$g_k(\beta) = \beta(\beta+1)\cdots(\beta+k-1)/k!$. -/
noncomputable abbrev binomCoeff (k : ℕ) (β : ℝ) : ℝ :=
  Ring.multichoose β k

/-- Complex rising-factorial binomial coefficient
$g_k(z) = z(z+1)\cdots(z+k-1)/k!$. -/
noncomputable abbrev binomCoeffC (k : ℕ) (z : ℂ) : ℂ :=
  Ring.multichoose z k

private lemma multichoose_eq_prod_div_factorial {K : Type*} [Field K] [CharZero K]
    (z : K) (k : ℕ) :
    Ring.multichoose z k = (∏ j ∈ Finset.range k, (z + (j : K))) / (k.factorial : K) := by
  have heval : (ascPochhammer K k).eval z = ∏ j ∈ Finset.range k, (z + (j : K)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, heval] at hfac
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr
    (by rw [mul_comm]; exact hfac)

/-- Product-over-factorial formula for `binomCoeff`. -/
theorem binomCoeff_def (k : ℕ) (β : ℝ) :
    binomCoeff k β = (∏ j ∈ Finset.range k, (β + (j : ℝ))) / (k.factorial : ℝ) :=
  multichoose_eq_prod_div_factorial β k

/-- Product-over-factorial formula for `binomCoeffC`. -/
theorem binomCoeffC_def (k : ℕ) (z : ℂ) :
    binomCoeffC k z = (∏ j ∈ Finset.range k, (z + (j : ℂ))) / (k.factorial : ℂ) :=
  multichoose_eq_prod_div_factorial z k

/-- Value $g_0(\beta) = 1$. -/
theorem binomCoeff_zero (β : ℝ) : binomCoeff 0 β = 1 :=
  Ring.multichoose_zero_right β

/-- Value $g_1(\beta) = \beta$. -/
theorem binomCoeff_one (β : ℝ) : binomCoeff 1 β = β :=
  Ring.multichoose_one_right β

/-- Recurrence $g_{k+1}(\beta) = g_k(\beta)\cdot (\beta + k)/(k + 1)$. -/
theorem binomCoeff_succ (k : ℕ) (β : ℝ) :
    binomCoeff (k + 1) β = binomCoeff k β * (β + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  rw [binomCoeff_def, binomCoeff_def, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div, mul_comm ((k.factorial : ℝ))]

/-- Value $g_0(z) = 1$. -/
theorem binomCoeffC_zero (z : ℂ) : binomCoeffC 0 z = 1 :=
  Ring.multichoose_zero_right z

/-- Value $g_1(z) = z$. -/
theorem binomCoeffC_one (z : ℂ) : binomCoeffC 1 z = z :=
  Ring.multichoose_one_right z

/-- Complex recurrence $g_{k+1}(z) = g_k(z)\cdot (z + k)/(k + 1)$. -/
theorem binomCoeffC_succ (k : ℕ) (z : ℂ) :
    binomCoeffC (k + 1) z = binomCoeffC k z * (z + (k : ℂ)) / ((k + 1 : ℕ) : ℂ) := by
  rw [binomCoeffC_def, binomCoeffC_def, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div, mul_comm ((k.factorial : ℂ))]

/-- Coercion compatibility between `binomCoeff` and `binomCoeffC`. -/
theorem binomCoeffC_ofReal (k : ℕ) (β : ℝ) :
    binomCoeffC k (β : ℂ) = (binomCoeff k β : ℂ) :=
  (Ring.map_multichoose Complex.ofRealHom β k).symm

/-- Sign-reversed falling-factorial representation
$g_k(\beta) = (-1)^k \prod_{j=0}^{k-1}(-\beta - j)/k!$. -/
theorem binomCoeff_eq_choose_neg (k : ℕ) (β : ℝ) :
    binomCoeff k β =
      (-1 : ℝ) ^ k * ((∏ j ∈ Finset.range k, (-β - (j : ℝ))) / (k.factorial : ℝ)) := by
  rw [binomCoeff_def]
  have hprod : (∏ j ∈ Finset.range k, (-β - (j : ℝ))) =
      (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (β + (j : ℝ)) := by
    have hneg : ∀ j : ℕ, -β - (j : ℝ) = (-1 : ℝ) * (β + (j : ℝ)) := fun j ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, mul_div_assoc', ← mul_assoc, ← mul_pow]
  norm_num

/-! ### Newton's binomial series on the open unit disc -/

/-- Holomorphic binomial-series function $F_\beta(t) = \exp(-\beta \mathrm{Log}(1 - t))$ for
$\beta \in \mathbb{R}$. -/
noncomputable def binomSeriesFun (β : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (-(β : ℂ) * Complex.log (1 - t))

/-- Definitional equality for `binomSeriesFun`. -/
theorem binomSeriesFun_def (β : ℝ) (t : ℂ) :
    binomSeriesFun β t = Complex.exp (-(β : ℂ) * Complex.log (1 - t)) := by rfl

@[simp]
theorem binomSeriesFun_zero_arg (β : ℝ) : binomSeriesFun β 0 = 1 := by simp [binomSeriesFun_def]

private noncomputable def binomSeriesFunC (z t : ℂ) : ℂ :=
  Complex.exp (-z * Complex.log (1 - t))

private lemma one_sub_mem_slitPlane {t : ℂ} (ht : ‖t‖ < 1) : 1 - t ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : t.re ≤ ‖t‖ := Complex.re_le_norm t
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_ne_zero_of_norm_lt_one {t : ℂ} (ht : ‖t‖ < 1) : 1 - t ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane ht)

private lemma binomSeriesFunC_mul (z w t : ℂ) :
    binomSeriesFunC z t * binomSeriesFunC w t = binomSeriesFunC (z + w) t := by
  simp only [binomSeriesFunC, ← Complex.exp_add]
  congr 1
  ring

private lemma hasDerivAt_binomSeriesFunC (z : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasDerivAt (binomSeriesFunC z) (z * binomSeriesFunC (z + 1) t) t := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) t := (hasDerivAt_id t).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - t)⁻¹ * (-1)) t :=
    (Complex.hasDerivAt_log (one_sub_mem_slitPlane ht)).comp t hsub
  have hexp : HasDerivAt (binomSeriesFunC z)
      (binomSeriesFunC z t * (-z * ((1 - t)⁻¹ * (-1)))) t := (hlog.const_mul (-z)).cexp
  have hinv : (1 - t)⁻¹ = binomSeriesFunC 1 t := by
    simp only [binomSeriesFunC, neg_mul, one_mul, Complex.exp_neg,
      Complex.exp_log (one_sub_ne_zero_of_norm_lt_one ht)]
  have hderiv_eq : binomSeriesFunC z t * (-z * ((1 - t)⁻¹ * (-1))) =
      z * binomSeriesFunC (z + 1) t := by
    calc
      binomSeriesFunC z t * (-z * ((1 - t)⁻¹ * (-1)))
          = z * (binomSeriesFunC z t * (1 - t)⁻¹) := by ring
      _ = z * (binomSeriesFunC z t * binomSeriesFunC 1 t) := by rw [hinv]
      _ = z * binomSeriesFunC (z + 1) t := by rw [binomSeriesFunC_mul]
  rwa [hderiv_eq] at hexp

private lemma differentiableOn_binomSeriesFunC (z : ℂ) :
    DifferentiableOn ℂ (binomSeriesFunC z) (Metric.ball 0 1) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact (hasDerivAt_binomSeriesFunC z ht).differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_binomSeriesFunC (k : ℕ) (z : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    iteratedDeriv k (binomSeriesFunC z) t =
      (∏ j ∈ Finset.range k, (z + (j : ℂ))) * binomSeriesFunC (z + (k : ℂ)) t := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (binomSeriesFunC z) =ᶠ[𝓝 t] fun w ↦ z * binomSeriesFunC (z + 1) w := by
      have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 t :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ht)
      filter_upwards [hmem] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (hasDerivAt_binomSeriesFunC z hw).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq k hev,
      iteratedDeriv_const_mul_field z (binomSeriesFunC (z + 1)), ih (z + 1)]
    have hprod : z * (∏ j ∈ Finset.range k, (z + 1 + (j : ℂ))) =
        ∏ j ∈ Finset.range (k + 1), (z + (j : ℂ)) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    calc
      z * ((∏ j ∈ Finset.range k, (z + 1 + (j : ℂ))) * binomSeriesFunC (z + 1 + (k : ℂ)) t)
          = (z * ∏ j ∈ Finset.range k, (z + 1 + (j : ℂ))) *
              binomSeriesFunC (z + 1 + (k : ℂ)) t := by ring
      _ = (∏ j ∈ Finset.range (k + 1), (z + (j : ℂ))) *
            binomSeriesFunC (z + ((k + 1 : ℕ) : ℂ)) t := by
        rw [hprod]; congr 2; push_cast; ring

private lemma iteratedDeriv_binomSeriesFunC_zero_div (k : ℕ) (z : ℂ) :
    iteratedDeriv k (binomSeriesFunC z) 0 / (k.factorial : ℂ) = binomCoeffC k z := by
  rw [iteratedDeriv_binomSeriesFunC k z (t := 0) (by simp)]
  simp [binomSeriesFunC, binomCoeffC_def]

/-- Holomorphicity of $F_\beta$ on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_binomSeriesFun (β : ℝ) :
    DifferentiableOn ℂ (binomSeriesFun β) (Metric.ball 0 1) :=
  differentiableOn_binomSeriesFunC (β : ℂ)

/-- Taylor expansion $F_\beta(t) = \sum_{k=0}^{\infty} g_k(\beta)\,t^k$ on the open unit disc
$|t| < 1$. -/
theorem hasSum_binomSeriesFun (β : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ (binomCoeff k β : ℂ) * t ^ k) (binomSeriesFun β t) := by
  have ht_ball : t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  refine (Complex.hasSum_taylorSeries_on_ball (differentiableOn_binomSeriesFun β) ht_ball).congr_fun
    fun k ↦ ?_
  have hfun : binomSeriesFun β = binomSeriesFunC (β : ℂ) := funext fun _ ↦ rfl
  have hiter : iteratedDeriv k (binomSeriesFun β) 0 / (k.factorial : ℂ) = (binomCoeff k β : ℂ) := by
    rw [hfun, iteratedDeriv_binomSeriesFunC_zero_div, binomCoeffC_ofReal]
  simp only [sub_zero, smul_eq_mul]
  rw [← hiter, div_eq_inv_mul]
  ring

/-- Absolute convergence of the Newton binomial series $\sum_{k=0}^\infty |g_k(\beta)\,t^k|$ for
$|t| < 1$. -/
theorem summable_norm_binomSeriesFun (β : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(binomCoeff k β : ℂ) * t ^ k‖) := by
  obtain ⟨r, htr, hr1⟩ := exists_between ht
  have hr_pos : 0 < r := (norm_nonneg t).trans_lt htr
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr1
  have htend : Tendsto (fun k : ℕ ↦ ‖(binomCoeff k β : ℂ) * (r : ℂ) ^ k‖) atTop (𝓝 0) :=
    (hasSum_binomSeriesFun β hr_norm).summable.tendsto_atTop_zero.norm.trans (by simp)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (eventually_le_nhds zero_lt_one))
  have hratio_nonneg : 0 ≤ ‖t‖ / r := div_nonneg (norm_nonneg t) hr_pos.le
  have hgeom : Summable (fun k : ℕ ↦ (‖t‖ / r) ^ k) :=
    summable_geometric_of_lt_one hratio_nonneg ((div_lt_one hr_pos).mpr htr)
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff K).mpr hgeom)
  have hk := hK (k + K) (Nat.le_add_left K k)
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr_pos.le] at hk
  rw [norm_mul, norm_pow, Complex.norm_real]
  calc
    ‖binomCoeff (k + K) β‖ * ‖t‖ ^ (k + K)
        = (‖binomCoeff (k + K) β‖ * r ^ (k + K)) * (‖t‖ / r) ^ (k + K) := by
      rw [div_pow]; field_simp [hr_pos.ne']
    _ ≤ 1 * (‖t‖ / r) ^ (k + K) :=
      mul_le_mul_of_nonneg_right hk (pow_nonneg hratio_nonneg _)
    _ = (‖t‖ / r) ^ (k + K) := one_mul _

/-- Multiplicative law $F_\beta(t)\,F_\gamma(t) = F_{\beta+\gamma}(t)$. -/
theorem binomSeriesFun_mul (β γ : ℝ) (t : ℂ) :
    binomSeriesFun β t * binomSeriesFun γ t = binomSeriesFun (β + γ) t := by
  simpa [binomSeriesFun_def, binomSeriesFunC] using binomSeriesFunC_mul (β : ℂ) (γ : ℂ) t

/-- Inversion identity $(1 - t)\,F_1(t) = 1$ for $|t| < 1$. -/
theorem one_sub_mul_binomSeriesFun_one {t : ℂ} (ht : ‖t‖ < 1) :
    (1 - t) * binomSeriesFun 1 t = 1 := by
  have hne : 1 - t ≠ 0 := one_sub_ne_zero_of_norm_lt_one ht
  rw [binomSeriesFun_def]
  simp only [Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg, Complex.exp_log hne]
  exact mul_inv_cancel₀ hne

/-- Positivity and unit bound $0 < g_k(\beta) \le 1$ for $0 < \beta \le 1$ and $k \ge 0$. -/
theorem binomCoeff_pos_and_le_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (k : ℕ) :
    0 < binomCoeff k β ∧ binomCoeff k β ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomCoeff_succ]
    have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hnum_pos : 0 < β + (k : ℝ) := by positivity
    have hnum_le : β + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨div_pos (mul_pos ih.1 hnum_pos) hden_pos, (div_le_one hden_pos).mpr ?_⟩
    calc
      binomCoeff k β * (β + (k : ℝ)) ≤ 1 * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul ih.2 hnum_le hnum_pos.le zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) := one_mul _

/-- Upper bound $|g_k(-\beta)| \le \beta / k$ for $0 < \beta \le 1$ and $k \ge 1$. -/
theorem abs_binomCoeff_neg_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    |binomCoeff k (-β)| ≤ β / (k : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => simp [abs_of_pos hβ₀]
  | succ r ih =>
    rw [binomCoeff_succ, abs_div, abs_mul]
    have hden_pos : (0 : ℝ) < ((r + 1 + 1 : ℕ) : ℝ) := by positivity
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hfac_nonneg : 0 ≤ -β + ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hfac_le : -β + ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by linarith
    rw [abs_of_pos hden_pos, abs_of_nonneg hfac_nonneg]
    calc
      |binomCoeff (r + 1) (-β)| * (-β + ((r + 1 : ℕ) : ℝ)) / ((r + 1 + 1 : ℕ) : ℝ)
          ≤ (β / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) / ((r + 1 + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul ih hfac_le hfac_nonneg (div_nonneg hβ₀.le hr1_pos.le)) hden_pos.le
      _ = β / ((r + 1 + 1 : ℕ) : ℝ) := by rw [div_mul_cancel₀ _ hr1_pos.ne']

/-- Unit upper bound $|g_k(-\beta)| \le 1$ for $0 < \beta \le 1$ and all $k \ge 0$. -/
theorem abs_binomCoeff_neg_le_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (k : ℕ) :
    |binomCoeff k (-β)| ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (abs_binomCoeff_neg_le hβ₀ hβ₁ hk1).trans ((div_le_one (by linarith)).mpr (hβ₁.trans hkR))

/-- Cauchy-product formula for Taylor coefficients of a product of holomorphic functions on the
open unit disc. -/
theorem taylorCoeff_mul_eq_cauchyProduct {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    iteratedDeriv k (f * g) 0 / (k.factorial : ℂ) =
      ∑ i ∈ Finset.range (k + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (k - i) g 0 / ((k - i).factorial : ℂ)) := by
  have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds (by simp)
  have hf_cd : ContDiffAt ℂ k f 0 :=
    ((hf.contDiffOn Metric.isOpen_ball).contDiffAt hmem).of_le le_top
  have hg_cd : ContDiffAt ℂ k g 0 :=
    ((hg.contDiffOn Metric.isOpen_ball).contDiffAt hmem).of_le le_top
  rw [iteratedDeriv_mul hf_cd hg_cd, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hifac : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hkifac : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hifac, hkifac, hkfac]
  rw [← hchoose]
  ring

/-- Complex Vandermonde convolution identity
$\sum_{i=0}^k g_i(z)\,g_{k-i}(w) = g_k(z + w)$. -/
theorem sum_binomCoeffC_mul_binomCoeffC (z w : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), binomCoeffC i z * binomCoeffC (k - i) w =
      binomCoeffC k (z + w) := by
  rw [binomCoeffC, Ring.add_multichoose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ binomCoeffC i z * binomCoeffC j w)]

/-- Real Vandermonde convolution identity
$\sum_{i=0}^k g_i(\beta)\,g_{k-i}(\gamma) = g_k(\beta + \gamma)$. -/
theorem sum_binomCoeff_mul_binomCoeff (β γ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), binomCoeff i β * binomCoeff (k - i) γ =
      binomCoeff k (β + γ) := by
  rw [binomCoeff, Ring.add_multichoose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ binomCoeff i β * binomCoeff j γ)]

/-! ### Generalized divisor functions $d_z$ -/

/-- Complex-valued generalized divisor function $d_z$, the multiplicative arithmetic function
defined on prime powers by $d_z(p^k) = g_k(z)$. -/
noncomputable abbrev generalizedDivisor (z : ℂ) : ArithmeticFunction ℂ :=
  ArithmeticFunction.divisorPow z

/-- Real-valued generalized divisor function $d_z$ for $z \in \mathbb{R}$, defined on prime powers
by $d_z(p^k) = g_k(z)$. -/
noncomputable abbrev realGeneralizedDivisor (z : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.divisorPow z

/-- Definitional equality for `generalizedDivisor`. -/
theorem generalizedDivisor_def (z : ℂ) (n : ℕ) :
    generalizedDivisor z n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, binomCoeffC (n.factorization p) z :=
  ArithmeticFunction.divisorPow_def z n

/-- Definitional equality for `realGeneralizedDivisor`. -/
theorem realGeneralizedDivisor_def (z : ℝ) (n : ℕ) :
    realGeneralizedDivisor z n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, binomCoeff (n.factorization p) z :=
  ArithmeticFunction.divisorPow_def z n

/-- Evaluation $d_z(1) = 1$ for complex $z$. -/
theorem generalizedDivisor_apply_one (z : ℂ) : generalizedDivisor z 1 = 1 :=
  ArithmeticFunction.divisorPow_one z

/-- Evaluation $d_z(1) = 1$ for real $z$. -/
theorem realGeneralizedDivisor_apply_one (z : ℝ) : realGeneralizedDivisor z 1 = 1 :=
  ArithmeticFunction.divisorPow_one z

/-- Coercion compatibility $d_z(n) = (d_z^{\mathbb{R}}(n) : \mathbb{C})$ for $z \in \mathbb{R}$. -/
theorem generalizedDivisor_ofReal (z : ℝ) (n : ℕ) :
    generalizedDivisor (z : ℂ) n = (realGeneralizedDivisor z n : ℂ) :=
  (ArithmeticFunction.ofReal_divisorPow z n).symm

/-- Prime-power evaluation $d_z(p^k) = g_k(z)$ for complex $z$. -/
theorem generalizedDivisor_prime_pow (z : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    generalizedDivisor z (p ^ k) = binomCoeffC k z :=
  ArithmeticFunction.divisorPow_prime_pow z hp k

/-- Prime-power evaluation $d_z(p^k) = g_k(z)$ for real $z$. -/
theorem realGeneralizedDivisor_prime_pow (z : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    realGeneralizedDivisor z (p ^ k) = binomCoeff k z :=
  ArithmeticFunction.divisorPow_prime_pow z hp k

/-- Multiplicativity of `generalizedDivisor z` for every $z \in \mathbb{C}$. -/
theorem generalizedDivisor_isMultiplicative (z : ℂ) :
    (generalizedDivisor z).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_divisorPow z

/-- Multiplicativity of `realGeneralizedDivisor z` for every $z \in \mathbb{R}$. -/
theorem realGeneralizedDivisor_isMultiplicative (z : ℝ) :
    (realGeneralizedDivisor z).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_divisorPow z

/-! ### Convolution group law and modulus bounds for $d_z$ -/

/-- Complex Dirichlet convolution group law $d_z * d_w = d_{z+w}$. -/
theorem generalizedDivisor_mul_generalizedDivisorC (z w : ℂ) :
    generalizedDivisor z * generalizedDivisor w = generalizedDivisor (z + w) :=
  ArithmeticFunction.divisorPow_mul z w

/-- Real-parameter complex Dirichlet convolution law $d_\beta * d_\gamma = d_{\beta+\gamma}$. -/
theorem generalizedDivisor_mul_generalizedDivisor (β γ : ℝ) :
    generalizedDivisor (β : ℂ) * generalizedDivisor (γ : ℂ) =
      generalizedDivisor ((β + γ : ℝ) : ℂ) := by
  rw [ArithmeticFunction.divisorPow_mul, Complex.ofReal_add]

/-- Real-valued Dirichlet convolution law $d_\beta * d_\gamma = d_{\beta+\gamma}$. -/
theorem realGeneralizedDivisor_mul_realGeneralizedDivisor (β γ : ℝ) :
    realGeneralizedDivisor β * realGeneralizedDivisor γ = realGeneralizedDivisor (β + γ) :=
  ArithmeticFunction.divisorPow_mul β γ

/-- Order-zero specialization $d_0 = \delta$. -/
theorem generalizedDivisor_zero : generalizedDivisor 0 = 1 :=
  ArithmeticFunction.divisorPow_zero_left

/-- Order-one specialization $d_1 = \zeta$. -/
theorem generalizedDivisor_one :
    generalizedDivisor 1 = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) :=
  ArithmeticFunction.divisorPow_one_left

/-- Natural-number specialization $d_m = \tau_m$ for every $m \in \mathbb{N}$. -/
theorem generalizedDivisor_natCast (m : ℕ) :
    generalizedDivisor (m : ℂ) = (tauFunc m : ArithmeticFunction ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← generalizedDivisor_mul_generalizedDivisorC, ih, generalizedDivisor_one,
      tauFunc_succ, mul_comm, ArithmeticFunction.natCoe_mul]

/-- Pointwise natural-number specialization $d_m(n) = \tau_m(n)$. -/
theorem generalizedDivisor_natCast_apply (m n : ℕ) :
    generalizedDivisor (m : ℂ) n = (tauFunc m n : ℂ) := by
  rw [generalizedDivisor_natCast, ArithmeticFunction.natCoe_apply]

/-- Order-minus-one specialization $d_{-1} = \mu$. -/
theorem generalizedDivisor_neg_one :
    generalizedDivisor (-1) = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) :=
  ArithmeticFunction.divisorPow_neg_one_left

/-- Complex convolution-power identity $d_z^{*b} = d_{bz}$. -/
theorem generalizedDivisor_pow_eqC (z : ℂ) (b : ℕ) :
    generalizedDivisor z ^ b = generalizedDivisor ((b : ℂ) * z) := by
  rw [ArithmeticFunction.divisorPow_pow, nsmul_eq_mul]

/-- Real-parameter convolution-power identity $d_\beta^{*b} = d_{b\beta}$. -/
theorem generalizedDivisor_pow_eq (β : ℝ) (b : ℕ) :
    generalizedDivisor (β : ℂ) ^ b = generalizedDivisor (((b : ℝ) * β : ℝ) : ℂ) := by
  rw [generalizedDivisor_pow_eqC]; push_cast; rfl

/-- Complex convolution-inverse identity $d_z * d_{-z} = \delta$. -/
theorem generalizedDivisor_mul_negC (z : ℂ) :
    generalizedDivisor z * generalizedDivisor (-z) = 1 := by
  rw [ArithmeticFunction.divisorPow_mul, add_neg_cancel, ArithmeticFunction.divisorPow_zero_left]

/-- Real-parameter convolution-inverse identity $d_\beta * d_{-\beta} = \delta$. -/
theorem generalizedDivisor_mul_neg (β : ℝ) :
    generalizedDivisor (β : ℂ) * generalizedDivisor ((-β : ℝ) : ℂ) = 1 := by
  rw [Complex.ofReal_neg, generalizedDivisor_mul_negC]

private lemma abs_binomCoeff_le_one_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) (k : ℕ) :
    |binomCoeff k z| ≤ 1 := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have hle1 : -z ≤ 1 := by rwa [abs_of_neg hneg] at hz
    simpa [neg_neg] using abs_binomCoeff_neg_le_one (neg_pos.mpr hneg) hle1 k
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [binomCoeff_def, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk))
        (by simp), zero_div, abs_zero]
      exact zero_le_one
  · have hle1 : z ≤ 1 := by rwa [abs_of_pos hpos] at hz
    have hb := binomCoeff_pos_and_le_one hpos hle1 k
    rw [abs_of_pos hb.1]; exact hb.2

/-- Unit bound $|d_z(n)| \le 1$ for real $z$ with $|z| \le 1$ and all $n \in \mathbb{N}$. -/
theorem abs_realGeneralizedDivisor_le_one {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) :
    |realGeneralizedDivisor z n| ≤ 1 := by
  rw [realGeneralizedDivisor_def]
  split_ifs with hn
  · simp
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      (fun p _ ↦ abs_binomCoeff_le_one_of_abs_le_one hz _)

/-- Complex norm bound $\|d_z(n)\| \le 1$ for real $z$ with $|z| \le 1$. -/
theorem norm_generalizedDivisor_le_one {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) :
    ‖generalizedDivisor (z : ℂ) n‖ ≤ 1 := by
  rw [generalizedDivisor_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_realGeneralizedDivisor_le_one hz n

/-- Strict positivity $d_z(n) > 0$ for $z > 0$ and $n \ge 1$. -/
theorem realGeneralizedDivisor_pos {z : ℝ} (hz₀ : 0 < z)
    {n : ℕ} (hn : 1 ≤ n) : 0 < realGeneralizedDivisor z n :=
  ArithmeticFunction.divisorPow_pos hz₀ (by omega)

/-- Prime-power decay $|d_{-z}(p^k)| \le z / k$ for $0 < z \le 1$, prime $p$, and $k \ge 1$. -/
theorem abs_realGeneralizedDivisor_neg_prime_pow_le {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    |realGeneralizedDivisor (-z) (p ^ k)| ≤ z / (k : ℝ) := by
  rw [realGeneralizedDivisor_prime_pow (-z) hp k]
  exact abs_binomCoeff_neg_le hz₀ hz₁ hk

/-! ### Exponential sum $S_z(x, \alpha)$ and Parseval identity -/

/-- The exponential sum $S_z(x, \alpha) = \sum_{1 \le n \le x} d_z(n)\,e(n\alpha)$. -/
noncomputable def expSum (z : ℂ) (x α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor z n * CircleMethod.stdExp ((n : ℝ) * α)

/-- Definitional equality for `expSum`. -/
theorem expSum_def (z : ℂ) (x α : ℝ) :
    expSum z x α =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor z n * CircleMethod.stdExp ((n : ℝ) * α) := by
  rfl

@[simp]
theorem expSum_zero_freq (z : ℂ) (x : ℝ) :
    expSum z x 0 = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor z n := by simp [expSum_def]

/-- The exponential sum $S_z(x, \alpha)$ is $1$-periodic in $\alpha$. -/
theorem expSum_periodic (z : ℂ) (x : ℝ) : Function.Periodic (expSum z x) 1 := by
  intro α
  simp only [expSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Continuity of $\alpha \mapsto S_z(x, \alpha)$. -/
@[fun_prop]
theorem continuous_expSum (z : ℂ) (x : ℝ) : Continuous (expSum z x) := by
  rw [show expSum z x = fun α ↦
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor z n * CircleMethod.stdExp ((n : ℝ) * α) from
    funext (expSum_def z x)]
  fun_prop

/-- Trivial bound $\|S_z(x, \alpha)\| \le \lfloor x \rfloor$ for real $z$ with $|z| \le 1$. -/
theorem norm_expSum_le_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) (x α : ℝ) :
    ‖expSum (z : ℂ) x α‖ ≤ (⌊x⌋₊ : ℝ) := by
  rw [expSum_def]
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ‖generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      exact norm_generalizedDivisor_le_one hz n
    _ = (⌊x⌋₊ : ℝ) := by simp

private lemma integral_stdExp_int_mul (k : ℤ) :
    (∫ α in (0 : ℝ)..1, CircleMethod.stdExp ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hfun : (fun α : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * α)) =
        fun α : ℝ ↦ Complex.exp (c * (α : ℂ)) := by
      ext α; rw [CircleMethod.stdExp_def]; congr 1; dsimp [c]; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      have harg : c = 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) := by simp [c]
      rw [harg, ← CircleMethod.stdExp_def, CircleMethod.stdExp_intCast]
    simp [h1]

/-- Parseval identity
$\int_0^1 |S_z(x, \alpha)|^2\,d\alpha = \sum_{1 \le n \le x} |d_z(n)|^2$. -/
theorem integral_norm_expSum_sq (z : ℂ) (x : ℝ) :
    ∫ α in (0 : ℝ)..1, ‖expSum z x α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖generalizedDivisor z n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hnorm_sq : ∀ α : ℝ, ((‖expSum z x α‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        generalizedDivisor z m * star (generalizedDivisor z n) *
          CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [show ((‖expSum z x α‖ ^ 2 : ℝ) : ℂ) = expSum z x α * star (expSum z x α) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
    rw [expSum_def, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : CircleMethod.stdExp ((m : ℝ) * α) * CircleMethod.stdExp (-((n : ℝ) * α)) =
        CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
      rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    rw [star_mul', CircleMethod.star_stdExp, ← hexp]
    ring
  simp_rw [hnorm_sq]
  have hint_inner : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
      IntervalIntegrable (fun α : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        generalizedDivisor z m * star (generalizedDivisor z n) *
          CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) MeasureTheory.volume 0 1 :=
    fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint_inner]
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
      (∫ α in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        generalizedDivisor z m * star (generalizedDivisor z n) *
          CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
        ((‖generalizedDivisor z m‖ ^ 2 : ℝ) : ℂ) := by
    intro m hm
    have hint_single : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        IntervalIntegrable (fun α : ℝ ↦
          generalizedDivisor z m * star (generalizedDivisor z n) *
            CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α))
          MeasureTheory.volume 0 1 :=
      fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint_single]
    have hdiag : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (∫ α in (0 : ℝ)..1,
          generalizedDivisor z m * star (generalizedDivisor z n) *
            CircleMethod.stdExp ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
          if n = m then ((‖generalizedDivisor z m‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul ((m : ℤ) - (n : ℤ))]
      by_cases hnm : n = m
      · subst hnm
        simp only [sub_self, ↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj',
          Complex.ofReal_pow]
      · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hnm, hsub_ne]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' _ _ (fun _ ↦ _), ite_eq_left hm]
  rw [Finset.sum_congr rfl hterm]
  push_cast
  rfl

end Papers.arxiv_2608_07198
