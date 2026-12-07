module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.Defs
public import Papers.arxiv_2608_07805.LogSinc

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Parity Decomposition of $T$, Approximate Eigenvector Basis, and Trace-Residual Bound

This module develops the cotangent integral representation of $F''(t) = -\frac{d^2}{dt^2}
\ln(\mathrm{sinc}\,t)$ and applies it to prove the parity-sign decomposition
$T_{\mathrm{even}} \ge 0$, $T_{\mathrm{odd}} \le 0$
(`Papers.«arxiv-2608.07805».isPositive_katoTeven`,
`Papers.«arxiv-2608.07805».katoTodd_le_zero`), the cosine Hilbert basis $(e_n)_{n \ge 0}$ of
$L^2_{\mathrm{even}}(I)$ (`Papers.«arxiv-2608.07805».evenCosBasis`) together with
$0 < \|T_{\mathrm{even}}\|$, and the abstract trace-residual operator norm bound
(`Papers.«arxiv-2608.07805».opNorm_le_of_trace_residual`).

## Main declarations

* `Papers.«arxiv-2608.07805».logSincSecondDeriv_eq_series`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_eq_integral`: cotangent partial-fraction series and
  integral representation of $F''(t)$ for $|t| < \pi$.
* `Papers.«arxiv-2608.07805».aRFun`, `Papers.«arxiv-2608.07805».bRFun`,
  `Papers.«arxiv-2608.07805».aRLp`,
  `Papers.«arxiv-2608.07805».bRLp`, `Papers.«arxiv-2608.07805».integrableOn_cosh_sq_weighted`:
  weighted
  hyperbolic profiles and Fubini integrability on $(0, \infty) \times I$.
* `Papers.«arxiv-2608.07805».inner_katoTeven_eq_integral`,
  `Papers.«arxiv-2608.07805».inner_katoTodd_eq_integral`,
  `Papers.«arxiv-2608.07805».isPositive_katoTeven`, `Papers.«arxiv-2608.07805».katoTodd_le_zero`:
  parity
  quadratic-form identities and signs $T_{\mathrm{even}} \ge 0$ and $T_{\mathrm{odd}} \le 0$.
* `Papers.«arxiv-2608.07805».evenCosBasisFun`, `Papers.«arxiv-2608.07805».evenCosBasisVec`,
  `Papers.«arxiv-2608.07805».evenCosBasis`, `Papers.«arxiv-2608.07805».norm_katoTeven_pos`: the
  cosine Hilbert
  basis of $L^2_{\mathrm{even}}(I)$ and strict positivity $\|T_{\mathrm{even}}\| > 0$.
* `Papers.«arxiv-2608.07805».opNorm_le_of_trace_residual`: abstract trace-residual operator norm
  bound
  for nonnegative trace-class operators.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* Section 2 (`\label{lem:T-parity}`, `\label{eq:fdoubleprimerepr}`):
  `logSincSecondDeriv_eq_series`, `logSincSecondDeriv_eq_integral`, `inner_katoTeven_eq_integral`,
  `inner_katoTodd_eq_integral`, `isPositive_katoTeven`, `katoTodd_le_zero`.
* Section 4 (`\label{lem:trace-residual}`, `\label{eq:trace-residual}`):
  `opNorm_le_of_trace_residual`.
* Section 4 (`\label{eq:e0-def}`, `\label{eq:en-def}`):
  `evenCosBasisFun`, `evenCosBasisVec`, `evenCosBasis`, `norm_katoTeven_pos`.

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. Cotangent series and integral representation for $F''(t)$ -/

section CotangentIntegral

private def logSincDerivTerm (n : ℕ) (t : ℝ) : ℝ :=
  (((n : ℝ) + 1) * Real.pi - t)⁻¹ - (((n : ℝ) + 1) * Real.pi + t)⁻¹

private def logSincSecondDerivTerm (n : ℕ) (t : ℝ) : ℝ :=
  (((n : ℝ) + 1) * Real.pi - t)⁻¹ ^ 2 + (((n : ℝ) + 1) * Real.pi + t)⁻¹ ^ 2

private theorem logSincDeriv_eq_tsum_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    logSincDeriv t = ∑' n : ℕ, logSincDerivTerm n t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [logSincDerivTerm]
  let x : ℂ := ((t / Real.pi : ℝ) : ℂ)
  have hx_mem : x ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]; rintro ⟨k, hk⟩
    have hk_real : (k : ℝ) = t / Real.pi := by simpa [x] using congrArg Complex.re hk
    have habs : |(k : ℝ)| < 1 := by
      rw [hk_real, abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos]; exact abs_lt.2 ht
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
    exact ht0
      ((div_eq_zero_iff.1 (by simpa [hk0] using hk_real.symm)).resolve_right Real.pi_ne_zero)
  have hcot := cot_series_rep' hx_mem
  have hx_mul : (Real.pi : ℂ) * x = (t : ℂ) := by
    dsimp only [x]; push_cast; field_simp [Real.pi_ne_zero]
  have hcot_real : Complex.cot (t : ℂ) = (((Real.tan t)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cot, Real.tan_eq_sin_div_cos, inv_div, Complex.ofReal_div,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hcot_lhs : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x =
      ((Real.pi * (Real.tan t)⁻¹ - Real.pi / t : ℝ) : ℂ) := by
    rw [hx_mul, hcot_real]; dsimp only [x]; push_cast; rw [one_div, inv_div]
  have hterm_eq (n : ℕ) : (1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1))) =
      -((Real.pi : ℂ) * (logSincDerivTerm n t : ℂ)) := by
    have hn_ge : Real.pi ≤ ((n : ℝ) + 1) * Real.pi := by
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn1 : ((n : ℝ) + 1) * Real.pi - t ≠ 0 := by linarith [ht.2]
    have hn2 : ((n : ℝ) + 1) * Real.pi + t ≠ 0 := by linarith [ht.1]
    have hreal : (t / Real.pi - ((n : ℝ) + 1))⁻¹ + (t / Real.pi + ((n : ℝ) + 1))⁻¹ =
        -Real.pi * logSincDerivTerm n t := by
      dsimp only [logSincDerivTerm]
      have hneg : (t / Real.pi - ((n : ℝ) + 1))⁻¹ =
          -Real.pi * (((n : ℝ) + 1) * Real.pi - t)⁻¹ := by
        rw [show t / Real.pi - ((n : ℝ) + 1) = -((n : ℝ) + 1 - t / Real.pi) by ring, inv_neg]
        field_simp [Real.pi_ne_zero, hn1]
      have hpos : (t / Real.pi + ((n : ℝ) + 1))⁻¹ =
          Real.pi * (((n : ℝ) + 1) * Real.pi + t)⁻¹ := by
        field_simp [Real.pi_ne_zero, hn2]; ring
      rw [hneg, hpos]; ring
    simpa only [x, one_div, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_mul, neg_mul] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simp_rw [hterm_eq, tsum_neg, tsum_mul_left, ← Complex.ofReal_tsum] at hcot
  rw [hcot_lhs] at hcot
  have hre := congrArg Complex.re hcot
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  have hdiv : Real.pi * logSincDeriv t = Real.pi * ∑' n : ℕ, logSincDerivTerm n t := by
    rw [logSincDeriv_of_ne_zero ht0]; rw [div_eq_mul_inv] at hre; linarith
  exact mul_left_cancel₀ Real.pi_ne_zero hdiv
private theorem summable_logSincSecondDerivBound (a : ℝ) :
    Summable fun n : ℕ ↦ 2 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.2 one_lt_two
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 :=
    ((summable_nat_add_iff 1).2 h0).congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one, inv_pow]
  refine (hs.mul_left (2 / (Real.pi - a) ^ 2)).congr fun n ↦ ?_
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
private theorem hasDerivAt_logSincDerivTerm (n : ℕ) {a : ℝ} (ha : a < Real.pi)
    {y : ℝ} (hy : y ∈ Set.Ioo (-a) a) :
    HasDerivAt (logSincDerivTerm n) (logSincSecondDerivTerm n y) y := by
  have hc_ge : Real.pi ≤ ((n : ℝ) + 1) * Real.pi := by
    nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsub_pos : 0 < ((n : ℝ) + 1) * Real.pi - y := by linarith [hy.2, ha]
  have hadd_pos : 0 < ((n : ℝ) + 1) * Real.pi + y := by linarith [hy.1, ha]
  have h1 : HasDerivAt (fun z : ℝ ↦ (((n : ℝ) + 1) * Real.pi - z)⁻¹)
      ((((n : ℝ) + 1) * Real.pi - y)⁻¹ ^ 2) y := by
    have hd : HasDerivAt (fun z : ℝ ↦ ((n : ℝ) + 1) * Real.pi - z) (-1) y :=
      ((hasDerivAt_id' y).const_sub (((n : ℝ) + 1) * Real.pi)).congr_deriv (by ring)
    exact (hd.inv hsub_pos.ne').congr_deriv (by field_simp [hsub_pos.ne'])
  have h2 : HasDerivAt (fun z : ℝ ↦ (((n : ℝ) + 1) * Real.pi + z)⁻¹)
      (-((((n : ℝ) + 1) * Real.pi + y)⁻¹ ^ 2)) y := by
    have hd : HasDerivAt (fun z : ℝ ↦ ((n : ℝ) + 1) * Real.pi + z) 1 y :=
      ((hasDerivAt_id' y).const_add (((n : ℝ) + 1) * Real.pi)).congr_deriv (by ring)
    exact (hd.inv hadd_pos.ne').congr_deriv (by field_simp [hadd_pos.ne'])
  exact (h1.fun_sub h2).congr_deriv (by simp [logSincSecondDerivTerm, sub_neg_eq_add])
private theorem norm_logSincSecondDerivTerm_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Real.pi)
    (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (-a) a) :
    ‖logSincSecondDerivTerm n y‖ ≤ 2 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have hpa : 0 < Real.pi - a := sub_pos.2 ha
  have hlow : ((n : ℝ) + 1) * (Real.pi - a) ≤ ((n : ℝ) + 1) * Real.pi - a := by
    nlinarith [Real.pi_pos, hpa, ha0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsub_pos : 0 < ((n : ℝ) + 1) * (Real.pi - a) := mul_pos (by positivity) hpa
  have hbound (z : ℝ) (hz : ((n : ℝ) + 1) * (Real.pi - a) ≤ z) :
      z⁻¹ ^ 2 ≤ 1 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    have hinv := inv_anti₀ hsub_pos hz
    have hinv_nn : 0 ≤ z⁻¹ := inv_nonneg.2 (hsub_pos.trans_le hz).le
    calc z⁻¹ ^ 2 ≤ (((n : ℝ) + 1) * (Real.pi - a))⁻¹ ^ 2 := by gcongr
      _ = 1 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [inv_pow, one_div]; ring_nf
  rw [Real.norm_of_nonneg (by dsimp only [logSincSecondDerivTerm]; positivity)]
  dsimp only [logSincSecondDerivTerm]
  have hsum := add_le_add (hbound (((n : ℝ) + 1) * Real.pi - y) (by linarith [hy.2]))
    (hbound (((n : ℝ) + 1) * Real.pi + y) (by linarith [hy.1]))
  linarith [show 1 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) +
    1 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) =
    2 / ((Real.pi - a) ^ 2 * ((n : ℝ) + 1) ^ 2) by ring]
private theorem summable_logSincSecondDerivTerm {t : ℝ} (ht : |t| < Real.pi) :
    Summable fun j : ℕ ↦ logSincSecondDerivTerm j t := by
  let a : ℝ := (|t| + Real.pi) / 2
  have ha0 : 0 ≤ a := by have := abs_nonneg t; dsimp only [a]; linarith [Real.pi_pos]
  have ha_lt : a < Real.pi := by dsimp only [a]; linarith
  have ht_mem : t ∈ Set.Ioo (-a) a := by rw [Set.mem_Ioo, ← abs_lt]; dsimp only [a]; linarith
  exact .of_nonneg_of_le (fun j ↦ by dsimp only [logSincSecondDerivTerm]; positivity)
    (fun j ↦ by
      have h := norm_logSincSecondDerivTerm_le ha0 ha_lt j ht_mem
      rwa [Real.norm_of_nonneg (by dsimp only [logSincSecondDerivTerm]; positivity)] at h)
    (summable_logSincSecondDerivBound a)

/-- Partial-fraction series representation of $F''(t) = -\frac{d^2}{dt^2}\ln(\mathrm{sinc}\,t)$
for $|t| < \pi$. -/
theorem logSincSecondDeriv_eq_series {t : ℝ} (ht : |t| < Real.pi) :
    logSincSecondDeriv t = ∑' j : ℕ,
      ((((j + 1 : ℕ) : ℝ) * Real.pi - t)⁻¹ ^ 2 + (((j + 1 : ℕ) : ℝ) * Real.pi + t)⁻¹ ^ 2) := by
  let a : ℝ := (|t| + Real.pi) / 2
  have ha_pos : 0 < a := by have := abs_nonneg t; dsimp only [a]; linarith [Real.pi_pos]
  have ha_lt : a < Real.pi := by dsimp only [a]; linarith
  have ht_mem_a : t ∈ Set.Ioo (-a) a := by rw [Set.mem_Ioo, ← abs_lt]; dsimp only [a]; linarith
  have hderiv_sum := hasDerivAt_tsum_of_isPreconnected (summable_logSincSecondDerivBound a)
    isOpen_Ioo isPreconnected_Ioo (fun n y hy ↦ hasDerivAt_logSincDerivTerm n ha_lt hy)
    (fun n y hy ↦ norm_logSincSecondDerivTerm_le ha_pos.le ha_lt n hy)
    ⟨neg_lt_zero.2 ha_pos, ha_pos⟩ (by simp [logSincDerivTerm, summable_zero]) ht_mem_a
  have heq : logSincDeriv =ᶠ[𝓝 t] fun y : ℝ ↦ ∑' n : ℕ, logSincDerivTerm n y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem_a] with y hy
    exact logSincDeriv_eq_tsum_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmain := (hasDerivAt_logSincDeriv (abs_lt.1 ht)).unique
    (hderiv_sum.congr_of_eventuallyEq heq)
  exact hmain.trans <| tsum_congr fun j ↦ by
    simp [logSincSecondDerivTerm, Nat.cast_add, Nat.cast_one]
private theorem integrableOn_and_integral_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-(c * r))) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(c * r)) = c⁻¹ ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ -(c * r + 1) * Real.exp (-(c * r)) / c ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt g (r * Real.exp (-(c * r))) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(c * x + 1)) (-c) r :=
      (((hasDerivAt_id' r).const_mul c).add_const (1 : ℝ)).fun_neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (-c * Real.exp (-(c * r))) r := by
      have hc_id : HasDerivAt (fun x : ℝ ↦ -(c * x)) (-c) r :=
        ((hasDerivAt_id' r).const_mul c).fun_neg.congr_deriv (by ring)
      simpa [mul_comm] using hc_id.exp
    refine ((h1.fun_mul h2).div_const (c ^ 2)).congr_deriv ?_; field_simp [hc.ne']; ring
  have htendsto : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) Filter.atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun x ↦ by simp
    have hlim : Filter.Tendsto
        (fun r : ℝ ↦ (-(c * r * Real.exp (-(c * r))) - Real.exp (-(c * r))) / c ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa using ((hpow.comp (Filter.tendsto_id.const_mul_atTop hc)).neg.sub
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop hc))).div_const (c ^ 2)
    exact hlim.congr fun r ↦ by dsimp only [g]; ring
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * Real.exp (-(c * r)) := fun r hr ↦
    mul_nonneg hr.out.le (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hderiv r) hnonneg htendsto, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r) hnonneg htendsto]
  dsimp only [g]; simp only [mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one, neg_div]
  rw [sub_neg_eq_add, zero_add, one_div, inv_pow]

private def expCoshTerm (t : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  r * Real.exp (-((((j : ℝ) + 1) * Real.pi - t) * r)) +
    r * Real.exp (-((((j : ℝ) + 1) * Real.pi + t) * r))
private theorem integrableOn_and_integral_expCoshTerm {t : ℝ} (ht : |t| < Real.pi) (j : ℕ) :
    Integrable (expCoshTerm t j) (volume.restrict (Set.Ioi 0)) ∧
      ∫ r, expCoshTerm t j r ∂(volume.restrict (Set.Ioi 0)) = logSincSecondDerivTerm j t := by
  have hc_ge : Real.pi ≤ ((j : ℝ) + 1) * Real.pi := by
    nlinarith [Real.pi_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨hi1, heq1⟩ := integrableOn_and_integral_mul_exp_neg_Ioi
    (by linarith [(abs_lt.1 ht).2] : 0 < ((j : ℝ) + 1) * Real.pi - t)
  obtain ⟨hi2, heq2⟩ := integrableOn_and_integral_mul_exp_neg_Ioi
    (by linarith [(abs_lt.1 ht).1] : 0 < ((j : ℝ) + 1) * Real.pi + t)
  have hfun : expCoshTerm t j =
      (fun r : ℝ ↦ r * Real.exp (-((((j : ℝ) + 1) * Real.pi - t) * r))) +
        fun r : ℝ ↦ r * Real.exp (-((((j : ℝ) + 1) * Real.pi + t) * r)) := rfl
  refine ⟨hfun ▸ hi1.add hi2, ?_⟩
  rw [hfun]; dsimp only [Pi.add_def]; rw [integral_add hi1 hi2, heq1, heq2, logSincSecondDerivTerm]
private theorem expCoshTerm_hasSum {t r : ℝ} (hr : 0 < r) :
    HasSum (fun j : ℕ ↦ expCoshTerm t j r)
      (2 * ((r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1))) := by
  have hq_lt : Real.exp (-(Real.pi * r)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hr))
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos _).le hq_lt
  have hterm1 (j : ℕ) : r * Real.exp (-((((j : ℝ) + 1) * Real.pi - t) * r)) =
      (r * Real.exp (r * t) * Real.exp (-(Real.pi * r))) * (Real.exp (-(Real.pi * r))) ^ j := by
    rw [← Real.exp_nat_mul]; simp_rw [mul_assoc]; rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hterm2 (j : ℕ) : r * Real.exp (-((((j : ℝ) + 1) * Real.pi + t) * r)) =
      (r * Real.exp (-(r * t)) * Real.exp (-(Real.pi * r))) * (Real.exp (-(Real.pi * r))) ^ j := by
    rw [← Real.exp_nat_mul]; simp_rw [mul_assoc]; rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hs : HasSum (fun j : ℕ ↦ expCoshTerm t j r)
      (r * Real.exp (r * t) * Real.exp (-(Real.pi * r)) * (1 - Real.exp (-(Real.pi * r)))⁻¹ +
        r * Real.exp (-(r * t)) * Real.exp (-(Real.pi * r)) *
          (1 - Real.exp (-(Real.pi * r)))⁻¹) :=
    ((hgeom.mul_left (r * Real.exp (r * t) * Real.exp (-(Real.pi * r)))).congr_fun hterm1).add
      ((hgeom.mul_left (r * Real.exp (-(r * t)) * Real.exp (-(Real.pi * r)))).congr_fun hterm2)
  have hexp_ne : Real.exp (Real.pi * r) - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr); linarith
  have hexp_id : Real.exp (-(Real.pi * r)) * (1 - Real.exp (-(Real.pi * r)))⁻¹ =
      (Real.exp (Real.pi * r) - 1)⁻¹ := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos (Real.pi * r)).ne', hexp_ne]
  have hrhs : r * Real.exp (r * t) * Real.exp (-(Real.pi * r)) * (1 - Real.exp (-(Real.pi * r)))⁻¹ +
      r * Real.exp (-(r * t)) * Real.exp (-(Real.pi * r)) * (1 - Real.exp (-(Real.pi * r)))⁻¹ =
      2 * ((r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1)) := by
    calc _ = r * (Real.exp (r * t) + Real.exp (-(r * t))) *
            (Real.exp (-(Real.pi * r)) * (1 - Real.exp (-(Real.pi * r)))⁻¹) := by ring
      _ = 2 * ((r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1)) := by
          rw [hexp_id, Real.cosh_eq, div_eq_mul_inv]; ring
  exact hrhs ▸ hs

/-- Integrability of the weighted hyperbolic cosine integrand
$r \mapsto \frac{r \cosh(rt)}{e^{\pi r} - 1}$ on $(0, \infty)$ for $|t| < \pi$. -/
theorem integrableOn_cosh_weighted {t : ℝ} (ht : |t| < Real.pi) :
    IntegrableOn (fun r : ℝ ↦ (r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1))
      (Set.Ioi 0) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hlin_tsum : ∫⁻ r, ENNReal.ofReal (∑' j : ℕ, expCoshTerm t j r) ∂μR < ⊤ := by
    have h_ae : (fun r ↦ ENNReal.ofReal (∑' j : ℕ, expCoshTerm t j r)) =ᵐ[μR]
        fun r ↦ ∑' j : ℕ, ENNReal.ofReal (expCoshTerm t j r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ by have hr0 : 0 < r := hr; dsimp only [expCoshTerm]; positivity)
        (expCoshTerm_hasSum hr).summable
    rw [lintegral_congr_ae h_ae, lintegral_tsum]
    · have hlin_eq (j : ℕ) : ∫⁻ r, ENNReal.ofReal (expCoshTerm t j r) ∂μR =
          ENNReal.ofReal (logSincSecondDerivTerm j t) := by
        have hti := integrableOn_and_integral_expCoshTerm ht j
        have hnn : ∀ᵐ r ∂μR, 0 ≤ expCoshTerm t j r := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hr0 : 0 < r := hr; dsimp only [expCoshTerm]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal hti.1 hnn, hti.2]
      simp_rw [hlin_eq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ by dsimp only [logSincSecondDerivTerm]; positivity)
        (summable_logSincSecondDerivTerm ht)]
      exact ENNReal.ofReal_lt_top
    · intro j
      have hcont : Continuous (expCoshTerm t j) := by
        have h : expCoshTerm t j = fun r : ℝ ↦
            r * Real.exp (-((((j : ℝ) + 1) * Real.pi - t) * r)) +
              r * Real.exp (-((((j : ℝ) + 1) * Real.pi + t) * r)) := rfl
        rw [h]; fun_prop
      exact hcont.measurable.ennreal_ofReal.aemeasurable
  refine ⟨(by fun_prop : Measurable fun r : ℝ ↦
    (r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_ae : (fun r ↦ ‖(r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1)‖ₑ) =ᵐ[μR]
      fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, expCoshTerm t j r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), (expCoshTerm_hasSum hr0).tsum_eq]
    ring_nf
  rw [lintegral_congr_ae h_ae]
  have h_le : (fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ, expCoshTerm t j r)) ≤ᵐ[μR]
      fun r ↦ ENNReal.ofReal (∑' j : ℕ, expCoshTerm t j r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply ENNReal.ofReal_le_ofReal
    have hsum_nn : 0 ≤ ∑' j : ℕ, expCoshTerm t j r :=
      tsum_nonneg fun j ↦ by have hr0 : 0 < r := hr; dsimp only [expCoshTerm]; positivity
    linarith
  exact (lintegral_mono_ae h_le).trans_lt hlin_tsum

/-- Integral representation of $F''(t) = -\frac{d^2}{dt^2}\ln(\mathrm{sinc}\,t)$ for $|t| < \pi$:
$F''(t) = 2 \int_0^\infty \frac{r \cosh(r t)}{e^{\pi r} - 1}\,dr$. -/
theorem logSincSecondDeriv_eq_integral {t : ℝ} (ht : |t| < Real.pi) :
    logSincSecondDeriv t =
      2 * ∫ r in Set.Ioi (0 : ℝ), (r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hterm_norm (j : ℕ) : ∫ r, ‖expCoshTerm t j r‖ ∂μR = logSincSecondDerivTerm j t := by
    calc ∫ r, ‖expCoshTerm t j r‖ ∂μR = ∫ r, expCoshTerm t j r ∂μR := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hr0 : 0 < r := hr; rw [Real.norm_of_nonneg (by dsimp only [expCoshTerm]; positivity)]
      _ = logSincSecondDerivTerm j t := (integrableOn_and_integral_expCoshTerm ht j).2
  have hsum_norm : Summable fun j : ℕ ↦ ∫ r, ‖expCoshTerm t j r‖ ∂μR := by
    simp_rw [hterm_norm]; exact summable_logSincSecondDerivTerm ht
  have hswap := integral_tsum_of_summable_integral_norm
    (fun j ↦ (integrableOn_and_integral_expCoshTerm ht j).1) hsum_norm
  simp_rw [(integrableOn_and_integral_expCoshTerm ht _).2] at hswap
  have h_ae : (fun r ↦ ∑' j : ℕ, expCoshTerm t j r) =ᵐ[μR]
      fun r ↦ 2 * ((r * Real.cosh (r * t)) / (Real.exp (Real.pi * r) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (expCoshTerm_hasSum hr).tsum_eq
  rw [integral_congr_ae h_ae, integral_const_mul] at hswap
  rw [logSincSecondDeriv_eq_series ht, ← hswap]
  exact tsum_congr fun j ↦ by simp [logSincSecondDerivTerm, Nat.cast_add, Nat.cast_one]

end CotangentIntegral

/-! ### 2. Weighted hyperbolic profiles, Fubini integrability, and `lem:T-parity` -/

section ParitySigns

/-- Weighted even hyperbolic profile $a_r(\theta) = \cos\theta \cosh(r\theta)$. -/
def aRFun (r θ : ℝ) : ℝ := Real.cos θ * Real.cosh (r * θ)

/-- Unfolding formula for `aRFun`. -/
theorem aRFun_def (r θ : ℝ) : aRFun r θ = Real.cos θ * Real.cosh (r * θ) := by rw [aRFun]

/-- Weighted odd hyperbolic profile $b_r(\theta) = \cos\theta \sinh(r\theta)$. -/
def bRFun (r θ : ℝ) : ℝ := Real.cos θ * Real.sinh (r * θ)

/-- Unfolding formula for `bRFun`. -/
theorem bRFun_def (r θ : ℝ) : bRFun r θ = Real.cos θ * Real.sinh (r * θ) := by rw [bRFun]

@[simp]
theorem aRFun_neg (r θ : ℝ) : aRFun r (-θ) = aRFun r θ := by
  simp [aRFun_def, Real.cos_neg, Real.cosh_neg]

@[simp]
theorem bRFun_neg (r θ : ℝ) : bRFun r (-θ) = -bRFun r θ := by
  simp [bRFun_def, Real.cos_neg, Real.sinh_neg]
private theorem abs_bRFun_le_abs_aRFun (r θ : ℝ) : |bRFun r θ| ≤ |aRFun r θ| := by
  rw [bRFun_def, aRFun_def, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_pos (Real.cosh_pos _), abs_le]
  have h1 := Real.cosh_sub_sinh (r * θ); have h2 := Real.cosh_add_sinh (r * θ)
  exact ⟨by linarith [Real.exp_pos (r * θ)], by linarith [Real.exp_pos (-(r * θ))]⟩
private theorem memLp_of_continuous_katoI {f : ℝ → ℂ} (hf : Continuous f) : MemLp f 2 muI := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-Real.pi / 2) (Real.pi / 2)) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_; rw [muI_def]
  filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
  exact hC θ ⟨(mem_katoI_iff.1 hθ).1.le, (mem_katoI_iff.1 hθ).2.le⟩

/-- Square-integrability of $\theta \mapsto a_r(\theta)$ in $L^2(I, \mu_I; \mathbb{C})$. -/
theorem memLp_aRFun (r : ℝ) : MemLp (fun θ : ℝ ↦ (aRFun r θ : ℂ)) 2 muI := by
  have hfun : (fun θ : ℝ ↦ (aRFun r θ : ℂ)) =
      fun θ : ℝ ↦ ((Real.cos θ * Real.cosh (r * θ) : ℝ) : ℂ) := by ext θ; rw [aRFun_def]
  rw [hfun]; exact memLp_of_continuous_katoI (by fun_prop)

/-- Square-integrability of $\theta \mapsto b_r(\theta)$ in $L^2(I, \mu_I; \mathbb{C})$. -/
theorem memLp_bRFun (r : ℝ) : MemLp (fun θ : ℝ ↦ (bRFun r θ : ℂ)) 2 muI := by
  have hfun : (fun θ : ℝ ↦ (bRFun r θ : ℂ)) =
      fun θ : ℝ ↦ ((Real.cos θ * Real.sinh (r * θ) : ℝ) : ℂ) := by ext θ; rw [bRFun_def]
  rw [hfun]; exact memLp_of_continuous_katoI (by fun_prop)

/-- The profile $\theta \mapsto \cos\theta \cosh(r\theta)$ as an element of $L^2(I, \mu_I)$. -/
def aRLp (r : ℝ) : Lp ℂ 2 muI := (memLp_aRFun r).toLp (fun θ : ℝ ↦ (aRFun r θ : ℂ))

/-- Unfolding formula for `aRLp`. -/
theorem aRLp_def (r : ℝ) : aRLp r = (memLp_aRFun r).toLp (fun θ : ℝ ↦ (aRFun r θ : ℂ)) := by
  rw [aRLp]

/-- `aRLp r` agrees $\mu_I$-a.e. with `(aRFun r · : ℂ)`. -/
theorem coeFn_aRLp (r : ℝ) : (aRLp r : ℝ → ℂ) =ᵐ[muI] fun θ ↦ (aRFun r θ : ℂ) := by
  rw [aRLp_def]; exact (memLp_aRFun r).coeFn_toLp

/-- The profile $\theta \mapsto \cos\theta \sinh(r\theta)$ as an element of $L^2(I, \mu_I)$. -/
def bRLp (r : ℝ) : Lp ℂ 2 muI := (memLp_bRFun r).toLp (fun θ : ℝ ↦ (bRFun r θ : ℂ))

/-- Unfolding formula for `bRLp`. -/
theorem bRLp_def (r : ℝ) : bRLp r = (memLp_bRFun r).toLp (fun θ : ℝ ↦ (bRFun r θ : ℂ)) := by
  rw [bRLp]

/-- `bRLp r` agrees $\mu_I$-a.e. with `(bRFun r · : ℂ)`. -/
theorem coeFn_bRLp (r : ℝ) : (bRLp r : ℝ → ℂ) =ᵐ[muI] fun θ ↦ (bRFun r θ : ℂ) := by
  rw [bRLp_def]; exact (memLp_bRFun r).coeFn_toLp
private theorem norm_sq_aRLp_eq_integral (r : ℝ) :
    ‖aRLp r‖ ^ 2 = ∫ θ, aRFun r θ ^ 2 ∂muI := by
  have hu : ‖aRLp r‖ ^ 2 = ∫ θ, ‖(aRLp r : ℝ → ℂ) θ‖ ^ 2 ∂muI := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (aRLp r), L2.inner_def,
      ← integral_re (L2.integrable_inner (aRLp r) (aRLp r))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_); dsimp only
    rw [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hn : ‖(aRLp r : ℝ → ℂ) θ‖ ^ 2 = Complex.normSq ((aRLp r : ℝ → ℂ) θ) :=
      (Complex.normSq_eq_norm_sq _).symm
    rw [hn, Complex.normSq_apply]; ring
  rw [hu]; refine integral_congr_ae ((coeFn_aRLp r).mono fun θ hθ ↦ ?_)
  dsimp only; rw [hθ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
private theorem cos_sq_mul_logSincSecondDeriv_two_mul {θ : ℝ} (hθ : θ ∈ katoI) :
    Real.cos θ ^ 2 * logSincSecondDeriv (2 * θ) =
      (1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2 := by
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp [logSincSecondDeriv_zero]; ring
  have hθ_Ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h := mem_katoI_iff.1 hθ; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(mem_katoI_iff.1 hθ).1], (mem_katoI_iff.1 hθ).2⟩).ne'
  have hsinc_pos : 0 < Real.sinc θ := sinc_pos_of_mem_Ioo hθ_Ioo
  have hsin_ne : Real.sin θ ≠ 0 := by
    rw [Real.sinc_of_ne_zero hθ0] at hsinc_pos; intro h0; simp [h0] at hsinc_pos
  rw [logSincSecondDeriv_of_ne_zero (mul_ne_zero two_ne_zero hθ0),
    logSincSecondDeriv_of_ne_zero hθ0, Real.sinc_of_ne_zero hθ0, Real.sin_two_mul]
  have hpyth : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hθ0, hsin_ne, hcos_ne]; rw [hpyth]; ring
private theorem integrable_cos_sq_logSincSecondDeriv_sum :
    Integrable (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.cos θ ^ 2 *
      (logSincSecondDeriv 0 + logSincSecondDeriv (2 * θ))) muI := by
  let rhsFun : ℝ → ℝ := fun θ ↦ (1 / 4 : ℝ) * Real.cos θ ^ 2 *
    (logSincSecondDeriv 0 + logSincSecondDeriv (2 * θ))
  let rhsNice : ℝ → ℝ := fun θ ↦ (1 / 4 : ℝ) * (Real.cos θ ^ 2 * logSincSecondDeriv 0 +
    ((1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2))
  have hid_ae : rhsFun =ᵐ[muI] rhsNice := by
    rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
    dsimp only [rhsFun, rhsNice]; rw [← cos_sq_mul_logSincSecondDeriv_two_mul hθ]; ring
  have hmeas_log : AEStronglyMeasurable logSincSecondDeriv muI := by
    have hm_ioo : AEStronglyMeasurable logSincSecondDeriv
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
      continuousOn_logSincSecondDeriv.aestronglyMeasurable measurableSet_Ioo
    refine hm_ioo.mono_measure (muI_def ▸ Measure.restrict_mono (fun θ hθ ↦ ?_) le_rfl)
    have h := mem_katoI_iff.1 hθ; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmeas_nice : AEStronglyMeasurable rhsNice muI :=
    ((Real.continuous_cos.pow 2 |>.mul continuous_const).aestronglyMeasurable.add
      ((hmeas_log.const_mul _).add
        ((continuous_const.mul (Real.continuous_sinc.pow 2)).aestronglyMeasurable))).const_mul _
  have hsub : Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_logSincSecondDeriv.mono hsub)
  refine (MemLp.of_bound hmeas_nice ((1 / 4 : ℝ) * (1 / 3 + ((1 / 4 : ℝ) * |M| + 1 / 4)))
    ?_).integrable one_le_two |>.congr hid_ae.symm
  rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
  have hθ_icc : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
    ⟨(mem_katoI_iff.1 hθ).1.le, (mem_katoI_iff.1 hθ).2.le⟩
  have hlog_le : |logSincSecondDeriv θ| ≤ |M| :=
    (Real.norm_eq_abs _ ▸ hM θ hθ_icc).trans (le_abs_self M)
  have hcos_le : |Real.cos θ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  have hsinc_le : |Real.sinc θ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [(sinc_pos_of_mem_Ioo (hsub hθ_icc)).le, Real.sinc_le_one θ]
  dsimp only [rhsNice]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |Real.cos θ ^ 2 * logSincSecondDeriv 0| ≤ 1 / 3 := by
    rw [abs_mul, logSincSecondDeriv_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith [mul_le_mul_of_nonneg_right hcos_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h2 : |(1 / 4 : ℝ) * logSincSecondDeriv θ + (1 / 4 : ℝ) * Real.sinc θ ^ 2| ≤
      (1 / 4 : ℝ) * |M| + 1 / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Weighted Fubini integrability of $r \mapsto \frac{r}{e^{\pi r} - 1} \|a_r\|_{L^2(I)}^2$ on
$(0, \infty)$, preserving the boundary-regularizing $\cos^2\theta$ factor inside $\|a_r\|_{L^2}$. -/
theorem integrableOn_cosh_sq_weighted :
    IntegrableOn (fun r : ℝ ↦ (r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2) (Set.Ioi 0) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  have ha_meas : AEStronglyMeasurable
      (fun r : ℝ ↦ (r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2) μR := by
    have hcont_f : Continuous (fun p : ℝ × ℝ ↦ aRFun p.1 p.2 ^ 2) := by
      have h : (fun p : ℝ × ℝ ↦ aRFun p.1 p.2 ^ 2) =
          fun p : ℝ × ℝ ↦ (Real.cos p.2 * Real.cosh (p.1 * p.2)) ^ 2 := by ext p; rw [aRFun_def]
      rw [h]; fun_prop
    have hnorm_meas : AEStronglyMeasurable (fun r : ℝ ↦ ‖aRLp r‖ ^ 2) μR :=
      (hcont_f.measurable.aestronglyMeasurable.integral_prod_right' (μ := μR) (ν := muI)).congr
        (Filter.Eventually.of_forall fun r ↦ (norm_sq_aRLp_eq_integral r).symm)
    exact ((by fun_prop : Measurable fun r : ℝ ↦
      r / (Real.exp (Real.pi * r) - 1)).aestronglyMeasurable).mul hnorm_meas
  let rhsFun : ℝ → ℝ := fun θ ↦ (1 / 4 : ℝ) * Real.cos θ ^ 2 *
      (logSincSecondDeriv 0 + logSincSecondDeriv (2 * θ))
  let g : ℝ → ℝ → ℝ≥0∞ := fun r θ ↦
    ENNReal.ofReal ((r / (Real.exp (Real.pi * r) - 1)) * aRFun r θ ^ 2)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hfun : Function.uncurry g = fun p : ℝ × ℝ ↦ ENNReal.ofReal
        ((p.1 / (Real.exp (Real.pi * p.1) - 1)) * (Real.cos p.2 * Real.cosh (p.1 * p.2)) ^ 2) := by
      ext p; dsimp only [Function.uncurry, g]; rw [aRFun_def]
    rw [hfun]; fun_prop
  have hlhs_eq : ∫⁻ r, ENNReal.ofReal ((r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2) ∂μR =
      ∫⁻ r, ∫⁻ θ, g r θ ∂muI ∂μR := by
    refine lintegral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    have hw_nn : 0 ≤ r / (Real.exp (Real.pi * r) - 1) := by positivity
    have hsq_int : Integrable (fun θ ↦ aRFun r θ ^ 2) muI :=
      (L2.integrable_inner (𝕜 := ℂ) (aRLp r) (aRLp r)).re.congr
        ((coeFn_aRLp r).mono fun θ hθ ↦ by dsimp only; rw [hθ, RCLike.inner_apply']; simp [sq])
    have hg_r : (fun θ ↦ g r θ) = fun θ ↦
        ENNReal.ofReal (r / (Real.exp (Real.pi * r) - 1)) * ENNReal.ofReal (aRFun r θ ^ 2) := by
      ext θ; dsimp only [g]; rw [ENNReal.ofReal_mul hw_nn]
    have ha_cont : Continuous fun θ ↦ aRFun r θ ^ 2 := by
      have h : (fun θ ↦ aRFun r θ ^ 2) = fun θ ↦ (Real.cos θ * Real.cosh (r * θ)) ^ 2 := by
        ext θ; rw [aRFun_def]
      rw [h]; fun_prop
    have hlin := ofReal_integral_eq_lintegral_ofReal hsq_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [hg_r, lintegral_const_mul _ ha_cont.measurable.ennreal_ofReal, ← hlin,
      ← norm_sq_aRLp_eq_integral r, ← ENNReal.ofReal_mul hw_nn]
  have hrhs_eq : ∫⁻ θ, ∫⁻ r, g r θ ∂μR ∂muI = ENNReal.ofReal (∫ θ, rhsFun θ ∂muI) := by
    have h_ae : (fun θ ↦ ∫⁻ r, g r θ ∂μR) =ᵐ[muI] fun θ ↦ ENNReal.ofReal (rhsFun θ) := by
      rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
      have h2θ_lt : |2 * θ| < Real.pi := by
        have h := mem_katoI_iff.1 hθ; exact abs_lt.2 ⟨by linarith, by linarith⟩
      have h0_lt : |(0 : ℝ)| < Real.pi := by simpa using Real.pi_pos
      have hi0 := integrableOn_cosh_weighted h0_lt; have hi2 := integrableOn_cosh_weighted h2θ_lt
      have hfun_eq : (fun r ↦ (r / (Real.exp (Real.pi * r) - 1)) * aRFun r θ ^ 2) = fun r ↦
          ((1 / 2 : ℝ) * Real.cos θ ^ 2) *
            ((r * Real.cosh (r * 0)) / (Real.exp (Real.pi * r) - 1) +
              (r * Real.cosh (r * (2 * θ))) / (Real.exp (Real.pi * r) - 1)) := by
        ext r; rw [aRFun_def, mul_pow, mul_zero, Real.cosh_zero]
        have h2 : 2 * Real.cosh (r * θ) ^ 2 = 1 + Real.cosh (2 * (r * θ)) := by
          have h := Real.cosh_two_mul (r * θ)
          have hsq : Real.sinh (r * θ) ^ 2 = Real.cosh (r * θ) ^ 2 - 1 := by
            linarith [Real.cosh_sq_sub_sinh_sq (r * θ)]
          linarith
        rw [show 2 * (r * θ) = r * (2 * θ) by ring] at h2
        rw [show Real.cosh (r * θ) ^ 2 = (1 + Real.cosh (r * (2 * θ))) / 2 by linarith]; ring
      have hnn_r : ∀ᵐ r ∂μR, 0 ≤ (r / (Real.exp (Real.pi * r) - 1)) * aRFun r θ ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr
        have hden : 0 < Real.exp (Real.pi * r) - 1 := by
          have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal (hfun_eq ▸ (hi0.add hi2).const_mul _) hnn_r]
      congr 1
      have h0_eq : logSincSecondDeriv 0 =
          2 * ∫ r, (r * Real.cosh (r * 0)) / (Real.exp (Real.pi * r) - 1) ∂μR :=
        logSincSecondDeriv_eq_integral h0_lt
      have h2_eq : logSincSecondDeriv (2 * θ) =
          2 * ∫ r, (r * Real.cosh (r * (2 * θ))) / (Real.exp (Real.pi * r) - 1) ∂μR :=
        logSincSecondDeriv_eq_integral h2θ_lt
      rw [hfun_eq, integral_const_mul, integral_add hi0 hi2]
      dsimp only [rhsFun]; rw [h0_eq, h2_eq]; ring
    rw [lintegral_congr_ae h_ae]
    have hrhs_nn : ∀ᵐ θ ∂muI, 0 ≤ rhsFun θ := by
      rw [muI_def]; filter_upwards [ae_restrict_mem measurableSet_katoI] with θ hθ
      have h2θ_mem : 2 * θ ∈ Set.Ioo (-Real.pi) Real.pi := by
        have h := mem_katoI_iff.1 hθ; exact ⟨by linarith, by linarith⟩
      have hnn0 := logSincSecondDeriv_nonneg ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
      have hnn2 := logSincSecondDeriv_nonneg h2θ_mem
      dsimp only [rhsFun]; positivity
    exact (ofReal_integral_eq_lintegral_ofReal
      integrable_cos_sq_logSincSecondDeriv_sum hrhs_nn).symm
  refine ⟨ha_meas, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
  have h_ae : (fun r ↦ ‖(r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2‖ₑ) =ᵐ[μR]
      fun r ↦ ENNReal.ofReal ((r / (Real.exp (Real.pi * r) - 1)) * ‖aRLp r‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  rw [lintegral_congr_ae h_ae, hlhs_eq, lintegral_lintegral_swap hg_meas.aemeasurable, hrhs_eq]
  exact ENNReal.ofReal_lt_top

private theorem integrable_conj_mul_Lp {f : ℝ → ℝ} (hf : MemLp (fun θ ↦ (f θ : ℂ)) 2 muI)
    (v : Lp ℂ 2 muI) :
    Integrable (fun θ : ℝ ↦ starRingEnd ℂ (v θ) * (f θ : ℂ)) muI ∧
      Integrable (fun θ : ℝ ↦ v θ * (f θ : ℂ)) muI := by
  have h1 : Integrable (fun θ : ℝ ↦ starRingEnd ℂ (v θ) * (f θ : ℂ)) muI :=
    memLp_one_iff_integrable.1 <| ((Lp.memLp v).star.mul (Lp.memLp (hf.toLp _))).ae_eq
      (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl _ _) hf.coeFn_toLp)
  have h2 : Integrable (fun θ : ℝ ↦ v θ * (f θ : ℂ)) muI := by
    have hfun : (fun θ : ℝ ↦ v θ * (f θ : ℂ)) =
        fun θ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ (v θ) * (f θ : ℂ)) := by ext θ; simp
    rw [hfun]; exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1
  exact ⟨h1, h2⟩

private theorem integral_norm_mul_abs_aRFun_le (r : ℝ) (v : Lp ℂ 2 muI) :
    ∫ θ, ‖v θ‖ * |aRFun r θ| ∂muI ≤ ‖v‖ * ‖aRLp r‖ := by
  have hv_mem : MemLp (fun θ ↦ ‖v θ‖) 2 muI := (Lp.memLp v).norm
  have ha_mem : MemLp (fun θ ↦ |aRFun r θ|) 2 muI :=
    (Lp.memLp (aRLp r)).norm.ae_eq
      ((coeFn_aRLp r).mono fun θ hθ ↦ by rw [hθ, Complex.norm_real, Real.norm_eq_abs])
  let u1 : Lp ℝ 2 muI := hv_mem.toLp (fun θ ↦ ‖v θ‖)
  let u2 : Lp ℝ 2 muI := ha_mem.toLp (fun θ ↦ |aRFun r θ|)
  have hu1_norm : ‖u1‖ = ‖v‖ := by
    dsimp only [u1]; rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]; exact Lp.aestronglyMeasurable v
  have hu2_norm : ‖u2‖ = ‖aRLp r‖ := by
    dsimp only [u2]; rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    calc eLpNorm (fun θ ↦ |aRFun r θ|) 2 muI
        = eLpNorm (fun θ ↦ ‖(aRFun r θ : ℂ)‖) 2 muI := by
          simp only [Complex.norm_real, Real.norm_eq_abs]
      _ = eLpNorm (fun θ ↦ (aRFun r θ : ℂ)) 2 muI := by
          rw [eLpNorm_norm]; exact (memLp_aRFun r).aestronglyMeasurable
      _ = eLpNorm (aRLp r : ℝ → ℂ) 2 muI := eLpNorm_congr_ae (coeFn_aRLp r).symm
  have hinner : ∫ θ, ‖v θ‖ * |aRFun r θ| ∂muI = ⟪u1, u2⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp, ha_mem.coeFn_toLp] with θ h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
  rw [hinner, ← hu1_norm, ← hu2_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm u1 u2)

private theorem aestronglyMeasurable_katoT_fubini (v : Lp ℂ 2 muI) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    AEStronglyMeasurable (Function.uncurry fun r (p : ℝ × ℝ) ↦
      ((r / (Real.exp (Real.pi * r) - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (v p.1) * (f r p.1 : ℂ)) * (v p.2 * (f r p.2 : ℂ)))
      ((volume.restrict (Set.Ioi 0)).prod (muI.prod muI)) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hm_w : Measurable (fun q : ℝ × ℝ × ℝ ↦
      ((q.1 / (Real.exp (Real.pi * q.1) - 1) : ℝ) : ℂ)) := by fun_prop
  have hm_v1 : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ ↦ starRingEnd ℂ (v q.2.1))
      (μR.prod (muI.prod muI)) := ((Lp.aestronglyMeasurable v).star.comp_fst).comp_snd
  have hm_v2 : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ ↦ v q.2.2) (μR.prod (muI.prod muI)) :=
    ((Lp.aestronglyMeasurable v).comp_snd).comp_snd
  have hm_f1 : Measurable (fun q : ℝ × ℝ × ℝ ↦ (f q.1 q.2.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hf.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hm_f2 : Measurable (fun q : ℝ × ℝ × ℝ ↦ (f q.1 q.2.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hf.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact (hm_w.aestronglyMeasurable.mul (hm_v1.mul hm_f1.aestronglyMeasurable)).mul
    (hm_v2.mul hm_f2.aestronglyMeasurable)

private theorem integrable_katoT_fubini_pair (v : Lp ℂ 2 muI) :
    let w : ℝ → ℝ := fun r ↦ r / (Real.exp (Real.pi * r) - 1)
    let Φ₁ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
      (w r : ℂ) * (starRingEnd ℂ (v p.1) * (aRFun r p.1 : ℂ)) * (v p.2 * (aRFun r p.2 : ℂ))
    let Φ₂ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
      (w r : ℂ) * (starRingEnd ℂ (v p.1) * (bRFun r p.1 : ℂ)) * (v p.2 * (bRFun r p.2 : ℂ))
    Integrable (Function.uncurry Φ₁) ((volume.restrict (Set.Ioi 0)).prod (muI.prod muI)) ∧
      Integrable (Function.uncurry Φ₂) ((volume.restrict (Set.Ioi 0)).prod (muI.prod muI)) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w : ℝ → ℝ := fun r ↦ r / (Real.exp (Real.pi * r) - 1)
  let Φ₁ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
    (w r : ℂ) * (starRingEnd ℂ (v p.1) * (aRFun r p.1 : ℂ)) * (v p.2 * (aRFun r p.2 : ℂ))
  let Φ₂ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
    (w r : ℂ) * (starRingEnd ℂ (v p.1) * (bRFun r p.1 : ℂ)) * (v p.2 * (bRFun r p.2 : ℂ))
  have ha_cont : Continuous (Function.uncurry aRFun) := by
    rw [show Function.uncurry aRFun = fun p : ℝ × ℝ ↦ Real.cos p.2 * Real.cosh (p.1 * p.2) from
      funext fun p ↦ aRFun_def p.1 p.2]; fun_prop
  have hb_cont : Continuous (Function.uncurry bRFun) := by
    rw [show Function.uncurry bRFun = fun p : ℝ × ℝ ↦ Real.cos p.2 * Real.sinh (p.1 * p.2) from
      funext fun p ↦ bRFun_def p.1 p.2]; fun_prop
  have hΦ₁_meas := aestronglyMeasurable_katoT_fubini v ha_cont
  have hΦ₂_meas := aestronglyMeasurable_katoT_fubini v hb_cont
  have hΦ₁_slice (r : ℝ) : Integrable (Φ₁ r) (muI.prod muI) :=
    have hp := integrable_conj_mul_Lp (memLp_aRFun r) v
    ((hp.1.mul_prod hp.2).const_mul (w r : ℂ)).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp only [Φ₁]; ring)
  have hΦ₁_norm_int : Integrable (fun r ↦ ∫ p, ‖Φ₁ r p‖ ∂(muI.prod muI)) μR := by
    refine (integrableOn_cosh_sq_weighted.const_mul (‖v‖ ^ 2)).mono'
      hΦ₁_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hden : 0 < Real.exp (Real.pi * r) - 1 := by
      have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
    have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
    have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖Φ₁ r p‖) =
        fun p ↦ w r * ((‖v p.1‖ * |aRFun r p.1|) * (‖v p.2‖ * |aRFun r p.2|)) := by
      ext p; dsimp only [Φ₁]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn,
        norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq, integral_const_mul,
      integral_prod_mul (fun θ ↦ ‖v θ‖ * |aRFun r θ|) (fun φ ↦ ‖v φ‖ * |aRFun r φ|)]
    have hcs := integral_norm_mul_abs_aRFun_le r v
    have h0 : 0 ≤ ∫ θ, ‖v θ‖ * |aRFun r θ| ∂muI := integral_nonneg fun _ ↦ by positivity
    have hsq_le := mul_le_mul hcs hcs h0 (by positivity)
    calc w r * ((∫ θ, ‖v θ‖ * |aRFun r θ| ∂muI) * (∫ φ, ‖v φ‖ * |aRFun r φ| ∂muI))
        ≤ w r * ((‖v‖ * ‖aRLp r‖) * (‖v‖ * ‖aRLp r‖)) := mul_le_mul_of_nonneg_left hsq_le hw_nn
      _ = ‖v‖ ^ 2 * (w r * ‖aRLp r‖ ^ 2) := by ring
  have hΦ₁_int : Integrable (Function.uncurry Φ₁) (μR.prod (muI.prod muI)) :=
    (integrable_prod_iff hΦ₁_meas).2 ⟨Filter.Eventually.of_forall hΦ₁_slice, hΦ₁_norm_int⟩
  refine ⟨hΦ₁_int, hΦ₁_int.norm.mono' hΦ₂_meas ?_⟩
  filter_upwards with q; change ‖Φ₂ q.1 q.2‖ ≤ ‖Φ₁ q.1 q.2‖; dsimp only [Φ₁, Φ₂]
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hm := mul_le_mul (abs_bRFun_le_abs_aRFun q.1 q.2.1)
    (abs_bRFun_le_abs_aRFun q.1 q.2.2) (abs_nonneg _) (abs_nonneg _)
  have hc_nn : 0 ≤ |w q.1| * ‖v q.2.1‖ * ‖v q.2.2‖ := by positivity
  linarith [mul_le_mul_of_nonneg_left hm hc_nn]

private theorem integral_prod_conj_mul_eq_norm_sq {f : ℝ → ℝ} (v : Lp ℂ 2 muI) (w : ℝ) :
    ∫ p : ℝ × ℝ, (w : ℂ) * (starRingEnd ℂ (v p.1) * (f p.1 : ℂ)) * (v p.2 * (f p.2 : ℂ))
        ∂(muI.prod muI) =
      ((w * ‖∫ θ, v θ * (f θ : ℂ) ∂muI‖ ^ 2 : ℝ) : ℂ) := by
  have hfun : (fun p : ℝ × ℝ ↦ (w : ℂ) * (starRingEnd ℂ (v p.1) * (f p.1 : ℂ)) *
      (v p.2 * (f p.2 : ℂ))) = fun p ↦ (w : ℂ) *
      ((starRingEnd ℂ (v p.1) * (f p.1 : ℂ)) * (v p.2 * (f p.2 : ℂ))) := by ext p; ring
  rw [hfun, integral_const_mul, integral_prod_mul
    (fun θ ↦ starRingEnd ℂ (v θ) * (f θ : ℂ)) (fun φ ↦ v φ * (f φ : ℂ))]
  have hconj : ∫ θ, starRingEnd ℂ (v θ) * (f θ : ℂ) ∂muI =
      starRingEnd ℂ (∫ θ, v θ * (f θ : ℂ) ∂muI) := by
    rw [← integral_conj]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [hconj, Complex.conj_mul']; push_cast; ring

private theorem inner_katoT_eq_integral (v : Lp ℂ 2 muI) :
    ⟪v, katoT v⟫_ℂ = 2 * ∫ r in Set.Ioi (0 : ℝ),
      (((r / (Real.exp (Real.pi * r) - 1)) * ‖∫ θ, v θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 -
        (r / (Real.exp (Real.pi * r) - 1)) * ‖∫ θ, v θ * (bRFun r θ : ℂ) ∂muI‖ ^ 2 : ℝ) : ℂ) := by
  let μR : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w : ℝ → ℝ := fun r ↦ r / (Real.exp (Real.pi * r) - 1)
  let Φ₁ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
    (w r : ℂ) * (starRingEnd ℂ (v p.1) * (aRFun r p.1 : ℂ)) * (v p.2 * (aRFun r p.2 : ℂ))
  let Φ₂ : ℝ → ℝ × ℝ → ℂ := fun r p ↦
    (w r : ℂ) * (starRingEnd ℂ (v p.1) * (bRFun r p.1 : ℂ)) * (v p.2 * (bRFun r p.2 : ℂ))
  obtain ⟨hΦ₁_int, hΦ₂_int⟩ := integrable_katoT_fubini_pair v
  have hswap := integral_integral_swap
    (show Integrable (Function.uncurry fun r p ↦ Φ₁ r p - Φ₂ r p) (μR.prod (muI.prod muI)) from
      hΦ₁_int.sub hΦ₂_int)
  have h_inner_rhs : ∫ p : ℝ × ℝ, ∫ r : ℝ, (Φ₁ r p - Φ₂ r p) ∂μR ∂(muI.prod muI) =
      (1 / 2 : ℂ) * ⟪v, katoT v⟫_ℂ := by
    rw [inner_katoT_right, ← integral_const_mul]; refine integral_congr_ae ?_
    have hkato : ∀ᵐ x ∂muI, x ∈ katoI := by rw [muI_def]; exact ae_restrict_mem measurableSet_katoI
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.1 ∈ katoI :=
      Measure.quasiMeasurePreserving_fst.ae hkato
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.2 ∈ katoI :=
      Measure.quasiMeasurePreserving_snd.ae hkato
    filter_upwards [hp1, hp2] with p h1 h2
    have hdiff_lt : |p.1 - p.2| < Real.pi := abs_lt.2 (sub_mem_Ioo_of_mem_katoI h1 h2)
    have hfun : (fun r : ℝ ↦ Φ₁ r p - Φ₂ r p) = fun r ↦
        (starRingEnd ℂ (v p.1) * (Real.cos p.1 : ℂ) * (Real.cos p.2 : ℂ) * v p.2) *
          (((r * Real.cosh (r * (p.1 - p.2))) / (Real.exp (Real.pi * r) - 1) : ℝ) : ℂ) := by
      ext r; dsimp only [Φ₁, Φ₂, w]; simp only [aRFun_def, bRFun_def]
      have hcosh : ((Real.cosh (r * p.1) : ℂ) * Real.cosh (r * p.2) -
          Real.sinh (r * p.1) * Real.sinh (r * p.2)) =
          (Real.cosh (r * (p.1 - p.2)) : ℂ) := by
        exact_mod_cast (by rw [← Real.cosh_sub, show r * p.1 - r * p.2 = r * (p.1 - p.2) by ring] :
          Real.cosh (r * p.1) * Real.cosh (r * p.2) -
            Real.sinh (r * p.1) * Real.sinh (r * p.2) = Real.cosh (r * (p.1 - p.2)))
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      rw [← hcosh]; ring
    rw [hfun, integral_const_mul, integral_complex_ofReal]
    have hlog := logSincSecondDeriv_eq_integral hdiff_lt
    have hint_half : ∫ r, (r * Real.cosh (r * (p.1 - p.2))) / (Real.exp (Real.pi * r) - 1) ∂μR =
        (1 / 2 : ℝ) * logSincSecondDeriv (p.1 - p.2) := by dsimp only [μR]; linarith
    rw [hint_half, katoTKernel_def]; push_cast; ring
  have h_lhs : ∫ r : ℝ, ∫ p : ℝ × ℝ, (Φ₁ r p - Φ₂ r p) ∂(muI.prod muI) ∂μR =
      ∫ r : ℝ, (((w r * ‖∫ θ, v θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 -
        w r * ‖∫ θ, v θ * (bRFun r θ : ℂ) ∂muI‖ ^ 2 : ℝ) : ℂ)) ∂μR := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_); dsimp only
    have hp1 := integrable_conj_mul_Lp (memLp_aRFun r) v
    have hp2 := integrable_conj_mul_Lp (memLp_bRFun r) v
    rw [integral_sub
      (((hp1.1.mul_prod hp1.2).const_mul (w r : ℂ)).congr
        (.of_forall fun p ↦ by dsimp only [Φ₁]; ring))
      (((hp2.1.mul_prod hp2.2).const_mul (w r : ℂ)).congr
        (.of_forall fun p ↦ by dsimp only [Φ₂]; ring))]
    change (∫ p, _ ∂(muI.prod muI)) - (∫ p, _ ∂(muI.prod muI)) = _
    rw [integral_prod_conj_mul_eq_norm_sq v (w r), integral_prod_conj_mul_eq_norm_sq v (w r)]
    push_cast; ring
  calc ⟪v, katoT v⟫_ℂ = 2 * ((1 / 2 : ℂ) * ⟪v, katoT v⟫_ℂ) := by ring
    _ = 2 * ∫ r in Set.Ioi (0 : ℝ),
          (((w r * ‖∫ θ, v θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 -
            w r * ‖∫ θ, v θ * (bRFun r θ : ℂ) ∂muI‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← h_inner_rhs, ← hswap, h_lhs]

private theorem measurePreserving_neg_muI' :
    MeasurePreserving (fun x : ℝ ↦ -x) muI muI := by
  have himg : (fun x : ℝ ↦ -x) '' katoI = katoI := by
    ext θ; simp only [Set.mem_image]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ (neg_mem_katoI_iff.2 hφ),
      fun h ↦ ⟨-θ, neg_mem_katoI_iff.2 h, neg_neg θ⟩⟩
  rw [muI_def]; conv_rhs => rw [← himg]
  exact (Measure.measurePreserving_neg volume).restrict_image_emb
    (Homeomorph.neg ℝ).measurableEmbedding katoI

private theorem integral_mul_eq_zero_of_odd_parity {v : Lp ℂ 2 muI} {f : ℝ → ℂ}
    (hf : ∀ᵐ θ ∂muI, v (-θ) * f (-θ) = -(v θ * f θ)) :
    ∫ θ, v θ * f θ ∂muI = 0 := by
  have hcomp := measurePreserving_neg_muI'.integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun θ : ℝ ↦ v θ * f θ)
  have heq : ∫ θ, v (-θ) * f (-θ) ∂muI = -∫ θ, v θ * f θ ∂muI := by
    rw [← integral_neg]; exact integral_congr_ae hf
  have h2 : (2 : ℂ) * ∫ θ, v θ * f θ ∂muI = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 (hcomp.symm.trans heq)
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Exact integral representation for the quadratic form of `katoTeven` on `evenSubspace`. -/
theorem inner_katoTeven_eq_integral (v : evenSubspace) :
    (⟪v, katoTeven v⟫_ℂ).re = 2 * ∫ r in Set.Ioi (0 : ℝ),
      (r / (Real.exp (Real.pi * r) - 1)) *
        ‖∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 := by
  have hsub : ⟪v, katoTeven v⟫_ℂ = ⟪(v : Lp ℂ 2 muI), katoT (v : Lp ℂ 2 muI)⟫_ℂ := by
    change ⟪(v : Lp ℂ 2 muI), (katoTeven v : Lp ℂ 2 muI)⟫_ℂ =
      ⟪(v : Lp ℂ 2 muI), katoT (v : Lp ℂ 2 muI)⟫_ℂ
    rw [katoTeven_apply]
  rw [hsub, inner_katoT_eq_integral (v : Lp ℂ 2 muI)]
  have h0 (r : ℝ) : ∫ θ, (v : Lp ℂ 2 muI) θ * (bRFun r θ : ℂ) ∂muI = 0 :=
    integral_mul_eq_zero_of_odd_parity <| (mem_evenSubspace_iff.1 v.2).mono fun θ hθ ↦ by
      rw [hθ, bRFun_neg]; simp
  simp_rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  rw [integral_complex_ofReal]; simp

/-- Exact integral representation for the quadratic form of `katoTodd` on `oddSubspace`. -/
theorem inner_katoTodd_eq_integral (v : oddSubspace) :
    (⟪v, katoTodd v⟫_ℂ).re = -(2 * ∫ r in Set.Ioi (0 : ℝ),
      (r / (Real.exp (Real.pi * r) - 1)) *
        ‖∫ θ, (v : Lp ℂ 2 muI) θ * (bRFun r θ : ℂ) ∂muI‖ ^ 2) := by
  have hsub : ⟪v, katoTodd v⟫_ℂ = ⟪(v : Lp ℂ 2 muI), katoT (v : Lp ℂ 2 muI)⟫_ℂ := by
    change ⟪(v : Lp ℂ 2 muI), (katoTodd v : Lp ℂ 2 muI)⟫_ℂ =
      ⟪(v : Lp ℂ 2 muI), katoT (v : Lp ℂ 2 muI)⟫_ℂ
    rw [katoTodd_apply]
  rw [hsub, inner_katoT_eq_integral (v : Lp ℂ 2 muI)]
  have h0 (r : ℝ) : ∫ θ, (v : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI = 0 :=
    integral_mul_eq_zero_of_odd_parity <| (mem_oddSubspace_iff.1 v.2).mono fun θ hθ ↦ by
      rw [hθ, aRFun_neg]; ring
  simp_rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, Complex.ofReal_neg,
    integral_neg, integral_complex_ofReal]
  simp

private theorem re_eq_of_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} {x : E} (hsym : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ) :
    (RCLike.re ⟪A x, x⟫_ℂ : ℂ) = ⟪A x, x⟫_ℂ := by
  have him : (⟪x, A x⟫_ℂ).im = 0 := by
    have hconj := inner_conj_symm (𝕜 := ℂ) (A x) x; rw [hsym] at hconj
    have hconj_im := congrArg Complex.im hconj; simp only [Complex.conj_im] at hconj_im; linarith
  rw [hsym, RCLike.re_to_complex]; exact Complex.ext rfl (by simp only [Complex.ofReal_im, him])

private theorem integral_nonneg_weighted_sq (g : ℝ → ℝ) :
    0 ≤ ∫ r in Set.Ioi (0 : ℝ), (r / (Real.exp (Real.pi * r) - 1)) * g r ^ 2 := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hden : 0 < Real.exp (Real.pi * r) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
  positivity

/-- **Lemma (`lem:T-parity`, even part)**: $T_{\mathrm{even}} \ge 0$ on $L^2_{\mathrm{even}}(I)$. -/
theorem isPositive_katoTeven : 0 ≤ katoTeven := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro (v : evenSubspace)
  have hsym : ⟪katoTeven v, v⟫_ℂ = ⟪v, katoTeven v⟫_ℂ := isSelfAdjoint_katoTeven.isSymmetric v v
  refine ⟨re_eq_of_symm hsym, ?_⟩
  rw [RCLike.re_to_complex, hsym, inner_katoTeven_eq_integral]
  exact mul_nonneg (by norm_num) (integral_nonneg_weighted_sq _)

/-- **Lemma (`lem:T-parity`, odd part)**: $T_{\mathrm{odd}} \le 0$ on $L^2_{\mathrm{odd}}(I)$. -/
theorem katoTodd_le_zero : katoTodd ≤ 0 := by
  rw [ContinuousLinearMap.le_def, zero_sub, ContinuousLinearMap.isPositive_iff_complex]
  intro (v : oddSubspace)
  have hsym : ⟪(-katoTodd) v, v⟫_ℂ = ⟪v, (-katoTodd) v⟫_ℂ :=
    isSelfAdjoint_katoTodd.neg.isSymmetric v v
  refine ⟨re_eq_of_symm hsym, ?_⟩
  rw [RCLike.re_to_complex, hsym, neg_apply, inner_neg_right, Complex.neg_re,
    inner_katoTodd_eq_integral, neg_neg]
  exact mul_nonneg (by norm_num) (integral_nonneg_weighted_sq _)

end ParitySigns

/-! ### 3. Cosine Hilbert basis $(e_n)_{n \ge 0}$ of $L^2_{\mathrm{even}}(I)$ -/

section CosineBasis

/-- The $n$-th even cosine mode $e_n(\theta) = \sqrt{2/\pi} \cos((2n+1)\theta)$ on $I$. -/
def evenCosBasisFun (n : ℕ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ)

/-- Unfolding formula for `evenCosBasisFun`. -/
theorem evenCosBasisFun_def (n : ℕ) (θ : ℝ) :
    evenCosBasisFun n θ =
      ((Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
  rw [evenCosBasisFun]

@[simp]
theorem evenCosBasisFun_neg (n : ℕ) (θ : ℝ) :
    evenCosBasisFun n (-θ) = evenCosBasisFun n θ := by
  simp [evenCosBasisFun_def, Real.cos_neg]

/-- Square-integrability of `evenCosBasisFun n` on $(I, \mu_I)$. -/
theorem memLp_evenCosBasisFun (n : ℕ) : MemLp (evenCosBasisFun n) 2 muI := by
  rw [show evenCosBasisFun n = fun θ : ℝ ↦
    ((Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) from
    funext (evenCosBasisFun_def n)]
  exact memLp_of_continuous_katoI (by fun_prop)

/-- The $n$-th even cosine mode $e_n$ as a vector in `evenSubspace`. -/
def evenCosBasisVec (n : ℕ) : evenSubspace :=
  ⟨(memLp_evenCosBasisFun n).toLp (evenCosBasisFun n), by
    rw [mem_evenSubspace_iff]
    have hneg := (measurePreserving_neg_muI').quasiMeasurePreserving.ae_eq_comp
      (memLp_evenCosBasisFun n).coeFn_toLp
    filter_upwards [(memLp_evenCosBasisFun n).coeFn_toLp, hneg] with θ h1 h2
    dsimp only [Function.comp_def] at h2; rw [h2, h1, evenCosBasisFun_neg]⟩

/-- Unfolding formula for `evenCosBasisVec`. -/
theorem evenCosBasisVec_def (n : ℕ) :
    (evenCosBasisVec n : Lp ℂ 2 muI) = (memLp_evenCosBasisFun n).toLp (evenCosBasisFun n) := by
  rw [evenCosBasisVec]

/-- `evenCosBasisVec n` agrees $\mu_I$-a.e. with `evenCosBasisFun n`. -/
theorem coeFn_evenCosBasisVec (n : ℕ) :
    ((evenCosBasisVec n : Lp ℂ 2 muI) : ℝ → ℂ) =ᵐ[muI] evenCosBasisFun n := by
  rw [evenCosBasisVec_def]; exact (memLp_evenCosBasisFun n).coeFn_toLp

private theorem intervalIntegral_cos_two_int_mul_half_pi (k : ℤ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos ((2 * k : ℤ) * θ) =
      if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp only [mul_zero, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]; ring
  · have h2k : ((2 * k : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) h2k
      (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [show ((2 * k : ℤ) : ℝ) * (-Real.pi / 2) = -((k : ℝ) * Real.pi) by push_cast; ring,
      show ((2 * k : ℤ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by push_cast; ring,
      integral_cos, Real.sin_neg, Real.sin_int_mul_pi] at hcomp
    simpa [smul_zero] using hcomp

/-- Orthonormality of the cosine modes $(e_n)_{n \ge 0}$ in `evenSubspace`. -/
theorem orthonormal_evenCosBasisVec : Orthonormal ℂ evenCosBasisVec := by
  rw [orthonormal_iff_ite]; intro m n; rw [Submodule.coe_inner, L2.inner_def]
  have h_ae : (fun θ ↦ ⟪(evenCosBasisVec m : Lp ℂ 2 muI) θ,
      (evenCosBasisVec n : Lp ℂ 2 muI) θ⟫_ℂ) =ᵐ[muI]
      fun θ ↦ (((2 / Real.pi) * (Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) *
        Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ)) : ℝ) : ℂ) := by
    filter_upwards [coeFn_evenCosBasisVec m, coeFn_evenCosBasisVec n] with θ hm hn
    rw [hm, hn, evenCosBasisFun_def, evenCosBasisFun_def, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    rw [show (Real.sqrt (2 / Real.pi) * Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ)) *
      (Real.sqrt (2 / Real.pi) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ)) =
      (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
        (Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) * Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ)) by ring,
      Real.mul_self_sqrt (by positivity)]
  rw [integral_congr_ae h_ae, muI_def, katoI_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have htrig : ∀ θ : ℝ, Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) *
      Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) =
      (Real.cos ((2 * ((m : ℤ) - n) : ℤ) * θ) +
        Real.cos ((2 * ((m : ℤ) + n + 1) : ℤ) * θ)) / 2 := fun θ ↦ by
    have h := Real.two_mul_cos_mul_cos (((2 * m + 1 : ℕ) : ℝ) * θ) (((2 * n + 1 : ℕ) : ℝ) * θ)
    rw [show ((2 * ((m : ℤ) - n) : ℤ) : ℝ) * θ =
      ((2 * m + 1 : ℕ) : ℝ) * θ - ((2 * n + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      show ((2 * ((m : ℤ) + n + 1) : ℤ) : ℝ) * θ =
      ((2 * m + 1 : ℕ) : ℝ) * θ + ((2 * n + 1 : ℕ) : ℝ) * θ by push_cast; ring]
    linarith
  simp_rw [htrig, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((2 * ((m : ℤ) - n) : ℤ) * θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((2 * ((m : ℤ) + n + 1) : ℤ) * θ))
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral_cos_two_int_mul_half_pi, intervalIntegral_cos_two_int_mul_half_pi]
  simp only [show (m : ℤ) + n + 1 ≠ 0 by omega, ↓reduceIte, add_zero]
  by_cases hmn : m = n
  · subst hmn; simp [Real.pi_ne_zero]
  · simp [hmn, show (m : ℤ) - n ≠ 0 by omega]

private theorem shift_integral_sin_eq_zero {w : evenSubspace}
    (horth : ∀ n : ℕ, ⟪evenCosBasisVec n, w⟫_ℂ = 0) (k : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi,
      (w : Lp ℂ 2 muI) (φ - Real.pi / 2) *
        (Real.sin (k * Real.pi * (φ - 0) / (Real.pi - 0)) : ℂ) = 0 := by
  simp_rw [show ∀ φ : ℝ, (k : ℝ) * Real.pi * (φ - 0) / (Real.pi - 0) = (k : ℝ) * φ from
    fun φ ↦ by rw [sub_zero, sub_zero]; field_simp [Real.pi_ne_zero]]
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun θ : ℝ ↦ (w : Lp ℂ 2 muI) θ * (Real.sin ((k : ℝ) * (θ + Real.pi / 2)) : ℂ))
    (Real.pi / 2) (a := 0) (b := Real.pi)
  have hsub' : ∫ φ in (0 : ℝ)..Real.pi,
      (w : Lp ℂ 2 muI) (φ - Real.pi / 2) * (Real.sin ((k : ℝ) * φ) : ℂ) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (w : Lp ℂ 2 muI) θ * (Real.sin ((k : ℝ) * (θ + Real.pi / 2)) : ℂ) := by
    convert hsub using 1
    · refine intervalIntegral.integral_congr fun φ _ ↦ ?_; simp only [sub_add_cancel]
    · congr 1 <;> ring
  rw [hsub']
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨n, hn⟩
  · have hk_eq : k = 2 * m := by omega
    subst hk_eq
    have hsin_eq : ∀ θ : ℝ, (w : Lp ℂ 2 muI) θ *
        (Real.sin (((2 * m : ℕ) : ℝ) * (θ + Real.pi / 2)) : ℂ) =
        ((-1 : ℝ) ^ m : ℂ) * ((w : Lp ℂ 2 muI) θ *
          (Real.sin (((2 * m : ℕ) : ℝ) * θ) : ℂ)) := fun θ ↦ by
      have harg : ((2 * m : ℕ) : ℝ) * (θ + Real.pi / 2) =
          ((2 * m : ℕ) : ℝ) * θ + (m : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; push_cast; ring
    have hodd : ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (w : Lp ℂ 2 muI) θ * (Real.sin (((2 * m : ℕ) : ℝ) * θ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← katoI_def, ← muI_def]
      exact integral_mul_eq_zero_of_odd_parity <| (mem_evenSubspace_iff.1 w.2).mono fun θ hθ ↦ by
        rw [hθ, mul_neg, Real.sin_neg]; simp
    simp_rw [hsin_eq, intervalIntegral.integral_const_mul, hodd, mul_zero]
  · have hk_eq : k = 2 * n + 1 := by omega
    subst hk_eq
    have hsin_eq : ∀ θ : ℝ, (w : Lp ℂ 2 muI) θ *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) * (θ + Real.pi / 2)) : ℂ) =
        ((-1 : ℝ) ^ n : ℂ) * ((w : Lp ℂ 2 muI) θ *
          (Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℂ)) := fun θ ↦ by
      have harg : ((2 * n + 1 : ℕ) : ℝ) * (θ + Real.pi / 2) =
          (((2 * n + 1 : ℕ) : ℝ) * θ + Real.pi / 2) + (n : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_add_pi_div_two]
      push_cast; ring
    simp_rw [hsin_eq, intervalIntegral.integral_const_mul]
    have h_ae : (fun θ ↦ ⟪(evenCosBasisVec n : Lp ℂ 2 muI) θ, (w : Lp ℂ 2 muI) θ⟫_ℂ) =ᵐ[muI]
        fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
          ((w : Lp ℂ 2 muI) θ * (Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℂ)) := by
      filter_upwards [coeFn_evenCosBasisVec n] with θ hθ
      rw [hθ, evenCosBasisFun_def, RCLike.inner_apply', Complex.conj_ofReal]; push_cast; ring
    have hinner : ⟪evenCosBasisVec n, w⟫_ℂ = (Real.sqrt (2 / Real.pi) : ℂ) *
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (w : Lp ℂ 2 muI) θ * (Real.cos (((2 * n + 1 : ℕ) : ℝ) * θ) : ℂ) := by
      rw [Submodule.coe_inner, L2.inner_def, integral_congr_ae h_ae, integral_const_mul,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← katoI_def, ← muI_def]
    have h0 := horth n; rw [hinner, mul_eq_zero] at h0
    rw [h0.resolve_left (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)).ne'), mul_zero]

private theorem measurePreserving_add_right_Ioc (a b c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x + c)
      (volume.restrict (Set.Ioc (a - c) (b - c))) (volume.restrict (Set.Ioc a b)) := by
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Ioc a b = Set.Ioc (a - c) (b - c) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage
    (measurableSet_Ioc (a := a) (b := b))
  rwa [hpre] at h

/-- Completeness of `evenCosBasisVec`: the orthogonal complement of its span in `evenSubspace` is
trivial. -/
theorem orthogonal_span_evenCosBasisVec_eq_bot :
    (Submodule.span ℂ (Set.range evenCosBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  have horth : ∀ n : ℕ, ⟪evenCosBasisVec n, w⟫_ℂ = 0 := fun n ↦
    (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨n, rfl⟩)
  have hmp : MeasurePreserving (fun φ : ℝ ↦ φ + -(Real.pi / 2))
      (volume.restrict (Set.Ioc 0 Real.pi))
      (volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))) := by
    have h := measurePreserving_add_right_Ioc (-Real.pi / 2) (Real.pi / 2) (-(Real.pi / 2))
    rwa [show -Real.pi / 2 - -(Real.pi / 2) = 0 by ring,
      show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at h
  have hmu_eq : muI = volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2)) := by
    rw [muI_def, katoI_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hw_Ioc : MemLp ((w : Lp ℂ 2 muI) : ℝ → ℂ) 2
      (volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))) := by
    simpa only [← hmu_eq] using Lp.memLp (w : Lp ℂ 2 muI)
  let gFun : ℝ → ℂ := fun φ ↦ (w : Lp ℂ 2 muI) (φ - Real.pi / 2)
  have hg_memLp : MemLp gFun 2 (volume.restrict (Set.Ioc 0 Real.pi)) :=
    (hw_Ioc.comp_measurePreserving hmp).ae_eq (Filter.Eventually.of_forall fun φ ↦ by
      dsimp only [Function.comp_def, gFun]; rw [sub_eq_add_neg])
  have hg_int : IntervalIntegrable gFun volume 0 Real.pi := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
      isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).2
      (hg_memLp.integrable one_le_two)
  have hg_orth (k : ℕ) : IntervalIntegrable (fun φ ↦ gFun φ *
      (Real.sin (k * Real.pi * (φ - 0) / (Real.pi - 0)) : ℂ)) volume 0 Real.pi := by
    have hcont : Continuous (fun φ : ℝ ↦
        (Real.sin (k * Real.pi * (φ - 0) / (Real.pi - 0)) : ℂ)) := by
      have h : (fun φ : ℝ ↦ (Real.sin (k * Real.pi * (φ - 0) / (Real.pi - 0)) : ℂ)) =
          fun φ ↦ ((Real.sin (k * Real.pi * (φ - 0) / (Real.pi - 0)) : ℝ) : ℂ) := rfl
      rw [h]; fun_prop
    exact hg_int.mul_continuousOn hcont.continuousOn
  have hg_intOn : IntegrableOn gFun (Set.Ioc 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1 hg_int
  have hz_re := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (Complex.reCLM.integrable_comp hg_intOn) fun k _ ↦ by
    have hre := congrArg Complex.re (shift_integral_sin_eq_zero horth k)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hg_orth k)] at hre
    simpa only [Complex.reCLM_apply, Function.comp_def, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using hre
  have hz_im := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (Complex.imCLM.integrable_comp hg_intOn) fun k _ ↦ by
    have him := congrArg Complex.im (shift_integral_sin_eq_zero horth k)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (hg_orth k)] at him
    simpa only [Complex.imCLM_apply, Function.comp_def, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.zero_im] using him
  have hg_zero : gFun =ᵐ[volume.restrict (Set.Ioc 0 Real.pi)] 0 := by
    filter_upwards [hz_re, hz_im] with φ hre him; exact Complex.ext hre him
  have hmp2 : MeasurePreserving (fun θ : ℝ ↦ θ + Real.pi / 2)
      (volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2)))
      (volume.restrict (Set.Ioc 0 Real.pi)) := by
    have h := measurePreserving_add_right_Ioc 0 Real.pi (Real.pi / 2)
    rwa [show (0 : ℝ) - Real.pi / 2 = -Real.pi / 2 by ring,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
  have hw_zero_Ioc : ((w : Lp ℂ 2 muI) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))] 0 := by
    filter_upwards [hmp2.quasiMeasurePreserving.ae_eq_comp hg_zero] with θ hθ
    simpa [gFun] using hθ
  rw [← hmu_eq] at hw_zero_Ioc
  exact Subtype.ext (Lp.ext (hw_zero_Ioc.trans (Lp.coeFn_zero ℂ 2 _).symm))

/-- Density of the linear span of `evenCosBasisVec` in `evenSubspace`. -/
theorem topologicalClosure_span_evenCosBasisVec_eq_top :
    (Submodule.span ℂ (Set.range evenCosBasisVec)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_span_evenCosBasisVec_eq_bot,
    Submodule.bot_orthogonal_eq_top]

/-- The Hilbert basis $(e_n)_{n \ge 0}$ of `evenSubspace` formed by
$e_n(\theta) = \sqrt{2/\pi} \cos((2n+1)\theta)$. -/
def evenCosBasis : HilbertBasis ℕ ℂ evenSubspace :=
  HilbertBasis.mk orthonormal_evenCosBasisVec
    topologicalClosure_span_evenCosBasisVec_eq_top.ge

/-- Unfolding formula for `evenCosBasis`. -/
theorem evenCosBasis_def :
    evenCosBasis =
      HilbertBasis.mk orthonormal_evenCosBasisVec
        topologicalClosure_span_evenCosBasisVec_eq_top.ge := by
  rw [evenCosBasis]

/-- Evaluation of `evenCosBasis` at index `n`. -/
@[simp]
theorem evenCosBasis_apply (n : ℕ) : evenCosBasis n = evenCosBasisVec n := by
  rw [evenCosBasis_def, HilbertBasis.coe_mk]

/-- `evenCosBasis n` agrees $\mu_I$-a.e. with `evenCosBasisFun n`. -/
theorem coeFn_evenCosBasis (n : ℕ) :
    ((evenCosBasis n : Lp ℂ 2 muI) : ℝ → ℂ) =ᵐ[muI] evenCosBasisFun n := by
  rw [evenCosBasis_apply]; exact coeFn_evenCosBasisVec n

private theorem integral_e0_mul_aRFun (r : ℝ) :
    ∫ θ, ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI =
      ((Real.sqrt (2 / Real.pi) *
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 * Real.cosh (r * θ) : ℝ) : ℂ) := by
  have h_ae : (fun θ ↦ ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ)) =ᵐ[
      muI] fun θ ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
      ((Real.cos θ ^ 2 * Real.cosh (r * θ) : ℝ) : ℂ) := by
    filter_upwards [coeFn_evenCosBasis 0] with θ hθ
    rw [hθ, evenCosBasisFun_def, aRFun_def]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]; push_cast; ring
  rw [integral_congr_ae h_ae, integral_const_mul, muI_def, katoI_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), intervalIntegral.integral_ofReal]
  push_cast; rfl

private theorem integrableOn_e0_cosh_sq_weighted :
    IntegrableOn (fun r : ℝ ↦ (r / (Real.exp (Real.pi * r) - 1)) *
      ‖∫ θ, ((evenCosBasis 0 : evenSubspace) : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2)
      (Set.Ioi 0) := by
  let e0 : evenSubspace := evenCosBasis 0
  have he0_norm : ‖e0‖ = 1 := evenCosBasis.orthonormal.1 0
  have hcont_in : Continuous (fun r : ℝ ↦ ∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI) := by
    rw [funext integral_e0_mul_aRFun]
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) (-Real.pi / 2) (Real.pi / 2)))
  have hw_meas : AEStronglyMeasurable (fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun r : ℝ ↦ r / (Real.exp (Real.pi * r) - 1)).aestronglyMeasurable
  refine integrableOn_cosh_sq_weighted.mono'
    (hw_meas.mul (hcont_in.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hden : 0 < Real.exp (Real.pi * r) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
  have hw_nn : 0 ≤ r / (Real.exp (Real.pi * r) - 1) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : ‖∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ≤ ‖aRLp r‖ := by
    calc ‖∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖
        ≤ ∫ θ, ‖(e0 : Lp ℂ 2 muI) θ‖ * |aRFun r θ| ∂muI :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
            (Filter.Eventually.of_forall fun θ ↦ by
              dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      _ ≤ ‖(e0 : Lp ℂ 2 muI)‖ * ‖aRLp r‖ := integral_norm_mul_abs_aRFun_le r _
      _ = ‖aRLp r‖ := by rw [show ‖(e0 : Lp ℂ 2 muI)‖ = 1 from he0_norm, one_mul]
  have hsq : ‖∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 ≤ ‖aRLp r‖ ^ 2 := by
    nlinarith [norm_nonneg (aRLp r),
      norm_nonneg (∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI)]
  exact mul_le_mul_of_nonneg_left hsq hw_nn

/-- Strict positivity of the operator norm $\|T_{\mathrm{even}}\| > 0$. -/
theorem norm_katoTeven_pos : 0 < ‖katoTeven‖ := by
  let e0 : evenSubspace := evenCosBasis 0
  have he0_norm : ‖e0‖ = 1 := evenCosBasis.orthonormal.1 0
  have hinner_pos : 0 < (⟪e0, katoTeven e0⟫_ℂ).re := by
    rw [inner_katoTeven_eq_integral e0]; refine mul_pos two_pos ?_
    let f : ℝ → ℝ := fun r ↦ (r / (Real.exp (Real.pi * r) - 1)) *
      ‖∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2
    have hlow_r : ∀ r ∈ Set.Icc (1 : ℝ) 2,
        (1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2) ≤ f r := by
      intro r hr; have hr1 : 1 ≤ r := hr.1; have hr2 : r ≤ 2 := hr.2
      have hpi_le : Real.pi * r ≤ 2 * Real.pi :=
        (mul_le_mul_of_nonneg_left hr2 Real.pi_pos.le).trans_eq (mul_comm _ _)
      have hexp_le : Real.exp (Real.pi * r) - 1 ≤ Real.exp (2 * Real.pi) - 1 := by gcongr
      have hden1 : 0 < Real.exp (Real.pi * r) - 1 := by
        have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos (by linarith : 0 < r)); linarith
      have hw_ge : 1 / (Real.exp (2 * Real.pi) - 1) ≤ r / (Real.exp (Real.pi * r) - 1) :=
        (one_div_le_one_div_of_le hden1 hexp_le).trans (div_le_div_of_nonneg_right hr1 hden1.le)
      have hint_ge : Real.pi / 2 ≤ ‖∫ θ, (e0 : Lp ℂ 2 muI) θ * (aRFun r θ : ℂ) ∂muI‖ ^ 2 := by
        rw [integral_e0_mul_aRFun r, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hcos_int : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 = Real.pi / 2 := by
          rw [integral_cos_sq]
          rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
        have hc_ge : Real.pi / 2 ≤
            ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 * Real.cosh (r * θ) := by
          calc Real.pi / 2 = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 :=
                hcos_int.symm
            _ ≤ ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 * Real.cosh (r * θ) :=
                intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                  ((Real.continuous_cos.pow 2).intervalIntegrable (μ := volume) _ _)
                  ((Real.continuous_cos.pow 2 |>.mul (Real.continuous_cosh.comp
                    (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) _ _)
                  fun θ _ ↦ le_mul_of_one_le_right (sq_nonneg _) <| by
                    linarith [Real.add_one_le_exp (r * θ), Real.add_one_le_exp (-(r * θ)),
                      Real.cosh_eq (r * θ)]
        have hsqrt_ge := mul_le_mul_of_nonneg_left hc_ge (Real.sqrt_nonneg (2 / Real.pi))
        have hsq_val : (Real.sqrt (2 / Real.pi) * (Real.pi / 2)) ^ 2 = Real.pi / 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]
        nlinarith [show (0 : ℝ) ≤ Real.sqrt (2 / Real.pi) * (Real.pi / 2) by positivity]
      calc (1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2)
          ≤ (r / (Real.exp (Real.pi * r) - 1)) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_right hw_ge (by linarith [Real.pi_pos])
        _ ≤ f r := mul_le_mul_of_nonneg_left hint_ge (div_nonneg (by linarith) hden1.le)
    have hc_pos : 0 < (1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2) := by
      have hden2 : 0 < Real.exp (2 * Real.pi) - 1 := by
        have := Real.one_lt_exp_iff.2 (by linarith [Real.pi_pos] : 0 < 2 * Real.pi); linarith
      exact mul_pos (one_div_pos.2 hden2) (half_pos Real.pi_pos)
    have hsub_icc : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hr ↦ zero_lt_one.trans_le hr.1
    have hconst_int : ∫ _ in Set.Icc (1 : ℝ) 2,
        ((1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2) : ℝ) =
        (1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2) := by
      rw [setIntegral_const, Real.volume_real_Icc]; norm_num
    have hmono1 : (1 / (Real.exp (2 * Real.pi) - 1)) * (Real.pi / 2) ≤
        ∫ r in Set.Icc (1 : ℝ) 2, f r :=
      hconst_int ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (integrableOn_e0_cosh_sq_weighted.mono_set hsub_icc) measurableSet_Icc hlow_r
    have hmono2 : ∫ r in Set.Icc (1 : ℝ) 2, f r ≤ ∫ r in Set.Ioi 0, f r := by
      refine setIntegral_mono_set integrableOn_e0_cosh_sq_weighted ?_ hsub_icc.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hden : 0 < Real.exp (Real.pi * r) - 1 := by
        have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hr0); linarith
      dsimp only [f]; positivity
    exact hc_pos.trans_le (hmono1.trans hmono2)
  have hbound : (⟪e0, katoTeven e0⟫_ℂ).re ≤ ‖katoTeven‖ := by
    calc (⟪e0, katoTeven e0⟫_ℂ).re ≤ ‖⟪e0, katoTeven e0⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖e0‖ * ‖katoTeven e0‖ := norm_inner_le_norm (𝕜 := ℂ) e0 (katoTeven e0)
      _ ≤ ‖e0‖ * (‖katoTeven‖ * ‖e0‖) :=
          mul_le_mul_of_nonneg_left (katoTeven.le_opNorm e0) (norm_nonneg _)
      _ = ‖katoTeven‖ := by rw [he0_norm, mul_one, one_mul]
  exact hinner_pos.trans_le hbound

end CosineBasis

/-! ### 4. Abstract trace-residual norm bound (`lem:trace-residual`) -/

section TraceResidual

private theorem re_inner_perp_le_of_traceClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA_pos : 0 ≤ A)
    (hA_tc : IsTraceClass A) {v : H} (hv : ‖v‖ = 1) {w : H} (hvw : ⟪v, w⟫_ℂ = 0) :
    (⟪w, A w⟫_ℂ).re ≤ (A.operatorTrace.re - (⟪v, A v⟫_ℂ).re) * ‖w‖ ^ 2 := by
  classical
  by_cases hw0 : w = 0
  · simp [hw0]
  have hA_pos' : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hA_pos
  have hA_mem :
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    Eq.mp (isTraceClass_def A) hA_tc
  let u : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (norm_nonneg w)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  have hvu : ⟪v, u⟫_ℂ = 0 := by simp [u, hvw]
  have huv : ⟪u, v⟫_ℂ = 0 := inner_eq_zero_symm.2 hvu
  have hv_ne_u : v ≠ u := by
    intro hEq; have h2 : ⟪v, u⟫_ℂ = 0 := hvu
    rw [← hEq, inner_self_eq_norm_sq_to_K, hv] at h2; norm_num at h2
  let s : Set H := {v, u}
  have hs_ortho : Orthonormal ℂ ((↑) : s → H) := by
    rw [orthonormal_iff_ite]; rintro ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : (⟨x, hx⟩ : s) = ⟨y, hy⟩
    · simp only [hxy, ↓reduceIte]; obtain rfl : x = y := congrArg Subtype.val hxy
      rcases hx with rfl | rfl
      · rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
      · rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    · simp only [hxy, ↓reduceIte]; have hne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact hvu
      · exact huv
      · exact (hne rfl).elim
  obtain ⟨ws, bs, hsubs, hbs⟩ := hs_ortho.exists_hilbertBasis_extension
  let iv : ws := ⟨v, hsubs (Set.mem_insert v {u})⟩
  let iu : ws := ⟨u, hsubs (Set.mem_insert_of_mem v rfl)⟩
  have htr := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hA_mem bs
  have hsum_c : Summable fun i : ws ↦ ⟪bs i, A (bs i)⟫_ℂ :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hA_mem bs).of_norm
  have htsum_re : ∑' i : ws, (⟪bs i, A (bs i)⟫_ℂ).re = A.operatorTrace.re := by
    have hre := congrArg Complex.re htr
    rwa [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_c] at hre
  have hfin_le : ∑ i ∈ ({iv, iu} : Finset ws), (⟪bs i, A (bs i)⟫_ℂ).re ≤ A.operatorTrace.re := by
    rw [← htsum_re]
    exact (Complex.reCLM.summable hsum_c).sum_le_tsum _ fun i _ ↦
      hA_pos'.re_inner_nonneg_right (bs i)
  rw [Finset.sum_pair (fun h ↦ hv_ne_u (congrArg Subtype.val h)), hbs] at hfin_le
  have hu_bound : (⟪u, A u⟫_ℂ).re ≤ A.operatorTrace.re - (⟪v, A v⟫_ℂ).re := by
    dsimp only [iv, iu] at hfin_le; linarith
  have hw_eq : w = (‖w‖ : ℂ) • u := by
    dsimp only [u]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0),
      Complex.ofReal_one, one_smul]
  calc (⟪w, A w⟫_ℂ).re = (⟪(‖w‖ : ℂ) • u, A ((‖w‖ : ℂ) • u)⟫_ℂ).re := by conv_lhs => rw [hw_eq]
    _ = ‖w‖ ^ 2 * (⟪u, A u⟫_ℂ).re := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_im, add_zero]; ring
    _ ≤ ‖w‖ ^ 2 * (A.operatorTrace.re - (⟪v, A v⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left hu_bound (sq_nonneg _)
    _ = (A.operatorTrace.re - (⟪v, A v⟫_ℂ).re) * ‖w‖ ^ 2 := mul_comm _ _

private theorem opNorm_le_of_re_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA_pos : 0 ≤ A) {lam : ℝ}
    (hlam_nonneg : 0 ≤ lam) (hquad : ∀ x : H, (⟪x, A x⟫_ℂ).re ≤ lam * ‖x‖ ^ 2) :
    ‖A‖ ≤ lam := by
  have hA_pos' : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hA_pos
  have hA_symm : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA_pos'.isSelfAdjoint.isSymmetric
  refine ContinuousLinearMap.opNorm_le_bound A hlam_nonneg fun x ↦ ?_
  by_cases hAx : A x = 0
  · rw [hAx, norm_zero]; exact mul_nonneg hlam_nonneg (norm_nonneg x)
  have hform_t : ∀ t : ℝ, 0 ≤ (⟪x, A x⟫_ℂ).re + 2 * t * ‖A x‖ ^ 2 +
      t ^ 2 * (⟪A x, A (A x)⟫_ℂ).re := fun t ↦ by
    have hy : 0 ≤ (⟪x + (t : ℂ) • A x, A (x + (t : ℂ) • A x)⟫_ℂ).re :=
      hA_pos'.re_inner_nonneg_right _
    have hexp : ⟪x + (t : ℂ) • A x, A (x + (t : ℂ) • A x)⟫_ℂ =
        ⟪x, A x⟫_ℂ + (t : ℂ) * ⟪A x, A x⟫_ℂ + (t : ℂ) * ⟪A x, A x⟫_ℂ +
          ((t : ℂ) ^ 2) * ⟪A x, A (A x)⟫_ℂ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← hA_symm x (A x)]
      ring
    rw [hexp] at hy
    have hax_sq : (⟪A x, A x⟫_ℂ).re = ‖A x‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (A x)).symm
    have hy' : 0 ≤ (⟪x, A x⟫_ℂ).re + t * (⟪A x, A x⟫_ℂ).re + t * (⟪A x, A x⟫_ℂ).re +
        t ^ 2 * (⟪A x, A (A x)⟫_ℂ).re := by
      simpa [Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow] using hy
    rw [hax_sq] at hy'; linarith
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · have h1 := hform_t (-1); have hx_le := hquad x; have hAx_le := hquad (A x)
    rw [← hlam0, zero_mul] at hx_le hAx_le
    exact (hAx (norm_eq_zero.1 (by nlinarith [norm_nonneg (A x)]))).elim
  · have h1 := hform_t (-lam⁻¹); have hx_le := hquad x; have hAx_le := hquad (A x)
    have h2 : 0 ≤ lam * ‖x‖ ^ 2 - 2 * lam⁻¹ * ‖A x‖ ^ 2 + (lam⁻¹) ^ 2 * (lam * ‖A x‖ ^ 2) := by
      have hpos_t : 0 ≤ (-lam⁻¹) ^ 2 := sq_nonneg _; nlinarith
    have hid : (lam⁻¹) ^ 2 * (lam * ‖A x‖ ^ 2) = lam⁻¹ * ‖A x‖ ^ 2 := by field_simp [hlam_pos.ne']
    have h3 : lam⁻¹ * ‖A x‖ ^ 2 ≤ lam * ‖x‖ ^ 2 := by linarith
    have h4 : ‖A x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2 := by
      calc ‖A x‖ ^ 2 = lam * (lam⁻¹ * ‖A x‖ ^ 2) := by field_simp [hlam_pos.ne']
        _ ≤ lam * (lam * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hlam_pos.le
        _ = (lam * ‖x‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hlam_nonneg (norm_nonneg x)) h4

/-- **Lemma (`lem:trace-residual`)**: If $A$ is a nonnegative trace-class operator on a Hilbert
space $H$ and $v \in H$ is a unit vector, with $a = \langle v, A v \rangle$,
$\rho = \|(I - v \otimes v) A v\|$, and $\tau = \mathrm{Tr}\,A$, then
$$\|A\| \le \frac{\tau + \sqrt{(2a - \tau)^2 + 4\rho^2}}{2}.$$ -/
theorem opNorm_le_of_trace_residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA_pos : 0 ≤ A) (hA_tc : IsTraceClass A) {v : H} (hv : ‖v‖ = 1) :
    let a := (⟪v, A v⟫_ℂ).re
    let ρ := ‖(1 - InnerProductSpace.rankOne ℂ v v) (A v)‖
    let τ := A.operatorTrace.re
    ‖A‖ ≤ (τ + Real.sqrt ((2 * a - τ) ^ 2 + 4 * ρ ^ 2)) / 2 := by
  dsimp only
  set a : ℝ := (⟪v, A v⟫_ℂ).re
  set ρ : ℝ := ‖(1 - InnerProductSpace.rankOne ℂ v v) (A v)‖
  set τ : ℝ := A.operatorTrace.re
  have hA_pos' : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hA_pos
  have hA_symm : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA_pos'.isSelfAdjoint.isSymmetric
  have ha_nonneg : 0 ≤ a := hA_pos'.re_inner_nonneg_right v
  let s : ℝ := Real.sqrt ((2 * a - τ) ^ 2 + 4 * ρ ^ 2); let lam : ℝ := (τ + s) / 2
  have hs_sq : s ^ 2 = (2 * a - τ) ^ 2 + 4 * ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hs_abs : |2 * a - τ| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hlam_sub_a : 0 ≤ lam - a := by
    have h1 := (le_abs_self (2 * a - τ)).trans hs_abs; dsimp only [lam]; linarith
  have hlam_sub_ta : 0 ≤ lam - (τ - a) := by
    have h1 := (neg_le_abs (2 * a - τ)).trans hs_abs; dsimp only [lam]; linarith
  have hlam_nonneg : 0 ≤ lam := by linarith
  have hlam_prod : (lam - a) * (lam - (τ - a)) = ρ ^ 2 := by
    rw [show (lam - a) * (lam - (τ - a)) = (s ^ 2 - (2 * a - τ) ^ 2) / 4 from by
      dsimp only [lam]; ring, hs_sq]; ring
  refine opNorm_le_of_re_inner_le hA_pos hlam_nonneg fun x ↦ ?_
  let z : ℂ := ⟪v, x⟫_ℂ; let w : H := x - z • v
  have hvw : ⟪v, w⟫_ℂ = 0 := by
    dsimp only [w, z]; rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  have hnorm_sq : ‖x‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
    have hx : x = z • v + w := by dsimp only [w]; abel
    have horth : ⟪z • v, w⟫_ℂ = 0 := by rw [inner_smul_left, hvw, mul_zero]
    simp [hx, @norm_add_sq ℂ, horth, norm_smul, hv]
  have hxw_inner : ⟪x, A x⟫_ℂ =
      ⟪z • v, A (z • v)⟫_ℂ + ⟪z • v, A w⟫_ℂ + ⟪w, A (z • v)⟫_ℂ + ⟪w, A w⟫_ℂ := by
    have hx : x = z • v + w := by dsimp only [w]; abel
    conv_lhs => rw [hx]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  have hcross_re : (⟪z • v, A w⟫_ℂ + ⟪w, A (z • v)⟫_ℂ).re = 2 * (z * ⟪w, A v⟫_ℂ).re := by
    have h1 : ⟪z • v, A w⟫_ℂ = starRingEnd ℂ ⟪w, A (z • v)⟫_ℂ := by
      rw [← hA_symm (z • v) w, inner_conj_symm]
    rw [h1, Complex.add_re, Complex.conj_re, map_smul, inner_smul_right]; ring
  have hwav : ⟪w, A v⟫_ℂ = ⟪w, (1 - InnerProductSpace.rankOne ℂ v v) (A v)⟫_ℂ := by
    simp [inner_eq_zero_symm.2 hvw]
  have hcross_bound : (⟪z • v, A w⟫_ℂ + ⟪w, A (z • v)⟫_ℂ).re ≤ 2 * ρ * ‖z‖ * ‖w‖ := by
    rw [hcross_re]
    have hre_le : (z * ⟪w, A v⟫_ℂ).re ≤ ‖z‖ * ρ * ‖w‖ := by
      calc (z * ⟪w, A v⟫_ℂ).re ≤ ‖z * ⟪w, A v⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖⟪w, (1 - InnerProductSpace.rankOne ℂ v v) (A v)⟫_ℂ‖ := by rw [norm_mul, hwav]
        _ ≤ ‖z‖ * (‖w‖ * ρ) := by gcongr; exact norm_inner_le_norm _ _
        _ = ‖z‖ * ρ * ‖w‖ := by ring
    linarith
  have hvv_re : (⟪z • v, A (z • v)⟫_ℂ).re = a * ‖z‖ ^ 2 := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    dsimp only [a]; ring
  have hww_bound := re_inner_perp_le_of_traceClass hA_pos hA_tc hv hvw
  have h_amgm : 2 * ρ * ‖z‖ * ‖w‖ ≤ (lam - a) * ‖z‖ ^ 2 + (lam - (τ - a)) * ‖w‖ ^ 2 := by
    have hsqrt_prod : Real.sqrt (lam - a) * Real.sqrt (lam - (τ - a)) = ρ := by
      rw [← Real.sqrt_mul hlam_sub_a, hlam_prod, Real.sqrt_sq (norm_nonneg _)]
    have hsq := two_mul_le_add_sq (Real.sqrt (lam - a) * ‖z‖) (Real.sqrt (lam - (τ - a)) * ‖w‖)
    rw [mul_pow, mul_pow, Real.sq_sqrt hlam_sub_a, Real.sq_sqrt hlam_sub_ta] at hsq
    calc 2 * ρ * ‖z‖ * ‖w‖
        = 2 * (Real.sqrt (lam - a) * ‖z‖) * (Real.sqrt (lam - (τ - a)) * ‖w‖) := by
          rw [← hsqrt_prod]; ring
      _ ≤ (lam - a) * ‖z‖ ^ 2 + (lam - (τ - a)) * ‖w‖ ^ 2 := hsq
  calc (⟪x, A x⟫_ℂ).re
      = (⟪z • v, A (z • v)⟫_ℂ).re + (⟪z • v, A w⟫_ℂ + ⟪w, A (z • v)⟫_ℂ).re +
          (⟪w, A w⟫_ℂ).re := by rw [hxw_inner]; simp [add_assoc]
    _ ≤ a * ‖z‖ ^ 2 + 2 * ρ * ‖z‖ * ‖w‖ + (τ - a) * ‖w‖ ^ 2 := by linarith
    _ ≤ lam * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by linarith
    _ = lam * ‖x‖ ^ 2 := by rw [hnorm_sq]

end TraceResidual

end Papers.arxiv_2608_07805
