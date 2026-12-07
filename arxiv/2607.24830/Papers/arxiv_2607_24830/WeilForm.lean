module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weil's Explicit-Formula Quadratic Form and Screw Kernel Components

Formalizes the screw kernel decomposition, small-argument asymptotic expansions, and the
sesquilinear and real Weil quadratic forms on `H₀¹(-a, a)` from Kim, Hong, Kim, Choi, Jang,
and Kim (`arXiv:2607.24830v3`, Sections 2.1–2.2).

## Main declarations

* **Screw kernel components**: `lambdaL` (`continuous_lambdaL`), `archScrewKernel`
  (`continuous_archScrewKernel`), `poleScrewKernel` (`isBigO_poleScrewKernel_add_sq`),
  `primeScrewKernel` (`primeScrewKernel_eq_sum`, `primeScrewKernel_eq_zero_of_abs_le_log_two`,
  `primeScrewKernel_sub_eq_zero_of_two_mul_le_log_two`), and `zetaScrewKernel`
  (`zetaScrewKernel_eq_arch_add_pole_of_abs_le_log_two`).
* **Gauss digamma values & small-`t` asymptotics**: `digamma_one_fourth`,
  `digamma_three_fourths`, `headLinearCoeff`, `zetaLinearCoeff`, `zetaQuadCoeff`,
  `isBigO_lambdaL_small_t`, `isBigO_archScrewKernel_small_t`,
  `isBigO_zetaScrewKernel_small_t`, `isBigO_zetaScrewKernel_nhds_zero`.
* **Weil forms & witnesses on `H₀¹(-a, a)`**: `weilBilinearForm`, `weilQuadraticForm`,
  `IsInRealH1Zero`, `realWeilBilinearForm`, `realWeilBilinearForm_eq_re`,
  `integrableOn_weilBilinearForm_integrand`, `star_weilBilinearForm`,
  `weilBilinearForm_self_im`, `weilBilinearForm_add_left`, `weilBilinearForm_add_right`,
  `weilBilinearForm_smul_left`, `weilBilinearForm_smul_right`, `weilQuadraticForm_smul`,
  `weilBilinearForm_zetaScrewKernel_eq`, `weilBilinearForm_primeScrewKernel_eq_zero`,
  `weilBilinearForm_zetaScrewKernel_eq_arch_add_pole`,
  `weilQuadraticForm_zetaScrewKernel_eq_arch_add_pole`, `isInH1ZeroInterval_quarticBump_symm`,
  `realQuarticBump`, `isInRealH1Zero_realQuarticBump`,
  `weilQuadraticForm_neg_sq_quarticBump_pos`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 2.1 (Weil form & screw kernel) and Section 3.2 (`\tag{R2}`): `lambdaL`,
  `archScrewKernel`, `poleScrewKernel`, `primeScrewKernel`, `zetaScrewKernel`,
  `digamma_one_fourth`, `digamma_three_fourths`, `isBigO_lambdaL_small_t`,
  `isBigO_archScrewKernel_small_t`, `isBigO_zetaScrewKernel_small_t`,
  `isBigO_zetaScrewKernel_nhds_zero`, `weilBilinearForm`, `weilQuadraticForm`,
  `realWeilBilinearForm`.
* Section 2.2 (Prime-free window `2a < log 2`): `primeScrewKernel_eq_zero_of_abs_le_log_two`,
  `primeScrewKernel_sub_eq_zero_of_two_mul_le_log_two`,
  `weilBilinearForm_primeScrewKernel_eq_zero`,
  `weilBilinearForm_zetaScrewKernel_eq_arch_add_pole`.
-/

public section

namespace Papers.arxiv_2607_24830

open Asymptotics Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Screw kernel components -/

section ScrewKernels

/-- Archimedean Hurwitz-type exponential series appearing in the screw function of an
`L`-function with real gamma shift `ν`. -/
noncomputable def lambdaL (ν t : ℝ) : ℝ :=
  ∑' n : ℕ, (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2
/-- Definitional unfolding of `lambdaL`. -/
theorem lambdaL_def (ν t : ℝ) : lambdaL ν t =
    ∑' n : ℕ, (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2 := by rfl
/-- Pointwise evaluation of `lambdaL`. -/
@[simp, grind =]
theorem lambdaL_apply (ν t : ℝ) : lambdaL ν t =
    ∑' n : ℕ, (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2 := by rfl

private lemma inv_add_pos_sq_summable {ν : ℝ} (hν : 0 < ν) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + ν) ^ 2 := by
  have h1 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr
      fun n ↦ by push_cast; rfl
  let c : ℝ := 4 * max (1 / ν ^ 2) 1
  refine (h1.mul_left c).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rcases n with _ | n
  · simp only [CharP.cast_eq_zero, zero_add, one_pow, div_one, mul_one, c]
    linarith [le_max_left (1 / ν ^ 2) 1, show 0 ≤ max (1 / ν ^ 2) 1 by positivity]
  · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have h4 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + ν) ^ 2 ≤ 4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h4.trans ((div_le_div_of_nonneg_right
      (by dsimp [c]; linarith [le_max_right (1 / ν ^ 2) 1]) (by positivity)).trans_eq
      (mul_one_div c _).symm)

/-- For `ν > 0` and every `t : ℝ`, the defining series of `lambdaL ν t` is summable. -/
theorem summable_lambdaL_term {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    Summable fun n : ℕ ↦ (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2 :=
  (inv_add_pos_sq_summable hν).of_nonneg_of_le
    (fun n ↦ div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [abs_nonneg t]))) (sq_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right
      (by linarith [Real.exp_nonneg (-2 * ((n : ℝ) + ν) * |t|)]) (sq_nonneg _))
/-- `lambdaL ν` is an even function of `t`. -/
theorem lambdaL_neg (ν t : ℝ) : lambdaL ν (-t) = lambdaL ν t := by
  simp only [lambdaL_apply, abs_neg]
/-- `lambdaL ν` vanishes at `t = 0`. -/
theorem lambdaL_zero (ν : ℝ) : lambdaL ν 0 = 0 := by simp [lambdaL_apply]
/-- For `ν > 0`, `lambdaL ν t` is nonnegative for all `t : ℝ`. -/
theorem lambdaL_nonneg {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 ≤ lambdaL ν t :=
  tsum_nonneg fun n ↦ div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by nlinarith [abs_nonneg t]))) (sq_nonneg _)
/-- For `ν > 0`, `lambdaL ν` is globally continuous on `ℝ`. -/
theorem continuous_lambdaL {ν : ℝ} (hν : 0 < ν) : Continuous (lambdaL ν) := by
  refine continuous_tsum (u := fun n : ℕ ↦ 1 / ((n : ℝ) + ν) ^ 2)
    (fun n ↦ by fun_prop) (inv_add_pos_sq_summable hν) (fun n t ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by nlinarith [abs_nonneg t]))) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-2 * ((n : ℝ) + ν) * |t|)])
    (sq_nonneg _)

/-- The Archimedean contribution to the screw kernel for an `L`-function with gamma shift `ν`
and conductor `q`. -/
noncomputable def archScrewKernel (ν q t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * lambdaL ν t - ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2) * |t|
/-- Definitional unfolding of `archScrewKernel`. -/
theorem archScrewKernel_def (ν q t : ℝ) : archScrewKernel ν q t =
    -(1 / 4 : ℝ) * lambdaL ν t -
      ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2) * |t| := by rfl
/-- Pointwise evaluation of `archScrewKernel`. -/
@[simp, grind =]
theorem archScrewKernel_apply (ν q t : ℝ) : archScrewKernel ν q t =
    -(1 / 4 : ℝ) * lambdaL ν t -
      ((Real.digamma ν - Real.log Real.pi + Real.log q) / 2) * |t| := by rfl
/-- `archScrewKernel ν q` is an even function of `t`. -/
theorem archScrewKernel_neg (ν q t : ℝ) :
    archScrewKernel ν q (-t) = archScrewKernel ν q t := by
  simp only [archScrewKernel_apply, lambdaL_neg, abs_neg]
/-- `archScrewKernel ν q` vanishes at `t = 0`. -/
theorem archScrewKernel_zero (ν q : ℝ) : archScrewKernel ν q 0 = 0 := by
  simp [archScrewKernel_apply]
/-- For `ν > 0`, `archScrewKernel ν q` is globally continuous on `ℝ`. -/
theorem continuous_archScrewKernel {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    Continuous (archScrewKernel ν q) := by
  have hc := continuous_lambdaL hν; unfold archScrewKernel; fun_prop

/-- The pole contribution `-4 * (exp (|t| / 2) + exp (-|t| / 2) - 2)` to the Riemann zeta
screw kernel. -/
noncomputable def poleScrewKernel (t : ℝ) : ℝ :=
  -4 * (Real.exp (|t| / 2) + Real.exp (-|t| / 2) - 2)
/-- Definitional unfolding of `poleScrewKernel`. -/
theorem poleScrewKernel_def (t : ℝ) : poleScrewKernel t =
    -4 * (Real.exp (|t| / 2) + Real.exp (-|t| / 2) - 2) := by rfl
/-- Pointwise evaluation of `poleScrewKernel`. -/
@[simp, grind =]
theorem poleScrewKernel_apply (t : ℝ) : poleScrewKernel t =
    -4 * (Real.exp (|t| / 2) + Real.exp (-|t| / 2) - 2) := by rfl
/-- `poleScrewKernel` is an even function of `t`. -/
theorem poleScrewKernel_neg (t : ℝ) : poleScrewKernel (-t) = poleScrewKernel t := by
  simp only [poleScrewKernel_apply, abs_neg]
/-- `poleScrewKernel` vanishes at `t = 0`. -/
theorem poleScrewKernel_zero : poleScrewKernel 0 = 0 := by simp [poleScrewKernel_apply]; ring
/-- `poleScrewKernel t` is nonpositive for all `t : ℝ`. -/
theorem poleScrewKernel_nonpos (t : ℝ) : poleScrewKernel t ≤ 0 := by
  rw [poleScrewKernel_apply]
  linarith [Real.add_one_le_exp (|t| / 2), Real.add_one_le_exp (-|t| / 2)]
/-- `poleScrewKernel` is globally continuous on `ℝ`. -/
theorem continuous_poleScrewKernel : Continuous poleScrewKernel := by
  unfold poleScrewKernel; fun_prop

private lemma poleScrewKernel_eq_no_abs (t : ℝ) :
    poleScrewKernel t = -4 * (Real.exp (t / 2) + Real.exp (-t / 2) - 2) := by
  rw [poleScrewKernel_apply]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]; ring_nf

/-- Small-`t` Taylor expansion of `poleScrewKernel`: `poleScrewKernel t = -t ^ 2 + O(t ^ 4)`
as `t → 0`. -/
theorem isBigO_poleScrewKernel_add_sq :
    (fun t : ℝ ↦ poleScrewKernel t + t ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2)] with t ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
  have hpos_bound : |t / 2| ≤ 1 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hp := Real.exp_bound hpos_bound (n := 4) (by decide)
  have hn := Real.exp_bound (by rw [neg_div, abs_neg]; exact hpos_bound : |-t / 2| ≤ 1)
    (n := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hp hn
  rw [(show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]),
    (show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial])] at hp hn
  have hcomb := (abs_add_le
    (Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6))
    (Real.exp (-t / 2) - (1 + -t / 2 + (-t / 2) ^ 2 / 2 + (-t / 2) ^ 3 / 6))).trans
    (add_le_add hp hn)
  rw [(show (Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6)) +
      (Real.exp (-t / 2) - (1 + -t / 2 + (-t / 2) ^ 2 / 2 + (-t / 2) ^ 3 / 6)) =
      Real.exp (t / 2) + Real.exp (-t / 2) - (2 + t ^ 2 / 4) by ring),
    neg_div, abs_neg, abs_div, (show |(2 : ℝ)| = 2 by norm_num), div_pow,
    (show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring), sq_abs] at hcomb
  have hcomb' : |Real.exp (t / 2) + Real.exp (-t / 2) - (2 + t ^ 2 / 4)| ≤ (5 / 768) * t ^ 4 :=
    (by ring_nf : |Real.exp (t / 2) + Real.exp (-t / 2) - (2 + t ^ 2 / 4)| =
      |Real.exp (t / 2) + Real.exp (-(t / 2)) - (2 + t ^ 2 / 4)|) ▸
      hcomb.trans_eq (by norm_num; ring)
  have habs_eq : |(-4 * (Real.exp (t / 2) + Real.exp (-t / 2) - 2)) + t ^ 2| =
      4 * |Real.exp (t / 2) + Real.exp (-t / 2) - (2 + t ^ 2 / 4)| := by
    rw [(show -4 * (Real.exp (t / 2) + Real.exp (-t / 2) - 2) + t ^ 2 =
      (-4) * (Real.exp (t / 2) + Real.exp (-t / 2) - (2 + t ^ 2 / 4)) by ring), abs_mul]
    norm_num
  rw [poleScrewKernel_eq_no_abs, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ t ^ 4), habs_eq]
  have ht4 : 0 ≤ t ^ 4 := by positivity
  linarith

/-- The von Mangoldt prime-power contribution to the Riemann zeta screw kernel. -/
noncomputable def primeScrewKernel (t : ℝ) : ℝ :=
  ∑' n : ℕ, if 2 ≤ n then
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) else 0

/-- Definitional unfolding of `primeScrewKernel`. -/
theorem primeScrewKernel_def (t : ℝ) : primeScrewKernel t = ∑' n : ℕ, if 2 ≤ n then
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) else 0 := by rfl

/-- Pointwise evaluation of `primeScrewKernel`. -/
@[simp, grind =]
theorem primeScrewKernel_apply (t : ℝ) : primeScrewKernel t = ∑' n : ℕ, if 2 ≤ n then
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) else 0 := by rfl

/-- Every summand of `primeScrewKernel t` with `n > ⌊Real.exp |t|⌋₊` vanishes identically. -/
theorem primeScrewKernel_term_eq_zero_of_floor_lt {t : ℝ} {n : ℕ} (hn : ⌊Real.exp |t|⌋₊ < n) :
    (if 2 ≤ n then
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) else 0) = 0 := by
  by_cases h2 : 2 ≤ n
  · have hlog : |t| < Real.log (n : ℝ) := by
      rw [← Real.log_exp |t|]; exact Real.log_lt_log (Real.exp_pos |t|) (Nat.lt_of_floor_lt hn)
    rw [ite_eq_left_iff.mpr (fun hn2 ↦ (hn2 h2).elim),
      max_eq_left (sub_nonpos.mpr hlog.le), mul_zero]
  · exact ite_eq_right_iff.mpr (fun hn2 ↦ (h2 hn2).elim)

/-- The series defining `primeScrewKernel t` has finite support. -/
theorem finite_support_primeScrewKernel_term (t : ℝ) :
    (Function.support fun n : ℕ ↦ if 2 ≤ n then
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n)
      else 0).Finite := by
  refine (Finset.finite_toSet (Finset.range (⌊Real.exp |t|⌋₊ + 1))).subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  exact hn (primeScrewKernel_term_eq_zero_of_floor_lt (Nat.lt_of_succ_le hle))

/-- For every `t : ℝ`, the series defining `primeScrewKernel t` is summable. -/
theorem summable_primeScrewKernel_term (t : ℝ) :
    Summable fun n : ℕ ↦ if 2 ≤ n then
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.Icc 2 ⌊Real.exp |t|⌋₊) fun n hn ↦ ?_
  by_cases h2 : 2 ≤ n
  · simp only [Finset.mem_Icc, not_and, not_le] at hn
    exact primeScrewKernel_term_eq_zero_of_floor_lt (hn h2)
  · exact ite_eq_right_iff.mpr fun hn2 ↦ (h2 hn2).elim

private lemma primeScrewKernel_eq_sum_of_le {t : ℝ} {N : ℕ} (hN : ⌊Real.exp |t|⌋₊ ≤ N) :
    primeScrewKernel t = ∑ n ∈ Finset.Icc 2 N,
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) := by
  rw [primeScrewKernel_apply, tsum_eq_sum (s := Finset.Icc 2 N)]
  · exact Finset.sum_congr rfl fun n hn ↦
      ite_eq_left_iff.mpr fun h2 ↦ (h2 (Finset.mem_Icc.mp hn).1).elim
  · intro n hn
    by_cases h2 : 2 ≤ n
    · simp only [Finset.mem_Icc, not_and, not_le] at hn
      exact primeScrewKernel_term_eq_zero_of_floor_lt (lt_of_le_of_lt hN (hn h2))
    · exact ite_eq_right_iff.mpr fun hn2 ↦ (h2 hn2).elim

/-- Finite-sum representation of `primeScrewKernel t` truncated at `⌊Real.exp |t|⌋₊`. -/
theorem primeScrewKernel_eq_sum (t : ℝ) :
    primeScrewKernel t = ∑ n ∈ Finset.Icc 2 ⌊Real.exp |t|⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) :=
  primeScrewKernel_eq_sum_of_le le_rfl

/-- `primeScrewKernel` is an even function of `t`. -/
theorem primeScrewKernel_neg (t : ℝ) : primeScrewKernel (-t) = primeScrewKernel t := by
  simp only [primeScrewKernel_apply, abs_neg]

/-- `primeScrewKernel` vanishes at `t = 0`. -/
theorem primeScrewKernel_zero : primeScrewKernel 0 = 0 := by
  rw [primeScrewKernel_eq_sum, show ⌊Real.exp |(0 : ℝ)|⌋₊ = 1 by simp]; simp

/-- `primeScrewKernel t` is nonnegative for all `t : ℝ`. -/
theorem primeScrewKernel_nonneg (t : ℝ) : 0 ≤ primeScrewKernel t :=
  primeScrewKernel_eq_sum t ▸ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (le_max_left _ _)

/-- `primeScrewKernel` is globally continuous on `ℝ`. -/
theorem continuous_primeScrewKernel : Continuous primeScrewKernel := by
  rw [continuous_iff_continuousAt]; intro t₀
  have hg_cont : Continuous fun t : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊Real.exp (|t₀| + 1)⌋₊,
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max 0 (|t| - Real.log n) := by fun_prop
  refine hg_cont.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have habs : |t| ≤ |t₀| + 1 :=
    (show |t| = |(t - t₀) + t₀| by ring_nf) ▸ (abs_add_le _ _).trans (by linarith)
  exact (primeScrewKernel_eq_sum_of_le (Nat.floor_mono (Real.exp_le_exp.mpr habs))).symm

/-- `primeScrewKernel t = 0` whenever `|t| ≤ Real.log 2`. -/
theorem primeScrewKernel_eq_zero_of_abs_le_log_two {t : ℝ} (ht : |t| ≤ Real.log 2) :
    primeScrewKernel t = 0 := by
  rw [primeScrewKernel_eq_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hlog : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  rw [max_eq_left (by linarith), mul_zero]

/-- **Prime-free window on differences**: if `2 * a ≤ Real.log 2` and `x, y ∈ Set.Icc (-a) a`,
then `primeScrewKernel (x - y) = 0`. -/
theorem primeScrewKernel_sub_eq_zero_of_two_mul_le_log_two {a x y : ℝ}
    (ha : 2 * a ≤ Real.log 2) (hx : x ∈ Set.Icc (-a) a) (hy : y ∈ Set.Icc (-a) a) :
    primeScrewKernel (x - y) = 0 :=
  primeScrewKernel_eq_zero_of_abs_le_log_two
    (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)

/-- The full Riemann zeta screw kernel, combining the Archimedean term at `(ν, q) = (1 / 4, 1)`,
the pole term, and the von Mangoldt prime-power sum. -/
noncomputable def zetaScrewKernel (t : ℝ) : ℝ :=
  archScrewKernel (1 / 4) 1 t + poleScrewKernel t + primeScrewKernel t

/-- Definitional unfolding of `zetaScrewKernel`. -/
theorem zetaScrewKernel_def (t : ℝ) : zetaScrewKernel t =
    archScrewKernel (1 / 4) 1 t + poleScrewKernel t + primeScrewKernel t := by rfl

/-- Pointwise evaluation of `zetaScrewKernel`. -/
@[simp, grind =]
theorem zetaScrewKernel_apply (t : ℝ) : zetaScrewKernel t =
    archScrewKernel (1 / 4) 1 t + poleScrewKernel t + primeScrewKernel t := by rfl

/-- `zetaScrewKernel` is an even function of `t`. -/
theorem zetaScrewKernel_neg (t : ℝ) : zetaScrewKernel (-t) = zetaScrewKernel t := by
  simp only [zetaScrewKernel_apply, archScrewKernel_neg, poleScrewKernel_neg, primeScrewKernel_neg]

/-- `zetaScrewKernel` vanishes at `t = 0`. -/
theorem zetaScrewKernel_zero : zetaScrewKernel 0 = 0 := by
  rw [zetaScrewKernel_apply, archScrewKernel_zero, poleScrewKernel_zero, primeScrewKernel_zero]
  norm_num

/-- `zetaScrewKernel` is globally continuous on `ℝ`. -/
theorem continuous_zetaScrewKernel : Continuous zetaScrewKernel := by
  have ha := continuous_archScrewKernel (by norm_num : (0 : ℝ) < 1 / 4) 1
  have hp := continuous_poleScrewKernel; have hpr := continuous_primeScrewKernel
  unfold zetaScrewKernel; fun_prop

/-- On the prime-free window `|t| ≤ Real.log 2`, `zetaScrewKernel t` reduces to the sum of the
Archimedean and pole contributions. -/
theorem zetaScrewKernel_eq_arch_add_pole_of_abs_le_log_two {t : ℝ} (ht : |t| ≤ Real.log 2) :
    zetaScrewKernel t = archScrewKernel (1 / 4) 1 t + poleScrewKernel t := by
  rw [zetaScrewKernel_apply, primeScrewKernel_eq_zero_of_abs_le_log_two ht, add_zero]

end ScrewKernels

/-! ### Gauss digamma special values and small-`t` asymptotic expansions -/

section SmallTAsymptotics

private lemma one_fourth_ne_int (n : ℤ) : (1 / 4 : ℂ) ≠ (n : ℂ) := by
  intro h
  have h4 := congrArg (· * 4) h; norm_num at h4
  have hre := congrArg Complex.re h4
  simp only [Complex.one_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im] at hre
  norm_num at hre
  have hz : (n : ℝ) * 4 = 1 := hre.symm
  have hz' : n * 4 = 1 := by exact_mod_cast hz
  omega

private lemma half_add_nat_ne_zero (m : ℕ) : (2 : ℂ) * (1 / 4 : ℂ) ≠ -(m : ℂ) := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re] at hre
  norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma complex_digamma_one_fourth_and_three_fourths :
    Complex.digamma (1 / 4) =
      -(Real.eulerMascheroniConstant : ℂ) - (Real.pi : ℂ) / 2 - 3 * Complex.log 2 ∧
    Complex.digamma (3 / 4) =
      -(Real.eulerMascheroniConstant : ℂ) + (Real.pi : ℂ) / 2 - 3 * Complex.log 2 := by
  have hdup := Complex.digamma_two_mul half_add_nat_ne_zero
  rw [show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by ring,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by ring, Complex.digamma_one_half] at hdup
  have href := Complex.digamma_one_sub one_fourth_ne_int
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 / 2).ne')
  rw [show (1 : ℂ) - (1 / 4 : ℂ) = 3 / 4 by ring, hcot, mul_one] at href
  exact ⟨by linear_combination -hdup - (1 / 2 : ℂ) * href,
    by linear_combination -hdup + (1 / 2 : ℂ) * href⟩

/-- Gauss's digamma special value at `1 / 4`:
`Real.digamma (1 / 4) = -γ - π / 2 - 3 * log 2`. -/
theorem digamma_one_fourth :
    Real.digamma (1 / 4) = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal, show ((1 / 4 : ℝ) : ℂ) = 1 / 4 by push_cast; rfl,
    complex_digamma_one_fourth_and_three_fourths.1]
  push_cast; rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]

/-- Gauss's digamma special value at `3 / 4`:
`Real.digamma (3 / 4) = -γ + π / 2 - 3 * log 2`. -/
theorem digamma_three_fourths :
    Real.digamma (3 / 4) = -Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal, show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by push_cast; rfl,
    complex_digamma_one_fourth_and_three_fourths.2]
  push_cast; rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]

/-- The universal linear head coefficient `B(ν) = 2 - 2γ - 2ψ(ν) - 2 log 2` in the small-`t`
expansion of `lambdaL ν t`. -/
noncomputable def headLinearCoeff (ν : ℝ) : ℝ :=
  2 - 2 * Real.eulerMascheroniConstant - 2 * Real.digamma ν - 2 * Real.log 2

/-- Definitional unfolding of `headLinearCoeff`. -/
theorem headLinearCoeff_def (ν : ℝ) : headLinearCoeff ν =
    2 - 2 * Real.eulerMascheroniConstant - 2 * Real.digamma ν - 2 * Real.log 2 := by rfl

/-- Pointwise evaluation of `headLinearCoeff`. -/
@[simp, grind =]
theorem headLinearCoeff_apply (ν : ℝ) : headLinearCoeff ν =
    2 - 2 * Real.eulerMascheroniConstant - 2 * Real.digamma ν - 2 * Real.log 2 := by rfl

/-- The linear coefficient `(γ + log (2π) - 1) / 2` in the small-`t` expansion of
`zetaScrewKernel`. -/
noncomputable def zetaLinearCoeff : ℝ :=
  (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1) / 2

/-- Definitional unfolding of `zetaLinearCoeff`. -/
theorem zetaLinearCoeff_def :
    zetaLinearCoeff = (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1) / 2 := by rfl

/-- The quadratic coefficient `-7 / 8` in the small-`t` expansion of `zetaScrewKernel`. -/
noncomputable def zetaQuadCoeff : ℝ := -7 / 8

/-- Definitional unfolding of `zetaQuadCoeff`. -/
theorem zetaQuadCoeff_def : zetaQuadCoeff = -7 / 8 := by rfl

private lemma norm_le_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {δ C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf_cont : ContinuousOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hderiv : ∀ r ∈ Set.Ioo 0 δ, HasDerivAt f (f' r) r)
    (hbound : ∀ r ∈ Set.Ioo 0 δ, ‖f' r‖ ≤ C * r ^ k) :
    ∀ t ∈ Set.Ioo 0 δ, ‖f t‖ ≤ C * t ^ (k + 1) := by
  intro t ⟨ht0, htδ⟩
  have hMVI : ∀ ε ∈ Set.Ioo (0 : ℝ) t, ‖f t - f ε‖ ≤ C * t ^ (k + 1) := fun ε ⟨hε0, hεt⟩ ↦ by
    have hderiv_w : ∀ r ∈ Set.Icc ε t, HasDerivWithinAt f (f' r) (Set.Icc ε t) r := fun r hr ↦
      (hderiv r ⟨lt_of_lt_of_le hε0 hr.1, hr.2.trans_lt htδ⟩).hasDerivWithinAt
    have hnorm : ∀ r ∈ Set.Icc ε t, ‖f' r‖ ≤ C * t ^ k := fun r hr ↦
      (hbound r ⟨lt_of_lt_of_le hε0 hr.1, hr.2.trans_lt htδ⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lt_of_lt_of_le hε0 hr.1).le hr.2 k) hC)
    have hconv := (convex_Icc ε t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_w hnorm
      (left_mem_Icc.mpr hεt.le) (right_mem_Icc.mpr hεt.le)
    have hte : ‖t - ε‖ ≤ t := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hεt)]; linarith
    exact hconv.trans ((mul_le_mul_of_nonneg_left hte
      (mul_nonneg hC (pow_nonneg ht0.le k))).trans_eq (by ring))
  have htend : Tendsto (fun ε : ℝ ↦ ‖f t - f ε‖) (𝓝[>] 0) (𝓝 ‖f t - f 0‖) :=
    (tendsto_const_nhds.sub
      ((hf_cont 0 (by simp)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))).norm
  have hle := le_of_tendsto htend
    (by filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε; exact hMVI ε hε)
  rwa [hf0, sub_zero] at hle

private lemma hasDerivAt_lambdaL_one {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lambdaL 1) (-2 * Real.log (1 - Real.exp (-2 * t))) t := by
  let a : ℝ := t / 2; have ha : 0 < a := half_pos ht
  let g : ℕ → ℝ → ℝ := fun n s ↦ (1 - Real.exp (-2 * ((n : ℝ) + 1) * s)) / ((n : ℝ) + 1) ^ 2
  let g' : ℕ → ℝ → ℝ := fun n s ↦ 2 * Real.exp (-2 * ((n : ℝ) + 1) * s) / ((n : ℝ) + 1)
  have hu : Summable fun n : ℕ ↦ 2 * (Real.exp (-2 * a)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2
  have hg : ∀ n s, s ∈ Set.Ioi a → HasDerivAt (g n) (g' n s) s := fun n s _ ↦ by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    refine (((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_id' s).const_mul (-2 * ((n : ℝ) + 1))).exp).div_const
      (((n : ℝ) + 1) ^ 2)).congr_deriv (by dsimp [g']; field_simp [hn1]; ring)
  have hg' : ∀ n s, s ∈ Set.Ioi a → ‖g' n s‖ ≤ 2 * (Real.exp (-2 * a)) ^ n :=
    fun n s (hs : a < s) ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_of_nonneg (by dsimp [g']; positivity)]
      have hexp_le : Real.exp (-2 * ((n : ℝ) + 1) * s) ≤ (Real.exp (-2 * a)) ^ n := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hna : (n : ℝ) * a ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg n)
        rw [show -2 * ((n : ℝ) + 1) * s = -2 * ((n : ℝ) * s) - 2 * s by ring,
          show (n : ℝ) * (-2 * a) = -2 * ((n : ℝ) * a) by ring]; linarith
      exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1).trans
        ((div_one _).le.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
  have hg0 : Summable fun n : ℕ ↦ g n (a + 1) := by
    simpa [g, abs_of_pos (by linarith : 0 < a + 1)] using summable_lambdaL_term zero_lt_one (a + 1)
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
    (show a + 1 ∈ Set.Ioi a by simp) hg0 (show t ∈ Set.Ioi a by simp [a, ht])
  have hev : (fun s : ℝ ↦ ∑' n : ℕ, g n s) =ᶠ[𝓝 t] lambdaL 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    simp only [lambdaL_apply, abs_of_pos hs, g]
  have hsum : ∑' n : ℕ, g' n t = -2 * Real.log (1 - Real.exp (-2 * t)) := by
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-2 * t))
      (by rw [Real.abs_exp, Real.exp_lt_one_iff]; linarith)).mul_left 2
    rw [show (fun n : ℕ ↦ 2 * (Real.exp (-2 * t) ^ (n + 1) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ g' n t from funext fun n ↦ by
        dsimp [g']; rw [← Real.exp_nat_mul]; push_cast; ring_nf] at hlog
    rw [hlog.tsum_eq]; ring
  rw [hsum] at hd; exact hd.congr_of_eventuallyEq hev.symm

private lemma deriv_lambdaL_one_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    |-2 * Real.log (1 - Real.exp (-2 * t)) - (-2 * Real.log t - 2 * Real.log 2 + 2 * t)| ≤
      18 * t ^ 2 := by
  let w : ℝ := (1 - Real.exp (-2 * t)) / (2 * t) - 1
  have h2t : 0 < 2 * t := by positivity
  have h1w : 1 + w = (1 - Real.exp (-2 * t)) / (2 * t) := by dsimp [w]; ring
  have h1w_pos : 0 < 1 + w :=
    h1w ▸ div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) h2t
  have hlog : Real.log (1 - Real.exp (-2 * t)) = Real.log 2 + Real.log t + Real.log (1 + w) := by
    rw [show 1 - Real.exp (-2 * t) = (2 * t) * (1 + w) by rw [h1w]; field_simp [h2t.ne'],
      Real.log_mul h2t.ne' h1w_pos.ne', Real.log_mul two_ne_zero ht0.ne']
  have habs2t : |-2 * t| = 2 * t := by rw [abs_mul]; norm_num; exact ht0.le
  have hexp_b := Real.exp_bound (x := -2 * t) (by rw [habs2t]; linarith) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hexp_b
  rw [(show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]), habs2t] at hexp_b
  have hexp_b' : |Real.exp (-2 * t) - (1 - 2 * t + 2 * t ^ 2)| ≤ (16 / 9) * t ^ 3 :=
    (by ring_nf : |Real.exp (-2 * t) - (1 - 2 * t + 2 * t ^ 2)| =
      |Real.exp (-2 * t) - (1 + -2 * t + (-2 * t) ^ 2 / 2)|) ▸
      hexp_b.trans_eq (by norm_num; ring)
  have hwt : |w + t| ≤ t ^ 2 := by
    rw [show w + t = (1 - 2 * t + 2 * t ^ 2 - Real.exp (-2 * t)) / (2 * t) by
      dsimp [w]; field_simp [h2t.ne']; ring, abs_div, abs_of_pos h2t, _root_.abs_sub_comm]
    have hdiv : |Real.exp (-2 * t) - (1 - 2 * t + 2 * t ^ 2)| / (2 * t) ≤ (8 / 9) * t ^ 2 :=
      (div_le_div_of_nonneg_right hexp_b' h2t.le).trans_eq (by field_simp [h2t.ne']; ring)
    nlinarith [sq_nonneg t]
  have hw_le_2t : |w| ≤ 2 * t := by
    have htri := abs_add_le (w + t) (-t)
    rw [add_neg_cancel_right, abs_neg, abs_of_pos ht0] at htri; nlinarith
  have hw_half : |-w| ≤ 1 / 2 := by rw [abs_neg]; linarith
  have hlog_b :=
    Real.abs_log_sub_add_sum_range_le (x := -w) (lt_of_le_of_lt hw_half (by norm_num)) 1
  rw [show (∑ i ∈ Finset.range 1, (-w) ^ (i + 1) / ((i : ℝ) + 1)) = -w by simp,
    sub_neg_eq_add, add_comm (-w) (Real.log (1 + w)), ← sub_eq_add_neg, abs_neg] at hlog_b
  have hlog_w : |Real.log (1 + w) - w| ≤ 8 * t ^ 2 :=
    hlog_b.trans ((div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg w) hw_le_2t 2)
      (by norm_num) (by linarith [abs_neg w ▸ hw_half] : (1 / 2 : ℝ) ≤ 1 - |w|)).trans_eq
      (by ring))
  have hlog_t : |Real.log (1 + w) + t| ≤ 9 * t ^ 2 := by
    have htri := abs_add_le (Real.log (1 + w) - w) (w + t)
    rw [show Real.log (1 + w) - w + (w + t) = Real.log (1 + w) + t by ring] at htri; linarith
  rw [show -2 * Real.log (1 - Real.exp (-2 * t)) - (-2 * Real.log t - 2 * Real.log 2 + 2 * t) =
    (-2) * (Real.log (1 + w) + t) by rw [hlog]; ring, abs_mul]
  norm_num; linarith

private lemma isBigO_lambdaL_one_small_t :
    (fun t : ℝ ↦ lambdaL 1 t -
      (-2 * t * Real.log t + (2 - 2 * Real.log 2) * t + t ^ 2)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ 3) := by
  let D : ℝ → ℝ := fun s ↦
    lambdaL 1 s - (-2 * s * Real.log s + (2 - 2 * Real.log 2) * s + s ^ 2)
  have hD_cont : Continuous D := by
    have hl := continuous_lambdaL zero_lt_one; have hm := Real.continuous_mul_log
    dsimp only [D]; simp only [mul_assoc]; fun_prop
  have hD_bound := norm_le_of_hasDerivAt_Ioo (f := D) (δ := 1 / 4)
    (f' := fun s ↦
      -2 * Real.log (1 - Real.exp (-2 * s)) - (-2 * Real.log s - 2 * Real.log 2 + 2 * s))
    (by norm_num : (0 : ℝ) ≤ 18) hD_cont.continuousOn (by simp [D])
    (fun s ⟨hs0, _⟩ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x * Real.log x) (-2 * (Real.log s + 1)) s := by
        simpa only [mul_assoc] using (Real.hasDerivAt_mul_log hs0.ne').const_mul (-2 : ℝ)
      exact ((hasDerivAt_lambdaL_one hs0).sub
        ((h1.add ((hasDerivAt_id' s).const_mul (2 - 2 * Real.log 2))).add
        (hasDerivAt_pow 2 s))).congr_deriv (by ring))
    (fun s ⟨hs0, hs1⟩ ↦ by rw [Real.norm_eq_abs]; exact deriv_lambdaL_one_bound hs0 hs1.le)
  refine IsBigO.of_bound 18 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 3)]
  exact hD_bound t ht

private lemma real_digamma_add_gamma_hasSum {ν : ℝ} (hν : 0 < ν) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1))
      (-(Real.digamma ν + Real.eulerMascheroniConstant)) := by
  have hnonpole : ∀ m : ℕ, (ν : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries (ν : ℂ)).hasSum
  have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries hnonpole)
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at heq
  rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((ν : ℂ) + n))).re =
    Real.digamma ν + Real.eulerMascheroniConstant by linarith] at hs
  refine hs.neg.congr_fun fun n ↦ ?_
  rw [show 1 / ((n : ℂ) + 1) - 1 / ((ν : ℂ) + n) =
    (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + ν) : ℝ)) : ℂ) from by push_cast; ring,
    Complex.ofReal_re, neg_sub]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-min a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [_root_.abs_sub_comm, min_comm, _root_.abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    _root_.abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab),
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(b - a))]) (Real.exp_nonneg _)

private lemma lambdaL_diff_deriv_uniform_bound {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      ‖2 * ((Real.exp (-2 * ((n : ℝ) + ν) * t) - 1) / ((n : ℝ) + ν) -
        (Real.exp (-2 * ((n : ℝ) + 1) * t) - 1) / ((n : ℝ) + 1))‖ ≤
        C / ((n : ℝ) + 1) ^ 2 := by
  let C : ℝ := 2 * (1 / ν + 1) + 16 * |ν - 1|
  refine ⟨C, by positivity, fun n t ht ↦ ?_⟩
  rcases n with _ | n
  · simp only [CharP.cast_eq_zero, zero_add, mul_one, one_pow, div_one]
    have h1 : |Real.exp (-2 * ν * t) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-2 * ν * t)],
        by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * ν * t ≤ 0)]⟩
    have h2 : |Real.exp (-2 * t) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-2 * t)],
        by linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have htri := abs_sub ((Real.exp (-2 * ν * t) - 1) / ν) (Real.exp (-2 * t) - 1)
    rw [abs_div, abs_of_pos hν] at htri
    have hdiv : |Real.exp (-2 * ν * t) - 1| / ν ≤ 1 / ν := by gcongr
    have hleC : 2 * (1 / ν + 1) ≤ C := by dsimp [C]; linarith [abs_nonneg (ν - 1)]
    linarith
  · set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmv_pos : (0 : ℝ) < (m : ℝ) + ν := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hid :
        (Real.exp (-2 * ((m : ℝ) + ν) * t) - 1) / ((m : ℝ) + ν) -
          (Real.exp (-2 * ((m : ℝ) + 1) * t) - 1) / ((m : ℝ) + 1) =
          (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + ν)) * (1 - Real.exp (-2 * ((m : ℝ) + 1) * t)) +
            (Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)) /
              ((m : ℝ) + ν) := by field_simp [hmv_pos.ne', hm1_pos.ne']; ring
    have hdiff : |1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + ν)| ≤ |ν - 1| / (m : ℝ) ^ 2 := by
      rw [show 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + ν) =
          (ν - 1) / (((m : ℝ) + 1) * ((m : ℝ) + ν)) by field_simp [hm1_pos.ne', hmv_pos.ne']; ring,
        abs_div, abs_of_pos (mul_pos hm1_pos hmv_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm_pos) (by nlinarith)
    have hexp1 : Real.exp (-2 * ((m : ℝ) + 1) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (by have : 0 ≤ ((m : ℝ) + 1) * t := mul_nonneg hm1_pos.le ht; linarith)
    have hexp0 : 0 ≤ Real.exp (-2 * ((m : ℝ) + 1) * t) := Real.exp_nonneg _
    have h1m : |1 - Real.exp (-2 * ((m : ℝ) + 1) * t)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hterm1 :
        |(1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + ν)) * (1 - Real.exp (-2 * ((m : ℝ) + 1) * t))| ≤
          |ν - 1| / (m : ℝ) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hdiff h1m (abs_nonneg _)
        (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq (mul_one _)
    have hraw := abs_exp_neg_sub_exp_neg_le
      (a := 2 * ((m : ℝ) + ν) * t) (b := 2 * ((m : ℝ) + 1) * t) (by positivity) (by positivity)
    have hmin : Real.exp (-min (2 * ((m : ℝ) + ν) * t) (2 * ((m : ℝ) + 1) * t)) ≤
        Real.exp (-2 * (m : ℝ) * t) := by
      rw [Real.exp_le_exp]
      rcases min_cases (2 * ((m : ℝ) + ν) * t) (2 * ((m : ℝ) + 1) * t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [h] <;> nlinarith
    rw [show |2 * ((m : ℝ) + ν) * t - 2 * ((m : ℝ) + 1) * t| = 2 * |ν - 1| * t by
      rw [show 2 * ((m : ℝ) + ν) * t - 2 * ((m : ℝ) + 1) * t = (ν - 1) * (2 * t) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t)]; ring] at hraw
    have hexp_diff :
        |Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)| ≤
          2 * |ν - 1| * t * Real.exp (-2 * (m : ℝ) * t) :=
      (by ring_nf : |Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)| =
        |Real.exp (-(2 * ((m : ℝ) + ν) * t)) - Real.exp (-(2 * ((m : ℝ) + 1) * t))|) ▸
        (hraw.trans (mul_le_mul_of_nonneg_right hmin (by positivity))).trans_eq (by ring)
    have ht_exp : 2 * (m : ℝ) * t * Real.exp (-2 * (m : ℝ) * t) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 * (m : ℝ) * t)] :
          2 * (m : ℝ) * t ≤ Real.exp (2 * (m : ℝ) * t)) (Real.exp_nonneg (-2 * (m : ℝ) * t))
      rw [← Real.exp_add] at hmul
      rwa [show 2 * (m : ℝ) * t + -2 * (m : ℝ) * t = 0 by ring, Real.exp_zero] at hmul
    have hid2 : 2 * |ν - 1| * t * Real.exp (-2 * (m : ℝ) * t) =
        (|ν - 1| / (m : ℝ)) * (2 * (m : ℝ) * t * Real.exp (-2 * (m : ℝ) * t)) := by
      field_simp [hm_pos.ne']
    have hnum : |Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)| ≤
        |ν - 1| / (m : ℝ) :=
      hexp_diff.trans
        (hid2 ▸ (mul_le_mul_of_nonneg_left ht_exp (by positivity)).trans_eq (mul_one _))
    have hterm2 :
        |(Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)) /
            ((m : ℝ) + ν)| ≤ |ν - 1| / (m : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hmv_pos]
      exact (div_le_div₀ (by positivity) hnum hm_pos (by linarith)).trans_eq (by rw [div_div, sq])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, hid]
    have htri := abs_add_le
      ((1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + ν)) * (1 - Real.exp (-2 * ((m : ℝ) + 1) * t)))
      ((Real.exp (-2 * ((m : ℝ) + ν) * t) - Real.exp (-2 * ((m : ℝ) + 1) * t)) / ((m : ℝ) + ν))
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_pos n
      linarith
    have h4m : 4 * |ν - 1| / (m : ℝ) ^ 2 ≤ 16 * |ν - 1| / ((m : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (sq_pos_of_pos hm1_pos)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm1_le 2)
        (by positivity)).trans_eq (by ring)
    have hleC : 16 * |ν - 1| ≤ C := by dsimp [C]; linarith [show 0 ≤ 2 * (1 / ν + 1) by positivity]
    exact ((mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) zero_le_two).trans_eq
      (by ring)).trans (h4m.trans (by gcongr))

private lemma hasDerivAt_lambdaL_diff_deriv {ν t C₁ : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (hu₁ : Summable fun n : ℕ ↦ C₁ / ((n : ℝ) + 1) ^ 2)
    (hbound₁ : ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      ‖2 * ((Real.exp (-2 * ((n : ℝ) + ν) * s) - 1) / ((n : ℝ) + ν) -
        (Real.exp (-2 * ((n : ℝ) + 1) * s) - 1) / ((n : ℝ) + 1))‖ ≤
        C₁ / ((n : ℝ) + 1) ^ 2) :
    HasDerivAt
      (fun s : ℝ ↦ ∑' n : ℕ, 2 * ((Real.exp (-2 * ((n : ℝ) + ν) * s) - 1) / ((n : ℝ) + ν) -
        (Real.exp (-2 * ((n : ℝ) + 1) * s) - 1) / ((n : ℝ) + 1)))
      (4 * (Real.exp (-2 * t) - Real.exp (-2 * ν * t)) / (1 - Real.exp (-2 * t))) t := by
  let a : ℝ := t / 2; have ha : 0 < a := half_pos ht
  let fs' : ℕ → ℝ → ℝ := fun n s ↦
    2 * ((Real.exp (-2 * ((n : ℝ) + ν) * s) - 1) / ((n : ℝ) + ν) -
      (Real.exp (-2 * ((n : ℝ) + 1) * s) - 1) / ((n : ℝ) + 1))
  let fs'' : ℕ → ℝ → ℝ := fun n s ↦
    -4 * Real.exp (-2 * ((n : ℝ) + ν) * s) + 4 * Real.exp (-2 * ((n : ℝ) + 1) * s)
  let u₂ : ℕ → ℝ := fun n ↦ 8 * (Real.exp (-2 * a)) ^ n
  have hu₂ : Summable u₂ :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 8
  have hfs'_deriv : ∀ n s, s ∈ Set.Ioi a → HasDerivAt (fs' n) (fs'' n s) s := fun n s _ ↦ by
    have hnv : (n : ℝ) + ν ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    exact ((((((hasDerivAt_id' s).const_mul (-2 * ((n : ℝ) + ν))).exp).sub_const 1).div_const
      ((n : ℝ) + ν)).sub
      (((((hasDerivAt_id' s).const_mul (-2 * ((n : ℝ) + 1))).exp).sub_const 1).div_const
      ((n : ℝ) + 1))).const_mul 2 |>.congr_deriv (by dsimp [fs'']; field_simp [hnv, hn1]; ring)
  have hbound₂ : ∀ n s, s ∈ Set.Ioi a → ‖fs'' n s‖ ≤ u₂ n := fun n s (hs : a < s) ↦ by
    have hna : (n : ℝ) * a ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg n)
    have hνs : 0 ≤ ν * s := mul_nonneg hν.le (ha.trans hs).le
    have h1 : Real.exp (-2 * ((n : ℝ) + ν) * s) ≤ (Real.exp (-2 * a)) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp,
        show -2 * ((n : ℝ) + ν) * s = -2 * ((n : ℝ) * s) - 2 * (ν * s) by ring,
        show (n : ℝ) * (-2 * a) = -2 * ((n : ℝ) * a) by ring]; linarith
    have h2 : Real.exp (-2 * ((n : ℝ) + 1) * s) ≤ (Real.exp (-2 * a)) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp,
        show -2 * ((n : ℝ) + 1) * s = -2 * ((n : ℝ) * s) - 2 * s by ring,
        show (n : ℝ) * (-2 * a) = -2 * ((n : ℝ) * a) by ring]; linarith
    dsimp only [fs'', u₂]; rw [Real.norm_eq_abs]
    have htri := abs_add_le (-4 * Real.exp (-2 * ((n : ℝ) + ν) * s))
      (4 * Real.exp (-2 * ((n : ℝ) + 1) * s))
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      show |(-4 : ℝ)| = 4 by norm_num, show |(4 : ℝ)| = 4 by norm_num] at htri
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hu₂ isOpen_Ioi isPreconnected_Ioi
    hfs'_deriv hbound₂ (show a + 1 ∈ Set.Ioi a by simp)
    (hu₁.of_norm_bounded fun n ↦ hbound₁ n (a + 1) (by linarith))
    (show t ∈ Set.Ioi a by simp [a, ht])
  have hsum : ∑' n : ℕ, fs'' n t =
      4 * (Real.exp (-2 * t) - Real.exp (-2 * ν * t)) / (1 - Real.exp (-2 * t)) := by
    have hgeom := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-2 * t))
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left
      (4 * (Real.exp (-2 * t) - Real.exp (-2 * ν * t)))
    rw [show (fun n : ℕ ↦
        4 * (Real.exp (-2 * t) - Real.exp (-2 * ν * t)) * Real.exp (-2 * t) ^ n) =
        fun n : ℕ ↦ fs'' n t from funext fun n ↦ by
      dsimp [fs'']; rw [← Real.exp_nat_mul,
        show -2 * ((n : ℝ) + ν) * t = -2 * ν * t + (n : ℝ) * (-2 * t) by ring,
        show -2 * ((n : ℝ) + 1) * t = -2 * t + (n : ℝ) * (-2 * t) by ring,
        Real.exp_add, Real.exp_add]; ring] at hgeom
    rw [hgeom.tsum_eq, div_eq_mul_inv]
  rwa [hsum] at hd

private lemma isBigO_lambdaL_diff_small_t {ν : ℝ} (hν : 0 < ν) :
    (fun t : ℝ ↦ (lambdaL ν t - lambdaL 1 t +
      2 * (Real.digamma ν + Real.eulerMascheroniConstant) * t) -
      2 * (ν - 1) * t ^ 2) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
  let fs : ℕ → ℝ → ℝ := fun n t ↦
    (1 - Real.exp (-2 * ((n : ℝ) + ν) * t)) / ((n : ℝ) + ν) ^ 2 -
      (1 - Real.exp (-2 * ((n : ℝ) + 1) * t)) / ((n : ℝ) + 1) ^ 2 -
      2 * t * (1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1))
  let fs' : ℕ → ℝ → ℝ := fun n t ↦
    2 * ((Real.exp (-2 * ((n : ℝ) + ν) * t) - 1) / ((n : ℝ) + ν) -
      (Real.exp (-2 * ((n : ℝ) + 1) * t) - 1) / ((n : ℝ) + 1))
  let H : ℝ → ℝ := fun t ↦
    lambdaL ν t - lambdaL 1 t + 2 * (Real.digamma ν + Real.eulerMascheroniConstant) * t
  let H₁ : ℝ → ℝ := fun t ↦ ∑' n : ℕ, fs' n t
  have hfs_deriv : ∀ n t, HasDerivAt (fs n) (fs' n t) t := fun n t ↦ by
    have hnv : (n : ℝ) + ν ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x * (1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1)))
        (2 * (1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1)) * 1) t :=
      ((hasDerivAt_id' t).const_mul
        (2 * (1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1)))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring)
    exact ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).const_mul (-2 * ((n : ℝ) + ν))).exp).div_const (((n : ℝ) + ν) ^ 2)).sub
      (((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).const_mul (-2 * ((n : ℝ) + 1))).exp).div_const
      (((n : ℝ) + 1) ^ 2))).sub h3 |>.congr_deriv (by dsimp [fs']; field_simp [hnv, hn1]; ring)
  have hH_eq : ∀ t, 0 ≤ t → HasSum (fun n : ℕ ↦ fs n t) (H t) := fun t ht ↦ by
    have hcomb := ((summable_lambdaL_term hν t).hasSum.sub
      (summable_lambdaL_term zero_lt_one t).hasSum).sub
      ((real_digamma_add_gamma_hasSum hν).mul_left (2 * t))
    rw [show (fun n : ℕ ↦
        (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2 -
          (1 - Real.exp (-2 * ((n : ℝ) + 1) * |t|)) / ((n : ℝ) + 1) ^ 2 -
          2 * t * (1 / ((n : ℝ) + ν) - 1 / ((n : ℝ) + 1))) = fun n : ℕ ↦ fs n t from
      funext fun n ↦ by simp only [abs_of_nonneg ht, fs],
      show (∑' n : ℕ, (1 - Real.exp (-2 * ((n : ℝ) + ν) * |t|)) / ((n : ℝ) + ν) ^ 2) -
        (∑' n : ℕ, (1 - Real.exp (-2 * ((n : ℝ) + 1) * |t|)) / ((n : ℝ) + 1) ^ 2) -
        2 * t * -(Real.digamma ν + Real.eulerMascheroniConstant) = H t from by
      simp only [lambdaL_apply, H]; ring] at hcomb
    exact hcomb
  obtain ⟨C₁, _, hbound₁⟩ := lambdaL_diff_deriv_uniform_bound hν
  have hu₁ : Summable fun n : ℕ ↦ C₁ / ((n : ℝ) + 1) ^ 2 :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C₁).congr
      fun n ↦ by push_cast; rw [mul_one_div]
  have hH₁_cont : ContinuousOn H₁ (Set.Ici 0) :=
    continuousOn_tsum (fun n ↦ by dsimp [fs']; fun_prop) hu₁ hbound₁
  have hH_deriv : ∀ t : ℝ, 0 < t → HasDerivAt H (H₁ t) t := fun t ht ↦ by
    let a : ℝ := t / 2; have ha : 0 < a := half_pos ht
    exact (hasDerivAt_tsum_of_isPreconnected hu₁ isOpen_Ioi isPreconnected_Ioi
      (fun n s _ ↦ hfs_deriv n s) (fun n s (hs : a < s) ↦ hbound₁ n s (ha.trans hs).le)
      (show a + 1 ∈ Set.Ioi a by simp) (hH_eq (a + 1) (by linarith)).summable
      (show t ∈ Set.Ioi a by simp [a, ht])).congr_of_eventuallyEq (Filter.EventuallyEq.symm (by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); exact (hH_eq s hs.le).tsum_eq))
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (4 * (ν + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let C₂ : ℝ := 16 * ν * (1 + ν)
  have hH''_bound : ∀ r ∈ Set.Ioo 0 δ,
      ‖4 * (Real.exp (-2 * r) - Real.exp (-2 * ν * r)) / (1 - Real.exp (-2 * r)) -
        4 * (ν - 1)‖ ≤ C₂ * r ^ 1 := by
    intro r ⟨hr0, hrδ⟩
    have h2r : |-2 * r| ≤ 1 := by
      rw [show |-2 * r| = 2 * r by rw [abs_mul]; norm_num; exact hr0.le]
      linarith [hrδ.le.trans (min_le_left _ _)]
    have h2νr : |-2 * ν * r| ≤ 1 := by
      rw [show -2 * ν * r = -(2 * ν * r) by ring, abs_neg, abs_of_pos (by positivity)]
      have hle2 : 2 * ν * (1 / (4 * (ν + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact (mul_le_mul_of_nonneg_left (hrδ.le.trans (min_le_right _ _)) (by positivity)).trans
        (hle2.trans (by norm_num))
    have hb1 := Real.abs_exp_sub_one_sub_id_le h2r
    have hb2 := Real.abs_exp_sub_one_sub_id_le h2νr
    have hden_ge : r ≤ 1 - Real.exp (-2 * r) := by
      have hexp_le : Real.exp (-2 * r) ≤ 1 - 2 * r + (-2 * r) ^ 2 := by linarith [(abs_le.mp hb1).2]
      have hr2 : (-2 * r) ^ 2 ≤ r := by nlinarith [hrδ.le.trans (min_le_left _ _)]
      linarith
    have hden_pos : 0 < 1 - Real.exp (-2 * r) := lt_of_lt_of_le hr0 hden_ge
    have hid :
        4 * (Real.exp (-2 * r) - Real.exp (-2 * ν * r)) / (1 - Real.exp (-2 * r)) - 4 * (ν - 1) =
          4 * (ν * (Real.exp (-2 * r) - 1 - (-2 * r)) -
            (Real.exp (-2 * ν * r) - 1 - (-2 * ν * r))) / (1 - Real.exp (-2 * r)) := by
      rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']; ring
    rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos hden_pos, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), pow_one]
    have htri := abs_sub (ν * (Real.exp (-2 * r) - 1 - (-2 * r)))
      (Real.exp (-2 * ν * r) - 1 - (-2 * ν * r))
    rw [abs_mul, abs_of_pos hν] at htri
    have hsq1 : (-2 * r) ^ 2 = 4 * r ^ 2 := by ring
    have hsq2 : (-2 * ν * r) ^ 2 = 4 * ν ^ 2 * r ^ 2 := by ring
    have hnum : |ν * (Real.exp (-2 * r) - 1 - (-2 * r)) -
        (Real.exp (-2 * ν * r) - 1 - (-2 * ν * r))| ≤ 4 * ν * (1 + ν) * r ^ 2 := by nlinarith
    have hdiv :
        4 * |ν * (Real.exp (-2 * r) - 1 - (-2 * r)) -
            (Real.exp (-2 * ν * r) - 1 - (-2 * ν * r))| / (1 - Real.exp (-2 * r)) ≤
          4 * (4 * ν * (1 + ν) * r ^ 2) / r :=
      div_le_div₀ (by positivity) (by gcongr) hr0 hden_ge
    exact hdiv.trans_eq (by dsimp [C₂]; rw [mul_div_assoc]; field_simp [hr0.ne']; ring)
  have hH₁_bound := norm_le_of_hasDerivAt_Ioo (f := fun s ↦ H₁ s - 4 * (ν - 1) * s) (δ := δ)
    (f' := fun r ↦ 4 * (Real.exp (-2 * r) - Real.exp (-2 * ν * r)) / (1 - Real.exp (-2 * r)) -
      4 * (ν - 1))
    (by positivity) (hH₁_cont.sub (continuous_const.mul continuous_id).continuousOn)
    (by simp [H₁, fs']) (fun r hr ↦ ((hasDerivAt_lambdaL_diff_deriv hν hr.1 hu₁ hbound₁).fun_sub
      ((hasDerivAt_id' r).const_mul (4 * (ν - 1)))).congr_deriv (by ring)) hH''_bound
  have hH_cont : Continuous H := by
    have h1 := continuous_lambdaL hν; have h2 := continuous_lambdaL zero_lt_one
    dsimp only [H]; fun_prop
  have hH_bound := norm_le_of_hasDerivAt_Ioo (f := fun s ↦ H s - 2 * (ν - 1) * s ^ 2) (δ := δ)
    (f' := fun s ↦ H₁ s - 4 * (ν - 1) * s)
    (by positivity) (hH_cont.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (by simp [H]) (fun s hs ↦ ((hH_deriv s hs.1).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (2 * (ν - 1)))).congr_deriv (by ring)) hH₁_bound
  refine IsBigO.of_bound C₂ ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 3)]
  exact hH_bound t ht

/-- Unconditional small-`t` asymptotic of `lambdaL ν`: for every `ν > 0`,
`lambdaL ν t = -2 * t * log t + headLinearCoeff ν * t - (1 - 2 * ν) * t ^ 2 + O(t ^ 3)`
as `t → 0⁺`. -/
theorem isBigO_lambdaL_small_t {ν : ℝ} (hν : 0 < ν) :
    (fun t : ℝ ↦ lambdaL ν t -
      (-2 * t * Real.log t + headLinearCoeff ν * t - (1 - 2 * ν) * t ^ 2)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have hsum := isBigO_lambdaL_one_small_t.add (isBigO_lambdaL_diff_small_t hν)
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only [headLinearCoeff]; ring

/-- Cancellation of `Real.digamma ν` in `archScrewKernel`: for all `ν > 0` and `q > 0`,
`archScrewKernel ν q t = (1 / 2) * t * log t + ((γ + log (2π) - 1 - log q) / 2) * t +
((1 - 2 * ν) / 4) * t ^ 2 + O(t ^ 3)` as `t → 0⁺`. -/
theorem isBigO_archScrewKernel_small_t {ν q : ℝ} (hν : 0 < ν) (hq : 0 < q) :
    (fun t : ℝ ↦ archScrewKernel ν q t -
      ((1 / 2 : ℝ) * t * Real.log t +
        ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log q) / 2) * t +
        ((1 - 2 * ν) / 4) * t ^ 2)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
  have hscaled := (isBigO_lambdaL_small_t hν).const_mul_left (-(1 / 4 : ℝ))
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  have hlog1 : Real.log Real.pi - Real.log q = Real.log (Real.pi / q) :=
    (Real.log_div Real.pi_ne_zero hq.ne').symm
  have hlog2 : Real.log (2 * Real.pi) - Real.log q = Real.log 2 + Real.log (Real.pi / q) := by
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero, ← hlog1]; ring
  rw [archScrewKernel_apply, abs_of_pos ht, headLinearCoeff_apply,
    show Real.digamma ν - Real.log Real.pi + Real.log q =
      Real.digamma ν - (Real.log Real.pi - Real.log q) by ring, hlog1,
    show Real.eulerMascheroniConstant + Real.log (2 * Real.pi) - 1 - Real.log q =
      Real.eulerMascheroniConstant + (Real.log (2 * Real.pi) - Real.log q) - 1 by ring, hlog2]
  ring

/-- Small-`t` asymptotic expansion of `zetaScrewKernel` as `t → 0⁺`:
`zetaScrewKernel t = (1 / 2) * t * log t + zetaLinearCoeff * t + zetaQuadCoeff * t ^ 2 +
O(t ^ 3)`. -/
theorem isBigO_zetaScrewKernel_small_t :
    (fun t : ℝ ↦ zetaScrewKernel t -
      ((1 / 2 : ℝ) * t * Real.log t + zetaLinearCoeff * t + zetaQuadCoeff * t ^ 2)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have harch := isBigO_archScrewKernel_small_t (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one
  have h43 : (fun t : ℝ ↦ t ^ 4) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_pos (by positivity : 0 < t ^ 4), abs_of_pos (by positivity : 0 < t ^ 3)]
    exact (by ring : t ^ 4 = t ^ 3 * t) ▸
      (mul_le_mul_of_nonneg_left ht.2.le (by positivity)).trans_eq (mul_one _)
  have hpole := (isBigO_poleScrewKernel_add_sq.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).trans h43
  refine (harch.add hpole).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (Real.log_pos one_lt_two)] with t ht
  have habs : |t| ≤ Real.log 2 := by rw [abs_of_pos ht.1]; exact ht.2.le
  rw [zetaScrewKernel_eq_arch_add_pole_of_abs_le_log_two habs,
    zetaLinearCoeff_def, zetaQuadCoeff_def, Real.log_one]; ring

/-- Symmetric small-`t` asymptotic expansion of `zetaScrewKernel` on `𝓝 0`:
`zetaScrewKernel t = (1 / 2) * |t| * log |t| + zetaLinearCoeff * |t| + zetaQuadCoeff * t ^ 2 +
O(|t| ^ 3)` as `t → 0`. -/
theorem isBigO_zetaScrewKernel_nhds_zero :
    (fun t : ℝ ↦ zetaScrewKernel t -
      ((1 / 2 : ℝ) * |t| * Real.log |t| + zetaLinearCoeff * |t| + zetaQuadCoeff * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) := by
  obtain ⟨C, hC_mem⟩ := isBigO_zetaScrewKernel_small_t.bound
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    (Metric.nhdsWithin_basis_ball (x := (0 : ℝ)) (s := Set.Ioi 0)).eventually_iff.mp hC_mem
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnt0 : 0 < -t := neg_pos.mpr ht_neg
    have hbound := hδ_bound
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]; exact ht, hnt0⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (-t) ^ 3),
      zetaScrewKernel_neg] at hbound
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3),
      abs_of_neg ht_neg]; convert hbound using 2; ring
  · rw [zetaScrewKernel_zero]; simp
  · have hbound := hδ_bound ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ht, ht_pos⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t ^ 3)] at hbound
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3),
      abs_of_pos ht_pos]

end SmallTAsymptotics

/-! ### Weil bilinear and quadratic forms on `H₀¹(-a, a)` -/

private lemma intervalIntegral_conj_eq (a b : ℝ) (f : ℝ → ℂ) :
    ∫ y in a..b, star (f y) = star (∫ y in a..b, f y) := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_conj
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (a := b),
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      Complex.star_def, map_neg, ← integral_conj]

private lemma deriv_ofReal_comp (u : ℝ → ℝ) (x : ℝ) :
    deriv (fun s : ℝ ↦ (u s : ℂ)) x = ((deriv u x : ℝ) : ℂ) := by
  by_cases hu : DifferentiableAt ℝ u x
  · simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv
  · have huc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (u s : ℂ)) x := fun hc ↦
      hu ((show (⇑Complex.reCLM ∘ fun s : ℝ ↦ (u s : ℂ)) = u from funext fun _ ↦ rfl) ▸
        Complex.reCLM.differentiableAt.comp x hc)
    rw [deriv_zero_of_not_differentiableAt huc, deriv_zero_of_not_differentiableAt hu,
      Complex.ofReal_zero]

section WeilForm

/-- The complex sesquilinear Weil form attached to a real kernel `g` on `(-a, a)`. -/
noncomputable def weilBilinearForm (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (-a)..a, ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y)

/-- Definitional unfolding of `weilBilinearForm`. -/
theorem weilBilinearForm_def (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℂ) : weilBilinearForm g a u v =
    ∫ x in (-a)..a, ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y) := by rfl

/-- Pointwise evaluation of `weilBilinearForm`. -/
@[simp, grind =]
theorem weilBilinearForm_apply (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℂ) : weilBilinearForm g a u v =
    ∫ x in (-a)..a, ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y) := by rfl

/-- The real Weil quadratic form `Q_W^a(v) = Re Q_W^a(v, v)` attached to `g` on `(-a, a)`. -/
noncomputable def weilQuadraticForm (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) : ℝ :=
  (weilBilinearForm g a v v).re

/-- Definitional unfolding of `weilQuadraticForm`. -/
theorem weilQuadraticForm_def (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) :
    weilQuadraticForm g a v = (weilBilinearForm g a v v).re := by rfl

/-- Pointwise evaluation of `weilQuadraticForm`. -/
@[simp, grind =]
theorem weilQuadraticForm_apply (g : ℝ → ℝ) (a : ℝ) (v : ℝ → ℂ) :
    weilQuadraticForm g a v = (weilBilinearForm g a v v).re := by rfl

/-- Membership predicate for the real homogeneous Sobolev space `H₀¹(-a, a; ℝ)`. -/
def IsInRealH1Zero (a : ℝ) (u : ℝ → ℝ) : Prop :=
  TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ (u x : ℂ))

/-- Definitional unfolding of `IsInRealH1Zero`. -/
theorem isInRealH1Zero_def (a : ℝ) (u : ℝ → ℝ) :
    IsInRealH1Zero a u = TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ (u x : ℂ)) := by rfl

/-- Equivalence characterization of `IsInRealH1Zero`. -/
@[simp, grind =]
theorem isInRealH1Zero_iff (a : ℝ) (u : ℝ → ℝ) :
    IsInRealH1Zero a u ↔ TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ (u x : ℂ)) := by rfl

/-- The real bilinear Weil form on `H₀¹(-a, a; ℝ)`. -/
noncomputable def realWeilBilinearForm (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in (-a)..a, ∫ y in (-a)..a, g (x - y) * deriv u x * deriv v y

/-- Definitional unfolding of `realWeilBilinearForm`. -/
theorem realWeilBilinearForm_def (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℝ) :
    realWeilBilinearForm g a u v =
      ∫ x in (-a)..a, ∫ y in (-a)..a, g (x - y) * deriv u x * deriv v y := by rfl

/-- Pointwise evaluation of `realWeilBilinearForm`. -/
@[simp, grind =]
theorem realWeilBilinearForm_apply (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℝ) :
    realWeilBilinearForm g a u v =
      ∫ x in (-a)..a, ∫ y in (-a)..a, g (x - y) * deriv u x * deriv v y := by rfl

/-- Compatibility between `realWeilBilinearForm` and `weilBilinearForm` on real-valued functions.
-/
theorem realWeilBilinearForm_eq_re (g : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℝ) :
    (realWeilBilinearForm g a u v : ℂ) =
      weilBilinearForm g a (fun x ↦ (u x : ℂ)) (fun x ↦ (v x : ℂ)) := by
  rw [realWeilBilinearForm_apply, weilBilinearForm_apply, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [deriv_ofReal_comp u x, deriv_ofReal_comp v y, Complex.star_def, Complex.conj_ofReal]
    push_cast; rfl

/-- Joint product integrability of the Weil bilinear form integrand on `Ioo (-a) a ×ˢ Ioo (-a) a`
for `0 < a`, continuous `g`, and `u, v ∈ H₀¹(-a, a)`. -/
theorem integrableOn_weilBilinearForm_integrand {g : ℝ → ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (g (p.1 - p.2) : ℂ) * deriv u p.1 * star (deriv v p.2))
      (Set.Ioo (-a) a ×ˢ Set.Ioo (-a) a) volume := by
  let I : Set ℝ := Set.Ioo (-a) a
  have hprod' : IntegrableOn (fun p : ℝ × ℝ ↦ deriv u p.1 * star (deriv v p.2))
      (I ×ˢ I) volume := by
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict]
    exact (TauCeti.IsInL2Interval.integrableOn
      (TauCeti.isInL2Interval_iff.mpr hu.isInH1Interval.memLp_deriv)).mul_prod
      (TauCeti.IsInL2Interval.integrableOn
        (TauCeti.isInL2Interval_iff.mpr hv.isInH1Interval.memLp_deriv).star)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Complex.continuous_ofReal.comp hg).continuousOn (s := Set.Icc (-2 * a) (2 * a)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith, by linarith⟩)
  have haes : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (g (p.1 - p.2) : ℂ) * deriv u p.1 * star (deriv v p.2))
      (volume.restrict (I ×ˢ I)) :=
    ((show Continuous fun p : ℝ × ℝ ↦ (g (p.1 - p.2) : ℂ) by fun_prop).aestronglyMeasurable.mul
      hprod'.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply, mul_assoc])
  refine (hprod'.norm.const_mul C).mono' haes ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rcases hp with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  have hle : ‖(g (p.1 - p.2) : ℂ) * deriv u p.1 * star (deriv v p.2)‖ ≤
      C * ‖deriv u p.1 * star (deriv v p.2)‖ := by
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (hC (p.1 - p.2) ⟨by linarith, by linarith⟩) le_rfl (norm_nonneg _) hC0
  simpa only [Pi.smul_apply, smul_eq_mul] using hle

private lemma integrable_weil_prod_Ioc {g : ℝ → ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    Integrable (fun p : ℝ × ℝ ↦ (g (p.1 - p.2) : ℂ) * deriv u p.1 * star (deriv v p.2))
      ((volume.restrict (Set.Ioc (-a) a)).prod (volume.restrict (Set.Ioc (-a) a))) := by
  have hi := integrableOn_weilBilinearForm_integrand ha hg hu hv
  rwa [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi

private lemma intervalIntegrable_weil_outer {g : ℝ → ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    IntervalIntegrable
      (fun x : ℝ ↦ ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y))
      volume (-a) a := by
  have ha_le : -a ≤ a := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
  exact (integrable_weil_prod_Ioc ha hg hu hv).integral_prod_left.congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [intervalIntegral.integral_of_le ha_le])

private lemma intervalIntegrable_weil_inner {g : ℝ → ℝ} {a : ℝ} {v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ (g (x - y) : ℂ) * star (deriv v y)) volume (-a) a := by
  have ha_le : -a ≤ a := by linarith
  have hv_int : IntegrableOn (fun y ↦ star (deriv v y)) (Set.Ioc (-a) a) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (TauCeti.IsInL2Interval.integrableOn
      (TauCeti.isInL2Interval_iff.mpr hv.isInH1Interval.memLp_deriv).star)
  have hgc : Continuous fun y : ℝ ↦ (g y : ℂ) := Complex.continuous_ofReal.comp hg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgc.continuousOn (s := Set.Icc (x - a) (x - -a)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
  refine (hv_int.norm.const_mul C).mono'
    ((show Continuous fun y : ℝ ↦ (g (x - y) : ℂ) by fun_prop).aestronglyMeasurable.mul
      hv_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hle : ‖(g (x - y) : ℂ) * star (deriv v y)‖ ≤ C * ‖star (deriv v y)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (x - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (norm_nonneg _)
  simpa only [Pi.smul_apply, smul_eq_mul] using hle

/-- Hermitian symmetry of `weilBilinearForm` when `g` is continuous and even. -/
theorem star_weilBilinearForm {g : ℝ → ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    star (weilBilinearForm g a u v) = weilBilinearForm g a v u := by
  have ha_le : -a ≤ a := by linarith
  rw [weilBilinearForm_apply, weilBilinearForm_apply, ← intervalIntegral_conj_eq]
  have h1 :
      (∫ x in (-a)..a, star (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y))) =
        ∫ x in (-a)..a, ∫ y in (-a)..a, (g (y - x) : ℂ) * deriv v y * star (deriv u x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral_conj_eq]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal,
      show g (x - y) = g (y - x) by rw [← hgeven (x - y)]; ring_nf]; ring
  rw [h1, intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le ha_le]
  simp_rw [intervalIntegral.integral_of_le ha_le]
  exact (MeasureTheory.integral_integral_swap
    (f := fun x y : ℝ ↦ (g (x - y) : ℂ) * deriv v x * star (deriv u y))
    (integrable_weil_prod_Ioc ha hg hv hu)).symm

/-- For a continuous even kernel `g` and `v ∈ H₀¹(-a, a)`, the diagonal value
`weilBilinearForm g a v v` has zero imaginary part. -/
theorem weilBilinearForm_self_im {g : ℝ → ℝ} {a : ℝ} {v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t)
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) : (weilBilinearForm g a v v).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def]; exact star_weilBilinearForm ha hg hgeven hv hv

/-- For a continuous even kernel `g` and `v ∈ H₀¹(-a, a)`, `weilBilinearForm g a v v` equals the
real coercion of `weilQuadraticForm g a v`. -/
theorem weilBilinearForm_self_eq_ofReal_quadratic {g : ℝ → ℝ} {a : ℝ} {v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t)
    (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm g a v v = (weilQuadraticForm g a v : ℂ) :=
  Complex.ext (by simp [weilQuadraticForm_apply])
    (by simpa using weilBilinearForm_self_im ha hg hgeven hv)

private lemma deriv_add_ae_eq {a : ℝ} {u₁ u₂ : ℝ → ℂ} (ha : 0 < a)
    (hu₁ : TauCeti.IsInH1ZeroInterval (-a) a u₁)
    (hu₂ : TauCeti.IsInH1ZeroInterval (-a) a u₂) :
    ∀ᵐ x ∂volume, x ∈ uIoc (-a) a → deriv (u₁ + u₂) x = deriv u₁ x + deriv u₂ x := by
  filter_upwards [@TauCeti.IsInH1Interval.ae_hasDerivAt (-a) a u₁ (by linarith) hu₁.isInH1Interval,
    @TauCeti.IsInH1Interval.ae_hasDerivAt (-a) a u₂ (by linarith) hu₂.isInH1Interval]
    with x hx₁ hx₂ hxmem
  exact deriv_add (hx₁ hxmem).differentiableAt (hx₂ hxmem).differentiableAt

/-- Left additivity of `weilBilinearForm` on `H₀¹(-a, a)`. -/
theorem weilBilinearForm_add_left {g : ℝ → ℝ} {a : ℝ} {u₁ u₂ v : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hu₁ : TauCeti.IsInH1ZeroInterval (-a) a u₁)
    (hu₂ : TauCeti.IsInH1ZeroInterval (-a) a u₂) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm g a (u₁ + u₂) v = weilBilinearForm g a u₁ v + weilBilinearForm g a u₂ v := by
  rw [weilBilinearForm_apply, weilBilinearForm_apply, weilBilinearForm_apply]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-a) a →
      (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv (u₁ + u₂) x * star (deriv v y)) =
        (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u₁ x * star (deriv v y)) +
          (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u₂ x * star (deriv v y)) := by
    filter_upwards [deriv_add_ae_eq ha hu₁ hu₂] with x hx hxmem
    rw [← intervalIntegral.integral_add
      (by simpa only [mul_comm _ (deriv u₁ x), mul_assoc] using
        (intervalIntegrable_weil_inner ha hg hv x).const_mul (deriv u₁ x))
      (by simpa only [mul_comm _ (deriv u₂ x), mul_assoc] using
        (intervalIntegrable_weil_inner ha hg hv x).const_mul (deriv u₂ x))]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hx hxmem]; ring
  exact (intervalIntegral.integral_congr_ae hae).trans (intervalIntegral.integral_add
    (intervalIntegrable_weil_outer ha hg hu₁ hv) (intervalIntegrable_weil_outer ha hg hu₂ hv))

/-- Right additivity of `weilBilinearForm` on `H₀¹(-a, a)`. -/
theorem weilBilinearForm_add_right {g : ℝ → ℝ} {a : ℝ} {u v₁ v₂ : ℝ → ℂ}
    (ha : 0 < a) (hg : Continuous g) (hu : TauCeti.IsInH1ZeroInterval (-a) a u)
    (hv₁ : TauCeti.IsInH1ZeroInterval (-a) a v₁) (hv₂ : TauCeti.IsInH1ZeroInterval (-a) a v₂) :
    weilBilinearForm g a u (v₁ + v₂) = weilBilinearForm g a u v₁ + weilBilinearForm g a u v₂ := by
  rw [weilBilinearForm_apply, weilBilinearForm_apply, weilBilinearForm_apply]
  have hinner_eq : ∀ x : ℝ,
      (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv (v₁ + v₂) y)) =
        (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v₁ y)) +
          (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v₂ y)) := fun x ↦ by
    have hae_x : ∀ᵐ y ∂volume, y ∈ uIoc (-a) a →
        (g (x - y) : ℂ) * deriv u x * star (deriv (v₁ + v₂) y) =
          (g (x - y) : ℂ) * deriv u x * star (deriv v₁ y) +
            (g (x - y) : ℂ) * deriv u x * star (deriv v₂ y) := by
      filter_upwards [deriv_add_ae_eq ha hv₁ hv₂] with y hy hymem; rw [hy hymem, star_add]; ring
    rw [intervalIntegral.integral_congr_ae hae_x, intervalIntegral.integral_add
      (by simpa only [mul_comm _ (deriv u x), mul_assoc] using
        (intervalIntegrable_weil_inner ha hg hv₁ x).const_mul (deriv u x))
      (by simpa only [mul_comm _ (deriv u x), mul_assoc] using
        (intervalIntegrable_weil_inner ha hg hv₂ x).const_mul (deriv u x))]
  simp_rw [hinner_eq]; exact intervalIntegral.integral_add
    (intervalIntegrable_weil_outer ha hg hu hv₁) (intervalIntegrable_weil_outer ha hg hu hv₂)

/-- Left complex homogeneity of `weilBilinearForm`. -/
theorem weilBilinearForm_smul_left (g : ℝ → ℝ) (a : ℝ) (c : ℂ) (u v : ℝ → ℂ) :
    weilBilinearForm g a (c • u) v = c * weilBilinearForm g a u v := by
  rw [weilBilinearForm_apply, weilBilinearForm_apply]
  have h1 : ∀ x : ℝ,
      (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv (c • u) x * star (deriv v y)) =
        c * ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y) := fun x ↦ by
    simp_rw [show deriv (c • u) x = c * deriv u x by
        simpa only [Pi.smul_def, smul_eq_mul] using deriv_const_mul_field c,
      show ∀ y : ℝ, (g (x - y) : ℂ) * (c * deriv u x) * star (deriv v y) =
        c * ((g (x - y) : ℂ) * deriv u x * star (deriv v y)) from fun _ ↦ by ring]
    exact intervalIntegral.integral_const_mul c _
  simp_rw [h1]; exact intervalIntegral.integral_const_mul c _

/-- Right conjugate-homogeneity of `weilBilinearForm`. -/
theorem weilBilinearForm_smul_right (g : ℝ → ℝ) (a : ℝ) (c : ℂ) (u v : ℝ → ℂ) :
    weilBilinearForm g a u (c • v) = star c * weilBilinearForm g a u v := by
  rw [weilBilinearForm_apply, weilBilinearForm_apply]
  have h1 : ∀ x : ℝ,
      (∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv (c • v) y)) =
        star c * ∫ y in (-a)..a, (g (x - y) : ℂ) * deriv u x * star (deriv v y) := fun x ↦ by
    have hd : ∀ y : ℝ, star (deriv (c • v) y) = star c * star (deriv v y) := fun y ↦ by
      rw [show deriv (c • v) y = c * deriv v y by
        simpa only [Pi.smul_def, smul_eq_mul] using deriv_const_mul_field c, star_mul]; ring
    simp_rw [hd, show ∀ y : ℝ, (g (x - y) : ℂ) * deriv u x * (star c * star (deriv v y)) =
      star c * ((g (x - y) : ℂ) * deriv u x * star (deriv v y)) from fun _ ↦ by ring]
    exact intervalIntegral.integral_const_mul (star c) _
  simp_rw [h1]; exact intervalIntegral.integral_const_mul (star c) _

/-- Quadratic scaling of `weilQuadraticForm` under complex scalar multiplication. -/
theorem weilQuadraticForm_smul (g : ℝ → ℝ) (a : ℝ) (c : ℂ) (v : ℝ → ℂ) :
    weilQuadraticForm g a (c • v) = ‖c‖ ^ 2 * weilQuadraticForm g a v := by
  rw [weilQuadraticForm_apply, weilBilinearForm_smul_left, weilBilinearForm_smul_right,
    ← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]; rfl

/-- Additivity of `weilBilinearForm` in the kernel argument `g`. -/
theorem weilBilinearForm_add_kernel {g₁ g₂ : ℝ → ℝ} {a : ℝ} {u v : ℝ → ℂ}
    (ha : 0 < a) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm (fun t ↦ g₁ t + g₂ t) a u v =
      weilBilinearForm g₁ a u v + weilBilinearForm g₂ a u v := by
  rw [weilBilinearForm_apply, weilBilinearForm_apply, weilBilinearForm_apply]
  have hinner : ∀ x : ℝ,
      (∫ y in (-a)..a, ((g₁ (x - y) + g₂ (x - y) : ℝ) : ℂ) * deriv u x * star (deriv v y)) =
        (∫ y in (-a)..a, (g₁ (x - y) : ℂ) * deriv u x * star (deriv v y)) +
          (∫ y in (-a)..a, (g₂ (x - y) : ℂ) * deriv u x * star (deriv v y)) := fun x ↦ by
    rw [show (fun y : ℝ ↦ ((g₁ (x - y) + g₂ (x - y) : ℝ) : ℂ) * deriv u x * star (deriv v y)) =
        fun y : ℝ ↦ (g₁ (x - y) : ℂ) * deriv u x * star (deriv v y) +
          (g₂ (x - y) : ℂ) * deriv u x * star (deriv v y) from funext fun y ↦ by push_cast; ring,
      intervalIntegral.integral_add
        (by simpa only [mul_comm _ (deriv u x), mul_assoc] using
          (intervalIntegrable_weil_inner ha hg₁ hv x).const_mul (deriv u x))
        (by simpa only [mul_comm _ (deriv u x), mul_assoc] using
          (intervalIntegrable_weil_inner ha hg₂ hv x).const_mul (deriv u x))]
  simp_rw [hinner]; exact intervalIntegral.integral_add
    (intervalIntegrable_weil_outer ha hg₁ hu hv) (intervalIntegrable_weil_outer ha hg₂ hu hv)

/-- Threefold kernel decomposition of `weilBilinearForm zetaScrewKernel a u v` into Archimedean,
pole, and prime-power parts. -/
theorem weilBilinearForm_zetaScrewKernel_eq {a : ℝ} {u v : ℝ → ℂ} (ha : 0 < a)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm zetaScrewKernel a u v =
      weilBilinearForm (archScrewKernel (1 / 4) 1) a u v +
        weilBilinearForm poleScrewKernel a u v + weilBilinearForm primeScrewKernel a u v := by
  have harch := continuous_archScrewKernel (by norm_num : (0 : ℝ) < 1 / 4) 1
  have hpole := continuous_poleScrewKernel; have hprime := continuous_primeScrewKernel
  rw [show zetaScrewKernel =
      (archScrewKernel (1 / 4) 1 + poleScrewKernel) + primeScrewKernel from
      funext zetaScrewKernel_apply,
    show weilBilinearForm ((archScrewKernel (1 / 4) 1 + poleScrewKernel) + primeScrewKernel) a u v =
      weilBilinearForm (archScrewKernel (1 / 4) 1 + poleScrewKernel) a u v +
        weilBilinearForm primeScrewKernel a u v from
      weilBilinearForm_add_kernel ha (harch.add hpole) hprime hu hv,
    show weilBilinearForm (archScrewKernel (1 / 4) 1 + poleScrewKernel) a u v =
      weilBilinearForm (archScrewKernel (1 / 4) 1) a u v +
        weilBilinearForm poleScrewKernel a u v from
      weilBilinearForm_add_kernel ha harch hpole hu hv]

/-- **Prime-free window operator theorem**: for `0 < a` and `2 * a ≤ Real.log 2`, the prime-power
channel `weilBilinearForm primeScrewKernel a u v` vanishes identically. -/
theorem weilBilinearForm_primeScrewKernel_eq_zero {a : ℝ} (ha0 : 0 < a)
    (ha : 2 * a ≤ Real.log 2) (u v : ℝ → ℂ) :
    weilBilinearForm primeScrewKernel a u v = 0 := by
  rw [weilBilinearForm_apply]
  have ha_le : -a ≤ a := by linarith
  have hinner : ∀ x ∈ Set.uIcc (-a) a,
      (∫ y in (-a)..a, (primeScrewKernel (x - y) : ℂ) * deriv u x * star (deriv v y)) = 0 := by
    intro x hx; rw [uIcc_of_le ha_le] at hx
    have hzero : ∀ y ∈ Set.uIcc (-a) a,
        (primeScrewKernel (x - y) : ℂ) * deriv u x * star (deriv v y) = 0 := fun y hy ↦ by
      rw [uIcc_of_le ha_le] at hy
      rw [primeScrewKernel_sub_eq_zero_of_two_mul_le_log_two ha hx hy, Complex.ofReal_zero,
        zero_mul, zero_mul]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]

/-- On the prime-free window `2 * a ≤ Real.log 2`, `weilBilinearForm zetaScrewKernel a u v`
reduces to the Archimedean plus pole bilinear form. -/
theorem weilBilinearForm_zetaScrewKernel_eq_arch_add_pole {a : ℝ} {u v : ℝ → ℂ}
    (ha0 : 0 < a) (ha : 2 * a ≤ Real.log 2)
    (hu : TauCeti.IsInH1ZeroInterval (-a) a u) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilBilinearForm zetaScrewKernel a u v =
      weilBilinearForm (fun t ↦ archScrewKernel (1 / 4) 1 t + poleScrewKernel t) a u v := by
  rw [weilBilinearForm_zetaScrewKernel_eq ha0 hu hv,
    weilBilinearForm_primeScrewKernel_eq_zero ha0 ha u v, add_zero,
    weilBilinearForm_add_kernel ha0 (continuous_archScrewKernel (by norm_num : (0 : ℝ) < 1 / 4) 1)
      continuous_poleScrewKernel hu hv]

/-- On the prime-free window `2 * a ≤ Real.log 2`, `weilQuadraticForm zetaScrewKernel a v`
reduces to the Archimedean plus pole quadratic form. -/
theorem weilQuadraticForm_zetaScrewKernel_eq_arch_add_pole {a : ℝ} {v : ℝ → ℂ}
    (ha0 : 0 < a) (ha : 2 * a ≤ Real.log 2) (hv : TauCeti.IsInH1ZeroInterval (-a) a v) :
    weilQuadraticForm zetaScrewKernel a v =
      weilQuadraticForm (fun t ↦ archScrewKernel (1 / 4) 1 t + poleScrewKernel t) a v := by
  rw [weilQuadraticForm_apply, weilBilinearForm_zetaScrewKernel_eq_arch_add_pole ha0 ha hv hv,
    weilQuadraticForm_apply]

end WeilForm

/-! ### Non-vacuity witnesses in `H₀¹(-a, a)` -/

section Witnesses

/-- Symmetric quartic bump function `TauCeti.quarticBump (-a) a` belongs to `H₀¹(-a, a; ℂ)` for
every `a ≥ 0`. -/
theorem isInH1ZeroInterval_quarticBump_symm {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.IsInH1ZeroInterval (-a) a (TauCeti.quarticBump (-a) a) := by
  refine TauCeti.isInH1ZeroInterval_quarticBump ?_ ?_ ?_ <;> linarith

/-- Real-valued localized quartic bump function supported on `[-a, a]`. -/
noncomputable def realQuarticBump (a t : ℝ) : ℝ :=
  if t ∈ Set.Icc (-a) a then ((t - -a) * (a - t)) ^ 2 else 0

/-- Definitional unfolding of `realQuarticBump`. -/
theorem realQuarticBump_def (a t : ℝ) : realQuarticBump a t =
    if t ∈ Set.Icc (-a) a then ((t - -a) * (a - t)) ^ 2 else 0 := by rfl

/-- Pointwise evaluation of `realQuarticBump`. -/
@[simp, grind =]
theorem realQuarticBump_apply (a t : ℝ) : realQuarticBump a t =
    if t ∈ Set.Icc (-a) a then ((t - -a) * (a - t)) ^ 2 else 0 := by rfl

/-- For every `a ≥ 0`, `realQuarticBump a` belongs to `IsInRealH1Zero a`. -/
theorem isInRealH1Zero_realQuarticBump {a : ℝ} (ha : 0 ≤ a) :
    IsInRealH1Zero a (realQuarticBump a) := by
  have heq : (fun t : ℝ ↦ (realQuarticBump a t : ℂ)) = TauCeti.quarticBump (-a) a :=
    funext fun t ↦ by by_cases ht : t ∈ Set.Icc (-a) a <;> simp [realQuarticBump_apply, ht]
  rw [isInRealH1Zero_iff, heq]
  exact isInH1ZeroInterval_quarticBump_symm ha

/-- Non-degeneracy witness: for every `a > 0`, the quadratic form of the quadratic model kernel
`t ↦ -t ^ 2` on `TauCeti.quarticBump (-a) a` is strictly positive. -/
theorem weilQuadraticForm_neg_sq_quarticBump_pos {a : ℝ} (ha : 0 < a) :
    0 < weilQuadraticForm (fun t : ℝ ↦ -t ^ 2) a (TauCeti.quarticBump (-a) a) := by
  let v := TauCeti.quarticBump (-a) a
  have hv : TauCeti.IsInH1ZeroInterval (-a) a v := isInH1ZeroInterval_quarticBump_symm ha.le
  have ha_le : -a ≤ a := by linarith
  have hv_l2 : TauCeti.IsInL2Interval (-a) a (deriv v) :=
    TauCeti.isInL2Interval_iff.mpr hv.isInH1Interval.memLp_deriv
  have hv_int : IntervalIntegrable (fun x : ℝ ↦ x * deriv v x) volume (-a) a :=
    (TauCeti.IsInL2Interval.intervalIntegrable ha_le hv_l2).continuousOn_mul
      (Complex.continuous_ofReal.continuousOn (s := uIcc (-a) a))
  have hv_zero_int : ∫ x in (-a)..a, deriv v x = 0 := by
    rw [hv.isInH1Interval.integral_deriv_eq_sub (left_mem_Icc.mpr ha_le)
      (right_mem_Icc.mpr ha_le), hv.left_eq_zero, hv.right_eq_zero, sub_zero]
  have hi0 : IntervalIntegrable (fun y : ℝ ↦ star (deriv v y)) volume (-a) a :=
    TauCeti.IsInL2Interval.intervalIntegrable ha_le hv_l2.star
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) * star (deriv v y)) volume (-a) a :=
    hi0.continuousOn_mul (Complex.continuous_ofReal.continuousOn (s := uIcc (-a) a))
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ 2 * star (deriv v y)) volume (-a) a :=
    hi0.continuousOn_mul ((Complex.continuous_ofReal.pow 2).continuousOn (s := uIcc (-a) a))
  have hconj0 : ∫ y in (-a)..a, star (deriv v y) = 0 := by
    rw [intervalIntegral_conj_eq, hv_zero_int, star_zero]
  have hinner : ∀ x : ℝ,
      (∫ y in (-a)..a, ((-((x - y) ^ 2) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
        (2 * ∫ y in (-a)..a, (y : ℂ) * star (deriv v y)) * ((x : ℂ) * deriv v x) -
          (∫ y in (-a)..a, (y : ℂ) ^ 2 * star (deriv v y)) * deriv v x := fun x ↦ by
    rw [show (fun y : ℝ ↦ ((-((x - y) ^ 2) : ℝ) : ℂ) * deriv v x * star (deriv v y)) =
        fun y : ℝ ↦ (-(x : ℂ) ^ 2 * deriv v x * star (deriv v y) +
          2 * (x : ℂ) * deriv v x * ((y : ℂ) * star (deriv v y))) -
          deriv v x * ((y : ℂ) ^ 2 * star (deriv v y)) from funext fun y ↦ by push_cast; ring,
      intervalIntegral.integral_sub ((hi0.const_mul _).add (hi1.const_mul _)) (hi2.const_mul _),
      intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hconj0]; ring
  have hconj_y : ∫ y in (-a)..a, (y : ℂ) * star (deriv v y) =
      star (∫ x in (-a)..a, (x : ℂ) * deriv v x) :=
    intervalIntegral_conj_eq (-a) a _ ▸ intervalIntegral.integral_congr fun y _ ↦ by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hbi : weilBilinearForm (fun t : ℝ ↦ -t ^ 2) a v v =
      2 * ((‖∫ x in (-a)..a, (x : ℂ) * deriv v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [weilBilinearForm_apply]; simp_rw [hinner]
    rw [intervalIntegral.integral_sub (hv_int.const_mul _)
      ((TauCeti.IsInL2Interval.intervalIntegrable ha_le hv_l2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hv_zero_int,
      mul_zero, sub_zero, hconj_y, mul_assoc, mul_comm (star _), Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow]
  have hibp : ∫ x in (-a)..a, (x : ℂ) * deriv v x = -∫ x in (-a)..a, v x := by
    have hx_h1 : TauCeti.IsInH1Interval (-a) a (fun x : ℝ ↦ (x : ℂ)) :=
      TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
    have h := TauCeti.integral_deriv_mul_star_add_mul_deriv_star ha_le hv.isInH1Interval hx_h1
    have hdx : ∀ x : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) x = 1 := fun x ↦ by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
    rw [hv.left_eq_zero, hv.right_eq_zero] at h; simp only [zero_mul, sub_zero, hdx] at h
    have hstar : (∫ x in (-a)..a, deriv v x * star (x : ℂ)) =
        ∫ x in (-a)..a, (x : ℂ) * deriv v x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hstar, show (∫ x in (-a)..a, v x * star (1 : ℂ)) = ∫ x in (-a)..a, v x by simp] at h
    exact eq_neg_of_add_eq_zero_left h
  have hv_pos : 0 < (∫ x in (-a)..a, v x).re := by
    have hv_cont : Continuous v := TauCeti.continuous_quarticBump ha_le
    have hre_comm : (∫ x in (-a)..a, v x).re = ∫ x in (-a)..a, (v x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hv_cont.continuousOn.intervalIntegrable).symm
    rw [hre_comm]
    refine intervalIntegral.integral_pos (by linarith)
      (Complex.continuous_re.comp hv_cont).continuousOn (fun x _ ↦ ?_)
      ⟨0, ⟨by linarith, by linarith⟩, TauCeti.quarticBump_re_pos ⟨by linarith, by linarith⟩⟩
    by_cases hx : x ∈ Set.Icc (-a) a
    · simp only [v, TauCeti.quarticBump_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hx).elim),
        Complex.ofReal_re]; positivity
    · simp [v, hx]
  have hne : (∫ x in (-a)..a, (x : ℂ) * deriv v x) ≠ 0 := fun h0 ↦ by
    rw [h0] at hibp; have h0' : (∫ x in (-a)..a, v x) = 0 := neg_eq_zero.mp hibp.symm
    rw [h0', Complex.zero_re] at hv_pos; exact lt_irrefl 0 hv_pos
  rw [weilQuadraticForm_apply, hbi, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.ofReal_re]; positivity
end Witnesses
end Papers.arxiv_2607_24830
