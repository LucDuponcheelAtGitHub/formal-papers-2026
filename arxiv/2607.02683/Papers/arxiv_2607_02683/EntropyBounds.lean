module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2607_02683.BetaBinomialMixtures
public import Papers.arxiv_2607_02683.Defs

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# The Binomial Channel: Finite-$n$ Upper Bounds and Conditional Entropy Bounds

Robbins' Stirling and binomial upper-envelope bounds, closed-form finite-$n$ capacity upper bounds
$\overline{C}_1(n)$ and $\overline{C}_2(n)$ (Section V-B and Appendix G), binomial unimodality,
truncated log-ratio expectation (`expect_log_div_binomialKernel_ge`), and Gaussian/Stirling
conditional binomial entropy bounds (Appendix D) for Favano, Baniasadi, Zieder, Barletta, and
Dytso, *The Binomial Channel: On Capacity, Optimal Inputs, and Beta-Binomial Approximation*
(`arXiv:2607.02683v2`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

private instance instNonemptyProbabilityMeasureI : Nonempty (ProbabilityMeasure unitInterval) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- Dual capacity upper bound: if `infoDensity n x q ≤ B` uniformly over `x ∈ [0, 1]` for a
probability measure `q` assigning positive mass to every `y ≤ n`, then `binomialCapacity n ≤ B`. -/
theorem binomialCapacity_le_of_infoDensity_le {n : ℕ} {B : ℝ} {q : Measure ℕ}
    [IsProbabilityMeasure q] (hq : ∀ y ≤ n, q {y} ≠ 0)
    (hB : ∀ x : unitInterval, infoDensity n x q ≤ B) : binomialCapacity n ≤ B := by
  have hB0 : 0 ≤ B := (infoDensity_nonneg n 0 q).trans (hB 0)
  rw [binomialCapacity_def]
  refine ciSup_le fun μ : ProbabilityMeasure unitInterval ↦ ?_
  have hkl : binomialMutualInfoENNReal n (μ : Measure unitInterval) ≤ ENNReal.ofReal B := by
    rw [binomialMutualInfoENNReal_def]
    refine channelMutualInfo_le_of_ae_klDiv_le (κ := binomialKernel n) (ν := q)
      (Eventually.of_forall fun x ↦ ?_)
    rw [← infoDensityENNReal_def, ← ENNReal.ofReal_toReal
      ((infoDensityENNReal_ne_top_iff (n := n)).mpr fun _ hy _ ↦ hq _ hy), ← infoDensity_def]
    exact ENNReal.ofReal_le_ofReal (hB x)
  rw [binomialMutualInfo_def]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hkl

/-! ### 1. Robbins' Stirling bounds, binomial upper envelope, and finite-`n` upper bounds -/

private lemma log_stirlingSeq_tendsto :
    Tendsto (fun k : ℕ ↦ log (Stirling.stirlingSeq k)) atTop (𝓝 (log √π)) :=
  (continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi

/-- Robbins' upper Stirling log-remainder bound: `log (stirlingSeq m) ≤ log √π + 1 / (12 * m)` for
`1 ≤ m`. -/
theorem log_stirlingSeq_le {m : ℕ} (hm : 1 ≤ m) :
    log (Stirling.stirlingSeq m) ≤ log √π + 1 / (12 * (m : ℝ)) := by
  have hstep (k : ℕ) (hk : 1 ≤ k) : log (Stirling.stirlingSeq k) -
      log (Stirling.stirlingSeq (k + 1)) ≤ 1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) :=
    (Stirling.log_stirlingSeq_sdiff_le k).trans_eq (by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk0, (by positivity : (k : ℝ) + 1 ≠ 0)]; ring)
  have htel (N : ℕ) : log (Stirling.stirlingSeq m) - log (Stirling.stirlingSeq (N + m)) ≤
      1 / (12 * (m : ℝ)) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep (j + m) (by omega)
    simp_rw [show ∀ j, j + m + 1 = j + 1 + m by omega] at hsum
    rw [Finset.sum_range_sub' (fun j ↦ log (Stirling.stirlingSeq (j + m))) N,
      Finset.sum_range_sub' (fun j ↦ 1 / (12 * ((j + m : ℕ) : ℝ))) N] at hsum
    simp only [zero_add] at hsum
    exact hsum.trans (sub_le_self _ (by positivity))
  have hlim : Tendsto (fun N : ℕ ↦ log (Stirling.stirlingSeq m) -
      log (Stirling.stirlingSeq (N + m))) atTop (𝓝 (log (Stirling.stirlingSeq m) - log √π)) :=
    tendsto_const_nhds.sub (log_stirlingSeq_tendsto.comp (tendsto_add_atTop_nat m))
  linarith [le_of_tendsto hlim (Eventually.of_forall htel)]

/-- Robbins' lower Stirling log-remainder bound: `log √π + 1 / (12 * m + 1) ≤ log (stirlingSeq m)`
for `1 ≤ m`. -/
theorem log_sqrt_pi_add_le_log_stirlingSeq {m : ℕ} (hm : 1 ≤ m) :
    log √π + 1 / (12 * (m : ℝ) + 1) ≤ log (Stirling.stirlingSeq m) := by
  have hstep (k : ℕ) : 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((k + 2 : ℕ) : ℝ) + 1) ≤
      log (Stirling.stirlingSeq (k + 1)) - log (Stirling.stirlingSeq (k + 2)) := by
    have hhs := Stirling.log_stirlingSeq_sdiff_hasSum k
    refine le_trans ?_ (hhs.tsum_eq ▸ Summable.le_tsum hhs.summable 0 fun _ _ ↦ by positivity)
    set x : ℝ := ((k + 1 : ℕ) : ℝ)
    have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    rw [show ((k + 2 : ℕ) : ℝ) = x + 1 by dsimp [x]; push_cast; ring]
    simp only [Nat.cast_one, zero_add, pow_one]
    rw [sub_le_iff_le_add, ← sub_nonneg]
    have halg : 1 / (2 * (1 : ℝ) + 1) * (1 / (2 * x + 1)) ^ 2 + 1 / (12 * (x + 1) + 1) -
        1 / (12 * x + 1) =
        (24 * x - 23) / (3 * (2 * x + 1) ^ 2 * (12 * x + 1) * (12 * (x + 1) + 1)) := by
      field_simp [(by linarith : 12 * x + 1 ≠ 0), (by linarith : 12 * (x + 1) + 1 ≠ 0),
        (by linarith : 2 * x + 1 ≠ 0)]; ring
    rw [halg]; exact div_nonneg (by linarith) (by positivity)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have htel (N : ℕ) : 1 / (12 * ((m' + 1 : ℕ) : ℝ) + 1) -
      1 / (12 * ((N + (m' + 1) : ℕ) : ℝ) + 1) ≤
      log (Stirling.stirlingSeq (m' + 1)) - log (Stirling.stirlingSeq (N + (m' + 1))) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep (j + m')
    simp_rw [show ∀ j, j + m' + 1 = j + (m' + 1) by omega,
      show ∀ j, j + m' + 2 = j + 1 + (m' + 1) by omega] at hsum
    rw [Finset.sum_range_sub' (fun j ↦ 1 / (12 * ((j + (m' + 1) : ℕ) : ℝ) + 1)) N,
      Finset.sum_range_sub' (fun j ↦ log (Stirling.stirlingSeq (j + (m' + 1)))) N] at hsum
    simpa only [zero_add] using hsum
  have hlim1 : Tendsto (fun N : ℕ ↦ 1 / (12 * ((m' + 1 : ℕ) : ℝ) + 1) -
      1 / (12 * ((N + (m' + 1) : ℕ) : ℝ) + 1)) atTop
      (𝓝 (1 / (12 * ((m' + 1 : ℕ) : ℝ) + 1) - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    simp_rw [Nat.cast_add]
    exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity)).atTop_add tendsto_const_nhds
  have hlim2 : Tendsto (fun N : ℕ ↦ log (Stirling.stirlingSeq (m' + 1)) -
      log (Stirling.stirlingSeq (N + (m' + 1)))) atTop
      (𝓝 (log (Stirling.stirlingSeq (m' + 1)) - log √π)) :=
    tendsto_const_nhds.sub (log_stirlingSeq_tendsto.comp (tendsto_add_atTop_nat (m' + 1)))
  linarith [le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall htel)]

/-- Pointwise binomial upper-envelope inequality $P_{Y \mid X}(y \mid x) \le M_n(y)$ for `1 ≤ n`
and `y ≤ n`, matching `0 ^ 0 = 1` at `y = 0` and `y = n`. -/
theorem binomialKernel_real_le_envelope {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) (x : unitInterval) :
    (binomialKernel n x).real {y} ≤
      (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y) := by
  rw [binomialKernel_real_singleton]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx0 : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have hx1 : 0 ≤ 1 - (x : ℝ) := unitInterval.one_sub_nonneg x
  rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, one_mul,
      CharP.cast_eq_zero, zero_div, one_pow]
    exact pow_le_one₀ hx1 (by linarith)
  · rcases eq_or_lt_of_le hy with rfl | hyn
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one,
        div_self hn0.ne', sub_self, one_pow]
      exact pow_le_one₀ hx0 (unitInterval.le_one x)
    · set p : ℝ := (y : ℝ) / n
      have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hy0) hn0
      have hp1 : 0 < 1 - p := sub_pos.mpr ((div_lt_one hn0).mpr (mod_cast hyn))
      have hpe (u : ℝ) (hu : 0 ≤ u) (k : ℕ) : u ^ k ≤ exp ((k : ℝ) * (u - 1)) :=
        (pow_le_pow_left₀ hu (by linarith [add_one_le_exp (u - 1)]) k).trans_eq
          (exp_nat_mul (u - 1) k).symm
      have hrat : ((x : ℝ) / p) ^ y * ((1 - (x : ℝ)) / (1 - p)) ^ (n - y) ≤ 1 := by
        refine (mul_le_mul (hpe _ (div_nonneg hx0 hp0.le) y)
          (hpe _ (div_nonneg hx1 hp1.le) (n - y)) (by positivity) (by positivity)).trans_eq ?_
        rw [← exp_add]
        have hexp0 : (y : ℝ) * ((x : ℝ) / p - 1) + ((n - y : ℕ) : ℝ) *
            ((1 - (x : ℝ)) / (1 - p) - 1) = 0 := by
          have hp_eq : p * n = y := div_mul_cancel₀ _ hn0.ne'
          rw [Nat.cast_sub hy]; field_simp [hp0.ne', hp1.ne']; nlinarith [hp_eq]
        rw [hexp0, exp_zero]
      have hmul := mul_le_mul_of_nonneg_right hrat
        (mul_nonneg (pow_nonneg hp0.le y) (pow_nonneg hp1.le (n - y)))
      rw [one_mul, mul_mul_mul_comm, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ hp0.ne',
        div_mul_cancel₀ _ hp1.ne'] at hmul
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)

/-- **Robbins' Binomial Envelope Bound** (Eq. (239)): for `1 ≤ y < n`,
$\binom{n}{y} (y / n)^y (1 - y / n)^{n - y} \le \sqrt{n / (2 \pi y (n - y))}$. -/
theorem binomialEnvelope_le {n y : ℕ} (hy0 : 1 ≤ y) (hyn : y < n) :
    (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y) ≤
      √((n : ℝ) / (2 * π * (y : ℝ) * ((n - y : ℕ) : ℝ))) := by
  have hy_le : y ≤ n := hyn.le
  have hny1 : 1 ≤ n - y := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy0
  have hny_pos : (0 : ℝ) < ((n - y : ℕ) : ℝ) := Nat.cast_pos.mpr hny1
  have h1sub : 1 - (y : ℝ) / n = ((n - y : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hy_le]; field_simp [hn_pos.ne']
  have hch_pos : (0 : ℝ) < n.choose y := Nat.cast_pos.mpr (Nat.choose_pos hy_le)
  have hfac (m : ℕ) (hm : 1 ≤ m) : log (m.factorial : ℝ) = log (Stirling.stirlingSeq m) +
      (1 / 2 : ℝ) * log (2 * (m : ℝ)) + (m : ℝ) * log (m : ℝ) - (m : ℝ) := by
    have h := Stirling.log_stirlingSeq_formula m
    rw [log_div (Nat.cast_pos.mpr hm).ne' (exp_pos 1).ne', log_exp] at h; linarith
  have hch_log : log (n.choose y : ℝ) =
      log (n.factorial : ℝ) - log (y.factorial : ℝ) - log ((n - y).factorial : ℝ) := by
    have hid : (n.choose y : ℝ) * (y.factorial : ℝ) * ((n - y).factorial : ℝ) = n.factorial :=
      mod_cast Nat.choose_mul_factorial_mul_factorial hy_le
    have hyf : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnyf : ((n - y).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlog := congrArg log hid
    rw [log_mul (mul_ne_zero hch_pos.ne' hyf) hnyf, log_mul hch_pos.ne' hyf] at hlog; linarith
  refine (log_le_log_iff (by rw [h1sub]; positivity) (sqrt_pos.mpr (by positivity))).mp ?_
  rw [h1sub, log_mul (mul_pos hch_pos (pow_pos (div_pos hy_pos hn_pos) y)).ne'
      (pow_pos (div_pos hny_pos hn_pos) _).ne',
    log_mul hch_pos.ne' (pow_pos (div_pos hy_pos hn_pos) y).ne', log_pow, log_pow,
    log_div hy_pos.ne' hn_pos.ne', log_div hny_pos.ne' hn_pos.ne', hch_log,
    hfac n hn1, hfac y hy0, hfac (n - y) hny1]
  have hsub_cast : (y : ℝ) + ((n - y : ℕ) : ℝ) = n := by rw [Nat.cast_sub hy_le]; ring
  have hstirl : log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq y) -
      log (Stirling.stirlingSeq (n - y)) ≤ -log √π := by
    have hrem : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * (y : ℝ) + 1) +
        1 / (12 * ((n - y : ℕ) : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity), ← sub_nonneg]
      have hadd : (1 / (12 * (y : ℝ) + 1) + 1 / (12 * ((n - y : ℕ) : ℝ) + 1)) * (12 * (n : ℝ)) -
          1 = (144 * ((y : ℝ) ^ 2 + (y : ℝ) * ((n - y : ℕ) : ℝ) + ((n - y : ℕ) : ℝ) ^ 2) +
            12 * ((y : ℝ) + ((n - y : ℕ) : ℝ)) - 1) /
            ((12 * (y : ℝ) + 1) * (12 * ((n - y : ℕ) : ℝ) + 1)) := by
        rw [← hsub_cast]; field_simp [(by positivity : 12 * (y : ℝ) + 1 ≠ 0),
          (by positivity : 12 * ((n - y : ℕ) : ℝ) + 1 ≠ 0)]; ring
      rw [hadd]; refine div_nonneg ?_ (by positivity)
      have : (1 : ℝ) ≤ y := mod_cast hy0; nlinarith
    linarith [log_stirlingSeq_le hn1, log_sqrt_pi_add_le_log_stirlingSeq hy0,
      log_sqrt_pi_add_le_log_stirlingSeq hny1]
  have hrad : -log √π + (1 / 2 : ℝ) * (log (2 * (n : ℝ)) - log (2 * (y : ℝ)) -
      log (2 * ((n - y : ℕ) : ℝ))) = log √((n : ℝ) / (2 * π * (y : ℝ) * ((n - y : ℕ) : ℝ))) := by
    rw [log_sqrt pi_pos.le, log_sqrt (by positivity), log_div hn_pos.ne' (by positivity),
      log_mul (mul_pos (mul_pos two_pos pi_pos) hy_pos).ne' hny_pos.ne',
      log_mul (mul_pos two_pos pi_pos).ne' hy_pos.ne', log_mul two_pos.ne' pi_pos.ne',
      log_mul two_pos.ne' hn_pos.ne', log_mul two_pos.ne' hy_pos.ne',
      log_mul two_pos.ne' hny_pos.ne']; ring
  rw [← hrad]; linarith [hstirl, congrArg (· * log (n : ℝ)) hsub_cast, hsub_cast]

/-- First finite-`n` capacity upper bound
$\overline{C}_1(n) = \log \sum_{y = 0}^n \binom{n}{y} (y / n)^y (1 - y / n)^{n - y}$. -/
noncomputable def capacityFiniteUB1 (n : ℕ) : ℝ :=
  log (∑ y ∈ Finset.Iic n, (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y))

theorem capacityFiniteUB1_def (n : ℕ) : capacityFiniteUB1 n =
    log (∑ y ∈ Finset.Iic n,
      (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y)) := by rfl

/-- Second closed-form finite-`n` capacity upper bound
$\overline{C}_2(n) = \log(2 + \sqrt{n\pi/2})$. -/
noncomputable def capacityFiniteUB2 (n : ℕ) : ℝ := log (2 + √((n : ℝ) * π / 2))

theorem capacityFiniteUB2_def (n : ℕ) : capacityFiniteUB2 n = log (2 + √((n : ℝ) * π / 2)) := by rfl

/-- **Theorem 4**: $C(n) \le \overline{C}_1(n)$ for `1 ≤ n`. -/
theorem binomialCapacity_le_capacityFiniteUB1 {n : ℕ} (hn : 1 ≤ n) :
    binomialCapacity n ≤ capacityFiniteUB1 n := by
  let M (y : ℕ) : ℝ := (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y)
  let S : ℝ := ∑ y ∈ Finset.Iic n, M y
  have hM_pos {y : ℕ} (hy : y ≤ n) : 0 < M y := lt_of_lt_of_le (by
    rw [binomialKernel_real_singleton]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy)) (pow_pos (by norm_num) y))
      (pow_pos (by norm_num) (n - y))) (binomialKernel_real_le_envelope hn hy ⟨1 / 2, by norm_num⟩)
  have hS_pos : 0 < S := lt_of_lt_of_le (by simp [M] : 0 < M 0)
    (Finset.single_le_sum (fun y hy ↦ (hM_pos (Finset.mem_Iic.mp hy)).le) (by simp))
  let q : Measure ℕ := ∑ y ∈ Finset.Iic n, ENNReal.ofReal (M y / S) • Measure.dirac y
  have hq_sing {y : ℕ} (hy : y ≤ n) : q {y} = ENNReal.ofReal (M y / S) := by
    rw [sum_apply, Finset.sum_eq_single y (fun _ _ hky ↦ by simp [hky])
      (fun h ↦ False.elim (h (Finset.mem_Iic.mpr hy)))]; simp
  let _ : IsProbabilityMeasure q := ⟨by
    rw [sum_apply]; simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y hy ↦
        div_nonneg (hM_pos (Finset.mem_Iic.mp hy)).le hS_pos.le,
      ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one]⟩
  have hq_ne {y : ℕ} (hy : y ≤ n) : q {y} ≠ 0 :=
    hq_sing hy ▸ (ENNReal.ofReal_pos.mpr (div_pos (hM_pos hy) hS_pos)).ne'
  rw [capacityFiniteUB1_def]
  refine binomialCapacity_le_of_infoDensity_le (fun _ hy ↦ hq_ne hy) fun x ↦ ?_
  rw [infoDensity_eq_sum x fun _ hy ↦ hq_ne hy]
  refine (Finset.sum_le_sum (g := fun y ↦ (binomialKernel n x).real {y} * log S)
    fun y hy ↦ ?_).trans_eq ?_
  · have hy' := Finset.mem_Iic.mp hy
    by_cases hp0 : (binomialKernel n x).real {y} = 0; · rw [hp0]; simp
    have hp_pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hq_real : q.real {y} = M y / S := by
      rw [Measure.real, hq_sing hy', ENNReal.toReal_ofReal (div_nonneg (hM_pos hy').le hS_pos.le)]
    rw [hq_real, div_div_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos (mul_pos hp_pos hS_pos) (hM_pos hy'))
      ((div_le_iff₀ (hM_pos hy')).mpr (by nlinarith [binomialKernel_real_le_envelope hn hy' x])))
      hp_pos.le
  · have hprob : ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} = 1 := by
      simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x)
    rw [← Finset.sum_mul, hprob, one_mul]

private lemma riemann_inv_sqrt_le_pi {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * (∑ y ∈ Finset.Icc 1 (n - 1),
      1 / √(((y : ℝ) / n) * (1 - (y : ℝ) / n))) ≤ π := by
  let g (t : ℝ) : ℝ := 1 / √(t * (1 - t))
  have hg_eq : g = fun t ↦ π * betaPDFReal (1 / 2) (1 / 2) t := by
    ext t; dsimp [g]; by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [betaPDFReal_one_half ht]; field_simp [pi_ne_zero]
    · have hnp : t * (1 - t) ≤ 0 := by
        rw [mem_Ioo, not_and_or] at ht; rcases ht with h0 | h1
        · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) (by linarith [not_lt.mp h0])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [not_lt.mp h1])
            (by linarith [not_lt.mp h1])
      rw [sqrt_eq_zero_of_nonpos hnp, div_zero]; dsimp only [betaPDFReal]
      split_ifs with h12
      · exact False.elim (ht (mem_Ioo.mpr h12))
      · ring
  let _ : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hg_nn (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hg_int : Integrable g volume := by
    rw [hg_eq]
    have hb : Integrable (fun t ↦ betaPDFReal (1 / 2) (1 / 2) t • (1 : ℝ)) volume :=
      (integrable_betaMeasure_iff (α := 1 / 2) (β := 1 / 2)
        (by norm_num) (by norm_num)).mp (integrable_const 1)
    simpa only [smul_eq_mul, mul_one] using hb.const_mul π
  have hg_tot : ∫ t in (0 : ℝ)..1, g t = π := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    have hind : (Ioo (0 : ℝ) 1).indicator g = g := by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · exact indicator_of_mem ht g
      · rw [indicator_of_notMem ht, hg_eq]; dsimp only [betaPDFReal]
        split_ifs with h12
        · exact False.elim (ht (mem_Ioo.mpr h12))
        · ring
    have hprob : ∫ t, betaPDFReal (1 / 2) (1 / 2) t = 1 := by
      have h1 := (integral_betaMeasure_eq (α := 1 / 2) (β := 1 / 2)
        (by norm_num) (by norm_num) (fun _ : ℝ ↦ (1 : ℝ))).symm
      rw [integral_const, probReal_univ, one_smul] at h1
      simpa [smul_eq_mul] using h1
    rw [hind, hg_eq, integral_const_mul, hprob, mul_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let subInt (k : ℕ) : ℝ := ∫ t in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), g t
  have hsub_nn (k : ℕ) : 0 ≤ subInt k :=
    intervalIntegral.integral_nonneg (by push_cast; gcongr; linarith) fun t _ ↦ hg_nn t
  have hsum_adj : ∑ k ∈ Finset.range n, subInt k = π := by
    simpa only [Nat.cast_zero, zero_div, div_self hn_pos.ne', hg_tot] using
      intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / n)
        (f := g) (μ := volume) (n := n) fun _ _ ↦ hg_int.intervalIntegrable
  let idx (y : ℕ) : ℕ := if 2 * y ≤ n then y - 1 else y
  have hidx_inj : InjOn idx (Finset.Icc 1 (n - 1)) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have := Finset.mem_Icc.mp hy₁; have := Finset.mem_Icc.mp hy₂
    dsimp [idx] at heq; split_ifs at heq <;> omega
  have hterm {y : ℕ} (hy : y ∈ Finset.Icc 1 (n - 1)) :
      (1 / (n : ℝ)) * g ((y : ℝ) / n) ≤ subInt (idx y) := by
    have hyb := Finset.mem_Icc.mp hy; have hyn : y < n := by omega
    have hle_ab : ((idx y : ℕ) : ℝ) / n ≤ (((idx y + 1 : ℕ) : ℝ)) / n := by
      push_cast; gcongr; linarith
    dsimp only [subInt]
    rw [show (1 / (n : ℝ)) * g ((y : ℝ) / n) =
        ∫ _ in ((idx y : ℕ) : ℝ) / n..(((idx y + 1 : ℕ) : ℝ)) / n, g ((y : ℝ) / n) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; field_simp [hn_pos.ne']; ring,
      intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_of_le hle_ab]
    refine setIntegral_mono_ae_restrict intervalIntegrable_const.1 hg_int.integrableOn ?_
    change ∀ᵐ t ∂volume.restrict (Ioc (((idx y : ℕ) : ℝ) / n) (((idx y + 1 : ℕ) : ℝ) / n)),
      g ((y : ℝ) / n) ≤ g t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with t ht0 ht1 hmem
    dsimp only [idx] at hmem; split_ifs at hmem with hhalf
    · rw [Nat.cast_sub hyb.1, Nat.cast_one, show ((y - 1 + 1 : ℕ) : ℝ) = y from
        mod_cast Nat.sub_add_cancel hyb.1] at hmem
      have ht_pos : 0 < t := lt_of_le_of_ne ((div_nonneg (by
        have : (1 : ℝ) ≤ y := mod_cast hyb.1; linarith) hn_pos.le).trans hmem.1.le) ht0.symm
      have hy_half : (y : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr
        (by have : 2 * (y : ℝ) ≤ n := mod_cast hhalf; linarith)
      exact one_div_le_one_div_of_le (sqrt_pos.mpr (mul_pos ht_pos (by linarith [hmem.2])))
        (sqrt_le_sqrt (by nlinarith [hmem.2, hy_half]))
    · push_cast at hmem
      have hy_half : 1 / 2 < (y : ℝ) / n := (lt_div_iff₀ hn_pos).mpr
        (by have : (n : ℝ) < 2 * y := mod_cast not_le.mp hhalf; linarith)
      have ht_lt1 : t < 1 := lt_of_le_of_ne (hmem.2.trans ((div_le_one hn_pos).mpr
        (by exact_mod_cast hyn))) ht1
      exact one_div_le_one_div_of_le (sqrt_pos.mpr (mul_pos (by linarith [hmem.1])
        (sub_pos.mpr ht_lt1))) (sqrt_le_sqrt (by nlinarith [hmem.1, hy_half]))
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun y hy ↦ hterm hy).trans
    (((Finset.sum_image fun _ hx _ hy h ↦ hidx_inj hx hy h).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun y hy ↦ by
        have := Finset.mem_Icc.mp hy; dsimp [idx]; split_ifs <;> simp <;> omega)
        fun k _ _ ↦ hsub_nn k)).trans_eq hsum_adj)

/-- **Corollary 1**: $\overline{C}_1(n) \le \overline{C}_2(n)$ for
all `1 ≤ n`. -/
theorem capacityFiniteUB1_le_capacityFiniteUB2 {n : ℕ} (hn : 1 ≤ n) :
    capacityFiniteUB1 n ≤ capacityFiniteUB2 n := by
  let M (y : ℕ) : ℝ := (n.choose y : ℝ) * ((y : ℝ) / n) ^ y * (1 - (y : ℝ) / n) ^ (n - y)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : Finset.Iic n = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by ext; simp; omega
  have hsum_eq : ∑ y ∈ Finset.Iic n, M y = 2 + ∑ y ∈ Finset.Icc 1 (n - 1), M y := by
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    simp only [M, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_self, div_self hn_pos.ne', one_pow]; ring
  have hM_nn (y : ℕ) (hy : y ∈ Finset.Icc 1 (n - 1)) : 0 ≤ M y := by
    have : (y : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr
      (mod_cast (by have := (Finset.mem_Icc.mp hy).2; omega : y ≤ n))
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
      (pow_nonneg (sub_nonneg.mpr this) _)
  rw [capacityFiniteUB1_def, capacityFiniteUB2_def]
  refine log_le_log (by rw [hsum_eq]; linarith [Finset.sum_nonneg hM_nn]) ?_
  rw [hsum_eq, add_le_add_iff_left]
  calc ∑ y ∈ Finset.Icc 1 (n - 1), M y
      ≤ ∑ y ∈ Finset.Icc 1 (n - 1), √((n : ℝ) / (2 * π * (y : ℝ) * ((n - y : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun y hy ↦ binomialEnvelope_le (Finset.mem_Icc.mp hy).1
          (by have := (Finset.mem_Icc.mp hy).2; omega)
    _ = √((n : ℝ) / (2 * π)) * ((1 / (n : ℝ)) * ∑ y ∈ Finset.Icc 1 (n - 1),
          1 / √(((y : ℝ) / n) * (1 - (y : ℝ) / n))) := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyb := Finset.mem_Icc.mp hy; have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hyb.1
        have hny_pos : (0 : ℝ) < ((n - y : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1sub : 1 - (y : ℝ) / n = ((n - y : ℕ) : ℝ) / n := by
          rw [Nat.cast_sub (by omega : y ≤ n)]; field_simp [hn_pos.ne']
        rw [h1sub]; refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, sq_sqrt (by positivity),
          sq_sqrt (by positivity), sq_sqrt (by positivity)]
        field_simp [hn_pos.ne', pi_ne_zero, hy_pos.ne', hny_pos.ne']
    _ ≤ √((n : ℝ) / (2 * π)) * π := mul_le_mul_of_nonneg_left (riemann_inv_sqrt_le_pi hn)
          (sqrt_nonneg _)
    _ = √((n : ℝ) * π / 2) := (sq_eq_sq₀ (by positivity) (by positivity)).mp
        (by rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; field_simp [pi_ne_zero])

/-- **Corollary 1**: $C(n) \le \overline{C}_2(n)$ for `1 ≤ n`. -/
theorem binomialCapacity_le_capacityFiniteUB2 {n : ℕ} (hn : 1 ≤ n) :
    binomialCapacity n ≤ capacityFiniteUB2 n :=
  (binomialCapacity_le_capacityFiniteUB1 hn).trans (capacityFiniteUB1_le_capacityFiniteUB2 hn)

/-! ### 2. Binomial unimodality, truncated log-ratio expectation, and conditional entropy -/

/-- Binomial PMF nondecreasing step for `1 ≤ y ≤ n` and `y ≤ (n + 1) * x` (Appendix D). -/
theorem binomialKernel_real_pred_le {n y : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n) (x : unitInterval)
    (hle : (y : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (x : ℝ)) :
    (binomialKernel n x).real {y - 1} ≤ (binomialKernel n x).real {y} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [show k + 1 - 1 = k by omega, binomialKernel_real_singleton, binomialKernel_real_singleton]
  have hch : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ (x : ℝ) k,
    pow_succ (1 - (x : ℝ)) (n - (k + 1))]
  have hkey : ((k : ℝ) + 1) * (1 - (x : ℝ)) ≤ ((n - k : ℕ) : ℝ) * (x : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; push_cast at hle ⊢
    nlinarith [unitInterval.nonneg x, unitInterval.le_one x]
  have hnn : 0 ≤ (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1)) :=
    mul_nonneg (pow_nonneg (unitInterval.nonneg x) _) (pow_nonneg (unitInterval.one_sub_nonneg x) _)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc (n.choose k : ℝ) * (x : ℝ) ^ k * ((1 - (x : ℝ)) ^ (n - (k + 1)) * (1 - (x : ℝ)))
      = ((n.choose k : ℝ) * (((k : ℝ) + 1) * (1 - (x : ℝ)))) *
          ((x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1))) / ((k : ℝ) + 1) := by
        field_simp [hk1.ne']
    _ ≤ ((n.choose k : ℝ) * (((n - k : ℕ) : ℝ) * (x : ℝ))) *
          ((x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1))) / ((k : ℝ) + 1) := by gcongr
    _ = (n.choose (k + 1) : ℝ) * ((x : ℝ) ^ k * (x : ℝ)) * (1 - (x : ℝ)) ^ (n - (k + 1)) := by
        rw [← mul_assoc (n.choose k : ℝ), ← hch]; field_simp [hk1.ne']

/-- Binomial PMF nonincreasing step for `1 ≤ y ≤ n` and `(n + 1) * x ≤ y` (Appendix D). -/
theorem binomialKernel_real_le_pred {n y : ℕ} (hy1 : 1 ≤ y) (hyn : y ≤ n) (x : unitInterval)
    (hge : ((n + 1 : ℕ) : ℝ) * (x : ℝ) ≤ (y : ℝ)) :
    (binomialKernel n x).real {y} ≤ (binomialKernel n x).real {y - 1} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [show k + 1 - 1 = k by omega, binomialKernel_real_singleton, binomialKernel_real_singleton]
  have hch : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ (x : ℝ) k,
    pow_succ (1 - (x : ℝ)) (n - (k + 1))]
  have hkey : ((n - k : ℕ) : ℝ) * (x : ℝ) ≤ ((k : ℝ) + 1) * (1 - (x : ℝ)) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; push_cast at hge ⊢
    nlinarith [unitInterval.nonneg x, unitInterval.le_one x]
  have hnn : 0 ≤ (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1)) :=
    mul_nonneg (pow_nonneg (unitInterval.nonneg x) _) (pow_nonneg (unitInterval.one_sub_nonneg x) _)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc (n.choose (k + 1) : ℝ) * ((x : ℝ) ^ k * (x : ℝ)) * (1 - (x : ℝ)) ^ (n - (k + 1))
      = ((n.choose k : ℝ) * (((n - k : ℕ) : ℝ) * (x : ℝ))) *
          ((x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1))) / ((k : ℝ) + 1) := by
        rw [← mul_assoc (n.choose k : ℝ), ← hch]; field_simp [hk1.ne']
    _ ≤ ((n.choose k : ℝ) * (((k : ℝ) + 1) * (1 - (x : ℝ)))) *
          ((x : ℝ) ^ k * (1 - (x : ℝ)) ^ (n - (k + 1))) / ((k : ℝ) + 1) := by gcongr
    _ = (n.choose k : ℝ) * (x : ℝ) ^ k * ((1 - (x : ℝ)) ^ (n - (k + 1)) * (1 - (x : ℝ))) := by
        field_simp [hk1.ne']

/-- **Lemma** (`\label{lem:expect_log_binomial}`, `main.tex:2658`): for `1 ≤ n` and `x ∈ [0, 1]`,
$\mathbb{E}[\mathbf{1}(0 < Y \le n) \log(Y / n) \mid X = x] \ge (1 - (1 - x)^n) \log x - 1$. -/
theorem expect_log_div_binomialKernel_ge {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    (1 - (1 - (x : ℝ)) ^ n) * log (x : ℝ) - 1 ≤
      ∑ y ∈ Finset.Icc 1 n, (binomialKernel n x).real {y} * log ((y : ℝ) / (n : ℝ)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx0
  · rw [← hx0, log_zero, mul_zero, zero_sub]
    refine le_trans (by norm_num) (Finset.sum_nonneg fun y hy ↦ ?_)
    have hy1 : y ≠ 0 := by have := (Finset.mem_Icc.mp hy).1; omega
    have h0 : (binomialKernel n x).real {y} = 0 := by
      rw [show x = 0 from Subtype.ext hx0.symm, binomialKernel_zero_right, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton y)]
      simp [hy1]
    rw [h0, zero_mul]
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum1 : ∑ y ∈ Finset.Icc 1 n, (binomialKernel n x).real {y} = 1 - (1 - (x : ℝ)) ^ n := by
      have htot : ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} = 1 := by
        simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x)
      rw [show Finset.Iic n = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
        Finset.sum_insert (by simp), binomialKernel_real_singleton] at htot
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
        at htot; linarith
    have hpt (y : ℕ) (hy : y ∈ Finset.Icc 1 n) :
        (binomialKernel n x).real {y} * (log (x : ℝ) + (1 - 2 * (n : ℝ) * (x : ℝ) / (y + 1))) ≤
          (binomialKernel n x).real {y} * log ((y : ℝ) / (n : ℝ)) := by
      have hy1 : (1 : ℝ) ≤ y := mod_cast (Finset.mem_Icc.mp hy).1
      have hy0 : (0 : ℝ) < y := by linarith
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have hsplit : log ((y : ℝ) / (n : ℝ)) = log (x : ℝ) - log ((n : ℝ) * (x : ℝ) / y) := by
        rw [log_div hy0.ne' hn0.ne', log_div (mul_pos hn0 hx0).ne' hy0.ne',
          log_mul hn0.ne' hx0.ne']; ring
      have hfrac : (n : ℝ) * (x : ℝ) / y ≤ 2 * (n : ℝ) * (x : ℝ) / (y + 1) := by
        rw [div_le_div_iff₀ hy0 (by positivity)]; nlinarith [mul_pos hn0 hx0]
      linarith [log_le_sub_one_of_pos (div_pos (mul_pos hn0 hx0) hy0)]
    have hbinom_shift : ∑ y ∈ Finset.Icc 1 n,
        (binomialKernel n x).real {y} * (2 * (n : ℝ) * (x : ℝ) / ((y : ℝ) + 1)) =
        (2 * (n : ℝ) / ((n : ℝ) + 1)) *
          (1 - (1 - (x : ℝ)) ^ (n + 1) - ((n : ℝ) + 1) * (x : ℝ) * (1 - (x : ℝ)) ^ n) := by
      have hterm (y : ℕ) (_ : y ∈ Finset.Icc 1 n) :
          (binomialKernel n x).real {y} * (2 * (n : ℝ) * (x : ℝ) / ((y : ℝ) + 1)) =
          (2 * (n : ℝ) / ((n : ℝ) + 1)) * (binomialKernel (n + 1) x).real {y + 1} := by
        rw [binomialKernel_real_singleton, binomialKernel_real_singleton, Nat.add_sub_add_right,
          pow_succ (x : ℝ) y, mul_div_assoc', div_mul_eq_mul_div,
          div_eq_div_iff (by positivity) (by positivity)]
        have hch : (((n + 1).choose (y + 1) : ℝ)) * ((y : ℝ) + 1) =
            ((n : ℝ) + 1) * (n.choose y : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n y).symm
        linear_combination -2 * (n : ℝ) * (x : ℝ) ^ y * (x : ℝ) * (1 - (x : ℝ)) ^ (n - y) * hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
      have htot : ∑ k ∈ Finset.Iic (n + 1), (binomialKernel (n + 1) x).real {k} = 1 := by
        simpa only [binomialOutput_dirac] using
          sum_Iic_binomialOutput_real_singleton (n + 1) (.dirac x)
      have himg : (Finset.Icc 1 n).image (· + 1) = Finset.Icc 2 (n + 1) := by
        ext k; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨by rintro ⟨y, hy, rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
      rw [show Finset.Iic (n + 1) = insert 0 (insert 1 (Finset.Icc 2 (n + 1))) by ext; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← himg,
        Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h), binomialKernel_real_singleton,
        binomialKernel_real_singleton] at htot
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add,
        pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel] at htot; linarith
    have hcalc : ∑ y ∈ Finset.Icc 1 n,
        (binomialKernel n x).real {y} * (log (x : ℝ) + (1 - 2 * (n : ℝ) * (x : ℝ) / (y + 1))) =
        (1 - (1 - (x : ℝ)) ^ n) * log (x : ℝ) - 1 +
          (2 + (1 - (x : ℝ)) ^ n * ((n : ℝ) - 1 + 2 * (n : ℝ) ^ 2 * (x : ℝ))) / ((n : ℝ) + 1) := by
      have hdistrib : ∑ y ∈ Finset.Icc 1 n, (binomialKernel n x).real {y} *
          (log (x : ℝ) + (1 - 2 * (n : ℝ) * (x : ℝ) / (y + 1))) =
          (∑ y ∈ Finset.Icc 1 n, (binomialKernel n x).real {y}) * (log (x : ℝ) + 1) -
            ∑ y ∈ Finset.Icc 1 n, (binomialKernel n x).real {y} *
              (2 * (n : ℝ) * (x : ℝ) / ((y : ℝ) + 1)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdistrib, hsum1, hbinom_shift, pow_succ (1 - (x : ℝ)) n]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    have hrem : 0 ≤ (2 + (1 - (x : ℝ)) ^ n * ((n : ℝ) - 1 + 2 * (n : ℝ) ^ 2 * (x : ℝ))) /
        ((n : ℝ) + 1) := by
      refine div_nonneg ?_ (by positivity)
      have hn1 : (1 : ℝ) ≤ n := mod_cast hn
      have h1x : 0 ≤ (1 - (x : ℝ)) ^ n := pow_nonneg (unitInterval.one_sub_nonneg x) n
      have hfac : 0 ≤ (n : ℝ) - 1 + 2 * (n : ℝ) ^ 2 * (x : ℝ) := by
        have : 0 ≤ 2 * (n : ℝ) ^ 2 * (x : ℝ) := by positivity
        linarith
      nlinarith [mul_nonneg h1x hfac]
    linarith [Finset.sum_le_sum hpt, hcalc]

/-- Conditional Shannon entropy $H(Y \mid X = x)$ of the `n`-trial binomial distribution. -/
noncomputable def binomialEntropy (n : ℕ) (x : unitInterval) : ℝ :=
  ∑ y ∈ Finset.Iic n, negMulLog ((binomialKernel n x).real {y})

theorem binomialEntropy_def (n : ℕ) (x : unitInterval) : binomialEntropy n x =
    ∑ y ∈ Finset.Iic n, negMulLog ((binomialKernel n x).real {y}) := by rfl

private lemma sum_binomialKernel_mean (n : ℕ) (x : unitInterval) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * (y : ℝ) = (n : ℝ) * (x : ℝ) := by
  have h := integral_descPochhammer_binomialKernel n 1 x
  rw [binomialKernel_apply, integral_binomial] at h
  simp_rw [binomialKernel_real_singleton]
  simpa [smul_eq_mul] using h

private lemma sum_binomialKernel_var (n : ℕ) (x : unitInterval) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * ((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 =
      (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) := by
  have h0 : ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} = 1 := by
    simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x)
  have h1 := sum_binomialKernel_mean n x
  have h2 := integral_descPochhammer_binomialKernel n 2 x
  rw [binomialKernel_apply, integral_binomial, ← descPochhammer_eval_eq_descFactorial ℝ n 2] at h2
  have hd2 (r : ℝ) : (descPochhammer ℝ 2).eval r = r * (r - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
      Polynomial.eval_X]; ring
  simp_rw [hd2, smul_eq_mul, ← binomialKernel_real_singleton] at h2
  calc ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * ((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2
      = (∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * ((y : ℝ) * ((y : ℝ) - 1))) +
          (1 - 2 * (n : ℝ) * (x : ℝ)) * (∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} * y) +
          ((n : ℝ) * (x : ℝ)) ^ 2 * ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) := by rw [h2, h1, h0]; ring

/-- **Gaussian Conditional Entropy Upper Bound** (Appendix D, Eq. (216)): for all `n : ℕ` and
`x ∈ [0, 1]`, $H(Y \mid X = x) \le \frac{1}{2} \log(2 \pi e (n x (1 - x) + 1 / 12))$. -/
theorem binomialEntropy_le (n : ℕ) (x : unitInterval) : binomialEntropy n x ≤
    (1 / 2 : ℝ) * log (2 * π * exp 1 * ((n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12)) := by
  set v : ℝ := (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12
  have hv : 0 < v := by
    have : 0 ≤ (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg x))
        (unitInterval.one_sub_nonneg x)
    dsimp [v]; linarith
  set μ : ℝ := (n : ℝ) * (x : ℝ) + 1 / 2; set c : ℝ := √(2 * π * v)
  have hc : 0 < c := sqrt_pos.mpr (by positivity)
  let g (t : ℝ) : ℝ := c⁻¹ * exp (-(t - μ) ^ 2 / (2 * v))
  have hg_pos (t : ℝ) : 0 < g t := mul_pos (inv_pos.mpr hc) (exp_pos _)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_int : Integrable g volume :=
    (((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * v)⁻¹)).comp_sub_right μ).const_mul
      c⁻¹).congr (Eventually.of_forall fun t ↦ by dsimp [g]; congr 2; ring)
  have hg_tot : ∫ t : ℝ, g t = 1 := by
    have hsub : g = fun t : ℝ ↦ c⁻¹ * exp (-(2 * v)⁻¹ * (t - μ) ^ 2) := by
      ext t; dsimp [g]; congr 2; ring
    rw [hsub, integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ ↦ exp (-(2 * v)⁻¹ * t ^ 2)) μ,
      integral_gaussian ((2 * v)⁻¹), show π / (2 * v)⁻¹ = 2 * π * v by field_simp [hv.ne'],
      inv_mul_cancel₀ hc.ne']
  let q (y : ℕ) : ℝ := ∫ t in (y : ℝ)..((y : ℝ) + 1), g t
  have hq_sum : ∑ y ∈ Finset.Iic n, q y ≤ 1 := by
    rw [← Nat.range_succ_eq_Iic, show ∑ y ∈ Finset.range (n + 1), q y =
        ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), g t by
      simpa [q, Nat.cast_add, Nat.cast_one] using intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ)) (f := g) (μ := volume) (n := n + 1)
        fun _ _ ↦ hg_int.intervalIntegrable,
      intervalIntegral.integral_of_le (by positivity), ← hg_tot]
    exact setIntegral_le_integral hg_int (Eventually.of_forall fun t ↦ (hg_pos t).le)
  have hq_log (y : ℕ) : -log c - (((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 + 1 / 12) / (2 * v) ≤
      log (q y) ∧ 0 < q y := by
    set m : ℝ := -log c - (((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 + 1 / 12) / (2 * v)
    have hquad : ∫ t in (y : ℝ)..((y : ℝ) + 1), (t - μ) ^ 2 =
        ((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 + 1 / 12 := by
      have hd : ∀ t ∈ uIcc (y : ℝ) ((y : ℝ) + 1),
          HasDerivAt (fun u ↦ (u - μ) ^ 3 / 3) ((t - μ) ^ 2) t := fun t _ ↦ by
        simpa using (((hasDerivAt_id' t).sub_const μ).pow 3).div_const 3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t ↦ (t - μ) ^ 2).intervalIntegrable _ _)]
      dsimp [μ]; ring
    let linF (t : ℝ) : ℝ := -log c - (t - μ) ^ 2 / (2 * v)
    have hm_int : ∫ t in (y : ℝ)..((y : ℝ) + 1), linF t = m := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t ↦ (t - μ) ^ 2 / (2 * v)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, hquad]; simp [m]
    let lowF (t : ℝ) : ℝ := exp m * (1 + (linF t - m))
    have hpt (t : ℝ) : lowF t ≤ g t := by
      have hmul := mul_le_mul_of_nonneg_left (add_one_le_exp (linF t - m)) (exp_pos m).le
      rw [← exp_add, show m + (linF t - m) = -log c + (-(t - μ) ^ 2 / (2 * v)) by
          dsimp [linF]; ring, exp_add, exp_neg, exp_log hc] at hmul
      simpa [g, lowF, add_comm] using hmul
    have hint_le : ∫ t in (y : ℝ)..((y : ℝ) + 1), lowF t ≤ q y :=
      intervalIntegral.integral_mono_on (by linarith)
        ((by unfold lowF linF; fun_prop : Continuous lowF).intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _) fun t _ ↦ hpt t
    have hint_lhs : ∫ t in (y : ℝ)..((y : ℝ) + 1), lowF t = exp m := by
      dsimp [lowF]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const
          ((by unfold linF; fun_prop : Continuous fun t ↦ linF t - m).intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by unfold linF; fun_prop : Continuous linF).intervalIntegrable _ _)
          intervalIntegrable_const, hm_int, intervalIntegral.integral_const,
        intervalIntegral.integral_const]; simp
    have hexp_le : exp m ≤ q y := hint_lhs ▸ hint_le
    have hqy_pos : 0 < q y := lt_of_lt_of_le (exp_pos m) hexp_le
    exact ⟨(le_log_iff_exp_le hqy_pos).mpr hexp_le, hqy_pos⟩
  let p (y : ℕ) : ℝ := (binomialKernel n x).real {y}
  have hp_sum : ∑ y ∈ Finset.Iic n, p y = 1 := by
    simpa only [p, binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x)
  have hgibbs (y : ℕ) : negMulLog (p y) + p y * log (q y) ≤ q y - p y := by
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ p y) with hp0 | hp_pos
    · dsimp [p] at hp0 ⊢; rw [← hp0, negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact (hq_log y).2.le
    · have hqy_pos := (hq_log y).2
      have hmul := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hqy_pos hp_pos))
        hp_pos.le
      rw [log_div hqy_pos.ne' hp_pos.ne', mul_sub, mul_sub, mul_one,
        mul_div_cancel₀ _ hp_pos.ne'] at hmul
      change -p y * log (p y) + p y * log (q y) ≤ q y - p y; linarith
  have hsum_gibbs : binomialEntropy n x + ∑ y ∈ Finset.Iic n, p y * log (q y) ≤ 0 := by
    rw [binomialEntropy_def, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun y _ ↦ hgibbs y).trans
      ((Finset.sum_sub_distrib _ _).trans_le (by linarith [hq_sum, hp_sum]))
  have hsum_lb : -(log c + 1 / 2) ≤ ∑ y ∈ Finset.Iic n, p y * log (q y) := by
    calc -(log c + 1 / 2)
        = (-log c) * (∑ y ∈ Finset.Iic n, p y) -
            ((∑ y ∈ Finset.Iic n, p y * ((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2) +
              (1 / 12 : ℝ) * ∑ y ∈ Finset.Iic n, p y) / (2 * v) := by
          rw [hp_sum, sum_binomialKernel_var]
          have : (n : ℝ) * (x : ℝ) * (1 - (x : ℝ)) + 1 / 12 * 1 = v := by dsimp [v]; ring
          rw [this]; field_simp [hv.ne']; ring
      _ = ∑ y ∈ Finset.Iic n, p y *
            (-log c - (((y : ℝ) - (n : ℝ) * (x : ℝ)) ^ 2 + 1 / 12) / (2 * v)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ y ∈ Finset.Iic n, p y * log (q y) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hq_log y).1 measureReal_nonneg
  have hfin : log c + 1 / 2 = (1 / 2 : ℝ) * log (2 * π * exp 1 * v) := by
    dsimp [c]; rw [log_sqrt (by positivity), log_mul (x := 2 * π * exp 1) (by positivity) hv.ne',
      log_mul (x := 2 * π) (by positivity) (exp_pos 1).ne', log_mul two_pos.ne' pi_pos.ne',
      log_mul (x := 2 * π) (by positivity) hv.ne', log_mul two_pos.ne' pi_pos.ne', log_exp]; ring
  linarith

/-- **Stirling Conditional Entropy Lower Bound** (Appendix D, Eq. (217)). -/
theorem binomialEntropy_ge {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    (1 - (1 - (x : ℝ)) ^ n - (x : ℝ) ^ n) * ((1 / 2 : ℝ) * log (2 * π * (n : ℝ))) +
      (1 / 2 : ℝ) * (1 - (1 - (x : ℝ)) ^ n) * log (x : ℝ) +
      (1 / 2 : ℝ) * (1 - (x : ℝ) ^ n) * log (1 - (x : ℝ)) - 1 ≤ binomialEntropy n x := by
  have hn_ne : n ≠ 0 := by omega
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx0
  · rw [← hx0, zero_pow hn_ne, log_zero, binomialEntropy_def]
    simp only [sub_zero, one_pow, sub_self, zero_mul, mul_zero, add_zero]
    refine le_trans (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      negMulLog_nonneg measureReal_nonneg measureReal_le_one)
  · rcases eq_or_lt_of_le (unitInterval.le_one x) with hx1 | hx1
    · rw [hx1, sub_self, zero_pow hn_ne, one_pow, log_one, log_zero, binomialEntropy_def]
      refine le_trans (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        negMulLog_nonneg measureReal_nonneg measureReal_le_one)
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hx1' : 0 < 1 - (x : ℝ) := sub_pos.mpr hx1
      let p (y : ℕ) : ℝ := (binomialKernel n x).real {y}
      let h2 (t : ℝ) : ℝ := negMulLog t + negMulLog (1 - t)
      have hp_sum : ∑ y ∈ Finset.Iic n, p y = 1 := by
        simpa only [p, binomialOutput_dirac] using
          sum_Iic_binomialOutput_real_singleton n (.dirac x)
      have hjensen : ∑ y ∈ Finset.Iic n, p y * h2 ((y : ℝ) / n) ≤ h2 (x : ℝ) := by
        have hmean1 : ∑ y ∈ Finset.Iic n, p y • ((y : ℝ) / n) = (x : ℝ) := by
          simp only [smul_eq_mul]; simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div, sum_binomialKernel_mean, mul_div_cancel_left₀ _ hn0.ne']
        have hmean2 : ∑ y ∈ Finset.Iic n, p y • (1 - (y : ℝ) / n) = 1 - (x : ℝ) := by
          have hs := hmean1
          simp only [smul_eq_mul] at hs ⊢
          calc ∑ y ∈ Finset.Iic n, p y * (1 - (y : ℝ) / n)
              = (∑ y ∈ Finset.Iic n, p y) - ∑ y ∈ Finset.Iic n, p y * ((y : ℝ) / n) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 1 - (x : ℝ) := by rw [hp_sum, hs]
        have hj1 := concaveOn_negMulLog.le_map_sum (t := Finset.Iic n) (w := p)
          (p := fun y ↦ (y : ℝ) / n) (fun y _ ↦ (measureReal_nonneg : 0 ≤ p y)) hp_sum
          (fun y _ ↦ show 0 ≤ (y : ℝ) / n by positivity)
        have hj2 := concaveOn_negMulLog.le_map_sum (t := Finset.Iic n) (w := p)
          (p := fun y ↦ 1 - (y : ℝ) / n) (fun y _ ↦ (measureReal_nonneg : 0 ≤ p y)) hp_sum
          (fun y hy ↦ sub_nonneg.mpr ((div_le_one hn0).mpr (mod_cast Finset.mem_Iic.mp hy)))
        rw [hmean1] at hj1; rw [hmean2] at hj2
        simp only [smul_eq_mul] at hj1 hj2
        dsimp only [h2]
        calc ∑ y ∈ Finset.Iic n, p y * (negMulLog ((y : ℝ) / n) + negMulLog (1 - (y : ℝ) / n))
            = (∑ y ∈ Finset.Iic n, p y * negMulLog ((y : ℝ) / n)) +
                ∑ y ∈ Finset.Iic n, p y * negMulLog (1 - (y : ℝ) / n) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ negMulLog (x : ℝ) + negMulLog (1 - (x : ℝ)) := add_le_add hj1 hj2
      have hent_decomp : -binomialEntropy n x =
          (∑ y ∈ Finset.Icc 1 (n - 1), p y * log (n.choose y : ℝ)) - (n : ℝ) * h2 (x : ℝ) := by
        rw [binomialEntropy_def, ← Finset.sum_neg_distrib]
        have hterm (y : ℕ) (hy : y ∈ Finset.Iic n) : -negMulLog (p y) =
            p y * log (n.choose y : ℝ) + p y * (y : ℝ) * log (x : ℝ) +
              p y * (((n : ℝ) - y) * log (1 - (x : ℝ))) := by
          have hy' := Finset.mem_Iic.mp hy
          have hch_pos : (0 : ℝ) < n.choose y := Nat.cast_pos.mpr (Nat.choose_pos hy')
          have hp_eq : p y = (n.choose y : ℝ) * (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) :=
            binomialKernel_real_singleton n y x
          rw [negMulLog, show -(-p y * log (p y)) = p y * log (p y) by ring, hp_eq,
            log_mul (mul_pos hch_pos (pow_pos hx0 y)).ne' (pow_pos hx1' _).ne',
            log_mul hch_pos.ne' (pow_pos hx0 y).ne', log_pow, log_pow, ← hp_eq, Nat.cast_sub hy']
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hch_sub : ∑ y ∈ Finset.Iic n, p y * log (n.choose y : ℝ) =
            ∑ y ∈ Finset.Icc 1 (n - 1), p y * log (n.choose y : ℝ) := by
          refine (Finset.sum_subset (fun y hy ↦ Finset.mem_Iic.mpr
            (by have := (Finset.mem_Icc.mp hy).2; omega)) fun y hy hny ↦ ?_).symm
          have := Finset.mem_Iic.mp hy; simp only [Finset.mem_Icc, not_and_or, not_le] at hny
          rcases hny with hy0 | hyn
          · rw [show y = 0 by omega]; simp
          · rw [show y = n by omega]; simp
        have hs1 : ∑ y ∈ Finset.Iic n, p y * (y : ℝ) * log (x : ℝ) =
            (n : ℝ) * (x : ℝ) * log (x : ℝ) := by rw [← Finset.sum_mul, sum_binomialKernel_mean]
        have hs2 : ∑ y ∈ Finset.Iic n, p y * (((n : ℝ) - y) * log (1 - (x : ℝ))) =
            (n : ℝ) * (1 - (x : ℝ)) * log (1 - (x : ℝ)) := by
          rw [show (fun y ↦ p y * (((n : ℝ) - y) * log (1 - (x : ℝ)))) =
            fun y ↦ (p y * (n : ℝ) - p y * (y : ℝ)) * log (1 - (x : ℝ)) by ext; ring,
            ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum,
            sum_binomialKernel_mean]; ring
        rw [hch_sub, hs1, hs2]; dsimp [h2, negMulLog]; ring
      have hrobbins (y : ℕ) (hy : y ∈ Finset.Icc 1 (n - 1)) :
          log (n.choose y : ℝ) ≤ -(1 / 2 : ℝ) * log (2 * π * (n : ℝ)) -
            (1 / 2 : ℝ) * log ((y : ℝ) / n) - (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) / n) +
            (n : ℝ) * h2 ((y : ℝ) / n) := by
        have hyb := Finset.mem_Icc.mp hy; have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hyb.1
        have hny_pos : (0 : ℝ) < ((n - y : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1sub : 1 - (y : ℝ) / n = ((n - y : ℕ) : ℝ) / n := by
          rw [Nat.cast_sub (by omega : y ≤ n)]; field_simp [hn0.ne']
        have hch_pos : (0 : ℝ) < n.choose y := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have henv := (log_le_log_iff (by rw [h1sub]; positivity)
          (sqrt_pos.mpr (by positivity))).mpr (binomialEnvelope_le hyb.1 (by omega))
        rw [h1sub, log_mul (mul_pos hch_pos (pow_pos (div_pos hy_pos hn0) y)).ne'
            (pow_pos (div_pos hny_pos hn0) _).ne',
          log_mul hch_pos.ne' (pow_pos (div_pos hy_pos hn0) y).ne', log_pow, log_pow,
          log_sqrt (by positivity), log_div hn0.ne' (by positivity),
          log_mul (mul_pos (mul_pos two_pos pi_pos) hy_pos).ne' hny_pos.ne',
          log_mul (mul_pos two_pos pi_pos).ne' hy_pos.ne', log_mul two_pos.ne' pi_pos.ne'] at henv
        dsimp [h2, negMulLog]; rw [h1sub]
        have hrhs : -(1 / 2 : ℝ) * log (2 * π * (n : ℝ)) - (1 / 2 : ℝ) * log ((y : ℝ) / n) -
            (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) / n) +
            (n : ℝ) * (-((y : ℝ) / n) * log ((y : ℝ) / n) +
              -(((n - y : ℕ) : ℝ) / n) * log (((n - y : ℕ) : ℝ) / n)) =
            (log (n : ℝ) - (log 2 + log π + log (y : ℝ) + log ((n - y : ℕ) : ℝ))) / 2 -
              (y : ℝ) * log ((y : ℝ) / n) - ((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / n) := by
          rw [log_mul (mul_pos two_pos pi_pos).ne' hn0.ne', log_mul two_pos.ne' pi_pos.ne',
            log_div hy_pos.ne' hn0.ne', log_div hny_pos.ne' hn0.ne']
          field_simp [hn0.ne']; ring
        linarith
      have hp_int : ∑ y ∈ Finset.Icc 1 (n - 1), p y = 1 - (1 - (x : ℝ)) ^ n - (x : ℝ) ^ n := by
        rcases eq_or_lt_of_le hn with rfl | hn2; · simp
        have htot := hp_sum
        rw [show Finset.Iic n = insert 0 (insert n (Finset.Icc 1 (n - 1))) by ext; simp; omega,
          Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at htot
        have hp0 : p 0 = (1 - (x : ℝ)) ^ n := by
          dsimp [p]; rw [binomialKernel_real_singleton]; simp
        have hpn : p n = (x : ℝ) ^ n := by dsimp [p]; rw [binomialKernel_real_singleton]; simp
        linarith
      have hlog1 : ∑ y ∈ Finset.Icc 1 (n - 1), p y * log ((y : ℝ) / n) =
          ∑ y ∈ Finset.Icc 1 n, p y * log ((y : ℝ) / n) :=
        Finset.sum_subset (fun y hy ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
          by have := (Finset.mem_Icc.mp hy).2; omega⟩) fun y hy hny ↦ by
          have := Finset.mem_Icc.mp hy; simp only [Finset.mem_Icc, not_and, not_le] at hny
          rw [show y = n by omega, div_self hn0.ne', log_one, mul_zero]
      have hlog2 : ∑ y ∈ Finset.Icc 1 (n - 1), p y * log (((n - y : ℕ) : ℝ) / n) =
          ∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm x)).real {k} *
            log ((k : ℝ) / n) := by
        rw [Finset.sum_nbij' (s := Finset.Icc 1 (n - 1)) (t := Finset.Icc 1 (n - 1))
          (f := fun y ↦ p y * log (((n - y : ℕ) : ℝ) / n))
          (g := fun k ↦ (binomialKernel n (unitInterval.symm x)).real {k} * log ((k : ℝ) / n))
          (fun y ↦ n - y) (fun k ↦ n - k)
          (fun y hy ↦ by
            have := Finset.mem_Icc.mp hy; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun k hk ↦ by
            have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun y hy ↦ Nat.sub_sub_self (by have := (Finset.mem_Icc.mp hy).2; omega))
          (fun k hk ↦ Nat.sub_sub_self (by have := (Finset.mem_Icc.mp hk).2; omega))
          (fun y hy ↦ by
            dsimp [p]; rw [binomialKernel_real_singleton_symm x
              (by have := (Finset.mem_Icc.mp hy).2; omega)])]
        exact Finset.sum_subset (fun k hk ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩) fun k hk hnk ↦ by
          have hk' := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc, not_and, not_le] at hnk
          rw [show k = n by omega, div_self hn0.ne', log_one, mul_zero]
      have hh2_sub : ∑ y ∈ Finset.Icc 1 (n - 1), p y * ((n : ℝ) * h2 ((y : ℝ) / n)) ≤
          (n : ℝ) * h2 (x : ℝ) := by
        rw [show (∑ y ∈ Finset.Icc 1 (n - 1), p y * ((n : ℝ) * h2 ((y : ℝ) / n))) =
          (n : ℝ) * ∑ y ∈ Finset.Icc 1 (n - 1), p y * h2 ((y : ℝ) / n) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy ↦ Finset.mem_Iic.mpr (by have := (Finset.mem_Icc.mp hy).2; omega))
          fun y hy _ ↦ ?_).trans hjensen) hn0.le
        have ht : (y : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (mod_cast Finset.mem_Iic.mp hy)
        exact mul_nonneg measureReal_nonneg (add_nonneg (negMulLog_nonneg (by positivity) ht)
          (negMulLog_nonneg (sub_nonneg.mpr ht)
            (by linarith [show (0 : ℝ) ≤ (y : ℝ) / n by positivity])))
      have hexp1 := expect_log_div_binomialKernel_ge hn x
      have hexp2 := expect_log_div_binomialKernel_ge hn (unitInterval.symm x)
      rw [unitInterval.coe_symm_eq, sub_sub_cancel] at hexp2
      have hsum_rob := Finset.sum_le_sum fun y hy ↦
        mul_le_mul_of_nonneg_left (hrobbins y hy) (measureReal_nonneg : 0 ≤ p y)
      have hrhs_expand : ∑ y ∈ Finset.Icc 1 (n - 1), p y *
          (-(1 / 2 : ℝ) * log (2 * π * (n : ℝ)) - (1 / 2 : ℝ) * log ((y : ℝ) / n) -
            (1 / 2 : ℝ) * log (((n - y : ℕ) : ℝ) / n) + (n : ℝ) * h2 ((y : ℝ) / n)) =
          -(1 / 2 : ℝ) * log (2 * π * (n : ℝ)) * (∑ y ∈ Finset.Icc 1 (n - 1), p y) -
          (1 / 2 : ℝ) * (∑ y ∈ Finset.Icc 1 (n - 1), p y * log ((y : ℝ) / n)) -
          (1 / 2 : ℝ) * (∑ y ∈ Finset.Icc 1 (n - 1), p y * log (((n - y : ℕ) : ℝ) / n)) +
          ∑ y ∈ Finset.Icc 1 (n - 1), p y * ((n : ℝ) * h2 ((y : ℝ) / n)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrhs_expand, hp_int, hlog1, hlog2] at hsum_rob; linarith


end Papers.arxiv_2607_02683
