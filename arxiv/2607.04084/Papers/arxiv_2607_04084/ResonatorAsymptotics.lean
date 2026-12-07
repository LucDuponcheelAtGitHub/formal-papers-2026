module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao, "Extreme values of derivatives of
Dirichlet L-functions", arXiv:2607.04084v1 (2026-07-07), https://arxiv.org/abs/2607.04084. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_04084.Preliminaries

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Resonator Tail Estimates and Lower Bounds for `F(σ)`

This module formalizes the analytic resonator asymptotics from Section 3 of Xinghua Cui, Zhifeng
Peng, Yutong Song, and Shengbo Zhao, *Extreme values of derivatives of Dirichlet $L$-functions*
(`arXiv:2607.04084v1`, 2026-07-07):

- **Logarithmic upper bound and $q^{-\sigma/2} F(\sigma/4) \to 0$**: for $Y \ge 0$ and
  $0 < \tau < 1$, $\log F(\tau) \le (1 - \tau)^{-1} Y^{1 - \tau}$
  (`Papers.arxiv_2607_04084.log_resonatorZeta_le_of_rpow`), yielding
  $q^{-\sigma/2} F(\sigma/4) \to 0$ along $Y = \eta \log q \log\log q$ for $\eta > 0$ and
  $1/2 < \sigma < 1$ (`tendsto_rpow_neg_half_mul_resonatorZeta_quarter_zero`).
- **Tail estimate of $Q_\ell(q)$**: bounding the tail $k > q$ of
  $\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma}$ against $q^{-\sigma/2} F(\sigma/4)$
  (`Papers.arxiv_2607_04084.resonatorFullSum_sub_trunc_le`), showing that the tail tends to $0$
  (`Papers.arxiv_2607_04084.tendsto_resonatorFullSum_sub_trunc_zero`) and hence
  $\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma} - 1 \le Q_\ell(q)$ for sufficiently large $q$
  (`Papers.arxiv_2607_04084.eventually_resonatorFullSum_sub_one_le_trunc`).
- **Even-index lower bound**: retaining even indices $k = 2m$ when $Y \ge 2$ gives
  $\frac{(\log 2)^\ell}{2^{\sigma+1}} F(\sigma) \le \sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma}$
  (`Papers.arxiv_2607_04084.mul_resonatorZeta_le_resonatorFullSum`).
- **Exponential lower bound on $F(\sigma)$**: combining the Euler product bound
  $\frac{1}{2} \sum_{p \le Y} p^{-\sigma} \le \log F(\sigma)$
  (`half_sum_primesLE_rpow_neg_le_log_resonatorZeta`) and the pointwise prime
  bound $\frac{1}{2} \pi(Y) Y^{-\sigma} \le \log F(\sigma)$
  (`Papers.arxiv_2607_04084.half_primeCounting_mul_rpow_neg_le_log_resonatorZeta`) with the rational
  Prime Number Theorem yields $\exp(c_1 (\log q)^{1-\sigma} / (\log\log q)^\sigma) \le F(\sigma)$
  eventually for some $c_1 > 0$ (`Papers.arxiv_2607_04084.eventually_log_resonatorZeta_ge`,
  `Papers.arxiv_2607_04084.eventually_resonatorZeta_ge_exp`), together with divergence of the scale
  $(\log q)^{1-\sigma} / (\log\log q)^\sigma \to \infty$
  (`Papers.arxiv_2607_04084.tendsto_log_pow_div_log_log_pow_atTop`).

## Main declarations

- `Papers.arxiv_2607_04084.log_resonatorZeta_le_of_rpow`
- `Papers.arxiv_2607_04084.tendsto_rpow_neg_half_mul_resonatorZeta_quarter_zero`
- `Papers.arxiv_2607_04084.resonatorFullSum_sub_trunc_le`
- `Papers.arxiv_2607_04084.tendsto_resonatorFullSum_sub_trunc_zero`
- `Papers.arxiv_2607_04084.eventually_resonatorFullSum_sub_one_le_trunc`
- `Papers.arxiv_2607_04084.mul_resonatorZeta_le_resonatorFullSum`
- `Papers.arxiv_2607_04084.half_sum_primesLE_rpow_neg_le_log_resonatorZeta`
- `Papers.arxiv_2607_04084.half_primeCounting_mul_rpow_neg_le_log_resonatorZeta`
- `Papers.arxiv_2607_04084.eventually_log_resonatorZeta_ge`
- `Papers.arxiv_2607_04084.eventually_resonatorZeta_ge_exp`
- `Papers.arxiv_2607_04084.tendsto_log_pow_div_log_log_pow_atTop`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec-prove}`),
lines 371--427:
- Tail estimate `\eqref{Qeq}`: `Papers.arxiv_2607_04084.log_resonatorZeta_le_of_rpow`,
  `Papers.arxiv_2607_04084.tendsto_rpow_neg_half_mul_resonatorZeta_quarter_zero`,
  `Papers.arxiv_2607_04084.resonatorFullSum_sub_trunc_le`,
  `Papers.arxiv_2607_04084.tendsto_resonatorFullSum_sub_trunc_zero`,
  `Papers.arxiv_2607_04084.eventually_resonatorFullSum_sub_one_le_trunc`.
- Even-index lower bound `\eqref{Qlower}`:
  `Papers.arxiv_2607_04084.mul_resonatorZeta_le_resonatorFullSum`.
- Lower bound `\eqref{Feq}` on $\log F(\sigma)$ and $F(\sigma)$:
  `Papers.arxiv_2607_04084.half_sum_primesLE_rpow_neg_le_log_resonatorZeta`,
  `Papers.arxiv_2607_04084.half_primeCounting_mul_rpow_neg_le_log_resonatorZeta`,
  `Papers.arxiv_2607_04084.eventually_log_resonatorZeta_ge`,
  `Papers.arxiv_2607_04084.eventually_resonatorZeta_ge_exp`,
  `Papers.arxiv_2607_04084.tendsto_log_pow_div_log_log_pow_atTop`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2607_04084

/-! ### Logarithmic Upper Bound and Tail Estimate for $Q_\ell(q)$ -/

private lemma step_mul_rpow_neg_le_sub_of_rpow {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - τ) * (n : ℝ) ^ (-τ) ≤ (n : ℝ) ^ (1 - τ) - ((n - 1 : ℕ) : ℝ) ^ (1 - τ) := by
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ₁
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.sub_self, Nat.cast_zero, Real.zero_rpow h1mτ.ne', Nat.cast_one,
      Real.one_rpow, Real.one_rpow, mul_one, sub_zero]
    linarith
  · have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 < n)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - τ)) (Set.Icc ((n - 1 : ℕ) : ℝ) n) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t (1 - τ)
        (Or.inl (hn1_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) n,
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - τ)) ((1 - τ) * t ^ (-τ)) t := by
      intro t ht
      have ht_pos : 0 < t := hn1_pos.trans ht.1
      simpa [sub_sub_cancel_left] using
        Real.hasDerivAt_rpow_const (p := 1 - τ) (Or.inl ht_pos.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - τ))
      (fun t ↦ (1 - τ) * t ^ (-τ)) hlt hcont hderiv
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    rw [hdiff, div_one] at hslope
    rw [← hslope]
    have hc_pos : 0 < c := hn1_pos.trans hc.1
    have hpow_le : (n : ℝ) ^ (-τ) ≤ c ^ (-τ) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    exact mul_le_mul_of_nonneg_left hpow_le h1mτ.le

private lemma sum_Icc_rpow_neg_le {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-τ) ≤ (1 - τ)⁻¹ * (N : ℝ) ^ (1 - τ) := by
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ₁
  have hstep_sum :
      (1 - τ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-τ) ≤
        ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 - τ) - ((n - 1 : ℕ) : ℝ) ^ (1 - τ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦
      step_mul_rpow_neg_le_sub_of_rpow hτ₀ hτ₁ (Finset.mem_Icc.mp hn).1
  have htelesc :
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 - τ) - ((n - 1 : ℕ) : ℝ) ^ (1 - τ)) =
        (N : ℝ) ^ (1 - τ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.zero_add 1,
      ← Finset.sum_Ico_add (fun n : ℕ ↦ (n : ℝ) ^ (1 - τ) - ((n - 1 : ℕ) : ℝ) ^ (1 - τ))
        0 N 1]
    have hcongr :
        ∑ k ∈ Finset.Ico 0 N,
            (((1 + k : ℕ) : ℝ) ^ (1 - τ) - ((1 + k - 1 : ℕ) : ℝ) ^ (1 - τ)) =
          ∑ k ∈ Finset.Ico 0 N, (((k + 1 : ℕ) : ℝ) ^ (1 - τ) - (k : ℝ) ^ (1 - τ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel_left, add_comm 1 k]
    rw [hcongr, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - τ)) (Nat.zero_le N),
      Nat.cast_zero, Real.zero_rpow h1mτ.ne', sub_zero]
  rw [htelesc] at hstep_sum
  calc
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-τ)
      = (1 - τ)⁻¹ * ((1 - τ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-τ)) := by
          field_simp [h1mτ.ne']
    _ ≤ (1 - τ)⁻¹ * (N : ℝ) ^ (1 - τ) :=
        mul_le_mul_of_nonneg_left hstep_sum (inv_nonneg.mpr h1mτ.le)

/-- Logarithmic upper bound on the auxiliary resonator series $F(\tau)$: for $Y \ge 0$ and
$0 < \tau < 1$, $\log F(\tau) \le (1 - \tau)^{-1} Y^{1 - \tau}$. -/
theorem log_resonatorZeta_le_of_rpow {Y τ : ℝ} (hY : 0 ≤ Y) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    Real.log (resonatorZeta Y τ) ≤ (1 - τ)⁻¹ * Y ^ (1 - τ) := by
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ₁
  rw [resonatorZeta_eq_prod hY hτ₀.le]
  have hterm_pos : ∀ p ∈ Nat.primesLE ⌊Y⌋₊, 0 < (1 - 1 / (2 * (p : ℝ) ^ τ))⁻¹ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ τ :=
      Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le) hτ₀.le
    refine inv_pos.mpr ?_
    have hle : 1 / (2 * (p : ℝ) ^ τ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  rw [Real.log_prod fun p hp ↦ (hterm_pos p hp).ne']
  have hlog_le :
      ∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log ((1 - 1 / (2 * (p : ℝ) ^ τ))⁻¹) ≤
        ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-τ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ τ :=
      Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le) hτ₀.le
    set x : ℝ := 1 / (2 * (p : ℝ) ^ τ)
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h1mx_pos : 0 < 1 - x := by linarith
    have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1mx_pos]
      nlinarith
    have hx2 : 2 * x = (p : ℝ) ^ (-τ) := by
      rw [Real.rpow_neg hp_pos.le]
      dsimp only [x]
      field_simp
    calc
      Real.log ((1 - x)⁻¹) ≤ Real.log (1 + 2 * x) :=
          Real.log_le_log (inv_pos.mpr h1mx_pos) hinv_le
      _ ≤ (1 + 2 * x) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ = 2 * x := by ring
      _ = (p : ℝ) ^ (-τ) := hx2
  have hsub : Nat.primesLE ⌊Y⌋₊ ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.one_le, hp.1⟩
  have hsum_Icc :
      ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-τ) ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n : ℝ) ^ (-τ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg n) (-τ)
  have hfloor_pow : (⌊Y⌋₊ : ℝ) ^ (1 - τ) ≤ Y ^ (1 - τ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hY) h1mτ.le
  calc
    ∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log ((1 - 1 / (2 * (p : ℝ) ^ τ))⁻¹)
      ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-τ) := hlog_le
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n : ℝ) ^ (-τ) := hsum_Icc
    _ ≤ (1 - τ)⁻¹ * (⌊Y⌋₊ : ℝ) ^ (1 - τ) := sum_Icc_rpow_neg_le hτ₀ hτ₁ ⌊Y⌋₊
    _ ≤ (1 - τ)⁻¹ * Y ^ (1 - τ) :=
        mul_le_mul_of_nonneg_left hfloor_pow (inv_nonneg.mpr h1mτ.le)

private lemma eventually_one_lt_log_log :
    ∀ᶠ q : ℕ in Filter.atTop, 1 < Real.log (Real.log q) := by
  have hlog : Filter.Tendsto (fun q : ℕ ↦ Real.log q) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp hlog).eventually_gt_atTop 1

/-- Decay of the auxiliary bound $q^{-\sigma/2} F(\sigma/4) \to 0$ along the long-resonator
cutoff $Y = \eta \log q \log\log q$ for $\eta > 0$ and $1/2 < \sigma < 1$. -/
theorem tendsto_rpow_neg_half_mul_resonatorZeta_quarter_zero {η σ : ℝ} (hη : 0 < η)
    (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) :
    Filter.Tendsto
      (fun q : ℕ ↦ (q : ℝ) ^ (-σ / 2) * resonatorZeta (resonatorCutoff η q) (σ / 4))
      Filter.atTop (nhds 0) := by
  let α : ℝ := 1 - σ / 4
  let p : ℝ := (σ / 4) / α
  let c : ℝ := α * (σ / 4) / η ^ α
  have hτ₀ : 0 < σ / 4 := by linarith
  have hτ₁ : σ / 4 < 1 := by linarith
  have hα : 0 < α := sub_pos.mpr hτ₁
  have hp : 0 < p := div_pos hτ₀ hα
  have hc : 0 < c := div_pos (mul_pos hα hτ₀) (Real.rpow_pos_of_pos hη α)
  have hlog_nat : Filter.Tendsto (fun q : ℕ ↦ Real.log q) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlittle :
      Filter.Tendsto (fun q : ℕ ↦ Real.log (Real.log q) / (Real.log q) ^ p)
        Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp hlog_nat
  have hev_log_ratio :
      ∀ᶠ q : ℕ in Filter.atTop, Real.log (Real.log q) / (Real.log q) ^ p ≤ c ^ α⁻¹ :=
    hlittle.eventually_le_const (Real.rpow_pos_of_pos hc α⁻¹)
  have hev_bound :
      ∀ᶠ q : ℕ in Filter.atTop,
        resonatorZeta (resonatorCutoff η q) (σ / 4) ≤ (q : ℝ) ^ (σ / 4) := by
    filter_upwards [Filter.eventually_ge_atTop 16, eventually_one_lt_log_log, hev_log_ratio] with
      q hq16 hloglog hratio
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hY_pos : 0 < resonatorCutoff η q := resonatorCutoff_pos hη hq16
    have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hloglog_pos : 0 < Real.log (Real.log q) := zero_lt_one.trans hloglog
    have hrpow_div_le :
        (Real.log (Real.log q) / (Real.log q) ^ p) ^ α ≤ c := by
      have hdiv_nn : 0 ≤ Real.log (Real.log q) / (Real.log q) ^ p :=
        div_nonneg hloglog_pos.le (Real.rpow_nonneg hlogq_pos.le p)
      have h1 := Real.rpow_le_rpow hdiv_nn hratio hα.le
      have h2 : (c ^ α⁻¹) ^ α = c := by
        rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      exact h1.trans_eq h2
    have hpow_pα : ((Real.log q) ^ p) ^ α = (Real.log q) ^ (σ / 4) := by
      rw [← Real.rpow_mul hlogq_pos.le]
      congr 1
      dsimp only [p]
      field_simp [hα.ne']
    have hpow_add : (Real.log q) ^ α * (Real.log q) ^ (σ / 4) = Real.log q := by
      rw [← Real.rpow_add hlogq_pos]
      have hexp : α + σ / 4 = 1 := by dsimp only [α]; ring
      rw [hexp, Real.rpow_one]
    have hcutoff_le : α⁻¹ * (resonatorCutoff η q) ^ α ≤ (σ / 4) * Real.log q := by
      have hdiv_eq :
          (Real.log (Real.log q) / (Real.log q) ^ p) ^ α =
            (Real.log (Real.log q)) ^ α / (Real.log q) ^ (σ / 4) := by
        rw [Real.div_rpow hloglog_pos.le (Real.rpow_nonneg hlogq_pos.le p), hpow_pα]
      rw [hdiv_eq, div_le_iff₀ (Real.rpow_pos_of_pos hlogq_pos (σ / 4))] at hrpow_div_le
      have hmul :
          (resonatorCutoff η q) ^ α =
            η ^ α * (Real.log q) ^ α * (Real.log (Real.log q)) ^ α := by
        rw [resonatorCutoff_def,
          Real.mul_rpow (mul_pos hη hlogq_pos).le hloglog_pos.le,
          Real.mul_rpow hη.le hlogq_pos.le]
      have hbound_pow : (resonatorCutoff η q) ^ α ≤ α * (σ / 4) * Real.log q := by
        calc
          (resonatorCutoff η q) ^ α
            = η ^ α * (Real.log q) ^ α * (Real.log (Real.log q)) ^ α := hmul
          _ ≤ η ^ α * (Real.log q) ^ α * (c * (Real.log q) ^ (σ / 4)) := by
              exact mul_le_mul_of_nonneg_left hrpow_div_le
                (mul_nonneg (Real.rpow_nonneg hη.le α) (Real.rpow_nonneg hlogq_pos.le α))
          _ = (η ^ α * c) * ((Real.log q) ^ α * (Real.log q) ^ (σ / 4)) := by ring
          _ = α * (σ / 4) * Real.log q := by
              rw [hpow_add]
              dsimp only [c]
              field_simp [(Real.rpow_pos_of_pos hη α).ne']
      calc
        α⁻¹ * (resonatorCutoff η q) ^ α
          ≤ α⁻¹ * (α * (σ / 4) * Real.log q) :=
            mul_le_mul_of_nonneg_left hbound_pow (inv_nonneg.mpr hα.le)
        _ = (σ / 4) * Real.log q := by
            field_simp [hα.ne']
    have hlog_zeta :
        Real.log (resonatorZeta (resonatorCutoff η q) (σ / 4)) ≤ (σ / 4) * Real.log q :=
      (log_resonatorZeta_le_of_rpow hY_pos.le hτ₀ hτ₁).trans hcutoff_le
    have hzeta_pos : 0 < resonatorZeta (resonatorCutoff η q) (σ / 4) :=
      resonatorZeta_pos hY_pos.le hτ₀.le
    calc
      resonatorZeta (resonatorCutoff η q) (σ / 4)
        = Real.exp (Real.log (resonatorZeta (resonatorCutoff η q) (σ / 4))) :=
          (Real.exp_log hzeta_pos).symm
      _ ≤ Real.exp ((σ / 4) * Real.log q) := Real.exp_le_exp.mpr hlog_zeta
      _ = Real.exp (Real.log q * (σ / 4)) := by ring_nf
      _ = (q : ℝ) ^ (σ / 4) := (Real.rpow_def_of_pos hq_pos (σ / 4)).symm
  have htop : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-σ / 4)) Filter.atTop (nhds 0) := by
    have hlim :=
      (tendsto_rpow_neg_atTop hτ₀).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_div] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 16] with q hq16
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hY_pos : 0 < resonatorCutoff η q := resonatorCutoff_pos hη hq16
    exact mul_nonneg (Real.rpow_nonneg hq_pos.le (-σ / 2))
      (resonatorZeta_pos hY_pos.le hτ₀.le).le
  · filter_upwards [Filter.eventually_ge_atTop 16, hev_bound] with q hq16 hle
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    calc
      (q : ℝ) ^ (-σ / 2) * resonatorZeta (resonatorCutoff η q) (σ / 4)
        ≤ (q : ℝ) ^ (-σ / 2) * (q : ℝ) ^ (σ / 4) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hq_pos.le (-σ / 2))
      _ = (q : ℝ) ^ (-σ / 2 + σ / 4) := (Real.rpow_add hq_pos (-σ / 2) (σ / 4)).symm
      _ = (q : ℝ) ^ (-σ / 4) := by ring_nf

/-- Tail bound for the logarithmically weighted resonator series: for $q \ge 1$, $Y \in \mathbb{R}$,
$\sigma > 0$, and $\ell \in \mathbb{N}$,
$\sum_{k > q} (\log k)^\ell r(k)\,k^{-\sigma} \le
\bigl(\frac{\sigma}{4(\ell+1)}\bigr)^{-\ell} q^{-\sigma/2} F(\sigma/4)$. -/
theorem resonatorFullSum_sub_trunc_le {q : ℕ} (hq : 1 ≤ q) (Y : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (ℓ : ℕ) :
    (∑' k : ℕ, (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ) -
        (∑ k ∈ Finset.Icc 1 q, (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ) ≤
      ((σ / (4 * ((ℓ : ℝ) + 1))) ^ ℓ)⁻¹ * (q : ℝ) ^ (-σ / 2) * resonatorZeta Y (σ / 4) := by
  let δ : ℝ := σ / (4 * ((ℓ : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let f : ℕ → ℝ := fun k ↦ (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ
  let g : ℕ → ℝ :=
    fun k ↦ (δ ^ ℓ)⁻¹ * (q : ℝ) ^ (-σ / 2) * (resonatorCoeff Y k / (k : ℝ) ^ (σ / 4))
  have hf_sum : Summable f := summable_logPow_mul_resonatorCoeff_div_rpow Y hσ ℓ
  have hg_sum : Summable g := (summable_resonatorCoeff_div_rpow Y (by positivity)).mul_left _
  let s : Finset ℕ := Finset.Icc 1 q
  let S : Set ℕ := s
  have hsplit : (∑' k : ℕ, f k) - (∑ k ∈ s, f k) = ∑' k : (Sᶜ : Set ℕ), f k := by
    have hcomp := hf_sum.sum_add_tsum_compl (s := s)
    linarith
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le ℓ))
      (Real.rpow_nonneg (Nat.cast_nonneg q) (-σ / 2)))
      (div_nonneg (resonatorCoeff_nonneg Y k) (Real.rpow_nonneg (Nat.cast_nonneg k) (σ / 4)))
  have hle_pt : ∀ k : (Sᶜ : Set ℕ), f k ≤ g k := by
    rintro ⟨k, hk_not⟩
    dsimp only [f, g]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_gt : q < k := by
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        by_contra! hle
        exact hk_not (Finset.mem_Icc.mpr ⟨hk1, hle⟩)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hqk : (q : ℝ) ≤ k := by exact_mod_cast hk_gt.le
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk1
      have hlog_nonneg : 0 ≤ Real.log k := Real.log_nonneg hk1
      have hlog_le : Real.log k ≤ (k : ℝ) ^ δ / δ := by
        have h1 : δ * Real.log k = Real.log ((k : ℝ) ^ δ) := (Real.log_rpow hk_pos δ).symm
        have h2 : Real.log ((k : ℝ) ^ δ) ≤ (k : ℝ) ^ δ :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos δ)).trans (by linarith)
        exact (le_div_iff₀ hδ).mpr (by linarith)
      have hpow_le : (Real.log k) ^ ℓ ≤ (δ ^ ℓ)⁻¹ * (k : ℝ) ^ (σ / 4) := by
        have h1 : (Real.log k) ^ ℓ ≤ ((k : ℝ) ^ δ / δ) ^ ℓ :=
          pow_le_pow_left₀ hlog_nonneg hlog_le ℓ
        have h2 : ((k : ℝ) ^ δ / δ) ^ ℓ = (δ ^ ℓ)⁻¹ * (k : ℝ) ^ (δ * ℓ) := by
          rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ δ) ℓ, ← Real.rpow_mul hk_pos.le,
            div_eq_inv_mul]
        have hδℓ : δ * ℓ ≤ σ / 4 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have h3 : (k : ℝ) ^ (δ * ℓ) ≤ (k : ℝ) ^ (σ / 4) :=
          Real.rpow_le_rpow_of_exponent_le hk1 hδℓ
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (pow_nonneg hδ.le ℓ)))
      have hk_neg_le : (k : ℝ) ^ (-σ / 2) ≤ (q : ℝ) ^ (-σ / 2) :=
        Real.rpow_le_rpow_of_nonpos hq_pos hqk (by linarith)
      have hpow_split :
          (k : ℝ) ^ (σ / 4) / (k : ℝ) ^ σ = (k : ℝ) ^ (-σ / 2) * (k : ℝ) ^ (-σ / 4) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos,
          ← Real.rpow_add hk_pos]
        congr 1
        ring
      have hr_nn : 0 ≤ resonatorCoeff Y k := resonatorCoeff_nonneg Y k
      have hk_q4_nn : 0 ≤ (k : ℝ) ^ (-σ / 4) := Real.rpow_nonneg hk_pos.le (-σ / 4)
      calc
        (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ
          ≤ ((δ ^ ℓ)⁻¹ * (k : ℝ) ^ (σ / 4)) * resonatorCoeff Y k / (k : ℝ) ^ σ := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le hr_nn)
              (Real.rpow_nonneg hk_pos.le σ)
        _ = (δ ^ ℓ)⁻¹ * ((k : ℝ) ^ (σ / 4) / (k : ℝ) ^ σ) * resonatorCoeff Y k := by ring
        _ = (δ ^ ℓ)⁻¹ * ((k : ℝ) ^ (-σ / 2) * (k : ℝ) ^ (-σ / 4)) * resonatorCoeff Y k := by
            rw [hpow_split]
        _ ≤ (δ ^ ℓ)⁻¹ * ((q : ℝ) ^ (-σ / 2) * (k : ℝ) ^ (-σ / 4)) * resonatorCoeff Y k := by
            gcongr
        _ = (δ ^ ℓ)⁻¹ * (q : ℝ) ^ (-σ / 2) * (resonatorCoeff Y k / (k : ℝ) ^ (σ / 4)) := by
            rw [show (-σ / 4 : ℝ) = -(σ / 4) by ring, Real.rpow_neg hk_pos.le, div_eq_mul_inv]
            ring
  have hsum_sub :
      ∑' k : (Sᶜ : Set ℕ), f k ≤ ∑' k : (Sᶜ : Set ℕ), g k :=
    (hf_sum.subtype _).tsum_le_tsum hle_pt (hg_sum.subtype _)
  have hsum_le_all : ∑' k : (Sᶜ : Set ℕ), g k ≤ ∑' k : ℕ, g k :=
    tsum_comp_le_tsum_of_inj hg_sum hg_nonneg Subtype.coe_injective
  have hsum_g_eq :
      ∑' k : ℕ, g k = (δ ^ ℓ)⁻¹ * (q : ℝ) ^ (-σ / 2) * resonatorZeta Y (σ / 4) := by
    dsimp only [g]
    rw [tsum_mul_left, resonatorZeta_def, mul_assoc]
  rw [hsplit]
  exact (hsum_sub.trans hsum_le_all).trans_eq hsum_g_eq

/-- Asymptotic tail vanishing for $Q_\ell(q)$: for $\eta > 0$, $1/2 < \sigma < 1$, and
$\ell \in \mathbb{N}$,
$\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma} -
\sum_{k = 1}^{q} (\log k)^\ell r(k)\,k^{-\sigma} \to 0$ as $q \to \infty$. -/
theorem tendsto_resonatorFullSum_sub_trunc_zero {η σ : ℝ} (hη : 0 < η) (hσ₀ : 1 / 2 < σ)
    (hσ₁ : σ < 1) (ℓ : ℕ) :
    Filter.Tendsto
      (fun q : ℕ ↦
        (∑' k : ℕ, (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ) -
          ∑ k ∈ Finset.Icc 1 q,
            (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ)
      Filter.atTop (nhds 0) := by
  have hσ : 0 < σ := by linarith
  let C : ℝ := ((σ / (4 * ((ℓ : ℝ) + 1))) ^ ℓ)⁻¹
  have htop :
      Filter.Tendsto
        (fun q : ℕ ↦
          C * ((q : ℝ) ^ (-σ / 2) * resonatorZeta (resonatorCutoff η q) (σ / 4)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_half_mul_resonatorZeta_quarter_zero hη hσ₀ hσ₁).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    let f : ℕ → ℝ :=
      fun k ↦ (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ
    have hf_sum : Summable f :=
      summable_logPow_mul_resonatorCoeff_div_rpow (resonatorCutoff η q) hσ ℓ
    have hle : ∑ k ∈ Finset.Icc 1 q, f k ≤ ∑' k : ℕ, f k :=
      hf_sum.sum_le_tsum (Finset.Icc 1 q) fun k _ ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [f]
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
          exact div_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hk1) ℓ)
            (resonatorCoeff_nonneg _ k)) (Real.rpow_nonneg (zero_le_one.trans hk1) σ)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
    simpa only [C, mul_assoc] using resonatorFullSum_sub_trunc_le hq1 (resonatorCutoff η q) hσ ℓ

/-- Eventual lower bound for $Q_\ell(q)$: for $\eta > 0$, $1/2 < \sigma < 1$, and
$\ell \in \mathbb{N}$, eventually as $q \to \infty$,
$\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma} - 1 \le Q_\ell(q)$. -/
theorem eventually_resonatorFullSum_sub_one_le_trunc {η σ : ℝ} (hη : 0 < η) (hσ₀ : 1 / 2 < σ)
    (hσ₁ : σ < 1) (ℓ : ℕ) :
    ∀ᶠ q : ℕ in Filter.atTop,
      (∑' k : ℕ, (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ) - 1 ≤
        ∑ k ∈ Finset.Icc 1 q,
          (Real.log k) ^ ℓ * resonatorCoeff (resonatorCutoff η q) k / (k : ℝ) ^ σ := by
  have hev :=
    (tendsto_resonatorFullSum_sub_trunc_zero hη hσ₀ hσ₁ ℓ).eventually_le_const
      (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hev] with q hq
  linarith

/-! ### Even-Index Lower Bound and Exponential Lower Bound for $F(\sigma)$ -/

/-- Even-index lower bound on the logarithmically weighted resonator series: for $Y \ge 2$,
$\sigma > 0$, and $\ell \in \mathbb{N}$,
$\frac{(\log 2)^\ell}{2^{\sigma + 1}} F(\sigma) \le
\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma}$. -/
theorem mul_resonatorZeta_le_resonatorFullSum {Y σ : ℝ} (hY : 2 ≤ Y) (hσ : 0 < σ) (ℓ : ℕ) :
    (Real.log 2) ^ ℓ / (2 : ℝ) ^ (σ + 1) * resonatorZeta Y σ ≤
      ∑' k : ℕ, (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ := by
  rw [resonatorZeta_def, ← tsum_mul_left]
  let f : ℕ → ℝ :=
    fun m ↦ (Real.log 2) ^ ℓ / (2 : ℝ) ^ (σ + 1) * (resonatorCoeff Y m / (m : ℝ) ^ σ)
  let g : ℕ → ℝ := fun k ↦ (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ
  have hf_sum : Summable f := (summable_resonatorCoeff_div_rpow Y hσ.le).mul_left _
  have hg_sum : Summable g := summable_logPow_mul_resonatorCoeff_div_rpow Y hσ ℓ
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    dsimp only [g]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact div_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hk1) ℓ)
        (resonatorCoeff_nonneg Y k)) (Real.rpow_nonneg (zero_le_one.trans hk1) σ)
  have hle : ∀ m : ℕ, f m ≤ g (2 * m) := fun m ↦ by
    dsimp only [f, g]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have h2m_ge2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hlog_pow : (Real.log 2) ^ ℓ ≤ (Real.log ((2 * m : ℕ) : ℝ)) ^ ℓ :=
        pow_le_pow_left₀ hlog2_nn (Real.log_le_log two_pos h2m_ge2) ℓ
      have hr2 : resonatorCoeff Y 2 = 1 / 2 := resonatorCoeff_prime_of_le Nat.prime_two hY
      have hrm : resonatorCoeff Y (2 * m) = (1 / 2) * resonatorCoeff Y m := by
        rw [resonatorCoeff_mul, hr2]
      have hpow2 : (2 : ℝ) ^ (σ + 1) = (2 : ℝ) ^ σ * 2 := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
      have hpow2m : ((2 * m : ℕ) : ℝ) ^ σ = (2 : ℝ) ^ σ * (m : ℝ) ^ σ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le (Nat.cast_nonneg m)]
      have hm_pow_pos : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hm1) σ
      have h2_pow_pos : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos two_pos σ
      calc
        (Real.log 2) ^ ℓ / (2 : ℝ) ^ (σ + 1) * (resonatorCoeff Y m / (m : ℝ) ^ σ)
          = (Real.log 2) ^ ℓ * ((1 / 2) * resonatorCoeff Y m) / ((2 : ℝ) ^ σ * (m : ℝ) ^ σ) := by
            rw [hpow2]
            field_simp [h2_pow_pos.ne', hm_pow_pos.ne']
        _ = (Real.log 2) ^ ℓ * resonatorCoeff Y (2 * m) / ((2 * m : ℕ) : ℝ) ^ σ := by
            rw [hrm, hpow2m]
        _ ≤ (Real.log ((2 * m : ℕ) : ℝ)) ^ ℓ * resonatorCoeff Y (2 * m) /
              ((2 * m : ℕ) : ℝ) ^ σ := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlog_pow (resonatorCoeff_nonneg Y (2 * m)))
              (Real.rpow_nonneg (Nat.cast_nonneg _) σ)
  have h1 : ∑' m : ℕ, f m ≤ ∑' m : ℕ, g (2 * m) :=
    hf_sum.tsum_le_tsum hle (hg_sum.comp_injective hinj)
  have h2 : ∑' m : ℕ, g (2 * m) ≤ ∑' k : ℕ, g k :=
    tsum_comp_le_tsum_of_inj hg_sum hg_nonneg hinj
  exact h1.trans h2

/-- Pointwise prime-sum lower bound for $\log F(\sigma)$: for $Y \ge 0$ and $\sigma \ge 0$,
$\frac{1}{2} \sum_{p \le Y} p^{-\sigma} \le \log F(\sigma)$. -/
theorem half_sum_primesLE_rpow_neg_le_log_resonatorZeta {Y σ : ℝ} (hY : 0 ≤ Y) (hσ : 0 ≤ σ) :
    1 / 2 * (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-σ)) ≤ Real.log (resonatorZeta Y σ) := by
  rw [resonatorZeta_eq_prod hY hσ, Finset.mul_sum]
  have hterm_pos : ∀ p ∈ Nat.primesLE ⌊Y⌋₊, 0 < (1 - 1 / (2 * (p : ℝ) ^ σ))⁻¹ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ σ :=
      Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le) hσ
    refine inv_pos.mpr ?_
    have hle : 1 / (2 * (p : ℝ) ^ σ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  rw [Real.log_prod fun p hp ↦ (hterm_pos p hp).ne']
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ σ :=
    Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le) hσ
  set x : ℝ := 1 / (2 * (p : ℝ) ^ σ)
  have hx_le : x ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hlog_le : Real.log (1 - x) ≤ -x := by
    have h := Real.log_le_sub_one_of_pos h1mx_pos
    linarith
  have hx_eq : 1 / 2 * (p : ℝ) ^ (-σ) = x := by
    rw [Real.rpow_neg hp_pos.le]
    dsimp only [x]
    field_simp
  rw [hx_eq, Real.log_inv]
  linarith

/-- Prime-counting lower bound for $\log F(\sigma)$: for $Y \ge 2$ and $\sigma \ge 0$,
$\frac{1}{2} \pi(\lfloor Y \rfloor_+) Y^{-\sigma} \le \log F(\sigma)$. -/
theorem half_primeCounting_mul_rpow_neg_le_log_resonatorZeta {Y σ : ℝ} (hY : 2 ≤ Y)
    (hσ : 0 ≤ σ) :
    1 / 2 * (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ) ≤ Real.log (resonatorZeta Y σ) := by
  have hY0 : 0 ≤ Y := by linarith
  have hsum_le :
      (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ) ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-σ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hp_le_Y : (p : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hY0)
    exact Real.rpow_le_rpow_of_nonpos hp_pos hp_le_Y (by linarith)
  calc
    1 / 2 * (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ)
      = 1 / 2 * ((Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ)) := mul_assoc _ _ _
    _ ≤ 1 / 2 * ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ Real.log (resonatorZeta Y σ) := half_sum_primesLE_rpow_neg_le_log_resonatorZeta hY0 hσ

/-- Asymptotic lower bound for $\log F(\sigma)$ along $Y = \eta \log q \log\log q$: for
$\eta > 0$ and $1/2 < \sigma < 1$, there exists $c_1 > 0$ such that eventually as $q \to \infty$,
$c_1 (\log q)^{1-\sigma} / (\log\log q)^\sigma \le \log F(\sigma)$. -/
theorem eventually_log_resonatorZeta_ge {η σ : ℝ} (hη : 0 < η) (hσ₀ : 1 / 2 < σ)
    (hσ₁ : σ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ q : ℕ in Filter.atTop,
      c₁ * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ ≤
        Real.log (resonatorZeta (resonatorCutoff η q) σ) := by
  have hσ_pos : 0 < σ := by linarith
  refine ⟨η ^ (1 - σ) / 8, div_pos (Real.rpow_pos_of_pos hη (1 - σ)) (by norm_num), ?_⟩
  have hPNT :
      Filter.Tendsto
        (fun q : ℕ ↦
          (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) /
            (resonatorCutoff η q / Real.log (resonatorCutoff η q)))
        Filter.atTop (nhds 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp (tendsto_resonatorCutoff_atTop hη)
  have hev_pnt :
      ∀ᶠ q : ℕ in Filter.atTop,
        (1 / 2 : ℝ) ≤
          (Nat.primeCounting ⌊resonatorCutoff η q⌋₊ : ℝ) /
            (resonatorCutoff η q / Real.log (resonatorCutoff η q)) :=
    Filter.Tendsto.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1) hPNT
  have hev_log_ratio :
      ∀ᶠ q : ℕ in Filter.atTop,
        Real.log (resonatorCutoff η q) / Real.log (Real.log q) ≤ 2 :=
    (tendsto_log_resonatorCutoff_div_log_log hη).eventually_le_const (by norm_num : (1 : ℝ) < 2)
  have hev_Y2 : ∀ᶠ q : ℕ in Filter.atTop, 2 ≤ resonatorCutoff η q :=
    (tendsto_resonatorCutoff_atTop hη).eventually_ge_atTop 2
  filter_upwards [Filter.eventually_ge_atTop 16, eventually_one_lt_log_log, hev_Y2, hev_pnt,
    hev_log_ratio] with q hq16 hloglog hY2 hpnt hlog_ratio
  let Y : ℝ := resonatorCutoff η q
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hloglog_pos : 0 < Real.log (Real.log q) := zero_lt_one.trans hloglog
  have hquot_pos : 0 < Y / Real.log Y := div_pos hY_pos hlogY_pos
  have hpi_ge : 1 / 2 * (Y / Real.log Y) ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) :=
    (le_div_iff₀ hquot_pos).mp hpnt
  have hlogY_le : Real.log Y ≤ 2 * Real.log (Real.log q) :=
    (div_le_iff₀ hloglog_pos).mp hlog_ratio
  have hY_pow_split : Y * Y ^ (-σ) = Y ^ (1 - σ) := by
    calc
      Y * Y ^ (-σ) = Y ^ (1 : ℝ) * Y ^ (-σ) := by rw [Real.rpow_one]
      _ = Y ^ (1 + -σ) := (Real.rpow_add hY_pos 1 (-σ)).symm
      _ = Y ^ (1 - σ) := by ring_nf
  have hloglog_pow_split :
      (Real.log (Real.log q)) ^ (1 - σ) / Real.log (Real.log q) =
        ((Real.log (Real.log q)) ^ σ)⁻¹ := by
    have hpow_sub :
        (Real.log (Real.log q)) ^ (1 - σ) =
          Real.log (Real.log q) * (Real.log (Real.log q)) ^ (-σ) := by
      calc
        (Real.log (Real.log q)) ^ (1 - σ)
          = (Real.log (Real.log q)) ^ (1 + -σ) := by ring_nf
        _ = (Real.log (Real.log q)) ^ (1 : ℝ) * (Real.log (Real.log q)) ^ (-σ) :=
            Real.rpow_add hloglog_pos 1 (-σ)
        _ = Real.log (Real.log q) * (Real.log (Real.log q)) ^ (-σ) := by rw [Real.rpow_one]
    rw [hpow_sub, mul_div_cancel_left₀ _ hloglog_pos.ne', Real.rpow_neg hloglog_pos.le]
  have hcutoff_pow :
      Y ^ (1 - σ) / Real.log (Real.log q) =
        η ^ (1 - σ) * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ := by
    have hmul_pow :
        Y ^ (1 - σ) =
          η ^ (1 - σ) * (Real.log q) ^ (1 - σ) * (Real.log (Real.log q)) ^ (1 - σ) := by
      dsimp only [Y]
      rw [resonatorCutoff_def, Real.mul_rpow (mul_pos hη hlogq_pos).le hloglog_pos.le,
        Real.mul_rpow hη.le hlogq_pos.le]
    rw [hmul_pow, mul_div_assoc, hloglog_pow_split, ← div_eq_mul_inv]
  have hstep1 :
      1 / 4 * (Y ^ (1 - σ) / Real.log Y) ≤ 1 / 2 * (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ) := by
    have hY_neg_nn : 0 ≤ Y ^ (-σ) := Real.rpow_nonneg hY_pos.le (-σ)
    calc
      1 / 4 * (Y ^ (1 - σ) / Real.log Y)
        = 1 / 2 * (1 / 2 * (Y / Real.log Y)) * Y ^ (-σ) := by
          rw [← hY_pow_split]
          ring
      _ ≤ 1 / 2 * (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Y ^ (-σ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpi_ge (by norm_num)) hY_neg_nn
  have hstep2 :
      η ^ (1 - σ) / 8 * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ ≤
        1 / 4 * (Y ^ (1 - σ) / Real.log Y) := by
    have hY_1mσ_nn : 0 ≤ Y ^ (1 - σ) := Real.rpow_nonneg hY_pos.le (1 - σ)
    have hdiv_le : Y ^ (1 - σ) / (2 * Real.log (Real.log q)) ≤ Y ^ (1 - σ) / Real.log Y :=
      div_le_div_of_nonneg_left hY_1mσ_nn hlogY_pos hlogY_le
    calc
      η ^ (1 - σ) / 8 * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ
        = 1 / 8 * (η ^ (1 - σ) * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) := by
          ring
      _ = 1 / 8 * (Y ^ (1 - σ) / Real.log (Real.log q)) := by rw [hcutoff_pow]
      _ = 1 / 4 * (Y ^ (1 - σ) / (2 * Real.log (Real.log q))) := by ring
      _ ≤ 1 / 4 * (Y ^ (1 - σ) / Real.log Y) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  exact (hstep2.trans hstep1).trans
    (half_primeCounting_mul_rpow_neg_le_log_resonatorZeta hY2 hσ_pos.le)

/-- Exponential lower bound for $F(\sigma)$ along $Y = \eta \log q \log\log q$: for $\eta > 0$ and
$1/2 < \sigma < 1$, there exists $c_1 > 0$ such that eventually as $q \to \infty$,
$\exp\bigl(c_1 (\log q)^{1-\sigma} / (\log\log q)^\sigma\bigr) \le F(\sigma)$. -/
theorem eventually_resonatorZeta_ge_exp {η σ : ℝ} (hη : 0 < η) (hσ₀ : 1 / 2 < σ)
    (hσ₁ : σ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ q : ℕ in Filter.atTop,
      Real.exp (c₁ * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ) ≤
        resonatorZeta (resonatorCutoff η q) σ := by
  obtain ⟨c₁, hc₁, hev⟩ := eventually_log_resonatorZeta_ge hη hσ₀ hσ₁
  have hev_Y0 : ∀ᶠ q : ℕ in Filter.atTop, 0 ≤ resonatorCutoff η q :=
    (tendsto_resonatorCutoff_atTop hη).eventually_ge_atTop 0
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [hev, hev_Y0] with q hle hY0
  have hzeta_pos : 0 < resonatorZeta (resonatorCutoff η q) σ :=
    resonatorZeta_pos hY0 (by linarith)
  calc
    Real.exp (c₁ * (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ)
      ≤ Real.exp (Real.log (resonatorZeta (resonatorCutoff η q) σ)) := Real.exp_le_exp.mpr hle
    _ = resonatorZeta (resonatorCutoff η q) σ := Real.exp_log hzeta_pos

/-- Divergence of the extreme-value growth scale: for $1/2 < \sigma < 1$,
$(\log q)^{1-\sigma} / (\log\log q)^\sigma \to \infty$ as $q \to \infty$. -/
theorem tendsto_log_pow_div_log_log_pow_atTop {σ : ℝ} (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) :
    Filter.Tendsto (fun q : ℕ ↦ (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ)
      Filter.atTop Filter.atTop := by
  have hσ_pos : 0 < σ := by linarith
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ₁
  let ε : ℝ := (1 - σ) / (2 * σ)
  have hε_pos : 0 < ε := by positivity
  have hlog_atTop : Filter.Tendsto (fun q : ℕ ↦ Real.log q) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_atTop :
      Filter.Tendsto (fun q : ℕ ↦ ε ^ σ * (Real.log q) ^ ((1 - σ) / 2))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hε_pos σ)
      ((tendsto_rpow_atTop (half_pos h1mσ_pos)).comp hlog_atTop)
  refine tendsto_atTop_mono' Filter.atTop ?_ hrpow_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, eventually_one_lt_log_log] with q hq16 hloglog
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hloglog_pos : 0 < Real.log (Real.log q) := zero_lt_one.trans hloglog
  have hloglog_le : Real.log (Real.log q) ≤ (Real.log q) ^ ε / ε := by
    have h1 : ε * Real.log (Real.log q) = Real.log ((Real.log q) ^ ε) :=
      (Real.log_rpow hlogq_pos ε).symm
    have h2 : Real.log ((Real.log q) ^ ε) ≤ (Real.log q) ^ ε :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogq_pos ε)).trans (by linarith)
    exact (le_div_iff₀ hε_pos).mpr (by linarith)
  have hpow_le : (Real.log (Real.log q)) ^ σ ≤ (Real.log q) ^ ((1 - σ) / 2) / ε ^ σ := by
    have h1 : (Real.log (Real.log q)) ^ σ ≤ ((Real.log q) ^ ε / ε) ^ σ :=
      Real.rpow_le_rpow hloglog_pos.le hloglog_le hσ_pos.le
    have h2 : ((Real.log q) ^ ε / ε) ^ σ = (Real.log q) ^ ((1 - σ) / 2) / ε ^ σ := by
      rw [Real.div_rpow (Real.rpow_nonneg hlogq_pos.le ε) hε_pos.le,
        ← Real.rpow_mul hlogq_pos.le]
      congr 2
      dsimp only [ε]
      field_simp [hσ_pos.ne']
    exact h1.trans_eq h2
  have hden_pos : 0 < (Real.log (Real.log q)) ^ σ := Real.rpow_pos_of_pos hloglog_pos σ
  have hsub_exp : (Real.log q) ^ (1 - σ) / (Real.log q) ^ ((1 - σ) / 2) =
      (Real.log q) ^ ((1 - σ) / 2) := by
    rw [← Real.rpow_sub hlogq_pos]
    congr 1
    ring
  calc
    ε ^ σ * (Real.log q) ^ ((1 - σ) / 2)
      = ε ^ σ * ((Real.log q) ^ (1 - σ) / (Real.log q) ^ ((1 - σ) / 2)) := by rw [hsub_exp]
    _ = (Real.log q) ^ (1 - σ) / ((Real.log q) ^ ((1 - σ) / 2) / ε ^ σ) := by
        field_simp [(Real.rpow_pos_of_pos hε_pos σ).ne']
    _ ≤ (Real.log q) ^ (1 - σ) / (Real.log (Real.log q)) ^ σ :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hlogq_pos.le (1 - σ)) hden_pos hpow_le

end Papers.arxiv_2607_04084
