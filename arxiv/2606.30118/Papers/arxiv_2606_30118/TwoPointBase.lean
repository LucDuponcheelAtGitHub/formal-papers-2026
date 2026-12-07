module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-Point Hard Instance Family, Closed-Form Functionals, and Scale Reduction

This module formalizes the analytic and algebraic functionals for the two-point i.i.d. hard
instance family under standard Lean axioms (`proof_upper.tex`, Appendix A.2;
`proof_upper_final.tex`, Appendix A.6; `proof_DP.tex`, Appendix B.4;
`comparision_value_quantile.tex`, Appendix A.1):

1. **Two-point prophet benchmark and asymptotics**:
   - `twoPointProphetMax`: exact finite-$n$ expected offline maximum on the two-point base
     distribution taking value $n$ with probability $1 / n^2$ and value $y \ge 0$ with
     probability $1 - 1 / n^2$ across $S$ phases (`proof_upper.tex`, Eq. (102);
     `proof_upper_final.tex`, Eq. (98)).
   - `dpTwoPointProphet`: common-decay, equal-length specialization for $y \le g^{S-1} n$,
     linked via `dpTwoPointProphet_eq_twoPointProphetMax`, positivity `dpTwoPointProphet_pos`,
     and asymptotic limits `tendsto_twoPointProphetMax_sub`, `tendsto_twoPointProphetMax`,
     `tendsto_twoPointProphetMax_canonical`, and `tendsto_dpTwoPointProphet`.
2. **Single-threshold expected reward and finite-$n$ upper bounds**:
   - `twoPointStageAcceptReward`, `twoPointThresholdExpectedReward`,
     `twoPointThresholdUpperBound`, and `twoPointCRBound` for per-stage acceptance probability
     $p \in [0, 1]$ (`proof_upper.tex`, Eqs. (238)–(258); `proof_upper_final.tex`, Eqs.
     (124)–(159)).
3. **Scale reduction to $p = \Theta(1 / n)$**:
   - `tendsto_twoPointCRBound_zero_of_mul_tendsto_zero` and
     `tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop`: functional form of Lemma 15
     (`proof_upper_final.tex`).

## Main declarations

- `Papers.arxiv_2606_30118.twoPointProphetMax`, `Papers.arxiv_2606_30118.dpTwoPointProphet`,
  `Papers.arxiv_2606_30118.dpTwoPointProphet_eq_twoPointProphetMax`,
  `Papers.arxiv_2606_30118.tendsto_twoPointProphetMax`,
  `Papers.arxiv_2606_30118.tendsto_twoPointProphetMax_canonical`,
  `Papers.arxiv_2606_30118.tendsto_dpTwoPointProphet`.
- `Papers.arxiv_2606_30118.twoPointStageAcceptReward`,
  `Papers.arxiv_2606_30118.twoPointThresholdExpectedReward`,
  `Papers.arxiv_2606_30118.twoPointThresholdUpperBound`,
  `Papers.arxiv_2606_30118.twoPointCRBound`.
- `Papers.arxiv_2606_30118.tendsto_twoPointCRBound_zero_of_mul_tendsto_zero`,
  `Papers.arxiv_2606_30118.tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop`.

## Source correspondence

- `proof_upper.tex` (Appendix A.2, Eqs. (102), (159), and (238)–(258)):
  `twoPointProphetMax`, `twoPointProphetMax_canonical`, `tendsto_twoPointProphetMax_canonical`,
  `twoPointStageAcceptReward`, `twoPointThresholdExpectedReward`, `twoPointThresholdUpperBound`.
- `proof_DP.tex` (Appendix B.4, Eq. (85)) and `comparision_value_quantile.tex` (Eq. (115)):
  `dpTwoPointProphet`, `dpTwoPointProphet_pos`, `tendsto_dpPhaseSurvivalProb`,
  `tendsto_dpPhaseRareScale`, `tendsto_dpTwoPointProphet`.
- `proof_upper_final.tex` (Appendix A.6, Eqs. (98)–(159) and Lemma 15):
  `tendsto_twoPointProphetMax_sub`, `tendsto_twoPointProphetMax`, `twoPointCRBound`,
  `tendsto_twoPointCRBound_zero_of_mul_tendsto_zero`,
  `tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Elementary two-point probability and Bernoulli inequalities -/

/-- Nonnegativity of $1 - 1 / n^2$ for every $n \in \mathbb{N}$ (under $1 / 0 = 0$). -/
theorem one_sub_inv_sq_nonneg (n : ℕ) : 0 ≤ 1 - 1 / (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hdiv : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith

/-- Upper bound $1 - 1 / n^2 \le 1$ for every $n \in \mathbb{N}$. -/
theorem one_sub_inv_sq_le_one (n : ℕ) : 1 - 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  linarith

/-- Upper bound $1 / n^2 \le 1$ for every $n \in \mathbb{N}$. -/
theorem inv_sq_le_one (n : ℕ) : 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have := one_sub_inv_sq_nonneg n
  linarith

/-- First- and second-order Bernoulli bounds
$1 - m q \le (1 - q)^m \le 1 - m q + m^2 q^2 / 2$ for $q \in [0, 1]$ and $m \in \mathbb{N}$. -/
theorem bernoulli_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * q ≤ (1 - q) ^ m ∧
      (1 - q) ^ m ≤ 1 - (m : ℝ) * q + (m : ℝ) ^ 2 * q ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ihl, ihu⟩
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    push_cast
    refine ⟨?_, ?_⟩
    · calc
        1 - ((m : ℝ) + 1) * q ≤ (1 - (m : ℝ) * q) * (1 - q) := by
          have : 0 ≤ (m : ℝ) * q ^ 2 := by positivity
          linarith
        _ ≤ (1 - q) ^ m * (1 - q) := mul_le_mul_of_nonneg_right ihl h1q
        _ = (1 - q) ^ (m + 1) := (pow_succ _ _).symm
    · calc
        (1 - q) ^ (m + 1) = (1 - q) ^ m - q * (1 - q) ^ m := by rw [pow_succ]; ring
        _ ≤ (1 - (m : ℝ) * q + (m : ℝ) ^ 2 * q ^ 2 / 2) - q * (1 - (m : ℝ) * q) :=
          sub_le_sub ihu (mul_le_mul_of_nonneg_left ihl hq0)
        _ ≤ 1 - ((m : ℝ) + 1) * q + ((m : ℝ) + 1) ^ 2 * q ^ 2 / 2 := by
          have : 0 ≤ q ^ 2 / 2 := by positivity
          linarith

/-! ### Exact two-point prophet benchmark and asymptotics -/

/-- Exact finite-$n$ expected offline maximum $\mathbb{E}[\max_{0 \le i < n} X_i]$ on the
two-point base distribution taking value $n$ with probability $1 / n^2$ and value $y \ge 0$ with
probability $1 - 1 / n^2$ across $S$ phases (`proof_upper.tex`, Eq. (102);
`proof_upper_final.tex`, Eq. (98)). -/
noncomputable def twoPointProphetMax (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) : ℝ :=
  ∑ s ∈ Finset.range S, (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
      (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * max y (cumDecay γ s * (n : ℝ)) +
    y * (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s S

theorem twoPointProphetMax_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    twoPointProphetMax γ n_s S n y = ∑ s ∈ Finset.range S,
        (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * max y (cumDecay γ s * (n : ℝ)) +
        y * (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s S := by
  rfl

/-- Canonical equal-length formula for the two-point expected offline maximum when $\gamma_t
\equiv g$ and $n_s \equiv m$, in terms of the per-phase non-rare probability $a_n = (1 - 1 /
n^2)^m$ (`proof_upper.tex`, Eq. (102)). -/
theorem twoPointProphetMax_canonical (g : ℝ) (S m n : ℕ) (y : ℝ) :
    twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m) S n y =
      let a := (1 - 1 / (n : ℝ) ^ 2) ^ m
      (1 - a) * ∑ s ∈ Finset.range S, a ^ s * max y (g ^ s * (n : ℝ)) + y * a ^ S := by
  dsimp only
  rw [twoPointProphetMax_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [cumPhaseLen_const, cumDecay_const, mul_comm s m, pow_mul]
    ring
  · rw [cumPhaseLen_const, mul_comm S m, pow_mul]

/-- Telescoping partition identity for the phase-wise survival probabilities $\sum_{s=0}^{S-1}
q^{N_s} (1 - q^{n_s}) + q^{N_S} = 1$. -/
theorem sum_phase_survival_telescope (q : ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    (∑ s ∈ Finset.range S, q ^ cumPhaseLen n_s s * (1 - q ^ n_s s)) +
      q ^ cumPhaseLen n_s S = 1 := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, cumPhaseLen_succ, pow_add]
    linear_combination ih

/-- Decomposition of `twoPointProphetMax` into the baseline reward $y$ plus the phase-wise
rare-draw excess above $y$. -/
theorem twoPointProphetMax_eq_add_sum_sub (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    twoPointProphetMax γ n_s S n y = y + ∑ s ∈ Finset.range S,
        (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * (max y (cumDecay γ s * (n : ℝ)) - y) := by
  have htel := sum_phase_survival_telescope (1 - 1 / (n : ℝ) ^ 2) n_s S
  have h1 : ∑ s ∈ Finset.range S, (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * max y (cumDecay γ s * (n : ℝ)) =
      ∑ s ∈ Finset.range S, (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * (max y (cumDecay γ s * (n : ℝ)) - y) +
      (∑ s ∈ Finset.range S, (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s)) * y := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [twoPointProphetMax_def, h1]
  linear_combination y * htel

/-- The expected offline maximum on the two-point instance is always at least the common value
$y$. -/
theorem le_twoPointProphetMax (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    y ≤ twoPointProphetMax γ n_s S n y := by
  rw [twoPointProphetMax_eq_add_sum_sub]
  have hq0 := one_sub_inv_sq_nonneg n
  have hq1 := one_sub_inv_sq_le_one n
  have hsum : 0 ≤ ∑ s ∈ Finset.range S, (1 - 1 / (n : ℝ) ^ 2) ^ cumPhaseLen n_s s *
        (1 - (1 - 1 / (n : ℝ) ^ 2) ^ n_s s) * (max y (cumDecay γ s * (n : ℝ)) - y) :=
    Finset.sum_nonneg fun s _ ↦
      mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)))
        (sub_nonneg.mpr (le_max_left _ _))
  linarith

/-- Nonnegativity of `twoPointProphetMax` whenever $y \ge 0$. -/
theorem twoPointProphetMax_nonneg (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ twoPointProphetMax γ n_s S n y :=
  le_trans hy (le_twoPointProphetMax γ n_s S n y)

/-- Exact expected offline maximum $\mathbb{E}[\mathrm{OPT}]$ of the prophet on the common-decay,
equal-length two-point hard instance over $S$ phases of length $m$ when $y \le g^{S-1} n$
(`proof_DP.tex`, Appendix B.4, Eq. (85); `comparision_value_quantile.tex`, Eq. (115)). -/
noncomputable def dpTwoPointProphet (g : ℝ) (S m n : ℕ) (y : ℝ) : ℝ :=
  ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ S * y +
    ∑ s ∈ Finset.range S,
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ s * (n : ℝ)

theorem dpTwoPointProphet_def (g : ℝ) (S m n : ℕ) (y : ℝ) :
    dpTwoPointProphet g S m n y =
      ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ S * y +
        ∑ s ∈ Finset.range S,
          ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ s *
            (n : ℝ) := by
  rfl

/-- Identification of `dpTwoPointProphet` with `twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m)`
for $g \in [0, 1]$ and $y \le g^{S-1} n$. -/
theorem dpTwoPointProphet_eq_twoPointProphetMax {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (S m n : ℕ) {y : ℝ} (hy : y ≤ g ^ (S - 1) * (n : ℝ)) :
    dpTwoPointProphet g S m n y = twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m) S n y := by
  rw [dpTwoPointProphet_def, twoPointProphetMax_canonical]
  dsimp only
  rw [Finset.mul_sum]
  have hsum :
      ∑ s ∈ Finset.range S,
          ((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s * (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) * g ^ s * (n : ℝ) =
        ∑ s ∈ Finset.range S,
          (1 - (1 - 1 / (n : ℝ) ^ 2) ^ m) *
            (((1 - 1 / (n : ℝ) ^ 2) ^ m) ^ s * max y (g ^ s * (n : ℝ))) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < S := Finset.mem_range.mp hs
    have hpow : g ^ (S - 1) ≤ g ^ s := pow_le_pow_of_le_one hg0 hg1 (by omega)
    have hle : y ≤ g ^ s * (n : ℝ) :=
      le_trans hy (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n))
    rw [max_eq_right hle]
    ring
  rw [hsum]
  ring

/-- Positivity of `dpTwoPointProphet g S m (S * m) y` when $0 \le g$, $0 < S$, $0 < m$, and
$0 < y$. -/
theorem dpTwoPointProphet_pos {g : ℝ} (hg0 : 0 ≤ g) {S m : ℕ} (hS : 0 < S) (hm : 0 < m)
    {y : ℝ} (hy0 : 0 < y) :
    0 < dpTwoPointProphet g S m (S * m) y := by
  rw [dpTwoPointProphet_def]
  have hn_ge1 : (1 : ℝ) ≤ ((S * m : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.mul_pos hS hm)
  have h1_sub_nonneg : 0 ≤ 1 - 1 / ((S * m : ℕ) : ℝ) ^ 2 := one_sub_inv_sq_nonneg (S * m)
  have h1_sub_le1 : 1 - 1 / ((S * m : ℕ) : ℝ) ^ 2 ≤ 1 := one_sub_inv_sq_le_one (S * m)
  have hr_nonneg : 0 ≤ (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m := pow_nonneg h1_sub_nonneg m
  have hr_le1 : (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m ≤ 1 := pow_le_one₀ h1_sub_nonneg h1_sub_le1
  have hsum_nonneg :
      0 ≤ ∑ s ∈ Finset.range S,
        ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ s *
          (1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * g ^ s * ((S * m : ℕ) : ℝ) := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hr_nonneg s) (sub_nonneg.mpr hr_le1)) (pow_nonneg hg0 s))
      (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le h1_sub_nonneg with h0 | hpos
  · have hr0 : (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m = 0 := by
      rw [← h0, zero_pow (Nat.ne_of_gt hm)]
    rcases S with _ | S'
    · exact absurd hS (lt_irrefl 0)
    · rw [Finset.sum_range_succ']
      simp only [hr0, zero_pow (Nat.succ_ne_zero _), zero_mul, pow_zero, one_mul, sub_zero,
        Finset.sum_const_zero, zero_add]
      linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (pow_pos hpos m) S) hy0) hsum_nonneg

private theorem tendsto_mul_log_one_sub_inv :
    Tendsto (fun B : ℝ ↦ B * Real.log (1 - B⁻¹)) atTop (𝓝 (-1)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.log_one] using hderiv.tendsto_slope_zero
  have hneg_inv : Tendsto (fun B : ℝ ↦ -B⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hB)))
  refine ((hslope.comp hneg_inv).neg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B _
  simp only [Function.comp_apply, neg_inv, inv_inv, sub_eq_add_neg]
  ring

/-- Phase survival probability $(1 - 1 / (S m)^2)^m \to 1$ as $m \to \infty$ for $S \ge 1$. -/
theorem tendsto_dpPhaseSurvivalProb {S : ℕ} (hS : 0 < S) :
    Tendsto (fun m : ℕ ↦ (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) atTop (𝓝 1) := by
  have hSr_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hB : Tendsto (fun m : ℕ ↦ ((S * m : ℕ) : ℝ) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ ((S * m : ℕ) : ℝ)) atTop atTop := by
      simp only [Nat.cast_mul]
      exact Filter.Tendsto.const_mul_atTop hSr_pos tendsto_natCast_atTop_atTop
    exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have hlog := tendsto_mul_log_one_sub_inv.comp hB
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((S * m : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((S : ℝ) ^ 2)⁻¹ * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((S : ℝ) ^ 2)⁻¹
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hSr_pos
    simp only [Nat.cast_mul]
    field_simp
  have hprod :
      Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) / ((S * m : ℕ) : ℝ) ^ 2) *
            (((S * m : ℕ) : ℝ) ^ 2 * Real.log (1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹)))
        atTop (𝓝 0) := by
    simpa using hratio.mul hlog
  have hexp := (Real.continuous_exp.tendsto 0).comp hprod
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hSm_gt1 : (1 : ℝ) < ((S * m : ℕ) : ℝ) ^ 2 := by
    have hSm : 2 ≤ S * m := Nat.mul_le_mul hS hm
    have hcast : (2 : ℝ) ≤ ((S * m : ℕ) : ℝ) := by exact_mod_cast hSm
    nlinarith
  have hSm_ne : ((S * m : ℕ) : ℝ) ^ 2 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hSm_gt1)
  have hbase_pos : 0 < 1 - 1 / ((S * m : ℕ) : ℝ) ^ 2 := by
    rw [one_div]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hSm_gt1)
  simp only [Function.comp_apply, ← one_div]
  have hcancel :
      ((m : ℝ) / ((S * m : ℕ) : ℝ) ^ 2) *
        (((S * m : ℕ) : ℝ) ^ 2 * Real.log (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2)) =
        Real.log (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) * (m : ℝ) := by
    field_simp
  rw [hcancel, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]

/-- Scaled phase rare-arrival contribution
$\bigl(1 - (1 - 1 / (S m)^2)^m\bigr) (S m) \to 1 / S$ as $m \to \infty$ for $S \ge 1$. -/
theorem tendsto_dpPhaseRareScale {S : ℕ} (hS : 0 < S) :
    Tendsto (fun m : ℕ ↦ (1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * ((S * m : ℕ) : ℝ))
      atTop (𝓝 (S : ℝ)⁻¹) := by
  have hSr_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hSr_ne : (S : ℝ) ≠ 0 := ne_of_gt hSr_pos
  have hB : Tendsto (fun m : ℕ ↦ ((S * m : ℕ) : ℝ) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ ((S * m : ℕ) : ℝ)) atTop atTop := by
      simp only [Nat.cast_mul]
      exact Filter.Tendsto.const_mul_atTop hSr_pos tendsto_natCast_atTop_atTop
    exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have hlog := tendsto_mul_log_one_sub_inv.comp hB
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) * Real.log (1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((S * m : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((S : ℝ) ^ 2)⁻¹ * (m : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((S : ℝ) ^ 2)⁻¹
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      simp only [Nat.cast_mul]
      field_simp
    have hprod :
        Tendsto
          (fun m : ℕ ↦
            ((m : ℝ) / ((S * m : ℕ) : ℝ) ^ 2) *
              (((S * m : ℕ) : ℝ) ^ 2 * Real.log (1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹)))
          atTop (𝓝 0) := by
      simpa using hratio.mul hlog
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp only [u, Nat.cast_mul]
    field_simp
  have hu_nhdsNE : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto ?_
    filter_upwards [eventually_gt_atTop 1] with m hm
    have hSm_gt1 : (1 : ℝ) < ((S * m : ℕ) : ℝ) ^ 2 := by
      have hSm : 2 ≤ S * m := Nat.mul_le_mul hS hm
      have hcast : (2 : ℝ) ≤ ((S * m : ℕ) : ℝ) := by exact_mod_cast hSm
      nlinarith
    have hinv_pos : 0 < (((S * m : ℕ) : ℝ) ^ 2)⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hSm_gt1)
    have hinv_lt1 : (((S * m : ℕ) : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hSm_gt1
    have hlog_neg : Real.log (1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹) < 0 :=
      Real.log_neg (sub_pos.mpr hinv_lt1) (sub_lt_self 1 hinv_pos)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hm)
    exact Set.mem_compl_singleton_iff.mpr (ne_of_lt (mul_neg_of_pos_of_neg hm_pos hlog_neg))
  have hexp_slope :
      Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hnu : Tendsto (fun m : ℕ ↦ -((S * m : ℕ) : ℝ) * u m) atTop (𝓝 (S : ℝ)⁻¹) := by
    have h1 :
        Tendsto
          (fun m : ℕ ↦
            -(S : ℝ)⁻¹ * (((S * m : ℕ) : ℝ) ^ 2 * Real.log (1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹)))
          atTop (𝓝 (-(S : ℝ)⁻¹ * (-1))) :=
      hlog.const_mul (-(S : ℝ)⁻¹)
    have hsimpl : -(S : ℝ)⁻¹ * (-1) = (S : ℝ)⁻¹ := by ring
    rw [hsimpl] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp only [u, Nat.cast_mul]
    field_simp
  have hcomb :
      Tendsto (fun m : ℕ ↦ ((u m)⁻¹ * (Real.exp (u m) - 1)) * (-((S * m : ℕ) : ℝ) * u m))
        atTop (𝓝 (1 * (S : ℝ)⁻¹)) :=
    (hexp_slope.comp hu_nhdsNE).mul hnu
  rw [one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    hu_nhdsNE.eventually_mem self_mem_nhdsWithin] with m hm hu_ne
  have hSm_gt1 : (1 : ℝ) < ((S * m : ℕ) : ℝ) ^ 2 := by
    have hSm : 2 ≤ S * m := Nat.mul_le_mul hS hm
    have hcast : (2 : ℝ) ≤ ((S * m : ℕ) : ℝ) := by exact_mod_cast hSm
    nlinarith
  have hbase_pos : 0 < 1 - (((S * m : ℕ) : ℝ) ^ 2)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hSm_gt1)
  have hu_ne' : u m ≠ 0 := Set.mem_compl_singleton_iff.mp hu_ne
  have hexp_u : Real.exp (u m) = (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m := by
    simp only [u, one_div]
    rw [mul_comm (m : ℝ), ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]
  rw [hexp_u]
  field_simp
  ring

/-- As $m \to \infty$, the two-point prophet benchmark `dpTwoPointProphet g S m (S * m) y`
converges to $y + c_{\widetilde{\gamma}}$. -/
theorem tendsto_dpTwoPointProphet (g : ℝ) {S : ℕ} (hS : 0 < S) (y : ℝ) :
    Tendsto (fun m : ℕ ↦ dpTwoPointProphet g S m (S * m) y) atTop
      (𝓝 (y + canonicalDecayAvg g S)) := by
  have hr := tendsto_dpPhaseSurvivalProb hS
  have hscale := tendsto_dpPhaseRareScale hS
  have hfirst :
      Tendsto (fun m : ℕ ↦ ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ S * y) atTop (𝓝 y) := by
    simpa using (hr.pow S).mul_const y
  have hsum :
      Tendsto
        (fun m : ℕ ↦
          ∑ s ∈ Finset.range S,
            ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ s *
              (1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * g ^ s * ((S * m : ℕ) : ℝ))
        atTop (𝓝 (canonicalDecayAvg g S)) := by
    have heq : canonicalDecayAvg g S = ∑ s ∈ Finset.range S, (S : ℝ)⁻¹ * g ^ s := by
      rw [canonicalDecayAvg_def, ← Finset.mul_sum, div_eq_inv_mul]
    rw [heq]
    refine tendsto_finsetSum (Finset.range S) fun s _ ↦ ?_
    have h1 :
        Tendsto
          (fun m : ℕ ↦
            ((1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) ^ s *
              ((1 - (1 - 1 / ((S * m : ℕ) : ℝ) ^ 2) ^ m) * ((S * m : ℕ) : ℝ)) * g ^ s)
          atTop (𝓝 (1 ^ s * (S : ℝ)⁻¹ * g ^ s)) :=
      ((hr.pow s).mul hscale).mul_const (g ^ s)
    rw [one_pow, one_mul] at h1
    exact h1.congr fun m ↦ by ring
  exact hfirst.add hsum

private theorem tendsto_pow_one_sub_inv_sq {N m : ℕ → ℕ} {c : ℝ}
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hm : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k ↦ (1 - 1 / (N k : ℝ) ^ 2) ^ m k) atTop (𝓝 1) := by
  have hNinv : Tendsto (fun k ↦ (N k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hlow : Tendsto (fun k ↦ 1 - ((m k : ℝ) / (N k : ℝ)) * (N k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hm.mul hNinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hb := (bernoulli_bounds (by positivity) (inv_sq_le_one (N k)) (m k)).1
    have heq : (m k : ℝ) * (1 / (N k : ℝ) ^ 2) = ((m k : ℝ) / (N k : ℝ)) * (N k : ℝ)⁻¹ := by
      rw [sq]
      ring
    linarith
  · exact pow_le_one₀ (one_sub_inv_sq_nonneg (N k)) (one_sub_inv_sq_le_one (N k))

private theorem tendsto_mul_one_sub_pow_one_sub_inv_sq {N m : ℕ → ℕ} {c : ℝ}
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hm : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k ↦ (N k : ℝ) * (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ m k)) atTop (𝓝 c) := by
  have hNinv : Tendsto (fun k ↦ (N k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hlow : Tendsto
      (fun k ↦ (m k : ℝ) / (N k : ℝ) - ((m k : ℝ) / (N k : ℝ)) ^ 2 * (N k : ℝ)⁻¹ / 2)
      atTop (𝓝 c) := by
    have h0 : Tendsto (fun k ↦ ((m k : ℝ) / (N k : ℝ)) ^ 2 * (N k : ℝ)⁻¹ / 2) atTop (𝓝 0) := by
      simpa using ((hm.pow 2).mul hNinv).div_const (2 : ℝ)
    simpa using hm.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hm ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hb := (bernoulli_bounds (by positivity) (inv_sq_le_one (N k)) (m k)).2
    have hmul : (N k : ℝ) * ((m k : ℝ) * (1 / (N k : ℝ) ^ 2) -
        (m k : ℝ) ^ 2 * (1 / (N k : ℝ) ^ 2) ^ 2 / 2) ≤
        (N k : ℝ) * (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ m k) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hk)
    have hident : (N k : ℝ) * ((m k : ℝ) * (1 / (N k : ℝ) ^ 2) -
        (m k : ℝ) ^ 2 * (1 / (N k : ℝ) ^ 2) ^ 2 / 2) =
        (m k : ℝ) / (N k : ℝ) - ((m k : ℝ) / (N k : ℝ)) ^ 2 * (N k : ℝ)⁻¹ / 2 := by
      have hne : (N k : ℝ) ≠ 0 := ne_of_gt hk
      field_simp
    linarith
  · filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hb := (bernoulli_bounds (by positivity) (inv_sq_le_one (N k)) (m k)).1
    have hmul : (N k : ℝ) * (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ m k) ≤
        (N k : ℝ) * ((m k : ℝ) * (1 / (N k : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hk)
    have hident : (N k : ℝ) * ((m k : ℝ) * (1 / (N k : ℝ) ^ 2)) = (m k : ℝ) / (N k : ℝ) := by
      have hne : (N k : ℝ) ≠ 0 := ne_of_gt hk
      field_simp
    linarith

private theorem tendsto_cumPhaseLen_div_aux {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {lam : ℕ → ℝ} {S : ℕ}
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    {s : ℕ} (hs : s ≤ S) :
    Tendsto (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (N k : ℝ))
      atTop (𝓝 (cumPhaseProp lam s)) := by
  rw [cumPhaseProp_def]
  have hfun : (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (N k : ℝ)) =
      fun k ↦ ∑ t ∈ Finset.range s, (n_s k t : ℝ) / (N k : ℝ) := by
    ext k
    simp [cumPhaseLen_def, Finset.sum_div]
  rw [hfun]
  exact tendsto_finsetSum (Finset.range s) fun t ht ↦
    hlam t (lt_of_lt_of_le (Finset.mem_range.mp ht) hs)

/-- Master asymptotic limit of the two-point prophet benchmark excess: if $N_k \to \infty$,
$n_s(k) / N_k \to \lambda_s$, and $y_k \ge 0$ satisfies $y_k / N_k \to 0$, then
$\mathrm{twoPointProphetMax}\ \gamma\ (n_s\ k)\ S\ (N\ k)\ (y\ k) - y\ k \to C_S$
(`proof_upper.tex`, Eq. (159); `proof_upper_final.tex`, Eq. (111)). -/
theorem tendsto_twoPointProphetMax_sub {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ}
    {n_s : ℕ → ℕ → ℕ} {y : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hy0 : ∀ k, 0 ≤ y k) (hyN : Tendsto (fun k ↦ y k / (N k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ twoPointProphetMax γ (n_s k) S (N k) (y k) - y k)
      atTop (𝓝 (normEffectiveHorizon γ lam S)) := by
  have hfun : (fun k ↦ twoPointProphetMax γ (n_s k) S (N k) (y k) - y k) =
      fun k ↦ ∑ s ∈ Finset.range S, (1 - 1 / (N k : ℝ) ^ 2) ^ cumPhaseLen (n_s k) s *
          (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ n_s k s) *
          (max (y k) (cumDecay γ s * (N k : ℝ)) - y k) := by
    ext k
    rw [twoPointProphetMax_eq_add_sum_sub]
    ring
  rw [hfun, normEffectiveHorizon_def]
  refine tendsto_finsetSum (Finset.range S) fun s hs ↦ ?_
  have hsS : s < S := Finset.mem_range.mp hs
  rcases eq_or_lt_of_le (cumDecay_nonneg hγ s) with h0 | hpos
  · have hzero : (fun k ↦ (1 - 1 / (N k : ℝ) ^ 2) ^ cumPhaseLen (n_s k) s *
        (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ n_s k s) *
        (max (y k) (cumDecay γ s * (N k : ℝ)) - y k)) = fun _ ↦ 0 := by
      ext k
      rw [← h0, zero_mul, max_eq_left (hy0 k), sub_self, mul_zero]
    rw [hzero, ← h0, zero_mul]
    exact tendsto_const_nhds
  · have hsurv := tendsto_pow_one_sub_inv_sq hN (tendsto_cumPhaseLen_div_aux hlam (le_of_lt hsS))
    have hphase := tendsto_mul_one_sub_pow_one_sub_inv_sq hN (hlam s hsS)
    have hdiff : Tendsto (fun k ↦ cumDecay γ s - y k / (N k : ℝ))
        atTop (𝓝 (cumDecay γ s)) := by simpa using tendsto_const_nhds.sub hyN
    have hprod : Tendsto (fun k ↦ (1 - 1 / (N k : ℝ) ^ 2) ^ cumPhaseLen (n_s k) s *
        ((N k : ℝ) * (1 - (1 - 1 / (N k : ℝ) ^ 2) ^ n_s k s)) *
        (cumDecay γ s - y k / (N k : ℝ))) atTop (𝓝 (cumDecay γ s * lam s)) := by
      simpa [mul_comm (lam s) (cumDecay γ s)] using (hsurv.mul hphase).mul hdiff
    refine hprod.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0, hyN.eventually (gt_mem_nhds hpos)] with k hkN hky
    have hNne : (N k : ℝ) ≠ 0 := ne_of_gt hkN
    rw [max_eq_right ((div_le_iff₀ hkN).mp (le_of_lt hky))]
    field_simp

/-- Asymptotic convergence of the two-point expected offline maximum to $y + C_S$ for any fixed
$y \ge 0$ (`proof_upper_final.tex`, Eq. (111)). -/
theorem tendsto_twoPointProphetMax {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {y : ℝ}
    (hγ : ∀ t, 0 ≤ γ t) (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s))) (hy : 0 ≤ y) :
    Tendsto (fun k ↦ twoPointProphetMax γ (n_s k) S (N k) y)
      atTop (𝓝 (y + normEffectiveHorizon γ lam S)) := by
  have hyN : Tendsto (fun k ↦ y / (N k : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ y * (N k : ℝ)⁻¹) atTop (𝓝 (y * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hN)
    simpa [div_eq_mul_inv] using this
  simpa using (tendsto_const_nhds (x := y)).add
    (tendsto_twoPointProphetMax_sub hγ hN hlam (fun _ ↦ hy) hyN)

/-- Asymptotic convergence of the two-point expected offline maximum in the canonical
common-decay, equal-length model to $y + c_{\widetilde{\gamma}}$ (`proof_upper.tex`, Eq. (159)). -/
theorem tendsto_twoPointProphetMax_canonical {g : ℝ} {S : ℕ} {m : ℕ → ℕ} {y : ℝ}
    (hg : 0 ≤ g) (hS : 0 < S) (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop) (hy : 0 ≤ y) :
    Tendsto (fun k ↦ twoPointProphetMax (fun _ ↦ g) (fun _ ↦ m k) S (S * m k) y)
      atTop (𝓝 (y + canonicalDecayAvg g S)) := by
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hN : Tendsto (fun k ↦ ((S * m k : ℕ) : ℝ)) atTop atTop := by
    have : (fun k ↦ ((S * m k : ℕ) : ℝ)) = fun k ↦ (S : ℝ) * (m k : ℝ) := by
      ext k
      push_cast
      rfl
    rw [this]
    exact Tendsto.const_mul_atTop hSr hm
  have hlam : ∀ s < S,
      Tendsto (fun k ↦ (m k : ℝ) / ((S * m k : ℕ) : ℝ)) atTop (𝓝 ((S : ℝ)⁻¹)) := by
    intro _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hmk
    have hmne : (m k : ℝ) ≠ 0 := ne_of_gt hmk
    have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSr
    push_cast
    field_simp
  have h := tendsto_twoPointProphetMax (γ := fun _ ↦ g) (lam := fun _ ↦ (S : ℝ)⁻¹)
    (fun _ ↦ hg) hN hlam hy
  rwa [normEffectiveHorizon_canonical] at h

/-! ### Single-threshold expected reward and finite-$n$ upper bounds -/

/-- Phase-$s$ unconditional accepted reward $p R_s(p)$ on the two-point instance with parameter
$y$ and per-stage acceptance probability $p$ (`proof_upper.tex`, Eqs. (238)–(245);
`proof_upper_final.tex`, Eqs. (124)–(135)). -/
noncomputable def twoPointStageAcceptReward (γ : ℕ → ℝ) (s n : ℕ) (y p : ℝ) : ℝ :=
  if p ≤ 1 / (n : ℝ) ^ 2 then p * (cumDecay γ s * (n : ℝ)) else
    cumDecay γ s / (n : ℝ) + cumDecay γ s * y * (p - 1 / (n : ℝ) ^ 2)

theorem twoPointStageAcceptReward_def (γ : ℕ → ℝ) (s n : ℕ) (y p : ℝ) :
    twoPointStageAcceptReward γ s n y p = if p ≤ 1 / (n : ℝ) ^ 2 then p * (cumDecay γ s * (n : ℝ))
      else cumDecay γ s / (n : ℝ) + cumDecay γ s * y * (p - 1 / (n : ℝ) ^ 2) := by
  rfl

/-- Uniform upper bound $p R_s(p) \le \Gamma_s / n + \Gamma_s y p$ on the two-point conditional
accepted reward product (`proof_upper.tex`, Eq. (248); `proof_upper_final.tex`, Eq. (139)). -/
theorem twoPointStageAcceptReward_le {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t) (s n : ℕ)
    {y p : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p) :
    twoPointStageAcceptReward γ s n y p ≤ cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p := by
  have hΓ : 0 ≤ cumDecay γ s := cumDecay_nonneg hγ s
  rw [twoPointStageAcceptReward_def]
  split_ifs with hle
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, div_zero, zero_add]
      positivity
    · have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 : p * (cumDecay γ s * (n : ℝ)) ≤ (1 / (n : ℝ) ^ 2) * (cumDecay γ s * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have h2 : (1 / (n : ℝ) ^ 2) * (cumDecay γ s * (n : ℝ)) = cumDecay γ s / (n : ℝ) := by
        field_simp
      have h3 : 0 ≤ cumDecay γ s * y * p := by positivity
      linarith
  · have hsub : p - 1 / (n : ℝ) ^ 2 ≤ p := by
      have : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hsub (mul_nonneg hΓ hy)
    linarith

/-- Finite-$n$ expected reward $\mathbb{E}[X_\tau]$ of a single-threshold stopping rule with
per-stage acceptance probability $p \in [0, 1]$ on the two-point instance (`proof_upper.tex`, Eq.
(254); `proof_upper_final.tex`, Eq. (145); equals $0$ at $p = 0$ via $x / 0 = 0$). -/
noncomputable def twoPointThresholdExpectedReward (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ)
    (y p : ℝ) : ℝ := ∑ s ∈ Finset.range S,
    twoPointStageAcceptReward γ s n y p * (1 - p) ^ cumPhaseLen n_s s * ((1 - (1 - p) ^ n_s s) / p)

theorem twoPointThresholdExpectedReward_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y p : ℝ) :
    twoPointThresholdExpectedReward γ n_s S n y p = ∑ s ∈ Finset.range S,
        twoPointStageAcceptReward γ s n y p * (1 - p) ^ cumPhaseLen n_s s *
          ((1 - (1 - p) ^ n_s s) / p) := by
  rfl

/-- At $p = 0$, `twoPointThresholdExpectedReward` vanishes. -/
@[simp]
theorem twoPointThresholdExpectedReward_zero (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    twoPointThresholdExpectedReward γ n_s S n y 0 = 0 := by
  simp [twoPointThresholdExpectedReward_def]

/-- Finite-$n$ upper bound on the expected reward of a single-threshold stopping rule with
per-stage acceptance probability $p \in [0, 1]$ on the two-point instance (`proof_upper.tex`, Eq.
(258); `proof_upper_final.tex`, Eq. (159)). -/
noncomputable def twoPointThresholdUpperBound (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ)
    (y p : ℝ) : ℝ := ∑ s ∈ Finset.range S,
    (cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p) * (1 - p) ^ cumPhaseLen n_s s *
      ((1 - (1 - p) ^ n_s s) / p)

theorem twoPointThresholdUpperBound_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y p : ℝ) :
    twoPointThresholdUpperBound γ n_s S n y p = ∑ s ∈ Finset.range S,
        (cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p) * (1 - p) ^ cumPhaseLen n_s s *
          ((1 - (1 - p) ^ n_s s) / p) := by
  rfl

/-- At $p = 0$, `twoPointThresholdUpperBound` vanishes. -/
@[simp]
theorem twoPointThresholdUpperBound_zero (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    twoPointThresholdUpperBound γ n_s S n y 0 = 0 := by
  simp [twoPointThresholdUpperBound_def]

/-- On the two-point instance, the expected reward of any single-threshold policy with acceptance
probability $p \in [0, 1]$ is bounded above by `twoPointThresholdUpperBound` (`proof_upper.tex`,
Eq. (258); `proof_upper_final.tex`, Eq. (159)). -/
theorem twoPointThresholdExpectedReward_le_upperBound {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S n : ℕ) {y p : ℝ} (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPointThresholdExpectedReward γ n_s S n y p ≤
      twoPointThresholdUpperBound γ n_s S n y p := by
  rw [twoPointThresholdExpectedReward_def, twoPointThresholdUpperBound_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdiv : 0 ≤ (1 - (1 - p) ^ n_s s) / p :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p (by linarith))) hp0
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (twoPointStageAcceptReward_le hγ s n hy hp0)
      (pow_nonneg h1p _)) hdiv

/-- Nonnegativity of `twoPointThresholdUpperBound` for $\gamma_t \ge 0$, $y \ge 0$, and $p \in
[0, 1]$. -/
theorem twoPointThresholdUpperBound_nonneg {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S n : ℕ) {y p : ℝ} (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ twoPointThresholdUpperBound γ n_s S n y p := by
  rw [twoPointThresholdUpperBound_def]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  have hΓ : 0 ≤ cumDecay γ s := cumDecay_nonneg hγ s
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdiv : 0 ≤ (1 - (1 - p) ^ n_s s) / p :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p (by linarith))) hp0
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1p _)) hdiv

/-! ### Reduction to scale $p = \Theta(1 / n)$ -/

/-- Finite-$n$ competitive-ratio upper bound functional on the two-point instance with parameter
$y$ and per-stage acceptance probability $p \in [0, 1]$ (`proof_upper_final.tex`, Lemma 15). -/
noncomputable def twoPointCRBound (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y p : ℝ) : ℝ :=
  twoPointThresholdUpperBound γ n_s S n y p / twoPointProphetMax γ n_s S n y

theorem twoPointCRBound_def (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y p : ℝ) :
    twoPointCRBound γ n_s S n y p =
      twoPointThresholdUpperBound γ n_s S n y p / twoPointProphetMax γ n_s S n y := by
  rfl

/-- At $p = 0$, `twoPointCRBound` vanishes. -/
@[simp]
theorem twoPointCRBound_zero (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S n : ℕ) (y : ℝ) :
    twoPointCRBound γ n_s S n y 0 = 0 := by
  simp [twoPointCRBound_def]

/-- For $p \in [0, 1]$, the two-point threshold competitive ratio is bounded above by
`twoPointCRBound`. -/
theorem twoPointThresholdExpectedReward_div_le_twoPointCRBound {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S n : ℕ) {y p : ℝ} (hy : 0 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPointThresholdExpectedReward γ n_s S n y p / twoPointProphetMax γ n_s S n y ≤
      twoPointCRBound γ n_s S n y p :=
  div_le_div_of_nonneg_right
    (twoPointThresholdExpectedReward_le_upperBound hγ n_s S n hy hp0 hp1)
    (twoPointProphetMax_nonneg γ n_s S n hy)

/-- Upper bound on `twoPointThresholdUpperBound` using $(1 - p)^{N_s} \le 1$ and $(1 - (1 -
p)^{n_s}) / p \le n_s$ (`proof_upper_final.tex`, Case 1 of Lemma 15). -/
theorem twoPointThresholdUpperBound_le_linear {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S : ℕ) {n : ℕ} (hn : 0 < n) {y p : ℝ} (hy : 0 ≤ y)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    twoPointThresholdUpperBound γ n_s S n y p ≤
      (1 + y * ((n : ℝ) * p)) *
        ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s s : ℝ) / (n : ℝ)) := by
  have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [twoPointThresholdUpperBound_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hΓ : 0 ≤ cumDecay γ s := cumDecay_nonneg hγ s
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow1 : (1 - p) ^ cumPhaseLen n_s s ≤ 1 := pow_le_one₀ h1p (by linarith)
  have hbern := (bernoulli_bounds (le_of_lt hp0) hp1 (n_s s)).1
  have hdiv : (1 - (1 - p) ^ n_s s) / p ≤ (n_s s : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
  have hterm : 0 ≤ cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p := by positivity
  have hdiv0 : 0 ≤ (1 - (1 - p) ^ n_s s) / p :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p (by linarith))) (le_of_lt hp0)
  calc
    (cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p) * (1 - p) ^ cumPhaseLen n_s s *
        ((1 - (1 - p) ^ n_s s) / p)
      ≤ (cumDecay γ s / (n : ℝ) + cumDecay γ s * y * p) * 1 * (n_s s : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hterm) hdiv hdiv0 (by positivity)
    _ = (1 + y * ((n : ℝ) * p)) * (cumDecay γ s * ((n_s s : ℝ) / (n : ℝ))) := by field_simp

/-- Case 1 of the scale reduction lemma: if $x_k = N_k p_k \to 0$ with $p_k \in (0, 1]$, then
choosing $y_k = \sqrt{N_k} \in [1 / N_k, \sqrt{N_k}]$ forces the competitive-ratio upper bound
$\mathrm{CR}_{N_k}(p_k, \sqrt{N_k})$ to converge to $0$ (`proof_upper_final.tex`, Lemma 15(1)). -/
theorem tendsto_twoPointCRBound_zero_of_mul_tendsto_zero {γ lam : ℕ → ℝ} {S : ℕ}
    {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ twoPointCRBound γ (n_s k) S (N k) (Real.sqrt (N k)) (p k)) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun k ↦ (Real.sqrt (N k))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt ((N k : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hN)
    simpa [Real.sqrt_inv] using h1
  have hsum :
      Tendsto (fun k ↦ ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)))
        atTop (𝓝 (normEffectiveHorizon γ lam S)) := by
    rw [normEffectiveHorizon_def]
    exact tendsto_finsetSum (Finset.range S) fun s hs ↦
      tendsto_const_nhds.mul (hlam s (Finset.mem_range.mp hs))
  have hupper : Tendsto (fun k ↦ ((Real.sqrt (N k))⁻¹ + (N k : ℝ) * p k) *
        ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)))
      atTop (𝓝 0) := by simpa using (hsqrt_inv.add hxp).mul hsum
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with k
    have hy : 0 ≤ Real.sqrt (N k) := Real.sqrt_nonneg _
    exact div_nonneg
      (twoPointThresholdUpperBound_nonneg hγ (n_s k) S (N k) hy (le_of_lt (hp0 k)) (hp1 k))
      (twoPointProphetMax_nonneg γ (n_s k) S (N k) hy)
  · filter_upwards [hN.eventually_gt_atTop 0] with k hkN
    have hkN_nat : 0 < N k := Nat.cast_pos.mp hkN
    have hsqrt_pos : 0 < Real.sqrt (N k) := Real.sqrt_pos.mpr hkN
    have hnum0 := twoPointThresholdUpperBound_nonneg hγ (n_s k) S (N k) (le_of_lt hsqrt_pos)
      (le_of_lt (hp0 k)) (hp1 k)
    calc
      twoPointCRBound γ (n_s k) S (N k) (Real.sqrt (N k)) (p k)
        ≤ twoPointThresholdUpperBound γ (n_s k) S (N k) (Real.sqrt (N k)) (p k) /
            Real.sqrt (N k) :=
          div_le_div_of_nonneg_left hnum0 hsqrt_pos
            (le_twoPointProphetMax γ (n_s k) S (N k) (Real.sqrt (N k)))
      _ ≤ ((1 + Real.sqrt (N k) * ((N k : ℝ) * p k)) *
            ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ))) /
            Real.sqrt (N k) :=
          div_le_div_of_nonneg_right (twoPointThresholdUpperBound_le_linear hγ (n_s k) S hkN_nat
              (le_of_lt hsqrt_pos) (hp0 k) (hp1 k)) (le_of_lt hsqrt_pos)
      _ = ((Real.sqrt (N k))⁻¹ + (N k : ℝ) * p k) *
            ∑ s ∈ Finset.range S, cumDecay γ s * ((n_s k s : ℝ) / (N k : ℝ)) := by
          have hne : Real.sqrt (N k) ≠ 0 := ne_of_gt hsqrt_pos
          field_simp

/-- Upper bound on `twoPointThresholdUpperBound` at $y = 1 / n$ using $1 + p \le 2$, $(1 -
p)^{N_s} \le 1$, and $1 - (1 - p)^{n_s} \le 1$ (`proof_upper_final.tex`, Case 2 of Lemma 15). -/
theorem twoPointThresholdUpperBound_inv_le {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    twoPointThresholdUpperBound γ n_s S n (1 / (n : ℝ)) p ≤
      (2 * ∑ s ∈ Finset.range S, cumDecay γ s) / ((n : ℝ) * p) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [twoPointThresholdUpperBound_def]
  · have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [twoPointThresholdUpperBound_def, two_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hΓ : 0 ≤ cumDecay γ s := cumDecay_nonneg hγ s
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpow1 : (1 - p) ^ cumPhaseLen n_s s ≤ 1 := pow_le_one₀ h1p (by linarith)
    have hpow2 : 0 ≤ (1 - p) ^ n_s s := pow_nonneg h1p _
    have hpow2_le : (1 - p) ^ n_s s ≤ 1 := pow_le_one₀ h1p (by linarith)
    have hdiv : (1 - (1 - p) ^ n_s s) / p ≤ 1 / p :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hp0)
    have hdiv0 : 0 ≤ (1 - (1 - p) ^ n_s s) / p :=
      div_nonneg (sub_nonneg.mpr hpow2_le) (le_of_lt hp0)
    have hcoeff : cumDecay γ s / (n : ℝ) + cumDecay γ s * (1 / (n : ℝ)) * p ≤
        (cumDecay γ s + cumDecay γ s) / (n : ℝ) := by
      have h1 : cumDecay γ s * (1 / (n : ℝ)) * p ≤ cumDecay γ s / (n : ℝ) := by
        calc
          cumDecay γ s * (1 / (n : ℝ)) * p ≤ cumDecay γ s * (1 / (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hp1 (by positivity)
          _ = cumDecay γ s / (n : ℝ) := by ring
      rw [add_div]
      linarith
    calc
      (cumDecay γ s / (n : ℝ) + cumDecay γ s * (1 / (n : ℝ)) * p) *
          (1 - p) ^ cumPhaseLen n_s s * ((1 - (1 - p) ^ n_s s) / p)
        ≤ ((cumDecay γ s + cumDecay γ s) / (n : ℝ)) * 1 * (1 / p) :=
          mul_le_mul (mul_le_mul hcoeff hpow1 (pow_nonneg h1p _) (by positivity))
            hdiv hdiv0 (by positivity)
      _ = (cumDecay γ s + cumDecay γ s) / ((n : ℝ) * p) := by ring

/-- Case 2 of the scale reduction lemma: if $x_k = N_k p_k \to \infty$ with $p_k \in (0, 1]$,
then choosing $y_k = 1 / N_k \in [1 / N_k, \sqrt{N_k}]$ forces the competitive-ratio upper bound
$\mathrm{CR}_{N_k}(p_k, 1 / N_k)$ to converge to $0$ (`proof_upper_final.tex`, Lemma 15(2)). -/
theorem tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop {γ lam : ℕ → ℝ} {S : ℕ}
    {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ}
    (hS : 0 < S) (hγ : ∀ t, 0 ≤ γ t) (hlam_pos : ∀ s < S, 0 < lam s)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop atTop) :
    Tendsto (fun k ↦ twoPointCRBound γ (n_s k) S (N k) (1 / (N k : ℝ)) (p k)) atTop (𝓝 0) := by
  have hCS : 0 < normEffectiveHorizon γ lam S := normEffectiveHorizon_pos hS hγ hlam_pos
  have hy0 : ∀ k, 0 ≤ 1 / (N k : ℝ) := fun _ ↦ by positivity
  have hNinv : Tendsto (fun k ↦ (N k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hy_lim : Tendsto (fun k ↦ 1 / (N k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using hNinv
  have hyN : Tendsto (fun k ↦ (1 / (N k : ℝ)) / (N k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hy_lim.mul hNinv
  have hM : Tendsto (fun k ↦ twoPointProphetMax γ (n_s k) S (N k) (1 / (N k : ℝ)))
      atTop (𝓝 (normEffectiveHorizon γ lam S)) := by
    simpa using (tendsto_twoPointProphetMax_sub hγ hN hlam hy0 hyN).add hy_lim
  have hnum_upper :
      Tendsto (fun k ↦ (2 * ∑ s ∈ Finset.range S, cumDecay γ s) / ((N k : ℝ) * p k))
        atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ (2 * ∑ s ∈ Finset.range S, cumDecay γ s) * ((N k : ℝ) * p k)⁻¹)
        atTop (𝓝 ((2 * ∑ s ∈ Finset.range S, cumDecay γ s) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hxp)
    simpa only [div_eq_mul_inv, mul_zero] using this
  have hquot : Tendsto (fun k ↦ ((2 * ∑ s ∈ Finset.range S, cumDecay γ s) / ((N k : ℝ) * p k)) /
        twoPointProphetMax γ (n_s k) S (N k) (1 / (N k : ℝ))) atTop (𝓝 0) := by
    rw [← zero_div (normEffectiveHorizon γ lam S)]
    exact hnum_upper.div hM (ne_of_gt hCS)
  refine squeeze_zero' ?_ ?_ hquot
  · filter_upwards with k
    exact div_nonneg (twoPointThresholdUpperBound_nonneg hγ (n_s k) S (N k) (hy0 k)
        (le_of_lt (hp0 k)) (hp1 k))
      (twoPointProphetMax_nonneg γ (n_s k) S (N k) (hy0 k))
  · filter_upwards with k
    exact div_le_div_of_nonneg_right
      (twoPointThresholdUpperBound_inv_le hγ (n_s k) S (N k) (hp0 k) (hp1 k))
      (twoPointProphetMax_nonneg γ (n_s k) S (N k) (hy0 k))

end Papers.arxiv_2606_30118
