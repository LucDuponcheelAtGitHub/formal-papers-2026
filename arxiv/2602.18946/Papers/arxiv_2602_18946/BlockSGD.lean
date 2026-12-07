module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sacchit Kale, Piyushi Manupriya, Pierre
   Marion, Francis Bach, Anant Raj, "Exponential Convergence of (Stochastic) Gradient Descent
   for Separable Logistic Regression", arXiv:2602.18946 (v2), https://arxiv.org/abs/2602.18946v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18946.Preliminaries
public import Papers.arxiv_2602_18946.StochasticSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic.Positivity

/-!
# Block Adaptive SGD and Anytime Convergence

Formalization of Section 3.4 and Appendix A.3 of
`arXiv:2602.18946v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the Block Adaptive SGD doubling-trick schedule,
post-activation hitting time `\tau`, stopped-process drift and conditional telescoping bounds,
and anytime convergence guarantees (Theorem 3.5 parts (i)--(iii)).

## Main declarations

* `Papers.arxiv_2602_18946.blockEps`, `Papers.arxiv_2602_18946.blockLen`,
  `Papers.arxiv_2602_18946.blockStart`, `Papers.arxiv_2602_18946.blockOfIter`,
  `Papers.arxiv_2602_18946.activatedBlock`: halving tolerance schedule `\varepsilon_k`, block
  lengths `N_k`, cumulative block start indices `s_k`, iteration-to-block map, and activated
  block index `k_\varepsilon`.
* `Papers.arxiv_2602_18946.blockSgdEta`, `Papers.arxiv_2602_18946.blockSgdIterate`,
  `Papers.arxiv_2602_18946.blockSgdTau`, `Papers.arxiv_2602_18946.adapted_blockSgdIterate`,
  `Papers.arxiv_2602_18946.norm_blockSgdIterate_le`,
  `Papers.arxiv_2602_18946.isStoppingTime_blockSgdTau`: Block Adaptive SGD step-size,
  iterates, and post-activation hitting time with adaptedness, norm growth, and stopping-time
  properties.
* `Papers.arxiv_2602_18946.block_sgd_stopped_drift`,
  `Papers.arxiv_2602_18946.block_sgd_cond_expected_steps_le`,
  `Papers.arxiv_2602_18946.block_sgd_cond_expected_hitting_sharp`,
  `Papers.arxiv_2602_18946.block_sgd_cond_expected_hitting_le`,
  `Papers.arxiv_2602_18946.block_sgd_expected_hitting_sharp`: stopped-process drift and sharp
  conditional and unconditional expected hitting-time bounds inside the activated block.
* `Papers.arxiv_2602_18946.block_sgd_prob_bound`,
  `Papers.arxiv_2602_18946.block_sgd_prob_bound_inf'`,
  `Papers.arxiv_2602_18946.block_sgd_cond_expected_hitting`,
  `Papers.arxiv_2602_18946.block_sgd_expected_hitting`,
  `Papers.arxiv_2602_18946.block_sgd_total_complexity`: anytime high-probability, expected
  hitting-time, and total iteration complexity bounds.

## Source correspondence

From `main.tex` (`arXiv:2602.18946v2`):
* Eq. (15) (`main.tex:535-544`): `blockEps`, `blockLen`, `blockStart`, `blockOfIter`,
  `activatedBlock`, `blockSgdEta`, `blockSgdIterate`, `blockSgdTau`, `adapted_blockSgdIterate`,
  `norm_blockSgdIterate_le`, `isStoppingTime_blockSgdTau`.
* Theorem 3.5 (`main.tex:557-593`) (i): `block_sgd_prob_bound`, `block_sgd_prob_bound_inf'`.
* Theorem 3.5 (`main.tex:557-593`) (ii): `block_sgd_stopped_drift`,
  `block_sgd_cond_expected_steps_le`, `block_sgd_cond_expected_hitting_sharp`,
  `block_sgd_cond_expected_hitting_le`, `block_sgd_cond_expected_hitting`,
  `block_sgd_expected_hitting_sharp`, `block_sgd_expected_hitting`.
* Theorem 3.5 (`main.tex:557-593`) (iii): `block_sgd_total_complexity`.

## Formalization Notes

* Explicit domain guard `0 < n` makes explicit the paper's implicit `n \ge 1` dataset convention.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2602_18946

/-! ### Block Schedule, Lengths, Start Indices, and Activated Block -/

/-- Block tolerance level `\varepsilon_k = \varepsilon_0 / 2^k`. -/
@[nolint defsWithUnderscore]
def blockEps (ε₀ : ℝ) (k : ℕ) : ℝ := ε₀ / (2 : ℝ) ^ k
/-- Unfolding equation for the block tolerance `blockEps`. -/
theorem blockEps_def (ε₀ : ℝ) (k : ℕ) : blockEps ε₀ k = ε₀ / (2 : ℝ) ^ k := by
  unfold blockEps; rfl
/-- At block `0`, the block tolerance equals `\varepsilon_0`. -/
@[simp] theorem blockEps_zero (ε₀ : ℝ) : blockEps ε₀ 0 = ε₀ := by simp [blockEps_def]
/-- Each successive block halves the tolerance: `\varepsilon_{k+1} = \varepsilon_k / 2`. -/
@[simp] theorem blockEps_succ (ε₀ : ℝ) (k : ℕ) : blockEps ε₀ (k + 1) = blockEps ε₀ k / 2 := by
  rw [blockEps_def, blockEps_def, pow_succ]; ring
/-- The block tolerance `blockEps ε₀ k` is positive when `ε₀ > 0`. -/
theorem blockEps_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ) : 0 < blockEps ε₀ k := by
  rw [blockEps_def]; positivity
/-- The block tolerance `blockEps ε₀ k` is nonnegative when `ε₀ ≥ 0`. -/
theorem blockEps_nonneg {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (k : ℕ) : 0 ≤ blockEps ε₀ k := by
  rw [blockEps_def]; positivity
/-- The block tolerance schedule `blockEps ε₀` is antitone for `ε₀ ≥ 0`. -/
theorem blockEps_antitone {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : Antitone (blockEps ε₀) := fun _ _ h ↦ by
  rw [blockEps_def, blockEps_def]
  exact div_le_div_of_nonneg_left hε₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)
/-- Every block tolerance satisfies `\varepsilon_k \le \varepsilon_0` for `ε₀ ≥ 0`. -/
theorem blockEps_le_self {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (k : ℕ) : blockEps ε₀ k ≤ ε₀ := by
  simpa [blockEps_zero] using blockEps_antitone hε₀ (Nat.zero_le k)
/-- For every `\varepsilon > 0`, some block `k` satisfies `\varepsilon_k \le \varepsilon`. -/
theorem exists_blockEps_le (ε₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, blockEps ε₀ k ≤ ε := by
  by_cases hε₀ : 0 ≤ ε₀
  · obtain ⟨k, hk⟩ := exists_nat_gt (ε₀ / ε)
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    refine ⟨k, ?_⟩; rw [blockEps_def]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [(div_lt_iff₀ hε).1 (hk.trans hpow)])
  · exact ⟨0, by rw [blockEps_zero]; linarith⟩

/-- Length of block `k`:
`N_k = \lceil (4n / (\delta \gamma^2)) \ln^2(8n / (\delta \varepsilon_k)) \rceil`. -/
@[nolint defsWithUnderscore]
def blockLen (n : ℕ) (γ δ ε₀ : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((4 * (n : ℝ)) / (δ * γ ^ 2) *
    Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) ^ 2)
/-- Unfolding equation for the block length `blockLen`. -/
theorem blockLen_def (n : ℕ) (γ δ ε₀ : ℝ) (k : ℕ) :
    blockLen n γ δ ε₀ k = Nat.ceil ((4 * (n : ℝ)) / (δ * γ ^ 2) *
      Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) ^ 2) := by unfold blockLen; rfl
private lemma one_lt_log_eight_div {n : ℕ} (hn : 0 < n) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (k : ℕ) :
    1 < Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) := by
  have hden : δ * blockEps ε₀ k ≤ 1 := by
    nlinarith [(blockEps_le_self hε₀0.le k).trans hε₀1, blockEps_pos hε₀0 k]
  have hgt8 : (8 : ℝ) ≤ (8 * (n : ℝ)) / (δ * blockEps ε₀ k) :=
    (le_div_iff₀ (mul_pos hδ0 (blockEps_pos hε₀0 k))).2
      (by nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)])
  exact ((Real.lt_log_iff_exp_lt (by norm_num)).2
    (lt_trans Real.exp_one_lt_d9 (by norm_num))).trans_le (Real.log_le_log (by norm_num) hgt8)
/-- Every block length `blockLen n γ δ ε₀ k` is strictly positive. -/
theorem blockLen_pos {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (k : ℕ) :
    0 < blockLen n γ δ ε₀ k := by
  rw [blockLen_def, Nat.ceil_pos]
  have hlog := lt_trans zero_lt_one (one_lt_log_eight_div hn hδ0 hδ1 hε₀0 hε₀1 k)
  have hγ2 := sq_pos_of_ne_zero hγ; positivity
/-- The block length schedule `blockLen n γ δ ε₀` is monotone in the block index. -/
theorem blockLen_mono {n : ℕ} (hn : 0 < n) (γ : ℝ) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) :
    Monotone (blockLen n γ δ ε₀) := fun a b hab ↦ by
  rw [blockLen_def, blockLen_def]
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_lt_one.trans (one_lt_log_eight_div hn hδ0 hδ1 hε₀0 hε₀1 a)).le
    (Real.log_le_log (div_pos (by positivity) (mul_pos hδ0 (blockEps_pos hε₀0 a)))
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ0 (blockEps_pos hε₀0 b))
        (mul_le_mul_of_nonneg_left (blockEps_antitone hε₀0.le hab) hδ0.le))) 2) (by positivity))

/-- Cumulative iteration index `s_k` at block `k` start: `s_0 = 0`, `s_{k+1} = s_k + N_k`. -/
@[nolint defsWithUnderscore]
def blockStart (n : ℕ) (γ δ ε₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart n γ δ ε₀ k + blockLen n γ δ ε₀ k
/-- Block `0` starts at iteration `0`. -/
@[simp] theorem blockStart_zero (n : ℕ) (γ δ ε₀ : ℝ) :
    blockStart n γ δ ε₀ 0 = 0 := by unfold blockStart; rfl
/-- Recursion for cumulative block start indices: `s_{k+1} = s_k + N_k`. -/
@[simp] theorem blockStart_succ (n : ℕ) (γ δ ε₀ : ℝ) (k : ℕ) :
    blockStart n γ δ ε₀ (k + 1) = blockStart n γ δ ε₀ k + blockLen n γ δ ε₀ k := by
  conv_lhs => unfold blockStart
/-- Cumulative block start `s_k` equals the sum of the first `k` block lengths. -/
theorem blockStart_eq_sum (n : ℕ) (γ δ ε₀ : ℝ) (k : ℕ) :
    blockStart n γ δ ε₀ k = ∑ j ∈ Finset.range k, blockLen n γ δ ε₀ j := by
  induction k with | zero => simp | succ k ih => rw [blockStart_succ, Finset.sum_range_succ, ih]
/-- The cumulative block start sequence `blockStart n γ δ ε₀` is monotone. -/
theorem blockStart_mono (n : ℕ) (γ δ ε₀ : ℝ) : Monotone (blockStart n γ δ ε₀) := fun _ _ h ↦ by
  rw [blockStart_eq_sum, blockStart_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
/-- The cumulative block start sequence `blockStart n γ δ ε₀` is strictly monotone. -/
theorem blockStart_strictMono {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) :
    StrictMono (blockStart n γ δ ε₀) := strictMono_nat_of_lt_succ fun k ↦
  Nat.lt_add_of_pos_right (blockLen_pos hn hγ hδ0 hδ1 hε₀0 hε₀1 k)
/-- The `k`-th cumulative block start satisfies `k \le s_k`. -/
theorem le_blockStart {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (k : ℕ) :
    k ≤ blockStart n γ δ ε₀ k := (blockStart_strictMono hn hγ hδ0 hδ1 hε₀0 hε₀1).id_le k
/-- Cumulative iterations through block `k` satisfy `s_{k+1} \le (k + 1) N_k`. -/
theorem blockStart_le_mul_blockLen {n : ℕ} (hn : 0 < n) (γ : ℝ) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (k : ℕ) :
    blockStart n γ δ ε₀ (k + 1) ≤ (k + 1) * blockLen n γ δ ε₀ k := by
  rw [blockStart_eq_sum]
  exact (Finset.sum_le_sum fun j hj ↦ blockLen_mono hn γ hδ0 hδ1 hε₀0 hε₀1
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans_eq (by simp [Finset.sum_const])

/-- Block index `k` containing iteration `t` (`s_k ≤ t < s_{k+1}`). -/
@[nolint defsWithUnderscore]
def blockOfIter (n : ℕ) (γ δ ε₀ : ℝ) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, t < blockStart n γ δ ε₀ (k + 1) then Nat.find h else 0
/-- Iteration `t` lies in the half-open interval `[s_{k(t)}, s_{k(t)+1})`. -/
theorem blockOfIter_spec_of_pos {n : ℕ} {γ δ ε₀ : ℝ}
    (hpos : ∀ k, 0 < blockLen n γ δ ε₀ k) (t : ℕ) :
    blockStart n γ δ ε₀ (blockOfIter n γ δ ε₀ t) ≤ t ∧
      t < blockStart n γ δ ε₀ (blockOfIter n γ δ ε₀ t + 1) := by
  classical
  have hle : ∀ k : ℕ, k ≤ blockStart n γ δ ε₀ k := Nat.rec (by simp)
    (fun k ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (hpos k))))
  have hex : ∃ k : ℕ, t < blockStart n γ δ ε₀ (k + 1) :=
    ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (hle (t + 1))⟩
  rw [show blockOfIter n γ δ ε₀ t = Nat.find hex by unfold blockOfIter; split_ifs; rfl]
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simp
  | succ m => exact not_lt.1 (Nat.find_min hex (m := m) (by rw [h]; exact Nat.lt_succ_self m))
/-- Characterization of `blockOfIter n γ δ ε₀ t = k` by `s_k \le t < s_{k+1}`. -/
theorem blockOfIter_eq_iff_of_pos {n : ℕ} {γ δ ε₀ : ℝ}
    (hpos : ∀ k, 0 < blockLen n γ δ ε₀ k) (t k : ℕ) :
    blockOfIter n γ δ ε₀ t = k ↔
      blockStart n γ δ ε₀ k ≤ t ∧ t < blockStart n γ δ ε₀ (k + 1) := by
  have hstrict : StrictMono (blockStart n γ δ ε₀) :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_add_of_pos_right (hpos m)
  refine ⟨fun h ↦ h ▸ blockOfIter_spec_of_pos hpos t, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  obtain ⟨hb1, hb2⟩ := blockOfIter_spec_of_pos hpos t
  rcases lt_trichotomy (blockOfIter n γ δ ε₀ t) k with hlt | heq | hgt
  · exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hb2 (hstrict.monotone hlt)) hk1) (lt_irrefl t)
  · exact heq
  · exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hk2 (hstrict.monotone hgt)) hb1) (lt_irrefl t)
/-- If `s_k \le t < s_{k+1}`, then `blockOfIter n γ δ ε₀ t = k`. -/
theorem blockOfIter_eq_of_mem {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≠ 0) {δ ε₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {t k : ℕ}
    (h1 : blockStart n γ δ ε₀ k ≤ t) (h2 : t < blockStart n γ δ ε₀ (k + 1)) :
    blockOfIter n γ δ ε₀ t = k :=
  (blockOfIter_eq_iff_of_pos (blockLen_pos hn hγ hδ0 hδ1 hε₀0 hε₀1) t k).2 ⟨h1, h2⟩

/-- Activated block index `k_\varepsilon = \min\{k : \varepsilon_k \le \varepsilon\}`. -/
@[nolint defsWithUnderscore]
def activatedBlock (ε₀ ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, blockEps ε₀ k ≤ ε then Nat.find h else 0
private lemma activatedBlock_eq_find {ε₀ ε : ℝ} (hε : 0 < ε) :
    activatedBlock ε₀ ε = Nat.find (exists_blockEps_le ε₀ hε) := by
  classical
  unfold activatedBlock; split_ifs with h <;> [rfl; exact absurd (exists_blockEps_le ε₀ hε) h]
/-- The activated block tolerance satisfies `\varepsilon_{k_\varepsilon} \le \varepsilon`. -/
theorem blockEps_activatedBlock_le (ε₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    blockEps ε₀ (activatedBlock ε₀ ε) ≤ ε := by
  rw [activatedBlock_eq_find hε]; exact Nat.find_spec (exists_blockEps_le ε₀ hε)
/-- Minimality of the activated block gives `\varepsilon / 2 < \varepsilon_{k_\varepsilon}`. -/
theorem half_lt_blockEps_activatedBlock {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) :
    ε / 2 < blockEps ε₀ (activatedBlock ε₀ ε) := by
  rw [activatedBlock_eq_find hε0]
  cases hk : Nat.find (exists_blockEps_le ε₀ hε0) with
  | zero => rw [blockEps_zero]; linarith
  | succ m =>
      rw [blockEps_succ]
      linarith [not_le.1 (Nat.find_min (exists_blockEps_le ε₀ hε0) (m := m)
        (by rw [hk]; exact Nat.lt_succ_self m))]
/-- When `k_\varepsilon > 0`, minimality gives
`2^{k_\varepsilon - 1} < \varepsilon_0 / \varepsilon`. -/
theorem activatedBlock_pos_bound {ε₀ ε : ℝ} (hε0 : 0 < ε) (hk : 0 < activatedBlock ε₀ ε) :
    (2 : ℝ) ^ (activatedBlock ε₀ ε - 1) < ε₀ / ε := by
  have hlt_find : activatedBlock ε₀ ε - 1 < Nat.find (exists_blockEps_le ε₀ hε0) := by
    rw [← activatedBlock_eq_find (ε₀ := ε₀) hε0]; exact Nat.sub_lt hk zero_lt_one
  have hgt : ε < blockEps ε₀ (activatedBlock ε₀ ε - 1) :=
    not_le.1 (Nat.find_min (exists_blockEps_le ε₀ hε0) hlt_find)
  rw [blockEps_def, lt_div_iff₀ (by positivity)] at hgt
  exact (lt_div_iff₀ hε0).2 (by simpa [mul_comm] using hgt)

/-! ### Block Adaptive SGD Step-Size, Iterates, and Hitting Time -/

/-- Adaptive step-size `\eta_t = \min\{1/\varepsilon_k, 1/\mathcal{L}_i(w)\}`. -/
@[nolint defsWithUnderscore]
def blockSgdEta {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (γ δ ε₀ : ℝ) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (blockEps ε₀ (blockOfIter n γ δ ε₀ t))⁻¹ (sampleLoss (x i) (y i) w)⁻¹
/-- Unfolding equation for the Block Adaptive SGD step-size `blockSgdEta`. -/
theorem blockSgdEta_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (γ δ ε₀ : ℝ) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    blockSgdEta x y γ δ ε₀ t i w =
      min (blockEps ε₀ (blockOfIter n γ δ ε₀ t))⁻¹ (sampleLoss (x i) (y i) w)⁻¹ := by
  unfold blockSgdEta; rfl
/-- The Block Adaptive SGD step-size `blockSgdEta` is nonnegative when `ε₀ ≥ 0`. -/
theorem blockSgdEta_nonneg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (γ δ : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ blockSgdEta x y γ δ ε₀ t i w :=
  (blockSgdEta_def x y γ δ ε₀ t i w).symm ▸
    le_min (inv_nonneg.2 (blockEps_nonneg hε₀ _)) (inv_nonneg.2 (sampleLoss_nonneg _ _ _))
/-- The Block Adaptive SGD step-size `blockSgdEta` is strictly positive when `ε₀ > 0`. -/
theorem blockSgdEta_pos {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (γ δ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    0 < blockSgdEta x y γ δ ε₀ t i w :=
  (blockSgdEta_def x y γ δ ε₀ t i w).symm ▸
    lt_min (inv_pos.2 (blockEps_pos hε₀ _)) (inv_pos.2 (sampleLoss_pos _ _ _))
/-- The Block Adaptive SGD step-size is capped by the inverse current block tolerance. -/
theorem blockSgdEta_le_inv_blockEps {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ : ℝ) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    blockSgdEta x y γ δ ε₀ t i w ≤ (blockEps ε₀ (blockOfIter n γ δ ε₀ t))⁻¹ :=
  (blockSgdEta_def x y γ δ ε₀ t i w).symm ▸ min_le_left _ _
/-- The Block Adaptive SGD step-size is capped by the inverse sample loss. -/
theorem blockSgdEta_le_inv_sampleLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ : ℝ) (t : ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    blockSgdEta x y γ δ ε₀ t i w ≤ (sampleLoss (x i) (y i) w)⁻¹ :=
  (blockSgdEta_def x y γ δ ε₀ t i w).symm ▸ min_le_right _ _

/-- Block Adaptive SGD iterate process starting at `w_0 = 0`:
`w_{t+1} = w_t - \eta_t \nabla \mathcal{L}_{i_t}(w_t)`. -/
@[nolint defsWithUnderscore]
def blockSgdIterate {n d : ℕ} {Ω : Type*} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ : ℝ) (idx : ℕ → Ω → Fin n) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | t + 1, ω =>
      let wt := blockSgdIterate x y γ δ ε₀ idx t ω; let i := idx t ω
      wt - blockSgdEta x y γ δ ε₀ t i wt • sampleLossGrad (x i) (y i) wt
/-- Block Adaptive SGD initializes at `w_0 = 0`. -/
@[simp] theorem blockSgdIterate_zero {n d : ℕ} {Ω : Type*}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ : ℝ)
    (idx : ℕ → Ω → Fin n) (ω : Ω) :
    blockSgdIterate x y γ δ ε₀ idx 0 ω = 0 := by unfold blockSgdIterate; rfl
/-- One-step recurrence for the Block Adaptive SGD iterate `w_{t+1}`. -/
@[simp] theorem blockSgdIterate_succ {n d : ℕ} {Ω : Type*}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ : ℝ)
    (idx : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    blockSgdIterate x y γ δ ε₀ idx (t + 1) ω = blockSgdIterate x y γ δ ε₀ idx t ω -
      blockSgdEta x y γ δ ε₀ t (idx t ω) (blockSgdIterate x y γ δ ε₀ idx t ω) •
        sampleLossGrad (x (idx t ω)) (y (idx t ω)) (blockSgdIterate x y γ δ ε₀ idx t ω) := by
  conv_lhs => unfold blockSgdIterate

/-- Post-activation hitting time
`\tau = \inf\{t \ge s_{k_\varepsilon} : \mathcal{L}(w_t) \le \bar\varepsilon\}`. -/
@[nolint defsWithUnderscore]
def blockSgdTau {n d : ℕ} {Ω : Type*} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ) (idx : ℕ → Ω → Fin n) : Ω → WithTop ℕ :=
  hittingAfter (blockSgdIterate x y γ δ ε₀ idx)
    {v : EuclideanSpace ℝ (Fin d) | logisticLoss x y v ≤ blockEps ε₀ (activatedBlock ε₀ ε)}
    (blockStart n γ δ ε₀ (activatedBlock ε₀ ε))
/-- The post-activation hitting time satisfies `s_{k_\varepsilon} \le \tau`. -/
theorem le_blockSgdTau {n d : ℕ} {Ω : Type*} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ) (idx : ℕ → Ω → Fin n) (ω : Ω) :
    (blockStart n γ δ ε₀ (activatedBlock ε₀ ε) : WithTop ℕ) ≤ blockSgdTau x y γ δ ε₀ ε idx ω :=
  le_hittingAfter ω
/-- Characterization of `\tau \le t` as achieving loss `\le \bar\varepsilon` on
`[s_{k_\varepsilon}, t]`. -/
theorem blockSgdTau_le_iff {n d : ℕ} {Ω : Type*} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ) (idx : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    blockSgdTau x y γ δ ε₀ ε idx ω ≤ (t : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc (blockStart n γ δ ε₀ (activatedBlock ε₀ ε)) t,
        logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx j ω) ≤
          blockEps ε₀ (activatedBlock ε₀ ε) := hittingAfter_le_iff
/-- Characterization of `\tau < t` as achieving loss `\le \bar\varepsilon` on
`[s_{k_\varepsilon}, t)`. -/
theorem blockSgdTau_lt_iff {n d : ℕ} {Ω : Type*} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ) (idx : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    blockSgdTau x y γ δ ε₀ ε idx ω < (t : WithTop ℕ) ↔
      ∃ j ∈ Set.Ico (blockStart n γ δ ε₀ (activatedBlock ε₀ ε)) t,
        logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx j ω) ≤
          blockEps ε₀ (activatedBlock ε₀ ε) := hittingAfter_lt_iff
/-- Prior to `\tau` after activation (`s_{k_\varepsilon} \le t < \tau`), the logistic loss
strictly exceeds `\bar\varepsilon`. -/
theorem blockEps_lt_logisticLoss_of_lt_blockSgdTau {n d : ℕ} {Ω : Type*}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ)
    (idx : ℕ → Ω → Fin n) {t : ℕ} {ω : Ω}
    (hst : blockStart n γ δ ε₀ (activatedBlock ε₀ ε) ≤ t)
    (ht : (t : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω) :
    blockEps ε₀ (activatedBlock ε₀ ε) < logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω) :=
  by simpa using notMem_of_lt_hittingAfter ht hst

/-! ### Adaptedness, Norm Bound, and Stopping-Time Measurability -/

private lemma measurable_eval_idx_sub {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] {n : ℕ} {idx : Ω → Fin n} (hidx : Measurable[m] idx)
    {F : Ω → Fin n → β} (hF : ∀ j, Measurable[m] (fun ω ↦ F ω j)) :
    Measurable[m] (fun ω ↦ F ω (idx ω)) := by
  intro s hs
  rw [show (fun ω ↦ F ω (idx ω)) ⁻¹' s =
      ⋃ j : Fin n, ({ω | idx ω = j} ∩ (fun ω ↦ F ω j) ⁻¹' s) by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩]
  exact @MeasurableSet.iUnion _ _ m _ _ fun j ↦
    @MeasurableSet.inter _ m _ _ (hidx (measurableSet_singleton j)) (hF j hs)

/-- The Block Adaptive SGD iterate sequence is adapted to `shiftedFiltration idx hidx`. -/
theorem adapted_blockSgdIterate {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ : ℝ)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) :
    Adapted (shiftedFiltration idx hidx) (blockSgdIterate x y γ δ ε₀ idx) := by
  let ℱ := shiftedFiltration idx hidx; intro t
  induction t with
  | zero => exact (measurable_const : Measurable[ℱ 0] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))))
  | succ t ih =>
      have hw_meas := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hidx_meas := shiftedFiltration_apply_le idx hidx (Nat.lt_succ_self t)
      let F : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d) :=
        fun w j ↦ w - blockSgdEta x y γ δ ε₀ t j w • sampleLossGrad (x j) (y j) w
      have hF_cont : ∀ j : Fin n, Continuous (fun w ↦ F w j) := fun j ↦
        continuous_id.sub (((continuous_const.min ((continuous_sampleLoss (x j) (y j)).inv₀
          fun w ↦ (sampleLoss_pos (x j) (y j) w).ne')).congr fun w ↦
            (blockSgdEta_def x y γ δ ε₀ t j w).symm).smul (continuous_sampleLossGrad (x j) (y j)))
      rw [show blockSgdIterate x y γ δ ε₀ idx (t + 1) =
          fun ω ↦ F (blockSgdIterate x y γ δ ε₀ idx t ω) (idx t ω) by ext ω; simp [F]]
      exact measurable_eval_idx_sub hidx_meas fun j ↦ (hF_cont j).measurable.comp hw_meas

/-- Uniform pathwise norm growth bound `‖w_t‖ \le t` for Block Adaptive SGD iterates. -/
theorem norm_blockSgdIterate_le {n d : ℕ} {Ω : Type*}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (γ δ : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (idx : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    ‖blockSgdIterate x y γ δ ε₀ idx t ω‖ ≤ (t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [blockSgdIterate_succ, Nat.cast_succ]
      let wt := blockSgdIterate x y γ δ ε₀ idx t ω; let i := idx t ω
      have hL_pos := sampleLoss_pos (x i) (y i) wt
      refine (norm_sub_le _ _).trans (add_le_add ih ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (blockSgdEta_nonneg x y γ δ hε₀ t i wt)]
      exact (mul_le_mul (blockSgdEta_le_inv_sampleLoss x y γ δ ε₀ t i wt)
        (norm_sampleLossGrad_le_sampleLoss (hy i) (hx i) wt) (norm_nonneg _)
        (inv_nonneg.2 hL_pos.le)).trans_eq (inv_mul_cancel₀ hL_pos.ne')

/-- The post-activation hitting time `blockSgdTau` is a stopping time for `shiftedFiltration`. -/
theorem isStoppingTime_blockSgdTau {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) :
    IsStoppingTime (shiftedFiltration idx hidx) (blockSgdTau x y γ δ ε₀ ε idx) :=
  (adapted_blockSgdIterate x y γ δ ε₀ idx hidx).isStoppingTime_hittingAfter
    (isClosed_le (continuous_logisticLoss x y) continuous_const).measurableSet

/-! ### Pathwise Inequality, Comparator Bounds, and Pre-Activation Growth -/

private lemma block_sgd_pathwise_step {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ 1) {η : ℝ} (hη0 : 0 ≤ η)
    (w u : EuclideanSpace ℝ (Fin d)) (hη_le : η ≤ (sampleLoss x y w)⁻¹) :
    ‖(w - η • sampleLossGrad x y w) - u‖ ^ 2 ≤
      ‖w - u‖ ^ 2 - η * sampleLoss x y w + 2 * η * sampleLoss x y u := by
  let g := sampleLossGrad x y w; let L := sampleLoss x y w
  have hL_pos : 0 < L := sampleLoss_pos x y w
  have hexp : ‖(w - u) - η • g‖ ^ 2 =
      ‖w - u‖ ^ 2 - 2 * η * ⟪g, w - u⟫ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (w - u) g, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hη0, mul_pow]; ring
  have hconv : L - sampleLoss x y u ≤ ⟪g, w - u⟫ := by
    linarith [sampleLoss_add_inner_le x y w u, show ⟪g, w - u⟫ = -⟪g, u - w⟫ by
      rw [← neg_sub u w, inner_neg_right]]
  have hgrad : ‖g‖ ^ 2 ≤ L ^ 2 := by
    have := norm_sampleLossGrad_le_sampleLoss hy hx w; nlinarith [norm_nonneg g]
  have hηL : η * L ≤ 1 :=
    (mul_le_mul_of_nonneg_right hη_le hL_pos.le).trans_eq (inv_mul_cancel₀ hL_pos.ne')
  have hquad : η ^ 2 * ‖g‖ ^ 2 ≤ η * L := by
    have h1 := (mul_le_mul_of_nonneg_left hgrad (sq_nonneg η)).trans_eq
      (by ring : η ^ 2 * L ^ 2 = (η * L) ^ 2)
    nlinarith [mul_nonneg hη0 hL_pos.le]
  rw [show (w - η • g) - u = (w - u) - η • g by abel, hexp]
  nlinarith [mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * η)]

private lemma sampleLoss_scaled_wStar_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ)
    {δ εBar : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < εBar) (hε1 : εBar < 1) :
    let u : EuclideanSpace ℝ (Fin d) := (Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ) • wStar
    (∀ i : Fin n, sampleLoss (x i) (y i) u ≤ δ * εBar / (8 * (n : ℝ))) ∧
      ‖u‖ ^ 2 = Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 / γ ^ 2 := by
  intro u; obtain ⟨hγ, hwNorm, _, hmargin, _⟩ := (isLinearlySeparableWith_iff x y wStar γ).1 hsep
  have harg_gt : 8 < (8 * (n : ℝ)) / (δ * εBar) := by
    rw [lt_div_iff₀ (mul_pos hδ0 hε0)]; nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  have hlog_pos : 0 < Real.log ((8 * (n : ℝ)) / (δ * εBar)) := Real.log_pos (by linarith)
  have hcoef : 0 ≤ Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ := div_nonneg hlog_pos.le hγ.le
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmarg_u : Real.log ((8 * (n : ℝ)) / (δ * εBar)) ≤ y i * ⟪x i, u⟫ := by
      have h1 := mul_le_mul_of_nonneg_left (hmargin i) hcoef
      rwa [show Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ * γ =
          Real.log ((8 * (n : ℝ)) / (δ * εBar)) by field_simp [hγ.ne'],
        show Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ * (y i * ⟪x i, wStar⟫) =
          y i * ⟪x i, u⟫ by dsimp only [u]; rw [inner_smul_right]; ring] at h1
    have hexp_le :
        Real.exp (-y i * ⟪x i, u⟫) ≤ Real.exp (-Real.log ((8 * (n : ℝ)) / (δ * εBar))) :=
      Real.exp_le_exp.2 (by linarith)
    exact (sampleLoss_le_exp (x i) (y i) u).trans
      (hexp_le.trans_eq (by rw [Real.exp_neg, Real.exp_log (by linarith), inv_div]))
  · dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, hwNorm, mul_one, div_pow]

private lemma sum_two_pow_lt (k : ℕ) : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j < (2 : ℝ) ^ k := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma block_sgd_pre_activation_growth {n d : ℕ} {Ω : Type*} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ)
    {δ ε₀ : ℝ} (ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (idx : ℕ → Ω → Fin n) (ω : Ω) :
    let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
    let s := blockStart n γ δ ε₀ k; let N := blockLen n γ δ ε₀ k
    let u := (Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ) • wStar
    ‖blockSgdIterate x y γ δ ε₀ idx s ω - u‖ ^ 2 ≤
      ‖u‖ ^ 2 + δ * (N : ℝ) / (4 * (n : ℝ)) := by
  intro k εBar s N u
  have hsepM : IsSeparableMargin x y γ := (isSeparableMargin_iff x y γ).2 ⟨wStar, hsep⟩
  have hγ := hsepM.gamma_pos; have hεBar0 := blockEps_pos hε₀0 k
  have hu := (sampleLoss_scaled_wStar_le hn hsep hδ0 hδ1 hεBar0
    ((blockEps_le_self hε₀0.le k).trans_lt hε₀1)).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hstep_block : ∀ j m : ℕ, m ≤ blockLen n γ δ ε₀ j →
      ‖blockSgdIterate x y γ δ ε₀ idx (blockStart n γ δ ε₀ j + m) ω - u‖ ^ 2 ≤
        ‖blockSgdIterate x y γ δ ε₀ idx (blockStart n γ δ ε₀ j) ω - u‖ ^ 2 +
          (m : ℝ) * (δ * εBar / (4 * (n : ℝ) * blockEps ε₀ j)) := fun j m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have ih' := ih (Nat.le_of_succ_le hm); let t := blockStart n γ δ ε₀ j + m
        have ht_lt : t < blockStart n γ δ ε₀ (j + 1) := by
          rw [blockStart_succ]; exact Nat.add_lt_add_left hm _
        have hblk := blockOfIter_eq_of_mem hn hγ.ne' hδ0 hδ1.le hε₀0 hε₀1.le
          (Nat.le_add_right _ _) ht_lt
        let wt := blockSgdIterate x y γ δ ε₀ idx t ω; let i := idx t ω
        let η := blockSgdEta x y γ δ ε₀ t i wt
        have hη0 := blockSgdEta_nonneg x y γ δ hε₀0.le t i wt
        have hη_ε : η ≤ (blockEps ε₀ j)⁻¹ := by
          dsimp only [η]; rw [← hblk]; exact blockSgdEta_le_inv_blockEps x y γ δ ε₀ t i wt
        have hpath := block_sgd_pathwise_step (hsepM.label_pm_one i) (hsepM.norm_x_le i) hη0 wt u
          (blockSgdEta_le_inv_sampleLoss x y γ δ ε₀ t i wt)
        have hterm2 : 2 * η * sampleLoss (x i) (y i) u ≤
            δ * εBar / (4 * (n : ℝ) * blockEps ε₀ j) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hη_ε (by norm_num)) (hu i)
            (sampleLoss_nonneg _ _ _) (mul_nonneg (by norm_num)
              (inv_nonneg.2 (blockEps_pos hε₀0 j).le))).trans_eq
            (by field_simp [(blockEps_pos hε₀0 j).ne', hn_pos.ne']; ring)
        rw [show blockStart n γ δ ε₀ j + (m + 1) = t + 1 by omega, Nat.cast_succ]
        simp only [blockSgdIterate_succ]
        linarith [ih', hpath, hterm2, mul_nonneg hη0 (sampleLoss_nonneg (x i) (y i) wt)]
  have hprefix : ∀ j : ℕ, j ≤ k →
      ‖blockSgdIterate x y γ δ ε₀ idx (blockStart n γ δ ε₀ j) ω - u‖ ^ 2 ≤
        ‖u‖ ^ 2 + (δ * εBar / (4 * (n : ℝ))) *
          ∑ m ∈ Finset.range j, (blockLen n γ δ ε₀ m : ℝ) / blockEps ε₀ m := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
        have hblk := hstep_block j (blockLen n γ δ ε₀ j) le_rfl
        rw [← blockStart_succ] at hblk; rw [Finset.sum_range_succ, mul_add]
        linarith [ih (Nat.le_of_succ_le hj),
          show (blockLen n γ δ ε₀ j : ℝ) * (δ * εBar / (4 * (n : ℝ) * blockEps ε₀ j)) =
            (δ * εBar / (4 * (n : ℝ))) * ((blockLen n γ δ ε₀ j : ℝ) / blockEps ε₀ j) by ring]
  have hsum_le : ∑ m ∈ Finset.range k, (blockLen n γ δ ε₀ m : ℝ) / blockEps ε₀ m ≤
      (N : ℝ) / εBar :=
    calc ∑ m ∈ Finset.range k, (blockLen n γ δ ε₀ m : ℝ) / blockEps ε₀ m
        ≤ ∑ m ∈ Finset.range k, (N : ℝ) / blockEps ε₀ m := Finset.sum_le_sum fun m hm ↦
            div_le_div_of_nonneg_right (Nat.cast_le.2 (blockLen_mono hn γ hδ0 hδ1.le hε₀0 hε₀1.le
              (Finset.mem_range.1 hm).le)) (blockEps_pos hε₀0 m).le
      _ = ((N : ℝ) / ε₀) * ∑ m ∈ Finset.range k, (2 : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [blockEps_def]; field_simp [hε₀0.ne']
      _ ≤ ((N : ℝ) / ε₀) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (sum_two_pow_lt k).le (by positivity)
      _ = (N : ℝ) / εBar := by dsimp only [εBar]; rw [blockEps_def]; field_simp [hε₀0.ne']
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ δ * εBar / (4 * (n : ℝ)))
  rw [show (δ * εBar / (4 * (n : ℝ))) * ((N : ℝ) / εBar) = δ * (N : ℝ) / (4 * (n : ℝ)) by
    dsimp only [εBar]; field_simp [hεBar0.ne', hn_pos.ne']] at hmul_le
  linarith [hprefix k le_rfl]

/-! ### Stopped-Process Drift and Conditional Telescoping -/

private lemma measurable_stopped_iterate {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (t : ℕ) :
    Measurable[shiftedFiltration idx hidx t]
      (stoppedProcess (blockSgdIterate x y γ δ ε₀ idx) (blockSgdTau x y γ δ ε₀ ε idx) t) := by
  let ℱ := shiftedFiltration idx hidx
  have hw := adapted_blockSgdIterate x y γ δ ε₀ idx hidx
  have hτ := isStoppingTime_blockSgdTau x y γ δ ε₀ ε idx hidx
  rw [stoppedProcess_eq'']; refine ((hw t).indicator (hτ.measurableSet_ge t)).add ?_
  classical
  have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ t) → Measurable[ℱ t] (∑ i ∈ s, Set.indicator
      {ω | blockSgdTau x y γ δ ε₀ ε idx ω = (i : WithTop ℕ)}
      (blockSgdIterate x y γ δ ε₀ idx i)) :=
    Finset.induction (fun _ ↦ by rw [Finset.sum_empty]; exact measurable_const)
      fun a s ha ih hs ↦ by
        have hat := hs a (Finset.mem_insert_self a s); rw [Finset.sum_insert ha]
        exact ((hw.measurable_le hat).indicator (hτ.measurableSet_eq_le hat)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact hsum (Finset.Iio t) fun i hi ↦ (Finset.mem_Iio.1 hi).le

private lemma stronglyMeasurable_stopped_norm_sq {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (γ δ ε₀ ε : ℝ)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable[shiftedFiltration idx hidx t] (fun ω ↦
      ‖stoppedProcess (blockSgdIterate x y γ δ ε₀ idx)
        (blockSgdTau x y γ δ ε₀ ε idx) t ω - u‖ ^ 2) :=
  (((((continuous_id.sub continuous_const).norm).pow 2).measurable.comp
    (measurable_stopped_iterate x y γ δ ε₀ ε idx hidx t))).stronglyMeasurable

private lemma integrable_stopped_norm_sq {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (γ δ : ℝ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ε : ℝ) (idx : ℕ → Ω → Fin n)
    (hidx : ∀ t, Measurable (idx t)) (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖stoppedProcess (blockSgdIterate x y γ δ ε₀ idx)
      (blockSgdTau x y γ δ ε₀ ε idx) t ω - u‖ ^ 2) P := by
  refine Integrable.of_bound ((stronglyMeasurable_stopped_norm_sq x y γ δ ε₀ ε idx hidx u t).mono
    ((shiftedFiltration idx hidx).le t)).aestronglyMeasurable (((t : ℝ) + ‖u‖) ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    ((norm_blockSgdIterate_le hy hx γ δ hε₀ idx _ ω).trans
      (Nat.cast_le.2 (WithTop.untopA_le (min_le_left _ _)))) le_rfl)) 2

private lemma integrable_lt_stop_ind {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    Integrable (fun ω ↦ if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0) P :=
  Integrable.of_bound (Measurable.ite (ℱ.le t _ (hτ.measurableSet_gt t)) measurable_const
    measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)

/-- One-step conditional drift inequality for the stopped squared distance to the scaled
separator `u` during the activated block `k_\varepsilon`. -/
theorem block_sgd_stopped_drift {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹)
    {t : ℕ} (ht1 : blockStart n γ δ ε₀ (activatedBlock ε₀ ε) ≤ t)
    (ht2 : t < blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1)) :
    let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
    let u := (Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ) • wStar
    let D : ℕ → Ω → ℝ := fun s ω ↦
      ‖stoppedProcess (blockSgdIterate x y γ δ ε₀ idx)
        (blockSgdTau x y γ δ ε₀ ε idx) s ω - u‖ ^ 2
    ∀ᵐ ω ∂P, P[D (t + 1) | shiftedFiltration idx hidx t] ω ≤
      D t ω - (if (t : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω then
        (1 : ℝ) / (2 * (n : ℝ)) else 0) := by
  intro k εBar u D
  let ℱ := shiftedFiltration idx hidx; let w := blockSgdIterate x y γ δ ε₀ idx
  let τ := blockSgdTau x y γ δ ε₀ ε idx
  have hsepM : IsSeparableMargin x y γ := (isSeparableMargin_iff x y γ).2 ⟨wStar, hsep⟩
  have hγ := hsepM.gamma_pos
  have hεBar0 : 0 < εBar := (half_pos hε0).trans (half_lt_blockEps_activatedBlock hε0 hε1)
  have hεBar1 : εBar < 1 := (blockEps_activatedBlock_le ε₀ hε0).trans_lt (hε1.trans_lt hε₀1)
  have hu := (sampleLoss_scaled_wStar_le hn hsep hδ0 hδ1 hεBar0 hεBar1).1
  have hblk := blockOfIter_eq_of_mem hn hγ.ne' hδ0 hδ1.le hε₀0 hε₀1.le ht1 ht2
  have hτ := isStoppingTime_blockSgdTau x y γ δ ε₀ ε idx hidx
  have hw := adapted_blockSgdIterate x y γ δ ε₀ idx hidx
  let S : Set Ω := {ω | (t : WithTop ℕ) < τ ω}
  have hS_meas : MeasurableSet[ℱ t] S := hτ.measurableSet_gt t
  let g : Ω → ℝ := fun ω ↦ min (sampleLoss (x (idx t ω)) (y (idx t ω)) (w t ω) / εBar) 1
  let lossTerm : Ω → ℝ := S.indicator g
  let ind : Ω → ℝ := fun ω ↦ if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0
  have hpt : ∀ ω, D (t + 1) ω ≤ D t ω - lossTerm ω + (δ / (4 * (n : ℝ))) * ind ω := fun ω ↦ by
    by_cases hω : (t : WithTop ℕ) < τ ω
    · have h2 : ((t + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        cases hτw : τ ω with | top => exact le_top | coe m =>
          rw [hτw] at hω; exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 hω)
      let i := idx t ω; let η := blockSgdEta x y γ δ ε₀ t i (w t ω)
      have hη0 := blockSgdEta_nonneg x y γ δ hε₀0.le t i (w t ω)
      have hη_ε : η ≤ εBar⁻¹ := by
        simpa [η, hblk] using blockSgdEta_le_inv_blockEps x y γ δ ε₀ t i (w t ω)
      have hpath := block_sgd_pathwise_step (hsepM.label_pm_one i) (hsepM.norm_x_le i) hη0
        (w t ω) u (blockSgdEta_le_inv_sampleLoss x y γ δ ε₀ t i (w t ω))
      have hL_pos := sampleLoss_pos (x i) (y i) (w t ω)
      have hprod_eq : η * sampleLoss (x i) (y i) (w t ω) =
          min (sampleLoss (x i) (y i) (w t ω) / εBar) 1 := by
        rw [show η = min εBar⁻¹ (sampleLoss (x i) (y i) (w t ω))⁻¹ by
            dsimp only [η]; rw [blockSgdEta_def, hblk],
          min_mul_of_nonneg _ _ hL_pos.le, inv_mul_cancel₀ hL_pos.ne', div_eq_inv_mul]
      have h2η : 2 * η * sampleLoss (x i) (y i) u ≤ δ / (4 * (n : ℝ)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hη_ε (by norm_num)) (hu i)
          (sampleLoss_nonneg _ _ _) (mul_nonneg (by norm_num) (inv_nonneg.2 hεBar0.le))).trans_eq
          (by field_simp [hεBar0.ne', (Nat.cast_pos.2 hn).ne']; ring)
      have hstep : w (t + 1) ω = w t ω - η • sampleLossGrad (x i) (y i) (w t ω) :=
        blockSgdIterate_succ x y γ δ ε₀ idx t ω
      change ‖stoppedProcess w τ (t + 1) ω - u‖ ^ 2 ≤ ‖stoppedProcess w τ t ω - u‖ ^ 2 - _ + _
      dsimp only [lossTerm, ind]
      rw [stoppedProcess_eq_of_le (u := w) (τ := τ) (i := t + 1) h2,
        stoppedProcess_eq_of_le (u := w) (τ := τ) (i := t) hω.le, Set.indicator_of_mem hω g,
        ite_eq_left_iff.mpr fun h ↦ absurd hω h, mul_one, hstep]
      linarith [hpath, hprod_eq, h2η]
    · have hle := not_lt.1 hω
      change ‖stoppedProcess w τ (t + 1) ω - u‖ ^ 2 ≤ ‖stoppedProcess w τ t ω - u‖ ^ 2 - _ + _
      dsimp only [lossTerm, ind]
      rw [stoppedProcess_eq_of_ge (i := t + 1) (hle.trans (Nat.cast_le.2 (Nat.le_succ t))),
        stoppedProcess_eq_of_ge (i := t) hle, Set.indicator_of_notMem (show ω ∉ S from hω) g,
        ite_eq_right_iff.mpr fun h ↦ absurd h hω]; linarith
  have hD_int : ∀ s, Integrable (D s) P := fun s ↦
    integrable_stopped_norm_sq hsepM.label_pm_one hsepM.norm_x_le γ δ hε₀0.le ε idx hidx u s
  have hg_int : Integrable g P := Integrable.of_bound ((Measurable.div_const
    (measurable_eval_idx_sub (hidx t) fun j ↦
      (measurable_sampleLoss (x j) (y j)).comp ((hw t).mono (ℱ.le t) le_rfl)) εBar).min
    measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (div_nonneg (sampleLoss_nonneg _ _ _)
        hεBar0.le) zero_le_one)]; exact min_le_right _ _)
  have hloss_int : Integrable lossTerm P := hg_int.indicator (ℱ.le t S hS_meas)
  have hind_int : Integrable ind P := integrable_lt_stop_ind (P := P) hτ t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  filter_upwards [condExp_mono (m := ℱ t) (hD_int (t + 1))
      (((hD_int t).sub hloss_int).add (hind_int.const_mul _)) (Eventually.of_forall hpt),
    condExp_add ((hD_int t).sub hloss_int) (hind_int.const_mul (δ / (4 * (n : ℝ)))) (ℱ t),
    condExp_sub (hD_int t) hloss_int (ℱ t), condExp_smul (μ := P) (δ / (4 * (n : ℝ))) ind (ℱ t),
    condExp_of_aestronglyMeasurable' (ℱ.le t) (stronglyMeasurable_stopped_norm_sq x y γ δ ε₀ ε idx
      hidx u t).aestronglyMeasurable (hD_int t),
    condExp_of_aestronglyMeasurable' (ℱ.le t) ((Measurable.ite hS_meas measurable_const
      measurable_const).stronglyMeasurable).aestronglyMeasurable hind_int,
    condExp_indicator hg_int hS_meas, condExp_min_sampleLoss_div_ge hn hidx hindep hunif hτ x y
      hεBar0 t w (hw t) fun ω hω ↦
        blockEps_lt_logisticLoss_of_lt_blockSgdTau x y γ δ ε₀ ε idx ht1 hω]
    with ω hω_mono h1 h2 h3 hω_Dt hω_ind hω_loss hω_min
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  have h3' : P[fun ω' ↦ (δ / (4 * (n : ℝ))) * ind ω' | ℱ t] ω =
      (δ / (4 * (n : ℝ))) * P[ind | ℱ t] ω := h3
  rw [h1, h2, h3', hω_Dt, hω_ind, hω_loss] at hω_mono
  by_cases hω : (t : WithTop ℕ) < τ ω
  · have hloss_lb : (n : ℝ)⁻¹ ≤ S.indicator (P[g | ℱ t]) ω := by
      rw [Set.indicator_of_mem hω]
      have hmin' : (if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0) ≤ P[g | ℱ t] ω := hω_min
      simpa [hω] using hmin'
    have hite1 : (if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hω h
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h]; rw [hite1, mul_one] at hω_mono
    linarith [div_le_div_of_nonneg_right hδ1.le (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ)),
      show (n : ℝ)⁻¹ - 1 / (4 * (n : ℝ)) - 1 / (2 * (n : ℝ)) = 1 / (4 * (n : ℝ)) by
        field_simp [hn_pos.ne']; ring,
      show (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) by positivity]
  · have hite0 : (if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hω
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, sub_zero]
    rw [Set.indicator_of_notMem (show ω ∉ S from hω) _, hite0] at hω_mono; linarith

/-- Telescoped conditional expected active-step bound inside the activated block in terms of
`2n ‖w_{s_{k_\varepsilon}} - u‖²`. -/
theorem block_sgd_cond_expected_steps_le {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
    let s := blockStart n γ δ ε₀ k; let N := blockLen n γ δ ε₀ k
    let u := (Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ) • wStar
    ∀ᵐ ω ∂P,
      P[fun ω' ↦ ∑ j ∈ Finset.range N,
          if ((s + j : ℕ) : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω' then (1 : ℝ) else 0 |
          shiftedFiltration idx hidx s] ω ≤
        2 * (n : ℝ) * ‖blockSgdIterate x y γ δ ε₀ idx s ω - u‖ ^ 2 := by
  intro k εBar s N u
  let ℱ := shiftedFiltration idx hidx; let w := blockSgdIterate x y γ δ ε₀ idx
  let τ := blockSgdTau x y γ δ ε₀ ε idx
  let D : ℕ → Ω → ℝ := fun t ω ↦ ‖stoppedProcess w τ t ω - u‖ ^ 2
  let ind : ℕ → Ω → ℝ := fun t ω ↦ if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0
  have hsepM : IsSeparableMargin x y γ := (isSeparableMargin_iff x y γ).2 ⟨wStar, hsep⟩
  have hD_int : ∀ t, Integrable (D t) P := fun t ↦
    integrable_stopped_norm_sq hsepM.label_pm_one hsepM.norm_x_le γ δ hε₀0.le ε idx hidx u t
  have hτ := isStoppingTime_blockSgdTau x y γ δ ε₀ ε idx hidx
  have hind_int : ∀ t, Integrable (ind t) P := fun t ↦ integrable_lt_stop_ind hτ t
  have hstep_cond : ∀ j : ℕ, j < N → ∀ᵐ ω ∂P,
      P[D (s + j + 1) | ℱ s] ω + (2 * (n : ℝ))⁻¹ * P[ind (s + j) | ℱ s] ω ≤
        P[D (s + j) | ℱ s] ω := fun j hj ↦ by
    have ht1 : s ≤ s + j := Nat.le_add_right s j
    have hdrift' : ∀ᵐ ω ∂P,
        P[D (s + j + 1) | ℱ (s + j)] ω ≤ D (s + j) ω - (2 * (n : ℝ))⁻¹ * ind (s + j) ω := by
      filter_upwards [block_sgd_stopped_drift hn hsep hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx hidx hindep
        hunif ht1 ((Nat.add_lt_add_left hj s).trans_eq (blockStart_succ n γ δ ε₀ k).symm)]
        with ω hω
      rwa [show (if ((s + j : ℕ) : WithTop ℕ) < τ ω then (1 : ℝ) / (2 * (n : ℝ)) else 0) =
        (2 * (n : ℝ))⁻¹ * ind (s + j) ω by dsimp only [ind]; split_ifs <;> ring] at hω
    filter_upwards [condExp_mono (m := ℱ s) integrable_condExp
        ((hD_int (s + j)).sub ((hind_int (s + j)).const_mul _)) hdrift',
      condExp_condExp_of_le (m₁ := ℱ s) (m₂ := ℱ (s + j)) (m₀ := mΩ) (μ := P)
        (ℱ.mono ht1) (ℱ.le (s + j)) (f := D (s + j + 1)),
      condExp_sub (hD_int (s + j)) ((hind_int (s + j)).const_mul (2 * (n : ℝ))⁻¹) (ℱ s),
      condExp_smul (μ := P) (2 * (n : ℝ))⁻¹ (ind (s + j)) (ℱ s)] with ω h1 h2 h3 h4
    rw [h2] at h1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3 h4
    have h4' : P[fun ω' ↦ (2 * (n : ℝ))⁻¹ * ind (s + j) ω' | ℱ s] ω =
        (2 * (n : ℝ))⁻¹ * P[ind (s + j) | ℱ s] ω := h4
    linarith [h1, h3, h4']
  have htel : ∀ m : ℕ, m ≤ N → ∀ᵐ ω ∂P,
      P[D (s + m) | ℱ s] ω + (2 * (n : ℝ))⁻¹ * ∑ j ∈ Finset.range m, P[ind (s + j) | ℱ s] ω ≤
        P[D s | ℱ s] ω := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        filter_upwards [ih (Nat.le_of_succ_le hm), hstep_cond m hm] with ω h1 h2
        rw [Finset.sum_range_succ, mul_add, show s + (m + 1) = s + m + 1 by omega]; linarith
  have hDs_eq : ∀ ω,
      ‖stoppedProcess (blockSgdIterate x y γ δ ε₀ idx) (blockSgdTau x y γ δ ε₀ ε idx) s ω -
          u‖ ^ 2 = ‖w s ω - u‖ ^ 2 := fun ω ↦ by
    change ‖stoppedProcess w τ s ω - u‖ ^ 2 = _
    rw [stoppedProcess_eq_of_le (i := s) (le_blockSgdTau x y γ δ ε₀ ε idx ω)]
  filter_upwards [htel N le_rfl,
    condExp_of_aestronglyMeasurable' (ℱ.le s)
      (stronglyMeasurable_stopped_norm_sq x y γ δ ε₀ ε idx hidx u s).aestronglyMeasurable
      (hD_int s),
    (condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _) : 0 ≤ᵐ[P] P[D (s + N) | ℱ s]),
    show P[fun ω' ↦ ∑ j ∈ Finset.range N, ind (s + j) ω' | ℱ s] =ᵐ[P]
        ∑ j ∈ Finset.range N, P[ind (s + j) | ℱ s] by
      rw [show (fun ω' ↦ ∑ j ∈ Finset.range N, ind (s + j) ω') =
        ∑ j ∈ Finset.range N, ind (s + j) by ext ω'; simp]
      exact condExp_finsetSum (fun j _ ↦ hind_int (s + j)) (ℱ s)]
    with ω htelω hDsω hDNω hsumω
  rw [hDsω, hDs_eq] at htelω; rw [hsumω, Finset.sum_apply]
  have hDN' : 0 ≤ P[D (s + N) | ℱ s] ω := hDNω
  have hsum_le : (2 * (n : ℝ))⁻¹ * ∑ j ∈ Finset.range N, P[ind (s + j) | ℱ s] ω ≤
      ‖w s ω - u‖ ^ 2 := by linarith
  calc ∑ j ∈ Finset.range N, P[ind (s + j) | ℱ s] ω
      = (2 * (n : ℝ)) * ((2 * (n : ℝ))⁻¹ * ∑ j ∈ Finset.range N, P[ind (s + j) | ℱ s] ω) := by
        field_simp [(Nat.cast_pos.2 hn).ne']
    _ ≤ 2 * (n : ℝ) * ‖w s ω - u‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma sum_indicator_eq_min_untopD {s N : ℕ} {τ : WithTop ℕ} (hs : (s : WithTop ℕ) ≤ τ) :
    (∑ j ∈ Finset.range N, if ((s + j : ℕ) : WithTop ℕ) < τ then (1 : ℝ) else 0) =
      ((min (τ.untopD (s + N) - s) N : ℕ) : ℝ) := by
  cases τ with
  | top => simp
  | coe m =>
      have hsm : s ≤ m := WithTop.coe_le_coe.1 hs
      have hfilt : (Finset.range N).filter (fun j ↦ s + j < m) =
          Finset.range (min (m - s) N) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega
      have hnat : (∑ j ∈ Finset.range N, if s + j < m then (1 : ℕ) else 0) = min (m - s) N := by
        rw [← Finset.card_range (min (m - s) N), ← hfilt, Finset.card_filter]
      calc (∑ j ∈ Finset.range N,
              if ((s + j : ℕ) : WithTop ℕ) < (m : WithTop ℕ) then (1 : ℝ) else 0)
          = ((∑ j ∈ Finset.range N, if s + j < m then (1 : ℕ) else 0 : ℕ) : ℝ) := by
              rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hiff : ((s + j : ℕ) : WithTop ℕ) < (m : WithTop ℕ) ↔ s + j < m :=
                Nat.cast_withTop (s + j) ▸ WithTop.coe_lt_coe
              simp only [hiff]; split_ifs <;> simp
        _ = ((min ((m : WithTop ℕ).untopD (s + N) - s) N : ℕ) : ℝ) := by
              rw [hnat, show (m : WithTop ℕ).untopD (s + N) = m from rfl]

/-! ### Main Convergence Theorems (Theorem 3.5 Parts (i), (ii), (iii)) -/

/-- Sharp conditional hitting-time bound inside the activated block in terms of `‖w_s - u‖²`
(Theorem 3.5 proof, Eq. (78) at `main.tex:1808-1812`). -/
theorem block_sgd_cond_expected_hitting_sharp {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
    let s := blockStart n γ δ ε₀ k; let N := blockLen n γ δ ε₀ k
    let u := (Real.log ((8 * (n : ℝ)) / (δ * εBar)) / γ) • wStar
    ∀ᵐ ω ∂P,
      P[fun ω' ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω').untopD
          (blockStart n γ δ ε₀ (k + 1)) - s) N : ℕ) : ℝ) |
          shiftedFiltration idx hidx s] ω ≤
        2 * (n : ℝ) * ‖blockSgdIterate x y γ δ ε₀ idx s ω - u‖ ^ 2 := by
  intro k εBar s N u
  rw [show (fun ω' ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω').untopD
      (blockStart n γ δ ε₀ (k + 1)) - s) N : ℕ) : ℝ)) =
      fun ω' ↦ ∑ j ∈ Finset.range N,
        if ((s + j : ℕ) : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω' then (1 : ℝ) else 0 from by
    ext ω'; rw [blockStart_succ]
    exact (sum_indicator_eq_min_untopD (le_blockSgdTau x y γ δ ε₀ ε idx ω')).symm]
  exact block_sgd_cond_expected_steps_le hn hsep hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx hidx hindep hunif

/-- Conditional hitting-time bound inside the activated block in terms of `‖u‖²` and `δ N / 2`. -/
theorem block_sgd_cond_expected_hitting_le {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} (hsep : IsLinearlySeparableWith x y wStar γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
    let s := blockStart n γ δ ε₀ k; let N := blockLen n γ δ ε₀ k
    ∀ᵐ ω ∂P,
      P[fun ω' ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω').untopD
          (blockStart n γ δ ε₀ (k + 1)) - s) N : ℕ) : ℝ) |
          shiftedFiltration idx hidx s] ω ≤
        2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 +
          δ * (N : ℝ) / 2 := by
  intro k εBar s N
  have hu_norm := (sampleLoss_scaled_wStar_le hn hsep hδ0 hδ1 (blockEps_pos hε₀0 k)
    ((blockEps_le_self hε₀0.le k).trans_lt hε₀1)).2
  filter_upwards [block_sgd_cond_expected_hitting_sharp hn hsep hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx
    hidx hindep hunif] with ω hω
  refine hω.trans ((mul_le_mul_of_nonneg_left
    (block_sgd_pre_activation_growth hn hsep ε hδ0 hδ1 hε₀0 hε₀1 idx ω)
    (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq ?_)
  rw [hu_norm]; field_simp [(Nat.cast_pos.2 hn).ne']; ring

/-- Sharp unconditional expected hitting-time bound inside the activated block:
`\mathbb{E}[(\tau - s)_+ \wedge N] \le 2n \|u\|^2 + \delta N / 2`. -/
theorem block_sgd_expected_hitting_sharp {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {γ : ℝ} (hsep : IsSeparableMargin x y γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀)
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    let k := activatedBlock ε₀ ε; let s := blockStart n γ δ ε₀ k
    ∫ ω, ((min ((blockSgdTau x y γ δ ε₀ ε idx ω).untopD
        (blockStart n γ δ ε₀ (k + 1)) - s) (blockLen n γ δ ε₀ k) : ℕ) : ℝ) ∂P ≤
      2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) ^ 2 +
        δ * (blockLen n γ δ ε₀ k : ℝ) / 2 := by
  intro k s
  obtain ⟨wStar, hwStar⟩ := (isSeparableMargin_iff x y γ).1 hsep
  have hint := integral_mono_ae integrable_condExp (integrable_const (2 * (n : ℝ) / γ ^ 2 *
    Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) ^ 2 + δ * (blockLen n γ δ ε₀ k : ℝ) / 2))
    (block_sgd_cond_expected_hitting_le hn hwStar hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx hidx hindep
      hunif)
  rwa [integral_condExp ((shiftedFiltration idx hidx).le s),
    integral_const, probReal_univ, one_smul] at hint

/-- Theorem 3.5 part (i):
`\mathbb{P}(\exists t \le s_{k_\varepsilon + 1},\ \mathcal{L}(w_t) \le \varepsilon)`
`\ge 1 - \delta`. -/
theorem block_sgd_prob_bound {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {γ : ℝ} (hsep : IsSeparableMargin x y γ)
    {δ ε₀ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t))
    (hindep : iIndepFun idx P) (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ∃ t ≤ blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1),
        logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω) ≤ ε} := by
  let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k
  let s := blockStart n γ δ ε₀ k; let N := blockLen n γ δ ε₀ k
  let sNext := blockStart n γ δ ε₀ (k + 1); have hγ := hsep.gamma_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (blockLen_pos hn hγ.ne' hδ0 hδ1.le hε₀0 hε₀1.le k)
  have hsNext : sNext = s + N := blockStart_succ n γ δ ε₀ k
  let X : Ω → ℝ := fun ω ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω).untopD sNext - s) N : ℕ) : ℝ)
  have hEX_le : ∫ ω, X ω ∂P ≤ δ * (N : ℝ) := by
    have hN_ge : (4 * (n : ℝ)) / (δ * γ ^ 2) *
        Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 ≤ N := Nat.le_ceil _
    have hmul := (mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ δ / 2)).trans_eq'
      (by field_simp [hδ0.ne', hγ.ne']; ring : δ / 2 * ((4 * (n : ℝ)) / (δ * γ ^ 2) *
        Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2) =
        2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2)
    have hmean' : ∫ ω, X ω ∂P ≤
        2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 + δ * (N : ℝ) / 2 := by
      by_cases hε1 : ε ≤ ε₀
      · exact block_sgd_expected_hitting_sharp hn hsep hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx hidx
          hindep hunif
      · have hact_eq_zero : ∀ {r : ℝ}, ε₀ ≤ r → activatedBlock ε₀ r = 0 := fun {r} hr ↦ by
          classical
          unfold activatedBlock
          split_ifs with hex
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using hr))
          · rfl
        have hact : activatedBlock ε₀ ε = activatedBlock ε₀ ε₀ :=
          (hact_eq_zero (not_le.1 hε1).le).trans (hact_eq_zero le_rfl).symm
        have htau : blockSgdTau x y γ δ ε₀ ε idx = blockSgdTau x y γ δ ε₀ ε₀ idx := by
          unfold blockSgdTau; rw [hact]
        dsimp only [X, sNext, s, N, εBar, k]
        rw [htau, hact]
        exact block_sgd_expected_hitting_sharp hn hsep hδ0 hδ1 hε₀0 hε₀1 hε₀0 le_rfl idx hidx
          hindep hunif
    linarith
  let ℱ := shiftedFiltration idx hidx; have hτ := isStoppingTime_blockSgdTau x y γ δ ε₀ ε idx hidx
  let tailSet : Set Ω := {ω | (sNext : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω}
  have htail_meas : MeasurableSet tailSet := ℱ.le sNext _ (hτ.measurableSet_gt sNext)
  have hX_meas : Measurable X := by
    rw [show X = fun ω ↦ ∑ j ∈ Finset.range N,
        if ((s + j : ℕ) : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω then (1 : ℝ) else 0 from by
      ext ω; dsimp only [X]; rw [hsNext]
      exact (sum_indicator_eq_min_untopD (le_blockSgdTau x y γ δ ε₀ ε idx ω)).symm]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (ℱ.le (s + j) _ (hτ.measurableSet_gt (s + j))) measurable_const measurable_const
  have hX_int : Integrable X P := Integrable.of_bound hX_meas.aestronglyMeasurable N
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (min_le_right _ _))
  have hpt_ind : tailSet.indicator (fun _ ↦ (N : ℝ)) ≤ X := fun ω ↦ by
    by_cases hω : ω ∈ tailSet
    · rw [Set.indicator_of_mem hω]
      have hgt : ((s + N : ℕ) : WithTop ℕ) < blockSgdTau x y γ δ ε₀ ε idx ω := by
        simpa [tailSet, hsNext] using hω
      have hle_N : N ≤ (blockSgdTau x y γ δ ε₀ ε idx ω).untopD sNext - s := by
        cases hτw : blockSgdTau x y γ δ ε₀ ε idx ω with
        | top => rw [WithTop.untopD_top, hsNext]; omega
        | coe m =>
            have hlt : s + N < m := WithTop.coe_lt_coe.1 (by simpa [hτw] using hgt)
            rw [WithTop.untopD_coe]; omega
      exact Nat.cast_le.2 (le_min hle_N le_rfl)
    · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
  have hint_le : (N : ℝ) * P.real tailSet ≤ ∫ ω, X ω ∂P := by
    have h1 := integral_mono ((integrable_const (N : ℝ)).indicator htail_meas) hX_int hpt_ind
    rwa [integral_indicator htail_meas, setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hPtail_le : P tailSet ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P tailSet)]
    exact ENNReal.ofReal_le_ofReal
      (le_of_mul_le_mul_left (hint_le.trans (hEX_le.trans_eq (mul_comm _ _))) hN_pos)
  let hitSet : Set Ω := {ω | blockSgdTau x y γ δ ε₀ ε idx ω ≤ (sNext : WithTop ℕ)}
  have hhit_meas : MeasurableSet hitSet := ℱ.le sNext _ (hτ.measurableSet_le sNext)
  have hP_hit : ENNReal.ofReal (1 - δ) ≤ P hitSet := by
    have hsum : P hitSet + P tailSet = 1 := by
      rw [show tailSet = hitSetᶜ by ext ω; simp [tailSet, hitSet, not_le],
        measure_add_measure_compl hhit_meas, measure_univ]
    have hsub : 1 - ENNReal.ofReal δ ≤ P hitSet :=
      (ENNReal.eq_sub_of_add_eq (measure_ne_top P tailSet) hsum).symm ▸
        tsub_le_tsub_left hPtail_le 1
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ0.le] at hsub
  refine hP_hit.trans (measure_mono fun ω hω ↦ ?_)
  obtain ⟨t, ht_Icc, ht_loss⟩ := (blockSgdTau_le_iff x y γ δ ε₀ ε idx sNext ω).1 hω
  exact ⟨t, ht_Icc.2, ht_loss.trans (blockEps_activatedBlock_le ε₀ hε0)⟩

/-- Theorem 3.5 part (i) in terms of the minimum loss over iterations
`0 \le t \le s_{k_\varepsilon + 1}`. -/
theorem block_sgd_prob_bound_inf' {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {γ : ℝ} (hsep : IsSeparableMargin x y γ)
    {δ ε₀ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t))
    (hindep : iIndepFun idx P) (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (Finset.range (blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1) + 1)).inf'
          ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
          (fun t ↦ logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω)) ≤ ε} := by
  let sNext := blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1)
  have hne : (Finset.range (sNext + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  rw [show {ω | (Finset.range (sNext + 1)).inf' hne
      (fun t ↦ logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω)) ≤ ε} =
      {ω | ∃ t ≤ sNext, logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω) ≤ ε} by
    ext ω; simp only [mem_ofPred_eq]
    refine ⟨fun hinf ↦ ?_, fun ⟨t, ht_le, ht_loss⟩ ↦
      (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le ht_le))).trans ht_loss⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_inf' hne
      (fun t ↦ logisticLoss x y (blockSgdIterate x y γ δ ε₀ idx t ω))
    exact ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 ht_mem), ht_eq ▸ hinf⟩]
  exact block_sgd_prob_bound hn hsep hδ0 hδ1 hε₀0 hε₀1 hε0 idx hidx hindep hunif

private lemma log_div_delta_eps_ge {n : ℕ} (hn : 0 < n) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) :
    0 < Real.log (ε₀⁻¹) ∧ Real.log (ε₀⁻¹) ≤ Real.log ((n : ℝ) / (δ * ε)) :=
  ⟨Real.log_pos ((one_lt_inv₀ hε₀0).2 hε₀1), Real.log_le_log (inv_pos.2 hε₀0) (by
    rw [inv_eq_one_div]
    exact div_le_div₀ (by positivity) (Nat.one_le_cast.2 hn) (mul_pos hδ0 hε0) (by nlinarith))⟩

private lemma log_eight_div_le {n : ℕ} (hn : 0 < n) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) :
    0 < Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ (activatedBlock ε₀ ε))) ∧
      Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ (activatedBlock ε₀ ε))) ≤
        (Real.log 16 / Real.log (ε₀⁻¹) + 1) * Real.log ((n : ℝ) / (δ * ε)) := by
  let εBar := blockEps ε₀ (activatedBlock ε₀ ε)
  have hεBar_pos := blockEps_pos hε₀0 (activatedBlock ε₀ ε)
  have hc₀ := log_div_delta_eps_ge hn hδ0 hδ1 hε₀0 hε₀1 hε0 hε1
  have hdiv : (8 * (n : ℝ)) / (δ * εBar) ≤ 16 * ((n : ℝ) / (δ * ε)) := by
    rw [div_le_iff₀ (mul_pos hδ0 hεBar_pos), show 16 * ((n : ℝ) / (δ * ε)) * (δ * εBar) =
      8 * (n : ℝ) * (2 * εBar / ε) by field_simp [hδ0.ne', hε0.ne']; ring]
    nlinarith [(one_le_div hε0).2 (by linarith [half_lt_blockEps_activatedBlock hε0 hε1] :
      ε ≤ 2 * εBar)]
  have hlog_ub : Real.log ((8 * (n : ℝ)) / (δ * εBar)) ≤
      Real.log 16 + Real.log ((n : ℝ) / (δ * ε)) := by
    have hmul := Real.log_le_log (div_pos (by positivity) (mul_pos hδ0 hεBar_pos)) hdiv
    rwa [Real.log_mul (by norm_num) (div_pos (Nat.cast_pos.2 hn) (mul_pos hδ0 hε0)).ne'] at hmul
  have h16 : Real.log 16 ≤ (Real.log 16 / Real.log (ε₀⁻¹)) * Real.log ((n : ℝ) / (δ * ε)) :=
    (div_mul_cancel₀ (Real.log 16) hc₀.1.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hc₀.2 (div_nonneg (Real.log_nonneg (by norm_num)) hc₀.1.le))
  exact ⟨lt_trans zero_lt_one (one_lt_log_eight_div hn hδ0 hδ1.le hε₀0 hε₀1.le _), by linarith⟩

private lemma blockLen_activated_ceil_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {δ ε₀ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    (blockLen n γ δ ε₀ (activatedBlock ε₀ ε) : ℝ) ≤
      2 * ((4 * (n : ℝ)) / (δ * γ ^ 2) *
        Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ (activatedBlock ε₀ ε))) ^ 2) := by
  let εBar := blockEps ε₀ (activatedBlock ε₀ ε)
  let X : ℝ := (4 * (n : ℝ)) / (δ * γ ^ 2) * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2
  have hγ0 := hsep.gamma_pos; have hγ1 := hsep.gamma_le_one hn
  have hlog_sq : 1 ≤ Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 := by
    nlinarith [one_lt_log_eight_div hn hδ0 hδ1.le hε₀0 hε₀1.le (activatedBlock ε₀ ε)]
  have hratio : 1 ≤ (n : ℝ) / (δ * γ ^ 2) :=
    (one_le_div (mul_pos hδ0 (sq_pos_of_pos hγ0))).2
      (by nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)])
  have hX1 : 1 ≤ X := by
    rw [show X = 4 * ((n : ℝ) / (δ * γ ^ 2)) * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 by
      dsimp only [X]; ring]
    nlinarith
  rw [blockLen_def]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ X)]

/-- Theorem 3.5 part (ii) (Conditional expected hitting time in the
activated block): a.s. `\mathbb{E}[(\tau - s_{k_\varepsilon})_+ \wedge N \mid`
`\mathcal{F}_{s_{k_\varepsilon}}] \le C (n / \gamma^2) \ln^2(n / (\delta \varepsilon))`. -/
theorem block_sgd_cond_expected_hitting {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ C > 0, ∀ {n d : ℕ}, 0 < n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
      (γ : ℝ), IsSeparableMargin x y γ →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)),
        iIndepFun idx P → (∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) →
        ∀ᵐ ω ∂P,
          P[fun ω' ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω').untopD
              (blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1)) -
              blockStart n γ δ ε₀ (activatedBlock ε₀ ε))
              (blockLen n γ δ ε₀ (activatedBlock ε₀ ε)) : ℕ) : ℝ) |
              shiftedFiltration idx hidx (blockStart n γ δ ε₀ (activatedBlock ε₀ ε))] ω ≤
            C * ((n : ℝ) / γ ^ 2 * Real.log ((n : ℝ) / (δ * ε)) ^ 2) := by
  let K₁ : ℝ := Real.log 16 / Real.log (ε₀⁻¹) + 1
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁]; linarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16))
      (Real.log_pos ((one_lt_inv₀ hε₀0).2 hε₀1)).le]
  refine ⟨6 * K₁ ^ 2, by positivity, fun {n d} hn x y γ hsep δ hδ0 hδ1 ε hε0 hε1 {Ω} _ P _
      idx hidx hindep hunif ↦ ?_⟩
  obtain ⟨wStar, hwStar⟩ := (isSeparableMargin_iff x y γ).1 hsep
  let k := activatedBlock ε₀ ε; let εBar := blockEps ε₀ k; let N := blockLen n γ δ ε₀ k
  have hceil := blockLen_activated_ceil_le hn hsep hδ0 hδ1 hε₀0 hε₀1 (ε := ε)
  have hδN : δ * (N : ℝ) / 2 ≤
      4 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil hδ0.le) (by norm_num)).trans_eq
      (by dsimp only [εBar]; field_simp [hδ0.ne']; ring)
  obtain ⟨hlog_pos, hlog_ub⟩ := log_eight_div_le hn hδ0 hδ1 hε₀0 hε₀1 hε0 hε1
  have hsq : Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 ≤
      K₁ ^ 2 * Real.log ((n : ℝ) / (δ * ε)) ^ 2 :=
    (pow_le_pow_left₀ hlog_pos.le hlog_ub 2).trans_eq (mul_pow _ _ 2)
  filter_upwards [block_sgd_cond_expected_hitting_le hn hwStar hδ0 hδ1 hε₀0 hε₀1 hε0 hε1 idx
    hidx hindep hunif] with ω hω
  have hω' : P[fun ω' ↦ ((min ((blockSgdTau x y γ δ ε₀ ε idx ω').untopD
        (blockStart n γ δ ε₀ (k + 1)) - blockStart n γ δ ε₀ k) N : ℕ) : ℝ) |
        shiftedFiltration idx hidx (blockStart n γ δ ε₀ k)] ω ≤
      2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 + δ * (N : ℝ) / 2 := hω
  have hsum6 : 2 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 +
      4 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 =
      6 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 := by ring
  have h6a : 6 * (n : ℝ) / γ ^ 2 * Real.log ((8 * (n : ℝ)) / (δ * εBar)) ^ 2 ≤
      6 * K₁ ^ 2 * ((n : ℝ) / γ ^ 2 * Real.log ((n : ℝ) / (δ * ε)) ^ 2) :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  exact hω'.trans (by linarith)

/-- Theorem 3.5 part (ii) (Unconditional expected hitting time):
`\mathbb{E}[(\tau - s_{k_\varepsilon})_+ \wedge N] \le`
`C (n / \gamma^2) \ln^2(n / (\delta \varepsilon))`. -/
theorem block_sgd_expected_hitting {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ C > 0, ∀ {n d : ℕ}, 0 < n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
      (γ : ℝ), IsSeparableMargin x y γ →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (idx : ℕ → Ω → Fin n), (∀ t, Measurable (idx t)) →
        iIndepFun idx P → (∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹) →
        ∫ ω, ((min ((blockSgdTau x y γ δ ε₀ ε idx ω).untopD
            (blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1)) -
            blockStart n γ δ ε₀ (activatedBlock ε₀ ε))
            (blockLen n γ δ ε₀ (activatedBlock ε₀ ε)) : ℕ) : ℝ) ∂P ≤
          C * ((n : ℝ) / γ ^ 2 * Real.log ((n : ℝ) / (δ * ε)) ^ 2) := by
  obtain ⟨C, hC, hcond⟩ := block_sgd_cond_expected_hitting hε₀0 hε₀1
  refine ⟨C, hC, fun {n d} hn x y γ hsep δ hδ0 hδ1 ε hε0 hε1 {Ω} _ P _
      idx hidx hindep hunif ↦ ?_⟩
  have hint := integral_mono_ae integrable_condExp
    (integrable_const (C * ((n : ℝ) / γ ^ 2 * Real.log ((n : ℝ) / (δ * ε)) ^ 2)))
    (hcond hn x y γ hsep δ hδ0 hδ1 ε hε0 hε1 P idx hidx hindep hunif)
  rwa [integral_condExp ((shiftedFiltration idx hidx).le _),
    integral_const, probReal_univ, one_smul] at hint

/-- Theorem 3.5 part (iii) (Total iteration complexity):
`s_{k_\varepsilon + 1} \le C (n / (\delta \gamma^2)) \ln^3(n / (\delta \varepsilon))`
(`C > 0` depending on `\varepsilon_0`). -/
theorem block_sgd_total_complexity {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) :
    ∃ C > 0, ∀ {n d : ℕ}, 0 < n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
      (γ : ℝ), IsSeparableMargin x y γ →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (blockStart n γ δ ε₀ (activatedBlock ε₀ ε + 1) : ℝ) ≤
        C * ((n : ℝ) / (δ * γ ^ 2) * Real.log ((n : ℝ) / (δ * ε)) ^ 3) := by
  let c₀ : ℝ := Real.log (ε₀⁻¹)
  let K₁ : ℝ := Real.log 16 / c₀ + 1; let K₂ : ℝ := 1 / Real.log 2 + 2 / c₀
  have hc₀ : 0 < c₀ := Real.log_pos ((one_lt_inv₀ hε₀0).2 hε₀1)
  have hK₁ : 0 < K₁ := by
    dsimp only [K₁]; linarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)) hc₀.le]
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨8 * K₂ * K₁ ^ 2, by positivity, fun {n d} hn x y γ hsep δ hδ0 hδ1 ε hε0 hε1 ↦ ?_⟩
  let k := activatedBlock ε₀ ε; let L : ℝ := Real.log ((n : ℝ) / (δ * ε))
  have hL_ge : c₀ ≤ L := (log_div_delta_eps_ge hn hδ0 hδ1 hε₀0 hε₀1 hε0 hε1).2
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ K₂ * L := by
    have h2_le : 2 ≤ (2 / c₀) * L :=
      (by field_simp [hc₀.ne'] : (2 : ℝ) = (2 / c₀) * c₀).trans_le
        (mul_le_mul_of_nonneg_left hL_ge (by positivity))
    by_cases hk0 : k = 0
    · rw [hk0, zero_add, Nat.cast_one]; dsimp only [K₂]
      linarith [mul_nonneg (by positivity : 0 ≤ 1 / Real.log 2) (hc₀.trans_le hL_ge).le]
    · have hε₀δ : ε₀ * δ < n := by nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
      have hratio : ε₀ / ε < (n : ℝ) / (δ * ε) := by
        rw [div_lt_div_iff₀ hε0 (mul_pos hδ0 hε0)]; nlinarith
      have hlog_pow := Real.log_lt_log (by positivity)
        ((activatedBlock_pos_bound hε0 (Nat.pos_of_ne_zero hk0)).trans hratio)
      rw [Real.log_pow] at hlog_pow
      have hk1_lt : ((k - 1 : ℕ) : ℝ) < (1 / Real.log 2) * L := by
        rw [one_div_mul_eq_div]; exact (lt_div_iff₀ (Real.log_pos one_lt_two)).2 hlog_pow
      rw [show k + 1 = (k - 1) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
      dsimp only [K₂]; linarith
  have hceil : (blockLen n γ δ ε₀ k : ℝ) ≤
      8 * ((n : ℝ) / (δ * γ ^ 2) * Real.log ((8 * (n : ℝ)) / (δ * blockEps ε₀ k)) ^ 2) :=
    (blockLen_activated_ceil_le hn hsep hδ0 hδ1 hε₀0 hε₀1 (ε := ε)).trans_eq
      (by dsimp only [k]; ring)
  obtain ⟨hlog_pos, hlog_ub⟩ := log_eight_div_le hn hδ0 hδ1 hε₀0 hε₀1 hε0 hε1
  have hsq := (pow_le_pow_left₀ hlog_pos.le hlog_ub 2).trans_eq (mul_pow K₁ L 2)
  have hN_le : (blockLen n γ δ ε₀ k : ℝ) ≤ 8 * K₁ ^ 2 * ((n : ℝ) / (δ * γ ^ 2) * L ^ 2) :=
    hceil.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
      (by norm_num)).trans_eq (by ring))
  exact ((Nat.cast_le.2 (blockStart_le_mul_blockLen hn γ hδ0 hδ1.le hε₀0 hε₀1.le k)).trans_eq
    (Nat.cast_mul _ _)).trans ((mul_le_mul hk_le hN_le (Nat.cast_nonneg _)
      (mul_nonneg hK₂.le (hc₀.trans_le hL_ge).le)).trans_eq (by ring))
end Papers.arxiv_2602_18946
end
end
