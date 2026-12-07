module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.AdaptiveProp2Helpers
public import Papers.arxiv_2605_09569.AdaptiveTests
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_09569.AdaptiveConstituents
import Papers.arxiv_2605_09569.AdaptiveMaxTrunc
import Papers.arxiv_2605_09569.LowerBoundCore
import Papers.arxiv_2605_09569.TruncatedChiSq
import Papers.arxiv_2605_09569.UpperBoundTests

/-!
# Projection Decomposition and Row-Sparse Events for the Proposition 2 Counterexample

Factors `deltaStarAda` into column-mean (`onColTest`), row-mean (`onRowTest`), row-sparse
truncated $\chi^2$ (`cTrEvent`), and column-sparse truncated $\chi^2$ (`dTrEvent`) events, and
bounds `cTrEvent` under planted $3 \times s_2$ signals with fixed $d_1 = 2^{2^j}$ and
$d_2 = 2^{4j} s_2^2$.

## Main declarations

* `onColTest`, `onRowTest`, `cTrGrid`, `dTrGrid`, `cTrEvent`, `dTrEvent`,
  `deltaStarAda_eq_one_subset`: projection decomposition of `{Y | deltaStarAda ... Y = 1}`.
* `mainRate_le_of_params`, `priorMixture_real_le_of_forall_mem`, `risk_ge_of_priorMixture_le`:
  rate upper bound and mixture-to-risk conversion for Proposition 2 counterexamples.
* `prob_cTrEvent_le`: uniform $1/20$ probability upper bound on `cTrEvent`.

## Source correspondence

* Supports Section 3.1, Proposition 2 (`\label{prop_ada_ub}`, lines 450–455 of
  `arXiv:2605.09569v2`).
-/

public section

namespace Papers.arxiv_2605_09569

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

section Prop2Events

/-! ### 1. Arithmetic, Rate, and Risk-Conversion Lemmas -/

lemma sq_le_pow_four_mul_p2 (n : ℕ) : n ^ 2 ≤ 2 ^ (4 * n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
      rw [mul_add, mul_one, pow_add]
      calc (n + 1) ^ 2 ≤ 4 * n ^ 2 := h1
        _ ≤ 4 * 2 ^ (4 * n) := Nat.mul_le_mul_left 4 ih
        _ ≤ 2 ^ (4 * n) * 2 ^ 4 := by
          rw [mul_comm (2 ^ (4 * n)) (2 ^ 4), show (2 ^ 4 : ℕ) = 16 by norm_num]
          exact Nat.mul_le_mul_right _ (by norm_num)

private lemma mul_sq_le_two_pow_of_le_p2 {t : ℕ} (ht : 40 ≤ t) : 24000000 * t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 24000000 * (n + 1) ^ 2 ≤ 2 * (24000000 * n ^ 2) := by nlinarith
    rw [pow_succ 2 n, mul_comm (2 ^ n) 2]
    exact h1.trans (Nat.mul_le_mul_left 2 ih)

lemma sq_le_two_pow_of_four_le_p2 {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    rw [pow_succ 2 k, mul_comm (2 ^ k) 2]
    exact h1.trans (Nat.mul_le_mul_left 2 ih)

private lemma four_mul_le_two_pow_of_four_le_p2 {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  have h1 : 4 * n ≤ n ^ 2 := by nlinarith
  exact h1.trans (sq_le_two_pow_of_four_le_p2 hn)

lemma mul_two_thousand_le_two_pow_p2 {k : ℕ} (hk : 20 ≤ k) : 2000 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2000 * (n + 1) ≤ 2 * (2000 * n) := by omega
    rw [pow_succ 2 n, mul_comm (2 ^ n) 2]
    exact h1.trans (Nat.mul_le_mul_left 2 ih)

lemma c_tau_bounds_p2 :
    2 ≤ max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2 ∧ max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2 ≤ 3 := by
  have hlog_pos : 0 < Real.log (1 + 1 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ub : Real.log (1 + 1 / 2 : ℝ) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2)]
  have hlog_lb : (1 / 3 : ℝ) ≤ Real.log (1 + 1 / 2 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have hneg : Real.log (2 / 3 : ℝ) = -Real.log (1 + 1 / 2 : ℝ) := by
      rw [show (1 + 1 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith only [hsub, hneg]
  have h2 : (2 : ℝ) ≤ (Real.log (1 + 1 / 2 : ℝ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hlog_pos]; simpa only [one_div] using hlog_ub
  have h3 : (Real.log (1 + 1 / 2 : ℝ))⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ hlog_pos (by norm_num)]; simpa only [one_div] using hlog_lb
  exact ⟨h2.trans (le_max_left _ _), max_le h3 (by norm_num)⟩

lemma exp_neg_twenty_le_p2 : Real.exp (-20) ≤ 1 / 1048576 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h220 : (1048576 : ℝ) ≤ Real.exp 20 := by
    have hp := pow_le_pow_left₀ zero_le_two he2 20
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h220

lemma card_dyadicGrid_le_two_mul_logb_p2 {d : ℕ} (hd : 8 ≤ d) :
    ((dyadicGrid d).card : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := by
  have hc : ((dyadicGrid d).card : ℝ) ≤ (Nat.log 2 d : ℝ) + 1 := by
    exact_mod_cast card_dyadicGrid_le d
  have hpow : ((2 : ℝ) ^ Nat.log 2 d) ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnat : (Nat.log 2 d : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
  have hlb3 : 3 ≤ Real.logb 2 (d : ℝ) := three_le_logb_two_of_eight_le hd
  linarith only [hc, hnat, hlb3]

private lemma choose_le_two_pow_p2 {d p : ℕ} (hp : p ≤ d) : d.choose p ≤ 2 ^ d := by
  rw [← Nat.sum_range_choose d]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))

private lemma mainRate_le_of_params_aux {j m₀ k d₁ r₀ s₂ d₂ : ℕ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hd₁m : d₁ ≤ 2 ^ m₀)
    (hk_eq : k = 2 ^ j) (hd₁_eq : d₁ = 2 ^ k) (hr₀_eq : r₀ = 2 ^ (4 * j))
    (hs₂_eq : s₂ = 2 ^ (4 * m₀)) (hd₂_eq : d₂ = r₀ * s₂ ^ 2) :
    mainRate 3 s₂ d₁ d₂ ≤ 2 * (j : ℝ) + 2 := by
  have hm₀10 : 10 ≤ m₀ := by omega
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hs₂_pos_nat : 0 < s₂ := by rw [hs₂_eq]; positivity
  have hd₁_ge8 : 8 ≤ d₁ := by
    have h4 : 4 ≤ k := by
      rw [hk_eq]
      exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hd₁_eq]; exact (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) h4)
  have hs₂_pos : (0 : ℝ) < s₂ := by exact_mod_cast hs₂_pos_nat
  have hd₁_pos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  have hpsi12 : psi 3 s₂ d₁ d₂ ≤ 2 * (j : ℝ) + 1 := by
    have hch3_pos : (0 : ℝ) < d₁.choose 3 := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ d₁)
    have hch3_1 : (1 : ℝ) ≤ d₁.choose 3 := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ d₁)
    have hch3 : (d₁.choose 3 : ℝ) ≤ (d₁ : ℝ) ^ 3 := by
      have h1 : (d₁.choose 3 : ℝ) ≤ (d₁ : ℝ) ^ 3 / (Nat.factorial 3 : ℝ) :=
        Nat.choose_le_pow_div 3 d₁
      exact h1.trans (div_le_self (by positivity) (by norm_num))
    have hlog_ch : Real.log (Real.exp 1 * d₁.choose 3) ≤ 1 + 3 * (k : ℝ) := by
      have hm : Real.exp 1 * (d₁.choose 3 : ℝ) ≤ Real.exp 1 * (d₁ : ℝ) ^ 3 := by gcongr
      have hl := Real.log_le_log (mul_pos (Real.exp_pos 1) hch3_pos) hm
      rw [Real.log_mul (Real.exp_pos 1).ne' hch3_pos.ne', Real.log_exp,
        Real.log_mul (Real.exp_pos 1).ne' (pow_ne_zero 3 hd₁_pos.ne'), Real.log_exp,
        Real.log_pow] at hl
      rw [Real.log_mul (Real.exp_pos 1).ne' hch3_pos.ne', Real.log_exp]
      have hlogd₁ : Real.log (d₁ : ℝ) ≤ (k : ℝ) := by
        rw [hd₁_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        exact mul_le_of_le_one_right (Nat.cast_nonneg k) hlog2_le1
      push_cast at hl
      linarith only [hl, hlogd₁]
    have hrat : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 = r₀ := by
      rw [hd₂_eq]; push_cast; field_simp [hs₂_pos.ne']
    have h1_arg : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose 3) ≤
        (2 : ℝ) ^ (5 * j + 3) := by
      rw [hrat]
      have hnat_bd : 1 + r₀ * (4 * k) ≤ 2 ^ (5 * j + 3) := by
        rw [hr₀_eq, hk_eq]
        have h1 : 2 ^ (4 * j) * (4 * 2 ^ j) = 2 ^ (5 * j + 2) := by
          rw [show 4 * 2 ^ j = 2 ^ 2 * 2 ^ j by norm_num, ← pow_add, ← pow_add]
          congr 1; omega
        rw [h1, show 2 ^ (5 * j + 3) = 2 * 2 ^ (5 * j + 2) by rw [pow_succ, mul_comm]]
        have hpos : 1 ≤ 2 ^ (5 * j + 2) := Nat.one_le_pow _ 2 zero_lt_two
        omega
      have hk1 : (1 : ℝ) ≤ k := by rw [hk_eq]; exact_mod_cast Nat.one_le_pow j 2 zero_lt_two
      calc 1 + (r₀ : ℝ) * Real.log (Real.exp 1 * d₁.choose 3)
          ≤ 1 + (r₀ : ℝ) * (1 + 3 * (k : ℝ)) := by gcongr
        _ ≤ 1 + (r₀ : ℝ) * (4 * (k : ℝ)) := by gcongr; linarith only [hk1]
        _ ≤ (2 : ℝ) ^ (5 * j + 3) := by exact_mod_cast hnat_bd
    have hlog_arg :
        Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose 3)) ≤
          5 * (j : ℝ) + 3 := by
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d₁.choose 3) :=
        Real.log_nonneg (by nlinarith only [he2, hch3_1])
      have hpos_arg : 0 < 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose 3) := by
        have hdiv : 0 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := by positivity
        nlinarith only [hdiv, hlog_nn]
      have hl := Real.log_le_log hpos_arg h1_arg
      rw [Real.log_pow] at hl
      have h1 : ((5 * j + 3 : ℕ) : ℝ) * Real.log 2 ≤ (5 * j + 3 : ℕ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
      push_cast at h1 hl; linarith only [hl, h1]
    rw [psi_def]; linarith only [hlog_arg]
  have hpsi21 : psi s₂ 3 d₂ d₁ ≤ 1 := by
    have hs₂d₂ : s₂ ≤ d₂ := by
      have h1 : 1 ≤ r₀ := by rw [hr₀_eq]; exact Nat.one_le_pow _ 2 zero_lt_two
      rw [hd₂_eq]; nlinarith
    have hch_pos : (0 : ℝ) < d₂.choose s₂ := by exact_mod_cast Nat.choose_pos hs₂d₂
    have hch1 : (1 : ℝ) ≤ d₂.choose s₂ := by exact_mod_cast Nat.choose_pos hs₂d₂
    have hch_s2 := log_choose_le_mul_log_exp_mul_div hs₂d₂
    have hle_rs2 : Real.exp 1 * (d₂ : ℝ) / s₂ ≤ (2 : ℝ) ^ (5 * m₀ + 2) := by
      have hdr : (d₂ : ℝ) / s₂ = (r₀ : ℝ) * s₂ := by
        rw [hd₂_eq]; push_cast; field_simp [hs₂_pos.ne']
      have he4 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have hr0_le : r₀ ≤ 2 ^ m₀ := by rw [hr₀_eq]; exact Nat.pow_le_pow_right (by norm_num) h4j
      have hs₂_eq_r : (s₂ : ℝ) = (2 : ℝ) ^ (4 * m₀) := by rw [hs₂_eq]; push_cast; rfl
      calc Real.exp 1 * (d₂ : ℝ) / s₂ = Real.exp 1 * ((r₀ : ℝ) * s₂) := by
            rw [mul_div_assoc, hdr]
        _ ≤ 4 * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ (4 * m₀)) := by
            rw [hs₂_eq_r]; gcongr; exact_mod_cast hr0_le
        _ = (2 : ℝ) ^ (5 * m₀ + 2) := by
            rw [← pow_add, show m₀ + 4 * m₀ = 5 * m₀ by omega,
              show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, add_comm 2 (5 * m₀)]
    have hlog_rs2 : Real.log (Real.exp 1 * (d₂ : ℝ) / s₂) ≤ 5 * (m₀ : ℝ) + 2 := by
      have hpos : 0 < Real.exp 1 * (d₂ : ℝ) / s₂ :=
        div_pos (mul_pos (Real.exp_pos 1) (by exact_mod_cast (hs₂_pos_nat.trans_le hs₂d₂))) hs₂_pos
      have hl := Real.log_le_log hpos hle_rs2
      rw [Real.log_pow] at hl
      have h1 : ((5 * m₀ + 2 : ℕ) : ℝ) * Real.log 2 ≤ (5 * m₀ + 2 : ℕ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
      push_cast at hl h1; linarith only [hl, h1]
    have hlog_e_ch : Real.log (Real.exp 1 * d₂.choose s₂) ≤ (s₂ : ℝ) * (5 * (m₀ : ℝ) + 3) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
      have hs2_ge1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂_pos_nat
      have h1 : (s₂ : ℝ) * Real.log (Real.exp 1 * d₂ / s₂) ≤ (s₂ : ℝ) * (5 * (m₀ : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlog_rs2 hs₂_pos.le
      linarith only [hch_s2, h1, hs2_ge1]
    have h5m_le : 5 * m₀ + 3 ≤ 2 ^ m₀ := by
      have hm4 : 4 ≤ m₀ := by omega
      have h4m := four_mul_le_two_pow_of_four_le_p2 hm4
      have h_sq := sq_le_two_pow_of_four_le_p2 hm4
      nlinarith
    have hnat_exp : 6 * m₀ + 1 ≤ s₂ := by
      have h1 := sq_le_pow_four_mul_p2 m₀
      rw [hs₂_eq]; nlinarith
    have hlog_ech_nn : 0 ≤ Real.log (Real.exp 1 * d₂.choose s₂) :=
      Real.log_nonneg (by nlinarith only [he2, hch1])
    have h1_arg : 1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
        Real.exp (s₂ : ℝ) := by
      have hd1_le : (d₁ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast hd₁m
      have h5m_cast : 5 * (m₀ : ℝ) + 3 ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast h5m_le
      have hs₂_eq_r : (s₂ : ℝ) = (2 : ℝ) ^ (4 * m₀) := by rw [hs₂_eq]; push_cast; rfl
      have hd1_div : (d₁ : ℝ) / (3 : ℝ) ^ 2 ≤ d₁ := div_le_self hd₁_pos.le (by norm_num)
      have harg_pow : 1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) ≤
          (2 : ℝ) ^ (6 * m₀ + 1) := by
        calc 1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)
            ≤ 1 + (d₁ : ℝ) * ((s₂ : ℝ) * (5 * (m₀ : ℝ) + 3)) := by gcongr
          _ ≤ 1 + (2 : ℝ) ^ m₀ * ((2 : ℝ) ^ (4 * m₀) * (2 : ℝ) ^ m₀) := by
              rw [hs₂_eq_r]; gcongr
          _ = 1 + (2 : ℝ) ^ (6 * m₀) := by
              rw [← pow_add, ← pow_add, show m₀ + (4 * m₀ + m₀) = 6 * m₀ by omega]
          _ ≤ (2 : ℝ) ^ (6 * m₀ + 1) := by
              have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * m₀) := one_le_pow₀ one_le_two
              rw [pow_succ]; linarith
      have hp_le : (2 : ℝ) ^ (6 * m₀ + 1) ≤ (2 : ℝ) ^ s₂ :=
        pow_le_pow_right₀ one_le_two hnat_exp
      have hexp_pow : (2 : ℝ) ^ s₂ ≤ Real.exp (s₂ : ℝ) := by
        have hp := pow_le_pow_left₀ zero_le_two he2 s₂
        simpa [← Real.exp_nat_mul] using hp
      exact harg_pow.trans (hp_le.trans hexp_pow)
    have hlog_arg :
        Real.log (1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂)) ≤
          (s₂ : ℝ) := by
      have hpos : 0 < 1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) := by
        have hdiv : 0 ≤ (d₁ : ℝ) / (3 : ℝ) ^ 2 := by positivity
        nlinarith only [hdiv, hlog_ech_nn]
      simpa using Real.log_le_log hpos h1_arg
    rw [psi_def]
    calc (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (3 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂))
        ≤ (s₂ : ℝ)⁻¹ * (s₂ : ℝ) := mul_le_mul_of_nonneg_left hlog_arg (by positivity)
      _ = 1 := inv_mul_cancel₀ hs₂_pos.ne'
  rw [mainRate_def]
  exact (min_le_left _ _).trans ((add_le_add hpsi12 hpsi21).trans_eq (by ring))

lemma mainRate_le_of_params {j m₀ : ℕ} (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀)
    (hd₁m : 2 ^ 2 ^ j ≤ 2 ^ m₀) :
    mainRate 3 (2 ^ (4 * m₀)) (2 ^ 2 ^ j) (2 ^ (4 * j) * (2 ^ (4 * m₀)) ^ 2) ≤ 2 * (j : ℝ) + 2 :=
  mainRate_le_of_params_aux hj h4j hd₁m rfl rfl rfl rfl rfl

lemma priorMixture_real_le_of_forall_mem_p2 {s₁ s₂ d₁ d₂ : ℕ} {μ ε : ℝ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) {E : Set (Matrix (Fin d₁) (Fin d₂) ℝ)}
    (hE : ∀ S₁ : Finset (Fin d₁), S₁.card = s₁ →
      ∀ S₂ : Finset (Fin d₂), S₂.card = s₂ →
        (obsLaw (constSubmatrix S₁ S₂ μ)).real E ≤ ε) :
    (priorMixture s₁ s₂ d₁ d₂ μ).real E ≤ ε := by
  classical
  let P₁ := (Finset.univ : Finset (Fin d₁)).powersetCard s₁
  let P₂ := (Finset.univ : Finset (Fin d₂)).powersetCard s₂
  have hfin_sum : (∑ p ∈ P₁ ×ˢ P₂, obsLaw (constSubmatrix p.1 p.2 μ)) E =
      ∑ p ∈ P₁ ×ˢ P₂, obsLaw (constSubmatrix p.1 p.2 μ) E := by
    induction (P₁ ×ˢ P₂) using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [measureReal_def, priorMixture_def, smul_apply, hfin_sum, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp only [← measureReal_def]
  have hcard : (P₁ ×ˢ P₂).card = d₁.choose s₁ * d₂.choose s₂ := by
    simp [P₁, P₂, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hN_pos : (0 : ℝ) < (d₁.choose s₁ : ℝ) * d₂.choose s₂ := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hs₁) (Nat.choose_pos hs₂)
  have hsum_le : (∑ p ∈ P₁ ×ˢ P₂, (obsLaw (constSubmatrix p.1 p.2 μ)).real E) ≤
      ((d₁.choose s₁ : ℝ) * d₂.choose s₂) * ε := by
    calc ∑ p ∈ P₁ ×ˢ P₂, (obsLaw (constSubmatrix p.1 p.2 μ)).real E
        ≤ ∑ _p ∈ P₁ ×ˢ P₂, ε := Finset.sum_le_sum fun p hp ↦ by
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            exact hE p.1 (Finset.mem_powersetCard.mp hp1).2 p.2
              (Finset.mem_powersetCard.mp hp2).2
      _ = ((P₁ ×ˢ P₂).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((d₁.choose s₁ : ℝ) * d₂.choose s₂) * ε := by rw [hcard]; push_cast; rfl
  rw [← div_eq_inv_mul, div_le_iff₀ hN_pos]
  linarith only [hsum_le]

lemma risk_ge_of_priorMixture_le_p2 {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    (hs₁ : s₁ ≤ d₁) (hs₂ : s₂ ≤ d₂) {Δ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ}
    (hΔ : IsBinaryTest Δ)
    (hle : (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 1} ≤
      2 * (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} + 1 / 5) :
    (2 / 5 : ℝ) ≤ testRisk s₁ s₂ d₁ d₂ μ Δ := by
  have _ : IsProbabilityMeasure (priorMixture s₁ s₂ d₁ d₂ μ) :=
    isProbabilityMeasure_priorMixture hs₁ hs₂ μ
  have hr_null : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} ≤
      testRisk s₁ s₂ d₁ d₂ μ Δ := by
    have halt : 0 ≤ ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ,
        (obsLaw X.1).real {Y | Δ Y = 0} := by
      have _ : Nonempty (submatrixClass s₁ s₂ d₁ d₂ μ) :=
        (submatrixClass_nonempty hs₁ hs₂ μ).to_subtype
      exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg
    rw [testRisk_def]
    linarith only [halt]
  have hr_mix : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} +
      (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 0} ≤ testRisk s₁ s₂ d₁ d₂ μ Δ := by
    have hPπ : (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 0} ≤
        ⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | Δ Y = 0} := by
      refine priorMixture_real_le_of_forall_mem_p2 hs₁ hs₂ fun S₁ hS₁ S₂ hS₂ ↦ ?_
      have hbdd : BddAbove (Set.range fun X : submatrixClass s₁ s₂ d₁ d₂ μ ↦
          (obsLaw X.1).real {Y | Δ Y = 0}) :=
        ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩
      have hmem : constSubmatrix S₁ S₂ μ ∈ submatrixClass s₁ s₂ d₁ d₂ μ :=
        constSubmatrix_mem_submatrixClass hS₁ hS₂ μ
      exact le_ciSup hbdd ⟨constSubmatrix S₁ S₂ μ, hmem⟩
    rw [testRisk_def]
    linarith only [hPπ]
  have hsum_mix : (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 0} =
      1 - (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 1} := by
    rw [measureReal_eq_zero_of_isBinaryTest hΔ (priorMixture s₁ s₂ d₁ d₂ μ),
      measureReal_eq_one_of_isBinaryTest hΔ (priorMixture s₁ s₂ d₁ d₂ μ)]
  linarith only [hr_null, hr_mix, hsum_mix, hle]

/-! ### 2. Column-Mean and Row-Mean Projection Decomposition -/

/-- Column-mean projection component of `deltaStarParam` at dyadic candidate `(p₁, p₂)`. -/
noncomputable def deltaStarParamCol (p₁ p₂ d₁ d₂ : ℕ)
    (C_h₁ C_h₂ C_h₄' : ℝ) (Z : Matrix (Fin 1) (Fin d₂) ℝ) : ℝ :=
  if ubRate p₁ p₂ d₁ d₂ = phi p₁ p₂ d₁ d₂ then
    deltaA p₂ 1 d₂ 2 (C_h₁ * p₂ * Real.log (1 + (d₂ : ℝ) / (p₂ : ℝ) ^ 2)) C_h₂ Z
  else if ubRate p₁ p₂ d₁ d₂ = phi p₂ p₁ d₂ d₁ then 0
  else if ubRate p₁ p₂ d₁ d₂ = psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ then 0
  else if 1 ≤ (d₁ : ℝ) / (p₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose p₂) then 0
  else maxLinTest₁ p₂ (adaMaxLinCutoff C_h₄' p₂ d₂) Zᵀ

lemma isBinaryTest_deltaStarParamCol (p₁ p₂ d₁ d₂ : ℕ) (C_h₁ C_h₂ C_h₄' : ℝ) :
    IsBinaryTest (deltaStarParamCol p₁ p₂ d₁ d₂ C_h₁ C_h₂ C_h₄') := by
  unfold deltaStarParamCol
  split_ifs
  exacts [isBinaryTest_deltaA _ _ _ _ _ _, isBinaryTest_const_zero, isBinaryTest_const_zero,
    isBinaryTest_const_zero, isBinaryTest_comp_transpose (isBinaryTest_maxLinTest₁ _ _)]

/-- Maximum over the dyadic grid of the column-mean component `deltaStarParamCol`. -/
noncomputable def onColTest (d₁ d₂ : ℕ) (C_h₁ C_h₂ C_h₄' : ℝ)
    (Z : Matrix (Fin 1) (Fin d₂) ℝ) : ℝ :=
  finsetMaxTest (dyadicGrid d₁ ×ˢ dyadicGrid d₂)
    (fun p ↦ deltaStarParamCol p.1 p.2 d₁ d₂ C_h₁ C_h₂ C_h₄') Z

lemma isBinaryTest_onColTest (d₁ d₂ : ℕ) (C_h₁ C_h₂ C_h₄' : ℝ) :
    IsBinaryTest (onColTest d₁ d₂ C_h₁ C_h₂ C_h₄') :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_deltaStarParamCol _ _ _ _ _ _ _

lemma onColTest_colMeanMat_imp {d₁ d₂ : ℕ} (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1 →
      deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y = 1 := by
  intro h
  rw [onColTest, finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamCol _ _ _ _ _ _ _)]
    at h
  obtain ⟨p, hp_mem, hp1⟩ := h
  rw [deltaStarAda_def,
    finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _)]
  refine ⟨p, hp_mem, ?_⟩
  dsimp only [deltaStarParamCol] at hp1
  rw [deltaStarParam_def]; dsimp only
  split_ifs at hp1 with h1 h2 h3 h4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), deltaA_eq_colMeanMat]; exact hp1
  · simp at hp1
  · simp at hp1
  · simp at hp1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2),
      ite_eq_right_of_eq_false _ _ (eq_false h3), deltaDAda_def, deltaCAda_def, uAdaMax₂_def]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false h4), maxLinTest₁_transpose_eq_colMeanMat]
    exact hp1

/-- Row-mean projection component of `deltaStarParam` at dyadic candidate `(p₁, p₂)`. -/
noncomputable def deltaStarParamRow (p₁ p₂ d₁ d₂ : ℕ)
    (C_h₁' C_h₂ C_h₄ : ℝ) (Z : Matrix (Fin 1) (Fin d₁) ℝ) : ℝ :=
  if ubRate p₁ p₂ d₁ d₂ = phi p₁ p₂ d₁ d₂ then 0
  else if ubRate p₁ p₂ d₁ d₂ = phi p₂ p₁ d₂ d₁ then
    deltaA p₁ 1 d₁ 2 (C_h₁' * p₁ * Real.log (1 + (d₁ : ℝ) / (p₁ : ℝ) ^ 2)) C_h₂ Z
  else if ubRate p₁ p₂ d₁ d₂ = psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ then
    if 1 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p₁) then 0
    else maxLinTest₁ p₁ (adaMaxLinCutoff C_h₄ p₁ d₁) Zᵀ
  else 0

lemma isBinaryTest_deltaStarParamRow (p₁ p₂ d₁ d₂ : ℕ) (C_h₁' C_h₂ C_h₄ : ℝ) :
    IsBinaryTest (deltaStarParamRow p₁ p₂ d₁ d₂ C_h₁' C_h₂ C_h₄) := by
  unfold deltaStarParamRow
  split_ifs
  exacts [isBinaryTest_const_zero, isBinaryTest_deltaA _ _ _ _ _ _,
    isBinaryTest_const_zero, isBinaryTest_comp_transpose (isBinaryTest_maxLinTest₁ _ _),
    isBinaryTest_const_zero]

/-- Maximum over the dyadic grid of the row-mean component `deltaStarParamRow`. -/
noncomputable def onRowTest (d₁ d₂ : ℕ) (C_h₁' C_h₂ C_h₄ : ℝ)
    (Z : Matrix (Fin 1) (Fin d₁) ℝ) : ℝ :=
  finsetMaxTest (dyadicGrid d₁ ×ˢ dyadicGrid d₂)
    (fun p ↦ deltaStarParamRow p.1 p.2 d₁ d₂ C_h₁' C_h₂ C_h₄) Z

lemma isBinaryTest_onRowTest (d₁ d₂ : ℕ) (C_h₁' C_h₂ C_h₄ : ℝ) :
    IsBinaryTest (onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄) :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_deltaStarParamRow _ _ _ _ _ _ _

lemma onRowTest_rowMeanMat_imp {d₁ d₂ : ℕ} (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1 →
      deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y = 1 := by
  intro h
  rw [onRowTest, finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamRow _ _ _ _ _ _ _)]
    at h
  obtain ⟨p, hp_mem, hp1⟩ := h
  rw [deltaStarAda_def,
    finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _)]
  refine ⟨p, hp_mem, ?_⟩
  dsimp only [deltaStarParamRow] at hp1
  rw [deltaStarParam_def]; dsimp only
  split_ifs at hp1 with h1 h2 h3 h4
  · simp at hp1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), deltaB_eq_rowMeanMat]
    exact hp1
  · simp at hp1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2),
      ite_eq_left_of_eq_true _ _ (eq_true h3), deltaCAda_def,
      ite_eq_right_of_eq_false _ _ (eq_false h4), maxLinTest₁_eq_rowMeanMat]
    exact hp1
  · simp at hp1

/-- Predicate selecting dyadic grid pairs `(p₁, p₂)` routed to row-sparse `deltaCAda` truncated
$\chi^2$ testing. -/
def isCTrBranch (d₁ d₂ : ℕ) (p : ℕ × ℕ) : Prop :=
  ubRate p.1 p.2 d₁ d₂ ≠ phi p.1 p.2 d₁ d₂ ∧
    ubRate p.1 p.2 d₁ d₂ ≠ phi p.2 p.1 d₂ d₁ ∧
    ubRate p.1 p.2 d₁ d₂ = psi p.1 p.2 d₁ d₂ + beta p.2 p.1 d₂ d₁ ∧
    1 ≤ (d₂ : ℝ) / (p.2 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p.1)

/-- Predicate selecting dyadic grid pairs `(p₁, p₂)` routed to column-sparse `deltaDAda` truncated
$\chi^2$ testing. -/
def isDTrBranch (d₁ d₂ : ℕ) (p : ℕ × ℕ) : Prop :=
  ubRate p.1 p.2 d₁ d₂ ≠ phi p.1 p.2 d₁ d₂ ∧
    ubRate p.1 p.2 d₁ d₂ ≠ phi p.2 p.1 d₂ d₁ ∧
    ubRate p.1 p.2 d₁ d₂ ≠ psi p.1 p.2 d₁ d₂ + beta p.2 p.1 d₂ d₁ ∧
    1 ≤ (d₁ : ℝ) / (p.1 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose p.2)

lemma isDTrBranch_def {d₁ d₂ : ℕ} {p : ℕ × ℕ} :
    isDTrBranch d₁ d₂ p ↔
      ubRate p.1 p.2 d₁ d₂ ≠ phi p.1 p.2 d₁ d₂ ∧
        ubRate p.1 p.2 d₁ d₂ ≠ phi p.2 p.1 d₂ d₁ ∧
        ubRate p.1 p.2 d₁ d₂ ≠ psi p.1 p.2 d₁ d₂ + beta p.2 p.1 d₂ d₁ ∧
        1 ≤ (d₁ : ℝ) / (p.1 : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose p.2) := Iff.rfl

/-- Dyadic grid pairs satisfying `isCTrBranch d₁ d₂`. -/
noncomputable def cTrGrid (d₁ d₂ : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (dyadicGrid d₁ ×ˢ dyadicGrid d₂).filter (isCTrBranch d₁ d₂)

/-- Dyadic grid pairs satisfying `isDTrBranch d₁ d₂`. -/
noncomputable def dTrGrid (d₁ d₂ : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (dyadicGrid d₁ ×ˢ dyadicGrid d₂).filter (isDTrBranch d₁ d₂)

lemma mem_cTrGrid_iff {d₁ d₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ cTrGrid d₁ d₂ ↔ p ∈ dyadicGrid d₁ ×ˢ dyadicGrid d₂ ∧ isCTrBranch d₁ d₂ p := by
  classical simp [cTrGrid]

lemma mem_dTrGrid_iff {d₁ d₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ dTrGrid d₁ d₂ ↔ p ∈ dyadicGrid d₁ ×ˢ dyadicGrid d₂ ∧ isDTrBranch d₁ d₂ p := by
  classical simp [dTrGrid]

/-- Union of row-sparse adaptive truncated $\chi^2$ rejection events over `cTrGrid d₁ d₂`. -/
noncomputable def cTrEvent (d₁ d₂ : ℕ) (C_h₃ : ℝ) : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  let C_τ := max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2
  ⋃ p ∈ cTrGrid d₁ d₂,
    {Y | maxTruncChiSqTest₁ p.1 (tauAdaMax₁ C_τ p.1 p.2 d₁ d₂)
      (uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂) Y = 1}

/-- Union of column-sparse adaptive truncated $\chi^2$ rejection events over `dTrGrid d₁ d₂`. -/
noncomputable def dTrEvent (d₁ d₂ : ℕ) (C_h₃' : ℝ) : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
  let C_τ := max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2
  ⋃ p ∈ dTrGrid d₁ d₂,
    {Y | maxTruncChiSqTest₁ p.2 (tauAdaMax₁ C_τ p.2 p.1 d₂ d₁)
      (uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁) Yᵀ = 1}

lemma dTrEvent_def (d₁ d₂ : ℕ) (C_h₃' : ℝ) :
    dTrEvent d₁ d₂ C_h₃' =
      ⋃ p ∈ dTrGrid d₁ d₂,
        {Y | maxTruncChiSqTest₁ p.2
          (tauAdaMax₁ (max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2) p.2 p.1 d₂ d₁)
          (uAdaMax₁ C_h₃' (max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2) p.2 p.1 d₂ d₁) Yᵀ = 1} :=
  (rfl)

lemma measurableSet_cTrEvent (d₁ d₂ : ℕ) (C_h₃ : ℝ) :
    MeasurableSet (cTrEvent d₁ d₂ C_h₃) := by
  refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
  exact (measurable_maxTruncChiSqTest₁ _ _ _) (measurableSet_singleton 1)

lemma measurableSet_dTrEvent (d₁ d₂ : ℕ) (C_h₃' : ℝ) :
    MeasurableSet (dTrEvent d₁ d₂ C_h₃') := by
  refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
  exact ((measurable_maxTruncChiSqTest₁ _ _ _).comp (by fun_prop)) (measurableSet_singleton 1)

lemma deltaStarAda_eq_one_subset {d₁ d₂ : ℕ}
    (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    {Y : Matrix (Fin d₁) (Fin d₂) ℝ |
      deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y = 1} ⊆
      {Y | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1} ∪
        {Y | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1} ∪
        cTrEvent d₁ d₂ C_h₃ ∪ dTrEvent d₁ d₂ C_h₃' := by
  intro Y hY
  rw [Set.mem_ofPred_eq, deltaStarAda_def,
    finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _)] at hY
  obtain ⟨p, hp_mem, hp1⟩ := hY
  rw [deltaStarParam_def] at hp1
  dsimp only at hp1
  split_ifs at hp1 with h1 h2 h3
  · refine Or.inl (Or.inl (Or.inl ?_))
    rw [Set.mem_ofPred_eq, onColTest,
      finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamCol _ _ _ _ _ _ _)]
    refine ⟨p, hp_mem, ?_⟩
    dsimp only [deltaStarParamCol]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ← deltaA_eq_colMeanMat]
    exact hp1
  · refine Or.inl (Or.inl (Or.inr ?_))
    rw [Set.mem_ofPred_eq, onRowTest,
      finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamRow _ _ _ _ _ _ _)]
    refine ⟨p, hp_mem, ?_⟩
    dsimp only [deltaStarParamRow]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), ← deltaB_eq_rowMeanMat]
    exact hp1
  · rw [deltaCAda_def] at hp1
    split_ifs at hp1 with hr
    · refine Or.inl (Or.inr ?_)
      refine Set.mem_biUnion ?_ hp1
      exact mem_cTrGrid_iff.mpr ⟨hp_mem, ⟨h1, h2, h3, hr⟩⟩
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [Set.mem_ofPred_eq, onRowTest,
        finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamRow _ _ _ _ _ _ _)]
      refine ⟨p, hp_mem, ?_⟩
      dsimp only [deltaStarParamRow]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_left_of_eq_true _ _ (eq_true h3),
        ite_eq_right_of_eq_false _ _ (eq_false hr), ← maxLinTest₁_eq_rowMeanMat]
      exact hp1
  · rw [deltaDAda_def, deltaCAda_def, uAdaMax₂_def] at hp1
    dsimp only at hp1
    split_ifs at hp1 with hr
    · refine Or.inr ?_
      refine Set.mem_biUnion ?_ hp1
      exact mem_dTrGrid_iff.mpr ⟨hp_mem, ⟨h1, h2, h3, hr⟩⟩
    · refine Or.inl (Or.inl (Or.inl ?_))
      rw [Set.mem_ofPred_eq, onColTest,
        finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParamCol _ _ _ _ _ _ _)]
      refine ⟨p, hp_mem, ?_⟩
      dsimp only [deltaStarParamCol]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h3),
        ite_eq_right_of_eq_false _ _ (eq_false hr), ← maxLinTest₁_transpose_eq_colMeanMat]
      exact hp1

/-! ### 3. Shared Truncated $\chi^2$ Helpers and `cTrEvent` Bound -/

lemma psi_self_add_beta_eq_phi_p2 {d₁ d₂ s₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    psi d₁ s₂ d₁ d₂ + beta s₂ d₁ d₂ d₁ = phi d₁ s₂ d₁ d₂ := by
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hb0 : beta s₂ d₁ d₂ d₁ = 0 := by
    rw [beta_def, Nat.choose_self, Nat.cast_one, Real.log_one, mul_zero, ite_self]
  rw [hb0, add_zero, psi_def, phi_def, Nat.choose_self, Nat.cast_one, mul_one, Real.log_exp,
    mul_one]
  congr 1; field_simp [hd₁p.ne']

lemma half_le_div_mul_log_choose_of_lt_p2 {p₁ p₂ d₁ d₂ : ℕ} (hd₁ : 8 ≤ d₁) (hp₁ : 1 ≤ p₁)
    (hp₁_lt : p₁ < d₁)
    (hr1 : 1 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p₁)) :
    (1 / 2 : ℝ) ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (d₁.choose p₁ : ℝ) := by
  have hch_ge : d₁ ≤ d₁.choose p₁ := le_choose_of_lt hp₁ hp₁_lt
  have he8 : Real.exp 1 ≤ (d₁.choose p₁ : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 8)).le.trans
      (by exact_mod_cast hd₁.trans hch_ge)
  have hlog_ge1 : 1 ≤ Real.log (d₁.choose p₁ : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) he8
  have hch_pos : (0 : ℝ) < d₁.choose p₁ := lt_of_lt_of_le (Real.exp_pos 1) he8
  have hle2 : Real.log (Real.exp 1 * d₁.choose p₁) ≤ 2 * Real.log (d₁.choose p₁ : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
    linarith only [hlog_ge1]
  have hmul := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2)
  linarith only [hr1, hmul]

private lemma sum_truncSqTerm_add_constSubmatrix_col {d₁ d₂ : ℕ} (J₁ S₁ : Finset (Fin d₁))
    (S₂ : Finset (Fin d₂)) (μ τ : ℝ) (E : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) =
      (∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)) +
        ((∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
          ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)) := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  rw [← Finset.sum_add_sum_compl S₂
      (f := fun j ↦ truncSqTerm τ (submatrixColMean J₁ j (E + X))),
    ← Finset.sum_add_sum_compl S₂ (f := fun j ↦ truncSqTerm τ (submatrixColMean J₁ j E))]
  have hcompl : (∑ j ∈ S₂ᶜ, truncSqTerm τ (submatrixColMean J₁ j (E + X))) =
      ∑ j ∈ S₂ᶜ, truncSqTerm τ (submatrixColMean J₁ j E) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ S₂ := Finset.mem_compl.mp hj
    have hX0 : submatrixColMean J₁ j X = 0 := by simp [X, submatrixColMean_apply, hj']
    have hadd : submatrixColMean J₁ j (E + X) =
        submatrixColMean J₁ j E + submatrixColMean J₁ j X := by
      simp only [submatrixColMean_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
    rw [hadd, hX0, add_zero]
  rw [hcompl]; ring

lemma sum_truncSqTerm_add_constSubmatrix_row_p2 {d₁ d₂ : ℕ} (S₁ : Finset (Fin d₁))
    (S₂ J₂ : Finset (Fin d₂)) (μ τ : ℝ) (E : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (∑ i : Fin d₁, truncSqTerm τ (submatrixColMean J₂ i (E + constSubmatrix S₁ S₂ μ)ᵀ)) =
      (∑ i : Fin d₁, truncSqTerm τ (submatrixColMean J₂ i Eᵀ)) +
        ((∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ (E + constSubmatrix S₁ S₂ μ))) -
          ∑ i ∈ S₁, truncSqTerm τ (submatrixRowMean i J₂ E)) := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  have hrow (i : Fin d₁) (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
      submatrixColMean J₂ i Mᵀ = submatrixRowMean i J₂ M :=
    (submatrixRowMean_eq_submatrixColMean_transpose i J₂ M).symm
  simp_rw [hrow]
  rw [← Finset.sum_add_sum_compl S₁
      (f := fun i ↦ truncSqTerm τ (submatrixRowMean i J₂ (E + X))),
    ← Finset.sum_add_sum_compl S₁ (f := fun i ↦ truncSqTerm τ (submatrixRowMean i J₂ E))]
  have hcompl : (∑ i ∈ S₁ᶜ, truncSqTerm τ (submatrixRowMean i J₂ (E + X))) =
      ∑ i ∈ S₁ᶜ, truncSqTerm τ (submatrixRowMean i J₂ E) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ S₁ := Finset.mem_compl.mp hi
    have hX0 : submatrixRowMean i J₂ X = 0 := by simp [X, submatrixRowMean_apply, hi']
    have hadd : submatrixRowMean i J₂ (E + X) =
        submatrixRowMean i J₂ E + submatrixRowMean i J₂ X := by
      simp only [submatrixRowMean_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
    rw [hadd, hX0, add_zero]
  rw [hcompl]; ring

private lemma cTr_pair_mean_var_bd_p2 {j r₀ B_nat s₂ d₂ S₂_card : ℕ} {τ w A g : ℝ}
    (hj : 20 ≤ j) (hr₀_eq : r₀ = 2 ^ (4 * j)) (hd₂_eq : d₂ = r₀ * s₂ ^ 2)
    (hs₂_eq_B4 : s₂ = B_nat ^ 4) (hs₂_pos : (0 : ℝ) < s₂) (hB_pos : (0 : ℝ) < B_nat)
    (hS₂ : S₂_card = s₂) (hw_ge1 : 1 ≤ w) (hw_pos : 0 < w)
    (hA_def : A = (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2))
    (hg_def : g = (1 / 2 : ℝ) * (√(A * w) + w))
    (hexp_1_16 : Real.exp (τ ^ 2 / 16) ≤ (B_nat : ℝ) ^ 2) :
    74 * (S₂_card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2 ∧
      2304 * (S₂_card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤ 9216 / (B_nat : ℝ) ^ 2 := by
  have hr0_ge : (296 : ℝ) ≤ √(r₀ : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]
    have h280 : 296 ^ 2 ≤ r₀ := by
      rw [hr₀_eq]; exact (by norm_num : 296 ^ 2 ≤ 2 ^ 80).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h280
  have hd2_eq : (d₂ : ℝ) = (r₀ : ℝ) * (s₂ : ℝ) ^ 2 := by rw [hd₂_eq]; push_cast; rfl
  have hg_lo : (1 / 2 : ℝ) * √(r₀ : ℝ) * (s₂ : ℝ) * Real.exp (-τ ^ 2 / 4) * √w ≤ g := by
    have hA_eq : √(A * w) = √(r₀ : ℝ) * (s₂ : ℝ) * Real.exp (-τ ^ 2 / 4) * √w := by
      have hexp_sq : Real.exp (-τ ^ 2 / 2) = (Real.exp (-τ ^ 2 / 4)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hrew : A * w = (r₀ : ℝ) * (((s₂ : ℝ) * Real.exp (-τ ^ 2 / 4)) ^ 2) * w := by
        rw [hA_def, hd2_eq, hexp_sq]; ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      ring
    rw [hg_def, hA_eq]; linarith only [hw_pos]
  have hexp_316 : Real.exp (-7 * τ ^ 2 / 16) ≤ Real.exp (-τ ^ 2 / 4) := by
    rw [Real.exp_le_exp]; linarith only [sq_nonneg τ]
  have hsqrt_w : 1 ≤ √w := (Real.le_sqrt' zero_lt_one).mpr (by linarith only [hw_ge1])
  have hmean_le : 74 * (S₂_card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2 := by
    rw [hS₂]
    calc 74 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16)
        = (1 / 4 : ℝ) * 296 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) * 1 := by ring
      _ ≤ (1 / 4 : ℝ) * √(r₀ : ℝ) * (s₂ : ℝ) * Real.exp (-τ ^ 2 / 4) * √w := by gcongr
      _ ≤ g / 2 := by linarith only [hg_lo]
  have hg2_lo : (1 / 4 : ℝ) * ((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) ≤ g ^ 2 := by
    have hA_nn : 0 ≤ A := by rw [hA_def]; positivity
    have h1' : (1 / 2 : ℝ) * √(A * w) ≤ g := by rw [hg_def]; linarith only [hw_pos]
    have h2 := pow_le_pow_left₀ (by positivity) h1' 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_nn hw_pos.le)] at h2
    rw [← hA_def]; linarith only [h2]
  have hexp_split : Real.exp (-7 * τ ^ 2 / 16) =
      Real.exp (-τ ^ 2 / 2) * Real.exp (τ ^ 2 / 16) := by
    rw [← Real.exp_add]; congr 1; ring
  have hr0_1 : (1 : ℝ) ≤ r₀ := by rw [hr₀_eq]; exact_mod_cast Nat.one_le_pow _ 2 zero_lt_two
  have hs2_B4 : (s₂ : ℝ) = (B_nat : ℝ) ^ 4 := by rw [hs₂_eq_B4]; push_cast; rfl
  have hd2_pos : (0 : ℝ) < d₂ := by
    rw [hd2_eq]; exact mul_pos (by linarith only [hr0_1]) (sq_pos_of_pos hs₂_pos)
  have hvar_bd : 2304 * (S₂_card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤
      9216 / (B_nat : ℝ) ^ 2 := by
    rw [hS₂]
    calc 2304 * (s₂ : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2
        ≤ 2304 * (s₂ : ℝ) * (Real.exp (-τ ^ 2 / 2) * Real.exp (τ ^ 2 / 16)) /
            ((1 / 4 : ℝ) * ((r₀ : ℝ) * (s₂ : ℝ) ^ 2 * Real.exp (-τ ^ 2 / 2) * w)) := by
          rw [hexp_split, ← hd2_eq]
          exact div_le_div_of_nonneg_left (by positivity)
            (mul_pos (by positivity) (mul_pos (mul_pos hd2_pos (Real.exp_pos _)) hw_pos)) hg2_lo
      _ = 9216 * Real.exp (τ ^ 2 / 16) / ((r₀ : ℝ) * (s₂ : ℝ) * w) := by
          field_simp [hs₂_pos.ne', (Real.exp_pos (-τ ^ 2 / 2)).ne', hw_pos.ne']; ring
      _ ≤ 9216 * (B_nat : ℝ) ^ 2 / (1 * (B_nat : ℝ) ^ 4 * 1) := by rw [hs2_B4]; gcongr
      _ = 9216 / (B_nat : ℝ) ^ 2 := by field_simp [hB_pos.ne']
  exact ⟨hmean_le, hvar_bd⟩

private lemma cTr_pair_finset_union_le {d₁ d₂ p₁ B_nat : ℕ}
    {S₁ : Finset (Fin d₁)} {S₂ : Finset (Fin d₂)}
    {μ τ g u₀ u_thresh lb1 lb2 : ℝ} (hp1_1 : 1 ≤ p₁)
    (hτ1 : 1 ≤ τ) (hu₀_nn : 0 ≤ u₀)
    (hv₀_cond : 2 * (2 + (1 / 2 : ℝ) * (((6 - 2 : ℝ) / (2 * 6)) ^ 3)⁻¹) ≤ 31)
    (hg_pos : 0 < g)
    (hu_null_bd : √(2 * 31 * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u₀) + 6 * u₀ ≤ u_thresh - g)
    (hexp_u₀ : Real.exp (-u₀) ≤ ((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹ * (1 / 1048576))
    (hmτ : ∀ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p₁,
      ∀ j₀ ∈ S₂, 16 * |submatrixColMean J₁ j₀ (constSubmatrix S₁ S₂ μ)| ≤ τ)
    (hmean_le : 74 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) ≤ g / 2)
    (hvar_bd : 2304 * (S₂.card : ℝ) * Real.exp (-7 * τ ^ 2 / 16) / g ^ 2 ≤
      9216 / (B_nat : ℝ) ^ 2)
    (hch_pos : (0 : ℝ) < d₁.choose p₁) (hlb1_pos : 0 < lb1) (hlb2_pos : 0 < lb2) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      (⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p₁,
        ({E | u_thresh - g ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)} ∪
          {E | g ≤ (∑ j ∈ S₂,
              truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
            ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)})) ≤
      (lb1 * lb2)⁻¹ * (1 / 1048576) + (d₁.choose p₁ : ℝ) * (9216 / (B_nat : ℝ) ^ 2) := by
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hterm_J1 : ∀ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p₁,
      P₀.real ({E | u_thresh - g ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)} ∪
          {E | g ≤ (∑ j ∈ S₂,
              truncSqTerm τ (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))) -
            ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)}) ≤
        ((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹ * (1 / 1048576) + 9216 / (B_nat : ℝ) ^ 2 := by
    intro J₁ hJ₁
    have hJ₁_ne : J₁.Nonempty :=
      Finset.card_pos.mp ((Finset.mem_powersetCard.mp hJ₁).2 ▸ hp1_1)
    have hnull1 : P₀.real
        {E | u_thresh - g ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)} ≤
        Real.exp (-u₀) := by
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (prob_sum_truncSqTerm_null_le_of_bounds hJ₁_ne hτ1 (by norm_num) hv₀_cond hu₀_nn)
      intro E hE
      exact hu_null_bd.trans hE
    have hshift1 := (prob_sub_sum_truncSqTerm_ge_le_p2 hJ₁_ne S₁ S₂ hτ1
      (hmτ J₁ hJ₁) hg_pos hmean_le).trans hvar_bd
    exact (measureReal_union_le _ _).trans (add_le_add (hnull1.trans hexp_u₀) hshift1)
  have hcard_J : (((Finset.univ : Finset (Fin d₁)).powersetCard p₁).card : ℝ) =
      d₁.choose p₁ := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc ∑ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p₁, P₀.real _
      ≤ ∑ _J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p₁,
          (((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹ * (1 / 1048576) + 9216 / (B_nat : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm_J1
    _ = (d₁.choose p₁ : ℝ) *
          (((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹ * (1 / 1048576) + 9216 / (B_nat : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_J]
    _ = (lb1 * lb2)⁻¹ * (1 / 1048576) + (d₁.choose p₁ : ℝ) * (9216 / (B_nat : ℝ) ^ 2) := by
        rw [mul_add]; congr 1
        rw [← mul_assoc (d₁.choose p₁ : ℝ)]; congr 1
        refine mul_left_cancel₀ (mul_ne_zero hlb1_pos.ne' hlb2_pos.ne') ?_
        calc (lb1 * lb2) * ((d₁.choose p₁ : ℝ) * ((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹)
            = ((d₁.choose p₁ : ℝ) * lb1 * lb2) * ((d₁.choose p₁ : ℝ) * lb1 * lb2)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀
                (mul_ne_zero (mul_ne_zero hch_pos.ne' hlb1_pos.ne') hlb2_pos.ne')
          _ = (lb1 * lb2) * (lb1 * lb2)⁻¹ :=
              (mul_inv_cancel₀ (mul_ne_zero hlb1_pos.ne' hlb2_pos.ne')).symm

private lemma prob_cTrEvent_pair_le {j m₀ k d₁ r₀ B_nat s₂ d₂ : ℕ} {C_h₃ μ : ℝ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hm₀_d1 : 10 * d₁ ≤ m₀) (hμ0 : 0 < μ) (hCh₃ : 0 < C_h₃)
    (hL₀_ch : 50 * |Real.log (2 / C_h₃)| ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_num : 500 ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_d1 : 2 * (d₁ : ℝ) ^ 2 ≤ Real.log (4 * (m₀ : ℝ)))
    (hτ_μ : 2304 * μ ^ 2 ≤ (k : ℝ))
    (hk_eq : k = 2 ^ j) (hd₁_eq : d₁ = 2 ^ k) (hr₀_eq : r₀ = 2 ^ (4 * j))
    (hB_eq : B_nat = 2 ^ m₀) (hs₂_eq : s₂ = 2 ^ (4 * m₀)) (hd₂_eq : d₂ = r₀ * s₂ ^ 2)
    (S₁ : Finset (Fin d₁)) (hS₁ : S₁.card = 3)
    (S₂ : Finset (Fin d₂)) (hS₂ : S₂.card = s₂)
    {C_τ : ℝ} (hCτ2 : 2 ≤ C_τ) (hCτ3 : C_τ ≤ 3) (hCτ_inv : (Real.log (1 + 1 / 2 : ℝ))⁻¹ ≤ C_τ)
    (hd₁_ge8 : 8 ≤ d₁) (hd₂_ge8 : 8 ≤ d₂)
    (hs₂_pos : (0 : ℝ) < s₂) (hB_pos : (0 : ℝ) < B_nat) (hB_gt1 : (1 : ℝ) < B_nat)
    (hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ)) (hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ))
    (hlb2_ge : 4 * (m₀ : ℝ) ≤ Real.logb 2 (d₂ : ℝ))
    (p : ℕ × ℕ) (hp : p ∈ cTrGrid d₁ d₂) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {E | ∃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
        uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ <
          ∑ j : Fin d₂, truncSqTerm (tauAdaMax₁ C_τ p.1 p.2 d₁ d₂)
            (submatrixColMean J₁ j (E + constSubmatrix S₁ S₂ μ))} ≤
      (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (1 / 1048576) +
        (d₁.choose p.1 : ℝ) * (9216 / (B_nat : ℝ) ^ 2) := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  have hm₀_pos : 0 < m₀ := by omega
  have hs₂_eq_B4 : s₂ = B_nat ^ 4 := by rw [hs₂_eq, hB_eq, ← pow_mul, mul_comm]
  have hd₂_pow : d₂ = 2 ^ (4 * j + 8 * m₀) := by
    rw [hd₂_eq, hr₀_eq, hs₂_eq, ← pow_mul, ← pow_add]; congr 1; omega
  obtain ⟨hp_prod, hp_br⟩ := mem_cTrGrid_iff.mp hp
  obtain ⟨hp1_dyad, hp2_dyad⟩ := Finset.mem_product.mp hp_prod
  obtain ⟨h1, _, h3, hr⟩ := hp_br
  have hp1_1 : 1 ≤ p.1 := pos_of_mem_dyadicGrid (by omega) hp1_dyad
  have hp1_d : p.1 ≤ d₁ := le_of_mem_dyadicGrid hp1_dyad
  have hp1_lt : p.1 < d₁ := lt_of_le_of_ne hp1_d fun heq ↦
    h1 (h3.trans (by rw [heq]; exact psi_self_add_beta_eq_phi_p2 (by omega)))
  have hp2_1 : 1 ≤ p.2 := pos_of_mem_dyadicGrid (by omega) hp2_dyad
  have hch_pos : (0 : ℝ) < d₁.choose p.1 := by exact_mod_cast Nat.choose_pos hp1_d
  have hch1 : (1 : ℝ) ≤ d₁.choose p.1 := by exact_mod_cast Nat.choose_pos hp1_d
  let τ := tauAdaMax₁ C_τ p.1 p.2 d₁ d₂
  let L := Real.log ((d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))
  let w :=
    Real.log (2 / C_h₃ * (d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))
  let A := (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2)
  let g := (1 / 2 : ℝ) * (√(A * w) + w)
  let r := (d₂ : ℝ) / (p.2 : ℝ) ^ 2
  have h4m₀_pos : (0 : ℝ) < 4 * (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < 4 * m₀)
  have hlb1_pos : 0 < Real.logb 2 (d₁ : ℝ) := by linarith only [hlb1]
  have hlb2_pos : 0 < Real.logb 2 (d₂ : ℝ) := by linarith only [hlb2]
  have hL_ge_base : Real.log (4 * (m₀ : ℝ)) ≤ L := by
    have hprod : 4 * (m₀ : ℝ) ≤
        (d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by
      have h3' : (1 : ℝ) ≤ (d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) := by
        nlinarith only [hch1, hlb1]
      calc 4 * (m₀ : ℝ) = 1 * (4 * (m₀ : ℝ)) := (one_mul _).symm
        _ ≤ ((d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ)) * Real.logb 2 (d₂ : ℝ) :=
            mul_le_mul h3' hlb2_ge (by positivity) (by linarith only [h3'])
    exact Real.log_le_log h4m₀_pos hprod
  have hL_500 : 500 ≤ L := hL₀_num.trans hL_ge_base
  have hL_abs : 50 * |Real.log (2 / C_h₃)| ≤ L := hL₀_ch.trans hL_ge_base
  have hL_d1 : 2 * (d₁ : ℝ) ^ 2 ≤ L := hL₀_d1.trans hL_ge_base
  have hw_eq : w = Real.log (2 / C_h₃) + L := by
    have h2C_pos : (0 : ℝ) < 2 / C_h₃ := div_pos two_pos hCh₃
    have hprod_pos : 0 < (d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) :=
      mul_pos (mul_pos hch_pos hlb1_pos) hlb2_pos
    dsimp [w, L]
    rw [mul_assoc (2 / C_h₃), mul_assoc (2 / C_h₃), Real.log_mul h2C_pos.ne' hprod_pos.ne']
  have hw_ge : (49 / 50 : ℝ) * L ≤ w := by
    have hsub := neg_abs_le (Real.log (2 / C_h₃))
    linarith only [hw_eq, hL_abs, hsub]
  have hw_pos : 0 < w := by linarith only [hw_ge, hL_500]
  have hw_ge1 : 1 ≤ w := by linarith only [hw_ge, hL_500]
  have hτ1 : 1 ≤ τ :=
    one_le_tauAdaMax₁ (by norm_num : (0 : ℝ) < 1 / 2) hp1_d hd₁_ge8 hd₂_ge8
      (half_le_div_mul_log_choose_of_lt_p2 hd₁_ge8 hp1_1 hp1_lt hr) hCτ_inv
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
  have hτ_sq : τ ^ 2 = C_τ * Real.log (1 + r * L) := by
    dsimp [τ, r, L]; rw [tauAdaMax₁_def, Real.sq_sqrt]
    exact mul_nonneg (by linarith only [hCτ2]) (Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (by linarith only [hL_500]))))
  have hsub : {E : Matrix (Fin d₁) (Fin d₂) ℝ |
      ∃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
        uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ <
          ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j (E + X))} ⊆
      ⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
        ({E | uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ - g ≤
            ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j E)} ∪
          {E | g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + X))) -
            ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)}) := by
    intro E ⟨J₁, hJ₁, hgt⟩
    refine Set.mem_biUnion hJ₁ ?_
    have hdecomp := sum_truncSqTerm_add_constSubmatrix_col J₁ S₁ S₂ μ τ E
    by_cases hshift : g ≤ (∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j (E + X))) -
        ∑ j ∈ S₂, truncSqTerm τ (submatrixColMean J₁ j E)
    · exact Or.inr hshift
    · left; push Not at hshift; dsimp only [Set.mem_ofPred_eq]; linarith only [hgt, hdecomp, hshift]
  let u₀ : ℝ := (11 / 10 : ℝ) * w
  have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; positivity
  have hv₀_cond : 2 * (2 + (1 / 2 : ℝ) * (((6 - 2 : ℝ) / (2 * 6)) ^ 3)⁻¹) ≤ 31 := by norm_num
  have hu_null_bd : √(2 * 31 * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u₀) + 6 * u₀ ≤
      uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ - g := by
    have hu_rew : uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ - g = (17 / 2 : ℝ) * (√(A * w) + w) := by
      dsimp [g, A, τ, w]; rw [uAdaMax₁_def]; ring
    have hsq_coef : 2 * 31 * (11 / 10 : ℝ) ≤ (17 / 2 : ℝ) ^ 2 := by norm_num
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have hsqrt_le :
        √(2 * 31 * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u₀) ≤ (17 / 2 : ℝ) * √(A * w) := by
      rw [show 2 * 31 * (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u₀ =
          (2 * 31 * (11 / 10 : ℝ)) * (A * w) by dsimp [u₀, A]; ring]
      calc √((2 * 31 * (11 / 10 : ℝ)) * (A * w))
          ≤ √((17 / 2 : ℝ) ^ 2 * (A * w)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsq_coef (by positivity))
        _ = √((17 / 2 : ℝ) ^ 2) * √(A * w) := Real.sqrt_mul (by positivity) _
        _ = (17 / 2 : ℝ) * √(A * w) := by rw [Real.sqrt_sq (by norm_num)]
    have hlin_le : 6 * u₀ ≤ (17 / 2 : ℝ) * w := by dsimp [u₀]; nlinarith only [hw_pos]
    rw [hu_rew]; linarith only [hsqrt_le, hlin_le]
  have hu₀_exp : u₀ ≥ L + (1 / 20 : ℝ) * L := by dsimp [u₀]; linarith only [hw_ge, hL_500]
  have hexp_u₀ : Real.exp (-u₀) ≤
      ((d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ *
        (1 / 1048576) := by
    have hexp1 : Real.exp (-u₀) ≤ Real.exp (-L) * Real.exp (-20) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hu₀_exp, hL_500]
    have hexpL : Real.exp (-L) =
        ((d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ := by
      dsimp [L]; rw [Real.exp_neg, Real.exp_log (mul_pos (mul_pos hch_pos hlb1_pos) hlb2_pos)]
    exact hexp1.trans
      (mul_le_mul hexpL.le exp_neg_twenty_le_p2 (Real.exp_nonneg _) (by positivity))
  have hlog_ch_le : Real.log (Real.exp 1 * d₁.choose p.1) ≤ 2 * (d₁ : ℝ) := by
    have h1 : Real.exp 1 * (d₁.choose p.1 : ℝ) ≤ Real.exp 1 * (2 : ℝ) ^ d₁ := by
      gcongr; exact_mod_cast choose_le_two_pow_p2 hp1_d
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hl := Real.log_le_log (mul_pos (Real.exp_pos 1) hch_pos) h1
    rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp,
      Real.log_mul (Real.exp_pos 1).ne' (pow_ne_zero d₁ two_ne_zero), Real.log_exp,
      Real.log_pow] at hl
    rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
    have hd1_1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 1 ≤ d₁)
    have h2 : (d₁ : ℝ) * Real.log 2 ≤ d₁ := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
    linarith only [hl, h2, hd1_1]
  have hr_lo : (2 * (d₁ : ℝ))⁻¹ ≤ r := by
    have hprod := mul_le_mul_of_nonneg_left hlog_ch_le
      (by positivity : 0 ≤ (d₂ : ℝ) / (p.2 : ℝ) ^ 2)
    have hm : 1 ≤ r * (2 * (d₁ : ℝ)) := hr.trans hprod
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith only [hm]
  have hτ_sq_ge : (k : ℝ) ≤ τ ^ 2 := by
    have hd1p : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
    have hrL : (d₁ : ℝ) ≤ r * L := by
      calc (d₁ : ℝ) = (2 * (d₁ : ℝ))⁻¹ * (2 * (d₁ : ℝ) ^ 2) := by field_simp [hd1p.ne']
        _ ≤ r * L := mul_le_mul hr_lo hL_d1 (by positivity) (by dsimp [r]; positivity)
    have h1_rL : Real.exp ((k : ℝ) / 2) ≤ 1 + r * L := by
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hpow : Real.exp ((k : ℝ) / 2) ≤ d₁ := by
        have h1 : (Real.exp (1 / 2 : ℝ)) ^ k ≤ (2 : ℝ) ^ k :=
          pow_le_pow_left₀ (Real.exp_nonneg _) he_half k
        rw [← Real.exp_nat_mul, show (k : ℝ) * (1 / 2) = k / 2 by ring] at h1
        exact h1.trans_eq (by rw [hd₁_eq]; push_cast; rfl)
      linarith only [hpow, hrL]
    have hlog_ge : (k : ℝ) / 2 ≤ Real.log (1 + r * L) := by
      simpa using Real.log_le_log (Real.exp_pos _) h1_rL
    rw [hτ_sq]; nlinarith only [hlog_ge, hCτ2]
  have hmτ : ∀ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
      ∀ j₀ ∈ S₂, 16 * |submatrixColMean J₁ j₀ X| ≤ τ := by
    intro J₁ hJ₁ j₀ hj₀
    have hcardJ : J₁.card = p.1 := (Finset.mem_powersetCard.mp hJ₁).2
    have hcard_inter : ((J₁ ∩ S₁).card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hS₁
    have hsq_J : (1 : ℝ) ≤ √(J₁.card : ℝ) := by
      rw [Real.le_sqrt' zero_lt_one, one_pow]; exact_mod_cast hcardJ ▸ hp1_1
    have hmean : submatrixColMean J₁ j₀ X = ((J₁ ∩ S₁).card : ℝ) / √(J₁.card : ℝ) * μ := by
      simp only [X, submatrixColMean_apply, constSubmatrix_apply, hj₀, and_true,
        Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      ring
    have habs : |submatrixColMean J₁ j₀ X| ≤ 3 * μ := by
      have hnn : 0 ≤ ((J₁ ∩ S₁).card : ℝ) / √(J₁.card : ℝ) * μ :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hμ0.le
      rw [hmean, abs_of_nonneg hnn]
      calc ((J₁ ∩ S₁).card : ℝ) / √(J₁.card : ℝ) * μ
          ≤ 3 / 1 * μ := mul_le_mul_of_nonneg_right
            (div_le_div₀ (by norm_num) hcard_inter zero_lt_one hsq_J) hμ0.le
        _ = 3 * μ := by ring
    have h16_sq : (16 * |submatrixColMean J₁ j₀ X|) ^ 2 ≤ τ ^ 2 := by
      have h1' : 16 * |submatrixColMean J₁ j₀ X| ≤ 48 * μ := by linarith only [habs]
      have h2' : (16 * |submatrixColMean J₁ j₀ X|) ^ 2 ≤ (48 * μ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1' 2
      have h3' : (48 * μ) ^ 2 = 2304 * μ ^ 2 := by ring
      linarith only [h2', h3', hτ_μ, hτ_sq_ge]
    nlinarith only [h16_sq, hτ0, abs_nonneg (submatrixColMean J₁ j₀ X)]
  have hL_ub : L ≤ 10 * (m₀ : ℝ) := by
    have hlog_ch : Real.log (d₁.choose p.1 : ℝ) ≤ (d₁ : ℝ) := by
      have h1' : (d₁.choose p.1 : ℝ) ≤ (2 : ℝ) ^ d₁ := by
        exact_mod_cast choose_le_two_pow_p2 hp1_d
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      exact (Real.log_le_log hch_pos h1').trans
        (by rw [Real.log_pow]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2)
    have hd1_1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 1 ≤ d₁)
    have hd1_pos' : (0 : ℝ) < d₁ := by linarith only [hd1_1]
    have hlog_lb1 : Real.log (Real.logb 2 (d₁ : ℝ)) ≤ (d₁ : ℝ) :=
      (Real.log_le_log hlb1_pos (logb_two_le_self_ada d₁)).trans
        ((Real.log_le_sub_one_of_pos hd1_pos').trans (by linarith only [hd1_1]))
    have hlog_lb2 : Real.log (Real.logb 2 (d₂ : ℝ)) ≤ 9 * (m₀ : ℝ) := by
      have hlb2_ub : Real.logb 2 (d₂ : ℝ) ≤ 9 * (m₀ : ℝ) := by
        rw [hd₂_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one]
        push_cast
        have h4jm : (4 * j : ℝ) ≤ m₀ := by exact_mod_cast h4j
        linarith only [h4jm]
      exact (Real.log_le_sub_one_of_pos hlb2_pos).trans (by linarith only [hlb2_ub])
    rw [show L = Real.log (d₁.choose p.1 : ℝ) + Real.log (Real.logb 2 (d₁ : ℝ)) +
        Real.log (Real.logb 2 (d₂ : ℝ)) by
      dsimp [L]
      rw [Real.log_mul (mul_pos hch_pos hlb1_pos).ne' hlb2_pos.ne',
        Real.log_mul hch_pos.ne' hlb1_pos.ne']]
    have hd1_le : (d₁ : ℝ) ≤ m₀ / 2 := by
      have hc : 10 * (d₁ : ℝ) ≤ m₀ := by exact_mod_cast hm₀_d1
      linarith only [hc]
    linarith only [hlog_ch, hlog_lb1, hlog_lb2, hd1_le]
  have hr0_le_d1 : r₀ ≤ d₁ := by
    rw [hr₀_eq, hd₁_eq, hk_eq]
    exact Nat.pow_le_pow_right (by norm_num) (four_mul_le_two_pow_of_four_le_p2 (by omega))
  have h1_rL_le_B9 : 1 + r * L ≤ (B_nat : ℝ) ^ 9 := by
    have h10 : 1 + 10 * (r₀ : ℝ) * (m₀ : ℝ) ≤ (B_nat : ℝ) := by
      have hr0_m : (r₀ : ℝ) ≤ m₀ := by exact_mod_cast hr0_le_d1.trans (by omega)
      have hsq_b : 1 + 10 * (m₀ : ℝ) ^ 2 ≤ (B_nat : ℝ) := by
        have hb : 24000000 * m₀ ^ 2 ≤ 2 ^ m₀ := mul_sq_le_two_pow_of_le_p2 (by omega)
        have hbc : (24000000 : ℝ) * (m₀ : ℝ) ^ 2 ≤ B_nat := by rw [hB_eq]; exact_mod_cast hb
        have hm1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : 1 ≤ m₀)
        nlinarith only [hbc, hm1]
      nlinarith only [hr0_m, hsq_b]
    have hr_le : r ≤ (r₀ : ℝ) * (B_nat : ℝ) ^ 8 := by
      have hp2_1r : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp2_1
      have h1' : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith only [hp2_1r]
      calc r = (d₂ : ℝ) / (p.2 : ℝ) ^ 2 := rfl
        _ ≤ (d₂ : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one h1'
        _ = (r₀ : ℝ) * (B_nat : ℝ) ^ 8 := by
            rw [div_one, hd₂_eq, hs₂_eq_B4]; push_cast; ring
    have hB8 : (0 : ℝ) ≤ (B_nat : ℝ) ^ 8 := pow_nonneg hB_pos.le 8
    calc 1 + r * L ≤ 1 + ((r₀ : ℝ) * (B_nat : ℝ) ^ 8) * (10 * (m₀ : ℝ)) := by
          have hL_nn : 0 ≤ L := by linarith only [hL_500]
          have hr_nn : 0 ≤ r := by dsimp [r]; positivity
          have h1' : r * L ≤ ((r₀ : ℝ) * (B_nat : ℝ) ^ 8) * (10 * (m₀ : ℝ)) :=
            mul_le_mul hr_le hL_ub hL_nn (mul_nonneg (Nat.cast_nonneg _) hB8)
          linarith only [h1']
      _ = 1 + (10 * (r₀ : ℝ) * (m₀ : ℝ)) * (B_nat : ℝ) ^ 8 := by ring
      _ ≤ (B_nat : ℝ) ^ 8 + ((B_nat : ℝ) - 1) * (B_nat : ℝ) ^ 8 := by
          have h1b : (1 : ℝ) ≤ (B_nat : ℝ) ^ 8 := one_le_pow₀ hB_gt1.le
          nlinarith only [h10, hB8, h1b]
      _ = (B_nat : ℝ) ^ 9 := by ring
  have hexp_1_16 : Real.exp (τ ^ 2 / 16) ≤ (B_nat : ℝ) ^ 2 := by
    have hlogB : τ ^ 2 / 16 ≤ Real.log ((B_nat : ℝ) ^ 2) := by
      have hr_nn : 0 ≤ r := by dsimp [r]; positivity
      have h1_rL_pos : 0 < 1 + r * L := by nlinarith only [hr_nn, hL_500]
      have hlt : Real.log (1 + r * L) ≤ Real.log ((B_nat : ℝ) ^ 9) :=
        Real.log_le_log h1_rL_pos h1_rL_le_B9
      rw [Real.log_pow] at hlt ⊢
      push_cast at hlt ⊢
      have hlog_nn : 0 ≤ Real.log (1 + r * L) := Real.log_nonneg (by nlinarith only [hr_nn, hL_500])
      have h1' : τ ^ 2 ≤ 27 * Real.log (B_nat : ℝ) := by
        rw [hτ_sq]; nlinarith only [hlt, hCτ3, hlog_nn]
      nlinarith only [h1']
    exact (Real.exp_le_exp.mpr hlogB).trans_eq (Real.exp_log (pow_pos hB_pos 2))
  have hg_pos : 0 < g := by dsimp [g]; positivity
  obtain ⟨hmean_le, hvar_bd⟩ :=
    cTr_pair_mean_var_bd_p2 hj hr₀_eq hd₂_eq hs₂_eq_B4 hs₂_pos hB_pos hS₂ hw_ge1 hw_pos
      rfl rfl hexp_1_16
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact cTr_pair_finset_union_le hp1_1 hτ1 hu₀_nn hv₀_cond hg_pos hu_null_bd hexp_u₀ hmτ
    hmean_le hvar_bd hch_pos hlb1_pos hlb2_pos

private lemma prob_cTrEvent_aux {j m₀ k d₁ r₀ B_nat s₂ d₂ : ℕ} {C_h₃ μ : ℝ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hm₀_d1 : 10 * d₁ ≤ m₀) (hμ0 : 0 < μ) (hCh₃ : 0 < C_h₃)
    (hL₀_ch : 50 * |Real.log (2 / C_h₃)| ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_num : 500 ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_d1 : 2 * (d₁ : ℝ) ^ 2 ≤ Real.log (4 * (m₀ : ℝ)))
    (hτ_μ : 2304 * μ ^ 2 ≤ (k : ℝ))
    (hk_eq : k = 2 ^ j) (hd₁_eq : d₁ = 2 ^ k) (hr₀_eq : r₀ = 2 ^ (4 * j))
    (hB_eq : B_nat = 2 ^ m₀) (hs₂_eq : s₂ = 2 ^ (4 * m₀)) (hd₂_eq : d₂ = r₀ * s₂ ^ 2)
    (S₁ : Finset (Fin d₁)) (hS₁ : S₁.card = 3)
    (S₂ : Finset (Fin d₂)) (hS₂ : S₂.card = s₂) :
    (obsLaw (constSubmatrix S₁ S₂ μ)).real (cTrEvent d₁ d₂ C_h₃) ≤ 1 / 20 := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  let C_τ : ℝ := max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2
  obtain ⟨hCτ2, hCτ3⟩ := c_tau_bounds_p2
  have hm₀_pos : 0 < m₀ := by omega
  have hd₁_ge8 : 8 ≤ d₁ := by
    have h4 : 4 ≤ k := by
      rw [hk_eq]
      exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hd₁_eq]; exact (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) h4)
  have hs₂_pos_nat : 1 ≤ s₂ := by rw [hs₂_eq]; exact Nat.one_le_pow _ 2 zero_lt_two
  have hr₀_ge8 : 8 ≤ r₀ := by
    rw [hr₀_eq]
    exact (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd₂_ge8 : 8 ≤ d₂ := by rw [hd₂_eq]; nlinarith
  have hd₂_pow : d₂ = 2 ^ (4 * j + 8 * m₀) := by
    rw [hd₂_eq, hr₀_eq, hs₂_eq, ← pow_mul, ← pow_add]; congr 1; omega
  have hs₂_pos : (0 : ℝ) < s₂ := by exact_mod_cast hs₂_pos_nat
  have hB_pos_nat : 0 < B_nat := by rw [hB_eq]; positivity
  have hB_pos : (0 : ℝ) < B_nat := by exact_mod_cast hB_pos_nat
  have hB_gt1 : (1 : ℝ) < B_nat := by
    have h2B : 2 ≤ B_nat := by
      rw [hB_eq]
      exact (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast (by omega : 1 < B_nat)
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁_ge8
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂_ge8
  have hlb2_ge : (4 * (m₀ : ℝ)) ≤ Real.logb 2 (d₂ : ℝ) := by
    rw [hd₂_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
    push_cast; linarith
  have hcard_grid : ((cTrGrid d₁ d₂).card : ℝ) ≤
      4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by
    have hsub_g : cTrGrid d₁ d₂ ⊆ dyadicGrid d₁ ×ˢ dyadicGrid d₂ := by
      intro p hp; exact (mem_cTrGrid_iff.mp hp).1
    have hc1 := card_dyadicGrid_le_two_mul_logb_p2 hd₁_ge8
    have hc2 := card_dyadicGrid_le_two_mul_logb_p2 hd₂_ge8
    have hprod : ((cTrGrid d₁ d₂).card : ℝ) ≤
        ((dyadicGrid d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_g).trans_eq (Finset.card_product _ _)
    calc ((cTrGrid d₁ d₂).card : ℝ)
        ≤ ((dyadicGrid d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := hprod
      _ ≤ (2 * Real.logb 2 (d₁ : ℝ)) * (2 * Real.logb 2 (d₂ : ℝ)) :=
          mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by ring
  have hshift_tot : ((cTrGrid d₁ d₂).card : ℝ) * ((2 : ℝ) ^ d₁ * (9216 / (B_nat : ℝ) ^ 2)) ≤
      1 / 40 := by
    have hc1_nat : (dyadicGrid d₁).card ≤ k + 1 := by
      have : Nat.log 2 d₁ = k := by rw [hd₁_eq, Nat.log_pow one_lt_two]
      exact (card_dyadicGrid_le d₁).trans (by omega)
    have hc2_nat : (dyadicGrid d₂).card ≤ 9 * m₀ + 1 := by
      have : Nat.log 2 d₂ = 4 * j + 8 * m₀ := by rw [hd₂_pow, Nat.log_pow one_lt_two]
      exact (card_dyadicGrid_le d₂).trans (by omega)
    have hg_nat : (cTrGrid d₁ d₂).card ≤ (k + 1) * (9 * m₀ + 1) := by
      have hsub_g : cTrGrid d₁ d₂ ⊆ dyadicGrid d₁ ×ˢ dyadicGrid d₂ := by
        intro p hp; exact (mem_cTrGrid_iff.mp hp).1
      exact (Finset.card_le_card hsub_g).trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hc1_nat hc2_nat))
    have hbig : (k + 1) * (9 * m₀ + 1) * 40 * 9216 * 2 ^ d₁ ≤ B_nat := by
      have hmd : 40 ≤ m₀ - d₁ := by omega
      have h2m : 24000000 * (m₀ - d₁) ^ 2 ≤ 2 ^ (m₀ - d₁) := mul_sq_le_two_pow_of_le_p2 hmd
      have hkd : k ≤ d₁ := by rw [hd₁_eq]; exact Nat.lt_two_pow_self.le
      have hdm : m₀ ≤ 2 * (m₀ - d₁) := by omega
      have hsq_dm : m₀ ^ 2 ≤ 4 * (m₀ - d₁) ^ 2 := by
        calc m₀ ^ 2 ≤ (2 * (m₀ - d₁)) ^ 2 := Nat.pow_le_pow_left hdm 2
          _ = 4 * (m₀ - d₁) ^ 2 := by ring
      have hprod_le : (k + 1) * (9 * m₀ + 1) * 40 * 9216 ≤ 24000000 * (m₀ - d₁) ^ 2 := by
        have h1' : (k + 1) * (9 * m₀ + 1) ≤ (m₀ + 1) * (9 * m₀ + 1) := by gcongr; omega
        have h2 : (m₀ + 1) * (9 * m₀ + 1) ≤ 10 * m₀ ^ 2 := by nlinarith
        have h3 : 40 * 9216 * (10 * m₀ ^ 2) ≤ 6000000 * m₀ ^ 2 := by nlinarith
        nlinarith only [h1', h2, h3, hsq_dm]
      have hpow_eq : B_nat = 2 ^ (m₀ - d₁) * 2 ^ d₁ := by
        rw [hB_eq, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow_eq]; exact Nat.mul_le_mul_right _ (hprod_le.trans h2m)
    have hbig_r : ((cTrGrid d₁ d₂).card : ℝ) * (2 : ℝ) ^ d₁ * (40 * 9216) ≤ B_nat := by
      have hnat : (cTrGrid d₁ d₂).card * 40 * 9216 * 2 ^ d₁ ≤ B_nat :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg_nat))).trans
          hbig
      have hr : ((cTrGrid d₁ d₂).card : ℝ) * 40 * 9216 * (2 : ℝ) ^ d₁ ≤ B_nat := by
        exact_mod_cast hnat
      linarith only [hr]
    have hB1 : (1 : ℝ) ≤ B_nat := hB_gt1.le
    have hB2_le : (B_nat : ℝ) ≤ (B_nat : ℝ) ^ 2 := by nlinarith only [hB1]
    rw [show ((cTrGrid d₁ d₂).card : ℝ) * ((2 : ℝ) ^ d₁ * (9216 / (B_nat : ℝ) ^ 2)) =
        (((cTrGrid d₁ d₂).card : ℝ) * (2 : ℝ) ^ d₁ * 9216) / (B_nat : ℝ) ^ 2 by ring,
      div_le_iff₀ (pow_pos hB_pos 2)]
    linarith only [hbig_r, hB2_le]
  rw [obsLaw_real_eq_zero_add_p2 X (measurableSet_cTrEvent d₁ d₂ C_h₃)]
  have hinc : {E : Matrix (Fin d₁) (Fin d₂) ℝ | E + X ∈ cTrEvent d₁ d₂ C_h₃} ⊆
      ⋃ p ∈ cTrGrid d₁ d₂,
        {E | ∃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard p.1,
          uAdaMax₁ C_h₃ C_τ p.1 p.2 d₁ d₂ <
            ∑ j : Fin d₂, truncSqTerm (tauAdaMax₁ C_τ p.1 p.2 d₁ d₂)
              (submatrixColMean J₁ j (E + X))} := by
    intro E hE
    rw [Set.mem_ofPred_eq] at hE
    obtain ⟨p, hp_mem, hp1⟩ := Set.mem_iUnion₂.mp hE
    refine Set.mem_biUnion hp_mem ?_
    have hp1_d : p.1 ≤ d₁ :=
      le_of_mem_dyadicGrid (Finset.mem_product.mp (mem_cTrGrid_iff.mp hp_mem).1).1
    dsimp only [Set.mem_ofPred_eq] at hp1 ⊢
    rwa [maxTruncChiSqTest₁_eq_one_iff, lt_maxTruncChiSqStat₁_iff hp1_d] at hp1
  refine (measureReal_mono hinc (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hlb1_ne : Real.logb 2 (d₁ : ℝ) ≠ 0 := by linarith only [hlb1]
  have hlb2_ne : Real.logb 2 (d₂ : ℝ) ≠ 0 := by linarith only [hlb2]
  calc ∑ p ∈ cTrGrid d₁ d₂, P₀.real _
      ≤ ∑ p ∈ cTrGrid d₁ d₂,
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (1 / 1048576) +
            (2 : ℝ) ^ d₁ * (9216 / (B_nat : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpair := prob_cTrEvent_pair_le hj h4j hm₀_d1 hμ0 hCh₃ hL₀_ch hL₀_num hL₀_d1 hτ_μ
            hk_eq hd₁_eq hr₀_eq hB_eq hs₂_eq hd₂_eq S₁ hS₁ S₂ hS₂ hCτ2 hCτ3
            (le_max_left _ _) hd₁_ge8 hd₂_ge8 hs₂_pos hB_pos hB_gt1 hlb1 hlb2 hlb2_ge p hp
          refine hpair.trans ?_
          have hp1_d : p.1 ≤ d₁ :=
            le_of_mem_dyadicGrid (Finset.mem_product.mp (mem_cTrGrid_iff.mp hp).1).1
          have hch_2 : (d₁.choose p.1 : ℝ) ≤ (2 : ℝ) ^ d₁ := by
            exact_mod_cast choose_le_two_pow_p2 hp1_d
          gcongr
    _ = ((cTrGrid d₁ d₂).card : ℝ) *
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (1 / 1048576)) +
          ((cTrGrid d₁ d₂).card : ℝ) * ((2 : ℝ) ^ d₁ * (9216 / (B_nat : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) *
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (1 / 1048576)) + 1 / 40 := by
          exact add_le_add (mul_le_mul_of_nonneg_right hcard_grid (by positivity)) hshift_tot
    _ = 4 / 1048576 + 1 / 40 := by field_simp [hlb1_ne, hlb2_ne]
    _ ≤ 1 / 20 := by norm_num

lemma prob_cTrEvent_le {j m₀ : ℕ} {C_h₃ μ : ℝ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hm₀_d1 : 10 * 2 ^ 2 ^ j ≤ m₀) (hμ0 : 0 < μ)
    (hCh₃ : 0 < C_h₃)
    (hL₀_ch : 50 * |Real.log (2 / C_h₃)| ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_num : 500 ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_d1 : 2 * ((2 ^ 2 ^ j : ℕ) : ℝ) ^ 2 ≤ Real.log (4 * (m₀ : ℝ)))
    (hτ_μ : 2304 * μ ^ 2 ≤ (2 ^ j : ℝ))
    (S₁ : Finset (Fin (2 ^ 2 ^ j))) (hS₁ : S₁.card = 3)
    (S₂ : Finset (Fin (2 ^ (4 * j) * (2 ^ (4 * m₀)) ^ 2))) (hS₂ : S₂.card = 2 ^ (4 * m₀)) :
    (obsLaw (constSubmatrix S₁ S₂ μ)).real
      (cTrEvent (2 ^ 2 ^ j) (2 ^ (4 * j) * (2 ^ (4 * m₀)) ^ 2) C_h₃) ≤ 1 / 20 :=
  prob_cTrEvent_aux hj h4j hm₀_d1 hμ0 hCh₃ hL₀_ch hL₀_num hL₀_d1
    (by push_cast; exact hτ_μ) rfl rfl rfl rfl rfl rfl S₁ hS₁ S₂ hS₂

end Prop2Events

end Papers.arxiv_2605_09569
