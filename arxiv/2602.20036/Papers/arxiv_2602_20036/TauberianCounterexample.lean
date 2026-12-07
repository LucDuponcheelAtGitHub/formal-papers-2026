module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "A unified
   parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of
   integers of natural density one", arXiv:2602.20036v2 (dated 2026-03-22),
   https://arxiv.org/abs/2602.20036v2. Original paper copyright (c) 2026 Philemon Urbain Mballa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2602_20036.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tauberian Counterexample for Arbitrary Nonnegative Dirichlet Series (`arXiv:2602.20036v2`)

Extracts and refines the Tauberian counterexample for Subsection 4 of
`main.tex` (`lines 717–722`): for an arbitrary nonnegative sequence
`a : ℕ → ℝ`, the real-axis condition `(s - 1) * ∑' n, a n * n ^ (-s) → 0` as `s → 1⁺`
(`∑' n, a n * n ^ (-s) = o((s - 1)⁻¹)`) does not imply `N⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n → 0`
without multiplicative or complex-analytic hypotheses.

## Main declarations

- `Papers.arxiv_2602_20036.tauberian_o_one_div_sub_one_counterexample`
- `Papers.arxiv_2602_20036.tauberian_nonneg_hypotheses_nonvacuous`
-/

public section

namespace Papers.arxiv_2602_20036

open Asymptotics Filter Topology

private lemma linear_le_two_pow_of_four_le {m k : ℕ} (hm : 4 ≤ m) (hk : m ≤ k) :
    m * k ≤ 2 ^ k := by
  have hbase : m * m ≤ 2 ^ m := by
    clear hk
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have : 16 ≤ 2 ^ n := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hn)
      calc (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hmn : m ≤ 2 ^ n := le_trans hn (Nat.le_of_lt Nat.lt_two_pow_self)
    calc m * (n + 1) = m * n + m := by ring
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih hmn
      _ = 2 ^ (n + 1) := by ring

private noncomputable def dyadicBlockSeq (n : ℕ) : ℝ := by
  classical
  exact if ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ n ∧ n < 2 * 2 ^ (2 ^ k) then 1 else 0

private lemma dyadicBlockSeq_nonneg (n : ℕ) : 0 ≤ dyadicBlockSeq n := by
  classical
  change 0 ≤ if ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ n ∧ n < 2 * 2 ^ (2 ^ k) then (1 : ℝ) else 0
  split_ifs <;> positivity

private lemma dyadicBlockSeq_le_one (n : ℕ) : dyadicBlockSeq n ≤ 1 := by
  classical
  change (if ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ n ∧ n < 2 * 2 ^ (2 ^ k) then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

private lemma dyadicBlockSeq_eq_zero_of_not {n : ℕ}
    (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ n ∧ n < 2 * 2 ^ (2 ^ k)) :
    dyadicBlockSeq n = 0 := by
  classical
  change (if ∃ k : ℕ, 1 ≤ k ∧ 2 ^ (2 ^ k) ≤ n ∧ n < 2 * 2 ^ (2 ^ k) then (1 : ℝ) else 0) = 0
  exact ite_eq_right_iff.mpr fun hex ↦ False.elim (h hex)

private lemma dyadicBlockSeq_zero : dyadicBlockSeq 0 = 0 :=
  dyadicBlockSeq_eq_zero_of_not fun ⟨k, _, hle, _⟩ ↦ by
    have : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow; omega

private lemma dyadicBlockSeq_eq_one_of_mem {k n : ℕ} (hk : 1 ≤ k)
    (hlo : 2 ^ (2 ^ k) ≤ n) (hhi : n < 2 * 2 ^ (2 ^ k)) : dyadicBlockSeq n = 1 := by
  classical
  change (if ∃ j : ℕ, 1 ≤ j ∧ 2 ^ (2 ^ j) ≤ n ∧ n < 2 * 2 ^ (2 ^ j) then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨k, hk, hlo, hhi⟩)

private lemma dyadicBlockSeq_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ dyadicBlockSeq n * (n : ℝ) ^ (-s)) := by
  have hzeta : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
  refine hzeta.of_nonneg_of_le
    (fun n ↦ mul_nonneg (dyadicBlockSeq_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
    fun n ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (dyadicBlockSeq_le_one n)
    (Real.rpow_nonneg n.cast_nonneg _)

private lemma dyadicBlock_disjoint {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    2 * 2 ^ (2 ^ k₁) ≤ 2 ^ (2 ^ k₂) :=
  calc 2 * 2 ^ (2 ^ k₁) = 2 ^ (2 ^ k₁ + 1) := by ring
    _ ≤ 2 ^ (2 ^ k₂) := Nat.pow_le_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hlt)

private lemma dyadicBlock_dirichlet_bound {s : ℝ} (hs : 1 < s) (k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ (2 ^ k)) (2 * 2 ^ (2 ^ k)),
        dyadicBlockSeq n * (n : ℝ) ^ (-s) ≤
      ((2 : ℝ) ^ (-(s - 1))) ^ (2 ^ k) := by
  let N := 2 ^ (2 ^ k)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hterm_le : ∀ n ∈ Finset.Ico N (2 * N),
      dyadicBlockSeq n * (n : ℝ) ^ (-s) ≤ (N : ℝ) ^ (-s) := fun n hn ↦
    (mul_le_mul_of_nonneg_right (dyadicBlockSeq_le_one n)
      (Real.rpow_nonneg n.cast_nonneg (-s))).trans <| by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_nonpos hN_pos
        (by exact_mod_cast (Finset.mem_Ico.mp hn).1) (by linarith)
  calc ∑ n ∈ Finset.Ico N (2 * N), dyadicBlockSeq n * (n : ℝ) ^ (-s)
      ≤ ∑ _n ∈ Finset.Ico N (2 * N), (N : ℝ) ^ (-s) := Finset.sum_le_sum hterm_le
    _ = (N : ℝ) * (N : ℝ) ^ (-s) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N - N = N by omega]
    _ = (N : ℝ) ^ (1 - s) := by
        rw [← Real.rpow_one_add' hN_pos.le (by linarith), ← sub_eq_add_neg]
    _ = ((2 : ℝ) ^ (-(s - 1))) ^ (2 ^ k) := by
        rw [show (N : ℝ) = (2 : ℝ) ^ (2 ^ k) by push_cast [N]; rfl, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num),
          show ((2 ^ k : ℕ) : ℝ) * (1 - s) = -(s - 1) * ((2 ^ k : ℕ) : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma dyadicBlock_partial_dirichlet_bound {s : ℝ} (hs : 1 < s) (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2 * 2 ^ (2 ^ M)), dyadicBlockSeq n * (n : ℝ) ^ (-s) ≤
      ∑ k ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (-(s - 1))) ^ (2 ^ k) := by
  let B : ℕ → Finset ℕ := fun k ↦ Finset.Ico (2 ^ (2 ^ k)) (2 * 2 ^ (2 ^ k))
  let U : Finset ℕ := (Finset.Icc 1 M).biUnion B
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) B := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
      simp only [B, Finset.mem_Ico] at hn1 hn2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have := dyadicBlock_disjoint hlt; omega
      · exact hne rfl
      · have := dyadicBlock_disjoint hgt; omega
  have hzero_out : ∀ n ∈ Finset.Ico 1 (2 * 2 ^ (2 ^ M)),
      n ∉ (Finset.Ico 1 (2 * 2 ^ (2 ^ M))) ∩ U →
      dyadicBlockSeq n * (n : ℝ) ^ (-s) = 0 := fun n hn hn_not ↦ by
    have ha0 : dyadicBlockSeq n = 0 := by
      refine dyadicBlockSeq_eq_zero_of_not fun ⟨k, hk1, hlo, hhi⟩ ↦
        hn_not (Finset.mem_inter.mpr ⟨hn, ?_⟩)
      have hkM : k ≤ M := by
        by_contra hgt
        have := dyadicBlock_disjoint (Nat.lt_of_not_ge hgt)
        have := (Finset.mem_Ico.mp hn).2
        omega
      simp only [U, B, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
      exact ⟨k, ⟨hk1, hkM⟩, hlo, hhi⟩
    rw [ha0, zero_mul]
  calc ∑ n ∈ Finset.Ico 1 (2 * 2 ^ (2 ^ M)), dyadicBlockSeq n * (n : ℝ) ^ (-s)
      = ∑ n ∈ (Finset.Ico 1 (2 * 2 ^ (2 ^ M))) ∩ U, dyadicBlockSeq n * (n : ℝ) ^ (-s) :=
        (Finset.sum_subset Finset.inter_subset_left hzero_out).symm
    _ ≤ ∑ n ∈ U, dyadicBlockSeq n * (n : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun n _ _ ↦ mul_nonneg (dyadicBlockSeq_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
    _ = ∑ k ∈ Finset.Icc 1 M, ∑ n ∈ B k, dyadicBlockSeq n * (n : ℝ) ^ (-s) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (-(s - 1))) ^ (2 ^ k) :=
        Finset.sum_le_sum fun k _ ↦ dyadicBlock_dirichlet_bound hs k

private lemma dyadicBlockSeq_dirichlet_tsum_bound {s : ℝ} (hs : 1 < s) {M₀ : ℕ} (hM₀ : 4 ≤ M₀) :
    ∑' n : ℕ, dyadicBlockSeq n * (n : ℝ) ^ (-s) ≤
      (M₀ : ℝ) + 1 / (1 - ((2 : ℝ) ^ (-(s - 1))) ^ M₀) := by
  let r : ℝ := (2 : ℝ) ^ (-(s - 1))
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let q : ℝ := r ^ M₀
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := pow_lt_one₀ hr_pos.le hr_lt_one (by omega)
  have hgeom_q : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nonneg hq_lt_one
  have htarget_nonneg : 0 ≤ (M₀ : ℝ) + 1 / (1 - q) := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt_one; positivity
  refine (dyadicBlockSeq_summable hs).tsum_le_of_sum_le fun F ↦ ?_
  let F' : Finset ℕ := F.erase 0
  rw [show ∑ n ∈ F, dyadicBlockSeq n * (n : ℝ) ^ (-s) =
      ∑ n ∈ F', dyadicBlockSeq n * (n : ℝ) ^ (-s) by
    by_cases h0 : (0 : ℕ) ∈ F
    · rw [← Finset.add_sum_erase F _ h0, dyadicBlockSeq_zero, zero_mul, zero_add]
    · rw [show F' = F from Finset.erase_eq_of_notMem h0]]
  rcases F'.eq_empty_or_nonempty with hF'emp | hF'ne
  · rw [hF'emp, Finset.sum_empty]; exact htarget_nonneg
  · let M := F'.max' hF'ne + 1
    have hF'_sub : F' ⊆ Finset.Ico 1 (2 * 2 ^ (2 ^ M)) := fun n hnF ↦ by
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hnF).1
      have hn_le : n ≤ F'.max' hF'ne := Finset.le_max' F' n hnF
      have hpow2 : M ≤ 2 ^ (2 ^ M) :=
        le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn0, by omega⟩
    calc ∑ n ∈ F', dyadicBlockSeq n * (n : ℝ) ^ (-s)
        ≤ ∑ n ∈ Finset.Ico 1 (2 * 2 ^ (2 ^ M)), dyadicBlockSeq n * (n : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF'_sub
            (fun n _ _ ↦ mul_nonneg (dyadicBlockSeq_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
      _ ≤ ∑ k ∈ Finset.Icc 1 M, r ^ (2 ^ k) := dyadicBlock_partial_dirichlet_bound hs M
      _ = ∑ k ∈ (Finset.Icc 1 M).filter (· < M₀), r ^ (2 ^ k) +
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k < M₀), r ^ (2 ^ k) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (M₀ : ℝ) + ∑' k : ℕ, q ^ k := by
          refine add_le_add ?_ ?_
          · have h1 : ∑ k ∈ (Finset.Icc 1 M).filter (· < M₀), r ^ (2 ^ k) ≤
                ∑ _k ∈ (Finset.Icc 1 M).filter (· < M₀), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hr_pos.le hr_lt_one.le
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
            exact h1.trans (by exact_mod_cast (Finset.card_le_card fun k hk ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans_eq (Finset.card_range M₀))
          · calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k < M₀), r ^ (2 ^ k)
                ≤ ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k < M₀), q ^ k :=
                  Finset.sum_le_sum fun k hk ↦ (pow_le_pow_of_le_one hr_pos.le hr_lt_one.le
                    (linear_le_two_pow_of_four_le hM₀
                      (Nat.not_lt.mp (Finset.mem_filter.mp hk).2))).trans_eq (pow_mul r M₀ k)
              _ ≤ ∑' k : ℕ, q ^ k := hgeom_q.sum_le_tsum _ (fun k _ ↦ pow_nonneg hq_nonneg k)
      _ = (M₀ : ℝ) + 1 / (1 - q) := by
          rw [tsum_geometric_of_lt_one hq_nonneg hq_lt_one, one_div]

private lemma dyadicBlockSeq_tendsto_zero :
    Tendsto (fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, dyadicBlockSeq n * (n : ℝ) ^ (-s))
      (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M_raw, hM_raw⟩ := exists_nat_gt (2 / ((ε / 2) * Real.log 2))
  let M₀ : ℕ := max 4 M_raw
  have hM₀_ge4 : 4 ≤ M₀ := le_max_left 4 M_raw
  have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) hM₀_ge4
  have hM₀_large : 2 / ((M₀ : ℝ) * Real.log 2) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hM₀_pos hlog2_pos)]
    have hlt : 2 / ((ε / 2) * Real.log 2) < (M₀ : ℝ) :=
      lt_of_lt_of_le hM_raw (by exact_mod_cast le_max_right 4 M_raw)
    linarith [(div_lt_iff₀ (mul_pos (half_pos hε) hlog2_pos)).mp hlt]
  refine ⟨min (1 / (M₀ : ℝ)) ((ε / 2) / (M₀ : ℝ)), lt_min (by positivity) (by positivity),
    fun {s} hs_gt hs_dist ↦ ?_⟩
  have hs_sub_pos : 0 < s - 1 := sub_pos.mpr hs_gt
  have hs_sub_lt : s - 1 < min (1 / (M₀ : ℝ)) ((ε / 2) / (M₀ : ℝ)) := by
    rw [Real.dist_eq, abs_of_pos hs_sub_pos] at hs_dist; exact hs_dist
  let q : ℝ := ((2 : ℝ) ^ (-(s - 1))) ^ M₀
  have hq_eq : q = (2 : ℝ) ^ (-((M₀ : ℝ) * (s - 1))) := by
    change ((2 : ℝ) ^ (-(s - 1))) ^ M₀ = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hq_lower : 1 / 2 ≤ q := by
    rw [hq_eq]
    have hmul_le1 : (M₀ : ℝ) * (s - 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs_sub_lt.le.trans (min_le_left _ _)) hM₀_pos.le).trans_eq
        (mul_div_cancel₀ _ hM₀_pos.ne')
    exact (show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h1_sub_q : ((M₀ : ℝ) * Real.log 2 / 2) * (s - 1) ≤ 1 - q := by
    have hq_exp : q = Real.exp (-((M₀ : ℝ) * Real.log 2 * (s - 1))) := by
      rw [hq_eq, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have hexp1 : 1 + (M₀ : ℝ) * Real.log 2 * (s - 1) ≤ Real.exp ((M₀ : ℝ) * Real.log 2 * (s - 1)) :=
      by linarith [Real.add_one_le_exp ((M₀ : ℝ) * Real.log 2 * (s - 1))]
    have hmul_exp := mul_le_mul_of_nonneg_right hexp1 (show 0 ≤ q by positivity)
    rw [hq_exp, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hq_exp] at hmul_exp
    have hprod_ge : ((M₀ : ℝ) * Real.log 2 / 2) * (s - 1) ≤ ((M₀ : ℝ) * Real.log 2 * (s - 1)) * q :=
      (show ((M₀ : ℝ) * Real.log 2 / 2) * (s - 1) = ((M₀ : ℝ) * Real.log 2 * (s - 1)) * (1 / 2)
        by ring).trans_le (mul_le_mul_of_nonneg_left hq_lower (by positivity))
    linarith
  have hsecond_lt : (s - 1) / (1 - q) < ε / 2 :=
    (div_le_div_of_nonneg_left hs_sub_pos.le (by positivity) h1_sub_q).trans_lt <| by
      rw [show (s - 1) / (((M₀ : ℝ) * Real.log 2 / 2) * (s - 1)) = 2 / ((M₀ : ℝ) * Real.log 2)
        by field_simp [hs_sub_pos.ne', hM₀_pos.ne', hlog2_pos.ne']]
      exact hM₀_large
  have hfirst_lt : (s - 1) * (M₀ : ℝ) < ε / 2 :=
    (mul_lt_mul_of_pos_right (lt_of_lt_of_le hs_sub_lt (min_le_right _ _)) hM₀_pos).trans_eq
      (div_mul_cancel₀ _ hM₀_pos.ne')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs_sub_pos.le
    (tsum_nonneg fun n ↦ mul_nonneg (dyadicBlockSeq_nonneg n) (Real.rpow_nonneg n.cast_nonneg _)))]
  calc (s - 1) * ∑' n : ℕ, dyadicBlockSeq n * (n : ℝ) ^ (-s)
      ≤ (s - 1) * ((M₀ : ℝ) + 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (dyadicBlockSeq_dirichlet_tsum_bound hs_gt hM₀_ge4) hs_sub_pos.le
    _ = (s - 1) * (M₀ : ℝ) + (s - 1) / (1 - q) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hfirst_lt hsecond_lt
    _ = ε := add_halves ε

private lemma dyadicBlockSeq_cesaro_lower (k : ℕ) (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ≤ ((2 * 2 ^ (2 ^ k) - 1 : ℕ) : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (2 * 2 ^ (2 ^ k) - 1), dyadicBlockSeq n := by
  let N : ℕ := 2 ^ (2 ^ k)
  have hN_ge4 : 4 ≤ N :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hsub : Finset.Ico N (2 * N) ⊆
      (Finset.Icc 1 (2 * N - 1)).filter (fun n ↦ dyadicBlockSeq n = 1) := fun n hn ↦ by
    simp only [Finset.mem_Ico] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, dyadicBlockSeq_eq_one_of_mem hk hn.1 hn.2⟩
  have hsum_ge : (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (2 * N - 1), dyadicBlockSeq n :=
    calc (N : ℝ) = ((Finset.Ico N (2 * N)).card : ℝ) := by rw [Nat.card_Ico]; congr 1; omega
      _ = ∑ _n ∈ Finset.Ico N (2 * N), (1 : ℝ) := by simp
      _ = ∑ n ∈ Finset.Ico N (2 * N), dyadicBlockSeq n :=
          Finset.sum_congr rfl fun n hn ↦ ((Finset.mem_filter.mp (hsub hn)).2).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N - 1), dyadicBlockSeq n :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ (Finset.mem_filter.mp (hsub hn)).1)
            (fun n _ _ ↦ dyadicBlockSeq_nonneg n)
  let D : ℕ := 2 * N - 1
  have hden_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  calc (1 / 2 : ℝ) = (N : ℝ) / (2 * (N : ℝ)) := by field_simp
    _ ≤ (N : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by exact_mod_cast Nat.sub_le (2 * N) 1)
    _ ≤ (∑ n ∈ Finset.Icc 1 D, dyadicBlockSeq n) / (D : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge hden_pos.le
    _ = (D : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 D, dyadicBlockSeq n := by ring

private lemma dyadicBlockSeq_not_tendsto_cesaro :
    ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, dyadicBlockSeq n) atTop (𝓝 0) := by
  intro hlim
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim (1 / 2) (by norm_num)
  let k : ℕ := max 1 M
  have hN_ge : M ≤ 2 * 2 ^ (2 ^ k) - 1 := by
    have := Nat.lt_two_pow_self (n := k); have := Nat.lt_two_pow_self (n := 2 ^ k)
    have := Nat.one_le_two_pow (n := 2 ^ k); have := le_max_right 1 M; omega
  have hlt := hM (2 * 2 ^ (2 ^ k) - 1) hN_ge
  have hge := dyadicBlockSeq_cesaro_lower k (le_max_left 1 M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun n _ ↦ dyadicBlockSeq_nonneg n))] at hlt
  linarith

/-- Concrete counterexample to the general real-axis Tauberian implication in Subsection 4 of
`main.tex` (`lines 717–722`): for the nonnegative indicator sequence
$a_n = \mathbf{1}_{\bigcup_{k \ge 1} [2^{2^k}, 2 \cdot 2^{2^k})}(n)$, the Dirichlet series
converges for all $s > 1$ and satisfies $(s - 1)\sum_{n=1}^\infty a_n n^{-s} \to 0$ as $s \to 1^+$
(equivalently $\sum_{n=1}^\infty a_n n^{-s} = o((s - 1)^{-1})$), yet the Cesàro averages
$N^{-1}\sum_{1 \le n \le N} a_n$ are at least $1/2$ along $N = 2 \cdot 2^{2^k} - 1$ for every
$k \ge 1$ and therefore do not tend to $0$. -/
theorem tauberian_o_one_div_sub_one_counterexample :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧
      (∀ s : ℝ, 1 < s → Summable (fun n : ℕ ↦ a n * (n : ℝ) ^ (-s))) ∧
      Tendsto (fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, a n * (n : ℝ) ^ (-s)) (𝓝[>] 1) (𝓝 0) ∧
      (fun s : ℝ ↦ ∑' n : ℕ, a n * (n : ℝ) ^ (-s)) =o[𝓝[>] 1] (fun s : ℝ ↦ (s - 1)⁻¹) ∧
      (∀ k : ℕ, 1 ≤ k →
        (1 / 2 : ℝ) ≤ ((2 * 2 ^ (2 ^ k) - 1 : ℕ) : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 (2 * 2 ^ (2 ^ k) - 1), a n) ∧
      ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 0) := by
  refine ⟨dyadicBlockSeq, dyadicBlockSeq_nonneg, fun _ hs ↦ dyadicBlockSeq_summable hs,
    dyadicBlockSeq_tendsto_zero, ?_, dyadicBlockSeq_cesaro_lower, dyadicBlockSeq_not_tendsto_cesaro⟩
  rw [Asymptotics.isLittleO_iff_tendsto']
  · rw [show (fun s : ℝ ↦ (∑' n : ℕ, dyadicBlockSeq n * (n : ℝ) ^ (-s)) / (s - 1)⁻¹) =
        fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, dyadicBlockSeq n * (n : ℝ) ^ (-s) from
      funext fun s ↦ by rw [div_inv_eq_mul, mul_comm]]
    exact dyadicBlockSeq_tendsto_zero
  · filter_upwards [eventually_mem_nhdsWithin] with s hs hinv
    exact False.elim (inv_ne_zero (sub_pos.mpr hs).ne' hinv)

/-- Joint satisfiability witness for the nonnegative Tauberian hypotheses: the sequence
$a_n = \mathbf{1}_{\{1\}}(n)$ satisfies $a_n \ge 0$, convergence of $\sum a_n n^{-s}$ for $s > 1$,
$(s - 1)\sum_{n=1}^\infty a_n n^{-s} \to 0$ as $s \to 1^+$, and
$N^{-1}\sum_{1 \le n \le N} a_n \to 0$ as $N \to +\infty$. -/
theorem tauberian_nonneg_hypotheses_nonvacuous :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧
      (∀ s : ℝ, 1 < s → Summable (fun n : ℕ ↦ a n * (n : ℝ) ^ (-s))) ∧
      Tendsto (fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, a n * (n : ℝ) ^ (-s)) (𝓝[>] 1) (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  have hterm : ∀ s : ℝ, (fun n : ℕ ↦ a n * (n : ℝ) ^ (-s)) = fun n ↦ if n = 1 then 1 else 0 :=
    fun s ↦ funext fun n ↦ by
      change (if n = 1 then (1 : ℝ) else 0) * (n : ℝ) ^ (-s) = if n = 1 then 1 else 0
      split_ifs with hn <;> simp [hn]
  refine ⟨a, fun n ↦ by change 0 ≤ if n = 1 then (1 : ℝ) else 0; split_ifs <;> norm_num,
    fun s _ ↦ by rw [hterm s]; exact (hasSum_ite_eq 1 (1 : ℝ)).summable, ?_, ?_⟩
  · rw [show (fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, a n * (n : ℝ) ^ (-s)) = fun s : ℝ ↦ s - 1 from
      funext fun s ↦ by rw [hterm s, (hasSum_ite_eq 1 (1 : ℝ)).tsum_eq, mul_one]]
    have hcont : ContinuousWithinAt (fun s : ℝ ↦ s - 1) (Set.Ioi 1) 1 :=
      (continuous_id.sub continuous_const).continuousWithinAt
    simpa using hcont.tendsto
  · have h_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n = (N : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hsum_eq : ∑ n ∈ Finset.Icc 1 N, a n = 1 := by
        rw [Finset.sum_eq_single 1]
        · change (if (1 : ℕ) = 1 then (1 : ℝ) else 0) = 1; simp
        · intro n _ hn; change (if n = 1 then (1 : ℝ) else 0) = 0; simp [hn]
        · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
      rw [hsum_eq, mul_one]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
      (h_ev.mono fun _ h ↦ h.symm)

end Papers.arxiv_2602_20036
