module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08618.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Combination

/-!
# Discrete-Time Accelerated Gradient Method: Schedules, Energy, and Dual Increments

Formalizes Section 5.1, the first half of Section 5.2, Sections 5.4.1–5.4.2, and the finite sum
identities of Appendix A in Keiya Sakabe, *"Nesterov's Accelerated Gradient for Unbounded Convex
Functions Finds the Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618`), under standard
Lean axioms.

## Main declarations

* Step-size positivity and quadratic growth: `IsNagStepSize.nonneg`,
  `IsNagStepSize.pos`, `IsNagStepSize.pos_diff`, `IsNagStepSize.sq_diff_le`,
  `IsNagStepSize.exists_step_bounds`, `IsNagStepSize.isTheta`, `IsNagStepSize.tendsto_atTop`.
* Step-size schedules (`\label{eqn:Nesterov-2}`, `quadASeq`): `one_le_nesterovAlpha`,
  `nesterovAlpha_sq`, `nesterovAlpha_ge`, `nesterovAlpha_le`, `isTheta_nesterovAlpha`,
  `sum_range_succ_nesterovAlpha`, `nesterovASeq_step_ratio`, `nesterovASeq_momentum_coeff`,
  `isNagStepSize_nesterovASeq`, `quadASeq_succ_sub`, `quadASeq_step_ratio`,
  `quadASeq_momentum_coeff`, `isNagStepSize_quadASeq`.
* Finite sum identities: `sum_Icc_inv_le_one_add_log`,
  `sum_Icc_mul_succ`, `sum_Icc_sq_mul_succ`, `sum_Icc_mul_succ_sq`, `sum_A_mul_diff_add`.
* Algorithm equivalence: `IsNagMethod.sub_eq_smul_z_sub`, `IsNagMethod.eq_nagThreeZ`,
  `IsNagMethod.smul_x_eq_sum_z`, `IsNagMethod.to_isNagMethodTwo`, `IsNagMethodTwo.to_isNagMethod`,
  `isNagMethod_iff_isNagMethodTwo`, `isNagMethod_nagThreeZ_iff_isNagMethodTwo`,
  `isNagMethodTwo_nagTwo`, `isNagMethod_nagTwo`.
* Discrete Lyapunov energy and objective/gradient convergence (`\label{lem:Lyapunov_discrete}`,
  `\label{thm:NAG_value_discrete}` and corollary): `nagDiscreteEnergy_step_le`,
  `nagDiscreteEnergy_succ_le`, `antitone_nagDiscreteEnergy`, `shiftedObj_nagDiscrete_le`,
  `tendsto_shiftedObj_ereal_nagDiscrete`, `tendsto_shiftedObj_nagDiscrete`,
  `tendsto_grad_nagDiscrete`.
* Non-asymptotic bounds for dual increment `p^{(k)}` (`\label{thm:NAG_discrete}` (a)–(c)):
  `nagPSeq_eq_convex_grad`, `nagPSeq_mem_dualDomain`, `norm_nagPSeq_sub_minNormPoint_sq_le`,
  `IsNagMethod.nagP_parallel_gap_bounds`, `norm_nagPSeq_sq_sub_le`.

## Source correspondence

* `main.tex`: Section 5.1 (`L1062–L1158`), Section 5.2
  (`\label{subsec:discrete}`, `L1159–L1232`), Sections 5.4.1–5.4.2 (`\label{subsec:proof-lem}`,
  `L1365–L1465`), and Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### Step-Size Positivity and Quadratic Growth -/

section StepSizeHelpers

private lemma Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma seq_nonneg_of_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) : ∀ k, 0 ≤ A k
  | 0 => hA0.symm.le
  | k + 1 => by linarith [seq_nonneg_of_diff_pos hA0 hAdiff k, hAdiff k]

private lemma seq_pos_of_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) : 0 < A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  linarith [seq_nonneg_of_diff_pos hA0 hAdiff m, hAdiff m]

private lemma sum_Icc_sub_eq {A : ℕ → ℝ} (hA0 : A 0 = 0) :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) = A k
  | 0 => by simp [hA0]
  | k + 1 => by rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_sub_eq hA0 k]; simp

private lemma sum_A_mul_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i) :=
  Finset.sum_pos' (fun i hi ↦ mul_nonneg
    (seq_pos_of_diff_pos hA0 hAdiff (Finset.mem_Icc.mp hi).1).le (hAdiff i).le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩,
      mul_pos (seq_pos_of_diff_pos hA0 hAdiff le_rfl) (hAdiff 1)⟩

private lemma sum_Icc_cast_one :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_cast_one k, Nat.cast_succ]; ring

/-- Nonnegativity `0 ≤ A k` extracted from `IsNagStepSize L A`. -/
lemma IsNagStepSize.nonneg {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) (k : ℕ) : 0 ≤ A k :=
  seq_nonneg_of_diff_pos (isNagStepSize_iff.mp hA).1
    (fun j ↦ ((isNagStepSize_iff.mp hA).2.1 j).1) k

/-- Strict positivity `0 < A k` for `1 ≤ k` under `IsNagStepSize L A`. -/
lemma IsNagStepSize.pos {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) {k : ℕ} (hk : 1 ≤ k) :
    0 < A k :=
  seq_pos_of_diff_pos (isNagStepSize_iff.mp hA).1
    (fun j ↦ ((isNagStepSize_iff.mp hA).2.1 j).1) hk

/-- Strict step increment positivity `0 < A (k + 1) - A k` under `IsNagStepSize L A`. -/
lemma IsNagStepSize.pos_diff {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) (k : ℕ) :
    0 < A (k + 1) - A k := ((isNagStepSize_iff.mp hA).2.1 k).1

/-- Strict positivity of `∑_{i=1}^k A_i (A_{i+1} - A_i)` for `1 ≤ k` under `IsNagStepSize`. -/
lemma IsNagStepSize.sum_mul_diff_pos {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) {k : ℕ}
    (hk : 1 ≤ k) : 0 < ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i) :=
  sum_A_mul_diff_pos (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hk

/-- Strict positivity of `∑_{i=1}^k A_i (A_i - A_{i-1})` for `1 ≤ k` under `IsNagStepSize`. -/
lemma IsNagStepSize.sum_mul_prev_diff_pos {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) {k : ℕ}
    (hk : 1 ≤ k) : 0 < ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)) :=
  Finset.sum_pos' (fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    exact mul_nonneg (hA.nonneg (m + 1)) (hA.pos_diff m).le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, mul_pos (hA.pos le_rfl) (hA.pos_diff 0)⟩

/-- Quadratic step bound `L * (A (k + 1) - A k) ^ 2 ≤ 4 * A (k + 1)` under `IsNagStepSize`. -/
lemma IsNagStepSize.sq_diff_le {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hL : 0 < L)
    (k : ℕ) : L * (A (k + 1) - A k) ^ 2 ≤ 4 * A (k + 1) := by
  have hsq : (A (k + 1) - A k) ^ 2 ≤ (2 * Real.sqrt (A (k + 1) / L)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (A (k + 1) / L), (hA.pos_diff k).le])
      ((isNagStepSize_iff.mp hA).2.1 k).2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hA.nonneg (k + 1)) hL.le)] at hsq
  have hLne : L ≠ 0 := hL.ne'
  exact (mul_le_mul_of_nonneg_left hsq hL.le).trans_eq (by field_simp; ring)

/-- Uniform linear step bounds and quadratic cumulative bounds for `IsNagStepSize L A`. -/
theorem IsNagStepSize.exists_step_bounds {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    ∃ a₁ a₂ d₁ d₂ b₁ b₂ : ℝ, 0 < a₁ ∧ a₁ ≤ a₂ ∧ 0 < d₁ ∧ d₁ ≤ d₂ ∧ 0 < b₁ ∧ b₁ ≤ b₂ ∧
      ∀ k : ℕ, 1 ≤ k →
        (a₁ * k ≤ A (k + 1) - A k ∧ A (k + 1) - A k ≤ a₂ * k) ∧
        (d₁ * k ≤ A k - A (k - 1) ∧ A k - A (k - 1) ≤ d₂ * k) ∧
        (b₁ * (k : ℝ) ^ 2 ≤ A k ∧ A k ≤ b₂ * (k : ℝ) ^ 2) := by
  have h0 : A 0 = 0 := (isNagStepSize_iff.mp hA).1
  obtain ⟨c₂, hc₂⟩ := (isNagStepSize_iff.mp hA).2.2.isBigO.bound
  obtain ⟨c₁, hc₁⟩ := (isNagStepSize_iff.mp hA).2.2.isBigO_symm.bound
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hc₂.and hc₁)
  have hc1_pos : 0 < c₁ := by
    have h1 := (hK (max K 1) (le_max_left K 1)).2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hA.pos_diff _).le] at h1
    nlinarith [hA.pos_diff (max K 1), show (0 : ℝ) < max K 1 by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)]
  have hsmall : ∀ N : ℕ, ∃ m₁ m₂ : ℝ, 0 < m₁ ∧
      ∀ k, 1 ≤ k → k ≤ N → m₁ * k ≤ A (k + 1) - A k ∧ A (k + 1) - A k ≤ m₂ * k := by
    intro N; induction N with
    | zero => exact ⟨1, 1, one_pos, fun _ _ _ ↦ by omega⟩
    | succ n ih =>
      obtain ⟨m₁, m₂, hm1, hm⟩ := ih; let r := (A (n + 2) - A (n + 1)) / ((n : ℝ) + 1)
      refine ⟨min m₁ r, max m₂ r, lt_min hm1 (div_pos (hA.pos_diff _) (by positivity)),
        fun k hk1 hkN ↦ ?_⟩
      rcases eq_or_lt_of_le hkN with rfl | hklt
      · have heq : r * ((n + 1 : ℕ) : ℝ) = A (n + 2) - A (n + 1) := by
          dsimp [r]; rw [Nat.cast_succ]; field_simp
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq heq,
          heq.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (hm k hk1 (Nat.lt_succ_iff.mp hklt)).1,
          (hm k hk1 (Nat.lt_succ_iff.mp hklt)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  obtain ⟨m₁, m₂, hm1, hm⟩ := hsmall K
  let a₁ := min (1 / c₁) m₁; let a₂ := max c₂ m₂
  have ha1 : 0 < a₁ := lt_min (one_div_pos.mpr hc1_pos) hm1
  have ha_bd : ∀ k, 1 ≤ k → a₁ * k ≤ A (k + 1) - A k ∧ A (k + 1) - A k ≤ a₂ * k := fun k hk ↦ by
    rcases le_or_gt K k with hKk | hkK
    · obtain ⟨h2, h1⟩ := hK k hKk
      rw [Real.norm_of_nonneg (hA.pos_diff k).le, Real.norm_of_nonneg (Nat.cast_nonneg k)] at h1 h2
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (by rw [one_div_mul_eq_div, div_le_iff₀ hc1_pos]; linarith),
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (hm k hk hkK.le).1,
        (hm k hk hkK.le).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have ha12 : a₁ ≤ a₂ := by have h := ha_bd 1 le_rfl; simp at h; linarith
  let d₁ := min (a₁ / 2) (A 1 - A 0); let d₂ := max a₂ (A 1 - A 0)
  have hd1 : 0 < d₁ := lt_min (half_pos ha1) (hA.pos_diff 0)
  have hd12 : d₁ ≤ d₂ :=
    (min_le_left _ _).trans ((half_le_self ha1.le).trans (ha12.trans (le_max_left _ _)))
  have hd_bd : ∀ k, 1 ≤ k → d₁ * k ≤ A k - A (k - 1) ∧ A k - A (k - 1) ≤ d₂ * k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, Nat.cast_one, mul_one]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    · obtain ⟨m, rfl, hm1⟩ : ∃ m, k = m + 1 ∧ 1 ≤ m := ⟨k - 1, by omega, by omega⟩
      have hs := ha_bd m hm1; have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [Nat.add_sub_cancel, Nat.cast_succ]
      exact ⟨le_trans (by nlinarith [min_le_left (a₁ / 2) (A 1 - A 0)]) hs.1,
        hs.2.trans (by nlinarith [le_max_left a₂ (A 1 - A 0), ha1])⟩
  refine ⟨a₁, a₂, d₁, d₂, d₁ / 2, d₂, ha1, ha12, hd1, hd12, half_pos hd1,
    (half_le_self hd1.le).trans hd12, fun k hk ↦ ⟨ha_bd k hk, hd_bd k hk, ?_⟩⟩
  have hsumA := (sum_Icc_sub_eq h0 k).symm; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlow : d₁ * ((k : ℝ) * ((k : ℝ) + 1) / 2) ≤ A k := by
    rw [← sum_Icc_cast_one, hsumA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hd_bd i (Finset.mem_Icc.mp hi).1).1
  have hup : A k ≤ d₂ * ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
    rw [← sum_Icc_cast_one, hsumA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hd_bd i (Finset.mem_Icc.mp hi).1).2
  exact ⟨by nlinarith [hd1],
    hup.trans (mul_le_mul_of_nonneg_left (by nlinarith) (hd1.le.trans hd12))⟩

/-- Quadratic growth `A =Θ(k^2)` for any `IsNagStepSize L A`. -/
theorem IsNagStepSize.isTheta {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    IsTheta atTop A (fun k : ℕ ↦ (k : ℝ) ^ 2) := by
  obtain ⟨_, _, _, _, b₁, b₂, _, _, _, _, hb1, _, hbd⟩ := hA.exists_step_bounds
  refine ⟨IsBigO.of_bound b₂ (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩),
    IsBigO.of_bound (1 / b₁) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)⟩
  · rw [Real.norm_of_nonneg (hA.nonneg k), Real.norm_of_nonneg (by positivity)]
    exact (hbd k hk).2.2.2
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hA.nonneg k),
      one_div_mul_eq_div, le_div_iff₀ hb1]; linarith [(hbd k hk).2.2.1]

/-- Divergence `A k → ∞` under `IsNagStepSize L A`. -/
theorem IsNagStepSize.tendsto_atTop {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    Tendsto A atTop atTop := by
  obtain ⟨_, _, _, _, b₁, _, _, _, _, _, hb1, _, hbd⟩ := hA.exists_step_bounds
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun k hk ↦ (hbd k hk).2.2.1⟩)
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hb1)

end StepSizeHelpers

/-! ### Step-Size Schedules (`eqn:Nesterov-2`, `quadASeq`) -/

section Schedules

/-- Lower bound `1 ≤ nesterovAlpha k` for all `k`. -/
theorem one_le_nesterovAlpha : ∀ k : ℕ, 1 ≤ nesterovAlpha k
  | 0 => by simp
  | k + 1 => by
    rw [nesterovAlpha_succ]
    linarith [Real.one_le_sqrt.mpr (by nlinarith [one_le_nesterovAlpha k] :
      (1 : ℝ) ≤ 1 + 4 * nesterovAlpha k ^ 2)]

/-- Quadratic identity `\alpha_{k+1}^2 - \alpha_{k+1} = \alpha_k^2`. -/
theorem nesterovAlpha_sq (k : ℕ) :
    nesterovAlpha (k + 1) ^ 2 - nesterovAlpha (k + 1) = nesterovAlpha k ^ 2 := by
  rw [nesterovAlpha_succ]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * nesterovAlpha k ^ 2)
  linarith [show ((1 + Real.sqrt (1 + 4 * nesterovAlpha k ^ 2)) / 2) ^ 2 -
      (1 + Real.sqrt (1 + 4 * nesterovAlpha k ^ 2)) / 2 =
      (Real.sqrt (1 + 4 * nesterovAlpha k ^ 2) ^ 2 - 1) / 4 by ring]

/-- Linear lower bound `(k : ℝ) / 2 + 1 / 2 ≤ nesterovAlpha k`. -/
theorem nesterovAlpha_ge (k : ℕ) : (k : ℝ) / 2 + 1 / 2 ≤ nesterovAlpha k := by
  have hs : ∀ m : ℕ, (m : ℝ) / 2 + 1 ≤ nesterovAlpha m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m _ =>
      have hsq := Real.le_sqrt_of_sq_le (by nlinarith [one_le_nesterovAlpha m] :
        (2 * nesterovAlpha m) ^ 2 ≤ 1 + 4 * nesterovAlpha m ^ 2)
      rw [nesterovAlpha_succ, Nat.cast_succ]; linarith
  linarith [hs k]

/-- Linear upper bound `nesterovAlpha k ≤ k + 1`. -/
theorem nesterovAlpha_le (k : ℕ) : nesterovAlpha k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : Real.sqrt (1 + 4 * nesterovAlpha k ^ 2) ≤ 2 * nesterovAlpha k + 1 :=
      Real.sqrt_le_iff.mpr
        ⟨by linarith [one_le_nesterovAlpha k], by nlinarith [one_le_nesterovAlpha k]⟩
    rw [nesterovAlpha_succ, Nat.cast_succ]; linarith

/-- Asymptotic growth `nesterovAlpha =Θ(k)`. -/
theorem isTheta_nesterovAlpha : IsTheta atTop nesterovAlpha (fun k : ℕ ↦ (k : ℝ)) :=
  ⟨IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_nesterovAlpha k)),
      Real.norm_of_nonneg (by positivity)]; linarith [nesterovAlpha_le k]⟩),
   IsBigO.of_bound 2 (eventually_atTop.mpr ⟨1, fun k _ ↦ by
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (zero_le_one.trans (one_le_nesterovAlpha k))]
    linarith [nesterovAlpha_ge k]⟩)⟩

/-- Partial sum formula `∑_{i ≤ k} α_i = α_k^2`. -/
theorem sum_range_succ_nesterovAlpha :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), nesterovAlpha i = nesterovAlpha k ^ 2
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_nesterovAlpha k]; linarith [nesterovAlpha_sq k]

private lemma nesterovASeq_diff_eq (L : ℝ) (k : ℕ) :
    nesterovASeq L (k + 1) - nesterovASeq L k = (4 / L) * nesterovAlpha k := by
  rw [nesterovASeq_apply, nesterovASeq_apply, Finset.sum_range_succ, mul_add]; ring

private lemma nesterovASeq_succ_eq (L : ℝ) (k : ℕ) :
    nesterovASeq L (k + 1) = (4 / L) * nesterovAlpha k ^ 2 := by
  rw [nesterovASeq_apply, sum_range_succ_nesterovAlpha]

/-- Tight gradient step ratio `(\delta^+ A_k)^2 / (4 A_{k+1}) = 1 / L`. -/
theorem nesterovASeq_step_ratio {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    (nesterovASeq L (k + 1) - nesterovASeq L k) ^ 2 / (4 * nesterovASeq L (k + 1)) = 1 / L := by
  have ha := (zero_lt_one.trans_le (one_le_nesterovAlpha k)).ne'
  rw [nesterovASeq_diff_eq, nesterovASeq_succ_eq]; field_simp

/-- Momentum coefficient identity. -/
theorem nesterovASeq_momentum_coeff {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    nesterovASeq L k * (nesterovASeq L (k + 2) - nesterovASeq L (k + 1)) /
        (nesterovASeq L (k + 2) * (nesterovASeq L (k + 1) - nesterovASeq L k)) =
      (nesterovAlpha k - 1) / nesterovAlpha (k + 1) := by
  have ha0 := (zero_lt_one.trans_le (one_le_nesterovAlpha k)).ne'
  have ha1 := (zero_lt_one.trans_le (one_le_nesterovAlpha (k + 1))).ne'
  have hAk : nesterovASeq L k = (4 / L) * (nesterovAlpha k ^ 2 - nesterovAlpha k) := by
    linarith [nesterovASeq_diff_eq L k, nesterovASeq_succ_eq L k]
  rw [nesterovASeq_diff_eq L (k + 1), nesterovASeq_diff_eq L k, hAk, nesterovASeq_succ_eq L (k + 1)]
  field_simp

/-- Nesterov's sequence satisfies `IsNagStepSize L` for `0 < L`. -/
theorem isNagStepSize_nesterovASeq {L : ℝ} (hL : 0 < L) : IsNagStepSize L (nesterovASeq L) := by
  rw [isNagStepSize_iff]; refine ⟨by simp [nesterovASeq_apply], fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [nesterovASeq_diff_eq]
    exact mul_pos (div_pos (by positivity) hL) (zero_lt_one.trans_le (one_le_nesterovAlpha k))
  · rw [nesterovASeq_diff_eq, nesterovASeq_succ_eq]
    have hnn := zero_le_one.trans (one_le_nesterovAlpha k)
    rw [show (4 / L) * nesterovAlpha k ^ 2 / L = (2 / L * nesterovAlpha k) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]; ring_nf; exact le_rfl
  · simp_rw [nesterovASeq_diff_eq]
    exact isTheta_nesterovAlpha.const_mul_left (div_ne_zero (by norm_num) hL.ne')

/-- Forward difference `quadASeq L (k + 1) - quadASeq L k = 2 (k + 1) / L`. -/
theorem quadASeq_succ_sub (L : ℝ) (k : ℕ) :
    quadASeq L (k + 1) - quadASeq L k = 2 * ((k : ℝ) + 1) / L := by
  simp only [quadASeq_apply, Nat.cast_succ]; ring

/-- Gradient step ratio `(k + 1) / ((k + 2) * L)` for `quadASeq L`. -/
theorem quadASeq_step_ratio {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    (quadASeq L (k + 1) - quadASeq L k) ^ 2 / (4 * quadASeq L (k + 1)) =
      ((k : ℝ) + 1) / (((k : ℝ) + 2) * L) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [quadASeq_succ_sub, quadASeq_apply, Nat.cast_succ]; field_simp; ring

/-- Momentum coefficient `k / (k + 3)` for `quadASeq L`. -/
theorem quadASeq_momentum_coeff {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    quadASeq L k * (quadASeq L (k + 2) - quadASeq L (k + 1)) /
        (quadASeq L (k + 2) * (quadASeq L (k + 1) - quadASeq L k)) =
      (k : ℝ) / ((k : ℝ) + 3) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [quadASeq_succ_sub L (k + 1), quadASeq_succ_sub L k, quadASeq_apply L k,
    quadASeq_apply L (k + 2)]; push_cast; field_simp; ring

/-- The quadratic schedule `quadASeq L` satisfies `IsNagStepSize L` for `0 < L`. -/
theorem isNagStepSize_quadASeq {L : ℝ} (hL : 0 < L) : IsNagStepSize L (quadASeq L) := by
  rw [isNagStepSize_iff]; refine ⟨by simp [quadASeq_apply], fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [quadASeq_succ_sub]; positivity
  · rw [quadASeq_succ_sub, quadASeq_apply, Nat.cast_succ]
    have hsqrt : ((k : ℝ) + 1) / L ≤ Real.sqrt ((k + 1 : ℝ) * (k + 1 + 1) / L / L) :=
      Real.le_sqrt_of_sq_le (by
        have hpos : 0 ≤ ((k : ℝ) + 1) / L ^ 2 := by positivity
        linarith [show (k + 1 : ℝ) * (k + 1 + 1) / L / L - (((k : ℝ) + 1) / L) ^ 2 =
          ((k : ℝ) + 1) / L ^ 2 by ring])
    linarith [show 2 * (((k : ℝ) + 1) / L) = 2 * ((k : ℝ) + 1) / L by ring]
  · simp_rw [quadASeq_succ_sub]
    refine ⟨IsBigO.of_bound (4 / L) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩),
      IsBigO.of_bound (L / 2) (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)⟩
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      simpa [mul_div_right_comm] using
        div_le_div_of_nonneg_right (show 2 * ((k : ℝ) + 1) ≤ 4 * (k : ℝ) by linarith) hL.le
    · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hLne := hL.ne'
      linarith [show (L / 2) * (2 * ((k : ℝ) + 1) / L) = (k : ℝ) + 1 by field_simp]

end Schedules

/-! ### Finite Sum Identities (`app:coefficients`) -/

section FiniteSumHelpers

/-- Harmonic sum bound `∑_{i=1}^k 1/i ≤ 1 + log k` for `k ≥ 1`. -/
theorem sum_Icc_inv_le_one_add_log {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤ 1 + Real.log k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Nat.cast_succ]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    linarith [show (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) by
      field_simp [hm1_pos.ne']; ring]

/-- Finite sum identity `∑_{i=1}^k i (i + 1) = k (k + 1) (k + 2) / 3`. -/
theorem sum_Icc_mul_succ :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ((i : ℝ) + 1) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_mul_succ k, Nat.cast_succ]; ring

/-- Finite sum identity `∑_{i=1}^k i^2 (i + 1) = k (k + 1) (k + 2) (3k + 1) / 12`. -/
theorem sum_Icc_sq_mul_succ :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 * ((i : ℝ) + 1) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 1) / 12
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_sq_mul_succ k, Nat.cast_succ]; ring

/-- Finite sum identity `∑_{i=1}^k i (i + 1)^2 = k (k + 1) (k + 2) (3k + 5) / 12`. -/
theorem sum_Icc_mul_succ_sq :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ((i : ℝ) + 1) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 5) / 12
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_mul_succ_sq k, Nat.cast_succ]; ring

/-- Fundamental sum identity `∑_{i=1}^k A_i \delta^+ A_i + ∑_{i=1}^k A_i \delta^+ A_{i-1} =
A_k A_{k+1}` when `A 0 = 0`. -/
theorem sum_A_mul_diff_add {A : ℕ → ℝ} (hA0 : A 0 = 0) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i) +
        ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)) = A k * A (k + 1) := by
  induction k with
  | zero => simp [hA0]
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Nat.add_sub_cancel]; linarith

end FiniteSumHelpers

/-! ### Algorithm Equivalence, Energy Descent, and Dual Increment `p^{(k)}` -/

section VectorResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nagMethod_diff_smul_z_sub_raw {A : ℕ → ℝ} {k : ℕ} {x' x z' : E}
    (h3 : (A (k + 1) - A k) • z' = A (k + 1) • x' - A k • x) :
    (A (k + 1) - A k) • (z' - x') = A k • (x' - x) := by
  rw [smul_sub, h3, sub_smul, smul_sub]; abel

private lemma smul_z_eq_of_eq {A : ℕ → ℝ} {k : ℕ} (hA1 : A (k + 1) ≠ 0) {y x z : E}
    (h : y - x = ((A (k + 1) - A k) / A (k + 1)) • (z - x)) :
    (A (k + 1) - A k) • z = A (k + 1) • y - A k • x := by
  have h1 : A (k + 1) • (y - x) = (A (k + 1) - A k) • (z - x) := by
    rw [h, smul_smul, mul_div_cancel₀ _ hA1]
  rw [← sub_add_cancel z x, smul_add, ← h1]; simp only [smul_sub, sub_smul]; abel

private lemma z_sub_x_eq_of_smul {A : ℕ → ℝ} {k : ℕ} (hd : A (k + 1) - A k ≠ 0) {x' x z' : E}
    (h3 : (A (k + 1) - A k) • z' = A (k + 1) • x' - A k • x) :
    z' - x' = (A k / (A (k + 1) - A k)) • (x' - x) := by
  rw [← one_smul ℝ (z' - x'), ← one_div_mul_cancel hd, ← smul_smul,
    nagMethod_diff_smul_z_sub_raw h3, smul_smul, one_div_mul_eq_div]

private lemma norm_sq_sub_orth {u p : E} (hp : p ≠ 0) :
    let α := ⟪u, p⟫_ℝ / ‖p‖ ^ 2
    ‖u - α • p‖ ^ 2 ≤ ‖u - p‖ ^ 2 ∧
      ‖u‖ ^ 2 - ‖p‖ ^ 2 = ((α - 1) ^ 2 + 2 * (α - 1)) * ‖p‖ ^ 2 + ‖u - α • p‖ ^ 2 := by
  intro α
  have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have horth : ⟪u - α • p, p⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [α]; field_simp; ring
  have hsub : ‖u - p‖ ^ 2 = ‖u - α • p‖ ^ 2 + (α - 1) ^ 2 * ‖p‖ ^ 2 := by
    rw [show u - p = (u - α • p) + (α - 1) • p by rw [sub_smul, one_smul]; abel,
      norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : ‖u‖ ^ 2 = ‖u - α • p‖ ^ 2 + α ^ 2 * ‖p‖ ^ 2 := by
    conv_lhs => rw [show u = (u - α • p) + α • p by abel]
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  exact ⟨by linarith [mul_nonneg (sq_nonneg (α - 1)) (sq_nonneg ‖p‖)],
    by linarith [show α ^ 2 - 1 = (α - 1) ^ 2 + 2 * (α - 1) by ring]⟩

/-- Excess squared-norm bound `‖u‖^2 - ‖p⋆‖^2 ≤ b + 2 c + c^2 / ‖p⋆‖^2` from orthogonal
decomposition along `p⋆ = minNormPoint f ≠ 0`. -/
theorem norm_sq_sub_minNormPoint_sq_le_of_gap {f : E → ℝ} (hp : minNormPoint f ≠ 0) {u : E}
    {b c : ℝ} (hb : ‖u - minNormPoint f‖ ^ 2 ≤ b)
    (hα0 : 0 ≤ ⟪u, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1)
    (hα_le : ⟪u, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1 ≤ c / ‖minNormPoint f‖ ^ 2) :
    ‖u‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤ b + 2 * c + c ^ 2 / ‖minNormPoint f‖ ^ 2 := by
  have hp_pos : 0 < ‖minNormPoint f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  obtain ⟨_, hdecomp⟩ := norm_sq_sub_orth (u := u) hp
  have h1 := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hα0 (hα0.trans hα_le)).mpr hα_le) hp_pos.le
  have h2 := mul_le_mul_of_nonneg_right hα_le hp_pos.le
  rw [div_pow, sq (‖minNormPoint f‖ ^ 2), div_mul_eq_mul_div,
    mul_div_mul_right _ _ hp_pos.ne'] at h1
  rw [div_mul_cancel₀ _ hp_pos.ne'] at h2; linarith

private lemma norm_weighted_z_sq_le {A : ℕ → ℝ}
    (hAdiff : ∀ j, 0 < A (j + 1) - A j) {D den c : ℝ} (hD : 0 ≤ D) (hden : 0 < den)
    (hc : 0 ≤ c) {k : ℕ} {u pStar e₀ : E} {e : ℕ → E}
    (hu : u - pStar = (4 / den) • (c • e₀ + ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • e i))
    (he0 : ‖e₀‖ ≤ Real.sqrt (D / 2) * Real.sqrt (A (k + 1)))
    (hei : ∀ i ∈ Finset.Icc 1 k, ‖e i‖ ≤ Real.sqrt (D / 2) * Real.sqrt (A i)) :
    ‖u - pStar‖ ^ 2 ≤ 8 * ((c * Real.sqrt (A (k + 1)) +
        ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))) / den) ^ 2 * D := by
  let num := c * Real.sqrt (A (k + 1)) +
    ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))
  have h1 : ‖c • e₀‖ ≤ c * (Real.sqrt (D / 2) * Real.sqrt (A (k + 1))) := by
    rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left he0 hc
  have h2 : ‖∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • e i‖ ≤
      Real.sqrt (D / 2) * ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc 1 k, ‖(A i - A (i - 1)) • e i‖
        ≤ ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) * (Real.sqrt (D / 2) * Real.sqrt (A i)) :=
          Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
            simpa [Nat.add_sub_cancel, norm_smul, Real.norm_of_nonneg (hAdiff m).le] using
              mul_le_mul_of_nonneg_left (hei _ hi) (hAdiff m).le
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htri : ‖u - pStar‖ ≤ (4 / den) * (Real.sqrt (D / 2) * num) := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [norm_add_le (c • e₀) (∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • e i)]
  have hnum_nn : 0 ≤ num := add_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun i hi ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
      exact mul_nonneg (Real.sqrt_nonneg _) (hAdiff m).le)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hid : ((4 / den) * (Real.sqrt (D / 2) * num)) ^ 2 = 8 * (num / den) ^ 2 * D := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

private lemma nagDiscreteEnergy_zero {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0)
    {x₀ : E} {x z : ℕ → E} (hz0 : z 0 = x₀) (w : E) :
    nagDiscreteEnergy f A x z w 0 = ‖w - x₀‖ ^ 2 := by
  rw [nagDiscreteEnergy_def, hA0, zero_div, zero_mul, zero_add, hz0, zero_div, zero_smul,
    add_zero, norm_sub_rev]

variable [CompleteSpace E]

/-- Third update equation for `k ≥ 1`. -/
theorem IsNagMethod.sub_eq_smul_z_sub {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y z : ℕ → E}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k)
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) - x k = ((A (k + 1) - A k) / A k) • (z (k + 1) - x (k + 1)) := by
  rw [← one_smul ℝ (x (k + 1) - x k), ← one_div_mul_cancel (seq_pos_of_diff_pos hA0 hAdiff hk).ne',
    ← smul_smul, ← nagMethod_diff_smul_z_sub_raw ((isNagMethod_iff.mp hm).2.2 k).2.2, smul_smul,
    one_div_mul_eq_div]

/-- Uniqueness of the `z` sequence in `IsNagMethod`: `z = nagThreeZ A x`. -/
theorem IsNagMethod.eq_nagThreeZ {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y z : ℕ → E}
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) (hm : IsNagMethod f A x₀ x y z) :
    z = nagThreeZ A x := by
  rcases isNagMethod_iff.mp hm with ⟨hx0, hz0, hstep⟩
  ext (_ | k)
  · rw [nagThreeZ_zero, hx0, hz0]
  · rw [nagThreeZ_succ, ← (hstep k).2.2, smul_smul, one_div_mul_cancel (hAdiff k).ne', one_smul]

/-- Telescoping identity `A_k • x^{(k)} = ∑_{i=1}^k (A_i - A_{i-1}) • z^{(i)}` under
`IsNagMethod`. -/
theorem IsNagMethod.smul_x_eq_sum_z {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0) {x₀ : E}
    {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) (k : ℕ) :
    A k • x k = ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • z i := by
  induction k with
  | zero => simp [hA0]
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ← ih, Nat.add_sub_cancel,
      ((isNagMethod_iff.mp hm).2.2 k).2.2]; abel

/-- Forward reduction (`\label{eqn:NAG-method}` → `\label{eqn:NAG-method-2}`). -/
theorem IsNagMethod.to_isNagMethodTwo {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y z : ℕ → E}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k)
    (hm : IsNagMethod f A x₀ x y z) : IsNagMethodTwo f A x₀ x y := by
  rcases isNagMethod_iff.mp hm with ⟨hx0, hz0, hstep⟩
  rw [isNagMethodTwo_iff]; refine ⟨hx0, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · have hy0 := (hstep 0).1; rwa [hx0, hz0, sub_self, smul_zero, sub_eq_zero] at hy0
  · have hA1 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos k)).ne'
    rcases hstep k with ⟨h1, h2, h3⟩
    have hdiff : A (k + 1) • (x (k + 1) - y k) = (A (k + 1) - A k) • (z (k + 1) - z k) := by
      simp only [smul_sub, h3, smul_z_eq_of_eq hA1 h1]; abel
    have hxy : x (k + 1) - y k =
        -(((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f (y k)) := by
      rw [← one_smul ℝ (x (k + 1) - y k), ← one_div_mul_cancel hA1, ← smul_smul, hdiff, h2,
        smul_smul, smul_smul, ← neg_smul]; congr 1; field_simp
    rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' hxy
  · have hA2 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos (k + 1))).ne'
    have hdk := (hAdiff k).ne'; have h1 := (hstep (k + 1)).1
    rw [z_sub_x_eq_of_smul hdk (hstep k).2.2, smul_smul,
      show ((A (k + 2) - A (k + 1)) / A (k + 2)) * (A k / (A (k + 1) - A k)) =
        A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k)) by field_simp] at h1
    exact eq_add_of_sub_eq' h1

/-- Backward reconstruction (`\label{eqn:NAG-method-2}` → `\label{eqn:NAG-method}`). -/
theorem IsNagMethodTwo.to_isNagMethod {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y : ℕ → E}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k)
    (hm : IsNagMethodTwo f A x₀ x y) : IsNagMethod f A x₀ x y (nagThreeZ A x) := by
  rcases isNagMethodTwo_iff.mp hm with ⟨hx0, hy0, hstep⟩
  rw [isNagMethod_iff]
  have h3 : ∀ k, (A (k + 1) - A k) • nagThreeZ A x (k + 1) =
      A (k + 1) • x (k + 1) - A k • x k := fun k ↦ by
    rw [nagThreeZ_succ, smul_smul, mul_one_div_cancel (hAdiff k).ne', one_smul]
  have h1 : ∀ k, y k - x k = ((A (k + 1) - A k) / A (k + 1)) • (nagThreeZ A x k - x k) := by
    rintro (_ | m)
    · rw [hx0, hy0, nagThreeZ_zero, hx0, sub_self, smul_zero]
    · have hdm := (hAdiff m).ne'
      have hA2 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos (m + 1))).ne'
      rw [z_sub_x_eq_of_smul hdm (h3 m), smul_smul,
        show ((A (m + 2) - A (m + 1)) / A (m + 2)) * (A m / (A (m + 1) - A m)) =
          A m * (A (m + 2) - A (m + 1)) / (A (m + 2) * (A (m + 1) - A m)) by field_simp,
        (hstep m).2, add_sub_cancel_left]
  refine ⟨hx0, by rw [nagThreeZ_zero, hx0], fun k ↦ ⟨h1 k, ?_, h3 k⟩⟩
  have hdk := (hAdiff k).ne'; have hA1 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos k)).ne'
  have hdiff : (A (k + 1) - A k) • (nagThreeZ A x (k + 1) - nagThreeZ A x k) =
      A (k + 1) • (x (k + 1) - y k) := by
    rw [smul_sub, h3 k, smul_z_eq_of_eq hA1 (h1 k), smul_sub]; abel
  rw [← one_smul ℝ (nagThreeZ A x (k + 1) - nagThreeZ A x k), ← one_div_mul_cancel hdk,
    ← smul_smul, hdiff, (hstep k).1, sub_sub_cancel_left, smul_neg, smul_neg, smul_smul,
    smul_smul, ← neg_smul]; congr 2; field_simp

/-- Equivalence between `\label{eqn:NAG-method}` and `\label{eqn:NAG-method-2}`. -/
theorem isNagMethod_iff_isNagMethodTwo {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y : ℕ → E}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k) :
    (∃ z, IsNagMethod f A x₀ x y z) ↔ IsNagMethodTwo f A x₀ x y :=
  ⟨fun ⟨_, hz⟩ ↦ hz.to_isNagMethodTwo hA0 hAdiff,
    fun hm ↦ ⟨nagThreeZ A x, hm.to_isNagMethod hA0 hAdiff⟩⟩

/-- Canonical `nagThreeZ` equivalence between `\label{eqn:NAG-method}` and
`\label{eqn:NAG-method-2}`. -/
theorem isNagMethod_nagThreeZ_iff_isNagMethodTwo {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y : ℕ → E}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k) :
    IsNagMethod f A x₀ x y (nagThreeZ A x) ↔ IsNagMethodTwo f A x₀ x y :=
  ⟨fun hm ↦ hm.to_isNagMethodTwo hA0 hAdiff, fun hm ↦ hm.to_isNagMethod hA0 hAdiff⟩

/-- Canonical two-sequence iterates `(nagTwoX, nagTwoY)` satisfy `IsNagMethodTwo`. -/
theorem isNagMethodTwo_nagTwo (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) :
    IsNagMethodTwo f A x₀ (nagTwoX f A x₀) (nagTwoY f A x₀) :=
  isNagMethodTwo_iff.mpr ⟨nagTwoX_zero _ _ _, nagTwoY_zero _ _ _,
    fun k ↦ ⟨nagTwoX_succ _ _ _ k, nagTwoY_succ _ _ _ k⟩⟩

/-- Canonical three-sequence iterates satisfy `IsNagMethod` when `A 0 = 0` and `0 < δ^+ A_k`. -/
theorem isNagMethod_nagTwo (f : E → ℝ) {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) (x₀ : E) :
    IsNagMethod f A x₀ (nagTwoX f A x₀) (nagTwoY f A x₀) (nagThreeZ A (nagTwoX f A x₀)) :=
  (isNagMethodTwo_nagTwo f A x₀).to_isNagMethod hA0 hAdiff

/-- **Discrete Lyapunov energy descent**:
`\mathcal{V}_w^{(k+1)} - \mathcal{V}_w^{(k)} ≤ -(A_k \delta^+ A_k / 8) ⟪∇g(y^{(k)}), p⋆⟫`. -/
theorem nagDiscreteEnergy_step_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z)
    (w : E) (k : ℕ) :
    nagDiscreteEnergy f A x z w (k + 1) - nagDiscreteEnergy f A x z w k ≤
      -(A k * (A (k + 1) - A k) / 8) * ⟪gradient (shiftedObj f) (y k), minNormPoint f⟫_ℝ := by
  let g := shiftedObj f; let pStar := minNormPoint f
  let dAk := A (k + 1) - A k; let s := dAk ^ 2 / (4 * A (k + 1))
  have hA0 := (isNagStepSize_iff.mp hA).1; have hdAk := hA.pos_diff k; have hAk := hA.nonneg k
  have hAk1 : 0 < A (k + 1) := hA.pos (Nat.succ_pos k)
  have hAk1_ne := hAk1.ne'; have hs : 0 ≤ s := by positivity
  have hg := hf.shiftedObj_isSmoothConvex
  have hm2 := isNagMethodTwo_iff.mp (hm.to_isNagMethodTwo hA0 fun j ↦ hA.pos_diff j)
  have hm_raw := isNagMethod_iff.mp hm
  have hgrad_f : gradient f (y k) = gradient g (y k) + pStar := by rw [hf.gradient_shiftedObj]; abel
  have hux : (x (k + 1) + s • pStar) - y k = -s • gradient g (y k) := by
    rw [show (x (k + 1) + s • pStar) - y k = (x (k + 1) - y k) + s • pStar by abel,
      (hm2.2.2 k).1, sub_sub_cancel_left, hgrad_f]; simp only [s, dAk, neg_smul, smul_add]; module
  have hlin : A (k + 1) • ((x (k + 1) + s • pStar) - y k) =
      dAk • (z (k + 1) - w + (dAk / 4) • pStar) + A k • (x k - y k) + dAk • (w - y k) := by
    have hAks : A (k + 1) * s = dAk ^ 2 / 4 := by dsimp [s]; field_simp
    have hz3 : A (k + 1) • x (k + 1) = dAk • z (k + 1) + A k • x k := by
      dsimp [dAk]; rw [(hm_raw.2.2 k).2.2]; abel
    rw [smul_sub, smul_add, smul_smul, hAks, hz3, show A (k + 1) = A k + dAk by dsimp [dAk]; ring]
    simp only [add_smul, smul_add, smul_sub, smul_smul,
      show dAk * (dAk / 4) = dAk ^ 2 / 4 by ring]; abel
  have hpart1 : A (k + 1) * g (x (k + 1)) - A k * g (x k) - dAk * g w ≤
      dAk * ⟪gradient g (y k), z (k + 1) - w + (dAk / 4) • pStar⟫_ℝ +
        (L * dAk ^ 4 / (32 * A (k + 1))) * ‖gradient g (y k)‖ ^ 2 := by
    have hsm := mul_le_mul_of_nonneg_left
      (hg.apply_le_add_inner_add_div (y k) (x (k + 1) + s • pStar)) hAk1.le
    have hst := mul_le_mul_of_nonneg_left
      (hf.shiftedObj_le_add_smul_minNormPoint (x (k + 1)) hs) hAk1.le
    have hnu : ‖(x (k + 1) + s • pStar) - y k‖ ^ 2 = s ^ 2 * ‖gradient g (y k)‖ ^ 2 := by
      rw [hux, norm_smul, norm_neg, Real.norm_of_nonneg hs, mul_pow]
    have hq : A (k + 1) * (L / 2 * (s ^ 2 * ‖gradient g (y k)‖ ^ 2)) =
        (L * dAk ^ 4 / (32 * A (k + 1))) * ‖gradient g (y k)‖ ^ 2 := by dsimp [s]; field_simp; ring
    rw [mul_add, mul_add, ← real_inner_smul_right, hnu, hlin, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hq] at hsm
    have hx : A k * (g (y k) - g (x k) + ⟪gradient g (y k), x k - y k⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hAk (by linarith [hg.add_inner_le (y k) (x k)])
    have hw : dAk * (g (y k) - g w + ⟪gradient g (y k), w - y k⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdAk.le (by linarith [hg.add_inner_le (y k) w])
    have hs1 : A (k + 1) * g (y k) - A k * g (x k) - dAk * g w =
        A k * (g (y k) - g (x k)) + dAk * (g (y k) - g w) := by dsimp [dAk]; ring
    linarith
  let a := z (k + 1) + (A (k + 1) / 4) • pStar - w
  let b := z k + (A k / 4) • pStar - w
  have hab : a - b = -(dAk / 4) • gradient g (y k) := by
    have h1 : a - b = (z (k + 1) - z k) + ((A (k + 1) - A k) / 4) • pStar := by
      dsimp [a, b]; module
    rw [h1, (hm_raw.2.2 k).2.1, hgrad_f]; dsimp [dAk]; module
  have hpart2 : ‖a‖ ^ 2 - ‖b‖ ^ 2 =
      -(dAk / 2) * ⟪gradient g (y k), a⟫_ℝ - (dAk ^ 2 / 16) * ‖gradient g (y k)‖ ^ 2 := by
    have hb := norm_sub_sq_real a (a - b)
    rw [sub_sub_cancel, hab, real_inner_smul_right, real_inner_comm, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity), mul_pow] at hb
    linarith [show (dAk / 4) ^ 2 * ‖gradient g (y k)‖ ^ 2 =
      dAk ^ 2 / 16 * ‖gradient g (y k)‖ ^ 2 by ring]
  have hinner : (dAk / 2) * ⟪gradient g (y k), z (k + 1) - w + (dAk / 4) • pStar⟫_ℝ -
      (dAk / 2) * ⟪gradient g (y k), a⟫_ℝ = -(A k * dAk / 8) * ⟪gradient g (y k), pStar⟫_ℝ := by
    have hv : (z (k + 1) - w + (dAk / 4) • pStar) - a = -(A k / 4) • pStar := by
      dsimp [a, dAk]; module
    rw [← mul_sub, ← inner_sub_right, hv, real_inner_smul_right]; ring
  have hV : nagDiscreteEnergy f A x z w (k + 1) - nagDiscreteEnergy f A x z w k =
      (A (k + 1) * g (x (k + 1)) - A k * g (x k) - dAk * g w) / 2 + (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    simp only [nagDiscreteEnergy_def, g, pStar, dAk, a, b]; ring
  have hdrop : 0 ≤ (dAk ^ 2 / 16) * (1 - L * dAk ^ 2 / (4 * A (k + 1))) * ‖gradient g (y k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (hA.sq_diff_le hf.pos k)))) (sq_nonneg _)
  have hcalc : (L * dAk ^ 4 / (32 * A (k + 1)) * ‖gradient g (y k)‖ ^ 2) / 2 -
      dAk ^ 2 / 16 * ‖gradient g (y k)‖ ^ 2 =
      -((dAk ^ 2 / 16) * (1 - L * dAk ^ 2 / (4 * A (k + 1))) * ‖gradient g (y k)‖ ^ 2) := by
    field_simp; ring
  have hhalf := div_le_div_of_nonneg_right hpart1 (by positivity : (0 : ℝ) ≤ 2)
  linarith

/-- Nonincreasing single step `nagDiscreteEnergy f A x z w (k + 1) ≤ ... k`. -/
theorem nagDiscreteEnergy_succ_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z)
    (w : E) (k : ℕ) : nagDiscreteEnergy f A x z w (k + 1) ≤ nagDiscreteEnergy f A x z w k := by
  have hc : 0 ≤ A k * (A (k + 1) - A k) / 8 :=
    div_nonneg (mul_nonneg (hA.nonneg k) (hA.pos_diff k).le) (by positivity)
  linarith [nagDiscreteEnergy_step_le hf hA hm w k,
    mul_nonneg hc (hf.inner_grad_shiftedObj_minNormPoint_nonneg (y k))]

/-- **Nonincreasing discrete energy**:
`Antitone (nagDiscreteEnergy f A x z w)`. -/
theorem antitone_nagDiscreteEnergy {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z)
    (w : E) : Antitone (nagDiscreteEnergy f A x z w) :=
  antitone_nat_of_succ_le (nagDiscreteEnergy_succ_le hf hA hm w)

/-- **Shifted objective convergence rate**: for all `w : E` and
`k ≥ 1`, `g(x^{(k)}) ≤ g(w) + 2 ‖w - x₀‖^2 / A_k`. -/
theorem shiftedObj_nagDiscrete_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z)
    (w : E) {k : ℕ} (hk : 1 ≤ k) :
    shiftedObj f (x k) ≤ shiftedObj f w + 2 * ‖w - x₀‖ ^ 2 / A k := by
  have hle := antitone_nagDiscreteEnergy hf hA hm w (Nat.zero_le k)
  rw [nagDiscreteEnergy_def, nagDiscreteEnergy_zero (isNagStepSize_iff.mp hA).1
    (isNagMethod_iff.mp hm).2.1 w] at hle
  have h1 : (shiftedObj f (x k) - shiftedObj f w) * A k ≤ 2 * ‖w - x₀‖ ^ 2 := by
    linarith [sq_nonneg ‖z k + (A k / 4) • minNormPoint f - w‖]
  linarith [(le_div_iff₀ (hA.pos hk)).mpr h1]

/-- **EReal convergence of shifted objective** (`\label{thm:NAG_value_discrete}`, including
`⨅ g = -∞`): `g(x^{(k)}) → ⨅ v, (g v : EReal)`. -/
theorem tendsto_shiftedObj_ereal_nagDiscrete {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    Tendsto (fun k ↦ (shiftedObj f (x k) : EReal)) atTop
      (𝓝 (⨅ v : E, (shiftedObj f v : EReal))) := by
  rw [tendsto_order]
  refine ⟨fun _ ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (iInf_le _ (x k)), fun b hb ↦ ?_⟩
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · obtain ⟨w, hw⟩ := iInf_lt_iff.mp hb
    have hb_bot : b ≠ ⊥ := ne_bot_of_gt hw
    have hwr : shiftedObj f w < b.toReal := by
      rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hb_top hb_bot]
    filter_upwards [eventually_ge_atTop 1,
      ((tendsto_const_nhds (x := 2 * ‖w - x₀‖ ^ 2)).div_atTop hA.tendsto_atTop).eventually
        (Iio_mem_nhds (sub_pos.mpr hwr))] with k hk1 hkε
    rw [← EReal.coe_toReal hb_top hb_bot, EReal.coe_lt_coe_iff]
    linarith [shiftedObj_nagDiscrete_le hf hA hm w hk1]

/-- Finite-valued convergence of `shiftedObj f (x k)` when `shiftedObj f` is bounded below. -/
theorem tendsto_shiftedObj_nagDiscrete {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) (hbdd : BddBelow (Set.range (shiftedObj f))) :
    Tendsto (fun k ↦ shiftedObj f (x k)) atTop (𝓝 (⨅ v : E, shiftedObj f v)) := by
  rw [tendsto_order]
  refine ⟨fun _ ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (ciInf_le hbdd (x k)), fun _ hb ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_const_nhds (x := 2 * ‖w - x₀‖ ^ 2)).div_atTop hA.tendsto_atTop).eventually
      (Iio_mem_nhds (sub_pos.mpr hw))] with k hk1 hkε
  linarith [shiftedObj_nagDiscrete_le hf hA hm w hk1]

/-- **Gradient convergence** (`\label{thm:NAG_value_discrete}` Corollary):
when `HasMinNormPoint f`, `∇f(x^{(k)}) → p⋆`. -/
theorem tendsto_grad_nagDiscrete {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 (minNormPoint f)) :=
  hf.tendsto_grad_of_tendsto_shiftedObj hmin (tendsto_shiftedObj_nagDiscrete hf hA hm
    ((hasMinNormPoint_iff_bddBelow_shiftedObj f).mp hmin))

/-! ### Non-Asymptotic Bounds for `p^{(k)}` (`thm:NAG_discrete`) -/

/-- Primal-dual anchor bound `‖z^{(i)} - x_0 + (A_i / 4) p⋆‖ ≤ √(D_f(x_0, p⋆) / 2) √A_i`
derived from nonincreasing discrete energy. -/
theorem IsNagMethod.norm_z_sub_x0_add_smul_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) (i : ℕ) :
    ‖z i - x₀ + (A i / 4) • minNormPoint f‖ ≤
      Real.sqrt (dualDivReal f x₀ (minNormPoint f) / 2) * Real.sqrt (A i) := by
  have hV := antitone_nagDiscreteEnergy hf hA hm x₀ (Nat.zero_le i)
  rw [nagDiscreteEnergy_def, nagDiscreteEnergy_zero (isNagStepSize_iff.mp hA).1
    (isNagMethod_iff.mp hm).2.1 x₀, sub_self, norm_zero, zero_pow (by norm_num)] at hV
  have hmul := mul_le_mul_of_nonneg_left (shiftedObj_sub_le_dualDivReal hmin x₀ (x i))
    (div_nonneg (hA.nonneg i) (by positivity : (0 : ℝ) ≤ 2))
  have hD := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hA.nonneg i),
    show z i - x₀ + (A i / 4) • minNormPoint f = z i + (A i / 4) • minNormPoint f - x₀ by abel]
  linarith

private lemma nagPSeq_eq_sum_z {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagPSeq A x k =
      (4 / ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)) •
        (-A k • z (k + 1) + ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • z i) := by
  have h3 := fun j ↦ ((isNagMethod_iff.mp hm).2.2 j).2.2
  have hAk := (seq_pos_of_diff_pos hA0 hAdiff hk).ne'
  have hd := (hAdiff k).ne'; have hS := (sum_A_mul_diff_pos hA0 hAdiff hk).ne'
  have hP : nagPSeq A x k = (4 * A (k + 1) / ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)) •
      (x (k + 1) - z (k + 1)) := by
    rw [nagPSeq_def, nagPScale_def, hm.sub_eq_smul_z_sub hA0 hAdiff hk, smul_smul,
      show z (k + 1) - x (k + 1) = -(x (k + 1) - z (k + 1)) by abel, smul_neg, ← neg_smul]
    congr 1; field_simp
  have hvec : A (k + 1) • (x (k + 1) - z (k + 1)) =
      -A k • z (k + 1) + ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • z i := by
    rw [smul_sub, ← hm.smul_x_eq_sum_z hA0 k,
      show A (k + 1) • x (k + 1) = (A (k + 1) - A k) • z (k + 1) + A k • x k by rw [h3 k]; abel]
    module
  rw [hP, ← hvec, smul_smul]; congr 1; field_simp

/-- Convex-combination representation:
for `k ≥ 1`, `p^{(k)} = (∑_{i=1}^k A_i \delta^+ A_i)⁻¹ ∑_{j=1}^k A_j \delta^+ A_j ∇f(y^{(j)})`. -/
theorem nagPSeq_eq_convex_grad {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagPSeq A x k =
      (∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i))⁻¹ •
        ∑ j ∈ Finset.Icc 1 k, (A j * (A (j + 1) - A j)) • gradient f (y j) := by
  have hm_raw := isNagMethod_iff.mp hm
  have hsum_eq : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, (A i - A (i - 1)) • (z i - z (m + 1)) =
        (1 / 4 : ℝ) • ∑ j ∈ Finset.Icc 1 m, (A j * (A j + (A (j + 1) - A j) - A j)) •
          gradient f (y j) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep : z (m + 1) - z (m + 2) =
          ((A (m + 2) - A (m + 1)) / 4) • gradient f (y (m + 1)) := by
        rw [← neg_sub (z (m + 2)), (hm_raw.2.2 (m + 1)).2.1, neg_smul, neg_neg]
      have hsplit : ∑ i ∈ Finset.Icc 1 m, (A i - A (i - 1)) • (z i - z (m + 2)) =
          ∑ i ∈ Finset.Icc 1 m, (A i - A (i - 1)) • (z i - z (m + 1)) +
            A m • (z (m + 1) - z (m + 2)) := by
        rw [← sum_Icc_sub_eq hA0 m, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_add]; congr 1; abel
      rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hsplit, ih,
        Nat.add_sub_cancel, hstep, smul_add]; module
  have hsum_eq' : ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (z i - z (k + 1)) =
      (1 / 4 : ℝ) • ∑ j ∈ Finset.Icc 1 k, (A j * (A (j + 1) - A j)) • gradient f (y j) := by
    simpa [add_sub_cancel_left] using hsum_eq k
  have hdiff_z : -A k • z (k + 1) + ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • z i =
      ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (z i - z (k + 1)) := by
    rw [neg_smul, ← sum_Icc_sub_eq hA0 k, Finset.sum_smul, ← sub_eq_neg_add,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_sub]
  rw [nagPSeq_eq_sum_z hA0 hAdiff hm hk, hdiff_z, hsum_eq', smul_smul]; congr 1; ring

/-- **Theorem (`\label{thm:NAG_discrete}` (a))**: `p^{(k)} ∈ dom f⋆` for all `k ≥ 1`. -/
theorem nagPSeq_mem_dualDomain {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagPSeq A x k ∈ dualDomain f := by
  let S := ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)
  have hS : 0 < S := sum_A_mul_diff_pos hA0 hAdiff hk
  rw [nagPSeq_eq_convex_grad hA0 hAdiff hm hk, Finset.smul_sum]; simp_rw [smul_smul]
  exact (convex_dualDomain f).sum_mem (fun j hj ↦ mul_nonneg (inv_nonneg.mpr hS.le)
    (mul_nonneg (seq_pos_of_diff_pos hA0 hAdiff (Finset.mem_Icc.mp hj).1).le (hAdiff j).le))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']) (fun j _ ↦ gradient_mem_dualDomain hf (y j))

/-- **Theorem (`\label{thm:NAG_discrete}` (b))**:
`‖p^{(k)} - p⋆‖^2 ≤ B_k D_f(x_0, p⋆)` for all `k ≥ 1`. -/
theorem norm_nagPSeq_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagPSeq A x k - minNormPoint f‖ ^ 2 ≤
      nagBCoeff A k * dualDivReal f x₀ (minNormPoint f) := by
  have h0 := (isNagStepSize_iff.mp hA).1; have hAdiff := fun j ↦ hA.pos_diff j
  let pStar := minNormPoint f; let S := ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)
  have hS : 0 < S := hA.sum_mul_diff_pos hk
  have hp_coeff : A k * (A (k + 1) / 4) - ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) * (A i / 4) =
      S / 4 := by
    rw [show ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) * (A i / 4) =
      (∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) / 4 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith [sum_A_mul_diff_add h0 k]
  have hdiff_id : nagPSeq A x k - pStar =
      (4 / S) • (A k • (-(z (k + 1) - x₀ + (A (k + 1) / 4) • pStar)) +
        ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (z i - x₀ + (A i / 4) • pStar)) := by
    rw [nagPSeq_eq_sum_z h0 hAdiff hm hk]
    have hx0 : ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • x₀ = A k • x₀ := by
      rw [← Finset.sum_smul, sum_Icc_sub_eq h0 k]
    have hp' : ∑ i ∈ Finset.Icc 1 k, ((A i - A (i - 1)) * (A i / 4)) • pStar =
        (A k * (A (k + 1) / 4) - S / 4) • pStar := by
      rw [← Finset.sum_smul]; congr 1; linarith [hp_coeff]
    conv_lhs =>
      rw [← show (4 / S) • (S / 4) • pStar = pStar by
          rw [smul_smul, show (4 / S) * (S / 4) = 1 by field_simp [hS.ne'], one_smul], ← smul_sub]
    congr 1; simp only [smul_neg, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, smul_smul, hx0]; rw [hp']; module
  have hnz := hm.norm_z_sub_x0_add_smul_le hf hA hmin
  have hbd := norm_weighted_z_sq_le hAdiff (dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀)
    hS (hA.nonneg k) hdiff_id (by rw [norm_neg]; exact hnz (k + 1)) (fun i _ ↦ hnz i)
  dsimp only [S] at hbd; rwa [← nagBCoeff_def A k] at hbd

/-- Parallel gap bounds `0 ≤ ⟪p^{(k)}, p⋆⟫ / ‖p⋆‖^2 - 1 ≤ C_k D_f(x_0, p⋆) / ‖p⋆‖^2`
for `k ≥ 1` when `p⋆ ≠ 0`. -/
theorem IsNagMethod.nagP_parallel_gap_bounds {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (hp0 : minNormPoint f ≠ 0)
    {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ⟪nagPSeq A x k, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1 ∧
      ⟪nagPSeq A x k, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1 ≤
        nagCCoeff A k * dualDivReal f x₀ (minNormPoint f) / ‖minNormPoint f‖ ^ 2 := by
  have h0 := (isNagStepSize_iff.mp hA).1; have hAdiff := fun j ↦ hA.pos_diff j
  let pStar := minNormPoint f; let D := dualDivReal f x₀ pStar
  let S := ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)
  have hS : 0 < S := hA.sum_mul_diff_pos hk
  have hp_pos : 0 < ‖pStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hinner_eq : ⟪nagPSeq A x k, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1 =
      (∑ j ∈ Finset.Icc 1 k, A j * (A (j + 1) - A j) *
        ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ) / (‖pStar‖ ^ 2 * S) := by
    rw [nagPSeq_eq_convex_grad h0 hAdiff hm hk, real_inner_smul_left, sum_inner]
    have hsplit : ∑ j ∈ Finset.Icc 1 k, ⟪(A j * (A (j + 1) - A j)) • gradient f (y j), pStar⟫_ℝ =
        ∑ j ∈ Finset.Icc 1 k, A j * (A (j + 1) - A j) *
          ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ + ‖pStar‖ ^ 2 * S := by
      have hterm : ∀ j, ⟪(A j * (A (j + 1) - A j)) • gradient f (y j), pStar⟫_ℝ =
          A j * (A (j + 1) - A j) * ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ +
            A j * (A (j + 1) - A j) * ‖pStar‖ ^ 2 := fun j ↦ by
        rw [real_inner_smul_left, hf.gradient_shiftedObj (y j), inner_sub_left,
          real_inner_self_eq_norm_sq]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [S]; ring
    rw [hsplit]; change (S⁻¹ * _) / ‖pStar‖ ^ 2 - 1 = _
    rw [inv_eq_one_div, one_div_mul_eq_div, div_div, div_sub_one (mul_ne_zero hS.ne' hp_pos.ne')]
    ring
  refine ⟨?_, ?_⟩
  · rw [hinner_eq]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hA.nonneg j)
      (hAdiff j).le) (hf.inner_grad_shiftedObj_minNormPoint_nonneg (y j)))
      (mul_nonneg hp_pos.le hS.le)
  · have hIcc_range : ∑ j ∈ Finset.Icc 1 k, A j * (A (j + 1) - A j) *
        ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ =
        ∑ j ∈ Finset.range (k + 1), A j * (A (j + 1) - A j) *
          ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ := by
      rw [show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), h0, zero_mul, zero_mul, zero_add]
    have hstep_sum : ∑ j ∈ Finset.range (k + 1), A j * (A (j + 1) - A j) *
          ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ ≤
        8 * (nagDiscreteEnergy f A x z x₀ 0 - nagDiscreteEnergy f A x z x₀ (k + 1)) := by
      rw [← Finset.sum_range_sub' (nagDiscreteEnergy f A x z x₀) (k + 1), Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by linarith [nagDiscreteEnergy_step_le hf hA hm x₀ j]
    have hV0 : nagDiscreteEnergy f A x z x₀ 0 = 0 := by
      rw [nagDiscreteEnergy_zero h0 (isNagMethod_iff.mp hm).2.1 x₀, sub_self, norm_zero,
        zero_pow (by norm_num)]
    have hVk1 : -nagDiscreteEnergy f A x z x₀ (k + 1) ≤ (A (k + 1) / 2) * D := by
      rw [nagDiscreteEnergy_def]
      have hmul := mul_le_mul_of_nonneg_left (shiftedObj_sub_le_dualDivReal hmin x₀ (x (k + 1)))
        (div_nonneg (hA.nonneg (k + 1)) (by positivity : (0 : ℝ) ≤ 2))
      dsimp only [pStar, D]
      linarith [sq_nonneg ‖z (k + 1) + (A (k + 1) / 4) • minNormPoint f - x₀‖]
    have hnum_le : ∑ j ∈ Finset.Icc 1 k, A j * (A (j + 1) - A j) *
        ⟪gradient (shiftedObj f) (y j), pStar⟫_ℝ ≤ 4 * A (k + 1) * D := by rw [hIcc_range]; linarith
    rw [hinner_eq, nagCCoeff_def]
    exact (div_le_div_of_nonneg_right hnum_le (mul_nonneg hp_pos.le hS.le)).trans_eq (by ring)

/-- **Theorem (`\label{thm:NAG_discrete}` (c))**: when `minNormPoint f ≠ 0`, for all `k ≥ 1`,
`‖p^{(k)}‖^2 - ‖p⋆‖^2 ≤ C'_k D_f(x_0, p⋆) + (C_k D_f(x_0, p⋆))^2 / ‖p⋆‖^2`. -/
theorem norm_nagPSeq_sq_sub_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (hp0 : minNormPoint f ≠ 0)
    {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagPSeq A x k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      nagCPrimeCoeff A k * dualDivReal f x₀ (minNormPoint f) +
        (nagCCoeff A k * dualDivReal f x₀ (minNormPoint f)) ^ 2 / ‖minNormPoint f‖ ^ 2 := by
  obtain ⟨hα0, hα_le⟩ := hm.nagP_parallel_gap_bounds hf hA hmin hp0 hk
  have h1 := norm_sq_sub_minNormPoint_sq_le_of_gap hp0
    (norm_nagPSeq_sub_minNormPoint_sq_le hf hA hmin hm hk) hα0 hα_le
  rw [nagCPrimeCoeff_def]; linarith

end VectorResults

end Papers.arxiv_2602_08618

end
