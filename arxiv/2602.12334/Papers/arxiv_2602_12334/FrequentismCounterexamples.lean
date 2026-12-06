module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Hypothetical Frequentism via Biased Coin Sequences

This module formalizes the frequentist counterexamples of Jacopo Surace, *Reconstruction of
finite Quasi-Probability and Probability from Principles: The Role of Syntactic Locality*
(`arXiv:2602.12334v1`), illustrating internal inconsistencies of hypothetical (infinite)
frequentism even when all primitive coin outcomes have well-defined limiting relative
frequencies `0` and `1`:

- **Limiting relative frequency (`relFreq`, `HasLimitingFreq`)**: basic properties including
  uniqueness (`HasLimitingFreq.unique`), nonnegativity (`relFreq_nonneg`), upper bound
  (`relFreq_le_one`), and finite partition summation (`sum_relFreq_eq_one`).
- **Biased coin sequences (`constTailSeq`, `powTwoHeadSeq`)**: both the constant-tail sequence
  and the sparse dyadic-head sequence (returning `head` exclusively at powers of two $2^k$) have
  limiting relative frequency `0` for `head` and `1` for `tail`.
- **Single-column state-switching printer (`PrinterState`, `printerStateAt`, `oneColOutput`)**:
  under `constTailSeq`, the printed symbol `0` has limiting frequency $1 / 2$; under
  `powTwoHeadSeq`, the relative frequency of `0` remains bounded below by $2 / 3 > 1 / 2$ for
  every $n \ge 1$ while oscillating between subsequential limits $2 / 3$ and $5 / 6$, so neither
  `0` nor `1` admits a limiting frequency.
- **Two-column state-switching printer (`twoColOutput`)**: under `powTwoHeadSeq`, all four
  single-column local marginal frequencies exist and equal $1 / 2$, yet for every joint pair
  $(u, v) \in \{0, 1\} \times \{0, 1\}$, the joint relative frequency oscillates between $1 / 3$
  and $1 / 6$ along dyadic subsequences and fails to converge.

## Main declarations

- `Papers.arxiv_2602_12334.CoinOutcome`
- `Papers.arxiv_2602_12334.relFreq`
- `Papers.arxiv_2602_12334.HasLimitingFreq`
- `Papers.arxiv_2602_12334.HasLimitingFreq.unique`
- `Papers.arxiv_2602_12334.relFreq_nonneg`
- `Papers.arxiv_2602_12334.relFreq_le_one`
- `Papers.arxiv_2602_12334.sum_relFreq_eq_one`
- `Papers.arxiv_2602_12334.constTailSeq`
- `Papers.arxiv_2602_12334.powTwoHeadSeq`
- `Papers.arxiv_2602_12334.hasLimitingFreq_constTailSeq_head`
- `Papers.arxiv_2602_12334.hasLimitingFreq_constTailSeq_tail`
- `Papers.arxiv_2602_12334.hasLimitingFreq_powTwoHeadSeq_head`
- `Papers.arxiv_2602_12334.hasLimitingFreq_powTwoHeadSeq_tail`
- `Papers.arxiv_2602_12334.PrinterState`
- `Papers.arxiv_2602_12334.PrinterState.toggle`
- `Papers.arxiv_2602_12334.printerStateAt`
- `Papers.arxiv_2602_12334.oneColRule`
- `Papers.arxiv_2602_12334.oneColOutput`
- `Papers.arxiv_2602_12334.hasLimitingFreq_oneColOutput_constTailSeq_zero`
- `Papers.arxiv_2602_12334.hasLimitingFreq_oneColOutput_constTailSeq_one`
- `Papers.arxiv_2602_12334.printerStateAt_powTwoHeadSeq_of_Ico`
- `Papers.arxiv_2602_12334.two_thirds_le_relFreq_oneColOutput_powTwoHeadSeq_zero`
- `Papers.arxiv_2602_12334.oneColOutput_powTwoHeadSeq_gt_half`
- `Papers.arxiv_2602_12334.relFreq_oneColOutput_powTwoHeadSeq_zero_two_pow_even_sub_one`
- `Papers.arxiv_2602_12334.tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_even`
- `Papers.arxiv_2602_12334.tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_odd`
- `Papers.arxiv_2602_12334.not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq`
- `Papers.arxiv_2602_12334.not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq_one`
- `Papers.arxiv_2602_12334.twoColRule`
- `Papers.arxiv_2602_12334.twoColOutput`
- `Papers.arxiv_2602_12334.hasLimitingFreq_twoColOutput_fst_zero`
- `Papers.arxiv_2602_12334.hasLimitingFreq_twoColOutput_fst_one`
- `Papers.arxiv_2602_12334.hasLimitingFreq_twoColOutput_snd_zero`
- `Papers.arxiv_2602_12334.hasLimitingFreq_twoColOutput_snd_one`
- `Papers.arxiv_2602_12334.tendsto_relFreq_twoColOutput_powTwoHeadSeq_odd`
- `Papers.arxiv_2602_12334.tendsto_relFreq_twoColOutput_powTwoHeadSeq_even`
- `Papers.arxiv_2602_12334.not_exists_hasLimitingFreq_twoColOutput`

## Source correspondence

- `main.tex` (`arXiv:2602.12334v1`, lines 3290–3376):
  - Appendix H ("The case of irrational probabilities: against hypothetical/infinite
    frequentism", including Subsection H.1 on the single-column printer and Subsection H.2 on the
    two-column printer).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

/-! ### Coin outcomes and limiting relative frequencies -/

/-- Outcome of a single flip of a two-sided coin (`head` or `tail`). -/
inductive CoinOutcome
  | head
  | tail
  deriving DecidableEq, Repr

instance : Fintype CoinOutcome where
  elems := {.head, .tail}
  complete := fun x ↦ by cases x <;> simp

/-- Empirical relative frequency of outcome `v` over trials `1, …, n`
(equal to `0` at `n = 0` by real division convention). -/
@[expose]
noncomputable def relFreq {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter fun i ↦ f i = v).card : ℝ) / n

/-- Unfolding identity for `relFreq`. -/
theorem relFreq_def {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (n : ℕ) :
    relFreq f v n = (((Finset.Icc 1 n).filter fun i ↦ f i = v).card : ℝ) / n :=
  rfl

/-- Limiting relative frequency of outcome `v` along an infinite sequence `f : ℕ → α`. -/
@[expose]
def HasLimitingFreq {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (p : ℝ) : Prop :=
  Filter.Tendsto (relFreq f v) Filter.atTop (nhds p)

/-- Unfolding identity for `HasLimitingFreq`. -/
theorem hasLimitingFreq_iff {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (p : ℝ) :
    HasLimitingFreq f v p ↔ Filter.Tendsto (relFreq f v) Filter.atTop (nhds p) :=
  Iff.rfl

/-- Uniqueness of limiting relative frequency. -/
theorem HasLimitingFreq.unique {α : Type*} [DecidableEq α] {f : ℕ → α} {v : α} {p q : ℝ}
    (hp : HasLimitingFreq f v p) (hq : HasLimitingFreq f v q) : p = q :=
  tendsto_nhds_unique hp hq

/-- Relative frequencies are nonnegative. -/
theorem relFreq_nonneg {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (n : ℕ) :
    0 ≤ relFreq f v n := by
  rw [relFreq_def]
  positivity

/-- Relative frequencies over nonempty prefixes `1, …, n` (`n ≥ 1`) are bounded above by `1`. -/
theorem relFreq_le_one {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) {n : ℕ} (hn : 1 ≤ n) :
    relFreq f v n ≤ 1 := by
  rw [relFreq_def]
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [div_le_one hn_pos]
  have hcard : ((Finset.Icc 1 n).filter fun i ↦ f i = v).card ≤ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  exact_mod_cast hcard

/-- Relative frequencies over a finite outcome space sum to `1` for every `n ≥ 1`. -/
theorem sum_relFreq_eq_one {α : Type*} [DecidableEq α] [Fintype α] (f : ℕ → α) {n : ℕ}
    (hn : 1 ≤ n) : ∑ v : α, relFreq f v n = 1 := by
  simp only [relFreq_def, ← Finset.sum_div]
  have hpart : (∑ v : α, ((Finset.Icc 1 n).filter fun i ↦ f i = v).card) =
      (Finset.Icc 1 n).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise fun i _ ↦ Finset.mem_univ (f i)
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  have hcast : ((∑ v : α, ((Finset.Icc 1 n).filter fun i ↦ f i = v).card : ℕ) : ℝ) = n := by
    exact_mod_cast hpart.trans hcard
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sum] at hcast
  rw [hcast, div_self hn_ne]

/-- Any limiting relative frequency is nonnegative. -/
theorem hasLimitingFreq_nonneg {α : Type*} [DecidableEq α] {f : ℕ → α} {v : α} {p : ℝ}
    (hp : HasLimitingFreq f v p) : 0 ≤ p :=
  ge_of_tendsto' hp (relFreq_nonneg f v)

/-- Any limiting relative frequency is at most `1`. -/
theorem hasLimitingFreq_le_one {α : Type*} [DecidableEq α] {f : ℕ → α} {v : α} {p : ℝ}
    (hp : HasLimitingFreq f v p) : p ≤ 1 :=
  le_of_tendsto' hp fun n ↦ by
    rcases n with _ | n
    · simp [relFreq_def]
    · exact relFreq_le_one f v (Nat.succ_pos n)

private lemma hasLimitingFreq_complement_of_sum {α : Type*} [DecidableEq α] {f : ℕ → α}
    {u v : α} {p : ℝ} (hsum : ∀ n : ℕ, 1 ≤ n → relFreq f u n + relFreq f v n = 1)
    (hp : HasLimitingFreq f u p) : HasLimitingFreq f v (1 - p) := by
  have hsub : Filter.Tendsto (fun n ↦ 1 - relFreq f u n) Filter.atTop (nhds (1 - p)) :=
    tendsto_const_nhds.sub hp
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  linarith [hsum n hn]

/-- For a two-valued `CoinOutcome` sequence, `head` and `tail` relative frequencies sum to `1`
for every `n ≥ 1`. -/
theorem relFreq_coinOutcome_add (f : ℕ → CoinOutcome) {n : ℕ} (hn : 1 ≤ n) :
    relFreq f .head n + relFreq f .tail n = 1 := by
  have h := sum_relFreq_eq_one f hn
  have huniv : (Finset.univ : Finset CoinOutcome) = {.head, .tail} := by
    ext x
    cases x <;> simp
  rw [huniv, Finset.sum_pair (by decide)] at h
  exact h

/-- For a binary `Fin 2` sequence, the relative frequencies of `0` and `1` sum to `1` for every
`n ≥ 1`. -/
theorem relFreq_finTwo_add (f : ℕ → Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    relFreq f 0 n + relFreq f 1 n = 1 := by
  have h := sum_relFreq_eq_one f hn
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at h
  exact h

/-! ### Private counting and asymptotic helpers -/

private def countEq {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (s : Finset ℕ) : ℕ :=
  (s.filter fun i ↦ f i = v).card

private lemma relFreq_eq_countEq_div {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) (n : ℕ) :
    relFreq f v n = (countEq f v (Finset.Icc 1 n) : ℝ) / n :=
  rfl

private lemma icc_one_union_icc_succ {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private lemma countEq_Icc_split {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) {a b : ℕ}
    (hab : a ≤ b) :
    countEq f v (Finset.Icc 1 b) =
      countEq f v (Finset.Icc 1 a) + countEq f v (Finset.Icc (a + 1) b) := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) :=
    Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
  rw [countEq, ← icc_one_union_icc_succ hab, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rfl

private lemma countEq_mono {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) {s t : Finset ℕ}
    (hst : s ⊆ t) : countEq f v s ≤ countEq f v t :=
  Finset.card_le_card (Finset.filter_subset_filter _ hst)

private lemma countEq_eq_card {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) {s : Finset ℕ}
    (hf : ∀ i ∈ s, f i = v) : countEq f v s = s.card := by
  simp only [countEq]
  rw [Finset.filter_true_of_mem hf]

private lemma countEq_eq_zero {α : Type*} [DecidableEq α] (f : ℕ → α) (v : α) {s : Finset ℕ}
    (hf : ∀ i ∈ s, f i ≠ v) : countEq f v s = 0 := by
  simp only [countEq]
  rw [Finset.filter_false_of_mem hf, Finset.card_empty]

private lemma card_Icc_one_filter_even (n : ℕ) :
    ((Finset.Icc 1 n).filter Even).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.filter_insert]
    split_ifs with hev
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_of_mem_filter _ h)), ih]
      rcases hev with ⟨k, hk⟩
      omega
    · rw [ih]
      have hodd : Odd (n + 1) := Nat.not_even_iff_odd.1 hev
      rcases hodd with ⟨k, hk⟩
      omega

private lemma card_Icc_filter_even {a n : ℕ} (han : a ≤ n) :
    ((Finset.Icc (a + 1) n).filter Even).card = n / 2 - a / 2 := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) n) :=
    Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
  have hsum : ((Finset.Icc 1 n).filter Even).card =
      ((Finset.Icc 1 a).filter Even).card + ((Finset.Icc (a + 1) n).filter Even).card := by
    rw [← icc_one_union_icc_succ han, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [card_Icc_one_filter_even n, card_Icc_one_filter_even a] at hsum
  omega

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert]
    by_cases hpa : p a
    · simp only [hpa, not_true_eq_false, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter _ h)),
        Finset.card_insert_of_notMem ha]
      omega
    · simp only [hpa, not_false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter _ h)),
        Finset.card_insert_of_notMem ha]
      omega

private lemma card_Icc_filter_not_even {a n : ℕ} (han : a ≤ n) :
    ((Finset.Icc (a + 1) n).filter fun i ↦ ¬ Even i).card = (n - a) - (n / 2 - a / 2) := by
  have hpart := card_filter_add_card_filter_not (Finset.Icc (a + 1) n) Even
  have hcard : (Finset.Icc (a + 1) n).card = n - a := by
    rw [Nat.card_Icc]
    omega
  rw [card_Icc_filter_even han, hcard] at hpart
  omega

private lemma two_pow_two_mul_real (m : ℕ) : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
  rw [pow_mul]
  norm_num

private lemma tendsto_natCast_atTop_real :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil b)] with n hn
  exact (Nat.le_ceil b).trans (by exact_mod_cast hn)

private lemma tendsto_inv_linear_four_pow (A B : ℝ) (hA : 0 < A) :
    Filter.Tendsto (fun m : ℕ ↦ 1 / (A * (4 : ℝ) ^ m - B)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (4 : ℝ) ^ m) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m : ℕ ↦ ?_) tendsto_natCast_atTop_real
    have hnat : m ≤ 4 ^ m := le_trans m.lt_two_pow_self.le
      (Nat.pow_le_pow_left (by omega : 2 ≤ 4) m)
    exact_mod_cast hnat
  have hlin : Filter.Tendsto (fun m : ℕ ↦ A * (4 : ℝ) ^ m - B) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hA hpow)
        (tendsto_const_nhds (x := -B))
  exact tendsto_const_nhds.div_atTop hlin

private lemma tendsto_of_eq_add_mul_inv_four_pow {f : ℕ → ℝ} (L c A B : ℝ) (hA : 0 < A)
    (hf : ∀ m : ℕ, f m = L + c * (1 / (A * (4 : ℝ) ^ m - B))) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ L + c * (1 / (A * (4 : ℝ) ^ m - B)))
      Filter.atTop (nhds (L + c * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_linear_four_pow A B hA))
  rw [mul_zero, add_zero] at hlim
  exact hlim.congr fun m ↦ (hf m).symm

private lemma tendsto_relFreq_of_three_mul_count {α : Type*} [DecidableEq α]
    (f : ℕ → α) (v : α) (N : ℕ → ℕ) (L a b c d : ℝ) (ha : 0 < a) (hb : b < a)
    (hc : c = 3 * L * a)
    (hN : ∀ m : ℕ, (N m : ℝ) = a * (4 : ℝ) ^ m - b)
    (hcnt : ∀ m : ℕ, 3 * (countEq f v (Finset.Icc 1 (N m)) : ℝ) = c * (4 : ℝ) ^ m + d) :
    Filter.Tendsto (fun m ↦ relFreq f v (N m)) Filter.atTop (nhds L) := by
  refine tendsto_of_eq_add_mul_inv_four_pow L (d + 3 * L * b) (3 * a) (3 * b) (by positivity)
    fun m ↦ ?_
  rw [relFreq_eq_countEq_div, hN m]
  have h4pos : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  have hd1 : a * (4 : ℝ) ^ m - b ≠ 0 := by nlinarith
  have hd2 : 3 * a * (4 : ℝ) ^ m - 3 * b ≠ 0 := by nlinarith
  have hcm : (countEq f v (Finset.Icc 1 (N m)) : ℝ) = (c * (4 : ℝ) ^ m + d) / 3 := by
    linarith [hcnt m]
  rw [hcm, hc]
  field_simp [hd1, hd2]
  ring

private lemma two_pow_two_mul_add_one_sub_one_real (m : ℕ) :
    ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) = 2 * (4 : ℝ) ^ m - 1 := by
  have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  rw [Nat.cast_sub h1, pow_succ']
  push_cast
  rw [two_pow_two_mul_real]

private lemma two_pow_two_mul_add_two_sub_one_real (m : ℕ) :
    ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) = 4 * (4 : ℝ) ^ m - 1 := by
  have h1 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_two_pow
  have h2 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by
    rw [show 2 * m + 2 = (2 * m) + 2 by omega, pow_add]; norm_num; ring
  rw [Nat.cast_sub h1, h2]
  push_cast
  rw [two_pow_two_mul_real]

/-! ### Biased coin sequences `x` and `y` -/

/-- Completely biased coin sequence `x` returning `tail` at every trial. -/
@[expose]
def constTailSeq : ℕ → CoinOutcome :=
  fun _ ↦ .tail

/-- Pointwise evaluation of `constTailSeq`. -/
@[simp]
theorem constTailSeq_apply (n : ℕ) : constTailSeq n = .tail :=
  rfl

/-- Under `constTailSeq`, `head` has limiting relative frequency `0`. -/
theorem hasLimitingFreq_constTailSeq_head : HasLimitingFreq constTailSeq .head 0 := by
  have hzero : ∀ n : ℕ, relFreq constTailSeq .head n = 0 := by
    intro n
    rw [relFreq_eq_countEq_div, countEq_eq_zero _ _ fun _ _ ↦ by simp, Nat.cast_zero, zero_div]
  exact tendsto_const_nhds.congr fun n ↦ (hzero n).symm

/-- Under `constTailSeq`, `tail` has limiting relative frequency `1`. -/
theorem hasLimitingFreq_constTailSeq_tail : HasLimitingFreq constTailSeq .tail 1 := by
  simpa using hasLimitingFreq_complement_of_sum
    (fun n hn ↦ relFreq_coinOutcome_add constTailSeq hn) hasLimitingFreq_constTailSeq_head

/-- Decidability of whether a natural number `n` is a power of two `2 ^ k`. -/
local instance decidableExistsPowTwo (n : ℕ) : Decidable (∃ k : ℕ, n = 2 ^ k) :=
  decidable_of_iff (∃ k ∈ Finset.range (n + 1), n = 2 ^ k)
    ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_range.2 (hk ▸ Nat.lt_succ_of_lt k.lt_two_pow_self), hk⟩⟩

/-- Biased coin sequence `y` returning `head` when `n = 2 ^ k` for some `k : ℕ` and `tail`
otherwise. -/
@[expose]
def powTwoHeadSeq (n : ℕ) : CoinOutcome :=
  if ∃ k : ℕ, n = 2 ^ k then .head else .tail

/-- Unfolding identity for `powTwoHeadSeq`. -/
theorem powTwoHeadSeq_def (n : ℕ) :
    powTwoHeadSeq n = if ∃ k : ℕ, n = 2 ^ k then .head else .tail :=
  rfl

/-- Evaluation of `powTwoHeadSeq` at powers of two. -/
@[simp]
theorem powTwoHeadSeq_two_pow (k : ℕ) : powTwoHeadSeq (2 ^ k) = .head := by
  rw [powTwoHeadSeq_def]
  split_ifs with h
  · rfl
  · exfalso; exact h ⟨k, rfl⟩

/-- Characterization of trials where `powTwoHeadSeq` outputs `head`. -/
theorem powTwoHeadSeq_eq_head_iff (n : ℕ) :
    powTwoHeadSeq n = .head ↔ ∃ k : ℕ, n = 2 ^ k := by
  rw [powTwoHeadSeq_def]
  split_ifs with h <;> simp [h]

/-- Characterization of trials where `powTwoHeadSeq` outputs `tail`. -/
theorem powTwoHeadSeq_eq_tail_iff (n : ℕ) :
    powTwoHeadSeq n = .tail ↔ ¬ ∃ k : ℕ, n = 2 ^ k := by
  rw [powTwoHeadSeq_def]
  split_ifs with h <;> simp [h]

private lemma countEq_powTwoHeadSeq_head {n m : ℕ} (hm1 : 2 ^ m ≤ n) (hm2 : n < 2 ^ (m + 1)) :
    countEq powTwoHeadSeq .head (Finset.Icc 1 n) = m + 1 := by
  have hset : (Finset.Icc 1 n).filter (fun i ↦ powTwoHeadSeq i = .head) =
      (Finset.range (m + 1)).image (fun k ↦ 2 ^ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, powTwoHeadSeq_eq_head_iff,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hin⟩, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (lt_of_le_of_lt hin hm2)
    · rintro ⟨k, hkm, rfl⟩
      refine ⟨⟨Nat.one_le_two_pow, ?_⟩, k, rfl⟩
      exact (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ m)).trans hm1
  rw [countEq, hset, Finset.card_image_of_injective _ (Nat.pow_right_injective (by omega : 1 < 2)),
    Finset.card_range]

private lemma sq_succ_le_four_mul_two_pow : ∀ m : ℕ, (m + 1) ^ 2 ≤ 4 * 2 ^ m
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | m + 3 => by
    have ih := sq_succ_le_four_mul_two_pow (m + 2)
    calc (m + 3 + 1) ^ 2 ≤ (m + 3 + 1) ^ 2 + (m * m + 4 * m + 2) := Nat.le_add_right _ _
      _ = 2 * (m + 2 + 1) ^ 2 := by ring
      _ ≤ 2 * (4 * 2 ^ (m + 2)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (m + 3) := by rw [pow_succ' 2 (m + 2)]; ring

/-- Under `powTwoHeadSeq`, `head` has limiting relative frequency `0`. -/
theorem hasLimitingFreq_powTwoHeadSeq_head : HasLimitingFreq powTwoHeadSeq .head 0 := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ ((Nat.log 2 n : ℕ) : ℝ) + 1)
      Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.atTop_add ?_ tendsto_const_nhds
    refine tendsto_natCast_atTop_real.comp ?_
    refine Filter.tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (2 ^ M)] with n hn
    have hlt : 2 ^ M < 2 ^ (Nat.log 2 n + 1) :=
      lt_of_le_of_lt hn (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n)
    have hmlt : M < Nat.log 2 n + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt
    omega
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (((Nat.log 2 n : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine squeeze_zero' ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun n ↦ relFreq_nonneg powTwoHeadSeq .head n
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    rw [relFreq_eq_countEq_div, countEq_powTwoHeadSeq_head h1 h2]
    set m := Nat.log 2 n
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ m := by
      have hnat : ((m + 1) ^ 2 : ℝ) ≤ (4 * 2 ^ m : ℕ) := by
        exact_mod_cast sq_succ_le_four_mul_two_pow m
      push_cast at hnat ⊢
      exact hnat
    have h2m_le : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast h1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep1 : (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ m := by
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) h2m_pos h2m_le
    have hstep2 : ((m : ℝ) + 1) / (2 : ℝ) ^ m ≤ 4 / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ h2m_pos hm_pos]
      nlinarith
    exact hstep1.trans hstep2

/-- Under `powTwoHeadSeq`, `tail` has limiting relative frequency `1`. -/
theorem hasLimitingFreq_powTwoHeadSeq_tail : HasLimitingFreq powTwoHeadSeq .tail 1 := by
  simpa using hasLimitingFreq_complement_of_sum
    (fun n hn ↦ relFreq_coinOutcome_add powTwoHeadSeq hn) hasLimitingFreq_powTwoHeadSeq_head

/-! ### Single-column state-switching printer -/

/-- Internal two-valued state of the symbol printer. -/
inductive PrinterState
  | stateA
  | stateB
  deriving DecidableEq, Repr

instance : Fintype PrinterState where
  elems := {.stateA, .stateB}
  complete := fun x ↦ by cases x <;> simp

/-- Toggles the internal state of the printer between `stateA` and `stateB`. -/
@[expose]
def PrinterState.toggle : PrinterState → PrinterState
  | .stateA => .stateB
  | .stateB => .stateA

/-- Toggling `stateA` yields `stateB`. -/
@[simp]
theorem PrinterState.toggle_stateA : PrinterState.stateA.toggle = .stateB :=
  rfl

/-- Toggling `stateB` yields `stateA`. -/
@[simp]
theorem PrinterState.toggle_stateB : PrinterState.stateB.toggle = .stateA :=
  rfl

/-- Toggling twice returns the original state. -/
@[simp]
theorem PrinterState.toggle_toggle (s : PrinterState) : s.toggle.toggle = s := by
  cases s <;> rfl

/-- Internal printer state after the coin flip preceding step `t` (starting in `stateA` at `0`). -/
@[expose]
def printerStateAt (coin : ℕ → CoinOutcome) : ℕ → PrinterState
  | 0 => .stateA
  | t + 1 => match coin (t + 1) with
    | .head => (printerStateAt coin t).toggle
    | .tail => printerStateAt coin t

/-- Initial printer state before step `1`. -/
@[simp]
theorem printerStateAt_zero (coin : ℕ → CoinOutcome) : printerStateAt coin 0 = .stateA :=
  rfl

/-- One-step state transition of the printer. -/
@[simp]
theorem printerStateAt_succ (coin : ℕ → CoinOutcome) (t : ℕ) :
    printerStateAt coin (t + 1) = match coin (t + 1) with
      | .head => (printerStateAt coin t).toggle
      | .tail => printerStateAt coin t :=
  rfl

/-- Single-column output rule given internal state and time step `t`. -/
@[expose]
def oneColRule : PrinterState → ℕ → Fin 2
  | .stateA, t => if Even t then 0 else 1
  | .stateB, _ => 0

/-- Single-column output in `stateA`. -/
@[simp]
theorem oneColRule_stateA (t : ℕ) : oneColRule .stateA t = if Even t then 0 else 1 :=
  rfl

/-- Single-column output in `stateB`. -/
@[simp]
theorem oneColRule_stateB (t : ℕ) : oneColRule .stateB t = 0 :=
  rfl

/-- Single-column symbol sequence printed when driven by `coin`. -/
@[expose]
def oneColOutput (coin : ℕ → CoinOutcome) (t : ℕ) : Fin 2 :=
  oneColRule (printerStateAt coin t) t

/-- Unfolding identity for `oneColOutput`. -/
theorem oneColOutput_def (coin : ℕ → CoinOutcome) (t : ℕ) :
    oneColOutput coin t = oneColRule (printerStateAt coin t) t :=
  rfl

private lemma tendsto_relFreq_even_indicator {f : ℕ → Fin 2}
    (hf : ∀ t : ℕ, f t = if Even t then 0 else 1) :
    HasLimitingFreq f 0 (1 / 2) := by
  have hcount : ∀ n : ℕ, countEq f 0 (Finset.Icc 1 n) = n / 2 := by
    intro n
    have hfilt : (Finset.Icc 1 n).filter (fun i ↦ f i = 0) = (Finset.Icc 1 n).filter Even := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [hf i]
      split_ifs with hev <;> simp [hev]
    rw [countEq, hfilt, card_Icc_one_filter_even]
  have hlo : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_real)
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [relFreq_eq_countEq_div, hcount n]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiv_ineq : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have : n - 1 ≤ 2 * (n / 2) := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hn] at hcast
      push_cast at hcast ⊢
      exact hcast
    have hrew : (1 / 2 : ℝ) - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [relFreq_eq_countEq_div, hcount n]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiv_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Under `constTailSeq`, the single-column printer outputs `0` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_oneColOutput_constTailSeq_zero :
    HasLimitingFreq (oneColOutput constTailSeq) 0 (1 / 2) := by
  have hst : ∀ t : ℕ, printerStateAt constTailSeq t = .stateA := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [ih]
  refine tendsto_relFreq_even_indicator fun t ↦ ?_
  rw [oneColOutput_def, hst t, oneColRule_stateA]

/-- Under `constTailSeq`, the single-column printer outputs `1` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_oneColOutput_constTailSeq_one :
    HasLimitingFreq (oneColOutput constTailSeq) 1 (1 / 2) := by
  have h := hasLimitingFreq_complement_of_sum
    (fun n hn ↦ relFreq_finTwo_add (oneColOutput constTailSeq) hn)
    hasLimitingFreq_oneColOutput_constTailSeq_zero
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Exact printer state on every dyadic block `[2 ^ k, 2 ^ (k + 1))` under `powTwoHeadSeq`. -/
theorem printerStateAt_powTwoHeadSeq_of_Ico {k t : ℕ} (ht1 : 2 ^ k ≤ t) (ht2 : t < 2 ^ (k + 1)) :
    printerStateAt powTwoHeadSeq t = if Even k then .stateB else .stateA := by
  induction t generalizing k with
  | zero =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  | succ t ih =>
    by_cases hpow : t + 1 = 2 ^ k
    · rcases k with _ | k
      · have ht0 : t = 0 := by omega
        subst ht0
        have h1 : powTwoHeadSeq 1 = .head := by simpa using powTwoHeadSeq_two_pow 0
        simp [h1]
      · have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have h1 : 2 ^ k ≤ t := by omega
        have h2 : t < 2 ^ (k + 1) := by omega
        have hhead : powTwoHeadSeq (t + 1) = .head := by
          rw [hpow]
          exact powTwoHeadSeq_two_pow (k + 1)
        rw [printerStateAt_succ, hhead, ih h1 h2]
        by_cases hev : Even k
        · have hev1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; simp [hev]
          simp [hev, hev1]
        · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; simp [hev]
          simp [hev, hev1]
    · have h1 : 2 ^ k ≤ t := by omega
      have h2 : t < 2 ^ (k + 1) := by omega
      have htail : powTwoHeadSeq (t + 1) = .tail := by
        rw [powTwoHeadSeq_eq_tail_iff]
        rintro ⟨j, hj⟩
        have hlt1 : 2 ^ k < 2 ^ j := by omega
        have hlt2 : 2 ^ j < 2 ^ (k + 1) := by omega
        have hkj1 : k < j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt1
        have hkj2 : j < k + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt2
        omega
      rw [printerStateAt_succ, htail, ih h1 h2]

private lemma countEq_oneCol_dyadicBlock (k : ℕ) :
    countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) =
      if Even k then 2 ^ k else 2 ^ (k - 1) := by
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hk_le : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by omega
  split_ifs with hev
  · rw [countEq_eq_card]
    · rw [Nat.card_Icc]
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [oneColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp [hev]
  · have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · simp at hev
      · omega
    have hfilt : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun i ↦ oneColOutput powTwoHeadSeq i = 0) =
        (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter Even := by
      refine Finset.filter_congr fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [oneColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp only [hev, ↓reduceIte, oneColRule_stateA]
      split_ifs with hte <;> simp [hte]
    rw [countEq, hfilt]
    have hrew : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    rw [hrew, card_Icc_filter_even (by omega : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1)]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']
    have h1_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega

private lemma three_mul_countEq_oneCol_odd_even (m : ℕ) :
    3 * countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) =
      5 * 2 ^ (2 * m) - 2 ∧
    3 * countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) =
      2 * (2 ^ (2 * m + 2) - 1) := by
  induction m with
  | zero =>
    have h1 : countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 1) = 1 := by
      have h0 := countEq_oneCol_dyadicBlock 0
      simpa using h0
    have h2 : countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 3) = 2 := by
      have hsplit := countEq_Icc_split (oneColOutput powTwoHeadSeq) 0 (a := 1) (b := 3) (by omega)
      have h2_eq : Finset.Icc (1 + 1) 3 = Finset.Icc 2 (2 ^ (1 + 1) - 1) := by norm_num
      have hb1 := countEq_oneCol_dyadicBlock 1
      simp only [pow_one, Nat.not_even_one, ↓reduceIte, Nat.sub_self, pow_zero] at hb1
      rw [hsplit, h2_eq, h1, hb1]
      rfl
    have h0_idx : 2 ^ (2 * 0 + 1) - 1 = 1 := by norm_num
    have h2_idx : 2 ^ (2 * 0 + 2) - 1 = 3 := by norm_num
    rw [h0_idx, h2_idx, h1, h2]
    norm_num
  | succ m ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have hodd_step : 3 * countEq (oneColOutput powTwoHeadSeq) 0
        (Finset.Icc 1 (2 ^ (2 * (m + 1) + 1) - 1)) = 5 * 2 ^ (2 * (m + 1)) - 2 := by
      have hpow1 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_two_pow
      have hpk : 2 ^ (2 * m + 3) = 2 * 2 ^ (2 * m + 2) := pow_succ' 2 (2 * m + 2)
      have hle : 2 ^ (2 * m + 2) - 1 ≤ 2 ^ (2 * m + 3) - 1 := by omega
      have hsplit := countEq_Icc_split (oneColOutput powTwoHeadSeq) 0 hle
      have hrew : (2 ^ (2 * m + 2) - 1) + 1 = 2 ^ (2 * m + 2) := by omega
      have hb := countEq_oneCol_dyadicBlock (2 * m + 2)
      have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
      simp only [hev, ↓reduceIte] at hb
      have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hidx2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx, hsplit, hrew, hb, hidx2]
      omega
    refine ⟨hodd_step, ?_⟩
    have hpow1 : 1 ≤ 2 ^ (2 * (m + 1)) := Nat.one_le_two_pow
    have hpow_rel2 : 2 ^ (2 * (m + 1) + 1) = 2 * 2 ^ (2 * (m + 1)) := pow_succ' 2 (2 * (m + 1))
    have hpow_rel : 2 ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1) + 2 = (2 * (m + 1)) + 2 by omega, pow_add]
      norm_num
      ring
    have hle : 2 ^ (2 * (m + 1) + 1) - 1 ≤ 2 ^ (2 * (m + 1) + 2) - 1 := by omega
    have hsplit := countEq_Icc_split (oneColOutput powTwoHeadSeq) 0 hle
    have hrew : (2 ^ (2 * (m + 1) + 1) - 1) + 1 = 2 ^ (2 * (m + 1) + 1) := by omega
    have hb := countEq_oneCol_dyadicBlock (2 * (m + 1) + 1)
    have hodd : ¬ Even (2 * (m + 1) + 1) := Nat.not_even_iff_odd.2 ⟨m + 1, rfl⟩
    simp only [hodd, ↓reduceIte, Nat.add_sub_cancel] at hb
    rw [hsplit, hrew, hb]
    omega

/-- For every `n ≥ 1`, the relative frequency of `0` printed by the single-column printer under
`powTwoHeadSeq` is at least `2 / 3`. -/
theorem two_thirds_le_relFreq_oneColOutput_powTwoHeadSeq_zero (n : ℕ) (hn : 1 ≤ n) :
    (2 / 3 : ℝ) ≤ relFreq (oneColOutput powTwoHeadSeq) 0 n := by
  have hk1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hk2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hnat : 2 * n ≤ 3 * countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 n) := by
    rcases Nat.even_or_odd (Nat.log 2 n) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : Nat.log 2 n = 2 * m := by omega
      rw [hm2] at hk1 hk2
      rcases m with _ | m
      · have hn1 : n = 1 := by omega
        subst hn1
        have h0 := countEq_oneCol_dyadicBlock 0
        simp only [pow_zero, zero_add, pow_one, Nat.reduceSub, Even.zero, ↓reduceIte] at h0
        omega
      · have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hidx] at hk1 hk2
        have h2m2 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_two_pow
        have hpk : 2 ^ (2 * m + 2 + 1) = 2 * 2 ^ (2 * m + 2) := pow_succ' 2 (2 * m + 2)
        have hle : 2 ^ (2 * m + 2) - 1 ≤ n := by omega
        have hsplit := countEq_Icc_split (oneColOutput powTwoHeadSeq) 0 hle
        have hrew : (2 ^ (2 * m + 2) - 1) + 1 = 2 ^ (2 * m + 2) := by omega
        have hrem : countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc (2 ^ (2 * m + 2)) n) =
            n - (2 ^ (2 * m + 2) - 1) := by
          rw [countEq_eq_card]
          · rw [Nat.card_Icc]
            omega
          · intro t ht
            simp only [Finset.mem_Icc] at ht
            have ht2 : t < 2 ^ (2 * m + 2 + 1) := lt_of_le_of_lt ht.2 hk2
            rw [oneColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
            have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
            simp [hev]
        have hprev := (three_mul_countEq_oneCol_odd_even m).2
        rw [hsplit, hrew, hrem]
        omega
    · rw [hm] at hk1 hk2
      have h2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      have h2m1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := pow_succ' 2 (2 * m)
      have hpow4 : 2 ^ (2 * m + 1 + 1) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add]
        norm_num
        ring
      have hle : 2 ^ (2 * m + 1) - 1 ≤ n := le_trans (Nat.sub_le _ 1) hk1
      have hsplit := countEq_Icc_split (oneColOutput powTwoHeadSeq) 0 hle
      have hrew : (2 ^ (2 * m + 1) - 1) + 1 = 2 ^ (2 * m + 1) := Nat.sub_add_cancel (by omega)
      have hfilt : (Finset.Icc (2 ^ (2 * m + 1)) n).filter
          (fun i ↦ oneColOutput powTwoHeadSeq i = 0) =
          (Finset.Icc (2 ^ (2 * m + 1)) n).filter Even := by
        refine Finset.filter_congr fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht2 : t < 2 ^ (2 * m + 1 + 1) := lt_of_le_of_lt ht.2 hk2
        rw [oneColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
        have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.2 ⟨m, rfl⟩
        simp only [hodd, ↓reduceIte, oneColRule_stateA]
        split_ifs with hte <;> simp [hte]
      have hrem : countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc (2 ^ (2 * m + 1)) n) =
          n / 2 - (2 ^ (2 * m + 1) - 1) / 2 := by
        conv_lhs => rw [countEq, hfilt, ← hrew]
        exact card_Icc_filter_even hle
      have hprev := (three_mul_countEq_oneCol_odd_even m).1
      have hpow_half : (2 ^ (2 * m + 1) - 1) / 2 = 2 ^ (2 * m) - 1 := by
        rw [h2m1]; omega
      have hDQ : 2 ^ (2 * m) ≤ n / 2 := by
        rw [h2m1] at hk1; omega
      have hsub_add : (n / 2 - (2 ^ (2 * m) - 1)) + 2 ^ (2 * m) = n / 2 + 1 := by omega
      have hlt_n : n + 1 ≤ 4 * 2 ^ (2 * m) := by
        rw [← hpow4]; exact hk2
      have hdiv_ge : n ≤ 2 * (n / 2) + 1 := by omega
      have hprev_eq : 3 * countEq (oneColOutput powTwoHeadSeq) 0
          (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) + 2 = 5 * 2 ^ (2 * m) := by omega
      rw [hsplit, hrew, hrem, hpow_half]
      linarith
  rw [relFreq_eq_countEq_div]
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hn_pos]
  have hcast : (2 : ℝ) * n ≤
      3 * (countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 n) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- For every `n ≥ 1`, the relative frequency of `0` printed by the single-column printer under
`powTwoHeadSeq` is strictly greater than `1 / 2`. -/
theorem oneColOutput_powTwoHeadSeq_gt_half (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) < relFreq (oneColOutput powTwoHeadSeq) 0 n :=
  lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 2 / 3)
    (two_thirds_le_relFreq_oneColOutput_powTwoHeadSeq_zero n hn)

/-- Exact relative frequency `2 / 3` along the subsequence `2 ^ (2 * m + 2) - 1`. -/
theorem relFreq_oneColOutput_powTwoHeadSeq_zero_two_pow_even_sub_one (m : ℕ) :
    relFreq (oneColOutput powTwoHeadSeq) 0 (2 ^ (2 * m + 2) - 1) = 2 / 3 := by
  rw [relFreq_eq_countEq_div]
  have hcount := (three_mul_countEq_oneCol_odd_even m).2
  have hpos : (0 : ℝ) < ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ (2 * m + 2) - 1 := by
      have : 4 ≤ 2 ^ (2 * m + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    positivity
  have hcast :
      3 * (countEq (oneColOutput powTwoHeadSeq) 0 (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℝ) =
        2 * ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  rw [div_eq_div_iff hpos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

/-- Convergence to `2 / 3` along the subsequence `2 ^ (2 * m + 2) - 1`. -/
theorem tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_even :
    Filter.Tendsto (fun m ↦ relFreq (oneColOutput powTwoHeadSeq) 0 (2 ^ (2 * m + 2) - 1))
      Filter.atTop (nhds (2 / 3)) :=
  tendsto_const_nhds.congr fun m ↦
    (relFreq_oneColOutput_powTwoHeadSeq_zero_two_pow_even_sub_one m).symm

/-- Convergence to `5 / 6` along the subsequence `2 ^ (2 * m + 1) - 1`. -/
theorem tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_odd :
    Filter.Tendsto (fun m ↦ relFreq (oneColOutput powTwoHeadSeq) 0 (2 ^ (2 * m + 1) - 1))
      Filter.atTop (nhds (5 / 6)) := by
  refine tendsto_relFreq_of_three_mul_count (oneColOutput powTwoHeadSeq) 0
    (fun m ↦ 2 ^ (2 * m + 1) - 1) (5 / 6) 2 1 5 (-2) (by norm_num) (by norm_num)
    (by norm_num) two_pow_two_mul_add_one_sub_one_real fun m ↦ ?_
  have hcount := (three_mul_countEq_oneCol_odd_even m).1
  have h2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have hnat : ((3 * countEq (oneColOutput powTwoHeadSeq) 0
      (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℕ) : ℝ) = ((5 * 2 ^ (2 * m) - 2 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  rw [Nat.cast_sub (by omega : 2 ≤ 5 * 2 ^ (2 * m))] at hnat
  push_cast at hnat
  rw [two_pow_two_mul_real] at hnat
  linarith

/-- Non-existence of limiting relative frequency for `0` in the single-column printer under
`powTwoHeadSeq`. -/
theorem not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq :
    ¬ ∃ p, HasLimitingFreq (oneColOutput powTwoHeadSeq) 0 p := by
  rintro ⟨p, hp⟩
  have hsub_even : Filter.Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + 2) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : m < 2 ^ (2 * m + 2) := lt_of_le_of_lt (by omega : m ≤ 2 * m + 2)
      (Nat.lt_two_pow_self)
    omega
  have hsub_odd : Filter.Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + 1) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : m < 2 ^ (2 * m + 1) := lt_of_le_of_lt (by omega : m ≤ 2 * m + 1)
      (Nat.lt_two_pow_self)
    omega
  have hp_even : p = 2 / 3 :=
    tendsto_nhds_unique (hp.comp hsub_even) tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_even
  have hp_odd : p = 5 / 6 :=
    tendsto_nhds_unique (hp.comp hsub_odd) tendsto_relFreq_oneColOutput_powTwoHeadSeq_zero_odd
  linarith

/-- Non-existence of limiting relative frequency for `1` in the single-column printer under
`powTwoHeadSeq`. -/
theorem not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq_one :
    ¬ ∃ p, HasLimitingFreq (oneColOutput powTwoHeadSeq) 1 p := by
  rintro ⟨p, hp⟩
  apply not_exists_hasLimitingFreq_oneColOutput_powTwoHeadSeq
  refine ⟨1 - p, ?_⟩
  have hsum : ∀ n : ℕ, 1 ≤ n →
      relFreq (oneColOutput powTwoHeadSeq) 1 n + relFreq (oneColOutput powTwoHeadSeq) 0 n = 1 :=
    fun n hn ↦ by linarith [relFreq_finTwo_add (oneColOutput powTwoHeadSeq) hn]
  exact hasLimitingFreq_complement_of_sum hsum hp

/-! ### Two-column state-switching printer -/

/-- Two-column output rule given internal state and time step `t`. -/
@[expose]
def twoColRule : PrinterState → ℕ → Fin 2 × Fin 2
  | .stateA, t => if Even t then (0, 1) else (1, 0)
  | .stateB, t => if Even t then (0, 0) else (1, 1)

/-- Two-column output in `stateA`. -/
@[simp]
theorem twoColRule_stateA (t : ℕ) :
    twoColRule .stateA t = if Even t then (0, 1) else (1, 0) :=
  rfl

/-- Two-column output in `stateB`. -/
@[simp]
theorem twoColRule_stateB (t : ℕ) :
    twoColRule .stateB t = if Even t then (0, 0) else (1, 1) :=
  rfl

/-- Two-column symbol sequence printed when driven by `coin`. -/
@[expose]
def twoColOutput (coin : ℕ → CoinOutcome) (t : ℕ) : Fin 2 × Fin 2 :=
  twoColRule (printerStateAt coin t) t

/-- Unfolding identity for `twoColOutput`. -/
theorem twoColOutput_def (coin : ℕ → CoinOutcome) (t : ℕ) :
    twoColOutput coin t = twoColRule (printerStateAt coin t) t :=
  rfl

/-- Under `powTwoHeadSeq`, the left column outputs `0` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_twoColOutput_fst_zero :
    HasLimitingFreq (fun t ↦ (twoColOutput powTwoHeadSeq t).1) 0 (1 / 2) := by
  refine tendsto_relFreq_even_indicator fun t ↦ ?_
  rw [twoColOutput_def]
  cases printerStateAt powTwoHeadSeq t <;> simp <;> split_ifs <;> rfl

/-- Under `powTwoHeadSeq`, the left column outputs `1` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_twoColOutput_fst_one :
    HasLimitingFreq (fun t ↦ (twoColOutput powTwoHeadSeq t).1) 1 (1 / 2) := by
  have h := hasLimitingFreq_complement_of_sum
    (fun n hn ↦ relFreq_finTwo_add (fun t ↦ (twoColOutput powTwoHeadSeq t).1) hn)
    hasLimitingFreq_twoColOutput_fst_zero
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

private lemma countEq_twoCol_snd_pair (j : ℕ) (hj : 1 ≤ j) :
    countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0
      (Finset.Icc (2 * j) (2 * j + 1)) = 1 := by
  have hk1 : 2 ^ Nat.log 2 (2 * j) ≤ 2 * j := Nat.pow_log_le_self 2 (by omega : 2 * j ≠ 0)
  have hk2 : 2 * j < 2 ^ (Nat.log 2 (2 * j) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * j)
  set k := Nat.log 2 (2 * j)
  have hk_pos : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk2; omega
    · omega
  have hpow_even : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hk2_odd : 2 * j + 1 < 2 ^ (k + 1) := by omega
  have hk1_odd : 2 ^ k ≤ 2 * j + 1 := by omega
  have hst0 := printerStateAt_powTwoHeadSeq_of_Ico hk1 hk2
  have hst1 := printerStateAt_powTwoHeadSeq_of_Ico hk1_odd hk2_odd
  have hpair : Finset.Icc (2 * j) (2 * j + 1) = {2 * j, 2 * j + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hev0 : Even (2 * j) := ⟨j, by omega⟩
  have hodd1 : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.2 ⟨j, rfl⟩
  rw [countEq, hpair, Finset.filter_insert, Finset.filter_singleton]
  split_ifs at hst0 hst1 with hk_ev
  · have h0 : (twoColOutput powTwoHeadSeq (2 * j)).2 = 0 := by
      rw [twoColOutput_def, hst0, twoColRule_stateB]
      simp [hev0]
    have h1 : (twoColOutput powTwoHeadSeq (2 * j + 1)).2 ≠ 0 := by
      rw [twoColOutput_def, hst1, twoColRule_stateB]
      simp [hodd1]
    simp [h0, h1]
  · have h0 : (twoColOutput powTwoHeadSeq (2 * j)).2 ≠ 0 := by
      rw [twoColOutput_def, hst0, twoColRule_stateA]
      simp [hev0]
    have h1 : (twoColOutput powTwoHeadSeq (2 * j + 1)).2 = 0 := by
      rw [twoColOutput_def, hst1, twoColRule_stateA]
      simp [hodd1]
    simp [h0, h1]

private lemma countEq_twoCol_snd_two_mul_add_one (m : ℕ) :
    countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (Finset.Icc 1 (2 * m + 1)) = m := by
  induction m with
  | zero =>
    have h1 : (twoColOutput powTwoHeadSeq 1).2 ≠ 0 := by
      have hst : printerStateAt powTwoHeadSeq 1 = .stateB := by
        simpa using printerStateAt_powTwoHeadSeq_of_Ico (k := 0) (t := 1) (by omega) (by omega)
      rw [twoColOutput_def, hst, twoColRule_stateB]
      simp
    simp [countEq, h1]
  | succ m ih =>
    have hsplit := countEq_Icc_split (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0
      (a := 2 * m + 1) (b := 2 * (m + 1) + 1) (by omega)
    have hrew : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [hsplit, hrew, countEq_twoCol_snd_pair (m + 1) (by omega), ih]

/-- Under `powTwoHeadSeq`, the right column outputs `0` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_twoColOutput_snd_zero :
    HasLimitingFreq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (1 / 2) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_real
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [relFreq_eq_countEq_div]
    have hbound : n ≤
        2 * countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (Finset.Icc 1 n) + 2 := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rcases m with _ | m
        · omega
        · have hsub : Finset.Icc 1 (2 * m + 1) ⊆ Finset.Icc 1 n := by
            intro x hx
            simp only [Finset.mem_Icc] at hx ⊢
            omega
          have hle := countEq_mono (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 hsub
          rw [countEq_twoCol_snd_two_mul_add_one m] at hle
          omega
      · rw [hm, countEq_twoCol_snd_two_mul_add_one m]
        omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hcast : (n : ℝ) ≤
        2 * (countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (Finset.Icc 1 n) : ℝ) + 2 := by
      exact_mod_cast hbound
    have hrew : (1 / 2 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [relFreq_eq_countEq_div]
    have hbound :
        2 * countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (Finset.Icc 1 n) ≤ n := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 * m + 1) := by
          intro x hx
          simp only [Finset.mem_Icc] at hx ⊢
          omega
        have hle := countEq_mono (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 hsub
        rw [countEq_twoCol_snd_two_mul_add_one m] at hle
        omega
      · rw [hm, countEq_twoCol_snd_two_mul_add_one m]
        omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hcast :
        2 * (countEq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 0 (Finset.Icc 1 n) : ℝ) ≤ n := by
      exact_mod_cast hbound
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Under `powTwoHeadSeq`, the right column outputs `1` with limiting frequency `1 / 2`. -/
theorem hasLimitingFreq_twoColOutput_snd_one :
    HasLimitingFreq (fun t ↦ (twoColOutput powTwoHeadSeq t).2) 1 (1 / 2) := by
  have h := hasLimitingFreq_complement_of_sum
    (fun n hn ↦ relFreq_finTwo_add (fun t ↦ (twoColOutput powTwoHeadSeq t).2) hn)
    hasLimitingFreq_twoColOutput_snd_zero
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

private lemma fin2_prod_cases (uv : Fin 2 × Fin 2) :
    uv = (0, 0) ∨ uv = (0, 1) ∨ uv = (1, 0) ∨ uv = (1, 1) := by
  rcases uv with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;> simp

private lemma countEq_twoCol_dyadicBlock_pos (k : ℕ) (hk : 1 ≤ k) (uv : Fin 2 × Fin 2) :
    countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) =
      if Even k then (if uv.1 = uv.2 then 2 ^ (k - 1) else 0)
      else (if uv.1 ≠ uv.2 then 2 ^ (k - 1) else 0) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [hk_eq, pow_succ']
  have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h1_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hrew : 2 ^ k = (2 ^ k - 1) + 1 := by omega
  have hle : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by omega
  by_cases hev : Even k
  · simp only [hev, ↓reduceIte]
    rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
    · have hfilt : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun i ↦ twoColOutput powTwoHeadSeq i = (0, 0)) =
          (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter Even := by
        refine Finset.filter_congr fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht2 : t < 2 ^ (k + 1) := by omega
        rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
        simp only [hev, ↓reduceIte, twoColRule_stateB]
        split_ifs with hte <;> simp [hte]
      simp only [↓reduceIte]
      rw [countEq, hfilt, hrew, card_Icc_filter_even hle]
      omega
    · simp only [zero_ne_one, ↓reduceIte]
      refine countEq_eq_zero _ _ fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp only [hev, ↓reduceIte, twoColRule_stateB]
      split_ifs <;> simp
    · simp only [one_ne_zero, ↓reduceIte]
      refine countEq_eq_zero _ _ fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp only [hev, ↓reduceIte, twoColRule_stateB]
      split_ifs <;> simp
    · have hfilt : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun i ↦ twoColOutput powTwoHeadSeq i = (1, 1)) =
          (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter fun i ↦ ¬ Even i := by
        refine Finset.filter_congr fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht2 : t < 2 ^ (k + 1) := by omega
        rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
        simp only [hev, ↓reduceIte, twoColRule_stateB]
        split_ifs with hte <;> simp [hte]
      simp only [↓reduceIte]
      rw [countEq, hfilt, hrew, card_Icc_filter_not_even hle]
      omega
  · simp only [hev, ↓reduceIte]
    rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine countEq_eq_zero _ _ fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp only [hev, ↓reduceIte, twoColRule_stateA]
      split_ifs <;> simp
    · have hfilt : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun i ↦ twoColOutput powTwoHeadSeq i = (0, 1)) =
          (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter Even := by
        refine Finset.filter_congr fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht2 : t < 2 ^ (k + 1) := by omega
        rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
        simp only [hev, ↓reduceIte, twoColRule_stateA]
        split_ifs with hte <;> simp [hte]
      simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte]
      rw [countEq, hfilt, hrew, card_Icc_filter_even hle]
      omega
    · have hfilt : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun i ↦ twoColOutput powTwoHeadSeq i = (1, 0)) =
          (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter fun i ↦ ¬ Even i := by
        refine Finset.filter_congr fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht2 : t < 2 ^ (k + 1) := by omega
        rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
        simp only [hev, ↓reduceIte, twoColRule_stateA]
        split_ifs with hte <;> simp [hte]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      rw [countEq, hfilt, hrew, card_Icc_filter_not_even hle]
      omega
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine countEq_eq_zero _ _ fun t ht ↦ ?_
      simp only [Finset.mem_Icc] at ht
      have ht2 : t < 2 ^ (k + 1) := by omega
      rw [twoColOutput_def, printerStateAt_powTwoHeadSeq_of_Ico ht.1 ht2]
      simp only [hev, ↓reduceIte, twoColRule_stateA]
      split_ifs <;> simp

private def expectedTwoColOddScaled (uv : Fin 2 × Fin 2) (m : ℕ) : ℕ :=
  if uv = (0, 0) then 2 ^ (2 * m + 1) - 2
  else if uv = (1, 1) then 2 ^ (2 * m + 1) + 1
  else 2 ^ (2 * m) - 1

private def expectedTwoColEvenScaled (uv : Fin 2 × Fin 2) (m : ℕ) : ℕ :=
  if uv = (0, 0) then 2 ^ (2 * m + 1) - 2
  else if uv = (1, 1) then 2 ^ (2 * m + 1) + 1
  else 2 ^ (2 * m + 2) - 1

private lemma three_mul_countEq_twoCol_odd_even (uv : Fin 2 × Fin 2) (m : ℕ) :
    3 * countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) =
      expectedTwoColOddScaled uv m ∧
    3 * countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) =
      expectedTwoColEvenScaled uv m := by
  induction m with
  | zero =>
    have h1_val : twoColOutput powTwoHeadSeq 1 = (1, 1) := by
      have hst : printerStateAt powTwoHeadSeq 1 = .stateB := by
        simpa using printerStateAt_powTwoHeadSeq_of_Ico (k := 0) (t := 1) (by omega) (by omega)
      rw [twoColOutput_def, hst, twoColRule_stateB]
      simp
    have h1_cnt : countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc 1 1) =
        if uv = (1, 1) then 1 else 0 := by
      have h1_set : Finset.Icc 1 1 = {1} := by ext x; simp
      have hemp : ∀ w : Fin 2 × Fin 2, w ≠ (1, 1) →
          ({1} : Finset ℕ).filter (fun i ↦ twoColOutput powTwoHeadSeq i = w) = ∅ := by
        intro w hw
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl hxw
        exact hw (hxw.symm.trans h1_val)
      rw [countEq, h1_set]
      rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
      · rw [hemp (0, 0) (by decide)]; simp
      · rw [hemp (0, 1) (by decide)]; simp
      · rw [hemp (1, 0) (by decide)]; simp
      · have hfull : ({1} : Finset ℕ).filter
            (fun i ↦ twoColOutput powTwoHeadSeq i = (1, 1)) = {1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact h1_val
        rw [hfull]; simp
    have hsplit := countEq_Icc_split (twoColOutput powTwoHeadSeq) uv (a := 1) (b := 3) (by omega)
    have h2_eq : Finset.Icc (1 + 1) 3 = Finset.Icc (2 ^ 1) (2 ^ (1 + 1) - 1) := by norm_num
    have hb1 := countEq_twoCol_dyadicBlock_pos 1 (by omega) uv
    simp only [Nat.not_even_one, ↓reduceIte, Nat.sub_self, pow_zero] at hb1
    have h1_idx : 2 ^ (2 * 0 + 1) - 1 = 1 := by norm_num
    have h3_idx : 2 ^ (2 * 0 + 2) - 1 = 3 := by norm_num
    rw [h1_idx, h3_idx, hsplit, h2_eq, h1_cnt, hb1]
    rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl <;>
      simp [expectedTwoColOddScaled, expectedTwoColEvenScaled]
  | succ m ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have hpow_2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    have hpow_2m1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := pow_succ' 2 (2 * m)
    have hpow_2m2 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * m + 2 = (2 * m) + 2 by omega, pow_add]; norm_num; ring
    have hpow_2m3 : 2 ^ (2 * m + 3) = 8 * 2 ^ (2 * m) := by
      rw [show 2 * m + 3 = (2 * m) + 3 by omega, pow_add]; norm_num; ring
    have hpow_2m4 : 2 ^ (2 * m + 4) = 16 * 2 ^ (2 * m) := by
      rw [show 2 * m + 4 = (2 * m) + 4 by omega, pow_add]; norm_num; ring
    have hsplit1 := countEq_Icc_split (twoColOutput powTwoHeadSeq) uv
      (a := 2 ^ (2 * m + 2) - 1) (b := 2 ^ (2 * m + 3) - 1) (by omega)
    have hrew1 : (2 ^ (2 * m + 2) - 1) + 1 = 2 ^ (2 * m + 2) := by omega
    have hb1 := countEq_twoCol_dyadicBlock_pos (2 * m + 2) (by omega) uv
    have hev1 : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    simp only [hev1, ↓reduceIte, show (2 * m + 2) - 1 = 2 * m + 1 by omega] at hb1
    have hidx1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hidx2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have hidx0 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hodd_step : 3 * countEq (twoColOutput powTwoHeadSeq) uv
        (Finset.Icc 1 (2 ^ (2 * m + 3) - 1)) = expectedTwoColOddScaled uv (m + 1) := by
      rw [hsplit1, hrew1, hb1]
      rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
      all_goals
        simp [expectedTwoColEvenScaled, expectedTwoColOddScaled, hidx1] at ih_even ⊢
        omega
    refine ⟨by rw [hidx1]; exact hodd_step, ?_⟩
    have hsplit2 := countEq_Icc_split (twoColOutput powTwoHeadSeq) uv
      (a := 2 ^ (2 * m + 3) - 1) (b := 2 ^ (2 * m + 4) - 1) (by omega)
    have hrew2 : (2 ^ (2 * m + 3) - 1) + 1 = 2 ^ (2 * m + 3) := by omega
    have hb2 := countEq_twoCol_dyadicBlock_pos (2 * m + 3) (by omega) uv
    have hodd2 : ¬ Even (2 * m + 3) := Nat.not_even_iff_odd.2 ⟨m + 1, by omega⟩
    simp only [hodd2, ↓reduceIte, show (2 * m + 3) - 1 = 2 * m + 2 by omega] at hb2
    have hidx1' : 2 * m + 2 + 1 = 2 * m + 3 := rfl
    have hidx2' : 2 * m + 2 + 2 = 2 * m + 4 := rfl
    rw [hidx2, hsplit2, hrew2, hb2]
    rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
    · simp only [expectedTwoColOddScaled, expectedTwoColEvenScaled, Fin.isValue, ne_eq,
        not_true_eq_false, ↓reduceIte, hidx0, hidx1'] at hodd_step ⊢
      omega
    · simp only [expectedTwoColOddScaled, expectedTwoColEvenScaled, Fin.isValue, ne_eq,
        zero_ne_one, not_false_eq_true, ↓reduceIte, Prod.mk.injEq, one_ne_zero,
        and_false, and_true, hidx0, hidx2'] at hodd_step ⊢
      omega
    · simp only [expectedTwoColOddScaled, expectedTwoColEvenScaled, Fin.isValue, ne_eq,
        one_ne_zero, not_false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true,
        zero_ne_one, and_false, hidx0, hidx2'] at hodd_step ⊢
      omega
    · simp only [expectedTwoColOddScaled, expectedTwoColEvenScaled, Fin.isValue, ne_eq,
        not_true_eq_false, ↓reduceIte, Prod.mk.injEq, one_ne_zero, and_self,
        hidx0, hidx1'] at hodd_step ⊢
      omega

private lemma three_mul_countEq_twoCol_odd_real (uv : Fin 2 × Fin 2) (m : ℕ) :
    3 * (countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℝ) =
      (if uv.1 = uv.2 then 2 else 1) * (4 : ℝ) ^ m +
        (if uv = (0, 0) then -2 else if uv = (1, 1) then 1 else -1) := by
  have h := (three_mul_countEq_twoCol_odd_even uv m).1
  have h2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have h2m1_real : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ', two_pow_two_mul_real]
  rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
  · simp only [expectedTwoColOddScaled, Fin.isValue, ↓reduceIte] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (0, 0)
        (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 1) - 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (2 * m + 1))] at hn
    push_cast at hn
    rw [h2m1_real] at hn
    linarith
  · simp only [expectedTwoColOddScaled, Fin.isValue, zero_ne_one, ↓reduceIte, one_mul,
      Prod.mk.injEq, one_ne_zero, and_false, and_true] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (0, 1)
        (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub h2m] at hn
    push_cast at hn
    rw [two_pow_two_mul_real] at hn
    linarith
  · simp only [expectedTwoColOddScaled, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul,
      Prod.mk.injEq, and_true, zero_ne_one, and_false] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (1, 0)
        (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub h2m] at hn
    push_cast at hn
    rw [two_pow_two_mul_real] at hn
    linarith
  · simp only [expectedTwoColOddScaled, Fin.isValue, ↓reduceIte, Prod.mk.injEq,
      one_ne_zero, and_self] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (1, 1)
        (Finset.Icc 1 (2 ^ (2 * m + 1) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hn
    rw [h2m1_real] at hn
    linarith

private lemma three_mul_countEq_twoCol_even_real (uv : Fin 2 × Fin 2) (m : ℕ) :
    3 * (countEq (twoColOutput powTwoHeadSeq) uv (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℝ) =
      (if uv.1 = uv.2 then 2 else 4) * (4 : ℝ) ^ m +
        (if uv = (0, 0) then -2 else if uv = (1, 1) then 1 else -1) := by
  have h := (three_mul_countEq_twoCol_odd_even uv m).2
  have h2m : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have h2m1_real : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ', two_pow_two_mul_real]
  have h2m2_real : (2 : ℝ) ^ (2 * m + 2) = 4 * (4 : ℝ) ^ m := by
    rw [show 2 * m + 2 = (2 * m) + 2 by omega, pow_add, two_pow_two_mul_real]; norm_num; ring
  rcases fin2_prod_cases uv with rfl | rfl | rfl | rfl
  · simp only [expectedTwoColEvenScaled, Fin.isValue, ↓reduceIte] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (0, 0)
        (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 1) - 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (2 * m + 1))] at hn
    push_cast at hn
    rw [h2m1_real] at hn
    linarith
  · simp only [expectedTwoColEvenScaled, Fin.isValue, zero_ne_one, ↓reduceIte,
      Prod.mk.injEq, one_ne_zero, and_false, and_true] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (0, 1)
        (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (Nat.one_le_two_pow)] at hn
    push_cast at hn
    rw [h2m2_real] at hn
    linarith
  · simp only [expectedTwoColEvenScaled, Fin.isValue, one_ne_zero, ↓reduceIte,
      Prod.mk.injEq, and_true, zero_ne_one, and_false] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (1, 0)
        (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (Nat.one_le_two_pow)] at hn
    push_cast at hn
    rw [h2m2_real] at hn
    linarith
  · simp only [expectedTwoColEvenScaled, Fin.isValue, ↓reduceIte, Prod.mk.injEq,
      one_ne_zero, and_self] at h ⊢
    have hn : ((3 * countEq (twoColOutput powTwoHeadSeq) (1, 1)
        (Finset.Icc 1 (2 ^ (2 * m + 2) - 1)) : ℕ) : ℝ) = ((2 ^ (2 * m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hn
    rw [h2m1_real] at hn
    linarith

/-- Subsequential limit of joint relative frequencies in the two-column printer under
`powTwoHeadSeq` along `2 ^ (2 * m + 1) - 1`: `1 / 3` on diagonal pairs `(0, 0), (1, 1)` and
`1 / 6` on off-diagonal pairs `(0, 1), (1, 0)`. -/
theorem tendsto_relFreq_twoColOutput_powTwoHeadSeq_odd (uv : Fin 2 × Fin 2) :
    Filter.Tendsto (fun m ↦ relFreq (twoColOutput powTwoHeadSeq) uv (2 ^ (2 * m + 1) - 1))
      Filter.atTop (nhds (if uv.1 = uv.2 then 1 / 3 else 1 / 6)) :=
  tendsto_relFreq_of_three_mul_count (twoColOutput powTwoHeadSeq) uv
    (fun m ↦ 2 ^ (2 * m + 1) - 1)
    (if uv.1 = uv.2 then 1 / 3 else 1 / 6) 2 1
    (if uv.1 = uv.2 then 2 else 1)
    (if uv = (0, 0) then -2 else if uv = (1, 1) then 1 else -1)
    (by norm_num) (by norm_num)
    (by split_ifs <;> norm_num)
    two_pow_two_mul_add_one_sub_one_real
    (three_mul_countEq_twoCol_odd_real uv)

/-- Subsequential limit of joint relative frequencies in the two-column printer under
`powTwoHeadSeq` along `2 ^ (2 * m + 2) - 1`: `1 / 6` on diagonal pairs `(0, 0), (1, 1)` and
`1 / 3` on off-diagonal pairs `(0, 1), (1, 0)`. -/
theorem tendsto_relFreq_twoColOutput_powTwoHeadSeq_even (uv : Fin 2 × Fin 2) :
    Filter.Tendsto (fun m ↦ relFreq (twoColOutput powTwoHeadSeq) uv (2 ^ (2 * m + 2) - 1))
      Filter.atTop (nhds (if uv.1 = uv.2 then 1 / 6 else 1 / 3)) :=
  tendsto_relFreq_of_three_mul_count (twoColOutput powTwoHeadSeq) uv
    (fun m ↦ 2 ^ (2 * m + 2) - 1)
    (if uv.1 = uv.2 then 1 / 6 else 1 / 3) 4 1
    (if uv.1 = uv.2 then 2 else 4)
    (if uv = (0, 0) then -2 else if uv = (1, 1) then 1 else -1)
    (by norm_num) (by norm_num)
    (by split_ifs <;> norm_num)
    two_pow_two_mul_add_two_sub_one_real
    (three_mul_countEq_twoCol_even_real uv)

/-- Non-existence of limiting relative frequency for any joint outcome `(u, v) : Fin 2 × Fin 2`
in the two-column printer under `powTwoHeadSeq`. -/
theorem not_exists_hasLimitingFreq_twoColOutput (uv : Fin 2 × Fin 2) :
    ¬ ∃ p, HasLimitingFreq (twoColOutput powTwoHeadSeq) uv p := by
  rintro ⟨p, hp⟩
  have hsub_odd : Filter.Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + 1) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : m < 2 ^ (2 * m + 1) := lt_of_le_of_lt (by omega : m ≤ 2 * m + 1)
      (Nat.lt_two_pow_self)
    omega
  have hsub_even : Filter.Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + 2) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : m < 2 ^ (2 * m + 2) := lt_of_le_of_lt (by omega : m ≤ 2 * m + 2)
      (Nat.lt_two_pow_self)
    omega
  have hp_odd : p = if uv.1 = uv.2 then 1 / 3 else 1 / 6 :=
    tendsto_nhds_unique (hp.comp hsub_odd) (tendsto_relFreq_twoColOutput_powTwoHeadSeq_odd uv)
  have hp_even : p = if uv.1 = uv.2 then 1 / 6 else 1 / 3 :=
    tendsto_nhds_unique (hp.comp hsub_even) (tendsto_relFreq_twoColOutput_powTwoHeadSeq_even uv)
  split_ifs at hp_odd hp_even <;> linarith

end Papers.arxiv_2602_12334

end
