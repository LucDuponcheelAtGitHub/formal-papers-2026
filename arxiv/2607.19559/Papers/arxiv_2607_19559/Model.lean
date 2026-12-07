module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, Bella Bose,
   "Combinatorial Capacity Bounds for the $q$-ary Deletion Channel", arXiv:2607.19559 (v2),
   https://arxiv.org/abs/2607.19559v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.PatternCount
public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity

import Mathlib.Tactic.FinCases

/-!
# Channel Model and Pattern-Count Scalar (`arXiv:2607.19559v2`)

This module formalizes Section 2 of Hassan Tavakoli, Thinh Nguyen, and
Bella Bose, *"Combinatorial Capacity Bounds for the $q$-ary Deletion Channel"*
(`arXiv:2607.19559v2`), under standard Lean axioms on top of
`PaperLib.InformationTheory.DeletionChannel.PatternCount` and
`PaperLib.InformationTheory.DeletionChannel.Capacity`:

1. **Channel weights and word constructors**: defines the deletion pattern weight
   $\sigma_{k,n} = d^{n-k}(1-d)^k$ (`sigmaWeight`) and binomial length-marginal weight
   $w_k = \binom{n}{k} d^{n-k}(1-d)^k$ (`binWeight`) together with nonnegativity, strict
   positivity on $(0, 1)$, identification with `InformationTheory.binomialPMF`, normalization
   ($\sum_k w_k = 1$), first moment ($\sum_k k w_k = n(1-d)$), and deleted-count moment
   ($\sum_k (n-k) w_k = nd$), as well as the fixed-length word embedding `boundedWordOfFn` and
   length projection `lengthOfBoundedWord`.
2. **Pattern-count factorization and extreme cases**: proves the transition-probability
   factorization $W_{n,d}(y \mid x) = N_n(x, y) \sigma_{|y|, n}$ and
   $W_{n,d}(y \mid x) = N_n(x, y) d^{n - |y|}(1 - d)^{|y|}$ both for bounded-length outputs
   (`patternCount_factorization`) and fixed-length tuples (`patternCount_factorization_ofFn`),
   together with the no-deletion ($k = n$) and full-deletion ($k = 0$) extreme cases
   (`patternCount_length_eq`, `patternCount_self`, `patternCount_length_eq_ne`,
   `patternCount_nil`).
3. **Binary $n = 2$ example and $q$-ary Pascal recursion**: verifies the complete $n = 2, q = 2$
   pattern-count array (`example_n2q2_00_0`, `example_n2q2_01_0`, `example_n2q2_table`), proves the
   uniform $q$-ary recursion
   $N_n(sx', ty') = N_{n-1}(x', ty') + \mathbf{1}_{\{s = t\}} N_{n-1}(x', y')$
   (`patternCount_recursion`, `patternCount_recursion_succ`, `patternCount_recursion_list`), and
   records a non-degenerate $q = 3, n = 4, d = 1/5$ consistency witness.

## Main declarations

* `Papers.arxiv_2607_19559.sigmaWeight`, `Papers.arxiv_2607_19559.sigmaWeight_def`,
  `Papers.arxiv_2607_19559.sigmaWeight_nonneg`, `Papers.arxiv_2607_19559.sigmaWeight_pos`:
  fixed-pattern deletion probability weight $\sigma_{k,n}$.
* `Papers.arxiv_2607_19559.binWeight`, `Papers.arxiv_2607_19559.binWeight_def`,
  `Papers.arxiv_2607_19559.binWeight_eq_choose_mul_sigmaWeight`,
  `Papers.arxiv_2607_19559.binWeight_nonneg`, `Papers.arxiv_2607_19559.binWeight_pos`,
  `Papers.arxiv_2607_19559.binWeight_eq_toReal_binomialPMF`,
  `Papers.arxiv_2607_19559.sum_binWeight_eq_one`,
  `Papers.arxiv_2607_19559.sum_mul_binWeight_eq`,
  `Papers.arxiv_2607_19559.sum_sub_mul_binWeight_eq`:
  binomial length weight $w_k$ and its normalization and first-moment identities.
* `Papers.arxiv_2607_19559.boundedWordOfFn`,
  `Papers.arxiv_2607_19559.boundedWordOfFn_def`,
  `Papers.arxiv_2607_19559.val_boundedWordOfFn`,
  `Papers.arxiv_2607_19559.length_val_boundedWordOfFn`,
  `Papers.arxiv_2607_19559.lengthOfBoundedWord`,
  `Papers.arxiv_2607_19559.lengthOfBoundedWord_def`,
  `Papers.arxiv_2607_19559.val_lengthOfBoundedWord`,
  `Papers.arxiv_2607_19559.lengthOfBoundedWord_boundedWordOfFn`:
  fixed-length embedding into `BoundedWord` and length projection to `Fin (n + 1)`.
* `Papers.arxiv_2607_19559.patternCount_factorization`,
  `Papers.arxiv_2607_19559.patternCount_factorization_pow`,
  `Papers.arxiv_2607_19559.patternCount_factorization_ofFn`,
  `Papers.arxiv_2607_19559.patternCount_factorization_ofFn_pow`:
  pattern-count transition-probability factorization.
* `Papers.arxiv_2607_19559.patternCount_length_eq`,
  `Papers.arxiv_2607_19559.patternCount_self`,
  `Papers.arxiv_2607_19559.patternCount_length_eq_ne`,
  `Papers.arxiv_2607_19559.patternCount_ofFn_ne`,
  `Papers.arxiv_2607_19559.patternCount_nil`:
  no-deletion and full-deletion extreme cases.
* `Papers.arxiv_2607_19559.example_n2q2_00_0`,
  `Papers.arxiv_2607_19559.example_n2q2_01_0`,
  `Papers.arxiv_2607_19559.example_n2q2_table`:
  complete scalar values for $n = 2$, $q = 2$, $k = 1$.
* `Papers.arxiv_2607_19559.patternCount_recursion`,
  `Papers.arxiv_2607_19559.patternCount_recursion_succ`,
  `Papers.arxiv_2607_19559.patternCount_recursion_list`:
  $q$-ary Pascal recursion for `deletionPatternCount`.
* `Papers.arxiv_2607_19559.witness_q3_n4_model`:
  non-degenerate concrete evaluation at $q = 3$, $n = 4$, $d = 1 / 5$.

## Source correspondence

Corresponds to Section 2 of `CameraReadyDC.tex`
(`arXiv:2607.19559v2`):

* Notation and Section 2.1: `sigmaWeight`, `binWeight`, `boundedWordOfFn`,
  `lengthOfBoundedWord`, and the channel
  `InformationTheory.wordDeletionChannel (Fin q) n d hd0 hd1`.
* `\label{lem:factorization}`: `patternCount_factorization`, `patternCount_factorization_pow`,
  `patternCount_factorization_ofFn`, `patternCount_factorization_ofFn_pow`.
* Extreme cases (no-deletion $k = n$ and full-deletion $k = 0$): `patternCount_length_eq`,
  `patternCount_self`, `patternCount_length_eq_ne`, `patternCount_ofFn_ne`, `patternCount_nil`.
* `\label{ex:n2q2}`: `example_n2q2_00_0`, `example_n2q2_01_0`, `example_n2q2_table`.
* `\label{thm:recursion}` (Section 2.3): `patternCount_recursion`,
  `patternCount_recursion_succ`, `patternCount_recursion_list`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2607_19559

/-! ### 1. Channel weights and bounded-word constructors -/

section WeightsAndWords

/-- Fixed-pattern deletion weight $\sigma_{k, n} = d^{n - k}(1 - d)^k$, equal to the probability
that a specific subset of `n - k` positions is deleted and the remaining `k` survive. -/
def sigmaWeight (n k : ℕ) (d : ℝ) : ℝ :=
  d ^ (n - k) * (1 - d) ^ k

/-- Definitional unfolding of `sigmaWeight`. -/
theorem sigmaWeight_def (n k : ℕ) (d : ℝ) :
    sigmaWeight n k d = d ^ (n - k) * (1 - d) ^ k :=
  rfl

/-- `sigmaWeight n k d` is nonnegative whenever `0 ≤ d` and `d ≤ 1`. -/
theorem sigmaWeight_nonneg {n k : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ sigmaWeight n k d :=
  mul_nonneg (pow_nonneg hd0 _) (pow_nonneg (sub_nonneg.mpr hd1) _)

/-- `sigmaWeight n k d` is strictly positive whenever `0 < d` and `d < 1`. -/
theorem sigmaWeight_pos {n k : ℕ} {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    0 < sigmaWeight n k d :=
  mul_pos (pow_pos hd0 _) (pow_pos (sub_pos.mpr hd1) _)

/-- Binomial output-length weight $w_k = \binom{n}{k} d^{n - k}(1 - d)^k$, giving the probability
that exactly `k` of the `n` transmitted symbols survive deletion. -/
def binWeight (n k : ℕ) (d : ℝ) : ℝ :=
  (n.choose k : ℝ) * d ^ (n - k) * (1 - d) ^ k

/-- Definitional unfolding of `binWeight`. -/
theorem binWeight_def (n k : ℕ) (d : ℝ) :
    binWeight n k d = (n.choose k : ℝ) * d ^ (n - k) * (1 - d) ^ k :=
  rfl

/-- Factorization of `binWeight n k d` as `n.choose k * sigmaWeight n k d`. -/
theorem binWeight_eq_choose_mul_sigmaWeight (n k : ℕ) (d : ℝ) :
    binWeight n k d = (n.choose k : ℝ) * sigmaWeight n k d := by
  rw [binWeight_def, sigmaWeight_def, mul_assoc]

/-- `binWeight n k d` is nonnegative whenever `0 ≤ d` and `d ≤ 1`. -/
theorem binWeight_nonneg {n k : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ binWeight n k d := by
  rw [binWeight_eq_choose_mul_sigmaWeight]
  exact mul_nonneg (Nat.cast_nonneg _) (sigmaWeight_nonneg hd0 hd1)

/-- `binWeight n k d` is strictly positive whenever `k ≤ n`, `0 < d`, and `d < 1`. -/
theorem binWeight_pos {n k : ℕ} (hk : k ≤ n) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    0 < binWeight n k d := by
  rw [binWeight_eq_choose_mul_sigmaWeight]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (sigmaWeight_pos hd0 hd1)

/-- `binWeight n k.1 d` equals the real-valued probability mass of `k : Fin (n + 1)` under
`InformationTheory.binomialPMF n (1 - d)`. -/
theorem binWeight_eq_toReal_binomialPMF (n : ℕ) (k : Fin (n + 1)) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    binWeight n k.1 d =
      (binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0) k).toReal := by
  rw [binWeight_def, toReal_binomialPMF_apply, sub_sub_cancel]
  ring

/-- The binomial weights `binWeight n k d` over `k ∈ Finset.range (n + 1)` sum to `1`. -/
theorem sum_binWeight_eq_one (n : ℕ) (d : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binWeight n k d = 1 := by
  have h := (add_pow (1 - d) d n).symm
  rw [sub_add_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  rw [binWeight_def]
  ring

/-- First moment of surviving length under `binWeight n k d`:
`∑ k ∈ Finset.range (n + 1), (k : ℝ) * binWeight n k d = (n : ℝ) * (1 - d)`. -/
theorem sum_mul_binWeight_eq (n : ℕ) (d : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * binWeight n k d = (n : ℝ) * (1 - d) := by
  cases n with
  | zero => simp [binWeight_def]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * binWeight (m + 1) (j + 1) d =
          ((m + 1 : ℕ) : ℝ) * (1 - d) * binWeight m j d := fun j _ ↦ by
      have hchoose : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m j).symm
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [binWeight_def, binWeight_def, hsub, pow_succ (1 - d)]
      calc ((j + 1 : ℕ) : ℝ) *
              (((m + 1).choose (j + 1) : ℝ) * d ^ (m - j) * ((1 - d) ^ j * (1 - d)))
          = (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) *
              (d ^ (m - j) * (1 - d) ^ j * (1 - d)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) *
              (d ^ (m - j) * (1 - d) ^ j * (1 - d)) := by rw [hchoose]
        _ = ((m + 1 : ℕ) : ℝ) * (1 - d) *
              ((m.choose j : ℝ) * d ^ (m - j) * (1 - d) ^ j) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binWeight_eq_one, mul_one]

/-- First moment of deleted count `n - k` under `binWeight n k d`:
`∑ k ∈ Finset.range (n + 1), ((n : ℝ) - k) * binWeight n k d = (n : ℝ) * d`. -/
theorem sum_sub_mul_binWeight_eq (n : ℕ) (d : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - k) * binWeight n k d = (n : ℝ) * d := by
  have hterm : ∀ k : ℕ, ((n : ℝ) - k) * binWeight n k d =
      (n : ℝ) * binWeight n k d - (k : ℝ) * binWeight n k d := fun k ↦ sub_mul _ _ _
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binWeight_eq_one,
    sum_mul_binWeight_eq]
  ring

/-- Embed a fixed-length tuple `y : Fin k → α` (`k ≤ n`) into `BoundedWord α n`. -/
def boundedWordOfFn {α : Type*} {n k : ℕ} (hk : k ≤ n) (y : Fin k → α) : BoundedWord α n :=
  ⟨List.ofFn y, (List.length_ofFn).trans_le hk⟩

/-- Definitional unfolding of `boundedWordOfFn`. -/
theorem boundedWordOfFn_def {α : Type*} {n k : ℕ} (hk : k ≤ n) (y : Fin k → α) :
    boundedWordOfFn hk y = ⟨List.ofFn y, (List.length_ofFn).trans_le hk⟩ :=
  rfl

/-- Underlying symbol list of `boundedWordOfFn hk y`. -/
@[simp, grind =]
theorem val_boundedWordOfFn {α : Type*} {n k : ℕ} (hk : k ≤ n) (y : Fin k → α) :
    (boundedWordOfFn hk y).val = List.ofFn y :=
  rfl

/-- Length of `(boundedWordOfFn hk y).val` equals `k`. -/
@[grind =]
theorem length_val_boundedWordOfFn {α : Type*} {n k : ℕ} (hk : k ≤ n) (y : Fin k → α) :
    (boundedWordOfFn hk y).val.length = k := by
  simp

/-- Project a bounded word `y : BoundedWord α n` to its length in `Fin (n + 1)`. -/
def lengthOfBoundedWord {α : Type*} (n : ℕ) (y : BoundedWord α n) : Fin (n + 1) :=
  ⟨y.val.length, Nat.lt_succ_of_le y.length_le⟩

/-- Definitional unfolding of `lengthOfBoundedWord`. -/
theorem lengthOfBoundedWord_def {α : Type*} (n : ℕ) (y : BoundedWord α n) :
    lengthOfBoundedWord n y = ⟨y.val.length, Nat.lt_succ_of_le y.length_le⟩ :=
  rfl

/-- Natural-number value of `lengthOfBoundedWord n y` equals `y.val.length`. -/
@[simp, grind =]
theorem val_lengthOfBoundedWord {α : Type*} (n : ℕ) (y : BoundedWord α n) :
    (lengthOfBoundedWord n y).1 = y.val.length :=
  rfl

/-- Length projection of `boundedWordOfFn hk y` is `⟨k, Nat.lt_succ_of_le hk⟩`. -/
@[simp, grind =]
theorem lengthOfBoundedWord_boundedWordOfFn {α : Type*} {n k : ℕ} (hk : k ≤ n)
    (y : Fin k → α) :
    lengthOfBoundedWord n (boundedWordOfFn hk y) = ⟨k, Nat.lt_succ_of_le hk⟩ := by
  ext
  simp

end WeightsAndWords

/-! ### 2. Pattern-count factorization and extreme cases -/

section FactorizationAndExtremes

/-- Pattern-count factorization for the $q$-ary deletion channel: for `d ∈ [0, 1]` (in
particular `d ∈ [0, 1)`), `(wordDeletionChannel (Fin q) n d hd0 hd1 x y).toReal` factors as
`deletionPatternCount x y.val * sigmaWeight n y.val.length d`. -/
theorem patternCount_factorization (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Fin q) (y : BoundedWord (Fin q) n) :
    (wordDeletionChannel (Fin q) n d hd0 hd1 x y).toReal =
      (deletionPatternCount x y.val : ℝ) * sigmaWeight n y.val.length d := by
  rw [toReal_wordDeletionChannel_apply, sigmaWeight_def, mul_assoc]

/-- Expanded power form of `patternCount_factorization`:
`(wordDeletionChannel (Fin q) n d hd0 hd1 x y).toReal =`
`deletionPatternCount x y.val * (d ^ (n - y.val.length) * (1 - d) ^ y.val.length)`. -/
theorem patternCount_factorization_pow (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Fin q) (y : BoundedWord (Fin q) n) :
    (wordDeletionChannel (Fin q) n d hd0 hd1 x y).toReal =
      (deletionPatternCount x y.val : ℝ) *
        (d ^ (n - y.val.length) * (1 - d) ^ y.val.length) := by
  rw [patternCount_factorization, sigmaWeight_def]

/-- Pattern-count factorization evaluated at a fixed-length output `y : Fin k → Fin q`
(`k ≤ n`) embedded via `boundedWordOfFn hk y`. -/
theorem patternCount_factorization_ofFn (q n k : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Fin q) (hk : k ≤ n) (y : Fin k → Fin q) :
    (wordDeletionChannel (Fin q) n d hd0 hd1 x (boundedWordOfFn hk y)).toReal =
      (deletionPatternCount x (List.ofFn y) : ℝ) * sigmaWeight n k d := by
  rw [patternCount_factorization, val_boundedWordOfFn, List.length_ofFn]

/-- Expanded power form of `patternCount_factorization_ofFn`. -/
theorem patternCount_factorization_ofFn_pow (q n k : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Fin q) (hk : k ≤ n) (y : Fin k → Fin q) :
    (wordDeletionChannel (Fin q) n d hd0 hd1 x (boundedWordOfFn hk y)).toReal =
      (deletionPatternCount x (List.ofFn y) : ℝ) * (d ^ (n - k) * (1 - d) ^ k) := by
  rw [patternCount_factorization_ofFn, sigmaWeight_def]

/-- No-deletion extreme case (`k = n`): when `y.length = n`, `deletionPatternCount x y` equals
`1` if `List.ofFn x = y` and `0` otherwise. -/
theorem patternCount_length_eq {q n : ℕ} (x : Fin n → Fin q) {y : List (Fin q)}
    (hy : y.length = n) :
    deletionPatternCount x y = if List.ofFn x = y then 1 else 0 :=
  deletionPatternCount_of_length_eq x hy

/-- No-deletion identity: `deletionPatternCount x (List.ofFn x) = 1` for every `x : Fin n → Fin q`.
-/
theorem patternCount_self {q n : ℕ} (x : Fin n → Fin q) :
    deletionPatternCount x (List.ofFn x) = 1 :=
  deletionPatternCount_self x

/-- No-deletion distinct-word vanishing: if `y.length = n` and `y ≠ List.ofFn x`, then
`deletionPatternCount x y = 0`. -/
theorem patternCount_length_eq_ne {q n : ℕ} (x : Fin n → Fin q) {y : List (Fin q)}
    (hy : y.length = n) (hxy : y ≠ List.ofFn x) :
    deletionPatternCount x y = 0 := by
  simp [patternCount_length_eq x hy, hxy.symm]

/-- Tuple form of `patternCount_length_eq_ne`: if `y ≠ x` in `Fin n → Fin q`, then
`deletionPatternCount x (List.ofFn y) = 0`. -/
theorem patternCount_ofFn_ne {q n : ℕ} {x y : Fin n → Fin q} (hxy : y ≠ x) :
    deletionPatternCount x (List.ofFn y) = 0 :=
  patternCount_length_eq_ne x List.length_ofFn (fun h ↦ hxy (List.ofFn_injective h))

/-- Full-deletion extreme case (`k = 0`): `deletionPatternCount x [] = 1` for every
`x : Fin n → Fin q`. -/
theorem patternCount_nil {q n : ℕ} (x : Fin n → Fin q) :
    deletionPatternCount x ([] : List (Fin q)) = 1 :=
  deletionPatternCount_nil x

end FactorizationAndExtremes

/-! ### 3. Binary $n = 2$ example and $q$-ary recursion -/

section ExampleAndRecursion

private theorem deletionPatternCount_fin_two_two_singleton (a b c : Fin 2) :
    deletionPatternCount (Fin.cons a (Fin.cons b Fin.elim0)) [c] =
      (if b = c then 1 else 0) + (if a = c then 1 else 0) := by
  rw [deletionPatternCount_cons_cons, deletionPatternCount_cons_cons,
    deletionPatternCount_eq_zero_of_lt Fin.elim0 (by simp), deletionPatternCount_nil,
    deletionPatternCount_nil, zero_add]

/-- For `x = 00` in `Fin 2 → Fin 2` and `y = [0]`, `deletionPatternCount x y = 2`. -/
theorem example_n2q2_00_0 :
    deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 0 Fin.elim0)) [0] = 2 := by
  simp [deletionPatternCount_fin_two_two_singleton]

/-- For `x = 01` in `Fin 2 → Fin 2` and `y = [0]`, `deletionPatternCount x y = 1`. -/
theorem example_n2q2_01_0 :
    deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 1 Fin.elim0)) [0] = 1 := by
  simp [deletionPatternCount_fin_two_two_singleton]

/-- Complete scalar table of `deletionPatternCount x [y]` for `n = 2`, `q = 2`, `|y| = 1`, with
`x ∈ {00, 01, 10, 11}` and `y ∈ {0, 1}`. -/
theorem example_n2q2_table :
    deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 0 Fin.elim0)) [0] = 2 ∧
      deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 0 Fin.elim0)) [1] = 0 ∧
      deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 1 Fin.elim0)) [0] = 1 ∧
      deletionPatternCount (Fin.cons (0 : Fin 2) (Fin.cons 1 Fin.elim0)) [1] = 1 ∧
      deletionPatternCount (Fin.cons (1 : Fin 2) (Fin.cons 0 Fin.elim0)) [0] = 1 ∧
      deletionPatternCount (Fin.cons (1 : Fin 2) (Fin.cons 0 Fin.elim0)) [1] = 1 ∧
      deletionPatternCount (Fin.cons (1 : Fin 2) (Fin.cons 1 Fin.elim0)) [0] = 0 ∧
      deletionPatternCount (Fin.cons (1 : Fin 2) (Fin.cons 1 Fin.elim0)) [1] = 2 := by
  simp [deletionPatternCount_fin_two_two_singleton]

/-- List-tail form of the $q$-ary Pascal recursion for `deletionPatternCount`: deleting or
retaining the leading symbol `s` of `Fin.cons s x'` gives
$N_{m+1}(sx', ty') = N_m(x', ty') + \mathbf{1}_{\{s = t\}} N_m(x', y')$. -/
theorem patternCount_recursion_list {q m : ℕ} (s t : Fin q) (x' : Fin m → Fin q)
    (y' : List (Fin q)) :
    deletionPatternCount (Fin.cons s x') (t :: y') =
      deletionPatternCount x' (t :: y') +
        if s = t then deletionPatternCount x' y' else 0 :=
  deletionPatternCount_cons_cons s t x' y'

/-- Successor-indexed form of the $q$-ary Pascal recursion for `deletionPatternCount` on
`x' : Fin m → Fin q` and `y' : Fin j → Fin q`. -/
theorem patternCount_recursion_succ {q m j : ℕ} (s t : Fin q) (x' : Fin m → Fin q)
    (y' : Fin j → Fin q) :
    deletionPatternCount (Fin.cons s x') (t :: List.ofFn y') =
      deletionPatternCount x' (t :: List.ofFn y') +
        if s = t then deletionPatternCount x' (List.ofFn y') else 0 :=
  deletionPatternCount_cons_cons s t x' (List.ofFn y')

/-- General `n`-indexed form of the $q$-ary Pascal recursion for `deletionPatternCount`:
for `n ≥ 1`, `s, t : Fin q`, `x' : Fin (n - 1) → Fin q`, and `y' : Fin (k - 1) → Fin q`,
prepending `s` to `x'` via `Fin.cast` satisfies
$N_n(sx', ty') = N_{n-1}(x', ty') + \mathbf{1}_{\{s = t\}} N_{n-1}(x', y')$. -/
theorem patternCount_recursion {q n k : ℕ} (hn : 1 ≤ n) (s t : Fin q)
    (x' : Fin (n - 1) → Fin q) (y' : Fin (k - 1) → Fin q) :
    deletionPatternCount
        ((Fin.cons s x' : Fin (n - 1 + 1) → Fin q) ∘ Fin.cast (Nat.sub_add_cancel hn).symm)
        (t :: List.ofFn y') =
      deletionPatternCount x' (t :: List.ofFn y') +
        if s = t then deletionPatternCount x' (List.ofFn y') else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact deletionPatternCount_cons_cons s t x' (List.ofFn y')

/-- Non-degenerate concrete evaluation at `q = 3`, `n = 4`, `k = 2`, `d = 1 / 5` on input
`0102` and output `02`, checking the pattern count (`2`), the channel transition probability
(`32 / 625`), and strict positivity of `binWeight 4 2 (1 / 5)`. -/
theorem witness_q3_n4_model :
    let x : Fin 4 → Fin 3 := Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 Fin.elim0)))
    let y : Fin 2 → Fin 3 := Fin.cons 0 (Fin.cons 2 Fin.elim0)
    deletionPatternCount x (List.ofFn y) = 2 ∧
      (wordDeletionChannel (Fin 3) 4 (1 / 5) (by norm_num) (by norm_num) x
        (boundedWordOfFn (by decide : 2 ≤ 4) y)).toReal = 32 / 625 ∧
      binWeight 4 2 (1 / 5) = 96 / 625 ∧
      0 < binWeight 4 2 (1 / 5) := by
  dsimp only
  have hcount :
      deletionPatternCount
          (Fin.cons (0 : Fin 3) (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 Fin.elim0))))
          (List.ofFn (Fin.cons (0 : Fin 3) (Fin.cons 2 Fin.elim0))) = 2 := by
    have hof : List.ofFn (Fin.cons (0 : Fin 3) (Fin.cons 2 Fin.elim0)) = [0, 2] := by
      simp [List.ofFn_succ]
    rw [hof]
    simp [patternCount_recursion_list]
  refine ⟨hcount, ?_, ?_, ?_⟩
  · rw [patternCount_factorization_ofFn_pow, hcount]
    norm_num
  · rw [binWeight_def]
    norm_num [Nat.choose]
  · exact binWeight_pos (by decide) (by norm_num) (by norm_num)

end ExampleAndRecursion

end Papers.arxiv_2607_19559

end
