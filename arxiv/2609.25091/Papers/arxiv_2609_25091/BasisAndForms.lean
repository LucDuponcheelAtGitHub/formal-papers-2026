module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dyachenko, "Algebraic Proof of
   Completeness of a Positional Numeral System in the Normalized Mersenne Basis",
   arXiv:2609.25091 (v1), https://arxiv.org/abs/2609.25091. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Mersenne Basis, Spectral Form, and Canonical Form

This module formalizes under standard Lean axioms the algebraic foundations of the positional
numeral system in the normalized Mersenne basis $M_k = (2^k - 1) / 3$ from Sections 1, 2, and 3
of E. Dyachenko, *Algebraic Proof of Completeness of a Positional Numeral System in the Normalized
Mersenne Basis* (`arXiv:2609.25091v1`).

## Main declarations

* `Papers.arxiv_2609_25091.mersenneNorm`: normalized Mersenne basis elements
  $M_k = (2^k - 1) / 3 \in \mathbb{Q}$, bridged to Mathlib's `mersenne` sequence (`A000225`).
* `Papers.arxiv_2609_25091.alternatingBitmask`: alternating binary bitmasks
  $\sum_{i=0}^{m-1} 4^i$ (`A002450`), with `mersenneNorm_two_mul` and
  `not_exists_int_eq_mersenneNorm_two_mul_add_one`.
* `Papers.arxiv_2609_25091.three_mul_mersenneNorm_eq_split`: splitting identity
  $3 M_k = M_{k+1} + 2 M_{k-1}$ for $k \ge 1$, together with its homogeneous recurrence,
  characteristic polynomial factorization, boundary identity $2 M_{k-1} = M_k - M_1$, and
  closed-form interval sums `sum_mersenneNorm_Icc`.
* `Papers.arxiv_2609_25091.evalSignedSum`, `Papers.arxiv_2609_25091.IsSpectralForm`,
  `Papers.arxiv_2609_25091.spectralDiff`: signed basis sums, spectral representations over
  $\{-1, 0, 1\}$, and the binary first-difference operator $c_k = b_{k-1} - b_k$.
* `Papers.arxiv_2609_25091.eq_evalSignedSum_spectralDiff`,
  `Papers.arxiv_2609_25091.isSpectralForm_spectralDiff`,
  `Papers.arxiv_2609_25091.isSpectralForm_spectralCoeff`: correctness of the spectral form for
  any binary expansion of $3x$ and canonical spectral representation for every $x \in \mathbb{N}$.
* `Papers.arxiv_2609_25091.evalBasisSum`, `Papers.arxiv_2609_25091.evalFinsupp`,
  `Papers.arxiv_2609_25091.IsCanonicalForm`, `Papers.arxiv_2609_25091.IsCanonicalSeq`,
  `Papers.arxiv_2609_25091.IsCanonicalFinsupp`,
  `Papers.arxiv_2609_25091.IsTruncatedCanonicalForm`: canonical representations over $\{0, 1, 2\}$
  in bounded-sum, sequence, and `Finsupp` presentations, with zero-padding invariance and bridges.

## Source correspondence

* Section 1, Equation (1) (`dyachenko_norm_mersenn_eng.tex:44-47`), and Appendix A basis values:
  `mersenneNorm`, `mersenneNorm_eq_mersenne_div_three`, `mersenne_eq_sum_two_pow`,
  `alternatingBitmask`, `mersenneNorm_two_mul`, `not_exists_int_eq_mersenneNorm_two_mul_add_one`,
  `mersenneNorm_succ`, and `mersenneNorm_zero` through `mersenneNorm_seven`.
* Section 2.1, Equations (2)–(5) (`dyachenko_norm_mersenn_eng.tex:67-85`), and Section 2.2,
  Equation (6): `three_mul_mersenneNorm`, `three_mul_mersenneNorm_eq_split`,
  `mersenneNorm_homogeneous_rec`, `mersenneNorm_charPoly_factor`,
  `mersenneNorm_succ_eq_three_mul_sub`, `two_mul_mersenneNorm`, `mersenneNorm_succ_lt_three_mul`,
  `mersenneNorm_succ_le_three_mul`, and `sum_mersenneNorm_Icc`.
* Section 3.1, Equation (7) (`dyachenko_norm_mersenn_eng.tex:114-117`), Definition 3.1
  (`dyachenko_norm_mersenn_eng.tex:120-125`), and Lemma 3.2
  (`dyachenko_norm_mersenn_eng.tex:129-134`): `evalSignedSum`, `IsSpectralForm`, `spectralDiff`,
  `sum_spectralDiff_Icc`, `eq_evalSignedSum_spectralDiff`, `isSpectralForm_spectralDiff`,
  `isSpectralForm_spectralCoeff`.
* Section 3.2, Definition 3.3, Equations (14)–(15) (`dyachenko_norm_mersenn_eng.tex:161-171`):
  `evalBasisSum`, `evalFinsupp`, `IsCanonicalForm`, `IsCanonicalSeq`, `IsCanonicalFinsupp`, and
  `IsTruncatedCanonicalForm`.
-/

public section

namespace Papers.arxiv_2609_25091

/-! ### Normalized Mersenne basis and algebraic identities (Sections 1 and 2) -/

/-- The `k`-th element of the normalized Mersenne basis, `(2 ^ k - 1) / 3` in `ℚ`. -/
def mersenneNorm (k : ℕ) : ℚ := ((2 : ℚ) ^ k - 1) / 3
/-- Definitional unfolding of `mersenneNorm`. -/
theorem mersenneNorm_def (k : ℕ) : mersenneNorm k = ((2 : ℚ) ^ k - 1) / 3 := by rfl
/-- At index `0`, `mersenneNorm 0 = 0`. -/
@[simp, grind =] theorem mersenneNorm_zero : mersenneNorm 0 = 0 := by norm_num [mersenneNorm]
/-- At index `1`, `mersenneNorm 1 = 1 / 3`. -/
@[simp, grind =] theorem mersenneNorm_one : mersenneNorm 1 = 1 / 3 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 2 = 1`. -/
theorem mersenneNorm_two : mersenneNorm 2 = 1 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 3 = 7 / 3`. -/
theorem mersenneNorm_three : mersenneNorm 3 = 7 / 3 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 4 = 5`. -/
theorem mersenneNorm_four : mersenneNorm 4 = 5 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 5 = 31 / 3`. -/
theorem mersenneNorm_five : mersenneNorm 5 = 31 / 3 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 6 = 21`. -/
theorem mersenneNorm_six : mersenneNorm 6 = 21 := by norm_num [mersenneNorm]
/-- Exact value `mersenneNorm 7 = 127 / 3`. -/
theorem mersenneNorm_seven : mersenneNorm 7 = 127 / 3 := by norm_num [mersenneNorm]

/-- Each normalized Mersenne number is one third of Mathlib's `mersenne k`. -/
theorem mersenneNorm_eq_mersenne_div_three (k : ℕ) : mersenneNorm k = (mersenne k : ℚ) / 3 := by
  have hk : (mersenne k : ℚ) + 1 = (2 : ℚ) ^ k := by exact_mod_cast succ_mersenne k
  rw [mersenneNorm, ← hk]; ring

/-- The classical Mersenne number `2 ^ k - 1` equals the sum of the first `k` powers of two. -/
theorem mersenne_eq_sum_two_pow (k : ℕ) : mersenne k = ∑ i ∈ Finset.range k, 2 ^ i := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, mersenne_succ]; have := succ_mersenne n; omega

/-- The integer sequence of alternating binary bitmasks `∑ i ∈ range m, 4 ^ i` (OEIS A002450). -/
def alternatingBitmask (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, 4 ^ i
/-- Definitional unfolding of `alternatingBitmask`. -/
theorem alternatingBitmask_def (m : ℕ) :
    alternatingBitmask m = ∑ i ∈ Finset.range m, 4 ^ i := by rfl
/-- At `m = 0`, `alternatingBitmask 0 = 0`. -/
@[simp, grind =] theorem alternatingBitmask_zero : alternatingBitmask 0 = 0 := by
  simp [alternatingBitmask]
/-- One-step recurrence `alternatingBitmask (m + 1) = alternatingBitmask m + 4 ^ m`. -/
theorem alternatingBitmask_succ (m : ℕ) :
    alternatingBitmask (m + 1) = alternatingBitmask m + 4 ^ m := by exact Finset.sum_range_succ _ m
/-- Exact value `alternatingBitmask 1 = 1`. -/
theorem alternatingBitmask_one : alternatingBitmask 1 = 1 := by norm_num [alternatingBitmask]
/-- Exact value `alternatingBitmask 2 = 5`. -/
theorem alternatingBitmask_two : alternatingBitmask 2 = 5 := by
  norm_num [alternatingBitmask, Finset.sum_range_succ]
/-- Exact value `alternatingBitmask 3 = 21`. -/
theorem alternatingBitmask_three : alternatingBitmask 3 = 21 := by
  norm_num [alternatingBitmask, Finset.sum_range_succ]
/-- Exact value `alternatingBitmask 4 = 85`. -/
theorem alternatingBitmask_four : alternatingBitmask 4 = 85 := by
  norm_num [alternatingBitmask, Finset.sum_range_succ]

/-- At even indices `2 * m`, `mersenneNorm (2 * m)` is the integer `alternatingBitmask m`. -/
theorem mersenneNorm_two_mul (m : ℕ) : mersenneNorm (2 * m) = (alternatingBitmask m : ℚ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [alternatingBitmask_succ, Nat.cast_add, Nat.cast_pow, ← ih]; unfold mersenneNorm
    have hpow : (2 : ℚ) ^ (2 * (n + 1)) = (2 : ℚ) ^ (2 * n) + 3 * (4 : ℚ) ^ n := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul]; norm_num; ring
    rw [hpow]; ring

/-- First-order affine recurrence `M_{k+1} = 2 M_k + M_1`. -/
theorem mersenneNorm_succ (k : ℕ) : mersenneNorm (k + 1) = 2 * mersenneNorm k + mersenneNorm 1 := by
  unfold mersenneNorm; rw [pow_succ]; ring

/-- At odd indices `2 * m + 1`, `mersenneNorm (2 * m + 1)` is never an integer. -/
theorem not_exists_int_eq_mersenneNorm_two_mul_add_one (m : ℕ) :
    ¬ ∃ z : ℤ, (z : ℚ) = mersenneNorm (2 * m + 1) := by
  rintro ⟨z, hz⟩
  rw [mersenneNorm_succ, mersenneNorm_two_mul, mersenneNorm_one] at hz
  have hmul : ((3 * z : ℤ) : ℚ) = ((6 * (alternatingBitmask m : ℤ) + 1 : ℤ) : ℚ) := by
    push_cast; linarith
  have := Int.cast_injective hmul; omega

/-- Every normalized Mersenne basis element is nonnegative. -/
theorem mersenneNorm_nonneg (k : ℕ) : 0 ≤ mersenneNorm k := by
  rw [mersenneNorm_eq_mersenne_div_three]; positivity

/-- Every normalized Mersenne basis element of positive index `k ≥ 1` is strictly positive. -/
theorem mersenneNorm_pos {k : ℕ} (hk : 1 ≤ k) : 0 < mersenneNorm k := by
  rw [mersenneNorm_eq_mersenne_div_three]; have := mersenne_pos.mpr hk; positivity

/-- The sequence `mersenneNorm` is strictly increasing on `ℕ`. -/
theorem strictMono_mersenneNorm : StrictMono mersenneNorm := fun _ _ hjk ↦ by
  rw [mersenneNorm_eq_mersenne_div_three, mersenneNorm_eq_mersenne_div_three]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (strictMono_mersenne hjk)) (by norm_num)

/-- Strict order on `mersenneNorm` reflects strict order on indices. -/
@[simp, grind =] theorem mersenneNorm_lt_mersenneNorm_iff {j k : ℕ} :
    mersenneNorm j < mersenneNorm k ↔ j < k := strictMono_mersenneNorm.lt_iff_lt
/-- Weak order on `mersenneNorm` reflects weak order on indices. -/
@[simp, grind =] theorem mersenneNorm_le_mersenneNorm_iff {j k : ℕ} :
    mersenneNorm j ≤ mersenneNorm k ↔ j ≤ k := strictMono_mersenneNorm.le_iff_le
/-- Injectivity characterization for `mersenneNorm`. -/
@[simp, grind =] theorem mersenneNorm_inj {j k : ℕ} :
    mersenneNorm j = mersenneNorm k ↔ j = k := strictMono_mersenneNorm.injective.eq_iff

/-- Characterization of strictly positive elements of the normalized Mersenne basis. -/
theorem mersenneNorm_pos_iff {k : ℕ} : 0 < mersenneNorm k ↔ 1 ≤ k := by
  rw [← mersenneNorm_zero, mersenneNorm_lt_mersenneNorm_iff]; omega

/-- Characterization of vanishing of `mersenneNorm k`. -/
theorem mersenneNorm_eq_zero_iff {k : ℕ} : mersenneNorm k = 0 ↔ k = 0 := by
  rw [← mersenneNorm_zero, mersenneNorm_inj]

/-- Scaling `mersenneNorm k` by `3` recovers `(2 : ℚ) ^ k - 1`. -/
theorem three_mul_mersenneNorm (k : ℕ) : 3 * mersenneNorm k = (2 : ℚ) ^ k - 1 := by
  unfold mersenneNorm; ring

/-- Scaling `mersenneNorm k` by `3` recovers the cast of Mathlib's `mersenne k`. -/
theorem three_mul_mersenneNorm_nat (k : ℕ) : 3 * mersenneNorm k = (mersenne k : ℚ) := by
  rw [mersenneNorm_eq_mersenne_div_three]; ring

private theorem natCast_le_three_mul_mersenneNorm (k : ℕ) : (k : ℚ) ≤ 3 * mersenneNorm k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [mersenneNorm_succ, mersenneNorm_one]; have := mersenneNorm_nonneg n; push_cast; linarith

/-- Unboundedness of the normalized Mersenne basis: every rational is exceeded at some `k ≥ 1`. -/
theorem exists_lt_mersenneNorm (q : ℚ) : ∃ k : ℕ, 1 ≤ k ∧ q < mersenneNorm k := by
  let n : ℕ := (3 * q).num.natAbs + 1
  refine ⟨n, by omega, ?_⟩
  have hden : (1 : ℚ) ≤ ((3 * q).den : ℚ) := by exact_mod_cast (3 * q).pos
  have hle : ((3 * q).num : ℚ) ≤ ((3 * q).num.natAbs : ℚ) :=
    (Int.cast_le.mpr Int.le_natAbs).trans_eq (Int.cast_natCast _)
  have hnum : 3 * q ≤ ((3 * q).num.natAbs : ℚ) := by
    by_cases h0 : (3 * q).num ≤ 0
    · have := Rat.num_nonpos.mp h0; have := Nat.cast_nonneg (α := ℚ) (3 * q).num.natAbs; linarith
    · push Not at h0
      have := div_le_div_of_nonneg_left (a := ((3 * q).num : ℚ)) (by exact_mod_cast h0.le)
        one_pos hden
      have := (Rat.num_div_den (3 * q)).symm; linarith
  have hk := natCast_le_three_mul_mersenneNorm n
  dsimp [n] at hk ⊢; push_cast at hk; linarith

/-- The splitting identity `3 M_k = M_{k+1} + 2 M_{k-1}` for all `k ≥ 1`. -/
theorem three_mul_mersenneNorm_eq_split {k : ℕ} (hk : 1 ≤ k) :
    3 * mersenneNorm k = mersenneNorm (k + 1) + 2 * mersenneNorm (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp only [Nat.add_sub_cancel, mersenneNorm, pow_succ]; ring

/-- Index-shifted splitting identity `3 M_{k+1} = M_{k+2} + 2 M_k` for all `k : ℕ`. -/
theorem three_mul_mersenneNorm_succ (k : ℕ) :
    3 * mersenneNorm (k + 1) = mersenneNorm (k + 2) + 2 * mersenneNorm k :=
  three_mul_mersenneNorm_eq_split (Nat.succ_le_succ (Nat.zero_le k))

/-- Homogeneous second-order linear recurrence `M_{k+1} - 3 M_k + 2 M_{k-1} = 0` for `k ≥ 1`. -/
theorem mersenneNorm_homogeneous_rec {k : ℕ} (hk : 1 ≤ k) :
    mersenneNorm (k + 1) - 3 * mersenneNorm k + 2 * mersenneNorm (k - 1) = 0 := by
  have := three_mul_mersenneNorm_eq_split hk; linarith

/-- Factorization `(X - 2) (X - 1) = X ^ 2 - 3 X + 2` of the characteristic polynomial. -/
theorem mersenneNorm_charPoly_factor :
    ((Polynomial.X : Polynomial ℚ) - 2) * (Polynomial.X - 1) =
      Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by ring

/-- Reverse splitting identity `M_{k+1} = 3 M_k - 2 M_{k-1}` for `k ≥ 1`. -/
theorem mersenneNorm_succ_eq_three_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    mersenneNorm (k + 1) = 3 * mersenneNorm k - 2 * mersenneNorm (k - 1) := by
  have := three_mul_mersenneNorm_eq_split hk; linarith

/-- Boundary carry relation `3 M_1 = M_2`. -/
theorem three_mul_mersenneNorm_one : 3 * mersenneNorm 1 = mersenneNorm 2 := by
  norm_num [mersenneNorm]

/-- Adjacent-basis doubling identity `2 M_m = M_{m+1} - M_1`. -/
theorem two_mul_mersenneNorm (m : ℕ) :
    2 * mersenneNorm m = mersenneNorm (m + 1) - mersenneNorm 1 := by
  have := mersenneNorm_succ m; linarith

/-- Adjacent-basis doubling identity `2 M_{k-1} = M_k - M_1` for `k ≥ 1`. -/
theorem two_mul_mersenneNorm_sub_one {k : ℕ} (hk : 1 ≤ k) :
    2 * mersenneNorm (k - 1) = mersenneNorm k - mersenneNorm 1 := by
  cases k with | zero => omega | succ m => simpa using two_mul_mersenneNorm m

/-- Strict upper ratio bound `M_{k+1} < 3 M_k` for all `k ≥ 2`. -/
theorem mersenneNorm_succ_lt_three_mul {k : ℕ} (hk : 2 ≤ k) :
    mersenneNorm (k + 1) < 3 * mersenneNorm k := by
  have := three_mul_mersenneNorm_eq_split (by omega : 1 ≤ k)
  have := mersenneNorm_pos (k := k - 1) (by omega); linarith

/-- Weak upper ratio bound `M_{k+1} ≤ 3 M_k` for all `k ≥ 1` (with equality at `k = 1`). -/
theorem mersenneNorm_succ_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    mersenneNorm (k + 1) ≤ 3 * mersenneNorm k := by
  have := three_mul_mersenneNorm_eq_split hk; have := mersenneNorm_nonneg (k - 1); linarith

/-- Shifted weak upper ratio bound `M_{k+2} ≤ 3 M_{k+1}` for all `k : ℕ`. -/
theorem mersenneNorm_add_two_le_three_mul_succ (k : ℕ) :
    mersenneNorm (k + 2) ≤ 3 * mersenneNorm (k + 1) :=
  mersenneNorm_succ_le_three_mul (Nat.succ_le_succ (Nat.zero_le k))

/-- Closed-form sum of basis elements `M_j` over `m + 1 ≤ j ≤ K` when `m ≤ K`. -/
theorem sum_mersenneNorm_Icc {m K : ℕ} (hm : m ≤ K) :
    (∑ j ∈ Finset.Icc (m + 1) K, mersenneNorm j) =
      mersenneNorm (K + 1) - 2 * mersenneNorm m - ((K + 1 - m : ℕ) : ℚ) * mersenneNorm 1 := by
  induction K, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, show m + 1 - m = 1 by omega,
      Nat.cast_one, one_mul, mersenneNorm_succ m]; ring
  | succ k _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ k + 1), ih, mersenneNorm_succ (k + 1),
      show k + 1 + 1 - m = (k + 1 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring

/-- Closed-form prefix sum `∑_{j=1}^K M_j = M_{K+1} - (K + 1) M_1`. -/
theorem sum_mersenneNorm_Icc_one (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, mersenneNorm j) =
      mersenneNorm (K + 1) - ((K + 1 : ℕ) : ℚ) * mersenneNorm 1 := by
  simpa using sum_mersenneNorm_Icc (Nat.zero_le K)

/-! ### Spectral form and binary difference operator (Section 3.1) -/

/-- Evaluation of a signed linear combination `∑_{k=1}^N c_k M_k` in `ℚ`. -/
def evalSignedSum (N : ℕ) (c : ℕ → ℤ) : ℚ := ∑ k ∈ Finset.Icc 1 N, (c k : ℚ) * mersenneNorm k
/-- Definitional unfolding of `evalSignedSum`. -/
theorem evalSignedSum_def (N : ℕ) (c : ℕ → ℤ) :
    evalSignedSum N c = ∑ k ∈ Finset.Icc 1 N, (c k : ℚ) * mersenneNorm k := by rfl
/-- Empty signed basis sum at `N = 0`. -/
@[simp, grind =] theorem evalSignedSum_zero (c : ℕ → ℤ) : evalSignedSum 0 c = 0 := by
  simp [evalSignedSum]

/-- Separating the `(N + 1)`-st term of `evalSignedSum`. -/
theorem evalSignedSum_succ (N : ℕ) (c : ℕ → ℤ) :
    evalSignedSum (N + 1) c = evalSignedSum N c + (c (N + 1) : ℚ) * mersenneNorm (N + 1) := by
  unfold evalSignedSum; exact Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)) _

/-- Congruence of `evalSignedSum` when coefficient vectors agree on `1 ≤ k ≤ N`. -/
theorem evalSignedSum_congr {N : ℕ} {c c' : ℕ → ℤ} (h : ∀ k ∈ Finset.Icc 1 N, c k = c' k) :
    evalSignedSum N c = evalSignedSum N c' := by
  unfold evalSignedSum; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [h k hk]

/-- Additivity of `evalSignedSum` in the signed coefficient vector. -/
theorem evalSignedSum_add (N : ℕ) (c d : ℕ → ℤ) :
    evalSignedSum N (fun k ↦ c k + d k) = evalSignedSum N c + evalSignedSum N d := by
  unfold evalSignedSum; simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `evalSignedSum` in the signed coefficient vector. -/
theorem evalSignedSum_sub (N : ℕ) (c d : ℕ → ℤ) :
    evalSignedSum N (fun k ↦ c k - d k) = evalSignedSum N c - evalSignedSum N d := by
  unfold evalSignedSum; simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- Evaluating a single signed digit placed at index `j`. -/
theorem evalSignedSum_single (N j : ℕ) (v : ℤ) :
    evalSignedSum N (fun k ↦ if k = j then v else 0) =
      if j ∈ Finset.Icc 1 N then (v : ℚ) * mersenneNorm j else 0 := by
  unfold evalSignedSum
  have hfun : (∑ k ∈ Finset.Icc 1 N, ((if k = j then v else 0 : ℤ) : ℚ) * mersenneNorm k) =
      ∑ k ∈ Finset.Icc 1 N, if k = j then (v : ℚ) * mersenneNorm k else 0 := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  rw [hfun, Finset.sum_ite_eq']

/-- Multiplying `evalSignedSum N c` by `3` clears all denominators to `2 ^ k - 1`. -/
theorem three_mul_evalSignedSum (N : ℕ) (c : ℕ → ℤ) :
    3 * evalSignedSum N c = ∑ k ∈ Finset.Icc 1 N, (c k : ℚ) * ((2 : ℚ) ^ k - 1) := by
  unfold evalSignedSum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← three_mul_mersenneNorm k]; ring

/-- Spectral representation of `x : ℕ` of length `N` with coefficients in `{-1, 0, 1}`. -/
def IsSpectralForm (x N : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ k ∈ Finset.Icc 1 N, c k ∈ ({-1, 0, 1} : Finset ℤ)) ∧ (x : ℚ) = evalSignedSum N c
/-- Definitional unfolding of `IsSpectralForm`. -/
theorem isSpectralForm_def (x N : ℕ) (c : ℕ → ℤ) :
    IsSpectralForm x N c = ((∀ k ∈ Finset.Icc 1 N, c k ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      (x : ℚ) = evalSignedSum N c) := by rfl
/-- Logical equivalence unfolding `IsSpectralForm`. -/
@[simp, grind =] theorem isSpectralForm_iff {x N : ℕ} {c : ℕ → ℤ} :
    IsSpectralForm x N c ↔ (∀ k ∈ Finset.Icc 1 N, c k ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      (x : ℚ) = evalSignedSum N c := by rfl
/-- Every coefficient in `1 ≤ k ≤ N` of a spectral form lies in `{-1, 0, 1}`. -/
theorem IsSpectralForm.coeff_mem {x N : ℕ} {c : ℕ → ℤ} (h : IsSpectralForm x N c)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) : c k ∈ ({-1, 0, 1} : Finset ℤ) := h.1 k hk
/-- Evaluation equality `(x : ℚ) = evalSignedSum N c` for a spectral form. -/
theorem IsSpectralForm.eval_eq {x N : ℕ} {c : ℕ → ℤ} (h : IsSpectralForm x N c) :
    (x : ℚ) = evalSignedSum N c := h.2
/-- Congruence of `IsSpectralForm` under agreement on `1 ≤ k ≤ N`. -/
theorem IsSpectralForm.congr {x N : ℕ} {c c' : ℕ → ℤ} (h : IsSpectralForm x N c)
    (heq : ∀ k ∈ Finset.Icc 1 N, c k = c' k) : IsSpectralForm x N c' :=
  ⟨fun k hk ↦ heq k hk ▸ h.1 k hk, by rw [← evalSignedSum_congr heq]; exact h.2⟩

/-- The binary difference operator `c_k = b_{k-1} - b_k` with boundary value `b_{-1} = 0`. -/
def spectralDiff (b : ℕ → ℤ) (k : ℕ) : ℤ := (if k = 0 then 0 else b (k - 1)) - b k
/-- Definitional unfolding of `spectralDiff`. -/
theorem spectralDiff_def (b : ℕ → ℤ) (k : ℕ) :
    spectralDiff b k = (if k = 0 then 0 else b (k - 1)) - b k := by rfl
/-- At `k = 0`, `spectralDiff b 0 = -b 0` using the virtual bit `b_{-1} = 0`. -/
@[simp, grind =] theorem spectralDiff_zero (b : ℕ → ℤ) : spectralDiff b 0 = -b 0 := by
  simp [spectralDiff]
/-- At `k + 1`, `spectralDiff b (k + 1) = b k - b (k + 1)`. -/
@[simp, grind =] theorem spectralDiff_succ (b : ℕ → ℤ) (k : ℕ) :
    spectralDiff b (k + 1) = b k - b (k + 1) := by simp [spectralDiff]
/-- For `k > 0`, `spectralDiff b k = b (k - 1) - b k`. -/
theorem spectralDiff_of_pos (b : ℕ → ℤ) {k : ℕ} (hk : 0 < k) :
    spectralDiff b k = b (k - 1) - b k := by simp [spectralDiff, Nat.ne_of_gt hk]

/-- If `b` takes values in `{0, 1}` on `range N` and `b N = 0`, then `spectralDiff b k` lies in
`{-1, 0, 1}` for every `1 ≤ k ≤ N`. -/
theorem spectralDiff_mem_alphabet {b : ℕ → ℤ} {N : ℕ}
    (hb : ∀ k ∈ Finset.range N, b k ∈ ({0, 1} : Finset ℤ)) (hbN : b N = 0)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    spectralDiff b k ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [Finset.mem_Icc] at hk; rw [spectralDiff_of_pos b (by omega)]
  have hprev : b (k - 1) = 0 ∨ b (k - 1) = 1 := by
    simpa using hb (k - 1) (Finset.mem_range.mpr (by omega))
  have hcur : b k = 0 ∨ b k = 1 := by
    by_cases hkN : k = N
    · left; simpa [hkN] using hbN
    · simpa using hb k (Finset.mem_range.mpr (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hprev with hp | hp <;> rcases hcur with hc | hc <;> omega

/-- If `b k ∈ {0, 1}` for all `k : ℕ`, then `spectralDiff b k ∈ {-1, 0, 1}` for all `k : ℕ`. -/
theorem spectralDiff_mem_alphabet_of_forall {b : ℕ → ℤ}
    (hb : ∀ k, b k ∈ ({0, 1} : Finset ℤ)) (k : ℕ) :
    spectralDiff b k ∈ ({-1, 0, 1} : Finset ℤ) := by
  cases k with
  | zero =>
    have h0 : b 0 = 0 ∨ b 0 = 1 := by simpa using hb 0
    simp only [spectralDiff_zero, Finset.mem_insert, Finset.mem_singleton]
    rcases h0 with h0 | h0 <;> omega
  | succ j =>
    have hj : b j = 0 ∨ b j = 1 := by simpa using hb j
    have hj1 : b (j + 1) = 0 ∨ b (j + 1) = 1 := by simpa using hb (j + 1)
    simp only [spectralDiff_succ, Finset.mem_insert, Finset.mem_singleton]
    rcases hj with hj | hj <;> rcases hj1 with hj1 | hj1 <;> omega

private theorem sum_spectralDiff_Icc_sub (b : ℕ → ℤ) {k N : ℕ} (hk : k ≤ N) :
    (∑ i ∈ Finset.Icc (k + 1) N, spectralDiff b i) = b k - b N := by
  induction N, hk using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ m _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ m + 1), ih, spectralDiff_succ]; ring

/-- Suffix telescoping identity: for `k < N` and `b N = 0`, summing `spectralDiff b i` from
`k + 1` to `N` recovers `b k`. -/
theorem sum_spectralDiff_Icc {b : ℕ → ℤ} {k N : ℕ} (hk : k < N) (hbN : b N = 0) :
    (∑ i ∈ Finset.Icc (k + 1) N, spectralDiff b i) = b k := by
  rw [sum_spectralDiff_Icc_sub b hk.le, hbN, sub_zero]

private theorem geom_sum_two_int (i : ℕ) :
    (∑ k ∈ Finset.range i, (2 : ℤ) ^ k) = (2 : ℤ) ^ i - 1 := by
  induction i with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Correctness of the spectral evaluation: if `3 * x = ∑_{k=0}^{N-1} b_k 2^k` with `b_N = 0`,
then `x` equals the signed basis sum of `spectralDiff b`. -/
theorem eq_evalSignedSum_spectralDiff {x N : ℕ} {b : ℕ → ℤ}
    (hbin : (3 * (x : ℤ)) = ∑ k ∈ Finset.range N, b k * (2 : ℤ) ^ k) (hbN : b N = 0) :
    (x : ℚ) = evalSignedSum N (spectralDiff b) := by
  have hint : (3 * (x : ℤ)) = ∑ i ∈ Finset.Icc 1 N, spectralDiff b i * ((2 : ℤ) ^ i - 1) := by
    rw [hbin]
    calc (∑ k ∈ Finset.range N, b k * (2 : ℤ) ^ k)
        = ∑ k ∈ Finset.range N, (∑ i ∈ Finset.Icc (k + 1) N, spectralDiff b i) * (2 : ℤ) ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [sum_spectralDiff_Icc (Finset.mem_range.mp hk) hbN]
      _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.Icc 1 N,
            if k < i then spectralDiff b i * (2 : ℤ) ^ k else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
          rw [show (∑ i ∈ Finset.Icc (k + 1) N, spectralDiff b i * (2 : ℤ) ^ k) =
            ∑ i ∈ Finset.Icc (k + 1) N, if k < i then spectralDiff b i * (2 : ℤ) ^ k else 0 from
            Finset.sum_congr rfl fun i hi ↦ by
              have : k < i := by rw [Finset.mem_Icc] at hi; omega
              split_ifs; rfl]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun i hi hni ↦ ?_
          have : ¬ k < i := by rw [Finset.mem_Icc] at hi hni; omega
          split_ifs; rfl
      _ = ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N,
            if k < i then spectralDiff b i * (2 : ℤ) ^ k else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 N, spectralDiff b i * ((2 : ℤ) ^ i - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi; rw [← geom_sum_two_int i, Finset.mul_sum]; symm
          rw [show (∑ k ∈ Finset.range i, spectralDiff b i * (2 : ℤ) ^ k) =
            ∑ k ∈ Finset.range i, if k < i then spectralDiff b i * (2 : ℤ) ^ k else 0 from
            Finset.sum_congr rfl fun k hk ↦ by
              have : k < i := Finset.mem_range.mp hk; split_ifs; rfl]
          refine Finset.sum_subset (Finset.range_mono hi.2) fun k _ hnk ↦ ?_
          have : ¬ k < i := by simpa [Finset.mem_range] using hnk
          split_ifs; rfl
  have hrat : (3 : ℚ) * (x : ℚ) = 3 * evalSignedSum N (spectralDiff b) := by
    rw [three_mul_evalSignedSum]; exact_mod_cast hint
  linarith

/-- Any `{0, 1}`-valued binary expansion of `3 * x` of length `N` with `b N = 0` produces a valid
spectral form via `spectralDiff b`. -/
theorem isSpectralForm_spectralDiff {x N : ℕ} {b : ℕ → ℤ}
    (hb : ∀ k ∈ Finset.range N, b k ∈ ({0, 1} : Finset ℤ))
    (hbin : (3 * (x : ℤ)) = ∑ k ∈ Finset.range N, b k * (2 : ℤ) ^ k) (hbN : b N = 0) :
    IsSpectralForm x N (spectralDiff b) :=
  ⟨fun _ hk ↦ spectralDiff_mem_alphabet hb hbN hk, eq_evalSignedSum_spectralDiff hbin hbN⟩

/-- Convenience specialization of `isSpectralForm_spectralDiff` for `ℕ`-valued bit vectors. -/
theorem isSpectralForm_spectralDiff_nat {x N : ℕ} {b : ℕ → ℕ}
    (hb : ∀ k ∈ Finset.range N, b k ≤ 1)
    (hbin : 3 * x = ∑ k ∈ Finset.range N, b k * 2 ^ k) (hbN : b N = 0) :
    IsSpectralForm x N (spectralDiff (fun k ↦ (b k : ℤ))) := by
  refine isSpectralForm_spectralDiff (fun k hk ↦ ?_) (by exact_mod_cast hbin) (by simp [hbN])
  have := hb k hk; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The `k`-th binary bit of `3 * x`, valued in `{0, 1} ⊆ ℤ`. -/
def spectralBit (x k : ℕ) : ℤ := if (3 * x).testBit k then 1 else 0
/-- Definitional unfolding of `spectralBit`. -/
theorem spectralBit_def (x k : ℕ) : spectralBit x k = if (3 * x).testBit k then 1 else 0 := by rfl
/-- Every `spectralBit x k` belongs to `{0, 1}`. -/
theorem spectralBit_mem_alphabet (x k : ℕ) : spectralBit x k ∈ ({0, 1} : Finset ℤ) := by
  unfold spectralBit; split_ifs <;> simp

/-- The canonical spectral coefficient sequence `spectralDiff (spectralBit x)` of `x : ℕ`. -/
def spectralCoeff (x : ℕ) : ℕ → ℤ := spectralDiff (spectralBit x)
/-- Definitional unfolding of `spectralCoeff`. -/
theorem spectralCoeff_def (x : ℕ) : spectralCoeff x = spectralDiff (spectralBit x) := by rfl
/-- Pointwise evaluation of `spectralCoeff x k`. -/
@[simp, grind =] theorem spectralCoeff_apply (x k : ℕ) :
    spectralCoeff x k = spectralDiff (spectralBit x) k := by rfl

/-- Canonical binary bit-length `(Nat.digits 2 (3 * x)).length` of `3 * x`. -/
def spectralLen (x : ℕ) : ℕ := (Nat.digits 2 (3 * x)).length
/-- Definitional unfolding of `spectralLen`. -/
theorem spectralLen_def (x : ℕ) : spectralLen x = (Nat.digits 2 (3 * x)).length := by rfl
/-- At `x = 0`, `spectralLen 0 = 0`. -/
@[simp, grind =] theorem spectralLen_zero : spectralLen 0 = 0 := by simp [spectralLen]

/-- Every bit of `3 * x` at index `k ≥ spectralLen x` vanishes. -/
theorem spectralBit_eq_zero_of_le {x k : ℕ} (hk : spectralLen x ≤ k) : spectralBit x k = 0 := by
  have hlt : 3 * x < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := 2) (m := 3 * x) (by decide))
      (Nat.pow_le_pow_right (by decide) hk)
  unfold spectralBit; rw [Nat.testBit_eq_false_of_lt hlt]; simp

private theorem sum_testBit_two_pow_mod (m L : ℕ) :
    (∑ k ∈ Finset.range L, (if m.testBit k then 1 else 0) * 2 ^ k) = m % 2 ^ L := by
  induction L generalizing m with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hstep : (∑ k ∈ Finset.range n, (if m.testBit (k + 1) then 1 else 0) * 2 ^ (k + 1)) =
        2 * ∑ k ∈ Finset.range n, (if (m / 2).testBit k then 1 else 0) * 2 ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Nat.testBit_succ]; ring
    have h0 : (if m.testBit 0 then 1 else 0) * 2 ^ 0 = m % 2 := by
      rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    have hm_eq : m = (m % 2 + 2 * ((m / 2) % 2 ^ n)) + (2 * 2 ^ n) * ((m / 2) / 2 ^ n) := by
      calc m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
        _ = 2 * (2 ^ n * ((m / 2) / 2 ^ n) + (m / 2) % 2 ^ n) + m % 2 := by
          nth_rw 1 [(Nat.div_add_mod (m / 2) (2 ^ n)).symm]
        _ = (m % 2 + 2 * ((m / 2) % 2 ^ n)) + (2 * 2 ^ n) * ((m / 2) / 2 ^ n) := by ring
    have hlt1 := Nat.mod_lt m (by decide : 0 < 2)
    have hlt2 := Nat.mod_lt (m / 2) (Nat.two_pow_pos n)
    have hrem_lt : m % 2 + 2 * ((m / 2) % 2 ^ n) < 2 * 2 ^ n := by omega
    rw [hstep, ih (m / 2), h0, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
    nth_rw 3 [hm_eq]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]; omega

/-- Binary reconstruction `3 * x = ∑_{k=0}^{spectralLen x - 1} spectralBit x k * 2 ^ k`. -/
theorem three_mul_eq_sum_spectralBit (x : ℕ) :
    (3 * (x : ℤ)) = ∑ k ∈ Finset.range (spectralLen x), spectralBit x k * (2 : ℤ) ^ k := by
  have hlt : 3 * x < 2 ^ spectralLen x :=
    Nat.lt_base_pow_length_digits (b := 2) (m := 3 * x) (by decide)
  have hnat : (∑ k ∈ Finset.range (spectralLen x),
      (if (3 * x).testBit k then 1 else 0) * 2 ^ k) = 3 * x := by
    rw [sum_testBit_two_pow_mod, Nat.mod_eq_of_lt hlt]
  calc (3 * (x : ℤ)) = ((3 * x : ℕ) : ℤ) := by push_cast; rfl
    _ = ((∑ k ∈ Finset.range (spectralLen x),
          (if (3 * x).testBit k then 1 else 0) * 2 ^ k : ℕ) : ℤ) := by rw [hnat]
    _ = ∑ k ∈ Finset.range (spectralLen x), spectralBit x k * (2 : ℤ) ^ k := by
          push_cast; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          unfold spectralBit; split_ifs <;> simp

/-- Every natural number `x` admits the canonical spectral form `spectralCoeff x` of length
`spectralLen x`. -/
theorem isSpectralForm_spectralCoeff (x : ℕ) :
    IsSpectralForm x (spectralLen x) (spectralCoeff x) :=
  isSpectralForm_spectralDiff (fun k _ ↦ spectralBit_mem_alphabet x k)
    (three_mul_eq_sum_spectralBit x) (spectralBit_eq_zero_of_le le_rfl)

/-! ### Canonical form and `Finsupp` / sequence bridges (Section 3.2) -/

/-- Evaluation of a nonnegative positional combination `∑_{k=1}^K a_k M_k` in `ℚ`. -/
def evalBasisSum (K : ℕ) (a : ℕ → ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 K, (a k : ℚ) * mersenneNorm k
/-- Definitional unfolding of `evalBasisSum`. -/
theorem evalBasisSum_def (K : ℕ) (a : ℕ → ℕ) :
    evalBasisSum K a = ∑ k ∈ Finset.Icc 1 K, (a k : ℚ) * mersenneNorm k := by rfl
/-- Empty basis sum at `K = 0`. -/
@[simp, grind =] theorem evalBasisSum_zero (a : ℕ → ℕ) : evalBasisSum 0 a = 0 := by
  simp [evalBasisSum]

/-- Separating the `(K + 1)`-st term of `evalBasisSum`. -/
theorem evalBasisSum_succ (K : ℕ) (a : ℕ → ℕ) :
    evalBasisSum (K + 1) a = evalBasisSum K a + (a (K + 1) : ℚ) * mersenneNorm (K + 1) := by
  unfold evalBasisSum; exact Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)) _

/-- Separating the `k`-th term of `evalBasisSum k a` when `k ≥ 1`. -/
theorem evalBasisSum_split_last {k : ℕ} (hk : 1 ≤ k) (a : ℕ → ℕ) :
    evalBasisSum k a = evalBasisSum (k - 1) a + (a k : ℚ) * mersenneNorm k := by
  cases k with | zero => omega | succ m => simpa using evalBasisSum_succ m a

/-- Nonnegativity of `evalBasisSum K a` for any `ℕ`-valued digit sequence `a`. -/
theorem evalBasisSum_nonneg (K : ℕ) (a : ℕ → ℕ) : 0 ≤ evalBasisSum K a :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (mersenneNorm_nonneg k)

/-- Monotonicity of `evalBasisSum K a` with respect to the truncation bound `K`. -/
theorem evalBasisSum_mono_bound {K K' : ℕ} (h : K ≤ K') (a : ℕ → ℕ) :
    evalBasisSum K a ≤ evalBasisSum K' a :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun k _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mersenneNorm_nonneg k)

/-- Extending the upper index from `K` to `K'` preserves `evalBasisSum` when intermediate
coefficients vanish. -/
theorem evalBasisSum_eq_of_forall_gt_zero {K K' : ℕ} {a : ℕ → ℕ}
    (h : K ≤ K') (hz : ∀ k, K < k → k ≤ K' → a k = 0) :
    evalBasisSum K' a = evalBasisSum K a := by
  unfold evalBasisSum; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun k hk' hk ↦ ?_
  rw [Finset.mem_Icc] at hk' hk; simp [hz k (by omega) hk'.2]

/-- Congruence of `evalBasisSum` when digit sequences agree on `1 ≤ k ≤ K`. -/
theorem evalBasisSum_congr {K : ℕ} {a a' : ℕ → ℕ} (h : ∀ k ∈ Finset.Icc 1 K, a k = a' k) :
    evalBasisSum K a = evalBasisSum K a' := by
  unfold evalBasisSum; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [h k hk]

/-- Additivity of `evalBasisSum` in the digit sequence. -/
theorem evalBasisSum_add (K : ℕ) (a b : ℕ → ℕ) :
    evalBasisSum K (fun k ↦ a k + b k) = evalBasisSum K a + evalBasisSum K b := by
  unfold evalBasisSum; simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- Evaluating a single nonnegative digit placed at index `j`. -/
theorem evalBasisSum_single (K j v : ℕ) :
    evalBasisSum K (fun k ↦ if k = j then v else 0) =
      if j ∈ Finset.Icc 1 K then (v : ℚ) * mersenneNorm j else 0 := by
  unfold evalBasisSum
  have hfun : (∑ k ∈ Finset.Icc 1 K, ((if k = j then v else 0 : ℕ) : ℚ) * mersenneNorm k) =
      ∑ k ∈ Finset.Icc 1 K, if k = j then (v : ℚ) * mersenneNorm j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hkj : k = j <;> simp [hkj]
  rw [hfun, Finset.sum_ite_eq']

/-- Compatibility of `evalBasisSum` with `evalSignedSum` under coercion `ℕ → ℤ`. -/
theorem evalBasisSum_eq_evalSignedSum (K : ℕ) (a : ℕ → ℕ) :
    evalBasisSum K a = evalSignedSum K (fun k ↦ (a k : ℤ)) := by
  unfold evalBasisSum evalSignedSum; simp

/-- Canceling matching higher digits above index `m` in an equality of `evalBasisSum`. -/
theorem evalBasisSum_eq_of_eq_above {m N : ℕ} {a a' : ℕ → ℕ}
    (hm : m ≤ N) (heq : ∀ j, m < j → j ≤ N → a j = a' j)
    (hsum : evalBasisSum N a = evalBasisSum N a') :
    evalBasisSum m a = evalBasisSum m a' := by
  induction N, hm using Nat.le_induction with
  | base => exact hsum
  | succ k _ ih =>
    rw [evalBasisSum_succ, evalBasisSum_succ, heq (k + 1) (by omega) le_rfl] at hsum
    exact ih (fun j hmj hjk ↦ heq j hmj (by omega)) (by linarith)

/-- Explicit natural-number numerator of `3 * evalBasisSum K a`. -/
theorem three_mul_evalBasisSum_eq_natCast (K : ℕ) (a : ℕ → ℕ) :
    3 * evalBasisSum K a = ((∑ k ∈ Finset.Icc 1 K, a k * mersenne k : ℕ) : ℚ) := by
  unfold evalBasisSum; rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← three_mul_mersenneNorm_nat k]; ring

/-- Multiplying `evalBasisSum K a` by `3` always yields a natural number in `ℚ`. -/
theorem exists_nat_eq_three_mul_evalBasisSum (K : ℕ) (a : ℕ → ℕ) :
    ∃ m : ℕ, 3 * evalBasisSum K a = (m : ℚ) :=
  ⟨∑ k ∈ Finset.Icc 1 K, a k * mersenne k, three_mul_evalBasisSum_eq_natCast K a⟩

/-- Any nonzero `evalBasisSum K a` is at least the minimal positive quantum `M_1 = 1 / 3`. -/
theorem mersenneNorm_one_le_evalBasisSum_of_ne_zero {K : ℕ} {a : ℕ → ℕ}
    (h : evalBasisSum K a ≠ 0) : mersenneNorm 1 ≤ evalBasisSum K a := by
  obtain ⟨m, hm⟩ := exists_nat_eq_three_mul_evalBasisSum K a
  have hm0 : m ≠ 0 := by rintro rfl; apply h; rw [Nat.cast_zero] at hm; linarith
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  rw [mersenneNorm_one]; linarith

/-- `evalBasisSum K a` vanishes if and only if every digit on `1 ≤ k ≤ K` vanishes. -/
theorem evalBasisSum_eq_zero_iff {K : ℕ} {a : ℕ → ℕ} :
    evalBasisSum K a = 0 ↔ ∀ k ∈ Finset.Icc 1 K, a k = 0 := by
  refine ⟨fun h0 k hk ↦ ?_, fun hz ↦ Finset.sum_eq_zero fun k hk ↦ by simp [hz k hk]⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mersenneNorm_nonneg j)).mp h0 k hk
  have hpos := mersenneNorm_pos (Finset.mem_Icc.mp hk).1
  exact_mod_cast (mul_eq_zero.mp hterm).resolve_right hpos.ne'

/-- Any positive digit `a j > 0` at `1 ≤ j ≤ K` forces `evalBasisSum K a ≥ M_1`. -/
theorem mersenneNorm_one_le_evalBasisSum_of_pos {K j : ℕ} {a : ℕ → ℕ}
    (hj : j ∈ Finset.Icc 1 K) (haj : 0 < a j) : mersenneNorm 1 ≤ evalBasisSum K a :=
  mersenneNorm_one_le_evalBasisSum_of_ne_zero fun h0 ↦
    absurd (evalBasisSum_eq_zero_iff.mp h0 j hj) (by omega)

/-- Evaluation of a finitely supported digit sequence `a : ℕ →₀ ℕ` in the normalized Mersenne
basis. -/
def evalFinsupp (a : ℕ →₀ ℕ) : ℚ := a.sum fun k c ↦ (c : ℚ) * mersenneNorm k
/-- Definitional unfolding of `evalFinsupp`. -/
theorem evalFinsupp_def (a : ℕ →₀ ℕ) :
    evalFinsupp a = a.sum fun k c ↦ (c : ℚ) * mersenneNorm k := by rfl
/-- Empty `Finsupp` digit sequence evaluates to `0`. -/
@[simp, grind =] theorem evalFinsupp_zero : evalFinsupp 0 = 0 := by simp [evalFinsupp]
/-- Single-digit `Finsupp` sequence evaluates to `c * M_k`. -/
@[simp, grind =] theorem evalFinsupp_single (k c : ℕ) :
    evalFinsupp (Finsupp.single k c) = (c : ℚ) * mersenneNorm k :=
  Finsupp.sum_single_index (by simp)
/-- Additivity of `evalFinsupp` with respect to pointwise addition of `Finsupp` digit sequences. -/
theorem evalFinsupp_add (a b : ℕ →₀ ℕ) : evalFinsupp (a + b) = evalFinsupp a + evalFinsupp b :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
/-- Nonnegativity of `evalFinsupp a`. -/
theorem evalFinsupp_nonneg (a : ℕ →₀ ℕ) : 0 ≤ evalFinsupp a :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (mersenneNorm_nonneg k)

/-- Agreement between `evalFinsupp a` and `evalBasisSum K a` whenever `a.support` is bounded above
by `K` (since `mersenneNorm 0 = 0`, index `0` contributes `0`). -/
theorem evalFinsupp_eq_evalBasisSum {K : ℕ} {a : ℕ →₀ ℕ} (h : ∀ k ∈ a.support, k ≤ K) :
    evalFinsupp a = evalBasisSum K a := by
  unfold evalFinsupp evalBasisSum
  rw [Finsupp.sum_of_support_subset a (s := Finset.Icc 0 K)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le k, h k hk⟩) _ (fun _ _ ↦ by simp)]
  have hIcc : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), mersenneNorm_zero, mul_zero, zero_add]

/-- Canonical form of `x : ℕ` of length `K` (Section 3.2, Definition 3.3,
`dyachenko_norm_mersenn_eng.tex:161-171`, Eq. (15)): digits in `{0, 1, 2}`, strict prefix
capacity bound `∑_{j=1}^{k-1} a_j M_j < M_k` for all `1 ≤ k ≤ K + 1` (capturing the zero-padding
step in Theorem 4.2 and Corollary 4.3; see `IsTruncatedCanonicalForm` for the unpadded
`1 ≤ k ≤ K` bound), and value `x = ∑_{k=1}^K a_k M_k`. -/
def IsCanonicalForm (x K : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
    (∀ k ∈ Finset.Icc 1 (K + 1), evalBasisSum (k - 1) a < mersenneNorm k) ∧
    (x : ℚ) = evalBasisSum K a
/-- Definitional unfolding of `IsCanonicalForm`. -/
theorem isCanonicalForm_def (x K : ℕ) (a : ℕ → ℕ) :
    IsCanonicalForm x K a = ((∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      (∀ k ∈ Finset.Icc 1 (K + 1), evalBasisSum (k - 1) a < mersenneNorm k) ∧
      (x : ℚ) = evalBasisSum K a) := by rfl
/-- Logical equivalence unfolding `IsCanonicalForm`. -/
@[simp, grind =] theorem isCanonicalForm_iff {x K : ℕ} {a : ℕ → ℕ} :
    IsCanonicalForm x K a ↔ (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      (∀ k ∈ Finset.Icc 1 (K + 1), evalBasisSum (k - 1) a < mersenneNorm k) ∧
      (x : ℚ) = evalBasisSum K a := by rfl
/-- Every digit of `IsCanonicalForm x K a` on `1 ≤ k ≤ K` satisfies `a k ≤ 2`. -/
theorem IsCanonicalForm.digit_le_two {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) {k : ℕ} (hk : k ∈ Finset.Icc 1 K) : a k ≤ 2 := h.1 k hk
/-- Every prefix of `IsCanonicalForm x K a` up to `k - 1` (`1 ≤ k ≤ K + 1`) is strictly less than
`mersenneNorm k`. -/
theorem IsCanonicalForm.prefix_lt {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    evalBasisSum (k - 1) a < mersenneNorm k := h.2.1 k hk
/-- Evaluation equality `(x : ℚ) = evalBasisSum K a` for a canonical form. -/
theorem IsCanonicalForm.eval_eq {x K : ℕ} {a : ℕ → ℕ} (h : IsCanonicalForm x K a) :
    (x : ℚ) = evalBasisSum K a := h.2.2
/-- Total value bound `(x : ℚ) < mersenneNorm (K + 1)` for a canonical form of length `K`. -/
theorem IsCanonicalForm.lt_mersenneNorm_succ {x K : ℕ} {a : ℕ → ℕ} (h : IsCanonicalForm x K a) :
    (x : ℚ) < mersenneNorm (K + 1) := by
  rw [h.eval_eq]; simpa using h.prefix_lt (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- Congruence of `IsCanonicalForm` when digit sequences agree on `1 ≤ k ≤ K`. -/
theorem IsCanonicalForm.congr {x K : ℕ} {a a' : ℕ → ℕ}
    (h : IsCanonicalForm x K a) (heq : ∀ k ∈ Finset.Icc 1 K, a k = a' k) :
    IsCanonicalForm x K a' := by
  refine ⟨fun k hk ↦ heq k hk ▸ h.digit_le_two hk, fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hk
    rw [← evalBasisSum_congr fun j hj ↦ heq j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (by omega)⟩)]
    exact h.prefix_lt (Finset.mem_Icc.mpr hk)
  · rw [← evalBasisSum_congr heq]; exact h.eval_eq

/-- Padding a canonical form of length `K` with trailing zeros up to `N ≥ K` preserves
canonicity. -/
theorem IsCanonicalForm.pad_zeros {x K N : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) (hKN : K ≤ N) (hz : ∀ k, K < k → k ≤ N → a k = 0) :
    IsCanonicalForm x N a := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hk
    by_cases hkK : k ≤ K
    · exact h.digit_le_two (Finset.mem_Icc.mpr ⟨hk.1, hkK⟩)
    · simp [hz k (by omega) hk.2]
  · rw [Finset.mem_Icc] at hk
    by_cases hkK : k ≤ K + 1
    · exact h.prefix_lt (Finset.mem_Icc.mpr ⟨hk.1, hkK⟩)
    · rw [evalBasisSum_eq_of_forall_gt_zero (by omega) fun j hj1 hj2 ↦ hz j hj1 (by omega)]
      exact lt_trans (by simpa using h.prefix_lt (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (strictMono_mersenneNorm (by omega))
  · rw [evalBasisSum_eq_of_forall_gt_zero hKN hz]; exact h.eval_eq

/-- Dropping trailing zeros from a canonical form of length `N` down to `K ≤ N` preserves
canonicity. -/
theorem IsCanonicalForm.unpad_zeros {x K N : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x N a) (hKN : K ≤ N) (hz : ∀ k, K < k → k ≤ N → a k = 0) :
    IsCanonicalForm x K a := by
  refine ⟨fun k hk ↦ h.digit_le_two (Finset.Icc_subset_Icc_right hKN hk),
    fun k hk ↦ h.prefix_lt (Finset.Icc_subset_Icc_right (by omega) hk), ?_⟩
  rw [← evalBasisSum_eq_of_forall_gt_zero hKN hz]; exact h.eval_eq

/-- Empty representation of `x = 0` at length `K = 0` is always canonical. -/
theorem isCanonicalForm_zero (a : ℕ → ℕ) : IsCanonicalForm 0 0 a := by
  refine ⟨by simp, fun k hk ↦ ?_, by simp⟩
  obtain rfl : k = 1 := by rw [Finset.mem_Icc] at hk; omega
  simp

/-- Infinite-sequence presentation of a canonical digit sequence: `a 0 = 0`, eventual vanishing,
digits bounded by `2`, and `evalBasisSum (k - 1) a < mersenneNorm k` for all `k ≥ 1`. -/
def IsCanonicalSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ (∃ K, ∀ k > K, a k = 0) ∧ (∀ k, a k ≤ 2) ∧
    ∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k
/-- Definitional unfolding of `IsCanonicalSeq`. -/
theorem isCanonicalSeq_def (a : ℕ → ℕ) :
    IsCanonicalSeq a = (a 0 = 0 ∧ (∃ K, ∀ k > K, a k = 0) ∧ (∀ k, a k ≤ 2) ∧
      ∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k) := by rfl
/-- Logical equivalence unfolding `IsCanonicalSeq`. -/
theorem isCanonicalSeq_iff {a : ℕ → ℕ} :
    IsCanonicalSeq a ↔ a 0 = 0 ∧ (∃ K, ∀ k > K, a k = 0) ∧ (∀ k, a k ≤ 2) ∧
      ∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k := by rfl

/-- Equivalence between `IsCanonicalForm x K a` and `IsCanonicalSeq a` when `a 0 = 0` and `a`
vanishes strictly above `K`. -/
theorem isCanonicalForm_iff_isCanonicalSeq {x K : ℕ} {a : ℕ → ℕ}
    (ha0 : a 0 = 0) (haK : ∀ k > K, a k = 0) :
    IsCanonicalForm x K a ↔ IsCanonicalSeq a ∧ (x : ℚ) = evalBasisSum K a := by
  refine ⟨fun h ↦ ⟨⟨ha0, ⟨K, haK⟩, fun k ↦ ?_, fun k hk ↦ ?_⟩, h.eval_eq⟩,
    fun ⟨⟨_, _, hdig, hpre⟩, heval⟩ ↦
      ⟨fun k _ ↦ hdig k, fun k hk ↦ hpre k (Finset.mem_Icc.mp hk).1, heval⟩⟩
  · by_cases hk0 : k = 0
    · simp [hk0, ha0]
    · by_cases hkK : k ≤ K
      · exact h.digit_le_two (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
      · simp [haK k (by omega)]
  · by_cases hkK : k ≤ K + 1
    · exact h.prefix_lt (Finset.mem_Icc.mpr ⟨hk, hkK⟩)
    · rw [evalBasisSum_eq_of_forall_gt_zero (by omega) fun j hj _ ↦ haK j hj]
      exact lt_trans (by simpa using h.prefix_lt (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (strictMono_mersenneNorm (by omega))

/-- Canonical form of `x : ℕ` represented as a finitely supported function `a : ℕ →₀ ℕ`. -/
def IsCanonicalFinsupp (x : ℕ) (a : ℕ →₀ ℕ) : Prop :=
  a 0 = 0 ∧ (∀ k, a k ≤ 2) ∧ (∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k) ∧
    (x : ℚ) = evalFinsupp a
/-- Definitional unfolding of `IsCanonicalFinsupp`. -/
theorem isCanonicalFinsupp_def (x : ℕ) (a : ℕ →₀ ℕ) :
    IsCanonicalFinsupp x a = (a 0 = 0 ∧ (∀ k, a k ≤ 2) ∧
      (∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k) ∧ (x : ℚ) = evalFinsupp a) := by rfl
/-- Logical equivalence unfolding `IsCanonicalFinsupp`. -/
@[simp, grind =] theorem isCanonicalFinsupp_iff {x : ℕ} {a : ℕ →₀ ℕ} :
    IsCanonicalFinsupp x a ↔ a 0 = 0 ∧ (∀ k, a k ≤ 2) ∧
      (∀ k, 1 ≤ k → evalBasisSum (k - 1) a < mersenneNorm k) ∧ (x : ℚ) = evalFinsupp a := by rfl

/-- Bridge between `IsCanonicalFinsupp` and `IsCanonicalSeq`. -/
theorem isCanonicalFinsupp_iff_isCanonicalSeq (x : ℕ) (a : ℕ →₀ ℕ) :
    IsCanonicalFinsupp x a ↔ IsCanonicalSeq a ∧ (x : ℚ) = evalFinsupp a := by
  have hfin : ∃ K, ∀ k > K, a k = 0 := ⟨a.support.sup id, fun k hk ↦ by
    by_contra hne
    have hle : k ≤ a.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    omega⟩
  exact ⟨fun ⟨ha0, hdig, hpre, heval⟩ ↦ ⟨⟨ha0, hfin, hdig, hpre⟩, heval⟩,
    fun ⟨⟨ha0, _, hdig, hpre⟩, heval⟩ ↦ ⟨ha0, hdig, hpre, heval⟩⟩

/-- Bridge between `IsCanonicalFinsupp` and `IsCanonicalForm` for any support bound `K`. -/
theorem isCanonicalFinsupp_iff_isCanonicalForm {x K : ℕ} {a : ℕ →₀ ℕ}
    (hsupp : ∀ k ∈ a.support, k ≤ K) :
    IsCanonicalFinsupp x a ↔ a 0 = 0 ∧ IsCanonicalForm x K a := by
  have haK : ∀ k > K, a k = 0 := fun k hk ↦ by
    by_contra hne; exact absurd (hsupp k (Finsupp.mem_support_iff.mpr hne)) (by omega)
  rw [isCanonicalFinsupp_iff_isCanonicalSeq, evalFinsupp_eq_evalBasisSum hsupp]
  exact ⟨fun ⟨hseq, heval⟩ ↦ ⟨hseq.1, (isCanonicalForm_iff_isCanonicalSeq hseq.1 haK).mpr
    ⟨hseq, heval⟩⟩, fun ⟨ha0, hform⟩ ↦ (isCanonicalForm_iff_isCanonicalSeq ha0 haK).mp hform⟩

/-- Viewing `IsCanonicalFinsupp x a` as `IsCanonicalForm x K a` whenever `a.support` lies in
`{0, …, K}`. -/
theorem IsCanonicalFinsupp.to_isCanonicalForm {x K : ℕ} {a : ℕ →₀ ℕ}
    (h : IsCanonicalFinsupp x a) (hsupp : ∀ k ∈ a.support, k ≤ K) :
    IsCanonicalForm x K a := ((isCanonicalFinsupp_iff_isCanonicalForm hsupp).mp h).2

/-- Canonical `Finsupp` packaging of digits `a_1, …, a_K`, vanishing at `0` and above `K`. -/
noncomputable def finsuppOfBasis (K : ℕ) (a : ℕ → ℕ) : ℕ →₀ ℕ :=
  ∑ k ∈ Finset.Icc 1 K, Finsupp.single k (a k)
/-- Definitional unfolding of `finsuppOfBasis`. -/
theorem finsuppOfBasis_def (K : ℕ) (a : ℕ → ℕ) :
    finsuppOfBasis K a = ∑ k ∈ Finset.Icc 1 K, Finsupp.single k (a k) := by rfl

/-- Pointwise evaluation of `finsuppOfBasis K a`. -/
@[simp, grind =] theorem finsuppOfBasis_apply (K : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    finsuppOfBasis K a j = if j ∈ Finset.Icc 1 K then a j else 0 := by
  induction K with
  | zero => simp [finsuppOfBasis]
  | succ m ih =>
    unfold finsuppOfBasis at ih ⊢
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
      Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hj : j = m + 1
    · subst hj
      have hnot : m + 1 ∉ Finset.Icc 1 m := by rw [Finset.mem_Icc]; omega
      have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      simp [hnot, hmem]
    · have heq : (j ∈ Finset.Icc 1 m) ↔ (j ∈ Finset.Icc 1 (m + 1)) := by
        simp only [Finset.mem_Icc]; omega
      simp [Ne.symm hj, heq]

/-- Support bound for `finsuppOfBasis K a`. -/
theorem finsuppOfBasis_support_le {K : ℕ} {a : ℕ → ℕ} {k : ℕ}
    (hk : k ∈ (finsuppOfBasis K a).support) : k ≤ K := by
  rw [Finsupp.mem_support_iff, finsuppOfBasis_apply] at hk
  by_cases hmem : k ∈ Finset.Icc 1 K
  · exact (Finset.mem_Icc.mp hmem).2
  · simp [hmem] at hk

/-- Evaluation of `finsuppOfBasis K a` coincides with `evalBasisSum K a`. -/
@[simp, grind =] theorem evalFinsupp_finsuppOfBasis (K : ℕ) (a : ℕ → ℕ) :
    evalFinsupp (finsuppOfBasis K a) = evalBasisSum K a := by
  rw [evalFinsupp_eq_evalBasisSum (fun _ hk ↦ finsuppOfBasis_support_le hk)]
  exact evalBasisSum_congr fun k hk ↦ by simp [hk]

/-- Packaging any `IsCanonicalForm x K a` into `IsCanonicalFinsupp x (finsuppOfBasis K a)`. -/
theorem IsCanonicalForm.isCanonicalFinsupp_finsuppOfBasis {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) : IsCanonicalFinsupp x (finsuppOfBasis K a) := by
  rw [isCanonicalFinsupp_iff_isCanonicalForm (fun _ hk ↦ finsuppOfBasis_support_le hk)]
  exact ⟨by simp, h.congr fun k hk ↦ by simp [hk]⟩

/-- Literal unpadded variant of Definition 3.3 (`dyachenko_norm_mersenn_eng.tex:166-170`, Eq. (15)),
checking `evalBasisSum (k - 1) a < M_k` only for `1 ≤ k ≤ K` (omitting `k = K + 1`). -/
def IsTruncatedCanonicalForm (x K : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
    (∀ k ∈ Finset.Icc 1 K, evalBasisSum (k - 1) a < mersenneNorm k) ∧
    (x : ℚ) = evalBasisSum K a
/-- Definitional unfolding of `IsTruncatedCanonicalForm`. -/
theorem isTruncatedCanonicalForm_def (x K : ℕ) (a : ℕ → ℕ) :
    IsTruncatedCanonicalForm x K a = ((∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      (∀ k ∈ Finset.Icc 1 K, evalBasisSum (k - 1) a < mersenneNorm k) ∧
      (x : ℚ) = evalBasisSum K a) := by rfl
/-- Logical equivalence unfolding `IsTruncatedCanonicalForm`. -/
@[simp, grind =] theorem isTruncatedCanonicalForm_iff {x K : ℕ} {a : ℕ → ℕ} :
    IsTruncatedCanonicalForm x K a ↔ (∀ k ∈ Finset.Icc 1 K, a k ≤ 2) ∧
      (∀ k ∈ Finset.Icc 1 K, evalBasisSum (k - 1) a < mersenneNorm k) ∧
      (x : ℚ) = evalBasisSum K a := by rfl

/-- Every `IsCanonicalForm x K a` satisfies `IsTruncatedCanonicalForm x K a`. -/
theorem IsCanonicalForm.to_isTruncatedCanonicalForm {x K : ℕ} {a : ℕ → ℕ}
    (h : IsCanonicalForm x K a) : IsTruncatedCanonicalForm x K a :=
  ⟨h.1, fun _ hk ↦ h.prefix_lt (Finset.Icc_subset_Icc_right (Nat.le_succ K) hk), h.2.2⟩

/-- `IsCanonicalForm x K a` is equivalent to `IsTruncatedCanonicalForm x K a` together with the top
capacity bound `(x : ℚ) < mersenneNorm (K + 1)`. -/
theorem isCanonicalForm_iff_isTruncatedCanonicalForm_and_lt {x K : ℕ} {a : ℕ → ℕ} :
    IsCanonicalForm x K a ↔
      IsTruncatedCanonicalForm x K a ∧ (x : ℚ) < mersenneNorm (K + 1) := by
  refine ⟨fun h ↦ ⟨h.to_isTruncatedCanonicalForm, h.lt_mersenneNorm_succ⟩, ?_⟩
  rintro ⟨⟨hdig, hpre, heval⟩, hlt⟩
  refine ⟨hdig, fun k hk ↦ ?_, heval⟩
  rw [Finset.mem_Icc] at hk
  by_cases hkK : k ≤ K
  · exact hpre k (Finset.mem_Icc.mpr ⟨hk.1, hkK⟩)
  · obtain rfl : k = K + 1 := by omega
    simpa [← heval] using hlt

attribute [nolint defsWithUnderscore]
  mersenneNorm alternatingBitmask evalSignedSum IsSpectralForm spectralDiff spectralBit
  spectralCoeff spectralLen evalBasisSum evalFinsupp IsCanonicalForm IsCanonicalSeq
  IsCanonicalFinsupp finsuppOfBasis IsTruncatedCanonicalForm

end Papers.arxiv_2609_25091
