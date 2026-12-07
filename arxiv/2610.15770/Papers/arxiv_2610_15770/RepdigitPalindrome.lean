module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khady Faye, Bernadette Faye, "Tribonacci
   numbers that are palindromic concatenations of two distinct repdigits", arXiv:2610.15770,
   https://arxiv.org/abs/2610.15770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decimal Repdigits and Palindromic Concatenations of Two Distinct Repdigits

This module formalizes decimal repunits, repdigits, and positive integers whose base-$10$ expansion
is a palindromic concatenation of two distinct repdigits
$$\overline{\underbrace{d_1\cdots d_1}_{\ell}\ \underbrace{d_2\cdots d_2}_{m}\
  \underbrace{d_1\cdots d_1}_{\ell}}$$
with $1 \le d_1 \le 9$, $0 \le d_2 \le 9$, $d_1 \ne d_2$, and $\ell, m \ge 1$, together with the
associated algebraic Diophantine identities, digit-length bounds, auxiliary multiplier $M(\ell)$,
and linear-time decidability predicate used in the finite verification step of `arXiv:2610.15770v1`.

## Main declarations

- `Papers.arxiv_2610_15770.repunit`, `Papers.arxiv_2610_15770.nine_mul_repunit`,
  `Papers.arxiv_2610_15770.ofDigits_replicate_eq_mul_repunit`,
  `Papers.arxiv_2610_15770.IsRepdigit`, `Papers.arxiv_2610_15770.isRepdigit_iff_digits`,
  `Papers.arxiv_2610_15770.IsRepdigit.isPalindromicInBase`: decimal repunits $R_j = (10^j - 1)/9$
  and base-$10$ repdigits.
- `Papers.arxiv_2610_15770.palindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.IsPalindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.digits_palindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.isPalindromicRepdigitConcat_iff_exists_eq`,
  `Papers.arxiv_2610_15770.isPalindromicOfDigitsLen_palindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.IsPalindromicRepdigitConcat.isPalindromicInBase`: equivalence between
  the decimal digit-block condition and the closed algebraic form
  $d_1 R_\ell (10^{\ell+m} + 1) + d_2 R_m 10^\ell$, bridged to `IsPalindromicOfDigitsLen` and
  `IsPalindromicInBase`.
- `Papers.arxiv_2610_15770.ten_pow_le_palindromicRepdigitConcat`,
  `Papers.arxiv_2610_15770.palindromicRepdigitConcat_lt_ten_pow`,
  `Papers.arxiv_2610_15770.nine_mul_palindromicRepdigitConcat_add_eq`: exact $(2\ell + m)$-digit
  size bounds and the multiplied integer identity
  $9X + d_1 = d_1 \cdot 10^{2\ell+m} + (d_2 - d_1) \cdot 10^{\ell+m} + (d_1 - d_2) \cdot 10^\ell$.
- `Papers.arxiv_2610_15770.tribonacciM`,
  `Papers.arxiv_2610_15770.nine_mul_sub_add_eq_ten_pow_mul_tribonacciM`,
  `Papers.arxiv_2610_15770.tribonacciM_eq_mul_sub_one_add`,
  `Papers.arxiv_2610_15770.ten_pow_sub_one_le_tribonacciM`,
  `Papers.arxiv_2610_15770.half_ten_pow_le_tribonacciM`,
  `Papers.arxiv_2610_15770.tribonacciM_pos`,
  `Papers.arxiv_2610_15770.tribonacciM_le_ten_pow_succ`: the auxiliary integer
  $M(\ell) = d_1 \cdot 10^\ell + d_2 - d_1$, its factored Diophantine identity, and upper/lower
  estimates.
- `Papers.arxiv_2610_15770.isPalindromicRepdigitConcatBool`,
  `Papers.arxiv_2610_15770.isPalindromicRepdigitConcatBool_eq_true_iff`,
  `Papers.arxiv_2610_15770.instDecidablePredIsPalindromicRepdigitConcat`: computable boolean
  recognizer, `DecidablePred` instance, and Padovan/non-vacuity benchmarks (`151`, `616`, `0`,
  `111`, `149`).

## Source correspondence

- Section 1, Introduction (Eq. (1), repdigits and Padovan examples $151, 616$).
- Section 3.1 (Eqs. (8)–(9), digit-count inequalities in Lemma 3.1, and Lemma 3.3 / Eq. (15)).
- Section 3.3 (decidable finite-range verification setup).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_15770

/-! ### Base-`b` Palindromes -/

/-- A positive natural number `N` is a palindrome in base `b` (`2 ≤ b`) if its canonical base-`b`
digit list is a palindrome. -/
def IsPalindromicInBase (b N : ℕ) : Prop :=
  2 ≤ b ∧ 0 < N ∧ (Nat.digits b N).Palindrome

/-- Unfolding characterization of `IsPalindromicInBase`. -/
theorem isPalindromicInBase_iff {b N : ℕ} :
    IsPalindromicInBase b N ↔ 2 ≤ b ∧ 0 < N ∧ (Nat.digits b N).Palindrome :=
  Iff.rfl

/-- A positive natural number `N` is a base-`b` palindrome of exact digit length `k`. -/
def IsPalindromicOfDigitsLen (b k N : ℕ) : Prop :=
  IsPalindromicInBase b N ∧ (Nat.digits b N).length = k

/-- Unfolding characterization of `IsPalindromicOfDigitsLen`. -/
theorem isPalindromicOfDigitsLen_iff {b k N : ℕ} :
    IsPalindromicOfDigitsLen b k N ↔ IsPalindromicInBase b N ∧ (Nat.digits b N).length = k :=
  Iff.rfl

/-- A base-`b` palindrome of exact digit length `k` is in particular a base-`b` palindrome. -/
theorem IsPalindromicOfDigitsLen.isPalindromicInBase {b k N : ℕ}
    (h : IsPalindromicOfDigitsLen b k N) : IsPalindromicInBase b N :=
  h.1

private lemma ofDigits_replicate_one (b j : ℕ) (hb : 2 ≤ b) :
    (b - 1) * Nat.ofDigits b (List.replicate j 1) + 1 = b ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ']
    set c := b - 1
    have hbc : b = c + 1 := by omega
    calc
      c * (1 + b * Nat.ofDigits b (List.replicate k 1)) + 1
          = b * (c * Nat.ofDigits b (List.replicate k 1) + 1) := by
            rw [hbc]
            ring
      _ = b * b ^ k := by rw [ih]

/-! ### Decimal Repunits and Repdigits -/

/-- The $j$-th decimal repunit $R_j = (10^j - 1) / 9$, whose base-$10$ expansion consists of $j$
ones. -/
@[expose] def repunit (j : ℕ) : ℕ :=
  (10 ^ j - 1) / 9

/-- Definitional unfolding of `repunit`. -/
theorem repunit_def (j : ℕ) : repunit j = (10 ^ j - 1) / 9 :=
  rfl

/-- The zeroth decimal repunit is `0`. -/
@[simp, grind =]
theorem repunit_zero : repunit 0 = 0 :=
  rfl

/-- The first decimal repunit is `1`. -/
@[simp, grind =]
theorem repunit_one : repunit 1 = 1 :=
  rfl

/-- Exact algebraic identity `9 * repunit j = 10 ^ j - 1` without remainder. -/
theorem nine_mul_repunit (j : ℕ) : 9 * repunit j = 10 ^ j - 1 := by
  have hgeom := ofDigits_replicate_one 10 j (by decide)
  rw [repunit_def]
  omega

/-- Exact power-of-ten identity `9 * repunit j + 1 = 10 ^ j`. -/
theorem nine_mul_repunit_add_one (j : ℕ) : 9 * repunit j + 1 = 10 ^ j := by
  have hgeom := ofDigits_replicate_one 10 j (by decide)
  rw [repunit_def]
  omega

/-- Every decimal repunit of length `j ≥ 1` is strictly positive. -/
theorem repunit_pos {j : ℕ} (hj : 1 ≤ j) : 0 < repunit j := by
  have hpow : 10 ^ 1 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) hj
  have hnine := nine_mul_repunit_add_one j
  omega

/-- Evaluating `j` copies of digit `d` in base `10` yields `d * repunit j`. -/
theorem ofDigits_replicate_eq_mul_repunit (d j : ℕ) :
    Nat.ofDigits 10 (List.replicate j d) = d * repunit j := by
  have hrep1 : Nat.ofDigits 10 (List.replicate j 1) = repunit j := by
    have hgeom := ofDigits_replicate_one 10 j (by decide)
    have hnine := nine_mul_repunit_add_one j
    omega
  calc
    Nat.ofDigits 10 (List.replicate j d)
        = Nat.ofDigits 10 ((List.replicate j 1).map (d * ·)) := by
            rw [List.map_replicate, mul_one]
    _ = d * Nat.ofDigits 10 (List.replicate j 1) := (Nat.mul_ofDigits d).symm
    _ = d * repunit j := by rw [hrep1]

/-- Base-`10` digit list of a repdigit `d * repunit j` for `1 ≤ d ≤ 9` and `1 ≤ j`. -/
theorem digits_mul_repunit {d j : ℕ} (hd_ge : 1 ≤ d) (hd_le : d ≤ 9) (hj : 1 ≤ j) :
    Nat.digits 10 (d * repunit j) = List.replicate j d := by
  have hpos : 0 < d * repunit j := Nat.mul_pos hd_ge (repunit_pos hj)
  rw [← ofDigits_replicate_eq_mul_repunit d j]
  refine Nat.digits_ofDigits 10 (by decide) (List.replicate j d) ?_ ?_
  · intro x hx
    rw [List.mem_replicate] at hx
    omega
  · intro hne
    rw [List.getLast_replicate hne]
    exact (Nat.pos_of_mul_pos_right hpos).ne'

/-- A positive natural number `N` is a decimal *repdigit* if `N = d * repunit j` for some digit
`1 ≤ d ≤ 9` and block length `1 ≤ j`. -/
def IsRepdigit (N : ℕ) : Prop :=
  ∃ d j : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ j ∧ N = d * repunit j

/-- Definitional equality for `IsRepdigit`. -/
theorem isRepdigit_def (N : ℕ) :
    IsRepdigit N = (∃ d j : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ j ∧ N = d * repunit j) := by
  rfl

/-- Unfolding characterization of `IsRepdigit`. -/
@[simp, grind =]
theorem isRepdigit_iff {N : ℕ} :
    IsRepdigit N ↔ ∃ d j : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ j ∧ N = d * repunit j :=
  Iff.rfl

/-- Equivalence between the algebraic definition of a decimal repdigit and having a constant
base-`10` digit list `List.replicate j d`. -/
theorem isRepdigit_iff_digits {N : ℕ} :
    IsRepdigit N ↔ ∃ d j : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ j ∧ Nat.digits 10 N = List.replicate j d := by
  constructor
  · rintro ⟨d, j, hd_ge, hd_le, hj, rfl⟩
    exact ⟨d, j, hd_ge, hd_le, hj, digits_mul_repunit hd_ge hd_le hj⟩
  · rintro ⟨d, j, hd_ge, hd_le, hj, hdig⟩
    refine ⟨d, j, hd_ge, hd_le, hj, ?_⟩
    calc
      N = Nat.ofDigits 10 (Nat.digits 10 N) := (Nat.ofDigits_digits 10 N).symm
      _ = Nat.ofDigits 10 (List.replicate j d) := by rw [hdig]
      _ = d * repunit j := ofDigits_replicate_eq_mul_repunit d j

/-- Every decimal repdigit is strictly positive. -/
theorem IsRepdigit.pos {N : ℕ} (h : IsRepdigit N) : 0 < N := by
  rcases h with ⟨d, j, hd_ge, _, hj, rfl⟩
  exact Nat.mul_pos hd_ge (repunit_pos hj)

/-- Every decimal repdigit is a base-`10` palindrome. -/
theorem IsRepdigit.isPalindromicInBase {N : ℕ} (h : IsRepdigit N) :
    IsPalindromicInBase 10 N := by
  obtain ⟨d, j, _, _, _, hdig⟩ := isRepdigit_iff_digits.mp h
  refine isPalindromicInBase_iff.mpr ⟨by decide, h.pos, ?_⟩
  rw [hdig]
  exact List.Palindrome.of_reverse_eq List.reverse_replicate

/-- Positive benchmark: `44` is a decimal repdigit (`d = 4`, `j = 2`). -/
theorem isRepdigit_44 : IsRepdigit 44 :=
  ⟨4, 2, by decide, by decide, by decide, by decide⟩

/-- Negative benchmark: `24` is not a decimal repdigit. -/
theorem not_isRepdigit_24 : ¬ IsRepdigit 24 := by
  intro h
  obtain ⟨d, j, _, _, _, hdig⟩ := isRepdigit_iff_digits.mp h
  have h24 : Nat.digits 10 24 = [4, 2] := by decide
  rw [h24] at hdig
  have hj : j = 2 := by
    have hlen := congrArg List.length hdig
    simpa using hlen.symm
  rw [hj] at hdig
  change [4, 2] = [d, d] at hdig
  injection hdig with hd4 htail
  injection htail with hd2 _
  omega

/-! ### Palindromic Concatenation of Two Distinct Repdigits -/

/-- The closed algebraic value `d₁ * repunit ℓ * (10 ^ (ℓ + m) + 1) + d₂ * repunit m * 10 ^ ℓ` of
a decimal block concatenation of `ℓ` copies of `d₁`, `m` copies of `d₂`, and `ℓ` copies of `d₁`. -/
@[expose] def palindromicRepdigitConcat (d₁ d₂ ℓ m : ℕ) : ℕ :=
  d₁ * repunit ℓ * (10 ^ (ℓ + m) + 1) + d₂ * repunit m * 10 ^ ℓ

/-- Definitional unfolding of `palindromicRepdigitConcat`. -/
theorem palindromicRepdigitConcat_def (d₁ d₂ ℓ m : ℕ) :
    palindromicRepdigitConcat d₁ d₂ ℓ m =
      d₁ * repunit ℓ * (10 ^ (ℓ + m) + 1) + d₂ * repunit m * 10 ^ ℓ :=
  rfl

/-- Base-`10` evaluation of the three-block digit list equals `palindromicRepdigitConcat`. -/
theorem ofDigits_palindromicRepdigitConcat (d₁ d₂ ℓ m : ℕ) :
    Nat.ofDigits 10 (List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁) =
      palindromicRepdigitConcat d₁ d₂ ℓ m := by
  rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_append, List.length_replicate,
    List.length_replicate, ofDigits_replicate_eq_mul_repunit, ofDigits_replicate_eq_mul_repunit,
    palindromicRepdigitConcat_def]
  ring

/-- A positive integer `X` is a *palindromic concatenation of two distinct repdigits* if its
canonical base-`10` digit expansion consists of `ℓ ≥ 1` copies of `d₁`, `m ≥ 1` copies of `d₂`, and
`ℓ` copies of `d₁`, with `1 ≤ d₁ ≤ 9`, `0 ≤ d₂ ≤ 9`, and `d₁ ≠ d₂`. -/
def IsPalindromicRepdigitConcat (X : ℕ) : Prop :=
  ∃ d₁ d₂ ℓ m : ℕ,
    1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
      Nat.digits 10 X = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁

/-- Definitional equality for `IsPalindromicRepdigitConcat`. -/
theorem isPalindromicRepdigitConcat_def (X : ℕ) :
    IsPalindromicRepdigitConcat X =
      (∃ d₁ d₂ ℓ m : ℕ,
        1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
          Nat.digits 10 X = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁) := by
  rfl

/-- Unfolding characterization of `IsPalindromicRepdigitConcat`. -/
@[simp, grind =]
theorem isPalindromicRepdigitConcat_iff {X : ℕ} :
    IsPalindromicRepdigitConcat X ↔
      ∃ d₁ d₂ ℓ m : ℕ,
        1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
          Nat.digits 10 X = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ :=
  Iff.rfl

/-- Canonical base-`10` digits of `palindromicRepdigitConcat d₁ d₂ ℓ m` for valid digits and
nonempty block lengths `ℓ, m ≥ 1`. -/
theorem digits_palindromicRepdigitConcat {d₁ d₂ ℓ m : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ ℓ m) =
      List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
  have hn₁ : 0 < d₁ * repunit ℓ := Nat.mul_pos hd₁_ge (repunit_pos hℓ)
  have hdig₁ : Nat.digits 10 (d₁ * repunit ℓ) = List.replicate ℓ d₁ :=
    digits_mul_repunit hd₁_ge hd₁_le hℓ
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂_ge
  · have hval :
        palindromicRepdigitConcat d₁ 0 ℓ m =
          d₁ * repunit ℓ + 10 ^ ((Nat.digits 10 (d₁ * repunit ℓ)).length + m) * (d₁ * repunit ℓ) :=
      by
      rw [hdig₁, List.length_replicate, palindromicRepdigitConcat_def]
      ring
    rw [hval, ← Nat.digits_append_zeroes_append_digits (by decide) hn₁, hdig₁]
  · have hdig₂ : Nat.digits 10 (d₂ * repunit m) = List.replicate m d₂ :=
      digits_mul_repunit hd₂_ge hd₂_le hm
    have hstep1 :
        List.replicate ℓ d₁ ++ List.replicate m d₂ =
          Nat.digits 10 (d₁ * repunit ℓ + 10 ^ ℓ * (d₂ * repunit m)) := by
      rw [← hdig₁, ← hdig₂, Nat.digits_append_digits (by decide), hdig₁, List.length_replicate]
    rw [hstep1, ← hdig₁, Nat.digits_append_digits (by decide), ← hstep1, List.length_append,
      List.length_replicate, List.length_replicate]
    congr 1
    rw [palindromicRepdigitConcat_def]
    ring

/-- Equivalence between the base-`10` digit-block definition of `IsPalindromicRepdigitConcat` and
the closed algebraic equation `X = palindromicRepdigitConcat d₁ d₂ ℓ m`. -/
theorem isPalindromicRepdigitConcat_iff_exists_eq {X : ℕ} :
    IsPalindromicRepdigitConcat X ↔
      ∃ d₁ d₂ ℓ m : ℕ,
        1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
          X = palindromicRepdigitConcat d₁ d₂ ℓ m := by
  constructor
  · rintro ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hne, hℓ, hm, hdig⟩
    refine ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hne, hℓ, hm, ?_⟩
    calc
      X = Nat.ofDigits 10 (Nat.digits 10 X) := (Nat.ofDigits_digits 10 X).symm
      _ = Nat.ofDigits 10 (List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁) := by
            rw [hdig]
      _ = palindromicRepdigitConcat d₁ d₂ ℓ m := ofDigits_palindromicRepdigitConcat d₁ d₂ ℓ m
  · rintro ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hne, hℓ, hm, rfl⟩
    exact ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hne, hℓ, hm,
      digits_palindromicRepdigitConcat hd₁_ge hd₁_le hd₂_le hℓ hm⟩

/-- Every `palindromicRepdigitConcat d₁ d₂ ℓ m` with `1 ≤ d₁ ≤ 9`, `d₂ ≤ 9`, and `ℓ, m ≥ 1` is a
base-`10` palindrome of exact digit length `2 * ℓ + m`. -/
theorem isPalindromicOfDigitsLen_palindromicRepdigitConcat {d₁ d₂ ℓ m : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    IsPalindromicOfDigitsLen 10 (2 * ℓ + m) (palindromicRepdigitConcat d₁ d₂ ℓ m) := by
  have hdig := digits_palindromicRepdigitConcat hd₁_ge hd₁_le hd₂_le hℓ hm
  have hpos : 0 < palindromicRepdigitConcat d₁ d₂ ℓ m := by
    have hr : 0 < repunit ℓ := repunit_pos hℓ
    rw [palindromicRepdigitConcat_def]
    positivity
  have hpal : (Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ ℓ m)).Palindrome := by
    rw [hdig]
    refine List.Palindrome.of_reverse_eq ?_
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate, List.reverse_replicate,
      List.append_assoc]
  have hlen : (Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ ℓ m)).length = 2 * ℓ + m := by
    rw [hdig, List.length_append, List.length_append, List.length_replicate, List.length_replicate]
    omega
  exact isPalindromicOfDigitsLen_iff.mpr
    ⟨isPalindromicInBase_iff.mpr ⟨by decide, hpos, hpal⟩, hlen⟩

/-- Every palindromic concatenation of two distinct repdigits is a base-`10` palindrome. -/
theorem IsPalindromicRepdigitConcat.isPalindromicInBase {X : ℕ}
    (h : IsPalindromicRepdigitConcat X) : IsPalindromicInBase 10 X := by
  obtain ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, _, hℓ, hm, rfl⟩ :=
    isPalindromicRepdigitConcat_iff_exists_eq.mp h
  exact (isPalindromicOfDigitsLen_palindromicRepdigitConcat
    hd₁_ge hd₁_le hd₂_le hℓ hm).isPalindromicInBase

/-- Lower power-of-ten bound `10 ^ (2 * ℓ + m - 1) ≤ palindromicRepdigitConcat d₁ d₂ ℓ m` for
`1 ≤ d₁` and `ℓ, m ≥ 1`. -/
theorem ten_pow_le_palindromicRepdigitConcat {d₁ d₂ ℓ m : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    10 ^ (2 * ℓ + m - 1) ≤ palindromicRepdigitConcat d₁ d₂ ℓ m := by
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hrep : 10 ^ ℓ' ≤ repunit (ℓ' + 1) := by
    have hnine := nine_mul_repunit_add_one (ℓ' + 1)
    rw [pow_succ'] at hnine
    omega
  have hd_rep : 10 ^ ℓ' ≤ d₁ * repunit (ℓ' + 1) :=
    le_trans hrep (Nat.le_mul_of_pos_left _ hd₁_ge)
  have hexp : 2 * (ℓ' + 1) + (m' + 1) - 1 = ℓ' + (ℓ' + 1 + (m' + 1)) := by omega
  rw [hexp, pow_add, palindromicRepdigitConcat_def]
  calc
    10 ^ ℓ' * 10 ^ (ℓ' + 1 + (m' + 1))
        ≤ d₁ * repunit (ℓ' + 1) * 10 ^ (ℓ' + 1 + (m' + 1)) :=
          Nat.mul_le_mul_right _ hd_rep
    _ ≤ d₁ * repunit (ℓ' + 1) * (10 ^ (ℓ' + 1 + (m' + 1)) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ d₁ * repunit (ℓ' + 1) * (10 ^ (ℓ' + 1 + (m' + 1)) + 1) +
          d₂ * repunit (m' + 1) * 10 ^ (ℓ' + 1) :=
          Nat.le_add_right _ _

/-- Sharp absolute lower bound `101 ≤ palindromicRepdigitConcat d₁ d₂ ℓ m` for `1 ≤ d₁` and
`ℓ, m ≥ 1` (attained at `(d₁, d₂, ℓ, m) = (1, 0, 1, 1)`). -/
theorem one_hundred_one_le_palindromicRepdigitConcat {d₁ d₂ ℓ m : ℕ}
    (hd₁_ge : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    101 ≤ palindromicRepdigitConcat d₁ d₂ ℓ m := by
  have hr : 1 ≤ repunit ℓ := repunit_pos hℓ
  have hpow : 10 ^ 2 ≤ 10 ^ (ℓ + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdr : 1 ≤ d₁ * repunit ℓ := Nat.mul_le_mul hd₁_ge hr
  rw [palindromicRepdigitConcat_def]
  calc
    101 = 1 * (10 ^ 2 + 1) := by decide
    _ ≤ d₁ * repunit ℓ * (10 ^ (ℓ + m) + 1) := Nat.mul_le_mul hdr (by omega)
    _ ≤ d₁ * repunit ℓ * (10 ^ (ℓ + m) + 1) + d₂ * repunit m * 10 ^ ℓ := Nat.le_add_right _ _

/-- Every palindromic concatenation of two distinct repdigits is at least `101`. -/
theorem IsPalindromicRepdigitConcat.one_hundred_one_le {X : ℕ}
    (h : IsPalindromicRepdigitConcat X) : 101 ≤ X := by
  obtain ⟨d₁, d₂, ℓ, m, hd₁_ge, _, _, _, hℓ, hm, rfl⟩ :=
    isPalindromicRepdigitConcat_iff_exists_eq.mp h
  exact one_hundred_one_le_palindromicRepdigitConcat hd₁_ge hℓ hm

/-- Every palindromic concatenation of two distinct repdigits is strictly positive. -/
theorem IsPalindromicRepdigitConcat.pos {X : ℕ} (h : IsPalindromicRepdigitConcat X) : 0 < X :=
  lt_of_lt_of_le (by decide : 0 < 101) h.one_hundred_one_le

/-- Strict upper power-of-ten bound `palindromicRepdigitConcat d₁ d₂ ℓ m < 10 ^ (2 * ℓ + m)` for
digits `d₁, d₂ ≤ 9` and block lengths `ℓ, m ≥ 1`. -/
theorem palindromicRepdigitConcat_lt_ten_pow {d₁ d₂ ℓ m : ℕ}
    (hd₁_le : d₁ ≤ 9) (hd₂_le : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    palindromicRepdigitConcat d₁ d₂ ℓ m < 10 ^ (2 * ℓ + m) := by
  have hA : 10 ≤ 10 ^ ℓ :=
    le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hℓ)
  have hB : 10 ≤ 10 ^ m :=
    le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  have hd₁_rep : d₁ * repunit ℓ ≤ 10 ^ ℓ - 1 := by
    calc
      d₁ * repunit ℓ ≤ 9 * repunit ℓ := Nat.mul_le_mul_right _ hd₁_le
      _ = 10 ^ ℓ - 1 := nine_mul_repunit ℓ
  have hd₂_rep : d₂ * repunit m ≤ 10 ^ m - 1 := by
    calc
      d₂ * repunit m ≤ 9 * repunit m := Nat.mul_le_mul_right _ hd₂_le
      _ = 10 ^ m - 1 := nine_mul_repunit m
  set a : ℕ := 10 ^ ℓ - 1
  set b : ℕ := 10 ^ m - 1
  have ha : 10 ^ ℓ = a + 1 := by omega
  have hb : 10 ^ m = b + 1 := by omega
  have hexp1 : 10 ^ (ℓ + m) = (a + 1) * (b + 1) := by rw [pow_add, ha, hb]
  have hexp2 : 10 ^ (2 * ℓ + m) = (a + 1) * (a + 1) * (b + 1) := by
    rw [show 2 * ℓ + m = ℓ + ℓ + m by omega, pow_add, pow_add, ha, hb]
  rw [palindromicRepdigitConcat_def, hexp1, hexp2, ha]
  calc
    d₁ * repunit ℓ * ((a + 1) * (b + 1) + 1) + d₂ * repunit m * (a + 1)
        ≤ a * ((a + 1) * (b + 1) + 1) + b * (a + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hd₁_rep) (Nat.mul_le_mul_right _ hd₂_rep)
    _ < (a + 1) * (a + 1) * (b + 1) := by nlinarith

/-- Multiplied integer identity clearing the denominator `9` of the repunits:
`9 * X + d₁ = d₁ * 10 ^ (2 * ℓ + m) + (d₂ - d₁) * 10 ^ (ℓ + m) + (d₁ - d₂) * 10 ^ ℓ`. -/
theorem nine_mul_palindromicRepdigitConcat_add_eq (d₁ d₂ ℓ m : ℕ) :
    9 * (palindromicRepdigitConcat d₁ d₂ ℓ m : ℤ) + d₁ =
      (d₁ : ℤ) * 10 ^ (2 * ℓ + m) + ((d₂ : ℤ) - d₁) * 10 ^ (ℓ + m) + ((d₁ : ℤ) - d₂) * 10 ^ ℓ := by
  have hrℓ : (9 : ℤ) * repunit ℓ = 10 ^ ℓ - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (nine_mul_repunit_add_one ℓ)
    push_cast at h
    linarith
  have hrm : (9 : ℤ) * repunit m = 10 ^ m - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (nine_mul_repunit_add_one m)
    push_cast at h
    linarith
  rw [palindromicRepdigitConcat_def]
  push_cast
  calc
    9 * ((d₁ : ℤ) * repunit ℓ * (10 ^ (ℓ + m) + 1) + (d₂ : ℤ) * repunit m * 10 ^ ℓ) + d₁
        = (d₁ : ℤ) * ((9 : ℤ) * repunit ℓ) * (10 ^ ℓ * 10 ^ m + 1) +
            (d₂ : ℤ) * ((9 : ℤ) * repunit m) * 10 ^ ℓ + d₁ := by
          rw [pow_add]
          ring
    _ = (d₁ : ℤ) * (10 ^ ℓ - 1) * (10 ^ ℓ * 10 ^ m + 1) +
          (d₂ : ℤ) * (10 ^ m - 1) * 10 ^ ℓ + d₁ := by
          rw [hrℓ, hrm]
    _ = (d₁ : ℤ) * 10 ^ (2 * ℓ + m) + ((d₂ : ℤ) - d₁) * 10 ^ (ℓ + m) +
          ((d₁ : ℤ) - d₂) * 10 ^ ℓ := by
          rw [show 2 * ℓ + m = ℓ + ℓ + m by omega, pow_add, pow_add, pow_add]
          ring

/-- Corollary of `nine_mul_palindromicRepdigitConcat_add_eq` for any natural number `X` equal to
`palindromicRepdigitConcat d₁ d₂ ℓ m`. -/
theorem nine_mul_add_eq_of_eq_palindromicRepdigitConcat {X d₁ d₂ ℓ m : ℕ}
    (hX : X = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    9 * (X : ℤ) + d₁ =
      (d₁ : ℤ) * 10 ^ (2 * ℓ + m) + ((d₂ : ℤ) - d₁) * 10 ^ (ℓ + m) + ((d₁ : ℤ) - d₂) * 10 ^ ℓ := by
  rw [hX]
  exact nine_mul_palindromicRepdigitConcat_add_eq d₁ d₂ ℓ m

/-! ### Auxiliary Multiplier `tribonacciM` and Regrouped Diophantine Identity -/

/-- The auxiliary integer parameter `M(ℓ) = d₁ * 10 ^ ℓ + d₂ - d₁` isolating `10 ^ (ℓ + m)` in the
second linear form in logarithms. -/
@[expose] def tribonacciM (d₁ d₂ ℓ : ℕ) : ℤ :=
  (d₁ : ℤ) * 10 ^ ℓ + d₂ - d₁

/-- Definitional unfolding of `tribonacciM`. -/
theorem tribonacciM_def (d₁ d₂ ℓ : ℕ) :
    tribonacciM d₁ d₂ ℓ = (d₁ : ℤ) * 10 ^ ℓ + d₂ - d₁ :=
  rfl

/-- Regrouped Diophantine identity isolating the factor `10 ^ (ℓ + m)`:
`9 * X - (d₁ - d₂) * 10 ^ ℓ + d₁ = 10 ^ (ℓ + m) * tribonacciM d₁ d₂ ℓ`. -/
theorem nine_mul_sub_add_eq_ten_pow_mul_tribonacciM (d₁ d₂ ℓ m : ℕ) :
    9 * (palindromicRepdigitConcat d₁ d₂ ℓ m : ℤ) - ((d₁ : ℤ) - d₂) * 10 ^ ℓ + d₁ =
      10 ^ (ℓ + m) * tribonacciM d₁ d₂ ℓ := by
  have hexp : (10 : ℤ) ^ (2 * ℓ + m) = 10 ^ (ℓ + m) * 10 ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  calc
    9 * (palindromicRepdigitConcat d₁ d₂ ℓ m : ℤ) - ((d₁ : ℤ) - d₂) * 10 ^ ℓ + d₁
        = (9 * (palindromicRepdigitConcat d₁ d₂ ℓ m : ℤ) + d₁) - ((d₁ : ℤ) - d₂) * 10 ^ ℓ := by
            ring
    _ = ((d₁ : ℤ) * 10 ^ (2 * ℓ + m) + ((d₂ : ℤ) - d₁) * 10 ^ (ℓ + m) +
          ((d₁ : ℤ) - d₂) * 10 ^ ℓ) - ((d₁ : ℤ) - d₂) * 10 ^ ℓ := by
            rw [nine_mul_palindromicRepdigitConcat_add_eq]
    _ = 10 ^ (ℓ + m) * tribonacciM d₁ d₂ ℓ := by
            rw [hexp, tribonacciM_def]
            ring

/-- Corollary of `nine_mul_sub_add_eq_ten_pow_mul_tribonacciM` for any natural number `X` equal to
`palindromicRepdigitConcat d₁ d₂ ℓ m`. -/
theorem nine_mul_sub_add_eq_of_eq_palindromicRepdigitConcat {X d₁ d₂ ℓ m : ℕ}
    (hX : X = palindromicRepdigitConcat d₁ d₂ ℓ m) :
    9 * (X : ℤ) - ((d₁ : ℤ) - d₂) * 10 ^ ℓ + d₁ =
      10 ^ (ℓ + m) * tribonacciM d₁ d₂ ℓ := by
  rw [hX]
  exact nine_mul_sub_add_eq_ten_pow_mul_tribonacciM d₁ d₂ ℓ m

/-- Factored representation `tribonacciM d₁ d₂ ℓ = d₁ * (10 ^ ℓ - 1) + d₂`. -/
theorem tribonacciM_eq_mul_sub_one_add (d₁ d₂ ℓ : ℕ) :
    tribonacciM d₁ d₂ ℓ = (d₁ : ℤ) * (10 ^ ℓ - 1) + d₂ := by
  rw [tribonacciM_def]
  ring

/-- Lower bound `10 ^ ℓ - 1 ≤ tribonacciM d₁ d₂ ℓ` whenever `1 ≤ d₁`. -/
theorem ten_pow_sub_one_le_tribonacciM {d₁ d₂ ℓ : ℕ} (hd₁ : 1 ≤ d₁) :
    (10 : ℤ) ^ ℓ - 1 ≤ tribonacciM d₁ d₂ ℓ := by
  rw [tribonacciM_eq_mul_sub_one_add]
  have hpow : (1 : ℤ) ≤ 10 ^ ℓ := one_le_pow₀ (by norm_num)
  have hd₁' : (1 : ℤ) ≤ d₁ := by exact_mod_cast hd₁
  have hd₂' : (0 : ℤ) ≤ d₂ := Nat.cast_nonneg d₂
  nlinarith

/-- Real lower bound `(10 : ℝ) ^ ℓ / 2 ≤ tribonacciM d₁ d₂ ℓ` for `1 ≤ d₁` and `1 ≤ ℓ`. -/
theorem half_ten_pow_le_tribonacciM {d₁ d₂ ℓ : ℕ} (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) :
    (10 : ℝ) ^ ℓ / 2 ≤ (tribonacciM d₁ d₂ ℓ : ℝ) := by
  have hpow : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
    exact_mod_cast le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hℓ)
  have hsub : (10 : ℝ) ^ ℓ - 1 ≤ (tribonacciM d₁ d₂ ℓ : ℝ) := by
    exact_mod_cast ten_pow_sub_one_le_tribonacciM (d₂ := d₂) hd₁
  linarith

/-- Strict positivity `0 < tribonacciM d₁ d₂ ℓ` for `1 ≤ d₁` and `1 ≤ ℓ`. -/
theorem tribonacciM_pos {d₁ d₂ ℓ : ℕ} (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) :
    0 < tribonacciM d₁ d₂ ℓ := by
  have hpow : (10 : ℤ) ≤ 10 ^ ℓ := by
    exact_mod_cast le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hℓ)
  have hsub := ten_pow_sub_one_le_tribonacciM (d₂ := d₂) (ℓ := ℓ) hd₁
  linarith

/-- Upper bound `tribonacciM d₁ d₂ ℓ ≤ 10 ^ (ℓ + 1)` for `d₁, d₂ ≤ 9` and `1 ≤ ℓ`. -/
theorem tribonacciM_le_ten_pow_succ {d₁ d₂ ℓ : ℕ} (hd₁ : d₁ ≤ 9) (hd₂ : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) :
    tribonacciM d₁ d₂ ℓ ≤ 10 ^ (ℓ + 1) := by
  calc
    tribonacciM d₁ d₂ ℓ = (d₁ : ℤ) * 10 ^ ℓ + d₂ - d₁ := tribonacciM_def d₁ d₂ ℓ
    _ ≤ (d₁ : ℤ) * 10 ^ ℓ + 9 := by omega
    _ ≤ 9 * 10 ^ ℓ + 10 ^ ℓ := by
      have hpow : (10 : ℤ) ≤ 10 ^ ℓ := by
        exact_mod_cast le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) hℓ)
      have hd₁' : (d₁ : ℤ) * 10 ^ ℓ ≤ 9 * 10 ^ ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd₁) (by positivity)
      linarith
    _ = 10 ^ (ℓ + 1) := by
      rw [pow_succ']
      ring

/-! ### Fast Boolean Recognizer, Decidability, and Benchmarks -/

/-- Strips the maximal prefix of copies of `d` from a digit list, returning `(count, rest)`. -/
@[expose] def stripLeadingDigits (d : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs =>
    if x == d then
      let (k, rest) := stripLeadingDigits d xs
      (k + 1, rest)
    else
      (0, x :: xs)

private lemma stripLeadingDigits_eq_replicate_append (d : ℕ) :
    ∀ L : List ℕ, L = List.replicate (stripLeadingDigits d L).1 d ++ (stripLeadingDigits d L).2
  | [] => rfl
  | x :: xs => by
    simp only [stripLeadingDigits]
    split_ifs with h
    · have hx : x = d := beq_iff_eq.mp h
      rw [hx, List.replicate_succ, List.cons_append, ← stripLeadingDigits_eq_replicate_append d xs]
    · rfl

private lemma stripLeadingDigits_replicate_append_cons (d x : ℕ) (hx : x ≠ d) (xs : List ℕ) :
    ∀ k : ℕ, stripLeadingDigits d (List.replicate k d ++ (x :: xs)) = (k, x :: xs)
  | 0 => by
    have hneq : (x == d) = false := beq_eq_false_iff_ne.mpr hx
    simp [stripLeadingDigits, hneq]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp [stripLeadingDigits, stripLeadingDigits_replicate_append_cons d x hx xs k]

/-- Linear-time boolean check testing whether a base-`10` digit list has the form
`List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁` with `1 ≤ d₁ ≤ 9`, `d₂ ≤ 9`,
`d₁ ≠ d₂`, and `ℓ, m ≥ 1`. -/
@[expose] def isPalindromicRepdigitConcatList : List ℕ → Bool
  | [] => false
  | d₁ :: xs =>
    let (ℓ', r₁) := stripLeadingDigits d₁ xs
    let ℓ := ℓ' + 1
    match r₁ with
    | [] => false
    | d₂ :: ys =>
      let (_, r₂) := stripLeadingDigits d₂ ys
      decide (1 ≤ d₁) && decide (d₁ ≤ 9) && decide (d₂ ≤ 9) && (d₁ != d₂) &&
        (r₂ == List.replicate ℓ d₁)

private lemma isPalindromicRepdigitConcatList_eq_true_iff {L : List ℕ} :
    isPalindromicRepdigitConcatList L = true ↔
      ∃ d₁ d₂ ℓ m : ℕ,
        1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
          L = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
  constructor
  · intro h
    cases L with
    | nil => simp [isPalindromicRepdigitConcatList] at h
    | cons d₁ xs =>
      simp only [isPalindromicRepdigitConcatList] at h
      have hxs := stripLeadingDigits_eq_replicate_append d₁ xs
      rcases hstrip1 : stripLeadingDigits d₁ xs with ⟨ℓ', r₁⟩
      rw [hstrip1] at h hxs
      dsimp only at h hxs
      cases r₁ with
      | nil => simp at h
      | cons d₂ ys =>
        dsimp only at h
        have hys := stripLeadingDigits_eq_replicate_append d₂ ys
        rcases hstrip2 : stripLeadingDigits d₂ ys with ⟨m', r₂⟩
        rw [hstrip2] at h hys
        dsimp only at h hys
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hd₁_ge, hd₁_le⟩, hd₂_le⟩, hne⟩, hr₂⟩
        refine ⟨d₁, d₂, ℓ' + 1, m' + 1, hd₁_ge, hd₁_le, hd₂_le, hne, by omega, by omega, ?_⟩
        rw [hxs, hys, hr₂]
        simp [List.replicate_succ, List.append_assoc]
  · rintro ⟨d₁, d₂, ℓ, m, hd₁_ge, hd₁_le, hd₂_le, hne, hℓ, hm, rfl⟩
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hrewrite :
        List.replicate (ℓ' + 1) d₁ ++ List.replicate (m' + 1) d₂ ++ List.replicate (ℓ' + 1) d₁ =
          d₁ :: (List.replicate ℓ' d₁ ++
            (d₂ :: (List.replicate m' d₂ ++ (d₁ :: List.replicate ℓ' d₁)))) := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hrewrite]
    simp only [isPalindromicRepdigitConcatList]
    rw [stripLeadingDigits_replicate_append_cons d₁ d₂ hne.symm]
    dsimp only
    rw [stripLeadingDigits_replicate_append_cons d₂ d₁ hne]
    dsimp only
    simp [List.replicate_succ, hd₁_ge, hd₁_le, hd₂_le, hne]

/-- Fast computable boolean recognizer testing whether `X` is a palindromic concatenation of two
distinct decimal repdigits by scanning `Nat.digits 10 X`. -/
@[expose] def isPalindromicRepdigitConcatBool (X : ℕ) : Bool :=
  isPalindromicRepdigitConcatList (Nat.digits 10 X)

/-- Definitional unfolding of `isPalindromicRepdigitConcatBool`. -/
theorem isPalindromicRepdigitConcatBool_def (X : ℕ) :
    isPalindromicRepdigitConcatBool X = isPalindromicRepdigitConcatList (Nat.digits 10 X) :=
  rfl

/-- Exact correctness of `isPalindromicRepdigitConcatBool`. -/
theorem isPalindromicRepdigitConcatBool_eq_true_iff {X : ℕ} :
    isPalindromicRepdigitConcatBool X = true ↔ IsPalindromicRepdigitConcat X :=
  isPalindromicRepdigitConcatList_eq_true_iff

/-- Negated characterization `isPalindromicRepdigitConcatBool X = false ↔ ¬ ...`. -/
theorem isPalindromicRepdigitConcatBool_eq_false_iff {X : ℕ} :
    isPalindromicRepdigitConcatBool X = false ↔ ¬ IsPalindromicRepdigitConcat X := by
  rw [← isPalindromicRepdigitConcatBool_eq_true_iff, Bool.eq_false_iff]

/-- Computable `DecidablePred` instance for `IsPalindromicRepdigitConcat` backed by the linear-time
digit scan `isPalindromicRepdigitConcatBool`. -/
scoped instance instDecidablePredIsPalindromicRepdigitConcat :
    DecidablePred IsPalindromicRepdigitConcat :=
  fun X ↦ decidable_of_iff (isPalindromicRepdigitConcatBool X = true)
    isPalindromicRepdigitConcatBool_eq_true_iff

/-- Positive Padovan benchmark: `151` is a palindromic concatenation of two distinct repdigits
(`d₁ = 1`, `d₂ = 5`, `ℓ = 1`, `m = 1`). -/
theorem isPalindromicRepdigitConcat_151 : IsPalindromicRepdigitConcat 151 := by
  decide

/-- Positive Padovan benchmark: `616` is a palindromic concatenation of two distinct repdigits
(`d₁ = 6`, `d₂ = 1`, `ℓ = 1`, `m = 1`). -/
theorem isPalindromicRepdigitConcat_616 : IsPalindromicRepdigitConcat 616 := by
  decide

/-- Negative benchmark: `0` is not a palindromic concatenation of two distinct repdigits. -/
theorem not_isPalindromicRepdigitConcat_zero : ¬ IsPalindromicRepdigitConcat 0 := by
  decide

/-- Negative benchmark: the single-repdigit palindrome `111` (`d₁ = d₂ = 1`) is not a palindromic
concatenation of two *distinct* repdigits. -/
theorem not_isPalindromicRepdigitConcat_111 : ¬ IsPalindromicRepdigitConcat 111 := by
  decide

/-- Negative benchmark: the non-palindromic Tribonacci number `149` is not a palindromic
concatenation of two distinct repdigits. -/
theorem not_isPalindromicRepdigitConcat_149 : ¬ IsPalindromicRepdigitConcat 149 := by
  decide

end Papers.arxiv_2610_15770
