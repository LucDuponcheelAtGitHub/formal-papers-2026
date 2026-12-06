module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Shiu, "Admissible sets of integers
   in imaginary quadratic fields of class number 1", arXiv:2610.34556,
   https://arxiv.org/abs/2610.34556. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
public import Papers.arxiv_2610_34556.QuadraticModels

import Mathlib.FieldTheory.Finite.Basic

/-!
# Short Line Segments Containing Ideal-Admissible Sets and Bounded Rational-Shift Prime Pairs

This module formalizes Section 2, Table 1 (`\label{tab:line}`), Theorem 1 (`\label{th:line}`),
and the Appendix A rational-interval computations of Daniel Shiu's *Admissible sets of integers in
imaginary quadratic fields of class number 1* (`arXiv:2610.34556`):
* **Engelsma's 50-element rational admissible set and Vatwani's bound**: explicit construction and
  verification under standard Lean axioms of Engelsma's diameter-`246` prime-admissible
  `50`-tuple `engelsmaSet : Finset ℕ`, its ideal-admissible lift to `𝓞 (heegnerField Δ)` for all
  `Δ ≥ 1`, and Vatwani's bounded rational-shift prime-pair bound `246` (norm-difference bound
  `246 ^ 2`), conditional on the external $k(2) \le 50$ sieve hypothesis
  `VatwaniLineSieveProperty`;
* **Non-inert rational primes up to 50 (`nonInertPrimesLeFifty`)**: complete modular-root
  characterization under standard Lean axioms proving that for each of the nine Heegner
  discriminants `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}`, every prime ideal of `𝓞 (heegnerField Δ)`
  of prime absolute norm `p ≤ 50` forces `p ∈ nonInertPrimesLeFifty Δ`, together with a fast
  generic list-backed ideal-admissibility criterion `isIdealAdmissible_intCast_of_check`;
* **All 27 Table 1 (`\label{tab:line}`) ideal-admissible integer sets (`table1Set`)**: explicit
  `Finset ℤ` witnesses for every `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}` and `k ∈ {50, 49, 48}`,
  verified under standard Lean axioms to satisfy `(table1Set Δ k).card = k`, pairwise rational
  diameter `|x - y| ≤ table1Diameter Δ k`, `IsIdealAdmissible` in `𝓞 (heegnerField Δ)`, and
  algebraic norm diameter `≤ (table1Diameter Δ k) ^ 2`;
* **Theorem 1 (`\label{th:line}`) and fixed-element scaling**: proofs (conditional on
  `VatwaniLineSieveProperty`) of `theorem_one_gaussian` (`0 < |h| ≤ 136`),
  `theorem_one_disc_neg_eight` (`0 < |h| ≤ 168`), `theorem_one_odd`
  (`d ∈ {1, 2, 3, 5, 11, 17, 41}` with `D = 93, 126, 100, 80, 59, 55, 50`), the combined
  `theorem_one`, and the Section 2 fixed-element scaling corollary for `γ ≠ 0` in
  `𝓞 (heegnerField Δ)`;
* **Table 1 and Appendix A discrepancy witnesses**: verification under standard Lean axioms that
  `37` admits a degree-one prime ideal in `𝓞 (heegnerField 7)` and `43` admits a degree-one prime
  ideal in `𝓞 (heegnerField 43)` (together with explicit `50`-element subsets of `ℤ` avoiding one
  residue class modulo every prime listed in those two Table 1 rows yet failing
  `IsIdealAdmissible`), alongside exact coprime-count evaluations on the Appendix A intervals.

## Main declarations

* `Papers.arxiv_2610_34556.engelsmaSet`,
  `Papers.arxiv_2610_34556.card_engelsmaSet`,
  `Papers.arxiv_2610_34556.isPrimeAdmissible_engelsmaSet`,
  `Papers.arxiv_2610_34556.isIdealAdmissible_engelsmaSet`,
  `Papers.arxiv_2610_34556.vatwani_int_shift_bound`: Engelsma's `50`-tuple and Vatwani's `246`
  bound across all nine Heegner fields.
* `Papers.arxiv_2610_34556.nonInertPrimesLeFifty`,
  `Papers.arxiv_2610_34556.mem_nonInertPrimesLeFifty_of_isPrime_absNorm`: non-inert rational
  primes `p ≤ 50` for all nine Heegner discriminants.
* `Papers.arxiv_2610_34556.table1Diameter`, `Papers.arxiv_2610_34556.table1Set`,
  `Papers.arxiv_2610_34556.card_table1Set`,
  `Papers.arxiv_2610_34556.abs_sub_le_table1Diameter`,
  `Papers.arxiv_2610_34556.isIdealAdmissible_table1Set`,
  `Papers.arxiv_2610_34556.normDiam_table1Set_le`: all `27` ideal-admissible integer sets of
  cardinalities `50, 49, 48` and their diameter bounds.
* `Papers.arxiv_2610_34556.theorem_one_gaussian`,
  `Papers.arxiv_2610_34556.theorem_one_disc_neg_eight`,
  `Papers.arxiv_2610_34556.theorem_one_odd`,
  `Papers.arxiv_2610_34556.theorem_one`,
  `Papers.arxiv_2610_34556.infinite_prime_pairs_mul_int_shift_of_isIdealAdmissible`,
  `Papers.arxiv_2610_34556.infinite_prime_pairs_mul_int_shift_table1`: bounded rational-shift
  prime-pair theorems and fixed-element scaling corollaries.
* `Papers.arxiv_2610_34556.exists_prime_ideal_absNorm_37_heegnerField_seven`,
  `Papers.arxiv_2610_34556.exists_prime_ideal_absNorm_43_heegnerField_fortythree`,
  `Papers.arxiv_2610_34556.not_isIdealAdmissible_primorial_seven_without_37`,
  `Papers.arxiv_2610_34556.not_isIdealAdmissible_primorial_fortythree_without_43`,
  `Papers.arxiv_2610_34556.appendix_interval_four_coprime_count`,
  `Papers.arxiv_2610_34556.appendix_interval_seven_coprime_count`,
  `Papers.arxiv_2610_34556.appendix_interval_nineteen_coprime_count`,
  `Papers.arxiv_2610_34556.appendix_interval_fortythree_coprime_count`: Table 1 non-inert prime
  witnesses and Appendix A interval evaluations.

## Source correspondence

* Section 1 (`admissible_gauss.tex`, lines 78--90): Vatwani's bound (`\label{eq:vatwani}`) and
  Theorem 1 (`\label{th:line}`).
* Section 2 (`admissible_gauss.tex`, lines 129--171): Engelsma's `50`-element rational admissible
  set (lines 131--135), rational-integer sieving in imaginary quadratic fields, Table 1
  (`\label{tab:line}`, lines 148--165) for `k ∈ {50, 49, 48}`, and scaling by a fixed nonzero
  algebraic integer (line 170).
* Appendix A (`admissible_gauss.tex`, lines 379, 412, 447, 481, 522, 556, 596, 640, 678):
  coprime-in-interval counts for all nine Heegner discriminants.

## Formalization notes

* Table 1 (`admissible_gauss.tex`, lines 154 and 158): the listed sieving primes for `Δ = -7`
  (`{2, 7, 11, 23, 29, 43}`) omit the split prime `37` (`N(-1 + 4 α_7) = 37`), and the listed
  sieving primes for `Δ = -43` (`{11, 13, 17, 23, 31, 41, 47}`) omit the ramified prime `43`
  (`N(1 + 2 α_{43}) = 43`). Including `37` and `43` respectively leaves all `27` diameter bounds
  in Table 1 and Theorem 1 unchanged, as verified by `table1Set`.
* Appendix A (`admissible_gauss.tex`, lines 141, 412, 447, 556, 596):
  * For `Δ = -4`, `[68917, 69053]` contains `137` integers of which `45` (not `50`) are coprime to
    `2 · 5 · 13 · 17 · 29 · 37 · 41`; a valid `50`-element ideal-admissible set of diameter `136`
    is given by `table1Set 4 50`.
  * For `Δ = -7`, `[43595, 43722)` has `127` integers with `50` coprime to
    `2 · 7 · 11 · 23 · 29 · 43` (written `23 · 23` in line 447), whereas `48` are coprime once the
    split prime `37` is included; `table1Set 7 50` achieves diameter `126` with `37` included.
  * For `Δ = -19`, line 556 prints `[663071, 663052]` (`663052 < 663071`), and the `81`-integer
    interval `[663071, 663151]` (or `[663071, 663152)`) contains `48` coprime integers;
    `table1Set 19 50` achieves diameter `80` with `50` elements.
  * For `Δ = -43`, `[11306531, 11306591)` has `60` integers with `49` coprime once `43` is
    included (`50` without `43`), while the closed interval `[11306531, 11306591]` has `61`
    integers (diameter `60`); `table1Set 43 50` achieves diameter `59` with `50` elements.
-/

public section

open NumberField
open scoped NumberField NumberField.RingOfIntegers

namespace Papers.arxiv_2610_34556

/-! ### 1. Fast Decidable Sorted-List Combinatorics for Admissible Integer Sets -/

private def isStrictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlyIncreasing (b :: rest)

private theorem pairwise_lt_of_isStrictlyIncreasing {l : List ℕ}
    (h : isStrictlyIncreasing l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    cases tail with
    | nil => exact List.pairwise_singleton _ _
    | cons b rest =>
      simp only [isStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      refine List.Pairwise.cons (fun x hx => ?_) htail
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons htail hrest)

private theorem nodup_of_isStrictlyIncreasing {l : List ℕ}
    (h : isStrictlyIncreasing l = true) :
    l.Nodup :=
  (pairwise_lt_of_isStrictlyIncreasing h).imp ne_of_lt

private def hasMissedResidue (l : List ℕ) (p : ℕ) : Bool :=
  (List.range p).any fun r => l.all fun x => !decide (x % p = r)

private theorem card_image_mod_lt_of_hasMissedResidue {l : List ℕ} {p : ℕ}
    (hmiss : hasMissedResidue l p = true) :
    (l.toFinset.image (· % p)).card < p := by
  simp only [hasMissedResidue, List.any_eq_true, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hmiss
  obtain ⟨r, hrp, hno⟩ := hmiss
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le r) hrp
  have hsub : l.toFinset.image (· % p) ⊆ (Finset.range p).erase r := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_erase.mpr ⟨hno x (List.mem_toFinset.mp hx), ?_⟩
    exact Finset.mem_range.mpr (Nat.mod_lt x hp_pos)
  calc
    (l.toFinset.image (· % p)).card ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
    _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hrp), Finset.card_range]
    _ < p := Nat.sub_lt hp_pos Nat.one_pos

private theorem card_intCast_image_mod_lt_of_hasMissedResidue {l : List ℕ} {p : ℕ}
    (hmiss : hasMissedResidue l p = true) :
    (((l.toFinset.image (Nat.cast : ℕ → ℤ)).image (· % (p : ℤ)))).card < p := by
  have himg :
      (l.toFinset.image (Nat.cast : ℕ → ℤ)).image (· % (p : ℤ)) =
        (l.toFinset.image (· % p)).image (Nat.cast : ℕ → ℤ) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => Int.natCast_emod x p
  rw [himg, Finset.card_image_of_injective _ Nat.cast_injective]
  exact card_image_mod_lt_of_hasMissedResidue hmiss

/-! ### 2. Engelsma's 50-Element Rational Admissible Set and Vatwani's `246` Bound -/

/-- Explicit sorted `50`-element list of natural numbers of diameter `246` found by Engelsma and
used by Polymath8b and Vatwani. -/
def engelsmaList : List ℕ :=
  [0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106, 108, 114,
   118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190, 196, 198, 204, 210,
   214, 216, 220, 226, 228, 234, 238, 240, 244, 246]

/-- Engelsma's optimal `50`-element prime-admissible `Finset ℕ` of diameter `246`. -/
def engelsmaSet : Finset ℕ :=
  engelsmaList.toFinset

/-- Unfolding definition of `engelsmaSet`. -/
theorem engelsmaSet_def : engelsmaSet = engelsmaList.toFinset := by
  rfl

/-- Membership characterization for `engelsmaSet`. -/
@[simp, grind =]
theorem mem_engelsmaSet_iff {n : ℕ} : n ∈ engelsmaSet ↔ n ∈ engelsmaList := by
  rw [engelsmaSet_def, List.mem_toFinset]

private theorem check_engelsmaList :
    (isStrictlyIncreasing engelsmaList &&
      decide (engelsmaList.length = 50) &&
      engelsmaList.all (· ≤ 246) &&
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).all
        (hasMissedResidue engelsmaList)) = true := by
  decide

/-- Engelsma's rational admissible set `engelsmaSet` has cardinality `50`. -/
theorem card_engelsmaSet : engelsmaSet.card = 50 := by
  have h := check_engelsmaList
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [engelsmaSet_def, List.toFinset_card_of_nodup (nodup_of_isStrictlyIncreasing h.1.1.1)]
  exact h.1.1.2

/-- Every element of `engelsmaSet` is at most `246`, so `x - y ≤ 246` for all `x` and `y` in
`engelsmaSet`. -/
theorem sub_le_engelsmaSet : ∀ x ∈ engelsmaSet, ∀ y ∈ engelsmaSet, x - y ≤ 246 := by
  have h := check_engelsmaList
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx _ _
  have hx_le : x ≤ 246 := h.1.2 x (mem_engelsmaSet_iff.mp hx)
  omega

/-- Pairwise integer diameter bound `|x - y| ≤ 246` on the integer cast of `engelsmaSet`. -/
theorem abs_sub_intCast_le_engelsmaSet :
    ∀ x ∈ engelsmaSet.image (Nat.cast : ℕ → ℤ),
      ∀ y ∈ engelsmaSet.image (Nat.cast : ℕ → ℤ), |x - y| ≤ 246 := by
  have h := check_engelsmaList
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have ha_le : a ≤ 246 := h.1.2 a (mem_engelsmaSet_iff.mp ha)
  have hb_le : b ≤ 246 := h.1.2 b (mem_engelsmaSet_iff.mp hb)
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem mem_primesLeFifty_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 50) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
  have hall : ∀ q ∈ List.range 51, Nat.Prime q →
      q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
    decide
  exact hall p (List.mem_range.mpr (by omega)) hp

/-- Engelsma's `50`-element set `engelsmaSet` is prime-admissible in `ℕ`. -/
theorem isPrimeAdmissible_engelsmaSet : engelsmaSet.IsPrimeAdmissible := by
  rw [Finset.isPrimeAdmissible_iff_le_card, card_engelsmaSet]
  have h := check_engelsmaList
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro p hp_mem hp
  have hmiss := h.2 p (mem_primesLeFifty_of_prime hp (Finset.mem_Icc.mp hp_mem).2)
  exact card_image_mod_lt_of_hasMissedResidue hmiss

/-- Lifting `engelsmaSet` via `Nat.cast` yields an ideal-admissible `50`-element subset of
`𝓞 (heegnerField Δ)` for every nonzero `Δ : ℕ`. -/
theorem isIdealAdmissible_engelsmaSet (Δ : ℕ) [NeZero Δ] :
    NumberField.RingOfIntegers.IsIdealAdmissible
      (engelsmaSet.image Nat.cast : Finset (𝓞 (heegnerField Δ))) :=
  NumberField.RingOfIntegers.isIdealAdmissible_natCast_of_isPrimeAdmissible
    isPrimeAdmissible_engelsmaSet

/-- External $k(2) \le 50$ sieve property of Castillo–Hall–Lemke Oliver–Pollack–Thompson (2015)
and Vatwani (2017) for a number field `K`:
1. (Rational-shift form) any ideal-admissible `S : Finset ℤ` with `50 ≤ S.card` and diameter
   `≤ D` yields arbitrarily large rational prime pairs `q₁ < q₂` realized as
   `Algebra.norm ℤ α` and `Algebra.norm ℤ (α + h)` for `0 < h ≤ D`;
2. (General-shift form) any ideal-admissible `H : Finset (𝓞 K)` with `50 ≤ H.card` yields
   distinct prime elements `α + h₁`, `α + h₂` (`h₁ ≠ h₂` in `H`) with
   `N ≤ (Algebra.norm ℤ α).natAbs`. -/
def VatwaniLineSieveProperty (K : Type*) [Field K] : Prop :=
  (∀ {S : Finset ℤ} {D : ℕ}, 50 ≤ S.card →
    NumberField.RingOfIntegers.IsIdealAdmissible (S.image Int.cast : Finset (𝓞 K)) →
    (∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ (D : ℤ)) →
    ∀ N : ℕ, ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ N ≤ q₁ ∧
      ∃ α : 𝓞 K, ∃ h : ℤ, 0 < h ∧ h ≤ (D : ℤ) ∧
        (q₁ : ℤ) = Algebra.norm ℤ α ∧
        (q₂ : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 K))) ∧
  (∀ {H : Finset (𝓞 K)}, 50 ≤ H.card → NumberField.RingOfIntegers.IsIdealAdmissible H →
    ∀ N : ℕ, ∃ α : 𝓞 K, ∃ h₁ ∈ H, ∃ h₂ ∈ H,
      h₁ ≠ h₂ ∧ N ≤ (Algebra.norm ℤ α).natAbs ∧ Prime (α + h₁) ∧ Prime (α + h₂))

private theorem infinite_prime_norm_int_shift_pairs_of_sieve
    {K : Type*} [Field K]
    (hVat : VatwaniLineSieveProperty K)
    {S : Finset ℤ} {D : ℕ} (hcard : 50 ≤ S.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible (S.image Int.cast : Finset (𝓞 K)))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ (D : ℤ)) :
    {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧
      ∃ α : 𝓞 K, ∃ h : ℤ, 0 < h ∧ h ≤ (D : ℤ) ∧
        (q.1 : ℤ) = Algebra.norm ℤ α ∧
        (q.2 : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 K))}.Infinite := by
  classical
  intro hfin
  let N : ℕ := hfin.toFinset.sup Prod.fst + 1
  obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hN, α, h, hh_pos, hh_le, hn₁, hn₂⟩ :=
    hVat.1 hcard hadm hdiam N
  have hmem : (q₁, q₂) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hq₁, hq₂, hlt, α, h, hh_pos, hh_le, hn₁, hn₂⟩
  have hle : q₁ ≤ hfin.toFinset.sup Prod.fst :=
    Finset.le_sup (f := Prod.fst) hmem
  omega

/-- **Vatwani's `246` rational-shift prime-norm bound**: in every class-number-one imaginary
quadratic field `heegnerField Δ` (`Δ ∈ TauCeti.heegnerDiscriminants`), conditional on
`VatwaniLineSieveProperty (heegnerField Δ)`, lifting `engelsmaSet` yields infinitely many ordered
rational prime pairs `(q₁, q₂)` with `q₁ < q₂` realized as
`(Algebra.norm ℤ α, Algebra.norm ℤ (α + h))` for some `α : 𝓞 (heegnerField Δ)` and `0 < h ≤ 246`
(and hence infinitely many prime pairs in `𝓞 (heegnerField Δ)` differing by a nonzero rational
integer of norm at most `246 ^ 2`). -/
theorem vatwani_int_shift_bound {Δ : ℕ} [NeZero Δ] (_hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hVat : VatwaniLineSieveProperty (heegnerField Δ)) :
    {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧
      ∃ α : 𝓞 (heegnerField Δ), ∃ h : ℤ, 0 < h ∧ h ≤ 246 ∧
        (q.1 : ℤ) = Algebra.norm ℤ α ∧
        (q.2 : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 (heegnerField Δ)))}.Infinite := by
  let S : Finset ℤ := engelsmaSet.image Nat.cast
  have hcard : 50 ≤ S.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_engelsmaSet]
  have hadm : NumberField.RingOfIntegers.IsIdealAdmissible
      (S.image Int.cast : Finset (𝓞 (heegnerField Δ))) := by
    have heq : (S.image Int.cast : Finset (𝓞 (heegnerField Δ))) =
        (engelsmaSet.image Nat.cast : Finset (𝓞 (heegnerField Δ))) := by
      dsimp only [S]
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => Int.cast_natCast x
    rw [heq]
    exact isIdealAdmissible_engelsmaSet Δ
  exact infinite_prime_norm_int_shift_pairs_of_sieve hVat
    hcard hadm abs_sub_intCast_le_engelsmaSet

/-! ### 3. Non-Inert Rational Primes Characterization up to `50` -/

/-- Explicit sorted list of non-inert (split or ramified) rational primes `p ≤ 50` in
`heegnerField Δ` for each Heegner discriminant `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}` (including
`37` for `Δ = 7` and `43` for `Δ = 43`). -/
def nonInertPrimesLeFiftyList : ℕ → List ℕ
  | 3 => [3, 7, 13, 19, 31, 37, 43]
  | 4 => [2, 5, 13, 17, 29, 37, 41]
  | 7 => [2, 7, 11, 23, 29, 37, 43]
  | 8 => [2, 3, 11, 17, 19, 41, 43]
  | 11 => [3, 5, 11, 23, 31, 37, 47]
  | 19 => [5, 7, 11, 17, 19, 23, 43, 47]
  | 43 => [11, 13, 17, 23, 31, 41, 43, 47]
  | 67 => [17, 19, 23, 29, 37, 47]
  | 163 => [41, 43, 47]
  | _ => []

/-- The `Finset ℕ` of rational primes `p ≤ 50` that split or ramify in `heegnerField Δ` (i.e.,
admit a prime ideal of `𝓞 (heegnerField Δ)` of absolute norm `p`). -/
def nonInertPrimesLeFifty (Δ : ℕ) : Finset ℕ :=
  (nonInertPrimesLeFiftyList Δ).toFinset

/-- Unfolding definition of `nonInertPrimesLeFifty`. -/
theorem nonInertPrimesLeFifty_def (Δ : ℕ) :
    nonInertPrimesLeFifty Δ = (nonInertPrimesLeFiftyList Δ).toFinset := by
  rfl

/-- Membership characterization for `nonInertPrimesLeFifty`. -/
@[simp, grind =]
theorem mem_nonInertPrimesLeFifty_iff {Δ p : ℕ} :
    p ∈ nonInertPrimesLeFifty Δ ↔ p ∈ nonInertPrimesLeFiftyList Δ := by
  rw [nonInertPrimesLeFifty_def, List.mem_toFinset]

private theorem exists_mod_root_of_quad_eq_prime {p t c : ℕ} (hp : p.Prime)
    (hdisc : 3 ≤ 4 * (c : ℤ) - (t : ℤ) ^ 2) {a b : ℤ}
    (heq : a ^ 2 - (t : ℤ) * a * b + (c : ℤ) * b ^ 2 = (p : ℤ)) :
    ∃ r < p, (r ^ 2 + t * r + c) % p = 0 := by
  have hb_ndvd : ¬ ((p : ℤ) ∣ b) := by
    rintro ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [mul_zero, zero_pow two_ne_zero, sub_zero, add_zero] at heq
      have hnat : a.natAbs ^ 2 = p := by
        have h1 := congrArg Int.natAbs heq
        simpa [Int.natAbs_pow] using h1
      rcases lt_trichotomy a.natAbs 2 with hm2 | hm2 | hm2
      · interval_cases a.natAbs
        · exact hp.ne_zero (by simpa using hnat.symm)
        · exact hp.ne_one (by simpa using hnat.symm)
      · rw [hm2] at hnat
        exact absurd (hnat ▸ hp : Nat.Prime (2 ^ 2)) (by decide)
      · have hdvd : a.natAbs ∣ p := ⟨a.natAbs, by rw [← hnat, sq]⟩
        have hmp : p = a.natAbs := (hp.dvd_iff_eq (by omega)).mp hdvd
        nlinarith
    · have hk2 : 1 ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
      have h4 : 4 * (p : ℤ) =
          (2 * a - (t : ℤ) * ((p : ℤ) * k)) ^ 2 +
            (4 * (c : ℤ) - (t : ℤ) ^ 2) * ((p : ℤ) * k) ^ 2 := by
        linear_combination -4 * heq
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have hpb2 : (p : ℤ) ^ 2 ≤ ((p : ℤ) * k) ^ 2 := by nlinarith
      have h3p : 3 * (p : ℤ) ^ 2 ≤ (4 * (c : ℤ) - (t : ℤ) ^ 2) * ((p : ℤ) * k) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (2 * a - (t : ℤ) * ((p : ℤ) * k))]
  let _ : Fact p.Prime := ⟨hp⟩
  have hb_zmod : (b : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzmod : (a : ZMod p) ^ 2 - (t : ZMod p) * (a : ZMod p) * (b : ZMod p) +
      (c : ZMod p) * (b : ZMod p) ^ 2 = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) heq
    simpa using hcast
  let u : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹
  have ha_eq : (a : ZMod p) = -u * (b : ZMod p) := by
    calc
      (a : ZMod p) = (a : ZMod p) * ((b : ZMod p)⁻¹ * (b : ZMod p)) := by
        rw [inv_mul_cancel₀ hb_zmod, mul_one]
      _ = -u * (b : ZMod p) := by
        dsimp only [u]
        ring
  rw [ha_eq] at hzmod
  have hprod : (u ^ 2 + (t : ZMod p) * u + (c : ZMod p)) * (b : ZMod p) ^ 2 = 0 := by
    linear_combination hzmod
  have hu0 : u ^ 2 + (t : ZMod p) * u + (c : ZMod p) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hb_zmod)
  let r : ℕ := u.val
  refine ⟨r, ZMod.val_lt u, ?_⟩
  have hr_cast : (r : ZMod p) = u := ZMod.natCast_zmod_val u
  have hnat_zmod : ((r ^ 2 + t * r + c : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hr_cast]
    exact hu0
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat_zmod)

private def minpolyLinCoeff (Δ : ℕ) : ℕ :=
  if Δ = 4 ∨ Δ = 8 then 0 else 1

private def minpolyConstCoeff (Δ : ℕ) : ℕ :=
  if Δ = 4 then 1 else if Δ = 8 then 2 else (1 + Δ) / 4

private theorem exists_mod_root_of_isPrime_absNorm {Δ p : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hp : p.Prime)
    {P : Ideal (𝓞 (heegnerField Δ))} (hnorm : Ideal.absNorm P = p) :
    ∃ r < p, (r ^ 2 + minpolyLinCoeff Δ * r + minpolyConstCoeff Δ) % p = 0 := by
  have _ : IsPrincipalIdealRing (𝓞 (heegnerField Δ)) :=
    isPrincipalIdealRing_ringOfIntegers_heegnerField hΔ
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal P
  rw [Ideal.submodule_span_eq] at hπ
  have habs : (Algebra.norm ℤ π).natAbs = p := by
    rw [← Ideal.absNorm_span_singleton, ← hπ, hnorm]
  have hnn : 0 ≤ Algebra.norm ℤ π :=
    norm_int_nonneg_of_discr_neg (finrank_heegnerField Δ) (discr_heegnerField_neg hΔ) π
  have hπ_norm : Algebra.norm ℤ π = (p : ℤ) := by omega
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | hodd11
  · obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)
    let z := ringOfIntegersShiuOrderEquiv hsf h4 π
    have hz : Algebra.norm ℤ π = z.re ^ 2 - z.re * z.im + shiuParam 3 * z.im ^ 2 := by
      simpa [z] using norm_ringOfIntegersShiuOrderEquiv_symm hsf h4 z
    exact exists_mod_root_of_quad_eq_prime hp (t := 1) (c := 1) (by decide)
      (a := z.re) (b := z.im) (by linear_combination hz.symm.trans hπ_norm)
  · let z := ringOfIntegersFourEquivGaussianInt π
    have hz : Algebra.norm ℤ π = z.re ^ 2 + z.im ^ 2 := by
      simpa [z] using norm_ringOfIntegersFourEquivGaussianInt_symm z
    exact exists_mod_root_of_quad_eq_prime hp (t := 0) (c := 1) (by decide)
      (a := z.re) (b := z.im) (by linear_combination hz.symm.trans hπ_norm)
  · obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
    let z := ringOfIntegersShiuOrderEquiv hsf h4 π
    have hz : Algebra.norm ℤ π = z.re ^ 2 - z.re * z.im + shiuParam 7 * z.im ^ 2 := by
      simpa [z] using norm_ringOfIntegersShiuOrderEquiv_symm hsf h4 z
    exact exists_mod_root_of_quad_eq_prime hp (t := 1) (c := 2) (by decide)
      (a := z.re) (b := z.im) (by linear_combination hz.symm.trans hπ_norm)
  · let z := ringOfIntegersEightEquiv π
    have hz : Algebra.norm ℤ π = z.re ^ 2 + 2 * z.im ^ 2 := by
      simpa [z] using norm_ringOfIntegersEightEquiv_symm z
    exact exists_mod_root_of_quad_eq_prime hp (t := 0) (c := 2) (by decide)
      (a := z.re) (b := z.im) (by linear_combination hz.symm.trans hπ_norm)
  · have hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163 :=
      .inr (.inr hodd11)
    obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd
    let z := ringOfIntegersShiuOrderEquiv hsf h4 π
    have hz : Algebra.norm ℤ π = z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 := by
      simpa [z] using norm_ringOfIntegersShiuOrderEquiv_symm hsf h4 z
    have hlin : minpolyLinCoeff Δ = 1 := by
      rcases hodd11 with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hconst : minpolyConstCoeff Δ = (1 + Δ) / 4 := by
      rcases hodd11 with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hdisc : 3 ≤ 4 * (((1 + Δ) / 4 : ℕ) : ℤ) - (1 : ℤ) ^ 2 := by
      rcases hodd11 with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hlin, hconst]
    exact exists_mod_root_of_quad_eq_prime hp (t := 1) (c := (1 + Δ) / 4) hdisc
      (a := z.re) (b := z.im) (by linear_combination hz.symm.trans hπ_norm)

private theorem mem_nonInertPrimesLeFiftyList_of_mod_root :
    ∀ Δ ∈ ([3, 4, 7, 8, 11, 19, 43, 67, 163] : List ℕ),
      ∀ p ∈ List.range 51, Nat.Prime p →
        (∃ r ∈ List.range p,
          (r ^ 2 + minpolyLinCoeff Δ * r + minpolyConstCoeff Δ) % p = 0) →
        p ∈ nonInertPrimesLeFiftyList Δ := by
  decide

private theorem mem_heegnerList_of_mem_heegnerDiscriminants {Δ : ℕ}
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) :
    Δ ∈ ([3, 4, 7, 8, 11, 19, 43, 67, 163] : List ℕ) := by
  rw [TauCeti.mem_heegnerDiscriminants] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Non-inert primes characterization up to `50`**: for every Heegner discriminant
`Δ ∈ TauCeti.heegnerDiscriminants` and rational prime `p ≤ 50`, if `𝓞 (heegnerField Δ)` admits a
prime ideal `P` of absolute norm `p`, then `p ∈ nonInertPrimesLeFifty Δ`. -/
theorem mem_nonInertPrimesLeFifty_of_isPrime_absNorm {Δ p : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hp : p.Prime) (hle : p ≤ 50)
    {P : Ideal (𝓞 (heegnerField Δ))} (hnorm : Ideal.absNorm P = p) :
    p ∈ nonInertPrimesLeFifty Δ := by
  obtain ⟨r, hr_lt, hr_mod⟩ := exists_mod_root_of_isPrime_absNorm hΔ hp hnorm
  rw [mem_nonInertPrimesLeFifty_iff]
  exact mem_nonInertPrimesLeFiftyList_of_mod_root Δ
    (mem_heegnerList_of_mem_heegnerDiscriminants hΔ) p (List.mem_range.mpr (by omega)) hp
    ⟨r, List.mem_range.mpr hr_lt, hr_mod⟩

/-- Decidable certificate checking that `l : List ℕ` is strictly increasing of length `k ≤ 50`,
bounded above by `D`, and omits at least one residue class modulo every non-inert rational prime
`p ≤ k` of `heegnerField Δ`. -/
def checkLineWitness (Δ k D : ℕ) (l : List ℕ) : Bool :=
  isStrictlyIncreasing l &&
    decide (l.length = k) &&
    decide (k ≤ 50) &&
    l.all (· ≤ D) &&
    (nonInertPrimesLeFiftyList Δ).all fun p => decide (k < p) || hasMissedResidue l p

/-- Fast list-backed ideal-admissibility theorem: whenever `checkLineWitness Δ k D l = true` for
`Δ ∈ TauCeti.heegnerDiscriminants`, the integer set `S = l.toFinset.image Nat.cast : Finset ℤ`
embeds via `Int.cast` as an ideal-admissible subset of `𝓞 (heegnerField Δ)`. -/
theorem isIdealAdmissible_intCast_of_check {Δ k D : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) {l : List ℕ}
    (hcheck : checkLineWitness Δ k D l = true) :
    NumberField.RingOfIntegers.IsIdealAdmissible
      ((l.toFinset.image (Nat.cast : ℕ → ℤ)).image Int.cast :
        Finset (𝓞 (heegnerField Δ))) := by
  simp only [checkLineWitness, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hinc, hlen⟩, hk50⟩, _⟩, hmiss_all⟩ := hcheck
  have hcard : (l.toFinset.image (Nat.cast : ℕ → ℤ)).card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective,
      List.toFinset_card_of_nodup (nodup_of_isStrictlyIncreasing hinc), hlen]
  rw [NumberField.RingOfIntegers.isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq, hcard]
  intro p hp hpk ⟨P, _, _, hnorm⟩
  have hp_mem : p ∈ nonInertPrimesLeFiftyList Δ :=
    mem_nonInertPrimesLeFifty_iff.mp
      (mem_nonInertPrimesLeFifty_of_isPrime_absNorm hΔ hp (hpk.trans hk50) hnorm)
  rcases hmiss_all p hp_mem with hgt | hmiss
  · omega
  · exact card_intCast_image_mod_lt_of_hasMissedResidue hmiss

/-! ### 4. All 27 Ideal-Admissible Rational-Integer Sets (`k ∈ {50, 49, 48}`) -/

/-- Rational-integer diameter upper bounds `D` across `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}` and
set cardinalities `k ∈ {50, 49, 48}`. -/
def table1Diameter : ℕ → ℕ → ℕ
  | 3, 50 => 93 | 3, 49 => 91 | 3, 48 => 88
  | 4, 50 => 136 | 4, 49 => 133 | 4, 48 => 131
  | 7, 50 => 126 | 7, 49 => 122 | 7, 48 => 120
  | 8, 50 => 168 | 8, 49 => 164 | 8, 48 => 162
  | 11, 50 => 100 | 11, 49 => 98 | 11, 48 => 96
  | 19, 50 => 80 | 19, 49 => 78 | 19, 48 => 77
  | 43, 50 => 59 | 43, 49 => 58 | 43, 48 => 57
  | 67, 50 => 55 | 67, 49 => 54 | 67, 48 => 52
  | 163, 50 => 50 | 163, 49 => 49 | 163, 48 => 48
  | _, _ => 0

/-- Explicit sorted `List ℕ` witnesses for all `27` `(Δ, k)` entries with
`Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}` and `k ∈ {50, 49, 48}`. -/
def table1NatList : ℕ → ℕ → List ℕ
  | 3, 50 =>
    [0, 2, 5, 6, 8, 9, 12, 14, 15, 17, 20, 21, 23, 24, 26, 27, 30, 33, 35, 36, 38, 44, 45, 47,
     48, 50, 51, 54, 56, 57, 59, 62, 63, 65, 66, 69, 71, 72, 75, 77, 78, 80, 83, 84, 86, 87,
     89, 90, 92, 93]
  | 3, 49 =>
    [0, 3, 4, 6, 7, 10, 12, 13, 15, 18, 19, 21, 22, 25, 27, 28, 31, 33, 34, 36, 40, 42, 43,
     45, 46, 48, 49, 52, 54, 55, 57, 60, 61, 64, 66, 67, 69, 70, 73, 75, 78, 81, 82, 84, 85,
     87, 88, 90, 91]
  | 3, 48 =>
    [0, 1, 3, 4, 7, 9, 10, 12, 15, 16, 18, 19, 21, 22, 25, 28, 30, 31, 33, 39, 40, 42, 43, 45,
     46, 49, 51, 52, 54, 57, 58, 60, 61, 64, 66, 67, 70, 72, 73, 75, 78, 79, 81, 82, 84, 85,
     87, 88]
  | 4, 50 =>
    [0, 2, 4, 10, 12, 16, 20, 22, 24, 26, 30, 32, 34, 36, 42, 44, 46, 50, 52, 54, 56, 60, 62,
     64, 70, 72, 76, 80, 82, 84, 86, 90, 94, 96, 100, 102, 104, 106, 110, 112, 114, 116, 120,
     122, 124, 126, 130, 132, 134, 136]
  | 4, 49 =>
    [0, 2, 4, 8, 10, 12, 14, 18, 20, 24, 28, 30, 34, 38, 40, 42, 44, 50, 52, 54, 58, 60, 62,
     64, 68, 70, 72, 78, 80, 82, 84, 88, 90, 92, 94, 98, 102, 104, 108, 110, 112, 114, 118,
     120, 122, 124, 128, 130, 132]
  | 4, 48 =>
    [0, 2, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 32, 36, 38, 40, 42, 46, 48, 50, 52, 58, 60,
     62, 66, 68, 70, 72, 76, 78, 80, 86, 88, 90, 92, 96, 100, 102, 106, 110, 112, 116, 118,
     120, 122, 126, 128, 130]
  | 7, 50 =>
    [0, 2, 4, 8, 10, 12, 14, 16, 22, 24, 26, 28, 30, 32, 36, 42, 44, 46, 50, 52, 54, 56, 58,
     60, 64, 66, 68, 70, 72, 74, 78, 80, 82, 86, 88, 92, 94, 96, 98, 100, 102, 108, 110, 112,
     114, 116, 120, 122, 124, 126]
  | 7, 49 =>
    [0, 2, 4, 6, 8, 10, 14, 18, 20, 22, 24, 28, 30, 32, 34, 36, 42, 44, 46, 48, 50, 52, 56,
     62, 64, 66, 70, 72, 74, 76, 78, 80, 84, 86, 88, 90, 92, 94, 98, 100, 102, 106, 108, 112,
     114, 116, 118, 120, 122]
  | 7, 48 =>
    [0, 2, 4, 6, 8, 12, 16, 18, 20, 22, 26, 28, 30, 32, 34, 40, 42, 44, 46, 48, 50, 54, 60,
     62, 64, 68, 70, 72, 74, 76, 78, 82, 84, 86, 88, 90, 92, 96, 98, 100, 104, 106, 110, 112,
     114, 116, 118, 120]
  | 8, 50 =>
    [0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 42, 44, 48, 50, 54, 56, 62, 66, 68, 74,
     78, 80, 84, 86, 90, 92, 96, 102, 108, 110, 114, 116, 120, 122, 128, 132, 134, 138, 144,
     146, 150, 152, 156, 158, 162, 164, 168]
  | 8, 49 =>
    [0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 42, 44, 48, 50, 54, 56, 62, 66, 68, 74,
     78, 80, 84, 86, 90, 92, 96, 102, 108, 110, 114, 116, 120, 122, 128, 132, 134, 138, 144,
     146, 150, 152, 156, 158, 162, 164]
  | 8, 48 =>
    [0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 42, 44, 48, 50, 54, 56, 62, 66, 68, 74,
     78, 80, 84, 86, 90, 92, 96, 102, 108, 110, 114, 116, 120, 122, 128, 132, 134, 138, 144,
     146, 150, 152, 156, 158, 162]
  | 11, 50 =>
    [0, 1, 3, 4, 6, 9, 10, 13, 15, 18, 19, 21, 24, 25, 28, 30, 31, 33, 34, 39, 40, 43, 45, 46,
     48, 51, 54, 55, 58, 61, 63, 64, 66, 69, 70, 73, 75, 76, 78, 79, 81, 84, 85, 88, 90, 91,
     94, 96, 99, 100]
  | 11, 49 =>
    [0, 2, 5, 6, 8, 11, 12, 15, 17, 18, 20, 21, 23, 26, 27, 30, 32, 33, 35, 41, 42, 45, 48,
     50, 51, 53, 56, 57, 60, 62, 63, 65, 66, 68, 71, 72, 75, 77, 78, 81, 83, 86, 87, 90, 92,
     93, 95, 96, 98]
  | 11, 48 =>
    [0, 2, 6, 8, 11, 12, 15, 17, 18, 20, 21, 23, 26, 27, 30, 32, 33, 35, 38, 41, 42, 45, 48,
     50, 51, 53, 56, 57, 60, 62, 63, 65, 66, 68, 71, 72, 75, 77, 78, 81, 83, 86, 87, 90, 92,
     93, 95, 96]
  | 19, 50 =>
    [0, 2, 3, 4, 7, 8, 9, 10, 12, 14, 17, 18, 19, 22, 23, 24, 25, 28, 29, 30, 33, 35, 37, 39,
     40, 42, 43, 44, 45, 47, 50, 52, 53, 54, 57, 58, 59, 63, 64, 65, 67, 68, 72, 73, 74, 75,
     77, 78, 79, 80]
  | 19, 49 =>
    [0, 1, 2, 3, 5, 6, 7, 8, 12, 13, 15, 16, 17, 21, 22, 23, 26, 27, 28, 30, 33, 35, 36, 37,
     38, 40, 41, 43, 45, 47, 50, 51, 52, 55, 56, 57, 58, 61, 62, 63, 66, 68, 70, 71, 72, 73,
     76, 77, 78]
  | 19, 48 =>
    [0, 1, 2, 5, 6, 7, 8, 10, 12, 15, 16, 17, 20, 21, 22, 23, 26, 27, 28, 31, 33, 35, 37, 38,
     40, 41, 42, 43, 45, 48, 50, 51, 52, 55, 56, 57, 61, 62, 63, 65, 66, 70, 71, 72, 73, 75,
     76, 77]
  | 43, 50 =>
    [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29,
     30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55,
     56, 57, 58, 59]
  | 43, 49 =>
    [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29,
     30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55,
     56, 57, 58]
  | 43, 48 =>
    [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29,
     30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55,
     56, 57]
  | 67, 50 =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26,
     27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52,
     53, 54, 55]
  | 67, 49 =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
     25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51,
     52, 53, 54]
  | 67, 48 =>
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26,
     27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50,
     51, 52]
  | 163, 50 =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
     26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
     48, 49, 50]
  | 163, 49 =>
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
     47, 48, 49]
  | 163, 48 =>
    [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
     47, 48]
  | _, _ => []

/-- The ideal-admissible `Finset ℤ` of cardinality `k` and rational diameter at most
`table1Diameter Δ k` for `Δ ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}` and `k ∈ {50, 49, 48}`. -/
def table1Set (Δ k : ℕ) : Finset ℤ :=
  (table1NatList Δ k).toFinset.image Nat.cast

/-- Unfolding definition of `table1Set`. -/
theorem table1Set_def (Δ k : ℕ) :
    table1Set Δ k = (table1NatList Δ k).toFinset.image Nat.cast := by
  rfl

/-- Membership characterization for `table1Set`. -/
@[simp, grind =]
theorem mem_table1Set_iff {Δ k : ℕ} {x : ℤ} :
    x ∈ table1Set Δ k ↔ ∃ n ∈ table1NatList Δ k, (n : ℤ) = x := by
  simp [table1Set_def]

private theorem checkLineWitness_table1NatList_all :
    ∀ Δ ∈ ([3, 4, 7, 8, 11, 19, 43, 67, 163] : List ℕ),
      ∀ k ∈ ([50, 49, 48] : List ℕ),
        checkLineWitness Δ k (table1Diameter Δ k) (table1NatList Δ k) = true := by
  decide

private theorem checkLineWitness_table1NatList {Δ k : ℕ}
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hk : k ∈ ({50, 49, 48} : Finset ℕ)) :
    checkLineWitness Δ k (table1Diameter Δ k) (table1NatList Δ k) = true := by
  have hk_list : k ∈ ([50, 49, 48] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> decide
  exact checkLineWitness_table1NatList_all Δ
    (mem_heegnerList_of_mem_heegnerDiscriminants hΔ) k hk_list

/-- Every `table1Set Δ k` (`Δ ∈ TauCeti.heegnerDiscriminants`, `k ∈ {50, 49, 48}`) has exact
cardinality `k`. -/
theorem card_table1Set {Δ k : ℕ} (hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hk : k ∈ ({50, 49, 48} : Finset ℕ)) :
    (table1Set Δ k).card = k := by
  have h := checkLineWitness_table1NatList hΔ hk
  simp only [checkLineWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [table1Set_def, Finset.card_image_of_injective _ Nat.cast_injective,
    List.toFinset_card_of_nodup (nodup_of_isStrictlyIncreasing h.1.1.1.1), h.1.1.1.2]

/-- Every `table1Set Δ k` (`Δ ∈ TauCeti.heegnerDiscriminants`, `k ∈ {50, 49, 48}`) has pairwise
rational-integer diameter at most `table1Diameter Δ k`. -/
theorem abs_sub_le_table1Diameter {Δ k : ℕ} (hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hk : k ∈ ({50, 49, 48} : Finset ℕ)) :
    ∀ x ∈ table1Set Δ k, ∀ y ∈ table1Set Δ k, |x - y| ≤ (table1Diameter Δ k : ℤ) := by
  have h := checkLineWitness_table1NatList hΔ hk
  simp only [checkLineWitness, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_table1Set_iff.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_table1Set_iff.mp hy
  have ha_le : a ≤ table1Diameter Δ k := h.1.2 a ha
  have hb_le : b ≤ table1Diameter Δ k := h.1.2 b hb
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Every `table1Set Δ k` (`Δ ∈ TauCeti.heegnerDiscriminants`, `k ∈ {50, 49, 48}`) embeds via
`Int.cast` as an ideal-admissible finite subset of `𝓞 (heegnerField Δ)`. -/
theorem isIdealAdmissible_table1Set {Δ k : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hk : k ∈ ({50, 49, 48} : Finset ℕ)) :
    NumberField.RingOfIntegers.IsIdealAdmissible
      ((table1Set Δ k).image Int.cast : Finset (𝓞 (heegnerField Δ))) :=
  isIdealAdmissible_intCast_of_check hΔ (checkLineWitness_table1NatList hΔ hk)

private theorem natAbs_norm_intCast_heegnerField (Δ : ℕ) [NeZero Δ] (m : ℤ) :
    (Algebra.norm ℤ (m : 𝓞 (heegnerField Δ))).natAbs = m.natAbs ^ 2 := by
  have hnorm : Algebra.norm ℤ (algebraMap ℤ (𝓞 (heegnerField Δ)) m) =
      m ^ Module.finrank ℤ (𝓞 (heegnerField Δ)) :=
    Algebra.norm_algebraMap m
  rw [eq_intCast, RingOfIntegers.rank, finrank_heegnerField] at hnorm
  rw [hnorm, Int.natAbs_pow]

/-- For every `Δ ∈ TauCeti.heegnerDiscriminants` and `k ∈ {50, 49, 48}`, the algebraic norm
diameter of `(table1Set Δ k).image Int.cast` in `𝓞 (heegnerField Δ)` is at most
`(table1Diameter Δ k) ^ 2`. -/
theorem normDiam_table1Set_le {Δ k : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants) (hk : k ∈ ({50, 49, 48} : Finset ℕ)) :
    NumberField.RingOfIntegers.normDiam
      ((table1Set Δ k).image Int.cast : Finset (𝓞 (heegnerField Δ))) ≤
        table1Diameter Δ k ^ 2 := by
  rw [NumberField.RingOfIntegers.normDiam_le_iff]
  intro u hu v hv _
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  have hsub : (x : 𝓞 (heegnerField Δ)) - (y : 𝓞 (heegnerField Δ)) =
      ((x - y : ℤ) : 𝓞 (heegnerField Δ)) := (Int.cast_sub x y).symm
  rw [hsub, natAbs_norm_intCast_heegnerField]
  have habs := abs_sub_le_table1Diameter hΔ hk x hx y hy
  rw [abs_le] at habs
  have hnat : (x - y).natAbs ≤ table1Diameter Δ k := by omega
  exact Nat.pow_le_pow_left hnat 2

/-! ### 5. Bounded Rational-Shift Prime Pairs and Fixed-Element Scaling -/

private theorem infinite_prime_norm_int_shift_table1_fifty {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hVat : VatwaniLineSieveProperty (heegnerField Δ)) :
    {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧
      ∃ α : 𝓞 (heegnerField Δ), ∃ h : ℤ, 0 < h ∧ h ≤ (table1Diameter Δ 50 : ℤ) ∧
        (q.1 : ℤ) = Algebra.norm ℤ α ∧
        (q.2 : ℤ) = Algebra.norm ℤ (α + (h : 𝓞 (heegnerField Δ)))}.Infinite := by
  have hk : (50 : ℕ) ∈ ({50, 49, 48} : Finset ℕ) := by simp
  have hcard : 50 ≤ (table1Set Δ 50).card := (card_table1Set hΔ hk).ge
  exact infinite_prime_norm_int_shift_pairs_of_sieve hVat
    hcard (isIdealAdmissible_table1Set hΔ hk) (abs_sub_le_table1Diameter hΔ hk)

/-- **Bounded rational-shift Gaussian prime norms (`0 < |h| ≤ 136`)**: conditional on
`VatwaniLineSieveProperty (heegnerField 4)`, there are infinitely many pairs of distinct rational
primes `(p₁, p₂)` of the form `p₁ = a ^ 2 + b ^ 2` and `p₂ = (a + h) ^ 2 + b ^ 2` with
`a, b, h : ℤ` and `0 < |h| ≤ 136`. -/
theorem theorem_one_gaussian (hVat : VatwaniLineSieveProperty (heegnerField 4)) :
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ 136 ∧
        (p.1 : ℤ) = a ^ 2 + b ^ 2 ∧
        (p.2 : ℤ) = (a + h) ^ 2 + b ^ 2}.Infinite := by
  have h4 : (4 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  refine (infinite_prime_norm_int_shift_table1_fifty h4 hVat).mono ?_
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hlt, α, h, hh_pos, hh_le, hq₁, hq₂⟩
  let z : GaussianInt := ringOfIntegersFourEquivGaussianInt α
  have hα : α = ringOfIntegersFourEquivGaussianInt.symm z :=
    (ringOfIntegersFourEquivGaussianInt.symm_apply_apply α).symm
  have hshift : α + (h : 𝓞 (heegnerField 4)) =
      ringOfIntegersFourEquivGaussianInt.symm (z + (h : GaussianInt)) := by
    rw [map_add, ringOfIntegersFourEquivGaussianInt_symm_intCast, ← hα]
  refine ⟨hp₁, hp₂, ne_of_lt hlt, z.re, z.im, h, abs_pos.mpr (ne_of_gt hh_pos), ?_, ?_, ?_⟩
  · have hd : (table1Diameter 4 50 : ℤ) = 136 := rfl
    rw [abs_of_pos hh_pos]
    exact hh_le.trans_eq hd
  · rw [hq₁, hα, norm_ringOfIntegersFourEquivGaussianInt_symm]
  · rw [hq₂, hshift, norm_ringOfIntegersFourEquivGaussianInt_symm]
    simp

/-- **Bounded rational-shift prime norms in `ℤ[√-2]` (`0 < |h| ≤ 168`)**: conditional on
`VatwaniLineSieveProperty (heegnerField 8)`, there are infinitely many pairs of distinct rational
primes `(p₁, p₂)` of the form `p₁ = a ^ 2 + 2 * b ^ 2` and `p₂ = (a + h) ^ 2 + 2 * b ^ 2` with
`a, b, h : ℤ` and `0 < |h| ≤ 168`. -/
theorem theorem_one_disc_neg_eight (hVat : VatwaniLineSieveProperty (heegnerField 8)) :
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ 168 ∧
        (p.1 : ℤ) = a ^ 2 + 2 * b ^ 2 ∧
        (p.2 : ℤ) = (a + h) ^ 2 + 2 * b ^ 2}.Infinite := by
  have h8 : (8 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
  refine (infinite_prime_norm_int_shift_table1_fifty h8 hVat).mono ?_
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hlt, α, h, hh_pos, hh_le, hq₁, hq₂⟩
  let z : orderEight := ringOfIntegersEightEquiv α
  have hα : α = ringOfIntegersEightEquiv.symm z :=
    (ringOfIntegersEightEquiv.symm_apply_apply α).symm
  have hshift : α + (h : 𝓞 (heegnerField 8)) =
      ringOfIntegersEightEquiv.symm (z + (h : orderEight)) := by
    rw [map_add, ringOfIntegersEightEquiv_symm_intCast, ← hα]
  refine ⟨hp₁, hp₂, ne_of_lt hlt, z.re, z.im, h, abs_pos.mpr (ne_of_gt hh_pos), ?_, ?_, ?_⟩
  · have hd : (table1Diameter 8 50 : ℤ) = 168 := rfl
    rw [abs_of_pos hh_pos]
    exact hh_le.trans_eq hd
  · rw [hq₁, hα, norm_ringOfIntegersEightEquiv_symm]
  · rw [hq₂, hshift, norm_ringOfIntegersEightEquiv_symm]
    simp

/-- **Bounded rational-shift prime norms for all seven odd Heegner discriminants**: conditional on
`VatwaniLineSieveProperty (heegnerField Δ)`, for each `Δ ∈ {3, 7, 11, 19, 43, 67, 163}`
(corresponding to `d = shiuParam Δ ∈ {1, 2, 3, 5, 11, 17, 41}` and
`D = table1Diameter Δ 50 ∈ {93, 126, 100, 80, 59, 55, 50}`), there are infinitely many pairs of
distinct rational primes `(p₁, p₂)` of the form `p₁ = a ^ 2 - a * b + d * b ^ 2` and
`p₂ = (a + h) ^ 2 - (a + h) * b + d * b ^ 2` with `a, b, h : ℤ` and `0 < |h| ≤ D`. -/
theorem theorem_one_odd {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ ({3, 7, 11, 19, 43, 67, 163} : Finset ℕ))
    (hVat : VatwaniLineSieveProperty (heegnerField Δ)) :
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ (table1Diameter Δ 50 : ℤ) ∧
        (p.1 : ℤ) = a ^ 2 - a * b + shiuParam Δ * b ^ 2 ∧
        (p.2 : ℤ) = (a + h) ^ 2 - (a + h) * b + shiuParam Δ * b ^ 2}.Infinite := by
  have hodd : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hΔ
  have hheeg : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hodd
  refine (infinite_prime_norm_int_shift_table1_fifty hheeg hVat).mono ?_
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hlt, α, h, hh_pos, hh_le, hq₁, hq₂⟩
  let z : shiuOrder Δ := ringOfIntegersShiuOrderEquiv hsf h4 α
  have hα : α = (ringOfIntegersShiuOrderEquiv hsf h4).symm z :=
    ((ringOfIntegersShiuOrderEquiv hsf h4).symm_apply_apply α).symm
  have hshift : α + (h : 𝓞 (heegnerField Δ)) =
      (ringOfIntegersShiuOrderEquiv hsf h4).symm (z + (h : shiuOrder Δ)) := by
    rw [map_add, ringOfIntegersShiuOrderEquiv_symm_intCast, ← hα]
  refine ⟨hp₁, hp₂, ne_of_lt hlt, z.re, z.im, h, abs_pos.mpr (ne_of_gt hh_pos), ?_, ?_, ?_⟩
  · rwa [abs_of_pos hh_pos]
  · rw [hq₁, hα, norm_ringOfIntegersShiuOrderEquiv_symm]
  · rw [hq₂, hshift, norm_ringOfIntegersShiuOrderEquiv_symm]
    simp

/-- **Combined bounded rational-shift prime-norm pairs across all nine class-number-one imaginary
quadratic fields**: conditional on `VatwaniLineSieveProperty (heegnerField Δ)` for all
`Δ ∈ TauCeti.heegnerDiscriminants`:
1. infinitely many prime pairs `a ^ 2 + b ^ 2` and `(a + h) ^ 2 + b ^ 2` with `0 < |h| ≤ 136`;
2. infinitely many prime pairs `a ^ 2 + 2 * b ^ 2` and `(a + h) ^ 2 + 2 * b ^ 2` with
   `0 < |h| ≤ 168`;
3. for each `(d, D)` in `[(1, 93), (2, 126), (3, 100), (5, 80), (11, 59), (17, 55), (41, 50)]`,
   infinitely many prime pairs `a ^ 2 - a * b + d * b ^ 2` and
   `(a + h) ^ 2 - (a + h) * b + d * b ^ 2` with `0 < |h| ≤ D`. -/
theorem theorem_one
    (hVat : ∀ (Δ : ℕ) [NeZero Δ], Δ ∈ TauCeti.heegnerDiscriminants →
      VatwaniLineSieveProperty (heegnerField Δ)) :
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ 136 ∧
        (p.1 : ℤ) = a ^ 2 + b ^ 2 ∧
        (p.2 : ℤ) = (a + h) ^ 2 + b ^ 2}.Infinite ∧
    {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
      ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ 168 ∧
        (p.1 : ℤ) = a ^ 2 + 2 * b ^ 2 ∧
        (p.2 : ℤ) = (a + h) ^ 2 + 2 * b ^ 2}.Infinite ∧
    ∀ pair ∈ ([(1, 93), (2, 126), (3, 100), (5, 80), (11, 59), (17, 55), (41, 50)] :
        List (ℤ × ℕ)),
      {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧ p.1 ≠ p.2 ∧
        ∃ a b h : ℤ, 0 < |h| ∧ |h| ≤ (pair.2 : ℤ) ∧
          (p.1 : ℤ) = a ^ 2 - a * b + pair.1 * b ^ 2 ∧
          (p.2 : ℤ) = (a + h) ^ 2 - (a + h) * b + pair.1 * b ^ 2}.Infinite := by
  refine ⟨theorem_one_gaussian (hVat 4 (by simp)),
    theorem_one_disc_neg_eight (hVat 8 (by simp)), ?_⟩
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact theorem_one_odd (Δ := 3) (by simp) (hVat 3 (by simp))
  · exact theorem_one_odd (Δ := 7) (by simp) (hVat 7 (by simp))
  · exact theorem_one_odd (Δ := 11) (by simp) (hVat 11 (by simp))
  · exact theorem_one_odd (Δ := 19) (by simp) (hVat 19 (by simp))
  · exact theorem_one_odd (Δ := 43) (by simp) (hVat 43 (by simp))
  · exact theorem_one_odd (Δ := 67) (by simp) (hVat 67 (by simp))
  · exact theorem_one_odd (Δ := 163) (by simp) (hVat 163 (by simp))

/-- **Fixed-element scaling for ideal-admissible integer shift sets**: conditional on
`VatwaniLineSieveProperty (heegnerField Δ)`, for any Heegner discriminant
`Δ ∈ TauCeti.heegnerDiscriminants`, nonzero algebraic integer `γ : 𝓞 (heegnerField Δ)`, and
ideal-admissible integer shift set `S : Finset ℤ` with `50 ≤ S.card` and pairwise diameter `≤ D`,
there are infinitely many pairs of distinct prime elements `(π₁, π₂)` in `𝓞 (heegnerField Δ)` whose
difference is a nonzero integer multiple `π₁ - π₂ = γ * h` (`0 < |h| ≤ D`) with
`(Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ (Algebra.norm ℤ γ).natAbs * D ^ 2`. -/
theorem infinite_prime_pairs_mul_int_shift_of_isIdealAdmissible {Δ D : ℕ} [NeZero Δ]
    (_hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hVat : VatwaniLineSieveProperty (heegnerField Δ))
    {γ : 𝓞 (heegnerField Δ)} (hγ : γ ≠ 0)
    {S : Finset ℤ} (hcard : 50 ≤ S.card)
    (hadm : NumberField.RingOfIntegers.IsIdealAdmissible
      (S.image Int.cast : Finset (𝓞 (heegnerField Δ))))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ (D : ℤ)) :
    {p : 𝓞 (heegnerField Δ) × 𝓞 (heegnerField Δ) |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
        (∃ h : ℤ, 0 < |h| ∧ |h| ≤ (D : ℤ) ∧ p.1 - p.2 = γ * (h : 𝓞 (heegnerField Δ))) ∧
        (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤ (Algebra.norm ℤ γ).natAbs * D ^ 2}.Infinite := by
  classical
  intro hfin
  let K := heegnerField Δ
  let H₀ : Finset (𝓞 K) := S.image Int.cast
  let H : Finset (𝓞 K) := H₀.image (γ * ·)
  have hinj_int : Function.Injective (Int.cast : ℤ → 𝓞 K) := fun a b hab =>
    Int.cast_injective (α := K) (by simpa using congrArg (algebraMap (𝓞 K) K) hab)
  have hHcard : 50 ≤ H.card := by
    dsimp only [H, H₀]
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hγ),
      Finset.card_image_of_injective _ hinj_int]
    exact hcard
  have hHadm : NumberField.RingOfIntegers.IsIdealAdmissible H := hadm.image_mul_left hγ
  let anchors : Finset (𝓞 K) :=
    hfin.toFinset.biUnion fun p => H.image fun y => p.1 - y
  let N : ℕ := anchors.sup (fun x => (Algebra.norm ℤ x).natAbs) + 1
  obtain ⟨α, y₁, hy₁, y₂, hy₂, hne_y, hN, hpr₁, hpr₂⟩ := hVat.2 hHcard hHadm N
  let π₁ : 𝓞 K := α + y₁
  let π₂ : 𝓞 K := α + y₂
  have hne : π₁ ≠ π₂ := fun heq => hne_y (add_left_cancel heq)
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := Finset.mem_image.mp hy₁
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := Finset.mem_image.mp hy₂
  obtain ⟨x₁, hx₁S, rfl⟩ := Finset.mem_image.mp hu₁
  obtain ⟨x₂, hx₂S, rfl⟩ := Finset.mem_image.mp hu₂
  let h : ℤ := x₁ - x₂
  have hdiff : π₁ - π₂ = γ * (h : 𝓞 K) := by
    have hsub : π₁ - π₂ = y₁ - y₂ := by
      dsimp only [π₁, π₂]
      ring
    rw [hsub, ← hu₁_eq, ← hu₂_eq]
    dsimp only [h]
    push_cast
    ring
  have hh0 : h ≠ 0 := by
    intro hzero
    apply hne
    rw [← sub_eq_zero, hdiff, hzero, Int.cast_zero, mul_zero]
  have hh_le : |h| ≤ (D : ℤ) := hdiam x₁ hx₁S x₂ hx₂S
  have hnorm_le : (Algebra.norm ℤ (π₁ - π₂)).natAbs ≤ (Algebra.norm ℤ γ).natAbs * D ^ 2 := by
    rw [hdiff, map_mul, Int.natAbs_mul, natAbs_norm_intCast_heegnerField]
    have hh_bounds := abs_le.mp hh_le
    have hnat : h.natAbs ≤ D := by omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnat 2)
  have hmem_pair : (π₁, π₂) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨hpr₁, hpr₂, hne, ⟨h, abs_pos.mpr hh0, hh_le, hdiff⟩, hnorm_le⟩
  have hα_mem : α ∈ anchors := by
    refine Finset.mem_biUnion.mpr ⟨(π₁, π₂), hmem_pair, ?_⟩
    exact Finset.mem_image.mpr ⟨y₁, hy₁, add_sub_cancel_right α y₁⟩
  have hα_le : (Algebra.norm ℤ α).natAbs ≤ anchors.sup (fun x => (Algebra.norm ℤ x).natAbs) :=
    Finset.le_sup (f := fun x : 𝓞 K => (Algebra.norm ℤ x).natAbs) hα_mem
  omega

/-- Specialization of fixed-element scaling to `table1Set Δ 50`: conditional on
`VatwaniLineSieveProperty (heegnerField Δ)`, for every `Δ ∈ TauCeti.heegnerDiscriminants` and
nonzero `γ : 𝓞 (heegnerField Δ)`, there are infinitely many distinct prime pairs `(π₁, π₂)` in
`𝓞 (heegnerField Δ)` differing by `γ * h` with `0 < |h| ≤ table1Diameter Δ 50` and norm
difference at most `(Algebra.norm ℤ γ).natAbs * (table1Diameter Δ 50) ^ 2`. -/
theorem infinite_prime_pairs_mul_int_shift_table1 {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ TauCeti.heegnerDiscriminants)
    (hVat : VatwaniLineSieveProperty (heegnerField Δ))
    {γ : 𝓞 (heegnerField Δ)} (hγ : γ ≠ 0) :
    {p : 𝓞 (heegnerField Δ) × 𝓞 (heegnerField Δ) |
      Prime p.1 ∧ Prime p.2 ∧ p.1 ≠ p.2 ∧
        (∃ h : ℤ, 0 < |h| ∧ |h| ≤ (table1Diameter Δ 50 : ℤ) ∧
          p.1 - p.2 = γ * (h : 𝓞 (heegnerField Δ))) ∧
        (Algebra.norm ℤ (p.1 - p.2)).natAbs ≤
          (Algebra.norm ℤ γ).natAbs * table1Diameter Δ 50 ^ 2}.Infinite := by
  have hk : (50 : ℕ) ∈ ({50, 49, 48} : Finset ℕ) := by simp
  exact infinite_prime_pairs_mul_int_shift_of_isIdealAdmissible hΔ hVat hγ
    (card_table1Set hΔ hk).ge (isIdealAdmissible_table1Set hΔ hk) (abs_sub_le_table1Diameter hΔ hk)

/-! ### 6. Discrepancy Witnesses for Sieving-Prime Lists and Rational Intervals -/

/-- In `𝓞 (heegnerField 7)`, the element corresponding to `-1 + 4 α_7 ∈ shiuOrder 7` generates a
nonzero prime ideal of absolute norm `37` (`(-1)^2 - (-1)*4 + 2*4^2 = 37`), confirming that `37`
splits in `ℚ(√-7)`. -/
theorem exists_prime_ideal_absNorm_37_heegnerField_seven :
    ∃ P : Ideal (𝓞 (heegnerField 7)), P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = 37 := by
  obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
  let π : 𝓞 (heegnerField 7) := (ringOfIntegersShiuOrderEquiv hsf h4).symm ⟨-1, 4⟩
  have hnorm : (Algebra.norm ℤ π).natAbs = 37 := by
    rw [norm_ringOfIntegersShiuOrderEquiv_symm]
    decide
  have hpr : Prime π :=
    NumberField.RingOfIntegers.prime_of_natPrime_natAbs_norm (by rw [hnorm]; decide)
  refine ⟨Ideal.span ({π} : Set (𝓞 (heegnerField 7))),
    Ideal.span_singleton_eq_bot.not.mpr hpr.ne_zero,
    (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr, ?_⟩
  rwa [Ideal.absNorm_span_singleton]

/-- In `𝓞 (heegnerField 43)`, the element corresponding to `1 + 2 α_{43} ∈ shiuOrder 43` generates
a nonzero prime ideal of absolute norm `43` (`1^2 - 1*2 + 11*2^2 = 43`), confirming that `43`
ramifies in `ℚ(√-43)`. -/
theorem exists_prime_ideal_absNorm_43_heegnerField_fortythree :
    ∃ P : Ideal (𝓞 (heegnerField 43)), P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = 43 := by
  obtain ⟨hsf, h4⟩ :=
    squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inr (.inr (.inr (.inl rfl)))))
  let π : 𝓞 (heegnerField 43) := (ringOfIntegersShiuOrderEquiv hsf h4).symm ⟨1, 2⟩
  have hnorm : (Algebra.norm ℤ π).natAbs = 43 := by
    rw [norm_ringOfIntegersShiuOrderEquiv_symm]
    decide
  have hpr : Prime π :=
    NumberField.RingOfIntegers.prime_of_natPrime_natAbs_norm (by rw [hnorm]; decide)
  refine ⟨Ideal.span ({π} : Set (𝓞 (heegnerField 43))),
    Ideal.span_singleton_eq_bot.not.mpr hpr.ne_zero,
    (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr, ?_⟩
  rwa [Ideal.absNorm_span_singleton]

/-- Explicit `50`-element counterexample showing necessity of `37` when sieving rational integers
in `𝓞 (heegnerField 7)`: the multiples `{2 * 7 * 11 * 23 * 29 * 43 * m | m < 50}` occupy a single
residue class (`0`) modulo every prime in `{2, 7, 11, 23, 29, 43}`, yet cover all `37` residue
classes modulo `37` and therefore fail `IsIdealAdmissible` in `𝓞 (heegnerField 7)`. -/
theorem not_isIdealAdmissible_primorial_seven_without_37 :
    let M : ℤ := 2 * 7 * 11 * 23 * 29 * 43
    let S : Finset ℤ := (Finset.range 50).image fun m : ℕ => M * (m : ℤ)
    S.card = 50 ∧
      (∀ p ∈ ({2, 7, 11, 23, 29, 43} : Finset ℕ), (S.image (· % (p : ℤ))).card < p) ∧
      ¬ NumberField.RingOfIntegers.IsIdealAdmissible
        (S.image Int.cast : Finset (𝓞 (heegnerField 7))) := by
  intro M S
  have hcard_mod :
      S.card = 50 ∧
        (∀ p ∈ ({2, 7, 11, 23, 29, 43} : Finset ℕ), (S.image (· % (p : ℤ))).card < p) ∧
        (S.image (· % ((37 : ℕ) : ℤ))).card = 37 := by
    decide
  refine ⟨hcard_mod.1, hcard_mod.2.1, fun hadm => ?_⟩
  rw [NumberField.RingOfIntegers.isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq,
    hcard_mod.1] at hadm
  have hlt := hadm 37 (by decide) (by decide) exists_prime_ideal_absNorm_37_heegnerField_seven
  exact absurd hcard_mod.2.2 (ne_of_lt hlt)

/-- Explicit `50`-element counterexample showing necessity of `43` when sieving rational integers
in `𝓞 (heegnerField 43)`: the multiples `{11 * 13 * 17 * 23 * 31 * 41 * 47 * m | m < 50}` occupy a
single residue class (`0`) modulo every prime in `{11, 13, 17, 23, 31, 41, 47}`, yet cover all `43`
residue classes modulo `43` and therefore fail `IsIdealAdmissible` in `𝓞 (heegnerField 43)`. -/
theorem not_isIdealAdmissible_primorial_fortythree_without_43 :
    let M : ℤ := 11 * 13 * 17 * 23 * 31 * 41 * 47
    let S : Finset ℤ := (Finset.range 50).image fun m : ℕ => M * (m : ℤ)
    S.card = 50 ∧
      (∀ p ∈ ({11, 13, 17, 23, 31, 41, 47} : Finset ℕ), (S.image (· % (p : ℤ))).card < p) ∧
      ¬ NumberField.RingOfIntegers.IsIdealAdmissible
        (S.image Int.cast : Finset (𝓞 (heegnerField 43))) := by
  intro M S
  have hcard_mod :
      S.card = 50 ∧
        (∀ p ∈ ({11, 13, 17, 23, 31, 41, 47} : Finset ℕ), (S.image (· % (p : ℤ))).card < p) ∧
        (S.image (· % ((43 : ℕ) : ℤ))).card = 43 := by
    decide
  refine ⟨hcard_mod.1, hcard_mod.2.1, fun hadm => ?_⟩
  rw [NumberField.RingOfIntegers.isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq,
    hcard_mod.1] at hadm
  have hlt := hadm 43 (by decide) (by decide)
    exists_prime_ideal_absNorm_43_heegnerField_fortythree
  exact absurd hcard_mod.2.2 (ne_of_lt hlt)

private theorem card_filter_Ico_eq_range (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico a b).filter P).card =
      ((Finset.range (b - a)).filter fun i => P (a + i)).card := by
  have heq : Finset.Ico a b =
      (Finset.range (b - a)).map ⟨fun i => a + i, add_right_injective a⟩ := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨x - a, by omega, by omega⟩, fun ⟨i, hi, hxi⟩ => by omega⟩
  rw [heq, Finset.filter_map, Finset.card_map]
  congr 1

private theorem card_filter_Icc_eq_range (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc a b).filter P).card =
      ((Finset.range (b + 1 - a)).filter fun i => P (a + i)).card := by
  have heq : Finset.Icc a b =
      (Finset.range (b + 1 - a)).map ⟨fun i => a + i, add_right_injective a⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hx => ⟨x - a, by omega, by omega⟩, fun ⟨i, hi, hxi⟩ => by omega⟩
  rw [heq, Finset.filter_map, Finset.card_map]
  congr 1

/-- Exact coprime count on `[68917, 69053]` (`Δ = 4`): the closed interval `Finset.Icc 68917 69053`
has `137` integers, of which `45` are coprime to `2 * 5 * 13 * 17 * 29 * 37 * 41` (and `44` on the
half-open interval `Finset.Ico 68917 69053`). -/
theorem appendix_interval_four_coprime_count :
    (Finset.Icc 68917 69053).card = 137 ∧
      ((Finset.Icc 68917 69053).filter fun n =>
        Nat.Coprime n (2 * 5 * 13 * 17 * 29 * 37 * 41)).card = 45 ∧
      ((Finset.Ico 68917 69053).filter fun n =>
        Nat.Coprime n (2 * 5 * 13 * 17 * 29 * 37 * 41)).card = 44 := by
  rw [Nat.card_Icc, card_filter_Icc_eq_range, card_filter_Ico_eq_range]
  decide

/-- Exact coprime counts on `[43595, 43722]` (`Δ = 7`): `Finset.Ico 43595 43722` has `127` integers
(`Finset.Icc 43595 43722` has `128`), and on both intervals `50` integers are coprime to
`2 * 7 * 11 * 23 * 29 * 43` whereas `48` are coprime when including the split prime `37`. -/
theorem appendix_interval_seven_coprime_count :
    (Finset.Ico 43595 43722).card = 127 ∧
      ((Finset.Ico 43595 43722).filter fun n =>
        Nat.Coprime n (2 * 7 * 11 * 23 * 29 * 43)).card = 50 ∧
      ((Finset.Icc 43595 43722).filter fun n =>
        Nat.Coprime n (2 * 7 * 11 * 23 * 29 * 43)).card = 50 ∧
      ((Finset.Ico 43595 43722).filter fun n =>
        Nat.Coprime n (2 * 7 * 11 * 23 * 29 * 37 * 43)).card = 48 ∧
      ((Finset.Icc 43595 43722).filter fun n =>
        Nat.Coprime n (2 * 7 * 11 * 23 * 29 * 37 * 43)).card = 48 := by
  rw [Nat.card_Ico, card_filter_Ico_eq_range, card_filter_Icc_eq_range,
    card_filter_Ico_eq_range, card_filter_Icc_eq_range]
  decide

/-- Exact interval and coprime counts for `Δ = 19`: `663052 < 663071` so
`Finset.Icc 663071 663052 = ∅`, while the `81`-integer interval `Finset.Icc 663071 663151` (and
`Finset.Ico 663071 663152`) contains `48` integers coprime to
`5 * 7 * 11 * 17 * 19 * 23 * 43 * 47`. -/
theorem appendix_interval_nineteen_coprime_count :
    663052 < 663071 ∧
      Finset.Icc 663071 663052 = ∅ ∧
      (Finset.Icc 663071 663151).card = 81 ∧
      ((Finset.Icc 663071 663151).filter fun n =>
        Nat.Coprime n (5 * 7 * 11 * 17 * 19 * 23 * 43 * 47)).card = 48 ∧
      ((Finset.Ico 663071 663152).filter fun n =>
        Nat.Coprime n (5 * 7 * 11 * 17 * 19 * 23 * 43 * 47)).card = 48 := by
  refine ⟨by decide, Finset.Icc_eq_empty_of_lt (by decide), ?_⟩
  rw [Nat.card_Icc, card_filter_Icc_eq_range, card_filter_Ico_eq_range]
  decide

/-- Exact interval and coprime counts on `[11306531, 11306591]` (`Δ = 43`): the half-open interval
`Finset.Ico 11306531 11306591` has `60` integers with `50` coprime to
`11 * 13 * 17 * 23 * 31 * 41 * 47` and `49` coprime when including `43`, whereas the closed
interval `Finset.Icc 11306531 11306591` has `61` integers (`50` coprime when including `43`). -/
theorem appendix_interval_fortythree_coprime_count :
    (Finset.Ico 11306531 11306591).card = 60 ∧
      ((Finset.Ico 11306531 11306591).filter fun n =>
        Nat.Coprime n (11 * 13 * 17 * 23 * 31 * 41 * 47)).card = 50 ∧
      ((Finset.Ico 11306531 11306591).filter fun n =>
        Nat.Coprime n (11 * 13 * 17 * 23 * 31 * 41 * 43 * 47)).card = 49 ∧
      (Finset.Icc 11306531 11306591).card = 61 ∧
      ((Finset.Icc 11306531 11306591).filter fun n =>
        Nat.Coprime n (11 * 13 * 17 * 23 * 31 * 41 * 43 * 47)).card = 50 := by
  rw [Nat.card_Ico, Nat.card_Icc, card_filter_Ico_eq_range,
    card_filter_Ico_eq_range, card_filter_Icc_eq_range]
  decide

/-- Exact coprime counts on the remaining five rational intervals (`Δ ∈ {3, 8, 11, 67, 163}`):
half-open intervals `[24943, 25037)`, `[426043, 426212)`, `[1525297, 1525398)`, and
`[2462507, 2462563)` each contain `50` coprime integers of lengths `94, 169, 101, 56`, while for
`Δ = 163` `[830591, 830642)` has `51` integers (`49` coprime) and `[830591, 830642]` has `52`
integers (`50` coprime). -/
theorem appendix_other_intervals_coprime_count :
    ((Finset.Ico 24943 25037).filter fun n =>
      Nat.Coprime n (3 * 7 * 13 * 19 * 31 * 37 * 43)).card = 50 ∧
    ((Finset.Ico 426043 426212).filter fun n =>
      Nat.Coprime n (2 * 3 * 11 * 17 * 19 * 41 * 43)).card = 50 ∧
    ((Finset.Ico 1525297 1525398).filter fun n =>
      Nat.Coprime n (3 * 5 * 11 * 23 * 31 * 37 * 47)).card = 50 ∧
    ((Finset.Ico 2462507 2462563).filter fun n =>
      Nat.Coprime n (17 * 19 * 23 * 29 * 37 * 47)).card = 50 ∧
    ((Finset.Ico 830591 830642).filter fun n =>
      Nat.Coprime n (41 * 43 * 47)).card = 49 ∧
    ((Finset.Icc 830591 830642).filter fun n =>
      Nat.Coprime n (41 * 43 * 47)).card = 50 := by
  rw [card_filter_Ico_eq_range, card_filter_Ico_eq_range, card_filter_Ico_eq_range,
    card_filter_Ico_eq_range, card_filter_Ico_eq_range, card_filter_Icc_eq_range]
  decide

end Papers.arxiv_2610_34556
