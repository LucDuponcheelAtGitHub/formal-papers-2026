module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2610_31475.FastPolyVerify
public import Papers.arxiv_2610_31475.IncrementalVerify
public import Papers.arxiv_2610_31475.NullspacePrimes
public import Papers.arxiv_2610_31475.SuperNullspacePrimes

import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2610_31475.Foundations
import Papers.arxiv_2610_31475.RangeExhaustion01
import Papers.arxiv_2610_31475.RangeExhaustion02
import Papers.arxiv_2610_31475.RangeExhaustion03
import Papers.arxiv_2610_31475.RangeExhaustion04
import Papers.arxiv_2610_31475.RangeExhaustion05
import Papers.arxiv_2610_31475.RangeExhaustion06
import Papers.arxiv_2610_31475.RangeExhaustion07
import Papers.arxiv_2610_31475.RangeExhaustion08
import Papers.arxiv_2610_31475.RangeExhaustion09
import Papers.arxiv_2610_31475.RangeExhaustion10
import Papers.arxiv_2610_31475.RangeExhaustion11
import Papers.arxiv_2610_31475.RangeExhaustion12
import Papers.arxiv_2610_31475.RangeExhaustion13
import Papers.arxiv_2610_31475.RangeExhaustion14
import Papers.arxiv_2610_31475.RangeExhaustion15
import Papers.arxiv_2610_31475.RangeExhaustion16
import Papers.arxiv_2610_31475.RangeExhaustion17
import Papers.arxiv_2610_31475.RangeExhaustion18
import Papers.arxiv_2610_31475.RangeExhaustion19
import Papers.arxiv_2610_31475.RangeExhaustion20
import Papers.arxiv_2610_31475.RangeExhaustion21
import Papers.arxiv_2610_31475.RangeExhaustion22
import Papers.arxiv_2610_31475.RangeExhaustion23
import Papers.arxiv_2610_31475.RangeExhaustion24
import Papers.arxiv_2610_31475.RangeExhaustion25
import Papers.arxiv_2610_31475.RangeExhaustion26
import Papers.arxiv_2610_31475.RangeExhaustion27
import Papers.arxiv_2610_31475.RangeExhaustion28
import Papers.arxiv_2610_31475.RangeExhaustion29
import Papers.arxiv_2610_31475.RangeExhaustion30
import Papers.arxiv_2610_31475.RangeExhaustion31
import Papers.arxiv_2610_31475.RangeExhaustion32

/-!
# Small Nullspace-Primes, Super Nullspace-Primes, Section 3 Updates, and Numerical Verifications

Complete verification of all concrete nullspace-prime and super nullspace-prime classifications
below `10,000` from William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*
(`arXiv:2610.31475v3`, Sections 2–3), together with numerical verifications and counterexamples:

1. **Exhaustive nonexistence below `1000` and below `10,000`**:
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_lt_thousand_of_not_dvd` and
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_lt_tenThousand_of_not_dvd`.
2. **All `18` nullspace-primes `< 10,000`**:
   `Papers.arxiv_2610_31475.nullspacePrimes_lt_thousand_iff` (`< 1000`) and
   `Papers.arxiv_2610_31475.nullspacePrimes_lt_tenThousand_iff` (`< 10,000`:
   `5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683, 2047, 2731, 2979, 3277, 3641, 8191`).
3. **Non-nullspace-primality of `513`, `2049`, and `8193`**:
   `Papers.arxiv_2610_31475.not_isNullspacePrime_513`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_2049`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_8193`.
4. **Non-super nullspace-primes `< 10,000` and negative answer to Question 3**:
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_six`,
   `Papers.arxiv_2610_31475.not_questionThree`,
   `Papers.arxiv_2610_31475.nonSuperNullspacePrimes_lt_tenThousand_iff`, and
   `Papers.arxiv_2610_31475.not_sectionThree_nonSuper_list_complete` (repairing the omission of
   `2979` from the Section 3 list).
5. **Super nullspace-primes `< 10,000` (including the first seven `5, 17, 31, 33, 127, 257, 683`)**:
   `Papers.arxiv_2610_31475.superNullspacePrimes_lt_thousand_iff` and
   `Papers.arxiv_2610_31475.superNullspacePrimes_lt_tenThousand_iff`.
6. **Section 2 numerical verifications and counterexamples**:
   `Papers.arxiv_2610_31475.not_fermat_form_next_nullspacePrime_65537`,
   `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_32678_sq`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_32679`, and
   `Papers.arxiv_2610_31475.not_isNullspacePrime_32769`.

## Source correspondence

* `prime2.tex` (`arXiv:2610.31475v3`, Sections 2–3): list of nullspace-primes `< 1000`,
  non-nullspace-primality of `513, 2049, 8193`, and Section 3 Updates (`Question 3` answered in the
  negative; all `18` nullspace-primes `< 10,000`; first seven super nullspace-primes; non-super
  nullspace-primes `< 10,000`).

## Formalization notes

* Section 2 (`prime2.tex:169`): states that after `33` and `129`, the next smallest
  nullspace-prime of the form `2 ^ n + 1` is `65,537`, overlooking the Fermat prime
  `257 = 2 ^ 8 + 1` (`129 < 257 < 65537`), proved nullspace-prime (and super nullspace-prime) in
  `isNullspacePrime_twoHundredFiftySeven` and `not_fermat_form_next_nullspacePrime_65537`.
* Section 2 (`prime2.tex:179`): the active text in `prime2.tex` (v3) already correctly states
  that `32,679` is not a nullspace-prime because no `32,678 × 32,678` nullspace matrix exists
  (an earlier sentence claiming `32,679` is nullspace-prime is commented out in `prime2.tex`).
  We formally verify this in `not_existsNullspaceMatrix_32678_sq` and
  `not_isNullspacePrime_32679`, and also show that its digit-transposed neighbor
  `32,769 = 2 ^ 15 + 1` is not nullspace-prime (`not_isNullspacePrime_32769`, since `33 ∣ 32769`).
* Section 3 (`prime2.tex:252`): lists the non-super nullspace-primes `< 10,000` as
  `6, 63, 129, 171, 511, 2047, 3277, 3641`, omitting `2979 = 3 × 993`. Since
  `testFibDiv 42779 993 2979 = true` (`X^15 + X^13 + X^10 + X^9 + X^8 + X^4 + X^3 + X + 1` divides
  both `F_993(X)` and `F_2979(X + 1)` over `ZMod 2`), a `992 × 2978` nullspace matrix exists,
  so `¬ IsSuperNullspacePrime 2979` (`not_sectionThree_nonSuper_list_complete`).
-/

public section

open PaperLib

namespace Papers.arxiv_2610_31475

section RangeExhaustion

private theorem checkRange_2_256 : checkRangeNonDiv 2 256 8 = true := by decide
private theorem checkRange_256_384 : checkRangeNonDiv 256 384 7 = true := by decide
private theorem checkRange_384_512 : checkRangeNonDiv 384 512 7 = true := by decide
private theorem checkRange_512_600 : checkRangeNonDiv 512 600 7 = true := by decide
private theorem checkRange_600_700 : checkRangeNonDiv 600 700 7 = true := by decide
private theorem checkRange_700_800 : checkRangeNonDiv 700 800 7 = true := by decide
private theorem checkRange_800_900 : checkRangeNonDiv 800 900 7 = true := by decide
private theorem checkRange_900_1000 : checkRangeNonDiv 900 1000 7 = true := by decide

/-- No integer `n < 1000` not divisible by any element of
`smallNullspacePrimes = [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683]` admits an
`(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_lt_thousand_of_not_dvd {n : ℕ} (hn : n < 1000)
    (hndvd : ∀ p ∈ smallNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · rcases eq_or_ne n 1 with rfl | hn1
    · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
    · have h2 : 2 ≤ n := by omega
      by_cases h256 : n < 256
      · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
          checkRange_2_256 n h2 h256 hndvd
      · by_cases h384 : n < 384
        · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
            checkRange_256_384 n (by omega) h384 hndvd
        · by_cases h512 : n < 512
          · exact not_existsNullspaceMatrix_of_checkRangeNonDiv (by decide) (by decide) (by decide)
              checkRange_384_512 n (by omega) h512 hndvd
          · by_cases h600 : n < 600
            · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                (by decide) (by decide) (by decide) checkRange_512_600 n (by omega) h600 hndvd
            · by_cases h700 : n < 700
              · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                  (by decide) (by decide) (by decide) checkRange_600_700 n (by omega) h700 hndvd
              · by_cases h800 : n < 800
                · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                    (by decide) (by decide) (by decide) checkRange_700_800 n (by omega) h800 hndvd
                · by_cases h900 : n < 900
                  · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                      (by decide) (by decide) (by decide) checkRange_800_900 n (by omega) h900 hndvd
                  · exact not_existsNullspaceMatrix_of_checkRangeNonDiv
                      (by decide) (by decide) (by decide) checkRange_900_1000 n (by omega) hn hndvd

private lemma isNullspacePrime_of_properDivisors_lt_thousand {n : ℕ}
    (hex : Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1))
    (hprop : ∀ m ∈ Nat.properDivisors n,
      m < 1000 ∧ ∀ p ∈ smallNullspacePrimes, ¬ p ∣ m) :
    IsNullspacePrime n := by
  rw [isNullspacePrime_iff]
  refine ⟨hex, fun m hm hlt ↦ ?_⟩
  obtain ⟨hm_lt, hndvd⟩ := hprop m (Nat.mem_properDivisors.mpr ⟨hm, hlt⟩)
  exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd hm_lt hndvd

end RangeExhaustion

section ConcreteNullspacePrimes

/-- `5` is a nullspace-prime. -/
theorem isNullspacePrime_five : IsNullspacePrime 5 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩ (by decide)

/-- `6` is a nullspace-prime. -/
theorem isNullspacePrime_six : IsNullspacePrime 6 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 6) (by decide : 2 ≤ 6)
      (by decide : testFibDiv 6 6 6 = true))
    (by decide)

/-- `17` is a nullspace-prime. -/
theorem isNullspacePrime_seventeen : IsNullspacePrime 17 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq (by decide : 4 ≤ 4))
    (by decide)

/-- `31` is a nullspace-prime. -/
theorem isNullspacePrime_thirtyOne : IsNullspacePrime 31 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 5))
    (by decide)

/-- `33` is a nullspace-prime. -/
theorem isNullspacePrime_thirtyThree : IsNullspacePrime 33 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 33) (by decide : 2 ≤ 33)
      (by decide : testFibDiv 47 33 33 = true))
    (by decide)

/-- `127` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredTwentySeven : IsNullspacePrime 127 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 7))
    (by decide)

/-- `129` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredTwentyNine : IsNullspacePrime 129 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 129) (by decide : 2 ≤ 129)
      (by decide : testFibDiv 143 129 129 = true))
    (by decide)

/-- `171` is a nullspace-prime. -/
theorem isNullspacePrime_oneHundredSeventyOne : IsNullspacePrime 171 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 171) (by decide : 2 ≤ 171)
      (by decide : testFibDiv 587 171 171 = true))
    (by decide)

/-- `257` is a nullspace-prime. -/
theorem isNullspacePrime_twoHundredFiftySeven : IsNullspacePrime 257 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq (by decide : 4 ≤ 8))
    (by decide)

/-- `511` is a nullspace-prime. -/
theorem isNullspacePrime_fiveHundredEleven : IsNullspacePrime 511 :=
  isNullspacePrime_of_properDivisors_lt_thousand
    (by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 9))
    (by decide)

/-- `683` is a nullspace-prime. -/
theorem isNullspacePrime_sixHundredEightyThree : IsNullspacePrime 683 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 683) (by decide : 2 ≤ 683)
      (by decide : testFibDiv 2243 683 683 = true), fun m hm hlt ↦ ?_⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 683)).mp hm with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · omega

/-- `2047` is a nullspace-prime. -/
theorem isNullspacePrime_twoThousandFortySeven : IsNullspacePrime 2047 := by
  rw [isNullspacePrime_iff]
  refine ⟨by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 11),
    fun m hm hlt ↦ ?_⟩
  have hfac : m ∣ 23 * 89 := hm
  rcases (Nat.dvd_mul.mp hfac) with ⟨a, b, ha, hb, rfl⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 89)).mp hb with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · omega

private lemma existsNullspaceMatrix_of_mem_smallNullspacePrimes {p : ℕ}
    (hp : p ∈ smallNullspacePrimes) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (p - 1) (p - 1) := by
  rw [mem_smallNullspacePrimes_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isNullspacePrime_five.existsNullspaceMatrix
  · exact isNullspacePrime_six.existsNullspaceMatrix
  · exact isNullspacePrime_seventeen.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyOne.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_sixtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentySeven.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentyNine.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredSeventyOne.existsNullspaceMatrix
  · exact isNullspacePrime_twoHundredFiftySeven.existsNullspaceMatrix
  · exact isNullspacePrime_fiveHundredEleven.existsNullspaceMatrix
  · exact isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- Complete classification of nullspace-primes strictly below `1000`: an integer `n < 1000` is a
nullspace-prime if and only if `n ∈ {5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683}`. -/
theorem nullspacePrimes_lt_thousand_iff {n : ℕ} (hn : n < 1000) :
    IsNullspacePrime n ↔
      n ∈ ({5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683} : Finset ℕ) := by
  constructor
  · intro hnp
    have hn5 : 5 ≤ n := hnp.five_le
    have hex_p : ∃ p ∈ smallNullspacePrimes, p ∣ n := by
      by_contra hnone
      push Not at hnone
      exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd hn hnone hnp.existsNullspaceMatrix
    obtain ⟨p, hp_mem, hp_dvd⟩ := hex_p
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_eq : p = n := by
      by_contra hne
      exact hnp.not_existsNullspaceMatrix_of_proper_dvd hp_dvd (by omega)
        (existsNullspaceMatrix_of_mem_smallNullspacePrimes hp_mem)
    subst hp_eq
    rw [mem_smallNullspacePrimes_iff] at hp_mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp_mem
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isNullspacePrime_five
    · exact isNullspacePrime_six
    · exact isNullspacePrime_seventeen
    · exact isNullspacePrime_thirtyOne
    · exact isNullspacePrime_thirtyThree
    · exact isNullspacePrime_sixtyThree
    · exact isNullspacePrime_oneHundredTwentySeven
    · exact isNullspacePrime_oneHundredTwentyNine
    · exact isNullspacePrime_oneHundredSeventyOne
    · exact isNullspacePrime_twoHundredFiftySeven
    · exact isNullspacePrime_fiveHundredEleven
    · exact isNullspacePrime_sixHundredEightyThree

/-- `513` is not a nullspace-prime, since `171 ∣ 513` and a `170 × 170` nullspace matrix
exists. -/
theorem not_isNullspacePrime_513 : ¬ IsNullspacePrime 513 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 171 ∣ 513) (by decide : 171 < 513)
    isNullspacePrime_oneHundredSeventyOne.existsNullspaceMatrix

/-- `2049` is not a nullspace-prime, since `683 ∣ 2049` and a `682 × 682` nullspace matrix
exists. -/
theorem not_isNullspacePrime_2049 : ¬ IsNullspacePrime 2049 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 683 ∣ 2049) (by decide : 683 < 2049)
    isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- `8193` is not a nullspace-prime, since `2731 ∣ 8193` and a `2730 × 2730` nullspace matrix
exists. -/
theorem not_isNullspacePrime_8193 : ¬ IsNullspacePrime 8193 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 2731 ∣ 8193) (by decide : 2731 < 8193)
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 2731) (by decide : 2 ≤ 2731)
      (by decide : testFibDiv 9811 2731 2731 = true))

private lemma not_existsNullspaceMatrix_odd_ge_thousand_lt_tenThousand {n : ℕ}
    (hlo : 1000 ≤ n) (hhi : n < 10000) (hodd : n % 2 = 1)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  by_cases h1 : n < 2018
  · exact not_existsNullspaceMatrix_odd_Ico_1000_2018 hlo h1 hodd hndvd
  have hlo : 2018 ≤ n := by omega
  by_cases h2 : n < 2680
  · exact not_existsNullspaceMatrix_odd_Ico_2018_2680 hlo h2 hodd hndvd
  have hlo : 2680 ≤ n := by omega
  by_cases h3 : n < 3208
  · exact not_existsNullspaceMatrix_odd_Ico_2680_3208 hlo h3 hodd hndvd
  have hlo : 3208 ≤ n := by omega
  by_cases h4 : n < 3668
  · exact not_existsNullspaceMatrix_odd_Ico_3208_3668 hlo h4 hodd hndvd
  have hlo : 3668 ≤ n := by omega
  by_cases h5 : n < 4070
  · exact not_existsNullspaceMatrix_odd_Ico_3668_4070 hlo h5 hodd hndvd
  have hlo : 4070 ≤ n := by omega
  by_cases h6 : n < 4424
  · exact not_existsNullspaceMatrix_odd_Ico_4070_4424 hlo h6 hodd hndvd
  have hlo : 4424 ≤ n := by omega
  by_cases h7 : n < 4762
  · exact not_existsNullspaceMatrix_odd_Ico_4424_4762 hlo h7 hodd hndvd
  have hlo : 4762 ≤ n := by omega
  by_cases h8 : n < 5082
  · exact not_existsNullspaceMatrix_odd_Ico_4762_5082 hlo h8 hodd hndvd
  have hlo : 5082 ≤ n := by omega
  by_cases h9 : n < 5382
  · exact not_existsNullspaceMatrix_odd_Ico_5082_5382 hlo h9 hodd hndvd
  have hlo : 5382 ≤ n := by omega
  by_cases h10 : n < 5670
  · exact not_existsNullspaceMatrix_odd_Ico_5382_5670 hlo h10 hodd hndvd
  have hlo : 5670 ≤ n := by omega
  by_cases h11 : n < 5930
  · exact not_existsNullspaceMatrix_odd_Ico_5670_5930 hlo h11 hodd hndvd
  have hlo : 5930 ≤ n := by omega
  by_cases h12 : n < 6190
  · exact not_existsNullspaceMatrix_odd_Ico_5930_6190 hlo h12 hodd hndvd
  have hlo : 6190 ≤ n := by omega
  by_cases h13 : n < 6434
  · exact not_existsNullspaceMatrix_odd_Ico_6190_6434 hlo h13 hodd hndvd
  have hlo : 6434 ≤ n := by omega
  by_cases h14 : n < 6672
  · exact not_existsNullspaceMatrix_odd_Ico_6434_6672 hlo h14 hodd hndvd
  have hlo : 6672 ≤ n := by omega
  by_cases h15 : n < 6902
  · exact not_existsNullspaceMatrix_odd_Ico_6672_6902 hlo h15 hodd hndvd
  have hlo : 6902 ≤ n := by omega
  by_cases h16 : n < 7128
  · exact not_existsNullspaceMatrix_odd_Ico_6902_7128 hlo h16 hodd hndvd
  have hlo : 7128 ≤ n := by omega
  by_cases h17 : n < 7332
  · exact not_existsNullspaceMatrix_odd_Ico_7128_7332 hlo h17 hodd hndvd
  have hlo : 7332 ≤ n := by omega
  by_cases h18 : n < 7550
  · exact not_existsNullspaceMatrix_odd_Ico_7332_7550 hlo h18 hodd hndvd
  have hlo : 7550 ≤ n := by omega
  by_cases h19 : n < 7752
  · exact not_existsNullspaceMatrix_odd_Ico_7550_7752 hlo h19 hodd hndvd
  have hlo : 7752 ≤ n := by omega
  by_cases h20 : n < 7944
  · exact not_existsNullspaceMatrix_odd_Ico_7752_7944 hlo h20 hodd hndvd
  have hlo : 7944 ≤ n := by omega
  by_cases h21 : n < 8140
  · exact not_existsNullspaceMatrix_odd_Ico_7944_8140 hlo h21 hodd hndvd
  have hlo : 8140 ≤ n := by omega
  by_cases h22 : n < 8332
  · exact not_existsNullspaceMatrix_odd_Ico_8140_8332 hlo h22 hodd hndvd
  have hlo : 8332 ≤ n := by omega
  by_cases h23 : n < 8520
  · exact not_existsNullspaceMatrix_odd_Ico_8332_8520 hlo h23 hodd hndvd
  have hlo : 8520 ≤ n := by omega
  by_cases h24 : n < 8700
  · exact not_existsNullspaceMatrix_odd_Ico_8520_8700 hlo h24 hodd hndvd
  have hlo : 8700 ≤ n := by omega
  by_cases h25 : n < 8872
  · exact not_existsNullspaceMatrix_odd_Ico_8700_8872 hlo h25 hodd hndvd
  have hlo : 8872 ≤ n := by omega
  by_cases h26 : n < 9054
  · exact not_existsNullspaceMatrix_odd_Ico_8872_9054 hlo h26 hodd hndvd
  have hlo : 9054 ≤ n := by omega
  by_cases h27 : n < 9222
  · exact not_existsNullspaceMatrix_odd_Ico_9054_9222 hlo h27 hodd hndvd
  have hlo : 9222 ≤ n := by omega
  by_cases h28 : n < 9392
  · exact not_existsNullspaceMatrix_odd_Ico_9222_9392 hlo h28 hodd hndvd
  have hlo : 9392 ≤ n := by omega
  by_cases h29 : n < 9558
  · exact not_existsNullspaceMatrix_odd_Ico_9392_9558 hlo h29 hodd hndvd
  have hlo : 9558 ≤ n := by omega
  by_cases h30 : n < 9720
  · exact not_existsNullspaceMatrix_odd_Ico_9558_9720 hlo h30 hodd hndvd
  have hlo : 9720 ≤ n := by omega
  by_cases h31 : n < 9880
  · exact not_existsNullspaceMatrix_odd_Ico_9720_9880 hlo h31 hodd hndvd
  have hlo : 9880 ≤ n := by omega
  exact not_existsNullspaceMatrix_odd_Ico_9880_10000 hlo hhi hodd hndvd

private lemma smallNullspacePrimes_subset_tenThousand :
    ∀ p ∈ smallNullspacePrimes, p ∈ tenThousandNullspacePrimes := by
  decide

/-- No integer `n < 10,000` not divisible by any element of `tenThousandNullspacePrimes`
admits an `(n - 1) × (n - 1)` binary nullspace matrix over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_lt_tenThousand_of_not_dvd {n : ℕ} (hn : n < 10000)
    (hndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt1000 : n < 1000
    · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd hlt1000
        (fun p hp ↦ hndvd p (smallNullspacePrimes_subset_tenThousand p hp))
    · have hge1000 : 1000 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · set k := n / 2
        have hk2 : 2 ≤ k := by omega
        have hkn : k < n := by omega
        have hk_eq : 2 * k = n := by omega
        have hk3 : ¬ 3 ∣ k := by
          intro hk3
          have h6 : 6 ∣ n := by
            rw [← hk_eq]
            exact mul_dvd_mul_left 2 hk3
          exact hndvd 6 (by decide : 6 ∈ tenThousandNullspacePrimes) h6
        have hk_ndvd : ∀ p ∈ tenThousandNullspacePrimes, ¬ p ∣ k := fun p hp hpk ↦
          hndvd p hp (hk_eq ▸ dvd_mul_of_dvd_right hpk 2)
        have ihk := ih k hkn (by omega) hk_ndvd
        rw [← hk_eq]
        exact not_existsNullspaceMatrix_two_mul_of_not_dvd_three hk2 hk3 ihk
      · have hodd : n % 2 = 1 := by omega
        exact not_existsNullspaceMatrix_odd_ge_thousand_lt_tenThousand hge1000 hn hodd hndvd

/-- `2731` is a nullspace-prime (and prime). -/
theorem isNullspacePrime_twoThousandSevenHundredThirtyOne : IsNullspacePrime 2731 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 2731) (by decide : 2 ≤ 2731)
      (by decide : testFibDiv 9811 2731 2731 = true), fun m hm hlt ↦ ?_⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2731)).mp hm with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · omega

/-- `2979` is a nullspace-prime (`2979 = 3 × 3 × 331`). -/
theorem isNullspacePrime_twoThousandNineHundredSeventyNine : IsNullspacePrime 2979 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 2979) (by decide : 2 ≤ 2979)
      (by decide : testFibDiv 40783 2979 2979 = true), fun m hm hlt ↦ ?_⟩
  have hfac : m ∣ 3 * (3 * 331) := hm
  rcases Nat.dvd_mul.mp hfac with ⟨a, bc, ha, hbc, rfl⟩
  rcases Nat.dvd_mul.mp hbc with ⟨b, c, hb, hc, rfl⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 331)).mp hc with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · omega

/-- `3277` is a nullspace-prime (`3277 = 29 × 113`). -/
theorem isNullspacePrime_threeThousandTwoHundredSeventySeven : IsNullspacePrime 3277 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 3277) (by decide : 2 ≤ 3277)
      (by decide : testFibDiv 16427 3277 3277 = true), fun m hm hlt ↦ ?_⟩
  have hfac : m ∣ 29 * 113 := hm
  rcases Nat.dvd_mul.mp hfac with ⟨a, b, ha, hb, rfl⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 113)).mp hb with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · omega

/-- `3641` is a nullspace-prime (`3641 = 11 × 331`). -/
theorem isNullspacePrime_threeThousandSixHundredFortyOne : IsNullspacePrime 3641 := by
  rw [isNullspacePrime_iff]
  refine ⟨existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 3641) (by decide : 2 ≤ 3641)
      (by decide : testFibDiv 39503 3641 3641 = true), fun m hm hlt ↦ ?_⟩
  have hfac : m ∣ 11 * 331 := hm
  rcases Nat.dvd_mul.mp hfac with ⟨a, b, ha, hb, rfl⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 331)).mp hb with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · exact not_existsNullspaceMatrix_lt_thousand_of_not_dvd (by decide) (by decide)
  · omega

/-- `8191 = 2 ^ 13 - 1` is a nullspace-prime (and Mersenne prime). -/
theorem isNullspacePrime_eightThousandOneHundredNinetyOne : IsNullspacePrime 8191 := by
  rw [isNullspacePrime_iff]
  refine ⟨by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 13),
    fun m hm hlt ↦ ?_⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 8191)).mp hm with rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0
  · omega

private lemma existsNullspaceMatrix_of_mem_tenThousandNullspacePrimes {p : ℕ}
    (hp : p ∈ tenThousandNullspacePrimes) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (p - 1) (p - 1) := by
  rw [mem_tenThousandNullspacePrimes_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact isNullspacePrime_five.existsNullspaceMatrix
  · exact isNullspacePrime_six.existsNullspaceMatrix
  · exact isNullspacePrime_seventeen.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyOne.existsNullspaceMatrix
  · exact isNullspacePrime_thirtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_sixtyThree.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentySeven.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredTwentyNine.existsNullspaceMatrix
  · exact isNullspacePrime_oneHundredSeventyOne.existsNullspaceMatrix
  · exact isNullspacePrime_twoHundredFiftySeven.existsNullspaceMatrix
  · exact isNullspacePrime_fiveHundredEleven.existsNullspaceMatrix
  · exact isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix
  · exact isNullspacePrime_twoThousandFortySeven.existsNullspaceMatrix
  · exact isNullspacePrime_twoThousandSevenHundredThirtyOne.existsNullspaceMatrix
  · exact isNullspacePrime_twoThousandNineHundredSeventyNine.existsNullspaceMatrix
  · exact isNullspacePrime_threeThousandTwoHundredSeventySeven.existsNullspaceMatrix
  · exact isNullspacePrime_threeThousandSixHundredFortyOne.existsNullspaceMatrix
  · exact isNullspacePrime_eightThousandOneHundredNinetyOne.existsNullspaceMatrix

/-- Complete classification of nullspace-primes strictly below `10,000` (Section 3 Updates of
`prime2.tex`): an integer `n < 10,000` is a nullspace-prime if and only if
`n ∈ {5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683, 2047, 2731, 2979, 3277, 3641, 8191}`. -/
theorem nullspacePrimes_lt_tenThousand_iff {n : ℕ} (hn : n < 10000) :
    IsNullspacePrime n ↔
      n ∈ ({5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683,
        2047, 2731, 2979, 3277, 3641, 8191} : Finset ℕ) := by
  constructor
  · intro hnp
    have hn5 : 5 ≤ n := hnp.five_le
    have hex_p : ∃ p ∈ tenThousandNullspacePrimes, p ∣ n := by
      by_contra hnone
      push Not at hnone
      exact not_existsNullspaceMatrix_lt_tenThousand_of_not_dvd hn hnone hnp.existsNullspaceMatrix
    obtain ⟨p, hp_mem, hp_dvd⟩ := hex_p
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
    have hp_eq : p = n := by
      by_contra hne
      exact hnp.not_existsNullspaceMatrix_of_proper_dvd hp_dvd (by omega)
        (existsNullspaceMatrix_of_mem_tenThousandNullspacePrimes hp_mem)
    subst hp_eq
    rw [mem_tenThousandNullspacePrimes_iff] at hp_mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp_mem
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact isNullspacePrime_five
    · exact isNullspacePrime_six
    · exact isNullspacePrime_seventeen
    · exact isNullspacePrime_thirtyOne
    · exact isNullspacePrime_thirtyThree
    · exact isNullspacePrime_sixtyThree
    · exact isNullspacePrime_oneHundredTwentySeven
    · exact isNullspacePrime_oneHundredTwentyNine
    · exact isNullspacePrime_oneHundredSeventyOne
    · exact isNullspacePrime_twoHundredFiftySeven
    · exact isNullspacePrime_fiveHundredEleven
    · exact isNullspacePrime_sixHundredEightyThree
    · exact isNullspacePrime_twoThousandFortySeven
    · exact isNullspacePrime_twoThousandSevenHundredThirtyOne
    · exact isNullspacePrime_twoThousandNineHundredSeventyNine
    · exact isNullspacePrime_threeThousandTwoHundredSeventySeven
    · exact isNullspacePrime_threeThousandSixHundredFortyOne
    · exact isNullspacePrime_eightThousandOneHundredNinetyOne

end ConcreteNullspacePrimes

section NonSuperAndSuperClassification

/-- `6` is not a super nullspace-prime (`2 ∣ 6`, `3 ∣ 6`, and a `1 × 2` nullspace matrix
exists). -/
theorem not_isSuperNullspacePrime_six : ¬ IsSuperNullspacePrime 6 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 2 3 (by decide) (by decide) (Or.inl (by decide))
    Combinatorics.LightsOut.existsNullspaceMatrix_one_two

/-- Refutation of `QuestionThree`: `n = 6` is a nullspace-prime that is not a super
nullspace-prime, yet `6` is even and therefore not of the form `2 ^ (2 * k) - 1` for any
`k ≥ 1`. -/
theorem not_questionThree : ¬ QuestionThree := by
  intro hq
  obtain ⟨k, hk1, hk_eq⟩ := (hq 6 isNullspacePrime_six).mp not_isSuperNullspacePrime_six
  have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have heven : Even (2 ^ (2 * k)) := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
    exact even_two_mul _
  obtain ⟨m, hm⟩ := heven
  omega

/-- `129` is not a super nullspace-prime (`43 ∣ 129`, `129 ∣ 129`, and a `42 × 128` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_oneHundredTwentyNine : ¬ IsSuperNullspacePrime 129 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 43 129 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 43) (by decide : 2 ≤ 129)
      (by decide : testFibDiv 247 43 129 = true))

/-- `171` is not a super nullspace-prime (`57 ∣ 171`, `171 ∣ 171`, and a `56 × 170` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_oneHundredSeventyOne : ¬ IsSuperNullspacePrime 171 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 57 171 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 57) (by decide : 2 ≤ 171)
      (by decide : testFibDiv 859 57 171 = true))

/-- `511` is not a super nullspace-prime (`73 ∣ 511`, `511 ∣ 511`, and a `72 × 510` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_fiveHundredEleven : ¬ IsSuperNullspacePrime 511 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 73 511 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 73) (by decide : 2 ≤ 511)
      (by decide : testFibDiv 817 73 511 = true))

/-- `2047` is not a super nullspace-prime (`23 ∣ 2047`, `2047 ∣ 2047`, and a `22 × 2046` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_twoThousandFortySeven : ¬ IsSuperNullspacePrime 2047 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 23 2047 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 23) (by decide : 2 ≤ 2047)
      (by decide : testFibDiv 3357 23 2047 = true))

/-- `2979` is not a super nullspace-prime (`993 ∣ 2979`, `2979 ∣ 2979`, and a `992 × 2978`
nullspace matrix exists). -/
theorem not_isSuperNullspacePrime_twoThousandNineHundredSeventyNine :
    ¬ IsSuperNullspacePrime 2979 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 993 2979 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 993) (by decide : 2 ≤ 2979)
      (by decide : testFibDiv 42779 993 2979 = true))

/-- `3277` is not a super nullspace-prime (`29 ∣ 3277`, `3277 ∣ 3277`, and a `28 × 3276` nullspace
matrix exists). -/
theorem not_isSuperNullspacePrime_threeThousandTwoHundredSeventySeven :
    ¬ IsSuperNullspacePrime 3277 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 29 3277 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 29) (by decide : 2 ≤ 3277)
      (by decide : testFibDiv 29443 29 3277 = true))

/-- `3641` is not a super nullspace-prime (`331 ∣ 3641`, `3641 ∣ 3641`, and a `330 × 3640`
nullspace matrix exists). -/
theorem not_isSuperNullspacePrime_threeThousandSixHundredFortyOne :
    ¬ IsSuperNullspacePrime 3641 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 331 3641 (by decide) dvd_rfl (Or.inl (by decide))
    (existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 331) (by decide : 2 ≤ 3641)
      (by decide : testFibDiv 39503 331 3641 = true))

/-- `5` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_five : IsSuperNullspacePrime 5 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_five.existsNullspaceMatrix

/-- `17` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_seventeen : IsSuperNullspacePrime 17 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_seventeen.existsNullspaceMatrix

/-- `31` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_thirtyOne : IsSuperNullspacePrime 31 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_thirtyOne.existsNullspaceMatrix

/-- `33` is a super nullspace-prime (the smallest composite super nullspace-prime). -/
theorem isSuperNullspacePrime_thirtyThree : IsSuperNullspacePrime 33 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  refine ⟨isNullspacePrime_thirtyThree.existsNullspaceMatrix, fun a b ha hb hab hex ↦ ?_⟩
  have ha_mem : a ∈ ({1, 3, 11, 33} : Finset ℕ) := by
    have ha_le : a ≤ 33 := Nat.le_of_dvd (by decide) ha
    interval_cases a <;> simp_all
  have hb_mem : b ∈ ({1, 3, 11, 33} : Finset ℕ) := by
    have hb_le : b ≤ 33 := Nat.le_of_dvd (by decide) hb
    interval_cases b <;> simp_all
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
  rcases ha_mem with rfl | rfl | rfl | rfl <;>
    rcases hb_mem with rfl | rfl | rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 2 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 10 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 32 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 2 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 3 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 11 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 33 = true) hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 10 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 11 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 10 2).mp hex)
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 11 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 33 = true) hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right 32 hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 3 33 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 32 2).mp hex)
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 11 33 = true)
      ((Combinatorics.LightsOut.existsNullspaceMatrix_comm 32 10).mp hex)
  · omega

/-- `127` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_oneHundredTwentySeven : IsSuperNullspacePrime 127 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_oneHundredTwentySeven.existsNullspaceMatrix

/-- `257` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_twoHundredFiftySeven : IsSuperNullspacePrime 257 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_twoHundredFiftySeven.existsNullspaceMatrix

/-- `683` is a super nullspace-prime. -/
theorem isSuperNullspacePrime_sixHundredEightyThree : IsSuperNullspacePrime 683 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_sixHundredEightyThree.existsNullspaceMatrix

/-- `2731` is a super nullspace-prime (and prime). -/
theorem isSuperNullspacePrime_twoThousandSevenHundredThirtyOne : IsSuperNullspacePrime 2731 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_twoThousandSevenHundredThirtyOne.existsNullspaceMatrix

/-- `8191` is a super nullspace-prime (and Mersenne prime). -/
theorem isSuperNullspacePrime_eightThousandOneHundredNinetyOne : IsSuperNullspacePrime 8191 :=
  isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix (by norm_num)
    isNullspacePrime_eightThousandOneHundredNinetyOne.existsNullspaceMatrix

/-- Classification of super nullspace-primes strictly below `1000` (the first seven super
nullspace-primes): an integer `n < 1000` is a super nullspace-prime if and only if
`n ∈ {5, 17, 31, 33, 127, 257, 683}`. -/
theorem superNullspacePrimes_lt_thousand_iff {n : ℕ} (hn : n < 1000) :
    IsSuperNullspacePrime n ↔
      n ∈ ({5, 17, 31, 33, 127, 257, 683} : Finset ℕ) := by
  constructor
  · intro hsup
    have hmem := (nullspacePrimes_lt_thousand_iff hn).mp hsup.isNullspacePrime
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hsup not_isSuperNullspacePrime_six
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hsup not_isSuperNullspacePrime_sixtyThree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredTwentyNine
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredSeventyOne
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact absurd hsup not_isSuperNullspacePrime_fiveHundredEleven
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSuperNullspacePrime_five
    · exact isSuperNullspacePrime_seventeen
    · exact isSuperNullspacePrime_thirtyOne
    · exact isSuperNullspacePrime_thirtyThree
    · exact isSuperNullspacePrime_oneHundredTwentySeven
    · exact isSuperNullspacePrime_twoHundredFiftySeven
    · exact isSuperNullspacePrime_sixHundredEightyThree

/-- Complete classification of super nullspace-primes strictly below `10,000`: an integer
`n < 10,000` is a super nullspace-prime if and only if
`n ∈ {5, 17, 31, 33, 127, 257, 683, 2731, 8191}`. -/
theorem superNullspacePrimes_lt_tenThousand_iff {n : ℕ} (hn : n < 10000) :
    IsSuperNullspacePrime n ↔
      n ∈ ({5, 17, 31, 33, 127, 257, 683, 2731, 8191} : Finset ℕ) := by
  constructor
  · intro hsup
    have hmem := (nullspacePrimes_lt_tenThousand_iff hn).mp hsup.isNullspacePrime
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_six
    · decide
    · decide
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_sixtyThree
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredTwentyNine
    · exact absurd hsup not_isSuperNullspacePrime_oneHundredSeventyOne
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_fiveHundredEleven
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_twoThousandFortySeven
    · decide
    · exact absurd hsup not_isSuperNullspacePrime_twoThousandNineHundredSeventyNine
    · exact absurd hsup not_isSuperNullspacePrime_threeThousandTwoHundredSeventySeven
    · exact absurd hsup not_isSuperNullspacePrime_threeThousandSixHundredFortyOne
    · decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSuperNullspacePrime_five
    · exact isSuperNullspacePrime_seventeen
    · exact isSuperNullspacePrime_thirtyOne
    · exact isSuperNullspacePrime_thirtyThree
    · exact isSuperNullspacePrime_oneHundredTwentySeven
    · exact isSuperNullspacePrime_twoHundredFiftySeven
    · exact isSuperNullspacePrime_sixHundredEightyThree
    · exact isSuperNullspacePrime_twoThousandSevenHundredThirtyOne
    · exact isSuperNullspacePrime_eightThousandOneHundredNinetyOne

/-- Complete classification of non-super nullspace-primes strictly below `10,000`: an integer
`n < 10,000` is a nullspace-prime that is not a super nullspace-prime if and only if
`n ∈ {6, 63, 129, 171, 511, 2047, 2979, 3277, 3641}`. -/
theorem nonSuperNullspacePrimes_lt_tenThousand_iff {n : ℕ} (hn : n < 10000) :
    (IsNullspacePrime n ∧ ¬ IsSuperNullspacePrime n) ↔
      n ∈ ({6, 63, 129, 171, 511, 2047, 2979, 3277, 3641} : Finset ℕ) := by
  constructor
  · rintro ⟨hnp, hnsup⟩
    have hmem := (nullspacePrimes_lt_tenThousand_iff hn).mp hnp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd isSuperNullspacePrime_five hnsup
    · decide
    · exact absurd isSuperNullspacePrime_seventeen hnsup
    · exact absurd isSuperNullspacePrime_thirtyOne hnsup
    · exact absurd isSuperNullspacePrime_thirtyThree hnsup
    · decide
    · exact absurd isSuperNullspacePrime_oneHundredTwentySeven hnsup
    · decide
    · decide
    · exact absurd isSuperNullspacePrime_twoHundredFiftySeven hnsup
    · decide
    · exact absurd isSuperNullspacePrime_sixHundredEightyThree hnsup
    · decide
    · exact absurd isSuperNullspacePrime_twoThousandSevenHundredThirtyOne hnsup
    · decide
    · decide
    · decide
    · exact absurd isSuperNullspacePrime_eightThousandOneHundredNinetyOne hnsup
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨isNullspacePrime_six, not_isSuperNullspacePrime_six⟩
    · exact ⟨isNullspacePrime_sixtyThree, not_isSuperNullspacePrime_sixtyThree⟩
    · exact ⟨isNullspacePrime_oneHundredTwentyNine,
        not_isSuperNullspacePrime_oneHundredTwentyNine⟩
    · exact ⟨isNullspacePrime_oneHundredSeventyOne,
        not_isSuperNullspacePrime_oneHundredSeventyOne⟩
    · exact ⟨isNullspacePrime_fiveHundredEleven, not_isSuperNullspacePrime_fiveHundredEleven⟩
    · exact ⟨isNullspacePrime_twoThousandFortySeven,
        not_isSuperNullspacePrime_twoThousandFortySeven⟩
    · exact ⟨isNullspacePrime_twoThousandNineHundredSeventyNine,
        not_isSuperNullspacePrime_twoThousandNineHundredSeventyNine⟩
    · exact ⟨isNullspacePrime_threeThousandTwoHundredSeventySeven,
        not_isSuperNullspacePrime_threeThousandTwoHundredSeventySeven⟩
    · exact ⟨isNullspacePrime_threeThousandSixHundredFortyOne,
        not_isSuperNullspacePrime_threeThousandSixHundredFortyOne⟩

/-- Refutation of the `8`-element Section 3 non-super nullspace-prime list in `prime2.tex`:
`2979` is a nullspace-prime below `10,000` that is not a super nullspace-prime, so
`{6, 63, 129, 171, 511, 2047, 3277, 3641}` omits `2979`. -/
theorem not_sectionThree_nonSuper_list_complete :
    ¬ (∀ n < 10000, IsNullspacePrime n → ¬ IsSuperNullspacePrime n →
        n ∈ ({6, 63, 129, 171, 511, 2047, 3277, 3641} : Finset ℕ)) := by
  intro h
  have hmem : 2979 ∈ ({6, 63, 129, 171, 511, 2047, 3277, 3641} : Finset ℕ) :=
    h 2979 (by decide) isNullspacePrime_twoThousandNineHundredSeventyNine
      not_isSuperNullspacePrime_twoThousandNineHundredSeventyNine
  revert hmem
  decide

end NonSuperAndSuperClassification

section NumericalVerifications

/-- `257 = 2 ^ 8 + 1` is a nullspace-prime (and Fermat prime) strictly between `129` and
`65,537`, so `65,537` is not the least nullspace-prime of the form `2 ^ n + 1` exceeding `129`. -/
theorem not_fermat_form_next_nullspacePrime_65537 :
    ¬ (∀ m : ℕ, (∃ n : ℕ, m = 2 ^ n + 1) → 129 < m → IsNullspacePrime m → 65537 ≤ m) := by
  intro hclaim
  have hle := hclaim 257 ⟨8, rfl⟩ (by decide) isNullspacePrime_twoHundredFiftySeven
  omega

/-- No `32,678 × 32,678` binary nullspace matrix exists over `ZMod 2`. -/
theorem not_existsNullspaceMatrix_32678_sq :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix 32678 32678 :=
  not_existsNullspaceMatrix_sq_of_testFastCoprime (by decide : 1 ≤ 32679)
    (by decide : 32679 < 65536) (by decide : testFastCoprime 32679 = true)

/-- `32,679` is not a nullspace-prime because no `32,678 × 32,678` nullspace matrix exists. -/
theorem not_isNullspacePrime_32679 : ¬ IsNullspacePrime 32679 := fun h ↦
  not_existsNullspaceMatrix_32678_sq h.existsNullspaceMatrix

/-- `32,769 = 2 ^ 15 + 1` is not a nullspace-prime because `33 ∣ 32769` and a `32 × 32`
nullspace matrix exists. -/
theorem not_isNullspacePrime_32769 : ¬ IsNullspacePrime 32769 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 33 ∣ 32769) (by decide : 33 < 32769)
    isNullspacePrime_thirtyThree.existsNullspaceMatrix

end NumericalVerifications

end Papers.arxiv_2610_31475
