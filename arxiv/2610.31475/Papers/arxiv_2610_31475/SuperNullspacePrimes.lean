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

public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import PaperLib.NumberTheory.Diophantine.FermatPrimes
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_31475.NullspacePrimes

import Papers.arxiv_2610_31475.FastPolyVerify
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Super Nullspace-Primes, Exponential Families, and Polynomial Criteria

Formalization of the second half of Section 2 of William F. Klostermeyer, *Prime Nullspace
Matrices and Even Dominating Sets* (`arXiv:2610.31475v3`, Section 2):

1. **Super nullspace-primes and rectangular divisor characterization**:
   `Papers.arxiv_2610_31475.IsSuperNullspacePrime`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_def`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_iff`,
   `Papers.arxiv_2610_31475.instDecidableIsSuperNullspacePrime`,
   `Papers.arxiv_2610_31475.IsSuperNullspacePrime.existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.IsSuperNullspacePrime.not_isCompositeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.IsSuperNullspacePrime.isPrimeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.IsSuperNullspacePrime.isNullspacePrime`,
   `Papers.arxiv_2610_31475.isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix`.
2. **Non-super witness `63` via `6 × 8` reflection tiling**:
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_six_eight`,
   `Papers.arxiv_2610_31475.isNullspacePrime_sixtyThree`,
   `Papers.arxiv_2610_31475.not_isSuperNullspacePrime_sixtyThree`.
3. **Conjecture 1 and conditional / prime-power implications**:
   `Papers.arxiv_2610_31475.ConjectureOne`,
   `Papers.arxiv_2610_31475.conjectureOne_def`,
   `Papers.arxiv_2610_31475.conjectureOne_iff`,
   `Papers.arxiv_2610_31475.conjectureOne_iff_forall_exists_ge`,
   `Papers.arxiv_2610_31475.conjectureOne_of_infinite_mersennePrimes`,
   `Papers.arxiv_2610_31475.conjectureOne_of_infinite_mersennePrimeExponents`,
   `Papers.arxiv_2610_31475.conjectureOne_of_lenstraPomeranceWagstaff`,
   `Papers.arxiv_2610_31475.conjectureOne_of_infinitelyManyFermatPrimes`,
   `Papers.arxiv_2610_31475.conjectureOne_of_infinite_prime_existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.conjectureOne_of_infinite_prime_pow_existsNullspaceMatrix`,
   `infinite_isNullspacePrime_prime_pow_of_infinite_prime_pow_existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.infinite_primes_existsNullspaceMatrix_pow_sub_one`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_nineteen_pow_two_sub_one_not_prime_pow`.
4. **Fermat-form divisibility (`Fact 6` / `Fact 2`) and irreducible Fibonacci criterion
   (`Theorem 7` / `Theorem 3`)**:
   `Papers.arxiv_2610_31475.fact_two`,
   `Papers.arxiv_2610_31475.theorem_three`.
5. **Product factorization (`Lemma 8` / `Lemma 2`) and non-super-primality of
   `2 ^ (2 * n) - 1` (`Theorem 9` / `Theorem 4`)**:
   `Papers.arxiv_2610_31475.lemma_two`,
   `Papers.arxiv_2610_31475.theorem_four`.
6. **Refuted Conjecture 2 and Question 3**:
   `Papers.arxiv_2610_31475.ConjectureTwo`,
   `Papers.arxiv_2610_31475.conjectureTwo_def`,
   `Papers.arxiv_2610_31475.conjectureTwo_iff`,
   `Papers.arxiv_2610_31475.isSelfConjugate_of_sum_two_pow`,
   `Papers.arxiv_2610_31475.not_conjectureTwo`,
   `Papers.arxiv_2610_31475.QuestionThree`,
   `Papers.arxiv_2610_31475.questionThree_def`,
   `Papers.arxiv_2610_31475.questionThree_iff`.

## Source correspondence

* `prime2.tex` (Section 2, second half): definition of super
  nullspace-primes, non-superness of `63` via `6 × 8` tiling, Conjecture 1 and
  its links to Mersenne/Fermat primes and prime-power grids, Fact 6, Theorem 7, Lemma 8, Theorem
  9, Conjecture 2 (backward direction proved and
  forward direction refuted by `(x^4 + x^2)^3`), and Question 3.

## Formalization Notes

* Section 2 (`prime2.tex:182`): remarks that Conjecture 1 follows if infinitely many primes `p`
  admit a `p ^ (k - 1) × p ^ (k - 1)` nullspace matrix for some `k > 0`. Under the literal
  dimension `p ^ (k - 1) × p ^ (k - 1)`, infinitely many primes `p` satisfy the premise
  unconditionally (`infinite_primes_existsNullspaceMatrix_pow_sub_one`, witnessed at `p = 19`,
  `k = 2` by `existsNullspaceMatrix_nineteen_pow_two_sub_one_not_prime_pow`, where `5` is the
  unique nullspace-prime dividing `19 ^ (2 - 1) + 1 = 20`) because square tiling divisibility acts
  on `m + 1` rather than `m`. Under the intended prime-power dimension `(p ^ k - 1) × (p ^ k - 1)`
  (`k ≥ 1`), minimal `j ≥ 1` unconditionally gives prime-power nullspace-primes `p ^ j`
  (`infinite_isNullspacePrime_prime_pow_of_infinite_prime_pow_existsNullspaceMatrix`), whereas
  concluding `IsSuperNullspacePrime (p ^ j)`
  (`conjectureOne_of_infinite_prime_pow_existsNullspaceMatrix`) additionally requires excluding
  off-diagonal rectangular divisor grids `(p ^ r - 1) × (p ^ s - 1)` (`1 ≤ r ≠ s ≤ j`).
* The Section 2 remark on `65,537` (`prime2.tex:169`) and the verification of `32,679`
  (`prime2.tex:179`) are documented in `Papers.arxiv_2610_31475.ClassificationAndUpdates` and
  `README.md#formalization-notes`.
-/

public section

open Matrix PaperLib
open scoped Polynomial

namespace Papers.arxiv_2610_31475

section SuperNullspacePrimes

/-- A natural number `n` is a **super nullspace-prime** if there exists an `(n - 1) × (n - 1)`
nullspace matrix over `ZMod 2`, and no `(n - 1) × (n - 1)` nullspace matrix is composite (i.e.,
every `(n - 1) × (n - 1)` nullspace matrix has no zero row and no zero column). -/
@[expose, nolint defsWithUnderscore] def IsSuperNullspacePrime (n : ℕ) : Prop :=
  Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
    ∀ M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
      ¬ IsCompositeNullspaceMatrix M

/-- Definitional unfolding of `IsSuperNullspacePrime`. -/
lemma isSuperNullspacePrime_def (n : ℕ) :
    IsSuperNullspacePrime n ↔
      Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
        ∀ M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
          ¬ IsCompositeNullspaceMatrix M :=
  Iff.rfl

/-- Characterization of `IsSuperNullspacePrime`. -/
@[simp, grind =]
lemma isSuperNullspacePrime_iff (n : ℕ) :
    IsSuperNullspacePrime n ↔
      Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
        ∀ M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
          ¬ IsCompositeNullspaceMatrix M :=
  Iff.rfl

/-- Decidability of `IsSuperNullspacePrime`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsSuperNullspacePrime (n : ℕ) : Decidable (IsSuperNullspacePrime n) :=
  let decEx : Decidable (Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1)) :=
    decidable_of_iff
      (∃ A : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
        Combinatorics.LightsOut.IsNullspaceMatrix A)
      (Combinatorics.LightsOut.existsNullspaceMatrix_iff (n - 1) (n - 1)).symm
  let decAll : Decidable
      (∀ M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2), ¬ IsCompositeNullspaceMatrix M) :=
    @Fintype.decidableForallFintype (Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2)) _
      (fun M ↦ @instDecidableNot _ (instDecidableIsCompositeNullspaceMatrix M)) _
  @decidable_of_iff _ _ (isSuperNullspacePrime_iff n).symm
    (@instDecidableAnd _ _ decEx decAll)

/-- If `n` is a super nullspace-prime, then an `(n - 1) × (n - 1)` nullspace matrix exists. -/
theorem IsSuperNullspacePrime.existsNullspaceMatrix {n : ℕ} (hn : IsSuperNullspacePrime n) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) :=
  hn.1

/-- If `n` is a super nullspace-prime, no `(n - 1) × (n - 1)` nullspace matrix is composite. -/
theorem IsSuperNullspacePrime.not_isCompositeNullspaceMatrix {n : ℕ}
    (hn : IsSuperNullspacePrime n) (M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2)) :
    ¬ IsCompositeNullspaceMatrix M :=
  hn.2 M

/-- Every `(n - 1) × (n - 1)` nullspace matrix for a super nullspace-prime `n` is a prime
nullspace matrix. -/
theorem IsSuperNullspacePrime.isPrimeNullspaceMatrix {n : ℕ}
    (hn : IsSuperNullspacePrime n) {M : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2)}
    (hM : Combinatorics.LightsOut.IsNullspaceMatrix M) :
    IsPrimeNullspaceMatrix M :=
  (isPrimeNullspaceMatrix_iff M).mpr ⟨hM, hn.not_isCompositeNullspaceMatrix M⟩

private lemma isCompositeNullspaceMatrix_cast {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)} (hA : IsCompositeNullspaceMatrix A) :
    IsCompositeNullspaceMatrix
      (Matrix.of fun (i : Fin m₂) (j : Fin n₂) ↦ A ⟨i.1, hm ▸ i.2⟩ ⟨j.1, hn ▸ j.2⟩) := by
  subst hm
  subst hn
  have heq :
      (Matrix.of fun (i : Fin m₁) (j : Fin n₁) ↦ A ⟨i.1, i.2⟩ ⟨j.1, j.2⟩) = A := by
    ext i j
    rfl
  rwa [heq]

/-- Rectangular divisor characterization of super nullspace-primes: `n` is a super nullspace-prime
if and only if an `(n - 1) × (n - 1)` nullspace matrix exists and for every pair of divisors
`a ∣ n`, `b ∣ n` not both equal to `n`, there is no `(a - 1) × (b - 1)` nullspace matrix. -/
theorem isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix (n : ℕ) :
    IsSuperNullspacePrime n ↔
      Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
        ∀ a b : ℕ, a ∣ n → b ∣ n → (a < n ∨ b < n) →
          ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (a - 1) (b - 1) := by
  rw [isSuperNullspacePrime_iff]
  refine and_congr_right fun hex ↦ ⟨fun hno a b ha hb hab hex_ab ↦ ?_, fun hrect M hcomp ↦ ?_⟩
  · have hn_pos : 1 ≤ n := by
      obtain ⟨A, hA⟩ := (Combinatorics.LightsOut.existsNullspaceMatrix_iff (n - 1) (n - 1)).mp hex
      obtain ⟨hm, _⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hA
      omega
    obtain ⟨B, hB⟩ :=
      (Combinatorics.LightsOut.existsNullspaceMatrix_iff (a - 1) (b - 1)).mp hex_ab
    obtain ⟨ha1, hb1⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hB
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz, mul_zero] at hp
      omega
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have hqz : q = 0 := by omega
      rw [hqz, mul_zero] at hq
      omega
    have hpq : 2 ≤ p ∨ 2 ≤ q := by
      rcases hab with ha_lt | hb_lt
      · left
        by_contra hp_lt
        have hp_eq1 : p = 1 := by omega
        rw [hp_eq1, mul_one] at hp
        omega
      · right
        by_contra hq_lt
        have hq_eq1 : q = 1 := by omega
        rw [hq_eq1, mul_one] at hq
        omega
    have hdim_a : p * ((a - 1) + 1) - 1 = n - 1 := by
      have ha_sub : (a - 1) + 1 = a := by omega
      rw [ha_sub, mul_comm p a, ← hp]
    have hdim_b : q * ((b - 1) + 1) - 1 = n - 1 := by
      have hb_sub : (b - 1) + 1 = b := by omega
      rw [hb_sub, mul_comm q b, ← hq]
    have hcomp_tile := isCompositeNullspaceMatrix_reflectTile hB hp1 hq1 hpq
    exact hno _ (isCompositeNullspaceMatrix_cast hdim_a hdim_b hcomp_tile)
  · obtain ⟨hM_null, hrc⟩ := (isCompositeNullspaceMatrix_iff M).mp hcomp
    obtain ⟨hn1, _⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hM_null
    have hn_sub : (n - 1) + 1 = n := by omega
    rcases hrc with hrow | hcol
    · obtain ⟨k, hk2, hkn, hkdvd, _, B, hB_null, _, _⟩ := lemma_one_row_period hM_null hrow
      rw [hn_sub] at hkdvd
      exact hrect k n hkdvd dvd_rfl (Or.inl (by omega)) ⟨B, hB_null⟩
    · obtain ⟨l, hl2, hln, hldvd, _, B, hB_null, _, _⟩ := lemma_one_col_period hM_null hcol
      rw [hn_sub] at hldvd
      exact hrect n l dvd_rfl hldvd (Or.inr (by omega)) ⟨B, hB_null⟩

/-- Every super nullspace-prime is a nullspace-prime. -/
theorem IsSuperNullspacePrime.isNullspacePrime {n : ℕ} (hn : IsSuperNullspacePrime n) :
    IsNullspacePrime n := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix] at hn
  rw [isNullspacePrime_iff]
  exact ⟨hn.1, fun m hm hlt ↦ hn.2 m m hm hm (Or.inl hlt)⟩

/-- Every prime `p` admitting a `(p - 1) × (p - 1)` nullspace matrix is a super
nullspace-prime. -/
theorem isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix {p : ℕ} (hp : p.Prime)
    (hex : Combinatorics.LightsOut.ExistsNullspaceMatrix (p - 1) (p - 1)) :
    IsSuperNullspacePrime p := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  refine ⟨hex, fun a b ha hb hab hex_ab ↦ ?_⟩
  obtain ⟨B, hB⟩ := (Combinatorics.LightsOut.existsNullspaceMatrix_iff (a - 1) (b - 1)).mp hex_ab
  obtain ⟨ha1, hb1⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hB
  rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
  · omega
  · rcases hp.eq_one_or_self_of_dvd b hb with rfl | rfl
    · omega
    · omega

end SuperNullspacePrimes

section SixtyThreeExample

/-- There exists a `6 × 8` binary nullspace matrix over `ZMod 2`. -/
theorem existsNullspaceMatrix_six_eight :
    Combinatorics.LightsOut.ExistsNullspaceMatrix 6 8 :=
  existsNullspaceMatrix_of_testFibDiv (by decide : 2 ≤ 7) (by decide : 2 ≤ 9)
    (by decide : testFibDiv 13 7 9 = true)

/-- `63` is a nullspace-prime: `62 × 62` nullspace matrices exist (`62 = 2 ^ 6 - 2`), whereas
no `0 × 0`, `2 × 2`, `6 × 6`, `8 × 8`, or `20 × 20` nullspace matrix exists. -/
theorem isNullspacePrime_sixtyThree : IsNullspacePrime 63 := by
  rw [isNullspacePrime_iff]
  refine ⟨by simpa using
      Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by decide : 4 ≤ 6),
    fun m hm hlt hex ↦ ?_⟩
  have hdiv : m ∈ ({1, 3, 7, 9, 21} : Finset ℕ) := by
    have hdvd_le : m ≤ 63 := Nat.le_of_dvd (by decide) hm
    interval_cases m <;> simp_all
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 hex
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_two_two hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 7 7 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide) (by decide : testPairCoprime 9 9 = true) hex
  · exact not_existsNullspaceMatrix_of_testPairCoprime
      (by decide) (by decide) (by decide) (by decide)
      (by decide : testPairCoprime 21 21 = true) hex

/-- `63` is not a super nullspace-prime: `7 ∣ 63`, `9 ∣ 63`, and `9 × 7` reflection tiling of a
`6 × 8` nullspace matrix produces a composite `62 × 62` nullspace matrix. -/
theorem not_isSuperNullspacePrime_sixtyThree : ¬ IsSuperNullspacePrime 63 := by
  rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  rintro ⟨_, hno⟩
  exact hno 7 9 (by decide) (by decide) (Or.inl (by decide)) existsNullspaceMatrix_six_eight

end SixtyThreeExample

section ConjectureOneAndPrimePowers

/-- Statement that there are infinitely many super nullspace-primes. -/
@[expose, nolint defsWithUnderscore] def ConjectureOne : Prop :=
  {n : ℕ | IsSuperNullspacePrime n}.Infinite

/-- Definitional unfolding of `ConjectureOne`. -/
lemma conjectureOne_def : ConjectureOne ↔ {n : ℕ | IsSuperNullspacePrime n}.Infinite :=
  Iff.rfl

/-- Characterization of `ConjectureOne`. -/
@[simp, grind =]
lemma conjectureOne_iff : ConjectureOne ↔ {n : ℕ | IsSuperNullspacePrime n}.Infinite :=
  Iff.rfl

/-- Quantifier characterization of `ConjectureOne`: for every `N : ℕ`, there exists a super
nullspace-prime `n ≥ N`. -/
theorem conjectureOne_iff_forall_exists_ge :
    ConjectureOne ↔ ∀ N : ℕ, ∃ n ≥ N, IsSuperNullspacePrime n := by
  rw [conjectureOne_iff, Set.infinite_iff_exists_gt]
  refine ⟨fun h N ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := h N
    exact ⟨n, hlt.le, hn⟩
  · obtain ⟨n, hge, hn⟩ := h (a + 1)
    exact ⟨n, hn, by omega⟩

/-- `ConjectureOne` holds if there are infinitely many Mersenne primes. -/
theorem conjectureOne_of_infinite_mersennePrimes
    (hm : {p : ℕ | Nat.IsMersennePrime p}.Infinite) : ConjectureOne := by
  rw [conjectureOne_iff_forall_exists_ge]
  intro N
  obtain ⟨p, hp, hgt⟩ := (Set.infinite_iff_exists_gt.mp hm) (max N 16)
  change Nat.IsMersennePrime p at hp
  rw [Nat.isMersennePrime_iff] at hp
  obtain ⟨hp_prime, n, hn_pos, rfl⟩ := hp
  have hn5 : 5 ≤ n := by
    by_contra hlt
    interval_cases n <;> omega
  have hex : Combinatorics.LightsOut.ExistsNullspaceMatrix ((2 ^ n - 1) - 1) ((2 ^ n - 1) - 1) := by
    have hsub : (2 ^ n - 1) - 1 = 2 ^ n - 2 := by omega
    rw [hsub]
    exact Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by omega : 4 ≤ n)
  exact ⟨2 ^ n - 1, le_trans (le_max_left N 16) hgt.le,
    isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix hp_prime hex⟩

/-- `ConjectureOne` holds if there are infinitely many Mersenne prime exponents. -/
theorem conjectureOne_of_infinite_mersennePrimeExponents
    (hm : {q : ℕ | Nat.IsMersennePrimeExponent q}.Infinite) : ConjectureOne := by
  apply conjectureOne_of_infinite_mersennePrimes
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨q, hq, hgt⟩ := (Set.infinite_iff_exists_gt.mp hm) (a + 1)
  have hp : Nat.IsMersennePrime (2 ^ q - 1) :=
    Nat.isMersennePrime_iff_exists_isMersennePrimeExponent.mpr ⟨q, hq, rfl⟩
  have hlt : a < 2 ^ q - 1 := by
    have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
    omega
  exact ⟨2 ^ q - 1, hp, hlt⟩

/-- `ConjectureOne` holds under the Lenstra–Pomerance–Wagstaff conjecture on Mersenne prime
exponents. -/
theorem conjectureOne_of_lenstraPomeranceWagstaff
    (hlpw : Nat.LenstraPomeranceWagstaffConjecture) : ConjectureOne :=
  conjectureOne_of_infinite_mersennePrimeExponents
    (Nat.infinite_mersennePrimeExponents_of_lenstraPomeranceWagstaff hlpw)

/-- `ConjectureOne` holds if there are infinitely many Fermat primes
(`Nat.InfinitelyManyFermatPrimes`). -/
theorem conjectureOne_of_infinitelyManyFermatPrimes
    (hf : Nat.InfinitelyManyFermatPrimes) : ConjectureOne := by
  rw [conjectureOne_iff_forall_exists_ge]
  intro N
  obtain ⟨p, hge, hp⟩ := Nat.infinitelyManyFermatPrimes_iff_forall_exists_ge.mp hf (max N 17)
  rw [Nat.isFermatPrime_iff] at hp
  obtain ⟨hp_prime, n, hn_pos, rfl⟩ := hp
  have hn4 : 4 ≤ n := by
    by_contra hlt
    interval_cases n <;> omega
  have hex : Combinatorics.LightsOut.ExistsNullspaceMatrix ((2 ^ n + 1) - 1) ((2 ^ n + 1) - 1) := by
    rw [Nat.add_sub_cancel]
    exact Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq hn4
  exact ⟨2 ^ n + 1, le_trans (le_max_left N 17) hge,
    isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix hp_prime hex⟩

/-- `ConjectureOne` holds if there exist infinitely many primes `p` admitting a `(p - 1) × (p - 1)`
nullspace matrix. -/
theorem conjectureOne_of_infinite_prime_existsNullspaceMatrix
    (hinf : {p : ℕ | p.Prime ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p - 1) (p - 1)}.Infinite) :
    ConjectureOne := by
  rw [conjectureOne_iff_forall_exists_ge]
  intro N
  obtain ⟨p, ⟨hp, hex⟩, hgt⟩ := (Set.infinite_iff_exists_gt.mp hinf) N
  exact ⟨p, hgt.le, isSuperNullspacePrime_of_prime_of_existsNullspaceMatrix hp hex⟩

/-- Prime-power generalization of `conjectureOne_of_infinite_prime_existsNullspaceMatrix`: if
there exist infinitely many primes `p` such that some power `p ^ k` (`k ≥ 1`) admits a
`(p ^ k - 1) × (p ^ k - 1)` nullspace matrix with no smaller rectangular divisor nullspace
matrices `(p ^ r - 1) × (p ^ s - 1)` (`1 ≤ r, s ≤ k`, `r ≠ s`), then `ConjectureOne` holds. -/
theorem conjectureOne_of_infinite_prime_pow_existsNullspaceMatrix
    (hinf : {p : ℕ | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ k - 1) (p ^ k - 1) ∧
      ∀ r s : ℕ, 1 ≤ r → r ≤ k → 1 ≤ s → s ≤ k → (r < s ∨ s < r) →
        ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ r - 1) (p ^ s - 1)}.Infinite) :
    ConjectureOne := by
  classical
  rw [conjectureOne_iff_forall_exists_ge]
  intro N
  obtain ⟨p, ⟨hp, k, hk1, hex, hrect_k⟩, hgt⟩ := (Set.infinite_iff_exists_gt.mp hinf) (max N 5)
  have hp5 : 5 ≤ p := le_trans (le_max_right N 5) hgt.le
  have hex' : ∃ j : ℕ, 1 ≤ j ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ j - 1) (p ^ j - 1) :=
    ⟨k, hk1, hex⟩
  set j := Nat.find hex'
  have hj_spec : 1 ≤ j ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ j - 1) (p ^ j - 1) :=
    Nat.find_spec hex'
  have hj_le : j ≤ k := Nat.find_min' hex' ⟨hk1, hex⟩
  have hsuper : IsSuperNullspacePrime (p ^ j) := by
    rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
    refine ⟨hj_spec.2, fun a b ha hb hab hex_ab ↦ ?_⟩
    obtain ⟨B, hB⟩ := (Combinatorics.LightsOut.existsNullspaceMatrix_iff (a - 1) (b - 1)).mp hex_ab
    obtain ⟨ha1, hb1⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hB
    obtain ⟨r, hr_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    obtain ⟨s, hs_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hrz : r = 0 := by omega
      rw [hrz, pow_zero] at ha1
      omega
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have hsz : s = 0 := by omega
      rw [hsz, pow_zero] at hb1
      omega
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · exact hrect_k r s hr1 (le_trans hr_le hj_le) hs1 (le_trans hs_le hj_le) (Or.inl hrs) hex_ab
    · have hr_lt_j : r < j := by
        rcases hab with ha_lt | hb_lt
        · by_contra hr_ge
          have hr_eq : r = j := by omega
          subst hr_eq
          omega
        · by_contra hr_ge
          have hr_eq : r = j := by omega
          subst hr_eq
          omega
      exact Nat.find_min hex' hr_lt_j ⟨hr1, hex_ab⟩
    · exact hrect_k r s hr1 (le_trans hr_le hj_le) hs1 (le_trans hs_le hj_le) (Or.inr hsr) hex_ab
  have hp_le_pj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  exact ⟨p ^ j, le_trans (le_max_left N 5) (le_trans hgt.le hp_le_pj), hsuper⟩

/-- If infinitely many primes `p` admit a `(p ^ k - 1) × (p ^ k - 1)` nullspace matrix for some
`k ≥ 1`, then there exist infinitely many prime-power nullspace-primes `p ^ j` (`j ≥ 1`). -/
theorem infinite_isNullspacePrime_prime_pow_of_infinite_prime_pow_existsNullspaceMatrix
    (hinf : {p : ℕ | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ k - 1) (p ^ k - 1)}.Infinite) :
    {n : ℕ | IsNullspacePrime n ∧ ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ n = p ^ j}.Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨p, ⟨hp, k, hk1, hex⟩, hgt⟩ := (Set.infinite_iff_exists_gt.mp hinf) (max a 5)
  have hex' : ∃ j : ℕ, 1 ≤ j ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ j - 1) (p ^ j - 1) :=
    ⟨k, hk1, hex⟩
  set j := Nat.find hex'
  have hj_spec : 1 ≤ j ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ j - 1) (p ^ j - 1) :=
    Nat.find_spec hex'
  have hnp : IsNullspacePrime (p ^ j) := by
    rw [isNullspacePrime_iff]
    refine ⟨hj_spec.2, fun m hm hlt hex_m ↦ ?_⟩
    obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
    have hr_lt : r < j := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 hex_m
    · exact Nat.find_min hex' hr_lt ⟨hr1, hex_m⟩
  have ha_lt_p : a < p := lt_of_le_of_lt (le_max_left a 5) hgt
  have hp_le_pj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  exact ⟨p ^ j, ⟨hnp, p, j, hp, hj_spec.1, rfl⟩, lt_of_lt_of_le ha_lt_p hp_le_pj⟩

/-- Infinitely many primes `p` unconditionally admit a `p ^ (k - 1) × p ^ (k - 1)` nullspace
matrix for some `k > 0` (taking `k = 2` for primes `p ≡ 4 [MOD 5]`, since `5 ∣ p + 1` and a
`4 × 4` nullspace matrix exists). -/
theorem infinite_primes_existsNullspaceMatrix_pow_sub_one :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, 0 < k ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (p ^ (k - 1)) (p ^ (k - 1))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨p, hp_gt, hp_prime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq a (q := 5) (a := 4) (by decide) (by decide)
  have hdvd : 4 + 1 ∣ p + 1 := ⟨(p + 1) / 5, by change p % 5 = 4 % 5 at hmod; omega⟩
  have hex : Combinatorics.LightsOut.ExistsNullspaceMatrix p p :=
    proposition_one hdvd ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩
  refine ⟨p, ⟨hp_prime, 2, by decide, ?_⟩, hp_gt⟩
  simpa using hex

/-- Concrete prime-power grid witness (`p = 19`, `k = 2`): `19` is prime, a
`19 ^ (2 - 1) × 19 ^ (2 - 1)` (`19 × 19`) binary nullspace matrix exists, and `5` is the unique
nullspace-prime dividing `19 ^ (2 - 1) + 1 = 20`. -/
theorem existsNullspaceMatrix_nineteen_pow_two_sub_one_not_prime_pow :
    Nat.Prime 19 ∧
      Combinatorics.LightsOut.ExistsNullspaceMatrix (19 ^ (2 - 1)) (19 ^ (2 - 1)) ∧
      ∀ m : ℕ, IsNullspacePrime m → m ∣ 19 ^ (2 - 1) + 1 → m = 5 := by
  refine ⟨by decide, ?_, fun m hm hdvd ↦ ?_⟩
  · simpa using proposition_one (by decide : 4 + 1 ∣ 19 + 1)
      ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩
  · have hm5 : 5 ≤ m := hm.five_le
    have hdvd20 : m ∣ 20 := by simpa using hdvd
    have hm20 : m ≤ 20 := Nat.le_of_dvd (by decide) hdvd20
    have hm_mem : m ∈ ({5, 10, 20} : Finset ℕ) := by
      interval_cases m <;> simp_all
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl | rfl
    · rfl
    · exact absurd hm not_isNullspacePrime_ten
    · exact absurd ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩
        (hm.not_existsNullspaceMatrix_of_proper_dvd (by decide : 5 ∣ 20) (by decide : 5 < 20))

end ConjectureOneAndPrimePowers

section FactTwoAndTheoremThree

/-- If `2 ^ n + 1 ≥ 5`, `n` is not a power of `2` for any `k ≥ 1`, and `¬ 3 ∣ 2 ^ n + 1`, then
`2 ^ n + 1` is not a nullspace-prime. -/
theorem fact_two {n : ℕ} (hq5 : 5 ≤ 2 ^ n + 1) (hnot : ∀ k : ℕ, 1 ≤ k → n ≠ 2 ^ k)
    (hnot3 : ¬ 3 ∣ 2 ^ n + 1) : ¬ IsNullspacePrime (2 ^ n + 1) := by
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz
    norm_num at hq5
  have hnot_all : ∀ k : ℕ, n ≠ 2 ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · intro hn_eq
      subst hn_eq
      norm_num at hq5
    · exact hnot k hk1
  obtain ⟨k, hdvd, hlt, _⟩ := Nat.exists_two_pow_add_one_dvd_of_not_two_pow hn1 hnot_all
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    norm_num at hdvd
    exact hnot3 hdvd
  have hex : Combinatorics.LightsOut.ExistsNullspaceMatrix
      ((2 ^ (2 ^ k) + 1) - 1) ((2 ^ (2 ^ k) + 1) - 1) := by
    rw [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hk_pos with rfl | hk2
    · exact ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩
    · have h4k : 4 ≤ 2 ^ k :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2)
      exact Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq h4k
  exact fun hnp ↦ hnp.not_existsNullspaceMatrix_of_proper_dvd hdvd hlt hex

private lemma irreducible_comp_X_add_one {p : (ZMod 2)[X]} (hp : Irreducible p) :
    Irreducible (p.comp (Polynomial.X + 1)) := by
  refine ⟨fun hu ↦ hp.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hu'
    rw [Polynomial.mul_comp, Polynomial.one_comp, Polynomial.comp_X_add_one_involutive] at hcomp
    exact isUnit_iff_exists_inv.mpr ⟨u.comp (Polynomial.X + 1), hcomp⟩
  · have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hab
    rw [Polynomial.mul_comp, Polynomial.comp_X_add_one_involutive] at hcomp
    rcases hp.isUnit_or_isUnit hcomp with ha | hb
    · left
      obtain ⟨u, hu'⟩ := ha.exists_right_inv
      have ha' := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hu'
      rw [Polynomial.mul_comp, Polynomial.one_comp, Polynomial.comp_X_add_one_involutive] at ha'
      exact isUnit_iff_exists_inv.mpr ⟨u.comp (Polynomial.X + 1), ha'⟩
    · right
      obtain ⟨u, hu'⟩ := hb.exists_right_inv
      have hb' := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hu'
      rw [Polynomial.mul_comp, Polynomial.one_comp, Polynomial.comp_X_add_one_involutive] at hb'
      exact isUnit_iff_exists_inv.mpr ⟨u.comp (Polynomial.X + 1), hb'⟩

/-- Let `n` be an even positive integer and let
`d = gcd (f_{n + 1}(X)) (f_{n + 1}(X + 1))` over `ZMod 2` have positive degree. Then every
`n × n` nullspace matrix is prime if and only if every irreducible factor of `d` divides
`f_{n + 1}(X)` and divides no smaller Fibonacci polynomial `f_m(X)` (`1 ≤ m < n + 1`). -/
theorem theorem_three {n : ℕ} (hn_pos : 1 ≤ n) (hn_even : Even n)
    (hdeg : 0 < (EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (n + 1))
      ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1))).natDegree) :
    (∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
      Combinatorics.LightsOut.IsNullspaceMatrix M → IsPrimeNullspaceMatrix M) ↔
    (∀ p : (ZMod 2)[X],
      Irreducible p →
      p ∣ EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (n + 1))
        ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)) →
      p ∣ Polynomial.fibonacciPoly (ZMod 2) (n + 1) ∧
        ∀ m : ℕ, 1 ≤ m → m < n + 1 → ¬ p ∣ Polynomial.fibonacciPoly (ZMod 2) m) := by
  classical
  obtain ⟨t, ht⟩ := hn_even
  subst ht
  have hn2 : 2 ≤ t + t := by omega
  set d := EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (t + t + 1))
    ((Polynomial.fibonacciPoly (ZMod 2) (t + t + 1)).comp (Polynomial.X + 1))
  have hd_pos : 0 < d.natDegree := hdeg
  have hex_nn : Combinatorics.LightsOut.ExistsNullspaceMatrix (t + t) (t + t) := by
    rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd hn_pos hn_pos]
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    exact lt_irrefl 0 (h0 ▸ hd_pos)
  have hsuper_iff :
      (∀ M : Matrix (Fin (t + t)) (Fin (t + t)) (ZMod 2),
        Combinatorics.LightsOut.IsNullspaceMatrix M → IsPrimeNullspaceMatrix M) ↔
      IsSuperNullspacePrime (t + t + 1) := by
    rw [isSuperNullspacePrime_iff]
    refine ⟨fun hall ↦ ⟨by simpa using hex_nn, fun M hcomp ↦ ?_⟩, fun hsup M hM ↦ ?_⟩
    · have hcomp' : IsCompositeNullspaceMatrix
          (by simpa using M : Matrix (Fin (t + t)) (Fin (t + t)) (ZMod 2)) := by
        simpa using hcomp
      exact (hall _ hcomp'.isNullspaceMatrix).2 hcomp'
    · have hM' : Combinatorics.LightsOut.IsNullspaceMatrix
          (by simpa using M : Matrix (Fin ((t + t + 1) - 1)) (Fin ((t + t + 1) - 1)) (ZMod 2)) := by
        simpa using hM
      have hp' : IsPrimeNullspaceMatrix
          (by simpa using M : Matrix (Fin ((t + t + 1) - 1)) (Fin ((t + t + 1) - 1)) (ZMod 2)) :=
        ⟨hM', hsup.2 _⟩
      simpa using hp'
  rw [hsuper_iff, isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
  constructor
  · rintro ⟨_, hno⟩ p hp_irr hp_dvd
    refine ⟨hp_dvd.trans (EuclideanDomain.gcd_dvd_left _ _), fun m hm1 hm_lt hp_fm ↦ ?_⟩
    have hex0 : ∃ s : ℕ, 1 ≤ s ∧ p ∣ Polynomial.fibonacciPoly (ZMod 2) s := ⟨m, hm1, hp_fm⟩
    set m₀ := Nat.find hex0
    have hm₀_spec : 1 ≤ m₀ ∧ p ∣ Polynomial.fibonacciPoly (ZMod 2) m₀ := Nat.find_spec hex0
    have hm₀_le_m : m₀ ≤ m := Nat.find_min' hex0 ⟨hm1, hp_fm⟩
    have hm₀_min : ∀ s : ℕ, 0 < s → s < m₀ → ¬ p ∣ Polynomial.fibonacciPoly (ZMod 2) s :=
      fun s hs hlt hps ↦ Nat.find_min hex0 hlt ⟨by omega, hps⟩
    have hm₀_dvd : m₀ ∣ t + t + 1 :=
      (Polynomial.fibonacciPoly_dvd_iff_dvd_of_irreducible hp_irr hm₀_spec.1 hm₀_spec.2
        hm₀_min (t + t + 1)).mp (hp_dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
    have hm₀_2 : 2 ≤ m₀ := by
      by_contra hlt2
      have hm₀1 : m₀ = 1 := by omega
      have hp1 : p ∣ (1 : (ZMod 2)[X]) := by
        simpa [hm₀1, Polynomial.fibonacciPoly_one] using hm₀_spec.2
      exact hp_irr.not_isUnit (isUnit_of_dvd_one hp1)
    set q := p.comp (Polynomial.X + 1)
    have hq_irr : Irreducible q := irreducible_comp_X_add_one hp_irr
    have hq_dvd_fn1 : q ∣ Polynomial.fibonacciPoly (ZMod 2) (t + t + 1) := by
      obtain ⟨c, hc⟩ := hp_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hc
      rw [Polynomial.mul_comp, Polynomial.comp_X_add_one_involutive] at hcomp
      exact ⟨c.comp (Polynomial.X + 1), hcomp⟩
    have hex1 : ∃ s : ℕ, 1 ≤ s ∧ q ∣ Polynomial.fibonacciPoly (ZMod 2) s :=
      ⟨t + t + 1, by omega, hq_dvd_fn1⟩
    set m₁ := Nat.find hex1
    have hm₁_spec : 1 ≤ m₁ ∧ q ∣ Polynomial.fibonacciPoly (ZMod 2) m₁ := Nat.find_spec hex1
    have hm₁_min : ∀ s : ℕ, 0 < s → s < m₁ → ¬ q ∣ Polynomial.fibonacciPoly (ZMod 2) s :=
      fun s hs hlt hqs ↦ Nat.find_min hex1 hlt ⟨by omega, hqs⟩
    have hm₁_dvd : m₁ ∣ t + t + 1 :=
      (Polynomial.fibonacciPoly_dvd_iff_dvd_of_irreducible hq_irr hm₁_spec.1 hm₁_spec.2
        hm₁_min (t + t + 1)).mp hq_dvd_fn1
    have hm₁_2 : 2 ≤ m₁ := by
      by_contra hlt2
      have hm₁1 : m₁ = 1 := by omega
      have hq1 : q ∣ (1 : (ZMod 2)[X]) := by
        simpa [hm₁1, Polynomial.fibonacciPoly_one] using hm₁_spec.2
      exact hq_irr.not_isUnit (isUnit_of_dvd_one hq1)
    have hp_dvd_fm₁_comp : p ∣ (Polynomial.fibonacciPoly (ZMod 2) m₁).comp (Polynomial.X + 1) := by
      obtain ⟨c, hc⟩ := hm₁_spec.2
      have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hc
      rw [Polynomial.mul_comp, Polynomial.comp_X_add_one_involutive] at hcomp
      exact ⟨c.comp (Polynomial.X + 1), hcomp⟩
    have hex_m₀m₁ : Combinatorics.LightsOut.ExistsNullspaceMatrix (m₀ - 1) (m₁ - 1) := by
      rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd (by omega) (by omega),
        show (m₀ - 1) + 1 = m₀ by omega, show (m₁ - 1) + 1 = m₁ by omega]
      intro hu
      have hdvd_g : p ∣ EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) m₀)
          ((Polynomial.fibonacciPoly (ZMod 2) m₁).comp (Polynomial.X + 1)) :=
        EuclideanDomain.dvd_gcd hm₀_spec.2 hp_dvd_fm₁_comp
      exact hp_irr.not_isUnit (isUnit_of_dvd_unit hdvd_g hu)
    exact hno m₀ m₁ hm₀_dvd hm₁_dvd (Or.inl (by omega)) hex_m₀m₁
  · intro hall
    refine ⟨by simpa using hex_nn, fun a b ha hb hab hex_ab ↦ ?_⟩
    obtain ⟨B, hB⟩ := (Combinatorics.LightsOut.existsNullspaceMatrix_iff (a - 1) (b - 1)).mp hex_ab
    obtain ⟨ha1, hb1⟩ := Combinatorics.LightsOut.pos_of_isNullspaceMatrix hB
    rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd ha1 hb1,
      show (a - 1) + 1 = a by omega, show (b - 1) + 1 = b by omega] at hex_ab
    set g := EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) a)
      ((Polynomial.fibonacciPoly (ZMod 2) b).comp (Polynomial.X + 1))
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      have hdvd0 : (0 : (ZMod 2)[X]) ∣ Polynomial.fibonacciPoly (ZMod 2) a :=
        hg0 ▸ EuclideanDomain.gcd_dvd_left _ _
      exact Polynomial.fibonacciPoly_ne_zero (ZMod 2) (by omega) (zero_dvd_iff.mp hdvd0)
    obtain ⟨p, hp_irr, hp_g⟩ := WfDvdMonoid.exists_irreducible_factor hex_ab hg_ne0
    have hp_fa : p ∣ Polynomial.fibonacciPoly (ZMod 2) a :=
      hp_g.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hp_fb_comp : p ∣ (Polynomial.fibonacciPoly (ZMod 2) b).comp (Polynomial.X + 1) :=
      hp_g.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hp_fn1 : p ∣ Polynomial.fibonacciPoly (ZMod 2) (t + t + 1) :=
      hp_fa.trans (Polynomial.fibonacciPoly_dvd_of_dvd (ZMod 2) ha)
    have hp_fn1_comp :
        p ∣ (Polynomial.fibonacciPoly (ZMod 2) (t + t + 1)).comp (Polynomial.X + 1) := by
      have hdvd_fb : (Polynomial.fibonacciPoly (ZMod 2) b).comp (Polynomial.X + 1) ∣
          (Polynomial.fibonacciPoly (ZMod 2) (t + t + 1)).comp (Polynomial.X + 1) := by
        obtain ⟨c, hc⟩ := Polynomial.fibonacciPoly_dvd_of_dvd (ZMod 2) hb
        have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hc
        rw [Polynomial.mul_comp] at hcomp
        exact ⟨c.comp (Polynomial.X + 1), hcomp⟩
      exact hp_fb_comp.trans hdvd_fb
    have hp_d : p ∣ d := EuclideanDomain.dvd_gcd hp_fn1 hp_fn1_comp
    rcases hab with ha_lt | hb_lt
    · exact (hall p hp_irr hp_d).2 a (by omega) ha_lt hp_fa
    · set q := p.comp (Polynomial.X + 1)
      have hq_irr : Irreducible q := irreducible_comp_X_add_one hp_irr
      have hq_fb : q ∣ Polynomial.fibonacciPoly (ZMod 2) b := by
        obtain ⟨c, hc⟩ := hp_fb_comp
        have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hc
        rw [Polynomial.mul_comp, Polynomial.comp_X_add_one_involutive] at hcomp
        exact ⟨c.comp (Polynomial.X + 1), hcomp⟩
      have hq_fn1 : q ∣ Polynomial.fibonacciPoly (ZMod 2) (t + t + 1) :=
        hq_fb.trans (Polynomial.fibonacciPoly_dvd_of_dvd (ZMod 2) hb)
      have hq_fn1_comp :
          q ∣ (Polynomial.fibonacciPoly (ZMod 2) (t + t + 1)).comp (Polynomial.X + 1) := by
        obtain ⟨c, hc⟩ := hp_fn1
        have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hc
        rw [Polynomial.mul_comp] at hcomp
        exact ⟨c.comp (Polynomial.X + 1), hcomp⟩
      have hq_d : q ∣ d := EuclideanDomain.dvd_gcd hq_fn1 hq_fn1_comp
      exact (hall q hq_irr hq_d).2 b (by omega) hb_lt hq_fb

end FactTwoAndTheoremThree

section LemmaTwoAndTheoremFour

/-- For every positive integer `k`, `f_{2 ^ k + 1}(X) * f_{2 ^ k - 1}(X)` over `ZMod 2` equals the
square of the product of all monic irreducible polynomials over `ZMod 2` other than `X` whose
degrees divide `k`. -/
theorem lemma_two {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.fibonacciPoly (ZMod 2) (2 ^ k + 1) *
        Polynomial.fibonacciPoly (ZMod 2) (2 ^ k - 1) =
      (∏ d ∈ k.divisors,
        ∏ f ∈ (if d = 1 then (Polynomial.monicIrreduciblesFinset (ZMod 2) 1).erase Polynomial.X
          else Polynomial.monicIrreduciblesFinset (ZMod 2) d), f) ^ 2 :=
  Polynomial.fibonacciPoly_two_pow_add_mul_sub_eq_prod_irreducibles hk

private lemma five_dvd_two_pow_four_mul_sub_one (m : ℕ) : 5 ∣ 2 ^ (4 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hpow : 1 ≤ 2 ^ (4 * m) := Nat.one_le_two_pow
    have hq' : 2 ^ (4 * m) = 5 * q + 1 := Nat.eq_add_of_sub_eq hpow hq
    have hstep : 2 ^ (4 * (m + 1)) = 16 * 2 ^ (4 * m) := by
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
      ring
    rw [hstep, hq']
    exact ⟨16 * q + 3, by omega⟩

/-- For every `n ≥ 1`, `2 ^ (2 * n) - 1` is not a super nullspace-prime. -/
theorem theorem_four {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSuperNullspacePrime (2 ^ (2 * n) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · intro hsup
    exact Combinatorics.LightsOut.not_existsNullspaceMatrix_two_two hsup.existsNullspaceMatrix
  · rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, hm⟩ := heven
      subst hm
      rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
      rintro ⟨_, hno⟩
      have hm1 : 1 ≤ m := by omega
      have h4m : 4 ≤ 2 * (m + m) := by omega
      have h5_dvd : 5 ∣ 2 ^ (2 * (m + m)) - 1 := by
        simpa [show 2 * (m + m) = 4 * m by omega] using five_dvd_two_pow_four_mul_sub_one m
      have h16 : 16 ≤ 2 ^ (2 * (m + m)) :=
        (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4m)
      have h44 : Combinatorics.LightsOut.ExistsNullspaceMatrix (5 - 1) (5 - 1) :=
        ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩
      exact hno 5 5 h5_dvd h5_dvd (Or.inl (by omega)) h44
    · obtain ⟨k, rfl⟩ := hodd
      rw [isSuperNullspacePrime_iff_forall_rect_not_existsNullspaceMatrix]
      rintro ⟨_, hno⟩
      have h8 : 8 ≤ 2 ^ (2 * k + 1) :=
        (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      have hprod : (2 ^ (2 * k + 1) - 1) * (2 ^ (2 * k + 1) + 1) =
          2 ^ (2 * (2 * k + 1)) - 1 := by
        have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
        have h1' : 1 ≤ 2 ^ (2 * (2 * k + 1)) := Nat.one_le_two_pow
        zify [h1, h1']
        rw [two_mul, pow_add]
        ring
      have ha_dvd : 2 ^ (2 * k + 1) - 1 ∣ 2 ^ (2 * (2 * k + 1)) - 1 :=
        ⟨2 ^ (2 * k + 1) + 1, hprod.symm⟩
      have hb_dvd : 2 ^ (2 * k + 1) + 1 ∣ 2 ^ (2 * (2 * k + 1)) - 1 := by
        refine ⟨2 ^ (2 * k + 1) - 1, ?_⟩
        rw [Nat.mul_comm (2 ^ (2 * k + 1) + 1) (2 ^ (2 * k + 1) - 1), hprod]
      have ha_lt : 2 ^ (2 * k + 1) - 1 < 2 ^ (2 * (2 * k + 1)) - 1 := by
        have hmul : (2 ^ (2 * k + 1) - 1) * 1 <
            (2 ^ (2 * k + 1) - 1) * (2 ^ (2 * k + 1) + 1) :=
          Nat.mul_lt_mul_of_pos_left
            (by omega : 1 < 2 ^ (2 * k + 1) + 1) (by omega : 0 < 2 ^ (2 * k + 1) - 1)
        linarith
      have hex_ab : Combinatorics.LightsOut.ExistsNullspaceMatrix
          ((2 ^ (2 * k + 1) - 1) - 1) ((2 ^ (2 * k + 1) + 1) - 1) := by
        have ha_sub : (2 ^ (2 * k + 1) - 1) - 1 = 2 ^ (2 * k + 1) - 2 := by omega
        have hb_sub : (2 ^ (2 * k + 1) + 1) - 1 = 2 ^ (2 * k + 1) :=
          Nat.add_sub_cancel (2 ^ (2 * k + 1)) 1
        rw [ha_sub, hb_sub]
        exact Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two_two_pow
          (by omega : 3 ≤ 2 * k + 1) ⟨k, rfl⟩
      exact hno (2 ^ (2 * k + 1) - 1) (2 ^ (2 * k + 1) + 1) ha_dvd hb_dvd (Or.inl ha_lt) hex_ab

end LemmaTwoAndTheoremFour

section ConjectureTwoAndQuestionThree

/-- Statement that an even polynomial `p ∈ (ZMod 2)[X]` is self-conjugate (`p(X + 1) = p(X)`) if
and only if `p(X) = c + ∑_{k ∈ S} X ^ (2 ^ k)` with `1 ≤ k` for all `k ∈ S`, where the total
number of nonzero monomial terms (`S.card + 1` when `c = 1`, `S.card` when `c = 0`) is odd when
`c = 1` and even when `c = 0`. -/
@[expose, nolint defsWithUnderscore] def ConjectureTwo : Prop :=
  ∀ p : (ZMod 2)[X], p.IsEven →
    (p.IsSelfConjugate ↔
      ∃ (c : ZMod 2) (S : Finset ℕ),
        (∀ k ∈ S, 1 ≤ k) ∧
          p = Polynomial.C c + ∑ k ∈ S, Polynomial.X ^ (2 ^ k) ∧
          (c = 1 → Odd (S.card + 1)) ∧ (c = 0 → Even S.card))

/-- Definitional unfolding of `ConjectureTwo`. -/
lemma conjectureTwo_def :
    ConjectureTwo ↔
      ∀ p : (ZMod 2)[X], p.IsEven →
        (p.IsSelfConjugate ↔
          ∃ (c : ZMod 2) (S : Finset ℕ),
            (∀ k ∈ S, 1 ≤ k) ∧
              p = Polynomial.C c + ∑ k ∈ S, Polynomial.X ^ (2 ^ k) ∧
              (c = 1 → Odd (S.card + 1)) ∧ (c = 0 → Even S.card)) :=
  Iff.rfl

/-- Characterization of `ConjectureTwo`. -/
@[simp, grind =]
lemma conjectureTwo_iff :
    ConjectureTwo ↔
      ∀ p : (ZMod 2)[X], p.IsEven →
        (p.IsSelfConjugate ↔
          ∃ (c : ZMod 2) (S : Finset ℕ),
            (∀ k ∈ S, 1 ≤ k) ∧
              p = Polynomial.C c + ∑ k ∈ S, Polynomial.X ^ (2 ^ k) ∧
              (c = 1 → Odd (S.card + 1)) ∧ (c = 0 → Even S.card)) :=
  Iff.rfl

/-- Over `ZMod 2`, any polynomial of the form `C c + ∑ k ∈ S, X ^ (2 ^ k)` with `1 ≤ k` for all
`k ∈ S`, `Odd (S.card + 1)` when `c = 1`, and `Even S.card` when `c = 0` is self-conjugate. -/
theorem isSelfConjugate_of_sum_two_pow (c : ZMod 2) (S : Finset ℕ)
    (hk : ∀ k ∈ S, 1 ≤ k) (hc1 : c = 1 → Odd (S.card + 1))
    (hc0 : c = 0 → Even S.card) :
    (Polynomial.C c + ∑ k ∈ S, (Polynomial.X : (ZMod 2)[X]) ^ (2 ^ k)).IsSelfConjugate := by
  have heven : Even S.card := by
    fin_cases c
    · exact hc0 rfl
    · obtain ⟨m, hm⟩ := hc1 rfl
      exact ⟨m, by omega⟩
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
      congrArg Polynomial.C (CharP.cast_eq_zero (ZMod 2) 2)
  have hsq : ∀ f g : (ZMod 2)[X], (f + g) ^ 2 = f ^ 2 + g ^ 2 := fun f g ↦ by
    calc
      (f + g) ^ 2 = f ^ 2 + g ^ 2 + 2 * (f * g) := by ring
      _ = f ^ 2 + g ^ 2 := by rw [htwo, zero_mul, add_zero]
  have hpow2 : ∀ {k : ℕ}, 1 ≤ k →
      (Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ k) = Polynomial.X ^ (2 ^ k) + 1 := by
    intro k h1k
    induction k, h1k using Nat.le_induction with
    | base =>
      rw [pow_one, hsq, one_pow]
    | succ k _ ih =>
      rw [pow_succ, pow_mul, ih, hsq, one_pow, ← pow_mul]
  apply (Polynomial.isSelfConjugate_C c).add
  rw [Polynomial.isSelfConjugate_iff, Polynomial.sum_comp]
  have hsum :
      ∑ k ∈ S, ((Polynomial.X : (ZMod 2)[X]) ^ (2 ^ k)).comp (Polynomial.X + 1) =
        (∑ k ∈ S, (Polynomial.X : (ZMod 2)[X]) ^ (2 ^ k)) +
          ∑ _k ∈ S, (1 : (ZMod 2)[X]) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hkS ↦ ?_
    rw [Polynomial.pow_comp, Polynomial.X_comp, hpow2 (hk k hkS)]
  obtain ⟨m, hm⟩ := heven
  have hcard : ∑ _k ∈ S, (1 : (ZMod 2)[X]) = 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hm, show m + m = 2 * m by omega,
      Nat.cast_mul, Nat.cast_ofNat, htwo, zero_mul]
  rw [hsum, hcard, add_zero]

/-- Refutation of `ConjectureTwo`: `p(X) = (X ^ 4 + X ^ 2) ^ 3 ∈ (ZMod 2)[X]` is an even
self-conjugate polynomial whose `X ^ 6` coefficient is `1`, so it is not a sum of `2`-power
monomials plus a constant. -/
theorem not_conjectureTwo : ¬ ConjectureTwo := by
  intro hconj
  let p : (ZMod 2)[X] := (Polynomial.X ^ 4 + Polynomial.X ^ 2) ^ 3
  have hp_even : p.IsEven := by
    have h4 : (Polynomial.X ^ 4 : (ZMod 2)[X]).IsEven :=
      Polynomial.isEven_X_pow_of_even (by decide : Even 4)
    have h2 : (Polynomial.X ^ 2 : (ZMod 2)[X]).IsEven :=
      Polynomial.isEven_X_pow_of_even (by decide : Even 2)
    exact (h4.add h2).pow 3
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
      congrArg Polynomial.C (CharP.cast_eq_zero (ZMod 2) 2)
  have hp_self : p.IsSelfConjugate := by
    rw [Polynomial.isSelfConjugate_iff]
    dsimp only [p]
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    have hbase : (Polynomial.X + 1 : (ZMod 2)[X]) ^ 4 + (Polynomial.X + 1) ^ 2 =
        Polynomial.X ^ 4 + Polynomial.X ^ 2 := by
      calc
        (Polynomial.X + 1 : (ZMod 2)[X]) ^ 4 + (Polynomial.X + 1) ^ 2
          = Polynomial.X ^ 4 + Polynomial.X ^ 2 +
              2 * (2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) := by ring
        _ = Polynomial.X ^ 4 + Polynomial.X ^ 2 := by rw [htwo, zero_mul, add_zero]
    rw [hbase]
  obtain ⟨c, S, _, hp_eq, _, _⟩ := (hconj p hp_even).mp hp_self
  have hc6 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 6) hp_eq
  have hlhs : p.coeff 6 = 1 := by
    have hp_exp : p =
        Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 8 + Polynomial.X ^ 6 := by
      dsimp only [p]
      calc
        (Polynomial.X ^ 4 + Polynomial.X ^ 2 : (ZMod 2)[X]) ^ 3
          = Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 8 + Polynomial.X ^ 6 +
              2 * (Polynomial.X ^ 10 + Polynomial.X ^ 8) := by ring
        _ = Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 8 + Polynomial.X ^ 6 := by
          rw [htwo, zero_mul, add_zero]
    rw [hp_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]
    decide
  have hrhs : (Polynomial.C c + ∑ k ∈ S, (Polynomial.X : (ZMod 2)[X]) ^ (2 ^ k)).coeff 6 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by decide), zero_add,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_X_pow, ite_eq_right]
    intro hk6
    have h4 : 2 ^ 2 < 2 ^ k := by omega
    have h8 : 2 ^ k < 2 ^ 3 := by omega
    have hlt1 : 2 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
    have hlt2 : k < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h8
    omega
  rw [hlhs, hrhs] at hc6
  exact one_ne_zero hc6

/-- Statement that a nullspace-prime `n` fails to be a super nullspace-prime if and only if
`n = 2 ^ (2 * k) - 1` for some `k ≥ 1`. -/
@[expose, nolint defsWithUnderscore] def QuestionThree : Prop :=
  ∀ n : ℕ, IsNullspacePrime n →
    (¬ IsSuperNullspacePrime n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (2 * k) - 1)

/-- Definitional unfolding of `QuestionThree`. -/
lemma questionThree_def :
    QuestionThree ↔
      ∀ n : ℕ, IsNullspacePrime n →
        (¬ IsSuperNullspacePrime n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (2 * k) - 1) :=
  Iff.rfl

/-- Characterization of `QuestionThree`. -/
@[simp, grind =]
lemma questionThree_iff :
    QuestionThree ↔
      ∀ n : ℕ, IsNullspacePrime n →
        (¬ IsSuperNullspacePrime n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (2 * k) - 1) :=
  Iff.rfl

end ConjectureTwoAndQuestionThree

end Papers.arxiv_2610_31475
