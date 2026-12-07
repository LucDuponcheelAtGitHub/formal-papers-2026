module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon, "Rings with Finitely Many Zero Divisors", arXiv:2604.23423 (v2),
https://arxiv.org/abs/2604.23423v2. Original paper copyright (c) 2026 Michael Kinyon, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2604_23423.Defs

import Papers.arxiv_2604_23423.KohAndHirano

/-!
# Proof Partition Erratum in `\label{Lem:koh}`

This module documents and repairs a minor subscript discrepancy in the first paragraph of the
proof of `\label{Lem:koh}` in Michael Kinyon, *"Rings with Finitely Many Zero Divisors"*
(`Ganesan.tex`, line 53).

In that paragraph, after enumerating the `n > 0` left zero divisors as `z₁, ..., zₙ`, setting
`c := z₁`, and defining `A₀ = {x ∈ R | x * c = 0}` and `Aᵢ = {x ∈ R | x * c = zᵢ}` for
`i = 1, ..., n`, the text writes that the nonempty sets in `{A₀, A₁, ..., A_{n-1}}` form a
partition of `R`, omitting the last fiber `Aₙ`. The second paragraph of the proof (line 55) already
uses the full `n + 1` fibers `(n + 1) ^ 2`, so the statement and bound of `\label{Lem:koh}` are
unaffected.

1. **Fibers (`Ring.kohZeroFiber`, `Ring.kohDivisorFiber`)**: the zero fiber `{x : R | x * c = 0}`
   and divisor fibers `{x : R | x * c = z}`, with `_def` and `@[simp, grind =]` membership APIs.
2. **Repaired partition**: for any semigroup with zero `R`, `n > 0`, and enumeration
   `z : Fin n ≃ Ring.leftZeroDivisors R`, the full `(n + 1)`-member family `{A₀} ∪ {Aᵢ | i}`
   covers `Set.univ` (`Ring.iUnion_kohFibers_eq_univ`), is pairwise disjoint
   (`Ring.disjoint_kohZeroFiber_kohDivisorFiber`, `Ring.pairwiseDisjoint_kohDivisorFiber`,
   `Ring.pairwiseDisjoint_kohDivisorFiber_equiv`), and its nonempty members form a
   `Setoid.IsPartition` of `R` (`Ring.isPartition_nonempty_kohFibers`).
3. **Counterexamples to the truncated `{A₀, ..., A_{n-1}}` family**: on the finite commutative
   unital rings `ZMod 4` (`n = 1`), `ZMod 9` (`n = 2`), and more generally `ZMod (p ^ 2)` for
   every prime `p` (`n = p - 1 > 0`), the truncated family fails to cover `R` (and its nonempty
   members do not form a `Setoid.IsPartition` of `R`) for **every** bijection
   `z : Fin n ≃ Ring.leftZeroDivisors R`.

## Main declarations

- `Ring.kohZeroFiber`, `Ring.kohZeroFiber_def`, `Ring.mem_kohZeroFiber_iff`,
  `Ring.kohDivisorFiber`, `Ring.kohDivisorFiber_def`, `Ring.mem_kohDivisorFiber_iff`.
- `Ring.disjoint_kohZeroFiber_kohDivisorFiber`, `Ring.pairwiseDisjoint_kohDivisorFiber`,
  `Ring.pairwiseDisjoint_kohDivisorFiber_equiv`, `Ring.iUnion_kohFibers_eq_univ`,
  `Ring.isPartition_nonempty_kohFibers`.
- `Ring.truncatedKohUnion_zmod_four_ne_univ`,
  `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_four`,
  `Ring.truncatedKohUnion_zmod_nine_ne_univ`,
  `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_nine`,
  `Ring.truncatedKohUnion_zmod_sq_prime_ne_univ`.

## Source correspondence

- `Ganesan.tex`, line 53 (first paragraph of the proof of
  `\label{Lem:koh}`): `Ring.kohZeroFiber`, `Ring.kohDivisorFiber`, `Ring.iUnion_kohFibers_eq_univ`,
  `Ring.isPartition_nonempty_kohFibers`.
- `Ganesan.tex`, line 37 and line 53 (truncated family
  counterexamples on `\mathbb{Z}_{p^2}`, specifically `\mathbb{Z}_4` and `\mathbb{Z}_9`):
  `Ring.truncatedKohUnion_zmod_four_ne_univ`,
  `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_four`,
  `Ring.truncatedKohUnion_zmod_nine_ne_univ`,
  `Ring.not_isPartition_nonempty_truncatedKohFibers_zmod_nine`,
  `Ring.truncatedKohUnion_zmod_sq_prime_ne_univ`.

## Formalization Notes

In `Ganesan.tex`, line 53, `{A_0, A_1, \ldots, A_{n-1}}` omits
`A_n = {x \in R : x c = z_n}` and should read `{A_0, A_1, \ldots, A_n}`.
-/

@[expose] public section

namespace Papers.arxiv_2604_23423

namespace Ring

/-! ### 1. Zero and divisor fibers -/

section KohFibers

variable {R : Type*}

/-- The zero fiber `A₀ = {x : R | x * c = 0}` (left annihilator set of `c`) in the partition
for `\label{Lem:koh}`. -/
def kohZeroFiber [MulZeroClass R] (c : R) : Set R :=
  {x : R | x * c = 0}

/-- Definitional unfolding of `Ring.kohZeroFiber`. -/
theorem kohZeroFiber_def [MulZeroClass R] (c : R) :
    kohZeroFiber c = {x : R | x * c = 0} :=
  rfl

@[simp, grind =]
theorem mem_kohZeroFiber_iff [MulZeroClass R] {c x : R} :
    x ∈ kohZeroFiber c ↔ x * c = 0 :=
  Iff.rfl

/-- The divisor fiber `Aᵢ = {x : R | x * c = z}` in the partition for `\label{Lem:koh}`. -/
def kohDivisorFiber [Mul R] (c z : R) : Set R :=
  {x : R | x * c = z}

/-- Definitional unfolding of `Ring.kohDivisorFiber`. -/
theorem kohDivisorFiber_def [Mul R] (c z : R) :
    kohDivisorFiber c z = {x : R | x * c = z} :=
  rfl

@[simp, grind =]
theorem mem_kohDivisorFiber_iff [Mul R] {c z x : R} :
    x ∈ kohDivisorFiber c z ↔ x * c = z :=
  Iff.rfl

end KohFibers

/-! ### 2. Repaired covering and partition theorems -/

section KohPartition

/-- For any nonzero element `z`, `Ring.kohZeroFiber c` and `Ring.kohDivisorFiber c z` are
disjoint. -/
theorem disjoint_kohZeroFiber_kohDivisorFiber {R : Type*} [MulZeroClass R] (c : R) {z : R}
    (hz : z ≠ 0) :
    Disjoint (kohZeroFiber c) (kohDivisorFiber c z) := by
  rw [Set.disjoint_left]
  intro x hx0 hxz
  rw [mem_kohZeroFiber_iff] at hx0
  rw [mem_kohDivisorFiber_iff] at hxz
  exact hz (hxz.symm.trans hx0)

/-- Distinct target elements give pairwise disjoint divisor fibers `Ring.kohDivisorFiber c z`. -/
theorem pairwiseDisjoint_kohDivisorFiber {R : Type*} [Mul R] (c : R) :
    (Set.univ : Set R).PairwiseDisjoint (kohDivisorFiber c) := by
  intro w₁ _ w₂ _ hne
  change Disjoint (kohDivisorFiber c w₁) (kohDivisorFiber c w₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_kohDivisorFiber_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- For any enumeration `z : Fin n ≃ Ring.leftZeroDivisors R`, the divisor fibers
`Ring.kohDivisorFiber c (z i : R)` are pairwise disjoint. -/
theorem pairwiseDisjoint_kohDivisorFiber_equiv {R : Type*} [MulZeroClass R] {n : ℕ}
    (c : R) (z : Fin n ≃ leftZeroDivisors R) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (fun i ↦ kohDivisorFiber c (z i : R)) := by
  intro i _ j _ hij
  refine pairwiseDisjoint_kohDivisorFiber c (Set.mem_univ _) (Set.mem_univ _) ?_
  intro heq
  exact hij (z.injective (Subtype.ext heq))

/-- Repaired covering identity for `\label{Lem:koh}`: for any semigroup with zero `R`, `n > 0`,
and bijection `z : Fin n ≃ Ring.leftZeroDivisors R`, the full `(n + 1)`-member family consisting
of `Ring.kohZeroFiber (z ⟨0, hn⟩ : R)` and `Ring.kohDivisorFiber (z ⟨0, hn⟩ : R) (z i : R)`
for `i : Fin n` covers `Set.univ : Set R`. -/
theorem iUnion_kohFibers_eq_univ {R : Type*} [SemigroupWithZero R] {n : ℕ} (hn : 0 < n)
    (z : Fin n ≃ leftZeroDivisors R) :
    kohZeroFiber (z ⟨0, hn⟩ : R) ∪
        (⋃ i : Fin n, kohDivisorFiber (z ⟨0, hn⟩ : R) (z i : R)) =
      Set.univ := by
  ext x
  simp only [Set.mem_union, mem_kohZeroFiber_iff, Set.mem_iUnion, mem_kohDivisorFiber_iff,
    Set.mem_univ, iff_true]
  have hc : IsLeftZeroDivisor (z ⟨0, hn⟩ : R) := mem_leftZeroDivisors_iff.mp (z ⟨0, hn⟩).2
  rcases mul_right_mem_zero_or_leftZeroDivisors hc x with h0 | hzd
  · exact Or.inl h0
  · refine Or.inr ⟨z.symm ⟨x * (z ⟨0, hn⟩ : R), mem_leftZeroDivisors_iff.mpr hzd⟩, ?_⟩
    exact congrArg Subtype.val
      (z.apply_symm_apply ⟨x * (z ⟨0, hn⟩ : R), mem_leftZeroDivisors_iff.mpr hzd⟩).symm

/-- Repaired partition theorem for `\label{Lem:koh}`: for any semigroup with zero `R`, `n > 0`,
and bijection `z : Fin n ≃ Ring.leftZeroDivisors R`, the nonempty sets among
`Ring.kohZeroFiber (z ⟨0, hn⟩ : R)` and `Ring.kohDivisorFiber (z ⟨0, hn⟩ : R) (z i : R)` for
`i : Fin n` form a `Setoid.IsPartition` of `R`. -/
theorem isPartition_nonempty_kohFibers {R : Type*} [SemigroupWithZero R] {n : ℕ} (hn : 0 < n)
    (z : Fin n ≃ leftZeroDivisors R) :
    Setoid.IsPartition
      {S : Set R |
        S.Nonempty ∧
          (S = kohZeroFiber (z ⟨0, hn⟩ : R) ∨
            ∃ i : Fin n, S = kohDivisorFiber (z ⟨0, hn⟩ : R) (z i : R))} := by
  let c : R := (z ⟨0, hn⟩ : R)
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · intro S₁ hS₁ S₂ hS₂ hne
    rcases hS₁.2 with rfl | ⟨i, rfl⟩ <;> rcases hS₂.2 with rfl | ⟨j, rfl⟩
    · exact False.elim (hne rfl)
    · exact disjoint_kohZeroFiber_kohDivisorFiber c (mem_leftZeroDivisors_iff.mp (z j).2).ne_zero
    · exact (disjoint_kohZeroFiber_kohDivisorFiber c
        (mem_leftZeroDivisors_iff.mp (z i).2).ne_zero).symm
    · refine pairwiseDisjoint_kohDivisorFiber c (Set.mem_univ _) (Set.mem_univ _) ?_
      intro heq
      exact hne (congrArg (kohDivisorFiber c) heq)
  · intro x
    have hx : x ∈ kohZeroFiber c ∪ ⋃ i : Fin n, kohDivisorFiber c (z i : R) := by
      rw [iUnion_kohFibers_eq_univ hn z]
      exact Set.mem_univ x
    rcases hx with hx0 | hxi
    · exact ⟨kohZeroFiber c, ⟨⟨x, hx0⟩, Or.inl rfl⟩, hx0⟩
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxi
      exact ⟨kohDivisorFiber c (z i : R), ⟨⟨x, hxi⟩, Or.inr ⟨i, rfl⟩⟩, hxi⟩
  · rintro ⟨⟨x, hx⟩, _⟩
    exact hx

end KohPartition

/-! ### 3. Standing-assumption-compliant counterexamples to the truncated family -/

section Counterexamples

private lemma leftZeroDivisors_zmod_sq_prime {p : ℕ} (hp : p.Prime) :
    leftZeroDivisors (ZMod (p ^ 2)) =
      (fun k : ℕ ↦ ((k * p : ℕ) : ZMod (p ^ 2))) '' (Finset.Ico 1 p : Set ℕ) := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← twoSidedZeroDivisors_eq_leftZeroDivisors_of_finite (ZMod (p ^ 2))]
  exact ZMod.twoSidedZeroDivisors_sq_prime hp

private lemma finite_and_ncard_leftZeroDivisors_zmod_sq_prime {p : ℕ} (hp : p.Prime) :
    (leftZeroDivisors (ZMod (p ^ 2))).Finite ∧
      (leftZeroDivisors (ZMod (p ^ 2))).ncard = p - 1 ∧
      0 < p - 1 := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hts := ZMod.ncard_twoSidedZeroDivisors_sq_prime hp
  rw [twoSidedZeroDivisors_eq_leftZeroDivisors_of_finite (ZMod (p ^ 2))] at hts
  exact ⟨hts.1, hts.2.1, hts.2.2.1⟩

/-- On the finite commutative unital ring `ZMod 4` (`n = 1` left zero divisor), the truncated
family `{A₀} ∪ {Aᵢ | i < 1 - 1}` omits `(1 : ZMod 4)` and does not equal `Set.univ` for every
bijection `z : Fin 1 ≃ Ring.leftZeroDivisors (ZMod 4)`. -/
theorem truncatedKohUnion_zmod_four_ne_univ :
    (leftZeroDivisors (ZMod 4)).Finite ∧
      0 < (leftZeroDivisors (ZMod 4)).ncard ∧
      (leftZeroDivisors (ZMod 4)).ncard = 1 ∧
      ∀ z : Fin 1 ≃ leftZeroDivisors (ZMod 4),
        (1 : ZMod 4) ∉ kohZeroFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) ∪
            (⋃ (i : Fin 1) (_ : i.1 < 1 - 1),
              kohDivisorFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) (z i : ZMod 4)) ∧
          kohZeroFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) ∪
              (⋃ (i : Fin 1) (_ : i.1 < 1 - 1),
                kohDivisorFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) (z i : ZMod 4)) ≠
            Set.univ := by
  obtain ⟨hfin, hcard, hpos⟩ := finite_and_ncard_leftZeroDivisors_zmod_sq_prime Nat.prime_two
  change (leftZeroDivisors (ZMod 4)).Finite at hfin
  change (leftZeroDivisors (ZMod 4)).ncard = 1 at hcard
  change 0 < 1 at hpos
  refine ⟨hfin, hcard ▸ hpos, hcard, fun z ↦ ?_⟩
  have hzset : leftZeroDivisors (ZMod 4) = {(2 : ZMod 4)} := by
    have h4 := leftZeroDivisors_zmod_sq_prime Nat.prime_two
    change leftZeroDivisors (ZMod 4) = _ at h4
    rw [h4]
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ico, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hk : k = 1 := by omega
      subst hk
      rfl
    · rintro rfl
      exact ⟨1, ⟨le_rfl, by decide⟩, rfl⟩
  have hc_mem : (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) = 2 := by
    have hmem := (Set.ext_iff.mp hzset (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4)).mp
      (z ⟨0, Nat.zero_lt_one⟩).2
    exact Set.mem_singleton_iff.mp hmem
  have h1_notMem :
      (1 : ZMod 4) ∉ kohZeroFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) ∪
        ⋃ (i : Fin 1) (_ : i.1 < 1 - 1),
          kohDivisorFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) (z i : ZMod 4) := by
    intro h1
    rcases h1 with h10 | h1i
    · rw [mem_kohZeroFiber_iff, hc_mem] at h10
      exact (by decide : (1 : ZMod 4) * 2 ≠ 0) h10
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1i
      obtain ⟨hi_lt, _⟩ := Set.mem_iUnion.mp hi
      exact Nat.not_lt_zero i.1 hi_lt
  refine ⟨h1_notMem, fun huniv ↦ h1_notMem ?_⟩
  rw [huniv]
  exact Set.mem_univ 1

/-- For every enumeration `z : Fin 1 ≃ Ring.leftZeroDivisors (ZMod 4)`, the nonempty sets in the
truncated family `{A₀} ∪ {Aᵢ | i < 1 - 1}` do not form a `Setoid.IsPartition` of `ZMod 4`. -/
theorem not_isPartition_nonempty_truncatedKohFibers_zmod_four
    (z : Fin 1 ≃ leftZeroDivisors (ZMod 4)) :
    ¬Setoid.IsPartition
      {S : Set (ZMod 4) |
        S.Nonempty ∧
          (S = kohZeroFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) ∨
            ∃ i : Fin 1,
              i.1 < 1 - 1 ∧
                S = kohDivisorFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) (z i : ZMod 4))} := by
  intro hpart
  have h1 : (1 : ZMod 4) ∈ ⋃₀ {S : Set (ZMod 4) |
      S.Nonempty ∧
        (S = kohZeroFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) ∨
          ∃ i : Fin 1,
            i.1 < 1 - 1 ∧
              S = kohDivisorFiber (z ⟨0, Nat.zero_lt_one⟩ : ZMod 4) (z i : ZMod 4))} := by
    rw [hpart.sUnion_eq_univ]
    exact Set.mem_univ 1
  obtain ⟨S, ⟨_, hS⟩, h1S⟩ := Set.mem_sUnion.mp h1
  apply (truncatedKohUnion_zmod_four_ne_univ.2.2.2 z).1
  rcases hS with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl h1S
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h1S⟩⟩)

/-- On the finite commutative unital ring `ZMod 9` (`n = 2` left zero divisors, so `n - 1 = 1 > 0`
gives a nonempty truncated divisor-fiber range), the truncated family `{A₀} ∪ {Aᵢ | i < 2 - 1}`
omits `(2 : ZMod 9)` and does not equal `Set.univ` for every bijection
`z : Fin 2 ≃ Ring.leftZeroDivisors (ZMod 9)`. -/
theorem truncatedKohUnion_zmod_nine_ne_univ :
    (leftZeroDivisors (ZMod 9)).Finite ∧
      0 < (leftZeroDivisors (ZMod 9)).ncard ∧
      (leftZeroDivisors (ZMod 9)).ncard = 2 ∧
      ∀ z : Fin 2 ≃ leftZeroDivisors (ZMod 9),
        (2 : ZMod 9) ∉ kohZeroFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) ∪
            (⋃ (i : Fin 2) (_ : i.1 < 2 - 1),
              kohDivisorFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) (z i : ZMod 9)) ∧
          kohZeroFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) ∪
              (⋃ (i : Fin 2) (_ : i.1 < 2 - 1),
                kohDivisorFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) (z i : ZMod 9)) ≠
            Set.univ := by
  obtain ⟨hfin, hcard, hpos⟩ := finite_and_ncard_leftZeroDivisors_zmod_sq_prime Nat.prime_three
  change (leftZeroDivisors (ZMod 9)).Finite at hfin
  change (leftZeroDivisors (ZMod 9)).ncard = 2 at hcard
  change 0 < 2 at hpos
  refine ⟨hfin, hcard ▸ hpos, hcard, fun z ↦ ?_⟩
  have hzset : leftZeroDivisors (ZMod 9) = {(3 : ZMod 9), (6 : ZMod 9)} := by
    have h9 := leftZeroDivisors_zmod_sq_prime Nat.prime_three
    change leftZeroDivisors (ZMod 9) = _ at h9
    rw [h9]
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ico, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, ⟨hk1, hk3⟩, rfl⟩
      have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by decide⟩, rfl⟩
      · exact ⟨2, ⟨by decide, by decide⟩, rfl⟩
  have hc_mem :
      (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) = 3 ∨ (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) = 6 := by
    have hmem := (Set.ext_iff.mp hzset (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9)).mp
      (z ⟨0, Nat.zero_lt_two⟩).2
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have h2_notMem :
      (2 : ZMod 9) ∉ kohZeroFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) ∪
        ⋃ (i : Fin 2) (_ : i.1 < 2 - 1),
          kohDivisorFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) (z i : ZMod 9) := by
    intro h2
    rcases h2 with h20 | h2i
    · rw [mem_kohZeroFiber_iff] at h20
      rcases hc_mem with hc3 | hc6
      · rw [hc3] at h20
        exact (by decide : (2 : ZMod 9) * 3 ≠ 0) h20
      · rw [hc6] at h20
        exact (by decide : (2 : ZMod 9) * 6 ≠ 0) h20
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h2i
      obtain ⟨hi_lt, hi_mem⟩ := Set.mem_iUnion.mp hi
      have hi0 : i = ⟨0, Nat.zero_lt_two⟩ := Fin.ext (Nat.lt_one_iff.mp hi_lt)
      rw [hi0, mem_kohDivisorFiber_iff] at hi_mem
      rcases hc_mem with hc3 | hc6
      · rw [hc3] at hi_mem
        exact (by decide : (2 : ZMod 9) * 3 ≠ 3) hi_mem
      · rw [hc6] at hi_mem
        exact (by decide : (2 : ZMod 9) * 6 ≠ 6) hi_mem
  refine ⟨h2_notMem, fun huniv ↦ h2_notMem ?_⟩
  rw [huniv]
  exact Set.mem_univ 2

/-- For every enumeration `z : Fin 2 ≃ Ring.leftZeroDivisors (ZMod 9)`, the nonempty sets in the
truncated family `{A₀} ∪ {Aᵢ | i < 2 - 1}` do not form a `Setoid.IsPartition` of `ZMod 9`. -/
theorem not_isPartition_nonempty_truncatedKohFibers_zmod_nine
    (z : Fin 2 ≃ leftZeroDivisors (ZMod 9)) :
    ¬Setoid.IsPartition
      {S : Set (ZMod 9) |
        S.Nonempty ∧
          (S = kohZeroFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) ∨
            ∃ i : Fin 2,
              i.1 < 2 - 1 ∧
                S = kohDivisorFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) (z i : ZMod 9))} := by
  intro hpart
  have h2 : (2 : ZMod 9) ∈ ⋃₀ {S : Set (ZMod 9) |
      S.Nonempty ∧
        (S = kohZeroFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) ∨
          ∃ i : Fin 2,
            i.1 < 2 - 1 ∧
              S = kohDivisorFiber (z ⟨0, Nat.zero_lt_two⟩ : ZMod 9) (z i : ZMod 9))} := by
    rw [hpart.sUnion_eq_univ]
    exact Set.mem_univ 2
  obtain ⟨S, ⟨_, hS⟩, h2S⟩ := Set.mem_sUnion.mp h2
  apply (truncatedKohUnion_zmod_nine_ne_univ.2.2.2 z).1
  rcases hS with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl h2S
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h2S⟩⟩)

/-- For every prime `p`, the finite commutative unital ring `ZMod (p ^ 2)` has `n = p - 1 > 0`
left zero divisors, and for every bijection
`z : Fin (p - 1) ≃ Ring.leftZeroDivisors (ZMod (p ^ 2))`, the truncated union
`{A₀} ∪ {Aᵢ | i < (p - 1) - 1}` fails to cover `ZMod (p ^ 2)` because the last fiber `Aₙ`
(`i = p - 2`) is nonempty. -/
theorem truncatedKohUnion_zmod_sq_prime_ne_univ {p : ℕ} (hp : p.Prime) :
    (leftZeroDivisors (ZMod (p ^ 2))).Finite ∧
      0 < (leftZeroDivisors (ZMod (p ^ 2))).ncard ∧
      (leftZeroDivisors (ZMod (p ^ 2))).ncard = p - 1 ∧
      ∀ z : Fin (p - 1) ≃ leftZeroDivisors (ZMod (p ^ 2)),
        kohZeroFiber (z ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ : ZMod (p ^ 2)) ∪
            (⋃ (i : Fin (p - 1)) (_ : i.1 < (p - 1) - 1),
              kohDivisorFiber (z ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩ : ZMod (p ^ 2))
                (z i : ZMod (p ^ 2))) ≠
          Set.univ := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨hfin, hcard, hpos⟩ := finite_and_ncard_leftZeroDivisors_zmod_sq_prime hp
  refine ⟨hfin, hcard ▸ hpos, hcard, fun z ↦ ?_⟩
  let i₀ : Fin (p - 1) := ⟨0, hpos⟩
  let iLast : Fin (p - 1) := ⟨p - 2, by omega⟩
  let c : ZMod (p ^ 2) := (z i₀ : ZMod (p ^ 2))
  let w : ZMod (p ^ 2) := (z iLast : ZMod (p ^ 2))
  have hc_mem : c ∈ leftZeroDivisors (ZMod (p ^ 2)) := (z i₀).2
  have hw_mem : w ∈ leftZeroDivisors (ZMod (p ^ 2)) := (z iLast).2
  rw [leftZeroDivisors_zmod_sq_prime hp, Set.mem_image] at hc_mem hw_mem
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := hc_mem
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := hw_mem
  rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime k₁ p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk₁.1 hk₁.2)).symm
  have hunit : IsUnit (k₁ : ZMod p) := (ZMod.isUnit_iff_coprime k₁ p).mpr hcop
  let u : (ZMod p)ˣ := hunit.unit
  let x : ℕ := ((k₂ : ZMod p) * ↑u⁻¹).val
  have hxp : ((x * k₁ : ℕ) : ZMod p) = (k₂ : ZMod p) := by
    have hx_eq : (x : ZMod p) = (k₂ : ZMod p) * ↑u⁻¹ := ZMod.natCast_zmod_val _
    calc
      ((x * k₁ : ℕ) : ZMod p) = (x : ZMod p) * (k₁ : ZMod p) := by push_cast; rfl
      _ = ((k₂ : ZMod p) * ↑u⁻¹) * ↑u := by rw [hx_eq]; rfl
      _ = (k₂ : ZMod p) := by rw [mul_assoc, u.inv_mul, mul_one]
  have hdvd_mod : ((x * k₁ : ℕ) : ℤ) ≡ (k₂ : ℤ) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hxp
  have hdvd : (p : ℤ) ∣ (k₂ : ℤ) - (x * k₁ : ℤ) :=
    Int.modEq_iff_dvd.mp hdvd_mod
  have hdvd_sq : ((p ^ 2 : ℕ) : ℤ) ∣ ((k₂ : ℤ) - (x * k₁ : ℤ)) * (p : ℤ) := by
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    calc
      ((k₂ : ℤ) - (x * k₁ : ℤ)) * (p : ℤ) = (p : ℤ) * m * (p : ℤ) := by rw [hm]
      _ = ((p ^ 2 : ℕ) : ℤ) * m := by push_cast; ring
  have hxw : (x : ZMod (p ^ 2)) * c = w := by
    rw [← hk₁_eq, ← hk₂_eq]
    have hmod_sq : ((x * k₁ * p : ℕ) : ℤ) ≡ ((k₂ * p : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have heq : ((k₂ * p : ℕ) : ℤ) - ((x * k₁ * p : ℕ) : ℤ) =
          ((k₂ : ℤ) - (x * k₁ : ℤ)) * (p : ℤ) := by
        push_cast
        ring
      rw [heq]
      exact hdvd_sq
    have hcast := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod_sq
    simpa [mul_assoc] using hcast
  have hx_mem_last : (x : ZMod (p ^ 2)) ∈ kohDivisorFiber c w := hxw
  have hx_notMem :
      (x : ZMod (p ^ 2)) ∉ kohZeroFiber c ∪
        ⋃ (i : Fin (p - 1)) (_ : i.1 < (p - 1) - 1), kohDivisorFiber c (z i : ZMod (p ^ 2)) := by
    intro hx
    rcases hx with hx0 | hxi
    · exact (disjoint_kohZeroFiber_kohDivisorFiber c
        (mem_leftZeroDivisors_iff.mp (z iLast).2).ne_zero).le_bot ⟨hx0, hx_mem_last⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxi
      obtain ⟨hi_lt, hxi_mem⟩ := Set.mem_iUnion.mp hi
      have hne : i ≠ iLast := by
        intro heq
        have hval := congrArg Fin.val heq
        change i.1 = p - 2 at hval
        omega
      have hdisj := pairwiseDisjoint_kohDivisorFiber_equiv c z
        (Set.mem_univ i) (Set.mem_univ iLast) hne
      exact hdisj.le_bot ⟨hxi_mem, hx_mem_last⟩
  intro huniv
  apply hx_notMem
  rw [huniv]
  exact Set.mem_univ _

end Counterexamples

end Ring

end Papers.arxiv_2604_23423
