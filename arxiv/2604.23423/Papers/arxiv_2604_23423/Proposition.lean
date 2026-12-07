module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon, "Rings with Finitely Many Zero Divisors", arXiv:2604.23423 (v2),
https://arxiv.org/abs/2604.23423v2. Original paper copyright (c) 2026 Michael Kinyon, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2604_23423.KohAndHirano

import Papers.arxiv_2604_23423.SmallRings

/-!
# Commutativity of Unital Rings with One or Two Two-Sided Zero Divisors

Formalization of the final Proposition of Michael Kinyon, *"Rings with Finitely Many Zero Divisors"*
(`Ganesan.tex`, lines 74--80), together with one-sided corollaries,
intended-domain non-vacuity witnesses, and hypothesis-sharpness counterexamples:

1. **Main Proposition**: every unital ring `R` with exactly `1` or `2` two-sided zero divisors is
   commutative (stated both in `Set.ncard` and `Nat.card` form, and bundled as a `CommRing R`
   constructor). Since an infinite set has `Set.ncard = 0` and `Nat.card = 0`, the hypothesis
   `(Ring.twoSidedZeroDivisors R).ncard = 1 ∨ (Ring.twoSidedZeroDivisors R).ncard = 2`
   automatically implies finiteness of `Ring.twoSidedZeroDivisors R`, hence `Finite R` and
   `Nat.card R ≤ 9` by Hirano's theorem, leaving only `T₂(𝔽₂)` (which has `5` two-sided zero
   divisors) as a possible noncommutative unital ring.
2. **One-sided corollaries**: in a unital ring, having `1` or `2` left (resp. right) zero divisors
   likewise forces commutativity, by Koh's bound together with the coincidence of one-sided and
   two-sided zero divisors in finite unital rings.
3. **Intended-domain witnesses & sharpness**: `ZMod 4` has `1` two-sided zero divisor, `ZMod 9` and
   `ZMod 2 × ZMod 2` each have `2` two-sided zero divisors, the non-unital ring
   `Matrix.firstColumnSubring (ZMod 2)` has `1` two-sided zero divisor and is noncommutative
   (showing the unity hypothesis cannot be omitted), and the unital ring
   `Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` has `5` two-sided zero divisors and is
   noncommutative.

## Main declarations

- `Ring.mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two`,
  `Ring.commRingOfTwoSidedZeroDivisorsNcardEqOneOrTwo`,
  `Ring.mul_comm_of_natCard_twoSidedZeroDivisors_eq_one_or_two`,
  `Ring.mul_comm_of_leftZeroDivisors_ncard_eq_one_or_two`,
  `Ring.mul_comm_of_rightZeroDivisors_ncard_eq_one_or_two`.
- `ZMod.ncard_twoSidedZeroDivisors_four`, `ZMod.ncard_twoSidedZeroDivisors_nine`,
  `Ring.twoSidedZeroDivisors_zmod_two_prod_zmod_two`,
  `Ring.ncard_twoSidedZeroDivisors_zmod_two_prod_zmod_two`.
- `Ring.exists_nonUnitalRing_ncard_twoSidedZeroDivisors_eq_one_not_comm`,
  `Ring.exists_nonUnitalRing_without_one_ncard_twoSidedZeroDivisors_eq_one_not_comm`,
  `Ring.exists_ring_ncard_twoSidedZeroDivisors_eq_five_not_comm`.

## Source correspondence

- `Ganesan.tex`, lines 74--80 (Proposition and proof):
  `Ring.mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two`,
  `Ring.commRingOfTwoSidedZeroDivisorsNcardEqOneOrTwo`,
  `Ring.mul_comm_of_natCard_twoSidedZeroDivisors_eq_one_or_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_23423

namespace Ring

/-! ### 1. Commutativity for unital rings with 1 or 2 zero divisors -/

/-- A unital ring with exactly `1` or `2` two-sided zero divisors is commutative. -/
theorem mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two {R : Type*} [_root_.Ring R]
    (h : (twoSidedZeroDivisors R).ncard = 1 ∨ (twoSidedZeroDivisors R).ncard = 2)
    (x y : R) :
    x * y = y * x := by
  have hpos : 0 < (twoSidedZeroDivisors R).ncard := by
    rcases h with h1 | h2 <;> omega
  have hfin : (twoSidedZeroDivisors R).Finite := Set.finite_of_ncard_pos hpos
  have hle2 : (twoSidedZeroDivisors R).ncard ≤ 2 := by
    rcases h with h1 | h2 <;> omega
  obtain ⟨hR, hcard⟩ := finite_and_card_le_of_twoSidedZeroDivisors_ncard hpos hfin rfl
  have hcard9 : Nat.card R ≤ 9 := by
    calc
      Nat.card R ≤ ((twoSidedZeroDivisors R).ncard + 1) ^ 2 := hcard
      _ ≤ (2 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right hle2 1) 2
      _ = 9 := by decide
  by_contra hxy
  have hnc : ∃ a b : R, a * b ≠ b * a := ⟨x, y, hxy⟩
  have heq : Nonempty (R ≃+* ↥(_root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2))) :=
    @nonempty_ringEquiv_upperTriangular_of_card_le_nine R _ hR hcard9 hnc
  obtain ⟨e⟩ := heq
  have h5 : (twoSidedZeroDivisors R).ncard = 5 := by
    rw [ncard_twoSidedZeroDivisors_eq_of_ringEquiv e,
      Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two]
  omega

/-- Bundled `CommRing` instance constructed from a unital ring with `1` or `2` two-sided zero
divisors. -/
@[instance_reducible]
def commRingOfTwoSidedZeroDivisorsNcardEqOneOrTwo {R : Type*} [_root_.Ring R]
    (h : (twoSidedZeroDivisors R).ncard = 1 ∨ (twoSidedZeroDivisors R).ncard = 2) :
    CommRing R :=
  { (inferInstance : _root_.Ring R) with
    mul_comm := mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two h }

/-- `Nat.card` formulation: a unital ring with `Nat.card (Ring.twoSidedZeroDivisors R)` equal to
`1` or `2` is commutative. -/
theorem mul_comm_of_natCard_twoSidedZeroDivisors_eq_one_or_two {R : Type*} [_root_.Ring R]
    (h : Nat.card (twoSidedZeroDivisors R) = 1 ∨ Nat.card (twoSidedZeroDivisors R) = 2)
    (x y : R) :
    x * y = y * x := by
  rw [Nat.card_coe_set_eq] at h
  exact mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two h x y

/-- One-sided left corollary: a unital ring with `1` or `2` left zero divisors is commutative. -/
theorem mul_comm_of_leftZeroDivisors_ncard_eq_one_or_two {R : Type*} [_root_.Ring R]
    (h : (leftZeroDivisors R).ncard = 1 ∨ (leftZeroDivisors R).ncard = 2)
    (x y : R) :
    x * y = y * x := by
  have hpos : 0 < (leftZeroDivisors R).ncard := by
    rcases h with h1 | h2 <;> omega
  have hfin : (leftZeroDivisors R).Finite := Set.finite_of_ncard_pos hpos
  obtain ⟨hR, _⟩ := finite_and_card_le_of_leftZeroDivisors_ncard hpos hfin rfl
  have heq : twoSidedZeroDivisors R = leftZeroDivisors R :=
    @twoSidedZeroDivisors_eq_leftZeroDivisors_of_finite R _ hR
  rw [← heq] at h
  exact mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two h x y

/-- One-sided right corollary: a unital ring with `1` or `2` right zero divisors is commutative. -/
theorem mul_comm_of_rightZeroDivisors_ncard_eq_one_or_two {R : Type*} [_root_.Ring R]
    (h : (rightZeroDivisors R).ncard = 1 ∨ (rightZeroDivisors R).ncard = 2)
    (x y : R) :
    x * y = y * x := by
  have hpos : 0 < (rightZeroDivisors R).ncard := by
    rcases h with h1 | h2 <;> omega
  have hfin : (rightZeroDivisors R).Finite := Set.finite_of_ncard_pos hpos
  obtain ⟨hR, _⟩ := finite_and_card_le_of_rightZeroDivisors_ncard hpos hfin rfl
  have heq : twoSidedZeroDivisors R = rightZeroDivisors R :=
    @twoSidedZeroDivisors_eq_rightZeroDivisors_of_finite R _ hR
  rw [← heq] at h
  exact mul_comm_of_twoSidedZeroDivisors_ncard_eq_one_or_two h x y

end Ring

/-! ### 2. Intended-domain witnesses and sharpness -/

namespace ZMod

/-- `ZMod 4` has exactly `1` two-sided zero divisor, inhabiting the `n = 1` branch of the
Proposition. -/
theorem ncard_twoSidedZeroDivisors_four :
    (Ring.twoSidedZeroDivisors (_root_.ZMod 4)).ncard = 1 := by
  simpa using (ncard_twoSidedZeroDivisors_sq_prime Nat.prime_two).2.1

/-- `ZMod 9` has exactly `2` two-sided zero divisors, inhabiting the `n = 2` branch of the
Proposition. -/
theorem ncard_twoSidedZeroDivisors_nine :
    (Ring.twoSidedZeroDivisors (_root_.ZMod 9)).ncard = 2 := by
  simpa using (ncard_twoSidedZeroDivisors_sq_prime Nat.prime_three).2.1

end ZMod

namespace Ring

private lemma zmod_two_eq_zero_or_one (a : _root_.ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : _root_.ZMod 2, x = 0 ∨ x = 1) a

/-- The two-sided zero divisors of `ZMod 2 × ZMod 2` are precisely `(1, 0)` and `(0, 1)`. -/
theorem twoSidedZeroDivisors_zmod_two_prod_zmod_two :
    twoSidedZeroDivisors (_root_.ZMod 2 × _root_.ZMod 2) = {(1, 0), (0, 1)} := by
  ext ⟨a, b⟩
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit]
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp

/-- `ZMod 2 × ZMod 2` is a non-local commutative unital ring of order `4` with `2` two-sided zero
divisors, inhabiting the `n = 2` branch of the Proposition. -/
theorem ncard_twoSidedZeroDivisors_zmod_two_prod_zmod_two :
    (twoSidedZeroDivisors (_root_.ZMod 2 × _root_.ZMod 2)).ncard = 2 := by
  rw [twoSidedZeroDivisors_zmod_two_prod_zmod_two,
    Set.ncard_pair (by decide : ((1 : _root_.ZMod 2), (0 : _root_.ZMod 2)) ≠ (0, 1))]

/-- Necessity of the unity hypothesis: there exists a non-unital ring with exactly `1` two-sided
zero divisor that is noncommutative, witnessed by `Matrix.firstColumnSubring (ZMod 2)`. -/
theorem exists_nonUnitalRing_ncard_twoSidedZeroDivisors_eq_one_not_comm :
    ∃ (R : Type) (inst : NonUnitalRing R),
      (@twoSidedZeroDivisors R inst.toMulZeroClass).ncard = 1 ∧
        ∃ x y : R, @Mul.mul R inst.toMul x y ≠ @Mul.mul R inst.toMul y x :=
  ⟨↥(Matrix.firstColumnSubring (_root_.ZMod 2)), inferInstance,
    Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two.2.1,
    Matrix.not_comm_firstColumnSubring_zmod_two⟩

/-- Strengthened non-unital sharpness witness: `Matrix.firstColumnSubring (ZMod 2)` has `1`
two-sided zero divisor, is noncommutative, and possesses no two-sided multiplicative identity. -/
theorem exists_nonUnitalRing_without_one_ncard_twoSidedZeroDivisors_eq_one_not_comm :
    ∃ (R : Type) (inst : NonUnitalRing R),
      (@twoSidedZeroDivisors R inst.toMulZeroClass).ncard = 1 ∧
        (∃ x y : R, @Mul.mul R inst.toMul x y ≠ @Mul.mul R inst.toMul y x) ∧
        ¬∃ e : R, ∀ a : R, @Mul.mul R inst.toMul e a = a ∧ @Mul.mul R inst.toMul a e = a :=
  ⟨↥(Matrix.firstColumnSubring (_root_.ZMod 2)), inferInstance,
    Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two.2.1,
    Matrix.not_comm_firstColumnSubring_zmod_two,
    Matrix.not_exists_one_firstColumnSubring_zmod_two⟩

/-- Sharpness among unital rings: `Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` is a
noncommutative unital ring with `5` two-sided zero divisors. -/
theorem exists_ring_ncard_twoSidedZeroDivisors_eq_five_not_comm :
    ∃ (R : Type) (inst : _root_.Ring R),
      (@twoSidedZeroDivisors R inst.toMulZeroClass).ncard = 5 ∧
        ∃ x y : R, @Mul.mul R inst.toMul x y ≠ @Mul.mul R inst.toMul y x :=
  ⟨↥(_root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2)), inferInstance,
    Matrix.ncard_twoSidedZeroDivisors_upperTriangularSubring_fin_two_zmod_two,
    Matrix.not_comm_upperTriangularSubring_fin_two_zmod_two⟩

end Ring

end Papers.arxiv_2604_23423
