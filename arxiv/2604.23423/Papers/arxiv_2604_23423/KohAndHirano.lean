module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon, "Rings with Finitely Many Zero Divisors", arXiv:2604.23423 (v2),
https://arxiv.org/abs/2604.23423v2. Original paper copyright (c) 2026 Michael Kinyon, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import Papers.arxiv_2604_23423.Defs

import Mathlib.Algebra.Ring.Regular
import Mathlib.Combinatorics.Pigeonhole

/-!
# Koh's Theorem, Hirano's Theorem, and Sharpness Witnesses

This module formalizes the cancellation characterization of non-zero-divisors, Koh's one-sided
zero-divisor finiteness and cardinality bound (together with its left-annihilator coset structure),
Hirano's two-sided zero-divisor finiteness and cardinality bound, and commutative as well as
noncommutative non-unital sharpness witnesses for Michael Kinyon, *"Rings with Finitely Many Zero
Divisors"* (`Ganesan.tex`, lines 1--120):

1. **Cancellation equivalences**: for a nonzero element `a` in a `NonUnitalNonAssocRing`, not being
   a right (resp. left) zero divisor is equivalent to right (resp. left) regularity, i.e. right
   (resp. left) multiplicative cancellation.
2. **Koh's theorem and annihilator coset structure**: right multiplication by a left zero divisor
   `c` maps `R` into `{0} ∪ Ring.leftZeroDivisors R`, every nonempty fiber `{x : R | x * c = z}` is
   an additive coset of `NonUnitalSubring.leftAnnihilator {c}` of cardinality at most `n + 1`, and
   any associative non-unital ring with `n > 0` left (or right) zero divisors is finite of
   cardinality at most `(n + 1) ^ 2`.
3. **Hirano's theorem**: any associative non-unital ring `R` with `n > 0` two-sided zero divisors
   is finite and satisfies `Nat.card R ≤ (n + 1) ^ 2`, proved by reducing either directly to Koh's
   left bound or, when a left zero divisor `a` is right regular, to Koh's right bound on the
   principal left-ideal subring `Ring.rightMulSubring a`. Once finiteness is established, the right
   zero divisors of `Ring.rightMulSubring a` and the right-multiplied set
   `(fun z ↦ z * a) '' Ring.twoSidedZeroDivisors R` both coincide with
   `Ring.twoSidedZeroDivisors R`.
4. **Sharpness witnesses**: for every prime `p`, `ZMod (p ^ 2)` has `p - 1 > 0` two-sided zero
   divisors `p, 2p, ..., (p - 1)p` and cardinality `p ^ 2 = ((p - 1) + 1) ^ 2`; in addition, the
   order-`4` non-unital noncommutative matrix subring `Matrix.firstColumnSubring (ZMod 2)` achieves
   the `(1 + 1) ^ 2 = 4` bound with `n = 1` two-sided zero divisor.

## Main declarations

- `Ring.not_isRightZeroDivisor_iff_isRightRegular`,
  `Ring.not_isLeftZeroDivisor_iff_isLeftRegular`,
  `Ring.not_isRightZeroDivisor_iff_forall_mul_right_eq`,
  `Ring.not_isLeftZeroDivisor_iff_forall_mul_left_eq`.
- `Ring.mul_right_mem_zero_or_leftZeroDivisors`,
  `Ring.leftAnnihilator_singleton_finite_and_card_le`,
  `Ring.fiber_mul_right_eq_vadd_leftAnnihilator`,
  `Ring.ncard_fiber_mul_right_eq_card_leftAnnihilator`,
  `Ring.finite_and_card_le_of_leftZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_rightZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_natCard_leftZeroDivisors`,
  `Ring.finite_and_card_le_of_natCard_rightZeroDivisors`.
- `Ring.finite_and_card_le_of_twoSidedZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_natCard_twoSidedZeroDivisors`,
  `Ring.image_val_rightZeroDivisors_rightMulSubring_eq`.
- `ZMod.twoSidedZeroDivisors_sq_prime`, `ZMod.ncard_twoSidedZeroDivisors_sq_prime`,
  `Matrix.not_comm_firstColumnSubring_zmod_two`,
  `Matrix.not_exists_one_firstColumnSubring_zmod_two`,
  `Matrix.twoSidedZeroDivisors_firstColumnSubring_zmod_two`,
  `Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two`.

## Source correspondence

- `Ganesan.tex`, lines 62--64:
  `Ring.not_isRightZeroDivisor_iff_isRightRegular`,
  `Ring.not_isLeftZeroDivisor_iff_isLeftRegular`,
  `Ring.not_isRightZeroDivisor_iff_forall_mul_right_eq`,
  `Ring.not_isLeftZeroDivisor_iff_forall_mul_left_eq`.
- `Ganesan.tex`, lines 47--58 (`\label{Lem:koh}` and left-annihilator
  coset remark): `Ring.mul_right_mem_zero_or_leftZeroDivisors`,
  `Ring.leftAnnihilator_singleton_finite_and_card_le`,
  `Ring.fiber_mul_right_eq_vadd_leftAnnihilator`,
  `Ring.ncard_fiber_mul_right_eq_card_leftAnnihilator`,
  `Ring.finite_and_card_le_of_leftZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_rightZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_natCard_leftZeroDivisors`,
  `Ring.finite_and_card_le_of_natCard_rightZeroDivisors`.
- `Ganesan.tex`, lines 30--32 and 68--70 (Main Theorem / Hirano's
  theorem): `Ring.finite_and_card_le_of_twoSidedZeroDivisors_ncard`,
  `Ring.finite_and_card_le_of_natCard_twoSidedZeroDivisors`,
  `Ring.image_val_rightZeroDivisors_rightMulSubring_eq`.
- `Ganesan.tex`, line 37 (sharpness on `\mathbb{Z}_{p^2}`, together
  with noncommutative non-unital sharpness on `Matrix.firstColumnSubring (ZMod 2)`):
  `ZMod.twoSidedZeroDivisors_sq_prime`, `ZMod.ncard_twoSidedZeroDivisors_sq_prime`,
  `Matrix.not_comm_firstColumnSubring_zmod_two`,
  `Matrix.not_exists_one_firstColumnSubring_zmod_two`,
  `Matrix.twoSidedZeroDivisors_firstColumnSubring_zmod_two`,
  `Matrix.ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two`.

## Formalization Notes

In `Ganesan.tex`, line 53 (first paragraph of the proof of
`\label{Lem:koh}`), after defining `A_0 = {x \in R : x c = 0}` and `A_i = {x \in R : x c = z_i}`
for `i = 1, \ldots, n`, the partition family is written `{A_0, A_1, \ldots, A_{n-1}}` instead of
`{A_0, A_1, \ldots, A_n}`. This minor subscript typo does not affect the bound (which uses `n + 1`
classes in line 55) and is documented with its repaired partition identity in
`Papers/arxiv_2604_23423/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2604_23423

namespace Ring

/-! ### 1. Cancellation equivalences for nonzero elements -/

section Cancellation

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A nonzero element `a` in a non-unital, non-associative ring is not a right zero divisor if and
only if it is right regular. -/
theorem not_isRightZeroDivisor_iff_isRightRegular {a : R} (ha : a ≠ 0) :
    ¬IsRightZeroDivisor a ↔ IsRightRegular a := by
  refine ⟨fun h ↦ isRightRegular_of_non_zero_divisor a fun x hx ↦ ?_, fun hreg hzd ↦ ?_⟩
  · by_contra hx0
    exact h ((isRightZeroDivisor_def a).mpr ⟨ha, x, hx0, hx⟩)
  · obtain ⟨_, b, hb, hba⟩ := (isRightZeroDivisor_def a).mp hzd
    exact hb (hreg (hba.trans (zero_mul a).symm))

/-- A nonzero element `a` in a non-unital, non-associative ring is not a left zero divisor if and
only if it is left regular. -/
theorem not_isLeftZeroDivisor_iff_isLeftRegular {a : R} (ha : a ≠ 0) :
    ¬IsLeftZeroDivisor a ↔ IsLeftRegular a := by
  refine ⟨fun h ↦ isLeftRegular_of_non_zero_divisor a fun x hx ↦ ?_, fun hreg hzd ↦ ?_⟩
  · by_contra hx0
    exact h ((isLeftZeroDivisor_def a).mpr ⟨ha, x, hx0, hx⟩)
  · obtain ⟨_, b, hb, hab⟩ := (isLeftZeroDivisor_def a).mp hzd
    exact hb (hreg (hab.trans (mul_zero a).symm))

/-- A nonzero element `a` in a non-unital, non-associative ring is not a right zero divisor if and
only if right multiplication by `a` is cancellative. -/
theorem not_isRightZeroDivisor_iff_forall_mul_right_eq {a : R} (ha : a ≠ 0) :
    ¬IsRightZeroDivisor a ↔ ∀ x y : R, x * a = y * a → x = y :=
  (not_isRightZeroDivisor_iff_isRightRegular ha).trans
    ⟨fun h x y ↦ @h x y, fun h x y ↦ h x y⟩

/-- A nonzero element `a` in a non-unital, non-associative ring is not a left zero divisor if and
only if left multiplication by `a` is cancellative. -/
theorem not_isLeftZeroDivisor_iff_forall_mul_left_eq {a : R} (ha : a ≠ 0) :
    ¬IsLeftZeroDivisor a ↔ ∀ x y : R, a * x = a * y → x = y :=
  (not_isLeftZeroDivisor_iff_isLeftRegular ha).trans
    ⟨fun h x y ↦ @h x y, fun h x y ↦ h x y⟩

end Cancellation

/-! ### 2. Koh's theorem and left-annihilator cosets -/

section MulRightZeroOrLeftZeroDivisor

variable {R : Type*} [SemigroupWithZero R]

/-- If `c` is a left zero divisor in a semigroup with zero, then for every `x : R`, the product
`x * c` is either `0` or a left zero divisor. -/
theorem mul_right_mem_zero_or_leftZeroDivisors {c : R} (hc : IsLeftZeroDivisor c) (x : R) :
    x * c = 0 ∨ IsLeftZeroDivisor (x * c) := by
  obtain ⟨_, d, hd, hcd⟩ := (isLeftZeroDivisor_def c).mp hc
  by_cases hxc : x * c = 0
  · exact Or.inl hxc
  · refine Or.inr ((isLeftZeroDivisor_def (x * c)).mpr ⟨hxc, d, hd, ?_⟩)
    rw [mul_assoc, hcd, mul_zero]

end MulRightZeroOrLeftZeroDivisor

section Koh

variable {R : Type*} [NonUnitalRing R]

/-- If `Ring.leftZeroDivisors R` is finite of cardinality `n` and `c` is a left zero divisor, then
the left annihilator of `{c}` is finite and has cardinality at most `n + 1`. -/
theorem leftAnnihilator_singleton_finite_and_card_le {n : ℕ} {c : R}
    (hfin : (leftZeroDivisors R).Finite) (hcard : (leftZeroDivisors R).ncard = n)
    (hc : IsLeftZeroDivisor c) :
    (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R).Finite ∧
      Nat.card ↥(NonUnitalSubring.leftAnnihilator ({c} : Set R)) ≤ n + 1 := by
  have hsub : (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R) ⊆
      insert 0 (leftZeroDivisors R) := by
    intro x hx
    have hxc : x * c = 0 := NonUnitalSubring.mem_leftAnnihilator_iff.mp hx c (Set.mem_singleton c)
    by_cases hx0 : x = 0
    · exact hx0 ▸ Set.mem_insert 0 (leftZeroDivisors R)
    · exact Set.mem_insert_of_mem 0
        (mem_leftZeroDivisors_iff.mpr ((isLeftZeroDivisor_def x).mpr ⟨hx0, c, hc.ne_zero, hxc⟩))
  have hfin_ins : (insert 0 (leftZeroDivisors R)).Finite := hfin.insert 0
  refine ⟨hfin_ins.subset hsub, ?_⟩
  have hncard : Nat.card ↥(NonUnitalSubring.leftAnnihilator ({c} : Set R)) =
      (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R).ncard :=
    Nat.card_coe_set_eq (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R)
  rw [hncard]
  calc
    (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R).ncard
      ≤ (insert 0 (leftZeroDivisors R)).ncard := Set.ncard_le_ncard hsub hfin_ins
    _ = (leftZeroDivisors R).ncard + 1 :=
      Set.ncard_insert_of_notMem zero_notMem_leftZeroDivisors hfin
    _ = n + 1 := by rw [hcard]

/-- Every fiber `{x : R | x * c = z}` containing a witness `x₀` with `x₀ * c = z` equals the left
additive coset `x₀ + NonUnitalSubring.leftAnnihilator {c}`. -/
theorem fiber_mul_right_eq_vadd_leftAnnihilator {x₀ c z : R} (hx₀ : x₀ * c = z) :
    {x : R | x * c = z} =
      (fun y ↦ x₀ + y) '' (NonUnitalSubring.leftAnnihilator ({c} : Set R) : Set R) := by
  ext x
  refine ⟨fun hx ↦ ⟨-x₀ + x, ?_, add_neg_cancel_left x₀ x⟩, ?_⟩
  · refine NonUnitalSubring.mem_leftAnnihilator_iff.mpr fun u hu ↦ ?_
    rw [Set.mem_singleton_iff.mp hu, add_mul, neg_mul, hx₀, Set.mem_ofPred_eq.mp hx, neg_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    have hyc : y * c = 0 := NonUnitalSubring.mem_leftAnnihilator_iff.mp hy c (Set.mem_singleton c)
    change (x₀ + y) * c = z
    rw [add_mul, hx₀, hyc, add_zero]

/-- Any fiber `{x : R | x * c = z}` witnessed by `x₀ * c = z` has `Set.ncard` equal to the
cardinality of `NonUnitalSubring.leftAnnihilator {c}`. -/
theorem ncard_fiber_mul_right_eq_card_leftAnnihilator {x₀ c z : R} (hx₀ : x₀ * c = z) :
    {x : R | x * c = z}.ncard = Nat.card ↥(NonUnitalSubring.leftAnnihilator ({c} : Set R)) := by
  have hinj : Function.Injective (fun y : R ↦ x₀ + y) := fun y₁ y₂ h ↦ add_left_cancel h
  rw [fiber_mul_right_eq_vadd_leftAnnihilator hx₀, Set.ncard_image_of_injective _ hinj,
    ← Nat.card_coe_set_eq]
  rfl

/-- **Koh's theorem (left zero divisors)**: if an associative non-unital ring `R` has finitely
many left zero divisors and `(Ring.leftZeroDivisors R).ncard = n` with `0 < n`, then `R` is finite
and `Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_leftZeroDivisors_ncard {n : ℕ} (hn : 0 < n)
    (hfin : (leftZeroDivisors R).Finite) (hcard : (leftZeroDivisors R).ncard = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  classical
  by_contra hnot
  have hex_inj : ∃ g : Fin ((n + 1) ^ 2 + 1) → R, Function.Injective g := by
    by_cases hR : Finite R
    · have hgt : (n + 1) ^ 2 + 1 ≤ Nat.card R := by
        have hnotle : ¬Nat.card R ≤ (n + 1) ^ 2 := fun hle ↦ hnot ⟨hR, hle⟩
        omega
      let _ : Fintype R := Fintype.ofFinite R
      have hgt' : (n + 1) ^ 2 + 1 ≤ Fintype.card R := by rwa [← Nat.card_eq_fintype_card]
      exact ⟨fun i ↦ (Fintype.equivFin R).symm (Fin.castLE hgt' i),
        (Fintype.equivFin R).symm.injective.comp (Fin.castLE_injective hgt')⟩
    · let _ : Infinite R := not_finite_iff_infinite.mp hR
      exact ⟨fun i ↦ Infinite.natEmbedding R i.1,
        (Infinite.natEmbedding R).injective.comp Fin.val_injective⟩
  obtain ⟨g, hg⟩ := hex_inj
  let s : Finset R := Finset.univ.image g
  have hs_card : s.card = (n + 1) ^ 2 + 1 := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  obtain ⟨c, hc_mem⟩ := (Set.ncard_pos hfin).mp (hcard ▸ hn)
  have hc : IsLeftZeroDivisor c := mem_leftZeroDivisors_iff.mp hc_mem
  let zSet : Finset R := hfin.toFinset
  have hz_card : zSet.card = n := by
    rw [← Set.ncard_eq_toFinset_card (leftZeroDivisors R) hfin, hcard]
  have h0_notMem : (0 : R) ∉ zSet := by
    rw [Set.Finite.mem_toFinset]
    exact zero_notMem_leftZeroDivisors
  let t : Finset R := insert 0 zSet
  have ht_card : t.card = n + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, hz_card]
  have hmaps : ∀ x ∈ s, x * c ∈ t := by
    intro x _
    rcases mul_right_mem_zero_or_leftZeroDivisors hc x with h0 | hzd
    · exact h0 ▸ Finset.mem_insert_self 0 zSet
    · exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr (mem_leftZeroDivisors_iff.mpr hzd))
  have hmul_lt : t.card * (n + 1) < s.card := by
    rw [ht_card, hs_card, sq]
    exact Nat.lt_succ_self _
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hmul_lt
  let fib : Finset R := {x ∈ s | x * c = y}
  have hfib_lt : n + 1 < fib.card := hy
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hfib_lt)
  have hx₁_eq : x₁ * c = y := (Finset.mem_filter.mp hx₁).2
  let fib' : Finset R := fib.erase x₁
  have hfib'_card : n + 1 ≤ fib'.card := by
    have herase : fib'.card = fib.card - 1 := Finset.card_erase_of_mem hx₁
    omega
  have hsub_inj : Function.Injective (fun x : R ↦ x - x₁) := fun u v huv ↦ sub_left_inj.mp huv
  have hdiff_sub : fib'.image (fun x : R ↦ x - x₁) ⊆ zSet := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hx_ne, hx_fib⟩ := Finset.mem_erase.mp hx
    have hx_eq : x * c = y := (Finset.mem_filter.mp hx_fib).2
    have hdiff_zd : IsLeftZeroDivisor (x - x₁) := by
      refine (isLeftZeroDivisor_def (x - x₁)).mpr ⟨sub_ne_zero.mpr hx_ne, c, hc.ne_zero, ?_⟩
      rw [sub_mul, hx_eq, hx₁_eq, sub_self]
    exact hfin.mem_toFinset.mpr (mem_leftZeroDivisors_iff.mpr hdiff_zd)
  have hle_z : fib'.card ≤ n := by
    calc
      fib'.card = (fib'.image (fun x : R ↦ x - x₁)).card :=
        (Finset.card_image_of_injective fib' hsub_inj).symm
      _ ≤ zSet.card := Finset.card_le_card hdiff_sub
      _ = n := hz_card
  omega

/-- **Koh's theorem (right zero divisors)**: if an associative non-unital ring `R` has finitely
many right zero divisors and `(Ring.rightZeroDivisors R).ncard = n` with `0 < n`, then `R` is
finite and `Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_rightZeroDivisors_ncard {n : ℕ} (hn : 0 < n)
    (hfin : (rightZeroDivisors R).Finite) (hcard : (rightZeroDivisors R).ncard = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have hfin_op : (leftZeroDivisors Rᵐᵒᵖ).Finite := (finite_leftZeroDivisors_op_iff R).mpr hfin
  have hcard_op : (leftZeroDivisors Rᵐᵒᵖ).ncard = n := by
    rw [ncard_leftZeroDivisors_op, hcard]
  obtain ⟨hRop, hle⟩ := finite_and_card_le_of_leftZeroDivisors_ncard hn hfin_op hcard_op
  exact ⟨Finite.of_equiv Rᵐᵒᵖ MulOpposite.opEquiv.symm,
    by rwa [Nat.card_congr MulOpposite.opEquiv]⟩

/-- `Nat.card` formulation of Koh's left zero-divisor bound: if `0 < n` and
`Nat.card (Ring.leftZeroDivisors R) = n`, then `R` is finite and `Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_natCard_leftZeroDivisors {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card (leftZeroDivisors R) = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have hncard : (leftZeroDivisors R).ncard = n := by rwa [← Nat.card_coe_set_eq]
  exact finite_and_card_le_of_leftZeroDivisors_ncard hn
    (Set.finite_of_ncard_pos (hncard ▸ hn)) hncard

/-- `Nat.card` formulation of Koh's right zero-divisor bound: if `0 < n` and
`Nat.card (Ring.rightZeroDivisors R) = n`, then `R` is finite and `Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_natCard_rightZeroDivisors {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card (rightZeroDivisors R) = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have hncard : (rightZeroDivisors R).ncard = n := by rwa [← Nat.card_coe_set_eq]
  exact finite_and_card_le_of_rightZeroDivisors_ncard hn
    (Set.finite_of_ncard_pos (hncard ▸ hn)) hncard

end Koh

/-! ### 3. Hirano's theorem for two-sided zero divisors -/

section Hirano

variable {R : Type*} [NonUnitalRing R]

private lemma val_mem_twoSidedZeroDivisors_of_mem_rightZeroDivisors_rightMulSubring {a : R}
    (hal : IsLeftZeroDivisor a) (har : ¬IsRightZeroDivisor a)
    {z : ↥(rightMulSubring a)} (hz : z ∈ rightZeroDivisors ↥(rightMulSubring a)) :
    (z : R) ∈ twoSidedZeroDivisors R := by
  have ha_reg : IsRightRegular a := (not_isRightZeroDivisor_iff_isRightRegular hal.ne_zero).mp har
  obtain ⟨_, b, hb0, hab⟩ := (isLeftZeroDivisor_def a).mp hal
  have hba0 : b * a ≠ 0 := fun hba ↦ hb0 (ha_reg (hba.trans (zero_mul a).symm))
  obtain ⟨hz0, w, hw0, hwz⟩ := (isRightZeroDivisor_def z).mp (mem_rightZeroDivisors_iff.mp hz)
  have hzR0 : (z : R) ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
  have hwR0 : (w : R) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  have hwzR : (w : R) * (z : R) = 0 := congrArg Subtype.val hwz
  obtain ⟨x, hx⟩ := mem_rightMulSubring_iff.mp z.2
  have hzba : (z : R) * (b * a) = 0 := by
    rw [← hx, ← mul_assoc, mul_assoc x a b, hab, mul_zero, zero_mul]
  exact mem_twoSidedZeroDivisors_iff.mpr
    (IsTwoSidedZeroDivisor.of_left_of_right
      ((isLeftZeroDivisor_def (z : R)).mpr ⟨hzR0, b * a, hba0, hzba⟩)
      ((isRightZeroDivisor_def (z : R)).mpr ⟨hzR0, (w : R), hwR0, hwzR⟩))

/-- **Hirano's theorem**: if an associative non-unital ring `R` has finitely many two-sided zero
divisors and `(Ring.twoSidedZeroDivisors R).ncard = n` with `0 < n`, then `R` is finite and
`Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_twoSidedZeroDivisors_ncard {n : ℕ} (hn : 0 < n)
    (hfin : (twoSidedZeroDivisors R).Finite) (hcard : (twoSidedZeroDivisors R).ncard = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  by_cases hall : ∀ a : R, IsLeftZeroDivisor a → IsRightZeroDivisor a
  · have heq : leftZeroDivisors R = twoSidedZeroDivisors R := by
      ext a
      simp only [mem_leftZeroDivisors_iff, mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_def]
      exact ⟨fun h ↦ ⟨h, hall a h⟩, fun h ↦ h.1⟩
    exact finite_and_card_le_of_leftZeroDivisors_ncard hn (heq ▸ hfin) (heq ▸ hcard)
  · push Not at hall
    obtain ⟨a, hal, har⟩ := hall
    have ha_reg : IsRightRegular a :=
      (not_isRightZeroDivisor_iff_isRightRegular hal.ne_zero).mp har
    obtain ⟨_, b, hb0, hab⟩ := (isLeftZeroDivisor_def a).mp hal
    have hba0 : b * a ≠ 0 := fun hba ↦ hb0 (ha_reg (hba.trans (zero_mul a).symm))
    let ba : ↥(rightMulSubring a) := ⟨b * a, mem_rightMulSubring_iff.mpr ⟨b, rfl⟩⟩
    have hba_ne : ba ≠ 0 := fun h ↦ hba0 (congrArg Subtype.val h)
    have hba_sq : ba * ba = 0 := by
      apply Subtype.ext
      change (b * a) * (b * a) = 0
      rw [← mul_assoc, mul_assoc b a b, hab, mul_zero, zero_mul]
    have hba_mem : ba ∈ rightZeroDivisors ↥(rightMulSubring a) :=
      mem_rightZeroDivisors_iff.mpr ((isRightZeroDivisor_def ba).mpr ⟨hba_ne, ba, hba_ne, hba_sq⟩)
    have hsub : Subtype.val '' rightZeroDivisors ↥(rightMulSubring a) ⊆ twoSidedZeroDivisors R := by
      rintro _ ⟨z, hz, rfl⟩
      exact val_mem_twoSidedZeroDivisors_of_mem_rightZeroDivisors_rightMulSubring hal har hz
    have hfin_sub : (rightZeroDivisors ↥(rightMulSubring a)).Finite :=
      (Set.finite_image_iff Subtype.val_injective.injOn).mp (hfin.subset hsub)
    have hm_pos : 0 < (rightZeroDivisors ↥(rightMulSubring a)).ncard :=
      (Set.ncard_pos hfin_sub).mpr ⟨ba, hba_mem⟩
    have hm_le : (rightZeroDivisors ↥(rightMulSubring a)).ncard ≤ n := by
      calc
        (rightZeroDivisors ↥(rightMulSubring a)).ncard
          = (Subtype.val '' rightZeroDivisors ↥(rightMulSubring a)).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (twoSidedZeroDivisors R).ncard := Set.ncard_le_ncard hsub hfin
        _ = n := hcard
    obtain ⟨hfin_S, hcard_S⟩ :=
      finite_and_card_le_of_rightZeroDivisors_ncard hm_pos hfin_sub rfl
    refine ⟨Finite.of_equiv ↥(rightMulSubring a) (rightMulSubringEquivOfIsRightRegular ha_reg).symm,
      ?_⟩
    rw [← card_rightMulSubring_of_isRightRegular ha_reg]
    exact hcard_S.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hm_le 1) 2)

/-- `Nat.card` formulation of Hirano's theorem: if `0 < n` and
`Nat.card (Ring.twoSidedZeroDivisors R) = n`, then `R` is finite and `Nat.card R ≤ (n + 1) ^ 2`. -/
theorem finite_and_card_le_of_natCard_twoSidedZeroDivisors {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card (twoSidedZeroDivisors R) = n) :
    Finite R ∧ Nat.card R ≤ (n + 1) ^ 2 := by
  have hncard : (twoSidedZeroDivisors R).ncard = n := by rwa [← Nat.card_coe_set_eq]
  exact finite_and_card_le_of_twoSidedZeroDivisors_ncard hn
    (Set.finite_of_ncard_pos (hncard ▸ hn)) hncard

/-- Under the hypotheses of Hirano's theorem, if `a` is a left zero divisor that is not a right
zero divisor, then the right zero divisors of `Ring.rightMulSubring a` coincide (under coercion to
`R`) with `Ring.twoSidedZeroDivisors R`, and right multiplication by `a` permutes
`Ring.twoSidedZeroDivisors R`. -/
theorem image_val_rightZeroDivisors_rightMulSubring_eq {n : ℕ} {a : R} (hn : 0 < n)
    (hfin : (twoSidedZeroDivisors R).Finite) (hcard : (twoSidedZeroDivisors R).ncard = n)
    (hal : IsLeftZeroDivisor a) (har : ¬IsRightZeroDivisor a) :
    Subtype.val '' rightZeroDivisors ↥(rightMulSubring a) = twoSidedZeroDivisors R ∧
      (fun z ↦ z * a) '' twoSidedZeroDivisors R = twoSidedZeroDivisors R := by
  have hR : Finite R := (finite_and_card_le_of_twoSidedZeroDivisors_ncard hn hfin hcard).1
  have ha_reg : IsRightRegular a := (not_isRightZeroDivisor_iff_isRightRegular hal.ne_zero).mp har
  have htop : rightMulSubring a = ⊤ := rightMulSubring_eq_top_of_isRightRegular_of_finite ha_reg
  have hmem_all : ∀ x : R, x ∈ rightMulSubring a := fun x ↦ by
    rw [htop]
    exact NonUnitalSubring.mem_top x
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact val_mem_twoSidedZeroDivisors_of_mem_rightZeroDivisors_rightMulSubring hal har hz
  · intro u hu
    have hu_ts : IsTwoSidedZeroDivisor u := mem_twoSidedZeroDivisors_iff.mp hu
    obtain ⟨hu0, v, hv0, hvu⟩ := (isRightZeroDivisor_def u).mp hu_ts.isRightZeroDivisor
    let u' : ↥(rightMulSubring a) := ⟨u, hmem_all u⟩
    let v' : ↥(rightMulSubring a) := ⟨v, hmem_all v⟩
    have hu'0 : u' ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
    have hv'0 : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
    have hv'u' : v' * u' = 0 := Subtype.ext hvu
    exact ⟨u', mem_rightZeroDivisors_iff.mpr ((isRightZeroDivisor_def u').mpr ⟨hu'0, v', hv'0,
      hv'u'⟩), rfl⟩
  · obtain ⟨_, b, hb0, hab⟩ := (isLeftZeroDivisor_def a).mp hal
    have hba0 : b * a ≠ 0 := fun hba ↦ hb0 (ha_reg (hba.trans (zero_mul a).symm))
    have hsub : (fun z ↦ z * a) '' twoSidedZeroDivisors R ⊆ twoSidedZeroDivisors R := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_ts : IsTwoSidedZeroDivisor z := mem_twoSidedZeroDivisors_iff.mp hz
      have hza0 : z * a ≠ 0 := fun hza ↦ hz_ts.ne_zero (ha_reg (hza.trans (zero_mul a).symm))
      have hza_left : IsLeftZeroDivisor (z * a) := by
        refine (isLeftZeroDivisor_def (z * a)).mpr ⟨hza0, b * a, hba0, ?_⟩
        rw [← mul_assoc, mul_assoc z a b, hab, mul_zero, zero_mul]
      obtain ⟨_, v, hv0, hvz⟩ := (isRightZeroDivisor_def z).mp hz_ts.isRightZeroDivisor
      have hza_right : IsRightZeroDivisor (z * a) := by
        refine (isRightZeroDivisor_def (z * a)).mpr ⟨hza0, v, hv0, ?_⟩
        rw [← mul_assoc, hvz, zero_mul]
      exact mem_twoSidedZeroDivisors_iff.mpr
        (IsTwoSidedZeroDivisor.of_left_of_right hza_left hza_right)
    exact Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_image_of_injective _ ha_reg]) hfin

end Hirano

end Ring

/-! ### 4. Commutative and noncommutative non-unital sharpness witnesses -/

namespace ZMod

/-- For a prime `p`, the two-sided zero divisors of `ZMod (p ^ 2)` are precisely the nonzero
multiples `((k * p : ℕ) : ZMod (p ^ 2))` for `1 ≤ k < p`. -/
theorem twoSidedZeroDivisors_sq_prime {p : ℕ} (hp : p.Prime) :
    Ring.twoSidedZeroDivisors (_root_.ZMod (p ^ 2)) =
      (fun k : ℕ ↦ ((k * p : ℕ) : _root_.ZMod (p ^ 2))) '' (Finset.Ico 1 p : Set ℕ) := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  ext x
  simp only [Ring.mem_twoSidedZeroDivisors_iff,
    Ring.isTwoSidedZeroDivisor_iff_ne_zero_and_not_isUnit, Set.mem_image, Finset.mem_coe,
    Finset.mem_Ico]
  refine ⟨fun ⟨hx0, hnu⟩ ↦ ?_, ?_⟩
  · have hval_cast : ((x.val : ℕ) : _root_.ZMod (p ^ 2)) = x := _root_.ZMod.natCast_zmod_val x
    have hx_pos : 0 < x.val :=
      Nat.pos_of_ne_zero fun hv ↦ hx0 ((_root_.ZMod.val_eq_zero x).mp hv)
    have hx_lt : x.val < p ^ 2 := _root_.ZMod.val_lt x
    have hnot_unit : ¬IsUnit ((x.val : ℕ) : _root_.ZMod (p ^ 2)) := by rwa [hval_cast]
    have hdvd : p ∣ x.val := by
      by_contra hndvd
      exact hnot_unit
        ((_root_.ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hndvd)
    obtain ⟨k, hk⟩ := dvd_iff_exists_eq_mul_left.mp hdvd
    have hk_pos : 1 ≤ k := by
      have : 0 < k * p := hk ▸ hx_pos
      exact Nat.pos_of_mul_pos_right this
    have hk_lt : k < p := by
      have : k * p < p * p := by rwa [← hk, ← sq]
      exact (Nat.mul_lt_mul_right hp.pos).mp this
    exact ⟨k, ⟨hk_pos, hk_lt⟩, by rw [← hk, hval_cast]⟩
  · rintro ⟨k, ⟨hk1, hkp⟩, rfl⟩
    have hkp_pos : 0 < k * p := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hp.pos
    have hkp_lt : k * p < p ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hkp hp.pos
    have hne : ((k * p : ℕ) : _root_.ZMod (p ^ 2)) ≠ 0 := by
      rw [Ne, _root_.ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hkp_pos hkp_lt
    have hnu : ¬IsUnit ((k * p : ℕ) : _root_.ZMod (p ^ 2)) := by
      rw [_root_.ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2), not_not]
      exact dvd_mul_left p k
    exact ⟨hne, hnu⟩

/-- For every prime `p`, `ZMod (p ^ 2)` has `p - 1 > 0` two-sided zero divisors and achieves the
upper bound `Nat.card (ZMod (p ^ 2)) = ((p - 1) + 1) ^ 2`. -/
theorem ncard_twoSidedZeroDivisors_sq_prime {p : ℕ} (hp : p.Prime) :
    (Ring.twoSidedZeroDivisors (_root_.ZMod (p ^ 2))).Finite ∧
      (Ring.twoSidedZeroDivisors (_root_.ZMod (p ^ 2))).ncard = p - 1 ∧
      0 < p - 1 ∧
      Nat.card (_root_.ZMod (p ^ 2)) = ((p - 1) + 1) ^ 2 := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hinj :
      Set.InjOn (fun k : ℕ ↦ ((k * p : ℕ) : _root_.ZMod (p ^ 2)))
        (Finset.Ico 1 p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : k₁ * p < p ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp hk₁).2 hp.pos
    have hk₂_lt : k₂ * p < p ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp hk₂).2 hp.pos
    have hval := congrArg _root_.ZMod.val heq
    rw [_root_.ZMod.val_natCast_of_lt hk₁_lt, _root_.ZMod.val_natCast_of_lt hk₂_lt] at hval
    exact Nat.mul_right_cancel hp.pos hval
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoSidedZeroDivisors_sq_prime hp]
    exact (Finset.finite_toSet (Finset.Ico 1 p)).image _
  · rw [twoSidedZeroDivisors_sq_prime hp, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset,
      Nat.card_Ico]
  · exact Nat.sub_pos_of_lt hp.one_lt
  · rw [Nat.card_eq_fintype_card, _root_.ZMod.card, Nat.sub_add_cancel hp.pos]

end ZMod

namespace Matrix

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma firstColumnSubringEquiv_mul {R : Type*} [NonUnitalRing R]
    (A B : ↥(firstColumnSubring R)) :
    firstColumnSubringEquiv R (A * B) = (A.1 0 0 * B.1 0 0, A.1 1 0 * B.1 0 0) := by
  have hA0 : A.1 0 1 = 0 := mem_firstColumnSubring_iff.mp A.2 0
  have hA1 : A.1 1 1 = 0 := mem_firstColumnSubring_iff.mp A.2 1
  ext <;>
    simp [firstColumnSubringEquiv_apply, _root_.Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1]

/-- The first-column `2 × 2` matrix subring over `ZMod 2` is noncommutative. -/
theorem not_comm_firstColumnSubring_zmod_two :
    ∃ A B : ↥(firstColumnSubring (ZMod 2)), A * B ≠ B * A := by
  let A : ↥(firstColumnSubring (ZMod 2)) := (firstColumnSubringEquiv (ZMod 2)).symm (1, 0)
  let B : ↥(firstColumnSubring (ZMod 2)) := (firstColumnSubringEquiv (ZMod 2)).symm (0, 1)
  refine ⟨A, B, fun h ↦ ?_⟩
  have heq := congrArg (firstColumnSubringEquiv (ZMod 2)) h
  rw [firstColumnSubringEquiv_mul, firstColumnSubringEquiv_mul] at heq
  have h2 := congrArg Prod.snd heq
  simp [A, B, firstColumnSubringEquiv_symm_apply] at h2

/-- The first-column `2 × 2` matrix subring over `ZMod 2` has no two-sided multiplicative
identity. -/
theorem not_exists_one_firstColumnSubring_zmod_two :
    ¬∃ e : ↥(firstColumnSubring (ZMod 2)), ∀ A, e * A = A ∧ A * e = A := by
  rintro ⟨e, he⟩
  let B : ↥(firstColumnSubring (ZMod 2)) := (firstColumnSubringEquiv (ZMod 2)).symm (0, 1)
  have heB := congrArg (firstColumnSubringEquiv (ZMod 2)) (he B).1
  rw [firstColumnSubringEquiv_mul] at heB
  have h2 := congrArg Prod.snd heB
  simp [B, firstColumnSubringEquiv_symm_apply] at h2

/-- The unique two-sided zero divisor of `Matrix.firstColumnSubring (ZMod 2)` is the matrix with
first column `(0, 1)`. -/
theorem twoSidedZeroDivisors_firstColumnSubring_zmod_two :
    Ring.twoSidedZeroDivisors ↥(firstColumnSubring (ZMod 2)) =
      {(firstColumnSubringEquiv (ZMod 2)).symm (0, 1)} := by
  let B : ↥(firstColumnSubring (ZMod 2)) := (firstColumnSubringEquiv (ZMod 2)).symm (0, 1)
  have hB0 : B ≠ 0 := by
    intro h
    have h2 := congrArg (fun M ↦ (firstColumnSubringEquiv (ZMod 2) M).2) h
    simp [B] at h2
  have hBB : B * B = 0 := by
    apply (firstColumnSubringEquiv (ZMod 2)).injective
    rw [firstColumnSubringEquiv_mul]
    simp [B, firstColumnSubringEquiv_symm_apply]
  ext M
  simp only [Ring.mem_twoSidedZeroDivisors_iff, Set.mem_singleton_iff]
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · obtain ⟨_, W, hW0, hWM⟩ := (Ring.isRightZeroDivisor_def M).mp hM.isRightZeroDivisor
    have hM00 : M.1 0 0 = 0 := by
      rcases zmod_two_eq_zero_or_one (M.1 0 0) with hx | hx
      · exact hx
      · exfalso
        apply hW0
        apply (firstColumnSubringEquiv (ZMod 2)).injective
        have hmul := congrArg (firstColumnSubringEquiv (ZMod 2)) hWM
        rw [firstColumnSubringEquiv_mul, hx, mul_one, mul_one] at hmul
        exact hmul
    have hM10 : M.1 1 0 = 1 := by
      rcases zmod_two_eq_zero_or_one (M.1 1 0) with hy | hy
      · exfalso
        apply hM.ne_zero
        apply (firstColumnSubringEquiv (ZMod 2)).injective
        ext <;> simp [hM00, hy]
      · exact hy
    apply (firstColumnSubringEquiv (ZMod 2)).injective
    ext <;> simp [hM00, hM10]
  · rw [hM]
    exact Ring.IsTwoSidedZeroDivisor.of_left_of_right
      ((Ring.isLeftZeroDivisor_def B).mpr ⟨hB0, B, hB0, hBB⟩)
      ((Ring.isRightZeroDivisor_def B).mpr ⟨hB0, B, hB0, hBB⟩)

/-- The noncommutative non-unital ring `Matrix.firstColumnSubring (ZMod 2)` has `1` two-sided zero
divisor and cardinality `4 = (1 + 1) ^ 2`, witnessing sharpness of Hirano's bound without
commutativity or a multiplicative identity. -/
theorem ncard_twoSidedZeroDivisors_firstColumnSubring_zmod_two :
    (Ring.twoSidedZeroDivisors ↥(firstColumnSubring (ZMod 2))).Finite ∧
      (Ring.twoSidedZeroDivisors ↥(firstColumnSubring (ZMod 2))).ncard = 1 ∧
      Nat.card ↥(firstColumnSubring (ZMod 2)) = (1 + 1) ^ 2 := by
  rw [twoSidedZeroDivisors_firstColumnSubring_zmod_two]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _, card_firstColumnSubring_zmod_two⟩

end Matrix

end Papers.arxiv_2604_23423
