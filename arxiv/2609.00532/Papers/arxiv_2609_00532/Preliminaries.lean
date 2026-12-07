module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Jiawei He, Boru Yi, Dabin
   Zheng, "Solutions to Three Conjectures and an Open Problem on Binary BCH Codes",
   arXiv:2609.00532 (v2), https://arxiv.org/abs/2609.00532. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.BCHCode.Bounds
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Section II Preliminaries for Binary BCH Codes

Formalizes Section II of Xiaoqiang Wang, Jiawei He, Boru Yi, and Dabin Zheng,
*Solutions to Three Conjectures and an Open Problem on Binary BCH Codes* (`arXiv:2609.00532v2`),
together with shared finite-field root-of-unity bridges used throughout Section III:

1. **Root criteria for binary BCH codes**:
   `mem_bchCode_three_one_of_aeval_eq_zero` and `mem_bchCode_five_one_of_aeval_eq_zero`,
   together with minimum-distance upper bounds from 3-element and 5-element root tuples
   (`hammingMinDist_bchCode_three_one_le_three_of_roots`,
   `hammingMinDist_bchCode_five_one_le_five_of_roots`).
2. **Galois-field embedding and BCH invariance under field extensions**:
   `bchCode_map_algebraMap_eq` and `exists_extension_hom_galoisField_two`, allowing root-of-unity
   constructions in `GaloisField 2 d` (`n ∣ 2 ^ d - 1`) to transfer directly to any extension
   field `E / ZMod 2` containing a primitive `n`-th root of unity.
3. **Reusable order-5 and order-21 five-element root tuples**:
   `exists_five_roots_of_order_five` and `exists_five_roots_of_order_21`.
4. **Parameters of primitive narrow-sense binary BCH codes**:
   `primitive_bch_three_one_parameters` (`[2^m - 1, 2^m - 1 - m, 3]` for `m ≥ 3`) and
   `primitive_bch_five_one_parameters` (`[2^m - 1, 2^m - 1 - 2 * m, 5]` for `m ≥ 4`).

## Main declarations

* `Papers.arxiv_2609_00532.mem_bchCode_three_one_of_aeval_eq_zero`,
  `Papers.arxiv_2609_00532.mem_bchCode_five_one_of_aeval_eq_zero`.
* `Papers.arxiv_2609_00532.hammingMinDist_bchCode_three_one_le_three_of_roots`,
  `Papers.arxiv_2609_00532.hammingMinDist_bchCode_five_one_le_five_of_roots`.
* `Papers.arxiv_2609_00532.exists_five_roots_of_order_five`,
  `Papers.arxiv_2609_00532.exists_five_roots_of_order_21`.
* `Papers.arxiv_2609_00532.primitive_bch_three_one_parameters`,
  `Papers.arxiv_2609_00532.primitive_bch_five_one_parameters`.

## Source correspondence

* Compiled LaTeX source of `arXiv:2609.00532v2`: `\label{lem:rootcriterion}`, Section II
  unlabelled Hamming-BCH lemma, and `\label{eq:5pri}`.

## Formalization Notes

None.
-/

@[expose] public section

open Coding Finset Polynomial TauCeti
open scoped IntermediateField

namespace Papers.arxiv_2609_00532

/-- Local primality instance for `2`. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section CharacteristicTwoHelpers

/-- In a field `E` extending `ZMod 2`, `(2 : E) = 0`. -/
lemma two_eq_zero_of_algebra_zmod_two {E : Type*} [Field E] [Algebra (ZMod 2) E] :
    (2 : E) = 0 := by
  calc (2 : E) = algebraMap (ZMod 2) E 2 := (map_ofNat (algebraMap (ZMod 2) E) 2).symm
    _ = algebraMap (ZMod 2) E 0 := by rw [show (2 : ZMod 2) = 0 by decide]
    _ = 0 := map_zero _

/-- In a field `E` extending `ZMod 2`, `(a + b) ^ 2 = a ^ 2 + b ^ 2`. -/
lemma add_sq_char_two {E : Type*} [Field E] [Algebra (ZMod 2) E] (a b : E) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
  linear_combination a * b * h2

/-- In a field `E` extending `ZMod 2`, `(∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2`. -/
lemma sum_sq_char_two {ι : Type*} (s : Finset ι) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (f : ι → E) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_char_two, ih]

/-- In a field `E` extending `ZMod 2`, `(u + x) ^ 3 + (u + y) ^ 3 + (u + x + y) ^ 3` equals
`u ^ 3 + x * y * (x + y)`. -/
lemma cube_sum_three_char_two {E : Type*} [Field E] [Algebra (ZMod 2) E] (u x y : E) :
    (u + x) ^ 3 + (u + y) ^ 3 + (u + x + y) ^ 3 = u ^ 3 + x * y * (x + y) := by
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
  linear_combination (u ^ 3 + x ^ 3 + y ^ 3 + 3 * u * x * y + x ^ 2 * y + x * y ^ 2 +
    3 * u ^ 2 * x + 3 * u * x ^ 2 + 3 * u ^ 2 * y + 3 * u * y ^ 2) * h2

/-- If `a ^ n = 1` in a monoid, then `a ^ (m : ZMod n).val = a ^ m` for every `m : ℕ`. -/
lemma pow_val_natCast_eq_pow {M : Type*} [Monoid M] {n : ℕ} {a : M}
    (ha : a ^ n = 1) (m : ℕ) :
    a ^ (m : ZMod n).val = a ^ m := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, ha, one_pow, mul_one]

end CharacteristicTwoHelpers

section RootCriteria

/-- **Root criterion for `\mathcal{C}_{(2, n, 3, 1)}` (`\label{lem:rootcriterion}`(1))**:
if `S : Finset (ZMod n)` satisfies `aeval β (codewordToPoly (indicatorWord n (ZMod 2) S)) = 0`,
then `indicatorWord n (ZMod 2) S ∈ bchCode (ZMod 2) n β 3 1`. -/
theorem mem_bchCode_three_one_of_aeval_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {S : Finset (ZMod n)}
    (h0 : aeval β (codewordToPoly (indicatorWord n (ZMod 2) S)) = 0) :
    indicatorWord n (ZMod 2) S ∈ bchCode (ZMod 2) n β 3 1 := by
  rw [mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hβ]
  intro k hk
  norm_num at hk
  interval_cases k
  · rw [show ((1 + (0 : ℕ) : ℤ) : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 1, pow_one]
    exact h0
  · rw [show ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 2, aeval_codewordToPoly_indicatorWord]
    rw [aeval_codewordToPoly_indicatorWord] at h0
    have hsq : (∑ j ∈ S, β ^ j.val) ^ 2 = 0 := by rw [h0, zero_pow (by decide)]
    rw [sum_sq_char_two] at hsq
    simpa [← pow_mul, mul_comm] using hsq

/-- **Root criterion for `\mathcal{C}_{(2, n, 5, 1)}` (`\label{lem:rootcriterion}`(2))**:
if `S : Finset (ZMod n)` satisfies `aeval β (...) = 0` and `aeval (β ^ 3) (...) = 0`, then
`indicatorWord n (ZMod 2) S ∈ bchCode (ZMod 2) n β 5 1`. -/
theorem mem_bchCode_five_one_of_aeval_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {S : Finset (ZMod n)}
    (h1 : aeval β (codewordToPoly (indicatorWord n (ZMod 2) S)) = 0)
    (h3 : aeval (β ^ 3) (codewordToPoly (indicatorWord n (ZMod 2) S)) = 0) :
    indicatorWord n (ZMod 2) S ∈ bchCode (ZMod 2) n β 5 1 := by
  rw [mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hβ]
  intro k hk
  norm_num at hk
  interval_cases k
  · rw [show ((1 + (0 : ℕ) : ℤ) : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 1, pow_one]
    exact h1
  · rw [show ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 2, aeval_codewordToPoly_indicatorWord]
    rw [aeval_codewordToPoly_indicatorWord] at h1
    have hsq : (∑ j ∈ S, β ^ j.val) ^ 2 = 0 := by rw [h1, zero_pow (by decide)]
    rw [sum_sq_char_two] at hsq
    simpa [← pow_mul, mul_comm] using hsq
  · rw [show ((1 + (2 : ℕ) : ℤ) : ZMod n) = ((3 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 3]
    exact h3
  · rw [show ((1 + (3 : ℕ) : ℤ) : ZMod n) = ((4 : ℕ) : ZMod n) by norm_num,
      pow_val_natCast_eq_pow hβ.pow_eq_one 4, aeval_codewordToPoly_indicatorWord]
    rw [aeval_codewordToPoly_indicatorWord] at h1
    have hsq : ((∑ j ∈ S, β ^ j.val) ^ 2) ^ 2 = 0 := by
      rw [h1, zero_pow (by decide), zero_pow (by decide)]
    rw [sum_sq_char_two, sum_sq_char_two] at hsq
    have h4 : ∑ j ∈ S, ((β ^ j.val) ^ 2) ^ 2 = ∑ j ∈ S, (β ^ 4) ^ j.val := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rwa [h4] at hsq

/-- Three pairwise distinct `n`-th roots of unity `x, y, z : E` (`CharP E 2`) with `x + y + z = 0`
certify `(bchCode (ZMod 2) n β 3 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 3`. -/
theorem hammingMinDist_bchCode_three_one_le_three_of_roots {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hz : z ^ n = 1)
    (hsum : x + y + z = 0) :
    (bchCode (ZMod 2) n β 3 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 3 := by
  classical
  let T : Finset E := {x, y, z}
  have hTcard : T.card = 3 := by simp [T, hxy, hxz, hyz]
  have hsumT : ∑ a ∈ T, a = 0 := by
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hxy, hxz, hyz, or_self, not_false_eq_true, Finset.sum_singleton]
    linear_combination hsum
  have hsumT2 : ∑ a ∈ T, a ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2) hsumT
    rw [sum_sq_char_two, zero_pow (by decide)] at hsq
    exact hsq
  have hroots : ∀ a ∈ T, a ^ n = 1 := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hle := hammingMinDist_bchCode_le_of_finset_roots (ZMod 2) hβ (δ := 3) (b := 1)
    (T := T) (by simp [T]) hroots
    (fun k hk ↦ by
      norm_num at hk
      interval_cases k
      · rw [show ((1 + (0 : ℕ) : ℤ) : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ by
          rw [pow_val_natCast_eq_pow (hroots a ha) 1, pow_one]]
        exact hsumT
      · rw [show ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ pow_val_natCast_eq_pow (hroots a ha) 2]
        exact hsumT2)
  exact hle.trans_eq hTcard

/-- Five pairwise distinct `n`-th roots of unity `x, y, z, u, v : E` (`CharP E 2`) with
`x + y + z + u + v = 0` and `x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0` certify
`(bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5`. -/
theorem hammingMinDist_bchCode_five_one_le_five_of_roots {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {x y z u v : E}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v)
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hz : z ^ n = 1) (hu : u ^ n = 1) (hv : v ^ n = 1)
    (hsum1 : x + y + z + u + v = 0)
    (hsum3 : x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0) :
    (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 := by
  classical
  let T : Finset E := {x, y, z, u, v}
  have hTcard : T.card = 5 := by
    simp [T, hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv]
  have hsumT1 : ∑ a ∈ T, a = 0 := by
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv, or_self, not_false_eq_true,
      Finset.sum_singleton]
    linear_combination hsum1
  have hsumT3 : ∑ a ∈ T, a ^ 3 = 0 := by
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv, or_self, not_false_eq_true,
      Finset.sum_singleton]
    linear_combination hsum3
  have hsumT2 : ∑ a ∈ T, a ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2) hsumT1
    rw [sum_sq_char_two, zero_pow (by decide)] at hsq
    exact hsq
  have hsumT4 : ∑ a ∈ T, a ^ 4 = 0 := by
    have hsq := congrArg (· ^ 2) hsumT2
    rw [sum_sq_char_two, zero_pow (by decide)] at hsq
    simp_rw [← pow_mul] at hsq ⊢
    exact hsq
  have hroots : ∀ a ∈ T, a ^ n = 1 := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hle := hammingMinDist_bchCode_le_of_finset_roots (ZMod 2) hβ (δ := 5) (b := 1)
    (T := T) (by simp [T]) hroots
    (fun k hk ↦ by
      norm_num at hk
      interval_cases k
      · rw [show ((1 + (0 : ℕ) : ℤ) : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ by
          rw [pow_val_natCast_eq_pow (hroots a ha) 1, pow_one]]
        exact hsumT1
      · rw [show ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ pow_val_natCast_eq_pow (hroots a ha) 2]
        exact hsumT2
      · rw [show ((1 + (2 : ℕ) : ℤ) : ZMod n) = ((3 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ pow_val_natCast_eq_pow (hroots a ha) 3]
        exact hsumT3
      · rw [show ((1 + (3 : ℕ) : ℤ) : ZMod n) = ((4 : ℕ) : ZMod n) by norm_num]
        rw [Finset.sum_congr rfl fun a ha ↦ pow_val_natCast_eq_pow (hroots a ha) 4]
        exact hsumT4)
  exact hle.trans_eq hTcard

end RootCriteria

section GaloisFieldBridge

universe u

/-- Extending the ambient field `E` along `algebraMap E L` leaves `bchGenPoly` unchanged. -/
theorem bchGenPoly_map_algebraMap_eq (F : Type*) {E L : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) :
    bchGenPoly F n (algebraMap E L β) δ b = bchGenPoly F n β δ b := by
  simp only [bchGenPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow : (algebraMap E L β) ^ i.val = IsScalarTower.toAlgHom F E L (β ^ i.val) := by
    simp
  rw [hpow]
  exact minpoly.algHom_eq (IsScalarTower.toAlgHom F E L) (algebraMap E L).injective (β ^ i.val)

/-- Extending the ambient field `E` along `algebraMap E L` leaves `bchCode` unchanged. -/
theorem bchCode_map_algebraMap_eq (F : Type*) {E L : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) :
    bchCode F n (algebraMap E L β) δ b = bchCode F n β δ b := by
  simp only [bchCode_def, bchGenPoly_map_algebraMap_eq]

/-- For `d ≥ 1` and any field `E` extending `ZMod 2`, there exists an extension field `L / E`
(together with `Algebra (ZMod 2) L` and `IsScalarTower (ZMod 2) E L`) admitting a ring
homomorphism `GaloisField 2 d →+* L`. -/
theorem exists_extension_hom_galoisField_two {E : Type u} [Field E] [Algebra (ZMod 2) E]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra E L) (_ : Algebra (ZMod 2) L)
      (_ : IsScalarTower (ZMod 2) E L), Nonempty (GaloisField 2 d →+* L) := by
  let _ := Fintype.ofFinite (GaloisField 2 d)
  let f : E[X] := X ^ (2 ^ d) - X
  let L := f.SplittingField
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 d)
  let p : (ZMod 2)[X] := minpoly (ZMod 2) α₀
  have hp_dvd : p ∣ (X ^ (2 ^ d) - X : (ZMod 2)[X]) := by
    apply minpoly.dvd (ZMod 2) α₀
    have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d (by omega)]
    simpa [hcard, sub_eq_zero] using FiniteField.pow_card α₀
  have hf_splits : (f.map (algebraMap E L)).Splits := SplittingField.splits f
  have hmap_f : (X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) =
      f.map (algebraMap E L) := by
    simp [f, Polynomial.map_sub, Polynomial.map_pow, IsScalarTower.algebraMap_eq (ZMod 2) E L]
  have hf_ne : f.map (algebraMap E L) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have h1 : (2 : ℕ) ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    have hnat : (X ^ (2 ^ d) - X : E[X]).natDegree = 2 ^ d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp; omega
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective, hnat,
      Polynomial.natDegree_zero] at hdeg
    omega
  rw [← hmap_f] at hf_splits hf_ne
  have hp_splits : (p.map (algebraMap (ZMod 2) L)).Splits :=
    Polynomial.Splits.of_dvd hf_splits hf_ne (Polynomial.map_dvd (algebraMap (ZMod 2) L) hp_dvd)
  have hp_int : IsIntegral (ZMod 2) α₀ := Algebra.IsIntegral.isIntegral α₀
  have hp_deg : (p.map (algebraMap (ZMod 2) L)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact (minpoly.degree_pos hp_int).ne'
  obtain ⟨α, hα⟩ := hp_splits.exists_eval_eq_zero hp_deg
  have haeval : eval₂ (algebraMap (ZMod 2) L) α p = 0 := by
    rwa [← Polynomial.eval_map]
  let adjoinHom : (ZMod 2)⟮α₀⟯ →+* L :=
    (AdjoinRoot.lift (algebraMap (ZMod 2) L) α haeval).comp
      (IntermediateField.adjoinRootEquivAdjoin (ZMod 2) hp_int).symm.toRingHom
  let topEquiv : GaloisField 2 d ≃ₐ[ZMod 2] (ZMod 2)⟮α₀⟯ :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα₀.symm))
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨adjoinHom.comp topEquiv.toRingHom⟩⟩

/-- In `GaloisField 2 d` (`d ≥ 1`), for every divisor `m ∣ 2 ^ d - 1`, there exists an element
`ω : GaloisField 2 d` of exact multiplicative order `m`. -/
theorem exists_orderOf_eq_of_dvd_two_pow_sub_one {d m : ℕ} (hd : 1 ≤ d) (hm : m ∣ 2 ^ d - 1) :
    ∃ ω : GaloisField 2 d, orderOf ω = m := by
  have hcard : Nat.card (GaloisField 2 d) = 2 ^ d := GaloisField.card 2 d (by omega)
  have hcard_units : Nat.card (GaloisField 2 d)ˣ = 2 ^ d - 1 := by
    rw [Nat.card_units, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)
  have hord_g : orderOf g = 2 ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_units]
  have htwo_pos : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let k := (2 ^ d - 1) / m
  have hkm : m * k = 2 ^ d - 1 := Nat.mul_div_cancel' hm
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, mul_zero] at hkm; omega
    · exact hkpos
  refine ⟨((g ^ k : (GaloisField 2 d)ˣ) : GaloisField 2 d), ?_⟩
  rw [orderOf_units, orderOf_pow, hord_g, ← hkm, Nat.gcd_mul_left_left,
    Nat.mul_div_cancel m hk_pos]

end GaloisFieldBridge

section Order5AndOrder21Roots

/-- **Order-5 root construction** (used in Lemmas 5 and 11): if `E` is a field, `5 ∣ n`,
and `ω : E` satisfies `orderOf ω = 5`, then `1, ω, ω ^ 2, ω ^ 3, ω ^ 4` are pairwise distinct
`n`-th roots of unity with sum `0` and cube-sum `0`. -/
theorem exists_five_roots_of_order_five {E : Type*} [Field E]
    {n : ℕ} (h5n : 5 ∣ n) {ω : E} (hω : orderOf ω = 5) :
    ∃ x y z u v : E,
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  have hω5 : ω ^ 5 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hω
    omega
  have hcyc : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hω_ne1)
    rw [mul_zero]
    linear_combination hω5
  have hprim : IsPrimitiveRoot ω 5 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hω5, fun l hl ↦ ?_⟩
    rw [← hω]
    exact orderOf_dvd_of_pow_eq_one hl
  have hinj : ∀ a b : ℕ, a < 5 → b < 5 → ω ^ a = ω ^ b → a = b :=
    fun a b ha hb heq ↦ hprim.pow_inj ha hb heq
  have hpow_n : ∀ k : ℕ, (ω ^ k) ^ n = 1 := by
    intro k
    obtain ⟨q, rfl⟩ := h5n
    calc (ω ^ k) ^ (5 * q) = (ω ^ 5) ^ (k * q) := by ring
      _ = 1 := by rw [hω5, one_pow]
  have hcube : 1 ^ 3 + ω ^ 3 + (ω ^ 2) ^ 3 + (ω ^ 3) ^ 3 + (ω ^ 4) ^ 3 = 0 := by
    have h6 : (ω ^ 2) ^ 3 = ω := by
      calc (ω ^ 2) ^ 3 = ω ^ 5 * ω := by ring
        _ = ω := by rw [hω5, one_mul]
    have h9 : (ω ^ 3) ^ 3 = ω ^ 4 := by
      calc (ω ^ 3) ^ 3 = ω ^ 5 * ω ^ 4 := by ring
        _ = ω ^ 4 := by rw [hω5, one_mul]
    have h12 : (ω ^ 4) ^ 3 = ω ^ 2 := by
      calc (ω ^ 4) ^ 3 = (ω ^ 5) ^ 2 * ω ^ 2 := by ring
        _ = ω ^ 2 := by rw [hω5, one_pow, one_mul]
    rw [one_pow, h6, h9, h12]
    linear_combination hcyc
  refine ⟨1, ω, ω ^ 2, ω ^ 3, ω ^ 4,
    fun h ↦ by have := hinj 0 1 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 2 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 3 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 4 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 2 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 3 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 4 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 2 3 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 2 4 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 3 4 (by decide) (by decide) (by simpa using h); omega,
    one_pow n, by simpa using hpow_n 1, hpow_n 2, hpow_n 3, hpow_n 4, hcyc, hcube⟩

/-- **Order-21 root construction** (used in Lemmas 9 and 11): if `E` extends `ZMod 2`, `21 ∣ n`,
and `θ : E` satisfies `orderOf θ = 21` and `θ ^ 6 + θ ^ 4 + θ ^ 2 + θ + 1 = 0`, then
`1, θ, θ ^ 6, θ ^ 8, θ ^ 18` are pairwise distinct `n`-th roots of unity with sum `0` and
cube-sum `0`. -/
theorem exists_five_roots_of_order_21 {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} (h21n : 21 ∣ n) {θ : E} (hθ : orderOf θ = 21)
    (hmin : θ ^ 6 + θ ^ 4 + θ ^ 2 + θ + 1 = 0) :
    ∃ x y z u v : E,
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
  have hθ21 : θ ^ 21 = 1 := by rw [← hθ]; exact pow_orderOf_eq_one θ
  have hprim : IsPrimitiveRoot θ 21 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hθ21, fun l hl ↦ ?_⟩
    rw [← hθ]
    exact orderOf_dvd_of_pow_eq_one hl
  have hinj : ∀ a b : ℕ, a < 21 → b < 21 → θ ^ a = θ ^ b → a = b :=
    fun a b ha hb heq ↦ hprim.pow_inj ha hb heq
  have hpow_n : ∀ k : ℕ, (θ ^ k) ^ n = 1 := by
    intro k
    obtain ⟨q, rfl⟩ := h21n
    calc (θ ^ k) ^ (21 * q) = (θ ^ 21) ^ (k * q) := by ring
      _ = 1 := by rw [hθ21, one_pow]
  have h6 : θ ^ 6 = θ ^ 4 + θ ^ 2 + θ + 1 := by
    calc θ ^ 6 = (θ ^ 6 + θ ^ 4 + θ ^ 2 + θ + 1) - (θ ^ 4 + θ ^ 2 + θ + 1) := by ring
      _ = 0 - (θ ^ 4 + θ ^ 2 + θ + 1) := by rw [hmin]
      _ = (θ ^ 4 + θ ^ 2 + θ + 1) - (θ ^ 4 + θ ^ 2 + θ + 1) * 2 := by ring
      _ = θ ^ 4 + θ ^ 2 + θ + 1 := by rw [h2]; ring
  have h8 : θ ^ 8 = θ ^ 3 + θ + 1 := by
    have h7 : θ ^ 7 = θ ^ 5 + θ ^ 3 + θ ^ 2 + θ := by
      calc θ ^ 7 = θ * θ ^ 6 := by ring
        _ = θ * (θ ^ 4 + θ ^ 2 + θ + 1) := by rw [h6]
        _ = θ ^ 5 + θ ^ 3 + θ ^ 2 + θ := by ring
    calc θ ^ 8 = θ * θ ^ 7 := by ring
      _ = θ * (θ ^ 5 + θ ^ 3 + θ ^ 2 + θ) := by rw [h7]
      _ = θ ^ 6 + θ ^ 4 + θ ^ 3 + θ ^ 2 := by ring
      _ = (θ ^ 4 + θ ^ 2 + θ + 1) + θ ^ 4 + θ ^ 3 + θ ^ 2 := by rw [h6]
      _ = θ ^ 3 + θ + 1 + (θ ^ 4 + θ ^ 2) * 2 := by ring
      _ = θ ^ 3 + θ + 1 := by rw [h2]; ring
  have h12 : θ ^ 12 = θ ^ 4 + θ ^ 3 + θ ^ 2 + θ := by
    have hsq : (θ ^ 6) ^ 2 = (θ ^ 4 + θ ^ 2 + θ + 1) ^ 2 := congrArg (· ^ 2) h6
    rw [add_sq_char_two, add_sq_char_two, add_sq_char_two] at hsq
    calc θ ^ 12 = (θ ^ 6) ^ 2 := by ring
      _ = (θ ^ 4) ^ 2 + (θ ^ 2) ^ 2 + θ ^ 2 + 1 ^ 2 := hsq
      _ = θ ^ 8 + θ ^ 4 + θ ^ 2 + 1 := by ring
      _ = (θ ^ 3 + θ + 1) + θ ^ 4 + θ ^ 2 + 1 := by rw [h8]
      _ = θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 2 := by ring
      _ = θ ^ 4 + θ ^ 3 + θ ^ 2 + θ := by rw [h2, add_zero]
  have h18 : θ ^ 18 = θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1 := by
    have h9 : θ ^ 9 = θ ^ 4 + θ ^ 2 + θ := by
      calc θ ^ 9 = θ * θ ^ 8 := by ring
        _ = θ * (θ ^ 3 + θ + 1) := by rw [h8]
        _ = θ ^ 4 + θ ^ 2 + θ := by ring
    have h10 : θ ^ 10 = θ ^ 5 + θ ^ 3 + θ ^ 2 := by
      calc θ ^ 10 = θ * θ ^ 9 := by ring
        _ = θ * (θ ^ 4 + θ ^ 2 + θ) := by rw [h9]
        _ = θ ^ 5 + θ ^ 3 + θ ^ 2 := by ring
    calc θ ^ 18 = θ ^ 10 * θ ^ 8 := by ring
      _ = (θ ^ 5 + θ ^ 3 + θ ^ 2) * (θ ^ 3 + θ + 1) := by rw [h10, h8]
      _ = θ ^ 8 + θ ^ 6 + θ ^ 5 + θ ^ 6 + θ ^ 4 + θ ^ 3 + θ ^ 5 + θ ^ 3 + θ ^ 2 := by ring
      _ = θ ^ 8 + θ ^ 4 + θ ^ 2 + (θ ^ 6 + θ ^ 5 + θ ^ 3) * 2 := by ring
      _ = (θ ^ 3 + θ + 1) + θ ^ 4 + θ ^ 2 := by rw [h2, h8]; ring
      _ = θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1 := by ring
  have hsum1 : 1 + θ + θ ^ 6 + θ ^ 8 + θ ^ 18 = 0 := by
    rw [h6, h8, h18]
    calc 1 + θ + (θ ^ 4 + θ ^ 2 + θ + 1) + (θ ^ 3 + θ + 1) + (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1)
        = (2 + θ * 2 + θ ^ 2 + θ ^ 3 + θ ^ 4) * 2 := by ring
      _ = 0 := by rw [h2]; ring
  have hsum3 : 1 ^ 3 + θ ^ 3 + (θ ^ 6) ^ 3 + (θ ^ 8) ^ 3 + (θ ^ 18) ^ 3 = 0 := by
    have h18_3 : (θ ^ 6) ^ 3 = θ ^ 18 := by ring
    have h24 : (θ ^ 8) ^ 3 = θ ^ 3 := by
      calc (θ ^ 8) ^ 3 = θ ^ 21 * θ ^ 3 := by ring
        _ = θ ^ 3 := by rw [hθ21, one_mul]
    have h54 : (θ ^ 18) ^ 3 = θ ^ 12 := by
      calc (θ ^ 18) ^ 3 = (θ ^ 21) ^ 2 * θ ^ 12 := by ring
        _ = θ ^ 12 := by rw [hθ21, one_pow, one_mul]
    rw [one_pow, h18_3, h24, h54, h18, h12]
    calc 1 + θ ^ 3 + (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1) + θ ^ 3 + (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ)
        = (1 + θ + θ ^ 2 + θ ^ 3 * 2 + θ ^ 4) * 2 := by ring
      _ = 0 := by rw [h2]; ring
  refine ⟨1, θ, θ ^ 6, θ ^ 8, θ ^ 18,
    fun h ↦ by have := hinj 0 1 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 6 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 8 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 0 18 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 6 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 8 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 1 18 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 6 8 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 6 18 (by decide) (by decide) (by simpa using h); omega,
    fun h ↦ by have := hinj 8 18 (by decide) (by decide) (by simpa using h); omega,
    one_pow n, by simpa using hpow_n 1, hpow_n 6, hpow_n 8, hpow_n 18, hsum1, hsum3⟩

end Order5AndOrder21Roots

section PrimitiveBCHParameters

private lemma orderOf_two_zmod_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    orderOf (2 : ZMod (2 ^ m - 1)) = m := by
  have hn_gt1 : 1 < 2 ^ m - 1 := by
    have : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  have : NeZero (2 ^ m - 1) := ⟨by omega⟩
  have h2m : (2 : ZMod (2 ^ m - 1)) ^ m = 1 := by
    have hdvd : (2 ^ m - 1) ∣ 2 ^ m - 1 := dvd_rfl
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    push_cast [h1] at hdvd
    exact sub_eq_zero.mp hdvd
  refine orderOf_eq_of_pow_and_pow_div_prime h2m ?_
  intro p hp hpm hpow
  have hk_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
  have hdvd : (2 ^ m - 1) ∣ 2 ^ (m / p) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ 2 ^ (m / p) := Nat.one_le_pow _ 2 (by decide)
    push_cast [h1]
    exact sub_eq_zero.mpr hpow
  have hpow_lt : 2 ^ (m / p) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hk_lt
  have hpos : 0 < 2 ^ (m / p) - 1 := by
    have : 2 ≤ 2 ^ (m / p) := by
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
      have : 2 ^ 1 ≤ 2 ^ (m / p) := Nat.pow_le_pow_right (by decide : 0 < 2) hdiv_pos
      simpa using this
    omega
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

private lemma exists_three_roots_in_galoisField_two {m : ℕ} (hm : 3 ≤ m) :
    ∃ x y z : GaloisField 2 m,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ^ (2 ^ m - 1) = 1 ∧ y ^ (2 ^ m - 1) = 1 ∧ z ^ (2 ^ m - 1) = 1 ∧
      x + y + z = 0 := by
  classical
  let K := GaloisField 2 m
  let _ := Fintype.ofFinite K
  have hcardK : Nat.card K = 2 ^ m := GaloisField.card 2 m (by omega)
  have h2K : (2 : K) = 0 := two_eq_zero_of_algebra_zmod_two
  have hpow_sub1 : ∀ w : K, w ≠ 0 → w ^ (2 ^ m - 1) = 1 := by
    intro w hw0
    have h := FiniteField.pow_card_sub_one_eq_one w hw0
    rwa [← Nat.card_eq_fintype_card, hcardK] at h
  have hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := by
      intro w _
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp [hall w hw0]
    have hle : Fintype.card K ≤ ({(0 : K), 1} : Finset K).card := Finset.card_le_card hsub
    have hcard2 : ({(0 : K), 1} : Finset K).card ≤ 2 := Finset.card_insert_le _ _
    rw [← Nat.card_eq_fintype_card, hcardK] at hle
    have : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  obtain ⟨a, ha0, ha1⟩ := hex_a
  have ha1_ne0 : a + 1 ≠ 0 := by
    intro h0
    apply ha1
    linear_combination h0 - h2K
  refine ⟨1, a, a + 1, ha1.symm,
    fun h ↦ ha0 (by linear_combination -h),
    fun h ↦ one_ne_zero (by linear_combination -h),
    one_pow _, hpow_sub1 a ha0, hpow_sub1 (a + 1) ha1_ne0,
    by linear_combination (1 + a) * h2K⟩

private lemma exists_five_roots_in_galoisField_two {m : ℕ} (hm : 4 ≤ m) :
    ∃ x y z u v : GaloisField 2 m,
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ (2 ^ m - 1) = 1 ∧ y ^ (2 ^ m - 1) = 1 ∧ z ^ (2 ^ m - 1) = 1 ∧
      u ^ (2 ^ m - 1) = 1 ∧ v ^ (2 ^ m - 1) = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  by_cases hm4 : m = 4
  · subst hm4
    obtain ⟨ω, hω⟩ :=
      exists_orderOf_eq_of_dvd_two_pow_sub_one (d := 4) (m := 5) (by decide) (by decide)
    exact exists_five_roots_of_order_five (by decide) hω
  · have hm5 : 5 ≤ m := by omega
    classical
    let K := GaloisField 2 m
    let _ := Fintype.ofFinite K
    have hcardK : Nat.card K = 2 ^ m := GaloisField.card 2 m (by omega)
    have hfinK : Module.finrank (ZMod 2) K = m := by
      have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [← Nat.card_eq_fintype_card, hcardK, ZMod.card] at hpow
      exact Nat.pow_right_injective (by decide) hpow.symm
    have h2K : (2 : K) = 0 := two_eq_zero_of_algebra_zmod_two
    have hpow_sub1 : ∀ w : K, w ≠ 0 → w ^ (2 ^ m - 1) = 1 := by
      intro w hw0
      have h := FiniteField.pow_card_sub_one_eq_one w hw0
      rwa [← Nat.card_eq_fintype_card, hcardK] at h
    have hex_c : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := by
        intro w _
        by_cases hw0 : w = 0
        · simp [hw0]
        · simp [hall w hw0]
      have hle : Fintype.card K ≤ ({(0 : K), 1} : Finset K).card := Finset.card_le_card hsub
      have hcard2 : ({(0 : K), 1} : Finset K).card ≤ 2 := Finset.card_insert_le _ _
      rw [← Nat.card_eq_fintype_card, hcardK] at hle
      have : 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm5
      omega
    obtain ⟨c, hc0, hc1⟩ := hex_c
    let φ : K →ₗ[ZMod 2] K :=
      { toFun := fun w ↦ w ^ 2 + w
        map_add' := fun a b ↦ by
          rw [add_sq_char_two]
          ring
        map_smul' := fun r a ↦ by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl <;> simp }
    have hker_φ : LinearMap.ker φ ≤ Submodule.span (ZMod 2) ({1} : Set K) := by
      intro w hw
      rw [LinearMap.mem_ker] at hw
      change w ^ 2 + w = 0 at hw
      have hfac : w * (w + 1) = 0 := by linear_combination hw
      rcases mul_eq_zero.mp hfac with rfl | hw1
      · exact Submodule.zero_mem _
      · have hw_eq : w = 1 := by
          have : w + 1 + 1 = 0 + 1 := congrArg (· + 1) hw1
          linear_combination this - h2K
        rw [hw_eq]
        exact Submodule.subset_span rfl
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ 1 :=
      le_trans (Submodule.finrank_mono hker_φ)
        (finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)).le
    have hrk_φ := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfinK] at hrk_φ
    let ψ : K →ₗ[ZMod 2] K :=
      { toFun := fun t ↦ (t ^ 2 + t) / c ^ 3
        map_add' := fun a b ↦ by
          rw [add_sq_char_two]
          ring
        map_smul' := fun r a ↦ by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl <;> simp }
    let L : K →ₗ[ZMod 2] (K ⧸ LinearMap.range φ) := (LinearMap.range φ).mkQ.comp ψ
    have hq_dim : Module.finrank (ZMod 2) (K ⧸ LinearMap.range φ) ≤ 1 := by
      have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
      rw [hfinK] at hq
      omega
    have hrk_L := LinearMap.finrank_range_add_finrank_ker L
    rw [hfinK] at hrk_L
    have hrange_L : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 1 :=
      le_trans (Submodule.finrank_le _) hq_dim
    have hker_L_dim : 4 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by omega
    have hfin_ker : Finite (LinearMap.ker L) := Finite.of_injective _ Subtype.val_injective
    let _ := Fintype.ofFinite (LinearMap.ker L)
    have hker_L_card : 16 ≤ Nat.card (LinearMap.ker L) := by
      have hp := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
      rw [← Nat.card_eq_fintype_card, ZMod.card] at hp
      rw [hp]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hker_L_dim
    let P1 : K[X] := C (c + 1) * X ^ 2 + C (c ^ 2 + 1) * X + C (c ^ 2 + c)
    let P2 : K[X] := C (c + 1) * X ^ 2 + C (c ^ 2 + 1) * X
    have hc1_ne : c + 1 ≠ 0 := by
      intro h
      apply hc1
      linear_combination h - h2K
    have hP1_ne : P1 ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : K[X] ↦ p.coeff 2) h0
      simp only [P1, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hcoeff
      norm_num at hcoeff
      exact hc1_ne hcoeff
    have hP2_ne : P2 ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : K[X] ↦ p.coeff 2) h0
      simp only [P2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_zero] at hcoeff
      norm_num at hcoeff
      exact hc1_ne hcoeff
    let bad : Finset K := ({0, 1, c, c + 1} : Finset K) ∪ (P1.roots.toFinset ∪ P2.roots.toFinset)
    have hbad_card : bad.card ≤ 8 := by
      have h1 : ({(0 : K), 1, c, c + 1} : Finset K).card ≤ 4 := by
        calc ({(0 : K), 1, c, c + 1} : Finset K).card
            ≤ ({(1 : K), c, c + 1} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({c, c + 1} : Finset K).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ((1 + 1) + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by decide
      have h2 : P1.roots.toFinset.card ≤ 2 := by
        calc P1.roots.toFinset.card ≤ P1.roots.card := Multiset.toFinset_card_le _
          _ ≤ P1.natDegree := Polynomial.card_roots' P1
          _ ≤ 2 := by
            dsimp [P1]
            compute_degree!
      have h3 : P2.roots.toFinset.card ≤ 2 := by
        calc P2.roots.toFinset.card ≤ P2.roots.card := Multiset.toFinset_card_le _
          _ ≤ P2.natDegree := Polynomial.card_roots' P2
          _ ≤ 2 := by
            dsimp [P2]
            compute_degree!
      calc bad.card ≤ ({(0 : K), 1, c, c + 1} : Finset K).card +
              (P1.roots.toFinset ∪ P2.roots.toFinset).card := Finset.card_union_le _ _
        _ ≤ 4 + (P1.roots.toFinset.card + P2.roots.toFinset.card) := by
              gcongr; exact Finset.card_union_le _ _
        _ ≤ 8 := by omega
    let goodFinset : Finset K := Finset.univ.filter (fun t : K ↦ t ∈ LinearMap.ker L)
    have hgood_card : 16 ≤ goodFinset.card := by
      have hcard_eq : goodFinset.card = Nat.card (LinearMap.ker L) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    have hex_t : ∃ t ∈ goodFinset, t ∉ bad := by
      by_contra hnone
      push Not at hnone
      have hsub : goodFinset ⊆ bad := fun t ht ↦ hnone t ht
      have := Finset.card_le_card hsub
      omega
    obtain ⟨t, ht_good, ht_not_bad⟩ := hex_t
    have ht_ker : t ∈ LinearMap.ker L := (Finset.mem_filter.mp ht_good).2
    have ht0 : t ≠ 0 := fun h ↦ ht_not_bad (by simp [bad, h])
    have ht1 : t ≠ 1 := fun h ↦ ht_not_bad (by simp [bad, h])
    have htc : t ≠ c := fun h ↦ ht_not_bad (by simp [bad, h])
    have htc1 : t ≠ c + 1 := fun h ↦ ht_not_bad (by simp [bad, h])
    have ht_not_P1 : t ∉ P1.roots.toFinset := fun h ↦ ht_not_bad (by simp [bad, h])
    have ht_not_P2 : t ∉ P2.roots.toFinset := fun h ↦ ht_not_bad (by simp [bad, h])
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at ht_ker
    have hφ_c : φ (1 / c) ∈ LinearMap.range φ := LinearMap.mem_range_self φ (1 / c)
    have hsum_mem : ψ t + φ (1 / c) ∈ LinearMap.range φ :=
      Submodule.add_mem _ ht_ker hφ_c
    obtain ⟨y, hy⟩ := hsum_mem
    let b : K := c * y
    have hb_eq : b ^ 2 + c * b = (t ^ 2 + t) / c + c + 1 := by
      have hy' : y ^ 2 + y = (t ^ 2 + t) / c ^ 3 + ((1 / c) ^ 2 + 1 / c) := hy
      have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc0
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
      calc b ^ 2 + c * b = c ^ 2 * (y ^ 2 + y) := by dsimp [b]; ring
        _ = c ^ 2 * ((t ^ 2 + t) / c ^ 3 + ((1 / c) ^ 2 + 1 / c)) := by rw [hy']
        _ = (t ^ 2 + t) / c + c + 1 := by field_simp [hc0, hc2, hc3]; ring
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have hfac : (t + c) * (t + c + 1) = 0 := by
        linear_combination -hmul + t * c * h2K
      rcases mul_eq_zero.mp hfac with h1 | h2
      · apply htc
        linear_combination h1 - c * h2K
      · apply htc1
        linear_combination h2 - (c + 1) * h2K
    have hbc0 : b + c ≠ 0 := by
      intro hbc
      have hb_val : b = c := by linear_combination hbc - c * h2K
      rw [hb_val] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have hfac : (t + c) * (t + c + 1) = 0 := by
        linear_combination -hmul + (t * c + c ^ 3) * h2K
      rcases mul_eq_zero.mp hfac with h1 | h2
      · apply htc
        linear_combination h1 - c * h2K
      · apply htc1
        linear_combination h2 - (c + 1) * h2K
    have hb_t : b ≠ t := by
      intro hbt
      rw [hbt] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have heval : P1.eval t = 0 := by
        simp only [P1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hmul + (c + c ^ 2 + t + t ^ 2) * h2K
      exact ht_not_P1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1_ne).mpr heval))
    have hb_t1 : b ≠ t + 1 := by
      intro hbt1
      rw [hbt1] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have heval : P2.eval t = 0 := by
        simp only [P2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hmul + (-c * t + t + t ^ 2) * h2K
      exact ht_not_P2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP2_ne).mpr heval))
    have hb_c1 : b ≠ c + 1 := by
      intro hbc1
      rw [hbc1] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have hfac : t * (t + 1) = 0 := by
        linear_combination -hmul + (c ^ 2 + c ^ 3) * h2K
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ht0 h1
      · apply ht1
        linear_combination h2 - h2K
    have hbc_t : b + c ≠ t := by
      intro hbct
      have hb_val : b = t + c := by linear_combination hbct - c * h2K
      rw [hb_val] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have heval : P1.eval t = 0 := by
        simp only [P1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hmul + (c + c ^ 2 - c ^ 2 * t - c ^ 3 + t + t ^ 2) * h2K
      exact ht_not_P1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1_ne).mpr heval))
    have hbc_t1 : b + c ≠ t + 1 := by
      intro hbct1
      have hb_val : b = t + c + 1 := by linear_combination hbct1 - c * h2K
      rw [hb_val] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have heval : P2.eval t = 0 := by
        simp only [P2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination hmul + (-c * t - c ^ 2 * t - c ^ 3 - c ^ 2 + t + t ^ 2) * h2K
      exact ht_not_P2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP2_ne).mpr heval))
    have hbc_c1 : b + c ≠ c + 1 := by
      intro hbcc1
      have hb_val : b = 1 := by linear_combination hbcc1
      rw [hb_val] at hb_eq
      have hmul := congrArg (· * c) hb_eq
      field_simp [hc0] at hmul
      have hfac : t * (t + 1) = 0 := by
        linear_combination -hmul
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ht0 h1
      · apply ht1
        linear_combination h2 - h2K
    have ht_t1 : t ≠ t + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
    have hb_bc : b ≠ b + c := fun h ↦ hc0 (by linear_combination -h)
    have hsum1 : t + (t + 1) + (c + 1) + b + (b + c) = 0 := by
      linear_combination (t + c + b + 1) * h2K
    have hsum3 : t ^ 3 + (t + 1) ^ 3 + (c + 1) ^ 3 + b ^ 3 + (b + c) ^ 3 = 0 := by
      have hcalc : c * (t ^ 3 + (t + 1) ^ 3 + (c + 1) ^ 3 + b ^ 3 + (b + c) ^ 3) =
          c ^ 2 * (b ^ 2 + c * b + ((t ^ 2 + t) / c + c + 1)) := by
        field_simp [hc0]
        linear_combination
          (c * t ^ 3 + c * t ^ 2 + c * t + c ^ 4 + c ^ 3 + c ^ 2 +
            c * b ^ 3 + c ^ 2 * b ^ 2 + c ^ 2 * b + c +
            1 + t - t * c + t ^ 2 - t ^ 2 * c + t ^ 3 - t ^ 3 * c +
            c ^ 3 * y ^ 2 + c ^ 3 * y ^ 3 - c ^ 4 - c ^ 4 * y ^ 2 - c ^ 4 * y ^ 3) * h2K
      have hzero : (t ^ 2 + t) / c + c + 1 + ((t ^ 2 + t) / c + c + 1) = 0 := by
        linear_combination ((t ^ 2 + t) / c + c + 1) * h2K
      rw [hb_eq, hzero, mul_zero, mul_eq_zero] at hcalc
      exact hcalc.resolve_left hc0
    refine ⟨t, t + 1, c + 1, b, b + c,
      ht_t1, htc1, hb_t.symm, hbc_t.symm,
      fun h ↦ htc (by linear_combination h), hb_t1.symm, hbc_t1.symm,
      hb_c1.symm, hbc_c1.symm, hb_bc,
      hpow_sub1 t ht0, hpow_sub1 (t + 1) (fun h ↦ ht1 (by linear_combination h - h2K)),
      hpow_sub1 (c + 1) hc1_ne, hpow_sub1 b hb0, hpow_sub1 (b + c) hbc0,
      hsum1, hsum3⟩

private lemma one_add_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : 1 + m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ']
      omega

private lemma one_add_two_mul_lt_two_pow {m : ℕ} (hm : 4 ≤ m) : 1 + 2 * m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ']
      omega

/-- **Primitive narrow-sense binary BCH code for `\delta = 3` (Section II)**: for `m ≥ 3` and
any primitive `(2 ^ m - 1)`-th root of unity `α : E` over `ZMod 2`,
`bchCode (ZMod 2) (2 ^ m - 1) α 3 1` has generator polynomial `minpoly (ZMod 2) α`,
dimension `2 ^ m - 1 - m`, and minimum Hamming distance `3`. -/
theorem primitive_bch_three_one_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 3 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    bchGenPoly (ZMod 2) (2 ^ m - 1) α 3 1 = minpoly (ZMod 2) α ∧
      Module.finrank (ZMod 2) (bchCode (ZMod 2) (2 ^ m - 1) α 3 1) = 2 ^ m - 1 - m ∧
      (bchCode (ZMod 2) (2 ^ m - 1) α 3 1 : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist = 3 := by
  have hm_lt : 1 + m < 2 ^ m := one_add_lt_two_pow hm
  have h8 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hcop : (2 : ℕ).Coprime (2 ^ m - 1) := by
    rw [Nat.coprime_two_left, Nat.odd_iff]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : m ≠ 0)
    rw [hk]
    omega
  have hord : orderOf (2 : ZMod (2 ^ m - 1)) = m := orderOf_two_zmod_two_pow_sub_one (by omega)
  have hpos : 2 ≤ 2 ^ (m / 2) := by
    have : 2 ^ 1 ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using this
  have hmul2 : 2 ^ (m / 2) * 2 ≤ 2 ^ m := by
    calc 2 ^ (m / 2) * 2 = 2 ^ (m / 2 + 1) := (pow_succ 2 (m / 2)).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hm_low : 2 ^ (orderOf (2 : ZMod (2 ^ m - 1)) / 2) < 2 ^ m - 1 := by
    rw [hord]
    omega
  have hm_high : 2 ^ m - 1 ≤ 2 ^ orderOf (2 : ZMod (2 ^ m - 1)) - 1 := by rw [hord]
  have hs1_up : 1 * (2 ^ orderOf (2 : ZMod (2 ^ m - 1)) - 1) ≤
      (2 ^ m - 1) * 2 ^ (orderOf (2 : ZMod (2 ^ m - 1)) / 2) := by
    rw [hord, one_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hcard1 : #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 1) = m := by
    have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks (q := 2) (n := 2 ^ m - 1) (s := 1)
      (by decide) hcop hm_low hm_high le_rfl hs1_up
    simpa [hord] using h
  have hlead1 : ZMod.IsCosetLeader (2 ^ m - 1) 2 1 := by
    simpa using ZMod.isCosetLeader_of_aks (q := 2) (n := 2 ^ m - 1) (s := 1)
      (by decide) hcop hm_low hm_high le_rfl hs1_up (by decide)
  have hdef : bchDefiningSet (Fintype.card (ZMod 2)) (2 ^ m - 1) 3 1 =
      ZMod.cyclotomicCoset (2 ^ m - 1) 2 1 := by
    rw [ZMod.card, bchDefiningSet_two_three_one hcop]
  have hleaders : bchCosetLeaders (Fintype.card (ZMod 2)) (2 ^ m - 1) 3 1 = {1} := by
    rw [bchCosetLeaders_def, hdef, ZMod.card]
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ ⟨1, ZMod.self_mem_cyclotomicCoset _ _ _,
      hx ▸ hlead1.eq_cosetLeader.symm⟩⟩
    rintro ⟨y, hy, rfl⟩
    rw [ZMod.cosetLeader_eq_of_mem hcop hy]
    exact hlead1.eq_cosetLeader.symm
  have hval1 : ((1 : ZMod (2 ^ m - 1))).val = 1 := ZMod.val_one'' (by omega)
  have hgen : bchGenPoly (ZMod 2) (2 ^ m - 1) α 3 1 = minpoly (ZMod 2) α := by
    rw [bchGenPoly_def, hleaders, Finset.prod_singleton, hval1, pow_one]
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) (2 ^ m - 1) α 3 1) = 2 ^ m - 1 - m := by
    rw [finrank_bchCode (ZMod 2) hα 3 1, hdef, hcard1]
  have hne : bchCode (ZMod 2) (2 ^ m - 1) α 3 1 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hlb : 3 ≤ (bchCode (ZMod 2) (2 ^ m - 1) α 3 1 :
      Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist :=
    bch_le_hammingMinDist_bchCode (ZMod 2) hα hne
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ := exists_extension_hom_galoisField_two (E := E) (d := m) (by omega)
  obtain ⟨x₀, y₀, z₀, hxy, hxz, hyz, hx, hy, hz, hsum⟩ := exists_three_roots_in_galoisField_two hm
  have hub_L : (bchCode (ZMod 2) (2 ^ m - 1) (algebraMap E L α) 3 1 :
      Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist ≤ 3 :=
    hammingMinDist_bchCode_three_one_le_three_of_roots
      (hα.map_of_injective (algebraMap E L).injective)
      (fun h ↦ hxy (f.injective h)) (fun h ↦ hxz (f.injective h)) (fun h ↦ hyz (f.injective h))
      (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
      (by rw [← map_pow, hz, map_one])
      (by calc f x₀ + f y₀ + f z₀ = f (x₀ + y₀ + z₀) := by simp [map_add]
        _ = 0 := by rw [hsum, map_zero])
  rw [bchCode_map_algebraMap_eq] at hub_L
  exact ⟨hgen, hdim, le_antisymm hub_L hlb⟩

/-- **Primitive narrow-sense binary BCH code for `\delta = 5`**: for `m ≥ 4` and
any primitive `(2 ^ m - 1)`-th root of unity `α : E` over `ZMod 2`,
`bchCode (ZMod 2) (2 ^ m - 1) α 5 1` has generator polynomial
`minpoly (ZMod 2) α * minpoly (ZMod 2) (α ^ 3)`, dimension `2 ^ m - 1 - 2 * m`, and minimum
Hamming distance `5`. -/
theorem primitive_bch_five_one_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 4 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    bchGenPoly (ZMod 2) (2 ^ m - 1) α 5 1 =
        minpoly (ZMod 2) α * minpoly (ZMod 2) (α ^ 3) ∧
      Module.finrank (ZMod 2) (bchCode (ZMod 2) (2 ^ m - 1) α 5 1) = 2 ^ m - 1 - 2 * m ∧
      (bchCode (ZMod 2) (2 ^ m - 1) α 5 1 : Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist = 5 := by
  have hpow_gt : 1 + 2 * m < 2 ^ m := one_add_two_mul_lt_two_pow hm
  have h16 : 16 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hcop : (2 : ℕ).Coprime (2 ^ m - 1) := by
    rw [Nat.coprime_two_left, Nat.odd_iff]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : m ≠ 0)
    rw [hk]
    omega
  have hord : orderOf (2 : ZMod (2 ^ m - 1)) = m := orderOf_two_zmod_two_pow_sub_one (by omega)
  have hpos : 4 ≤ 2 ^ (m / 2) := by
    have : 2 ^ 2 ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using this
  have hmul2 : 2 ^ (m / 2) * 2 ≤ 2 ^ m := by
    calc 2 ^ (m / 2) * 2 = 2 ^ (m / 2 + 1) := (pow_succ 2 (m / 2)).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hm_low : 2 ^ (orderOf (2 : ZMod (2 ^ m - 1)) / 2) < 2 ^ m - 1 := by
    rw [hord]
    omega
  have hm_high : 2 ^ m - 1 ≤ 2 ^ orderOf (2 : ZMod (2 ^ m - 1)) - 1 := by rw [hord]
  have hs1_up : 1 * (2 ^ orderOf (2 : ZMod (2 ^ m - 1)) - 1) ≤
      (2 ^ m - 1) * 2 ^ (orderOf (2 : ZMod (2 ^ m - 1)) / 2) := by
    rw [hord, one_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hs3_up : 3 * (2 ^ orderOf (2 : ZMod (2 ^ m - 1)) - 1) ≤
      (2 ^ m - 1) * 2 ^ (orderOf (2 : ZMod (2 ^ m - 1)) / 2) := by
    rw [hord]
    calc 3 * (2 ^ m - 1) = (2 ^ m - 1) * 3 := Nat.mul_comm _ _
      _ ≤ (2 ^ m - 1) * 2 ^ (m / 2) := Nat.mul_le_mul_left (2 ^ m - 1) (by omega)
  have hcard1 : #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 1) = m := by
    have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks (q := 2) (n := 2 ^ m - 1) (s := 1)
      (by decide) hcop hm_low hm_high le_rfl hs1_up
    simpa [hord] using h
  have hcard3 : #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 3) = m := by
    have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks (q := 2) (n := 2 ^ m - 1) (s := 3)
      (by decide) hcop hm_low hm_high (by decide) hs3_up
    simpa [hord] using h
  have hlead1 : ZMod.IsCosetLeader (2 ^ m - 1) 2 1 := by
    simpa using ZMod.isCosetLeader_of_aks (q := 2) (n := 2 ^ m - 1) (s := 1)
      (by decide) hcop hm_low hm_high le_rfl hs1_up (by decide)
  have hlead3 : ZMod.IsCosetLeader (2 ^ m - 1) 2 3 := by
    simpa using ZMod.isCosetLeader_of_aks (q := 2) (n := 2 ^ m - 1) (s := 3)
      (by decide) hcop hm_low hm_high (by decide) hs3_up (by decide)
  have hval1 : ((1 : ZMod (2 ^ m - 1))).val = 1 := ZMod.val_one'' (by omega)
  have hval3 : ((3 : ZMod (2 ^ m - 1))).val = 3 := by
    change ((3 : ℕ) : ZMod (2 ^ m - 1)).val = 3
    exact ZMod.val_natCast_of_lt (by omega)
  have h1_ne_3 : (1 : ZMod (2 ^ m - 1)) ≠ 3 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hval1, hval3] at hv
    omega
  have hdisj : Disjoint (ZMod.cyclotomicCoset (2 ^ m - 1) 2 1)
      (ZMod.cyclotomicCoset (2 ^ m - 1) 2 3) := by
    rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop (1 : ZMod (2 ^ m - 1)) 3 with heq | hd
    · exfalso
      have h13 : ZMod.cosetLeader (2 ^ m - 1) 2 1 = ZMod.cosetLeader (2 ^ m - 1) 2 3 := by
        apply ZMod.val_injective
        simp only [ZMod.val_cosetLeader, heq]
      rw [← hlead1.eq_cosetLeader, ← hlead3.eq_cosetLeader] at h13
      exact h1_ne_3 h13
    · exact hd
  have hdef : bchDefiningSet (Fintype.card (ZMod 2)) (2 ^ m - 1) 5 1 =
      ZMod.cyclotomicCoset (2 ^ m - 1) 2 1 ∪ ZMod.cyclotomicCoset (2 ^ m - 1) 2 3 := by
    rw [ZMod.card, bchDefiningSet_two_five_one hcop]
  have hdef_card : #(bchDefiningSet (Fintype.card (ZMod 2)) (2 ^ m - 1) 5 1) = 2 * m := by
    rw [hdef, Finset.card_union_of_disjoint hdisj, hcard1, hcard3]
    ring
  have hleaders : bchCosetLeaders (Fintype.card (ZMod 2)) (2 ^ m - 1) 5 1 = {1, 3} := by
    rw [bchCosetLeaders_def, hdef, ZMod.card, Finset.image_union]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · left
        rw [ZMod.cosetLeader_eq_of_mem hcop hy]
        exact hlead1.eq_cosetLeader.symm
      · right
        rw [ZMod.cosetLeader_eq_of_mem hcop hy]
        exact hlead3.eq_cosetLeader.symm
    · rintro (rfl | rfl)
      · left
        exact ⟨1, ZMod.self_mem_cyclotomicCoset _ _ _, hlead1.eq_cosetLeader.symm⟩
      · right
        exact ⟨3, ZMod.self_mem_cyclotomicCoset _ _ _, hlead3.eq_cosetLeader.symm⟩
  have hgen : bchGenPoly (ZMod 2) (2 ^ m - 1) α 5 1 =
      minpoly (ZMod 2) α * minpoly (ZMod 2) (α ^ 3) := by
    rw [bchGenPoly_def, hleaders, Finset.prod_pair h1_ne_3, hval1, pow_one, hval3]
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) (2 ^ m - 1) α 5 1) =
      2 ^ m - 1 - 2 * m := by
    rw [finrank_bchCode (ZMod 2) hα 5 1, hdef_card]
  have hne : bchCode (ZMod 2) (2 ^ m - 1) α 5 1 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hlb : 5 ≤ (bchCode (ZMod 2) (2 ^ m - 1) α 5 1 :
      Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist :=
    bch_le_hammingMinDist_bchCode (ZMod 2) hα hne
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ := exists_extension_hom_galoisField_two (E := E) (d := m) (by omega)
  obtain ⟨x₀, y₀, z₀, u₀, v₀, hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv,
    hx, hy, hz, hu, hv, hsum1, hsum3⟩ := exists_five_roots_in_galoisField_two hm
  have hmap_ne : ∀ {a b : GaloisField 2 m}, a ≠ b → f a ≠ f b :=
    fun hab h ↦ hab (f.injective h)
  have hmap_pow : ∀ a : GaloisField 2 m, a ^ (2 ^ m - 1) = 1 → (f a) ^ (2 ^ m - 1) = 1 :=
    fun a ha ↦ by rw [← map_pow, ha, map_one]
  have hmap_sum1 : f x₀ + f y₀ + f z₀ + f u₀ + f v₀ = 0 := by
    calc f x₀ + f y₀ + f z₀ + f u₀ + f v₀ = f (x₀ + y₀ + z₀ + u₀ + v₀) := by simp [map_add]
      _ = 0 := by rw [hsum1, map_zero]
  have hmap_sum3 : (f x₀) ^ 3 + (f y₀) ^ 3 + (f z₀) ^ 3 + (f u₀) ^ 3 + (f v₀) ^ 3 = 0 := by
    calc (f x₀) ^ 3 + (f y₀) ^ 3 + (f z₀) ^ 3 + (f u₀) ^ 3 + (f v₀) ^ 3
        = f (x₀ ^ 3 + y₀ ^ 3 + z₀ ^ 3 + u₀ ^ 3 + v₀ ^ 3) := by simp [map_add, map_pow]
      _ = 0 := by rw [hsum3, map_zero]
  have hub_L : (bchCode (ZMod 2) (2 ^ m - 1) (algebraMap E L α) 5 1 :
      Set (Fin (2 ^ m - 1) → ZMod 2)).hammingMinDist ≤ 5 :=
    hammingMinDist_bchCode_five_one_le_five_of_roots
      (hα.map_of_injective (algebraMap E L).injective)
      (hmap_ne hxy) (hmap_ne hxz) (hmap_ne hxu) (hmap_ne hxv)
      (hmap_ne hyz) (hmap_ne hyu) (hmap_ne hyv)
      (hmap_ne hzu) (hmap_ne hzv) (hmap_ne huv)
      (hmap_pow x₀ hx) (hmap_pow y₀ hy) (hmap_pow z₀ hz) (hmap_pow u₀ hu) (hmap_pow v₀ hv)
      hmap_sum1 hmap_sum3
  rw [bchCode_map_algebraMap_eq] at hub_L
  exact ⟨hgen, hdim, le_antisymm hub_L hlb⟩

end PrimitiveBCHParameters

end Papers.arxiv_2609_00532
