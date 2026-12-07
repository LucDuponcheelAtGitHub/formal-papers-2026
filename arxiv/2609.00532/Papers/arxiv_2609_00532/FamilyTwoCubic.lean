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

public import Papers.arxiv_2609_00532.Preliminaries

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.AdjoinRoot

/-!
# Section III.B (Part 1): Binary BCH Codes `C_{(2, 2^{2s} + 2^s + 1, 3, 1)}`

Formalizes the first half of Section III.B of Xiaoqiang Wang, Jiawei He, Boru Yi, and Dabin
Zheng, *Solutions to Three Conjectures and an Open Problem on Binary BCH Codes*
(`arXiv:2609.00532v2`), settling Conjecture 5.3 of Chen et al.:

1. **Irreducible cubic existence**:
   `exists_irreducible_cubic_char_two` shows `X^3 + a X^2 + (a + 1) X + 1` is irreducible over
   `\mathbb{F}_{2^s}` for some `a` (`s ≥ 2`).
2. **Parameters of `\mathcal{C}_{(2, n, 3, 1)}` (`\label{thm:conj59}`, Examples 3–4)**:
   `bch_family_two_three_one_parameters` establishes `[n, n - 3s, 3]` for `s ≥ 2` and
   `n = 2^{2s} + 2^s + 1`, instantiated at `s = 2` (`[21, 15, 3]`) and `s = 3` (`[73, 64, 3]`).

## Main declarations

* `Papers.arxiv_2609_00532.exists_irreducible_cubic_char_two`
* `Papers.arxiv_2609_00532.bch_family_two_three_one_parameters`
* `Papers.arxiv_2609_00532.example_family_two_three_one_s_eq_two`
* `Papers.arxiv_2609_00532.example_family_two_three_one_s_eq_three`

## Source correspondence

* `arXiv:2609.00532v2`, Section III.B: `\label{lem:irreduciblecubic}`,
  Example 3, and Example 4.

## Formalization Notes

None.
-/

@[expose] public section

open Coding Finset Polynomial TauCeti
open scoped IntermediateField

namespace Papers.arxiv_2609_00532

/-- Local primality instance for `2`. -/
local instance instFactPrimeTwoFamilyTwoCubic : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section ArithmeticAndCosets

private lemma two_pow_sub_one_mul_family_two {s n : ℕ} (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    (2 ^ s - 1) * n = 2 ^ (3 * s) - 1 := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have h2s : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have h3s : 2 ^ (3 * s) = 2 ^ s * (2 ^ s * 2 ^ s) := by
    rw [show 3 * s = s + (s + s) by omega, pow_add, pow_add]
  rw [hn, h2s, h3s, Nat.sub_mul, one_mul]
  have : 2 ^ s * (2 ^ s * 2 ^ s + 2 ^ s + 1) =
      2 ^ s * (2 ^ s * 2 ^ s) + (2 ^ s * 2 ^ s + 2 ^ s) := by ring
  omega

private lemma family_two_dvd_two_pow_three_mul_sub_one {s n : ℕ}
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) : n ∣ 2 ^ (3 * s) - 1 :=
  ⟨2 ^ s - 1, by rw [mul_comm n (2 ^ s - 1), two_pow_sub_one_mul_family_two hn]⟩

private lemma six_mul_lt_two_pow_two_mul {s : ℕ} (hs : 3 ≤ s) : 6 * s < 2 ^ (2 * s) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by decide)
      have h2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      omega

private lemma family_two_coprime_two {s n : ℕ} (hs : 1 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) : (2 : ℕ).Coprime n := by
  rw [Nat.coprime_two_left, Nat.odd_iff]
  obtain ⟨k1, hk1⟩ := dvd_pow_self 2 (by omega : 2 * s ≠ 0)
  obtain ⟨k2, hk2⟩ := dvd_pow_self 2 (by omega : s ≠ 0); omega

private lemma orderOf_two_zmod_family_two {s n : ℕ} (hs : 1 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) : orderOf (2 : ZMod n) = 3 * s := by
  have h2_3s : (2 : ZMod n) ^ (3 * s) = 1 := by
    have hdvd := family_two_dvd_two_pow_three_mul_sub_one hn
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    push_cast [Nat.one_le_pow (3 * s) 2 (by decide)] at hdvd; exact sub_eq_zero.mp hdvd
  have hdvd_3s : orderOf (2 : ZMod n) ∣ 3 * s := orderOf_dvd_of_pow_eq_one h2_3s
  have hord_pos : 0 < orderOf (2 : ZMod n) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd_3s; omega
  refine Nat.dvd_antisymm hdvd_3s ?_; by_contra hnot; obtain ⟨k, hk⟩ := hdvd_3s
  have hk_ge2 : 2 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    exacts [by omega, if hk1 : k = 1 then absurd (by rw [hk, hk1, mul_one]) hnot else by omega]
  have hm_lt_2s : orderOf (2 : ZMod n) < 2 * s := by
    have := le_trans (Nat.mul_le_mul_left (orderOf (2 : ZMod n)) hk_ge2) hk.symm.le; omega
  have hdvd_m : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast [Nat.one_le_pow _ 2 (by decide)]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one (2 : ZMod n))
  have hpos_m : 0 < 2 ^ orderOf (2 : ZMod n) - 1 := by
    have : 2 ≤ 2 ^ orderOf (2 : ZMod n) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hord_pos
    omega
  have hlt_n : 2 ^ orderOf (2 : ZMod n) - 1 < n := by
    have hpow_lt := Nat.pow_lt_pow_right (by decide : 1 < 2) hm_lt_2s
    have hle_n : 2 ^ (2 * s) ≤ n := by rw [hn, add_assoc]; exact Nat.le_add_right _ _
    exact lt_of_le_of_lt (Nat.sub_le _ 1) (lt_of_lt_of_le hpow_lt hle_n)
  exact absurd (Nat.le_of_dvd hpos_m hdvd_m) (not_le.mpr hlt_n)

private lemma aks_bounds_family_two {s n : ℕ} (hs : 2 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    2 ^ (orderOf (2 : ZMod n) / 2) < n ∧ n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by
  have hord := orderOf_two_zmod_family_two (by omega) hn
  refine ⟨?_, ?_⟩
  · rw [hord]; have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : (3 * s) / 2 < 2 * s)
    exact lt_of_lt_of_le hlt (by rw [hn, add_assoc]; exact Nat.le_add_right _ _)
  · rw [hord, ← two_pow_sub_one_mul_family_two hn]
    have : 4 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
    exact Nat.le_mul_of_pos_left _ (by omega)

private lemma card_cyclotomicCoset_one_family_two {s n : ℕ} [NeZero n] (hs : 2 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    #(ZMod.cyclotomicCoset n 2 1) = 3 * s ∧ ZMod.IsCosetLeader n 2 1 := by
  have hcop := family_two_coprime_two (by omega) hn
  have hord := orderOf_two_zmod_family_two (by omega) hn
  obtain ⟨hm_low, hm_high⟩ := aks_bounds_family_two hs hn
  have hs1_up : 1 * (2 ^ orderOf (2 : ZMod n) - 1) ≤ n * 2 ^ (orderOf (2 : ZMod n) / 2) := by
    rw [hord, one_mul, ← two_pow_sub_one_mul_family_two hn, mul_comm]
    exact Nat.mul_le_mul_left n (le_trans (Nat.sub_le _ 1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ (3 * s) / 2)))
  exact ⟨by
      have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks
        (by decide : 2 ≤ 2) hcop hm_low hm_high (by decide : 1 ≤ 1) hs1_up
      simpa [hord] using h,
    by
      have h := ZMod.isCosetLeader_of_aks
        (by decide : 2 ≤ 2) hcop hm_low hm_high (by decide : 1 ≤ 1) hs1_up (by decide)
      simpa using h⟩

private lemma card_cyclotomicCoset_three_family_two {s n : ℕ} [NeZero n] (hs : 3 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    #(ZMod.cyclotomicCoset n 2 3) = 3 * s ∧ ZMod.IsCosetLeader n 2 3 := by
  by_cases hs3 : s = 3
  · subst hs3; have hn73 : n = 73 := by omega
    have hset : ZMod.cyclotomicCoset 73 2 3 =
        ({3, 6, 12, 24, 48, 23, 46, 19, 38} : Finset (ZMod 73)) := by
      ext x; rw [ZMod.cyclotomicCoset_def, Finset.mem_image]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk; interval_cases k <;> decide
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨1, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨2, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨3, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨4, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨5, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨6, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨7, Finset.mem_range.mpr (by decide), by decide⟩
        · exact ⟨8, Finset.mem_range.mpr (by decide), by decide⟩
    exact ⟨by rw [hn73, hset]; decide, by rw [hn73, ZMod.isCosetLeader_iff, hset]; decide⟩
  · have hs4 : 4 ≤ s := by omega
    have hcop := family_two_coprime_two (by omega) hn
    have hord := orderOf_two_zmod_family_two (by omega) hn
    obtain ⟨hm_low, hm_high⟩ := aks_bounds_family_two (by omega) hn
    have hs3_up : 3 * (2 ^ orderOf (2 : ZMod n) - 1) ≤ n * 2 ^ (orderOf (2 : ZMod n) / 2) := by
      rw [hord, ← two_pow_sub_one_mul_family_two hn]
      have hpow2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
      have hle : 2 ^ (s + 2) ≤ 2 ^ ((3 * s) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 3 * ((2 ^ s - 1) * n) = n * (3 * (2 ^ s - 1)) := by ring
        _ ≤ n * 2 ^ ((3 * s) / 2) := Nat.mul_le_mul_left n (by omega)
    exact ⟨by
        have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks
          (by decide : 2 ≤ 2) hcop hm_low hm_high (by decide : 1 ≤ 3) hs3_up
        simpa [hord] using h,
      by
        have h := ZMod.isCosetLeader_of_aks
          (by decide : 2 ≤ 2) hcop hm_low hm_high (by decide : 1 ≤ 3) hs3_up (by decide)
        simpa using h⟩

private lemma finrank_bchCode_family_two_three_one {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 2 ≤ s) (hn : n = 2 ^ (2 * s) + 2 ^ s + 1)
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 3 1) = n - 3 * s := by
  rw [finrank_bchCode (ZMod 2) hβ 3 1, ZMod.card,
    bchDefiningSet_two_three_one (family_two_coprime_two (by omega) hn),
    (card_cyclotomicCoset_one_family_two hs hn).1]

end ArithmeticAndCosets

section PartOneCubicAndThreeOne

private lemma has_root_of_natDegree_eq_one {K : Type*} [Field K] {q : K[X]}
    (hq : q.natDegree = 1) : ∃ t : K, q.IsRoot t := by
  have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    ext i; rcases i with _ | _ | i
    exacts [by simp, by simp,
      by simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 2)]]
  have hc1 : q.coeff 1 ≠ 0 :=
    hq ▸ Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hq)
  refine ⟨-(q.coeff 0) / q.coeff 1, ?_⟩; rw [Polynomial.IsRoot.def, hq_eq]; simp; field_simp; ring

private lemma isUnit_of_natDegree_eq_zero {K : Type*} [Field K] {q : K[X]}
    (hq0 : q ≠ 0) (hdeg : q.natDegree = 0) : IsUnit q := by
  have hqc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hqc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hq0 (by rw [hqc, hc, map_zero]))

private lemma irreducible_of_natDegree_three_of_no_root {K : Type*} [Field K] {f : K[X]}
    (hf_deg : f.natDegree = 3) (hf_no_root : ∀ t : K, ¬ f.IsRoot t) : Irreducible f := by
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hf_deg
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hf_ne (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hf_ne (by simp [hab, h])
  have hdeg_sum : a.natDegree + b.natDegree = 3 :=
    hf_deg ▸ hab ▸ (Polynomial.natDegree_mul ha0 hb0).symm
  by_cases ha : a.natDegree = 0; · exact Or.inl (isUnit_of_natDegree_eq_zero ha0 ha)
  · by_cases hb : b.natDegree = 0; · exact Or.inr (isUnit_of_natDegree_eq_zero hb0 hb)
    · exfalso; rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
      · obtain ⟨t, ht⟩ := has_root_of_natDegree_eq_one ha1
        exact hf_no_root t (Polynomial.dvd_iff_isRoot.mp
          (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ht) ⟨b, hab⟩))
      · obtain ⟨t, ht⟩ := has_root_of_natDegree_eq_one hb1
        exact hf_no_root t (Polynomial.dvd_iff_isRoot.mp
          (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ht) ⟨a, by rw [hab, mul_comm]⟩))

/-- **Existence of an irreducible cubic in characteristic `2`**:
for every `s ≥ 2`, there exists `a : GaloisField 2 s` such that
`X ^ 3 + C a * X ^ 2 + C (a + 1) * X + 1` is irreducible over `GaloisField 2 s`. -/
theorem exists_irreducible_cubic_char_two {s : ℕ} (hs : 2 ≤ s) :
    ∃ a : GaloisField 2 s,
      Irreducible (X ^ 3 + C a * X ^ 2 + C (a + 1) * X + 1 : (GaloisField 2 s)[X]) := by
  classical
  let K := GaloisField 2 s; let _ := Fintype.ofFinite K
  have hcardK : Nat.card K = 2 ^ s := GaloisField.card 2 s (by omega)
  have h2K : (2 : K) = 0 := two_eq_zero_of_algebra_zmod_two
  let dom : Finset K := Finset.univ \ ({0, 1} : Finset K)
  have hdom_card : dom.card = 2 ^ s - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcardK, Finset.card_pair zero_ne_one]
  let phi : K → K := fun t ↦ (t ^ 3 + t + 1) / (t ^ 2 + t)
  have himg_lt : (dom.image phi).card < Fintype.card K := by
    have h4 : 4 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hle : (dom.image phi).card ≤ 2 ^ s - 2 := hdom_card ▸ Finset.card_image_le
    rw [← Nat.card_eq_fintype_card, hcardK]; omega
  obtain ⟨a, ha_not_img⟩ : ∃ a : K, a ∉ dom.image phi := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (fun x _ ↦ hall x : (Finset.univ : Finset K) ⊆ dom.image phi)
    rw [Finset.card_univ] at this; omega
  let f : K[X] := X ^ 3 + C a * X ^ 2 + C (a + 1) * X + 1
  have hf_deg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  refine ⟨a, irreducible_of_natDegree_three_of_no_root hf_deg fun t ht ↦ ?_⟩
  rw [Polynomial.IsRoot.def] at ht; simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at ht
  by_cases ht0 : t = 0; · rw [ht0] at ht; norm_num at ht
  · by_cases ht1 : t = 1
    · rw [ht1] at ht; exact one_ne_zero (by linear_combination ht - (a + 1) * h2K : (1 : K) = 0)
    · have hdenom : t ^ 2 + t ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero.mp (by linear_combination h0 : t * (t + 1) = 0) with rfl | ht1'
        exacts [ht0 rfl, ht1 (by linear_combination ht1' - h2K)]
      have ha_eq : a = phi t := by
        dsimp [phi]; rw [eq_div_iff hdenom]; linear_combination ht - (t ^ 3 + t + 1) * h2K
      exact ha_not_img (ha_eq ▸ Finset.mem_image_of_mem phi (by simp [dom, ht0, ht1]))

universe u

private lemma exists_extension_hom_of_card_eq_two_pow {E : Type u} [Field E]
    [Algebra (ZMod 2) E] {L₀ : Type*} [Field L₀] [Finite L₀] [Algebra (ZMod 2) L₀]
    {d : ℕ} (hcard : Nat.card L₀ = 2 ^ d) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra E L) (_ : Algebra (ZMod 2) L)
      (_ : IsScalarTower (ZMod 2) E L), Nonempty (L₀ →+* L) := by
  let _ := Fintype.ofFinite L₀; let f : E[X] := X ^ (2 ^ d) - X; let L := f.SplittingField
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element (ZMod 2) L₀
  let p : (ZMod 2)[X] := minpoly (ZMod 2) α₀
  have hp_dvd : p ∣ (X ^ (2 ^ d) - X : (ZMod 2)[X]) := by
    apply minpoly.dvd (ZMod 2) α₀
    have hcard' : Fintype.card L₀ = 2 ^ d := by rwa [← Nat.card_eq_fintype_card]
    simpa [hcard', sub_eq_zero] using FiniteField.pow_card α₀
  have hmap_f : (X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) =
      f.map (algebraMap E L) := by
    simp [f, Polynomial.map_sub, Polynomial.map_pow, IsScalarTower.algebraMap_eq (ZMod 2) E L]
  have hf_ne : f.map (algebraMap E L) ≠ 0 := by
    intro h0; have hdeg := congrArg Polynomial.natDegree h0
    have hd1 : 1 ≤ d := by
      by_contra h0d; have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hcard; have h1lt : 1 < Nat.card L₀ := Finite.one_lt_card; omega
    have h1 : (2 : ℕ) ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    have hnat : (X ^ (2 ^ d) - X : E[X]).natDegree = 2 ^ d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega),
        Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective, hnat,
      Polynomial.natDegree_zero] at hdeg; omega
  have hp_splits := Polynomial.Splits.of_dvd (hmap_f ▸ SplittingField.splits f) (hmap_f ▸ hf_ne)
    (Polynomial.map_dvd (algebraMap (ZMod 2) L) hp_dvd)
  have hp_int : IsIntegral (ZMod 2) α₀ := Algebra.IsIntegral.isIntegral α₀
  have hp_deg : (p.map (algebraMap (ZMod 2) L)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact (minpoly.degree_pos hp_int).ne'
  obtain ⟨α, hα⟩ := hp_splits.exists_eval_eq_zero hp_deg
  let adjoinHom : (ZMod 2)⟮α₀⟯ →+* L :=
    (AdjoinRoot.lift (algebraMap (ZMod 2) L) α (by rwa [← Polynomial.eval_map])).comp
      (IntermediateField.adjoinRootEquivAdjoin (ZMod 2) hp_int).symm.toRingHom
  let topEquiv : L₀ ≃ₐ[ZMod 2] (ZMod 2)⟮α₀⟯ :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα₀.symm)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨adjoinHom.comp topEquiv.toRingHom⟩⟩

/-- **Parameters of `\mathcal{C}_{(2, n, 3, 1)}`**:
for every `s ≥ 2`, `n = 2 ^ (2 * s) + 2 ^ s + 1`, and primitive `n`-th root of unity `β : E` over
`ZMod 2`, `bchCode (ZMod 2) n β 3 1` has dimension `n - 3 * s` and minimum Hamming distance `3`. -/
theorem bch_family_two_three_one_parameters {E : Type u} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 2 ≤ s) (hn : n = 2 ^ (2 * s) + 2 ^ s + 1)
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 3 1) = n - 3 * s ∧
      (bchCode (ZMod 2) n β 3 1 : Set (Fin n → ZMod 2)).hammingMinDist = 3 := by
  have hdim := finrank_bchCode_family_two_three_one hs hn hβ
  have hne : bchCode (ZMod 2) n β 3 1 ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hdim; rcases (by omega : s = 2 ∨ 3 ≤ s) with rfl | hs3
    · omega
    · have := six_mul_lt_two_pow_two_mul hs3; have := Nat.one_le_pow s 2 (by decide); omega
  have hlb := bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  obtain ⟨a, ha_irr⟩ := exists_irreducible_cubic_char_two hs
  let K := GaloisField 2 s; let _ := Fintype.ofFinite K
  have hcardK : Nat.card K = 2 ^ s := GaloisField.card 2 s (by omega)
  let fa : K[X] := X ^ 3 + C a * X ^ 2 + C (a + 1) * X + 1
  have hfa_deg : fa.natDegree = 3 := by dsimp [fa]; compute_degree!
  have hfa_ne : fa ≠ 0 := fun h0 ↦ by simp [h0] at hfa_deg
  have : Fact (Irreducible fa) := ⟨ha_irr⟩; let L₀ := AdjoinRoot fa
  let _ : Algebra (ZMod 2) L₀ :=
    RingHom.toAlgebra ((AdjoinRoot.of fa).comp (algebraMap (ZMod 2) K))
  have h2L0 : (2 : L₀) = 0 := two_eq_zero_of_algebra_zmod_two
  let pbL0 := AdjoinRoot.powerBasis hfa_ne
  let _ : Fintype L₀ := Fintype.ofEquiv _ pbL0.basis.equivFun.toEquiv.symm
  have hcardL0 : Nat.card L₀ = 2 ^ (3 * s) := by
    rw [Nat.card_congr pbL0.basis.equivFun.toEquiv, Nat.card_fun, hcardK,
      AdjoinRoot.powerBasis_dim, hfa_deg, Nat.card_fin, ← pow_mul, mul_comm s 3]
  let q := 2 ^ s; let a₀ : L₀ := AdjoinRoot.of fa a; let ξ : L₀ := AdjoinRoot.root fa
  have hroot_eq : ξ ^ 3 + a₀ * ξ ^ 2 + (a₀ + 1) * ξ + 1 = 0 := by
    have h : AdjoinRoot.mk fa fa = 0 := AdjoinRoot.mk_self
    simpa only [fa, a₀, ξ, map_add, map_mul, map_pow, map_one, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X] using h
  have ha0_pow_q : a₀ ^ q = a₀ := by
    have ha_q : a ^ q = a := by
      have h := FiniteField.pow_card a; rwa [← Nat.card_eq_fintype_card, hcardK] at h
    change (AdjoinRoot.of fa a) ^ q = AdjoinRoot.of fa a; rw [← map_pow, ha_q]
  have hfrob_pow2 : ∀ (k : ℕ) (x y : L₀), (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) :=
    fun k ↦ by
      induction k with
      | zero => intro x y; simp
      | succ k ih => intro x y; rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq_char_two]
  have hfrob_q := hfrob_pow2 s
  have hpow_q : ∀ (m : ℕ) (x : L₀), (x ^ m) ^ q = (x ^ q) ^ m := fun m x ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hξq_root : (ξ ^ q) ^ 3 + a₀ * (ξ ^ q) ^ 2 + (a₀ + 1) * (ξ ^ q) + 1 = 0 := by
    have hpow := congrArg (· ^ q) hroot_eq
    rwa [zero_pow (Nat.ne_of_gt (Nat.two_pow_pos s)), hfrob_q, hfrob_q, hfrob_q,
      mul_pow, mul_pow, hfrob_q, ha0_pow_q, one_pow, hpow_q 3, hpow_q 2] at hpow
  have hξq2_root :
      (ξ ^ (q ^ 2)) ^ 3 + a₀ * (ξ ^ (q ^ 2)) ^ 2 + (a₀ + 1) * (ξ ^ (q ^ 2)) + 1 = 0 := by
    have hpow := congrArg (· ^ q) hξq_root
    rwa [zero_pow (Nat.ne_of_gt (Nat.two_pow_pos s)), hfrob_q, hfrob_q, hfrob_q, mul_pow,
      mul_pow, hfrob_q, ha0_pow_q, one_pow, hpow_q 3 (ξ ^ q), hpow_q 2 (ξ ^ q),
      ← pow_mul ξ q q, ← sq] at hpow
  have hξ_ne_ξqm : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ξ ≠ ξ ^ (q ^ m) := fun m hm1 hm2 heq ↦ by
    have hqm_eq : q ^ m = 2 ^ (m * s) := by dsimp [q]; rw [← pow_mul, mul_comm s m]
    have hqm_ge2 : 2 ≤ q ^ m := by
      rw [hqm_eq]; simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith : 1 ≤ m * s)
    have hqm_lt : q ^ m < 2 ^ (3 * s) := by
      rw [hqm_eq]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : m * s < 3 * s)
    have hfix : ∀ z : L₀, z ^ (q ^ m) = z := fun z ↦ by
      induction z using AdjoinRoot.induction_on with
      | ih p =>
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, hqm_eq, hfrob_pow2, ← hqm_eq, ih₁, ih₂]
          | monomial k c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
                AdjoinRoot.mk_X, mul_pow, ← map_pow]
              have hc : ∀ j : ℕ, c ^ (q ^ j) = c := by
                have h := FiniteField.pow_card c; rw [← Nat.card_eq_fintype_card, hcardK] at h
                intro j; induction j with
                | zero => simp
                | succ j ihj => rw [pow_succ, pow_mul, ihj, h]
              rw [hc m]; change AdjoinRoot.of fa c * (ξ ^ k) ^ (q ^ m) = AdjoinRoot.of fa c * ξ ^ k
              rw [← pow_mul, mul_comm k _, pow_mul, ← heq]
    let g : L₀[X] := X ^ (q ^ m) - X
    have hnat : g.natDegree = q ^ m := by
      dsimp [g]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega),
        Polynomial.natDegree_X_pow]
    have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hnat; omega
    have hsub : (Finset.univ : Finset L₀) ⊆ g.roots.toFinset := fun z _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      simp [g, hfix z]
    have hroots_le := le_trans (Multiset.toFinset_card_le _) (hnat ▸ Polynomial.card_roots' g)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardL0] at hcard_le; omega
  have hξ_ne_ξq : ξ ≠ ξ ^ q := by simpa using hξ_ne_ξqm 1 le_rfl (by omega)
  have hξ_ne_ξq2 : ξ ≠ ξ ^ (q ^ 2) := hξ_ne_ξqm 2 (by omega) le_rfl
  have hξq_ne_ξq2 : ξ ^ q ≠ ξ ^ (q ^ 2) := fun heq ↦ by
    have hpow := congrArg (· ^ q) heq
    have hq3 : (ξ ^ (q ^ 2)) ^ q = ξ := by
      have h3s : (q ^ 2) * q = 2 ^ (3 * s) := by
        dsimp [q]; rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [← pow_mul, h3s]; have h := FiniteField.pow_card ξ
      rwa [← Nat.card_eq_fintype_card, hcardL0] at h
    rw [← pow_mul, ← sq, hq3] at hpow; exact hξ_ne_ξq2 hpow.symm
  let faL0 : L₀[X] := X ^ 3 + C a₀ * X ^ 2 + C (a₀ + 1) * X + 1
  let prodRoots : L₀[X] := (X - C ξ) * (X - C (ξ ^ q)) * (X - C (ξ ^ (q ^ 2)))
  have hprod_dvd : prodRoots ∣ faL0 := by
    have hcop {x y : L₀} (hxy : x ≠ y) : IsCoprime (X - C x) (X - C y) :=
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))
    exact ((hcop hξ_ne_ξq2).mul_left (hcop hξq_ne_ξq2)).mul_dvd
      ((hcop hξ_ne_ξq).mul_dvd (Polynomial.dvd_iff_isRoot.mpr (by simpa [faL0] using hroot_eq))
        (Polynomial.dvd_iff_isRoot.mpr (by simpa [faL0] using hξq_root)))
      (Polynomial.dvd_iff_isRoot.mpr (by simpa [faL0] using hξq2_root))
  have hfaL0_eq : prodRoots = faL0 := by
    obtain ⟨c, hc⟩ := hprod_dvd
    have hdeg1 : faL0.natDegree = 3 := by dsimp [faL0]; compute_degree!
    have hdeg2 : prodRoots.natDegree = 3 := by dsimp [prodRoots]; compute_degree!
    have hmon1 : faL0.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg1]
      simp only [faL0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]; norm_num
    have hmon2 : prodRoots.Monic := ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [hc, h0] at hdeg1
    have hc_deg : c.natDegree = 0 := by
      have hdm := Polynomial.natDegree_mul hmon2.ne_zero hc_ne
      rw [← hc, hdeg1, hdeg2] at hdm; omega
    have hc_eq : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
    have hc0 : c.coeff 0 = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hc
      rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul,
        hc_eq, Polynomial.leadingCoeff_C] at hlc; exact hlc.symm
    rw [hc, hc_eq, hc0, map_one, mul_one]
  have hn_split : n = 1 + q + q ^ 2 := by dsimp [q]; rw [← pow_mul, mul_comm s 2]; omega
  have hξ_pow_n : ξ ^ n = 1 := by
    have hev0 := congrArg (Polynomial.eval 0) hfaL0_eq.symm
    simp only [faL0, prodRoots, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev0
    have hprod0 : (0 - ξ) * (0 - ξ ^ q) * (0 - ξ ^ (q ^ 2)) = ξ ^ n := by
      rw [hn_split, pow_add, pow_add, pow_one]; linear_combination -(ξ * ξ ^ q * ξ ^ (q ^ 2)) * h2L0
    linear_combination -hprod0 - hev0
  have hξ1_pow_n : (ξ + 1) ^ n = 1 := by
    have hev1 := congrArg (Polynomial.eval 1) hfaL0_eq.symm
    simp only [faL0, prodRoots, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev1
    have hfa1 : (1 : L₀) ^ 3 + a₀ * 1 ^ 2 + (a₀ + 1) * 1 + 1 = 1 := by
      linear_combination (a₀ + 1) * h2L0
    have h1q : (1 - ξ) = ξ + 1 := by linear_combination -ξ * h2L0
    have h1qq : (1 - ξ ^ q) = (ξ + 1) ^ q := by
      rw [hfrob_q, one_pow]; linear_combination -(ξ ^ q) * h2L0
    have h1qq2 : (1 - ξ ^ (q ^ 2)) = (ξ + 1) ^ (q ^ 2) := by
      rw [sq, pow_mul, pow_mul, hfrob_q, hfrob_q, one_pow, one_pow]
      linear_combination -(ξ ^ (q ^ 2)) * h2L0
    rw [hfa1, h1q, h1qq, h1qq2] at hev1; (conv_rhs at hev1 => lhs; lhs; rw [← pow_one (ξ + 1)])
    rw [← pow_add, ← pow_add, ← hn_split] at hev1; exact hev1.symm
  have hξ_ne_zero : ξ ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (NeZero.ne n)] at hξ_pow_n; exact hξ_pow_n)
  have hξ_ne_one : ξ ≠ 1 := fun h1 ↦ by rw [h1] at hξ_ne_ξq; simp at hξ_ne_ξq
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ :=
    exists_extension_hom_of_card_eq_two_pow (E := E) (L₀ := L₀) (d := 3 * s) hcardL0
  have h1 : f (ξ + 1) = f ξ + 1 := by simp [map_add, map_one]
  have hub_L :
      (bchCode (ZMod 2) n (algebraMap E L β) 3 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 3 :=
    hammingMinDist_bchCode_three_one_le_three_of_roots
      (x := (1 : L)) (y := f ξ) (z := f (ξ + 1))
      (hβ.map_of_injective (algebraMap E L).injective)
      (fun h ↦ hξ_ne_one.symm (f.injective (by rw [map_one]; exact h)))
      (fun h ↦ hξ_ne_zero (f.injective (by rw [h1] at h; rw [map_zero]; linear_combination -h)))
      (fun h ↦ one_ne_zero (by rw [h1] at h; linear_combination -h))
      (one_pow n) (by rw [← map_pow, hξ_pow_n, map_one])
      (by rw [← map_pow, hξ1_pow_n, map_one])
      (by rw [h1, show (1 : L) + f ξ + (f ξ + 1) = (f ξ + 1) * 2 by ring,
        two_eq_zero_of_algebra_zmod_two, mul_zero])
  rw [bchCode_map_algebraMap_eq] at hub_L; exact ⟨hdim, le_antisymm hub_L hlb⟩

/-- **Example 3 (`s = 2`, `n = 21`)**: `\mathcal{C}_{(2, 21, 3, 1)}` is `[21, 15, 3]`. -/
theorem example_family_two_three_one_s_eq_two {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 21) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 β 3 1) = 15 ∧
      (bchCode (ZMod 2) 21 β 3 1 : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 := by
  simpa using bch_family_two_three_one_parameters (s := 2) (n := 21) (by decide) (by decide) hβ

/-- **Example 4 (`s = 3`, `n = 73`)**: `\mathcal{C}_{(2, 73, 3, 1)}` is `[73, 64, 3]`. -/
theorem example_family_two_three_one_s_eq_three {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 73) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 73 β 3 1) = 64 ∧
      (bchCode (ZMod 2) 73 β 3 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 3 := by
  simpa using bch_family_two_three_one_parameters (s := 3) (n := 73) (by decide) (by decide) hβ

end PartOneCubicAndThreeOne

end Papers.arxiv_2609_00532
