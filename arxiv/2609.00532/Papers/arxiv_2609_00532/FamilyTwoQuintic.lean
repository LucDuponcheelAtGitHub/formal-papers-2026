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

/-!
# Section III.B (Part 2): Binary BCH Codes `C_{(2, 2^{2s} + 2^s + 1, 5, 1)}`

Formalizes the second half of Section III.B of Xiaoqiang Wang, Jiawei He, Boru Yi, and Dabin
Zheng, *Solutions to Three Conjectures and an Open Problem on Binary BCH Codes*
(`arXiv:2609.00532v2`), determining the parameters of `\mathcal{C}_{(2, n, 5, 1)}` for
`n = 2^{2s} + 2^s + 1`:

1. **Five-root construction**: `exists_five_roots_family_two` constructs five
   `n`-th roots of unity in `\mathbb{F}_{2^{3s}}` summing to `0` together with their cubes when
   `s ≡ 2, 4 (mod 6)` or `5 ∣ s ∧ ¬ 15 ∣ s`.
2. **Parameters of `\mathcal{C}_{(2, n, 5, 1)}` (Section III.B Theorem, Example 5, Remark 3)**:
   `bch_family_two_five_one_parameters` establishes `[n, n - 6s, 5]` (`s ≥ 3`), instantiated at
   `s = 4` (`[273, 249, 5]`), and `remark_family_two_five_one_counterexamples` verifies
   `d(\mathcal{C}_{(2, 73, 5, 1)}) = 6` (`s = 3`) and `d(\mathcal{C}_{(2, 7, 5, 1)}) = 7`
   (`s = 1`).

## Main declarations

* `Papers.arxiv_2609_00532.exists_five_roots_family_two`
* `Papers.arxiv_2609_00532.bch_family_two_five_one_parameters`
* `Papers.arxiv_2609_00532.example_family_two_five_one_s_eq_four`
* `Papers.arxiv_2609_00532.remark_family_two_five_one_counterexamples`

## Source correspondence

* `arXiv:2609.00532v2`, Section III.B: `\label{lem:V1I}`, Section III.B Theorem for
  `\mathcal{C}_{(2, n, 5, 1)}`, Example 5, and Remark 3.

## Formalization Notes

None.
-/

@[expose] public section

open Coding Finset Polynomial TauCeti

namespace Papers.arxiv_2609_00532

/-- Local primality instance for `2`. -/
local instance instFactPrimeTwoFamilyTwoQuintic : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section PartTwoFiveOne

private lemma two_pow_sub_one_mul_family_two {s n : ℕ} (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    (2 ^ s - 1) * n = 2 ^ (3 * s) - 1 := by
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have h2s : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have h3s : 2 ^ (3 * s) = 2 ^ s * (2 ^ s * 2 ^ s) := by
    rw [show 3 * s = s + (s + s) by omega, pow_add, pow_add]
  rw [hn, h2s, h3s, Nat.sub_mul, one_mul]
  have : 2 ^ s * (2 ^ s * 2 ^ s + 2 ^ s + 1) =
      2 ^ s * (2 ^ s * 2 ^ s) + 2 ^ s * 2 ^ s + 2 ^ s := by ring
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

private lemma finrank_bchCode_family_two_five_one {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 3 ≤ s) (hn : n = 2 ^ (2 * s) + 2 ^ s + 1)
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 6 * s := by
  have hcop := family_two_coprime_two (by omega) hn
  have h4 : 4 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s)
  have h16 : 16 ≤ 2 ^ (2 * s) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2 * s by omega)
  have hn_ge : 21 ≤ n := by omega
  obtain ⟨hcard1, hlead1⟩ := card_cyclotomicCoset_one_family_two (by omega) hn
  obtain ⟨hcard3, hlead3⟩ := card_cyclotomicCoset_three_family_two hs hn
  have hdisj : Disjoint (ZMod.cyclotomicCoset n 2 1) (ZMod.cyclotomicCoset n 2 3) := by
    rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop (1 : ZMod n) 3 with heq | hd
    · exfalso; have h13 : ZMod.cosetLeader n 2 1 = ZMod.cosetLeader n 2 3 :=
        ZMod.val_injective n (by simp only [ZMod.val_cosetLeader, heq])
      rw [← hlead1.eq_cosetLeader, ← hlead3.eq_cosetLeader] at h13
      have hv : (1 : ZMod n).val = ((3 : ℕ) : ZMod n).val := congrArg ZMod.val h13
      rw [ZMod.val_one'' (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · exact hd
  rw [finrank_bchCode (ZMod 2) hβ 5 1, ZMod.card, bchDefiningSet_two_five_one hcop,
    Finset.card_union_of_disjoint hdisj, hcard1, hcard3]; omega

private lemma isUnit_of_natDegree_eq_zero {K : Type*} [Field K] {q : K[X]}
    (hq0 : q ≠ 0) (hdeg : q.natDegree = 0) : IsUnit q := by
  have hqc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hqc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hq0 (by rw [hqc, hc, map_zero]))

private lemma twenty_one_dvd_family_two {s n : ℕ} (hmod : s % 6 = 2 ∨ s % 6 = 4)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) : 21 ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, hn]; push_cast
  have h2_6 : (2 : ZMod 21) ^ 6 = 1 := by decide
  have hpow_s : (2 : ZMod 21) ^ s = (2 : ZMod 21) ^ (s % 6) := by
    conv_lhs => rw [(Nat.div_add_mod s 6).symm, pow_add, pow_mul, h2_6, one_pow, one_mul]
  have hpow_2s : (2 : ZMod 21) ^ (2 * s) = ((2 : ZMod 21) ^ (s % 6)) ^ 2 := by
    rw [two_mul, pow_add, hpow_s, sq]
  rcases hmod with h2 | h4
  exacts [by rw [hpow_2s, hpow_s, h2]; decide, by rw [hpow_2s, hpow_s, h4]; decide]

private lemma thousand_fifty_seven_dvd_family_two {s n : ℕ} (h5 : 5 ∣ s) (hn15 : ¬ 15 ∣ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) : 1057 ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, hn]; push_cast; obtain ⟨k, rfl⟩ := h5
  have hk_not3 : ¬ 3 ∣ k := fun ⟨m, hm⟩ ↦ hn15 ⟨m, by omega⟩
  have h2_15 : (2 : ZMod 1057) ^ 15 = 1 := by decide
  have hpow_s : (2 : ZMod 1057) ^ (5 * k) = (2 : ZMod 1057) ^ (5 * (k % 3)) := by
    rw [show 5 * k = 15 * (k / 3) + 5 * (k % 3) by omega, pow_add, pow_mul, h2_15, one_pow, one_mul]
  have hpow_2s : (2 : ZMod 1057) ^ (2 * (5 * k)) = ((2 : ZMod 1057) ^ (5 * (k % 3))) ^ 2 := by
    rw [two_mul, pow_add, hpow_s, sq]
  rcases (by omega : k % 3 = 1 ∨ k % 3 = 2) with h1 | h2
  exacts [by rw [hpow_2s, hpow_s, h1]; decide, by rw [hpow_2s, hpow_s, h2]; decide]

private lemma two_poly_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma neg_poly_zmod2 (p : (ZMod 2)[X]) : -p = p := by linear_combination -p * two_poly_zmod2

private lemma xp1_pow_two_pow_zmod2 (k : ℕ) :
    ((X + 1 : (ZMod 2)[X])) ^ (2 ^ k) = X ^ (2 ^ k) + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih]; linear_combination (X ^ (2 ^ k)) * two_poly_zmod2

private lemma exists_root_of_dvd_X_pow_sub_one_galoisField_two {d m : ℕ} (hd : 1 ≤ d)
    (hm : m ∣ 2 ^ d - 1) {p : (ZMod 2)[X]} (hp_deg : 0 < p.natDegree)
    (hp_dvd : p ∣ X ^ m - 1) : ∃ θ : GaloisField 2 d, aeval θ p = 0 := by
  obtain ⟨ω, hω⟩ := exists_orderOf_eq_of_dvd_two_pow_sub_one hd hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, zero_dvd_iff] at hm; have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
  have hω_prim : IsPrimitiveRoot ω m := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨hω ▸ pow_orderOf_eq_one ω, fun l hl ↦ hω ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hmonX : (X ^ m - 1 : (GaloisField 2 d)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : GaloisField 2 d) hm_pos.ne'
  have hprod_eq : (∏ i ∈ Finset.range m, (X - C (ω ^ i))) =
      (X ^ m - 1 : (GaloisField 2 d)[X]) := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _) hmonX ?_ ?_).symm
    · refine Finset.prod_dvd_of_coprime (fun a ha b hb hab ↦ ?_) fun i _ ↦ ?_
      · exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
          (fun h ↦ hab (hω_prim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h))))
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
          eval_one, ← pow_mul, mul_comm i m, pow_mul, hω_prim.pow_eq_one, one_pow, sub_self]
    · rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _), ← C_1,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hm_pos]), natDegree_X_pow]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, le_refl]
  have hXm_map : (X ^ m - 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 d)) =
      (X ^ m - 1 : (GaloisField 2 d)[X]) := by simp
  have hp_splits := Polynomial.Splits.of_dvd
    (by
      rw [hXm_map, ← hprod_eq]
      exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _)
    (hXm_map.symm ▸ hmonX.ne_zero)
    (Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 d)) hp_dvd)
  have hp_map_deg : (p.map (algebraMap (ZMod 2) (GaloisField 2 d))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) (GaloisField 2 d)).injective]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg).ne'
  obtain ⟨θ, hθ⟩ := hp_splits.exists_eval_eq_zero hp_map_deg
  exact ⟨θ, by rwa [aeval_def, ← Polynomial.eval_map]⟩

private noncomputable def polyH21 : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 2 + X + 1

private lemma polyH21_dvd_X_pow_21_sub_one : polyH21 ∣ (X ^ 21 - 1 : (ZMod 2)[X]) :=
  ⟨X ^ 15 + X ^ 13 + X ^ 10 + X ^ 7 + X ^ 6 + X ^ 3 + X + 1, by
    have h2 := two_poly_zmod2; dsimp [polyH21]; ring_nf
    simp only [two_poly_zmod2, show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2,
      neg_poly_zmod2]; ring⟩

private lemma polyH21_coprime_X_pow_3_sub_one : IsCoprime polyH21 (X ^ 3 - 1 : (ZMod 2)[X]) :=
  ⟨X, X ^ 4 + X ^ 2 + X + 1,
    by dsimp [polyH21]; ring_nf; simp only [two_poly_zmod2, neg_poly_zmod2]; ring⟩

private lemma polyH21_coprime_X_pow_7_sub_one : IsCoprime polyH21 (X ^ 7 - 1 : (ZMod 2)[X]) :=
  ⟨X ^ 6 + X ^ 3 + 1, X ^ 5 + X ^ 3 + X ^ 2 + X,
    by dsimp [polyH21]; ring_nf; simp only [two_poly_zmod2]; ring⟩

private noncomputable def polyM1057 : (ZMod 2)[X] :=
  X ^ 15 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

private lemma polyM1057_dvd_X_pow_33_sub_X_add_one :
    polyM1057 ∣ (X ^ 33 - (X + 1) : (ZMod 2)[X]) :=
  ⟨X ^ 18 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 2 + 1, by
    have h2 := two_poly_zmod2; dsimp [polyM1057]; ring_nf
    simp only [two_poly_zmod2, show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2,
      show (6 : (ZMod 2)[X]) = 0 by linear_combination 3 * h2,
      show (-1 : (ZMod 2)[X]) = 1 by linear_combination -h2]
    rw [sub_eq_add_neg, neg_poly_zmod2 X]; ring⟩

private lemma polyM1057_coprime_X_pow_7_sub_one :
    IsCoprime polyM1057 (X ^ 7 - 1 : (ZMod 2)[X]) :=
  ⟨X ^ 6 + X ^ 5 + X ^ 3 + X + 1,
    X ^ 14 + X ^ 13 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3, by
    have h2 := two_poly_zmod2; dsimp [polyM1057]; ring_nf
    simp only [two_poly_zmod2, show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2]; ring⟩

private lemma polyM1057_coprime_rem151 :
    IsCoprime polyM1057 (X ^ 14 + X ^ 10 + X ^ 6 + X ^ 3 + X + 1 : (ZMod 2)[X]) :=
  ⟨X ^ 12 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + 1, X ^ 13 + X ^ 10 + X ^ 5 + X ^ 3 + X, by
    have h2 := two_poly_zmod2; dsimp [polyM1057]; ring_nf
    simp only [two_poly_zmod2, show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2,
      show (6 : (ZMod 2)[X]) = 0 by linear_combination 3 * h2]; ring⟩

private lemma polyM1057_dvd_X_pow_23_add_sub :
    polyM1057 ∣ ((X ^ 23 + X ^ 19) - (X ^ 14 + X ^ 10 + X ^ 6 + X ^ 3 + X) : (ZMod 2)[X]) :=
  ⟨X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + X, by
    have h2 := two_poly_zmod2; dsimp [polyM1057]; ring_nf
    simp only [two_poly_zmod2, show (3 : (ZMod 2)[X]) = 1 by linear_combination h2,
      show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2]
    repeat rw [sub_eq_add_neg]
    simp only [neg_poly_zmod2]; ring⟩

private lemma polyM1057_dvd_X_pow_1057_sub_one : polyM1057 ∣ (X ^ 1057 - 1 : (ZMod 2)[X]) := by
  have h33 := polyM1057_dvd_X_pow_33_sub_X_add_one
  have h1056 : polyM1057 ∣ ((X ^ 33) ^ 32 - (X + 1) ^ 32 : (ZMod 2)[X]) :=
    dvd_trans h33 (sub_dvd_pow_sub_pow (X ^ 33) (X + 1) 32)
  rw [show ((X + 1 : (ZMod 2)[X])) ^ 32 = X ^ 32 + 1 by simpa using xp1_pow_two_pow_zmod2 5,
    show ((X ^ 33 : (ZMod 2)[X])) ^ 32 = X ^ 1056 by ring] at h1056
  have hcomb := dvd_add (dvd_mul_of_dvd_right h1056 X) h33
  rwa [show (X * (X ^ 1056 - (X ^ 32 + 1)) + (X ^ 33 - (X + 1)) : (ZMod 2)[X]) =
    X ^ 1057 - 1 by linear_combination -X * two_poly_zmod2] at hcomb

private lemma polyM1057_dvd_sum1_red :
    polyM1057 ∣ (1 + (X + 1) ^ 2 * X ^ 6 + (X + 1) ^ 3 * X ^ 6 +
      (X + 1) ^ 3 * X ^ 20 + (X + 1) ^ 7 * X ^ 3 : (ZMod 2)[X]) := by
  refine ⟨X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 3 + X + 1, ?_⟩
  have h2 := two_poly_zmod2
  have hp2 : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by simpa using xp1_pow_two_pow_zmod2 1
  have hp4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 + 1 := by simpa using xp1_pow_two_pow_zmod2 2
  rw [show (X + 1 : (ZMod 2)[X]) ^ 3 = (X + 1) ^ 2 * (X + 1) by ring,
    show (X + 1 : (ZMod 2)[X]) ^ 7 = (X + 1) ^ 4 * (X + 1) ^ 2 * (X + 1) by ring, hp4, hp2]
  dsimp [polyM1057]; ring_nf; simp only [two_poly_zmod2,
    show (3 : (ZMod 2)[X]) = 1 by linear_combination h2,
    show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2,
    show (5 : (ZMod 2)[X]) = 1 by linear_combination 2 * h2,
    show (6 : (ZMod 2)[X]) = 0 by linear_combination 3 * h2]; ring

private lemma polyM1057_dvd_sum3_red :
    polyM1057 ∣ (1 + (X + 1) ^ 6 * X ^ 18 + (X + 1) ^ 9 * X ^ 18 +
      (X + 1) ^ 10 * X ^ 27 + (X + 1) ^ 21 * X ^ 9 : (ZMod 2)[X]) := by
  refine ⟨X ^ 22 + X ^ 20 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 +
    X ^ 11 + X ^ 10 + X ^ 8 + X ^ 6 + X ^ 5 + X + 1, ?_⟩
  have h2 := two_poly_zmod2
  have hp2 : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by simpa using xp1_pow_two_pow_zmod2 1
  have hp4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 + 1 := by simpa using xp1_pow_two_pow_zmod2 2
  have hp8 : (X + 1 : (ZMod 2)[X]) ^ 8 = X ^ 8 + 1 := by simpa using xp1_pow_two_pow_zmod2 3
  have hp16 : (X + 1 : (ZMod 2)[X]) ^ 16 = X ^ 16 + 1 := by simpa using xp1_pow_two_pow_zmod2 4
  rw [show (X + 1 : (ZMod 2)[X]) ^ 6 = (X + 1) ^ 4 * (X + 1) ^ 2 by ring,
    show (X + 1 : (ZMod 2)[X]) ^ 9 = (X + 1) ^ 8 * (X + 1) by ring,
    show (X + 1 : (ZMod 2)[X]) ^ 10 = (X + 1) ^ 8 * (X + 1) ^ 2 by ring,
    show (X + 1 : (ZMod 2)[X]) ^ 21 = (X + 1) ^ 16 * (X + 1) ^ 4 * (X + 1) by ring,
    hp16, hp8, hp4, hp2]
  dsimp [polyM1057]; ring_nf; simp only [two_poly_zmod2,
    show (3 : (ZMod 2)[X]) = 1 by linear_combination h2,
    show (4 : (ZMod 2)[X]) = 0 by linear_combination 2 * h2,
    show (5 : (ZMod 2)[X]) = 1 by linear_combination 2 * h2,
    show (6 : (ZMod 2)[X]) = 0 by linear_combination 3 * h2,
    show (7 : (ZMod 2)[X]) = 1 by linear_combination 3 * h2,
    show (8 : (ZMod 2)[X]) = 0 by linear_combination 4 * h2]; ring

private lemma exists_five_roots_of_order_1057 {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} (h1057n : 1057 ∣ n) {θ : E} (hθ : orderOf θ = 1057) (hmin : aeval θ polyM1057 = 0) :
    ∃ x y z u v : E,
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧ y ≠ z ∧ y ≠ u ∧ y ≠ v ∧ z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧ x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  have hθ1057 : θ ^ 1057 = 1 := hθ ▸ pow_orderOf_eq_one θ
  have hprim : IsPrimitiveRoot θ 1057 := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨hθ1057, fun l hl ↦ hθ ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have hne_lt : ∀ {a b : ℕ}, a < b → b < 1057 → θ ^ a ≠ θ ^ b := fun hab hb h ↦ by
    have := hprim.pow_inj (by omega) hb h; omega
  have hpow_n : ∀ k : ℕ, (θ ^ k) ^ n = 1 := fun k ↦ by
    obtain ⟨q, rfl⟩ := h1057n
    rw [show (θ ^ k) ^ (1057 * q) = (θ ^ 1057) ^ (k * q) by ring, hθ1057, one_pow]
  have h33 : θ ^ 33 = θ + 1 := by
    obtain ⟨q, hq⟩ := polyM1057_dvd_X_pow_33_sub_X_add_one; have hev := congrArg (aeval θ) hq
    simp only [map_sub, map_pow, map_add, aeval_X, map_one, map_mul, hmin, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hpow_33 : ∀ q r : ℕ, θ ^ (33 * q + r) = (θ + 1) ^ q * θ ^ r := fun q r ↦ by
    rw [pow_add, pow_mul, h33]
  have hsum1 : 1 + θ ^ 72 + θ ^ 105 + θ ^ 119 + θ ^ 234 = 0 := by
    rw [show (72 : ℕ) = 33 * 2 + 6 by decide, show (105 : ℕ) = 33 * 3 + 6 by decide,
      show (119 : ℕ) = 33 * 3 + 20 by decide, show (234 : ℕ) = 33 * 7 + 3 by decide,
      hpow_33, hpow_33, hpow_33, hpow_33]
    obtain ⟨q, hq⟩ := polyM1057_dvd_sum1_red
    simpa [hmin, map_add, map_mul, map_pow, aeval_X, map_one] using congrArg (aeval θ) hq
  have hsum3 : 1 ^ 3 + (θ ^ 72) ^ 3 + (θ ^ 105) ^ 3 + (θ ^ 119) ^ 3 + (θ ^ 234) ^ 3 = 0 := by
    rw [one_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      show 72 * 3 = 33 * 6 + 18 by decide, show 105 * 3 = 33 * 9 + 18 by decide,
      show 119 * 3 = 33 * 10 + 27 by decide, show 234 * 3 = 33 * 21 + 9 by decide,
      hpow_33, hpow_33, hpow_33, hpow_33]
    obtain ⟨q, hq⟩ := polyM1057_dvd_sum3_red
    simpa [hmin, map_add, map_mul, map_pow, aeval_X, map_one] using congrArg (aeval θ) hq
  refine ⟨1, θ ^ 72, θ ^ 105, θ ^ 119, θ ^ 234,
    by simpa using hne_lt (a := 0) (b := 72) (by decide) (by decide),
    by simpa using hne_lt (a := 0) (b := 105) (by decide) (by decide),
    by simpa using hne_lt (a := 0) (b := 119) (by decide) (by decide),
    by simpa using hne_lt (a := 0) (b := 234) (by decide) (by decide),
    hne_lt (by decide) (by decide), hne_lt (by decide) (by decide), hne_lt (by decide) (by decide),
    hne_lt (by decide) (by decide), hne_lt (by decide) (by decide), hne_lt (by decide) (by decide),
    one_pow n, hpow_n 72, hpow_n 105, hpow_n 119, hpow_n 234, hsum1, hsum3⟩

private lemma orderOf_root_polyH21 {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {θ : E} (hθ_root : aeval θ polyH21 = 0) : orderOf θ = 21 := by
  have hθ_21 : θ ^ 21 = 1 := by
    obtain ⟨q, hq⟩ := polyH21_dvd_X_pow_21_sub_one; have hev := congrArg (aeval θ) hq
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hθ_root, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hθ_ne3 : θ ^ 3 ≠ 1 := fun h3 ↦ by
    obtain ⟨u, v, huv⟩ := polyH21_coprime_X_pow_3_sub_one; have hev := congrArg (aeval θ) huv
    simp only [map_add, map_mul, hθ_root, zero_add, map_sub, map_pow, aeval_X, map_one, h3,
      sub_self, mul_zero] at hev; exact zero_ne_one hev
  have hθ_ne7 : θ ^ 7 ≠ 1 := fun h7 ↦ by
    obtain ⟨u, v, huv⟩ := polyH21_coprime_X_pow_7_sub_one; have hev := congrArg (aeval θ) huv
    simp only [map_add, map_mul, hθ_root, zero_add, map_sub, map_pow, aeval_X, map_one, h7,
      sub_self, mul_zero] at hev; exact zero_ne_one hev
  refine orderOf_eq_of_pow_and_pow_div_prime hθ_21 fun p hp hpdvd hpow ↦ ?_
  rw [show (21 : ℕ) = 3 * 7 by decide] at hpdvd hpow
  rcases hp.dvd_mul.mp hpdvd with h3 | h7
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3,
      show 3 * 7 / 3 = 7 by decide] at hpow
    exact hθ_ne7 hpow
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7,
      show 3 * 7 / 7 = 3 by decide] at hpow
    exact hθ_ne3 hpow

/-- **Five-root construction for `n = 2^{2s} + 2^s + 1`**:
if `s ≥ 1` satisfies `s % 6 = 2 ∨ s % 6 = 4 ∨ (5 ∣ s ∧ ¬ 15 ∣ s)` and
`n = 2 ^ (2 * s) + 2 ^ s + 1`, then there exist pairwise distinct
`x, y, z, u, v : GaloisField 2 (3 * s)` with `x + y + z + u + v = 0`,
`x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0`, and `x ^ n = y ^ n = z ^ n = u ^ n = v ^ n = 1`. -/
theorem exists_five_roots_family_two {s n : ℕ} (hs : 1 ≤ s)
    (hcond : s % 6 = 2 ∨ s % 6 = 4 ∨ (5 ∣ s ∧ ¬ 15 ∣ s))
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    ∃ x y z u v : GaloisField 2 (3 * s),
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧ y ≠ z ∧ y ≠ u ∧ y ≠ v ∧ z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧ x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  have hn_dvd_3s := family_two_dvd_two_pow_three_mul_sub_one hn
  have hcond' : (s % 6 = 2 ∨ s % 6 = 4) ∨ (5 ∣ s ∧ ¬ 15 ∣ s) := by
    rcases hcond with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  rcases hcond' with h24 | ⟨h5s, hn15s⟩
  · have h21n := twenty_one_dvd_family_two h24 hn
    have hdeg_h : polyH21.natDegree = 6 := by dsimp [polyH21]; compute_degree!
    obtain ⟨θ, hθ_root⟩ := exists_root_of_dvd_X_pow_sub_one_galoisField_two (d := 3 * s)
      (by omega) (dvd_trans h21n hn_dvd_3s) (by omega) polyH21_dvd_X_pow_21_sub_one
    exact exists_five_roots_of_order_21 h21n (orderOf_root_polyH21 hθ_root)
      (by simpa [polyH21] using hθ_root)
  · have h1057n := thousand_fifty_seven_dvd_family_two h5s hn15s hn
    have hdeg_m : polyM1057.natDegree = 15 := by dsimp [polyM1057]; compute_degree!
    obtain ⟨θ, hθ_root⟩ := exists_root_of_dvd_X_pow_sub_one_galoisField_two (d := 3 * s)
      (by omega) (dvd_trans h1057n hn_dvd_3s) (by omega) polyM1057_dvd_X_pow_1057_sub_one
    have hθ_1057 : θ ^ 1057 = 1 := by
      obtain ⟨q, hq⟩ := polyM1057_dvd_X_pow_1057_sub_one; have hev := congrArg (aeval θ) hq
      simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hθ_root, zero_mul] at hev
      exact sub_eq_zero.mp hev
    have hθ_ne7 : θ ^ 7 ≠ 1 := fun h7 ↦ by
      obtain ⟨u, v, huv⟩ := polyM1057_coprime_X_pow_7_sub_one; have hev := congrArg (aeval θ) huv
      simp only [map_add, map_mul, hθ_root, zero_add, map_sub, map_pow, aeval_X, map_one, h7,
        sub_self, mul_zero] at hev; exact zero_ne_one hev
    have hθ_ne151 : θ ^ 151 ≠ 1 := fun h151 ↦ by
      have h33 : θ ^ 33 = θ + 1 := by
        obtain ⟨q, hq⟩ := polyM1057_dvd_X_pow_33_sub_X_add_one; have hev := congrArg (aeval θ) hq
        simp only [map_sub, map_pow, map_add, aeval_X, map_one, map_mul, hθ_root, zero_mul] at hev
        exact sub_eq_zero.mp hev
      have h23 : θ ^ 23 + θ ^ 19 = θ ^ 14 + θ ^ 10 + θ ^ 6 + θ ^ 3 + θ := by
        obtain ⟨q, hq⟩ := polyM1057_dvd_X_pow_23_add_sub; have hev := congrArg (aeval θ) hq
        simp only [map_sub, map_add, map_pow, aeval_X, map_mul, hθ_root, zero_mul] at hev
        exact sub_eq_zero.mp hev
      have h151_red : θ ^ 151 = θ ^ 14 + θ ^ 10 + θ ^ 6 + θ ^ 3 + θ := by
        rw [show θ ^ 151 = ((θ ^ 33) ^ 2) ^ 2 * θ ^ 19 by ring, h33, add_sq_char_two,
          add_sq_char_two,
          show ((θ ^ 2) ^ 2 + (1 ^ 2) ^ 2) * θ ^ 19 = θ ^ 23 + θ ^ 19 by ring, h23]
      obtain ⟨u, v, huv⟩ := polyM1057_coprime_rem151; have hev := congrArg (aeval θ) huv
      simp only [map_add, map_mul, hθ_root, map_pow, aeval_X, map_one] at hev
      have h2K := (two_eq_zero_of_algebra_zmod_two : (2 : GaloisField 2 (3 * s)) = 0)
      have hrem0 : θ ^ 14 + θ ^ 10 + θ ^ 6 + θ ^ 3 + θ + 1 = 0 := by
        rw [← h151_red, h151]; linear_combination h2K
      rw [hrem0, mul_zero, mul_zero, zero_add] at hev; exact zero_ne_one hev
    have hθ_ord : orderOf θ = 1057 := by
      refine orderOf_eq_of_pow_and_pow_div_prime hθ_1057 fun p hp hpdvd hpow ↦ ?_
      rw [show (1057 : ℕ) = 7 * 151 by decide] at hpdvd hpow
      rcases hp.dvd_mul.mp hpdvd with h7 | h151
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7,
          show 7 * 151 / 7 = 151 by decide] at hpow
        exact hθ_ne151 hpow
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h151,
          show 7 * 151 / 151 = 7 by decide] at hpow
        exact hθ_ne7 hpow
    exact exists_five_roots_of_order_1057 h1057n hθ_ord hθ_root

/-- **Parameters of `\mathcal{C}_{(2, n, 5, 1)}` for `n = 2^{2s} + 2^s + 1` (Section III.B)**:
for `s ≥ 3` satisfying `s % 6 = 2 ∨ s % 6 = 4 ∨ (5 ∣ s ∧ ¬ 15 ∣ s)`,
`n = 2 ^ (2 * s) + 2 ^ s + 1`, and any primitive `n`-th root of unity `β : E` over `ZMod 2`,
`bchCode (ZMod 2) n β 5 1` has dimension `n - 6 * s` and minimum Hamming distance `5`. -/
theorem bch_family_two_five_one_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 3 ≤ s)
    (hcond : s % 6 = 2 ∨ s % 6 = 4 ∨ (5 ∣ s ∧ ¬ 15 ∣ s))
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1)
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 6 * s ∧
      (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  have hdim := finrank_bchCode_family_two_five_one hs hn hβ
  have hne : bchCode (ZMod 2) n β 5 1 ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hdim
    have := six_mul_lt_two_pow_two_mul hs; have := Nat.one_le_pow s 2 (by decide); omega
  have hlb := bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ :=
    exists_extension_hom_galoisField_two (E := E) (d := 3 * s) (by omega)
  obtain ⟨x₀, y₀, z₀, u₀, v₀, hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv,
    hx, hy, hz, hu, hv, hsum1, hsum3⟩ := exists_five_roots_family_two (by omega) hcond hn
  have hmap_ne : ∀ {a b : GaloisField 2 (3 * s)}, a ≠ b → f a ≠ f b :=
    fun hab h ↦ hab (f.injective h)
  have hmap_pow : ∀ a : GaloisField 2 (3 * s), a ^ n = 1 → (f a) ^ n = 1 :=
    fun a ha ↦ by rw [← map_pow, ha, map_one]
  have hub_L :
      (bchCode (ZMod 2) n (algebraMap E L β) 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 :=
    hammingMinDist_bchCode_five_one_le_five_of_roots
      (hβ.map_of_injective (algebraMap E L).injective)
      (hmap_ne hxy) (hmap_ne hxz) (hmap_ne hxu) (hmap_ne hxv) (hmap_ne hyz) (hmap_ne hyu)
      (hmap_ne hyv) (hmap_ne hzu) (hmap_ne hzv) (hmap_ne huv)
      (hmap_pow x₀ hx) (hmap_pow y₀ hy) (hmap_pow z₀ hz) (hmap_pow u₀ hu) (hmap_pow v₀ hv)
      (by rw [← map_add, ← map_add, ← map_add, ← map_add, hsum1, map_zero])
      (by simp only [← map_pow, ← map_add, hsum3, map_zero])
  rw [bchCode_map_algebraMap_eq] at hub_L; exact ⟨hdim, le_antisymm hub_L hlb⟩

/-- **Example 5 (`s = 4`, `n = 273`)**: `\mathcal{C}_{(2, 273, 5, 1)}` is `[273, 249, 5]`. -/
theorem example_family_two_five_one_s_eq_four {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 273) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 273 β 5 1) = 249 ∧
      (bchCode (ZMod 2) 273 β 5 1 : Set (Fin 273 → ZMod 2)).hammingMinDist = 5 := by
  simpa using bch_family_two_five_one_parameters (s := 4) (n := 273)
    (by decide) (Or.inr (Or.inl (by decide))) (by decide) hβ

end PartTwoFiveOne

section RemarkCounterexamples

private noncomputable def polyP511 : (ZMod 2)[X] := X ^ 9 + X ^ 4 + 1

private lemma polyP511_coprime_X2 : IsCoprime polyP511 (X ^ 2 - X : (ZMod 2)[X]) :=
  ⟨1, X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3, by dsimp [polyP511]; ring_nf; simp [two_poly_zmod2]⟩

private lemma polyP511_coprime_X4 : IsCoprime polyP511 (X ^ 4 - X : (ZMod 2)[X]) :=
  ⟨X ^ 3 + X ^ 2 + 1, X ^ 8 + X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X,
    by dsimp [polyP511]; ring_nf; simp [two_poly_zmod2]⟩

private lemma polyP511_coprime_X8 : IsCoprime polyP511 (X ^ 8 - X : (ZMod 2)[X]) :=
  ⟨X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1, X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2,
    by dsimp [polyP511]; ring_nf; simp [two_poly_zmod2]⟩

private lemma polyP511_coprime_X16 : IsCoprime polyP511 (X ^ 16 - X : (ZMod 2)[X]) :=
  ⟨X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1,
    X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1,
    by dsimp [polyP511]; ring_nf; simp [two_poly_zmod2]⟩

private lemma irreducible_polyP511 : Irreducible polyP511 := by
  have hdeg : polyP511.natDegree = 9 := by dsimp [polyP511]; compute_degree!
  have hne : polyP511 ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hnot_u : ∀ q : (ZMod 2)[X], 1 ≤ q.natDegree → ¬ IsUnit q := fun q hq hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hno_small : ∀ q : (ZMod 2)[X], 1 ≤ q.natDegree → q.natDegree ≤ 4 → ¬ q ∣ polyP511 := by
    intro q hq1 hq4 hqdvd; have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq1
    obtain ⟨r, hr_irr, hr_dvd_q⟩ := WfDvdMonoid.exists_irreducible_factor (hnot_u q hq1) hq_ne
    have hr_ne : r ≠ 0 := hr_irr.ne_zero
    have hr_pos : 1 ≤ r.natDegree := by
      by_contra h0; exact hr_irr.not_isUnit (isUnit_of_natDegree_eq_zero hr_ne (by omega))
    have hr_le4 : r.natDegree ≤ 4 := le_trans (Polynomial.natDegree_le_of_dvd hr_dvd_q hq_ne) hq4
    have : Fact (Irreducible r) := ⟨hr_irr⟩; let Fr := AdjoinRoot r
    let pb := AdjoinRoot.powerBasis hr_ne
    let _ : Fintype Fr := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
    have hcard_Fr : Nat.card Fr = 2 ^ r.natDegree := by
      rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
        Nat.card_fin, AdjoinRoot.powerBasis_dim]
    have hr_dvd_2d : r ∣ X ^ (2 ^ r.natDegree) - X := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
      have hpow := FiniteField.pow_card (AdjoinRoot.root r)
      rw [← Nat.card_eq_fintype_card, hcard_Fr] at hpow; exact sub_eq_zero.mpr hpow
    have hcop_d : IsCoprime polyP511 (X ^ (2 ^ r.natDegree) - X) := by
      rcases (by omega : r.natDegree = 1 ∨ r.natDegree = 2 ∨ r.natDegree = 3 ∨ r.natDegree = 4) with
        h | h | h | h <;> rw [h]
      exacts [polyP511_coprime_X2, polyP511_coprime_X4, polyP511_coprime_X8, polyP511_coprime_X16]
    obtain ⟨u, v, huv⟩ := hcop_d
    exact hr_irr.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add
      (dvd_mul_of_dvd_right (dvd_trans hr_dvd_q hqdvd) u) (dvd_mul_of_dvd_right hr_dvd_2d v)))
  rw [irreducible_iff]; refine ⟨hnot_u polyP511 (by omega), fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hne (by simp [hab, h])
  have hdeg_sum : a.natDegree + b.natDegree = 9 :=
    hdeg ▸ hab ▸ (Polynomial.natDegree_mul ha0 hb0).symm
  by_cases ha : a.natDegree = 0; · exact Or.inl (isUnit_of_natDegree_eq_zero ha0 ha)
  · by_cases hb : b.natDegree = 0; · exact Or.inr (isUnit_of_natDegree_eq_zero hb0 hb)
    · exfalso; by_cases ha4 : a.natDegree ≤ 4
      exacts [hno_small a (by omega) ha4 ⟨b, hab⟩,
        hno_small b (by omega) (by omega) ⟨a, by rw [hab, mul_comm]⟩]

private noncomputable def toPoly512 (a : Fin 512) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 9, if a.1.testBit i then X ^ i else 0

private def f512Add (a b : Fin 512) : Fin 512 := ⟨(a.1 ^^^ b.1) % 2 ^ 9, Nat.mod_lt _ (by decide)⟩

private def f512MulX (a : Fin 512) : Fin 512 :=
  ⟨(if a.1.testBit 8 then ((a.1 <<< 1) ^^^ 2 ^ 9) ^^^ 17 else a.1 <<< 1) % 2 ^ 9,
    Nat.mod_lt _ (by decide)⟩

private def f512Mul (a b : Fin 512) : Fin 512 :=
  let s (k : ℕ) (acc c : Fin 512) := if b.1.testBit k then f512Add acc c else acc
  let c1 := f512MulX a; let c2 := f512MulX c1; let c3 := f512MulX c2; let c4 := f512MulX c3
  let c5 := f512MulX c4; let c6 := f512MulX c5; let c7 := f512MulX c6; let c8 := f512MulX c7
  s 8 (s 7 (s 6 (s 5 (s 4 (s 3 (s 2 (s 1 (s 0 ⟨0, by decide⟩ a) c1) c2) c3) c4) c5) c6) c7) c8

private def betaTbl73 : List (Fin 512) :=
  [1, 128, 49, 76, 291, 362, 216, 327, 227, 41, 42, 426, 505, 301, 89, 502, 158, 326,
   99, 24, 102, 137, 147, 501, 286, 277, 183, 364, 457, 481, 331, 208, 357, 363, 88, 374,
   175, 266, 320, 370, 190, 462, 112, 476, 308, 191, 334, 65, 400, 23, 469, 406, 262, 371,
   62, 511, 60, 255, 94, 103, 9, 162, 441, 61, 127, 111, 43, 298, 456, 353, 378, 156, 70]

private def betaPow512 (k : ℕ) : Fin 512 := betaTbl73.getD (k % 73) 0
private lemma betaTbl73_zero : betaTbl73.getD 0 0 = 1 := by decide
private lemma betaTbl73_step : (List.range 72).all (fun i ↦
    betaTbl73.getD (i + 1) 0 == f512Mul (betaTbl73.getD i 0) 128) = true := by decide

private lemma coeff_toPoly512 (a : Fin 512) (i : ℕ) :
    (toPoly512 a).coeff i = if i < 9 ∧ a.1.testBit i = true then 1 else 0 := by
  dsimp [toPoly512]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i < 9
  · rw [Finset.sum_eq_single i]
    · by_cases hbit : a.1.testBit i = true <;> simp [hi, hbit]
    · intro j _ hji
      by_cases hb : a.1.testBit j = true <;> simp [hb, hji.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j hj
      have hj9 : j < 9 := Finset.mem_range.mp hj
      have hne : j ≠ i := by omega
      by_cases hb : a.1.testBit j = true <;> simp [hb, hne.symm]

private lemma toPoly512_natDegree_lt (a : Fin 512) : (toPoly512 a).natDegree < 9 := by
  by_cases h0 : toPoly512 a = 0; · simp [h0]
  · by_contra hge; have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [Polynomial.leadingCoeff, coeff_toPoly512] at hlc
    simp [show ¬ (toPoly512 a).natDegree < 9 by omega] at hlc

private lemma toPoly512_eq_zero_iff (a : Fin 512) : toPoly512 a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ Fin.ext (Nat.eq_of_testBit_eq fun i ↦ ?_),
    fun ha ↦ by subst ha; ext i; simp [coeff_toPoly512]⟩
  by_cases hi : i < 9
  · have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff i) h0
    simp only [coeff_toPoly512, Polynomial.coeff_zero, hi, true_and] at hc
    by_cases hb : a.1.testBit i = true
    exacts [by simp [hb] at hc, by simp [Bool.eq_false_iff.mpr hb]]
  · exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le a.2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))).trans
      (Nat.zero_testBit i).symm

private lemma toPoly512_add (a b : Fin 512) :
    toPoly512 (f512Add a b) = toPoly512 a + toPoly512 b := by
  ext i; simp only [Polynomial.coeff_add, coeff_toPoly512, f512Add]; by_cases hi : i < 9
  · have hmod : ((a.1 ^^^ b.1) % 2 ^ 9).testBit i = (a.1 ^^^ b.1).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    simp only [hi, true_and, hmod, Nat.testBit_xor]
    cases a.1.testBit i <;> cases b.1.testBit i <;> decide
  · simp [hi]

private lemma toPoly512_mulX_sub (a : Fin 512) :
    polyP511 ∣ (toPoly512 a * X - toPoly512 (f512MulX a)) := by
  by_cases h8 : a.1.testBit 8 = true
  · refine ⟨1, ?_⟩; rw [mul_one]; ext i
    simp only [Polynomial.coeff_sub, coeff_toPoly512, f512MulX, h8, ↓reduceIte, polyP511,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    cases i with
    | zero =>
        have hb0 : (((a.1 <<< 1 ^^^ 2 ^ 9) ^^^ 17) % 2 ^ 9).testBit 0 = true := by
          rw [Nat.testBit_mod_two_pow]; simp
        simp only [Nat.zero_lt_succ, true_and, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
          mul_zero, hb0, ↓reduceIte]; decide
    | succ k =>
        rw [Polynomial.coeff_mul_X, coeff_toPoly512]; by_cases hk : k < 8
        · have hk9 : k + 1 < 9 := by omega
          have hbk : (((a.1 <<< 1 ^^^ 2 ^ 9) ^^^ 17) % 2 ^ 9).testBit (k + 1) =
              (a.1.testBit k ^^ ((512 : ℕ).testBit (k + 1) ^^ (17 : ℕ).testBit (k + 1))) := by
            rw [Nat.testBit_mod_two_pow]; simp [hk9, Nat.testBit_xor, Nat.testBit_shiftLeft]
          simp only [hk9, true_and, hbk, show k < 9 by omega]
          have hkf : (⟨k, hk⟩ : Fin 8).1 = k := rfl
          rw [← hkf]; generalize (⟨k, hk⟩ : Fin 8) = kf
          fin_cases kf <;> cases a.1.testBit _ <;> decide
        · by_cases hk8 : k = 8
          · subst hk8; simp [h8]
          · simp [show ¬ k < 9 by omega, show ¬ k + 1 < 9 by omega,
              show k + 1 ≠ 9 by omega, show k + 1 ≠ 4 by omega]
  · have h8f : a.1.testBit 8 = false := Bool.eq_false_iff.mpr h8
    suffices heq : toPoly512 a * X = toPoly512 (f512MulX a) by rw [heq, sub_self]; exact dvd_zero _
    ext i; simp only [coeff_toPoly512, f512MulX, h8f, Bool.false_eq_true, ↓reduceIte]
    cases i with
    | zero =>
        simp
    | succ k =>
        rw [Polynomial.coeff_mul_X, coeff_toPoly512]; by_cases hk : k < 8
        · have hk9 : k + 1 < 9 := by omega
          have hbk : ((a.1 <<< 1) % 2 ^ 9).testBit (k + 1) = a.1.testBit k := by
            rw [Nat.testBit_mod_two_pow]; simp [hk9, Nat.testBit_shiftLeft]
          simp only [hk9, true_and, show k < 9 by omega, hbk]
        · by_cases hk8 : k = 8
          · subst hk8; simp [h8f]
          · simp [show ¬ k < 9 by omega, show ¬ k + 1 < 9 by omega]

private def betaMask512 : ℕ :=
  (0x82600002102043000200040000410000044c1c22000048c10010240840200440 <<< 256) |||
   0x8000000801010000c080800450080201800180c84300104270020e0001800202

private lemma betaMask512_contains :
    ∀ d : Fin 73, (((betaMask512 >>> (betaPow512 d.1).1) &&& 1) == 1) = true := by decide

private def sum6Check512 : Bool :=
  let s1 := f512Add (betaPow512 0) (f512Add (betaPow512 1) (f512Add (betaPow512 2)
    (f512Add (betaPow512 35) (f512Add (betaPow512 62) (betaPow512 64)))))
  let s3 := f512Add (betaPow512 0) (f512Add (betaPow512 3) (f512Add (betaPow512 6)
    (f512Add (betaPow512 (3 * 35)) (f512Add (betaPow512 (3 * 62)) (betaPow512 (3 * 64))))))
  s1 == 0 && s3 == 0

private lemma sum6Check512_true : sum6Check512 = true := by decide

private def f512MulStep (y : ℕ) (k a c : ℕ) : ℕ := if y.testBit k then a ^^^ c else a

private def f512MulXRaw (u : ℕ) : ℕ := if u.testBit 8 then ((u <<< 1) ^^^ 512) ^^^ 17 else u <<< 1

private def f512MulRaw (x y : ℕ) : ℕ :=
  let c1 := f512MulXRaw x; let c2 := f512MulXRaw c1; let c3 := f512MulXRaw c2
  let c4 := f512MulXRaw c3; let c5 := f512MulXRaw c4; let c6 := f512MulXRaw c5
  let c7 := f512MulXRaw c6; let c8 := f512MulXRaw c7
  f512MulStep y 8 (f512MulStep y 7 (f512MulStep y 6 (f512MulStep y 5 (f512MulStep y 4
    (f512MulStep y 3 (f512MulStep y 2 (f512MulStep y 1 (f512MulStep y 0 0 x) c1) c2) c3)
    c4) c5) c6) c7) c8

private lemma testBit_mod_512 (x k : ℕ) :
    (x % 512).testBit k = (decide (k < 9) && x.testBit k) := by
  have heq : (512 : ℕ) = 2 ^ 9 := by decide
  conv_lhs => rw [heq, Nat.testBit_mod_two_pow]

private lemma testBit_mod_512_of_lt {x k : ℕ} (hk : k < 9) :
    (x % 512).testBit k = x.testBit k := by
  simp [testBit_mod_512, hk]

private lemma testBit_mod_512_of_not_lt {x k : ℕ} (hk : ¬ k < 9) :
    (x % 512).testBit k = false := by
  simp [testBit_mod_512, hk]

private lemma f512MulX_mod_eq (u : ℕ) :
    (f512MulX ⟨u % 512, Nat.mod_lt _ (by decide)⟩).1 = f512MulXRaw u % 512 := by
  dsimp [f512MulX, f512MulXRaw]
  change (if (u % 512).testBit 8 = true then (u % 512) <<< 1 ^^^ 512 ^^^ 17
    else (u % 512) <<< 1) % 512 =
    (if u.testBit 8 = true then u <<< 1 ^^^ 512 ^^^ 17 else u <<< 1) % 512
  apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 9
  · rw [testBit_mod_512_of_lt hk, testBit_mod_512_of_lt hk, testBit_mod_512_of_lt (by decide)]
    cases u.testBit 8 <;> cases k with
    | zero => simp
    | succ j =>
        simp [Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_mod_512_of_lt (by omega : j < 9)]
  · rw [testBit_mod_512_of_not_lt hk, testBit_mod_512_of_not_lt hk]

private lemma f512Add_mod_eq (y : ℕ) (k acc x : ℕ) :
    (if y.testBit k then
        f512Add ⟨acc % 512, Nat.mod_lt _ (by decide)⟩ ⟨x % 512, Nat.mod_lt _ (by decide)⟩
      else ⟨acc % 512, Nat.mod_lt _ (by decide)⟩) =
      ⟨f512MulStep y k acc x % 512, Nat.mod_lt _ (by decide)⟩ := by
  dsimp [f512MulStep]
  by_cases hbit : y.testBit k = true
  · simp only [hbit, ↓reduceIte]; apply Fin.ext; dsimp [f512Add]
    apply Nat.eq_of_testBit_eq; intro i; by_cases hi : i < 9
    · rw [testBit_mod_512_of_lt hi, testBit_mod_512_of_lt hi, Nat.testBit_xor,
        testBit_mod_512_of_lt hi, testBit_mod_512_of_lt hi, Nat.testBit_xor]
    · rw [testBit_mod_512_of_not_lt hi, testBit_mod_512_of_not_lt hi]
  · simp [hbit]

private lemma f512MulRaw_eq (a b : Fin 512) : f512MulRaw a.1 b.1 % 2 ^ 9 = (f512Mul a b).1 := by
  rw [show (2 : ℕ) ^ 9 = 512 by decide]
  let c0 : ℕ := a.1
  let c1 := f512MulXRaw c0; let c2 := f512MulXRaw c1; let c3 := f512MulXRaw c2
  let c4 := f512MulXRaw c3; let c5 := f512MulXRaw c4; let c6 := f512MulXRaw c5
  let c7 := f512MulXRaw c6; let c8 := f512MulXRaw c7
  have hmc0 : (⟨c0 % 512, Nat.mod_lt _ (by decide)⟩ : Fin 512) = a :=
    Fin.ext (Nat.mod_eq_of_lt a.2)
  have hm1 : f512MulX a = ⟨c1 % 512, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (by rw [← hmc0]; exact f512MulX_mod_eq c0)
  have hm2 : f512MulX ⟨c1 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c2 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c1)
  have hm3 : f512MulX ⟨c2 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c3 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c2)
  have hm4 : f512MulX ⟨c3 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c4 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c3)
  have hm5 : f512MulX ⟨c4 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c5 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c4)
  have hm6 : f512MulX ⟨c5 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c6 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c5)
  have hm7 : f512MulX ⟨c6 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c7 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c6)
  have hm8 : f512MulX ⟨c7 % 512, Nat.mod_lt _ (by decide)⟩ =
      ⟨c8 % 512, Nat.mod_lt _ (by decide)⟩ := Fin.ext (f512MulX_mod_eq c7)
  have hzero : (⟨0, by decide⟩ : Fin 512) = ⟨0 % 512, Nat.mod_lt _ (by decide)⟩ := rfl
  change f512MulRaw c0 b.1 % 512 =
    (let s := fun k acc c ↦ if b.1.testBit k then f512Add acc c else acc
     let d1 := f512MulX a; let d2 := f512MulX d1; let d3 := f512MulX d2; let d4 := f512MulX d3
     let d5 := f512MulX d4; let d6 := f512MulX d5; let d7 := f512MulX d6; let d8 := f512MulX d7
     s 8 (s 7 (s 6 (s 5 (s 4 (s 3 (s 2 (s 1 (s 0 ⟨0, by decide⟩ a) d1) d2) d3) d4) d5) d6) d7) d8).1
  dsimp only; rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hzero]
  conv_rhs => rw [← hmc0]
  rw [f512Add_mod_eq b.1 0 0 c0, f512Add_mod_eq b.1 1 _ c1, f512Add_mod_eq b.1 2 _ c2,
    f512Add_mod_eq b.1 3 _ c3, f512Add_mod_eq b.1 4 _ c4, f512Add_mod_eq b.1 5 _ c5,
    f512Add_mod_eq b.1 6 _ c6, f512Add_mod_eq b.1 7 _ c7, f512Add_mod_eq b.1 8 _ c8]
  rfl

private lemma f512MulRaw_mod_512 (a b : Fin 512) :
    f512MulRaw a.1 b.1 % 512 = (f512Mul a b).1 :=
  f512MulRaw_eq a b

private def tbl73Triples : List (ℕ × Fin 512 × Fin 512) :=
  (List.range 73).map fun r ↦ (r, betaTbl73.getD r 0, betaTbl73.getD ((3 * r) % 73) 0)

private lemma tbl73Triples_all :
    (List.range 73).all
      (fun r ↦ decide ((r, betaTbl73.getD r 0, betaTbl73.getD ((3 * r) % 73) 0) ∈ tbl73Triples)) =
      true := by
  decide

private lemma tbl73Triples_mem (r : ℕ) (hr : r < 73) :
    (r, betaTbl73.getD r 0, betaTbl73.getD ((3 * r) % 73) 0) ∈ tbl73Triples :=
  of_decide_eq_true (List.all_eq_true.mp tbl73Triples_all r (List.mem_range.mpr hr))

private def checkInner73 (a b : ℕ) (ba bb s s3t : Fin 512) : Bool :=
  tbl73Triples.all fun ⟨c, z, _⟩ ↦ c == 0 || c == a || c == b ||
    let w := f512Add s z; (f512MulRaw s.1 (f512MulRaw z.1 w.1 % 2 ^ 9)) % 2 ^ 9 != s3t.1 ||
      !(w != 1 && w != ba && w != bb && w != z && (((betaMask512 >>> w.1) &&& 1) == 1))

private def checkLeader73 (a : ℕ) : Bool :=
  let ba := betaTbl73.getD a 0; let ba3 := betaTbl73.getD ((3 * a) % 73) 0
  tbl73Triples.all fun ⟨b, bb, bb3⟩ ↦ b == 0 || b == a ||
    let s := f512Add 1 (f512Add ba bb); s == 0 ||
      let t := f512Add 1 (f512Add ba3 bb3)
      checkInner73 a b ba bb s (f512Add ⟨f512MulRaw s.1 (f512MulRaw s.1 s.1 % 2 ^ 9) % 2 ^ 9,
        Nat.mod_lt _ (by decide)⟩ t)

private lemma checkLeader73_1 : checkLeader73 1 = true := by decide
private lemma checkLeader73_3 : checkLeader73 3 = true := by decide
private lemma checkLeader73_5 : checkLeader73 5 = true := by decide
private lemma checkLeader73_9 : checkLeader73 9 = true := by decide
private lemma checkLeader73_11 : checkLeader73 11 = true := by decide
private lemma checkLeader73_13 : checkLeader73 13 = true := by decide
private lemma checkLeader73_17 : checkLeader73 17 = true := by decide
private lemma checkLeader73_25 : checkLeader73 25 = true := by decide

private def pow2Mod73 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 55, 37]

private def checkCover73 : Bool := (List.range 73).all fun x ↦ x == 0 ||
  [1, 3, 5, 9, 11, 13, 17, 25].any fun a ↦ pow2Mod73.any fun p2 ↦ a == (x * p2) % 73

private lemma checkCover73_true : checkCover73 = true := by decide

private lemma seventy_three_coset_cover (z : ZMod 73) (hz : z ≠ 0) :
    ∃ a ∈ ({1, 3, 5, 9, 11, 13, 17, 25} : Finset (ZMod 73)),
      ∃ k < 9, a = z * (2 : ZMod 73) ^ k := by
  have hx := List.all_eq_true.mp checkCover73_true z.val (List.mem_range.mpr z.val_lt)
  have hz_cond : (z.val == 0) = false :=
    beq_eq_false_iff_ne.mpr (fun h ↦ hz (ZMod.val_injective 73 h))
  rw [hz_cond, Bool.false_or, List.any_eq_true] at hx; rcases hx with ⟨a, ha_mem, hp_any⟩
  rw [List.any_eq_true] at hp_any; rcases hp_any with ⟨p2, hp2_mem, hmod⟩; rw [beq_iff_eq] at hmod
  have hp2_pow : ∀ p ∈ pow2Mod73, ∃ k < 9, (p : ZMod 73) = (2 : ZMod 73) ^ k := by decide
  obtain ⟨k, hk_lt, hkp⟩ := hp2_pow p2 hp2_mem
  have ha_z : (a : ZMod 73) = z * (2 : ZMod 73) ^ k := by
    rw [hmod]; push_cast [ZMod.natCast_mod]; rw [ZMod.natCast_zmod_val, hkp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
  rcases ha_mem with h | h | h | h | h | h | h | h <;> subst h <;>
    exact ⟨_, by simp, k, hk_lt, ha_z⟩

private lemma sum_pow_two_pow_char_two {ι : Type*} (s : Finset ι) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (k : ℕ) (f : ι → E) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, ih, sum_sq_char_two]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]

private lemma exists_eval512_hom :
    ∃ (K9 : Type) (_ : Field K9) (_ : Algebra (ZMod 2) K9)
      (β₀ : K9) (eval512 : Fin 512 → K9),
      (2 : K9) = 0 ∧ IsPrimitiveRoot β₀ 73 ∧
      (∀ a b : ℕ, a ≡ b [MOD 73] → β₀ ^ a = β₀ ^ b) ∧
      eval512 0 = 0 ∧ eval512 1 = 1 ∧ (∀ a : Fin 512, eval512 a = 0 ↔ a = 0) ∧
      (∀ a b : Fin 512, eval512 (f512Add a b) = eval512 a + eval512 b) ∧
      Function.Injective eval512 ∧
      (∀ a b : Fin 512, eval512 (f512Mul a b) = eval512 a * eval512 b) ∧
      (∀ k : ℕ, eval512 (betaPow512 k) = β₀ ^ k) := by
  have : Fact (Irreducible polyP511) := ⟨irreducible_polyP511⟩; let K9 := AdjoinRoot polyP511
  have hp_deg : polyP511.natDegree = 9 := by dsimp [polyP511]; compute_degree!
  have hp_ne : polyP511 ≠ 0 := fun h ↦ by simp [h] at hp_deg
  let pbK9 := AdjoinRoot.powerBasis hp_ne
  let _ : Fintype K9 := Fintype.ofEquiv _ pbK9.basis.equivFun.toEquiv.symm
  have hcard_K9 : Nat.card K9 = 512 := by
    rw [Nat.card_congr pbK9.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin, AdjoinRoot.powerBasis_dim, hp_deg]; decide
  have h2K9 : (2 : K9) = 0 := two_eq_zero_of_algebra_zmod_two
  have hchar2 : ∀ x : K9, x + x = 0 := fun x ↦ by linear_combination x * h2K9
  let α₀ : K9 := AdjoinRoot.root polyP511; let β₀ : K9 := α₀ ^ 7
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
    have h : AdjoinRoot.mk polyP511 (X ^ 9 + X ^ 4 + 1) = 0 := AdjoinRoot.mk_self
    simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
    change α₀ ^ 9 + α₀ ^ 4 + 1 = 0 at h; rw [h0] at h; norm_num at h
  have hα₀_511 : α₀ ^ 511 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α₀ hα₀_ne
    rwa [← Nat.card_eq_fintype_card, hcard_K9] at h
  have hβ₀_prim : IsPrimitiveRoot β₀ 73 := by
    have h73 : β₀ ^ 73 = 1 := by dsimp [β₀]; rw [← pow_mul]; exact hα₀_511
    have hne1 : β₀ ≠ 1 := fun h1 ↦ by
      have hdvd : polyP511 ∣ (X ^ 7 - 1 : (ZMod 2)[X]) := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]; exact sub_eq_zero.mpr h1
      have hdeg7 : (X ^ 7 - 1 : (ZMod 2)[X]).natDegree = 7 := by compute_degree!
      have := Polynomial.natDegree_le_of_dvd hdvd (fun h ↦ by simp [h] at hdeg7); omega
    rw [IsPrimitiveRoot.iff_def]; refine ⟨h73, fun l hl ↦ ?_⟩
    have hord_eq : orderOf β₀ = 73 := by
      rcases (by decide : Nat.Prime 73).eq_one_or_self_of_dvd (orderOf β₀)
        (orderOf_dvd_of_pow_eq_one h73) with h1 | h73'
      exacts [absurd (by have := h1 ▸ pow_orderOf_eq_one β₀; simpa using this) hne1, h73']
    rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hl
  have hpow73_congr : ∀ a b : ℕ, a ≡ b [MOD 73] → β₀ ^ a = β₀ ^ b := fun a b hmod ↦ by
    (conv_lhs => rw [← Nat.mod_add_div a 73]); (conv_rhs => rw [← Nat.mod_add_div b 73])
    rw [pow_add, pow_mul, hβ₀_prim.pow_eq_one, one_pow, mul_one,
      pow_add, pow_mul, hβ₀_prim.pow_eq_one, one_pow, mul_one, hmod]
  let eval512 : Fin 512 → K9 := fun a ↦ AdjoinRoot.mk polyP511 (toPoly512 a)
  have heval_zero : eval512 0 = 0 := by simp [eval512, (toPoly512_eq_zero_iff 0).mpr rfl]
  have heval_one : eval512 1 = 1 := by
    have h1 : toPoly512 1 = 1 := by
      ext i; simp only [coeff_toPoly512, Polynomial.coeff_one]; by_cases hi : i < 9
      exacts [by interval_cases i <;> decide, by simp [hi, show i ≠ 0 by omega]]
    simp [eval512, h1]
  have heval_128 : eval512 128 = β₀ := by
    have h128 : toPoly512 128 = X ^ 7 := by
      ext i; simp only [coeff_toPoly512, Polynomial.coeff_X_pow]; by_cases hi : i < 9
      exacts [by interval_cases i <;> decide, by simp [hi, show i ≠ 7 by omega]]
    simp [eval512, h128, β₀, α₀]
  have heval_eq_zero_iff : ∀ a : Fin 512, eval512 a = 0 ↔ a = 0 := fun a ↦ by
    dsimp [eval512]; rw [AdjoinRoot.mk_eq_zero, ← toPoly512_eq_zero_iff]
    refine ⟨fun hdvd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero _⟩; by_contra hne0
    have := Polynomial.natDegree_le_of_dvd hdvd hne0; have := toPoly512_natDegree_lt a; omega
  have heval_add : ∀ a b : Fin 512, eval512 (f512Add a b) = eval512 a + eval512 b := fun a b ↦ by
    dsimp [eval512]; rw [toPoly512_add, map_add]
  have heval_inj : Function.Injective eval512 := fun a b hab ↦ by
    have hxor :=
      congrArg Fin.val ((heval_eq_zero_iff (f512Add a b)).mp (by rw [heval_add, hab, hchar2]))
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i; by_cases hi : i < 9
    · have hb := congrArg (fun x : ℕ ↦ x.testBit i) hxor
      change ((a.1 ^^^ b.1) % 2 ^ 9).testBit i = (0 : ℕ).testBit i at hb
      simp only [Nat.zero_testBit, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
        Nat.testBit_xor] at hb; cases ha : a.1.testBit i <;> cases hbb : b.1.testBit i <;> simp_all
    · have h2i : 512 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.2 h2i),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 h2i)]
  have heval_mulX : ∀ a : Fin 512, eval512 (f512MulX a) = eval512 a * α₀ := fun a ↦ by
    dsimp [eval512]; have hdvd := AdjoinRoot.mk_eq_zero.mpr (toPoly512_mulX_sub a)
    rw [map_sub, map_mul, AdjoinRoot.mk_X] at hdvd; exact (sub_eq_zero.mp hdvd).symm
  have heval_mul : ∀ a b : Fin 512, eval512 (f512Mul a b) = eval512 a * eval512 b := fun a b ↦ by
    have hstep : ∀ (k : ℕ) (acc cur : Fin 512),
        eval512 (if b.1.testBit k then f512Add acc cur else acc) =
          eval512 acc + (if b.1.testBit k then eval512 cur else 0) := fun k acc cur ↦ by
      by_cases hb : b.1.testBit k = true
      exacts [by simp [hb, heval_add], by simp [Bool.eq_false_iff.mpr hb]]
    have hb_eval : eval512 b = ∑ i ∈ Finset.range 9, if b.1.testBit i then α₀ ^ i else 0 := by
      dsimp [eval512, toPoly512]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hbi : b.1.testBit i = true
      exacts [by simp [hbi]; rfl, by simp [Bool.eq_false_iff.mpr hbi]]
    dsimp [f512Mul]
    rw [hstep 8, hstep 7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0,
      heval_zero, zero_add, hb_eval, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hterm : ∀ (k : ℕ) (x : K9),
        (if b.1.testBit k = true then eval512 a * x else 0) =
          eval512 a * (if b.1.testBit k = true then x else 0) :=
      fun k x ↦ by cases b.1.testBit k <;> simp
    have hterm0 :
        (if b.1.testBit 0 = true then eval512 a else 0) =
          eval512 a * (if b.1.testBit 0 = true then 1 else 0) :=
      by cases b.1.testBit 0 <;> simp
    simp only [heval_mulX, mul_assoc, hterm, hterm0, mul_add, pow_zero, pow_succ, one_mul]
  have heval_tbl_lt : ∀ r < 73, eval512 (betaTbl73.getD r 0) = β₀ ^ r := fun r hr ↦ by
    induction r with
    | zero => rw [betaTbl73_zero, heval_one, pow_zero]
    | succ r ih =>
        have hst := beq_iff_eq.mp
          (List.all_eq_true.mp betaTbl73_step r (List.mem_range.mpr (by omega)))
        rw [hst, heval_mul, ih (by omega), heval_128, pow_succ]
  have heval_betaPow : ∀ k : ℕ, eval512 (betaPow512 k) = β₀ ^ k := fun k ↦ by
    rw [betaPow512, heval_tbl_lt (k % 73) (Nat.mod_lt _ (by decide))]
    exact hpow73_congr (k % 73) k (Nat.mod_modEq k 73)
  exact ⟨K9, inferInstance, inferInstance, β₀, eval512, h2K9, hβ₀_prim, hpow73_congr,
    heval_zero, heval_one, heval_eq_zero_iff, heval_add, heval_inj, heval_mul, heval_betaPow⟩

private lemma bchCode_seventy_three_five_one_hammingMinDist :
    ∀ {E : Type*} [Field E] [Algebra (ZMod 2) E] {β : E}, IsPrimitiveRoot β 73 →
      (bchCode (ZMod 2) 73 β 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 6 := by
  obtain ⟨K9, _, _, β₀, eval512, h2K9, hβ₀_prim, hpow73_congr, heval_zero, heval_one,
    heval_eq_zero_iff, heval_add, heval_inj, heval_mul, heval_betaPow⟩ := exists_eval512_hom
  have hchar2 : ∀ x : K9, x + x = 0 := fun x ↦ by linear_combination x * h2K9
  have hdist_beta0 : (bchCode (ZMod 2) 73 β₀ 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 6 := by
    have hub : (bchCode (ZMod 2) 73 β₀ 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist ≤ 6 := by
      have hchk := sum6Check512_true; dsimp [sum6Check512] at hchk
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hchk
      have hsum6 : ∀ f : ZMod 73 → K9,
          ∑ j ∈ ({0, 1, 2, 35, 62, 64} : Finset (ZMod 73)), f j =
            f 0 + (f 1 + (f 2 + (f 35 + (f 62 + f 64)))) := fun f ↦ by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      have hs1 : ∑ j ∈ ({0, 1, 2, 35, 62, 64} : Finset (ZMod 73)), β₀ ^ j.val = 0 := by
        have h0 := congrArg eval512 hchk.1; simp only [heval_add, heval_betaPow, heval_zero] at h0
        rw [hsum6]; simpa only [ZMod.val_zero, show (1 : ZMod 73).val = 1 by decide,
          show (2 : ZMod 73).val = 2 by decide, show (35 : ZMod 73).val = 35 by decide,
          show (62 : ZMod 73).val = 62 by decide, show (64 : ZMod 73).val = 64 by decide] using h0
      have hs3 : ∑ j ∈ ({0, 1, 2, 35, 62, 64} : Finset (ZMod 73)), (β₀ ^ 3) ^ j.val = 0 := by
        have h0 := congrArg eval512 hchk.2; simp only [heval_add, heval_betaPow, heval_zero] at h0
        rw [hsum6]; simpa only [← pow_mul, ZMod.val_zero, show (1 : ZMod 73).val = 1 by decide,
          show (2 : ZMod 73).val = 2 by decide, show (35 : ZMod 73).val = 35 by decide,
          show (62 : ZMod 73).val = 62 by decide, show (64 : ZMod 73).val = 64 by decide] using h0
      have hmem : indicatorWord 73 (ZMod 2) ({0, 1, 2, 35, 62, 64} : Finset (ZMod 73)) ∈
          bchCode (ZMod 2) 73 β₀ 5 1 :=
        mem_bchCode_five_one_of_aeval_eq_zero hβ₀_prim
          (by rw [aeval_codewordToPoly_indicatorWord]; exact hs1)
          (by rw [aeval_codewordToPoly_indicatorWord]; exact hs3)
      exact le_trans
        (Set.hammingMinDist_le_hammingNorm (bchCode (ZMod 2) 73 β₀ 5 1).zero_mem hmem
          (indicatorWord_ne_zero ⟨0, by simp⟩))
        (by rw [hammingNorm_indicatorWord]; decide)
    have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 73 β₀ 5 1) = 55 := by
      simpa using
        finrank_bchCode_family_two_five_one (s := 3) (n := 73) (by decide) (by decide) hβ₀_prim
    have hne : bchCode (ZMod 2) 73 β₀ 5 1 ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
    have hlb5 := bch_le_hammingMinDist_bchCode (ZMod 2) hβ₀_prim hne
    refine le_antisymm hub ?_; by_contra hlt6
    have hd5 : (bchCode (ZMod 2) 73 β₀ 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 5 := by omega
    obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h5_mem : 5 ∈ {d | ∃ v ∈ bchCode (ZMod 2) 73 β₀ 5 1, v ≠ 0 ∧ hammingNorm v = d} := by
      have hd5' :
          ((bchCode (ZMod 2) 73 β₀ 5 1).toAddSubgroup : Set (Fin 73 → ZMod 2)).hammingMinDist = 5 :=
        hd5
      rw [Set.hammingMinDist_eq_sInf_hammingNorm] at hd5'
      have hne_set :
          {d | ∃ x ∈ (bchCode (ZMod 2) 73 β₀ 5 1).toAddSubgroup,
            x ≠ 0 ∧ hammingNorm x = d}.Nonempty :=
        ⟨hammingNorm w, w, hw_mem, hw0, rfl⟩
      convert Nat.sInf_mem hne_set using 1
      exact hd5'.symm
    rcases h5_mem with ⟨v, hv_mem, _, hv_wt⟩
    have hfin73 : ∀ i : Fin 73,
        (⟨((i.val : ZMod 73)).val, ((i.val : ZMod 73)).val_lt⟩ : Fin 73) = i :=
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    let S : Finset (ZMod 73) := Finset.univ.filter fun z : ZMod 73 ↦ v ⟨z.val, z.val_lt⟩ ≠ 0
    have hS_card : S.card = 5 := by
      rw [← hv_wt, hammingNorm]
      refine Finset.card_bij (fun z _ ↦ ⟨z.val, z.val_lt⟩)
        (fun _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h ↦ ZMod.val_injective 73 (congrArg Fin.val h))
        (fun i hi ↦ ⟨(i.val : ZMod 73), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hv_i : v i ≠ 0 := (Finset.mem_filter.mp hi).2; rwa [hfin73 i]⟩, hfin73 i⟩)
    have hv_eq_ind : v = indicatorWord 73 (ZMod 2) S := by
      ext i
      simp only [indicatorWord_apply, S, Finset.mem_filter, Finset.mem_univ, true_and, hfin73]
      by_cases hv : v i = 0; · simp [hv]
      · have hlt : (v i).val < 2 := ZMod.val_lt (v i)
        have hne0 : (v i).val ≠ 0 := fun h ↦ hv (ZMod.val_injective 2 h)
        have hv1 : (v i).val = (1 : ZMod 2).val := by rw [ZMod.val_one]; omega
        simp [ZMod.val_injective 2 hv1]
    have hS_sum : ∀ k < 4, ∑ z ∈ S, β₀ ^ (((1 + k : ℕ) : ZMod 73).val * z.val) = 0 := fun k hk ↦ by
      have hz := (mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hβ₀_prim).mp hv_mem k hk
      rw [hv_eq_ind, aeval_codewordToPoly_indicatorWord] at hz; simpa [← pow_mul, mul_comm] using hz
    have hS_sum1 : ∑ z ∈ S, β₀ ^ z.val = 0 := by
      have h0 := hS_sum 0 (by decide)
      rw [show ((1 + (0 : ℕ) : ℕ) : ZMod 73).val = 1 by decide] at h0; simpa only [one_mul] using h0
    have hS_sum3 : ∑ z ∈ S, β₀ ^ (3 * z.val) = 0 := by
      have h0 := hS_sum 2 (by decide)
      rwa [show ((1 + (2 : ℕ) : ℕ) : ZMod 73).val = 3 by decide] at h0
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' : Finset (ZMod 73) := S.image fun z ↦ z - z₀
    have hS'_card : S'.card = 5 := by
      rw [Finset.card_image_of_injective _ sub_left_injective, hS_card]
    have h0_mem_S' : (0 : ZMod 73) ∈ S' := Finset.mem_image.mpr ⟨z₀, hz₀, sub_self z₀⟩
    have hS'_sum : ∀ e : ℕ, ∑ z ∈ S, β₀ ^ (e * z.val) = 0 →
        ∑ z ∈ S', β₀ ^ (e * z.val) = 0 := fun e hsum ↦ by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_left_injective h)]
      have hcongr : ∑ z ∈ S, β₀ ^ (e * (z - z₀).val) =
          β₀ ^ (e * (-z₀).val) * ∑ z ∈ S, β₀ ^ (e * z.val) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [← pow_add]
        refine hpow73_congr _ _ ?_; rw [← ZMod.natCast_eq_natCast_iff]
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
      rw [hcongr, hsum, mul_zero]
    have hS'_sum1 : ∑ z ∈ S', β₀ ^ z.val = 0 := by simpa using hS'_sum 1 (by simpa using hS_sum1)
    have hS'_sum3 : ∑ z ∈ S', β₀ ^ (3 * z.val) = 0 := hS'_sum 3 hS_sum3
    obtain ⟨z₁, hz₁_mem⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem h0_mem_S', hS'_card]; decide : 0 < (S'.erase 0).card)
    obtain ⟨a₀, ha₀_mem, k, hk_lt, hk_eq⟩ :=
      seventy_three_coset_cover z₁ (Finset.mem_erase.mp hz₁_mem).1
    have ha₀_ne0 : a₀ ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀_mem
      rcases ha₀_mem with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hmul_inj : Function.Injective (fun z : ZMod 73 ↦ z * (2 : ZMod 73) ^ k) :=
      (((ZMod.isUnit_iff_coprime 2 73).mpr (by decide)).pow k).mul_left_injective
    let T' : Finset (ZMod 73) := S'.image fun z ↦ z * (2 : ZMod 73) ^ k
    have hT'_card : T'.card = 5 := by rw [Finset.card_image_of_injective _ hmul_inj, hS'_card]
    have h0_mem_T' : (0 : ZMod 73) ∈ T' := Finset.mem_image.mpr ⟨0, h0_mem_S', zero_mul _⟩
    have ha₀_mem_T' : a₀ ∈ T' :=
      Finset.mem_image.mpr ⟨z₁, (Finset.mem_erase.mp hz₁_mem).2, hk_eq.symm⟩
    have hT'_sum : ∀ e : ℕ, ∑ z ∈ S', β₀ ^ (e * z.val) = 0 →
        ∑ z ∈ T', β₀ ^ (e * z.val) = 0 := fun e hsum ↦ by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hmul_inj h)]
      have hpow := congrArg (· ^ (2 ^ k)) hsum
      rw [zero_pow (Nat.ne_of_gt (Nat.two_pow_pos k)), sum_pow_two_pow_char_two] at hpow
      have hcongr : ∑ z ∈ S', (β₀ ^ (e * z.val)) ^ (2 ^ k) =
          ∑ z ∈ S', β₀ ^ (e * (z * (2 : ZMod 73) ^ k).val) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [← pow_mul]
        refine hpow73_congr _ _ ?_; rw [← ZMod.natCast_eq_natCast_iff]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
      rwa [hcongr] at hpow
    have hT'_sum1 : ∑ z ∈ T', β₀ ^ z.val = 0 := by simpa using hT'_sum 1 (by simpa using hS'_sum1)
    have hT'_sum3 : ∑ z ∈ T', β₀ ^ (3 * z.val) = 0 := hT'_sum 3 hS'_sum3
    let R : Finset (ZMod 73) := T' \ ({0, a₀} : Finset (ZMod 73))
    have hsub_0a : ({0, a₀} : Finset (ZMod 73)) ⊆ T' := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hR_card : R.card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_0a, hT'_card,
        Finset.card_pair ha₀_ne0.symm]
    obtain ⟨zb, zc, zd, hzb_ne_zc, hzb_ne_zd, hzc_ne_zd, hR_eq⟩ := Finset.card_eq_three.mp hR_card
    have hT'_eq : T' = insert 0 (insert a₀ {zb, zc, zd}) := by
      rw [← hR_eq, ← Finset.sdiff_union_of_subset hsub_0a]; ext z
      rcases eq_or_ne z 0 with rfl | hz0; · simp [h0_mem_T']
      · rcases eq_or_ne z a₀ with rfl | hza; · simp [ha₀_mem_T']
        · simp [R, hz0, hza]
    have hnot_0a : ∀ z ∈ ({zb, zc, zd} : Finset (ZMod 73)), z ≠ 0 ∧ z ≠ a₀ := fun z hz ↦ by
      rw [← hR_eq] at hz; simpa only [Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hz).2
    have h0_not_in : (0 : ZMod 73) ∉ insert a₀ ({zb, zc, zd} : Finset (ZMod 73)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha₀_ne0.symm, (hnot_0a zb (by simp)).1.symm,
        (hnot_0a zc (by simp)).1.symm, (hnot_0a zd (by simp)).1.symm⟩
    have ha0_not_in : a₀ ∉ ({zb, zc, zd} : Finset (ZMod 73)) := fun h ↦ (hnot_0a a₀ h).2 rfl
    have hsum_T' : ∀ f : ZMod 73 → K9,
        ∑ z ∈ T', f z = f 0 + (f a₀ + (f zb + (f zc + f zd))) := fun f ↦ by
      rw [hT'_eq, Finset.sum_insert h0_not_in, Finset.sum_insert ha0_not_in,
        Finset.sum_insert (by simp [hzb_ne_zc, hzb_ne_zd]),
        Finset.sum_insert (by simp [hzc_ne_zd]), Finset.sum_singleton]
    rw [hsum_T', ZMod.val_zero, pow_zero] at hT'_sum1
    rw [hsum_T', ZMod.val_zero, mul_zero, pow_zero] at hT'_sum3
    let b := zb.val; let c := zc.val; let d := zd.val
    have hzb_props := hnot_0a zb (by simp); have hzc_props := hnot_0a zc (by simp)
    have hzd_props := hnot_0a zd (by simp)
    have hval_ne : ∀ {x y : ZMod 73}, x ≠ y → x.val ≠ y.val :=
      fun hxy hv ↦ hxy (ZMod.val_injective 73 hv)
    have hsum4_eq : ∀ x y z w : K9, x + y + (z + w) = 0 → x + y = z + w := fun x y z w h ↦ by
      linear_combination h - (z + w) * h2K9
    let s512 : Fin 512 := f512Add 1 (f512Add (betaPow512 a₀.val) (betaPow512 b))
    have hs_eval : eval512 s512 = β₀ ^ c + β₀ ^ d := by
      dsimp [s512]; simp only [heval_add, heval_one, heval_betaPow]
      exact hsum4_eq _ _ _ _ (by linear_combination hT'_sum1)
    have hs_ne0 : s512 ≠ 0 := fun hs0 ↦ by
      rw [← heval_eq_zero_iff, hs_eval] at hs0
      have hcd_eq : β₀ ^ c = β₀ ^ d := by linear_combination hs0 - (β₀ ^ d) * h2K9
      exact hval_ne hzc_ne_zd (hβ₀_prim.pow_inj zc.val_lt zd.val_lt hcd_eq)
    let t512 : Fin 512 := f512Add 1 (f512Add (betaPow512 (3 * a₀.val)) (betaPow512 (3 * b)))
    have ht_eval : eval512 t512 = β₀ ^ (3 * c) + β₀ ^ (3 * d) := by
      dsimp [t512]; simp only [heval_add, heval_one, heval_betaPow]
      exact hsum4_eq _ _ _ _ (by linear_combination hT'_sum3)
    let s3t512 : Fin 512 := f512Add (f512Mul s512 (f512Mul s512 s512)) t512
    have hs3t_eval : eval512 s3t512 = eval512 s512 * (β₀ ^ c * β₀ ^ d) := by
      dsimp [s3t512]; rw [heval_add, heval_mul, heval_mul, hs_eval, ht_eval,
        show β₀ ^ (3 * c) = (β₀ ^ c) ^ 3 by ring, show β₀ ^ (3 * d) = (β₀ ^ d) ^ 3 by ring]
      let x := β₀ ^ c; let y := β₀ ^ d
      linear_combination (x ^ 3 + y ^ 3 + x ^ 2 * y + x * y ^ 2) * h2K9
    have hw_eq : f512Add s512 (betaPow512 c) = betaPow512 d := by
      apply heval_inj; rw [heval_add, hs_eval, heval_betaPow, heval_betaPow]
      linear_combination (β₀ ^ c) * h2K9
    have hszw_eq : f512Mul s512 (f512Mul (betaPow512 c) (betaPow512 d)) = s3t512 := by
      apply heval_inj; simp only [heval_mul, heval_betaPow, hs3t_eval]
    have hpow_ne : ∀ {x y : ZMod 73}, x ≠ y → betaPow512 x.val ≠ betaPow512 y.val := by
      intro x y hxy hp; have h1 := congrArg eval512 hp; rw [heval_betaPow, heval_betaPow] at h1
      exact hxy (ZMod.val_injective 73 (hβ₀_prim.pow_inj x.val_lt y.val_lt h1))
    have hw_ne_1 : betaPow512 d ≠ 1 := by
      rw [← (by decide : betaPow512 (0 : ZMod 73).val = 1)]; exact hpow_ne hzd_props.1
    have hlead_ok : checkLeader73 a₀.val = true := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀_mem
      rcases ha₀_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact checkLeader73_1
      · exact checkLeader73_3
      · exact checkLeader73_5
      · exact checkLeader73_9
      · exact checkLeader73_11
      · exact checkLeader73_13
      · exact checkLeader73_17
      · exact checkLeader73_25
    dsimp [checkLeader73] at hlead_ok
    have h2 := List.all_eq_true.mp hlead_ok
      (b, betaTbl73.getD b 0, betaTbl73.getD ((3 * b) % 73) 0) (tbl73Triples_mem b zb.val_lt)
    have hb_cond : (b == 0 || b == a₀.val) = false := by
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      exact ⟨hval_ne hzb_props.1, hval_ne hzb_props.2⟩
    have hs_cond : (s512 == 0) = false := beq_eq_false_iff_ne.mpr hs_ne0
    have hget_lt : ∀ {r : ℕ}, r < 73 → betaTbl73.getD r 0 = betaPow512 r := fun {r} hr ↦ by
      rw [betaPow512, Nat.mod_eq_of_lt hr]
    have hraw3 :
        (⟨f512MulRaw s512.1 (f512MulRaw s512.1 s512.1 % 2 ^ 9) % 2 ^ 9, Nat.mod_lt _ (by decide)⟩ :
          Fin 512) = f512Mul s512 (f512Mul s512 s512) :=
      Fin.ext (by simp only [f512MulRaw_eq])
    simp only [hb_cond, Bool.false_or, hget_lt a₀.val_lt,
      hget_lt (show b < 73 from zb.val_lt)] at h2
    rcases Bool.or_eq_true_iff.mp h2 with hs0_true | hinner
    · exact absurd (beq_iff_eq.mp hs0_true) hs_ne0
    · have hinner' : checkInner73 a₀.val b (betaPow512 a₀.val) (betaPow512 b) s512
          (f512Add (f512Mul s512 (f512Mul s512 s512)) t512) = true := by
        convert hinner using 2
        congr 1
        exact hraw3.symm
      dsimp [checkInner73] at hinner'
      have h3 := List.all_eq_true.mp hinner'
        (c, betaTbl73.getD c 0, betaTbl73.getD ((3 * c) % 73) 0) (tbl73Triples_mem c zc.val_lt)
      have hc_cond : (c == 0 || c == a₀.val || c == b) = false := by
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        exact ⟨⟨hval_ne hzc_props.1, hval_ne hzc_props.2⟩, hval_ne hzb_ne_zc.symm⟩
      have hraw_szw' :
          f512MulRaw s512.1 (f512MulRaw (betaPow512 c).1 (betaPow512 d).1 % 512) % 512 =
            (f512Add (f512Mul s512 (f512Mul s512 s512)) t512).1 := by
        rw [f512MulRaw_mod_512, f512MulRaw_mod_512, hszw_eq]
      have hw_in := betaMask512_contains ⟨d, zd.val_lt⟩
      simp only [hc_cond, Bool.false_or, hget_lt (show c < 73 from zc.val_lt), hw_eq, hw_in] at h3
      rw [hraw_szw'] at h3
      rw [bne_self_eq_false, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.and_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff,
        bne_eq_false_iff_eq, bne_eq_false_iff_eq, bne_eq_false_iff_eq, bne_eq_false_iff_eq] at h3
      rcases h3 with (((h1 | ha) | hb) | hc) | htrue
      · exact hw_ne_1 h1
      · exact hpow_ne hzd_props.2 ha
      · exact hpow_ne hzb_ne_zd.symm hb
      · exact hpow_ne hzc_ne_zd.symm hc
      · exact Bool.noConfusion htrue
  intro E _ _ β hβ
  rw [(isPermutationEquivalent_bchCode (ZMod 2) hβ hβ₀_prim 5 1).hammingMinDist_eq]
  exact hdist_beta0

/-- **Remark 3 (`s = 3, 1`)**: `d(\mathcal{C}_{(2, 73, 5, 1)}) = 6 ≠ 5` and
`d(\mathcal{C}_{(2, 7, 5, 1)}) = 7 ≠ 5`. -/
theorem remark_family_two_five_one_counterexamples :
    (∀ {E : Type*} [Field E] [Algebra (ZMod 2) E] {β : E}, IsPrimitiveRoot β 73 →
      (bchCode (ZMod 2) 73 β 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 6 ∧
        (bchCode (ZMod 2) 73 β 5 1 : Set (Fin 73 → ZMod 2)).hammingMinDist ≠ 5) ∧
    (∀ {E : Type*} [Field E] [Algebra (ZMod 2) E] {β : E}, IsPrimitiveRoot β 7 →
      (bchCode (ZMod 2) 7 β 5 1 : Set (Fin 7 → ZMod 2)).hammingMinDist = 7 ∧
        (bchCode (ZMod 2) 7 β 5 1 : Set (Fin 7 → ZMod 2)).hammingMinDist ≠ 5) := by
  refine ⟨fun {E} _ _ {β} hβ ↦ ⟨bchCode_seventy_three_five_one_hammingMinDist hβ, by
    rw [bchCode_seventy_three_five_one_hammingMinDist hβ]; decide⟩, fun {E} _ _ {β} hβ ↦ ?_⟩
  have hcode_eq : bchCode (ZMod 2) 7 β 5 1 = bchCode (ZMod 2) 7 β 7 1 := by
    ext c; rw [mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hβ,
      mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hβ]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ h k (by omega)⟩
    by_cases hk4 : k < 4; · exact h k hk4
    · have hsq_zero : ∀ x : E, aeval x (codewordToPoly c) = 0 →
          aeval (x ^ 2) (codewordToPoly c) = 0 := fun x hx ↦ by
        have hsq : aeval x (codewordToPoly c) ^ 2 = 0 := by rw [hx, zero_pow (by decide)]
        rw [aeval_codewordToPoly, sum_sq_char_two] at hsq; rw [aeval_codewordToPoly]
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsq
        have hci : algebraMap (ZMod 2) E (c i) ^ 2 = algebraMap (ZMod 2) E (c i) := by
          rw [← map_pow]; congr 1; generalize c i = b; fin_cases b <;> rfl
        rw [mul_pow, hci]; ring
      have h3 := h 2 (by decide)
      rw [show ((1 + (2 : ℕ) : ℤ) : ZMod 7) = ((3 : ℕ) : ZMod 7) by norm_num,
        pow_val_natCast_eq_pow hβ.pow_eq_one 3] at h3
      have h6 : aeval (β ^ 6) (codewordToPoly c) = 0 := by
        rw [show β ^ 6 = (β ^ 3) ^ 2 by ring]; exact hsq_zero _ h3
      rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
      · rw [show ((1 + (4 : ℕ) : ℤ) : ZMod 7) = ((12 : ℕ) : ZMod 7) by decide,
          pow_val_natCast_eq_pow hβ.pow_eq_one 12, show β ^ 12 = (β ^ 6) ^ 2 by ring]
        exact hsq_zero _ h6
      · rw [show ((1 + (5 : ℕ) : ℤ) : ZMod 7) = ((6 : ℕ) : ZMod 7) by decide,
          pow_val_natCast_eq_pow hβ.pow_eq_one 6]; exact h6
  have hdef7 : bchDefiningSet (Fintype.card (ZMod 2)) 7 7 1 =
      ({1, 2, 3, 4, 5, 6} : Finset (ZMod 7)) := by
    rw [ZMod.card]; ext x
    have h16 : x ∈ ({1, 2, 3, 4, 5, 6} : Finset (ZMod 7)) ↔ x ≠ 0 := by
      rw [← ZMod.natCast_zmod_val x]
      have hlt := x.val_lt
      generalize x.val = k at hlt ⊢
      interval_cases k <;> decide
    rw [h16]; refine ⟨fun h hx0 ↦ ?_, fun hx0 ↦ ?_⟩
    · subst hx0
      rcases mem_bchDefiningSet.mp h with ⟨j, hj, hj0⟩
      rcases ZMod.mem_cyclotomicCoset.mp hj0 with ⟨m, hm⟩
      have hj_ne : (((1 + (j : ℕ) : ℤ) : ZMod 7)) ≠ 0 := by interval_cases j <;> decide
      exact hj_ne ((((ZMod.isUnit_iff_coprime 2 7).mpr (by decide)).pow m).mul_left_eq_zero.mp
        hm.symm)
    · have hpos : 1 ≤ x.val := Nat.pos_of_ne_zero (fun hv ↦ hx0 (ZMod.val_injective 7 hv))
      have hlt : x.val - 1 < 7 - 1 := by have := x.val_lt; omega
      have hmem := mem_bchDefiningSet_of_lt (q := 2) (n := 7) (δ := 7) (1 : ℤ) hlt
      have hcast : ((1 + ((x.val - 1 : ℕ) : ℤ) : ℤ) : ZMod 7) = x := by
        have heq : (1 + ((x.val - 1 : ℕ) : ℤ) : ℤ) = ((x.val : ℕ) : ℤ) := by omega
        rw [heq, Int.cast_natCast, ZMod.natCast_zmod_val]
      rwa [hcast] at hmem
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 7 β 7 1) = 1 := by
    rw [finrank_bchCode (ZMod 2) hβ 7 1, hdef7]; decide
  have hne : bchCode (ZMod 2) 7 β 7 1 ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  have hlb := bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  have hub : (bchCode (ZMod 2) 7 β 7 1 : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 7 := by
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hle := Set.hammingMinDist_le_hammingNorm (bchCode (ZMod 2) 7 β 7 1).zero_mem hv_mem hv0
    rw [hammingNorm] at hle; exact hle.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 7))
  rw [hcode_eq]; exact ⟨le_antisymm hub hlb, by have := le_antisymm hub hlb; omega⟩

end RemarkCounterexamples

end Papers.arxiv_2609_00532
