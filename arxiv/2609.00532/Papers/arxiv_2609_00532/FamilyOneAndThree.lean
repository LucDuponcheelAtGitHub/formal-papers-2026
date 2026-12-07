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

/-!
# Sections III.A and III.C: Binary BCH Codes of Lengths `(2^{2s} + 1)(2^s - 1)` and `(4^s - 1)/3`

Formalizes Sections III.A and III.C of Xiaoqiang Wang, Jiawei He, Boru Yi, and Dabin Zheng,
*Solutions to Three Conjectures and an Open Problem on Binary BCH Codes* (`arXiv:2609.00532v2`),
settling Conjectures 4.8 and 6.9 of Chen–Xie–Ding:

1. **Section III.A (`n = (2^{2s} + 1)(2^s - 1)`)**:
   - `exists_five_roots_family_one` (Lemma 6): constructs five pairwise distinct `n`-th
     roots of unity in `GaloisField 2 (4 * s)` with sum `0` and cube-sum `0` for all `s ≥ 1`,
     splitting into `s % 4 ≠ 2` (order-5 root) and `s % 4 = 2` (root of
     `X^8 + X^7 + X^6 + X^5 + X^4 + X + 1` of order `51`).
   - `bch_family_one_five_one_parameters` (Theorem 7): establishes parameters
     `[n, n - 8 * s, 5]` for `\mathcal{C}_{(2, n, 5, 1)}` when `s ≥ 2`.
   - `example_family_one_s_eq_two` (Example 9: `[51, 35, 5]`) and `example_family_one_s_eq_three`
     (Example 10: `[455, 431, 5]`).
2. **Section III.C (`n = (4^s - 1) / 3`)**:
   - `exists_five_roots_family_three` (Lemma 20): constructs five
     pairwise distinct `n`-th roots of unity in `GaloisField 2 (4 * s)` with sum `0` and
     cube-sum `0` for all `s ≥ 2`, splitting into `Even s` (order-5 root), `s = 3` (root of
     `X^6 + X^4 + X^2 + X + 1` of order `21`), and odd `s ≥ 5` (lifting a weight-5 codeword from
     the primitive BCH code `\mathcal{C}_{(2, 2^s - 1, 5, 1)}`).
   - `bch_family_three_five_one_parameters` (Theorem 21): establishes parameters
     `[n, n - 4 * s, 5]` for `\mathcal{C}_{(2, n, 5, 1)}` when `s ≥ 4`.
   - `remark_family_three_small_s` (Remark 22: `[5, 1, 5]` at `s = 2` and `[21, 12, 5]` at `s = 3`)
     and `example_family_three_s_eq_four` (Example 23: `[85, 69, 5]`).

## Main declarations

* `Papers.arxiv_2609_00532.exists_five_roots_family_one`,
  `Papers.arxiv_2609_00532.bch_family_one_five_one_parameters`,
  `Papers.arxiv_2609_00532.example_family_one_s_eq_two`,
  `Papers.arxiv_2609_00532.example_family_one_s_eq_three`.
* `Papers.arxiv_2609_00532.exists_five_roots_family_three`,
  `Papers.arxiv_2609_00532.bch_family_three_five_one_parameters`,
  `Papers.arxiv_2609_00532.remark_family_three_small_s`,
  `Papers.arxiv_2609_00532.example_family_three_s_eq_four`.

## Source correspondence

* Compiled LaTeX source of `arXiv:2609.00532v2`: Section III.A (Lemma 6, Theorem 7,
  Examples 9–10) and Section III.C (Lemma 20, Theorem 21, Remark 22, Example 23).
-/

@[expose] public section

open Coding Finset Polynomial TauCeti

namespace Papers.arxiv_2609_00532

/-- Local primality instance for `2`. -/
local instance instFactPrimeTwoFamily : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section SharedBridgeHelpers

private lemma exists_root_of_dvd_X_pow_sub_one {d m : ℕ} (hd : 1 ≤ d) (hm : m ∣ 2 ^ d - 1)
    {h : (ZMod 2)[X]} (hdeg : h.degree ≠ 0) (hdvd : h ∣ X ^ m - 1) :
    ∃ θ : GaloisField 2 d,
      Polynomial.eval θ (h.map (algebraMap (ZMod 2) (GaloisField 2 d))) = 0 := by
  let K := GaloisField 2 d
  have hcard : Nat.card K = 2 ^ d := GaloisField.card 2 d (by omega)
  have hsplits_card :
      Polynomial.Splits ((X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) := by
    rw [← hcard]
    exact FiniteField.splits_X_pow_nat_card_sub_X 2
  obtain ⟨q, hq⟩ := hm
  have hm_dvd_X : (X ^ m - 1 : (ZMod 2)[X]) ∣ (X ^ (2 ^ d) - X : (ZMod 2)[X]) := by
    have h1 : (X ^ m - 1 : (ZMod 2)[X]) ∣ (X ^ (m * q) - 1 : (ZMod 2)[X]) := by
      simpa [pow_mul] using sub_dvd_pow_sub_pow (X ^ m : (ZMod 2)[X]) 1 q
    rw [← hq] at h1
    have h2 : (X ^ (2 ^ d - 1) - 1 : (ZMod 2)[X]) ∣ (X ^ (2 ^ d) - X : (ZMod 2)[X]) := by
      refine ⟨X, ?_⟩
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      calc (X ^ (2 ^ d) - X : (ZMod 2)[X])
          = X ^ (2 ^ d - 1 + 1) - X := by rw [Nat.sub_add_cancel hpos]
        _ = (X ^ (2 ^ d - 1) - 1) * X := by ring
    exact dvd_trans h1 h2
  have hh_dvd : h ∣ (X ^ (2 ^ d) - X : (ZMod 2)[X]) := dvd_trans hdvd hm_dvd_X
  have hne : ((X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) ≠ 0 :=
    Polynomial.map_ne_zero (X_pow_sub_X_ne_zero (Nat.one_lt_two_pow (by omega)))
  have hh_splits : (h.map (algebraMap (ZMod 2) K)).Splits :=
    hsplits_card.of_dvd hne (Polynomial.map_dvd (algebraMap (ZMod 2) K) hh_dvd)
  have hh_deg : (h.map (algebraMap (ZMod 2) K)).degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) K).injective]
  exact hh_splits.exists_eval_eq_zero hh_deg

private lemma card_bchDefiningSet_two_five_one_of_aks {n m : ℕ} [NeZero n]
    (hcop : (2 : ℕ).Coprime n) (hord : orderOf (2 : ZMod n) = m)
    (hm_low : 2 ^ (m / 2) < n) (hm_high : n ≤ 2 ^ m - 1)
    (hs3_up : 3 * (2 ^ m - 1) ≤ n * 2 ^ (m / 2)) (hn3 : 3 < n) :
    #(bchDefiningSet (Fintype.card (ZMod 2)) n 5 1) = 2 * m := by
  have hm_low' : 2 ^ (orderOf (2 : ZMod n) / 2) < n := by rwa [hord]
  have hm_high' : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by rwa [hord]
  have hs3_up' : 3 * (2 ^ orderOf (2 : ZMod n) - 1) ≤ n * 2 ^ (orderOf (2 : ZMod n) / 2) := by
    rwa [hord]
  have hs1_up' : 1 * (2 ^ orderOf (2 : ZMod n) - 1) ≤ n * 2 ^ (orderOf (2 : ZMod n) / 2) := by
    omega
  have hcard1 : #(ZMod.cyclotomicCoset n 2 1) = m := by
    have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks (q := 2) (n := n) (s := 1)
      (by decide) hcop hm_low' hm_high' le_rfl hs1_up'
    simpa [hord] using h
  have hcard3 : #(ZMod.cyclotomicCoset n 2 3) = m := by
    have h := ZMod.card_cyclotomicCoset_eq_orderOf_of_aks (q := 2) (n := n) (s := 3)
      (by decide) hcop hm_low' hm_high' (by decide) hs3_up'
    simpa [hord] using h
  have hlead1 : ZMod.IsCosetLeader n 2 1 := by
    simpa using ZMod.isCosetLeader_of_aks (q := 2) (n := n) (s := 1)
      (by decide) hcop hm_low' hm_high' le_rfl hs1_up' (by decide)
  have hlead3 : ZMod.IsCosetLeader n 2 3 := by
    simpa using ZMod.isCosetLeader_of_aks (q := 2) (n := n) (s := 3)
      (by decide) hcop hm_low' hm_high' (by decide) hs3_up' (by decide)
  have hval1 : ((1 : ZMod n)).val = 1 := ZMod.val_one'' (by omega)
  have hval3 : ((3 : ZMod n)).val = 3 := by
    change ((3 : ℕ) : ZMod n).val = 3
    exact ZMod.val_natCast_of_lt hn3
  have h1_ne_3 : (1 : ZMod n) ≠ 3 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hval1, hval3] at hv
    omega
  have hdisj : Disjoint (ZMod.cyclotomicCoset n 2 1) (ZMod.cyclotomicCoset n 2 3) := by
    rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop (1 : ZMod n) 3 with heq | hd
    · exfalso
      have h13 : ZMod.cosetLeader n 2 1 = ZMod.cosetLeader n 2 3 := by
        apply ZMod.val_injective
        simp only [ZMod.val_cosetLeader, heq]
      rw [← hlead1.eq_cosetLeader, ← hlead3.eq_cosetLeader] at h13
      exact h1_ne_3 h13
    · exact hd
  rw [ZMod.card, bchDefiningSet_two_five_one hcop, Finset.card_union_of_disjoint hdisj,
    hcard1, hcard3]
  ring

private lemma hammingMinDist_bchCode_five_one_le_five_of_galoisField {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n d : ℕ} [NeZero n] (hd : 1 ≤ d) {β : E} (hβ : IsPrimitiveRoot β n)
    (hroots : ∃ x y z u v : GaloisField 2 d,
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0) :
    (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 := by
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ := exists_extension_hom_galoisField_two (E := E) (d := d) hd
  obtain ⟨x₀, y₀, z₀, u₀, v₀, hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv,
    hx, hy, hz, hu, hv, hsum1, hsum3⟩ := hroots
  have hmap_ne : ∀ {a b : GaloisField 2 d}, a ≠ b → f a ≠ f b :=
    fun hab h ↦ hab (f.injective h)
  have hmap_pow : ∀ a : GaloisField 2 d, a ^ n = 1 → (f a) ^ n = 1 :=
    fun a ha ↦ by rw [← map_pow, ha, map_one]
  have hmap_sum1 : f x₀ + f y₀ + f z₀ + f u₀ + f v₀ = 0 := by
    calc f x₀ + f y₀ + f z₀ + f u₀ + f v₀ = f (x₀ + y₀ + z₀ + u₀ + v₀) := by simp [map_add]
      _ = 0 := by rw [hsum1, map_zero]
  have hmap_sum3 : (f x₀) ^ 3 + (f y₀) ^ 3 + (f z₀) ^ 3 + (f u₀) ^ 3 + (f v₀) ^ 3 = 0 := by
    calc (f x₀) ^ 3 + (f y₀) ^ 3 + (f z₀) ^ 3 + (f u₀) ^ 3 + (f v₀) ^ 3
        = f (x₀ ^ 3 + y₀ ^ 3 + z₀ ^ 3 + u₀ ^ 3 + v₀ ^ 3) := by simp [map_add, map_pow]
      _ = 0 := by rw [hsum3, map_zero]
  have hub_L : (bchCode (ZMod 2) n (algebraMap E L β) 5 1 :
      Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 :=
    hammingMinDist_bchCode_five_one_le_five_of_roots
      (hβ.map_of_injective (algebraMap E L).injective)
      (hmap_ne hxy) (hmap_ne hxz) (hmap_ne hxu) (hmap_ne hxv)
      (hmap_ne hyz) (hmap_ne hyu) (hmap_ne hyv)
      (hmap_ne hzu) (hmap_ne hzv) (hmap_ne huv)
      (hmap_pow x₀ hx) (hmap_pow y₀ hy) (hmap_pow z₀ hz) (hmap_pow u₀ hu) (hmap_pow v₀ hv)
      hmap_sum1 hmap_sum3
  rwa [bchCode_map_algebraMap_eq] at hub_L

end SharedBridgeHelpers

section FamilyOne

private lemma family_one_dvd_two_pow_four_mul_sub_one (s : ℕ) :
    (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∣ 2 ^ (4 * s) - 1 := by
  refine ⟨2 ^ s + 1, ?_⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have h2 : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow (4 * s) 2 (by decide)
  zify [h1, h2]
  have hp2 : ((2 : ℤ) ^ (2 * s)) = ((2 : ℤ) ^ s) ^ 2 := by rw [← pow_mul]; ring_nf
  have hp4 : ((2 : ℤ) ^ (4 * s)) = ((2 : ℤ) ^ s) ^ 4 := by rw [← pow_mul]; ring_nf
  rw [hp2, hp4]
  ring

private lemma five_dvd_family_one_of_mod_four_ne_two {s : ℕ} (hs4 : s % 4 ≠ 2) :
    5 ∣ (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  have hcases : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h3
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    refine dvd_mul_of_dvd_right ?_ _
    have hpow : 2 ^ (4 * k) % 5 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    have h1 : 1 ≤ 2 ^ (4 * k) := Nat.one_le_pow _ 2 (by decide)
    omega
  · obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    subst hk
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : 2 ^ (2 * (2 * k + 1)) % 5 = 4 := by
      have heq : 2 * (2 * k + 1) = 4 * k + 2 := by ring
      rw [heq, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
    omega
  · obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    subst hk
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : 2 ^ (2 * (2 * k + 1)) % 5 = 4 := by
      have heq : 2 * (2 * k + 1) = 4 * k + 2 := by ring
      rw [heq, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
    omega

private lemma fiftyOne_dvd_family_one_of_mod_four_eq_two {s : ℕ} (hs4 : s % 4 = 2) :
    51 ∣ (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, s = 4 * m + 2 := ⟨s / 4, by omega⟩
  subst hm
  have h3 : 3 ∣ 2 ^ (4 * m + 2) - 1 := by
    have hpow : 2 ^ (4 * m + 2) % 3 = 1 := by
      have heq : 4 * m + 2 = 2 * (2 * m + 1) := by ring
      rw [heq, pow_mul, Nat.pow_mod]
      norm_num
    have h1 : 1 ≤ 2 ^ (4 * m + 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  have h17 : 17 ∣ 2 ^ (2 * (4 * m + 2)) + 1 := by
    have hpow : 2 ^ (2 * (4 * m + 2)) % 17 = 16 := by
      have heq : 2 * (4 * m + 2) = 8 * m + 4 := by ring
      rw [heq, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
      norm_num
    omega
  exact Nat.mul_dvd_mul h17 h3

private lemma family_one_poly_51_identities :
    let h : (ZMod 2)[X] := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1
    (h ∣ X ^ 51 - 1) ∧
    (∃ u3 v3 : (ZMod 2)[X], u3 * h + v3 * (X ^ 3 - 1) = 1) ∧
    (∃ u17 v17 : (ZMod 2)[X], u17 * h + v17 * (X ^ 17 - 1) = 1) ∧
    (h ∣ 1 + X ^ 3 + X ^ 21 + X ^ 33 + X ^ 44) ∧
    (h ∣ 1 + X ^ 9 + X ^ 12 + X ^ 48 + X ^ 30) := by
  dsimp only
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (map_ofNat C 2).symm
      _ = C 0 := by rw [show (2 : ZMod 2) = 0 by decide]
      _ = 0 := map_zero C
  have h3 : (3 : (ZMod 2)[X]) = 1 := by linear_combination h2
  have h4 : (4 : (ZMod 2)[X]) = 0 := by linear_combination 2 * h2
  have h5 : (5 : (ZMod 2)[X]) = 1 := by linear_combination 2 * h2
  have h6 : (6 : (ZMod 2)[X]) = 0 := by linear_combination 3 * h2
  have hm1 : (-1 : (ZMod 2)[X]) = 1 := by linear_combination -h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨X ^ 43 + X ^ 42 + X ^ 38 + X ^ 37 + X ^ 36 + X ^ 35 + X ^ 34 + X ^ 32 + X ^ 29 +
      X ^ 27 + X ^ 26 + X ^ 24 + X ^ 23 + X ^ 21 + X ^ 15 + X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 +
      X ^ 6 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    ring_nf
    simp [h2, h4, h6, hm1]
  · refine ⟨X ^ 2, X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + 1, ?_⟩
    ring_nf
    simp [h2, hm1]
  · refine ⟨X ^ 15 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4,
      X ^ 6 + X ^ 5 + X ^ 4 + 1, ?_⟩
    ring_nf
    simp [h2, h4, hm1]
  · refine ⟨X ^ 36 + X ^ 35 + X ^ 31 + X ^ 30 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 24 + X ^ 22 +
      X ^ 18 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1,
      ?_⟩
    ring_nf
    simp [h2, h3, h4, h6]
  · refine ⟨X ^ 40 + X ^ 39 + X ^ 35 + X ^ 34 + X ^ 33 + X ^ 32 + X ^ 31 + X ^ 29 + X ^ 26 +
      X ^ 24 + X ^ 23 + X ^ 22 + X ^ 20 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 +
      X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    ring_nf
    simp [h2, h4, h5, h6]

/-- **Lemma 6** (Section III.A): for `s ≥ 1` and
`n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)`, there exist five pairwise distinct elements
`x, y, z, u, v : GaloisField 2 (4 * s)` satisfying `x + y + z + u + v = 0`,
`x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0`, and `x ^ n = y ^ n = z ^ n = u ^ n = v ^ n = 1`. -/
theorem exists_five_roots_family_one {s n : ℕ} (hs : 1 ≤ s)
    (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)) :
    ∃ x y z u v : GaloisField 2 (4 * s),
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  subst hn
  have hn_dvd : (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∣ 2 ^ (4 * s) - 1 :=
    family_one_dvd_two_pow_four_mul_sub_one s
  by_cases hs4 : s % 4 = 2
  · have h51n : 51 ∣ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
      fiftyOne_dvd_family_one_of_mod_four_eq_two hs4
    have h51_pow : 51 ∣ 2 ^ (4 * s) - 1 := dvd_trans h51n hn_dvd
    let h : (ZMod 2)[X] := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1
    obtain ⟨hh51, ⟨u3, v3, hbez3⟩, ⟨u17, v17, hbez17⟩, hhf1, hhf3⟩ :=
      family_one_poly_51_identities
    have hh_deg : h.degree ≠ 0 := by
      have hnat : h.natDegree = 8 := by dsimp [h]; compute_degree!
      exact Polynomial.degree_ne_of_natDegree_ne (by rw [hnat]; decide)
    obtain ⟨θ, hθ_root⟩ := exists_root_of_dvd_X_pow_sub_one (d := 4 * s) (m := 51)
      (by omega) h51_pow hh_deg hh51
    have haev_h : aeval θ h = 0 := by rwa [aeval_def, ← Polynomial.eval_map]
    have hθ51 : θ ^ 51 = 1 := by
      obtain ⟨q, hq⟩ := hh51
      have hev := congrArg (aeval θ) hq
      rw [map_sub, map_pow, aeval_X, map_one, map_mul, haev_h, zero_mul] at hev
      exact sub_eq_zero.mp hev
    have hd51 : orderOf θ ∣ 51 := orderOf_dvd_of_pow_eq_one hθ51
    have hord_pos : 0 < orderOf θ :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨51, by decide, hθ51⟩).orderOf_pos
    have hord_le : orderOf θ ≤ 51 := Nat.le_of_dvd (by decide) hd51
    have hord51 : orderOf θ = 51 := by
      have hne3 : θ ^ 3 ≠ 1 := by
        intro h3
        have hev := congrArg (aeval θ) hbez3
        rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_X, map_one,
          haev_h, h3, sub_self, mul_zero, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      have hne17 : θ ^ 17 ≠ 1 := by
        intro h17
        have hev := congrArg (aeval θ) hbez17
        rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_X, map_one,
          haev_h, h17, sub_self, mul_zero, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      have hord_pow : θ ^ orderOf θ = 1 := pow_orderOf_eq_one θ
      interval_cases h_ord : orderOf θ
      all_goals try omega
      · exact absurd (by
          calc θ ^ 3 = (θ ^ 1) ^ 3 := by ring
            _ = 1 := by rw [hord_pow, one_pow]) hne3
      · exact absurd hord_pow hne3
      · exact absurd hord_pow hne17
    have hprim : IsPrimitiveRoot θ 51 := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hθ51, fun l hl ↦ ?_⟩
      rw [← hord51]
      exact orderOf_dvd_of_pow_eq_one hl
    have hinj : ∀ a b : ℕ, a < 51 → b < 51 → θ ^ a = θ ^ b → a = b :=
      fun a b ha hb heq ↦ hprim.pow_inj ha hb heq
    have hpow_n : ∀ k : ℕ, (θ ^ k) ^ ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) = 1 := by
      intro k
      obtain ⟨q, hq⟩ := h51n
      rw [hq]
      calc (θ ^ k) ^ (51 * q) = (θ ^ 51) ^ (k * q) := by ring
        _ = 1 := by rw [hθ51, one_pow]
    have hsum1 : 1 + θ ^ 3 + θ ^ 21 + θ ^ 33 + θ ^ 44 = 0 := by
      obtain ⟨q, hq⟩ := hhf1
      have hev := congrArg (aeval θ) hq
      rw [map_mul] at hev
      have hz : aeval θ (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) = 0 := haev_h
      rw [hz, zero_mul] at hev
      simpa only [map_add, map_pow, map_one, aeval_X] using hev
    have hsum3 : 1 ^ 3 + (θ ^ 3) ^ 3 + (θ ^ 21) ^ 3 + (θ ^ 33) ^ 3 + (θ ^ 44) ^ 3 = 0 := by
      obtain ⟨q, hq⟩ := hhf3
      have hev := congrArg (aeval θ) hq
      rw [map_mul] at hev
      have hz : aeval θ (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) = 0 := haev_h
      rw [hz, zero_mul] at hev
      simp only [map_add, map_pow, map_one, aeval_X] at hev
      have h9 : (θ ^ 3) ^ 3 = θ ^ 9 := by ring
      have h63 : (θ ^ 21) ^ 3 = θ ^ 12 := by
        calc (θ ^ 21) ^ 3 = (θ ^ 51) * θ ^ 12 := by ring
          _ = θ ^ 12 := by rw [hθ51, one_mul]
      have h99 : (θ ^ 33) ^ 3 = θ ^ 48 := by
        calc (θ ^ 33) ^ 3 = (θ ^ 51) * θ ^ 48 := by ring
          _ = θ ^ 48 := by rw [hθ51, one_mul]
      have h132 : (θ ^ 44) ^ 3 = θ ^ 30 := by
        calc (θ ^ 44) ^ 3 = (θ ^ 51) ^ 2 * θ ^ 30 := by ring
          _ = θ ^ 30 := by rw [hθ51, one_pow, one_mul]
      rw [one_pow, h9, h63, h99, h132]
      exact hev
    refine ⟨1, θ ^ 3, θ ^ 21, θ ^ 33, θ ^ 44,
      fun h ↦ by have := hinj 0 3 (by decide) (by decide) (by simpa using h); omega,
      fun h ↦ by have := hinj 0 21 (by decide) (by decide) (by simpa using h); omega,
      fun h ↦ by have := hinj 0 33 (by decide) (by decide) (by simpa using h); omega,
      fun h ↦ by have := hinj 0 44 (by decide) (by decide) (by simpa using h); omega,
      fun h ↦ by have := hinj 3 21 (by decide) (by decide) h; omega,
      fun h ↦ by have := hinj 3 33 (by decide) (by decide) h; omega,
      fun h ↦ by have := hinj 3 44 (by decide) (by decide) h; omega,
      fun h ↦ by have := hinj 21 33 (by decide) (by decide) h; omega,
      fun h ↦ by have := hinj 21 44 (by decide) (by decide) h; omega,
      fun h ↦ by have := hinj 33 44 (by decide) (by decide) h; omega,
      one_pow _, hpow_n 3, hpow_n 21, hpow_n 33, hpow_n 44, hsum1, hsum3⟩
  · have h5n : 5 ∣ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
      five_dvd_family_one_of_mod_four_ne_two hs4
    have h5_pow : 5 ∣ 2 ^ (4 * s) - 1 := dvd_trans h5n hn_dvd
    obtain ⟨ω, hω⟩ :=
      exists_orderOf_eq_of_dvd_two_pow_sub_one (d := 4 * s) (m := 5) (by omega) h5_pow
    exact exists_five_roots_of_order_five h5n hω

private lemma orderOf_two_family_one {s n : ℕ} (hs : 2 ≤ s)
    (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)) :
    orderOf (2 : ZMod n) = 4 * s := by
  have hn_dvd : n ∣ 2 ^ (4 * s) - 1 := by
    rw [hn]
    exact family_one_dvd_two_pow_four_mul_sub_one s
  have h2pow : (2 : ZMod n) ^ (4 * s) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hn_dvd
    have h1 : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow (4 * s) 2 (by decide)
    push_cast [h1] at hn_dvd
    exact sub_eq_zero.mp hn_dvd
  have hdvd : orderOf (2 : ZMod n) ∣ 4 * s := orderOf_dvd_of_pow_eq_one h2pow
  have hle : orderOf (2 : ZMod n) ≤ 4 * s := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < 4 * s := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp at hq; omega
    · simp at hq; omega
    · omega
  have hd_le_2s : orderOf (2 : ZMod n) ≤ 2 * s := by
    have : orderOf (2 : ZMod n) * 2 ≤ orderOf (2 : ZMod n) * q :=
      Nat.mul_le_mul_left _ hq2
    omega
  have hd_pos : 0 < orderOf (2 : ZMod n) := by
    have hcop : (2 : ℕ).Coprime n := by
      rw [Nat.coprime_two_left, hn, Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have he1 : 2 ^ s % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have he2 : 2 ^ (2 * s) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      omega
    change 0 < orderOf ((2 : ℕ) : ZMod n)
    rw [← ZMod.coe_unitOfCoprime 2 hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime 2 hcop)).orderOf_pos
  have hn_dvd_d : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ 2 ^ orderOf (2 : ZMod n) := Nat.one_le_pow _ 2 (by decide)
    push_cast [h1]
    rw [pow_orderOf_eq_one, sub_self]
  have hd_pow_pos : 0 < 2 ^ orderOf (2 : ZMod n) - 1 := by
    have : 2 ≤ 2 ^ orderOf (2 : ZMod n) := by
      have : 2 ^ 1 ≤ 2 ^ orderOf (2 : ZMod n) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    omega
  have hn_le_2s : n ≤ 2 ^ (2 * s) - 1 := by
    have h1 := Nat.le_of_dvd hd_pow_pos hn_dvd_d
    have h2 : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ (2 * s) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hd_le_2s
    omega
  have h2s_ge4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h2s_sub : 3 ≤ 2 ^ s - 1 := by omega
  have h2_2s_ge16 : 16 ≤ 2 ^ (2 * s) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2 * s)
  have hmul_sub : (2 ^ (2 * s) + 1) * 3 ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
    Nat.mul_le_mul_left _ h2s_sub
  rw [hn] at hn_le_2s
  omega

private lemma eight_mul_lt_family_one {s : ℕ} (hs : 2 ≤ s) :
    8 * s < (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  have hpow : 8 * s ≤ 2 ^ (2 * s) := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have hstep : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
          ring
        rw [hstep]
        omega
  have h2s_ge4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h2s_sub : 3 ≤ 2 ^ s - 1 := by omega
  have hmul_sub : (2 ^ (2 * s) + 1) * 3 ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
    Nat.mul_le_mul_left _ h2s_sub
  omega

/-- **Theorem 7** (Section III.A): for `s ≥ 2` and
`n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)`, the binary narrow-sense BCH code
`bchCode (ZMod 2) n β 5 1` has parameters `[n, n - 8 * s, 5]`. -/
theorem bch_family_one_five_one_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 2 ≤ s) (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1))
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 8 * s ∧
      (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  have hcop : (2 : ℕ).Coprime n := by
    rw [Nat.coprime_two_left, hn, Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have he1 : 2 ^ s % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have he2 : 2 ^ (2 * s) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega
  have hord : orderOf (2 : ZMod n) = 4 * s := orderOf_two_family_one hs hn
  have h2s_ge4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h2s_sub : 3 ≤ 2 ^ s - 1 := by omega
  have hmul_sub : (2 ^ (2 * s) + 1) * 3 ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
    Nat.mul_le_mul_left _ h2s_sub
  have h2_2s_ge16 : 16 ≤ 2 ^ (2 * s) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2 * s)
  have hm_half : 4 * s / 2 = 2 * s := by omega
  have hm_low : 2 ^ (4 * s / 2) < n := by
    rw [hm_half, hn]
    omega
  have hm_high : n ≤ 2 ^ (4 * s) - 1 := by
    have hdvd : n ∣ 2 ^ (4 * s) - 1 := hn ▸ family_one_dvd_two_pow_four_mul_sub_one s
    have hpos : 0 < 2 ^ (4 * s) - 1 := by
      have : 2 ≤ 2 ^ (4 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 4 * s)
      omega
    exact Nat.le_of_dvd hpos hdvd
  have hs3_up : 3 * (2 ^ (4 * s) - 1) ≤ n * 2 ^ (4 * s / 2) := by
    rw [hm_half, hn]
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have h2 : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow (4 * s) 2 (by decide)
    zify [h1, h2]
    have hp2 : ((2 : ℤ) ^ (2 * s)) = ((2 : ℤ) ^ s) ^ 2 := by rw [← pow_mul]; ring_nf
    have hp4 : ((2 : ℤ) ^ (4 * s)) = ((2 : ℤ) ^ s) ^ 4 := by rw [← pow_mul]; ring_nf
    have ht : (4 : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast h2s_ge4
    rw [hp2, hp4]
    nlinarith [sq_nonneg ((2 : ℤ) ^ s), sq_nonneg ((2 : ℤ) ^ s - 4)]
  have hn3 : 3 < n := by
    rw [hn]
    omega
  have hdef_card : #(bchDefiningSet (Fintype.card (ZMod 2)) n 5 1) = 8 * s := by
    have h := card_bchDefiningSet_two_five_one_of_aks hcop hord hm_low hm_high hs3_up hn3
    omega
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 8 * s := by
    rw [finrank_bchCode (ZMod 2) hβ 5 1, hdef_card]
  have hlt_n : 8 * s < n := hn ▸ eight_mul_lt_family_one hs
  have hne : bchCode (ZMod 2) n β 5 1 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hlb : 5 ≤ (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist :=
    bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  have hub : (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 :=
    hammingMinDist_bchCode_five_one_le_five_of_galoisField (d := 4 * s) (by omega) hβ
      (exists_five_roots_family_one (by omega) hn)
  exact ⟨hdim, le_antisymm hub hlb⟩

/-- **Example 9** (Section III.A): for `s = 2` (`n = 51`), `bchCode (ZMod 2) 51 β 5 1` has
parameters `[51, 35, 5]`. -/
theorem example_family_one_s_eq_two {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 51) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 51 β 5 1) = 35 ∧
      (bchCode (ZMod 2) 51 β 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 5 := by
  have h := bch_family_one_five_one_parameters (s := 2) (n := 51) (by decide) (by decide) hβ
  simpa using h

/-- **Example 10** (Section III.A): for `s = 3` (`n = 455`), `bchCode (ZMod 2) 455 β 5 1` has
parameters `[455, 431, 5]`. -/
theorem example_family_one_s_eq_three {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 455) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 455 β 5 1) = 431 ∧
      (bchCode (ZMod 2) 455 β 5 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 5 := by
  have h := bch_family_one_five_one_parameters (s := 3) (n := 455) (by decide) (by decide) hβ
  simpa using h

end FamilyOne

section FamilyThree

private lemma three_dvd_four_pow_sub_one (s : ℕ) : 3 ∣ 4 ^ s - 1 := by
  have hmod : 4 ^ s % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  omega

private lemma three_mul_family_three (s : ℕ) : 3 * ((4 ^ s - 1) / 3) = 4 ^ s - 1 :=
  Nat.mul_div_cancel' (three_dvd_four_pow_sub_one s)

private lemma family_three_dvd_two_pow_two_mul_sub_one (s : ℕ) :
    (4 ^ s - 1) / 3 ∣ 2 ^ (2 * s) - 1 := by
  refine ⟨3, ?_⟩
  have h4 : 4 ^ s = 2 ^ (2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [mul_comm ((4 ^ s - 1) / 3) 3, three_mul_family_three, h4]

private lemma family_three_dvd_two_pow_four_mul_sub_one (s : ℕ) :
    (4 ^ s - 1) / 3 ∣ 2 ^ (4 * s) - 1 := by
  refine dvd_trans (family_three_dvd_two_pow_two_mul_sub_one s) ⟨2 ^ (2 * s) + 1, ?_⟩
  have h1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by decide)
  have h2 : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow (4 * s) 2 (by decide)
  zify [h1, h2]
  have hp4 : ((2 : ℤ) ^ (4 * s)) = ((2 : ℤ) ^ (2 * s)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [hp4]
  ring

private lemma five_dvd_family_three_of_even {s : ℕ} (heven : Even s) :
    5 ∣ (4 ^ s - 1) / 3 := by
  obtain ⟨k, rfl⟩ := heven
  have hmod : 4 ^ (k + k) % 15 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have h1 : 1 ≤ 4 ^ (k + k) := Nat.one_le_pow _ 4 (by decide)
  have h15 : 15 ∣ 4 ^ (k + k) - 1 := by omega
  rw [← three_mul_family_three (k + k)] at h15
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h15

private lemma two_pow_sub_one_dvd_family_three_of_odd {s : ℕ} (hodd : Odd s) :
    2 ^ s - 1 ∣ (4 ^ s - 1) / 3 := by
  obtain ⟨k, rfl⟩ := hodd
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod]
    norm_num
  obtain ⟨q, hq⟩ : 3 ∣ 2 ^ (2 * k + 1) + 1 := by omega
  refine ⟨q, ?_⟩
  have h3_eq : 3 * ((4 ^ (2 * k + 1) - 1) / 3) = 3 * ((2 ^ (2 * k + 1) - 1) * q) := by
    rw [three_mul_family_three]
    have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by decide)
    have h4 : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ 4 (by decide)
    zify [h1, h4] at hq ⊢
    have hp4 : ((4 : ℤ) ^ (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
      rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_mul]
      ring_nf
    rw [hp4]
    linear_combination ((2 : ℤ) ^ (2 * k + 1) - 1) * hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3_eq

private lemma family_three_poly_21_identities :
    let h : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 2 + X + 1
    (h ∣ X ^ 21 - 1) ∧
    (∃ u3 v3 : (ZMod 2)[X], u3 * h + v3 * (X ^ 3 - 1) = 1) ∧
    (∃ u7 v7 : (ZMod 2)[X], u7 * h + v7 * (X ^ 7 - 1) = 1) := by
  dsimp only
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (map_ofNat C 2).symm
      _ = C 0 := by rw [show (2 : ZMod 2) = 0 by decide]
      _ = 0 := map_zero C
  have h4 : (4 : (ZMod 2)[X]) = 0 := by linear_combination 2 * h2
  have hm1 : (-1 : (ZMod 2)[X]) = 1 := by linear_combination -h2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨X ^ 15 + X ^ 13 + X ^ 10 + X ^ 7 + X ^ 6 + X ^ 3 + X + 1, ?_⟩
    ring_nf
    simp [h2, h4, hm1]
  · refine ⟨X, X ^ 4 + X ^ 2 + X + 1, ?_⟩
    ring_nf
    simp [h2, hm1]
  · refine ⟨X ^ 6 + X ^ 3 + 1, X ^ 5 + X ^ 3 + X ^ 2 + X, ?_⟩
    ring_nf
    simp [h2]

private lemma one_add_two_mul_lt_two_pow_five {s : ℕ} (hs : 5 ≤ s) : 1 + 2 * s < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ']
      omega

private lemma exists_five_roots_family_three_odd_ge_five {s : ℕ} (hs5 : 5 ≤ s) (hodd : Odd s) :
    ∃ x y z u v : GaloisField 2 (4 * s),
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ ((4 ^ s - 1) / 3) = 1 ∧ y ^ ((4 ^ s - 1) / 3) = 1 ∧
      z ^ ((4 ^ s - 1) / 3) = 1 ∧ u ^ ((4 ^ s - 1) / 3) = 1 ∧
      v ^ ((4 ^ s - 1) / 3) = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  classical
  have hlt_pow : 1 + 2 * s < 2 ^ s := one_add_two_mul_lt_two_pow_five hs5
  let K₀ := GaloisField 2 s
  have hsub_pos : 0 < 2 ^ s - 1 := by
    have : 32 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs5
    omega
  have : NeZero (2 ^ s - 1) := ⟨by omega⟩
  obtain ⟨α, hα_ord⟩ :=
    exists_orderOf_eq_of_dvd_two_pow_sub_one (d := s) (m := 2 ^ s - 1) (by omega) dvd_rfl
  have hα : IsPrimitiveRoot α (2 ^ s - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← hα_ord]; exact pow_orderOf_eq_one α, fun l hl ↦ ?_⟩
    rw [← hα_ord]
    exact orderOf_dvd_of_pow_eq_one hl
  obtain ⟨_, hdim, hdist⟩ := primitive_bch_five_one_parameters (E := K₀) (m := s) (by omega) hα
  have hne : bchCode (ZMod 2) (2 ^ s - 1) α 5 1 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hne' : (bchCode (ZMod 2) (2 ^ s - 1) α 5 1).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc_mem, hc_ne0, hc_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne'
  rw [Submodule.mem_toAddSubgroup] at hc_mem
  change hammingNorm c =
    (bchCode (ZMod 2) (2 ^ s - 1) α 5 1 : Set (Fin (2 ^ s - 1) → ZMod 2)).hammingMinDist
    at hc_norm
  rw [hdist] at hc_norm
  let S : Finset (Fin (2 ^ s - 1)) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS_card : S.card = 5 := hc_norm
  let e : Fin 5 ≃ S := (Finset.equivFinOfCardEq hS_card).symm
  let i₁ : Fin (2 ^ s - 1) := (e 0).1
  let i₂ : Fin (2 ^ s - 1) := (e 1).1
  let i₃ : Fin (2 ^ s - 1) := (e 2).1
  let i₄ : Fin (2 ^ s - 1) := (e 3).1
  let i₅ : Fin (2 ^ s - 1) := (e 4).1
  have hi_inj : ∀ a b : Fin 5, a ≠ b → (e a).1 ≠ (e b).1 := fun a b hab h ↦
    hab (e.injective (Subtype.ext h))
  have hc_one : ∀ i ∈ S, c i = 1 := by
    intro i hi
    have hne0 : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hci : c i = 0 ∨ c i = 1 := by
      match c i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hci with h0 | h1
    · exact absurd h0 hne0
    · exact h1
  have haeval_sum : ∀ w : K₀, aeval w (codewordToPoly c) =
      w ^ i₁.val + w ^ i₂.val + w ^ i₃.val + w ^ i₄.val + w ^ i₅.val := by
    intro w
    rw [aeval_codewordToPoly]
    have hfilt : ∑ j : Fin (2 ^ s - 1), algebraMap (ZMod 2) K₀ (c j) * w ^ (j : ℕ) =
        ∑ j ∈ S, w ^ (j : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : c j ≠ 0
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        simp [hc_one j hjS]
      · push Not at hj
        simp [hj]
    rw [hfilt, ← Finset.sum_coe_sort S (fun j ↦ w ^ (j : ℕ)),
      ← Equiv.sum_comp e (fun x : S ↦ w ^ (x.1 : ℕ)), Fin.sum_univ_five]
  rw [mem_bchCode_iff_forall_range_aeval_eq_zero (ZMod 2) hα] at hc_mem
  have h1_zero : α ^ i₁.val + α ^ i₂.val + α ^ i₃.val + α ^ i₄.val + α ^ i₅.val = 0 := by
    have hz := hc_mem 0 (by decide)
    have hval1 : ((1 + (0 : ℕ) : ℤ) : ZMod (2 ^ s - 1)).val = 1 := by
      rw [show ((1 + (0 : ℕ) : ℤ) : ZMod (2 ^ s - 1)) = 1 by norm_num]
      exact ZMod.val_one'' (by omega)
    rw [hval1, pow_one, haeval_sum] at hz
    exact hz
  have h3_zero : (α ^ i₁.val) ^ 3 + (α ^ i₂.val) ^ 3 + (α ^ i₃.val) ^ 3 +
      (α ^ i₄.val) ^ 3 + (α ^ i₅.val) ^ 3 = 0 := by
    have hz := hc_mem 2 (by decide)
    have hval3 : ((1 + (2 : ℕ) : ℤ) : ZMod (2 ^ s - 1)).val = 3 := by
      rw [show ((1 + (2 : ℕ) : ℤ) : ZMod (2 ^ s - 1)) = ((3 : ℕ) : ZMod (2 ^ s - 1)) by norm_num]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval3, haeval_sum] at hz
    simpa only [← pow_mul, mul_comm 3] using hz
  have hdvd_finrank : Module.finrank (ZMod 2) K₀ ∣
      Module.finrank (ZMod 2) (GaloisField 2 (4 * s)) := by
    rw [GaloisField.finrank 2 (n := s) (by omega),
      GaloisField.finrank 2 (n := 4 * s) (by omega)]
    exact dvd_mul_left s 4
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_finrank
  have hpow_n : ∀ i : Fin (2 ^ s - 1), (φ (α ^ i.val)) ^ ((4 ^ s - 1) / 3) = 1 := by
    intro i
    obtain ⟨q, hq⟩ := two_pow_sub_one_dvd_family_three_of_odd hodd
    rw [← map_pow, hq]
    have hα_pow : (α ^ i.val) ^ ((2 ^ s - 1) * q) = 1 := by
      calc (α ^ i.val) ^ ((2 ^ s - 1) * q)
          = (α ^ (2 ^ s - 1)) ^ (i.val * q) := by ring
        _ = 1 := by rw [hα.pow_eq_one, one_pow]
    rw [hα_pow, map_one]
  have hne_φ : ∀ a b : Fin 5, a ≠ b → φ (α ^ (e a).1.val) ≠ φ (α ^ (e b).1.val) := by
    intro a b hab heq
    have hpow_eq := φ.injective heq
    have hval_eq := hα.pow_inj (e a).1.isLt (e b).1.isLt hpow_eq
    exact hi_inj a b hab (Fin.ext hval_eq)
  refine ⟨φ (α ^ i₁.val), φ (α ^ i₂.val), φ (α ^ i₃.val), φ (α ^ i₄.val), φ (α ^ i₅.val),
    hne_φ 0 1 (by decide), hne_φ 0 2 (by decide), hne_φ 0 3 (by decide), hne_φ 0 4 (by decide),
    hne_φ 1 2 (by decide), hne_φ 1 3 (by decide), hne_φ 1 4 (by decide),
    hne_φ 2 3 (by decide), hne_φ 2 4 (by decide), hne_φ 3 4 (by decide),
    hpow_n i₁, hpow_n i₂, hpow_n i₃, hpow_n i₄, hpow_n i₅, ?_, ?_⟩
  · calc φ (α ^ i₁.val) + φ (α ^ i₂.val) + φ (α ^ i₃.val) + φ (α ^ i₄.val) + φ (α ^ i₅.val)
        = φ (α ^ i₁.val + α ^ i₂.val + α ^ i₃.val + α ^ i₄.val + α ^ i₅.val) := by
            simp [map_add]
      _ = 0 := by rw [h1_zero, map_zero]
  · calc (φ (α ^ i₁.val)) ^ 3 + (φ (α ^ i₂.val)) ^ 3 + (φ (α ^ i₃.val)) ^ 3 +
          (φ (α ^ i₄.val)) ^ 3 + (φ (α ^ i₅.val)) ^ 3
        = φ ((α ^ i₁.val) ^ 3 + (α ^ i₂.val) ^ 3 + (α ^ i₃.val) ^ 3 +
            (α ^ i₄.val) ^ 3 + (α ^ i₅.val) ^ 3) := by
            simp [map_add, map_pow]
      _ = 0 := by rw [h3_zero, map_zero]

/-- **Lemma 20** (Section III.C): for `s ≥ 2` and
`n = (4 ^ s - 1) / 3`, there exist five pairwise distinct elements
`x, y, z, u, v : GaloisField 2 (4 * s)` satisfying `x + y + z + u + v = 0`,
`x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0`, and `x ^ n = y ^ n = z ^ n = u ^ n = v ^ n = 1`. -/
theorem exists_five_roots_family_three {s n : ℕ} (hs : 2 ≤ s) (hn : n = (4 ^ s - 1) / 3) :
    ∃ x y z u v : GaloisField 2 (4 * s),
      x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧
      y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
      z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      x ^ n = 1 ∧ y ^ n = 1 ∧ z ^ n = 1 ∧ u ^ n = 1 ∧ v ^ n = 1 ∧
      x + y + z + u + v = 0 ∧
      x ^ 3 + y ^ 3 + z ^ 3 + u ^ 3 + v ^ 3 = 0 := by
  subst hn
  have hn_dvd : (4 ^ s - 1) / 3 ∣ 2 ^ (4 * s) - 1 :=
    family_three_dvd_two_pow_four_mul_sub_one s
  rcases Nat.even_or_odd s with heven | hodd
  · have h5n : 5 ∣ (4 ^ s - 1) / 3 := five_dvd_family_three_of_even heven
    have h5_pow : 5 ∣ 2 ^ (4 * s) - 1 := dvd_trans h5n hn_dvd
    obtain ⟨ω, hω⟩ :=
      exists_orderOf_eq_of_dvd_two_pow_sub_one (d := 4 * s) (m := 5) (by omega) h5_pow
    exact exists_five_roots_of_order_five h5n hω
  · by_cases hs3 : s = 3
    · subst hs3
      have hn_val : (4 ^ 3 - 1) / 3 = 21 := by decide
      rw [hn_val]
      let h : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 2 + X + 1
      obtain ⟨hh21, ⟨u3, v3, hbez3⟩, ⟨u7, v7, hbez7⟩⟩ := family_three_poly_21_identities
      have hh_deg : h.degree ≠ 0 := by
        have hnat : h.natDegree = 6 := by dsimp [h]; compute_degree!
        exact Polynomial.degree_ne_of_natDegree_ne (by rw [hnat]; decide)
      obtain ⟨θ, hθ_root⟩ := exists_root_of_dvd_X_pow_sub_one (d := 4 * 3) (m := 21)
        (by decide) (by decide) hh_deg hh21
      have haev_h : aeval θ h = 0 := by rwa [aeval_def, ← Polynomial.eval_map]
      have hmin : θ ^ 6 + θ ^ 4 + θ ^ 2 + θ + 1 = 0 := by
        simpa [h] using haev_h
      have hθ21 : θ ^ 21 = 1 := by
        obtain ⟨q, hq⟩ := hh21
        have hev := congrArg (aeval θ) hq
        rw [map_sub, map_pow, aeval_X, map_one, map_mul, haev_h, zero_mul] at hev
        exact sub_eq_zero.mp hev
      have hd21 : orderOf θ ∣ 21 := orderOf_dvd_of_pow_eq_one hθ21
      have hord_pos : 0 < orderOf θ :=
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨21, by decide, hθ21⟩).orderOf_pos
      have hord_le : orderOf θ ≤ 21 := Nat.le_of_dvd (by decide) hd21
      have hord21 : orderOf θ = 21 := by
        have hne3 : θ ^ 3 ≠ 1 := by
          intro h3
          have hev := congrArg (aeval θ) hbez3
          rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_X, map_one,
            haev_h, h3, sub_self, mul_zero, mul_zero, add_zero] at hev
          exact zero_ne_one hev
        have hne7 : θ ^ 7 ≠ 1 := by
          intro h7
          have hev := congrArg (aeval θ) hbez7
          rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_X, map_one,
            haev_h, h7, sub_self, mul_zero, mul_zero, add_zero] at hev
          exact zero_ne_one hev
        have hord_pow : θ ^ orderOf θ = 1 := pow_orderOf_eq_one θ
        interval_cases h_ord : orderOf θ
        all_goals try omega
        · exact absurd (by
            calc θ ^ 3 = (θ ^ 1) ^ 3 := by ring
              _ = 1 := by rw [hord_pow, one_pow]) hne3
        · exact absurd hord_pow hne3
        · exact absurd hord_pow hne7
      exact exists_five_roots_of_order_21 dvd_rfl hord21 hmin
    · have hs5 : 5 ≤ s := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact exists_five_roots_family_three_odd_ge_five hs5 hodd

private lemma orderOf_two_family_three {s n : ℕ} (hs : 4 ≤ s)
    (hn : n = (4 ^ s - 1) / 3) :
    orderOf (2 : ZMod n) = 2 * s := by
  have hn_dvd : n ∣ 2 ^ (2 * s) - 1 := by
    rw [hn]
    exact family_three_dvd_two_pow_two_mul_sub_one s
  have h2pow : (2 : ZMod n) ^ (2 * s) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hn_dvd
    have h1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by decide)
    push_cast [h1] at hn_dvd
    exact sub_eq_zero.mp hn_dvd
  have hdvd : orderOf (2 : ZMod n) ∣ 2 * s := orderOf_dvd_of_pow_eq_one h2pow
  have hle : orderOf (2 : ZMod n) ≤ 2 * s := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < 2 * s := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp at hq; omega
    · simp at hq; omega
    · omega
  have hd_le_s : orderOf (2 : ZMod n) ≤ s := by
    have : orderOf (2 : ZMod n) * 2 ≤ orderOf (2 : ZMod n) * q :=
      Nat.mul_le_mul_left _ hq2
    omega
  have hd_pos : 0 < orderOf (2 : ZMod n) := by
    have hcop : (2 : ℕ).Coprime n := by
      rw [Nat.coprime_two_left, Nat.odd_iff]
      have h3n : 3 * n = 4 ^ s - 1 := hn ▸ three_mul_family_three s
      have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
      have he4 : 4 ^ s % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega)))
      omega
    change 0 < orderOf ((2 : ℕ) : ZMod n)
    rw [← ZMod.coe_unitOfCoprime 2 hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime 2 hcop)).orderOf_pos
  have hn_dvd_d : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ 2 ^ orderOf (2 : ZMod n) := Nat.one_le_pow _ 2 (by decide)
    push_cast [h1]
    rw [pow_orderOf_eq_one, sub_self]
  have hd_pow_pos : 0 < 2 ^ orderOf (2 : ZMod n) - 1 := by
    have : 2 ≤ 2 ^ orderOf (2 : ZMod n) := by
      have : 2 ^ 1 ≤ 2 ^ orderOf (2 : ZMod n) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    omega
  have hn_le_s : n ≤ 2 ^ s - 1 := by
    have h1 := Nat.le_of_dvd hd_pow_pos hn_dvd_d
    have h2 : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ s :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hd_le_s
    omega
  have h3n : 3 * n = 4 ^ s - 1 := hn ▸ three_mul_family_three s
  have h4s : 4 ^ s = 2 ^ s * 2 ^ s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, two_mul, pow_add]
  have h2s_ge16 : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hsq : 16 * 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) h2s_ge16
  omega

private lemma four_mul_lt_family_three {s : ℕ} (hs : 4 ≤ s) :
    4 * s < (4 ^ s - 1) / 3 := by
  have h3_eq : 3 * ((4 ^ s - 1) / 3) = 4 ^ s - 1 := three_mul_family_three s
  have hpow : 12 * s + 1 < 4 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        rw [pow_succ']
        omega
  omega

/-- **Theorem 21** (Section III.C): for `s ≥ 4` and
`n = (4 ^ s - 1) / 3`, the binary narrow-sense BCH code `bchCode (ZMod 2) n β 5 1` has
parameters `[n, n - 4 * s, 5]`. -/
theorem bch_family_three_five_one_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n : ℕ} [NeZero n] (hs : 4 ≤ s) (hn : n = (4 ^ s - 1) / 3)
    {β : E} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 4 * s ∧
      (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  have h3n : 3 * n = 4 ^ s - 1 := hn ▸ three_mul_family_three s
  have hcop : (2 : ℕ).Coprime n := by
    rw [Nat.coprime_two_left, Nat.odd_iff]
    have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
    have he4 : 4 ^ s % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega)))
    omega
  have hord : orderOf (2 : ZMod n) = 2 * s := orderOf_two_family_three hs hn
  have h2s_ge16 : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h4s : 4 ^ s = 2 ^ s * 2 ^ s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, two_mul, pow_add]
  have hsq : 16 * 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) h2s_ge16
  have hm_half : 2 * s / 2 = s := by omega
  have hm_low : 2 ^ (2 * s / 2) < n := by
    rw [hm_half]
    omega
  have hm_high : n ≤ 2 ^ (2 * s) - 1 := by
    have hdvd : n ∣ 2 ^ (2 * s) - 1 := hn ▸ family_three_dvd_two_pow_two_mul_sub_one s
    have hpos : 0 < 2 ^ (2 * s) - 1 := by
      have : 2 ≤ 2 ^ (2 * s) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2 * s)
      omega
    exact Nat.le_of_dvd hpos hdvd
  have hs3_up : 3 * (2 ^ (2 * s) - 1) ≤ n * 2 ^ (2 * s / 2) := by
    rw [hm_half]
    have h2_2s : 2 ^ (2 * s) = 4 ^ s := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h2_2s, ← h3n]
    nlinarith
  have hn3 : 3 < n := by omega
  have hdef_card : #(bchDefiningSet (Fintype.card (ZMod 2)) n 5 1) = 4 * s := by
    have h := card_bchDefiningSet_two_five_one_of_aks hcop hord hm_low hm_high hs3_up hn3
    omega
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) n β 5 1) = n - 4 * s := by
    rw [finrank_bchCode (ZMod 2) hβ 5 1, hdef_card]
  have hlt_n : 4 * s < n := hn ▸ four_mul_lt_family_three hs
  have hne : bchCode (ZMod 2) n β 5 1 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hlb : 5 ≤ (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist :=
    bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  have hub : (bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 5 :=
    hammingMinDist_bchCode_five_one_le_five_of_galoisField (d := 4 * s) (by omega) hβ
      (exists_five_roots_family_three (by omega) hn)
  exact ⟨hdim, le_antisymm hub hlb⟩

/-- **Remark 22** (Section III.C): for `s = 2` (`n = 5`), `bchCode (ZMod 2) 5 β₁ 5 1` has
parameters `[5, 1, 5]`; for `s = 3` (`n = 21`), `bchCode (ZMod 2) 21 β₂ 5 1` has parameters
`[21, 12, 5]`. -/
theorem remark_family_three_small_s {E₁ E₂ : Type*} [Field E₁] [Algebra (ZMod 2) E₁]
    [Field E₂] [Algebra (ZMod 2) E₂]
    {β₁ : E₁} (hβ₁ : IsPrimitiveRoot β₁ 5) {β₂ : E₂} (hβ₂ : IsPrimitiveRoot β₂ 21) :
    (Module.finrank (ZMod 2) (bchCode (ZMod 2) 5 β₁ 5 1) = 1 ∧
      (bchCode (ZMod 2) 5 β₁ 5 1 : Set (Fin 5 → ZMod 2)).hammingMinDist = 5) ∧
    (Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 β₂ 5 1) = 12 ∧
      (bchCode (ZMod 2) 21 β₂ 5 1 : Set (Fin 21 → ZMod 2)).hammingMinDist = 5) := by
  refine ⟨?_, ?_⟩
  · have hdef5 : #(bchDefiningSet (Fintype.card (ZMod 2)) 5 5 1) = 4 := by
      rw [ZMod.card, bchDefiningSet_two_five_one (by decide)]
      have heq : ZMod.cyclotomicCoset 5 2 1 ∪ ZMod.cyclotomicCoset 5 2 3 =
          ({1, 2, 3, 4} : Finset (ZMod 5)) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hx | hx)
          · rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
            rcases hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            interval_cases k <;> decide
          · rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
            rcases hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            interval_cases k <;> decide
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩)
          · exact Or.inr (ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩)
      rw [heq]
      decide
    have hdim5 : Module.finrank (ZMod 2) (bchCode (ZMod 2) 5 β₁ 5 1) = 1 := by
      rw [finrank_bchCode (ZMod 2) hβ₁ 5 1, hdef5]
    have hne5 : bchCode (ZMod 2) 5 β₁ 5 1 ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hdim5
      omega
    have hlb5 : 5 ≤ (bchCode (ZMod 2) 5 β₁ 5 1 : Set (Fin 5 → ZMod 2)).hammingMinDist :=
      bch_le_hammingMinDist_bchCode (ZMod 2) hβ₁ hne5
    have hord5 : orderOf β₁ = 5 :=
      Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hβ₁.pow_eq_one)
        (hβ₁.dvd_of_pow_eq_one _ (pow_orderOf_eq_one β₁))
    obtain ⟨x, y, z, u, v, hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv,
      hx, hy, hz, hu, hv, hsum1, hsum3⟩ :=
      exists_five_roots_of_order_five dvd_rfl hord5
    have hub5 : (bchCode (ZMod 2) 5 β₁ 5 1 : Set (Fin 5 → ZMod 2)).hammingMinDist ≤ 5 :=
      hammingMinDist_bchCode_five_one_le_five_of_roots hβ₁
        hxy hxz hxu hxv hyz hyu hyv hzu hzv huv hx hy hz hu hv hsum1 hsum3
    exact ⟨hdim5, le_antisymm hub5 hlb5⟩
  · have hdef21 : #(bchDefiningSet (Fintype.card (ZMod 2)) 21 5 1) = 9 := by
      rw [ZMod.card, bchDefiningSet_two_five_one (by decide)]
      have heq : ZMod.cyclotomicCoset 21 2 1 ∪ ZMod.cyclotomicCoset 21 2 3 =
          ({1, 2, 4, 8, 16, 11, 3, 6, 12} : Finset (ZMod 21)) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hx | hx)
          · rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
            rcases hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            interval_cases k <;> decide
          · rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
            rcases hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk
            interval_cases k <;> decide
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨3, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨4, by decide⟩)
          · exact Or.inl (ZMod.mem_cyclotomicCoset.mpr ⟨5, by decide⟩)
          · exact Or.inr (ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩)
          · exact Or.inr (ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩)
          · exact Or.inr (ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩)
      rw [heq]
      decide
    have hdim21 : Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 β₂ 5 1) = 12 := by
      rw [finrank_bchCode (ZMod 2) hβ₂ 5 1, hdef21]
    have hne21 : bchCode (ZMod 2) 21 β₂ 5 1 ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hdim21
      omega
    have hlb21 : 5 ≤ (bchCode (ZMod 2) 21 β₂ 5 1 : Set (Fin 21 → ZMod 2)).hammingMinDist :=
      bch_le_hammingMinDist_bchCode (ZMod 2) hβ₂ hne21
    have hub21 : (bchCode (ZMod 2) 21 β₂ 5 1 : Set (Fin 21 → ZMod 2)).hammingMinDist ≤ 5 :=
      hammingMinDist_bchCode_five_one_le_five_of_galoisField (d := 4 * 3) (by decide) hβ₂
        (exists_five_roots_family_three (s := 3) (n := 21) (by decide) (by decide))
    exact ⟨hdim21, le_antisymm hub21 hlb21⟩

/-- **Example 23** (Section III.C): for `s = 4` (`n = 85`), `bchCode (ZMod 2) 85 β 5 1` has
parameters `[85, 69, 5]`. -/
theorem example_family_three_s_eq_four {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 85) :
    Module.finrank (ZMod 2) (bchCode (ZMod 2) 85 β 5 1) = 69 ∧
      (bchCode (ZMod 2) 85 β 5 1 : Set (Fin 85 → ZMod 2)).hammingMinDist = 5 := by
  have h := bch_family_three_five_one_parameters (s := 4) (n := 85) (by decide) (by decide) hβ
  simpa using h

end FamilyThree

end Papers.arxiv_2609_00532
