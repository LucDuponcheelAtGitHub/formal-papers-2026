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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section IV: Open Problem on Binary BCH Codes

Formalizes Section IV of Xiaoqiang Wang, Jiawei He, Boru Yi, and Dabin Zheng,
*Solutions to Three Conjectures and an Open Problem on Binary BCH Codes* (`arXiv:2609.00532v2`),
addressing Open Problem 8.4 of Chen, Li, Shi, and Yuan on binary BCH codes
`\mathcal{C}_{(2, n, \delta, b)}` simultaneously achieving `\dim \ge (n - 1) / 2` and
`d \ge \sqrt{n} / 2`:

1. **General dimension criterion at `b = 0`**:
   `dim_bchCode_zero_ge_half_sub_one` shows that if `m = orderOf (2 : ZMod n)` satisfies
   `m * δ ≤ n - 1`, then `((n : ℝ) - 1) / 2 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0)`.
2. **Affirmative solution for the first two families**:
   `open_problem_family_one_and_two` proves that for `s ≥ 1`, `δ = ⌈√n / 2⌉`, and either
   `n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)` or `n = 2 ^ (2 * s) + 2 ^ s + 1`, the code
   `bchCode (ZMod 2) n β δ 0` satisfies both `\dim \ge (n - 1) / 2` and `d \ge \sqrt{n} / 2`.
3. **Counterexample in the third family (Example 7)**:
   `example_open_problem_counterexample_nineteen` proves that for `(s, λ) = (18, 13797)` and
   `n = (2 ^ 18 - 1) / 13797 = 19`, no `δ : ℕ` and `b : ℤ` make `bchCode (ZMod 2) 19 β δ b`
   satisfy both `9 ≤ dim` and `√19 / 2 ≤ d`.
4. **Sufficient condition for the third family (Section IV final theorem)**:
   `open_problem_family_three_sufficient` proves that for `n = (2 ^ s - 1) / λ ≥ 5` with `λ > 1`
   and `4 * n ≥ s ^ 2`, taking `δ = ⌈√n / 2⌉` and `b = 0` yields both `\dim \ge (n - 1) / 2` and
   `d \ge \sqrt{n} / 2`.

## Main declarations

* `Papers.arxiv_2609_00532.dim_bchCode_zero_ge_half_sub_one`
* `Papers.arxiv_2609_00532.open_problem_family_one_and_two`
* `Papers.arxiv_2609_00532.example_open_problem_counterexample_nineteen`
* `Papers.arxiv_2609_00532.open_problem_family_three_sufficient`

## Source correspondence

* Compiled LaTeX source of `arXiv:2609.00532v2`: Section IV (`\label{pros}`,
  Example 7, and the unlabelled theorem following Example 7).

## Formalization Notes

None.
-/

@[expose] public section

open Coding Finset Polynomial TauCeti

namespace Papers.arxiv_2609_00532

section DimensionFromOrder

private lemma cyclotomicCoset_two_pow_mul_natCast {n : ℕ} [NeZero n]
    (hcop : (2 : ℕ).Coprime n) (a u : ℕ) :
    ZMod.cyclotomicCoset n 2 ((2 ^ a * u : ℕ) : ZMod n) =
      ZMod.cyclotomicCoset n 2 (u : ZMod n) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ', mul_assoc, Nat.cast_mul, ZMod.cyclotomicCoset_natCast_mul_self hcop]
      exact ih

private lemma exists_odd_factor_le {j : ℕ} (hj : 1 ≤ j) :
    ∃ a u : ℕ, Odd u ∧ 1 ≤ u ∧ u ≤ j ∧ j = 2 ^ a * u := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      by_cases heven : j % 2 = 0
      · obtain ⟨a, u, hu_odd, hu_pos, hu_le, hj2⟩ :=
          ih (j / 2) (Nat.div_lt_self hj (by decide)) (by omega)
        refine ⟨a + 1, u, hu_odd, hu_pos, le_trans hu_le (Nat.div_le_self j 2), ?_⟩
        calc j = 2 * (j / 2) := by omega
          _ = 2 * (2 ^ a * u) := by rw [hj2]
          _ = 2 ^ (a + 1) * u := by rw [pow_succ', mul_assoc]
      · exact ⟨0, j, Nat.odd_iff.mpr (by omega), hj, le_rfl, by simp⟩

private lemma bchDefiningSet_two_zero_eq_zero_union_biUnion_odd {n δ : ℕ} [NeZero n]
    (hcop : (2 : ℕ).Coprime n) (hδ : 2 ≤ δ) :
    bchDefiningSet 2 n δ 0 =
      ({0} : Finset (ZMod n)) ∪
        ((Finset.Icc 1 (δ - 2)).filter Odd).biUnion
          (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n)) := by
  ext x
  simp only [mem_bchDefiningSet, zero_add, Int.cast_natCast, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, hxj⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.cast_zero, ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hxj
      exact Or.inl hxj
    · obtain ⟨a, u, hu_odd, hu_pos, hu_le, rfl⟩ :=
        exists_odd_factor_le (Nat.pos_of_ne_zero hj0)
      rw [cyclotomicCoset_two_pow_mul_natCast hcop a u] at hxj
      exact Or.inr ⟨u, ⟨⟨hu_pos, by omega⟩, hu_odd⟩, hxj⟩
  · rintro (rfl | ⟨u, ⟨⟨_, hu_hi⟩, _⟩, hxu⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨u, by omega, hxu⟩

private lemma card_Icc_filter_odd (δ : ℕ) :
    #((Finset.Icc 1 (δ - 2)).filter Odd) = (δ - 1) / 2 := by
  induction δ with
  | zero => simp
  | succ δ ih =>
      by_cases hδ : δ ≤ 1
      · have hsub : δ + 1 - 2 = 0 := by omega
        simp [hsub]
        omega
      · have hsub : δ + 1 - 2 = (δ - 2) + 1 := by omega
        have hIcc : Finset.Icc 1 ((δ - 2) + 1) =
            insert (δ - 1) (Finset.Icc 1 (δ - 2)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : δ - 1 ∉ Finset.Icc 1 (δ - 2) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hsub, hIcc, Finset.filter_insert]
        by_cases hodd : Odd (δ - 1)
        · simp only [hodd, ↓reduceIte,
            Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_filter.mp h).1), ih]
          rcases hodd with ⟨k, hk⟩
          omega
        · simp only [hodd, ↓reduceIte, ih]
          rw [Nat.not_odd_iff_even] at hodd
          rcases hodd with ⟨k, hk⟩
          omega

private lemma card_bchDefiningSet_two_zero_le_paper {n δ : ℕ} [NeZero n]
    (hcop : (2 : ℕ).Coprime n) (δ_pos : 1 ≤ δ) :
    #(bchDefiningSet 2 n δ 0) ≤ 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2) := by
  by_cases hδ1 : δ = 1
  · subst hδ1
    simp [bchDefiningSet_def]
  · have hδ2 : 2 ≤ δ := by omega
    rw [bchDefiningSet_two_zero_eq_zero_union_biUnion_odd hcop hδ2]
    let odds : Finset ℕ := (Finset.Icc 1 (δ - 2)).filter Odd
    calc #(({(0 : ZMod n)} : Finset (ZMod n)) ∪
            odds.biUnion (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n)))
        ≤ #({(0 : ZMod n)} : Finset (ZMod n)) +
            #(odds.biUnion (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n))) :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ _u ∈ odds, orderOf (2 : ZMod n) := by
          refine Nat.add_le_add (by simp) ?_
          exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ ↦
            ZMod.card_cyclotomicCoset_le_orderOf hcop (u : ZMod n))
      _ = 1 + #odds * orderOf (2 : ZMod n) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2) := by
          rw [card_Icc_filter_odd, mul_comm]

private lemma finrank_bchCode_zero_ge_half_sub_one_of_two_mul_le {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n δ : ℕ} [NeZero n] (hn : 1 ≤ n)
    (hcop : (2 : ℕ).Coprime n) (hδ : 1 ≤ δ) {β : E} (hβ : IsPrimitiveRoot β n)
    (htwo : 2 * (orderOf (2 : ZMod n) * ((δ - 1) / 2)) ≤ n - 1) :
    ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) := by
  have hdef_le : #(bchDefiningSet 2 n δ 0) ≤ 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2) :=
    card_bchDefiningSet_two_zero_le_paper hcop hδ
  have hdim : Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) =
      n - #(bchDefiningSet 2 n δ 0) := by
    rw [finrank_bchCode (ZMod 2) hβ δ 0, ZMod.card]
  have hnat : n - 1 ≤ 2 * Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) := by
    omega
  have hreal : ((n - 1 : ℕ) : ℝ) ≤
      (2 * Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℕ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hreal
  linarith

/-- **Dimension bound for binary BCH codes at `b = 0`**:
for `n ≥ 1`, `δ ≥ 1`, `m = orderOf (2 : ZMod n)`, and any primitive `n`-th root of unity `β`
over `ZMod 2`, if `m * δ ≤ n - 1`, then
`((n : ℝ) - 1) / 2 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0)`. -/
theorem dim_bchCode_zero_ge_half_sub_one {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} [NeZero n] (hn : 1 ≤ n) (hcop : (2 : ℕ).Coprime n)
    {δ : ℕ} (hδ : 1 ≤ δ) {β : E} (hβ : IsPrimitiveRoot β n)
    (hmδ : orderOf (2 : ZMod n) * δ ≤ n - 1) :
    ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) := by
  have hhalf : 2 * ((δ - 1) / 2) ≤ δ := by omega
  have hmul : orderOf (2 : ZMod n) * (2 * ((δ - 1) / 2)) ≤ orderOf (2 : ZMod n) * δ :=
    Nat.mul_le_mul_left _ hhalf
  have htwo : 2 * (orderOf (2 : ZMod n) * ((δ - 1) / 2)) ≤ n - 1 := by
    linarith
  exact finrank_bchCode_zero_ge_half_sub_one_of_two_mul_le hn hcop hδ hβ htwo

end DimensionFromOrder

section FamiliesOneAndTwo

private lemma hammingMinDist_bchCode_zero_ge_half_sqrt_of_dim {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n δ : ℕ} [NeZero n] (hn : 5 ≤ n)
    (hδ : δ = Nat.ceil (Real.sqrt (n : ℝ) / 2))
    {β : E} (hβ : IsPrimitiveRoot β n)
    (hdim : ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ)) :
    Real.sqrt (n : ℝ) / 2 ≤
      ((bchCode (ZMod 2) n β δ 0 : Set (Fin n → ZMod 2)).hammingMinDist : ℝ) := by
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdim_pos : 0 < Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) := by
    by_contra h0
    have h0' : (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) = 0 := by
      simp [Nat.eq_zero_of_not_pos h0]
    linarith
  have hne : bchCode (ZMod 2) n β δ 0 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_pos
    omega
  have hlb : (δ : ℝ) ≤
      ((bchCode (ZMod 2) n β δ 0 : Set (Fin n → ZMod 2)).hammingMinDist : ℝ) := by
    exact_mod_cast bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  have hceil : Real.sqrt (n : ℝ) / 2 ≤ (δ : ℝ) := by
    rw [hδ]
    exact Nat.le_ceil _
  exact le_trans hceil hlb

private lemma orderOf_two_zmod_le_of_dvd_two_pow_sub_one {n k : ℕ}
    (hk : 1 ≤ k) (hdvd : n ∣ 2 ^ k - 1) :
    orderOf (2 : ZMod n) ≤ k := by
  have hpow : (2 : ZMod n) ^ k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    push_cast [h1] at hdvd
    exact sub_eq_zero.mp hdvd
  exact orderOf_le_of_pow_eq_one (by omega) hpow

private lemma ceil_half_sqrt_eq_two_of_bounds {n : ℕ} (hlo : 4 < n) (hhi : n ≤ 16) :
    Nat.ceil (Real.sqrt (n : ℝ) / 2) = 2 := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlo' : (4 : ℝ) < (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ 16 := by exact_mod_cast hhi
  have hgt1 : (1 : ℝ) < Real.sqrt (n : ℝ) / 2 := by
    have : (2 : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  have hle2 : Real.sqrt (n : ℝ) / 2 ≤ 2 := by
    have : Real.sqrt (n : ℝ) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by simpa using hgt1, by simpa using hle2⟩

private lemma ceil_half_sqrt_eq_three_of_bounds {n : ℕ} (hlo : 16 < n) (hhi : n ≤ 36) :
    Nat.ceil (Real.sqrt (n : ℝ) / 2) = 3 := by
  have hlo' : (16 : ℝ) < (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ 36 := by exact_mod_cast hhi
  have hgt2 : (2 : ℝ) < Real.sqrt (n : ℝ) / 2 := by
    have : (4 : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  have hle3 : Real.sqrt (n : ℝ) / 2 ≤ 3 := by
    have : Real.sqrt (n : ℝ) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by simpa using hgt2, by simpa using hle3⟩

private lemma ceil_half_sqrt_eq_four_of_bounds {n : ℕ} (hlo : 36 < n) (hhi : n ≤ 64) :
    Nat.ceil (Real.sqrt (n : ℝ) / 2) = 4 := by
  have hlo' : (36 : ℝ) < (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ 64 := by exact_mod_cast hhi
  have hgt3 : (3 : ℝ) < Real.sqrt (n : ℝ) / 2 := by
    have : (6 : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  have hle4 : Real.sqrt (n : ℝ) / 2 ≤ 4 := by
    have : Real.sqrt (n : ℝ) ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by simpa using hgt3, by simpa using hle4⟩

private lemma coprime_two_of_dvd_two_pow_sub_one {n k : ℕ} (hk : 1 ≤ k)
    (hdvd : n ∣ 2 ^ k - 1) : (2 : ℕ).Coprime n := by
  rw [Nat.coprime_two_left, Nat.odd_iff]
  obtain ⟨q, hq⟩ := hdvd
  have hk_even : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hmod : (n * q) % 2 = (2 ^ k - 1) % 2 := congrArg (· % 2) hq.symm
  rw [Nat.mul_mod] at hmod
  have hrhs : (2 ^ k - 1) % 2 = 1 := by omega
  rw [hrhs] at hmod
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
  · rw [h0] at hmod
    norm_num at hmod
  · exact h1'

private lemma family_one_props {s n : ℕ} (hs : 1 ≤ s)
    (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)) :
    5 ≤ n ∧ (2 : ℕ).Coprime n ∧ n ∣ 2 ^ (4 * s) - 1 := by
  have h2s : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    simpa using this
  have h2_2s : 4 ≤ 2 ^ (2 * s) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using this
  have hsub_ge1 : 1 ≤ 2 ^ s - 1 := by omega
  have hge5 : 5 ≤ n := by
    rw [hn]
    nlinarith
  have hdvd : n ∣ 2 ^ (4 * s) - 1 := by
    refine ⟨2 ^ s + 1, ?_⟩
    rw [hn]
    zify [show 1 ≤ 2 ^ s by omega, show 1 ≤ 2 ^ (4 * s) by
      exact Nat.one_le_pow (4 * s) 2 (by decide)]
    have h4s_z : (2 : ℤ) ^ (4 * s) = ((2 : ℤ) ^ s) ^ 4 := by
      rw [← pow_mul, mul_comm s 4]
    have h2s_z : (2 : ℤ) ^ (2 * s) = ((2 : ℤ) ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2]
    rw [h4s_z, h2s_z]
    ring
  exact ⟨hge5, coprime_two_of_dvd_two_pow_sub_one (by omega) hdvd, hdvd⟩

private lemma family_one_sqrt_gt {s n : ℕ} (hs : 3 ≤ s)
    (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)) :
    2 * (s : ℝ) + 3 < Real.sqrt (n : ℝ) := by
  have hpow_bound : ∀ k : ℕ, 3 ≤ k → (2 * k + 3) ^ 2 ≤ 2 ^ (3 * k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have hstep : 2 ^ (3 * (k + 1) - 1) = 8 * 2 ^ (3 * k - 1) := by
          rw [show 3 * (k + 1) - 1 = (3 * k - 1) + 3 by omega, pow_add]
          ring
        rw [hstep]
        nlinarith
  have h2s : 8 ≤ 2 ^ s := by
    have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    simpa using this
  have h2_2s : 64 ≤ 2 ^ (2 * s) := by
    have : 2 ^ 6 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using this
  have h3s_split : 2 ^ (3 * s) = 2 * 2 ^ (3 * s - 1) := by
    conv_lhs => rw [show 3 * s = (3 * s - 1) + 1 by omega, pow_succ']
  have h3s_prod : 2 ^ (3 * s) = 2 ^ (2 * s) * 2 ^ s := by
    rw [← pow_add, show 2 * s + s = 3 * s by omega]
  have h2s_le_half : 2 ^ (2 * s) < 2 ^ (3 * s - 1) := by
    have hlt : 2 ^ (2 * s) < 2 ^ (2 * s) * 4 := by omega
    have h4 : 4 * 2 ^ (2 * s) ≤ 2 ^ (3 * s) := by
      rw [h3s_prod, mul_comm 4]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hgt_nat : (2 * s + 3) ^ 2 < n := by
    have h1 := hpow_bound s hs
    have h2 : 2 ^ (3 * s - 1) < n := by
      rw [hn]
      zify [show 1 ≤ 2 ^ s by omega]
      have h3s_z : ((2 ^ (3 * s) : ℕ) : ℤ) = (2 ^ (2 * s) : ℕ) * (2 ^ s : ℕ) := by
        exact_mod_cast h3s_prod
      have hsplit_z : ((2 ^ (3 * s) : ℕ) : ℤ) = 2 * (2 ^ (3 * s - 1) : ℕ) := by
        exact_mod_cast h3s_split
      have hhalf_z : ((2 ^ (2 * s) : ℕ) : ℤ) < (2 ^ (3 * s - 1) : ℕ) := by
        exact_mod_cast h2s_le_half
      have h2s_z : (8 : ℤ) ≤ (2 ^ s : ℕ) := by exact_mod_cast h2s
      nlinarith
    omega
  have hgt_real : (2 * (s : ℝ) + 3) ^ 2 < (n : ℝ) := by
    exact_mod_cast hgt_nat
  rw [Real.lt_sqrt (by positivity)]
  exact hgt_real

private lemma family_two_props {s n : ℕ} (hs : 1 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    5 ≤ n ∧ (2 : ℕ).Coprime n ∧ n ∣ 2 ^ (3 * s) - 1 := by
  have h2s : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    simpa using this
  have h2_2s : 4 ≤ 2 ^ (2 * s) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa using this
  have hge5 : 5 ≤ n := by omega
  have hdvd : n ∣ 2 ^ (3 * s) - 1 := by
    refine ⟨2 ^ s - 1, ?_⟩
    rw [hn]
    zify [show 1 ≤ 2 ^ s by omega, show 1 ≤ 2 ^ (3 * s) by
      exact Nat.one_le_pow (3 * s) 2 (by decide)]
    have h3s_z : (2 : ℤ) ^ (3 * s) = ((2 : ℤ) ^ s) ^ 3 := by
      rw [← pow_mul, mul_comm s 3]
    have h2s_z : (2 : ℤ) ^ (2 * s) = ((2 : ℤ) ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2]
    rw [h3s_z, h2s_z]
    ring
  exact ⟨hge5, coprime_two_of_dvd_two_pow_sub_one (by omega) hdvd, hdvd⟩

private lemma family_two_sqrt_gt {s n : ℕ} (hs : 3 ≤ s)
    (hn : n = 2 ^ (2 * s) + 2 ^ s + 1) :
    3 * (s : ℝ) / 2 + 2 < Real.sqrt (n : ℝ) := by
  have hlin : ∀ k : ℕ, 3 ≤ k → 3 * k + 4 ≤ 2 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have h2k : 8 ≤ 2 ^ k := by
          have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
          simpa using this
        rw [pow_succ']
        omega
  have h2s : 8 ≤ 2 ^ s := by
    have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    simpa using this
  have h2s_sq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by
    rw [← pow_add, two_mul]
  have hgt_nat : (3 * s + 4) ^ 2 < 4 * n := by
    have h1 := hlin s hs
    have hsq : (3 * s + 4) ^ 2 ≤ 4 * 2 ^ (2 * s) := by
      rw [h2s_sq]
      nlinarith
    omega
  have hgt_real : (3 * (s : ℝ) / 2 + 2) ^ 2 < (n : ℝ) := by
    have h1 : (3 * (s : ℝ) + 4) ^ 2 < 4 * (n : ℝ) := by exact_mod_cast hgt_nat
    linarith
  rw [Real.lt_sqrt (by positivity)]
  exact hgt_real

/-- **Affirmative answer to Open Problem 8.4 for the first two families**:
for `s ≥ 1`, `n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)` or `n = 2 ^ (2 * s) + 2 ^ s + 1`, and
`δ = Nat.ceil (Real.sqrt n / 2)`, the binary BCH code `bchCode (ZMod 2) n β δ 0` satisfies both
`((n : ℝ) - 1) / 2 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0)` and
`Real.sqrt n / 2 ≤ (bchCode (ZMod 2) n β δ 0).hammingMinDist`. -/
theorem open_problem_family_one_and_two {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {s n δ : ℕ} [NeZero n] (hs : 1 ≤ s)
    (hn : n = (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∨ n = 2 ^ (2 * s) + 2 ^ s + 1)
    (hδ : δ = Nat.ceil (Real.sqrt (n : ℝ) / 2))
    {β : E} (hβ : IsPrimitiveRoot β n) :
    ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) ∧
      Real.sqrt (n : ℝ) / 2 ≤
        ((bchCode (ZMod 2) n β δ 0 : Set (Fin n → ZMod 2)).hammingMinDist : ℝ) := by
  have hn5 : 5 ≤ n := by
    rcases hn with h1 | h2
    · exact (family_one_props hs h1).1
    · exact (family_two_props hs h2).1
  suffices hdim :
      ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) from
    ⟨hdim, hammingMinDist_bchCode_zero_ge_half_sqrt_of_dim hn5 hδ hβ hdim⟩
  rcases hn with hn1 | hn2
  · obtain ⟨_, hcop, hdvd⟩ := family_one_props hs hn1
    have hm_le : orderOf (2 : ZMod n) ≤ 4 * s :=
      orderOf_two_zmod_le_of_dvd_two_pow_sub_one (by omega) hdvd
    by_cases hs1 : s = 1
    · subst hs1
      have hn_eq : n = 5 := by norm_num at hn1; exact hn1
      subst hn_eq
      have hδ_eq : δ = 2 := hδ.trans (ceil_half_sqrt_eq_two_of_bounds (by decide) (by decide))
      subst hδ_eq
      have hdef_eq : bchDefiningSet 2 5 2 0 = ({0} : Finset (ZMod 5)) := by
        ext x
        simp only [mem_bchDefiningSet, Finset.mem_singleton]
        refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun hx ↦ ⟨0, by decide, by simp [hx]⟩⟩
        interval_cases k
        simpa using hxk
      have hdef : #(bchDefiningSet 2 5 2 0) = 1 := by
        rw [hdef_eq, Finset.card_singleton]
      have hfin : Module.finrank (ZMod 2) (bchCode (ZMod 2) 5 β 2 0) = 4 := by
        rw [finrank_bchCode (ZMod 2) hβ 2 0, ZMod.card, hdef]
      rw [hfin]
      norm_num
    · by_cases hs2 : s = 2
      · subst hs2
        have hn_eq : n = 51 := by norm_num at hn1; exact hn1
        subst hn_eq
        have hδ_eq : δ = 4 :=
          hδ.trans (ceil_half_sqrt_eq_four_of_bounds (by decide) (by decide))
        subst hδ_eq
        have hm51 : orderOf (2 : ZMod 51) ≤ 8 := by simpa using hm_le
        exact dim_bchCode_zero_ge_half_sub_one (by decide) hcop (by decide) hβ (by omega)
      · have hs3 : 3 ≤ s := by omega
        have hδ_ge1 : 1 ≤ δ := by
          rw [hδ, Nat.one_le_ceil_iff]
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          positivity
        have hδ_lt : (δ : ℝ) < Real.sqrt (n : ℝ) / 2 + 1 := by
          rw [hδ]
          exact Nat.ceil_lt_add_one (by positivity)
        have hsqrt_gt : 2 * (s : ℝ) + 3 < Real.sqrt (n : ℝ) := family_one_sqrt_gt hs3 hn1
        have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg n)
        have hm_real : (orderOf (2 : ZMod n) : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hm_le
        have hprod_lt : (orderOf (2 : ZMod n) * δ : ℕ) < n - 1 := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
          have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
          have hquad : 4 * (s : ℝ) * (Real.sqrt (n : ℝ) / 2 + 1) < (n : ℝ) - 1 := by
            nlinarith
          have hreal_lt : ((orderOf (2 : ZMod n) * δ : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            nlinarith
          exact_mod_cast hreal_lt
        exact dim_bchCode_zero_ge_half_sub_one (by omega) hcop hδ_ge1 hβ hprod_lt.le
  · obtain ⟨_, hcop, hdvd⟩ := family_two_props hs hn2
    have hm_le : orderOf (2 : ZMod n) ≤ 3 * s :=
      orderOf_two_zmod_le_of_dvd_two_pow_sub_one (by omega) hdvd
    by_cases hs1 : s = 1
    · subst hs1
      have hn_eq : n = 7 := by norm_num at hn2; exact hn2
      subst hn_eq
      have hδ_eq : δ = 2 := hδ.trans (ceil_half_sqrt_eq_two_of_bounds (by decide) (by decide))
      subst hδ_eq
      have hm7 : orderOf (2 : ZMod 7) ≤ 3 := by simpa using hm_le
      exact dim_bchCode_zero_ge_half_sub_one (by decide) hcop (by decide) hβ (by omega)
    · by_cases hs2 : s = 2
      · subst hs2
        have hn_eq : n = 21 := by norm_num at hn2; exact hn2
        subst hn_eq
        have hδ_eq : δ = 3 :=
          hδ.trans (ceil_half_sqrt_eq_three_of_bounds (by decide) (by decide))
        subst hδ_eq
        have hm21 : orderOf (2 : ZMod 21) ≤ 6 := by simpa using hm_le
        exact dim_bchCode_zero_ge_half_sub_one (by decide) hcop (by decide) hβ (by omega)
      · have hs3 : 3 ≤ s := by omega
        have hδ_ge1 : 1 ≤ δ := by
          rw [hδ, Nat.one_le_ceil_iff]
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          positivity
        have hδ_lt : (δ : ℝ) < Real.sqrt (n : ℝ) / 2 + 1 := by
          rw [hδ]
          exact Nat.ceil_lt_add_one (by positivity)
        have hsqrt_gt : 3 * (s : ℝ) / 2 + 2 < Real.sqrt (n : ℝ) := family_two_sqrt_gt hs3 hn2
        have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg n)
        have hm_real : (orderOf (2 : ZMod n) : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hm_le
        have hprod_lt : (orderOf (2 : ZMod n) * δ : ℕ) < n - 1 := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
          have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
          have hquad : 3 * (s : ℝ) * (Real.sqrt (n : ℝ) / 2 + 1) < (n : ℝ) - 1 := by
            nlinarith
          have hreal_lt : ((orderOf (2 : ZMod n) * δ : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            nlinarith
          exact_mod_cast hreal_lt
        exact dim_bchCode_zero_ge_half_sub_one (by omega) hcop hδ_ge1 hβ hprod_lt.le

end FamiliesOneAndTwo

section CounterexampleNineteen

private lemma orderOf_two_zmod_nineteen : orderOf (2 : ZMod 19) = 18 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpdvd hpow ↦ ?_
  have hp_le : p ≤ 18 := Nat.le_of_dvd (by decide) hpdvd
  interval_cases p
  all_goals first
    | exact absurd hp (by decide)
    | exact absurd hpdvd (by decide)
    | exact absurd hpow (by decide)

private lemma cyclotomicCoset_nineteen_two_cases (x : ZMod 19) :
    x = 0 ∨ ZMod.cyclotomicCoset 19 2 x = Finset.univ.erase 0 := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    have hx_cop : x.val.Coprime 19 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hdvd ↦ hx0 (by
        have hlt := x.val_lt
        have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact ZMod.val_injective 19 (by simpa using hval0)))).symm
    have hx_unit : IsUnit x := by
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_iff_coprime x.val 19).mpr hx_cop
    have hcop : (2 : ℕ).Coprime 19 := by decide
    have hsub : ZMod.cyclotomicCoset 19 2 x ⊆ Finset.univ.erase 0 := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨fun hy0 ↦ ?_, Finset.mem_univ y⟩
      rcases ZMod.mem_cyclotomicCoset.mp hy with ⟨k, rfl⟩
      have hu2 : IsUnit ((2 : ZMod 19) ^ k) := ((ZMod.isUnit_iff_coprime 2 19).mpr hcop).pow k
      exact hx0 (hu2.mul_left_injective (by simpa using hy0))
    have h2_cast : ((2 : ℕ) : ZMod 19) = (2 : ZMod 19) := by norm_num
    have hcard : #(ZMod.cyclotomicCoset 19 2 x) = #(Finset.univ.erase (0 : ZMod 19)) := by
      rw [ZMod.card_cyclotomicCoset_of_isUnit hcop hx_unit, h2_cast, orderOf_two_zmod_nineteen]
      decide
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma bchDefiningSet_nineteen_cases (δ : ℕ) (b : ℤ) :
    Finset.univ.erase (0 : ZMod 19) ⊆ bchDefiningSet 2 19 δ b ∨
      bchDefiningSet 2 19 δ b ⊆ ({0} : Finset (ZMod 19)) := by
  by_cases hsub : bchDefiningSet 2 19 δ b ⊆ ({0} : Finset (ZMod 19))
  · exact Or.inr hsub
  · left
    rw [Finset.not_subset] at hsub
    obtain ⟨y, hyT, hy0⟩ := hsub
    rw [Finset.mem_singleton] at hy0
    rcases mem_bchDefiningSet.mp hyT with ⟨k, hk, hyk⟩
    rcases cyclotomicCoset_nineteen_two_cases ((b + k : ℤ) : ZMod 19) with h0 | huniv
    · rw [h0, ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hyk
      exact absurd hyk hy0
    · intro z hz
      rw [← huniv] at hz
      exact mem_bchDefiningSet.mpr ⟨k, hk, hz⟩

private lemma hammingMinDist_bchCode_nineteen_le_two_of_subset_zero {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {β : E} (hβ : IsPrimitiveRoot β 19) {δ : ℕ} {b : ℤ}
    (hsub : bchDefiningSet 2 19 δ b ⊆ ({0} : Finset (ZMod 19))) :
    (bchCode (ZMod 2) 19 β δ b : Set (Fin 19 → ZMod 2)).hammingMinDist ≤ 2 := by
  by_cases h0 : (0 : ZMod 19) ∈ bchDefiningSet 2 19 δ b
  · let S : Finset (ZMod 19) := {0, 1}
    have h01 : (0 : ZMod 19) ≠ 1 := by decide
    have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
    have hS_card : S.card = 2 := by simp [S, h01]
    have hmem : indicatorWord 19 (ZMod 2) S ∈ bchCode (ZMod 2) 19 β δ b := by
      rw [mem_bchCode_iff_forall_aeval_eq_zero (ZMod 2) hβ]
      intro i hi
      have hi0 : i = 0 := Finset.mem_singleton.mp (hsub hi)
      subst hi0
      rw [ZMod.val_zero, pow_zero, aeval_codewordToPoly_indicatorWord]
      simp only [S, Finset.sum_insert, Finset.mem_singleton, h01, not_false_eq_true,
        Finset.sum_singleton, ZMod.val_zero, pow_zero]
      have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod_two
      linear_combination h2
    calc (bchCode (ZMod 2) 19 β δ b : Set (Fin 19 → ZMod 2)).hammingMinDist
        ≤ hammingNorm (indicatorWord 19 (ZMod 2) S) :=
          Set.hammingMinDist_le_hammingNorm (bchCode (ZMod 2) 19 β δ b).zero_mem hmem
            (indicatorWord_ne_zero hS_ne)
      _ = 2 := by rw [hammingNorm_indicatorWord, hS_card]
  · let S : Finset (ZMod 19) := {0}
    have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
    have hS_card : S.card = 1 := by simp [S]
    have hmem : indicatorWord 19 (ZMod 2) S ∈ bchCode (ZMod 2) 19 β δ b := by
      rw [mem_bchCode_iff_forall_aeval_eq_zero (ZMod 2) hβ]
      intro i hi
      have hi0 : i = 0 := Finset.mem_singleton.mp (hsub hi)
      exact absurd (hi0 ▸ hi) h0
    calc (bchCode (ZMod 2) 19 β δ b : Set (Fin 19 → ZMod 2)).hammingMinDist
        ≤ hammingNorm (indicatorWord 19 (ZMod 2) S) :=
          Set.hammingMinDist_le_hammingNorm (bchCode (ZMod 2) 19 β δ b).zero_mem hmem
            (indicatorWord_ne_zero hS_ne)
      _ = 1 := by rw [hammingNorm_indicatorWord, hS_card]
      _ ≤ 2 := by decide

/-- **Counterexample for the third family at `(s, λ) = (18, 13797)`, `n = 19` (Example 7)**:
since `19 * 13797 = 2 ^ 18 - 1` and `orderOf (2 : ZMod 19) = 18`, there exist no `δ : ℕ` and
`b : ℤ` such that `bchCode (ZMod 2) 19 β δ b` simultaneously satisfies
`9 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 19 β δ b)` and
`Real.sqrt 19 / 2 ≤ (bchCode (ZMod 2) 19 β δ b).hammingMinDist`. -/
theorem example_open_problem_counterexample_nineteen {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 19) :
    ¬ ∃ (δ : ℕ) (b : ℤ),
      9 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 19 β δ b) ∧
        Real.sqrt 19 / 2 ≤
          ((bchCode (ZMod 2) 19 β δ b : Set (Fin 19 → ZMod 2)).hammingMinDist : ℝ) := by
  have h19 : 19 * 13797 = 2 ^ 18 - 1 := by decide
  rintro ⟨δ, b, hdim, hdist⟩
  rcases bchDefiningSet_nineteen_cases δ b with huniv | hsub
  · have hcard : 18 ≤ #(bchDefiningSet 2 19 δ b) := by
      have hle := Finset.card_le_card huniv
      have herase : #(Finset.univ.erase (0 : ZMod 19)) = 18 := by decide
      omega
    have hfin : Module.finrank (ZMod 2) (bchCode (ZMod 2) 19 β δ b) ≤ 1 := by
      rw [finrank_bchCode (ZMod 2) hβ δ b, ZMod.card]
      omega
    omega
  · have hd_le :
        ((bchCode (ZMod 2) 19 β δ b : Set (Fin 19 → ZMod 2)).hammingMinDist : ℝ) ≤ 2 := by
      exact_mod_cast hammingMinDist_bchCode_nineteen_le_two_of_subset_zero hβ hsub
    have hsqrt_gt : (2 : ℝ) < Real.sqrt 19 / 2 := by
      have : (4 : ℝ) < Real.sqrt 19 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    linarith

end CounterexampleNineteen

section FamilyThreeSufficient

/-- **Sufficient condition for Open Problem 8.4 in the third family (Section IV final theorem)**:
for `n ≥ 5`, `4 * n ≥ s ^ 2`, `λ > 1`, `n * λ = 2 ^ s - 1`, and `δ = Nat.ceil (Real.sqrt n / 2)`,
the binary BCH code `bchCode (ZMod 2) n β δ 0` simultaneously satisfies
`((n : ℝ) - 1) / 2 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0)` and
`Real.sqrt n / 2 ≤ (bchCode (ZMod 2) n β δ 0).hammingMinDist`. -/
theorem open_problem_family_three_sufficient {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n s lam δ : ℕ} [NeZero n] (hn : 5 ≤ n) (hns : s ^ 2 ≤ 4 * n)
    (hlam : 1 < lam) (hnlam : n * lam = 2 ^ s - 1)
    (hδ : δ = Nat.ceil (Real.sqrt (n : ℝ) / 2))
    {β : E} (hβ : IsPrimitiveRoot β n) :
    ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) ∧
      Real.sqrt (n : ℝ) / 2 ≤
        ((bchCode (ZMod 2) n β δ 0 : Set (Fin n → ZMod 2)).hammingMinDist : ℝ) := by
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    norm_num at hnlam
    omega
  have hdvd : n ∣ 2 ^ s - 1 := ⟨lam, hnlam.symm⟩
  have hcop : (2 : ℕ).Coprime n := coprime_two_of_dvd_two_pow_sub_one hs_pos hdvd
  have hm_le_s : orderOf (2 : ZMod n) ≤ s :=
    orderOf_two_zmod_le_of_dvd_two_pow_sub_one hs_pos hdvd
  have hm_pos : 1 ≤ orderOf (2 : ZMod n) := by
    have hcoe : (2 : ZMod n) = ((2 : ℕ) : ZMod n) := by norm_num
    rw [hcoe, ← ZMod.coe_unitOfCoprime 2 hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime 2 hcop)).orderOf_pos
  have hn_pos : 0 < n := by omega
  have hδ_ge1 : 1 ≤ δ := by
    rw [hδ, Nat.one_le_ceil_iff]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  have hδ_lt : (δ : ℝ) < Real.sqrt (n : ℝ) / 2 + 1 := by
    rw [hδ]
    exact Nat.ceil_lt_add_one (by positivity)
  have hhalf_lt : (((δ - 1) / 2 : ℕ) : ℝ) < Real.sqrt (n : ℝ) / 4 := by
    have h2_le : 2 * ((δ - 1) / 2) ≤ δ - 1 := by omega
    have h2_real : (2 * ((δ - 1) / 2) : ℕ) ≤ ((δ - 1 : ℕ) : ℝ) := by exact_mod_cast h2_le
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hδ_ge1, Nat.cast_one] at h2_real
    linarith
  have hs_le_two_sqrt : (s : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hns_real : (s : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hns
    have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hnonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hm_real_pos : (0 : ℝ) < (orderOf (2 : ZMod n) : ℝ) := by exact_mod_cast hm_pos
  have hm_real_le : (orderOf (2 : ZMod n) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hm_le_s
  have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_pos]
    exact_mod_cast hn_pos
  have hprod_lt_real :
      ((2 * (orderOf (2 : ZMod n) * ((δ - 1) / 2)) : ℕ) : ℝ) < (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 2 * (orderOf (2 : ZMod n) : ℝ) * (((δ - 1) / 2 : ℕ) : ℝ) <
        2 * (orderOf (2 : ZMod n) : ℝ) * (Real.sqrt (n : ℝ) / 4) := by
      nlinarith
    have h2 : 2 * (orderOf (2 : ZMod n) : ℝ) * (Real.sqrt (n : ℝ) / 4) ≤
        2 * (s : ℝ) * (Real.sqrt (n : ℝ) / 4) := by
      nlinarith
    have h3 : 2 * (s : ℝ) * (Real.sqrt (n : ℝ) / 4) ≤
        2 * (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 4) := by
      nlinarith
    linarith
  have hprod_lt : 2 * (orderOf (2 : ZMod n) * ((δ - 1) / 2)) < n := by
    exact_mod_cast hprod_lt_real
  have htwo : 2 * (orderOf (2 : ZMod n) * ((δ - 1) / 2)) ≤ n - 1 := by omega
  have hdim :
      ((n : ℝ) - 1) / 2 ≤ (Module.finrank (ZMod 2) (bchCode (ZMod 2) n β δ 0) : ℝ) :=
    finrank_bchCode_zero_ge_half_sub_one_of_two_mul_le (by omega) hcop hδ_ge1 hβ htwo
  exact ⟨hdim, hammingMinDist_bchCode_zero_ge_half_sqrt_of_dim hn hδ hβ hdim⟩

end FamilyThreeSufficient

end Papers.arxiv_2609_00532
