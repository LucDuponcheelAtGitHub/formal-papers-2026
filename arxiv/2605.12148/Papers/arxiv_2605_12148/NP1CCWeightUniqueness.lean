module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, Denis Krotov, Minjia Shi,
   Wenhao Song, "Closed Expressions for the Weight Distributions of Codes Associated with
   Perfect Codes", arXiv:2605.12148v1, https://arxiv.org/abs/2605.12148v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12148.Defs
import Papers.arxiv_2605_12148.DiamondCorrespondence
import Papers.arxiv_2605_12148.ParityAndBounds
import Papers.arxiv_2605_12148.PerfectAndExtendedWD
import Papers.arxiv_2605_12148.TypeCRealizations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness and Closed-Form Weight Distributions of NP1CCs

This module establishes the recurrence determining the weight distribution of any nearly perfect
`1`-covering code (`IsNP1CC`) from `(A₀, A₁)`, classifies the four low-weight profiles `WD1`–`WD4`
across zeroed and non-zeroed Types A, B, and C NP1CCs, proves the uniqueness and Type C
realizability theorem, and derives the Etzion–Vardy closed-form weight distributions for NP1CCs
(Theorem 6 and Theorem 7) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12148.weightDistribution_eq_of_isNP1CC_of_wt0_wt1`: any two NP1CCs of the
  same length agreeing on `weightDistribution 0` and `weightDistribution 1` have identical weight
  distributions.
* `Papers.arxiv_2605_12148.weightDistribution_zeroed_np1cc_cases`,
  `Papers.arxiv_2605_12148.weightDistribution_zeroed_typeA_low`,
  `Papers.arxiv_2605_12148.weightDistribution_zeroed_typeB_low`,
  `Papers.arxiv_2605_12148.weightDistribution_nonzeroed_np1cc_cases`,
  `Papers.arxiv_2605_12148.weightDistribution_nonzeroed_typeA_low`: low-weight `WD1`–`WD4`.
* `Papers.arxiv_2605_12148.thm_uniqueNP1CC`: uniqueness and Type C realizability of all four
  NP1CC weight distributions.
* `Papers.arxiv_2605_12148.thm_wd_npA_part1`,
  `Papers.arxiv_2605_12148.thm_wd_npA_part2`,
  `Papers.arxiv_2605_12148.thm_wd_npA`: closed-form weight distributions for `WD1` and `WD3`
  NP1CCs.
* `Papers.arxiv_2605_12148.thm_wd_npB_part1`,
  `Papers.arxiv_2605_12148.thm_wd_npB_part2`,
  `Papers.arxiv_2605_12148.thm_wd_npB`: closed-form weight distributions for `WD2` and `WD4`
  NP1CCs.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Theorem 4 (`WD_PC_AR.tex:506–574`): `weightDistribution_eq_of_isNP1CC_of_wt0_wt1`,
    low-weight profile classification `WD1`–`WD4`, `thm_uniqueNP1CC`.
  * Theorem 6 (`WD_PC_AR.tex:658–694`): `thm_wd_npA_part1`, `thm_wd_npA_part2`, `thm_wd_npA`.
  * Theorem 7 (`WD_PC_AR.tex:696–721`): `thm_wd_npB_part1`, `thm_wd_npB_part2`, `thm_wd_npB`.

## Formalization Notes

In Theorem 4 (`WD_PC_AR.tex:506–517`), Type C NP1CC realizability carries the sharp guard
`3 ≤ r` because no Type C `(4, 4)` NP1CC exists at `r = 2` (`not_isTypeCNP1CC_two` in
`Papers/arxiv_2605_12148/ErrataAndNonVacuity.lean`).
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Low-Weight, Parity-Extension, and Disjoint-Union Helpers -/

private theorem weightDistribution_zero_eq_zero_of_not_isZeroedCode {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (hz : ¬IsZeroedCode C) :
    C.weightDistribution 0 = 0 := by
  by_contra hne
  obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hne
  exact hz (isZeroedCode_iff.mpr (hammingNorm_eq_zero.mp hwc ▸ hc))

private theorem isZeroedCode_iff_weightDistribution_zero_eq_one {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} :
    IsZeroedCode C ↔ C.weightDistribution 0 = 1 := by
  refine ⟨fun h ↦ Set.weightDistribution_zero (isZeroedCode_iff.mp h), fun h ↦ ?_⟩
  by_contra hnz
  have h0 := weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz
  omega

/-- Having `weightDistribution 1 = 1` is equivalent to containing a unique weight-`1` word. -/
theorem weightDistribution_one_eq_one_iff_existsUnique {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} :
    C.weightDistribution 1 = 1 ↔ ∃! c : ι → ZMod 2, c ∈ C ∧ hammingNorm c = 1 := by
  rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨⟨c, hc, hw⟩, huniq⟩
    exact ⟨c, ⟨hc, hw⟩, fun y hy ↦ congrArg Subtype.val (huniq ⟨y, hy⟩)⟩
  · rintro ⟨c, ⟨hc, hw⟩, huniq⟩
    exact ⟨⟨c, hc, hw⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (huniq y hy)⟩

private theorem weightDistribution_union_of_disjoint {ι : Type*} [Fintype ι]
    {A B : Set (ι → ZMod 2)} (hdisj : Disjoint A B) (i : ℕ) :
    (A ∪ B).weightDistribution i = A.weightDistribution i + B.weightDistribution i := by
  classical
  have hA : A.Finite := Set.toFinite A
  have hB : B.Finite := Set.toFinite B
  have hAB : (A ∪ B).Finite := Set.toFinite (A ∪ B)
  rw [Set.weightDistribution_eq_card_filter hAB, Set.weightDistribution_eq_card_filter hA,
    Set.weightDistribution_eq_card_filter hB]
  have hto : hAB.toFinset = hA.toFinset ∪ hB.toFinset := by ext x; simp
  rw [hto, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp hdisj
    (hA.mem_toFinset.mp (Finset.mem_filter.mp hx₁).1)
    (hB.mem_toFinset.mp (Finset.mem_filter.mp hx₂).1)

private theorem isENP1CC_evenExtendCode {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) : IsENP1CC r (evenExtendCode C) :=
  isENP1CC_def r _ ▸ ⟨C, hC, Or.inl rfl⟩

private theorem isENP1CC_oddExtendCode {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) : IsENP1CC r (oddExtendCode C) :=
  isENP1CC_def r _ ▸ ⟨C, hC, Or.inr rfl⟩

private theorem eq_allOnesWord_of_hammingNorm_eq_card {ι : Type*} [Fintype ι] {y : ι → ZMod 2}
    (hy : hammingNorm y = Fintype.card ι) : y = allOnesWord ι := by
  have huniv : Finset.univ.filter (fun i : ι ↦ y i ≠ 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [hammingNorm] using hy)
  ext i
  have hne0 : y i ≠ 0 := by
    have hm : i ∈ Finset.univ.filter (fun j : ι ↦ y j ≠ 0) := by
      rw [huniv]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hm).2
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [allOnesWord_apply]
  exact h01 (y i) hne0

/-! ### 2. Weight-Distribution Uniqueness From `(A₀, A₁)` via ENP1CC Extensions -/

private theorem weightDistribution_evenExtendCode_eq_of_wt0_eq {r : ℕ}
    {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)} (hC₁ : IsNP1CC r C₁) (hC₂ : IsNP1CC r C₂)
    (hw0 : C₁.weightDistribution 0 = C₂.weightDistribution 0) :
    (evenExtendCode C₁).weightDistribution = (evenExtendCode C₂).weightDistribution := by
  by_cases hz₁ : IsZeroedCode C₁
  · have hz₂ : IsZeroedCode C₂ :=
      isZeroedCode_iff_weightDistribution_zero_eq_one.mpr
        (hw0.symm.trans (isZeroedCode_iff_weightDistribution_zero_eq_one.mp hz₁))
    exact (thm_WD_CR_E_zeroed_ENP1CC
      (isENP1CC_evenExtendCode hC₁) (isZeroedCode_evenExtendCode.mpr hz₁)
      (isENP1CC_evenExtendCode hC₂) (isZeroedCode_evenExtendCode.mpr hz₂)).1
  · have hnz₂ : ¬IsZeroedCode C₂ := fun h ↦
      hz₁ (isZeroedCode_iff_weightDistribution_zero_eq_one.mpr
        (hw0.trans (isZeroedCode_iff_weightDistribution_zero_eq_one.mp h)))
    exact weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq
      (isENP1CC_evenExtendCode hC₁) (fun h ↦ hz₁ (isZeroedCode_evenExtendCode.mp h))
      (isENP1CC_evenExtendCode hC₂) (fun h ↦ hnz₂ (isZeroedCode_evenExtendCode.mp h))
      (by rw [weightDistribution_evenExtendCode_of_odd C₁ (by decide),
        weightDistribution_evenExtendCode_of_odd C₂ (by decide)])

private theorem weightDistribution_oddExtendCode_eq_of_wt0_wt1_eq {r : ℕ}
    {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)} (hC₁ : IsNP1CC r C₁) (hC₂ : IsNP1CC r C₂)
    (hw0 : C₁.weightDistribution 0 = C₂.weightDistribution 0)
    (hw1 : C₁.weightDistribution 1 = C₂.weightDistribution 1) :
    (oddExtendCode C₁).weightDistribution = (oddExtendCode C₂).weightDistribution := by
  refine weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq
    (isENP1CC_oddExtendCode hC₁) (not_isZeroedCode_oddExtendCode C₁)
    (isENP1CC_oddExtendCode hC₂) (not_isZeroedCode_oddExtendCode C₂) ?_
  rw [weightDistribution_oddExtendCode_of_odd C₁ (by decide : Odd 1),
    weightDistribution_oddExtendCode_of_odd C₂ (by decide : Odd 1), hw0, hw1]

/-- Any two `(2 ^ r, M)` NP1CCs agreeing on `weightDistribution 0` and `weightDistribution 1`
have identical weight distributions. -/
theorem weightDistribution_eq_of_isNP1CC_of_wt0_wt1 {r : ℕ}
    {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)} (hC₁ : IsNP1CC r C₁) (hC₂ : IsNP1CC r C₂)
    (hw0 : C₁.weightDistribution 0 = C₂.weightDistribution 0)
    (hw1 : C₁.weightDistribution 1 = C₂.weightDistribution 1) :
    C₁.weightDistribution = C₂.weightDistribution := by
  funext i
  induction i with
  | zero => exact hw0
  | succ k ih =>
    rcases Nat.even_or_odd (k + 1) with hev | hodd
    · have heq := congrFun (weightDistribution_evenExtendCode_eq_of_wt0_eq hC₁ hC₂ hw0) (k + 1)
      rw [weightDistribution_evenExtendCode_of_even_pos C₁ hev (Nat.succ_pos k),
        weightDistribution_evenExtendCode_of_even_pos C₂ hev (Nat.succ_pos k),
        Nat.add_sub_cancel] at heq
      omega
    · have heq :=
        congrFun (weightDistribution_oddExtendCode_eq_of_wt0_wt1_eq hC₁ hC₂ hw0 hw1) (k + 1)
      rw [weightDistribution_oddExtendCode_of_odd C₁ hodd,
        weightDistribution_oddExtendCode_of_odd C₂ hodd, Nat.add_sub_cancel] at heq
      omega

/-! ### 3. Low-Weight Profiles `WD1`–`WD4` for NP1CCs -/

private theorem zeroed_wd1_of_partner_wt1 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C) {c' : Fin (2 ^ r) → ZMod 2}
    (hc' : c' ∈ C) (hwc' : hammingNorm c' = 1) :
    C.weightDistribution 0 = 1 ∧
      C.weightDistribution 1 = 1 ∧
      C.weightDistribution 2 = 0 := by
  obtain ⟨⟨p, ⟨hp, hdp⟩, huniq⟩, hge⟩ :=
    existsUnique_partner_of_isNP1CC hC (isZeroedCode_iff.mp hz)
  have hpeq : c' = p := huniq c' ⟨hc', Or.inl (by rw [hammingDist_zero_left, hwc'])⟩
  subst hpeq
  refine ⟨Set.weightDistribution_zero (isZeroedCode_iff.mp hz), ?_, ?_⟩
  · rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    exact ⟨⟨c', hc', hwc'⟩, fun ⟨y, hy, hwy⟩ ↦
      Subtype.ext (huniq y ⟨hy, Or.inl (by rw [hammingDist_zero_left, hwy])⟩)⟩
  · by_contra hne
    obtain ⟨y, hy, hwy⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hne
    have hy0 : y ≠ 0 := by rintro rfl; simp at hwy
    have hyc' : y ≠ c' := fun h ↦ by rw [h, hwc'] at hwy; omega
    have h3 := hge c' y hc' (by rw [hammingDist_zero_left]; exact Or.inl hwc') hy hy0 hyc'
    rw [hammingDist_zero_left, hwy] at h3
    omega

private theorem zeroed_wd2_of_partner_wt2 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C) {c' : Fin (2 ^ r) → ZMod 2}
    (hc' : c' ∈ C) (hwc' : hammingNorm c' = 2) :
    C.weightDistribution 0 = 1 ∧
      C.weightDistribution 1 = 0 ∧
      C.weightDistribution 2 = 1 := by
  obtain ⟨⟨p, ⟨hp, hdp⟩, huniq⟩, hge⟩ :=
    existsUnique_partner_of_isNP1CC hC (isZeroedCode_iff.mp hz)
  have hpeq : c' = p := huniq c' ⟨hc', Or.inr (by rw [hammingDist_zero_left, hwc'])⟩
  subst hpeq
  refine ⟨Set.weightDistribution_zero (isZeroedCode_iff.mp hz), ?_, ?_⟩
  · by_contra hne
    obtain ⟨y, hy, hwy⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hne
    have hy0 : y ≠ 0 := by rintro rfl; simp at hwy
    have hyc' : y ≠ c' := fun h ↦ by rw [h, hwc'] at hwy; omega
    have h3 := hge c' y hc' (by rw [hammingDist_zero_left]; exact Or.inr hwc') hy hy0 hyc'
    rw [hammingDist_zero_left, hwy] at h3
    omega
  · rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    exact ⟨⟨c', hc', hwc'⟩, fun ⟨y, hy, hwy⟩ ↦
      Subtype.ext (huniq y ⟨hy, Or.inr (by rw [hammingDist_zero_left, hwy])⟩)⟩

/-- Every zeroed NP1CC satisfies low-weight profile `WD1` `(1, 1, 0)` or `WD2` `(1, 0, 1)`. -/
theorem weightDistribution_zeroed_np1cc_cases {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C) :
    (C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 0) ∨
      (C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 ∧ C.weightDistribution 2 = 1) := by
  obtain ⟨⟨c', ⟨hc', hd⟩, -⟩, -⟩ := existsUnique_partner_of_isNP1CC hC (isZeroedCode_iff.mp hz)
  rw [hammingDist_zero_left] at hd
  rcases hd with h1 | h2
  · exact Or.inl (zeroed_wd1_of_partner_wt1 hC hz hc' h1)
  · exact Or.inr (zeroed_wd2_of_partner_wt2 hC hz hc' h2)

/-- Every zeroed Type A NP1CC satisfies low-weight profile `WD1`: `(A₀, A₁, A₂) = (1, 1, 0)`. -/
theorem weightDistribution_zeroed_typeA_low {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C) (hA : IsTypeANP1CC C) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 0 := by
  obtain ⟨⟨c', ⟨hc', hd⟩, -⟩, -⟩ := existsUnique_partner_of_isNP1CC hC (isZeroedCode_iff.mp hz)
  have h1 : hammingDist (0 : Fin (2 ^ r) → ZMod 2) c' = 1 :=
    ((isTypeANP1CC_def C).mp hA) ((areNP1CCPartners_def C 0 c').mpr
      ⟨isZeroedCode_iff.mp hz, hc', hd⟩)
  rw [hammingDist_zero_left] at h1
  exact zeroed_wd1_of_partner_wt1 hC hz hc' h1

/-- Every zeroed Type B NP1CC satisfies low-weight profile `WD2`: `(A₀, A₁, A₂) = (1, 0, 1)`. -/
theorem weightDistribution_zeroed_typeB_low {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C) (hB : IsTypeBNP1CC C) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 ∧ C.weightDistribution 2 = 1 := by
  obtain ⟨⟨c', ⟨hc', hd⟩, -⟩, -⟩ := existsUnique_partner_of_isNP1CC hC (isZeroedCode_iff.mp hz)
  have h2 : hammingDist (0 : Fin (2 ^ r) → ZMod 2) c' = 2 :=
    ((isTypeBNP1CC_def C).mp hB) ((areNP1CCPartners_def C 0 c').mpr
      ⟨isZeroedCode_iff.mp hz, hc', hd⟩)
  rw [hammingDist_zero_left] at h2
  exact zeroed_wd2_of_partner_wt2 hC hz hc' h2

/-- A zeroed NP1CC containing a weight-`1` word has `(A₀, A₁, A₂) = (1, 1, 0)`. -/
theorem weightDistribution_zeroed_of_exists_weight_one {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) (hz : IsZeroedCode C)
    (hex : ∃ c ∈ C, hammingNorm c = 1) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 0 := by
  obtain ⟨c, hc, hwc⟩ := hex
  exact zeroed_wd1_of_partner_wt1 hC hz hc hwc

/-- A zeroed NP1CC containing a weight-`2` word has `(A₀, A₁, A₂) = (1, 0, 1)`. -/
theorem weightDistribution_zeroed_of_exists_weight_two {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) (hz : IsZeroedCode C)
    (hex : ∃ c ∈ C, hammingNorm c = 2) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 ∧ C.weightDistribution 2 = 1 := by
  obtain ⟨c, hc, hwc⟩ := hex
  exact zeroed_wd2_of_partner_wt2 hC hz hc hwc

/-- Every non-zeroed NP1CC of length `2 ^ r` satisfies low-weight profile `WD3`
`(0, 1, 2 ^ (r - 1))` or `WD4` `(0, 2, 2 ^ (r - 1) - 1)`. -/
theorem weightDistribution_nonzeroed_np1cc_cases {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hnz : ¬IsZeroedCode C) :
    (C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 1 ∧
        C.weightDistribution 2 = 2 ^ (r - 1)) ∨
      (C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 2 ∧
        C.weightDistribution 2 = 2 ^ (r - 1) - 1) := by
  have h0 : C.weightDistribution 0 = 0 := weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz
  have hodd_cases := thm_WD_CR_E_nonzeroed_ENP1CC_cases (isENP1CC_oddExtendCode hC)
    (not_isZeroedCode_oddExtendCode C)
  have hodd1 : (oddExtendCode C).weightDistribution 1 = C.weightDistribution 1 := by
    rw [weightDistribution_oddExtendCode_of_odd C (by decide : Odd 1), h0, zero_add]
  have hodd2 : (oddExtendCode C).weightDistribution 2 = 0 :=
    weightDistribution_oddExtendCode_of_even C (by decide : Even 2)
  have hev_cases := thm_WD_CR_E_nonzeroed_ENP1CC_cases (isENP1CC_evenExtendCode hC)
    (fun h ↦ hnz (isZeroedCode_evenExtendCode.mp h))
  have hev1 : (evenExtendCode C).weightDistribution 1 = 0 :=
    weightDistribution_evenExtendCode_of_odd C (by decide : Odd 1)
  have hev2 : (evenExtendCode C).weightDistribution 2 =
      C.weightDistribution 1 + C.weightDistribution 2 :=
    weightDistribution_evenExtendCode_of_even_pos C (by decide : Even 2) (by decide : 0 < 2)
  have hsum : C.weightDistribution 1 + C.weightDistribution 2 = 2 ^ (r - 1) + 1 := by
    rcases hev_cases with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · omega
    · omega
    · linarith
  have hw1_cases : C.weightDistribution 1 = 1 ∨ C.weightDistribution 1 = 2 := by
    rcases hodd_cases with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · exact Or.inl (hodd1.symm.trans h1)
    · exact Or.inr (hodd1.symm.trans h1)
    · have : 0 < 2 ^ (r - 1) + 1 := by positivity
      omega
  rcases hw1_cases with h1 | h1
  · left; exact ⟨h0, h1, by omega⟩
  · right; exact ⟨h0, h1, by omega⟩

/-- Every non-zeroed Type A NP1CC satisfies low-weight profile `WD3`:
`(A₀, A₁, A₂) = (0, 1, 2 ^ (r - 1))`. -/
theorem weightDistribution_nonzeroed_typeA_low {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hnz : ¬IsZeroedCode C) (hA : IsTypeANP1CC C) :
    C.weightDistribution 0 = 0 ∧
      C.weightDistribution 1 = 1 ∧
      C.weightDistribution 2 = 2 ^ (r - 1) := by
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  obtain ⟨E₀, E₁, hE₀, hE₁, hCE⟩ := (lem_TypeA hr).mp ⟨hC, hA⟩
  have ⟨_, hev0, _⟩ :=
    (isExtendedPerfectCode_iff_even_minDist hr).mp (isEvenTranslateExtendedPerfectCode_iff.mp hE₀)
  have ⟨_, hodd1, hmin1⟩ :=
    (isOddTranslateExtendedPerfectCode_iff_odd_minDist hr).mp hE₁
  have hsub : ({c ∈ C | hammingNorm c = 1} : Set (Fin (2 ^ r) → ZMod 2)).Subsingleton := by
    rintro c₁ ⟨hc₁, hw₁⟩ c₂ ⟨hc₂, hw₂⟩
    rw [hCE] at hc₁ hc₂
    have hc₁_E₁ : c₁ ∈ E₁ := by
      rcases hc₁ with hc₀ | hc₁'
      · exfalso
        have he := hev0 c₁ hc₀
        rw [hw₁] at he
        exact absurd he (by decide)
      · exact hc₁'
    have hc₂_E₁ : c₂ ∈ E₁ := by
      rcases hc₂ with hc₀ | hc₂'
      · exfalso
        have he := hev0 c₂ hc₀
        rw [hw₂] at he
        exact absurd he (by decide)
      · exact hc₂'
    by_contra hne
    have h4 : 4 ≤ hammingDist c₁ c₂ := hmin1.trans (Set.hammingMinDist_le hc₁_E₁ hc₂_E₁ hne)
    have htri : hammingDist c₁ c₂ ≤ 2 := by
      calc hammingDist c₁ c₂
          ≤ hammingDist c₁ 0 + hammingDist 0 c₂ := hammingDist_triangle c₁ 0 c₂
        _ = hammingNorm c₁ + hammingNorm c₂ := by
          rw [hammingDist_zero_right, hammingDist_zero_left]
        _ = 2 := by omega
    omega
  have hle1 : C.weightDistribution 1 ≤ 1 := by
    rw [Set.weightDistribution_def]
    change ({c ∈ C | hammingNorm c = 1} : Set (Fin (2 ^ r) → ZMod 2)).ncard ≤ 1
    by_contra hlt
    have h1 : 1 < ({c ∈ C | hammingNorm c = 1} : Set (Fin (2 ^ r) → ZMod 2)).ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Set.one_lt_ncard_iff_nontrivial.mp h1
    exact hab (hsub ha hb)
  rcases weightDistribution_nonzeroed_np1cc_cases hC hnz with h | h
  · exact h
  · omega

/-- An NP1CC containing two distinct codewords of weight `1` is non-zeroed and has `A₁ = 2`. -/
theorem not_isZeroedCode_and_weightDistribution_one_eq_two_of_exists_two_wt1 {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C)
    (hex : ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ hammingNorm c₁ = 1 ∧ hammingNorm c₂ = 1) :
    ¬IsZeroedCode C ∧ C.weightDistribution 1 = 2 := by
  rcases hex with ⟨c₁, hc₁, c₂, hc₂, hne, hw1, hw2⟩
  have hsub : ({c₁, c₂} : Set (Fin (2 ^ r) → ZMod 2)) ⊆ {c ∈ C | hammingNorm c = 1} := by
    intro c hc
    rcases hc with rfl | rfl
    exacts [⟨hc₁, hw1⟩, ⟨hc₂, hw2⟩]
  have hle2 : 2 ≤ C.weightDistribution 1 := by
    rw [Set.weightDistribution_def]
    change 2 ≤ ({c ∈ C | hammingNorm c = 1} : Set (Fin (2 ^ r) → ZMod 2)).ncard
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hnz : ¬IsZeroedCode C := by
    intro hz
    rcases weightDistribution_zeroed_np1cc_cases hC hz with h | h <;> omega
  refine ⟨hnz, ?_⟩
  rcases weightDistribution_nonzeroed_np1cc_cases hC hnz with h | h
  · omega
  · exact h.2.1

/-- For an NP1CC, `weightDistribution 1 = 2` is equivalent to containing two distinct codewords of
weight `1`. -/
theorem weightDistribution_one_eq_two_iff_exists_two_of_isNP1CC {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) :
    C.weightDistribution 1 = 2 ↔
      ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ hammingNorm c₁ = 1 ∧ hammingNorm c₂ = 1 := by
  constructor
  · intro hw1
    rw [Set.weightDistribution_def] at hw1
    change ({c ∈ C | hammingNorm c = 1} : Set (Fin (2 ^ r) → ZMod 2)).ncard = 2 at hw1
    obtain ⟨c₁, c₂, hne, heq⟩ := Set.ncard_eq_two.mp hw1
    have hc₁ : c₁ ∈ {c ∈ C | hammingNorm c = 1} := by rw [heq]; simp
    have hc₂ : c₂ ∈ {c ∈ C | hammingNorm c = 1} := by rw [heq]; simp
    exact ⟨c₁, hc₁.1, c₂, hc₂.1, hne, hc₁.2, hc₂.2⟩
  · exact fun hex ↦
      (not_isZeroedCode_and_weightDistribution_one_eq_two_of_exists_two_wt1 hC hex).2

/-- Any NP1CC with `weightDistribution 1 = 2` is non-zeroed and cannot be of Type A (hence is of
Type B or Type C). -/
theorem not_isZeroedCode_and_typeBC_of_weightDistribution_one_eq_two {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) (hw1 : C.weightDistribution 1 = 2) :
    ¬IsZeroedCode C ∧ (IsTypeBNP1CC C ∨ IsTypeCNP1CC C) := by
  have hnz : ¬IsZeroedCode C := by
    intro hz
    rcases weightDistribution_zeroed_np1cc_cases hC hz with h | h <;> omega
  refine ⟨hnz, ?_⟩
  by_cases hB : IsTypeBNP1CC C
  · exact Or.inl hB
  · right
    rw [isTypeCNP1CC_def]
    refine ⟨fun hA ↦ ?_, hB⟩
    have := (weightDistribution_nonzeroed_typeA_low hC hnz hA).2.1
    omega

/-! ### 4. Uniqueness and Type C Realization -/

private theorem exists_weight_one_of_weightDistribution_one_eq_one {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (hw1 : C.weightDistribution 1 = 1) :
    ∃ c ∈ C, hammingNorm c = 1 :=
  let ⟨c, hc, _⟩ := weightDistribution_one_eq_one_iff_existsUnique.mp hw1
  ⟨c, hc⟩

private theorem exists_weight_two_of_weightDistribution_two_eq_one {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (hw2 : C.weightDistribution 2 = 1) :
    ∃ c ∈ C, hammingNorm c = 2 := by
  have hne : C.weightDistribution 2 ≠ 0 := by rw [hw2]; decide
  obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hne
  exact ⟨c, hc, hwc⟩

/-- Uniqueness for `WD1`: any two zeroed NP1CCs of Type A or of Type C with a weight-`1` word
share the same weight distribution. -/
theorem thm_uniqueNP1CC_wd1 {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)}
    (hC₁ : IsNP1CC r C₁) (hz₁ : IsZeroedCode C₁)
    (ht₁ : IsTypeANP1CC C₁ ∨ (IsTypeCNP1CC C₁ ∧ ∃ c ∈ C₁, hammingNorm c = 1))
    (hC₂ : IsNP1CC r C₂) (hz₂ : IsZeroedCode C₂)
    (ht₂ : IsTypeANP1CC C₂ ∨ (IsTypeCNP1CC C₂ ∧ ∃ c ∈ C₂, hammingNorm c = 1)) :
    C₁.weightDistribution = C₂.weightDistribution := by
  have low₁ : C₁.weightDistribution 0 = 1 ∧ C₁.weightDistribution 1 = 1 := by
    rcases ht₁ with hA | ⟨_, hex⟩
    · exact ⟨(weightDistribution_zeroed_typeA_low hC₁ hz₁ hA).1,
        (weightDistribution_zeroed_typeA_low hC₁ hz₁ hA).2.1⟩
    · exact ⟨(weightDistribution_zeroed_of_exists_weight_one hC₁ hz₁ hex).1,
        (weightDistribution_zeroed_of_exists_weight_one hC₁ hz₁ hex).2.1⟩
  have low₂ : C₂.weightDistribution 0 = 1 ∧ C₂.weightDistribution 1 = 1 := by
    rcases ht₂ with hA | ⟨_, hex⟩
    · exact ⟨(weightDistribution_zeroed_typeA_low hC₂ hz₂ hA).1,
        (weightDistribution_zeroed_typeA_low hC₂ hz₂ hA).2.1⟩
    · exact ⟨(weightDistribution_zeroed_of_exists_weight_one hC₂ hz₂ hex).1,
        (weightDistribution_zeroed_of_exists_weight_one hC₂ hz₂ hex).2.1⟩
  exact weightDistribution_eq_of_isNP1CC_of_wt0_wt1 hC₁ hC₂
    (low₁.1.trans low₂.1.symm) (low₁.2.trans low₂.2.symm)

/-- Uniqueness for `WD2`: any two zeroed NP1CCs of Type B or of Type C with a weight-`2` word
share the same weight distribution. -/
theorem thm_uniqueNP1CC_wd2 {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)}
    (hC₁ : IsNP1CC r C₁) (hz₁ : IsZeroedCode C₁)
    (ht₁ : IsTypeBNP1CC C₁ ∨ (IsTypeCNP1CC C₁ ∧ ∃ c ∈ C₁, hammingNorm c = 2))
    (hC₂ : IsNP1CC r C₂) (hz₂ : IsZeroedCode C₂)
    (ht₂ : IsTypeBNP1CC C₂ ∨ (IsTypeCNP1CC C₂ ∧ ∃ c ∈ C₂, hammingNorm c = 2)) :
    C₁.weightDistribution = C₂.weightDistribution := by
  have low₁ : C₁.weightDistribution 0 = 1 ∧ C₁.weightDistribution 1 = 0 := by
    rcases ht₁ with hB | ⟨_, hex⟩
    · exact ⟨(weightDistribution_zeroed_typeB_low hC₁ hz₁ hB).1,
        (weightDistribution_zeroed_typeB_low hC₁ hz₁ hB).2.1⟩
    · exact ⟨(weightDistribution_zeroed_of_exists_weight_two hC₁ hz₁ hex).1,
        (weightDistribution_zeroed_of_exists_weight_two hC₁ hz₁ hex).2.1⟩
  have low₂ : C₂.weightDistribution 0 = 1 ∧ C₂.weightDistribution 1 = 0 := by
    rcases ht₂ with hB | ⟨_, hex⟩
    · exact ⟨(weightDistribution_zeroed_typeB_low hC₂ hz₂ hB).1,
        (weightDistribution_zeroed_typeB_low hC₂ hz₂ hB).2.1⟩
    · exact ⟨(weightDistribution_zeroed_of_exists_weight_two hC₂ hz₂ hex).1,
        (weightDistribution_zeroed_of_exists_weight_two hC₂ hz₂ hex).2.1⟩
  exact weightDistribution_eq_of_isNP1CC_of_wt0_wt1 hC₁ hC₂
    (low₁.1.trans low₂.1.symm) (low₁.2.trans low₂.2.symm)

/-- Uniqueness for `WD3`: any two non-zeroed NP1CCs of Type A, or of Type B or C with exactly
one weight-`1` word, share the same weight distribution. -/
theorem thm_uniqueNP1CC_wd3 {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)}
    (hC₁ : IsNP1CC r C₁) (hnz₁ : ¬IsZeroedCode C₁)
    (ht₁ : IsTypeANP1CC C₁ ∨ ((IsTypeBNP1CC C₁ ∨ IsTypeCNP1CC C₁) ∧ C₁.weightDistribution 1 = 1))
    (hC₂ : IsNP1CC r C₂) (hnz₂ : ¬IsZeroedCode C₂)
    (ht₂ : IsTypeANP1CC C₂ ∨
      ((IsTypeBNP1CC C₂ ∨ IsTypeCNP1CC C₂) ∧ C₂.weightDistribution 1 = 1)) :
    C₁.weightDistribution = C₂.weightDistribution := by
  have hw0₁ : C₁.weightDistribution 0 = 0 :=
    weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz₁
  have hw0₂ : C₂.weightDistribution 0 = 0 :=
    weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz₂
  have hw1₁ : C₁.weightDistribution 1 = 1 := by
    rcases ht₁ with hA | ⟨_, h1⟩
    · exact (weightDistribution_nonzeroed_typeA_low hC₁ hnz₁ hA).2.1
    · exact h1
  have hw1₂ : C₂.weightDistribution 1 = 1 := by
    rcases ht₂ with hA | ⟨_, h1⟩
    · exact (weightDistribution_nonzeroed_typeA_low hC₂ hnz₂ hA).2.1
    · exact h1
  exact weightDistribution_eq_of_isNP1CC_of_wt0_wt1 hC₁ hC₂
    (hw0₁.trans hw0₂.symm) (hw1₁.trans hw1₂.symm)

/-- Uniqueness for `WD4`: any two NP1CCs with `weightDistribution 1 = 2` (in particular,
non-zeroed Type B or Type C NP1CCs with two weight-`1` words) share the same weight
distribution. -/
theorem thm_uniqueNP1CC_wd4 {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)}
    (hC₁ : IsNP1CC r C₁) (hw1₁ : C₁.weightDistribution 1 = 2)
    (hC₂ : IsNP1CC r C₂) (hw1₂ : C₂.weightDistribution 1 = 2) :
    C₁.weightDistribution = C₂.weightDistribution := by
  have hnz₁ := (not_isZeroedCode_and_typeBC_of_weightDistribution_one_eq_two hC₁ hw1₁).1
  have hnz₂ := (not_isZeroedCode_and_typeBC_of_weightDistribution_one_eq_two hC₂ hw1₂).1
  exact weightDistribution_eq_of_isNP1CC_of_wt0_wt1 hC₁ hC₂
    ((weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz₁).trans
      (weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz₂).symm)
    (hw1₁.trans hw1₂.symm)

/-- Uniqueness and Type C realizability for all four NP1CC weight
distributions `WD1`–`WD4` at length `2 ^ r` (`2 ≤ r`), with Type C realizations for `3 ≤ r`. -/
theorem thm_uniqueNP1CC (r : ℕ) (hr : 2 ≤ r) :
    ((∃ C_A : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_A ∧ IsZeroedCode C_A ∧ IsTypeANP1CC C_A ∧
        C_A.weightDistribution 0 = 1 ∧ C_A.weightDistribution 1 = 1 ∧
        C_A.weightDistribution 2 = 0) ∧
      (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)⦄,
        IsNP1CC r C₁ → IsZeroedCode C₁ →
          (IsTypeANP1CC C₁ ∨ (IsTypeCNP1CC C₁ ∧ ∃ c ∈ C₁, hammingNorm c = 1)) →
        IsNP1CC r C₂ → IsZeroedCode C₂ →
          (IsTypeANP1CC C₂ ∨ (IsTypeCNP1CC C₂ ∧ ∃ c ∈ C₂, hammingNorm c = 1)) →
        C₁.weightDistribution = C₂.weightDistribution) ∧
      (3 ≤ r → ∃ C_C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_C ∧ IsZeroedCode C_C ∧
        IsTypeCNP1CC C_C ∧ ∃ c ∈ C_C, hammingNorm c = 1)) ∧
    ((∃ C_B : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_B ∧ IsZeroedCode C_B ∧ IsTypeBNP1CC C_B ∧
        C_B.weightDistribution 0 = 1 ∧ C_B.weightDistribution 1 = 0 ∧
        C_B.weightDistribution 2 = 1) ∧
      (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)⦄,
        IsNP1CC r C₁ → IsZeroedCode C₁ →
          (IsTypeBNP1CC C₁ ∨ (IsTypeCNP1CC C₁ ∧ ∃ c ∈ C₁, hammingNorm c = 2)) →
        IsNP1CC r C₂ → IsZeroedCode C₂ →
          (IsTypeBNP1CC C₂ ∨ (IsTypeCNP1CC C₂ ∧ ∃ c ∈ C₂, hammingNorm c = 2)) →
        C₁.weightDistribution = C₂.weightDistribution) ∧
      (3 ≤ r → ∃ C_C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_C ∧ IsZeroedCode C_C ∧
        IsTypeCNP1CC C_C ∧ ∃ c ∈ C_C, hammingNorm c = 2)) ∧
    ((∃ C_A : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_A ∧ ¬IsZeroedCode C_A ∧ IsTypeANP1CC C_A ∧
        C_A.weightDistribution 0 = 0 ∧ C_A.weightDistribution 1 = 1 ∧
        C_A.weightDistribution 2 = 2 ^ (r - 1)) ∧
      (∃ C_B : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_B ∧ ¬IsZeroedCode C_B ∧ IsTypeBNP1CC C_B ∧
        C_B.weightDistribution 1 = 1) ∧
      (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)⦄,
        IsNP1CC r C₁ → ¬IsZeroedCode C₁ →
          (IsTypeANP1CC C₁ ∨
            ((IsTypeBNP1CC C₁ ∨ IsTypeCNP1CC C₁) ∧ C₁.weightDistribution 1 = 1)) →
        IsNP1CC r C₂ → ¬IsZeroedCode C₂ →
          (IsTypeANP1CC C₂ ∨
            ((IsTypeBNP1CC C₂ ∨ IsTypeCNP1CC C₂) ∧ C₂.weightDistribution 1 = 1)) →
        C₁.weightDistribution = C₂.weightDistribution) ∧
      (3 ≤ r → ∃ C_C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_C ∧ ¬IsZeroedCode C_C ∧
        IsTypeCNP1CC C_C ∧ C_C.weightDistribution 1 = 1)) ∧
    ((∃ C_B : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_B ∧ ¬IsZeroedCode C_B ∧ IsTypeBNP1CC C_B ∧
        C_B.weightDistribution 0 = 0 ∧ C_B.weightDistribution 1 = 2 ∧
        C_B.weightDistribution 2 = 2 ^ (r - 1) - 1) ∧
      (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r) → ZMod 2)⦄,
        IsNP1CC r C₁ → C₁.weightDistribution 1 = 2 →
        IsNP1CC r C₂ → C₂.weightDistribution 1 = 2 →
        C₁.weightDistribution = C₂.weightDistribution) ∧
      (3 ≤ r → ∃ C_C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C_C ∧ ¬IsZeroedCode C_C ∧
        IsTypeCNP1CC C_C ∧ C_C.weightDistribution 1 = 2)) := by
  refine ⟨⟨⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, isZeroedCode_modelTypeAZeroed r,
      isTypeANP1CC_modelTypeAZeroed r, weightDistribution_modelTypeAZeroed_zero r,
      weightDistribution_modelTypeAZeroed_one r, weightDistribution_modelTypeAZeroed_two r⟩,
    fun _ _ h1 hz1 ht1 h2 hz2 ht2 ↦ thm_uniqueNP1CC_wd1 h1 hz1 ht1 h2 hz2 ht2,
    fun hr3 ↦ ⟨modelTypeCZeroed1 r, isNP1CC_modelTypeCZeroed1 hr,
      isZeroedCode_modelTypeCZeroed1 r, isTypeCNP1CC_modelTypeCZeroed1 hr3,
      exists_weight_one_of_weightDistribution_one_eq_one
        (weightDistribution_modelTypeCZeroed1_one r)⟩⟩,
    ⟨⟨modelTypeBZeroed r, isNP1CC_modelTypeBZeroed hr, isZeroedCode_modelTypeBZeroed r,
      isTypeBNP1CC_modelTypeBZeroed (by omega), weightDistribution_modelTypeBZeroed_zero r,
      weightDistribution_modelTypeBZeroed_one r,
      weightDistribution_modelTypeBZeroed_two (by omega)⟩,
    fun _ _ h1 hz1 ht1 h2 hz2 ht2 ↦ thm_uniqueNP1CC_wd2 h1 hz1 ht1 h2 hz2 ht2,
    fun hr3 ↦ ⟨modelTypeCZeroed2 r, isNP1CC_modelTypeCZeroed2 hr3,
      isZeroedCode_modelTypeCZeroed2 hr3, isTypeCNP1CC_modelTypeCZeroed2 hr3,
      exists_weight_two_of_weightDistribution_two_eq_one
        (weightDistribution_modelTypeCZeroed2_two hr3)⟩⟩,
    ⟨⟨modelTypeANonzeroed r, isNP1CC_modelTypeANonzeroed hr,
      not_isZeroedCode_modelTypeANonzeroed r, isTypeANP1CC_modelTypeANonzeroed hr,
      weightDistribution_modelTypeANonzeroed_zero r,
      weightDistribution_modelTypeANonzeroed_one (by omega),
      weightDistribution_modelTypeANonzeroed_two hr⟩,
    ⟨modelTypeBNZ1 r, isNP1CC_modelTypeBNZ1 hr, not_isZeroedCode_modelTypeBNZ1 r,
      isTypeBNP1CC_modelTypeBNZ1 hr, weightDistribution_modelTypeBNZ1_one hr⟩,
    fun _ _ h1 hnz1 ht1 h2 hnz2 ht2 ↦ thm_uniqueNP1CC_wd3 h1 hnz1 ht1 h2 hnz2 ht2,
    fun hr3 ↦ ⟨modelTypeCNonzeroed1 r, isNP1CC_modelTypeCNonzeroed1 hr3,
      not_isZeroedCode_modelTypeCNonzeroed1 r, isTypeCNP1CC_modelTypeCNonzeroed1 hr3,
      weightDistribution_modelTypeCNonzeroed1_one hr3⟩⟩,
    ⟨⟨modelTypeBNZ2 r, isNP1CC_modelTypeBNZ2 hr, not_isZeroedCode_modelTypeBNZ2 r,
      isTypeBNP1CC_modelTypeBNZ2 hr, weightDistribution_modelTypeBNZ2_zero r,
      weightDistribution_modelTypeBNZ2_one (by omega), weightDistribution_modelTypeBNZ2_two hr⟩,
    fun _ _ h1 hw1 h2 hw2 ↦ thm_uniqueNP1CC_wd4 h1 hw1 h2 hw2,
    fun hr3 ↦ ⟨modelTypeCNonzeroed2 r, isNP1CC_modelTypeCNonzeroed2 hr3,
      not_isZeroedCode_modelTypeCNonzeroed2 r, isTypeCNP1CC_modelTypeCNonzeroed2 hr3,
      weightDistribution_modelTypeCNonzeroed2_one hr3⟩⟩⟩

/-! ### 5. Closed-Form Weight Distributions for `WD1` and `WD3` -/

private theorem betaVal_pow_top_add_pred {r : ℕ} (hr : 2 ≤ r) :
    betaVal r (2 ^ r) + betaVal r (2 ^ r - 1) = 0 := by
  have hpow : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hdvd4 : 4 ∣ 2 ^ r := by
    rw [show r = (r - 2) + 2 by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
    exact dvd_mul_left 4 _
  have hmod3 : (2 ^ r - 1) % 4 = 3 := by omega
  have hpow2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hdiv2 : (2 ^ r - 1) / 2 = 2 ^ (r - 1) - 1 := by omega
  have hdelta : deltaVal (2 ^ (r - 1) - 1) (2 ^ r - 1) = 1 := by
    rw [deltaVal_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hmod3) h),
      hdiv2, Nat.choose_self]
    rfl
  have hhi : betaVal r (2 ^ r) = 0 := by
    rw [betaVal_def, Nat.choose_eq_zero_of_lt (by omega : 2 ^ r - 1 < 2 ^ r)]
    have hpow2' : 2 * (2 ^ (r - 1) - 1) + 1 = 2 ^ r - 1 := by
      have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      omega
    have hdiv_gt : 2 ^ (r - 1) - 1 < (2 ^ r) / 2 := by omega
    simp [deltaVal_def, Nat.choose_eq_zero_of_lt hdiv_gt]
  have hpred : betaVal r (2 ^ r - 1) = 0 := by
    rw [betaVal_def, Nat.choose_self, hdelta]
    norm_num
  rw [hhi, hpred, add_zero]

/-- Closed-form weight distribution for zeroed Type A NP1CCs and zeroed Type C NP1CCs with a
weight-`1` word (Theorem 6, Part 1). -/
theorem thm_wd_npA_part1 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C)
    (htype : IsTypeANP1CC C ∨ (IsTypeCNP1CC C ∧ ∃ c ∈ C, hammingNorm c = 1)) :
    C.weightDistribution 0 = 1 ∧
      C.weightDistribution (2 ^ r) = 1 ∧
      (∀ i : ℕ, Even i → 0 < i →
        (C.weightDistribution i : ℚ) = alphaVal r i + alphaVal r (i - 1) ∧
          (C.weightDistribution i : ℚ) =
            (((2 ^ r).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
              ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
      ∀ i : ℕ, Odd i →
        (C.weightDistribution i : ℚ) = ((2 ^ r).choose i : ℚ) / (2 ^ r : ℚ) := by
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  have hmod_eq : C.weightDistribution = (modelTypeAZeroed r).weightDistribution :=
    thm_uniqueNP1CC_wd1 hC hz htype (isNP1CC_modelTypeAZeroed hr)
      (isZeroedCode_modelTypeAZeroed r) (Or.inl (isTypeANP1CC_modelTypeAZeroed r))
  obtain ⟨E₀, E₁, hE₀, hE₁, hU⟩ :=
    (lem_TypeA hr).mp ⟨isNP1CC_modelTypeAZeroed hr, isTypeANP1CC_modelTypeAZeroed r⟩
  have hE₀_ext : IsExtendedPerfectCode r E₀ := isEvenTranslateExtendedPerfectCode_iff.mp hE₀
  have ⟨_, hev0, _⟩ := (isExtendedPerfectCode_iff_even_minDist hr).mp hE₀_ext
  have ⟨_, hodd1, _⟩ := (isOddTranslateExtendedPerfectCode_iff_odd_minDist hr).mp hE₁
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦
    (Nat.not_even_iff_odd.mpr (hodd1 x hx₁)) (hev0 x hx₀)
  have hsplit : ∀ i : ℕ, C.weightDistribution i =
      E₀.weightDistribution i + E₁.weightDistribution i := fun i ↦ by
    rw [hmod_eq, hU, weightDistribution_union_of_disjoint hdisj i]
  have hz0 : IsZeroedCode E₀ := by
    have h0mod := isZeroedCode_iff.mp (isZeroedCode_modelTypeAZeroed r)
    rw [hU] at h0mod
    rcases h0mod with h | h
    · exact isZeroedCode_iff.mpr h
    · exfalso; have ho := hodd1 0 h; simp at ho
  obtain ⟨hE0_0, hE0_odd, hE0_ev⟩ := thm_wd_extended_perfect_zeroed hr hE₀_ext hz0
  obtain ⟨hE1_ev, hE1_odd⟩ := thm_wd_extended_perfect_odd_translate hr hE₁
  have htop : C.weightDistribution (2 ^ r) = 1 := by
    rw [hmod_eq, Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨allOnesWord (Fin (2 ^ r)), allOnesWord_mem_modelTypeAZeroed hr, ?_⟩, ?_⟩
    · rw [hammingNorm_allOnesWord, Fintype.card_fin]
    · rintro ⟨y, -, hwy⟩
      exact Subtype.ext
        (eq_allOnesWord_of_hammingNorm_eq_card (by simpa [Fintype.card_fin] using hwy))
  refine ⟨by rw [hsplit 0, hE0_0, hE1_ev 0 (by decide)], htop, fun i hi_ev hi_pos ↦ ?_,
    fun i hi_odd ↦ ?_⟩
  · rw [hsplit i, hE1_ev i hi_ev, add_zero]
    exact hE0_ev i hi_ev hi_pos
  · rw [hsplit i, hE0_odd i hi_odd, zero_add]
    exact (hE1_odd i hi_odd).2

/-- Closed-form weight distribution for non-zeroed Type A NP1CCs and non-zeroed Type B or Type C
NP1CCs with a single weight-`1` word (Theorem 6, Part 2). -/
theorem thm_wd_npA_part2 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hnz : ¬IsZeroedCode C)
    (htype : IsTypeANP1CC C ∨ ((IsTypeBNP1CC C ∨ IsTypeCNP1CC C) ∧ C.weightDistribution 1 = 1)) :
    C.weightDistribution 0 = 0 ∧
      C.weightDistribution (2 ^ r) = 0 ∧
      (∀ i : ℕ, Even i → 0 < i →
        (C.weightDistribution i : ℚ) = betaVal r i + betaVal r (i - 1) ∧
          (C.weightDistribution i : ℚ) =
            (((2 ^ r).choose i : ℚ) -
              ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
      ∀ i : ℕ, Odd i →
        (C.weightDistribution i : ℚ) = ((2 ^ r).choose i : ℚ) / (2 ^ r : ℚ) := by
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  have hmod_eq : C.weightDistribution = (modelTypeANonzeroed r).weightDistribution :=
    thm_uniqueNP1CC_wd3 hC hnz htype (isNP1CC_modelTypeANonzeroed hr)
      (not_isZeroedCode_modelTypeANonzeroed r) (Or.inl (isTypeANP1CC_modelTypeANonzeroed hr))
  obtain ⟨E₀, E₁, hE₀, hE₁, hU⟩ :=
    (lem_TypeA hr).mp ⟨isNP1CC_modelTypeANonzeroed hr, isTypeANP1CC_modelTypeANonzeroed hr⟩
  have hE₀_ext : IsExtendedPerfectCode r E₀ := isEvenTranslateExtendedPerfectCode_iff.mp hE₀
  have ⟨_, hev0, _⟩ := (isExtendedPerfectCode_iff_even_minDist hr).mp hE₀_ext
  have ⟨_, hodd1, _⟩ := (isOddTranslateExtendedPerfectCode_iff_odd_minDist hr).mp hE₁
  have hdisj : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦
    (Nat.not_even_iff_odd.mpr (hodd1 x hx₁)) (hev0 x hx₀)
  have hsplit : ∀ i : ℕ, C.weightDistribution i =
      E₀.weightDistribution i + E₁.weightDistribution i := fun i ↦ by
    rw [hmod_eq, hU, weightDistribution_union_of_disjoint hdisj i]
  have hnz0 : ¬IsZeroedCode E₀ := fun h0 ↦
    not_isZeroedCode_modelTypeANonzeroed r
      (isZeroedCode_iff.mpr (hU ▸ Or.inl (isZeroedCode_iff.mp h0)))
  obtain ⟨hE0_odd, hE0_0, hE0_ev⟩ := thm_wd_extended_perfect_even_nonzeroed hr hE₀_ext hnz0
  obtain ⟨hE1_ev, hE1_odd⟩ := thm_wd_extended_perfect_odd_translate hr hE₁
  have htop : C.weightDistribution (2 ^ r) = 0 := by
    have hev_pow : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
    have hpos_pow : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hq : (C.weightDistribution (2 ^ r) : ℚ) = 0 := by
      rw [hsplit (2 ^ r), hE1_ev (2 ^ r) hev_pow, add_zero,
        (hE0_ev (2 ^ r) hev_pow hpos_pow).1, betaVal_pow_top_add_pred hr]
    exact_mod_cast hq
  refine ⟨by rw [hsplit 0, hE0_0, hE1_ev 0 (by decide)], htop, fun i hi_ev hi_pos ↦ ?_,
    fun i hi_odd ↦ ?_⟩
  · rw [hsplit i, hE1_ev i hi_ev, add_zero]
    exact hE0_ev i hi_ev hi_pos
  · rw [hsplit i, hE0_odd i hi_odd, zero_add]
    exact (hE1_odd i hi_odd).2

/-- Closed-form weight distributions for `WD1` and `WD3` NP1CCs. -/
theorem thm_wd_npA (r : ℕ) :
    (∀ ⦃C : Set (Fin (2 ^ r) → ZMod 2)⦄,
      IsNP1CC r C → IsZeroedCode C →
      (IsTypeANP1CC C ∨ (IsTypeCNP1CC C ∧ ∃ c ∈ C, hammingNorm c = 1)) →
      C.weightDistribution 0 = 1 ∧
        C.weightDistribution (2 ^ r) = 1 ∧
        (∀ i : ℕ, Even i → 0 < i →
          (C.weightDistribution i : ℚ) = alphaVal r i + alphaVal r (i - 1) ∧
            (C.weightDistribution i : ℚ) =
              (((2 ^ r).choose i : ℚ) + ((2 ^ r - 1 : ℕ) : ℚ) *
                ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
        ∀ i : ℕ, Odd i →
          (C.weightDistribution i : ℚ) = ((2 ^ r).choose i : ℚ) / (2 ^ r : ℚ)) ∧
    (∀ ⦃C : Set (Fin (2 ^ r) → ZMod 2)⦄,
      IsNP1CC r C → ¬IsZeroedCode C →
      (IsTypeANP1CC C ∨ ((IsTypeBNP1CC C ∨ IsTypeCNP1CC C) ∧ C.weightDistribution 1 = 1)) →
      C.weightDistribution 0 = 0 ∧
        C.weightDistribution (2 ^ r) = 0 ∧
        (∀ i : ℕ, Even i → 0 < i →
          (C.weightDistribution i : ℚ) = betaVal r i + betaVal r (i - 1) ∧
            (C.weightDistribution i : ℚ) =
              (((2 ^ r).choose i : ℚ) -
                ((deltaVal (2 ^ (r - 1) - 1) i : ℚ) +
                  (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ))) / (2 ^ r : ℚ)) ∧
        ∀ i : ℕ, Odd i →
          (C.weightDistribution i : ℚ) = ((2 ^ r).choose i : ℚ) / (2 ^ r : ℚ)) :=
  ⟨fun _ hC hz ht ↦ thm_wd_npA_part1 hC hz ht,
    fun _ hC hnz ht ↦ thm_wd_npA_part2 hC hnz ht⟩

/-! ### 6. Closed-Form Weight Distributions for `WD2` and `WD4` -/

private theorem choose_two_pow_succ_local (r k : ℕ) :
    (2 ^ r).choose (k + 1) = (2 ^ r - 1).choose (k + 1) + (2 ^ r - 1).choose k := by
  simpa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.add_comm] using
    Nat.choose_succ_succ (2 ^ r - 1) k

private theorem alphaVal_add_betaVal_pred {r i : ℕ} (hi : 1 ≤ i) :
    alphaVal r i + betaVal r (i - 1) =
      (((2 ^ r).choose i : ℚ) +
        ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) i : ℚ) -
        (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ)) / (2 ^ r : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [alphaVal_def, betaVal_def, choose_two_pow_succ_local, Nat.add_sub_cancel,
    Nat.cast_add]
  ring

private theorem betaVal_add_alphaVal_pred {r i : ℕ} (hi : 1 ≤ i) :
    betaVal r i + alphaVal r (i - 1) =
      (((2 ^ r).choose i : ℚ) +
        ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) -
        (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [alphaVal_def, betaVal_def, choose_two_pow_succ_local, Nat.add_sub_cancel,
    Nat.cast_add]
  ring

/-- Closed-form weight distribution for zeroed Type B NP1CCs and zeroed Type C NP1CCs with a
weight-`2` word (Theorem 7, Part 1). -/
theorem thm_wd_npB_part1 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hz : IsZeroedCode C)
    (htype : IsTypeBNP1CC C ∨ (IsTypeCNP1CC C ∧ ∃ c ∈ C, hammingNorm c = 2)) :
    C.weightDistribution 0 = 1 ∧
      ∀ i : ℕ, 1 ≤ i →
        (C.weightDistribution i : ℚ) =
          (((2 ^ r).choose i : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) i : ℚ) -
            (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ)) / (2 ^ r : ℚ) := by
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  have hmod_eq : C.weightDistribution = (modelTypeBZeroed r).weightDistribution :=
    thm_uniqueNP1CC_wd2 hC hz htype (isNP1CC_modelTypeBZeroed hr)
      (isZeroedCode_modelTypeBZeroed r) (Or.inl (isTypeBNP1CC_modelTypeBZeroed (by omega)))
  refine ⟨by rw [hmod_eq, weightDistribution_modelTypeBZeroed_zero], fun i hi ↦ ?_⟩
  rw [hmod_eq, modelTypeBZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ hi, Nat.cast_add,
    weightDistribution_perfectCode_zeroed hr (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) i,
    weightDistribution_perfectCode_nonzeroed hr
      (isPerfectCode_modelNonzeroedPerfectCode (by omega))
      (not_isZeroedCode_modelNonzeroedPerfectCode r) (i - 1)]
  exact alphaVal_add_betaVal_pred hi

/-- Closed-form weight distribution for any NP1CC with `weightDistribution 1 = 2`
(Theorem 7, Part 2; automatically non-zeroed of Type B or Type C by
`not_isZeroedCode_and_typeBC_of_weightDistribution_one_eq_two`). -/
theorem thm_wd_npB_part2 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C) (hw1 : C.weightDistribution 1 = 2) :
    C.weightDistribution 0 = 0 ∧
      C.weightDistribution 1 = 2 ∧
      ∀ i : ℕ, 2 ≤ i →
        (C.weightDistribution i : ℚ) =
          (((2 ^ r).choose i : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) -
            (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) := by
  have hr : 2 ≤ r := (isNP1CC_def r C ▸ hC).1
  let M : Set (Fin (2 ^ r) → ZMod 2) :=
    simpConstNP1CC r (modelNonzeroedPerfectCode r) (modelZeroedPerfectCode r)
  have hM : IsNP1CC r M := thm_simpConst hr
    (isPerfectCode_modelNonzeroedPerfectCode (by omega)) (isPerfectCode_modelZeroedPerfectCode r)
  have hM0 : M.weightDistribution 0 = 0 := by
    rw [weightDistribution_simpConstNP1CC_zero]
    exact weightDistribution_zero_eq_zero_of_not_isZeroedCode
      (not_isZeroedCode_modelNonzeroedPerfectCode r)
  have hM1 : M.weightDistribution 1 = 2 := by
    have hbeta1 : ((modelNonzeroedPerfectCode r).weightDistribution 1 : ℚ) = 1 := by
      rw [weightDistribution_perfectCode_nonzeroed hr
        (isPerfectCode_modelNonzeroedPerfectCode (by omega))
        (not_isZeroedCode_modelNonzeroedPerfectCode r) 1, betaVal_def, Nat.choose_one_right,
        deltaVal_one]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hsum : ((2 ^ r - 1 : ℕ) : ℚ) + 1 = (2 ^ r : ℚ) := by
        exact_mod_cast (by omega : 2 ^ r - 1 + 1 = 2 ^ r)
      have hne : (2 ^ r : ℚ) ≠ 0 := by positivity
      rw [Int.cast_neg, Int.cast_one, sub_neg_eq_add, hsum, div_self hne]
    have hbeta1_nat : (modelNonzeroedPerfectCode r).weightDistribution 1 = 1 := by
      exact_mod_cast hbeta1
    rw [weightDistribution_simpConstNP1CC_pos _ _ (by decide : 0 < 1), hbeta1_nat,
      Set.weightDistribution_zero (isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode r))]
  have hnz : ¬IsZeroedCode C :=
    (not_isZeroedCode_and_typeBC_of_weightDistribution_one_eq_two hC hw1).1
  have h0 : C.weightDistribution 0 = 0 := weightDistribution_zero_eq_zero_of_not_isZeroedCode hnz
  have hmod_eq : C.weightDistribution = M.weightDistribution :=
    weightDistribution_eq_of_isNP1CC_of_wt0_wt1 hC hM (h0.trans hM0.symm) (hw1.trans hM1.symm)
  refine ⟨h0, hw1, fun i hi ↦ ?_⟩
  rw [hmod_eq, weightDistribution_simpConstNP1CC_pos _ _ (by omega : 0 < i), Nat.cast_add,
    weightDistribution_perfectCode_nonzeroed hr
      (isPerfectCode_modelNonzeroedPerfectCode (by omega))
      (not_isZeroedCode_modelNonzeroedPerfectCode r) i,
    weightDistribution_perfectCode_zeroed hr (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (i - 1)]
  exact betaVal_add_alphaVal_pred (by omega)

/-- Closed-form weight distribution for an NP1CC containing two distinct words of weight `1`. -/
theorem thm_wd_npB_part2_of_exists_two_wt1 {r : ℕ} {C : Set (Fin (2 ^ r) → ZMod 2)}
    (hC : IsNP1CC r C)
    (hex : ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ hammingNorm c₁ = 1 ∧ hammingNorm c₂ = 1) :
    C.weightDistribution 0 = 0 ∧
      C.weightDistribution 1 = 2 ∧
      ∀ i : ℕ, 2 ≤ i →
        (C.weightDistribution i : ℚ) =
          (((2 ^ r).choose i : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) -
            (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) :=
  thm_wd_npB_part2 hC ((weightDistribution_one_eq_two_iff_exists_two_of_isNP1CC hC).mpr hex)

/-- Closed-form weight distribution for a translate of an NP1CC containing two distinct words of
weight `1`. -/
theorem thm_wd_npB_part2_translate {r : ℕ} {x : Fin (2 ^ r) → ZMod 2}
    {C₀ : Set (Fin (2 ^ r) → ZMod 2)} (hC₀ : IsNP1CC r C₀)
    (hex : ∃ c₁ ∈ codeTranslate x C₀, ∃ c₂ ∈ codeTranslate x C₀,
      c₁ ≠ c₂ ∧ hammingNorm c₁ = 1 ∧ hammingNorm c₂ = 1) :
    (codeTranslate x C₀).weightDistribution 0 = 0 ∧
      (codeTranslate x C₀).weightDistribution 1 = 2 ∧
      ∀ i : ℕ, 2 ≤ i →
        ((codeTranslate x C₀).weightDistribution i : ℚ) =
          (((2 ^ r).choose i : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) -
            (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) :=
  thm_wd_npB_part2 (isNP1CC_codeTranslate.mpr hC₀)
    ((weightDistribution_one_eq_two_iff_exists_two_of_isNP1CC
      (isNP1CC_codeTranslate.mpr hC₀)).mpr hex)

/-- Closed-form weight distributions for `WD2` and `WD4` NP1CCs. -/
theorem thm_wd_npB (r : ℕ) :
    (∀ ⦃C : Set (Fin (2 ^ r) → ZMod 2)⦄,
      IsNP1CC r C → IsZeroedCode C →
      (IsTypeBNP1CC C ∨ (IsTypeCNP1CC C ∧ ∃ c ∈ C, hammingNorm c = 2)) →
      C.weightDistribution 0 = 1 ∧
        ∀ i : ℕ, 1 ≤ i →
          (C.weightDistribution i : ℚ) =
            (((2 ^ r).choose i : ℚ) +
              ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) i : ℚ) -
              (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ)) / (2 ^ r : ℚ)) ∧
    (∀ ⦃C : Set (Fin (2 ^ r) → ZMod 2)⦄,
      IsNP1CC r C → C.weightDistribution 1 = 2 →
      C.weightDistribution 0 = 0 ∧
        C.weightDistribution 1 = 2 ∧
        ∀ i : ℕ, 2 ≤ i →
          (C.weightDistribution i : ℚ) =
            (((2 ^ r).choose i : ℚ) +
              ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) (i - 1) : ℚ) -
              (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ)) :=
  ⟨fun _ hC hz ht ↦ thm_wd_npB_part1 hC hz ht,
    fun _ hC hw1 ↦ thm_wd_npB_part2 hC hw1⟩

end Papers.arxiv_2605_12148
