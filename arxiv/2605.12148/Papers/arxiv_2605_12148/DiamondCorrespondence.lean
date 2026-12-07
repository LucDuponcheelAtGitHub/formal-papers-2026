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
public import Papers.arxiv_2605_12148.DiamondStructure
public import Papers.arxiv_2605_12148.PartnerStructure
import Papers.arxiv_2605_12148.TypeCRealizations
import Mathlib.Tactic.Linarith

/-!
# ENP1CC–Diamond Correspondence, Complement Identity, and Weight Distributions

This module establishes the bidirectional correspondence between extended nearly perfect
`1`-covering codes (`IsENP1CC`) and diamond codes (`IsDiamondCode`), the midword-complement
identity for ENP1CCs, the six slice/extension characterizations relating zeroed and non-zeroed
ENP1CCs and diamond codes, and the uniqueness and classification of weight distributions for
diamond codes and ENP1CCs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12148.midwordSet_codeTranslate`,
  `Papers.arxiv_2605_12148.isDiamondCode_union_midwordSet_of_isENP1CC`,
  `Papers.arxiv_2605_12148.disjoint_midwordSet_of_isENP1CC`,
  `Papers.arxiv_2605_12148.propOTOENPCR`.
* `Papers.arxiv_2605_12148.allOnesWord_mem_of_isDiamondCode_zeroed`,
  `Papers.arxiv_2605_12148.codeComplement_eq_self_of_isDiamondCode`,
  `Papers.arxiv_2605_12148.lem_Mid_comp`.
* `Papers.arxiv_2605_12148.cor_CReqENP_bullet1`,
  `Papers.arxiv_2605_12148.cor_CReqENP_bullet2`,
  `Papers.arxiv_2605_12148.cor_CReqENP_bullet3`,
  `Papers.arxiv_2605_12148.cor_CReqENP_bullet4`,
  `Papers.arxiv_2605_12148.cor_CReqENP_bullet5`,
  `Papers.arxiv_2605_12148.cor_CReqENP_bullet6`,
  `Papers.arxiv_2605_12148.cor_CReqENP`.
* `Papers.arxiv_2605_12148.thm_WD_CR_E_zeroed_ENP1CC`,
  `Papers.arxiv_2605_12148.thm_WD_CR_E_nonzeroed_ENP1CC_cases`,
  `Papers.arxiv_2605_12148.thm_WD_CR_E`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Proposition 1 (`WD_PC_AR.tex:352–375`): `isDiamondCode_union_midwordSet_of_isENP1CC`,
    `propOTOENPCR`.
  * Lemma 6 (`WD_PC_AR.tex:414–432`): `allOnesWord_mem_of_isDiamondCode_zeroed`,
    `codeComplement_eq_self_of_isDiamondCode`, `lem_Mid_comp`.
  * Corollary 2 (`WD_PC_AR.tex:438–461`): `cor_CReqENP_bullet1`–`cor_CReqENP_bullet6`,
    `cor_CReqENP`.
  * Theorem 3 (`WD_PC_AR.tex:475–504`): `thm_WD_CR_E_zeroed_ENP1CC`,
    `thm_WD_CR_E_nonzeroed_ENP1CC_cases`, `thm_WD_CR_E`.

## Formalization Notes

* In Corollary 2, bullet 1 (`WD_PC_AR.tex:443`), the inline display formula omits
  `C* ∪` before `{c̄ : c ∈ C*}`, whereas the surrounding prose ("by adding the complements of
  `C*`") denotes `C_star ∪ codeComplement C_star`; `cor_CReqENP_bullet1_codeComplement` formalizes
  the intended union.
* In Corollary 2, bullet 3 (`WD_PC_AR.tex:452`), the first mention writes "$(n+1, M)$
  diamond code $\hat{\cC}$" before the end of the same sentence correctly writes "$(n+1, 2M)$
  diamond"; `cor_CReqENP_bullet3` formalizes the intended `(2 ^ r + 1, 2M)` diamond code.
* All results involving `propOTOENPCR`, `lem_Mid_comp`, `cor_CReqENP`, and `thm_WD_CR_E` assume
  the standing parameter range `2 ≤ r` (`4 ≤ 2 ^ r`), as noted in `DiamondStructure.lean`.
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Translation, Parity, and Forward ENP1CC-to-Diamond Construction (Prop 1) -/

private theorem zmod2_add_self_dc {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private theorem zmod2_add_cancel_dc {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self_dc, zero_add]

private theorem zmod2_eq_zero_or_one_dc (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private theorem zmod2_add_ne_zero_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  revert a b; decide

private theorem hammingNorm_add_eq_hammingDist {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) = hammingDist u v := by
  simp only [hammingNorm, hammingDist, Pi.add_apply, zmod2_add_ne_zero_iff]

private theorem wordParity_single_one_dc {m : ℕ} (i : Fin m) :
    wordParity (Pi.single (M := fun _ ↦ ZMod 2) i 1) = 1 := by
  rw [wordParity_def, Fintype.sum_eq_single i] <;> simp +contextual

private theorem wordParity_of_hammingDist_eq_one_dc {m : ℕ} {x y : Fin m → ZMod 2}
    (hd : hammingDist x y = 1) : wordParity y = wordParity x + 1 := by
  obtain ⟨i, rfl⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single x y).mp hd
  rw [wordParity_add, wordParity_single_one_dc]

private theorem odd_iff_even_of_hammingDist_eq_one {m : ℕ} {x y : Fin m → ZMod 2}
    (hd : hammingDist x y = 1) :
    (Even (hammingNorm x) → Odd (hammingNorm y)) ∧
      (Odd (hammingNorm x) → Even (hammingNorm y)) := by
  have hp := wordParity_of_hammingDist_eq_one_dc hd
  rw [← wordParity_eq_zero_iff_even, ← wordParity_eq_one_iff_odd,
    ← wordParity_eq_one_iff_odd, ← wordParity_eq_zero_iff_even]
  exact ⟨fun hx ↦ by rw [hp, hx, zero_add], fun hx ↦ by
    rw [hp, hx]; exact CharTwo.add_self_eq_zero (1 : ZMod 2)⟩

private theorem hammingDist_punctureLastWord_le_dc {m : ℕ} (x y : Fin (m + 1) → ZMod 2) :
    hammingDist (punctureLastWord x) (punctureLastWord y) ≤ hammingDist x y := by
  rw [punctureLastWord_def, punctureLastWord_def, hammingDist, hammingDist]
  have hsub : (Finset.univ.filter fun i : Fin m ↦ Fin.init x i ≠ Fin.init y i).map
      Fin.castSuccEmb ⊆ Finset.univ.filter fun j : Fin (m + 1) ↦ x j ≠ y j := by
    intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  simpa using Finset.card_le_card hsub

/-- Code translation distributes over set union. -/
@[simp]
theorem codeTranslate_union {ι : Type*} (x : ι → ZMod 2) (A B : Set (ι → ZMod 2)) :
    codeTranslate x (A ∪ B) = codeTranslate x A ∪ codeTranslate x B := by
  ext y; simp [mem_codeTranslate]

private theorem isMidwordOfPair_add_left {ι : Type*} [Fintype ι] (x c₁ c₂ y : ι → ZMod 2) :
    IsMidwordOfPair (x + c₁) (x + c₂) (x + y) ↔ IsMidwordOfPair c₁ c₂ y := by
  simp only [isMidwordOfPair_def, hammingDist_add_left_zmod2]

/-- Taking midwords commutes with code translation. -/
@[simp]
theorem midwordSet_codeTranslate {ι : Type*} [Fintype ι] (x : ι → ZMod 2)
    (C : Set (ι → ZMod 2)) :
    midwordSet (codeTranslate x C) = codeTranslate x (midwordSet C) := by
  ext y; rw [mem_midwordSet, mem_codeTranslate, mem_midwordSet]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hmid⟩
    rw [mem_codeTranslate] at hc₁ hc₂
    refine ⟨x + c₁, hc₁, x + c₂, hc₂, ?_⟩
    rw [← isMidwordOfPair_add_left x (x + c₁) (x + c₂) (x + y), zmod2_add_cancel_dc,
      zmod2_add_cancel_dc, zmod2_add_cancel_dc]
    exact hmid
  · rintro ⟨c₁, hc₁, c₂, hc₂, hmid⟩
    refine ⟨x + c₁, by rwa [mem_codeTranslate, zmod2_add_cancel_dc],
      x + c₂, by rwa [mem_codeTranslate, zmod2_add_cancel_dc], ?_⟩
    rwa [← isMidwordOfPair_add_left x c₁ c₂ (x + y), zmod2_add_cancel_dc] at hmid

private theorem hammingDist_evenExtendWord_oddExtendWord_eq_one_iff {m : ℕ}
    (c x : Fin m → ZMod 2) :
    hammingDist (evenExtendWord c) (oddExtendWord x) = 1 ↔ hammingDist x c ≤ 1 := by
  rw [evenExtendWord_def, oddExtendWord_def, hammingDist_snoc, hammingDist_comm x c]
  constructor
  · intro h; omega
  · intro hle
    rcases (by omega : hammingDist c x = 0 ∨ hammingDist c x = 1) with h0 | h1
    · obtain rfl := hammingDist_eq_zero.mp h0
      have hne : wordParity c ≠ wordParity c + 1 := by
        rcases zmod2_eq_zero_or_one_dc (wordParity c) with hp | hp <;> simp [hp]
      simp [hne]
    · have hp : wordParity x = wordParity c + 1 := wordParity_of_hammingDist_eq_one_dc h1
      have hpeq : wordParity c = wordParity x + 1 := by
        rw [hp, add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero]
      simp [h1, hpeq]

private theorem midwordSet_evenExtendCode_eq_oddExtendCode {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) :
    midwordSet (evenExtendCode C) =
      oddExtendCode {x : Fin (2 ^ r) → ZMod 2 | coveringMultiplicity C x = 2} := by
  ext y; rw [mem_midwordSet, oddExtendCode_def, Set.mem_image]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hmid⟩
    rw [evenExtendCode_def] at hu₁ hu₂
    rcases hu₁ with ⟨c₁, hc₁, rfl⟩
    rcases hu₂ with ⟨c₂, hc₂, rfl⟩
    rw [isMidwordOfPair_def] at hmid
    rcases hmid with ⟨hd12, hd1y, hd2y⟩
    have hy_odd : Odd (hammingNorm y) :=
      (odd_iff_even_of_hammingDist_eq_one hd1y).1 (even_hammingNorm_evenExtendWord c₁)
    have hy_eq : y = oddExtendWord (punctureLastWord y) := mem_odd_code_iff_snoc.mp hy_odd
    refine ⟨punctureLastWord y, ?_, hy_eq.symm⟩
    have hc12 : c₁ ≠ c₂ := fun h ↦ by subst h; simp at hd12
    have hdx1 : hammingDist (punctureLastWord y) c₁ ≤ 1 := by
      rw [hammingDist_comm]
      calc
        hammingDist c₁ (punctureLastWord y) =
            hammingDist (punctureLastWord (evenExtendWord c₁)) (punctureLastWord y) := by
          rw [punctureLastWord_evenExtendWord]
        _ ≤ hammingDist (evenExtendWord c₁) y := hammingDist_punctureLastWord_le_dc _ _
        _ = 1 := hd1y
    have hdx2 : hammingDist (punctureLastWord y) c₂ ≤ 1 := by
      rw [hammingDist_comm]
      calc
        hammingDist c₂ (punctureLastWord y) =
            hammingDist (punctureLastWord (evenExtendWord c₂)) (punctureLastWord y) := by
          rw [punctureLastWord_evenExtendWord]
        _ ≤ hammingDist (evenExtendWord c₂) y := hammingDist_punctureLastWord_le_dc _ _
        _ = 1 := hd2y
    have hsub : ({c₁, c₂} : Set (Fin (2 ^ r) → ZMod 2)) ⊆
        {c ∈ C | hammingDist (punctureLastWord y) c ≤ 1} := by
      intro c hc; rcases hc with rfl | rfl
      exacts [⟨hc₁, hdx1⟩, ⟨hc₂, hdx2⟩]
    have h2 : ({c₁, c₂} : Set (Fin (2 ^ r) → ZMod 2)).ncard = 2 := Set.ncard_pair hc12
    have hle2 : 2 ≤ coveringMultiplicity C (punctureLastWord y) := by
      calc
        2 = ({c₁, c₂} : Set (Fin (2 ^ r) → ZMod 2)).ncard := h2.symm
        _ ≤ ({c ∈ C | hammingDist (punctureLastWord y) c ≤ 1}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = coveringMultiplicity C (punctureLastWord y) := (coveringMultiplicity_def _ _).symm
    rcases coveringMultiplicity_eq_one_or_two_of_isNP1CC hC (punctureLastWord y) with h1 | h2'
    · omega
    · exact h2'
  · rintro ⟨x, hx₂, rfl⟩
    have hx_nc : ({c ∈ C | hammingDist x c ≤ 1}).ncard = 2 := by
      simpa [coveringMultiplicity_def] using hx₂
    obtain ⟨c₁, c₂, hc12, hpair⟩ := Set.ncard_eq_two.mp hx_nc
    have hc₁_mem : c₁ ∈ C ∧ hammingDist x c₁ ≤ 1 := by
      change c₁ ∈ {c ∈ C | hammingDist x c ≤ 1}; rw [hpair]; simp
    have hc₂_mem : c₂ ∈ C ∧ hammingDist x c₂ ≤ 1 := by
      change c₂ ∈ {c ∈ C | hammingDist x c ≤ 1}; rw [hpair]; simp
    have hd12_le : hammingDist c₁ c₂ ≤ 2 := by
      calc
        hammingDist c₁ c₂ ≤ hammingDist c₁ x + hammingDist x c₂ := hammingDist_triangle c₁ x c₂
        _ ≤ 1 + 1 := by rw [hammingDist_comm c₁ x]; omega
    have hd12_pos : 1 ≤ hammingDist c₁ c₂ :=
      Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hc12)
    have hd_ext : hammingDist (evenExtendWord c₁) (evenExtendWord c₂) = 2 := by
      rw [evenExtendWord_def, evenExtendWord_def, hammingDist_snoc]
      rcases (by omega : hammingDist c₁ c₂ = 1 ∨ hammingDist c₁ c₂ = 2) with h1 | h2
      · have hp := wordParity_of_hammingDist_eq_one_dc h1
        have hne : wordParity c₁ ≠ wordParity c₂ := by
          rw [hp]
          rcases zmod2_eq_zero_or_one_dc (wordParity c₁) with h | h <;> simp [h]
        simp [h1, hne]
      · have hev : Even (hammingDist c₁ c₂) := ⟨1, by omega⟩
        have hp : wordParity c₁ = wordParity c₂ := by
          have hp0 : wordParity (c₁ + c₂) = 0 :=
            wordParity_eq_zero_iff_even.mpr (hammingNorm_add_eq_hammingDist c₁ c₂ ▸ hev)
          rw [wordParity_add] at hp0
          rcases zmod2_eq_zero_or_one_dc (wordParity c₁) with h | h <;>
            rcases zmod2_eq_zero_or_one_dc (wordParity c₂) with h' | h' <;>
            simp_all
        simp [h2, hp]
    refine ⟨evenExtendWord c₁, evenExtendCode_def C ▸ ⟨c₁, hc₁_mem.1, rfl⟩,
      evenExtendWord c₂, evenExtendCode_def C ▸ ⟨c₂, hc₂_mem.1, rfl⟩, ?_⟩
    rw [isMidwordOfPair_def]
    exact ⟨hd_ext, (hammingDist_evenExtendWord_oddExtendWord_eq_one_iff c₁ x).mpr hc₁_mem.2,
      (hammingDist_evenExtendWord_oddExtendWord_eq_one_iff c₂ x).mpr hc₂_mem.2⟩

private theorem ncard_common_unit_ball_eq_two {m : ℕ} {z c' : Fin m → ZMod 2}
    (hd : hammingDist z c' = 1 ∨ hammingDist z c' = 2) :
    ({x : Fin m → ZMod 2 | hammingDist z x ≤ 1 ∧ hammingDist c' x ≤ 1}).ncard = 2 := by
  rcases hd with h1 | h2
  · have hset : {x : Fin m → ZMod 2 | hammingDist z x ≤ 1 ∧ hammingDist c' x ≤ 1} = {z, c'} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hzx, hcx⟩ ↦ ?_, ?_⟩
      · by_contra hne
        push Not at hne
        have hzx1 : hammingDist z x = 1 :=
          le_antisymm hzx (Nat.pos_of_ne_zero fun h0 ↦ hne.1 (hammingDist_eq_zero.mp h0).symm)
        have hcx1 : hammingDist c' x = 1 :=
          le_antisymm hcx (Nat.pos_of_ne_zero fun h0 ↦ hne.2 (hammingDist_eq_zero.mp h0).symm)
        have hp1 := wordParity_of_hammingDist_eq_one_dc hzx1
        have hp2 := wordParity_of_hammingDist_eq_one_dc hcx1
        have hpc := wordParity_of_hammingDist_eq_one_dc h1
        rw [hp1, hpc] at hp2
        rcases zmod2_eq_zero_or_one_dc (wordParity z) with h | h <;> simp [h] at hp2
      · rintro (rfl | rfl)
        · exact ⟨by simp, by rw [hammingDist_comm, h1]⟩
        · exact ⟨h1.le, by simp⟩
    have hne : z ≠ c' := fun h ↦ by subst h; simp at h1
    rw [hset, Set.ncard_pair hne]
  · have hset : {x : Fin m → ZMod 2 | hammingDist z x ≤ 1 ∧ hammingDist c' x ≤ 1} =
        {x : Fin m → ZMod 2 | IsMidwordOfPair z c' x} := by
      ext x; simp only [Set.mem_ofPred_eq, isMidwordOfPair_def]
      refine ⟨fun ⟨hzx, hcx⟩ ↦ ⟨h2, ?_, ?_⟩, fun ⟨_, hzx, hcx⟩ ↦ ⟨hzx.le, hcx.le⟩⟩
      · by_contra hne1
        have hzx0 : z = x := hammingDist_eq_zero.mp (by omega)
        subst hzx0; rw [hammingDist_comm] at hcx; omega
      · by_contra hne1
        have hcx0 : c' = x := hammingDist_eq_zero.mp (by omega)
        subst hcx0; omega
    rw [hset, ncard_midwords_eq_two h2]

private theorem isDiamondCode_evenExtendCode_union_midwordSet {r : ℕ}
    {C : Set (Fin (2 ^ r) → ZMod 2)} (hC : IsNP1CC r C) :
    IsDiamondCode (evenExtendCode C ∪ midwordSet (evenExtendCode C)) := by
  let X₂ : Set (Fin (2 ^ r) → ZMod 2) := {x | coveringMultiplicity C x = 2}
  let C_hat : Set (Fin (2 ^ r + 1) → ZMod 2) := evenExtendCode C ∪ oddExtendCode X₂
  suffices hD : IsDiamondCode C_hat by
    rwa [midwordSet_evenExtendCode_eq_oddExtendCode hC]
  rcases isNP1CC_def r C ▸ hC with ⟨hr, _, hcard⟩
  have hC_ne : C.Nonempty := by
    have hpos : 0 < Nat.card C := by rw [hcard]; positivity
    obtain ⟨⟨c, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨c, hc⟩
  have hC_hat_ne : C_hat.Nonempty := by
    obtain ⟨c, hc⟩ := hC_ne
    exact ⟨evenExtendWord c, Or.inl (evenExtendCode_def C ▸ ⟨c, hc, rfl⟩)⟩
  have hC_compl_ne : Cᶜ.Nonempty := by
    have hlt : Nat.card C < 2 ^ (2 ^ r) := by
      rw [hcard]
      exact Nat.pow_lt_pow_right (by decide) (by have := @Nat.lt_two_pow_self r; omega)
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card] at hlt
    exact lt_irrefl _ hlt
  have hC_hat_compl_ne : C_hatᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hC_compl_ne
    refine ⟨evenExtendWord z, fun hmem ↦ ?_⟩
    rcases hmem with hmem1 | hmem2
    · rw [evenExtendCode_def] at hmem1
      rcases hmem1 with ⟨c, hc, hce⟩
      exact hz (evenExtendWord_injective hce ▸ hc)
    · rw [oddExtendCode_def] at hmem2
      rcases hmem2 with ⟨x, _, hxe⟩
      have hev := even_hammingNorm_evenExtendWord z
      have hodd := hxe ▸ odd_hammingNorm_oddExtendWord x
      exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hneighbor_even : ∀ z : Fin (2 ^ r) → ZMod 2,
      codeNeighborCount C_hat (evenExtendWord z) = ({x ∈ X₂ | hammingDist z x ≤ 1}).ncard := by
    intro z
    have hzev : Even (hammingNorm (evenExtendWord z)) := even_hammingNorm_evenExtendWord z
    rw [codeNeighborCount_def]
    have himg : {y : Fin (2 ^ r + 1) → ZMod 2 |
          hammingDist (evenExtendWord z) y = 1 ∧ y ∈ C_hat} =
        oddExtendWord '' {x ∈ X₂ | hammingDist z x ≤ 1} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hdist, hy⟩
        have hy_odd : Odd (hammingNorm y) :=
          (odd_iff_even_of_hammingDist_eq_one hdist).1 hzev
        rcases hy with hy1 | hy2
        · rw [evenExtendCode_def] at hy1
          rcases hy1 with ⟨c, _, rfl⟩
          exact absurd (even_hammingNorm_evenExtendWord c) (Nat.not_even_iff_odd.mpr hy_odd)
        · rw [oddExtendCode_def] at hy2
          rcases hy2 with ⟨x, hx₂, rfl⟩
          exact ⟨x, ⟨hx₂, by
            rw [hammingDist_comm]
            exact (hammingDist_evenExtendWord_oddExtendWord_eq_one_iff z x).mp hdist⟩, rfl⟩
      · rintro ⟨x, ⟨hx₂, hdist⟩, rfl⟩
        rw [hammingDist_comm] at hdist
        exact ⟨(hammingDist_evenExtendWord_oddExtendWord_eq_one_iff z x).mpr hdist,
          Or.inr (oddExtendCode_def X₂ ▸ ⟨x, hx₂, rfl⟩)⟩
    rw [himg, Set.ncard_image_of_injective _ oddExtendWord_injective]
  have hneighbor_odd : ∀ z : Fin (2 ^ r) → ZMod 2,
      codeNeighborCount C_hat (oddExtendWord z) = coveringMultiplicity C z := by
    intro z
    have hzodd : Odd (hammingNorm (oddExtendWord z)) := odd_hammingNorm_oddExtendWord z
    rw [codeNeighborCount_def, coveringMultiplicity_def]
    have himg : {y : Fin (2 ^ r + 1) → ZMod 2 |
          hammingDist (oddExtendWord z) y = 1 ∧ y ∈ C_hat} =
        evenExtendWord '' {c ∈ C | hammingDist z c ≤ 1} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hdist, hy⟩
        have hy_ev : Even (hammingNorm y) :=
          (odd_iff_even_of_hammingDist_eq_one hdist).2 hzodd
        rcases hy with hy1 | hy2
        · rw [evenExtendCode_def] at hy1
          rcases hy1 with ⟨c, hc, rfl⟩
          rw [hammingDist_comm] at hdist
          exact ⟨c, ⟨hc, (hammingDist_evenExtendWord_oddExtendWord_eq_one_iff c z).mp hdist⟩,
            rfl⟩
        · rw [oddExtendCode_def] at hy2
          rcases hy2 with ⟨x, _, rfl⟩
          exact absurd (odd_hammingNorm_oddExtendWord x) (Nat.not_odd_iff_even.mpr hy_ev)
      · rintro ⟨c, ⟨hc, hdist⟩, rfl⟩
        rw [hammingDist_comm]
        exact ⟨(hammingDist_evenExtendWord_oddExtendWord_eq_one_iff c z).mpr hdist,
          Or.inl (evenExtendCode_def C ▸ ⟨c, hc, rfl⟩)⟩
    rw [himg, Set.ncard_image_of_injective _ evenExtendWord_injective]
  have hm2 : 2 ≤ 2 ^ r + 1 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  rw [isDiamondCode_def, hasQuotientMatrix_def]
  refine ⟨hC_hat_ne, hC_hat_compl_ne, fun c hc ↦ ?_, fun y hy ↦ ?_⟩
  · have hcnt2 : codeNeighborCount C_hat c = 2 := by
      rcases Nat.even_or_odd (hammingNorm c) with hcev | hcodd
      · rw [mem_even_code_iff_snoc.mp hcev, hneighbor_even]
        have hz : punctureLastWord c ∈ C := by
          rcases hc with hc1 | hc2
          · rw [evenExtendCode_def] at hc1
            rcases hc1 with ⟨c₀, hc₀, rfl⟩
            rwa [punctureLastWord_evenExtendWord]
          · rw [oddExtendCode_def] at hc2
            rcases hc2 with ⟨x₀, _, rfl⟩
            exact absurd (odd_hammingNorm_oddExtendWord x₀) (Nat.not_odd_iff_even.mpr hcev)
        obtain ⟨⟨c', ⟨hc', hd12⟩, huniq⟩, _⟩ := existsUnique_partner_of_isNP1CC hC hz
        have hset_eq : {x ∈ X₂ | hammingDist (punctureLastWord c) x ≤ 1} =
            {x | hammingDist (punctureLastWord c) x ≤ 1 ∧ hammingDist c' x ≤ 1} := by
          ext x; simp only [Set.mem_ofPred_eq, X₂]
          constructor
          · rintro ⟨hx₂, hzx⟩
            have hx_nc : ({d ∈ C | hammingDist x d ≤ 1}).ncard = 2 := by
              simpa [coveringMultiplicity_def] using hx₂
            obtain ⟨d₁, d₂, hd12_ne, hpair⟩ := Set.ncard_eq_two.mp hx_nc
            have hz_mem : punctureLastWord c ∈ ({d₁, d₂} : Set _) := by
              rw [← hpair]; exact ⟨hz, by rwa [hammingDist_comm]⟩
            obtain ⟨d, hdC, hxd, hdz_ne⟩ :
                ∃ d, d ∈ C ∧ hammingDist x d ≤ 1 ∧ d ≠ punctureLastWord c := by
              have hd₁_mem : d₁ ∈ C ∧ hammingDist x d₁ ≤ 1 := by
                change d₁ ∈ {d ∈ C | hammingDist x d ≤ 1}; rw [hpair]; simp
              have hd₂_mem : d₂ ∈ C ∧ hammingDist x d₂ ≤ 1 := by
                change d₂ ∈ {d ∈ C | hammingDist x d ≤ 1}; rw [hpair]; simp
              rcases hz_mem with rfl | rfl
              · exact ⟨d₂, hd₂_mem.1, hd₂_mem.2, hd12_ne.symm⟩
              · exact ⟨d₁, hd₁_mem.1, hd₁_mem.2, hd12_ne⟩
            have htri : hammingDist (punctureLastWord c) d ≤ 2 := by
              calc
                hammingDist (punctureLastWord c) d ≤
                    hammingDist (punctureLastWord c) x + hammingDist x d :=
                  hammingDist_triangle _ x d
                _ ≤ 1 + 1 := by omega
            have hpos : 1 ≤ hammingDist (punctureLastWord c) d :=
              Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hdz_ne.symm)
            have hdc' : d = c' := huniq d ⟨hdC, by omega⟩
            exact ⟨hzx, by rw [← hdc', hammingDist_comm]; exact hxd⟩
          · rintro ⟨hzx, hcx⟩
            have hne_zc' : punctureLastWord c ≠ c' := fun h ↦ by rw [← h] at hd12; simp at hd12
            have hsub : ({punctureLastWord c, c'} : Set _) ⊆
                {d ∈ C | hammingDist x d ≤ 1} := by
              intro d hd; rcases hd with rfl | rfl
              exacts [⟨hz, by rwa [hammingDist_comm]⟩, ⟨hc', by rwa [hammingDist_comm]⟩]
            have h2pair : ({punctureLastWord c, c'} : Set (Fin (2 ^ r) → ZMod 2)).ncard = 2 :=
              Set.ncard_pair hne_zc'
            have hle2 : 2 ≤ coveringMultiplicity C x := by
              calc
                2 = ({punctureLastWord c, c'} : Set (Fin (2 ^ r) → ZMod 2)).ncard :=
                  h2pair.symm
                _ ≤ ({d ∈ C | hammingDist x d ≤ 1}).ncard :=
                  Set.ncard_le_ncard hsub (Set.toFinite _)
                _ = coveringMultiplicity C x := (coveringMultiplicity_def _ _).symm
            rcases coveringMultiplicity_eq_one_or_two_of_isNP1CC hC x with h1 | h2
            · omega
            · exact ⟨h2, hzx⟩
        rw [hset_eq, ncard_common_unit_ball_eq_two hd12]
      · rw [mem_odd_code_iff_snoc.mp hcodd, hneighbor_odd]
        rcases hc with hc1 | hc2
        · rw [evenExtendCode_def] at hc1
          rcases hc1 with ⟨c₀, _, rfl⟩
          exact absurd (even_hammingNorm_evenExtendWord c₀) (Nat.not_even_iff_odd.mpr hcodd)
        · rw [oddExtendCode_def] at hc2
          rcases hc2 with ⟨x₀, hx₀, rfl⟩
          rwa [punctureLastWord_oddExtendWord]
    have hsum := codeNeighborCount_add_noncodeNeighborCount C_hat c
    rw [Fintype.card_fin] at hsum
    simp only [diamondQuotientMatrix_zero_zero, diamondQuotientMatrix_zero_one]
    omega
  · have hcnt1 : codeNeighborCount C_hat y = 1 := by
      rcases Nat.even_or_odd (hammingNorm y) with hyev | hyodd
      · rw [mem_even_code_iff_snoc.mp hyev, hneighbor_even]
        have hy_not : punctureLastWord y ∉ C := by
          intro hmem
          apply hy
          exact Or.inl (evenExtendCode_def C ▸
            ⟨punctureLastWord y, hmem, (mem_even_code_iff_snoc.mp hyev).symm⟩)
        obtain ⟨x, hx, huniq⟩ :=
          existsUnique_coveringMultiplicity_two_of_not_mem_isNP1CC hC hy_not
        have hsing : {x ∈ X₂ | hammingDist (punctureLastWord y) x ≤ 1} = {x} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, X₂]
          exact ⟨fun ⟨hz₂, hyz⟩ ↦ huniq z ⟨hyz, hz₂⟩, fun hz ↦ hz ▸ ⟨hx.2, hx.1⟩⟩
        rw [hsing, Set.ncard_singleton]
      · rw [mem_odd_code_iff_snoc.mp hyodd, hneighbor_odd]
        have hy_not : coveringMultiplicity C (punctureLastWord y) ≠ 2 := by
          intro h2
          apply hy
          exact Or.inr (oddExtendCode_def X₂ ▸
            ⟨punctureLastWord y, h2, (mem_odd_code_iff_snoc.mp hyodd).symm⟩)
        rcases coveringMultiplicity_eq_one_or_two_of_isNP1CC hC (punctureLastWord y) with h1 | h2
        · exact h1
        · exact absurd h2 hy_not
    have hsum := codeNeighborCount_add_noncodeNeighborCount C_hat y
    rw [Fintype.card_fin] at hsum
    simp only [diamondQuotientMatrix_one_zero, diamondQuotientMatrix_one_one]
    omega

/-- Forward Proposition 1: for any ENP1CC `C_star`,
`C_star ∪ midwordSet C_star` is a diamond code. -/
theorem isDiamondCode_union_midwordSet_of_isENP1CC {r : ℕ}
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} (hC_star : IsENP1CC r C_star) :
    IsDiamondCode (C_star ∪ midwordSet C_star) := by
  rcases isENP1CC_def r C_star ▸ hC_star with ⟨C, hC, rfl | rfl⟩
  · exact isDiamondCode_evenExtendCode_union_midwordSet hC
  · rw [oddExtendCode_eq_codeTranslate_last, midwordSet_codeTranslate, ← codeTranslate_union,
      isDiamondCode_codeTranslate]
    exact isDiamondCode_evenExtendCode_union_midwordSet hC

/-- Every ENP1CC is either entirely of even Hamming weight or entirely of odd Hamming weight. -/
theorem even_or_odd_of_isENP1CC {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) :
    (∀ c ∈ C_star, Even (hammingNorm c)) ∨ (∀ c ∈ C_star, Odd (hammingNorm c)) := by
  rcases isENP1CC_def r C_star ▸ hC_star with ⟨C, _, rfl | rfl⟩
  · refine Or.inl fun _ hc ↦ ?_
    rw [evenExtendCode_def] at hc
    rcases hc with ⟨c, _, rfl⟩
    exact even_hammingNorm_evenExtendWord c
  · refine Or.inr fun _ hc ↦ ?_
    rw [oddExtendCode_def] at hc
    rcases hc with ⟨c, _, rfl⟩
    exact odd_hammingNorm_oddExtendWord c

private theorem odd_midwordSet_of_even {m : ℕ} {S : Set (Fin m → ZMod 2)}
    (hS : ∀ c ∈ S, Even (hammingNorm c)) :
    ∀ x ∈ midwordSet S, Odd (hammingNorm x) := by
  intro x hx
  rw [mem_midwordSet] at hx
  rcases hx with ⟨c, hc, _, _, hmid⟩
  rw [isMidwordOfPair_def] at hmid
  exact (odd_iff_even_of_hammingDist_eq_one hmid.2.1).1 (hS c hc)

private theorem even_midwordSet_of_odd {m : ℕ} {S : Set (Fin m → ZMod 2)}
    (hS : ∀ c ∈ S, Odd (hammingNorm c)) :
    ∀ x ∈ midwordSet S, Even (hammingNorm x) := by
  intro x hx
  rw [mem_midwordSet] at hx
  rcases hx with ⟨c, hc, _, _, hmid⟩
  rw [isMidwordOfPair_def] at hmid
  exact (odd_iff_even_of_hammingDist_eq_one hmid.2.1).2 (hS c hc)

/-- Any ENP1CC and its midword set have opposite weight parities and are therefore disjoint. -/
theorem disjoint_midwordSet_of_isENP1CC {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) :
    Disjoint C_star (midwordSet C_star) := by
  rw [Set.disjoint_left]
  rcases even_or_odd_of_isENP1CC hC_star with hev | hodd
  · intro x hx hm
    exact (Nat.not_even_iff_odd.mpr (odd_midwordSet_of_even hev x hm)) (hev x hx)
  · intro x hx hm
    exact (Nat.not_odd_iff_even.mpr (even_midwordSet_of_odd hodd x hm)) (hodd x hx)

/-- Recovering an even-weight code as the even-weight slice of `C_star ∪ midwordSet C_star`. -/
theorem evenSlice_union_midwordSet_of_even {m : ℕ} {C_star : Set (Fin m → ZMod 2)}
    (hev : ∀ c ∈ C_star, Even (hammingNorm c)) :
    {x ∈ C_star ∪ midwordSet C_star | Even (hammingNorm x)} = C_star := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hev x hx⟩⟩
  rintro ⟨hx | hm, hx_ev⟩
  · exact hx
  · exact absurd (odd_midwordSet_of_even hev x hm) (Nat.not_odd_iff_even.mpr hx_ev)

/-- Recovering an odd-weight code as the odd-weight slice of `C_star ∪ midwordSet C_star`. -/
theorem oddSlice_union_midwordSet_of_odd {m : ℕ} {C_star : Set (Fin m → ZMod 2)}
    (hodd : ∀ c ∈ C_star, Odd (hammingNorm c)) :
    {x ∈ C_star ∪ midwordSet C_star | Odd (hammingNorm x)} = C_star := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hodd x hx⟩⟩
  rintro ⟨hx | hm, hx_odd⟩
  · exact hx
  · exact absurd (even_midwordSet_of_odd hodd x hm) (Nat.not_even_iff_odd.mpr hx_odd)

/-- Reconstructing a diamond code from its even-weight slice and its midwords. -/
theorem union_midwordSet_evenSlice_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) :
    {c ∈ C_hat | Even (hammingNorm c)} ∪ midwordSet {c ∈ C_hat | Even (hammingNorm c)} =
      C_hat := by
  rw [midwordSet_evenSlice_of_isDiamondCode hD]
  ext c; simp only [Set.mem_union, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd (hammingNorm c) with h | h <;> tauto

/-- Reconstructing a diamond code from its odd-weight slice and its midwords. -/
theorem union_midwordSet_oddSlice_of_isDiamondCode {m : ℕ} {C_hat : Set (Fin m → ZMod 2)}
    (hD : IsDiamondCode C_hat) :
    {c ∈ C_hat | Odd (hammingNorm c)} ∪ midwordSet {c ∈ C_hat | Odd (hammingNorm c)} =
      C_hat := by
  rw [midwordSet_oddSlice_of_isDiamondCode hD]
  ext c; simp only [Set.mem_union, Set.mem_ofPred_eq]
  rcases Nat.even_or_odd (hammingNorm c) with h | h <;> tauto

/-- Every zeroed ENP1CC has all codewords of even Hamming weight. -/
theorem even_of_isENP1CC_zeroed {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hz : IsZeroedCode C_star) :
    ∀ c ∈ C_star, Even (hammingNorm c) := by
  rcases even_or_odd_of_isENP1CC hC_star with hev | hodd
  · exact hev
  · exact absurd (hodd 0 (isZeroedCode_iff.mp hz)) (by simp)

/-- For an even-weight code `C_star`, `C_star ∪ midwordSet C_star` is zeroed if and only if
`C_star` is zeroed. -/
theorem isZeroedCode_union_midwordSet_of_even_isENP1CC {r : ℕ}
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hev : ∀ c ∈ C_star, Even (hammingNorm c)) :
    IsZeroedCode (C_star ∪ midwordSet C_star) ↔ IsZeroedCode C_star := by
  simp only [isZeroedCode_iff, Set.mem_union]
  refine ⟨fun h ↦ h.elim id fun hm ↦ ?_, Or.inl⟩
  exact absurd (odd_midwordSet_of_even hev 0 hm) (by simp)

/-- The even-weight slice of a binary code is zeroed if and only if the code is zeroed. -/
theorem isZeroedCode_evenSlice_iff {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    IsZeroedCode {c ∈ C | Even (hammingNorm c)} ↔ IsZeroedCode C := by
  simp [isZeroedCode_iff]

/-- Proposition 1: for `2 ≤ r`, there is a canonical bijection between
zeroed `(2 ^ r + 1, 2 ^ (2 ^ r - r))` ENP1CCs and zeroed `(2 ^ r + 1, 2 ^ (2 ^ r + 1 - r))`
diamond codes. -/
noncomputable def propOTOENPCR {r : ℕ} (hr : 2 ≤ r) :
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2) // IsENP1CC r C_star ∧ IsZeroedCode C_star} ≃
      {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2) // IsDiamondCode C_hat ∧ IsZeroedCode C_hat} where
  toFun C_star :=
    ⟨C_star.1 ∪ midwordSet C_star.1,
      isDiamondCode_union_midwordSet_of_isENP1CC C_star.2.1,
      (isZeroedCode_union_midwordSet_of_even_isENP1CC
        (even_of_isENP1CC_zeroed C_star.2.1 C_star.2.2)).mpr C_star.2.2⟩
  invFun C_hat :=
    ⟨{c ∈ C_hat.1 | Even (hammingNorm c)},
      isENP1CC_evenSlice_of_isDiamondCode hr C_hat.2.1,
      (isZeroedCode_evenSlice_iff C_hat.1).mpr C_hat.2.2⟩
  left_inv C_star := Subtype.ext (evenSlice_union_midwordSet_of_even
    (even_of_isENP1CC_zeroed C_star.2.1 C_star.2.2))
  right_inv C_hat := Subtype.ext (union_midwordSet_evenSlice_of_isDiamondCode C_hat.2.1)

@[simp]
theorem prop_OTO_ENP_CR_apply {r : ℕ} (hr : 2 ≤ r)
    (C_star : {C : Set (Fin (2 ^ r + 1) → ZMod 2) // IsENP1CC r C ∧ IsZeroedCode C}) :
    (propOTOENPCR hr C_star).1 = C_star.1 ∪ midwordSet C_star.1 := by rfl

@[simp]
theorem prop_OTO_ENP_CR_symm_apply {r : ℕ} (hr : 2 ≤ r)
    (C_hat : {C : Set (Fin (2 ^ r + 1) → ZMod 2) // IsDiamondCode C ∧ IsZeroedCode C}) :
    ((propOTOENPCR hr).symm C_hat).1 = {c ∈ C_hat.1 | Even (hammingNorm c)} := by rfl

/-! ### 2. Self-Complementarity of Diamond Codes and Lemma 6 -/

private theorem eq_allOnesWord_of_hammingNorm_eq_card {m : ℕ} {x : Fin m → ZMod 2}
    (hx : hammingNorm x = m) : x = allOnesWord (Fin m) := by
  ext i; rw [allOnesWord_apply]
  by_contra hne
  have hx0 : x i = 0 := (zmod2_eq_zero_or_one_dc (x i)).resolve_right hne
  have hsub : (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0) ⊆ Finset.univ.erase i := by
    intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_erase]
    exact ⟨fun hij ↦ hj.2 (hij ▸ hx0), Finset.mem_univ j⟩
  have hcard : hammingNorm x ≤ m - 1 := by
    calc
      hammingNorm x = (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0).card := rfl
      _ ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
  have hm1 : 1 ≤ m := Fin.pos i
  omega

/-- Every zeroed diamond code of length `2 ^ r + 1` (`2 ≤ r`) contains the all-ones word. -/
theorem allOnesWord_mem_of_isDiamondCode_zeroed {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat)
    (hz : IsZeroedCode C_hat) :
    allOnesWord (Fin (2 ^ r + 1)) ∈ C_hat := by
  let M_star : Set (Fin (2 ^ r + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed r)
  let D_model : Set (Fin (2 ^ r + 1) → ZMod 2) := M_star ∪ midwordSet M_star
  have hM_enp : IsENP1CC r M_star :=
    (isENP1CC_def r M_star).mpr ⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, Or.inl rfl⟩
  have hD_model : IsDiamondCode D_model := isDiamondCode_union_midwordSet_of_isENP1CC hM_enp
  have hz_model : IsZeroedCode D_model := by
    rw [isZeroedCode_iff]
    exact Or.inl (isZeroedCode_iff.mp (isZeroedCode_evenExtendCode.mpr
      (isZeroedCode_modelTypeAZeroed r)))
  have hall_model : allOnesWord (Fin (2 ^ r + 1)) ∈ D_model :=
    Or.inr (allOnesWord_mem_midwordSet_evenExtendCode_modelTypeAZeroed hr)
  have hwd_ne : D_model.weightDistribution (2 ^ r + 1) ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite D_model)).mpr
      ⟨allOnesWord (Fin (2 ^ r + 1)), hall_model, by simp⟩
  have hwd_eq := thm_WD_SR_zeroed hD hD_model hz hz_model
  rw [← hwd_eq] at hwd_ne
  obtain ⟨x, hx_mem, hx_wt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C_hat)).mp hwd_ne
  rwa [← eq_allOnesWord_of_hammingNorm_eq_card hx_wt]

/-- Every diamond code of length `2 ^ r + 1` (`2 ≤ r`) is self-complementary. -/
theorem codeComplement_eq_self_of_isDiamondCode {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD : IsDiamondCode C_hat) :
    codeComplement C_hat = C_hat := by
  have hclosed : ∀ x ∈ C_hat, wordComplement x ∈ C_hat := by
    intro x hx
    have hall : allOnesWord (Fin (2 ^ r + 1)) ∈ codeTranslate x C_hat :=
      allOnesWord_mem_of_isDiamondCode_zeroed hr ((isDiamondCode_codeTranslate x).mpr hD)
        (isZeroedCode_codeTranslate.mpr hx)
    rw [mem_codeTranslate] at hall
    have hwc : wordComplement x = x + allOnesWord (Fin (2 ^ r + 1)) := by
      rw [wordComplement_def]; exact add_comm _ x
    rwa [hwc]
  ext y; rw [mem_codeComplement]
  exact ⟨fun hy ↦ wordComplement_wordComplement y ▸ hclosed _ hy, hclosed y⟩

/-- Lemma 6: for any ENP1CC `C_star`, the midword set `midwordSet C_star`
equals the bitwise complement `codeComplement C_star`. -/
theorem lem_Mid_comp {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) :
    midwordSet C_star = codeComplement C_star := by
  have hr : 2 ≤ r := by
    rcases isENP1CC_def r C_star ▸ hC_star with ⟨C, hC, _⟩
    exact (isNP1CC_def r C ▸ hC).1
  let C_hat : Set (Fin (2 ^ r + 1) → ZMod 2) := C_star ∪ midwordSet C_star
  have hD : IsDiamondCode C_hat := isDiamondCode_union_midwordSet_of_isENP1CC hC_star
  have hcomp : codeComplement C_hat = C_hat := codeComplement_eq_self_of_isDiamondCode hr hD
  have hodd_len : Odd (2 ^ r + 1) := by
    have hev : Even (2 ^ r) := (Nat.even_pow' (by omega : r ≠ 0)).mpr ⟨1, rfl⟩
    rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hpar_flip : ∀ x : Fin (2 ^ r + 1) → ZMod 2,
      (Even (hammingNorm (wordComplement x)) ↔ Odd (hammingNorm x)) ∧
        (Odd (hammingNorm (wordComplement x)) ↔ Even (hammingNorm x)) := by
    intro x
    have hwc : hammingNorm (wordComplement x) = 2 ^ r + 1 - hammingNorm x := by
      simpa [Fintype.card_fin] using hammingNorm_wordComplement x
    have hle : hammingNorm x ≤ 2 ^ r + 1 := by
      simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x)
    rcases hodd_len with ⟨k, hk⟩
    rcases Nat.even_or_odd (hammingNorm x) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : Odd (hammingNorm (wordComplement x)) := ⟨k - m, by omega⟩
      have h2 : ¬Even (hammingNorm (wordComplement x)) := Nat.not_even_iff_odd.mpr h1
      have h3 : ¬Odd (hammingNorm x) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
      tauto
    · have h1 : Even (hammingNorm (wordComplement x)) := ⟨k - m, by omega⟩
      have h2 : ¬Odd (hammingNorm (wordComplement x)) := Nat.not_odd_iff_even.mpr h1
      have h3 : ¬Even (hammingNorm x) := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      tauto
  have hmem_comp : ∀ x : Fin (2 ^ r + 1) → ZMod 2, x ∈ C_hat ↔ wordComplement x ∈ C_hat := by
    intro x
    calc
      x ∈ C_hat ↔ x ∈ codeComplement C_hat := by rw [hcomp]
      _ ↔ wordComplement x ∈ C_hat := mem_codeComplement
  ext x; rw [mem_codeComplement]
  rcases even_or_odd_of_isENP1CC hC_star with hev | hodd
  · have hm_iff : x ∈ midwordSet C_star ↔ x ∈ C_hat ∧ Odd (hammingNorm x) := by
      refine ⟨fun hm ↦ ⟨Or.inr hm, odd_midwordSet_of_even hev x hm⟩, fun ⟨hx, hx_odd⟩ ↦ ?_⟩
      rcases hx with hxC | hm
      · exact absurd (hev x hxC) (Nat.not_even_iff_odd.mpr hx_odd)
      · exact hm
    have hc_iff : wordComplement x ∈ C_star ↔
        wordComplement x ∈ C_hat ∧ Even (hammingNorm (wordComplement x)) := by
      refine ⟨fun hc ↦ ⟨Or.inl hc, hev _ hc⟩, fun ⟨hx, hx_ev⟩ ↦ ?_⟩
      rcases hx with hxC | hm
      · exact hxC
      · exact absurd (odd_midwordSet_of_even hev _ hm) (Nat.not_odd_iff_even.mpr hx_ev)
    rw [hm_iff, hc_iff, hmem_comp x, (hpar_flip x).1]
  · have hm_iff : x ∈ midwordSet C_star ↔ x ∈ C_hat ∧ Even (hammingNorm x) := by
      refine ⟨fun hm ↦ ⟨Or.inr hm, even_midwordSet_of_odd hodd x hm⟩, fun ⟨hx, hx_ev⟩ ↦ ?_⟩
      rcases hx with hxC | hm
      · exact absurd (hodd x hxC) (Nat.not_odd_iff_even.mpr hx_ev)
      · exact hm
    have hc_iff : wordComplement x ∈ C_star ↔
        wordComplement x ∈ C_hat ∧ Odd (hammingNorm (wordComplement x)) := by
      refine ⟨fun hc ↦ ⟨Or.inl hc, hodd _ hc⟩, fun ⟨hx, hx_odd⟩ ↦ ?_⟩
      rcases hx with hxC | hm
      · exact hxC
      · exact absurd (even_midwordSet_of_odd hodd _ hm) (Nat.not_even_iff_odd.mpr hx_odd)
    rw [hm_iff, hc_iff, hmem_comp x, (hpar_flip x).2]

/-- Union with midwords equals union with bitwise complements for any ENP1CC. -/
theorem union_midwordSet_eq_union_codeComplement_of_isENP1CC {r : ℕ}
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} (hC_star : IsENP1CC r C_star) :
    C_star ∪ midwordSet C_star = C_star ∪ codeComplement C_star := by
  rw [lem_Mid_comp hC_star]

/-! ### 3. Weight-Slice Formulae and Corollary 2 -/

/-- The weight distribution of the even-weight slice of `C_hat` agrees with
`C_hat.weightDistribution` at even weights and vanishes at odd weights. -/
theorem weightDistribution_evenSlice {ι : Type*} [Fintype ι] (C_hat : Set (ι → ZMod 2))
    (w : ℕ) :
    ({c ∈ C_hat | Even (hammingNorm c)}).weightDistribution w =
      if Even w then C_hat.weightDistribution w else 0 := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  split_ifs with hw
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hc, _⟩, hcw⟩ ↦ ⟨hc, hcw⟩, fun ⟨hc, hcw⟩ ↦ ⟨⟨hc, hcw ▸ hw⟩, hcw⟩⟩
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨c, ⟨_, hcev⟩, hcw⟩ ↦ hw (hcw ▸ hcev)⟩)

/-- The weight distribution of the odd-weight slice of `C_hat` agrees with
`C_hat.weightDistribution` at odd weights and vanishes at even weights. -/
theorem weightDistribution_oddSlice {ι : Type*} [Fintype ι] (C_hat : Set (ι → ZMod 2))
    (w : ℕ) :
    ({c ∈ C_hat | Odd (hammingNorm c)}).weightDistribution w =
      if Odd w then C_hat.weightDistribution w else 0 := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  split_ifs with hw
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hc, _⟩, hcw⟩ ↦ ⟨hc, hcw⟩, fun ⟨hc, hcw⟩ ↦ ⟨⟨hc, hcw ▸ hw⟩, hcw⟩⟩
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨c, ⟨_, hcodd⟩, hcw⟩ ↦ hw (hcw ▸ hcodd)⟩)

private theorem odd_of_isENP1CC_weightOne_pos {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hw1 : 0 < C_star.weightDistribution 1) :
    ∀ c ∈ C_star, Odd (hammingNorm c) := by
  rcases even_or_odd_of_isENP1CC hC_star with hev | hodd
  · obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C_star)).mp hw1.ne'
    have hc_ev := hev c hc
    rw [hwc] at hc_ev
    exact absurd hc_ev (by decide)
  · exact hodd

/-- Corollary 2, bullet 1: for `2 ≤ r`, a code is a zeroed diamond code
if and only if it is `C_star ∪ midwordSet C_star` for some zeroed ENP1CC `C_star`. -/
theorem cor_CReqENP_bullet1 {r : ℕ} (hr : 2 ≤ r) {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsDiamondCode C_hat ∧ IsZeroedCode C_hat) ↔
      ∃ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsENP1CC r C_star ∧ IsZeroedCode C_star ∧ C_hat = C_star ∪ midwordSet C_star := by
  constructor
  · rintro ⟨hD, hz⟩
    exact ⟨{c ∈ C_hat | Even (hammingNorm c)}, isENP1CC_evenSlice_of_isDiamondCode hr hD,
      (isZeroedCode_evenSlice_iff C_hat).mpr hz,
      (union_midwordSet_evenSlice_of_isDiamondCode hD).symm⟩
  · rintro ⟨C_star, hC_star, hz, rfl⟩
    exact ⟨isDiamondCode_union_midwordSet_of_isENP1CC hC_star,
      (isZeroedCode_union_midwordSet_of_even_isENP1CC
        (even_of_isENP1CC_zeroed hC_star hz)).mpr hz⟩

/-- Corollary 2, bullet 1 (complement form). -/
theorem cor_CReqENP_bullet1_codeComplement {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsDiamondCode C_hat ∧ IsZeroedCode C_hat) ↔
      ∃ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsENP1CC r C_star ∧ IsZeroedCode C_star ∧ C_hat = C_star ∪ codeComplement C_star := by
  rw [cor_CReqENP_bullet1 hr]
  refine exists_congr fun C_star ↦ ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1).symm⟩

/-- Every ENP1CC with `A₁ = 1` yields a non-zeroed diamond code `C_star ∪ midwordSet C_star`. -/
theorem isDiamondCode_nonzeroed_of_isENP1CC_weightOne_eq_one {r : ℕ}
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} (hC_star : IsENP1CC r C_star)
    (hw1 : C_star.weightDistribution 1 = 1) :
    IsDiamondCode (C_star ∪ midwordSet C_star) ∧
      ¬IsZeroedCode (C_star ∪ midwordSet C_star) := by
  have hD : IsDiamondCode (C_star ∪ midwordSet C_star) :=
    isDiamondCode_union_midwordSet_of_isENP1CC hC_star
  refine ⟨hD, fun hz_hat ↦ ?_⟩
  have hodd : ∀ c ∈ C_star, Odd (hammingNorm c) :=
    odd_of_isENP1CC_weightOne_pos hC_star (by omega)
  have hslice : {c ∈ C_star ∪ midwordSet C_star | Odd (hammingNorm c)} = C_star :=
    oddSlice_union_midwordSet_of_odd hodd
  have hA1_hat := (weightDistribution_diamond_zeroed_low hD hz_hat).2.1
  have hA1_star :
      C_star.weightDistribution 1 = (C_star ∪ midwordSet C_star).weightDistribution 1 := by
    conv_lhs => rw [← hslice]
    simp only [weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte]
  omega

/-- Corollary 2, bullet 2: for `2 ≤ r`, a code is a non-zeroed diamond
code if and only if it is `C_star ∪ midwordSet C_star` for some non-zeroed ENP1CC `C_star` with
`C_star.weightDistribution 1 = 1`. -/
theorem cor_CReqENP_bullet2 {r : ℕ} (hr : 2 ≤ r) {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat) ↔
      ∃ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 1 ∧
          C_hat = C_star ∪ midwordSet C_star := by
  constructor
  · rintro ⟨hD, hz⟩
    let C_star : Set (Fin (2 ^ r + 1) → ZMod 2) := {c ∈ C_hat | Odd (hammingNorm c)}
    refine ⟨C_star, isENP1CC_oddSlice_of_isDiamondCode hr hD, ?_, ?_,
      (union_midwordSet_oddSlice_of_isDiamondCode hD).symm⟩
    · simp [C_star, isZeroedCode_iff]
    · simp only [C_star, weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte]
      exact (weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hz).2.1
  · rintro ⟨C_star, hC_star, _, hw1, rfl⟩
    exact isDiamondCode_nonzeroed_of_isENP1CC_weightOne_eq_one hC_star hw1

/-- Corollary 2, bullet 2 (complement form). -/
theorem cor_CReqENP_bullet2_codeComplement {r : ℕ} (hr : 2 ≤ r)
    {C_hat : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat) ↔
      ∃ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 1 ∧
          C_hat = C_star ∪ codeComplement C_star := by
  rw [cor_CReqENP_bullet2 hr]
  refine exists_congr fun C_star ↦ ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1).symm⟩

/-- Corollary 2, bullet 3: for `2 ≤ r`, a code is a zeroed ENP1CC if and
only if it is the even-weight slice of a zeroed diamond code. -/
theorem cor_CReqENP_bullet3 {r : ℕ} (hr : 2 ≤ r)
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsENP1CC r C_star ∧ IsZeroedCode C_star) ↔
      ∃ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Even (hammingNorm c)} := by
  constructor
  · rintro ⟨hC_star, hz⟩
    exact ⟨C_star ∪ midwordSet C_star, isDiamondCode_union_midwordSet_of_isENP1CC hC_star,
      (isZeroedCode_union_midwordSet_of_even_isENP1CC
        (even_of_isENP1CC_zeroed hC_star hz)).mpr hz,
      (evenSlice_union_midwordSet_of_even (even_of_isENP1CC_zeroed hC_star hz)).symm⟩
  · rintro ⟨C_hat, hD, hz, rfl⟩
    exact ⟨isENP1CC_evenSlice_of_isDiamondCode hr hD, (isZeroedCode_evenSlice_iff C_hat).mpr hz⟩

/-- Corollary 2, bullet 4: for `2 ≤ r`, a code is a non-zeroed ENP1CC with
`C_star.weightDistribution 1 = 2` if and only if it is the odd-weight slice of a zeroed diamond
code. -/
theorem cor_CReqENP_bullet4 {r : ℕ} (hr : 2 ≤ r)
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 2) ↔
      ∃ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Odd (hammingNorm c)} := by
  constructor
  · rintro ⟨hC_star, _, hw1⟩
    let C_hat : Set (Fin (2 ^ r + 1) → ZMod 2) := C_star ∪ midwordSet C_star
    have hD : IsDiamondCode C_hat := isDiamondCode_union_midwordSet_of_isENP1CC hC_star
    have hodd : ∀ c ∈ C_star, Odd (hammingNorm c) :=
      odd_of_isENP1CC_weightOne_pos hC_star (by omega)
    have hslice : C_star = {c ∈ C_hat | Odd (hammingNorm c)} :=
      (oddSlice_union_midwordSet_of_odd hodd).symm
    have hz_hat : IsZeroedCode C_hat := by
      by_contra hnz
      have hA1 := (weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hnz).2.1
      have hA1' : C_star.weightDistribution 1 = C_hat.weightDistribution 1 := by
        rw [hslice]
        simp only [weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte]
      omega
    exact ⟨C_hat, hD, hz_hat, hslice⟩
  · rintro ⟨C_hat, hD, hz, rfl⟩
    refine ⟨isENP1CC_oddSlice_of_isDiamondCode hr hD, ?_, ?_⟩
    · simp [isZeroedCode_iff]
    · simp only [weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte]
      exact (weightDistribution_diamond_zeroed_low hD hz).2.1

/-- Corollary 2, bullet 5: for `2 ≤ r`, a code is a non-zeroed ENP1CC with
`C_star.weightDistribution 1 = 1` if and only if it is the odd-weight slice of a non-zeroed
diamond code. -/
theorem cor_CReqENP_bullet5 {r : ℕ} (hr : 2 ≤ r)
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 1) ↔
      ∃ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Odd (hammingNorm c)} := by
  constructor
  · rintro ⟨hC_star, _, hw1⟩
    obtain ⟨hD, hnz⟩ := isDiamondCode_nonzeroed_of_isENP1CC_weightOne_eq_one hC_star hw1
    have hodd : ∀ c ∈ C_star, Odd (hammingNorm c) :=
      odd_of_isENP1CC_weightOne_pos hC_star (by omega)
    exact ⟨C_star ∪ midwordSet C_star, hD, hnz, (oddSlice_union_midwordSet_of_odd hodd).symm⟩
  · rintro ⟨C_hat, hD, hnz, rfl⟩
    refine ⟨isENP1CC_oddSlice_of_isDiamondCode hr hD, ?_, ?_⟩
    · simp [isZeroedCode_iff]
    · simp only [weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte]
      exact (weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hnz).2.1

/-- Corollary 2, bullet 6: for `2 ≤ r`, a code is a non-zeroed ENP1CC with
all even-weight codewords if and only if it is the even-weight slice of a non-zeroed diamond
code. -/
theorem cor_CReqENP_bullet6 {r : ℕ} (hr : 2 ≤ r)
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ ∀ c ∈ C_star, Even (hammingNorm c)) ↔
      ∃ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
        IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Even (hammingNorm c)} := by
  constructor
  · rintro ⟨hC_star, hz, hev⟩
    refine ⟨C_star ∪ midwordSet C_star, isDiamondCode_union_midwordSet_of_isENP1CC hC_star, ?_,
      (evenSlice_union_midwordSet_of_even hev).symm⟩
    rw [isZeroedCode_union_midwordSet_of_even_isENP1CC hev]
    exact hz
  · rintro ⟨C_hat, hD, hnz, rfl⟩
    exact ⟨isENP1CC_evenSlice_of_isDiamondCode hr hD,
      fun hz ↦ hnz ((isZeroedCode_evenSlice_iff C_hat).mp hz), fun _ hc ↦ hc.2⟩

/-- Corollary 2: full 6-bullet characterization relating zeroed and
non-zeroed diamond codes and ENP1CCs for `2 ≤ r`. -/
theorem cor_CReqENP (r : ℕ) (hr : 2 ≤ r) :
    (∀ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsDiamondCode C_hat ∧ IsZeroedCode C_hat) ↔
        ∃ C_star, IsENP1CC r C_star ∧ IsZeroedCode C_star ∧
          C_hat = C_star ∪ midwordSet C_star ∧ C_hat = C_star ∪ codeComplement C_star) ∧
    (∀ C_hat : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat) ↔
        ∃ C_star, IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 1 ∧
          C_hat = C_star ∪ midwordSet C_star ∧ C_hat = C_star ∪ codeComplement C_star) ∧
    (∀ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsENP1CC r C_star ∧ IsZeroedCode C_star) ↔
        ∃ C_hat, IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Even (hammingNorm c)}) ∧
    (∀ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 2) ↔
        ∃ C_hat, IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Odd (hammingNorm c)}) ∧
    (∀ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 1) ↔
        ∃ C_hat, IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Odd (hammingNorm c)}) ∧
    (∀ C_star : Set (Fin (2 ^ r + 1) → ZMod 2),
      (IsENP1CC r C_star ∧ ¬IsZeroedCode C_star ∧ ∀ c ∈ C_star, Even (hammingNorm c)) ↔
        ∃ C_hat, IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat ∧
          C_star = {c ∈ C_hat | Even (hammingNorm c)}) := by
  refine ⟨fun C_hat ↦ ?_, fun C_hat ↦ ?_, fun C_star ↦ cor_CReqENP_bullet3 hr,
    fun C_star ↦ cor_CReqENP_bullet4 hr, fun C_star ↦ cor_CReqENP_bullet5 hr,
    fun C_star ↦ cor_CReqENP_bullet6 hr⟩
  · constructor
    · intro h
      obtain ⟨C_star, h1, h2, h3⟩ := (cor_CReqENP_bullet1 hr).mp h
      exact ⟨C_star, h1, h2, h3,
        h3.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1)⟩
    · rintro ⟨C_star, h1, h2, h3, -⟩
      exact (cor_CReqENP_bullet1 hr).mpr ⟨C_star, h1, h2, h3⟩
  · constructor
    · intro h
      obtain ⟨C_star, h1, h2, h3, h4⟩ := (cor_CReqENP_bullet2 hr).mp h
      exact ⟨C_star, h1, h2, h3, h4,
        h4.trans (union_midwordSet_eq_union_codeComplement_of_isENP1CC h1)⟩
    · rintro ⟨C_star, h1, h2, h3, h4, -⟩
      exact (cor_CReqENP_bullet2 hr).mpr ⟨C_star, h1, h2, h3, h4⟩

/-! ### 4. Theorem 3: Weight Distributions of Diamond Codes and ENP1CCs -/

private theorem evenSlice_weightDistribution_eq_of_isDiamondCode_zeroed {r : ℕ}
    {D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD₁ : IsDiamondCode D₁) (hz₁ : IsZeroedCode D₁)
    (hD₂ : IsDiamondCode D₂) (hz₂ : IsZeroedCode D₂) :
    ({c ∈ D₁ | Even (hammingNorm c)}).weightDistribution =
      ({c ∈ D₂ | Even (hammingNorm c)}).weightDistribution := by
  ext w; simp only [weightDistribution_evenSlice]
  rw [thm_WD_SR_zeroed hD₁ hD₂ hz₁ hz₂]

private theorem evenSlice_weightDistribution_eq_of_isDiamondCode_nonzeroed {r : ℕ}
    {D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD₁ : IsDiamondCode D₁) (hz₁ : ¬IsZeroedCode D₁)
    (hD₂ : IsDiamondCode D₂) (hz₂ : ¬IsZeroedCode D₂) :
    ({c ∈ D₁ | Even (hammingNorm c)}).weightDistribution =
      ({c ∈ D₂ | Even (hammingNorm c)}).weightDistribution := by
  ext w; simp only [weightDistribution_evenSlice]
  rw [thm_WD_SR_nonzeroed hD₁ hD₂ hz₁ hz₂]

private theorem oddSlice_weightDistribution_eq_of_isDiamondCode_zeroed {r : ℕ}
    {D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD₁ : IsDiamondCode D₁) (hz₁ : IsZeroedCode D₁)
    (hD₂ : IsDiamondCode D₂) (hz₂ : IsZeroedCode D₂) :
    ({c ∈ D₁ | Odd (hammingNorm c)}).weightDistribution =
      ({c ∈ D₂ | Odd (hammingNorm c)}).weightDistribution := by
  ext w; simp only [weightDistribution_oddSlice]
  rw [thm_WD_SR_zeroed hD₁ hD₂ hz₁ hz₂]

private theorem oddSlice_weightDistribution_eq_of_isDiamondCode_nonzeroed {r : ℕ}
    {D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)} (hD₁ : IsDiamondCode D₁) (hz₁ : ¬IsZeroedCode D₁)
    (hD₂ : IsDiamondCode D₂) (hz₂ : ¬IsZeroedCode D₂) :
    ({c ∈ D₁ | Odd (hammingNorm c)}).weightDistribution =
      ({c ∈ D₂ | Odd (hammingNorm c)}).weightDistribution := by
  ext w; simp only [weightDistribution_oddSlice]
  rw [thm_WD_SR_nonzeroed hD₁ hD₂ hz₁ hz₂]

private theorem pow_div_two_eq {r : ℕ} (hr : 1 ≤ r) : 2 ^ r / 2 = 2 ^ (r - 1) := by
  conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Any two zeroed `(2 ^ r + 1, M)` ENP1CCs have identical weight distributions, with low weights
`(A₀, A₁, A₂) = (1, 0, 1)`. -/
theorem thm_WD_CR_E_zeroed_ENP1CC {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (h₁ : IsENP1CC r C₁) (hz₁ : IsZeroedCode C₁)
    (h₂ : IsENP1CC r C₂) (hz₂ : IsZeroedCode C₂) :
    C₁.weightDistribution = C₂.weightDistribution ∧
      C₁.weightDistribution 0 = 1 ∧
      C₁.weightDistribution 1 = 0 ∧
      C₁.weightDistribution 2 = 1 := by
  have hr : 2 ≤ r := by
    rcases isENP1CC_def r C₁ ▸ h₁ with ⟨C, hC, _⟩
    exact (isNP1CC_def r C ▸ hC).1
  obtain ⟨D₁, hD₁, hzD₁, rfl⟩ := (cor_CReqENP_bullet3 hr).mp ⟨h₁, hz₁⟩
  obtain ⟨D₂, hD₂, hzD₂, rfl⟩ := (cor_CReqENP_bullet3 hr).mp ⟨h₂, hz₂⟩
  have heq := evenSlice_weightDistribution_eq_of_isDiamondCode_zeroed hD₁ hzD₁ hD₂ hzD₂
  have ⟨hw0, _, hw2⟩ := weightDistribution_diamond_zeroed_low hD₁ hzD₁
  refine ⟨heq, ?_, ?_, ?_⟩ <;> simp [weightDistribution_evenSlice, hw0, hw2]

/-- Every non-zeroed `(2 ^ r + 1, M)` ENP1CC satisfies one of the three low-weight profiles
`(0, 1, 0)`, `(0, 2, 0)`, or `(0, 0, 2 ^ (r - 1) + 1)`. -/
theorem thm_WD_CR_E_nonzeroed_ENP1CC_cases {r : ℕ} {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (hC_star : IsENP1CC r C_star) (hnz : ¬IsZeroedCode C_star) :
    ((C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 1 ∧
        C_star.weightDistribution 2 = 0) ∨
      (C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 2 ∧
        C_star.weightDistribution 2 = 0) ∨
      (C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 0 ∧
        C_star.weightDistribution 2 = 2 ^ (r - 1) + 1)) := by
  have hr : 2 ≤ r := by
    rcases isENP1CC_def r C_star ▸ hC_star with ⟨C, hC, _⟩
    exact (isNP1CC_def r C ▸ hC).1
  rcases even_or_odd_of_isENP1CC hC_star with hev | hodd
  · obtain ⟨D, hD, hzD, rfl⟩ := (cor_CReqENP_bullet6 hr).mp ⟨hC_star, hnz, hev⟩
    have ⟨hw0, _, hw2⟩ := weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hzD
    rw [pow_div_two_eq (by omega : 1 ≤ r)] at hw2
    right; right
    simp [weightDistribution_evenSlice, hw0, hw2]
  · let D : Set (Fin (2 ^ r + 1) → ZMod 2) := C_star ∪ midwordSet C_star
    have hD : IsDiamondCode D := isDiamondCode_union_midwordSet_of_isENP1CC hC_star
    have hslice : C_star = {c ∈ D | Odd (hammingNorm c)} :=
      (oddSlice_union_midwordSet_of_odd hodd).symm
    by_cases hzD : IsZeroedCode D
    · have ⟨_, hw1, _⟩ := weightDistribution_diamond_zeroed_low hD hzD
      right; left
      rw [hslice]
      simp [weightDistribution_oddSlice, hw1]
    · have ⟨_, hw1, _⟩ := weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hzD
      left
      rw [hslice]
      simp [weightDistribution_oddSlice, hw1]

/-- Any two non-zeroed `(2 ^ r + 1, M)` ENP1CCs with the same `weightDistribution 1` (hence same
`(A₀, A₁, A₂)` profile and same parity) have identical weight distributions. -/
theorem weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq {r : ℕ}
    {C₁ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2)}
    (h₁ : IsENP1CC r C₁) (hnz₁ : ¬IsZeroedCode C₁)
    (h₂ : IsENP1CC r C₂) (hnz₂ : ¬IsZeroedCode C₂)
    (hw1 : C₁.weightDistribution 1 = C₂.weightDistribution 1) :
    C₁.weightDistribution = C₂.weightDistribution := by
  have hr : 2 ≤ r := by
    rcases isENP1CC_def r C₁ ▸ h₁ with ⟨C, hC, _⟩
    exact (isNP1CC_def r C ▸ hC).1
  have hzero_even : ∀ {S : Set (Fin (2 ^ r + 1) → ZMod 2)},
      IsENP1CC r S → ¬IsZeroedCode S → S.weightDistribution 1 = 0 →
      ∀ c ∈ S, Even (hammingNorm c) := by
    intro S hS _ hS1
    rcases even_or_odd_of_isENP1CC hS with hev | hodd
    · exact hev
    · exfalso
      let D : Set (Fin (2 ^ r + 1) → ZMod 2) := S ∪ midwordSet S
      have hD : IsDiamondCode D := isDiamondCode_union_midwordSet_of_isENP1CC hS
      have hS_eq : S = {c ∈ D | Odd (hammingNorm c)} :=
        (oddSlice_union_midwordSet_of_odd hodd).symm
      rw [hS_eq] at hS1
      simp only [weightDistribution_oddSlice, show Odd 1 by decide, ↓reduceIte] at hS1
      by_cases hzD : IsZeroedCode D
      · have hD1 := (weightDistribution_diamond_zeroed_low hD hzD).2.1
        omega
      · have hD1 := (weightDistribution_diamond_nonzeroed_low (by omega : 1 ≤ r) hD hzD).2.1
        omega
  rcases thm_WD_CR_E_nonzeroed_ENP1CC_cases h₁ hnz₁ with
      ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩ | ⟨_, hc1, _⟩
  · have hc2 : C₂.weightDistribution 1 = 1 := hw1.symm.trans hc1
    obtain ⟨D₁, hD₁, hnzD₁, rfl⟩ := (cor_CReqENP_bullet5 hr).mp ⟨h₁, hnz₁, hc1⟩
    obtain ⟨D₂, hD₂, hnzD₂, rfl⟩ := (cor_CReqENP_bullet5 hr).mp ⟨h₂, hnz₂, hc2⟩
    exact oddSlice_weightDistribution_eq_of_isDiamondCode_nonzeroed hD₁ hnzD₁ hD₂ hnzD₂
  · have hc2 : C₂.weightDistribution 1 = 2 := hw1.symm.trans hc1
    obtain ⟨D₁, hD₁, hzD₁, rfl⟩ := (cor_CReqENP_bullet4 hr).mp ⟨h₁, hnz₁, hc1⟩
    obtain ⟨D₂, hD₂, hzD₂, rfl⟩ := (cor_CReqENP_bullet4 hr).mp ⟨h₂, hnz₂, hc2⟩
    exact oddSlice_weightDistribution_eq_of_isDiamondCode_zeroed hD₁ hzD₁ hD₂ hzD₂
  · have hc2 : C₂.weightDistribution 1 = 0 := hw1.symm.trans hc1
    obtain ⟨D₁, hD₁, hnzD₁, rfl⟩ :=
      (cor_CReqENP_bullet6 hr).mp ⟨h₁, hnz₁, hzero_even h₁ hnz₁ hc1⟩
    obtain ⟨D₂, hD₂, hnzD₂, rfl⟩ :=
      (cor_CReqENP_bullet6 hr).mp ⟨h₂, hnz₂, hzero_even h₂ hnz₂ hc2⟩
    exact evenSlice_weightDistribution_eq_of_isDiamondCode_nonzeroed hD₁ hnzD₁ hD₂ hnzD₂

private theorem exists_three_nonzeroed_ENP1CC_profiles {r : ℕ} (hr : 2 ≤ r) :
    (∃ C₁ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₁ ∧ ¬IsZeroedCode C₁ ∧
      C₁.weightDistribution 0 = 0 ∧ C₁.weightDistribution 1 = 1 ∧
      C₁.weightDistribution 2 = 0) ∧
    (∃ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₂ ∧ ¬IsZeroedCode C₂ ∧
      C₂.weightDistribution 0 = 0 ∧ C₂.weightDistribution 1 = 2 ∧
      C₂.weightDistribution 2 = 0) ∧
    (∃ C₃ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₃ ∧ ¬IsZeroedCode C₃ ∧
      C₃.weightDistribution 0 = 0 ∧ C₃.weightDistribution 1 = 0 ∧
      C₃.weightDistribution 2 = 2 ^ (r - 1) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · let C₁ := oddExtendCode (modelTypeBZeroed r)
    have h1 : IsENP1CC r C₁ :=
      (isENP1CC_def r C₁).mpr ⟨modelTypeBZeroed r, isNP1CC_modelTypeBZeroed hr, Or.inr rfl⟩
    refine ⟨C₁, h1, not_isZeroedCode_oddExtendCode _, ?_, ?_, ?_⟩
    · exact weightDistribution_oddExtendCode_of_even _ (by decide)
    · rw [weightDistribution_oddExtendCode_of_odd _ (by decide),
        weightDistribution_modelTypeBZeroed_zero, weightDistribution_modelTypeBZeroed_one]
    · exact weightDistribution_oddExtendCode_of_even _ (by decide)
  · let C₂ := oddExtendCode (modelTypeAZeroed r)
    have h2 : IsENP1CC r C₂ :=
      (isENP1CC_def r C₂).mpr ⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, Or.inr rfl⟩
    refine ⟨C₂, h2, not_isZeroedCode_oddExtendCode _, ?_, ?_, ?_⟩
    · exact weightDistribution_oddExtendCode_of_even _ (by decide)
    · rw [weightDistribution_oddExtendCode_of_odd _ (by decide),
        weightDistribution_modelTypeAZeroed_zero, weightDistribution_modelTypeAZeroed_one]
    · exact weightDistribution_oddExtendCode_of_even _ (by decide)
  · let C₃ := evenExtendCode (modelTypeANonzeroed r)
    have h3 : IsENP1CC r C₃ :=
      (isENP1CC_def r C₃).mpr ⟨modelTypeANonzeroed r, isNP1CC_modelTypeANonzeroed hr, Or.inl rfl⟩
    have hnz3 : ¬IsZeroedCode C₃ := by
      rw [isZeroedCode_evenExtendCode]
      exact not_isZeroedCode_modelTypeANonzeroed r
    have hC3_1 : C₃.weightDistribution 1 = 0 :=
      weightDistribution_evenExtendCode_of_odd (modelTypeANonzeroed r) (by decide)
    refine ⟨C₃, h3, hnz3, ?_, hC3_1, ?_⟩
    · rw [weightDistribution_evenExtendCode_zero,
        weightDistribution_modelTypeANonzeroed_zero]
    · rcases thm_WD_CR_E_nonzeroed_ENP1CC_cases h3 hnz3 with h | h | h
      · omega
      · omega
      · exact h.2.2

/-- Theorem 3: for `2 ≤ r`, zeroed and non-zeroed `(2 ^ r + 1, 2M)`
diamond codes each have a unique weight distribution, zeroed `(2 ^ r + 1, M)` ENP1CCs have a
unique weight distribution, and non-zeroed `(2 ^ r + 1, M)` ENP1CCs have exactly three possible
weight distributions realized respectively by `(A₀, A₁, A₂) = (0, 1, 0)`, `(0, 2, 0)`, and
`(0, 0, 2 ^ (r - 1) + 1)`. -/
theorem thm_WD_CR_E (r : ℕ) (hr : 2 ≤ r) :
    (∀ ⦃D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsDiamondCode D₁ → IsDiamondCode D₂ → IsZeroedCode D₁ → IsZeroedCode D₂ →
        D₁.weightDistribution = D₂.weightDistribution) ∧
    (∀ ⦃D₁ D₂ : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsDiamondCode D₁ → IsDiamondCode D₂ → ¬IsZeroedCode D₁ → ¬IsZeroedCode D₂ →
        D₁.weightDistribution = D₂.weightDistribution) ∧
    (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C₁ → IsZeroedCode C₁ → IsENP1CC r C₂ → IsZeroedCode C₂ →
        C₁.weightDistribution = C₂.weightDistribution) ∧
    (∀ ⦃C_star : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C_star → ¬IsZeroedCode C_star →
        (C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 1 ∧
          C_star.weightDistribution 2 = 0) ∨
        (C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 2 ∧
          C_star.weightDistribution 2 = 0) ∨
        (C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 0 ∧
          C_star.weightDistribution 2 = 2 ^ (r - 1) + 1)) ∧
    (∀ ⦃C₁ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2)⦄,
      IsENP1CC r C₁ → ¬IsZeroedCode C₁ → IsENP1CC r C₂ → ¬IsZeroedCode C₂ →
        C₁.weightDistribution 1 = C₂.weightDistribution 1 →
        C₁.weightDistribution = C₂.weightDistribution) ∧
    ((∃ C₁ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₁ ∧ ¬IsZeroedCode C₁ ∧
        C₁.weightDistribution 0 = 0 ∧ C₁.weightDistribution 1 = 1 ∧
        C₁.weightDistribution 2 = 0) ∧
      (∃ C₂ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₂ ∧ ¬IsZeroedCode C₂ ∧
        C₂.weightDistribution 0 = 0 ∧ C₂.weightDistribution 1 = 2 ∧
        C₂.weightDistribution 2 = 0) ∧
      (∃ C₃ : Set (Fin (2 ^ r + 1) → ZMod 2), IsENP1CC r C₃ ∧ ¬IsZeroedCode C₃ ∧
        C₃.weightDistribution 0 = 0 ∧ C₃.weightDistribution 1 = 0 ∧
        C₃.weightDistribution 2 = 2 ^ (r - 1) + 1)) :=
  ⟨fun _ _ hD₁ hD₂ hz₁ hz₂ ↦ thm_WD_SR_zeroed hD₁ hD₂ hz₁ hz₂,
    fun _ _ hD₁ hD₂ hnz₁ hnz₂ ↦ thm_WD_SR_nonzeroed hD₁ hD₂ hnz₁ hnz₂,
    fun _ _ h₁ hz₁ h₂ hz₂ ↦ (thm_WD_CR_E_zeroed_ENP1CC h₁ hz₁ h₂ hz₂).1,
    fun _ hC hnz ↦ thm_WD_CR_E_nonzeroed_ENP1CC_cases hC hnz,
    fun _ _ h₁ hnz₁ h₂ hnz₂ hw1 ↦
      weightDistribution_eq_of_isENP1CC_nonzeroed_of_weightOne_eq h₁ hnz₁ h₂ hnz₂ hw1,
    exists_three_nonzeroed_ENP1CC_profiles hr⟩

end Papers.arxiv_2605_12148
