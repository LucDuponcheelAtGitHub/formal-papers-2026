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
public import Papers.arxiv_2605_12148.ParityAndBounds
public import Papers.arxiv_2605_12148.PartnerStructure
public import Papers.arxiv_2605_12148.TypeCRealizations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Type C Non-Existence at `r = 2`, Source Discrepancy Counterexamples, and Joint Non-Vacuity

This module proves that no Type C `NP1CC` exists at `r = 2` (`n = 4`, `M = 4`), constructs
explicit standard-axiom counterexamples witnessing four literal misstatements in
`arXiv:2605.12148v1`, and establishes joint non-vacuity of the NP1CC, ENP1CC, and diamond code
families on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12148.not_isTypeCNP1CC_two`: every `(4, 4)` `NP1CC` is of Type A or Type B.
* `Papers.arxiv_2605_12148.diamondCode3`: the `(3, 4)` diamond code `{x | x 2 = 0}` at `r = 1`.
* `Papers.arxiv_2605_12148.erratum_lem_paramSCR_fin_three`: refutes `r ≥ 2` without `4 ≤ m` in
  Lemma 5 (`WD_PC_AR.tex:335–350`) via `diamondCode3`.
* `Papers.arxiv_2605_12148.erratum_thm_WD_ENP1CC_part1`,
  `Papers.arxiv_2605_12148.erratum_thm_WD_ENP1CC_part1_r2`: refutes `A_n(C*) = 1` for zeroed
  ENP1CCs (`A_n(C*) = 2` for all `2 ≤ r`).
* `Papers.arxiv_2605_12148.erratum_thm_WD_ENP1CC_part3_r2`: refutes the minus sign in the odd
  `i > 1` formula of Theorem 8, part 3 (`WD_PC_AR.tex:747`) at `r = 2`, `i = 3, 5`.
* `Papers.arxiv_2605_12148.erratum_thm_diamond_part1_r2`: refutes the minus sign in the odd
  `i > 1` formula for zeroed diamond codes (`WD_PC_AR.tex:778`) at `r = 2`, `i = 3, 5`.
* `Papers.arxiv_2605_12148.nonvacuity_r2_models`: joint non-vacuity witness at `r = 2` and
  `3 ≤ r`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Lemma 5 (`WD_PC_AR.tex:336–350`): parameter solution at `m = 3, M' = 4` (`r = 1`).
  * Theorem 8, parts 1 and 3 (`WD_PC_AR.tex:726–748`) and Theorem 9, part 1
    (`WD_PC_AR.tex:763–779`).

## Formalization Notes

1. Lemma 5 (`WD_PC_AR.tex:348–349`) omits the hypothesis `4 ≤ m` (`2 ≤ r`): at
   `m = 3`, `diamondCode3 = {x : Fin 3 → ZMod 2 | x 2 = 0}` is a `(3, 4)` diamond code (`r = 1`).
2. Theorem 8, part 1 (`WD_PC_AR.tex:730`) asserts `A_n(C*) = 1` for every zeroed
   ENP1CC, whereas `A_n(C*) = 2` for every `2 ≤ r`.
3. Theorem 8, part 3 (`WD_PC_AR.tex:747`) and Theorem 9, part 1 (`WD_PC_AR.tex:778`)
   write `-(n - 1)(Δ_{i-1} + Δ_{i-2})` instead of `+(n - 1)(Δ_{i-1} + Δ_{i-2})` for odd `i > 1`.
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Non-Existence of Type C NP1CCs at `r = 2` -/

private theorem zmod2_add_self_err {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private theorem zmod2_add_cancel_err {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self_err, zero_add]

private theorem hammingDist_eq_hammingNorm_add_err {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm_sub]; congr 1; ext i
  exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (x i) (y i)

private theorem hammingNorm_add_single_err {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ZMod 2) (i : ι) :
    hammingNorm (u + Pi.single (M := fun _ ↦ ZMod 2) i 1) =
      if u i = 0 then hammingNorm u + 1 else hammingNorm u - 1 := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if u j ≠ 0 then 1 else 0) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
        (if (u + Pi.single (M := fun _ ↦ ZMod 2) i 1) j ≠ 0 then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.univ.erase i, if u j ≠ 0 then 1 else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]; simp only [Pi.add_apply, Pi.single_eq_same]
  generalize ∑ j ∈ Finset.univ.erase i, (if u j ≠ 0 then (1 : ℕ) else 0) = s
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 (u i) with h | h <;> rw [h]
  · simp [h10, Nat.add_comm]
  · simp [h10, h11]

private theorem eq_allOnesWord_of_hammingNorm_eq_card {m : ℕ} {w : Fin m → ZMod 2}
    (hw : hammingNorm w = m) : w = allOnesWord (Fin m) := by
  ext i
  by_contra hne
  have hi0 : w i = 0 :=
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (w i) (by simpa [allOnesWord_apply] using hne)
  have hsub : (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_erase.mpr ⟨fun hji ↦ hj.2 (hji ▸ hi0), Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  change hammingNorm w ≤ m - 1 at hle
  have hm : 1 ≤ m := Fin.pos i
  omega

private theorem eq_allOnesWord_add_single_of_hammingNorm_eq_pred {m : ℕ} (hm : 1 ≤ m)
    {w : Fin m → ZMod 2} (hw : hammingNorm w = m - 1) :
    ∃ k : Fin m, w = allOnesWord (Fin m) + Pi.single (M := fun _ ↦ ZMod 2) k 1 := by
  have hlt : (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0).card <
      (Finset.univ : Finset (Fin m)).card := by
    change hammingNorm w < Fintype.card (Fin m)
    rw [Fintype.card_fin, hw]
    exact Nat.sub_lt hm Nat.zero_lt_one
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
  refine ⟨k, ?_⟩
  let w' := w + Pi.single (M := fun _ ↦ ZMod 2) k 1
  have hw' : hammingNorm w' = m := by
    rw [hammingNorm_add_single_err, ite_eq_left_iff.mpr fun h ↦ absurd hk h, hw]; omega
  have h1 := eq_allOnesWord_of_hammingNorm_eq_card hw'
  calc w = w + (Pi.single (M := fun _ ↦ ZMod 2) k 1 +
      Pi.single (M := fun _ ↦ ZMod 2) k 1) := by
        rw [zmod2_add_self_err, add_zero]
    _ = w' + Pi.single (M := fun _ ↦ ZMod 2) k 1 := by rw [← add_assoc]
    _ = allOnesWord (Fin m) + Pi.single (M := fun _ ↦ ZMod 2) k 1 := by rw [h1]

private theorem fin4_dist_of_three_le {c₁ c₂ c₃ : Fin 4 → ZMod 2}
    (hc₁ : hammingNorm c₁ = 1 ∨ hammingNorm c₁ = 2) (h23 : c₂ ≠ c₃)
    (hw2 : 3 ≤ hammingNorm c₂) (hd2 : 3 ≤ hammingDist c₁ c₂)
    (hw3 : 3 ≤ hammingNorm c₃) (hd3 : 3 ≤ hammingDist c₁ c₃) :
    hammingDist c₂ c₃ = hammingNorm c₁ := by
  have hbound : ∀ w : Fin 4 → ZMod 2, hammingNorm w ≤ 4 := fun w ↦ by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := w)
  rcases hc₁ with h1 | h2
  · obtain ⟨a, hc1⟩ := (hammingDist_eq_one_iff_exists_single 0 c₁).mp
      (by simpa [hammingDist_zero_left] using h1)
    rw [zero_add] at hc1; subst hc1
    have hmem : ∀ w : Fin 4 → ZMod 2, 3 ≤ hammingNorm w →
        3 ≤ hammingDist (Pi.single (M := fun _ ↦ ZMod 2) a 1) w →
        w = allOnesWord (Fin 4) ∨
          w = allOnesWord (Fin 4) + Pi.single (M := fun _ ↦ ZMod 2) a 1 := by
      intro w hw hd
      have hwb := hbound w
      rw [hammingDist_eq_hammingNorm_add_err, add_comm, hammingNorm_add_single_err] at hd
      by_cases hwa : w a = 0
      · have hlt : hammingNorm w ≤ 3 := by
          have hsub : (Finset.univ.filter fun j : Fin 4 ↦ w j ≠ 0) ⊆ Finset.univ.erase a := by
            intro j hj; rw [Finset.mem_filter] at hj
            exact Finset.mem_erase.mpr ⟨fun hja ↦ hj.2 (hja ▸ hwa), Finset.mem_univ j⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin] at hle
          exact hle
        obtain ⟨k, rfl⟩ := eq_allOnesWord_add_single_of_hammingNorm_eq_pred (by decide : 1 ≤ 4)
          (by omega : hammingNorm w = 3)
        have hka : k = a := by
          by_contra hne'
          simp [allOnesWord_apply, Pi.single_eq_of_ne (Ne.symm hne')] at hwa
        exact Or.inr (hka ▸ rfl)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwa] at hd
        exact Or.inl (eq_allOnesWord_of_hammingNorm_eq_card (by omega))
    rcases hmem c₂ hw2 hd2 with rfl | rfl <;> rcases hmem c₃ hw3 hd3 with h | h
    · exact absurd h.symm h23
    · rw [h, hammingDist_eq_hammingNorm_add_err, zmod2_add_cancel_err]
    · rw [h, hammingDist_eq_hammingNorm_add_err, add_comm, zmod2_add_cancel_err]
    · exact absurd h.symm h23
  · obtain ⟨a, b, _, hc1_eq⟩ := TauCeti.eq_single_add_single_of_hammingNorm_eq_two h2
    let ea : Fin 4 → ZMod 2 := Pi.single a 1
    let eb : Fin 4 → ZMod 2 := Pi.single b 1
    have hmem : ∀ w : Fin 4 → ZMod 2, 3 ≤ hammingNorm w → 3 ≤ hammingDist c₁ w →
        w = allOnesWord (Fin 4) + ea ∨ w = allOnesWord (Fin 4) + eb := by
      intro w hw hd
      have hwb := hbound w
      have hne_all : w ≠ allOnesWord (Fin 4) := by
        intro h; subst h
        have hd_all : hammingDist c₁ (allOnesWord (Fin 4)) = 2 := by
          rw [hammingDist_eq_hammingNorm_add_err, add_comm, ← wordComplement_def,
            hammingNorm_wordComplement, Fintype.card_fin, h2]
        omega
      have hw3' : hammingNorm w = 3 := by
        by_contra hne3
        exact hne_all (eq_allOnesWord_of_hammingNorm_eq_card (by omega))
      obtain ⟨k, rfl⟩ := eq_allOnesWord_add_single_of_hammingNorm_eq_pred (by decide : 1 ≤ 4) hw3'
      have hcomp_c1 : hammingNorm (allOnesWord (Fin 4) + c₁) = 2 := by
        rw [← wordComplement_def, hammingNorm_wordComplement, Fintype.card_fin, h2]
      have hd_val : hammingDist c₁ (allOnesWord (Fin 4) + Pi.single k 1) =
          if (allOnesWord (Fin 4) + c₁) k = 0 then 3 else 1 := by
        rw [hammingDist_eq_hammingNorm_add_err, ← add_assoc, add_comm c₁ _,
          hammingNorm_add_single_err, hcomp_c1]
      have hc1k : c₁ k = 1 := by
        by_contra hne1
        have hk0 : (allOnesWord (Fin 4) + c₁) k ≠ 0 := by
          simp only [Pi.add_apply, allOnesWord_apply]
          have hc0 : c₁ k = 0 := (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) (c₁ k) hne1
          simp [hc0]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0] at hd_val
        omega
      have hkab : k = a ∨ k = b := by
        by_contra hnot; push Not at hnot
        have hk0 : c₁ k = 0 := by
          rw [hc1_eq]; simp [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2]
        rw [hk0] at hc1k; exact absurd hc1k (by decide)
      rcases hkab with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum_ab : ∀ x y : Fin 4 → ZMod 2,
        (allOnesWord (Fin 4) + x) + (allOnesWord (Fin 4) + y) = x + y := by
      intro x y
      rw [add_assoc, add_left_comm x (allOnesWord (Fin 4)) y, ← add_assoc,
        zmod2_add_self_err, zero_add]
    rcases hmem c₂ hw2 hd2 with rfl | rfl <;> rcases hmem c₃ hw3 hd3 with h | h
    · exact absurd h.symm h23
    · rw [h, hammingDist_eq_hammingNorm_add_err, hsum_ab, ← hc1_eq, h2]
    · rw [h, hammingDist_eq_hammingNorm_add_err, hsum_ab, add_comm eb ea, ← hc1_eq, h2]
    · exact absurd h.symm h23

/-- No Type C `(4, 4)` `NP1CC` exists (`r = 2`): every `(4, 4)` `NP1CC` is of Type A or Type B. -/
theorem not_isTypeCNP1CC_two (C : Set (Fin 4 → ZMod 2)) (hC : IsNP1CC 2 C) :
    ¬IsTypeCNP1CC C := by
  classical
  have hcard : Nat.card C = 4 := by
    have hc := (isNP1CC_def 2 C ▸ hC).2.2
    rw [show 2 ^ (2 ^ 2 - 2) = 4 by decide] at hc
    exact hc
  have hne : C.Nonempty := by
    have hpos : 0 < Nat.card C := by omega
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨x, hx⟩
  obtain ⟨c₀, hc₀⟩ := hne
  let C₀ : Set (Fin 4 → ZMod 2) := codeTranslate c₀ C
  have hC₀ : IsNP1CC 2 C₀ := isNP1CC_codeTranslate.mpr hC
  have h0 : (0 : Fin 4 → ZMod 2) ∈ C₀ := by
    simpa [C₀, mem_codeTranslate, zmod2_add_self_err] using hc₀
  have hcard₀ : Nat.card C₀ = 4 := by rwa [natCard_codeTranslate]
  obtain ⟨⟨c₁, ⟨hc₁, hd01⟩, huniq0⟩, hge0⟩ := existsUnique_partner_of_isNP1CC hC₀ h0
  obtain ⟨⟨c₁', ⟨hc₁', hd1'⟩, huniq1⟩, hge1⟩ := existsUnique_partner_of_isNP1CC hC₀ hc₁
  have hc₁_ne0 : c₁ ≠ 0 := by rintro rfl; simp at hd01
  have hc₁'_eq0 : c₁' = 0 := by
    refine (huniq1 0 ⟨h0, ?_⟩).symm
    rwa [hammingDist_comm]
  subst hc₁'_eq0
  have hrem_ncard : (C₀ \ ({0, c₁} : Set (Fin 4 → ZMod 2))).ncard = 2 := by
    have hsub : ({0, c₁} : Set (Fin 4 → ZMod 2)) ⊆ C₀ := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have hnc_pair : ({0, c₁} : Set (Fin 4 → ZMod 2)).ncard = 2 := Set.ncard_pair hc₁_ne0.symm
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite C₀)
    rw [← Nat.card_coe_set_eq C₀, hcard₀, hnc_pair] at hsum
    omega
  obtain ⟨c₂, c₃, hc23, hrem_eq⟩ := Set.ncard_eq_two.mp hrem_ncard
  have hc2_mem : c₂ ∈ C₀ \ ({0, c₁} : Set (Fin 4 → ZMod 2)) := by rw [hrem_eq]; simp
  have hc3_mem : c₃ ∈ C₀ \ ({0, c₁} : Set (Fin 4 → ZMod 2)) := by rw [hrem_eq]; simp
  rcases hc2_mem with ⟨hc₂, hc2_not⟩
  rcases hc3_mem with ⟨hc₃, hc3_not⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc2_not hc3_not
  have hw2 : 3 ≤ hammingNorm c₂ := by
    simpa [hammingDist_zero_left] using hge0 c₁ c₂ hc₁ hd01 hc₂ hc2_not.1 hc2_not.2
  have hd2 : 3 ≤ hammingDist c₁ c₂ := hge1 0 c₂ h0 hd1' hc₂ hc2_not.2 hc2_not.1
  have hw3 : 3 ≤ hammingNorm c₃ := by
    simpa [hammingDist_zero_left] using hge0 c₁ c₃ hc₁ hd01 hc₃ hc3_not.1 hc3_not.2
  have hd3 : 3 ≤ hammingDist c₁ c₃ := hge1 0 c₃ h0 hd1' hc₃ hc3_not.2 hc3_not.1
  have hnorm1 : hammingNorm c₁ = 1 ∨ hammingNorm c₁ = 2 := by
    simpa [hammingDist_zero_left] using hd01
  have hd23 : hammingDist c₂ c₃ = hammingNorm c₁ :=
    fin4_dist_of_three_le hnorm1 hc23 hw2 hd2 hw3 hd3
  have hC₀_eq : C₀ = {0, c₁, c₂, c₃} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hx1 : x = c₁
        · exact Or.inr (Or.inl hx1)
        · have hmem : x ∈ ({c₂, c₃} : Set (Fin 4 → ZMod 2)) := by
            rw [← hrem_eq]; exact ⟨hx, by simp [hx0, hx1]⟩
          rcases hmem with rfl | rfl <;>
            [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hpartner_dist : ∀ ⦃u v : Fin 4 → ZMod 2⦄,
      AreNP1CCPartners C₀ u v → hammingDist u v = hammingNorm c₁ := by
    intro u v hp
    rw [areNP1CCPartners_def] at hp
    rcases hp with ⟨hu, hv, huv⟩
    rw [hC₀_eq] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · simp at huv
    · rw [hammingDist_zero_left]
    · rw [hammingDist_zero_left] at huv; omega
    · rw [hammingDist_zero_left] at huv; omega
    · rw [hammingDist_zero_right]
    · simp at huv
    · omega
    · omega
    · rw [hammingDist_comm, hammingDist_zero_left] at huv; omega
    · rw [hammingDist_comm] at huv; omega
    · simp at huv
    · exact hd23
    · rw [hammingDist_comm, hammingDist_zero_left] at huv; omega
    · rw [hammingDist_comm] at huv; omega
    · rw [hammingDist_comm]; exact hd23
    · simp at huv
  have hnotC₀ : ¬IsTypeCNP1CC C₀ := by
    rw [isTypeCNP1CC_def, not_and_or, not_not, not_not, isTypeANP1CC_def, isTypeBNP1CC_def]
    rcases hnorm1 with h1 | h2
    · exact Or.inl (fun _ _ hp ↦ (hpartner_dist hp).trans h1)
    · exact Or.inr (fun _ _ hp ↦ (hpartner_dist hp).trans h2)
  rwa [← isTypeCNP1CC_codeTranslate (x := c₀) (C := C)]

/-! ### 2. Computable Neighbor-Count Helper and Lemma 5 at `m = 3` -/

private theorem codeNeighborCount_eq_card_filter {m : ℕ} (P : (Fin m → ZMod 2) → Prop)
    [DecidablePred P] (x : Fin m → ZMod 2) :
    codeNeighborCount {y : Fin m → ZMod 2 | P y} x =
      (Finset.univ.filter fun i : Fin m ↦ P (x + Pi.single (M := fun _ ↦ ZMod 2) i 1)).card := by
  classical
  rw [codeNeighborCount_def]
  let f : Fin m → (Fin m → ZMod 2) := fun i ↦ x + Pi.single (M := fun _ ↦ ZMod 2) i 1
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    have hsingle : Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) = Pi.single j 1 := by
      rw [← zmod2_add_cancel_err x (Pi.single i 1), hij, zmod2_add_cancel_err]
    by_contra hne
    have hv := congrFun hsingle i
    simp [hne] at hv
  have himg : {y : Fin m → ZMod 2 | hammingDist x y = 1 ∧ y ∈ ({y | P y} : Set _)} =
      ((Finset.univ.filter fun i : Fin m ↦ P (f i)).image f : Set (Fin m → ZMod 2)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, hammingDist_eq_one_iff_exists_single]
    exact ⟨fun ⟨⟨i, hi⟩, hy⟩ ↦ ⟨i, by simpa [f, hi] using hy, hi.symm⟩,
      fun ⟨i, hy, hi⟩ ↦ ⟨⟨i, hi.symm⟩, by simpa [f, hi] using hy⟩⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]

private theorem noncodeNeighborCount_eq_sub_codeNeighborCount {m : ℕ}
    (C : Set (Fin m → ZMod 2)) (x : Fin m → ZMod 2) :
    noncodeNeighborCount C x = m - codeNeighborCount C x := by
  have h := codeNeighborCount_add_noncodeNeighborCount C x
  rw [Fintype.card_fin] at h
  omega

/-- The `(3, 4)` diamond code `{x : Fin 3 → ZMod 2 | x 2 = 0}` at parameter `r = 1`. -/
def diamondCode3 : Set (Fin 3 → ZMod 2) :=
  {x : Fin 3 → ZMod 2 | x 2 = 0}

theorem diamondCode3_def : diamondCode3 = {x : Fin 3 → ZMod 2 | x 2 = 0} := by rfl

@[simp]
theorem mem_diamondCode3 {x : Fin 3 → ZMod 2} : x ∈ diamondCode3 ↔ x 2 = 0 := by rfl

/-- Counterexample to Lemma 5 (`WD_PC_AR.tex:348–349`) without `4 ≤ m`:
`diamondCode3` is a `(3, 4)` diamond code (`r = 1`), violating `2 ≤ r ∧ m = 2 ^ r + 1`. -/
theorem erratum_lem_paramSCR_fin_three :
    IsDiamondCode diamondCode3 ∧ Nat.card diamondCode3 = 4 ∧
      ¬∃ r : ℕ, 2 ≤ r ∧ 3 = 2 ^ r + 1 ∧ 4 = 2 * 2 ^ (2 ^ r - r) := by
  have hD : IsDiamondCode diamondCode3 := by
    rw [isDiamondCode_def, hasQuotientMatrix_def, diamondCode3_def]
    refine ⟨⟨0, rfl⟩, ⟨Pi.single 2 1, by simp⟩, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
    · rw [noncodeNeighborCount_eq_sub_codeNeighborCount,
        codeNeighborCount_eq_card_filter (fun y : Fin 3 → ZMod 2 ↦ y 2 = 0) c,
        diamondQuotientMatrix_zero_zero, diamondQuotientMatrix_zero_one]
      have hc2 : c 2 = 0 := hc
      have hcard2 : (Finset.univ.filter fun i : Fin 3 ↦
          (c + Pi.single (M := fun _ ↦ ZMod 2) i 1) 2 = 0).card = 2 := by
        revert c hc2; decide
      rw [hcard2]; decide
    · rw [noncodeNeighborCount_eq_sub_codeNeighborCount,
        codeNeighborCount_eq_card_filter (fun y : Fin 3 → ZMod 2 ↦ y 2 = 0) x,
        diamondQuotientMatrix_one_zero, diamondQuotientMatrix_one_one]
      have hx2 : x 2 ≠ 0 := hx
      have hcard1 : (Finset.univ.filter fun i : Fin 3 ↦
          (x + Pi.single (M := fun _ ↦ ZMod 2) i 1) 2 = 0).card = 1 := by
        revert x hx2; decide
      rw [hcard1]; decide
  have hcard : Nat.card diamondCode3 = 4 := by
    have heq := two_pow_eq_pred_mul_natCard_of_isDiamondCode hD
    omega
  refine ⟨hD, hcard, ?_⟩
  rintro ⟨r, hr2, hm, -⟩
  have h4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr2
  omega

/-! ### 3. Counterexamples to Theorem 8 and the Diamond Weight Theorem -/

private theorem weightDistribution_perfect_top {r : ℕ} (hr : 2 ≤ r)
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1)
    (hall : allOnesWord (Fin (2 ^ r - 1)) ∈ P) :
    P.weightDistribution (2 ^ r) = 0 ∧
      P.weightDistribution (2 ^ r - 1) = 1 ∧
      P.weightDistribution (2 ^ r - 2) = 0 := by
  have htop : P.weightDistribution (2 ^ r) = 0 := by
    refine Set.weightDistribution_eq_zero_of_card_lt ?_
    rw [Fintype.card_fin]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hpred : P.weightDistribution (2 ^ r - 1) = 1 := by
    rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨allOnesWord (Fin (2 ^ r - 1)), hall, by simp⟩, fun ⟨y, _, hwy⟩ ↦ Subtype.ext ?_⟩
    exact eq_allOnesWord_of_hammingNorm_eq_card hwy
  have hpred2 : P.weightDistribution (2 ^ r - 2) = 0 := by
    by_contra hne
    obtain ⟨y, hy, hwy⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite P)).mp hne
    have hdist1 : hammingDist (allOnesWord (Fin (2 ^ r - 1))) y = 1 := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm_add_err, add_comm, ← wordComplement_def,
        hammingNorm_wordComplement, Fintype.card_fin, hwy]
      have h4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
      omega
    obtain ⟨c, -, huniq⟩ := lem_Pradius_of_isPerfectCode hP (allOnesWord (Fin (2 ^ r - 1)))
    have hy_eq : y = allOnesWord (Fin (2 ^ r - 1)) :=
      (huniq y ⟨hy, hdist1.le⟩).trans (huniq _ ⟨hall, by simp⟩).symm
    rw [hy_eq, hammingNorm_allOnesWord (Fin (2 ^ r - 1)), Fintype.card_fin] at hwy
    have h4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    omega
  exact ⟨htop, hpred, hpred2⟩

/-- Counterexample for all `2 ≤ r` to Theorem 8 part 1 (`WD_PC_AR.tex:730`),
which claims `A_n(C*) = 1`, whereas `A_n(C*) = 2` for
`C* = evenExtendCode (modelTypeAZeroed r)`. -/
theorem erratum_thm_WD_ENP1CC_part1 {r : ℕ} (hr : 2 ≤ r) :
    let C_star : Set (Fin (2 ^ r + 1) → ZMod 2) := evenExtendCode (modelTypeAZeroed r)
    IsENP1CC r C_star ∧ IsZeroedCode C_star ∧
      C_star.weightDistribution (2 ^ r) = 2 ∧ C_star.weightDistribution (2 ^ r) ≠ 1 := by
  intro C_star
  have h4 : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
  have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hpos1 : 0 < 2 ^ r - 1 := by omega
  obtain ⟨htop, hpred, hpred2⟩ := weightDistribution_perfect_top hr
    (isPerfectCode_modelZeroedPerfectCode r) (allOnesWord_mem_modelZeroedPerfectCode hr)
  have hwd : C_star.weightDistribution (2 ^ r) = 2 := by
    rw [weightDistribution_evenExtendCode_of_even_pos _ hev hpos, modelTypeAZeroed_def,
      weightDistribution_simpConstNP1CC_pos _ _ hpos1,
      weightDistribution_simpConstNP1CC_pos _ _ hpos,
      show 2 ^ r - 1 - 1 = 2 ^ r - 2 by omega, htop, hpred, hpred2]
  refine ⟨?_, isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed r), hwd, by omega⟩
  rw [isENP1CC_def]
  exact ⟨modelTypeAZeroed r, isNP1CC_modelTypeAZeroed hr, Or.inl rfl⟩

/-- Concrete `r = 2` (`n = 4`) instance of `erratum_thm_WD_ENP1CC_part1`. -/
theorem erratum_thm_WD_ENP1CC_part1_r2 :
    let C_star : Set (Fin 5 → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
    IsENP1CC 2 C_star ∧ IsZeroedCode C_star ∧
      C_star.weightDistribution 4 = 2 ∧ C_star.weightDistribution 4 ≠ 1 :=
  erratum_thm_WD_ENP1CC_part1 (r := 2) (by decide)

private theorem modelZeroedPerfectCode_two_eq :
    modelZeroedPerfectCode 2 = {0, allOnesWord (Fin 3)} := by
  have hsub : ({0, allOnesWord (Fin 3)} : Set (Fin 3 → ZMod 2)) ⊆ modelZeroedPerfectCode 2 := by
    intro x hx
    rcases hx with rfl | rfl
    · exact isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode 2)
    · exact allOnesWord_mem_modelZeroedPerfectCode (by decide)
  have hne : (0 : Fin 3 → ZMod 2) ≠ allOnesWord (Fin 3) := by
    intro h; have hv := congrFun h 0; simp [allOnesWord_apply] at hv
  have hcard : Nat.card (modelZeroedPerfectCode 2) = 2 := by
    have hc := natCard_eq_of_isPerfectCode_one (r := 2) (by decide)
      (isPerfectCode_modelZeroedPerfectCode 2)
    rw [show 2 ^ (2 ^ 2 - 2 - 1) = 2 by decide] at hc; exact hc
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [← Nat.card_coe_set_eq, hcard, Set.ncard_pair hne]

private theorem modelZeroedPerfectCode_two_wd :
    (modelZeroedPerfectCode 2).weightDistribution 0 = 1 ∧
      (modelZeroedPerfectCode 2).weightDistribution 1 = 0 ∧
      (modelZeroedPerfectCode 2).weightDistribution 2 = 0 ∧
      (modelZeroedPerfectCode 2).weightDistribution 3 = 1 ∧
      (modelZeroedPerfectCode 2).weightDistribution 4 = 0 ∧
      (modelZeroedPerfectCode 2).weightDistribution 5 = 0 := by
  obtain ⟨h4, h3, h2⟩ := weightDistribution_perfect_top (r := 2) (by decide)
    (isPerfectCode_modelZeroedPerfectCode 2) (allOnesWord_mem_modelZeroedPerfectCode (by decide))
  have h5 : (modelZeroedPerfectCode 2).weightDistribution 5 = 0 := by
    refine Set.weightDistribution_eq_zero_of_card_lt ?_
    rw [Fintype.card_fin]; decide
  have h0 : (modelZeroedPerfectCode 2).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero (isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode 2))
  have h1 : (modelZeroedPerfectCode 2).weightDistribution 1 = 0 := by
    by_contra hne
    obtain ⟨y, hy, hwy⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    rw [modelZeroedPerfectCode_two_eq] at hy
    rcases hy with rfl | rfl
    · simp at hwy
    · simp [hammingNorm_allOnesWord] at hwy
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem modelTypeAZeroed_two_wd :
    (modelTypeAZeroed 2).weightDistribution 0 = 1 ∧
      (modelTypeAZeroed 2).weightDistribution 1 = 1 ∧
      (modelTypeAZeroed 2).weightDistribution 2 = 0 ∧
      (modelTypeAZeroed 2).weightDistribution 3 = 1 ∧
      (modelTypeAZeroed 2).weightDistribution 4 = 1 ∧
      (modelTypeAZeroed 2).weightDistribution 5 = 0 := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := modelZeroedPerfectCode_two_wd
  refine ⟨weightDistribution_modelTypeAZeroed_zero 2,
    weightDistribution_modelTypeAZeroed_one 2,
    weightDistribution_modelTypeAZeroed_two 2, ?_, ?_, ?_⟩ <;>
    rw [modelTypeAZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide)]
  · rw [p3, p2]
  · rw [p4, p3]
  · rw [p5, p4]

/-- Counterexample at `r = 2` (`n = 4`) to the literal odd-index formula in
Theorem 8 part 3 (`WD_PC_AR.tex:747`), where `A_i(C*) = 1` at `i = 3, 5` while
the literal formula gives `4` and `-1 / 2`. -/
theorem erratum_thm_WD_ENP1CC_part3_r2 :
    let C_star : Set (Fin 5 → ZMod 2) := oddExtendCode (modelTypeAZeroed 2)
    IsENP1CC 2 C_star ∧ ¬IsZeroedCode C_star ∧ C_star.weightDistribution 1 = 2 ∧
      ((C_star.weightDistribution 3 : ℚ) = 1 ∧
        (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
          ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4 = 4 ∧
        (C_star.weightDistribution 3 : ℚ) ≠
          (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
            ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4) ∧
      ((C_star.weightDistribution 5 : ℚ) = 1 ∧
        (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
          ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4 =
          -(1 / 2) ∧
        (C_star.weightDistribution 5 : ℚ) ≠
          (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
            ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4) := by
  intro C_star
  obtain ⟨w0, w1, w2, w3, w4, _⟩ := modelTypeAZeroed_two_wd
  have h1 : C_star.weightDistribution 1 = 2 := by
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide : Odd 1), w0, w1]
  have h3 : C_star.weightDistribution 3 = 1 := by
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide : Odd 3), w2, w3]
  have h5 : C_star.weightDistribution 5 = 1 := by
    rw [weightDistribution_oddExtendCode_of_odd _ (by decide : Odd 5), w4,
      Set.weightDistribution_eq_zero_of_card_lt (by rw [Fintype.card_fin]; decide)]
  have hch3 : (5 : ℕ).choose 3 = 10 := by decide
  have hch5 : (5 : ℕ).choose 5 = 1 := by decide
  have hf3 : (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
      ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4 = 4 := by
    rw [show 4 + 1 = 5 from rfl, hch3]; simp only [deltaVal_def]; norm_num
  have hf5 : (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
      ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4 =
      -(1 / 2) := by
    rw [show 4 + 1 = 5 from rfl, hch5]; simp only [deltaVal_def]; norm_num
  refine ⟨?_, not_isZeroedCode_oddExtendCode _, h1,
    ⟨by exact_mod_cast h3, hf3, ?_⟩, ⟨by exact_mod_cast h5, hf5, ?_⟩⟩
  · rw [isENP1CC_def]
    exact ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide), Or.inr rfl⟩
  · rw [h3, hf3]; norm_num
  · rw [h5, hf5]; norm_num

private theorem modelTypeAZeroed_two_eq_const_on_erase :
    let k₀ : Fin 4 := finPredSuccEquiv 2 (Fin.last 3)
    modelTypeAZeroed 2 = {x : Fin 4 → ZMod 2 | ∀ i j : Fin 4, i ≠ k₀ → j ≠ k₀ → x i = x j} := by
  intro k₀
  have hk0_symm : (finPredSuccEquiv 2).symm k₀ = Fin.last 3 :=
    (finPredSuccEquiv 2).symm_apply_apply _
  have hother : ∀ i : Fin 4, i ≠ k₀ → ∃ l : Fin 3, (finPredSuccEquiv 2).symm i = l.castSucc := by
    intro i hi
    have hne : (finPredSuccEquiv 2).symm i ≠ Fin.last 3 := fun h ↦
      hi ((finPredSuccEquiv 2).symm.injective (h.trans hk0_symm.symm))
    obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨l, hl.symm⟩
  have hi0_ex : ∃ i₀ : Fin 4, i₀ ≠ k₀ := by
    by_cases h0 : (0 : Fin 4) = k₀
    · exact ⟨1, fun h1 ↦ by rw [← h0] at h1; exact absurd h1 (by decide)⟩
    · exact ⟨0, h0⟩
  ext x
  change x ∈ modelTypeAZeroed 2 ↔ ∀ i j : Fin 4, i ≠ k₀ → j ≠ k₀ → x i = x j
  rw [modelTypeAZeroed_def, simpConstNP1CC_def, Set.mem_union, Set.mem_image, Set.mem_image,
    modelZeroedPerfectCode_two_eq]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) i j hi hj
    · obtain ⟨li, hli⟩ := hother i hi
      obtain ⟨lj, hlj⟩ := hother j hj
      rw [appendBitPow_def, Function.comp_apply, Function.comp_apply, hli, hlj,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
      rcases hc with rfl | rfl <;> simp [allOnesWord_apply]
    · obtain ⟨li, hli⟩ := hother i hi
      obtain ⟨lj, hlj⟩ := hother j hj
      rw [appendBitPow_def, Function.comp_apply, Function.comp_apply, hli, hlj,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
      rcases hc with rfl | rfl <;> simp [allOnesWord_apply]
  · intro hconst
    obtain ⟨i₀, hi₀⟩ := hi0_ex
    have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz (x i₀) with hv | hv <;> rcases hz (x k₀) with hk | hk
    · refine Or.inl ⟨0, Or.inl rfl, ?_⟩
      ext j; rw [appendBitPow_def, Function.comp_apply]
      by_cases hj : j = k₀
      · subst hj; rw [hk0_symm, hk]; exact Fin.snoc_last _ _
      · obtain ⟨lj, hlj⟩ := hother j hj
        rw [hlj, Fin.snoc_castSucc, Pi.zero_apply, hconst j i₀ hj hi₀, hv]
    · refine Or.inr ⟨0, Or.inl rfl, ?_⟩
      ext j; rw [appendBitPow_def, Function.comp_apply]
      by_cases hj : j = k₀
      · subst hj; rw [hk0_symm, hk]; exact Fin.snoc_last _ _
      · obtain ⟨lj, hlj⟩ := hother j hj
        rw [hlj, Fin.snoc_castSucc, Pi.zero_apply, hconst j i₀ hj hi₀, hv]
    · refine Or.inl ⟨allOnesWord (Fin 3), Or.inr rfl, ?_⟩
      ext j; rw [appendBitPow_def, Function.comp_apply]
      by_cases hj : j = k₀
      · subst hj; rw [hk0_symm, hk]; exact Fin.snoc_last _ _
      · obtain ⟨lj, hlj⟩ := hother j hj
        rw [hlj, Fin.snoc_castSucc, allOnesWord_apply, hconst j i₀ hj hi₀, hv]
    · refine Or.inr ⟨allOnesWord (Fin 3), Or.inr rfl, ?_⟩
      ext j; rw [appendBitPow_def, Function.comp_apply]
      by_cases hj : j = k₀
      · subst hj; rw [hk0_symm, hk]; exact Fin.snoc_last _ _
      · obtain ⟨lj, hlj⟩ := hother j hj
        rw [hlj, Fin.snoc_castSucc, allOnesWord_apply, hconst j i₀ hj hi₀, hv]

private theorem diamond_r2_set_eq :
    let k₀ : Fin 4 := finPredSuccEquiv 2 (Fin.last 3)
    let S : Finset (Fin 5) := (Finset.univ.erase k₀).image Fin.castSucc
    let C_star : Set (Fin 5 → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
    C_star ∪ codeComplement C_star = {y : Fin 5 → ZMod 2 | ∀ a ∈ S, ∀ b ∈ S, y a = y b} := by
  intro k₀ S C_star
  have hm_eq := modelTypeAZeroed_two_eq_const_on_erase
  dsimp only at hm_eq
  ext y
  simp only [Set.mem_union, mem_codeComplement, Set.mem_ofPred_eq, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true, forall_exists_index, and_imp, S]
  constructor
  · rintro (hy | hy) _ i hi rfl _ j hj rfl
    · dsimp only [C_star] at hy
      rw [evenExtendCode_def] at hy
      rcases hy with ⟨c, hc, rfl⟩
      rw [evenExtendWord_def, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hm_eq] at hc
      exact hc i j hi hj
    · dsimp only [C_star] at hy
      rw [evenExtendCode_def] at hy
      rcases hy with ⟨c, hc, hwc⟩
      have heq_coord : ∀ l : Fin 4, 1 + y l.castSucc = c l := fun l ↦ by
        have hv := congrFun hwc l.castSucc
        rw [wordComplement_apply, evenExtendWord_def, Fin.snoc_castSucc] at hv
        exact hv.symm
      rw [hm_eq] at hc
      have h1 : (1 : ZMod 2) + y i.castSucc = 1 + y j.castSucc := by
        rw [heq_coord i, heq_coord j]; exact hc i j hi hj
      exact add_left_cancel h1
  · intro hconst
    have hx_mem : punctureLastWord y ∈ modelTypeAZeroed 2 := by
      rw [hm_eq]; intro i j hi hj
      rw [punctureLastWord_def]
      exact hconst i.castSucc i hi rfl j.castSucc j hj rfl
    rcases Nat.even_or_odd (hammingNorm y) with hev | hodd
    · left
      dsimp only [C_star]
      rw [evenExtendCode_def]
      exact ⟨punctureLastWord y, hx_mem, (mem_even_code_iff_snoc.mp hev).symm⟩
    · right
      have hev_comp : Even (hammingNorm (wordComplement y)) := by
        rw [hammingNorm_wordComplement, Fintype.card_fin]
        rcases hodd with ⟨t, ht⟩
        have hle := hammingNorm_le_card_fintype (x := y)
        rw [Fintype.card_fin] at hle
        exact ⟨2 - t, by omega⟩
      have hcomp_mem : punctureLastWord (wordComplement y) ∈ modelTypeAZeroed 2 := by
        rw [hm_eq]; intro i j hi hj
        rw [punctureLastWord_def]
        change wordComplement y i.castSucc = wordComplement y j.castSucc
        rw [wordComplement_apply, wordComplement_apply,
          hconst i.castSucc i hi rfl j.castSucc j hj rfl]
      dsimp only [C_star]
      rw [evenExtendCode_def]
      exact ⟨punctureLastWord (wordComplement y), hcomp_mem,
        (mem_even_code_iff_snoc.mp hev_comp).symm⟩

private theorem isDiamondCode_const_subset_fin5 (S : Finset (Fin 5)) (hS : S.card = 3) :
    IsDiamondCode {y : Fin 5 → ZMod 2 | ∀ a ∈ S, ∀ b ∈ S, y a = y b} := by
  let P : (Fin 5 → ZMod 2) → Prop := fun y ↦ ∀ a ∈ S, ∀ b ∈ S, y a = y b
  have hS_ge2 : 2 ≤ S.card := by omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne_code : ({y : Fin 5 → ZMod 2 | P y}).Nonempty := ⟨0, fun _ _ _ _ ↦ rfl⟩
  have hne_non : ({y : Fin 5 → ZMod 2 | P y}ᶜ).Nonempty := by
    refine ⟨Pi.single a₀ 1, fun hP ↦ ?_⟩
    have hv := hP a₀ ha₀ b₀ hb₀
    simp [hab₀] at hv
  rw [isDiamondCode_def, hasQuotientMatrix_def]
  refine ⟨hne_code, hne_non, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
  · rw [noncodeNeighborCount_eq_sub_codeNeighborCount, codeNeighborCount_eq_card_filter P c,
      diamondQuotientMatrix_zero_zero, diamondQuotientMatrix_zero_one]
    have hfilt : (Finset.univ.filter fun i : Fin 5 ↦
        P (c + Pi.single (M := fun _ ↦ ZMod 2) i 1)) = Sᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, P]
      constructor
      · intro hi hiS
        obtain ⟨j, hjS, hji⟩ : ∃ j ∈ S, j ≠ i := by
          have : 1 < S.card := by omega
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp this
          by_cases hui : u = i
          · exact ⟨v, hv, fun h ↦ huv (hui.trans h.symm)⟩
          · exact ⟨u, hu, hui⟩
        have heq := hi i hiS j hjS
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji, add_zero] at heq
        rw [hc i hiS j hjS] at heq
        have h10 : (1 : ZMod 2) = 0 := by
          simpa using congrArg (· + c j) heq
        exact absurd h10 (by decide)
      · intro hiS a haS b hbS
        have hai : a ≠ i := fun h ↦ hiS (h ▸ haS)
        have hbi : b ≠ i := fun h ↦ hiS (h ▸ hbS)
        simp [Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hbi, hc a haS b hbS]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, hS]
    decide
  · rw [noncodeNeighborCount_eq_sub_codeNeighborCount, codeNeighborCount_eq_card_filter P x,
      diamondQuotientMatrix_one_zero, diamondQuotientMatrix_one_one]
    let S0 := S.filter fun a ↦ x a = 0
    let S1 := S.filter fun a ↦ x a = 1
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun a _ h0 h1 ↦ by
      rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : S0 ∪ S1 = S := by
      ext a; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ ?_⟩
      have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases hz (x a) with hx0 | hx1
      · exact Or.inl ⟨ha, hx0⟩
      · exact Or.inr ⟨ha, hx1⟩
    have hsum : S0.card + S1.card = 3 := by rw [← Finset.card_union_of_disjoint hdisj, hunion, hS]
    have hS0_pos : 0 < S0.card := by
      by_contra h0
      have hS0e : S0 = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hx; intro a ha b hb
      have ha1 : x a = 1 := by
        by_contra hne; have ha0 : x a = 0 := (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ hne
        exact Finset.notMem_empty a (hS0e ▸ Finset.mem_filter.mpr ⟨ha, ha0⟩)
      have hb1 : x b = 1 := by
        by_contra hne; have hb0 : x b = 0 := (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ hne
        exact Finset.notMem_empty b (hS0e ▸ Finset.mem_filter.mpr ⟨hb, hb0⟩)
      rw [ha1, hb1]
    have hS1_pos : 0 < S1.card := by
      by_contra h0
      have hS1e : S1 = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hx; intro a ha b hb
      have ha0 : x a = 0 := by
        by_contra hne; have ha1 : x a = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hne
        exact Finset.notMem_empty a (hS1e ▸ Finset.mem_filter.mpr ⟨ha, ha1⟩)
      have hb0 : x b = 0 := by
        by_contra hne; have hb1 : x b = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hne
        exact Finset.notMem_empty b (hS1e ▸ Finset.mem_filter.mpr ⟨hb, hb1⟩)
      rw [ha0, hb0]
    have hunique_flip : ∃ i₀ ∈ S,
        (Finset.univ.filter fun i : Fin 5 ↦
          P (x + Pi.single (M := fun _ ↦ ZMod 2) i 1)) = {i₀} := by
      have hcase : (S0.card = 1 ∧ S1.card = 2) ∨ (S1.card = 1 ∧ S0.card = 2) := by omega
      rcases hcase with ⟨hc0, hc1⟩ | ⟨hc1, hc0⟩
      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc0
        have hi₀_mem : i₀ ∈ S0 := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
        have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
        have hxi₀ : x i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
        have hother1 : ∀ a ∈ S, a ≠ i₀ → x a = 1 := by
          intro a ha hne
          by_contra hne1
          have ha0 : x a = 0 := (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ hne1
          have ham : a ∈ S0 := Finset.mem_filter.mpr ⟨ha, ha0⟩
          rw [hi₀_eq, Finset.mem_singleton] at ham
          exact hne ham
        refine ⟨i₀, hi₀S, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun i hi ↦ ?_⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          intro a ha b hb
          by_cases hai : a = i₀ <;> by_cases hbi : b = i₀
          · rw [hai, hbi]
          · simp [hai, hbi, hxi₀, hother1 b hb hbi]
          · simp [hai, hbi, hxi₀, hother1 a ha hai]
          · simp [hai, hbi, hother1 a ha hai, hother1 b hb hbi]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
          by_contra hne
          have hS1_gt : ∃ j ∈ S1, j ≠ i := by
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S1.card)
            by_cases hui : u = i
            · exact ⟨v, hv, fun h ↦ huv (hui.trans h.symm)⟩
            · exact ⟨u, hu, hui⟩
          obtain ⟨j, hjS1, hji⟩ := hS1_gt
          have hjS : j ∈ S := (Finset.mem_filter.mp hjS1).1
          have hxj : x j = 1 := (Finset.mem_filter.mp hjS1).2
          have heq := hi i₀ hi₀S j hjS
          simp [Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_of_ne hji, hxi₀, hxj] at heq
      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hi₀_mem : i₀ ∈ S1 := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
        have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
        have hxi₀ : x i₀ = 1 := (Finset.mem_filter.mp hi₀_mem).2
        have hother0 : ∀ a ∈ S, a ≠ i₀ → x a = 0 := by
          intro a ha hne
          by_contra hne0
          have ha1 : x a = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hne0
          have ham : a ∈ S1 := Finset.mem_filter.mpr ⟨ha, ha1⟩
          rw [hi₀_eq, Finset.mem_singleton] at ham
          exact hne ham
        refine ⟨i₀, hi₀S, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun i hi ↦ ?_⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          intro a ha b hb
          by_cases hai : a = i₀ <;> by_cases hbi : b = i₀
          · rw [hai, hbi]
          · simp [hai, hbi, hxi₀, hother0 b hb hbi, (by decide : (1 : ZMod 2) + 1 = 0)]
          · simp [hai, hbi, hxi₀, hother0 a ha hai, (by decide : (1 : ZMod 2) + 1 = 0)]
          · simp [hai, hbi, hother0 a ha hai, hother0 b hb hbi]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
          by_contra hne
          have hS0_gt : ∃ j ∈ S0, j ≠ i := by
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S0.card)
            by_cases hui : u = i
            · exact ⟨v, hv, fun h ↦ huv (hui.trans h.symm)⟩
            · exact ⟨u, hu, hui⟩
          obtain ⟨j, hjS0, hji⟩ := hS0_gt
          have hjS : j ∈ S := (Finset.mem_filter.mp hjS0).1
          have hxj : x j = 0 := (Finset.mem_filter.mp hjS0).2
          have heq := hi i₀ hi₀S j hjS
          simp [Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_of_ne hji, hxi₀, hxj] at heq
    obtain ⟨i₀, _, hi₀_eq⟩ := hunique_flip
    rw [hi₀_eq, Finset.card_singleton]; norm_num

private theorem evenExtend_modelTypeAZeroed_two_wd :
    let C_star : Set (Fin 5 → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
    C_star.weightDistribution 0 = 1 ∧
      C_star.weightDistribution 1 = 0 ∧
      C_star.weightDistribution 2 = 1 ∧
      C_star.weightDistribution 3 = 0 ∧
      C_star.weightDistribution 4 = 2 ∧
      C_star.weightDistribution 5 = 0 := by
  intro C_star
  obtain ⟨w0, w1, w2, w3, w4, _⟩ := modelTypeAZeroed_two_wd
  refine ⟨?_, weightDistribution_evenExtendCode_of_odd _ (by decide), ?_,
    weightDistribution_evenExtendCode_of_odd _ (by decide), ?_,
    weightDistribution_evenExtendCode_of_odd _ (by decide)⟩
  · rw [weightDistribution_evenExtendCode_zero, w0]
  · rw [weightDistribution_evenExtendCode_of_even_pos _ (by decide) (by decide), w1, w2]
  · rw [weightDistribution_evenExtendCode_of_even_pos _ (by decide) (by decide), w3, w4]

private theorem diamond_r2_wd :
    let C_hat : Set (Fin 5 → ZMod 2) :=
      evenExtendCode (modelTypeAZeroed 2) ∪ codeComplement (evenExtendCode (modelTypeAZeroed 2))
    C_hat.weightDistribution 0 = 1 ∧
      C_hat.weightDistribution 1 = 2 ∧
      C_hat.weightDistribution 2 = 1 ∧
      C_hat.weightDistribution 3 = 1 ∧
      C_hat.weightDistribution 4 = 2 ∧
      C_hat.weightDistribution 5 = 1 := by
  classical
  intro C_hat
  let C_star : Set (Fin 5 → ZMod 2) := evenExtendCode (modelTypeAZeroed 2)
  have hdisj : Disjoint C_star (codeComplement C_star) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    dsimp only [C_star] at hy1 hy2
    rw [evenExtendCode_def] at hy1
    rcases hy1 with ⟨c₁, -, rfl⟩
    rw [mem_codeComplement, evenExtendCode_def] at hy2
    rcases hy2 with ⟨c₂, -, hwc⟩
    have he1 := even_hammingNorm_evenExtendWord c₁
    have he2 := even_hammingNorm_evenExtendWord c₂
    rw [hwc, hammingNorm_wordComplement, Fintype.card_fin] at he2
    have hle := hammingNorm_le_card_fintype (x := evenExtendWord c₁)
    rw [Fintype.card_fin] at hle
    rcases he1 with ⟨k₁, hk₁⟩; rcases he2 with ⟨k₂, hk₂⟩; omega
  have hwd_union : ∀ w : ℕ, w ≤ 5 →
      C_hat.weightDistribution w =
        C_star.weightDistribution w + C_star.weightDistribution (5 - w) := by
    intro w hw
    have hfin1 : C_star.Finite := Set.toFinite _
    have hfin2 : (codeComplement C_star).Finite := Set.toFinite _
    have hfinU : C_hat.Finite := Set.toFinite _
    have hdisj_fin : Disjoint (hfin1.toFinset.filter fun x ↦ hammingNorm x = w)
        (hfin2.toFinset.filter fun x ↦ hammingNorm x = w) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Set.disjoint_left.mp hdisj
        (hfin1.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
        (hfin2.mem_toFinset.mp (Finset.mem_filter.mp hx2).1)
    rw [Set.weightDistribution_eq_card_filter hfinU,
      show hfinU.toFinset = hfin1.toFinset ∪ hfin2.toFinset by ext x; simp [C_hat, C_star],
      Finset.filter_union, Finset.card_union_of_disjoint hdisj_fin,
      ← Set.weightDistribution_eq_card_filter hfin1,
      ← Set.weightDistribution_eq_card_filter hfin2,
      weightDistribution_codeComplement C_star (by simpa [Fintype.card_fin] using hw),
      Fintype.card_fin]
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := evenExtend_modelTypeAZeroed_two_wd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwd_union 0 (by decide), e0, e5]
  · rw [hwd_union 1 (by decide), e1, e4]
  · rw [hwd_union 2 (by decide), e2, e3]
  · rw [hwd_union 3 (by decide), e3, e2]
  · rw [hwd_union 4 (by decide), e4, e1]
  · rw [hwd_union 5 (by decide), e5, e0]

private theorem isDiamondCode_diamond_r2 :
    IsDiamondCode (evenExtendCode (modelTypeAZeroed 2) ∪
      codeComplement (evenExtendCode (modelTypeAZeroed 2))) := by
  let k₀ : Fin 4 := finPredSuccEquiv 2 (Fin.last 3)
  let S : Finset (Fin 5) := (Finset.univ.erase k₀).image Fin.castSucc
  have hS : S.card = 3 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 4),
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
  have heq := diamond_r2_set_eq
  dsimp only at heq
  rw [heq]
  exact isDiamondCode_const_subset_fin5 S hS

/-- Counterexample at `r = 2` (`n = 4`) to the literal odd-index formula in the diamond code
weight-distribution theorem part 1 (`WD_PC_AR.tex:778`), where `A_i(C_hat) = 1` at `i = 3, 5`
while the literal formula gives `4` and `-1 / 2`. -/
theorem erratum_thm_diamond_part1_r2 :
    let C_hat : Set (Fin 5 → ZMod 2) :=
      evenExtendCode (modelTypeAZeroed 2) ∪ codeComplement (evenExtendCode (modelTypeAZeroed 2))
    IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
      ((C_hat.weightDistribution 3 : ℚ) = 1 ∧
        (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
          ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4 = 4 ∧
        (C_hat.weightDistribution 3 : ℚ) ≠
          (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
            ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4) ∧
      ((C_hat.weightDistribution 5 : ℚ) = 1 ∧
        (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
          ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4 =
          -(1 / 2) ∧
        (C_hat.weightDistribution 5 : ℚ) ≠
          (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
            ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4) := by
  intro C_hat
  obtain ⟨_, _, _, h3, _, h5⟩ := diamond_r2_wd
  have hz : IsZeroedCode C_hat :=
    isZeroedCode_iff.mpr (Or.inl (isZeroedCode_iff.mp
      (isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed 2))))
  have hch3 : (5 : ℕ).choose 3 = 10 := by decide
  have hch5 : (5 : ℕ).choose 5 = 1 := by decide
  have hf3 : (((4 + 1).choose 3 : ℚ) - (4 - 1 : ℚ) *
      ((deltaVal (2 ^ 1 - 1) (3 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (3 - 2) : ℚ))) / 4 = 4 := by
    rw [show 4 + 1 = 5 from rfl, hch3]; simp only [deltaVal_def]; norm_num
  have hf5 : (((4 + 1).choose 5 : ℚ) - (4 - 1 : ℚ) *
      ((deltaVal (2 ^ 1 - 1) (5 - 1) : ℚ) + (deltaVal (2 ^ 1 - 1) (5 - 2) : ℚ))) / 4 =
      -(1 / 2) := by
    rw [show 4 + 1 = 5 from rfl, hch5]; simp only [deltaVal_def]; norm_num
  refine ⟨isDiamondCode_diamond_r2, hz, ⟨by exact_mod_cast h3, hf3, ?_⟩,
    ⟨by exact_mod_cast h5, hf5, ?_⟩⟩
  · rw [h3, hf3]; norm_num
  · rw [h5, hf5]; norm_num

/-! ### 4. Joint Non-Vacuity Witness Across All Code Families -/

/-- Joint non-vacuity theorem witnessing the simultaneous existence of zeroed and non-zeroed
Type A and Type B `NP1CC`s, all four `ENP1CC` weight profiles, and zeroed and non-zeroed diamond
codes at `r = 2`, together with all four Type C `NP1CC` weight profiles (`WD1`–`WD4`) for every
`3 ≤ r`. -/
theorem nonvacuity_r2_models :
    (∃ C : Set (Fin 4 → ZMod 2), IsNP1CC 2 C ∧ IsZeroedCode C ∧ IsTypeANP1CC C ∧
      C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 0) ∧
    (∃ C : Set (Fin 4 → ZMod 2), IsNP1CC 2 C ∧ ¬IsZeroedCode C ∧ IsTypeANP1CC C ∧
      C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 2) ∧
    (∃ C : Set (Fin 4 → ZMod 2), IsNP1CC 2 C ∧ IsZeroedCode C ∧ IsTypeBNP1CC C ∧
      C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 ∧ C.weightDistribution 2 = 1) ∧
    (∃ C : Set (Fin 4 → ZMod 2), IsNP1CC 2 C ∧ ¬IsZeroedCode C ∧ IsTypeBNP1CC C ∧
      C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 2) ∧
    (∃ C : Set (Fin 4 → ZMod 2), IsNP1CC 2 C ∧ ¬IsZeroedCode C ∧ IsTypeBNP1CC C ∧
      C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 2 ∧ C.weightDistribution 2 = 1) ∧
    (∃ C_star : Set (Fin 5 → ZMod 2), IsENP1CC 2 C_star ∧ IsZeroedCode C_star ∧
      C_star.weightDistribution 0 = 1 ∧ C_star.weightDistribution 1 = 0 ∧
      C_star.weightDistribution 2 = 1) ∧
    (∃ C_star : Set (Fin 5 → ZMod 2), IsENP1CC 2 C_star ∧ ¬IsZeroedCode C_star ∧
      C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 1 ∧
      C_star.weightDistribution 2 = 0) ∧
    (∃ C_star : Set (Fin 5 → ZMod 2), IsENP1CC 2 C_star ∧ ¬IsZeroedCode C_star ∧
      C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 2 ∧
      C_star.weightDistribution 2 = 0) ∧
    (∃ C_star : Set (Fin 5 → ZMod 2), IsENP1CC 2 C_star ∧ ¬IsZeroedCode C_star ∧
      C_star.weightDistribution 0 = 0 ∧ C_star.weightDistribution 1 = 0 ∧
      C_star.weightDistribution 2 = 3) ∧
    (∃ C_hat : Set (Fin 5 → ZMod 2), IsDiamondCode C_hat ∧ IsZeroedCode C_hat ∧
      C_hat.weightDistribution 0 = 1 ∧ C_hat.weightDistribution 1 = 2 ∧
      C_hat.weightDistribution 2 = 1) ∧
    (∃ C_hat : Set (Fin 5 → ZMod 2), IsDiamondCode C_hat ∧ ¬IsZeroedCode C_hat ∧
      C_hat.weightDistribution 0 = 0 ∧ C_hat.weightDistribution 1 = 1 ∧
      C_hat.weightDistribution 2 = 3) ∧
    (∀ r : ℕ, 3 ≤ r →
      (∃ C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C ∧ IsZeroedCode C ∧ IsTypeCNP1CC C ∧
        C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 ∧ C.weightDistribution 2 = 0) ∧
      (∃ C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C ∧ IsZeroedCode C ∧ IsTypeCNP1CC C ∧
        C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 ∧ C.weightDistribution 2 = 1) ∧
      (∃ C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C ∧ ¬IsZeroedCode C ∧ IsTypeCNP1CC C ∧
        C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 1 ∧
        C.weightDistribution 2 = 2 ^ (r - 1)) ∧
      (∃ C : Set (Fin (2 ^ r) → ZMod 2), IsNP1CC r C ∧ ¬IsZeroedCode C ∧ IsTypeCNP1CC C ∧
        C.weightDistribution 0 = 0 ∧ C.weightDistribution 1 = 2 ∧
        C.weightDistribution 2 = 2 ^ (r - 1) - 1)) := by
  refine ⟨⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide),
      isZeroedCode_modelTypeAZeroed 2, isTypeANP1CC_modelTypeAZeroed 2,
      weightDistribution_modelTypeAZeroed_zero 2, weightDistribution_modelTypeAZeroed_one 2,
      weightDistribution_modelTypeAZeroed_two 2⟩,
    ⟨modelTypeANonzeroed 2, isNP1CC_modelTypeANonzeroed (by decide),
      not_isZeroedCode_modelTypeANonzeroed 2, isTypeANP1CC_modelTypeANonzeroed (by decide),
      weightDistribution_modelTypeANonzeroed_zero 2,
      weightDistribution_modelTypeANonzeroed_one (by decide),
      weightDistribution_modelTypeANonzeroed_two (by decide)⟩,
    ⟨modelTypeBZeroed 2, isNP1CC_modelTypeBZeroed (by decide),
      isZeroedCode_modelTypeBZeroed 2, isTypeBNP1CC_modelTypeBZeroed (by decide),
      weightDistribution_modelTypeBZeroed_zero 2, weightDistribution_modelTypeBZeroed_one 2,
      weightDistribution_modelTypeBZeroed_two (by decide)⟩,
    ⟨modelTypeBNZ1 2, isNP1CC_modelTypeBNZ1 (by decide),
      not_isZeroedCode_modelTypeBNZ1 2, isTypeBNP1CC_modelTypeBNZ1 (by decide),
      weightDistribution_modelTypeBNZ1_zero 2, weightDistribution_modelTypeBNZ1_one (by decide),
      weightDistribution_modelTypeBNZ1_two (by decide)⟩,
    ⟨modelTypeBNZ2 2, isNP1CC_modelTypeBNZ2 (by decide),
      not_isZeroedCode_modelTypeBNZ2 2, isTypeBNP1CC_modelTypeBNZ2 (by decide),
      weightDistribution_modelTypeBNZ2_zero 2, weightDistribution_modelTypeBNZ2_one (by decide),
      weightDistribution_modelTypeBNZ2_two (by decide)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e0, e1, e2, _⟩ := evenExtend_modelTypeAZeroed_two_wd
    refine ⟨evenExtendCode (modelTypeAZeroed 2), ?_,
      isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed 2), e0, e1, e2⟩
    rw [isENP1CC_def]
    exact ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide), Or.inl rfl⟩
  · refine ⟨oddExtendCode (modelTypeANonzeroed 2), ?_, not_isZeroedCode_oddExtendCode _,
      weightDistribution_oddExtendCode_of_even _ (by decide), ?_,
      weightDistribution_oddExtendCode_of_even _ (by decide)⟩
    · rw [isENP1CC_def]
      exact ⟨modelTypeANonzeroed 2, isNP1CC_modelTypeANonzeroed (by decide), Or.inr rfl⟩
    · rw [weightDistribution_oddExtendCode_of_odd _ (by decide : Odd 1),
        weightDistribution_modelTypeANonzeroed_zero 2,
        weightDistribution_modelTypeANonzeroed_one (by decide)]
  · refine ⟨oddExtendCode (modelTypeAZeroed 2), ?_, not_isZeroedCode_oddExtendCode _,
      weightDistribution_oddExtendCode_of_even _ (by decide), ?_,
      weightDistribution_oddExtendCode_of_even _ (by decide)⟩
    · rw [isENP1CC_def]
      exact ⟨modelTypeAZeroed 2, isNP1CC_modelTypeAZeroed (by decide), Or.inr rfl⟩
    · rw [weightDistribution_oddExtendCode_of_odd _ (by decide : Odd 1),
        weightDistribution_modelTypeAZeroed_zero 2, weightDistribution_modelTypeAZeroed_one 2]
  · refine ⟨evenExtendCode (modelTypeANonzeroed 2), ?_,
      fun h ↦ not_isZeroedCode_modelTypeANonzeroed 2 (isZeroedCode_evenExtendCode.mp h),
      ?_, weightDistribution_evenExtendCode_of_odd _ (by decide), ?_⟩
    · rw [isENP1CC_def]
      exact ⟨modelTypeANonzeroed 2, isNP1CC_modelTypeANonzeroed (by decide), Or.inl rfl⟩
    · rw [weightDistribution_evenExtendCode_zero, weightDistribution_modelTypeANonzeroed_zero 2]
    · rw [weightDistribution_evenExtendCode_of_even_pos _ (by decide) (by decide),
        weightDistribution_modelTypeANonzeroed_one (by decide),
        weightDistribution_modelTypeANonzeroed_two (by decide)]
      norm_num
  · let C_hat := evenExtendCode (modelTypeAZeroed 2) ∪
      codeComplement (evenExtendCode (modelTypeAZeroed 2))
    obtain ⟨d0, d1, d2, _⟩ := diamond_r2_wd
    exact ⟨C_hat, isDiamondCode_diamond_r2,
      isZeroedCode_iff.mpr (Or.inl (isZeroedCode_iff.mp
        (isZeroedCode_evenExtendCode.mpr (isZeroedCode_modelTypeAZeroed 2)))), d0, d1, d2⟩
  · let C_hat := evenExtendCode (modelTypeAZeroed 2) ∪
      codeComplement (evenExtendCode (modelTypeAZeroed 2))
    let k₀ : Fin 4 := finPredSuccEquiv 2 (Fin.last 3)
    let i₀ : Fin 4 := if k₀ = 0 then 1 else 0
    have hi₀ : i₀ ≠ k₀ := by
      dsimp only [i₀]; split_ifs with h
      · intro heq; rw [h] at heq; exact absurd heq (by decide)
      · exact Ne.symm h
    let v : Fin 5 → ZMod 2 := Pi.single i₀.castSucc 1
    let C_nz : Set (Fin 5 → ZMod 2) := codeTranslate v C_hat
    have hv_not : v ∉ C_hat := by
      have heq := diamond_r2_set_eq
      dsimp only at heq
      change v ∉ evenExtendCode (modelTypeAZeroed 2) ∪
        codeComplement (evenExtendCode (modelTypeAZeroed 2))
      rw [heq]
      intro hmem
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 4, j₀ ≠ k₀ ∧ j₀ ≠ i₀ := by
        have hlt : ({k₀, i₀} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          calc ({k₀, i₀} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
            _ < 4 := by decide
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₀
        exact ⟨j₀, hj₀.1, hj₀.2⟩
      have hi_mem : i₀.castSucc ∈ (Finset.univ.erase k₀).image Fin.castSucc :=
        Finset.mem_image.mpr ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ _⟩, rfl⟩
      have hj_mem : j₀.castSucc ∈ (Finset.univ.erase k₀).image Fin.castSucc :=
        Finset.mem_image.mpr ⟨j₀, Finset.mem_erase.mpr ⟨hj₀.1, Finset.mem_univ _⟩, rfl⟩
      have hsame := hmem i₀.castSucc hi_mem j₀.castSucc hj_mem
      have hne : j₀.castSucc ≠ i₀.castSucc := fun h ↦ hj₀.2 (Fin.castSucc_injective _ h)
      simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hsame
    have hD_nz : IsDiamondCode C_nz :=
      (isDiamondCode_codeTranslate v).mpr isDiamondCode_diamond_r2
    have hnz : ¬IsZeroedCode C_nz := by rwa [isZeroedCode_codeTranslate]
    obtain ⟨w0, w1, w2⟩ := weightDistribution_diamond_nonzeroed_low (r := 2) (by decide) hD_nz hnz
    exact ⟨C_nz, hD_nz, hnz, w0, w1, w2⟩
  · intro r hr
    exact ⟨⟨modelTypeCZeroed1 r, isNP1CC_modelTypeCZeroed1 (by omega),
        isZeroedCode_modelTypeCZeroed1 r, isTypeCNP1CC_modelTypeCZeroed1 hr,
        weightDistribution_modelTypeCZeroed1_zero r, weightDistribution_modelTypeCZeroed1_one r,
        weightDistribution_modelTypeCZeroed1_two r⟩,
      ⟨modelTypeCZeroed2 r, isNP1CC_modelTypeCZeroed2 hr,
        isZeroedCode_modelTypeCZeroed2 hr, isTypeCNP1CC_modelTypeCZeroed2 hr,
        weightDistribution_modelTypeCZeroed2_zero hr, weightDistribution_modelTypeCZeroed2_one hr,
        weightDistribution_modelTypeCZeroed2_two hr⟩,
      ⟨modelTypeCNonzeroed1 r, isNP1CC_modelTypeCNonzeroed1 hr,
        not_isZeroedCode_modelTypeCNonzeroed1 r, isTypeCNP1CC_modelTypeCNonzeroed1 hr,
        weightDistribution_modelTypeCNonzeroed1_zero r,
        weightDistribution_modelTypeCNonzeroed1_one hr,
        weightDistribution_modelTypeCNonzeroed1_two hr⟩,
      ⟨modelTypeCNonzeroed2 r, isNP1CC_modelTypeCNonzeroed2 hr,
        not_isZeroedCode_modelTypeCNonzeroed2 r, isTypeCNP1CC_modelTypeCNonzeroed2 hr,
        weightDistribution_modelTypeCNonzeroed2_zero r,
        weightDistribution_modelTypeCNonzeroed2_one hr,
        weightDistribution_modelTypeCNonzeroed2_two hr⟩⟩

end Papers.arxiv_2605_12148
