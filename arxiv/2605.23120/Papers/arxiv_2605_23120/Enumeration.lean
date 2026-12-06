module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2605_23120.Characterization
public import Papers.arxiv_2605_23120.IsotropicHullCount
public import Papers.arxiv_2605_23120.TypeEpsilonMass

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23120.CharTwoMass

/-!
# Enumeration of GI-Reducible Linear Codes

This module formalizes Section 6 (together with the characteristic-`2` companion from Section 4)
of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.giReducibleCount`: number of `k`-dimensional GI-reducible codes in
  `Fin n → F`.
* `Papers.arxiv_2605_23120.giReducibleCount_eq_lcdCount_of_ringChar_eq_two`,
  `Papers.arxiv_2605_23120.giReducibleCount_even_eq`,
  `Papers.arxiv_2605_23120.giReducibleCount_eq_of_card_eq_two_pow`: collapse of
  `giReducibleCount` to `lcdCount` and closed-form characteristic-`2` enumeration.
* `Papers.arxiv_2605_23120.hullLineCodeCount_eq_typeLCDCount`,
  `Papers.arxiv_2605_23120.hullLineCodeCount_eq_typeLCDCount_of_isValidHullLine`: type-`χ(-1)`
  reformulation of hull-line counting.
* `Papers.arxiv_2605_23120.dvd_isotropicNonzeroSumCount`,
  `Papers.arxiv_2605_23120.giReducibleCount_eq`,
  `Papers.arxiv_2605_23120.giReducibleCount_odd_eq`: main odd-characteristic enumeration formula
  and closed-form evaluation.
* `Papers.arxiv_2605_23120.quadraticChar_neg_one_of_card_mod_four_eq_one`,
  `Papers.arxiv_2605_23120.quadraticChar_neg_one_of_card_mod_four_eq_three`,
  `Papers.arxiv_2605_23120.giReducibleCount_eq_of_card_mod_four_eq_one`,
  `Papers.arxiv_2605_23120.typeLCDCount_neg_one_eq_lcdCount_of_not`: congruence-mod-`4`
  specializations (`\label{thm:enumeration_main}`, and
  `\label{thm:Lepsilon}`).
* `Papers.arxiv_2605_23120.giReducibleCount_zmod2_four_two`,
  `Papers.arxiv_2605_23120.giReducibleCount_zmod3_three_one`,
  `Papers.arxiv_2605_23120.giReducibleCount_zmod3_four_two`,
  `Papers.arxiv_2605_23120.giReducibleCount_zmod5_four_two`: concrete benchmark verifications.

## Source correspondence

* Section 4: `giReducibleCount_eq_lcdCount_of_ringChar_eq_two`,
  `giReducibleCount_even_eq`, `giReducibleCount_eq_of_card_eq_two_pow`.
* Section 6: `hullLineCodeCount_eq_typeLCDCount`,
  `hullLineCodeCount_eq_typeLCDCount_of_isValidHullLine`.
* Section 6: `dvd_isotropicNonzeroSumCount`,
  `giReducibleCount_eq`, `giReducibleCount_odd_eq`,
  `quadraticChar_neg_one_of_card_mod_four_eq_one`,
  `quadraticChar_neg_one_of_card_mod_four_eq_three`.
* Section 6 & Appendix B:
  `giReducibleCount_eq_of_card_mod_four_eq_one`, `typeLCDCount_neg_one_eq_lcdCount_of_not`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section Definition

/-- Number of `k`-dimensional GI-reducible linear codes in `Fin n → F`. -/
def giReducibleCount (F : Type*) [Field F] (n k : ℕ) : ℕ :=
  Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsGIReducible C}

/-- Definitional unfolding of `giReducibleCount`. -/
theorem giReducibleCount_def (F : Type*) [Field F] (n k : ℕ) :
    giReducibleCount F n k =
      Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsGIReducible C} := by
  rfl

end Definition

section CharTwoEnumeration

/-- Over any field `F` of characteristic `2`, `giReducibleCount F n k` equals `lcdCount F n k`. -/
theorem giReducibleCount_eq_lcdCount_of_ringChar_eq_two {F : Type*} [Field F]
    (hchar : ringChar F = 2) (n k : ℕ) :
    giReducibleCount F n k = lcdCount F n k := by
  rw [giReducibleCount_def, lcdCount_def]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun C =>
    and_congr_right fun _ => isGIReducible_iff_isLCD_of_ringChar_eq_two hchar C

private theorem ringChar_eq_two_of_card_eq_two_pow {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hq : Fintype.card F = 2 ^ m) : ringChar F = 2 := by
  have hcard0 : (Fintype.card F : F) = 0 := by simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  rw [hq, Nat.cast_pow, Nat.cast_ofNat] at hcard0
  have h2 : (2 : F) = 0 := (pow_eq_zero_iff hm0).mp hcard0
  have hdiv : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
  obtain ⟨p, _⟩ := CharP.exists F
  have hrc : ringChar F = p := ringChar.eq F p
  rw [hrc] at hdiv ⊢
  rcases CharP.char_is_prime_or_zero F p with hpr | rfl
  · exact (Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hpr.ne_one
  · exact absurd (CharP.cast_eq_zero_iff F 0 2 |>.mp (by simpa using h2)) (by decide)

/-- Closed-form enumeration of GI-reducible `[n, k]_q` codes (`1 ≤ k ≤ n`) over a finite field of
characteristic `2` (`\label{cor:char2}` together with Appendix A.3). -/
theorem giReducibleCount_even_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    giReducibleCount F n k =
      if Odd k then
        if Even n then
          Fintype.card F ^ ((n * k - k ^ 2 + n - 1) / 2) *
            qBinom (Fintype.card F ^ 2) (n / 2 - 1) ((k - 1) / 2)
        else
          Fintype.card F ^ (((n - k) * (k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else
        if Even n then
          Fintype.card F ^ ((k * (n - k)) / 2) *
            (Fintype.card F ^ (n - k) *
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2 - 1) +
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2))
        else
          Fintype.card F ^ ((k * (n - k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) (k / 2) := by
  rw [giReducibleCount_eq_lcdCount_of_ringChar_eq_two hchar n k]
  exact lcdCount_even_eq hchar hk1 hkn

/-- Closed-form enumeration of GI-reducible `[n, k]_q` codes (`1 ≤ k ≤ n`) over any finite field
of cardinality `q = 2 ^ m`. -/
theorem giReducibleCount_eq_of_card_eq_two_pow {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hq : Fintype.card F = 2 ^ m) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    giReducibleCount F n k =
      if Odd k then
        if Even n then
          Fintype.card F ^ ((n * k - k ^ 2 + n - 1) / 2) *
            qBinom (Fintype.card F ^ 2) (n / 2 - 1) ((k - 1) / 2)
        else
          Fintype.card F ^ (((n - k) * (k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else
        if Even n then
          Fintype.card F ^ ((k * (n - k)) / 2) *
            (Fintype.card F ^ (n - k) *
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2 - 1) +
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2))
        else
          Fintype.card F ^ ((k * (n - k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) (k / 2) :=
  giReducibleCount_even_eq (ringChar_eq_two_of_card_eq_two_pow hq) hk1 hkn

end CharTwoEnumeration

section HullLineTypeEpsilon

/-- Type-`χ(-1)` hull-line counting lemma: over a finite field of
odd characteristic, for any nonzero self-orthogonal vector `x ∈ Fin n → F`, any non-square `γ : F`,
and any `1 ≤ k`, the number of `k`-dimensional codes `C` with `C ⊓ C.euclideanDual = F ∙ x` equals
`typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F))`. -/
theorem hullLineCodeCount_eq_typeLCDCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) {x : Fin n → F} (hx0 : x ≠ 0)
    (hxx : x ⬝ᵥ x = 0) {γ : F} (hγ : ¬ IsSquare γ) :
    hullLineCodeCount (F ∙ x) k =
      typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) := by
  rw [hullLineCodeCount_eq_mLCDCount hF hk1 hx0 hxx]
  rcases le_or_gt n 2 with hn2 | hn3
  · have hn0 : n - 2 = 0 := by omega
    rw [hn0]
    rcases eq_or_ne (k - 1) 0 with hk0 | hkpos
    · rw [hk0, typeLCDCount_zero, mLCDCount_def]
      have hMLCD_bot : IsMLCD (typeDiagMatrix 0 (-1 : F)) (⊥ : LinearCode F (Fin 0)) := by
        rw [isMLCD_def]
        exact disjoint_bot_left
      have _ : Unique {C : LinearCode F (Fin 0) //
          Module.finrank F C = 0 ∧ IsMLCD (typeDiagMatrix 0 (-1 : F)) C} :=
        { default := ⟨⊥, finrank_bot F (Fin 0 → F), hMLCD_bot⟩
          uniq := fun ⟨C, hdim, _⟩ => Subtype.ext (Submodule.finrank_eq_zero.mp hdim) }
      exact Nat.card_unique
    · have hempty1 : IsEmpty {C : LinearCode F (Fin 0) //
          Module.finrank F C = k - 1 ∧ IsMLCD (typeDiagMatrix 0 (-1 : F)) C} :=
        ⟨fun ⟨C, hdim, _⟩ => by
          have hle : Module.finrank F C ≤ 0 := by simpa using Submodule.finrank_le C
          omega⟩
      have hempty2 : IsEmpty {C : LinearCode F (Fin 0) //
          Module.finrank F C = k - 1 ∧ IsMLCD (typeMatrix 0 γ (quadraticChar F (-1 : F))) C} :=
        ⟨fun ⟨C, hdim, _⟩ => by
          have hle : Module.finrank F C ≤ 0 := by simpa using Submodule.finrank_le C
          omega⟩
      rw [mLCDCount_def, typeLCDCount_def, mLCDCount_def, @Nat.card_of_isEmpty _ hempty1,
        @Nat.card_of_isEmpty _ hempty2]
  · have hm : n - 2 ≠ 0 := by omega
    have hunit : IsUnit (typeDiagMatrix (n - 2) (-1 : F)) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_typeDiagMatrix, ite_eq_right hm]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
    rw [mLCDCount_eq_typeLCDCount hF (k - 1) (transpose_typeDiagMatrix (n - 2) (-1)) hunit hγ,
      det_typeDiagMatrix, ite_eq_right hm]

/-- Basis-free form of `hullLineCodeCount_eq_typeLCDCount` for any valid hull line `L`. -/
theorem hullLineCodeCount_eq_typeLCDCount_of_isValidHullLine {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k)
    {L : LinearCode F (Fin n)} (hL : IsValidHullLine L) {γ : F} (hγ : ¬ IsSquare γ) :
    hullLineCodeCount L k =
      typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) := by
  rw [isValidHullLine_def] at hL
  obtain ⟨hLdim, x, hxL, hxx, hx1⟩ := hL
  have hx0 : x ≠ 0 := fun h => hx1 (by simp [h])
  have hLeq : F ∙ x = L :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
      ((finrank_span_singleton hx0).trans hLdim.symm)
  rw [← hLeq]
  exact hullLineCodeCount_eq_typeLCDCount hF hk1 hx0 hxx hγ

end HullLineTypeEpsilon

section OddEnumeration

/-- Divisibility of `isotropicNonzeroSumCount F n` by `Fintype.card F - 1`. -/
theorem dvd_isotropicNonzeroSumCount (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card F - 1 ∣ isotropicNonzeroSumCount F n :=
  ⟨validHullLineCount F n, (validHullLineCount_mul_sub_one_eq n).symm.trans (mul_comm _ _)⟩

/-- Complete enumeration of GI-reducible `[n, k]_q` codes (`1 ≤ k`) over a finite field of odd
characteristic:
`giReducibleCount F n k = lcdCount F n k + (K(n, q) / (q - 1)) * L^{χ(-1)}(n - 2, k - 1, q)`.
Note that `arXiv:2605.23120v2` states the theorem for `n ≥ 3`,
`1 ≤ k < n` (strictly implied by this statement for all `n` and `1 ≤ k`), and the boundary cases
`typeLCDCount_zero`, `typeLCDCount_self` handle `k ∈ {1, n - 1}` (`m = n - 2 ≥ 1`). -/
theorem giReducibleCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k)
    {γ : F} (hγ : ¬ IsSquare γ) :
    giReducibleCount F n k =
      lcdCount F n k +
        (isotropicNonzeroSumCount F n / (Fintype.card F - 1)) *
          typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F)) := by
  classical
  let HullOne := {C : LinearCode F (Fin n) //
    Module.finrank F C = k ∧
      Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 ∧
      ∃ x ∈ C ⊓ C.euclideanDual, x ⬝ᵥ (1 : Fin n → F) ≠ 0}
  have hpart : {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsGIReducible C} ≃
      {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD} ⊕ HullOne :=
    { toFun := fun ⟨C, hdim, hGI⟩ =>
        if hLCD : C.IsLCD then Sum.inl ⟨C, hdim, hLCD⟩
        else Sum.inr ⟨C, hdim, ((isGIReducible_iff C).mp hGI).resolve_left hLCD⟩
      invFun := fun s => match s with
        | Sum.inl ⟨C, hdim, hLCD⟩ => ⟨C, hdim, (isGIReducible_iff C).mpr (Or.inl hLCD)⟩
        | Sum.inr ⟨C, hdim, hh1, h⟩ => ⟨C, hdim, (isGIReducible_iff C).mpr (Or.inr ⟨hh1, h⟩)⟩
      left_inv := fun ⟨C, hdim, _⟩ => by
        by_cases hLCD : C.IsLCD
        · simp [hLCD]
        · simp [hLCD]
      right_inv := fun s => by
        rcases s with ⟨C, _, hLCD⟩ | ⟨C, _, hh1, hx⟩ <;> dsimp only
        · rw [dite_eq_left hLCD]
        · have hnot : ¬ C.IsLCD := fun hLCD => by
            rw [Submodule.isLCD_iff_inf_eq_bot.mp hLCD, finrank_bot] at hh1
            exact zero_ne_one hh1
          rw [dite_eq_right hnot] }
  have hsplit : giReducibleCount F n k = lcdCount F n k + Nat.card HullOne := by
    rw [giReducibleCount_def, lcdCount_def, ← Nat.card_sum]
    exact Nat.card_congr hpart
  let Lines := {L : LinearCode F (Fin n) // IsValidHullLine L}
  let hullLine : HullOne → Lines := fun ⟨C, _, hh1, hex⟩ =>
    ⟨C ⊓ C.euclideanDual, (isValidHullLine_def _).mpr
      ⟨hh1, let ⟨x, hxH, hx1⟩ := hex
        ⟨x, hxH, Submodule.mem_euclideanDual.mp hxH.2 x hxH.1, hx1⟩⟩⟩
  let c : ℕ := typeLCDCount F (n - 2) (k - 1) γ (quadraticChar F (-1 : F))
  have hfib : ∀ L : Lines, Nat.card {C : HullOne // hullLine C = L} = c := fun L => by
    have hLvalid := L.2
    have hLdata := (isValidHullLine_def L.1).mp hLvalid
    have heq : {C : HullOne // hullLine C = L} ≃
        {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C ⊓ C.euclideanDual = L.1} :=
      { toFun := fun ⟨⟨C, hdim, _, _⟩, hline⟩ => ⟨C, hdim, congrArg Subtype.val hline⟩
        invFun := fun ⟨C, hdim, hhull⟩ =>
          have hhh1 : Module.finrank F ↥(C ⊓ C.euclideanDual) = 1 := hhull ▸ hLdata.1
          have hex : ∃ x ∈ C ⊓ C.euclideanDual, x ⬝ᵥ (1 : Fin n → F) ≠ 0 := by
            obtain ⟨x, hxL, _, hx1⟩ := hLdata.2
            exact ⟨x, hhull ▸ hxL, hx1⟩
          ⟨⟨C, hdim, hhh1, hex⟩, Subtype.ext hhull⟩
        left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_congr heq, ← hullLineCodeCount_def]
    exact hullLineCodeCount_eq_typeLCDCount_of_isValidHullLine hF hk1 hLvalid hγ
  have hfiber_prod : Nat.card HullOne = validHullLineCount F n * c := by
    rw [validHullLineCount_def]
    exact natCard_eq_mul_of_fiber_const hullLine c hfib
  rw [hsplit, hfiber_prod, isotropicNonzeroSumCount_div_sub_one_eq]

/-- Closed-form evaluation of `giReducibleCount F n k` (`1 ≤ k < n`) over a finite field of odd
characteristic, expanding `L^{χ(-1)}(n - 2, k - 1, q)` via `typeLCDCount_eq_of_le`. -/
theorem giReducibleCount_odd_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (giReducibleCount F n k : ℤ) =
      (lcdCount F n k : ℤ) +
        ((isotropicNonzeroSumCount F n / (Fintype.card F - 1) : ℕ) : ℤ) *
          if Odd (k - 1) ∧ Even (n - 2) then
            (Fintype.card F : ℤ) ^ (((k - 1) * (n - 1 - k) - 1) / 2) *
              ((Fintype.card F : ℤ) ^ ((n - 2) / 2) -
                quadraticChar F (-1 : F) * quadraticChar F ((-1) ^ ((n - 2) / 2))) *
              qBinom ((Fintype.card F : ℤ) ^ 2) ((n - 2) / 2 - 1) ((k - 2) / 2)
          else
            (lcdCount F (n - 2) (k - 1) : ℤ) := by
  obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
  have hmain := giReducibleCount_eq (n := n) hF hk1 hγ
  have htype := typeLCDCount_eq_of_le hF (by omega : k - 1 ≤ n - 2) hγ
    (quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
  have hsub : n - 2 - (k - 1) = n - 1 - k := by omega
  have hsub2 : k - 1 - 1 = k - 2 := by omega
  rw [hsub, hsub2] at htype
  zify
  rw [hmain]
  push_cast
  rw [htype]

/-- When `|F| ≡ 1 (mod 4)`, `-1` is a square in `F`, so `quadraticChar F (-1) = 1`. -/
theorem quadraticChar_neg_one_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 1) :
    quadraticChar F (-1 : F) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

/-- When `|F| ≡ 3 (mod 4)`, `-1` is a non-square in `F`, so `quadraticChar F (-1) = -1`. -/
theorem quadraticChar_neg_one_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hmod : Fintype.card F % 4 = 3) :
    quadraticChar F (-1 : F) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr fun hsq =>
    (FiniteField.isSquare_neg_one_iff.mp hsq) hmod

/-- Mod-`4` specialization (`q ≡ 1 (mod 4)`, `\label{app:type_epsilon}` and
`\label{thm:enumeration_main}`): when `Fintype.card F % 4 = 1`, `χ(-1) = 1` and
`L^{χ(-1)}(n - 2, k - 1, q)` equals Carlet's standard LCD count `lcdCount F (n - 2) (k - 1)`. -/
theorem giReducibleCount_eq_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hmod : Fintype.card F % 4 = 1) {n k : ℕ} (hk1 : 1 ≤ k) :
    giReducibleCount F n k =
      lcdCount F n k +
        (isotropicNonzeroSumCount F n / (Fintype.card F - 1)) * lcdCount F (n - 2) (k - 1) := by
  let := Classical.decEq F
  obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
  have hmain := giReducibleCount_eq (n := n) hF hk1 hγ
  rwa [quadraticChar_neg_one_of_card_mod_four_eq_one hmod, typeLCDCount_pos_one] at hmain

/-- Mod-`4` specialization (`q ≡ 3 (mod 4)`): outside the
`(Odd k, Even n)` case, `L^{-1}(n, k, q)` coincides with the standard Euclidean LCD count
`lcdCount F n k`. -/
theorem typeLCDCount_neg_one_eq_lcdCount_of_not {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hkn : k ≤ n) (hnot : ¬ (Odd k ∧ Even n))
    {γ : F} (hγ : ¬ IsSquare γ) :
    typeLCDCount F n k γ (-1) = lcdCount F n k := by
  let := Classical.decEq F; cases nonempty_fintype F
  have h := typeLCDCount_eq_of_le hF hkn hγ (Or.inr rfl)
  rw [ite_eq_right hnot] at h
  exact Int.ofNat.inj h

end OddEnumeration

section Benchmarks

local instance instFactPrimeTwoEnum : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeEnum : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeFiveEnum : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete benchmark check over `𝔽₂`: `giReducibleCount (ZMod 2) 4 2 = 20`. -/
theorem giReducibleCount_zmod2_four_two : giReducibleCount (ZMod 2) 4 2 = 20 := by
  rw [giReducibleCount_eq_lcdCount_of_ringChar_eq_two (ZMod.ringChar_zmod_n 2),
    lcdCount_zmod2_four_two]

/-- Concrete benchmark check over `𝔽₃`: `giReducibleCount (ZMod 3) 3 1 = 12` (`9` LCD lines plus
`3` valid hull lines, leaving only `⟨(1, 1, 1)⟩` non-GI-reducible). -/
theorem giReducibleCount_zmod3_three_one : giReducibleCount (ZMod 3) 3 1 = 12 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hodd := giReducibleCount_odd_eq hchar (by decide : 1 ≤ 1) (by decide : 1 < 3)
  have hnot : ¬ (Odd 0 ∧ Even 1) := by decide
  rw [ite_eq_right hnot] at hodd
  have hlcd1 : (lcdCount (ZMod 3) 3 1 : ℤ) = 9 := by
    rw [lcdCount_odd_eq hchar (by decide)]
    have ho : Odd 1 := by decide
    have hn : ¬ Even 3 := by decide
    simp [ho, hn, ZMod.card]
  have hlcd0 : (lcdCount (ZMod 3) 1 0 : ℤ) = 1 := by rw [lcdCount_zero]; decide
  have hkdiv : ((isotropicNonzeroSumCount (ZMod 3) 3 / (Fintype.card (ZMod 3) - 1) : ℕ) : ℤ) =
      3 := by
    rw [isotropicNonzeroSumCount_zmod3_three, ZMod.card]
    decide
  rw [hlcd1, hkdiv, show 3 - 2 = 1 by decide, show 1 - 1 = 0 by decide, hlcd0] at hodd
  omega

/-- Concrete benchmark check over `𝔽₃` (`3 ≡ 3 mod 4`) in the nontrivial
`Odd (k - 1) ∧ Even (n - 2)` regime where `L^{-1}(2, 1, 3) = 2 ≠ 4 = L(2, 1, 3)`:
`giReducibleCount (ZMod 3) 4 2 = 114`. -/
theorem giReducibleCount_zmod3_four_two : giReducibleCount (ZMod 3) 4 2 = 114 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hodd := giReducibleCount_odd_eq hchar (by decide : 1 ≤ 2) (by decide : 2 < 4)
  have hcond : Odd (2 - 1) ∧ Even (4 - 2) := by decide
  have hchi : quadraticChar (ZMod 3) (-1 : ZMod 3) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three (by rw [ZMod.card])
  have hchi_pow : quadraticChar (ZMod 3) ((-1 : ZMod 3) ^ ((4 - 2) / 2)) = -1 := by
    rw [show (4 - 2) / 2 = 1 by decide, pow_one, hchi]
  have hlcd : (lcdCount (ZMod 3) 4 2 : ℤ) = 90 := by
    rw [lcdCount_odd_eq hchar (by decide)]
    have hno : ¬ Odd 2 := by decide
    have he : Even 4 := by decide
    simp [hno, he, ZMod.card, qBinom_one_right, Finset.sum_range_succ]
  have hK : (isotropicNonzeroSumCount (ZMod 3) 4 : ℤ) = 24 := by
    rw [isotropicNonzeroSumCount_eq hchar (by decide)]
    have hndvd : ¬ ringChar (ZMod 3) ∣ 4 := by rw [ZMod.ringChar_zmod_n]; decide
    have he : Even 4 := by decide
    simp [hndvd, he, ZMod.card]
  have hkdiv : ((isotropicNonzeroSumCount (ZMod 3) 4 / (Fintype.card (ZMod 3) - 1) : ℕ) : ℤ) =
      12 := by
    have hk_nat : isotropicNonzeroSumCount (ZMod 3) 4 = 24 := Int.ofNat.inj hK
    rw [hk_nat, ZMod.card]
    decide
  rw [ite_eq_left hcond, hlcd, hkdiv, hchi, hchi_pow] at hodd
  simp [ZMod.card] at hodd
  omega

/-- Concrete benchmark check over `𝔽₅` (`5 ≡ 1 mod 4`): `giReducibleCount (ZMod 5) 4 2 = 770`. -/
theorem giReducibleCount_zmod5_four_two : giReducibleCount (ZMod 5) 4 2 = 770 := by
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card]
  have heq := giReducibleCount_eq_of_card_mod_four_eq_one (n := 4) hchar hmod (by decide : 1 ≤ 2)
  have hchi5 : quadraticChar (ZMod 5) (-1 : ZMod 5) = 1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_one hmod
  have hlcd42 : (lcdCount (ZMod 5) 4 2 : ℤ) = 650 := by
    rw [lcdCount_odd_eq hchar (by decide)]
    have hno : ¬ Odd 2 := by decide
    have he : Even 4 := by decide
    simp [hno, he, ZMod.card, qBinom_one_right, Finset.sum_range_succ]
  have hlcd21 : (lcdCount (ZMod 5) 2 1 : ℤ) = 4 := by
    rw [lcdCount_odd_eq hchar (by decide)]
    have ho : Odd 1 := by decide
    have he : Even 2 := by decide
    simp [ho, he, ZMod.card, hchi5]
  have hK : (isotropicNonzeroSumCount (ZMod 5) 4 : ℤ) = 120 := by
    rw [isotropicNonzeroSumCount_eq hchar (by decide)]
    have hndvd : ¬ ringChar (ZMod 5) ∣ 4 := by rw [ZMod.ringChar_zmod_n]; decide
    have he : Even 4 := by decide
    simp [hndvd, he, ZMod.card]
  have hlcd42_nat : lcdCount (ZMod 5) 4 2 = 650 := Int.ofNat.inj hlcd42
  have hlcd21_nat : lcdCount (ZMod 5) 2 1 = 4 := Int.ofNat.inj hlcd21
  have hK_nat : isotropicNonzeroSumCount (ZMod 5) 4 = 120 := Int.ofNat.inj hK
  rw [heq, hlcd42_nat, hK_nat, hlcd21_nat, ZMod.card]

end Benchmarks

end Papers.arxiv_2605_23120
