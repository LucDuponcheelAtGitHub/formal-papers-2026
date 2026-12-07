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

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# Definitions and Closed-Form Sequences for Codes Associated with Perfect Codes

This module defines the five families of binary codes studied in `arXiv:2605.12148v1` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Set (Fin m → ZMod 2)`, `hammingDist`,
`hammingNorm`, `Set.hammingMinDist`, `Set.weightDistribution`, `TauCeti.coveringRadius`,
`TauCeti.IsPerfectCode`, `PaperLib.InformationTheory.Coding.IsCompletelyRegularCode`, and
`PaperLib.InformationTheory.Coding.IsAntipodalCode`) under standard Lean axioms:

1. **Translates, complements, zeroed codes, and parity extensions**: `IsZeroedCode`,
   `codeTranslate`, `allOnesWord`, `wordComplement`, `codeComplement`, `wordParity`,
   `evenExtendWord`, `oddExtendWord`, `evenExtendCode`, `oddExtendCode`, and `punctureLast`.
2. **Extended perfect codes, NP1CCs, partners, midwords, Types A/B/C, and ENP1CCs**:
   `finPredSuccEquiv`, `appendBitPow`, `IsExtendedPerfectCode`,
   `IsEvenTranslateExtendedPerfectCode`, `IsOddTranslateExtendedPerfectCode`, `IsNP1CC`,
   `AreNP1CCPartners`, `IsTypeIPair`, `IsTypeIIPair`, `IsMidwordOfPair`, `midwordSet`,
   `IsTypeANP1CC`, `IsTypeBNP1CC`, `IsTypeCNP1CC`, `IsENP1CC`, and `simpConstNP1CC`.
3. **Quotient matrices, diamond codes, and 4-cycles**: `codeNeighborCount`,
   `noncodeNeighborCount`, `HasQuotientMatrix`, `diamondQuotientMatrix`, `IsDiamondCode`, and
   `IsHypercubeFourCycle`.
4. **Closed-form sequences**: `deltaVal`, `alphaVal`, `betaVal`, and the consecutive-sum
   identities for `deltaVal` at odd and even indices.

## Main declarations

* `Papers.arxiv_2605_12148.IsZeroedCode`, `Papers.arxiv_2605_12148.codeTranslate`,
  `Papers.arxiv_2605_12148.codeComplement`, `Papers.arxiv_2605_12148.evenExtendCode`,
  `Papers.arxiv_2605_12148.oddExtendCode`, `Papers.arxiv_2605_12148.punctureLast`.
* `Papers.arxiv_2605_12148.IsExtendedPerfectCode`,
  `Papers.arxiv_2605_12148.IsEvenTranslateExtendedPerfectCode`,
  `Papers.arxiv_2605_12148.IsOddTranslateExtendedPerfectCode`,
  `Papers.arxiv_2605_12148.IsNP1CC`, `Papers.arxiv_2605_12148.AreNP1CCPartners`,
  `Papers.arxiv_2605_12148.midwordSet`, `Papers.arxiv_2605_12148.IsTypeANP1CC`,
  `Papers.arxiv_2605_12148.IsTypeBNP1CC`, `Papers.arxiv_2605_12148.IsTypeCNP1CC`,
  `Papers.arxiv_2605_12148.IsENP1CC`, `Papers.arxiv_2605_12148.simpConstNP1CC`.
* `Papers.arxiv_2605_12148.HasQuotientMatrix`,
  `Papers.arxiv_2605_12148.diamondQuotientMatrix`,
  `Papers.arxiv_2605_12148.IsDiamondCode`, `Papers.arxiv_2605_12148.IsHypercubeFourCycle`.
* `Papers.arxiv_2605_12148.deltaVal`, `Papers.arxiv_2605_12148.alphaVal`,
  `Papers.arxiv_2605_12148.betaVal`,
  `Papers.arxiv_2605_12148.deltaVal_add_pred_of_odd`,
  `Papers.arxiv_2605_12148.deltaVal_add_pred_of_even`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Section 1 (`WD_PC_AR.tex:145–272`): code definitions, translates, extended codes, NP1CCs,
    Types A/B/C, ENP1CCs, Theorem 1 (`WD_PC_AR.tex:257–265`, `simpConstNP1CC`), zeroed codes.
  * Section 2 (`WD_PC_AR.tex:290–385`): `HasQuotientMatrix`, `diamondQuotientMatrix`,
    `IsDiamondCode`, `midwordSet`, `IsHypercubeFourCycle`.
  * Section 3 (`WD_PC_AR.tex:583–618`): Eqs. (6)–(10).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream theorem repairs).
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Translates, Complements, Zeroed Codes, and Parity Extensions -/

/-- A binary code `C` is *zeroed* if it contains the all-zero word `0`. -/
def IsZeroedCode {ι : Type*} (C : Set (ι → ZMod 2)) : Prop :=
  (0 : ι → ZMod 2) ∈ C

theorem isZeroedCode_def {ι : Type*} (C : Set (ι → ZMod 2)) :
    IsZeroedCode C = ((0 : ι → ZMod 2) ∈ C) := by rfl

@[simp]
theorem isZeroedCode_iff {ι : Type*} {C : Set (ι → ZMod 2)} :
    IsZeroedCode C ↔ (0 : ι → ZMod 2) ∈ C := by rfl

/-- Translate `x + C = {x + c | c ∈ C}` of a binary code `C` by a word `x`. -/
def codeTranslate {ι : Type*} (x : ι → ZMod 2) (C : Set (ι → ZMod 2)) : Set (ι → ZMod 2) :=
  (x + ·) '' C

theorem codeTranslate_def {ι : Type*} (x : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    codeTranslate x C = (x + ·) '' C := by rfl

private theorem zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem zmod2_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self, zero_add]

/-- Over `ZMod 2`, `x + ·` is a self-inverse equivalence on `ι → ZMod 2`. -/
def translateEquiv {ι : Type*} (x : ι → ZMod 2) : (ι → ZMod 2) ≃ (ι → ZMod 2) where
  toFun y := x + y
  invFun y := x + y
  left_inv y := zmod2_add_cancel_left x y
  right_inv y := zmod2_add_cancel_left x y

@[simp]
theorem translateEquiv_apply {ι : Type*} (x y : ι → ZMod 2) :
    translateEquiv x y = x + y := by rfl

@[simp]
theorem translateEquiv_symm {ι : Type*} (x : ι → ZMod 2) :
    (translateEquiv x).symm = translateEquiv x := by rfl

@[simp]
theorem mem_codeTranslate {ι : Type*} {x y : ι → ZMod 2} {C : Set (ι → ZMod 2)} :
    y ∈ codeTranslate x C ↔ x + y ∈ C := by
  rw [codeTranslate_def]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [zmod2_add_cancel_left]
  · intro h
    exact ⟨x + y, h, zmod2_add_cancel_left x y⟩

@[simp]
theorem codeTranslate_zero {ι : Type*} (C : Set (ι → ZMod 2)) :
    codeTranslate 0 C = C := by
  ext y
  simp [mem_codeTranslate]

@[simp]
theorem codeTranslate_codeTranslate {ι : Type*} (x y : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    codeTranslate x (codeTranslate y C) = codeTranslate (x + y) C := by
  ext z
  simp [mem_codeTranslate, add_assoc, add_left_comm y x z]

theorem natCard_codeTranslate {ι : Type*} (x : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    Nat.card (codeTranslate x C) = Nat.card C := by
  rw [codeTranslate_def]
  exact Nat.card_image_of_injective (translateEquiv x).injective C

@[simp]
theorem ncard_codeTranslate {ι : Type*} (x : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (codeTranslate x C).ncard = C.ncard := by
  simpa [Nat.card_coe_set_eq] using natCard_codeTranslate x C

theorem isZeroedCode_codeTranslate {ι : Type*} {x : ι → ZMod 2} {C : Set (ι → ZMod 2)} :
    IsZeroedCode (codeTranslate x C) ↔ x ∈ C := by
  simp [isZeroedCode_iff, mem_codeTranslate]

@[simp]
theorem hammingDist_add_left_zmod2 {ι : Type*} [Fintype ι] (x y z : ι → ZMod 2) :
    hammingDist (x + y) (x + z) = hammingDist y z := by
  simp [hammingDist]

/-- The all-ones word `(1, 1, …, 1)` in `ι → ZMod 2`. -/
def allOnesWord (ι : Type*) : ι → ZMod 2 :=
  Function.const ι 1

theorem allOnesWord_def (ι : Type*) : allOnesWord ι = Function.const ι 1 := by rfl

@[simp]
theorem allOnesWord_apply {ι : Type*} (i : ι) : allOnesWord ι i = 1 := by rfl

@[simp]
theorem hammingNorm_allOnesWord (ι : Type*) [Fintype ι] :
    hammingNorm (allOnesWord ι) = Fintype.card ι := by
  simp [hammingNorm, allOnesWord]

/-- Bitwise complement `1 + x` of a binary word `x`. -/
def wordComplement {ι : Type*} (x : ι → ZMod 2) : ι → ZMod 2 :=
  allOnesWord ι + x

theorem wordComplement_def {ι : Type*} (x : ι → ZMod 2) :
    wordComplement x = allOnesWord ι + x := by rfl

@[simp]
theorem wordComplement_apply {ι : Type*} (x : ι → ZMod 2) (i : ι) :
    wordComplement x i = 1 + x i := by rfl

@[simp]
theorem wordComplement_wordComplement {ι : Type*} (x : ι → ZMod 2) :
    wordComplement (wordComplement x) = x :=
  zmod2_add_cancel_left (allOnesWord ι) x

/-- Elementwise bitwise complement `1 + C = {1 + c | c ∈ C}` of a binary code `C`. -/
def codeComplement {ι : Type*} (C : Set (ι → ZMod 2)) : Set (ι → ZMod 2) :=
  codeTranslate (allOnesWord ι) C

theorem codeComplement_def {ι : Type*} (C : Set (ι → ZMod 2)) :
    codeComplement C = codeTranslate (allOnesWord ι) C := by rfl

@[simp]
theorem mem_codeComplement {ι : Type*} {x : ι → ZMod 2} {C : Set (ι → ZMod 2)} :
    x ∈ codeComplement C ↔ wordComplement x ∈ C := by
  rw [codeComplement_def, mem_codeTranslate, wordComplement_def]

/-- Even parity bit `p(x) = ∑ i, x i` of a binary word `x`. -/
def wordParity {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ZMod 2 :=
  ∑ i, x i

theorem wordParity_def {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    wordParity x = ∑ i, x i := by rfl

@[simp]
theorem wordParity_zero {ι : Type*} [Fintype ι] : wordParity (0 : ι → ZMod 2) = 0 := by
  simp [wordParity]

@[simp]
theorem wordParity_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    wordParity (x + y) = wordParity x + wordParity y := by
  simp [wordParity, Finset.sum_add_distrib]

theorem wordParity_eq_cast_hammingNorm {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    wordParity x = (hammingNorm x : ZMod 2) :=
  TauCeti.sum_eq_cast_hammingNorm x

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem wordParity_eq_zero_iff_even {ι : Type*} [Fintype ι] {x : ι → ZMod 2} :
    wordParity x = 0 ↔ Even (hammingNorm x) := by
  rw [wordParity_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]

theorem wordParity_eq_one_iff_odd {ι : Type*} [Fintype ι] {x : ι → ZMod 2} :
    wordParity x = 1 ↔ Odd (hammingNorm x) := by
  rw [← Nat.not_even_iff_odd, ← wordParity_eq_zero_iff_even]
  rcases zmod2_eq_zero_or_one (wordParity x) with h | h <;> simp [h]

/-- Append the even parity bit `p(c)` as the `(m + 1)`-st coordinate of `c : Fin m → ZMod 2`. -/
def evenExtendWord {m : ℕ} (c : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  Fin.snoc (α := fun _ ↦ ZMod 2) c (wordParity c)

theorem evenExtendWord_def {m : ℕ} (c : Fin m → ZMod 2) :
    evenExtendWord c = Fin.snoc (α := fun _ ↦ ZMod 2) c (wordParity c) := by rfl

/-- Append the odd parity bit `p(c) + 1` as the `(m + 1)`-st coordinate of `c : Fin m → ZMod 2`. -/
def oddExtendWord {m : ℕ} (c : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  Fin.snoc (α := fun _ ↦ ZMod 2) c (wordParity c + 1)

theorem oddExtendWord_def {m : ℕ} (c : Fin m → ZMod 2) :
    oddExtendWord c = Fin.snoc (α := fun _ ↦ ZMod 2) c (wordParity c + 1) := by rfl

/-- Drop the last coordinate of a word in `Fin (m + 1) → ZMod 2`. -/
def punctureLastWord {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  Fin.init x

theorem punctureLastWord_def {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    punctureLastWord x = Fin.init x := by rfl

@[simp]
theorem punctureLastWord_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    punctureLastWord (Fin.snoc (α := fun _ ↦ ZMod 2) c b) = c := by
  rw [punctureLastWord_def, Fin.init_snoc]

@[simp]
theorem punctureLastWord_evenExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    punctureLastWord (evenExtendWord c) = c := by
  rw [evenExtendWord_def, punctureLastWord_snoc]

@[simp]
theorem punctureLastWord_oddExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    punctureLastWord (oddExtendWord c) = c := by
  rw [oddExtendWord_def, punctureLastWord_snoc]

theorem evenExtendWord_injective {m : ℕ} :
    Function.Injective (evenExtendWord : (Fin m → ZMod 2) → Fin (m + 1) → ZMod 2) :=
  Function.LeftInverse.injective punctureLastWord_evenExtendWord

theorem oddExtendWord_injective {m : ℕ} :
    Function.Injective (oddExtendWord : (Fin m → ZMod 2) → Fin (m + 1) → ZMod 2) :=
  Function.LeftInverse.injective punctureLastWord_oddExtendWord

/-- Even-weight parity extension `C^* = {(c, p(c)) | c ∈ C}` of a binary code `C`. -/
def evenExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) : Set (Fin (m + 1) → ZMod 2) :=
  evenExtendWord '' C

theorem evenExtendCode_def {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    evenExtendCode C = evenExtendWord '' C := by rfl

/-- Odd-weight parity extension `{(c, p(c) + 1) | c ∈ C}` of a binary code `C`. -/
def oddExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) : Set (Fin (m + 1) → ZMod 2) :=
  oddExtendWord '' C

theorem oddExtendCode_def {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    oddExtendCode C = oddExtendWord '' C := by rfl

/-- Puncture a code in `Fin (m + 1) → ZMod 2` at its last coordinate. -/
def punctureLast {m : ℕ} (C : Set (Fin (m + 1) → ZMod 2)) : Set (Fin m → ZMod 2) :=
  punctureLastWord '' C

theorem punctureLast_def {m : ℕ} (C : Set (Fin (m + 1) → ZMod 2)) :
    punctureLast C = punctureLastWord '' C := by rfl

theorem natCard_evenExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    Nat.card (evenExtendCode C) = Nat.card C := by
  rw [evenExtendCode_def]
  exact Nat.card_image_of_injective evenExtendWord_injective C

@[simp]
theorem ncard_evenExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    (evenExtendCode C).ncard = C.ncard := by
  simpa [Nat.card_coe_set_eq] using natCard_evenExtendCode C

theorem natCard_oddExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    Nat.card (oddExtendCode C) = Nat.card C := by
  rw [oddExtendCode_def]
  exact Nat.card_image_of_injective oddExtendWord_injective C

@[simp]
theorem ncard_oddExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    (oddExtendCode C).ncard = C.ncard := by
  simpa [Nat.card_coe_set_eq] using natCard_oddExtendCode C

@[simp]
theorem punctureLast_evenExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    punctureLast (evenExtendCode C) = C := by
  ext c
  simp [punctureLast_def, evenExtendCode_def]

@[simp]
theorem punctureLast_oddExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    punctureLast (oddExtendCode C) = C := by
  ext c
  simp [punctureLast_def, oddExtendCode_def]

/-! ### 2. Extended Perfect Codes, NP1CCs, Partners, Midwords, Types A/B/C, and ENP1CCs -/

/-- Canonical index equivalence `Fin ((2 ^ r - 1) + 1) ≃ Fin (2 ^ r)` (valid for every `r : ℕ`). -/
def finPredSuccEquiv (r : ℕ) : Fin ((2 ^ r - 1) + 1) ≃ Fin (2 ^ r) :=
  finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)

/-- Append a bit `b : ZMod 2` to `c : Fin (2 ^ r - 1) → ZMod 2` to obtain a word in
`Fin (2 ^ r) → ZMod 2`. -/
def appendBitPow (r : ℕ) (c : Fin (2 ^ r - 1) → ZMod 2) (b : ZMod 2) : Fin (2 ^ r) → ZMod 2 :=
  Fin.snoc (α := fun _ ↦ ZMod 2) c b ∘ (finPredSuccEquiv r).symm

theorem appendBitPow_def (r : ℕ) (c : Fin (2 ^ r - 1) → ZMod 2) (b : ZMod 2) :
    appendBitPow r c b =
      Fin.snoc (α := fun _ ↦ ZMod 2) c b ∘ (finPredSuccEquiv r).symm := by rfl

/-- An `(n, M / 2)` *extended perfect code* (`n = 2 ^ r`) is the even-parity extension of a
`1`-perfect code of length `2 ^ r - 1`. -/
def IsExtendedPerfectCode (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) : Prop :=
  ∃ P : Set (Fin (2 ^ r - 1) → ZMod 2),
    TauCeti.IsPerfectCode P 1 ∧
      C = (fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P

theorem isExtendedPerfectCode_def (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) :
    IsExtendedPerfectCode r C =
      (∃ P : Set (Fin (2 ^ r - 1) → ZMod 2),
        TauCeti.IsPerfectCode P 1 ∧
          C = (fun x ↦ x ∘ (finPredSuccEquiv r).symm) '' evenExtendCode P) := by rfl

/-- An *even translate of an extended perfect code* of length `2 ^ r`. -/
def IsEvenTranslateExtendedPerfectCode (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) : Prop :=
  ∃ (x : Fin (2 ^ r) → ZMod 2) (E : Set (Fin (2 ^ r) → ZMod 2)),
    Even (hammingNorm x) ∧ IsExtendedPerfectCode r E ∧ C = codeTranslate x E

theorem isEvenTranslateExtendedPerfectCode_def (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) :
    IsEvenTranslateExtendedPerfectCode r C =
      (∃ (x : Fin (2 ^ r) → ZMod 2) (E : Set (Fin (2 ^ r) → ZMod 2)),
        Even (hammingNorm x) ∧ IsExtendedPerfectCode r E ∧ C = codeTranslate x E) := by rfl

/-- An *odd translate of an extended perfect code* of length `2 ^ r`. -/
def IsOddTranslateExtendedPerfectCode (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) : Prop :=
  ∃ (x : Fin (2 ^ r) → ZMod 2) (E : Set (Fin (2 ^ r) → ZMod 2)),
    Odd (hammingNorm x) ∧ IsExtendedPerfectCode r E ∧ C = codeTranslate x E

theorem isOddTranslateExtendedPerfectCode_def (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) :
    IsOddTranslateExtendedPerfectCode r C =
      (∃ (x : Fin (2 ^ r) → ZMod 2) (E : Set (Fin (2 ^ r) → ZMod 2)),
        Odd (hammingNorm x) ∧ IsExtendedPerfectCode r E ∧ C = codeTranslate x E) := by rfl

/-- An `(n, M)` *nearly perfect `1`-covering code* (`NP1CC`) has `r ≥ 2`, length `n = 2 ^ r`,
covering radius `1`, and cardinality `M = 2 ^ (2 ^ r - r)`. -/
def IsNP1CC (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) : Prop :=
  2 ≤ r ∧ TauCeti.coveringRadius C = 1 ∧ Nat.card C = 2 ^ (2 ^ r - r)

theorem isNP1CC_def (r : ℕ) (C : Set (Fin (2 ^ r) → ZMod 2)) :
    IsNP1CC r C = (2 ≤ r ∧ TauCeti.coveringRadius C = 1 ∧ Nat.card C = 2 ^ (2 ^ r - r)) := by
  rfl

/-- Two codewords `c, c'` of `C` form a *pair of partners* in an NP1CC if `d(c, c') ∈ {1, 2}`. -/
def AreNP1CCPartners {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (c c' : ι → ZMod 2) : Prop :=
  c ∈ C ∧ c' ∈ C ∧ (hammingDist c c' = 1 ∨ hammingDist c c' = 2)

theorem areNP1CCPartners_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (c c' : ι → ZMod 2) :
    AreNP1CCPartners C c c' =
      (c ∈ C ∧ c' ∈ C ∧ (hammingDist c c' = 1 ∨ hammingDist c c' = 2)) := by rfl

/-- A *Type I pair* in `C` is a pair of codewords at Hamming distance `1`. -/
def IsTypeIPair {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  c ∈ C ∧ c' ∈ C ∧ hammingDist c c' = 1

theorem isTypeIPair_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsTypeIPair C c c' = (c ∈ C ∧ c' ∈ C ∧ hammingDist c c' = 1) := by rfl

/-- A *Type II pair* in `C` is a pair of codewords at Hamming distance `2`. -/
def IsTypeIIPair {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  c ∈ C ∧ c' ∈ C ∧ hammingDist c c' = 2

theorem isTypeIIPair_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsTypeIIPair C c c' = (c ∈ C ∧ c' ∈ C ∧ hammingDist c c' = 2) := by rfl

/-- A word `x` is a *midword* of `c` and `c'` if `d(c, c') = 2` and `d(c, x) = d(c', x) = 1`. -/
def IsMidwordOfPair {ι : Type*} [Fintype ι] (c c' x : ι → ZMod 2) : Prop :=
  hammingDist c c' = 2 ∧ hammingDist c x = 1 ∧ hammingDist c' x = 1

theorem isMidwordOfPair_def {ι : Type*} [Fintype ι] (c c' x : ι → ZMod 2) :
    IsMidwordOfPair c c' x =
      (hammingDist c c' = 2 ∧ hammingDist c x = 1 ∧ hammingDist c' x = 1) := by rfl

/-- The set `M(C)` of midwords of all distance-`2` codeword pairs in `C`. -/
def midwordSet {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) : Set (ι → ZMod 2) :=
  {x | ∃ c ∈ C, ∃ c' ∈ C, IsMidwordOfPair c c' x}

theorem midwordSet_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    midwordSet C = {x | ∃ c ∈ C, ∃ c' ∈ C, IsMidwordOfPair c c' x} := by rfl

@[simp]
theorem mem_midwordSet {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ midwordSet C ↔ ∃ c ∈ C, ∃ c' ∈ C, IsMidwordOfPair c c' x := by rfl

/-- An NP1CC is of *Type A* if every pair of partners is a Type I pair (`d(c, c') = 1`). -/
def IsTypeANP1CC {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) : Prop :=
  ∀ ⦃c c' : ι → ZMod 2⦄, AreNP1CCPartners C c c' → hammingDist c c' = 1

theorem isTypeANP1CC_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    IsTypeANP1CC C =
      (∀ ⦃c c' : ι → ZMod 2⦄, AreNP1CCPartners C c c' → hammingDist c c' = 1) := by rfl

/-- An NP1CC is of *Type B* if every pair of partners is a Type II pair (`d(c, c') = 2`). -/
def IsTypeBNP1CC {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) : Prop :=
  ∀ ⦃c c' : ι → ZMod 2⦄, AreNP1CCPartners C c c' → hammingDist c c' = 2

theorem isTypeBNP1CC_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    IsTypeBNP1CC C =
      (∀ ⦃c c' : ι → ZMod 2⦄, AreNP1CCPartners C c c' → hammingDist c c' = 2) := by rfl

/-- An NP1CC is of *Type C* if it is neither of Type A nor of Type B. -/
def IsTypeCNP1CC {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) : Prop :=
  ¬IsTypeANP1CC C ∧ ¬IsTypeBNP1CC C

theorem isTypeCNP1CC_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    IsTypeCNP1CC C = (¬IsTypeANP1CC C ∧ ¬IsTypeBNP1CC C) := by rfl

/-- An `(n + 1, M)` *extended nearly perfect `1`-covering code* (`ENP1CC`) is an even-weight or
odd-weight parity extension of an `(n, M)` NP1CC (`n = 2 ^ r`). -/
def IsENP1CC (r : ℕ) (C_star : Set (Fin (2 ^ r + 1) → ZMod 2)) : Prop :=
  ∃ C : Set (Fin (2 ^ r) → ZMod 2),
    IsNP1CC r C ∧ (C_star = evenExtendCode C ∨ C_star = oddExtendCode C)

theorem isENP1CC_def (r : ℕ) (C_star : Set (Fin (2 ^ r + 1) → ZMod 2)) :
    IsENP1CC r C_star =
      (∃ C : Set (Fin (2 ^ r) → ZMod 2),
        IsNP1CC r C ∧ (C_star = evenExtendCode C ∨ C_star = oddExtendCode C)) := by rfl

/-- Basic NP1CC construction `{(c₁, 0) | c₁ ∈ C₁} ∪ {(c₂, 1) | c₂ ∈ C₂}` from two codes of length
`2 ^ r - 1`. -/
def simpConstNP1CC (r : ℕ) (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    Set (Fin (2 ^ r) → ZMod 2) :=
  (fun c ↦ appendBitPow r c 0) '' C₁ ∪ (fun c ↦ appendBitPow r c 1) '' C₂

theorem simpConstNP1CC_def (r : ℕ) (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    simpConstNP1CC r C₁ C₂ =
      (fun c ↦ appendBitPow r c 0) '' C₁ ∪ (fun c ↦ appendBitPow r c 1) '' C₂ := by rfl

/-! ### 3. Quotient Matrices, Diamond Codes, and Hypercube 4-Cycles -/

/-- Number of codewords in `C` at Hamming distance `1` from `x`. -/
noncomputable def codeNeighborCount {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (x : ι → ZMod 2) : ℕ :=
  ({y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C}).ncard

theorem codeNeighborCount_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (x : ι → ZMod 2) :
    codeNeighborCount C x = ({y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∈ C}).ncard := by rfl

/-- Number of non-codewords outside `C` at Hamming distance `1` from `x`. -/
noncomputable def noncodeNeighborCount {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (x : ι → ZMod 2) : ℕ :=
  ({y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∉ C}).ncard

theorem noncodeNeighborCount_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (x : ι → ZMod 2) :
    noncodeNeighborCount C x = ({y : ι → ZMod 2 | hammingDist x y = 1 ∧ y ∉ C}).ncard := by rfl

/-- A nonempty binary code `C` with nonempty complement has *quotient matrix*
`S = ((s₁₁, s₁₂), (s₂₁, s₂₂))` if every codeword has `s₁₁` codeword neighbors and `s₁₂`
non-codeword neighbors, and every non-codeword has `s₂₁` codeword neighbors and `s₂₂`
non-codeword neighbors. -/
def HasQuotientMatrix {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (S : Matrix (Fin 2) (Fin 2) ℕ) : Prop :=
  C.Nonempty ∧ Cᶜ.Nonempty ∧
    (∀ c ∈ C, codeNeighborCount C c = S 0 0 ∧ noncodeNeighborCount C c = S 0 1) ∧
    (∀ x, x ∉ C → codeNeighborCount C x = S 1 0 ∧ noncodeNeighborCount C x = S 1 1)

theorem hasQuotientMatrix_def {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (S : Matrix (Fin 2) (Fin 2) ℕ) :
    HasQuotientMatrix C S =
      (C.Nonempty ∧ Cᶜ.Nonempty ∧
        (∀ c ∈ C, codeNeighborCount C c = S 0 0 ∧ noncodeNeighborCount C c = S 0 1) ∧
        (∀ x, x ∉ C → codeNeighborCount C x = S 1 0 ∧ noncodeNeighborCount C x = S 1 1)) := by
  rfl

/-- The `2 × 2` diamond quotient matrix `((2, m - 2), (1, m - 1))` for length `m`. -/
def diamondQuotientMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of ![![2, m - 2], ![1, m - 1]]

theorem diamondQuotientMatrix_def (m : ℕ) :
    diamondQuotientMatrix m = Matrix.of ![![2, m - 2], ![1, m - 1]] := by rfl

@[simp]
theorem diamondQuotientMatrix_zero_zero (m : ℕ) : diamondQuotientMatrix m 0 0 = 2 := by rfl

@[simp]
theorem diamondQuotientMatrix_zero_one (m : ℕ) : diamondQuotientMatrix m 0 1 = m - 2 := by rfl

@[simp]
theorem diamondQuotientMatrix_one_zero (m : ℕ) : diamondQuotientMatrix m 1 0 = 1 := by rfl

@[simp]
theorem diamondQuotientMatrix_one_one (m : ℕ) : diamondQuotientMatrix m 1 1 = m - 1 := by rfl

/-- A *diamond code* (`⋄`-CR code) of length `m` is a completely regular code with quotient matrix
`diamondQuotientMatrix m`. -/
def IsDiamondCode {m : ℕ} (C : Set (Fin m → ZMod 2)) : Prop :=
  HasQuotientMatrix C (diamondQuotientMatrix m)

theorem isDiamondCode_def {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    IsDiamondCode C = HasQuotientMatrix C (diamondQuotientMatrix m) := by rfl

/-- A subset `Q` of words forms a *4-cycle* in the binary Hamming cube if `Q = {u₀, u₁, u₂, u₃}`
has consecutive Hamming distances `1` and opposite distances `2`. -/
def IsHypercubeFourCycle {ι : Type*} [Fintype ι] (Q : Set (ι → ZMod 2)) : Prop :=
  ∃ u₀ u₁ u₂ u₃ : ι → ZMod 2,
    Q = {u₀, u₁, u₂, u₃} ∧
      hammingDist u₀ u₁ = 1 ∧ hammingDist u₁ u₂ = 1 ∧
      hammingDist u₂ u₃ = 1 ∧ hammingDist u₃ u₀ = 1 ∧
      hammingDist u₀ u₂ = 2 ∧ hammingDist u₁ u₃ = 2

theorem isHypercubeFourCycle_def {ι : Type*} [Fintype ι] (Q : Set (ι → ZMod 2)) :
    IsHypercubeFourCycle Q =
      (∃ u₀ u₁ u₂ u₃ : ι → ZMod 2,
        Q = {u₀, u₁, u₂, u₃} ∧
          hammingDist u₀ u₁ = 1 ∧ hammingDist u₁ u₂ = 1 ∧
          hammingDist u₂ u₃ = 1 ∧ hammingDist u₃ u₀ = 1 ∧
          hammingDist u₀ u₂ = 2 ∧ hammingDist u₁ u₃ = 2) := by rfl

/-! ### 4. Closed-Form Weight-Distribution Sequences -/

/-- Signed binomial sequence `Δ_i = ± C(ν, ⌊i / 2⌋)` from Eq. (7) (`WD_PC_AR.tex:590–595`),
with `+` when `i ≡ 0, 3 (mod 4)` and `-` when `i ≡ 1, 2 (mod 4)`. -/
def deltaVal (ν i : ℕ) : ℤ :=
  if i % 4 = 0 ∨ i % 4 = 3 then (ν.choose (i / 2) : ℤ) else -(ν.choose (i / 2) : ℤ)

theorem deltaVal_def (ν i : ℕ) :
    deltaVal ν i =
      if i % 4 = 0 ∨ i % 4 = 3 then (ν.choose (i / 2) : ℤ)
      else -(ν.choose (i / 2) : ℤ) := by rfl

@[simp]
theorem deltaVal_zero (ν : ℕ) : deltaVal ν 0 = 1 := by
  simp [deltaVal_def]

@[simp]
theorem deltaVal_one (ν : ℕ) : deltaVal ν 1 = -1 := by
  simp [deltaVal_def]

/-- Eq. (9) (`WD_PC_AR.tex:605–608`): for odd `i`, `Δ_i + Δ_{i - 1} = 0`. -/
theorem deltaVal_add_pred_of_odd (ν : ℕ) {i : ℕ} (hi : Odd i) :
    deltaVal ν i + deltaVal ν (i - 1) = 0 := by
  rcases hi with ⟨k, rfl⟩
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [deltaVal_def, deltaVal_def, hdiv1, hdiv2]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Eq. (10) (`WD_PC_AR.tex:611–618`): for positive even `i`, `Δ_i + Δ_{i - 1}` equals
`+C(ν + 1, i / 2)` when `i ≡ 0 (mod 4)` and `-C(ν + 1, i / 2)` when `i ≡ 2 (mod 4)`. -/
theorem deltaVal_add_pred_of_even (ν : ℕ) {i : ℕ} (hi_even : Even i) (hi_pos : 0 < i) :
    deltaVal ν i + deltaVal ν (i - 1) =
      if i % 4 = 0 then ((ν + 1).choose (i / 2) : ℤ)
      else -((ν + 1).choose (i / 2) : ℤ) := by
  rcases hi_even with ⟨k, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdiv1 : (j + 1 + (j + 1)) / 2 = j + 1 := by omega
  have hdiv2 : (j + 1 + (j + 1) - 1) / 2 = j := by omega
  rw [deltaVal_def, deltaVal_def, hdiv1, hdiv2]
  have hpascal : ((ν + 1).choose (j + 1) : ℤ) = (ν.choose (j + 1) : ℤ) + (ν.choose j : ℤ) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
  rcases Nat.even_or_odd (j + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Closed-form sequence `α_i = (C(n - 1, i) + (n - 1) Δ_i) / n` (`n = 2 ^ r`,
`ν = 2 ^ (r - 1) - 1`) from Eq. (6) (`WD_PC_AR.tex:583–586`). -/
def alphaVal (r i : ℕ) : ℚ :=
  (((2 ^ r - 1).choose i : ℚ) +
    ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ)

theorem alphaVal_def (r i : ℕ) :
    alphaVal r i =
      (((2 ^ r - 1).choose i : ℚ) +
        ((2 ^ r - 1 : ℕ) : ℚ) * (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) := by rfl

/-- Closed-form sequence `β_i = (C(n - 1, i) - Δ_i) / n` (`n = 2 ^ r`, `ν = 2 ^ (r - 1) - 1`)
from Eq. (8) (`WD_PC_AR.tex:598–601`). -/
def betaVal (r i : ℕ) : ℚ :=
  (((2 ^ r - 1).choose i : ℚ) - (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ)

theorem betaVal_def (r i : ℕ) :
    betaVal r i =
      (((2 ^ r - 1).choose i : ℚ) - (deltaVal (2 ^ (r - 1) - 1) i : ℚ)) / (2 ^ r : ℚ) := by rfl

end Papers.arxiv_2605_12148
