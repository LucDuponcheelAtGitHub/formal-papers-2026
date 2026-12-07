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

public import Papers.arxiv_2605_12148.ParityAndBounds
public import Papers.arxiv_2605_12148.PerfectAndExtendedWD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Model Realizations of Types A, B, and C NP1CCs for Weight Profiles WD1–WD4

Canonical non-vacuous model `NP1CC`s of Types A and B (`r ≥ 2`) and Type C (`r ≥ 3`, via
coordinate-swapped binary Hamming codes) realizing weight profiles WD1–WD4 under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_12148.modelTypeAZeroed`, `Papers.arxiv_2605_12148.modelTypeANonzeroed`.
* `Papers.arxiv_2605_12148.modelTypeBZeroed`, `Papers.arxiv_2605_12148.modelTypeBNZ1`,
  `Papers.arxiv_2605_12148.modelTypeBNZ2`.
* `Papers.arxiv_2605_12148.swappedHammingCode`, `Papers.arxiv_2605_12148.modelTypeCZeroed1`,
  `Papers.arxiv_2605_12148.modelTypeCNonzeroed1`, `Papers.arxiv_2605_12148.modelTypeCZeroed2`,
  `Papers.arxiv_2605_12148.modelTypeCNonzeroed2`.
* `Papers.arxiv_2605_12148.allOnesWord_mem_midwordSet_evenExtendCode_modelTypeAZeroed`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Theorem 4 (`WD_PC_AR.tex:506–517`) and Lemma 6 (`WD_PC_AR.tex:414–432`):
    explicit realizations of NP1CCs of Types A, B (`2 ≤ r`), and C (`3 ≤ r`) matching WD1–WD4,
    plus the all-ones midword membership witness used in Lemma 6.

## Formalization Notes

None in this module (Type C NP1CCs exist only for `3 ≤ r`, verified separately).
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. General `1`-Perfect, `simpConstNP1CC`, and Weight-Distribution Helpers -/

private theorem zmod2_vec_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)
private theorem zmod2_vec_add_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]
private theorem zmod2_vec_sub_eq_add {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  ext i; simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, CharTwo.neg_eq]
private theorem hammingNorm_single_one_local {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1) = 1 := by
  rw [hammingNorm, show (Finset.univ.filter fun j : ι ↦
    Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) j ≠ 0) = {i} from by
    ext j; by_cases hj : j = i <;> simp [hj], Finset.card_singleton]
private theorem hammingDist_comp_equiv_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x y : ι → ZMod 2) :
    hammingDist (x ∘ e.symm) (y ∘ e.symm) = hammingDist x y := by
  classical
  simp only [hammingDist]
  exact Finset.card_bij (fun j _ ↦ e.symm j) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun i hi ↦ ⟨e i, by simpa using hi, by simp⟩)
private theorem hammingNorm_comp_equiv_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → ZMod 2) : hammingNorm (x ∘ e.symm) = hammingNorm x := by
  rw [← hammingDist_zero_right, ← hammingDist_zero_right]; exact hammingDist_comp_equiv_local e x 0
private theorem hammingDist_appendBitPow (r : ℕ) (c₁ c₂ : Fin (2 ^ r - 1) → ZMod 2)
    (b₁ b₂ : ZMod 2) : hammingDist (appendBitPow r c₁ b₁) (appendBitPow r c₂ b₂) =
      hammingDist c₁ c₂ + if b₁ = b₂ then 0 else 1 := by
  rw [appendBitPow_def, appendBitPow_def, hammingDist_comp_equiv_local, hammingDist_snoc]
private theorem appendBitPow_add (r : ℕ) (c₁ c₂ : Fin (2 ^ r - 1) → ZMod 2) (b₁ b₂ : ZMod 2) :
    appendBitPow r c₁ b₁ + appendBitPow r c₂ b₂ = appendBitPow r (c₁ + c₂) (b₁ + b₂) := by
  ext j; simp only [Pi.add_apply, appendBitPow_def, Function.comp_apply]
  cases (finPredSuccEquiv r).symm j using Fin.lastCases <;> simp
private theorem appendBitPow_eq_add_iff (r : ℕ) (u c : Fin (2 ^ r - 1) → ZMod 2)
    (b₀ b : ZMod 2) (y : Fin (2 ^ r) → ZMod 2) :
    appendBitPow r c b = appendBitPow r u b₀ + y ↔ appendBitPow r (u + c) (b₀ + b) = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun z ↦ appendBitPow r u b₀ + z) h
    rw [appendBitPow_add] at h'
    simpa [zmod2_vec_add_cancel] using h'
  · rw [← h, appendBitPow_add, zmod2_vec_add_cancel]
    congr 1; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
private theorem isZeroedCode_simpConstNP1CC {r : ℕ} {C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)} :
    IsZeroedCode (simpConstNP1CC r C₁ C₂) ↔ IsZeroedCode C₁ := by
  have hz : appendBitPow r 0 0 = 0 := by
    ext j; simp only [appendBitPow_def, Function.comp_apply, Pi.zero_apply]
    cases (finPredSuccEquiv r).symm j using Fin.lastCases <;> simp
  rw [isZeroedCode_iff, isZeroedCode_iff, simpConstNP1CC_def]
  refine ⟨?_, fun h0 ↦ Or.inl ⟨0, h0, hz⟩⟩
  rintro (⟨c, hc, hce⟩ | ⟨c, _, hce⟩)
  · have h0 : c = 0 := by
      ext i; simpa [appendBitPow_def] using congrFun hce (finPredSuccEquiv r i.castSucc)
    rwa [← h0]
  · have hlast := congrFun hce (finPredSuccEquiv r (Fin.last (2 ^ r - 1)))
    simp [appendBitPow_def] at hlast
private theorem codeTranslate_appendBitPow_zero {r : ℕ} (u : Fin (2 ^ r - 1) → ZMod 2)
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    codeTranslate (appendBitPow r u 0) (simpConstNP1CC r C₁ C₂) =
      simpConstNP1CC r (codeTranslate u C₁) (codeTranslate u C₂) := by
  ext y; simp only [mem_codeTranslate, simpConstNP1CC_def, Set.mem_union, Set.mem_image,
    appendBitPow_eq_add_iff, zero_add]
  refine or_congr ?_ ?_ <;> exact
    ⟨fun ⟨c, hc, h⟩ ↦ ⟨u + c, by rwa [zmod2_vec_add_cancel], h⟩,
     fun ⟨c, hc, h⟩ ↦ ⟨u + c, hc, by rwa [zmod2_vec_add_cancel]⟩⟩
private theorem codeTranslate_appendBitPow_zero_one {r : ℕ}
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    codeTranslate (appendBitPow r 0 1) (simpConstNP1CC r C₁ C₂) = simpConstNP1CC r C₂ C₁ := by
  ext y; simp only [mem_codeTranslate, simpConstNP1CC_def, Set.mem_union, Set.mem_image,
    appendBitPow_eq_add_iff, zero_add, show (1 : ZMod 2) + 0 = 1 by decide,
    show (1 : ZMod 2) + 1 = 0 by decide]; exact or_comm

private theorem three_le_hammingDist_of_isPerfectCode_one {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) {c₁ c₂ : Fin m → ZMod 2}
    (hc₁ : c₁ ∈ P) (hc₂ : c₂ ∈ P) (hne : c₁ ≠ c₂) : 3 ≤ hammingDist c₁ c₂ :=
  ((two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint ⟨c₁, hc₁, c₂, hc₂, hne⟩ 1).mpr
    (isPerfectCode_iff.mp hP).1).trans (Set.hammingMinDist_le hc₁ hc₂ hne)
private theorem not_isZeroedCode_translate_of_perfect_zeroed {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) (h0 : IsZeroedCode P) {u : Fin m → ZMod 2}
    (hu1 : 1 ≤ hammingNorm u) (hu2 : hammingNorm u ≤ 2) : ¬IsZeroedCode (codeTranslate u P) := by
  rw [isZeroedCode_codeTranslate]; intro hu
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, hammingNorm_zero] at hu1; omega
  have h3 := three_le_hammingDist_of_isPerfectCode_one hP (isZeroedCode_iff.mp h0) hu hu0.symm
  rw [hammingDist_zero_left] at h3; omega
private theorem not_isZeroedCode_translate_single {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) (h0 : IsZeroedCode P) {u : Fin m → ZMod 2}
    (hu : hammingNorm u = 1) : ¬IsZeroedCode (codeTranslate u P) :=
  not_isZeroedCode_translate_of_perfect_zeroed hP h0 (by omega) (by omega)

private theorem wd_zeroed_low {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) (h0 : IsZeroedCode P) :
    P.weightDistribution 0 = 1 ∧ P.weightDistribution 1 = 0 ∧ P.weightDistribution 2 = 0 := by
  refine ⟨Set.weightDistribution_zero (isZeroedCode_iff.mp h0), ?_, ?_⟩ <;>
    (by_contra hne
     obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite P)).mp hne
     have h3 := three_le_hammingDist_of_isPerfectCode_one hP (isZeroedCode_iff.mp h0) hc
       fun h ↦ by subst h; simp at hwc
     rw [hammingDist_zero_left] at h3; omega)
private theorem wd_zero_of_not_zeroed {m : ℕ} {P : Set (Fin m → ZMod 2)} (h0 : ¬IsZeroedCode P) :
    P.weightDistribution 0 = 0 := by
  by_contra hne
  obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite P)).mp hne
  exact h0 (isZeroedCode_iff.mpr (hammingNorm_eq_zero.mp hwc ▸ hc))
private theorem wd_one_of_perfect_nonzeroed {m : ℕ} {P : Set (Fin m → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) (h0 : ¬IsZeroedCode P) : P.weightDistribution 1 = 1 := by
  obtain ⟨c, ⟨hc, hdc⟩, huniq⟩ := lem_Pradius_of_isPerfectCode hP 0
  rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
  have hcw : hammingNorm c = 1 := by
    rw [hammingDist_zero_left] at hdc
    have := hammingNorm_pos_iff.mpr (fun h ↦ h0 (isZeroedCode_iff.mpr (h ▸ hc))); omega
  exact ⟨⟨c, hc, hcw⟩,
    fun ⟨y, hy, hwy⟩ ↦ Subtype.ext (huniq y ⟨hy, by rw [hammingDist_zero_left, hwy]⟩)⟩
private theorem wd_two_of_perfect_nonzeroed {r : ℕ} (hr : 2 ≤ r)
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1) (h0 : ¬IsZeroedCode P) :
    P.weightDistribution 2 = 2 ^ (r - 1) - 1 := by
  have hq := weightDistribution_perfectCode_nonzeroed hr hP h0 2
  simp only [betaVal_def, deltaVal_def, show ¬(2 % 4 = 0 ∨ 2 % 4 = 3) by decide,
    ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide, Nat.choose_one_right] at hq
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have hch : (2 ^ r - 1).choose 2 = (2 ^ r - 1) * (2 ^ (r - 1) - 1) := by
    rw [Nat.choose_two_right, show 2 ^ r - 1 - 1 = (2 ^ (r - 1) - 1) * 2 by omega,
      ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  have hid : (2 ^ r - 1).choose 2 + (2 ^ (r - 1) - 1) = 2 ^ r * (2 ^ (r - 1) - 1) := by
    rw [hch]; zify [show 1 ≤ 2 ^ r by omega, hpow1]; ring
  have hid_q : ((2 ^ r - 1).choose 2 : ℚ) + ((2 ^ (r - 1) - 1 : ℕ) : ℚ) =
      (2 ^ r : ℚ) * ((2 ^ (r - 1) - 1 : ℕ) : ℚ) := by exact_mod_cast hid
  push_cast at hq
  have hq2 : (P.weightDistribution 2 : ℚ) = ((2 ^ (r - 1) - 1 : ℕ) : ℚ) := by
    rw [hq, sub_neg_eq_add, hid_q, mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast hq2
private theorem wd_nonzeroed_low {r : ℕ} (hr : 2 ≤ r) {P : Set (Fin (2 ^ r - 1) → ZMod 2)}
    (hP : TauCeti.IsPerfectCode P 1) (h0 : ¬IsZeroedCode P) :
    P.weightDistribution 0 = 0 ∧ P.weightDistribution 1 = 1 ∧
      P.weightDistribution 2 = 2 ^ (r - 1) - 1 :=
  ⟨wd_zero_of_not_zeroed h0, wd_one_of_perfect_nonzeroed hP h0,
    wd_two_of_perfect_nonzeroed hr hP h0⟩

private theorem isTypeANP1CC_simpConst_self {r : ℕ}
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1) :
    IsTypeANP1CC (simpConstNP1CC r P P) := by
  rw [isTypeANP1CC_def, simpConstNP1CC_def]; rintro c c' hpart
  rw [areNP1CCPartners_def] at hpart; rcases hpart with ⟨hc, hc', hd⟩
  rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hc' with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ <;>
    rw [hammingDist_appendBitPow] at hd ⊢ <;> by_cases hpp : p = p'
  · simp [hpp] at hd
  · have := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hpp; omega
  · simp [hpp]
  · have := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hpp
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hd; omega
  · simp [hpp]
  · have := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hpp
    simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at hd; omega
  · simp [hpp] at hd
  · have := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hpp; omega
private theorem isTypeBNP1CC_simpConst_translate_single {r : ℕ}
    {P : Set (Fin (2 ^ r - 1) → ZMod 2)} (hP : TauCeti.IsPerfectCode P 1)
    {u : Fin (2 ^ r - 1) → ZMod 2} (hu : hammingNorm u = 1) :
    IsTypeBNP1CC (simpConstNP1CC r P (codeTranslate u P)) := by
  rw [isTypeBNP1CC_def, simpConstNP1CC_def]
  have hPu : TauCeti.IsPerfectCode (codeTranslate u P) 1 := isPerfectCode_codeTranslate.mpr hP
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, hammingNorm_zero] at hu; omega
  have hdisj : ∀ {p p' : Fin (2 ^ r - 1) → ZMod 2}, p ∈ P → p' ∈ codeTranslate u P → p ≠ p' := by
    intro p p' hp hp' hpp; subst hpp; rw [mem_codeTranslate] at hp'
    have hne : p ≠ u + p := fun h ↦ hu0 (by simpa [zmod2_vec_add_cancel] using congrArg (· + p) h)
    have h3 := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hne
    have hd1 : hammingDist p (u + p) = 1 := by
      simpa [hammingDist_eq_hammingNorm_sub, zmod2_vec_add_cancel] using hu
    omega
  rintro c c' hpart; rw [areNP1CCPartners_def] at hpart; rcases hpart with ⟨hc, hc', hd⟩
  rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rcases hc' with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ <;>
    rw [hammingDist_appendBitPow] at hd ⊢
  · by_cases hpp : p = p'
    · simp [hpp] at hd
    · have := three_le_hammingDist_of_isPerfectCode_one hP hp hp' hpp; omega
  · have := hammingDist_pos.mpr (hdisj hp hp')
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hd ⊢; omega
  · have := hammingDist_pos.mpr (hdisj hp' hp).symm
    simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at hd ⊢; omega
  · by_cases hpp : p = p'
    · simp [hpp] at hd
    · have := three_le_hammingDist_of_isPerfectCode_one hPu hp hp' hpp; omega

/-! ### 2. Model Type A NP1CCs (All `r ≥ 2`) -/

/-- Canonical zeroed Type A NP1CC of length `2 ^ r`. -/
noncomputable def modelTypeAZeroed (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  simpConstNP1CC r (modelZeroedPerfectCode r) (modelZeroedPerfectCode r)
theorem modelTypeAZeroed_def (r : ℕ) :
    modelTypeAZeroed r = simpConstNP1CC r (modelZeroedPerfectCode r) (modelZeroedPerfectCode r) :=
  by rfl
theorem isNP1CC_modelTypeAZeroed {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeAZeroed r) :=
  modelTypeAZeroed_def r ▸ thm_simpConst hr (isPerfectCode_modelZeroedPerfectCode r)
    (isPerfectCode_modelZeroedPerfectCode r)
theorem isZeroedCode_modelTypeAZeroed (r : ℕ) : IsZeroedCode (modelTypeAZeroed r) := by
  rw [modelTypeAZeroed_def, isZeroedCode_simpConstNP1CC]
  exact isZeroedCode_modelZeroedPerfectCode r
theorem isTypeANP1CC_modelTypeAZeroed (r : ℕ) : IsTypeANP1CC (modelTypeAZeroed r) :=
  modelTypeAZeroed_def r ▸ isTypeANP1CC_simpConst_self (isPerfectCode_modelZeroedPerfectCode r)
theorem weightDistribution_modelTypeAZeroed_zero (r : ℕ) :
    (modelTypeAZeroed r).weightDistribution 0 = 1 := by
  rw [modelTypeAZeroed_def, weightDistribution_simpConstNP1CC_zero,
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).1]
theorem weightDistribution_modelTypeAZeroed_one (r : ℕ) :
    (modelTypeAZeroed r).weightDistribution 1 = 1 := by
  have ⟨a0, a1, _⟩ := wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
    (isZeroedCode_modelZeroedPerfectCode r)
  rw [modelTypeAZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide), a0, a1]
theorem weightDistribution_modelTypeAZeroed_two (r : ℕ) :
    (modelTypeAZeroed r).weightDistribution 2 = 0 := by
  have ⟨_, _, a2⟩ := wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
    (isZeroedCode_modelZeroedPerfectCode r)
  have ⟨_, a1, _⟩ := wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
    (isZeroedCode_modelZeroedPerfectCode r)
  rw [modelTypeAZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide), a1, a2]

/-- For `r ≥ 2`, the all-ones word of length `2 ^ r` belongs to `modelTypeAZeroed r`. -/
theorem allOnesWord_mem_modelTypeAZeroed {r : ℕ} (hr : 2 ≤ r) :
    allOnesWord (Fin (2 ^ r)) ∈ modelTypeAZeroed r := by
  rw [modelTypeAZeroed_def, simpConstNP1CC_def]
  refine Or.inr ⟨allOnesWord (Fin (2 ^ r - 1)), allOnesWord_mem_modelZeroedPerfectCode hr, ?_⟩
  ext j; dsimp only; rw [appendBitPow_def, Function.comp_apply, allOnesWord_apply]
  cases (finPredSuccEquiv r).symm j using Fin.lastCases <;> simp [allOnesWord_apply]

/-- For `r ≥ 2`, the all-ones word of length `2 ^ r + 1` is a midword of
`evenExtendCode (modelTypeAZeroed r)`. -/
theorem allOnesWord_mem_midwordSet_evenExtendCode_modelTypeAZeroed {r : ℕ} (hr : 2 ≤ r) :
    allOnesWord (Fin (2 ^ r + 1)) ∈ midwordSet (evenExtendCode (modelTypeAZeroed r)) := by
  let u := allOnesWord (Fin (2 ^ r - 1))
  let c₁ := appendBitPow r u 0; let c₂ := allOnesWord (Fin (2 ^ r))
  have hc₁ : c₁ ∈ modelTypeAZeroed r := modelTypeAZeroed_def r ▸ simpConstNP1CC_def _ _ _ ▸
    Or.inl ⟨u, allOnesWord_mem_modelZeroedPerfectCode hr, rfl⟩
  have hc₂ : c₂ ∈ modelTypeAZeroed r := allOnesWord_mem_modelTypeAZeroed hr
  have hc₂_eq : c₂ = appendBitPow r u 1 := by
    ext j; dsimp only [c₂]
    rw [appendBitPow_def, Function.comp_apply, allOnesWord_apply]
    cases (finPredSuccEquiv r).symm j using Fin.lastCases <;> simp [u, allOnesWord_apply]
  have hd₁₂ : hammingDist c₁ c₂ = 1 := by
    rw [hc₂_eq, hammingDist_appendBitPow, hammingDist_self, zero_add]; decide
  have hev : Even (2 ^ r) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
  have hw₁_odd : Odd (hammingNorm c₁) := by
    have hnorm : hammingNorm c₁ = 2 ^ r - 1 := by
      rw [show c₁ = (Fin.snoc (α := fun _ ↦ ZMod 2) u 0) ∘ (finPredSuccEquiv r).symm from
        appendBitPow_def r u 0, hammingNorm_comp_equiv_local, hammingNorm_snoc]; simp [u]
    rcases hev with ⟨m, hm⟩; have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [hnorm]; exact ⟨m - 1, by omega⟩
  have hw₂_even : Even (hammingNorm c₂) := by rwa [show hammingNorm c₂ = 2 ^ r by simp [c₂]]
  have he₁ : evenExtendWord c₁ = Fin.snoc (α := fun _ ↦ ZMod 2) c₁ 1 := by
    rw [evenExtendWord_def, wordParity_eq_one_iff_odd.mpr hw₁_odd]
  have he₂ : evenExtendWord c₂ = Fin.snoc (α := fun _ ↦ ZMod 2) c₂ 0 := by
    rw [evenExtendWord_def, wordParity_eq_zero_iff_even.mpr hw₂_even]
  have hall : allOnesWord (Fin (2 ^ r + 1)) = Fin.snoc (α := fun _ ↦ ZMod 2) c₂ 1 := by
    ext j; cases j using Fin.lastCases <;> simp [c₂, allOnesWord_apply]
  refine mem_midwordSet.mpr ⟨evenExtendWord c₁, evenExtendCode_def _ ▸ ⟨c₁, hc₁, rfl⟩,
    evenExtendWord c₂, evenExtendCode_def _ ▸ ⟨c₂, hc₂, rfl⟩, ?_⟩
  simp only [isMidwordOfPair_def, he₁, he₂, hall, hammingDist_snoc, hd₁₂, hammingDist_self]
  decide

/-- Canonical non-zeroed Type A NP1CC of length `2 ^ r` (`r ≥ 2`). -/
noncomputable def modelTypeANonzeroed (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  if hr : 1 ≤ r then
    codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
      ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1) 0) (modelTypeAZeroed r)
  else ∅
theorem modelTypeANonzeroed_def (r : ℕ) :
    modelTypeANonzeroed r = if hr : 1 ≤ r then
      codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
        ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1) 0) (modelTypeAZeroed r)
    else ∅ := by rfl
private theorem modelTypeANonzeroed_eq_simpConst {r : ℕ} (hr : 1 ≤ r) :
    modelTypeANonzeroed r =
      simpConstNP1CC r (modelNonzeroedPerfectCode r) (modelNonzeroedPerfectCode r) := by
  rw [modelTypeANonzeroed_def, dite_eq_left_of_eq_true (eq_true hr), modelTypeAZeroed_def,
    codeTranslate_appendBitPow_zero, modelNonzeroedPerfectCode_of_one_le hr]
theorem isNP1CC_modelTypeANonzeroed {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeANonzeroed r) := by
  rw [modelTypeANonzeroed_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ r)),
    isNP1CC_codeTranslate]; exact isNP1CC_modelTypeAZeroed hr
theorem not_isZeroedCode_modelTypeANonzeroed (r : ℕ) : ¬IsZeroedCode (modelTypeANonzeroed r) := by
  by_cases hr : 1 ≤ r
  · rw [modelTypeANonzeroed_eq_simpConst hr, isZeroedCode_simpConstNP1CC]
    exact not_isZeroedCode_modelNonzeroedPerfectCode r
  · simp [modelTypeANonzeroed_def, hr, isZeroedCode_iff]
theorem isTypeANP1CC_modelTypeANonzeroed {r : ℕ} (hr : 2 ≤ r) :
    IsTypeANP1CC (modelTypeANonzeroed r) := by
  rw [modelTypeANonzeroed_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ r)),
    isTypeANP1CC_codeTranslate]; exact isTypeANP1CC_modelTypeAZeroed r
theorem weightDistribution_modelTypeANonzeroed_zero (r : ℕ) :
    (modelTypeANonzeroed r).weightDistribution 0 = 0 :=
  wd_zero_of_not_zeroed (not_isZeroedCode_modelTypeANonzeroed r)
theorem weightDistribution_modelTypeANonzeroed_one {r : ℕ} (hr : 1 ≤ r) :
    (modelTypeANonzeroed r).weightDistribution 1 = 1 := by
  rw [modelTypeANonzeroed_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    wd_one_of_perfect_nonzeroed (isPerfectCode_modelNonzeroedPerfectCode hr)
      (not_isZeroedCode_modelNonzeroedPerfectCode r),
    wd_zero_of_not_zeroed (not_isZeroedCode_modelNonzeroedPerfectCode r)]
theorem weightDistribution_modelTypeANonzeroed_two {r : ℕ} (hr : 2 ≤ r) :
    (modelTypeANonzeroed r).weightDistribution 2 = 2 ^ (r - 1) := by
  have ⟨_, b1, b2⟩ := wd_nonzeroed_low hr (isPerfectCode_modelNonzeroedPerfectCode (by omega))
    (not_isZeroedCode_modelNonzeroedPerfectCode r)
  rw [modelTypeANonzeroed_eq_simpConst (by omega),
    weightDistribution_simpConstNP1CC_pos _ _ (by decide), b1, b2]
  have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow; omega

/-! ### 3. Model Type B NP1CCs (All `r ≥ 2`) -/

/-- Canonical zeroed Type B NP1CC of length `2 ^ r`. -/
noncomputable def modelTypeBZeroed (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  simpConstNP1CC r (modelZeroedPerfectCode r) (modelNonzeroedPerfectCode r)
theorem modelTypeBZeroed_def (r : ℕ) :
    modelTypeBZeroed r =
      simpConstNP1CC r (modelZeroedPerfectCode r) (modelNonzeroedPerfectCode r) := by rfl
theorem isNP1CC_modelTypeBZeroed {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeBZeroed r) :=
  modelTypeBZeroed_def r ▸ thm_simpConst hr (isPerfectCode_modelZeroedPerfectCode r)
    (isPerfectCode_modelNonzeroedPerfectCode (by omega))
theorem isZeroedCode_modelTypeBZeroed (r : ℕ) : IsZeroedCode (modelTypeBZeroed r) := by
  rw [modelTypeBZeroed_def, isZeroedCode_simpConstNP1CC]
  exact isZeroedCode_modelZeroedPerfectCode r
theorem isTypeBNP1CC_modelTypeBZeroed {r : ℕ} (hr : 1 ≤ r) :
    IsTypeBNP1CC (modelTypeBZeroed r) := by
  rw [modelTypeBZeroed_def, modelNonzeroedPerfectCode_of_one_le hr]
  exact isTypeBNP1CC_simpConst_translate_single (isPerfectCode_modelZeroedPerfectCode r)
    (hammingNorm_single_one_local _)
theorem weightDistribution_modelTypeBZeroed_zero (r : ℕ) :
    (modelTypeBZeroed r).weightDistribution 0 = 1 := by
  rw [modelTypeBZeroed_def, weightDistribution_simpConstNP1CC_zero]
  exact Set.weightDistribution_zero (isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode r))
theorem weightDistribution_modelTypeBZeroed_one (r : ℕ) :
    (modelTypeBZeroed r).weightDistribution 1 = 0 := by
  rw [modelTypeBZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).2.1,
    wd_zero_of_not_zeroed (not_isZeroedCode_modelNonzeroedPerfectCode r)]
theorem weightDistribution_modelTypeBZeroed_two {r : ℕ} (hr : 1 ≤ r) :
    (modelTypeBZeroed r).weightDistribution 2 = 1 := by
  rw [modelTypeBZeroed_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).2.2,
    wd_one_of_perfect_nonzeroed (isPerfectCode_modelNonzeroedPerfectCode hr)
      (not_isZeroedCode_modelNonzeroedPerfectCode r)]

/-- Canonical non-zeroed Type B NP1CC of length `2 ^ r` (`r ≥ 2`, WD3 profile). -/
noncomputable def modelTypeBNZ1 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  if hr : 2 ≤ r then
    codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
      ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩ 1) 0)
      (modelTypeBZeroed r)
  else ∅
theorem modelTypeBNZ1_def (r : ℕ) :
    modelTypeBNZ1 r = if hr : 2 ≤ r then
      codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
        ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩ 1) 0)
        (modelTypeBZeroed r)
    else ∅ := by rfl
private theorem modelTypeBNZ1_eq_simpConst {r : ℕ} (hr : 2 ≤ r) :
    let u₁ : Fin (2 ^ r - 1) → ZMod 2 :=
      Pi.single ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩ 1
    modelTypeBNZ1 r = simpConstNP1CC r (codeTranslate u₁ (modelZeroedPerfectCode r))
      (codeTranslate u₁ (modelNonzeroedPerfectCode r)) := by
  intro u₁; rw [modelTypeBNZ1_def, dite_eq_left_of_eq_true (eq_true hr), modelTypeBZeroed_def,
    codeTranslate_appendBitPow_zero]
private theorem not_isZeroedCode_u1_nonzeroed {r : ℕ} (hr : 2 ≤ r) :
    let u₁ : Fin (2 ^ r - 1) → ZMod 2 :=
      Pi.single ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩ 1
    ¬IsZeroedCode (codeTranslate u₁ (modelNonzeroedPerfectCode r)) := by
  intro u₁; have hlt : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  let u₀ : Fin (2 ^ r - 1) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  rw [modelNonzeroedPerfectCode_of_one_le (by omega : 1 ≤ r), codeTranslate_codeTranslate]
  exact not_isZeroedCode_translate_of_perfect_zeroed (isPerfectCode_modelZeroedPerfectCode r)
    (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_pos_iff.mpr fun h ↦ by
      have hv := congrFun h ⟨0, by omega⟩; simp [u₁, Fin.ext_iff] at hv)
    ((hammingNorm_add_le u₁ u₀).trans_eq (by simp [u₁, u₀, hammingNorm_single_one_local]))
theorem isNP1CC_modelTypeBNZ1 {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeBNZ1 r) := by
  rw [modelTypeBNZ1_def, dite_eq_left_of_eq_true (eq_true hr), isNP1CC_codeTranslate]
  exact isNP1CC_modelTypeBZeroed hr
theorem not_isZeroedCode_modelTypeBNZ1 (r : ℕ) : ¬IsZeroedCode (modelTypeBNZ1 r) := by
  by_cases hr : 2 ≤ r
  · rw [modelTypeBNZ1_eq_simpConst hr, isZeroedCode_simpConstNP1CC]
    exact not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local _)
  · simp [modelTypeBNZ1_def, hr, isZeroedCode_iff]
theorem isTypeBNP1CC_modelTypeBNZ1 {r : ℕ} (hr : 2 ≤ r) : IsTypeBNP1CC (modelTypeBNZ1 r) := by
  rw [modelTypeBNZ1_def, dite_eq_left_of_eq_true (eq_true hr), isTypeBNP1CC_codeTranslate]
  exact isTypeBNP1CC_modelTypeBZeroed (by omega)
theorem weightDistribution_modelTypeBNZ1_zero (r : ℕ) :
    (modelTypeBNZ1 r).weightDistribution 0 = 0 :=
  wd_zero_of_not_zeroed (not_isZeroedCode_modelTypeBNZ1 r)
theorem weightDistribution_modelTypeBNZ1_one {r : ℕ} (hr : 2 ≤ r) :
    (modelTypeBNZ1 r).weightDistribution 1 = 1 := by
  let i₁ : Fin (2 ^ r - 1) :=
    ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local i₁))
  rw [modelTypeBNZ1_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h1, wd_zero_of_not_zeroed (not_isZeroedCode_u1_nonzeroed hr)]
theorem weightDistribution_modelTypeBNZ1_two {r : ℕ} (hr : 2 ≤ r) :
    (modelTypeBNZ1 r).weightDistribution 2 = 2 ^ (r - 1) := by
  let i₁ : Fin (2 ^ r - 1) :=
    ⟨1, by have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr; omega⟩
  have h2 := wd_two_of_perfect_nonzeroed hr
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local i₁))
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelNonzeroedPerfectCode (by omega)))
    (not_isZeroedCode_u1_nonzeroed hr)
  rw [modelTypeBNZ1_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide), h2, h1]
  have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow; omega

/-- Canonical non-zeroed Type B NP1CC of length `2 ^ r` (`r ≥ 2`, WD4 profile). -/
noncomputable def modelTypeBNZ2 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  if hr : 1 ≤ r then
    codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
      ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1) 0) (modelTypeBZeroed r)
  else ∅
theorem modelTypeBNZ2_def (r : ℕ) :
    modelTypeBNZ2 r = if hr : 1 ≤ r then
      codeTranslate (appendBitPow r (Pi.single (M := fun _ ↦ ZMod 2)
        ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1) 0) (modelTypeBZeroed r)
    else ∅ := by rfl
private theorem modelTypeBNZ2_eq_simpConst {r : ℕ} (hr : 1 ≤ r) :
    modelTypeBNZ2 r =
      simpConstNP1CC r (modelNonzeroedPerfectCode r) (modelZeroedPerfectCode r) := by
  rw [modelTypeBNZ2_def, dite_eq_left_of_eq_true (eq_true hr), modelTypeBZeroed_def,
    codeTranslate_appendBitPow_zero, modelNonzeroedPerfectCode_of_one_le hr,
    codeTranslate_codeTranslate, zmod2_vec_add_self, codeTranslate_zero]
theorem isNP1CC_modelTypeBNZ2 {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeBNZ2 r) := by
  rw [modelTypeBNZ2_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ r)),
    isNP1CC_codeTranslate]; exact isNP1CC_modelTypeBZeroed hr
theorem not_isZeroedCode_modelTypeBNZ2 (r : ℕ) : ¬IsZeroedCode (modelTypeBNZ2 r) := by
  by_cases hr : 1 ≤ r
  · rw [modelTypeBNZ2_eq_simpConst hr, isZeroedCode_simpConstNP1CC]
    exact not_isZeroedCode_modelNonzeroedPerfectCode r
  · simp [modelTypeBNZ2_def, hr, isZeroedCode_iff]
theorem isTypeBNP1CC_modelTypeBNZ2 {r : ℕ} (hr : 2 ≤ r) : IsTypeBNP1CC (modelTypeBNZ2 r) := by
  rw [modelTypeBNZ2_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ r)),
    isTypeBNP1CC_codeTranslate]; exact isTypeBNP1CC_modelTypeBZeroed (by omega)
theorem weightDistribution_modelTypeBNZ2_zero (r : ℕ) :
    (modelTypeBNZ2 r).weightDistribution 0 = 0 :=
  wd_zero_of_not_zeroed (not_isZeroedCode_modelTypeBNZ2 r)
theorem weightDistribution_modelTypeBNZ2_one {r : ℕ} (hr : 1 ≤ r) :
    (modelTypeBNZ2 r).weightDistribution 1 = 2 := by
  rw [modelTypeBNZ2_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    wd_one_of_perfect_nonzeroed (isPerfectCode_modelNonzeroedPerfectCode hr)
      (not_isZeroedCode_modelNonzeroedPerfectCode r),
    Set.weightDistribution_zero (isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode r))]
theorem weightDistribution_modelTypeBNZ2_two {r : ℕ} (hr : 2 ≤ r) :
    (modelTypeBNZ2 r).weightDistribution 2 = 2 ^ (r - 1) - 1 := by
  rw [modelTypeBNZ2_eq_simpConst (by omega), weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    wd_two_of_perfect_nonzeroed hr (isPerfectCode_modelNonzeroedPerfectCode (by omega))
      (not_isZeroedCode_modelNonzeroedPerfectCode r),
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).2.1, add_zero]

/-! ### 4. Model Type C NP1CCs (All `r ≥ 3`, Realizing WD1–WD4) -/

private noncomputable def nonzeroBitVecEquivFin (r : ℕ) : NonzeroBitVec r ≃ Fin (2 ^ r - 1) :=
  (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
private def typeCVec1 (r : ℕ) (hr : 3 ≤ r) : NonzeroBitVec r :=
  ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩
private def typeCVec2 (r : ℕ) (hr : 3 ≤ r) : NonzeroBitVec r :=
  ⟨Pi.single ⟨1, by omega⟩ 1, fun h ↦ by have h1 := congrFun h ⟨1, by omega⟩; simp at h1⟩
private def typeCVec3 (r : ℕ) (hr : 3 ≤ r) : NonzeroBitVec r :=
  ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1, fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩
private def typeCVec4 (r : ℕ) (hr : 3 ≤ r) : NonzeroBitVec r :=
  ⟨Pi.single ⟨2, by omega⟩ 1, fun h ↦ by have h2 := congrFun h ⟨2, by omega⟩; simp at h2⟩
private def typeCVec5 (r : ℕ) (hr : 3 ≤ r) : NonzeroBitVec r :=
  ⟨(Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1) + Pi.single ⟨2, by omega⟩ 1,
    fun h ↦ by have h2 := congrFun h ⟨2, by omega⟩; simp [Fin.ext_iff] at h2⟩
private theorem pi_single_comp_equiv_symm {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (v : ι) (a : ZMod 2) :
    (Pi.single (M := fun _ ↦ ZMod 2) v a) ∘ e.symm = Pi.single (e v) a := by
  ext j; simp [Pi.single_apply, Equiv.symm_apply_eq]
private theorem pi_single_comp_swap {ι : Type*} [DecidableEq ι] (a b v : ι) (c : ZMod 2) :
    (Pi.single (M := fun _ ↦ ZMod 2) v c) ∘ Equiv.swap a b = Pi.single (Equiv.swap a b v) c := by
  ext j; simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
private theorem ne_of_val_apply_ne {r : ℕ} {u v : NonzeroBitVec r} (i : Fin r)
    (h : u.1 i ≠ v.1 i) : u ≠ v := fun heq ↦ h (congrFun (congrArg Subtype.val heq) i)

/-- Coordinate-swapped binary Hamming code of length `2 ^ r - 1` (`r ≥ 3`). -/
noncomputable def swappedHammingCode (r : ℕ) : Set (Fin (2 ^ r - 1) → ZMod 2) :=
  if hr : 3 ≤ r then
    let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
    let v₃ : NonzeroBitVec r := ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1,
      fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩
    let v₄ : NonzeroBitVec r := ⟨Pi.single ⟨2, by omega⟩ 1,
      fun h ↦ by have h2 := congrFun h ⟨2, by omega⟩; simp at h2⟩
    (fun x ↦ (x ∘ Equiv.swap v₃ v₄) ∘ e.symm) '' (binaryHammingCode r : Set _)
  else modelZeroedPerfectCode r
theorem swappedHammingCode_def (r : ℕ) :
    swappedHammingCode r = if hr : 3 ≤ r then
      let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
      let v₃ : NonzeroBitVec r := ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1,
        fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩
      let v₄ : NonzeroBitVec r := ⟨Pi.single ⟨2, by omega⟩ 1,
        fun h ↦ by have h2 := congrFun h ⟨2, by omega⟩; simp at h2⟩
      (fun x ↦ (x ∘ Equiv.swap v₃ v₄) ∘ e.symm) '' (binaryHammingCode r : Set _)
    else modelZeroedPerfectCode r := by rfl
private theorem swappedHammingCode_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    swappedHammingCode r = (fun x ↦ (x ∘ Equiv.swap (typeCVec3 r hr) (typeCVec4 r hr)) ∘
      (nonzeroBitVecEquivFin r).symm) '' (binaryHammingCode r : Set _) := by
  rw [swappedHammingCode_def, dite_eq_left_of_eq_true (eq_true hr)]; rfl
private theorem isPerfectCode_reindex_local {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {C : Set (ι → ZMod 2)} {t : ℕ} (hC : TauCeti.IsPerfectCode C t) :
    TauCeti.IsPerfectCode ((fun x ↦ x ∘ e.symm) '' C) t := by
  rw [isPerfectCode_iff_existsUnique] at hC ⊢; intro y
  obtain ⟨c, ⟨hc, hyc⟩, huniq⟩ := hC (y ∘ e)
  have hy : y = (y ∘ e) ∘ e.symm := by ext j; simp
  refine ⟨c ∘ e.symm, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_hammingBall] at hyc ⊢; (conv_lhs => rw [hy]); rwa [hammingDist_comp_equiv_local]
  · rintro z ⟨⟨c', hc', rfl⟩, hyz⟩; rw [mem_hammingBall] at hyz
    have hdist : hammingDist c' (y ∘ e) ≤ t := by
      (conv at hyz => arg 1; arg 2; rw [hy]); rwa [hammingDist_comp_equiv_local] at hyz
    rw [huniq c' ⟨hc', mem_hammingBall.mpr hdist⟩]
theorem isPerfectCode_swappedHammingCode (r : ℕ) :
    TauCeti.IsPerfectCode (swappedHammingCode r) 1 := by
  by_cases hr : 3 ≤ r
  · rw [swappedHammingCode_of_three_le hr]
    have himg : ∀ x : NonzeroBitVec r → ZMod 2,
        (x ∘ Equiv.swap (typeCVec3 r hr) (typeCVec4 r hr)) ∘ (nonzeroBitVecEquivFin r).symm =
          x ∘ ((Equiv.swap (typeCVec3 r hr) (typeCVec4 r hr)).trans
            (nonzeroBitVecEquivFin r)).symm := fun x ↦ by ext j; simp
    simp_rw [himg]
    exact isPerfectCode_reindex_local
      ((Equiv.swap (typeCVec3 r hr) (typeCVec4 r hr)).trans (nonzeroBitVecEquivFin r))
      (isPerfectCode_binaryHammingCode r)
  · rw [swappedHammingCode_def, dite_eq_right_of_eq_false (eq_false hr)]
    exact isPerfectCode_modelZeroedPerfectCode r
theorem isZeroedCode_swappedHammingCode (r : ℕ) : IsZeroedCode (swappedHammingCode r) := by
  by_cases hr : 3 ≤ r
  · rw [isZeroedCode_iff, swappedHammingCode_of_three_le hr]
    exact ⟨0, (binaryHammingCode r).zero_mem, rfl⟩
  · rw [swappedHammingCode_def, dite_eq_right_of_eq_false (eq_false hr)]
    exact isZeroedCode_modelZeroedPerfectCode r

private noncomputable def typeCWFin (r : ℕ) (hr : 3 ≤ r) : Fin (2 ^ r - 1) → ZMod 2 :=
  (Pi.single (typeCVec1 r hr) 1 + Pi.single (typeCVec2 r hr) 1 +
    Pi.single (typeCVec3 r hr) 1) ∘ (nonzeroBitVecEquivFin r).symm
private noncomputable def typeCWFin' (r : ℕ) (hr : 3 ≤ r) : Fin (2 ^ r - 1) → ZMod 2 :=
  typeCWFin r hr + Pi.single (nonzeroBitVecEquivFin r (typeCVec5 r hr)) 1
private theorem typeCWFin_mem_modelZeroedPerfectCode {r : ℕ} (hr : 3 ≤ r) :
    typeCWFin r hr ∈ modelZeroedPerfectCode r := by
  rw [modelZeroedPerfectCode_def]
  refine ⟨Pi.single (typeCVec1 r hr) 1 + Pi.single (typeCVec2 r hr) 1 +
    Pi.single (typeCVec3 r hr) 1, ?_, rfl⟩
  rw [SetLike.mem_coe, binaryHammingCode_def, LinearMap.mem_ker, map_add, map_add,
    hammingParityCheck_single, hammingParityCheck_single, hammingParityCheck_single,
    one_smul, one_smul, one_smul]
  simp only [typeCVec1, typeCVec2, typeCVec3]; exact zmod2_vec_add_self _
private theorem typeCWFin'_mem_swappedHammingCode {r : ℕ} (hr : 3 ≤ r) :
    typeCWFin' r hr ∈ swappedHammingCode r := by
  rw [swappedHammingCode_of_three_le hr]
  let v₁ := typeCVec1 r hr; let v₂ := typeCVec2 r hr; let v₃ := typeCVec3 r hr
  let v₄ := typeCVec4 r hr; let v₅ := typeCVec5 r hr
  refine ⟨Pi.single v₁ 1 + Pi.single v₂ 1 + Pi.single v₄ 1 + Pi.single v₅ 1, ?_, ?_⟩
  · rw [SetLike.mem_coe, binaryHammingCode_def, LinearMap.mem_ker, map_add, map_add, map_add,
      hammingParityCheck_single, hammingParityCheck_single, hammingParityCheck_single,
      hammingParityCheck_single, one_smul, one_smul, one_smul, one_smul]
    simp only [v₁, v₂, v₄, v₅, typeCVec1, typeCVec2, typeCVec4, typeCVec5]
    exact zmod2_vec_add_self _
  · have h13 : v₁ ≠ v₃ := ne_of_val_apply_ne ⟨1, by omega⟩
      (by simp [v₁, v₃, typeCVec1, typeCVec3, Fin.ext_iff])
    have h14 : v₁ ≠ v₄ := ne_of_val_apply_ne ⟨0, by omega⟩
      (by simp [v₁, v₄, typeCVec1, typeCVec4, Fin.ext_iff])
    have h23 : v₂ ≠ v₃ := ne_of_val_apply_ne ⟨0, by omega⟩
      (by simp [v₂, v₃, typeCVec2, typeCVec3, Fin.ext_iff])
    have h24 : v₂ ≠ v₄ := ne_of_val_apply_ne ⟨1, by omega⟩
      (by simp [v₂, v₄, typeCVec2, typeCVec4, Fin.ext_iff])
    have h53 : v₅ ≠ v₃ := ne_of_val_apply_ne ⟨2, by omega⟩
      (by simp [v₅, v₃, typeCVec5, typeCVec3, Fin.ext_iff])
    have h54 : v₅ ≠ v₄ := ne_of_val_apply_ne ⟨0, by omega⟩
      (by simp [v₅, v₄, typeCVec5, typeCVec4, Fin.ext_iff])
    ext j; simp only [typeCWFin', typeCWFin, Function.comp_apply, Pi.add_apply,
      ← pi_single_comp_equiv_symm (nonzeroBitVecEquivFin r)]
    have hs (v : NonzeroBitVec r) : Pi.single (M := fun _ ↦ ZMod 2) v 1
        (Equiv.swap v₃ v₄ ((nonzeroBitVecEquivFin r).symm j)) = Pi.single (M := fun _ ↦ ZMod 2)
        (Equiv.swap v₃ v₄ v) 1 ((nonzeroBitVecEquivFin r).symm j) :=
      congrFun (pi_single_comp_swap v₃ v₄ v 1) _
    rw [hs, hs, hs, hs, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_of_ne_of_ne h23 h24,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h53 h54]
private theorem hammingDist_typeCWFin_typeCWFin' {r : ℕ} (hr : 3 ≤ r) :
    hammingDist (typeCWFin r hr) (typeCWFin' r hr) = 1 := by
  rw [typeCWFin', hammingDist_eq_hammingNorm_sub, zmod2_vec_sub_eq_add]
  simp [zmod2_vec_add_cancel, hammingNorm_single_one_local]
private theorem typeCWFin_not_mem_swappedHammingCode {r : ℕ} (hr : 3 ≤ r) :
    typeCWFin r hr ∉ swappedHammingCode r := by
  intro hw
  have hne : typeCWFin r hr ≠ typeCWFin' r hr := fun h ↦ by
    have h0 : Pi.single (M := fun _ ↦ ZMod 2) (nonzeroBitVecEquivFin r (typeCVec5 r hr)) 1 = 0 := by
      simpa [typeCWFin'] using congrArg (typeCWFin r hr + ·) h.symm
    have hv := congrFun h0 (nonzeroBitVecEquivFin r (typeCVec5 r hr)); simp at hv
  have h3 := three_le_hammingDist_of_isPerfectCode_one (isPerfectCode_swappedHammingCode r)
    hw (typeCWFin'_mem_swappedHammingCode hr) hne
  have hd1 := hammingDist_typeCWFin_typeCWFin' hr; omega

/-- Canonical zeroed Type C NP1CC of length `2 ^ r` (`r ≥ 3`, WD1 profile). -/
noncomputable def modelTypeCZeroed1 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  simpConstNP1CC r (modelZeroedPerfectCode r) (swappedHammingCode r)
theorem modelTypeCZeroed1_def (r : ℕ) :
    modelTypeCZeroed1 r = simpConstNP1CC r (modelZeroedPerfectCode r) (swappedHammingCode r) :=
  by rfl
theorem isNP1CC_modelTypeCZeroed1 {r : ℕ} (hr : 2 ≤ r) : IsNP1CC r (modelTypeCZeroed1 r) :=
  modelTypeCZeroed1_def r ▸ thm_simpConst hr (isPerfectCode_modelZeroedPerfectCode r)
    (isPerfectCode_swappedHammingCode r)
theorem isZeroedCode_modelTypeCZeroed1 (r : ℕ) : IsZeroedCode (modelTypeCZeroed1 r) := by
  rw [modelTypeCZeroed1_def, isZeroedCode_simpConstNP1CC]
  exact isZeroedCode_modelZeroedPerfectCode r
theorem isTypeCNP1CC_modelTypeCZeroed1 {r : ℕ} (hr : 3 ≤ r) :
    IsTypeCNP1CC (modelTypeCZeroed1 r) := by
  rw [isTypeCNP1CC_def, isTypeANP1CC_def, isTypeBNP1CC_def]; refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · have h1 := hA (by
      rw [areNP1CCPartners_def, modelTypeCZeroed1_def, simpConstNP1CC_def]
      refine ⟨Or.inl ⟨_, typeCWFin_mem_modelZeroedPerfectCode hr, rfl⟩,
        Or.inr ⟨_, typeCWFin'_mem_swappedHammingCode hr, rfl⟩, Or.inr ?_⟩
      rw [hammingDist_appendBitPow, hammingDist_typeCWFin_typeCWFin' hr]; decide)
    rw [hammingDist_appendBitPow, hammingDist_typeCWFin_typeCWFin' hr] at h1
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at h1; omega
  · have h2 := hB (by
      rw [areNP1CCPartners_def, modelTypeCZeroed1_def, simpConstNP1CC_def]
      refine ⟨Or.inl ⟨0, isZeroedCode_iff.mp (isZeroedCode_modelZeroedPerfectCode r), rfl⟩,
        Or.inr ⟨0, isZeroedCode_iff.mp (isZeroedCode_swappedHammingCode r), rfl⟩, Or.inl ?_⟩
      rw [hammingDist_appendBitPow]; simp)
    rw [hammingDist_appendBitPow] at h2; simp at h2
theorem weightDistribution_modelTypeCZeroed1_zero (r : ℕ) :
    (modelTypeCZeroed1 r).weightDistribution 0 = 1 := by
  rw [modelTypeCZeroed1_def, weightDistribution_simpConstNP1CC_zero,
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).1]
theorem weightDistribution_modelTypeCZeroed1_one (r : ℕ) :
    (modelTypeCZeroed1 r).weightDistribution 1 = 1 := by
  rw [modelTypeCZeroed1_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).2.1,
    (wd_zeroed_low (isPerfectCode_swappedHammingCode r) (isZeroedCode_swappedHammingCode r)).1]
theorem weightDistribution_modelTypeCZeroed1_two (r : ℕ) :
    (modelTypeCZeroed1 r).weightDistribution 2 = 0 := by
  rw [modelTypeCZeroed1_def, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    (wd_zeroed_low (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r)).2.2,
    (wd_zeroed_low (isPerfectCode_swappedHammingCode r) (isZeroedCode_swappedHammingCode r)).2.1]

/-- Canonical non-zeroed Type C NP1CC of length `2 ^ r` (`r ≥ 3`, WD3 profile). -/
noncomputable def modelTypeCNonzeroed1 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  if hr : 3 ≤ r then
    let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
    let v₁ : NonzeroBitVec r :=
      ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩
    codeTranslate (appendBitPow r (Pi.single (e v₁) 1) 0) (modelTypeCZeroed1 r)
  else ∅
theorem modelTypeCNonzeroed1_def (r : ℕ) :
    modelTypeCNonzeroed1 r = if hr : 3 ≤ r then
      let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
      let v₁ : NonzeroBitVec r :=
        ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩
      codeTranslate (appendBitPow r (Pi.single (e v₁) 1) 0) (modelTypeCZeroed1 r)
    else ∅ := by rfl
private theorem modelTypeCNonzeroed1_eq_simpConst {r : ℕ} (hr : 3 ≤ r) :
    let u := Pi.single (nonzeroBitVecEquivFin r (typeCVec1 r hr)) (1 : ZMod 2)
    modelTypeCNonzeroed1 r = simpConstNP1CC r
      (codeTranslate u (modelZeroedPerfectCode r)) (codeTranslate u (swappedHammingCode r)) := by
  intro u; rw [modelTypeCNonzeroed1_def, dite_eq_left_of_eq_true (eq_true hr),
    modelTypeCZeroed1_def, codeTranslate_appendBitPow_zero]; rfl
theorem isNP1CC_modelTypeCNonzeroed1 {r : ℕ} (hr : 3 ≤ r) :
    IsNP1CC r (modelTypeCNonzeroed1 r) := by
  rw [modelTypeCNonzeroed1_def, dite_eq_left_of_eq_true (eq_true hr), isNP1CC_codeTranslate]
  exact isNP1CC_modelTypeCZeroed1 (by omega)
theorem not_isZeroedCode_modelTypeCNonzeroed1 (r : ℕ) : ¬IsZeroedCode (modelTypeCNonzeroed1 r) := by
  by_cases hr : 3 ≤ r
  · rw [modelTypeCNonzeroed1_eq_simpConst hr, isZeroedCode_simpConstNP1CC]
    exact not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local _)
  · simp [modelTypeCNonzeroed1_def, hr, isZeroedCode_iff]
theorem isTypeCNP1CC_modelTypeCNonzeroed1 {r : ℕ} (hr : 3 ≤ r) :
    IsTypeCNP1CC (modelTypeCNonzeroed1 r) := by
  rw [modelTypeCNonzeroed1_def, dite_eq_left_of_eq_true (eq_true hr), isTypeCNP1CC_codeTranslate]
  exact isTypeCNP1CC_modelTypeCZeroed1 hr
theorem weightDistribution_modelTypeCNonzeroed1_zero (r : ℕ) :
    (modelTypeCNonzeroed1 r).weightDistribution 0 = 0 :=
  wd_zero_of_not_zeroed (not_isZeroedCode_modelTypeCNonzeroed1 r)
theorem weightDistribution_modelTypeCNonzeroed1_one {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCNonzeroed1 r).weightDistribution 1 = 1 := by
  let i₀ := nonzeroBitVecEquivFin r (typeCVec1 r hr)
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local i₀))
  have h0 := wd_zero_of_not_zeroed (not_isZeroedCode_translate_single
    (isPerfectCode_swappedHammingCode r) (isZeroedCode_swappedHammingCode r)
    (hammingNorm_single_one_local i₀))
  rw [modelTypeCNonzeroed1_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h1, h0]
theorem weightDistribution_modelTypeCNonzeroed1_two {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCNonzeroed1 r).weightDistribution 2 = 2 ^ (r - 1) := by
  let i₀ := nonzeroBitVecEquivFin r (typeCVec1 r hr)
  have h2 := wd_two_of_perfect_nonzeroed (by omega)
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (not_isZeroedCode_translate_single (isPerfectCode_modelZeroedPerfectCode r)
      (isZeroedCode_modelZeroedPerfectCode r) (hammingNorm_single_one_local i₀))
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_swappedHammingCode r))
    (not_isZeroedCode_translate_single (isPerfectCode_swappedHammingCode r)
      (isZeroedCode_swappedHammingCode r) (hammingNorm_single_one_local i₀))
  rw [modelTypeCNonzeroed1_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h2, h1]; have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow; omega

/-- Canonical zeroed Type C NP1CC of length `2 ^ r` (`r ≥ 3`, WD2 profile). -/
noncomputable def modelTypeCZeroed2 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  if hr : 3 ≤ r then
    let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
    let v₁ : NonzeroBitVec r :=
      ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩
    let v₂ : NonzeroBitVec r :=
      ⟨Pi.single ⟨1, by omega⟩ 1, fun h ↦ by have h1 := congrFun h ⟨1, by omega⟩; simp at h1⟩
    let v₃ : NonzeroBitVec r := ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1,
      fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩
    codeTranslate (appendBitPow r ((Pi.single v₁ 1 + Pi.single v₂ 1 + Pi.single v₃ 1) ∘ e.symm) 0)
      (modelTypeCZeroed1 r)
  else ∅
theorem modelTypeCZeroed2_def (r : ℕ) :
    modelTypeCZeroed2 r = if hr : 3 ≤ r then
      let e := (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))
      let v₁ : NonzeroBitVec r :=
        ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩
      let v₂ : NonzeroBitVec r :=
        ⟨Pi.single ⟨1, by omega⟩ 1, fun h ↦ by have h1 := congrFun h ⟨1, by omega⟩; simp at h1⟩
      let v₃ : NonzeroBitVec r := ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1,
        fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩
      codeTranslate
        (appendBitPow r ((Pi.single v₁ 1 + Pi.single v₂ 1 + Pi.single v₃ 1) ∘ e.symm) 0)
        (modelTypeCZeroed1 r)
    else ∅ := by rfl
private theorem modelTypeCZeroed2_eq_simpConst {r : ℕ} (hr : 3 ≤ r) :
    modelTypeCZeroed2 r = simpConstNP1CC r
      (codeTranslate (typeCWFin r hr) (modelZeroedPerfectCode r))
      (codeTranslate (typeCWFin r hr) (swappedHammingCode r)) := by
  rw [modelTypeCZeroed2_def, dite_eq_left_of_eq_true (eq_true hr), modelTypeCZeroed1_def,
    codeTranslate_appendBitPow_zero]; rfl
theorem isNP1CC_modelTypeCZeroed2 {r : ℕ} (hr : 3 ≤ r) : IsNP1CC r (modelTypeCZeroed2 r) := by
  rw [modelTypeCZeroed2_def, dite_eq_left_of_eq_true (eq_true hr), isNP1CC_codeTranslate]
  exact isNP1CC_modelTypeCZeroed1 (by omega)
theorem isZeroedCode_modelTypeCZeroed2 {r : ℕ} (hr : 3 ≤ r) :
    IsZeroedCode (modelTypeCZeroed2 r) := by
  rw [modelTypeCZeroed2_eq_simpConst hr, isZeroedCode_simpConstNP1CC, isZeroedCode_codeTranslate]
  exact typeCWFin_mem_modelZeroedPerfectCode hr
theorem isTypeCNP1CC_modelTypeCZeroed2 {r : ℕ} (hr : 3 ≤ r) :
    IsTypeCNP1CC (modelTypeCZeroed2 r) := by
  rw [modelTypeCZeroed2_def, dite_eq_left_of_eq_true (eq_true hr), isTypeCNP1CC_codeTranslate]
  exact isTypeCNP1CC_modelTypeCZeroed1 hr
theorem weightDistribution_modelTypeCZeroed2_zero {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCZeroed2 r).weightDistribution 0 = 1 := by
  rw [modelTypeCZeroed2_eq_simpConst hr, weightDistribution_simpConstNP1CC_zero]
  exact Set.weightDistribution_zero
    (isZeroedCode_iff.mp (isZeroedCode_codeTranslate.mpr (typeCWFin_mem_modelZeroedPerfectCode hr)))
theorem weightDistribution_modelTypeCZeroed2_one {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCZeroed2 r).weightDistribution 1 = 0 := by
  have h1 := (wd_zeroed_low
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (isZeroedCode_codeTranslate.mpr (typeCWFin_mem_modelZeroedPerfectCode hr))).2.1
  have h0 := wd_zero_of_not_zeroed
    (by rw [isZeroedCode_codeTranslate]; exact typeCWFin_not_mem_swappedHammingCode hr)
  rw [modelTypeCZeroed2_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h1, h0]
theorem weightDistribution_modelTypeCZeroed2_two {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCZeroed2 r).weightDistribution 2 = 1 := by
  have h2 := (wd_zeroed_low
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (isZeroedCode_codeTranslate.mpr (typeCWFin_mem_modelZeroedPerfectCode hr))).2.2
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_swappedHammingCode r))
    (by rw [isZeroedCode_codeTranslate]; exact typeCWFin_not_mem_swappedHammingCode hr)
  rw [modelTypeCZeroed2_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h2, h1]

/-- Canonical non-zeroed Type C NP1CC of length `2 ^ r` (`r ≥ 3`, WD4 profile). -/
noncomputable def modelTypeCNonzeroed2 (r : ℕ) : Set (Fin (2 ^ r) → ZMod 2) :=
  codeTranslate (appendBitPow r 0 1) (modelTypeCZeroed2 r)
theorem modelTypeCNonzeroed2_def (r : ℕ) :
    modelTypeCNonzeroed2 r = codeTranslate (appendBitPow r 0 1) (modelTypeCZeroed2 r) := by rfl
private theorem modelTypeCNonzeroed2_eq_simpConst {r : ℕ} (hr : 3 ≤ r) :
    modelTypeCNonzeroed2 r = simpConstNP1CC r
      (codeTranslate (typeCWFin r hr) (swappedHammingCode r))
      (codeTranslate (typeCWFin r hr) (modelZeroedPerfectCode r)) := by
  rw [modelTypeCNonzeroed2_def, modelTypeCZeroed2_eq_simpConst hr,
    codeTranslate_appendBitPow_zero_one]
theorem isNP1CC_modelTypeCNonzeroed2 {r : ℕ} (hr : 3 ≤ r) :
    IsNP1CC r (modelTypeCNonzeroed2 r) := by
  rw [modelTypeCNonzeroed2_def, isNP1CC_codeTranslate]; exact isNP1CC_modelTypeCZeroed2 hr
theorem not_isZeroedCode_modelTypeCNonzeroed2 (r : ℕ) : ¬IsZeroedCode (modelTypeCNonzeroed2 r) := by
  by_cases hr : 3 ≤ r
  · rw [modelTypeCNonzeroed2_eq_simpConst hr, isZeroedCode_simpConstNP1CC,
      isZeroedCode_codeTranslate]; exact typeCWFin_not_mem_swappedHammingCode hr
  · have hemp : modelTypeCZeroed2 r = ∅ := by simp [modelTypeCZeroed2_def, hr]
    simp [modelTypeCNonzeroed2_def, hemp, codeTranslate_def, isZeroedCode_iff]
theorem isTypeCNP1CC_modelTypeCNonzeroed2 {r : ℕ} (hr : 3 ≤ r) :
    IsTypeCNP1CC (modelTypeCNonzeroed2 r) := by
  rw [modelTypeCNonzeroed2_def, isTypeCNP1CC_codeTranslate]; exact isTypeCNP1CC_modelTypeCZeroed2 hr
theorem weightDistribution_modelTypeCNonzeroed2_zero (r : ℕ) :
    (modelTypeCNonzeroed2 r).weightDistribution 0 = 0 :=
  wd_zero_of_not_zeroed (not_isZeroedCode_modelTypeCNonzeroed2 r)
theorem weightDistribution_modelTypeCNonzeroed2_one {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCNonzeroed2 r).weightDistribution 1 = 2 := by
  have h1 := wd_one_of_perfect_nonzeroed
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_swappedHammingCode r))
    (by rw [isZeroedCode_codeTranslate]; exact typeCWFin_not_mem_swappedHammingCode hr)
  have h0 := (wd_zeroed_low
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (isZeroedCode_codeTranslate.mpr (typeCWFin_mem_modelZeroedPerfectCode hr))).1
  rw [modelTypeCNonzeroed2_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h1, h0]
theorem weightDistribution_modelTypeCNonzeroed2_two {r : ℕ} (hr : 3 ≤ r) :
    (modelTypeCNonzeroed2 r).weightDistribution 2 = 2 ^ (r - 1) - 1 := by
  have h2 := wd_two_of_perfect_nonzeroed (by omega)
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_swappedHammingCode r))
    (by rw [isZeroedCode_codeTranslate]; exact typeCWFin_not_mem_swappedHammingCode hr)
  have h1 := (wd_zeroed_low
    (isPerfectCode_codeTranslate.mpr (isPerfectCode_modelZeroedPerfectCode r))
    (isZeroedCode_codeTranslate.mpr (typeCWFin_mem_modelZeroedPerfectCode hr))).2.1
  rw [modelTypeCNonzeroed2_eq_simpConst hr, weightDistribution_simpConstNP1CC_pos _ _ (by decide),
    h2, h1, add_zero]

end Papers.arxiv_2605_12148
