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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity Extensions, Covering Bounds, Translation Invariance, and Model Perfect Codes

This module establishes structural and enumerative properties of bitwise complements, even and
odd parity extensions, binary sphere-packing and sphere-covering bounds, Struik bound
specializations, translation invariance of code families, the basic concatenated NP1CC
construction, and model zeroed and non-zeroed binary Hamming codes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12148.hammingNorm_wordComplement`,
  `Papers.arxiv_2605_12148.weightDistribution_codeComplement`.
* `Papers.arxiv_2605_12148.mem_even_code_iff_snoc`,
  `Papers.arxiv_2605_12148.codeTranslate_evenExtendCode`,
  `Papers.arxiv_2605_12148.weightDistribution_evenExtendCode_of_even_pos`,
  `Papers.arxiv_2605_12148.weightDistribution_oddExtendCode_of_odd`.
* `Papers.arxiv_2605_12148.sphere_packing_bound_binary`,
  `Papers.arxiv_2605_12148.lem_Pradius_of_isPerfectCode`,
  `Papers.arxiv_2605_12148.lem_Pradius`, `Papers.arxiv_2605_12148.thm_simpConst`,
  `Papers.arxiv_2605_12148.modelZeroedPerfectCode`,
  `Papers.arxiv_2605_12148.modelNonzeroedPerfectCode`.

## Source correspondence

* `WD_PC_AR.tex` (`arXiv:2605.12148v1`):
  * Section 1 (`WD_PC_AR.tex:174–210`): sphere-packing bound, Eq. (1), Lemma 1, Eq. (3).
  * Section 1 (`WD_PC_AR.tex:232–272`): parity extensions, translates, Theorem 1, zeroed codes.
  * Section 3 (`WD_PC_AR.tex:548–562`): Eqs. (4)–(5).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_12148

open Finset Function Set TauCeti

/-! ### 1. Complement and Parity-Extension Weight and Distance Lemmas -/

private theorem zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private theorem zmod2_one_add_ne_zero_iff (a : ZMod 2) : 1 + a ≠ 0 ↔ a = 0 := by revert a; decide
private theorem zmod2_add_self' {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)
private theorem zmod2_add_cancel_left' {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self', zero_add]

private theorem hammingNorm_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single (M := fun _ ↦ ZMod 2) i 1) = 1 := by
  have h : (Finset.univ.filter fun j ↦ Pi.single (M := fun _ ↦ ZMod 2) i (1 : ZMod 2) j ≠ 0) =
      {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  rw [hammingNorm, h, Finset.card_singleton]

/-- The Hamming weight of the bitwise complement of `x` is `|ι| - wt(x)`. -/
theorem hammingNorm_wordComplement {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm (wordComplement x) = Fintype.card ι - hammingNorm x := by
  simp only [hammingNorm, wordComplement_apply, zmod2_one_add_ne_zero_iff]
  have hsum : #{i : ι | x i = 0} + #{i : ι | x i ≠ 0} = Fintype.card ι := by
    simp only [Finset.card_filter]; rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : ι, (if x i = 0 then 1 else 0) + (if x i ≠ 0 then 1 else 0) = 1 :=
      fun i ↦ by by_cases h : x i = 0 <;> simp [h]
    simp_rw [h1]; simp
  omega

/-- Bitwise complementation reverses the weight distribution of a binary code. -/
theorem weightDistribution_codeComplement {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (codeComplement C).weightDistribution i = C.weightDistribution (Fintype.card ι - i) := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (translateEquiv (allOnesWord ι)) fun x ↦ ?_)
  rw [translateEquiv_apply, ← wordComplement_def, mem_codeComplement, hammingNorm_wordComplement]
  have hle : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
  exact and_congr_right fun _ ↦ by omega

@[simp] theorem evenExtendWord_zero {m : ℕ} : evenExtendWord (0 : Fin m → ZMod 2) = 0 := by
  rw [evenExtendWord_def, wordParity_zero]; ext j; cases j using Fin.lastCases <;> simp

theorem hammingNorm_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ ZMod 2) c b) =
      hammingNorm c + if b = 0 then 0 else 1 := by
  simp only [hammingNorm, Finset.card_filter]; rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; congr 1; by_cases hb : b = 0 <;> simp [hb]

theorem hammingDist_snoc {m : ℕ} (c₁ c₂ : Fin m → ZMod 2) (b₁ b₂ : ZMod 2) :
    hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) c₁ b₁)
      (Fin.snoc (α := fun _ ↦ ZMod 2) c₂ b₂) =
      hammingDist c₁ c₂ + if b₁ = b₂ then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter]; rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; congr 1; by_cases hb : b₁ = b₂ <;> simp [hb]

theorem hammingNorm_evenExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    hammingNorm (evenExtendWord c) =
      hammingNorm c + if Even (hammingNorm c) then 0 else 1 := by
  rw [evenExtendWord_def, hammingNorm_snoc]; congr 1
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (wordParity_eq_zero_iff_even.mp h₁) h₂
  · exact absurd (wordParity_eq_zero_iff_even.mpr h₂) h₁
  · rfl

theorem even_hammingNorm_evenExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    Even (hammingNorm (evenExtendWord c)) := by
  rw [hammingNorm_evenExtendWord]
  rcases Nat.even_or_odd (hammingNorm c) with hev | ⟨k, hk⟩
  · simp [hev]
  · simp only [Nat.not_even_iff_odd.mpr ⟨k, hk⟩, ↓reduceIte]; exact ⟨k + 1, by omega⟩

private theorem wordParity_add_one_eq_zero_iff_odd {ι : Type*} [Fintype ι] {x : ι → ZMod 2} :
    wordParity x + 1 = 0 ↔ Odd (hammingNorm x) := by
  rw [← wordParity_eq_one_iff_odd]
  rcases zmod2_eq_zero_or_one' (wordParity x) with h | h <;> (rw [h]; decide)

theorem hammingNorm_oddExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    hammingNorm (oddExtendWord c) =
      hammingNorm c + if Odd (hammingNorm c) then 0 else 1 := by
  rw [oddExtendWord_def, hammingNorm_snoc]; congr 1
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (wordParity_add_one_eq_zero_iff_odd.mp h₁) h₂
  · exact absurd (wordParity_add_one_eq_zero_iff_odd.mpr h₂) h₁
  · rfl

theorem odd_hammingNorm_oddExtendWord {m : ℕ} (c : Fin m → ZMod 2) :
    Odd (hammingNorm (oddExtendWord c)) := by
  rw [hammingNorm_oddExtendWord]
  rcases Nat.even_or_odd (hammingNorm c) with ⟨k, hk⟩ | hodd
  · simp only [Nat.not_odd_iff_even.mpr ⟨k, hk⟩, ↓reduceIte]; exact ⟨k, by omega⟩
  · simp [hodd]

private theorem eq_snoc_punctureLastWord {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    x = Fin.snoc (α := fun _ ↦ ZMod 2) (punctureLastWord x) (x (Fin.last m)) := by
  rw [punctureLastWord_def]; exact (Fin.snoc_init_self x).symm

private theorem snoc_add_snoc {m : ℕ} (c₁ c₂ : Fin m → ZMod 2) (b₁ b₂ : ZMod 2) :
    Fin.snoc (α := fun _ ↦ ZMod 2) c₁ b₁ + Fin.snoc (α := fun _ ↦ ZMod 2) c₂ b₂ =
      Fin.snoc (α := fun _ ↦ ZMod 2) (c₁ + c₂) (b₁ + b₂) := by
  ext j; cases j using Fin.lastCases <;> simp

private theorem wordParity_snoc {m : ℕ} (c : Fin m → ZMod 2) (b : ZMod 2) :
    wordParity (Fin.snoc (α := fun _ ↦ ZMod 2) c b) = wordParity c + b := by
  rw [wordParity_def, wordParity_def, Fin.sum_univ_castSucc]; simp

private theorem last_eq_wordParity_puncture_add {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    x (Fin.last m) = wordParity (punctureLastWord x) + wordParity x := by
  have hpx : wordParity x = wordParity (punctureLastWord x) + x (Fin.last m) := by
    conv_lhs => rw [eq_snoc_punctureLastWord x]
    exact wordParity_snoc _ _
  calc
    x (Fin.last m) = wordParity (punctureLastWord x) +
        (wordParity (punctureLastWord x) + x (Fin.last m)) := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    _ = wordParity (punctureLastWord x) + wordParity x := by rw [hpx]

/-- Even weight in `Fin (m + 1) → ZMod 2` characterizes even-extended words. -/
theorem mem_even_code_iff_snoc {m : ℕ} {x : Fin (m + 1) → ZMod 2} :
    Even (hammingNorm x) ↔ x = evenExtendWord (punctureLastWord x) := by
  refine ⟨fun hev ↦ ?_, fun hx ↦ by rw [hx]; exact even_hammingNorm_evenExtendWord _⟩
  rw [evenExtendWord_def, ← add_zero (wordParity (punctureLastWord x)),
    ← wordParity_eq_zero_iff_even.mpr hev, ← last_eq_wordParity_puncture_add x]
  exact eq_snoc_punctureLastWord x

/-- Odd weight in `Fin (m + 1) → ZMod 2` characterizes odd-extended words. -/
theorem mem_odd_code_iff_snoc {m : ℕ} {x : Fin (m + 1) → ZMod 2} :
    Odd (hammingNorm x) ↔ x = oddExtendWord (punctureLastWord x) := by
  refine ⟨fun hodd ↦ ?_, fun hx ↦ by rw [hx]; exact odd_hammingNorm_oddExtendWord _⟩
  rw [oddExtendWord_def, ← wordParity_eq_one_iff_odd.mpr hodd,
    ← last_eq_wordParity_puncture_add x]
  exact eq_snoc_punctureLastWord x

@[simp] theorem zero_mem_evenExtendCode {m : ℕ} {C : Set (Fin m → ZMod 2)} :
    (0 : Fin (m + 1) → ZMod 2) ∈ evenExtendCode C ↔ (0 : Fin m → ZMod 2) ∈ C := by
  rw [evenExtendCode_def]; refine ⟨fun ⟨c, hc, hc0⟩ ↦ ?_, fun h0 ↦ ⟨0, h0, evenExtendWord_zero⟩⟩
  rwa [← evenExtendWord_injective (hc0.trans evenExtendWord_zero.symm)]

theorem isZeroedCode_evenExtendCode {m : ℕ} {C : Set (Fin m → ZMod 2)} :
    IsZeroedCode (evenExtendCode C) ↔ IsZeroedCode C := by simp

theorem not_isZeroedCode_oddExtendCode {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    ¬IsZeroedCode (oddExtendCode C) := by
  rw [isZeroedCode_iff, oddExtendCode_def]; rintro ⟨c, -, hc0⟩
  have hodd := odd_hammingNorm_oddExtendWord c
  rw [hc0, hammingNorm_zero] at hodd; rcases hodd with ⟨k, hk⟩; omega

/-- Translating an even-extended code preserves or flips weight parity according to `wt(x)`. -/
theorem codeTranslate_evenExtendCode {m : ℕ} (x : Fin (m + 1) → ZMod 2)
    (C : Set (Fin m → ZMod 2)) :
    codeTranslate x (evenExtendCode C) =
      if Even (hammingNorm x) then evenExtendCode (codeTranslate (punctureLastWord x) C)
      else oddExtendCode (codeTranslate (punctureLastWord x) C) := by
  have hx := eq_snoc_punctureLastWord x; have hlast := last_eq_wordParity_puncture_add x
  split_ifs with hev
  · have hwx : wordParity x = 0 := wordParity_eq_zero_iff_even.mpr hev
    rw [codeTranslate_def, evenExtendCode_def, evenExtendCode_def, codeTranslate_def,
      Set.image_image, Set.image_image]; refine Set.image_congr' fun c ↦ ?_
    conv_lhs => rw [hx]
    rw [evenExtendWord_def, evenExtendWord_def, snoc_add_snoc, hlast, hwx, add_zero,
      wordParity_add]
  · have hwx : wordParity x = 1 := wordParity_eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp hev)
    rw [codeTranslate_def, evenExtendCode_def, oddExtendCode_def, codeTranslate_def,
      Set.image_image, Set.image_image]; refine Set.image_congr' fun c ↦ ?_
    conv_lhs => rw [hx]
    rw [evenExtendWord_def, oddExtendWord_def, snoc_add_snoc, hlast, hwx, wordParity_add]
    congr 1; ring

theorem oddExtendCode_eq_codeTranslate_last {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    oddExtendCode C =
      codeTranslate (Pi.single (M := fun _ ↦ ZMod 2) (Fin.last m) 1) (evenExtendCode C) := by
  let e : Fin (m + 1) → ZMod 2 := Pi.single (M := fun _ ↦ ZMod 2) (Fin.last m) 1
  have he_not_even : ¬Even (hammingNorm e) := by
    rw [hammingNorm_pi_single_one (Fin.last m)]; decide
  have he_punc : punctureLastWord e = 0 := by
    ext i; simp [punctureLastWord_def, Fin.init, e, Fin.castSucc_ne_last]
  rw [codeTranslate_evenExtendCode, ite_eq_right_iff.mpr fun h ↦ absurd h he_not_even,
    he_punc, codeTranslate_zero]

/-! ### 2. Weight Distributions of Even and Odd Parity Extensions -/

private theorem weightDistribution_image_of_injective {ι κ : Type*} [Fintype κ]
    (C : Set (ι → ZMod 2)) {f : (ι → ZMod 2) → (κ → ZMod 2)} (hf : Function.Injective f)
    (w : ℕ) :
    (f '' C).weightDistribution w =
      Nat.card {c : ι → ZMod 2 // c ∈ C ∧ hammingNorm (f c) = w} := by
  rw [Set.weightDistribution_def]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.2.1.choose, y.2.1.choose_spec.1, by rw [y.2.1.choose_spec.2, y.2.2]⟩
      invFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2.1, rfl⟩, x.2.2⟩
      left_inv := fun y ↦ Subtype.ext y.2.1.choose_spec.2
      right_inv := fun x ↦
        Subtype.ext (hf (Exists.choose_spec (⟨x.1, x.2.1, rfl⟩ : ∃ a ∈ C, f a = f x.1)).2) }

private theorem natCard_subtype_eq_card_filter {ι : Type*}
    {C : Set (ι → ZMod 2)} (hC : C.Finite) (P Q : (ι → ZMod 2) → Prop) [DecidablePred Q]
    (hPQ : ∀ c, P c ↔ Q c) :
    Nat.card {c : ι → ZMod 2 // c ∈ C ∧ P c} = #{c ∈ hC.toFinset | Q c} := by
  let e : {c : ι → ZMod 2 // c ∈ C ∧ P c} ≃ {c // c ∈ hC.toFinset.filter Q} :=
    { toFun := fun x ↦
        ⟨x.1, Finset.mem_filter.mpr ⟨hC.mem_toFinset.mpr x.2.1, (hPQ x.1).mp x.2.2⟩⟩
      invFun := fun y ↦ ⟨y.1, hC.mem_toFinset.mp (Finset.mem_filter.mp y.2).1,
        (hPQ y.1).mpr (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

@[simp] theorem weightDistribution_evenExtendCode_zero {m : ℕ} (C : Set (Fin m → ZMod 2)) :
    (evenExtendCode C).weightDistribution 0 = C.weightDistribution 0 := by
  rw [evenExtendCode_def, weightDistribution_image_of_injective C evenExtendWord_injective,
    Set.weightDistribution_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ and_congr_right fun _ ↦ ?_)
  rw [hammingNorm_evenExtendWord]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases he : Even (hammingNorm c)
  · simpa [he] using h
  · simp [he] at h

theorem weightDistribution_evenExtendCode_of_odd {m : ℕ} (C : Set (Fin m → ZMod 2))
    {i : ℕ} (hi : Odd i) :
    (evenExtendCode C).weightDistribution i = 0 := by
  rw [evenExtendCode_def, weightDistribution_image_of_injective C evenExtendWord_injective]
  exact Nat.card_eq_zero.mpr (Or.inl
    ⟨fun ⟨c, _, hc⟩ ↦ (Nat.not_even_iff_odd.mpr hi) (hc ▸ even_hammingNorm_evenExtendWord c)⟩)

theorem weightDistribution_oddExtendCode_of_even {m : ℕ} (C : Set (Fin m → ZMod 2))
    {i : ℕ} (hi : Even i) :
    (oddExtendCode C).weightDistribution i = 0 := by
  rw [oddExtendCode_def, weightDistribution_image_of_injective C oddExtendWord_injective]
  exact Nat.card_eq_zero.mpr (Or.inl
    ⟨fun ⟨c, _, hc⟩ ↦ (Nat.not_odd_iff_even.mpr hi) (hc ▸ odd_hammingNorm_oddExtendWord c)⟩)

/-- For positive even `i`, codewords of weight `i` in `evenExtendCode C` come from weights
`i - 1` and `i` in `C`. -/
theorem weightDistribution_evenExtendCode_of_even_pos {m : ℕ} (C : Set (Fin m → ZMod 2))
    {i : ℕ} (hi_even : Even i) (hi_pos : 0 < i) :
    (evenExtendCode C).weightDistribution i =
      C.weightDistribution (i - 1) + C.weightDistribution i := by
  classical
  have hC : C.Finite := Set.toFinite C
  rw [evenExtendCode_def, weightDistribution_image_of_injective C evenExtendWord_injective,
    Set.weightDistribution_eq_card_filter hC, Set.weightDistribution_eq_card_filter hC]
  have hiff : ∀ c : Fin m → ZMod 2,
      hammingNorm (evenExtendWord c) = i ↔ hammingNorm c = i - 1 ∨ hammingNorm c = i := by
    intro c; rw [hammingNorm_evenExtendWord]
    refine ⟨fun h ↦ by split_ifs at h <;> omega, ?_⟩
    rintro (h | h)
    · have hnot : ¬Even (hammingNorm c) := by
        rw [h]; rcases hi_even with ⟨k, rfl⟩; exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
      simp only [hnot, ↓reduceIte]; omega
    · rw [h]; simp [hi_even]
  rw [natCard_subtype_eq_card_filter hC _ _ hiff, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]; intro c _ h₁ h₂; omega

/-- For odd `i`, codewords of weight `i` in `oddExtendCode C` come from weights `i - 1` and `i`
in `C`. -/
theorem weightDistribution_oddExtendCode_of_odd {m : ℕ} (C : Set (Fin m → ZMod 2))
    {i : ℕ} (hi_odd : Odd i) :
    (oddExtendCode C).weightDistribution i =
      C.weightDistribution (i - 1) + C.weightDistribution i := by
  classical
  have hC : C.Finite := Set.toFinite C
  have hi_pos : 0 < i := by rcases hi_odd with ⟨k, rfl⟩; omega
  rw [oddExtendCode_def, weightDistribution_image_of_injective C oddExtendWord_injective,
    Set.weightDistribution_eq_card_filter hC, Set.weightDistribution_eq_card_filter hC]
  have hiff : ∀ c : Fin m → ZMod 2,
      hammingNorm (oddExtendWord c) = i ↔ hammingNorm c = i - 1 ∨ hammingNorm c = i := by
    intro c; rw [hammingNorm_oddExtendWord]
    refine ⟨fun h ↦ by split_ifs at h <;> omega, ?_⟩
    rintro (h | h)
    · have hnot : ¬Odd (hammingNorm c) := by
        rw [h]; rcases hi_odd with ⟨k, rfl⟩; exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
      simp only [hnot, ↓reduceIte]; omega
    · rw [h]; simp [hi_odd]
  rw [natCard_subtype_eq_card_filter hC _ _ hiff, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]; intro c _ h₁ h₂; omega

/-! ### 3. Sphere-Packing, Sphere-Covering, Perfect Radius, and Struik Specializations -/

private theorem hammingBallVolume_two (n R : ℕ) :
    hammingBallVolume 2 n R = ∑ i ∈ Finset.range (R + 1), n.choose i := by
  simp [hammingBallVolume_def]

/-- Binary sphere-packing bound for codes in `Fin n → ZMod 2`. -/
theorem sphere_packing_bound_binary {n R : ℕ} {C : Set (Fin n → ZMod 2)}
    (hd : C.Subsingleton ∨ 2 * R + 1 ≤ C.hammingMinDist) :
    Nat.card C * (∑ i ∈ Finset.range (R + 1), n.choose i) ≤ 2 ^ n := by
  simpa [ZMod.card, Fintype.card_fin, hammingBallVolume_two] using sphere_packing_bound hd

/-- Binary sphere-covering bound for nonempty codes in `Fin n → ZMod 2`. -/
theorem sphere_covering_bound_binary {n R : ℕ} {C : Set (Fin n → ZMod 2)}
    (hC : C.Nonempty) (hR : TauCeti.coveringRadius C ≤ R) :
    2 ^ n ≤ Nat.card C * (∑ i ∈ Finset.range (R + 1), n.choose i) := by
  simpa [ZMod.card, Fintype.card_fin, hammingBallVolume_two] using
    pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC hR

theorem isPerfectCode_of_coveringRadius_and_minDist {n R : ℕ} {C : Set (Fin n → ZMod 2)}
    (hcov : TauCeti.coveringRadius C = R) (hd : C.hammingMinDist = 2 * R + 1) :
    TauCeti.IsPerfectCode C R := by
  have hC : C.Nonempty := (Set.hammingMinDist_pos_iff.mp (by omega)).nonempty
  exact isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint.mpr
    ⟨hC, hcov.le, pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist (by omega)⟩

theorem lem_Pradius_of_isPerfectCode {n R : ℕ} {C : Set (Fin n → ZMod 2)}
    (hperf : TauCeti.IsPerfectCode C R) (x : Fin n → ZMod 2) :
    ∃! c, c ∈ C ∧ hammingDist x c ≤ R := by
  simpa [mem_hammingBall, hammingDist_comm] using (isPerfectCode_iff_existsUnique.mp hperf x)

/-- Every word in `Fin n → ZMod 2` lies at distance at most `R` from a unique codeword when
`coveringRadius C = R` and `hammingMinDist C = 2 * R + 1`. -/
theorem lem_Pradius {n R : ℕ} {C : Set (Fin n → ZMod 2)}
    (hcov : TauCeti.coveringRadius C = R) (hd : C.hammingMinDist = 2 * R + 1)
    (x : Fin n → ZMod 2) :
    ∃! c, c ∈ C ∧ hammingDist x c ≤ R := by
  exact lem_Pradius_of_isPerfectCode (isPerfectCode_of_coveringRadius_and_minDist hcov hd) x

/-- When `R + 1` divides `n + 1`, the fractional ceiling correction in Struik's bound vanishes. -/
theorem struik_ceil_sub_eq_zero_of_dvd {n R : ℕ} (hdvd : (R + 1) ∣ (n + 1)) :
    (Int.ceil ((n + 1 : ℚ) / (R + 1 : ℚ)) : ℚ) - (n + 1 : ℚ) / (R + 1 : ℚ) = 0 := by
  rcases hdvd with ⟨k, hk⟩
  have hR0 : (R + 1 : ℚ) ≠ 0 := by positivity
  have hdiv : (n + 1 : ℚ) / (R + 1 : ℚ) = ((k : ℤ) : ℚ) := by
    have hcast : (n + 1 : ℚ) = (R + 1 : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hcast, mul_div_cancel_left₀ _ hR0]; norm_cast
  rw [hdiv, Int.ceil_intCast, sub_self]

/-- For even `n ≥ 2` and radius `R = 1`, the Struik volume factor simplifies to `n`. -/
theorem struik_factor_even_radius_one {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.range 2, (n.choose i : ℚ)) -
      ((n.choose 1 : ℚ) / ((n / 2 : ℕ) : ℚ)) *
        ((Int.ceil ((n + 1 : ℚ) / 2) : ℚ) - (n + 1 : ℚ) / 2) = (n : ℚ) := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hdiv : (k + k) / 2 = k := by omega
  have hceil : Int.ceil (((k + k : ℕ) + 1 : ℚ) / 2) = (k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, hdiv]
  push_cast at hceil ⊢; rw [hceil]; push_cast; field_simp [hk0]; ring

/-! ### 4. Translation Invariance, Basic NP1CC Construction, and Model Hamming Codes -/

private theorem hammingDistInf_codeTranslate {ι : Type*} [Fintype ι]
    (x y : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    hammingDistInf y (codeTranslate x C) = hammingDistInf (x + y) C := by
  rw [hammingDistInf_def, hammingDistInf_def, codeTranslate_def, Set.image_image]
  congr 1; refine Set.image_congr' fun c ↦ ?_
  rw [← hammingDist_add_left_zmod2 x y (x + c), zmod2_add_cancel_left']

@[simp] theorem coveringRadius_codeTranslate {ι : Type*} [Fintype ι] (x : ι → ZMod 2)
    (C : Set (ι → ZMod 2)) :
    TauCeti.coveringRadius (codeTranslate x C) = TauCeti.coveringRadius C := by
  rw [coveringRadius_def, coveringRadius_def, codeTranslate_def]
  have hne : ((x + ·) '' C).Nonempty ↔ C.Nonempty := Set.image_nonempty
  split_ifs with h₁ h₂ h₂
  · congr 1; ext d; simp only [Set.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩; rw [← codeTranslate_def, hammingDistInf_codeTranslate]; exact ⟨x + y, rfl⟩
    · rintro ⟨z, rfl⟩; refine ⟨x + z, ?_⟩
      rw [← codeTranslate_def, hammingDistInf_codeTranslate, zmod2_add_cancel_left']
  · exact absurd (hne.mp h₁) h₂
  · exact absurd (hne.mpr h₂) h₁
  · rfl

private theorem isPerfectCode_codeTranslate_imp {ι : Type*} [Fintype ι] (x : ι → ZMod 2)
    {C : Set (ι → ZMod 2)} {t : ℕ} (h : IsPerfectCode C t) :
    IsPerfectCode (codeTranslate x C) t := by
  rw [isPerfectCode_iff_existsUnique] at h ⊢; intro y
  obtain ⟨c, ⟨hc, hyc⟩, huniq⟩ := h (x + y)
  refine ⟨x + c, ⟨by rwa [mem_codeTranslate, zmod2_add_cancel_left'], ?_⟩, ?_⟩
  · rw [mem_hammingBall] at hyc ⊢
    rwa [← hammingDist_add_left_zmod2 x (x + c) y, zmod2_add_cancel_left']
  · rintro z ⟨hz, hyz⟩
    rw [mem_codeTranslate] at hz; rw [mem_hammingBall] at hyz
    have hxz : x + z = c := huniq (x + z)
      ⟨hz, mem_hammingBall.mpr (by rwa [hammingDist_add_left_zmod2])⟩
    rw [← hxz, zmod2_add_cancel_left']

theorem isPerfectCode_codeTranslate {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} {t : ℕ} :
    TauCeti.IsPerfectCode (codeTranslate x C) t ↔ TauCeti.IsPerfectCode C t := by
  refine ⟨fun h ↦ ?_, isPerfectCode_codeTranslate_imp x⟩
  have h' := isPerfectCode_codeTranslate_imp x h
  rwa [codeTranslate_codeTranslate, zmod2_add_self', codeTranslate_zero] at h'

@[simp] theorem isNP1CC_codeTranslate {r : ℕ} {x : Fin (2 ^ r) → ZMod 2}
    {C : Set (Fin (2 ^ r) → ZMod 2)} :
    IsNP1CC r (codeTranslate x C) ↔ IsNP1CC r C := by
  rw [isNP1CC_def, isNP1CC_def, coveringRadius_codeTranslate, natCard_codeTranslate]

private theorem isENP1CC_codeTranslate_imp {r : ℕ} (x : Fin (2 ^ r + 1) → ZMod 2)
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} (h : IsENP1CC r C_star) :
    IsENP1CC r (codeTranslate x C_star) := by
  rw [isENP1CC_def] at h ⊢
  rcases h with ⟨C, hC, rfl | rfl⟩
  · refine ⟨codeTranslate (punctureLastWord x) C, isNP1CC_codeTranslate.mpr hC, ?_⟩
    rw [codeTranslate_evenExtendCode]
    by_cases hx : Even (hammingNorm x) <;> simp [hx]
  · let e : Fin (2 ^ r + 1) → ZMod 2 := Pi.single (M := fun _ ↦ ZMod 2) (Fin.last (2 ^ r)) 1
    rw [oddExtendCode_eq_codeTranslate_last, codeTranslate_codeTranslate]
    refine ⟨codeTranslate (punctureLastWord (x + e)) C, isNP1CC_codeTranslate.mpr hC, ?_⟩
    rw [codeTranslate_evenExtendCode]
    by_cases hx : Even (hammingNorm (x + e)) <;> simp [hx, e]

@[simp] theorem isENP1CC_codeTranslate {r : ℕ} {x : Fin (2 ^ r + 1) → ZMod 2}
    {C_star : Set (Fin (2 ^ r + 1) → ZMod 2)} :
    IsENP1CC r (codeTranslate x C_star) ↔ IsENP1CC r C_star := by
  refine ⟨fun h ↦ ?_, isENP1CC_codeTranslate_imp x⟩
  have h' := isENP1CC_codeTranslate_imp x h
  rwa [codeTranslate_codeTranslate, zmod2_add_self', codeTranslate_zero] at h'

@[simp] theorem areNP1CCPartners_codeTranslate {ι : Type*} [Fintype ι] {x c c' : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} :
    AreNP1CCPartners (codeTranslate x C) c c' ↔ AreNP1CCPartners C (x + c) (x + c') := by
  simp [areNP1CCPartners_def, mem_codeTranslate, hammingDist_add_left_zmod2]

@[simp] theorem isTypeANP1CC_codeTranslate {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} :
    IsTypeANP1CC (codeTranslate x C) ↔ IsTypeANP1CC C := by
  rw [isTypeANP1CC_def, isTypeANP1CC_def]
  refine ⟨fun h c c' hp ↦ ?_, fun h c c' hp ↦ ?_⟩
  · have h1 := h (c := x + c) (c' := x + c')
      (by simpa [areNP1CCPartners_codeTranslate, zmod2_add_cancel_left'] using hp)
    rwa [hammingDist_add_left_zmod2] at h1
  · have h1 := h (areNP1CCPartners_codeTranslate.mp hp)
    rwa [hammingDist_add_left_zmod2] at h1

@[simp] theorem isTypeBNP1CC_codeTranslate {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} :
    IsTypeBNP1CC (codeTranslate x C) ↔ IsTypeBNP1CC C := by
  rw [isTypeBNP1CC_def, isTypeBNP1CC_def]
  refine ⟨fun h c c' hp ↦ ?_, fun h c c' hp ↦ ?_⟩
  · have h1 := h (c := x + c) (c' := x + c')
      (by simpa [areNP1CCPartners_codeTranslate, zmod2_add_cancel_left'] using hp)
    rwa [hammingDist_add_left_zmod2] at h1
  · have h1 := h (areNP1CCPartners_codeTranslate.mp hp)
    rwa [hammingDist_add_left_zmod2] at h1

@[simp] theorem isTypeCNP1CC_codeTranslate {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    {C : Set (ι → ZMod 2)} :
    IsTypeCNP1CC (codeTranslate x C) ↔ IsTypeCNP1CC C := by
  simp [isTypeCNP1CC_def]

private theorem hammingDist_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x y : ι → ZMod 2) :
    hammingDist (x ∘ e.symm) (y ∘ e.symm) = hammingDist x y := by
  classical
  simp only [hammingDist]
  refine Finset.card_bij (fun j _ ↦ e.symm j) (fun j hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun i hi ↦ ⟨e i, by simpa using hi, by simp⟩)

private theorem hammingNorm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → ZMod 2) :
    hammingNorm (x ∘ e.symm) = hammingNorm x := by
  rw [← hammingDist_zero_right, ← hammingDist_zero_right]; exact hammingDist_comp_equiv e x 0

private theorem appendBitPow_injective (r : ℕ) (b : ZMod 2) :
    Function.Injective (fun c : Fin (2 ^ r - 1) → ZMod 2 ↦ appendBitPow r c b) := by
  intro c₁ c₂ h
  have h' : Fin.snoc (α := fun _ ↦ ZMod 2) c₁ b = Fin.snoc (α := fun _ ↦ ZMod 2) c₂ b := by
    ext j; simpa [appendBitPow_def] using congrFun h (finPredSuccEquiv r j)
  simpa using congrArg punctureLastWord h'

private theorem disjoint_appendBitPow_zero_one (r : ℕ)
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    Disjoint ((fun c ↦ appendBitPow r c 0) '' C₁) ((fun c ↦ appendBitPow r c 1) '' C₂) := by
  rw [Set.disjoint_left]; rintro _ ⟨c₁, -, rfl⟩ ⟨c₂, -, h⟩
  have hlast := congrFun h (finPredSuccEquiv r (Fin.last (2 ^ r - 1)))
  simp [appendBitPow_def] at hlast

private theorem natCard_perfectCode_one {r : ℕ} {P : Set (Fin (2 ^ r - 1) → ZMod 2)}
    (hP : IsPerfectCode P 1) :
    Nat.card P = 2 ^ (2 ^ r - r - 1) := by
  have hcard := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hP).2
  rw [ZMod.card, Fintype.card_fin, hammingBallVolume_two] at hcard
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hvol : ∑ i ∈ Finset.range (1 + 1), (2 ^ r - 1).choose i = 2 ^ r := by
    simp [Finset.sum_range_succ]; omega
  have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
  have hpow : 2 ^ (2 ^ r - 1) = 2 ^ (2 ^ r - r - 1) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  rw [hvol, hpow] at hcard
  exact Nat.mul_right_cancel (by positivity : 0 < 2 ^ r) hcard

/-- Concatenating `(c₁, 0)` for `c₁ ∈ C₁` with `(c₂, 1)` for `c₂ ∈ C₂` for two `1`-perfect codes
`C₁, C₂` of length `2 ^ r - 1` (`r ≥ 2`) produces an NP1CC of length `2 ^ r`. -/
theorem thm_simpConst {r : ℕ} (hr : 2 ≤ r) {C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)}
    (hC₁ : TauCeti.IsPerfectCode C₁ 1) (hC₂ : TauCeti.IsPerfectCode C₂ 1) :
    IsNP1CC r (simpConstNP1CC r C₁ C₂) := by
  rw [isNP1CC_def]
  have hdisj := disjoint_appendBitPow_zero_one r C₁ C₂
  have hcard : Nat.card (simpConstNP1CC r C₁ C₂) = 2 ^ (2 ^ r - r) := by
    rw [Nat.card_coe_set_eq, simpConstNP1CC_def,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective C₁ (appendBitPow_injective r 0),
      Set.ncard_image_of_injective C₂ (appendBitPow_injective r 1),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      natCard_perfectCode_one hC₁, natCard_perfectCode_one hC₂]
    have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
    have hexp : 2 ^ r - r = (2 ^ r - r - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ]
    omega
  have hne : (simpConstNP1CC r C₁ C₂).Nonempty := by
    obtain ⟨c₁, hc₁⟩ := hC₁.nonempty
    rw [simpConstNP1CC_def]; exact ⟨appendBitPow r c₁ 0, Or.inl ⟨c₁, hc₁, rfl⟩⟩
  have hcov_le : coveringRadius (simpConstNP1CC r C₁ C₂) ≤ 1 := by
    rw [coveringRadius_le_iff hne]; intro y
    let y' : Fin ((2 ^ r - 1) + 1) → ZMod 2 := y ∘ finPredSuccEquiv r
    let u : Fin (2 ^ r - 1) → ZMod 2 := Fin.init y'
    let b : ZMod 2 := y' (Fin.last (2 ^ r - 1))
    have hy : y = appendBitPow r u b := by
      ext j
      have hj : Fin.snoc (α := fun _ ↦ ZMod 2) u b ((finPredSuccEquiv r).symm j) =
          y' ((finPredSuccEquiv r).symm j) := by rw [Fin.snoc_init_self]
      have hj' : Fin.snoc (α := fun _ ↦ ZMod 2) u b ((finPredSuccEquiv r).symm j) = y j := by
        simpa [y'] using hj
      simpa [appendBitPow_def] using hj'.symm
    rcases zmod2_eq_zero_or_one' b with hb | hb
    · obtain ⟨c₁, hc₁, hu⟩ := (isPerfectCode_iff.mp hC₁).2 u
      refine ⟨appendBitPow r c₁ 0, by rw [simpConstNP1CC_def]; exact Or.inl ⟨c₁, hc₁, rfl⟩, ?_⟩
      rw [mem_hammingBall, hy, hb, appendBitPow_def, appendBitPow_def,
        hammingDist_comp_equiv, hammingDist_snoc]
      simpa [mem_hammingBall] using hu
    · obtain ⟨c₂, hc₂, hu⟩ := (isPerfectCode_iff.mp hC₂).2 u
      refine ⟨appendBitPow r c₂ 1, by rw [simpConstNP1CC_def]; exact Or.inr ⟨c₂, hc₂, rfl⟩, ?_⟩
      rw [mem_hammingBall, hy, hb, appendBitPow_def, appendBitPow_def,
        hammingDist_comp_equiv, hammingDist_snoc]
      simpa [mem_hammingBall] using hu
  have hcov_ne : coveringRadius (simpConstNP1CC r C₁ C₂) ≠ 0 := by
    intro h0; have hcov0 := sphere_covering_bound_binary hne h0.le; simp [hcard] at hcov0
    have hlt : 2 ^ (2 ^ r - r) < 2 ^ (2 ^ r) :=
      Nat.pow_lt_pow_right (by decide) (by have := @Nat.lt_two_pow_self r; omega)
    omega
  exact ⟨hr, by omega, hcard⟩

private theorem weightDistribution_simpConstNP1CC_aux {r : ℕ}
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) (i : ℕ) :
    (simpConstNP1CC r C₁ C₂).weightDistribution i =
      C₁.weightDistribution i +
        Nat.card {c : Fin (2 ^ r - 1) → ZMod 2 // c ∈ C₂ ∧ hammingNorm c + 1 = i} := by
  classical
  have hfin : (simpConstNP1CC r C₁ C₂).Finite := Set.toFinite _
  have h₁ : ((fun c ↦ appendBitPow r c 0) '' C₁).Finite := Set.toFinite _
  have h₂ : ((fun c ↦ appendBitPow r c 1) '' C₂).Finite := Set.toFinite _
  have hdisj := disjoint_appendBitPow_zero_one r C₁ C₂
  have hto : hfin.toFinset = h₁.toFinset ∪ h₂.toFinset := by ext x; simp [simpConstNP1CC_def]
  rw [Set.weightDistribution_eq_card_filter hfin, hto, Finset.filter_union,
    Finset.card_union_of_disjoint]
  · congr 1
    · rw [← Set.weightDistribution_eq_card_filter h₁,
        weightDistribution_image_of_injective C₁ (appendBitPow_injective r 0),
        Set.weightDistribution_def]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ and_congr_right fun _ ↦ ?_)
      simp [appendBitPow_def, hammingNorm_comp_equiv, hammingNorm_snoc]
    · rw [← Set.weightDistribution_eq_card_filter h₂,
        weightDistribution_image_of_injective C₂ (appendBitPow_injective r 1)]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ and_congr_right fun _ ↦ ?_)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [appendBitPow_def, hammingNorm_comp_equiv, hammingNorm_snoc, h10]
  · rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj
      (h₁.mem_toFinset.mp (Finset.mem_filter.mp hx₁).1)
      (h₂.mem_toFinset.mp (Finset.mem_filter.mp hx₂).1)

theorem weightDistribution_simpConstNP1CC_zero {r : ℕ}
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) :
    (simpConstNP1CC r C₁ C₂).weightDistribution 0 = C₁.weightDistribution 0 := by
  rw [weightDistribution_simpConstNP1CC_aux]
  have hempty : IsEmpty {c : Fin (2 ^ r - 1) → ZMod 2 // c ∈ C₂ ∧ hammingNorm c + 1 = 0} :=
    ⟨fun ⟨_, _, hc⟩ ↦ by omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), add_zero]

theorem weightDistribution_simpConstNP1CC_pos {r : ℕ}
    (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) {i : ℕ} (hi : 0 < i) :
    (simpConstNP1CC r C₁ C₂).weightDistribution i =
      C₁.weightDistribution i + C₂.weightDistribution (i - 1) := by
  rw [weightDistribution_simpConstNP1CC_aux, Set.weightDistribution_def C₂]; congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ by omega)

private noncomputable def nonzeroBitVecEquivFin (r : ℕ) :
    NonzeroBitVec r ≃ Fin (2 ^ r - 1) :=
  (Fintype.equivFin (NonzeroBitVec r)).trans (finCongr (card_nonzeroBitVec r))

/-- Explicit zeroed `1`-perfect binary Hamming code in `Fin (2 ^ r - 1) → ZMod 2`, obtained by
reindexing `TauCeti.binaryHammingCode r`. -/
noncomputable def modelZeroedPerfectCode (r : ℕ) : Set (Fin (2 ^ r - 1) → ZMod 2) :=
  (fun x ↦ x ∘ ((Fintype.equivFin (NonzeroBitVec r)).trans
    (finCongr (card_nonzeroBitVec r))).symm) ''
    (binaryHammingCode r : Set (NonzeroBitVec r → ZMod 2))

theorem modelZeroedPerfectCode_def (r : ℕ) :
    modelZeroedPerfectCode r =
      (fun x ↦ x ∘ ((Fintype.equivFin (NonzeroBitVec r)).trans
        (finCongr (card_nonzeroBitVec r))).symm) ''
        (binaryHammingCode r : Set (NonzeroBitVec r → ZMod 2)) := by rfl

private theorem isPerfectCode_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {C : Set (ι → ZMod 2)} {t : ℕ} (hC : IsPerfectCode C t) :
    IsPerfectCode ((fun x ↦ x ∘ e.symm) '' C) t := by
  rw [isPerfectCode_iff_existsUnique] at hC ⊢; intro y
  obtain ⟨c, ⟨hc, hyc⟩, huniq⟩ := hC (y ∘ e)
  have hy : y = (y ∘ e) ∘ e.symm := by ext j; simp
  refine ⟨c ∘ e.symm, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_hammingBall] at hyc ⊢
    conv_lhs => rw [hy]
    rwa [hammingDist_comp_equiv]
  · rintro z ⟨⟨c', hc', rfl⟩, hyz⟩; rw [mem_hammingBall] at hyz
    have hdist : hammingDist c' (y ∘ e) ≤ t := by
      conv at hyz => arg 1; arg 2; rw [hy]
      rwa [hammingDist_comp_equiv] at hyz
    rw [huniq c' ⟨hc', mem_hammingBall.mpr hdist⟩]

theorem isPerfectCode_modelZeroedPerfectCode (r : ℕ) :
    TauCeti.IsPerfectCode (modelZeroedPerfectCode r) 1 := by
  rw [modelZeroedPerfectCode_def]
  exact isPerfectCode_reindex (nonzeroBitVecEquivFin r) (isPerfectCode_binaryHammingCode r)

theorem isZeroedCode_modelZeroedPerfectCode (r : ℕ) :
    IsZeroedCode (modelZeroedPerfectCode r) := by
  rw [isZeroedCode_iff, modelZeroedPerfectCode_def]
  exact ⟨0, (binaryHammingCode r).zero_mem, rfl⟩

/-- For `r ≥ 2`, the all-ones word belongs to `modelZeroedPerfectCode r`. -/
theorem allOnesWord_mem_modelZeroedPerfectCode {r : ℕ} (hr : 2 ≤ r) :
    allOnesWord (Fin (2 ^ r - 1)) ∈ modelZeroedPerfectCode r := by
  rw [modelZeroedPerfectCode_def]
  refine ⟨allOnesWord (NonzeroBitVec r), ?_, by ext j; simp [allOnesWord_apply]⟩
  rw [SetLike.mem_coe, mem_binaryHammingCode_iff]
  have hsum_all : (∑ u : Fin r → ZMod 2, u) = 0 := by
    ext i; rw [Finset.sum_apply]
    let e : (Fin r → ZMod 2) ≃ ZMod 2 × ({k : Fin r // k ≠ i} → ZMod 2) :=
      Equiv.piSplitAt i (fun _ ↦ ZMod 2)
    rw [← Equiv.sum_comp e.symm]
    have happly : ∀ p : ZMod 2 × ({k : Fin r // k ≠ i} → ZMod 2), (e.symm p) i = p.1 :=
      fun p ↦ by simp [e]
    simp_rw [happly]; rw [Fintype.sum_prod_type]; simp only [Finset.sum_const, Finset.card_univ]
    have hcard_compl : Fintype.card {k : Fin r // k ≠ i} = r - 1 := by
      simp [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_fun : Fintype.card ({k : Fin r // k ≠ i} → ZMod 2) = 2 ^ (r - 1) := by
      simp [ZMod.card, hcard_compl]
    rw [hcard_fun]
    have hev : Even (2 ^ (r - 1)) := (Nat.even_pow' (by omega)).mpr ⟨1, rfl⟩
    simp [nsmul_eq_mul, ZMod.natCast_eq_zero_iff_even.mpr hev]
  have hsum_opt : (∑ o : Option (NonzeroBitVec r), optionNonzeroBitVecEquiv r o) = 0 := by
    rw [← hsum_all]; exact Fintype.sum_equiv (optionNonzeroBitVecEquiv r) _ _ fun _ ↦ rfl
  rw [Fintype.sum_option, optionNonzeroBitVecEquiv_none, zero_add] at hsum_opt
  simpa [allOnesWord_apply, optionNonzeroBitVecEquiv_some] using hsum_opt

/-- Explicit non-zeroed `1`-perfect code in `Fin (2 ^ r - 1) → ZMod 2` for `r ≥ 1`, obtained by
translating `modelZeroedPerfectCode r` by a weight-`1` word (and `∅` at `r = 0`). -/
noncomputable def modelNonzeroedPerfectCode (r : ℕ) : Set (Fin (2 ^ r - 1) → ZMod 2) :=
  if hr : 1 ≤ r then
    codeTranslate
      (Pi.single (M := fun _ ↦ ZMod 2)
        ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1)
      (modelZeroedPerfectCode r)
  else ∅

theorem modelNonzeroedPerfectCode_def (r : ℕ) :
    modelNonzeroedPerfectCode r =
      if hr : 1 ≤ r then
        codeTranslate
          (Pi.single (M := fun _ ↦ ZMod 2)
            ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1)
          (modelZeroedPerfectCode r)
      else ∅ := by rfl

theorem modelNonzeroedPerfectCode_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    modelNonzeroedPerfectCode r =
      codeTranslate
        (Pi.single (M := fun _ ↦ ZMod 2)
          ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩ 1)
        (modelZeroedPerfectCode r) := by
  rw [modelNonzeroedPerfectCode_def]; split_ifs; rfl

theorem isPerfectCode_modelNonzeroedPerfectCode {r : ℕ} (hr : 1 ≤ r) :
    TauCeti.IsPerfectCode (modelNonzeroedPerfectCode r) 1 := by
  rw [modelNonzeroedPerfectCode_of_one_le hr, isPerfectCode_codeTranslate]
  exact isPerfectCode_modelZeroedPerfectCode r

theorem not_isZeroedCode_modelNonzeroedPerfectCode (r : ℕ) :
    ¬IsZeroedCode (modelNonzeroedPerfectCode r) := by
  rw [modelNonzeroedPerfectCode_def]; split_ifs with hr
  · rw [isZeroedCode_codeTranslate, modelZeroedPerfectCode_def]; rintro ⟨x, hx, hxe⟩
    let i₀ : Fin (2 ^ r - 1) := ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))⟩
    have hnorm_x : hammingNorm x = 1 := by
      have h := congrArg hammingNorm hxe; dsimp only at h
      rwa [hammingNorm_comp_equiv, hammingNorm_pi_single_one i₀] at h
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hnorm_x; omega
    have h3 := three_le_hammingNorm_of_mem_binaryHammingCode hx hx0; omega
  · simp [isZeroedCode_iff]

end Papers.arxiv_2605_12148
