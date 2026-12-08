module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS
import Mathlib.Data.Finset.Powerset

/-!
# The Single-Module Partial Boolean Algebra `V₃₆`
Formalizes Appendix B (`app:single-module`, `prop:single-module-count`, `thm:single-module-pba`)
of `arXiv:2608.09262v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Alphabet `ModuleLetter` (`8`), sides `ModuleSide` (`4`), `ModuleWord` (`49`), and `Cong0`.
- `V36` (`36` vertices): profile `1 + 8 + 18 + 8 + 1`, `{S1, S2} ≈₀ {T3, T4}`,
  `{T1, T2} ≈₀ {S3, S4}`.
- Side blocks `moduleSideBlock`, `v36PBA`, maximal components, `8` atoms, `IsNDimPBA V36 4`.
-/

public section
namespace Papers.arxiv_2608_09262
open PropositionalLogic PartialBooleanAlgebra

/-! ### 1. Single-Module Alphabet, Sides, and Bitmasks -/
/-- The eight letters `S₁, S₂, S₃, S₄, T₁, T₂, T₃, T₄` of a single module. -/
inductive ModuleLetter : Type | S1 | S2 | S3 | S4 | T1 | T2 | T3 | T4
  deriving DecidableEq, Repr
private def allLettersList : List ModuleLetter := [.S1, .S2, .S3, .S4, .T1, .T2, .T3, .T4]
private def letterToFin : ModuleLetter → Fin 8
  | .S1 => 0 | .S2 => 1 | .S3 => 2 | .S4 => 3 | .T1 => 4 | .T2 => 5 | .T3 => 6 | .T4 => 7
private def finToLetter (i : Fin 8) : ModuleLetter := allLettersList[i.1]'(by decide +revert)
/-- Canonical equivalence between `ModuleLetter` and `Fin 8`. -/
def ModuleLetter.finEquiv : ModuleLetter ≃ Fin 8 :=
  ⟨letterToFin, finToLetter, fun a ↦ by cases a <;> rfl, fun i ↦ by revert i; decide⟩
instance instFintypeModuleLetter : Fintype ModuleLetter :=
  Fintype.ofEquiv (Fin 8) ModuleLetter.finEquiv.symm
/-- There are `8` letters in a single module. -/
theorem moduleLetter_card : Fintype.card ModuleLetter = 8 :=
  (Fintype.card_congr ModuleLetter.finEquiv).trans (Fintype.card_fin 8)

/-- The four sides `l, r, k₁, k₂` of a single module. -/
inductive ModuleSide : Type | l | r | k1 | k2 deriving DecidableEq, Repr
private def allSidesList : List ModuleSide := [.l, .r, .k1, .k2]
private theorem mem_allSidesList (s : ModuleSide) : s ∈ allSidesList := by cases s <;> decide
private def sideToFin : ModuleSide → Fin 4 | .l => 0 | .r => 1 | .k1 => 2 | .k2 => 3
private def finToSide (i : Fin 4) : ModuleSide := allSidesList[i.1]'(by decide +revert)
/-- Canonical equivalence between `ModuleSide` and `Fin 4`. -/
def ModuleSide.finEquiv : ModuleSide ≃ Fin 4 :=
  ⟨sideToFin, finToSide, fun s ↦ by cases s <;> rfl, fun i ↦ by revert i; decide⟩
instance instFintypeModuleSide : Fintype ModuleSide := Fintype.ofEquiv _ ModuleSide.finEquiv.symm
/-- There are `4` sides in a single module. -/
theorem moduleSide_card : Fintype.card ModuleSide = 4 :=
  (Fintype.card_congr ModuleSide.finEquiv).trans (Fintype.card_fin 4)

/-- The four-letter subset of `ModuleLetter` associated with each side `s : ModuleSide`. -/
@[expose] def moduleSideSet : ModuleSide → Finset ModuleLetter
  | .l => {.S1, .S2, .S3, .S4} | .r => {.T1, .T2, .T3, .T4}
  | .k1 => {.S1, .S2, .T1, .T2} | .k2 => {.S3, .S4, .T3, .T4}
theorem moduleSideSet_def : moduleSideSet = fun s : ModuleSide ↦ match s with
    | .l => {.S1, .S2, .S3, .S4} | .r => {.T1, .T2, .T3, .T4}
    | .k1 => {.S1, .S2, .T1, .T2} | .k2 => {.S3, .S4, .T3, .T4} := rfl
@[simp] theorem moduleSideSet_l : moduleSideSet .l = {.S1, .S2, .S3, .S4} := rfl
@[simp] theorem moduleSideSet_r : moduleSideSet .r = {.T1, .T2, .T3, .T4} := rfl
@[simp] theorem moduleSideSet_k1 : moduleSideSet .k1 = {.S1, .S2, .T1, .T2} := rfl
@[simp] theorem moduleSideSet_k2 : moduleSideSet .k2 = {.S3, .S4, .T3, .T4} := rfl
/-- Every side of a single module has cardinality `4`. -/
theorem moduleSideSet_card (s : ModuleSide) : (moduleSideSet s).card = 4 := by cases s <;> decide
/-- Each letter of a single module lies on exactly `2` sides. -/
theorem card_sides_containing_letter (a : ModuleLetter) :
    (Finset.univ.filter fun s : ModuleSide ↦ a ∈ moduleSideSet s).card = 2 := by
  cases a <;> decide
private def foldBits {α : Type*} (idx : α → ℕ) (p : α → Bool) : List α → ℕ
  | [] => 0 | a :: t => if p a then foldBits idx p t ||| (1 <<< idx a) else foldBits idx p t
private def letterMask (w : Finset ModuleLetter) : ℕ :=
  foldBits (fun a ↦ (letterToFin a).1) (fun a ↦ decide (a ∈ w)) allLettersList
private def maskLetters (m : ℕ) : Finset ModuleLetter :=
  Finset.univ.filter fun a : ModuleLetter ↦ m.testBit (letterToFin a).1
private def maskCard (m : ℕ) : ℕ := (List.range 8).countP (m.testBit ·)
private def sideMask : ModuleSide → ℕ | .l => 15 | .r => 240 | .k1 => 51 | .k2 => 204
private theorem foldBits_testBit {α : Type*} (idx : α → ℕ) (p : α → Bool) (l : List α)
    (i : ℕ) : (foldBits idx p l).testBit i = l.any fun a ↦ p a && decide (idx a = i) := by
  induction l with
  | nil => simp [foldBits]
  | cons a t ih => simp only [foldBits, List.any_cons]; cases p a <;>
      simp [ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm, Bool.or_comm]
private theorem foldBits_lt {α : Type*} (idx : α → ℕ) (hidx : ∀ a, idx a < 8) (p : α → Bool) :
    ∀ l : List α, foldBits idx p l < 256
  | [] => by simp [foldBits]
  | a :: t => by
    have ih := foldBits_lt idx hidx p t; simp only [foldBits]; split_ifs
    exacts [Nat.or_lt_two_pow ih (Nat.one_shiftLeft _ ▸
      Nat.pow_lt_pow_right (by decide : 1 < 2) (hidx a)), ih]
private theorem letterMask_lt (w : Finset ModuleLetter) : letterMask w < 256 :=
  foldBits_lt _ (fun a ↦ (letterToFin a).2) _ _
private theorem letterMask_testBit (w : Finset ModuleLetter) (a : ModuleLetter) :
    (letterMask w).testBit (letterToFin a).1 = decide (a ∈ w) := by
  rw [letterMask, foldBits_testBit, Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨b, _, hbw, hba⟩ ↦ by rwa [← ModuleLetter.finEquiv.injective (Fin.ext hba)],
    fun ha ↦ ⟨a, by cases a <;> decide, ha, rfl⟩⟩
private theorem eq_of_testBit_lt256 {m₁ m₂ : ℕ} (h1 : m₁ < 256) (h2 : m₂ < 256)
    (h : ∀ a : ModuleLetter, m₁.testBit (letterToFin a).1 = m₂.testBit (letterToFin a).1) :
    m₁ = m₂ := Nat.eq_of_testBit_eq fun i ↦ by
  by_cases hi : i < 8
  · rw [← show (letterToFin (finToLetter ⟨i, hi⟩)).1 = i from
      congrArg Fin.val (ModuleLetter.finEquiv.right_inv ⟨i, hi⟩)]; exact h _
  · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (h1.trans_le hp), Nat.testBit_lt_two_pow (h2.trans_le hp)]
private theorem letterMask_injective : Function.Injective letterMask := fun _ _ h ↦
  Finset.ext fun a ↦ by simpa [letterMask_testBit] using congrArg (·.testBit (letterToFin a).1) h
private theorem letterMask_inter (u v : Finset ModuleLetter) :
    letterMask (u ∩ v) = letterMask u &&& letterMask v :=
  eq_of_testBit_lt256 (letterMask_lt _) (Nat.and_lt_two_pow (letterMask u) (n := 8)
    (letterMask_lt v)) fun a ↦ by simp [letterMask_testBit, Nat.testBit_and]
private theorem letterMask_sdiff {u v : Finset ModuleLetter} (huv : u ⊆ v) :
    letterMask (v \ u) = letterMask v ^^^ letterMask u :=
  eq_of_testBit_lt256 (letterMask_lt _) (Nat.xor_lt_two_pow (n := 8)
    (letterMask_lt v) (letterMask_lt u)) fun a ↦ by by_cases a ∈ u <;> by_cases a ∈ v <;>
      simp_all [letterMask_testBit, Nat.testBit_xor, Finset.subset_iff]
private theorem letterMask_subset_iff (u v : Finset ModuleLetter) :
    u ⊆ v ↔ (letterMask u &&& letterMask v) = letterMask u := by
  rw [← Finset.inter_eq_left, ← letterMask_inter]; exact letterMask_injective.eq_iff.symm
private theorem maskLetters_letterMask (w : Finset ModuleLetter) :
    maskLetters (letterMask w) = w := by ext a; simp [maskLetters, letterMask_testBit]
private theorem letterMask_maskLetters {m : ℕ} (hm : m < 256) :
    letterMask (maskLetters m) = m :=
  eq_of_testBit_lt256 (letterMask_lt _) hm fun a ↦ by simp [letterMask_testBit, maskLetters]
private theorem maskCard_eq_card (w : Finset ModuleLetter) :
    maskCard (letterMask w) = w.card := by
  rw [maskCard, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i hi ↦ finToLetter ⟨i,
      List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Fin.val (ModuleLetter.finEquiv.symm.injective h)) fun a ha ↦
    ⟨(letterToFin a).1, by simp [List.mem_toFinset, List.mem_range, (letterToFin a).2,
      letterMask_testBit, ha], ModuleLetter.finEquiv.left_inv a⟩
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
  have hrt : (letterToFin (finToLetter ⟨i, hi.1⟩)).1 = i :=
    congrArg Fin.val (ModuleLetter.finEquiv.right_inv ⟨i, hi.1⟩)
  have ht := hi.2; rw [← hrt, letterMask_testBit, decide_eq_true_eq] at ht; exact ht
private theorem letterMask_sideSet (s : ModuleSide) :
    letterMask (moduleSideSet s) = sideMask s := by cases s <;> decide

/-! ### 2. Words, Congruence `≈₀`, and Word Count (`49` words) -/
/-- The set of all words in a single module: subsets of `ModuleLetter` contained in some side. -/
@[expose, reducible] def ModuleWord : Type :=
  {w : Finset ModuleLetter // ∃ s : ModuleSide, w ⊆ moduleSideSet s}
instance instDecidableEqModuleWord : DecidableEq ModuleWord := Subtype.instDecidableEq
private def wordsMaskList : List ℕ :=
  (List.range 256).filter fun m ↦ allSidesList.any fun s ↦ (m &&& sideMask s) == m
private theorem wordsMaskList_nodup : wordsMaskList.Nodup := List.nodup_range.filter _
private theorem wordsMaskList_lt {m : ℕ} (hm : m ∈ wordsMaskList) : m < 256 :=
  List.mem_range.mp (List.mem_filter.mp hm).1
private theorem mem_wordsMaskList_iff (w : Finset ModuleLetter) :
    letterMask w ∈ wordsMaskList ↔ ∃ s : ModuleSide, w ⊆ moduleSideSet s := by
  simp only [wordsMaskList, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, s, _, hs⟩ ↦
      ⟨s, (letterMask_subset_iff w _).mpr ((letterMask_sideSet s).symm ▸ hs)⟩,
    fun ⟨s, hs⟩ ↦ ⟨letterMask_lt w, s, mem_allSidesList s,
      (letterMask_sideSet s).symm ▸ (letterMask_subset_iff w _).mp hs⟩⟩
private theorem maskLetters_mem_word {m : ℕ} (hm : m ∈ wordsMaskList) :
    ∃ s : ModuleSide, maskLetters m ⊆ moduleSideSet s :=
  (mem_wordsMaskList_iff _).mp ((letterMask_maskLetters (wordsMaskList_lt hm)).symm ▸ hm)
private theorem wordsList_nodup : (wordsMaskList.map maskLetters).Nodup :=
  (List.nodup_map_iff_inj_on wordsMaskList_nodup).mpr fun _ h1 _ h2 h ↦ by
    simpa [letterMask_maskLetters (wordsMaskList_lt h1),
      letterMask_maskLetters (wordsMaskList_lt h2)] using congrArg letterMask h
/-- Explicit `Finset` of all `49` words in a single module. -/
def moduleWordsFinset : Finset (Finset ModuleLetter) :=
  ⟨Multiset.ofList (wordsMaskList.map maskLetters), Multiset.coe_nodup.mpr wordsList_nodup⟩
@[simp] theorem mem_moduleWordsFinset_iff (w : Finset ModuleLetter) :
    w ∈ moduleWordsFinset ↔ ∃ s : ModuleSide, w ⊆ moduleSideSet s := by
  change w ∈ wordsMaskList.map maskLetters ↔ _; rw [List.mem_map]
  exact ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ maskLetters_mem_word hm,
    fun hw ↦ ⟨letterMask w, (mem_wordsMaskList_iff w).mpr hw, maskLetters_letterMask w⟩⟩
instance instDecidablePredModuleWord :
    DecidablePred (fun w : Finset ModuleLetter ↦ ∃ s : ModuleSide, w ⊆ moduleSideSet s) :=
  fun w ↦ decidable_of_iff (w ∈ moduleWordsFinset) (mem_moduleWordsFinset_iff w)
instance instFintypeModuleWord : Fintype ModuleWord :=
  Fintype.subtype moduleWordsFinset (fun w ↦ mem_moduleWordsFinset_iff w)
/-- There are exactly `49` distinct words in a single module. -/
theorem moduleWord_card : Fintype.card ModuleWord = 49 := by
  have he : ModuleWord ≃ moduleWordsFinset :=
    ⟨fun w ↦ ⟨w.1, (mem_moduleWordsFinset_iff w.1).mpr w.2⟩,
     fun w ↦ ⟨w.1, (mem_moduleWordsFinset_iff w.1).mp w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr he, Fintype.card_coe]
  exact (by decide : (wordsMaskList.map maskLetters).length = 49)
private theorem filter_card_eq_list {α : Type*} [Fintype α] {l : List ℕ} (hl : l.Nodup)
    (f : α → ℕ) (hf : Function.Injective f) (g : ∀ k ∈ l, {a : α // f a = k})
    (hmem : ∀ a : α, f a ∈ l) {p : α → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ a : α, p a ↔ q (f a) = true) : (Finset.univ.filter p).card = (l.filter q).length := by
  rw [← List.toFinset_card_of_nodup (hl.filter q)]
  refine Finset.card_bij (fun a _ ↦ f a) (fun a ha ↦ List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hmem a, (hq a).mp (Finset.mem_filter.mp ha).2⟩))
    (fun _ _ _ _ h ↦ hf h) fun k hk ↦
      let ⟨hkl, hqk⟩ := List.mem_filter.mp (List.mem_toFinset.mp hk)
      ⟨(g k hkl).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hq _).mpr ((g k hkl).2.symm ▸ hqk)⟩, (g k hkl).2⟩
private theorem word_filter_card_list {p : ModuleWord → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ w : ModuleWord, p w ↔ q (letterMask w.1) = true) :
    (Finset.univ.filter p).card = (wordsMaskList.filter q).length :=
  filter_card_eq_list wordsMaskList_nodup (fun w : ModuleWord ↦ letterMask w.1)
    (fun _ _ h ↦ Subtype.ext (letterMask_injective h))
    (fun m hm ↦ ⟨⟨maskLetters m, maskLetters_mem_word hm⟩,
      letterMask_maskLetters (wordsMaskList_lt hm)⟩)
    (fun w ↦ (mem_wordsMaskList_iff w.1).mpr w.2) q hq
/-- Word count breakdown by size: `1, 8, 20, 16, 4` (`1 + 8 + 20 + 16 + 4 = 49`). -/
theorem moduleWord_size_profile :
    (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = 0).card = 1 ∧
    (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = 1).card = 8 ∧
    (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = 2).card = 20 ∧
    (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = 3).card = 16 ∧
    (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = 4).card = 4 := by
  have h (s : ℕ) : (Finset.univ.filter fun w : ModuleWord ↦ w.1.card = s).card =
      (wordsMaskList.filter (maskCard · == s)).length :=
    word_filter_card_list (maskCard · == s) fun w ↦ by simp [maskCard_eq_card]
  simp only [h]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- The empty word `∅` as a `ModuleWord`. -/
@[expose] def emptyModuleWord : ModuleWord := ⟨∅, .l, Finset.empty_subset _⟩
/-- The full four-letter word `moduleSideSet s` as a `ModuleWord`. -/
@[expose] def fullModuleWord (s : ModuleSide) : ModuleWord :=
  ⟨moduleSideSet s, s, Finset.Subset.rfl⟩
/-- The singleton word `{a}` as a `ModuleWord`. -/
@[expose] def singletonModuleWord (a : ModuleLetter) : ModuleWord :=
  ⟨{a}, by cases a <;> first | exact ⟨.l, by decide⟩ | exact ⟨.r, by decide⟩⟩
@[simp] theorem emptyModuleWord_val : emptyModuleWord.1 = ∅ := rfl
@[simp] theorem fullModuleWord_val (s : ModuleSide) :
    (fullModuleWord s).1 = moduleSideSet s := rfl
@[simp] theorem singletonModuleWord_val (a : ModuleLetter) :
    (singletonModuleWord a).1 = {a} := rfl
/-- Complement `wˢ = moduleSideSet s \ w` of a word `w` on side `s`. -/
@[expose, reducible] def moduleSideCompl (s : ModuleSide) (w : Finset ModuleLetter) :
    Finset ModuleLetter := moduleSideSet s \ w
theorem moduleSideCompl_def (s : ModuleSide) (w : Finset ModuleLetter) :
    moduleSideCompl s w = moduleSideSet s \ w := rfl
/-- Word congruence `u ≈₀ v` in a single module: `u` and `v` have equal complements on some
sides containing them (`uˣ = vʸ`). -/
@[expose] def Cong0 (u v : ModuleWord) : Prop :=
  ∃ s t : ModuleSide, u.1 ⊆ moduleSideSet s ∧ v.1 ⊆ moduleSideSet t ∧
    moduleSideCompl s u.1 = moduleSideCompl t v.1
theorem cong0_def (u v : ModuleWord) :
    Cong0 u v = ∃ s t : ModuleSide, u.1 ⊆ moduleSideSet s ∧ v.1 ⊆ moduleSideSet t ∧
      moduleSideCompl s u.1 = moduleSideCompl t v.1 := rfl
theorem cong0_iff (u v : ModuleWord) :
    Cong0 u v ↔ ∃ s t : ModuleSide, u.1 ⊆ moduleSideSet s ∧ v.1 ⊆ moduleSideSet t ∧
      moduleSideSet s \ u.1 = moduleSideSet t \ v.1 := Iff.rfl
private def canonPairMask (m : ℕ) : ℕ := if m = 192 then 3 else if m = 12 then 48 else m
private def firstSideMask (m : ℕ) : ModuleSide :=
  (allSidesList.find? fun s ↦ (m &&& sideMask s) == m).getD .l
private def wordKeyNat (m : ℕ) : ℕ :=
  let c := maskCard m
  if c = 0 then 0 else if c = 1 then 256 + m else if c = 2 then 512 + canonPairMask m
  else if c = 3 then 768 + (sideMask (firstSideMask m) ^^^ m) else 1024
private def sideSubMasks (s : ModuleSide) : List ℕ :=
  wordsMaskList.filter fun m ↦ (m &&& sideMask s) == m
private theorem sideSubMasks_nodup (s : ModuleSide) : (sideSubMasks s).Nodup :=
  wordsMaskList_nodup.filter _
private theorem mem_sideSubMasks_iff {s : ModuleSide} {w : Finset ModuleLetter} :
    letterMask w ∈ sideSubMasks s ↔ w ⊆ moduleSideSet s := by
  simp only [sideSubMasks, List.mem_filter, beq_iff_eq, mem_wordsMaskList_iff]
  exact ⟨fun ⟨_, h⟩ ↦ (letterMask_subset_iff w _).mpr ((letterMask_sideSet s).symm ▸ h),
    fun hw ↦ ⟨⟨s, hw⟩, (letterMask_sideSet s).symm ▸ (letterMask_subset_iff w _).mp hw⟩⟩
private theorem check_cong0_fwd :
    (allSidesList.all fun x ↦ allSidesList.all fun y ↦
      (sideSubMasks x).all fun m₁ ↦ (sideSubMasks y).all fun m₂ ↦
        !((sideMask x ^^^ m₁) == (sideMask y ^^^ m₂)) ||
          (wordKeyNat m₁ == wordKeyNat m₂)) = true := by decide
private theorem check_cong0_bwd :
    (wordsMaskList.all fun m₁ ↦ wordsMaskList.all fun m₂ ↦ !(wordKeyNat m₁ == wordKeyNat m₂) ||
      (allSidesList.any fun s ↦ ((m₁ &&& sideMask s) == m₁) &&
        allSidesList.any fun t ↦ ((m₂ &&& sideMask t) == m₂) &&
          ((sideMask s ^^^ m₁) == (sideMask t ^^^ m₂)))) = true := by decide
private theorem cong0_iff_wordKey (u v : ModuleWord) :
    Cong0 u v ↔ wordKeyNat (letterMask u.1) = wordKeyNat (letterMask v.1) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      check_cong0_fwd _ (mem_allSidesList s)) _ (mem_allSidesList t))
      _ (mem_sideSubMasks_iff.mpr hs)) _ (mem_sideSubMasks_iff.mpr ht)
    simpa [← letterMask_sideSet s, ← letterMask_sideSet t, ← letterMask_sdiff hs,
      ← letterMask_sdiff ht, congrArg letterMask hst] using hc
  · intro hk
    have hc := List.all_eq_true.mp (List.all_eq_true.mp check_cong0_bwd
      _ ((mem_wordsMaskList_iff u.1).mpr u.2)) _ ((mem_wordsMaskList_iff v.1).mpr v.2)
    simp only [hk, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨s, _, hs, t, _, ht, hdiff⟩
    have hus : u.1 ⊆ moduleSideSet s := by rwa [letterMask_subset_iff, letterMask_sideSet]
    have hvt : v.1 ⊆ moduleSideSet t := by rwa [letterMask_subset_iff, letterMask_sideSet]
    refine ⟨s, t, hus, hvt, letterMask_injective ?_⟩
    rw [moduleSideCompl_def, moduleSideCompl_def, letterMask_sdiff hus, letterMask_sdiff hvt,
      letterMask_sideSet, letterMask_sideSet, hdiff]
/-- Decidability of word congruence `Cong0`. -/
def decCong0 (u v : ModuleWord) : Decidable (Cong0 u v) :=
  decidable_of_iff (wordKeyNat (letterMask u.1) = wordKeyNat (letterMask v.1))
    (cong0_iff_wordKey u v).symm
instance instDecidableRelCong0 : DecidableRel Cong0 := decCong0


/-! ### 3. Quotient `V₃₆`, Exact Count, and Class Profile (`prop:single-module-count`) -/
private theorem cong0_of_eq (u : ModuleWord) : Cong0 u u :=
  let ⟨s, hs⟩ := u.2; ⟨s, s, hs, hs, rfl⟩
private theorem cong0_symm_aux {u v : ModuleWord} (h : Cong0 u v) : Cong0 v u :=
  let ⟨s, t, hs, ht, hst⟩ := h; ⟨t, s, ht, hs, hst.symm⟩
/-- Word congruence `≈₀` is an equivalence relation on `ModuleWord`. -/
theorem cong0Equivalence : Equivalence Cong0 where
  refl := cong0_of_eq; symm := cong0_symm_aux
  trans {u v w} huv hvw := by rw [cong0_iff_wordKey] at huv hvw ⊢; exact huv.trans hvw
/-- Setoid on `ModuleWord` induced by word congruence `≈₀`. -/
@[expose] def cong0Setoid : Setoid ModuleWord := ⟨Cong0, cong0Equivalence⟩
instance instSetoidModuleWord : Setoid ModuleWord := cong0Setoid
/-- The `36`-vertex single-module quotient `𝒱₃₆ = ModuleWord / ≈₀`. -/
@[expose, reducible] def V36 : Type := Quotient cong0Setoid
theorem v36_mk_eq_iff {u v : ModuleWord} : (⟦u⟧ : V36) = ⟦v⟧ ↔ Cong0 u v := Quotient.eq
private def validKeyNats : List ℕ := (wordsMaskList.map wordKeyNat).dedup
private theorem validKeyNats_length : validKeyNats.length = 36 := by decide
private theorem validKeyNats_nodup : validKeyNats.Nodup := List.nodup_dedup _
private def keyRepMask (k : ℕ) : ℕ := (wordsMaskList.find? fun m ↦ wordKeyNat m == k).getD 0
private def keyRepWord (k : ℕ) : ModuleWord :=
  if h : keyRepMask k ∈ wordsMaskList then ⟨maskLetters (keyRepMask k), maskLetters_mem_word h⟩
  else emptyModuleWord
private def v36KeyNat : V36 → ℕ := Quotient.lift (fun w ↦ wordKeyNat (letterMask w.1))
  fun _ _ h ↦ (cong0_iff_wordKey _ _).mp h
private theorem v36KeyNat_mk (w : ModuleWord) : v36KeyNat ⟦w⟧ = wordKeyNat (letterMask w.1) := rfl
private theorem v36KeyNat_injective : Function.Injective v36KeyNat := fun u v h ↦
  Quotient.inductionOn₂ u v (fun _ _ h ↦ Quotient.sound ((cong0_iff_wordKey _ _).mpr h)) h
private theorem mem_validKeyNats_iff (k : ℕ) : k ∈ validKeyNats ↔ ∃ v : V36, v36KeyNat v = k := by
  simp only [validKeyNats, List.mem_dedup, List.mem_map]
  refine ⟨fun ⟨m, hm, hmk⟩ ↦ ⟨⟦⟨maskLetters m, maskLetters_mem_word hm⟩⟧,
    by rw [v36KeyNat_mk, letterMask_maskLetters (wordsMaskList_lt hm), hmk]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  induction v using Quotient.ind with | _ w =>
    exact ⟨letterMask w.1, (mem_wordsMaskList_iff w.1).mpr w.2, hv⟩
private theorem v36KeyNat_keyRepWord {k : ℕ} (hk : k ∈ validKeyNats) :
    v36KeyNat ⟦keyRepWord k⟧ = k := by
  obtain ⟨m, hm, hmk⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
  cases hf : wordsMaskList.find? (fun x ↦ wordKeyNat x == k) with
  | none => exact absurd (beq_iff_eq.mpr hmk) (List.find?_eq_none.mp hf m hm)
  | some m' =>
    have hs := beq_iff_eq.mp (List.find?_some (p := fun x ↦ wordKeyNat x == k) hf)
    have hm' := List.mem_of_find?_eq_some hf
    simp only [keyRepWord, keyRepMask, hf, Option.getD_some, hm', ↓reduceDIte, v36KeyNat_mk,
      letterMask_maskLetters (wordsMaskList_lt hm'), hs]

/-- Canonical equivalence between `V36` and `Fin 36`. -/
def v36FinEquiv : V36 ≃ Fin 36 where
  toFun v := ⟨validKeyNats.idxOf (v36KeyNat v),
    validKeyNats_length ▸ List.idxOf_lt_length_of_mem ((mem_validKeyNats_iff _).mpr ⟨v, rfl⟩)⟩
  invFun i := ⟦keyRepWord (validKeyNats[i.1]'(Nat.lt_of_lt_of_eq i.2 validKeyNats_length.symm))⟧
  left_inv v := v36KeyNat_injective (by
    dsimp only; rw [v36KeyNat_keyRepWord (List.getElem_mem _), List.getElem_idxOf])
  right_inv i := Fin.ext (by
    dsimp only; rw [v36KeyNat_keyRepWord (List.getElem_mem _), validKeyNats_nodup.idxOf_getElem])
instance instDecidableEqV36 : DecidableEq V36 := v36FinEquiv.decidableEq
instance instFintypeV36 : Fintype V36 := Fintype.ofEquiv (Fin 36) v36FinEquiv.symm
/-- `V36` has cardinality `36` (`prop:single-module-count`). -/
theorem v36_card : Fintype.card V36 = 36 :=
  (Fintype.card_congr v36FinEquiv).trans (Fintype.card_fin 36)
private theorem check_maskCard_keyDiv :
    (wordsMaskList.all fun m ↦ decide (maskCard m = wordKeyNat m / 256)) = true := by decide
private theorem maskCard_eq_keyDiv {w : ModuleWord} :
    w.1.card = wordKeyNat (letterMask w.1) / 256 :=
  maskCard_eq_card w.1 ▸ of_decide_eq_true
    (List.all_eq_true.mp check_maskCard_keyDiv _ ((mem_wordsMaskList_iff w.1).mpr w.2))
private theorem cong0_card_eq {u v : ModuleWord} (h : Cong0 u v) : u.1.card = v.1.card := by
  rw [maskCard_eq_keyDiv, maskCard_eq_keyDiv, (cong0_iff_wordKey u v).mp h]
/-- Word cardinality invariant of a vertex in `V36`. -/
def v36Size : V36 → ℕ := Quotient.lift (fun w : ModuleWord ↦ w.1.card) fun _ _ h ↦ cong0_card_eq h
@[simp] theorem v36Size_mk (w : ModuleWord) : v36Size ⟦w⟧ = w.1.card := by simp [v36Size]
private theorem v36Size_eq_keyDiv (v : V36) : v36Size v = v36KeyNat v / 256 := by
  induction v using Quotient.ind; exact maskCard_eq_keyDiv
private theorem v36_filter_card_list {p : V36 → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ v : V36, p v ↔ q (v36KeyNat v) = true) :
    (Finset.univ.filter p).card = (validKeyNats.filter q).length :=
  filter_card_eq_list validKeyNats_nodup v36KeyNat v36KeyNat_injective
    (fun k hk ↦ ⟨⟦keyRepWord k⟧, v36KeyNat_keyRepWord hk⟩)
    (fun v ↦ (mem_validKeyNats_iff _).mpr ⟨v, rfl⟩) q hq
/-- Vertex counts by word size in `V36` (`prop:single-module-count`): `1, 8, 18, 8, 1`. -/
theorem v36_size_profile :
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 0).card = 1 ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 1).card = 8 ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 2).card = 18 ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 3).card = 8 ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 4).card = 1 := by
  have h (s : ℕ) : (Finset.univ.filter fun v : V36 ↦ v36Size v = s).card =
      (validKeyNats.filter (· / 256 == s)).length :=
    v36_filter_card_list (· / 256 == s) fun v ↦ by simp [v36Size_eq_keyDiv]
  simp only [h]; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- The size-level counts `1 + 8 + 18 + 8 + 1` equal `Fintype.card V36 = 36`. -/
theorem v36_size_profile_sum :
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 0).card +
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 1).card +
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 2).card +
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 3).card +
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 4).card = Fintype.card V36 := by
  rcases v36_size_profile with ⟨h0, h1, h2, h3, h4⟩; rw [h0, h1, h2, h3, h4, v36_card]
private def keyFiberCount (k : ℕ) : ℕ := (wordsMaskList.filter (wordKeyNat · == k)).length
private theorem fiber_card_eq_keyFiberCount (v : V36) :
    (Finset.univ.filter fun w : ModuleWord ↦ (⟦w⟧ : V36) = v).card =
      keyFiberCount (v36KeyNat v) :=
  word_filter_card_list (wordKeyNat · == v36KeyNat v) fun w ↦ by
    rw [← v36KeyNat_mk w, beq_iff_eq, v36KeyNat_injective.eq_iff]
private theorem check_v36_fibers :
    (validKeyNats.all fun k ↦ let c := keyFiberCount k; let s := k / 256
      ((s != 0) || (c == 1)) && ((s != 1) || (c == 1)) &&
      ((s != 2) || (c == 1) || (c == 2)) && ((s != 3) || (c == 2)) && ((s != 4) || (c == 4))) &&
    ((validKeyNats.filter fun k ↦ (k / 256 == 2) && (keyFiberCount k == 2)).length == 2) &&
    ((validKeyNats.filter fun k ↦ (k / 256 == 2) && (keyFiberCount k == 1)).length == 16) =
    true := by decide
/-- Exact congruence class fiber sizes by word cardinality (`prop:single-module-count`). -/
theorem v36_class_fiber_profile :
    (∀ v : V36, let c := (Finset.univ.filter fun w : ModuleWord ↦ (⟦w⟧ : V36) = v).card
      (v36Size v = 0 → c = 1) ∧ (v36Size v = 1 → c = 1) ∧
      (v36Size v = 2 → c = 1 ∨ c = 2) ∧ (v36Size v = 3 → c = 2) ∧ (v36Size v = 4 → c = 4)) ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 2 ∧
      (Finset.univ.filter fun w : ModuleWord ↦ (⟦w⟧ : V36) = v).card = 2).card = 2 ∧
    (Finset.univ.filter fun v : V36 ↦ v36Size v = 2 ∧
      (Finset.univ.filter fun w : ModuleWord ↦ (⟦w⟧ : V36) = v).card = 1).card = 16 := by
  have hcf := check_v36_fibers; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcf
  rcases hcf with ⟨⟨hall, h2⟩, h16⟩
  have hcnt (c : ℕ) : (Finset.univ.filter fun v : V36 ↦ v36Size v = 2 ∧
      (Finset.univ.filter fun w : ModuleWord ↦ (⟦w⟧ : V36) = v).card = c).card =
      (validKeyNats.filter fun k ↦ (k / 256 == 2) && (keyFiberCount k == c)).length :=
    v36_filter_card_list _ fun v ↦ by simp [v36Size_eq_keyDiv, fiber_card_eq_keyFiberCount]
  refine ⟨fun v ↦ ?_, hcnt 2 ▸ h2, hcnt 1 ▸ h16⟩
  have hok := List.all_eq_true.mp hall (v36KeyNat v) ((mem_validKeyNats_iff _).mpr ⟨v, rfl⟩)
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2'⟩, h3⟩, h4⟩
  rw [fiber_card_eq_keyFiberCount, v36Size_eq_keyDiv]
  exact ⟨fun hs ↦ h0.resolve_left (not_not.mpr hs), fun hs ↦ h1.resolve_left (not_not.mpr hs),
    fun hs ↦ h2'.elim (fun h ↦ Or.inl (h.resolve_left (not_not.mpr hs))) Or.inr,
    fun hs ↦ h3.resolve_left (not_not.mpr hs), fun hs ↦ h4.resolve_left (not_not.mpr hs)⟩

/-- Explicit congruence `{S₁, S₂} ≈₀ {T₃, T₄}` (common complement `{S₃, S₄}`). -/
theorem cong0_S1S2_T3T4 {u v : ModuleWord} (hu : u.1 = {.S1, .S2}) (hv : v.1 = {.T3, .T4}) :
    Cong0 u v := ⟨.l, .k2, by rw [hu]; decide, by rw [hv]; decide, by rw [hu, hv]; decide⟩
/-- Explicit congruence `{T₁, T₂} ≈₀ {S₃, S₄}` (common complement `{S₁, S₂}`). -/
theorem cong0_T1T2_S3S4 {u v : ModuleWord} (hu : u.1 = {.T1, .T2}) (hv : v.1 = {.S3, .S4}) :
    Cong0 u v := ⟨.k1, .l, by rw [hu]; decide, by rw [hv]; decide, by rw [hu, hv]; decide⟩
/-- Every one-letter word is congruent only to itself. -/
theorem cong0_singleton_iff {a b : ModuleLetter} (u v : ModuleWord) (hu : u.1 = {a})
    (hv : v.1 = {b}) : Cong0 u v ↔ a = b := by
  have hk (x : ModuleLetter) : wordKeyNat (letterMask {x}) = 256 + letterMask {x} := by
    cases x <;> decide
  rw [cong0_iff_wordKey, hu, hv, hk a, hk b]
  exact ⟨fun h ↦ Finset.singleton_injective (letterMask_injective (by omega)), fun h ↦ h ▸ rfl⟩
/-- Complete classification of two-letter congruences. -/
theorem cong0_two_letter_iff (u v : ModuleWord) (hu : u.1.card = 2) (hv : v.1.card = 2) :
    Cong0 u v ↔ u.1 = v.1 ∨ (u.1 = {.S1, .S2} ∧ v.1 = {.T3, .T4}) ∨
      (u.1 = {.T3, .T4} ∧ v.1 = {.S1, .S2}) ∨ (u.1 = {.T1, .T2} ∧ v.1 = {.S3, .S4}) ∨
      (u.1 = {.S3, .S4} ∧ v.1 = {.T1, .T2}) := by
  constructor
  · intro h; let l2 := wordsMaskList.filter (maskCard · == 2)
    have hc : (l2.all fun m₁ ↦ l2.all fun m₂ ↦ !(wordKeyNat m₁ == wordKeyNat m₂) ||
        (m₁ == m₂ || (m₁ == 3 && m₂ == 192) || (m₁ == 192 && m₂ == 3) ||
          (m₁ == 48 && m₂ == 12) || (m₁ == 12 && m₂ == 48))) = true := by decide
    have hk := List.all_eq_true.mp (List.all_eq_true.mp hc _ (List.mem_filter.mpr
      ⟨(mem_wordsMaskList_iff u.1).mpr u.2, by simp [maskCard_eq_card, hu]⟩)) _
      (List.mem_filter.mpr ⟨(mem_wordsMaskList_iff v.1).mpr v.2, by simp [maskCard_eq_card, hv]⟩)
    simp only [(cong0_iff_wordKey u v).mp h, beq_self_eq_true, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    have hm {w f : Finset ModuleLetter} {m : ℕ} (h1 : letterMask w = m) (h2 : letterMask f = m) :
        w = f := letterMask_injective (h1.trans h2.symm)
    rcases hk with (((heq | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    exacts [Or.inl (letterMask_injective heq),
      Or.inr (Or.inl ⟨hm h1 (by decide), hm h2 (by decide)⟩),
      Or.inr (Or.inr (Or.inl ⟨hm h1 (by decide), hm h2 (by decide)⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hm h1 (by decide), hm h2 (by decide)⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hm h1 (by decide), hm h2 (by decide)⟩)))]
  · rintro (heq | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩)
    exacts [Subtype.ext heq ▸ cong0_of_eq v, cong0_S1S2_T3T4 hu' hv',
      cong0_symm_aux (cong0_S1S2_T3T4 hv' hu'), cong0_T1T2_S3S4 hu' hv',
      cong0_symm_aux (cong0_T1T2_S3S4 hv' hu')]
/-- Two three-letter words are congruent iff they are complements of the same letter `a`. -/
theorem cong0_three_letter_iff (u v : ModuleWord) (hu : u.1.card = 3) (hv : v.1.card = 3) :
    Cong0 u v ↔ ∃ a : ModuleLetter, ∃ s t : ModuleSide,
      a ∈ moduleSideSet s ∧ a ∈ moduleSideSet t ∧
      u.1 = moduleSideSet s \ {a} ∧ v.1 = moduleSideSet t \ {a} := by
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hs, moduleSideSet_card s, hu])
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset ht, moduleSideSet_card t, hv])
    obtain rfl : a = b :=
      Finset.singleton_injective (by simpa [moduleSideCompl_def, ha, hb] using hst)
    exact ⟨a, s, t, (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1,
      (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self a)).1,
      (ha ▸ Finset.sdiff_sdiff_eq_self hs).symm, (hb ▸ Finset.sdiff_sdiff_eq_self ht).symm⟩
  · rintro ⟨a, s, t, has, hat, hu', hv'⟩
    exact ⟨s, t, hu' ▸ Finset.sdiff_subset, hv' ▸ Finset.sdiff_subset, by
      simp only [hu', hv', Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr has),
        Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hat)]⟩
/-- Every two-letter word outside `{{S₁,S₂}, {T₃,T₄}, {T₁,T₂}, {S₃,S₄}}` forms a singleton
congruence class (addressing the Remark explaining `36` vs `28` vertices). -/
theorem cong0_other_two_letter_singleton {u : ModuleWord} (hu : u.1.card = 2)
    (h1 : u.1 ≠ {.S1, .S2}) (h2 : u.1 ≠ {.T3, .T4})
    (h3 : u.1 ≠ {.T1, .T2}) (h4 : u.1 ≠ {.S3, .S4}) :
    (Finset.univ.filter fun w : ModuleWord ↦ Cong0 w u).card = 1 := by
  refine Finset.card_eq_one.mpr ⟨u, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cong0_of_eq u⟩, fun w hw ↦ ?_⟩⟩
  have hcw := (Finset.mem_filter.mp hw).2
  rcases (cong0_two_letter_iff w u ((cong0_card_eq hcw).trans hu) hu).mp hcw with
    heq | ⟨_, hu'⟩ | ⟨_, hu'⟩ | ⟨_, hu'⟩ | ⟨_, hu'⟩
  exacts [Subtype.ext heq, absurd hu' h2, absurd hu' h1, absurd hu' h4, absurd hu' h3]
/-- Exactly `16` two-letter words belong to singleton congruence classes. -/
theorem two_letter_singleton_words_card :
    (Finset.univ.filter fun u : ModuleWord ↦
      u.1.card = 2 ∧ (Finset.univ.filter fun w : ModuleWord ↦ Cong0 w u).card = 1).card = 16 := by
  rw [word_filter_card_list (fun m ↦ (maskCard m == 2) && (keyFiberCount (wordKeyNat m) == 1))
    fun u ↦ by
      simp only [← v36_mk_eq_iff]
      simp [fiber_card_eq_keyFiberCount, v36KeyNat_mk, maskCard_eq_card]]
  decide

/-! ### 4. Side Blocks, Quotient Operations, Well-Definedness, and `v36PBA` -/
/-- The side block `ℬ_s = {[[w]]₀ : w ⊆ s}` of vertices represented on side `s`. -/
@[expose] def moduleSideBlock (s : ModuleSide) : Set V36 :=
  Set.range (fun w : {u : Finset ModuleLetter // u ⊆ moduleSideSet s} ↦ (⟦⟨w.1, s, w.2⟩⟧ : V36))
@[simp] theorem mem_moduleSideBlock_iff (s : ModuleSide) (v : V36) :
    v ∈ moduleSideBlock s ↔ ∃ u : {u // u ⊆ moduleSideSet s}, (⟦⟨u.1, s, u.2⟩⟧ : V36) = v :=
  Iff.rfl
theorem mem_moduleSideBlock_iff_word (s : ModuleSide) (v : V36) :
    v ∈ moduleSideBlock s ↔ ∃ w : ModuleWord, w.1 ⊆ moduleSideSet s ∧ (⟦w⟧ : V36) = v :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u.1, s, u.2⟩, u.2, hu⟩, fun ⟨w, hw, hv⟩ ↦ ⟨⟨w.1, hw⟩, hv⟩⟩
private def sideKeysNat (s : ModuleSide) : List ℕ := (sideSubMasks s).map wordKeyNat
private theorem check_sideKeysNat_nodup :
    (allSidesList.all fun s ↦ decide (sideKeysNat s).Nodup) = true := by decide
private theorem mem_sideKeysNat {s : ModuleSide} {w : Finset ModuleLetter}
    (hw : w ⊆ moduleSideSet s) : wordKeyNat (letterMask w) ∈ sideKeysNat s :=
  List.mem_map.mpr ⟨_, mem_sideSubMasks_iff.mpr hw, rfl⟩
private theorem maskLetters_sub_side {s : ModuleSide} {m : ℕ} (hm : m ∈ sideSubMasks s) :
    maskLetters m ⊆ moduleSideSet s := by
  rw [← mem_sideSubMasks_iff, letterMask_maskLetters (wordsMaskList_lt (List.mem_filter.mp hm).1)]
  exact hm
private theorem mem_moduleSideBlock_iff_key (s : ModuleSide) (v : V36) :
    v ∈ moduleSideBlock s ↔ v36KeyNat v ∈ sideKeysNat s := by
  rw [mem_moduleSideBlock_iff_word, sideKeysNat, List.mem_map]
  refine ⟨fun ⟨w, hw, hv⟩ ↦ ⟨letterMask w.1, mem_sideSubMasks_iff.mpr hw, hv ▸ rfl⟩,
    fun ⟨m, hm, hmk⟩ ↦ ⟨⟨maskLetters m, s, maskLetters_sub_side hm⟩, maskLetters_sub_side hm,
      v36KeyNat_injective (by rw [v36KeyNat_mk,
        letterMask_maskLetters (wordsMaskList_lt (List.mem_filter.mp hm).1), hmk])⟩⟩
/-- Decidability of membership in `moduleSideBlock s`. -/
def decMemModuleSideBlock (s : ModuleSide) (v : V36) : Decidable (v ∈ moduleSideBlock s) :=
  decidable_of_iff (v36KeyNat v ∈ sideKeysNat s) (mem_moduleSideBlock_iff_key s v).symm
instance instDecidableMemModuleSideBlock (s : ModuleSide) :
    DecidablePred (· ∈ moduleSideBlock s) := decMemModuleSideBlock s
private theorem sideKey_injOn (s : ModuleSide) {m₁ m₂ : ℕ} (h1 : m₁ ∈ sideSubMasks s)
    (h2 : m₂ ∈ sideSubMasks s) (heq : wordKeyNat m₁ = wordKeyNat m₂) : m₁ = m₂ :=
  (List.nodup_map_iff_inj_on (sideSubMasks_nodup s)).mp
    (of_decide_eq_true (List.all_eq_true.mp check_sideKeysNat_nodup s (mem_allSidesList s)))
    m₁ h1 m₂ h2 heq
/-- Congruence restricted to any single side `s` reduces to equality of words. -/
theorem moduleSideWord_inj {s : ModuleSide} {u v : ModuleWord} (hu : u.1 ⊆ moduleSideSet s)
    (hv : v.1 ⊆ moduleSideSet s) (heq : (⟦u⟧ : V36) = ⟦v⟧) : u = v :=
  Subtype.ext (letterMask_injective (sideKey_injOn s (mem_sideSubMasks_iff.mpr hu)
    (mem_sideSubMasks_iff.mpr hv) (congrArg v36KeyNat heq)))
private def sideRepMask (s : ModuleSide) (k : ℕ) : ℕ :=
  ((sideSubMasks s).find? fun m ↦ wordKeyNat m == k).getD 0
private theorem sideRepMask_eq {s : ModuleSide} {w : ModuleWord} (hw : w.1 ⊆ moduleSideSet s) :
    sideRepMask s (wordKeyNat (letterMask w.1)) = letterMask w.1 := by
  have hm := mem_sideSubMasks_iff.mpr hw
  cases hf : (sideSubMasks s).find? fun m ↦ wordKeyNat m == wordKeyNat (letterMask w.1) with
  | none => exact absurd (beq_iff_eq.mpr rfl) ((List.find?_eq_none.mp hf) _ hm)
  | some m' =>
    have hs := beq_iff_eq.mp
      (List.find?_some (p := fun m ↦ wordKeyNat m == wordKeyNat (letterMask w.1)) hf)
    simpa [sideRepMask, hf] using sideKey_injOn s (List.mem_of_find?_eq_some hf) hm hs
private theorem check_compl_wd :
    (allSidesList.all fun x ↦ allSidesList.all fun y ↦ (sideKeysNat x).all fun k ↦
      !(k ∈ sideKeysNat y) || (wordKeyNat (sideMask x ^^^ sideRepMask x k) ==
        wordKeyNat (sideMask y ^^^ sideRepMask y k))) = true := by decide
private theorem check_inf_wd :
    (allSidesList.all fun x ↦ allSidesList.all fun y ↦
      (sideKeysNat x).all fun k₁ ↦ (sideKeysNat x).all fun k₂ ↦
        !(k₁ ∈ sideKeysNat y && k₂ ∈ sideKeysNat y) ||
          (wordKeyNat (sideRepMask x k₁ &&& sideRepMask x k₂) ==
            wordKeyNat (sideRepMask y k₁ &&& sideRepMask y k₂))) = true := by decide
/-- Orthocomplementation on `V36` is independent of the chosen representative and side. -/
theorem v36Compl_well_defined {x y : ModuleSide} {u₁ u₂ : ModuleWord}
    (hx : u₁.1 ⊆ moduleSideSet x) (hy : u₂.1 ⊆ moduleSideSet y) (heq : (⟦u₁⟧ : V36) = ⟦u₂⟧) :
    (⟦⟨moduleSideCompl x u₁.1, x, Finset.sdiff_subset⟩⟧ : V36) =
      ⟦⟨moduleSideCompl y u₂.1, y, Finset.sdiff_subset⟩⟧ := by
  have hk : wordKeyNat (letterMask u₁.1) = wordKeyNat (letterMask u₂.1) := congrArg v36KeyNat heq
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_compl_wd
    x (mem_allSidesList x)) y (mem_allSidesList y)) _ (mem_sideKeysNat hx)
  simp only [decide_eq_true (hk ▸ mem_sideKeysNat hy), Bool.not_true, Bool.false_or, beq_iff_eq,
    sideRepMask_eq hx] at hc
  rw [hk, sideRepMask_eq hy] at hc; refine v36KeyNat_injective ?_
  simpa [v36KeyNat_mk, moduleSideCompl_def, letterMask_sdiff hx, letterMask_sdiff hy,
    letterMask_sideSet] using hc
/-- Meet on `V36` is independent of the chosen representatives and common side. -/
theorem v36Inf_well_defined {x y : ModuleSide} {u₁ v₁ u₂ v₂ : ModuleWord}
    (hux : u₁.1 ⊆ moduleSideSet x) (hvx : v₁.1 ⊆ moduleSideSet x)
    (huy : u₂.1 ⊆ moduleSideSet y) (hvy : v₂.1 ⊆ moduleSideSet y)
    (hu : (⟦u₁⟧ : V36) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V36) = ⟦v₂⟧) :
    (⟦⟨u₁.1 ∩ v₁.1, x, Finset.inter_subset_left.trans hux⟩⟧ : V36) =
      ⟦⟨u₂.1 ∩ v₂.1, y, Finset.inter_subset_left.trans huy⟩⟧ := by
  have hku : wordKeyNat (letterMask u₁.1) = wordKeyNat (letterMask u₂.1) := congrArg v36KeyNat hu
  have hkv : wordKeyNat (letterMask v₁.1) = wordKeyNat (letterMask v₂.1) := congrArg v36KeyNat hv
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    check_inf_wd x (mem_allSidesList x)) y (mem_allSidesList y)) _
    (mem_sideKeysNat hux)) _ (mem_sideKeysNat hvx)
  simp only [decide_eq_true (hku ▸ mem_sideKeysNat huy),
    decide_eq_true (hkv ▸ mem_sideKeysNat hvy), Bool.and_self, Bool.not_true, Bool.false_or,
    beq_iff_eq, sideRepMask_eq hux, sideRepMask_eq hvx] at hc
  rw [hku, hkv, sideRepMask_eq huy, sideRepMask_eq hvy] at hc; refine v36KeyNat_injective ?_
  simpa [v36KeyNat_mk, letterMask_inter] using hc
private theorem compl_inter_compl {z : ModuleSide} {a b : Finset ModuleLetter}
    (ha : a ⊆ moduleSideSet z) (hb : b ⊆ moduleSideSet z) :
    moduleSideCompl z (moduleSideCompl z a ∩ moduleSideCompl z b) = a ∪ b := by
  ext c; have := @ha c; have := @hb c; simp [moduleSideCompl_def]; tauto
/-- Join on `V36` is independent of the chosen representatives and common side. -/
theorem v36Sup_well_defined {x y : ModuleSide} {u₁ v₁ u₂ v₂ : ModuleWord}
    (hux : u₁.1 ⊆ moduleSideSet x) (hvx : v₁.1 ⊆ moduleSideSet x)
    (huy : u₂.1 ⊆ moduleSideSet y) (hvy : v₂.1 ⊆ moduleSideSet y)
    (hu : (⟦u₁⟧ : V36) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V36) = ⟦v₂⟧) :
    (⟦⟨u₁.1 ∪ v₁.1, x, Finset.union_subset hux hvx⟩⟧ : V36) =
      ⟦⟨u₂.1 ∪ v₂.1, y, Finset.union_subset huy hvy⟩⟧ := by
  simpa only [compl_inter_compl hux hvx, compl_inter_compl huy hvy] using
    v36Compl_well_defined (x := x) (y := y)
      (Finset.inter_subset_left.trans Finset.sdiff_subset)
      (Finset.inter_subset_left.trans Finset.sdiff_subset)
      (v36Inf_well_defined Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
        Finset.sdiff_subset (v36Compl_well_defined hux huy hu) (v36Compl_well_defined hvx hvy hv))
/-- Inclusion order on `V36` is independent of the chosen representatives and common side. -/
theorem v36Le_well_defined {x y : ModuleSide} {u₁ v₁ u₂ v₂ : ModuleWord}
    (hux : u₁.1 ⊆ moduleSideSet x) (hvx : v₁.1 ⊆ moduleSideSet x)
    (huy : u₂.1 ⊆ moduleSideSet y) (hvy : v₂.1 ⊆ moduleSideSet y)
    (hu : (⟦u₁⟧ : V36) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V36) = ⟦v₂⟧) : u₁.1 ⊆ v₁.1 ↔ u₂.1 ⊆ v₂.1 := by
  have MeasureTheory.unifIntegrable_iff_tendsto {z : ModuleSide} {a b : ModuleWord}
    (ha : a.1 ⊆ moduleSideSet z) :
      a.1 ⊆ b.1 ↔ (⟦⟨a.1 ∩ b.1, z, Finset.inter_subset_left.trans ha⟩⟧ : V36) = ⟦a⟧ :=
    ⟨fun h ↦ congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36))
       (Subtype.ext (Finset.inter_eq_left.mpr h)),
     fun h ↦ Finset.inter_eq_left.mp (congrArg Subtype.val
       (moduleSideWord_inj (Finset.inter_subset_left.trans ha) ha h))⟩
  rw [MeasureTheory.unifIntegrable_iff_tendsto hux, MeasureTheory.unifIntegrable_iff_tendsto huy,
    v36Inf_well_defined hux hvx huy hvy hu hv, hu]

/-- Bottom vertex `[[∅]]₀ ∈ V36`. -/
@[expose] def v36Bot : V36 := ⟦emptyModuleWord⟧
/-- Top vertex `[[s]]₀ ∈ V36`. -/
@[expose] def v36Top : V36 := ⟦fullModuleWord .l⟧
theorem v36Top_eq (s : ModuleSide) : (⟦fullModuleWord s⟧ : V36) = v36Top :=
  Quotient.sound ⟨s, .l, Finset.Subset.rfl, Finset.Subset.rfl, by simp [moduleSideCompl_def]⟩
theorem v36Bot_eq (s : ModuleSide) : (⟦⟨∅, s, Finset.empty_subset _⟩⟧ : V36) = v36Bot :=
  Quotient.sound ⟨.l, .l, Finset.empty_subset _, Finset.empty_subset _, rfl⟩
/-- Global orthocomplement `uᶜ` on `V36`. -/
noncomputable def v36Compl : V36 → V36 := Quotient.lift
  (fun w : ModuleWord ↦ ⟦⟨moduleSideCompl w.2.choose w.1, w.2.choose, Finset.sdiff_subset⟩⟧)
  fun a b h ↦ v36Compl_well_defined a.2.choose_spec b.2.choose_spec (Quotient.sound h)
theorem v36Compl_mk {s : ModuleSide} {w : ModuleWord} (hw : w.1 ⊆ moduleSideSet s) :
    v36Compl ⟦w⟧ = ⟦⟨moduleSideCompl s w.1, s, Finset.sdiff_subset⟩⟧ := by
  dsimp [v36Compl]; exact v36Compl_well_defined w.2.choose_spec hw rfl
/-- Compatibility relation on `V36`: both vertices belong to a common side block. -/
@[expose] def v36Compat (u v : V36) : Prop :=
  ∃ s : ModuleSide, u ∈ moduleSideBlock s ∧ v ∈ moduleSideBlock s
@[simp] theorem v36Compat_iff (u v : V36) :
    v36Compat u v ↔ ∃ s : ModuleSide, u ∈ moduleSideBlock s ∧ v ∈ moduleSideBlock s := Iff.rfl
instance instDecidableRelV36Compat : DecidableRel v36Compat := fun u v ↦
  decidable_of_iff _ (v36Compat_iff u v).symm
/-- Partial meet operation `u ⊓ v` on compatible vertices of `V36`. -/
noncomputable def v36Inf (u v : V36) : V36 :=
  if h : v36Compat u v then
    let hu := (mem_moduleSideBlock_iff_word h.choose u).mp h.choose_spec.1
    let hv := (mem_moduleSideBlock_iff_word h.choose v).mp h.choose_spec.2
    ⟦⟨hu.choose.1 ∩ hv.choose.1, h.choose, Finset.inter_subset_left.trans hu.choose_spec.1⟩⟧
  else v36Bot
/-- Partial join operation `u ⊔ v` on compatible vertices of `V36`. -/
noncomputable def v36Sup (u v : V36) : V36 :=
  if v36Compat u v then v36Compl (v36Inf (v36Compl u) (v36Compl v)) else v36Bot
theorem v36Inf_eq_mk {s : ModuleSide} {u v : ModuleWord}
    (hu : u.1 ⊆ moduleSideSet s) (hv : v.1 ⊆ moduleSideSet s) :
    v36Inf ⟦u⟧ ⟦v⟧ = ⟦⟨u.1 ∩ v.1, s, Finset.inter_subset_left.trans hu⟩⟧ := by
  have hc : v36Compat ⟦u⟧ ⟦v⟧ := ⟨s, ⟨⟨u.1, hu⟩, rfl⟩, ⟨⟨v.1, hv⟩, rfl⟩⟩
  rw [v36Inf, dite_eq_left_of_eq_true (eq_true hc)]
  have h1 := ((mem_moduleSideBlock_iff_word _ ⟦u⟧).mp hc.choose_spec.1).choose_spec
  have h2 := ((mem_moduleSideBlock_iff_word _ ⟦v⟧).mp hc.choose_spec.2).choose_spec
  exact v36Inf_well_defined h1.1 h2.1 hu hv h1.2 h2.2
theorem v36Sup_eq_mk {s : ModuleSide} {u v : ModuleWord}
    (hu : u.1 ⊆ moduleSideSet s) (hv : v.1 ⊆ moduleSideSet s) :
    v36Sup ⟦u⟧ ⟦v⟧ = ⟦⟨u.1 ∪ v.1, s, Finset.union_subset hu hv⟩⟧ := by
  have hc : v36Compat ⟦u⟧ ⟦v⟧ := ⟨s, ⟨⟨u.1, hu⟩, rfl⟩, ⟨⟨v.1, hv⟩, rfl⟩⟩
  rw [v36Sup, ite_eq_left_iff.mpr fun h ↦ absurd hc h, v36Compl_mk hu, v36Compl_mk hv,
    v36Inf_eq_mk Finset.sdiff_subset Finset.sdiff_subset,
    v36Compl_mk (Finset.inter_subset_left.trans Finset.sdiff_subset)]
  exact congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36)) (Subtype.ext (compl_inter_compl hu hv))
/-- Partial order relation `u ≤ v` on `V36`: inclusion of representatives on a common side. -/
@[expose] def v36Le (u v : V36) : Prop := ∃ s : ModuleSide, ∃ wu wv : ModuleWord,
  wu.1 ⊆ moduleSideSet s ∧ wv.1 ⊆ moduleSideSet s ∧
    (⟦wu⟧ : V36) = u ∧ (⟦wv⟧ : V36) = v ∧ wu.1 ⊆ wv.1
theorem v36Le_def (u v : V36) : v36Le u v = (∃ s : ModuleSide, ∃ wu wv : ModuleWord,
    wu.1 ⊆ moduleSideSet s ∧ wv.1 ⊆ moduleSideSet s ∧
      (⟦wu⟧ : V36) = u ∧ (⟦wv⟧ : V36) = v ∧ wu.1 ⊆ wv.1) := rfl
private def keyUpper (k : ℕ) : List ℕ :=
  allSidesList.flatMap fun s ↦ ((sideSubMasks s).filter fun m1 ↦ wordKeyNat m1 == k).flatMap
    fun m1 ↦ ((sideSubMasks s).filter fun m2 ↦ (m1 &&& m2) == m1).map wordKeyNat
private theorem v36Le_iff_keyUpper (u v : V36) :
    v36Le u v ↔ v36KeyNat v ∈ keyUpper (v36KeyNat u) := by
  simp only [v36Le, keyUpper, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  refine ⟨fun ⟨s, wu, wv, hus, hvs, hu, hv, huv⟩ ↦ ⟨s, mem_allSidesList s, letterMask wu.1,
      ⟨mem_sideSubMasks_iff.mpr hus, by rw [← hu, v36KeyNat_mk]⟩, letterMask wv.1,
      ⟨mem_sideSubMasks_iff.mpr hvs, (letterMask_subset_iff _ _).mp huv⟩,
      by rw [← hv, v36KeyNat_mk]⟩,
    fun ⟨s, _, m1, ⟨hm1, hk1⟩, m2, ⟨hm2, hsub⟩, hk2⟩ ↦ ?_⟩
  have h1 := wordsMaskList_lt (List.mem_filter.mp hm1).1
  have h2 := wordsMaskList_lt (List.mem_filter.mp hm2).1
  exact ⟨s, ⟨maskLetters m1, s, maskLetters_sub_side hm1⟩,
    ⟨maskLetters m2, s, maskLetters_sub_side hm2⟩, maskLetters_sub_side hm1,
    maskLetters_sub_side hm2,
    v36KeyNat_injective (by rw [v36KeyNat_mk, letterMask_maskLetters h1, hk1]),
    v36KeyNat_injective (by rw [v36KeyNat_mk, letterMask_maskLetters h2, hk2]),
    (letterMask_subset_iff _ _).mpr <| by
      rwa [letterMask_maskLetters h1, letterMask_maskLetters h2]⟩
private theorem check_v36Le_trans :
    (validKeyNats.all fun k1 ↦ (keyUpper k1).all fun k2 ↦
      (keyUpper k2).all fun k3 ↦ k3 ∈ keyUpper k1) = true := by decide
theorem v36Bot_le (u : V36) : v36Le v36Bot u := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, ⟨∅, w.2.choose, Finset.empty_subset _⟩, w, Finset.empty_subset _,
    w.2.choose_spec, v36Bot_eq w.2.choose, rfl, Finset.empty_subset _⟩
theorem le_v36Top (u : V36) : v36Le u v36Top := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, w, fullModuleWord w.2.choose, w.2.choose_spec, Finset.Subset.rfl,
    rfl, v36Top_eq w.2.choose, w.2.choose_spec⟩
theorem v36Le_refl (u : V36) : v36Le u u := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, w, w, w.2.choose_spec, w.2.choose_spec, rfl, rfl, Finset.Subset.rfl⟩
theorem v36Le_antisymm {u v : V36} (h1 : v36Le u v) (h2 : v36Le v u) : u = v := by
  rcases h1 with ⟨s₁, wu₁, wv₁, _, _, rfl, rfl, hsub₁⟩
  rcases h2 with ⟨s₂, wv₂, wu₂, hv₂, hu₂, hv, hu, hsub₂⟩
  exact congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36)) <| Subtype.ext <|
    Finset.Subset.antisymm hsub₁ ((v36Le_well_defined hv₂ hu₂ ‹_› ‹_› hv hu).mp hsub₂)
theorem v36Le_trans {u v w : V36} (h1 : v36Le u v) (h2 : v36Le v w) : v36Le u w := by
  rw [v36Le_iff_keyUpper] at h1 h2 ⊢
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    check_v36Le_trans _ ((mem_validKeyNats_iff _).mpr ⟨u, rfl⟩)) _ h1) _ h2)
theorem v36Bot_ne_v36Top : v36Bot ≠ v36Top := fun h ↦ by
  have hs := congrArg v36Size h; simp [v36Bot, v36Top] at hs

/-- Canonical bijection between subsets of `moduleSideSet s` and `moduleSideBlock s`. -/
noncomputable def moduleSideMap (s : ModuleSide) :
    {w : Finset ModuleLetter // w ⊆ moduleSideSet s} ≃ moduleSideBlock s where
  toFun w := ⟨⟦⟨w.1, s, w.2⟩⟧, ⟨w, rfl⟩⟩; invFun v := ⟨v.2.choose.1, v.2.choose.2⟩
  left_inv w := Subtype.ext (congrArg (fun x : ModuleWord ↦ x.1)
    (moduleSideWord_inj (⟨w, rfl⟩ : (⟦⟨w.1, s, w.2⟩⟧ : V36) ∈ moduleSideBlock s).choose.2 w.2
      (⟨w, rfl⟩ : (⟦⟨w.1, s, w.2⟩⟧ : V36) ∈ moduleSideBlock s).choose_spec))
  right_inv v := Subtype.ext v.2.choose_spec
@[simp] theorem moduleSideMap_apply (s : ModuleSide)
    (w : {w : Finset ModuleLetter // w ⊆ moduleSideSet s}) :
    (moduleSideMap s w : V36) = ⟦⟨w.1, s, w.2⟩⟧ := by rfl
/-- Every side block `moduleSideBlock s` has cardinality `16`. -/
theorem moduleSideBlock_card (s : ModuleSide) : Fintype.card (moduleSideBlock s) = 16 := by
  have ep : {w : Finset ModuleLetter // w ⊆ moduleSideSet s} ≃ (moduleSideSet s).powerset :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  rw [← Fintype.card_congr (moduleSideMap s), Fintype.card_congr ep, Fintype.card_coe,
    Finset.card_powerset, moduleSideSet_card s]; rfl
private theorem check_inter_card :
    (allSidesList.all fun x ↦ allSidesList.all fun y ↦ (x == y) ||
      decide ((validKeyNats.filter fun k ↦ k ∈ sideKeysNat x && k ∈ sideKeysNat y).length ∈
        [4, 8])) = true := by decide
/-- Pairwise intersections of distinct side blocks have cardinality `4` or `8`. -/
theorem moduleSideBlock_inter_card {x y : ModuleSide} (hxy : x ≠ y) :
    (Finset.univ.filter fun v : V36 ↦ v ∈ moduleSideBlock x ∧ v ∈ moduleSideBlock y).card ∈
      ({4, 8} : Finset ℕ) := by
  rw [v36_filter_card_list (fun k ↦ k ∈ sideKeysNat x && k ∈ sideKeysNat y)
    fun v ↦ by simp only [mem_moduleSideBlock_iff_key, Bool.and_eq_true, decide_eq_true_eq]]
  have hc := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp check_inter_card
    x (mem_allSidesList x)) y (mem_allSidesList y))
  simpa using of_decide_eq_true (hc.resolve_left (by simp [hxy]))
private theorem v36Compl_mem_moduleSideBlock {s : ModuleSide} {u : V36}
    (hu : u ∈ moduleSideBlock s) : v36Compl u ∈ moduleSideBlock s :=
  let ⟨w, h⟩ := hu
  ⟨⟨moduleSideCompl s w.1, Finset.sdiff_subset⟩, h ▸ (v36Compl_mk (w := ⟨w.1, s, w.2⟩) w.2).symm⟩
private theorem v36Inf_mem_moduleSideBlock {s : ModuleSide} {u v : V36}
    (hu : u ∈ moduleSideBlock s) (hv : v ∈ moduleSideBlock s) : v36Inf u v ∈ moduleSideBlock s :=
  let ⟨wu, hu'⟩ := hu; let ⟨wv, hv'⟩ := hv; ⟨⟨wu.1 ∩ wv.1, Finset.inter_subset_left.trans wu.2⟩,
    hu' ▸ hv' ▸ (v36Inf_eq_mk (u := ⟨wu.1, s, wu.2⟩) (v := ⟨wv.1, s, wv.2⟩) wu.2 wv.2).symm⟩
private theorem v36Sup_mem_moduleSideBlock {s : ModuleSide} {u v : V36}
    (hu : u ∈ moduleSideBlock s) (hv : v ∈ moduleSideBlock s) : v36Sup u v ∈ moduleSideBlock s :=
  let ⟨wu, hu'⟩ := hu; let ⟨wv, hv'⟩ := hv; ⟨⟨wu.1 ∪ wv.1, Finset.union_subset wu.2 wv.2⟩,
    hu' ▸ hv' ▸ (v36Sup_eq_mk (u := ⟨wu.1, s, wu.2⟩) (v := ⟨wv.1, s, wv.2⟩) wu.2 wv.2).symm⟩
/-- Pairwise intersections of side blocks are closed under `⊥, ⊤, ᶜ, ⊓, ⊔`. -/
theorem moduleSideBlock_inter_closed {x y : ModuleSide} {u v : V36}
    (hux : u ∈ moduleSideBlock x) (huy : u ∈ moduleSideBlock y)
    (hvx : v ∈ moduleSideBlock x) (hvy : v ∈ moduleSideBlock y) :
    v36Compl u ∈ moduleSideBlock x ∧ v36Compl u ∈ moduleSideBlock y ∧
    v36Inf u v ∈ moduleSideBlock x ∧ v36Inf u v ∈ moduleSideBlock y ∧
    v36Sup u v ∈ moduleSideBlock x ∧ v36Sup u v ∈ moduleSideBlock y :=
  ⟨v36Compl_mem_moduleSideBlock hux, v36Compl_mem_moduleSideBlock huy,
   v36Inf_mem_moduleSideBlock hux hvx, v36Inf_mem_moduleSideBlock huy hvy,
   v36Sup_mem_moduleSideBlock hux hvx, v36Sup_mem_moduleSideBlock huy hvy⟩
private theorem moduleSideBlock_inter_opposite (v : V36) :
    (v ∈ moduleSideBlock .l → v ∈ moduleSideBlock .r →
      v ∈ moduleSideBlock .k1 ∧ v ∈ moduleSideBlock .k2) ∧
    (v ∈ moduleSideBlock .k1 → v ∈ moduleSideBlock .k2 →
      v ∈ moduleSideBlock .l ∧ v ∈ moduleSideBlock .r) := by
  have hc : (validKeyNats.all fun k ↦
      (!(k ∈ sideKeysNat .l && k ∈ sideKeysNat .r) ||
        (k ∈ sideKeysNat .k1 && k ∈ sideKeysNat .k2)) &&
      (!(k ∈ sideKeysNat .k1 && k ∈ sideKeysNat .k2) ||
        (k ∈ sideKeysNat .l && k ∈ sideKeysNat .r))) = true := by decide
  have hk := List.all_eq_true.mp hc (v36KeyNat v) ((mem_validKeyNats_iff _).mpr ⟨v, rfl⟩)
  simp only [mem_moduleSideBlock_iff_key, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hk ⊢
  exact ⟨fun hl hr ↦ hk.1.elim (fun h ↦ by simp [hl, hr] at h) id,
    fun hk1 hk2 ↦ hk.2.elim (fun h ↦ by simp [hk1, hk2] at h) id⟩
theorem moduleSideBlock_bool_laws {s : ModuleSide} {x y z : V36}
    (hx : x ∈ moduleSideBlock s) (hy : y ∈ moduleSideBlock s) (hz : z ∈ moduleSideBlock s) :
    v36Le x (v36Sup x y) ∧ v36Le y (v36Sup x y) ∧
    (v36Le x z → v36Le y z → v36Le (v36Sup x y) z) ∧ v36Le (v36Inf x y) x ∧
    v36Le (v36Inf x y) y ∧ (v36Le z x → v36Le z y → v36Le z (v36Inf x y)) ∧
    v36Le (v36Inf (v36Sup x y) (v36Sup x z)) (v36Sup x (v36Inf y z)) ∧
    v36Le (v36Inf x (v36Compl x)) v36Bot ∧ v36Le v36Top (v36Sup x (v36Compl x)) := by
  rcases (mem_moduleSideBlock_iff_word s x).mp hx with ⟨wx, hwx, rfl⟩
  rcases (mem_moduleSideBlock_iff_word s y).mp hy with ⟨wy, hwy, rfl⟩
  rcases (mem_moduleSideBlock_iff_word s z).mp hz with ⟨wz, hwz, rfl⟩
  have hle {a b : ModuleWord} (ha : a.1 ⊆ moduleSideSet s) (hb : b.1 ⊆ moduleSideSet s) :
      v36Le ⟦a⟧ ⟦b⟧ ↔ a.1 ⊆ b.1 :=
    ⟨fun ⟨_, _, _, hwa, hwb, h1, h2, hsub⟩ ↦ (v36Le_well_defined hwa hwb ha hb h1 h2).mp hsub,
     fun hsub ↦ ⟨s, _, _, ha, hb, rfl, rfl, hsub⟩⟩
  have hxy := Finset.union_subset hwx hwy; have hxz := Finset.union_subset hwx hwz
  have hixy : wx.1 ∩ wy.1 ⊆ moduleSideSet s := Finset.inter_subset_left.trans hwx
  have hiyz : wy.1 ∩ wz.1 ⊆ moduleSideSet s := Finset.inter_subset_left.trans hwy
  rw [v36Sup_eq_mk hwx hwy, v36Sup_eq_mk hwx hwz, v36Inf_eq_mk hwx hwy, v36Inf_eq_mk hwy hwz,
    v36Compl_mk hwx, v36Inf_eq_mk hxy hxz, v36Sup_eq_mk hwx hiyz,
    v36Inf_eq_mk hwx Finset.sdiff_subset, v36Sup_eq_mk hwx Finset.sdiff_subset,
    ← v36Bot_eq s, ← v36Top_eq s]
  refine ⟨(hle hwx hxy).2 Finset.subset_union_left, (hle hwy hxy).2 Finset.subset_union_right,
    fun h1 h2 ↦ (hle hxy hwz).2 (Finset.union_subset ((hle hwx hwz).1 h1) ((hle hwy hwz).1 h2)),
    (hle hixy hwx).2 Finset.inter_subset_left, (hle hixy hwy).2 Finset.inter_subset_right,
    fun h1 h2 ↦ (hle hwz hixy).2 (Finset.subset_inter ((hle hwz hwx).1 h1) ((hle hwz hwy).1 h2)),
    (hle (Finset.inter_subset_left.trans hxy) (Finset.union_subset hwx hiyz)).2
      (fun _ h ↦ by simp only [Finset.mem_inter, Finset.mem_union] at h ⊢; tauto),
    (hle (Finset.inter_subset_left.trans hwx) (Finset.empty_subset _)).2
      (fun _ ha ↦ by simp [moduleSideCompl_def] at ha),
    (hle Finset.Subset.rfl (Finset.union_subset hwx Finset.sdiff_subset)).2 fun a ha ↦ by
      rw [fullModuleWord_val] at ha
      by_cases hax : a ∈ wx.1 <;> simp [moduleSideCompl_def, ha, hax]⟩
/-- The component family `Π₃₆` consisting of `ℬ_l, ℬ_r, ℬ_{k₁}, ℬ_{k₂}` and all their Boolean
subalgebras (`thm:single-module-pba`). -/
@[expose] def v36Components : Set (Set V36) :=
  {B : Set V36 | ∃ s : ModuleSide, B ⊆ moduleSideBlock s ∧
    v36Bot ∈ B ∧ v36Top ∈ B ∧ (∀ x ∈ B, v36Compl x ∈ B) ∧
    (∀ x ∈ B, ∀ y ∈ B, v36Inf x y ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ B, v36Sup x y ∈ B)}
theorem v36Components_def :
    v36Components = {B : Set V36 | ∃ s : ModuleSide, B ⊆ moduleSideBlock s ∧
      v36Bot ∈ B ∧ v36Top ∈ B ∧ (∀ x ∈ B, v36Compl x ∈ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, v36Inf x y ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ B, v36Sup x y ∈ B)} := rfl
/-- Each side block `moduleSideBlock s` belongs to `v36Components`. -/
theorem moduleSideBlock_mem_v36Components (s : ModuleSide) : moduleSideBlock s ∈ v36Components :=
  ⟨s, Set.Subset.rfl, ⟨⟨∅, Finset.empty_subset _⟩, v36Bot_eq s⟩,
    ⟨⟨moduleSideSet s, Finset.Subset.rfl⟩, v36Top_eq s⟩,
    fun _ ↦ v36Compl_mem_moduleSideBlock, fun _ hx _ hy ↦ v36Inf_mem_moduleSideBlock hx hy,
    fun _ hx _ hy ↦ v36Sup_mem_moduleSideBlock hx hy⟩
/-- Canonical `BooleanAlgebra` structure on any component `B ∈ v36Components`. -/
@[expose, instance_reducible] noncomputable def v36CompBoolAlg
    (B : Set V36) (hB : B ∈ v36Components) : BooleanAlgebra B :=
  let hs := Classical.choose_spec hB
  let L (a b c : B) := moduleSideBlock_bool_laws (hs.1 a.2) (hs.1 b.2) (hs.1 c.2)
  { le := fun x y ↦ v36Le x.1 y.1, lt := fun x y ↦ v36Le x.1 y.1 ∧ ¬ v36Le y.1 x.1
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl, le_refl := fun x ↦ v36Le_refl x.1
    le_trans := fun _ _ _ ↦ v36Le_trans
    le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (v36Le_antisymm h1 h2)
    sup := fun x y ↦ ⟨v36Sup x.1 y.1, hs.2.2.2.2.2 x.1 x.2 y.1 y.2⟩
    le_sup_left := fun x y ↦ (L x y x).1, le_sup_right := fun x y ↦ (L x y x).2.1
    sup_le := fun x y z ↦ (L x y z).2.2.1
    inf := fun x y ↦ ⟨v36Inf x.1 y.1, hs.2.2.2.2.1 x.1 x.2 y.1 y.2⟩
    inf_le_left := fun x y ↦ (L x y x).2.2.2.1, inf_le_right := fun x y ↦ (L x y x).2.2.2.2.1
    le_inf := fun x y z ↦ (L y z x).2.2.2.2.2.1, le_sup_inf := fun x y z ↦ (L x y z).2.2.2.2.2.2.1
    top := ⟨v36Top, hs.2.2.1⟩, le_top := fun x ↦ le_v36Top x.1, bot := ⟨v36Bot, hs.2.1⟩
    bot_le := fun x ↦ v36Bot_le x.1, compl := fun x ↦ ⟨v36Compl x.1, hs.2.2.2.1 x.1 x.2⟩
    sdiff := fun x y ↦ ⟨v36Inf x.1 (v36Compl y.1), hs.2.2.2.2.1 x.1 x.2 _ (hs.2.2.2.1 y.1 y.2)⟩
    himp := fun x y ↦ ⟨v36Sup y.1 (v36Compl x.1), hs.2.2.2.2.2 y.1 y.2 _ (hs.2.2.2.1 x.1 x.2)⟩
    inf_compl_le_bot := fun x ↦ (L x x x).2.2.2.2.2.2.2.1, sdiff_eq := fun _ _ ↦ rfl
    top_le_sup_compl := fun x ↦ (L x x x).2.2.2.2.2.2.2.2, himp_eq := fun _ _ ↦ rfl }
/-- Every side block `moduleSideBlock s` carries a canonical `BooleanAlgebra` structure. -/
@[expose, instance_reducible] noncomputable def moduleSideBlockBoolAlg (s : ModuleSide) :
    BooleanAlgebra (moduleSideBlock s) :=
  v36CompBoolAlg (moduleSideBlock s) (moduleSideBlock_mem_v36Components s)
/-- Characterization of `v36Components` as images of `BooleanSubalgebra`s of side blocks. -/
theorem mem_v36Components_iff_booleanSubalgebra (B : Set V36) :
    B ∈ v36Components ↔ ∃ (s : ModuleSide)
      (A : @BooleanSubalgebra (moduleSideBlock s) (moduleSideBlockBoolAlg s)),
        B = Subtype.val '' (A : Set (moduleSideBlock s)) := by
  constructor
  · rintro ⟨s, hsub, hbot, htop, hcompl, hinf, hsup⟩; let _ := moduleSideBlockBoolAlg s
    exact ⟨s,
      { carrier := {x : moduleSideBlock s | x.1 ∈ B}
        supClosed' := fun x hx y hy ↦ hsup x.1 hx y.1 hy
        infClosed' := fun x hx y hy ↦ hinf x.1 hx y.1 hy
        compl_mem' := fun {x} hx ↦ hcompl x.1 hx, bot_mem' := hbot },
      Set.Subset.antisymm (fun x hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩) fun _ ⟨_, hx, heq⟩ ↦ heq ▸ hx⟩
  · rintro ⟨s, A, rfl⟩; let _ := moduleSideBlockBoolAlg s
    exact ⟨s, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, ⟨⊥, A.bot_mem, rfl⟩, ⟨⊤, A.top_mem, rfl⟩,
      fun _ ⟨x, hx, he⟩ ↦ ⟨xᶜ, A.compl_mem hx, he ▸ rfl⟩,
      fun _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ ↦ ⟨x ⊓ y, A.inf_mem hx hy, h1 ▸ h2 ▸ rfl⟩,
      fun _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ ↦ ⟨x ⊔ y, A.sup_mem hx hy, h1 ▸ h2 ▸ rfl⟩⟩
theorem v36_comp_inter {B₁ B₂ : Set V36}
    (h₁ : B₁ ∈ v36Components) (h₂ : B₂ ∈ v36Components) : B₁ ∩ B₂ ∈ v36Components := by
  rcases h₁ with ⟨s₁, hsub₁, hb₁, ht₁, hc₁, hi₁, hs₁⟩
  rcases h₂ with ⟨_, _, hb₂, ht₂, hc₂, hi₂, hs₂⟩
  exact ⟨s₁, Set.inter_subset_left.trans hsub₁, ⟨hb₁, hb₂⟩, ⟨ht₁, ht₂⟩,
    fun x h ↦ ⟨hc₁ x h.1, hc₂ x h.2⟩, fun x hx y hy ↦ ⟨hi₁ x hx.1 y hy.1, hi₂ x hx.2 y hy.2⟩,
    fun x hx y hy ↦ ⟨hs₁ x hx.1 y hy.1, hs₂ x hx.2 y hy.2⟩⟩
theorem v36_exists_comp_of_pw {s : Finset V36}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ B ∈ v36Components, x ∈ B ∧ y ∈ B) :
    ∃ B ∈ v36Components, (s : Set V36) ⊆ B := by
  have hc : ∀ x ∈ s, ∀ y ∈ s,
      ∃ t : ModuleSide, x ∈ moduleSideBlock t ∧ y ∈ moduleSideBlock t :=
    fun x hx y hy ↦ let ⟨_, ⟨t, hsub, _⟩, hxB, hyB⟩ := hs x hx y hy; ⟨t, hsub hxB, hsub hyB⟩
  by_contra hnone
  have hmiss (t : ModuleSide) : ∃ u ∈ s, u ∉ moduleSideBlock t := by
    by_contra h; push Not at h; exact hnone ⟨_, moduleSideBlock_mem_v36Components t, h⟩
  obtain ⟨ul, hul, hull⟩ := hmiss .l; obtain ⟨ur, hur, hurr⟩ := hmiss .r
  obtain ⟨uk1, huk1, huk1k⟩ := hmiss .k1; obtain ⟨uk2, huk2, huk2k⟩ := hmiss .k2
  obtain ⟨t, hult, hurt⟩ := hc ul hul ur hur
  cases t with
  | l => exact absurd hult hull | r => exact absurd hurt hurr
  | k1 =>
    obtain ⟨y, hy1, hy2⟩ := hc uk1 huk1 ul hul; obtain ⟨z, hz1, hz2⟩ := hc uk1 huk1 ur hur
    have hR : uk1 ∈ moduleSideBlock .r := by cases y with
      | r => exact hy1 | l => exact absurd hy2 hull | k1 => exact absurd hy1 huk1k
      | k2 => exact absurd ((moduleSideBlock_inter_opposite ul).2 hult hy2).1 hull
    have hL : uk1 ∈ moduleSideBlock .l := by cases z with
      | l => exact hz1 | r => exact absurd hz2 hurr | k1 => exact absurd hz1 huk1k
      | k2 => exact absurd ((moduleSideBlock_inter_opposite ur).2 hurt hz2).2 hurr
    exact absurd ((moduleSideBlock_inter_opposite uk1).1 hL hR).1 huk1k
  | k2 =>
    obtain ⟨y, hy1, hy2⟩ := hc uk2 huk2 ul hul; obtain ⟨z, hz1, hz2⟩ := hc uk2 huk2 ur hur
    have hR : uk2 ∈ moduleSideBlock .r := by cases y with
      | r => exact hy1 | l => exact absurd hy2 hull | k2 => exact absurd hy1 huk2k
      | k1 => exact absurd ((moduleSideBlock_inter_opposite ul).2 hy2 hult).1 hull
    have hL : uk2 ∈ moduleSideBlock .l := by cases z with
      | l => exact hz1 | r => exact absurd hz2 hurr | k2 => exact absurd hz1 huk2k
      | k1 => exact absurd ((moduleSideBlock_inter_opposite ur).2 hz2 hurt).2 hurr
    exact absurd ((moduleSideBlock_inter_opposite uk2).1 hL hR).2 huk2k
theorem v36_comp_of_le {x y : V36} (hxy : v36Le x y) : ∃ B ∈ v36Components, x ∈ B ∧ y ∈ B := by
  rcases hxy with ⟨s, wu, wv, hux, hvx, rfl, rfl, _⟩
  exact ⟨moduleSideBlock s, moduleSideBlock_mem_v36Components s,
    ⟨⟨wu.1, hux⟩, rfl⟩, ⟨⟨wv.1, hvx⟩, rfl⟩⟩
theorem v36_mem_component (x : V36) : ∃ B ∈ v36Components, x ∈ B := Quotient.inductionOn x
  fun w ↦ ⟨moduleSideBlock w.2.choose, moduleSideBlock_mem_v36Components w.2.choose,
    ⟨⟨w.1, w.2.choose_spec⟩, rfl⟩⟩
/-- Named partial Boolean algebra structure `v36PBA` on `V36` (`thm:single-module-pba`). -/
@[expose, instance_reducible] noncomputable def v36PBA : PartialBooleanAlgebra V36 :=
  PartialBooleanAlgebra.ofComponents v36Components v36CompBoolAlg v36Le v36Le_refl
    (fun _ _ _ ↦ v36Le_trans) (fun _ _ ↦ v36Le_antisymm) v36Bot v36Top v36Bot_le le_v36Top
    v36Compl v36Bot_ne_v36Top v36_mem_component (fun hB ↦ hB.choose_spec.2.1)
    (fun hB ↦ hB.choose_spec.2.2.1) (fun _ ↦ rfl) (fun _ ↦ rfl) v36_comp_inter
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    v36_exists_comp_of_pw v36_comp_of_le
@[instance_reducible]
noncomputable instance instPartialBooleanAlgebraV36 : PartialBooleanAlgebra V36 := v36PBA
theorem v36_le_iff (u v : V36) : u ≤ v ↔ v36Le u v := Iff.rfl
@[simp] theorem v36_compl_eq (u : V36) : uᶜ = v36Compl u := rfl
@[simp] theorem v36_bot_eq : (⊥ : V36) = v36Bot := rfl
@[simp] theorem v36_top_eq : (⊤ : V36) = v36Top := rfl
theorem v36PBA_components : (components : Set (Set V36)) = v36Components := rfl
/-- Order isomorphism between subsets of `moduleSideSet s` and `moduleSideBlock s`. -/
noncomputable def moduleSideOrderIso (s : ModuleSide) :
    let _ := moduleSideBlockBoolAlg s
    {w : Finset ModuleLetter // w ⊆ moduleSideSet s} ≃o moduleSideBlock s where
  toEquiv := moduleSideMap s
  map_rel_iff' {u v} :=
    ⟨fun ⟨_, _, _, hux, hvx, hu, hv, hsub⟩ ↦ (v36Le_well_defined hux hvx u.2 v.2 hu hv).mp hsub,
     fun h ↦ ⟨s, ⟨u.1, s, u.2⟩, ⟨v.1, s, v.2⟩, u.2, v.2, rfl, rfl, h⟩⟩
@[simp] theorem moduleSideOrderIso_apply (s : ModuleSide)
    (w : {w : Finset ModuleLetter // w ⊆ moduleSideSet s}) :
    (moduleSideOrderIso s w : V36) = ⟦⟨w.1, s, w.2⟩⟧ := by rfl
/-- `moduleSideMap s` preserves `⊥, ⊤, ᶜ, ⊓, ⊔` into `moduleSideBlockBoolAlg s`. -/
theorem moduleSideMap_boolean_hom (s : ModuleSide)
    (u v : {w : Finset ModuleLetter // w ⊆ moduleSideSet s}) :
    let _ := moduleSideBlockBoolAlg s
    ((moduleSideMap s ⟨∅, Finset.empty_subset _⟩ : moduleSideBlock s) = ⊥) ∧
    ((moduleSideMap s ⟨moduleSideSet s, Finset.Subset.rfl⟩ : moduleSideBlock s) = ⊤) ∧
    (moduleSideMap s ⟨moduleSideCompl s u.1, Finset.sdiff_subset⟩ = (moduleSideMap s u)ᶜ) ∧
    (moduleSideMap s ⟨u.1 ∩ v.1, Finset.inter_subset_left.trans u.2⟩ =
      moduleSideMap s u ⊓ moduleSideMap s v) ∧
    (moduleSideMap s ⟨u.1 ∪ v.1, Finset.union_subset u.2 v.2⟩ =
      moduleSideMap s u ⊔ moduleSideMap s v) := by
  let _ := moduleSideBlockBoolAlg s
  exact ⟨Subtype.ext (v36Bot_eq s), Subtype.ext (v36Top_eq s),
    Subtype.ext (v36Compl_mk (w := ⟨u.1, s, u.2⟩) u.2).symm,
    Subtype.ext (v36Inf_eq_mk (u := ⟨u.1, s, u.2⟩) (v := ⟨v.1, s, v.2⟩) u.2 v.2).symm,
    Subtype.ext (v36Sup_eq_mk (u := ⟨u.1, s, u.2⟩) (v := ⟨v.1, s, v.2⟩) u.2 v.2).symm⟩
/-- Two vertices of `V36` are compatible iff they lie in a common side block. -/
theorem v36_compatible_iff (u v : V36) : Compatible u v ↔ v36Compat u v := by
  rw [compatible_iff, v36PBA_components]
  exact ⟨fun ⟨B, ⟨s, hsub, _⟩, hu, hv⟩ ↦ ⟨s, hsub hu, hsub hv⟩,
    fun ⟨s, hu, hv⟩ ↦ ⟨moduleSideBlock s, moduleSideBlock_mem_v36Components s, hu, hv⟩⟩
theorem v36_compatible_inf_eq {u v : V36} (h : Compatible u v) : h.inf = v36Inf u v :=
  let ⟨s, hu, hv⟩ := (v36_compatible_iff u v).mp h
  (h.inf_eq_component_inf
    (v36PBA_components.symm ▸ moduleSideBlock_mem_v36Components s) hu hv).trans rfl
theorem v36_compatible_sup_eq {u v : V36} (h : Compatible u v) : h.sup = v36Sup u v :=
  let ⟨s, hu, hv⟩ := (v36_compatible_iff u v).mp h
  (h.sup_eq_component_sup
    (v36PBA_components.symm ▸ moduleSideBlock_mem_v36Components s) hu hv).trans rfl

/-! ### 5. Maximal Components, Atoms, Frames, and Dimension `4` (`thm:single-module-pba`) -/
/-- The four side blocks `moduleSideBlock s` (`s : ModuleSide`) are pairwise distinct. -/
theorem moduleSideBlock_inj : Function.Injective moduleSideBlock := fun s t hst ↦ by
  by_contra hne; have hmem := moduleSideBlock_inter_card hne
  simp only [hst, and_self, ← Fintype.card_subtype, moduleSideBlock_card t] at hmem
  revert hmem; decide
/-- The maximal components of `V36` are precisely the four side blocks `moduleSideBlock s`. -/
theorem v36_isMaximalComponent_iff (B : Set V36) :
    IsMaximalComponent V36 B ↔ ∃ s : ModuleSide, B = moduleSideBlock s := by
  rw [isMaximalComponent_iff, v36PBA_components]; constructor
  · rintro ⟨⟨s, hsub, _⟩, hmax⟩
    exact ⟨s, (hmax _ (moduleSideBlock_mem_v36Components s) hsub).symm⟩
  · rintro ⟨s, rfl⟩; refine ⟨moduleSideBlock_mem_v36Components s, fun B' ⟨t, hsub', _⟩ hsub ↦ ?_⟩
    by_cases hst : s = t
    · subst hst; exact Set.Subset.antisymm hsub' hsub
    · have hle : (Finset.univ.filter fun v : V36 ↦ v ∈ moduleSideBlock s).card ≤
          (Finset.univ.filter fun v : V36 ↦
            v ∈ moduleSideBlock s ∧ v ∈ moduleSideBlock t).card :=
        Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2, hsub' (hsub (Finset.mem_filter.mp hv).2)⟩
      rw [← Fintype.card_subtype, moduleSideBlock_card s] at hle
      have hc := moduleSideBlock_inter_card hst
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; omega
theorem v36_maximalComponents_eq :
    {B : Set V36 | IsMaximalComponent V36 B} = Set.range moduleSideBlock := by
  ext B; simp only [Set.mem_ofPred_eq, v36_isMaximalComponent_iff, Set.mem_range, eq_comm]
theorem singletonModuleWord_inj {a b : ModuleLetter}
    (h : (⟦singletonModuleWord a⟧ : V36) = ⟦singletonModuleWord b⟧) : a = b :=
  (cong0_singleton_iff _ _ rfl rfl).mp (v36_mk_eq_iff.mp h)
private theorem singleton_ne_bot (a : ModuleLetter) : (⟦singletonModuleWord a⟧ : V36) ≠ ⊥ :=
  fun hb ↦ by have hs := congrArg v36Size hb; simp [v36Bot] at hs
private theorem word_ne_empty_of_ne_bot {w : ModuleWord} (hx : (⟦w⟧ : V36) ≠ ⊥) : w.1 ≠ ∅ :=
  fun h0 ↦ hx <| by
    rw [v36_bot_eq, ← v36Bot_eq w.2.choose]
    exact congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36)) (Subtype.ext h0)
private theorem singleton_le_word {s : ModuleSide} {w : ModuleWord} {a : ModuleLetter}
    (hws : w.1 ⊆ moduleSideSet s) (ha : a ∈ w.1) : (⟦singletonModuleWord a⟧ : V36) ≤ ⟦w⟧ :=
  ⟨s, singletonModuleWord a, w, Finset.singleton_subset_iff.mpr (hws ha), hws,
    rfl, rfl, Finset.singleton_subset_iff.mpr ha⟩
/-- The atoms of `V36` are precisely the eight singleton classes `⟦{a}⟧₀` (`a : ModuleLetter`). -/
theorem v36_isAtom_iff (v : V36) :
    IsAtom v ↔ ∃ a : ModuleLetter, v = ⟦singletonModuleWord a⟧ := by
  rw [isAtom_pba_iff (V := V36)]; constructor
  · rintro ⟨hvbot, hmin⟩; rcases Quotient.exists_rep v with ⟨w, rfl⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (word_ne_empty_of_ne_bot hvbot)
    exact ⟨a, ((hmin _ (singleton_le_word w.2.choose_spec ha)).resolve_left
      (singleton_ne_bot a)).symm⟩
  · rintro ⟨a, rfl⟩; refine ⟨singleton_ne_bot a, fun u ⟨s, wu, wv, _, _, hwu, heq, huv⟩ ↦ ?_⟩
    subst hwu; have hwv1 : wv.1.card = 1 := by have hs := congrArg v36Size heq; simpa using hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((Finset.card_le_card huv).trans_eq hwv1) with
      h | _
    · left; rw [v36_bot_eq, ← v36Bot_eq s]
      exact congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36)) (Subtype.ext (Finset.card_eq_zero.mp h))
    · right
      rw [show wu = wv from Subtype.ext (Finset.eq_of_subset_of_card_le huv (by omega)), heq]
theorem v36_isAtom_iff_size (v : V36) : IsAtom v ↔ v36Size v = 1 := by
  rw [v36_isAtom_iff]; refine ⟨fun ⟨a, h⟩ ↦ by simp [h], fun hv1 ↦ ?_⟩
  rcases Quotient.exists_rep v with ⟨w, rfl⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (v36Size_mk w ▸ hv1)
  exact ⟨a, congrArg (fun q : ModuleWord ↦ (⟦q⟧ : V36)) (Subtype.ext ha)⟩
/-- Decidability of atomhood on `V36`. -/
scoped instance instDecidablePredIsAtomV36 : DecidablePred (IsAtom : V36 → Prop) :=
  fun v ↦ decidable_of_iff (v36Size v = 1) (v36_isAtom_iff_size v).symm
theorem v36_atoms_eq :
    {v : V36 | IsAtom v} = Set.range (fun a ↦ (⟦singletonModuleWord a⟧ : V36)) := by
  ext v; simp [v36_isAtom_iff, eq_comm]
/-- `V36` has exactly `8` atoms. -/
theorem v36_atoms_card : (Finset.univ.filter fun v : V36 ↦ IsAtom v).card = 8 := by
  simpa [v36_isAtom_iff_size] using v36_size_profile.2.1

/-- The `4`-element atom frame `F_s = {⟦{a}⟧₀ : a ∈ s}` associated to side `s : ModuleSide`. -/
def moduleSideFrame (s : ModuleSide) : Set V36 := Set.range
  (fun a : {a : ModuleLetter // a ∈ moduleSideSet s} ↦ (⟦singletonModuleWord a.1⟧ : V36))
@[simp] theorem mem_moduleSideFrame_iff (s : ModuleSide) (v : V36) :
    v ∈ moduleSideFrame s ↔ ∃ a ∈ moduleSideSet s, v = ⟦singletonModuleWord a⟧ := by
  simp [moduleSideFrame, eq_comm]
private theorem moduleSideFrame_ncard (s : ModuleSide) : (moduleSideFrame s).ncard = 4 := by
  rw [moduleSideFrame, Set.ncard_range_of_injective fun _ _ h ↦
    Subtype.ext (singletonModuleWord_inj h), Nat.card_eq_fintype_card, Fintype.card_coe,
    moduleSideSet_card s]
private theorem moduleSideFrame_pairwise_orthogonal (s : ModuleSide) :
    (moduleSideFrame s).Pairwise Orthogonal := by
  intro u hu v hv huv
  obtain ⟨a, has, rfl⟩ := (mem_moduleSideFrame_iff s u).mp hu
  obtain ⟨b, hbs, rfl⟩ := (mem_moduleSideFrame_iff s v).mp hv
  rw [orthogonal_iff, v36_compl_eq, v36Compl_mk (Finset.singleton_subset_iff.mpr hbs)]
  exact ⟨s, singletonModuleWord a, ⟨moduleSideCompl s {b}, s, Finset.sdiff_subset⟩,
    Finset.singleton_subset_iff.mpr has, Finset.sdiff_subset, rfl, rfl,
    Finset.singleton_subset_iff.mpr
      (Finset.mem_sdiff.mpr ⟨has, Finset.notMem_singleton.mpr fun h ↦ huv (by rw [h])⟩)⟩
private theorem moduleSideFrame_inj : Function.Injective moduleSideFrame := fun s t hst ↦ by
  by_contra hne
  obtain ⟨a, has, hat⟩ : ∃ a : ModuleLetter, a ∈ moduleSideSet s ∧ a ∉ moduleSideSet t := by
    cases s <;> cases t <;> first | exact absurd rfl hne | decide
  obtain ⟨b, hbt, hab⟩ := (mem_moduleSideFrame_iff t _).mp
    (hst ▸ (mem_moduleSideFrame_iff s _).mpr ⟨a, has, rfl⟩)
  exact hat (singletonModuleWord_inj hab ▸ hbt)
private theorem subset_moduleSideFrame_of_pairwise_orthogonal {S : Set V36}
    (hSat : ∀ a ∈ S, IsAtom a) (hSorth : S.Pairwise Orthogonal) :
    ∃ s : ModuleSide, S ⊆ moduleSideFrame s := by
  classical
  obtain ⟨B, ⟨s, hsub, _⟩, hfsB⟩ := v36_exists_comp_of_pw (s := Finset.univ.filter (· ∈ S))
    fun x hx y hy ↦ by
      by_cases hxy : x = y
      · subst hxy; obtain ⟨B, hB, hxB⟩ := v36_mem_component x; exact ⟨B, hB, hxB, hxB⟩
      · exact v36PBA_components ▸ (compatible_iff.mp
          (hSorth (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy).compatible)
  refine ⟨s, fun v hv ↦ ?_⟩; obtain ⟨a, rfl⟩ := (v36_isAtom_iff v).mp (hSat v hv)
  obtain ⟨w, hws, hw⟩ := (mem_moduleSideBlock_iff_word s _).mp
    (hsub (hfsB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by have hs := congrArg v36Size hw; simpa using hs)
  have hwb : w = singletonModuleWord b := Subtype.ext hb; subst hwb
  exact (mem_moduleSideFrame_iff s _).mpr
    ⟨a, hws (singletonModuleWord_inj hw ▸ Finset.mem_singleton_self b), rfl⟩
/-- The frames of `V36` are precisely the four sets `moduleSideFrame s` (`s : ModuleSide`). -/
theorem v36_isFrame_iff (E : Set V36) :
    IsFrame V36 E ↔ ∃ s : ModuleSide, E = moduleSideFrame s := by
  have hfat (s : ModuleSide) : ∀ v ∈ moduleSideFrame s, IsAtom v := fun v hv ↦
    let ⟨a, _, ha⟩ := (mem_moduleSideFrame_iff s v).mp hv; ha ▸ (v36_isAtom_iff _).mpr ⟨a, rfl⟩
  rw [isFrame_iff]; constructor
  · rintro ⟨hEat, hEorth, hEmax⟩
    obtain ⟨s, hsub⟩ := subset_moduleSideFrame_of_pairwise_orthogonal hEat hEorth
    exact ⟨s, (hEmax _ (hfat s) (moduleSideFrame_pairwise_orthogonal s) hsub).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨hfat s, moduleSideFrame_pairwise_orthogonal s, fun E' hEat' hEorth' hsub ↦ ?_⟩
    obtain ⟨t, hsub'⟩ := subset_moduleSideFrame_of_pairwise_orthogonal hEat' hEorth'
    have hst := Set.eq_of_subset_of_ncard_le (hsub.trans hsub')
      (by rw [moduleSideFrame_ncard s, moduleSideFrame_ncard t]) (Set.finite_range _)
    exact Set.Subset.antisymm (hst ▸ hsub') hsub
/-- The Boolean atoms of `moduleSideBlock s` are precisely `moduleSideFrame s`. -/
theorem v36_componentAtoms_moduleSideBlock (s : ModuleSide) :
    ComponentAtoms V36 (moduleSideBlock s)
      (v36PBA_components.symm ▸ moduleSideBlock_mem_v36Components s) = moduleSideFrame s := by
  let hB := v36PBA_components.symm ▸ moduleSideBlock_mem_v36Components s
  let B := boolAlg (moduleSideBlock s) hB
  ext v; rw [mem_componentAtoms_iff, mem_moduleSideFrame_iff]; constructor
  · rintro ⟨hvB, hvAt⟩; obtain ⟨w, hws, hw⟩ := (mem_moduleSideBlock_iff_word s v).mp hvB
    have hw_bot : (⟦w⟧ : V36) ≠ ⊥ :=
      fun h ↦ hvAt.ne_bot (Subtype.ext (hw ▸ h.trans (coe_bot hB).symm))
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (word_ne_empty_of_ne_bot hw_bot)
    have haB : (⟦singletonModuleWord a⟧ : V36) ∈ moduleSideBlock s :=
      ⟨⟨{a}, Finset.singleton_subset_iff.mpr (hws ha)⟩, rfl⟩
    have ha_ne : (⟨⟦singletonModuleWord a⟧, haB⟩ : moduleSideBlock s) ≠ @Bot.bot _ B.toBot :=
      fun h ↦ singleton_ne_bot a ((congrArg Subtype.val h).trans (coe_bot hB))
    exact ⟨a, hws ha, (congrArg Subtype.val ((hvAt.le_iff_eq ha_ne).mp
      ((coe_le_coe hB).mpr (hw ▸ singleton_le_word hws ha)))).symm⟩
  · rintro ⟨a, has, rfl⟩
    have haV : IsAtom (⟦singletonModuleWord a⟧ : V36) := (v36_isAtom_iff _).mpr ⟨a, rfl⟩
    refine ⟨⟨⟨{a}, Finset.singleton_subset_iff.mpr has⟩, rfl⟩,
      fun h ↦ haV.ne_bot ((congrArg Subtype.val h).trans (coe_bot hB)),
      fun b hb ↦ Subtype.ext ((haV.2 b.1 ((coe_lt_coe hB).mp hb)).trans (coe_bot hB).symm)⟩
/-- **Theorem (`thm:single-module-pba`)**: `V36` is a `4`-dimensional partial Boolean algebra. -/
theorem v36_isNDimPBA : IsNDimPBA V36 4 := by
  have hwt (s : ModuleSide) : IsFrame V36 (moduleSideFrame s) ∧
      IsMaximalComponent V36 (moduleSideBlock s) ∧ ∃ hB : moduleSideBlock s ∈ components,
        ComponentAtoms V36 (moduleSideBlock s) hB = moduleSideFrame s :=
    ⟨(v36_isFrame_iff _).mpr ⟨s, rfl⟩, (v36_isMaximalComponent_iff _).mpr ⟨s, rfl⟩,
      v36PBA_components.symm ▸ moduleSideBlock_mem_v36Components s,
      v36_componentAtoms_moduleSideBlock s⟩
  refine ⟨(isAtomicPBA_iff V36).mpr fun x hx ↦ ?_,
    fun S hSat hSorth ↦ let ⟨s, hs⟩ := subset_moduleSideFrame_of_pairwise_orthogonal hSat hSorth
      ⟨moduleSideFrame s, (hwt s).1, hs⟩,
    fun E hE ↦ let ⟨s, hs⟩ := (v36_isFrame_iff E).mp hE
      ⟨hs ▸ Set.finite_range _, hs ▸ moduleSideFrame_ncard s⟩,
    fun E hE ↦ ?_, fun x ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (word_ne_empty_of_ne_bot hx)
    exact ⟨⟦singletonModuleWord a⟧, (v36_isAtom_iff _).mpr ⟨a, rfl⟩,
      singleton_le_word w.2.choose_spec ha⟩
  · obtain ⟨s, rfl⟩ := (v36_isFrame_iff E).mp hE
    refine ⟨moduleSideBlock s, (hwt s).2, fun B ⟨hBmax, _, hBat⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (v36_isMaximalComponent_iff B).mp hBmax
    rw [v36_componentAtoms_moduleSideBlock t] at hBat; rw [moduleSideFrame_inj hBat]
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep x; let s := w.2.choose
    exact ⟨moduleSideFrame s, (hwt s).1, moduleSideBlock s, (hwt s).2.1, (hwt s).2.2,
      ⟨⟨w.1, w.2.choose_spec⟩, rfl⟩⟩
  · rw [v36PBA_components] at hB; rcases hB with ⟨s, hsub, _⟩
    exact ⟨moduleSideFrame s, (hwt s).1, moduleSideBlock s, (hwt s).2.1, (hwt s).2.2, hsub⟩
end Papers.arxiv_2608_09262
