module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Card


/-!
# Width-One Free Poset Cardinality for Hilbert Algebras (`arXiv:2607.18852v1`, Section 8.2.1)

Formalization of the ordered-Bell / Stirling poset cardinality formula `eq:w1-poset` from Section
8.2.1 of Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert
algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `sum_factorial_mul_stirlingSecond_succ`: Stirling / ordered-Bell identity
  `∑ k ∈ Finset.Icc 1 n, k! * {n + 1 // k + 1} = 2 * a(n) - 1`.
- `validChainsIn`, `mem_validChainsIn`, `card_validChainsIn`: strict chains of proper subsets of `Y`
  and their enumeration `2 * a(|Y|) - 1`.
- `oneFinset`, `mem_oneFinset`, `oneFinset_lt_of_lt`, `chainOfCm`, `mem_chainOfCm`,
  `chainOfCm_mem_validChainsIn`, `chainOfCm_injective`, `chainOfCm_surjective`: order-preserving
  bijection from `CmPoset hilbertLanguage (FreeHi (varHbk 1) n)` to `validChainsIn Finset.univ`.
- `eq_w1_poset`: cardinality formula `|Cm(F_{Hb_1}(n))| = 2 a(n) - 1` (`eq:w1-poset`).

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 8.2.1 (`eq:w1-poset`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra)

/-! ### 1. Ordered-Bell / Stirling Identity and Width-One Poset Size (`eq:w1-poset`) -/

section WidthOnePoset

/-- Stirling-number identity for `1 ≤ n`:
`∑ k ∈ Finset.Icc 1 n, k! * {n + 1 // k + 1} = 2 * a(n) - 1`. -/
theorem sum_factorial_mul_stirlingSecond_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, k.factorial * (n + 1).stirlingSecond (k + 1) =
      2 * Nat.orderedBell n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstep (k : ℕ) : k.factorial * (m + 2).stirlingSecond (k + 1) =
      k.factorial * (m + 1).stirlingSecond k +
        (k + 1).factorial * (m + 1).stirlingSecond (k + 1) := by
    rw [Nat.stirlingSecond_succ_succ, mul_add, Nat.factorial_succ]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_add_distrib]
  have hs1 : ∑ k ∈ Finset.Icc 1 (m + 1), k.factorial * (m + 1).stirlingSecond k =
      Nat.orderedBell (m + 1) := by
    rw [show Finset.Icc 1 (m + 1) = (Finset.range (m + 2)).erase 0 by
        ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega,
      Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
    have h0 := Finset.add_sum_erase (Finset.range (m + 2))
      (fun k ↦ k.factorial * (m + 1).stirlingSecond k) (Finset.mem_range.mpr (Nat.succ_pos _))
    rwa [Nat.stirlingSecond_succ_zero, mul_zero, zero_add] at h0
  have hshift : ∑ k ∈ Finset.Icc 1 (m + 1), (k + 1).factorial * (m + 1).stirlingSecond (k + 1) =
      ∑ j ∈ Finset.Icc 2 (m + 2), j.factorial * (m + 1).stirlingSecond j :=
    Finset.sum_nbij' (· + 1) (· - 1) (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ ↦ by omega)
      (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj; omega) fun _ _ ↦ rfl
  have hs2 : ∑ j ∈ Finset.Icc 2 (m + 2), j.factorial * (m + 1).stirlingSecond j =
      Nat.orderedBell (m + 1) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _), mul_zero, zero_add,
      show (Finset.Icc 2 (m + 2)).erase (m + 2) = Finset.Icc 2 (m + 1) by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]
    have hadd := Finset.add_sum_erase (Finset.Icc 1 (m + 1))
      (fun j ↦ j.factorial * (m + 1).stirlingSecond j) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [show (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega,
      hs1, Nat.factorial_one, one_mul, Nat.stirlingSecond_one_right] at hadd; omega
  rw [hs1, hshift, hs2]; have := Nat.orderedBell_pos (m + 1); omega

/-- Strict chains of proper subsets of `Y`. -/
noncomputable def validChainsIn {ι : Type*} [DecidableEq ι] (Y : Finset ι) :
    Finset (Finset (Finset ι)) := by
  classical
  exact Y.powerset.powerset.filter fun S ↦
    S.Nonempty ∧ IsChain (· < ·) (S : Set (Finset ι)) ∧ ∀ L ∈ S, L ≠ Y

/-- Membership characterization for `validChainsIn`. -/
lemma mem_validChainsIn {ι : Type*} [DecidableEq ι] {Y : Finset ι}
    {S : Finset (Finset ι)} :
    S ∈ validChainsIn Y ↔
      S ⊆ Y.powerset ∧ S.Nonempty ∧ IsChain (· < ·) (S : Set (Finset ι)) ∧ ∀ L ∈ S, L ≠ Y := by
  classical simp only [validChainsIn, Finset.mem_filter, Finset.mem_powerset]

/-- Cardinality of `validChainsIn Y` for nonempty `Y`. -/
lemma card_validChainsIn {ι : Type*} [DecidableEq ι] {Y : Finset ι} (hY : Y.Nonempty) :
    (validChainsIn Y).card = 2 * Nat.orderedBell Y.card - 1 := by
  classical
  let allC := PosetChain.strictChainFinsetsIcc (∅ : Finset ι) Y
  have hYne : (∅ : Finset ι) ≠ Y := hY.ne_empty.symm
  have hYgt : (∅ : Finset ι) < Y := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset Y, hYne⟩
  have hpair_mem : ({∅, Y} : Finset (Finset ι)) ∈ allC :=
    PosetChain.mem_strictChainFinsetsIcc.mpr ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim
      (by rintro rfl; exact Finset.mem_Icc.mpr ⟨le_rfl, Finset.empty_subset Y⟩)
      fun h ↦ Finset.mem_Icc.mpr ⟨Finset.empty_subset x, (Finset.mem_singleton.mp h).le⟩,
      fun x hx y hy hne ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [absurd rfl hne, Or.inl hYgt, Or.inr hYgt, absurd rfl hne],
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hmem_Icc {S : Finset (Finset ι)} (hsub : S ⊆ Y.powerset) {L : Finset ι}
      (hL : L ∈ insert Y S) : L ∈ Finset.Icc ∅ Y := (Finset.mem_insert.mp hL).elim
    (fun h ↦ Finset.mem_Icc.mpr ⟨Finset.empty_subset L, h.le⟩)
    fun h ↦ Finset.mem_Icc.mpr ⟨Finset.empty_subset L, Finset.mem_powerset.mp (hsub h)⟩
  have hch_ins {S : Finset (Finset ι)} (hsub : S ⊆ Y.powerset)
      (hchain : IsChain (· < ·) (S : Set (Finset ι))) (hneY : ∀ L ∈ S, L ≠ Y) :
      IsChain (· < ·) ((insert Y S : Finset (Finset ι)) : Set (Finset ι)) :=
    Finset.coe_insert Y S ▸ hchain.insert fun L hL _ ↦
      Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (hsub hL), hneY L hL⟩)
  have hY_not {S : Finset (Finset ι)} (hS : S ∈ validChainsIn Y) : Y ∉ S := fun h ↦
    (mem_validChainsIn.mp hS).2.2.2 Y h rfl
  have hV1 : ((validChainsIn Y).filter fun S ↦ ∅ ∈ S).card = allC.card := by
    refine Finset.card_bij (fun S _ ↦ insert Y S) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      (fun C hC ↦ ?_)
    · obtain ⟨hsub, _, hchain, hneY⟩ := mem_validChainsIn.mp (Finset.mem_filter.mp hS).1
      exact PosetChain.mem_strictChainFinsetsIcc.mpr ⟨fun _ hL ↦ hmem_Icc hsub hL,
        hch_ins hsub hchain hneY, Finset.mem_insert_of_mem (Finset.mem_filter.mp hS).2,
        Finset.mem_insert_self _ _⟩
    · have h := congrArg (fun C ↦ C.erase Y) heq
      rwa [Finset.erase_insert (hY_not (Finset.mem_filter.mp hS₁).1),
        Finset.erase_insert (hY_not (Finset.mem_filter.mp hS₂).1)] at h
    · have hC' := PosetChain.mem_strictChainFinsetsIcc.mp hC
      refine ⟨C.erase Y, Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr ⟨fun L hL ↦
        Finset.mem_powerset.mpr (Finset.mem_Icc.mp (hC'.1 (Finset.mem_of_mem_erase hL))).2,
        ⟨∅, Finset.mem_erase.mpr ⟨hYne, hC'.2.2.1⟩⟩,
        hC'.2.1.mono (Finset.coe_subset.2 (Finset.erase_subset Y C)),
        fun L hL ↦ (Finset.mem_erase.mp hL).1⟩, Finset.mem_erase.mpr ⟨hYne, hC'.2.2.1⟩⟩,
        Finset.insert_erase hC'.2.2.2⟩
  have hV0 : ((validChainsIn Y).filter fun S ↦ ∅ ∉ S).card = (allC.erase {∅, Y}).card := by
    refine Finset.card_bij (fun S _ ↦ insert ∅ (insert Y S)) (fun S hS ↦ ?_)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨hsub, ⟨L₀, hL₀⟩, hchain, hneY⟩ := mem_validChainsIn.mp (Finset.mem_filter.mp hS).1
      have h0S : (∅ : Finset ι) ∉ S := (Finset.mem_filter.mp hS).2
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, PosetChain.mem_strictChainFinsetsIcc.mpr ⟨?_, ?_,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
      · rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem hL₀) : L₀ ∈ ({∅, Y} : Finset (Finset ι))) with h | h
        exacts [h0S (h ▸ hL₀), hneY L₀ hL₀ (Finset.mem_singleton.mp h)]
      · intro L hL; rcases Finset.mem_insert.mp hL with rfl | hL
        exacts [Finset.mem_Icc.mpr ⟨le_rfl, Finset.empty_subset Y⟩, hmem_Icc hsub hL]
      · rw [Finset.coe_insert]; refine (hch_ins hsub hchain hneY).insert fun L hL _ ↦ Or.inl ?_
        rcases Finset.mem_insert.mp hL with rfl | hLS
        exacts [hYgt,
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset L, fun h ↦ h0S (h ▸ hLS)⟩]
    · have h01 := (Finset.mem_filter.mp hS₁).2; have h02 := (Finset.mem_filter.mp hS₂).2
      have h := congrArg (fun C ↦ (C.erase ∅).erase Y) heq
      rwa [Finset.erase_insert (by simp [h01, hYne]),
        Finset.erase_insert (hY_not (Finset.mem_filter.mp hS₁).1),
        Finset.erase_insert (by simp [h02, hYne]),
        Finset.erase_insert (hY_not (Finset.mem_filter.mp hS₂).1)] at h
    · obtain ⟨hne, hCall⟩ := Finset.mem_erase.mp hC
      have hC' := PosetChain.mem_strictChainFinsetsIcc.mp hCall
      have hSne : ((C.erase Y).erase ∅).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hne
        ext L; rw [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hLC ↦ by_contra fun hnot ↦ Finset.notMem_empty L (hempty ▸ Finset.mem_erase.mpr
          ⟨(not_or.mp hnot).1, Finset.mem_erase.mpr ⟨(not_or.mp hnot).2, hLC⟩⟩),
          fun hL ↦ hL.elim (· ▸ hC'.2.2.1) (· ▸ hC'.2.2.2)⟩
      refine ⟨(C.erase Y).erase ∅, Finset.mem_filter.mpr ⟨mem_validChainsIn.mpr ⟨fun L hL ↦
        Finset.mem_powerset.mpr (Finset.mem_Icc.mp (hC'.1 (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hL)))).2, hSne, hC'.2.1.mono (Finset.coe_subset.2
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))),
        fun L hL ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hL).2).1⟩,
        Finset.notMem_erase _ _⟩, ?_⟩
      ext L; by_cases hLY : L = Y <;> by_cases hL0 : L = ∅ <;>
        simp [hLY, hL0, hC'.2.2.1, hC'.2.2.2]
  have hall_card : allC.card = Nat.orderedBell Y.card := by
    simpa [allC, Finset.sdiff_empty] using
      PosetChain.card_strictChainFinsetsIcc_finset (Finset.empty_subset Y)
  have hsplit := (Finset.card_filter_add_card_filter_not (s := validChainsIn Y)
    (p := fun S ↦ ∅ ∈ S)).symm
  have hpos : 1 ≤ allC.card := hall_card ▸ Nat.orderedBell_pos Y.card
  rw [hsplit, hV1, hV0, Finset.card_erase_of_mem hpair_mem, hall_card]; omega

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma isCompletelyMeetIrred_twoHi_eq_bot (μ : CmPoset hilbertLanguage TwoHi.{w}) :
    μ.1 = ⊥ :=
  (isSimpleStructure_twoHi.eq_bot_or_eq_top μ.1).resolve_right μ.2.ne_top

private lemma linear_cmPoset_of_boundedWidth_one {A : Type w} [hilbertLanguage.Structure A]
    (hw : cmPosetBoundedWidth A 1) {lb μ₁ μ₂ : CmPoset hilbertLanguage A}
    (h1 : lb ≤ μ₁) (h2 : lb ≤ μ₂) : μ₁ ≤ μ₂ ∨ μ₂ ≤ μ₁ := by
  rw [cmPosetBoundedWidth_def] at hw; by_contra hno; rw [not_or] at hno
  have hm := hw 2 ![μ₁, μ₂] lb (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ by
    fin_cases i <;> fin_cases j; exacts [absurd rfl hij, hno.1, hno.2, absurd rfl hij]
  omega

private lemma cmPosetBoundedWidth_of_linear {A : Type w} [hilbertLanguage.Structure A]
    (hlin : ∀ μ₁ μ₂ : CmPoset hilbertLanguage A, μ₁ ≤ μ₂ ∨ μ₂ ≤ μ₁) :
    cmPosetBoundedWidth A 1 := by
  rw [cmPosetBoundedWidth_def]; intro m f _ _ hpw; by_contra hm; have h2 : 2 ≤ m := by omega
  rcases hlin (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) with h12 | h21
  exacts [hpw (fun h ↦ by cases h) h12, hpw (fun h ↦ by cases h) h21]

private lemma nontrivial_varHbk_one : ∃ A ∈ varHbk.{w} 1, Nontrivial A := by
  have htwoHi : Bundled.of (c := hilbertLanguage.Structure) TwoHi.{w} ∈ varHi.{w} :=
    (@mem_varHi_iff (Bundled.of TwoHi.{w})).mpr
      (instIsHilbertStructureOfHilbertStructure TwoHi.{w})
  refine ⟨Bundled.of TwoHi.{w}, (mem_varHbk_iff_cmPosetBoundedWidth htwoHi 1).mpr
    (cmPosetBoundedWidth_of_linear fun μ₁ μ₂ ↦ Or.inl (Subtype.mk_le_mk.mpr
      ((isCompletelyMeetIrred_twoHi_eq_bot μ₁).trans
        (isCompletelyMeetIrred_twoHi_eq_bot μ₂).symm).le)), TwoHi.instNontrivial⟩

/-- Every bounded-width Hilbert variety is contained in `varHi`. -/
lemma varHbk_subset_varHi (k : ℕ) : varHbk.{w} k ⊆ varHi.{w} :=
  varHbk_def k ▸ Set.inter_subset_left

private lemma free1_mem (n : ℕ) :
    Bundled.of (c := hilbertLanguage.Structure) (FreeHi (varHbk.{w} 1) n) ∈ varHi.{w} :=
  freeAlgebra_mem_varHi (isEquationalVariety_varHbk.{w} 1) (varHbk_subset_varHi 1) n

private lemma free1_bw (n : ℕ) : cmPosetBoundedWidth (FreeHi (varHbk.{w} 1) n) 1 :=
  (mem_varHbk_iff_cmPosetBoundedWidth (free1_mem.{w} n) 1).mp
    (freeAlgebra_mem_of_variety (isEquationalVariety_varHbk.{w} 1) n)

private lemma isCompletelyMeetIrred_correspondence_symm' {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) {ν : L.Congruence c.Quotient}
    (hν : IsCompletelyMeetIrred ν) :
    IsCompletelyMeetIrred ((c.correspondence).symm ν).1 := by
  rw [isCompletelyMeetIrred_iff_lt_sInf] at hν ⊢
  refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hν.not_ge ?_
  rw [← c.correspondence.symm.le_iff_le]
  refine Subtype.coe_le_coe.mp (le_trans (le_sInf fun b (hb : _ < b) ↦ ?_) hs)
  have hlt : ν < c.correspondence ⟨b, (c.correspondence.symm ν).2.trans hb.le⟩ :=
    c.correspondence.symm.lt_iff_lt.mp (by rwa [c.correspondence.symm_apply_apply])
  exact (c.correspondence.symm.monotone (sInf_le (s := {η | ν < η}) hlt)).trans_eq
    (c.correspondence.symm_apply_apply _)

private lemma cmPoset_masting_linear {A : Type w} [HilbertAlgebra A]
    (hlin : ∀ α β : @CmPoset hilbertLanguage A (hilbertStructure A), α ≤ β ∨ β ≤ α) :
    ∀ η₁ η₂ : @CmPoset hilbertLanguage (Masting A) (hilbertStructure (Masting A)),
      η₁ ≤ η₂ ∨ η₂ ≤ η₁ := by
  let _ := hilbertStructure A; let _ := hilbertStructure (Masting A)
  let qFun : Masting A → A := fun x ↦ match x.toOption with | none => ⊤ | some a => a
  have hq_of (a : A) : qFun (Masting.of a) = a := by dsimp [qFun]; rw [Masting.toOption_of]
  have hq_top : qFun (⊤ : Masting A) = ⊤ := rfl
  have hq_op : qFun (Masting.op : Masting A) = ⊤ := by dsimp [qFun]; rw [Masting.toOption_op]
  let q : Masting A →[hilbertLanguage] A := ⟨qFun, fun {_} fn xs ↦ by
    cases fn
    · exact hq_top
    · change qFun (xs 0 ⇨ xs 1) = qFun (xs 0) ⇨ qFun (xs 1)
      rcases Masting.eq_top_or_exists_of (xs 0) with h0 | ⟨a, h0⟩ <;>
        rcases Masting.eq_top_or_exists_of (xs 1) with h1 | ⟨b, h1⟩
      · simp [h0, h1, hq_top, HilbertAlgebra.himp_self]
      · simp [h0, h1, hq_top, hq_of, HilbertAlgebra.top_himp]
      · simp [h0, h1, hq_top, HilbertAlgebra.himp_top]
      · rw [h0, h1, hq_of, hq_of]; let _ := Classical.propDecidable; rw [Masting.of_himp_of]
        by_cases hab : a ⇨ b = ⊤ <;> simp [hab, hq_top, hq_of],
    fun r _ ↦ isEmptyElim r⟩
  have hq_of_q (a : A) : q (Masting.of a) = a := hq_of a
  have hq_bij (x y : Masting A) :
      q x = q y → x = y ∨ (x = ⊤ ∧ y = Masting.op) ∨ (x = Masting.op ∧ y = ⊤) := fun hxy ↦ by
    rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;>
      rcases Masting.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, (hq_top.symm.trans (hxy.trans (hq_of_q b))) ▸
        (Masting.of_def ⊤).trans Masting.op_def.symm⟩)
    · exact Or.inr (Or.inr ⟨((hq_of_q a).symm.trans (hxy.trans hq_top)) ▸
        (Masting.of_def ⊤).trans Masting.op_def.symm, rfl⟩)
    · exact Or.inl (congrArg Masting.of ((hq_of_q a).symm.trans (hxy.trans (hq_of_q b))))
  obtain ⟨mon, hmon⟩ :=
    isSubdirectlyIrreducible_iff_exists_monolith.mp (isSubdirectlyIrreducible_masting_hilbert A)
  have hker_ne : Congruence.ker q ≠ ⊥ := fun hbot ↦ Masting.op_ne_top.symm <|
    Congruence.bot_rel.mp (hbot ▸ (Congruence.ker_rel q).mpr (hq_top.trans hq_op.symm))
  have hmon_op : mon (⊤ : Masting A) Masting.op := by
    by_contra hnot; apply hmon.ne_bot
    refine isOneRegularOn_hilbertAlgebra (Masting A) mon ⊥ fun x ↦ ?_
    rw [Congruence.bot_rel, oneVal_hi (Masting A)]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ mon.refl _⟩
    rcases hq_bij x ⊤ (hmon.le_of_ne_bot hker_ne (mon.symm hx)) with rfl | ⟨_, htop⟩ | ⟨rfl, _⟩
    exacts [rfl, absurd htop Masting.op_ne_top.symm, absurd hx hnot]
  have hker_le : ∀ {c : hilbertLanguage.Congruence (Masting A)}, c ≠ ⊥ → Congruence.ker q ≤ c :=
    fun {c} hc x y hxy ↦ by
      rcases hq_bij x y ((Congruence.ker_rel q).mp hxy) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [c.refl _, hmon.le_of_ne_bot hc hmon_op, c.symm (hmon.le_of_ne_bot hc hmon_op)]
  let toA (c : hilbertLanguage.Congruence (Masting A)) (hc : Congruence.ker q ≤ c) :
      hilbertLanguage.Congruence A :=
    { r := fun a b ↦ c (Masting.of a) (Masting.of b)
      iseqv := ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h1 h2 ↦ c.trans h1 h2⟩
      fun_equiv' := fun {m} f {xs ys} h ↦ by
        refine c.trans (hc ((Congruence.ker_rel q).mpr ?_))
          (c.trans (c.fun_equiv f h) (hc ((Congruence.ker_rel q).mpr ?_))) <;>
          rw [hq_of_q, q.map_fun] <;> exact congrArg (Structure.funMap f)
            (funext fun _ ↦ by first | exact (hq_of_q _).symm | exact hq_of_q _) }
  have h_push (η : CmPoset hilbertLanguage (Masting A)) (hη : Congruence.ker q ≤ η.1) :
      IsCompletelyMeetIrred (toA η.1 hη) := (isCompletelyMeetIrred_iff).mpr fun S hS ↦ by
    let T : Set (hilbertLanguage.Congruence (Masting A)) := {c | ∃ d ∈ S, c = Congruence.comap q d}
    have hT_eq : sInf T = η.1 := Congruence.ext fun x y ↦ by
      have hx : η.1 x (Masting.of (q x)) := hη ((Congruence.ker_rel q).mpr (hq_of_q (q x)).symm)
      have hy : η.1 y (Masting.of (q y)) := hη ((Congruence.ker_rel q).mpr (hq_of_q (q y)).symm)
      rw [Congruence.sInf_rel, show η.1 x y ↔ toA η.1 hη (q x) (q y) from
        ⟨fun h ↦ η.1.trans (η.1.symm hx) (η.1.trans h hy),
          fun h ↦ η.1.trans hx (η.1.trans h (η.1.symm hy))⟩, ← hS, Congruence.sInf_rel]
      exact ⟨fun h d hd ↦ h _ ⟨d, hd, rfl⟩, fun h c ⟨d, hd, hc⟩ ↦ hc ▸ h d hd⟩
    obtain ⟨d, hdS, hc_eq⟩ := (isCompletelyMeetIrred_iff.mp η.2) T hT_eq
    exact (Congruence.ext fun a b ↦ by
      change η.1 (Masting.of a) (Masting.of b) ↔ d a b
      rw [hc_eq, Congruence.comap_rel, hq_of_q, hq_of_q] : toA η.1 hη = d) ▸ hdS
  intro η₁ η₂
  by_cases h1 : η₁.1 = ⊥; · exact Or.inl (Subtype.mk_le_mk.mpr (h1 ▸ bot_le))
  by_cases h2 : η₂.1 = ⊥; · exact Or.inr (Subtype.mk_le_mk.mpr (h2 ▸ bot_le))
  have hk1 := hker_le h1; have hk2 := hker_le h2
  have hle_iff (μ₁ μ₂ : hilbertLanguage.Congruence (Masting A)) (hμ₁ : Congruence.ker q ≤ μ₁)
      (hμ₂ : Congruence.ker q ≤ μ₂) : toA μ₁ hμ₁ ≤ toA μ₂ hμ₂ → μ₁ ≤ μ₂ := fun hle x y hxy ↦
    μ₂.trans (hμ₂ ((Congruence.ker_rel q).mpr (hq_of_q (q x)).symm))
      (μ₂.trans (hle (μ₁.trans (hμ₁ ((Congruence.ker_rel q).mpr (hq_of_q (q x))))
        (μ₁.trans hxy (hμ₁ ((Congruence.ker_rel q).mpr (hq_of_q (q y)).symm)))))
        (hμ₂ ((Congruence.ker_rel q).mpr (hq_of_q (q y)))))
  rcases hlin ⟨toA η₁.1 hk1, h_push η₁ hk1⟩ ⟨toA η₂.1 hk2, h_push η₂ hk2⟩ with h12 | h21
  exacts [Or.inl (Subtype.mk_le_mk.mpr (hle_iff _ _ hk1 hk2 h12)),
    Or.inr (Subtype.mk_le_mk.mpr (hle_iff _ _ hk2 hk1 h21))]

/-- Finset of generator indices where a congruence evaluates to `1`. -/
noncomputable def oneFinset {n : ℕ}
    (c : hilbertLanguage.Congruence (FreeHi (varHbk.{w} 1) n)) : Finset (Fin n) := by
  classical exact (freeOneSetHi c).toFinset

/-- Membership characterization for `oneFinset`. -/
lemma mem_oneFinset {n : ℕ}
    {c : hilbertLanguage.Congruence (FreeHi (varHbk.{w} 1) n)} {i : Fin n} :
    i ∈ oneFinset c ↔ i ∈ freeOneSetHi c := by classical simp [oneFinset]

/-- Strict chain of `oneFinset`s above a completely meet-irreducible congruence. -/
noncomputable def chainOfCm {n : ℕ}
    (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] : Finset (Finset (Fin n)) :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun ν : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
    μ ≤ ν).image fun ν ↦ oneFinset ν.1

/-- Membership characterization for `chainOfCm`. -/
lemma mem_chainOfCm (n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    {μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)} {L : Finset (Fin n)} :
    L ∈ chainOfCm μ ↔
      ∃ ν : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n), μ ≤ ν ∧ oneFinset ν.1 = L := by
  classical simp only [chainOfCm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma freeOneSetHi_mono {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    {μ ν : CmPoset hilbertLanguage (FreeHi V n)} (hμν : μ ≤ ν) :
    freeOneSetHi μ.1 ⊆ freeOneSetHi ν.1 := fun _ hi ↦
  mem_freeOneSetHi_iff.mpr (hμν (mem_freeOneSetHi_iff.mp hi))

private lemma freeOneSetHi_ssubset_of_lt {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) {n : ℕ}
    {μ ν : CmPoset hilbertLanguage (FreeHi V n)} (hμν : μ < ν) :
    freeOneSetHi μ.1 ⊂ freeOneSetHi ν.1 := by
  have _ := finite_freeAlgebra_hi hV hVsub n
  let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi V n)
  refine ⟨freeOneSetHi_mono hμν.le, fun hsub ↦ ?_⟩
  have h1 := Order.one_le_posetPointDepth ν; have h2 := Order.posetPointDepth_strict_anti hμν
  obtain ⟨_, _, _, _, hsep, _⟩ := ((lem_layers_gen_hi hV hVsub n).1
    (Order.posetPointDepth μ) (by omega)).2 μ (Order.mem_depthLayer_iff.mpr rfl)
  obtain ⟨i, hiν, hiμ⟩ := hsep ν hμν; exact hiμ (hsub hiν)

/-- Strict monotonicity of `oneFinset` on `CmPoset`. -/
lemma oneFinset_lt_of_lt {n : ℕ}
    {μ ν : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)} (hμν : μ < ν) :
    oneFinset μ.1 < oneFinset ν.1 := by
  have hss := freeOneSetHi_ssubset_of_lt (isEquationalVariety_varHbk.{w} 1)
    (varHbk_subset_varHi 1) hμν
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hi ↦ mem_oneFinset.mpr (hss.1 (mem_oneFinset.mp hi)), fun heq ↦ hss.ne <|
      Set.ext fun i ↦ by simpa only [mem_oneFinset] using Finset.ext_iff.mp heq i⟩

/-- Every `chainOfCm μ` lies in `validChainsIn Finset.univ`. -/
lemma chainOfCm_mem_validChainsIn {n : ℕ}
    (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] :
    chainOfCm μ ∈ validChainsIn (Finset.univ : Finset (Fin n)) := by
  classical
  refine mem_validChainsIn.mpr ⟨fun L _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ L),
    ⟨_, (mem_chainOfCm n).mpr ⟨μ, le_rfl, rfl⟩⟩, fun L₁ hL₁ L₂ hL₂ hne ↦ ?_, fun L hL huniv ↦ ?_⟩
  · obtain ⟨ν₁, h1, rfl⟩ := (mem_chainOfCm n).mp hL₁
    obtain ⟨ν₂, h2, rfl⟩ := (mem_chainOfCm n).mp hL₂
    rcases linear_cmPoset_of_boundedWidth_one (free1_bw.{w} n) h1 h2 with h12 | h21
    · rcases eq_or_lt_of_le h12 with rfl | hlt
      exacts [absurd rfl hne, Or.inl (oneFinset_lt_of_lt hlt)]
    · rcases eq_or_lt_of_le h21 with rfl | hlt
      exacts [absurd rfl hne, Or.inr (oneFinset_lt_of_lt hlt)]
  · obtain ⟨ν, _, rfl⟩ := (mem_chainOfCm n).mp hL
    exact ν.2.ne_top <| hi_congruence_eq_top_of_one_iot (free1_mem.{w} n) ν.1 fun i ↦ by
      rw [← mem_freeOneSetHi_iff, ← mem_oneFinset, huniv]; exact Finset.mem_univ i

private lemma exists_min_of_gt_boundedWidth_one {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))
    (hdepth : 2 ≤ Order.posetPointDepth μ) :
    ∃ ν₀ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n),
      μ < ν₀ ∧ (∀ ν, μ < ν ↔ ν₀ ≤ ν) ∧
      Order.posetPointDepth ν₀ = Order.posetPointDepth μ - 1 := by
  classical
  let T := Finset.univ.filter fun ν : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦ μ < ν
  have hTne : T.Nonempty := let ⟨ν, hμν, _⟩ := exists_gt_posetPointDepth_pred hdepth rfl
    ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hμν⟩⟩
  obtain ⟨ν₀, hν₀T, hν₀min⟩ := T.exists_minimal hTne
  have hμν₀ : μ < ν₀ := (Finset.mem_filter.mp hν₀T).2
  have hiff : ∀ ν, μ < ν ↔ ν₀ ≤ ν := fun ν ↦ ⟨fun hμν ↦ by
    rcases linear_cmPoset_of_boundedWidth_one (free1_bw.{w} n) hμν₀.le hμν.le with h | h
    exacts [h, hν₀min (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hμν⟩) h],
    fun hle ↦ lt_of_lt_of_le hμν₀ hle⟩
  refine ⟨ν₀, hμν₀, hiff, le_antisymm ?_ ?_⟩
  · have := Order.posetPointDepth_strict_anti hμν₀; omega
  · obtain ⟨_, ⟨ν₁, hμν₁, hν₁_layer⟩, _⟩ := ((lem_layers_gen_hi (isEquationalVariety_varHbk.{w} 1)
      (varHbk_subset_varHi 1) n).1 (Order.posetPointDepth μ) hdepth).2 μ
      (Order.mem_depthLayer_iff.mpr rfl)
    rw [Order.mem_depthLayer_iff] at hν₁_layer
    exact hν₁_layer ▸ Order.posetPointDepth_antitone ((hiff ν₁).mp hμν₁)

private lemma chainOfCm_eq_singleton {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    {μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)}
    (h1 : Order.posetPointDepth μ = 1) : chainOfCm μ = {oneFinset μ.1} := by
  classical ext L; rw [mem_chainOfCm n, Finset.mem_singleton]
  refine ⟨fun ⟨ν, hμν, hL⟩ ↦ ?_, fun h ↦ ⟨μ, le_rfl, h.symm⟩⟩
  rcases eq_or_lt_of_le hμν with rfl | hlt; · exact hL.symm
  have := Order.posetPointDepth_strict_anti hlt; have := Order.one_le_posetPointDepth ν; omega

private lemma chainOfCm_eq_insert {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    {μ ν₀ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)}
    (hμν₀ : μ < ν₀) (hiff : ∀ ν, μ < ν ↔ ν₀ ≤ ν) :
    chainOfCm μ = insert (oneFinset μ.1) (chainOfCm ν₀) ∧
    oneFinset μ.1 ∉ chainOfCm ν₀ ∧
    (chainOfCm μ).erase (oneFinset μ.1) = chainOfCm ν₀ := by
  classical
  have heq : chainOfCm μ = insert (oneFinset μ.1) (chainOfCm ν₀) := by
    ext L; rw [Finset.mem_insert, mem_chainOfCm n, mem_chainOfCm n]
    exact ⟨fun ⟨ν, hμν, hL⟩ ↦ (eq_or_lt_of_le hμν).elim (fun h ↦ Or.inl (h ▸ hL.symm))
        fun hlt ↦ Or.inr ⟨ν, (hiff ν).mp hlt, hL⟩,
      fun h ↦ h.elim (fun hL ↦ ⟨μ, le_rfl, hL.symm⟩) fun ⟨ν, hν₀ν, hL⟩ ↦
        ⟨ν, hμν₀.le.trans hν₀ν, hL⟩⟩
  have hnot : oneFinset μ.1 ∉ chainOfCm ν₀ := fun hmem ↦ by
    obtain ⟨ν, hν₀ν, hL⟩ := (mem_chainOfCm n).mp hmem
    have hlt := oneFinset_lt_of_lt (lt_of_lt_of_le hμν₀ hν₀ν)
    rw [hL] at hlt; exact lt_irrefl _ hlt
  exact ⟨heq, hnot, by rw [heq, Finset.erase_insert hnot]⟩

private lemma muNextHi_congr {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    {G₁ G₂ : UpperSet (CmPoset hilbertLanguage (FreeHi V n))} (hG : G₁ = G₂)
    {L₁ L₂ : Set (Fin n)} (hL : L₁ = L₂)
    (h1 : let γ := ⨅ μ ∈ (G₁ : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
      let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V)
    (h2 : let γ := ⨅ μ ∈ (G₂ : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
      let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) :
    muNextHi hF G₁ L₁ h1 = muNextHi hF G₂ L₂ h2 := by subst hG hL; rfl

private lemma chainOfCm_card_eq_posetPointDepth {n : ℕ}
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))]
    (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :
    (chainOfCm μ).card = Order.posetPointDepth μ := by
  classical
  have hstrong : ∀ (k : ℕ) (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)),
      Order.posetPointDepth μ = k → (chainOfCm μ).card = k := by
    intro k; induction k with
    | zero => intro μ hk; have := Order.one_le_posetPointDepth μ; omega
    | succ k ih =>
      intro μ hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [chainOfCm_eq_singleton hk, Finset.card_singleton]
      · obtain ⟨ν₀, hμν₀, hiff, hdepthν₀⟩ := exists_min_of_gt_boundedWidth_one μ (by omega)
        obtain ⟨hins, hnot, _⟩ := chainOfCm_eq_insert hμν₀ hiff
        rw [hins, Finset.card_insert_of_notMem hnot, ih ν₀ (by rw [hdepthν₀, hk]; omega)]
  exact hstrong (Order.posetPointDepth μ) μ rfl

/-- Injectivity of `chainOfCm` on `CmPoset`. -/
lemma chainOfCm_injective (n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] :
    Function.Injective (fun μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) ↦
      chainOfCm μ) := by
  classical
  let hV := isEquationalVariety_varHbk.{w} 1; let hVsub := varHbk_subset_varHi.{w} 1
  let hnt := nontrivial_varHbk_one.{w}
  have hstrong : ∀ (k : ℕ) (μ₁ μ₂ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)),
      Order.posetPointDepth μ₁ = k → chainOfCm μ₁ = chainOfCm μ₂ → μ₁ = μ₂ := by
    intro k; induction k with
    | zero => intro μ₁ _ hk _; have := Order.one_le_posetPointDepth μ₁; omega
    | succ k ih =>
      intro μ₁ μ₂ hk hceq
      have hdepth_eq : Order.posetPointDepth μ₁ = Order.posetPointDepth μ₂ := by
        rw [← chainOfCm_card_eq_posetPointDepth μ₁, ← chainOfCm_card_eq_posetPointDepth μ₂, hceq]
      have hmin {μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)} {L : Finset (Fin n)}
          (hL : L ∈ chainOfCm μ) : oneFinset μ.1 ≤ L := by
        obtain ⟨ν, hle, rfl⟩ := (mem_chainOfCm n).mp hL
        rcases eq_or_lt_of_le hle with rfl | hlt; exacts [le_rfl, (oneFinset_lt_of_lt hlt).le]
      have hL_fin_eq : oneFinset μ₁.1 = oneFinset μ₂.1 := le_antisymm
        (hmin (hceq ▸ (mem_chainOfCm n).mpr ⟨μ₂, le_rfl, rfl⟩))
        (hmin (hceq.symm ▸ (mem_chainOfCm n).mpr ⟨μ₁, le_rfl, rfl⟩))
      have hL_eq : freeOneSetHi μ₁.1 = freeOneSetHi μ₂.1 :=
        Set.ext fun i ↦ by simpa only [mem_oneFinset] using Finset.ext_iff.mp hL_fin_eq i
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hP1 := (lem_P1_hi hV hVsub hnt n).1
        have hJ_eq (μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) (J : Set (Fin n))
            (hJ : μ.1 = muLayer1Hi (varHbk.{w} 1) hV hVsub hnt n J) : freeOneSetHi μ.1 = J :=
          Set.ext fun i ↦ (mem_freeOneSetHi_iff).trans
            (hJ ▸ muLayer1Hi_one_iot_iff hV hVsub hnt J i)
        obtain ⟨J₁, _, hJ1⟩ := hP1 ▸ Order.mem_depthLayer_iff.mpr hk
        obtain ⟨J₂, _, hJ2⟩ := hP1 ▸ Order.mem_depthLayer_iff.mpr (hdepth_eq ▸ hk)
        exact Subtype.ext (by rw [hJ1, hJ2, ← hJ_eq μ₁ J₁ hJ1, ← hJ_eq μ₂ J₂ hJ2, hL_eq])
      · have hk2 : 2 ≤ k + 1 := by omega
        obtain ⟨ν₁, hμν₁, hiff₁, hd₁⟩ := exists_min_of_gt_boundedWidth_one μ₁ (hk ▸ hk2)
        obtain ⟨ν₂, hμν₂, hiff₂, _⟩ := exists_min_of_gt_boundedWidth_one μ₂ (hdepth_eq ▸ hk ▸ hk2)
        have hν_eq : ν₁ = ν₂ := ih ν₁ ν₂ (by rw [hd₁, hk]; omega) <| by
          rw [← (chainOfCm_eq_insert hμν₁ hiff₁).2.2, ← (chainOfCm_eq_insert hμν₂ hiff₂).2.2,
            hceq, hL_fin_eq]
        have hgen := (lem_layers_gen_hi hV hVsub n).1
        obtain ⟨_, _, _, _, _, hMast1, hμ1_eq⟩ :=
          (hgen (k + 1) hk2).2 μ₁ (Order.mem_depthLayer_iff.mpr hk)
        obtain ⟨_, _, _, _, _, hMast2, hμ2_eq⟩ :=
          (hgen (k + 1) hk2).2 μ₂ (Order.mem_depthLayer_iff.mpr (hdepth_eq ▸ hk))
        have hG_eq : (⟨{ν | μ₁ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ :
              UpperSet (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))) =
            ⟨{ν | μ₂ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩ := by
          ext ν; change μ₁ < ν ↔ μ₂ < ν; rw [hiff₁ ν, hiff₂ ν, hν_eq]
        exact Subtype.ext
          (hμ1_eq.trans ((muNextHi_congr _ hG_eq hL_eq hMast1 hMast2).trans hμ2_eq.symm))
  exact fun μ₁ μ₂ h ↦ hstrong (Order.posetPointDepth μ₁) μ₁ μ₂ rfl h

private lemma masting_quot_mem_varHbk_one {n : ℕ}
    (ν₀ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) :
    let hF := free1_mem.{w} n
    let _ := quotHilbertAlgebra hF ν₀.1; let _ := hilbertStructure (Masting ν₀.1.Quotient)
    Bundled.of (c := hilbertLanguage.Structure) (Masting ν₀.1.Quotient) ∈ varHbk.{w} 1 := by
  intro hF _ _
  have hlin_quot : ∀ α β : @CmPoset hilbertLanguage ν₀.1.Quotient ν₀.1.instStructureQuotient,
      α ≤ β ∨ β ≤ α := fun α β ↦ by
    let a : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) :=
      ⟨(ν₀.1.correspondence.symm α.1).1, isCompletelyMeetIrred_correspondence_symm' ν₀.1 α.2⟩
    let b : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) :=
      ⟨(ν₀.1.correspondence.symm β.1).1, isCompletelyMeetIrred_correspondence_symm' ν₀.1 β.2⟩
    rcases linear_cmPoset_of_boundedWidth_one (free1_bw.{w} n) (lb := ν₀) (μ₁ := a) (μ₂ := b)
        (Subtype.mk_le_mk.mpr (ν₀.1.correspondence.symm α.1).2)
        (Subtype.mk_le_mk.mpr (ν₀.1.correspondence.symm β.1).2) with hab | hba
    exacts [Or.inl ((ν₀.1.correspondence.symm.map_rel_iff).mp (Subtype.mk_le_mk.mpr hab)),
      Or.inr ((ν₀.1.correspondence.symm.map_rel_iff).mp (Subtype.mk_le_mk.mpr hba))]
  rw [← hilbertStructure_quotHilbertAlgebra hF ν₀.1] at hlin_quot
  rw [mem_varHbk_iff_cmPosetBoundedWidth (mastingQuot_mem_varHi hF ν₀.1) 1]
  exact cmPosetBoundedWidth_of_linear (cmPoset_masting_linear hlin_quot)

/-- Surjectivity of `chainOfCm` onto `validChainsIn Finset.univ`. -/
lemma chainOfCm_surjective {n : ℕ}
    {S : Finset (Finset (Fin n))} (hS : S ∈ validChainsIn (Finset.univ : Finset (Fin n)))
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] :
    ∃ μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n), chainOfCm μ = S := by
  classical
  let hV := isEquationalVariety_varHbk.{w} 1; let hVsub := varHbk_subset_varHi.{w} 1
  let hnt := nontrivial_varHbk_one.{w}
  have hstrong : ∀ m : ℕ, ∀ S : Finset (Finset (Fin n)), S.card = m →
      S ∈ validChainsIn (Finset.univ : Finset (Fin n)) →
      ∃ μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n), chainOfCm μ = S := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hcard hSv
      obtain ⟨_, hSne, hSchain, hSneUniv⟩ := mem_validChainsIn.mp hSv
      have hm_pos : 1 ≤ m := by rw [← hcard]; exact hSne.card_pos
      obtain ⟨L, hLS, hLmin⟩ := S.exists_minimal hSne
      have hLmin_le : ∀ M ∈ S, L ≤ M := fun M hMS ↦ by
        by_cases heq : L = M; · exact heq.le
        rcases hSchain hLS hMS heq with hlt | hgt
        exacts [hlt.le, absurd hgt.le fun h ↦ heq (le_antisymm (hLmin hMS h) h)]
      rcases eq_or_lt_of_le hm_pos with hm1 | hm2
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard.trans hm1.symm)
        rw [hx] at hLS; rw [← Finset.mem_singleton.mp hLS] at hx
        have hJ_ne : (L : Set (Fin n)) ≠ Set.univ := fun heq ↦
          hSneUniv L (hx ▸ Finset.mem_singleton_self L)
            (Finset.ext fun i ↦ by simpa using Set.ext_iff.mp heq i)
        let μ : CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n) :=
          ⟨muLayer1Hi (varHbk.{w} 1) hV hVsub hnt n (L : Set (Fin n)),
            muLayer1Hi_isCompletelyMeetIrred hV hVsub hnt hJ_ne⟩
        have hdepth1 : Order.posetPointDepth μ = 1 :=
          Order.mem_depthLayer_iff.mp <| muLayer1Hi_mem_depthLayer_one hV hVsub hnt hJ_ne
        have hone : oneFinset μ.1 = L := Finset.ext fun i ↦ by
          rw [mem_oneFinset, mem_freeOneSetHi_iff]
          exact (muLayer1Hi_one_iot_iff hV hVsub hnt (L : Set (Fin n)) i).trans Finset.mem_coe
        exact ⟨μ, by rw [chainOfCm_eq_singleton hdepth1, hone, hx]⟩
      · let S' := S.erase L
        have hS'ne : S'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hLS, hcard]; omega
        obtain ⟨ν₀, hν₀⟩ := ih (m - 1) (by omega) S' (by rw [Finset.card_erase_of_mem hLS, hcard])
          (mem_validChainsIn.mpr ⟨fun M _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ M), hS'ne,
            hSchain.mono (Finset.coe_subset.2 (Finset.erase_subset L S)),
            fun M hM ↦ hSneUniv M (Finset.mem_of_mem_erase hM)⟩)
        let k := Order.posetPointDepth ν₀ + 1
        have hk : 2 ≤ k := by have := Order.one_le_posetPointDepth ν₀; omega
        let C := CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)
        let G : UpperSet C := UpperSet.Ici ν₀; let γ := ⨅ ν ∈ (G : Set C), ν.1
        have hγ_eq : γ = ν₀.1 := le_antisymm (iInf₂_le ν₀ (UpperSet.mem_Ici_iff.mpr le_rfl))
          (le_iInf fun _ ↦ le_iInf fun hν ↦ UpperSet.mem_Ici_iff.mp hν)
        have hL' : oneFinset ν₀.1 ∈ S' := hν₀ ▸ (mem_chainOfCm n).mpr ⟨ν₀, le_rfl, rfl⟩
        have hLsub : (L : Set (Fin n)) ⊆ freeOneSetHi γ := fun i hi ↦ by
          rw [hγ_eq, ← mem_oneFinset]; exact hLmin_le _ (Finset.mem_of_mem_erase hL') hi
        have hLne : (L : Set (Fin n)) ≠ freeOneSetHi γ := fun heq ↦ Finset.ne_of_mem_erase hL'
          (Finset.ext fun i ↦ by rw [mem_oneFinset, ← hγ_eq, ← Finset.mem_coe, ← heq]).symm
        have hMast := masting_quot_mem_varHbk_one ν₀; rw [← hγ_eq] at hMast
        obtain ⟨hμ, _, hcov, hone⟩ := ((lem_layers_gen_hi hV hVsub n).1 k hk).1 G (L : Set (Fin n))
          (fun ν hν ↦ Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
            ⟨Order.one_le_posetPointDepth ν, by
              have := Order.posetPointDepth_antitone (UpperSet.mem_Ici_iff.mp hν); omega⟩,
            Order.mem_depthLayer_iff.mpr rfl⟩)
          ⟨ν₀, UpperSet.mem_Ici_iff.mpr le_rfl, Order.mem_depthLayer_iff.mpr (by omega)⟩
          hLsub hLne hMast
        let μ : C := ⟨muNextHi (free1_mem.{w} n) G (L : Set (Fin n)) hMast, hμ⟩
        have hcov' : cmCover μ.1 = ν₀.1 := hcov.trans hγ_eq
        have hiff : ∀ ν : C, μ < ν ↔ ν₀ ≤ ν := fun ν ↦
          ⟨fun hlt ↦ Subtype.coe_le_coe.mp (hcov' ▸ cmCover_le_of_lt hlt),
           fun hle ↦ lt_of_lt_of_le (Subtype.coe_lt_coe.mp (hcov' ▸ lt_cmCover μ)) hle⟩
        have hone_finset : oneFinset μ.1 = L := by
          ext i; rw [mem_oneFinset]
          change i ∈ freeOneSetHi (muNextHi (free1_mem.{w} n) G (L : Set (Fin n)) hMast) ↔ _
          rw [hone]; exact Finset.mem_coe
        exact ⟨μ, by rw [(chainOfCm_eq_insert ((hiff ν₀).mpr le_rfl) hiff).1, hone_finset, hν₀,
          Finset.insert_erase hLS]⟩
  exact hstrong S.card S rfl hS

/-- **Poset size `eq:w1-poset`**: for `1 ≤ n`, `CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)`
has cardinality `2 * Nat.orderedBell n - 1 = ∑ k ∈ Finset.Icc 1 n, k! * {n + 1 // k + 1}`. -/
theorem eq_w1_poset {n : ℕ} (hn : 1 ≤ n)
    [Fintype (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n))] :
    Fintype.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) =
        2 * Nat.orderedBell n - 1 ∧
      Fintype.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) =
        ∑ k ∈ Finset.Icc 1 n, k.factorial * (n + 1).stirlingSecond (k + 1) := by
  have hbij : Fintype.card (CmPoset hilbertLanguage (FreeHi (varHbk.{w} 1) n)) =
      (validChainsIn (Finset.univ : Finset (Fin n))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun μ _ ↦ chainOfCm μ) (fun μ _ ↦ chainOfCm_mem_validChainsIn μ)
      (fun μ₁ _ μ₂ _ h ↦ chainOfCm_injective n h)
      (fun S hS ↦ let ⟨μ, hμ⟩ := chainOfCm_surjective hS; ⟨μ, Finset.mem_univ μ, hμ⟩)
  have hcard : (validChainsIn (Finset.univ : Finset (Fin n))).card = 2 * Nat.orderedBell n - 1 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simpa [Finset.card_univ, Fintype.card_fin] using card_validChainsIn hne
  exact ⟨hbij.trans hcard, (hbij.trans hcard).trans (sum_factorial_mul_stirlingSecond_succ hn).symm⟩

end WidthOnePoset


end Papers.arxiv_2607_18852
