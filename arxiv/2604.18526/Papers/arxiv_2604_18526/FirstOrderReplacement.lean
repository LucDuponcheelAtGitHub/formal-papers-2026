module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.FirstOrderCut
public import Papers.arxiv_2604_18526.FirstOrderSemantics
import Papers.arxiv_2604_18526.Completeness
import Papers.arxiv_2604_18526.FirstOrderSoundness

/-!
# Equivalences, Replacement, and Alphabetic Variants in $QLET_F^+$

This module formalizes the first-order syntactic equivalences of Section 5 (**Proposition 5.2** and
**Proposition 5.3**), syntactic congruence and the replacement property (**Theorem 5.4**, using
`QStruct.mapTwistEndo` and `Completeness` for root negation and classicality congruence), and
alphabetic variant equivalence (**Proposition 5.5**) for $QLET_F^+$.

## Main declarations

- `ndqf_con_all_mutuallyDerivable` through `ndqf_neg_ex_neg_mutuallyDerivable`: **Proposition 5.2**
  quantifier/classicality/negation equivalences.
- `ndqf_all_or_mutuallyDerivable` through `ndqf_ex_and_mutuallyDerivable`: **Proposition 5.3**
  quantifier/conjunction/disjunction extraction laws.
- `diagramVal_eq_of_mutuallyDerivable`, `QFormula.MutuallyDerivable.neg`,
  `QFormula.MutuallyDerivable.con`, `QFormula.MutuallyDerivable.incon`,
  `QFormula.MutuallyDerivable.and`, `QFormula.MutuallyDerivable.or`: connective congruences.
- `QFormula.IsReplacement`, `ndqf_replacement`: **Theorem 5.4** (first-order replacement property).
- `QFormula.IsAlphaEquiv`, `QFormula.IsAlphaEquiv.mutuallyDerivable`: **Proposition 5.5**
  (alphabetic variants are mutually derivable).

## Source correspondence

`QLETF+.tex`:
- **Section 5** (lines 3168–3371):
  - **Definition 5.1**: `QFormula.complexity` (defined in `FirstOrderSyntax`).
  - **Proposition 5.2** (lines 3209–3239).
  - **Proposition 5.3** (lines 3241–3256).
  - **Theorem 5.4** (lines 3263–3344).
  - **Proposition 5.5** (lines 3360–3370).
-/

universe u v w

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. Quantifier Equivalences (Propositions 5.2 and 5.3) -/

section QuantifierEquivs
variable {L : Language.{u, v}}

private lemma isSent_all_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).all x).IsSent ↔ (B.all x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_ex_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).ex x).IsSent ↔ (B.all x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_ex_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).ex x).IsSent ↔ (B.ex x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_all_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).all x).IsSent ↔ (B.ex x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_neg_ex_iff {x : ℕ} {A : QFormula L} :
    (A.neg.ex x).IsSent ↔ (A.all x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_neg_all_iff {x : ℕ} {A : QFormula L} :
    (A.neg.all x).IsSent ↔ (A.ex x).IsSent := by simp [QFormula.isSent_iff]

private lemma isSent_all_or_iff {x : ℕ} {B A : QFormula L} (hB : B.IsSent) :
    ((B.or A).all x).IsSent ↔ (A.all x).IsSent := by
  simp [QFormula.isSent_iff, hB.1, hB.2]

private lemma isSent_ex_or_iff {x : ℕ} {B A : QFormula L} (hB : B.IsSent) :
    ((B.or A).ex x).IsSent ↔ (A.ex x).IsSent := by
  simp [QFormula.isSent_iff, hB.1, hB.2]

private lemma isSent_all_and_iff {x : ℕ} {B A : QFormula L} (hB : B.IsSent) :
    ((B.and A).all x).IsSent ↔ (A.all x).IsSent := by
  simp [QFormula.isSent_iff, hB.1, hB.2]

private lemma isSent_ex_and_iff {x : ℕ} {B A : QFormula L} (hB : B.IsSent) :
    ((B.and A).ex x).IsSent ↔ (A.ex x).IsSent := by
  simp [QFormula.isSent_iff, hB.1, hB.2]

/-- **Proposition 5.2 (1)**: `∘(∀ x B) ⊣⊢_{QF} ∀ x (B ∧ ∘B) ∨ ∃ x (¬B ∧ ∘B)`. -/
theorem ndqf_con_all_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.all x).IsSent) :
    (B.all x).con.MutuallyDerivable (((B.and B.con).all x).or ((B.neg.and B.con).ex x)) := by
  have hsCon : (B.all x).con.IsSent := (QFormula.isSent_con _).mpr hs
  have hsL : ((B.and B.con).all x).IsSent := isSent_all_and_con_iff.mpr hs
  have hsR : ((B.neg.and B.con).ex x).IsSent := isSent_ex_neg_and_con_iff.mpr hs
  refine ⟨NDQFPrime.to_ndf (.conAllElim (.ax (Set.mem_singleton _) hsCon)), ?_⟩
  exact NDQFPrime.to_ndf (.orElim
    (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨hsL, hsR⟩))
    (.conAllIntro1 (.ax (Set.mem_insert _ _) hsL))
    (.conAllIntro2 (.ax (Set.mem_insert _ _) hsR)))

/-- **Proposition 5.2 (2)**: `∘(∃ x B) ⊣⊢_{QF} ∃ x (B ∧ ∘B) ∨ ∀ x (¬B ∧ ∘B)`. -/
theorem ndqf_con_ex_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.ex x).IsSent) :
    (B.ex x).con.MutuallyDerivable (((B.and B.con).ex x).or ((B.neg.and B.con).all x)) := by
  have hsCon : (B.ex x).con.IsSent := (QFormula.isSent_con _).mpr hs
  have hsL : ((B.and B.con).ex x).IsSent := isSent_ex_and_con_iff.mpr hs
  have hsR : ((B.neg.and B.con).all x).IsSent := isSent_all_neg_and_con_iff.mpr hs
  refine ⟨NDQFPrime.to_ndf (.conExElim (.ax (Set.mem_singleton _) hsCon)), ?_⟩
  exact NDQFPrime.to_ndf (.orElim
    (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨hsL, hsR⟩))
    (.conExIntro1 (.ax (Set.mem_insert _ _) hsL))
    (.conExIntro2 (.ax (Set.mem_insert _ _) hsR)))

/-- **Proposition 5.2 (3)**: `¬(∀ x A) ⊣⊢_{QF} ∃ x (¬A)`. -/
theorem ndqf_neg_all_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {A : QFormula L}
    (hs : (A.all x).IsSent) : (A.all x).neg.MutuallyDerivable (A.neg.ex x) := by
  obtain ⟨c, hc⟩ := A.consts_finite.infinite_compl.nonempty
  have hsn : (A.neg.ex x).IsSent := isSent_neg_ex_iff.mpr hs
  have hsc : (A.substConst x c).neg.IsSent := (QFormula.isSent_neg _).mpr (hs.substConst_of_all c)
  refine ⟨?_, ?_⟩
  · exact .negAllElim hc (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
      (.ax (Set.mem_singleton _) ((QFormula.isSent_neg _).mpr hs))
      (.exIntro c hsn (.ax (Set.mem_insert _ _) hsc))
  · exact .exElim (by simpa using hc) (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
      (.ax (Set.mem_singleton _) hsn)
      (.negAllIntro c hs (by
        simpa only [QFormula.substConst_neg] using .ax (Set.mem_insert _ _) hsc))

/-- **Proposition 5.2 (4)**: `¬(∃ x A) ⊣⊢_{QF} ∀ x (¬A)`. -/
theorem ndqf_neg_ex_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {A : QFormula L}
    (hs : (A.ex x).IsSent) : (A.ex x).neg.MutuallyDerivable (A.neg.all x) := by
  obtain ⟨c, hc⟩ := A.consts_finite.infinite_compl.nonempty
  have hsn : (A.neg.all x).IsSent := isSent_neg_all_iff.mpr hs
  refine ⟨?_, ?_⟩
  · refine .allIntro hsn (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) ?_
    simpa only [QFormula.substConst_neg] using
      .negExElim c (.ax (Set.mem_singleton _) ((QFormula.isSent_neg _).mpr hs))
  · refine .negExIntro hs (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) ?_
    simpa only [QFormula.substConst_neg] using .allElim c (.ax (Set.mem_singleton _) hsn)

/-- **Proposition 5.2 (5)**: `¬(∀ x (¬A)) ⊣⊢_{QF} ∃ x A`. -/
theorem ndqf_neg_all_neg_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {A : QFormula L}
    (hs : (A.ex x).IsSent) : (A.neg.all x).neg.MutuallyDerivable (A.ex x) := by
  obtain ⟨c, hc⟩ := A.consts_finite.infinite_compl.nonempty
  have hna : (A.neg.all x).IsSent := isSent_neg_all_iff.mpr hs
  have hsc : (A.substConst x c).IsSent := hs.substConst_of_ex c
  refine ⟨?_, ?_⟩
  · refine .negAllElim (by simpa using hc) (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
      (.ax (Set.mem_singleton _) ((QFormula.isSent_neg _).mpr hna))
      (.exIntro c hs (.dnElim ?_))
    have hax : NDQF (insert (A.neg.substConst x c).neg {(A.neg.all x).neg})
        (A.neg.substConst x c).neg :=
      .ax (Set.mem_insert _ _) ((QFormula.isSent_neg _).mpr ((QFormula.isSent_neg _).mpr hsc))
    simpa only [QFormula.substConst_neg] using hax
  · refine .exElim hc (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
      (.ax (Set.mem_singleton _) hs) (.negAllIntro c hna ?_)
    have hdn : NDQF (insert (A.substConst x c) {A.ex x}) (A.substConst x c).neg.neg :=
      .dnIntro (.ax (Set.mem_insert _ _) hsc)
    simpa only [QFormula.substConst_neg] using hdn

/-- **Proposition 5.2 (6)**: `¬(∃ x (¬A)) ⊣⊢_{QF} ∀ x A`. -/
theorem ndqf_neg_ex_neg_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {A : QFormula L}
    (hs : (A.all x).IsSent) : (A.neg.ex x).neg.MutuallyDerivable (A.all x) := by
  obtain ⟨c, hc⟩ := A.consts_finite.infinite_compl.nonempty
  have hne : (A.neg.ex x).IsSent := isSent_neg_ex_iff.mpr hs
  refine ⟨?_, ?_⟩
  · refine .allIntro hs hc (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) ?_
    have hel : NDQF {(A.neg.ex x).neg} (A.neg.substConst x c).neg :=
      .negExElim c (.ax (Set.mem_singleton _) ((QFormula.isSent_neg _).mpr hne))
    rw [QFormula.substConst_neg] at hel
    exact .dnElim hel
  · refine .negExIntro hne (by simpa using hc)
      (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) ?_
    have hdn : NDQF {A.all x} (A.substConst x c).neg.neg :=
      .dnIntro (.allElim c (.ax (Set.mem_singleton _) hs))
    simpa only [QFormula.substConst_neg] using hdn

/-- **Proposition 5.3 (1)**: `∀ x (B ∨ A) ⊣⊢_{QF} B ∨ ∀ x A` when `B` is a sentence. -/
theorem ndqf_all_or_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B A : QFormula L}
    (hB : B.IsSent) (hA : (A.all x).IsSent) :
    ((B.or A).all x).MutuallyDerivable (B.or (A.all x)) := by
  obtain ⟨c, hc⟩ := (B.consts_finite.union A.consts_finite).infinite_compl.nonempty
  have hcB : c ∉ B.consts := fun hm ↦ hc (.inl hm)
  have hcA : c ∉ A.consts := fun hm ↦ hc (.inr hm)
  have hBA : ((B.or A).all x).IsSent := (isSent_all_or_iff hB).mpr hA
  have hBOrA : (B.or (A.all x)).IsSent := (QFormula.isSent_or _ _).mpr ⟨hB, hA⟩
  have hAc : (A.substConst x c).IsSent := hA.substConst_of_all c
  refine ⟨.cd hB (.ax (Set.mem_singleton _) hBA), ?_⟩
  refine .allIntro (c := c) hBA (by simp [QFormula.consts_or, hcB, hcA])
    (fun G hG hm ↦ by
      simp only [Set.mem_singleton_iff.mp hG, QFormula.consts_or, QFormula.consts_all,
        Set.mem_union] at hm
      exact hm.elim hcB hcA) ?_
  rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB]
  exact .orElim (.ax (Set.mem_singleton _) hBOrA)
    (.orIntroLeft hAc (.ax (Set.mem_insert _ _) hB))
    (.orIntroRight hB (.allElim c (.ax (Set.mem_insert _ _) hA)))

/-- **Proposition 5.3 (2)**: `∃ x (B ∨ A) ⊣⊢_{QF} B ∨ ∃ x A` when `B` is a sentence. -/
theorem ndqf_ex_or_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B A : QFormula L}
    (hB : B.IsSent) (hA : (A.ex x).IsSent) :
    ((B.or A).ex x).MutuallyDerivable (B.or (A.ex x)) := by
  obtain ⟨c, hc⟩ := (B.consts_finite.union A.consts_finite).infinite_compl.nonempty
  have hcB : c ∉ B.consts := fun hm ↦ hc (.inl hm)
  have hcA : c ∉ A.consts := fun hm ↦ hc (.inr hm)
  have hBA : ((B.or A).ex x).IsSent := (isSent_ex_or_iff hB).mpr hA
  have hBOrA : (B.or (A.ex x)).IsSent := (QFormula.isSent_or _ _).mpr ⟨hB, hA⟩
  have hAc : (A.substConst x c).IsSent := hA.substConst_of_ex c
  refine ⟨?_, ?_⟩
  · refine .exElim (c := c) (by simp [hcB, hcA]) (by simp [hcB, hcA])
      (fun G hG hm ↦ by simp only [Set.mem_singleton_iff.mp hG, QFormula.consts_or,
        QFormula.consts_ex, Set.mem_union] at hm; exact hm.elim hcB hcA)
      (.ax (Set.mem_singleton _) hBA) ?_
    have hsub : NDQF (insert ((B.or A).substConst x c) {(B.or A).ex x})
        (B.or (A.substConst x c)) := by
      simpa only [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB] using
        NDQF.ax (Set.mem_insert _ _) ((QFormula.isSent_or _ _).mpr ⟨hB, hAc⟩)
    exact .orElim hsub (.orIntroLeft hA (.ax (Set.mem_insert _ _) hB))
      (.orIntroRight hB (.exIntro c hA (.ax (Set.mem_insert _ _) hAc)))
  · refine .orElim (.ax (Set.mem_singleton _) hBOrA) ?_ ?_
    · refine .exIntro c hBA ?_
      rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB]
      exact .orIntroLeft hAc (.ax (Set.mem_insert _ _) hB)
    · refine .exElim (c := c) hcA (by simp [hcB, hcA]) (fun G hG hm ↦ ?_)
        (.ax (Set.mem_insert _ _) hA) ?_
      · rcases Set.mem_insert_iff.mp hG with rfl | hG'
        · exact hcA hm
        · rw [Set.mem_singleton_iff.mp hG'] at hm
          exact hm.elim hcB hcA
      · refine .exIntro c hBA ?_
        rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hB]
        exact .orIntroRight hB (.ax (Set.mem_insert _ _) hAc)

/-- **Proposition 5.3 (3)**: `∀ x (B ∧ A) ⊣⊢_{QF} B ∧ ∀ x A` when `B` is a sentence. -/
theorem ndqf_all_and_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B A : QFormula L}
    (hB : B.IsSent) (hA : (A.all x).IsSent) :
    ((B.and A).all x).MutuallyDerivable (B.and (A.all x)) := by
  obtain ⟨c, hc⟩ := (B.consts_finite.union A.consts_finite).infinite_compl.nonempty
  have hcB : c ∉ B.consts := fun hm ↦ hc (.inl hm)
  have hcA : c ∉ A.consts := fun hm ↦ hc (.inr hm)
  have hBA : ((B.and A).all x).IsSent := (isSent_all_and_iff hB).mpr hA
  have hBAndA : (B.and (A.all x)).IsSent := (QFormula.isSent_and _ _).mpr ⟨hB, hA⟩
  refine ⟨?_, ?_⟩
  · have hel : NDQF {(B.and A).all x} (B.and (A.substConst x c)) := by
      simpa only [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB] using
        NDQF.allElim c (.ax (Set.mem_singleton _) hBA)
    refine .andIntro (.andElimLeft hel) (.allIntro hA hcA (fun G hG hm ↦ ?_) (.andElimRight hel))
    rw [Set.mem_singleton_iff.mp hG] at hm; exact hm.elim hcB hcA
  · refine .allIntro (c := c) hBA (by simp [hcB, hcA]) (fun G hG hm ↦ ?_) ?_
    · rw [Set.mem_singleton_iff.mp hG] at hm; exact hm.elim hcB hcA
    · rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB]
      have hax := NDQF.ax (Set.mem_singleton _) hBAndA
      exact .andIntro (.andElimLeft hax) (.allElim c (.andElimRight hax))

/-- **Proposition 5.3 (4)**: `∃ x (B ∧ A) ⊣⊢_{QF} B ∧ ∃ x A` when `B` is a sentence. -/
theorem ndqf_ex_and_mutuallyDerivable [Infinite L.Constants] {x : ℕ} {B A : QFormula L}
    (hB : B.IsSent) (hA : (A.ex x).IsSent) :
    ((B.and A).ex x).MutuallyDerivable (B.and (A.ex x)) := by
  obtain ⟨c, hc⟩ := (B.consts_finite.union A.consts_finite).infinite_compl.nonempty
  have hcB : c ∉ B.consts := fun hm ↦ hc (.inl hm)
  have hcA : c ∉ A.consts := fun hm ↦ hc (.inr hm)
  have hBA : ((B.and A).ex x).IsSent := (isSent_ex_and_iff hB).mpr hA
  have hBAndA : (B.and (A.ex x)).IsSent := (QFormula.isSent_and _ _).mpr ⟨hB, hA⟩
  have hAc : (A.substConst x c).IsSent := hA.substConst_of_ex c
  refine ⟨?_, ?_⟩
  · refine .exElim (c := c) (by simp [hcB, hcA]) (by simp [hcB, hcA]) (fun G hG hm ↦ ?_)
      (.ax (Set.mem_singleton _) hBA) ?_
    · rw [Set.mem_singleton_iff.mp hG] at hm; exact hm.elim hcB hcA
    · have hsub : NDQF (insert ((B.and A).substConst x c) {(B.and A).ex x})
          (B.and (A.substConst x c)) := by
        simpa only [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB] using
          NDQF.ax (Set.mem_insert _ _) ((QFormula.isSent_and _ _).mpr ⟨hB, hAc⟩)
      exact .andIntro (.andElimLeft hsub) (.exIntro c hA (.andElimRight hsub))
  · have hax : NDQF {B.and (A.ex x)} (B.and (A.ex x)) := .ax (Set.mem_singleton _) hBAndA
    refine .exElim (c := c) hcA (by simp [hcB, hcA]) (fun G hG hm ↦ ?_) (.andElimRight hax) ?_
    · rw [Set.mem_singleton_iff.mp hG] at hm; exact hm.elim hcB hcA
    · refine .exIntro c hBA ?_
      rw [QFormula.substConst_and, QFormula.substConst_eq_self_of_isSent hB]
      exact .andIntro (.andElimLeft (hax.mono (Set.subset_insert _ _)))
        (.ax (Set.mem_insert _ _) hAc)

end QuantifierEquivs

/-! ### 2. Congruence and First-Order Replacement (Theorem 5.4) -/

section Replacement
variable {L : Language.{u, v}}

private lemma endo_pos_eq_of_mutuallyDerivable {A B : QFormula L}
    (h : A.MutuallyDerivable B) (e : TwistEndo) (S : QStruct.{u, v, w} L) :
    (e (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain)))).pos =
      (e (diagramVal S (B.mapLang (L.lhomWithConstants S.Domain)))).pos := by
  rw [Bool.eq_iff_iff]
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · have h1 := h.1.sixValEntailsOn (S.mapTwistEndo e) fun G hG ↦ by
      rw [Set.mem_singleton_iff.mp hG, QStruct.models_mapTwistEndo_iff, TwistVal.isDesignated_iff]
      exact ha
    rwa [QStruct.models_mapTwistEndo_iff, TwistVal.isDesignated_iff] at h1
  · have h2 := h.2.sixValEntailsOn (S.mapTwistEndo e) fun G hG ↦ by
      rw [Set.mem_singleton_iff.mp hG, QStruct.models_mapTwistEndo_iff, TwistVal.isDesignated_iff]
      exact hb
    rwa [QStruct.models_mapTwistEndo_iff, TwistVal.isDesignated_iff] at h2

/-- Mutually derivable sentences evaluate identically under every six-valued structure `S`. -/
theorem diagramVal_eq_of_mutuallyDerivable {A B : QFormula L} (h : A.MutuallyDerivable B)
    (S : QStruct.{u, v, w} L) :
    diagramVal S (A.mapLang (L.lhomWithConstants S.Domain)) =
      diagramVal S (B.mapLang (L.lhomWithConstants S.Domain)) :=
  TwistVal.eq_of_endo_pos_eq
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endId S)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endSwapBN S)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endCollapseB S)
    (endo_pos_eq_of_mutuallyDerivable h TwistEndo.endCollapseN S)

/-- Congruence of negation under mutual derivability (`A ⊣⊢_{QF} B → ¬A ⊣⊢_{QF} ¬B`). -/
theorem QFormula.MutuallyDerivable.neg [Infinite L.Constants] {A B : QFormula L}
    (h : A.MutuallyDerivable B) : A.neg.MutuallyDerivable B.neg := by
  have hsA : A.neg.IsSent := (QFormula.isSent_neg _).mpr h.2.isSent
  have hsB : B.neg.IsSent := (QFormula.isSent_neg _).mpr h.1.isSent
  refine ⟨ndqf_of_sixValEntails (fun G hG ↦ (Set.mem_singleton_iff.mp hG) ▸ hsA) hsB fun S hS ↦ ?_,
    ndqf_of_sixValEntails (fun G hG ↦ (Set.mem_singleton_iff.mp hG) ▸ hsB) hsA fun S hS ↦ ?_⟩
  · have hmod := hS A.neg (Set.mem_singleton _)
    simp only [QStruct.models_def, QFormula.mapLang_neg, diagramVal_neg] at hmod ⊢
    rwa [← diagramVal_eq_of_mutuallyDerivable h S]
  · have hmod := hS B.neg (Set.mem_singleton _)
    simp only [QStruct.models_def, QFormula.mapLang_neg, diagramVal_neg] at hmod ⊢
    rwa [diagramVal_eq_of_mutuallyDerivable h S]

/-- Congruence of classicality under mutual derivability (`A ⊣⊢_{QF} B → ∘A ⊣⊢_{QF} ∘B`). -/
theorem QFormula.MutuallyDerivable.con [Infinite L.Constants] {A B : QFormula L}
    (h : A.MutuallyDerivable B) : A.con.MutuallyDerivable B.con := by
  have hsA : A.con.IsSent := (QFormula.isSent_con _).mpr h.2.isSent
  have hsB : B.con.IsSent := (QFormula.isSent_con _).mpr h.1.isSent
  refine ⟨ndqf_of_sixValEntails (fun G hG ↦ (Set.mem_singleton_iff.mp hG) ▸ hsA) hsB fun S hS ↦ ?_,
    ndqf_of_sixValEntails (fun G hG ↦ (Set.mem_singleton_iff.mp hG) ▸ hsB) hsA fun S hS ↦ ?_⟩
  · have hmod := hS A.con (Set.mem_singleton _)
    simp only [QStruct.models_def, QFormula.mapLang_con, diagramVal_con] at hmod ⊢
    rwa [← diagramVal_eq_of_mutuallyDerivable h S]
  · have hmod := hS B.con (Set.mem_singleton _)
    simp only [QStruct.models_def, QFormula.mapLang_con, diagramVal_con] at hmod ⊢
    rwa [diagramVal_eq_of_mutuallyDerivable h S]

/-- Congruence of non-classicality under mutual derivability (`A ⊣⊢_{QF} B → •A ⊣⊢_{QF} •B`). -/
theorem QFormula.MutuallyDerivable.incon [Infinite L.Constants] {A B : QFormula L}
    (h : A.MutuallyDerivable B) : A.incon.MutuallyDerivable B.incon :=
  h.con.neg

/-- Congruence of conjunction under mutual derivability
(`A₁ ⊣⊢_{QF} B₁ → A₂ ⊣⊢_{QF} B₂ → A₁ ∧ A₂ ⊣⊢_{QF} B₁ ∧ B₂`). -/
theorem QFormula.MutuallyDerivable.and [Infinite L.Constants] {A₁ A₂ B₁ B₂ : QFormula L}
    (h1 : A₁.MutuallyDerivable B₁) (h2 : A₂.MutuallyDerivable B₂) :
    (A₁.and A₂).MutuallyDerivable (B₁.and B₂) := by
  have hsA : (A₁.and A₂).IsSent := (QFormula.isSent_and _ _).mpr ⟨h1.2.isSent, h2.2.isSent⟩
  have hsB : (B₁.and B₂).IsSent := (QFormula.isSent_and _ _).mpr ⟨h1.1.isSent, h2.1.isSent⟩
  refine ⟨.andIntro
      (h1.1.cut fun _ hm _ ↦ by
        rcases Set.mem_singleton_iff.mp hm with rfl
        exact .andElimLeft (.ax (Set.mem_singleton _) hsA))
      (h2.1.cut fun _ hm _ ↦ by
        rcases Set.mem_singleton_iff.mp hm with rfl
        exact .andElimRight (.ax (Set.mem_singleton _) hsA)),
    .andIntro
      (h1.2.cut fun _ hm _ ↦ by
        rcases Set.mem_singleton_iff.mp hm with rfl
        exact .andElimLeft (.ax (Set.mem_singleton _) hsB))
      (h2.2.cut fun _ hm _ ↦ by
        rcases Set.mem_singleton_iff.mp hm with rfl
        exact .andElimRight (.ax (Set.mem_singleton _) hsB))⟩

/-- Congruence of disjunction under mutual derivability
(`A₁ ⊣⊢_{QF} B₁ → A₂ ⊣⊢_{QF} B₂ → A₁ ∨ A₂ ⊣⊢_{QF} B₁ ∨ B₂`). -/
theorem QFormula.MutuallyDerivable.or {A₁ A₂ B₁ B₂ : QFormula L}
    (h1 : A₁.MutuallyDerivable B₁) (h2 : A₂.MutuallyDerivable B₂) :
    (A₁.or A₂).MutuallyDerivable (B₁.or B₂) :=
  ⟨.orElim (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨h1.2.isSent, h2.2.isSent⟩))
      (.orIntroLeft h2.1.isSent (h1.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      (.orIntroRight h1.1.isSent (h2.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))),
   .orElim (.ax (Set.mem_singleton _) ((QFormula.isSent_or _ _).mpr ⟨h1.1.isSent, h2.1.isSent⟩))
      (.orIntroLeft h2.2.isSent (h1.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      (.orIntroRight h1.2.isSent (h2.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))⟩

/-- `QFormula.IsReplacement A B C C'` holds when `C'` results from replacing zero or more
occurrences of `A` inside `C` by `B`. -/
inductive QFormula.IsReplacement {L : Language.{u, v}} (A B : QFormula L) :
    QFormula L → QFormula L → Prop
  | self : IsReplacement A B A B
  | pred {n : ℕ} (P : L.Relations n) (ts : Fin n → QTerm L) :
      IsReplacement A B (.pred P ts) (.pred P ts)
  | neg {C C' : QFormula L} : IsReplacement A B C C' → IsReplacement A B C.neg C'.neg
  | and {C₁ C₁' C₂ C₂' : QFormula L} :
      IsReplacement A B C₁ C₁' → IsReplacement A B C₂ C₂' →
        IsReplacement A B (C₁.and C₂) (C₁'.and C₂')
  | or {C₁ C₁' C₂ C₂' : QFormula L} :
      IsReplacement A B C₁ C₁' → IsReplacement A B C₂ C₂' →
        IsReplacement A B (C₁.or C₂) (C₁'.or C₂')
  | con {C C' : QFormula L} : IsReplacement A B C C' → IsReplacement A B C.con C'.con
  | all (x : ℕ) {C C' : QFormula L} :
      IsReplacement A B C C' → IsReplacement A B (C.all x) (C'.all x)
  | ex (x : ℕ) {C C' : QFormula L} :
      IsReplacement A B C C' → IsReplacement A B (C.ex x) (C'.ex x)

/-- Replacing zero occurrences preserves every formula (`QFormula.IsReplacement A B C C`). -/
theorem QFormula.IsReplacement.refl (A B C : QFormula L) : QFormula.IsReplacement A B C C := by
  induction C with
  | pred P ts => exact .pred P ts
  | neg _ ih => exact .neg ih
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | con _ ih => exact .con ih
  | all x _ ih => exact .all x ih
  | ex x _ ih => exact .ex x ih

/-- Replacing closed formulas preserves `freeVars`. -/
theorem QFormula.IsReplacement.freeVars_eq {A B C C' : QFormula L}
    (hA : A.freeVars = ∅) (hB : B.freeVars = ∅) (hrep : QFormula.IsReplacement A B C C') :
    C'.freeVars = C.freeVars := by
  induction hrep with
  | self => exact hB.trans hA.symm
  | pred _ _ => rfl
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.freeVars_and, QFormula.freeVars_or, ih1, ih2]
  | all x _ ih | ex x _ ih => simp only [QFormula.freeVars_all, QFormula.freeVars_ex, ih]

/-- Replacing sentences preserves `NoVoidQuantifiers`. -/
theorem QFormula.IsReplacement.noVoidQuantifiers_iff {A B C C' : QFormula L}
    (hA : A.IsSent) (hB : B.IsSent) (hrep : QFormula.IsReplacement A B C C') :
    C'.NoVoidQuantifiers ↔ C.NoVoidQuantifiers := by
  induction hrep with
  | self => exact iff_of_true hB.2 hA.2
  | pred _ _ => exact Iff.rfl
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_or, ih1, ih2]
  | @all x D D' h ih =>
    simp only [QFormula.noVoidQuantifiers_all, h.freeVars_eq hA.1 hB.1, ih]
  | @ex x D D' h ih =>
    simp only [QFormula.noVoidQuantifiers_ex, h.freeVars_eq hA.1 hB.1, ih]

/-- Replacing a sentence by a sentence preserves `IsSent`. -/
theorem QFormula.IsReplacement.isSent {A B C C' : QFormula L} (hA : A.IsSent) (hB : B.IsSent)
    (hC : C.IsSent) (hrep : QFormula.IsReplacement A B C C') : C'.IsSent :=
  ⟨(hrep.freeVars_eq hA.1 hB.1).trans hC.1, (hrep.noVoidQuantifiers_iff hA hB).mpr hC.2⟩

/-- Replacing sentences commutes with `substConst x c`. -/
theorem QFormula.IsReplacement.substConst {A B C C' : QFormula L} (hA : A.IsSent) (hB : B.IsSent)
    (hrep : QFormula.IsReplacement A B C C') (x : ℕ) (c : L.Constants) :
    QFormula.IsReplacement A B (C.substConst x c) (C'.substConst x c) := by
  induction hrep with
  | self =>
    rw [QFormula.substConst_eq_self_of_isSent hA, QFormula.substConst_eq_self_of_isSent hB]
    exact .self
  | pred P ts => exact .pred P _
  | neg _ ih => exact .neg ih
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | con _ ih => exact .con ih
  | all y h ih =>
    by_cases hy : y = x
    · subst hy; simp only [QFormula.substConst_all_self]; exact .all _ h
    · simp only [QFormula.substConst_all_of_ne hy]; exact .all y ih
  | ex y h ih =>
    by_cases hy : y = x
    · subst hy; simp only [QFormula.substConst_ex_self]; exact .ex _ h
    · simp only [QFormula.substConst_ex_of_ne hy]; exact .ex y ih

private lemma ndqf_replacement_aux [Infinite L.Constants] {A B : QFormula L}
    (hAB : A.MutuallyDerivable B) :
    ∀ (n : ℕ) (C C' : QFormula L), C.complexity ≤ n → C.IsSent →
      QFormula.IsReplacement A B C C' → C.MutuallyDerivable C' := by
  have hA : A.IsSent := hAB.2.isSent
  have hB : B.IsSent := hAB.1.isSent
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C C' hn hC hrep
    cases hrep with
    | self => exact hAB
    | pred P ts => exact .refl hC
    | @neg D D' hD =>
      simp only [QFormula.complexity_neg] at hn
      exact (ih (n - 1) (by omega) D D' (by omega) hC hD).neg
    | @con D D' hD =>
      simp only [QFormula.complexity_con] at hn
      exact (ih (n - 1) (by omega) D D' (by omega) hC hD).con
    | @and D₁ D₁' D₂ D₂' h1 h2 =>
      have hs := (QFormula.isSent_and _ _).mp hC
      simp only [QFormula.complexity_and] at hn
      exact (ih (n - 1) (by omega) D₁ D₁' (by omega) hs.1 h1).and
        (ih (n - 1) (by omega) D₂ D₂' (by omega) hs.2 h2)
    | @or D₁ D₁' D₂ D₂' h1 h2 =>
      have hs := (QFormula.isSent_or _ _).mp hC
      simp only [QFormula.complexity_or] at hn
      exact (ih (n - 1) (by omega) D₁ D₁' (by omega) hs.1 h1).or
        (ih (n - 1) (by omega) D₂ D₂' (by omega) hs.2 h2)
    | @all x D D' hD =>
      have hC' : (D'.all x).IsSent := (QFormula.IsReplacement.all x hD).isSent hA hB hC
      obtain ⟨c, hc⟩ := (D.consts_finite.union D'.consts_finite).infinite_compl.nonempty
      have hcD : c ∉ D.consts := fun hm ↦ hc (.inl hm)
      have hcD' : c ∉ D'.consts := fun hm ↦ hc (.inr hm)
      simp only [QFormula.complexity_all] at hn
      have hsub := ih (n - 1) (by omega) (D.substConst x c) (D'.substConst x c)
        (by rw [QFormula.complexity_substConst]; omega) (hC.substConst_of_all c)
        (hD.substConst hA hB x c)
      refine ⟨?_, ?_⟩
      · refine .allIntro hC' hcD' (fun G hG hm ↦ ?_) (hsub.1.cut fun _ hm _ ↦ ?_)
        · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcD hm
        · rcases Set.mem_singleton_iff.mp hm with rfl
          exact .allElim c (.ax (Set.mem_singleton _) hC)
      · refine .allIntro hC hcD (fun G hG hm ↦ ?_) (hsub.2.cut fun _ hm _ ↦ ?_)
        · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcD' hm
        · rcases Set.mem_singleton_iff.mp hm with rfl
          exact .allElim c (.ax (Set.mem_singleton _) hC')
    | @ex x D D' hD =>
      have hC' : (D'.ex x).IsSent := (QFormula.IsReplacement.ex x hD).isSent hA hB hC
      obtain ⟨c, hc⟩ := (D.consts_finite.union D'.consts_finite).infinite_compl.nonempty
      have hcD : c ∉ D.consts := fun hm ↦ hc (.inl hm)
      have hcD' : c ∉ D'.consts := fun hm ↦ hc (.inr hm)
      simp only [QFormula.complexity_ex] at hn
      have hsub := ih (n - 1) (by omega) (D.substConst x c) (D'.substConst x c)
        (by rw [QFormula.complexity_substConst]; omega) (hC.substConst_of_ex c)
        (hD.substConst hA hB x c)
      refine ⟨?_, ?_⟩
      · refine .exElim hcD hcD' (fun G hG hm ↦ ?_) (.ax (Set.mem_singleton _) hC)
          (.exIntro c hC' (hsub.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        rw [Set.mem_singleton_iff.mp hG] at hm; exact hcD hm
      · refine .exElim hcD' hcD (fun G hG hm ↦ ?_) (.ax (Set.mem_singleton _) hC')
          (.exIntro c hC (hsub.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        rw [Set.mem_singleton_iff.mp hG] at hm; exact hcD' hm

/-- **Theorem 5.4 (Replacement property for $QLET_F^+$)**: if `A ⊣⊢_{QF} B` and `C'` is obtained
from sentence `C` by replacing zero or more occurrences of `A` by `B`, then `C ⊣⊢_{QF} C'`. -/
theorem ndqf_replacement [Infinite L.Constants] {A B C C' : QFormula L}
    (hAB : A.MutuallyDerivable B) (hC : C.IsSent)
    (hrep : QFormula.IsReplacement A B C C') : C.MutuallyDerivable C' :=
  ndqf_replacement_aux hAB C.complexity C C' le_rfl hC hrep

end Replacement

/-! ### 3. Alphabetic Variants (Proposition 5.5) -/

section AlphabeticVariants
variable {L : Language.{u, v}}

/-- Alphabetic equivalence on `QFormula L`: congruence generated by capture-avoiding bound
variable renaming `Q x A ↦ Q y (A.renameVar x y)` when `y ∉ A.allVars`. -/
inductive QFormula.IsAlphaEquiv {L : Language.{u, v}} : QFormula L → QFormula L → Prop
  | refl (A : QFormula L) : IsAlphaEquiv A A
  | symm {A B : QFormula L} : IsAlphaEquiv A B → IsAlphaEquiv B A
  | trans {A B C : QFormula L} : IsAlphaEquiv A B → IsAlphaEquiv B C → IsAlphaEquiv A C
  | neg {A A' : QFormula L} : IsAlphaEquiv A A' → IsAlphaEquiv A.neg A'.neg
  | con {A A' : QFormula L} : IsAlphaEquiv A A' → IsAlphaEquiv A.con A'.con
  | and {A A' B B' : QFormula L} :
      IsAlphaEquiv A A' → IsAlphaEquiv B B' → IsAlphaEquiv (A.and B) (A'.and B')
  | or {A A' B B' : QFormula L} :
      IsAlphaEquiv A A' → IsAlphaEquiv B B' → IsAlphaEquiv (A.or B) (A'.or B')
  | all (x : ℕ) {A A' : QFormula L} : IsAlphaEquiv A A' → IsAlphaEquiv (A.all x) (A'.all x)
  | ex (x : ℕ) {A A' : QFormula L} : IsAlphaEquiv A A' → IsAlphaEquiv (A.ex x) (A'.ex x)
  | alphaAll {x y : ℕ} {A : QFormula L} (hy : y ∉ A.allVars) :
      IsAlphaEquiv (A.all x) ((A.renameVar x y).all y)
  | alphaEx {x y : ℕ} {A : QFormula L} (hy : y ∉ A.allVars) :
      IsAlphaEquiv (A.ex x) ((A.renameVar x y).ex y)

private lemma allVars_substConst_subset (A : QFormula L) (x : ℕ) (c : L.Constants) :
    (A.substConst x c).allVars ⊆ A.allVars := by
  induction A with
  | pred P ts =>
    simp only [QFormula.substConst_pred, QFormula.allVars_pred, Finset.subset_iff,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    rintro z ⟨i, hzi⟩
    cases hti : ts i with
    | var y =>
      by_cases hy : y = x
      · simp [hti, hy] at hzi
      · simp only [hti, QTerm.substConst_var_of_ne _ hy, QTerm.vars_var, Finset.mem_singleton]
          at hzi
        exact ⟨i, by simp [hti, hzi]⟩
    | const _ => simp [hti] at hzi
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact Finset.union_subset_union ih1 ih2
  | all y _ ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [QFormula.substConst_all_of_ne hy, QFormula.allVars_all]
      exact Finset.insert_subset_insert y ih
  | ex y _ ih =>
    by_cases hy : y = x
    · subst hy; simp
    · simp only [QFormula.substConst_ex_of_ne hy, QFormula.allVars_ex]
      exact Finset.insert_subset_insert y ih

private lemma consts_renameVar (x y : ℕ) (A : QFormula L) :
    (A.renameVar x y).consts = A.consts := by
  induction A with
  | pred P ts =>
    simp only [QFormula.renameVar_pred, QFormula.consts_pred]
    ext c; simp only [Set.mem_iUnion]; constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · cases hti : ts i with
      | var z => by_cases hz : z = x <;> simp [hti, hz] at hi
      | const _ => simpa [hti] using hi
    · cases hti : ts i with
      | var z => simp [hti] at hi
      | const _ => simpa [hti] using hi
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | all z _ ih | ex z _ ih => by_cases hz : z = x <;> simp [hz, ih]

private lemma noVoidQuantifiers_renameVar_iff {x y : ℕ} {A : QFormula L} (hy : y ∉ A.allVars) :
    (A.renameVar x y).NoVoidQuantifiers ↔ A.NoVoidQuantifiers := by
  induction A with
  | pred _ _ => exact Iff.rfl
  | neg _ ih | con _ ih => exact ih hy
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.allVars_and, QFormula.allVars_or, Finset.mem_union, not_or] at hy
    simp only [QFormula.renameVar_and, QFormula.renameVar_or, QFormula.noVoidQuantifiers_and,
      QFormula.noVoidQuantifiers_or, ih1 hy.1, ih2 hy.2]
  | all z B ih =>
    simp only [QFormula.allVars_all, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [QFormula.renameVar_all_of_ne hzx, QFormula.noVoidQuantifiers_all,
        QFormula.freeVars_renameVar_of_notMem_allVars hy.2, ih hy.2]
      split_ifs with hfx
      · have hzy : z ≠ y := Ne.symm hy.1
        simp [Finset.mem_insert, Finset.mem_erase, hzx, hzy]
      · exact Iff.rfl
  | ex z B ih =>
    simp only [QFormula.allVars_ex, Finset.mem_insert, not_or] at hy
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [QFormula.renameVar_ex_of_ne hzx, QFormula.noVoidQuantifiers_ex,
        QFormula.freeVars_renameVar_of_notMem_allVars hy.2, ih hy.2]
      split_ifs with hfx
      · have hzy : z ≠ y := Ne.symm hy.1
        simp [Finset.mem_insert, Finset.mem_erase, hzx, hzy]
      · exact Iff.rfl

private lemma substConst_renameVar_comm {u v z : ℕ} {c : L.Constants} {A : QFormula L}
    (hzu : z ≠ u) (hzv : z ≠ v) :
    (A.substConst z c).renameVar u v = (A.renameVar u v).substConst z c := by
  induction A with
  | pred P ts =>
    simp only [QFormula.substConst_pred, QFormula.renameVar_pred, QFormula.pred.injEq, heq_eq_eq,
      true_and]
    funext i
    cases ts i with
    | var w =>
      by_cases hwz : w = z <;> by_cases hwu : w = u
      · exact absurd (hwz.symm.trans hwu) hzu
      · subst hwz; simp [hzu]
      · subst hwu; simp [hwz, Ne.symm hzv]
      · simp [hwz, hwu]
    | const _ => rfl
  | neg _ ih | con _ ih => simp [ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | all w B ih =>
    by_cases hwz : w = z <;> by_cases hwu : w = u
    · exact absurd (hwz.symm.trans hwu) hzu
    · subst hwz; simp [QFormula.renameVar_all_of_ne hwu]
    · subst hwu; simp [QFormula.substConst_all_of_ne (Ne.symm hzu)]
    · simp [hwz, hwu, ih]
  | ex w B ih =>
    by_cases hwz : w = z <;> by_cases hwu : w = u
    · exact absurd (hwz.symm.trans hwu) hzu
    · subst hwz; simp [QFormula.renameVar_ex_of_ne hwu]
    · subst hwu; simp [QFormula.substConst_ex_of_ne (Ne.symm hzu)]
    · simp [hwz, hwu, ih]

/-- Alphabetic equivalence preserves syntactic complexity. -/
theorem QFormula.IsAlphaEquiv.complexity_eq {A B : QFormula L} (h : QFormula.IsAlphaEquiv A B) :
    B.complexity = A.complexity := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih2.trans ih1
  | neg _ ih => simpa [QFormula.complexity_neg]
  | con _ ih => simpa [QFormula.complexity_con]
  | and _ _ ih1 ih2 => simp only [QFormula.complexity_and, ih1, ih2]
  | or _ _ ih1 ih2 => simp only [QFormula.complexity_or, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp only [QFormula.complexity_all, QFormula.complexity_ex, ih]
  | alphaAll _ | alphaEx _ => simp [QFormula.complexity_renameVar]

/-- Alphabetic equivalence preserves `freeVars`. -/
theorem QFormula.IsAlphaEquiv.freeVars_eq {A B : QFormula L} (h : QFormula.IsAlphaEquiv A B) :
    B.freeVars = A.freeVars := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih2.trans ih1
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.freeVars_and, QFormula.freeVars_or, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp only [QFormula.freeVars_all, QFormula.freeVars_ex, ih]
  | @alphaAll x y A hy | @alphaEx x y A hy =>
    simp only [QFormula.freeVars_all, QFormula.freeVars_ex,
      QFormula.freeVars_renameVar_of_notMem_allVars hy]
    have hyf : y ∉ A.freeVars := fun hm ↦ hy (A.freeVars_subset_allVars hm)
    split_ifs with hfx
    · ext z; simp only [Finset.mem_erase, Finset.mem_insert]
      refine ⟨fun ⟨hzy, hm⟩ ↦ ?_, fun ⟨hzx, hz⟩ ↦ ⟨fun hzy ↦ hyf (hzy ▸ hz), .inr ⟨hzx, hz⟩⟩⟩
      rcases hm with rfl | h
      · exact absurd rfl hzy
      · exact h
    · ext z; simp only [Finset.mem_erase]
      exact ⟨fun h ↦ ⟨fun hzx ↦ hfx (hzx ▸ h.2), h.2⟩,
        fun h ↦ ⟨fun hzy ↦ hyf (hzy ▸ h.2), h.2⟩⟩

/-- Alphabetic equivalence preserves `NoVoidQuantifiers`. -/
theorem QFormula.IsAlphaEquiv.noVoidQuantifiers_iff {A B : QFormula L}
    (h : QFormula.IsAlphaEquiv A B) : A.NoVoidQuantifiers ↔ B.NoVoidQuantifiers := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | neg _ ih | con _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_or, ih1, ih2]
  | all x h' ih | ex x h' ih =>
    simp only [QFormula.noVoidQuantifiers_all, QFormula.noVoidQuantifiers_ex, h'.freeVars_eq, ih]
  | @alphaAll x y A hy | @alphaEx x y A hy =>
    have hyf : y ∉ A.freeVars := fun hm ↦ hy (A.freeVars_subset_allVars hm)
    simp only [QFormula.noVoidQuantifiers_all, QFormula.noVoidQuantifiers_ex,
      QFormula.freeVars_renameVar_of_notMem_allVars hy, noVoidQuantifiers_renameVar_iff hy]
    split_ifs with hfx
    · simp [hfx]
    · simp [hfx, hyf]

/-- Alphabetic equivalence preserves `IsSent`. -/
theorem QFormula.IsAlphaEquiv.isSent_iff {A B : QFormula L} (h : QFormula.IsAlphaEquiv A B) :
    A.IsSent ↔ B.IsSent := by
  simp only [QFormula.isSent_iff, h.freeVars_eq, h.noVoidQuantifiers_iff]

/-- Alphabetic equivalence is preserved under constant substitution `substConst z c`. -/
theorem QFormula.IsAlphaEquiv.substConst {A B : QFormula L} (h : QFormula.IsAlphaEquiv A B)
    (z : ℕ) (c : L.Constants) : QFormula.IsAlphaEquiv (A.substConst z c) (B.substConst z c) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | neg _ ih => exact .neg ih
  | con _ ih => exact .con ih
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all x h ih =>
    by_cases hx : x = z
    · subst hx; simp only [QFormula.substConst_all_self]; exact .all _ h
    · simp only [QFormula.substConst_all_of_ne hx]; exact .all x ih
  | ex x h ih =>
    by_cases hx : x = z
    · subst hx; simp only [QFormula.substConst_ex_self]; exact .ex _ h
    · simp only [QFormula.substConst_ex_of_ne hx]; exact .ex x ih
  | @alphaAll u v A hv =>
    by_cases hzu : z = u <;> by_cases hzv : z = v
    · subst hzu; subst hzv; simp only [QFormula.substConst_all_self]; exact .alphaAll hv
    · subst hzu; rw [QFormula.substConst_all_self, QFormula.substConst_all_of_ne (Ne.symm hzv)]
      have hne : z ∉ (A.renameVar z v).freeVars := by
        rw [QFormula.freeVars_renameVar_of_notMem_allVars hv]; split_ifs with hz
        · simp [Finset.mem_insert, Finset.mem_erase, hzv]
        · exact hz
      rw [QFormula.substConst_eq_self_of_notMem_freeVars hne]; exact .alphaAll hv
    · subst hzv
      have hv' : z ∉ A.freeVars := fun hm ↦ hv (A.freeVars_subset_allVars hm)
      rw [QFormula.substConst_all_of_ne (Ne.symm hzu), QFormula.substConst_all_self,
        QFormula.substConst_eq_self_of_notMem_freeVars hv']
      exact .alphaAll hv
    · rw [QFormula.substConst_all_of_ne (Ne.symm hzu), QFormula.substConst_all_of_ne (Ne.symm hzv),
        ← substConst_renameVar_comm hzu hzv]
      exact .alphaAll fun hm ↦ hv (allVars_substConst_subset A z c hm)
  | @alphaEx u v A hv =>
    by_cases hzu : z = u <;> by_cases hzv : z = v
    · subst hzu; subst hzv; simp only [QFormula.substConst_ex_self]; exact .alphaEx hv
    · subst hzu; rw [QFormula.substConst_ex_self, QFormula.substConst_ex_of_ne (Ne.symm hzv)]
      have hne : z ∉ (A.renameVar z v).freeVars := by
        rw [QFormula.freeVars_renameVar_of_notMem_allVars hv]; split_ifs with hz
        · simp [Finset.mem_insert, Finset.mem_erase, hzv]
        · exact hz
      rw [QFormula.substConst_eq_self_of_notMem_freeVars hne]; exact .alphaEx hv
    · subst hzv
      have hv' : z ∉ A.freeVars := fun hm ↦ hv (A.freeVars_subset_allVars hm)
      rw [QFormula.substConst_ex_of_ne (Ne.symm hzu), QFormula.substConst_ex_self,
        QFormula.substConst_eq_self_of_notMem_freeVars hv']
      exact .alphaEx hv
    · rw [QFormula.substConst_ex_of_ne (Ne.symm hzu), QFormula.substConst_ex_of_ne (Ne.symm hzv),
        ← substConst_renameVar_comm hzu hzv]
      exact .alphaEx fun hm ↦ hv (allVars_substConst_subset A z c hm)

private lemma mutuallyDerivable_of_isAlphaEquiv_aux [Infinite L.Constants] :
    ∀ (n : ℕ) {A B : QFormula L}, A.complexity ≤ n → A.IsSent →
      QFormula.IsAlphaEquiv A B → A.MutuallyDerivable B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hA h
    induction h with
    | refl _ => exact .refl hA
    | symm h' ih' => exact (ih' (h'.complexity_eq ▸ hn) (h'.isSent_iff.mpr hA)).symm
    | trans h1 _ ih1 ih2 =>
      exact (ih1 hn hA).trans (ih2 (h1.complexity_eq.symm ▸ hn) (h1.isSent_iff.mp hA))
    | neg _ ih' => exact (ih' (by simp at hn; omega) hA).neg
    | con _ ih' => exact (ih' (by simp at hn; omega) hA).con
    | and _ _ ih1 ih2 =>
      have hs := (QFormula.isSent_and _ _).mp hA
      exact (ih1 (by simp at hn; omega) hs.1).and (ih2 (by simp at hn; omega) hs.2)
    | or _ _ ih1 ih2 =>
      have hs := (QFormula.isSent_or _ _).mp hA
      exact (ih1 (by simp at hn; omega) hs.1).or (ih2 (by simp at hn; omega) hs.2)
    | @all x A₀ B₀ h' _ =>
      have hB : (B₀.all x).IsSent := (QFormula.IsAlphaEquiv.all x h').isSent_iff.mp hA
      obtain ⟨c, hc⟩ := (A₀.consts_finite.union B₀.consts_finite).infinite_compl.nonempty
      have hcA : c ∉ A₀.consts := fun hm ↦ hc (.inl hm)
      have hcB : c ∉ B₀.consts := fun hm ↦ hc (.inr hm)
      simp only [QFormula.complexity_all] at hn
      have hsub := ih (n - 1) (by omega)
        (by rw [QFormula.complexity_substConst]; omega) (hA.substConst_of_all c)
        (h'.substConst x c)
      refine ⟨?_, ?_⟩
      · refine .allIntro hB hcB (fun G hG hm ↦ ?_) (hsub.1.cut fun _ hm _ ↦ ?_)
        · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcA hm
        · rcases Set.mem_singleton_iff.mp hm with rfl
          exact .allElim c (.ax (Set.mem_singleton _) hA)
      · refine .allIntro hA hcA (fun G hG hm ↦ ?_) (hsub.2.cut fun _ hm _ ↦ ?_)
        · rw [Set.mem_singleton_iff.mp hG] at hm; exact hcB hm
        · rcases Set.mem_singleton_iff.mp hm with rfl
          exact .allElim c (.ax (Set.mem_singleton _) hB)
    | @ex x A₀ B₀ h' _ =>
      have hB : (B₀.ex x).IsSent := (QFormula.IsAlphaEquiv.ex x h').isSent_iff.mp hA
      obtain ⟨c, hc⟩ := (A₀.consts_finite.union B₀.consts_finite).infinite_compl.nonempty
      have hcA : c ∉ A₀.consts := fun hm ↦ hc (.inl hm)
      have hcB : c ∉ B₀.consts := fun hm ↦ hc (.inr hm)
      simp only [QFormula.complexity_ex] at hn
      have hsub := ih (n - 1) (by omega)
        (by rw [QFormula.complexity_substConst]; omega) (hA.substConst_of_ex c)
        (h'.substConst x c)
      refine ⟨?_, ?_⟩
      · refine .exElim hcA hcB (fun G hG hm ↦ ?_) (.ax (Set.mem_singleton _) hA)
          (.exIntro c hB (hsub.1.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        rw [Set.mem_singleton_iff.mp hG] at hm; exact hcA hm
      · refine .exElim hcB hcA (fun G hG hm ↦ ?_) (.ax (Set.mem_singleton _) hB)
          (.exIntro c hA (hsub.2.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        rw [Set.mem_singleton_iff.mp hG] at hm; exact hcB hm
    | @alphaAll x y A₀ hy =>
      have hB : ((A₀.renameVar x y).all y).IsSent := hA.all_renameVar hy
      obtain ⟨c, hc⟩ := A₀.consts_finite.infinite_compl.nonempty
      have hcR : c ∉ (A₀.renameVar x y).consts := fun hm ↦ hc (consts_renameVar x y A₀ ▸ hm)
      refine ⟨?_, ?_⟩
      · refine .allIntro hB hcR (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
          ?_
        rw [QFormula.renameVar_substConst hy]; exact .allElim c (.ax (Set.mem_singleton _) hA)
      · refine .allIntro hA hc (fun G hG hm ↦ hcR (by simpa [Set.mem_singleton_iff.mp hG] using hm))
          ?_
        rw [← QFormula.renameVar_substConst hy]; exact .allElim c (.ax (Set.mem_singleton _) hB)
    | @alphaEx x y A₀ hy =>
      have hB : ((A₀.renameVar x y).ex y).IsSent := hA.ex_renameVar hy
      obtain ⟨c, hc⟩ := A₀.consts_finite.infinite_compl.nonempty
      have hcR : c ∉ (A₀.renameVar x y).consts := fun hm ↦ hc (consts_renameVar x y A₀ ▸ hm)
      refine ⟨?_, ?_⟩
      · refine .exElim hc hcR (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
          (.ax (Set.mem_singleton _) hA) (.exIntro c hB ?_)
        rw [QFormula.renameVar_substConst hy]
        exact .ax (Set.mem_insert _ _) (hA.substConst_of_ex c)
      · refine .exElim hcR hc (fun G hG hm ↦ hcR (by simpa [Set.mem_singleton_iff.mp hG] using hm))
          (.ax (Set.mem_singleton _) hB) (.exIntro c hA ?_)
        rw [← QFormula.renameVar_substConst hy]
        exact .ax (Set.mem_insert _ _) (hB.substConst_of_ex c)

/-- **Proposition 5.5**: every sentence `A` is mutually derivable in $ND_{QF}$ with any
alphabetic variant `A'`. -/
theorem QFormula.IsAlphaEquiv.mutuallyDerivable [Infinite L.Constants] {A A' : QFormula L}
    (hA : A.IsSent) (h : QFormula.IsAlphaEquiv A A') : A.MutuallyDerivable A' :=
  mutuallyDerivable_of_isAlphaEquiv_aux A.complexity le_rfl hA h

end AlphabeticVariants

end
end Papers.arxiv_2604_18526
