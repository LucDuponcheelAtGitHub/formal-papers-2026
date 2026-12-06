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

public import Papers.arxiv_2604_18526.TwistAlgebra

/-!
# Complete Endomorphisms of the Six-Valued Twist Structure

This module defines complete endomorphisms (`TwistEndo`) of the six-valued twist structure
`TwistVal` preserving `and`, `or`, `negOp`, `conOp`, `forallOp`, and `existsOp`, and constructs
the four endomorphisms (`endId`, `endSwapBN`, `endCollapseB`, `endCollapseN`) that jointly
separate all six semantic values on their designated coordinate `pos`.

## Main declarations

- `TwistEndo`: structure of complete endomorphisms of `TwistVal`.
- `TwistEndo.map_forallOp`, `TwistEndo.map_existsOp`: universe-polymorphic quantifier preservation
  lemmas derived from subset preservation.
- `TwistEndo.endId`, `TwistEndo.endSwapBN`, `TwistEndo.endCollapseB`, `TwistEndo.endCollapseN`:
  the four separating complete endomorphisms.
- `TwistVal.eq_of_endo_pos_eq`: two values in `TwistVal` agree iff their images under the four
  endomorphisms agree on the designated (`pos`) coordinate.

## Source correspondence

`QLETF+.tex`:
- Auxiliary algebraic tool for the congruence / replacement properties in **Theorem 3.7**
  (Section 3) and **Theorem 5.4** (Section 5).

-/

namespace Papers.arxiv_2604_18526

/-- A complete endomorphism of `TwistVal` preserving all propositional connectives and infinitary
quantifier operations `forallOp` and `existsOp` over subsets of `TwistVal`. -/
public structure TwistEndo where
  /-- Underlying map `TwistVal → TwistVal`. -/
  toFun : TwistVal → TwistVal
  /-- Preservation of twist conjunction. -/
  map_and : ∀ z w : TwistVal, toFun (z.and w) = (toFun z).and (toFun w)
  /-- Preservation of twist disjunction. -/
  map_or : ∀ z w : TwistVal, toFun (z.or w) = (toFun z).or (toFun w)
  /-- Preservation of twist negation. -/
  map_negOp : ∀ z : TwistVal, toFun z.negOp = (toFun z).negOp
  /-- Preservation of twist reliability. -/
  map_conOp : ∀ z : TwistVal, toFun z.conOp = (toFun z).conOp
  /-- Preservation of infinitary universal quantification over subsets of `TwistVal`. -/
  map_forallOp_set : ∀ S : Set TwistVal,
    toFun (TwistVal.forallOp (Subtype.val : S → TwistVal)) =
      TwistVal.forallOp (fun x : S ↦ toFun x.1)
  /-- Preservation of infinitary existential quantification over subsets of `TwistVal`. -/
  map_existsOp_set : ∀ S : Set TwistVal,
    toFun (TwistVal.existsOp (Subtype.val : S → TwistVal)) =
      TwistVal.existsOp (fun x : S ↦ toFun x.1)

namespace TwistEndo

public section

instance instFunLike : FunLike TwistEndo TwistVal TwistVal where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; cases h; rfl

@[simp]
theorem coe_mk (toFun : TwistVal → TwistVal)
    (map_and : ∀ z w : TwistVal, toFun (z.and w) = (toFun z).and (toFun w))
    (map_or : ∀ z w : TwistVal, toFun (z.or w) = (toFun z).or (toFun w))
    (map_negOp : ∀ z : TwistVal, toFun z.negOp = (toFun z).negOp)
    (map_conOp : ∀ z : TwistVal, toFun z.conOp = (toFun z).conOp)
    (map_forallOp_set : ∀ S : Set TwistVal,
      toFun (TwistVal.forallOp (Subtype.val : S → TwistVal)) =
        TwistVal.forallOp (fun x : S ↦ toFun x.1))
    (map_existsOp_set : ∀ S : Set TwistVal,
      toFun (TwistVal.existsOp (Subtype.val : S → TwistVal)) =
        TwistVal.existsOp (fun x : S ↦ toFun x.1)) :
    ⇑(⟨toFun, map_and, map_or, map_negOp, map_conOp, map_forallOp_set, map_existsOp_set⟩ :
      TwistEndo) = toFun := rfl

private lemma set_range_comp_eq {D : Type*} {β : Type*} (f : D → TwistVal) (h : TwistVal → β) :
    Set.range (fun a ↦ h (f a)) = Set.range (fun x : Set.range f ↦ h x.1) := by
  ext b
  simp

private lemma forallOp_comp_eq_range {D : Type*} (f : D → TwistVal) (σ : TwistVal → TwistVal) :
    TwistVal.forallOp (fun a ↦ σ (f a)) = TwistVal.forallOp (fun x : Set.range f ↦ σ x.1) := by
  apply TwistVal.ext
  · simp only [TwistVal.pos_forallOp_eq_sInf]
    rw [set_range_comp_eq f (fun z ↦ (σ z).pos)]
  · simp only [TwistVal.neg_forallOp_eq_sSup]
    rw [set_range_comp_eq f (fun z ↦ (σ z).neg)]
  · simp only [TwistVal.rel_forallOp_eq_sInf_sup_sSup]
    rw [set_range_comp_eq f (fun z ↦ (σ z).rel ⊓ (σ z).pos),
      set_range_comp_eq f (fun z ↦ (σ z).rel ⊓ (σ z).neg)]

private lemma existsOp_comp_eq_range {D : Type*} (f : D → TwistVal) (σ : TwistVal → TwistVal) :
    TwistVal.existsOp (fun a ↦ σ (f a)) = TwistVal.existsOp (fun x : Set.range f ↦ σ x.1) := by
  apply TwistVal.ext
  · simp only [TwistVal.pos_existsOp_eq_sSup]
    rw [set_range_comp_eq f (fun z ↦ (σ z).pos)]
  · simp only [TwistVal.neg_existsOp_eq_sInf]
    rw [set_range_comp_eq f (fun z ↦ (σ z).neg)]
  · simp only [TwistVal.rel_existsOp_eq_sInf_sup_sSup]
    rw [set_range_comp_eq f (fun z ↦ (σ z).rel ⊓ (σ z).neg),
      set_range_comp_eq f (fun z ↦ (σ z).rel ⊓ (σ z).pos)]

/-- Every complete endomorphism preserves `TwistVal.forallOp` over any index type `D`. -/
theorem map_forallOp (e : TwistEndo) {D : Type*} (f : D → TwistVal) :
    e (TwistVal.forallOp f) = TwistVal.forallOp (fun a ↦ e (f a)) := by
  have hf : TwistVal.forallOp f = TwistVal.forallOp (Subtype.val : Set.range f → TwistVal) :=
    forallOp_comp_eq_range f id
  have hr : TwistVal.forallOp (fun a ↦ e (f a)) =
      TwistVal.forallOp (fun x : Set.range f ↦ e x.1) :=
    forallOp_comp_eq_range f e
  change e.toFun (TwistVal.forallOp f) = _
  rw [hf, hr]
  exact e.map_forallOp_set (Set.range f)

/-- Every complete endomorphism preserves `TwistVal.existsOp` over any index type `D`. -/
theorem map_existsOp (e : TwistEndo) {D : Type*} (f : D → TwistVal) :
    e (TwistVal.existsOp f) = TwistVal.existsOp (fun a ↦ e (f a)) := by
  have hf : TwistVal.existsOp f = TwistVal.existsOp (Subtype.val : Set.range f → TwistVal) :=
    existsOp_comp_eq_range f id
  have hr : TwistVal.existsOp (fun a ↦ e (f a)) =
      TwistVal.existsOp (fun x : Set.range f ↦ e x.1) :=
    existsOp_comp_eq_range f e
  change e.toFun (TwistVal.existsOp f) = _
  rw [hf, hr]
  exact e.map_existsOp_set (Set.range f)

private lemma map_existsOp_of_forall {σ : TwistVal → TwistVal}
    (hneg : ∀ z : TwistVal, σ z.negOp = (σ z).negOp)
    {D : Type*} (f : D → TwistVal)
    (hall : σ (TwistVal.forallOp fun a ↦ (f a).negOp) =
      TwistVal.forallOp fun a ↦ σ (f a).negOp) :
    σ (TwistVal.existsOp f) = TwistVal.existsOp (fun a ↦ σ (f a)) := by
  have h0 : TwistVal.existsOp f = (TwistVal.forallOp (fun a ↦ (f a).negOp)).negOp := by
    simp [TwistVal.negOp_forallOp]
  rw [h0, hneg, hall]
  simp only [hneg, TwistVal.negOp_forallOp, TwistVal.negOp_negOp]

/-- The identity complete endomorphism on `TwistVal`. -/
@[expose] def endId : TwistEndo where
  toFun := id
  map_and _ _ := rfl
  map_or _ _ := rfl
  map_negOp _ := rfl
  map_conOp _ := rfl
  map_forallOp_set _ := rfl
  map_existsOp_set _ := rfl

@[simp]
theorem endId_apply (z : TwistVal) : endId z = z := rfl

private def swapBNFun (z : TwistVal) : TwistVal :=
  if z.pos = z.neg then TwistVal.mk (!z.pos) (!z.neg) false (by
    rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  else z

private lemma swapBNFun_cases (z : TwistVal) :
    (z = TwistVal.valT → swapBNFun z = TwistVal.valT) ∧
    (z = TwistVal.valT0 → swapBNFun z = TwistVal.valT0) ∧
    (z = TwistVal.valB → swapBNFun z = TwistVal.valN) ∧
    (z = TwistVal.valN → swapBNFun z = TwistVal.valB) ∧
    (z = TwistVal.valF0 → swapBNFun z = TwistVal.valF0) ∧
    (z = TwistVal.valF → swapBNFun z = TwistVal.valF) := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma swapBNFun_negOp (z : TwistVal) : swapBNFun z.negOp = (swapBNFun z).negOp := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma forallOp_eq_valT_iff {D : Type*} (f : D → TwistVal) :
    TwistVal.forallOp f = TwistVal.valT ↔ ∀ a, f a = TwistVal.valT := by
  constructor
  · intro h a
    have hp := congrArg TwistVal.pos h
    have hr := congrArg TwistVal.rel h
    rw [TwistVal.pos_valT, TwistVal.pos_forallOp_eq_true_iff] at hp
    rw [TwistVal.rel_valT, TwistVal.rel_forallOp_eq_true_iff] at hr
    rcases hr with hall | ⟨b, hb⟩
    · exact TwistVal.ext (hall a).2 (TwistVal.neg_eq_not_pos_of_rel (hall a).1 ▸ by
        rw [(hall a).2]; rfl) (hall a).1
    · exfalso; have hpb := hp b
      exact (TwistVal.not_both_zero_one_of_rel hb.1).2 ⟨hpb, hb.2⟩
  · intro h; apply TwistVal.ext
    · rw [TwistVal.pos_valT, TwistVal.pos_forallOp_eq_true_iff]; intro a; simp [h a]
    · rw [TwistVal.neg_valT, TwistVal.neg_forallOp_eq_false_iff]; intro a; simp [h a]
    · rw [TwistVal.rel_valT, TwistVal.rel_forallOp_eq_true_iff]
      exact .inl fun a ↦ by simp [h a]

private lemma forallOp_eq_valF_iff {D : Type*} (f : D → TwistVal) :
    TwistVal.forallOp f = TwistVal.valF ↔ ∃ a, f a = TwistVal.valF := by
  constructor
  · intro h
    have hn := congrArg TwistVal.neg h
    have hr := congrArg TwistVal.rel h
    rw [TwistVal.neg_valF, TwistVal.neg_forallOp_eq_true_iff] at hn
    rw [TwistVal.rel_valF, TwistVal.rel_forallOp_eq_true_iff] at hr
    rcases hr with hall | ⟨a, hrel, hneg⟩
    · exfalso; rcases hn with ⟨b, hb⟩
      exact (TwistVal.not_both_zero_one_of_rel (hall b).1).2 ⟨(hall b).2, hb⟩
    · exact ⟨a, TwistVal.ext (TwistVal.pos_eq_not_neg_of_rel hrel ▸ by rw [hneg]; rfl) hneg hrel⟩
  · rintro ⟨a, ha⟩; apply TwistVal.ext
    · rw [TwistVal.pos_valF, TwistVal.pos_forallOp_eq_false_iff]; exact ⟨a, by simp [ha]⟩
    · rw [TwistVal.neg_valF, TwistVal.neg_forallOp_eq_true_iff]; exact ⟨a, by simp [ha]⟩
    · rw [TwistVal.rel_valF, TwistVal.rel_forallOp_eq_true_iff]
      exact .inr ⟨a, by simp [ha]⟩

private lemma forallOp_eq_valB_iff {D : Type*} (f : D → TwistVal) :
    TwistVal.forallOp f = TwistVal.valB ↔
      (∀ a, (f a).pos = true) ∧ (∃ a, f a = TwistVal.valB) := by
  constructor
  · intro h
    have hp := (TwistVal.pos_forallOp_eq_true_iff f).mp (congrArg TwistVal.pos h)
    have hn := (TwistVal.neg_forallOp_eq_true_iff f).mp (congrArg TwistVal.neg h)
    refine ⟨hp, ?_⟩
    rcases hn with ⟨a, hna⟩
    have hrel : (f a).rel = false := by
      by_contra hrt; simp only [Bool.not_eq_false] at hrt
      exact (TwistVal.not_both_zero_one_of_rel hrt).2 ⟨hp a, hna⟩
    exact ⟨a, TwistVal.ext (hp a) hna hrel⟩
  · rintro ⟨hp, a, ha⟩
    apply TwistVal.ext
    · exact (TwistVal.pos_forallOp_eq_true_iff f).mpr hp
    · exact (TwistVal.neg_forallOp_eq_true_iff f).mpr ⟨a, by simp [ha]⟩
    · rw [TwistVal.rel_valB]
      by_contra hrt; rw [Bool.not_eq_false, TwistVal.rel_forallOp_eq_true_iff] at hrt
      rcases hrt with hall | ⟨b, hrel, hneg⟩
      · have := (hall a).1; simp [ha] at this
      · exact (TwistVal.not_both_zero_one_of_rel hrel).2 ⟨hp b, hneg⟩

private lemma forallOp_eq_valN_iff {D : Type*} (f : D → TwistVal) :
    TwistVal.forallOp f = TwistVal.valN ↔
      (∀ a, (f a).neg = false) ∧ (∃ a, f a = TwistVal.valN) := by
  constructor
  · intro h
    have hp := (TwistVal.pos_forallOp_eq_false_iff f).mp (congrArg TwistVal.pos h)
    have hn := (TwistVal.neg_forallOp_eq_false_iff f).mp (congrArg TwistVal.neg h)
    refine ⟨hn, ?_⟩
    rcases hp with ⟨a, hpa⟩
    have hrel : (f a).rel = false := by
      by_contra hrt; simp only [Bool.not_eq_false] at hrt
      have hnb := (TwistVal.not_both_zero_one_of_rel hrt).1
      simp [hpa, hn a] at hnb
    exact ⟨a, TwistVal.ext hpa (hn a) hrel⟩
  · rintro ⟨hn, a, ha⟩
    apply TwistVal.ext
    · exact (TwistVal.pos_forallOp_eq_false_iff f).mpr ⟨a, by simp [ha]⟩
    · exact (TwistVal.neg_forallOp_eq_false_iff f).mpr hn
    · rw [TwistVal.rel_valN]
      by_contra hrt; rw [Bool.not_eq_false, TwistVal.rel_forallOp_eq_true_iff] at hrt
      rcases hrt with hall | ⟨b, _, hneg⟩
      · have := (hall a).1; simp [ha] at this
      · have := hn b; simp [hneg] at this

private lemma swapBNFun_forallOp {D : Type*} (f : D → TwistVal) :
    swapBNFun (TwistVal.forallOp f) = TwistVal.forallOp (fun a ↦ swapBNFun (f a)) := by
  have h1 : ∀ z : TwistVal, swapBNFun z = TwistVal.valT ↔ z = TwistVal.valT := by
    intro z; rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ∀ z : TwistVal, swapBNFun z = TwistVal.valF ↔ z = TwistVal.valF := by
    intro z; rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ∀ z : TwistVal, swapBNFun z = TwistVal.valB ↔ z = TwistVal.valN := by
    intro z; rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ∀ z : TwistVal, swapBNFun z = TwistVal.valN ↔ z = TwistVal.valB := by
    intro z; rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases TwistVal.cases_six (TwistVal.forallOp f) with hT | hT0 | hB | hN | hF0 | hF
  · rw [hT, (swapBNFun_cases _).1 rfl]; symm; rw [forallOp_eq_valT_iff]
    intro a; rw [h1]; exact (forallOp_eq_valT_iff f).mp hT a
  · have hp := (TwistVal.pos_forallOp_eq_true_iff f).mp (congrArg TwistVal.pos hT0)
    have hn := (TwistVal.neg_forallOp_eq_false_iff f).mp (congrArg TwistVal.neg hT0)
    have hfix : ∀ a, swapBNFun (f a) = f a := fun a ↦ by
      have hpa := hp a; have hna := hn a
      rcases TwistVal.cases_six (f a) with he | he | he | he | he | he <;> rw [he]
      all_goals
        rw [he] at hpa hna
        first | exact absurd hpa (by decide) | exact absurd hna (by decide) | decide
    simp only [hfix, hT0]; exact (swapBNFun_cases _).2.1 rfl
  · rw [hB, (swapBNFun_cases _).2.2.1 rfl]; symm; rw [forallOp_eq_valN_iff]
    obtain ⟨hp, a, ha⟩ := (forallOp_eq_valB_iff f).mp hB
    refine ⟨fun b ↦ ?_, ⟨a, (h4 _).mpr ha⟩⟩
    have hpb := hp b
    rcases TwistVal.cases_six (f b) with he | he | he | he | he | he <;> rw [he]
    all_goals
      rw [he] at hpb
      first | exact absurd hpb (by decide) | decide
  · rw [hN, (swapBNFun_cases _).2.2.2.1 rfl]; symm; rw [forallOp_eq_valB_iff]
    obtain ⟨hn, a, ha⟩ := (forallOp_eq_valN_iff f).mp hN
    refine ⟨fun b ↦ ?_, ⟨a, (h3 _).mpr ha⟩⟩
    have hnb := hn b
    rcases TwistVal.cases_six (f b) with he | he | he | he | he | he <;> rw [he]
    all_goals
      rw [he] at hnb
      first | exact absurd hnb (by decide) | decide
  · have hp := (TwistVal.pos_forallOp_eq_false_iff f).mp (congrArg TwistVal.pos hF0)
    have hn := (TwistVal.neg_forallOp_eq_true_iff f).mp (congrArg TwistVal.neg hF0)
    have hr : (TwistVal.forallOp f).rel = false := by rw [hF0]; rfl
    have hnotF : ∀ b, f b ≠ TwistVal.valF := fun b hb ↦ by
      have : (TwistVal.forallOp f).rel = true :=
        (TwistVal.rel_forallOp_eq_true_iff f).mpr (.inr ⟨b, by simp [hb]⟩)
      simp [hr] at this
    rcases hp with ⟨a₀, hpa₀⟩; rcases hn with ⟨a₁, hna₁⟩
    rw [hF0, (swapBNFun_cases _).2.2.2.2.1 rfl]
    symm; apply TwistVal.ext
    · rw [TwistVal.pos_valF0, TwistVal.pos_forallOp_eq_false_iff]
      refine ⟨a₁, ?_⟩
      rcases TwistVal.cases_six (f a₁) with he | he | he | he | he | he
      · rw [he] at hna₁; exact absurd hna₁ (by decide)
      · rw [he] at hna₁; exact absurd hna₁ (by decide)
      · rw [he]; decide
      · rw [he] at hna₁; exact absurd hna₁ (by decide)
      · rw [he]; decide
      · exact absurd he (hnotF a₁)
    · rw [TwistVal.neg_valF0, TwistVal.neg_forallOp_eq_true_iff]
      refine ⟨a₀, ?_⟩
      rcases TwistVal.cases_six (f a₀) with he | he | he | he | he | he
      · rw [he] at hpa₀; exact absurd hpa₀ (by decide)
      · rw [he] at hpa₀; exact absurd hpa₀ (by decide)
      · rw [he] at hpa₀; exact absurd hpa₀ (by decide)
      · rw [he]; decide
      · rw [he]; decide
      · exact absurd he (hnotF a₀)
    · rw [TwistVal.rel_valF0]; by_contra hrt
      rw [Bool.not_eq_false, TwistVal.rel_forallOp_eq_true_iff] at hrt
      rcases hrt with hall | ⟨b, hb1, hb2⟩
      · have hbt := (h1 (f a₀)).mp (TwistVal.ext (hall a₀).2
          (TwistVal.neg_eq_not_pos_of_rel (hall a₀).1 ▸ by rw [(hall a₀).2]; rfl) (hall a₀).1)
        simp [hbt] at hpa₀
      · have hbf := (h2 (f b)).mp (TwistVal.ext
          (TwistVal.pos_eq_not_neg_of_rel hb1 ▸ by rw [hb2]; rfl) hb2 hb1)
        exact hnotF b hbf
  · rw [hF, (swapBNFun_cases _).2.2.2.2.2 rfl]; symm; rw [forallOp_eq_valF_iff]
    obtain ⟨a, ha⟩ := (forallOp_eq_valF_iff f).mp hF
    exact ⟨a, (h2 _).mpr ha⟩

/-- Complete endomorphism swapping `valB` and `valN` while fixing `{valT, valT0, valF0, valF}`. -/
def endSwapBN : TwistEndo where
  toFun := swapBNFun
  map_and z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_or z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_negOp := swapBNFun_negOp
  map_conOp z := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_forallOp_set _ := swapBNFun_forallOp _
  map_existsOp_set _ := map_existsOp_of_forall swapBNFun_negOp _ (swapBNFun_forallOp _)

@[simp] theorem endSwapBN_valT : endSwapBN TwistVal.valT = TwistVal.valT := by
  change swapBNFun TwistVal.valT = TwistVal.valT; decide
@[simp] theorem endSwapBN_valT0 : endSwapBN TwistVal.valT0 = TwistVal.valT0 := by
  change swapBNFun TwistVal.valT0 = TwistVal.valT0; decide
@[simp] theorem endSwapBN_valB : endSwapBN TwistVal.valB = TwistVal.valN := by
  change swapBNFun TwistVal.valB = TwistVal.valN; decide
@[simp] theorem endSwapBN_valN : endSwapBN TwistVal.valN = TwistVal.valB := by
  change swapBNFun TwistVal.valN = TwistVal.valB; decide
@[simp] theorem endSwapBN_valF0 : endSwapBN TwistVal.valF0 = TwistVal.valF0 := by
  change swapBNFun TwistVal.valF0 = TwistVal.valF0; decide
@[simp] theorem endSwapBN_valF : endSwapBN TwistVal.valF = TwistVal.valF := by
  change swapBNFun TwistVal.valF = TwistVal.valF; decide

private def collapseFun (mid : TwistVal) (z : TwistVal) : TwistVal :=
  if z.rel = true then z else mid

private lemma collapseFun_forallOp {mid : TwistVal}
    (hmid_eq : mid = TwistVal.valB ∨ mid = TwistVal.valN)
    {D : Type*} (f : D → TwistVal) :
    collapseFun mid (TwistVal.forallOp f) = TwistVal.forallOp (fun a ↦ collapseFun mid (f a)) := by
  by_cases hT : TwistVal.forallOp f = TwistVal.valT
  · have ha : ∀ a, f a = TwistVal.valT := (forallOp_eq_valT_iff f).mp hT
    have h1 : ∀ a, collapseFun mid (f a) = TwistVal.valT := fun a ↦ by simp [collapseFun, ha a]
    rw [hT]; simp only [collapseFun, TwistVal.rel_valT, ↓reduceIte]
    exact ((forallOp_eq_valT_iff _).mpr h1).symm
  · by_cases hF : TwistVal.forallOp f = TwistVal.valF
    · obtain ⟨a, ha⟩ := (forallOp_eq_valF_iff f).mp hF
      have h1 : collapseFun mid (f a) = TwistVal.valF := by simp [collapseFun, ha]
      rw [hF]; simp only [collapseFun, TwistVal.rel_valF, ↓reduceIte]
      exact ((forallOp_eq_valF_iff _).mpr ⟨a, h1⟩).symm
    · have hr : (TwistVal.forallOp f).rel = false := by
        rcases TwistVal.cases_six (TwistVal.forallOp f) with h | h | h | h | h | h
        · exact absurd h hT
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exact absurd h hF
      have hex : ∃ a, f a ≠ TwistVal.valT := by
        by_contra hall; push Not at hall; exact hT ((forallOp_eq_valT_iff f).mpr hall)
      have hnoF : ∀ a, f a ≠ TwistVal.valF := fun a ha ↦
        hF ((forallOp_eq_valF_iff f).mpr ⟨a, ha⟩)
      have hrelF : ∀ a, (f a).rel = true → f a = TwistVal.valT := fun a hra ↦ by
        rcases TwistVal.cases_six (f a) with he | he | he | he | he | he
        · exact he
        · simp [he] at hra
        · simp [he] at hra
        · simp [he] at hra
        · simp [he] at hra
        · exact absurd he (hnoF a)
      obtain ⟨a₀, ha₀⟩ := hex
      have ha₀_rel : (f a₀).rel = false := Bool.eq_false_iff.mpr fun hra₀ ↦ ha₀ (hrelF a₀ hra₀)
      have hmid_a₀ : collapseFun mid (f a₀) = mid := by simp [collapseFun, ha₀_rel]
      simp only [collapseFun, hr]; symm
      rcases hmid_eq with rfl | rfl
      · refine (forallOp_eq_valB_iff _).mpr ⟨fun a ↦ ?_, ⟨a₀, hmid_a₀⟩⟩
        split_ifs with hra
        · rw [hrelF a hra]; rfl
        · rfl
      · refine (forallOp_eq_valN_iff _).mpr ⟨fun a ↦ ?_, ⟨a₀, hmid_a₀⟩⟩
        split_ifs with hra
        · rw [hrelF a hra]; rfl
        · rfl

private lemma collapseFun_negOp_B (z : TwistVal) :
    collapseFun TwistVal.valB z.negOp = (collapseFun TwistVal.valB z).negOp := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma collapseFun_negOp_N (z : TwistVal) :
    collapseFun TwistVal.valN z.negOp = (collapseFun TwistVal.valN z).negOp := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Complete endomorphism collapsing all unreliable values `{valT0, valB, valN, valF0}` to `valB`
while fixing `{valT, valF}`. -/
def endCollapseB : TwistEndo where
  toFun := collapseFun TwistVal.valB
  map_and z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_or z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_negOp := collapseFun_negOp_B
  map_conOp z := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_forallOp_set _ := collapseFun_forallOp (.inl rfl) _
  map_existsOp_set _ :=
    map_existsOp_of_forall collapseFun_negOp_B _ (collapseFun_forallOp (.inl rfl) _)

/-- Complete endomorphism collapsing all unreliable values `{valT0, valB, valN, valF0}` to `valN`
while fixing `{valT, valF}`. -/
def endCollapseN : TwistEndo where
  toFun := collapseFun TwistVal.valN
  map_and z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_or z w := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_negOp := collapseFun_negOp_N
  map_conOp z := by rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_forallOp_set _ := collapseFun_forallOp (.inr rfl) _
  map_existsOp_set _ :=
    map_existsOp_of_forall collapseFun_negOp_N _ (collapseFun_forallOp (.inr rfl) _)

@[simp] theorem endCollapseB_valT : endCollapseB TwistVal.valT = TwistVal.valT := by
  change collapseFun TwistVal.valB TwistVal.valT = TwistVal.valT; decide
@[simp] theorem endCollapseB_valT0 : endCollapseB TwistVal.valT0 = TwistVal.valB := by
  change collapseFun TwistVal.valB TwistVal.valT0 = TwistVal.valB; decide
@[simp] theorem endCollapseB_valB : endCollapseB TwistVal.valB = TwistVal.valB := by
  change collapseFun TwistVal.valB TwistVal.valB = TwistVal.valB; decide
@[simp] theorem endCollapseB_valN : endCollapseB TwistVal.valN = TwistVal.valB := by
  change collapseFun TwistVal.valB TwistVal.valN = TwistVal.valB; decide
@[simp] theorem endCollapseB_valF0 : endCollapseB TwistVal.valF0 = TwistVal.valB := by
  change collapseFun TwistVal.valB TwistVal.valF0 = TwistVal.valB; decide
@[simp] theorem endCollapseB_valF : endCollapseB TwistVal.valF = TwistVal.valF := by
  change collapseFun TwistVal.valB TwistVal.valF = TwistVal.valF; decide

@[simp] theorem endCollapseN_valT : endCollapseN TwistVal.valT = TwistVal.valT := by
  change collapseFun TwistVal.valN TwistVal.valT = TwistVal.valT; decide
@[simp] theorem endCollapseN_valT0 : endCollapseN TwistVal.valT0 = TwistVal.valN := by
  change collapseFun TwistVal.valN TwistVal.valT0 = TwistVal.valN; decide
@[simp] theorem endCollapseN_valB : endCollapseN TwistVal.valB = TwistVal.valN := by
  change collapseFun TwistVal.valN TwistVal.valB = TwistVal.valN; decide
@[simp] theorem endCollapseN_valN : endCollapseN TwistVal.valN = TwistVal.valN := by
  change collapseFun TwistVal.valN TwistVal.valN = TwistVal.valN; decide
@[simp] theorem endCollapseN_valF0 : endCollapseN TwistVal.valF0 = TwistVal.valN := by
  change collapseFun TwistVal.valN TwistVal.valF0 = TwistVal.valN; decide
@[simp] theorem endCollapseN_valF : endCollapseN TwistVal.valF = TwistVal.valF := by
  change collapseFun TwistVal.valN TwistVal.valF = TwistVal.valF; decide

end

end TwistEndo

public section

/-- The four complete endomorphisms `endId`, `endSwapBN`, `endCollapseB`, and `endCollapseN`
jointly separate all six truth values of `TwistVal` on their designated (`pos`) coordinate. -/
theorem TwistVal.eq_of_endo_pos_eq {z w : TwistVal}
    (hId : z.pos = w.pos)
    (hBN : (TwistEndo.endSwapBN z).pos = (TwistEndo.endSwapBN w).pos)
    (hCB : (TwistEndo.endCollapseB z).pos = (TwistEndo.endCollapseB w).pos)
    (hCN : (TwistEndo.endCollapseN z).pos = (TwistEndo.endCollapseN w).pos) :
    z = w := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [TwistEndo.endSwapBN_valT, TwistEndo.endSwapBN_valT0, TwistEndo.endSwapBN_valB,
      TwistEndo.endSwapBN_valN, TwistEndo.endSwapBN_valF0, TwistEndo.endSwapBN_valF,
      TwistEndo.endCollapseB_valT, TwistEndo.endCollapseB_valT0, TwistEndo.endCollapseB_valB,
      TwistEndo.endCollapseB_valN, TwistEndo.endCollapseB_valF0, TwistEndo.endCollapseB_valF,
      TwistEndo.endCollapseN_valT, TwistEndo.endCollapseN_valT0, TwistEndo.endCollapseN_valB,
      TwistEndo.endCollapseN_valN, TwistEndo.endCollapseN_valF0, TwistEndo.endCollapseN_valF,
      TwistVal.pos_valT, TwistVal.pos_valT0, TwistVal.pos_valB, TwistVal.pos_valN,
      TwistVal.pos_valF0, TwistVal.pos_valF] at hId hBN hCB hCN <;>
    first | rfl | simp at hId hBN hCB hCN

end

end Papers.arxiv_2604_18526
