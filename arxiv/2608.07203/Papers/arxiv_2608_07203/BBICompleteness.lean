module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.Defs

import Mathlib.Order.Zorn

/-!
# Soundness and Single-Unit Canonical Completeness for BBI

This module establishes soundness and single-unit relational resource-frame completeness for
Boolean bunched implications (`BBIExtDerives` and `BBIDerives`) over an arbitrary propositional
variable type `K : Type u`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via Zorn's lemma without countability assumptions.

## Main declarations

- `BBIExtDerives.validInModel`, `BBIExtDerives.validOnFrame`, `BBIDerives.validInModel`,
  `BBIDerives.validOnFrame`: soundness of Hilbert BBI derivations with respect to `ResourceFrame`.
- `BBIExtDerives.Consistent`, `BBIExtDerives.IsMCS`, `CanonicalMCS`, `BBIExtDerives.lindenbaum`,
  `BBIExtDerives.exists_isMCS_disjoint_of_ideal`: syntactic consistency, maximal consistent sets,
  Lindenbaum's extension lemma, and ideal-disjoint maximal consistent extensions.
- `canonRel₀`, `CompWorld`, `canonFrame`, `canonVal`, `forces_canonFrame_iff`: canonical ternary
  relation, single-unit connected component frame, canonical valuation, and the Truth Lemma.
- `BBIExtDerives.complete_of_validInModel`, `bbi_complete_of_validInModel`, `bbi_complete`,
  `bbi_semEntails_list_iff`: completeness of `BBIExtDerives` and `BBIDerives`.
- `twoElemXorFrame`: canonical 2-element Boolean XOR group resource frame.

## Source correspondence

- `main_archive_version.tex` (Section 2, relational resource-frame soundness and
  completeness).
- `main_archive_version.tex` (Section 4, Observation 4.14, completeness of `BBI`
  with respect to partial non-deterministic monoids).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section Soundness

private lemma forces_classicalAxiom {K : Type u} {M : Type w} {F : ResourceFrame M}
    {v : K → Set M} {r : M} {φ : BBIFormula K}
    (h : ClassicalAxiom .top .bot .neg .and .or φ) : φ.Forces F v r := by
  cases h <;> simp <;> tauto

/-- Every formula derivable in `BBIExtDerives Ax` is valid in every relational resource model
`(F, v)` validating every axiom in `Ax`. -/
theorem BBIExtDerives.validInModel {K : Type u} {M : Type w} {Ax : Set (BBIFormula K)}
    {F : ResourceFrame M} {v : K → Set M}
    (hAx : ∀ ψ ∈ Ax, ψ.ValidInModel F v) {φ : BBIFormula K}
    (h : BBIExtDerives Ax φ) : φ.ValidInModel F v := by
  intro r
  induction h generalizing r with
  | cpc hc => exact forces_classicalAxiom hc
  | ax_mem hm => exact hAx _ hm r
  | b1 ψ =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj, BBIFormula.forces_unitI]
    intro hψ
    exact ⟨F.e, r, (F.identity r r).mpr rfl, rfl, hψ⟩
  | b2 ψ =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj, BBIFormula.forces_unitI]
    rintro ⟨r₁, r₂, hrel, rfl, hψ⟩
    rwa [← (F.identity r₂ r).mp hrel]
  | b3 ψ χ =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, hψ, hχ⟩
    exact ⟨r₂, r₁, (F.commutativity r₁ r₂ r).mp hrel, hχ, hψ⟩
  | b4 ψ χ δ =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj]
    rintro ⟨r₁, r', hrel1, hψ, r₂, r₃, hrel2, hχ, hδ⟩
    obtain ⟨r'', hrel3, hrel4⟩ := F.associativity r₁ r₂ r₃ r ⟨r', hrel2, hrel1⟩
    exact ⟨r'', r₃, hrel4, ⟨r₁, r₂, hrel3, hψ, hχ⟩, hδ⟩
  | mp _ _ ih1 ih2 =>
    have h1 := ih1 r
    simp only [BBIFormula.forces_imp] at h1
    exact h1 (ih2 r)
  | wand1 _ ih =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    have h1 := ih r₁
    simp only [BBIFormula.forces_imp, BBIFormula.forces_magicWand] at h1
    exact h1 hα r₂ r hrel hβ
  | wand2 _ ih =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_magicWand]
    intro hα r₁ r₂ hrel hβ
    have h1 := ih r₂
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj] at h1
    exact h1 ⟨r, r₁, hrel, hα, hβ⟩
  | sep_mono _ _ ih1 ih2 =>
    simp only [BBIFormula.forces_imp, BBIFormula.forces_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    have h1 := ih1 r₁
    have h2 := ih2 r₂
    simp only [BBIFormula.forces_imp] at h1 h2
    exact ⟨r₁, r₂, hrel, h1 hα, h2 hβ⟩

/-- Every formula derivable in `BBIExtDerives Ax` is valid on every relational resource frame `F`
validating every axiom in `Ax`. -/
theorem BBIExtDerives.validOnFrame {K : Type u} {M : Type w} {Ax : Set (BBIFormula K)}
    {F : ResourceFrame M} (hAx : ∀ ψ ∈ Ax, ψ.ValidOnFrame F) {φ : BBIFormula K}
    (h : BBIExtDerives Ax φ) : φ.ValidOnFrame F :=
  fun v ↦ h.validInModel (fun ψ hψ ↦ hAx ψ hψ v)

/-- Every formula derivable in `BBIDerives` is valid in every relational resource model
`(F, v)`. -/
theorem BBIDerives.validInModel {K : Type u} {M : Type w}
    {F : ResourceFrame M} {v : K → Set M} {φ : BBIFormula K}
    (h : BBIDerives φ) : φ.ValidInModel F v :=
  BBIExtDerives.validInModel (fun _ hmem ↦ False.elim hmem) h

/-- Every formula derivable in `BBIDerives` is valid on every relational resource frame `F`. -/
theorem BBIDerives.validOnFrame {K : Type u} {M : Type w}
    {F : ResourceFrame M} {φ : BBIFormula K}
    (h : BBIDerives φ) : φ.ValidOnFrame F :=
  fun _ ↦ BBIDerives.validInModel h

end Soundness

section SyntacticHelpers

namespace BBIFormula

variable {K : Type u}

/-- Finite additive disjunction of a list of BBI formulas, defaulting to $\bot$ on `[]`. -/
@[expose, nolint defsWithUnderscore]
def disjList : List (BBIFormula K) → BBIFormula K
  | [] => .bot
  | φ :: tl => .or φ (disjList tl)

/-- Definitional expansion of `BBIFormula.disjList`. -/
lemma disjList_def (l : List (BBIFormula K)) :
    disjList l = match l with | [] => .bot | φ :: tl => .or φ (disjList tl) := by
  cases l <;> rfl

/-- Empty list disjunction equals $\bot$. -/
@[simp] lemma disjList_nil : disjList ([] : List (BBIFormula K)) = .bot := rfl

/-- Cons clause for `BBIFormula.disjList`. -/
@[simp] lemma disjList_cons (φ : BBIFormula K) (l : List (BBIFormula K)) :
    disjList (φ :: l) = .or φ (disjList l) := rfl

/-- Forcing clause for finite list disjunction. -/
@[simp] theorem forces_disjList {M : Type w} (F : ResourceFrame M) (v : K → Set M) (r : M)
    (l : List (BBIFormula K)) :
    (disjList l).Forces F v r ↔ ∃ φ ∈ l, φ.Forces F v r := by
  induction l with
  | nil => simp [forces_bot F]
  | cons φ tl ih => simp [forces_or F, ih]

end BBIFormula

namespace BBIExtDerives

variable {K : Type u} {Ax : Set (BBIFormula K)}

private lemma top_intro : BBIExtDerives Ax (.top : BBIFormula K) :=
  of_propTaut (fun _ ↦ rfl)

private lemma id (φ : BBIFormula K) : BBIExtDerives Ax (φ.imp φ) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp]
    cases (toPropForm φ).eval v <;> rfl)

private lemma imp_trans {φ ψ χ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.imp ψ)) (h2 : BBIExtDerives Ax (ψ.imp χ)) :
    BBIExtDerives Ax (φ.imp χ) := by
  have step : BBIExtDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

private lemma imp_of_top_imp {φ : BBIFormula K}
    (h : BBIExtDerives Ax ((.top : BBIFormula K).imp φ)) : BBIExtDerives Ax φ :=
  .mp h top_intro

private lemma top_imp_of_derives {φ : BBIFormula K} (h : BBIExtDerives Ax φ) :
    BBIExtDerives Ax ((.top : BBIFormula K).imp φ) :=
  .mp (of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_top]
    cases (toPropForm φ).eval v <;> rfl)) h

private lemma imp_top (φ : BBIFormula K) : BBIExtDerives Ax (φ.imp .top) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_top]
    cases (toPropForm φ).eval v <;> rfl)

private lemma and_left (φ ψ : BBIFormula K) : BBIExtDerives Ax ((φ.and ψ).imp φ) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)

private lemma and_right (φ ψ : BBIFormula K) : BBIExtDerives Ax ((φ.and ψ).imp ψ) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_and]
    cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)

private lemma imp_and_intro {φ ψ χ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.imp ψ)) (h2 : BBIExtDerives Ax (φ.imp χ)) :
    BBIExtDerives Ax (φ.imp (ψ.and χ)) := by
  have step : BBIExtDerives Ax ((φ.imp ψ).imp ((φ.imp χ).imp (φ.imp (ψ.and χ)))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

private lemma and_mono {α β γ δ : BBIFormula K}
    (h1 : BBIExtDerives Ax (α.imp γ)) (h2 : BBIExtDerives Ax (β.imp δ)) :
    BBIExtDerives Ax ((α.and β).imp (γ.and δ)) :=
  imp_and_intro (imp_trans (and_left α β) h1) (imp_trans (and_right α β) h2)

private lemma and_assoc_mpr (φ ψ χ : BBIFormula K) :
    BBIExtDerives Ax ((φ.and (ψ.and χ)).imp ((φ.and ψ).and χ)) :=
  imp_and_intro
    (imp_and_intro (and_left φ (ψ.and χ)) (imp_trans (and_right φ (ψ.and χ)) (and_left ψ χ)))
    (imp_trans (and_right φ (ψ.and χ)) (and_right ψ χ))

private lemma or_inl (φ ψ : BBIFormula K) : BBIExtDerives Ax (φ.imp (φ.or ψ)) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_or]
    cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)

private lemma or_inr (φ ψ : BBIFormula K) : BBIExtDerives Ax (ψ.imp (φ.or ψ)) :=
  of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_or]
    cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)

private lemma or_elim {φ ψ χ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.imp χ)) (h2 : BBIExtDerives Ax (ψ.imp χ)) :
    BBIExtDerives Ax ((φ.or ψ).imp χ) := by
  have step : BBIExtDerives Ax ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_or]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

private lemma or_mono {α β γ δ : BBIFormula K}
    (h1 : BBIExtDerives Ax (α.imp γ)) (h2 : BBIExtDerives Ax (β.imp δ)) :
    BBIExtDerives Ax ((α.or β).imp (γ.or δ)) :=
  or_elim (imp_trans h1 (or_inl γ δ)) (imp_trans h2 (or_inr γ δ))

private lemma imp_neg_of_and_bot {φ ψ : BBIFormula K}
    (h : BBIExtDerives Ax ((φ.and ψ).imp .bot)) : BBIExtDerives Ax (ψ.imp φ.neg) := by
  have step : BBIExtDerives Ax (((φ.and ψ).imp .bot).imp (ψ.imp φ.neg)) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and, eval_toPropForm_neg,
        eval_toPropForm_bot]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp step h

private lemma imp_of_neg_and_bot {φ ψ : BBIFormula K}
    (h : BBIExtDerives Ax ((φ.neg.and ψ).imp .bot)) : BBIExtDerives Ax (ψ.imp φ) := by
  have step : BBIExtDerives Ax (((φ.neg.and ψ).imp .bot).imp (ψ.imp φ)) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and, eval_toPropForm_neg,
        eval_toPropForm_bot]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp step h

private lemma imp_or_of_and_neg_imp {A φ D : BBIFormula K}
    (h : BBIExtDerives Ax ((A.and φ.neg).imp D)) : BBIExtDerives Ax (A.imp (φ.or D)) := by
  have step : BBIExtDerives Ax (((A.and φ.neg).imp D).imp (A.imp (φ.or D))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_and, eval_toPropForm_neg,
        eval_toPropForm_or]
      cases (toPropForm A).eval v <;> cases (toPropForm φ).eval v <;>
        cases (toPropForm D).eval v <;> rfl)
  exact .mp step h

private lemma of_neg_imp_bot {φ : BBIFormula K} (h : BBIExtDerives Ax (φ.neg.imp .bot)) :
    BBIExtDerives Ax φ := by
  have step : BBIExtDerives Ax ((φ.neg.imp .bot).imp φ) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_bot]
      cases (toPropForm φ).eval v <;> rfl)
  exact .mp step h

private lemma sep_or_left (α β γ : BBIFormula K) :
    BBIExtDerives Ax (((α.or β).sepConj γ).imp ((α.sepConj γ).or (β.sepConj γ))) :=
  .wand1 (or_elim
    (.wand2 (or_inl (α.sepConj γ) (β.sepConj γ)))
    (.wand2 (or_inr (α.sepConj γ) (β.sepConj γ))))

private lemma sep_or_right (α β γ : BBIFormula K) :
    BBIExtDerives Ax ((α.sepConj (β.or γ)).imp ((α.sepConj β).or (α.sepConj γ))) :=
  imp_trans (.b3 α (β.or γ))
    (imp_trans (sep_or_left β γ α) (or_mono (.b3 β α) (.b3 γ α)))

private lemma sep_bot_left (φ ψ : BBIFormula K) :
    BBIExtDerives Ax (((.bot : BBIFormula K).sepConj φ).imp ψ) :=
  .wand1 (of_propTaut (fun v ↦ by
    simp only [eval_toPropForm_imp, eval_toPropForm_bot]
    rfl))

private lemma sep_bot_right (φ ψ : BBIFormula K) :
    BBIExtDerives Ax ((φ.sepConj .bot).imp ψ) :=
  imp_trans (.b3 φ .bot) (sep_bot_left φ ψ)

private lemma wand_mp_imp (φ ψ : BBIFormula K) :
    BBIExtDerives Ax (((φ.magicWand ψ).sepConj φ).imp ψ) :=
  .wand1 (id (φ.magicWand ψ))

private lemma wand_antitone_left {φ₁ φ₂ ψ : BBIFormula K}
    (h : BBIExtDerives Ax (φ₁.imp φ₂)) :
    BBIExtDerives Ax ((φ₂.magicWand ψ).imp (φ₁.magicWand ψ)) :=
  .wand2 (imp_trans (.sep_mono (id (φ₂.magicWand ψ)) h) (wand_mp_imp φ₂ ψ))

private lemma conjList_append_mp (l₁ l₂ : List (BBIFormula K)) :
    BBIExtDerives Ax ((BBIFormula.conjList (l₁ ++ l₂)).imp
      ((BBIFormula.conjList l₁).and (BBIFormula.conjList l₂))) := by
  induction l₁ with
  | nil => exact imp_and_intro (imp_top _) (id _)
  | cons a tl ih =>
    simpa [List.cons_append, BBIFormula.conjList_cons] using
      imp_trans (and_mono (id a) ih)
        (and_assoc_mpr a (BBIFormula.conjList tl) (BBIFormula.conjList l₂))

private lemma conjList_mem {l : List (BBIFormula K)} {φ : BBIFormula K} (h : φ ∈ l) :
    BBIExtDerives Ax ((BBIFormula.conjList l).imp φ) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact and_left φ (BBIFormula.conjList tl)
    · exact imp_trans (and_right a (BBIFormula.conjList tl)) (ih htl)

private lemma imp_conjList_of_singleton {a : BBIFormula K} {l : List (BBIFormula K)}
    (hl : ∀ γ ∈ l, γ = a) : BBIExtDerives Ax (a.imp (BBIFormula.conjList l)) := by
  induction l with
  | nil => exact imp_top a
  | cons x tl ih =>
    have hx : x = a := hl x List.mem_cons_self
    subst hx
    simpa [BBIFormula.conjList_cons] using
      imp_and_intro (id x) (ih (fun γ hγ ↦ hl γ (List.mem_cons_of_mem x hγ)))

private lemma exists_list_sub_insert {Γ : Set (BBIFormula K)} {φ : BBIFormula K}
    (l : List (BBIFormula K)) (hl : ∀ γ ∈ l, γ ∈ insert φ Γ) :
    ∃ l' : List (BBIFormula K), (∀ γ ∈ l', γ ∈ Γ) ∧
      BBIExtDerives Ax ((φ.and (BBIFormula.conjList l')).imp (BBIFormula.conjList l)) := by
  induction l with
  | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), imp_top _⟩
  | cons a tl ih =>
    obtain ⟨l', hl', hd⟩ := ih (fun γ hγ ↦ hl γ (List.mem_cons_of_mem a hγ))
    rcases Set.mem_insert_iff.mp (hl a List.mem_cons_self) with rfl | haΓ
    · exact ⟨l', hl', imp_and_intro (and_left a _) hd⟩
    · refine ⟨a :: l', fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun hEq ↦ hEq ▸ haΓ) (hl' γ), ?_⟩
      exact imp_and_intro (imp_trans (and_right φ _) (and_left a _))
        (imp_trans (and_mono (id φ) (and_right a _)) hd)

private lemma exists_list_union_neg {Γ F : Set (BBIFormula K)}
    (L : List (BBIFormula K)) (hL : ∀ x ∈ L, x ∈ Γ ∪ (BBIFormula.neg '' F)) :
    ∃ (l f : List (BBIFormula K)), (∀ γ ∈ l, γ ∈ Γ) ∧ (∀ ψ ∈ f, ψ ∈ F) ∧
      BBIExtDerives Ax
        (((BBIFormula.conjList l).and (BBIFormula.conjList (f.map BBIFormula.neg))).imp
          (BBIFormula.conjList L)) := by
  induction L with
  | nil =>
    exact ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), imp_top _⟩
  | cons x tl ih =>
    obtain ⟨l, f, hl, hf, hd⟩ := ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
    rcases hL x List.mem_cons_self with hxΓ | ⟨ψ, hψF, rfl⟩
    · refine ⟨x :: l, f, fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun hEq ↦ hEq ▸ hxΓ) (hl γ),
        hf, ?_⟩
      exact imp_and_intro
        (imp_trans (and_left _ _) (and_left x _))
        (imp_trans (and_mono (and_right x _) (id _)) hd)
    · refine ⟨l, ψ :: f, hl,
        fun ω hω ↦ (List.mem_cons.mp hω).elim (fun hEq ↦ hEq ▸ hψF) (hf ω), ?_⟩
      simpa [List.map_cons, BBIFormula.conjList_cons] using imp_and_intro
        (imp_trans (and_right _ _) (and_left ψ.neg _))
        (imp_trans (and_mono (id _) (and_right ψ.neg _)) hd)

private lemma derives_imp_disjList_of_and_conjList_neg {A : BBIFormula K}
    (f : List (BBIFormula K))
    (h : BBIExtDerives Ax ((A.and (BBIFormula.conjList (f.map BBIFormula.neg))).imp .bot)) :
    BBIExtDerives Ax (A.imp (BBIFormula.disjList f)) := by
  induction f generalizing A with
  | nil =>
    exact imp_trans (imp_and_intro (id A) (imp_top A)) h
  | cons ψ tl ih =>
    have h1 : BBIExtDerives Ax
        (((A.and ψ.neg).and (BBIFormula.conjList (tl.map BBIFormula.neg))).imp
          (A.and (BBIFormula.conjList ((ψ :: tl).map BBIFormula.neg)))) :=
      imp_and_intro (imp_trans (and_left _ _) (and_left _ _))
        (imp_and_intro (imp_trans (and_left _ _) (and_right _ _)) (and_right _ _))
    exact imp_or_of_and_neg_imp (ih (imp_trans h1 h))

private lemma exists_sepConj_imp_conjList {S₁ S₂ : Set (BBIFormula K)}
    (htop₁ : BBIFormula.top ∈ S₁) (hand₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, a.and b ∈ S₁)
    (htop₂ : BBIFormula.top ∈ S₂) (hand₂ : ∀ a ∈ S₂, ∀ b ∈ S₂, a.and b ∈ S₂)
    (l : List (BBIFormula K))
    (hl : ∀ x ∈ l, ∃ α ∈ S₁, ∃ β ∈ S₂, x = α.sepConj β) :
    ∃ A ∈ S₁, ∃ B ∈ S₂, BBIExtDerives Ax ((A.sepConj B).imp (BBIFormula.conjList l)) := by
  induction l with
  | nil => exact ⟨.top, htop₁, .top, htop₂, imp_top _⟩
  | cons x tl ih =>
    obtain ⟨α, hα, β, hβ, rfl⟩ := hl x List.mem_cons_self
    obtain ⟨A', hA', B', hB', hd⟩ := ih (fun y hy ↦ hl y (List.mem_cons_of_mem (α.sepConj β) hy))
    refine ⟨α.and A', hand₁ α hα A' hA', β.and B', hand₂ β hβ B' hB', ?_⟩
    exact imp_and_intro
      (.sep_mono (and_left α A') (and_left β B'))
      (imp_trans (.sep_mono (and_right α A') (and_right β B')) hd)

end BBIExtDerives

end SyntacticHelpers

section CanonicalMCS

namespace BBIExtDerives

variable {K : Type u}

/-- Syntactic consistency of a formula set `Γ` with respect to `BBIExtDerives Ax`: no finite
conjunction of formulas in `Γ` derives $\bot$. -/
@[expose, nolint defsWithUnderscore]
def Consistent (Ax : Set (BBIFormula K)) (Γ : Set (BBIFormula K)) : Prop :=
  ∀ l : List (BBIFormula K), (∀ γ ∈ l, γ ∈ Γ) →
    ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp .bot)

/-- Definitional expansion of `BBIExtDerives.Consistent`. -/
lemma consistent_def (Ax : Set (BBIFormula K)) (Γ : Set (BBIFormula K)) :
    Consistent Ax Γ =
      (∀ l : List (BBIFormula K), (∀ γ ∈ l, γ ∈ Γ) →
        ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp .bot)) := rfl

/-- Characterization of `BBIExtDerives.Consistent`. -/
@[simp] theorem consistent_iff {Ax : Set (BBIFormula K)} {Γ : Set (BBIFormula K)} :
    Consistent Ax Γ ↔
      ∀ l : List (BBIFormula K), (∀ γ ∈ l, γ ∈ Γ) →
        ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp .bot) := Iff.rfl

/-- Maximal consistency of a formula set `M` with respect to `BBIExtDerives Ax`. -/
@[expose, nolint defsWithUnderscore]
def IsMCS (Ax : Set (BBIFormula K)) (M : Set (BBIFormula K)) : Prop :=
  Consistent Ax M ∧ ∀ φ : BBIFormula K, Consistent Ax (insert φ M) → φ ∈ M

/-- Definitional expansion of `BBIExtDerives.IsMCS`. -/
lemma isMCS_def (Ax : Set (BBIFormula K)) (M : Set (BBIFormula K)) :
    IsMCS Ax M = (Consistent Ax M ∧ ∀ φ : BBIFormula K, Consistent Ax (insert φ M) → φ ∈ M) :=
  rfl

/-- Characterization of `BBIExtDerives.IsMCS`. -/
@[simp] theorem isMCS_iff {Ax : Set (BBIFormula K)} {M : Set (BBIFormula K)} :
    IsMCS Ax M ↔ Consistent Ax M ∧ ∀ φ : BBIFormula K, Consistent Ax (insert φ M) → φ ∈ M :=
  Iff.rfl

end BBIExtDerives

/-- Type of `BBIExtDerives Ax`-maximal consistent sets over `K`. -/
@[expose, nolint defsWithUnderscore]
def CanonicalMCS {K : Type u} (Ax : Set (BBIFormula K)) : Type u :=
  { M : Set (BBIFormula K) // BBIExtDerives.IsMCS Ax M }

/-- Definitional expansion of `CanonicalMCS`. -/
lemma canonicalMCS_def {K : Type u} (Ax : Set (BBIFormula K)) :
    CanonicalMCS Ax = { M : Set (BBIFormula K) // BBIExtDerives.IsMCS Ax M } := rfl

namespace BBIExtDerives

variable {K : Type u} {Ax : Set (BBIFormula K)}

/-- Inserting a formula derivable from a finite subset of `Γ` preserves consistency. -/
lemma Consistent.of_derives {Γ : Set (BBIFormula K)} (hcons : Consistent Ax Γ)
    {l : List (BBIFormula K)} (hl : ∀ γ ∈ l, γ ∈ Γ) {φ : BBIFormula K}
    (hd : BBIExtDerives Ax ((BBIFormula.conjList l).imp φ)) :
    Consistent Ax (insert φ Γ) := by
  intro l' hl' hbot
  obtain ⟨l'', hl'', hd''⟩ := exists_list_sub_insert l' hl'
  have h1 := imp_trans (conjList_append_mp l l'') (and_mono hd (id (BBIFormula.conjList l'')))
  exact hcons (l ++ l'')
    (fun γ hγ ↦ (List.mem_append.mp hγ).elim (hl γ) (hl'' γ))
    (imp_trans h1 (imp_trans hd'' hbot))

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type u} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hU₁W haU₁)
      (fun hxL ↦ hU₂W (hLU₂ x hxL))⟩

/-- Lindenbaum's Extension Lemma for `BBIExtDerives Ax`: every consistent set `Γ` extends to a
maximal consistent set `M : CanonicalMCS Ax`. -/
theorem lindenbaum {Γ : Set (BBIFormula K)} (hcons : Consistent Ax Γ) :
    ∃ M : CanonicalMCS Ax, Γ ⊆ M.1 := by
  let S : Set (Set (BBIFormula K)) := {Δ | Γ ⊆ Δ ∧ Consistent Ax Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro l hl hd
      obtain ⟨U, hU, hLU⟩ := exists_mem_chain_of_list_subset_sUnion hch hne l hl
      exact (hc hU).2 l hLU hd
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hcons⟩
  exact ⟨⟨M, hmax.prop.2, fun φ hφ ↦
    hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert φ M), hφ⟩
      (Set.subset_insert φ M) (Set.mem_insert φ M)⟩, hΓM⟩

/-- Every maximal consistent set is closed under finite-conjunction entailment. -/
lemma IsMCS.mem_of_conjList_imp {M : Set (BBIFormula K)} (hM : IsMCS Ax M)
    {l : List (BBIFormula K)} (hl : ∀ γ ∈ l, γ ∈ M) {φ : BBIFormula K}
    (hd : BBIExtDerives Ax ((BBIFormula.conjList l).imp φ)) : φ ∈ M :=
  hM.2 φ (hM.1.of_derives hl hd)

/-- Every derivable formula belongs to every maximal consistent set. -/
lemma IsMCS.mem_of_derives {M : Set (BBIFormula K)} (hM : IsMCS Ax M)
    {φ : BBIFormula K} (hd : BBIExtDerives Ax φ) : φ ∈ M :=
  hM.mem_of_conjList_imp (l := []) (fun _ h ↦ False.elim (List.not_mem_nil h))
    (top_imp_of_derives hd)

/-- Every maximal consistent set is closed under provable implications. -/
lemma IsMCS.mem_of_imp {M : Set (BBIFormula K)} (hM : IsMCS Ax M)
    {φ ψ : BBIFormula K} (hd : BBIExtDerives Ax (φ.imp ψ)) (hφ : φ ∈ M) : ψ ∈ M :=
  hM.mem_of_conjList_imp (l := [φ])
    (fun _ hγ ↦ (List.mem_singleton.mp hγ).symm ▸ hφ)
    (imp_trans (conjList_mem (l := [φ]) List.mem_cons_self) hd)

/-- Additive truth $\top$ belongs to every maximal consistent set. -/
lemma IsMCS.top_mem {M : Set (BBIFormula K)} (hM : IsMCS Ax M) :
    (BBIFormula.top : BBIFormula K) ∈ M :=
  hM.mem_of_derives top_intro

/-- Additive falsum $\bot$ never belongs to a maximal consistent set. -/
lemma IsMCS.bot_not_mem {M : Set (BBIFormula K)} (hM : IsMCS Ax M) :
    (BBIFormula.bot : BBIFormula K) ∉ M := by
  intro hbot
  exact hM.1 [.bot] (fun _ hγ ↦ (List.mem_singleton.mp hγ).symm ▸ hbot)
    (conjList_mem (l := [.bot]) List.mem_cons_self)

/-- Negation membership characterization in a maximal consistent set. -/
lemma IsMCS.neg_mem_iff {M : Set (BBIFormula K)} (hM : IsMCS Ax M) (φ : BBIFormula K) :
    φ.neg ∈ M ↔ φ ∉ M := by
  constructor
  · intro hneg hφ
    have hbot : BBIExtDerives Ax ((BBIFormula.conjList [φ, φ.neg]).imp .bot) :=
      of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIFormula.conjList_nil, eval_toPropForm_imp,
          eval_toPropForm_and, eval_toPropForm_neg, eval_toPropForm_top, eval_toPropForm_bot]
        cases (toPropForm φ).eval v <;> rfl)
    exact hM.1 [φ, φ.neg]
      (fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun hEq ↦ hEq ▸ hφ)
        (fun hγ' ↦ (List.mem_singleton.mp hγ').symm ▸ hneg)) hbot
  · intro hnot
    have hinc : ¬ Consistent Ax (insert φ M) := fun hc ↦ hnot (hM.2 φ hc)
    rw [consistent_iff] at hinc
    push Not at hinc
    obtain ⟨l, hl, hd⟩ := hinc
    obtain ⟨l', hl', hd'⟩ := exists_list_sub_insert l hl
    exact hM.mem_of_conjList_imp hl' (imp_neg_of_and_bot (imp_trans hd' hd))

/-- Conjunction membership characterization in a maximal consistent set. -/
lemma IsMCS.and_mem_iff {M : Set (BBIFormula K)} (hM : IsMCS Ax M) (φ ψ : BBIFormula K) :
    (φ.and ψ) ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  constructor
  · intro hand
    exact ⟨hM.mem_of_imp (and_left φ ψ) hand, hM.mem_of_imp (and_right φ ψ) hand⟩
  · rintro ⟨hφ, hψ⟩
    exact hM.mem_of_conjList_imp (l := [φ, ψ])
      (fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun hEq ↦ hEq ▸ hφ)
        (fun hγ' ↦ (List.mem_singleton.mp hγ').symm ▸ hψ))
      (imp_and_intro (conjList_mem List.mem_cons_self)
        (conjList_mem (List.mem_cons_of_mem φ List.mem_cons_self)))

/-- Disjunction membership characterization in a maximal consistent set. -/
lemma IsMCS.or_mem_iff {M : Set (BBIFormula K)} (hM : IsMCS Ax M) (φ ψ : BBIFormula K) :
    (φ.or ψ) ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  constructor
  · intro hor
    by_contra hnot
    push Not at hnot
    have hnφ : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hnot.1
    have hnψ : ψ.neg ∈ M := (hM.neg_mem_iff ψ).mpr hnot.2
    have hbot : BBIExtDerives Ax ((BBIFormula.conjList [φ.or ψ, φ.neg, ψ.neg]).imp .bot) :=
      of_propTaut (fun v ↦ by
        simp only [BBIFormula.conjList_cons, BBIFormula.conjList_nil, eval_toPropForm_imp,
          eval_toPropForm_and, eval_toPropForm_or, eval_toPropForm_neg, eval_toPropForm_top,
          eval_toPropForm_bot]
        cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
    exact hM.1 [φ.or ψ, φ.neg, ψ.neg]
      (fun γ hγ ↦ by
        rcases List.mem_cons.mp hγ with rfl | hγ₁
        · exact hor
        · rcases List.mem_cons.mp hγ₁ with rfl | hγ₂
          · exact hnφ
          · exact (List.mem_singleton.mp hγ₂).symm ▸ hnψ)
      hbot
  · rintro (hφ | hψ)
    · exact hM.mem_of_imp (or_inl φ ψ) hφ
    · exact hM.mem_of_imp (or_inr φ ψ) hψ

/-- Implication membership characterization in a maximal consistent set. -/
lemma IsMCS.imp_mem_iff {M : Set (BBIFormula K)} (hM : IsMCS Ax M) (φ ψ : BBIFormula K) :
    (φ.imp ψ) ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  rw [BBIFormula.imp_def, hM.or_mem_iff, hM.neg_mem_iff, imp_iff_not_or]

/-- If no finite conjunction from `Γ` derives a finite disjunction from `F`, then
`Γ ∪ (BBIFormula.neg '' F)` is consistent. -/
theorem consistent_union_neg_image {Γ F : Set (BBIFormula K)}
    (hdisj : ∀ (l f : List (BBIFormula K)), (∀ γ ∈ l, γ ∈ Γ) → (∀ ψ ∈ f, ψ ∈ F) →
      ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp (BBIFormula.disjList f))) :
    Consistent Ax (Γ ∪ (BBIFormula.neg '' F)) := by
  intro L hL hd
  obtain ⟨l, f, hl, hf, hL'⟩ := exists_list_union_neg L hL
  exact hdisj l f hl hf (derives_imp_disjList_of_and_conjList_neg f (imp_trans hL' hd))

/-- Ideal-disjoint Lindenbaum lemma: if `F` contains $\bot$, is closed under `.or`, and no finite
conjunction from `Γ` derives any element of `F`, then `Γ` extends to an `IsMCS` disjoint from `F`.
-/
theorem exists_isMCS_disjoint_of_ideal {Γ F : Set (BBIFormula K)}
    (hbot : BBIFormula.bot ∈ F)
    (hor : ∀ a ∈ F, ∀ b ∈ F, a.or b ∈ F)
    (hsingle : ∀ (l : List (BBIFormula K)) (ψ : BBIFormula K),
      (∀ γ ∈ l, γ ∈ Γ) → ψ ∈ F → ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp ψ)) :
    ∃ M : CanonicalMCS Ax, Γ ⊆ M.1 ∧ ∀ ψ ∈ F, ψ ∉ M.1 := by
  have hdisj_mem : ∀ f : List (BBIFormula K), (∀ ψ ∈ f, ψ ∈ F) → BBIFormula.disjList f ∈ F := by
    intro f hf
    induction f with
    | nil => simpa using hbot
    | cons a tl ih =>
      exact hor a (hf a List.mem_cons_self) (BBIFormula.disjList tl)
        (ih (fun ψ hψ ↦ hf ψ (List.mem_cons_of_mem a hψ)))
  have hcons : Consistent Ax (Γ ∪ (BBIFormula.neg '' F)) :=
    consistent_union_neg_image fun l f hl hf ↦
      hsingle l (BBIFormula.disjList f) hl (hdisj_mem f hf)
  obtain ⟨M, hsub⟩ := lindenbaum hcons
  refine ⟨M, Set.subset_union_left.trans hsub, fun ψ hψF ↦ ?_⟩
  exact (M.2.neg_mem_iff ψ).mp (hsub (Or.inr ⟨ψ, hψF, rfl⟩))

end BBIExtDerives

end CanonicalMCS

section CanonicalRelation

variable {K : Type u}

/-- Canonical ternary composition relation on maximal consistent sets. -/
@[expose, nolint defsWithUnderscore]
def canonRel₀ (Ax : Set (BBIFormula K)) (M₁ M₂ M₃ : CanonicalMCS Ax) : Prop :=
  ∀ φ ψ : BBIFormula K, φ ∈ M₁.1 → ψ ∈ M₂.1 → (φ.sepConj ψ) ∈ M₃.1

/-- Definitional expansion of `canonRel₀`. -/
lemma canonRel₀_def (Ax : Set (BBIFormula K)) (M₁ M₂ M₃ : CanonicalMCS Ax) :
    canonRel₀ Ax M₁ M₂ M₃ =
      (∀ φ ψ : BBIFormula K, φ ∈ M₁.1 → ψ ∈ M₂.1 → (φ.sepConj ψ) ∈ M₃.1) := rfl

/-- Characterization of `canonRel₀`. -/
@[simp] theorem canonRel₀_iff {Ax : Set (BBIFormula K)} {M₁ M₂ M₃ : CanonicalMCS Ax} :
    canonRel₀ Ax M₁ M₂ M₃ ↔
      ∀ φ ψ : BBIFormula K, φ ∈ M₁.1 → ψ ∈ M₂.1 → (φ.sepConj ψ) ∈ M₃.1 := Iff.rfl

private lemma sep_right_ideal_bot {Ax : Set (BBIFormula K)} {S : Set (BBIFormula K)}
    {T : CanonicalMCS Ax} (htop : BBIFormula.top ∈ S) :
    ∃ ψ ∈ S, (BBIFormula.bot.sepConj ψ) ∉ T.1 := by
  refine ⟨.top, htop, fun hmem ↦ T.2.bot_not_mem ?_⟩
  exact T.2.mem_of_imp (BBIExtDerives.sep_bot_left .top .bot) hmem

private lemma sep_right_ideal_or {Ax : Set (BBIFormula K)} {S : Set (BBIFormula K)}
    {T : CanonicalMCS Ax} (hand : ∀ a ∈ S, ∀ b ∈ S, a.and b ∈ S)
    {χ₁ χ₂ : BBIFormula K}
    (h₁ : ∃ ψ ∈ S, (χ₁.sepConj ψ) ∉ T.1) (h₂ : ∃ ψ ∈ S, (χ₂.sepConj ψ) ∉ T.1) :
    ∃ ψ ∈ S, ((χ₁.or χ₂).sepConj ψ) ∉ T.1 := by
  obtain ⟨ψ₁, hψ₁S, h₁'⟩ := h₁
  obtain ⟨ψ₂, hψ₂S, h₂'⟩ := h₂
  refine ⟨ψ₁.and ψ₂, hand ψ₁ hψ₁S ψ₂ hψ₂S, fun hmem ↦ ?_⟩
  have hdisj : ((χ₁.sepConj (ψ₁.and ψ₂)).or (χ₂.sepConj (ψ₁.and ψ₂))) ∈ T.1 :=
    T.2.mem_of_imp (BBIExtDerives.sep_or_left χ₁ χ₂ (ψ₁.and ψ₂)) hmem
  rcases (T.2.or_mem_iff _ _).mp hdisj with hL | hR
  · exact h₁' (T.2.mem_of_imp
      (.sep_mono (BBIExtDerives.id χ₁) (BBIExtDerives.and_left ψ₁ ψ₂)) hL)
  · exact h₂' (T.2.mem_of_imp
      (.sep_mono (BBIExtDerives.id χ₂) (BBIExtDerives.and_right ψ₁ ψ₂)) hR)

/-- Commutativity of `canonRel₀`. -/
theorem canonRel₀_comm {Ax : Set (BBIFormula K)} (M₁ M₂ M₃ : CanonicalMCS Ax) :
    canonRel₀ Ax M₁ M₂ M₃ ↔ canonRel₀ Ax M₂ M₁ M₃ := by
  constructor <;> intro h φ ψ hφ hψ
  · exact M₃.2.mem_of_imp (.b3 ψ φ) (h ψ φ hψ hφ)
  · exact M₃.2.mem_of_imp (.b3 ψ φ) (h ψ φ hψ hφ)

/-- Associativity of `canonRel₀`. -/
theorem canonRel₀_assoc {Ax : Set (BBIFormula K)} (M₁ M₂ M₃ M₄ : CanonicalMCS Ax) :
    (∃ M' : CanonicalMCS Ax, canonRel₀ Ax M₂ M₃ M' ∧ canonRel₀ Ax M₁ M' M₄) →
    (∃ M'' : CanonicalMCS Ax, canonRel₀ Ax M₁ M₂ M'' ∧ canonRel₀ Ax M'' M₃ M₄) := by
  rintro ⟨M', h₂₃, h₁'⟩
  let Γ : Set (BBIFormula K) := { x | ∃ α ∈ M₁.1, ∃ β ∈ M₂.1, x = α.sepConj β }
  let F : Set (BBIFormula K) := { χ | ∃ δ ∈ M₃.1, (χ.sepConj δ) ∉ M₄.1 }
  have hbot : BBIFormula.bot ∈ F := sep_right_ideal_bot M₃.2.top_mem
  have hor : ∀ a ∈ F, ∀ b ∈ F, a.or b ∈ F :=
    fun _ ha _ hb ↦ sep_right_ideal_or (fun _ hx _ hy ↦ (M₃.2.and_mem_iff _ _).mpr ⟨hx, hy⟩) ha hb
  have hsingle : ∀ (l : List (BBIFormula K)) (χ : BBIFormula K),
      (∀ γ ∈ l, γ ∈ Γ) → χ ∈ F → ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp χ) := by
    intro l χ hl ⟨δ, hδ, hnot⟩ hd
    obtain ⟨A, hA, B, hB, hAB⟩ := BBIExtDerives.exists_sepConj_imp_conjList
      M₁.2.top_mem (fun _ hx _ hy ↦ (M₁.2.and_mem_iff _ _).mpr ⟨hx, hy⟩)
      M₂.2.top_mem (fun _ hx _ hy ↦ (M₂.2.and_mem_iff _ _).mpr ⟨hx, hy⟩) l hl
    have himp : BBIExtDerives Ax ((A.sepConj (B.sepConj δ)).imp (χ.sepConj δ)) :=
      BBIExtDerives.imp_trans (.b4 A B δ)
        (.sep_mono (BBIExtDerives.imp_trans hAB hd) (BBIExtDerives.id δ))
    exact hnot (M₄.2.mem_of_imp himp (h₁' A (B.sepConj δ) hA (h₂₃ B δ hB hδ)))
  obtain ⟨M'', hΓ, hF⟩ := BBIExtDerives.exists_isMCS_disjoint_of_ideal hbot hor hsingle
  refine ⟨M'', fun α β hα hβ ↦ hΓ ⟨α, hα, β, hβ, rfl⟩, fun χ δ hχ hδ ↦ ?_⟩
  by_contra hnot
  exact hF χ ⟨δ, hδ, hnot⟩ hχ

/-- Unit identity for `canonRel₀`: any `U` containing $I$ acts as a left identity. -/
theorem canonRel₀_unit_identity {Ax : Set (BBIFormula K)} {U M₁ M₂ : CanonicalMCS Ax}
    (hI : BBIFormula.unitI ∈ U.1) (hrel : canonRel₀ Ax U M₁ M₂) : M₁ = M₂ := by
  apply Subtype.ext
  ext φ
  constructor
  · intro hφ
    exact M₂.2.mem_of_imp (.b2 φ) (hrel .unitI φ hI hφ)
  · intro hφ
    by_contra hnot
    have hnφ : φ.neg ∈ M₁.1 := (M₁.2.neg_mem_iff φ).mpr hnot
    have hnφ₂ : φ.neg ∈ M₂.1 := M₂.2.mem_of_imp (.b2 φ.neg) (hrel .unitI φ.neg hI hnφ)
    exact (M₂.2.neg_mem_iff φ).mp hnφ₂ hφ

/-- Existence of a local unit for every canonical maximal consistent set `M`. -/
theorem canonRel₀_unit_exists {Ax : Set (BBIFormula K)} (M : CanonicalMCS Ax) :
    ∃ U : CanonicalMCS Ax, BBIFormula.unitI ∈ U.1 ∧ canonRel₀ Ax U M M := by
  let Γ : Set (BBIFormula K) := {BBIFormula.unitI}
  let F : Set (BBIFormula K) := { χ | ∃ ψ ∈ M.1, (χ.sepConj ψ) ∉ M.1 }
  have hbot : BBIFormula.bot ∈ F := sep_right_ideal_bot M.2.top_mem
  have hor : ∀ a ∈ F, ∀ b ∈ F, a.or b ∈ F :=
    fun _ ha _ hb ↦ sep_right_ideal_or (fun _ hx _ hy ↦ (M.2.and_mem_iff _ _).mpr ⟨hx, hy⟩) ha hb
  have hsingle : ∀ (l : List (BBIFormula K)) (χ : BBIFormula K),
      (∀ γ ∈ l, γ ∈ Γ) → χ ∈ F → ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp χ) := by
    intro l χ hl ⟨ψ, hψ, hnot⟩ hd
    have hI : BBIExtDerives Ax (BBIFormula.unitI.imp χ) :=
      BBIExtDerives.imp_trans (BBIExtDerives.imp_conjList_of_singleton hl) hd
    have hstep : BBIExtDerives Ax (ψ.imp (χ.sepConj ψ)) :=
      BBIExtDerives.imp_trans (.b1 ψ) (.sep_mono hI (BBIExtDerives.id ψ))
    exact hnot (M.2.mem_of_imp hstep hψ)
  obtain ⟨U, hΓ, hF⟩ := BBIExtDerives.exists_isMCS_disjoint_of_ideal hbot hor hsingle
  refine ⟨U, hΓ (Set.mem_singleton _), fun χ ψ hχ hψ ↦ ?_⟩
  by_contra hnot
  exact hF χ ⟨ψ, hψ, hnot⟩ hχ

/-- Uniqueness of the local unit of any canonical maximal consistent set `M`. -/
theorem canonRel₀_unit_unique {Ax : Set (BBIFormula K)} {e₁ e₂ M : CanonicalMCS Ax}
    (he₁ : BBIFormula.unitI ∈ e₁.1) (he₂ : BBIFormula.unitI ∈ e₂.1)
    (h₁ : canonRel₀ Ax e₁ M M) (h₂ : canonRel₀ Ax e₂ M M) : e₁ = e₂ := by
  obtain ⟨r'', hrel₁, _⟩ := canonRel₀_assoc e₂ e₁ M M ⟨M, h₁, h₂⟩
  have h_eq₁ : e₁ = r'' := canonRel₀_unit_identity he₂ hrel₁
  have h_eq₂ : e₂ = r'' := canonRel₀_unit_identity he₁ ((canonRel₀_comm e₂ e₁ r'').mp hrel₁)
  exact h_eq₁.trans h_eq₂.symm

/-- Every unit MCS `e₀` satisfies `canonRel₀ Ax e₀ e₀ e₀`. -/
theorem canonRel₀_unit_self {Ax : Set (BBIFormula K)} {e₀ : CanonicalMCS Ax}
    (he₀ : BBIFormula.unitI ∈ e₀.1) : canonRel₀ Ax e₀ e₀ e₀ := by
  obtain ⟨U, _, hU⟩ := canonRel₀_unit_exists e₀
  have h_eq : U = e₀ := canonRel₀_unit_identity he₀ ((canonRel₀_comm U e₀ e₀).mp hU)
  simpa [h_eq] using hU

/-- Downward closure of unit membership along `canonRel₀`: if `M₁, M₂ ▷ M₃` and `e₀` is a unit
for `M₃`, then `e₀` is also a unit for `M₁`. -/
theorem canonRel₀_unit_left_of_right {Ax : Set (BBIFormula K)} {e₀ M₁ M₂ M₃ : CanonicalMCS Ax}
    (he₀ : BBIFormula.unitI ∈ e₀.1) (hrel : canonRel₀ Ax M₁ M₂ M₃)
    (h₃ : canonRel₀ Ax e₀ M₃ M₃) : canonRel₀ Ax e₀ M₁ M₁ := by
  obtain ⟨r'', hr'', _⟩ := canonRel₀_assoc e₀ M₁ M₂ M₃ ⟨M₃, hrel, h₃⟩
  have h_eq : M₁ = r'' := canonRel₀_unit_identity he₀ hr''
  simpa [← h_eq] using hr''

/-- Upward closure of unit membership along `canonRel₀`: if `M₁, M₂ ▷ M₃` and `e₀` is a unit
for `M₁`, then `e₀` is also a unit for `M₃`. -/
theorem canonRel₀_unit_right_of_left {Ax : Set (BBIFormula K)} {e₀ M₁ M₂ M₃ : CanonicalMCS Ax}
    (he₀ : BBIFormula.unitI ∈ e₀.1) (hrel : canonRel₀ Ax M₁ M₂ M₃)
    (h₁ : canonRel₀ Ax e₀ M₁ M₁) : canonRel₀ Ax e₀ M₃ M₃ := by
  obtain ⟨e₃, he₃, h₃⟩ := canonRel₀_unit_exists M₃
  have h₁' : canonRel₀ Ax e₃ M₁ M₁ := canonRel₀_unit_left_of_right he₃ hrel h₃
  have h_eq : e₀ = e₃ := canonRel₀_unit_unique he₀ he₃ h₁ h₁'
  simpa [← h_eq] using h₃

/-- Canonical witness lemma for separating conjunction `*`. -/
theorem canonRel₀_sepConj_witness {Ax : Set (BBIFormula K)} {M : CanonicalMCS Ax}
    {φ ψ : BBIFormula K} (hmem : (φ.sepConj ψ) ∈ M.1) :
    ∃ M₁ M₂ : CanonicalMCS Ax, canonRel₀ Ax M₁ M₂ M ∧ φ ∈ M₁.1 ∧ ψ ∈ M₂.1 := by
  let F₁ : Set (BBIFormula K) := { χ | (χ.sepConj ψ) ∉ M.1 }
  have hbot₁ : BBIFormula.bot ∈ F₁ := fun h ↦
    M.2.bot_not_mem (M.2.mem_of_imp (BBIExtDerives.sep_bot_left ψ .bot) h)
  have hor₁ : ∀ a ∈ F₁, ∀ b ∈ F₁, a.or b ∈ F₁ := by
    intro a ha b hb hmem'
    have hdisj := M.2.mem_of_imp (BBIExtDerives.sep_or_left a b ψ) hmem'
    rcases (M.2.or_mem_iff _ _).mp hdisj with ha' | hb'
    · exact ha ha'
    · exact hb hb'
  have hsingle₁ : ∀ (l : List (BBIFormula K)) (χ : BBIFormula K),
      (∀ γ ∈ l, γ ∈ ({φ} : Set (BBIFormula K))) → χ ∈ F₁ →
      ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp χ) := by
    intro l χ hl hχF hd
    have hφχ : BBIExtDerives Ax (φ.imp χ) :=
      BBIExtDerives.imp_trans (BBIExtDerives.imp_conjList_of_singleton hl) hd
    exact hχF (M.2.mem_of_imp (.sep_mono hφχ (BBIExtDerives.id ψ)) hmem)
  obtain ⟨M₁, hΓ₁, hF₁⟩ := BBIExtDerives.exists_isMCS_disjoint_of_ideal hbot₁ hor₁ hsingle₁
  have hφM₁ : φ ∈ M₁.1 := hΓ₁ (Set.mem_singleton _)
  have hM₁_sep : ∀ α ∈ M₁.1, (α.sepConj ψ) ∈ M.1 := fun α hα ↦ by
    by_contra hnot
    exact hF₁ α hnot hα
  let F₂ : Set (BBIFormula K) := { δ | ∃ α ∈ M₁.1, (α.sepConj δ) ∉ M.1 }
  have hbot₂ : BBIFormula.bot ∈ F₂ :=
    ⟨.top, M₁.2.top_mem, fun h ↦
      M.2.bot_not_mem (M.2.mem_of_imp (BBIExtDerives.sep_bot_right .top .bot) h)⟩
  have hor₂ : ∀ a ∈ F₂, ∀ b ∈ F₂, a.or b ∈ F₂ := by
    rintro δ₁ ⟨α₁, hα₁, h₁⟩ δ₂ ⟨α₂, hα₂, h₂⟩
    refine ⟨α₁.and α₂, (M₁.2.and_mem_iff _ _).mpr ⟨hα₁, hα₂⟩, fun hmem' ↦ ?_⟩
    have hdisj := M.2.mem_of_imp (BBIExtDerives.sep_or_right (α₁.and α₂) δ₁ δ₂) hmem'
    rcases (M.2.or_mem_iff _ _).mp hdisj with hL | hR
    · exact h₁ (M.2.mem_of_imp
        (.sep_mono (BBIExtDerives.and_left α₁ α₂) (BBIExtDerives.id δ₁)) hL)
    · exact h₂ (M.2.mem_of_imp
        (.sep_mono (BBIExtDerives.and_right α₁ α₂) (BBIExtDerives.id δ₂)) hR)
  have hsingle₂ : ∀ (l : List (BBIFormula K)) (δ : BBIFormula K),
      (∀ γ ∈ l, γ ∈ ({ψ} : Set (BBIFormula K))) → δ ∈ F₂ →
      ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp δ) := by
    intro l δ hl ⟨α, hα, hnot⟩ hd
    have hψδ : BBIExtDerives Ax (ψ.imp δ) :=
      BBIExtDerives.imp_trans (BBIExtDerives.imp_conjList_of_singleton hl) hd
    exact hnot (M.2.mem_of_imp (.sep_mono (BBIExtDerives.id α) hψδ) (hM₁_sep α hα))
  obtain ⟨M₂, hΓ₂, hF₂⟩ := BBIExtDerives.exists_isMCS_disjoint_of_ideal hbot₂ hor₂ hsingle₂
  refine ⟨M₁, M₂, fun α δ hα hδ ↦ ?_, hφM₁, hΓ₂ (Set.mem_singleton _)⟩
  by_contra hnot
  exact hF₂ δ ⟨α, hα, hnot⟩ hδ

/-- Canonical witness lemma for magic wand `-*`. -/
theorem canonRel₀_magicWand_witness {Ax : Set (BBIFormula K)} {M : CanonicalMCS Ax}
    {φ ψ : BBIFormula K} (hnot : (φ.magicWand ψ) ∉ M.1) :
    ∃ M₁ M₂ : CanonicalMCS Ax, canonRel₀ Ax M M₁ M₂ ∧ φ ∈ M₁.1 ∧ ψ ∉ M₂.1 := by
  let F₁ : Set (BBIFormula K) := { β | (β.magicWand ψ) ∈ M.1 }
  have hbot₁ : BBIFormula.bot ∈ F₁ :=
    M.2.mem_of_derives
      (BBIExtDerives.imp_of_top_imp (.wand2 (BBIExtDerives.sep_bot_right .top ψ)))
  have hor₁ : ∀ a ∈ F₁, ∀ b ∈ F₁, a.or b ∈ F₁ := by
    intro β₁ hβ₁ β₂ hβ₂
    let A := (β₁.magicWand ψ).and (β₂.magicWand ψ)
    have hA : A ∈ M.1 := (M.2.and_mem_iff _ _).mpr ⟨hβ₁, hβ₂⟩
    have h1 : BBIExtDerives Ax ((A.sepConj β₁).imp ψ) :=
      BBIExtDerives.imp_trans (.sep_mono (BBIExtDerives.and_left _ _) (BBIExtDerives.id β₁))
        (BBIExtDerives.wand_mp_imp β₁ ψ)
    have h2 : BBIExtDerives Ax ((A.sepConj β₂).imp ψ) :=
      BBIExtDerives.imp_trans (.sep_mono (BBIExtDerives.and_right _ _) (BBIExtDerives.id β₂))
        (BBIExtDerives.wand_mp_imp β₂ ψ)
    have hwand : BBIExtDerives Ax (A.imp ((β₁.or β₂).magicWand ψ)) :=
      .wand2 (BBIExtDerives.imp_trans (BBIExtDerives.sep_or_right A β₁ β₂)
        (BBIExtDerives.or_elim h1 h2))
    exact M.2.mem_of_imp hwand hA
  have hsingle₁ : ∀ (l : List (BBIFormula K)) (β : BBIFormula K),
      (∀ γ ∈ l, γ ∈ ({φ} : Set (BBIFormula K))) → β ∈ F₁ →
      ¬ BBIExtDerives Ax ((BBIFormula.conjList l).imp β) := by
    intro l β hl hβF hd
    have hφβ : BBIExtDerives Ax (φ.imp β) :=
      BBIExtDerives.imp_trans (BBIExtDerives.imp_conjList_of_singleton hl) hd
    exact hnot (M.2.mem_of_imp (BBIExtDerives.wand_antitone_left hφβ) hβF)
  obtain ⟨M₁, hΓ₁, hF₁⟩ := BBIExtDerives.exists_isMCS_disjoint_of_ideal hbot₁ hor₁ hsingle₁
  let Γ₂ : Set (BBIFormula K) := { x | ∃ α ∈ M.1, ∃ β ∈ M₁.1, x = α.sepConj β }
  have hcons₂ : BBIExtDerives.Consistent Ax (insert ψ.neg Γ₂) := by
    intro l hl hbot
    obtain ⟨l', hl', hd'⟩ := BBIExtDerives.exists_list_sub_insert l hl
    have hψ : BBIExtDerives Ax ((BBIFormula.conjList l').imp ψ) :=
      BBIExtDerives.imp_of_neg_and_bot (BBIExtDerives.imp_trans hd' hbot)
    obtain ⟨A, hA, B, hB, hAB⟩ := BBIExtDerives.exists_sepConj_imp_conjList
      M.2.top_mem (fun _ hx _ hy ↦ (M.2.and_mem_iff _ _).mpr ⟨hx, hy⟩)
      M₁.2.top_mem (fun _ hx _ hy ↦ (M₁.2.and_mem_iff _ _).mpr ⟨hx, hy⟩) l' hl'
    have hwand : BBIExtDerives Ax (A.imp (B.magicWand ψ)) :=
      .wand2 (BBIExtDerives.imp_trans hAB hψ)
    exact hF₁ B (M.2.mem_of_imp hwand hA) hB
  obtain ⟨M₂, hsub₂⟩ := BBIExtDerives.lindenbaum hcons₂
  refine ⟨M₁, M₂, fun α β hα hβ ↦ hsub₂ (Set.mem_insert_of_mem _ ⟨α, hα, β, hβ, rfl⟩),
    hΓ₁ (Set.mem_singleton _), ?_⟩
  exact (M₂.2.neg_mem_iff ψ).mp (hsub₂ (Set.mem_insert _ _))

end CanonicalRelation

section SingleUnitCompleteness

variable {K : Type u}

/-- The connected component of canonical maximal consistent sets sharing unit `e₀`. -/
@[expose, nolint defsWithUnderscore]
def CompWorld (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax) : Type u :=
  { M : CanonicalMCS Ax // canonRel₀ Ax e₀ M M }

/-- Definitional expansion of `CompWorld`. -/
lemma compWorld_def (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax) :
    CompWorld Ax e₀ = { M : CanonicalMCS Ax // canonRel₀ Ax e₀ M M } := rfl

/-- Canonical single-unit `ResourceFrame` on `CompWorld Ax e₀`. -/
@[expose, nolint defsWithUnderscore]
def canonFrame (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax)
    (he₀ : BBIFormula.unitI ∈ e₀.1) : ResourceFrame (CompWorld Ax e₀) where
  e := ⟨e₀, canonRel₀_unit_self he₀⟩
  relSet r₁ r₂ := { r₃ | canonRel₀ Ax r₁.1 r₂.1 r₃.1 }
  identity_mem r₁ r₂ := by
    constructor
    · intro hrel
      exact Subtype.ext (canonRel₀_unit_identity he₀ hrel)
    · rintro rfl
      exact r₁.2
  commutativity_mem r₁ r₂ r₃ := canonRel₀_comm r₁.1 r₂.1 r₃.1
  associativity_mem r₁ r₂ r₃ r₄ := by
    rintro ⟨r', hr₂₃, hr₁'⟩
    obtain ⟨R'', h₁₂, h''₃⟩ := canonRel₀_assoc r₁.1 r₂.1 r₃.1 r₄.1 ⟨r'.1, hr₂₃, hr₁'⟩
    exact ⟨⟨R'', canonRel₀_unit_right_of_left he₀ h₁₂ r₁.2⟩, h₁₂, h''₃⟩

/-- Unit element of `canonFrame Ax e₀ he₀`. -/
@[simp] theorem canonFrame_e (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax)
    (he₀ : BBIFormula.unitI ∈ e₀.1) :
    (canonFrame Ax e₀ he₀).e = ⟨e₀, canonRel₀_unit_self he₀⟩ := rfl

/-- Ternary relation of `canonFrame Ax e₀ he₀`. -/
@[simp] theorem canonFrame_rel (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax)
    (he₀ : BBIFormula.unitI ∈ e₀.1) (r₁ r₂ r₃ : CompWorld Ax e₀) :
    (canonFrame Ax e₀ he₀).rel r₁ r₂ r₃ ↔ canonRel₀ Ax r₁.1 r₂.1 r₃.1 := Iff.rfl

/-- Canonical valuation on `CompWorld Ax e₀`. -/
@[expose, nolint defsWithUnderscore]
def canonVal (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax) (k : K) :
    Set (CompWorld Ax e₀) :=
  { M | BBIFormula.var k ∈ M.1.1 }

/-- Definitional expansion of `canonVal`. -/
lemma canonVal_def (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax) (k : K) :
    canonVal Ax e₀ k = { M | BBIFormula.var k ∈ M.1.1 } := rfl

/-- Membership characterization for `canonVal`. -/
@[simp] theorem mem_canonVal_iff (Ax : Set (BBIFormula K)) (e₀ : CanonicalMCS Ax)
    (k : K) (M : CompWorld Ax e₀) :
    M ∈ canonVal Ax e₀ k ↔ BBIFormula.var k ∈ M.1.1 := Iff.rfl

/-- Canonical Truth Lemma for `canonFrame` and `canonVal`. -/
theorem forces_canonFrame_iff {Ax : Set (BBIFormula K)} {e₀ : CanonicalMCS Ax}
    (he₀ : BBIFormula.unitI ∈ e₀.1) (φ : BBIFormula K) (M : CompWorld Ax e₀) :
    φ.Forces (canonFrame Ax e₀ he₀) (canonVal Ax e₀) M ↔ φ ∈ M.1.1 := by
  induction φ generalizing M with
  | var k => simp
  | top => simp [M.1.2.top_mem]
  | bot => simp [M.1.2.bot_not_mem]
  | and ψ χ ihψ ihχ => simp [ihψ, ihχ, M.1.2.and_mem_iff]
  | or ψ χ ihψ ihχ => simp [ihψ, ihχ, M.1.2.or_mem_iff]
  | neg ψ ih => simp [ih, M.1.2.neg_mem_iff]
  | unitI =>
    simp only [BBIFormula.forces_unitI, canonFrame_e]
    constructor
    · intro hEq
      have h1 : M.1 = e₀ := congrArg Subtype.val hEq
      simpa [h1] using he₀
    · intro hIM
      apply Subtype.ext
      have hcomm : canonRel₀ Ax M.1 e₀ M.1 := (canonRel₀_comm e₀ M.1 M.1).mp M.2
      exact (canonRel₀_unit_identity hIM hcomm).symm
  | sepConj ψ χ ihψ ihχ =>
    simp only [BBIFormula.forces_sepConj, canonFrame_rel]
    constructor
    · rintro ⟨r₁, r₂, hrel, hψ, hχ⟩
      exact hrel ψ χ ((ihψ r₁).mp hψ) ((ihχ r₂).mp hχ)
    · intro hmem
      obtain ⟨M₁, M₂, hrel, hψ, hχ⟩ := canonRel₀_sepConj_witness hmem
      have h₁ : canonRel₀ Ax e₀ M₁ M₁ := canonRel₀_unit_left_of_right he₀ hrel M.2
      have h₂ : canonRel₀ Ax e₀ M₂ M₂ :=
        canonRel₀_unit_left_of_right he₀ ((canonRel₀_comm M₁ M₂ M.1).mp hrel) M.2
      exact ⟨⟨M₁, h₁⟩, ⟨M₂, h₂⟩, hrel, (ihψ ⟨M₁, h₁⟩).mpr hψ, (ihχ ⟨M₂, h₂⟩).mpr hχ⟩
  | magicWand ψ χ ihψ ihχ =>
    simp only [BBIFormula.forces_magicWand, canonFrame_rel]
    constructor
    · intro hfor
      by_contra hnot
      obtain ⟨M₁, M₂, hrel, hψ, hχ⟩ := canonRel₀_magicWand_witness hnot
      have h₂ : canonRel₀ Ax e₀ M₂ M₂ := canonRel₀_unit_right_of_left he₀ hrel M.2
      have h₁ : canonRel₀ Ax e₀ M₁ M₁ :=
        canonRel₀_unit_left_of_right he₀ ((canonRel₀_comm M.1 M₁ M₂).mp hrel) h₂
      exact hχ ((ihχ ⟨M₂, h₂⟩).mp (hfor ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ hrel ((ihψ ⟨M₁, h₁⟩).mpr hψ)))
    · intro hmem r₁ r₂ hrel hψ
      have hψM : ψ ∈ r₁.1.1 := (ihψ r₁).mp hψ
      have hsep : ((ψ.magicWand χ).sepConj ψ) ∈ r₂.1.1 := hrel (ψ.magicWand χ) ψ hmem hψM
      exact (ihχ r₂).mpr (r₂.1.2.mem_of_imp (BBIExtDerives.wand_mp_imp ψ χ) hsep)

/-- Completeness of `BBIExtDerives Ax` with respect to relational resource models validating
`Ax`. -/
theorem BBIExtDerives.complete_of_validInModel {Ax : Set (BBIFormula K)} {φ : BBIFormula K}
    (hvalid : ∀ (M : Type u) (F : ResourceFrame M) (v : K → Set M),
      (∀ ψ ∈ Ax, ψ.ValidInModel F v) → φ.ValidInModel F v) :
    BBIExtDerives Ax φ := by
  by_contra hnot
  have hcons : BBIExtDerives.Consistent Ax ({φ.neg} : Set (BBIFormula K)) := by
    intro l hl hbot
    have hneg_imp : BBIExtDerives Ax (φ.neg.imp (BBIFormula.conjList l)) :=
      BBIExtDerives.imp_conjList_of_singleton hl
    exact hnot (BBIExtDerives.of_neg_imp_bot (BBIExtDerives.imp_trans hneg_imp hbot))
  obtain ⟨M₀, hM₀_sub⟩ := BBIExtDerives.lindenbaum hcons
  obtain ⟨e₀, he₀, hrel₀⟩ := canonRel₀_unit_exists M₀
  have hAx : ∀ ψ ∈ Ax, ψ.ValidInModel (canonFrame Ax e₀ he₀) (canonVal Ax e₀) := by
    intro ψ hψ r
    exact (forces_canonFrame_iff he₀ ψ r).mpr (r.1.2.mem_of_derives (.ax_mem hψ))
  have hφ_force : φ.Forces (canonFrame Ax e₀ he₀) (canonVal Ax e₀) ⟨M₀, hrel₀⟩ :=
    hvalid (CompWorld Ax e₀) (canonFrame Ax e₀ he₀) (canonVal Ax e₀) hAx ⟨M₀, hrel₀⟩
  have hφ_mem : φ ∈ M₀.1 := (forces_canonFrame_iff he₀ φ ⟨M₀, hrel₀⟩).mp hφ_force
  have hnφ_mem : φ.neg ∈ M₀.1 := hM₀_sub (Set.mem_singleton _)
  exact (M₀.2.neg_mem_iff φ).mp hnφ_mem hφ_mem

/-- Completeness of `BBIDerives` with respect to validity in all relational resource models. -/
theorem bbi_complete_of_validInModel {φ : BBIFormula K}
    (hvalid : ∀ (M : Type u) (F : ResourceFrame M) (v : K → Set M), φ.ValidInModel F v) :
    BBIDerives φ :=
  BBIExtDerives.complete_of_validInModel (fun M F v _ ↦ hvalid M F v)

/-- Completeness of `BBIDerives` with respect to validity on all relational resource frames. -/
theorem bbi_complete {φ : BBIFormula K}
    (hvalid : ∀ (M : Type u) (F : ResourceFrame M), φ.ValidOnFrame F) :
    BBIDerives φ :=
  bbi_complete_of_validInModel (fun M F v ↦ hvalid M F v)

/-- Strong completeness and soundness for finite premise lists in `BBIDerives`. -/
theorem bbi_semEntails_list_iff (l : List (BBIFormula K)) (φ : BBIFormula K) :
    (∀ (M : Type u) (F : ResourceFrame M) (v : K → Set M) (r : M),
      (∀ γ ∈ l, γ.Forces F v r) → φ.Forces F v r) ↔
      BBIDerives ((BBIFormula.conjList l).imp φ) := by
  constructor
  · intro hsem
    refine bbi_complete_of_validInModel (fun M F v r ↦ ?_)
    rw [BBIFormula.forces_imp, BBIFormula.forces_conjList]
    exact hsem M F v r
  · intro hder M F v r hl
    have hval := (BBIDerives.validInModel (F := F) (v := v) hder) r
    rw [BBIFormula.forces_imp, BBIFormula.forces_conjList] at hval
    exact hval hl

end SingleUnitCompleteness

section CounterexampleFrames

/-- Two-element Boolean XOR group resource frame `(Bool, xor, false)` (`ℤ/2ℤ`). -/
@[expose, nolint defsWithUnderscore]
def twoElemXorFrame : ResourceFrame Bool where
  e := false
  relSet a b := { c | xor a b = c }
  identity_mem r₁ r₂ := by cases r₁ <;> cases r₂ <;> decide
  commutativity_mem r₁ r₂ r₃ := by cases r₁ <;> cases r₂ <;> cases r₃ <;> decide
  associativity_mem r₁ r₂ r₃ r₄ := by
    rintro ⟨r', h23, h1⟩
    refine ⟨xor r₁ r₂, rfl, ?_⟩
    cases r₁ <;> cases r₂ <;> cases r₃ <;> cases r₄ <;> cases r' <;> simp_all

/-- Unit element of `twoElemXorFrame`. -/
@[simp] lemma twoElemXorFrame_e : twoElemXorFrame.e = false := rfl

/-- Ternary XOR composition relation of `twoElemXorFrame`. -/
@[simp] lemma twoElemXorFrame_rel (a b c : Bool) :
    twoElemXorFrame.rel a b c ↔ xor a b = c := Iff.rfl

end CounterexampleFrames

end Papers.arxiv_2608_07203
