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
# Soundness and Canonical MCS Completeness for S4

This module formalizes relational Kripke soundness and canonical maximal-consistent-set (MCS)
completeness for `ModalDerives Ax` and `S4Derives` with respect to reflexive-transitive frames
`R : SetRel W W` (`[R.IsRefl] [R.IsTrans]`), under standard Lean axioms. The canonical model
construction uses Zorn's lemma and is universe-polymorphic over an arbitrary variable type
`K : Type u` without countability assumptions.

## Main declarations

- `ModalDerives.validInModel`, `ModalDerives.validOnFrame`, `S4Derives.validInModel`,
  `S4Derives.validOnFrame`: Kripke soundness of `ModalDerives` and `S4Derives`.
- `ModalDerives.Consistent`, `ModalDerives.IsMCS`, `ModalDerives.lindenbaum`: syntactic
  consistency, maximal consistent sets, and Lindenbaum's extension theorem via Zorn's lemma.
- `ModalDerives.CanonicalWorld`, `ModalDerives.canonicalRel`, `ModalDerives.canonicalVal`: the
  canonical S4 Kripke model, together with `IsRefl`, `IsTrans`, `existence_lemma`, and
  `truth_lemma`.
- `modal_canon_complete`, `s4_complete_of_validInModel`, `s4_complete`,
  `s4_semEntails_iff_exists_conjList`, `s4_semEntails_list_iff`: canonical-model completeness,
  frame completeness, and strong finite-conjunction semantic entailment characterizations for S4.

## Source correspondence

- `main_archive_version.tex` (Section 2, Definition 2.5): Kripke soundness and completeness of
  `S4` with respect to reflexive-transitive preorders.
- `main_archive_version.tex` (Section 4, Observation 4.4, L500–505):
  characterization $\Gamma \models_{\mathbf{S4}} \alpha \iff \vdash_{\mathbf{S4}} \bigwedge \Gamma
  \to \alpha$ used for `HS4` completeness.
- `main_archive_version.tex` (Section 5, Table 1): canonical-model completeness for axiomatic
  extensions of `S4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section Soundness

private lemma satisfies_classicalAxiom {K : Type u} {W : Type w} (R : SetRel W W)
    (V : K → Set W) (w : W) {φ : ModalFormula K}
    (hc : ClassicalAxiom .top .bot .neg .and .or φ) : φ.Satisfies R V w := by
  cases hc with
  | k ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    exact (Classical.em (ψ.Satisfies R V w)).elim
      (fun hψ ↦ Or.inr (Or.inr hψ)) (fun hnψ ↦ Or.inl hnψ)
  | s ψ χ θ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    by_cases hψ : ψ.Satisfies R V w
    · by_cases hχ : χ.Satisfies R V w
      · by_cases hθ : θ.Satisfies R V w
        · exact Or.inr (Or.inr (Or.inr hθ))
        · exact Or.inl (fun h ↦ h.elim (fun hn ↦ hn hψ) fun h2 ↦
            h2.elim (fun hn ↦ hn hχ) (fun hθ' ↦ hθ hθ'))
      · exact Or.inr (Or.inl (fun h ↦ h.elim (fun hn ↦ hn hψ) (fun hχ' ↦ hχ hχ')))
    · exact Or.inr (Or.inr (Or.inl hψ))
  | dne ψ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    by_cases hψ : ψ.Satisfies R V w
    · exact Or.inr hψ
    · exact Or.inl (fun hnn ↦ hnn hψ)
  | top_intro => exact ModalFormula.satisfies_top R V w
  | bot_elim ψ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_bot]
    exact Or.inl id
  | and_intro ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_and]
    by_cases hψ : ψ.Satisfies R V w
    · by_cases hχ : χ.Satisfies R V w
      · exact Or.inr (Or.inr ⟨hψ, hχ⟩)
      · exact Or.inr (Or.inl hχ)
    · exact Or.inl hψ
  | and_left ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_and]
    by_cases h : ψ.Satisfies R V w ∧ χ.Satisfies R V w
    · exact Or.inr h.1
    · exact Or.inl h
  | and_right ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_and]
    by_cases h : ψ.Satisfies R V w ∧ χ.Satisfies R V w
    · exact Or.inr h.2
    · exact Or.inl h
  | or_left ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    by_cases hψ : ψ.Satisfies R V w
    · exact Or.inr (Or.inl hψ)
    · exact Or.inl hψ
  | or_right ψ χ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    by_cases hχ : χ.Satisfies R V w
    · exact Or.inr (Or.inr hχ)
    · exact Or.inl hχ
  | or_elim ψ χ θ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    by_cases hψθ : ¬ ψ.Satisfies R V w ∨ θ.Satisfies R V w
    · by_cases hχθ : ¬ χ.Satisfies R V w ∨ θ.Satisfies R V w
      · by_cases hψχ : ψ.Satisfies R V w ∨ χ.Satisfies R V w
        · exact Or.inr (Or.inr (Or.inr (hψχ.elim
            (fun hψ ↦ hψθ.elim (fun hn ↦ False.elim (hn hψ)) id)
            (fun hχ ↦ hχθ.elim (fun hn ↦ False.elim (hn hχ)) id))))
        · exact Or.inr (Or.inr (Or.inl hψχ))
      · exact Or.inr (Or.inl hχθ)
    · exact Or.inl hψθ
  | neg_imp ψ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_bot]
    by_cases hψ : ψ.Satisfies R V w
    · exact Or.inl (fun hn ↦ hn hψ)
    · exact Or.inr (Or.inl hψ)
  | imp_neg ψ =>
    simp only [ModalFormula.satisfies_or, ModalFormula.satisfies_neg, ModalFormula.satisfies_bot]
    by_cases hψ : ψ.Satisfies R V w
    · exact Or.inl (fun h ↦ h.elim (fun hn ↦ hn hψ) id)
    · exact Or.inr hψ

/-- Soundness of `ModalDerives Ax` with respect to any reflexive-transitive Kripke model
validating `Ax`. -/
theorem ModalDerives.validInModel {K : Type u} {W : Type w} {Ax : Set (ModalFormula K)}
    {R : SetRel W W} [R.IsRefl] [R.IsTrans] {V : K → Set W}
    (hAx : ∀ ψ ∈ Ax, ψ.ValidInModel R V) {φ : ModalFormula K}
    (h : ModalDerives Ax φ) : φ.ValidInModel R V := by
  induction h with
  | cpc hc => exact fun w ↦ satisfies_classicalAxiom R V w hc
  | ax_mem hm => exact hAx _ hm
  | axK φ ψ => exact ModalFormula.validOnFrame_box_imp_dist R φ ψ V
  | axT φ => exact ModalFormula.validOnFrame_axiomT_of_isRefl R φ V
  | ax4 φ => exact ModalFormula.validOnFrame_axiomFour_of_isTrans R φ V
  | axDia_mp φ =>
    intro w
    exact ModalFormula.satisfies_imp.mpr (ModalFormula.satisfies_neg_box_neg).mpr
  | axDia_mpr φ =>
    intro w
    exact ModalFormula.satisfies_imp.mpr (ModalFormula.satisfies_neg_box_neg).mp
  | mp _ _ ih1 ih2 => exact ModalFormula.ValidInModel.mp ih1 ih2
  | nec _ ih => exact ModalFormula.ValidInModel.box ih

/-- Soundness of `ModalDerives Ax` with respect to any reflexive-transitive Kripke frame
validating `Ax`. -/
theorem ModalDerives.validOnFrame {K : Type u} {W : Type w} {Ax : Set (ModalFormula K)}
    {R : SetRel W W} [R.IsRefl] [R.IsTrans] (hAx : ∀ ψ ∈ Ax, ψ.ValidOnFrame R)
    {φ : ModalFormula K} (h : ModalDerives Ax φ) : φ.ValidOnFrame R :=
  fun V ↦ h.validInModel (fun ψ hψ ↦ hAx ψ hψ V)

/-- Soundness of `S4Derives` with respect to any reflexive-transitive Kripke model. -/
theorem S4Derives.validInModel {K : Type u} {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] (V : K → Set W) {φ : ModalFormula K} (h : S4Derives φ) :
    φ.ValidInModel R V :=
  ModalDerives.validInModel (fun _ hm ↦ False.elim hm) h

/-- Soundness of `S4Derives` with respect to any reflexive-transitive Kripke frame. -/
theorem S4Derives.validOnFrame {K : Type u} {W : Type w} {R : SetRel W W}
    [R.IsRefl] [R.IsTrans] {φ : ModalFormula K} (h : S4Derives φ) :
    φ.ValidOnFrame R :=
  ModalDerives.validOnFrame (fun _ hm ↦ False.elim hm) h

end Soundness

namespace ModalDerives

section HilbertHelpers

variable {K : Type u} {Ax : Set (ModalFormula K)}

/-- Any formula occurring in a list `l` is implied by `ModalFormula.conjList l`. -/
theorem conjList_imp_mem {l : List (ModalFormula K)} {ψ : ModalFormula K} (h : ψ ∈ l) :
    ModalDerives Ax ((ModalFormula.conjList l).imp ψ) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons χ tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · refine of_propTaut (fun v ↦ ?_)
      simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and]
      cases (toPropForm ψ).eval v <;> cases (toPropForm (ModalFormula.conjList tl)).eval v <;>
        rfl
    · have step : ModalDerives Ax
          (((ModalFormula.conjList tl).imp ψ).imp
            ((ModalFormula.conjList (χ :: tl)).imp ψ)) :=
        of_propTaut (fun v ↦ by
          simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and]
          cases (toPropForm χ).eval v <;>
            cases (toPropForm (ModalFormula.conjList tl)).eval v <;>
            cases (toPropForm ψ).eval v <;> rfl)
      exact .mp step (ih htl)

/-- Subset inclusion of lists induces an implication between their finite conjunctions in the
reverse direction. -/
theorem conjList_imp_conjList_of_subset {l₁ l₂ : List (ModalFormula K)}
    (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    ModalDerives Ax ((ModalFormula.conjList l₂).imp (ModalFormula.conjList l₁)) := by
  induction l₁ with
  | nil =>
    refine of_propTaut (fun v ↦ ?_)
    simp only [ModalFormula.conjList_nil, eval_toPropForm_imp, eval_toPropForm_top]
    cases (toPropForm (ModalFormula.conjList l₂)).eval v <;> rfl
  | cons ψ tl ih =>
    have hψ : ModalDerives Ax ((ModalFormula.conjList l₂).imp ψ) :=
      conjList_imp_mem (hsub ψ List.mem_cons_self)
    have htl : ModalDerives Ax ((ModalFormula.conjList l₂).imp (ModalFormula.conjList tl)) :=
      ih (fun χ hχ ↦ hsub χ (List.mem_cons_of_mem ψ hχ))
    have step : ModalDerives Ax
        (((ModalFormula.conjList l₂).imp ψ).imp
          (((ModalFormula.conjList l₂).imp (ModalFormula.conjList tl)).imp
            ((ModalFormula.conjList l₂).imp (ModalFormula.conjList (ψ :: tl))))) :=
      of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and]
        cases (toPropForm (ModalFormula.conjList l₂)).eval v <;>
          cases (toPropForm ψ).eval v <;>
          cases (toPropForm (ModalFormula.conjList tl)).eval v <;> rfl)
    exact .mp (.mp step hψ) htl

/-- Box distributes backward over finite list conjunctions:
$\bigwedge_{\psi \in l} \Box \psi \to \Box \bigwedge_{\psi \in l} \psi$. -/
theorem conjList_map_box_imp_box_conjList (l : List (ModalFormula K)) :
    ModalDerives Ax
      ((ModalFormula.conjList (l.map ModalFormula.box)).imp (ModalFormula.conjList l).box) := by
  induction l with
  | nil =>
    have hbox : ModalDerives Ax (.top : ModalFormula K).box := .nec (.cpc .top_intro)
    have step : ModalDerives Ax
        (((.top : ModalFormula K).box).imp
          ((ModalFormula.conjList (([] : List (ModalFormula K)).map ModalFormula.box)).imp
            (ModalFormula.conjList ([] : List (ModalFormula K))).box)) :=
      of_propTaut (fun v ↦ by
        simp only [List.map_nil, ModalFormula.conjList_nil, eval_toPropForm_imp]
        cases (toPropForm (.top : ModalFormula K).box).eval v <;>
          cases (toPropForm (.top : ModalFormula K)).eval v <;> rfl)
    exact .mp step hbox
  | cons ψ tl ih =>
    have hpair : ModalDerives Ax
        (ψ.imp ((ModalFormula.conjList tl).imp (ModalFormula.conjList (ψ :: tl)))) :=
      of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and]
        cases (toPropForm ψ).eval v <;>
          cases (toPropForm (ModalFormula.conjList tl)).eval v <;> rfl)
    have h1 : ModalDerives Ax
        (ψ.box.imp ((ModalFormula.conjList tl).imp (ModalFormula.conjList (ψ :: tl))).box) :=
      .mp (.axK _ _) (.nec hpair)
    have h2 : ModalDerives Ax
        (ψ.box.imp ((ModalFormula.conjList tl).box.imp (ModalFormula.conjList (ψ :: tl)).box)) :=
      imp_trans h1 (.axK _ _)
    have step : ModalDerives Ax
        ((ψ.box.imp
            ((ModalFormula.conjList tl).box.imp (ModalFormula.conjList (ψ :: tl)).box)).imp
          (((ModalFormula.conjList (tl.map ModalFormula.box)).imp
              (ModalFormula.conjList tl).box).imp
            ((ModalFormula.conjList ((ψ :: tl).map ModalFormula.box)).imp
              (ModalFormula.conjList (ψ :: tl)).box))) :=
      of_propTaut (fun v ↦ by
        simp only [List.map_cons, ModalFormula.conjList_cons, eval_toPropForm_imp,
          eval_toPropForm_and]
        cases (toPropForm ψ.box).eval v <;>
          cases (toPropForm (ModalFormula.conjList (tl.map ModalFormula.box))).eval v <;>
          cases (toPropForm (ModalFormula.conjList tl).box).eval v <;>
          cases (toPropForm (ψ.and (ModalFormula.conjList tl)).box).eval v <;> rfl)
    exact .mp (.mp step h2) ih

/-- Lifting a finite-conjunction implication under $\Box$:
if $\vdash \bigwedge l \to \varphi$, then
$\vdash (\bigwedge_{\psi \in l} \Box \psi) \to \Box \varphi$. -/
theorem box_conjList_imp_box {l : List (ModalFormula K)} {φ : ModalFormula K}
    (h : ModalDerives Ax ((ModalFormula.conjList l).imp φ)) :
    ModalDerives Ax ((ModalFormula.conjList (l.map ModalFormula.box)).imp φ.box) :=
  imp_trans (conjList_map_box_imp_box_conjList l) (.mp (.axK _ _) (.nec h))

end HilbertHelpers

section ConsistencyAndLindenbaum

variable {K : Type u} {Ax : Set (ModalFormula K)}

/-- Syntactic consistency of a formula set `Γ` relative to `ModalDerives Ax`: no finite
conjunction of formulas in `Γ` proves `.bot`. -/
@[expose, nolint defsWithUnderscore]
def Consistent (Ax : Set (ModalFormula K)) (Γ : Set (ModalFormula K)) : Prop :=
  ¬ ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
    ModalDerives Ax ((ModalFormula.conjList l).imp .bot)

/-- Definitional expansion of `ModalDerives.Consistent`. -/
lemma consistent_def (Ax : Set (ModalFormula K)) (Γ : Set (ModalFormula K)) :
    Consistent Ax Γ =
      (¬ ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
        ModalDerives Ax ((ModalFormula.conjList l).imp .bot)) :=
  rfl

/-- Unfolding characterization of `ModalDerives.Consistent`. -/
@[simp] theorem consistent_iff {Ax : Set (ModalFormula K)} {Γ : Set (ModalFormula K)} :
    Consistent Ax Γ ↔
      ¬ ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
        ModalDerives Ax ((ModalFormula.conjList l).imp .bot) :=
  Iff.rfl

/-- Consistency is anti-monotone under set inclusion. -/
theorem Consistent.mono {Γ Δ : Set (ModalFormula K)} (hsub : Γ ⊆ Δ)
    (hΔ : Consistent Ax Δ) : Consistent Ax Γ := by
  rintro ⟨l, hl, hder⟩
  exact hΔ ⟨l, fun ψ hψ ↦ hsub (hl ψ hψ), hder⟩

/-- `.bot` is not derivable in base `S4Derives`. -/
theorem not_s4Derives_bot : ¬ S4Derives (.bot : ModalFormula K) := by
  intro h
  have hsat := S4Derives.validInModel (Set.univ : SetRel Unit Unit) (fun _ ↦ ∅) h ()
  exact ModalFormula.satisfies_bot Set.univ (fun _ ↦ ∅) () hsat

/-- The empty assumption set is consistent in `S4Derives`. -/
theorem s4_consistent : Consistent (∅ : Set (ModalFormula K)) ∅ := by
  rintro ⟨l, hl, hder⟩
  cases l with
  | nil => exact not_s4Derives_bot (.mp hder (.cpc .top_intro))
  | cons ψ _ => exact hl ψ List.mem_cons_self

private lemma exists_conjList_imp_of_not_consistent_insert {Γ : Set (ModalFormula K)}
    {φ : ModalFormula K} (h : ¬ Consistent Ax (insert φ Γ)) :
    ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      ModalDerives Ax ((ModalFormula.conjList l).imp φ.neg) := by
  classical
  rw [consistent_iff, not_not] at h
  obtain ⟨l, hl, hder⟩ := h
  let l' : List (ModalFormula K) := l.filter (fun ψ ↦ decide (ψ ≠ φ))
  refine ⟨l', fun ψ hψ ↦ ?_, ?_⟩
  · have hf := List.mem_filter.mp hψ
    have hne : ψ ≠ φ := by simpa using hf.2
    exact (Set.mem_insert_iff.mp (hl ψ hf.1)).resolve_left hne
  · have hsub : ∀ ψ ∈ l, ψ ∈ φ :: l' := by
      intro ψ hψ
      by_cases hEq : ψ = φ
      · exact hEq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem φ (List.mem_filter.mpr ⟨hψ, by simpa using hEq⟩)
    have h1 : ModalDerives Ax ((ModalFormula.conjList (φ :: l')).imp .bot) :=
      imp_trans (conjList_imp_conjList_of_subset hsub) hder
    have step : ModalDerives Ax
        (((ModalFormula.conjList (φ :: l')).imp .bot).imp
          ((ModalFormula.conjList l').imp φ.neg)) :=
      of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and,
          eval_toPropForm_bot, eval_toPropForm_neg]
        cases (toPropForm φ).eval v <;>
          cases (toPropForm (ModalFormula.conjList l')).eval v <;> rfl)
    exact .mp step h1

private lemma exists_conjList_imp_of_not_consistent_insert_neg {Γ : Set (ModalFormula K)}
    {φ : ModalFormula K} (h : ¬ Consistent Ax (insert φ.neg Γ)) :
    ∃ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      ModalDerives Ax ((ModalFormula.conjList l).imp φ) := by
  obtain ⟨l, hl, hder⟩ := exists_conjList_imp_of_not_consistent_insert h
  refine ⟨l, hl, .mp (of_propTaut (fun v ↦ ?_)) hder⟩
  simp only [eval_toPropForm_imp, eval_toPropForm_neg]
  cases (toPropForm (ModalFormula.conjList l)).eval v <;> cases (toPropForm φ).eval v <;> rfl

/-- For any consistent set `Γ` and formula `φ`, either `insert φ Γ` or `insert φ.neg Γ` is
consistent. -/
theorem Consistent.insert_or_insert_neg {Γ : Set (ModalFormula K)} (hΓ : Consistent Ax Γ)
    (φ : ModalFormula K) :
    Consistent Ax (insert φ Γ) ∨ Consistent Ax (insert φ.neg Γ) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨l₁, hl₁, hder₁⟩ := exists_conjList_imp_of_not_consistent_insert h.1
  obtain ⟨l₂, hl₂, hder₂⟩ := exists_conjList_imp_of_not_consistent_insert_neg h.2
  refine hΓ ⟨l₁ ++ l₂, fun ψ hψ ↦ (List.mem_append.mp hψ).elim (hl₁ ψ) (hl₂ ψ), ?_⟩
  have hc₁ : ModalDerives Ax ((ModalFormula.conjList (l₁ ++ l₂)).imp φ.neg) :=
    imp_trans (conjList_imp_conjList_of_subset (fun ψ hψ ↦ List.mem_append_left l₂ hψ)) hder₁
  have hc₂ : ModalDerives Ax ((ModalFormula.conjList (l₁ ++ l₂)).imp φ) :=
    imp_trans (conjList_imp_conjList_of_subset (fun ψ hψ ↦ List.mem_append_right l₁ hψ)) hder₂
  have step : ModalDerives Ax
      (((ModalFormula.conjList (l₁ ++ l₂)).imp φ.neg).imp
        (((ModalFormula.conjList (l₁ ++ l₂)).imp φ).imp
          ((ModalFormula.conjList (l₁ ++ l₂)).imp .bot))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_neg, eval_toPropForm_bot]
      cases (toPropForm (ModalFormula.conjList (l₁ ++ l₂))).eval v <;>
        cases (toPropForm φ).eval v <;> rfl)
  exact .mp (.mp step hc₁) hc₂

/-- If no finite conjunction from `Γ` proves `φ`, then `insert φ.neg Γ` is consistent. -/
theorem consistent_insert_neg_of_not_exists_conjList_imp {Γ : Set (ModalFormula K)}
    {φ : ModalFormula K}
    (h : ¬ ∃ l : List (ModalFormula K), (∀ γ ∈ l, γ ∈ Γ) ∧
      ModalDerives Ax ((ModalFormula.conjList l).imp φ)) :
    Consistent Ax (insert φ.neg Γ) :=
  fun hc ↦ h (exists_conjList_imp_of_not_consistent_insert_neg (fun hcon ↦ hcon hc))

/-- A set `M` of modal formulas is a *maximal consistent set* (`IsMCS`) relative to
`ModalDerives Ax` if it is consistent and cannot be properly extended while staying consistent. -/
@[expose, nolint defsWithUnderscore]
def IsMCS (Ax : Set (ModalFormula K)) (M : Set (ModalFormula K)) : Prop :=
  Consistent Ax M ∧ ∀ φ : ModalFormula K, Consistent Ax (insert φ M) → φ ∈ M

/-- Definitional expansion of `ModalDerives.IsMCS`. -/
lemma isMCS_def (Ax : Set (ModalFormula K)) (M : Set (ModalFormula K)) :
    IsMCS Ax M = (Consistent Ax M ∧ ∀ φ : ModalFormula K, Consistent Ax (insert φ M) → φ ∈ M) :=
  rfl

/-- Unfolding characterization of `ModalDerives.IsMCS`. -/
@[simp] theorem isMCS_iff {Ax : Set (ModalFormula K)} {M : Set (ModalFormula K)} :
    IsMCS Ax M ↔ Consistent Ax M ∧ ∀ φ : ModalFormula K, Consistent Ax (insert φ M) → φ ∈ M :=
  Iff.rfl

/-- An `IsMCS` is consistent. -/
lemma IsMCS.consistent {M : Set (ModalFormula K)} (hM : IsMCS Ax M) : Consistent Ax M := hM.1

/-- An `IsMCS` contains every formula whose insertion preserves consistency. -/
lemma IsMCS.maximal {M : Set (ModalFormula K)} (hM : IsMCS Ax M) {φ : ModalFormula K}
    (h : Consistent Ax (insert φ M)) : φ ∈ M := hM.2 φ h

private lemma exists_mem_chain_subset_of_list {c : Set (Set (ModalFormula K))}
    (hc : IsChain (· ⊆ ·) c) {y : Set (ModalFormula K)} (hy : y ∈ c) :
    ∀ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ ⋃₀ c) →
      ∃ S ∈ c, ∀ ψ ∈ l, ψ ∈ S := by
  intro l
  induction l with
  | nil => intro _; exact ⟨y, hy, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons ψ tl ih =>
    intro hl
    obtain ⟨S₁, hS₁, hψS₁⟩ := hl ψ List.mem_cons_self
    obtain ⟨S₂, hS₂, htlS₂⟩ := ih (fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ))
    obtain rfl | hne := eq_or_ne S₁ S₂
    · refine ⟨S₁, hS₁, fun χ hχ ↦ ?_⟩
      rcases List.mem_cons.mp hχ with rfl | htl
      · exact hψS₁
      · exact htlS₂ χ htl
    · rcases hc hS₁ hS₂ hne with h12 | h21
      · refine ⟨S₂, hS₂, fun χ hχ ↦ ?_⟩
        rcases List.mem_cons.mp hχ with rfl | htl
        · exact h12 hψS₁
        · exact htlS₂ χ htl
      · refine ⟨S₁, hS₁, fun χ hχ ↦ ?_⟩
        rcases List.mem_cons.mp hχ with rfl | htl
        · exact hψS₁
        · exact h21 (htlS₂ χ htl)

/-- Lindenbaum's lemma: every `Ax`-consistent set of modal formulas extends to an `IsMCS Ax M`
over arbitrary variable types `K : Type u` via Zorn's lemma. -/
theorem lindenbaum {Γ : Set (ModalFormula K)} (hΓ : Consistent Ax Γ) :
    ∃ M : Set (ModalFormula K), Γ ⊆ M ∧ IsMCS Ax M := by
  let S : Set (Set (ModalFormula K)) := { Δ | Consistent Ax Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ c, Δ ⊆ ub := by
    rintro c hcS hc ⟨y, hy⟩
    refine ⟨⋃₀ c, ?_, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    rintro ⟨l, hl, hder⟩
    obtain ⟨Δ, hΔ, hlΔ⟩ := exists_mem_chain_subset_of_list hc hy l hl
    exact hcS hΔ ⟨l, hlΔ, hder⟩
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ hΓ
  refine ⟨M, hΓM, hmax.prop, fun φ hcon ↦ ?_⟩
  exact hmax.le_of_ge hcon (Set.subset_insert φ M) (Set.mem_insert φ M)

/-- Every `IsMCS` contains at least one of `φ` and `φ.neg`. -/
theorem IsMCS.mem_or_neg_mem {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    (φ : ModalFormula K) : φ ∈ M ∨ φ.neg ∈ M :=
  (hM.consistent.insert_or_insert_neg φ).imp (hM.maximal) (hM.maximal)

/-- Negation membership in an `IsMCS`: `φ.neg ∈ M ↔ φ ∉ M`. -/
theorem IsMCS.neg_mem_iff {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    (φ : ModalFormula K) : φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.consistent ⟨[φ, φ.neg], fun ψ hψ ↦ ?_, ?_⟩,
    fun hnot ↦ (hM.mem_or_neg_mem φ).resolve_left hnot⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> assumption
  · refine of_propTaut (fun v ↦ ?_)
    simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, eval_toPropForm_imp,
      eval_toPropForm_and, eval_toPropForm_top, eval_toPropForm_neg, eval_toPropForm_bot]
    cases (toPropForm φ).eval v <;> rfl

/-- Closure of an `IsMCS` under finite-premise derivability. -/
theorem IsMCS.mem_of_conjList_imp {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    {l : List (ModalFormula K)} (hl : ∀ ψ ∈ l, ψ ∈ M) {φ : ModalFormula K}
    (h : ModalDerives Ax ((ModalFormula.conjList l).imp φ)) : φ ∈ M := by
  by_contra hnot
  have hneg : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hnot
  refine hM.consistent ⟨φ.neg :: l, fun ψ hψ ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hψ with rfl | htl
    · exact hneg
    · exact hl ψ htl
  · have step : ModalDerives Ax
        (((ModalFormula.conjList l).imp φ).imp
          ((ModalFormula.conjList (φ.neg :: l)).imp .bot)) :=
      of_propTaut (fun v ↦ by
        simp only [ModalFormula.conjList_cons, eval_toPropForm_imp, eval_toPropForm_and,
          eval_toPropForm_neg, eval_toPropForm_bot]
        cases (toPropForm φ).eval v <;>
          cases (toPropForm (ModalFormula.conjList l)).eval v <;> rfl)
    exact .mp step h

/-- Every `ModalDerives Ax` theorem belongs to every `IsMCS Ax M`. -/
theorem IsMCS.mem_of_derives {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    {φ : ModalFormula K} (h : ModalDerives Ax φ) : φ ∈ M := by
  have himp : ModalDerives Ax ((ModalFormula.conjList ([] : List (ModalFormula K))).imp φ) :=
    .mp (of_propTaut (fun v ↦ by
      simp only [ModalFormula.conjList_nil, eval_toPropForm_imp, eval_toPropForm_top]
      cases (toPropForm φ).eval v <;> rfl)) h
  exact hM.mem_of_conjList_imp (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) himp

/-- Every `IsMCS Ax M` contains all axioms in `Ax`. -/
theorem IsMCS.ax_subset {M : Set (ModalFormula K)} (hM : IsMCS Ax M) : Ax ⊆ M :=
  fun _ hψ ↦ hM.mem_of_derives (.ax_mem hψ)

/-- Modus ponens closure of an `IsMCS`. -/
theorem IsMCS.mp {M : Set (ModalFormula K)} (hM : IsMCS Ax M) {φ ψ : ModalFormula K}
    (himp : φ.imp ψ ∈ M) (hφ : φ ∈ M) : ψ ∈ M := by
  refine hM.mem_of_conjList_imp (l := [φ.imp ψ, φ]) (fun χ hχ ↦ ?_) (of_propTaut (fun v ↦ ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl <;> assumption
  · simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, eval_toPropForm_imp,
      eval_toPropForm_and, eval_toPropForm_top]
    cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl

/-- Closure of an `IsMCS` under provable material implication `ModalDerives Ax (φ.imp ψ)`. -/
theorem IsMCS.mp_derives {M : Set (ModalFormula K)} (hM : IsMCS Ax M) {φ ψ : ModalFormula K}
    (himp : ModalDerives Ax (φ.imp ψ)) (hφ : φ ∈ M) : ψ ∈ M :=
  hM.mp (hM.mem_of_derives himp) hφ

/-- `.top` belongs to every `IsMCS`. -/
theorem IsMCS.top_mem {M : Set (ModalFormula K)} (hM : IsMCS Ax M) :
    (.top : ModalFormula K) ∈ M :=
  hM.mem_of_derives (.cpc .top_intro)

/-- `.bot` does not belong to any `IsMCS`. -/
theorem IsMCS.bot_not_mem {M : Set (ModalFormula K)} (hM : IsMCS Ax M) :
    (.bot : ModalFormula K) ∉ M :=
  fun hbot ↦ hM.consistent ⟨[.bot], by simp [hbot], of_propTaut (fun v ↦ by simp)⟩

/-- Conjunction membership in an `IsMCS`: `φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M`. -/
theorem IsMCS.and_mem_iff {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    (φ ψ : ModalFormula K) : φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  refine ⟨fun hand ↦ ⟨?_, ?_⟩, fun ⟨hφ, hψ⟩ ↦ ?_⟩
  · exact hM.mp_derives (.cpc (.and_left φ ψ)) hand
  · exact hM.mp_derives (.cpc (.and_right φ ψ)) hand
  · exact hM.mp (hM.mp_derives (.cpc (.and_intro φ ψ)) hφ) hψ

/-- Disjunction membership in an `IsMCS`: `φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M`. -/
theorem IsMCS.or_mem_iff {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    (φ ψ : ModalFormula K) : φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  refine ⟨fun hor ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    have h1 : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hnot.1
    have h2 : ψ.neg ∈ M := (hM.neg_mem_iff ψ).mpr hnot.2
    refine hM.consistent ⟨[φ.or ψ, φ.neg, ψ.neg], fun χ hχ ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl <;> assumption
    · refine of_propTaut (fun v ↦ ?_)
      simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, eval_toPropForm_imp,
        eval_toPropForm_and, eval_toPropForm_or, eval_toPropForm_neg, eval_toPropForm_top,
        eval_toPropForm_bot]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl
  · rcases h with hφ | hψ
    · exact hM.mp_derives (.cpc (.or_left φ ψ)) hφ
    · exact hM.mp_derives (.cpc (.or_right φ ψ)) hψ

/-- Implication membership in an `IsMCS`: `φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M)`. -/
theorem IsMCS.imp_mem_iff {M : Set (ModalFormula K)} (hM : IsMCS Ax M)
    (φ ψ : ModalFormula K) : φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  rw [ModalFormula.imp_def, hM.or_mem_iff, hM.neg_mem_iff, imp_iff_not_or]

end ConsistencyAndLindenbaum

section CanonicalModel

variable {K : Type u}

/-- Canonical worlds for `ModalDerives Ax`: maximal `Ax`-consistent sets of modal formulas. -/
@[expose, nolint defsWithUnderscore]
def CanonicalWorld (Ax : Set (ModalFormula K)) : Type u :=
  { M : Set (ModalFormula K) // IsMCS Ax M }

/-- Canonical accessibility relation on `CanonicalWorld Ax`: `(M, N) ∈ canonicalRel Ax` iff every
necessity formula $\Box \varphi \in M$ satisfies $\varphi \in N$. -/
@[expose, nolint defsWithUnderscore]
def canonicalRel (Ax : Set (ModalFormula K)) :
    SetRel (CanonicalWorld Ax) (CanonicalWorld Ax) :=
  { p | ∀ φ : ModalFormula K, φ.box ∈ p.1.1 → φ ∈ p.2.1 }

/-- Definitional expansion of `ModalDerives.canonicalRel`. -/
lemma canonicalRel_def (Ax : Set (ModalFormula K)) :
    canonicalRel Ax = { p | ∀ φ : ModalFormula K, φ.box ∈ p.1.1 → φ ∈ p.2.1 } :=
  rfl

/-- Membership characterization for `ModalDerives.canonicalRel`. -/
@[simp] theorem mem_canonicalRel_iff {Ax : Set (ModalFormula K)}
    {M N : CanonicalWorld Ax} :
    (M, N) ∈ canonicalRel Ax ↔ ∀ φ : ModalFormula K, φ.box ∈ M.1 → φ ∈ N.1 :=
  Iff.rfl

/-- The canonical accessibility relation is reflexive via axiom `T` (`axT`). -/
instance instIsReflCanonicalRel (Ax : Set (ModalFormula K)) :
    (canonicalRel Ax).IsRefl where
  refl M := mem_canonicalRel_iff.mpr fun φ hbox ↦
    M.2.mp (M.2.mem_of_derives (.axT φ)) hbox

/-- The canonical accessibility relation is transitive via axiom `4` (`ax4`). -/
instance instIsTransCanonicalRel (Ax : Set (ModalFormula K)) :
    (canonicalRel Ax).IsTrans where
  trans M _ _ hMN hNP := mem_canonicalRel_iff.mpr fun φ hbox ↦
    (mem_canonicalRel_iff.mp hNP) φ
      ((mem_canonicalRel_iff.mp hMN) φ.box (M.2.mp_derives (.ax4 φ) hbox))

/-- Canonical atomic valuation on `CanonicalWorld Ax`: $M \in V(k) \iff p_k \in M$. -/
@[expose, nolint defsWithUnderscore]
def canonicalVal (Ax : Set (ModalFormula K)) (k : K) : Set (CanonicalWorld Ax) :=
  { M | ModalFormula.var k ∈ M.1 }

/-- Definitional expansion of `ModalDerives.canonicalVal`. -/
lemma canonicalVal_def (Ax : Set (ModalFormula K)) (k : K) :
    canonicalVal Ax k = { M | ModalFormula.var k ∈ M.1 } :=
  rfl

/-- Membership characterization for `ModalDerives.canonicalVal`. -/
@[simp] theorem mem_canonicalVal_iff {Ax : Set (ModalFormula K)} {k : K}
    {M : CanonicalWorld Ax} :
    M ∈ canonicalVal Ax k ↔ ModalFormula.var k ∈ M.1 :=
  Iff.rfl

/-- Canonical existence lemma: if $\Box \varphi \notin M$, then there exists a canonical successor
$N$ of $M$ such that $\varphi \notin N$. -/
theorem existence_lemma {Ax : Set (ModalFormula K)} (M : CanonicalWorld Ax)
    {φ : ModalFormula K} (hnot : φ.box ∉ M.1) :
    ∃ N : CanonicalWorld Ax, (M, N) ∈ canonicalRel Ax ∧ φ ∉ N.1 := by
  let unboxM : Set (ModalFormula K) := { ψ | ψ.box ∈ M.1 }
  have hcon : Consistent Ax (insert φ.neg unboxM) := by
    apply consistent_insert_neg_of_not_exists_conjList_imp
    rintro ⟨l, hl, hder⟩
    have hboxDer : ModalDerives Ax
        ((ModalFormula.conjList (l.map ModalFormula.box)).imp φ.box) :=
      box_conjList_imp_box hder
    have hmem : ∀ χ ∈ l.map ModalFormula.box, χ ∈ M.1 := by
      intro χ hχ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
      exact hl ψ hψ
    exact hnot (M.2.mem_of_conjList_imp hmem hboxDer)
  obtain ⟨N, hsub, hN⟩ := lindenbaum hcon
  refine ⟨⟨N, hN⟩, mem_canonicalRel_iff.mpr fun ψ hbox ↦ ?_, ?_⟩
  · exact hsub (Set.mem_insert_of_mem φ.neg hbox)
  · exact (hN.neg_mem_iff φ).mp (hsub (Set.mem_insert φ.neg unboxM))

/-- Canonical truth lemma: for every modal formula $\varphi$ and canonical world $M$,
satisfaction in the canonical model coincides with membership in $M$. -/
theorem truth_lemma (Ax : Set (ModalFormula K)) (φ : ModalFormula K)
    (M : CanonicalWorld Ax) :
    φ.Satisfies (canonicalRel Ax) (canonicalVal Ax) M ↔ φ ∈ M.1 := by
  induction φ generalizing M with
  | var k => exact ModalFormula.satisfies_var.trans mem_canonicalVal_iff
  | top => exact iff_of_true (ModalFormula.satisfies_top _ _ M) M.2.top_mem
  | bot => exact iff_of_false (ModalFormula.satisfies_bot _ _ M) M.2.bot_not_mem
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [ModalFormula.satisfies_and, M.2.and_mem_iff]
    exact and_congr (ih₁ M) (ih₂ M)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    rw [ModalFormula.satisfies_or, M.2.or_mem_iff]
    exact or_congr (ih₁ M) (ih₂ M)
  | neg ψ ih =>
    rw [ModalFormula.satisfies_neg, M.2.neg_mem_iff]
    exact not_congr (ih M)
  | box ψ ih =>
    rw [ModalFormula.satisfies_box]
    refine ⟨fun hsat ↦ ?_, fun hbox N hMN ↦ (ih N).mpr ((mem_canonicalRel_iff.mp hMN) ψ hbox)⟩
    by_contra hnot
    obtain ⟨N, hMN, hN⟩ := existence_lemma M hnot
    exact hN ((ih N).mp (hsat N hMN))
  | dia ψ ih =>
    rw [ModalFormula.satisfies_dia]
    refine ⟨fun ⟨N, hMN, hsat⟩ ↦ ?_, fun hdia ↦ ?_⟩
    · have hψN : ψ ∈ N.1 := (ih N).mp hsat
      by_contra hnot
      have hnegDia : ψ.dia.neg ∈ M.1 := (M.2.neg_mem_iff ψ.dia).mpr hnot
      have hstep : ModalDerives Ax (ψ.dia.neg.imp ψ.neg.box) :=
        .mp (of_propTaut (fun v ↦ by
          simp only [eval_toPropForm_imp, eval_toPropForm_neg]
          cases (toPropForm ψ.dia).eval v <;>
            cases (toPropForm ψ.neg.box).eval v <;> rfl)) (.axDia_mpr ψ)
      have hbox : ψ.neg.box ∈ M.1 := M.2.mp_derives hstep hnegDia
      have hnegN : ψ.neg ∈ N.1 := (mem_canonicalRel_iff.mp hMN) ψ.neg hbox
      exact ((N.2.neg_mem_iff ψ).mp hnegN) hψN
    · have hnotBox : ψ.neg.box ∉ M.1 := by
        intro hbox
        have hnegBox : ψ.neg.box.neg ∈ M.1 := M.2.mp_derives (.axDia_mp ψ) hdia
        exact ((M.2.neg_mem_iff ψ.neg.box).mp hnegBox) hbox
      obtain ⟨N, hMN, hnotN⟩ := existence_lemma M hnotBox
      have hψN : ψ ∈ N.1 := by
        by_contra hnotψ
        exact hnotN ((N.2.neg_mem_iff ψ).mpr hnotψ)
      exact ⟨N, hMN, (ih N).mpr hψN⟩

/-- Every `ModalDerives Ax`-provable formula holds in the canonical model for `Ax`. -/
theorem canonicalModel_validInModel_of_derives {Ax : Set (ModalFormula K)}
    {ψ : ModalFormula K} (h : ModalDerives Ax ψ) :
    ψ.ValidInModel (canonicalRel Ax) (canonicalVal Ax) :=
  fun M ↦ (truth_lemma Ax ψ M).mpr (M.2.mem_of_derives h)

/-- Every axiom `ψ ∈ Ax` is model-valid on the canonical model for `Ax`. -/
theorem canonicalModel_validInModel_ax (Ax : Set (ModalFormula K)) :
    ∀ ψ ∈ Ax, ψ.ValidInModel (canonicalRel Ax) (canonicalVal Ax) :=
  fun _ hψ ↦ canonicalModel_validInModel_of_derives (.ax_mem hψ)

/-- Any consistent axiom extension `Ax` admits at least one canonical world. -/
theorem canonicalWorld_nonempty_of_consistent {Ax : Set (ModalFormula K)}
    {Γ : Set (ModalFormula K)} (hΓ : Consistent Ax Γ) :
    Nonempty (CanonicalWorld Ax) :=
  let ⟨M, _, hM⟩ := lindenbaum hΓ
  ⟨⟨M, hM⟩⟩

/-- The S4 canonical model (`Ax = ∅`) has a nonempty world carrier. -/
instance instNonemptyCanonicalWorldS4 :
    Nonempty (CanonicalWorld (∅ : Set (ModalFormula K))) :=
  canonicalWorld_nonempty_of_consistent s4_consistent

end CanonicalModel

end ModalDerives

section Completeness

/-- Strong canonical-model completeness for `ModalDerives Ax`: if every canonical world satisfying
all formulas in `Γ` also satisfies `φ`, then a finite conjunction of elements of `Γ` derives `φ`
in `ModalDerives Ax`. -/
theorem modal_canon_semEntails_iff {K : Type u} (Ax : Set (ModalFormula K))
    (Γ : Set (ModalFormula K)) (φ : ModalFormula K) :
    (∀ M : ModalDerives.CanonicalWorld Ax,
        (∀ γ ∈ Γ, γ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) M) →
          φ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) M) ↔
      ∃ l : List (ModalFormula K), (∀ γ ∈ l, γ ∈ Γ) ∧
        ModalDerives Ax ((ModalFormula.conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hlΓ, hder⟩ M hMΓ ↦ ?_⟩
  · by_contra hnot
    have hcon : ModalDerives.Consistent Ax (insert φ.neg Γ) :=
      ModalDerives.consistent_insert_neg_of_not_exists_conjList_imp hnot
    obtain ⟨M, hsub, hM⟩ := ModalDerives.lindenbaum hcon
    let w : ModalDerives.CanonicalWorld Ax := ⟨M, hM⟩
    have hwΓ : ∀ γ ∈ Γ,
        γ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) w := by
      intro γ hγ
      exact (ModalDerives.truth_lemma Ax γ w).mpr (hsub (Set.mem_insert_of_mem φ.neg hγ))
    have hφ : φ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) w :=
      h w hwΓ
    have hφM : φ ∈ w.1 := (ModalDerives.truth_lemma Ax φ w).mp hφ
    have hnegM : φ.neg ∈ w.1 := hsub (Set.mem_insert φ.neg Γ)
    exact ((w.2.neg_mem_iff φ).mp hnegM) hφM
  · have hmod := ModalDerives.canonicalModel_validInModel_of_derives hder M
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_conjList] at hmod
    exact hmod (fun γ hγ ↦ hMΓ γ (hlΓ γ hγ))

/-- Canonical-model completeness for `ModalDerives Ax`: any formula valid in the canonical model
for `Ax` is derivable in `ModalDerives Ax`. -/
theorem modal_canon_complete {K : Type u} (Ax : Set (ModalFormula K)) {φ : ModalFormula K}
    (h : φ.ValidInModel (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax)) :
    ModalDerives Ax φ := by
  have hsem : ∀ M : ModalDerives.CanonicalWorld Ax,
      (∀ γ ∈ (∅ : Set (ModalFormula K)),
        γ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) M) →
        φ.Satisfies (ModalDerives.canonicalRel Ax) (ModalDerives.canonicalVal Ax) M :=
    fun M _ ↦ h M
  obtain ⟨l, hl, hder⟩ := (modal_canon_semEntails_iff Ax ∅ φ).mp hsem
  cases l with
  | nil => exact .mp hder (.cpc .top_intro)
  | cons γ _ => exact False.elim (hl γ List.mem_cons_self)

/-- Model-validity completeness for `S4Derives` with respect to reflexive-transitive Kripke
models in universe `Type u`. -/
theorem s4_complete_of_validInModel {K : Type u} {φ : ModalFormula K} :
    (∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (V : K → Set W),
      φ.ValidInModel R V) → S4Derives φ :=
  fun h ↦ modal_canon_complete (∅ : Set (ModalFormula K))
    (h (ModalDerives.CanonicalWorld (∅ : Set (ModalFormula K)))
      (ModalDerives.canonicalRel ∅) (ModalDerives.canonicalVal ∅))

/-- Frame completeness for `S4Derives` with respect to reflexive-transitive Kripke frames in
universe `Type u`. -/
theorem s4_complete {K : Type u} {φ : ModalFormula K} :
    (∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans], φ.ValidOnFrame R) → S4Derives φ :=
  fun h ↦ s4_complete_of_validInModel (fun W R _ _ V ↦ h W R V)

/-- Strong soundness and completeness for `S4` relative to arbitrary assumption sets `Γ`:
semantic entailment over reflexive-transitive frames holds iff a finite conjunction of elements
of `Γ` implies `φ` in `S4Derives`. -/
theorem s4_semEntails_iff_exists_conjList {K : Type u} (Γ : Set (ModalFormula K))
    (φ : ModalFormula K) :
    (∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (V : K → Set W) (w : W),
        (∀ γ ∈ Γ, γ.Satisfies R V w) → φ.Satisfies R V w) ↔
      (∃ l : List (ModalFormula K), (∀ γ ∈ l, γ ∈ Γ) ∧
        S4Derives ((ModalFormula.conjList l).imp φ)) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hlΓ, hder⟩ W R _ _ V w hwΓ ↦ ?_⟩
  · exact (modal_canon_semEntails_iff (∅ : Set (ModalFormula K)) Γ φ).mp
      (fun M hMΓ ↦ h (ModalDerives.CanonicalWorld (∅ : Set (ModalFormula K)))
        (ModalDerives.canonicalRel ∅) (ModalDerives.canonicalVal ∅) M hMΓ)
  · have hmod := S4Derives.validInModel R V hder w
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_conjList] at hmod
    exact hmod (fun γ hγ ↦ hwΓ γ (hlΓ γ hγ))

/-- Soundness and completeness for `S4` relative to finite lists of assumptions `l`, bridging
semantic entailment to `S4Derives ((ModalFormula.conjList l).imp φ)`. -/
theorem s4_semEntails_list_iff {K : Type u} (l : List (ModalFormula K)) (φ : ModalFormula K) :
    (∀ (W : Type u) (R : SetRel W W) [R.IsRefl] [R.IsTrans] (V : K → Set W) (w : W),
        (∀ γ ∈ l, γ.Satisfies R V w) → φ.Satisfies R V w) ↔
      S4Derives ((ModalFormula.conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun hder W R _ _ V w hwl ↦ ?_⟩
  · obtain ⟨l', hl', hder⟩ := (s4_semEntails_iff_exists_conjList { γ | γ ∈ l } φ).mp h
    exact ModalDerives.imp_trans
      (ModalDerives.conjList_imp_conjList_of_subset (fun γ hγ ↦ hl' γ hγ)) hder
  · have hmod := S4Derives.validInModel R V hder w
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_conjList] at hmod
    exact hmod hwl

end Completeness

end Papers.arxiv_2608_07203
