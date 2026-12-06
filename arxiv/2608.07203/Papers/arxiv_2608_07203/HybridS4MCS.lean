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

public import Papers.arxiv_2608_07203.HybridTranslations
import Mathlib.Order.Zorn

/-!
# Nominal Renaming and Maximal Consistent Sets for Hybrid S4

This module develops cross-type nominal renaming (`HyModalFormula.mapNom`,
`HyS4Derives.mapNom_elim`) and Lindenbaum maximal consistent set theory (`HyS4Derives.Consistent`,
`HyS4Derives.IsMCS`, `HyS4Derives.lindenbaum`) for axiomatic Hybrid S4 (`HyS4Derives`), supporting
the Henkin completeness proof in `HybridCompleteness`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `HyModalFormula.mapNom`, `HyModalFormula.satisfies_mapNom`, `HyS4Derives.mapNom_elim`:
  cross-type nominal renaming functor and pullback of `HyS4Derives` derivations along arbitrary
  maps into an infinite nominal type `N`.
- `HyS4Derives.Consistent`, `HyS4Derives.IsMCS`, `HyS4Derives.lindenbaum`: syntactic consistency,
  maximal consistent sets, and Zorn-based Lindenbaum extension for `HyS4Derives`.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, Theorem 6.1, L865–875, and Appendix A.2):
  syntactic renaming and maximal consistent set machinery for $\mathbf{S4}_{\mathcal{H}(@)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section CrossTypeNominalRenaming

variable {K : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Map nominals of a `HyModalFormula K N₁` along `g : N₁ → N₂`. -/
@[expose, nolint defsWithUnderscore]
def HyModalFormula.mapNom (g : N₁ → N₂) :
    HyModalFormula K N₁ → HyModalFormula K N₂
  | .var k => .var k
  | .nom i => .nom (g i)
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (φ.mapNom g).and (ψ.mapNom g)
  | .or φ ψ => (φ.mapNom g).or (ψ.mapNom g)
  | .neg φ => (φ.mapNom g).neg
  | .box φ => (φ.mapNom g).box
  | .dia φ => (φ.mapNom g).dia
  | .at i φ => .at (g i) (φ.mapNom g)

namespace HyModalFormula

@[simp] lemma mapNom_var (g : N₁ → N₂) (k : K) :
    (var k : HyModalFormula K N₁).mapNom g = .var k := rfl
@[simp] lemma mapNom_nom (g : N₁ → N₂) (i : N₁) :
    (nom i : HyModalFormula K N₁).mapNom g = .nom (g i) := rfl
@[simp] lemma mapNom_top (g : N₁ → N₂) :
    (top : HyModalFormula K N₁).mapNom g = .top := rfl
@[simp] lemma mapNom_bot (g : N₁ → N₂) :
    (bot : HyModalFormula K N₁).mapNom g = .bot := rfl
@[simp] lemma mapNom_and (g : N₁ → N₂) (φ ψ : HyModalFormula K N₁) :
    (φ.and ψ).mapNom g = (φ.mapNom g).and (ψ.mapNom g) := rfl
@[simp] lemma mapNom_or (g : N₁ → N₂) (φ ψ : HyModalFormula K N₁) :
    (φ.or ψ).mapNom g = (φ.mapNom g).or (ψ.mapNom g) := rfl
@[simp] lemma mapNom_neg (g : N₁ → N₂) (φ : HyModalFormula K N₁) :
    φ.neg.mapNom g = (φ.mapNom g).neg := rfl
@[simp] lemma mapNom_box (g : N₁ → N₂) (φ : HyModalFormula K N₁) :
    φ.box.mapNom g = (φ.mapNom g).box := rfl
@[simp] lemma mapNom_dia (g : N₁ → N₂) (φ : HyModalFormula K N₁) :
    φ.dia.mapNom g = (φ.mapNom g).dia := rfl
@[simp] lemma mapNom_at (g : N₁ → N₂) (i : N₁) (φ : HyModalFormula K N₁) :
    (HyModalFormula.at i φ).mapNom g = .at (g i) (φ.mapNom g) := rfl
@[simp] lemma mapNom_imp (g : N₁ → N₂) (φ ψ : HyModalFormula K N₁) :
    (φ.imp ψ).mapNom g = (φ.mapNom g).imp (ψ.mapNom g) := rfl
@[simp] lemma mapNom_iff (g : N₁ → N₂) (φ ψ : HyModalFormula K N₁) :
    (φ.iff ψ).mapNom g = (φ.mapNom g).iff (ψ.mapNom g) := rfl

/-- Mapping along `id` fixes every `HyModalFormula`. -/
@[simp] theorem mapNom_id (φ : HyModalFormula K N₁) : φ.mapNom id = φ := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- Functoriality of `HyModalFormula.mapNom` under composition. -/
theorem mapNom_comp {N₃ : Type*} (g₂ : N₂ → N₃) (g₁ : N₁ → N₂)
    (φ : HyModalFormula K N₁) :
    φ.mapNom (g₂ ∘ g₁) = (φ.mapNom g₁).mapNom g₂ := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- `mapNom g` composes with internal substitution `subst σ` via `g ∘ σ`. -/
theorem mapNom_subst (g : N₁ → N₂) (σ : N₁ → N₁) (φ : HyModalFormula K N₁) :
    (φ.subst σ).mapNom g = φ.mapNom (g ∘ σ) := by
  induction φ with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» _ _ ih => simp [ih]

/-- `mapNom` depends only on the values of `g` on nominals occurring in `φ`. -/
theorem mapNom_congr_nom {g₁ g₂ : N₁ → N₂} {φ : HyModalFormula K N₁}
    (h : ∀ j : N₁, φ.OccursNom j → g₁ j = g₂ j) :
    φ.mapNom g₁ = φ.mapNom g₂ := by
  induction φ with
  | var _ | top | bot => rfl
  | nom i => simp only [mapNom_nom, h i rfl]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih | box _ ih | dia _ ih => simp [ih h]
  | «at» i _ ih =>
    simp [h i (Or.inl rfl), ih (fun j hj ↦ h j (Or.inr hj))]

/-- Nominal occurrence in `φ.mapNom g` implies existence of a nominal in `φ` mapped to `k`. -/
theorem occursNom_mapNom (g : N₁ → N₂) (φ : HyModalFormula K N₁) (k : N₂) :
    (φ.mapNom g).OccursNom k ↔ ∃ j : N₁, φ.OccursNom j ∧ g j = k := by
  induction φ with
  | var _ | top | bot => simp
  | nom i => simp [eq_comm]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [mapNom_and, mapNom_or, occursNom_and, occursNom_or, ih1, ih2]
    exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hk⟩ ↦ ⟨j, Or.inl hj, hk⟩)
      (fun ⟨j, hj, hk⟩ ↦ ⟨j, Or.inr hj, hk⟩),
      fun ⟨j, hj, hk⟩ ↦ hj.elim (fun h ↦ Or.inl ⟨j, h, hk⟩) (fun h ↦ Or.inr ⟨j, h, hk⟩)⟩
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | «at» i _ ih =>
    simp only [mapNom_at, occursNom_at, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, rfl | hj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, rfl⟩

/-- Satisfaction of `φ.mapNom g` coincides with satisfaction of `φ` under `ρ ∘ g`. -/
theorem satisfies_mapNom {W : Type*} (R : SetRel W W) (V : K → Set W) (ρ : N₂ → W)
    (g : N₁ → N₂) (w : W) (φ : HyModalFormula K N₁) :
    (φ.mapNom g).Satisfies R V ρ w ↔ φ.Satisfies R V (ρ ∘ g) w := by
  induction φ generalizing w with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | or _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | neg _ ih => simp [ih w]
  | box _ ih =>
    simp only [mapNom_box, satisfies_box]
    exact forall₂_congr fun v _ ↦ ih v
  | dia _ ih =>
    simp only [mapNom_dia, satisfies_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v
  | «at» i _ ih =>
    simp only [mapNom_at, satisfies_at, Function.comp_apply]
    exact ih (ρ (g i))

/-- Finite conjunction of a list of `HyModalFormula K N₁` formulas. -/
@[expose, nolint defsWithUnderscore]
def conjList : List (HyModalFormula K N₁) → HyModalFormula K N₁
  | [] => .top
  | φ :: tl => φ.and (conjList tl)

@[simp] lemma conjList_nil : conjList ([] : List (HyModalFormula K N₁)) = .top := rfl
@[simp] lemma conjList_cons (φ : HyModalFormula K N₁) (l : List (HyModalFormula K N₁)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl

@[simp] theorem mapNom_conjList (g : N₁ → N₂) (l : List (HyModalFormula K N₁)) :
    (conjList l).mapNom g = conjList (l.map (mapNom g)) := by
  induction l with
  | nil => rfl
  | cons φ tl ih => simp [ih]

end HyModalFormula

private lemma classicalAxiom_mapNom {K : Type u} {N₁ : Type v} {N₂ : Type w}
    (g : N₁ → N₂) {φ : HyModalFormula K N₁}
    (hc : ClassicalAxiom .top .bot .neg .and .or φ) :
    ClassicalAxiom .top .bot .neg .and .or (φ.mapNom g) := by
  cases hc with
  | k a b => exact .k (a.mapNom g) (b.mapNom g)
  | s a b c => exact .s (a.mapNom g) (b.mapNom g) (c.mapNom g)
  | dne a => exact .dne (a.mapNom g)
  | top_intro => exact .top_intro
  | bot_elim a => exact .bot_elim (a.mapNom g)
  | and_intro a b => exact .and_intro (a.mapNom g) (b.mapNom g)
  | and_left a b => exact .and_left (a.mapNom g) (b.mapNom g)
  | and_right a b => exact .and_right (a.mapNom g) (b.mapNom g)
  | or_left a b => exact .or_left (a.mapNom g) (b.mapNom g)
  | or_right a b => exact .or_right (a.mapNom g) (b.mapNom g)
  | or_elim a b c => exact .or_elim (a.mapNom g) (b.mapNom g) (c.mapNom g)
  | neg_imp a => exact .neg_imp (a.mapNom g)
  | imp_neg a => exact .imp_neg (a.mapNom g)

private lemma exists_fresh_hyNom {N : Type*} [Infinite N] {s : Set N} (hs : s.Finite) :
    ∃ k : N, k ∉ s := by
  have hdiff : ((Set.univ : Set N) \ s).Infinite := Set.infinite_univ.sdiff hs
  obtain ⟨k, _, hk⟩ := hdiff.nonempty
  exact ⟨k, hk⟩

/-- Pullback of a base `HyS4Derives` derivation along any nominal renaming `g : N₁ → N₂` into
an infinite nominal type `N₂`, refreshing bound nominals in `name` and `boundedGen`. -/
theorem HyS4Derives.mapNom_elim {K : Type u} {N₁ : Type v} {N₂ : Type w} [Infinite N₂]
    {φ : HyModalFormula K N₁} (h : HyS4Derives φ) (g : N₁ → N₂) :
    HyS4Derives (φ.mapNom g) := by
  induction h generalizing g with
  | cpc hc => exact .cpc (classicalAxiom_mapNom g hc)
  | ax_mem hm => exact False.elim hm
  | axK a b => exact .axK (a.mapNom g) (b.mapNom g)
  | axDia_mp a => exact .axDia_mp (a.mapNom g)
  | axDia_mpr a => exact .axDia_mpr (a.mapNom g)
  | axAtK i a b => exact .axAtK (g i) (a.mapNom g) (b.mapNom g)
  | axAtNeg i a => exact .axAtNeg (g i) (a.mapNom g)
  | axAtSelf i => exact .axAtSelf (g i)
  | axAtIdemp i j a => exact .axAtIdemp (g i) (g j) (a.mapNom g)
  | axNomAgree i a => exact .axNomAgree (g i) (a.mapNom g)
  | axDiaAt i a => exact .axDiaAt (g i) (a.mapNom g)
  | axReflNom i => exact .axReflNom (g i)
  | axTransNom i j k => exact .axTransNom (g i) (g j) (g k)
  | mp _ _ ih1 ih2 => exact .mp (ih1 g) (ih2 g)
  | subst σ _ ih =>
    rw [HyModalFormula.mapNom_subst]
    exact ih (g ∘ σ)
  | nec _ ih => exact .nec (ih g)
  | genAt i _ ih => exact .genAt (g i) (ih g)
  | @name i α hn _ ih =>
    classical
    obtain ⟨i', hi'⟩ := exists_fresh_hyNom (α.mapNom g).finite_occursNom
    let g' : N₁ → N₂ := Function.update g i i'
    have hα : α.mapNom g' = α.mapNom g := HyModalFormula.mapNom_congr_nom fun m hm ↦ by
      have hne : m ≠ i := fun hEq ↦ hn (hEq ▸ hm)
      simp [g', hne]
    have hder : HyS4Derives (.at i' (α.mapNom g)) := by
      simpa [g', hα] using ih g'
    exact .name hi' hder
  | @boundedGen i j α hne hn _ ih =>
    classical
    obtain ⟨j', hj'⟩ := exists_fresh_hyNom
      ((Set.finite_singleton (g i)).union (α.mapNom g).finite_occursNom)
    have hj'_ne : j' ≠ g i := fun hEq ↦ hj' (Or.inl hEq)
    have hj'_occ : ¬ (α.mapNom g).OccursNom j' := fun hmem ↦ hj' (Or.inr hmem)
    let g' : N₁ → N₂ := Function.update g j j'
    have hgi : g' i = g i := by simp [g', hne.symm]
    have hα : α.mapNom g' = α.mapNom g := HyModalFormula.mapNom_congr_nom fun m hm ↦ by
      have hmne : m ≠ j := fun hEq ↦ hn (hEq ▸ hm)
      simp [g', hmne]
    have hder :
        HyS4Derives ((HyModalFormula.at (g i) (.dia (.nom j'))).imp (.at j' (α.mapNom g))) := by
      simpa [g', hgi, hα] using ih g'
    exact .boundedGen hj'_ne hj'_occ hder

end CrossTypeNominalRenaming

section HybridS4MCS

namespace HyS4Derives

variable {K : Type u} {N : Type v}

/-- Formula `ψ` appearing in `l` is implied in `HyS4Derives` by `conjList l`. -/
theorem conjList_imp_mem {l : List (HyModalFormula K N)} {ψ : HyModalFormula K N}
    (h : ψ ∈ l) : HyS4Derives ((HyModalFormula.conjList l).imp ψ) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons χ tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact .cpc (.and_left _ _)
    · exact HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) (ih htl)

/-- Subset inclusion on formula lists induces implication between finite conjunctions. -/
theorem conjList_imp_conjList_of_subset {l₁ l₂ : List (HyModalFormula K N)}
    (hsub : ∀ ψ ∈ l₁, ψ ∈ l₂) :
    HyS4Derives ((HyModalFormula.conjList l₂).imp (HyModalFormula.conjList l₁)) := by
  induction l₁ with
  | nil =>
    exact HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyModalFormula.conjList_nil, HyS4ExtDerives.eval_toPropForm_imp,
        HyS4ExtDerives.eval_toPropForm_top]
      cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList l₂)).eval v <;> rfl
  | cons ψ tl ih =>
    exact HyS4ExtDerives.imp_and (conjList_imp_mem (hsub ψ List.mem_cons_self))
      (ih fun χ hχ ↦ hsub χ (List.mem_cons_of_mem ψ hχ))

/-- Syntactic consistency of a set `Γ : Set (HyModalFormula K N)` for `HyS4Derives`. -/
@[expose, nolint defsWithUnderscore]
def Consistent (Γ : Set (HyModalFormula K N)) : Prop :=
  ¬ ∃ l : List (HyModalFormula K N), (∀ ψ ∈ l, ψ ∈ Γ) ∧
    HyS4Derives ((HyModalFormula.conjList l).imp .bot)

/-- A set `M : Set (HyModalFormula K N)` is a maximal consistent set (`IsMCS`) for
`HyS4Derives`. -/
@[expose, nolint defsWithUnderscore]
def IsMCS (M : Set (HyModalFormula K N)) : Prop :=
  Consistent M ∧ ∀ φ : HyModalFormula K N, Consistent (insert φ M) → φ ∈ M

private lemma exists_conjList_imp_of_not_consistent_insert {Γ : Set (HyModalFormula K N)}
    {φ : HyModalFormula K N} (h : ¬ Consistent (insert φ Γ)) :
    ∃ l : List (HyModalFormula K N), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      HyS4Derives ((HyModalFormula.conjList l).imp φ.neg) := by
  classical
  rw [Consistent, not_not] at h
  obtain ⟨l, hl, hder⟩ := h
  let l' : List (HyModalFormula K N) := l.filter (fun ψ ↦ decide (ψ ≠ φ))
  refine ⟨l', fun ψ hψ ↦ ?_, ?_⟩
  · have hf := List.mem_filter.mp hψ
    have hne : ψ ≠ φ := by simpa using hf.2
    exact (Set.mem_insert_iff.mp (hl ψ hf.1)).resolve_left hne
  · have hsub : ∀ ψ ∈ l, ψ ∈ φ :: l' := fun ψ hψ ↦ by
      by_cases hEq : ψ = φ
      · exact hEq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem φ (List.mem_filter.mpr ⟨hψ, by simpa using hEq⟩)
    have h1 : HyS4Derives ((HyModalFormula.conjList (φ :: l')).imp .bot) :=
      HyS4ExtDerives.imp_trans (conjList_imp_conjList_of_subset hsub) hder
    have step : HyS4Derives
        (((HyModalFormula.conjList (φ :: l')).imp .bot).imp
          ((HyModalFormula.conjList l').imp φ.neg)) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyModalFormula.conjList_cons, HyS4ExtDerives.eval_toPropForm_imp,
          HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_bot,
          HyS4ExtDerives.eval_toPropForm_neg]
        cases (HyS4ExtDerives.toPropForm φ).eval v <;>
          cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList l')).eval v <;> rfl
    exact .mp step h1

private lemma exists_conjList_imp_of_not_consistent_insert_neg {Γ : Set (HyModalFormula K N)}
    {φ : HyModalFormula K N} (h : ¬ Consistent (insert φ.neg Γ)) :
    ∃ l : List (HyModalFormula K N), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      HyS4Derives ((HyModalFormula.conjList l).imp φ) := by
  obtain ⟨l, hl, hder⟩ := exists_conjList_imp_of_not_consistent_insert h
  refine ⟨l, hl, .mp (HyS4ExtDerives.of_propTaut fun v ↦ ?_) hder⟩
  simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg]
  cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList l)).eval v <;>
    cases (HyS4ExtDerives.toPropForm φ).eval v <;> rfl

/-- Every consistent set `Γ` remains consistent upon adjoining either `φ` or `φ.neg`. -/
theorem Consistent.insert_or_insert_neg {Γ : Set (HyModalFormula K N)} (hΓ : Consistent Γ)
    (φ : HyModalFormula K N) : Consistent (insert φ Γ) ∨ Consistent (insert φ.neg Γ) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨l₁, hl₁, hder₁⟩ := exists_conjList_imp_of_not_consistent_insert h.1
  obtain ⟨l₂, hl₂, hder₂⟩ := exists_conjList_imp_of_not_consistent_insert_neg h.2
  refine hΓ ⟨l₁ ++ l₂, fun ψ hψ ↦ (List.mem_append.mp hψ).elim (hl₁ ψ) (hl₂ ψ), ?_⟩
  have hc₁ : HyS4Derives ((HyModalFormula.conjList (l₁ ++ l₂)).imp φ.neg) :=
    HyS4ExtDerives.imp_trans
      (conjList_imp_conjList_of_subset fun ψ hψ ↦ List.mem_append_left l₂ hψ) hder₁
  have hc₂ : HyS4Derives ((HyModalFormula.conjList (l₁ ++ l₂)).imp φ) :=
    HyS4ExtDerives.imp_trans
      (conjList_imp_conjList_of_subset fun ψ hψ ↦ List.mem_append_right l₁ hψ) hder₂
  have step : HyS4Derives
      (((HyModalFormula.conjList (l₁ ++ l₂)).imp φ.neg).imp
        (((HyModalFormula.conjList (l₁ ++ l₂)).imp φ).imp
          ((HyModalFormula.conjList (l₁ ++ l₂)).imp .bot))) :=
    HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_neg,
        HyS4ExtDerives.eval_toPropForm_bot]
      cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList (l₁ ++ l₂))).eval v <;>
        cases (HyS4ExtDerives.toPropForm φ).eval v <;> rfl
  exact .mp (.mp step hc₁) hc₂

private lemma exists_mem_chain_of_hyList {c : Set (Set (HyModalFormula K N))}
    (hc : IsChain (· ⊆ ·) c) {y : Set (HyModalFormula K N)} (hy : y ∈ c) :
    ∀ l : List (HyModalFormula K N), (∀ ψ ∈ l, ψ ∈ ⋃₀ c) →
      ∃ S ∈ c, ∀ ψ ∈ l, ψ ∈ S := by
  intro l
  induction l with
  | nil => intro _; exact ⟨y, hy, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons ψ tl ih =>
    intro hl
    obtain ⟨S₁, hS₁, hψS₁⟩ := hl ψ List.mem_cons_self
    obtain ⟨S₂, hS₂, htlS₂⟩ := ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)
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

/-- Lindenbaum extension lemma for `HyS4Derives` via Zorn's lemma. -/
theorem lindenbaum {Γ : Set (HyModalFormula K N)} (hΓ : Consistent Γ) :
    ∃ M : Set (HyModalFormula K N), Γ ⊆ M ∧ IsMCS M := by
  let S : Set (Set (HyModalFormula K N)) := { Δ | Consistent Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ c, Δ ⊆ ub := by
    rintro c hcS hc ⟨y, hy⟩
    refine ⟨⋃₀ c, ?_, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    rintro ⟨l, hl, hder⟩
    obtain ⟨Δ, hΔ, hlΔ⟩ := exists_mem_chain_of_hyList hc hy l hl
    exact hcS hΔ ⟨l, hlΔ, hder⟩
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ hΓ
  refine ⟨M, hΓM, hmax.prop, fun φ hcon ↦ ?_⟩
  exact hmax.le_of_ge hcon (Set.subset_insert φ M) (Set.mem_insert φ M)

/-- Every formula or its negation belongs to an MCS `M`. -/
theorem IsMCS.mem_or_neg_mem {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    (φ : HyModalFormula K N) : φ ∈ M ∨ φ.neg ∈ M :=
  (hM.1.insert_or_insert_neg φ).imp (hM.2 φ) (hM.2 φ.neg)

/-- Negation membership equivalence for an MCS `M`. -/
theorem IsMCS.neg_mem_iff {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    (φ : HyModalFormula K N) : φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.1 ⟨[φ, φ.neg], fun ψ hψ ↦ ?_, ?_⟩,
    fun hnot ↦ (hM.mem_or_neg_mem φ).resolve_left hnot⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> assumption
  · refine HyS4ExtDerives.of_propTaut fun v ↦ ?_
    simp only [HyModalFormula.conjList_cons, HyModalFormula.conjList_nil,
      HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
      HyS4ExtDerives.eval_toPropForm_top, HyS4ExtDerives.eval_toPropForm_neg,
      HyS4ExtDerives.eval_toPropForm_bot]
    cases (HyS4ExtDerives.toPropForm φ).eval v <;> rfl

/-- MCS closure under derivable implications from finite conjunctions of members. -/
theorem IsMCS.mem_of_conjList_imp {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    {l : List (HyModalFormula K N)} (hl : ∀ ψ ∈ l, ψ ∈ M) {φ : HyModalFormula K N}
    (h : HyS4Derives ((HyModalFormula.conjList l).imp φ)) : φ ∈ M := by
  by_contra hnot
  have hneg : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hnot
  refine hM.1 ⟨φ.neg :: l, fun ψ hψ ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hψ with rfl | htl
    · exact hneg
    · exact hl ψ htl
  · have step : HyS4Derives
        (((HyModalFormula.conjList l).imp φ).imp
          ((HyModalFormula.conjList (φ.neg :: l)).imp .bot)) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyModalFormula.conjList_cons, HyS4ExtDerives.eval_toPropForm_imp,
          HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_neg,
          HyS4ExtDerives.eval_toPropForm_bot]
        cases (HyS4ExtDerives.toPropForm φ).eval v <;>
          cases (HyS4ExtDerives.toPropForm (HyModalFormula.conjList l)).eval v <;> rfl
    exact .mp step h

/-- Every theorem of `HyS4Derives` lies in every MCS `M`. -/
theorem IsMCS.mem_of_derives {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    {φ : HyModalFormula K N} (h : HyS4Derives φ) : φ ∈ M := by
  have himp : HyS4Derives ((HyModalFormula.conjList ([] : List (HyModalFormula K N))).imp φ) :=
    .mp (HyS4ExtDerives.of_propTaut fun v ↦ by
      simp only [HyModalFormula.conjList_nil, HyS4ExtDerives.eval_toPropForm_imp,
        HyS4ExtDerives.eval_toPropForm_top]
      cases (HyS4ExtDerives.toPropForm φ).eval v <;> rfl) h
  exact hM.mem_of_conjList_imp (fun _ hm ↦ False.elim (List.not_mem_nil hm)) himp

/-- MCS closure under modus ponens along derivable implications. -/
theorem IsMCS.mp_derives {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    {φ ψ : HyModalFormula K N} (himp : HyS4Derives (φ.imp ψ)) (hφ : φ ∈ M) : ψ ∈ M :=
  hM.mem_of_conjList_imp (l := [φ]) (fun _ h ↦ by simp_all)
    (HyS4ExtDerives.imp_trans (HyS4ExtDerives.of_propTaut fun _ ↦ by simp) himp)

/-- Conjunction membership equivalence in an MCS `M`. -/
theorem IsMCS.and_mem_iff {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    (φ ψ : HyModalFormula K N) : φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M :=
  ⟨fun h ↦ ⟨hM.mp_derives (.cpc (.and_left φ ψ)) h, hM.mp_derives (.cpc (.and_right φ ψ)) h⟩,
    fun ⟨h1, h2⟩ ↦ hM.mem_of_conjList_imp (l := [φ, ψ])
      (fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl <;> assumption)
      (HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyModalFormula.conjList_cons, HyModalFormula.conjList_nil,
          HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
          HyS4ExtDerives.eval_toPropForm_top]
        cases (HyS4ExtDerives.toPropForm φ).eval v <;>
          cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl)⟩

/-- Disjunction membership equivalence in an MCS `M`. -/
theorem IsMCS.or_mem_iff {M : Set (HyModalFormula K N)} (hM : IsMCS M)
    (φ ψ : HyModalFormula K N) : φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  refine ⟨fun hor ↦ ?_, fun h ↦ h.elim
    (fun hφ ↦ hM.mp_derives (.cpc (.or_left φ ψ)) hφ)
    (fun hψ ↦ hM.mp_derives (.cpc (.or_right φ ψ)) hψ)⟩
  by_contra hnot
  rw [not_or] at hnot
  have h1 : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hnot.1
  have h2 : ψ.neg ∈ M := (hM.neg_mem_iff ψ).mpr hnot.2
  refine hM.1 ⟨[φ.or ψ, φ.neg, ψ.neg], fun χ hχ ↦ ?_, HyS4ExtDerives.of_propTaut fun v ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl | rfl <;> assumption
  · simp only [HyModalFormula.conjList_cons, HyModalFormula.conjList_nil,
      HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
      HyS4ExtDerives.eval_toPropForm_or, HyS4ExtDerives.eval_toPropForm_neg,
      HyS4ExtDerives.eval_toPropForm_top, HyS4ExtDerives.eval_toPropForm_bot]
    cases (HyS4ExtDerives.toPropForm φ).eval v <;>
      cases (HyS4ExtDerives.toPropForm ψ).eval v <;> rfl

/-- `⊤` belongs to every MCS `M`. -/
theorem IsMCS.top_mem {M : Set (HyModalFormula K N)} (hM : IsMCS M) :
    (.top : HyModalFormula K N) ∈ M :=
  hM.mem_of_derives (.cpc .top_intro)

/-- `⊥` never belongs to an MCS `M`. -/
theorem IsMCS.bot_not_mem {M : Set (HyModalFormula K N)} (hM : IsMCS M) :
    (.bot : HyModalFormula K N) ∉ M :=
  fun hbot ↦ hM.1 ⟨[.bot], by simp [hbot], HyS4ExtDerives.of_propTaut fun _ ↦ by simp⟩

end HyS4Derives

end HybridS4MCS

end Papers.arxiv_2608_07203
