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

public import Papers.arxiv_2608_07203.HybridEmbedding

/-!
# Multi-Unit Resource Frames for Hybrid BBI Separation Theories

This module defines multi-unit relational resource frames `MultiUnitResourceFrame M` and the
corresponding Hybrid BBI forcing semantics `HyBBIFormula.ForcesMultiUnit` required to formalize
Section 6.1 Table 2's `Single Unit` separation property (`|E| = 1`,
`main_archive_version.tex` L910), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `MultiUnitResourceFrame`: ternary relational monoid `(M, E, rel)` with a nonempty set of units
  `E : Set M` and identity/commutativity/associativity axioms.
- `ResourceFrame.toMultiUnit`: canonical embedding of single-unit `ResourceFrame M` into
  `MultiUnitResourceFrame M`.
- `HyBBIFormula.ForcesMultiUnit`, `HyBBIFormula.ValidInMultiUnitModel`,
  `HyBBIFormula.ValidOnMultiUnitFrame`: multi-unit semantics with complete `@[simp]` API.
- `HyBBIExtDerives.validInMultiUnitModel`, `HyBBIExtDerives.validOnMultiUnitFrame`: soundness of
  `HyBBIExtDerives` and `HyBBIDerives` on all multi-unit resource frames.
- `twoUnitFrame`: discrete 2-unit resource frame `(Bool, Set.univ, a = b = c)` with `|E| = 2`.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, Table 2 `Single Unit` row, L910):
  `MultiUnitResourceFrame` captures arbitrary nonempty unit sets `E` so that $|E| = 1$ becomes
  non-vacuous while single-unit `ResourceFrame`s embed via `ResourceFrame.toMultiUnit`.

## Formalization Notes

None (see `HybridSeparationTheories` for the Table 2 `Single Unit` and Observation 6.2
counterexamples modeled using `MultiUnitResourceFrame`).
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section MultiUnitSemantics

/-- Multi-unit relational resource frame `(M, E, rel)` extending `ResourceFrame` to an arbitrary
nonempty set of unit resources `E : Set M`, needed for non-trivial `Single Unit` semantics. -/
@[ext] structure MultiUnitResourceFrame (M : Type w) where
  /-- Set of unit elements $E \subseteq M$. -/
  E : Set M
  /-- Nonemptiness of the unit set $E$. -/
  unit_nonempty : E.Nonempty
  /-- Set-valued ternary resource-combination relation $r_3 \in \mathrm{relSet}(r_1, r_2)$. -/
  relSet : M → M → Set M
  /-- Every resource has a right unit in $E$. -/
  identity_exists_mem : ∀ r : M, ∃ e ∈ E, r ∈ relSet r e
  /-- Combining with any unit in $E$ preserves identity. -/
  identity_elim_mem : ∀ r₁ r₂ e : M, e ∈ E → r₂ ∈ relSet r₁ e → r₁ = r₂
  /-- Commutativity: $r_1, r_2 \triangleright r_3 \iff r_2, r_1 \triangleright r_3$. -/
  commutativity_mem : ∀ r₁ r₂ r₃ : M, r₃ ∈ relSet r₁ r₂ ↔ r₃ ∈ relSet r₂ r₁
  /-- Associativity of resource composition. -/
  associativity_mem :
    ∀ r₁ r₂ r₃ r₄ : M,
      (∃ r' : M, r' ∈ relSet r₂ r₃ ∧ r₄ ∈ relSet r₁ r') →
      (∃ r'' : M, r'' ∈ relSet r₁ r₂ ∧ r₄ ∈ relSet r'' r₃)

namespace MultiUnitResourceFrame

attribute [nolint defsWithUnderscore] MultiUnitResourceFrame.E MultiUnitResourceFrame.relSet

/-- Ternary resource-combination relation $r_1, r_2 \triangleright r_3$. -/
@[expose, nolint defsWithUnderscore]
def rel {M : Type w} (F : MultiUnitResourceFrame M) (r₁ r₂ r₃ : M) : Prop :=
  r₃ ∈ F.relSet r₁ r₂

/-- Definitional expansion of `MultiUnitResourceFrame.rel`. -/
lemma rel_def {M : Type w} (F : MultiUnitResourceFrame M) (r₁ r₂ r₃ : M) :
    F.rel r₁ r₂ r₃ = (r₃ ∈ F.relSet r₁ r₂) := rfl

/-- Every resource has a right unit in $E$. -/
theorem identity_exists {M : Type w} (F : MultiUnitResourceFrame M) (r : M) :
    ∃ e ∈ F.E, F.rel r e r :=
  F.identity_exists_mem r

/-- Combining with any unit in $E$ preserves identity. -/
theorem identity_elim {M : Type w} (F : MultiUnitResourceFrame M) (r₁ r₂ e : M)
    (he : e ∈ F.E) (h : F.rel r₁ e r₂) : r₁ = r₂ :=
  F.identity_elim_mem r₁ r₂ e he h

/-- Commutativity: $r_1, r_2 \triangleright r_3 \iff r_2, r_1 \triangleright r_3$. -/
theorem commutativity {M : Type w} (F : MultiUnitResourceFrame M) (r₁ r₂ r₃ : M) :
    F.rel r₁ r₂ r₃ ↔ F.rel r₂ r₁ r₃ :=
  F.commutativity_mem r₁ r₂ r₃

/-- Associativity of resource composition. -/
theorem associativity {M : Type w} (F : MultiUnitResourceFrame M) (r₁ r₂ r₃ r₄ : M) :
    (∃ r' : M, F.rel r₂ r₃ r' ∧ F.rel r₁ r' r₄) →
    (∃ r'' : M, F.rel r₁ r₂ r'' ∧ F.rel r'' r₃ r₄) :=
  F.associativity_mem r₁ r₂ r₃ r₄

end MultiUnitResourceFrame

/-- Coerce any single-unit `ResourceFrame M` to a `MultiUnitResourceFrame M` with $E = \{F.e\}$. -/
@[expose, nolint defsWithUnderscore]
def ResourceFrame.toMultiUnit {M : Type w} (F : ResourceFrame M) :
    MultiUnitResourceFrame M where
  E := {F.e}
  unit_nonempty := ⟨F.e, rfl⟩
  relSet := F.relSet
  identity_exists_mem r := ⟨F.e, rfl, (F.identity_right r r).mpr rfl⟩
  identity_elim_mem r₁ r₂ e he h := by
    rcases Set.mem_singleton_iff.mp he with rfl
    exact (F.identity_right r₁ r₂).mp h
  commutativity_mem := F.commutativity_mem
  associativity_mem := F.associativity_mem

@[simp] lemma ResourceFrame.toMultiUnit_E {M : Type w} (F : ResourceFrame M) :
    F.toMultiUnit.E = {F.e} := rfl

@[simp] lemma ResourceFrame.toMultiUnit_rel {M : Type w} (F : ResourceFrame M) (a b c : M) :
    F.toMultiUnit.rel a b c ↔ F.rel a b c :=
  @Iff.rfl (F.toMultiUnit.rel a b c)

namespace HyBBIFormula

variable {K : Type u} {N : Type v} {M : Type w}

/-- Multi-unit Hybrid BBI forcing relation `(F, v, ρ, r) ⊩ φ` on a `MultiUnitResourceFrame M`. -/
@[expose, nolint defsWithUnderscore]
def ForcesMultiUnit (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M) :
    M → HyBBIFormula K N → Prop
  | r, .var k => r ∈ v k
  | r, .nom i => ρ i = r
  | _, .top => True
  | _, .bot => False
  | r, .and φ ψ => φ.ForcesMultiUnit F v ρ r ∧ ψ.ForcesMultiUnit F v ρ r
  | r, .or φ ψ => φ.ForcesMultiUnit F v ρ r ∨ ψ.ForcesMultiUnit F v ρ r
  | r, .neg φ => ¬ φ.ForcesMultiUnit F v ρ r
  | r, .unitI => r ∈ F.E
  | r, .sepConj φ ψ =>
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.ForcesMultiUnit F v ρ r₁ ∧ ψ.ForcesMultiUnit F v ρ r₂
  | r, .magicWand φ ψ =>
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.ForcesMultiUnit F v ρ r₁ → ψ.ForcesMultiUnit F v ρ r₂
  | _, .at i φ => φ.ForcesMultiUnit F v ρ (ρ i)

@[simp] lemma forcesMultiUnit_var (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (k : K) : (var k : HyBBIFormula K N).ForcesMultiUnit F v ρ r ↔ r ∈ v k :=
  @Iff.rfl ((var k : HyBBIFormula K N).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_nom (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (i : N) : (nom i : HyBBIFormula K N).ForcesMultiUnit F v ρ r ↔ ρ i = r :=
  @Iff.rfl ((nom i : HyBBIFormula K N).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_top (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) : (top : HyBBIFormula K N).ForcesMultiUnit F v ρ r :=
  (trivial : (top : HyBBIFormula K N).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_bot (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) : ¬ (bot : HyBBIFormula K N).ForcesMultiUnit F v ρ r :=
  (id : ¬ (bot : HyBBIFormula K N).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_and (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.and ψ).ForcesMultiUnit F v ρ r ↔
      φ.ForcesMultiUnit F v ρ r ∧ ψ.ForcesMultiUnit F v ρ r :=
  @Iff.rfl ((φ.and ψ).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_or (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.or ψ).ForcesMultiUnit F v ρ r ↔
      φ.ForcesMultiUnit F v ρ r ∨ ψ.ForcesMultiUnit F v ρ r :=
  @Iff.rfl ((φ.or ψ).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_neg (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ : HyBBIFormula K N) :
    φ.neg.ForcesMultiUnit F v ρ r ↔ ¬ φ.ForcesMultiUnit F v ρ r :=
  @Iff.rfl (φ.neg.ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_unitI (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) : (unitI : HyBBIFormula K N).ForcesMultiUnit F v ρ r ↔ r ∈ F.E :=
  @Iff.rfl ((unitI : HyBBIFormula K N).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_sepConj (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.sepConj ψ).ForcesMultiUnit F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.ForcesMultiUnit F v ρ r₁ ∧ ψ.ForcesMultiUnit F v ρ r₂ :=
  @Iff.rfl ((φ.sepConj ψ).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_magicWand (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.magicWand ψ).ForcesMultiUnit F v ρ r ↔
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.ForcesMultiUnit F v ρ r₁ → ψ.ForcesMultiUnit F v ρ r₂ :=
  @Iff.rfl ((φ.magicWand ψ).ForcesMultiUnit F v ρ r)
@[simp] lemma forcesMultiUnit_at (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (i : N) (φ : HyBBIFormula K N) :
    (HyBBIFormula.at i φ).ForcesMultiUnit F v ρ r ↔ φ.ForcesMultiUnit F v ρ (ρ i) :=
  @Iff.rfl ((HyBBIFormula.at i φ).ForcesMultiUnit F v ρ r)
@[simp] theorem forcesMultiUnit_imp (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.imp ψ).ForcesMultiUnit F v ρ r ↔
      (φ.ForcesMultiUnit F v ρ r → ψ.ForcesMultiUnit F v ρ r) := by
  simp only [imp_def, forcesMultiUnit_or F, forcesMultiUnit_neg F, imp_iff_not_or]
@[simp] theorem forcesMultiUnit_iff (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.iff ψ).ForcesMultiUnit F v ρ r ↔
      (φ.ForcesMultiUnit F v ρ r ↔ ψ.ForcesMultiUnit F v ρ r) := by
  simp only [iff_def, forcesMultiUnit_and F, forcesMultiUnit_imp F]
  exact iff_iff_implies_and_implies.symm
@[simp] theorem forcesMultiUnit_septraction (F : MultiUnitResourceFrame M) (v : K → Set M)
    (ρ : N → M) (r : M) (φ ψ : HyBBIFormula K N) :
    (φ.septraction ψ).ForcesMultiUnit F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r r₁ r₂ ∧ φ.ForcesMultiUnit F v ρ r₁ ∧ ψ.ForcesMultiUnit F v ρ r₂ := by
  simp only [septraction_def, forcesMultiUnit_neg F, forcesMultiUnit_magicWand F]
  push Not
  rfl

/-- Equivariance of multi-unit forcing under uniform nominal substitution `σ : N → N`. -/
theorem forcesMultiUnit_subst (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (σ : N → N) (r : M) (φ : HyBBIFormula K N) :
    (φ.subst σ).ForcesMultiUnit F v ρ r ↔ φ.ForcesMultiUnit F v (ρ ∘ σ) r := by
  induction φ generalizing r with
  | var k => exact @Iff.rfl ((HyBBIFormula.var k : HyBBIFormula K N).ForcesMultiUnit F v (ρ ∘ σ) r)
  | nom i => exact @Iff.rfl ((HyBBIFormula.nom i : HyBBIFormula K N).ForcesMultiUnit F v (ρ ∘ σ) r)
  | top => exact @Iff.rfl ((HyBBIFormula.top : HyBBIFormula K N).ForcesMultiUnit F v (ρ ∘ σ) r)
  | bot => exact @Iff.rfl ((HyBBIFormula.bot : HyBBIFormula K N).ForcesMultiUnit F v (ρ ∘ σ) r)
  | unitI => exact @Iff.rfl ((HyBBIFormula.unitI : HyBBIFormula K N).ForcesMultiUnit F v (ρ ∘ σ) r)
  | and _ _ ih1 ih2 => simp [ih1 r, ih2 r]
  | or _ _ ih1 ih2 => simp [ih1 r, ih2 r]
  | neg _ ih => simp [ih r]
  | sepConj _ _ ih1 ih2 =>
    simp only [subst_sepConj, forcesMultiUnit_sepConj]
    exact exists_congr fun r₁ ↦ exists_congr fun r₂ ↦
      and_congr_right fun _ ↦ and_congr (ih1 r₁) (ih2 r₂)
  | magicWand _ _ ih1 ih2 =>
    simp only [subst_magicWand, forcesMultiUnit_magicWand]
    exact forall₃_congr fun r₁ r₂ _ ↦ imp_congr (ih1 r₁) (ih2 r₂)
  | «at» i _ ih =>
    simp only [subst_at, forcesMultiUnit_at, Function.comp_apply]
    exact ih (ρ (σ i))

/-- Congruence of multi-unit forcing under nominal assignments agreeing on all nominals occurring
in `φ`. -/
theorem forcesMultiUnit_congr_nom (F : MultiUnitResourceFrame M) (v : K → Set M)
    {ρ₁ ρ₂ : N → M} {r : M} {φ : HyBBIFormula K N}
    (h : ∀ j : N, φ.OccursNom j → ρ₁ j = ρ₂ j) :
    φ.ForcesMultiUnit F v ρ₁ r ↔ φ.ForcesMultiUnit F v ρ₂ r := by
  induction φ generalizing r with
  | var _ | top | bot | unitI => rfl
  | nom i => simp [forcesMultiUnit_nom F, h i rfl]
  | and _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | or _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih => simp [ih h]
  | sepConj _ _ ih1 ih2 =>
    simp only [forcesMultiUnit_sepConj]
    exact exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦
        and_congr (ih1 (fun j hj ↦ h j (Or.inl hj))) (ih2 (fun j hj ↦ h j (Or.inr hj)))
  | magicWand _ _ ih1 ih2 =>
    simp only [forcesMultiUnit_magicWand]
    exact forall₃_congr fun _ _ _ ↦
      imp_congr (ih1 (fun j hj ↦ h j (Or.inl hj))) (ih2 (fun j hj ↦ h j (Or.inr hj)))
  | «at» i _ ih =>
    simp only [forcesMultiUnit_at, h i (Or.inl rfl)]
    exact ih (fun j hj ↦ h j (Or.inr hj))

/-- Validity of a `HyBBIFormula` in a multi-unit resource model `(F, v, ρ)`. -/
@[expose, nolint defsWithUnderscore]
def ValidInMultiUnitModel (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M)
    (φ : HyBBIFormula K N) : Prop :=
  ∀ r : M, φ.ForcesMultiUnit F v ρ r

@[simp] theorem validInMultiUnitModel_iff {F : MultiUnitResourceFrame M} {v : K → Set M}
    {ρ : N → M} {φ : HyBBIFormula K N} :
    φ.ValidInMultiUnitModel F v ρ ↔ ∀ r : M, φ.ForcesMultiUnit F v ρ r := Iff.rfl

/-- Validity of a `HyBBIFormula` on a multi-unit resource frame `F`. -/
@[expose, nolint defsWithUnderscore]
def ValidOnMultiUnitFrame (F : MultiUnitResourceFrame M) (φ : HyBBIFormula K N) : Prop :=
  ∀ (v : K → Set M) (ρ : N → M), φ.ValidInMultiUnitModel F v ρ

@[simp] theorem validOnMultiUnitFrame_iff {F : MultiUnitResourceFrame M}
    {φ : HyBBIFormula K N} :
    φ.ValidOnMultiUnitFrame F ↔ ∀ (v : K → Set M) (ρ : N → M) (r : M),
      φ.ForcesMultiUnit F v ρ r := Iff.rfl

end HyBBIFormula

private lemma forcesMultiUnit_update_two {K : Type u} {N : Type v} {M : Type w} [DecidableEq N]
    (F : MultiUnitResourceFrame M) (v : K → Set M) (ρ : N → M) (k k' : N) (r₁ r₂ r : M)
    {φ : HyBBIFormula K N} (hk : ¬ φ.OccursNom k) (hk' : ¬ φ.OccursNom k') :
    φ.ForcesMultiUnit F v (Function.update (Function.update ρ k r₁) k' r₂) r ↔
      φ.ForcesMultiUnit F v ρ r :=
  HyBBIFormula.forcesMultiUnit_congr_nom F v fun m hm ↦ by
    simp [Function.update, show m ≠ k' from fun hEq ↦ hk' (hEq ▸ hm),
      show m ≠ k from fun hEq ↦ hk (hEq ▸ hm)]

/-- Soundness of `HyBBIExtDerives Ax` with respect to multi-unit resource models. -/
theorem HyBBIExtDerives.validInMultiUnitModel {K : Type u} {N : Type v} {M : Type w}
    (F : MultiUnitResourceFrame M) (v : K → Set M) {Ax : Set (HyBBIFormula K N)}
    (hAx : ∀ α ∈ Ax, ∀ ρ : N → M, α.ValidInMultiUnitModel F v ρ) {φ : HyBBIFormula K N}
    (h : HyBBIExtDerives Ax φ) : ∀ ρ : N → M, φ.ValidInMultiUnitModel F v ρ := by
  classical
  induction h with
  | cpc hc =>
    intro ρ r
    cases hc <;> simp <;> tauto
  | ax_mem hm => exact hAx _ hm
  | b1 φ =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj,
      HyBBIFormula.forcesMultiUnit_unitI]
    intro hφ
    obtain ⟨e, he, hrel⟩ := F.identity_exists r
    exact ⟨e, r, (F.commutativity r e r).mp hrel, he, hφ⟩
  | b2 φ =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj,
      HyBBIFormula.forcesMultiUnit_unitI]
    rintro ⟨e, r₂, hrel, he, hφ⟩
    rwa [← F.identity_elim r₂ r e he ((F.commutativity e r₂ r).mp hrel)]
  | b3 φ ψ =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj]
    rintro ⟨r₁, r₂, hrel, h1, h2⟩
    exact ⟨r₂, r₁, (F.commutativity r₁ r₂ r).mp hrel, h2, h1⟩
  | b4 φ ψ χ =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj]
    rintro ⟨r₁, r', h1, hφ, ⟨r₂, r₃, h23, hψ, hχ⟩⟩
    obtain ⟨r'', h₁₂, h''₃⟩ := F.associativity r₁ r₂ r₃ r ⟨r', h23, h1⟩
    exact ⟨r'', r₃, h''₃, ⟨r₁, r₂, h₁₂, hφ, hψ⟩, hχ⟩
  | axAtK i α β =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_at]
    exact fun h1 h2 ↦ h1 h2
  | axAtNeg i α =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_iff, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_neg, Classical.not_not]
  | axNomImp i α =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_nom,
      HyBBIFormula.forcesMultiUnit_at]
    rintro rfl hα
    exact hα
  | axAtSelf i =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_nom]
  | axAtSymm i k =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_nom]
    exact Eq.symm
  | axAtTrans i k α =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_and,
      HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_nom]
    rintro ⟨hk, hα⟩
    rwa [← hk]
  | axAtIdemp i j α =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_iff, HyBBIFormula.forcesMultiUnit_at]
  | axPasteSep i k k' α β =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_and,
      HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_sepConj,
      HyBBIFormula.forcesMultiUnit_nom]
    rintro ⟨⟨⟨_, _, hrel, rfl, rfl⟩, hα⟩, hβ⟩
    exact ⟨ρ k, ρ k', hrel, hα, hβ⟩
  | axPasteSept i k k' α β =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_and,
      HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_septraction,
      HyBBIFormula.forcesMultiUnit_nom]
    rintro ⟨⟨⟨_, _, hrel, rfl, rfl⟩, hα⟩, hβ⟩
    exact ⟨ρ k, ρ k', hrel, hα, hβ⟩
  | mp _ _ ih1 ih2 =>
    intro ρ r
    exact (HyBBIFormula.forcesMultiUnit_imp ..).mp (ih1 ρ r) (ih2 ρ r)
  | wand1 _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact (HyBBIFormula.forcesMultiUnit_magicWand ..).mp
      ((HyBBIFormula.forcesMultiUnit_imp ..).mp (ih ρ r₁) hα) r₂ r hrel hβ
  | wand2 _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_magicWand]
    intro hα r₂ r₃ hrel hβ
    exact (HyBBIFormula.forcesMultiUnit_imp ..).mp (ih ρ r₃) ⟨r, r₂, hrel, hα, hβ⟩
  | sep_mono _ _ ih1 ih2 =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    exact ⟨r₁, r₂, hrel, (HyBBIFormula.forcesMultiUnit_imp ..).mp (ih1 ρ r₁) hα,
      (HyBBIFormula.forcesMultiUnit_imp ..).mp (ih2 ρ r₂) hβ⟩
  | subst σ _ ih =>
    intro ρ r
    rw [HyBBIFormula.forcesMultiUnit_subst]
    exact ih (ρ ∘ σ) r
  | genAt i _ ih =>
    intro ρ r
    exact ih ρ (ρ i)
  | @name i α hn _ ih =>
    intro ρ r
    have hfor := ih (Function.update ρ i r) r
    simp only [HyBBIFormula.forcesMultiUnit_at, Function.update_self] at hfor
    exact (HyBBIFormula.forcesMultiUnit_congr_nom F v fun j hj ↦ by
      simp [Function.update, show j ≠ i from fun hEq ↦ hn (hEq ▸ hj)]).mp hfor
  | @sr1 i k k' α β γ hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_sepConj]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    let ρ' : N → M := Function.update (Function.update ρ k r₁) k' r₂
    have hρ'i : ρ' i = ρ i := by simp [ρ', hi.symm, hi'.symm]
    have hρ'k : ρ' k = r₁ := by simp [ρ', hne]
    have hρ'k' : ρ' k' = r₂ := by simp [ρ']
    have hα' := (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r₁ ha ha').mpr hα
    have hβ' := (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r₂ hb hb').mpr hβ
    have hsat := ih ρ' r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_and,
      HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_sepConj,
      HyBBIFormula.forcesMultiUnit_nom] at hsat
    have hγ' := hsat ⟨⟨⟨r₁, r₂, by simpa [hρ'i] using hrel, hρ'k, hρ'k'⟩,
      by simpa [hρ'k] using hα'⟩, by simpa [hρ'k'] using hβ'⟩
    exact (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r hc hc').mp hγ'
  | @sr2 i k k' α β γ hne ha hb hc hi ha' hb' hc' hi' _ ih =>
    intro ρ r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_septraction]
    rintro ⟨r₁, r₂, hrel, hα, hβ⟩
    let ρ' : N → M := Function.update (Function.update ρ k r₁) k' r₂
    have hρ'i : ρ' i = ρ i := by simp [ρ', hi.symm, hi'.symm]
    have hρ'k : ρ' k = r₁ := by simp [ρ', hne]
    have hρ'k' : ρ' k' = r₂ := by simp [ρ']
    have hα' := (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r₁ ha ha').mpr hα
    have hβ' := (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r₂ hb hb').mpr hβ
    have hsat := ih ρ' r
    simp only [HyBBIFormula.forcesMultiUnit_imp, HyBBIFormula.forcesMultiUnit_and,
      HyBBIFormula.forcesMultiUnit_at, HyBBIFormula.forcesMultiUnit_septraction,
      HyBBIFormula.forcesMultiUnit_nom] at hsat
    have hγ' := hsat ⟨⟨⟨r₁, r₂, by simpa [hρ'i] using hrel, hρ'k, hρ'k'⟩,
      by simpa [hρ'k] using hα'⟩, by simpa [hρ'k'] using hβ'⟩
    exact (forcesMultiUnit_update_two F v ρ k k' r₁ r₂ r hc hc').mp hγ'

/-- Multi-unit frame soundness for base `HyBBIDerives`. -/
theorem HyBBIExtDerives.validOnMultiUnitFrame {K : Type u} {N : Type v} {M : Type w}
    (F : MultiUnitResourceFrame M) {φ : HyBBIFormula K N} (h : HyBBIDerives φ) :
    φ.ValidOnMultiUnitFrame F :=
  fun v ρ r ↦ validInMultiUnitModel F v (fun _ hm ↦ False.elim hm) h ρ r

/-- Discrete 2-unit resource frame `(Bool, Set.univ, a = b = c)` witnessing `|E| = 2 ≠ 1`. -/
@[expose, nolint defsWithUnderscore]
def twoUnitFrame : MultiUnitResourceFrame Bool where
  E := Set.univ
  unit_nonempty := ⟨false, trivial⟩
  relSet a b := { c | a = b ∧ b = c }
  identity_exists_mem r := ⟨r, trivial, rfl, rfl⟩
  identity_elim_mem _ _ _ _ h := h.1.trans h.2
  commutativity_mem _ _ _ := ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1.trans h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1.trans h2⟩⟩
  associativity_mem _ _ _ _ := by
    rintro ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

@[simp] lemma twoUnitFrame_E : twoUnitFrame.E = Set.univ := rfl

@[simp] lemma twoUnitFrame_rel (a b c : Bool) :
    twoUnitFrame.rel a b c ↔ a = b ∧ b = c := Iff.rfl

end MultiUnitSemantics

end Papers.arxiv_2608_07203
