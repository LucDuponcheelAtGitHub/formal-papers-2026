module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Ramírez Ovalle, "From categorized
   neural architectures to subexponential proof theory", arXiv:2603.28946,
   https://arxiv.org/abs/2603.28946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Papers.arxiv_2603_28946.Soundness

import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Concrete Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes Examples `exa:three-zones` and `exa:two-block-neural` of Carlos Ramírez
Ovalle, *From Categorized Neural Architectures to Subexponential Proof Theory*
(`arXiv:2603.28946`), together with non-degenerate intended-domain witnesses (including a
strictly ordered 3-zone discipline and both `Type` and `FGModuleCat ℝ` neural instantiations).

## Main definitions

* `Papers.arxiv_2603_28946.ThreeZone`: the three-zone label type `{p, r, ℓ}` (persistent,
  relevant, linear) (`exa:three-zones`).
* `Papers.arxiv_2603_28946.threeZoneDiscipline`: the discrete-preorder coherent zone
  discipline with `W = {p}` and `C = {p, r}` over any category `C` with finite products
  (`exa:three-zones`).
* `Papers.arxiv_2603_28946.orderedThreeZoneDiscipline`: a non-discrete chain-ordered
  (`ℓ ≤ r ≤ p`) coherent zone discipline with `W = {p}` and `C = {p, r}`, witnessing joint
  non-vacuity of all coercion and upward-closure coherence axioms.
* `Papers.arxiv_2603_28946.TwoBlockNeuralData`, `Papers.arxiv_2603_28946.neuralBlockF`,
  `Papers.arxiv_2603_28946.neuralBlockG`, `Papers.arxiv_2603_28946.twoBlockWiring`, and
  `Papers.arxiv_2603_28946.twoBlockComposite`: the two-block neural architecture over real
  coordinate spaces (`exa:two-block-neural`), plus `linearTwoBlockWiring` and
  `linearTwoBlockFinVectComposite` in `FGModuleCat ℝ`.

## Main results

* `Papers.arxiv_2603_28946.threeZone_extractedSignature`: the extracted signature is
  `({p, r, ℓ}, =, {p}, {p, r})`.
* `Papers.arxiv_2603_28946.threeZone_resource_separation`: in `TZ`, `p : X ⊢ I` and
  `r : X ⊢ X ⊗ X` are derivable, whereas `r : X ⊢ I` and `ℓ : X ⊢ X ⊗ X` are not derivable.
* `Papers.arxiv_2603_28946.threeZone_literal_cut_counterexample`: concrete disproof of cut
  elimination for the literal unguarded `cut` rule of `def:tz` on `ThreeZone`.
* `Papers.arxiv_2603_28946.twoBlockWiring_mem_diagLic` and
  `Papers.arxiv_2603_28946.linearTwoBlockWiring_mem_diagLic`: the persistent-memory
  duplication wiring belongs to `DiagLic` in both `Type 0` and `FGModuleCat ℝ`.
* `Papers.arxiv_2603_28946.twoBlockComposite_eq_ofCarrierHom`,
  `Papers.arxiv_2603_28946.twoBlockComposite_apply`, and
  `Papers.arxiv_2603_28946.linearTwoBlockFinVectComposite_eq_ofCarrierHom`: explicit carrier
  and pointwise evaluations of the two-block composites.
* Counterexamples refuting literal `FinVect_ℝ` membership for nonlinear/biased blocks and
  literal `DiagLic` membership for arbitrary computational blocks and composites
  (`exa:two-block-neural`) are proved in `Papers.arxiv_2603_28946.TwoBlockCounterexamples`.
-/

public section

universe uZ uA uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### Minimal three-zone discipline (`exa:three-zones`) -/

/-- The three-zone label set `Z = {p, r, ℓ}`: persistent (`p`), relevant (`r`), and linear (`l`)
(`exa:three-zones`). -/
inductive ThreeZone : Type where
  /-- Persistent zone `p` (admits weakening and contraction). -/
  | p : ThreeZone
  /-- Relevant zone `r` (admits contraction, forbids weakening). -/
  | r : ThreeZone
  /-- Linear zone `ℓ` (forbids both weakening and contraction). -/
  | l : ThreeZone
  deriving DecidableEq

/-- The discrete preorder `z ⪯ z' ↔ z = z'` on any type `α`. -/
@[expose, instance_reducible]
def discretePreorder (α : Type uZ) : Preorder α where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

/-- The linear chain preorder `ℓ ≤ r ≤ p` on `ThreeZone`. -/
@[expose, instance_reducible]
def chainPreorderThreeZone : Preorder ThreeZone where
  le a b :=
    match a, b with
    | .l, _ => True
    | .r, .r => True
    | .r, .p => True
    | .p, .p => True
    | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c h₁ h₂ := by cases a <;> cases b <;> cases c <;> simp_all

section ThreeZoneDisciplines

variable (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]

private lemma carrierTensorIso_singleton_singleton {Z : Type uZ} (z₁ z₂ : Z) (A B : C) :
    (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom = 𝟙 (A ⨯ B) := by
  apply Limits.prod.hom_ext
  · have h := ctxCarrierTensorIso_hom_fst_proj [(z₁, A)] [(z₂, B)] ⟨0, by simp⟩
    simp only [eqToHom_refl] at h
    have h' :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst ≫ 𝟙 A =
          Limits.prod.fst ≫ 𝟙 A := h
    have h1 :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst =
          (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst ≫ 𝟙 A :=
      congrArg ((carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫ ·)
        (Category.comp_id Limits.prod.fst).symm
    exact h1.trans <| h'.trans <| (Category.comp_id Limits.prod.fst).trans
      (Category.id_comp Limits.prod.fst).symm
  · have h := ctxCarrierTensorIso_hom_snd_proj [(z₁, A)] [(z₂, B)] ⟨0, by simp⟩
    simp only [eqToHom_refl] at h
    have h' :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd ≫ 𝟙 B =
          (Limits.prod.snd ≫ 𝟙 B) ≫ 𝟙 B := h
    have h1 :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd =
          (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd ≫ 𝟙 B :=
      congrArg ((carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫ ·)
        (Category.comp_id Limits.prod.snd).symm
    exact h1.trans <| h'.trans <|
      ((Category.comp_id (Limits.prod.snd ≫ 𝟙 B)).trans (Category.comp_id Limits.prod.snd)).trans
        (Category.id_comp Limits.prod.snd).symm

private lemma carrierTensorIso_singleton_singleton_inv {Z : Type uZ} (z₁ z₂ : Z) (A B : C) :
    (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).inv = 𝟙 (A ⨯ B) := by
  apply (cancel_epi (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom).mp
  rw [Iso.hom_inv_id, carrierTensorIso_singleton_singleton C z₁ z₂ A B]
  exact (Category.id_comp _).symm

private lemma singleton_coercion_natural {z z' : ThreeZone} {A B : C} (f : A ⟶ B) :
    (oneZoneEmbedding ThreeZone C z).map f ≫
        ofCarrierHom (Γ := Arch.singleton z B) (Δ := Arch.singleton z' B) (𝟙 B) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        (oneZoneEmbedding ThreeZone C z').map f :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z B)
      (Θ := Arch.singleton z' B) f (𝟙 B)).symm.trans <|
    (congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B))
      ((Category.comp_id f).trans (Category.id_comp f).symm)).trans <|
    ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.singleton z' B) (𝟙 A) f

private lemma singleton_coercion_comp {z z' z'' : ThreeZone} (A : C) :
    ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        ofCarrierHom (Γ := Arch.singleton z' A) (Δ := Arch.singleton z'' A) (𝟙 A) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z'' A) (𝟙 A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.singleton z'' A) (𝟙 A) (𝟙 A)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z'' A))
      (Category.id_comp (𝟙 A))

private lemma singleton_discard_natural {z : ThreeZone} {A B : C} (f : A ⟶ B) :
    (oneZoneEmbedding ThreeZone C z).map f ≫
        ofCarrierHom (Γ := Arch.singleton z B) (Δ := Arch.empty) (terminal.from B) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty) (terminal.from A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z B)
      (Θ := Arch.empty) f (terminal.from B)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty))
      (terminal.hom_ext _ _)

private lemma singleton_discard_coherence {z z' : ThreeZone} (A : C) :
    ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        ofCarrierHom (Γ := Arch.singleton z' A) (Δ := Arch.empty) (terminal.from A) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty) (terminal.from A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.empty) (𝟙 A) (terminal.from A)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty))
      (Category.id_comp (terminal.from A))

private lemma singleton_diagonal_map {z z' : ThreeZone} {A B : C} (f : A ⟶ B) :
    ofCarrierHom (Γ := Arch.singleton z A)
        (Δ := (Arch.singleton z A).append (Arch.singleton z A))
        (Limits.prod.lift (𝟙 A) (𝟙 A)) ≫
        (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f ⊗ₘ
          ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f ≫
        ofCarrierHom (Γ := Arch.singleton z' B)
          (Δ := (Arch.singleton z' B).append (Arch.singleton z' B))
          (Limits.prod.lift (𝟙 B) (𝟙 B)) := by
  have hT := archTensorHom_ofCarrierHom
    (Γ := Arch.singleton z A) (Γ' := Arch.singleton z' B)
    (Δ := Arch.singleton z A) (Δ' := Arch.singleton z' B) f f
  have hL := ofCarrierHom_comp
    (Γ := Arch.singleton z A)
    (Δ := (Arch.singleton z A).append (Arch.singleton z A))
    (Θ := (Arch.singleton z' B).append (Arch.singleton z' B))
    (Limits.prod.lift (𝟙 A) (𝟙 A))
    ((carrierTensorIso (Arch.singleton z A) (Arch.singleton z A)).hom ≫
      Limits.prod.map f f ≫
      (carrierTensorIso (Arch.singleton z' B) (Arch.singleton z' B)).inv)
  have hR := ofCarrierHom_comp
    (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B)
    (Θ := (Arch.singleton z' B).append (Arch.singleton z' B))
    f (Limits.prod.lift (𝟙 B) (𝟙 B))
  have hmid :
      Limits.prod.lift (𝟙 A) (𝟙 A) ≫
          (carrierTensorIso (Arch.singleton z A) (Arch.singleton z A)).hom ≫
          Limits.prod.map f f ≫
          (carrierTensorIso (Arch.singleton z' B) (Arch.singleton z' B)).inv =
        f ≫ Limits.prod.lift (𝟙 B) (𝟙 B) := by
    rw [carrierTensorIso_singleton_singleton C z z A A,
      carrierTensorIso_singleton_singleton_inv C z' z' B B]
    change Limits.prod.lift (𝟙 A) (𝟙 A) ≫ 𝟙 (A ⨯ A) ≫ Limits.prod.map f f ≫ 𝟙 (B ⨯ B) =
      f ≫ Limits.prod.lift (𝟙 B) (𝟙 B)
    apply Limits.prod.hom_ext <;> simp
  exact (congrArg (_ ≫ ·) hT).trans <| hL.symm.trans <|
    (congrArg (ofCarrierHom (Γ := Arch.singleton z A)
      (Δ := (Arch.singleton z' B).append (Arch.singleton z' B))) hmid).trans hR

/-- The minimal three-zone coherent discipline of `exa:three-zones` on any category `C` with
finite products: discrete preorder `=`, `W = {p}`, `C = {p, r}`, canonical terminal discards,
and canonical diagonal maps. -/
noncomputable def threeZoneDiscipline : ZoneDiscipline ThreeZone C where
  preorder := discretePreorder ThreeZone
  coercion {_ _} _ A := ofCarrierHom (𝟙 A)
  coercion_natural {_ _} _ {_ _} f := singleton_coercion_natural C f
  coercion_id z A := ofCarrierHom_id (Arch.singleton z A)
  coercion_comp {_ _ _} _ _ A := singleton_coercion_comp C A
  W := {ThreeZone.p}
  C := {ThreeZone.p, ThreeZone.r}
  W_upper {_ _} h hz := by cases h; exact hz
  C_upper {_ _} h hz := by cases h; exact hz
  discard {_} _ A := ofCarrierHom (terminal.from A)
  discard_natural {_} _ {_ _} f := singleton_discard_natural C f
  discard_coherence {_ _} _ _ A := singleton_discard_coherence C A
  diagonal {_} _ A := ofCarrierHom (Limits.prod.lift (𝟙 A) (𝟙 A))
  diagonal_natural {_} _ {_ _} f := singleton_diagonal_map C f
  diagonal_coherence {_ _} _ _ A := singleton_diagonal_map C (𝟙 A)

/-- Coercions in `threeZoneDiscipline` are trivial carrier identities (`exa:three-zones`). -/
theorem threeZoneDiscipline_coercion_eq {z z' : ThreeZone}
    (h : (threeZoneDiscipline C).preorder.le z z') (X : C) :
    (threeZoneDiscipline C).coercion h X =
      ofCarrierHom (Γ := (oneZoneEmbedding ThreeZone C z).obj X)
        (Δ := (oneZoneEmbedding ThreeZone C z').obj X) (𝟙 X) := by rfl

/-- Discards in `threeZoneDiscipline` are canonical terminal morphisms (`exa:three-zones`). -/
theorem threeZoneDiscipline_discard_eq {z : ThreeZone}
    (hz : z ∈ (threeZoneDiscipline C).W) (X : C) :
    (threeZoneDiscipline C).discard hz X = ofCarrierHom (terminal.from X) := by rfl

/-- Diagonals in `threeZoneDiscipline` are canonical product diagonal morphisms (`exa:three-zones`).
-/
theorem threeZoneDiscipline_diagonal_eq {z : ThreeZone}
    (hz : z ∈ (threeZoneDiscipline C).C) (X : C) :
    (threeZoneDiscipline C).diagonal hz X = ofCarrierHom (Limits.prod.lift (𝟙 X) (𝟙 X)) := by rfl

/-- A non-discrete coherent zone discipline on `ThreeZone` with the strict chain preorder
`ℓ < r < p`, `W = {p}`, and `C = {p, r}`, witnessing joint non-vacuity of all coercion,
discard, diagonal, and upward-closure axioms. -/
noncomputable def orderedThreeZoneDiscipline : ZoneDiscipline ThreeZone C where
  preorder := chainPreorderThreeZone
  coercion {_ _} _ A := ofCarrierHom (𝟙 A)
  coercion_natural {_ _} _ {_ _} f := singleton_coercion_natural C f
  coercion_id z A := ofCarrierHom_id (Arch.singleton z A)
  coercion_comp {_ _ _} _ _ A := singleton_coercion_comp C A
  W := {ThreeZone.p}
  C := {ThreeZone.p, ThreeZone.r}
  W_upper {z z'} h hz := by
    simp only [Set.mem_singleton_iff] at hz ⊢
    subst hz
    cases z' with
    | p => rfl
    | r => exact False.elim h
    | l => exact False.elim h
  C_upper {z z'} h hz := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · cases z' with
      | p => exact Or.inl rfl
      | r => exact False.elim h
      | l => exact False.elim h
    · cases z' with
      | p => exact Or.inl rfl
      | r => exact Or.inr rfl
      | l => exact False.elim h
  discard {_} _ A := ofCarrierHom (terminal.from A)
  discard_natural {_} _ {_ _} f := singleton_discard_natural C f
  discard_coherence {_ _} _ _ A := singleton_discard_coherence C A
  diagonal {_} _ A := ofCarrierHom (Limits.prod.lift (𝟙 A) (𝟙 A))
  diagonal_natural {_} _ {_ _} f := singleton_diagonal_map C f
  diagonal_coherence {_ _} _ _ A := singleton_diagonal_map C (𝟙 A)

/-- In `exa:three-zones`, the extracted subexponential signature has weakening set `{p}` and
contraction set `{p, r}`. -/
theorem threeZone_extractedSignature :
    (extractedSignature (threeZoneDiscipline C)).W = {ThreeZone.p} ∧
    (extractedSignature (threeZoneDiscipline C)).C = {ThreeZone.p, ThreeZone.r} := by
  have h := faithful_reconstruction (threeZoneDiscipline C)
  exact ⟨h.1, h.2.1⟩

/-- The non-discrete discipline `orderedThreeZoneDiscipline` has strict chain order `ℓ < r < p`
and extracted structural classes `W = {p}`, `C = {p, r}`, witnessing joint non-vacuity of all
coercion and upward-closure axioms. -/
theorem orderedThreeZone_strict_chain :
    (orderedThreeZoneDiscipline C).preorder.le .l .r ∧
    (orderedThreeZoneDiscipline C).preorder.le .r .p ∧
    ¬ (orderedThreeZoneDiscipline C).preorder.le .p .r ∧
    ¬ (orderedThreeZoneDiscipline C).preorder.le .r .l ∧
    (extractedSignature (orderedThreeZoneDiscipline C)).W = {ThreeZone.p} ∧
    (extractedSignature (orderedThreeZoneDiscipline C)).C = {ThreeZone.p, ThreeZone.r} := by
  have h := faithful_reconstruction (orderedThreeZoneDiscipline C)
  exact ⟨trivial, trivial, not_false, not_false, h.1, h.2.1⟩

/-- Sharpness of the preorder hypothesis in `thm:invariance`: `threeZoneDiscipline C` and
`orderedThreeZoneDiscipline C` have the exact same licensed structural family `Str(Lic)`
yet distinct extracted subexponential signatures because their zone preorders differ. -/
theorem threeZone_vs_orderedThreeZone_invariance_sharp :
    licensedFamily (threeZoneDiscipline C) = licensedFamily (orderedThreeZoneDiscipline C) ∧
    extractedSignature (threeZoneDiscipline C) ≠
      extractedSignature (orderedThreeZoneDiscipline C) := by
  refine ⟨?_, ?_⟩
  · ext Γ Δ f
    constructor
    · intro hf
      cases hf with
      | discard hu B => exact licensedFamily.discard (Lic := orderedThreeZoneDiscipline C) hu B
      | diagonal hu B => exact licensedFamily.diagonal (Lic := orderedThreeZoneDiscipline C) hu B
    · intro hf
      cases hf with
      | discard hu B => exact licensedFamily.discard (Lic := threeZoneDiscipline C) hu B
      | diagonal hu B => exact licensedFamily.diagonal (Lic := threeZoneDiscipline C) hu B
  · intro heq
    have hpre := congrArg SubexpSignature.preorder heq
    have hle : (discretePreorder ThreeZone).le .l .r ↔ chainPreorderThreeZone.le .l .r := by
      have h' : (extractedSignature (threeZoneDiscipline C)).preorder.le .l .r ↔
          (extractedSignature (orderedThreeZoneDiscipline C)).preorder.le .l .r := by
        rw [hpre]
      exact h'
    have hlr : (discretePreorder ThreeZone).le .l .r := hle.mpr trivial
    cases hlr

/-- Resource separation in `exa:three-zones` for the extracted calculus `TZ`:
1. `p : X ⊢ I` is derivable (weakening in `p`);
2. `r : X ⊢ I` is NOT derivable (`r ∉ W`);
3. `ℓ : X ⊢ X ⊗ X` is NOT derivable (`ℓ ∉ C`);
4. `r : X ⊢ X ⊗ X` IS derivable (contraction in `r`). -/
theorem threeZone_resource_separation {At : Type uA} (x : At) :
    Nonempty (TZ (extractedSignature (threeZoneDiscipline C)) {(.p, .atom x)} .unit) ∧
    IsEmpty (TZ (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit) ∧
    IsEmpty (TZ (extractedSignature (threeZoneDiscipline C))
      {(.l, .atom x)} (.tensor (.atom x) (.atom x))) ∧
    Nonempty (TZ (extractedSignature (threeZoneDiscipline C))
      {(.r, .atom x)} (.tensor (.atom x) (.atom x))) := by
  set S := extractedSignature (threeZoneDiscipline C)
  have hSig := threeZone_extractedSignature C
  have hpW : ThreeZone.p ∈ S.W := by rw [hSig.1]; simp
  have hrW : ThreeZone.r ∉ S.W := by rw [hSig.1]; simp
  have hrC : ThreeZone.r ∈ S.C := by rw [hSig.2]; simp
  have hlC : ThreeZone.l ∉ S.C := by rw [hSig.2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa using TZ.weak hpW (.atom x) (TZ.unitR (S := S))⟩
  · refine ⟨fun π ↦ ?_⟩
    have hcf := cutElimination π
    have hemp : IsEmpty (TZCutFree S {(.r, .atom x)} .unit) := by
      apply isEmpty_cutFree_unit_of_atoms_no_weak (by simp)
      intro y hy
      simp only [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨hrW, x, rfl⟩
    exact hemp.false hcf
  · refine ⟨fun π ↦ ?_⟩
    have hcf := cutElimination π
    have hle := atomCount_le_of_cutFree_no_contr hcf (by
      intro y hy
      simp only [Multiset.mem_singleton] at hy
      subst hy
      exact hlC)
    simp at hle
  · refine ⟨?_⟩
    have h1 : TZ S ({(ThreeZone.r, .atom x)} + {(ThreeZone.r, .atom x)})
        (.tensor (.atom x) (.atom x)) :=
      .tensorR (.ax ThreeZone.r (.atom x)) (.ax ThreeZone.r (.atom x))
    have h1' : TZ S ((.r, .atom x) ::ₘ (.r, .atom x) ::ₘ 0) (.tensor (.atom x) (.atom x)) := by
      simpa using h1
    simpa using TZ.contr hrC (.atom x) h1'

/-- Concrete disproof of cut elimination for the literal unguarded `cut` rule (`def:tz`) on the
paper's own three-zone discipline (`exa:three-zones`): both `r : X ⊢ I` and `ℓ : X ⊢ X ⊗ X`
become derivable in `TZLiteral`, while neither admits a cut-free derivation. -/
theorem threeZone_literal_cut_counterexample {At : Type uA} (x : At) :
    (Nonempty (TZLiteral (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit) ∧
      IsEmpty (TZCutFree (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit)) ∧
    (Nonempty (TZLiteral (extractedSignature (threeZoneDiscipline C))
        {(.l, .atom x)} (.tensor (.atom x) (.atom x))) ∧
      IsEmpty (TZCutFree (extractedSignature (threeZoneDiscipline C))
        {(.l, .atom x)} (.tensor (.atom x) (.atom x)))) := by
  set S := extractedSignature (threeZoneDiscipline C)
  have hSig := threeZone_extractedSignature C
  have hpW : ThreeZone.p ∈ S.W := by rw [hSig.1]; simp
  have hrW : ThreeZone.r ∉ S.W := by rw [hSig.1]; simp
  have hrC : ThreeZone.r ∈ S.C := by rw [hSig.2]; simp
  have hlC : ThreeZone.l ∉ S.C := by rw [hSig.2]; simp
  exact ⟨literal_cut_not_admissible_of_weak S hpW hrW x,
    literal_cut_not_admissible_of_contr S hrC hlC x⟩

end ThreeZoneDisciplines

/-! ### Two-block neural architecture (`exa:two-block-neural`) -/

/-- Parameters of the two-block neural architecture of `exa:two-block-neural`:
linear weight maps `W_M, W_R, W_X, V_H, V_M`, biases `b, c`, and componentwise activations
`σ, τ : ℝ → ℝ` on real coordinate spaces `ℝ^m, ℝ^r, ℝ^d, ℝ^h, ℝ^k`. -/
structure TwoBlockNeuralData (m r d h k : ℕ) where
  /-- Persistent-memory weight matrix `W_M : ℝ^m →ₗ[ℝ] ℝ^h`. -/
  wM : (Fin m → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- Retrieved-context weight matrix `W_R : ℝ^r →ₗ[ℝ] ℝ^h`. -/
  wR : (Fin r → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- Current-observation weight matrix `W_X : ℝ^d →ₗ[ℝ] ℝ^h`. -/
  wX : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- First-layer bias `b ∈ ℝ^h`. -/
  b : Fin h → ℝ
  /-- First-layer componentwise activation `σ : ℝ → ℝ`. -/
  σ : ℝ → ℝ
  /-- Hidden-state weight matrix `V_H : ℝ^h →ₗ[ℝ] ℝ^k`. -/
  vH : (Fin h → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  /-- Second-layer persistent-memory weight matrix `V_M : ℝ^m →ₗ[ℝ] ℝ^k`. -/
  vM : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  /-- Second-layer bias `c ∈ ℝ^k`. -/
  c : Fin k → ℝ
  /-- Second-layer componentwise activation `τ : ℝ → ℝ`. -/
  τ : ℝ → ℝ

section TwoBlockType

variable {m r d h k : ℕ} (N : TwoBlockNeuralData m r d h k)

/-- First neural block `f(m, r, x) = σ(W_M m + W_R r + W_X x + b)` as a morphism
`J_p(ℝ^m) ⊗ J_r(ℝ^r) ⊗ J_ℓ(ℝ^d) ⟶ J_ℓ(ℝ^h)` in `Arch (OutputZone ThreeZone) (Type 0)`
(`exa:two-block-neural`). -/
noncomputable def neuralBlockF :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) :=
  let projM : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin m → ℝ) := Limits.prod.fst
  let projR : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin r → ℝ) := Limits.prod.snd ≫ Limits.prod.fst
  let projX : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin d → ℝ) := Limits.prod.snd ≫ Limits.prod.snd
  ofCarrierHom <| TypeCat.ofHom fun u ↦ fun i ↦
    N.σ ((N.wM (projM u) + N.wR (projR u) + N.wX (projX u) + N.b) i)

/-- Second neural block `g(h, m) = τ(V_H h + V_M m + c)` as a morphism
`J_ℓ(ℝ^h) ⊗ J_p(ℝ^m) ⟶ Out(ℝ^k)` in `Arch (OutputZone ThreeZone) (Type 0)`
(`exa:two-block-neural`). -/
noncomputable def neuralBlockG :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ) :=
  let projH : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
      (Fin h → ℝ) := Limits.prod.fst
  let projM : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
      (Fin m → ℝ) := Limits.prod.snd
  ofCarrierHom <| TypeCat.ofHom fun u ↦ fun i ↦
    N.τ ((N.vH (projH u) + N.vM (projM u) + N.c) i)

/-- Explicit carrier representation of `neuralBlockF` (`exa:two-block-neural`). -/
theorem neuralBlockF_eq_ofCarrierHom :
    let projM : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
        (Fin m → ℝ) := Limits.prod.fst
    let projR : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
        (Fin r → ℝ) := Limits.prod.snd ≫ Limits.prod.fst
    let projX : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
        (Fin d → ℝ) := Limits.prod.snd ≫ Limits.prod.snd
    neuralBlockF N =
      ofCarrierHom
        (Δ := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ))
        (TypeCat.ofHom fun u ↦ fun i ↦
          N.σ ((N.wM (projM u) + N.wR (projR u) + N.wX (projX u) + N.b) i)) := by rfl

/-- Explicit carrier representation of `neuralBlockG` (`exa:two-block-neural`). -/
theorem neuralBlockG_eq_ofCarrierHom :
    let projH : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
        (Fin h → ℝ) := Limits.prod.fst
    let projM : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
        (Fin m → ℝ) := Limits.prod.snd
    neuralBlockG N =
      ofCarrierHom
        (Δ := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ))
        (TypeCat.ofHom fun u ↦ fun i ↦
          N.τ ((N.vH (projH u) + N.vM (projM u) + N.c) i)) := by rfl

end TwoBlockType

private lemma arch_associator_inv_eq {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X Y W : Arch Z C) :
    (α_ X Y W).inv = ofCarrierHom (carrierAssocIso X Y W).inv := by
  calc (α_ X Y W).inv
      = (ofCarrierHom (carrierAssocIso X Y W).inv ≫ (α_ X Y W).hom) ≫ (α_ X Y W).inv := by
          rw [arch_associator_hom, ← ofCarrierHom_comp, Iso.inv_hom_id, ofCarrierHom_id,
            Category.id_comp]
    _ = ofCarrierHom (carrierAssocIso X Y W).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma eqToHom_ctxCarrier_proj_local {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    {Γ Δ : List (Z × C)} (h : Γ = Δ) (i : Fin Δ.length) (hi : i.1 < Γ.length) :
    eqToHom (congrArg ctxCarrier h) ≫ ctxCarrierProj Δ i =
      ctxCarrierProj Γ ⟨i.1, hi⟩ ≫ eqToHom (by subst h; rfl) := by
  subst h
  simp

private lemma carrierAssocIso_hom_proj {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (A B D : Arch Z C)
    (i : Fin (A.append (B.append D)).ctx.length)
    (hi : i.1 < ((A.append B).append D).ctx.length) :
    (carrierAssocIso A B D).hom ≫ ctxCarrierProj (A.append (B.append D)).ctx i =
      ctxCarrierProj ((A.append B).append D).ctx ⟨i.1, hi⟩ ≫
        eqToHom (by simp only [Arch.append_ctx, List.append_assoc]) := by
  change eqToHom (congrArg ctxCarrier (List.append_assoc A.ctx B.ctx D.ctx)) ≫
      ctxCarrierProj (A.append (B.append D)).ctx i = _
  exact eqToHom_ctxCarrier_proj_local (List.append_assoc A.ctx B.ctx D.ctx) i hi

private lemma carrierAssocIso_inv_proj {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (A B D : Arch Z C)
    (i : Fin ((A.append B).append D).ctx.length)
    (hi : i.1 < (A.append (B.append D)).ctx.length) :
    (carrierAssocIso A B D).inv ≫ ctxCarrierProj ((A.append B).append D).ctx i =
      ctxCarrierProj (A.append (B.append D)).ctx ⟨i.1, hi⟩ ≫
        eqToHom (by simp only [Arch.append_ctx, List.append_assoc]) := by
  change eqToHom (congrArg ctxCarrier (List.append_assoc A.ctx B.ctx D.ctx).symm) ≫
      ctxCarrierProj ((A.append B).append D).ctx i = _
  exact eqToHom_ctxCarrier_proj_local (List.append_assoc A.ctx B.ctx D.ctx).symm i hi

private lemma ctxCarrierProj_congr_ex {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    {Γ : List (Z × C)} {i j : Fin Γ.length} (h : i = j) :
    ctxCarrierProj Γ i = ctxCarrierProj Γ j ≫ eqToHom (by subst h; rfl) := by
  subst h
  simp

private lemma ctxCarrierProj_singleton_mk0 {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (z : Z) (A : C)
    (h : 0 < ([(z, A)] : List (Z × C)).length) :
    ctxCarrierProj [(z, A)] ⟨0, h⟩ = 𝟙 A :=
  ctxCarrierProj_singleton z A

private lemma ctxCarrierProj_cons_mk0 {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (z : Z) (A : C) (b : Z × C) (rest : List (Z × C))
    (h : 0 < ((z, A) :: b :: rest).length) :
    ctxCarrierProj ((z, A) :: b :: rest) ⟨0, h⟩ = Limits.prod.fst :=
  ctxCarrierProj_cons_zero z A b rest

private lemma carrierTensorIso_cons_hom {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    (z : Z) (A : C) (a : Z × C) (rest : List (Z × C)) :
    (carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).hom =
      𝟙 (A ⨯ ctxCarrier (a :: rest)) := by
  apply Limits.prod.hom_ext
  · have h := ctxCarrierTensorIso_hom_fst_proj [(z, A)] (a :: rest) ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, eqToHom_refl,
      ctxCarrierProj_cons_mk0, ctxCarrierProj_singleton_mk0] at h
    have h' :
        (carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).hom ≫ Limits.prod.fst ≫ 𝟙 A =
          Limits.prod.fst ≫ 𝟙 A := h
    exact (congrArg ((carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).hom ≫ ·)
        (Category.comp_id _).symm).trans <|
      h'.trans <| (Category.comp_id _).trans (Category.id_comp _).symm
  · apply ctxCarrier_hom_ext
    intro j
    rcases j with ⟨k, hk⟩
    have h := ctxCarrierTensorIso_hom_snd_proj [(z, A)] (a :: rest) ⟨k, hk⟩
    have hk' : k + 1 < ((z, A) :: a :: rest).length := by
      simp only [List.length_cons] at hk ⊢; omega
    have hidx : (⟨([(z, A)] : List (Z × C)).length + k, by
        simp only [List.length_cons, List.length_append] at hk ⊢; omega⟩ :
        Fin ([(z, A)] ++ (a :: rest)).length) = ⟨k + 1, hk'⟩ :=
      Fin.ext (Nat.add_comm 1 k)
    have hr :
        ctxCarrierProj ([(z, A)] ++ a :: rest)
            ⟨([(z, A)] : List (Z × C)).length + k, by
              simp only [List.length_cons, List.length_append] at hk ⊢; omega⟩ ≫
            eqToHom (by
              simp only [List.length_singleton, List.cons_append, List.nil_append,
                Nat.add_comm 1 k, List.getElem_cons_succ]) =
          Limits.prod.snd ≫ ctxCarrierProj (a :: rest) ⟨k, hk⟩ := by
      rw [ctxCarrierProj_congr_ex hidx]
      simp only [List.cons_append, List.nil_append]
      rw [ctxCarrierProj_cons_succ]
      simp
    have h' :
        (carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).hom ≫ Limits.prod.snd ≫
            ctxCarrierProj (a :: rest) ⟨k, hk⟩ =
          𝟙 (A ⨯ ctxCarrier (a :: rest)) ≫ Limits.prod.snd ≫
            ctxCarrierProj (a :: rest) ⟨k, hk⟩ :=
      h.trans (hr.trans (Category.id_comp _).symm)
    exact (Category.assoc _ _ _).trans <| h'.trans (Category.assoc _ _ _).symm

private lemma carrierTensorIso_cons_inv {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    (z : Z) (A : C) (a : Z × C) (rest : List (Z × C)) :
    (carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).inv =
      𝟙 (A ⨯ ctxCarrier (a :: rest)) := by
  apply (cancel_epi (carrierTensorIso (Arch.singleton z A) ⟨a :: rest⟩).hom).mp
  rw [Iso.hom_inv_id, carrierTensorIso_cons_hom z A a rest]
  exact (Category.id_comp _).symm

private lemma prod_two_one_ext {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]
    {A₁ A₂ A₃ : C} (f : (A₁ ⨯ A₂) ⨯ A₃ ⟶ A₁ ⨯ (A₂ ⨯ A₃))
    (h1 : f ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.fst)
    (h2 : f ≫ Limits.prod.snd ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.snd)
    (h3 : f ≫ Limits.prod.snd ≫ Limits.prod.snd = Limits.prod.snd) :
    f = Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) := by
  apply Limits.prod.hom_ext
  · simp [h1]
  · apply Limits.prod.hom_ext
    · simp [h2]
    · simp [h3]

private lemma prod_two_two_ext {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]
    {A₁ A₂ A₃ A₄ : C} (f : (A₁ ⨯ A₂) ⨯ (A₃ ⨯ A₄) ⟶ A₁ ⨯ (A₂ ⨯ (A₃ ⨯ A₄)))
    (h1 : f ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.fst)
    (h2 : f ≫ Limits.prod.snd ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.snd)
    (h3 : f ≫ Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst =
      Limits.prod.snd ≫ Limits.prod.fst)
    (h4 : f ≫ Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.snd) :
    f = Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) := by
  apply Limits.prod.hom_ext
  · simp [h1]
  · apply Limits.prod.hom_ext
    · simp [h2]
    · apply Limits.prod.hom_ext
      · simp [h3]
      · simp [h4]

private lemma prod_three_one_ext {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]
    {A₁ A₂ A₃ A₄ : C} (f : A₁ ⨯ (A₂ ⨯ (A₃ ⨯ A₄)) ⟶ (A₁ ⨯ (A₂ ⨯ A₃)) ⨯ A₄)
    (h1 : f ≫ Limits.prod.fst ≫ Limits.prod.fst = Limits.prod.fst)
    (h2 : f ≫ Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst =
      Limits.prod.snd ≫ Limits.prod.fst)
    (h3 : f ≫ Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst)
    (h4 : f ≫ Limits.prod.snd = Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd) :
    f = Limits.prod.lift
      (Limits.prod.lift Limits.prod.fst
        (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
          (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst)))
      (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd) := by
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext
    · simp [h1]
    · apply Limits.prod.hom_ext
      · simp [h2]
      · simp [h3]
  · simp [h4]

private lemma ctxCarrierTensorIso_two_one_inv {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    (z₁ z₂ z₃ : Z) (A₁ A₂ A₃ : C) :
    ((ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂)] [(z₃, A₃)]).inv :
        (A₁ ⨯ A₂) ⨯ A₃ ⟶ A₁ ⨯ (A₂ ⨯ A₃)) =
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) := by
  apply prod_two_one_ext
  · have h := ctxCarrierTensorIso_inv_proj_left [(z₁, A₁), (z₂, A₂)] [(z₃, A₃)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_mk0] at h
    exact h.trans (congrArg (Limits.prod.fst ≫ ·) (Category.comp_id _))
  · have h := ctxCarrierTensorIso_inv_proj_left [(z₁, A₁), (z₂, A₂)] [(z₃, A₃)] ⟨1, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_cons_mk0,
      ctxCarrierProj_singleton_mk0] at h
    exact h.trans (congrArg (Limits.prod.fst ≫ ·) ((Category.comp_id _).trans (Category.comp_id _)))
  · have h := ctxCarrierTensorIso_inv_proj_right [(z₁, A₁), (z₂, A₂)] [(z₃, A₃)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_singleton_mk0] at h
    exact (congrArg (fun φ ↦
      (ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂)] [(z₃, A₃)]).inv ≫
        Limits.prod.snd ≫ φ) (Category.comp_id _).symm).trans
      (h.trans ((congrArg (Limits.prod.snd ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)))

private lemma ctxCarrierTensorIso_two_two_inv {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    (z₁ z₂ z₃ z₄ : Z) (A₁ A₂ A₃ A₄ : C) :
    ((ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)]).inv :
        (A₁ ⨯ A₂) ⨯ (A₃ ⨯ A₄) ⟶ A₁ ⨯ (A₂ ⨯ (A₃ ⨯ A₄))) =
      Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) := by
  apply prod_two_two_ext
  · have h := ctxCarrierTensorIso_inv_proj_left
      [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_mk0] at h
    exact h.trans (congrArg (Limits.prod.fst ≫ ·) (Category.comp_id _))
  · have h := ctxCarrierTensorIso_inv_proj_left
      [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)] ⟨1, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_cons_mk0,
      ctxCarrierProj_singleton_mk0] at h
    exact h.trans (congrArg (Limits.prod.fst ≫ ·) ((Category.comp_id _).trans (Category.comp_id _)))
  · have h := ctxCarrierTensorIso_inv_proj_right
      [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_cons_mk0] at h
    exact h.trans (congrArg (Limits.prod.snd ≫ ·) (Category.comp_id _))
  · have h := ctxCarrierTensorIso_inv_proj_right
      [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)] ⟨1, by simp⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_singleton_mk0] at h
    exact (congrArg (fun φ ↦
      (ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂)] [(z₃, A₃), (z₄, A₄)]).inv ≫
        Limits.prod.snd ≫ Limits.prod.snd ≫ φ) (Category.comp_id _).symm).trans
      (h.trans (congrArg (Limits.prod.snd ≫ ·) ((Category.comp_id _).trans (Category.comp_id _))))

private lemma ctxCarrierTensorIso_three_one_hom {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    (z₁ z₂ z₃ z₄ : Z) (A₁ A₂ A₃ A₄ : C) :
    ((ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)]).hom :
        A₁ ⨯ (A₂ ⨯ (A₃ ⨯ A₄)) ⟶ (A₁ ⨯ (A₂ ⨯ A₃)) ⨯ A₄) =
      Limits.prod.lift
        (Limits.prod.lift Limits.prod.fst
          (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
            (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst)))
        (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd) := by
  apply prod_three_one_ext
  · have h := ctxCarrierTensorIso_hom_fst_proj
      [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_mk0] at h
    exact h.trans (Category.comp_id _)
  · have h := ctxCarrierTensorIso_hom_fst_proj
      [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)] ⟨1, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_cons_mk0] at h
    exact h.trans (Category.comp_id _)
  · have h := ctxCarrierTensorIso_hom_fst_proj
      [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)] ⟨2, by simp⟩
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_cons_mk0,
      ctxCarrierProj_singleton_mk0] at h
    exact ((congrArg
      (fun φ ↦ (ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)]).hom ≫
        Limits.prod.fst ≫ Limits.prod.snd ≫ φ) (Category.comp_id _).symm).trans h).trans
      (Category.comp_id _)
  · have h := ctxCarrierTensorIso_hom_snd_proj
      [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)] ⟨0, by simp⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      eqToHom_refl, ctxCarrierProj_cons_succ, ctxCarrierProj_singleton_mk0] at h
    exact ((congrArg
      ((ctxCarrierTensorIso [(z₁, A₁), (z₂, A₂), (z₃, A₃)] [(z₄, A₄)]).hom ≫ ·)
      (Category.comp_id _).symm).trans h).trans
      ((Category.comp_id _).trans
        (congrArg (fun φ ↦ Limits.prod.snd ≫ Limits.prod.snd ≫ φ) (Category.comp_id _)))

private lemma threeZone_p_mem (C : Type uC) [Category.{vC} C] [HasFiniteProducts C] :
    ThreeZone.p ∈ (threeZoneDiscipline C).C := by
  simp [threeZoneDiscipline]

private noncomputable def twoBlockWiringGen (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]
    (M_obj R_obj X_obj : C) :
    (oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj) ⟶
      ((oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj)) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj :=
  let M := (oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj
  (((embedOutputFunctor ThreeZone C).map
      ((threeZoneDiscipline C).diagonal (threeZone_p_mem C) M_obj)) ⊗ₘ 𝟙 RX) ≫
    (α_ M M RX).hom ≫
    (𝟙 M ⊗ₘ (β_ M RX).hom) ≫
    (α_ M RX M).inv

private lemma twoBlockCompositeGen_eq (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]
    (M_obj R_obj X_obj H_obj Y_obj : C)
    (fMap : carrier ((oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj)) ⟶
      carrier ((oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj H_obj))
    (gMap : carrier ((oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj H_obj ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj) ⟶
      carrier ((oneZoneEmbedding (OutputZone ThreeZone) C none).obj Y_obj)) :
    twoBlockWiringGen C M_obj R_obj X_obj ≫
        (ofCarrierHom fMap ⊗ₘ 𝟙 ((oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj)) ≫
        ofCarrierHom gMap =
      ofCarrierHom
        (Limits.prod.lift fMap
          ((carrierTensorIso
            ((oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj)
            ((oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj ⊗
              (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj)).hom ≫
            Limits.prod.fst) ≫
          (carrierTensorIso
            ((oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj H_obj)
            ((oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj)).inv ≫
          gMap) := by
  let M := (oneZoneEmbedding (OutputZone ThreeZone) C (some .p)).obj M_obj
  let R := (oneZoneEmbedding (OutputZone ThreeZone) C (some .r)).obj R_obj
  let X := (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj X_obj
  let RX := R.append X
  let H_arch := (oneZoneEmbedding (OutputZone ThreeZone) C (some .l)).obj H_obj
  let Y_arch := (oneZoneEmbedding (OutputZone ThreeZone) C none).obj Y_obj
  have hdiag0 :
      (embedOutputFunctor ThreeZone C).map
          ((threeZoneDiscipline C).diagonal (threeZone_p_mem C) M_obj) =
        ofCarrierHom (Γ := M) (Δ := M ⊗ M) (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj)) := by
    let Γ₀ := (oneZoneEmbedding ThreeZone C ThreeZone.p).obj M_obj
    have h :
        (embedOutputFunctor ThreeZone C).map
            ((threeZoneDiscipline C).diagonal (threeZone_p_mem C) M_obj) =
          ofCarrierHom (Γ := M) (Δ := M ⊗ M)
            (eqToHom (carrier_embedOutputObj ThreeZone C Γ₀) ≫
              Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) ≫
              eqToHom (carrier_embedOutputObj ThreeZone C (Γ₀ ⊗ Γ₀)).symm) :=
      embedOutputFunctor_map_ofCarrierHom ThreeZone C
        (Γ := Γ₀) (Δ := Γ₀ ⊗ Γ₀) (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj))
    have hL : eqToHom (carrier_embedOutputObj ThreeZone C Γ₀) = (𝟙 M_obj : M_obj ⟶ M_obj) :=
      eqToHom_refl M_obj rfl
    have hR :
        eqToHom (carrier_embedOutputObj ThreeZone C (Γ₀ ⊗ Γ₀)).symm =
          (𝟙 (M_obj ⨯ M_obj) : M_obj ⨯ M_obj ⟶ M_obj ⨯ M_obj) :=
      eqToHom_refl (M_obj ⨯ M_obj) rfl
    have hbody :
        eqToHom (carrier_embedOutputObj ThreeZone C Γ₀) ≫
            Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) ≫
            eqToHom (carrier_embedOutputObj ThreeZone C (Γ₀ ⊗ Γ₀)).symm =
          Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) := by
      have hm1 := congrArg
        (fun (g : carrier (Γ₀ ⊗ Γ₀) ⟶ carrier (embedOutputObj (Γ₀ ⊗ Γ₀))) ↦
          eqToHom (carrier_embedOutputObj ThreeZone C Γ₀) ≫
            (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) : carrier Γ₀ ⟶ carrier (Γ₀ ⊗ Γ₀)) ≫ g)
        hR
      have hm2 := congrArg
        (fun (f : carrier (embedOutputObj Γ₀) ⟶ carrier Γ₀) ↦
          f ≫ (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) : carrier Γ₀ ⟶ carrier (Γ₀ ⊗ Γ₀)) ≫
            (𝟙 (M_obj ⨯ M_obj) :
              carrier (Γ₀ ⊗ Γ₀) ⟶ carrier (embedOutputObj (Γ₀ ⊗ Γ₀))))
        hL
      refine hm1.trans (hm2.trans ?_)
      change (𝟙 M_obj : M_obj ⟶ M_obj) ≫ Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj) ≫
          𝟙 (M_obj ⨯ M_obj) = _
      simp
    exact h.trans (congrArg (ofCarrierHom (Γ := M) (Δ := M ⊗ M)) hbody)
  have hdiag_t :
      (((embedOutputFunctor ThreeZone C).map
          ((threeZoneDiscipline C).diagonal (threeZone_p_mem C) M_obj)) ⊗ₘ 𝟙 (R ⊗ X)) =
        ofCarrierHom (Γ := M) (Δ := M ⊗ M) (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj)) ⊗ₘ
          𝟙 (R ⊗ X) :=
    congrArg (· ⊗ₘ 𝟙 (R ⊗ X)) hdiag0
  revert fMap gMap
  dsimp only [twoBlockWiringGen]
  change ∀ (fMap : carrier (M ⊗ (R ⊗ X)) ⟶ carrier H_arch)
      (gMap : carrier (H_arch ⊗ M) ⟶ carrier Y_arch),
    ((((embedOutputFunctor ThreeZone C).map
        ((threeZoneDiscipline C).diagonal (threeZone_p_mem C) M_obj)) ⊗ₘ 𝟙 (R ⊗ X)) ≫
      (α_ M M (R ⊗ X)).hom ≫
      (𝟙 M ⊗ₘ (β_ M (R ⊗ X)).hom) ≫
      (α_ M (R ⊗ X) M).inv) ≫
      (ofCarrierHom fMap ⊗ₘ 𝟙 M) ≫
      ofCarrierHom gMap =
    ofCarrierHom
      (Limits.prod.lift fMap ((carrierTensorIso M (R ⊗ X)).hom ≫ Limits.prod.fst) ≫
        (carrierTensorIso H_arch M).inv ≫ gMap)
  rw [hdiag_t]
  simp only [arch_tensorObj]
  intro fMap gMap
  let d0 : carrier M ⟶ carrier (M.append M) := Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj)
  let dMap : carrier (M.append RX) ⟶ carrier ((M.append M).append RX) :=
    (carrierTensorIso M RX).hom ≫ Limits.prod.map d0 (𝟙 (carrier RX)) ≫
      (carrierTensorIso (M.append M) RX).inv
  have hdiag_step :
      archTensorHom (ofCarrierHom (Γ := M) (Δ := M.append M) d0)
          (ofCarrierHom (𝟙 (carrier RX))) =
        ofCarrierHom (Γ := M.append RX) (Δ := (M.append M).append RX) dMap :=
    archTensorHom_ofCarrierHom d0 (𝟙 (carrier RX))
  have hdiag :
      (ofCarrierHom (Γ := M) (Δ := M.append M) d0 ⊗ₘ 𝟙 RX) =
        ofCarrierHom (Γ := M.append RX) (Δ := (M.append M).append RX) dMap := by
    rw [← ofCarrierHom_id RX, arch_tensorHom]
    exact hdiag_step
  let wMap : carrier (M.append RX) ⟶ carrier ((M.append RX).append M) :=
    dMap ≫ (carrierAssocIso M M RX).hom ≫
      ((carrierTensorIso M (M.append RX)).hom ≫
        Limits.prod.map (𝟙 (carrier M)) (carrierBraidIso M RX).hom ≫
        (carrierTensorIso M (RX.append M)).inv) ≫
      (carrierAssocIso M RX M).inv
  have hwire :
      (((ofCarrierHom (Γ := M) (Δ := M.append M) d0 ⊗ₘ 𝟙 RX) ≫
          (α_ M M RX).hom ≫
          (𝟙 M ⊗ₘ (β_ M RX).hom) ≫
          (α_ M RX M).inv)) =
        ofCarrierHom (Γ := M.append RX) (Δ := (M.append RX).append M) wMap := by
    rw [hdiag, arch_associator_hom, arch_braiding_hom, arch_associator_inv_eq,
      ← ofCarrierHom_id M, arch_tensorHom, archTensorHom_ofCarrierHom,
      ← ofCarrierHom_comp, ← ofCarrierHom_comp, ← ofCarrierHom_comp]
    rfl
  have hc1 : (carrierTensorIso M RX).hom = 𝟙 (M_obj ⨯ (R_obj ⨯ X_obj)) :=
    carrierTensorIso_cons_hom (some ThreeZone.p) M_obj
      (some ThreeZone.r, R_obj) [(some ThreeZone.l, X_obj)]
  have hc2 : (carrierTensorIso M (M.append RX)).hom =
      𝟙 (M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj))) :=
    carrierTensorIso_cons_hom (some ThreeZone.p) M_obj
      (some ThreeZone.p, M_obj) [(some ThreeZone.r, R_obj), (some ThreeZone.l, X_obj)]
  have hc3 : (carrierTensorIso M (RX.append M)).inv =
      𝟙 (M_obj ⨯ (R_obj ⨯ (X_obj ⨯ M_obj))) :=
    carrierTensorIso_cons_inv (some ThreeZone.p) M_obj
      (some ThreeZone.r, R_obj) [(some ThreeZone.l, X_obj), (some ThreeZone.p, M_obj)]
  have ha1 : (carrierAssocIso M M RX).hom = 𝟙 (M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj))) :=
    eqToHom_refl (M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj))) rfl
  have ha2 : (carrierAssocIso M RX M).inv = 𝟙 (M_obj ⨯ (R_obj ⨯ (X_obj ⨯ M_obj))) :=
    eqToHom_refl (M_obj ⨯ (R_obj ⨯ (X_obj ⨯ M_obj))) rfl
  have hinv_MM_RX :
      (carrierTensorIso (M.append M) RX).inv =
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) :=
    ctxCarrierTensorIso_two_two_inv (some ThreeZone.p) (some ThreeZone.p) (some ThreeZone.r)
      (some ThreeZone.l) M_obj M_obj R_obj X_obj
  have hdMap :
      dMap =
        Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
          (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj))) := by
    have hdMap' :
        (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj)) ≫
            Limits.prod.map (Limits.prod.lift (𝟙 M_obj) (𝟙 M_obj)) (𝟙 (R_obj ⨯ X_obj)) ≫
            (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) :
              (M_obj ⨯ M_obj) ⨯ (R_obj ⨯ X_obj) ⟶ M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj)))) =
          Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
            (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj))) := by
      rw [Category.id_comp]
      apply Limits.prod.hom_ext
      · simp
      · apply Limits.prod.hom_ext <;> simp
    change (carrierTensorIso M RX).hom ≫ Limits.prod.map d0 (𝟙 (R_obj ⨯ X_obj)) ≫
        (carrierTensorIso (M.append M) RX).inv = _
    rw [hc1, hinv_MM_RX]
    exact hdMap'
  have hinv_RX_M :
      (carrierTensorIso RX M).inv =
        Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) :=
    ctxCarrierTensorIso_two_one_inv (some ThreeZone.r) (some ThreeZone.l) (some ThreeZone.p)
      R_obj X_obj M_obj
  have hbrMap :
      (carrierBraidIso M RX).hom =
        Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst) := by
    have hbrMap' :
        (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj)) ≫
            (Limits.prod.braiding M_obj (R_obj ⨯ X_obj)).hom ≫
            (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
              (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) :
              (R_obj ⨯ X_obj) ⨯ M_obj ⟶ R_obj ⨯ (X_obj ⨯ M_obj))) =
          Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
            (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst) := by
      rw [Category.id_comp]
      apply Limits.prod.hom_ext
      · simp
      · apply Limits.prod.hom_ext <;> simp
    change (carrierTensorIso M RX).hom ≫ (Limits.prod.braiding M_obj (R_obj ⨯ X_obj)).hom ≫
        (carrierTensorIso RX M).inv = _
    rw [hc1, hinv_RX_M]
    exact hbrMap'
  have hwMap_eq :
      wMap =
        Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
          (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
            (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst)) := by
    have hwMap' :
        (Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
              (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj))) ≫
            𝟙 (M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj))) ≫
            (𝟙 (M_obj ⨯ (M_obj ⨯ (R_obj ⨯ X_obj))) ≫
              Limits.prod.map (𝟙 M_obj)
                (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
                  (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst)) ≫
              𝟙 (M_obj ⨯ (R_obj ⨯ (X_obj ⨯ M_obj)))) ≫
            𝟙 (M_obj ⨯ (R_obj ⨯ (X_obj ⨯ M_obj)))) =
          Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
            (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
              (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst)) := by
      rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
      apply Limits.prod.hom_ext
      · simp
      · apply Limits.prod.hom_ext
        · simp
        · apply Limits.prod.hom_ext <;> simp
    change dMap ≫ (carrierAssocIso M M RX).hom ≫
        ((carrierTensorIso M (M.append RX)).hom ≫
          Limits.prod.map (𝟙 (carrier M)) (carrierBraidIso M RX).hom ≫
          (carrierTensorIso M (RX.append M)).inv) ≫
        (carrierAssocIso M RX M).inv = _
    rw [hdMap, ha1, ha2, hc2, hc3, hbrMap]
    exact hwMap'
  have hhom_MRX_M :
      (carrierTensorIso (M.append RX) M).hom =
        Limits.prod.lift
          (Limits.prod.lift Limits.prod.fst
            (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
              (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst)))
          (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd) :=
    ctxCarrierTensorIso_three_one_hom (some ThreeZone.p) (some ThreeZone.r) (some ThreeZone.l)
      (some ThreeZone.p) M_obj R_obj X_obj M_obj
  have hw_lift :
      wMap ≫ (carrierTensorIso (M.append RX) M).hom =
        Limits.prod.lift (𝟙 (carrier (M.append RX)))
          ((carrierTensorIso M RX).hom ≫ Limits.prod.fst) := by
    have hw_lift' :
        (Limits.prod.lift (Limits.prod.fst : M_obj ⨯ (R_obj ⨯ X_obj) ⟶ M_obj)
              (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
                (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.snd) Limits.prod.fst)) ≫
            Limits.prod.lift
              (Limits.prod.lift Limits.prod.fst
                (Limits.prod.lift (Limits.prod.snd ≫ Limits.prod.fst)
                  (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst)))
              (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd)) =
          Limits.prod.lift (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj)))
            (𝟙 (M_obj ⨯ (R_obj ⨯ X_obj)) ≫ Limits.prod.fst) := by
      rw [Category.id_comp]
      apply Limits.prod.hom_ext
      · apply Limits.prod.hom_ext
        · simp
        · apply Limits.prod.hom_ext <;> simp
      · simp
    rw [hwMap_eq, hhom_MRX_M, hc1]
    exact hw_lift'
  have hmid :
      (ofCarrierHom fMap ⊗ₘ 𝟙 M) =
        ofCarrierHom (Γ := (M.append RX).append M) (Δ := H_arch.append M)
          ((carrierTensorIso (M.append RX) M).hom ≫
            Limits.prod.map fMap (𝟙 (carrier M)) ≫
            (carrierTensorIso H_arch M).inv) := by
    rw [← ofCarrierHom_id M, arch_tensorHom, archTensorHom_ofCarrierHom]
  change (((ofCarrierHom (Γ := M) (Δ := M.append M) d0 ⊗ₘ 𝟙 RX) ≫
        (α_ M M RX).hom ≫ (𝟙 M ⊗ₘ (β_ M RX).hom) ≫ (α_ M RX M).inv)) ≫
      (ofCarrierHom fMap ⊗ₘ 𝟙 M) ≫ ofCarrierHom gMap = _
  rw [hwire, hmid, ← ofCarrierHom_comp, ← ofCarrierHom_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Category.assoc wMap, hw_lift, Limits.prod.lift_map_assoc, Category.id_comp,
    Category.comp_id]

section TwoBlockType

variable {m r d h k : ℕ} (N : TwoBlockNeuralData m r d h k)

/-- Licensed persistent-memory duplication and routing morphism
`J_p(M) ⊗ (J_r(R) ⊗ J_ℓ(X)) ⟶ (J_p(M) ⊗ (J_r(R) ⊗ J_ℓ(X))) ⊗ J_p(M)` built solely from the
licensed diagonal `δ_{p,M}` and symmetric monoidal structural isomorphisms
(`exa:two-block-neural`). -/
noncomputable def twoBlockWiring (m r d : ℕ) :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) :=
  twoBlockWiringGen (Type 0) (Fin m → ℝ) (Fin r → ℝ) (Fin d → ℝ)

/-- The persistent-memory duplication wiring `twoBlockWiring` belongs to the licensed diagram
class `DiagLic` (`exa:two-block-neural`). -/
theorem twoBlockWiring_mem_diagLic {At : Type uA} (ρ : At → Type 0) (m r d : ℕ) :
    DiagLic (threeZoneDiscipline (Type 0)) ρ (twoBlockWiring m r d) := by
  have hpC : ThreeZone.p ∈ (threeZoneDiscipline (Type 0)).C := by
    simp [threeZoneDiscipline]
  exact DiagLic.comp
    (DiagLic.tensor (DiagLic.diagonal hpC (Fin m → ℝ)) (DiagLic.id _))
    (DiagLic.comp (DiagLic.assocHom _ _ _)
      (DiagLic.comp (DiagLic.tensor (DiagLic.id _) (DiagLic.braidHom _ _))
        (DiagLic.assocInv _ _ _)))

/-- Composite morphism `J_p(M) ⊗ J_r(R) ⊗ J_ℓ(X) ⟶ Out(Y)` of the two-block neural
architecture (`exa:two-block-neural`), routing persistent memory `M` to both blocks via
`twoBlockWiring`. -/
noncomputable def twoBlockComposite :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ) :=
  twoBlockWiring m r d ≫
    (neuralBlockF N ⊗ₘ 𝟙 ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj
      (Fin m → ℝ))) ≫
    neuralBlockG N

/-- Explicit carrier representation of `twoBlockComposite`: it is the trivially parametrised
composite `g(f(m, r, x), m)` in `Arch (OutputZone ThreeZone) (Type 0)` (`exa:two-block-neural`). -/
theorem twoBlockComposite_eq_ofCarrierHom :
    let projM : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
        (Fin m → ℝ) := Limits.prod.fst
    let projR : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
        (Fin r → ℝ) := Limits.prod.snd ≫ Limits.prod.fst
    let projX : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
        (Fin d → ℝ) := Limits.prod.snd ≫ Limits.prod.snd
    twoBlockComposite N =
      ofCarrierHom
        (Δ := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ))
        (TypeCat.ofHom fun u ↦ fun i ↦
          let hVec : Fin h → ℝ := fun j ↦
            N.σ ((N.wM (projM u) + N.wR (projR u) + N.wX (projX u) + N.b) j)
          N.τ ((N.vH hVec + N.vM (projM u) + N.c) i)) := by
  intro projM projR projX
  let M_arch := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)
  let H_arch := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ)
  let Y_arch := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ)
  let fHom : carrier (M_arch ⊗ RX) ⟶ carrier H_arch :=
    TypeCat.ofHom fun u ↦ fun j ↦
      N.σ ((N.wM (projM u) + N.wR (projR u) + N.wX (projX u) + N.b) j)
  let gHom : carrier (H_arch ⊗ M_arch) ⟶ carrier Y_arch :=
    TypeCat.ofHom fun u ↦ fun i ↦
      N.τ ((N.vH ((Limits.prod.fst : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin h → ℝ)) u) +
        N.vM ((Limits.prod.snd : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin m → ℝ)) u) + N.c) i)
  have heq := twoBlockCompositeGen_eq (Type 0)
    (Fin m → ℝ) (Fin r → ℝ) (Fin d → ℝ) (Fin h → ℝ) (Fin k → ℝ) fHom gHom
  change twoBlockWiringGen (Type 0) (Fin m → ℝ) (Fin r → ℝ) (Fin d → ℝ) ≫
      (ofCarrierHom (Γ := M_arch ⊗ RX) (Δ := H_arch) fHom ⊗ₘ 𝟙 M_arch) ≫
      ofCarrierHom (Γ := H_arch ⊗ M_arch) (Δ := Y_arch) gHom = _
  rw [heq]
  congr 1
  have hcH :
      (carrierTensorIso H_arch M_arch).inv ≫ gHom =
        (gHom : carrier H_arch ⨯ carrier M_arch ⟶ carrier Y_arch) := by
    have h0 :
        (carrierTensorIso H_arch M_arch).inv = 𝟙 (carrier H_arch ⨯ carrier M_arch) :=
      carrierTensorIso_singleton_singleton_inv (Type 0) (some ThreeZone.l) (some ThreeZone.p)
        (Fin h → ℝ) (Fin m → ℝ)
    exact (congrArg (· ≫ (gHom : carrier H_arch ⨯ carrier M_arch ⟶ carrier Y_arch)) h0).trans
      (Category.id_comp _)
  have hf :
      Limits.prod.lift fHom ((carrierTensorIso M_arch RX).hom ≫ Limits.prod.fst) =
        Limits.prod.lift fHom projM := by
    have h0 := ctxCarrierTensorIso_hom_fst_proj M_arch.ctx RX.ctx ⟨0, by simp [M_arch]⟩
    have h0' :
        (carrierTensorIso M_arch RX).hom ≫ Limits.prod.fst ≫ 𝟙 (carrier M_arch) =
          (projM : carrier (M_arch.append RX) ⟶ Fin m → ℝ) ≫ 𝟙 (Fin m → ℝ) := h0
    have h1 :
        (carrierTensorIso M_arch RX).hom ≫
            (Limits.prod.fst : carrier M_arch ⨯ carrier RX ⟶ carrier M_arch) =
          projM := by
      have hL :
          (carrierTensorIso M_arch RX).hom ≫
              (Limits.prod.fst : carrier M_arch ⨯ carrier RX ⟶ carrier M_arch) =
            (carrierTensorIso M_arch RX).hom ≫ Limits.prod.fst ≫ 𝟙 (carrier M_arch) := by
        rw [Category.comp_id]
      have hR : (projM : carrier (M_arch.append RX) ⟶ Fin m → ℝ) ≫ 𝟙 (Fin m → ℝ) = projM :=
        Category.comp_id projM
      exact hL.trans (h0'.trans hR)
    exact congrArg (Limits.prod.lift fHom) h1
  change Limits.prod.lift fHom ((carrierTensorIso M_arch RX).hom ≫ Limits.prod.fst) ≫
      ((carrierTensorIso H_arch M_arch).inv ≫ gHom) = _
  rw [hcH, hf]
  ext u
  funext i
  have hfst :
      (Limits.prod.fst : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin h → ℝ))
          ((Limits.prod.lift fHom projM) u) = fHom u :=
    congrArg (fun (φ : carrier (M_arch ⊗ RX) ⟶ Fin h → ℝ) ↦ φ u)
      (Limits.prod.lift_fst (fHom : carrier (M_arch ⊗ RX) ⟶ (Fin h → ℝ)) projM)
  have hsnd :
      (Limits.prod.snd : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin m → ℝ))
          ((Limits.prod.lift fHom projM) u) = projM u :=
    congrArg (fun (φ : carrier (M_arch ⊗ RX) ⟶ Fin m → ℝ) ↦ φ u)
      (Limits.prod.lift_snd (fHom : carrier (M_arch ⊗ RX) ⟶ (Fin h → ℝ)) projM)
  change N.τ ((N.vH ((Limits.prod.fst : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin h → ℝ))
      ((Limits.prod.lift fHom projM) u)) +
    N.vM ((Limits.prod.snd : (Fin h → ℝ) ⨯ (Fin m → ℝ) ⟶ (Fin m → ℝ))
      ((Limits.prod.lift fHom projM) u)) + N.c) i) =
    N.τ ((N.vH (fHom u) + N.vM (projM u) + N.c) i)
  rw [hfst, hsnd]

/-- Pointwise evaluation of `twoBlockComposite N` on `(m, r, x)` (`exa:two-block-neural`). -/
theorem twoBlockComposite_apply
    (mVec : Fin m → ℝ) (rVec : Fin r → ℝ) (xVec : Fin d → ℝ) :
    ∀ u : carrier
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))),
      (Limits.prod.fst : carrier
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
              (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
          Fin m → ℝ) u = mVec →
      (Limits.prod.snd ≫ Limits.prod.fst : carrier
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
              (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
          Fin r → ℝ) u = rVec →
      (Limits.prod.snd ≫ Limits.prod.snd : carrier
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
              (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
          Fin d → ℝ) u = xVec →
      ∀ (b : ParamBlock
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
              (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)))
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ))),
        ArchHom.mk b = twoBlockComposite N →
        ∀ (p₀ : b.param),
          (Limits.prod.lift (TypeCat.ofHom fun _ : PUnit ↦ p₀)
            (TypeCat.ofHom fun _ : PUnit ↦ u) ≫ b.hom) PUnit.unit = fun i ↦
            N.τ ((N.vH (fun j ↦ N.σ ((N.wM mVec + N.wR rVec + N.wX xVec + N.b) j)) +
              N.vM mVec + N.c) i) := by
  intro u hm hr hx b hb p₀
  rw [twoBlockComposite_eq_ofCarrierHom N] at hb
  rcases Quotient.exact hb with ⟨iso, hiso⟩
  have hcomp := congrArg
    (fun φ ↦
      (Limits.prod.lift (TypeCat.ofHom fun _ : PUnit ↦ p₀)
        (TypeCat.ofHom fun _ : PUnit ↦ u) ≫ φ) PUnit.unit) hiso
  change _ = _ at hcomp
  rw [← hcomp]
  have hpt :
      (Limits.prod.lift (TypeCat.ofHom fun _ : PUnit ↦ p₀)
          (TypeCat.ofHom fun _ : PUnit ↦ u) ≫ Limits.prod.map iso.hom (𝟙 _)) ≫
        Limits.prod.snd =
      (TypeCat.ofHom fun _ : PUnit ↦ u) := by
    rw [Category.assoc, Limits.prod.map_snd, Category.comp_id, Limits.prod.lift_snd]
  change (ConcreteCategory.hom
      ((Limits.prod.lift (TypeCat.ofHom fun _ : PUnit ↦ p₀)
          (TypeCat.ofHom fun _ : PUnit ↦ u) ≫ Limits.prod.map iso.hom (𝟙 _) ≫
        Limits.prod.snd ≫ TypeCat.ofHom _))) PUnit.unit = _
  simp only [← Category.assoc]
  rw [hpt]
  change (fun i ↦
      N.τ ((N.vH (fun j ↦ N.σ ((N.wM
        ((Limits.prod.fst : carrier
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
              ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
                (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
            Fin m → ℝ) u) +
        N.wR ((Limits.prod.snd ≫ Limits.prod.fst : carrier
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
              ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
                (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
            Fin r → ℝ) u) +
        N.wX ((Limits.prod.snd ≫ Limits.prod.snd : carrier
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
              ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
                (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
            Fin d → ℝ) u) + N.b) j)) +
        N.vM ((Limits.prod.fst : carrier
            ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
              ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
                (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⟶
            Fin m → ℝ) u) + N.c) i)) = _
  rw [hm, hr, hx]

end TwoBlockType

section LinearTwoBlockFinVect

/-- Licensed persistent-memory duplication and routing morphism in `Arch (OutputZone ThreeZone)
(FGModuleCat ℝ)` (`exa:two-block-neural`). -/
noncomputable def linearTwoBlockWiring (m r d : ℕ) :
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj
          (FGModuleCat.of ℝ (Fin m → ℝ)) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj
            (FGModuleCat.of ℝ (Fin r → ℝ)) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj
            (FGModuleCat.of ℝ (Fin d → ℝ))) ⟶
      ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj
            (FGModuleCat.of ℝ (Fin m → ℝ)) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj
              (FGModuleCat.of ℝ (Fin r → ℝ)) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj
              (FGModuleCat.of ℝ (Fin d → ℝ)))) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj
          (FGModuleCat.of ℝ (Fin m → ℝ)) :=
  twoBlockWiringGen (FGModuleCat ℝ) (FGModuleCat.of ℝ (Fin m → ℝ))
    (FGModuleCat.of ℝ (Fin r → ℝ)) (FGModuleCat.of ℝ (Fin d → ℝ))

/-- The persistent-memory duplication wiring `linearTwoBlockWiring` belongs to `DiagLic`
over `FGModuleCat ℝ` (`exa:two-block-neural`). -/
theorem linearTwoBlockWiring_mem_diagLic {At : Type uA} (ρ : At → FGModuleCat ℝ) (m r d : ℕ) :
    DiagLic (threeZoneDiscipline (FGModuleCat ℝ)) ρ (linearTwoBlockWiring m r d) := by
  have hpC : ThreeZone.p ∈ (threeZoneDiscipline (FGModuleCat ℝ)).C := by
    simp [threeZoneDiscipline]
  exact DiagLic.comp
    (DiagLic.tensor (DiagLic.diagonal hpC (FGModuleCat.of ℝ (Fin m → ℝ))) (DiagLic.id _))
    (DiagLic.comp (DiagLic.assocHom _ _ _)
      (DiagLic.comp (DiagLic.tensor (DiagLic.id _) (DiagLic.braidHom _ _))
        (DiagLic.assocInv _ _ _)))

/-- Linear two-block instantiation directly in `FGModuleCat ℝ` (`FinVect_ℝ`), where
`σ = id`, `τ = id`, and `b = c = 0`, showing that `threeZoneDiscipline (FGModuleCat ℝ)`
genuinely instantiates the framework on `FinVect_ℝ` (`exa:two-block-neural`). -/
noncomputable def linearTwoBlockFinVectComposite {m r d h k : ℕ}
    (W_M : (Fin m → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_R : (Fin r → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_X : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (V_H : (Fin h → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (V_M : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj
          (FGModuleCat.of ℝ (Fin m → ℝ)) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj
            (FGModuleCat.of ℝ (Fin r → ℝ)) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj
            (FGModuleCat.of ℝ (Fin d → ℝ))) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj
        (FGModuleCat.of ℝ (Fin k → ℝ)) :=
  let M_obj := FGModuleCat.of ℝ (Fin m → ℝ)
  let R_obj := FGModuleCat.of ℝ (Fin r → ℝ)
  let X_obj := FGModuleCat.of ℝ (Fin d → ℝ)
  let H_obj := FGModuleCat.of ℝ (Fin h → ℝ)
  let Y_obj := FGModuleCat.of ℝ (Fin k → ℝ)
  let M := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj M_obj
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj R_obj ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj X_obj
  let fMap : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ H_obj :=
    Limits.prod.fst ≫ FGModuleCat.ofHom W_M +
      Limits.prod.snd ≫ Limits.prod.fst ≫ FGModuleCat.ofHom W_R +
      Limits.prod.snd ≫ Limits.prod.snd ≫ FGModuleCat.ofHom W_X
  let gMap : (H_obj ⨯ M_obj) ⟶ Y_obj :=
    Limits.prod.fst ≫ FGModuleCat.ofHom V_H +
      Limits.prod.snd ≫ FGModuleCat.ofHom V_M
  let blockF : M ⊗ RX ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj H_obj :=
    ofCarrierHom fMap
  let blockG :
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj H_obj ⊗ M ⟶
        (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj Y_obj :=
    ofCarrierHom gMap
  linearTwoBlockWiring m r d ≫ (blockF ⊗ₘ 𝟙 M) ≫ blockG

/-- Explicit carrier representation of `linearTwoBlockFinVectComposite` in `FGModuleCat ℝ`
(`exa:two-block-neural`). -/
theorem linearTwoBlockFinVectComposite_eq_ofCarrierHom {m r d h k : ℕ}
    (W_M : (Fin m → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_R : (Fin r → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_X : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (V_H : (Fin h → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (V_M : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    linearTwoBlockFinVectComposite W_M W_R W_X V_H V_M =
      ofCarrierHom
        ((Limits.prod.fst ≫ FGModuleCat.ofHom W_M +
            Limits.prod.snd ≫ Limits.prod.fst ≫ FGModuleCat.ofHom W_R +
            Limits.prod.snd ≫ Limits.prod.snd ≫ FGModuleCat.ofHom W_X) ≫
          FGModuleCat.ofHom V_H +
          Limits.prod.fst ≫ FGModuleCat.ofHom V_M) := by
  let M_obj := FGModuleCat.of ℝ (Fin m → ℝ)
  let R_obj := FGModuleCat.of ℝ (Fin r → ℝ)
  let X_obj := FGModuleCat.of ℝ (Fin d → ℝ)
  let H_obj := FGModuleCat.of ℝ (Fin h → ℝ)
  let Y_obj := FGModuleCat.of ℝ (Fin k → ℝ)
  let M := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj M_obj
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj R_obj ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj X_obj
  let H_arch := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj H_obj
  let Y_arch := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj Y_obj
  let fMap : carrier (M ⊗ RX) ⟶ carrier H_arch :=
    Limits.prod.fst ≫ FGModuleCat.ofHom W_M +
      Limits.prod.snd ≫ Limits.prod.fst ≫ FGModuleCat.ofHom W_R +
      Limits.prod.snd ≫ Limits.prod.snd ≫ FGModuleCat.ofHom W_X
  let gMap : carrier (H_arch ⊗ M) ⟶ carrier Y_arch :=
    Limits.prod.fst ≫ FGModuleCat.ofHom V_H +
      Limits.prod.snd ≫ FGModuleCat.ofHom V_M
  have heq := twoBlockCompositeGen_eq (FGModuleCat ℝ) M_obj R_obj X_obj H_obj Y_obj fMap gMap
  change twoBlockWiringGen (FGModuleCat ℝ) M_obj R_obj X_obj ≫
      (ofCarrierHom (Γ := M ⊗ RX) (Δ := H_arch) fMap ⊗ₘ 𝟙 M) ≫
      ofCarrierHom (Γ := H_arch ⊗ M) (Δ := Y_arch) gMap = _
  rw [heq]
  congr 1
  have hcH :
      (carrierTensorIso H_arch M).inv ≫ gMap =
        (gMap : carrier H_arch ⨯ carrier M ⟶ carrier Y_arch) := by
    have h0 :
        (carrierTensorIso H_arch M).inv = 𝟙 (carrier H_arch ⨯ carrier M) :=
      carrierTensorIso_singleton_singleton_inv (FGModuleCat ℝ)
        (some ThreeZone.l) (some ThreeZone.p) H_obj M_obj
    exact (congrArg (· ≫ (gMap : carrier H_arch ⨯ carrier M ⟶ carrier Y_arch)) h0).trans
      (Category.id_comp _)
  have hf :
      Limits.prod.lift fMap ((carrierTensorIso M RX).hom ≫ Limits.prod.fst) =
        Limits.prod.lift fMap (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) := by
    have h0 := ctxCarrierTensorIso_hom_fst_proj M.ctx RX.ctx ⟨0, by simp [M]⟩
    have h0' :
        (carrierTensorIso M RX).hom ≫ Limits.prod.fst ≫ 𝟙 (carrier M) =
          (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) ≫ 𝟙 M_obj := h0
    have h1 :
        (carrierTensorIso M RX).hom ≫
            (Limits.prod.fst : carrier M ⨯ carrier RX ⟶ carrier M) =
          (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) := by
      have hL :
          (carrierTensorIso M RX).hom ≫
              (Limits.prod.fst : carrier M ⨯ carrier RX ⟶ carrier M) =
            (carrierTensorIso M RX).hom ≫ Limits.prod.fst ≫ 𝟙 (carrier M) := by
        rw [Category.comp_id]
      have hR :
          (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) ≫ 𝟙 M_obj =
            (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) :=
        Category.comp_id _
      exact hL.trans (h0'.trans hR)
    exact congrArg (Limits.prod.lift fMap) h1
  change Limits.prod.lift fMap ((carrierTensorIso M RX).hom ≫ Limits.prod.fst) ≫
      ((carrierTensorIso H_arch M).inv ≫ gMap) = _
  rw [hcH, hf]
  let fMap' : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ H_obj := fMap
  have hgoal :
      Limits.prod.lift fMap' (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) ≫
          (Limits.prod.fst ≫ FGModuleCat.ofHom V_H + Limits.prod.snd ≫ FGModuleCat.ofHom V_M) =
        fMap' ≫ FGModuleCat.ofHom V_H +
          (Limits.prod.fst : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ M_obj) ≫ FGModuleCat.ofHom V_M := by
    rw [Preadditive.comp_add, Limits.prod.lift_fst_assoc, Limits.prod.lift_snd_assoc]
  exact hgoal

end LinearTwoBlockFinVect

end Papers.arxiv_2603_28946
