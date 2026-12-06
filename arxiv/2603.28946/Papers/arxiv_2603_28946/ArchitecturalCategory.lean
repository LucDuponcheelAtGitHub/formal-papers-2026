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

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Categorized Architectures: The Symmetric Monoidal Category `Arch`

This module formalizes Section 2.1 ("Typed resource contexts and the architectural category")
of Carlos Ramírez Ovalle, *From Categorized Neural Architectures to Subexponential Proof Theory*
(`arXiv:2603.28946`).

## Main definitions

* `Papers.arxiv_2603_28946.Arch`: the architectural category `Arch_Z` over a category `C`
  with finite products and a zone label type `Z` (`def:typed-context`, `def:arch`).
* `Papers.arxiv_2603_28946.ctxCarrier`: the product carrier `⟦Γ⟧` of a typed resource context
  (`def:typed-context`).
* `Papers.arxiv_2603_28946.ctxCarrierTensorIso`: the canonical carrier isomorphism
  `μ_{Γ,Δ} : ⟦Γ ⊗ Δ⟧ ≅ ⟦Γ⟧ × ⟦Δ⟧` (`lem:carrier-tensor`).
* `Papers.arxiv_2603_28946.ParamBlock`, `Papers.arxiv_2603_28946.BlockEquiv`:
  parametrised resource blocks and their reparametrisation equivalence (`def:block`,
  `def:block-iso`, `lem:block-iso-equiv`).
* `Papers.arxiv_2603_28946.ofCarrierHom`: lifts a bare carrier morphism `⟦Γ⟧ ⟶ ⟦Δ⟧` to a
  trivially parametrised morphism in `Arch Z C`.

## Main results

* `Papers.arxiv_2603_28946.instCategoryArch`: `Arch Z C` is a category (`prop:category`).
* `Papers.arxiv_2603_28946.instMonoidalCategoryArch` and
  `Papers.arxiv_2603_28946.instSymmetricCategoryArch`: `Arch Z C` with context concatenation
  and empty context unit is a symmetric monoidal category (`def:tensor-arch`,
  `lem:tensor-well-defined`, `prop:symm-monoidal`).
-/

public section

universe uZ uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### Typed resource contexts and carriers (`def:typed-context`, `lem:carrier-tensor`) -/

/-- A typed resource context is a finite list of zone-object pairs `((z₁, A₁), …, (zₙ, Aₙ))`,
forming the objects of the architectural category `Arch Z C` (`def:typed-context`, `def:arch`). -/
@[ext]
structure Arch (Z : Type uZ) (C : Type uC) where
  /-- The underlying list of `(zone, carrier object)` entries. -/
  ctx : List (Z × C)

namespace Arch

/-- The empty typed resource context `∅`. -/
abbrev empty {Z : Type uZ} {C : Type uC} : Arch Z C := ⟨[]⟩

/-- The one-variable context `⟨z, A⟩ = ((z, A))`. -/
abbrev singleton {Z : Type uZ} {C : Type uC} (z : Z) (A : C) : Arch Z C := ⟨[(z, A)]⟩

/-- Tensor concatenation `Γ ⊗ Δ` of typed resource contexts (`def:typed-context`). -/
abbrev append {Z : Type uZ} {C : Type uC} (Γ Δ : Arch Z C) : Arch Z C := ⟨Γ.ctx ++ Δ.ctx⟩

@[simp] theorem empty_ctx {Z : Type uZ} {C : Type uC} : (empty : Arch Z C).ctx = [] := rfl

@[simp]
theorem singleton_ctx {Z : Type uZ} {C : Type uC} (z : Z) (A : C) :
    (singleton z A).ctx = [(z, A)] := rfl

@[simp]
theorem append_ctx {Z : Type uZ} {C : Type uC} (Γ Δ : Arch Z C) :
    (append Γ Δ).ctx = Γ.ctx ++ Δ.ctx := rfl

end Arch

section Carrier

variable {Z : Type uZ} {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]

/-- The carrier object `⟦Γ⟧ = A₁ × ⋯ × Aₙ` in `C` of a list of zone-object pairs,
with `⟦[]⟧ = ⊤_ C` (`def:typed-context`). -/
@[expose]
noncomputable def ctxCarrier : List (Z × C) → C
  | [] => ⊤_ C
  | [(_, A)] => A
  | (_, A) :: p :: rest => A ⨯ ctxCarrier (p :: rest)

@[simp]
theorem ctxCarrier_nil : ctxCarrier ([] : List (Z × C)) = ⊤_ C := rfl

@[simp] theorem ctxCarrier_singleton (z : Z) (A : C) : ctxCarrier [(z, A)] = A := rfl

@[simp]
theorem ctxCarrier_cons_cons (z : Z) (A : C) (b : Z × C) (rest : List (Z × C)) :
    ctxCarrier ((z, A) :: b :: rest) = (A ⨯ ctxCarrier (b :: rest)) := rfl

/-- The canonical projection from `ctxCarrier Γ` onto the `i`-th entry `(Γ[i]).2`. -/
@[expose]
noncomputable def ctxCarrierProj :
    (Γ : List (Z × C)) → (i : Fin Γ.length) → (ctxCarrier Γ ⟶ (Γ[i.1]'i.2).2)
  | [], i => Fin.elim0 i
  | [(_, A)], ⟨0, _⟩ => 𝟙 A
  | (_, _) :: _ :: _, ⟨0, _⟩ => Limits.prod.fst
  | (_, _) :: p :: rest, ⟨k + 1, hk⟩ =>
      Limits.prod.snd ≫ ctxCarrierProj (p :: rest) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp]
theorem ctxCarrierProj_singleton (z : Z) (A : C) :
    ctxCarrierProj [(z, A)] 0 = 𝟙 A := rfl

@[simp]
theorem ctxCarrierProj_cons_zero (z : Z) (A : C) (b : Z × C) (rest : List (Z × C)) :
    ctxCarrierProj ((z, A) :: b :: rest) 0 = Limits.prod.fst := rfl

@[simp]
theorem ctxCarrierProj_cons_succ (z : Z) (A : C) (b : Z × C) (rest : List (Z × C))
    (k : ℕ) (hk : k + 1 < ((z, A) :: b :: rest).length) :
    ctxCarrierProj ((z, A) :: b :: rest) ⟨k + 1, hk⟩ =
      Limits.prod.snd ≫ ctxCarrierProj (b :: rest) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl

private lemma ctxCarrierProj_congr {Γ : List (Z × C)} {i j : Fin Γ.length} (h : i = j) :
    ctxCarrierProj Γ i = ctxCarrierProj Γ j ≫ eqToHom (by subst h; rfl) := by
  subst h
  simp

/-- Universal lift into `ctxCarrier Γ` from a family of morphisms into each factor. -/
noncomputable def ctxCarrierLift {X : C} :
    (Γ : List (Z × C)) → (∀ i : Fin Γ.length, X ⟶ (Γ[i.1]'i.2).2) → (X ⟶ ctxCarrier Γ)
  | [], _ => terminal.from X
  | [(_, _)], f => f ⟨0, by simp⟩
  | (_, _) :: p :: rest, f =>
      Limits.prod.lift (f ⟨0, by simp⟩)
        (ctxCarrierLift (p :: rest) fun i ↦ f ⟨i.1 + 1, by simp⟩)

/-- Composing `ctxCarrierLift` with the `i`-th canonical projection yields the `i`-th component. -/
@[reassoc (attr := simp)]
theorem ctxCarrierLift_proj {X : C} (Γ : List (Z × C))
    (f : ∀ i : Fin Γ.length, X ⟶ (Γ[i.1]'i.2).2) (i : Fin Γ.length) :
    ctxCarrierLift Γ f ≫ ctxCarrierProj Γ i = f i := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    rcases a with ⟨z, A⟩
    cases rest with
    | nil =>
      rcases i with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      dsimp only [ctxCarrierLift, ctxCarrierProj]
      exact Category.comp_id _
    | cons b tail =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero =>
        dsimp only [ctxCarrier, ctxCarrierLift, ctxCarrierProj]
        exact Limits.prod.lift_fst _ _
      | succ k =>
        dsimp only [ctxCarrier, ctxCarrierLift, ctxCarrierProj]
        rw [Limits.prod.lift_snd_assoc]
        exact ih (fun j ↦ f ⟨j.1 + 1, by simp⟩) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Extensionality for morphisms into `ctxCarrier Γ`: two morphisms coincide iff all their
projections onto factors coincide. -/
theorem ctxCarrier_hom_ext {X : C} {Γ : List (Z × C)} {f g : X ⟶ ctxCarrier Γ}
    (h : ∀ i : Fin Γ.length, f ≫ ctxCarrierProj Γ i = g ≫ ctxCarrierProj Γ i) :
    f = g := by
  induction Γ with
  | nil => exact terminal.hom_ext f g
  | cons a rest ih =>
    rcases a with ⟨z, A⟩
    cases rest with
    | nil =>
      have h0 := h ⟨0, by simp⟩
      dsimp only [ctxCarrier, ctxCarrierProj] at f g h0 ⊢
      rw [Category.comp_id, Category.comp_id] at h0
      exact h0
    | cons b tail =>
      dsimp only [ctxCarrier] at f g ⊢
      apply Limits.prod.hom_ext
      · have h0 := h ⟨0, by simp⟩
        dsimp only [ctxCarrier, ctxCarrierProj] at h0
        exact h0
      · apply ih
        intro i
        have hi := h ⟨i.1 + 1, by simp⟩
        dsimp only [ctxCarrier, ctxCarrierProj] at hi
        rwa [Category.assoc, Category.assoc]

/-- Naturality of `ctxCarrierLift` under precomposition. -/
@[reassoc]
theorem comp_ctxCarrierLift {X Y : C} (h : X ⟶ Y) (Γ : List (Z × C))
    (f : ∀ i : Fin Γ.length, Y ⟶ (Γ[i.1]'i.2).2) :
    h ≫ ctxCarrierLift Γ f = ctxCarrierLift Γ (fun i ↦ h ≫ f i) := by
  apply ctxCarrier_hom_ext
  intro i
  simp [Category.assoc]

/-- The carrier `⟦Γ⟧` of an object `Γ : Arch Z C` (`def:typed-context`). -/
noncomputable abbrev carrier (Γ : Arch Z C) : C := ctxCarrier Γ.ctx

/-- Canonical isomorphism `μ_{Γ,Δ} : ⟦Γ ⊗ Δ⟧ ≅ ⟦Γ⟧ × ⟦Δ⟧` (`lem:carrier-tensor`). -/
noncomputable def ctxCarrierTensorIso (Γ Δ : List (Z × C)) :
    ctxCarrier (Γ ++ Δ) ≅ (ctxCarrier Γ ⨯ ctxCarrier Δ) where
  hom :=
    Limits.prod.lift
      (ctxCarrierLift Γ fun i ↦
        ctxCarrierProj (Γ ++ Δ) ⟨i.1, by simp [Nat.lt_add_right]⟩ ≫
          eqToHom (by simp [List.getElem_append_left i.2]))
      (ctxCarrierLift Δ fun j ↦
        ctxCarrierProj (Γ ++ Δ) ⟨Γ.length + j.1, by simp⟩ ≫
          eqToHom (by simp))
  inv :=
    ctxCarrierLift (Γ ++ Δ) fun k ↦
      if hk : k.1 < Γ.length then
        Limits.prod.fst ≫ ctxCarrierProj Γ ⟨k.1, hk⟩ ≫
          eqToHom (by simp [List.getElem_append_left hk])
      else
        have hj : k.1 - Γ.length < Δ.length := by
          have hk' := k.2
          simp only [List.length_append] at hk'
          omega
        Limits.prod.snd ≫ ctxCarrierProj Δ ⟨k.1 - Γ.length, hj⟩ ≫
          eqToHom (by simp [List.getElem_append_right (Nat.le_of_not_lt hk)])
  hom_inv_id := by
    apply ctxCarrier_hom_ext
    intro k
    rw [Category.assoc, ctxCarrierLift_proj, Category.id_comp]
    split_ifs with hk
    · rw [Limits.prod.lift_fst_assoc, ctxCarrierLift_proj_assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    · have hadd : Γ.length + (k.1 - Γ.length) = k.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hk)
      rw [Limits.prod.lift_snd_assoc, ctxCarrierLift_proj_assoc, Category.assoc, eqToHom_trans]
      have hidx : (⟨Γ.length + (k.1 - Γ.length), by
          have hk' := k.2; simp only [List.length_append] at hk'; omega⟩ : Fin (Γ ++ Δ).length) =
          k := Fin.ext hadd
      rw [ctxCarrierProj_congr hidx, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp]
      apply ctxCarrier_hom_ext
      intro i
      rw [Category.assoc, ctxCarrierLift_proj, ctxCarrierLift_proj_assoc]
      have hi : i.1 < Γ.length := i.2
      simp [hi]
    · rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp]
      apply ctxCarrier_hom_ext
      intro j
      rw [Category.assoc, ctxCarrierLift_proj, ctxCarrierLift_proj_assoc]
      have hnot : ¬ Γ.length + j.1 < Γ.length := by omega
      simp only [hnot, ↓reduceDIte, Category.assoc, eqToHom_trans]
      have hidx : (⟨Γ.length + j.1 - Γ.length, by omega⟩ : Fin Δ.length) = j := by
        apply Fin.ext
        exact Nat.add_sub_cancel_left Γ.length j.1
      rw [ctxCarrierProj_congr hidx, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Projection of `(ctxCarrierTensorIso Γ Δ).hom` onto the `i`-th factor of `Γ`. -/
@[reassoc (attr := simp)]
theorem ctxCarrierTensorIso_hom_fst_proj (Γ Δ : List (Z × C)) (i : Fin Γ.length) :
    (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.fst ≫ ctxCarrierProj Γ i =
      ctxCarrierProj (Γ ++ Δ) ⟨i.1, by simp [Nat.lt_add_right]⟩ ≫
        eqToHom (by simp [List.getElem_append_left i.2]) := by
  simp [ctxCarrierTensorIso]

/-- Projection of `(ctxCarrierTensorIso Γ Δ).hom` onto the `j`-th factor of `Δ`. -/
@[reassoc (attr := simp)]
theorem ctxCarrierTensorIso_hom_snd_proj (Γ Δ : List (Z × C)) (j : Fin Δ.length) :
    (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.snd ≫ ctxCarrierProj Δ j =
      ctxCarrierProj (Γ ++ Δ) ⟨Γ.length + j.1, by simp⟩ ≫
        eqToHom (by simp) := by
  simp [ctxCarrierTensorIso]

/-- Projection of `(ctxCarrierTensorIso Γ Δ).inv` onto a left index `i < Γ.length`. -/
@[reassoc]
theorem ctxCarrierTensorIso_inv_proj_left (Γ Δ : List (Z × C)) (i : Fin Γ.length) :
    (ctxCarrierTensorIso Γ Δ).inv ≫
        ctxCarrierProj (Γ ++ Δ) ⟨i.1, by simp [Nat.lt_add_right]⟩ =
      Limits.prod.fst ≫ ctxCarrierProj Γ i ≫ eqToHom (by simp [List.getElem_append_left i.2]) := by
  simp [ctxCarrierTensorIso, i.2]

/-- Projection of `(ctxCarrierTensorIso Γ Δ).inv` onto a right index `Γ.length + j`. -/
@[reassoc]
theorem ctxCarrierTensorIso_inv_proj_right (Γ Δ : List (Z × C)) (j : Fin Δ.length) :
    (ctxCarrierTensorIso Γ Δ).inv ≫ ctxCarrierProj (Γ ++ Δ) ⟨Γ.length + j.1, by simp⟩ =
      Limits.prod.snd ≫ ctxCarrierProj Δ j ≫ eqToHom (by simp) := by
  have hnot : ¬ Γ.length + j.1 < Γ.length := by omega
  simp only [ctxCarrierTensorIso, ctxCarrierLift_proj, hnot, ↓reduceDIte]
  have hidx : (⟨Γ.length + j.1 - Γ.length, by omega⟩ : Fin Δ.length) = j := by
    apply Fin.ext
    exact Nat.add_sub_cancel_left Γ.length j.1
  rw [ctxCarrierProj_congr hidx, Category.assoc, eqToHom_trans]

/-- The canonical carrier tensor isomorphism `μ_{Γ,Δ} : ⟦Γ ⊗ Δ⟧ ≅ ⟦Γ⟧ × ⟦Δ⟧`
for objects of `Arch Z C` (`lem:carrier-tensor`). -/
@[expose]
noncomputable def carrierTensorIso (Γ Δ : Arch Z C) :
    carrier (Γ.append Δ) ≅ (carrier Γ ⨯ carrier Δ) :=
  ctxCarrierTensorIso Γ.ctx Δ.ctx

/-- Canonical middle-four interchange isomorphism
`σ : (P × Q) × (X × Y) ≅ (P × X) × (Q × Y)` in any category with binary products. -/
noncomputable def prodInterchange (P Q X Y : C) : (P ⨯ Q) ⨯ (X ⨯ Y) ≅ (P ⨯ X) ⨯ (Q ⨯ Y) where
  hom := Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (Limits.prod.snd ≫ Limits.prod.fst))
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ Limits.prod.snd))
  inv := Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
      (Limits.prod.snd ≫ Limits.prod.fst))
    (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) (Limits.prod.snd ≫ Limits.prod.snd))
  hom_inv_id := by apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp
  inv_hom_id := by apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem prodInterchange_natural {P₁ P₂ Q₁ Q₂ X₁ X₂ Y₁ Y₂ : C}
    (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) (h : X₁ ⟶ X₂) (k : Y₁ ⟶ Y₂) :
    Limits.prod.map (Limits.prod.map f g) (Limits.prod.map h k) ≫
        (prodInterchange P₂ Q₂ X₂ Y₂).hom =
      (prodInterchange P₁ Q₁ X₁ Y₁).hom ≫
        Limits.prod.map (Limits.prod.map f h) (Limits.prod.map g k) := by
  apply Limits.prod.hom_ext <;> apply Limits.prod.hom_ext <;> simp [prodInterchange]

/-! ### Parametrised resource blocks and equivalence (`def:block`, `def:block-iso`,
`lem:block-iso-equiv`) -/

/-- A parametrised resource block `(P, φ) : Γ → Δ` consists of a parameter object `P : C`
and a morphism `φ : P × ⟦Γ⟧ ⟶ ⟦Δ⟧` (`def:block`). -/
structure ParamBlock (Γ Δ : Arch Z C) where
  /-- The parameter object `P ∈ Ob(C)`. -/
  param : C
  /-- The underlying morphism `φ : P × ⟦Γ⟧ ⟶ ⟦Δ⟧`. -/
  hom : param ⨯ carrier Γ ⟶ carrier Δ

/-- Two parametrised resource blocks `(P, φ)` and `(P', φ')` from `Γ` to `Δ` are equivalent
(`(P, φ) ~ (P', φ')`) when there exists an isomorphism `u : P ≅ P'` in `C` with
`φ' ∘ (u × id_{⟦Γ⟧}) = φ` (`def:block-iso`). -/
@[expose]
def BlockEquiv {Γ Δ : Arch Z C} (b₁ b₂ : ParamBlock Γ Δ) : Prop :=
  ∃ u : b₁.param ≅ b₂.param, Limits.prod.map u.hom (𝟙 (carrier Γ)) ≫ b₂.hom = b₁.hom

/-- `BlockEquiv` is an equivalence relation on parametrised resource blocks (`lem:block-iso-equiv`).
-/
theorem blockEquiv_equivalence (Γ Δ : Arch Z C) : Equivalence (@BlockEquiv Z C _ _ Γ Δ) where
  refl b := ⟨Iso.refl b.param, by simp⟩
  symm := by
    rintro b₁ b₂ ⟨u, hu⟩
    refine ⟨u.symm, ?_⟩
    rw [← hu, Limits.prod.map_map_assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id,
      Limits.prod.map_id_id, Category.id_comp]
  trans := by
    rintro b₁ b₂ b₃ ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u ≪≫ v, ?_⟩
    rw [Iso.trans_hom, ← Category.comp_id (𝟙 (carrier Γ)), ← Limits.prod.map_map_assoc, hv, hu]

/-- Setoid of parametrised resource blocks modulo reparametrisation isomorphism. -/
@[expose]
def blockSetoid (Γ Δ : Arch Z C) : Setoid (ParamBlock Γ Δ) where
  r := BlockEquiv
  iseqv := blockEquiv_equivalence Γ Δ

/-! ### Category structure on `Arch Z C` (`def:arch`, `prop:category`) -/

/-- Morphisms in `Arch Z C` are `~`-equivalence classes of parametrised resource blocks
(`def:arch`). -/
@[expose]
def ArchHom (Γ Δ : Arch Z C) : Type (max uC vC) :=
  Quotient (blockSetoid Γ Δ)

/-- Constructor for the equivalence class `⟦P, φ⟧` of a parametrised resource block. -/
@[expose]
def ArchHom.mk {Γ Δ : Arch Z C} (b : ParamBlock Γ Δ) : ArchHom Γ Δ :=
  Quotient.mk (blockSetoid Γ Δ) b

/-- Equivalence of representatives yields equality of morphisms in `Arch Z C`. -/
theorem ArchHom.sound {Γ Δ : Arch Z C} {b₁ b₂ : ParamBlock Γ Δ} (h : BlockEquiv b₁ b₂) :
    ArchHom.mk b₁ = ArchHom.mk b₂ :=
  Quotient.sound h

/-- Sequential composition of parametrised resource blocks (`def:arch`). -/
@[expose, simps]
noncomputable def ParamBlock.comp {Γ Δ Θ : Arch Z C}
    (b₁ : ParamBlock Γ Δ) (b₂ : ParamBlock Δ Θ) : ParamBlock Γ Θ where
  param := b₂.param ⨯ b₁.param
  hom := (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
    Limits.prod.map (𝟙 b₂.param) b₁.hom ≫ b₂.hom

/-- Identity parametrised resource block `(1, π₂)` (`def:arch`). -/
@[expose, simps]
noncomputable def ParamBlock.id (Γ : Arch Z C) : ParamBlock Γ Γ where
  param := ⊤_ C
  hom := Limits.prod.snd

/-- Sequential composition respects reparametrisation equivalence (`prop:category`). -/
theorem ParamBlock.comp_respects {Γ Δ Θ : Arch Z C}
    {b₁ b₁' : ParamBlock Γ Δ} {b₂ b₂' : ParamBlock Δ Θ}
    (h₁ : BlockEquiv b₁ b₁') (h₂ : BlockEquiv b₂ b₂') :
    BlockEquiv (b₁.comp b₂) (b₁'.comp b₂') := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  refine ⟨Limits.prod.mapIso v u, ?_⟩
  simp only [ParamBlock.comp, Limits.prod.mapIso_hom]
  rw [Limits.prod.associator_naturality_assoc]
  calc
    (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
        Limits.prod.map v.hom (Limits.prod.map u.hom (𝟙 (carrier Γ))) ≫
        Limits.prod.map (𝟙 b₂'.param) b₁'.hom ≫ b₂'.hom
      = (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map v.hom (Limits.prod.map u.hom (𝟙 (carrier Γ)) ≫ b₁'.hom) ≫ b₂'.hom := by
            rw [Limits.prod.map_map_assoc, Category.comp_id]
    _ = (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map v.hom b₁.hom ≫ b₂'.hom := by rw [hu]
    _ = (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 b₂.param) b₁.hom ≫
          Limits.prod.map v.hom (𝟙 (carrier Δ)) ≫ b₂'.hom := by
            rw [Limits.prod.map_map_assoc, Category.id_comp, Category.comp_id]
    _ = (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 b₂.param) b₁.hom ≫ b₂.hom := by rw [hv]

/-- Category structure on `Arch Z C` (`def:arch`, `prop:category`). -/
noncomputable instance instCategoryArch : Category.{max uC vC} (Arch Z C) where
  Hom Γ Δ := ArchHom Γ Δ
  id Γ := ArchHom.mk (ParamBlock.id Γ)
  comp {Γ Δ Θ} f g :=
    Quotient.liftOn₂ f g (fun b₁ b₂ ↦ ArchHom.mk (b₁.comp b₂))
      (fun _ _ _ _ h₁ h₂ ↦ ArchHom.sound (ParamBlock.comp_respects h₁ h₂))
  id_comp {Γ Δ} f := by
    refine Quotient.inductionOn f fun b ↦ ArchHom.sound ?_
    refine ⟨Limits.prod.rightUnitor b.param, ?_⟩
    simp only [ParamBlock.comp, ParamBlock.id, Limits.prod.rightUnitor_hom]
    have h : (Limits.prod.associator b.param (⊤_ C) (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 b.param) Limits.prod.snd =
        Limits.prod.map Limits.prod.fst (𝟙 (carrier Γ)) := by
      apply Limits.prod.hom_ext <;> simp
    rw [← Category.assoc, h]
  comp_id {Γ Δ} f := by
    refine Quotient.inductionOn f fun b ↦ ArchHom.sound ?_
    refine ⟨Limits.prod.leftUnitor b.param, ?_⟩
    simp only [ParamBlock.comp, ParamBlock.id, Limits.prod.leftUnitor_hom,
      Limits.prod.map_snd]
    have h : Limits.prod.map Limits.prod.snd (𝟙 (carrier Γ)) =
        (Limits.prod.associator (⊤_ C) b.param (carrier Γ)).hom ≫ Limits.prod.snd := by
      apply Limits.prod.hom_ext <;> simp
    rw [← Category.assoc, h]
  assoc {Γ Δ Θ Λ} f g h := by
    refine Quotient.inductionOn₃ f g h fun b₁ b₂ b₃ ↦ ArchHom.sound ?_
    refine ⟨(Limits.prod.associator b₃.param b₂.param b₁.param).symm, ?_⟩
    simp only [ParamBlock.comp, Iso.symm_hom]
    have hinner :
        Limits.prod.map (Limits.prod.associator b₃.param b₂.param b₁.param).inv
            (𝟙 (carrier Γ)) ≫
          (Limits.prod.associator (b₃.param ⨯ b₂.param) b₁.param (carrier Γ)).hom ≫
          Limits.prod.snd =
        (Limits.prod.associator b₃.param (b₂.param ⨯ b₁.param) (carrier Γ)).hom ≫
          Limits.prod.snd ≫
          (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.snd := by
      apply Limits.prod.hom_ext <;> simp
    have hmid :
        Limits.prod.map (Limits.prod.associator b₃.param b₂.param b₁.param).inv
            (𝟙 (carrier Γ)) ≫
          (Limits.prod.associator (b₃.param ⨯ b₂.param) b₁.param (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 (b₃.param ⨯ b₂.param)) b₁.hom ≫
          (Limits.prod.associator b₃.param b₂.param (carrier Δ)).hom ≫
          Limits.prod.snd =
        (Limits.prod.associator b₃.param (b₂.param ⨯ b₁.param) (carrier Γ)).hom ≫
          Limits.prod.snd ≫
          (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 b₂.param) b₁.hom := by
      apply Limits.prod.hom_ext
      · simp
      · simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.associator_hom,
          Limits.prod.lift_snd]
        have hstep := (reassoc_of% hinner) b₁.hom
        simpa only [Category.assoc, Limits.prod.associator_hom, Limits.prod.lift_snd,
          Limits.prod.lift_snd_assoc] using hstep
    have hassoc :
        Limits.prod.map (Limits.prod.associator b₃.param b₂.param b₁.param).inv (𝟙 (carrier Γ)) ≫
            (Limits.prod.associator (b₃.param ⨯ b₂.param) b₁.param (carrier Γ)).hom ≫
            Limits.prod.map (𝟙 (b₃.param ⨯ b₂.param)) b₁.hom ≫
            (Limits.prod.associator b₃.param b₂.param (carrier Δ)).hom ≫
            Limits.prod.map (𝟙 b₃.param) b₂.hom =
          (Limits.prod.associator b₃.param (b₂.param ⨯ b₁.param) (carrier Γ)).hom ≫
            Limits.prod.map (𝟙 b₃.param)
              ((Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
                Limits.prod.map (𝟙 b₂.param) b₁.hom ≫ b₂.hom) := by
      apply Limits.prod.hom_ext
      · simp
      · simp only [Category.assoc, Limits.prod.map_snd]
        exact (reassoc_of% hmid) b₂.hom
    exact (reassoc_of% hassoc) b₃.hom

@[simp] theorem arch_id_eq (Γ : Arch Z C) : (𝟙 Γ : Γ ⟶ Γ) = ArchHom.mk (ParamBlock.id Γ) := rfl

@[simp]
theorem arch_comp_mk {Γ Δ Θ : Arch Z C} (b₁ : ParamBlock Γ Δ) (b₂ : ParamBlock Δ Θ) :
    (ArchHom.mk b₁ ≫ ArchHom.mk b₂ : Γ ⟶ Θ) = ArchHom.mk (b₁.comp b₂) := rfl

/-! ### Bare carrier morphisms lifted into `Arch Z C` -/

/-- Lift a bare carrier morphism `f : ⟦Γ⟧ ⟶ ⟦Δ⟧` in `C` to the trivially parametrised block
`⟦1, f ∘ π₂⟧ : Γ ⟶ Δ` in `Arch Z C`. -/
@[expose] noncomputable def ofCarrierHom {Γ Δ : Arch Z C} (f : carrier Γ ⟶ carrier Δ) : Γ ⟶ Δ :=
  ArchHom.mk ⟨⊤_ C, Limits.prod.snd ≫ f⟩

@[simp]
theorem ofCarrierHom_id (Γ : Arch Z C) : ofCarrierHom (𝟙 (carrier Γ)) = 𝟙 Γ := by
  simp [ofCarrierHom, ParamBlock.id]

@[simp]
theorem ofCarrierHom_comp {Γ Δ Θ : Arch Z C} (f : carrier Γ ⟶ carrier Δ)
    (g : carrier Δ ⟶ carrier Θ) :
    ofCarrierHom (f ≫ g) = ofCarrierHom f ≫ ofCarrierHom g := by
  symm
  apply ArchHom.sound
  refine ⟨Limits.prod.leftUnitor (⊤_ C), ?_⟩
  simp only [ParamBlock.comp, Limits.prod.leftUnitor_hom, Category.assoc, Limits.prod.map_snd_assoc]
  have h : Limits.prod.map (Limits.prod.snd : (⊤_ C) ⨯ (⊤_ C) ⟶ ⊤_ C) (𝟙 (carrier Γ)) ≫
      Limits.prod.snd =
      (Limits.prod.associator (⊤_ C) (⊤_ C) (carrier Γ)).hom ≫
        Limits.prod.snd ≫ Limits.prod.snd := by
    simp
  rw [← Category.assoc, ← Category.assoc, h]
  simp [Category.assoc]

/-- Lift a carrier isomorphism `e : ⟦Γ⟧ ≅ ⟦Δ⟧` in `C` to an isomorphism `Γ ≅ Δ` in `Arch Z C`. -/
@[expose]
noncomputable def ofCarrierIso {Γ Δ : Arch Z C} (e : carrier Γ ≅ carrier Δ) : Γ ≅ Δ where
  hom := ofCarrierHom e.hom
  inv := ofCarrierHom e.inv
  hom_inv_id := by rw [← ofCarrierHom_comp, e.hom_inv_id, ofCarrierHom_id]
  inv_hom_id := by rw [← ofCarrierHom_comp, e.inv_hom_id, ofCarrierHom_id]

@[simp] theorem ofCarrierIso_hom {Γ Δ : Arch Z C} (e : carrier Γ ≅ carrier Δ) :
    (ofCarrierIso e).hom = ofCarrierHom e.hom := rfl

@[simp] theorem ofCarrierIso_inv {Γ Δ : Arch Z C} (e : carrier Γ ≅ carrier Δ) :
    (ofCarrierIso e).inv = ofCarrierHom e.inv := rfl

/-! ### Symmetric monoidal structure on `Arch Z C` (`def:tensor-arch`, `lem:tensor-well-defined`,
`prop:symm-monoidal`) -/

/-- Parallel composition (tensor product) of parametrised resource blocks (`def:tensor-arch`). -/
@[expose]
noncomputable def ParamBlock.tensor {Γ Γ' Δ Δ' : Arch Z C}
    (b₁ : ParamBlock Γ Γ') (b₂ : ParamBlock Δ Δ') :
    ParamBlock (Γ.append Δ) (Γ'.append Δ') where
  param := b₁.param ⨯ b₂.param
  hom :=
    Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ Δ).hom ≫
      (prodInterchange b₁.param b₂.param (carrier Γ) (carrier Δ)).hom ≫
      Limits.prod.map b₁.hom b₂.hom ≫
      (carrierTensorIso Γ' Δ').inv

/-- Parallel composition of parametrised resource blocks respects reparametrisation equivalence
(`lem:tensor-well-defined`). -/
theorem ParamBlock.tensor_respects {Γ Γ' Δ Δ' : Arch Z C}
    {b₁ b₁' : ParamBlock Γ Γ'} {b₂ b₂' : ParamBlock Δ Δ'}
    (h₁ : BlockEquiv b₁ b₁') (h₂ : BlockEquiv b₂ b₂') :
    BlockEquiv (b₁.tensor b₂) (b₁'.tensor b₂') := by
  rcases h₁ with ⟨u, hu⟩
  rcases h₂ with ⟨v, hv⟩
  refine ⟨Limits.prod.mapIso u v, ?_⟩
  simp only [ParamBlock.tensor, Limits.prod.mapIso_hom]
  have hpush :
      Limits.prod.map (Limits.prod.map u.hom v.hom) (𝟙 (carrier (Γ.append Δ))) ≫
          Limits.prod.map (𝟙 (b₁'.param ⨯ b₂'.param)) (carrierTensorIso Γ Δ).hom =
        Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ Δ).hom ≫
          Limits.prod.map (Limits.prod.map u.hom v.hom) (𝟙 (carrier Γ ⨯ carrier Δ)) := by
    rw [Limits.prod.map_map, Limits.prod.map_map, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]
  have hnat :
      Limits.prod.map (Limits.prod.map u.hom v.hom) (𝟙 (carrier Γ ⨯ carrier Δ)) ≫
          (prodInterchange b₁'.param b₂'.param (carrier Γ) (carrier Δ)).hom =
        (prodInterchange b₁.param b₂.param (carrier Γ) (carrier Δ)).hom ≫
          Limits.prod.map (Limits.prod.map u.hom (𝟙 (carrier Γ)))
            (Limits.prod.map v.hom (𝟙 (carrier Δ))) := by
    rw [← Limits.prod.map_id_id]
    exact prodInterchange_natural u.hom v.hom (𝟙 (carrier Γ)) (𝟙 (carrier Δ))
  calc
    Limits.prod.map (Limits.prod.map u.hom v.hom) (𝟙 (carrier (Γ.append Δ))) ≫
        Limits.prod.map (𝟙 (b₁'.param ⨯ b₂'.param)) (carrierTensorIso Γ Δ).hom ≫
        (prodInterchange b₁'.param b₂'.param (carrier Γ) (carrier Δ)).hom ≫
        Limits.prod.map b₁'.hom b₂'.hom ≫ (carrierTensorIso Γ' Δ').inv
      = Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ Δ).hom ≫
          Limits.prod.map (Limits.prod.map u.hom v.hom) (𝟙 (carrier Γ ⨯ carrier Δ)) ≫
          (prodInterchange b₁'.param b₂'.param (carrier Γ) (carrier Δ)).hom ≫
          Limits.prod.map b₁'.hom b₂'.hom ≫ (carrierTensorIso Γ' Δ').inv := by
            rw [reassoc_of% hpush]
    _ = Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ Δ).hom ≫
          (prodInterchange b₁.param b₂.param (carrier Γ) (carrier Δ)).hom ≫
          Limits.prod.map (Limits.prod.map u.hom (𝟙 (carrier Γ)))
            (Limits.prod.map v.hom (𝟙 (carrier Δ))) ≫
          Limits.prod.map b₁'.hom b₂'.hom ≫ (carrierTensorIso Γ' Δ').inv := by
            rw [reassoc_of% hnat]
    _ = Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ Δ).hom ≫
          (prodInterchange b₁.param b₂.param (carrier Γ) (carrier Δ)).hom ≫
          Limits.prod.map b₁.hom b₂.hom ≫ (carrierTensorIso Γ' Δ').inv := by
            rw [Limits.prod.map_map_assoc, hu, hv]

/-- Tensor product of morphisms in `Arch Z C` (`def:tensor-arch`, `lem:tensor-well-defined`). -/
@[expose]
noncomputable def archTensorHom {Γ Γ' Δ Δ' : Arch Z C}
    (f : Γ ⟶ Γ') (g : Δ ⟶ Δ') : Γ.append Δ ⟶ Γ'.append Δ' :=
  Quotient.liftOn₂ f g (fun b₁ b₂ ↦ ArchHom.mk (b₁.tensor b₂))
    (fun _ _ _ _ h₁ h₂ ↦ ArchHom.sound (ParamBlock.tensor_respects h₁ h₂))

@[simp] theorem archTensorHom_mk {Γ Γ' Δ Δ' : Arch Z C}
    (b₁ : ParamBlock Γ Γ') (b₂ : ParamBlock Δ Δ') :
    archTensorHom (ArchHom.mk b₁) (ArchHom.mk b₂) = ArchHom.mk (b₁.tensor b₂) := rfl

/-- Tensor product of lifted carrier morphisms agrees with lifting the conjugated product map. -/
theorem archTensorHom_ofCarrierHom {Γ Γ' Δ Δ' : Arch Z C}
    (f : carrier Γ ⟶ carrier Γ') (g : carrier Δ ⟶ carrier Δ') :
    archTensorHom (ofCarrierHom f) (ofCarrierHom g) =
      ofCarrierHom
        ((carrierTensorIso Γ Δ).hom ≫ Limits.prod.map f g ≫ (carrierTensorIso Γ' Δ').inv) := by
  apply ArchHom.sound
  refine ⟨Limits.prod.leftUnitor (⊤_ C), ?_⟩
  simp only [ParamBlock.tensor, Limits.prod.leftUnitor_hom]
  have hstep :
      Limits.prod.map (𝟙 ((⊤_ C) ⨯ (⊤_ C))) (carrierTensorIso Γ Δ).hom ≫
          (prodInterchange (⊤_ C) (⊤_ C) (carrier Γ) (carrier Δ)).hom ≫
          Limits.prod.map (Limits.prod.snd ≫ f) (Limits.prod.snd ≫ g) =
        Limits.prod.map (Limits.prod.snd : (⊤_ C) ⨯ (⊤_ C) ⟶ ⊤_ C)
            (𝟙 (carrier (Γ.append Δ))) ≫
          Limits.prod.snd ≫ (carrierTensorIso Γ Δ).hom ≫ Limits.prod.map f g := by
    apply Limits.prod.hom_ext <;> simp [prodInterchange]
  exact (reassoc_of% hstep.symm) (carrierTensorIso Γ' Δ').inv

/-- Canonical carrier associativity isomorphism `⟦(Γ ⊗ Δ) ⊗ Θ⟧ ≅ ⟦Γ ⊗ (Δ ⊗ Θ)⟧`. -/
@[expose] noncomputable def carrierAssocIso (Γ Δ Θ : Arch Z C) :
    carrier ((Γ.append Δ).append Θ) ≅ carrier (Γ.append (Δ.append Θ)) :=
  eqToIso (congrArg ctxCarrier (List.append_assoc Γ.ctx Δ.ctx Θ.ctx))

/-- Canonical carrier left unitor isomorphism `⟦∅ ⊗ Γ⟧ ≅ ⟦Γ⟧`. -/
@[expose] noncomputable def carrierLeftUnitorIso (Γ : Arch Z C) :
    carrier (Arch.empty.append Γ) ≅ carrier Γ :=
  Iso.refl (carrier Γ)

/-- Canonical carrier right unitor isomorphism `⟦Γ ⊗ ∅⟧ ≅ ⟦Γ⟧`. -/
@[expose] noncomputable def carrierRightUnitorIso (Γ : Arch Z C) :
    carrier (Γ.append Arch.empty) ≅ carrier Γ :=
  eqToIso (congrArg ctxCarrier (List.append_nil Γ.ctx))

/-- Canonical carrier braiding isomorphism `⟦Γ ⊗ Δ⟧ ≅ ⟦Δ ⊗ Γ⟧`. -/
@[expose] noncomputable def carrierBraidIso (Γ Δ : Arch Z C) :
    carrier (Γ.append Δ) ≅ carrier (Δ.append Γ) :=
  carrierTensorIso Γ Δ ≪≫ Limits.prod.braiding (carrier Γ) (carrier Δ) ≪≫
    (carrierTensorIso Δ Γ).symm

private lemma eqToHom_ctxCarrier_proj {Γ Δ : List (Z × C)} (h : Γ = Δ) (i : Fin Δ.length) :
    eqToHom (congrArg ctxCarrier h) ≫ ctxCarrierProj Δ i =
      ctxCarrierProj Γ ⟨i.1, h ▸ i.2⟩ ≫ eqToHom (by cases h; rfl) := by
  cases h
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private lemma carrierAssocIso_hom_eq (Γ Δ Θ : Arch Z C) :
    (carrierTensorIso (Γ.append Δ) Θ).hom ≫
        Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
        (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
        Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
        (carrierTensorIso Γ (Δ.append Θ)).inv =
      (carrierAssocIso Γ Δ Θ).hom := by
  apply ctxCarrier_hom_ext
  intro k
  dsimp only [Arch.append]
  simp only [carrierAssocIso, eqToIso.hom, Category.assoc]
  rw [eqToHom_ctxCarrier_proj (List.append_assoc Γ.ctx Δ.ctx Θ.ctx)]
  simp only [carrierTensorIso]
  by_cases h1 : k.1 < Γ.ctx.length
  · have hk_eq : k = ⟨k.1, by simp; omega⟩ := Fin.ext rfl
    rw [hk_eq]
    rw [ctxCarrierTensorIso_inv_proj_left (Γ := Γ.ctx) (Δ := Δ.ctx ++ Θ.ctx) ⟨k.1, h1⟩]
    simp only [Limits.prod.map_fst_assoc, Limits.prod.associator_hom, Limits.prod.lift_fst_assoc,
      Category.id_comp, ctxCarrierTensorIso_hom_fst_proj_assoc, Category.assoc, eqToHom_trans]
  · by_cases h2 : k.1 < Γ.ctx.length + Δ.ctx.length
    · set j := k.1 - Γ.ctx.length
      have hj : j < Δ.ctx.length := by omega
      have hkj : Γ.ctx.length + j = k.1 := Nat.add_sub_of_le (Nat.le_of_not_lt h1)
      have hk_eq : k = ⟨Γ.ctx.length + j, by simp; omega⟩ := Fin.ext hkj.symm
      rw [hk_eq]
      rw [ctxCarrierTensorIso_inv_proj_right (Γ := Γ.ctx) (Δ := Δ.ctx ++ Θ.ctx)
        ⟨j, by simp; omega⟩]
      rw [Limits.prod.map_snd_assoc]
      rw [ctxCarrierTensorIso_inv_proj_left_assoc (Γ := Δ.ctx) (Δ := Θ.ctx) ⟨j, hj⟩]
      simp only [Limits.prod.associator_hom, Limits.prod.lift_snd_assoc,
        Limits.prod.lift_fst_assoc, Limits.prod.map_fst_assoc,
        ctxCarrierTensorIso_hom_fst_proj_assoc,
        ctxCarrierTensorIso_hom_snd_proj_assoc, Category.assoc, eqToHom_trans]
    · set m := k.1 - (Γ.ctx.length + Δ.ctx.length)
      have hm : m < Θ.ctx.length := by
        have hk' := k.2
        simp only [List.length_append] at hk'
        omega
      have hkm : Γ.ctx.length + (Δ.ctx.length + m) = k.1 := by omega
      have hk_eq : k = ⟨Γ.ctx.length + (Δ.ctx.length + m), by simp; omega⟩ := Fin.ext hkm.symm
      rw [hk_eq]
      rw [ctxCarrierTensorIso_inv_proj_right (Γ := Γ.ctx) (Δ := Δ.ctx ++ Θ.ctx)
        ⟨Δ.ctx.length + m, by simp; omega⟩]
      rw [Limits.prod.map_snd_assoc]
      rw [ctxCarrierTensorIso_inv_proj_right_assoc (Γ := Δ.ctx) (Δ := Θ.ctx) ⟨m, hm⟩]
      simp only [Limits.prod.associator_hom, Limits.prod.lift_snd_assoc,
        Limits.prod.map_snd_assoc, Category.id_comp, ctxCarrierTensorIso_hom_snd_proj_assoc,
        eqToHom_trans]
      have hidx : (⟨(Γ.ctx ++ Δ.ctx).length + m, by simp; omega⟩ :
          Fin ((Γ.ctx ++ Δ.ctx) ++ Θ.ctx).length) =
          ⟨Γ.ctx.length + (Δ.ctx.length + m), by simp [List.append_assoc]; omega⟩ := by
        apply Fin.ext
        simp [Nat.add_assoc]
      rw [ctxCarrierProj_congr hidx, Category.assoc, eqToHom_trans]

private lemma carrierAssocIso_inv_eq (Γ Δ Θ : Arch Z C) :
    (carrierAssocIso Γ Δ Θ).inv =
      (carrierTensorIso Γ (Δ.append Θ)).hom ≫
        Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).hom ≫
        (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).inv ≫
        Limits.prod.map (carrierTensorIso Γ Δ).inv (𝟙 (carrier Θ)) ≫
        (carrierTensorIso (Γ.append Δ) Θ).inv := by
  apply (cancel_epi (carrierAssocIso Γ Δ Θ).hom).mp
  rw [Iso.hom_inv_id, ← carrierAssocIso_hom_eq Γ Δ Θ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h1 :
      Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
          Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).hom =
        𝟙 (carrier Γ ⨯ (carrier Δ ⨯ carrier Θ)) := by
    rw [Limits.prod.map_map, Category.comp_id, Iso.inv_hom_id, Limits.prod.map_id_id]
  have h2 :
      Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
          Limits.prod.map (carrierTensorIso Γ Δ).inv (𝟙 (carrier Θ)) =
        𝟙 (carrier (Γ.append Δ) ⨯ carrier Θ) := by
    rw [Limits.prod.map_map, Category.comp_id, Iso.hom_inv_id, Limits.prod.map_id_id]
  rw [reassoc_of% h1, Iso.hom_inv_id_assoc, reassoc_of% h2, Iso.hom_inv_id]

private lemma carrierTensorIso_empty_left_hom_snd (Γ : Arch Z C) :
    (carrierTensorIso Arch.empty Γ).hom ≫ Limits.prod.snd = 𝟙 (carrier Γ) := by
  apply ctxCarrier_hom_ext
  intro i
  rw [Category.assoc]
  have h := ctxCarrierTensorIso_hom_snd_proj ([] : List (Z × C)) Γ.ctx i
  have hi : (⟨0 + i.1, by simp⟩ : Fin Γ.ctx.length) = i := Fin.ext (Nat.zero_add i.1)
  simp only [List.nil_append, List.length_nil] at h
  rw [ctxCarrierProj_congr hi, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h
  exact h.trans (Category.id_comp _).symm

private lemma carrierTensorIso_empty_right_hom_fst (Γ : Arch Z C) :
    (carrierTensorIso Γ Arch.empty).hom ≫ Limits.prod.fst = (carrierRightUnitorIso Γ).hom := by
  apply ctxCarrier_hom_ext
  intro i
  rw [Category.assoc]
  exact (ctxCarrierTensorIso_hom_fst_proj Γ.ctx [] i).trans
    (eqToHom_ctxCarrier_proj (List.append_nil Γ.ctx) i).symm

private lemma carrierTensorIso_empty_left_inv (Γ : Arch Z C) :
    (carrierTensorIso Arch.empty Γ).inv = Limits.prod.snd := by
  apply (cancel_epi (carrierTensorIso Arch.empty Γ).hom).mp
  rw [Iso.hom_inv_id, carrierTensorIso_empty_left_hom_snd]
  rfl

private lemma carrierTensorIso_empty_left_inv_hom (Γ : Arch Z C) :
    (carrierTensorIso Arch.empty Γ).inv ≫ (carrierLeftUnitorIso Γ).hom = Limits.prod.snd :=
  (Category.comp_id _).trans (carrierTensorIso_empty_left_inv Γ)

private lemma carrierTensorIso_empty_right_inv (Γ : Arch Z C) :
    (carrierTensorIso Γ Arch.empty).inv ≫ (carrierRightUnitorIso Γ).hom = Limits.prod.fst := by
  apply (cancel_epi (carrierTensorIso Γ Arch.empty).hom).mp
  rw [Iso.hom_inv_id_assoc, carrierTensorIso_empty_right_hom_fst]

/-- Tensor product of identities is the identity (`prop:symm-monoidal`). -/
theorem archTensorHom_id_id (Γ Δ : Arch Z C) :
    archTensorHom (𝟙 Γ) (𝟙 Δ) = 𝟙 (Γ.append Δ) := by
  rw [← ofCarrierHom_id Γ, ← ofCarrierHom_id Δ, archTensorHom_ofCarrierHom,
    Limits.prod.map_id_id, Category.id_comp, Iso.hom_inv_id, ofCarrierHom_id]

/-- Interchange law for tensor product of morphisms (`prop:symm-monoidal`). -/
theorem archTensorHom_comp {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ Δ₃ : Arch Z C}
    (f₁ : Γ₁ ⟶ Γ₂) (g₁ : Δ₁ ⟶ Δ₂) (f₂ : Γ₂ ⟶ Γ₃) (g₂ : Δ₂ ⟶ Δ₃) :
    archTensorHom f₁ g₁ ≫ archTensorHom f₂ g₂ =
      archTensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  refine Quotient.inductionOn₂ f₁ g₁ fun b₁ c₁ ↦ Quotient.inductionOn₂ f₂ g₂ fun b₂ c₂ ↦ ?_
  apply ArchHom.sound
  refine ⟨prodInterchange b₂.param c₂.param b₁.param c₁.param, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor]
  have h1 :
      Limits.prod.map (prodInterchange b₂.param c₂.param b₁.param c₁.param).hom
          (𝟙 (carrier (Γ₁.append Δ₁))) ≫
        Limits.prod.map (𝟙 ((b₂.param ⨯ b₁.param) ⨯ (c₂.param ⨯ c₁.param)))
          (carrierTensorIso Γ₁ Δ₁).hom ≫
        (prodInterchange (b₂.param ⨯ b₁.param) (c₂.param ⨯ c₁.param)
          (carrier Γ₁) (carrier Δ₁)).hom ≫
        Limits.prod.map
          ((Limits.prod.associator b₂.param b₁.param (carrier Γ₁)).hom ≫
            Limits.prod.map (𝟙 b₂.param) b₁.hom ≫ b₂.hom)
          ((Limits.prod.associator c₂.param c₁.param (carrier Δ₁)).hom ≫
            Limits.prod.map (𝟙 c₂.param) c₁.hom ≫ c₂.hom) =
      (Limits.prod.associator (b₂.param ⨯ c₂.param) (b₁.param ⨯ c₁.param)
          (carrier (Γ₁.append Δ₁))).hom ≫
        Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param))
          (Limits.prod.map (𝟙 (b₁.param ⨯ c₁.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
            (prodInterchange b₁.param c₁.param (carrier Γ₁) (carrier Δ₁)).hom ≫
            Limits.prod.map b₁.hom c₁.hom ≫ (carrierTensorIso Γ₂ Δ₂).inv) ≫
        Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param)) (carrierTensorIso Γ₂ Δ₂).hom ≫
        (prodInterchange b₂.param c₂.param (carrier Γ₂) (carrier Δ₂)).hom ≫
        Limits.prod.map b₂.hom c₂.hom := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.map_fst]
      have hleft :
          Limits.prod.map (prodInterchange b₂.param c₂.param b₁.param c₁.param).hom
              (𝟙 (carrier (Γ₁.append Δ₁))) ≫
            Limits.prod.map (𝟙 ((b₂.param ⨯ b₁.param) ⨯ (c₂.param ⨯ c₁.param)))
              (carrierTensorIso Γ₁ Δ₁).hom ≫
            (prodInterchange (b₂.param ⨯ b₁.param) (c₂.param ⨯ c₁.param)
              (carrier Γ₁) (carrier Δ₁)).hom ≫
            Limits.prod.fst ≫
            (Limits.prod.associator b₂.param b₁.param (carrier Γ₁)).hom ≫
            Limits.prod.map (𝟙 b₂.param) b₁.hom =
          (Limits.prod.associator (b₂.param ⨯ c₂.param) (b₁.param ⨯ c₁.param)
              (carrier (Γ₁.append Δ₁))).hom ≫
            Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param))
              (Limits.prod.map (𝟙 (b₁.param ⨯ c₁.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange b₁.param c₁.param (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.map b₁.hom c₁.hom ≫ (carrierTensorIso Γ₂ Δ₂).inv) ≫
            Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param)) (carrierTensorIso Γ₂ Δ₂).hom ≫
            (prodInterchange b₂.param c₂.param (carrier Γ₂) (carrier Δ₂)).hom ≫
            Limits.prod.fst := by
        apply Limits.prod.hom_ext
        · simp [prodInterchange]
        · simp only [Category.assoc, Limits.prod.map_snd]
          have hb₁ :
              Limits.prod.map (prodInterchange b₂.param c₂.param b₁.param c₁.param).hom
                  (𝟙 (carrier (Γ₁.append Δ₁))) ≫
                Limits.prod.map (𝟙 ((b₂.param ⨯ b₁.param) ⨯ (c₂.param ⨯ c₁.param)))
                  (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange (b₂.param ⨯ b₁.param) (c₂.param ⨯ c₁.param)
                  (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.fst ≫
                (Limits.prod.associator b₂.param b₁.param (carrier Γ₁)).hom ≫
                Limits.prod.snd =
              (Limits.prod.associator (b₂.param ⨯ c₂.param) (b₁.param ⨯ c₁.param)
                  (carrier (Γ₁.append Δ₁))).hom ≫
                Limits.prod.snd ≫
                Limits.prod.map (𝟙 (b₁.param ⨯ c₁.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange b₁.param c₁.param (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.fst := by
            apply Limits.prod.hom_ext <;> simp [prodInterchange]
          have hb₁' := (reassoc_of% hb₁) b₁.hom
          simp only [Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.map_fst,
            Iso.inv_hom_id_assoc, prodInterchange, Limits.prod.lift_fst_assoc,
            Limits.prod.lift_snd] at hb₁' ⊢
          exact hb₁'
      exact (reassoc_of% hleft) b₂.hom
    · simp only [Category.assoc, Limits.prod.map_snd]
      have hright :
          Limits.prod.map (prodInterchange b₂.param c₂.param b₁.param c₁.param).hom
              (𝟙 (carrier (Γ₁.append Δ₁))) ≫
            Limits.prod.map (𝟙 ((b₂.param ⨯ b₁.param) ⨯ (c₂.param ⨯ c₁.param)))
              (carrierTensorIso Γ₁ Δ₁).hom ≫
            (prodInterchange (b₂.param ⨯ b₁.param) (c₂.param ⨯ c₁.param)
              (carrier Γ₁) (carrier Δ₁)).hom ≫
            Limits.prod.snd ≫
            (Limits.prod.associator c₂.param c₁.param (carrier Δ₁)).hom ≫
            Limits.prod.map (𝟙 c₂.param) c₁.hom =
          (Limits.prod.associator (b₂.param ⨯ c₂.param) (b₁.param ⨯ c₁.param)
              (carrier (Γ₁.append Δ₁))).hom ≫
            Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param))
              (Limits.prod.map (𝟙 (b₁.param ⨯ c₁.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange b₁.param c₁.param (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.map b₁.hom c₁.hom ≫ (carrierTensorIso Γ₂ Δ₂).inv) ≫
            Limits.prod.map (𝟙 (b₂.param ⨯ c₂.param)) (carrierTensorIso Γ₂ Δ₂).hom ≫
            (prodInterchange b₂.param c₂.param (carrier Γ₂) (carrier Δ₂)).hom ≫
            Limits.prod.snd := by
        apply Limits.prod.hom_ext
        · simp [prodInterchange]
        · simp only [Category.assoc, Limits.prod.map_snd]
          have hc₁ :
              Limits.prod.map (prodInterchange b₂.param c₂.param b₁.param c₁.param).hom
                  (𝟙 (carrier (Γ₁.append Δ₁))) ≫
                Limits.prod.map (𝟙 ((b₂.param ⨯ b₁.param) ⨯ (c₂.param ⨯ c₁.param)))
                  (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange (b₂.param ⨯ b₁.param) (c₂.param ⨯ c₁.param)
                  (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.snd ≫
                (Limits.prod.associator c₂.param c₁.param (carrier Δ₁)).hom ≫
                Limits.prod.snd =
              (Limits.prod.associator (b₂.param ⨯ c₂.param) (b₁.param ⨯ c₁.param)
                  (carrier (Γ₁.append Δ₁))).hom ≫
                Limits.prod.snd ≫
                Limits.prod.map (𝟙 (b₁.param ⨯ c₁.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange b₁.param c₁.param (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.snd := by
            apply Limits.prod.hom_ext <;> simp [prodInterchange]
          have hc₁' := (reassoc_of% hc₁) c₁.hom
          simp only [Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.map_snd,
            Iso.inv_hom_id_assoc, prodInterchange, Limits.prod.lift_snd_assoc,
            Limits.prod.lift_snd] at hc₁' ⊢
          exact hc₁'
      exact (reassoc_of% hright) c₂.hom
  exact (reassoc_of% h1) (carrierTensorIso Γ₃ Δ₃).inv

/-- Naturality of the associator in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archAssociator_naturality {Γ₁ Γ₂ Δ₁ Δ₂ Θ₁ Θ₂ : Arch Z C}
    (f : Γ₁ ⟶ Γ₂) (g : Δ₁ ⟶ Δ₂) (h : Θ₁ ⟶ Θ₂) :
    archTensorHom (archTensorHom f g) h ≫ ofCarrierHom (carrierAssocIso Γ₂ Δ₂ Θ₂).hom =
      ofCarrierHom (carrierAssocIso Γ₁ Δ₁ Θ₁).hom ≫ archTensorHom f (archTensorHom g h) := by
  refine Quotient.inductionOn₃ f g h fun b₁ b₂ b₃ ↦ ArchHom.sound ?_
  refine ⟨Limits.prod.leftUnitor _ ≪≫ Limits.prod.associator b₁.param b₂.param b₃.param ≪≫
    (Limits.prod.rightUnitor _).symm, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor, Iso.trans_hom]
  rw [← carrierAssocIso_hom_eq Γ₂ Δ₂ Θ₂, ← carrierAssocIso_hom_eq Γ₁ Δ₁ Θ₁]
  have hL :
      (Limits.prod.associator (⊤_ C) ((b₁.param ⨯ b₂.param) ⨯ b₃.param)
            (carrier ((Γ₁.append Δ₁).append Θ₁))).hom ≫
        Limits.prod.map (𝟙 (⊤_ C))
          (Limits.prod.map (𝟙 ((b₁.param ⨯ b₂.param) ⨯ b₃.param))
              (carrierTensorIso (Γ₁.append Δ₁) Θ₁).hom ≫
            (prodInterchange (b₁.param ⨯ b₂.param) b₃.param
              (carrier (Γ₁.append Δ₁)) (carrier Θ₁)).hom ≫
            Limits.prod.map
              (Limits.prod.map (𝟙 (b₁.param ⨯ b₂.param)) (carrierTensorIso Γ₁ Δ₁).hom ≫
                (prodInterchange b₁.param b₂.param (carrier Γ₁) (carrier Δ₁)).hom ≫
                Limits.prod.map b₁.hom b₂.hom ≫ (carrierTensorIso Γ₂ Δ₂).inv)
              b₃.hom ≫
            (carrierTensorIso (Γ₂.append Δ₂) Θ₂).inv) ≫
        Limits.prod.snd ≫
        (carrierTensorIso (Γ₂.append Δ₂) Θ₂).hom ≫
        Limits.prod.map (carrierTensorIso Γ₂ Δ₂).hom (𝟙 (carrier Θ₂)) ≫
        (Limits.prod.associator (carrier Γ₂) (carrier Δ₂) (carrier Θ₂)).hom =
      Limits.prod.map
          (Limits.prod.snd ≫ (Limits.prod.associator b₁.param b₂.param b₃.param).hom ≫
            Limits.prod.lift (𝟙 (b₁.param ⨯ (b₂.param ⨯ b₃.param))) (terminal.from _))
          (𝟙 (carrier ((Γ₁.append Δ₁).append Θ₁))) ≫
        (Limits.prod.associator (b₁.param ⨯ (b₂.param ⨯ b₃.param)) (⊤_ C)
            (carrier ((Γ₁.append Δ₁).append Θ₁))).hom ≫
        Limits.prod.map (𝟙 (b₁.param ⨯ (b₂.param ⨯ b₃.param)))
          (Limits.prod.snd ≫ (carrierTensorIso (Γ₁.append Δ₁) Θ₁).hom ≫
            Limits.prod.map (carrierTensorIso Γ₁ Δ₁).hom (𝟙 (carrier Θ₁)) ≫
            (Limits.prod.associator (carrier Γ₁) (carrier Δ₁) (carrier Θ₁)).hom ≫
            Limits.prod.map (𝟙 (carrier Γ₁)) (carrierTensorIso Δ₁ Θ₁).inv ≫
            (carrierTensorIso Γ₁ (Δ₁.append Θ₁)).inv) ≫
        Limits.prod.map (𝟙 (b₁.param ⨯ (b₂.param ⨯ b₃.param)))
          (carrierTensorIso Γ₁ (Δ₁.append Θ₁)).hom ≫
        (prodInterchange b₁.param (b₂.param ⨯ b₃.param)
          (carrier Γ₁) (carrier (Δ₁.append Θ₁))).hom ≫
        Limits.prod.map b₁.hom
          (Limits.prod.map (𝟙 (b₂.param ⨯ b₃.param)) (carrierTensorIso Δ₁ Θ₁).hom ≫
            (prodInterchange b₂.param b₃.param (carrier Δ₁) (carrier Θ₁)).hom ≫
            Limits.prod.map b₂.hom b₃.hom) := by
    apply Limits.prod.hom_ext
    · simp [Category.assoc, prodInterchange, Iso.inv_hom_id_assoc]
    · apply Limits.prod.hom_ext <;>
        simp [Category.assoc, prodInterchange, Iso.inv_hom_id_assoc]
  have hL' := (reassoc_of% hL)
    (Limits.prod.map (𝟙 (carrier Γ₂)) (carrierTensorIso Δ₂ Θ₂).inv ≫
      (carrierTensorIso Γ₂ (Δ₂.append Θ₂)).inv)
  simp only [Category.assoc, Limits.prod.map_map_assoc, Category.comp_id] at hL' ⊢
  exact hL'.symm

/-- Naturality of the left unitor in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archLeftUnitor_naturality {Γ Δ : Arch Z C} (f : Γ ⟶ Δ) :
    archTensorHom (𝟙 Arch.empty) f ≫ ofCarrierHom (carrierLeftUnitorIso Δ).hom =
      ofCarrierHom (carrierLeftUnitorIso Γ).hom ≫ f := by
  refine Quotient.inductionOn f fun b ↦ ArchHom.sound ?_
  refine ⟨Limits.prod.leftUnitor ((⊤_ C) ⨯ b.param) ≪≫ Limits.prod.leftUnitor b.param ≪≫
    (Limits.prod.rightUnitor b.param).symm, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor, ParamBlock.id, Iso.trans_hom, Iso.symm_hom,
    Limits.prod.leftUnitor_hom, Limits.prod.rightUnitor_inv, Category.assoc,
    Limits.prod.map_snd_assoc]
  rw [carrierTensorIso_empty_left_inv_hom Δ]
  have h :
      Limits.prod.map
          (Limits.prod.snd ≫ Limits.prod.snd ≫
            Limits.prod.lift (𝟙 b.param) (terminal.from b.param))
          (𝟙 (carrier (Arch.empty.append Γ))) ≫
        (Limits.prod.associator b.param (⊤_ C) (carrier (Arch.empty.append Γ))).hom ≫
        Limits.prod.map (𝟙 b.param) (Limits.prod.snd ≫ (carrierLeftUnitorIso Γ).hom) =
      (Limits.prod.associator (⊤_ C) ((⊤_ C) ⨯ b.param) (carrier (Arch.empty.append Γ))).hom ≫
        Limits.prod.snd ≫
        Limits.prod.map (𝟙 ((⊤_ C) ⨯ b.param)) (carrierTensorIso Arch.empty Γ).hom ≫
        (prodInterchange (⊤_ C) b.param (carrier Arch.empty) (carrier Γ)).hom ≫
        Limits.prod.snd := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, prodInterchange, Limits.prod.map_fst, Limits.prod.map_fst_assoc,
        Limits.prod.associator_hom, Limits.prod.lift_fst, Limits.prod.lift_fst_assoc,
        Limits.prod.lift_snd, Limits.prod.lift_snd_assoc, Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, prodInterchange, carrierLeftUnitorIso, Iso.refl_hom,
        Limits.prod.map_snd, Limits.prod.map_snd_assoc, Limits.prod.associator_hom,
        Limits.prod.lift_snd, Limits.prod.lift_snd_assoc, Category.id_comp,
        carrierTensorIso_empty_left_hom_snd]
  have h' := (reassoc_of% h) b.hom
  simp only [Limits.prod.map_snd] at h' ⊢
  exact h'

/-- Naturality of the right unitor in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archRightUnitor_naturality {Γ Δ : Arch Z C} (f : Γ ⟶ Δ) :
    archTensorHom f (𝟙 Arch.empty) ≫ ofCarrierHom (carrierRightUnitorIso Δ).hom =
      ofCarrierHom (carrierRightUnitorIso Γ).hom ≫ f := by
  refine Quotient.inductionOn f fun b ↦ ArchHom.sound ?_
  refine ⟨Limits.prod.leftUnitor _ ≪≫ Limits.prod.rightUnitor b.param ≪≫
    (Limits.prod.rightUnitor b.param).symm, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor, ParamBlock.id, Iso.trans_hom,
    Limits.prod.rightUnitor_hom, Category.assoc, Limits.prod.map_snd_assoc]
  rw [carrierTensorIso_empty_right_inv Δ]
  have h :
      Limits.prod.map
          (Limits.prod.snd ≫ Limits.prod.fst ≫
            Limits.prod.lift (𝟙 b.param) (terminal.from b.param))
          (𝟙 (carrier (Γ.append Arch.empty))) ≫
        (Limits.prod.associator b.param (⊤_ C) (carrier (Γ.append Arch.empty))).hom ≫
        Limits.prod.map (𝟙 b.param) (Limits.prod.snd ≫ (carrierRightUnitorIso Γ).hom) =
      (Limits.prod.associator (⊤_ C) (b.param ⨯ ⊤_ C) (carrier (Γ.append Arch.empty))).hom ≫
        Limits.prod.snd ≫
        Limits.prod.map (𝟙 (b.param ⨯ ⊤_ C)) (carrierTensorIso Γ Arch.empty).hom ≫
        (prodInterchange b.param (⊤_ C) (carrier Γ) (carrier Arch.empty)).hom ≫
        Limits.prod.fst := by
    apply Limits.prod.hom_ext
    · simp [prodInterchange]
    · simp [Category.assoc, prodInterchange, carrierTensorIso_empty_right_hom_fst]
  have h' := (reassoc_of% h) b.hom
  simp only [Limits.prod.map_fst] at h' ⊢
  exact h'

/-- Pentagon coherence identity in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archPentagon (Γ Δ Θ Λ : Arch Z C) :
    archTensorHom (ofCarrierHom (carrierAssocIso Γ Δ Θ).hom) (𝟙 Λ) ≫
        ofCarrierHom (carrierAssocIso Γ (Δ.append Θ) Λ).hom ≫
        archTensorHom (𝟙 Γ) (ofCarrierHom (carrierAssocIso Δ Θ Λ).hom) =
      ofCarrierHom (carrierAssocIso (Γ.append Δ) Θ Λ).hom ≫
        ofCarrierHom (carrierAssocIso Γ Δ (Θ.append Λ)).hom := by
  rw [← ofCarrierHom_id Λ, ← ofCarrierHom_id Γ, archTensorHom_ofCarrierHom,
    archTensorHom_ofCarrierHom, ← ofCarrierHom_comp, ← ofCarrierHom_comp, ← ofCarrierHom_comp]
  congr 1
  rw [← carrierAssocIso_hom_eq Γ Δ Θ, ← carrierAssocIso_hom_eq Δ Θ Λ,
    ← carrierAssocIso_hom_eq Γ (Δ.append Θ) Λ, ← carrierAssocIso_hom_eq (Γ.append Δ) Θ Λ,
    ← carrierAssocIso_hom_eq Γ Δ (Θ.append Λ)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hcore :
      Limits.prod.map
          ((carrierTensorIso (Γ.append Δ) Θ).hom ≫
            Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
            (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
            Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
            (carrierTensorIso Γ (Δ.append Θ)).inv)
          (𝟙 (carrier Λ)) ≫
        Limits.prod.map (carrierTensorIso Γ (Δ.append Θ)).hom (𝟙 (carrier Λ)) ≫
        (Limits.prod.associator (carrier Γ) (carrier (Δ.append Θ)) (carrier Λ)).hom ≫
        Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso (Δ.append Θ) Λ).inv ≫
        Limits.prod.map (𝟙 (carrier Γ))
          ((carrierTensorIso (Δ.append Θ) Λ).hom ≫
            Limits.prod.map (carrierTensorIso Δ Θ).hom (𝟙 (carrier Λ)) ≫
            (Limits.prod.associator (carrier Δ) (carrier Θ) (carrier Λ)).hom ≫
            Limits.prod.map (𝟙 (carrier Δ)) (carrierTensorIso Θ Λ).inv ≫
            (carrierTensorIso Δ (Θ.append Λ)).inv) =
      Limits.prod.map (carrierTensorIso (Γ.append Δ) Θ).hom (𝟙 (carrier Λ)) ≫
        (Limits.prod.associator (carrier (Γ.append Δ)) (carrier Θ) (carrier Λ)).hom ≫
        Limits.prod.map (𝟙 (carrier (Γ.append Δ))) (carrierTensorIso Θ Λ).inv ≫
        Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier (Θ.append Λ))) ≫
        (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier (Θ.append Λ))).hom ≫
        Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ (Θ.append Λ)).inv := by
    apply Limits.prod.hom_ext
    · simp [Category.assoc, Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, Limits.prod.map_snd]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      have hinner :
          Limits.prod.map
              ((carrierTensorIso (Γ.append Δ) Θ).hom ≫
                Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
                (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
                Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
                (carrierTensorIso Γ (Δ.append Θ)).inv)
              (𝟙 (carrier Λ)) ≫
            Limits.prod.map (carrierTensorIso Γ (Δ.append Θ)).hom (𝟙 (carrier Λ)) ≫
            (Limits.prod.associator (carrier Γ) (carrier (Δ.append Θ)) (carrier Λ)).hom ≫
            Limits.prod.snd ≫
            (carrierTensorIso (Δ.append Θ) Λ).inv ≫
            (carrierTensorIso (Δ.append Θ) Λ).hom ≫
            Limits.prod.map (carrierTensorIso Δ Θ).hom (𝟙 (carrier Λ)) ≫
            (Limits.prod.associator (carrier Δ) (carrier Θ) (carrier Λ)).hom ≫
            Limits.prod.map (𝟙 (carrier Δ)) (carrierTensorIso Θ Λ).inv =
          Limits.prod.map (carrierTensorIso (Γ.append Δ) Θ).hom (𝟙 (carrier Λ)) ≫
            (Limits.prod.associator (carrier (Γ.append Δ)) (carrier Θ) (carrier Λ)).hom ≫
            Limits.prod.map (𝟙 (carrier (Γ.append Δ))) (carrierTensorIso Θ Λ).inv ≫
            Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier (Θ.append Λ))) ≫
            (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier (Θ.append Λ))).hom ≫
            Limits.prod.snd := by
        apply Limits.prod.hom_ext
        · simp [Category.assoc, Iso.inv_hom_id_assoc]
        · have hsub :
              Limits.prod.map
                  ((carrierTensorIso (Γ.append Δ) Θ).hom ≫
                    Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
                    (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
                    Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
                    (carrierTensorIso Γ (Δ.append Θ)).inv)
                  (𝟙 (carrier Λ)) ≫
                Limits.prod.map (carrierTensorIso Γ (Δ.append Θ)).hom (𝟙 (carrier Λ)) ≫
                (Limits.prod.associator (carrier Γ) (carrier (Δ.append Θ)) (carrier Λ)).hom ≫
                Limits.prod.snd ≫
                (carrierTensorIso (Δ.append Θ) Λ).inv ≫
                (carrierTensorIso (Δ.append Θ) Λ).hom ≫
                Limits.prod.map (carrierTensorIso Δ Θ).hom (𝟙 (carrier Λ)) ≫
                (Limits.prod.associator (carrier Δ) (carrier Θ) (carrier Λ)).hom ≫
                Limits.prod.snd =
              Limits.prod.map (carrierTensorIso (Γ.append Δ) Θ).hom (𝟙 (carrier Λ)) ≫
                (Limits.prod.associator (carrier (Γ.append Δ)) (carrier Θ) (carrier Λ)).hom ≫
                Limits.prod.snd := by
            apply Limits.prod.hom_ext <;> simp [Category.assoc, Iso.inv_hom_id_assoc]
          have hsub' := (reassoc_of% hsub) (carrierTensorIso Θ Λ).inv
          simp only [Category.assoc, Limits.prod.map_snd,
            Limits.prod.associator_hom, Limits.prod.lift_snd, Limits.prod.lift_snd_assoc,
            Category.comp_id] at hsub' ⊢
          exact hsub'
      have hinner' := (reassoc_of% hinner) (carrierTensorIso Δ (Θ.append Λ)).inv
      simp only [Category.assoc, Limits.prod.map_snd] at hinner' ⊢
      exact hinner'
  rw [reassoc_of% hcore]

/-- Triangle coherence identity in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archTriangle (Γ Δ : Arch Z C) :
    ofCarrierHom (carrierAssocIso Γ Arch.empty Δ).hom ≫
        archTensorHom (𝟙 Γ) (ofCarrierHom (carrierLeftUnitorIso Δ).hom) =
      archTensorHom (ofCarrierHom (carrierRightUnitorIso Γ).hom) (𝟙 Δ) := by
  rw [← ofCarrierHom_id Γ, ← ofCarrierHom_id Δ, archTensorHom_ofCarrierHom,
    archTensorHom_ofCarrierHom, ← ofCarrierHom_comp]
  congr 1
  rw [← carrierAssocIso_hom_eq Γ Arch.empty Δ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, carrierLeftUnitorIso, Iso.refl_hom]
  have hid' :
      Limits.prod.map (𝟙 (carrier Γ)) (𝟙 (carrier Δ)) ≫ (carrierTensorIso Γ Δ).inv =
        (carrierTensorIso Γ Δ).inv := by
    rw [Limits.prod.map_id_id]
    exact Category.id_comp _
  change (carrierTensorIso (Γ.append Arch.empty) Δ).hom ≫
      Limits.prod.map (carrierTensorIso Γ Arch.empty).hom (𝟙 (carrier Δ)) ≫
      (Limits.prod.associator (carrier Γ) (carrier Arch.empty) (carrier Δ)).hom ≫
      Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Arch.empty Δ).inv ≫
      Limits.prod.map (𝟙 (carrier Γ)) (𝟙 (carrier Δ)) ≫
      (carrierTensorIso Γ Δ).inv =
    (carrierTensorIso (Γ.append Arch.empty) Δ).hom ≫
      Limits.prod.map (carrierRightUnitorIso Γ).hom (𝟙 (carrier Δ)) ≫
      (carrierTensorIso Γ Δ).inv
  rw [hid']
  have hmid :
      Limits.prod.map (carrierTensorIso Γ Arch.empty).hom (𝟙 (carrier Δ)) ≫
          (Limits.prod.associator (carrier Γ) (carrier Arch.empty) (carrier Δ)).hom ≫
          Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Arch.empty Δ).inv =
        Limits.prod.map (carrierRightUnitorIso Γ).hom (𝟙 (carrier Δ)) := by
    rw [carrierTensorIso_empty_left_inv Δ]
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.map_fst, Limits.prod.associator_hom,
        Limits.prod.lift_fst, Limits.prod.map_fst_assoc, Category.comp_id]
      rw [carrierTensorIso_empty_right_hom_fst]
      exact (Limits.prod.map_fst _ _).symm
    · simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.associator_hom,
        Limits.prod.lift_snd_assoc]
      have hl : Limits.prod.lift
            ((Limits.prod.fst :
                (carrier Γ ⨯ carrier (Arch.empty : Arch Z C)) ⨯ carrier Δ ⟶
                carrier Γ ⨯ carrier (Arch.empty : Arch Z C)) ≫ Limits.prod.snd)
            (Limits.prod.snd :
              (carrier Γ ⨯ carrier (Arch.empty : Arch Z C)) ⨯ carrier Δ ⟶ carrier Δ) ≫
          (Limits.prod.snd : carrier (Arch.empty : Arch Z C) ⨯ carrier Δ ⟶ carrier Δ) =
          Limits.prod.snd := Limits.prod.lift_snd _ _
      exact (congrArg (Limits.prod.map (carrierTensorIso Γ Arch.empty).hom (𝟙 (carrier Δ)) ≫ ·)
        hl).trans (Limits.prod.map_snd _ _)
  rw [reassoc_of% hmid]

/-- Monoidal category structure on `Arch Z C` (`def:tensor-arch`, `prop:symm-monoidal`). -/
noncomputable instance instMonoidalCategoryArch : MonoidalCategory (Arch Z C) :=
  @MonoidalCategory.ofTensorHom (Arch Z C) _
    { tensorObj := Arch.append
      tensorHom := archTensorHom
      whiskerLeft := fun X {_ _} g ↦ archTensorHom (𝟙 X) g
      whiskerRight := fun {_ _} f Y ↦ archTensorHom f (𝟙 Y)
      tensorUnit := Arch.empty
      associator := fun Γ Δ Θ ↦ ofCarrierIso (carrierAssocIso Γ Δ Θ)
      leftUnitor := fun Γ ↦ ofCarrierIso (carrierLeftUnitorIso Γ)
      rightUnitor := fun Γ ↦ ofCarrierIso (carrierRightUnitorIso Γ) }
    (id_tensorHom_id := archTensorHom_id_id)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := archTensorHom_comp)
    (associator_naturality := archAssociator_naturality)
    (leftUnitor_naturality := archLeftUnitor_naturality)
    (rightUnitor_naturality := archRightUnitor_naturality)
    (pentagon := archPentagon)
    (triangle := archTriangle)

@[simp]
theorem arch_tensorObj (Γ Δ : Arch Z C) : Γ ⊗ Δ = Γ.append Δ := rfl

@[simp]
theorem arch_tensorUnit : (𝟙_ (Arch Z C)) = Arch.empty := rfl

@[simp]
theorem arch_tensorHom {Γ₁ Γ₂ Δ₁ Δ₂ : Arch Z C} (f : Γ₁ ⟶ Γ₂) (g : Δ₁ ⟶ Δ₂) :
    f ⊗ₘ g = archTensorHom f g := rfl

@[simp]
theorem arch_associator_hom (Γ Δ Θ : Arch Z C) :
    (α_ Γ Δ Θ).hom = ofCarrierHom (carrierAssocIso Γ Δ Θ).hom := rfl

@[simp]
theorem arch_leftUnitor_hom (Γ : Arch Z C) :
    (λ_ Γ).hom = ofCarrierHom (carrierLeftUnitorIso Γ).hom := rfl

@[simp]
theorem arch_rightUnitor_hom (Γ : Arch Z C) :
    (ρ_ Γ).hom = ofCarrierHom (carrierRightUnitorIso Γ).hom := rfl

/-- Left naturality of the braiding in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archBraiding_naturality_left {Γ₁ Γ₂ : Arch Z C} (f : Γ₁ ⟶ Γ₂) (Δ : Arch Z C) :
    (f ▷ Δ) ≫ ofCarrierHom (carrierBraidIso Γ₂ Δ).hom =
      ofCarrierHom (carrierBraidIso Γ₁ Δ).hom ≫ (Δ ◁ f) := by
  change archTensorHom f (𝟙 Δ) ≫ ofCarrierHom (carrierBraidIso Γ₂ Δ).hom =
    ofCarrierHom (carrierBraidIso Γ₁ Δ).hom ≫ archTensorHom (𝟙 Δ) f
  refine Quotient.inductionOn f fun b ↦ ArchHom.sound ?_
  refine ⟨Limits.prod.leftUnitor _ ≪≫ Limits.prod.rightUnitor b.param ≪≫
    (Limits.prod.leftUnitor b.param).symm ≪≫ (Limits.prod.rightUnitor _).symm, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor, ParamBlock.id, carrierBraidIso,
    Iso.trans_hom, Iso.symm_hom, Limits.prod.leftUnitor_inv, Limits.prod.rightUnitor_hom]
  have hmid :
      (Limits.prod.associator (⊤_ C) (b.param ⨯ ⊤_ C) (carrier (Γ₁.append Δ))).hom ≫
          Limits.prod.map (𝟙 (⊤_ C))
            (Limits.prod.map (𝟙 (b.param ⨯ ⊤_ C)) (carrierTensorIso Γ₁ Δ).hom ≫
              (prodInterchange b.param (⊤_ C) (carrier Γ₁) (carrier Δ)).hom ≫
              Limits.prod.map b.hom Limits.prod.snd) ≫
          Limits.prod.snd ≫ (Limits.prod.braiding (carrier Γ₂) (carrier Δ)).hom =
        Limits.prod.map
            (Limits.prod.snd ≫ Limits.prod.fst ≫
              Limits.prod.lift (terminal.from b.param) (𝟙 b.param) ≫
              Limits.prod.lift (𝟙 ((⊤_ C) ⨯ b.param)) (terminal.from ((⊤_ C) ⨯ b.param)))
            (𝟙 (carrier (Γ₁.append Δ))) ≫
          (Limits.prod.associator ((⊤_ C) ⨯ b.param) (⊤_ C) (carrier (Γ₁.append Δ))).hom ≫
          Limits.prod.map (𝟙 ((⊤_ C) ⨯ b.param))
            (Limits.prod.snd ≫ (carrierTensorIso Γ₁ Δ).hom ≫
              (Limits.prod.braiding (carrier Γ₁) (carrier Δ)).hom) ≫
          (prodInterchange (⊤_ C) b.param (carrier Δ) (carrier Γ₁)).hom ≫
          Limits.prod.map Limits.prod.snd b.hom := by
    apply Limits.prod.hom_ext
    · simp [prodInterchange]
    · have hb :
          (Limits.prod.associator (⊤_ C) (b.param ⨯ ⊤_ C) (carrier (Γ₁.append Δ))).hom ≫
              Limits.prod.snd ≫
              Limits.prod.map (𝟙 (b.param ⨯ ⊤_ C)) (carrierTensorIso Γ₁ Δ).hom ≫
              (prodInterchange b.param (⊤_ C) (carrier Γ₁) (carrier Δ)).hom ≫
              Limits.prod.fst =
            Limits.prod.map
                (Limits.prod.snd ≫ Limits.prod.fst ≫
                  Limits.prod.lift (terminal.from b.param) (𝟙 b.param) ≫
                  Limits.prod.lift (𝟙 ((⊤_ C) ⨯ b.param)) (terminal.from ((⊤_ C) ⨯ b.param)))
                (𝟙 (carrier (Γ₁.append Δ))) ≫
              (Limits.prod.associator ((⊤_ C) ⨯ b.param) (⊤_ C) (carrier (Γ₁.append Δ))).hom ≫
              Limits.prod.map (𝟙 ((⊤_ C) ⨯ b.param))
                (Limits.prod.snd ≫ (carrierTensorIso Γ₁ Δ).hom ≫
                  (Limits.prod.braiding (carrier Γ₁) (carrier Δ)).hom) ≫
              (prodInterchange (⊤_ C) b.param (carrier Δ) (carrier Γ₁)).hom ≫
              Limits.prod.snd := by
        apply Limits.prod.hom_ext <;> simp [prodInterchange]
      have hb' := (reassoc_of% hb) b.hom
      simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.map_snd_assoc,
        Limits.prod.map_fst, Limits.prod.braiding_hom, Limits.prod.lift_snd] at hb' ⊢
      exact hb'
  have hmid' := (reassoc_of% hmid.symm) (carrierTensorIso Δ Γ₂).inv
  simp only [Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.map_map_assoc,
    Category.comp_id, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at hmid' ⊢
  exact hmid'

/-- Right naturality of the braiding in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archBraiding_naturality_right (Γ : Arch Z C) {Δ₁ Δ₂ : Arch Z C} (g : Δ₁ ⟶ Δ₂) :
    (Γ ◁ g) ≫ ofCarrierHom (carrierBraidIso Γ Δ₂).hom =
      ofCarrierHom (carrierBraidIso Γ Δ₁).hom ≫ (g ▷ Γ) := by
  change archTensorHom (𝟙 Γ) g ≫ ofCarrierHom (carrierBraidIso Γ Δ₂).hom =
    ofCarrierHom (carrierBraidIso Γ Δ₁).hom ≫ archTensorHom g (𝟙 Γ)
  refine Quotient.inductionOn g fun b ↦ ArchHom.sound ?_
  refine ⟨Limits.prod.leftUnitor _ ≪≫ Limits.prod.leftUnitor b.param ≪≫
    (Limits.prod.rightUnitor b.param).symm ≪≫ (Limits.prod.rightUnitor _).symm, ?_⟩
  simp only [ParamBlock.comp, ParamBlock.tensor, ParamBlock.id, carrierBraidIso,
    Iso.trans_hom, Iso.symm_hom, Limits.prod.leftUnitor_hom, Limits.prod.rightUnitor_inv]
  have hmid :
      (Limits.prod.associator (⊤_ C) ((⊤_ C) ⨯ b.param) (carrier (Γ.append Δ₁))).hom ≫
          Limits.prod.map (𝟙 (⊤_ C))
            (Limits.prod.map (𝟙 ((⊤_ C) ⨯ b.param)) (carrierTensorIso Γ Δ₁).hom ≫
              (prodInterchange (⊤_ C) b.param (carrier Γ) (carrier Δ₁)).hom ≫
              Limits.prod.map Limits.prod.snd b.hom) ≫
          Limits.prod.snd ≫ (Limits.prod.braiding (carrier Γ) (carrier Δ₂)).hom =
        Limits.prod.map
            (Limits.prod.snd ≫ Limits.prod.snd ≫
              Limits.prod.lift (𝟙 b.param) (terminal.from b.param) ≫
              Limits.prod.lift (𝟙 (b.param ⨯ ⊤_ C)) (terminal.from (b.param ⨯ ⊤_ C)))
            (𝟙 (carrier (Γ.append Δ₁))) ≫
          (Limits.prod.associator (b.param ⨯ ⊤_ C) (⊤_ C) (carrier (Γ.append Δ₁))).hom ≫
          Limits.prod.map (𝟙 (b.param ⨯ ⊤_ C))
            (Limits.prod.snd ≫ (carrierTensorIso Γ Δ₁).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Δ₁)).hom) ≫
          (prodInterchange b.param (⊤_ C) (carrier Δ₁) (carrier Γ)).hom ≫
          Limits.prod.map b.hom Limits.prod.snd := by
    apply Limits.prod.hom_ext
    · have hb :
          (Limits.prod.associator (⊤_ C) ((⊤_ C) ⨯ b.param) (carrier (Γ.append Δ₁))).hom ≫
              Limits.prod.snd ≫
              Limits.prod.map (𝟙 ((⊤_ C) ⨯ b.param)) (carrierTensorIso Γ Δ₁).hom ≫
              (prodInterchange (⊤_ C) b.param (carrier Γ) (carrier Δ₁)).hom ≫
              Limits.prod.snd =
            Limits.prod.map
                (Limits.prod.snd ≫ Limits.prod.snd ≫
                  Limits.prod.lift (𝟙 b.param) (terminal.from b.param) ≫
                  Limits.prod.lift (𝟙 (b.param ⨯ ⊤_ C)) (terminal.from (b.param ⨯ ⊤_ C)))
                (𝟙 (carrier (Γ.append Δ₁))) ≫
              (Limits.prod.associator (b.param ⨯ ⊤_ C) (⊤_ C) (carrier (Γ.append Δ₁))).hom ≫
              Limits.prod.map (𝟙 (b.param ⨯ ⊤_ C))
                (Limits.prod.snd ≫ (carrierTensorIso Γ Δ₁).hom ≫
                  (Limits.prod.braiding (carrier Γ) (carrier Δ₁)).hom) ≫
              (prodInterchange b.param (⊤_ C) (carrier Δ₁) (carrier Γ)).hom ≫
              Limits.prod.fst := by
        apply Limits.prod.hom_ext <;> simp [prodInterchange]
      have hb' := (reassoc_of% hb) b.hom
      simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.map_snd_assoc,
        Limits.prod.map_fst, Limits.prod.braiding_hom, Limits.prod.lift_fst] at hb' ⊢
      exact hb'
    · simp [prodInterchange]
  have hmid' := (reassoc_of% hmid.symm) (carrierTensorIso Δ₂ Γ).inv
  simp only [Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.map_map_assoc,
    Category.comp_id, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at hmid' ⊢
  exact hmid'

/-- Forward hexagon identity in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archHexagon_forward (Γ Δ Θ : Arch Z C) :
    (α_ Γ Δ Θ).hom ≫ ofCarrierHom (carrierBraidIso Γ (Δ ⊗ Θ)).hom ≫ (α_ Δ Θ Γ).hom =
      (ofCarrierHom (carrierBraidIso Γ Δ).hom ▷ Θ) ≫
        (α_ Δ Γ Θ).hom ≫ (Δ ◁ ofCarrierHom (carrierBraidIso Γ Θ).hom) := by
  change ofCarrierHom (carrierAssocIso Γ Δ Θ).hom ≫
      ofCarrierHom (carrierBraidIso Γ (Δ.append Θ)).hom ≫
      ofCarrierHom (carrierAssocIso Δ Θ Γ).hom =
    archTensorHom (ofCarrierHom (carrierBraidIso Γ Δ).hom) (𝟙 Θ) ≫
      ofCarrierHom (carrierAssocIso Δ Γ Θ).hom ≫
      archTensorHom (𝟙 Δ) (ofCarrierHom (carrierBraidIso Γ Θ).hom)
  rw [← ofCarrierHom_id Θ, ← ofCarrierHom_id Δ, archTensorHom_ofCarrierHom,
    archTensorHom_ofCarrierHom, ← ofCarrierHom_comp, ← ofCarrierHom_comp,
    ← ofCarrierHom_comp, ← ofCarrierHom_comp]
  congr 1
  rw [← carrierAssocIso_hom_eq Γ Δ Θ, ← carrierAssocIso_hom_eq Δ Θ Γ,
    ← carrierAssocIso_hom_eq Δ Γ Θ]
  simp only [carrierBraidIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have hcore :
      Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
          (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
          Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
          (Limits.prod.braiding (carrier Γ) (carrier (Δ.append Θ))).hom ≫
          Limits.prod.map (carrierTensorIso Δ Θ).hom (𝟙 (carrier Γ)) ≫
          (Limits.prod.associator (carrier Δ) (carrier Θ) (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 (carrier Δ)) (carrierTensorIso Θ Γ).inv =
        Limits.prod.map
            ((carrierTensorIso Γ Δ).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Δ)).hom ≫
              (carrierTensorIso Δ Γ).inv)
            (𝟙 (carrier Θ)) ≫
          Limits.prod.map (carrierTensorIso Δ Γ).hom (𝟙 (carrier Θ)) ≫
          (Limits.prod.associator (carrier Δ) (carrier Γ) (carrier Θ)).hom ≫
          Limits.prod.map (𝟙 (carrier Δ)) (carrierTensorIso Γ Θ).inv ≫
          Limits.prod.map (𝟙 (carrier Δ))
            ((carrierTensorIso Γ Θ).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Θ)).hom ≫
              (carrierTensorIso Θ Γ).inv) := by
    apply Limits.prod.hom_ext
    · simp [Category.assoc, Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, Limits.prod.map_snd]
      have hinner :
          Limits.prod.map (carrierTensorIso Γ Δ).hom (𝟙 (carrier Θ)) ≫
              (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).hom ≫
              Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).inv ≫
              (Limits.prod.braiding (carrier Γ) (carrier (Δ.append Θ))).hom ≫
              Limits.prod.map (carrierTensorIso Δ Θ).hom (𝟙 (carrier Γ)) ≫
              (Limits.prod.associator (carrier Δ) (carrier Θ) (carrier Γ)).hom ≫
              Limits.prod.snd =
            Limits.prod.map
                ((carrierTensorIso Γ Δ).hom ≫
                  (Limits.prod.braiding (carrier Γ) (carrier Δ)).hom ≫
                  (carrierTensorIso Δ Γ).inv)
                (𝟙 (carrier Θ)) ≫
              Limits.prod.map (carrierTensorIso Δ Γ).hom (𝟙 (carrier Θ)) ≫
              (Limits.prod.associator (carrier Δ) (carrier Γ) (carrier Θ)).hom ≫
              Limits.prod.snd ≫
              (carrierTensorIso Γ Θ).inv ≫
              (carrierTensorIso Γ Θ).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Θ)).hom := by
        apply Limits.prod.hom_ext <;> simp [Category.assoc, Iso.inv_hom_id_assoc]
      have hinner' := (reassoc_of% hinner) (carrierTensorIso Θ Γ).inv
      simp only [Limits.prod.map_snd_assoc] at hinner' ⊢
      exact hinner'
  exact (reassoc_of% hcore) (carrierTensorIso Δ (Θ.append Γ)).inv

/-- Reverse hexagon identity in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archHexagon_reverse (Γ Δ Θ : Arch Z C) :
    (α_ Γ Δ Θ).inv ≫ ofCarrierHom (carrierBraidIso (Γ ⊗ Δ) Θ).hom ≫ (α_ Θ Γ Δ).inv =
      (Γ ◁ ofCarrierHom (carrierBraidIso Δ Θ).hom) ≫
        (α_ Γ Θ Δ).inv ≫ (ofCarrierHom (carrierBraidIso Γ Θ).hom ▷ Δ) := by
  change ofCarrierHom (carrierAssocIso Γ Δ Θ).inv ≫
      ofCarrierHom (carrierBraidIso (Γ.append Δ) Θ).hom ≫
      ofCarrierHom (carrierAssocIso Θ Γ Δ).inv =
    archTensorHom (𝟙 Γ) (ofCarrierHom (carrierBraidIso Δ Θ).hom) ≫
      ofCarrierHom (carrierAssocIso Γ Θ Δ).inv ≫
      archTensorHom (ofCarrierHom (carrierBraidIso Γ Θ).hom) (𝟙 Δ)
  rw [← ofCarrierHom_id Γ, ← ofCarrierHom_id Δ, archTensorHom_ofCarrierHom,
    archTensorHom_ofCarrierHom, ← ofCarrierHom_comp, ← ofCarrierHom_comp,
    ← ofCarrierHom_comp, ← ofCarrierHom_comp]
  congr 1
  rw [carrierAssocIso_inv_eq Γ Δ Θ, carrierAssocIso_inv_eq Θ Γ Δ,
    carrierAssocIso_inv_eq Γ Θ Δ]
  simp only [carrierBraidIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have hcore :
      Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).hom ≫
          (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).inv ≫
          Limits.prod.map (carrierTensorIso Γ Δ).inv (𝟙 (carrier Θ)) ≫
          (Limits.prod.braiding (carrier (Γ.append Δ)) (carrier Θ)).hom ≫
          Limits.prod.map (𝟙 (carrier Θ)) (carrierTensorIso Γ Δ).hom ≫
          (Limits.prod.associator (carrier Θ) (carrier Γ) (carrier Δ)).inv ≫
          Limits.prod.map (carrierTensorIso Θ Γ).inv (𝟙 (carrier Δ)) =
        Limits.prod.map (𝟙 (carrier Γ))
            ((carrierTensorIso Δ Θ).hom ≫
              (Limits.prod.braiding (carrier Δ) (carrier Θ)).hom ≫
              (carrierTensorIso Θ Δ).inv) ≫
          Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Θ Δ).hom ≫
          (Limits.prod.associator (carrier Γ) (carrier Θ) (carrier Δ)).inv ≫
          Limits.prod.map (carrierTensorIso Γ Θ).inv (𝟙 (carrier Δ)) ≫
          Limits.prod.map
            ((carrierTensorIso Γ Θ).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Θ)).hom ≫
              (carrierTensorIso Θ Γ).inv)
            (𝟙 (carrier Δ)) := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.map_fst]
      have hinner :
          Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Δ Θ).hom ≫
              (Limits.prod.associator (carrier Γ) (carrier Δ) (carrier Θ)).inv ≫
              Limits.prod.map (carrierTensorIso Γ Δ).inv (𝟙 (carrier Θ)) ≫
              (Limits.prod.braiding (carrier (Γ.append Δ)) (carrier Θ)).hom ≫
              Limits.prod.map (𝟙 (carrier Θ)) (carrierTensorIso Γ Δ).hom ≫
              (Limits.prod.associator (carrier Θ) (carrier Γ) (carrier Δ)).inv ≫
              Limits.prod.fst =
            Limits.prod.map (𝟙 (carrier Γ))
                ((carrierTensorIso Δ Θ).hom ≫
                  (Limits.prod.braiding (carrier Δ) (carrier Θ)).hom ≫
                  (carrierTensorIso Θ Δ).inv) ≫
              Limits.prod.map (𝟙 (carrier Γ)) (carrierTensorIso Θ Δ).hom ≫
              (Limits.prod.associator (carrier Γ) (carrier Θ) (carrier Δ)).inv ≫
              Limits.prod.fst ≫
              (carrierTensorIso Γ Θ).inv ≫
              (carrierTensorIso Γ Θ).hom ≫
              (Limits.prod.braiding (carrier Γ) (carrier Θ)).hom := by
        apply Limits.prod.hom_ext <;> simp [Category.assoc, Iso.inv_hom_id_assoc]
      have hinner' := (reassoc_of% hinner) (carrierTensorIso Θ Γ).inv
      simp only [Limits.prod.map_fst_assoc] at hinner' ⊢
      exact hinner'
    · simp [Category.assoc, Iso.inv_hom_id_assoc]
  exact (reassoc_of% hcore) (carrierTensorIso (Θ.append Γ) Δ).inv

/-- Symmetry involution in `Arch Z C` (`prop:symm-monoidal`). -/
theorem archSymmetry (Γ Δ : Arch Z C) :
    ofCarrierHom (carrierBraidIso Γ Δ).hom ≫ ofCarrierHom (carrierBraidIso Δ Γ).hom =
      𝟙 (Γ ⊗ Δ) := by
  rw [← ofCarrierHom_comp]
  have h : (carrierBraidIso Γ Δ).hom ≫ (carrierBraidIso Δ Γ).hom = 𝟙 (carrier (Γ.append Δ)) := by
    simp only [carrierBraidIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Limits.prod.symmetry_assoc, Iso.hom_inv_id]
  rw [h, ofCarrierHom_id]
  rfl

/-- Symmetric monoidal category structure on `Arch Z C` (`prop:symm-monoidal`). -/
noncomputable instance instSymmetricCategoryArch : SymmetricCategory (Arch Z C) where
  braiding Γ Δ := ofCarrierIso (carrierBraidIso Γ Δ)
  braiding_naturality_left f Δ := archBraiding_naturality_left f Δ
  braiding_naturality_right Γ {_ _} g := archBraiding_naturality_right Γ g
  hexagon_forward := archHexagon_forward
  hexagon_reverse := archHexagon_reverse
  symmetry := archSymmetry

@[simp] theorem arch_braiding_hom (Γ Δ : Arch Z C) :
    (β_ Γ Δ).hom = ofCarrierHom (carrierBraidIso Γ Δ).hom := rfl

end Carrier

end Papers.arxiv_2603_28946
