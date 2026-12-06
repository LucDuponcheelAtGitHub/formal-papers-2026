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

public import Papers.arxiv_2603_28946.ProofTheory

/-!
# Soundness of the Extracted Calculus in the Categorized Architecture

This module formalizes Section 4 (definitions and theorems `def:output-extension` through
`cor:resource-reading`) of Carlos Ramírez Ovalle, *From Categorized Neural Architectures to
Subexponential Proof Theory* (`arXiv:2603.28946`).

## Main definitions

* `Papers.arxiv_2603_28946.OutputZone`: the output-extended zone set `Ẑ = Z ⊔ {o}`
  (`def:output-extension`).
* `Papers.arxiv_2603_28946.embedOutputFunctor`: the canonical symmetric monoidal embedding
  `Arch Z C ⥤ Arch (OutputZone Z) C` (`def:output-extension`).
* `Papers.arxiv_2603_28946.evalFormula`, `Papers.arxiv_2603_28946.evalCtx`, and
  `Papers.arxiv_2603_28946.outObj`: interpretation of tensorial formulas, ordered zone
  contexts, and output objects (`def:formula-semantics`).
* `Papers.arxiv_2603_28946.readoutBlock`, `Papers.arxiv_2603_28946.inputBlock`,
  `Papers.arxiv_2603_28946.tensorOutBlock`, `Papers.arxiv_2603_28946.tensorDecompBlock`,
  `Papers.arxiv_2603_28946.unitOutBlock`, and `Papers.arxiv_2603_28946.unitDiscardBlock`:
  the six canonical semantic interface blocks (`def:semantic-interface`).
* `Papers.arxiv_2603_28946.DiagLic`: the smallest class of morphisms in `Arch (OutputZone Z) C`
  containing structural isomorphisms, interface blocks, coercions, licensed discards, and licensed
  diagonals, closed under composition and tensor product (`def:licensed-diagrams`).

## Main results

* `Papers.arxiv_2603_28946.diagLic_comp_structural`: stability of `DiagLic` under pre- and
  post-composition with canonical structural isomorphisms (`lem:diag-stability`).
* `Papers.arxiv_2603_28946.soundness_literal`, `Papers.arxiv_2603_28946.soundness`,
  `Papers.arxiv_2603_28946.soundness_weak_step`, and
  `Papers.arxiv_2603_28946.soundness_contr_step`: soundness of the extracted calculus into
  `DiagLic`, with explicit factorization through designated discard and diagonal families
  (`thm:soundness`).
* `Papers.arxiv_2603_28946.resource_reading`: exact correspondence between licensed
  structural operations and sound structural rules (`cor:resource-reading`).
-/

public section

universe uZ uA uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### Output extension of the zone set (`def:output-extension`) -/

/-- The output-extended zone set `Ẑ := Z ⊔ {o}`, realized as `Option Z` where `some z`
represents `z ∈ Z` and `none` represents the distinguished output symbol `o`
(`def:output-extension`). -/
abbrev OutputZone (Z : Type uZ) : Type uZ := Option Z

/-- Embed a typed resource context over `Z` into one over `OutputZone Z` by tagging each
zone label with `some`. -/
@[expose]
def embedOutputObj {Z : Type uZ} {C : Type uC} (Γ : Arch Z C) : Arch (OutputZone Z) C :=
  ⟨Γ.ctx.map fun p ↦ (some p.1, p.2)⟩

@[simp]
theorem embedOutputObj_empty {Z : Type uZ} {C : Type uC} :
    embedOutputObj (Arch.empty : Arch Z C) = Arch.empty := rfl

@[simp]
theorem embedOutputObj_singleton {Z : Type uZ} {C : Type uC} (z : Z) (A : C) :
    embedOutputObj (Arch.singleton z A) = Arch.singleton (some z) A := rfl

@[simp]
theorem embedOutputObj_append {Z : Type uZ} {C : Type uC} (Γ Δ : Arch Z C) :
    embedOutputObj (Γ.append Δ) = (embedOutputObj Γ).append (embedOutputObj Δ) := by
  ext
  simp [embedOutputObj]

section OutputFunctor

variable (Z : Type uZ) (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]

/-- Mapping zone labels by `some` leaves the product carrier `⟦Γ⟧` unchanged. -/
theorem ctxCarrier_map_some (Γ : List (Z × C)) :
    ctxCarrier (Γ.map fun p ↦ (some p.1, p.2)) = ctxCarrier Γ := by
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨z, A⟩
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.map_cons, ctxCarrier_cons_cons]
      exact congrArg (A ⨯ ·) ih

/-- Carrier equality for `embedOutputObj`. -/
theorem carrier_embedOutputObj (Γ : Arch Z C) :
    carrier (embedOutputObj Γ) = carrier Γ :=
  ctxCarrier_map_some Z C Γ.ctx

/-- Embed a parametrised resource block from `Arch Z C` into `Arch (OutputZone Z) C`. -/
noncomputable def embedParamBlock {Γ Δ : Arch Z C} (b : ParamBlock Γ Δ) :
    ParamBlock (embedOutputObj Γ) (embedOutputObj Δ) where
  param := b.param
  hom :=
    Limits.prod.map (𝟙 b.param) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
      b.hom ≫ eqToHom (carrier_embedOutputObj Z C Δ).symm

/-- Embedding parametrised resource blocks respects reparametrisation equivalence. -/
theorem embedParamBlock_respects {Γ Δ : Arch Z C} {b₁ b₂ : ParamBlock Γ Δ}
    (h : BlockEquiv b₁ b₂) : BlockEquiv (embedParamBlock Z C b₁) (embedParamBlock Z C b₂) := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  simp only [embedParamBlock]
  have hswap :
      Limits.prod.map u.hom (𝟙 (carrier (embedOutputObj Γ))) ≫
          Limits.prod.map (𝟙 b₂.param) (eqToHom (carrier_embedOutputObj Z C Γ)) =
        Limits.prod.map (𝟙 b₁.param) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
          Limits.prod.map u.hom (𝟙 (carrier Γ)) := by
    rw [Limits.prod.map_map, Limits.prod.map_map, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]
  rw [reassoc_of% hswap, reassoc_of% hu]

/-- Canonical embedding functor `Arch Z C ⥤ Arch (OutputZone Z) C` (`def:output-extension`). -/
@[expose]
noncomputable def embedOutputFunctor : Arch Z C ⥤ Arch (OutputZone Z) C where
  obj := embedOutputObj
  map {Γ Δ} f :=
    Quotient.liftOn f (fun b ↦ ArchHom.mk (embedParamBlock Z C b))
      (fun _ _ h ↦ ArchHom.sound (embedParamBlock_respects Z C h))
  map_id Γ := by
    apply ArchHom.sound
    refine ⟨Iso.refl (⊤_ C), ?_⟩
    change Limits.prod.map (𝟙 (⊤_ C)) (𝟙 (carrier (embedOutputObj Γ))) ≫ Limits.prod.snd =
      Limits.prod.map (𝟙 (⊤_ C)) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
        Limits.prod.snd ≫ eqToHom (carrier_embedOutputObj Z C Γ).symm
    rw [Limits.prod.map_snd, Limits.prod.map_snd_assoc, Category.comp_id,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  map_comp {Γ Δ Θ} f g := by
    refine Quotient.inductionOn₂ f g fun b₁ b₂ ↦ ArchHom.sound ?_
    refine ⟨Iso.refl (b₂.param ⨯ b₁.param), ?_⟩
    have hstep :
        Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (𝟙 (carrier (embedOutputObj Γ))) ≫
            (Limits.prod.associator b₂.param b₁.param (carrier (embedOutputObj Γ))).hom ≫
            Limits.prod.map (𝟙 b₂.param)
              (Limits.prod.map (𝟙 b₁.param) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
                b₁.hom ≫ eqToHom (carrier_embedOutputObj Z C Δ).symm) ≫
            Limits.prod.map (𝟙 b₂.param) (eqToHom (carrier_embedOutputObj Z C Δ)) =
          Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
            (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
            Limits.prod.map (𝟙 b₂.param) b₁.hom := by
      apply Limits.prod.hom_ext
      · simp
      · have hcomp :
            Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (𝟙 (carrier (embedOutputObj Γ))) ≫
                (Limits.prod.associator b₂.param b₁.param (carrier (embedOutputObj Γ))).hom ≫
                Limits.prod.snd ≫
                Limits.prod.map (𝟙 b₁.param) (eqToHom (carrier_embedOutputObj Z C Γ)) =
              Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
                (Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
                Limits.prod.snd := by
          apply Limits.prod.hom_ext <;> simp
        have hcomp' := (reassoc_of% hcomp) b₁.hom
        simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.map_snd_assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact hcomp'
    have hfull := (reassoc_of% hstep) (b₂.hom ≫ eqToHom (carrier_embedOutputObj Z C Θ).symm)
    change Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (𝟙 (carrier (embedOutputObj Γ))) ≫
        (Limits.prod.associator b₂.param b₁.param (carrier (embedOutputObj Γ))).hom ≫
        Limits.prod.map (𝟙 b₂.param)
          (Limits.prod.map (𝟙 b₁.param) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
            b₁.hom ≫ eqToHom (carrier_embedOutputObj Z C Δ).symm) ≫
        Limits.prod.map (𝟙 b₂.param) (eqToHom (carrier_embedOutputObj Z C Δ)) ≫
        b₂.hom ≫ eqToHom (carrier_embedOutputObj Z C Θ).symm =
      Limits.prod.map (𝟙 (b₂.param ⨯ b₁.param)) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
        ((Limits.prod.associator b₂.param b₁.param (carrier Γ)).hom ≫
          Limits.prod.map (𝟙 b₂.param) b₁.hom ≫ b₂.hom) ≫
        eqToHom (carrier_embedOutputObj Z C Θ).symm
    simpa only [Category.assoc] using hfull

@[simp]
theorem embedOutputFunctor_obj (Γ : Arch Z C) :
    (embedOutputFunctor Z C).obj Γ = embedOutputObj Γ := rfl

@[simp]
theorem embedOutputFunctor_obj_oneZone (z : Z) (A : C) :
    (embedOutputFunctor Z C).obj ((oneZoneEmbedding Z C z).obj A) =
      (oneZoneEmbedding (OutputZone Z) C (some z)).obj A := rfl

@[simp]
theorem embedOutputFunctor_obj_unit :
    (embedOutputFunctor Z C).obj (𝟙_ (Arch Z C)) = 𝟙_ (Arch (OutputZone Z) C) := rfl

theorem embedOutputFunctor_obj_oneZone_tensor (z : Z) (A : C) :
    (embedOutputFunctor Z C).obj
        ((oneZoneEmbedding Z C z).obj A ⊗ (oneZoneEmbedding Z C z).obj A) =
      (oneZoneEmbedding (OutputZone Z) C (some z)).obj A ⊗
        (oneZoneEmbedding (OutputZone Z) C (some z)).obj A := rfl

@[simp]
theorem embedOutputFunctor_map_ofCarrierHom {Γ Δ : Arch Z C} (f : carrier Γ ⟶ carrier Δ) :
    (embedOutputFunctor Z C).map (ofCarrierHom f) =
      ofCarrierHom (eqToHom (carrier_embedOutputObj Z C Γ) ≫ f ≫
        eqToHom (carrier_embedOutputObj Z C Δ).symm) := by
  apply ArchHom.sound
  refine ⟨Iso.refl (⊤_ C), ?_⟩
  change Limits.prod.map (𝟙 (⊤_ C)) (𝟙 (carrier (embedOutputObj Γ))) ≫
      (Limits.prod.snd ≫ eqToHom (carrier_embedOutputObj Z C Γ) ≫ f ≫
        eqToHom (carrier_embedOutputObj Z C Δ).symm) =
    Limits.prod.map (𝟙 (⊤_ C)) (eqToHom (carrier_embedOutputObj Z C Γ)) ≫
      (Limits.prod.snd ≫ f) ≫ eqToHom (carrier_embedOutputObj Z C Δ).symm
  rw [Limits.prod.map_snd_assoc, Category.id_comp, Category.assoc, Limits.prod.map_snd_assoc]

end OutputFunctor

/-! ### Formula and context interpretation (`def:formula-semantics`, `def:semantic-interface`) -/

section Semantics

variable {Z : Type uZ} {At : Type uA} {C : Type uC} [Category.{vC} C] [HasFiniteProducts C]

/-- Recursive interpretation `⟦A⟧ ∈ Ob(C)` of a tensorial formula under an atomic assignment
`ρ : At → C` (`def:formula-semantics`). -/
@[expose]
noncomputable def evalFormula (ρ : At → C) : TensorFormula At → C
  | .atom p => ρ p
  | .unit => ⊤_ C
  | .tensor A B => evalFormula ρ A ⨯ evalFormula ρ B

/-- Interpretation `⟦Γ⟧ ∈ Ob(Arch Ẑ)` of an ordered list representative `Γ` of a zone context
(`def:formula-semantics`). -/
@[expose]
noncomputable def evalCtx (ρ : At → C) (Γ : List (Z × TensorFormula At)) :
    Arch (OutputZone Z) C :=
  ⟨Γ.map fun p ↦ (some p.1, evalFormula ρ p.2)⟩

/-- Output object `Out(A) := J_o(⟦A⟧)` in `Arch (OutputZone Z) C` (`def:formula-semantics`). -/
@[expose]
noncomputable def outObj (ρ : At → C) (A : TensorFormula At) : Arch (OutputZone Z) C :=
  (oneZoneEmbedding (OutputZone Z) C none).obj (evalFormula ρ A)

@[simp]
theorem evalCtx_nil (ρ : At → C) : evalCtx (Z := Z) ρ [] = 𝟙_ (Arch (OutputZone Z) C) := rfl

theorem evalCtx_singleton (ρ : At → C) (z : Z) (A : TensorFormula At) :
    evalCtx ρ [(z, A)] = (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A) := rfl

@[simp]
theorem evalCtx_append (ρ : At → C) (Γ Δ : List (Z × TensorFormula At)) :
    evalCtx ρ (Γ ++ Δ) = evalCtx ρ Γ ⊗ evalCtx ρ Δ := by
  ext
  simp [evalCtx]

@[simp]
theorem evalCtx_cons (ρ : At → C) (z : Z) (A : TensorFormula At)
    (Γ : List (Z × TensorFormula At)) :
    evalCtx ρ ((z, A) :: Γ) =
      (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A) ⊗ evalCtx ρ Γ := rfl

/-- (1) Readout block `r_{z,A} : J_z(⟦A⟧) ⟶ Out(A)` (`def:semantic-interface`). -/
@[expose] noncomputable def readoutBlock (ρ : At → C) (z : Z) (A : TensorFormula At) :
    (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A) ⟶ outObj ρ A :=
  ofCarrierHom (𝟙 (evalFormula ρ A))

/-- (2) Input block `ι_{z,A} : Out(A) ⟶ J_z(⟦A⟧)` (`def:semantic-interface`). -/
@[expose] noncomputable def inputBlock (ρ : At → C) (z : Z) (A : TensorFormula At) :
    outObj ρ A ⟶ (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A) :=
  ofCarrierHom (𝟙 (evalFormula ρ A))

/-- (3) Tensor output block `τ_{A,B} : Out(A) ⊗ Out(B) ⟶ Out(A ⊗ B)`
(`def:semantic-interface`). -/
@[expose] noncomputable def tensorOutBlock (ρ : At → C) (A B : TensorFormula At) :
    outObj (Z := Z) ρ A ⊗ outObj (Z := Z) ρ B ⟶ outObj (Z := Z) ρ (.tensor A B) :=
  ofCarrierHom (𝟙 (evalFormula ρ A ⨯ evalFormula ρ B))

/-- (4) Tensor decomposition block `μ_{z,A,B} : J_z(⟦A ⊗ B⟧) ⟶ J_z(⟦A⟧) ⊗ J_z(⟦B⟧)`
(`def:semantic-interface`). -/
@[expose] noncomputable def tensorDecompBlock (ρ : At → C) (z : Z) (A B : TensorFormula At) :
    (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ (.tensor A B)) ⟶
      (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A) ⊗
        (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ B) :=
  ofCarrierHom (𝟙 (evalFormula ρ A ⨯ evalFormula ρ B))

/-- (5) Unit output block `η : ∅ ⟶ Out(I)` (`def:semantic-interface`). -/
@[expose] noncomputable def unitOutBlock (ρ : At → C) :
    𝟙_ (Arch (OutputZone Z) C) ⟶ outObj (Z := Z) ρ .unit :=
  ofCarrierHom (𝟙 (⊤_ C))

/-- (6) Unit discard block `ν_z : J_z(⟦I⟧) ⟶ ∅` (`def:semantic-interface`). -/
@[expose] noncomputable def unitDiscardBlock (ρ : At → C) (z : Z) :
    (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ .unit) ⟶
      𝟙_ (Arch (OutputZone Z) C) :=
  ofCarrierHom (𝟙 (⊤_ C))

/-! ### Licensed diagram class `DiagLic` (`def:licensed-diagrams`, `lem:diag-stability`) -/

/-- Canonical structural morphisms generated by identities, associators, unitors, symmetries,
composition, and tensor product in `Arch (OutputZone Z) C`. -/
inductive StructuralMorph : MorphismProperty (Arch (OutputZone Z) C) where
  | id (X : Arch (OutputZone Z) C) : StructuralMorph (𝟙 X)
  | assocHom (X Y W : Arch (OutputZone Z) C) : StructuralMorph (α_ X Y W).hom
  | assocInv (X Y W : Arch (OutputZone Z) C) : StructuralMorph (α_ X Y W).inv
  | leftUnitorHom (X : Arch (OutputZone Z) C) : StructuralMorph (λ_ X).hom
  | leftUnitorInv (X : Arch (OutputZone Z) C) : StructuralMorph (λ_ X).inv
  | rightUnitorHom (X : Arch (OutputZone Z) C) : StructuralMorph (ρ_ X).hom
  | rightUnitorInv (X : Arch (OutputZone Z) C) : StructuralMorph (ρ_ X).inv
  | braidHom (X Y : Arch (OutputZone Z) C) : StructuralMorph (β_ X Y).hom
  | comp {X Y W : Arch (OutputZone Z) C} {f : X ⟶ Y} {g : Y ⟶ W} :
      StructuralMorph f → StructuralMorph g → StructuralMorph (f ≫ g)
  | tensor {X₁ X₂ Y₁ Y₂ : Arch (OutputZone Z) C} {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂} :
      StructuralMorph f → StructuralMorph g → StructuralMorph (f ⊗ₘ g)

/-- The licensed diagram class `Diag_Lic`: the smallest class of morphisms in
`Arch (OutputZone Z) C` containing all symmetric monoidal structural isomorphisms, all
semantic interface blocks, all discipline coercions, discards, and diagonals, and closed under
composition and tensor product (`def:licensed-diagrams`). -/
inductive DiagLic (Lic : ZoneDiscipline Z C) (ρ : At → C) :
    MorphismProperty (Arch (OutputZone Z) C) where
  | id (X : Arch (OutputZone Z) C) : DiagLic Lic ρ (𝟙 X)
  | assocHom (X Y W : Arch (OutputZone Z) C) : DiagLic Lic ρ (α_ X Y W).hom
  | assocInv (X Y W : Arch (OutputZone Z) C) : DiagLic Lic ρ (α_ X Y W).inv
  | leftUnitorHom (X : Arch (OutputZone Z) C) : DiagLic Lic ρ (λ_ X).hom
  | leftUnitorInv (X : Arch (OutputZone Z) C) : DiagLic Lic ρ (λ_ X).inv
  | rightUnitorHom (X : Arch (OutputZone Z) C) : DiagLic Lic ρ (ρ_ X).hom
  | rightUnitorInv (X : Arch (OutputZone Z) C) : DiagLic Lic ρ (ρ_ X).inv
  | braidHom (X Y : Arch (OutputZone Z) C) : DiagLic Lic ρ (β_ X Y).hom
  | readout (z : Z) (A : TensorFormula At) : DiagLic Lic ρ (readoutBlock ρ z A)
  | input (z : Z) (A : TensorFormula At) : DiagLic Lic ρ (inputBlock ρ z A)
  | tensorOut (A B : TensorFormula At) : DiagLic Lic ρ (tensorOutBlock ρ A B)
  | tensorDecomp (z : Z) (A B : TensorFormula At) : DiagLic Lic ρ (tensorDecompBlock ρ z A B)
  | unitOut : DiagLic Lic ρ (unitOutBlock ρ)
  | unitDiscard (z : Z) : DiagLic Lic ρ (unitDiscardBlock ρ z)
  | coercion {z z' : Z} (h : Lic.preorder.le z z') (X : C) :
      DiagLic Lic ρ ((embedOutputFunctor Z C).map (Lic.coercion h X))
  | discard {z : Z} (hz : z ∈ Lic.W) (X : C) :
      DiagLic Lic ρ ((embedOutputFunctor Z C).map (Lic.discard hz X))
  | diagonal {z : Z} (hz : z ∈ Lic.C) (X : C) :
      DiagLic Lic ρ ((embedOutputFunctor Z C).map (Lic.diagonal hz X))
  | comp {X Y W : Arch (OutputZone Z) C} {f : X ⟶ Y} {g : Y ⟶ W} :
      DiagLic Lic ρ f → DiagLic Lic ρ g → DiagLic Lic ρ (f ≫ g)
  | tensor {X₁ X₂ Y₁ Y₂ : Arch (OutputZone Z) C} {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂} :
      DiagLic Lic ρ f → DiagLic Lic ρ g → DiagLic Lic ρ (f ⊗ₘ g)

/-- Every canonical structural morphism lies in `DiagLic`. -/
theorem StructuralMorph.mem_diagLic {Lic : ZoneDiscipline Z C} {ρ : At → C}
    {X Y : Arch (OutputZone Z) C} {f : X ⟶ Y} (hf : StructuralMorph f) :
    DiagLic Lic ρ f := by
  induction hf with
  | id X => exact .id X
  | assocHom X Y W => exact .assocHom X Y W
  | assocInv X Y W => exact .assocInv X Y W
  | leftUnitorHom X => exact .leftUnitorHom X
  | leftUnitorInv X => exact .leftUnitorInv X
  | rightUnitorHom X => exact .rightUnitorHom X
  | rightUnitorInv X => exact .rightUnitorInv X
  | braidHom X Y => exact .braidHom X Y
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂

/-- Every `eqToHom` equality morphism lies in `DiagLic`. -/
theorem DiagLic.eqToHom_mem {Lic : ZoneDiscipline Z C} {ρ : At → C}
    {X Y : Arch (OutputZone Z) C} (h : X = Y) :
    DiagLic Lic ρ (eqToHom h) := by
  subst h
  exact .id X

/-- Lemma (`lem:diag-stability`): `DiagLic` is closed under precomposition and postcomposition
with canonical structural morphisms (identities, associators, unitors, symmetries, and their
composites). -/
theorem diagLic_comp_structural {Lic : ZoneDiscipline Z C} {ρ : At → C}
    {X Y W U : Arch (OutputZone Z) C}
    {τ : X ⟶ Y} {f : Y ⟶ W} {σ : W ⟶ U}
    (hτ : StructuralMorph τ) (hf : DiagLic Lic ρ f) (hσ : StructuralMorph σ) :
    DiagLic Lic ρ (f ≫ σ) ∧ DiagLic Lic ρ (τ ≫ f) ∧ DiagLic Lic ρ (τ ≫ f ≫ σ) :=
  ⟨.comp hf hσ.mem_diagLic, .comp hτ.mem_diagLic hf,
    .comp hτ.mem_diagLic (.comp hf hσ.mem_diagLic)⟩

/-- Any two ordered representatives of the same multiset zone context (`Γ.Perm Δ`) are linked
by a canonical structural isomorphism in `Arch (OutputZone Z) C` (`rem:context-ordering`). -/
theorem exists_structural_perm_iso (ρ : At → C) {Γ Δ : List (Z × TensorFormula At)}
    (hp : Γ.Perm Δ) :
    ∃ e : evalCtx ρ Γ ≅ evalCtx ρ Δ,
      StructuralMorph e.hom ∧ StructuralMorph e.inv := by
  induction hp with
  | nil =>
    exact ⟨Iso.refl _, .id _, .id _⟩
  | @cons x l₁ l₂ _ ih =>
    rcases x with ⟨z, A⟩
    rcases ih with ⟨e, hhom, hinv⟩
    let X := (oneZoneEmbedding (OutputZone Z) C (some z)).obj (evalFormula ρ A)
    let e' : X ⊗ evalCtx ρ l₁ ≅ X ⊗ evalCtx ρ l₂ :=
      { hom := 𝟙 X ⊗ₘ e.hom
        inv := 𝟙 X ⊗ₘ e.inv
        hom_inv_id := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
            Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id]
        inv_hom_id := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
            Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id] }
    exact ⟨e', .tensor (.id X) hhom, .tensor (.id X) hinv⟩
  | @swap x y l =>
    rcases x with ⟨z₁, A₁⟩
    rcases y with ⟨z₂, A₂⟩
    let X := (oneZoneEmbedding (OutputZone Z) C (some z₁)).obj (evalFormula ρ A₁)
    let Y := (oneZoneEmbedding (OutputZone Z) C (some z₂)).obj (evalFormula ρ A₂)
    let L := evalCtx ρ l
    let e : Y ⊗ (X ⊗ L) ≅ X ⊗ (Y ⊗ L) :=
      (α_ Y X L).symm ≪≫ (β_ Y X ⊗ᵢ Iso.refl L) ≪≫ α_ X Y L
    refine ⟨e, ?_, ?_⟩
    · exact .comp (.assocInv Y X L) (.comp (.tensor (.braidHom Y X) (.id L)) (.assocHom X Y L))
    · have hsym : (β_ Y X).inv = (β_ X Y).hom := by
        apply (cancel_epi (β_ Y X).hom).mp
        rw [Iso.hom_inv_id, SymmetricCategory.symmetry]
      simp only [e, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv,
        hsym]
      exact .comp (.comp (.assocInv X Y L) (.tensor (.braidHom X Y) (.id L))) (.assocHom Y X L)
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, hh₁, hi₁⟩
    rcases ih₂ with ⟨e₂, hh₂, hi₂⟩
    exact ⟨e₁ ≪≫ e₂, .comp hh₁ hh₂, .comp hi₂ hi₁⟩

private lemma exists_perm_of_coe_eq {α : Type*} {l₁ l₂ : List α}
    (h : (l₁ : Multiset α) = (l₂ : Multiset α)) : l₁.Perm l₂ :=
  Quotient.exact h

private lemma exists_list_rep {α : Type*} (s : Multiset α) : ∃ l : List α, (l : Multiset α) = s :=
  Quotient.inductionOn s fun l ↦ ⟨l, rfl⟩

/-! ### Explicit structural-rule step witnesses (`thm:soundness`, "Moreover" clause) -/

/-- Explicit semantic interpretation of a `W_z` weakening step on an ordered context
`Γ₀ ++ [(z, A)]`: it factors directly through the designated discard `Lic.discard` and lies
in `DiagLic` (`thm:soundness`). -/
theorem soundness_weak_step (Lic : ZoneDiscipline Z C) (ρ : At → C)
    {Γ₀ : List (Z × TensorFormula At)} {z : Z} (hz : z ∈ (extractedSignature Lic).W)
    (A B : TensorFormula At) {f₀ : evalCtx ρ Γ₀ ⟶ outObj ρ B} (hf₀ : DiagLic Lic ρ f₀) :
    ∃ hz' : z ∈ Lic.W,
      DiagLic Lic ρ
        (eqToHom (evalCtx_append ρ Γ₀ [(z, A)]) ≫
          (𝟙 (evalCtx ρ Γ₀) ⊗ₘ (embedOutputFunctor Z C).map (Lic.discard hz' (evalFormula ρ A))) ≫
          (ρ_ (evalCtx ρ Γ₀)).hom ≫ f₀) := by
  have hz' : z ∈ Lic.W := (extractedSignature_no_loss Lic z).1.mp hz
  refine ⟨hz', ?_⟩
  exact .comp (.eqToHom_mem _)
    (.comp (.tensor (.id (evalCtx ρ Γ₀)) (.discard hz' (evalFormula ρ A)))
      (.comp (.rightUnitorHom (evalCtx ρ Γ₀)) hf₀))

/-- Explicit semantic interpretation of a `C_z` contraction step on an ordered context
`Γ₀ ++ [(z, A)]`: it factors directly through the designated diagonal `Lic.diagonal` and lies
in `DiagLic` (`thm:soundness`). -/
theorem soundness_contr_step (Lic : ZoneDiscipline Z C) (ρ : At → C)
    {Γ₀ : List (Z × TensorFormula At)} {z : Z} (hz : z ∈ (extractedSignature Lic).C)
    (A B : TensorFormula At)
    {f₀ : evalCtx ρ (Γ₀ ++ [(z, A), (z, A)]) ⟶ outObj ρ B} (hf₀ : DiagLic Lic ρ f₀) :
    ∃ hz' : z ∈ Lic.C,
      DiagLic Lic ρ
        (eqToHom (evalCtx_append ρ Γ₀ [(z, A)]) ≫
          (𝟙 (evalCtx ρ Γ₀) ⊗ₘ
            (embedOutputFunctor Z C).map (Lic.diagonal hz' (evalFormula ρ A))) ≫
          eqToHom (by
            change evalCtx ρ Γ₀ ⊗ (evalCtx ρ [(z, A)] ⊗ evalCtx ρ [(z, A)]) =
              evalCtx ρ (Γ₀ ++ [(z, A), (z, A)])
            rw [evalCtx_append]
            rfl) ≫ f₀) := by
  have hz' : z ∈ Lic.C := (extractedSignature_no_loss Lic z).2.mp hz
  refine ⟨hz', ?_⟩
  exact .comp (.eqToHom_mem _)
    (.comp (.tensor (.id (evalCtx ρ Γ₀)) (.diagonal hz' (evalFormula ρ A)))
      (.comp (.eqToHom_mem _) hf₀))

/-! ### Main soundness theorem (`thm:soundness`) and corollary (`cor:resource-reading`) -/

/-- Theorem (`thm:soundness`, full literal calculus): for every derivation `π : Γ_ms ⊢ A`
in `TZLiteral (extractedSignature Lic)` and every ordered representative `Γ` of `Γ_ms`,
there exists a morphism `⟦π⟧ : ⟦Γ⟧ ⟶ Out(A)` belonging to `DiagLic Lic ρ`. -/
theorem soundness_literal (Lic : ZoneDiscipline Z C) (ρ : At → C)
    {Γ_ms : ZoneContext Z At} {A : TensorFormula At}
    (π : TZLiteral (extractedSignature Lic) Γ_ms A) :
    ∀ (Γ : List (Z × TensorFormula At)), (Γ : ZoneContext Z At) = Γ_ms →
      ∃ f : evalCtx ρ Γ ⟶ outObj ρ A, DiagLic Lic ρ f := by
  induction π with
  | ax z B =>
    intro Γ hΓ
    have hp : Γ.Perm [(z, B)] := exists_perm_of_coe_eq hΓ
    rcases exists_structural_perm_iso ρ hp with ⟨e, hhom, _⟩
    exact ⟨e.hom ≫ readoutBlock ρ z B, .comp hhom.mem_diagLic (.readout z B)⟩
  | unitR =>
    intro Γ hΓ
    have hp : Γ.Perm [] := exists_perm_of_coe_eq hΓ
    rcases exists_structural_perm_iso ρ hp with ⟨e, hhom, _⟩
    exact ⟨e.hom ≫ unitOutBlock ρ, .comp hhom.mem_diagLic .unitOut⟩
  | @tensorR Γ₁ Γ₂ A₁ A₂ _ _ ih₁ ih₂ =>
    intro Γ hΓ
    rcases exists_list_rep Γ₁ with ⟨L₁, hL₁⟩
    rcases exists_list_rep Γ₂ with ⟨L₂, hL₂⟩
    rcases ih₁ L₁ hL₁ with ⟨f₁, hf₁⟩
    rcases ih₂ L₂ hL₂ with ⟨f₂, hf₂⟩
    have hcoe : (Γ : ZoneContext Z At) = ((L₁ ++ L₂ : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₁, ← hL₂, Multiset.coe_add]
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    have hcore : DiagLic Lic ρ ((f₁ ⊗ₘ f₂) ≫ tensorOutBlock ρ A₁ A₂) :=
      .comp (.tensor hf₁ hf₂) (.tensorOut A₁ A₂)
    have hrew : evalCtx ρ (L₁ ++ L₂) = evalCtx ρ L₁ ⊗ evalCtx ρ L₂ := evalCtx_append ρ L₁ L₂
    exact ⟨e.hom ≫ eqToHom hrew ≫ (f₁ ⊗ₘ f₂) ≫ tensorOutBlock ρ A₁ A₂,
      .comp hhom.mem_diagLic (.comp (.eqToHom_mem hrew) hcore)⟩
  | @tensorL Γ₀ z A₁ A₂ B _ ih =>
    intro Γ hΓ
    rcases exists_list_rep Γ₀ with ⟨L₀, hL₀⟩
    rcases ih ((z, A₁) :: (z, A₂) :: L₀) (by rw [← hL₀]; rfl) with ⟨f₀, hf₀⟩
    have hcoe :
        (Γ : ZoneContext Z At) = (((z, .tensor A₁ A₂) :: L₀ : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₀]
      rfl
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    let step : evalCtx ρ ((z, .tensor A₁ A₂) :: L₀) ⟶ evalCtx ρ ((z, A₁) :: (z, A₂) :: L₀) :=
      (tensorDecompBlock ρ z A₁ A₂ ⊗ₘ 𝟙 (evalCtx ρ L₀)) ≫ (α_ _ _ _).hom
    have hstep : DiagLic Lic ρ step :=
      .comp (.tensor (.tensorDecomp z A₁ A₂) (.id _)) (.assocHom _ _ _)
    exact ⟨e.hom ≫ step ≫ f₀, .comp hhom.mem_diagLic (.comp hstep hf₀)⟩
  | @unitL Γ₀ z B _ ih =>
    intro Γ hΓ
    rcases exists_list_rep Γ₀ with ⟨L₀, hL₀⟩
    rcases ih L₀ hL₀ with ⟨f₀, hf₀⟩
    have hcoe : (Γ : ZoneContext Z At) = (((z, .unit) :: L₀ : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₀]
      rfl
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    let step : evalCtx ρ ((z, .unit) :: L₀) ⟶ evalCtx ρ L₀ :=
      (unitDiscardBlock ρ z ⊗ₘ 𝟙 (evalCtx ρ L₀)) ≫ (λ_ (evalCtx ρ L₀)).hom
    have hstep : DiagLic Lic ρ step :=
      .comp (.tensor (.unitDiscard z) (.id _)) (.leftUnitorHom _)
    exact ⟨e.hom ≫ step ≫ f₀, .comp hhom.mem_diagLic (.comp hstep hf₀)⟩
  | @cut Γ₁ Γ₂ z A₁ B _ _ ih₁ ih₂ =>
    intro Γ hΓ
    rcases exists_list_rep Γ₁ with ⟨L₁, hL₁⟩
    rcases exists_list_rep Γ₂ with ⟨L₂, hL₂⟩
    rcases ih₁ L₁ hL₁ with ⟨f₁, hf₁⟩
    rcases ih₂ ((z, A₁) :: L₂) (by rw [← hL₂]; rfl) with ⟨f₂, hf₂⟩
    have hcoe : (Γ : ZoneContext Z At) = ((L₁ ++ L₂ : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₁, ← hL₂, Multiset.coe_add]
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    have hrew : evalCtx ρ (L₁ ++ L₂) = evalCtx ρ L₁ ⊗ evalCtx ρ L₂ := evalCtx_append ρ L₁ L₂
    let h : evalCtx ρ L₁ ⊗ evalCtx ρ L₂ ⟶ evalCtx ρ ((z, A₁) :: L₂) :=
      (f₁ ⊗ₘ 𝟙 (evalCtx ρ L₂)) ≫ (inputBlock ρ z A₁ ⊗ₘ 𝟙 (evalCtx ρ L₂))
    have hh : DiagLic Lic ρ h :=
      .comp (.tensor hf₁ (.id _)) (.tensor (.input z A₁) (.id _))
    exact ⟨e.hom ≫ eqToHom hrew ≫ h ≫ f₂,
      .comp hhom.mem_diagLic (.comp (.eqToHom_mem hrew) (.comp hh hf₂))⟩
  | @weak Γ₀ z hz A₁ B _ ih =>
    intro Γ hΓ
    rcases exists_list_rep Γ₀ with ⟨L₀, hL₀⟩
    rcases ih L₀ hL₀ with ⟨f₀, hf₀⟩
    rcases soundness_weak_step Lic ρ hz A₁ B hf₀ with ⟨hz', hstep⟩
    have hcoe : (Γ : ZoneContext Z At) = ((L₀ ++ [(z, A₁)] : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₀, ← Multiset.coe_add]
      simpa using Multiset.add_comm {(z, A₁)} (L₀ : ZoneContext Z At)
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    exact ⟨e.hom ≫ _, .comp hhom.mem_diagLic hstep⟩
  | @contr Γ₀ z hz A₁ B _ ih =>
    intro Γ hΓ
    rcases exists_list_rep Γ₀ with ⟨L₀, hL₀⟩
    have hprem_eq : ((L₀ ++ [(z, A₁), (z, A₁)] : List _) : ZoneContext Z At) =
        (z, A₁) ::ₘ (z, A₁) ::ₘ Γ₀ := by
      rw [← hL₀]
      exact Quotient.sound List.perm_append_comm
    rcases ih (L₀ ++ [(z, A₁), (z, A₁)]) hprem_eq with ⟨f₀, hf₀⟩
    rcases soundness_contr_step Lic ρ hz A₁ B hf₀ with ⟨hz', hstep⟩
    have hcoe : (Γ : ZoneContext Z At) = ((L₀ ++ [(z, A₁)] : List _) : ZoneContext Z At) := by
      rw [hΓ, ← hL₀, ← Multiset.coe_add]
      simpa using Multiset.add_comm {(z, A₁)} (L₀ : ZoneContext Z At)
    rcases exists_structural_perm_iso ρ (exists_perm_of_coe_eq hcoe) with ⟨e, hhom, _⟩
    exact ⟨e.hom ≫ _, .comp hhom.mem_diagLic hstep⟩

/-- Theorem (`thm:soundness`, preorder-guarded calculus `TZ`): every derivation
`π : Γ_ms ⊢ A` in `TZ (extractedSignature Lic)` is sound in `DiagLic Lic ρ` for every ordered
representative `Γ` of `Γ_ms`. -/
theorem soundness (Lic : ZoneDiscipline Z C) (ρ : At → C)
    {Γ_ms : ZoneContext Z At} {A : TensorFormula At}
    (π : TZ (extractedSignature Lic) Γ_ms A)
    (Γ : List (Z × TensorFormula At)) (hΓ : (Γ : ZoneContext Z At) = Γ_ms) :
    ∃ f : evalCtx ρ Γ ⟶ outObj ρ A, DiagLic Lic ρ f :=
  soundness_literal Lic ρ π.toLiteral Γ hΓ

/-- Theorem (`thm:soundness`, permission-guarded calculus `TZPerm`): every derivation
`π : Γ_ms ⊢ A` in `TZPerm (extractedSignature Lic)` is sound in `DiagLic Lic ρ`. -/
theorem soundness_perm (Lic : ZoneDiscipline Z C) (ρ : At → C)
    {Γ_ms : ZoneContext Z At} {A : TensorFormula At}
    (π : TZPerm (extractedSignature Lic) Γ_ms A)
    (Γ : List (Z × TensorFormula At)) (hΓ : (Γ : ZoneContext Z At) = Γ_ms) :
    ∃ f : evalCtx ρ Γ ⟶ outObj ρ A, DiagLic Lic ρ f :=
  soundness_literal Lic ρ π.toLiteral Γ hΓ

/-- Corollary (`cor:resource-reading`): the extracted proof theory is sound in `DiagLic` and
its weakening and contraction zones coincide exactly with the zones in which `Lic` supplies
licensed discard and diagonal families. -/
theorem resource_reading (Lic : ZoneDiscipline Z C) (ρ : At → C) :
    (∀ {Γ_ms : ZoneContext Z At} {A : TensorFormula At},
      TZ (extractedSignature Lic) Γ_ms A →
      ∀ (Γ : List (Z × TensorFormula At)), (Γ : ZoneContext Z At) = Γ_ms →
        ∃ f : evalCtx ρ Γ ⟶ outObj ρ A, DiagLic Lic ρ f) ∧
    (∀ z : Z, (z ∈ (extractedSignature Lic).W ↔ z ∈ Lic.W) ∧
      (z ∈ (extractedSignature Lic).C ↔ z ∈ Lic.C)) :=
  ⟨fun π Γ hΓ ↦ soundness Lic ρ π Γ hΓ, extractedSignature_no_loss Lic⟩

end Semantics

end Papers.arxiv_2603_28946
