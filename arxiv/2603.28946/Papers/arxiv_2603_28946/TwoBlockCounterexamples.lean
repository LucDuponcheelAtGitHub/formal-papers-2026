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

public import Papers.arxiv_2603_28946.Examples

import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Counterexamples for the Two-Block Neural Example (`exa:two-block-neural`)

This module records explicit counterexamples clarifying the scope of `exa:two-block-neural` in
Carlos Ramírez Ovalle, *From Categorized Neural Architectures to Subexponential Proof Theory*
(`arXiv:2603.28946`):

* Nonzero affine biases (`twoBlock_bias_not_linear`) and nonlinear componentwise activations such as
  ReLU (`twoBlock_relu_not_linear`) prevent general neural blocks from being morphisms in
  `FinVect_ℝ` (`FGModuleCat ℝ`), requiring either `Type 0` as ambient category or restriction to
  linear layers (`σ = τ = id`, `b = c = 0`).
* Individual computational blocks (`neuralBlockF_not_mem_diagLic`, `neuralBlockG_not_mem_diagLic`)
  and composites—both in `Type 0` (`twoBlockComposite_not_mem_diagLic`) and even in the purely
  linear `FGModuleCat ℝ` specialization (`linearTwoBlockFinVectComposite_not_mem_diagLic`)—need not
  belong to `DiagLic`, whereas the persistent-memory duplication wiring `twoBlockWiring` /
  `linearTwoBlockWiring` does.

## Main results

* `Papers.arxiv_2603_28946.twoBlock_bias_not_linear`: nonzero bias prevents `ℝ`-linearity.
* `Papers.arxiv_2603_28946.twoBlock_relu_not_linear`: ReLU activation prevents `ℝ`-linearity.
* `Papers.arxiv_2603_28946.neuralBlockF_not_mem_diagLic`,
  `Papers.arxiv_2603_28946.neuralBlockG_not_mem_diagLic`, and
  `Papers.arxiv_2603_28946.twoBlockComposite_not_mem_diagLic`: affine neural blocks and composites
  over `Type 0` fail membership in `DiagLic`.
* `Papers.arxiv_2603_28946.linearTwoBlockFinVectComposite_not_mem_diagLic`: even linear neural
  composites over `FGModuleCat ℝ` fail membership in `DiagLic`.
-/

public section

universe uZ uA uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

private lemma arch_associator_inv_eq' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X Y W : Arch Z C) :
    (α_ X Y W).inv = ofCarrierHom (carrierAssocIso X Y W).inv := by
  calc (α_ X Y W).inv
      = (ofCarrierHom (carrierAssocIso X Y W).inv ≫ (α_ X Y W).hom) ≫ (α_ X Y W).inv := by
          rw [arch_associator_hom, ← ofCarrierHom_comp, Iso.inv_hom_id, ofCarrierHom_id,
            Category.id_comp]
    _ = ofCarrierHom (carrierAssocIso X Y W).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma arch_leftUnitor_inv_eq' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X : Arch Z C) :
    (λ_ X).inv = ofCarrierHom (carrierLeftUnitorIso X).inv := by
  calc (λ_ X).inv
      = (ofCarrierHom (carrierLeftUnitorIso X).inv ≫ (λ_ X).hom) ≫ (λ_ X).inv := by
          rw [arch_leftUnitor_hom, ← ofCarrierHom_comp, Iso.inv_hom_id, ofCarrierHom_id,
            Category.id_comp]
    _ = ofCarrierHom (carrierLeftUnitorIso X).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma arch_rightUnitor_inv_eq' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X : Arch Z C) :
    (ρ_ X).inv = ofCarrierHom (carrierRightUnitorIso X).inv := by
  calc (ρ_ X).inv
      = (ofCarrierHom (carrierRightUnitorIso X).inv ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by
          rw [arch_rightUnitor_hom, ← ofCarrierHom_comp, Iso.inv_hom_id, ofCarrierHom_id,
            Category.id_comp]
    _ = ofCarrierHom (carrierRightUnitorIso X).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma carrierBraidIso_hom_fst' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X Y : Arch Z C) :
    (carrierBraidIso X Y).hom ≫ (ctxCarrierTensorIso Y.ctx X.ctx).hom ≫ Limits.prod.fst =
      (ctxCarrierTensorIso X.ctx Y.ctx).hom ≫ Limits.prod.snd := by
  change ((carrierTensorIso X Y).hom ≫ (Limits.prod.braiding (carrier X) (carrier Y)).hom ≫
    (carrierTensorIso Y X).inv) ≫ (carrierTensorIso Y X).hom ≫ Limits.prod.fst = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Limits.prod.braiding_hom,
    Limits.prod.lift_fst]
  rfl

private lemma carrierBraidIso_hom_snd' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C] (X Y : Arch Z C) :
    (carrierBraidIso X Y).hom ≫ (ctxCarrierTensorIso Y.ctx X.ctx).hom ≫ Limits.prod.snd =
      (ctxCarrierTensorIso X.ctx Y.ctx).hom ≫ Limits.prod.fst := by
  change ((carrierTensorIso X Y).hom ≫ (Limits.prod.braiding (carrier X) (carrier Y)).hom ≫
    (carrierTensorIso Y X).inv) ≫ (carrierTensorIso Y X).hom ≫ Limits.prod.snd = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Limits.prod.braiding_hom,
    Limits.prod.lift_snd]
  rfl

private lemma ctxCarrierProj_congr' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    {Γ : List (Z × C)} {i j : Fin Γ.length} (h : i = j) :
    ctxCarrierProj Γ i =
      ctxCarrierProj Γ j ≫
        eqToHom (congrArg (fun idx : Fin Γ.length ↦ (Γ[idx.1]'idx.2).2) h.symm) := by
  subst h
  simp

private lemma ofCarrierHom_injective' {Z : Type uZ} {C : Type uC}
    [Category.{vC} C] [HasFiniteProducts C]
    {Γ Δ : Arch Z C} {f g : carrier Γ ⟶ carrier Δ}
    (h : ofCarrierHom f = ofCarrierHom g) : f = g := by
  rcases Quotient.exact h with ⟨u, hu⟩
  have hu_eq : u.hom = 𝟙 (⊤_ C) := terminal.hom_ext _ _
  rw [hu_eq, Limits.prod.map_id_id, Category.id_comp] at hu
  have hsec : Limits.prod.lift (terminal.from (carrier Γ)) (𝟙 (carrier Γ)) ≫ Limits.prod.snd =
      𝟙 (carrier Γ) := Limits.prod.lift_snd _ _
  have hu' := congrArg (Limits.prod.lift (terminal.from (carrier Γ)) (𝟙 (carrier Γ)) ≫ ·) hu
  simpa [Category.assoc, Limits.prod.lift_snd_assoc, hsec] using hu'.symm

section TwoBlockCounterexamples

/-- Counterexample (nonzero bias): when `b ≠ 0`, the affine neural map
`f(m, r, x) = σ(W_M m + W_R r + W_X x + b)` does not map `0` to `0`, hence cannot be an
`ℝ`-linear map (morphism in `FinVect_ℝ` / `FGModuleCat ℝ`) (`exa:two-block-neural`). -/
theorem twoBlock_bias_not_linear :
    let N : TwoBlockNeuralData 1 1 1 1 1 :=
      { wM := 0
        wR := 0
        wX := 0
        b := fun _ ↦ 1
        σ := id
        vH := 0
        vM := 0
        c := 0
        τ := id }
    ¬ ∃ L : ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin 1 → ℝ),
        ∀ mVec rVec xVec,
          L (mVec, rVec, xVec) =
            fun i ↦ N.σ ((N.wM mVec + N.wR rVec + N.wX xVec + N.b) i) := by
  intro N ⟨L, hL⟩
  have h0 := hL 0 0 0
  have hzero : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) = 0 := rfl
  rw [hzero, L.map_zero] at h0
  have hval := congrFun h0 0
  simp [N] at hval

/-- Counterexample (nonlinear activation): even with `b = 0`, for a nonlinear componentwise
activation such as ReLU `σ(t) = max t 0`, the map `f(m, r, x) = σ(W_M m + W_R r + W_X x + b)`
is not `ℝ`-linear, hence cannot be a morphism in `FinVect_ℝ` / `FGModuleCat ℝ`
(`exa:two-block-neural`). -/
theorem twoBlock_relu_not_linear :
    let N : TwoBlockNeuralData 1 1 1 1 1 :=
      { wM := 0
        wR := 0
        wX := LinearMap.id
        b := 0
        σ := fun t ↦ max t 0
        vH := 0
        vM := 0
        c := 0
        τ := id }
    ¬ ∃ L : ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin 1 → ℝ),
        ∀ mVec rVec xVec,
          L (mVec, rVec, xVec) =
            fun i ↦ N.σ ((N.wM mVec + N.wR rVec + N.wX xVec + N.b) i) := by
  intro N ⟨L, hL⟩
  let e : Fin 1 → ℝ := fun _ ↦ 1
  have hpos := hL 0 0 e
  have hneg := hL 0 0 (-e)
  have hlin : L (0, 0, -e) = - L (0, 0, e) := by
    have hsmul : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ), -e) =
        (-1 : ℝ) • ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ), e) := by
      ext <;> simp
    rw [hsmul, L.map_smul, neg_one_smul]
  rw [hpos, hneg] at hlin
  have hval := congrFun hlin 0
  simp [N, e] at hval

private def AllZeroAtFin1 (Γ : List (OutputZone ThreeZone × Type 0)) (u : ctxCarrier Γ) :
    Prop :=
  ∀ i : Fin Γ.length, ∀ h : (Γ[i.1]'i.2).2 = (Fin 1 → ℝ),
    eqToHom h (ctxCarrierProj Γ i u) = (0 : Fin 1 → ℝ)

private def PreservesAllZero {Γ Δ : Arch (OutputZone ThreeZone) (Type 0)} (f : Γ ⟶ Δ) :
    Prop :=
  ∃ g : carrier Γ ⟶ carrier Δ,
    f = ofCarrierHom g ∧ ∀ x : carrier Γ, AllZeroAtFin1 Γ.ctx x → AllZeroAtFin1 Δ.ctx (g x)

private lemma subsingleton_evalFormula_type {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a)) : ∀ A : TensorFormula At, Subsingleton (evalFormula ρ A)
  | .atom a => hρ a
  | .unit => ⟨fun x y ↦ congrFun (congrArg (fun (φ : PUnit ⟶ ⊤_ (Type 0)) ↦ (φ : PUnit → _))
      (terminal.hom_ext (TypeCat.ofHom fun _ ↦ x) (TypeCat.ofHom fun _ ↦ y))) PUnit.unit⟩
  | .tensor A B => by
    have hA : Subsingleton (evalFormula ρ A) := subsingleton_evalFormula_type ρ hρ A
    have hB : Subsingleton (evalFormula ρ B) := subsingleton_evalFormula_type ρ hρ B
    refine ⟨fun x y ↦ ?_⟩
    let π₁ : evalFormula ρ A ⨯ evalFormula ρ B ⟶ evalFormula ρ A := Limits.prod.fst
    let π₂ : evalFormula ρ A ⨯ evalFormula ρ B ⟶ evalFormula ρ B := Limits.prod.snd
    have hf : π₁ x = π₁ y := @Subsingleton.elim _ hA _ _
    have hs : π₂ x = π₂ y := @Subsingleton.elim _ hB _ _
    have hp := Limits.prod.hom_ext
      (f := TypeCat.ofHom fun _ : PUnit ↦ x) (g := TypeCat.ofHom fun _ : PUnit ↦ y)
      (by ext _; exact hf) (by ext _; exact hs)
    exact congrFun (congrArg (fun (φ : PUnit ⟶ _) ↦ (φ : PUnit → _)) hp) PUnit.unit

private lemma allZero_of_subsingleton_entries
    (Γ : List (OutputZone ThreeZone × Type 0))
    (hsub : ∀ x ∈ Γ, Subsingleton x.2) (u : ctxCarrier Γ) :
    AllZeroAtFin1 Γ u := by
  intro i h
  have hfin : Subsingleton (Fin 1 → ℝ) := h ▸ (hsub _ (List.getElem_mem i.2))
  have hbad := congrFun (@Subsingleton.elim _ hfin (0 : Fin 1 → ℝ) (fun _ ↦ 1)) 0
  simp at hbad

private lemma allZero_eqToHom {Γ₁ Γ₂ : List (OutputZone ThreeZone × Type 0)}
    (h : Γ₁ = Γ₂) {u : ctxCarrier Γ₁} (hu : AllZeroAtFin1 Γ₁ u) :
    AllZeroAtFin1 Γ₂ (eqToHom (congrArg ctxCarrier h) u) := by
  subst h
  simpa using hu

private lemma allZero_append_iff (Γ Δ : List (OutputZone ThreeZone × Type 0))
    (u : ctxCarrier (Γ ++ Δ)) :
    AllZeroAtFin1 (Γ ++ Δ) u ↔
      AllZeroAtFin1 Γ
          ((Limits.prod.fst : ctxCarrier Γ ⨯ ctxCarrier Δ ⟶ ctxCarrier Γ)
            ((ctxCarrierTensorIso Γ Δ).hom u)) ∧
        AllZeroAtFin1 Δ
          ((Limits.prod.snd : ctxCarrier Γ ⨯ ctxCarrier Δ ⟶ ctxCarrier Δ)
            ((ctxCarrierTensorIso Γ Δ).hom u)) := by
  constructor
  · intro hu
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hi_app : ((Γ ++ Δ)[i.1]'(by simp only [List.length_append]; omega)).2 =
          (Fin 1 → ℝ) := by
        simpa [List.getElem_append_left i.2] using hi
      have hmor :
          (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.fst ≫ ctxCarrierProj Γ i ≫ eqToHom hi =
            ctxCarrierProj (Γ ++ Δ) ⟨i.1, by simp only [List.length_append]; omega⟩ ≫
              eqToHom hi_app := by
        rw [ctxCarrierTensorIso_hom_fst_proj_assoc, eqToHom_trans]
      have hap := congrArg (fun (φ : ctxCarrier (Γ ++ Δ) ⟶ (Fin 1 → ℝ)) ↦ φ u) hmor
      exact hap.trans (hu ⟨i.1, by simp only [List.length_append]; omega⟩ hi_app)
    · have hj_app : ((Γ ++ Δ)[Γ.length + j.1]'(by simp)).2 = (Fin 1 → ℝ) := by
        simpa using hj
      have hmor :
          (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.snd ≫ ctxCarrierProj Δ j ≫ eqToHom hj =
            ctxCarrierProj (Γ ++ Δ) ⟨Γ.length + j.1, by simp⟩ ≫ eqToHom hj_app := by
        rw [ctxCarrierTensorIso_hom_snd_proj_assoc, eqToHom_trans]
      have hap := congrArg (fun (φ : ctxCarrier (Γ ++ Δ) ⟶ (Fin 1 → ℝ)) ↦ φ u) hmor
      exact hap.trans (hu ⟨Γ.length + j.1, by simp⟩ hj_app)
  · rintro ⟨hΓ, hΔ⟩ k hk
    by_cases hlt : k.1 < Γ.length
    · have hΓ_ty : (Γ[k.1]'hlt).2 = (Fin 1 → ℝ) := by
        simpa [List.getElem_append_left hlt] using hk
      have hk_eq : k = ⟨k.1, Nat.lt_of_lt_of_le hlt (by simp)⟩ := Fin.ext rfl
      have hmor :
          ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk =
            (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.fst ≫
              ctxCarrierProj Γ ⟨k.1, hlt⟩ ≫ eqToHom hΓ_ty := by
        calc ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk
            = (ctxCarrierTensorIso Γ Δ).hom ≫ (ctxCarrierTensorIso Γ Δ).inv ≫
                ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk := by
                rw [Iso.hom_inv_id_assoc]
          _ = (ctxCarrierTensorIso Γ Δ).hom ≫ (ctxCarrierTensorIso Γ Δ).inv ≫
                ctxCarrierProj (Γ ++ Δ) ⟨k.1, by simp [Nat.lt_add_right, hlt]⟩ ≫
                eqToHom (by simpa [List.getElem_append_left hlt] using hk) := by
                cases hk_eq; rfl
          _ = (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.fst ≫
                ctxCarrierProj Γ ⟨k.1, hlt⟩ ≫ eqToHom hΓ_ty := by
                rw [ctxCarrierTensorIso_inv_proj_left_assoc Γ Δ ⟨k.1, hlt⟩, eqToHom_trans]
      have hap := congrArg (fun (φ : ctxCarrier (Γ ++ Δ) ⟶ (Fin 1 → ℝ)) ↦ φ u) hmor
      exact hap.trans (hΓ ⟨k.1, hlt⟩ hΓ_ty)
    · have hj : k.1 - Γ.length < Δ.length := by
        have hk' := k.2
        simp only [List.length_append] at hk'
        omega
      let k' : Fin (Γ ++ Δ).length :=
        ⟨Γ.length + (k.1 - Γ.length), by
          have hk' := k.2; simp only [List.length_append] at hk'; omega⟩
      have hidx : k = k' := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      have hΔ_ty : (Δ[k.1 - Γ.length]'hj).2 = (Fin 1 → ℝ) := by
        have hlen := List.getElem_append_right (Nat.le_of_not_lt hlt) (h₂ := k.2)
        simpa [← hlen] using hk
      have hmor :
          ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk =
            (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.snd ≫
              ctxCarrierProj Δ ⟨k.1 - Γ.length, hj⟩ ≫ eqToHom hΔ_ty := by
        calc ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk
            = (ctxCarrierTensorIso Γ Δ).hom ≫ (ctxCarrierTensorIso Γ Δ).inv ≫
                ctxCarrierProj (Γ ++ Δ) k ≫ eqToHom hk := by
                rw [Iso.hom_inv_id_assoc]
          _ = (ctxCarrierTensorIso Γ Δ).hom ≫ (ctxCarrierTensorIso Γ Δ).inv ≫
                ctxCarrierProj (Γ ++ Δ) k' ≫
                eqToHom ((congrArg (fun idx : Fin (Γ ++ Δ).length ↦
                  ((Γ ++ Δ)[idx.1]'idx.2).2) hidx.symm).trans hk) := by
                rw [ctxCarrierProj_congr' hidx, Category.assoc, eqToHom_trans]
          _ = (ctxCarrierTensorIso Γ Δ).hom ≫ Limits.prod.snd ≫
                ctxCarrierProj Δ ⟨k.1 - Γ.length, hj⟩ ≫ eqToHom hΔ_ty := by
                rw [ctxCarrierTensorIso_inv_proj_right_assoc Γ Δ ⟨k.1 - Γ.length, hj⟩,
                  eqToHom_trans]
      have hap := congrArg (fun (φ : ctxCarrier (Γ ++ Δ) ⟶ (Fin 1 → ℝ)) ↦ φ u) hmor
      exact hap.trans (hΔ ⟨k.1 - Γ.length, hj⟩ hΔ_ty)

private lemma preservesAllZero_tensor
    {X₁ X₂ Y₁ Y₂ : Arch (OutputZone ThreeZone) (Type 0)}
    {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂}
    (ih₁ : PreservesAllZero f) (ih₂ : PreservesAllZero g) :
    PreservesAllZero (f ⊗ₘ g) := by
  rcases ih₁ with ⟨g₁, rfl, hg₁⟩
  rcases ih₂ with ⟨g₂, rfl, hg₂⟩
  refine ⟨(carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv,
    (arch_tensorHom (ofCarrierHom g₁) (ofCarrierHom g₂)).trans
      (archTensorHom_ofCarrierHom g₁ g₂), fun x hx ↦ ?_⟩
  change AllZeroAtFin1 (X₁.ctx ++ Y₁.ctx) x at hx
  change AllZeroAtFin1 (X₂.ctx ++ Y₂.ctx)
    (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) x)
  rw [allZero_append_iff] at hx ⊢
  rcases hx with ⟨hx₁, hx₂⟩
  have h1 :
      ((Limits.prod.fst : carrier X₂ ⨯ carrier Y₂ ⟶ carrier X₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom
          (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
            (carrierTensorIso X₂ Y₂).inv) x))) =
      g₁ ((Limits.prod.fst : carrier X₁ ⨯ carrier Y₁ ⟶ carrier X₁)
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom x)) := by
    have hm :
        ((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) ≫
          (ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom ≫ Limits.prod.fst =
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom ≫ Limits.prod.fst) ≫ g₁ := by
      change (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
        (carrierTensorIso X₂ Y₂).inv ≫ (carrierTensorIso X₂ Y₂).hom ≫ Limits.prod.fst =
        (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.fst ≫ g₁
      rw [Iso.inv_hom_id_assoc, Limits.prod.map_fst]
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun (φ : carrier (X₁.append Y₁) ⟶ carrier X₂) ↦ φ x) hm
  have h2 :
      ((Limits.prod.snd : carrier X₂ ⨯ carrier Y₂ ⟶ carrier Y₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom
          (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
            (carrierTensorIso X₂ Y₂).inv) x))) =
      g₂ ((Limits.prod.snd : carrier X₁ ⨯ carrier Y₁ ⟶ carrier Y₁)
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom x)) := by
    have hm :
        ((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) ≫
          (ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom ≫ Limits.prod.snd =
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom ≫ Limits.prod.snd) ≫ g₂ := by
      change (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
        (carrierTensorIso X₂ Y₂).inv ≫ (carrierTensorIso X₂ Y₂).hom ≫ Limits.prod.snd =
        (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.snd ≫ g₂
      rw [Iso.inv_hom_id_assoc, Limits.prod.map_snd]
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun (φ : carrier (X₁.append Y₁) ⟶ carrier Y₂) ↦ φ x) hm
  change AllZeroAtFin1 X₂.ctx
      ((Limits.prod.fst : carrier X₂ ⨯ carrier Y₂ ⟶ carrier X₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom _)) ∧
    AllZeroAtFin1 Y₂.ctx
      ((Limits.prod.snd : carrier X₂ ⨯ carrier Y₂ ⟶ carrier Y₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom _))
  rw [h1, h2]
  exact ⟨hg₁ _ hx₁, hg₂ _ hx₂⟩

private lemma threeZoneDiscipline_embedCoercion_eq (C : Type uC) [Category.{vC} C]
    [HasFiniteProducts C] {z z' : ThreeZone}
    (h : (threeZoneDiscipline C).preorder.le z z') (X : C) :
    (embedOutputFunctor ThreeZone C).map ((threeZoneDiscipline C).coercion h X) =
      ofCarrierHom
        (Γ := (embedOutputFunctor ThreeZone C).obj ((oneZoneEmbedding ThreeZone C z).obj X))
        (Δ := (embedOutputFunctor ThreeZone C).obj ((oneZoneEmbedding ThreeZone C z').obj X))
        (𝟙 X) := by
  rw [threeZoneDiscipline_coercion_eq,
    embedOutputFunctor_map_ofCarrierHom ThreeZone C
      (Γ := (oneZoneEmbedding ThreeZone C z).obj X)
      (Δ := (oneZoneEmbedding ThreeZone C z').obj X) (𝟙 X)]
  congr 1
  change (eqToHom (rfl : X = X) : X ⟶ X) ≫ (𝟙 X : X ⟶ X) ≫
    (eqToHom (rfl : X = X) : X ⟶ X) = 𝟙 X
  simp only [eqToHom_refl, Category.id_comp]

private lemma threeZoneDiscipline_embedDiscard_eq (C : Type uC) [Category.{vC} C]
    [HasFiniteProducts C] {z : ThreeZone} (hz : z ∈ (threeZoneDiscipline C).W) (X : C) :
    (embedOutputFunctor ThreeZone C).map ((threeZoneDiscipline C).discard hz X) =
      ofCarrierHom
        (Γ := (embedOutputFunctor ThreeZone C).obj ((oneZoneEmbedding ThreeZone C z).obj X))
        (Δ := (embedOutputFunctor ThreeZone C).obj (𝟙_ (Arch ThreeZone C)))
        (terminal.from X) := by
  rw [threeZoneDiscipline_discard_eq]
  refine (embedOutputFunctor_map_ofCarrierHom ThreeZone C _).trans ?_
  congr 1
  change (eqToHom rfl : X ⟶ X) ≫ terminal.from X ≫ (eqToHom rfl : (⊤_ C) ⟶ ⊤_ C) =
    terminal.from X
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma threeZoneDiscipline_embedDiagonal_eq (C : Type uC) [Category.{vC} C]
    [HasFiniteProducts C] {z : ThreeZone} (hz : z ∈ (threeZoneDiscipline C).C) (X : C) :
    (embedOutputFunctor ThreeZone C).map ((threeZoneDiscipline C).diagonal hz X) =
      ofCarrierHom
        (Γ := (embedOutputFunctor ThreeZone C).obj ((oneZoneEmbedding ThreeZone C z).obj X))
        (Δ := (embedOutputFunctor ThreeZone C).obj
          ((oneZoneEmbedding ThreeZone C z).obj X ⊗
            (oneZoneEmbedding ThreeZone C z).obj X))
        (Limits.prod.lift (𝟙 X) (𝟙 X)) := by
  rw [threeZoneDiscipline_diagonal_eq]
  refine (embedOutputFunctor_map_ofCarrierHom ThreeZone C _).trans ?_
  congr 1
  change (eqToHom rfl : X ⟶ X) ≫ Limits.prod.lift (𝟙 X) (𝟙 X) ≫
      (eqToHom rfl : (X ⨯ X) ⟶ (X ⨯ X)) =
    Limits.prod.lift (𝟙 X) (𝟙 X)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma preservesAllZero_diagLic {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a))
    {Γ Δ : Arch (OutputZone ThreeZone) (Type 0)} {f : Γ ⟶ Δ}
    (hf : DiagLic (threeZoneDiscipline (Type 0)) ρ f) :
    PreservesAllZero f := by
  induction hf with
  | id X => exact ⟨𝟙 (carrier X), (ofCarrierHom_id X).symm, fun x hx ↦ hx⟩
  | assocHom X Y W => exact ⟨(carrierAssocIso X Y W).hom, rfl,
      fun x hx ↦ allZero_eqToHom (List.append_assoc X.ctx Y.ctx W.ctx) hx⟩
  | assocInv X Y W => exact ⟨(carrierAssocIso X Y W).inv, arch_associator_inv_eq' X Y W,
      fun x hx ↦ allZero_eqToHom (List.append_assoc X.ctx Y.ctx W.ctx).symm hx⟩
  | leftUnitorHom X => exact ⟨(carrierLeftUnitorIso X).hom, rfl, fun x hx ↦ hx⟩
  | leftUnitorInv X => exact ⟨(carrierLeftUnitorIso X).inv, arch_leftUnitor_inv_eq' X,
      fun x hx ↦ hx⟩
  | rightUnitorHom X => exact ⟨(carrierRightUnitorIso X).hom, rfl,
      fun x hx ↦ allZero_eqToHom (List.append_nil X.ctx) hx⟩
  | rightUnitorInv X => exact ⟨(carrierRightUnitorIso X).inv, arch_rightUnitor_inv_eq' X,
      fun x hx ↦ allZero_eqToHom (List.append_nil X.ctx).symm hx⟩
  | braidHom X Y =>
    refine ⟨(carrierBraidIso X Y).hom, rfl, fun x hx ↦ ?_⟩
    change AllZeroAtFin1 (X.ctx ++ Y.ctx) x at hx
    change AllZeroAtFin1 (Y.ctx ++ X.ctx) ((carrierBraidIso X Y).hom x)
    rw [allZero_append_iff] at hx ⊢
    rcases hx with ⟨hX, hY⟩
    have hfst := congrArg (fun (φ : carrier (X.append Y) ⟶ carrier Y) ↦ φ x)
      (carrierBraidIso_hom_fst' X Y)
    have hsnd := congrArg (fun (φ : carrier (X.append Y) ⟶ carrier X) ↦ φ x)
      (carrierBraidIso_hom_snd' X Y)
    simp only [ConcreteCategory.comp_apply] at hfst hsnd
    change AllZeroAtFin1 Y.ctx
        ((Limits.prod.fst : carrier Y ⨯ carrier X ⟶ carrier Y)
          ((ctxCarrierTensorIso Y.ctx X.ctx).hom ((carrierBraidIso X Y).hom x))) ∧
      AllZeroAtFin1 X.ctx
        ((Limits.prod.snd : carrier Y ⨯ carrier X ⟶ carrier X)
          ((ctxCarrierTensorIso Y.ctx X.ctx).hom ((carrierBraidIso X Y).hom x)))
    rw [hfst, hsnd]
    exact ⟨hY, hX⟩
  | readout z A =>
    refine ⟨𝟙 (evalFormula ρ A), rfl, fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_type ρ hρ A
  | input z A =>
    refine ⟨𝟙 (evalFormula ρ A), rfl, fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_type ρ hρ A
  | tensorOut A B =>
    refine ⟨𝟙 (evalFormula ρ A ⨯ evalFormula ρ B), rfl,
      fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_type ρ hρ (.tensor A B)
  | tensorDecomp z A B =>
    refine ⟨𝟙 (evalFormula ρ A ⨯ evalFormula ρ B), rfl,
      fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    change p ∈ [(some z, evalFormula ρ A), (some z, evalFormula ρ B)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact subsingleton_evalFormula_type ρ hρ A
    · exact subsingleton_evalFormula_type ρ hρ B
  | unitOut =>
    refine ⟨𝟙 (⊤_ (Type 0)), rfl, fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_type ρ hρ .unit
  | unitDiscard z =>
    refine ⟨𝟙 (⊤_ (Type 0)), rfl, fun _ _ ↦ allZero_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    simp at hp
  | @coercion z z' h X =>
    refine ⟨𝟙 X, threeZoneDiscipline_embedCoercion_eq (Type 0) h X, fun x hx i hi ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    have hk1 : k < 1 := hk
    interval_cases k
    exact hx ⟨0, by simp⟩ hi
  | @discard z hz X =>
    refine ⟨terminal.from X, threeZoneDiscipline_embedDiscard_eq (Type 0) hz X,
      fun _ _ i ↦ Fin.elim0 i⟩
  | @diagonal z hz X =>
    refine ⟨Limits.prod.lift (𝟙 X) (𝟙 X), threeZoneDiscipline_embedDiagonal_eq (Type 0) hz X,
      fun x hx i hi ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    have hk2 : k < 2 := hk
    interval_cases k
    · change (eqToHom hi) ((Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.fst) x) = 0
      rw [Limits.prod.lift_fst]
      exact hx ⟨0, by simp⟩ hi
    · change (eqToHom hi) ((Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.snd ≫ 𝟙 X) x) = 0
      rw [Category.comp_id, Limits.prod.lift_snd]
      exact hx ⟨0, by simp⟩ hi
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₁, rfl, hg₁⟩
    rcases ih₂ with ⟨g₂, rfl, hg₂⟩
    exact ⟨g₁ ≫ g₂, (ofCarrierHom_comp g₁ g₂).symm, fun x hx ↦ hg₂ (g₁ x) (hg₁ x hx)⟩
  | tensor _ _ ih₁ ih₂ => exact preservesAllZero_tensor ih₁ ih₂

private lemma not_mem_diagLic_of_nonzero_at_zero {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a))
    {Γ : Arch (OutputZone ThreeZone) (Type 0)} {z : OutputZone ThreeZone}
    {f : Γ ⟶ (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) z).obj (Fin 1 → ℝ)}
    {fMap : carrier Γ ⟶ (Fin 1 → ℝ)} (hf : f = ofCarrierHom fMap)
    (x₀ : carrier Γ) (hx₀ : AllZeroAtFin1 Γ.ctx x₀) (hne : fMap x₀ 0 ≠ 0) :
    ¬ DiagLic (threeZoneDiscipline (Type 0)) ρ f := by
  intro hmem
  rcases preservesAllZero_diagLic ρ hρ hmem with ⟨g, hg, hpres⟩
  rw [hf] at hg
  have hgeq := ofCarrierHom_injective' hg
  have hout := hpres x₀ hx₀ ⟨0, by simp⟩ rfl
  rw [← hgeq] at hout
  exact hne (congrFun hout 0)

private lemma allZero_ctxCarrierLift_zero (Γ_arch : Arch (OutputZone ThreeZone) (Type 0))
    (hτ : ∀ i : Fin Γ_arch.ctx.length, (Fin 1 → ℝ) = (Γ_arch.ctx[i.1]'i.2).2) :
    let zeroHom : PUnit ⟶ (Fin 1 → ℝ) := TypeCat.ofHom fun _ ↦ 0
    AllZeroAtFin1 Γ_arch.ctx
      ((ctxCarrierLift Γ_arch.ctx fun i ↦ zeroHom ≫ eqToHom (hτ i)) PUnit.unit) := by
  intro zeroHom i hi
  have hmor :
      (ctxCarrierLift Γ_arch.ctx fun j ↦ zeroHom ≫ eqToHom (hτ j)) ≫
          ctxCarrierProj Γ_arch.ctx i ≫ eqToHom hi = zeroHom := by
    rw [← Category.assoc, ctxCarrierLift_proj, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  have hap :
      (eqToHom hi) ((ctxCarrierProj Γ_arch.ctx i)
        ((ctxCarrierLift Γ_arch.ctx fun j ↦ zeroHom ≫ eqToHom (hτ j)) PUnit.unit)) =
      zeroHom PUnit.unit := by
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun (φ : PUnit ⟶ Fin 1 → ℝ) ↦ φ PUnit.unit) hmor
  exact hap.trans rfl

/-- Counterexample (`DiagLic` for first neural block `f`): when bias `b = 1`, `neuralBlockF N`
maps zero inputs to `1` and therefore does not belong to `DiagLic` (here for any
subsingleton-valued atom assignment, e.g. `Empty.elim`) (`exa:two-block-neural`). -/
theorem neuralBlockF_not_mem_diagLic {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a)) :
    let N : TwoBlockNeuralData 1 1 1 1 1 :=
      { wM := 0, wR := 0, wX := 0, b := fun _ ↦ 1, σ := id
        vH := 0, vM := 0, c := 0, τ := id }
    ¬ DiagLic (threeZoneDiscipline (Type 0)) ρ (neuralBlockF N) := by
  intro N
  let Γ_arch :=
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.p)).obj (Fin 1 → ℝ) ⊗
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.r)).obj (Fin 1 → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.l)).obj (Fin 1 → ℝ))
  let zeroHom : PUnit ⟶ (Fin 1 → ℝ) := TypeCat.ofHom fun _ ↦ 0
  have hτ : ∀ i : Fin Γ_arch.ctx.length, (Fin 1 → ℝ) = (Γ_arch.ctx[i.1]'i.2).2 := by
    rintro ⟨n, hn⟩
    have hn3 : n < 3 := hn
    interval_cases n <;> rfl
  let x₀ : carrier Γ_arch :=
    (ctxCarrierLift Γ_arch.ctx fun i ↦ zeroHom ≫ eqToHom (hτ i)) PUnit.unit
  apply not_mem_diagLic_of_nonzero_at_zero ρ hρ (neuralBlockF_eq_ofCarrierHom N) x₀
  · exact allZero_ctxCarrierLift_zero Γ_arch hτ
  · dsimp only [N]
    simp only [LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, zero_add, add_zero, id_eq]
    exact (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Counterexample (`DiagLic` for second neural block `g`): when bias `c = 1`, `neuralBlockG N`
maps zero inputs to `1` and therefore does not belong to `DiagLic` (`exa:two-block-neural`). -/
theorem neuralBlockG_not_mem_diagLic {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a)) :
    let N : TwoBlockNeuralData 1 1 1 1 1 :=
      { wM := 0, wR := 0, wX := 0, b := 0, σ := id
        vH := 0, vM := 0, c := fun _ ↦ 1, τ := id }
    ¬ DiagLic (threeZoneDiscipline (Type 0)) ρ (neuralBlockG N) := by
  intro N
  let Γ_arch :=
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.l)).obj (Fin 1 → ℝ) ⊗
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.p)).obj (Fin 1 → ℝ)
  let zeroHom : PUnit ⟶ (Fin 1 → ℝ) := TypeCat.ofHom fun _ ↦ 0
  have hτ : ∀ i : Fin Γ_arch.ctx.length, (Fin 1 → ℝ) = (Γ_arch.ctx[i.1]'i.2).2 := by
    rintro ⟨n, hn⟩
    have hn2 : n < 2 := hn
    interval_cases n <;> rfl
  let x₀ : carrier Γ_arch :=
    (ctxCarrierLift Γ_arch.ctx fun i ↦ zeroHom ≫ eqToHom (hτ i)) PUnit.unit
  apply not_mem_diagLic_of_nonzero_at_zero ρ hρ (neuralBlockG_eq_ofCarrierHom N) x₀
  · exact allZero_ctxCarrierLift_zero Γ_arch hτ
  · dsimp only [N]
    simp only [LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, zero_add, add_zero, id_eq]
    exact (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Counterexample (`DiagLic` for `twoBlockComposite` over `Type 0`): the affine two-block
composite with nonzero output bias `c = 1` does not belong to `DiagLic` (here on `Empty.elim`,
and for any subsingleton-valued atom assignment), whereas `twoBlockWiring` does
(`exa:two-block-neural`). -/
theorem twoBlockComposite_not_mem_diagLic {At : Type uA} (ρ : At → Type 0)
    (hρ : ∀ a, Subsingleton (ρ a)) :
    let N : TwoBlockNeuralData 1 1 1 1 1 :=
      { wM := 0, wR := 0, wX := 0, b := 0, σ := id
        vH := 0, vM := 0, c := fun _ ↦ 1, τ := id }
    ¬ DiagLic (threeZoneDiscipline (Type 0)) ρ (twoBlockComposite N) := by
  intro N
  let Γ_arch :=
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.p)).obj (Fin 1 → ℝ) ⊗
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.r)).obj (Fin 1 → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some ThreeZone.l)).obj (Fin 1 → ℝ))
  let zeroHom : PUnit ⟶ (Fin 1 → ℝ) := TypeCat.ofHom fun _ ↦ 0
  have hτ : ∀ i : Fin Γ_arch.ctx.length, (Fin 1 → ℝ) = (Γ_arch.ctx[i.1]'i.2).2 := by
    rintro ⟨n, hn⟩
    have hn3 : n < 3 := hn
    interval_cases n <;> rfl
  let x₀ : carrier Γ_arch :=
    (ctxCarrierLift Γ_arch.ctx fun i ↦ zeroHom ≫ eqToHom (hτ i)) PUnit.unit
  apply not_mem_diagLic_of_nonzero_at_zero ρ hρ (twoBlockComposite_eq_ofCarrierHom N) x₀
  · exact allZero_ctxCarrierLift_zero Γ_arch hτ
  · dsimp only [N]
    simp only [LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, zero_add, add_zero, id_eq]
    exact (one_ne_zero : (1 : ℝ) ≠ 0)

private def AllOneAtFin1
    (Γ : List (OutputZone ThreeZone × FGModuleCat ℝ))
    (u : ↥(ctxCarrier (C := FGModuleCat ℝ) Γ)) : Prop :=
  ∀ i : Fin Γ.length, ∀ h : (Γ[i.1]'i.2).2 = FGModuleCat.of ℝ (Fin 1 → ℝ),
    (eqToHom h : (Γ[i.1]'i.2).2 ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ))
      ((ctxCarrierProj (C := FGModuleCat ℝ) Γ i :
        ctxCarrier (C := FGModuleCat ℝ) Γ ⟶ (Γ[i.1]'i.2).2) u) =
      (fun _ ↦ 1)

private def PreservesAllOne
    {Γ Δ : Arch (OutputZone ThreeZone) (FGModuleCat ℝ)} (f : Γ ⟶ Δ) : Prop :=
  ∃ g : carrier Γ ⟶ carrier Δ,
    f = ofCarrierHom g ∧
      ∀ x : ↥(carrier Γ), AllOneAtFin1 Γ.ctx x → AllOneAtFin1 Δ.ctx (g x)

private lemma subsingleton_terminal_fgMod : Subsingleton ↥(⊤_ (FGModuleCat.{0, 0} ℝ)) :=
  ⟨fun x y ↦ by
    have hp := terminal.hom_ext
      (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ↥(⊤_ (FGModuleCat.{0, 0} ℝ)) x))
      (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ↥(⊤_ (FGModuleCat.{0, 0} ℝ)) y))
    simpa using congrArg
      (fun (φ : FGModuleCat.of ℝ ℝ ⟶ ⊤_ (FGModuleCat.{0, 0} ℝ)) ↦ φ (1 : ℝ)) hp⟩

private lemma subsingleton_prod_fgMod {X Y : FGModuleCat.{0, 0} ℝ}
    (hX : Subsingleton ↥X) (hY : Subsingleton ↥Y) : Subsingleton ↥(X ⨯ Y) :=
  ⟨fun x y ↦ by
    let π₁ : X ⨯ Y ⟶ X := Limits.prod.fst
    let π₂ : X ⨯ Y ⟶ Y := Limits.prod.snd
    have hf : π₁ x = π₁ y := @Subsingleton.elim _ hX _ _
    have hs : π₂ x = π₂ y := @Subsingleton.elim _ hY _ _
    have hp : FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ↥(X ⨯ Y) x) =
        FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ↥(X ⨯ Y) y) := by
      apply Limits.prod.hom_ext
      · ext
        change π₁ ((1 : ℝ) • x) = π₁ ((1 : ℝ) • y)
        simp only [one_smul]
        exact hf
      · ext
        change π₂ ((1 : ℝ) • x) = π₂ ((1 : ℝ) • y)
        simp only [one_smul]
        exact hs
    simpa using congrArg (fun (φ : FGModuleCat.of ℝ ℝ ⟶ X ⨯ Y) ↦ φ (1 : ℝ)) hp⟩

private lemma subsingleton_evalFormula_fgMod {At : Type uA} (ρ : At → FGModuleCat.{0, 0} ℝ)
    (hρ : ∀ a, Subsingleton (ρ a)) :
    ∀ A : TensorFormula At, Subsingleton ↥(evalFormula (C := FGModuleCat.{0, 0} ℝ) ρ A)
  | .atom a => hρ a
  | .unit => subsingleton_terminal_fgMod
  | .tensor A B =>
      subsingleton_prod_fgMod
        (subsingleton_evalFormula_fgMod ρ hρ A)
        (subsingleton_evalFormula_fgMod ρ hρ B)

private lemma allOne_of_subsingleton_entries
    (Γ : List (OutputZone ThreeZone × FGModuleCat ℝ))
    (hsub : ∀ x ∈ Γ, Subsingleton x.2) (u : ↥(ctxCarrier (C := FGModuleCat ℝ) Γ)) :
    AllOneAtFin1 Γ u := by
  intro i h
  have hfin : Subsingleton (FGModuleCat.of ℝ (Fin 1 → ℝ)) := h ▸ (hsub _ (List.getElem_mem i.2))
  have h01 : (0 : Fin 1 → ℝ) = (fun _ ↦ 1) := @Subsingleton.elim _ hfin _ _
  exact False.elim (zero_ne_one (congrFun h01 0))

private lemma allOne_eqToHom {Γ₁ Γ₂ : List (OutputZone ThreeZone × FGModuleCat ℝ)}
    (h : Γ₁ = Γ₂) {u : ↥(ctxCarrier (C := FGModuleCat ℝ) Γ₁)} (hu : AllOneAtFin1 Γ₁ u) :
    AllOneAtFin1 Γ₂
      ((eqToHom (congrArg (ctxCarrier (C := FGModuleCat ℝ)) h) :
        ctxCarrier (C := FGModuleCat ℝ) Γ₁ ⟶ ctxCarrier (C := FGModuleCat ℝ) Γ₂) u) := by
  subst h
  simpa using hu

private lemma allOne_append_iff (Γ Δ : List (OutputZone ThreeZone × FGModuleCat ℝ))
    (u : ↥(ctxCarrier (C := FGModuleCat ℝ) (Γ ++ Δ))) :
    AllOneAtFin1 (Γ ++ Δ) u ↔
      AllOneAtFin1 Γ
          ((Limits.prod.fst :
              ctxCarrier (C := FGModuleCat ℝ) Γ ⨯ ctxCarrier (C := FGModuleCat ℝ) Δ ⟶
              ctxCarrier (C := FGModuleCat ℝ) Γ)
            ((ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom u)) ∧
        AllOneAtFin1 Δ
          ((Limits.prod.snd :
              ctxCarrier (C := FGModuleCat ℝ) Γ ⨯ ctxCarrier (C := FGModuleCat ℝ) Δ ⟶
              ctxCarrier (C := FGModuleCat ℝ) Δ)
            ((ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom u)) := by
  constructor
  · intro hu
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hi_app : ((Γ ++ Δ)[i.1]'(by simp only [List.length_append]; omega)).2 =
          FGModuleCat.of ℝ (Fin 1 → ℝ) := by
        simpa [List.getElem_append_left i.2] using hi
      have hmor :
          (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
              Limits.prod.fst ≫ ctxCarrierProj (C := FGModuleCat ℝ) Γ i ≫ eqToHom hi =
            ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ)
                ⟨i.1, by simp only [List.length_append]; omega⟩ ≫ eqToHom hi_app := by
        rw [ctxCarrierTensorIso_hom_fst_proj_assoc, eqToHom_trans]
      have hap := congrArg
        (fun (φ : ctxCarrier (C := FGModuleCat ℝ) (Γ ++ Δ) ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ)) ↦
          φ u) hmor
      exact hap.trans (hu ⟨i.1, by simp only [List.length_append]; omega⟩ hi_app)
    · have hj_app : ((Γ ++ Δ)[Γ.length + j.1]'(by simp)).2 =
          FGModuleCat.of ℝ (Fin 1 → ℝ) := by
        simpa using hj
      have hmor :
          (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
              Limits.prod.snd ≫ ctxCarrierProj (C := FGModuleCat ℝ) Δ j ≫ eqToHom hj =
            ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) ⟨Γ.length + j.1, by simp⟩ ≫
              eqToHom hj_app := by
        rw [ctxCarrierTensorIso_hom_snd_proj_assoc, eqToHom_trans]
      have hap := congrArg
        (fun (φ : ctxCarrier (C := FGModuleCat ℝ) (Γ ++ Δ) ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ)) ↦
          φ u) hmor
      exact hap.trans (hu ⟨Γ.length + j.1, by simp⟩ hj_app)
  · rintro ⟨hΓ, hΔ⟩ k hk
    by_cases hlt : k.1 < Γ.length
    · have hΓ_ty : (Γ[k.1]'hlt).2 = FGModuleCat.of ℝ (Fin 1 → ℝ) := by
        simpa [List.getElem_append_left hlt] using hk
      have hk_eq : k = ⟨k.1, Nat.lt_of_lt_of_le hlt (by simp)⟩ := Fin.ext rfl
      have hmor :
          ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk =
            (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫ Limits.prod.fst ≫
              ctxCarrierProj (C := FGModuleCat ℝ) Γ ⟨k.1, hlt⟩ ≫ eqToHom hΓ_ty := by
        calc ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk
            = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
                (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).inv ≫
                ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk := by
                rw [Iso.hom_inv_id_assoc]
          _ = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
                (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).inv ≫
                ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ)
                  ⟨k.1, by simp [Nat.lt_add_right, hlt]⟩ ≫
                eqToHom (by simpa [List.getElem_append_left hlt] using hk) := by
                cases hk_eq; rfl
          _ = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫ Limits.prod.fst ≫
                ctxCarrierProj (C := FGModuleCat ℝ) Γ ⟨k.1, hlt⟩ ≫ eqToHom hΓ_ty := by
                rw [ctxCarrierTensorIso_inv_proj_left_assoc Γ Δ ⟨k.1, hlt⟩, eqToHom_trans]
      have hap := congrArg
        (fun (φ : ctxCarrier (C := FGModuleCat ℝ) (Γ ++ Δ) ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ)) ↦
          φ u) hmor
      exact hap.trans (hΓ ⟨k.1, hlt⟩ hΓ_ty)
    · have hj : k.1 - Γ.length < Δ.length := by
        have hk' := k.2
        simp only [List.length_append] at hk'
        omega
      let k' : Fin (Γ ++ Δ).length :=
        ⟨Γ.length + (k.1 - Γ.length), by
          have hk' := k.2; simp only [List.length_append] at hk'; omega⟩
      have hidx : k = k' := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      have hΔ_ty : (Δ[k.1 - Γ.length]'hj).2 = FGModuleCat.of ℝ (Fin 1 → ℝ) := by
        have hlen := List.getElem_append_right (Nat.le_of_not_lt hlt) (h₂ := k.2)
        simpa [← hlen] using hk
      have hmor :
          ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk =
            (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫ Limits.prod.snd ≫
              ctxCarrierProj (C := FGModuleCat ℝ) Δ ⟨k.1 - Γ.length, hj⟩ ≫ eqToHom hΔ_ty := by
        calc ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk
            = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
                (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).inv ≫
                ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k ≫ eqToHom hk := by
                rw [Iso.hom_inv_id_assoc]
          _ = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫
                (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).inv ≫
                ctxCarrierProj (C := FGModuleCat ℝ) (Γ ++ Δ) k' ≫
                eqToHom ((congrArg (fun idx : Fin (Γ ++ Δ).length ↦
                  ((Γ ++ Δ)[idx.1]'idx.2).2) hidx.symm).trans hk) := by
                rw [ctxCarrierProj_congr' hidx, Category.assoc, eqToHom_trans]
          _ = (ctxCarrierTensorIso (C := FGModuleCat ℝ) Γ Δ).hom ≫ Limits.prod.snd ≫
                ctxCarrierProj (C := FGModuleCat ℝ) Δ ⟨k.1 - Γ.length, hj⟩ ≫ eqToHom hΔ_ty := by
                rw [ctxCarrierTensorIso_inv_proj_right_assoc Γ Δ ⟨k.1 - Γ.length, hj⟩,
                  eqToHom_trans]
      have hap := congrArg
        (fun (φ : ctxCarrier (C := FGModuleCat ℝ) (Γ ++ Δ) ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ)) ↦
          φ u) hmor
      exact hap.trans (hΔ ⟨k.1 - Γ.length, hj⟩ hΔ_ty)

private lemma preservesAllOne_tensor
    {X₁ X₂ Y₁ Y₂ : Arch (OutputZone ThreeZone) (FGModuleCat ℝ)}
    {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂}
    (ih₁ : PreservesAllOne f) (ih₂ : PreservesAllOne g) :
    PreservesAllOne (f ⊗ₘ g) := by
  rcases ih₁ with ⟨g₁, rfl, hg₁⟩
  rcases ih₂ with ⟨g₂, rfl, hg₂⟩
  refine ⟨(carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv,
    (arch_tensorHom (ofCarrierHom g₁) (ofCarrierHom g₂)).trans
      (archTensorHom_ofCarrierHom g₁ g₂), fun x hx ↦ ?_⟩
  change AllOneAtFin1 (X₁.ctx ++ Y₁.ctx) x at hx
  change AllOneAtFin1 (X₂.ctx ++ Y₂.ctx)
    (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) x)
  rw [allOne_append_iff] at hx ⊢
  rcases hx with ⟨hx₁, hx₂⟩
  have h1 :
      ((Limits.prod.fst : carrier X₂ ⨯ carrier Y₂ ⟶ carrier X₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom
          (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
            (carrierTensorIso X₂ Y₂).inv) x))) =
      g₁ ((Limits.prod.fst : carrier X₁ ⨯ carrier Y₁ ⟶ carrier X₁)
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom x)) := by
    have hm :
        ((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) ≫
          (ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom ≫ Limits.prod.fst =
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom ≫ Limits.prod.fst) ≫ g₁ := by
      change (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
        (carrierTensorIso X₂ Y₂).inv ≫ (carrierTensorIso X₂ Y₂).hom ≫ Limits.prod.fst =
        (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.fst ≫ g₁
      rw [Iso.inv_hom_id_assoc, Limits.prod.map_fst]
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun (φ : carrier (X₁.append Y₁) ⟶ carrier X₂) ↦ φ x) hm
  have h2 :
      ((Limits.prod.snd : carrier X₂ ⨯ carrier Y₂ ⟶ carrier Y₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom
          (((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
            (carrierTensorIso X₂ Y₂).inv) x))) =
      g₂ ((Limits.prod.snd : carrier X₁ ⨯ carrier Y₁ ⟶ carrier Y₁)
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom x)) := by
    have hm :
        ((carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫ (carrierTensorIso X₂ Y₂).inv) ≫
          (ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom ≫ Limits.prod.snd =
        ((ctxCarrierTensorIso X₁.ctx Y₁.ctx).hom ≫ Limits.prod.snd) ≫ g₂ := by
      change (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.map g₁ g₂ ≫
        (carrierTensorIso X₂ Y₂).inv ≫ (carrierTensorIso X₂ Y₂).hom ≫ Limits.prod.snd =
        (carrierTensorIso X₁ Y₁).hom ≫ Limits.prod.snd ≫ g₂
      rw [Iso.inv_hom_id_assoc, Limits.prod.map_snd]
    simpa only [ConcreteCategory.comp_apply] using
      congrArg (fun (φ : carrier (X₁.append Y₁) ⟶ carrier Y₂) ↦ φ x) hm
  change AllOneAtFin1 X₂.ctx
      ((Limits.prod.fst : carrier X₂ ⨯ carrier Y₂ ⟶ carrier X₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom _)) ∧
    AllOneAtFin1 Y₂.ctx
      ((Limits.prod.snd : carrier X₂ ⨯ carrier Y₂ ⟶ carrier Y₂)
        ((ctxCarrierTensorIso X₂.ctx Y₂.ctx).hom _))
  rw [h1, h2]
  exact ⟨hg₁ _ hx₁, hg₂ _ hx₂⟩

private lemma preservesAllOne_diagLic {At : Type uA} (ρ : At → FGModuleCat ℝ)
    (hρ : ∀ a, Subsingleton (ρ a))
    {Γ Δ : Arch (OutputZone ThreeZone) (FGModuleCat ℝ)} {f : Γ ⟶ Δ}
    (hf : DiagLic (threeZoneDiscipline (FGModuleCat ℝ)) ρ f) :
    PreservesAllOne f := by
  induction hf with
  | id X => exact ⟨𝟙 (carrier X), (ofCarrierHom_id X).symm, fun x hx ↦ hx⟩
  | assocHom X Y W => exact ⟨(carrierAssocIso X Y W).hom, rfl,
      fun x hx ↦ allOne_eqToHom (List.append_assoc X.ctx Y.ctx W.ctx) hx⟩
  | assocInv X Y W => exact ⟨(carrierAssocIso X Y W).inv, arch_associator_inv_eq' X Y W,
      fun x hx ↦ allOne_eqToHom (List.append_assoc X.ctx Y.ctx W.ctx).symm hx⟩
  | leftUnitorHom X => exact ⟨(carrierLeftUnitorIso X).hom, rfl, fun x hx ↦ hx⟩
  | leftUnitorInv X => exact ⟨(carrierLeftUnitorIso X).inv, arch_leftUnitor_inv_eq' X,
      fun x hx ↦ hx⟩
  | rightUnitorHom X => exact ⟨(carrierRightUnitorIso X).hom, rfl,
      fun x hx ↦ allOne_eqToHom (List.append_nil X.ctx) hx⟩
  | rightUnitorInv X => exact ⟨(carrierRightUnitorIso X).inv, arch_rightUnitor_inv_eq' X,
      fun x hx ↦ allOne_eqToHom (List.append_nil X.ctx).symm hx⟩
  | braidHom X Y =>
    refine ⟨(carrierBraidIso X Y).hom, rfl, fun x hx ↦ ?_⟩
    change AllOneAtFin1 (X.ctx ++ Y.ctx) x at hx
    change AllOneAtFin1 (Y.ctx ++ X.ctx) ((carrierBraidIso X Y).hom x)
    rw [allOne_append_iff] at hx ⊢
    rcases hx with ⟨hX, hY⟩
    have hfst := congrArg (fun (φ : carrier (X.append Y) ⟶ carrier Y) ↦ φ x)
      (carrierBraidIso_hom_fst' X Y)
    have hsnd := congrArg (fun (φ : carrier (X.append Y) ⟶ carrier X) ↦ φ x)
      (carrierBraidIso_hom_snd' X Y)
    simp only [ConcreteCategory.comp_apply] at hfst hsnd
    change AllOneAtFin1 Y.ctx
        ((Limits.prod.fst : carrier Y ⨯ carrier X ⟶ carrier Y)
          ((ctxCarrierTensorIso Y.ctx X.ctx).hom ((carrierBraidIso X Y).hom x))) ∧
      AllOneAtFin1 X.ctx
        ((Limits.prod.snd : carrier Y ⨯ carrier X ⟶ carrier X)
          ((ctxCarrierTensorIso Y.ctx X.ctx).hom ((carrierBraidIso X Y).hom x)))
    rw [hfst, hsnd]
    exact ⟨hY, hX⟩
  | readout z A =>
    refine ⟨𝟙 (evalFormula (C := FGModuleCat ℝ) ρ A), rfl,
      fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_fgMod ρ hρ A
  | input z A =>
    refine ⟨𝟙 (evalFormula (C := FGModuleCat ℝ) ρ A), rfl,
      fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_fgMod ρ hρ A
  | tensorOut A B =>
    refine ⟨𝟙 (evalFormula (C := FGModuleCat ℝ) ρ A ⨯ evalFormula (C := FGModuleCat ℝ) ρ B),
      rfl, fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_fgMod ρ hρ (.tensor A B)
  | tensorDecomp z A B =>
    refine ⟨𝟙 (evalFormula (C := FGModuleCat ℝ) ρ A ⨯ evalFormula (C := FGModuleCat ℝ) ρ B),
      rfl, fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    change p ∈ [(some z, evalFormula (C := FGModuleCat ℝ) ρ A),
      (some z, evalFormula (C := FGModuleCat ℝ) ρ B)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact subsingleton_evalFormula_fgMod ρ hρ A
    · exact subsingleton_evalFormula_fgMod ρ hρ B
  | unitOut =>
    refine ⟨𝟙 (⊤_ (FGModuleCat ℝ)), rfl, fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact subsingleton_evalFormula_fgMod ρ hρ .unit
  | unitDiscard z =>
    refine ⟨𝟙 (⊤_ (FGModuleCat ℝ)), rfl, fun _ _ ↦ allOne_of_subsingleton_entries _ ?_ _⟩
    intro p hp
    simp at hp
  | @coercion z z' h X =>
    refine ⟨𝟙 X, threeZoneDiscipline_embedCoercion_eq (FGModuleCat ℝ) h X, fun x hx i hi ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    have hk1 : k < 1 := hk
    interval_cases k
    exact hx ⟨0, by simp⟩ hi
  | @discard z hz X =>
    refine ⟨terminal.from X, threeZoneDiscipline_embedDiscard_eq (FGModuleCat ℝ) hz X,
      fun _ _ i ↦ Fin.elim0 i⟩
  | @diagonal z hz X =>
    refine ⟨Limits.prod.lift (𝟙 X) (𝟙 X),
      threeZoneDiscipline_embedDiagonal_eq (FGModuleCat ℝ) hz X, fun x hx i hi ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    have hk2 : k < 2 := hk
    interval_cases k
    · change (eqToHom hi) ((Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.fst) x) = (fun _ ↦ 1)
      rw [Limits.prod.lift_fst]
      exact hx ⟨0, by simp⟩ hi
    · change (eqToHom hi) ((Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.snd ≫ 𝟙 X) x) =
        (fun _ ↦ 1)
      rw [Category.comp_id, Limits.prod.lift_snd]
      exact hx ⟨0, by simp⟩ hi
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₁, rfl, hg₁⟩
    rcases ih₂ with ⟨g₂, rfl, hg₂⟩
    exact ⟨g₁ ≫ g₂, (ofCarrierHom_comp g₁ g₂).symm, fun x hx ↦ hg₂ (g₁ x) (hg₁ x hx)⟩
  | tensor _ _ ih₁ ih₂ => exact preservesAllOne_tensor ih₁ ih₂

/-- Counterexample (`DiagLic` over `FGModuleCat ℝ`): even in the purely linear `FinVect_ℝ`
instantiation (`σ = τ = id`, `b = c = 0`), the composite `linearTwoBlockFinVectComposite`
with zero weights does not belong to `DiagLic` (here on `Empty.elim`, and for any
subsingleton-valued atom assignment), whereas `linearTwoBlockWiring` does
(`exa:two-block-neural`). -/
theorem linearTwoBlockFinVectComposite_not_mem_diagLic
    {At : Type uA} (ρ : At → FGModuleCat ℝ) (hρ : ∀ a, Subsingleton (ρ a)) :
    ¬ DiagLic (threeZoneDiscipline (FGModuleCat ℝ)) ρ
        (linearTwoBlockFinVectComposite (m := 1) (r := 1) (d := 1) (h := 1) (k := 1)
          0 0 0 0 0) := by
  intro hmem
  rcases preservesAllOne_diagLic ρ hρ hmem with ⟨g, hg, hpres⟩
  rw [linearTwoBlockFinVectComposite_eq_ofCarrierHom] at hg
  have hgeq := ofCarrierHom_injective' hg
  let Γ_arch :=
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some ThreeZone.p)).obj
          (FGModuleCat.of ℝ (Fin 1 → ℝ)) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some ThreeZone.r)).obj
            (FGModuleCat.of ℝ (Fin 1 → ℝ)) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some ThreeZone.l)).obj
            (FGModuleCat.of ℝ (Fin 1 → ℝ)))
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  let mkOnes : FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ) :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ (Fin 1 → ℝ) ones)
  have hτ : ∀ i : Fin Γ_arch.ctx.length,
      FGModuleCat.of ℝ (Fin 1 → ℝ) = (Γ_arch.ctx[i.1]'i.2).2 := by
    rintro ⟨n, hn⟩
    have hn3 : n < 3 := hn
    interval_cases n <;> rfl
  let lift1 : FGModuleCat.of ℝ ℝ ⟶ carrier Γ_arch :=
    ctxCarrierLift Γ_arch.ctx fun i ↦ mkOnes ≫ eqToHom (hτ i)
  have hx₁ : AllOneAtFin1 Γ_arch.ctx (lift1 (1 : ℝ)) := by
    intro i hi
    have hmor :
        (ctxCarrierLift Γ_arch.ctx fun j ↦ mkOnes ≫ eqToHom (hτ j)) ≫
            ctxCarrierProj (C := FGModuleCat ℝ) Γ_arch.ctx i ≫ eqToHom hi =
          mkOnes := by
      rw [← Category.assoc, ctxCarrierLift_proj, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    have hap := congrArg
      (fun (φ : FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ)) ↦ φ (1 : ℝ)) hmor
    have hap' :
        (eqToHom hi : (Γ_arch.ctx[i.1]'i.2).2 ⟶ FGModuleCat.of ℝ (Fin 1 → ℝ))
          ((ctxCarrierProj (C := FGModuleCat ℝ) Γ_arch.ctx i :
            carrier Γ_arch ⟶ (Γ_arch.ctx[i.1]'i.2).2) (lift1 (1 : ℝ))) =
          mkOnes (1 : ℝ) := by
      simpa only [ConcreteCategory.comp_apply] using hap
    exact hap'.trans (by ext; simp [mkOnes, ones])
  have hout := hpres (lift1 (1 : ℝ)) hx₁ ⟨0, by simp⟩ rfl
  have hzero : FGModuleCat.ofHom (0 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = 0 := by ext; rfl
  have hg0 : g = 0 := by
    rw [← hgeq]
    simp only [hzero, Limits.comp_zero]
    abel
  have hx0 : (0 : carrier Γ_arch ⟶
      carrier ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj
        (FGModuleCat.of ℝ (Fin 1 → ℝ)))) (lift1 (1 : ℝ)) = 0 := by
    have h0 : (0 : carrier Γ_arch ⟶
        carrier ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj
          (FGModuleCat.of ℝ (Fin 1 → ℝ)))) = FGModuleCat.ofHom 0 := by
      ext; rfl
    rw [h0]
    rfl
  rw [hg0, hx0, map_zero, map_zero] at hout
  exact zero_ne_one (congrFun hout 0)

end TwoBlockCounterexamples

end Papers.arxiv_2603_28946
