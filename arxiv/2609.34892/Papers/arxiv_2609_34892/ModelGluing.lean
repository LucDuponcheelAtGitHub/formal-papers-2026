module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Kurucz, Péter Bereczky, Dániel
   Horpácsi, "Dependently Typed Model Composition for Matching Logic", arXiv:2609.34892v1,
   https://arxiv.org/abs/2609.34892, DOI: https://doi.org/10.4204/EPTCS.452.13 (EPTCS 452, 2026,
   pp. 191-216). Original paper copyright (c) 2026 Á. Kurucz, P. Bereczky & D. Horpácsi, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34892.SyntaxLifting

/-!
# Model Equivalence, Model Gluing, and Satisfaction Preservation

This module formalizes equivalence and order embeddings between dependently typed matching
$\mu$-logic models, variable valuation unlifting along the signature and model orders, the
impossibility of lifting valuations via a partial isomorphism when sorts lie outside the smaller
signature, semantic preservation of pattern evaluation and closed-pattern validity under syntax
lifting, gluability conditions and glued model construction over combinable signatures, and the
preservation (and conservativity) of theory satisfaction under model gluing under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_34892.ModelEquiv`, `ModelEquiv.refl`, `ModelEquiv.symm`, `ModelEquiv.trans`:
  equivalence between matching logic models over equivalent signatures (omitting `inh`).
* `Papers.arxiv_2609_34892.ModelLe`, `ModelLe.refl`, `ModelLe.trans`, `ModelLe.ofModelEquiv`:
  model-order embeddings along `SigLe` intertwining carrier equivalences with symbol evaluation.
* `Papers.arxiv_2609_34892.unliftValuation`, `unliftValuation_surjective`,
  `unliftValuation_not_injective_of_outside_sort`, `no_valuation_partialIso_of_outside_sort`,
  `not_exists_partialIso_unliftValuation`: valuation unlifting, surjectivity via `M.inh`, and
  impossibility of lifting valuations via a partial isomorphism when outside sorts carry variables.
* `Papers.arxiv_2609_34892.evalAux_lift_eq_image`, `eval_lift_eq_image`, `satisfiesPattern_lift`,
  `satisfiesPattern_lift_iff`: commutation of pattern evaluation with `lift` and `unliftValuation`
  and two-way conservativity of pattern satisfaction.
* `Papers.arxiv_2609_34892.transportSharedHList`, `Gluable`, `defaultSumGluable`, `combineM`,
  `modelLeLeft`, `modelLeRight`, `unliftValuationLeft`, `unliftValuationRight`, `gluableComm`,
  `combineMComm`: gluable model witnesses, glued models, constituent embeddings, and commutativity.
* `Papers.arxiv_2609_34892.combineM_satisfies_combineT`, `combineM_satisfies_combineT_iff`,
  `exists_untyped_app_bijection_violates_satisfaction`: preservation and conservativity of theory
  satisfaction under model gluing, plus the counterexample to untyped subset-bijection agreement.

## Source correspondence

* Section 3 (`main.tex:650–686`) — Equivalence and order of models omitting `inh` (`ModelEquiv`,
  `ModelLe`).
* Section 3.3 (Definition 13 `main.tex:931–942` and Definition 14 `main.tex:949–972`) — Gluable
  models and model gluing (`Gluable`, `defaultSumGluable`, `combineM`, `modelLeLeft`,
  `modelLeRight`, `gluableComm`, `combineMComm`).
* Appendix D (`main.tex:981–1018`) — Argument and return conversions (`combineM_app_of_sub₁`,
  `combineM_app_of_sub₂`).
* Section 3.4 (Definition 16, `main.tex:1041–1047`) — Valuation unlifting (`unliftValuation`,
  `unliftValuation_surjective`, `no_valuation_partialIso_of_outside_sort`).
* Proposition 3 (`main.tex:1053–1055`) and Appendix E (`main.tex:1058–1091`) — Preservation of
  pattern evaluation and theory satisfaction (`eval_lift_eq_image`, `combineM_satisfies_combineT`).

## Formalization Notes

* In `Gluable` (`appAgree`, Section 3.3), symbol-interpretation compatibility on shared symbols is
  formulated as equivariance under `carrierAgree` rather than an untyped subset bijection
  `M₁.app σ₁ xs₁ ≃ M₂.app σ₂ xs₂`, as witnessed on genuine models by
  `exists_untyped_app_bijection_violates_satisfaction` (see `README.md#formalization-notes`).
* In Definition 16 (`main.tex` lines 1041–1047), `unliftValuation` requires a carrier-equivalence
  witness `HM : ModelLe H M₁ M` (instantiated automatically on glued models via
  `unliftValuationLeft` and `unliftValuationRight`).
-/

public section

namespace Papers.arxiv_2609_34892

universe u

/-! ### Private heterogeneous-list and cast helpers -/

section CastAndHListHelpers

private theorem castSort_image_comp {S₁ S₂ S₃ : Type u}
    {F₁ : S₁ → Type u} {F₂ : S₂ → Type u} {F₃ : S₃ → Type u}
    (f₁₂ : S₁ → S₂) (f₂₃ : S₂ → S₃)
    (e₁₂ : ∀ s₁, F₁ s₁ ≃ F₂ (f₁₂ s₁)) (e₂₃ : ∀ s₂, F₂ s₂ ≃ F₃ (f₂₃ s₂))
    {r₁ : S₁} {r₂ : S₂} {r₃ : S₃}
    (h₁₂ : f₁₂ r₁ = r₂) (h₂₃ : f₂₃ r₂ = r₃) (h₁₃ : f₂₃ (f₁₂ r₁) = r₃) (A : Set (F₁ r₁)) :
    (h₂₃ ▸ (e₂₃ r₂ '' (h₁₂ ▸ (e₁₂ r₁ '' A) : Set (F₂ r₂))) : Set (F₃ r₃)) =
      (h₁₃ ▸ (((e₁₂ r₁).trans (e₂₃ (f₁₂ r₁))) '' A) : Set (F₃ r₃)) := by
  subst h₁₂; subst h₂₃
  have hrfl : h₁₃ = rfl := Subsingleton.elim _ _; subst hrfl
  exact Set.image_image (e₂₃ (f₁₂ r₁)) (e₁₂ r₁) A

private theorem castIdx_cons {S : Type u} {F : S → Type u}
    {s₁ s₂ : S} {l₁ l₂ : List S} (hs : s₁ = s₂) (hl : l₁ = l₂)
    (v : F s₁) (vs : HList F l₁) :
    HList.castIdx (congrArg₂ List.cons hs hl) (HList.hcons v vs) =
      HList.hcons (cast (congrArg F hs) v) (HList.castIdx hl vs) := by
  cases hs; cases hl; rfl

private theorem castIdx_mapMoveEquiv_symm_id {S : Type u} {F : S → Type u}
    {l : List S} (hl : l.map id = l) (xs : HList F l) :
    HList.castIdx hl
      ((HList.mapMoveEquiv F id l).symm (xs.map fun s ↦ Equiv.refl (F s))) = xs := by
  induction xs with
  | hnil => have hrfl : hl = rfl := Subsingleton.elim _ _; subst hrfl; rfl
  | @hcons s ss v vs ih =>
    have hss : ss.map id = ss := List.map_id ss
    have hc : hl = congrArg₂ List.cons (rfl : id s = s) hss := Subsingleton.elim _ _
    rw [hc, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons, castIdx_cons rfl hss]
    exact congrArg (HList.hcons v) (ih hss)

private theorem refl_app_eq {S Symb : Type u} (C : S → Type u) (params : Symb → List S)
    (ret : Symb → S) (app : ∀ σ, HList C (params σ) → Set (C (ret σ))) (σ : Symb)
    (hr : id (ret σ) = ret (id σ)) (hp : (params σ).map id = params (id σ))
    (xs : HList C (params σ)) :
    (hr ▸ (Equiv.refl (C (ret σ)) '' app σ xs) : Set (C (ret (id σ)))) =
      app (id σ) (HList.castIdx hp ((HList.mapMoveEquiv C id (params σ)).symm
        (xs.map fun s ↦ Equiv.refl (C s)))) := by
  have hr' : hr = rfl := Subsingleton.elim _ _
  rw [hr', castIdx_mapMoveEquiv_symm_id hp xs]; simp

private theorem castIdx_mapMoveEquiv_symm_comp {S₁ S₂ S₃ : Type u}
    {F₁ : S₁ → Type u} {F₂ : S₂ → Type u} {F₃ : S₃ → Type u}
    (f₁₂ : S₁ → S₂) (f₂₃ : S₂ → S₃)
    (e₁₂ : ∀ s₁, F₁ s₁ ≃ F₂ (f₁₂ s₁)) (e₂₃ : ∀ s₂, F₂ s₂ ≃ F₃ (f₂₃ s₂))
    {l₁ : List S₁} {l₂ : List S₂} {l₃ : List S₃}
    (hl₁₂ : l₁.map f₁₂ = l₂) (hl₂₃ : l₂.map f₂₃ = l₃)
    (hl₁₃ : l₁.map (f₂₃ ∘ f₁₂) = l₃) (xs : HList F₁ l₁) :
    HList.castIdx hl₂₃
      ((HList.mapMoveEquiv F₃ f₂₃ l₂).symm ((HList.castIdx hl₁₂
        ((HList.mapMoveEquiv F₂ f₁₂ l₁).symm (xs.map fun s₁ ↦ e₁₂ s₁))).map fun s₂ ↦ e₂₃ s₂)) =
    HList.castIdx hl₁₃ ((HList.mapMoveEquiv F₃ (f₂₃ ∘ f₁₂) l₁).symm
      (xs.map fun s₁ ↦ (e₁₂ s₁).trans (e₂₃ (f₁₂ s₁)))) := by
  subst hl₁₂; subst hl₂₃; simp only [HList.castIdx_rfl]
  induction xs with
  | hnil => have hrfl : hl₁₃ = rfl := Subsingleton.elim _ _; subst hrfl; rfl
  | @hcons s₁ ss v vs ih =>
    have hss : ss.map (f₂₃ ∘ f₁₂) = (ss.map f₁₂).map f₂₃ := (List.map_map).symm
    have hc : hl₁₃ = congrArg₂ List.cons rfl hss := Subsingleton.elim _ _
    dsimp only [List.map]
    rw [hc, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons, HList.map_hcons,
      HList.mapMoveEquiv_symm_apply_hcons, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons,
      castIdx_cons rfl hss]
    exact congrArg (HList.hcons (e₂₃ (f₁₂ s₁) (e₁₂ s₁ v))) (ih hss)

private theorem symmCarrier_aux {S₁ S₂ : Type u} {F₁ : S₁ → Type u} {F₂ : S₂ → Type u}
    (eSort : S₁ ≃ S₂) (e : ∀ s₁, F₁ s₁ ≃ F₂ (eSort s₁))
    {s₁ t : S₁} (hs : t = s₁) (ht : eSort t = eSort s₁) (y : F₂ (eSort s₁)) :
    ((Equiv.cast (congrArg F₂ ht.symm)).trans (e t).symm) y =
      cast (congrArg F₁ hs.symm) ((e s₁).symm y) := by
  subst hs; have hrfl : ht = rfl := Subsingleton.elim _ _; subst hrfl; rfl

private theorem symmCarrier_hlist_roundtrip {S₁ S₂ : Type u}
    {F₁ : S₁ → Type u} {F₂ : S₂ → Type u}
    (eSort : S₁ ≃ S₂) (e : ∀ s₁, F₁ s₁ ≃ F₂ (eSort s₁))
    {l₁ : List S₁} {l₂ : List S₂}
    (hp : l₁.map eSort = l₂) (hp' : l₂.map eSort.symm = l₁) (ys : HList F₂ l₂) :
    HList.castIdx hp ((HList.mapMoveEquiv F₂ eSort l₁).symm ((HList.castIdx hp'
      ((HList.mapMoveEquiv F₁ eSort.symm l₂).symm (ys.map fun s₂ ↦
        ((Equiv.cast (congrArg F₂ (eSort.apply_symm_apply s₂).symm)).trans
          (e (eSort.symm s₂)).symm)))).map fun s₁ ↦ e s₁)) = ys := by
  subst hp; simp only [HList.castIdx_rfl]
  induction l₁ with
  | nil => cases ys; have hrfl : hp' = rfl := Subsingleton.elim _ _; subst hrfl; rfl
  | cons s₁ ss ih =>
    cases ys with
    | hcons y ys =>
      have hs : eSort.symm (eSort s₁) = s₁ := eSort.symm_apply_apply s₁
      have hss : (ss.map eSort).map eSort.symm = ss := by
        simp [List.map_map, Equiv.symm_comp_self]
      have hc : hp' = congrArg₂ List.cons hs hss := Subsingleton.elim _ _
      dsimp only [List.map]
      rw [hc, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons,
        castIdx_cons hs hss, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons]
      have hy : e s₁ (cast (congrArg F₁ hs)
          (((Equiv.cast (congrArg F₂ (eSort.apply_symm_apply (eSort s₁)).symm)).trans
            (e (eSort.symm (eSort s₁))).symm) y)) = y := by
        rw [symmCarrier_aux eSort e hs (eSort.apply_symm_apply (eSort s₁)) y]; simp
      rw [hy]
      exact congrArg (HList.hcons y) (ih hss ys)

private theorem symmCarrier_ret_image {S₁ S₂ : Type u}
    {F₁ : S₁ → Type u} {F₂ : S₂ → Type u}
    (eSort : S₁ ≃ S₂) (e : ∀ s₁, F₁ s₁ ≃ F₂ (eSort s₁))
    {r₁ : S₁} {r₂ : S₂} (hr : eSort r₁ = r₂) (hr' : eSort.symm r₂ = r₁) (A : Set (F₁ r₁)) :
    (hr' ▸
      ((((Equiv.cast (congrArg F₂ (eSort.apply_symm_apply r₂).symm)).trans
        (e (eSort.symm r₂)).symm)) ''
          (hr ▸ (e r₁ '' A) : Set (F₂ r₂))) : Set (F₁ r₁)) = A := by
  subst hr
  have himg :
      (((Equiv.cast (congrArg F₂ (eSort.apply_symm_apply (eSort r₁)).symm)).trans
        (e (eSort.symm (eSort r₁))).symm) '' (e r₁ '' A)) =
      (fun x : F₁ r₁ ↦ cast (congrArg F₁ hr'.symm) x) '' A := by
    rw [Set.image_image]; refine Set.image_congr fun x _ ↦ ?_
    rw [symmCarrier_aux eSort e hr' (eSort.apply_symm_apply (eSort r₁)) (e r₁ x)]; simp
  change (hr' ▸
      ((((Equiv.cast (congrArg F₂ (eSort.apply_symm_apply (eSort r₁)).symm)).trans
        (e (eSort.symm (eSort r₁))).symm)) '' (e r₁ '' A)) : Set (F₁ r₁)) = A
  rw [himg]
  have hcast : ∀ {r t : S₁} (hs : t = r) (B : Set (F₁ r)),
      (hs ▸ ((fun x : F₁ r ↦ cast (congrArg F₁ hs.symm) x) '' B) : Set (F₁ r)) = B := by
    intro r t hs B; subst hs; simp
  exact hcast hr' A

private theorem evalAux_castSort {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M)
    {ex mu : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (h : s₂ = s₁) (ψ : Pattern sig ex mu s₁) :
    evalAux M ρ benvE benvS (h ▸ ψ : Pattern sig ex mu s₂) =
      (h ▸ evalAux M ρ benvE benvS ψ : Set (M.carrier s₂)) := by cases h; rfl

private theorem evalListAux_castIdx {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M)
    {ex mu l₁ l₂ : List sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (h : l₁ = l₂) (φs : PatternList sig ex mu l₁) :
    evalListAux M ρ benvE benvS (PatternList.castIdx h φs) =
      HList.castIdx h (evalListAux M ρ benvE benvS φs) := by cases h; rfl

end CastAndHListHelpers

/-! ### Model equivalence and model partial-order embeddings -/

/-- Equivalence between two matching logic models `M₁` and `M₂` over equivalent signatures
`E : SigEquiv sig₁ sig₂`, consisting of sort-indexed carrier equivalences commuting with polyadic
symbol interpretations while omitting agreement on `inh`. -/
structure ModelEquiv {sig₁ sig₂ : Signature.{u}} (E : SigEquiv sig₁ sig₂)
    (M₁ : Model sig₁) (M₂ : Model sig₂) : Type u where
  /-- Sort-indexed carrier equivalence between `M₁` and `M₂` along `E.sortEquiv`. -/
  carrierEquiv : ∀ s : sig₁.Sorts, M₁.carrier s ≃ M₂.carrier (E.sortEquiv s)
  /-- Polyadic symbol interpretations commute with `carrierEquiv` on argument tuples and return
  subsets. -/
  app_eq :
    ∀ (σ : sig₁.Symb) (xs : HList M₁.carrier (sig₁.params σ)),
      (E.ret_eq σ ▸ (carrierEquiv (sig₁.ret σ) '' M₁.app σ xs)) =
        M₂.app (E.symbEquiv σ)
          (HList.castIdx (E.params_eq σ)
            ((HList.mapMoveEquiv M₂.carrier E.sortEquiv (sig₁.params σ)).symm
              (xs.map fun s ↦ carrierEquiv s)))

/-- Reflexive model equivalence on `M` over `SigEquiv.refl sig`. -/
@[expose] def ModelEquiv.refl {sig : Signature.{u}} (M : Model sig) :
    ModelEquiv (SigEquiv.refl sig) M M where
  carrierEquiv _ := Equiv.refl _
  app_eq := by
    intro σ xs
    exact refl_app_eq M.carrier sig.params sig.ret M.app σ
      ((SigEquiv.refl sig).ret_eq σ) ((SigEquiv.refl sig).params_eq σ) xs

@[simp] theorem ModelEquiv.refl_carrierEquiv {sig : Signature.{u}} (M : Model sig)
    (s : sig.Sorts) :
    (ModelEquiv.refl M).carrierEquiv s = Equiv.refl (M.carrier s) := by rfl

private theorem modelEquiv_symm_app {sig₁ sig₂ : Signature.{u}} {E : SigEquiv sig₁ sig₂}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (EM : ModelEquiv E M₁ M₂)
    {σ₁ τ₁ : sig₁.Symb} {σ₂ : sig₂.Symb}
    (hσ : E.symbEquiv σ₁ = σ₂) (hτ₁ : τ₁ = σ₁)
    (hret' : E.sortEquiv.symm (sig₂.ret σ₂) = sig₁.ret τ₁)
    (hpar' : (sig₂.params σ₂).map E.sortEquiv.symm = sig₁.params τ₁)
    (ys : HList M₂.carrier (sig₂.params σ₂)) :
    (hret' ▸
      ((((Equiv.cast (congrArg M₂.carrier (E.sortEquiv.apply_symm_apply (sig₂.ret σ₂)).symm)).trans
        (EM.carrierEquiv (E.sortEquiv.symm (sig₂.ret σ₂))).symm)) '' M₂.app σ₂ ys) :
      Set (M₁.carrier (sig₁.ret τ₁))) =
    M₁.app τ₁
      (HList.castIdx hpar'
        ((HList.mapMoveEquiv M₁.carrier E.sortEquiv.symm (sig₂.params σ₂)).symm
          (ys.map fun s₂ ↦
            ((Equiv.cast (congrArg M₂.carrier (E.sortEquiv.apply_symm_apply s₂).symm)).trans
              (EM.carrierEquiv (E.sortEquiv.symm s₂)).symm)))) := by
  subst hσ; subst hτ₁
  let xs : HList M₁.carrier (sig₁.params τ₁) :=
    HList.castIdx hpar'
      ((HList.mapMoveEquiv M₁.carrier E.sortEquiv.symm (sig₂.params (E.symbEquiv τ₁))).symm
        (ys.map fun s₂ ↦
          ((Equiv.cast (congrArg M₂.carrier (E.sortEquiv.apply_symm_apply s₂).symm)).trans
            (EM.carrierEquiv (E.sortEquiv.symm s₂)).symm)))
  have hys := symmCarrier_hlist_roundtrip E.sortEquiv EM.carrierEquiv (E.params_eq τ₁) hpar' ys
  have happ := EM.app_eq τ₁ xs
  rw [hys] at happ; rw [← happ]
  exact symmCarrier_ret_image E.sortEquiv EM.carrierEquiv (E.ret_eq τ₁) hret' (M₁.app τ₁ xs)

/-- Symmetric inverse of a model equivalence `EM : ModelEquiv E M₁ M₂` over `E.symm`. -/
@[expose] def ModelEquiv.symm {sig₁ sig₂ : Signature.{u}} {E : SigEquiv sig₁ sig₂}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (EM : ModelEquiv E M₁ M₂) :
    ModelEquiv E.symm M₂ M₁ where
  carrierEquiv s₂ :=
    (Equiv.cast (congrArg M₂.carrier (E.sortEquiv.apply_symm_apply s₂).symm)).trans
      (EM.carrierEquiv (E.sortEquiv.symm s₂)).symm
  app_eq := by
    intro σ₂ ys
    exact modelEquiv_symm_app EM
      (E.symbEquiv.apply_symm_apply σ₂) rfl (E.symm.ret_eq σ₂) (E.symm.params_eq σ₂) ys

/-- Transitive composition of model equivalences along `E₁₂.trans E₂₃`. -/
@[expose] def ModelEquiv.trans {sig₁ sig₂ sig₃ : Signature.{u}}
    {E₁₂ : SigEquiv sig₁ sig₂} {E₂₃ : SigEquiv sig₂ sig₃}
    {M₁ : Model sig₁} {M₂ : Model sig₂} {M₃ : Model sig₃}
    (EM₁₂ : ModelEquiv E₁₂ M₁ M₂) (EM₂₃ : ModelEquiv E₂₃ M₂ M₃) :
    ModelEquiv (E₁₂.trans E₂₃) M₁ M₃ where
  carrierEquiv s := (EM₁₂.carrierEquiv s).trans (EM₂₃.carrierEquiv (E₁₂.sortEquiv s))
  app_eq := by
    intro σ xs
    have h₂₃ := EM₂₃.app_eq (E₁₂.symbEquiv σ)
      (HList.castIdx (E₁₂.params_eq σ)
        ((HList.mapMoveEquiv M₂.carrier E₁₂.sortEquiv (sig₁.params σ)).symm
          (xs.map fun s ↦ EM₁₂.carrierEquiv s)))
    rw [← EM₁₂.app_eq σ xs, castSort_image_comp E₁₂.sortEquiv E₂₃.sortEquiv
      EM₁₂.carrierEquiv EM₂₃.carrierEquiv (E₁₂.ret_eq σ) (E₂₃.ret_eq (E₁₂.symbEquiv σ))
      ((E₁₂.trans E₂₃).ret_eq σ) (M₁.app σ xs)] at h₂₃
    exact h₂₃.trans (congrArg (M₃.app ((E₁₂.trans E₂₃).symbEquiv σ))
      (castIdx_mapMoveEquiv_symm_comp E₁₂.sortEquiv E₂₃.sortEquiv
        EM₁₂.carrierEquiv EM₂₃.carrierEquiv (E₁₂.params_eq σ)
        (E₂₃.params_eq (E₁₂.symbEquiv σ)) ((E₁₂.trans E₂₃).params_eq σ) xs))

/-- Model-order embedding from `M₁ : Model sig₁` into `M : Model sig` along a signature-order
witness `H : SigLe sig₁ sig`, equipping each sort of `sig₁` with a carrier equivalence to its
image sort in `M` that commutes with all symbol interpretations of `sig₁`. -/
structure ModelLe {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (M₁ : Model sig₁) (M : Model sig) : Type u where
  /-- Sort-indexed carrier equivalence between `M₁.carrier s` and
  `M.carrier (H.sortPartial.toFun s)`. -/
  carrierEquiv : ∀ s : sig₁.Sorts, M₁.carrier s ≃ M.carrier (H.sortPartial.toFun s)
  /-- Symbol interpretations of `M₁` commute with `carrierEquiv` on argument tuples and return
  subsets. -/
  app_eq :
    ∀ (σ : sig₁.Symb) (xs : HList M₁.carrier (sig₁.params σ)),
      (H.ret_eq σ ▸ (carrierEquiv (sig₁.ret σ) '' M₁.app σ xs)) =
        M.app (H.symbPartial.toFun σ)
          (HList.castIdx (H.params_eq σ)
            ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ)).symm
              (xs.map fun s ↦ carrierEquiv s)))

/-- Reflexive model-order witness on `M` along `SigLe.refl sig`. -/
@[expose] def ModelLe.refl {sig : Signature.{u}} (M : Model sig) :
    ModelLe (SigLe.refl sig) M M where
  carrierEquiv _ := Equiv.refl _
  app_eq := by
    intro σ xs
    exact refl_app_eq M.carrier sig.params sig.ret M.app σ
      ((SigLe.refl sig).ret_eq σ) ((SigLe.refl sig).params_eq σ) xs

@[simp] theorem ModelLe.refl_carrierEquiv {sig : Signature.{u}} (M : Model sig)
    (s : sig.Sorts) :
    (ModelLe.refl M).carrierEquiv s = Equiv.refl (M.carrier s) := by rfl

/-- Transitive composition of model-order embeddings along `H₁₂.trans H₂₃`. -/
@[expose] def ModelLe.trans {sig₁ sig₂ sig₃ : Signature.{u}}
    {H₁₂ : SigLe sig₁ sig₂} {H₂₃ : SigLe sig₂ sig₃}
    {M₁ : Model sig₁} {M₂ : Model sig₂} {M₃ : Model sig₃}
    (HM₁₂ : ModelLe H₁₂ M₁ M₂) (HM₂₃ : ModelLe H₂₃ M₂ M₃) :
    ModelLe (H₁₂.trans H₂₃) M₁ M₃ where
  carrierEquiv s :=
    (HM₁₂.carrierEquiv s).trans (HM₂₃.carrierEquiv (H₁₂.sortPartial.toFun s))
  app_eq := by
    intro σ xs
    have h₂₃ := HM₂₃.app_eq (H₁₂.symbPartial.toFun σ)
      (HList.castIdx (H₁₂.params_eq σ)
        ((HList.mapMoveEquiv M₂.carrier H₁₂.sortPartial.toFun (sig₁.params σ)).symm
          (xs.map fun s ↦ HM₁₂.carrierEquiv s)))
    rw [← HM₁₂.app_eq σ xs, castSort_image_comp H₁₂.sortPartial.toFun H₂₃.sortPartial.toFun
      HM₁₂.carrierEquiv HM₂₃.carrierEquiv (H₁₂.ret_eq σ) (H₂₃.ret_eq (H₁₂.symbPartial.toFun σ))
      ((H₁₂.trans H₂₃).ret_eq σ) (M₁.app σ xs)] at h₂₃
    exact h₂₃.trans (congrArg (M₃.app ((H₁₂.trans H₂₃).symbPartial.toFun σ))
      (castIdx_mapMoveEquiv_symm_comp H₁₂.sortPartial.toFun H₂₃.sortPartial.toFun
        HM₁₂.carrierEquiv HM₂₃.carrierEquiv (H₁₂.params_eq σ)
        (H₂₃.params_eq (H₁₂.symbPartial.toFun σ)) ((H₁₂.trans H₂₃).params_eq σ) xs))

/-- Signature-order witness induced by a signature equivalence `E : SigEquiv sig₁ sig₂`. -/
@[expose] def SigEquiv.toSigLe {sig₁ sig₂ : Signature.{u}} (E : SigEquiv sig₁ sig₂) :
    SigLe sig₁ sig₂ :=
  SigLe.ofEmbedding (PartialIso.ofEquiv E.sortEquiv) (PartialIso.ofEquiv E.symbEquiv)
    E.evEquiv E.svEquiv E.params_eq E.ret_eq

/-- Every model equivalence `ModelEquiv E M₁ M₂` induces a model-order embedding along
`E.toSigLe`. -/
@[expose] def ModelLe.ofModelEquiv {sig₁ sig₂ : Signature.{u}} {E : SigEquiv sig₁ sig₂}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (EM : ModelEquiv E M₁ M₂) :
    ModelLe E.toSigLe M₁ M₂ where
  carrierEquiv := EM.carrierEquiv
  app_eq := by
    intro σ xs
    have hret : E.toSigLe.ret_eq σ = E.ret_eq σ := Subsingleton.elim _ _
    have hpar : E.toSigLe.params_eq σ = E.params_eq σ := Subsingleton.elim _ _
    change (E.toSigLe.ret_eq σ ▸ (EM.carrierEquiv (sig₁.ret σ) '' M₁.app σ xs) :
        Set (M₂.carrier (sig₂.ret (E.symbEquiv σ)))) =
      M₂.app (E.symbEquiv σ)
        (HList.castIdx (E.toSigLe.params_eq σ)
          ((HList.mapMoveEquiv M₂.carrier E.sortEquiv (sig₁.params σ)).symm
            (xs.map fun s ↦ EM.carrierEquiv s)))
    rw [hret, hpar]; exact EM.app_eq σ xs

/-! ### Valuation unlifting and the impossibility of lifting valuations via a partial isomorphism -/

/-- Unlift a variable valuation `ρ : Valuation sig M` along `HM : ModelLe H M₁ M` to a valuation in
`M₁` over `sig₁`, pulling back free element and set variables along `H.evEquiv`, `H.svEquiv`, and
`(HM.carrierEquiv s).symm`. -/
@[expose] def unliftValuation {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M)
    (ρ : Valuation sig M) : Valuation sig₁ M₁ where
  evarVal s x :=
    (HM.carrierEquiv s).symm (ρ.evarVal (H.sortPartial.toFun s) (H.evEquiv s x))
  svarVal s X :=
    (HM.carrierEquiv s).symm '' ρ.svarVal (H.sortPartial.toFun s) (H.svEquiv s X)

section UnliftValuationAPI
variable {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig} {M₁ : Model sig₁} {M : Model sig}

/-- Element-variable component of `unliftValuation`. -/
@[simp] theorem unliftValuation_evarVal (HM : ModelLe H M₁ M) (ρ : Valuation sig M)
    (s : sig₁.Sorts) (x : sig₁.EV s) :
    (unliftValuation HM ρ).evarVal s x =
      (HM.carrierEquiv s).symm (ρ.evarVal (H.sortPartial.toFun s) (H.evEquiv s x)) := by rfl

/-- Set-variable component of `unliftValuation`. -/
@[simp] theorem unliftValuation_svarVal (HM : ModelLe H M₁ M) (ρ : Valuation sig M)
    (s : sig₁.Sorts) (X : sig₁.SV s) :
    (unliftValuation HM ρ).svarVal s X =
      (HM.carrierEquiv s).symm '' ρ.svarVal (H.sortPartial.toFun s) (H.svEquiv s X) := by rfl

private def extendValuationByInh (HM : ModelLe H M₁ M) (ρ₁ : Valuation sig₁ M₁) :
    Valuation sig M where
  evarVal s' y :=
    match hs : H.sortPartial.invFun s' with
    | some s =>
        let heq := H.sortPartial.right_inv s' s hs
        cast (congrArg M.carrier heq)
          (HM.carrierEquiv s (ρ₁.evarVal s
            ((H.evEquiv s).symm (cast (congrArg sig.EV heq.symm) y))))
    | none => M.inh s'
  svarVal s' Y :=
    match hs : H.sortPartial.invFun s' with
    | some s =>
        let heq := H.sortPartial.right_inv s' s hs
        heq ▸ (HM.carrierEquiv s '' ρ₁.svarVal s
          ((H.svEquiv s).symm (cast (congrArg sig.SV heq.symm) Y)))
    | none => ∅

/-- Valuation unlifting `unliftValuation HM` is surjective for every `HM : ModelLe H M₁ M`, using
`M.inh` on element variables of sorts outside the image of `H.sortPartial`. -/
theorem unliftValuation_surjective (HM : ModelLe H M₁ M) :
    Function.Surjective (unliftValuation HM) := by
  intro ρ₁; refine ⟨extendValuationByInh HM ρ₁, ?_⟩; ext s x
  · dsimp [unliftValuation, extendValuationByInh]; split
    · rename_i s₀ hs₀
      have hs : s₀ = s := by rw [H.sortPartial.left_inv s] at hs₀; exact (Option.some.inj hs₀).symm
      subst hs; simp
    · rename_i hs₀; rw [H.sortPartial.left_inv s] at hs₀; cases hs₀
  · rename_i c
    change c ∈ (HM.carrierEquiv s).symm '' ((extendValuationByInh HM ρ₁).svarVal
        (H.sortPartial.toFun s) (H.svEquiv s x)) ↔ c ∈ ρ₁.svarVal s x
    dsimp [extendValuationByInh]; split
    · rename_i s₀ hs₀
      have hs : s₀ = s := by rw [H.sortPartial.left_inv s] at hs₀; exact (Option.some.inj hs₀).symm
      subst hs; simp
    · rename_i hs₀; rw [H.sortPartial.left_inv s] at hs₀; cases hs₀

/-- Whenever `sig` possesses a sort `s₀` outside the image of `H.sortPartial` (`invFun s₀ = none`)
carrying either an element variable with a nontrivial carrier `M.carrier s₀` or any set variable,
`unliftValuation HM` is not injective because valuations differing solely at `s₀` collapse to the
same unlifted valuation. -/
theorem unliftValuation_not_injective_of_outside_sort (HM : ModelLe H M₁ M)
    {s₀ : sig.Sorts} (hs₀ : H.sortPartial.invFun s₀ = none)
    (hvars : (Nonempty (sig.EV s₀) ∧ Nontrivial (M.carrier s₀)) ∨ Nonempty (sig.SV s₀)) :
    ¬ Function.Injective (unliftValuation HM) := by
  intro hinj
  have hne_sort : ∀ s : sig₁.Sorts, H.sortPartial.toFun s ≠ s₀ := by
    intro s heq; have h := H.sortPartial.left_inv s; rw [heq, hs₀] at h; cases h
  let ρ₀ : Valuation sig M := { evarVal := fun s _ ↦ M.inh s, svarVal := fun _ _ ↦ ∅ }
  rcases hvars with ⟨⟨x₀⟩, _⟩ | ⟨⟨X₀⟩⟩
  · rcases exists_pair_ne (M.carrier s₀) with ⟨c₁, c₂, hc⟩
    let ρa := ρ₀.updateEV x₀ c₁; let ρb := ρ₀.updateEV x₀ c₂
    have hunl : unliftValuation HM ρa = unliftValuation HM ρb := by
      ext s x
      · simp only [unliftValuation_evarVal, ρa, ρb,
          Valuation.updateEV_evarVal_of_sort_ne _ _ _ _ (hne_sort s)]
      · rfl
    exact hc (by simpa [ρa, ρb] using congrArg (fun ρ ↦ ρ.evarVal s₀ x₀) (hinj hunl))
  · let ρa := ρ₀.updateSV X₀ ∅; let ρb := ρ₀.updateSV X₀ Set.univ
    have hunl : unliftValuation HM ρa = unliftValuation HM ρb := by
      ext s x
      · rfl
      · simp only [unliftValuation_svarVal, ρa, ρb,
          Valuation.updateSV_svarVal_of_sort_ne _ _ _ _ (hne_sort s)]
    have hset : (∅ : Set (M.carrier s₀)) = Set.univ := by
      simpa [ρa, ρb] using congrArg (fun ρ ↦ ρ.svarVal s₀ X₀) (hinj hunl)
    have hmem : M.inh s₀ ∈ (∅ : Set (M.carrier s₀)) := by rw [hset]; exact Set.mem_univ _
    exact hmem

/-- Impossibility of lifting valuations via a partial-isomorphism inverse: whenever `sig` has a
sort `s₀` outside `sig₁` (`H.sortPartial.invFun s₀ = none`) with either an element variable over a
nontrivial carrier or a set variable, no candidate partial inverse
`g : Valuation sig₁ M₁ → Option (Valuation sig M)` can satisfy the `left_inv` retraction law
`∀ ρ, g (unliftValuation HM ρ) = some ρ`. -/
theorem no_valuation_partialIso_of_outside_sort (HM : ModelLe H M₁ M)
    {s₀ : sig.Sorts} (hs₀ : H.sortPartial.invFun s₀ = none)
    (hvars : (Nonempty (sig.EV s₀) ∧ Nontrivial (M.carrier s₀)) ∨ Nonempty (sig.SV s₀))
    (g : Valuation sig₁ M₁ → Option (Valuation sig M)) :
    ¬ ∀ ρ : Valuation sig M, g (unliftValuation HM ρ) = some ρ := by
  intro (hg : ∀ ρ : Valuation sig M, g (unliftValuation HM ρ) = some ρ)
  refine unliftValuation_not_injective_of_outside_sort HM hs₀ hvars fun ρa ρb heq ↦ ?_
  exact Option.some.inj (by rw [← hg ρa, heq, hg ρb])

/-- Corollary phrased directly on `PartialIso`: under the hypotheses of
`no_valuation_partialIso_of_outside_sort`, no `PartialIso (Valuation sig M) (Valuation sig₁ M₁)` has
forward map `unliftValuation HM`. -/
theorem not_exists_partialIso_unliftValuation (HM : ModelLe H M₁ M)
    {s₀ : sig.Sorts} (hs₀ : H.sortPartial.invFun s₀ = none)
    (hvars : (Nonempty (sig.EV s₀) ∧ Nontrivial (M.carrier s₀)) ∨ Nonempty (sig.SV s₀)) :
    ¬ ∃ P : PartialIso (Valuation sig M) (Valuation sig₁ M₁), P.toFun = unliftValuation HM := by
  rintro ⟨P, hP⟩
  exact no_valuation_partialIso_of_outside_sort HM hs₀ hvars P.invFun (fun ρ ↦ hP ▸ P.left_inv ρ)

end UnliftValuationAPI

/-! ### Fundamental pattern-evaluation and conservativity theorems along `ModelLe` -/

/-- Extended polyadic symbol application `appExt` commutes with `HM.carrierEquiv` along
`HM : ModelLe H M₁ M`. -/
theorem ModelLe.appExt_eq {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M)
    (σ : sig₁.Symb) (As₁ : HList (fun r ↦ Set (M₁.carrier r)) (sig₁.params σ)) :
    (H.ret_eq σ ▸ (HM.carrierEquiv (sig₁.ret σ) '' M₁.appExt σ As₁) :
      Set (M.carrier (sig.ret (H.symbPartial.toFun σ)))) =
      M.appExt (H.symbPartial.toFun σ)
        (HList.castIdx (H.params_eq σ)
          ((HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun
            (sig₁.params σ)).symm
            (As₁.map fun r A ↦ HM.carrierEquiv r '' A))) := by
  let eTuple :
      HList M₁.carrier (sig₁.params σ) ≃
        HList M.carrier (sig.params (H.symbPartial.toFun σ)) :=
    (HList.equivMap HM.carrierEquiv (sig₁.params σ)).trans
      (((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ)).symm).trans
        (HList.castIdx (H.params_eq σ)))
  let As : HList (fun s' ↦ Set (M.carrier s')) (sig.params (H.symbPartial.toFun σ)) :=
    HList.castIdx (H.params_eq σ)
      ((HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun
        (sig₁.params σ)).symm (As₁.map fun r A ↦ HM.carrierEquiv r '' A))
  have hmem_tuple : ∀ as : HList M₁.carrier (sig₁.params σ),
      HList.memSet (eTuple as) As ↔ HList.memSet as As₁ := by
    intro as; dsimp [eTuple, As]
    rw [HList.memSet_castIdx, HList.memSet_mapMoveEquiv_symm, HList.equivMap_eq_map,
      HList.memSet_map_image_equiv HM.carrierEquiv, HList.map_comp,
      (HList.map_congr as (fun s a ↦ (HM.carrierEquiv s).symm_apply_apply a)).trans
        (HList.map_id as)]
  have happ_tuple : ∀ as : HList M₁.carrier (sig₁.params σ),
      M.app (H.symbPartial.toFun σ) (eTuple as) =
        (H.ret_eq σ ▸ (HM.carrierEquiv (sig₁.ret σ) '' M₁.app σ as) :
          Set (M.carrier (sig.ret (H.symbPartial.toFun σ)))) :=
    fun as ↦ (HM.app_eq σ as).symm
  have hcast_mem :
      ∀ (t : sig.Sorts) (hr : H.sortPartial.toFun (sig₁.ret σ) = t) (z : M.carrier t),
        z ∈ (hr ▸ (HM.carrierEquiv (sig₁.ret σ) '' M₁.appExt σ As₁) : Set (M.carrier t)) ↔
          ∃ as, HList.memSet as As₁ ∧
            z ∈ (hr ▸ (HM.carrierEquiv (sig₁.ret σ) '' M₁.app σ as) : Set (M.carrier t)) := by
    intro t hr z; subst hr; simp only [Set.mem_image, mem_appExt_iff]
    exact ⟨fun ⟨x, ⟨as, has, hx⟩, hxz⟩ ↦ ⟨as, has, ⟨x, hx, hxz⟩⟩,
      fun ⟨as, has, ⟨x, hx, hxz⟩⟩ ↦ ⟨x, ⟨as, has, hx⟩, hxz⟩⟩
  ext y; rw [hcast_mem _ (H.ret_eq σ) y, mem_appExt_iff]
  refine ⟨fun ⟨as, has, hy⟩ ↦ ⟨eTuple as, (hmem_tuple as).mpr has, (happ_tuple as).symm ▸ hy⟩, ?_⟩
  rintro ⟨bs, hbs, hy⟩
  let as := eTuple.symm bs
  have hbs_eq : bs = eTuple as := (eTuple.apply_symm_apply bs).symm
  rw [hbs_eq] at hbs hy
  exact ⟨as, (hmem_tuple as).mp hbs, happ_tuple as ▸ hy⟩

mutual

/-- Structural evaluation `evalAux` of a lifted pattern `lift H φ` under valuation `ρ` and bound
environments `benvE`, `benvS` equals the image under `HM.carrierEquiv s` of evaluating `φ` in `M₁`
under `unliftValuation HM ρ` and source bound environments `benvE₁`, `benvS₁`. -/
theorem evalAux_lift_eq_image {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M) (ρ : Valuation sig M) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (benvE₁ : ∀ r, In r ex → Option (M₁.carrier r)) →
      (benvS₁ : ∀ r, In r mu → Option (Set (M₁.carrier r))) →
      (benvE : ∀ r', In r' (ex.map H.sortPartial.toFun) → Option (M.carrier r')) →
      (benvS : ∀ r', In r' (mu.map H.sortPartial.toFun) → Option (Set (M.carrier r'))) →
      (∀ r (i : In r ex),
        benvE (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvE₁ r i).map (HM.carrierEquiv r)) →
      (∀ r (i : In r mu),
        benvS (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvS₁ r i).map (fun A ↦ HM.carrierEquiv r '' A)) →
      (φ : Pattern sig₁ ex mu s) →
      evalAux M ρ benvE benvS (lift H φ) =
        HM.carrierEquiv s '' evalAux M₁ (unliftValuation HM ρ) benvE₁ benvS₁ φ
  | _, _, _, _, _, _, _, _, _, .fevar _ => by simp
  | _, _, _, _, _, _, _, _, _, .fsvar _ => by simp
  | _, _, s, benvE₁, _, benvE, _, hbE, _, .bevar i => by
      simp only [lift_bevar, evalAux_bevar, hbE s i]; cases benvE₁ s i <;> simp
  | _, _, s, _, benvS₁, _, benvS, _, hbS, .bsvar i => by
      simp only [lift_bsvar, evalAux_bsvar, hbS s i]; cases benvS₁ s i <;> simp
  | _, _, _, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .app σ₁ args => by
      simp only [lift_app, evalAux_app]
      rw [evalAux_castSort M ρ benvE benvS (H.ret_eq σ₁), evalAux_app,
        evalListAux_castIdx M ρ benvE benvS (H.params_eq σ₁),
        evalListAux_liftList_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS args,
        ← HM.appExt_eq σ₁ (evalListAux M₁ (unliftValuation HM ρ) benvE₁ benvS₁ args)]
      have hcancel :
          ∀ {t₁ t₂ : sig.Sorts} (hr : t₁ = t₂) (S : Set (M.carrier t₁)),
            (hr ▸ (hr ▸ S : Set (M.carrier t₂)) : Set (M.carrier t₁)) = S := by
        intro t₁ t₂ hr S; cases hr; rfl
      exact hcancel (H.ret_eq σ₁) _
  | _, _, _, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .not φ => by
      simp only [lift_not, evalAux_not,
        evalAux_lift_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS φ]
      ext y; simp
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .and φ₁ φ₂ => by
      simp only [lift_and, evalAux_and,
        evalAux_lift_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS φ₁,
        evalAux_lift_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS φ₂]
      exact (Set.image_inter (HM.carrierEquiv s).injective).symm
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .exists_ s' φ => by
      simp only [lift_exists, evalAux_exists]
      have ih_c : ∀ c : M₁.carrier s',
          evalAux M ρ (consBEnv (some (HM.carrierEquiv s' c)) benvE) benvS (lift H φ) =
            HM.carrierEquiv s ''
              evalAux M₁ (unliftValuation HM ρ) (consBEnv (some c) benvE₁) benvS₁ φ :=
        fun c ↦ evalAux_lift_eq_image HM ρ
          (consBEnv (some c) benvE₁) benvS₁
          (consBEnv (some (HM.carrierEquiv s' c)) benvE) benvS
          (fun r i ↦ by cases i with | inEq => rfl | inCons j => exact hbE r j) hbS φ
      ext y; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨d, hy⟩
        let c := (HM.carrierEquiv s').symm d
        have hd : d = HM.carrierEquiv s' c := ((HM.carrierEquiv s').apply_symm_apply d).symm
        rw [hd, ih_c c] at hy; rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, ⟨c, hx⟩, rfl⟩
      · rintro ⟨x, ⟨c, hx⟩, hy⟩
        subst hy; exact ⟨HM.carrierEquiv s' c, by rw [ih_c c]; exact ⟨x, hx, rfl⟩⟩
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .mu φ => by
      simp only [lift_mu, evalAux_mu]
      refine Equiv.image_lfpSet (HM.carrierEquiv s)
        (fun A ↦ evalAux M₁ (unliftValuation HM ρ) benvE₁ (consBEnv (some A) benvS₁) φ)
        (fun B ↦ evalAux M ρ benvE (consBEnv (some B) benvS) (lift H φ)) (fun B ↦ ?_)
      exact evalAux_lift_eq_image HM ρ
        benvE₁ (consBEnv (some ((HM.carrierEquiv s).symm '' B)) benvS₁)
        benvE (consBEnv (some B) benvS) hbE
        (fun r i ↦ by
          cases i with
          | inEq => simp [(HM.carrierEquiv s).image_symm_image B]
          | inCons j => exact hbS r j) φ

/-- Structural evaluation `evalListAux` of a lifted argument pattern list `liftList H args` equals
the fiberwise `HM.carrierEquiv` image of `evalListAux` in `M₁` transported via
`(HList.mapMoveEquiv _ H.sortPartial.toFun xs).symm`. -/
theorem evalListAux_liftList_eq_image {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M) (ρ : Valuation sig M) :
    {ex mu xs : List sig₁.Sorts} →
      (benvE₁ : ∀ r, In r ex → Option (M₁.carrier r)) →
      (benvS₁ : ∀ r, In r mu → Option (Set (M₁.carrier r))) →
      (benvE : ∀ r', In r' (ex.map H.sortPartial.toFun) → Option (M.carrier r')) →
      (benvS : ∀ r', In r' (mu.map H.sortPartial.toFun) → Option (Set (M.carrier r'))) →
      (∀ r (i : In r ex),
        benvE (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvE₁ r i).map (HM.carrierEquiv r)) →
      (∀ r (i : In r mu),
        benvS (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvS₁ r i).map (fun A ↦ HM.carrierEquiv r '' A)) →
      (args : PatternList sig₁ ex mu xs) →
      evalListAux M ρ benvE benvS (liftList H args) =
        (HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun xs).symm
          ((evalListAux M₁ (unliftValuation HM ρ) benvE₁ benvS₁ args).map
            fun r A ↦ HM.carrierEquiv r '' A)
  | _, _, _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .cons φ φs => by
      simp only [liftList_cons, evalListAux_cons, HList.map_hcons,
        HList.mapMoveEquiv_symm_apply_hcons]
      exact congrArg₂ (HList.hcons (F := fun s' ↦ Set (M.carrier s')))
        (evalAux_lift_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS φ)
        (evalListAux_liftList_eq_image HM ρ benvE₁ benvS₁ benvE benvS hbE hbS φs)

end

/-- Evaluating a lifted pattern `lift H φ` in `M` under valuation `ρ` equals the image under
`HM.carrierEquiv s` of evaluating `φ` in `M₁` under `unliftValuation HM ρ`. -/
theorem eval_lift_eq_image {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M)
    (ρ : Valuation sig M) {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    (φ : Pattern sig₁ ex mu s) :
    eval M ρ (lift H φ) = HM.carrierEquiv s '' eval M₁ (unliftValuation HM ρ) φ :=
  evalAux_lift_eq_image HM ρ (fun _ _ ↦ none) (fun _ _ ↦ none)
    (fun _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ

/-- If a closed pattern `φ` holds in `M₁`, then its lifted pattern `lift H φ` holds in `M` along
any `HM : ModelLe H M₁ M`. -/
theorem satisfiesPattern_lift {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M)
    {s : sig₁.Sorts} {φ : Pattern sig₁ [] [] s} (h : SatisfiesPattern M₁ φ) :
    SatisfiesPattern M (lift H φ) := by
  intro ρ; rw [eval_lift_eq_image HM ρ φ, h (unliftValuation HM ρ)]; ext y; simp

/-- Conservativity of closed-pattern satisfaction along `HM : ModelLe H M₁ M`: `lift H φ` holds in
`M` if and only if `φ` holds in `M₁`. -/
theorem satisfiesPattern_lift_iff {sig₁ sig : Signature.{u}} {H : SigLe sig₁ sig}
    {M₁ : Model sig₁} {M : Model sig} (HM : ModelLe H M₁ M)
    {s : sig₁.Sorts} (φ : Pattern sig₁ [] [] s) :
    SatisfiesPattern M (lift H φ) ↔ SatisfiesPattern M₁ φ := by
  refine ⟨fun h ρ₁ ↦ ?_, satisfiesPattern_lift HM⟩
  rcases unliftValuation_surjective HM ρ₁ with ⟨ρ, rfl⟩
  ext x
  simpa [eval_lift_eq_image HM ρ φ] using
    (by rw [h ρ]; trivial : HM.carrierEquiv s x ∈ eval M ρ (lift H φ))

/-! ### Gluable models and glued model construction -/

/-- Transport a heterogeneous tuple `HList M₁.carrier l₁` to `HList M₂.carrier l₂` across shared
parameter sort lists satisfying `l₁.map G.subSorts₁.toFun = l₂.map G.subSorts₂.toFun`, applying
`cAgree` entrywise. -/
@[expose] def transportSharedHList {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
    (G : Combinable sig₁ sig₂)
    (cAgree :
      ∀ (s : G.UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
        G.subSorts₁.invFun s = some s₁ → G.subSorts₂.invFun s = some s₂ →
          (M₁.carrier s₁ ≃ M₂.carrier s₂)) :
    {l₁ : List sig₁.Sorts} → {l₂ : List sig₂.Sorts} →
      l₁.map G.subSorts₁.toFun = l₂.map G.subSorts₂.toFun →
      HList M₁.carrier l₁ → HList M₂.carrier l₂
  | [], [], _, .hnil => .hnil
  | s₁ :: _, s₂ :: _, h, .hcons a as =>
      .hcons
        (cAgree (G.subSorts₁.toFun s₁) s₁ s₂ (G.subSorts₁.left_inv s₁)
          (by rw [(List.cons.inj h).1]; exact G.subSorts₂.left_inv s₂) a)
        (transportSharedHList G cAgree (List.cons.inj h).2 as)

/-- Empty-tuple reduction for `transportSharedHList`. -/
@[simp] theorem transportSharedHList_hnil {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Combinable sig₁ sig₂)
    (cAgree :
      ∀ s s₁ s₂, G.subSorts₁.invFun s = some s₁ → G.subSorts₂.invFun s = some s₂ →
        (M₁.carrier s₁ ≃ M₂.carrier s₂))
    (h : ([] : List sig₁.Sorts).map G.subSorts₁.toFun =
      ([] : List sig₂.Sorts).map G.subSorts₂.toFun) :
    transportSharedHList G cAgree h .hnil = .hnil := by rfl

/-- Non-empty-tuple reduction for `transportSharedHList`. -/
@[simp] theorem transportSharedHList_hcons {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Combinable sig₁ sig₂)
    (cAgree : ∀ s s₁ s₂, G.subSorts₁.invFun s = some s₁ → G.subSorts₂.invFun s = some s₂ →
      (M₁.carrier s₁ ≃ M₂.carrier s₂))
    {s₁ : sig₁.Sorts} {l₁ : List sig₁.Sorts} {s₂ : sig₂.Sorts} {l₂ : List sig₂.Sorts}
    (h : (s₁ :: l₁).map G.subSorts₁.toFun = (s₂ :: l₂).map G.subSorts₂.toFun)
    (a : M₁.carrier s₁) (as : HList M₁.carrier l₁) :
    transportSharedHList G cAgree h (.hcons a as) =
      .hcons (cAgree (G.subSorts₁.toFun s₁) s₁ s₂ (G.subSorts₁.left_inv s₁)
        (by rw [(List.cons.inj h).1]; exact G.subSorts₂.left_inv s₂) a)
        (transportSharedHList G cAgree (List.cons.inj h).2 as) := by rfl

/-- Witness that two models `M₁ : Model sig₁` and `M₂ : Model sig₂` can be glued into a composite
model over `combine combinable`, bundling a signature combinability witness `combinable`, carrier
equivalences `carrierAgree` on shared sorts, and equivariance `appAgree` of symbol interpretations
on shared symbols with respect to `carrierAgree` (omitting agreement on `inh`). -/
structure Gluable (sig₁ sig₂ : Signature.{u})
    (M₁ : Model sig₁) (M₂ : Model sig₂) : Type (u + 1) where
  /-- Underlying combinability witness for `sig₁` and `sig₂`. -/
  combinable : Combinable sig₁ sig₂
  /-- Carrier equivalence between `M₁.carrier s₁` and `M₂.carrier s₂` on shared sorts. -/
  carrierAgree : ∀ (s : combinable.UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
    combinable.subSorts₁.invFun s = some s₁ → combinable.subSorts₂.invFun s = some s₂ →
    (M₁.carrier s₁ ≃ M₂.carrier s₂)
  /-- Equivariant agreement of symbol interpretations `M₁.app σ₁` and `M₂.app σ₂` under
  `carrierAgree` on shared symbols. -/
  appAgree :
    ∀ (σ : combinable.UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb)
      (hσ₁ : combinable.subSymb₁.invFun σ = some σ₁)
      (hσ₂ : combinable.subSymb₂.invFun σ = some σ₂)
      (xs₁ : HList M₁.carrier (sig₁.params σ₁)),
      (carrierAgree (combinable.subSorts₁.toFun (sig₁.ret σ₁))
        (sig₁.ret σ₁) (sig₂.ret σ₂) (combinable.subSorts₁.left_inv _)
        (combinable.retAgree σ σ₁ σ₂ hσ₁ hσ₂ ▸ combinable.subSorts₂.left_inv _)) ''
          M₁.app σ₁ xs₁ =
      M₂.app σ₂ (transportSharedHList combinable carrierAgree
        (combinable.argsAgree σ σ₁ σ₂ hσ₁ hσ₂) xs₁)

/-- Canonical disjoint-union gluability witness for any pair of models `M₁ : Model sig₁` and
`M₂ : Model sig₂` over `defaultSum sig₁ sig₂`. -/
def defaultSumGluable {sig₁ sig₂ : Signature.{u}}
    (M₁ : Model sig₁) (M₂ : Model sig₂) : Gluable sig₁ sig₂ M₁ M₂ where
  combinable := defaultSum sig₁ sig₂
  carrierAgree s _ _ h₁ h₂ := False.elim (by cases s with | inl _ => cases h₂ | inr _ => cases h₁)
  appAgree := by intro σ _ _ h₁ h₂ _; cases σ with | inl _ => cases h₂ | inr _ => cases h₁

section CombineMHelpers
variable {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
  (G : Gluable sig₁ sig₂ M₁ M₂)

private theorem carrierAgree_congr_sort {u u' : G.combinable.UnitedSorts} (hu : u = u')
    {s₁ : sig₁.Sorts} {s₂ : sig₂.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun u = some s₁)
    (h₂ : G.combinable.subSorts₂.invFun u = some s₂)
    (h₁' : G.combinable.subSorts₁.invFun u' = some s₁)
    (h₂' : G.combinable.subSorts₂.invFun u' = some s₂) :
    G.carrierAgree u s₁ s₂ h₁ h₂ = G.carrierAgree u' s₁ s₂ h₁' h₂' := by subst hu; rfl

/-- Sort-indexed carrier family of the glued model `combineM G`, preferring `M₁.carrier` when
`G.combinable.subSorts₁.invFun` returns `some` and dispatching to `M₂.carrier` otherwise. -/
@[expose] def combineMCarrier (s : G.combinable.UnitedSorts) : Type u :=
  match h₁ : G.combinable.subSorts₁.invFun s with
  | some s₁ => M₁.carrier s₁
  | none =>
      M₂.carrier ((G.combinable.subSorts₂.invFun s).get
        (G.combinable.isSome_subSorts₂_of_none h₁))

/-- When `G.combinable.subSorts₁.invFun s = some s₁`, `combineMCarrier G s` equals
`M₁.carrier s₁`. -/
theorem combineMCarrier_of_sub₁ {s : G.combinable.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun s = some s₁) :
    combineMCarrier G s = M₁.carrier s₁ := by
  dsimp [combineMCarrier]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

/-- When `G.combinable.subSorts₁.invFun s = none` and `G.combinable.subSorts₂.invFun s = some s₂`,
`combineMCarrier G s` equals `M₂.carrier s₂`. -/
theorem combineMCarrier_of_none_of_sub₂ {s : G.combinable.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun s = none)
    (h₂ : G.combinable.subSorts₂.invFun s = some s₂) :
    combineMCarrier G s = M₂.carrier s₂ := by
  dsimp [combineMCarrier]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · simp [h₂]

/-- Carrier equivalence `M₁.carrier s₁ ≃ combineMCarrier G s` whenever
`G.combinable.subSorts₁.invFun s = some s₁`. -/
@[expose] def combineMCarrierEquivOfSub₁ {s : G.combinable.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun s = some s₁) :
    M₁.carrier s₁ ≃ combineMCarrier G s :=
  Equiv.cast (combineMCarrier_of_sub₁ G h₁).symm

/-- Carrier equivalence `M₂.carrier s₂ ≃ combineMCarrier G s` whenever
`G.combinable.subSorts₂.invFun s = some s₂`, routing through `(G.carrierAgree s s₁ s₂ h₁ h₂).symm`
on shared sorts and `Equiv.cast` on sorts exclusive to `sig₂`. -/
@[expose] def combineMCarrierEquivOfSub₂ {s : G.combinable.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.combinable.subSorts₂.invFun s = some s₂) :
    M₂.carrier s₂ ≃ combineMCarrier G s :=
  match h₁ : G.combinable.subSorts₁.invFun s with
  | some s₁ => (G.carrierAgree s s₁ s₂ h₁ h₂).symm.trans (combineMCarrierEquivOfSub₁ G h₁)
  | none => Equiv.cast (combineMCarrier_of_none_of_sub₂ G h₁ h₂).symm

/-- Left constituent carrier equivalence
`M₁.carrier s₁ ≃ combineMCarrier G (G.combinable.subSorts₁.toFun s₁)`. -/
@[expose] def combineMCarrierEquiv₁ (s₁ : sig₁.Sorts) :
    M₁.carrier s₁ ≃ combineMCarrier G (G.combinable.subSorts₁.toFun s₁) :=
  combineMCarrierEquivOfSub₁ G (G.combinable.subSorts₁.left_inv s₁)

/-- Right constituent carrier equivalence
`M₂.carrier s₂ ≃ combineMCarrier G (G.combinable.subSorts₂.toFun s₂)`. -/
@[expose] def combineMCarrierEquiv₂ (s₂ : sig₂.Sorts) :
    M₂.carrier s₂ ≃ combineMCarrier G (G.combinable.subSorts₂.toFun s₂) :=
  combineMCarrierEquivOfSub₂ G (G.combinable.subSorts₂.left_inv s₂)

private theorem combineMCarrierEquivOfSub₁_eq_trans {s : G.combinable.UnitedSorts}
    {s₁ : sig₁.Sorts} {s₂ : sig₂.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun s = some s₁)
    (h₂ : G.combinable.subSorts₂.invFun s = some s₂) :
    combineMCarrierEquivOfSub₁ G h₁ =
      (G.carrierAgree s s₁ s₂ h₁ h₂).trans (combineMCarrierEquivOfSub₂ G h₂) := by
  ext x; dsimp [combineMCarrierEquivOfSub₂]; split
  · rename_i s₁' h₁'
    have hs : s₁' = s₁ := by rw [h₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hs; have hh : h₁' = h₁ := Subsingleton.elim _ _; subst hh; simp
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

private theorem combineMCarrierEquiv₂_symm_cast_equiv₁
    {s₁ : sig₁.Sorts} {s₂ : sig₂.Sorts}
    (hs : G.combinable.subSorts₁.toFun s₁ = G.combinable.subSorts₂.toFun s₂)
    (a : M₁.carrier s₁) :
    (combineMCarrierEquiv₂ G s₂).symm
      (cast (congrArg (combineMCarrier G) hs) (combineMCarrierEquiv₁ G s₁ a)) =
    G.carrierAgree (G.combinable.subSorts₁.toFun s₁) s₁ s₂
      (G.combinable.subSorts₁.left_inv s₁)
      (by rw [hs]; exact G.combinable.subSorts₂.left_inv s₂) a := by
  have hcast_sub₂ :
      ∀ (u : G.combinable.UnitedSorts) (hu : u = G.combinable.subSorts₂.toFun s₂)
        (hu₂ : G.combinable.subSorts₂.invFun u = some s₂) (z : combineMCarrier G u),
        (combineMCarrierEquiv₂ G s₂).symm (cast (congrArg (combineMCarrier G) hu) z) =
          (combineMCarrierEquivOfSub₂ G hu₂).symm z := by intro u hu _ _; subst hu; rfl
  rw [hcast_sub₂ (G.combinable.subSorts₁.toFun s₁) hs
    (by rw [hs]; exact G.combinable.subSorts₂.left_inv s₂)]
  change (combineMCarrierEquivOfSub₂ G _).symm
      (combineMCarrierEquivOfSub₁ G (G.combinable.subSorts₁.left_inv s₁) a) = _
  rw [combineMCarrierEquivOfSub₁_eq_trans G (G.combinable.subSorts₁.left_inv s₁)
    (by rw [hs]; exact G.combinable.subSorts₂.left_inv s₂)]; simp

private theorem transportSharedHList_eq_combineMCarrier :
    ∀ {l₁ : List sig₁.Sorts} {l₂ : List sig₂.Sorts}
      (hl : l₁.map G.combinable.subSorts₁.toFun = l₂.map G.combinable.subSorts₂.toFun)
      (xs₁ : HList M₁.carrier l₁),
      ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun l₂
        (HList.castIdx hl
          ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun l₁).symm
            (xs₁.map fun s₁ ↦ combineMCarrierEquiv₁ G s₁)))).map
        fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm) =
      transportSharedHList G.combinable G.carrierAgree hl xs₁
  | [], [], _, .hnil => by rfl
  | s₁ :: l₁, s₂ :: l₂, hl, .hcons a as => by
    have hs : G.combinable.subSorts₁.toFun s₁ = G.combinable.subSorts₂.toFun s₂ :=
      (List.cons.inj hl).1
    have htail : l₁.map G.combinable.subSorts₁.toFun = l₂.map G.combinable.subSorts₂.toFun :=
      (List.cons.inj hl).2
    have hc : hl = congrArg₂ List.cons hs htail := Subsingleton.elim _ _
    rw [hc, HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons, castIdx_cons hs htail,
      HList.mapMoveEquiv_apply_hcons, HList.map_hcons, transportSharedHList_hcons]
    exact congrArg₂ (HList.hcons (F := M₂.carrier))
      (combineMCarrierEquiv₂_symm_cast_equiv₁ G hs a)
      (transportSharedHList_eq_combineMCarrier htail as)

private theorem shared_branch_eq {σ : G.combinable.UnitedSymb}
    {σ₁ : sig₁.Symb} {σ₂ : sig₂.Symb}
    (h₁ : G.combinable.subSymb₁.invFun σ = some σ₁)
    (h₂ : G.combinable.subSymb₂.invFun σ = some σ₂)
    {lp : List G.combinable.UnitedSorts} {ru : G.combinable.UnitedSorts}
    (hp₁ : lp = (sig₁.params σ₁).map G.combinable.subSorts₁.toFun)
    (hp₂ : lp = (sig₂.params σ₂).map G.combinable.subSorts₂.toFun)
    (hr₁ : ru = G.combinable.subSorts₁.toFun (sig₁.ret σ₁))
    (hr₂ : ru = G.combinable.subSorts₂.toFun (sig₂.ret σ₂))
    (xs : HList (combineMCarrier G) lp) :
    (hr₁.symm ▸
      (combineMCarrierEquiv₁ G (sig₁.ret σ₁) ''
        M₁.app σ₁
          ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun (sig₁.params σ₁)
            (HList.castIdx hp₁ xs)).map fun s₁ ↦ (combineMCarrierEquiv₁ G s₁).symm)) :
      Set (combineMCarrier G ru)) =
    (hr₂.symm ▸
      (combineMCarrierEquiv₂ G (sig₂.ret σ₂) ''
        M₂.app σ₂
          ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun (sig₂.params σ₂)
            (HList.castIdx hp₂ xs)).map fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm)) :
      Set (combineMCarrier G ru)) := by
  subst hp₁; subst hr₁
  simp only [HList.castIdx_rfl]
  let xs₁ : HList M₁.carrier (sig₁.params σ₁) :=
    (HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun (sig₁.params σ₁) xs).map
      fun s₁ ↦ (combineMCarrierEquiv₁ G s₁).symm
  have hxs_eq :
      xs = (HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun
        (sig₁.params σ₁)).symm (xs₁.map fun s₁ ↦ combineMCarrierEquiv₁ G s₁) := by
    dsimp [xs₁]; rw [HList.map_comp,
      (HList.map_congr _ (fun s₁ y ↦ (combineMCarrierEquiv₁ G s₁).apply_symm_apply y)).trans
        (HList.map_id _),
      Equiv.symm_apply_apply]
  have hxs₂ :
      ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun (sig₂.params σ₂)
        (HList.castIdx hp₂ xs)).map fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm) =
      transportSharedHList G.combinable G.carrierAgree
        (G.combinable.argsAgree σ σ₁ σ₂ h₁ h₂) xs₁ := by
    conv_lhs => rw [hxs_eq]
    have hpar_eq : hp₂ = G.combinable.argsAgree σ σ₁ σ₂ h₁ h₂ := Subsingleton.elim _ _
    rw [hpar_eq]
    exact transportSharedHList_eq_combineMCarrier G (G.combinable.argsAgree σ σ₁ σ₂ h₁ h₂) xs₁
  rw [hxs₂, ← G.appAgree σ σ₁ σ₂ h₁ h₂ xs₁]
  let hu₂ := G.combinable.retAgree σ σ₁ σ₂ h₁ h₂ ▸ G.combinable.subSorts₂.left_inv (sig₂.ret σ₂)
  have hcast₂ :
      ∀ {u : G.combinable.UnitedSorts} (hu : u = G.combinable.subSorts₂.toFun (sig₂.ret σ₂))
        (hu' : G.combinable.subSorts₂.invFun u = some (sig₂.ret σ₂))
        (T : Set (M₂.carrier (sig₂.ret σ₂))),
        (hu.symm ▸ (combineMCarrierEquiv₂ G (sig₂.ret σ₂) '' T) : Set (combineMCarrier G u)) =
          combineMCarrierEquivOfSub₂ G hu' '' T := by intro u hu _ _; subst hu; rfl
  rw [hcast₂ hr₂ hu₂]
  change combineMCarrierEquivOfSub₁ G (G.combinable.subSorts₁.left_inv _) '' M₁.app σ₁ xs₁ = _
  rw [combineMCarrierEquivOfSub₁_eq_trans G (G.combinable.subSorts₁.left_inv _) hu₂]
  exact (Set.image_image (combineMCarrierEquivOfSub₂ G hu₂)
    (G.carrierAgree _ _ _ (G.combinable.subSorts₁.left_inv _) hu₂) (M₁.app σ₁ xs₁)).symm

end CombineMHelpers

/-- Glue two compatible models `M₁ : Model sig₁` and `M₂ : Model sig₂` along a witness
`G : Gluable sig₁ sig₂ M₁ M₂` into a composite model over `combine G.combinable`, dispatching sort
carriers, witness elements, and symbol interpretations to `M₁` when `sub₁.invFun` succeeds and to
`M₂` otherwise. -/
@[expose] def combineM {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
    (G : Gluable sig₁ sig₂ M₁ M₂) : Model (combine G.combinable) where
  carrier := combineMCarrier G
  inh s :=
    match h₁ : G.combinable.subSorts₁.invFun s with
    | some s₁ => combineMCarrierEquivOfSub₁ G h₁ (M₁.inh s₁)
    | none =>
        let s₂ := (G.combinable.subSorts₂.invFun s).get
          (G.combinable.isSome_subSorts₂_of_none h₁)
        cast (combineMCarrier_of_none_of_sub₂ G h₁ (Option.some_get _).symm).symm (M₂.inh s₂)
  app σ xs :=
    match h₁ : G.combinable.subSymb₁.invFun σ with
    | some σ₁ =>
        (combine_ret_of_sub₁ G.combinable h₁).symm ▸ (combineMCarrierEquiv₁ G (sig₁.ret σ₁) ''
          M₁.app σ₁ ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun
            (sig₁.params σ₁) (HList.castIdx (combine_params_of_sub₁ G.combinable h₁) xs)).map
            fun s₁ ↦ (combineMCarrierEquiv₁ G s₁).symm))
    | none =>
        let σ₂ := (G.combinable.subSymb₂.invFun σ).get
          (G.combinable.isSome_subSymb₂_of_none h₁)
        let h₂ : G.combinable.subSymb₂.invFun σ = some σ₂ := (Option.some_get _).symm
        (combine_ret_of_sub₂ G.combinable h₂).symm ▸ (combineMCarrierEquiv₂ G (sig₂.ret σ₂) ''
          M₂.app σ₂ ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun
            (sig₂.params σ₂) (HList.castIdx (combine_params_of_sub₂ G.combinable h₂) xs)).map
            fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm))

section CombineMAPI
variable {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
  (G : Gluable sig₁ sig₂ M₁ M₂)

@[simp] theorem combineM_carrier_eq : (combineM G).carrier = combineMCarrier G := by rfl

/-- At an embedded left sort `G.combinable.subSorts₁.toFun s₁`, `(combineM G).carrier` equals
`M₁.carrier s₁`. -/
@[simp] theorem combineM_carrier_toFun₁ (s₁ : sig₁.Sorts) :
    (combineM G).carrier (G.combinable.subSorts₁.toFun s₁) = M₁.carrier s₁ :=
  combineMCarrier_of_sub₁ G (G.combinable.subSorts₁.left_inv s₁)

/-- Symbol interpretation in `combineM G` on any symbol originating from `sig₁`
(`G.combinable.subSymb₁.invFun σ = some σ₁`). -/
theorem combineM_app_of_sub₁ {σ : G.combinable.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : G.combinable.subSymb₁.invFun σ = some σ₁)
    (xs : HList (combineM G).carrier ((combine G.combinable).params σ)) :
    (combineM G).app σ xs = ((combine_ret_of_sub₁ G.combinable h₁).symm ▸
      (combineMCarrierEquiv₁ G (sig₁.ret σ₁) '' M₁.app σ₁
        ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₁.toFun (sig₁.params σ₁)
          (HList.castIdx (combine_params_of_sub₁ G.combinable h₁) xs)).map
          fun s₁ ↦ (combineMCarrierEquiv₁ G s₁).symm))) := by
  dsimp [combineM]; split
  · rename_i σ₁' h₁'
    have hσ : σ₁' = σ₁ := by rw [h₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hσ; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

/-- Symbol interpretation in `combineM G` on any symbol originating from `sig₂`
(`G.combinable.subSymb₂.invFun σ = some σ₂`), holding uniformly both on symbols exclusive to `sig₂`
and on shared symbols via `G.appAgree`. -/
theorem combineM_app_of_sub₂ {σ : G.combinable.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₂ : G.combinable.subSymb₂.invFun σ = some σ₂)
    (xs : HList (combineM G).carrier ((combine G.combinable).params σ)) :
    (combineM G).app σ xs = ((combine_ret_of_sub₂ G.combinable h₂).symm ▸
      (combineMCarrierEquiv₂ G (sig₂.ret σ₂) '' M₂.app σ₂
        ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun (sig₂.params σ₂)
          (HList.castIdx (combine_params_of_sub₂ G.combinable h₂) xs)).map
          fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm))) := by
  dsimp [combineM]; split
  · rename_i σ₁ h₁
    exact shared_branch_eq G h₁ h₂
      (combine_params_of_sub₁ G.combinable h₁) (combine_params_of_sub₂ G.combinable h₂)
      (combine_ret_of_sub₁ G.combinable h₁) (combine_ret_of_sub₂ G.combinable h₂) xs
  · rename_i h₁
    have hget :
        (G.combinable.subSymb₂.invFun σ).get (G.combinable.isSome_subSymb₂_of_none h₁) = σ₂ := by
      simp [h₂]
    have hsub₂_congr :
        ∀ {τ₂ : sig₂.Symb} (hτ : τ₂ = σ₂) (hτ₂ : G.combinable.subSymb₂.invFun σ = some τ₂),
          ((combine_ret_of_sub₂ G.combinable hτ₂).symm ▸ (combineMCarrierEquiv₂ G (sig₂.ret τ₂) ''
            M₂.app τ₂ ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun
              (sig₂.params τ₂) (HList.castIdx (F := combineMCarrier G)
                (combine_params_of_sub₂ G.combinable hτ₂) xs)).map
              fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm)) :
            Set (combineMCarrier G ((combine G.combinable).ret σ))) =
          ((combine_ret_of_sub₂ G.combinable h₂).symm ▸ (combineMCarrierEquiv₂ G (sig₂.ret σ₂) ''
            M₂.app σ₂ ((HList.mapMoveEquiv (combineMCarrier G) G.combinable.subSorts₂.toFun
              (sig₂.params σ₂) (HList.castIdx (F := combineMCarrier G)
                (combine_params_of_sub₂ G.combinable h₂) xs)).map
              fun s₂ ↦ (combineMCarrierEquiv₂ G s₂).symm)) :
            Set (combineMCarrier G ((combine G.combinable).ret σ))) := by
      intro τ₂ hτ _; subst hτ; rfl
    exact hsub₂_congr hget (Option.some_get _).symm

private theorem constituent_app_cancel {S U : Type u} {C₁ : S → Type u} {C : U → Type u}
    (f : S → U) (e : ∀ s, C₁ s ≃ C (f s)) {l : List S} {lp : List U} {r : S} {ru : U}
    (hpLe : l.map f = lp) (hpSub : lp = l.map f) (hrLe : f r = ru) (hrSub : ru = f r)
    (app₁ : HList C₁ l → Set (C₁ r)) (xs₁ : HList C₁ l) :
    (hrLe ▸ (e r '' app₁ xs₁) : Set (C ru)) =
      (hrSub.symm ▸ (e r '' app₁ ((HList.mapMoveEquiv C f l
        (HList.castIdx hpSub (HList.castIdx hpLe
          ((HList.mapMoveEquiv C f l).symm (xs₁.map fun s ↦ e s))))).map
        fun s ↦ (e s).symm)) : Set (C ru)) := by
  subst hpLe; subst hrLe
  have hp_rfl : hpSub = rfl := Subsingleton.elim _ _
  have hr_rfl : hrSub = rfl := Subsingleton.elim _ _
  rw [hp_rfl, hr_rfl]; simp only [HList.castIdx_rfl, Equiv.apply_symm_apply, HList.map_comp]
  rw [(HList.map_congr xs₁ (fun s a ↦ (e s).symm_apply_apply a)).trans (HList.map_id xs₁)]

/-- Left constituent model-order embedding `ModelLe (sigLeLeft G.combinable) M₁ (combineM G)`. -/
@[expose] def modelLeLeft : ModelLe (sigLeLeft G.combinable) M₁ (combineM G) where
  carrierEquiv := combineMCarrierEquiv₁ G
  app_eq := by
    intro σ₁ xs₁
    exact (constituent_app_cancel G.combinable.subSorts₁.toFun (combineMCarrierEquiv₁ G)
      ((sigLeLeft G.combinable).params_eq σ₁)
      (combine_params_of_sub₁ G.combinable (G.combinable.subSymb₁.left_inv σ₁))
      ((sigLeLeft G.combinable).ret_eq σ₁)
      (combine_ret_of_sub₁ G.combinable (G.combinable.subSymb₁.left_inv σ₁))
      (M₁.app σ₁) xs₁).trans
      (combineM_app_of_sub₁ G (G.combinable.subSymb₁.left_inv σ₁) _).symm

@[simp] theorem modelLeLeft_carrierEquiv (s₁ : sig₁.Sorts) :
    (modelLeLeft G).carrierEquiv s₁ = combineMCarrierEquiv₁ G s₁ := by rfl

/-- Right constituent model-order embedding `ModelLe (sigLeRight G.combinable) M₂ (combineM G)`. -/
@[expose] def modelLeRight : ModelLe (sigLeRight G.combinable) M₂ (combineM G) where
  carrierEquiv := combineMCarrierEquiv₂ G
  app_eq := by
    intro σ₂ xs₂
    exact (constituent_app_cancel G.combinable.subSorts₂.toFun (combineMCarrierEquiv₂ G)
      ((sigLeRight G.combinable).params_eq σ₂)
      (combine_params_of_sub₂ G.combinable (G.combinable.subSymb₂.left_inv σ₂))
      ((sigLeRight G.combinable).ret_eq σ₂)
      (combine_ret_of_sub₂ G.combinable (G.combinable.subSymb₂.left_inv σ₂))
      (M₂.app σ₂) xs₂).trans
      (combineM_app_of_sub₂ G (G.combinable.subSymb₂.left_inv σ₂) _).symm

@[simp] theorem modelLeRight_carrierEquiv (s₂ : sig₂.Sorts) :
    (modelLeRight G).carrierEquiv s₂ = combineMCarrierEquiv₂ G s₂ := by rfl

/-- Unlift a valuation on `combineM G` to the left constituent model `M₁`. -/
@[expose] def unliftValuationLeft :
    Valuation (combine G.combinable) (combineM G) → Valuation sig₁ M₁ :=
  unliftValuation (modelLeLeft G)

/-- Unlift a valuation on `combineM G` to the right constituent model `M₂`. -/
@[expose] def unliftValuationRight :
    Valuation (combine G.combinable) (combineM G) → Valuation sig₂ M₂ :=
  unliftValuation (modelLeRight G)

@[simp] theorem unliftValuationLeft_apply
    (ρ : Valuation (combine G.combinable) (combineM G)) :
    unliftValuationLeft G ρ = unliftValuation (modelLeLeft G) ρ := by rfl

@[simp] theorem unliftValuationRight_apply
    (ρ : Valuation (combine G.combinable) (combineM G)) :
    unliftValuationRight G ρ = unliftValuation (modelLeRight G) ρ := by rfl

end CombineMAPI

/-! ### Commutativity of model gluing -/

private theorem transportSharedHList_comm_cancel {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂) :
    ∀ {l₁ : List sig₁.Sorts} {l₂ : List sig₂.Sorts}
      (hl : l₁.map G.combinable.subSorts₁.toFun = l₂.map G.combinable.subSorts₂.toFun)
      (xs₂ : HList M₂.carrier l₂),
      transportSharedHList G.combinable G.carrierAgree hl
        (transportSharedHList (combineCommCombinable G.combinable)
          (fun s s₂ s₁ h₂ h₁ ↦ (G.carrierAgree s s₁ s₂ h₁ h₂).symm) hl.symm xs₂) = xs₂
  | [], [], _, .hnil => by rfl
  | s₁ :: l₁, s₂ :: l₂, hl, .hcons b bs => by
    refine congrArg₂ (HList.hcons (F := M₂.carrier)) ?_
      (transportSharedHList_comm_cancel G (List.cons.inj hl).2 bs)
    have hs : G.combinable.subSorts₁.toFun s₁ = G.combinable.subSorts₂.toFun s₂ :=
      (List.cons.inj hl).1
    change G.carrierAgree (G.combinable.subSorts₁.toFun s₁) s₁ s₂ _ _
        ((G.carrierAgree (G.combinable.subSorts₂.toFun s₂) s₁ s₂ _ _).symm b) = b
    rw [carrierAgree_congr_sort G hs (G.combinable.subSorts₁.left_inv s₁)
      (by rw [hs]; exact G.combinable.subSorts₂.left_inv s₂)
      (by rw [← hs]; exact G.combinable.subSorts₁.left_inv s₁)
      (G.combinable.subSorts₂.left_inv s₂)]
    exact (G.carrierAgree (G.combinable.subSorts₂.toFun s₂) s₁ s₂ _ _).apply_symm_apply b

/-- Symmetric gluability witness `Gluable sig₂ sig₁ M₂ M₁` obtained by swapping the constituent
models and inverting `carrierAgree`. -/
@[expose] def gluableComm {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
    (G : Gluable sig₁ sig₂ M₁ M₂) : Gluable sig₂ sig₁ M₂ M₁ where
  combinable := combineCommCombinable G.combinable
  carrierAgree s s₂ s₁ h₂ h₁ := (G.carrierAgree s s₁ s₂ h₁ h₂).symm
  appAgree := by
    intro σ σ₂ σ₁ h₂ h₁ xs₂
    let xs₁ :=
      transportSharedHList (combineCommCombinable G.combinable)
        (fun s s₂ s₁ h₂ h₁ ↦ (G.carrierAgree s s₁ s₂ h₁ h₂).symm)
        ((combineCommCombinable G.combinable).argsAgree σ σ₂ σ₁ h₂ h₁) xs₂
    have happ := G.appAgree σ σ₁ σ₂ h₁ h₂ xs₁
    rw [transportSharedHList_comm_cancel G (G.combinable.argsAgree σ σ₁ σ₂ h₁ h₂) xs₂] at happ
    rw [← happ]
    have hret := G.combinable.retAgree σ σ₁ σ₂ h₁ h₂
    change (G.carrierAgree (G.combinable.subSorts₂.toFun (sig₂.ret σ₂))
        (sig₁.ret σ₁) (sig₂.ret σ₂) _ _).symm '' _ = M₁.app σ₁ xs₁
    rw [carrierAgree_congr_sort G hret.symm
      (by rw [← hret]; exact G.combinable.subSorts₁.left_inv _)
      (G.combinable.subSorts₂.left_inv _) (G.combinable.subSorts₁.left_inv _)
      (hret ▸ G.combinable.subSorts₂.left_inv _)]
    exact (G.carrierAgree _ _ _ _ _).symm_image_image (M₁.app σ₁ xs₁)

/-- Carrier equivalence between `combineM G` and `combineM (gluableComm G)` at unified sort `s`. -/
def combineMCommCarrierEquiv {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂)
    (s : G.combinable.UnitedSorts) :
    (combineM G).carrier s ≃ (combineM (gluableComm G)).carrier s :=
  match h₁ : G.combinable.subSorts₁.invFun s with
  | some _ =>
      (combineMCarrierEquivOfSub₁ G h₁).symm.trans
        (combineMCarrierEquivOfSub₂ (gluableComm G) h₁)
  | none =>
      let h₂ : G.combinable.subSorts₂.invFun s =
          some ((G.combinable.subSorts₂.invFun s).get
            (G.combinable.isSome_subSorts₂_of_none h₁)) :=
        (Option.some_get _).symm
      (combineMCarrierEquivOfSub₂ G h₂).symm.trans
        (combineMCarrierEquivOfSub₁ (gluableComm G) h₂)

private theorem combineMCommCarrierEquiv_of_sub₁ {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂)
    {s : G.combinable.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.combinable.subSorts₁.invFun s = some s₁) :
    (combineMCarrierEquivOfSub₁ G h₁).trans (combineMCommCarrierEquiv G s) =
      combineMCarrierEquivOfSub₂ (gluableComm G) h₁ := by
  ext x; dsimp [combineMCommCarrierEquiv]; split
  · rename_i s₁' h₁'
    have hs : s₁' = s₁ := by rw [h₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hs
    exact (combineMCarrierEquivOfSub₂ (gluableComm G) h₁).congr_arg
      ((combineMCarrierEquivOfSub₁ G h₁).symm_apply_apply x)
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

private theorem combineMCommCarrierEquiv_of_sub₂ {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂)
    {s : G.combinable.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.combinable.subSorts₂.invFun s = some s₂) :
    (combineMCarrierEquivOfSub₂ G h₂).trans (combineMCommCarrierEquiv G s) =
      combineMCarrierEquivOfSub₁ (gluableComm G) h₂ := by
  ext x; dsimp [combineMCommCarrierEquiv]; split
  · rename_i s₁ h₁
    have heq₁ : combineMCarrierEquivOfSub₂ G h₂ =
        (G.carrierAgree s s₁ s₂ h₁ h₂).symm.trans (combineMCarrierEquivOfSub₁ G h₁) := by
      dsimp [combineMCarrierEquivOfSub₂]; split
      · rename_i s₁' h₁'; have hs : s₁' = s₁ := by rw [h₁] at h₁'; exact (Option.some.inj h₁').symm
        subst hs; rfl
      · rename_i h₁'; rw [h₁] at h₁'; cases h₁'
    have heq₂ := combineMCarrierEquivOfSub₁_eq_trans (gluableComm G) h₂ h₁
    change combineMCarrierEquivOfSub₂ (gluableComm G) h₁
        ((combineMCarrierEquivOfSub₁ G h₁).symm (combineMCarrierEquivOfSub₂ G h₂ x)) =
      combineMCarrierEquivOfSub₁ (gluableComm G) h₂ x
    rw [heq₁, heq₂]; dsimp [Equiv.trans, gluableComm]
    rw [(combineMCarrierEquivOfSub₁ G h₁).symm_apply_apply]; rfl
  · rename_i h₁
    have hget :
        (G.combinable.subSorts₂.invFun s).get (G.combinable.isSome_subSorts₂_of_none h₁) = s₂ := by
      simp [h₂]
    have hsub₂_eq :
        ∀ {t : sig₂.Sorts} (ht : t = s₂)
          (ht₂ : G.combinable.subSorts₂.invFun s = some t) (z : combineMCarrier G s),
          combineMCarrierEquivOfSub₁ (gluableComm G) ht₂
            ((combineMCarrierEquivOfSub₂ G ht₂).symm z) =
          combineMCarrierEquivOfSub₁ (gluableComm G) h₂
            ((combineMCarrierEquivOfSub₂ G h₂).symm z) := by intro t ht _ _; subst ht; rfl
    exact (hsub₂_eq hget (Option.some_get _).symm (combineMCarrierEquivOfSub₂ G h₂ x)).trans
      (congrArg (combineMCarrierEquivOfSub₁ (gluableComm G) h₂)
        ((combineMCarrierEquivOfSub₂ G h₂).symm_apply_apply x))

private theorem comm_hlist_arg_eq {U S : Type u} {F : S → Type u} {C₁ C₂ : U → Type u}
    (f : S → U) (e₁ : ∀ s, F s ≃ C₁ (f s)) (e₂ : ∀ s, F s ≃ C₂ (f s))
    (eComm : ∀ u, C₁ u ≃ C₂ u) (hce : ∀ s, (e₁ s).trans (eComm (f s)) = e₂ s)
    {lc₁ lc₂ : List U} {l : List S}
    (hE : lc₁.map id = lc₂) (hp₁ : lc₁ = l.map f) (hp₂ : lc₂ = l.map f) (xs : HList C₁ lc₁) :
    ((HList.mapMoveEquiv C₂ f l
      (HList.castIdx hp₂ (HList.castIdx hE
        ((HList.mapMoveEquiv C₂ id lc₁).symm (xs.map fun u ↦ eComm u))))).map
      fun s ↦ (e₂ s).symm) =
    ((HList.mapMoveEquiv C₁ f l (HList.castIdx hp₁ xs)).map fun s ↦ (e₁ s).symm) := by
  subst hE; subst hp₁
  have hid : ∀ {m : List U} (zs : HList C₂ m),
      (HList.mapMoveEquiv C₂ id m).symm zs = HList.castIdx (List.map_id m).symm zs := by
    intro m zs; induction zs with
    | hnil => rfl
    | @hcons u us v vs ih =>
      have hc : (List.map_id (u :: us)).symm =
          congrArg₂ List.cons (rfl : u = id u) (List.map_id us).symm := Subsingleton.elim _ _
      rw [hc, HList.mapMoveEquiv_symm_apply_hcons, castIdx_cons rfl (List.map_id us).symm]
      exact congrArg (HList.hcons v) ih
  rw [hid, HList.castIdx_trans, HList.castIdx_trans]
  have hrfl : (((List.map_id (l.map f)).symm.trans rfl).trans hp₂) = rfl := Subsingleton.elim _ _
  rw [hrfl, HList.castIdx_rfl, HList.castIdx_rfl]; clear hrfl hp₂
  induction l with
  | nil => cases xs; rfl
  | cons s ss ih =>
    cases xs with
    | hcons w ws =>
      simp only [HList.map_hcons, HList.mapMoveEquiv_apply_hcons]
      refine congrArg₂ (HList.hcons (F := F)) ((e₂ s).symm_apply_eq.mpr ?_) (ih ws)
      rw [← hce s]; simp

private theorem comm_ret_set_eq {U S : Type u} {F : S → Type u} {C₁ C₂ : U → Type u}
    (f : S → U) (e₁ : ∀ s, F s ≃ C₁ (f s)) (e₂ : ∀ s, F s ≃ C₂ (f s))
    (eComm : ∀ u, C₁ u ≃ C₂ u) (r : S) (hce : (e₁ r).trans (eComm (f r)) = e₂ r)
    {rc₁ rc₂ : U} (hrE : id rc₁ = rc₂) (hr₁ : rc₁ = f r) (hr₂ : rc₂ = f r) (A : Set (F r)) :
    (hrE ▸ (eComm rc₁ '' (hr₁.symm ▸ (e₁ r '' A) : Set (C₁ rc₁))) : Set (C₂ rc₂)) =
      (hr₂.symm ▸ (e₂ r '' A) : Set (C₂ rc₂)) := by
  subst hrE; subst hr₁; have hrfl : hr₂ = rfl := Subsingleton.elim _ _; subst hrfl
  rw [Set.image_image]; exact Set.image_congr fun x _ ↦ DFunLike.congr_fun hce x

private theorem comm_symb_branch {U S : Type u} {F : S → Type u} {C₁ C₂ : U → Type u}
    (f : S → U) (e₁ : ∀ s, F s ≃ C₁ (f s)) (e₂ : ∀ s, F s ≃ C₂ (f s))
    (eComm : ∀ u, C₁ u ≃ C₂ u) (hce : ∀ s, (e₁ s).trans (eComm (f s)) = e₂ s)
    {lc₁ lc₂ : List U} {l : List S} {rc₁ rc₂ : U} {r : S}
    (hE : lc₁.map id = lc₂) (hp₁ : lc₁ = l.map f) (hp₂ : lc₂ = l.map f)
    (hrE : id rc₁ = rc₂) (hr₁ : rc₁ = f r) (hr₂ : rc₂ = f r)
    (appS : HList F l → Set (F r)) (xs : HList C₁ lc₁)
    {lhsSet : Set (C₁ rc₁)} {rhsSet : Set (C₂ rc₂)}
    (hlhs : lhsSet = (hr₁.symm ▸ (e₁ r '' appS
      ((HList.mapMoveEquiv C₁ f l (HList.castIdx hp₁ xs)).map fun s ↦ (e₁ s).symm))))
    (hrhs : rhsSet = (hr₂.symm ▸ (e₂ r '' appS
      ((HList.mapMoveEquiv C₂ f l (HList.castIdx hp₂ (HList.castIdx hE
        ((HList.mapMoveEquiv C₂ id lc₁).symm (xs.map fun u ↦ eComm u))))).map
        fun s ↦ (e₂ s).symm)))) :
    (hrE ▸ (eComm rc₁ '' lhsSet) : Set (C₂ rc₂)) = rhsSet := by
  rw [hlhs, hrhs, comm_hlist_arg_eq f e₁ e₂ eComm hce hE hp₁ hp₂ xs]
  exact comm_ret_set_eq f e₁ e₂ eComm r (hce r) hrE hr₁ hr₂ _

/-- Model gluing is commutative up to `ModelEquiv`: for any `G : Gluable sig₁ sig₂ M₁ M₂`,
`combineM G` is equivalent to `combineM (gluableComm G)` over `(combineComm G.combinable).2`. -/
def combineMComm {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
    (G : Gluable sig₁ sig₂ M₁ M₂) :
    ModelEquiv (combineComm G.combinable).2 (combineM G) (combineM (gluableComm G)) where
  carrierEquiv := combineMCommCarrierEquiv G
  app_eq := by
    intro σ xs
    let E := (combineComm G.combinable).2
    let ys := HList.castIdx (E.params_eq σ)
      ((HList.mapMoveEquiv (combineM (gluableComm G)).carrier E.sortEquiv
        ((combine G.combinable).params σ)).symm (xs.map fun s ↦ combineMCommCarrierEquiv G s))
    rcases G.combinable.noJunkSymb σ with ⟨σ₁, h₁⟩ | ⟨σ₂, h₂⟩
    · exact comm_symb_branch G.combinable.subSorts₁.toFun
        (combineMCarrierEquiv₁ G) (combineMCarrierEquiv₂ (gluableComm G))
        (combineMCommCarrierEquiv G)
        (fun s₁ ↦ combineMCommCarrierEquiv_of_sub₁ G (G.combinable.subSorts₁.left_inv s₁))
        (E.params_eq σ) (combine_params_of_sub₁ G.combinable h₁)
        (combine_params_of_sub₂ (gluableComm G).combinable h₁)
        (E.ret_eq σ) (combine_ret_of_sub₁ G.combinable h₁)
        (combine_ret_of_sub₂ (gluableComm G).combinable h₁) (M₁.app σ₁) xs
        (combineM_app_of_sub₁ G h₁ xs) (combineM_app_of_sub₂ (gluableComm G) h₁ ys)
    · exact comm_symb_branch G.combinable.subSorts₂.toFun
        (combineMCarrierEquiv₂ G) (combineMCarrierEquiv₁ (gluableComm G))
        (combineMCommCarrierEquiv G)
        (fun s₂ ↦ combineMCommCarrierEquiv_of_sub₂ G (G.combinable.subSorts₂.left_inv s₂))
        (E.params_eq σ) (combine_params_of_sub₂ G.combinable h₂)
        (combine_params_of_sub₁ (gluableComm G).combinable h₂)
        (E.ret_eq σ) (combine_ret_of_sub₂ G.combinable h₂)
        (combine_ret_of_sub₁ (gluableComm G).combinable h₂) (M₂.app σ₂) xs
        (combineM_app_of_sub₂ G h₂ xs) (combineM_app_of_sub₁ (gluableComm G) h₂ ys)

/-! ### Preservation and conservativity of theory satisfaction under model gluing -/

/-- Two-way conservativity of theory satisfaction under model gluing: the glued model `combineM G`
satisfies the merged theory `combineT G.combinable Γ₁ Γ₂` if and only if `M₁` satisfies `Γ₁` and
`M₂` satisfies `Γ₂`. -/
theorem combineM_satisfies_combineT_iff {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂)
    {Γ₁ : Theory sig₁} {Γ₂ : Theory sig₂} :
    SatisfiesTheory (combineM G) (combineT G.combinable Γ₁ Γ₂) ↔
      SatisfiesTheory M₁ Γ₁ ∧ SatisfiesTheory M₂ Γ₂ := by
  constructor
  · intro h; refine ⟨fun ⟨s₁, φ₁⟩ hp₁ ↦ ?_, fun ⟨s₂, φ₂⟩ hp₂ ↦ ?_⟩
    · exact (satisfiesPattern_lift_iff (modelLeLeft G) φ₁).mp
        (h (liftClosedPattern (sigLeLeft G.combinable) ⟨s₁, φ₁⟩)
          (mem_combineT_iff.mpr (Or.inl ⟨⟨s₁, φ₁⟩, hp₁, rfl⟩)))
    · exact (satisfiesPattern_lift_iff (modelLeRight G) φ₂).mp
        (h (liftClosedPattern (sigLeRight G.combinable) ⟨s₂, φ₂⟩)
          (mem_combineT_iff.mpr (Or.inr ⟨⟨s₂, φ₂⟩, hp₂, rfl⟩)))
  · rintro ⟨h₁, h₂⟩ p hp
    rcases mem_combineT_iff.mp hp with ⟨⟨s₁, φ₁⟩, hp₁, rfl⟩ | ⟨⟨s₂, φ₂⟩, hp₂, rfl⟩
    · exact satisfiesPattern_lift (modelLeLeft G) (h₁ ⟨s₁, φ₁⟩ hp₁)
    · exact satisfiesPattern_lift (modelLeRight G) (h₂ ⟨s₂, φ₂⟩ hp₂)

/-- Gluing preserves theory satisfaction: whenever `M₁` and `M₂` are gluable via `G` and satisfy
theories `Γ₁` and `Γ₂` respectively, the glued model `combineM G` satisfies the merged theory
`combineT G.combinable Γ₁ Γ₂`. -/
theorem combineM_satisfies_combineT {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (G : Gluable sig₁ sig₂ M₁ M₂)
    {Γ₁ : Theory sig₁} {Γ₂ : Theory sig₂}
    (h₁ : SatisfiesTheory M₁ Γ₁) (h₂ : SatisfiesTheory M₂ Γ₂) :
    SatisfiesTheory (combineM G) (combineT G.combinable Γ₁ Γ₂) :=
  (combineM_satisfies_combineT_iff G).mpr ⟨h₁, h₂⟩

/-! ### Counterexample to untyped subset-bijection symbol agreement -/

/-- Concrete witness on genuine models (with non-empty carriers, infinite element and set variable
supplies, and non-empty theories) showing why `Gluable.appAgree` must require equivariance of
shared symbol interpretations under `carrierAgree` rather than an untyped subset bijection
`↥(M₁.app σ₁ xs₁) ≃ ↥(M₂.app σ₂ xs₂)`: two models `M₁` and `M₂` over combinable signatures share a
single sort with carrier `Bool` (`carrierAgree = Equiv.refl Bool`) and a nullary symbol interpreted
as `{true}` in `M₁` and `{false}` in `M₂` (which are bijective 1-element subsets), satisfy `Γ₁` and
`Γ₂` respectively, yet the glued model `M_glue : Model (combine G_sig)` constructed by left-first
symbol dispatch fails to satisfy `combineT G_sig Γ₁ Γ₂`. -/
theorem exists_untyped_app_bijection_violates_satisfaction :
    ∃ (sig₁ sig₂ : Signature.{0}) (G_sig : Combinable sig₁ sig₂)
      (_ : ∀ s, Infinite (sig₁.EV s) ∧ Infinite (sig₁.SV s))
      (_ : ∀ s, Infinite (sig₂.EV s) ∧ Infinite (sig₂.SV s))
      (M₁ : Model sig₁) (M₂ : Model sig₂)
      (cAgree : ∀ s s₁ s₂, G_sig.subSorts₁.invFun s = some s₁ →
        G_sig.subSorts₂.invFun s = some s₂ → (M₁.carrier s₁ ≃ M₂.carrier s₂))
      (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂)
      (M_glue : Model (combine G_sig))
      (e₁ : ∀ s₁, M₁.carrier s₁ ≃ M_glue.carrier (G_sig.subSorts₁.toFun s₁))
      (e₂ : ∀ s₂, M₂.carrier s₂ ≃ M_glue.carrier (G_sig.subSorts₂.toFun s₂)),
      Γ₁.Nonempty ∧ Γ₂.Nonempty ∧
      (∀ s s₁ s₂ (h₁ : G_sig.subSorts₁.invFun s = some s₁)
        (h₂ : G_sig.subSorts₂.invFun s = some s₂) (x : M₁.carrier s₁),
        (G_sig.subSorts₁.right_inv s s₁ h₁ ▸ e₁ s₁ x : M_glue.carrier s) =
          G_sig.subSorts₂.right_inv s s₂ h₂ ▸ e₂ s₂ (cAgree s s₁ s₂ h₁ h₂ x)) ∧
      (∀ σ σ₁ σ₂ (hσ₁ : G_sig.subSymb₁.invFun σ = some σ₁)
        (hσ₂ : G_sig.subSymb₂.invFun σ = some σ₂)
        (xs₁ : HList M₁.carrier (sig₁.params σ₁)),
        Nonempty (↥(M₁.app σ₁ xs₁) ≃
          ↥(M₂.app σ₂ (transportSharedHList G_sig cAgree
            (G_sig.argsAgree σ σ₁ σ₂ hσ₁ hσ₂) xs₁)))) ∧
      SatisfiesTheory M₁ Γ₁ ∧ SatisfiesTheory M₂ Γ₂ ∧
      (∀ σ σ₁ (h₁ : G_sig.subSymb₁.invFun σ = some σ₁) (xs : HList M_glue.carrier _),
        M_glue.app σ xs = (combine_ret_of_sub₁ G_sig h₁).symm ▸ (e₁ (sig₁.ret σ₁) ''
          M₁.app σ₁ ((HList.mapMoveEquiv M_glue.carrier G_sig.subSorts₁.toFun (sig₁.params σ₁)
            (HList.castIdx (combine_params_of_sub₁ G_sig h₁) xs)).map fun s₁ ↦ (e₁ s₁).symm))) ∧
      (∀ σ σ₂, G_sig.subSymb₁.invFun σ = none →
        ∀ (h₂ : G_sig.subSymb₂.invFun σ = some σ₂) (xs : HList M_glue.carrier _),
        M_glue.app σ xs = (combine_ret_of_sub₂ G_sig h₂).symm ▸ (e₂ (sig₂.ret σ₂) ''
          M₂.app σ₂ ((HList.mapMoveEquiv M_glue.carrier G_sig.subSorts₂.toFun (sig₂.params σ₂)
            (HList.castIdx (combine_params_of_sub₂ G_sig h₂) xs)).map fun s₂ ↦ (e₂ s₂).symm))) ∧
      ¬ SatisfiesTheory M_glue (combineT G_sig Γ₁ Γ₂) := by
  let sig₁ : Signature.{0} :=
    { Sorts := PUnit, EV _ := ℕ, SV _ := ℕ, Symb := PUnit, params _ := [], ret _ := PUnit.unit }
  let sig₂ : Signature.{0} :=
    { Sorts := PUnit, EV _ := ℕ, SV _ := ℕ, Symb := Bool, params _ := [], ret _ := PUnit.unit }
  let subSymb₁ : PartialIso PUnit Bool :=
    { toFun := fun _ ↦ true, invFun := fun b ↦ if b then some PUnit.unit else none
      left_inv := by intro ⟨⟩; rfl
      right_inv := by intro b ⟨⟩ h; cases b <;> cases h; rfl }
  let G_sig : Combinable sig₁ sig₂ :=
    { UnitedSorts := PUnit, subSorts₁ := PartialIso.refl PUnit, subSorts₂ := PartialIso.refl PUnit
      noJunkSorts := fun s ↦ Or.inl ⟨s, rfl⟩
      evAgree := fun _ _ _ _ _ ↦ Equiv.refl ℕ, svAgree := fun _ _ _ _ _ ↦ Equiv.refl ℕ
      UnitedSymb := Bool, subSymb₁ := subSymb₁, subSymb₂ := PartialIso.refl Bool
      noJunkSymb := fun σ ↦ Or.inr ⟨σ, rfl⟩
      argsAgree := fun _ _ _ _ _ ↦ rfl, retAgree := fun _ _ _ _ _ ↦ rfl }
  let M₁ : Model sig₁ := { carrier := fun _ ↦ Bool, inh := fun _ ↦ true, app := fun _ _ ↦ {true} }
  let M₂ : Model sig₂ := { carrier := fun _ ↦ Bool, inh := fun _ ↦ false, app := fun _ _ ↦ {false} }
  let M_glue : Model (combine G_sig) :=
    { carrier := fun _ ↦ Bool, inh := fun _ ↦ true, app := fun σ _ ↦ cond σ {true} {false} }
  let φ₁ : Pattern sig₁ [] [] PUnit.unit :=
    (Pattern.app PUnit.unit .nil).imp (Pattern.app PUnit.unit .nil)
  let φ₂ : Pattern sig₂ [] [] PUnit.unit :=
    (Pattern.app true .nil).imp (Pattern.app false .nil)
  refine ⟨sig₁, sig₂, G_sig, fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun _ ↦ ⟨inferInstance, inferInstance⟩, M₁, M₂, fun _ _ _ _ _ ↦ Equiv.refl Bool,
    {⟨PUnit.unit, φ₁⟩}, {⟨PUnit.unit, φ₂⟩}, M_glue, fun _ ↦ Equiv.refl Bool,
    fun _ ↦ Equiv.refl Bool, ⟨⟨PUnit.unit, φ₁⟩, rfl⟩, ⟨⟨PUnit.unit, φ₂⟩, rfl⟩,
    fun s s₁ s₂ _ _ _ ↦ by cases s; cases s₁; cases s₂; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ σ₁ _ _ _ xs₁; cases σ₁; cases xs₁
    exact ⟨{
      toFun := fun _ ↦ ⟨false, rfl⟩, invFun := fun _ ↦ ⟨true, rfl⟩
      left_inv := fun ⟨_, hb⟩ ↦ Subtype.ext (by cases hb; rfl)
      right_inv := fun ⟨_, hb⟩ ↦ Subtype.ext (by cases hb; rfl) }⟩
  · rw [satisfiesTheory_singleton]; intro ρ; simp [φ₁]
  · rw [satisfiesTheory_singleton]; intro ρ; ext b
    rw [eval_imp, eval_app, eval_app, evalList_nil]
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    rcases (b : Bool) with _ | _
    · exact Or.inr (mem_appExt_iff.mpr ⟨.hnil, trivial, rfl⟩)
    · exact Or.inl fun h ↦ by rcases mem_appExt_iff.mp h with ⟨_, _, h'⟩; cases h'
  · intro σ σ₁ h₁ _
    rcases (σ : Bool) with _ | _
    · cases h₁
    · cases σ₁; have hr : (combine_ret_of_sub₁ G_sig h₁).symm = rfl := Subsingleton.elim _ _
      rw [hr]; simp [M_glue, M₁]
  · intro σ σ₂ h₁ h₂ _
    rcases (σ : Bool) with _ | _
    · cases Option.some.inj h₂
      have hr : (combine_ret_of_sub₂ G_sig h₂).symm = rfl := Subsingleton.elim _ _
      rw [hr]; simp [M_glue, M₂]
    · cases h₁
  · intro hsat
    have hp : SatisfiesPattern M_glue (lift (sigLeRight G_sig) φ₂) :=
      hsat ⟨(sigLeRight G_sig).sortPartial.toFun PUnit.unit, lift (sigLeRight G_sig) φ₂⟩
        (mem_combineT_iff.mpr (Or.inr ⟨⟨PUnit.unit, φ₂⟩, rfl, rfl⟩))
    let ρ_glue : Valuation (combine G_sig) M_glue :=
      { evarVal := fun _ _ ↦ true, svarVal := fun _ _ ↦ ∅ }
    have htrue : true ∈ eval M_glue ρ_glue (lift (sigLeRight G_sig) φ₂) := by
      rw [hp ρ_glue]; trivial
    dsimp only [φ₂] at htrue
    rw [lift_imp, eval_imp] at htrue
    rcases htrue with hnot | hin
    · refine hnot ?_
      rw [lift_app]; change true ∈ evalAux M_glue ρ_glue _ _ _
      rw [evalAux_castSort M_glue ρ_glue _ _ ((sigLeRight G_sig).ret_eq true), evalAux_app,
        evalListAux_castIdx M_glue ρ_glue _ _ ((sigLeRight G_sig).params_eq true)]
      have hr : (sigLeRight G_sig).ret_eq true = rfl := Subsingleton.elim _ _
      have hp0 : (sigLeRight G_sig).params_eq true = rfl := Subsingleton.elim _ _
      rw [hr, hp0]; exact mem_appExt_iff.mpr ⟨.hnil, trivial, rfl⟩
    · rw [lift_app] at hin; change true ∈ evalAux M_glue ρ_glue _ _ _ at hin
      rw [evalAux_castSort M_glue ρ_glue _ _ ((sigLeRight G_sig).ret_eq false), evalAux_app,
        evalListAux_castIdx M_glue ρ_glue _ _ ((sigLeRight G_sig).params_eq false)] at hin
      have hr : (sigLeRight G_sig).ret_eq false = rfl := Subsingleton.elim _ _
      have hp0 : (sigLeRight G_sig).params_eq false = rfl := Subsingleton.elim _ _
      rw [hr, hp0] at hin; rcases mem_appExt_iff.mp hin with ⟨_, _, htf⟩; cases htf

end Papers.arxiv_2609_34892
