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
# Specification-Based Signature, Model, and Theory Extension

This module formalizes specification-based signature, model, and theory extension for dependently
typed many-sorted matching $\mu$-logic under standard Lean axioms. Relaxing the no-junk
conditions of signature combining introduces a third case for sorts and symbols belonging to
neither constituent signature, resolved via externally supplied variable families, symbol arities,
sort carriers, and polyadic symbol interpretations.

## Main declarations

* `Papers.arxiv_2609_34892.Extendable`, `extendSig`, `extendSig_params_of_sub₁`,
  `extendSig_params_of_none_of_sub₂`, `extendSig_params_of_none_of_none`: specification-based
  signature extension witness relaxing no-junk on sorts and symbols, three-way composite signature
  construction, and three-case characterization equations for `EV`, `SV`, `params`, and `ret`.
* `Papers.arxiv_2609_34892.Combinable.toExtendable`, `extendSig_toExtendable`,
  `sigLeExtendLeft`: canonical embedding of every `Combinable` witness into `Extendable` recovering
  `combine`, and the left constituent signature-order embedding `SigLe sig₁ (extendSig G)`.
* `Papers.arxiv_2609_34892.CompatibleExtendable`, `sigLeExtendRight`,
  `compatibleExtendableComm`, `extendSigComm`: overlap-compatible signature extension witnesses,
  right constituent signature-order embedding, and commutativity of `extendSig` up to `SigEquiv`.
* `Papers.arxiv_2609_34892.extendCarrier`, `ExtendableModel`, `extendM`, `extendT`,
  `extendM_satisfies_extendT`: specification-based model and theory extension over compatible
  signature extensions and preservation of theory satisfaction across constituent and extended
  axioms.
* `Papers.arxiv_2609_34892.lnArithCompatibleExtendable`, `lnArithExtendableModel`,
  `lnArithExtendedModel_satisfies_extendT`: concrete multi-sorted instantiation extending
  `lnExampleSignature` and `lnExampleModel` (`nat`, `bool`) with a shared successor signature and a
  new integer sort (`ℤ`) and negation symbol satisfying lifted and extended axioms.

## Source correspondence

* Appendix G (`main.tex:1370–1421`) — Specification-based signature, model, and theory extension
  (`Extendable`, `extendSig`, `extendSig_params_of_sub₁`, `extendSig_params_of_none_of_sub₂`,
  `extendSig_params_of_none_of_none`, `CompatibleExtendable`, `extendSigComm`, `ExtendableModel`,
  `extendM`, `extendT`, `extendM_satisfies_extendT`).

## Formalization Notes

* `Extendable` reproduces the literal fields of the Appendix G snippet (`main.tex` lines
  1382–1393), while `CompatibleExtendable` supplies the overlap-agreement fields (`evAgree`,
  `svAgree`, `argsAgree`, `retAgree` from Definition 8) omitted in that snippet and needed for
  `sigLeExtendRight`, `extendSigComm`, `ExtendableModel`, and `extendM_satisfies_extendT` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_34892

universe u

/-! ### Specification-based signature extension -/

/-- Specification-based signature extension witness for `sig₁` and `sig₂`, relaxing the no-junk
restrictions on `UnitedSorts` and `UnitedSymb` and supplying external element/set variable types
(`evExt`, `svExt`) and parameter/return sorts (`argsExt`, `retExt`) on genuinely new sorts and
symbols outside both constituent signatures. -/
structure Extendable (sig₁ sig₂ : Signature.{u}) : Type (u + 1) where
  /-- Unified sort type hosting constituent and newly added sorts. -/
  UnitedSorts : Type u
  /-- Partial isomorphism embedding `sig₁.Sorts` into `UnitedSorts`. -/
  subSorts₁ : PartialIso sig₁.Sorts UnitedSorts
  /-- Partial isomorphism embedding `sig₂.Sorts` into `UnitedSorts`. -/
  subSorts₂ : PartialIso sig₂.Sorts UnitedSorts
  /-- Element variable family for new sorts absent from both `sig₁` and `sig₂`. -/
  evExt : ∀ s : UnitedSorts, subSorts₁.invFun s = none → subSorts₂.invFun s = none → Type u
  /-- Set variable family for new sorts absent from both `sig₁` and `sig₂`. -/
  svExt : ∀ s : UnitedSorts, subSorts₁.invFun s = none → subSorts₂.invFun s = none → Type u
  /-- Unified symbol type hosting constituent and newly added symbols. -/
  UnitedSymb : Type u
  /-- Partial isomorphism embedding `sig₁.Symb` into `UnitedSymb`. -/
  subSymb₁ : PartialIso sig₁.Symb UnitedSymb
  /-- Partial isomorphism embedding `sig₂.Symb` into `UnitedSymb`. -/
  subSymb₂ : PartialIso sig₂.Symb UnitedSymb
  /-- Parameter sort list for new symbols absent from both `sig₁` and `sig₂`. -/
  argsExt :
    ∀ σ : UnitedSymb, subSymb₁.invFun σ = none → subSymb₂.invFun σ = none → List UnitedSorts
  /-- Return sort for new symbols absent from both `sig₁` and `sig₂`. -/
  retExt : ∀ σ : UnitedSymb, subSymb₁.invFun σ = none → subSymb₂.invFun σ = none → UnitedSorts

/-- Construct the extended signature specified by `G : Extendable sig₁ sig₂` via a three-way case
split preferring `sig₁`, then `sig₂`, and finally dispatching to `G.evExt`, `G.svExt`, `G.argsExt`,
and `G.retExt` when both partial inverses return `none`. -/
@[expose] def extendSig {sig₁ sig₂ : Signature.{u}} (G : Extendable sig₁ sig₂) : Signature.{u} where
  Sorts := G.UnitedSorts
  EV s :=
    match h₁ : G.subSorts₁.invFun s with
    | some s₁ => sig₁.EV s₁
    | none =>
      match h₂ : G.subSorts₂.invFun s with
      | some s₂ => sig₂.EV s₂
      | none => G.evExt s h₁ h₂
  SV s :=
    match h₁ : G.subSorts₁.invFun s with
    | some s₁ => sig₁.SV s₁
    | none =>
      match h₂ : G.subSorts₂.invFun s with
      | some s₂ => sig₂.SV s₂
      | none => G.svExt s h₁ h₂
  Symb := G.UnitedSymb
  params σ :=
    match h₁ : G.subSymb₁.invFun σ with
    | some σ₁ => (sig₁.params σ₁).map G.subSorts₁.toFun
    | none =>
      match h₂ : G.subSymb₂.invFun σ with
      | some σ₂ => (sig₂.params σ₂).map G.subSorts₂.toFun
      | none => G.argsExt σ h₁ h₂
  ret σ :=
    match h₁ : G.subSymb₁.invFun σ with
    | some σ₁ => G.subSorts₁.toFun (sig₁.ret σ₁)
    | none =>
      match h₂ : G.subSymb₂.invFun σ with
      | some σ₂ => G.subSorts₂.toFun (sig₂.ret σ₂)
      | none => G.retExt σ h₁ h₂

section ExtendSigAPI
variable {sig₁ sig₂ : Signature.{u}} (G : Extendable sig₁ sig₂)

@[simp] theorem extendSig_sorts : (extendSig G).Sorts = G.UnitedSorts := by rfl
@[simp] theorem extendSig_symb : (extendSig G).Symb = G.UnitedSymb := by rfl

/-- When `G.subSorts₁.invFun s = some s₁`, `(extendSig G).EV s` equals `sig₁.EV s₁`. -/
theorem extendSig_ev_of_sub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : (extendSig G).EV s = sig₁.EV s₁ := by
  dsimp [extendSig]; split <;> rename_i h₁' <;> rw [h₁] at h₁' <;> cases h₁'; rfl

/-- When `G.subSorts₁.invFun s = none` and `G.subSorts₂.invFun s = some s₂`, `(extendSig G).EV s`
equals `sig₂.EV s₂`. -/
theorem extendSig_ev_of_none_of_sub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = some s₂) :
    (extendSig G).EV s = sig₂.EV s₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split <;> rename_i h₂' <;> rw [h₂] at h₂' <;> cases h₂'; rfl

/-- When both sort partial inverses return `none`, `(extendSig G).EV s` equals `G.evExt s h₁ h₂`. -/
theorem extendSig_ev_of_none_of_none {s : G.UnitedSorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = none) :
    (extendSig G).EV s = G.evExt s h₁ h₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

/-- When `G.subSorts₁.invFun s = some s₁`, `(extendSig G).SV s` equals `sig₁.SV s₁`. -/
theorem extendSig_sv_of_sub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : (extendSig G).SV s = sig₁.SV s₁ := by
  dsimp [extendSig]; split <;> rename_i h₁' <;> rw [h₁] at h₁' <;> cases h₁'; rfl

/-- When `G.subSorts₁.invFun s = none` and `G.subSorts₂.invFun s = some s₂`, `(extendSig G).SV s`
equals `sig₂.SV s₂`. -/
theorem extendSig_sv_of_none_of_sub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = some s₂) :
    (extendSig G).SV s = sig₂.SV s₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split <;> rename_i h₂' <;> rw [h₂] at h₂' <;> cases h₂'; rfl

/-- When both sort partial inverses return `none`, `(extendSig G).SV s` equals `G.svExt s h₁ h₂`. -/
theorem extendSig_sv_of_none_of_none {s : G.UnitedSorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = none) :
    (extendSig G).SV s = G.svExt s h₁ h₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

@[simp] theorem extendSig_ev_toFun₁ (s₁ : sig₁.Sorts) :
    (extendSig G).EV (G.subSorts₁.toFun s₁) = sig₁.EV s₁ :=
  extendSig_ev_of_sub₁ G (G.subSorts₁.left_inv s₁)
@[simp] theorem extendSig_sv_toFun₁ (s₁ : sig₁.Sorts) :
    (extendSig G).SV (G.subSorts₁.toFun s₁) = sig₁.SV s₁ :=
  extendSig_sv_of_sub₁ G (G.subSorts₁.left_inv s₁)

/-- Equivalence `sig₁.EV s₁ ≃ (extendSig G).EV s` whenever `G.subSorts₁.invFun s = some s₁`. -/
@[expose] def extendEVEquivOfSub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : sig₁.EV s₁ ≃ (extendSig G).EV s :=
  Equiv.cast (extendSig_ev_of_sub₁ G h₁).symm
/-- Equivalence `sig₁.SV s₁ ≃ (extendSig G).SV s` whenever `G.subSorts₁.invFun s = some s₁`. -/
@[expose] def extendSVEquivOfSub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) : sig₁.SV s₁ ≃ (extendSig G).SV s :=
  Equiv.cast (extendSig_sv_of_sub₁ G h₁).symm
/-- Equivalence `sig₁.EV s₁ ≃ (extendSig G).EV (G.subSorts₁.toFun s₁)`. -/
@[expose] def extendEVEquivToFun₁ (s₁ : sig₁.Sorts) :
    sig₁.EV s₁ ≃ (extendSig G).EV (G.subSorts₁.toFun s₁) :=
  extendEVEquivOfSub₁ G (G.subSorts₁.left_inv s₁)
/-- Equivalence `sig₁.SV s₁ ≃ (extendSig G).SV (G.subSorts₁.toFun s₁)`. -/
@[expose] def extendSVEquivToFun₁ (s₁ : sig₁.Sorts) :
    sig₁.SV s₁ ≃ (extendSig G).SV (G.subSorts₁.toFun s₁) :=
  extendSVEquivOfSub₁ G (G.subSorts₁.left_inv s₁)

/-- First branch of `(extendSig G).params`: symbols originating from `sig₁` map parameter sorts
via `G.subSorts₁.toFun`. -/
theorem extendSig_params_of_sub₁ {σ : G.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : G.subSymb₁.invFun σ = some σ₁) :
    (extendSig G).params σ = (sig₁.params σ₁).map G.subSorts₁.toFun := by
  dsimp [extendSig]; split <;> rename_i h₁' <;> rw [h₁] at h₁' <;> cases h₁'; rfl

/-- Second branch of `(extendSig G).params`: symbols absent from `sig₁` and originating from `sig₂`
map parameter sorts via `G.subSorts₂.toFun`. -/
theorem extendSig_params_of_none_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₁ : G.subSymb₁.invFun σ = none) (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (extendSig G).params σ = (sig₂.params σ₂).map G.subSorts₂.toFun := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split <;> rename_i h₂' <;> rw [h₂] at h₂' <;> cases h₂'; rfl

/-- Third branch of `(extendSig G).params`: genuinely new symbols absent from both `sig₁` and `sig₂`
use the externally supplied parameter list `G.argsExt σ h₁ h₂`. -/
theorem extendSig_params_of_none_of_none {σ : G.UnitedSymb}
    (h₁ : G.subSymb₁.invFun σ = none) (h₂ : G.subSymb₂.invFun σ = none) :
    (extendSig G).params σ = G.argsExt σ h₁ h₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

/-- First branch of `(extendSig G).ret`: symbols originating from `sig₁` map their return sort via
`G.subSorts₁.toFun`. -/
theorem extendSig_ret_of_sub₁ {σ : G.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : G.subSymb₁.invFun σ = some σ₁) :
    (extendSig G).ret σ = G.subSorts₁.toFun (sig₁.ret σ₁) := by
  dsimp [extendSig]; split <;> rename_i h₁' <;> rw [h₁] at h₁' <;> cases h₁'; rfl

/-- Second branch of `(extendSig G).ret`: symbols absent from `sig₁` and originating from `sig₂`
map their return sort via `G.subSorts₂.toFun`. -/
theorem extendSig_ret_of_none_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₁ : G.subSymb₁.invFun σ = none) (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (extendSig G).ret σ = G.subSorts₂.toFun (sig₂.ret σ₂) := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split <;> rename_i h₂' <;> rw [h₂] at h₂' <;> cases h₂'; rfl

/-- Third branch of `(extendSig G).ret`: genuinely new symbols absent from both `sig₁` and `sig₂`
use the externally supplied return sort `G.retExt σ h₁ h₂`. -/
theorem extendSig_ret_of_none_of_none {σ : G.UnitedSymb}
    (h₁ : G.subSymb₁.invFun σ = none) (h₂ : G.subSymb₂.invFun σ = none) :
    (extendSig G).ret σ = G.retExt σ h₁ h₂ := by
  dsimp [extendSig]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

@[simp] theorem extendSig_params_toFun₁ (σ₁ : sig₁.Symb) :
    (extendSig G).params (G.subSymb₁.toFun σ₁) = (sig₁.params σ₁).map G.subSorts₁.toFun :=
  extendSig_params_of_sub₁ G (G.subSymb₁.left_inv σ₁)

@[simp] theorem extendSig_ret_toFun₁ (σ₁ : sig₁.Symb) :
    (extendSig G).ret (G.subSymb₁.toFun σ₁) = G.subSorts₁.toFun (sig₁.ret σ₁) :=
  extendSig_ret_of_sub₁ G (G.subSymb₁.left_inv σ₁)

/-- Left constituent signature-order embedding `SigLe sig₁ (extendSig G)`, satisfying
`(sigLeExtendLeft G).sortPartial = G.subSorts₁` and `(sigLeExtendLeft G).symbPartial = G.subSymb₁`
without requiring overlap-agreement axioms on `G`. -/
@[expose] def sigLeExtendLeft : SigLe sig₁ (extendSig G) :=
  SigLe.ofEmbedding G.subSorts₁ G.subSymb₁ (extendEVEquivToFun₁ G) (extendSVEquivToFun₁ G)
    (fun σ₁ ↦ (extendSig_params_toFun₁ G σ₁).symm) (fun σ₁ ↦ (extendSig_ret_toFun₁ G σ₁).symm)

@[simp] theorem sigLeExtendLeft_sortPartial : (sigLeExtendLeft G).sortPartial = G.subSorts₁ := by
  ext <;> rfl
@[simp] theorem sigLeExtendLeft_symbPartial : (sigLeExtendLeft G).symbPartial = G.subSymb₁ := by
  ext <;> rfl
@[simp] theorem sigLeExtendLeft_evEquiv (s₁ : sig₁.Sorts) :
    (sigLeExtendLeft G).evEquiv s₁ = extendEVEquivToFun₁ G s₁ :=
  SigLe.ofEmbedding_evEquiv _ _ _ _ _ _ s₁
@[simp] theorem sigLeExtendLeft_svEquiv (s₁ : sig₁.Sorts) :
    (sigLeExtendLeft G).svEquiv s₁ = extendSVEquivToFun₁ G s₁ :=
  SigLe.ofEmbedding_svEquiv _ _ _ _ _ _ s₁

end ExtendSigAPI

/-- Every `Combinable sig₁ sig₂` witness canonically induces an `Extendable sig₁ sig₂` witness
whose external fallback branches are refuted by `noJunkSorts` and `noJunkSymb`. -/
@[expose] def Combinable.toExtendable {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂) :
    Extendable sig₁ sig₂ where
  UnitedSorts := G.UnitedSorts
  subSorts₁ := G.subSorts₁
  subSorts₂ := G.subSorts₂
  evExt s h₁ h₂ := False.elim (by
    have hs := G.isSome_subSorts₂_of_none h₁; rw [h₂] at hs; cases hs)
  svExt s h₁ h₂ := False.elim (by
    have hs := G.isSome_subSorts₂_of_none h₁; rw [h₂] at hs; cases hs)
  UnitedSymb := G.UnitedSymb
  subSymb₁ := G.subSymb₁
  subSymb₂ := G.subSymb₂
  argsExt σ h₁ h₂ := False.elim (by
    have hσ := G.isSome_subSymb₂_of_none h₁; rw [h₂] at hσ; cases hσ)
  retExt σ h₁ h₂ := False.elim (by
    have hσ := G.isSome_subSymb₂_of_none h₁; rw [h₂] at hσ; cases hσ)

/-- Extending along `G.toExtendable` for a `Combinable` witness `G` produces the exact combined
signature `combine G`. -/
@[simp] theorem extendSig_toExtendable {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂) :
    extendSig G.toExtendable = combine G := by
  have hev : (extendSig G.toExtendable).EV = (combine G).EV := by
    funext s
    rcases h₁ : G.subSorts₁.invFun s with _ | s₁
    · rcases G.noJunkSorts s with ⟨s₁', hs₁'⟩ | ⟨s₂, hs₂⟩
      · rw [h₁] at hs₁'; cases hs₁'
      · exact (extendSig_ev_of_none_of_sub₂ G.toExtendable h₁ hs₂).trans
          (combine_ev_of_none_of_sub₂ G h₁ hs₂).symm
    · exact (extendSig_ev_of_sub₁ G.toExtendable h₁).trans (combine_ev_of_sub₁ G h₁).symm
  have hsv : (extendSig G.toExtendable).SV = (combine G).SV := by
    funext s
    rcases h₁ : G.subSorts₁.invFun s with _ | s₁
    · rcases G.noJunkSorts s with ⟨s₁', hs₁'⟩ | ⟨s₂, hs₂⟩
      · rw [h₁] at hs₁'; cases hs₁'
      · exact (extendSig_sv_of_none_of_sub₂ G.toExtendable h₁ hs₂).trans
          (combine_sv_of_none_of_sub₂ G h₁ hs₂).symm
    · exact (extendSig_sv_of_sub₁ G.toExtendable h₁).trans (combine_sv_of_sub₁ G h₁).symm
  have hpar : (extendSig G.toExtendable).params = (combine G).params := by
    funext σ
    rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
    · rcases G.noJunkSymb σ with ⟨σ₁', hσ₁'⟩ | ⟨σ₂, hσ₂⟩
      · rw [h₁] at hσ₁'; cases hσ₁'
      · exact (extendSig_params_of_none_of_sub₂ G.toExtendable h₁ hσ₂).trans
          (combine_params_of_sub₂ G hσ₂).symm
    · exact (extendSig_params_of_sub₁ G.toExtendable h₁).trans (combine_params_of_sub₁ G h₁).symm
  have hret : (extendSig G.toExtendable).ret = (combine G).ret := by
    funext σ
    rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
    · rcases G.noJunkSymb σ with ⟨σ₁', hσ₁'⟩ | ⟨σ₂, hσ₂⟩
      · rw [h₁] at hσ₁'; cases hσ₁'
      · exact (extendSig_ret_of_none_of_sub₂ G.toExtendable h₁ hσ₂).trans
          (combine_ret_of_sub₂ G hσ₂).symm
    · exact (extendSig_ret_of_sub₁ G.toExtendable h₁).trans (combine_ret_of_sub₁ G h₁).symm
  exact (Signature.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, heq_of_eq hev, heq_of_eq hsv, rfl, heq_of_eq hpar, heq_of_eq hret⟩

/-! ### Overlap-compatible signature extensions, right embedding, and commutativity -/

/-- Overlap-compatible signature extension witness extending `Extendable sig₁ sig₂` with agreement
of element variables, set variables, parameter sort lists, and return sorts on all sorts and
symbols shared between `sig₁` and `sig₂`. -/
structure CompatibleExtendable (sig₁ sig₂ : Signature.{u}) : Type (u + 1) extends
    Extendable sig₁ sig₂ where
  /-- Element variable types agree up to equivalence on shared sorts. -/
  evAgree :
    ∀ (s : UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      subSorts₁.invFun s = some s₁ → subSorts₂.invFun s = some s₂ → (sig₁.EV s₁ ≃ sig₂.EV s₂)
  /-- Set variable types agree up to equivalence on shared sorts. -/
  svAgree :
    ∀ (s : UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      subSorts₁.invFun s = some s₁ → subSorts₂.invFun s = some s₂ → (sig₁.SV s₁ ≃ sig₂.SV s₂)
  /-- Parameter sort lists agree in `UnitedSorts` on shared symbols. -/
  argsAgree :
    ∀ (σ : UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb),
      subSymb₁.invFun σ = some σ₁ → subSymb₂.invFun σ = some σ₂ →
        (sig₁.params σ₁).map subSorts₁.toFun = (sig₂.params σ₂).map subSorts₂.toFun
  /-- Return sorts agree in `UnitedSorts` on shared symbols. -/
  retAgree :
    ∀ (σ : UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb),
      subSymb₁.invFun σ = some σ₁ → subSymb₂.invFun σ = some σ₂ →
        subSorts₁.toFun (sig₁.ret σ₁) = subSorts₂.toFun (sig₂.ret σ₂)

/-- Every `Combinable sig₁ sig₂` witness canonically induces a `CompatibleExtendable sig₁ sig₂`
witness. -/
@[expose]
def Combinable.toCompatibleExtendable {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂) :
    CompatibleExtendable sig₁ sig₂ where
  toExtendable := G.toExtendable
  evAgree := G.evAgree
  svAgree := G.svAgree
  argsAgree := G.argsAgree
  retAgree := G.retAgree

section CompatibleExtendableAPI
variable {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂)

/-- Equivalence `sig₂.EV s₂ ≃ (extendSig G.toExtendable).EV s` whenever
`G.subSorts₂.invFun s = some s₂`. -/
@[expose] def extendEVEquivOfSub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.subSorts₂.invFun s = some s₂) : sig₂.EV s₂ ≃ (extendSig G.toExtendable).EV s :=
  match h₁ : G.subSorts₁.invFun s with
  | some s₁ => (G.evAgree s s₁ s₂ h₁ h₂).symm.trans (extendEVEquivOfSub₁ G.toExtendable h₁)
  | none => Equiv.cast (extendSig_ev_of_none_of_sub₂ G.toExtendable h₁ h₂).symm

/-- Equivalence `sig₂.SV s₂ ≃ (extendSig G.toExtendable).SV s` whenever
`G.subSorts₂.invFun s = some s₂`. -/
@[expose] def extendSVEquivOfSub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : G.subSorts₂.invFun s = some s₂) : sig₂.SV s₂ ≃ (extendSig G.toExtendable).SV s :=
  match h₁ : G.subSorts₁.invFun s with
  | some s₁ => (G.svAgree s s₁ s₂ h₁ h₂).symm.trans (extendSVEquivOfSub₁ G.toExtendable h₁)
  | none => Equiv.cast (extendSig_sv_of_none_of_sub₂ G.toExtendable h₁ h₂).symm

/-- Equivalence `sig₂.EV s₂ ≃ (extendSig G.toExtendable).EV (G.subSorts₂.toFun s₂)`. -/
@[expose] def extendEVEquivToFun₂ (s₂ : sig₂.Sorts) :
    sig₂.EV s₂ ≃ (extendSig G.toExtendable).EV (G.subSorts₂.toFun s₂) :=
  extendEVEquivOfSub₂ G (G.subSorts₂.left_inv s₂)

/-- Equivalence `sig₂.SV s₂ ≃ (extendSig G.toExtendable).SV (G.subSorts₂.toFun s₂)`. -/
@[expose] def extendSVEquivToFun₂ (s₂ : sig₂.Sorts) :
    sig₂.SV s₂ ≃ (extendSig G.toExtendable).SV (G.subSorts₂.toFun s₂) :=
  extendSVEquivOfSub₂ G (G.subSorts₂.left_inv s₂)

/-- Parameter sort list of a symbol originating from `sig₂` in `extendSig G.toExtendable`. -/
theorem extendSig_params_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (extendSig G.toExtendable).params σ = (sig₂.params σ₂).map G.subSorts₂.toFun := by
  rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
  · exact extendSig_params_of_none_of_sub₂ G.toExtendable h₁ h₂
  · exact (extendSig_params_of_sub₁ G.toExtendable h₁).trans (G.argsAgree σ σ₁ σ₂ h₁ h₂)

/-- Return sort of a symbol originating from `sig₂` in `extendSig G.toExtendable`. -/
theorem extendSig_ret_of_sub₂ {σ : G.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₂ : G.subSymb₂.invFun σ = some σ₂) :
    (extendSig G.toExtendable).ret σ = G.subSorts₂.toFun (sig₂.ret σ₂) := by
  rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
  · exact extendSig_ret_of_none_of_sub₂ G.toExtendable h₁ h₂
  · exact (extendSig_ret_of_sub₁ G.toExtendable h₁).trans (G.retAgree σ σ₁ σ₂ h₁ h₂)

@[simp] theorem extendSig_params_toFun₂ (σ₂ : sig₂.Symb) :
    (extendSig G.toExtendable).params (G.subSymb₂.toFun σ₂) =
      (sig₂.params σ₂).map G.subSorts₂.toFun :=
  extendSig_params_of_sub₂ G (G.subSymb₂.left_inv σ₂)

@[simp] theorem extendSig_ret_toFun₂ (σ₂ : sig₂.Symb) :
    (extendSig G.toExtendable).ret (G.subSymb₂.toFun σ₂) = G.subSorts₂.toFun (sig₂.ret σ₂) :=
  extendSig_ret_of_sub₂ G (G.subSymb₂.left_inv σ₂)

/-- Right constituent signature-order embedding `SigLe sig₂ (extendSig G.toExtendable)`. -/
@[expose] def sigLeExtendRight : SigLe sig₂ (extendSig G.toExtendable) :=
  SigLe.ofEmbedding G.subSorts₂ G.subSymb₂ (extendEVEquivToFun₂ G) (extendSVEquivToFun₂ G)
    (fun σ₂ ↦ (extendSig_params_toFun₂ G σ₂).symm) (fun σ₂ ↦ (extendSig_ret_toFun₂ G σ₂).symm)

@[simp] theorem sigLeExtendRight_sortPartial : (sigLeExtendRight G).sortPartial = G.subSorts₂ := by
  ext <;> rfl
@[simp] theorem sigLeExtendRight_symbPartial : (sigLeExtendRight G).symbPartial = G.subSymb₂ := by
  ext <;> rfl
@[simp] theorem sigLeExtendRight_evEquiv (s₂ : sig₂.Sorts) :
    (sigLeExtendRight G).evEquiv s₂ = extendEVEquivToFun₂ G s₂ :=
  SigLe.ofEmbedding_evEquiv _ _ _ _ _ _ s₂
@[simp] theorem sigLeExtendRight_svEquiv (s₂ : sig₂.Sorts) :
    (sigLeExtendRight G).svEquiv s₂ = extendSVEquivToFun₂ G s₂ :=
  SigLe.ofEmbedding_svEquiv _ _ _ _ _ _ s₂

end CompatibleExtendableAPI

/-- Symmetric `CompatibleExtendable sig₂ sig₁` witness obtained by swapping the two constituent
signatures and their partial-isomorphism embeddings while preserving the external extension data. -/
def compatibleExtendableComm {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂) :
    CompatibleExtendable sig₂ sig₁ where
  UnitedSorts := G.UnitedSorts
  subSorts₁ := G.subSorts₂
  subSorts₂ := G.subSorts₁
  evExt s h₂ h₁ := G.evExt s h₁ h₂
  svExt s h₂ h₁ := G.svExt s h₁ h₂
  UnitedSymb := G.UnitedSymb
  subSymb₁ := G.subSymb₂
  subSymb₂ := G.subSymb₁
  argsExt σ h₂ h₁ := G.argsExt σ h₁ h₂
  retExt σ h₂ h₁ := G.retExt σ h₁ h₂
  evAgree s s₂ s₁ h₂ h₁ := (G.evAgree s s₁ s₂ h₁ h₂).symm
  svAgree s s₂ s₁ h₂ h₁ := (G.svAgree s s₁ s₂ h₁ h₂).symm
  argsAgree σ σ₂ σ₁ h₂ h₁ := (G.argsAgree σ σ₁ σ₂ h₁ h₂).symm
  retAgree σ σ₂ σ₁ h₂ h₁ := (G.retAgree σ σ₁ σ₂ h₁ h₂).symm

/-- Specification-based signature extension is commutative up to `SigEquiv` over any
`CompatibleExtendable` witness. -/
def extendSigComm {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂) :
    (G' : CompatibleExtendable sig₂ sig₁) ×
      SigEquiv (extendSig G.toExtendable) (extendSig G'.toExtendable) :=
  let G' := compatibleExtendableComm G
  ⟨G', {
    sortEquiv := Equiv.refl G.UnitedSorts
    symbEquiv := Equiv.refl G.UnitedSymb
    evEquiv s :=
      match h₁ : G.subSorts₁.invFun s with
      | some s₁ => (extendEVEquivOfSub₁ G.toExtendable h₁).symm.trans (extendEVEquivOfSub₂ G' h₁)
      | none =>
        match h₂ : G.subSorts₂.invFun s with
        | some s₂ =>
          (extendEVEquivOfSub₂ G h₂).symm.trans (extendEVEquivOfSub₁ G'.toExtendable h₂)
        | none =>
          Equiv.cast ((extendSig_ev_of_none_of_none G.toExtendable h₁ h₂).trans
            (extendSig_ev_of_none_of_none G'.toExtendable h₂ h₁).symm)
    svEquiv s :=
      match h₁ : G.subSorts₁.invFun s with
      | some s₁ => (extendSVEquivOfSub₁ G.toExtendable h₁).symm.trans (extendSVEquivOfSub₂ G' h₁)
      | none =>
        match h₂ : G.subSorts₂.invFun s with
        | some s₂ =>
          (extendSVEquivOfSub₂ G h₂).symm.trans (extendSVEquivOfSub₁ G'.toExtendable h₂)
        | none =>
          Equiv.cast ((extendSig_sv_of_none_of_none G.toExtendable h₁ h₂).trans
            (extendSig_sv_of_none_of_none G'.toExtendable h₂ h₁).symm)
    params_eq := by
      intro σ
      change ((extendSig G.toExtendable).params σ).map id = (extendSig G'.toExtendable).params σ
      rw [List.map_id]
      rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
      · rcases h₂ : G.subSymb₂.invFun σ with _ | σ₂
        · exact (extendSig_params_of_none_of_none G.toExtendable h₁ h₂).trans
            (extendSig_params_of_none_of_none G'.toExtendable h₂ h₁).symm
        · exact (extendSig_params_of_none_of_sub₂ G.toExtendable h₁ h₂).trans
            (extendSig_params_of_sub₁ G'.toExtendable h₂).symm
      · exact (extendSig_params_of_sub₁ G.toExtendable h₁).trans
          (extendSig_params_of_sub₂ G' h₁).symm
    ret_eq := by
      intro σ
      change (extendSig G.toExtendable).ret σ = (extendSig G'.toExtendable).ret σ
      rcases h₁ : G.subSymb₁.invFun σ with _ | σ₁
      · rcases h₂ : G.subSymb₂.invFun σ with _ | σ₂
        · exact (extendSig_ret_of_none_of_none G.toExtendable h₁ h₂).trans
            (extendSig_ret_of_none_of_none G'.toExtendable h₂ h₁).symm
        · exact (extendSig_ret_of_none_of_sub₂ G.toExtendable h₁ h₂).trans
            (extendSig_ret_of_sub₁ G'.toExtendable h₂).symm
      · exact (extendSig_ret_of_sub₁ G.toExtendable h₁).trans (extendSig_ret_of_sub₂ G' h₁).symm
  }⟩

/-! ### Valuation unlifting and semantic preservation along `SigLe` -/

section SigLeSemantics
variable {sig₁ sig : Signature.{u}}

private theorem mem_eqRec_set {S : Type u} (C : S → Type u) {s₁ s₂ : S} (h : s₁ = s₂)
    (A : Set (C s₁)) (y : C s₂) :
    y ∈ (h ▸ A : Set (C s₂)) ↔ (h.symm ▸ y : C s₁) ∈ A := by
  cases h; rfl

private theorem eqRec_back_forth_set {S : Type u} (C : S → Type u) {s₁ s₂ : S} (h : s₁ = s₂)
    (A : Set (C s₁)) :
    (h ▸ (h ▸ A : Set (C s₂)) : Set (C s₁)) = A := by
  cases h; rfl

private theorem evalAux_castSort (M : Model sig) (ρ : Valuation sig M)
    {ex mu : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    evalAux M ρ benvE benvS (h ▸ φ : Pattern sig ex mu s₂) =
      (h ▸ evalAux M ρ benvE benvS φ : Set (M.carrier s₂)) := by
  cases h; rfl

private theorem evalListAux_castIdx (M : Model sig) (ρ : Valuation sig M)
    {ex mu l₁ l₂ : List sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (h : l₁ = l₂) (args : PatternList sig ex mu l₁) :
    evalListAux M ρ benvE benvS (PatternList.castIdx h args) =
      HList.castIdx h (evalListAux M ρ benvE benvS args) := by
  cases h; rfl

/-- Unlift a variable valuation `ρ : Valuation sig M` along `H : SigLe sig₁ sig` and a family of
carrier equivalences `e : ∀ s₁, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁)`. -/
def devalOver (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (ρ : Valuation sig M) : Valuation sig₁ M₁ where
  evarVal s₁ x := (e s₁).symm (ρ.evarVal (H.sortPartial.toFun s₁) (H.evEquiv s₁ x))
  svarVal s₁ X := (e s₁).symm '' ρ.svarVal (H.sortPartial.toFun s₁) (H.svEquiv s₁ X)

private theorem appExt_lift_over (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (σ₁ : sig₁.Symb)
    (happ : ∀ as₁ : HList M₁.carrier (sig₁.params σ₁),
      M.app (H.symbPartial.toFun σ₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ e s₁))) =
        H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.app σ₁ as₁))
    (As₁ : HList (fun s₁ ↦ Set (M₁.carrier s₁)) (sig₁.params σ₁)) :
    M.appExt (H.symbPartial.toFun σ₁)
      (HList.castIdx (H.params_eq σ₁)
        ((HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun
          (sig₁.params σ₁)).symm (As₁.map fun s₁ S ↦ e s₁ '' S))) =
      (H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.appExt σ₁ As₁) :
        Set (M.carrier (sig.ret (H.symbPartial.toFun σ₁)))) := by
  let equivArgs : HList M₁.carrier (sig₁.params σ₁) ≃
      HList M.carrier (sig.params (H.symbPartial.toFun σ₁)) :=
    (HList.equivMap e (sig₁.params σ₁)).trans
      ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm.trans
        (HList.castIdx (H.params_eq σ₁)))
  have hmem_iff : ∀ as₁ : HList M₁.carrier (sig₁.params σ₁),
      HList.memSet (equivArgs as₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun
            (sig₁.params σ₁)).symm (As₁.map fun s₁ S ↦ e s₁ '' S))) ↔
        HList.memSet as₁ As₁ := by
    intro as₁
    dsimp [equivArgs]
    rw [HList.memSet_castIdx, HList.memSet_mapMoveEquiv_symm, HList.equivMap_eq_map,
      HList.memSet_map_image_equiv, HList.map_comp]
    have hmap : as₁.map (fun a x ↦ (e a).symm (e a x)) = as₁ :=
      (HList.map_congr as₁ (fun a x ↦ (e a).symm_apply_apply x)).trans (HList.map_id as₁)
    rw [hmap]
  ext y
  rw [mem_appExt_iff, mem_eqRec_set M.carrier (H.ret_eq σ₁)]
  constructor
  · rintro ⟨bs, hmem, hy⟩
    let as₁ := equivArgs.symm bs
    have hbs : bs = equivArgs as₁ := (equivArgs.apply_symm_apply bs).symm
    rw [hbs, hmem_iff as₁] at hmem
    rw [hbs] at hy
    dsimp [equivArgs] at hy
    rw [HList.equivMap_eq_map, happ as₁, mem_eqRec_set M.carrier (H.ret_eq σ₁)] at hy
    rcases hy with ⟨z, hz, hzy⟩
    exact ⟨z, mem_appExt_iff.mpr ⟨as₁, hmem, hz⟩, hzy⟩
  · rintro ⟨z, hz, hzy⟩
    rcases mem_appExt_iff.mp hz with ⟨as₁, has₁, hzApp⟩
    refine ⟨equivArgs as₁, (hmem_iff as₁).mpr has₁, ?_⟩
    dsimp [equivArgs]
    rw [HList.equivMap_eq_map, happ as₁, mem_eqRec_set M.carrier (H.ret_eq σ₁)]
    exact ⟨z, hzApp, hzy⟩

mutual

private theorem evalAux_lift_over (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (happ : ∀ (σ₁ : sig₁.Symb) (as₁ : HList M₁.carrier (sig₁.params σ₁)),
      M.app (H.symbPartial.toFun σ₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ e s₁))) =
        H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.app σ₁ as₁))
    (ρ : Valuation sig M) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (benvE₁ : ∀ r, In r ex → Option (M₁.carrier r)) →
      (benvS₁ : ∀ r, In r mu → Option (Set (M₁.carrier r))) →
      (benvE : ∀ r', In r' (ex.map H.sortPartial.toFun) → Option (M.carrier r')) →
      (benvS : ∀ r', In r' (mu.map H.sortPartial.toFun) → Option (Set (M.carrier r'))) →
      (∀ r (i : In r ex),
        benvE (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = (benvE₁ r i).map (e r)) →
      (∀ r (i : In r mu),
        benvS (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvS₁ r i).map (fun A ↦ e r '' A)) →
      (φ : Pattern sig₁ ex mu s) →
      evalAux M ρ benvE benvS (lift H φ) =
        e s '' evalAux M₁ (devalOver H e ρ) benvE₁ benvS₁ φ
  | _, _, _, _, _, _, _, _, _, .fevar _ => by simp [devalOver]
  | _, _, _, _, _, _, _, _, _, .fsvar _ => by simp [devalOver, Equiv.image_symm_image]
  | _, _, s, benvE₁, _, benvE, _, hbE, _, .bevar i => by
      simp only [lift_bevar, evalAux_bevar, hbE s i]; cases benvE₁ s i <;> simp
  | _, _, s, _, benvS₁, _, benvS, _, hbS, .bsvar i => by
      simp only [lift_bsvar, evalAux_bsvar, hbS s i]; cases benvS₁ s i <;> simp
  | _, _, _, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .app σ₁ args => by
      simp only [lift_app, evalAux_app]
      rw [evalAux_castSort M ρ benvE benvS (H.ret_eq σ₁), evalAux_app, evalListAux_castIdx,
        evalListAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS args,
        appExt_lift_over H e σ₁ (happ σ₁)]
      exact eqRec_back_forth_set M.carrier (H.ret_eq σ₁) _
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .not φ => by
      simp only [lift_not, evalAux_not,
        evalAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS φ]
      exact ((e s).image_compl _).symm
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .and φ₁ φ₂ => by
      simp only [lift_and, evalAux_and,
        evalAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS φ₁,
        evalAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS φ₂]
      exact (Set.image_inter (e s).injective).symm
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .exists_ s' φ => by
      simp only [lift_exists, evalAux_exists]
      rw [← (e s').surjective.iUnion_comp]
      have hbody : ∀ c₁ : M₁.carrier s',
          evalAux M ρ (consBEnv (some (e s' c₁)) benvE) benvS (lift H φ) =
            e s '' evalAux M₁ (devalOver H e ρ) (consBEnv (some c₁) benvE₁) benvS₁ φ :=
        fun c₁ ↦ evalAux_lift_over H e happ ρ (consBEnv (some c₁) benvE₁) benvS₁
          (consBEnv (some (e s' c₁)) benvE) benvS
          (fun r i ↦ by cases i with | inEq => rfl | inCons j => exact hbE r j) hbS φ
      ext y
      simp [hbody]
  | _, _, s, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .mu φ => by
      simp only [lift_mu, evalAux_mu]
      refine Equiv.image_lfpSet (e s)
        (fun A ↦ evalAux M₁ (devalOver H e ρ) benvE₁ (consBEnv (some A) benvS₁) φ)
        (fun B ↦ evalAux M ρ benvE (consBEnv (some B) benvS) (lift H φ)) ?_
      intro B
      exact evalAux_lift_over H e happ ρ benvE₁ (consBEnv (some ((e s).symm '' B)) benvS₁)
        benvE (consBEnv (some B) benvS) hbE
        (fun r i ↦ by
          cases i with
          | inEq => simp [Equiv.image_symm_image]
          | inCons j => exact hbS r j) φ

private theorem evalListAux_lift_over (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (happ : ∀ (σ₁ : sig₁.Symb) (as₁ : HList M₁.carrier (sig₁.params σ₁)),
      M.app (H.symbPartial.toFun σ₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ e s₁))) =
        H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.app σ₁ as₁))
    (ρ : Valuation sig M) :
    {ex mu xs : List sig₁.Sorts} →
      (benvE₁ : ∀ r, In r ex → Option (M₁.carrier r)) →
      (benvS₁ : ∀ r, In r mu → Option (Set (M₁.carrier r))) →
      (benvE : ∀ r', In r' (ex.map H.sortPartial.toFun) → Option (M.carrier r')) →
      (benvS : ∀ r', In r' (mu.map H.sortPartial.toFun) → Option (Set (M.carrier r'))) →
      (∀ r (i : In r ex),
        benvE (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = (benvE₁ r i).map (e r)) →
      (∀ r (i : In r mu),
        benvS (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) =
          (benvS₁ r i).map (fun A ↦ e r '' A)) →
      (args : PatternList sig₁ ex mu xs) →
      evalListAux M ρ benvE benvS (liftList H args) =
        (HList.mapMoveEquiv (fun s' ↦ Set (M.carrier s')) H.sortPartial.toFun xs).symm
          ((evalListAux M₁ (devalOver H e ρ) benvE₁ benvS₁ args).map fun s₁ S ↦ e s₁ '' S)
  | _, _, _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, benvE₁, benvS₁, benvE, benvS, hbE, hbS, .cons φ φs => by
      simp only [liftList_cons, evalListAux_cons, HList.map_hcons,
        HList.mapMoveEquiv_symm_apply_hcons,
        evalAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS φ,
        evalListAux_lift_over H e happ ρ benvE₁ benvS₁ benvE benvS hbE hbS φs]

end

/-- Evaluating a lifted pattern `lift H φ` in `M` under `ρ` equals the carrier-equivalence image of
evaluating `φ` in `M₁` under the unlifted valuation `devalOver H e ρ`. -/
theorem eval_lift_over (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (happ : ∀ (σ₁ : sig₁.Symb) (as₁ : HList M₁.carrier (sig₁.params σ₁)),
      M.app (H.symbPartial.toFun σ₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ e s₁))) =
        H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.app σ₁ as₁))
    (ρ : Valuation sig M) {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    (φ : Pattern sig₁ ex mu s) :
    eval M ρ (lift H φ) = e s '' eval M₁ (devalOver H e ρ) φ :=
  evalAux_lift_over H e happ ρ (fun _ _ ↦ none) (fun _ _ ↦ none)
    (fun _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ

/-- Satisfaction of closed patterns is preserved along any carrier-compatible signature-order
embedding `H : SigLe sig₁ sig`. -/
theorem satisfiesPattern_lift_over (H : SigLe sig₁ sig) {M₁ : Model sig₁} {M : Model sig}
    (e : ∀ s₁ : sig₁.Sorts, M₁.carrier s₁ ≃ M.carrier (H.sortPartial.toFun s₁))
    (happ : ∀ (σ₁ : sig₁.Symb) (as₁ : HList M₁.carrier (sig₁.params σ₁)),
      M.app (H.symbPartial.toFun σ₁)
        (HList.castIdx (H.params_eq σ₁)
          ((HList.mapMoveEquiv M.carrier H.sortPartial.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ e s₁))) =
        H.ret_eq σ₁ ▸ (e (sig₁.ret σ₁) '' M₁.app σ₁ as₁))
    {s : sig₁.Sorts} {φ : Pattern sig₁ [] [] s} (hφ : SatisfiesPattern M₁ φ) :
    SatisfiesPattern M (lift H φ) := by
  intro ρ
  rw [eval_lift_over H e happ ρ φ, hφ (devalOver H e ρ)]
  exact Set.image_univ_of_surjective (e s).surjective

end SigLeSemantics

/-! ### Specification-based model and theory extension -/

/-- Three-way sort carrier dispatch for specification-based model extension, preferring `M₁.carrier`
on sorts from `sig₁`, then `M₂.carrier` on sorts exclusive to `sig₂`, and finally `carrierExt` on
genuinely new sorts absent from both constituent signatures. -/
@[expose] def extendCarrier {sig₁ sig₂ : Signature.{u}} (G : Extendable sig₁ sig₂)
    (M₁ : Model sig₁) (M₂ : Model sig₂)
    (carrierExt : ∀ s : G.UnitedSorts,
      G.subSorts₁.invFun s = none → G.subSorts₂.invFun s = none → Type u)
    (s : G.UnitedSorts) : Type u :=
  match h₁ : G.subSorts₁.invFun s with
  | some s₁ => M₁.carrier s₁
  | none =>
    match h₂ : G.subSorts₂.invFun s with
    | some s₂ => M₂.carrier s₂
    | none => carrierExt s h₁ h₂

section ExtendCarrierAPI
variable {sig₁ sig₂ : Signature.{u}} (G : Extendable sig₁ sig₂)
  (M₁ : Model sig₁) (M₂ : Model sig₂)
  (carrierExt : ∀ s : G.UnitedSorts,
    G.subSorts₁.invFun s = none → G.subSorts₂.invFun s = none → Type u)

/-- First branch of `extendCarrier`: sorts originating from `sig₁` inherit `M₁.carrier`. -/
theorem extendCarrier_of_sub₁ {s : G.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : G.subSorts₁.invFun s = some s₁) :
    extendCarrier G M₁ M₂ carrierExt s = M₁.carrier s₁ := by
  dsimp [extendCarrier]; split <;> rename_i h₁' <;> rw [h₁] at h₁' <;> cases h₁'; rfl

/-- Second branch of `extendCarrier`: sorts absent from `sig₁` and originating from `sig₂` inherit
`M₂.carrier`. -/
theorem extendCarrier_of_none_of_sub₂ {s : G.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = some s₂) :
    extendCarrier G M₁ M₂ carrierExt s = M₂.carrier s₂ := by
  dsimp [extendCarrier]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split <;> rename_i h₂' <;> rw [h₂] at h₂' <;> cases h₂'; rfl

/-- Third branch of `extendCarrier`: genuinely new sorts use `carrierExt s h₁ h₂`. -/
theorem extendCarrier_of_none_of_none {s : G.UnitedSorts}
    (h₁ : G.subSorts₁.invFun s = none) (h₂ : G.subSorts₂.invFun s = none) :
    extendCarrier G M₁ M₂ carrierExt s = carrierExt s h₁ h₂ := by
  dsimp [extendCarrier]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

end ExtendCarrierAPI

/-- Transport equivalence between argument tuples `HList M₁.carrier l₁` and `HList M₂.carrier l₂`
along aligned parameter sort lists `l₁.map G.subSorts₁.toFun = l₂.map G.subSorts₂.toFun` induced by
`carrierAgree` on shared sorts. -/
@[expose] def sharedArgsEquiv {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂)
    {M₁ : Model sig₁} {M₂ : Model sig₂}
    (carrierAgree : ∀ (s : G.UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      G.subSorts₁.invFun s = some s₁ → G.subSorts₂.invFun s = some s₂ →
        (M₁.carrier s₁ ≃ M₂.carrier s₂)) :
    ∀ {l₁ : List sig₁.Sorts} {l₂ : List sig₂.Sorts},
      l₁.map G.subSorts₁.toFun = l₂.map G.subSorts₂.toFun →
      HList M₁.carrier l₁ ≃ HList M₂.carrier l₂
  | [], [], _ =>
    { toFun := fun | .hnil => .hnil
      invFun := fun | .hnil => .hnil
      left_inv := fun | .hnil => by rfl
      right_inv := fun | .hnil => rfl }
  | s₁ :: ts₁, s₂ :: ts₂, hl =>
    let hs : G.subSorts₁.toFun s₁ = G.subSorts₂.toFun s₂ := (List.cons.inj hl).1
    let hts : ts₁.map G.subSorts₁.toFun = ts₂.map G.subSorts₂.toFun := (List.cons.inj hl).2
    let eHead : M₁.carrier s₁ ≃ M₂.carrier s₂ :=
      carrierAgree (G.subSorts₁.toFun s₁) s₁ s₂ (G.subSorts₁.left_inv s₁)
        (hs.symm ▸ G.subSorts₂.left_inv s₂)
    let eTail := sharedArgsEquiv G carrierAgree hts
    { toFun := fun | .hcons x xs => .hcons (eHead x) (eTail xs)
      invFun := fun | .hcons y ys => .hcons (eHead.symm y) (eTail.symm ys)
      left_inv := by rintro ⟨x, xs⟩; simp [eHead, eTail]
      right_inv := by rintro ⟨y, ys⟩; simp [eHead, eTail] }

/-- Return-carrier equivalence `M₁.carrier (sig₁.ret σ₁) ≃ M₂.carrier (sig₂.ret σ₂)` on a symbol
shared between `sig₁` and `sig₂`, induced by `carrierAgree` and `G.retAgree`. -/
@[expose] def sharedRetEquiv {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂)
    {M₁ : Model sig₁} {M₂ : Model sig₂}
    (carrierAgree : ∀ (s : G.UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      G.subSorts₁.invFun s = some s₁ → G.subSorts₂.invFun s = some s₂ →
        (M₁.carrier s₁ ≃ M₂.carrier s₂))
    {σ : G.UnitedSymb} {σ₁ : sig₁.Symb} {σ₂ : sig₂.Symb}
    (hσ₁ : G.subSymb₁.invFun σ = some σ₁) (hσ₂ : G.subSymb₂.invFun σ = some σ₂) :
    M₁.carrier (sig₁.ret σ₁) ≃ M₂.carrier (sig₂.ret σ₂) :=
  carrierAgree (G.subSorts₁.toFun (sig₁.ret σ₁)) (sig₁.ret σ₁) (sig₂.ret σ₂)
    (G.subSorts₁.left_inv (sig₁.ret σ₁))
    ((G.retAgree σ σ₁ σ₂ hσ₁ hσ₂).symm ▸ G.subSorts₂.left_inv (sig₂.ret σ₂))

/-- Specification-based model extension witness over `CompatibleExtendable sig₁ sig₂` for
constituent models `M₁ : Model sig₁` and `M₂ : Model sig₂`, supplying inhabited carriers for new
sorts, carrier and symbol-application agreement on shared sorts and symbols, and polyadic symbol
interpretations `appExtNew` on new symbols over the extended carrier family. -/
structure ExtendableModel {sig₁ sig₂ : Signature.{u}} (M₁ : Model sig₁) (M₂ : Model sig₂) :
    Type (u + 1) extends CompatibleExtendable sig₁ sig₂ where
  /-- Carrier family for genuinely new sorts absent from both `sig₁` and `sig₂`. -/
  carrierExt :
    ∀ s : UnitedSorts, subSorts₁.invFun s = none → subSorts₂.invFun s = none → Type u
  /-- Inhabitant witness for every new sort carrier. -/
  inhExt :
    ∀ (s : UnitedSorts) (h₁ : subSorts₁.invFun s = none) (h₂ : subSorts₂.invFun s = none),
      carrierExt s h₁ h₂
  /-- Carrier equivalence on sorts shared between `sig₁` and `sig₂`. -/
  carrierAgree :
    ∀ (s : UnitedSorts) (s₁ : sig₁.Sorts) (s₂ : sig₂.Sorts),
      subSorts₁.invFun s = some s₁ → subSorts₂.invFun s = some s₂ →
        (M₁.carrier s₁ ≃ M₂.carrier s₂)
  /-- Compatibility of polyadic symbol interpretations on symbols shared between `sig₁` and
  `sig₂`. -/
  appAgree :
    ∀ (σ : UnitedSymb) (σ₁ : sig₁.Symb) (σ₂ : sig₂.Symb)
      (hσ₁ : subSymb₁.invFun σ = some σ₁) (hσ₂ : subSymb₂.invFun σ = some σ₂)
      (xs : HList M₁.carrier (sig₁.params σ₁)),
      sharedRetEquiv toCompatibleExtendable carrierAgree hσ₁ hσ₂ '' (M₁.app σ₁ xs) =
        M₂.app σ₂
          (sharedArgsEquiv toCompatibleExtendable carrierAgree
            (argsAgree σ σ₁ σ₂ hσ₁ hσ₂) xs)
  /-- Polyadic symbol interpretation on genuinely new symbols absent from both `sig₁` and `sig₂`. -/
  appExtNew :
    ∀ (σ : UnitedSymb) (h₁ : subSymb₁.invFun σ = none) (h₂ : subSymb₂.invFun σ = none),
      HList (extendCarrier toExtendable M₁ M₂ carrierExt) (argsExt σ h₁ h₂) →
        Set (extendCarrier toExtendable M₁ M₂ carrierExt (retExt σ h₁ h₂))

section ExtendModelAPI
variable {sig₁ sig₂ : Signature.{u}} {M₁ : Model sig₁} {M₂ : Model sig₂}
  (EM : ExtendableModel M₁ M₂)

private theorem castIdx_comp {A : Type u} {F : A → Type u} {l₁ l₂ l₃ : List A}
    (h₁₂ : l₁ = l₂) (h₂₃ : l₂ = l₃) (vs : HList F l₁) :
    HList.castIdx h₂₃ (HList.castIdx h₁₂ vs) = HList.castIdx (h₁₂.trans h₂₃) vs := by
  cases h₁₂; cases h₂₃; rfl

private theorem castIdx_self {A : Type u} {F : A → Type u} {l : List A}
    (h : l = l) (vs : HList F l) : HList.castIdx h vs = vs := by
  have hr : h = rfl := Subsingleton.elim _ _; subst hr; rfl

private theorem castIdx_hcons {A : Type u} {F : A → Type u} {x y : A} {xs ys : List A}
    (hx : y = x) (hxs : ys = xs) (h : y :: ys = x :: xs)
    (v : F y) (vs : HList F ys) :
    HList.castIdx h (.hcons v vs) = .hcons (hx ▸ v) (HList.castIdx hxs vs) := by
  have hh : h = congrArg₂ List.cons hx hxs := Subsingleton.elim _ _
  subst hh; cases hx; cases hxs; rfl

private theorem eqRec_image_eq {A : Type u} (C : A → Type u) {a b : A} {X Y : Type u}
    (hab : a = b) (f : X → C a) (g : Y → C b) (k : X → Y) (S : Set X)
    (hfg : ∀ x, (hab ▸ f x : C b) = g (k x)) :
    (hab ▸ (f '' S) : Set (C b)) = g '' (k '' S) := by
  cases hab; ext z; simp [hfg]

private theorem eqRec_trans_set {A : Type u} (C : A → Type u) {a b c : A}
    (hab : a = b) (hbc : b = c) (S : Set (C a)) :
    (hbc ▸ (hab ▸ S : Set (C b)) : Set (C c)) = (hab.trans hbc ▸ S : Set (C c)) := by
  cases hab; cases hbc; rfl

/-- Carrier equivalence `M₁.carrier s₁ ≃ extendCarrier ... s` whenever
`EM.subSorts₁.invFun s = some s₁`. -/
@[expose] def extendCarrierEquivOfSub₁ {s : EM.UnitedSorts} {s₁ : sig₁.Sorts}
    (h₁ : EM.subSorts₁.invFun s = some s₁) :
    M₁.carrier s₁ ≃ extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt s :=
  Equiv.cast (extendCarrier_of_sub₁ EM.toExtendable M₁ M₂ EM.carrierExt h₁).symm

/-- Carrier equivalence `M₁.carrier s₁ ≃ extendCarrier ... (EM.subSorts₁.toFun s₁)`. -/
@[expose] def extendCarrierEquivToFun₁ (s₁ : sig₁.Sorts) :
    M₁.carrier s₁ ≃
      extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt (EM.subSorts₁.toFun s₁) :=
  extendCarrierEquivOfSub₁ EM (EM.subSorts₁.left_inv s₁)

/-- Carrier equivalence `M₂.carrier s₂ ≃ extendCarrier ... s` whenever
`EM.subSorts₂.invFun s = some s₂`. -/
@[expose] def extendCarrierEquivOfSub₂ {s : EM.UnitedSorts} {s₂ : sig₂.Sorts}
    (h₂ : EM.subSorts₂.invFun s = some s₂) :
    M₂.carrier s₂ ≃ extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt s :=
  match h₁ : EM.subSorts₁.invFun s with
  | some s₁ => (EM.carrierAgree s s₁ s₂ h₁ h₂).symm.trans (extendCarrierEquivOfSub₁ EM h₁)
  | none =>
    Equiv.cast (extendCarrier_of_none_of_sub₂ EM.toExtendable M₁ M₂ EM.carrierExt h₁ h₂).symm

/-- Carrier equivalence `M₂.carrier s₂ ≃ extendCarrier ... (EM.subSorts₂.toFun s₂)`. -/
@[expose] def extendCarrierEquivToFun₂ (s₂ : sig₂.Sorts) :
    M₂.carrier s₂ ≃
      extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt (EM.subSorts₂.toFun s₂) :=
  extendCarrierEquivOfSub₂ EM (EM.subSorts₂.left_inv s₂)

/-- Construct the extended matching logic model over `extendSig EM.toExtendable` by three-way
dispatch across `M₁`, `M₂`, and the externally supplied extension fields `EM.carrierExt`,
`EM.inhExt`, and `EM.appExtNew`. -/
@[expose] def extendM : Model (extendSig EM.toExtendable) where
  carrier := extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt
  inh s :=
    match h₁ : EM.subSorts₁.invFun s with
    | some s₁ => extendCarrierEquivOfSub₁ EM h₁ (M₁.inh s₁)
    | none =>
      match h₂ : EM.subSorts₂.invFun s with
      | some s₂ => extendCarrierEquivOfSub₂ EM h₂ (M₂.inh s₂)
      | none =>
        (extendCarrier_of_none_of_none EM.toExtendable M₁ M₂ EM.carrierExt h₁ h₂).symm ▸
          EM.inhExt s h₁ h₂
  app σ xs :=
    let C := extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt
    match h₁ : EM.subSymb₁.invFun σ with
    | some σ₁ =>
      let xs₁ : HList M₁.carrier (sig₁.params σ₁) :=
        (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)
          (HList.castIdx (extendSig_params_of_sub₁ EM.toExtendable h₁) xs)).map
          (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm)
      (extendSig_ret_of_sub₁ EM.toExtendable h₁).symm ▸
        (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ xs₁)
    | none =>
      match h₂ : EM.subSymb₂.invFun σ with
      | some σ₂ =>
        let xs₂ : HList M₂.carrier (sig₂.params σ₂) :=
          (HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)
            (HList.castIdx (extendSig_params_of_none_of_sub₂ EM.toExtendable h₁ h₂) xs)).map
            (fun s₂ ↦ (extendCarrierEquivToFun₂ EM s₂).symm)
        (extendSig_ret_of_none_of_sub₂ EM.toExtendable h₁ h₂).symm ▸
          (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' M₂.app σ₂ xs₂)
      | none =>
        (extendSig_ret_of_none_of_none EM.toExtendable h₁ h₂).symm ▸
          EM.appExtNew σ h₁ h₂
            (HList.castIdx (extendSig_params_of_none_of_none EM.toExtendable h₁ h₂) xs)

@[simp] theorem extendM_carrier :
    (extendM EM).carrier = extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt := by rfl

private theorem extendM_app_of_sub₁ {σ : EM.UnitedSymb} {σ₁ : sig₁.Symb}
    (h₁ : EM.subSymb₁.invFun σ = some σ₁)
    (xs : HList (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
      ((extendSig EM.toExtendable).params σ)) :
    (extendM EM).app σ xs =
      @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁))
        (fun s _ ↦ Set (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt s))
        (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) ''
          M₁.app σ₁
            ((HList.mapMoveEquiv (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
              EM.subSorts₁.toFun (sig₁.params σ₁)
              (HList.castIdx (A := EM.UnitedSorts)
                (extendSig_params_of_sub₁ EM.toExtendable h₁) xs)).map
              (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm)))
        ((extendSig EM.toExtendable).ret σ)
        (extendSig_ret_of_sub₁ EM.toExtendable h₁).symm := by
  dsimp [extendM]; split
  · rename_i σ₁' h₁'
    have hσ : σ₁' = σ₁ := by rw [h₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hσ; rfl
  · rename_i h₁'; rw [h₁] at h₁'; cases h₁'

private theorem extendM_app_of_none_of_sub₂ {σ : EM.UnitedSymb} {σ₂ : sig₂.Symb}
    (h₁ : EM.subSymb₁.invFun σ = none) (h₂ : EM.subSymb₂.invFun σ = some σ₂)
    (xs : HList (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
      ((extendSig EM.toExtendable).params σ)) :
    (extendM EM).app σ xs =
      @Eq.rec EM.UnitedSorts (EM.subSorts₂.toFun (sig₂.ret σ₂))
        (fun s _ ↦ Set (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt s))
        (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) ''
          M₂.app σ₂
            ((HList.mapMoveEquiv (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
              EM.subSorts₂.toFun (sig₂.params σ₂)
              (HList.castIdx (A := EM.UnitedSorts)
                (extendSig_params_of_none_of_sub₂ EM.toExtendable h₁ h₂) xs)).map
              (fun s₂ ↦ (extendCarrierEquivToFun₂ EM s₂).symm)))
        ((extendSig EM.toExtendable).ret σ)
        (extendSig_ret_of_none_of_sub₂ EM.toExtendable h₁ h₂).symm := by
  dsimp [extendM]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i σ₂' h₂'
      have hσ : σ₂' = σ₂ := by rw [h₂] at h₂'; exact (Option.some.inj h₂').symm
      subst hσ; rfl
    · rename_i h₂'; rw [h₂] at h₂'; cases h₂'

/-- Third branch of `(extendM EM).app`: genuinely new symbols evaluate via `EM.appExtNew`. -/
theorem extendM_app_of_none_of_none {σ : EM.UnitedSymb}
    (h₁ : EM.subSymb₁.invFun σ = none) (h₂ : EM.subSymb₂.invFun σ = none)
    (xs : HList (extendM EM).carrier ((extendSig EM.toExtendable).params σ)) :
    (extendM EM).app σ xs =
      ((extendSig_ret_of_none_of_none EM.toExtendable h₁ h₂).symm ▸
        EM.appExtNew σ h₁ h₂
          (HList.castIdx (extendSig_params_of_none_of_none EM.toExtendable h₁ h₂) xs) :
        Set ((extendM EM).carrier ((extendSig EM.toExtendable).ret σ))) := by
  dsimp [extendM]; split
  · rename_i _ h₁'; rw [h₁] at h₁'; cases h₁'
  · split
    · rename_i _ h₂'; rw [h₂] at h₂'; cases h₂'
    · rfl

private theorem extendCarrier_head_aux {s₁ : sig₁.Sorts} {s₂ : sig₂.Sorts} {s : EM.UnitedSorts}
    (hs : EM.subSorts₁.toFun s₁ = s) (h₂ : EM.subSorts₂.invFun s = some s₂)
    (a₂ : M₂.carrier s₂) :
    (extendCarrierEquivToFun₁ EM s₁).symm
        (hs.symm ▸ extendCarrierEquivOfSub₂ EM h₂ a₂) =
      (EM.carrierAgree (EM.subSorts₁.toFun s₁) s₁ s₂ (EM.subSorts₁.left_inv s₁)
        (hs.symm ▸ h₂)).symm a₂ := by
  subst hs
  dsimp [extendCarrierEquivToFun₁, extendCarrierEquivOfSub₂]
  split
  · rename_i s₁' h₁'
    have hs₁ : s₁' = s₁ := by
      rw [EM.subSorts₁.left_inv s₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hs₁
    have hh : h₁' = EM.subSorts₁.left_inv s₁' := Subsingleton.elim _ _
    rw [hh]; simp
  · rename_i h₁'
    rw [EM.subSorts₁.left_inv s₁] at h₁'; cases h₁'

private theorem extendCarrier_ret_aux {r₁ : sig₁.Sorts} {r₂ : sig₂.Sorts} {s : EM.UnitedSorts}
    (hs : EM.subSorts₁.toFun r₁ = s) (h₂ : EM.subSorts₂.invFun s = some r₂)
    (y₁ : M₁.carrier r₁) :
    (hs ▸ extendCarrierEquivToFun₁ EM r₁ y₁ :
        extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt s) =
      extendCarrierEquivOfSub₂ EM h₂
        (EM.carrierAgree (EM.subSorts₁.toFun r₁) r₁ r₂ (EM.subSorts₁.left_inv r₁)
          (hs.symm ▸ h₂) y₁) := by
  subst hs
  dsimp [extendCarrierEquivToFun₁, extendCarrierEquivOfSub₂]
  split
  · rename_i r₁' h₁'
    have hr₁ : r₁' = r₁ := by
      rw [EM.subSorts₁.left_inv r₁] at h₁'; exact (Option.some.inj h₁').symm
    subst hr₁
    have hh : h₁' = EM.subSorts₁.left_inv r₁' := Subsingleton.elim _ _
    rw [hh]; simp
  · rename_i h₁'
    rw [EM.subSorts₁.left_inv r₁] at h₁'; cases h₁'

private theorem extendCarrier_args_symm :
    ∀ {l₁ : List sig₁.Sorts} {l₂ : List sig₂.Sorts}
      (hl : l₁.map EM.subSorts₁.toFun = l₂.map EM.subSorts₂.toFun)
      (as₂ : HList M₂.carrier l₂),
      (HList.mapMoveEquiv (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
        EM.subSorts₁.toFun l₁
        (HList.castIdx (A := EM.UnitedSorts) hl.symm
          ((HList.mapMoveEquiv (extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt)
            EM.subSorts₂.toFun l₂).symm
            (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂)))).map
        (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm) =
        (sharedArgsEquiv EM.toCompatibleExtendable EM.carrierAgree hl).symm as₂
  | [], [], _, .hnil => by rfl
  | s₁ :: ts₁, s₂ :: ts₂, hl, .hcons a₂ as₂ => by
      have hs : EM.subSorts₁.toFun s₁ = EM.subSorts₂.toFun s₂ := (List.cons.inj hl).1
      have hts : ts₁.map EM.subSorts₁.toFun = ts₂.map EM.subSorts₂.toFun := (List.cons.inj hl).2
      let C := extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt
      simp only [HList.map_hcons, HList.mapMoveEquiv_symm_apply_hcons,
        castIdx_hcons (A := EM.UnitedSorts) (F := C) hs.symm hts.symm hl.symm,
        HList.mapMoveEquiv_apply_hcons, sharedArgsEquiv]
      exact congrArg₂ HList.hcons
        (extendCarrier_head_aux EM hs (EM.subSorts₂.left_inv s₂) a₂)
        (extendCarrier_args_symm hts as₂)

private theorem extendM_app_compat_left (σ₁ : sig₁.Symb)
    (as₁ : HList M₁.carrier (sig₁.params σ₁)) :
    let H₁ := sigLeExtendLeft EM.toExtendable
    (extendM EM).app (H₁.symbPartial.toFun σ₁)
      (HList.castIdx (H₁.params_eq σ₁)
        ((HList.mapMoveEquiv (extendM EM).carrier H₁.sortPartial.toFun (sig₁.params σ₁)).symm
          (as₁.map fun s₁ ↦ extendCarrierEquivToFun₁ EM s₁))) =
      H₁.ret_eq σ₁ ▸ (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ as₁) := by
  intro H₁
  let C := extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt
  have h₁ : EM.subSymb₁.invFun (H₁.symbPartial.toFun σ₁) = some σ₁ := EM.subSymb₁.left_inv σ₁
  refine (extendM_app_of_sub₁ EM h₁ _).trans ?_
  have hcast :
      HList.castIdx (A := EM.UnitedSorts) (F := C)
        (extendSig_params_of_sub₁ EM.toExtendable h₁)
        (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₁.params_eq σ₁)
          ((HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)).symm
            (as₁.map fun s₁ ↦ extendCarrierEquivToFun₁ EM s₁))) =
      (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)).symm
        (as₁.map fun s₁ ↦ extendCarrierEquivToFun₁ EM s₁) :=
    (castIdx_comp (A := EM.UnitedSorts) (F := C) _ _ _).trans
      (castIdx_self (A := EM.UnitedSorts) (F := C) _ _)
  have htuple :
      (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)
        (HList.castIdx (A := EM.UnitedSorts) (F := C)
          (extendSig_params_of_sub₁ EM.toExtendable h₁)
          (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₁.params_eq σ₁)
            ((HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)).symm
              (as₁.map fun s₁ ↦ extendCarrierEquivToFun₁ EM s₁))))).map
        (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm) = as₁ :=
    (congrArg (fun u ↦ (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁) u).map
      (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm)) hcast).trans <| by
      rw [Equiv.apply_symm_apply, HList.map_comp]
      exact (HList.map_congr as₁
        (fun s₁ x ↦ (extendCarrierEquivToFun₁ EM s₁).symm_apply_apply x)).trans (HList.map_id as₁)
  refine (congrArg (fun u ↦ @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁))
      (fun s _ ↦ Set (C s)) (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ u)
      ((extendSig EM.toExtendable).ret (H₁.symbPartial.toFun σ₁))
      (extendSig_ret_of_sub₁ EM.toExtendable h₁).symm) htuple).trans ?_
  exact congrArg (fun p : EM.subSorts₁.toFun (sig₁.ret σ₁) =
      (extendSig EM.toExtendable).ret (H₁.symbPartial.toFun σ₁) ↦
    @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁)) (fun s _ ↦ Set (C s))
      (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ as₁)
      ((extendSig EM.toExtendable).ret (H₁.symbPartial.toFun σ₁)) p) (Subsingleton.elim _ _)

private theorem extendM_app_compat_right (σ₂ : sig₂.Symb)
    (as₂ : HList M₂.carrier (sig₂.params σ₂)) :
    let H₂ := sigLeExtendRight EM.toCompatibleExtendable
    (extendM EM).app (H₂.symbPartial.toFun σ₂)
      (HList.castIdx (H₂.params_eq σ₂)
        ((HList.mapMoveEquiv (extendM EM).carrier H₂.sortPartial.toFun (sig₂.params σ₂)).symm
          (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂))) =
      H₂.ret_eq σ₂ ▸ (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' M₂.app σ₂ as₂) := by
  intro H₂
  let C := extendCarrier EM.toExtendable M₁ M₂ EM.carrierExt
  have h₂ : EM.subSymb₂.invFun (H₂.symbPartial.toFun σ₂) = some σ₂ := EM.subSymb₂.left_inv σ₂
  rcases h₁ : EM.subSymb₁.invFun (H₂.symbPartial.toFun σ₂) with _ | σ₁
  · refine (extendM_app_of_none_of_sub₂ EM h₁ h₂ _).trans ?_
    have hcast :
        HList.castIdx (A := EM.UnitedSorts) (F := C)
          (extendSig_params_of_none_of_sub₂ EM.toExtendable h₁ h₂)
          (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₂.params_eq σ₂)
            ((HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
              (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂))) =
        (HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
          (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂) :=
      (castIdx_comp (A := EM.UnitedSorts) (F := C) _ _ _).trans
        (castIdx_self (A := EM.UnitedSorts) (F := C) _ _)
    have htuple :
        (HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)
          (HList.castIdx (A := EM.UnitedSorts) (F := C)
            (extendSig_params_of_none_of_sub₂ EM.toExtendable h₁ h₂)
            (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₂.params_eq σ₂)
              ((HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
                (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂))))).map
          (fun s₂ ↦ (extendCarrierEquivToFun₂ EM s₂).symm) = as₂ :=
      (congrArg (fun u ↦ (HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂) u).map
        (fun s₂ ↦ (extendCarrierEquivToFun₂ EM s₂).symm)) hcast).trans <| by
        rw [Equiv.apply_symm_apply, HList.map_comp]
        exact (HList.map_congr as₂
          (fun s₂ x ↦ (extendCarrierEquivToFun₂ EM s₂).symm_apply_apply x)).trans
          (HList.map_id as₂)
    refine (congrArg (fun u ↦ @Eq.rec EM.UnitedSorts (EM.subSorts₂.toFun (sig₂.ret σ₂))
        (fun s _ ↦ Set (C s)) (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' M₂.app σ₂ u)
        ((extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂))
        (extendSig_ret_of_none_of_sub₂ EM.toExtendable h₁ h₂).symm) htuple).trans ?_
    exact congrArg (fun p : EM.subSorts₂.toFun (sig₂.ret σ₂) =
        (extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂) ↦
      @Eq.rec EM.UnitedSorts (EM.subSorts₂.toFun (sig₂.ret σ₂)) (fun s _ ↦ Set (C s))
        (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' M₂.app σ₂ as₂)
        ((extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂)) p) (Subsingleton.elim _ _)
  · refine (extendM_app_of_sub₁ EM h₁ _).trans ?_
    let hl := EM.argsAgree (H₂.symbPartial.toFun σ₂) σ₁ σ₂ h₁ h₂
    let xs₁ := (sharedArgsEquiv EM.toCompatibleExtendable EM.carrierAgree hl).symm as₂
    have hpar_eq :
        (H₂.params_eq σ₂).trans (extendSig_params_of_sub₁ EM.toExtendable h₁) = hl.symm :=
      Subsingleton.elim _ _
    have hcast :
        HList.castIdx (A := EM.UnitedSorts) (F := C)
          (extendSig_params_of_sub₁ EM.toExtendable h₁)
          (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₂.params_eq σ₂)
            ((HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
              (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂))) =
        HList.castIdx (A := EM.UnitedSorts) (F := C) hl.symm
          ((HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
            (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂)) :=
      (castIdx_comp (A := EM.UnitedSorts) (F := C) _ _ _).trans
        (congrArg (fun p ↦ HList.castIdx (A := EM.UnitedSorts) (F := C) p _) hpar_eq)
    have htuple :
        (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁)
          (HList.castIdx (A := EM.UnitedSorts) (F := C)
            (extendSig_params_of_sub₁ EM.toExtendable h₁)
            (HList.castIdx (A := EM.UnitedSorts) (F := C) (H₂.params_eq σ₂)
              ((HList.mapMoveEquiv C EM.subSorts₂.toFun (sig₂.params σ₂)).symm
                (as₂.map fun s₂ ↦ extendCarrierEquivToFun₂ EM s₂))))).map
          (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm) = xs₁ :=
      (congrArg (fun u ↦ (HList.mapMoveEquiv C EM.subSorts₁.toFun (sig₁.params σ₁) u).map
        (fun s₁ ↦ (extendCarrierEquivToFun₁ EM s₁).symm)) hcast).trans
        (extendCarrier_args_symm EM hl as₂)
    refine (congrArg (fun u ↦ @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁))
        (fun s _ ↦ Set (C s)) (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ u)
        ((extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂))
        (extendSig_ret_of_sub₁ EM.toExtendable h₁).symm) htuple).trans ?_
    have happ := EM.appAgree (H₂.symbPartial.toFun σ₂) σ₁ σ₂ h₁ h₂ xs₁
    rw [(sharedArgsEquiv EM.toCompatibleExtendable EM.carrierAgree hl).apply_symm_apply as₂] at happ
    let hret₁₂ := EM.retAgree (H₂.symbPartial.toFun σ₂) σ₁ σ₂ h₁ h₂
    have himg :
        @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁)) (fun s _ ↦ Set (C s))
          (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ xs₁)
          (EM.subSorts₂.toFun (sig₂.ret σ₂)) hret₁₂ =
        extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' M₂.app σ₂ as₂ :=
      (eqRec_image_eq C hret₁₂ (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁))
        (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂))
        (sharedRetEquiv EM.toCompatibleExtendable EM.carrierAgree h₁ h₂) (M₁.app σ₁ xs₁)
        (extendCarrier_ret_aux EM hret₁₂ (EM.subSorts₂.left_inv (sig₂.ret σ₂)))).trans
        (congrArg (extendCarrierEquivToFun₂ EM (sig₂.ret σ₂) '' ·) happ)
    refine (congrArg (fun p : EM.subSorts₁.toFun (sig₁.ret σ₁) =
          (extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂) ↦
        @Eq.rec EM.UnitedSorts (EM.subSorts₁.toFun (sig₁.ret σ₁)) (fun s _ ↦ Set (C s))
          (extendCarrierEquivToFun₁ EM (sig₁.ret σ₁) '' M₁.app σ₁ xs₁)
          ((extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂)) p)
        (Subsingleton.elim _ (hret₁₂.trans (H₂.ret_eq σ₂)))).trans ?_
    exact (eqRec_trans_set C hret₁₂ (H₂.ret_eq σ₂) _).symm.trans
      (congrArg (fun S ↦ @Eq.rec EM.UnitedSorts (EM.subSorts₂.toFun (sig₂.ret σ₂))
        (fun s _ ↦ Set (C s)) S ((extendSig EM.toExtendable).ret (H₂.symbPartial.toFun σ₂))
        (H₂.ret_eq σ₂)) himg)

end ExtendModelAPI

/-- Extend two constituent theories `Γ₁ : Theory sig₁` and `Γ₂ : Theory sig₂` with a set of
additional axioms `Γ_ext : Theory (extendSig G.toExtendable)` stated directly in the extended
signature, lifting `Γ₁` along `sigLeExtendLeft` and `Γ₂` along `sigLeExtendRight`. -/
@[expose] def extendT {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂)
    (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂) (Γ_ext : Theory (extendSig G.toExtendable)) :
    Theory (extendSig G.toExtendable) :=
  liftClosedPattern (sigLeExtendLeft G.toExtendable) '' Γ₁ ∪
    liftClosedPattern (sigLeExtendRight G) '' Γ₂ ∪ Γ_ext

/-- Unfolding equation for `extendT`. -/
theorem extendT_def {sig₁ sig₂ : Signature.{u}} (G : CompatibleExtendable sig₁ sig₂)
    (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂) (Γ_ext : Theory (extendSig G.toExtendable)) :
    extendT G Γ₁ Γ₂ Γ_ext =
      liftClosedPattern (sigLeExtendLeft G.toExtendable) '' Γ₁ ∪
        liftClosedPattern (sigLeExtendRight G) '' Γ₂ ∪ Γ_ext := by rfl

/-- Membership characterization for the extended theory `extendT G Γ₁ Γ₂ Γ_ext`. -/
@[simp, grind =]
theorem mem_extendT_iff {sig₁ sig₂ : Signature.{u}} {G : CompatibleExtendable sig₁ sig₂}
    {Γ₁ : Theory sig₁} {Γ₂ : Theory sig₂} {Γ_ext : Theory (extendSig G.toExtendable)}
    {p : (s : (extendSig G.toExtendable).Sorts) × Pattern (extendSig G.toExtendable) [] [] s} :
    p ∈ extendT G Γ₁ Γ₂ Γ_ext ↔
      ((∃ p₁ ∈ Γ₁, liftClosedPattern (sigLeExtendLeft G.toExtendable) p₁ = p) ∨
        (∃ p₂ ∈ Γ₂, liftClosedPattern (sigLeExtendRight G) p₂ = p)) ∨ p ∈ Γ_ext :=
  Iff.rfl

/-- Theory satisfaction is preserved under specification-based model and theory extension:
whenever `M₁` satisfies `Γ₁`, `M₂` satisfies `Γ₂`, and the extended model `extendM EM` satisfies
the newly added axioms `Γ_ext`, `extendM EM` satisfies the full extended theory
`extendT EM.toCompatibleExtendable Γ₁ Γ₂ Γ_ext`. -/
theorem extendM_satisfies_extendT {sig₁ sig₂ : Signature.{u}}
    {M₁ : Model sig₁} {M₂ : Model sig₂} (EM : ExtendableModel M₁ M₂)
    {Γ₁ : Theory sig₁} {Γ₂ : Theory sig₂} {Γ_ext : Theory (extendSig EM.toExtendable)}
    (h₁ : SatisfiesTheory M₁ Γ₁) (h₂ : SatisfiesTheory M₂ Γ₂)
    (hext : SatisfiesTheory (extendM EM) Γ_ext) :
    SatisfiesTheory (extendM EM) (extendT EM.toCompatibleExtendable Γ₁ Γ₂ Γ_ext) := by
  rintro p ((⟨⟨s₁, φ₁⟩, hp₁, rfl⟩ | ⟨⟨s₂, φ₂⟩, hp₂, rfl⟩) | hpExt)
  · exact satisfiesPattern_lift_over (sigLeExtendLeft EM.toExtendable)
      (extendCarrierEquivToFun₁ EM) (extendM_app_compat_left EM) (h₁ ⟨s₁, φ₁⟩ hp₁)
  · exact satisfiesPattern_lift_over (sigLeExtendRight EM.toCompatibleExtendable)
      (extendCarrierEquivToFun₂ EM) (extendM_app_compat_right EM) (h₂ ⟨s₂, φ₂⟩ hp₂)
  · exact hext p hpExt

/-! ### Concrete multi-sorted arithmetic model and theory extension -/

/-- Symbol type for the second constituent arithmetic signature (`zero`, `succ`, and shared
`isZero`). -/
inductive LnSuccSymb : Type
  | zero | succ | isZero
  deriving DecidableEq

/-- Second constituent signature over `LnExampleSort` (`nat`, `bool`) sharing `isZero` with
`lnExampleSignature` and adding `zero : [] → nat` and `succ : [nat] → nat`. -/
@[expose] def lnSuccSignature : Signature.{0} where
  Sorts := LnExampleSort
  EV _ := String
  SV _ := String
  Symb := LnSuccSymb
  params | .zero => [] | .succ => [.nat] | .isZero => [.nat]
  ret | .zero => .nat | .succ => .nat | .isZero => .bool

/-- Standard arithmetic model for `lnSuccSignature` over `ℕ` and `Bool`. -/
@[expose] def lnSuccModel : Model lnSuccSignature where
  carrier | .nat => ℕ | .bool => Bool
  inh | .nat => (0 : ℕ) | .bool => true
  app
    | .zero, .hnil => {(0 : ℕ)}
    | .succ, .hcons n .hnil => {n + 1}
    | .isZero, .hcons n .hnil => {decide (n = 0)}

/-- Closed pattern `zero ∨ (∃_{nat}. succ(\bevar 0))` expressing exhaustion of `ℕ` by `0` and
successors. -/
@[expose] def lnNatExhaustivePattern : Pattern lnSuccSignature [] [] LnExampleSort.nat :=
  Pattern.or (Pattern.mkApp (sig := lnSuccSignature) LnSuccSymb.zero .hnil)
    (Pattern.exists_ LnExampleSort.nat
      (Pattern.mkApp (sig := lnSuccSignature) LnSuccSymb.succ (.hcons (.bevar .inEq) .hnil)))

/-- `lnSuccModel` validates `lnNatExhaustivePattern`. -/
theorem satisfiesPattern_lnNatExhaustivePattern :
    SatisfiesPattern lnSuccModel lnNatExhaustivePattern := by
  refine satisfiesPattern_iff_mem.mpr fun _ (k : ℕ) ⟨h₀, h₁⟩ ↦ ?_
  cases k with
  | zero => exact h₀ ((mem_appExt_iff (M := lnSuccModel) (σ := .zero)).mpr ⟨.hnil, trivial, rfl⟩)
  | succ m =>
    exact h₁ (Set.mem_iUnion.mpr ⟨m,
      (mem_appExt_iff (M := lnSuccModel) (σ := .succ)).mpr ⟨.hcons m .hnil, ⟨rfl, trivial⟩, rfl⟩⟩)

/-- Extended sort type adding the integer sort `int` to the shared sorts `nat` and `bool`. -/
inductive LnArithExtSort : Type
  | nat | bool | int
  deriving DecidableEq

/-- Extended symbol type uniting `isZero`, `plus`, `zero`, `succ` and adding `neg : [int] → int`. -/
inductive LnArithExtSymb : Type
  | isZero | plus | zero | succ | neg
  deriving DecidableEq

/-- Partial isomorphism embedding `LnExampleSort` (`nat`, `bool`) into `LnArithExtSort`. -/
@[expose] def lnSortSubPartial : PartialIso LnExampleSort LnArithExtSort where
  toFun | .nat => .nat | .bool => .bool
  invFun | .nat => some .nat | .bool => some .bool | .int => none
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) (_ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `LnExampleSymb` (`isZero`, `plus`) into `LnArithExtSymb`. -/
@[expose] def lnSymbSubPartial₁ : PartialIso LnExampleSymb LnArithExtSymb where
  toFun | .isZero => .isZero | .plus => .plus
  invFun | .isZero => some .isZero | .plus => some .plus | _ => none
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) (_ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `LnSuccSymb` (`zero`, `succ`, `isZero`) into `LnArithExtSymb`. -/
@[expose] def lnSymbSubPartial₂ : PartialIso LnSuccSymb LnArithExtSymb where
  toFun | .zero => .zero | .succ => .succ | .isZero => .isZero
  invFun | .zero => some .zero | .succ => some .succ | .isZero => some .isZero | _ => none
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- Concrete `Extendable` witness extending `lnExampleSignature` and `lnSuccSignature` with sort
`int` and unary symbol `neg : [int] → int`. -/
@[expose] def lnArithExtendable : Extendable lnExampleSignature lnSuccSignature where
  UnitedSorts := LnArithExtSort
  subSorts₁ := lnSortSubPartial
  subSorts₂ := lnSortSubPartial
  evExt _ _ _ := String
  svExt _ _ _ := String
  UnitedSymb := LnArithExtSymb
  subSymb₁ := lnSymbSubPartial₁
  subSymb₂ := lnSymbSubPartial₂
  argsExt _ _ _ := [.int]
  retExt _ _ _ := .int

/-- Concrete `CompatibleExtendable` witness over `lnArithExtendable` agreeing on shared `nat`,
`bool`, and `isZero`. -/
@[expose]
def lnArithCompatibleExtendable : CompatibleExtendable lnExampleSignature lnSuccSignature where
  toExtendable := lnArithExtendable
  evAgree _ _ _ _ _ := Equiv.refl String
  svAgree _ _ _ _ _ := Equiv.refl String
  argsAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [lnArithExtendable, lnSymbSubPartial₁, lnSymbSubPartial₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    rfl
  retAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [lnArithExtendable, lnSymbSubPartial₁, lnSymbSubPartial₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    rfl

/-- Concrete `ExtendableModel` interpreting the new sort `int` as `ℤ` and the new symbol `neg` as
singleton integer negation `{-z}`. -/
@[expose] def lnArithExtendableModel : ExtendableModel lnExampleModel lnSuccModel where
  toCompatibleExtendable := lnArithCompatibleExtendable
  carrierExt _ _ _ := ℤ
  inhExt _ _ _ := (0 : ℤ)
  carrierAgree
    | .nat, .nat, .nat, _, _ => Equiv.refl ℕ
    | .bool, .bool, .bool, _, _ => Equiv.refl Bool
    | .nat, .bool, _, h₁, _ => by cases h₁
    | .nat, .nat, .bool, _, h₂ => by cases h₂
    | .bool, .nat, _, h₁, _ => by cases h₁
    | .bool, .bool, .nat, _, h₂ => by cases h₂
    | .int, _, _, h₁, _ => by cases h₁
  appAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _) (_ | _ | _) h₁ h₂ xs
    all_goals dsimp [lnArithCompatibleExtendable, lnArithExtendable, lnSymbSubPartial₁,
      lnSymbSubPartial₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    match xs with
    | .hcons (n : ℕ) .hnil =>
      change ⇑(Equiv.refl Bool) '' {decide (n = 0)} = {decide (n = 0)}
      simp
  appExtNew
    | .neg, _, _, .hcons (z : ℤ) .hnil => {-z}
    | .isZero, h₁, _, _ => by cases h₁
    | .plus, h₁, _, _ => by cases h₁
    | .zero, _, h₂, _ => by cases h₂
    | .succ, _, h₂, _ => by cases h₂

/-- Closed extended axiom `∃_{int}. neg(\bevar 0)` asserting surjectivity of negation on `ℤ`. -/
@[expose] def lnIntNegSurjPattern :
    Pattern (extendSig lnArithExtendableModel.toExtendable) [] [] LnArithExtSort.int :=
  Pattern.exists_ LnArithExtSort.int
    (Pattern.mkApp (sig := extendSig lnArithExtendableModel.toExtendable) LnArithExtSymb.neg
      (.hcons (Pattern.bevar .inEq) .hnil))

/-- Closed extended axiom `x → neg(neg(x))` asserting involutivity `-(-x) = x` on `ℤ`. -/
@[expose] def lnIntNegInvolPattern :
    Pattern (extendSig lnArithExtendableModel.toExtendable) [] [] LnArithExtSort.int :=
  let xPat : Pattern (extendSig lnArithExtendableModel.toExtendable) [] [] LnArithExtSort.int :=
    .fevar "x"
  Pattern.imp xPat
    (Pattern.mkApp (sig := extendSig lnArithExtendableModel.toExtendable) LnArithExtSymb.neg
      (.hcons (Pattern.mkApp (sig := extendSig lnArithExtendableModel.toExtendable)
        LnArithExtSymb.neg (.hcons xPat .hnil)) .hnil))

/-- Extended theory on `extendSig lnArithExtendableModel.toExtendable` combining surjectivity and
involutivity of integer negation. -/
@[expose] def lnArithExtTheory : Theory (extendSig lnArithExtendableModel.toExtendable) :=
  {⟨.int, lnIntNegSurjPattern⟩, ⟨.int, lnIntNegInvolPattern⟩}

/-- The extended multi-sorted model `extendM lnArithExtendableModel` satisfies both newly added
integer-negation axioms and the lifted constituent theories from `lnExampleModel` and
`lnSuccModel`. -/
theorem lnArithExtendedModel_satisfies_extendT :
    SatisfiesTheory (extendM lnArithExtendableModel)
      (extendT lnArithExtendableModel.toCompatibleExtendable
        {⟨.bool, lnSumZeroPattern⟩} {⟨.nat, lnNatExhaustivePattern⟩} lnArithExtTheory) := by
  refine extendM_satisfies_extendT lnArithExtendableModel
    ((satisfiesTheory_singleton _ _).mpr satisfiesPattern_lnSumZeroPattern)
    ((satisfiesTheory_singleton _ _).mpr satisfiesPattern_lnNatExhaustivePattern) ?_
  rintro p (rfl | rfl)
  · refine satisfiesPattern_iff_mem.mpr fun _ (z : ℤ) ↦ Set.mem_iUnion.mpr ⟨(-z : ℤ), ?_⟩
    exact (mem_appExt_iff (M := extendM lnArithExtendableModel) (σ := .neg)).mpr
      ⟨.hcons (-z : ℤ) .hnil, ⟨rfl, trivial⟩, (Int.neg_neg z).symm⟩
  · refine satisfiesPattern_iff_mem.mpr fun ρ (z : ℤ) ⟨hnotnot, hnotneg⟩ ↦ ?_
    let x₀ : ℤ := ρ.evarVal .int "x"
    have hz : z = x₀ := not_not.mp hnotnot
    subst hz
    refine hnotneg ((mem_appExt_iff (M := extendM lnArithExtendableModel) (σ := .neg)).mpr ?_)
    refine ⟨.hcons (-x₀ : ℤ) .hnil, ⟨?_, trivial⟩, (Int.neg_neg x₀).symm⟩
    exact (mem_appExt_iff (M := extendM lnArithExtendableModel) (σ := .neg)).mpr
      ⟨.hcons x₀ .hnil, ⟨rfl, trivial⟩, rfl⟩

end Papers.arxiv_2609_34892
