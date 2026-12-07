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

public import Papers.arxiv_2609_34892.Semantics
public import Papers.arxiv_2609_34892.SignatureCombination

/-!
# Syntax Lifting, Pattern Unlifting, and Theory Combination

This module formalizes syntax lifting and partial syntax unlifting of dependently typed matching
$\mu$-logic patterns along the signature partial order `SigLe`, establishes the resulting partial
isomorphisms on open and closed patterns, proves commutation of lifting with bound-variable
renaming, weakening, capture-avoiding substitutions, locally nameless binder opening, and free
variable sets, and defines merged theories (`combineT`) over combined signatures together with
their unlift-based set characterization under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34892.lift`, `liftList`: recursive lifting of matching $\mu$-logic patterns
  and polyadic argument lists along a signature-order witness `H : SigLe sig₁ sig`, together with
  constructor equations and commutation lemmas (`lift_renameBound`, `lift_weakenBEVar`,
  `lift_weakenBSVar`, `lift_substFEVar`, `lift_substFSVar`, `lift_substBEVarMap`,
  `lift_substBEVar0`, `lift_openBEVar`, `lift_substBSVarMap`, `lift_substBSVar0`,
  `lift_openBSVar`, `fvEV_lift_apply`, `notMem_fvEV_lift_iff`, `fvSV_lift_apply`,
  `notMem_fvSV_lift_iff`).
* `Papers.arxiv_2609_34892.unliftAux`, `unliftListAux`, `unlift`, `unliftList`, `unlift_lift`,
  `lift_eq_of_unlift_eq_some`, `patternPartialIso`, `patternListPartialIso`: structural partial
  unlifting of patterns and argument lists along `H : SigLe sig₁ sig` and the induced partial
  isomorphisms between pattern families.
* `Papers.arxiv_2609_34892.exists_shared_sort_app_unlift_eq_none`: concrete witness over
  combinable signatures sharing a return sort showing that an application pattern headed by a
  right-exclusive symbol can have lifted return sort and unliftable arguments while lying outside
  the range of `lift (sigLeLeft G)`.
* `Papers.arxiv_2609_34892.liftClosedPattern`, `unliftClosedPattern`,
  `closedPatternPartialIso`, `combineT`, `mem_combineT_iff`, `combineT_eq_unlift_set`: lifting,
  partial unlifting, and partial isomorphism on sorted closed patterns, and theory combination over
  glued signatures together with its equivalent `unlift`-based characterization.

## Source correspondence

* Section 3.2 (`main.tex:829–846`) — Syntax lifting across ordered signatures.
* Definition 11 (`main.tex:833–846`) — Recursive pattern lifting (`lift`, `liftList`).
* Appendix B (`main.tex:851–867`) — Sort-indexed variable transport along `SigLe` (`H.evEquiv`,
  `H.svEquiv` in `lift_fevar` and `lift_fsvar`).
* Appendix C (`main.tex:871–924`, Definition 12, Lemma 3, Proposition 2) — Recursive pattern
  unlifting and the partial isomorphism over patterns (`unliftAux`, `unliftListAux`, `unlift`,
  `unliftList`, `patternPartialIso`, `patternListPartialIso`).
* Section 3.4 (Definition 15 and Remark, `main.tex:1024–1035`) — Merged theories over combined
  signatures and equivalence between the `lift`-based and `unlift`-based definitions
  (`liftClosedPattern`, `unliftClosedPattern`, `closedPatternPartialIso`, `combineT`,
  `combineT_eq_unlift_set`).

## Formalization Notes

* In the application clause of `unlift`, checking that the head symbol `σ`
  lies in the image of `H.symbPartial` (`H.symbPartial.invFun σ = some σ₁`) is required alongside
  recursive unlifting of the arguments. When two combinable signatures share a return sort, a
  symbol belonging solely to the second signature can still have return sort
  `H.sortPartial.toFun s` without originating from `sig₁`; this is witnessed formally by
  `exists_shared_sort_app_unlift_eq_none` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_34892

universe u

/-! ### Sort-cast and index-cast transport helpers -/

section CastHelpers
variable {sig : Signature.{u}}

private theorem size_castSort {ex mu : List sig.Sorts} {s₁ s₂ : sig.Sorts} (h : s₂ = s₁)
    (φ : Pattern sig ex mu s₁) : (h ▸ φ : Pattern sig ex mu s₂).size = φ.size := by cases h; rfl
private theorem fvEV_castSort (t : sig.Sorts) {ex mu : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    (h ▸ φ : Pattern sig ex mu s₂).fvEV t = φ.fvEV t := by cases h; rfl
private theorem fvSV_castSort (t : sig.Sorts) {ex mu : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    (h ▸ φ : Pattern sig ex mu s₂).fvSV t = φ.fvSV t := by cases h; rfl
private theorem renameBound_castSort {ex₁ ex₂ mu₁ mu₂ : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (ρEx : ∀ t, In t ex₁ → In t ex₂) (ρMu : ∀ t, In t mu₁ → In t mu₂)
    (h : s₂ = s₁) (φ : Pattern sig ex₁ mu₁ s₁) :
    (h ▸ φ : Pattern sig ex₁ mu₁ s₂).renameBound ρEx ρMu =
      (h ▸ φ.renameBound ρEx ρMu : Pattern sig ex₂ mu₂ s₂) := by cases h; rfl
private theorem substFEVar_castSort {ex mu : List sig.Sorts} {s' s₁ s₂ : sig.Sorts}
    (x : sig.EV s') (ψ : Pattern sig ex mu s') (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    Pattern.substFEVar x ψ (h ▸ φ : Pattern sig ex mu s₂) =
      (h ▸ Pattern.substFEVar x ψ φ : Pattern sig ex mu s₂) := by cases h; rfl
private theorem substFSVar_castSort {ex mu : List sig.Sorts} {s' s₁ s₂ : sig.Sorts}
    (X : sig.SV s') (ψ : Pattern sig ex mu s') (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    Pattern.substFSVar X ψ (h ▸ φ : Pattern sig ex mu s₂) =
      (h ▸ Pattern.substFSVar X ψ φ : Pattern sig ex mu s₂) := by cases h; rfl
private theorem substBEVarMap_castSort {ex₁ ex₂ mu : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (σEx : ∀ r, In r ex₁ → Pattern sig ex₂ mu r) (h : s₂ = s₁) (φ : Pattern sig ex₁ mu s₁) :
    Pattern.substBEVarMap σEx (h ▸ φ : Pattern sig ex₁ mu s₂) =
      (h ▸ Pattern.substBEVarMap σEx φ : Pattern sig ex₂ mu s₂) := by cases h; rfl
private theorem substBSVarMap_castSort {ex mu₁ mu₂ : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (σMu : ∀ r, In r mu₁ → Pattern sig ex mu₂ r) (h : s₂ = s₁) (φ : Pattern sig ex mu₁ s₁) :
    Pattern.substBSVarMap σMu (h ▸ φ : Pattern sig ex mu₁ s₂) =
      (h ▸ Pattern.substBSVarMap σMu φ : Pattern sig ex mu₂ s₂) := by cases h; rfl

/-- Index-list transport `PatternList.castIdx` preserves total pattern list size. -/
@[simp] theorem PatternList.size_castIdx {ex mu l₁ l₂ : List sig.Sorts} (h : l₁ = l₂)
    (args : PatternList sig ex mu l₁) : (PatternList.castIdx h args).size = args.size := by
  cases h; rfl

/-- Index-list transport `PatternList.castIdx` preserves free element variable sets. -/
@[simp] theorem PatternList.fvEV_castIdx (t : sig.Sorts) {ex mu l₁ l₂ : List sig.Sorts}
    (h : l₁ = l₂) (args : PatternList sig ex mu l₁) :
    (PatternList.castIdx h args).fvEV t = args.fvEV t := by cases h; rfl

/-- Index-list transport `PatternList.castIdx` preserves free set variable sets. -/
@[simp] theorem PatternList.fvSV_castIdx (t : sig.Sorts) {ex mu l₁ l₂ : List sig.Sorts}
    (h : l₁ = l₂) (args : PatternList sig ex mu l₁) :
    (PatternList.castIdx h args).fvSV t = args.fvSV t := by cases h; rfl

private theorem renameBound_castIdx {ex₁ ex₂ mu₁ mu₂ l₁ l₂ : List sig.Sorts}
    (ρEx : ∀ t, In t ex₁ → In t ex₂) (ρMu : ∀ t, In t mu₁ → In t mu₂)
    (h : l₁ = l₂) (args : PatternList sig ex₁ mu₁ l₁) :
    (PatternList.castIdx h args).renameBound ρEx ρMu =
      PatternList.castIdx h (args.renameBound ρEx ρMu) := by cases h; rfl
private theorem substFEVar_castIdx {ex mu l₁ l₂ : List sig.Sorts} {s' : sig.Sorts}
    (x : sig.EV s') (ψ : Pattern sig ex mu s') (h : l₁ = l₂)
    (args : PatternList sig ex mu l₁) :
    PatternList.substFEVar x ψ (PatternList.castIdx h args) =
      PatternList.castIdx h (PatternList.substFEVar x ψ args) := by cases h; rfl
private theorem substFSVar_castIdx {ex mu l₁ l₂ : List sig.Sorts} {s' : sig.Sorts}
    (X : sig.SV s') (ψ : Pattern sig ex mu s') (h : l₁ = l₂)
    (args : PatternList sig ex mu l₁) :
    PatternList.substFSVar X ψ (PatternList.castIdx h args) =
      PatternList.castIdx h (PatternList.substFSVar X ψ args) := by cases h; rfl
private theorem substBEVarMap_castIdx {ex₁ ex₂ mu l₁ l₂ : List sig.Sorts}
    (σEx : ∀ r, In r ex₁ → Pattern sig ex₂ mu r) (h : l₁ = l₂)
    (args : PatternList sig ex₁ mu l₁) :
    PatternList.substBEVarMap σEx (PatternList.castIdx h args) =
      PatternList.castIdx h (PatternList.substBEVarMap σEx args) := by cases h; rfl
private theorem substBSVarMap_castIdx {ex mu₁ mu₂ l₁ l₂ : List sig.Sorts}
    (σMu : ∀ r, In r mu₁ → Pattern sig ex mu₂ r) (h : l₁ = l₂)
    (args : PatternList sig ex mu₁ l₁) :
    PatternList.substBSVarMap σMu (PatternList.castIdx h args) =
      PatternList.castIdx h (PatternList.substBSVarMap σMu args) := by cases h; rfl

end CastHelpers

/-! ### Syntax lifting along the signature order -/

mutual
/-- Lift a matching $\mu$-logic pattern from signature `sig₁` to signature `sig` along a
signature-order witness `H : SigLe sig₁ sig`, mapping sorts via `H.sortPartial.toFun`, free
variables via `H.evEquiv` and `H.svEquiv`, bound de Bruijn indices via `inMap H.sortPartial.toFun`,
and symbols via `H.symbPartial.toFun`. -/
@[expose] def lift {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      Pattern sig₁ ex mu s →
      Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
        (H.sortPartial.toFun s)
  | _, _, s, .fevar x => .fevar (H.evEquiv s x)
  | _, _, s, .fsvar X => .fsvar (H.svEquiv s X)
  | _, _, _, .bevar i => .bevar (inMap H.sortPartial.toFun i)
  | _, _, _, .bsvar i => .bsvar (inMap H.sortPartial.toFun i)
  | _, _, _, .app σ₁ args =>
      H.ret_eq σ₁ ▸
        Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.castIdx (H.params_eq σ₁) (liftList H args))
  | _, _, _, .not φ => .not (lift H φ)
  | _, _, _, .and φ₁ φ₂ => .and (lift H φ₁) (lift H φ₂)
  | _, _, _, .exists_ s' φ => .exists_ (H.sortPartial.toFun s') (lift H φ)
  | _, _, _, .mu φ => .mu (lift H φ)

/-- Lift a polyadic argument pattern list from signature `sig₁` to signature `sig` along
`H : SigLe sig₁ sig`. -/
@[expose] def liftList {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu xs : List sig₁.Sorts} →
      PatternList sig₁ ex mu xs →
      PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
        (xs.map H.sortPartial.toFun)
  | _, _, _, .nil => .nil
  | _, _, _, .cons φ φs => .cons (lift H φ) (liftList H φs)
end

section LiftAPI
variable {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
  {ex mu ss : List sig₁.Sorts} {s s' : sig₁.Sorts}

/-- Lifting a free element variable transports it via `H.evEquiv s`. -/
@[simp] theorem lift_fevar (x : sig₁.EV s) :
    lift H (.fevar (ex := ex) (mu := mu) x) = .fevar (H.evEquiv s x) := by rfl
/-- Lifting a free set variable transports it via `H.svEquiv s`. -/
@[simp] theorem lift_fsvar (X : sig₁.SV s) :
    lift H (.fsvar (ex := ex) (mu := mu) X) = .fsvar (H.svEquiv s X) := by rfl
/-- Lifting a bound element de Bruijn index pushes it forward via `inMap H.sortPartial.toFun`. -/
@[simp] theorem lift_bevar (i : In s ex) :
    lift H (.bevar (mu := mu) i) = .bevar (inMap H.sortPartial.toFun i) := by rfl
/-- Lifting a bound set de Bruijn index pushes it forward via `inMap H.sortPartial.toFun`. -/
@[simp] theorem lift_bsvar (i : In s mu) :
    lift H (.bsvar (ex := ex) i) = .bsvar (inMap H.sortPartial.toFun i) := by rfl
/-- Lifting a symbol application maps the head symbol via `H.symbPartial.toFun` and recursively
lifts the argument list. -/
@[simp] theorem lift_app (σ₁ : sig₁.Symb) (args : PatternList sig₁ ex mu (sig₁.params σ₁)) :
    lift H (.app σ₁ args) =
      H.ret_eq σ₁ ▸
        Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.castIdx (H.params_eq σ₁) (liftList H args)) := by rfl
/-- Lifting commutes with negation. -/
@[simp] theorem lift_not (φ : Pattern sig₁ ex mu s) : lift H φ.not = (lift H φ).not := by rfl
/-- Lifting commutes with conjunction. -/
@[simp] theorem lift_and (φ₁ φ₂ : Pattern sig₁ ex mu s) :
    lift H (φ₁.and φ₂) = (lift H φ₁).and (lift H φ₂) := by rfl
/-- Lifting commutes with derived disjunction `Pattern.or`. -/
@[simp] theorem lift_or (φ₁ φ₂ : Pattern sig₁ ex mu s) :
    lift H (φ₁.or φ₂) = (lift H φ₁).or (lift H φ₂) := by rfl
/-- Lifting commutes with derived implication `Pattern.imp`. -/
@[simp] theorem lift_imp (φ₁ φ₂ : Pattern sig₁ ex mu s) :
    lift H (φ₁.imp φ₂) = (lift H φ₁).imp (lift H φ₂) := by rfl
/-- Lifting commutes with existential quantification, mapping the bound sort via
`H.sortPartial.toFun`. -/
@[simp] theorem lift_exists (φ : Pattern sig₁ (s' :: ex) mu s) :
    lift H (.exists_ s' φ) = .exists_ (H.sortPartial.toFun s') (lift H φ) := by rfl
/-- Lifting commutes with the least-fixpoint binder `Pattern.mu`. -/
@[simp] theorem lift_mu (φ : Pattern sig₁ ex (s :: mu) s) : lift H φ.mu = (lift H φ).mu := by rfl
/-- Lifting the empty argument pattern list yields `.nil`. -/
@[simp] theorem liftList_nil : liftList H (.nil : PatternList sig₁ ex mu []) = .nil := by rfl
/-- Lifting a non-empty argument pattern list lifts the head pattern and tail list. -/
@[simp] theorem liftList_cons (φ : Pattern sig₁ ex mu s) (φs : PatternList sig₁ ex mu ss) :
    liftList H (.cons φ φs) = .cons (lift H φ) (liftList H φs) := by rfl

end LiftAPI

mutual
/-- Syntax lifting preserves structural pattern size. -/
@[simp] theorem size_lift {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) → (lift H φ).size = φ.size
  | _, _, _, .fevar _ | _, _, _, .fsvar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by rfl
  | _, _, _, .app σ₁ args => by
      simp only [lift_app, Pattern.size_app]
      rw [size_castSort (H.ret_eq σ₁), Pattern.size_app, PatternList.size_castIdx,
        size_liftList H args]
  | _, _, _, .not φ | _, _, _, .exists_ _ φ | _, _, _, .mu φ => congrArg (· + 1) (size_lift H φ)
  | _, _, _, .and φ₁ φ₂ =>
      congrArg (· + 1) (congrArg₂ (· + ·) (size_lift H φ₁) (size_lift H φ₂))

/-- Syntax lifting preserves total structural size of argument pattern lists. -/
@[simp] theorem size_liftList {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) → (liftList H args).size = args.size
  | _, _, _, .nil => by rfl
  | _, _, _, .cons φ φs => congrArg₂ (· + ·) (size_lift H φ) (size_liftList H φs)
end

/-! ### Commutation of syntax lifting with bound-variable operations and free variables -/

mutual

/-- Syntax lifting commutes with simultaneous bound-index renaming whenever the source and target
index maps intertwine along `inMap H.sortPartial.toFun`. -/
theorem lift_renameBound {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex₁ ex₂ mu₁ mu₂ : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (ρEx₁ : ∀ t, In t ex₁ → In t ex₂) → (ρMu₁ : ∀ t, In t mu₁ → In t mu₂) →
      (ρEx : ∀ t', In t' (ex₁.map H.sortPartial.toFun) → In t' (ex₂.map H.sortPartial.toFun)) →
      (ρMu : ∀ t', In t' (mu₁.map H.sortPartial.toFun) → In t' (mu₂.map H.sortPartial.toFun)) →
      (∀ t (i : In t ex₁),
        ρEx (H.sortPartial.toFun t) (inMap H.sortPartial.toFun i) =
          inMap H.sortPartial.toFun (ρEx₁ t i)) →
      (∀ t (i : In t mu₁),
        ρMu (H.sortPartial.toFun t) (inMap H.sortPartial.toFun i) =
          inMap H.sortPartial.toFun (ρMu₁ t i)) →
      (φ : Pattern sig₁ ex₁ mu₁ s) →
      lift H (φ.renameBound ρEx₁ ρMu₁) = (lift H φ).renameBound ρEx ρMu
  | _, _, _, _, _, _, _, _, _, _, _, .fevar _ | _, _, _, _, _, _, _, _, _, _, _, .fsvar _ => by rfl
  | _, _, _, _, _, _, _, _, _, hEx, _, .bevar i => congrArg Pattern.bevar (hEx _ i).symm
  | _, _, _, _, _, _, _, _, _, _, hMu, .bsvar i => congrArg Pattern.bsvar (hMu _ i).symm
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .app σ₁ args => by
      simp only [Pattern.renameBound_app, lift_app]
      rw [renameBound_castSort ρEx ρMu (H.ret_eq σ₁), Pattern.renameBound_app, renameBound_castIdx,
        liftList_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu args]
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .not φ =>
      congrArg Pattern.not (lift_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu φ)
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .and φ₁ φ₂ =>
      congrArg₂ Pattern.and (lift_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu φ₁)
        (lift_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu φ₂)
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .exists_ s' φ =>
      congrArg (Pattern.exists_ (H.sortPartial.toFun s'))
        (lift_renameBound H (liftBoundMap ρEx₁) ρMu₁ (liftBoundMap ρEx) ρMu
          (fun t i ↦ by cases i with | inEq => rfl | inCons j => exact congrArg In.inCons (hEx t j))
          hMu φ)
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .mu φ =>
      congrArg Pattern.mu
        (lift_renameBound H ρEx₁ (liftBoundMap ρMu₁) ρEx (liftBoundMap ρMu) hEx
          (fun t i ↦ by cases i with | inEq => rfl | inCons j => exact congrArg In.inCons (hMu t j))
          φ)

/-- Syntax lifting on argument pattern lists commutes with simultaneous bound-index renaming. -/
theorem liftList_renameBound {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex₁ ex₂ mu₁ mu₂ xs : List sig₁.Sorts} →
      (ρEx₁ : ∀ t, In t ex₁ → In t ex₂) → (ρMu₁ : ∀ t, In t mu₁ → In t mu₂) →
      (ρEx : ∀ t', In t' (ex₁.map H.sortPartial.toFun) → In t' (ex₂.map H.sortPartial.toFun)) →
      (ρMu : ∀ t', In t' (mu₁.map H.sortPartial.toFun) → In t' (mu₂.map H.sortPartial.toFun)) →
      (∀ t (i : In t ex₁),
        ρEx (H.sortPartial.toFun t) (inMap H.sortPartial.toFun i) =
          inMap H.sortPartial.toFun (ρEx₁ t i)) →
      (∀ t (i : In t mu₁),
        ρMu (H.sortPartial.toFun t) (inMap H.sortPartial.toFun i) =
          inMap H.sortPartial.toFun (ρMu₁ t i)) →
      (args : PatternList sig₁ ex₁ mu₁ xs) →
      liftList H (args.renameBound ρEx₁ ρMu₁) = (liftList H args).renameBound ρEx ρMu
  | _, _, _, _, _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, _, ρEx₁, ρMu₁, ρEx, ρMu, hEx, hMu, .cons φ φs =>
      congrArg₂ PatternList.cons (lift_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu φ)
        (liftList_renameBound H ρEx₁ ρMu₁ ρEx ρMu hEx hMu φs)
end

/-- Syntax lifting commutes with bound element-variable context weakening `Pattern.weakenBEVar`. -/
@[simp] theorem lift_weakenBEVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (φ : Pattern sig₁ ex mu s) :
    lift H (φ.weakenBEVar (s' := s')) =
      (lift H φ).weakenBEVar (s' := H.sortPartial.toFun s') :=
  lift_renameBound H (fun _ i ↦ .inCons i) (fun _ i ↦ i) (fun _ i ↦ .inCons i) (fun _ i ↦ i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ

/-- Syntax lifting commutes with bound set-variable context weakening `Pattern.weakenBSVar`. -/
@[simp] theorem lift_weakenBSVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (φ : Pattern sig₁ ex mu s) :
    lift H (φ.weakenBSVar (s' := s')) =
      (lift H φ).weakenBSVar (s' := H.sortPartial.toFun s') :=
  lift_renameBound H (fun _ i ↦ i) (fun _ i ↦ .inCons i) (fun _ i ↦ i) (fun _ i ↦ .inCons i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) φ

mutual
/-- Syntax lifting commutes with capture-avoiding free element-variable substitution
`Pattern.substFEVar`. -/
theorem lift_substFEVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {s' : sig₁.Sorts} (x : sig₁.EV s') :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (ψ : Pattern sig₁ ex mu s') → (φ : Pattern sig₁ ex mu s) →
      lift H (Pattern.substFEVar x ψ φ) =
        Pattern.substFEVar (H.evEquiv s' x) (lift H ψ) (lift H φ)
  | _, _, s, ψ, .fevar y => by
      by_cases h₁ : ∃ hs : s' = s, hs ▸ x = y
      · rcases h₁ with ⟨rfl, rfl⟩
        rw [Pattern.substFEVar_fevar_self, lift_fevar, Pattern.substFEVar_fevar_self]
      · by_cases hs : s' = s
        · subst hs
          have hne : x ≠ y := fun hxy ↦ h₁ ⟨rfl, hxy⟩
          have hne' : H.evEquiv s' x ≠ H.evEquiv s' y :=
            fun hxy' ↦ hne ((H.evEquiv s').injective hxy')
          rw [Pattern.substFEVar_fevar_of_ne _ _ _ hne, lift_fevar,
            Pattern.substFEVar_fevar_of_ne _ _ _ hne']
        · have hs' : H.sortPartial.toFun s' ≠ H.sortPartial.toFun s :=
            fun heq ↦ hs (H.sortPartial.to_inj heq)
          rw [Pattern.substFEVar_fevar_of_sort_ne _ _ _ hs, lift_fevar,
            Pattern.substFEVar_fevar_of_sort_ne _ _ _ hs']
  | _, _, _, _, .fsvar _ | _, _, _, _, .bevar _ | _, _, _, _, .bsvar _ => by rfl
  | _, _, _, ψ, .app σ₁ args => by
      simp only [Pattern.substFEVar_app, lift_app]
      rw [substFEVar_castSort (H.evEquiv s' x) (lift H ψ) (H.ret_eq σ₁), Pattern.substFEVar_app,
        substFEVar_castIdx, liftList_substFEVar H x ψ args]
  | _, _, _, ψ, .not φ => congrArg Pattern.not (lift_substFEVar H x ψ φ)
  | _, _, _, ψ, .and φ₁ φ₂ =>
      congrArg₂ Pattern.and (lift_substFEVar H x ψ φ₁) (lift_substFEVar H x ψ φ₂)
  | _, _, _, ψ, .exists_ t φ => by
      simp only [Pattern.substFEVar_exists, lift_exists]
      rw [lift_substFEVar H x ψ.weakenBEVar φ, lift_weakenBEVar]
  | _, _, _, ψ, .mu φ => by
      simp only [Pattern.substFEVar_mu, lift_mu]
      rw [lift_substFEVar H x ψ.weakenBSVar φ, lift_weakenBSVar]

/-- Syntax lifting on argument lists commutes with `PatternList.substFEVar`. -/
theorem liftList_substFEVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {s' : sig₁.Sorts} (x : sig₁.EV s') :
    {ex mu xs : List sig₁.Sorts} →
      (ψ : Pattern sig₁ ex mu s') → (args : PatternList sig₁ ex mu xs) →
      liftList H (PatternList.substFEVar x ψ args) =
        PatternList.substFEVar (H.evEquiv s' x) (lift H ψ) (liftList H args)
  | _, _, _, _, .nil => by rfl
  | _, _, _, ψ, .cons φ φs =>
      congrArg₂ PatternList.cons (lift_substFEVar H x ψ φ) (liftList_substFEVar H x ψ φs)
end

mutual
/-- Syntax lifting commutes with capture-avoiding free set-variable substitution
`Pattern.substFSVar`. -/
theorem lift_substFSVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {s' : sig₁.Sorts} (X : sig₁.SV s') :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (ψ : Pattern sig₁ ex mu s') → (φ : Pattern sig₁ ex mu s) →
      lift H (Pattern.substFSVar X ψ φ) =
        Pattern.substFSVar (H.svEquiv s' X) (lift H ψ) (lift H φ)
  | _, _, _, _, .fevar _ | _, _, _, _, .bevar _ | _, _, _, _, .bsvar _ => by rfl
  | _, _, s, ψ, .fsvar Y => by
      by_cases h₁ : ∃ hs : s' = s, hs ▸ X = Y
      · rcases h₁ with ⟨rfl, rfl⟩
        rw [Pattern.substFSVar_fsvar_self, lift_fsvar, Pattern.substFSVar_fsvar_self]
      · by_cases hs : s' = s
        · subst hs
          have hne : X ≠ Y := fun hXY ↦ h₁ ⟨rfl, hXY⟩
          have hne' : H.svEquiv s' X ≠ H.svEquiv s' Y :=
            fun hXY' ↦ hne ((H.svEquiv s').injective hXY')
          rw [Pattern.substFSVar_fsvar_of_ne _ _ _ hne, lift_fsvar,
            Pattern.substFSVar_fsvar_of_ne _ _ _ hne']
        · have hs' : H.sortPartial.toFun s' ≠ H.sortPartial.toFun s :=
            fun heq ↦ hs (H.sortPartial.to_inj heq)
          rw [Pattern.substFSVar_fsvar_of_sort_ne _ _ _ hs, lift_fsvar,
            Pattern.substFSVar_fsvar_of_sort_ne _ _ _ hs']
  | _, _, _, ψ, .app σ₁ args => by
      simp only [Pattern.substFSVar_app, lift_app]
      rw [substFSVar_castSort (H.svEquiv s' X) (lift H ψ) (H.ret_eq σ₁), Pattern.substFSVar_app,
        substFSVar_castIdx, liftList_substFSVar H X ψ args]
  | _, _, _, ψ, .not φ => congrArg Pattern.not (lift_substFSVar H X ψ φ)
  | _, _, _, ψ, .and φ₁ φ₂ =>
      congrArg₂ Pattern.and (lift_substFSVar H X ψ φ₁) (lift_substFSVar H X ψ φ₂)
  | _, _, _, ψ, .exists_ t φ => by
      simp only [Pattern.substFSVar_exists, lift_exists]
      rw [lift_substFSVar H X ψ.weakenBEVar φ, lift_weakenBEVar]
  | _, _, _, ψ, .mu φ => by
      simp only [Pattern.substFSVar_mu, lift_mu]
      rw [lift_substFSVar H X ψ.weakenBSVar φ, lift_weakenBSVar]

/-- Syntax lifting on argument lists commutes with `PatternList.substFSVar`. -/
theorem liftList_substFSVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {s' : sig₁.Sorts} (X : sig₁.SV s') :
    {ex mu xs : List sig₁.Sorts} →
      (ψ : Pattern sig₁ ex mu s') → (args : PatternList sig₁ ex mu xs) →
      liftList H (PatternList.substFSVar X ψ args) =
        PatternList.substFSVar (H.svEquiv s' X) (lift H ψ) (liftList H args)
  | _, _, _, _, .nil => by rfl
  | _, _, _, ψ, .cons φ φs =>
      congrArg₂ PatternList.cons (lift_substFSVar H X ψ φ) (liftList_substFSVar H X ψ φs)
end

mutual
/-- Syntax lifting commutes with parallel bound element-variable substitution
`Pattern.substBEVarMap` whenever the substitution maps intertwine along `lift H` and
`inMap H.sortPartial.toFun`. -/
theorem lift_substBEVarMap {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex₁ ex₂ mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (σEx₁ : ∀ r, In r ex₁ → Pattern sig₁ ex₂ mu r) →
      (σEx : ∀ r', In r' (ex₁.map H.sortPartial.toFun) →
        Pattern sig (ex₂.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun) r') →
      (∀ r (i : In r ex₁),
        σEx (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = lift H (σEx₁ r i)) →
      (φ : Pattern sig₁ ex₁ mu s) →
      lift H (Pattern.substBEVarMap σEx₁ φ) = Pattern.substBEVarMap σEx (lift H φ)
  | _, _, _, _, _, _, _, .fevar _ | _, _, _, _, _, _, _, .fsvar _
  | _, _, _, _, _, _, _, .bsvar _ => by rfl
  | _, _, _, _, _, _, hσ, .bevar i => (hσ _ i).symm
  | _, _, _, _, σEx₁, σEx, hσ, .app σ₁ args => by
      change lift H (.app σ₁ (PatternList.substBEVarMap σEx₁ args)) = _
      simp only [lift_app]
      rw [substBEVarMap_castSort σEx (H.ret_eq σ₁)]
      change H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.castIdx (H.params_eq σ₁)
            (liftList H (PatternList.substBEVarMap σEx₁ args))) =
        H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.substBEVarMap σEx
            (PatternList.castIdx (H.params_eq σ₁) (liftList H args)))
      rw [substBEVarMap_castIdx, liftList_substBEVarMap H σEx₁ σEx hσ args]
  | _, _, _, _, σEx₁, σEx, hσ, .not φ => congrArg Pattern.not (lift_substBEVarMap H σEx₁ σEx hσ φ)
  | _, _, _, _, σEx₁, σEx, hσ, .and φ₁ φ₂ =>
      congrArg₂ Pattern.and (lift_substBEVarMap H σEx₁ σEx hσ φ₁)
        (lift_substBEVarMap H σEx₁ σEx hσ φ₂)
  | _, _, _, _, σEx₁, σEx, hσ, .exists_ t φ =>
      congrArg (Pattern.exists_ (H.sortPartial.toFun t))
        (lift_substBEVarMap H (liftBEVarSubst σEx₁) (liftBEVarSubst σEx)
          (fun r i ↦ by
            cases i with
            | inEq => rfl
            | inCons j =>
              change (σEx (H.sortPartial.toFun r) (inMap H.sortPartial.toFun j)).weakenBEVar =
                lift H ((σEx₁ r j).weakenBEVar)
              rw [hσ r j, lift_weakenBEVar]) φ)
  | _, _, _, _, σEx₁, σEx, hσ, .mu φ =>
      congrArg Pattern.mu
        (lift_substBEVarMap H (fun r i ↦ (σEx₁ r i).weakenBSVar)
          (fun r' i' ↦ (σEx r' i').weakenBSVar)
          (fun r i ↦ by
            change (σEx (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i)).weakenBSVar =
              lift H ((σEx₁ r i).weakenBSVar)
            rw [hσ r i, lift_weakenBSVar]) φ)

/-- Syntax lifting on argument lists commutes with `PatternList.substBEVarMap`. -/
theorem liftList_substBEVarMap {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex₁ ex₂ mu xs : List sig₁.Sorts} →
      (σEx₁ : ∀ r, In r ex₁ → Pattern sig₁ ex₂ mu r) →
      (σEx : ∀ r', In r' (ex₁.map H.sortPartial.toFun) →
        Pattern sig (ex₂.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun) r') →
      (∀ r (i : In r ex₁),
        σEx (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = lift H (σEx₁ r i)) →
      (args : PatternList sig₁ ex₁ mu xs) →
      liftList H (PatternList.substBEVarMap σEx₁ args) =
        PatternList.substBEVarMap σEx (liftList H args)
  | _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, σEx₁, σEx, hσ, .cons φ φs =>
      congrArg₂ PatternList.cons (lift_substBEVarMap H σEx₁ σEx hσ φ)
        (liftList_substBEVarMap H σEx₁ σEx hσ φs)
end

/-- Syntax lifting commutes with outermost bound element-variable substitution
`Pattern.substBEVar0`. -/
theorem lift_substBEVar0 {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s' s : sig₁.Sorts}
    (ψ : Pattern sig₁ ex mu s') (φ : Pattern sig₁ (s' :: ex) mu s) :
    lift H (Pattern.substBEVar0 ψ φ) = Pattern.substBEVar0 (lift H ψ) (lift H φ) :=
  lift_substBEVarMap H (singleBEVarSubst [] ψ) (singleBEVarSubst [] (lift H ψ))
    (fun _ i ↦ by cases i <;> rfl) φ

/-- Syntax lifting commutes with locally nameless existential binder opening
`Pattern.openBEVar`. -/
theorem lift_openBEVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s' s : sig₁.Sorts}
    (x : sig₁.EV s') (φ : Pattern sig₁ (s' :: ex) mu s) :
    lift H (φ.openBEVar x) = (lift H φ).openBEVar (H.evEquiv s' x) :=
  lift_substBEVar0 H (.fevar x) φ

mutual
/-- Syntax lifting commutes with parallel bound set-variable substitution
`Pattern.substBSVarMap` whenever the substitution maps intertwine along `lift H` and
`inMap H.sortPartial.toFun`. -/
theorem lift_substBSVarMap {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu₁ mu₂ : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (σMu₁ : ∀ r, In r mu₁ → Pattern sig₁ ex mu₂ r) →
      (σMu : ∀ r', In r' (mu₁.map H.sortPartial.toFun) →
        Pattern sig (ex.map H.sortPartial.toFun) (mu₂.map H.sortPartial.toFun) r') →
      (∀ r (i : In r mu₁),
        σMu (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = lift H (σMu₁ r i)) →
      (φ : Pattern sig₁ ex mu₁ s) →
      lift H (Pattern.substBSVarMap σMu₁ φ) = Pattern.substBSVarMap σMu (lift H φ)
  | _, _, _, _, _, _, _, .fevar _ | _, _, _, _, _, _, _, .fsvar _
  | _, _, _, _, _, _, _, .bevar _ => by rfl
  | _, _, _, _, _, _, hσ, .bsvar i => (hσ _ i).symm
  | _, _, _, _, σMu₁, σMu, hσ, .app σ₁ args => by
      change lift H (.app σ₁ (PatternList.substBSVarMap σMu₁ args)) = _
      simp only [lift_app]
      rw [substBSVarMap_castSort σMu (H.ret_eq σ₁)]
      change H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.castIdx (H.params_eq σ₁)
            (liftList H (PatternList.substBSVarMap σMu₁ args))) =
        H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.substBSVarMap σMu
            (PatternList.castIdx (H.params_eq σ₁) (liftList H args)))
      rw [substBSVarMap_castIdx, liftList_substBSVarMap H σMu₁ σMu hσ args]
  | _, _, _, _, σMu₁, σMu, hσ, .not φ => congrArg Pattern.not (lift_substBSVarMap H σMu₁ σMu hσ φ)
  | _, _, _, _, σMu₁, σMu, hσ, .and φ₁ φ₂ =>
      congrArg₂ Pattern.and (lift_substBSVarMap H σMu₁ σMu hσ φ₁)
        (lift_substBSVarMap H σMu₁ σMu hσ φ₂)
  | _, _, _, _, σMu₁, σMu, hσ, .exists_ t φ =>
      congrArg (Pattern.exists_ (H.sortPartial.toFun t))
        (lift_substBSVarMap H (fun r i ↦ (σMu₁ r i).weakenBEVar)
          (fun r' i' ↦ (σMu r' i').weakenBEVar)
          (fun r i ↦ by
            change (σMu (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i)).weakenBEVar =
              lift H ((σMu₁ r i).weakenBEVar)
            rw [hσ r i, lift_weakenBEVar]) φ)
  | _, _, _, _, σMu₁, σMu, hσ, .mu φ =>
      congrArg Pattern.mu
        (lift_substBSVarMap H (liftBSVarSubst σMu₁) (liftBSVarSubst σMu)
          (fun r i ↦ by
            cases i with
            | inEq => rfl
            | inCons j =>
              change (σMu (H.sortPartial.toFun r) (inMap H.sortPartial.toFun j)).weakenBSVar =
                lift H ((σMu₁ r j).weakenBSVar)
              rw [hσ r j, lift_weakenBSVar]) φ)

/-- Syntax lifting on argument lists commutes with `PatternList.substBSVarMap`. -/
theorem liftList_substBSVarMap {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu₁ mu₂ xs : List sig₁.Sorts} →
      (σMu₁ : ∀ r, In r mu₁ → Pattern sig₁ ex mu₂ r) →
      (σMu : ∀ r', In r' (mu₁.map H.sortPartial.toFun) →
        Pattern sig (ex.map H.sortPartial.toFun) (mu₂.map H.sortPartial.toFun) r') →
      (∀ r (i : In r mu₁),
        σMu (H.sortPartial.toFun r) (inMap H.sortPartial.toFun i) = lift H (σMu₁ r i)) →
      (args : PatternList sig₁ ex mu₁ xs) →
      liftList H (PatternList.substBSVarMap σMu₁ args) =
        PatternList.substBSVarMap σMu (liftList H args)
  | _, _, _, _, _, _, _, .nil => by rfl
  | _, _, _, _, σMu₁, σMu, hσ, .cons φ φs =>
      congrArg₂ PatternList.cons (lift_substBSVarMap H σMu₁ σMu hσ φ)
        (liftList_substBSVarMap H σMu₁ σMu hσ φs)
end

/-- Syntax lifting commutes with outermost bound set-variable substitution
`Pattern.substBSVar0`. -/
theorem lift_substBSVar0 {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s' s : sig₁.Sorts}
    (ψ : Pattern sig₁ ex mu s') (φ : Pattern sig₁ ex (s' :: mu) s) :
    lift H (Pattern.substBSVar0 ψ φ) = Pattern.substBSVar0 (lift H ψ) (lift H φ) :=
  lift_substBSVarMap H (singleBSVarSubst [] ψ) (singleBSVarSubst [] (lift H ψ))
    (fun _ i ↦ by cases i <;> rfl) φ

/-- Syntax lifting commutes with locally nameless least-fixpoint binder opening
`Pattern.openBSVar`. -/
theorem lift_openBSVar {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s' s : sig₁.Sorts}
    (X : sig₁.SV s') (φ : Pattern sig₁ ex (s' :: mu) s) :
    lift H (φ.openBSVar X) = (lift H φ).openBSVar (H.svEquiv s' X) :=
  lift_substBSVar0 H (.fsvar X) φ

mutual
/-- Free element variables of `lift H φ` at an embedded sort `H.sortPartial.toFun s'` are the image
of `φ.fvEV s'` under `H.evEquiv s'`. -/
theorem fvEV_lift_apply {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) (s' : sig₁.Sorts) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) →
      (lift H φ).fvEV (H.sortPartial.toFun s') = H.evEquiv s' '' (φ.fvEV s')
  | _, _, s, .fevar x => by
      ext y
      simp only [lift_fevar, Pattern.fvEV_fevar, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hs', hy⟩ ↦ ?_, fun ⟨z, ⟨hs, hz⟩, hy⟩ ↦ ?_⟩
      · have hs : s' = s := H.sortPartial.to_inj hs'
        subst hs
        have hrfl : hs' = rfl := Subsingleton.elim _ _
        rw [hrfl] at hy
        exact ⟨x, ⟨rfl, rfl⟩, hy.symm⟩
      · subst hs; subst hz; exact ⟨rfl, hy.symm⟩
  | _, _, _, .fsvar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by simp
  | _, _, _, .app σ₁ args => by
      simp only [lift_app]
      rw [fvEV_castSort _ (H.ret_eq σ₁), Pattern.fvEV_app, PatternList.fvEV_castIdx,
        fvEV_liftList_apply H s' args]
      rfl
  | _, _, _, .not φ | _, _, _, .exists_ _ φ | _, _, _, .mu φ => fvEV_lift_apply H s' φ
  | _, _, _, .and φ₁ φ₂ => by
      simp only [lift_and, Pattern.fvEV_and, Set.image_union, fvEV_lift_apply H s' φ₁,
        fvEV_lift_apply H s' φ₂]

/-- Free element variables of `liftList H args` at `H.sortPartial.toFun s'` are the image of
`args.fvEV s'` under `H.evEquiv s'`. -/
theorem fvEV_liftList_apply {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) (s' : sig₁.Sorts) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) →
      (liftList H args).fvEV (H.sortPartial.toFun s') = H.evEquiv s' '' (args.fvEV s')
  | _, _, _, .nil => by simp
  | _, _, _, .cons φ φs => by
      simp only [liftList_cons, PatternList.fvEV_cons, Set.image_union,
        fvEV_lift_apply H s' φ, fvEV_liftList_apply H s' φs]
end

/-- An embedded element variable `H.evEquiv s' x` belongs to `(lift H φ).fvEV` at
`H.sortPartial.toFun s'` if and only if `x ∈ φ.fvEV s'`. -/
@[simp] theorem mem_fvEV_lift_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (x : sig₁.EV s') (φ : Pattern sig₁ ex mu s) :
    H.evEquiv s' x ∈ (lift H φ).fvEV (H.sortPartial.toFun s') ↔ x ∈ φ.fvEV s' := by
  rw [fvEV_lift_apply]; exact (H.evEquiv s').injective.mem_set_image

/-- An embedded element variable `H.evEquiv s' x` is fresh for `lift H φ` at
`H.sortPartial.toFun s'` if and only if `x` is fresh for `φ` at `s'`. -/
theorem notMem_fvEV_lift_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (x : sig₁.EV s') (φ : Pattern sig₁ ex mu s) :
    H.evEquiv s' x ∉ (lift H φ).fvEV (H.sortPartial.toFun s') ↔ x ∉ φ.fvEV s' :=
  not_congr (mem_fvEV_lift_iff H x φ)

mutual
/-- At any sort `t : sig.Sorts` outside the image of `H.sortPartial`, `lift H φ` has no free
element variables. -/
theorem fvEV_lift_of_invFun_eq_none {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {t : sig.Sorts} (ht : H.sortPartial.invFun t = none) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) → (lift H φ).fvEV t = ∅
  | _, _, s, .fevar _ => by
      ext y
      simp only [lift_fevar, Pattern.fvEV_fevar, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hs, _⟩
      rw [hs, H.sortPartial.left_inv s] at ht; cases ht
  | _, _, _, .fsvar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by rfl
  | _, _, _, .app σ₁ args => by
      simp only [lift_app]
      rw [fvEV_castSort _ (H.ret_eq σ₁), Pattern.fvEV_app, PatternList.fvEV_castIdx,
        fvEV_liftList_of_invFun_eq_none H ht args]
  | _, _, _, .not φ | _, _, _, .exists_ _ φ | _, _, _, .mu φ => fvEV_lift_of_invFun_eq_none H ht φ
  | _, _, _, .and φ₁ φ₂ => by
      simp [fvEV_lift_of_invFun_eq_none H ht φ₁, fvEV_lift_of_invFun_eq_none H ht φ₂]

/-- At any sort `t : sig.Sorts` outside the image of `H.sortPartial`, `liftList H args` has no free
element variables. -/
theorem fvEV_liftList_of_invFun_eq_none {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {t : sig.Sorts} (ht : H.sortPartial.invFun t = none) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) → (liftList H args).fvEV t = ∅
  | _, _, _, .nil => by rfl
  | _, _, _, .cons φ φs => by
      simp [fvEV_lift_of_invFun_eq_none H ht φ, fvEV_liftList_of_invFun_eq_none H ht φs]
end

mutual
/-- Free set variables of `lift H φ` at an embedded sort `H.sortPartial.toFun s'` are the image of
`φ.fvSV s'` under `H.svEquiv s'`. -/
theorem fvSV_lift_apply {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) (s' : sig₁.Sorts) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) →
      (lift H φ).fvSV (H.sortPartial.toFun s') = H.svEquiv s' '' (φ.fvSV s')
  | _, _, _, .fevar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by simp
  | _, _, s, .fsvar X => by
      ext Y
      simp only [lift_fsvar, Pattern.fvSV_fsvar, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hs', hY⟩ ↦ ?_, fun ⟨Z, ⟨hs, hZ⟩, hY⟩ ↦ ?_⟩
      · have hs : s' = s := H.sortPartial.to_inj hs'
        subst hs
        have hrfl : hs' = rfl := Subsingleton.elim _ _
        rw [hrfl] at hY
        exact ⟨X, ⟨rfl, rfl⟩, hY.symm⟩
      · subst hs; subst hZ; exact ⟨rfl, hY.symm⟩
  | _, _, _, .app σ₁ args => by
      simp only [lift_app]
      rw [fvSV_castSort _ (H.ret_eq σ₁), Pattern.fvSV_app, PatternList.fvSV_castIdx,
        fvSV_liftList_apply H s' args]
      rfl
  | _, _, _, .not φ | _, _, _, .exists_ _ φ | _, _, _, .mu φ => fvSV_lift_apply H s' φ
  | _, _, _, .and φ₁ φ₂ => by
      simp only [lift_and, Pattern.fvSV_and, Set.image_union, fvSV_lift_apply H s' φ₁,
        fvSV_lift_apply H s' φ₂]

/-- Free set variables of `liftList H args` at `H.sortPartial.toFun s'` are the image of
`args.fvSV s'` under `H.svEquiv s'`. -/
theorem fvSV_liftList_apply {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) (s' : sig₁.Sorts) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) →
      (liftList H args).fvSV (H.sortPartial.toFun s') = H.svEquiv s' '' (args.fvSV s')
  | _, _, _, .nil => by simp
  | _, _, _, .cons φ φs => by
      simp only [liftList_cons, PatternList.fvSV_cons, Set.image_union,
        fvSV_lift_apply H s' φ, fvSV_liftList_apply H s' φs]
end

/-- An embedded set variable `H.svEquiv s' X` belongs to `(lift H φ).fvSV` at
`H.sortPartial.toFun s'` if and only if `X ∈ φ.fvSV s'`. -/
@[simp] theorem mem_fvSV_lift_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (X : sig₁.SV s') (φ : Pattern sig₁ ex mu s) :
    H.svEquiv s' X ∈ (lift H φ).fvSV (H.sortPartial.toFun s') ↔ X ∈ φ.fvSV s' := by
  rw [fvSV_lift_apply]; exact (H.svEquiv s').injective.mem_set_image

/-- An embedded set variable `H.svEquiv s' X` is fresh for `lift H φ` at `H.sortPartial.toFun s'`
if and only if `X` is fresh for `φ` at `s'`. -/
theorem notMem_fvSV_lift_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s s' : sig₁.Sorts} (X : sig₁.SV s') (φ : Pattern sig₁ ex mu s) :
    H.svEquiv s' X ∉ (lift H φ).fvSV (H.sortPartial.toFun s') ↔ X ∉ φ.fvSV s' :=
  not_congr (mem_fvSV_lift_iff H X φ)

mutual
/-- At any sort `t : sig.Sorts` outside the image of `H.sortPartial`, `lift H φ` has no free set
variables. -/
theorem fvSV_lift_of_invFun_eq_none {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {t : sig.Sorts} (ht : H.sortPartial.invFun t = none) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) → (lift H φ).fvSV t = ∅
  | _, _, _, .fevar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by rfl
  | _, _, s, .fsvar _ => by
      ext Y
      simp only [lift_fsvar, Pattern.fvSV_fsvar, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hs, _⟩
      rw [hs, H.sortPartial.left_inv s] at ht; cases ht
  | _, _, _, .app σ₁ args => by
      simp only [lift_app]
      rw [fvSV_castSort _ (H.ret_eq σ₁), Pattern.fvSV_app, PatternList.fvSV_castIdx,
        fvSV_liftList_of_invFun_eq_none H ht args]
  | _, _, _, .not φ | _, _, _, .exists_ _ φ | _, _, _, .mu φ => fvSV_lift_of_invFun_eq_none H ht φ
  | _, _, _, .and φ₁ φ₂ => by
      simp [fvSV_lift_of_invFun_eq_none H ht φ₁, fvSV_lift_of_invFun_eq_none H ht φ₂]

/-- At any sort `t : sig.Sorts` outside the image of `H.sortPartial`, `liftList H args` has no free
set variables. -/
theorem fvSV_liftList_of_invFun_eq_none {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {t : sig.Sorts} (ht : H.sortPartial.invFun t = none) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) → (liftList H args).fvSV t = ∅
  | _, _, _, .nil => by rfl
  | _, _, _, .cons φ φs => by
      simp [fvSV_lift_of_invFun_eq_none H ht φ, fvSV_liftList_of_invFun_eq_none H ht φs]
end

/-! ### Partial syntax unlifting and pattern partial isomorphisms -/

mutual

/-- Structural helper for `unlift`, recursively unlifting a pattern `ψ : Pattern sig ex' mu' s'`
along `H : SigLe sig₁ sig` using explicit index-equality witnesses so dependent pattern matching
never blocks on `sig.ret σ = H.sortPartial.toFun s`. -/
@[expose] def unliftAux {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex' mu' : List sig.Sorts} → {s' : sig.Sorts} →
      Pattern sig ex' mu' s' →
      ∀ (ex mu : List sig₁.Sorts) (s : sig₁.Sorts),
        ex' = ex.map H.sortPartial.toFun →
        mu' = mu.map H.sortPartial.toFun →
        s' = H.sortPartial.toFun s →
        Option (Pattern sig₁ ex mu s)
  | _, _, _, .fevar y, _, _, s, _, _, hs =>
      some (.fevar ((H.evEquiv s).symm (Eq.rec (motive := fun t _ ↦ sig.EV t) y hs)))
  | _, _, _, .fsvar Y, _, _, s, _, _, hs =>
      some (.fsvar ((H.svEquiv s).symm (Eq.rec (motive := fun t _ ↦ sig.SV t) Y hs)))
  | _, _, s', .bevar i, ex, _, s, hex, _, hs =>
      let i' : In (H.sortPartial.toFun s) (ex.map H.sortPartial.toFun) :=
        Eq.rec (motive := fun t _ ↦ In t (ex.map H.sortPartial.toFun))
          (Eq.rec (motive := fun l _ ↦ In s' l) i hex) hs
      some (.bevar (inMapR H.sortPartial.toFun s ex (fun _ _ ↦ H.sortPartial.to_inj) i'))
  | _, _, s', .bsvar i, _, mu, s, _, hmu, hs =>
      let i' : In (H.sortPartial.toFun s) (mu.map H.sortPartial.toFun) :=
        Eq.rec (motive := fun t _ ↦ In t (mu.map H.sortPartial.toFun))
          (Eq.rec (motive := fun l _ ↦ In s' l) i hmu) hs
      some (.bsvar (inMapR H.sortPartial.toFun s mu (fun _ _ ↦ H.sortPartial.to_inj) i'))
  | _, _, _, .app σ args, ex, mu, s, hex, hmu, hs =>
      match hσ : H.symbPartial.invFun σ with
      | none => none
      | some σ₁ =>
          let hparams : sig.params σ = (sig₁.params σ₁).map H.sortPartial.toFun :=
            H.params_eq_of_invFun_eq_some hσ
          let hret : sig₁.ret σ₁ = s :=
            H.sortPartial.to_inj ((H.ret_eq_of_invFun_eq_some hσ).symm.trans hs)
          (unliftListAux H args ex mu (sig₁.params σ₁) hex hmu hparams).map
            (fun args₁ ↦ hret ▸ Pattern.app σ₁ args₁)
  | _, _, _, .not φ, ex, mu, s, hex, hmu, hs =>
      (unliftAux H φ ex mu s hex hmu hs).map Pattern.not
  | _, _, _, .and φ₁ φ₂, ex, mu, s, hex, hmu, hs =>
      (unliftAux H φ₁ ex mu s hex hmu hs).bind fun φ₁' ↦
        (unliftAux H φ₂ ex mu s hex hmu hs).map (Pattern.and φ₁')
  | _, _, _, .exists_ t' φ, ex, mu, s, hex, hmu, hs =>
      match ht : H.sortPartial.invFun t' with
      | none => none
      | some t₁ =>
          let hex' : t' :: _ = (t₁ :: ex).map H.sortPartial.toFun :=
            congrArg₂ List.cons (H.sortPartial.right_inv t' t₁ ht).symm hex
          (unliftAux H φ (t₁ :: ex) mu s hex' hmu hs).map (Pattern.exists_ t₁)
  | _, _, _, .mu φ, ex, mu, s, hex, hmu, hs =>
      (unliftAux H φ ex (s :: mu) s hex (congrArg₂ List.cons hs hmu) hs).map Pattern.mu

/-- Structural helper for `unliftList`, recursively unlifting an argument pattern list along
`H : SigLe sig₁ sig` using explicit index-equality witnesses. -/
@[expose] def unliftListAux {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex' mu' xs' : List sig.Sorts} →
      PatternList sig ex' mu' xs' →
      ∀ (ex mu xs : List sig₁.Sorts),
        ex' = ex.map H.sortPartial.toFun →
        mu' = mu.map H.sortPartial.toFun →
        xs' = xs.map H.sortPartial.toFun →
        Option (PatternList sig₁ ex mu xs)
  | _, _, _, .nil, _, _, xs, _, _, hxs =>
      match xs, hxs with
      | [], _ => some .nil
      | _ :: _, hxs => by simp at hxs
  | _, _, _, .cons φ φs, ex, mu, xs, hex, hmu, hxs =>
      match xs, hxs with
      | [], hxs => by simp at hxs
      | t :: ts, hxs =>
          let ht := (List.cons.inj hxs).1
          let hts := (List.cons.inj hxs).2
          (unliftAux H φ ex mu t hex hmu ht).bind fun φ₁ ↦
            (unliftListAux H φs ex mu ts hex hmu hts).map (PatternList.cons φ₁)

end

/-- Partially unlift a pattern `ψ` over signature `sig` with lifted sort indices back to signature
`sig₁` along `H : SigLe sig₁ sig`, returning `none` if `ψ` contains any symbol outside
`H.symbPartial` or any existentially quantified sort outside `H.sortPartial`. -/
@[expose] def unlift {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    (ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    Option (Pattern sig₁ ex mu s) :=
  unliftAux H ψ ex mu s rfl rfl rfl

/-- Partially unlift an argument pattern list `φs` over signature `sig` with lifted sort indices
back to signature `sig₁` along `H : SigLe sig₁ sig`. -/
@[expose] def unliftList {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu xs : List sig₁.Sorts}
    (φs : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (xs.map H.sortPartial.toFun)) :
    Option (PatternList sig₁ ex mu xs) :=
  unliftListAux H φs ex mu xs rfl rfl rfl

private theorem unliftAux_eq_congr {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex' mu' : List sig.Sorts} {s' : sig.Sorts} (ψ : Pattern sig ex' mu' s')
    {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    (hex₁ hex₂ : ex' = ex.map H.sortPartial.toFun)
    (hmu₁ hmu₂ : mu' = mu.map H.sortPartial.toFun)
    (hs₁ hs₂ : s' = H.sortPartial.toFun s) :
    unliftAux H ψ ex mu s hex₁ hmu₁ hs₁ = unliftAux H ψ ex mu s hex₂ hmu₂ hs₂ := by
  cases Subsingleton.elim hex₁ hex₂
  cases Subsingleton.elim hmu₁ hmu₂
  cases Subsingleton.elim hs₁ hs₂
  rfl

private theorem unliftListAux_eq_congr {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex' mu' xs' : List sig.Sorts} (φs : PatternList sig ex' mu' xs')
    {ex mu xs : List sig₁.Sorts}
    (hex₁ hex₂ : ex' = ex.map H.sortPartial.toFun)
    (hmu₁ hmu₂ : mu' = mu.map H.sortPartial.toFun)
    (hxs₁ hxs₂ : xs' = xs.map H.sortPartial.toFun) :
    unliftListAux H φs ex mu xs hex₁ hmu₁ hxs₁ = unliftListAux H φs ex mu xs hex₂ hmu₂ hxs₂ := by
  cases Subsingleton.elim hex₁ hex₂
  cases Subsingleton.elim hmu₁ hmu₂
  cases Subsingleton.elim hxs₁ hxs₂
  rfl

private theorem unliftAux_castSort {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex' mu' : List sig.Sorts} {s₁' s₂' : sig.Sorts} (h : s₂' = s₁')
    (ψ : Pattern sig ex' mu' s₁') {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    (hex : ex' = ex.map H.sortPartial.toFun) (hmu : mu' = mu.map H.sortPartial.toFun)
    (hs : s₂' = H.sortPartial.toFun s) :
    unliftAux H (h ▸ ψ : Pattern sig ex' mu' s₂') ex mu s hex hmu hs =
      unliftAux H ψ ex mu s hex hmu (h.symm.trans hs) := by cases h; rfl

private theorem unliftListAux_castIdx {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex' mu' xs₁' xs₂' : List sig.Sorts} (h : xs₁' = xs₂')
    (φs : PatternList sig ex' mu' xs₁') {ex mu xs : List sig₁.Sorts}
    (hex : ex' = ex.map H.sortPartial.toFun) (hmu : mu' = mu.map H.sortPartial.toFun)
    (hxs : xs₂' = xs.map H.sortPartial.toFun) :
    unliftListAux H (PatternList.castIdx h φs) ex mu xs hex hmu hxs =
      unliftListAux H φs ex mu xs hex hmu (h.trans hxs) := by cases h; rfl

section UnliftAPI
variable {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
  {ex mu ss : List sig₁.Sorts} {s : sig₁.Sorts}

/-- Unlifting a free element variable applies `(H.evEquiv s).symm` and succeeds with `some`. -/
@[simp] theorem unlift_fevar (x : sig.EV (H.sortPartial.toFun s)) :
    unlift H (.fevar (ex := ex.map H.sortPartial.toFun) (mu := mu.map H.sortPartial.toFun) x) =
      some (.fevar ((H.evEquiv s).symm x)) := by rfl
/-- Unlifting a free set variable applies `(H.svEquiv s).symm` and succeeds with `some`. -/
@[simp] theorem unlift_fsvar (X : sig.SV (H.sortPartial.toFun s)) :
    unlift H (.fsvar (ex := ex.map H.sortPartial.toFun) (mu := mu.map H.sortPartial.toFun) X) =
      some (.fsvar ((H.svEquiv s).symm X)) := by rfl
/-- Unlifting a bound element de Bruijn index pulls it back along `H.sortPartial.toFun` via
`inMapR`. -/
@[simp] theorem unlift_bevar (i : In (H.sortPartial.toFun s) (ex.map H.sortPartial.toFun)) :
    unlift H (.bevar (mu := mu.map H.sortPartial.toFun) i) =
      some (.bevar (inMapR H.sortPartial.toFun s ex (fun _ _ ↦ H.sortPartial.to_inj) i)) := by rfl
/-- Unlifting a bound set de Bruijn index pulls it back along `H.sortPartial.toFun` via
`inMapR`. -/
@[simp] theorem unlift_bsvar (i : In (H.sortPartial.toFun s) (mu.map H.sortPartial.toFun)) :
    unlift H (.bsvar (ex := ex.map H.sortPartial.toFun) i) =
      some (.bsvar (inMapR H.sortPartial.toFun s mu (fun _ _ ↦ H.sortPartial.to_inj) i)) := by rfl
/-- Unlifting a negated pattern maps `Pattern.not` over the unlifted body. -/
@[simp] theorem unlift_not
    (ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    unlift H ψ.not = (unlift H ψ).map Pattern.not := by rfl
/-- Unlifting a conjunction succeeds when both conjuncts unlift and combines them via
`Pattern.and`. -/
@[simp] theorem unlift_and
    (ψ₁ ψ₂ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    unlift H (ψ₁.and ψ₂) =
      (unlift H ψ₁).bind fun φ₁ ↦ (unlift H ψ₂).map (Pattern.and φ₁) := by rfl
/-- Unlifting a least-fixpoint pattern maps `Pattern.mu` over the unlifted body. -/
@[simp] theorem unlift_mu
    (ψ : Pattern sig (ex.map H.sortPartial.toFun)
      (H.sortPartial.toFun s :: mu.map H.sortPartial.toFun) (H.sortPartial.toFun s)) :
    unlift H ψ.mu = (unlift H ψ).map Pattern.mu := by rfl
/-- Unlifting the empty argument pattern list succeeds with `some .nil`. -/
@[simp] theorem unliftList_nil :
    unliftList H (.nil : PatternList sig (ex.map H.sortPartial.toFun)
      (mu.map H.sortPartial.toFun) []) = some .nil := by rfl
/-- Unlifting a non-empty argument pattern list unlifts the head and tail and combines them via
`PatternList.cons`. -/
@[simp] theorem unliftList_cons
    (ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s))
    (ψs : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (ss.map H.sortPartial.toFun)) :
    unliftList H (.cons ψ ψs) =
      (unlift H ψ).bind fun φ ↦ (unliftList H ψs).map (PatternList.cons φ) := by rfl

/-- When the bound sort `t'` satisfies `H.sortPartial.invFun t' = some t₁`, unlifting
`.exists_ t' ψ` unlifts the body at `(t₁ :: ex)` and wraps the result in `Pattern.exists_ t₁`. -/
theorem unlift_exists_of_some {t' : sig.Sorts} {t₁ : sig₁.Sorts}
    (ht : H.sortPartial.invFun t' = some t₁)
    (ψ : Pattern sig (t' :: ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    unlift H (.exists_ t' ψ) =
      (unliftAux H ψ (t₁ :: ex) mu s
        (congrArg₂ List.cons (H.sortPartial.right_inv t' t₁ ht).symm rfl) rfl rfl).map
        (Pattern.exists_ t₁) := by
  dsimp [unlift, unliftAux]
  split
  · rename_i ht'; rw [ht] at ht'; cases ht'
  · rename_i t₁' ht'; rw [ht] at ht'; cases ht'; rfl

/-- Unlifting `.exists_ (H.sortPartial.toFun t₁) ψ` maps `Pattern.exists_ t₁` over `unlift H ψ`. -/
@[simp] theorem unlift_exists_toFun (t₁ : sig₁.Sorts)
    (ψ : Pattern sig (H.sortPartial.toFun t₁ :: ex.map H.sortPartial.toFun)
      (mu.map H.sortPartial.toFun) (H.sortPartial.toFun s)) :
    unlift H (.exists_ (H.sortPartial.toFun t₁) ψ) =
      (unlift H (ex := t₁ :: ex) ψ).map (Pattern.exists_ t₁) := by
  rw [unlift_exists_of_some H (H.sortPartial.left_inv t₁) ψ]
  exact congrArg (Option.map (Pattern.exists_ t₁))
    (unliftAux_eq_congr H ψ _ rfl rfl rfl rfl rfl)

/-- When the bound sort `t'` lies outside the image of `H.sortPartial`
(`H.sortPartial.invFun t' = none`), unlifting `.exists_ t' ψ` returns `none`. -/
theorem unlift_exists_of_none {t' : sig.Sorts} (ht : H.sortPartial.invFun t' = none)
    (ψ : Pattern sig (t' :: ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    unlift H (.exists_ t' ψ) = none := by
  dsimp [unlift, unliftAux]
  split
  · rfl
  · rename_i _ ht'; rw [ht] at ht'; cases ht'

/-- When the head symbol `σ` lies outside the image of `H.symbPartial`
(`H.symbPartial.invFun σ = none`), unlifting any sort-cast application headed by `σ` returns
`none`, even when its return sort equals `H.sortPartial.toFun s`. -/
theorem unlift_app_of_none {σ : sig.Symb} (hσ : H.symbPartial.invFun σ = none)
    (args : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (sig.params σ))
    (hs : H.sortPartial.toFun s = sig.ret σ) :
    unlift H (hs ▸ Pattern.app σ args) = none := by
  change unliftAux H (hs ▸ Pattern.app σ args) ex mu s rfl rfl rfl = none
  rw [unliftAux_castSort H hs]
  dsimp [unliftAux]
  split
  · rfl
  · rename_i _ hσ'; rw [hσ] at hσ'; cases hσ'

end UnliftAPI

mutual
/-- Unlifting a lifted pattern always recovers the original pattern wrapped in `some`. -/
@[simp] theorem unlift_lift {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu : List sig₁.Sorts} → {s : sig₁.Sorts} →
      (φ : Pattern sig₁ ex mu s) → unlift H (lift H φ) = some φ
  | _, _, _, .fevar _ | _, _, _, .fsvar _ | _, _, _, .bevar _ | _, _, _, .bsvar _ => by simp
  | ex, mu, _, .app σ₁ args => by
      have ih : unliftListAux H (liftList H args) ex mu (sig₁.params σ₁) rfl rfl rfl =
          some args := unliftList_liftList H args
      change unliftAux H
        (H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
          (PatternList.castIdx (H.params_eq σ₁) (liftList H args)))
        ex mu (sig₁.ret σ₁) rfl rfl rfl = some (.app σ₁ args)
      rw [unliftAux_castSort H (H.ret_eq σ₁)]
      dsimp [unliftAux]
      split
      · rename_i hσ; rw [H.symbPartial.left_inv σ₁] at hσ; cases hσ
      · rename_i σ₁' hσ
        have hσ_eq : σ₁' = σ₁ := by
          rw [H.symbPartial.left_inv σ₁] at hσ; exact (Option.some.inj hσ).symm
        subst hσ_eq
        rw [unliftListAux_castIdx,
          unliftListAux_eq_congr H (liftList H args) _ rfl _ rfl _ rfl, ih]
        dsimp
  | _, _, _, .not φ | _, _, _, .mu φ => by simp [unlift_lift H φ]
  | _, _, _, .and φ₁ φ₂ => by simp [unlift_lift H φ₁, unlift_lift H φ₂]
  | ex, mu, s, .exists_ t₁ φ => by
      rw [lift_exists, unlift_exists_toFun H (ex := ex) (mu := mu) (s := s) t₁ (lift H φ),
        unlift_lift H φ]
      rfl

/-- Unlifting a lifted argument pattern list always recovers the original list wrapped in `some`. -/
@[simp] theorem unliftList_liftList {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex mu xs : List sig₁.Sorts} →
      (args : PatternList sig₁ ex mu xs) → unliftList H (liftList H args) = some args
  | _, _, _, .nil => by rfl
  | _, _, _, .cons φ φs => by simp [unlift_lift H φ, unliftList_liftList H φs]
end

private def castPat {sig : Signature.{u}} {ex₁ ex₂ mu₁ mu₂ : List sig.Sorts} {s₁ s₂ : sig.Sorts}
    (hex : ex₁ = ex₂) (hmu : mu₁ = mu₂) (hs : s₁ = s₂)
    (φ : Pattern sig ex₁ mu₁ s₁) : Pattern sig ex₂ mu₂ s₂ :=
  Eq.rec (motive := fun l _ ↦ Pattern sig l mu₂ s₂)
    (Eq.rec (motive := fun m _ ↦ Pattern sig ex₁ m s₂)
      (Eq.rec (motive := fun t _ ↦ Pattern sig ex₁ mu₁ t) φ hs) hmu) hex

private theorem castPat_rfl_rfl_cancel {sig : Signature.{u}} {ex mu : List sig.Sorts}
    {s₁ s₂ : sig.Sorts} (h : s₂ = s₁) (φ : Pattern sig ex mu s₁) :
    castPat rfl rfl h (h ▸ φ : Pattern sig ex mu s₂) = φ := by cases h; rfl

private theorem castPat_self {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (hex : ex = ex) (hmu : mu = mu) (hs : s = s) (φ : Pattern sig ex mu s) :
    castPat hex hmu hs φ = φ := by
  have h₁ : hex = rfl := Subsingleton.elim _ _
  have h₂ : hmu = rfl := Subsingleton.elim _ _
  have h₃ : hs = rfl := Subsingleton.elim _ _
  subst h₁; subst h₂; subst h₃; rfl

private def castPatList {sig : Signature.{u}} {ex₁ ex₂ mu₁ mu₂ xs₁ xs₂ : List sig.Sorts}
    (hex : ex₁ = ex₂) (hmu : mu₁ = mu₂) (hxs : xs₁ = xs₂)
    (φs : PatternList sig ex₁ mu₁ xs₁) : PatternList sig ex₂ mu₂ xs₂ :=
  Eq.rec (motive := fun l _ ↦ PatternList sig l mu₂ xs₂)
    (Eq.rec (motive := fun m _ ↦ PatternList sig ex₁ m xs₂)
      (Eq.rec (motive := fun x _ ↦ PatternList sig ex₁ mu₁ x) φs hxs) hmu) hex

mutual
private theorem lift_eq_of_unliftAux_eq_some {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    {ex' mu' : List sig.Sorts} → {s' : sig.Sorts} →
      (ψ : Pattern sig ex' mu' s') →
      ∀ (ex mu : List sig₁.Sorts) (s : sig₁.Sorts)
        (hex : ex' = ex.map H.sortPartial.toFun)
        (hmu : mu' = mu.map H.sortPartial.toFun)
        (hs : s' = H.sortPartial.toFun s)
        {φ₁ : Pattern sig₁ ex mu s},
        unliftAux H ψ ex mu s hex hmu hs = some φ₁ →
        castPat hex.symm hmu.symm hs.symm (lift H φ₁) = ψ
  | _, _, _, .fevar y, _, _, s, hex, hmu, hs, _, h => by
      subst hex; subst hmu; subst hs; cases Option.some.inj h
      exact congrArg Pattern.fevar ((H.evEquiv s).apply_symm_apply y)
  | _, _, _, .fsvar Y, _, _, s, hex, hmu, hs, _, h => by
      subst hex; subst hmu; subst hs; cases Option.some.inj h
      exact congrArg Pattern.fsvar ((H.svEquiv s).apply_symm_apply Y)
  | _, _, _, .bevar i, ex, _, s, hex, hmu, hs, _, h => by
      subst hex; subst hmu; subst hs; cases Option.some.inj h
      exact congrArg Pattern.bevar
        (inMap_inMapR H.sortPartial.toFun s ex (fun _ _ ↦ H.sortPartial.to_inj) i)
  | _, _, _, .bsvar i, _, mu, s, hex, hmu, hs, _, h => by
      subst hex; subst hmu; subst hs; cases Option.some.inj h
      exact congrArg Pattern.bsvar
        (inMap_inMapR H.sortPartial.toFun s mu (fun _ _ ↦ H.sortPartial.to_inj) i)
  | _, _, _, .app σ args, ex, mu, s, hex, hmu, hs, φ₁, h => by
      dsimp [unliftAux] at h
      split at h
      · cases h
      · rename_i σ₁ hσ
        rcases Option.map_eq_some_iff.mp h with ⟨args₁, hargs, hφ₁⟩
        have ih := liftList_eq_of_unliftListAux_eq_some H args ex mu (sig₁.params σ₁) hex hmu
          (H.params_eq_of_invFun_eq_some hσ) hargs
        subst hex; subst hmu
        have hσ_eq : H.symbPartial.toFun σ₁ = σ := H.symbPartial.right_inv σ σ₁ hσ
        subst hσ_eq
        have hret : sig₁.ret σ₁ = s :=
          H.sortPartial.to_inj ((H.ret_eq_of_invFun_eq_some hσ).symm.trans hs)
        subst hret
        generalize H.sortPartial.to_inj ((H.ret_eq_of_invFun_eq_some hσ).symm.trans hs) = hr at hφ₁
        have hrfl : hr = rfl := Subsingleton.elim _ _
        subst hrfl; subst hφ₁
        have hpar_eq : (H.params_eq_of_invFun_eq_some hσ).symm = H.params_eq σ₁ :=
          Subsingleton.elim _ _
        have hargs_eq : PatternList.castIdx (H.params_eq σ₁) (liftList H args₁) = args := by
          rw [← hpar_eq]; exact ih
        have hs_eq : hs.symm = H.ret_eq σ₁ := Subsingleton.elim _ _
        change castPat rfl rfl hs.symm
            (H.ret_eq σ₁ ▸ Pattern.app (H.symbPartial.toFun σ₁)
              (PatternList.castIdx (H.params_eq σ₁) (liftList H args₁))) =
          Pattern.app (H.symbPartial.toFun σ₁) args
        rw [hargs_eq, hs_eq]
        exact castPat_rfl_rfl_cancel (H.ret_eq σ₁) (Pattern.app (H.symbPartial.toFun σ₁) args)
  | _, _, _, .not φ, ex, mu, s, hex, hmu, hs, _, h => by
      rcases Option.map_eq_some_iff.mp h with ⟨φ', hφ', rfl⟩
      have ih := lift_eq_of_unliftAux_eq_some H φ ex mu s hex hmu hs hφ'
      subst hex; subst hmu; subst hs
      exact congrArg Pattern.not ih
  | _, _, _, .and φ₁ φ₂, ex, mu, s, hex, hmu, hs, _, h => by
      rcases Option.bind_eq_some_iff.mp h with ⟨φ₁', hφ₁', h₂⟩
      rcases Option.map_eq_some_iff.mp h₂ with ⟨φ₂', hφ₂', rfl⟩
      have ih₁ := lift_eq_of_unliftAux_eq_some H φ₁ ex mu s hex hmu hs hφ₁'
      have ih₂ := lift_eq_of_unliftAux_eq_some H φ₂ ex mu s hex hmu hs hφ₂'
      subst hex; subst hmu; subst hs
      exact congrArg₂ Pattern.and ih₁ ih₂
  | _, _, _, .exists_ t' φ, ex, mu, s, hex, hmu, hs, _, h => by
      dsimp [unliftAux] at h
      split at h
      · cases h
      · rename_i t₁ ht
        rcases Option.map_eq_some_iff.mp h with ⟨φ', hφ', rfl⟩
        have ih := lift_eq_of_unliftAux_eq_some H φ (t₁ :: ex) mu s
          (congrArg₂ List.cons (H.sortPartial.right_inv t' t₁ ht).symm hex) hmu hs hφ'
        subst hex; subst hmu; subst hs
        have ht_eq : H.sortPartial.toFun t₁ = t' := H.sortPartial.right_inv t' t₁ ht
        subst ht_eq
        rw [castPat_self] at ih
        exact congrArg (Pattern.exists_ (H.sortPartial.toFun t₁)) ih
  | _, _, _, .mu φ, ex, mu, s, hex, hmu, hs, _, h => by
      rcases Option.map_eq_some_iff.mp h with ⟨φ', hφ', rfl⟩
      have ih := lift_eq_of_unliftAux_eq_some H φ ex (s :: mu) s hex
        (congrArg₂ List.cons hs hmu) hs hφ'
      subst hex; subst hmu; subst hs
      exact congrArg Pattern.mu ih

private theorem liftList_eq_of_unliftListAux_eq_some {sig₁ sig : Signature.{u}}
    (H : SigLe sig₁ sig) :
    {ex' mu' xs' : List sig.Sorts} →
      (φs : PatternList sig ex' mu' xs') →
      ∀ (ex mu xs : List sig₁.Sorts)
        (hex : ex' = ex.map H.sortPartial.toFun)
        (hmu : mu' = mu.map H.sortPartial.toFun)
        (hxs : xs' = xs.map H.sortPartial.toFun)
        {φs₁ : PatternList sig₁ ex mu xs},
        unliftListAux H φs ex mu xs hex hmu hxs = some φs₁ →
        castPatList hex.symm hmu.symm hxs.symm (liftList H φs₁) = φs
  | _, _, _, .nil, _, _, xs, hex, hmu, hxs, _, h => by
      subst hex; subst hmu
      cases xs with
      | nil =>
        have hrfl : hxs = rfl := Subsingleton.elim _ _
        subst hrfl; cases Option.some.inj h; rfl
      | cons _ _ => cases hxs
  | _, _, _, .cons φ φs, ex, mu, xs, hex, hmu, hxs, _, h => by
      cases xs with
      | nil => simp at hxs
      | cons t ts =>
        dsimp [unliftListAux] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨φ₁, hφ₁, h₂⟩
        rcases Option.map_eq_some_iff.mp h₂ with ⟨φs₁, hφs₁, rfl⟩
        have ih₁ := lift_eq_of_unliftAux_eq_some H φ ex mu t hex hmu (List.cons.inj hxs).1 hφ₁
        have ih₂ := liftList_eq_of_unliftListAux_eq_some H φs ex mu ts hex hmu
          (List.cons.inj hxs).2 hφs₁
        subst hex; subst hmu
        have ht : _ = H.sortPartial.toFun t := (List.cons.inj hxs).1
        have hts : _ = ts.map H.sortPartial.toFun := (List.cons.inj hxs).2
        subst ht; subst hts
        have hrfl : hxs = rfl := Subsingleton.elim _ _
        subst hrfl
        exact congrArg₂ PatternList.cons ih₁ ih₂
end

/-- Whenever `unlift H ψ = some φ₁`, lifting `φ₁` along `H` reconstructs `ψ`. -/
theorem lift_eq_of_unlift_eq_some {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    {ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)}
    {φ₁ : Pattern sig₁ ex mu s} (h : unlift H ψ = some φ₁) : lift H φ₁ = ψ :=
  lift_eq_of_unliftAux_eq_some H ψ ex mu s rfl rfl rfl h

/-- Whenever `unliftList H φs = some φs₁`, lifting `φs₁` along `H` reconstructs `φs`. -/
theorem liftList_eq_of_unliftList_eq_some {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu xs : List sig₁.Sorts}
    {φs : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (xs.map H.sortPartial.toFun)}
    {φs₁ : PatternList sig₁ ex mu xs} (h : unliftList H φs = some φs₁) : liftList H φs₁ = φs :=
  liftList_eq_of_unliftListAux_eq_some H φs ex mu xs rfl rfl rfl h

/-- `unlift H` and `lift H` assemble into a partial isomorphism between patterns over `sig₁` and
patterns over `sig` with lifted sort environments. -/
def patternPartialIso {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu : List sig₁.Sorts) (s : sig₁.Sorts) :
    PartialIso (Pattern sig₁ ex mu s)
      (Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
        (H.sortPartial.toFun s)) where
  toFun := lift H
  invFun := unlift H
  left_inv := by exact unlift_lift H
  right_inv := by intro _ _ h; exact lift_eq_of_unlift_eq_some H h

/-- Forward map of `patternPartialIso`. -/
@[simp] theorem patternPartialIso_toFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu : List sig₁.Sorts) (s : sig₁.Sorts) (φ : Pattern sig₁ ex mu s) :
    (patternPartialIso H ex mu s).toFun φ = lift H φ := by rfl
/-- Partial inverse of `patternPartialIso`. -/
@[simp] theorem patternPartialIso_invFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu : List sig₁.Sorts) (s : sig₁.Sorts)
    (ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)) :
    (patternPartialIso H ex mu s).invFun ψ = unlift H ψ := by rfl

/-- Characterizes `unlift H ψ = some φ₁` as `lift H φ₁ = ψ`. -/
theorem unlift_eq_some_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s : sig₁.Sorts}
    {ψ : Pattern sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (H.sortPartial.toFun s)}
    {φ₁ : Pattern sig₁ ex mu s} : unlift H ψ = some φ₁ ↔ lift H φ₁ = ψ :=
  (patternPartialIso H ex mu s).invFun_eq_some_iff

/-- Syntax lifting `lift H` is injective on patterns of any fixed sort and bound environments. -/
theorem lift_injective {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu : List sig₁.Sorts} {s : sig₁.Sorts} :
    Function.Injective (lift H (ex := ex) (mu := mu) (s := s)) :=
  (patternPartialIso H ex mu s).toFun_injective

/-- `unliftList H` and `liftList H` assemble into a partial isomorphism between argument pattern
lists over `sig₁` and argument pattern lists over `sig` with lifted sort indices. -/
def patternListPartialIso {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu xs : List sig₁.Sorts) :
    PartialIso (PatternList sig₁ ex mu xs)
      (PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
        (xs.map H.sortPartial.toFun)) where
  toFun := liftList H
  invFun := unliftList H
  left_inv := by exact unliftList_liftList H
  right_inv := by intro _ _ h; exact liftList_eq_of_unliftList_eq_some H h

/-- Forward map of `patternListPartialIso`. -/
@[simp] theorem patternListPartialIso_toFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu xs : List sig₁.Sorts) (args : PatternList sig₁ ex mu xs) :
    (patternListPartialIso H ex mu xs).toFun args = liftList H args := by rfl
/-- Partial inverse of `patternListPartialIso`. -/
@[simp] theorem patternListPartialIso_invFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (ex mu xs : List sig₁.Sorts)
    (φs : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (xs.map H.sortPartial.toFun)) :
    (patternListPartialIso H ex mu xs).invFun φs = unliftList H φs := by rfl

/-- Characterizes `unliftList H φs = some φs₁` as `liftList H φs₁ = φs`. -/
theorem unliftList_eq_some_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {ex mu xs : List sig₁.Sorts}
    {φs : PatternList sig (ex.map H.sortPartial.toFun) (mu.map H.sortPartial.toFun)
      (xs.map H.sortPartial.toFun)}
    {φs₁ : PatternList sig₁ ex mu xs} : unliftList H φs = some φs₁ ↔ liftList H φs₁ = φs :=
  (patternListPartialIso H ex mu xs).invFun_eq_some_iff

/-! ### Shared-return-sort application counterexample for `unlift` -/

/-- Concrete witness over two non-degenerate combinable signatures (each having inhabited sorts,
infinite element and set variable supplies, and inhabited symbol sets) sharing a sort: a symbol `σ`
belonging exclusively to `sig₂` still has return sort `(sigLeLeft G).sortPartial.toFun s₁` and an
argument list that unlifts to `sig₁`, yet `Pattern.app σ args` lies outside the range of
`lift (sigLeLeft G)` and therefore must map to `none` under `unlift (sigLeLeft G)`. -/
theorem exists_shared_sort_app_unlift_eq_none :
    ∃ (sig₁ sig₂ : Signature.{0}) (G : Combinable sig₁ sig₂)
      (_ : ∀ s, Infinite (sig₁.EV s) ∧ Infinite (sig₁.SV s))
      (_ : ∀ s, Infinite (sig₂.EV s) ∧ Infinite (sig₂.SV s))
      (_ : Nonempty sig₁.Symb) (_ : Nonempty sig₂.Symb)
      (s₁ : sig₁.Sorts) (σ : (combine G).Symb)
      (args : PatternList (combine G) [] [] ((combine G).params σ))
      (hpar : (combine G).params σ = [s₁].map (sigLeLeft G).sortPartial.toFun)
      (hret : (sigLeLeft G).sortPartial.toFun s₁ = (combine G).ret σ),
      (unliftList (sigLeLeft G) (ex := []) (mu := []) (xs := [s₁])
        (PatternList.castIdx hpar args)).isSome = true ∧
      (sigLeLeft G).symbPartial.invFun σ = none ∧
      unlift (sigLeLeft G) (ex := []) (mu := []) (s := s₁)
        (hret ▸ Pattern.app σ args) = none ∧
      ∀ φ₁ : Pattern sig₁ [] [] s₁, lift (sigLeLeft G) φ₁ ≠ hret ▸ Pattern.app σ args := by
  let sig₀ : Signature.{0} :=
    { Sorts := PUnit, EV _ := ℕ, SV _ := ℕ, Symb := PUnit,
      params _ := [PUnit.unit], ret _ := PUnit.unit }
  let G₀ : Combinable sig₀ sig₀ :=
    { UnitedSorts := PUnit, subSorts₁ := PartialIso.refl PUnit, subSorts₂ := PartialIso.refl PUnit
      noJunkSorts s := Or.inl ⟨s, rfl⟩
      evAgree _ _ _ _ _ := Equiv.refl ℕ, svAgree _ _ _ _ _ := Equiv.refl ℕ
      UnitedSymb := PUnit ⊕ PUnit, subSymb₁ := inlPartial PUnit PUnit
      subSymb₂ := inrPartial PUnit PUnit
      noJunkSymb | .inl σ₁ => Or.inl ⟨σ₁, rfl⟩ | .inr σ₂ => Or.inr ⟨σ₂, rfl⟩
      argsAgree σ _ _ h₁ h₂ := by cases σ <;> simp at h₁ h₂
      retAgree σ _ _ h₁ h₂ := by cases σ <;> simp at h₁ h₂ }
  refine ⟨sig₀, sig₀, G₀,
    fun _ ↦ ⟨(inferInstance : Infinite ℕ), (inferInstance : Infinite ℕ)⟩,
    fun _ ↦ ⟨(inferInstance : Infinite ℕ), (inferInstance : Infinite ℕ)⟩,
    ⟨PUnit.unit⟩, ⟨PUnit.unit⟩, PUnit.unit, Sum.inr PUnit.unit,
    .cons (.fevar (0 : ℕ)) .nil, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro φ₁ hEq
  have hunl := unlift_lift (sigLeLeft G₀) φ₁
  rw [hEq] at hunl; cases hunl

/-! ### Closed pattern lifting/unlifting and merged theories -/

/-- Lift a sorted bound-variable-closed pattern `(s₁, φ₁)` along `H : SigLe sig₁ sig`. -/
@[expose] def liftClosedPattern {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (p : (s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁) :
    (s : sig.Sorts) × Pattern sig [] [] s :=
  ⟨H.sortPartial.toFun p.1, lift H p.2⟩

/-- Unfolding equation for `liftClosedPattern`. -/
@[simp] theorem liftClosedPattern_mk {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (s₁ : sig₁.Sorts) (φ₁ : Pattern sig₁ [] [] s₁) :
    liftClosedPattern H ⟨s₁, φ₁⟩ = ⟨H.sortPartial.toFun s₁, lift H φ₁⟩ := by rfl

/-- Partially unlift a sorted bound-variable-closed pattern `(s, ψ)` along `H : SigLe sig₁ sig`,
checking first that `s` lies in the image of `H.sortPartial` and then unlifting `ψ`. -/
@[expose] def unliftClosedPattern {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (p : (s : sig.Sorts) × Pattern sig [] [] s) :
    Option ((s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁) :=
  match hs : H.sortPartial.invFun p.1 with
  | none => none
  | some s₁ =>
      (unliftAux H p.2 [] [] s₁ rfl rfl (H.sortPartial.right_inv p.1 s₁ hs).symm).map
        (fun φ₁ ↦ ⟨s₁, φ₁⟩)

/-- When `H.sortPartial.invFun p.1 = none`, `unliftClosedPattern H p` returns `none`. -/
theorem unliftClosedPattern_of_invFun_eq_none {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {p : (s : sig.Sorts) × Pattern sig [] [] s} (hs : H.sortPartial.invFun p.1 = none) :
    unliftClosedPattern H p = none := by
  dsimp [unliftClosedPattern]
  split
  · rfl
  · rename_i _ hs'; rw [hs] at hs'; cases hs'

/-- Unlifting a lifted closed pattern always recovers the original pair wrapped in `some`. -/
@[simp] theorem unliftClosedPattern_liftClosedPattern {sig₁ sig : Signature.{u}}
    (H : SigLe sig₁ sig) (p : (s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁) :
    unliftClosedPattern H (liftClosedPattern H p) = some p := by
  rcases p with ⟨s₁, φ₁⟩
  dsimp [liftClosedPattern, unliftClosedPattern]
  split
  · rename_i hs; rw [H.sortPartial.left_inv s₁] at hs; cases hs
  · rename_i s₁' hs
    have hs_eq : s₁' = s₁ := by
      rw [H.sortPartial.left_inv s₁] at hs; exact (Option.some.inj hs).symm
    subst hs_eq
    rw [unliftAux_eq_congr H (lift H φ₁) rfl rfl rfl rfl _ rfl]
    change (unlift H (ex := []) (mu := []) (lift H φ₁)).map
        (fun φ ↦ (⟨s₁', φ⟩ : (t : sig₁.Sorts) × Pattern sig₁ [] [] t)) =
      some (⟨s₁', φ₁⟩ : (t : sig₁.Sorts) × Pattern sig₁ [] [] t)
    rw [unlift_lift H φ₁]; rfl

/-- Whenever `unliftClosedPattern H p = some p₁`, lifting `p₁` along `H` reconstructs `p`. -/
theorem liftClosedPattern_eq_of_unliftClosedPattern_eq_some {sig₁ sig : Signature.{u}}
    (H : SigLe sig₁ sig) {p : (s : sig.Sorts) × Pattern sig [] [] s}
    {p₁ : (s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁}
    (h : unliftClosedPattern H p = some p₁) : liftClosedPattern H p₁ = p := by
  rcases p with ⟨s, ψ⟩
  dsimp [unliftClosedPattern] at h
  split at h
  · cases h
  · rename_i s₁ hs
    have hs_eq : H.sortPartial.toFun s₁ = s := H.sortPartial.right_inv s s₁ hs
    subst hs_eq
    rcases Option.map_eq_some_iff.mp h with ⟨φ₁, hφ₁, rfl⟩
    rw [unliftAux_eq_congr H ψ rfl rfl rfl rfl _ rfl] at hφ₁
    exact congrArg (Sigma.mk (H.sortPartial.toFun s₁)) (lift_eq_of_unlift_eq_some H hφ₁)

/-- `liftClosedPattern H` and `unliftClosedPattern H` form a partial isomorphism between sorted
closed patterns over `sig₁` and sorted closed patterns over `sig`. -/
def closedPatternPartialIso {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig) :
    PartialIso ((s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁)
      ((s : sig.Sorts) × Pattern sig [] [] s) where
  toFun := liftClosedPattern H
  invFun := unliftClosedPattern H
  left_inv := by exact unliftClosedPattern_liftClosedPattern H
  right_inv := by intro _ _ h; exact liftClosedPattern_eq_of_unliftClosedPattern_eq_some H h

/-- Forward map of `closedPatternPartialIso`. -/
@[simp] theorem closedPatternPartialIso_toFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (p : (s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁) :
    (closedPatternPartialIso H).toFun p = liftClosedPattern H p := by rfl
/-- Partial inverse of `closedPatternPartialIso`. -/
@[simp] theorem closedPatternPartialIso_invFun {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    (p : (s : sig.Sorts) × Pattern sig [] [] s) :
    (closedPatternPartialIso H).invFun p = unliftClosedPattern H p := by rfl

/-- Characterizes `unliftClosedPattern H p = some p₁` as `liftClosedPattern H p₁ = p`. -/
theorem unliftClosedPattern_eq_some_iff {sig₁ sig : Signature.{u}} (H : SigLe sig₁ sig)
    {p : (s : sig.Sorts) × Pattern sig [] [] s}
    {p₁ : (s₁ : sig₁.Sorts) × Pattern sig₁ [] [] s₁} :
    unliftClosedPattern H p = some p₁ ↔ liftClosedPattern H p₁ = p :=
  (closedPatternPartialIso H).invFun_eq_some_iff

/-- Merge two theories `Γ₁ : Theory sig₁` and `Γ₂ : Theory sig₂` along a combinability witness
`G : Combinable sig₁ sig₂` by lifting every axiom of `Γ₁` via `sigLeLeft G` and every axiom of `Γ₂`
via `sigLeRight G` into the combined signature `combine G`. -/
@[expose] def combineT {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂)
    (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂) : Theory (combine G) :=
  liftClosedPattern (sigLeLeft G) '' Γ₁ ∪ liftClosedPattern (sigLeRight G) '' Γ₂

/-- Unfolding equation for `combineT`. -/
theorem combineT_def {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂)
    (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂) :
    combineT G Γ₁ Γ₂ =
      liftClosedPattern (sigLeLeft G) '' Γ₁ ∪ liftClosedPattern (sigLeRight G) '' Γ₂ := by rfl

/-- Membership in the merged theory `combineT G Γ₁ Γ₂` holds if and only if the closed pattern is
lifted either from an axiom in `Γ₁` via `sigLeLeft G` or from an axiom in `Γ₂` via
`sigLeRight G`. -/
@[simp] theorem mem_combineT_iff {sig₁ sig₂ : Signature.{u}} {G : Combinable sig₁ sig₂}
    {Γ₁ : Theory sig₁} {Γ₂ : Theory sig₂}
    {p : (s : (combine G).Sorts) × Pattern (combine G) [] [] s} :
    p ∈ combineT G Γ₁ Γ₂ ↔
      (∃ p₁ ∈ Γ₁, liftClosedPattern (sigLeLeft G) p₁ = p) ∨
        (∃ p₂ ∈ Γ₂, liftClosedPattern (sigLeRight G) p₂ = p) :=
  Set.mem_union p _ _

/-- Merging two empty theories produces the empty theory over `combine G`. -/
@[simp] theorem combineT_empty_empty {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂) :
    combineT G ∅ ∅ = ∅ := by
  ext p
  exact ⟨by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> exact h, False.elim⟩

/-- Monotonicity of theory merging `combineT` with respect to constituent theory inclusion. -/
theorem combineT_mono {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂)
    {Γ₁ Γ₁' : Theory sig₁} {Γ₂ Γ₂' : Theory sig₂}
    (h₁ : Γ₁ ⊆ Γ₁') (h₂ : Γ₂ ⊆ Γ₂') :
    combineT G Γ₁ Γ₂ ⊆ combineT G Γ₁' Γ₂' := by
  dsimp [combineT]
  exact Set.union_subset_union (Set.image_mono (f := liftClosedPattern (sigLeLeft G)) h₁)
    (Set.image_mono (f := liftClosedPattern (sigLeRight G)) h₂)

/-- Equivalence of `combineT` with the `unlift`-based definition of merged theories: a closed
pattern belongs to `combineT G Γ₁ Γ₂` if and only if it unlifts along `sigLeLeft G` to a member of
`Γ₁` or unlifts along `sigLeRight G` to a member of `Γ₂`. -/
theorem combineT_eq_unlift_set {sig₁ sig₂ : Signature.{u}} (G : Combinable sig₁ sig₂)
    (Γ₁ : Theory sig₁) (Γ₂ : Theory sig₂) :
    combineT G Γ₁ Γ₂ =
      { p | (∃ p₁ ∈ Γ₁, unliftClosedPattern (sigLeLeft G) p = some p₁) ∨
          (∃ p₂ ∈ Γ₂, unliftClosedPattern (sigLeRight G) p = some p₂) } := by
  ext p
  simp only [mem_combineT_iff (G := G), Set.mem_ofPred_eq, unliftClosedPattern_eq_some_iff]

end Papers.arxiv_2609_34892
