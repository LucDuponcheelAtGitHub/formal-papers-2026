module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Closure-Preserving
   Rate--Distortion for Reversible Logging", arXiv:2606.16592 (v2),
   https://arxiv.org/abs/2606.16592v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-!
# Preliminaries: Fact Bases, Proof Systems, and Rollback Semantics

This module formalizes Section 2 of Jianfeng Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible Logging"* (`arXiv:2606.16592v2`) in Lean with
standard Lean axioms:

1. **Fact signature and ambient universe**: the ground-atom
   signature `RevAtom E` over event identifiers `E` covering forward/reverse/occurrence predicates,
   causality, conflict, reverse-causality, prevention, blocking, undo precedence, and maximality;
   its sum-of-products decomposition `revAtomEquiv`, induced `Fintype` and `LinearOrder` instances,
   and finite log fact bases `LogFactBase 𝕊 := Finset 𝕊`.
2. **Ground Horn rule systems, monotone closures, and Tarski axioms**:
   ground Horn rules `HornRule`, rule satisfaction `HornRule.SatisfiedBy`, Knaster–Tarski fixed-
   point closure `HornRule.closureSet`, inductive derivability `HornDerivable`, finite saturation
   `HornRule.step`/`HornRule.saturate`, the finite Horn closure operator `hornClosure`, fixed-
   background conditioning `backgroundClosure`, finite saturation computability
   (`finite_horn_closure_computable`), and certification of the Tarski closure axioms
   (`horn_closure_tarski`, `horn_closure_withBackground_tarski`, `horn_closureSet_tarski`).
3. **Rollback capability and equivalence**: the rollback observable
   `rbCapability`, rollback-equivalence `RollbackEquiv`, equivalence with full closure equality
   when `Qrb = Finset.univ` (`rollbackEquiv_iff_closure_eq_of_eq_univ`), sufficiency of full
   closure equality (`rollbackEquiv_of_closure_eq`), a strict-query counterexample to the converse
   on `RevAtom (Fin 2)` (`exists_rollbackEquiv_and_closure_ne`), and rollback observable adequacy
   `IsRbAdequate` with an enabled-reverse-step witness (`exists_revAtom_adequate_witness`).

## Main declarations

- `Papers.arxiv_2606_16592.RevAtom`, `Papers.arxiv_2606_16592.revAtomEquiv`,
  `Papers.arxiv_2606_16592.instFintypeRevAtom`,
  `Papers.arxiv_2606_16592.instLinearOrderRevAtom`, `Papers.arxiv_2606_16592.LogFactBase`
- `Papers.arxiv_2606_16592.HornRule`, `Papers.arxiv_2606_16592.HornDerivable`,
  `Papers.arxiv_2606_16592.hornClosure`, `Papers.arxiv_2606_16592.backgroundClosure`,
  `Papers.arxiv_2606_16592.finite_horn_closure_computable`,
  `Papers.arxiv_2606_16592.horn_closure_tarski`,
  `Papers.arxiv_2606_16592.horn_closure_withBackground_tarski`,
  `Papers.arxiv_2606_16592.horn_closureSet_tarski`
- `Papers.arxiv_2606_16592.rbCapability`, `Papers.arxiv_2606_16592.RollbackEquiv`,
  `Papers.arxiv_2606_16592.rollbackEquiv_iff_closure_eq_of_eq_univ`,
  `Papers.arxiv_2606_16592.rollbackEquiv_of_closure_eq`,
  `Papers.arxiv_2606_16592.exists_rollbackEquiv_and_closure_ne`,
  `Papers.arxiv_2606_16592.IsRbAdequate`,
  `Papers.arxiv_2606_16592.exists_revAtom_adequate_witness`

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:prelim}`
(`arXiv:2606.16592v2`):

- `\label{sec:fact-universe}`, `\label{assm:finiteness}`:
  `RevAtom`, `revAtomEquiv`, `instFintypeRevAtom`, `instLinearOrderRevAtom`, `LogFactBase`,
  `backgroundClosure`
- `\label{def:cn-rev}`: `HornRule`, `HornDerivable`, `hornClosure`,
  `coe_hornClosure_eq_closureSet`, `mem_hornClosure_iff_hornDerivable`,
  `mem_hornClosure_iff_mem_lfp`
- `\label{lem:finite-closure-computable}`: `finite_horn_closure_computable`
- `\label{assm:tarski}`, `\label{lem:horn-tarski}`: `horn_closure_tarski`,
  `horn_closure_withBackground_tarski`, `horn_closureSet_tarski`
- `\label{def:rb-capability}`: `rbCapability`
- `\label{def:rollback-equiv}`: `RollbackEquiv`
- `\label{prop:rb-vs-closure}`: `rollbackEquiv_iff_closure_eq_of_eq_univ`,
  `rollbackEquiv_of_closure_eq`, `exists_rollbackEquiv_and_closure_ne`
- `\label{assm:rb-adequacy}`: `IsRbAdequate`, `exists_revAtom_adequate_witness`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16592

/-! ### 1. Fact Universe and Log Fact Bases -/

/-- Ground atoms over an event-identifier type `E` covering the relational signature for
reversible-logging fact bases and rollback-relevant observables. -/
inductive RevAtom (E : Type*)
  /-- `Fwd(e)`: `e` is a forward event identifier. -/
  | fwd (e : E)
  /-- `Rev(e)`: `e` is a reverse event identifier. -/
  | rev (e : E)
  /-- `Occurs(e)`: event `e` occurred in the execution. -/
  | occurs (e : E)
  /-- `Cause(e₁, e₂)`: forward causal dependency between `e₁` and `e₂`. -/
  | cause (e₁ e₂ : E)
  /-- `Conflict(e₁, e₂)`: conflict relation between `e₁` and `e₂`. -/
  | conflict (e₁ e₂ : E)
  /-- `RevCause(e, u)`: reverse causality between `e` and undoing `u`. -/
  | revCause (e u : E)
  /-- `Prevent(e, u)`: presence of `e` prevents undoing `u`. -/
  | prevent (e u : E)
  /-- `Blocked(u)`: reverse step `u` is blocked. -/
  | blocked (u : E)
  /-- `MustUndoBefore(u₁, u₂)`: `u₁` must be undone before `u₂`. -/
  | mustUndoBefore (u₁ u₂ : E)
  /-- `Maximal(e)`: executed event `e` is maximal in the run. -/
  | maximal (e : E)
  /-- `NonMax(e)`: executed event `e` is non-maximal in the run. -/
  | nonMax (e : E)
  deriving DecidableEq, Repr

/-- Canonical equivalence decomposing `RevAtom E` into sums of `E` and `E × E`. -/
def revAtomEquiv (E : Type*) :
    RevAtom E ≃
      ((E ⊕ E ⊕ E) ⊕ ((E × E) ⊕ (E × E) ⊕ (E × E) ⊕ (E × E))) ⊕
        (E ⊕ (E × E) ⊕ E ⊕ E) where
  toFun
    | .fwd e => Sum.inl (Sum.inl (Sum.inl e))
    | .rev e => Sum.inl (Sum.inl (Sum.inr (Sum.inl e)))
    | .occurs e => Sum.inl (Sum.inl (Sum.inr (Sum.inr e)))
    | .cause e₁ e₂ => Sum.inl (Sum.inr (Sum.inl (e₁, e₂)))
    | .conflict e₁ e₂ => Sum.inl (Sum.inr (Sum.inr (Sum.inl (e₁, e₂))))
    | .revCause e u => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, u)))))
    | .prevent e u => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, u)))))
    | .blocked u => Sum.inr (Sum.inl u)
    | .mustUndoBefore u₁ u₂ => Sum.inr (Sum.inr (Sum.inl (u₁, u₂)))
    | .maximal e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
    | .nonMax e => Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl e)) => .fwd e
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl e))) => .rev e
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr e))) => .occurs e
    | Sum.inl (Sum.inr (Sum.inl (e₁, e₂))) => .cause e₁ e₂
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (e₁, e₂)))) => .conflict e₁ e₂
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, u))))) => .revCause e u
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, u))))) => .prevent e u
    | Sum.inr (Sum.inl u) => .blocked u
    | Sum.inr (Sum.inr (Sum.inl (u₁, u₂))) => .mustUndoBefore u₁ u₂
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => .maximal e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => .nonMax e
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with ((e | e | e) | (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)) |
      (e | ⟨u₁, u₂⟩ | e | e) <;> rfl

/-- Finite enumeration of `RevAtom E` induced from `[Fintype E]` via `revAtomEquiv`. -/
instance instFintypeRevAtom (E : Type*) [Fintype E] : Fintype (RevAtom E) :=
  Fintype.ofEquiv _ (revAtomEquiv E).symm

/-- Cardinality of `RevAtom E` over a finite event type `E`: `6 * |E| + 5 * |E|²`. -/
@[simp]
theorem card_revAtom (E : Type*) [Fintype E] :
    Fintype.card (RevAtom E) = 6 * Fintype.card E + 5 * (Fintype.card E * Fintype.card E) := by
  rw [Fintype.card_congr (revAtomEquiv E)]
  simp only [Fintype.card_sum, Fintype.card_prod]
  omega

/-- Lexicographic key embedding `RevAtom E` into `Fin 11 ×ₗ E ×ₗ E`. -/
def revAtomKey (E : Type*) : RevAtom E → Fin 11 ×ₗ E ×ₗ E
  | .fwd e => toLex (0, toLex (e, e))
  | .rev e => toLex (1, toLex (e, e))
  | .occurs e => toLex (2, toLex (e, e))
  | .cause e₁ e₂ => toLex (3, toLex (e₁, e₂))
  | .conflict e₁ e₂ => toLex (4, toLex (e₁, e₂))
  | .revCause e u => toLex (5, toLex (e, u))
  | .prevent e u => toLex (6, toLex (e, u))
  | .blocked u => toLex (7, toLex (u, u))
  | .mustUndoBefore u₁ u₂ => toLex (8, toLex (u₁, u₂))
  | .maximal e => toLex (9, toLex (e, e))
  | .nonMax e => toLex (10, toLex (e, e))

/-- Injectivity of `revAtomKey`. -/
theorem revAtomKey_injective (E : Type*) : Function.Injective (revAtomKey E) := by
  intro a b h
  cases a <;> cases b <;> simp_all [revAtomKey]

/-- Computable linear order on `RevAtom E` induced from `[LinearOrder E]` via `revAtomKey`,
reusing the derived `DecidableEq` instance. -/
instance instLinearOrderRevAtom (E : Type*) [LinearOrder E] : LinearOrder (RevAtom E) :=
  let _ : LE (RevAtom E) := ⟨fun a b ↦ revAtomKey E a ≤ revAtomKey E b⟩
  let _ : LT (RevAtom E) := ⟨fun a b ↦ revAtomKey E a < revAtomKey E b⟩
  let _ : Max (RevAtom E) := ⟨fun a b ↦ if revAtomKey E a ≤ revAtomKey E b then b else a⟩
  let _ : Min (RevAtom E) := ⟨fun a b ↦ if revAtomKey E a ≤ revAtomKey E b then a else b⟩
  let _ : Ord (RevAtom E) := ⟨fun a b ↦ compare (revAtomKey E a) (revAtomKey E b)⟩
  let _ : DecidableLE (RevAtom E) :=
    fun a b ↦ inferInstanceAs (Decidable (revAtomKey E a ≤ revAtomKey E b))
  let _ : DecidableLT (RevAtom E) :=
    fun a b ↦ inferInstanceAs (Decidable (revAtomKey E a < revAtomKey E b))
  Function.Injective.linearOrder (revAtomKey E) (revAtomKey_injective E) Iff.rfl Iff.rfl
    (fun _ _ ↦ (apply_ite (revAtomKey E) _ _ _).trans (min_def _ _).symm)
    (fun _ _ ↦ (apply_ite (revAtomKey E) _ _ _).trans (max_def _ _).symm)
    (fun _ _ ↦ rfl)

/-- A single-run log fact base over an ambient ground-atom universe `𝕊`. -/
abbrev LogFactBase (𝕊 : Type*) := Finset 𝕊

/-! ### 2. Ground Horn Rule Systems, Fixed-Point Semantics, and Finite Saturation -/

/-- A ground Horn rule `premises ⇒ conclusion` over a ground-atom type `α`. -/
@[ext]
structure HornRule (α : Type*) where
  /-- The finite premise set of the rule. -/
  premises : Finset α
  /-- The conclusion atom derived when every premise holds. -/
  conclusion : α

namespace HornRule

section RuleBasics

variable {α : Type*}

/-- Canonical equivalence between `HornRule α` and `Finset α × α`. -/
def equivProd : HornRule α ≃ Finset α × α where
  toFun r := (r.premises, r.conclusion)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `HornRule.equivProd` extracts `(r.premises, r.conclusion)`. -/
@[simp, grind =]
theorem equivProd_apply (r : HornRule α) : equivProd r = (r.premises, r.conclusion) := rfl

/-- Applying the inverse of `HornRule.equivProd` constructs a `HornRule` from a pair. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : Finset α × α) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `HornRule α` inherited from `α`. -/
instance instDecidableEqHornRule [DecidableEq α] : DecidableEq (HornRule α) := fun r₁ r₂ ↦
  decidable_of_iff (r₁.premises = r₂.premises ∧ r₁.conclusion = r₂.conclusion)
    ⟨fun h ↦ HornRule.ext h.1 h.2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- On a finite ground type `α`, `HornRule α` is finite. -/
instance instFiniteHornRule [Finite α] : Finite (HornRule α) := by
  let _ := Fintype.ofFinite α
  exact Fintype.finite (Fintype.ofEquiv (Finset α × α) equivProd.symm)

/-- A subset `I : Set α` *satisfies* a ground Horn rule `r` if `(r.premises : Set α) ⊆ I`
implies `r.conclusion ∈ I`. -/
def SatisfiedBy (r : HornRule α) (I : Set α) : Prop :=
  (r.premises : Set α) ⊆ I → r.conclusion ∈ I

/-- Definitional unfolding of `HornRule.SatisfiedBy`. -/
theorem satisfiedBy_def (r : HornRule α) (I : Set α) :
    r.SatisfiedBy I = ((r.premises : Set α) ⊆ I → r.conclusion ∈ I) := rfl

/-- Logical characterization of `HornRule.SatisfiedBy`. -/
@[simp, grind =]
theorem satisfiedBy_iff {r : HornRule α} {I : Set α} :
    r.SatisfiedBy I ↔ ((r.premises : Set α) ⊆ I → r.conclusion ∈ I) := Iff.rfl

/-- Immediate consequence operator associated to `rules : Set (HornRule α)` and seed `B : Set α`,
mapping `I ↦ B ∪ I ∪ {r.conclusion | r ∈ rules ∧ (r.premises : Set α) ⊆ I}`. -/
def immediateOp (rules : Set (HornRule α)) (B : Set α) : Set α →o Set α where
  toFun I := B ∪ I ∪ {a : α | ∃ r ∈ rules, (r.premises : Set α) ⊆ I ∧ r.conclusion = a}
  monotone' _ _ hIJ _ hx := by
    rcases hx with (hxB | hxI) | ⟨r, hr, hprem, rfl⟩
    · exact Or.inl (Or.inl hxB)
    · exact Or.inl (Or.inr (hIJ hxI))
    · exact Or.inr ⟨r, hr, hprem.trans hIJ, rfl⟩

/-- Definitional unfolding of `HornRule.immediateOp`. -/
theorem immediateOp_def (rules : Set (HornRule α)) (B I : Set α) :
    immediateOp rules B I =
      B ∪ I ∪ {a : α | ∃ r ∈ rules, (r.premises : Set α) ⊆ I ∧ r.conclusion = a} := rfl

/-- Membership characterization for `HornRule.immediateOp`. -/
@[simp, grind =]
theorem mem_immediateOp_iff {rules : Set (HornRule α)} {B I : Set α} {a : α} :
    a ∈ immediateOp rules B I ↔
      a ∈ B ∨ a ∈ I ∨ ∃ r ∈ rules, (r.premises : Set α) ⊆ I ∧ r.conclusion = a := by
  simp only [immediateOp_def, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- Every set `I` is contained in `immediateOp rules B I`. -/
theorem subset_immediateOp_self (rules : Set (HornRule α)) (B I : Set α) :
    I ⊆ immediateOp rules B I := fun _ hx ↦ mem_immediateOp_iff.mpr (Or.inr (Or.inl hx))

/-- The seed set `B` is contained in `immediateOp rules B I`. -/
theorem subset_immediateOp_seed (rules : Set (HornRule α)) (B I : Set α) :
    B ⊆ immediateOp rules B I := fun _ hx ↦ mem_immediateOp_iff.mpr (Or.inl hx)

/-- Prefixpoint characterization of `HornRule.immediateOp`. -/
theorem immediateOp_le_self_iff {rules : Set (HornRule α)} {B I : Set α} :
    immediateOp rules B I ⊆ I ↔ B ⊆ I ∧ ∀ r ∈ rules, r.SatisfiedBy I := by
  refine ⟨fun hsub ↦ ⟨(subset_immediateOp_seed rules B I).trans hsub, fun r hr hprem ↦
      hsub (mem_immediateOp_iff.mpr (Or.inr (Or.inr ⟨r, hr, hprem, rfl⟩)))⟩,
    fun ⟨hBI, hsat⟩ a ha ↦ ?_⟩
  rcases mem_immediateOp_iff.mp ha with haB | haI | ⟨r, hr, hprem, rfl⟩
  · exact hBI haB
  · exact haI
  · exact hsat r hr hprem

/-- The Knaster–Tarski closure operator on `Set α` generated by `rules : Set (HornRule α)`,
sending `S` to `OrderHom.lfp (HornRule.immediateOp rules S)`. -/
def closureSet (rules : Set (HornRule α)) : ClosureOperator (Set α) :=
  ClosureOperator.ofPred (fun S ↦ OrderHom.lfp (immediateOp rules S))
    (fun I ↦ ∀ r ∈ rules, r.SatisfiedBy I)
    (fun S ↦ (subset_immediateOp_seed rules S _).trans_eq (OrderHom.map_lfp _))
    (fun S r hr hprem ↦ by
      rw [← (immediateOp rules S).map_lfp]
      exact mem_immediateOp_iff.mpr (Or.inr (Or.inr ⟨r, hr, hprem, rfl⟩)))
    (fun S I hSI hI ↦ OrderHom.lfp_le _ (immediateOp_le_self_iff.mpr ⟨hSI, hI⟩))

/-- Function-level unfolding of `HornRule.closureSet`. -/
theorem closureSet_def (rules : Set (HornRule α)) :
    (closureSet rules : Set α → Set α) = fun S ↦ OrderHom.lfp (immediateOp rules S) := rfl

/-- Applying `HornRule.closureSet rules` to `S` computes `OrderHom.lfp (immediateOp rules S)`. -/
@[simp, grind =]
theorem closureSet_apply (rules : Set (HornRule α)) (S : Set α) :
    closureSet rules S = OrderHom.lfp (immediateOp rules S) := rfl

/-- A set `I : Set α` is closed for `HornRule.closureSet rules` iff `I` satisfies every rule. -/
@[simp, grind =]
theorem isClosed_closureSet_iff (rules : Set (HornRule α)) (I : Set α) :
    (closureSet rules).IsClosed I ↔ ∀ r ∈ rules, r.SatisfiedBy I := Iff.rfl

end RuleBasics

end HornRule

/-- Inductive derivability of `a : α` from a seed set `S : Set α` under ground Horn rules
`rules : Set (HornRule α)`. -/
inductive HornDerivable {α : Type*} (rules : Set (HornRule α)) (S : Set α) : α → Prop
  /-- Any element already in the seed set `S` is derivable. -/
  | base {a : α} (ha : a ∈ S) : HornDerivable rules S a
  /-- If all premises of a rule `r ∈ rules` are derivable, then `r.conclusion` is derivable. -/
  | rule {r : HornRule α} (hr : r ∈ rules)
      (hprem : ∀ p ∈ r.premises, HornDerivable rules S p) :
      HornDerivable rules S r.conclusion

/-- Monotonicity of `HornDerivable` in the seed set `S`. -/
theorem HornDerivable.mono {α : Type*} {rules : Set (HornRule α)} {S₁ S₂ : Set α} (hS : S₁ ⊆ S₂)
    {a : α} (ha : HornDerivable rules S₁ a) : HornDerivable rules S₂ a := by
  induction ha with
  | base h => exact HornDerivable.base (hS h)
  | rule hr _ ih => exact HornDerivable.rule hr ih

/-- Monotonicity of `HornDerivable` in the rule set `rules`. -/
theorem HornDerivable.mono_rules {α : Type*} {rules₁ rules₂ : Set (HornRule α)}
    (hrules : rules₁ ⊆ rules₂) {S : Set α} {a : α} (ha : HornDerivable rules₁ S a) :
    HornDerivable rules₂ S a := by
  induction ha with
  | base h => exact HornDerivable.base h
  | rule hr _ ih => exact HornDerivable.rule (hrules hr) ih

/-- **Equivalence of inductive derivability and least fixed point**: `a` is Horn-derivable from
`S` under `rules` if and only if `a ∈ OrderHom.lfp (HornRule.immediateOp rules S)`. -/
theorem hornDerivable_iff_mem_lfp {α : Type*} {rules : Set (HornRule α)} {S : Set α} {a : α} :
    HornDerivable rules S a ↔ a ∈ OrderHom.lfp (HornRule.immediateOp rules S) := by
  refine ⟨fun hd ↦ ?_, fun hlfp ↦ ?_⟩
  · induction hd with
    | base ha =>
      rw [← (HornRule.immediateOp rules S).map_lfp]
      exact HornRule.subset_immediateOp_seed rules S _ ha
    | rule hr _ ih =>
      rw [← (HornRule.immediateOp rules S).map_lfp]
      exact HornRule.mem_immediateOp_iff.mpr (Or.inr (Or.inr ⟨_, hr, fun p hp ↦ ih p hp, rfl⟩))
  · have hle : OrderHom.lfp (HornRule.immediateOp rules S) ⊆ {x : α | HornDerivable rules S x} :=
      OrderHom.lfp_le (HornRule.immediateOp rules S) (HornRule.immediateOp_le_self_iff.mpr
        ⟨fun _ hx ↦ HornDerivable.base hx, fun _ hr hprem ↦ HornDerivable.rule hr hprem⟩)
    exact hle hlfp

/-- Equivalence of inductive derivability with membership in `HornRule.closureSet rules S`. -/
theorem hornDerivable_iff_mem_closureSet {α : Type*} {rules : Set (HornRule α)} {S : Set α}
    {a : α} : HornDerivable rules S a ↔ a ∈ HornRule.closureSet rules S :=
  hornDerivable_iff_mem_lfp

/-- Model-theoretic characterization of Horn derivability: `HornDerivable rules S a` holds if
and only if `a` belongs to every `rules`-closed superset of `S`. -/
theorem hornDerivable_iff_forall_satisfiedBy {α : Type*} {rules : Set (HornRule α)} {S : Set α}
    {a : α} :
    HornDerivable rules S a ↔ ∀ I : Set α, S ⊆ I → (∀ r ∈ rules, r.SatisfiedBy I) → a ∈ I := by
  refine ⟨fun hd I hSI hI ↦ ?_, fun hAll ↦ ?_⟩
  · induction hd with
    | base ha => exact hSI ha
    | rule hr _ ih => exact hI _ hr fun p hp ↦ ih p hp
  · rw [hornDerivable_iff_mem_closureSet]
    exact hAll (HornRule.closureSet rules S) ((HornRule.closureSet rules).le_closure S)
      ((HornRule.isClosed_closureSet_iff rules _).mp
        ((HornRule.closureSet rules).isClosed_closure S))

namespace HornRule

section FiniteStep

variable {α : Type*} [DecidableEq α]

/-- One finite forward-chaining step under `rules : Finset (HornRule α)`: adjoins to `S` the
conclusions of all rules `r ∈ rules` whose premises are contained in `S`. -/
def step (rules : Finset (HornRule α)) (S : Finset α) : Finset α :=
  S ∪ (rules.filter fun r ↦ r.premises ⊆ S).image HornRule.conclusion

/-- Definitional unfolding of `HornRule.step`. -/
theorem step_def (rules : Finset (HornRule α)) (S : Finset α) :
    step rules S = S ∪ (rules.filter fun r ↦ r.premises ⊆ S).image HornRule.conclusion := rfl

/-- Membership characterization for `HornRule.step`. -/
@[simp, grind =]
theorem mem_step_iff {rules : Finset (HornRule α)} {S : Finset α} {a : α} :
    a ∈ step rules S ↔ a ∈ S ∨ ∃ r ∈ rules, r.premises ⊆ S ∧ r.conclusion = a := by
  simp only [step_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Every finite set `S` is contained in `HornRule.step rules S`. -/
theorem subset_step (rules : Finset (HornRule α)) (S : Finset α) : S ⊆ step rules S :=
  Finset.subset_union_left

/-- Monotonicity of `HornRule.step` with respect to `Finset` inclusion. -/
@[gcongr]
theorem step_mono (rules : Finset (HornRule α)) {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂) :
    step rules S₁ ⊆ step rules S₂ := fun _ ha ↦ by
  rcases mem_step_iff.mp ha with haS | ⟨r, hr, hprem, rfl⟩
  · exact subset_step rules S₂ (hS haS)
  · exact mem_step_iff.mpr (Or.inr ⟨r, hr, hprem.trans hS, rfl⟩)

/-- A finite set `S` is a fixed point of `HornRule.step rules` iff `S` is closed under `rules`. -/
theorem step_eq_self_iff {rules : Finset (HornRule α)} {S : Finset α} :
    step rules S = S ↔ ∀ r ∈ rules, r.premises ⊆ S → r.conclusion ∈ S := by
  refine ⟨fun hEq r hr hprem ↦ by rw [← hEq, mem_step_iff]; exact Or.inr ⟨r, hr, hprem, rfl⟩,
    fun hclosed ↦ Finset.Subset.antisymm (fun _ ha ↦ ?_) (subset_step _ _)⟩
  rcases mem_step_iff.mp ha with haS | ⟨r, hr, hprem, rfl⟩
  · exact haS
  · exact hclosed r hr hprem

private lemma subset_iterate_step (rules : Finset (HornRule α)) (S : Finset α) (k : ℕ) :
    S ⊆ (step rules)^[k] S := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_step rules _)

private lemma iterate_step_mono (rules : Finset (HornRule α)) {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂)
    (k : ℕ) : (step rules)^[k] S₁ ⊆ (step rules)^[k] S₂ := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step_mono rules ih

private lemma iterate_step_add_eq_of_step_eq (rules : Finset (HornRule α)) (S : Finset α)
    {k : ℕ} (hk : step rules ((step rules)^[k] S) = (step rules)^[k] S) (m : ℕ) :
    (step rules)^[k + m] S = (step rules)^[k] S := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hk]

end FiniteStep

section FiniteSaturate

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Finite constructive Horn saturation over `[Fintype α]`: `Fintype.card α` iterations of
`HornRule.step rules` starting from `S`. -/
def saturate (rules : Finset (HornRule α)) (S : Finset α) : Finset α :=
  (step rules)^[Fintype.card α] S

/-- Definitional unfolding of `HornRule.saturate`. -/
theorem saturate_def (rules : Finset (HornRule α)) (S : Finset α) :
    saturate rules S = (step rules)^[Fintype.card α] S := rfl

/-- `S` is contained in `HornRule.saturate rules S`. -/
theorem subset_saturate (rules : Finset (HornRule α)) (S : Finset α) : S ⊆ saturate rules S :=
  subset_iterate_step rules S (Fintype.card α)

/-- Monotonicity of `HornRule.saturate` with respect to `Finset` inclusion. -/
@[gcongr]
theorem saturate_mono (rules : Finset (HornRule α)) {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂) :
    saturate rules S₁ ⊆ saturate rules S₂ :=
  iterate_step_mono rules hS (Fintype.card α)

/-- **Finite stabilization**: applying one further `HornRule.step rules` to
`HornRule.saturate rules S` leaves it unchanged. -/
theorem saturate_idem_step (rules : Finset (HornRule α)) (S : Finset α) :
    step rules (saturate rules S) = saturate rules S := by
  rw [saturate_def]; let f : Finset α → Finset α := step rules
  by_cases hfix : ∃ k < Fintype.card α, f (f^[k] S) = f^[k] S
  · obtain ⟨k, hkn, hk⟩ := hfix
    have hkAdd := iterate_step_add_eq_of_step_eq rules S hk (Fintype.card α - k)
    rw [Nat.add_sub_of_le hkn.le] at hkAdd
    rw [hkAdd]; exact hk
  · push Not at hfix
    have hcard : ∀ k ≤ Fintype.card α, S.card + k ≤ (f^[k] S).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkLt : k < Fintype.card α := hk
        have hlt : (f^[k] S).card < (f (f^[k] S)).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr
            ⟨subset_step rules (f^[k] S), (hfix k hkLt).symm⟩)
        rw [Function.iterate_succ_apply']; have ihk := ih hkLt.le; omega
    have hleUniv : (f^[Fintype.card α] S).card ≤ Fintype.card α := Finset.card_le_univ _
    have hgeCard := hcard (Fintype.card α) le_rfl
    have hUniv : f^[Fintype.card α] S = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    rw [hUniv]; exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_step rules Finset.univ)

/-- `HornRule.saturate rules S` is closed under all rules in `rules`. -/
theorem saturate_closed (rules : Finset (HornRule α)) (S : Finset α) :
    ∀ r ∈ rules, r.premises ⊆ saturate rules S → r.conclusion ∈ saturate rules S :=
  step_eq_self_iff.mp (saturate_idem_step rules S)

/-- Every `rules`-closed finite superset `T ⊇ S` contains `HornRule.saturate rules S`. -/
theorem saturate_subset_of_closed {rules : Finset (HornRule α)} {S T : Finset α}
    (hST : S ⊆ T) (hT : ∀ r ∈ rules, r.premises ⊆ T → r.conclusion ∈ T) :
    saturate rules S ⊆ T := by
  have hTstep : step rules T = T := step_eq_self_iff.mpr hT
  have hIter : ∀ k : ℕ, (step rules)^[k] S ⊆ T := fun k ↦ by
    induction k with
    | zero => exact hST
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step_mono rules ih).trans_eq hTstep
  exact hIter (Fintype.card α)

/-- `HornRule.saturate rules S` is the least `Finset α` containing `S` and closed under `rules`. -/
theorem saturate_eq_minimal_closed (rules : Finset (HornRule α)) (S : Finset α) :
    IsLeast {T : Finset α | S ⊆ T ∧ ∀ r ∈ rules, r.premises ⊆ T → r.conclusion ∈ T}
      (saturate rules S) :=
  ⟨⟨subset_saturate rules S, saturate_closed rules S⟩,
    fun _ ⟨hST, hT⟩ ↦ saturate_subset_of_closed hST hT⟩

end FiniteSaturate

end HornRule

/-! ### 3. Monotone Horn Closures, Background Conditioning, and Tarski Axioms -/

section HornClosure

variable {𝕊 : Type*}

/-- Monotone semantic closure operator on `Finset 𝕊` generated by a finite system of ground Horn
rules `rules`. -/
def hornClosure [Fintype 𝕊] [DecidableEq 𝕊] (rules : Finset (HornRule 𝕊)) :
    ClosureOperator (Finset 𝕊) :=
  ClosureOperator.ofPred (HornRule.saturate rules)
    (fun T ↦ ∀ r ∈ rules, r.premises ⊆ T → r.conclusion ∈ T)
    (HornRule.subset_saturate rules) (HornRule.saturate_closed rules)
    (fun _ _ hST hT ↦ HornRule.saturate_subset_of_closed hST hT)

/-- Function-level unfolding of `hornClosure`. -/
theorem hornClosure_def [Fintype 𝕊] [DecidableEq 𝕊] (rules : Finset (HornRule 𝕊)) :
    (hornClosure rules : Finset 𝕊 → Finset 𝕊) = HornRule.saturate rules := rfl

/-- Applying `hornClosure rules` to `S` evaluates to `HornRule.saturate rules S`. -/
@[simp, grind =]
theorem hornClosure_apply [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (S : Finset 𝕊) :
    hornClosure rules S = HornRule.saturate rules S := rfl

/-- A finite set `T` is closed under `hornClosure rules` iff it satisfies every rule in `rules`. -/
@[simp, grind =]
theorem isClosed_hornClosure_iff [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (T : Finset 𝕊) :
    (hornClosure rules).IsClosed T ↔ ∀ r ∈ rules, r.premises ⊆ T → r.conclusion ∈ T := Iff.rfl

/-- Background-conditioned closure operator `S ↦ cn (B ∪ S)` for a fixed static background `B`.
-/
def backgroundClosure [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (B : Finset 𝕊) :
    ClosureOperator (Finset 𝕊) where
  toFun S := cn (B ∪ S)
  monotone' _ _ h := cn.monotone (Finset.union_subset_union_right h)
  le_closure' S := Finset.subset_union_right.trans (cn.le_closure (B ∪ S))
  idempotent' S := Finset.Subset.antisymm
    (cn.closure_min (Finset.union_subset (Finset.subset_union_left.trans (cn.le_closure _))
      Finset.Subset.rfl) (cn.isClosed_closure _))
    (cn.monotone (Finset.union_subset_union_right
      (Finset.subset_union_right.trans (cn.le_closure _))))
  IsClosed S := B ⊆ S ∧ cn.IsClosed S
  isClosed_iff {S} := by
    refine ⟨fun ⟨hBS, hS⟩ ↦ by rw [Finset.union_eq_right.mpr hBS, hS.closure_eq], fun hEq ↦ ?_⟩
    have hBS : B ⊆ S := Finset.subset_union_left.trans ((cn.le_closure _).trans_eq hEq)
    refine ⟨hBS, cn.isClosed_iff.mpr ?_⟩
    rwa [Finset.union_eq_right.mpr hBS] at hEq

/-- Function-level unfolding of `backgroundClosure`. -/
theorem backgroundClosure_def [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (B : Finset 𝕊) :
    (backgroundClosure cn B : Finset 𝕊 → Finset 𝕊) = fun S ↦ cn (B ∪ S) := rfl

/-- Applying `backgroundClosure cn B` to `S` evaluates to `cn (B ∪ S)`. -/
@[simp, grind =]
theorem backgroundClosure_apply [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (B S : Finset 𝕊) :
    backgroundClosure cn B S = cn (B ∪ S) := rfl

/-- A finite set `S` is closed for `backgroundClosure cn B` iff `B ⊆ S` and `cn.IsClosed S`. -/
@[simp, grind =]
theorem backgroundClosure_isClosed_iff [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (B S : Finset 𝕊) :
    (backgroundClosure cn B).IsClosed S ↔ B ⊆ S ∧ cn.IsClosed S := Iff.rfl

/-- Conditioning on the empty background returns the original closure operator. -/
@[simp]
theorem backgroundClosure_empty [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) :
    backgroundClosure cn ∅ = cn := by ext S x; simp

/-- Membership in `hornClosure rules S` coincides with the least fixed point of the immediate
consequence operator. -/
theorem mem_hornClosure_iff_mem_lfp [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (S : Finset 𝕊) (a : 𝕊) :
    a ∈ hornClosure rules S ↔
      a ∈ OrderHom.lfp (HornRule.immediateOp (rules : Set (HornRule 𝕊)) (S : Set 𝕊)) := by
  rw [hornClosure_apply]
  refine ⟨fun ha ↦ ?_, fun hlfp ↦ ?_⟩
  · have hIter : ∀ k : ℕ, (((HornRule.step rules)^[k] S : Finset 𝕊) : Set 𝕊) ⊆
        OrderHom.lfp (HornRule.immediateOp (rules : Set (HornRule 𝕊)) (S : Set 𝕊)) := fun k ↦ by
      induction k with
      | zero => exact (HornRule.closureSet (rules : Set (HornRule 𝕊))).le_closure (S : Set 𝕊)
      | succ k ih =>
        intro x hx; rw [Function.iterate_succ_apply', Finset.mem_coe, HornRule.mem_step_iff] at hx
        rcases hx with hxPrev | ⟨r, hr, hprem, rfl⟩
        · exact ih hxPrev
        · rw [← (HornRule.immediateOp (rules : Set (HornRule 𝕊)) (S : Set 𝕊)).map_lfp]
          exact HornRule.mem_immediateOp_iff.mpr
            (Or.inr (Or.inr ⟨r, hr, (Finset.coe_subset.mpr hprem).trans ih, rfl⟩))
    exact hIter (Fintype.card 𝕊) ha
  · refine Finset.mem_coe.mp (OrderHom.lfp_le _ (HornRule.immediateOp_le_self_iff.mpr
      ⟨Finset.coe_subset.mpr (HornRule.subset_saturate rules S), fun r hr hprem ↦
        Finset.mem_coe.mpr (HornRule.saturate_closed rules S r hr
          (Finset.coe_subset.mp hprem))⟩) hlfp)

/-- Coercing `hornClosure rules S` to `Set 𝕊` equals `HornRule.closureSet` on `(S : Set 𝕊)`. -/
theorem coe_hornClosure_eq_closureSet [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (S : Finset 𝕊) :
    (hornClosure rules S : Set 𝕊) =
      HornRule.closureSet (rules : Set (HornRule 𝕊)) (S : Set 𝕊) := by
  ext a; rw [Finset.mem_coe, mem_hornClosure_iff_mem_lfp, HornRule.closureSet_apply]

/-- Membership in `hornClosure rules S` coincides with inductive Horn derivability from `S`. -/
theorem mem_hornClosure_iff_hornDerivable [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (S : Finset 𝕊) (a : 𝕊) :
    a ∈ hornClosure rules S ↔ HornDerivable (rules : Set (HornRule 𝕊)) (S : Set 𝕊) a := by
  rw [mem_hornClosure_iff_mem_lfp, hornDerivable_iff_mem_lfp]

/-- **Finite Horn closure is effectively computable**: over a finite ground universe `𝕊`,
`hornClosure rules S` equals the `Fintype.card 𝕊`-step saturation of `HornRule.step rules`,
stabilizes under one further step, is the least `rules`-closed superset of `S`, and coincides
with both inductive derivability `HornDerivable` and `OrderHom.lfp`. -/
theorem finite_horn_closure_computable [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (S : Finset 𝕊) :
    hornClosure rules S = (HornRule.step rules)^[Fintype.card 𝕊] S ∧
      HornRule.step rules (hornClosure rules S) = hornClosure rules S ∧
      IsLeast {T : Finset 𝕊 | S ⊆ T ∧ ∀ r ∈ rules, r.premises ⊆ T → r.conclusion ∈ T}
        (hornClosure rules S) ∧
      (∀ a : 𝕊,
        a ∈ hornClosure rules S ↔ HornDerivable (rules : Set (HornRule 𝕊)) (S : Set 𝕊) a) ∧
      (∀ a : 𝕊,
        a ∈ hornClosure rules S ↔
          a ∈ OrderHom.lfp (HornRule.immediateOp (rules : Set (HornRule 𝕊)) (S : Set 𝕊))) :=
  ⟨rfl, HornRule.saturate_idem_step rules S, HornRule.saturate_eq_minimal_closed rules S,
    fun a ↦ mem_hornClosure_iff_hornDerivable rules S a,
    fun a ↦ mem_hornClosure_iff_mem_lfp rules S a⟩

/-- **Tarski closure axioms for `hornClosure`**: `hornClosure rules` is extensive, monotone, and
idempotent on `Finset 𝕊`. -/
theorem horn_closure_tarski [Fintype 𝕊] [DecidableEq 𝕊] (rules : Finset (HornRule 𝕊)) :
    (∀ S : Finset 𝕊, S ⊆ hornClosure rules S) ∧
      (∀ S T : Finset 𝕊, S ⊆ T → hornClosure rules S ⊆ hornClosure rules T) ∧
      (∀ S : Finset 𝕊, hornClosure rules (hornClosure rules S) = hornClosure rules S) :=
  ⟨fun S ↦ (hornClosure rules).le_closure S, fun _ _ hST ↦ (hornClosure rules).monotone hST,
    fun S ↦ (hornClosure rules).idempotent S⟩

/-- **Tarski closure axioms with fixed background**: `backgroundClosure (hornClosure rules) B` is
extensive, monotone, and idempotent on `Finset 𝕊`. -/
theorem horn_closure_withBackground_tarski [Fintype 𝕊] [DecidableEq 𝕊]
    (rules : Finset (HornRule 𝕊)) (B : Finset 𝕊) :
    (∀ S : Finset 𝕊, S ⊆ backgroundClosure (hornClosure rules) B S) ∧
      (∀ S T : Finset 𝕊, S ⊆ T →
        backgroundClosure (hornClosure rules) B S ⊆ backgroundClosure (hornClosure rules) B T) ∧
      (∀ S : Finset 𝕊,
        backgroundClosure (hornClosure rules) B (backgroundClosure (hornClosure rules) B S) =
          backgroundClosure (hornClosure rules) B S) :=
  ⟨fun S ↦ (backgroundClosure (hornClosure rules) B).le_closure S,
    fun _ _ hST ↦ (backgroundClosure (hornClosure rules) B).monotone hST,
    fun S ↦ (backgroundClosure (hornClosure rules) B).idempotent S⟩

/-- **Tarski closure axioms for `HornRule.closureSet`**: the fixed-point closure operator on
`Set 𝕊` generated by arbitrary ground Horn rules is extensive, monotone, and idempotent. -/
theorem horn_closureSet_tarski (rules : Set (HornRule 𝕊)) :
    (∀ S : Set 𝕊, S ⊆ HornRule.closureSet rules S) ∧
      (∀ S T : Set 𝕊, S ⊆ T → HornRule.closureSet rules S ⊆ HornRule.closureSet rules T) ∧
      (∀ S : Set 𝕊,
        HornRule.closureSet rules (HornRule.closureSet rules S) = HornRule.closureSet rules S) :=
  ⟨fun S ↦ (HornRule.closureSet rules).le_closure S,
    fun _ _ hST ↦ (HornRule.closureSet rules).monotone hST,
    fun S ↦ (HornRule.closureSet rules).idempotent S⟩

end HornClosure

/-! ### 4. Rollback Semantics, Closure Invariance, and Adequacy -/

section RollbackSemantics

variable {𝕊 : Type*}

/-- Rollback capability induced by a log `S` relative to a closure operator `cn` and rollback
query vocabulary `Qrb`: `cn S ∩ Qrb`. -/
def rbCapability [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (Qrb S : Finset 𝕊) :
    Finset 𝕊 :=
  cn S ∩ Qrb

/-- Definitional unfolding of `rbCapability`. -/
theorem rbCapability_def [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (Qrb S : Finset 𝕊) :
    rbCapability cn Qrb S = cn S ∩ Qrb := rfl

/-- Membership characterization for `rbCapability`. -/
@[simp, grind =]
theorem mem_rbCapability_iff [DecidableEq 𝕊] {cn : ClosureOperator (Finset 𝕊)}
    {Qrb S : Finset 𝕊} {x : 𝕊} :
    x ∈ rbCapability cn Qrb S ↔ x ∈ cn S ∧ x ∈ Qrb := Finset.mem_inter

/-- `rbCapability cn Qrb S` is contained in `cn S`. -/
theorem rbCapability_subset_closure [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb S : Finset 𝕊) :
    rbCapability cn Qrb S ⊆ cn S := Finset.inter_subset_left

/-- `rbCapability cn Qrb S` is contained in the query vocabulary `Qrb`. -/
theorem rbCapability_subset_query [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb S : Finset 𝕊) :
    rbCapability cn Qrb S ⊆ Qrb := Finset.inter_subset_right

/-- Monotonicity of `rbCapability` in the log `S`. -/
@[gcongr]
theorem rbCapability_mono [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) {S T : Finset 𝕊} (hST : S ⊆ T) :
    rbCapability cn Qrb S ⊆ rbCapability cn Qrb T :=
  Finset.inter_subset_inter_right (cn.monotone hST)

/-- When the query vocabulary is `Finset.univ`, `rbCapability` equals the full closure `cn S`. -/
@[simp]
theorem rbCapability_univ [Fintype 𝕊] [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊) :
    rbCapability cn Finset.univ S = cn S := Finset.inter_univ (cn S)

/-- Two logs `S` and `T` are rollback-equivalent when they induce identical rollback capabilities
`rbCapability cn Qrb S = rbCapability cn Qrb T`. -/
def RollbackEquiv [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (Qrb S T : Finset 𝕊) : Prop :=
  rbCapability cn Qrb S = rbCapability cn Qrb T

/-- Definitional unfolding of `RollbackEquiv`. -/
theorem rollbackEquiv_def [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb S T : Finset 𝕊) :
    RollbackEquiv cn Qrb S T = (rbCapability cn Qrb S = rbCapability cn Qrb T) := rfl

/-- Logical characterization of `RollbackEquiv`. -/
@[simp, grind =]
theorem rollbackEquiv_iff [DecidableEq 𝕊]
    {cn : ClosureOperator (Finset 𝕊)} {Qrb S T : Finset 𝕊} :
    RollbackEquiv cn Qrb S T ↔ rbCapability cn Qrb S = rbCapability cn Qrb T := Iff.rfl

/-- Reflexivity of `RollbackEquiv`. -/
@[refl]
theorem RollbackEquiv.refl [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb S : Finset 𝕊) :
    RollbackEquiv cn Qrb S S := Eq.refl _

/-- Symmetry of `RollbackEquiv`. -/
@[symm]
theorem RollbackEquiv.symm [DecidableEq 𝕊]
    {cn : ClosureOperator (Finset 𝕊)} {Qrb S T : Finset 𝕊} (h : RollbackEquiv cn Qrb S T) :
    RollbackEquiv cn Qrb T S := Eq.symm h

/-- Transitivity of `RollbackEquiv`. -/
@[trans]
theorem RollbackEquiv.trans [DecidableEq 𝕊]
    {cn : ClosureOperator (Finset 𝕊)} {Qrb S T U : Finset 𝕊}
    (hST : RollbackEquiv cn Qrb S T) (hTU : RollbackEquiv cn Qrb T U) :
    RollbackEquiv cn Qrb S U := Eq.trans hST hTU

/-- `RollbackEquiv cn Qrb` is an equivalence relation on `Finset 𝕊`. -/
theorem equivalence_rollbackEquiv [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) :
    Equivalence (RollbackEquiv cn Qrb) :=
  ⟨RollbackEquiv.refl cn Qrb, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- When `Qrb = Finset.univ`, rollback-equivalence coincides with full closure equality. -/
theorem rollbackEquiv_iff_closure_eq_of_eq_univ [Fintype 𝕊] [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) {Qrb : Finset 𝕊} (hQ : Qrb = Finset.univ)
    (S T : Finset 𝕊) : RollbackEquiv cn Qrb S T ↔ cn S = cn T := by
  subst hQ; simp only [rollbackEquiv_iff, rbCapability_univ]

/-- For any query vocabulary `Qrb`, full closure equality implies rollback-equivalence. -/
theorem rollbackEquiv_of_closure_eq [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) {S T : Finset 𝕊} (h : cn S = cn T) :
    RollbackEquiv cn Qrb S T := by
  rw [rollbackEquiv_iff, rbCapability_def, rbCapability_def, h]

/-- Adequacy of the rollback observable `rbCapability cn Qrb` for a target judgment map
`judgments : Finset 𝕊 → J`: rollback-equivalent logs induce identical target judgments. -/
def IsRbAdequate [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    {J : Type*} (judgments : Finset 𝕊 → J) : Prop :=
  ∀ S T, RollbackEquiv cn Qrb S T → judgments S = judgments T

/-- Definitional unfolding of `IsRbAdequate`. -/
theorem isRbAdequate_def [DecidableEq 𝕊] (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊)
    {J : Type*} (judgments : Finset 𝕊 → J) :
    IsRbAdequate cn Qrb judgments =
      ∀ S T, RollbackEquiv cn Qrb S T → judgments S = judgments T := rfl

/-- Logical characterization of `IsRbAdequate`. -/
@[simp, grind =]
theorem isRbAdequate_iff [DecidableEq 𝕊] {cn : ClosureOperator (Finset 𝕊)} {Qrb : Finset 𝕊}
    {J : Type*} {judgments : Finset 𝕊 → J} :
    IsRbAdequate cn Qrb judgments ↔
      ∀ S T, RollbackEquiv cn Qrb S T → judgments S = judgments T := Iff.rfl

/-- An adequate judgment map agrees on any pair of rollback-equivalent logs. -/
theorem IsRbAdequate.eq_of_rollbackEquiv [DecidableEq 𝕊] {cn : ClosureOperator (Finset 𝕊)}
    {Qrb : Finset 𝕊} {J : Type*} {judgments : Finset 𝕊 → J}
    (h : IsRbAdequate cn Qrb judgments) {S T : Finset 𝕊} (hEq : RollbackEquiv cn Qrb S T) :
    judgments S = judgments T := h S T hEq

/-- The observable `rbCapability cn Qrb` is itself adequate for `Qrb`. -/
theorem isRbAdequate_rbCapability [DecidableEq 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (Qrb : Finset 𝕊) :
    IsRbAdequate cn Qrb (rbCapability cn Qrb) := fun _ _ h ↦ h

/-- Post-composition preserves rollback adequacy. -/
theorem IsRbAdequate.comp [DecidableEq 𝕊] {cn : ClosureOperator (Finset 𝕊)} {Qrb : Finset 𝕊}
    {J K : Type*} {judgments : Finset 𝕊 → J} (h : IsRbAdequate cn Qrb judgments) (f : J → K) :
    IsRbAdequate cn Qrb (f ∘ judgments) := fun S T hEq ↦ congrArg f (h S T hEq)

end RollbackSemantics

/-! ### 5. Concrete Reversible-Logging Witnesses on `RevAtom` -/

section Witnesses

/-- Prevention-to-blocking Horn rule `Occurs(e) ∧ Prevent(e, u) ⇒ Blocked(u)` over `RevAtom E`. -/
def preventBlockingRule (E : Type*) [DecidableEq E] (e u : E) : HornRule (RevAtom E) :=
  ⟨{RevAtom.occurs e, RevAtom.prevent e u}, RevAtom.blocked u⟩

/-- Finite system of all prevention-to-blocking Horn rules over `E`. -/
def preventBlockingRules (E : Type*) [Fintype E] [DecidableEq E] :
    Finset (HornRule (RevAtom E)) :=
  Finset.univ.image fun p : E × E ↦ preventBlockingRule E p.1 p.2

/-- Query vocabulary consisting of all `Blocked(u)` ground atoms over `E`. -/
def blockedQuerySet (E : Type*) [Fintype E] [DecidableEq E] : Finset (RevAtom E) :=
  Finset.univ.image RevAtom.blocked

/-- Enabled reverse-step predicate `u ↦ ¬ Blocked(u) ∈ rbCapability cn Qrb S`. -/
def enabledReverse (E : Type*) [DecidableEq E]
    (cn : ClosureOperator (Finset (RevAtom E))) (Qrb S : Finset (RevAtom E)) (u : E) : Prop :=
  ¬ RevAtom.blocked u ∈ rbCapability cn Qrb S

/-- Definitional unfolding of `enabledReverse`. -/
theorem enabledReverse_def (E : Type*) [DecidableEq E]
    (cn : ClosureOperator (Finset (RevAtom E))) (Qrb S : Finset (RevAtom E)) (u : E) :
    enabledReverse E cn Qrb S u = ¬ RevAtom.blocked u ∈ rbCapability cn Qrb S := rfl

/-- Logical characterization of `enabledReverse`. -/
@[simp, grind =]
theorem enabledReverse_iff (E : Type*) [DecidableEq E]
    {cn : ClosureOperator (Finset (RevAtom E))} {Qrb S : Finset (RevAtom E)} {u : E} :
    enabledReverse E cn Qrb S u ↔ ¬ RevAtom.blocked u ∈ rbCapability cn Qrb S := Iff.rfl

/-- `enabledReverse` is always adequate with respect to `rbCapability cn Qrb`. -/
theorem isRbAdequate_enabledReverse (E : Type*) [DecidableEq E]
    (cn : ClosureOperator (Finset (RevAtom E))) (Qrb : Finset (RevAtom E)) :
    IsRbAdequate cn Qrb (enabledReverse E cn Qrb) := by
  intro S T hEq; rw [rollbackEquiv_iff] at hEq; funext u
  rw [enabledReverse_def, enabledReverse_def, hEq]

private lemma blockedQuerySet_ssubset_univ_fin2 : blockedQuerySet (Fin 2) ⊂ Finset.univ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
  have hmem : RevAtom.occurs (0 : Fin 2) ∈ blockedQuerySet (Fin 2) := hEq ▸ Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; cases hu

private lemma preventBlocking_closure_source :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.occurs 0, RevAtom.prevent 0 1, RevAtom.blocked 1} :
        Finset (RevAtom (Fin 2))) := by
  let rules := preventBlockingRules (Fin 2)
  let S : Finset (RevAtom (Fin 2)) := {RevAtom.occurs 0, RevAtom.prevent 0 1}
  let C : Finset (RevAtom (Fin 2)) := {RevAtom.occurs 0, RevAtom.prevent 0 1, RevAtom.blocked 1}
  have hsub : hornClosure rules S ⊆ C := by
    refine (hornClosure rules).closure_min (fun x hx ↦ by
      simp only [S, C, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) ?_
    rw [isClosed_hornClosure_iff]; intro r hr hprem
    rcases Finset.mem_image.mp hr with ⟨⟨e, u⟩, _, rfl⟩
    have he : RevAtom.occurs e ∈ C := hprem (by simp [preventBlockingRule])
    have hpu : RevAtom.prevent e u ∈ C := hprem (by simp [preventBlockingRule])
    simp only [C, Finset.mem_insert, Finset.mem_singleton, RevAtom.occurs.injEq,
      RevAtom.prevent.injEq, reduceCtorEq, or_false, false_or] at he hpu
    rcases he with rfl; rcases hpu with ⟨_, rfl⟩; simp [C, preventBlockingRule]
  have hsup : C ⊆ hornClosure rules S := fun x hx ↦ by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hornClosure rules).le_closure S (by simp [S])
    · exact (hornClosure rules).le_closure S (by simp [S])
    · rw [hornClosure_apply]
      refine HornRule.saturate_closed rules S (preventBlockingRule (Fin 2) 0 1)
        (Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))) fun p hp ↦ ?_
      simp only [preventBlockingRule, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (hornClosure rules).le_closure S (by simp [S])
      · exact (hornClosure rules).le_closure S (by simp [S])
  exact Finset.Subset.antisymm hsub hsup

private lemma preventBlocking_closure_summary :
    hornClosure (preventBlockingRules (Fin 2))
        ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  let rules := preventBlockingRules (Fin 2)
  let T : Finset (RevAtom (Fin 2)) := {RevAtom.blocked 1}
  refine Finset.Subset.antisymm ((hornClosure rules).closure_min Finset.Subset.rfl ?_)
    ((hornClosure rules).le_closure T)
  rw [isClosed_hornClosure_iff]; intro r hr hprem
  rcases Finset.mem_image.mp hr with ⟨⟨e, u⟩, _, rfl⟩
  have he : RevAtom.occurs e ∈ T := hprem (by simp [preventBlockingRule])
  simp [T] at he

private lemma rbCapability_blockedQuerySet_source :
    rbCapability (hornClosure (preventBlockingRules (Fin 2))) (blockedQuerySet (Fin 2))
        ({RevAtom.occurs 0, RevAtom.prevent 0 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  ext x; rw [mem_rbCapability_iff, preventBlocking_closure_source]
  simp only [Finset.mem_insert, Finset.mem_singleton, blockedQuerySet, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨rfl | rfl | rfl, u, hu⟩
    · cases hu
    · cases hu
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), 1, rfl⟩

private lemma rbCapability_blockedQuerySet_summary :
    rbCapability (hornClosure (preventBlockingRules (Fin 2))) (blockedQuerySet (Fin 2))
        ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) =
      ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
  ext x; rw [mem_rbCapability_iff, preventBlocking_closure_summary]
  simp only [Finset.mem_singleton, blockedQuerySet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, 1, rfl⟩

/-- **Strict-query separation witness (`RevAtom (Fin 2)`)**: under the prevention-to-blocking
Horn rules `Occurs(e) ∧ Prevent(e, u) ⇒ Blocked(u)` and the strict `Blocked` query vocabulary
`Qrb ⊂ Finset.univ`, there exist logs `S` and `T` that are rollback-equivalent while having
distinct full closures. -/
theorem exists_rollbackEquiv_and_closure_ne :
    ∃ (rules : Finset (HornRule (RevAtom (Fin 2)))) (Qrb S T : Finset (RevAtom (Fin 2))),
      (∀ e u : Fin 2, ⟨{RevAtom.occurs e, RevAtom.prevent e u}, RevAtom.blocked u⟩ ∈ rules) ∧
      Qrb ⊂ Finset.univ ∧
      RollbackEquiv (hornClosure rules) Qrb S T ∧
      hornClosure rules S ≠ hornClosure rules T := by
  refine ⟨preventBlockingRules (Fin 2), blockedQuerySet (Fin 2),
    {RevAtom.occurs 0, RevAtom.prevent 0 1}, {RevAtom.blocked 1},
    fun e u ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (e, u)),
    blockedQuerySet_ssubset_univ_fin2, ?_, ?_⟩
  · rw [rollbackEquiv_iff, rbCapability_blockedQuerySet_source,
      rbCapability_blockedQuerySet_summary]
  · rw [preventBlocking_closure_source, preventBlocking_closure_summary]
    intro hEq
    have hmem : RevAtom.occurs (0 : Fin 2) ∈ ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
      rw [← hEq]; simp
    simp at hmem

/-- **Adequacy witness on `RevAtom (Fin 2)`**: instantiates `IsRbAdequate` on the enabled-reverse
map `u ↦ ¬ Blocked(u) ∈ rbCapability cn Qrb S` under the prevention-to-blocking Horn rules and the
`Blocked` query vocabulary, exhibiting rollback-equivalent logs with distinct closures on which
event `0` is enabled and event `1` is blocked. -/
theorem exists_revAtom_adequate_witness :
    ∃ (rules : Finset (HornRule (RevAtom (Fin 2)))) (Qrb S T : Finset (RevAtom (Fin 2))),
      (∀ e u : Fin 2, ⟨{RevAtom.occurs e, RevAtom.prevent e u}, RevAtom.blocked u⟩ ∈ rules) ∧
      Qrb ⊂ Finset.univ ∧
      RollbackEquiv (hornClosure rules) Qrb S T ∧
      hornClosure rules S ≠ hornClosure rules T ∧
      IsRbAdequate (hornClosure rules) Qrb
        (fun L u ↦ ¬ RevAtom.blocked u ∈ rbCapability (hornClosure rules) Qrb L) ∧
      (¬ RevAtom.blocked 0 ∈ rbCapability (hornClosure rules) Qrb S) ∧
      ¬ (¬ RevAtom.blocked 1 ∈ rbCapability (hornClosure rules) Qrb S) ∧
      (fun u ↦ ¬ RevAtom.blocked u ∈ rbCapability (hornClosure rules) Qrb S) =
        (fun u ↦ ¬ RevAtom.blocked u ∈ rbCapability (hornClosure rules) Qrb T) := by
  let rules := preventBlockingRules (Fin 2)
  let Qrb := blockedQuerySet (Fin 2)
  let S : Finset (RevAtom (Fin 2)) := {RevAtom.occurs 0, RevAtom.prevent 0 1}
  let T : Finset (RevAtom (Fin 2)) := {RevAtom.blocked 1}
  have hRB : RollbackEquiv (hornClosure rules) Qrb S T := by
    rw [rollbackEquiv_iff, rbCapability_blockedQuerySet_source,
      rbCapability_blockedQuerySet_summary]
  have hNe : hornClosure rules S ≠ hornClosure rules T := by
    rw [preventBlocking_closure_source, preventBlocking_closure_summary]
    intro hEq
    have hmem : RevAtom.occurs (0 : Fin 2) ∈ ({RevAtom.blocked 1} : Finset (RevAtom (Fin 2))) := by
      rw [← hEq]; simp
    simp at hmem
  have hAdeq := isRbAdequate_enabledReverse (Fin 2) (hornClosure rules) Qrb
  refine ⟨rules, Qrb, S, T, fun e u ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (e, u)),
    blockedQuerySet_ssubset_univ_fin2, hRB, hNe, hAdeq, ?_, ?_, hAdeq S T hRB⟩
  · rw [rbCapability_blockedQuerySet_source]; simp
  · rw [rbCapability_blockedQuerySet_source]; simp

end Witnesses

end Papers.arxiv_2606_16592
