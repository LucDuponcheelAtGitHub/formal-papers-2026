module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.Defs

/-!
# Proof-Theoretic and Justification Carriers for Infinitary and Cyclic Sequent Calculi

Proof-theoretic and justification-theoretic carriers for the infinitary sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$, the cyclic sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$, the finitary sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}$, Brotherston's generic infinitary calculus $\mathrm{SC}^\infty$,
cycle normalization, trace manifolds, and justification graphs.

## Main declarations

- `Papers.arxiv_2609_26337.FOIDSequent`: $\mathrm{FO(ID)}$-sequents $\Phi, \Gamma \vdash \Delta$.
- `Papers.arxiv_2609_26337.SCFORule`: Inference rule tags of
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$.
- `Papers.arxiv_2609_26337.PremTag`, `Papers.arxiv_2609_26337.RuleApp`: Premise-branch tags
  and concrete inference-rule applications in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$.
- `Papers.arxiv_2609_26337.InfDerivation`: Infinitary
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivations.
- `Papers.arxiv_2609_26337.CycPreProof`: Cyclic
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proofs.
- `Papers.arxiv_2609_26337.GenericLogic`, `Papers.arxiv_2609_26337.GenPreProof`,
  `Papers.arxiv_2609_26337.GenTraceCriteria`: Brotherston's generic infinitary calculus
  $\mathrm{SC}^\infty$.
- `Papers.arxiv_2609_26337.DerivationHom`: Derivation homomorphisms between
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivations.
- `Papers.arxiv_2609_26337.InductionOrder`, `Papers.arxiv_2609_26337.TraceManifold`,
  `Papers.arxiv_2609_26337.OrderedTraceManifold`: Finitary soundness manifolds for cyclic
  pre-proofs in cycle normal form.
- `Papers.arxiv_2609_26337.DomTerm`, `Papers.arxiv_2609_26337.DomFormula`,
  `Papers.arxiv_2609_26337.Fact`, `Papers.arxiv_2609_26337.Justification`: Justification
  theory over domain-extended vocabularies $\Sigma^{C_D}$.
- `Papers.arxiv_2609_26337.IndHyp`, `Papers.arxiv_2609_26337.IndRuleInstance`,
  `Papers.arxiv_2609_26337.FinitaryProves`: Finitary $\mathrm{SC}_{\mathrm{FO(ID)}}$-provability.

## Source correspondence

- `infinite-proofs.tex`: Section 3, Figure 1, Definitions 3.1 and 3.2.
- `cyclic-proofs.tex`: Section 4.
- `cut-elimination.tex`: Section 7.
- `app-generic-calculuc.tex`: Appendix B, Definition B.1.
- `app-justifications.tex`: Appendix C, Definitions C.1, C.2, and C.3.
- `app-relation.tex`: Appendix E.

## Formalization notes

- In `arXiv:2609.26337v1` (`infinite-proofs.tex` Definitions 3.1–3.2 and `app-generic-calculuc.tex`
  Proposition B.2), sequent contexts are finite sets while derivations store only rule names and
  unindexed child sequent sets, allowing distinct `(case)` premise branches (or `(subst)`
  parameters) to collapse onto the same sequent; `InfDerivation` therefore records concrete
  `RuleApp` applications and `PremTag`-indexed edges (see `README.md#formalization-notes` and
  `Soundness.lean`).
- In `arXiv:2609.26337v1` (`app-relation.tex` line 21), the freshness condition on rule variables
  $\bar{y}$ in `(ind)` omits free occurrences in $\mathrm{IH}_Q$ ($Q \in \Pi$); `IndRuleInstance`
  includes `indPreds.biUnion fun Q ↦ (ihOf Q).freeObjs` (see `README.md#formalization-notes` and
  `CalculusRelations.lean`).
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Sections 3, 4 & 7: Infinitary and Cyclic Sequent Calculi -/

/-- An $\mathrm{FO(ID)}$-sequent $\Phi, \Gamma \vdash \Delta$, where $\Phi$ is an
$\mathrm{FO(ID)}$-definition and $\Gamma, \Delta$ are finite sets of $\mathrm{FO}$-formulae
(`infinite-proofs.tex` line 4). -/
@[ext]
structure FOIDSequent where
  /-- The inductive definition $\Phi$ on the left of the sequent. -/
  defn : FOIDDef
  /-- The finite set $\Gamma$ of antecedent $\mathrm{FO}$-formulae. -/
  lhs : Finset FOFormula
  /-- The finite set $\Delta$ of succedent $\mathrm{FO}$-formulae. -/
  rhs : Finset FOFormula
  deriving DecidableEq

/-- Free object symbols of an $\mathrm{FO(ID)}$-sequent $\Phi, \Gamma \vdash \Delta$. -/
@[expose] def FOIDSequent.freeObjs (S : FOIDSequent) : Finset ObjSym :=
  S.defn.freeObjs ∪ freeObjsFinset S.lhs ∪ freeObjsFinset S.rhs

/-- Non-logical symbols occurring in an $\mathrm{FO(ID)}$-sequent $\Phi, \Gamma \vdash \Delta$. -/
@[expose] def FOIDSequent.syms (S : FOIDSequent) : Finset NonLogicalSym :=
  S.defn.syms ∪ S.lhs.biUnion FOFormula.voc ∪ S.rhs.biUnion FOFormula.voc

/-- A structure $\mathcal{I}$ satisfies an $\mathrm{FO(ID)}$-sequent $\Phi, \Gamma \vdash \Delta$
when $\mathcal{I} \models_{\mathrm{wf}} \Phi$ and
$\forall \varphi \in \Gamma, \mathcal{I} \models \varphi$ implies
$\exists \psi \in \Delta, \mathcal{I} \models \psi$ (`infinite-proofs.tex` line 14). -/
@[expose] def FOIDSequent.ModelsWf {D : Type*} (S : FOIDSequent) (I : TwoValStruct D) : Prop :=
  I.ModelsWfDef S.defn → (∀ φ ∈ S.lhs, I.ModelsFO φ) → ∃ ψ ∈ S.rhs, I.ModelsFO ψ

/-- A structure $\mathcal{I}$ is a countermodel for an $\mathrm{FO(ID)}$-sequent
$\Phi, \Gamma \vdash \Delta$ if $\mathcal{I} \models_{\mathrm{wf}} \Phi$,
$\forall \varphi \in \Gamma, \mathcal{I} \models \varphi$, and
$\forall \psi \in \Delta, \mathcal{I} \not\models \psi$ (`infinite-proofs.tex` line 234). -/
@[expose] def FOIDSequent.IsCountermodel {D : Type*} (S : FOIDSequent)
    (I : TwoValStruct D) : Prop :=
  I.ModelsWfDef S.defn ∧ (∀ φ ∈ S.lhs, I.ModelsFO φ) ∧ (∀ ψ ∈ S.rhs, ¬ I.ModelsFO ψ)

@[simp] theorem FOIDSequent.isCountermodel_iff_not_modelsWf {D : Type*} (S : FOIDSequent)
    (I : TwoValStruct D) :
    S.IsCountermodel I ↔ ¬ S.ModelsWf I := by
  cases S; cases I
  simp only [FOIDSequent.IsCountermodel, FOIDSequent.ModelsWf, not_imp, not_exists, not_and]

/-- An $\mathrm{FO(ID)}$-sequent $\mathcal{S}$ is valid under the well-founded semantics if every
two-valued structure satisfies $\mathcal{S}$. -/
@[expose] def FOIDSequent.IsWfValid (S : FOIDSequent) : Prop :=
  ∀ (D : Type) (I : TwoValStruct D), S.ModelsWf I

@[simp] theorem FOIDSequent.isWfValid_iff (S : FOIDSequent) :
    S.IsWfValid ↔ ∀ (D : Type) (I : TwoValStruct D), S.ModelsWf I := by rfl

/-- Tags for the inference rules of $\mathrm{SC}_{\mathrm{FO}}$ and
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ (`infinite-proofs.tex` Figure 1 and lines 162–185). -/
inductive SCFORule : Type
  | ax | wk | subst | cut
  | negL | negR | disjL | disjR
  | conjL | conjR | impL | impR
  | allL | allR | exL | exR
  | eqL | eqR | defR | caseL
  deriving DecidableEq

/-- Auxiliary equality formulas $\bar{v} = \bar{t}[\bar{y}/\bar{x}]$ introduced in the `(case)`
premise for rule $r$ defining $P$. -/
@[expose] def caseAuxEqs {P : PredSym} (vs : Fin P.arity → FOTerm) (r : DefRule) (hr : r.headPred =
    P)
    (ys : List ObjSym) : Finset FOFormula :=
  let σ := substMapOfLists r.vars (ys.map FOTerm.var)
  Finset.univ.image fun i : Fin P.arity ↦
    FOFormula.eq (vs i) ((r.headArgs (i.cast (congrArg PredSym.arity hr).symm)).simulSubst σ)

@[simp] theorem mem_caseAuxEqs {P : PredSym} {vs : Fin P.arity → FOTerm} {r : DefRule}
    {hr : r.headPred = P} {ys : List ObjSym} {φ : FOFormula} :
    φ ∈ caseAuxEqs vs r hr ys ↔ ∃ i : Fin P.arity,
      φ = FOFormula.eq (vs i)
        ((r.headArgs (i.cast (congrArg PredSym.arity hr).symm)).simulSubst
          (substMapOfLists r.vars (ys.map FOTerm.var))) := by
  simp only [caseAuxEqs, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Builds the case-distinction premise
$\Phi, \Gamma, \bar{v} = \bar{t}[\bar{y}/\bar{x}], \varphi[\bar{y}/\bar{x}] \vdash \Delta$ for a
definitional rule $r$ defining $P$ and fresh variable tuple `ys`. -/
@[expose] def casePremise (Φ : FOIDDef) (Γ Δ : Finset FOFormula) {P : PredSym}
    (vs : Fin P.arity → FOTerm) (r : DefRule) (hr : r.headPred = P)
    (ys : List ObjSym) : FOIDSequent :=
  ⟨Φ, insert (r.instBody (ys.map FOTerm.var)) (Γ ∪ caseAuxEqs vs r hr ys), Δ⟩

/-- Premise-branch tags indexing the outgoing edges of a concrete inference-rule application in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
inductive PremTag : Type
  | unary : PremTag
  | left : PremTag
  | right : PremTag
  | caseRule (r : DefRule) : PremTag

instance instDecidableEqPremTag : DecidableEq PremTag
  | .unary, .unary | .left, .left | .right, .right => isTrue rfl
  | .caseRule r₁, .caseRule r₂ =>
    if h : r₁ = r₂ then isTrue (h ▸ rfl) else isFalse (by rintro ⟨⟩; exact h rfl)
  | .unary, .left | .unary, .right | .unary, .caseRule _ | .left, .unary | .left, .right
  | .left, .caseRule _ | .right, .unary | .right, .left | .right, .caseRule _
  | .caseRule _, .unary | .caseRule _, .left | .caseRule _, .right => isFalse (by rintro ⟨⟩)

/-- Concrete application instance of an inference rule of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$,
recording the rule parameters so that its conclusion, premise-indexed child sequents, and one-step
trace and progression relations are uniquely determined (`infinite-proofs.tex` Figure 1,
lines 162–185, and `def:trace`). -/
inductive RuleApp : Type
  | ax (Φ : FOIDDef) (Γ Δ : Finset FOFormula)
      (h : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ) : RuleApp
  | wk (Φ : FOIDDef) (Γ Δ Γ' Δ' : Finset FOFormula)
      (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) : RuleApp
  | subst (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x : ObjSym) (t : FOTerm)
      (hΦ : x ∉ Φ.freeObjs) : RuleApp
  | cut (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ : FOFormula) : RuleApp
  | negL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ : FOFormula) : RuleApp
  | negR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ : FOFormula) : RuleApp
  | disjL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | disjR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | conjL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | conjR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | impL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | impR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (φ ψ : FOFormula) : RuleApp
  | allL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x : ObjSym) (φ : FOFormula)
      (t : FOTerm) : RuleApp
  | allR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x y : ObjSym) (φ : FOFormula)
      (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
        (FOFormula.all x φ).freeObjs) : RuleApp
  | exL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x y : ObjSym) (φ : FOFormula)
      (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
        (FOFormula.ex x φ).freeObjs) : RuleApp
  | exR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x : ObjSym) (φ : FOFormula)
      (t : FOTerm) : RuleApp
  | eqL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (x y : ObjSym) (t s : FOTerm)
      (hx : x ∉ Φ.freeObjs) (hy : y ∉ Φ.freeObjs) : RuleApp
  | eqR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (t : FOTerm) : RuleApp
  | defR (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (r : DefRule) (hr : r ∈ Φ)
      (ss : List FOTerm) (hlen : ss.length = r.vars.length) : RuleApp
  | caseL (Φ : FOIDDef) (Γ Δ : Finset FOFormula) (P : PredSym) (hP : P ∈ Φ.defPreds)
      (vs : Fin P.arity → FOTerm) (ysOf : DefRule → List ObjSym)
      (hlen : ∀ r ∈ Φ, r.headPred = P → (ysOf r).length = r.vars.length)
      (hnodup : ∀ r ∈ Φ, r.headPred = P → (ysOf r).Nodup)
      (hfresh : ∀ r ∈ Φ, r.headPred = P → ∀ y ∈ ysOf r,
        y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
          (FOFormula.atom P vs).freeObjs) : RuleApp

/-- Underlying inference-rule tag of a concrete `RuleApp`. -/
@[expose] def RuleApp.rule : RuleApp → SCFORule
  | .ax .. => .ax | .wk .. => .wk | .subst .. => .subst | .cut .. => .cut
  | .negL .. => .negL | .negR .. => .negR | .disjL .. => .disjL | .disjR .. => .disjR
  | .conjL .. => .conjL | .conjR .. => .conjR | .impL .. => .impL | .impR .. => .impR
  | .allL .. => .allL | .allR .. => .allR | .exL .. => .exL | .exR .. => .exR
  | .eqL .. => .eqL | .eqR .. => .eqR | .defR .. => .defR | .caseL .. => .caseL

/-- Conclusion sequent of a concrete `RuleApp`. -/
@[expose] def RuleApp.conclusion : RuleApp → FOIDSequent
  | .ax Φ Γ Δ _ | .wk Φ Γ Δ _ _ _ _ | .cut Φ Γ Δ _ => ⟨Φ, Γ, Δ⟩
  | .subst Φ Γ Δ x t _ => ⟨Φ, substFinset Γ x t, substFinset Δ x t⟩
  | .negL Φ Γ Δ φ => ⟨Φ, insert (.neg φ) Γ, Δ⟩
  | .negR Φ Γ Δ φ => ⟨Φ, Γ, insert (.neg φ) Δ⟩
  | .disjL Φ Γ Δ φ ψ => ⟨Φ, insert (.disj φ ψ) Γ, Δ⟩
  | .disjR Φ Γ Δ φ ψ => ⟨Φ, Γ, insert (.disj φ ψ) Δ⟩
  | .conjL Φ Γ Δ φ ψ => ⟨Φ, insert (.conj φ ψ) Γ, Δ⟩
  | .conjR Φ Γ Δ φ ψ => ⟨Φ, Γ, insert (.conj φ ψ) Δ⟩
  | .impL Φ Γ Δ φ ψ => ⟨Φ, insert (.imp φ ψ) Γ, Δ⟩
  | .impR Φ Γ Δ φ ψ => ⟨Φ, Γ, insert (.imp φ ψ) Δ⟩
  | .allL Φ Γ Δ x φ _ => ⟨Φ, insert (.all x φ) Γ, Δ⟩
  | .allR Φ Γ Δ x _ φ _ => ⟨Φ, Γ, insert (.all x φ) Δ⟩
  | .exL Φ Γ Δ x _ φ _ => ⟨Φ, insert (.ex x φ) Γ, Δ⟩
  | .exR Φ Γ Δ x φ _ => ⟨Φ, Γ, insert (.ex x φ) Δ⟩
  | .eqL Φ Γ Δ x y t s _ _ =>
    ⟨Φ, insert (.eq t s) (substPairFinset Γ x t y s), substPairFinset Δ x t y s⟩
  | .eqR Φ Γ Δ t => ⟨Φ, Γ, insert (.eq t t) Δ⟩
  | .defR Φ Γ Δ r _ ss _ => ⟨Φ, Γ, insert (r.instHead ss) Δ⟩
  | .caseL Φ Γ Δ P _ vs _ _ _ _ => ⟨Φ, insert (.atom P vs) Γ, Δ⟩

/-- Finite set of active premise-branch tags of a concrete `RuleApp`. -/
@[expose] def RuleApp.premTags : RuleApp → Finset PremTag
  | .ax .. | .eqR .. => ∅
  | .wk .. | .subst .. | .negL .. | .negR .. | .disjR .. | .conjL .. | .impR ..
  | .allL .. | .allR .. | .exL .. | .exR .. | .eqL .. | .defR .. => {.unary}
  | .cut .. | .disjL .. | .conjR .. | .impL .. => {.left, .right}
  | .caseL Φ _ _ P .. => (Φ.filter fun r ↦ r.headPred = P).image PremTag.caseRule

/-- Premise sequent of `app` at premise-branch tag `tag` (`none` if `tag ∉ app.premTags`). -/
@[expose] def RuleApp.premSequent : RuleApp → PremTag → Option FOIDSequent
  | .wk Φ _ _ Γ' Δ' _ _, .unary => some ⟨Φ, Γ', Δ'⟩
  | .subst Φ Γ Δ _ _ _, .unary => some ⟨Φ, Γ, Δ⟩
  | .cut Φ Γ Δ φ, .left => some ⟨Φ, Γ, insert φ Δ⟩
  | .cut Φ Γ Δ φ, .right => some ⟨Φ, insert φ Γ, Δ⟩
  | .negL Φ Γ Δ φ, .unary => some ⟨Φ, Γ, insert φ Δ⟩
  | .negR Φ Γ Δ φ, .unary => some ⟨Φ, insert φ Γ, Δ⟩
  | .disjL Φ Γ Δ φ _, .left => some ⟨Φ, insert φ Γ, Δ⟩
  | .disjL Φ Γ Δ _ ψ, .right => some ⟨Φ, insert ψ Γ, Δ⟩
  | .disjR Φ Γ Δ φ ψ, .unary => some ⟨Φ, Γ, insert φ (insert ψ Δ)⟩
  | .conjL Φ Γ Δ φ ψ, .unary => some ⟨Φ, insert φ (insert ψ Γ), Δ⟩
  | .conjR Φ Γ Δ φ _, .left => some ⟨Φ, Γ, insert φ Δ⟩
  | .conjR Φ Γ Δ _ ψ, .right => some ⟨Φ, Γ, insert ψ Δ⟩
  | .impL Φ Γ Δ φ _, .left => some ⟨Φ, Γ, insert φ Δ⟩
  | .impL Φ Γ Δ _ ψ, .right => some ⟨Φ, insert ψ Γ, Δ⟩
  | .impR Φ Γ Δ φ ψ, .unary => some ⟨Φ, insert φ Γ, insert ψ Δ⟩
  | .allL Φ Γ Δ x φ t, .unary => some ⟨Φ, insert (φ.subst x t) Γ, Δ⟩
  | .allR Φ Γ Δ x y φ _, .unary => some ⟨Φ, Γ, insert (φ.subst x (FOTerm.var y)) Δ⟩
  | .exL Φ Γ Δ x y φ _, .unary => some ⟨Φ, insert (φ.subst x (FOTerm.var y)) Γ, Δ⟩
  | .exR Φ Γ Δ x φ t, .unary => some ⟨Φ, Γ, insert (φ.subst x t) Δ⟩
  | .eqL Φ Γ Δ x y t s _ _, .unary =>
    some ⟨Φ, substPairFinset Γ x s y t, substPairFinset Δ x s y t⟩
  | .defR Φ Γ Δ r _ ss _, .unary => some ⟨Φ, Γ, insert (r.instBody ss) Δ⟩
  | .caseL Φ Γ Δ P _ vs ysOf _ _ _, .caseRule r =>
    if hr : r ∈ Φ ∧ r.headPred = P then some (casePremise Φ Γ Δ vs r hr.2 (ysOf r)) else none
  | _, _ => none

@[simp] theorem RuleApp.premSequent_isSome_iff (app : RuleApp) (tag : PremTag) :
    (app.premSequent tag).isSome ↔ tag ∈ app.premTags := by
  cases app <;> cases tag <;> simp [RuleApp.premSequent, RuleApp.premTags]

/-- Every premise of any `RuleApp` has the same definition $\Phi$ as its conclusion. -/
theorem RuleApp.defn_eq_of_premSequent {app : RuleApp} {tag : PremTag} {S' : FOIDSequent}
    (h : app.premSequent tag = some S') : S'.defn = app.conclusion.defn := by
  cases app <;> cases tag <;> dsimp only [RuleApp.premSequent, RuleApp.conclusion] at h ⊢ <;>
    try cases h
  all_goals try rfl
  split_ifs at h with hr
  injection h with h
  subst h; rfl

/-- One-step trace relation across branch `tag` of `app` (`def:trace`, `infinite-proofs.tex`
lines 210–220). -/
@[expose] def RuleApp.stepTrace : RuleApp → PremTag → FOFormula → FOFormula → Prop
  | .wk _ Γ Δ Γ' Δ' _ _, .unary, τ, τ' =>
    τ ∈ Γ ∪ Δ ∧ τ' ∈ Γ' ∪ Δ' ∧ τ = τ'
  | .subst _ Γ Δ x t _, .unary, τ, τ' =>
    τ' ∈ Γ ∪ Δ ∧ τ = τ'.subst x t
  | .cut _ Γ Δ _, .left, τ, τ' =>
    τ ∈ Γ ∪ Δ ∧ τ = τ'
  | .cut _ Γ Δ _, .right, τ, τ' =>
    τ ∈ Γ ∪ Δ ∧ τ = τ'
  | .negL _ Γ Δ φ, .unary, τ, τ' =>
    τ ∈ insert (.neg φ) Γ ∪ Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .neg φ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .negR _ Γ Δ φ, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (.neg φ) Δ ∧ τ' ∈ insert φ Γ ∪ Δ ∧
      ((τ = .neg φ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .disjL _ Γ Δ φ ψ, .left, τ, τ' =>
    τ ∈ insert (.disj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert φ Γ ∪ Δ ∧
      ((τ = .disj φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .disjL _ Γ Δ φ ψ, .right, τ, τ' =>
    τ ∈ insert (.disj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert ψ Γ ∪ Δ ∧
      ((τ = .disj φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .disjR _ Γ Δ φ ψ, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (.disj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert φ (insert ψ Δ) ∧
      ((τ = .disj φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .conjL _ Γ Δ φ ψ, .unary, τ, τ' =>
    τ ∈ insert (.conj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert φ (insert ψ Γ) ∪ Δ ∧
      ((τ = .conj φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .conjR _ Γ Δ φ ψ, .left, τ, τ' =>
    τ ∈ Γ ∪ insert (.conj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .conj φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .conjR _ Γ Δ φ ψ, .right, τ, τ' =>
    τ ∈ Γ ∪ insert (.conj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert ψ Δ ∧
      ((τ = .conj φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .impL _ Γ Δ φ ψ, .left, τ, τ' =>
    τ ∈ insert (.imp φ ψ) Γ ∪ Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .imp φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .impL _ Γ Δ φ ψ, .right, τ, τ' =>
    τ ∈ insert (.imp φ ψ) Γ ∪ Δ ∧ τ' ∈ insert ψ Γ ∪ Δ ∧
      ((τ = .imp φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .impR _ Γ Δ φ ψ, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (.imp φ ψ) Δ ∧ τ' ∈ insert φ Γ ∪ insert ψ Δ ∧
      ((τ = .imp φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .allL _ Γ Δ x φ t, .unary, τ, τ' =>
    τ ∈ insert (.all x φ) Γ ∪ Δ ∧ τ' ∈ insert (φ.subst x t) Γ ∪ Δ ∧
      ((τ = .all x φ ∧ τ' = φ.subst x t) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .allR _ Γ Δ x y φ _, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (.all x φ) Δ ∧ τ' ∈ Γ ∪ insert (φ.subst x (FOTerm.var y)) Δ ∧
      ((τ = .all x φ ∧ τ' = φ.subst x (FOTerm.var y)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .exL _ Γ Δ x y φ _, .unary, τ, τ' =>
    τ ∈ insert (.ex x φ) Γ ∪ Δ ∧ τ' ∈ insert (φ.subst x (FOTerm.var y)) Γ ∪ Δ ∧
      ((τ = .ex x φ ∧ τ' = φ.subst x (FOTerm.var y)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .exR _ Γ Δ x φ t, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (.ex x φ) Δ ∧ τ' ∈ Γ ∪ insert (φ.subst x t) Δ ∧
      ((τ = .ex x φ ∧ τ' = φ.subst x t) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .eqL _ Γ Δ x y t s _ _, .unary, τ, τ' =>
    τ ∈ insert (.eq t s) (substPairFinset Γ x t y s) ∪ substPairFinset Δ x t y s ∧
      τ' ∈ substPairFinset Γ x s y t ∪ substPairFinset Δ x s y t ∧
      ∃ (φ : FOFormula) (u v : ObjSym), τ = φ.substPair u t v s ∧ τ' = φ.substPair u s v t
  | .defR _ Γ Δ r _ ss _, .unary, τ, τ' =>
    τ ∈ Γ ∪ insert (r.instHead ss) Δ ∧ τ' ∈ Γ ∪ insert (r.instBody ss) Δ ∧
      ((τ = r.instHead ss ∧ τ' = r.instBody ss) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | .caseL Φ Γ Δ P _ vs ysOf _ _ _, .caseRule r, τ, τ' =>
    ∃ hr : r ∈ Φ ∧ r.headPred = P,
      let S' := casePremise Φ Γ Δ vs r hr.2 (ysOf r)
      τ ∈ insert (.atom P vs) Γ ∪ Δ ∧ τ' ∈ S'.lhs ∪ S'.rhs ∧
        ((τ = .atom P vs ∧
          (τ' = r.instBody ((ysOf r).map FOTerm.var) ∨
            τ' ∈ caseAuxEqs vs r hr.2 (ysOf r))) ∨
         (τ ∈ Γ ∪ Δ ∧ τ' = τ))
  | _, _, _, _ => False

/-- One-step progressing trace relation across branch `tag` of `app` (`def:trace`,
`infinite-proofs.tex` lines 217–218). -/
@[expose] def RuleApp.stepProgress : RuleApp → PremTag → FOFormula → FOFormula → Prop
  | .caseL Φ _ _ P _ vs ysOf _ _ _, .caseRule r, τ, τ' =>
    ∃ hr : r ∈ Φ ∧ r.headPred = P, τ = .atom P vs ∧
      (τ' = r.instBody ((ysOf r).map FOTerm.var) ∨ τ' ∈ caseAuxEqs vs r hr.2 (ysOf r))
  | _, _, _, _ => False

/-- Every progressing one-step transition is a valid one-step trace transition. -/
theorem RuleApp.stepProgress_imp_stepTrace {app : RuleApp} {tag : PremTag} {τ τ' : FOFormula}
    (h : app.stepProgress tag τ τ') : app.stepTrace tag τ τ' := by
  match app, tag with
  | .caseL Φ Γ Δ P hP vs ysOf hlen hnodup hfresh, .caseRule r =>
    rcases h with ⟨hr, rfl, haux⟩
    refine ⟨hr, Finset.mem_union_left _ (Finset.mem_insert_self _ _), ?_, Or.inl ⟨rfl, haux⟩⟩
    rcases haux with rfl | hmem
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))

/-- Every valid one-step trace transition lies inside the conclusion and target premise sequents. -/
theorem RuleApp.stepTrace_mem {app : RuleApp} {tag : PremTag} {τ τ' : FOFormula}
    (h : app.stepTrace tag τ τ') :
    τ ∈ app.conclusion.lhs ∪ app.conclusion.rhs ∧
      ∃ S' : FOIDSequent, app.premSequent tag = some S' ∧ τ' ∈ S'.lhs ∪ S'.rhs := by
  match app, tag with
  | .wk .., .unary | .negL .., .unary | .negR .., .unary
  | .disjL .., .left | .disjL .., .right | .disjR .., .unary
  | .conjL .., .unary | .conjR .., .left | .conjR .., .right
  | .impL .., .left | .impL .., .right | .impR .., .unary
  | .allL .., .unary | .allR .., .unary | .exL .., .unary | .exR .., .unary
  | .eqL .., .unary | .defR .., .unary =>
    exact ⟨h.1, _, rfl, h.2.1⟩
  | .subst _ _ _ _ _ _, .unary =>
    rcases h with ⟨hmem, rfl⟩
    refine ⟨?_, _, rfl, hmem⟩
    rcases Finset.mem_union.mp hmem with hΓ | hΔ
    · exact Finset.mem_union_left _ (mem_substFinset.mpr ⟨_, hΓ, rfl⟩)
    · exact Finset.mem_union_right _ (mem_substFinset.mpr ⟨_, hΔ, rfl⟩)
  | .cut _ _ _ _, .left =>
    rcases h with ⟨hmem, rfl⟩
    refine ⟨hmem, _, rfl, ?_⟩
    rcases Finset.mem_union.mp hmem with hΓ | hΔ
    · exact Finset.mem_union_left _ hΓ
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hΔ)
  | .cut _ _ _ _, .right =>
    rcases h with ⟨hmem, rfl⟩
    refine ⟨hmem, _, rfl, ?_⟩
    rcases Finset.mem_union.mp hmem with hΓ | hΔ
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hΓ)
    · exact Finset.mem_union_right _ hΔ
  | .caseL .., .caseRule _ =>
    rcases h with ⟨hr, hτ, hτ', _⟩
    exact ⟨hτ, _, dite_eq_left hr, hτ'⟩

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivation $\mathcal{D}$ with premise-indexed edges
and concrete node rule applications (`def:inf-derivation`, `infinite-proofs.tex` line 187). -/
structure InfDerivation (Node : Type*) where
  /-- Premise-indexed directed edge function: `edgeTag n m = some tag` means `m` is a child of `n`
  for premise branch `tag`. -/
  edgeTag : Node → Node → Option PremTag
  /-- Root node $r \in N$. -/
  root : Node
  /-- Sequent labeling function $\lambda : N \to \mathsf{Seqs}$. -/
  label : Node → FOIDSequent
  /-- Partial rule-application function assigning a concrete `RuleApp` to each non-bud node. -/
  ruleApp : Node → Option RuleApp
  /-- Every non-bud node $n$ with `ruleApp n = some app` has conclusion `label n`, sound tagged
  outgoing edges, and at least one outgoing edge for each premise branch of `app`. -/
  valid_step : ∀ n app, ruleApp n = some app →
    app.conclusion = label n ∧
    (∀ m tag, edgeTag n m = some tag → app.premSequent tag = some (label m)) ∧
    (∀ tag S', app.premSequent tag = some S' → ∃ m, edgeTag n m = some tag)
  /-- Every node $n$ where `ruleApp n = none` has no children (it is a bud). -/
  bud_no_child : ∀ n, ruleApp n = none → ∀ m, edgeTag n m = none

/-- Directed edge relation $E \subseteq N \times N$ of an `InfDerivation`. -/
@[expose] def InfDerivation.edge {Node : Type*} (D : InfDerivation Node) (n m : Node) : Prop :=
  (D.edgeTag n m).isSome

/-- Partial rule-tag function $\rho : N \rightharpoonup \mathrm{Rules}$ of an `InfDerivation`. -/
@[expose] def InfDerivation.rule {Node : Type*} (D : InfDerivation Node) (n : Node) : Option
    SCFORule :=
  (D.ruleApp n).map RuleApp.rule

@[simp] theorem InfDerivation.rule_eq_none_iff {Node : Type*} (D : InfDerivation Node) (n : Node) :
    D.rule n = none ↔ D.ruleApp n = none :=
  Option.map_eq_none_iff (x := D.ruleApp n)

/-- A bud node in `D` has no outgoing edges. -/
theorem InfDerivation.bud_not_edge {Node : Type*} (D : InfDerivation Node) {n : Node}
    (h : D.rule n = none) (m : Node) : ¬ D.edge n m := by
  rw [InfDerivation.edge, D.bud_no_child n (D.rule_eq_none_iff n |>.mp h) m]; simp

/-- Every directed edge in an `InfDerivation` preserves the sequent definition $\Phi$. -/
theorem InfDerivation.defn_eq_of_edge {Node : Type*} (D : InfDerivation Node) {n m : Node}
    (h : D.edge n m) : (D.label m).defn = (D.label n).defn := by
  obtain ⟨tag, htag⟩ := Option.isSome_iff_exists.mp h
  cases happ : D.ruleApp n with
  | none => rw [D.bud_no_child n happ m] at htag; cases htag
  | some app =>
    obtain ⟨hconc, hprem, _⟩ := D.valid_step n app happ
    exact (app.defn_eq_of_premSequent (hprem m tag htag)).trans (congrArg FOIDSequent.defn hconc)

/-- A node $n$ in an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivation is a bud if $\rho(n)$ is
undefined (`def:inf-derivation`). -/
@[expose] def InfDerivation.IsBud {Node : Type*} (D : InfDerivation Node) (n : Node) : Prop :=
  D.rule n = none

@[simp] theorem InfDerivation.isBud_iff {Node : Type*} (D : InfDerivation Node) (n : Node) :
    D.IsBud n ↔ D.rule n = none := by rfl

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof is a derivation with no buds
(`def:inf-derivation`, `infinite-proofs.tex` line 198). -/
@[expose] def InfDerivation.IsPreProof {Node : Type*} (D : InfDerivation Node) : Prop :=
  ∀ n : Node, D.rule n ≠ none

/-- An infinite path $\pi = (n_i)_{i \in \mathbb{N}}$ in a derivation $\mathcal{D}$. -/
@[expose] def InfDerivation.IsInfPath {Node : Type*} (D : InfDerivation Node)
    (π : ℕ → Node) : Prop :=
  ∀ i : ℕ, D.edge (π i) (π (i + 1))

/-- An infinite branch in $\mathcal{D}$ is an infinite path starting at the root $r$
(`def:trace`, `infinite-proofs.tex` line 222). -/
@[expose] def InfDerivation.IsInfBranch {Node : Type*} (D : InfDerivation Node)
    (π : ℕ → Node) : Prop :=
  π 0 = D.root ∧ D.IsInfPath π

/-- One-step trace relation along directed edge $(n, m)$ in $\mathcal{D}$. -/
@[expose] def InfDerivation.IsEdgeTrace {Node : Type*} (D : InfDerivation Node)
    (n m : Node) (τ τ' : FOFormula) : Prop :=
  ∃ (app : RuleApp) (tag : PremTag),
    D.ruleApp n = some app ∧ D.edgeTag n m = some tag ∧ app.stepTrace tag τ τ'

/-- One-step progressing trace relation along directed edge $(n, m)$ in $\mathcal{D}$. -/
@[expose] def InfDerivation.IsEdgeProgress {Node : Type*} (D : InfDerivation Node)
    (n m : Node) (τ τ' : FOFormula) : Prop :=
  ∃ (app : RuleApp) (tag : PremTag),
    D.ruleApp n = some app ∧ D.edgeTag n m = some tag ∧ app.stepProgress tag τ τ'

/-- Every progressing edge step is a valid edge trace step. -/
theorem InfDerivation.IsEdgeProgress.isEdgeTrace {Node : Type*} {D : InfDerivation Node}
    {n m : Node} {τ τ' : FOFormula} (h : D.IsEdgeProgress n m τ τ') :
    D.IsEdgeTrace n m τ τ' := by
  rcases h with ⟨app, tag, happ, htag, hpr⟩
  exact ⟨app, tag, happ, htag, RuleApp.stepProgress_imp_stepTrace hpr⟩

/-- A sequence of formulas $(\tau_i)_{i \in \mathbb{N}}$ is a trace along an infinite path $\pi$
in $\mathcal{D}$ (`def:trace`, `infinite-proofs.tex` line 207). -/
@[expose] def InfDerivation.IsTraceAlong {Node : Type*} (D : InfDerivation Node)
    (π : ℕ → Node) (τ : ℕ → FOFormula) : Prop :=
  ∀ i : ℕ, D.IsEdgeTrace (π i) (π (i + 1)) (τ i) (τ (i + 1))

/-- Index $i \in \mathbb{N}$ is a progression point of a trace $\tau$ along path $\pi$
(`def:trace`, `infinite-proofs.tex` line 218). -/
@[expose] def InfDerivation.IsProgressionPoint {Node : Type*} (D : InfDerivation Node)
    (π : ℕ → Node) (τ : ℕ → FOFormula) (i : ℕ) : Prop :=
  D.IsEdgeProgress (π i) (π (i + 1)) (τ i) (τ (i + 1))

/-- A trace $\tau$ along $\pi$ is infinitely progressing if for every $k \in \mathbb{N}$ there
exists $i \ge k$ that is a progression point (`def:trace`, `infinite-proofs.tex` line 224). -/
@[expose] def InfDerivation.IsInfinitelyProgressingTrace {Node : Type*} (D : InfDerivation Node)
    (π : ℕ → Node) (τ : ℕ → FOFormula) : Prop :=
  D.IsTraceAlong π τ ∧ ∀ k : ℕ, ∃ i ≥ k, D.IsProgressionPoint π τ i

/-- A derivation $\mathcal{D}$ satisfies the trace condition if for every infinite branch $\pi$ in
$\mathcal{D}$, there exists an infinitely progressing trace along some tail of $\pi$
(`def:trace`, `infinite-proofs.tex` line 223). -/
@[expose] def InfDerivation.HasTraceCondition {Node : Type*} (D : InfDerivation Node) : Prop :=
  ∀ π : ℕ → Node, D.IsInfBranch π →
    ∃ (k : ℕ) (τ : ℕ → FOFormula),
      D.IsInfinitelyProgressingTrace (fun i ↦ π (k + i)) τ

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of $\mathcal{S}$ is an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof with root label $\mathcal{S}$ that satisfies the
trace condition (`def:trace`, `infinite-proofs.tex` line 225). -/
@[expose] def InfDerivation.IsInfProofOf {Node : Type*} (D : InfDerivation Node) (S : FOIDSequent) :
    Prop :=
  D.label D.root = S ∧ D.IsPreProof ∧ D.HasTraceCondition

/-- A sequent $\mathcal{S}$ is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ (an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-theorem) if there exists an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of $\mathcal{S}$ (`def:trace`, `infinite-proofs.tex`
line 226). -/
@[expose] def FOIDSequent.IsInfProvable (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S

@[simp] theorem FOIDSequent.isInfProvable_iff (S : FOIDSequent) :
    S.IsInfProvable ↔ ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S := by rfl

/-- A derivation $\mathcal{D}$ is cut-free if no node applies the `(cut)` rule
(`cut-elimination.tex` line 21). -/
@[expose] def InfDerivation.IsCutFree {Node : Type*} (D : InfDerivation Node) : Prop :=
  ∀ n : Node, D.rule n ≠ some .cut

/-- A sequent $\mathcal{S}$ is cut-free provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ if there
exists a cut-free $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of $\mathcal{S}$
(`cut-elimination.tex` line 23). -/
@[expose] def FOIDSequent.IsCutFreeInfProvable (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S ∧ D.IsCutFree

@[simp] theorem FOIDSequent.isCutFreeInfProvable_iff (S : FOIDSequent) :
    S.IsCutFreeInfProvable ↔
      ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S ∧ D.IsCutFree := by rfl

/-- Universal closure $\forall y_1 : \dots \forall y_k : \varphi$ over a list of object symbols. -/
@[expose] def FOFormula.allList : List ObjSym → FOFormula → FOFormula
  | [], φ => φ
  | y :: ys, φ => .all y (FOFormula.allList ys φ)

@[simp] theorem FOFormula.allList_nil (φ : FOFormula) : FOFormula.allList [] φ = φ := rfl

@[simp] theorem FOFormula.allList_cons (y : ObjSym) (ys : List ObjSym) (φ : FOFormula) :
    FOFormula.allList (y :: ys) φ = .all y (FOFormula.allList ys φ) := rfl

/-- An elementary cut formula for a definition $\Phi$ is a formula of the form
$\forall \bar{y} : Q(\bar{y}) \lor \lnot Q(\bar{y})$ where $Q$ appears negatively in the body of
a rule of $\Phi$ (`cut-elimination.tex` line 45). -/
@[expose] def FOIDDef.IsElementaryCutFormula (Φ : FOIDDef) (φ : FOFormula) : Prop :=
  ∃ Q ∈ Φ.negBodyPreds, ∃ ys : Fin Q.arity → ObjSym, Function.Injective ys ∧
    let atomQ := FOFormula.atom Q fun i ↦ FOTerm.var (ys i)
    φ = FOFormula.allList (List.ofFn ys) (.disj atomQ (.neg atomQ))

/-- A derivation $\mathcal{D}$ is an elementary-cut (EC) derivation for $\Phi$ if every `(cut)`
application uses an elementary cut formula of $\Phi$ (`cut-elimination.tex` line 45). -/
@[expose] def InfDerivation.IsECDerivation {Node : Type*} (D : InfDerivation Node) (Φ : FOIDDef) :
    Prop :=
  ∀ (n : Node) (Φ' : FOIDDef) (Γ Δ : Finset FOFormula) (φ : FOFormula),
    D.ruleApp n = some (.cut Φ' Γ Δ φ) → Φ.IsElementaryCutFormula φ

/-- Every cut-free derivation is vacuously an elementary-cut derivation. -/
theorem InfDerivation.IsCutFree.isECDerivation {Node : Type*} {D : InfDerivation Node}
    (hcf : D.IsCutFree) (Φ : FOIDDef) : D.IsECDerivation Φ := by
  intro n Φ' Γ Δ φ happ
  exact False.elim (hcf n (by simp [InfDerivation.rule, happ, RuleApp.rule]))

/-- An $\mathrm{FO(ID)}$-sequent $\mathcal{S}$ is EC-provable in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ if it admits an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof
in which every cut formula is an elementary cut formula of $\mathcal{S}.\mathrm{defn}$
(`cut-elimination.tex` line 45). -/
@[expose] def FOIDSequent.IsECInfProvable (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S ∧ D.IsECDerivation S.defn

@[simp] theorem FOIDSequent.isECInfProvable_iff (S : FOIDSequent) :
    S.IsECInfProvable ↔
      ∃ (Node : Type) (D : InfDerivation Node), D.IsInfProofOf S ∧ D.IsECDerivation S.defn :=
  by rfl

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proof
$\mathcal{P} = (\mathcal{D}, \mathcal{R})$ consists of a finite rooted tree derivation
$\mathcal{D}$ together with a repeat function $\mathcal{R}$ mapping each bud $b$ of $\mathcal{D}$
to a non-bud companion $\mathcal{R}(b)$ with the same sequent label (`cyclic-proofs.tex` line 7). -/
structure CycPreProof (Node : Type*) [Fintype Node] [DecidableEq Node] where
  /-- The underlying finite derivation $\mathcal{D}$. -/
  deriv : InfDerivation Node
  /-- Finite tree depth certifying that internal edges of $\mathcal{D}$ form a rooted tree. -/
  depth : Node → ℕ
  /-- The root has depth $0$. -/
  depth_root : depth deriv.root = 0
  /-- Every edge in $\mathcal{D}$ increases depth by $1$. -/
  depth_edge : ∀ {n m : Node}, deriv.edge n m → depth m = depth n + 1
  /-- Every non-root node has a unique parent in $\mathcal{D}$. -/
  unique_parent : ∀ n : Node, n ≠ deriv.root → ∃! p : Node, deriv.edge p n
  /-- Repeat function $\mathcal{R}$ mapping buds to companion nodes. -/
  repeatFun : Node → Node
  /-- For every bud $b$, $\mathcal{R}(b)$ is a non-bud node. -/
  repeat_not_bud : ∀ b : Node, deriv.IsBud b → ¬ deriv.IsBud (repeatFun b)
  /-- For every bud $b$, $\mathcal{R}(b)$ is a companion of $b$, i.e.
  $\lambda(\mathcal{R}(b)) = \lambda(b)$. -/
  repeat_companion : ∀ b : Node, deriv.IsBud b → deriv.label (repeatFun b) = deriv.label b

/-- The graph $\mathcal{G}_{\mathcal{P}}$ of an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proof $\mathcal{P}$, obtained by redirecting
outgoing transitions from every bud $b$ to its companion $\mathcal{R}(b)$
(`cyclic-proofs.tex` line 13). -/
@[expose] def CycPreProof.toGraph {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : InfDerivation Node where
  edgeTag n m :=
    let src := if P.deriv.ruleApp n = none then P.repeatFun n else n
    P.deriv.edgeTag src m
  root := P.deriv.root
  label := P.deriv.label
  ruleApp n :=
    if P.deriv.ruleApp n = none then P.deriv.ruleApp (P.repeatFun n) else P.deriv.ruleApp n
  valid_step n app happ := by
    by_cases hbud : P.deriv.ruleApp n = none
    · simp only [hbud, ↓reduceIte] at happ ⊢
      have hbud' : P.deriv.IsBud n := P.deriv.rule_eq_none_iff n |>.mpr hbud
      obtain ⟨hc, hp, hex⟩ := P.deriv.valid_step (P.repeatFun n) app happ
      exact ⟨hc.trans (P.repeat_companion n hbud'), hp, hex⟩
    · simp only [hbud, ↓reduceIte] at happ ⊢
      exact P.deriv.valid_step n app happ
  bud_no_child n hnone := by
    by_cases hbud : P.deriv.ruleApp n = none
    · simp only [hbud, ↓reduceIte] at hnone
      have hbud' : P.deriv.IsBud n := P.deriv.rule_eq_none_iff n |>.mpr hbud
      exact False.elim (P.repeat_not_bud n hbud' (P.deriv.rule_eq_none_iff _ |>.mpr hnone))
    · simp only [hbud, ↓reduceIte] at hnone

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of $\mathcal{S}$ is an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proof of $\mathcal{S}$ whose graph
$\mathcal{G}_{\mathcal{P}}$ satisfies the trace condition (`cyclic-proofs.tex` line 14). -/
@[expose] def CycPreProof.IsCycProofOf {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (S : FOIDSequent) : Prop :=
  P.deriv.label P.deriv.root = S ∧ P.toGraph.HasTraceCondition

/-- A sequent $\mathcal{S}$ is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ (an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-theorem) if there exists an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of $\mathcal{S}$
(`cyclic-proofs.tex` line 15). -/
@[expose] def FOIDSequent.IsCycProvable (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (_ : Fintype Node) (_ : DecidableEq Node) (P : CycPreProof Node),
    P.IsCycProofOf S

@[simp] theorem FOIDSequent.isCycProvable_iff (S : FOIDSequent) :
    S.IsCycProvable ↔
      ∃ (Node : Type) (_ : Fintype Node) (_ : DecidableEq Node) (P : CycPreProof Node),
        P.IsCycProofOf S := by rfl

/-! ### Section 5 & Appendix B: Generic Infinitary Calculus, Cycle Normalization, and Manifolds -/

/-- A generic logic $\mathcal{L} = (\mathrm{Seqs}, \mathbb{I}, \models, \mathrm{Rules})$ for
Brotherston's generic infinitary calculus $\mathrm{SC}^\infty$ (`app-generic-calculuc.tex`
lines 8–22). -/
structure GenericLogic where
  /-- Type $\mathrm{Seqs}$ of sequents in $\mathcal{L}$. -/
  Seqs : Type
  /-- Type $\mathbb{I}$ of interpretations in $\mathcal{L}$. -/
  Interp : Type 1
  /-- Satisfaction relation $I \models S$ between interpretations and sequents. -/
  modelsSet : Set (Interp × Seqs)
  /-- Type $\mathrm{Rules}$ of inference rule labels in $\mathrm{SC}^\infty$. -/
  Rules : Type

/-- Satisfaction relation $I \models S$ in a generic logic $\mathcal{L}$. -/
@[expose] def GenericLogic.models (L : GenericLogic) (I : L.Interp) (S : L.Seqs) : Prop :=
  (I, S) ∈ L.modelsSet

/-- An $\mathrm{SC}^\infty$-pre-proof $\mathcal{D} = (N, E, r, \lambda, \rho)$ in a generic logic
$\mathcal{L}$ (`def:generalized-trace`, `app-generic-calculuc.tex` line 27). -/
structure GenPreProof (L : GenericLogic) (Node : Type*) where
  /-- Directed edge relation $E \subseteq N \times N$. -/
  edgeSet : Set (Node × Node)
  /-- Root node $r \in N$. -/
  root : Node
  /-- Sequent labeling function $\lambda : N \to \mathrm{Seqs}$. -/
  label : Node → L.Seqs
  /-- Rule labeling function $\rho : N \to \mathrm{Rules}$ (total on pre-proofs). -/
  rule : Node → L.Rules

/-- Directed edge relation in a generic pre-proof $\mathcal{D}$. -/
@[expose] def GenPreProof.edge {L : GenericLogic} {Node : Type*} (D : GenPreProof L Node)
    (u v : Node) : Prop :=
  (u, v) ∈ D.edgeSet

/-- Infinite branch in a generic pre-proof $\mathcal{D}$. -/
@[expose] def GenPreProof.IsInfBranch {L : GenericLogic} {Node : Type*}
    (D : GenPreProof L Node) (π : ℕ → Node) : Prop :=
  π 0 = D.root ∧ ∀ i : ℕ, D.edge (π i) (π (i + 1))

/-- Trace value relation $\mathrm{TVal}$, trace pair function $\mathrm{TPair}$, and associated
ordinal trace function $\sigma$ for a generic calculus $\mathrm{SC}^\infty$ over a class of
admissible pre-proofs `IsAdmissible` (`def:generalized-trace`, `app-generic-calculuc.tex`
line 24). -/
structure GenTraceCriteria (L : GenericLogic)
    (IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop) where
  /-- Set $\mathcal{T}$ of trace values. -/
  TSet : Type
  /-- Trace value relation $\mathrm{TVal} \subseteq \mathcal{T} \times \mathrm{Seqs}$. -/
  tvalSet : Set (TSet × L.Seqs)
  /-- For every sequent $S \in \mathrm{Seqs}$, only finitely many $\tau \in \mathcal{T}$ satisfy
  $(\tau, S) \in \mathrm{TVal}$. -/
  tval_finite : ∀ S : L.Seqs, { τ : TSet | (τ, S) ∈ tvalSet }.Finite
  /-- Trace pair function $\mathrm{TPair} : \mathcal{T} \times \mathcal{T} \to
  (\mathrm{Seqs} \times \mathrm{Rules} \times \mathrm{Seqs} \to \mathrm{Fin}\ 3)$. -/
  tpair : TSet → TSet → L.Seqs → L.Rules → L.Seqs → Fin 3
  /-- If $(\tau, S) \notin \mathrm{TVal}$ or $(\tau', S') \notin \mathrm{TVal}$, then
  $\mathrm{TPair}(\tau, \tau')(S, R, S') = 0$. -/
  tpair_zero_of_not_tval : ∀ (τ τ' : TSet) (S : L.Seqs) (R : L.Rules) (S' : L.Seqs),
    ((τ, S) ∉ tvalSet ∨ (τ', S') ∉ tvalSet) → tpair τ τ' S R S' = 0
  /-- Associated ordinal trace function
  $\sigma : \mathcal{T} \times \mathbb{I} \to \mathrm{Ord}$. -/
  otf : TSet → L.Interp → Ordinal.{0}
  /-- Local countermodel step and ordinal descent condition (`def:generalized-trace`,
  items 1–2). -/
  step_descent : ∀ {Node : Type} (D : GenPreProof L Node), IsAdmissible D →
    ∀ (I : L.Interp) (n : Node), ¬ L.models I (D.label n) →
      ∃ (n' : Node) (I' : L.Interp), D.edge n n' ∧ ¬ L.models I' (D.label n') ∧
        ∀ τ τ' : TSet,
          (tpair τ τ' (D.label n) (D.rule n) (D.label n') = 1 → otf τ' I' ≤ otf τ I) ∧
          (tpair τ τ' (D.label n) (D.rule n) (D.label n') = 2 → otf τ' I' < otf τ I)

/-- Trace value relation $(\tau, S) \in \mathrm{TVal}$ in a trace criteria structure. -/
@[expose] def GenTraceCriteria.tval {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) (τ : C.TSet) (S : L.Seqs) : Prop :=
  (τ, S) ∈ C.tvalSet

/-- A pair $(\tau, \tau')$ is a valid trace pair on $(n, n')$ if
$\mathrm{TPair}(\tau, \tau')(\lambda(n), \rho(n), \lambda(n')) \ne 0$ (`def:generalized-trace`). -/
@[expose] def GenTraceCriteria.IsTracePair {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node)
    (n n' : Node) (τ τ' : C.TSet) : Prop :=
  C.tpair τ τ' (D.label n) (D.rule n) (D.label n') ≠ 0

/-- A pair $(\tau, \tau')$ is a progressing trace pair on $(n, n')$ if
$\mathrm{TPair}(\tau, \tau')(\lambda(n), \rho(n), \lambda(n')) = 2$ (`def:generalized-trace`). -/
@[expose] def GenTraceCriteria.IsProgressingTracePair {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node)
    (n n' : Node) (τ τ' : C.TSet) : Prop :=
  C.tpair τ τ' (D.label n) (D.rule n) (D.label n') = 2

/-- A sequence $(\tau_i)_{i \in \mathbb{N}}$ is a generalized trace along a path
$(n_i)_{i \in \mathbb{N}}$ if every consecutive pair is a valid trace pair
(`def:generalized-trace`). -/
@[expose] def GenTraceCriteria.IsGenTrace {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node)
    (π : ℕ → Node) (τ : ℕ → C.TSet) : Prop :=
  ∀ i : ℕ, C.IsTracePair D (π i) (π (i + 1)) (τ i) (τ (i + 1))

/-- A generalized trace $(\tau_i)_{i \in \mathbb{N}}$ along $\pi$ is infinitely progressing if it
has infinitely many progressing trace pairs (`def:generalized-trace`). -/
@[expose] def GenTraceCriteria.IsInfinitelyProgressingGenTrace {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node)
    (π : ℕ → Node) (τ : ℕ → C.TSet) : Prop :=
  C.IsGenTrace D π τ ∧
    ∀ k : ℕ, ∃ i ≥ k, C.IsProgressingTracePair D (π i) (π (i + 1)) (τ i) (τ (i + 1))

/-- A pre-proof $\mathcal{D}$ satisfies the generalized trace condition w.r.t. $\mathcal{C}$ if
every infinite branch has an infinitely progressing generalized trace along some tail
(`def:generalized-trace`). -/
@[expose] def GenTraceCriteria.HasGenTraceCondition {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node) : Prop :=
  ∀ π : ℕ → Node, D.IsInfBranch π →
    ∃ (k : ℕ) (τ : ℕ → C.TSet),
      C.IsInfinitelyProgressingGenTrace D (fun i ↦ π (k + i)) τ

@[simp] theorem GenTraceCriteria.hasGenTraceCondition_iff {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type*} (D : GenPreProof L Node) :
    C.HasGenTraceCondition D ↔
      ∀ π : ℕ → Node, D.IsInfBranch π →
        ∃ (k : ℕ) (τ : ℕ → C.TSet),
          C.IsInfinitelyProgressingGenTrace D (fun i ↦ π (k + i)) τ := by rfl

/-- Ancestor relation in an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivation: `m` is an ancestor
of `n` if there is a directed path of edges in $\mathcal{D}$ from `m` to `n`. -/
@[expose] def InfDerivation.IsAncestor {Node : Type*} (D : InfDerivation Node)
    (m n : Node) : Prop :=
  Relation.ReflTransGen D.edge m n

/-- Strict ancestor relation: there is a non-empty directed path in $\mathcal{D}$ from `m` to
`n`. -/
@[expose] def InfDerivation.IsProperAncestor {Node : Type*} (D : InfDerivation Node) (m n : Node) :
    Prop :=
  Relation.TransGen D.edge m n

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proof $(\mathcal{D}, \mathcal{R})$ is
in cycle normal form if for every bud $n$ in $\mathcal{D}$, $\mathcal{R}(n)$ is a proper ancestor
of $n$ in $\mathcal{D}$ (`app-generic-calculuc.tex` line 295). -/
@[expose] def CycPreProof.IsInCycleNormalForm {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) : Prop :=
  ∀ b : Node, P.deriv.IsBud b → P.deriv.IsProperAncestor (P.repeatFun b) b

@[simp] theorem CycPreProof.isInCycleNormalForm_iff {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) :
    P.IsInCycleNormalForm ↔
      ∀ b : Node, P.deriv.IsBud b → P.deriv.IsProperAncestor (P.repeatFun b) b := by rfl

/-- A derivation homomorphism from $\mathcal{D}_1$ to $\mathcal{D}_2$ is a function $f : N_1 \to
N_2$ preserving roots, premise-tagged edges, sequent labels, and partial rule applications
(`app-generic-calculuc.tex` line 301). -/
structure DerivationHom {Node₁ Node₂ : Type*}
    (D₁ : InfDerivation Node₁) (D₂ : InfDerivation Node₂) where
  /-- Underlying node map $f : N_1 \to N_2$. -/
  toFun : Node₁ → Node₂
  /-- Root preservation $f(r_1) = r_2$. -/
  map_root : toFun D₁.root = D₂.root
  /-- Premise-tagged edge preservation: `edgeTag₁ n m = edgeTag₂ (f n) (f m)`. -/
  map_edgeTag : ∀ n m : Node₁, D₁.edgeTag n m = D₂.edgeTag (toFun n) (toFun m)
  /-- Sequent label preservation: $\lambda_1(n) = \lambda_2(f(n))$. -/
  map_label : ∀ n : Node₁, D₁.label n = D₂.label (toFun n)
  /-- Rule application preservation: `ruleApp₁ n = ruleApp₂ (f n)`. -/
  map_ruleApp : ∀ n : Node₁, D₁.ruleApp n = D₂.ruleApp (toFun n)

/-- Every `DerivationHom` preserves and reflects untagged edges. -/
theorem DerivationHom.map_edge_iff {Node₁ Node₂ : Type*}
    {D₁ : InfDerivation Node₁} {D₂ : InfDerivation Node₂}
    (f : DerivationHom D₁ D₂) (n m : Node₁) :
    D₁.edge n m ↔ D₂.edge (f.toFun n) (f.toFun m) := by
  simp only [InfDerivation.edge, f.map_edgeTag]

/-- Every `DerivationHom` preserves rule tags. -/
theorem DerivationHom.map_rule {Node₁ Node₂ : Type*}
    {D₁ : InfDerivation Node₁} {D₂ : InfDerivation Node₂}
    (f : DerivationHom D₁ D₂) (n : Node₁) :
    D₁.rule n = D₂.rule (f.toFun n) := by
  simp only [InfDerivation.rule, f.map_ruleApp]

/-- A derivation homomorphism $f : \mathcal{D}_1 \to \mathcal{D}_2$ is invertible if there exists a
derivation homomorphism $g : \mathcal{D}_2 \to \mathcal{D}_1$ that is a two-sided inverse of $f$
(`app-generic-calculuc.tex` line 304). -/
@[expose] def DerivationHom.IsInvertible {Node₁ Node₂ : Type*}
    {D₁ : InfDerivation Node₁} {D₂ : InfDerivation Node₂}
    (f : DerivationHom D₁ D₂) : Prop :=
  ∃ g : DerivationHom D₂ D₁,
    (∀ n : Node₁, g.toFun (f.toFun n) = n) ∧
    (∀ n' : Node₂, f.toFun (g.toFun n') = n')

@[simp] theorem DerivationHom.isInvertible_iff {Node₁ Node₂ : Type*}
    {D₁ : InfDerivation Node₁} {D₂ : InfDerivation Node₂}
    (f : DerivationHom D₁ D₂) :
    f.IsInvertible ↔
      ∃ g : DerivationHom D₂ D₁,
        (∀ n : Node₁, g.toFun (f.toFun n) = n) ∧
        (∀ n' : Node₂, f.toFun (g.toFun n') = n') := Iff.rfl

/-- A non-empty finite branch $(n_0, \dots, n_k)$ in the graph $\mathcal{G}_{\mathcal{P}}$ of a
cyclic pre-proof $\mathcal{P}$ starting at the root $n_0 = r$ (`app-generic-calculuc.tex`
line 309). -/
structure GraphBranch {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) where
  /-- Non-empty list of nodes $[n_0, \dots, n_k]$ along the branch. -/
  path : List Node
  /-- The branch is non-empty. -/
  ne_nil : path ≠ []
  /-- The branch starts at the root $r$ of $\mathcal{G}_{\mathcal{P}}$. -/
  head_eq_root : path.head ne_nil = P.toGraph.root
  /-- Every consecutive pair of nodes in `path` is an edge in $\mathcal{G}_{\mathcal{P}}$. -/
  is_chain : path.IsChain P.toGraph.edge

/-- Last node $n_k$ of a finite branch $(n_0, \dots, n_k)$ in $\mathcal{G}_{\mathcal{P}}$. -/
@[expose] def GraphBranch.lastNode {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (b : GraphBranch P) : Node :=
  b.path.getLast b.ne_nil

/-- Unfolding lemma for `GraphBranch.lastNode`. -/
theorem GraphBranch.lastNode_def {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (b : GraphBranch P) :
    b.lastNode = b.path.getLast b.ne_nil := rfl

/-- Structural connectivity relation $b_1 \le_{\mathcal{P}} b_2$ on the buds of a cyclic pre-proof
$\mathcal{P}$: $\mathcal{R}(b_1)$ lies on the basic cycle $\mathcal{C}_{b_2}$, i.e. on the tree
path from $\mathcal{R}(b_2)$ to $b_2$ in $\mathcal{D}$ (`app-generic-calculuc.tex` line 352). -/
@[expose] def CycPreProof.StructLe {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (b₁ b₂ : Node) : Prop :=
  P.deriv.IsBud b₁ ∧ P.deriv.IsBud b₂ ∧
    P.deriv.IsAncestor (P.repeatFun b₂) (P.repeatFun b₁) ∧
    P.deriv.IsProperAncestor (P.repeatFun b₁) b₂

/-- Symmetric closure of structural connectivity inside a subset $S$ of buds. -/
@[expose] def CycPreProof.StructAdjOn {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (S : Set Node) (b₁ b₂ : Node) : Prop :=
  b₁ ∈ S ∧ b₂ ∈ S ∧ (P.StructLe b₁ b₂ ∨ P.StructLe b₂ b₁)

/-- A subset $S$ of buds of $\mathcal{P}$ is weakly $\le_{\mathcal{P}}$-connected if every element
of $S$ is a bud and any two elements $n, m \in S$ are connected by a finite chain inside $S$ of
$\le_{\mathcal{P}}$ or $\ge_{\mathcal{P}}$ steps (`app-generic-calculuc.tex` line 359). -/
@[expose] def CycPreProof.IsWeaklyStructConnected {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (S : Set Node) : Prop :=
  (∀ b ∈ S, P.deriv.IsBud b) ∧
    ∀ n ∈ S, ∀ m ∈ S, Relation.ReflTransGen (P.StructAdjOn S) n m

/-- An induction order for a cyclic pre-proof $\mathcal{P}$ in cycle normal form is a forest-like
partial order $\lhd$ on the buds of $\mathcal{P}$ such that every non-empty weakly
$\le_{\mathcal{P}}$-connected subset $S$ of buds has a greatest element w.r.t. $\lhd$
(`app-generic-calculuc.tex` line 391). -/
structure InductionOrder {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) where
  /-- The partial order relation $n \lhd m$ on buds. -/
  leSet : Set (Node × Node)
  /-- Reflexivity on buds. -/
  le_refl : ∀ b, P.deriv.IsBud b → (b, b) ∈ leSet
  /-- Transitivity on buds. -/
  le_trans : ∀ b₁ b₂ b₃, (b₁, b₂) ∈ leSet → (b₂, b₃) ∈ leSet → (b₁, b₃) ∈ leSet
  /-- Antisymmetry on buds. -/
  le_antisymm : ∀ b₁ b₂, (b₁, b₂) ∈ leSet → (b₂, b₁) ∈ leSet → b₁ = b₂
  /-- Forest-like property: if $n \lhd m_1$ and $n \lhd m_2$, then $m_1 = m_2$ or $m_1 \lhd m_2$
  or $m_2 \lhd m_1$. -/
  forest_like : ∀ n m₁ m₂, (n, m₁) ∈ leSet → (n, m₂) ∈ leSet →
    m₁ = m₂ ∨ (m₁, m₂) ∈ leSet ∨ (m₂, m₁) ∈ leSet
  /-- Every non-empty weakly $\le_{\mathcal{P}}$-connected subset $S$ of buds has a greatest
  element in $S$ w.r.t. $\lhd$. -/
  exists_greatest : ∀ S : Set Node, S.Nonempty → P.IsWeaklyStructConnected S →
    ∃ n ∈ S, ∀ m ∈ S, (m, n) ∈ leSet

/-- Partial order relation $b_1 \lhd b_2$ in an induction order. -/
@[expose] def InductionOrder.le {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} (ord : InductionOrder P) (b₁ b₂ : Node) : Prop :=
  (b₁, b₂) ∈ ord.leSet

/-- A subgraph-based trace manifold for a cyclic pre-proof $\mathcal{P}$ in cycle normal form
assigns to each weakly $\le_{\mathcal{P}}$-connected set $S$ of buds and each bud $b \in S$ a
closed basic-cycle trace $\tau_{S, b}$ along $\mathcal{C}_b$ such that structurally connected buds
agree at their companion entry point and at least one bud in $S$ has a progression point
(`app-generic-calculuc.tex` line 364). -/
structure TraceManifold {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) where
  /-- Invariant formula $\tau_{S, b}(v)$ assigned to each node $v$ on the basic cycle of
  $b \in S$. -/
  traceVal : Set Node → Node → Node → FOFormula
  /-- Along every basic cycle of $b \in S$, `traceVal S b` forms a valid step-by-step trace in
  $\mathcal{G}_{\mathcal{P}}$ (closing back to $\mathcal{R}(b)$ at $b$). -/
  valid_cycle_trace : ∀ (S : Set Node), P.IsWeaklyStructConnected S → ∀ b ∈ S,
    ∀ u v : Node, P.deriv.IsAncestor (P.repeatFun b) u → P.deriv.IsProperAncestor u b →
      P.deriv.IsAncestor v b → P.deriv.edge u v →
      let v' := if v = b then P.repeatFun b else v
      P.deriv.IsEdgeTrace u v (traceVal S b u) (traceVal S b v')
  /-- Boundary agreement: if $b_1, b_2 \in S$ and $b_1 \le_{\mathcal{P}} b_2$, then
  $\tau_{S, b_1}(\mathcal{R}(b_1)) = \tau_{S, b_2}(\mathcal{R}(b_1))$. -/
  boundary_agree : ∀ (S : Set Node), P.IsWeaklyStructConnected S →
    ∀ b₁ ∈ S, ∀ b₂ ∈ S, P.StructLe b₁ b₂ →
      traceVal S b₁ (P.repeatFun b₁) = traceVal S b₂ (P.repeatFun b₁)
  /-- Progress condition: every non-empty weakly $\le_{\mathcal{P}}$-connected set $S$ of buds
  contains a bud $b \in S$ whose basic-cycle trace has at least one progression point. -/
  exists_progress : ∀ (S : Set Node), S.Nonempty → P.IsWeaklyStructConnected S →
    ∃ b ∈ S, ∃ u v : Node,
      P.deriv.IsAncestor (P.repeatFun b) u ∧ P.deriv.IsProperAncestor u b ∧
      P.deriv.IsAncestor v b ∧ P.deriv.edge u v ∧
      let v' := if v = b then P.repeatFun b else v
      P.deriv.IsEdgeProgress u v (traceVal S b u) (traceVal S b v')

/-- An ordered trace manifold for $\mathcal{P}$ w.r.t. an induction order $\lhd$ assigns to each
pair of buds $b_i \lhd b_j$ a closed trace $\tau_{i j}$ along the basic cycle of $b_i$ such that
boundary values agree whenever $b_i \lhd b_k$, $b_j \lhd b_k$, and $b_j \le_{\mathcal{P}} b_i$, and
every diagonal trace $\tau_{i i}$ has at least one progression point (`app-generic-calculuc.tex`
line 400). -/
structure OrderedTraceManifold {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (ord : InductionOrder P) where
  /-- Formula $\tau_{b_i, b_j}(v)$ assigned to each node $v$ on the basic cycle of $b_i$ for
  $b_i \lhd b_j$. -/
  traceVal : Node → Node → Node → FOFormula
  /-- Each $\tau_{b_i, b_j}$ is a closed trace along the basic cycle of $b_i$. -/
  valid_cycle_trace : ∀ b₁ b₂ : Node, P.deriv.IsBud b₁ → P.deriv.IsBud b₂ → ord.le b₁ b₂ →
    ∀ u v : Node, P.deriv.IsAncestor (P.repeatFun b₁) u → P.deriv.IsProperAncestor u b₁ →
      P.deriv.IsAncestor v b₁ → P.deriv.edge u v →
      let v' := if v = b₁ then P.repeatFun b₁ else v
      P.deriv.IsEdgeTrace u v (traceVal b₁ b₂ u) (traceVal b₁ b₂ v')
  /-- Boundary coherence: if $b_i \lhd b_k$, $b_j \lhd b_k$, and $b_j \le_{\mathcal{P}} b_i$, then
  $\tau_{i k}(\mathcal{R}(b_j)) = \tau_{j k}(\mathcal{R}(b_j))$. -/
  boundary_agree : ∀ b₁ b₂ b₃ : Node,
    P.deriv.IsBud b₁ → P.deriv.IsBud b₂ → P.deriv.IsBud b₃ →
    ord.le b₁ b₃ → ord.le b₂ b₃ → P.StructLe b₂ b₁ →
    traceVal b₁ b₃ (P.repeatFun b₂) = traceVal b₂ b₃ (P.repeatFun b₂)
  /-- Diagonal progress: for every bud $b_i$, $\tau_{i i}$ has at least one progression point
  along the basic cycle of $b_i$. -/
  diag_progress : ∀ b : Node, P.deriv.IsBud b →
    ∃ u v : Node,
      P.deriv.IsAncestor (P.repeatFun b) u ∧ P.deriv.IsProperAncestor u b ∧
      P.deriv.IsAncestor v b ∧ P.deriv.edge u v ∧
      let v' := if v = b then P.repeatFun b else v
      P.deriv.IsEdgeProgress u v (traceVal b b u) (traceVal b b v')

/-! ### Appendix C & Appendix D: Justification Theory and Proof-Search Schedules -/

/-- First-order terms over the domain-extended vocabulary $\Sigma^{C_D}$ where domain elements
$a \in D$ appear as distinguished constant symbols $c_a \in C_D$ (`def:fact`,
`app-justifications.tex` line 12). -/
inductive DomTerm (D : Type*) : Type _
  | const (a : D) : DomTerm D
  | app (f : FuncSym) (args : Fin f.arity → DomTerm D) : DomTerm D

/-- An object symbol $x$ viewed as a $0$-ary `DomTerm D`. -/
@[expose] def DomTerm.var {D : Type*} (x : ObjSym) : DomTerm D :=
  .app (FuncSym.ofObj x) Fin.elim0

/-- Free object symbols occurring in a `DomTerm D`. -/
@[expose] def DomTerm.freeObjs {D : Type*} : DomTerm D → Finset ObjSym
  | .const _ => ∅
  | .app f args =>
    if f.arity = 0 then {f.name} else Finset.univ.biUnion fun i ↦ (args i).freeObjs

/-- Simultaneous substitution on a `DomTerm D`. -/
@[expose] def DomTerm.simulSubst {D : Type*} : DomTerm D → (ObjSym → DomTerm D) → DomTerm D
  | .const a, _ => .const a
  | .app f args, σ =>
    if f.arity = 0 then σ f.name else .app f fun i ↦ (args i).simulSubst σ

/-- Lifts a standard `FOTerm` into `DomTerm D`. -/
@[expose] def FOTerm.toDomTerm {D : Type*} : FOTerm → DomTerm D
  | .app f args => .app f fun i ↦ (args i).toDomTerm

/-- Evaluates a domain-extended term $t$ over $\Sigma^{C_D}$ in a function interpretation. -/
@[expose] def DomTerm.eval {D : Type*} (interpFunc : (f : FuncSym) → (Fin f.arity → D) → D) :
    DomTerm D → D
  | .const a => a
  | .app f args => interpFunc f fun i ↦ (args i).eval interpFunc

@[simp] theorem DomTerm.eval_const {D : Type*} (interpFunc : (f : FuncSym) → (Fin f.arity → D) → D)
    (a : D) : (DomTerm.const a).eval interpFunc = a := rfl

@[simp]
theorem FOTerm.eval_toDomTerm {D : Type*} (interpFunc : (f : FuncSym) → (Fin f.arity → D) → D)
    (t : FOTerm) : (t.toDomTerm : DomTerm D).eval interpFunc = t.eval interpFunc := by
  induction t with
  | app f args ih => exact congrArg (interpFunc f) (funext ih)

/-- First-order formulas over $\Sigma^{C_D}$ (`def:fact`, `app-justifications.tex` line 12). -/
inductive DomFormula (D : Type*) : Type _
  | top | bot
  | eq (t s : DomTerm D)
  | atom (P : PredSym) (args : Fin P.arity → DomTerm D)
  | neg (φ : DomFormula D)
  | conj (φ ψ : DomFormula D) | disj (φ ψ : DomFormula D) | imp (φ ψ : DomFormula D)
  | all (x : ObjSym) (φ : DomFormula D) | ex (x : ObjSym) (φ : DomFormula D)

/-- Connective and quantifier complexity of a `DomFormula D`. -/
@[expose] def DomFormula.complexity {D : Type*} : DomFormula D → ℕ
  | .top | .bot | .eq _ _ | .atom _ _ => 0
  | .neg ψ | .all _ ψ | .ex _ ψ => ψ.complexity + 1
  | .conj ψ χ | .disj ψ χ | .imp ψ χ => ψ.complexity + χ.complexity + 1

/-- Free object symbols occurring in a `DomFormula D`. -/
@[expose] def DomFormula.freeObjs {D : Type*} : DomFormula D → Finset ObjSym
  | .top | .bot => ∅
  | .eq t s => t.freeObjs ∪ s.freeObjs
  | .atom _ args => Finset.univ.biUnion fun i ↦ (args i).freeObjs
  | .neg φ => φ.freeObjs
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.freeObjs ∪ ψ.freeObjs
  | .all x φ | .ex x φ => φ.freeObjs.erase x

/-- Capture-avoiding simultaneous substitution on a `DomFormula D`. -/
@[expose] def DomFormula.simulSubst {D : Type*} (φ : DomFormula D) (σ : ObjSym → DomTerm D) :
    DomFormula D :=
  match φ with
  | .top => .top
  | .bot => .bot
  | .eq u v => .eq (u.simulSubst σ) (v.simulSubst σ)
  | .atom P args => .atom P fun i ↦ (args i).simulSubst σ
  | .neg ψ => .neg (ψ.simulSubst σ)
  | .conj ψ χ => .conj (ψ.simulSubst σ) (χ.simulSubst σ)
  | .disj ψ χ => .disj (ψ.simulSubst σ) (χ.simulSubst σ)
  | .imp ψ χ => .imp (ψ.simulSubst σ) (χ.simulSubst σ)
  | .all y ψ =>
    let cap : Finset ObjSym := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    if y ∉ cap then .all y (ψ.simulSubst (Function.update σ y (DomTerm.var y)))
    else
      let y' := (ψ.freeObjs ∪ cap).sup id + 1
      .all y' (ψ.simulSubst (Function.update σ y (DomTerm.var y')))
  | .ex y ψ =>
    let cap : Finset ObjSym := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    if y ∉ cap then .ex y (ψ.simulSubst (Function.update σ y (DomTerm.var y)))
    else
      let y' := (ψ.freeObjs ∪ cap).sup id + 1
      .ex y' (ψ.simulSubst (Function.update σ y (DomTerm.var y')))

/-- Substitutes a domain constant $c_a$ for free occurrences of $x$ in a `DomFormula D`
(note `DomTerm.const a` has no free object symbols, so no variable capture can occur). -/
@[expose] def DomFormula.substConst {D : Type*} (φ : DomFormula D) (x : ObjSym) (a : D) : DomFormula
    D :=
  φ.simulSubst (Function.update DomTerm.var x (.const a))

/-- Builds a simultaneous domain-constant substitution $[\bar{c}/\bar{x}]$. -/
@[expose] def domSubstMapOfLists {D : Type*} : List ObjSym → List D → ObjSym → DomTerm D
  | [], _, z | _, [], z => DomTerm.var z
  | x :: xs, a :: as, z => if z = x then .const a else domSubstMapOfLists xs as z

/-- Lifts a standard `FOFormula` into `DomFormula D`. -/
@[expose] def FOFormula.toDomFormula {D : Type*} : FOFormula → DomFormula D
  | .top => .top
  | .bot => .bot
  | .eq t s => .eq t.toDomTerm s.toDomTerm
  | .atom P args => .atom P fun i ↦ (args i).toDomTerm
  | .neg φ => .neg φ.toDomFormula
  | .conj φ ψ => .conj φ.toDomFormula ψ.toDomFormula
  | .disj φ ψ => .disj φ.toDomFormula ψ.toDomFormula
  | .imp φ ψ => .imp φ.toDomFormula ψ.toDomFormula
  | .all x φ => .all x φ.toDomFormula
  | .ex x φ => .ex x φ.toDomFormula

/-- Kleene evaluation of a `DomFormula D` in a three-valued structure $\mathfrak{A}$ (representing
$\mathfrak{A}^{C_D}$ where each $c_a$ evaluates to $a$). -/
@[expose] noncomputable def DomFormula.eval {D : Type*} : ThreeValStruct D → DomFormula D → ThreeVal
  | _, .top => .t
  | _, .bot => .f
  | A, .eq t s =>
    @ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _) .t .f
  | A, .atom P args => A.interpPred P fun i ↦ (args i).eval A.interpFunc
  | A, .neg φ => (φ.eval A).neg
  | A, .conj φ ψ => (φ.eval A).minT (ψ.eval A)
  | A, .disj φ ψ => (φ.eval A).maxT (ψ.eval A)
  | A, .imp φ ψ => (φ.eval A).neg.maxT (ψ.eval A)
  | A, .all x φ => ThreeVal.infT { v | ∃ a : D, v = φ.eval (A.updateObj x a) }
  | A, .ex x φ => ThreeVal.supT { v | ∃ a : D, v = φ.eval (A.updateObj x a) }

/-- Classical evaluation $\mathcal{O}^{C_D} \models \varphi$ of a `DomFormula D` in a two-valued
structure. -/
@[expose] def TwoValStruct.ModelsDom {D : Type*} (O : TwoValStruct D) (φ : DomFormula D) : Prop :=
  φ.eval O.toThreeValStruct = .t

/-- A fact $(\varphi, v) \in \mathrm{Facts}(\Sigma, D)$ consists of an $\mathrm{FO}$-formula
$\varphi$ over $\Sigma^{C_D}$ and a Boolean truth sign $v \in \{\mathbf{t}, \mathbf{f}\}$
(`def:fact`, `app-justifications.tex` line 12). -/
structure Fact (D : Type*) where
  /-- The formula $\varphi$ over $\Sigma^{C_D}$. -/
  form : DomFormula D
  /-- Truth sign $v$: `true` stands for $\mathbf{t}$ (positive) and `false` for $\mathbf{f}$
  (negative). -/
  sign : Bool

/-- A fact $(\varphi, v)$ is positive if $v = \mathbf{t}$ (`def:fact`). -/
@[expose] def Fact.IsPositive {D : Type*} (α : Fact D) : Prop := α.sign = true

/-- A fact $(\varphi, v)$ is negative if $v = \mathbf{f}$ (`def:fact`). -/
@[expose] def Fact.IsNegative {D : Type*} (α : Fact D) : Prop := α.sign = false

/-- A formula is atomic if it is a predicate atom $P(\bar{t})$, equality $t = s$, $\top$, or
$\bot$. -/
@[expose] def DomFormula.IsAtomic {D : Type*} : DomFormula D → Prop
  | .top | .bot | .eq _ _ | .atom _ _ => True
  | _ => False

/-- A fact $(\varphi, v)$ is atomic if $\varphi$ is an atom (`def:fact`). -/
@[expose] def Fact.IsAtomic {D : Type*} (α : Fact D) : Prop := α.form.IsAtomic

/-- Formula $\psi$ over $\Sigma^{C_D}$ derives a defined atom $P(\bar{s})$ w.r.t. $\Phi$ and
$\mathcal{O}$ (`def:just-derives`, `app-justifications.tex` line 23). -/
@[expose] def JustDerives {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D)
    (ψ : DomFormula D) (P : PredSym) (ss : Fin P.arity → DomTerm D) : Prop :=
  ∃ r ∈ Φ, ∃ hrP : r.headPred = P,
    ∃ cs : List D, cs.length = r.vars.length ∧
      ψ = r.body.toDomFormula.simulSubst (domSubstMapOfLists r.vars cs) ∧
      ∀ i : Fin P.arity,
        (r.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
          (O.updateObjs r.vars cs).interpFunc = (ss i).eval O.interpFunc

/-- Local structural rules of a justification graph $J = (N, E, r, \ell)$ w.r.t. $\Phi$ and
$\mathcal{O}$ at a non-bud node $n$ with label $\ell(n)$ and children labels `children`
(`def:justification`, `app-justifications.tex` line 33). -/
inductive IsJustificationStep {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D) :
    Fact D → Set (Fact D) → Prop
  | paramAtom {φ : DomFormula D} {v : Bool} (hatom : φ.IsAtomic)
      (hnotdef : ∀ (P : PredSym) (args : Fin P.arity → DomTerm D),
        φ = .atom P args → P ∉ Φ.defPreds)
      (hval : O.ModelsDom φ ↔ v = true) :
      IsJustificationStep Φ O ⟨φ, v⟩ ∅
  | defAtomTrue {P : PredSym} {ss : Fin P.arity → DomTerm D} {ψ : DomFormula D}
      (hP : P ∈ Φ.defPreds) (hder : JustDerives Φ O ψ P ss) :
      IsJustificationStep Φ O ⟨.atom P ss, true⟩ {⟨ψ, true⟩}
  | defAtomFalse {P : PredSym} {ss : Fin P.arity → DomTerm D} (hP : P ∈ Φ.defPreds) :
      IsJustificationStep Φ O ⟨.atom P ss, false⟩
        { α | ∃ ψ, JustDerives Φ O ψ P ss ∧ α = ⟨ψ, false⟩ }
  | negTrue (φ : DomFormula D) :
      IsJustificationStep Φ O ⟨.neg φ, true⟩ {⟨φ, false⟩}
  | negFalse (φ : DomFormula D) :
      IsJustificationStep Φ O ⟨.neg φ, false⟩ {⟨φ, true⟩}
  | conjTrue (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.conj φ ψ, true⟩ {⟨φ, true⟩, ⟨ψ, true⟩}
  | conjFalseLeft (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.conj φ ψ, false⟩ {⟨φ, false⟩}
  | conjFalseRight (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.conj φ ψ, false⟩ {⟨ψ, false⟩}
  | disjTrueLeft (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.disj φ ψ, true⟩ {⟨φ, true⟩}
  | disjTrueRight (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.disj φ ψ, true⟩ {⟨ψ, true⟩}
  | disjFalse (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.disj φ ψ, false⟩ {⟨φ, false⟩, ⟨ψ, false⟩}
  | impTrueLeft (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.imp φ ψ, true⟩ {⟨φ, false⟩}
  | impTrueRight (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.imp φ ψ, true⟩ {⟨ψ, true⟩}
  | impFalse (φ ψ : DomFormula D) :
      IsJustificationStep Φ O ⟨.imp φ ψ, false⟩ {⟨φ, true⟩, ⟨ψ, false⟩}
  | allTrue (x : ObjSym) (φ : DomFormula D) :
      IsJustificationStep Φ O ⟨.all x φ, true⟩
        { α | ∃ a : D, α = ⟨φ.substConst x a, true⟩ }
  | allFalse (x : ObjSym) (φ : DomFormula D) (a : D) :
      IsJustificationStep Φ O ⟨.all x φ, false⟩ {⟨φ.substConst x a, false⟩}
  | exTrue (x : ObjSym) (φ : DomFormula D) (a : D) :
      IsJustificationStep Φ O ⟨.ex x φ, true⟩ {⟨φ.substConst x a, true⟩}
  | exFalse (x : ObjSym) (φ : DomFormula D) :
      IsJustificationStep Φ O ⟨.ex x φ, false⟩
        { α | ∃ a : D, α = ⟨φ.substConst x a, false⟩ }

/-- Predicate characterizing non-defined atomic facts, which cannot be buds in a justification
(`def:justification`, `app-justifications.tex` lines 39–41). -/
@[expose] def Fact.IsParamAtomic {D : Type*} (Φ : FOIDDef) (α : Fact D) : Prop :=
  α.form.IsAtomic ∧
    ∀ (P : PredSym) (args : Fin P.arity → DomTerm D), α.form = .atom P args → P ∉ Φ.defPreds

/-- A justification $J = (N, E, r, \ell)$ w.r.t. $\Phi$ and $\mathcal{O}$, allowing bud leaves on
defined-atom and compound facts (`def:justification`, `app-justifications.tex` line 33). -/
structure Justification {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D) (Node : Type*) where
  /-- Directed edge relation $E \subseteq N \times N$. -/
  edgeSet : Set (Node × Node)
  /-- Root node $r \in N$. -/
  root : Node
  /-- Fact labeling function $\ell : N \to \mathrm{Facts}(\Sigma, D)$. -/
  label : Node → Fact D
  /-- Indicator of whether a node is an unexpanded bud. -/
  isBud : Node → Bool
  /-- Non-defined atomic facts cannot be buds; buds have no outgoing edges. -/
  bud_valid : ∀ n : Node, isBud n = true → ¬ (label n).IsParamAtomic Φ ∧ ∀ m, (n, m) ∉ edgeSet
  /-- Every non-bud node satisfies the local justification step condition (`def:justification`). -/
  step_valid : ∀ n : Node, isBud n = false →
    IsJustificationStep Φ O (label n) { α | ∃ m, (n, m) ∈ edgeSet ∧ label m = α }

/-- Directed edge relation in a justification $J$. -/
@[expose] def Justification.edge {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node : Type*}
    (J : Justification Φ O Node) (n m : Node) : Prop :=
  (n, m) ∈ J.edgeSet

/-- A justification $J$ is locally complete if it has no buds (`app-justifications.tex` line 56). -/
@[expose] def Justification.IsLocallyComplete {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node :
    Type*}
    (J : Justification Φ O Node) : Prop :=
  ∀ n : Node, J.isBud n = false

/-- An infinite branch $(n_i)_{i \in \mathbb{N}}$ in a justification $J$. -/
@[expose] def Justification.IsInfBranch {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node :
    Type*}
    (J : Justification Φ O Node) (b : ℕ → Node) : Prop :=
  b 0 = J.root ∧ ∀ i : ℕ, J.edge (b i) (b (i + 1))

/-- An infinite branch $(n_i)_{i \in \mathbb{N}}$ in $J$ is positive if eventually every atomic
fact $\ell(n_i)$ is positive (`app-justifications.tex` line 131). -/
@[expose] def Justification.IsPositiveBranch {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node :
    Type*}
    (J : Justification Φ O Node) (b : ℕ → Node) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀, (J.label (b i)).IsAtomic → (J.label (b i)).IsPositive

/-- An infinite branch $(n_i)_{i \in \mathbb{N}}$ in $J$ is negative if eventually every atomic
fact $\ell(n_i)$ is negative (`app-justifications.tex` line 131). -/
@[expose] def Justification.IsNegativeBranch {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node :
    Type*}
    (J : Justification Φ O Node) (b : ℕ → Node) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀, (J.label (b i)).IsAtomic → (J.label (b i)).IsNegative

/-- An infinite branch in $J$ is mixed if it is neither positive nor negative
(`app-justifications.tex` line 134). -/
@[expose] def Justification.IsMixedBranch {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node :
    Type*}
    (J : Justification Φ O Node) (b : ℕ → Node) : Prop :=
  ¬ J.IsPositiveBranch b ∧ ¬ J.IsNegativeBranch b

@[simp] theorem Justification.isMixedBranch_iff {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {Node : Type*} (J : Justification Φ O Node) (b : ℕ → Node) :
    J.IsMixedBranch b ↔ ¬ J.IsPositiveBranch b ∧ ¬ J.IsNegativeBranch b := by rfl

/-- A locally complete justification $J$ is good (under the well-founded semantics) if it is
locally complete and every infinite branch in $J$ is negative (`app-justifications.tex`
line 138). -/
@[expose] def Justification.IsGood {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node : Type*}
    (J : Justification Φ O Node) : Prop :=
  J.IsLocallyComplete ∧ ∀ b : ℕ → Node, J.IsInfBranch b → J.IsNegativeBranch b

/-- Existence of a good justification of a fact $\alpha$ w.r.t. $\Phi$ and $\mathcal{O}$. -/
@[expose] def HasGoodJustification.{u} {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) (α : Fact D)
    :
    Prop :=
  ∃ (Node : Type u) (J : Justification Φ O Node), J.label J.root = α ∧ J.IsGood

@[simp] theorem hasGoodJustification_iff.{u} {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (α : Fact D) :
    HasGoodJustification Φ O α ↔
      ∃ (Node : Type u) (J : Justification Φ O Node), J.label J.root = α ∧ J.IsGood := by rfl

/-! ### Section 8 & Appendix E: Finitary Sequent Calculus $\mathrm{SC}_{\mathrm{FO(ID)}}$ -/

/-- An induction hypothesis $\mathrm{IH}_Q = \{\bar{z} \mid \varphi\}$ associated with a predicate
symbol $Q$, consisting of an $\mathsf{ar}(Q)$-tuple of parameter object symbols $\bar{z}$ and an
$\mathrm{FO}$-formula $\varphi$ (`app-relation.tex` line 15). -/
structure IndHyp (Q : PredSym) where
  /-- Tuple of parameter object symbols $\bar{z}$. -/
  params : Fin Q.arity → ObjSym
  /-- Defining $\mathrm{FO}$-formula $\varphi$. -/
  form : FOFormula
  deriving DecidableEq

/-- Free object symbols of an induction hypothesis $\mathrm{IH}_Q = \{\bar{z} \mid \varphi\}$. -/
@[expose] def IndHyp.freeObjs {Q : PredSym} (ih : IndHyp Q) : Finset ObjSym :=
  ih.form.freeObjs.filter fun x ↦ x ∉ List.ofFn ih.params

/-- Application $\mathrm{IH}_Q(\bar{s}) = \varphi[\bar{s}/\bar{z}]$ of an induction hypothesis to
an $\mathsf{ar}(Q)$-tuple of terms $\bar{s}$ (`app-relation.tex` line 17). -/
@[expose] def IndHyp.applyTerms {Q : PredSym} (ih : IndHyp Q) (ss : Fin Q.arity → FOTerm) :
    FOFormula :=
  ih.form.simulSubst (substMapOfLists (List.ofFn ih.params) (List.ofFn ss))

/-- Unfolding lemma for `IndHyp.applyTerms`. -/
theorem IndHyp.applyTerms_def {Q : PredSym} (ih : IndHyp Q) (ss : Fin Q.arity → FOTerm) :
    ih.applyTerms ss =
      ih.form.simulSubst (substMapOfLists (List.ofFn ih.params) (List.ofFn ss)) := rfl

/-- Capture-avoiding polarized replacement $\psi[\mathrm{IH}_\Pi /^+ \Pi]$ (`pol = true`) and
$\psi[\mathrm{IH}_\Pi /^- \Pi]$ (`pol = false`), replacing positive (resp. negative) occurrences of
atoms $R(\bar{u})$ with $R \in \Pi$ by $\mathrm{IH}_R(\bar{u})$, renaming bound variables if they
occur free in any induction hypothesis of $\Pi$ (`foid.tex` line 20, `app-relation.tex`
lines 20 and 81). -/
@[expose] def FOFormula.substIHByPolarity (PSet : Finset PredSym) (ihOf : (Q : PredSym) → IndHyp Q)
    (pol : Bool) (φ : FOFormula) : FOFormula :=
  let ihFree : Finset ObjSym := PSet.biUnion fun Q ↦ (ihOf Q).freeObjs
  match φ with
  | .top => .top
  | .bot => .bot
  | .eq t s => .eq t s
  | .atom R us =>
    if pol = true ∧ R ∈ PSet then (ihOf R).applyTerms us else .atom R us
  | .neg ψ => .neg (ψ.substIHByPolarity PSet ihOf (!pol))
  | .conj ψ χ =>
    .conj (ψ.substIHByPolarity PSet ihOf pol) (χ.substIHByPolarity PSet ihOf pol)
  | .disj ψ χ =>
    .disj (ψ.substIHByPolarity PSet ihOf pol) (χ.substIHByPolarity PSet ihOf pol)
  | .imp ψ χ =>
    .imp (ψ.substIHByPolarity PSet ihOf (!pol)) (χ.substIHByPolarity PSet ihOf pol)
  | .all x ψ =>
    if x ∉ ihFree then .all x (ψ.substIHByPolarity PSet ihOf pol)
    else
      let x' := (ψ.freeObjs ∪ ihFree).sup id + 1
      .all x' ((ψ.subst x (FOTerm.var x')).substIHByPolarity PSet ihOf pol)
  | .ex x ψ =>
    if x ∉ ihFree then .ex x (ψ.substIHByPolarity PSet ihOf pol)
    else
      let x' := (ψ.freeObjs ∪ ihFree).sup id + 1
      .ex x' ((ψ.subst x (FOTerm.var x')).substIHByPolarity PSet ihOf pol)
termination_by φ.complexity

/-- Positive induction-hypothesis replacement $\psi[\mathrm{IH}_\Pi /^+ \Pi]$
(`app-relation.tex` line 20). -/
@[expose] def FOFormula.substPosIH (φ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) : FOFormula :=
  φ.substIHByPolarity PSet ihOf true

/-- Negative induction-hypothesis replacement $\psi[\mathrm{IH}_\Pi /^- \Pi]$
(`app-relation.tex` line 81). -/
@[expose] def FOFormula.substNegIH (φ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) : FOFormula :=
  φ.substIHByPolarity PSet ihOf false

@[simp] theorem FOFormula.substPosIH_neg (φ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) :
    (FOFormula.neg φ).substPosIH PSet ihOf = .neg (φ.substNegIH PSet ihOf) := by
  simp [FOFormula.substPosIH, FOFormula.substNegIH, FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substNegIH_neg (φ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) :
    (FOFormula.neg φ).substNegIH PSet ihOf = .neg (φ.substPosIH PSet ihOf) := by
  simp [FOFormula.substPosIH, FOFormula.substNegIH, FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substNegIH_atom (R : PredSym) (us : Fin R.arity → FOTerm)
    (PSet : Finset PredSym) (ihOf : (Q : PredSym) → IndHyp Q) :
    (FOFormula.atom R us).substNegIH PSet ihOf = .atom R us := by
  simp [FOFormula.substNegIH, FOFormula.substIHByPolarity]

/-- An instance of the induction rule `(ind)` in $\mathrm{SC}_{\mathrm{FO(ID)}}$
(`app-relation.tex` lines 5–23). -/
structure IndRuleInstance where
  /-- Definition $\Phi$ of the sequent. -/
  defn : FOIDDef
  /-- Antecedent context $\Gamma$. -/
  lhs : Finset FOFormula
  /-- Succedent context $\Delta$. -/
  rhs : Finset FOFormula
  /-- Active defined predicate $P$. -/
  activePred : PredSym
  /-- Argument tuple $\bar{t}$ of the active defined atom $P(\bar{t})$. -/
  activeArgs : Fin activePred.arity → FOTerm
  /-- Selected subset $\Pi \subseteq \mathrm{def}(\Phi)$ of defined predicates involved in the
  induction. -/
  indPreds : Finset PredSym
  /-- $\Pi \subseteq \mathrm{def}(\Phi)$. -/
  indPreds_sub : indPreds ⊆ defn.defPreds
  /-- $P \in \Pi$. -/
  active_mem : activePred ∈ indPreds
  /-- Induction hypothesis $\mathrm{IH}_Q$ for each predicate $Q$. -/
  ihOf : (Q : PredSym) → IndHyp Q
  /-- Freshness condition: for every rule $\forall \bar{y} : Q(\bar{s}) \leftarrow \psi$ in $\Phi$
  with $Q \in \Pi$, no object symbol in $\bar{y}$ occurs freely in $\Phi, \Gamma, \Delta$, or any
  induction hypothesis $\mathrm{IH}_R$ ($R \in \Pi$). -/
  fresh_rule_vars : ∀ r ∈ defn, r.headPred ∈ indPreds → ∀ y ∈ r.vars,
    y ∉ defn.freeObjs ∪ freeObjsFinset lhs ∪ freeObjsFinset rhs ∪
      indPreds.biUnion fun Q ↦ (ihOf Q).freeObjs

/-- Conclusion sequent $\Phi, \Gamma, P(\bar{t}) \vdash \Delta$ of an instance of `(ind)`. -/
@[expose] def IndRuleInstance.conclusion (inst : IndRuleInstance) : FOIDSequent :=
  ⟨inst.defn, insert (.atom inst.activePred inst.activeArgs) inst.lhs, inst.rhs⟩

/-- Major premise $\Phi, \Gamma, \mathrm{IH}_P(\bar{t}) \vdash \Delta$ of an instance of `(ind)`
(`app-relation.tex` line 22). -/
@[expose] def IndRuleInstance.majorPremise (inst : IndRuleInstance) : FOIDSequent :=
  ⟨inst.defn, insert ((inst.ihOf inst.activePred).applyTerms inst.activeArgs) inst.lhs, inst.rhs⟩

/-- Minor premise
$\Phi, \Gamma, \psi[\mathrm{IH}_\Pi /^+ \Pi] \vdash \mathrm{IH}_Q(\bar{s}), \Delta$ associated with
a rule $r = (\forall \bar{y} : Q(\bar{s}) \leftarrow \psi) \in \Phi$ with $Q \in \Pi$
(`app-relation.tex` line 19). -/
@[expose] def IndRuleInstance.minorPremise (inst : IndRuleInstance) (r : DefRule) : FOIDSequent :=
  ⟨inst.defn, insert (r.body.substPosIH inst.indPreds inst.ihOf) inst.lhs,
   insert ((inst.ihOf r.headPred).applyTerms r.headArgs) inst.rhs⟩

/-- The finite set of all premises (minor premises plus major premise) of an instance of `(ind)`. -/
@[expose] def IndRuleInstance.premises (inst : IndRuleInstance) : Finset FOIDSequent :=
  insert inst.majorPremise
    ((inst.defn.filter fun r ↦ r.headPred ∈ inst.indPreds).image inst.minorPremise)

@[simp] theorem IndRuleInstance.majorPremise_mem_premises (inst : IndRuleInstance) :
    inst.majorPremise ∈ inst.premises := Finset.mem_insert_self inst.majorPremise _

/-- Inductive provability in the finitary sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}$
(`app-relation.tex` lines 4–23): finite derivation trees generated by the rules of
$\mathrm{SC}_{\mathrm{FO}}$, `(def R)`, and the induction rule `(ind)`. -/
inductive FinitaryProves : FOIDSequent → Prop
  | step (app : RuleApp) (hR : app.rule ≠ .caseL)
      (hprems : ∀ tag S', app.premSequent tag = some S' → FinitaryProves S') :
      FinitaryProves app.conclusion
  | ind (inst : IndRuleInstance) (hprems : ∀ S' ∈ inst.premises, FinitaryProves S') :
      FinitaryProves inst.conclusion

/-- A sequent $\mathcal{S}$ is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}$ (an
$\mathrm{SC}_{\mathrm{FO(ID)}}$-theorem) if it has a finitary proof in
$\mathrm{SC}_{\mathrm{FO(ID)}}$ (`relation-finitary-cyclic.tex` line 12). -/
@[expose] def FOIDSequent.IsFinitaryProvable (S : FOIDSequent) : Prop := FinitaryProves S

@[simp] theorem FOIDSequent.isFinitaryProvable_iff (S : FOIDSequent) :
    S.IsFinitaryProvable ↔ FinitaryProves S := by rfl

end Papers.arxiv_2609_26337
