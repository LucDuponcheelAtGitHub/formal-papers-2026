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

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import «Papers».arxiv_2609_26337.EqLStepDecider
import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Data.Fintype.Pi

/-!
# Constructive Ramsey Decidability of Cyclic Sequent Proofhood

Computable decision procedure and `Decidable` instances for the cyclic trace condition and cyclic
proofhood in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$, proved sound and complete via
structural inversion of simultaneous two-variable substitution, finite transition-relation
semigroup closure, and the infinite Ramsey theorem.

## Main declarations

- `Papers.arxiv_2609_26337.RuleApp.stepTraceBool`,
  `Papers.arxiv_2609_26337.RuleApp.stepProgressBool`: Computable Boolean deciders for one-step
  trace and progression relations across inference-rule branches.
- `Papers.arxiv_2609_26337.CycPreProof.decideHasTraceCondition`,
  `Papers.arxiv_2609_26337.CycPreProof.decideIsCycProofOf`: Computable Boolean deciders for
  the cyclic trace condition and cyclic proofhood.
- `Papers.arxiv_2609_26337.decidableHasTraceCondition`,
  `Papers.arxiv_2609_26337.decidableIsCycProof`: Computable `Decidable` instances for
  `P.toGraph.HasTraceCondition` and `P.IsCycProofOf S`.

## Source correspondence

- `cyclic-proofs.tex`: Section 4.
- `generic-calculus.tex`: Section 5, Theorem 5.2
  (lines 31–34: decidability of whether an
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proof is an
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof).
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Constructive Decidability of Cyclic Proofhood -/

section Decidability

/-! #### Computable One-Step Trace and Progress Deciders -/

/-- Computable Boolean decider for `RuleApp.stepTrace`. -/
def RuleApp.stepTraceBool : RuleApp → PremTag → FOFormula → FOFormula → Bool
  | .wk _ Γ Δ Γ' Δ' _ _, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ Δ ∧ τ' ∈ Γ' ∪ Δ' ∧ τ = τ')
  | .subst _ Γ Δ x t _, .unary, τ, τ' =>
    decide (τ' ∈ Γ ∪ Δ ∧ τ = τ'.subst x t)
  | .cut _ Γ Δ _, .left, τ, τ' =>
    decide (τ ∈ Γ ∪ Δ ∧ τ = τ')
  | .cut _ Γ Δ _, .right, τ, τ' =>
    decide (τ ∈ Γ ∪ Δ ∧ τ = τ')
  | .negL _ Γ Δ φ, .unary, τ, τ' =>
    decide (τ ∈ insert (.neg φ) Γ ∪ Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .neg φ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .negR _ Γ Δ φ, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.neg φ) Δ ∧ τ' ∈ insert φ Γ ∪ Δ ∧
      ((τ = .neg φ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .disjL _ Γ Δ φ ψ, .left, τ, τ' =>
    decide (τ ∈ insert (.disj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert φ Γ ∪ Δ ∧
      ((τ = .disj φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .disjL _ Γ Δ φ ψ, .right, τ, τ' =>
    decide (τ ∈ insert (.disj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert ψ Γ ∪ Δ ∧
      ((τ = .disj φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .disjR _ Γ Δ φ ψ, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.disj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert φ (insert ψ Δ) ∧
      ((τ = .disj φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .conjL _ Γ Δ φ ψ, .unary, τ, τ' =>
    decide (τ ∈ insert (.conj φ ψ) Γ ∪ Δ ∧ τ' ∈ insert φ (insert ψ Γ) ∪ Δ ∧
      ((τ = .conj φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .conjR _ Γ Δ φ ψ, .left, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.conj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .conj φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .conjR _ Γ Δ φ ψ, .right, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.conj φ ψ) Δ ∧ τ' ∈ Γ ∪ insert ψ Δ ∧
      ((τ = .conj φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .impL _ Γ Δ φ ψ, .left, τ, τ' =>
    decide (τ ∈ insert (.imp φ ψ) Γ ∪ Δ ∧ τ' ∈ Γ ∪ insert φ Δ ∧
      ((τ = .imp φ ψ ∧ τ' = φ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .impL _ Γ Δ φ ψ, .right, τ, τ' =>
    decide (τ ∈ insert (.imp φ ψ) Γ ∪ Δ ∧ τ' ∈ insert ψ Γ ∪ Δ ∧
      ((τ = .imp φ ψ ∧ τ' = ψ) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .impR _ Γ Δ φ ψ, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.imp φ ψ) Δ ∧ τ' ∈ insert φ Γ ∪ insert ψ Δ ∧
      ((τ = .imp φ ψ ∧ (τ' = φ ∨ τ' = ψ)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .allL _ Γ Δ x φ t, .unary, τ, τ' =>
    decide (τ ∈ insert (.all x φ) Γ ∪ Δ ∧ τ' ∈ insert (φ.subst x t) Γ ∪ Δ ∧
      ((τ = .all x φ ∧ τ' = φ.subst x t) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .allR _ Γ Δ x y φ _, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.all x φ) Δ ∧ τ' ∈ Γ ∪ insert (φ.subst x (FOTerm.var y)) Δ ∧
      ((τ = .all x φ ∧ τ' = φ.subst x (FOTerm.var y)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .exL _ Γ Δ x y φ _, .unary, τ, τ' =>
    decide (τ ∈ insert (.ex x φ) Γ ∪ Δ ∧ τ' ∈ insert (φ.subst x (FOTerm.var y)) Γ ∪ Δ ∧
      ((τ = .ex x φ ∧ τ' = φ.subst x (FOTerm.var y)) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .exR _ Γ Δ x φ t, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (.ex x φ) Δ ∧ τ' ∈ Γ ∪ insert (φ.subst x t) Δ ∧
      ((τ = .ex x φ ∧ τ' = φ.subst x t) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .eqL _ Γ Δ x y t s _ _, .unary, τ, τ' =>
    decide (τ ∈ insert (.eq t s) (substPairFinset Γ x t y s) ∪ substPairFinset Δ x t y s ∧
      τ' ∈ substPairFinset Γ x s y t ∪ substPairFinset Δ x s y t) &&
      decideEqLStepAny t s τ τ'
  | .defR _ Γ Δ r _ ss _, .unary, τ, τ' =>
    decide (τ ∈ Γ ∪ insert (r.instHead ss) Δ ∧ τ' ∈ Γ ∪ insert (r.instBody ss) Δ ∧
      ((τ = r.instHead ss ∧ τ' = r.instBody ss) ∨ (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
  | .caseL Φ Γ Δ P _ vs ysOf _ _ _, .caseRule r, τ, τ' =>
    if hr : r ∈ Φ ∧ r.headPred = P then
      let S' := casePremise Φ Γ Δ vs r hr.2 (ysOf r)
      decide (τ ∈ insert (.atom P vs) Γ ∪ Δ ∧ τ' ∈ S'.lhs ∪ S'.rhs ∧
        ((τ = .atom P vs ∧
          (τ' = r.instBody ((ysOf r).map FOTerm.var) ∨
            τ' ∈ caseAuxEqs vs r hr.2 (ysOf r))) ∨
         (τ ∈ Γ ∪ Δ ∧ τ' = τ)))
    else false
  | _, _, _, _ => false

/-- Correctness of `RuleApp.stepTraceBool`. -/
theorem RuleApp.stepTraceBool_eq_true_iff (app : RuleApp) (tag : PremTag) (τ τ' : FOFormula) :
    app.stepTraceBool tag τ τ' = true ↔ app.stepTrace tag τ τ' := by
  cases app <;> cases tag <;>
    simp only [RuleApp.stepTraceBool, RuleApp.stepTrace, decide_eq_true_eq, Bool.false_eq_true]
  · simp [Bool.and_eq_true, decideEqLStepAny_eq_true_iff, and_assoc]
  · split_ifs with hr
    · simp only [decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨hr, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · exact ⟨False.elim, fun ⟨h, _⟩ ↦ hr h⟩

/-- Computable Boolean decider for `RuleApp.stepProgress`. -/
def RuleApp.stepProgressBool : RuleApp → PremTag → FOFormula → FOFormula → Bool
  | .caseL Φ _ _ P _ vs ysOf _ _ _, .caseRule r, τ, τ' =>
    if hr : r ∈ Φ ∧ r.headPred = P then
      decide (τ = .atom P vs ∧
        (τ' = r.instBody ((ysOf r).map FOTerm.var) ∨ τ' ∈ caseAuxEqs vs r hr.2 (ysOf r)))
    else false
  | _, _, _, _ => false

/-- Correctness of `RuleApp.stepProgressBool`. -/
theorem RuleApp.stepProgressBool_eq_true_iff (app : RuleApp) (tag : PremTag) (τ τ' : FOFormula) :
    app.stepProgressBool tag τ τ' = true ↔ app.stepProgress tag τ τ' := by
  cases app <;> cases tag <;>
    simp only [RuleApp.stepProgressBool, RuleApp.stepProgress, Bool.false_eq_true]
  split_ifs with hr
  · simp only [decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hr, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ hr h⟩

/-! #### Finite Transition-Relation Semigroup Closure and Ramsey Equivalence -/

section MonoidClosure

variable {Node : Type*} [Fintype Node] [DecidableEq Node]

private abbrev TraceRel : Type := Finset (FOFormula × FOFormula × Bool)

private def nodeFormulas (P : CycPreProof Node) (u : Node) : Finset FOFormula :=
  (P.toGraph.label u).lhs ∪ (P.toGraph.label u).rhs

private def allFormulas (P : CycPreProof Node) : Finset FOFormula :=
  Finset.univ.biUnion (nodeFormulas P)

private def edgeRel (P : CycPreProof Node) (u v : Node) : TraceRel :=
  match P.toGraph.ruleApp u, P.toGraph.edgeTag u v with
  | some app, some tag =>
    (nodeFormulas P u ×ˢ nodeFormulas P v).biUnion fun p ↦
      (if app.stepTraceBool tag p.1 p.2 then {(p.1, p.2, false)} else ∅) ∪
      (if app.stepProgressBool tag p.1 p.2 then {(p.1, p.2, true)} else ∅)
  | _, _ => ∅

private theorem mem_edgeRel_false_iff (P : CycPreProof Node) (u v : Node) (τ τ' : FOFormula) :
    (τ, τ', false) ∈ edgeRel P u v ↔ P.toGraph.IsEdgeTrace u v τ τ' := by
  dsimp only [edgeRel, InfDerivation.IsEdgeTrace]
  cases happ : P.toGraph.ruleApp u with
  | none => simp
  | some app =>
    cases htag : P.toGraph.edgeTag u v with
    | none => simp
    | some tag =>
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨⟨a, b⟩, -, h⟩
        rcases h with h1 | h2
        · split_ifs at h1 with ht
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, -⟩
            exact ⟨app, tag, rfl, rfl, (app.stepTraceBool_eq_true_iff tag _ _).mp ht⟩
          · simp at h1
        · split_ifs at h2 with hp
          · simp at h2
          · simp at h2
      · rintro ⟨app', tag', h1, h2, htr⟩
        injection h1 with ha; subst ha
        injection h2 with ht; subst ht
        have hmem := RuleApp.stepTrace_mem htr
        obtain ⟨hc, hp, -⟩ := P.toGraph.valid_step u app happ
        have hτ : τ ∈ nodeFormulas P u := by
          dsimp only [nodeFormulas]; rw [← hc]; exact hmem.1
        have hτ' : τ' ∈ nodeFormulas P v := by
          obtain ⟨S', hS', hm'⟩ := hmem.2
          have hlv := hp v tag htag
          rw [hS'] at hlv; injection hlv with hlv'
          dsimp only [nodeFormulas]; rw [← hlv']; exact hm'
        refine ⟨(τ, τ'), ⟨hτ, hτ'⟩, Or.inl ?_⟩
        have hb : app.stepTraceBool tag τ τ' = true :=
          (app.stepTraceBool_eq_true_iff tag τ τ').mpr htr
        simp [hb]

private theorem mem_edgeRel_true_iff (P : CycPreProof Node) (u v : Node) (τ τ' : FOFormula) :
    (τ, τ', true) ∈ edgeRel P u v ↔ P.toGraph.IsEdgeProgress u v τ τ' := by
  dsimp only [edgeRel, InfDerivation.IsEdgeProgress]
  cases happ : P.toGraph.ruleApp u with
  | none => simp
  | some app =>
    cases htag : P.toGraph.edgeTag u v with
    | none => simp
    | some tag =>
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨⟨a, b⟩, -, h⟩
        rcases h with h1 | h2
        · split_ifs at h1 with ht
          · simp at h1
          · simp at h1
        · split_ifs at h2 with hp
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl, -⟩
            exact ⟨app, tag, rfl, rfl, (app.stepProgressBool_eq_true_iff tag _ _).mp hp⟩
          · simp at h2
      · rintro ⟨app', tag', h1, h2, hpr⟩
        injection h1 with ha; subst ha
        injection h2 with ht; subst ht
        have htr := RuleApp.stepProgress_imp_stepTrace hpr
        have hmem := RuleApp.stepTrace_mem htr
        obtain ⟨hc, hp, -⟩ := P.toGraph.valid_step u app happ
        have hτ : τ ∈ nodeFormulas P u := by
          dsimp only [nodeFormulas]; rw [← hc]; exact hmem.1
        have hτ' : τ' ∈ nodeFormulas P v := by
          obtain ⟨S', hS', hm'⟩ := hmem.2
          have hlv := hp v tag htag
          rw [hS'] at hlv; injection hlv with hlv'
          dsimp only [nodeFormulas]; rw [← hlv']; exact hm'
        refine ⟨(τ, τ'), ⟨hτ, hτ'⟩, Or.inr ?_⟩
        have hb : app.stepProgressBool tag τ τ' = true :=
          (app.stepProgressBool_eq_true_iff tag τ τ').mpr hpr
        simp [hb]

private theorem edgeRel_subset_all (P : CycPreProof Node) (u v : Node) :
    edgeRel P u v ⊆ allFormulas P ×ˢ allFormulas P ×ˢ (Finset.univ : Finset Bool) := by
  intro ⟨τ, τ', b⟩ hmem
  have htr : P.toGraph.IsEdgeTrace u v τ τ' := by
    cases b
    · exact (mem_edgeRel_false_iff P u v τ τ').mp hmem
    · exact ((mem_edgeRel_true_iff P u v τ τ').mp hmem).isEdgeTrace
  rcases htr with ⟨app, tag, happ, htag, hst⟩
  obtain ⟨hτ, S', hS', hτ'⟩ := RuleApp.stepTrace_mem hst
  obtain ⟨hc, hp, -⟩ := P.toGraph.valid_step u app happ
  have hlv := hp v tag htag
  rw [hS'] at hlv; injection hlv with hlv'
  refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩,
    Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩, Finset.mem_univ b⟩⟩
  · dsimp only [nodeFormulas]; rwa [← hc]
  · dsimp only [nodeFormulas]; rwa [← hlv']

private def compRel (M₁ M₂ : TraceRel) : TraceRel :=
  M₁.biUnion fun ⟨a, b, p₁⟩ ↦
    (M₂.filter fun q ↦ q.1 = b).image fun ⟨_, c, p₂⟩ ↦ (a, c, p₁ || p₂)

private theorem mem_compRel_iff {M₁ M₂ : TraceRel} {a c : FOFormula} {p : Bool} :
    (a, c, p) ∈ compRel M₁ M₂ ↔
      ∃ (b : FOFormula) (p₁ p₂ : Bool),
        (a, b, p₁) ∈ M₁ ∧ (b, c, p₂) ∈ M₂ ∧ (p₁ || p₂) = p := by
  simp only [compRel, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', b', p₁, h1, b₂, c', p₂, ⟨h2, hb₂⟩, heq⟩
    subst hb₂
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨b₂, p₁, p₂, h1, h2, rfl⟩
  · rintro ⟨b, p₁, p₂, h1, h2, rfl⟩
    exact ⟨a, b, p₁, h1, b, c, p₂, ⟨h2, rfl⟩, rfl⟩

private theorem compRel_assoc (M₁ M₂ M₃ : TraceRel) :
    compRel (compRel M₁ M₂) M₃ = compRel M₁ (compRel M₂ M₃) := by
  ext ⟨a, d, p⟩
  simp only [mem_compRel_iff]
  constructor
  · rintro ⟨c, p₁₂, p₃, ⟨b, p₁, p₂, h1, h2, rfl⟩, h3, rfl⟩
    exact ⟨b, p₁, p₂ || p₃, h1, ⟨c, p₂, p₃, h2, h3, rfl⟩, by rw [Bool.or_assoc]⟩
  · rintro ⟨b, p₁, p₂₃, h1, ⟨c, p₂, p₃, h2, h3, rfl⟩, rfl⟩
    exact ⟨c, p₁ || p₂, p₃, ⟨b, p₁, p₂, h1, h2, rfl⟩, h3, by rw [Bool.or_assoc]⟩

private theorem compRel_subset_all {U : Finset FOFormula} {M₁ M₂ : TraceRel}
    (h1 : M₁ ⊆ U ×ˢ U ×ˢ (Finset.univ : Finset Bool))
    (h2 : M₂ ⊆ U ×ˢ U ×ˢ (Finset.univ : Finset Bool)) :
    compRel M₁ M₂ ⊆ U ×ˢ U ×ˢ (Finset.univ : Finset Bool) := by
  intro ⟨a, c, p⟩ hm
  rcases mem_compRel_iff.mp hm with ⟨b, p₁, p₂, hm1, hm2, -⟩
  exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (h1 hm1)).1,
    Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp (h2 hm2)).2).1,
      Finset.mem_univ p⟩⟩

/-- Path summary `(u, v, M)` realized by a non-empty directed path in `P.toGraph`. -/
private inductive PathRel (P : CycPreProof Node) : Node → Node → TraceRel → Prop
  | single {u v : Node} : P.toGraph.edge u v → PathRel P u v (edgeRel P u v)
  | trans {u v w : Node} {M₁ M₂ : TraceRel} :
      PathRel P u v M₁ → PathRel P v w M₂ → PathRel P u w (compRel M₁ M₂)

private theorem pathRel_subset_all {P : CycPreProof Node} {u v : Node} {M : TraceRel}
    (h : PathRel P u v M) :
    M ⊆ allFormulas P ×ˢ allFormulas P ×ˢ (Finset.univ : Finset Bool) := by
  induction h with
  | single _ => exact edgeRel_subset_all P _ _
  | trans _ _ ih₁ ih₂ => exact compRel_subset_all ih₁ ih₂

private def initTriples (P : CycPreProof Node) : Finset (Node × Node × TraceRel) :=
  (Finset.univ ×ˢ Finset.univ).biUnion fun p ↦
    if (P.toGraph.edgeTag p.1 p.2).isSome then {(p.1, p.2, edgeRel P p.1 p.2)} else ∅

private def closureStep (P : CycPreProof Node)
    (S : Finset (Node × Node × TraceRel)) : Finset (Node × Node × TraceRel) :=
  S ∪ S.biUnion fun ⟨u, v, M₁⟩ ↦
    (initTriples P).biUnion fun ⟨v', w, M₂⟩ ↦
      if v = v' then {(u, w, compRel M₁ M₂)} else ∅

private def closureIter (P : CycPreProof Node) : ℕ → Finset (Node × Node × TraceRel)
  | 0 => initTriples P
  | k + 1 =>
    let S := closureIter P k
    let S' := closureStep P S
    if S' = S then S else S'

private def closureFuel (P : CycPreProof Node) : ℕ :=
  Fintype.card Node * Fintype.card Node * 2 ^ ((allFormulas P).card * (allFormulas P).card * 2)

private def closedTriples (P : CycPreProof Node) : Finset (Node × Node × TraceRel) :=
  closureIter P (closureFuel P)

private theorem mem_initTriples_iff (P : CycPreProof Node) (u v : Node) (M : TraceRel) :
    (u, v, M) ∈ initTriples P ↔ P.toGraph.edge u v ∧ M = edgeRel P u v := by
  simp only [initTriples, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, h⟩
    split_ifs at h with he
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨he, rfl⟩
    · simp at h
  · rintro ⟨he, rfl⟩
    refine ⟨u, v, ?_⟩
    have hb : (P.toGraph.edgeTag u v).isSome = true := he
    simp [hb]

private theorem closureStep_mono (P : CycPreProof Node) (S : Finset (Node × Node × TraceRel)) :
    S ⊆ closureStep P S := Finset.subset_union_left

private theorem closureIter_sound (P : CycPreProof Node) (k : ℕ) :
    ∀ t ∈ closureIter P k, PathRel P t.1 t.2.1 t.2.2 := by
  induction k with
  | zero =>
    rintro ⟨u, v, M⟩ hm
    obtain ⟨he, rfl⟩ := (mem_initTriples_iff P u v M).mp hm
    exact PathRel.single he
  | succ k ih =>
    intro t ht
    dsimp only [closureIter] at ht
    by_cases hfix : closureStep P (closureIter P k) = closureIter P k
    · simp only [hfix, ↓reduceIte] at ht; exact ih t ht
    · simp only [hfix, ↓reduceIte] at ht
      rcases Finset.mem_union.mp ht with ht1 | ht2
      · exact ih t ht1
      · rcases Finset.mem_biUnion.mp ht2 with ⟨⟨u, v, M₁⟩, h1, ht3⟩
        rcases Finset.mem_biUnion.mp ht3 with ⟨⟨v', w, M₂⟩, h2, ht4⟩
        dsimp only at ht4
        split_ifs at ht4 with hv
        · subst hv
          rw [Finset.mem_singleton] at ht4
          subst ht4
          obtain ⟨he, rfl⟩ := (mem_initTriples_iff P v w M₂).mp h2
          exact PathRel.trans (ih _ h1) (PathRel.single he)
        · simp at ht4

private theorem closureIter_fixed (P : CycPreProof Node) :
    closureStep P (closedTriples P) = closedTriples P := by
  let U := (Finset.univ : Finset Node) ×ˢ (Finset.univ : Finset Node) ×ˢ
    (allFormulas P ×ˢ allFormulas P ×ˢ (Finset.univ : Finset Bool)).powerset
  have hsubU : ∀ k : ℕ, closureIter P k ⊆ U := by
    intro k ⟨u, v, M⟩ hm
    have hpr := closureIter_sound P k _ hm
    exact Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_product.mpr ⟨Finset.mem_univ v,
      Finset.mem_powerset.mpr (pathRel_subset_all hpr)⟩⟩
  have hcardU : U.card = closureFuel P := by
    simp only [U, closureFuel, Finset.card_product, Finset.card_univ, Finset.card_powerset,
      Fintype.card_bool, Nat.mul_assoc]
  have hgrow : ∀ k : ℕ, closureStep P (closureIter P k) ≠ closureIter P k →
      (closureIter P k).card + 1 ≤ (closureIter P (k + 1)).card := by
    intro k hne
    have hsub := closureStep_mono P (closureIter P k)
    have hss : closureIter P k ⊂ closureStep P (closureIter P k) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
    have heq : closureIter P (k + 1) = closureStep P (closureIter P k) := by
      dsimp only [closureIter]; simp [hne]
    rw [heq]; exact Finset.card_lt_card hss
  have hstable : ∀ k : ℕ, closureStep P (closureIter P k) = closureIter P k →
      ∀ m : ℕ, closureIter P (k + m) = closureIter P k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      have : k + (m + 1) = (k + m) + 1 := by omega
      rw [this]; dsimp only [closureIter]; simp [ih, hk]
  by_contra hnot
  have hne_all : ∀ k ≤ closureFuel P, closureStep P (closureIter P k) ≠ closureIter P k := by
    intro k hk hfix
    have h := hstable k hfix (closureFuel P - k)
    rw [Nat.add_sub_of_le hk] at h
    exact hnot (by
      change closureStep P (closureIter P (closureFuel P)) = closureIter P (closureFuel P)
      rw [h, hfix])
  have hcard_ge : ∀ k ≤ closureFuel P, k ≤ (closureIter P k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := hgrow j (hne_all j (by omega))
      omega
  have hlt : closureFuel P < (closureStep P (closureIter P (closureFuel P))).card := by
    have h1 := hcard_ge (closureFuel P) le_rfl
    have h2 : (closureIter P (closureFuel P)).card <
        (closureStep P (closureIter P (closureFuel P))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨closureStep_mono P _, Ne.symm (hne_all _ le_rfl)⟩)
    omega
  have hstep_sub : closureStep P (closureIter P (closureFuel P)) ⊆ U := by
    have heq : closureIter P (closureFuel P + 1) =
        closureStep P (closureIter P (closureFuel P)) := by
      dsimp only [closureIter]; simp [closedTriples] at hnot; simp [hnot]
    rw [← heq]; exact hsubU _
  have hle : (closureStep P (closureIter P (closureFuel P))).card ≤ closureFuel P :=
    (Finset.card_le_card hstep_sub).trans (le_of_eq hcardU)
  omega

private theorem mem_closedTriples_iff (P : CycPreProof Node) (u v : Node) (M : TraceRel) :
    (u, v, M) ∈ closedTriples P ↔ PathRel P u v M := by
  constructor
  · exact fun hm ↦ closureIter_sound P (closureFuel P) _ hm
  · intro hpr
    have hinit_sub : initTriples P ⊆ closedTriples P := by
      have hmono : ∀ k : ℕ, closureIter P 0 ⊆ closureIter P k := by
        intro k
        induction k with
        | zero => exact Finset.Subset.refl _
        | succ k ih =>
          dsimp only [closureIter]
          by_cases h : closureStep P (closureIter P k) = closureIter P k
          · simp only [h, ↓reduceIte]; exact ih
          · simp only [h, ↓reduceIte]; exact ih.trans (closureStep_mono P _)
      exact hmono (closureFuel P)
    have hright_step : ∀ {a b c : Node} {M₁ : TraceRel},
        (a, b, M₁) ∈ closedTriples P → P.toGraph.edge b c →
          (a, c, compRel M₁ (edgeRel P b c)) ∈ closedTriples P := by
      intro a b c M₁ h1 hbc
      rw [← closureIter_fixed P]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b, M₁), h1, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨(b, c, edgeRel P b c),
        (mem_initTriples_iff P b c _).mpr ⟨hbc, rfl⟩, ?_⟩
      simp
    have htrans_closed : ∀ {a b c : Node} {M₁ M₂ : TraceRel},
        (a, b, M₁) ∈ closedTriples P → PathRel P b c M₂ →
          (a, c, compRel M₁ M₂) ∈ closedTriples P := by
      intro a b c M₁ M₂ h1 h2
      induction h2 generalizing a M₁ with
      | single hbc => exact hright_step h1 hbc
      | trans h2₁ h2₂ ih₁ ih₂ =>
        rw [← compRel_assoc]
        exact ih₂ (ih₁ h1)
    induction hpr with
    | single he => exact hinit_sub ((mem_initTriples_iff P _ _ _).mpr ⟨he, rfl⟩)
    | trans h₁ h₂ ih₁ _ => exact htrans_closed ih₁ h₂

private theorem reachable_iff_closed (P : CycPreProof Node) (u : Node) :
    Relation.ReflTransGen P.toGraph.edge P.toGraph.root u ↔
      u = P.toGraph.root ∨ ∃ M : TraceRel, (P.toGraph.root, u, M) ∈ closedTriples P := by
  have hgo : ∀ {a b : Node} {M : TraceRel},
      PathRel P a b M → Relation.ReflTransGen P.toGraph.edge a b := by
    intro a b M hpr
    induction hpr with
    | single he => exact .single he
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      refine Or.inr ?_
      rcases ih with rfl | ⟨M, hM⟩
      · exact ⟨edgeRel P P.toGraph.root b,
          (mem_closedTriples_iff P _ _ _).mpr (PathRel.single hab)⟩
      · exact ⟨compRel M (edgeRel P a b),
          (mem_closedTriples_iff P _ _ _).mpr
            (PathRel.trans ((mem_closedTriples_iff P _ _ _).mp hM) (PathRel.single hab))⟩
  · rintro (rfl | ⟨M, hM⟩)
    · exact .refl
    · exact hgo ((mem_closedTriples_iff P _ _ _).mp hM)

/-- Computable Boolean decider for the trace condition `P.toGraph.HasTraceCondition` via
finite transition-relation semigroup closure (`generic-calculus.tex` lines 31–34). -/
def CycPreProof.decideHasTraceCondition (P : CycPreProof Node) : Bool :=
  let T := closedTriples P
  let reach (u : Node) : Bool :=
    decide (u = P.toGraph.root ∨ ∃ t ∈ T, t.1 = P.toGraph.root ∧ t.2.1 = u)
  !decide (∃ t ∈ T,
    t.1 = t.2.1 ∧ reach t.1 = true ∧ compRel t.2.2 t.2.2 = t.2.2 ∧
      ∀ τ ∈ nodeFormulas P t.1, (τ, τ, true) ∉ t.2.2)

/-- Computable Boolean decider for cyclic proofhood `P.IsCycProofOf S`
(`generic-calculus.tex` lines 31–34). -/
def CycPreProof.decideIsCycProofOf (P : CycPreProof Node) (S : FOIDSequent) : Bool :=
  decide (P.deriv.label P.deriv.root = S) && P.decideHasTraceCondition

/-! #### Soundness and Completeness of the Ramsey Semigroup Criterion -/

private def segRel {P : CycPreProof Node} {π : ℕ → Node} (hpath : P.toGraph.IsInfPath π)
    (i : ℕ) : ℕ → TraceRel
  | 0 => edgeRel P (π i) (π (i + 1))
  | d + 1 => compRel (segRel hpath i d) (edgeRel P (π (i + d + 1)) (π (i + d + 2)))

private theorem segRel_pathRel {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (i d : ℕ) :
    PathRel P (π i) (π (i + d + 1)) (segRel hpath i d) := by
  induction d with
  | zero => exact PathRel.single (hpath i)
  | succ d ih =>
    have heq : i + (d + 1) + 1 = i + d + 2 := by omega
    rw [heq]; exact PathRel.trans ih (PathRel.single (hpath (i + d + 1)))

private theorem segRel_comp {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (i d₁ d₂ : ℕ) :
    compRel (segRel hpath i d₁) (segRel hpath (i + d₁ + 1) d₂) =
      segRel hpath i (d₁ + d₂ + 1) := by
  have hsucc (a k : ℕ) : segRel hpath a (k + 1) =
      compRel (segRel hpath a k) (edgeRel P (π (a + k + 1)) (π (a + k + 2))) := rfl
  induction d₂ with
  | zero =>
    change compRel (segRel hpath i d₁) (edgeRel P (π (i + d₁ + 1)) (π (i + d₁ + 1 + 1))) = _
    rw [hsucc i d₁]
  | succ d₂ ih =>
    have h3 : d₁ + (d₂ + 1) + 1 = (d₁ + d₂ + 1) + 1 := by omega
    have h1 : i + d₁ + 1 + d₂ + 1 = i + (d₁ + d₂ + 1) + 1 := by omega
    have h2 : i + d₁ + 1 + d₂ + 2 = i + (d₁ + d₂ + 1) + 2 := by omega
    rw [hsucc (i + d₁ + 1) d₂, h3, hsucc i (d₁ + d₂ + 1), ← compRel_assoc, ih, h1, h2]

private theorem trace_mem_segRel {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) {k : ℕ} {τ : ℕ → FOFormula}
    (htr : P.toGraph.IsTraceAlong (fun j ↦ π (k + j)) τ)
    (a d : ℕ) :
    (τ a, τ (a + d + 1), false) ∈ segRel hpath (k + a) d ∧
      ((∃ j, a ≤ j ∧ j ≤ a + d ∧
          P.toGraph.IsProgressionPoint (fun m ↦ π (k + m)) τ j) →
        (τ a, τ (a + d + 1), true) ∈ segRel hpath (k + a) d) := by
  induction d with
  | zero =>
    have hstep := htr a
    have heq1 : k + a + 1 = k + (a + 1) := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [segRel]
      rw [heq1]; exact (mem_edgeRel_false_iff P _ _ _ _).mpr hstep
    · rintro ⟨j, hj1, hj2, hpr⟩
      have hj : j = a := by omega
      subst hj
      dsimp only [segRel]; rw [heq1]
      exact (mem_edgeRel_true_iff P _ _ _ _).mpr hpr
  | succ d ih =>
    have hlast_tr := htr (a + d + 1)
    have heq1 : k + a + d + 1 = k + (a + d + 1) := by omega
    have heq2 : k + a + d + 2 = k + (a + d + 1 + 1) := by omega
    have heq3 : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [segRel]
      rw [heq1, heq2, heq3]
      exact mem_compRel_iff.mpr ⟨τ (a + d + 1), false, false, ih.1,
        (mem_edgeRel_false_iff P _ _ _ _).mpr hlast_tr, rfl⟩
    · rintro ⟨j, hj1, hj2, hpr⟩
      dsimp only [segRel]; rw [heq1, heq2, heq3]
      by_cases hjd : j ≤ a + d
      · exact mem_compRel_iff.mpr ⟨τ (a + d + 1), true, false, ih.2 ⟨j, hj1, hjd, hpr⟩,
          (mem_edgeRel_false_iff P _ _ _ _).mpr hlast_tr, rfl⟩
      · have hj : j = a + d + 1 := by omega
        subst hj
        exact mem_compRel_iff.mpr ⟨τ (a + d + 1), false, true, ih.1,
          (mem_edgeRel_true_iff P _ _ _ _).mpr hpr, rfl⟩

private theorem segRel_to_trace {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (i d : ℕ) {a b : FOFormula} {p : Bool}
    (hm : (a, b, p) ∈ segRel hpath i d) :
    ∃ σ : ℕ → FOFormula, σ 0 = a ∧ σ (d + 1) = b ∧
      (∀ t ≤ d, P.toGraph.IsEdgeTrace (π (i + t)) (π (i + t + 1)) (σ t) (σ (t + 1))) ∧
      (p = true →
        ∃ t ≤ d, P.toGraph.IsEdgeProgress (π (i + t)) (π (i + t + 1)) (σ t) (σ (t + 1))) := by
  induction d generalizing b p with
  | zero =>
    refine ⟨fun t ↦ if t = 0 then a else b, rfl, rfl, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0; simp only [Nat.add_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      cases p with
      | false => exact (mem_edgeRel_false_iff P _ _ _ _).mp hm
      | true => exact ((mem_edgeRel_true_iff P _ _ _ _).mp hm).isEdgeTrace
    · intro hp; subst hp
      exact ⟨0, le_rfl, (mem_edgeRel_true_iff P _ _ _ _).mp hm⟩
  | succ d ih =>
    rcases mem_compRel_iff.mp hm with ⟨c, p₁, p₂, hm1, hm2, hp⟩
    obtain ⟨σ₁, hs10, hs1d, hst1, hsp1⟩ := ih hm1
    let σ : ℕ → FOFormula := fun t ↦ if t ≤ d + 1 then σ₁ t else b
    have he_last : P.toGraph.IsEdgeTrace (π (i + d + 1)) (π (i + d + 2)) c b := by
      cases p₂ with
      | false => exact (mem_edgeRel_false_iff P _ _ _ _).mp hm2
      | true => exact ((mem_edgeRel_true_iff P _ _ _ _).mp hm2).isEdgeTrace
    refine ⟨σ, by simp [σ, hs10], by simp [σ], ?_, ?_⟩
    · intro t ht
      by_cases ht1 : t ≤ d
      · have h0 : t ≤ d + 1 := by omega
        have h1 : t + 1 ≤ d + 1 := by omega
        simp only [σ, h0, h1, ↓reduceIte]; exact hst1 t ht1
      · have hteq : t = d + 1 := by omega
        subst hteq
        have h1 : ¬ d + 1 + 1 ≤ d + 1 := by omega
        simp only [σ, le_rfl, h1, ↓reduceIte, hs1d]
        have heq1 : i + (d + 1) = i + d + 1 := by omega
        have heq2 : i + d + 1 + 1 = i + d + 2 := by omega
        rw [heq1, heq2]; exact he_last
    · intro hpT
      have hor : p₁ = true ∨ p₂ = true := by
        subst hpT; cases p₁ <;> cases p₂ <;> simp_all
      rcases hor with hp1 | hp2
      · obtain ⟨t, ht, hpt⟩ := hsp1 hp1
        refine ⟨t, by omega, ?_⟩
        have h0 : t ≤ d + 1 := by omega
        have h1 : t + 1 ≤ d + 1 := by omega
        simp only [σ, h0, h1, ↓reduceIte]; exact hpt
      · subst hp2
        refine ⟨d + 1, le_rfl, ?_⟩
        have h1 : ¬ d + 1 + 1 ≤ d + 1 := by omega
        simp only [σ, le_rfl, h1, ↓reduceIte, hs1d]
        have heq1 : i + (d + 1) = i + d + 1 := by omega
        have heq2 : i + d + 1 + 1 = i + d + 2 := by omega
        rw [heq1, heq2]; exact (mem_edgeRel_true_iff P _ _ _ _).mp hm2

private def pathRelSeq (P : CycPreProof Node) (ρ : ℕ → Node) : ℕ → TraceRel
  | 0 => edgeRel P (ρ 0) (ρ 1)
  | d + 1 => compRel (pathRelSeq P ρ d) (edgeRel P (ρ (d + 1)) (ρ (d + 2)))

private theorem segRel_eq_pathRelSeq {P : CycPreProof Node} {π ρ : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (start d : ℕ)
    (hagree : ∀ j ≤ d + 1, π (start + j) = ρ j) :
    segRel hpath start d = pathRelSeq P ρ d := by
  induction d with
  | zero =>
    dsimp only [segRel, pathRelSeq]
    have h0 := hagree 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, hagree 1 (by omega)]
  | succ d ih =>
    dsimp only [segRel, pathRelSeq]
    rw [ih fun j hj ↦ hagree j (by omega)]
    have h1 : π (start + d + 1) = ρ (d + 1) := by
      rw [Nat.add_assoc]; exact hagree (d + 1) (by omega)
    have h2 : π (start + d + 2) = ρ (d + 2) := by
      rw [Nat.add_assoc]; exact hagree (d + 2) (by omega)
    rw [h1, h2]

private theorem pathRel_to_cycle_path {P : CycPreProof Node} {u v : Node} {M : TraceRel}
    (h : PathRel P u v M) :
    ∃ (L : ℕ) (ρ : ℕ → Node),
      0 < L ∧ ρ 0 = u ∧ ρ L = v ∧
      (∀ i < L, P.toGraph.edge (ρ i) (ρ (i + 1))) ∧
      pathRelSeq P ρ (L - 1) = M := by
  induction h with
  | @single u v he =>
    refine ⟨1, fun i ↦ if i = 0 then u else v, Nat.one_pos, rfl, rfl, ?_, rfl⟩
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
    exact he
  | @trans u v w M₁ M₂ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, ρ₁, hL₁, hr₁0, hr₁L, he₁, hseq₁⟩ := ih₁
    obtain ⟨L₂, ρ₂, hL₂, hr₂0, hr₂L, he₂, hseq₂⟩ := ih₂
    let ρ : ℕ → Node := fun i ↦ if i ≤ L₁ then ρ₁ i else ρ₂ (i - L₁)
    have hρ_edge : ∀ i < L₁ + L₂, P.toGraph.edge (ρ i) (ρ (i + 1)) := by
      intro i hi
      by_cases h1 : i + 1 ≤ L₁
      · have h0 : i ≤ L₁ := by omega
        simp only [ρ, h0, h1, ↓reduceIte]; exact he₁ i (by omega)
      · by_cases h0 : i = L₁
        · subst i
          simp only [ρ, le_rfl, h1, ↓reduceIte, hr₁L]
          have hsub : L₁ + 1 - L₁ = 1 := by omega
          rw [hsub, ← hr₂0]; exact he₂ 0 hL₂
        · have h0' : ¬ i ≤ L₁ := by omega
          simp only [ρ, h0', h1, ↓reduceIte]
          have hsub : i + 1 - L₁ = (i - L₁) + 1 := by omega
          rw [hsub]; exact he₂ (i - L₁) (by omega)
    have hseq_pref : ∀ d ≤ L₁ - 1, pathRelSeq P ρ d = pathRelSeq P ρ₁ d := by
      intro d hd
      induction d with
      | zero =>
        dsimp only [pathRelSeq]
        have h0 : 0 ≤ L₁ := Nat.zero_le _
        have h1 : 1 ≤ L₁ := hL₁
        simp only [ρ, h0, h1, ↓reduceIte]
      | succ d ih =>
        dsimp only [pathRelSeq]
        rw [ih (by omega)]
        have h1 : d + 1 ≤ L₁ := by omega
        have h2 : d + 2 ≤ L₁ := by omega
        simp only [ρ, h1, h2, ↓reduceIte]
    have hseq_tail : ∀ d ≤ L₂ - 1,
        pathRelSeq P ρ (L₁ + d) = compRel (pathRelSeq P ρ₁ (L₁ - 1)) (pathRelSeq P ρ₂ d) := by
      intro d hd
      induction d with
      | zero =>
        have hsplit : L₁ + 0 = (L₁ - 1) + 1 := by omega
        rw [hsplit]
        dsimp only [pathRelSeq]
        rw [hseq_pref (L₁ - 1) le_rfl]
        have heq1 : L₁ - 1 + 1 = L₁ := by omega
        have heq2 : L₁ - 1 + 2 = L₁ + 1 := by omega
        have hnot : ¬ L₁ + 1 ≤ L₁ := by omega
        rw [heq1, heq2]
        simp only [ρ, le_rfl, hnot, ↓reduceIte, hr₁L]
        have hsub : L₁ + 1 - L₁ = 1 := by omega
        rw [hsub, ← hr₂0]
      | succ d ih =>
        have hsplit : L₁ + (d + 1) = (L₁ + d) + 1 := by omega
        rw [hsplit]
        dsimp only [pathRelSeq]
        rw [ih (by omega), compRel_assoc]
        have h1 : ¬ L₁ + d + 1 ≤ L₁ := by omega
        have h2 : ¬ L₁ + d + 2 ≤ L₁ := by omega
        simp only [ρ, h1, h2, ↓reduceIte]
        have hs1 : L₁ + d + 1 - L₁ = d + 1 := by omega
        have hs2 : L₁ + d + 2 - L₁ = d + 2 := by omega
        rw [hs1, hs2]
    refine ⟨L₁ + L₂, ρ, by omega, by simp [ρ, hr₁0], ?_, hρ_edge, ?_⟩
    · have hnot : ¬ L₁ + L₂ ≤ L₁ := by omega
      simp [ρ, hnot, hr₂L]
    · have hidx : L₁ + L₂ - 1 = L₁ + (L₂ - 1) := by omega
      rw [hidx, hseq_tail (L₂ - 1) le_rfl, hseq₁, hseq₂]

private theorem exists_bad_idempotent_iff_not_hasTraceCondition (P : CycPreProof Node) :
    (∃ (u : Node) (M : TraceRel),
      Relation.ReflTransGen P.toGraph.edge P.toGraph.root u ∧
      PathRel P u u M ∧ compRel M M = M ∧
      ∀ τ ∈ nodeFormulas P u, (τ, τ, true) ∉ M) ↔ ¬ P.toGraph.HasTraceCondition := by
  constructor
  · rintro ⟨u, M, hreach, hloop, hidem, hno_prog⟩ htc
    have hpre_gen : ∀ v : Node, Relation.ReflTransGen P.toGraph.edge P.toGraph.root v →
        ∃ (L₀ : ℕ) (ρ₀ : ℕ → Node),
          ρ₀ 0 = P.toGraph.root ∧ ρ₀ L₀ = v ∧
          ∀ i < L₀, P.toGraph.edge (ρ₀ i) (ρ₀ (i + 1)) := by
      intro v hv
      induction hv with
      | refl => exact ⟨0, fun _ ↦ P.toGraph.root, rfl, rfl, fun _ hi ↦ by omega⟩
      | @tail a b _ hab ih =>
        obtain ⟨L₀, ρ₀, h0, hL, he⟩ := ih
        refine ⟨L₀ + 1, fun i ↦ if i ≤ L₀ then ρ₀ i else b, by simp [h0], by simp, fun i hi ↦ ?_⟩
        by_cases h1 : i + 1 ≤ L₀
        · have h0' : i ≤ L₀ := by omega
          simp only [h0', h1, ↓reduceIte]; exact he i (by omega)
        · have hiL : i = L₀ := by omega
          subst hiL; simp only [le_rfl, h1, ↓reduceIte, hL]; exact hab
    obtain ⟨L₀, ρ₀, hρ₀0, hρ₀L, hρ₀e⟩ := hpre_gen u hreach
    obtain ⟨L, ρ, hLpos, hρ0, hρL, hρe, hρseq⟩ := pathRel_to_cycle_path hloop
    let π : ℕ → Node := fun i ↦ if i < L₀ then ρ₀ i else ρ ((i - L₀) % L)
    have hπ_root : π 0 = P.toGraph.root := by
      by_cases h0 : 0 < L₀
      · simp [π, h0, hρ₀0]
      · have hL0 : L₀ = 0 := by omega
        subst hL0; simp only [π, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.zero_mod, hρ0]
        exact hρ₀L.symm.trans hρ₀0
    have hπ_edge : P.toGraph.IsInfPath π := by
      intro i
      by_cases h1 : i + 1 < L₀
      · have h0 : i < L₀ := by omega
        simp only [π, h0, h1, ↓reduceIte]; exact hρ₀e i (by omega)
      · by_cases h0 : i < L₀
        · have hi : i + 1 = L₀ := by omega
          simp only [π, h0, h1, ↓reduceIte]
          rw [hi, Nat.sub_self, Nat.zero_mod, hρ0, ← hρ₀L, ← hi]
          exact hρ₀e i h0
        · simp only [π, h0, h1, ↓reduceIte]
          set r := (i - L₀) % L
          have hr_lt : r < L := Nat.mod_lt _ hLpos
          have hsub : i + 1 - L₀ = (i - L₀) + 1 := by omega
          rw [hsub]
          have hmod_step : ((i - L₀) + 1) % L = (r + 1) % L := by
            rw [Nat.add_mod, Nat.add_mod r 1 L, Nat.mod_mod]
          by_cases hr1 : r + 1 < L
          · rw [hmod_step, Nat.mod_eq_of_lt hr1]
            exact hρe r hr_lt
          · have hreq : r + 1 = L := by omega
            rw [hmod_step, hreq, Nat.mod_self, hρ0, ← hρL, ← hreq]
            exact hρe r hr_lt
    obtain ⟨k, τ, htr, hpr⟩ := htc π ⟨hπ_root, hπ_edge⟩
    have hblock_one : ∀ m : ℕ, segRel hπ_edge (L₀ + m * L) (L - 1) = M := by
      intro m
      rw [← hρseq]
      refine segRel_eq_pathRelSeq hπ_edge (L₀ + m * L) (L - 1) fun j hj ↦ ?_
      have hge : ¬ L₀ + m * L + j < L₀ := by omega
      simp only [π, hge, ↓reduceIte]
      have hsub : L₀ + m * L + j - L₀ = j + L * m := by
        rw [Nat.mul_comm m L]; omega
      rw [hsub, Nat.add_mul_mod_self_left]
      rcases Nat.eq_or_lt_of_le (by omega : j ≤ L) with rfl | hlt
      · rw [Nat.mod_self, hρ0, hρL]
      · rw [Nat.mod_eq_of_lt hlt]
    have hblock_many : ∀ (m r : ℕ), 0 < r → segRel hπ_edge (L₀ + m * L) (r * L - 1) = M := by
      intro m r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simpa using hblock_one m
        | succ r' =>
          have hpos : 0 < r' + 1 := Nat.succ_pos _
          have hcomp := segRel_comp hπ_edge (L₀ + m * L) ((r' + 1) * L - 1) (L - 1)
          have h1 : L₀ + m * L + ((r' + 1) * L - 1) + 1 = L₀ + (m + (r' + 1)) * L := by
            have : (r' + 1) * L ≥ 1 := Nat.mul_pos hpos hLpos
            rw [Nat.add_mul m (r' + 1) L]; omega
          have h2 : ((r' + 1) * L - 1) + (L - 1) + 1 = (r' + 2) * L - 1 := by
            have hge1 : (r' + 1) * L ≥ 1 := Nat.mul_pos hpos hLpos
            have hexp : (r' + 2) * L = (r' + 1) * L + L := by
              calc (r' + 2) * L = ((r' + 1) + 1) * L := rfl
                _ = (r' + 1) * L + 1 * L := Nat.add_mul _ _ _
                _ = (r' + 1) * L + L := by rw [Nat.one_mul]
            omega
          rw [h1, h2, ih hpos, hblock_one (m + (r' + 1)), hidem] at hcomp
          exact hcomp.symm
    let m₀ : ℕ := k + 1
    have hex_next_blk : ∀ m : ℕ, m₀ ≤ m →
        ∃ m' > m, ∃ j, (L₀ + m * L - k) ≤ j ∧ j < (L₀ + m' * L - k) ∧
          P.toGraph.IsProgressionPoint (fun i ↦ π (k + i)) τ j := by
      intro m hm
      obtain ⟨j, hj_ge, hj_pr⟩ := hpr (L₀ + m * L - k)
      let m' := m + j + 1
      have hge_j : j < L₀ + m' * L - k := by
        have hk_le : k ≤ L₀ + m * L := by
          have := Nat.le_mul_of_pos_right m₀ hLpos
          have := Nat.mul_le_mul_right L hm; omega
        have hm'L : m' * L = m * L + (j + 1) * L := by
          change (m + j + 1) * L = _
          rw [Nat.add_assoc m j 1, Nat.add_mul]
        have hj1L : j + 1 ≤ (j + 1) * L := Nat.le_mul_of_pos_right _ hLpos
        omega
      exact ⟨m', by omega, j, hj_ge, hge_j, hj_pr⟩
    let blk : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦
      if h : m₀ ≤ prev then (hex_next_blk prev h).choose else prev + 1
    have hblk_next : ∀ (n : ℕ) (hge : m₀ ≤ blk n),
        blk (n + 1) = (hex_next_blk (blk n) hge).choose := by
      intro n hge
      dsimp only [blk]
      split_ifs with h'
      · rfl
      · exact absurd hge h'
    have hblk_ge : ∀ n : ℕ, m₀ ≤ blk n := by
      intro n; induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [hblk_next n ih]
        exact le_of_lt (lt_of_le_of_lt ih (hex_next_blk (blk n) ih).choose_spec.1)
    have hblk_step : ∀ n : ℕ, blk n < blk (n + 1) ∧
        ∃ j, (L₀ + blk n * L - k) ≤ j ∧ j < (L₀ + blk (n + 1) * L - k) ∧
          P.toGraph.IsProgressionPoint (fun i ↦ π (k + i)) τ j := by
      intro n
      have hge := hblk_ge n
      rw [hblk_next n hge]
      exact (hex_next_blk (blk n) hge).choose_spec
    have hblk_strict : StrictMono blk := strictMono_nat_of_lt_succ fun n ↦ (hblk_step n).1
    let val : ℕ → FOFormula := fun n ↦ τ (L₀ + blk n * L - k)
    have hval_mem : ∀ n : ℕ, val n ∈ nodeFormulas P u := by
      intro n
      have hge := hblk_ge n
      have hk_le : k ≤ L₀ + blk n * L := by
        have := Nat.le_mul_of_pos_right m₀ hLpos
        have := Nat.mul_le_mul_right L hge; omega
      have hstep := htr (L₀ + blk n * L - k)
      rcases hstep with ⟨app, tag, happ, -, hst⟩
      have hmem := (RuleApp.stepTrace_mem hst).1
      have hπeq : π (k + (L₀ + blk n * L - k)) = u := by
        rw [Nat.add_sub_of_le hk_le]
        have hnot : ¬ L₀ + blk n * L < L₀ := by omega
        simp only [π, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hρ0]
      dsimp only at happ
      rw [hπeq] at happ
      obtain ⟨hconc, -, -⟩ := P.toGraph.valid_step u app happ
      dsimp only [val, nodeFormulas]; rwa [← hconc]
    have hex_dup : ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ val n₁ = val n₂ := by
      have hcard : (Finset.range ((nodeFormulas P u).card + 1)).card > (nodeFormulas P u).card := by
        simp
      have hmaps : ∀ n ∈ Finset.range ((nodeFormulas P u).card + 1), val n ∈ nodeFormulas P u :=
        fun n _ ↦ hval_mem n
      obtain ⟨n₁, _, n₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨n₁, n₂, hlt, heq⟩
      · exact ⟨n₂, n₁, hgt, heq.symm⟩
    obtain ⟨n₁, n₂, hnlt, hval_eq⟩ := hex_dup
    have hge1 := hblk_ge n₁
    have hk_le1 : k ≤ L₀ + blk n₁ * L := by
      have := Nat.le_mul_of_pos_right m₀ hLpos
      have := Nat.mul_le_mul_right L hge1; omega
    have hblk_lt : blk n₁ < blk n₂ := hblk_strict hnlt
    set r := blk n₂ - blk n₁
    have hr_pos : 0 < r := by omega
    have htr_mem := (trace_mem_segRel hπ_edge htr (L₀ + blk n₁ * L - k) (r * L - 1)).2
    have hadd_eq : k + (L₀ + blk n₁ * L - k) = L₀ + blk n₁ * L := Nat.add_sub_of_le hk_le1
    have hend_eq : (L₀ + blk n₁ * L - k) + (r * L - 1) + 1 = L₀ + blk n₂ * L - k := by
      have hrL : r * L ≥ 1 := Nat.mul_pos hr_pos hLpos
      have hmul : blk n₁ * L + r * L = blk n₂ * L := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hblk_lt)]
      omega
    obtain ⟨j, hj1, hj2, hj_pr⟩ := (hblk_step n₁).2
    have hj_le : j ≤ (L₀ + blk n₁ * L - k) + (r * L - 1) := by
      have hle2 : blk (n₁ + 1) ≤ blk n₂ := hblk_strict.monotone (Nat.succ_le_of_lt hnlt)
      have hmul2 : blk (n₁ + 1) * L ≤ blk n₂ * L := Nat.mul_le_mul_right L hle2
      omega
    have hmem_seg := htr_mem ⟨j, hj1, hj_le, hj_pr⟩
    rw [hadd_eq, hend_eq, hblock_many (blk n₁) r hr_pos] at hmem_seg
    exact hno_prog (val n₁) (hval_mem n₁) (by simpa [val, hval_eq] using hmem_seg)
  · intro hnot
    simp only [InfDerivation.HasTraceCondition, not_forall, not_exists] at hnot
    obtain ⟨π, hbr, hno_tr⟩ := hnot
    let MSet : Finset TraceRel :=
      (allFormulas P ×ˢ allFormulas P ×ˢ (Finset.univ : Finset Bool)).powerset
    let Palette := Node × Node × { M : TraceRel // M ∈ MSet }
    have : Nonempty Palette :=
      ⟨(P.toGraph.root, P.toGraph.root, ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)⟩
    let col : { e : Finset ℕ // e.card = 2 } → Palette := fun ⟨e, he⟩ ↦
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      let i := e.min' hne
      let j := e.max' hne
      let M := segRel hbr.2 i (j - i - 1)
      (π i, π j, ⟨M, Finset.mem_powerset.mpr (pathRel_subset_all (segRel_pathRel hbr.2 i _))⟩)
    obtain ⟨Y, ⟨u, v, ⟨M, _⟩⟩, hYinf, hmono⟩ :=
      Finset.exists_infinite_isUniformMono_univ 2 col
    have hcol_pair : ∀ {a b : ℕ}, a ∈ Y → b ∈ Y → a < b →
        π a = u ∧ π b = v ∧ segRel hbr.2 a (b - a - 1) = M := by
      intro a b ha hb hab
      let e : Finset ℕ := {a, b}
      have hne : a ≠ b := Nat.ne_of_lt hab
      have hcard : e.card = 2 := Finset.card_pair hne
      have heY : e ∈ Finset.kSubsets Y 2 := by
        rw [Finset.mem_kSubsets]
        refine ⟨?_, hcard⟩
        intro x hx; simp only [e, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hc := Finset.forall_subset_isUniformMono_iff.mp hmono e hcard heY
      have hmin : e.min' (Finset.card_pos.mp (by omega)) = a := by
        apply le_antisymm
        · exact Finset.min'_le _ a (Finset.mem_insert_self _ _)
        · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hx']; exact Nat.le_of_lt hab
      have hmax : e.max' (Finset.card_pos.mp (by omega)) = b := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.le_of_lt hab
          · rw [Finset.mem_singleton.mp hx']
        · exact Finset.le_max' _ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg (fun p : Palette ↦ p.2.1) hc
      have h3 := congrArg (fun p : Palette ↦ p.2.2.1) hc
      dsimp only [col] at h1 h2 h3
      rw [hmin] at h1; rw [hmax] at h2; rw [hmin, hmax] at h3
      exact ⟨h1, h2, h3⟩
    have hex_gt : ∀ n : ℕ, ∃ m ∈ Y, n < m := fun n ↦ by
      by_contra h
      push Not at h
      exact hYinf ((Set.finite_le_nat n).subset h)
    let idx : ℕ → ℕ := Nat.rec (hYinf.nonempty.some) fun _ prev ↦ (hex_gt prev).choose
    have hidx_mem : ∀ n : ℕ, idx n ∈ Y := by
      intro n; cases n with
      | zero => exact hYinf.nonempty.some_mem
      | succ m => exact (hex_gt (idx m)).choose_spec.1
    have hidx_lt : ∀ n : ℕ, idx n < idx (n + 1) := fun n ↦ (hex_gt (idx n)).choose_spec.2
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ hidx_lt
    have hlt01 : idx 0 < idx 1 := hidx_lt 0
    have hlt12 : idx 1 < idx 2 := hidx_lt 1
    have h01 := hcol_pair (hidx_mem 0) (hidx_mem 1) hlt01
    have h12 := hcol_pair (hidx_mem 1) (hidx_mem 2) hlt12
    have h02 := hcol_pair (hidx_mem 0) (hidx_mem 2) (lt_trans hlt01 hlt12)
    have huv : u = v := h12.1.symm.trans h01.2.1
    subst huv
    have hreach : Relation.ReflTransGen P.toGraph.edge P.toGraph.root u := by
      rw [← h01.1]
      have hgo : ∀ m : ℕ, Relation.ReflTransGen P.toGraph.edge P.toGraph.root (π m) := by
        intro m; induction m with
        | zero => rw [hbr.1]
        | succ m ih => exact .tail ih (hbr.2 m)
      exact hgo (idx 0)
    have hloop : PathRel P u u M := by
      have hpr := segRel_pathRel hbr.2 (idx 0) (idx 1 - idx 0 - 1)
      have hidx_eq : idx 0 + (idx 1 - idx 0 - 1) + 1 = idx 1 := by omega
      rw [hidx_eq, h01.1, h01.2.1, h01.2.2] at hpr
      exact hpr
    have hidem : compRel M M = M := by
      have hcomp := segRel_comp hbr.2 (idx 0) (idx 1 - idx 0 - 1) (idx 2 - idx 1 - 1)
      have h1 : idx 0 + (idx 1 - idx 0 - 1) + 1 = idx 1 := by omega
      have h2 : (idx 1 - idx 0 - 1) + (idx 2 - idx 1 - 1) + 1 = idx 2 - idx 0 - 1 := by omega
      rw [h1, h2, h01.2.2, h12.2.2, h02.2.2] at hcomp
      exact hcomp
    refine ⟨u, M, hreach, hloop, hidem, fun τ₀ _ hprog ↦ ?_⟩
    have hseg_ex : ∀ n : ℕ,
        ∃ σ : ℕ → FOFormula, σ 0 = τ₀ ∧ σ (idx (n + 1) - idx n) = τ₀ ∧
          (∀ t < idx (n + 1) - idx n,
            P.toGraph.IsEdgeTrace (π (idx n + t)) (π (idx n + t + 1)) (σ t) (σ (t + 1))) ∧
          ∃ t < idx (n + 1) - idx n,
            P.toGraph.IsEdgeProgress (π (idx n + t)) (π (idx n + t + 1)) (σ t) (σ (t + 1)) := by
      intro n
      have hlt := hidx_lt n
      have hcol := (hcol_pair (hidx_mem n) (hidx_mem (n + 1)) hlt).2.2
      obtain ⟨σ, hs0, hsd, hst, hsp⟩ :=
        segRel_to_trace hbr.2 (idx n) (idx (n + 1) - idx n - 1) (hcol.symm ▸ hprog)
      have hlen : idx (n + 1) - idx n - 1 + 1 = idx (n + 1) - idx n := by omega
      rw [hlen] at hsd
      obtain ⟨t, ht, hpt⟩ := hsp rfl
      exact ⟨σ, hs0, hsd, fun t' ht' ↦ hst t' (by omega), t, by omega, hpt⟩
    let segOf (n : ℕ) : ℕ → FOFormula := (hseg_ex n).choose
    have hseg_spec (n : ℕ) := (hseg_ex n).choose_spec
    have hseg_zero (k : ℕ) : segOf k 0 = τ₀ := (hseg_spec k).1
    have hseg_end (k : ℕ) : segOf k (idx (k + 1) - idx k) = τ₀ := (hseg_spec k).2.1
    have hex_blk : ∀ m : ℕ, ∃ n : ℕ, idx n ≤ idx 0 + m ∧ idx 0 + m < idx (n + 1) := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp, by simpa using hidx_lt 0⟩
      | succ m ih =>
        obtain ⟨n, h1, h2⟩ := ih
        by_cases h3 : idx 0 + (m + 1) < idx (n + 1)
        · exact ⟨n, by omega, h3⟩
        · exact ⟨n + 1, by omega, by have := hidx_lt (n + 1); omega⟩
    let blkOf (m : ℕ) : ℕ := (hex_blk m).choose
    have hblkOf_spec (m : ℕ) :
        idx (blkOf m) ≤ idx 0 + m ∧ idx 0 + m < idx (blkOf m + 1) := (hex_blk m).choose_spec
    have hblkOf_eq : ∀ {m n : ℕ}, idx n ≤ idx 0 + m → idx 0 + m < idx (n + 1) →
        blkOf m = n := by
      intro m n h1 h2
      rcases lt_trichotomy (blkOf m) n with hlt | heq | hgt
      · have hle : blkOf m + 1 ≤ n := by omega
        have := hidx_strict.monotone hle
        have := (hblkOf_spec m).2; omega
      · exact heq
      · have hle : n + 1 ≤ blkOf m := by omega
        have := hidx_strict.monotone hle
        have := (hblkOf_spec m).1; omega
    let τ : ℕ → FOFormula := fun m ↦ segOf (blkOf m) (idx 0 + m - idx (blkOf m))
    refine hno_tr (idx 0) τ ⟨?_, ?_⟩
    · intro m
      set n := blkOf m
      have hns : idx n ≤ idx 0 + m ∧ idx 0 + m < idx (n + 1) := hblkOf_spec m
      set t := idx 0 + m - idx n
      have ht_lt : t < idx (n + 1) - idx n := by omega
      have hstep := (hseg_spec n).2.2.1 t ht_lt
      have heq_pos : idx n + t = idx 0 + m := Nat.add_sub_of_le hns.1
      have hnext_val : τ (m + 1) = segOf n (t + 1) := by
        by_cases hlast : idx 0 + m + 1 = idx (n + 1)
        · have hb1 : blkOf (m + 1) = n + 1 :=
            hblkOf_eq (by omega) (by have hlt1 := hidx_lt (n + 1); omega)
          dsimp only [τ]
          rw [hb1]
          have hz : idx 0 + (m + 1) - idx (n + 1) = 0 := by omega
          have he : t + 1 = idx (n + 1) - idx n := by omega
          rw [hz, he, hseg_zero (n + 1), hseg_end n]
        · have hb1 : blkOf (m + 1) = n := hblkOf_eq (by omega) (by omega)
          dsimp only [τ]
          rw [hb1]
          have hs : idx 0 + (m + 1) - idx n = t + 1 := by omega
          rw [hs]
      change P.toGraph.IsEdgeTrace (π (idx 0 + m)) (π (idx 0 + (m + 1))) (τ m) (τ (m + 1))
      rw [hnext_val]
      have hnext_idx : idx 0 + (m + 1) = idx n + t + 1 := by omega
      rw [← heq_pos, hnext_idx]
      exact hstep
    · intro m₀
      have hge_idx : ∃ n : ℕ, idx 0 + m₀ ≤ idx n :=
        ⟨idx 0 + m₀, hidx_strict.id_le _⟩
      obtain ⟨n, hn_ge⟩ := hge_idx
      obtain ⟨t, ht_lt, hpt⟩ := (hseg_spec n).2.2.2
      have hidx0_le : idx 0 ≤ idx n := hidx_strict.monotone (Nat.zero_le n)
      let m := idx n - idx 0 + t
      have hm_ge : m₀ ≤ m := by omega
      have hm_eq : idx 0 + m = idx n + t := by omega
      have hbm : blkOf m = n := hblkOf_eq (by omega) (by omega)
      have hτm : τ m = segOf n t := by
        dsimp only [τ]; rw [hbm]; congr 1; omega
      have hτm1 : τ (m + 1) = segOf n (t + 1) := by
        by_cases hlast : idx n + t + 1 = idx (n + 1)
        · have hb1 : blkOf (m + 1) = n + 1 :=
            hblkOf_eq (by omega) (by have hlt1 := hidx_lt (n + 1); omega)
          dsimp only [τ]; rw [hb1]
          have hz : idx 0 + (m + 1) - idx (n + 1) = 0 := by omega
          have he : t + 1 = idx (n + 1) - idx n := by omega
          rw [hz, he, hseg_zero (n + 1), hseg_end n]
        · have hb1 : blkOf (m + 1) = n := hblkOf_eq (by omega) (by omega)
          dsimp only [τ]; rw [hb1]; congr 1; omega
      refine ⟨m, hm_ge, ?_⟩
      change P.toGraph.IsEdgeProgress (π (idx 0 + m)) (π (idx 0 + (m + 1))) (τ m) (τ (m + 1))
      rw [hτm, hτm1, hm_eq]
      have hnext_idx : idx 0 + (m + 1) = idx n + t + 1 := by omega
      rw [hnext_idx]; exact hpt

/-- Soundness and completeness of `CycPreProof.decideHasTraceCondition`. -/
theorem CycPreProof.decideHasTraceCondition_eq_true_iff (P : CycPreProof Node) :
    P.decideHasTraceCondition = true ↔ P.toGraph.HasTraceCondition := by
  have hbad :
      (∃ t ∈ closedTriples P,
        t.1 = t.2.1 ∧
        decide (t.1 = P.toGraph.root ∨
          ∃ s ∈ closedTriples P, s.1 = P.toGraph.root ∧ s.2.1 = t.1) = true ∧
        compRel t.2.2 t.2.2 = t.2.2 ∧
        ∀ τ ∈ nodeFormulas P t.1, (τ, τ, true) ∉ t.2.2) ↔
      ¬ P.toGraph.HasTraceCondition := by
    rw [← exists_bad_idempotent_iff_not_hasTraceCondition P]
    simp only [decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨u, v, M, hmT, rfl, hreach, hidem, hno⟩
      refine ⟨u, M, (reachable_iff_closed P u).mpr ?_, (mem_closedTriples_iff P u u M).mp hmT,
        hidem, hno⟩
      rcases hreach with rfl | ⟨a, b, M', hM', rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨M', hM'⟩
    · rintro ⟨u, M, hreach, hloop, hidem, hno⟩
      refine ⟨u, u, M, (mem_closedTriples_iff P u u M).mpr hloop, rfl, ?_, hidem, hno⟩
      rcases (reachable_iff_closed P u).mp hreach with rfl | ⟨M', hM'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨P.toGraph.root, u, M', hM', rfl, rfl⟩
  simp only [CycPreProof.decideHasTraceCondition, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [hbad, not_not]

/-- Soundness and completeness of `CycPreProof.decideIsCycProofOf`. -/
theorem CycPreProof.decideIsCycProofOf_eq_true_iff (P : CycPreProof Node) (S : FOIDSequent) :
    P.decideIsCycProofOf S = true ↔ P.IsCycProofOf S := by
  cases S
  simp only [CycPreProof.decideIsCycProofOf, Bool.and_eq_true, decide_eq_true_eq,
    P.decideHasTraceCondition_eq_true_iff, CycPreProof.IsCycProofOf]

/-- Computable decidability of the trace condition for cyclic pre-proofs
(`generic-calculus.tex` lines 31–34). -/
def decidableHasTraceCondition (P : CycPreProof Node) :
    Decidable P.toGraph.HasTraceCondition :=
  decidable_of_iff (P.decideHasTraceCondition = true) P.decideHasTraceCondition_eq_true_iff

/-- Computable decidability of cyclic proofhood (`generic-calculus.tex` lines 31–34): it is
decidable whether a cyclic pre-proof `P` is a cyclic proof of a sequent `S`. -/
def decidableIsCycProof (P : CycPreProof Node) (S : FOIDSequent) :
    Decidable (P.IsCycProofOf S) :=
  decidable_of_iff (P.decideIsCycProofOf S = true) (P.decideIsCycProofOf_eq_true_iff S)

end MonoidClosure

end Decidability

end Papers.arxiv_2609_26337
