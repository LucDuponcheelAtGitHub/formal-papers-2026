# *An Infinitary and a Cyclic Sequent Calculus for Non-Monotone Inductive Definitions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Infinitary and a Cyclic Sequent Calculus for Non-Monotone Inductive Definitions*
- **Author(s)**: Robbe Van den Eede
- **Copyright**: \Copyright{Robbe Van den Eede}
- **Source**: https://arxiv.org/abs/2609.26337 (`arXiv:2609.26337v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2609.26337v1` (`csl-inf-proofs.tex` and its 15 active `\input` files up to `\end{document}`), exported through [Papers/arxiv_2609_26337/](Papers/arxiv_2609_26337/) inside `namespace Papers.arxiv_2609_26337`.

All theorems, definitions, examples, and counterexample constructions are verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Decidability of cyclic proofhood (`CyclicDecidability.lean`) uses the constructive infinite Ramsey theorem (`PaperLib.Combinatorics.Ramsey.InfiniteRamsey`) alongside Mathlib order, ordinal, set, and finite-type infrastructure.

Three formal edge cases found during formalization in the literal definitions of `arXiv:2609.26337v1` (unindexed set-sequent derivations, literal rule-head search schedules, and omitted induction-hypothesis freshness in `(ind)`) are both explicitly counterexemplified as standalone theorems and repaired cleanly in the main calculus, and one syntactic generalization of positive rule bodies (`FOFormula.IsPositiveBody`) is documented; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Purpose |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2609_26337/Defs.lean) | Syntax (`PredSym`, `FuncSym`, `FOTerm`, `FOFormula`, `DefRule`, `FOIDDef`, `FOIDFormula`), capture-avoiding `simulSubst`, three-valued Kleene evaluation, well-founded inductions (`IsRefinement`, `IsWfInduction`, `IsTerminalWfInduction`, `IsWfModel`). |
| [KleeneEvaluation.lean](Papers/arxiv_2609_26337/KleeneEvaluation.lean) | Positivity and stratification (`FOIDDef.isStratified_of_isPositive`), `evenDef` (`evenDef_not_isPositive`, `evenDef_not_isStratified`), Kleene precision/truth monotonicity. |
| [WellFoundedSemantics.lean](Papers/arxiv_2609_26337/WellFoundedSemantics.lean) | Appendix A: properties of well-founded inductions, Denecker–Vennekens existence/uniqueness (`exists_terminalWfInduction`, `existsUnique_wfModel`), totality of stratified/positive definitions, standard (`natEvenContext`) and stationary (`stationaryEvenContext`) models of `evenDef`. |
| [ProofTheory/Defs.lean](Papers/arxiv_2609_26337/ProofTheory/Defs.lean) | Proof-theoretic carriers: `FOIDSequent`, `SCFORule`, `PremTag`, `RuleApp`, `InfDerivation`, `CycPreProof`, `GenericLogic`, `GenPreProof`, `GenTraceCriteria`, `DerivationHom`, `TraceManifold`, `InductionOrder`, `OrderedTraceManifold`, `Fact`, `JustDerives`, `Justification`, `IndHyp`, `IndRuleInstance`, `FinitaryProves`. |
| [Justifications.lean](Papers/arxiv_2609_26337/Justifications.lean) | Appendix C: domain-extended evaluation over $\Sigma^{C_D}$, infinite-branch atomicity, concrete justification examples (`evenTwoJust`, `reachNegJust`, `reachPosJust`), well-founded model characterization `prop_wf_sem_just`. |
| [Soundness.lean](Papers/arxiv_2609_26337/Soundness.lean) | Section 5 & Appendix B.1: soundness of `GenTraceCriteria`, instantiation of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ in $\mathrm{SC}^\infty$ (`prop_instance_generic_inf_calculus`), `thm_soundness_inf`, `thm_soundness_cyc`, empty-sequent non-totality (`not_isTotalInContext_of_emptySequent_isWfValid`), and `unindexed_set_sequent_soundness_counterexample`. |
| [TraceManifolds.lean](Papers/arxiv_2609_26337/TraceManifolds.lean) | Appendix B.3: structural connectivity counterexample (`structLe_not_antisymm`, `structLe_not_trans`), equivalence of trace manifolds and ordered trace manifolds (`prop_traceManifold_iff_orderedTraceManifold`), and soundness (`thm_traceManifold_sound`, `thm_orderedTraceManifold_sound`). |
| [CycleNormalization.lean](Papers/arxiv_2609_26337/CycleNormalization.lean) | Section 5 & Appendix B.2: tree unraveling (`CycPreProof.treeUnraveling`, `prop_treeUnraveling_isInfProof`), equivalence via invertible derivation homomorphisms (`CycPreProof.Equiv`), and cycle normalization with the $n^{2^{n/2}}$ node bound (`thm_cycle_normalization`). |
| [EqLStepDecider.lean](Papers/arxiv_2609_26337/EqLStepDecider.lean) | Computable structural-inversion and variable-normalization decider (`decideEqLStepAny`, `decideEqLStepAny_eq_true_iff`) for existentially quantified `(=L)` trace pairs. |
| [CyclicDecidability.lean](Papers/arxiv_2609_26337/CyclicDecidability.lean) | Section 5: constructive Ramsey decidability of the cyclic trace condition and cyclic proofhood (`decidableHasTraceCondition`, `decidableIsCycProof`). |
| [SearchTree.lean](Papers/arxiv_2609_26337/SearchTree.lean) | Section 6 & Appendix D: fair proof-search schedules (`ScheduleElem`, `exists_fair_schedule`), parameterized search tree `searchTree` for arbitrary `AllowCut`, untraceable branches, and limit contexts. |
| [Completeness.lean](Papers/arxiv_2609_26337/Completeness.lean) | Appendix D: limit-sequent partition (`prop_limit_sequent_partition`), term congruence (`prop_equiv_relation`), interchange lemma (`lem_interchange_equivalent_terms`), quotient countermodel (`countermodel`, `prop_eval_term_eq_quot`, `prop_cnt_fo_forms`), and `DomFOCorr`. |
| [CompletenessTheorems.lean](Papers/arxiv_2609_26337/CompletenessTheorems.lean) | Section 6 & Appendix D: good limit justifications (`prop_cnt_models_defs`), `thm_completeness`, and `thm_soundness_and_completeness_inf`. |
| [CompletenessErratum.lean](Papers/arxiv_2609_26337/CompletenessErratum.lean) | Standalone counterexample showing failure of literal rule-head search schedules (`literal_def26_schedule_counterexample`). |
| [CutElimination.lean](Papers/arxiv_2609_26337/CutElimination.lean) | Section 7: elementary-cut completeness (`thm_ec_completeness`), cut-restriction (`thm_cut_restriction`), cut-free completeness (`thm_cut_free_completeness`), and cut-elimination (`thm_cut_elimination`). |
| [OpenCyclicDerivations.lean](Papers/arxiv_2609_26337/OpenCyclicDerivations.lean) | Section 8 & Appendix E: open cyclic derivations (`CycDerivableFrom`), bud grafting (`CycDerivableFrom.trans`), bud-free finitary $\mathrm{SC}_{\mathrm{FO}}$-derivability (`PureFOProves`), and $\alpha$-equivalence machinery (`AlphaEquiv`). |
| [CalculusRelations.lean](Papers/arxiv_2609_26337/CalculusRelations.lean) | Section 8 & Appendix E: cyclic derivability of polarized IH replacements (`finitary_polar_replacement_derivable`), `lem_ind_derivable_in_cyc`, `thm_ind_thm_is_cyc_thm`, and `thm_soundness_finitary`. |
| [FinitaryErratum.lean](Papers/arxiv_2609_26337/FinitaryErratum.lean) | Standalone counterexample showing failure of cyclic derivability and finitary soundness without $\mathrm{IH}_Q$-freshness in `(ind)` (`unguarded_ind_not_derivable_in_cyc`, `unguarded_ind_soundness_counterexample`). |
| [Examples.lean](Papers/arxiv_2609_26337/Examples.lean) | Sections 1–3: concrete inductive definitions (`natDef`, `evenOddDef`, `doubleDef`, `loopDef`, `liarDef`, `choiceDef`), finite proof that $\lnot \mathit{Even}(\mathsf{succ}(\mathsf{zero}))$ (`oneNotEvenDeriv_isInfProof`), and unsound loop pre-proof (`badLoopPreProof_not_hasTraceCondition`, `badLoopSequent_not_isInfProvable`). |
| [CyclicExamples.lean](Papers/arxiv_2609_26337/CyclicExamples.lean) | Sections 4 & 7: non-cycle-normal cyclic proof for the liar definition (`liarCycProof_isCycProof`, `liarCycProof_not_isInCycleNormalForm`), cycle-normal cyclic proof for the choice definition (`choiceCycProof_isCycProof`, `choiceCycProof_isInCycleNormalForm`), and impossibility of cut-free empty-sequent proofs (`emptySequent_not_isCutFreeInfProvable`, `liarSequent_provable_and_not_cutFreeProvable`). |
| [InfiniteExamples.lean](Papers/arxiv_2609_26337/InfiniteExamples.lean) | Sections 3–4: cyclic proofs and tree-unraveled infinitary proofs for $\mathit{Nat}(n) \vdash \mathit{Even}(n), \mathit{Odd}(n)$ (`cycProofNatEvenOdd_isCycProof`, `infProofNatEvenOdd_isInfProof`) and $\mathit{Even}(n) \vdash \mathit{Double}(n)$ (`cycProofEvenImpliesDouble_isCycProof`, `infProofEvenImpliesDouble_isInfProof`). |

## Paper Claim & Declaration Map

| Paper Location | Paper Statement / Construction | Lean Declaration(s) |
| :--- | :--- | :--- |
| `foid.tex` (Section 2.1: Definition of definitions, Positivity, Stratification) | Definitional rules, positive/stratified definitions | `DefRule`, `FOIDDef`, `FOIDDef.IsPositive`, `FOIDDef.IsStratified`, `FOIDDef.isStratified_of_isPositive` |
| `foid.tex` (Section 2.1: Example of `Even`) | Non-monotone, non-stratified even definition | `evenDef`, `evenDef_not_isPositive`, `evenDef_not_isStratified` |
| `app-well-founded-semantics.tex` (Appendix A: Refinements, Well-Founded Induction, Properties) | Refinements and transfinite well-founded inductions | `IsRefinement`, `IsWfInduction`, `IsRefinement.leP`, `IsWfInduction.leP_of_le`, `IsWfInduction.eval_preserved_of_le`, `IsWfInduction.single_atom_refinement` |
| `app-well-founded-semantics.tex` (Appendix A: Theorem A.4, Totality, Even example) | Terminal induction existence/uniqueness; totality for stratified/positive defs; standard vs. stationary $\mathit{Even}$ | `exists_terminalWfInduction`, `unique_terminalWfInduction_limit`, `existsUnique_wfModel`, `FOIDDef.isTotal_of_isStratified`, `FOIDDef.isTotal_of_isPositive`, `wfModel_evenDef_nat`, `wfModel_evenDef_stationary`, `evenDef_not_isTotal` |
| `infinite-proofs.tex` (Figure 1: `SC_FO`, Definitions of infinitary derivation and trace) | Rules, derivations, traces, trace condition, infinitary proofs | `SCFORule`, `PremTag`, `RuleApp`, `InfDerivation`, `InfDerivation.IsPreProof`, `InfDerivation.IsTraceAlong`, `InfDerivation.HasTraceCondition`, `InfDerivation.IsInfProofOf` |
| `infinite-proofs.tex` (Section 3: Examples $\lnot\mathit{Even}(1)$, bad pre-proof, `Nat`/`Even`/`Odd`, `Even`/`Double`) | Concrete infinitary proofs and bad loop pre-proof | `oneNotEvenDeriv_isInfProof`, `badLoopPreProof_not_hasTraceCondition`, `badLoopSequent_not_isInfProvable`, `infProofNatEvenOdd_isInfProof`, `infProofEvenImpliesDouble_isInfProof` |
| `cyclic-proofs.tex` (Section 4: Cyclic Proofs; Examples: Liar and Choice) | Cyclic pre-proofs/proofs, cyclic examples, non-totality of liar/choice | `CycPreProof`, `CycPreProof.IsCycProofOf`, `cycProofNatEvenOdd_isCycProof`, `cycProofEvenImpliesDouble_isCycProof`, `liarCycProof_isCycProof`, `liarDef_not_isTotalInContext`, `choiceCycProof_isCycProof`, `choiceDef_not_isTotalInContext` |
| `generic-calculus.tex` (Theorem 5.1: Soundness), `app-generic-calculuc.tex` (Appendix B.1: Generalized Trace, Proposition B.2) | Generic calculus $\mathrm{SC}^\infty$, instantiation of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$, soundness | `GenTraceCriteria`, `GenTraceCriteria.soundness`, `foidGenTraceCriteria`, `prop_instance_generic_inf_calculus`, `thm_soundness_inf`, `thm_soundness_cyc`, `thm_soundness` |
| `generic-calculus.tex` (Section 5: Theorem 5.2, Decidability) | Decidability of cyclic proofhood | `decidableHasTraceCondition`, `decidableIsCycProof` |
| `app-generic-calculuc.tex` (Appendix B.2: Proposition B.6, Theorem B.8, Cycle Normalization) | Tree unraveling, equivalence, cycle normal form, $n^{2^{n/2}}$ bound | `CycPreProof.treeUnraveling`, `prop_treeUnraveling_isInfProof`, `CycPreProof.Equiv`, `thm_cycle_normalization` |
| `app-generic-calculuc.tex` (Appendix B.3: Theorems B.13, B.17, Proposition B.16, Trace Manifolds) | Basic cycles, structural connectivity, trace manifolds, induction orders, equivalence, soundness | `CycPreProof.StructLe`, `CycPreProof.IsWeaklyStructConnected`, `InductionOrder`, `structLe_not_antisymm`, `structLe_not_trans`, `TraceManifold`, `OrderedTraceManifold`, `prop_traceManifold_iff_orderedTraceManifold`, `thm_traceManifold_sound`, `thm_orderedTraceManifold_sound` |
| `app-justifications.tex` (Appendix C: Definitions of Facts and Justifications, Proposition C.9) | Facts, justifications, examples (Figures 2–4), well-founded semantics characterization | `Fact`, `JustDerives`, `Justification`, `Justification.IsGood`, `evenTwoJust`, `reachNegJust`, `reachPosJust`, `prop_wf_sem_just` |
| `completeness.tex` (Theorem 6.1: Completeness), `app-completeness.tex` (Appendix D: Search Tree through Proposition D.10) | Fair schedule, search tree, limit partition, term congruence, countermodel $\mathcal{I}_\omega$, completeness | `ScheduleElem`, `exists_fair_schedule`, `searchTree`, `prop_limit_sequent_partition`, `lem_interchange_equivalent_terms`, `prop_equiv_relation`, `prop_eval_term_eq_quot`, `prop_cnt_fo_forms`, `prop_cnt_models_defs`, `thm_completeness`, `thm_soundness_and_completeness_inf` |
| `cut-elimination.tex` (Theorems 7.1, 7.2, 7.4, 7.5: Cut-Free Completeness, Cut-Elimination, EC-Completeness, Cut-Restriction) | Empty-sequent cut-free impossibility; cut-free completeness & cut-elimination (positive); EC-completeness & cut-restriction (stratified) | `emptySequent_not_isCutFreeInfProvable`, `liarSequent_provable_and_not_cutFreeProvable`, `thm_cut_free_completeness`, `thm_cut_elimination`, `thm_ec_completeness`, `thm_cut_restriction` |
| `relation-finitary-cyclic.tex` (Lemma 8.1, Theorem 8.2), `app-relation.tex` (Appendix E) | Finitary $\mathrm{SC}_{\mathrm{FO(ID)}}$ `(ind)` rule, cyclic derivability, finitary-to-cyclic inclusion and soundness | `IndHyp`, `IndRuleInstance`, `FOIDSequent.IsFinitaryProvable`, `finitary_polar_replacement_derivable`, `lem_ind_derivable_in_cyc`, `thm_ind_thm_is_cyc_thm`, `thm_soundness_finitary` |

## Formalization Notes

This document records three mathematical subtleties and one syntactic generalization identified while formalizing Robbe Van den Eede's preprint *An Infinitary and a Cyclic Sequent Calculus for Non-Monotone Inductive Definitions* (`arXiv:2609.26337v1`). In the first three cases, the literal definition in `arXiv:2609.26337v1` admits a formalized counterexample under the paper's standing assumptions, and a minimal refinement restores all downstream theorems faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the fourth records the exact scope of positive rule bodies (`FOFormula.IsPositiveBody`).

---

### 1. Unindexed Set-Sequent Derivations (`infinite-proofs.tex`, `app-generic-calculuc.tex`)

### Source Location
- `infinite-proofs.tex`: Definition of infinitary derivation (lines 187–199) and Definition of trace (lines 207–227).
- `app-generic-calculuc.tex`: Proposition B.2 (lines 42–283).

### Issue
In `arXiv:2609.26337v1`, sequents $\Phi, \Gamma \vdash \Delta$ treat $\Gamma$ and $\Delta$ as finite sets, while a derivation $(N, E, r, \lambda, \rho)$ assigns to each non-bud node $n$ only a rule name $\rho(n)$ and requires $\{\lambda(m) \mid (n, m) \in E\}$ to equal the set of premise sequents of some instance of $\rho(n)$. Moreover, trace progression along an edge $(n, m)$ depends on knowing which concrete rule application and premise branch produced $\lambda(m)$ (e.g., distinct rules in `(case)` whose auxiliary bodies coincide modulo set absorption, or distinct `(subst)` parameters collapsing identical sequents). Without branch indices, an edge whose child sequent also arises from a non-progressing rule branch—or from one of two rules in `(case)` where only the other branch progresses the formula—allows an invalid sequent to admit an infinite derivation with a valid-looking unindexed trace.

### Formalized Counterexample
- Module: [Soundness.lean](Papers/arxiv_2609_26337/Soundness.lean)
- Declarations: `UnindexedSetInfDerivation`, `IsUnindexedInfProvable`, `unindexed_set_sequent_soundness_counterexample`.
- Construction: Over $\Phi = \{P \leftarrow \top,\, P \leftarrow Q,\, Q \leftarrow P\}$ (a positive definition), the invalid sequent $\Phi, \{P, Q, \top\} \vdash \emptyset$ alternates via unindexed `(case)` applications between $\Phi, \{P, Q, \top\} \vdash \emptyset$ and $\Phi, \{Q, \top\} \vdash \emptyset$, matching the set of premise sequents at every step while generating a spurious infinitely progressing unindexed trace.

### Repair
- Module: [ProofTheory/Defs.lean](Papers/arxiv_2609_26337/ProofTheory/Defs.lean)
- Construction: `PremTag`, `RuleApp`, and `InfDerivation` store the concrete rule application `ruleApp n : Option RuleApp` and premise-tag-indexed edges `edgeTag : Node → Node → Option PremTag` satisfying one-to-one premise coverage (`valid_step`). All infinitary, cyclic, soundness, normalization, decidability, completeness, cut-elimination, and finitary-to-cyclic theorems operate cleanly on this representation.

---

### 2. Literal Rule-Head Schedule in Completeness Search Trees (`app-completeness.tex`)

### Source Location
- `app-completeness.tex`: Schedule definition (lines 13–22, specifically line 19) and Search Tree definition (lines 26–152, specifically lines 129–138).

### Issue
In `arXiv:2609.26337v1`, the definitional clause of the proof-search schedule introduces schedule elements of the form $\langle P(\bar{t}[\bar{s}/\bar{x}]), \varphi[\bar{s}/\bar{x}] \rangle$ for rules $\forall \bar{x} : P(\bar{t}) \leftarrow \varphi \in \Phi$. In the Search Tree definition (lines 129–138), `(case)` is triggered along the search tree only when $P(\bar{t}[\bar{s}/\bar{x}]) \in \Gamma$. When a sequent contains a defined atom $P(\bar{u}) \in \Gamma$ whose argument terms $\bar{u}$ are semantically equal to some $\bar{t}[\bar{s}/\bar{x}]$ (or whose predicate simply cannot match the syntactic head pattern $\bar{t}[\bar{s}/\bar{x}]$, such as $P(g(u))$ against $\forall x : P(f(x)) \leftarrow \top$), `(case)` never fires on $P(\bar{u})$ under the literal schedule. Consequently, an untraceable infinite branch can fail to produce an infinitely progressing trace even when the root sequent is valid.

### Formalized Counterexample
- Module: [CompletenessErratum.lean](Papers/arxiv_2609_26337/CompletenessErratum.lean)
- Declarations: `LiteralDef26ScheduleElem`, `literalDef26SearchTree`, `literal_def26_schedule_counterexample`.
- Construction: For $\Phi = \{\forall x : P(f(x)) \leftarrow \top\}$, the valid sequent $\Phi, \{P(g(u)), \forall x : \lnot (g(u) = f(x))\} \vdash \emptyset$ has an untraceable infinite branch in `literalDef26SearchTree` for every schedule `sched : ℕ → LiteralDef26ScheduleElem Φ` (because `defInstStep` never triggers `(case)` on $P(g(u))$, and any progress through $P(f(\cdot))$ terminates at $\top$ or equalities).

### Repair
- Module: [SearchTree.lean](Papers/arxiv_2609_26337/SearchTree.lean)
- Construction: `ScheduleElem` separates `ScheduleElem.caseStep (P : PredSym) (hP : P ∈ Φ.defPreds) (us : Fin P.arity → FOTerm)` (triggering `(case)` on arbitrary defined atoms $P(\bar{u}) \in \Gamma$) from `ScheduleElem.defRStep` (triggering `(def R)` on syntactic rule-head instances $P(\bar{t}[\bar{s}/\bar{x}]) \in \Delta$). With countable `ScheduleElem` and fair schedules (`exists_fair_schedule`), `thm_completeness`, `thm_ec_completeness`, and `thm_cut_free_completeness` hold without exception.

---

### 3. Omitted $\mathrm{IH}_Q$-Freshness Guard in `(ind)` (`app-relation.tex`)

### Source Location
- `app-relation.tex`: description of the finitary induction rule `(ind)` (lines 18–22, specifically line 21).

### Issue
Line 21 of `app-relation.tex` states the freshness condition for `(ind)` as: for every rule $\forall \bar{y} : Q(\bar{s}) \leftarrow \psi$ in $\Phi$ with $Q \in \Pi$, no object symbol in $\bar{y}$ occurs freely in $\Phi$, $\Delta$, or $\Gamma$. It omits requiring $\bar{y}$ not to occur freely in the chosen induction hypotheses $\mathrm{IH}_R$ ($R \in \Pi$). Because a minor premise substitutes head arguments $\bar{s}$ into $\mathrm{IH}_Q(\bar{s})$ and applies $\forall \bar{y}$ introduction in the cyclic simulation (`app-relation.tex` lines 67–75) as well as $(\mathrm{subst})$ in the polarized replacement cycle, an object symbol $y \in \bar{y}$ occurring freely in $\mathrm{IH}_Q$ can be captured by $\forall \bar{y}$ or conflated with a bound rule parameter. Without $\mathrm{IH}_R$-freshness, `(ind)` fails to be derivable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ and renders $\mathrm{SC}_{\mathrm{FO(ID)}}$ unsound.

### Formalized Counterexample
- Module: [FinitaryErratum.lean](Papers/arxiv_2609_26337/FinitaryErratum.lean)
- Declarations: `UnguardedIndRuleInstance`, `UnguardedFinitaryProves`, `unguarded_ind_not_derivable_in_cyc`, `unguarded_ind_soundness_counterexample`.
- Construction: Let $\Phi = \{\forall y : P(y) \leftarrow (y = c \lor P(c))\}$ and choose $\mathrm{IH}_P \doteq \{z \mid z = y \land \lnot (z = d)\}$, where $y$ occurs freely in $\mathrm{IH}_P$ but not in $\Phi$, $\Gamma = \{\lnot (d = c)\}$, or $\Delta = \emptyset$. Both the major premise $\Phi, \lnot(d=c), (d = y \land \lnot(d = d)) \vdash \emptyset$ and the minor premise $\Phi, \lnot(d=c), (y = c \lor (c = y \land \lnot(c = d))) \vdash (y = y \land \lnot(y = d))$ are provable in pure $\mathrm{SC}_{\mathrm{FO}}$, yet the conclusion $\Phi, \lnot(d=c), P(d) \vdash \emptyset$ is neither well-foundedly valid nor cyclically provable.

### Repair
- Modules: [ProofTheory/Defs.lean](Papers/arxiv_2609_26337/ProofTheory/Defs.lean) and [CalculusRelations.lean](Papers/arxiv_2609_26337/CalculusRelations.lean)
- Construction: `IndRuleInstance.fresh_rule_vars` requires every rule variable $y \in r.\mathrm{vars}$ ($r \in \Phi$, $r.\mathrm{headPred} \in \Pi$) to avoid `defn.freeObjs ∪ freeObjsFinset lhs ∪ freeObjsFinset rhs ∪ indPreds.biUnion fun Q ↦ (ihOf Q).freeObjs`. Under this condition, `finitary_polar_replacement_derivable`, `lem_ind_derivable_in_cyc`, `thm_ind_thm_is_cyc_thm`, and `thm_soundness_finitary` all hold.

---

### 4. Positive Rule Bodies in $\mathrm{FO(ID)}$ Definitions (`foid.tex`, `cut-elimination.tex`)

### Source Location
- `foid.tex`: Definition 2.2 (lines 51–54), `introduction.tex` line 38, `foid.tex` line 67 (`Example 2.3`), and `cut-elimination.tex` lines 64–65.

### Note
Definition 2.2 (`foid.tex` line 53) describes a definition $\Phi$ as positive if every rule body is "composed of atoms by conjunctions and disjunctions (and hence, contains no negations or material implications)", while the paper's own monotone/positive examples (`Nat`, `Even`/`Odd`, `Double`) use $\top$ in rule bodies and Section 7 (`cut-elimination.tex` lines 64–65) characterizes positive definitions as having no predicates occurring negatively in rule bodies. In [Defs.lean](Papers/arxiv_2609_26337/Defs.lean), `FOFormula.IsPositiveBody` permits `.top`, `.bot`, `=`, `.all`, and `.ex` in addition to `.atom`, `.conj`, and `.disj` (i.e., precisely the $\lnot$- and $\Rightarrow$-free $\mathrm{FO}$-formulas, which in particular satisfy `negPreds = ∅`). This includes all definitions covered by Definition 2.2 as well as $\top$-based rules, strictly strengthening `FOIDDef.isStratified_of_isPositive`, `FOIDDef.isTotal_of_isPositive`, `thm_cut_free_completeness`, and `thm_cut_elimination`.
