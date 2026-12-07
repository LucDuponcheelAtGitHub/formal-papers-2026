# Ignorance with(out) Grasping (`arXiv:2603.09569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Ignorance with(out) Grasping* by Ekaterina Kubyshkina and Mattia Petrolo
(`arXiv:2603.09569v1`). Every theorem and counterexample in this directory is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or
unproved hypotheses.

## Formalization Notes

All notes below refer to the compiled LaTeX source `Ignorance_without_grasping.tex` of
Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance with(out) Grasping*, `arXiv:2603.09569v1`.
Each item is accompanied by compiling counterexamples under standard Lean axioms in
`namespace Papers.arxiv_2603_09569` together with the repaired completeness theorem.

### 1. Missing Global-to-Epistemic Bridge Axiom in System `HIW`

- **Compiled source location (`arXiv:2603.09569v1`)**: Section 3.1, Definition `\label{HIW}`
  (lines 335–375) and Theorem `\label{theorHIWcomplete}` (lines 393–398); Appendix A.2, Lemma
  `\label{truthIW}` (lines 1032–1074, specifically lines 1055–1068).
- **Note**: In the canonical model $\mathcal{M}^C$ for a maximally consistent set
  $\Gamma_0$ (`\label{canmodIW}`, lines 946–956), the carrier of worlds is the $\Box$-equivalence
  class $W^C = \{\Gamma \in \mathcal{X}^C \mid \Gamma_0 \sim \Gamma\}$, so constructing a world
  $\Gamma' \in W^C$ with $\Gamma R^C \Gamma'$ and $\psi \in \Gamma'$ requires consistency of
  $\Gamma[\Box] \cup \Gamma[I^w] \cup \{\psi\}$ rather than $\Gamma[I^w] \cup \{\psi\}$ alone.
  When $\Gamma[\Box]$ contributes premises to a refutation of $\psi$, one obtains
  $\Box(\chi_1 \land \dots \land \chi_n \to \neg\psi) \in \Gamma$ rather than a theorem
  $\vdash \chi_1 \land \dots \land \chi_n \to \neg\psi$, so the rule $(\mathrm{NEC}_{I^w})$ does
  not apply. Without an axiom linking the global modality $\Box$ to $\neg I^w$, every axiom and
  rule of `HIW` holds on bi-relational models where $\Box$ is interpreted by an arbitrary
  equivalence relation $R_\Box$ (such as the identity relation on a two-world set) while $I^w$ is
  interpreted by an independent relation $R_{I^w}$ (such as the universal relation). Consequently,
  the valid formula $(\Box p \land \neg I^w \bar{p}) \to \neg I^w p$ is unprovable in `HIW` as
  printed.
- **Lean counterexample**: `Papers.arxiv_2603_09569.hiw_box_iw_isValid`,
  `Papers.arxiv_2603_09569.not_hiwProves_box_iw`, and `Papers.arxiv_2603_09569.hiw_incomplete`
  in `Papers/arxiv_2603_09569/HIWComplete.lean`.
- **Formalized statement**: Adjoining the sound bridge axiom
  $(\Box\varphi \land \neg I^w\bar{\varphi}) \to \neg I^w\varphi$ (`HIWRepairedProves.box_iw`)
  yields a sound and complete axiomatization `HIWRepairedProves`
  (`Papers.arxiv_2603_09569.hiwRepairedProves_iff_isValid`).

### 2. Missing Global-to-Epistemic Bridge Axiom in System `HIU`

- **Compiled source location (`arXiv:2603.09569v1`)**: Section 3.2, Definition of System `HIU`
  (lines 461–495) and Theorem `\label{theorHIUcomplete}` (lines 508–513); Appendix B.2, Lemma
  `\label{TLIU}` (lines 1293–1328, specifically lines 1314–1320) and Theorem (lines 1330–1340).
- **Note**: Analogously to `HIW`, constructing a canonical successor $\Gamma' \in W^C$ with
  $\Gamma R^C \Gamma'$ and $\neg\psi \in \Gamma'$ requires consistency of
  $\Gamma[\Box] \cup \Gamma[I^u] \cup \{\neg\psi\}$. An inconsistency yields
  $\Box((\chi_1 \land \dots \land \chi_n) \to \psi) \in \Gamma$ rather than
  $\vdash (\chi_1 \land \dots \land \chi_n) \to \psi$, so $(\mathrm{NEC}_{I^u})$ is inapplicable.
  In addition, when $n = 0$ one needs $(\Box\psi \land \neg I^u\bar{\psi}) \to \neg I^u\psi$, and
  for $n \ge 1$ the proof on line 1319 asserts $\neg I^u \bar{\chi}_k \in \Gamma$ from the
  canonical model definition rather than from contraposition of $(\mathrm{A5}_{I^u})$ applied to
  $\neg I^u(\chi_k \lor \psi) \in \Gamma$ together with $(\mathrm{A8}_{I^u})$. A two-world
  bi-relational model with $R_\Box = \mathrm{id}$ and $R_{I^u} = W \times W$ validates all axioms
  and rules of `HIU` while giving a counterexample to the valid formula
  $(\Box p \land \neg I^u \bar{p}) \to \neg I^u p$.
- **Lean counterexample**: `Papers.arxiv_2603_09569.hiu_box_iu_isValid`,
  `Papers.arxiv_2603_09569.not_hiuProves_box_iu`, and `Papers.arxiv_2603_09569.hiu_incomplete`
  in `Papers/arxiv_2603_09569/HIUComplete.lean`.
- **Formalized statement**: Adjoining the sound bridge axiom
  $(\Box\varphi \land \neg I^u\bar{\varphi}) \to \neg I^u\varphi$ (`HIURepairedProves.box_iu`)
  yields a sound and complete axiomatization `HIURepairedProves`
  (`Papers.arxiv_2603_09569.hiuRepairedProves_iff_isValid`).

### 3. Completeness and Canonical-Model Discrepancies in System `HDI`

- **Compiled source location (`arXiv:2603.09569v1`)**: Section 3.3, Definition of System `HDI`
  (lines 561–591) and Completeness Theorem (lines 601–605); Appendix C.2, Proposition
  `\label{useful8}` (lines 1417–1430), Definition `\label{canmodID}` (lines 1434–1469),
  Proposition `\label{useful5}` (lines 1471–1496), Lemma `\label{TLHDI}` (lines 1519–1542), and
  Completeness Theorem (lines 1544–1555).
- **Note**: Several independent issues affect the completeness development for `HDI`:
  1. **Omission of topic transparency for $G$ (`G6`: $G\varphi \leftrightarrow G(G\varphi)$)**:
     Axioms `(G1)`–`(G4)` give topic transparency of $G$ across $\neg$, $I^d$, $\Box$, and $\land$,
     but omit $G$ itself. In Proposition `\label{useful5}` (line 1484, claiming
     $G\varphi \in \Gamma \iff \forall p \in \mathrm{Var}(\varphi),\, Gp \in \Gamma$), the forward
     induction fails at $\varphi = G\psi$, and on line 1489 the converse proof identifies
     $\varphi \lor \neg\varphi$ with $\bigwedge_{p \in \mathrm{Var}(\varphi)} (p \lor \neg p)$,
     which are not syntactically identical and cannot be equated under $G$ without replacement of
     equivalents. Setting $G\psi$ true iff $\psi$ contains no nested $G$ subformula and $I^d\psi$
     always false on a one-world model validates all axioms and rules of `HDI` while giving a counterexample to both
     $Gp \leftrightarrow G(Gp)$ and Proposition `\label{useful5}` for $\varphi = Gp$.
  2. **Omission of the boxed rule axiom `Box-HIR` and union vs. intersection in Proposition
     `\label{useful8}`**: Proposition `\label{useful8}` (line 1420) writes
     $\{\varphi\} \cap \Gamma[I^d]$ (which is either $\emptyset$ or $\{\varphi\}$ and trivially
     consistent whenever $\varphi \in \Gamma$) where $\{\varphi\} \cup \Gamma[\Box] \cup
     \Gamma[I^d]$ is required for a canonical successor in $W^C$. Even after adjoining `(G6)`,
     deriving $I^d\varphi \in \Gamma$ when $\{\varphi\} \cup \Gamma[\Box] \cup \Gamma[I^d]$ is
     inconsistent requires $\Box(\varphi \to \psi) \to (\varphi \to (I^d\psi \to (G\varphi \to
     I^d\varphi)))$ (`Box-HIR`), because rule `(HIR)` applies only to theorems $\vdash \varphi \to
     \psi$. A two-world bi-relational model with $R_\Box = \mathrm{id}$ and
     $R_{I^d} = \{(\mathtt{false}, \mathtt{true})\}$ validates `HDI + (G6)` while refuting
     `Box-HIR` at $\varphi = p \lor \neg p$, $\psi = p$, and exhibiting a `HDI + (G6)` maximally
     consistent set $\Gamma_0$ for which $\{\varphi\} \cup \Gamma_0[\Box] \cup \Gamma_0[I^d]$ is
     inconsistent despite $I^d\varphi \notin \Gamma_0$, $G\varphi \in \Gamma_0$, and
     $\varphi \in \Gamma_0$.
  3. **Inverted canonical topic sets in Definition `\label{canmodID}`**: Line 1457 defines
     $a = \{p \mid Gp \in \Gamma_0\}$, $b = \{p \mid \neg Gp \in \Gamma_0\}$, and
     $\mathfrak{K}^C = b$ with $b \sqsubseteq a$, making $t^C(p) \sqsubseteq \mathfrak{K}^C \iff
     \neg Gp \in \Gamma_0$ (the negation of Proposition `\label{useful6}`). Reversing $a$ and $b$
     (matching `\label{canmodIW}` and `\label{canmodIU}`) restores $t^C(\varphi) \sqsubseteq
     \mathfrak{K}^C \iff G\varphi \in \Gamma$.
  4. **Single-copy world collapse in Lemma `\label{TLHDI}` when $\Gamma[I^d] = \emptyset$**:
     Because $I^d\psi$ quantifies only over worlds $w' \ne w$, the proof on line 1536 attempts to
     produce $\Gamma' \in W^C$ with $\Gamma' \ne \Gamma$ and $\psi \in \Gamma'$ when
     $\Gamma[I^d] = \emptyset$ by picking a variable $p \notin \mathrm{Var}(\psi)$ and claiming
     $\{\psi \land p\}$ and $\{\psi \land \neg p\}$ are consistent. However, $\Gamma' \in W^C$ must
     contain $\Gamma[\Box]$: when $\Gamma_0$ is the theory of a world in a homogeneous two-world
     universal model where every variable holds at both worlds and every topic is grasped,
     $\Gamma_0[\Box] = \Gamma_0$ and $\Gamma_0[I^d] = \emptyset$, so $W^C = \{\Gamma_0\}$ is a
     singleton. On this single-copy canonical model, $I^d p$ holds vacuously at $\Gamma_0$ even
     though $\neg I^d p \in \Gamma_0$. Taking the standard two-copy world carrier $W^C \times
     \mathrm{Bool}$ (as in `DI`) resolves both the singleton-class collapse and any requirement for
     infinitely many unused propositional variables.
- **Lean counterexamples**:
  - `(G6)` independence and `\label{useful5}` counterexample:
    `Papers.arxiv_2603_09569.hdi_g6_isValid`,
    `Papers.arxiv_2603_09569.not_hdiProves_g6`,
    `Papers.arxiv_2603_09569.hdi_incomplete`, and
    `Papers.arxiv_2603_09569.exists_hdi_mcs_not_grasp_iff_forall_varSet` in
    `Papers/arxiv_2603_09569/HDIComplete.lean`.
  - `Box-HIR` independence over `HDI + (G6)` and `\label{useful8}` inconsistency witness:
    `Papers.arxiv_2603_09569.hdi_box_hir_isValid`,
    `Papers.arxiv_2603_09569.not_hdiG6Proves_box_hir`,
    `Papers.arxiv_2603_09569.hdiG6_incomplete`, and
    `Papers.arxiv_2603_09569.exists_hdiG6_mcs_not_consistent_insert_boxSet_union_igndSet` in
    `Papers/arxiv_2603_09569/HDIComplete.lean`.
  - Canonical topic inversion and single-copy Truth Lemma counterexample:
    `Papers.arxiv_2603_09569.canmodID_literal_topic_inverts_grasp`,
    `Papers.arxiv_2603_09569.exists_singleton_boxEquiv_class`, and
    `Papers.arxiv_2603_09569.singleCopy_canonical_truth_lemma_counterexample` in
    `Papers/arxiv_2603_09569/HDIComplete.lean`.
- **Formalized statement**: Adjoining `(G6)` (`HDIRepairedProves.g6`) and `Box-HIR`
  (`HDIRepairedProves.box_hir`), orienting $\mathfrak{K}^C = \{p \mid Gp \in \Gamma_0\}$, and
  using the two-copy canonical world carrier $W^C \times \mathrm{Bool}$ yields the repaired
  propositions `hdiRepaired_grasp_iff_forall_varSet`,
  `hdiRepaired_consistent_insert_boxSet_union_igndSet`, `hdiCanonical_grasp_iff_topic_le`,
  `hdiCanonical_truth_lemma`, and full soundness and completeness of `HDIRepairedProves`
  (`Papers.arxiv_2603_09569.hdiRepairedProves_iff_isValid`).

## Source & Attribution

- **Title**: *Ignorance with(out) Grasping*
- **Author(s)**: Ekaterina Kubyshkina, Mattia Petrolo
- **Copyright**: Copyright © 2026 Ekaterina Kubyshkina, Mattia Petrolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09569 (`arXiv:2603.09569v1`, submitted 2026-03-10); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2603_09569` and reuse `ContingencyFormula`
and `SetRel.contingent` from `PaperLib.Logic.Modal.Contingency` alongside `SetRel` and
`SemilatticeSup` from `Mathlib`.

- **Standard Kripke Ignorance Logics (Section 2)**:
  - Ignorance whether (`IW`), ignorance as unknown truth (`IU`), and disbelieving ignorance (`DI`),
    including their Kripke semantics, Hilbert axiomatizations, soundness, replacement of
    equivalents, and canonical-model completeness.
- **Topic-Sensitive Hyperintensional Ignorance Logics (Section 3 & Appendices A–C)**:
  - Join-semilattice topic models (`TopicModel`), canonical two-set topic carriers (`TwoSetTopic`),
    and topic-sensitive Kripke models (`TopicSensitiveModel`).
  - Languages $\mathcal{L}_{I^w}$, $\mathcal{L}_{I^u}$, and $\mathcal{L}_{I^d, G}$, syntactic
    grasping witnesses $\bar{\varphi}$, William III hyperintensional separation models, and
    soundness of the paper's axiomatizations `HIW`, `HIU`, and `HDI` under standard Lean axioms.
  - Statement discrepancies in the completeness proofs of `HIW`, `HIU`, and `HDI` are documented in
    `## Formalization Notes` with compiling counterexamples (`not_hiwProves_box_iw`, `not_hiuProves_box_iu`,
    `not_hdiProves_g6`, `not_hdiG6Proves_box_hir`, and `singleCopy_canonical_truth_lemma_counterexample`),
    paired with full canonical-model soundness and completeness theorems for the minimally repaired
    calculi `HIWRepairedProves`, `HIURepairedProves`, and `HDIRepairedProves`.
- **Ignorance and Logical Omniscience (Section 4)**:
  - Formalization of $(LO^\to_I)$, $(LO^{NEC}_I)$, and $(LO^{RE}_I)$ (`LOImp`, `LONec`, `LORE`)
    and proofs of all five propositions analyzing their validity and invalidity across `IW`, `IU`,
    `DI`, `HIW`, `HIU`, and `HDI`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Shared deductive helpers (Appendices A–C) | `Papers/arxiv_2603_09569/PropCalc.lean` | `PropOps`, `IsClassicalCalc`, `IsClassicalCalc.lindenbaum`, `IsS5BoxCalc`, `BoxEquiv` |
| Section 2 (`IW`) | `Papers/arxiv_2603_09569/KripkeIW.lean` | `IWProves`, `IWProves.isKripkeValid`, `iwProves_iff_isKripkeValid` |
| Section 2 (`IU`) | `Papers/arxiv_2603_09569/KripkeIU.lean` | `IUFormula`, `IUProves`, `IUProves.re`, `iuProves_iff_isKripkeValid` |
| Section 2 (`DI`) | `Papers/arxiv_2603_09569/KripkeDI.lean` | `DIFormula`, `DIProves`, `DIProves.re`, `diProves_iff_isKripkeValid` |
| Section 3.1 (Topic & topic-sensitive models) | `Papers/arxiv_2603_09569/TopicModels.lean` | `TopicModel`, `topicParthood_iff_sup_eq_right`, `TwoSetTopic`, `TopicSensitiveModel` |
| Section 3.1 & Appendix A.1 (`HIW` syntax, semantics & soundness) | `Papers/arxiv_2603_09569/HIWDefs.lean` | `HIWFormula`, `williamHIWModel`, `HIWProves`, `HIWRepairedProves`, `HIWProves.isValid` |
| Section 3.1 & Appendix A.2 (`HIW` completeness) | `Papers/arxiv_2603_09569/HIWComplete.lean` | `HIWProves.genA6`, `not_hiwProves_box_iw`, `hiwCanonicalModel`, `hiwRepairedProves_iff_isValid` |
| Section 3.2 & Appendix B.1 (`HIU` syntax, semantics & soundness) | `Papers/arxiv_2603_09569/HIUDefs.lean` | `HIUFormula`, `williamHIUModel`, `HIUProves`, `HIURepairedProves`, `HIUProves.isValid` |
| Section 3.2 & Appendix B.2 (`HIU` completeness) | `Papers/arxiv_2603_09569/HIUComplete.lean` | `HIUProves.genA7`, `not_hiuProves_box_iu`, `hiuCanonicalModel`, `hiuRepairedProves_iff_isValid` |
| Section 3.3 & Appendix C.1 (`HDI` syntax, semantics & soundness) | `Papers/arxiv_2603_09569/HDIDefs.lean` | `HDIFormula`, `williamHDIModel`, `HDIProves`, `HDIRepairedProves`, `HDIProves.isValid` |
| Section 3.3 & Appendix C.2 (`HDI` completeness) | `Papers/arxiv_2603_09569/HDIComplete.lean` | `HDIProves.genA2`, `not_hdiProves_g6`, `not_hdiG6Proves_box_hir`, `hdiCanonicalModel`, `hdiRepairedProves_iff_isValid` |
| Section 4 (Logical omniscience) | `Papers/arxiv_2603_09569/LogicalOmniscience.lean` | `LOImp`, `LONec`, `LORE`, validity and countermodel theorems for `IW`, `IU`, `DI`, `HIW`, `HIU`, `HDI` |
| Top-level export | `Papers/arxiv_2603_09569.lean` | Re-exports all modules of `Papers.arxiv_2603_09569` |
