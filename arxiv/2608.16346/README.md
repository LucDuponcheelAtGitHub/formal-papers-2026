# Mechanizing Choreographic Programs and Hoare Logic with State Transformers (`arXiv:2608.16346`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mechanizing Choreographic Programs and Hoare Logic with State Transformers*
- **Author(s)**: Timon Böhler, Simon Daniel, David Richter, Pascal Weisenburger, Mira Mezini
- **Copyright**: Copyright © 2026 Timon Böhler, Simon Daniel, David Richter, Pascal Weisenburger, Mira Mezini
- **Source**: https://arxiv.org/abs/2608.16346 (`arXiv:2608.16346v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, and theorems in *Mechanizing Choreographic Programs and Hoare Logic with State Transformers* (`arXiv:2608.16346`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization models choreographies and endpoint processes using state transformers parametrized by a universe-polymorphic signature `Sig` (roles, role-indexed local states, role-dependent local methods, global procedure names, and method interpretations), builds the choreography and network small-step semantics as `Cslib.LTS` labelled transition systems (`Cslib.Foundations.Semantics.LTS.Basic`), derives confluence via `Cslib.Foundations.Relation.Confluence` (`Relation.StronglyConfluent.to_confluent`), and formalizes the `n`-step execution relation via `Cslib.Foundations.Relation.RelatesInSteps`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_16346/Defs.lean` | `Sig`, `GState`, `Chor`, `Proc`, `Netw`, `Chor.proj`, `Chor.seq`, `Proc.seq`, `Label`, `Label.disjoint`, `ChorStep`, `NetStep`, `chorLTS`, `netLTS`, `ChorStepStar`, `NetStepStar`, `ChorNStep`, `Chor.interp`, `HoareTriple` |
| `Papers/arxiv_2608_16346/Projection.lean` | `proj_seq`, `completeness`, `soundness`, `chor_progress`, `net_progress`, `net_star_is_projected`, `deadlock_freedom` |
| `Papers/arxiv_2608_16346/Interpreter.lean` | `seq_assoc`, `step_seq_right`, `stepStar_seq_right`, `interp_sound`, `interp_mono`, `interp_mono_le` |
| `Papers/arxiv_2608_16346/Confluence.lean` | `chorStep_diamond`, `chorStep_deterministic`, `chorLTS_deterministic`, `chorStep_eq_or_disjoint`, `chorLTS_confluent`, `confluence`, `step_done`, `nstep_step_done` |
| `Papers/arxiv_2608_16346/Hoare.lean` | `stepStar_seq_split`, `hoare_conseq`, `hoare_done`, `hoare_seq`, `hoare_run`, `hoare_com`, `hoare_bcast`, `hoare_call` |
| `Papers/arxiv_2608_16346/Examples.lean` | Figure 8 addition protocol verification (`addChor_hoare`), broadcast guess-the-secret evaluation (`bcastGuessChor_interp_true`), and concurrent-methods diamond/deadlock-freedom witness (`concurrent_diamond_witness`) |
| `Papers/arxiv_2608_16346.lean` | Public re-export umbrella for `Papers.arxiv_2608_16346` |

## Correspondence with Source Paper (`arXiv:2608.16346`)

All declarations live in `namespace Papers.arxiv_2608_16346`.

| Paper Item (`main.tex`) | Lean Declaration |
| :--- | :--- |
| Section 3.1: Signature (`class Sig`) | `Sig` (universe-polymorphic `structure`) |
| Section 3.2 / Fig. 1 (`fig:choreographies`) | `Chor` |
| Section 3.2 / Fig. 2 (`fig:processes`) | `Proc` |
| Section 3.3 / Fig. 3 (`fig:formepp`) | `Netw`, `Chor.proj` |
| Section 3.4 / Figs. 4–7 | `Label`, `Label.disjoint`, `Chor.seq`, `Proc.seq`, `ChorStep`, `NetStep`, `chorLTS`, `netLTS` |
| Section 3.5: Theorem (Completeness, `thm-completeness`) | `completeness` |
| Section 3.5: Lemma (Projection distributes over composition) | `proj_seq` |
| Section 3.5: Theorem (Soundness) | `soundness` |
| Section 3.5: Lemma (Choreography Progress, `thm-chor-progress`) | `chor_progress` |
| Section 3.5: Lemma (Network Progress, `thm-net-progress`) | `net_progress` |
| Section 3.5: Theorem (Deadlock Freedom) | `deadlock_freedom` |
| Section 3.6: Interpreter (`Chor.interp`) | `Chor.interp` |
| Section 3.6: Lemma (Associativity of Sequencing, `lem:assoc`) | `seq_assoc` |
| Section 3.6: Lemma (`lemma:lift1`) | `step_seq_right` |
| Section 3.6: Lemma (`lemma:lift`) | `stepStar_seq_right` |
| Section 3.6: Theorem (Partial Correctness of Interpreter) | `interp_sound` |
| Section 3.6: Theorem (Interpreter is Monotonous) | `interp_mono`, `interp_mono_le` |
| Section 3.7: Lemma (Diamond) | `chorStep_diamond` |
| Section 3.7: Lemma (Label determinism) | `chorStep_deterministic`, `chorLTS_deterministic` |
| Section 3.7: Lemma (Equal or disjoint labels) | `chorStep_eq_or_disjoint` |
| Section 3.7: Theorem (Confluence) | `confluence`, `chorLTS_confluent` |
| Section 3.7: Lemma (`lem:stepdone`) | `step_done` |
| Section 3.8: Fig. 8 (`fig:hoare-ex`, Addition protocol) | `addChor`, `addChor_hoare` |
| Section 3.8: Definition (Hoare Triple, `def:triple`) | `HoareTriple` |
| Section 3.8: Lemma (Split $\to^\star$, `lem:split`) | `stepStar_seq_split` |
| Section 3.8: Definition (N-Step Relation) | `ChorNStep` (`Relation.RelatesInSteps`) |
| Section 3.8: Theorem (Hoare logic rules, Fig. 9 `fig:hoare`) | `hoare_conseq`, `hoare_done`, `hoare_seq`, `hoare_run`, `hoare_com`, `hoare_bcast`, `hoare_call` |

## Upstream Reuse

- `Mathlib.Logic.Function.Basic` (`Function.update`, `Function.update_self`, `Function.update_of_ne`)
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`)
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.UnlabelledTr`, `Cslib.LTS.Deterministic`, `Cslib.LTS.IsTerminal`)
- `Cslib.Foundations.Relation.Confluence` (`Relation.Confluent`, `Relation.StronglyConfluent.to_confluent`)
- `Cslib.Foundations.Relation.RelatesInSteps` (`Relation.RelatesInSteps`, `Relation.RelatesInSteps.head`, `Relation.RelatesInSteps.reflTransGen`, `Relation.ReflTransGen.relatesInSteps`)
