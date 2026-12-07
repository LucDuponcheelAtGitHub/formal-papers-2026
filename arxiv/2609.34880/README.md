# Subsumption-Free Private-Pivot Learning in Resolvable Network-Based SAT Solving

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and revised solver algorithm in **Gábor Kusper**, *Subsumption-Free Private-Pivot Learning in Resolvable Network-Based SAT Solving* (`arXiv:2609.34880`, EPTCS 452, 2026, pp. 35–50).

## Formalization Notes

The following minor statement discrepancy was noted in the compiled LaTeX source (`rn_subsumption_free_draft_v4.0.tex`) of Gábor Kusper, *Subsumption-Free Private-Pivot Learning in Resolvable Network-Based SAT Solving* (`arXiv:2609.34880`, EPTCS 452, 2026). It does not affect soundness or termination of the revised algorithm, because the solver checks for terminal distributions before continuing to refinement.

### 1. Non-Exclusivity of Outcomes in Theorem "Snapshot decide-or-refine"

- **Source location**: `arXiv:2609.34880`, Section 4 (`rn_subsumption_free_draft_v4.0.tex`, lines 332–335, Theorem "Snapshot decide-or-refine").
- **Note**: The theorem states that one snapshot-based iteration satisfies *"exactly one of the following outcomes: some $C \in \mathcal{T}_t$ is terminal and gives SAT; every $C \in \mathcal{T}_t$ is black-blocked and gives UNSAT; or at least one new old-white-non-subsumed white reach can be generated."* While the all-black-blocked UNSAT outcome is mutually exclusive with both other outcomes, the first and third outcomes can hold simultaneously in the same valid snapshot: one token distribution $C_1 \in \mathcal{T}_t$ can be terminal while another token distribution $C_2 \in \mathcal{T}_t$ is active and generates a non-subsumed private-pivot white reach.
- **Lean witness**: `Papers.arxiv_2609_34880.exists_terminal_and_active_privatePivot` (`Papers/arxiv_2609_34880/PrivatePivot.lean`) constructs an explicit snapshot over `Fin 3` with $\mathcal{W}_t = \{\{0, 1\}\}$, mixed reach $(\{0\}, \{2\})$, and no black or empty reaches, where $C_1 = \{1\} \in \mathrm{DNF}(\mathcal{W}_t)$ is terminal while $C_2 = \{0\} \in \mathrm{DNF}(\mathcal{W}_t)$ is active and produces the old-white-non-subsumed white tail $B_{\mathrm{new}} = \{1, 2\}$.
- **Formalized statement**: `Papers.arxiv_2609_34880.snapshot_decide_or_refine` formalizes the exhaustive three-way disjunction, together with `Papers.arxiv_2609_34880.not_terminal_and_forall_blackBlocked` and `Papers.arxiv_2609_34880.not_forall_blackBlocked_and_active` establishing mutual exclusion of the all-black-blocked UNSAT outcome with both the SAT decision outcome and the active-refinement outcome.

## Source & Attribution

- **Title**: *Subsumption-Free Private-Pivot Learning in Resolvable Network-Based SAT Solving*
- **Author(s)**: Gábor Kusper
- **Copyright**: Copyright © 2026 Gábor Kusper (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2609.34880](https://arxiv.org/abs/2609.34880) (`arXiv:2609.34880v1`); DOI: [https://doi.org/10.4204/EPTCS.452.3](https://doi.org/10.4204/EPTCS.452.3); EPTCS 452, 2026, pp. 35–50
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2609_34880.lean` and `Papers/arxiv_2609_34880/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, theorems, corollaries, concrete examples, and algorithm correctness proofs are verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture assumptions.

- **Formalized mathematical and algorithmic content**:
  - Resolvable networks $\mathcal{N} = (\mathit{SN} \cup \{\mathrm{Source}, \mathrm{Sink}\}, \mathcal{R})$, the four reach forms (mixed, white, black, empty), directed-graph representation (`toDigraph`, `toInducedDigraph`, looplessness, source/sink degree properties), CNF formula translation, and clause subsumption (Section 3).
  - Monotone CNF–DNF dualization (`dnf`, bridged to `Finset.transversalDual`), the private-element property, black-blocked / terminal / active token distributions, $C$-falsified reaches (Definition 1), and the Mixed Witness Lemma (Sections 3–4).
  - Private-pivot tail construction $B_{\mathrm{new}}$, the $C$-Falsified Private-Pivot Complement Lemma, the Subsumption-Free Private-Pivot Theorem, binary reach resolution chains and soundness without subsumption, Strict White Refinement, Token-Distribution Elimination, productivity of active distributions, Snapshot Decide-or-Refine, unit-generation characterizations, the lost-private heuristic, and the partial-DNF update counterexample (Section 4).
  - Revised snapshot/full-DNF solver with exhaustive unit propagation (`unitPropagate`), frozen-snapshot batch learning (`snapshotStep`), complete soundness and termination (`snapshotSolver_eq_true_iff`), and a concrete batch-local redundancy witness (Sections 5–6).
  - All worked paper examples (Sections 1 and 4) and nontrivial 3-variable satisfiable and 4-variable unit-free unsatisfiable benchmark networks.
- **Empirical material outside formal theorem scope**:
  - Section 7 (empirical SATLIB `uf20-91` and `hole6`–`hole10` JVM runtime, memory, and statistical comparisons across Java solver configurations).

## Section-to-Module Mapping

| Paper Section (`arXiv:2609.34880`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2609_34880.lean` | Re-exports all modules below |
| §3 Definitions (RN graph, reaches, CNF clauses, subsumption) | `Papers/arxiv_2609_34880/ResolvableNetwork.lean` | `RNVertex`, `Reach`, `ResolvableNetwork`, `ResolvableNetwork.toDigraph`, `ResolvableNetwork.toPropFormula`, `Reach.Subsumes` |
| §3–§4 Token distributions, DNF dualization, $C$-falsification, Mixed Witness | `Papers/arxiv_2609_34880/TokenDistribution.lean` | `dnf`, `private_witness_of_mem_dnf`, `Reach.IsCFalsified`, `ResolvableNetwork.no_white_isCFalsified`, `ResolvableNetwork.exists_mixed_isCFalsified_of_isActive` |
| §4 Theoretical Results (complement, non-subsumption, soundness, refinement, unit & DNF observations) | `Papers/arxiv_2609_34880/PrivatePivot.lean` | `privatePivotTail`, `privatePivotTail_subset_sdiff`, `not_white_subsumes_privatePivotTail`, `ResolutionDeriv`, `resolutionDeriv_privatePivotTail`, `strict_white_refinement`, `not_mem_dnf_addWhiteTails_singleton`, `snapshot_decide_or_refine`, `insert_mem_dnf_insert_iff` |
| §5–§6 Revised snapshot/full-DNF solver, unit propagation, soundness, termination, batch-local redundancy | `Papers/arxiv_2609_34880/Algorithm.lean` | `ResolvableNetwork.unitPropagate`, `ResolvableNetwork.snapshotStep`, `ResolvableNetwork.snapshotSolver`, `ResolvableNetwork.snapshotSolver_eq_true_iff`, `exists_batch_local_subsumption` |
| §1 & §4 Worked examples and benchmark networks | `Papers/arxiv_2609_34880/Examples.lean` | `example_intro_miniature`, `example_eliminating_distribution`, `example_subsumption_free_step`, `example_falsification_condition_needed`, `intended_domain_nonvacuity` |

See `## Formalization Notes` for one minor statement discrepancy noted in Section 4 (`arXiv:2609.34880`).
