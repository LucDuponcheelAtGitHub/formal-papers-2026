# CaVE: A Constraint Storage Approach to Handling Integrity Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiangyu Guo and Ajay Bansal, *"CaVE: A Constraint Storage Approach to Handling Integrity Constraints"* (`arXiv:2607.21207`, DOI `10.4204/EPTCS.450.32`, ICLP 2026 / EPTCS 450).

All declarations live inside `namespace Papers.arxiv_2607_21207`, exported via `Papers/arxiv-2607.21207.lean`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, or `native_decide`.

## Source & Attribution

- **Title**: *CaVE: A Constraint Storage Approach to Handling Integrity Constraints*
- **Author(s)**: Xiangyu Guo, Ajay Bansal
- **Copyright**: Copyright © 2026 Xiangyu Guo, Ajay Bansal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21207 (`arXiv:2607.21207v1`); DOI: https://doi.org/10.4204/EPTCS.450.32
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv-2607.21207.lean`: Package umbrella re-exporting all six modules.
- `Papers/arxiv-2607.21207/LogicPrograms.lean`: Sections 1–2 — definite and normal logic programs, immediate consequence operator `T_P`, least Herbrand model via `OrderHom.lfp`, Gelfond–Lifschitz reduct, stable model semantics, integrity constraints, the alternate `fail ← body, not fail` translation (with freshness characterization and sharpness counterexample), and the Section 1 Alice–Bob travel example.
- `Papers/arxiv-2607.21207/CaVE.lean`: Section 4 (Definitions 4.1–4.5, 4.7–4.9) — predicate atoms, constant and variable emitters, verifiers, CaVE constraint handlers, variable linearization (`linearize`) restoring unique emitter variables while preserving safety and semantics, Propositional CaVE, Constant CaVE, Grounded CaVE, and Cartesian-product grounding cardinality.
- `Papers/arxiv-2607.21207/CaVEStore.lean`: Sections 4 (Definition 4.6) and 5.1 — operational CaVE constraint store (`PartialEnv`, `PartialEnv.wrap`, `matchAtom`, `matchGoals`, `runContinuations`, `StoreTriggered`), early pruning, unconditional order independence under multi-continuation storage, soundness and completeness against grounded CaVE semantics, positional-binding commutativity boundary, and the Section 5.1 $N$-Queens continuation witness.
- `Papers/arxiv-2607.21207/HamiltonianCycle.lean`: Section 5.2.1 — directed Hamiltonian Cycle ASP/CaVE encoding on an arbitrary finite `Digraph V`, soundness and completeness against `IsDirectedHamiltonianCycle`, bridge to Mathlib's `SimpleGraph.IsHamiltonian`, and a concrete 6-airport digraph witnessing the valid and invalid queries in `main.tex:593–612`. (The raster graphic `pics/airports.png` referenced at `main.tex:557–563` is not bundled in the staged source; the general theorem holds for every finite directed graph.)
- `Papers/arxiv-2607.21207/KnightsTour.lean`: Section 5.2.2 — exact 8-branch `knightDirections` predicate, Knight's Tour ASP/CaVE encoding and soundness/completeness on arbitrary `m × n` boards (including pigeonhole analysis of literal Constraint 1), $5 \times 5$ chessboard parity invariant proving Query 3 impossible, verified $5 \times 5$ tours for Query 1 and Query 2, and the minimum viable $5 \times 5$ square board theorem (ruling out $2 \times 2$, $3 \times 3$, and $4 \times 4$).
- `Papers/arxiv-2607.21207/SendMoreMoney.lean`: Section 5.2.3 — `SEND + MORE = MONEY` ASP/CaVE encoding, soundness and completeness for both the four listed handlers and the extended system with explicit nonzero leading-digit handlers `S ≠ 0` and `M ≠ 0`, verification of `(9, 5, 6, 7, 1, 0, 8, 2)` (Query 1), impossibility of `M = 2` (Query 2), uniqueness of the strict solution (Query 3), and a concrete leading-zero witness for the four listed handlers alone.

## Source-to-Lean Mapping

Every compiled definition, theorem, lemma, corollary, and combinatorial search encoding in `main.tex` is formalized in `namespace Papers.arxiv_2607_21207`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 Alice–Bob example (`main.tex:72–100`) | `TravelAtom`, `travelProgram`, `travelConstraint`, `travelProgram_isStableModel_iff`, `travelProgram_with_constraint_isStableModel_iff`, `travelProgram_with_alternate_isStableModel_iff` |
| Def. `def:definite-program-clause` (`main.tex:128–133`) | `DefiniteClause` |
| Def. `def:definite-program` (`main.tex:136–139`) | `DefiniteProgram`, `IsDefiniteModel`, `immediateConsequence`, `leastModel`, `DefiniteProgram.leastModel` |
| Def. `def:normal-program-clause` (`main.tex:142–146`) | `NormalClause`, `DefiniteClause.toNormal`, `NormalClause.toDefinite` |
| Def. `def:normal-program` (`main.tex:148–151`) | `NormalProgram`, `reduct`, `IsStableModel`, `isStableModel_of_definite` |
| Def. `def:constraint-rule` (`main.tex:154–159`) | `IntegrityConstraint`, `IntegrityConstraint.Violated`, `IntegrityConstraint.Satisfied`, `IsConstrainedStableModel` |
| Def. `def:alter-constraint-rule` (`main.tex:169–175`) | `IntegrityConstraint.toAlternateClause`, `withAlternateConstraints`, `isStableModel_withAlternateConstraints_iff`, `isStableModel_withFreshFail_iff`, `alternateConstraints_fail_not_fresh_counterexample` |
| Def. `def:constraint-handler` (`main.tex:327–338`) | `Term`, `GroundAtom`, `PredAtom`, `ConstraintHandler`, `ConstraintHandler.Violated`, `ConstraintHandler.Satisfied`, `ConstraintHandler.SatisfiedIn` |
| Def. emitter (`main.tex:339–341`) | `IsEmitter` |
| Def. `def:constant-emitter` (`main.tex:345–348`) | `PredAtom.IsConstantEmitter`, `PredAtom.isConstantEmitter_iff_vars_nil`, `PredAtom.ground_eq_of_isConstantEmitter` |
| Def. `def:variable-emitter` (`main.tex:349–352`) | `PredAtom.IsVariableEmitter`, `PredAtom.isVariableEmitter_iff_not_isConstantEmitter` |
| Def. verifier (`main.tex:355–357`) | `Verifier`, `Verifier.eval`, `Verifier.eq`, `Verifier.rename` |
| Variable linearization (`main.tex:415–418`) | `ConstraintHandler.UniqueEmitterVars`, `ConstraintHandler.IsSafe`, `ConstraintHandler.linearize`, `ConstraintHandler.linearize_uniqueEmitterVars`, `ConstraintHandler.linearize_isSafe`, `ConstraintHandler.linearize_violated_iff`, `ConstraintHandler.linearize_satisfied_iff` |
| Def. `lemma:CaVE` — Propositional CaVE (`main.tex:375–393`) | `ConstraintHandler.toPropConstraint`, `propositional_cave_equiv` |
| Def. `corollary:constant-CaVE` — Constant CaVE (`main.tex:394–414`) | `ConstraintHandler.IsConstantHandler`, `constant_cave_equiv`, `constant_cave_with_closed_verifiers` |
| Def. `corollary:grounded-CaVE` — Grounded CaVE (`main.tex:420–436`) | `ConstraintHandler.groundAll`, `grounding_card_eq_prod`, `grounded_cave_satisfied_iff`, `grounded_cave_satisfied_univ_iff` |
| Def. `theorem:CaVE` — Predicate CaVE & operational store (`main.tex:361–369, 437–451`) | `EmissionEvent`, `PartialEnv`, `PartialEnv.wrap`, `PartialEnv.matchAtom`, `matchGoals`, `ConstraintHandler.runContinuations`, `ConstraintHandler.StoreTriggered`, `cave_early_pruning`, `cave_order_independent`, `cave_sound`, `cave_equiv_grounded`, `evalSequentialTwo_comm_of_symm`, `evalSequentialTwo_not_comm_knight` |
| Section 5.1 `wrap` & $N$-Queens continuation example (`main.tex:473–509`) | `nqueensRowHandler`, `nqueens_row_cave_witness`, `wrap_nqueens_example` |
| Section 5.2.1 Hamiltonian Cycle (`main.tex:554–623`) | `hamProgram`, `hamOutDegHandler`, `hamInDegHandler`, `hamReachHandler`, `hamGroundedConstraints`, `IsDirectedHamiltonianCycle`, `hamProgram_isStableModel_iff`, `hamProgram_cave_stableModel_iff`, `isHamiltonian_of_directedHamiltonianCycle`, `sampleAirportDigraph`, `sampleAirport_tours_witness` |
| Section 5.2.2 Knight's Tour (`main.tex:624–730`) | `knightDirections`, `knightDirections_iff`, `knightDirections_parity`, `knightProgram`, `knightSameStepHandler`, `knightSamePosHandler`, `knightAllStepsHandler`, `knightMoveHandler`, `knightGroundedConstraints`, `IsKnightsTour`, `knightProgram_isStableModel_iff`, `knightProgram_cave_stableModel_iff`, `knightSameStepHandler_same_row_counterexample`, `knightsTour_five_parity`, `knightsTour_query3_impossible`, `knightsTour_query1_valid`, `knightsTour_query2_valid`, `knightsTour_min_square_board` |
| Section 5.2.3 `SEND + MORE = MONEY` (`main.tex:731–786`) | `CryptLetter`, `sendMoreEquation`, `IsSendMoreSolution`, `IsStrictSendMoreSolution`, `sendMoreProgram`, `smUniqueValHandler`, `smInjectiveHandler`, `smTotalHandler`, `smEquationHandler`, `smNonzeroSHandler`, `smNonzeroMHandler`, `sendMoreProgram_isStableModel_iff`, `sendMoreProgram_cave_stableModel_iff`, `sendMoreProgram_strict_cave_stableModel_iff`, `sendMore_canonical_valid`, `sendMore_m_eq_two_impossible`, `sendMore_unique_strict_solution`, `sendMore_leading_zero_solution_witness` |

## Formalization Notes

The following four minor precisions relative to `main.tex` (`arXiv:2607.21207`) were identified during formalization; each is backed by a compiling witness theorem under standard Lean axioms alongside the faithful/sharpened result:

1. **Freshness of `fail` in Definition `def:alter-constraint-rule` (`main.tex:169–175`)**: The text states that replacing $\bot \leftarrow \text{body}$ with $\mathit{fail} \leftarrow \text{body}, \text{not}\;\mathit{fail}$ is equivalent with no further side conditions. When `fail` already appears as the head of a rule in `P`, the equivalence does not hold: `Papers.arxiv_2607_21207.alternateConstraints_fail_not_fresh_counterexample` constructs a 1-rule program `P = {fail ←}` and 1-constraint set `{⊥ ←}` where the constrained program has no stable model, yet `withAlternateConstraints fail P C` admits `{fail}` as a stable model. Adding the exact freshness condition `∀ r ∈ P, r.head ≠ fail` yields the full equivalence (`isStableModel_withAlternateConstraints_iff`), and lifting to `Option α` with `none` as fresh `fail` gives an unconditional equivalence (`isStableModel_withFreshFail_iff`).
2. **Order independence and verifier symmetry in Definition `theorem:CaVE` (`main.tex:445, 789`)**: The proof sketch attributes order independence of emitter arrival to all verifier relations being equivalence / equality relations. Under the multi-continuation CaVE store (`ConstraintHandler.runContinuations`, which matches each incoming event against every compatible emitter slot), order independence holds unconditionally for arbitrary boolean verifiers without any symmetry or equivalence-relation assumption (`Papers.arxiv_2607_21207.cave_order_independent`, strictly generalizing the paper's claim). By contrast, under single-slot positional binding (`evalSequentialTwo`), commutativity requires verifier symmetry (`evalSequentialTwo_comm_of_symm`) and fails on the paper's own asymmetric Knight's Tour move verifier `s2 = s1 + 1 ∧ ¬directions` (`Papers.arxiv_2607_21207.evalSequentialTwo_not_comm_knight`).
3. **Knight's Tour Constraint 1 conjunction (`main.tex:642–643`)**: Constraint 1 is written in `main.tex:643` as `[(= s1 s2) (not (= x1 x2)) (not (= y1 y2))]`, a conjunction of two negated equalities rather than the negation of `(x1 = x2 ∧ y1 = y2)`. As a standalone handler, `knightSameStepHandler` does not reject two distinct squares in the same row (or same column) assigned to the same step (`Papers.arxiv_2607_21207.knightSameStepHandler_same_row_counterexample`). Nevertheless, on any full `m × n` board with `m * n` steps, Constraints 2 (`knightSamePosHandler`) and 3 (`knightAllStepsHandler`) force each step to pick a unique square by pigeonhole, so the literal four-handler program in `main.tex:629–660` remains sound and complete (`Papers.arxiv_2607_21207.knightProgram_cave_stableModel_iff`).
4. **Leading-digit nonzero constraints in `SEND + MORE = MONEY` (`main.tex:733` vs. `main.tex:740–758`)**: The problem prose at `main.tex:733` states that `S` and `M` cannot be zero, whereas the four listed `constrainto` clauses at `main.tex:740–758` omit nonzero handlers for `S` and `M`. Consequently, the four listed handlers alone admit leading-zero solutions such as `2817 + 0368 = 03185` (`Papers.arxiv_2607_21207.sendMore_leading_zero_solution_witness`). We prove soundness and completeness both for the literal four handlers (`sendMoreProgram_cave_stableModel_iff`) and with explicit nonzero handlers `smNonzeroSHandler` and `smNonzeroMHandler` (`sendMoreProgram_strict_cave_stableModel_iff`), obtaining uniqueness of `(9, 5, 6, 7, 1, 0, 8, 2)` (`sendMore_unique_strict_solution`), while Query 2 (`M = 2`) is already impossible under the four listed handlers alone (`sendMore_m_eq_two_impossible`).

## Upstream Libraries Used

- `Mathlib.Order.FixedPoints` (`OrderHom.lfp`, `OrderHom.map_lfp`, `OrderHom.lfp_le`) for least Herbrand models of definite programs.
- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`, `Digraph.mk'`) and `Mathlib.Logic.Relation` (`Relation.TransGen`) for the directed Hamiltonian Cycle encoding.
- `Mathlib.Combinatorics.SimpleGraph.Hamiltonian` (`SimpleGraph.IsHamiltonian`, `SimpleGraph.Walk.IsHamiltonianCycle`) for bridging directed Hamiltonian cycles to undirected Mathlib Hamiltonian graphs.
- `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Pigeonhole`, `Mathlib.Data.Finset.Max`, `Mathlib.Order.Interval.Finset.Nat`, and `Mathlib.Data.List.Nodup` for grounding cardinality, pigeonhole completeness, and finite combinatorial verification.
