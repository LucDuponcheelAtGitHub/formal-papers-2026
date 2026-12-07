# Formalization of *Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles* (`arXiv:2608.00768`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Taming the Search Space: Solving and Generating Hitori and Binairo Puzzles*
- **Author(s)**: Lukas Zandomeneghi, Rainhard Dieter Findling, Marc Kurz
- **Copyright**: Copyright © 2026 Lukas Zandomeneghi, Rainhard Dieter Findling, Marc Kurz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00768 (`arXiv:2608.00768`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes in Lean 4 (`v4.36.0`) the mathematical definitions, constraint-satisfaction formulations, propositional SAT encodings, iterative connectivity-refinement loop, backtracking solvers with propagation and pruning optimizations, puzzle generation algorithms, and concrete `4 × 4` witnesses of `arXiv:2608.00768` (`main.tex`), all verified under standard Lean axioms with zero `sorry`s.

The source paper is an algorithmic and empirical study containing zero formal theorem environments. Every mathematical rule, constraint model, SAT encoding, solver soundness/completeness/monotonicity invariant, and generator invariant from Sections 1–5 (and the algorithmic explanations in Sections 6–7) is formally defined and proved. The empirical wall-clock runtimes, node-count benchmarks, and hardware-dependent experimental plots/tables in Sections 6–7 (`main.tex:324-525`) are experimental measurements outside deductive proof.

## Upstream Carriers Reused

- **Mathlib**:
  - `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` (`Mathlib.Combinatorics.SimpleGraph.Hasse`, `Mathlib.Combinatorics.SimpleGraph.Prod`) for the `n × n` orthogonal grid graph `gridGraph n`.
  - `SimpleGraph.IsIndepSet` (`Mathlib.Combinatorics.SimpleGraph.Clique`) for the Hitori non-adjacent-blacks constraint.
  - `SimpleGraph.Connected` and `SimpleGraph.induce` (`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`) for orthogonal white-cell connectivity.
- **CSLib Frontier (`CslibFrontier`)**:
  - `Cslib.Logic.PL.CSP`, `Cslib.Logic.PL.Constraint`, `Cslib.Logic.PL.CSP.eval`, `Cslib.Logic.PL.CSP.Satisfiable`, `Cslib.Logic.PL.CSP.modelCountOn` (`CslibFrontier.Logics.Propositional.CSP`) for the CSP formulations and unique-solution model counts.
  - `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.eval`, `Cslib.Logic.PL.CNF.Satisfiable`, `Cslib.Logic.PL.CNF.relabel` (`CslibFrontier.Logics.Propositional.CNF`) for all Hitori and Binairo SAT CNF encodings.
  - `Cslib.Algorithms.Lean.DPLL.solve`, `solve_sat`, `solve_unsat`, `isSat_solve_iff` (`CslibFrontier.Algorithms.Lean.DPLL`) for the executable SAT solvers `hitoriSatSolve` and `binairoSatSolve`.

## Module Inventory

All declarations reside in `namespace Papers.arxiv_2608_00768` and are exported via the root module `Papers.arxiv_2608_00768` (`Papers/arxiv-2608.00768.lean`):

| Module | Source correspondence (`main.tex`) | Key definitions and proved results |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_00768.Defs` | §§2.1–2.3 (`main.tex:79-145`) | `gridGraph`, `gridGraph_connected`, computable BFS `isSubgraphConnectedBool` (`isSubgraphConnectedBool_eq_true_iff`), `HitoriPuzzle`, `HitoriNoDup`, `HitoriNoAdjBlack`, `HitoriWhiteConnected`, `IsHitoriPreSolution`, `IsHitoriSolution`, `IsValidHitoriPuzzle`, `BinairoPuzzle`, `BinairoRespectsClues`, `BinairoBalanced`, `BinairoNoTriple`, `BinairoDistinct`, `IsBinairoSolution`, `IsValidBinairoPuzzle`, `even_of_binairoRowBalanced`. |
| `Papers.arxiv_2608_00768.CSP` | §2.3 (`main.tex:120-145`) | `hitoriCSP`, `hitoriCSPSem`, `hitoriCSP_eval_eq_true_iff`, `hitoriCSP_satisfiable_iff`, `hitoriCSP_modelCountOn_eq_one_iff`; `binairoCSP`, `binairoCSPSem`, `binairoCSP_eval_eq_true_iff`, `binairoCSP_satisfiable_iff`, `binairoCSP_modelCountOn_eq_one_iff`. |
| `Papers.arxiv_2608_00768.HitoriSAT` | §4.1, §7.2 (`main.tex:193-207, 474-489`) | `hitoriBaseCNF` (`hitoriBaseCNF_eval_iff`, `hitoriBaseCNF_length_le`), `blockingClause` (`eval_blockingClause_iff`), stronger component-cut clause `cutBlockingClause` (`eval_cutBlockingClause_self_false`, `eval_cutBlockingClause_of_whiteConnected`), executable iterative DPLL solver `hitoriSatSolve` (`hitoriSatSolve_sound`, `hitoriSatSolve_complete`, `hitoriSatSolve_unsat_iff`, `hitoriSatSolve_calls_bounds`). |
| `Papers.arxiv_2608_00768.BinairoSAT` | §4.1 (`main.tex:195-207`) | Polynomial-size unary-DP exact-count gadget `exactCountCNF` (`exactCountCNF_eval_iff`, `exactCountCNF_length_le`), Tseitin-XOR inequality gadget `vecNeqCNF` (`vecNeqCNF_eval_iff`, `vecNeqCNF_length`), full CNF `binairoCNF` (`binairoCNF_sound`, `binairoCNF_complete`, `binairoCNF_satisfiable_iff`, `binairoCNF_unique_extension`, `binairoCNF_length_le`), injective variable encoding `binairoVarToNat_injective`, executable DPLL solver `binairoSatSolve` (`binairoSatSolve_sound`, `binairoSatSolve_complete`). |
| `Papers.arxiv_2608_00768.HitoriBacktrack` | §§4.2–4.3, §6 (`main.tex:209-255, 330`) | `HitoriPartial`, `HitoriDupCounts` (`FastDup`, `updateWhite_matches`, `fastDup_canAssignWhite_iff`), propagation rules H1–H4 (`hitoriPropAdj_sound`, `hitoriPropDup_sound`, `hitoriPropSandwich_sound`, `hitoriPropPairIsol_sound`), fixed-point `hitoriPropagate` (`hitoriPropagate_sound`, `hitoriPropagate_refines`, `hitoriPropagate_none_no_sol`), connectivity pruning (`HitoriSufficientConnected`, `isSufficientConnectedBool_eq_true_iff`, `sufficientConnected_necessary`, `sufficientConnected_complete_iff`, `skipConnected_white_preserves`, `fastSufficientConnected_iff`, `skipConnected_ring_sound`), parameterized `hitoriBacktrack` (`hitoriBacktrack_sound`, `hitoriBacktrack_complete`, `hitoriBacktrack_pruned_nodes_le`). |
| `Papers.arxiv_2608_00768.BinairoBacktrack` | §§4.2, 4.4, §6 (`main.tex:209-226, 256-268, 330`) | `BinairoPartial`, `BinairoPartialValid`, incremental row/column validation (`BinairoLocalRowValid`, `BinairoLocalColValid`, `binairoIncrementalCheck_iff`), propagation rules B1–B4 (`binairoPropPair_row_sound`, `binairoPropPair_col_sound`, `binairoPropGap_sound`, `binairoPropQuota_sound`, `binairoPropUnique_row_sound`), full `binairoPropagate` and region-restricted `binairoEfficientPropagate` (`binairoPropagate_sound`, `binairoEfficientPropagate_sound`), `balancedValueOrder`, parameterized `binairoBacktrack` (`binairoBacktrack_sound`, `binairoBacktrack_complete`, `binairoBacktrack_pruned_nodes_le`). |
| `Papers.arxiv_2608_00768.Generators` | §5 (`main.tex:271-322`) | Up-to-two enumerators `hitoriEnumTwo` (`hitoriEnumTwo_spec`, `hitoriEnumTwo_isUnique_iff`, `hitoriEnumTwo_multiple_iff`) and `binairoEnumTwo` (`binairoEnumTwo_spec`, `binairoEnumTwo_isUnique_iff`, `binairoEnumTwo_multiple_iff`); Hitori pattern/grid construction (`hitoriBuildPattern_valid`, `hitoriGridFromLatin_solution`, `hitoriGridFromPattern_solution`, `hitoriGridFromPattern_black_has_dup`), flip-pair and 3-cell ambiguity resolution (`hitoriDiffSet_of_flipPair`, `hitoriForceDuplicate_eliminates_and_preserves`, `hitoriForceDuplicate_card_lt`, `hitoriThreeCell_reduces_to_two`); Binairo SAT-completed digging generator (`isValidBinairoPuzzle_ofSolution`, `binairoSatComplete_produces_valid`, `isBinairoSolution_of_eraseClue`, `binairoDig_preserves_unique_solution`, `binairoGenerate_from_seed_valid`). |
| `Papers.arxiv_2608_00768.Examples` | Cross-module witnesses | Non-degenerate `4 × 4` valid Hitori witness (`hitoriExample4_valid`), disconnected pre-solution blocking-clause witness (`hitoriDisconnected4_pre_not_sol`), flip-pair ambiguity-resolution witness (`hitoriAmbiguous4_flipPair_resolved`), `SkipConnected` ring non-vacuity witnesses (`skipConnected_ring_nonvacuous`, `skipConnected_ring_proper_subset_nonvacuous`), and sparse 5-clue `4 × 4` valid Binairo & digging witnesses (`binairoExample4_valid`, `binairoExample4_dig_witness`). |

## Verification

Build, module-system, axiom, and linter checks (all passing with zero warnings and zero errors):

```bash
lake build
lake exe module-system Papers.arxiv_2608_00768
lake exe axioms --module Papers.arxiv_2608_00768
lake exe runLinter --no-build
```
