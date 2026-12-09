# Near-Optimal Encodings of Cardinality Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Near-Optimal Encodings of Cardinality Constraints* by
Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux (`arXiv:2603.28954`), proving all
theoretical definitions, lemmas, theorems, and corollaries unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Near-Optimal Encodings of Cardinality Constraints*
- **Author(s)**: Andrew Krapivin, Benjamin Przybocki, Bernardo Subercaseaux
- **Copyright**: Copyright © 2026 Andrew Krapivin, Benjamin Przybocki, Bernardo Subercaseaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28954 (`arXiv:2603.28954`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal mathematical definition, lemma, proposition, theorem, and corollary in the compiled
source (`arXiv:2603.28954`, Sections 1–5 and Appendices A–E) is formalized and proved without
`sorry` under standard Lean axioms. The experimental SAT-solver benchmarks and runtime tables in
Section 6 (`sec:discussion`) and Appendix F (`sec:empirical`) are empirical measurements rather
than formal theorems and are outside scope. Standing positivity/domain hypotheses that are tacit
in the prose (`1 ≤ n` in `thm:circuit`, `1 ≤ k` in `cor:lower-bound-amk`, `thm:amk-disjunctive-product`,
and `thm:conjunctive-compression`, and `2 ≤ k` in `lem:disjointgridcompression3` and
`thm:disjunctive-compression`) are made explicit as binder hypotheses.

## Module Overview

- `Papers/arxiv_2603_28954.lean`: package root re-exporting all 9 submodules.
- `Papers/arxiv_2603_28954/Defs.lean`: CNF encodings (`Encodes`, `ClauseSetEncodes`), unit
  propagation (`UnitForced`), propagation completeness (`IsPropagationComplete`), cardinality
  predicates (`atMostK`, `atMostOne`, `atMostTwo`, `atMostOneIndicator`), gated CNF
  (`gatedCNF`), and the monotone threshold-2 predicate (`threshold2`) built on `Cslib.Logic.PL`
  and `Cslib.Circuits`.
- `Papers/arxiv_2603_28954/BasicEncodings.lean`: Sinz sequential counters for `AtMostOne` and
  `AtMostTwo` (both propagation complete) and a uniform linear-size (`≤ 16n` clauses, `≤ 3n`
  auxiliary variables) parallel-counter `AtMost_k` encoding (`exists_linear_amk_encoding`).
- `Papers/arxiv_2603_28954/Multipartite.lean`: canonical complete multipartite graph edge index
  (`MultipartiteEdge`), indicator encoding (`lem_amo_indicator`), and propagation-complete
  multipartite encoding for `AtMostOne` (`thm_am1`).
- `Papers/arxiv_2603_28954/ThresholdCircuit.lean`: monotone Boolean circuit synthesis for `T₂`
  (`thm_circuit`) on `Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature` via
  `CslibFrontier.Computability.Circuit.Monotone.Synthesis`.
- `Papers/arxiv_2603_28954/LowerBoundRegular.lean`: generalized `P`-encodings
  (`IsGeneralizedPEncoding`), regular form (`IsRegularForm`), primality (`IsPrime`), structural
  reduction lemmas (`lemma_no_single_clause`, `lem_regular_1`, `lem_regular_2`, `lem_regular`),
  and the weaker lower bound (`lem_weaker_lb`).
- `Papers/arxiv_2603_28954/LowerBound.lean`: edge-distinctness and switching-witness lemmas
  (`lem_distinct_edges`, `lem_pairwise_distinct`, `lem_two_edge_conflict`, `lem_switching_witness`,
  `lem_regular_lb`, `lem_lower_bound_p`), unconditional `AtMostOne` lower bound (`thm_lower_bound`,
  `thm_lower_bound_cnf`), and `AtMost_k` corollary (`cor_lower_bound_amk`,
  `cor_lower_bound_amk_cnf`).
- `Papers/arxiv_2603_28954/DisjunctiveProduct.lean`: coordinate projection lemma (`lem_project`)
  and disjunctive generalized product encoding (`thm_amk_disjunctive_product`).
- `Papers/arxiv_2603_28954/ConjunctiveGrid.lean`: Hall-transversal 3-set families (`HasTransversal`,
  `lem_hall`), conjunctive grid compression encoding (`conjunctiveGridCNF`,
  `lem_conjunctive_grid_compression_unsat`), and `4n + O((k n²)^{1/3})` upper bound
  (`thm_conjunctive_compression`).
- `Papers/arxiv_2603_28954/DisjunctiveGrid.lean`: `(k - 1)`-cover-free Reed–Solomon families
  (`IsCoverFree`, `lem_reed_solomon_cover_free`), disjunctive grid compression
  (`disjunctiveGridCNF`, `lem_disjunctive_grid_compression_unsat`,
  `lem_disjunctive_grid_compression_sat`, `thm_disjunctive_compression`), clique encoding for
  `AtMostOne` (`thm_am1_clique`), and unconditional non-vacuity witnesses.

## Main Results Correspondence

| Source item | Location | Lean declaration (`Papers.arxiv_2603_28954.*`) |
| :--- | :--- | :--- |
| Definition (CNF Encoding) | `main.tex:261-267` | `Encodes`, `ClauseSetEncodes` |
| Definition (Propagation Completeness) | `main.tex:271-277` | `IsPropagationComplete` |
| Lemma `lem-amo-indicator` | `main.tex:344-346` | `lem_amo_indicator` |
| Theorem `thm:am1` (Multipartite Encoding) | `main.tex:195-197` | `thm_am1` |
| Theorem `thm:am1-clique` (Clique Encoding) | `main.tex:377-379` | `thm_am1_clique` |
| Theorem `thm:circuit` (Monotone `T₂` Circuit) | `main.tex:384-386` | `thm_circuit` |
| Definition (Generalized `P`-Encoding) | `appendix/amo_lower_bound_fixed.tex:1-7` | `IsGeneralizedPEncoding` |
| Definition (Regular Form) | `appendix/amo_lower_bound_fixed.tex:15-22` | `IsRegularForm` |
| Lemma `lemma:no-single-clause` | `appendix/amo_lower_bound_fixed.tex:35-37` | `lemma_no_single_clause` |
| Lemma `lem-regular-1` | `appendix/amo_lower_bound_fixed.tex:58-60` | `lem_regular_1` |
| Lemma `lem-regular-2` | `appendix/amo_lower_bound_fixed.tex:65-67` | `lem_regular_2` |
| Lemma `lem-regular` | `appendix/amo_lower_bound_fixed.tex:26-28` | `lem_regular` |
| Lemma `lem-weaker-lb` | `appendix/amo_lower_bound_fixed.tex:90-92` | `lem_weaker_lb` |
| Lemma `lem-distinct-edges` | `appendix/amo_lower_bound_fixed.tex:100-102` | `lem_distinct_edges` |
| Lemma `lem-pairwise-distinct` | `appendix/amo_lower_bound_fixed.tex:109-111` | `lem_pairwise_distinct` |
| Lemma `lem-two-edge-conflict` | `appendix/amo_lower_bound_fixed.tex:118-127` | `lem_two_edge_conflict` |
| Lemma `lem-switching-witness` | `appendix/amo_lower_bound_fixed.tex:140-142` | `lem_switching_witness` |
| Lemma `lem-regular-lb` | `appendix/amo_lower_bound_fixed.tex:149-151` | `lem_regular_lb` |
| Lemma `lem-lower-bound-p` | `appendix/amo_lower_bound_fixed.tex:182-184` | `lem_lower_bound_p` |
| Theorem `thm:lower-bound` | `main.tex:204-206` | `thm_lower_bound`, `thm_lower_bound_cnf` |
| Corollary `cor:lower-bound-amk` | `main.tex:404-406` | `cor_lower_bound_amk`, `cor_lower_bound_amk_cnf` |
| Lemma `lem-project` | `appendix/dgpe.tex:2-4` | `lem_project` |
| Theorem `thm:amk-disjunctive-product` | `main.tex:415-417` | `thm_amk_disjunctive_product` |
| Lemma `lem-hall` | `main.tex:622-624` | `lem_hall` |
| Lemma `lem:conjunctivegridcompression1` | `main.tex:765-767` | `lem_conjunctive_grid_compression_unsat` |
| Theorem `thm:conjunctive-compression` | `main.tex:210-212` | `thm_conjunctive_compression` |
| Lemma `lem:disjointgridcompression3` | `main.tex:653-655` | `lem_reed_solomon_cover_free` |
| Lemma `lem-dis-grid-unsat` | `main.tex:825-827` | `lem_disjunctive_grid_compression_unsat` |
| Lemma `lem-dis-grid-sat` | `main.tex:834-837` | `lem_disjunctive_grid_compression_sat` |
| Theorem `thm:disjunctive-compression` | `main.tex:213-215` | `thm_disjunctive_compression` |

## Related formalizations

- [https://github.com/kpcpark/two-cnf-amo-lower-bound](https://github.com/kpcpark/two-cnf-amo-lower-bound) — Independent Lean 4 formalization referencing arXiv:2603.28954.
