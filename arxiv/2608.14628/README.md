# A Formal Framework for Higher-Order Spin Models via Hypergraphs, Polymatroids, and the Tutte Polynomial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Khallil Berrekkal, Joanna A. Ellis-Monaghan, Merijn Moody, and Clélia de Mulatier,
> *A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte polynomial*,
> `arXiv:2608.14628v1` (2026).

All declarations live in `namespace Papers.arxiv_2608_14628` and are exported through the top-level module `Papers/arxiv_2608_14628.lean`.

## Source & Attribution

- **Title**: *A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte polynomial*
- **Author(s)**: Khallil Berrekkal, Joanna A. Ellis-Monaghan, Merijn Moody, Clélia de Mulatier
- **Copyright**: Copyright © 2026 Khallil Berrekkal, Joanna A. Ellis-Monaghan, Merijn Moody, Clélia de Mulatier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14628 (`arXiv:2608.14628v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Paper Section | Summary |
| --- | --- | --- |
| `Papers/arxiv_2608_14628/HypergraphModels.lean` | Sections 2.1–2.2 | Multiset hypergraphs (`MultisetHypergraph`), bridge to canonical `MultiHypergraph`, hypergraphical models, partition functions, maximum-entropy distributions, model isomorphism (`ModelIso`), Propositions 2.11 and 2.13. |
| `Papers/arxiv_2608_14628/InteractionFamilies.lean` | Sections 2.3–2.4 | Interaction families (`InteractionFamily`), induced models, family isomorphisms, Vector Potts example, boolean families, binary reduction, Parity Ising (`parityIsingFamily`), boolean Parity Ising (`boolParityIsingFamily`), Delta Potts (`deltaPottsFamily`), And Ising (`andIsingFamily`), Propositions 2.17, 2.23, and 2.25. |
| `Papers/arxiv_2608_14628/LoopblindFamilies.lean` | Example 2.12, Section 2.5 | Graph-model equivalence and non-equivalence (`graphModel_deltaPottsTwo_iso_parityIsing`, `graphModel_andIsing_not_iso_parityIsing`, `graphModel_andIsing_not_iso_deltaPottsTwo`), loopblind families (`IsLoopblind`), Propositions 2.28–2.30. |
| `Papers/arxiv_2608_14628/RankFunction.lean` | Section 3.1 | Counting and rank functions (`countingFunc`, `rankFunc`), rank generating function (`rankGenFunc`), Delta Potts graph example, Proposition 3.4, Corollary 3.5, Theorem 3.6, rank deletion–contraction Theorem 3.8. |
| `Papers/arxiv_2608_14628/FunctionalRepresentation.lean` | Section 3.2 (part 1) | Solution sets, functional decompositions (`FuncDecomp`), functional representability (`IsFuncRepr`), contraction-closure (`IsContractionClosed`), positive and negative examples (`orFamily`, `mixFamily`), Propositions 3.11, 3.12, 3.15, and 3.16. |
| `Papers/arxiv_2608_14628/GlobalSatisfiability.lean` | Section 4 (global satisfiability) | Global satisfiability (`IsGloballySatisfiable`) for models and interaction families, and proof that contraction-closed finite families are globally satisfiable (`isGloballySatisfiable_of_contractionClosed`). |
| `Papers/arxiv_2608_14628/DeletionContraction.lean` | Section 3.2 (part 2) | Restricted interactions (`restrictedPhi`, `restrictedPhiDomain`), Proposition 3.18, induced hypergraph and model deletion–contraction (`contractHypergraph`, `deleteModel`, `contractModel`), Theorem 3.22 (`rankContract_eq_card_dep_add_contractModel`, `rankDelete_eq_deleteModel`), Corollary 3.23 (`partitionFunction_delcon`). |
| `Papers/arxiv_2608_14628/PolymatroidRank.lean` | Section 4 | Normalization, monotonicity, group–coset condition (`IsGroupCoset`), Submodularity Theorem 4.7 (`rankFunc_submodular`), Integer-valuedness Theorem 4.9 (`rankFunc_eq_nat_of_contractionClosed`), Polymatroid Rank Corollary 4.10 (`InteractionFamily.toPolymatroid`). |
| `Papers/arxiv_2608_14628/RelatedPolynomials.lean` | Section 5.1 | Poincaré polynomial (`poincarePoly`), `k`-polymatroid Tutte polynomial (`kPolymatroidTuttePoly`), multivariate Tutte polynomial (`multivariateTutte`), Proposition 5.4 specializations and model-level bridges. |
| `Papers/arxiv_2608_14628/IncidenceMatroid.lean` | Section 5.2.1 | Linear matroids (`linearMatroid` via `Matroid.vectorMatroid`), binary incidence matroids (`binaryIncidenceMatroid`), Proposition 5.9 (`boolParityIsing_rankFunc_eq_incidenceMatroid`), gauge invariance (Remark 5.10), cycle matroid and chromatic polynomial at `q = 2` (Remark 5.11). |
| `Papers/arxiv_2608_14628/ParityIsing.lean` | Sections 5.2, 5.2.2–5.2.3 | Proposition 5.5 (`boolParityIsing_properties`), Corollary 5.6 (`parityIsing_partitionFunction_delcon` and unamended counterexample), Proposition 5.12 (`boolParityIsing_contractEdgeVerts_eq_pivotSymmDiff`), pivot-dependence example, graphs with blisters (`IsGraphWithBlisters`) and Proposition 5.15 (`blister_contraction_pivot_iso`). |
| `Papers/arxiv_2608_14628/DeltaPotts.lean` | Section 5.3 | Proposition 5.17 (`deltaPotts_properties`), Proposition 5.19 (`deltaPotts_rankFunc_eq_hypergraphicalPolymatroid` via `MultiHypergraph.toPolymatroid`), Remark 5.20 weak colorings (`Hypergraph.IsProperColoring`), Proposition 5.21 (`deltaPotts_contractEdgeVerts_eq` and unamended counterexample), hypergraph Tutte polynomial Remark 5.22 (`hypergraphTuttePoly_eq_rankGenFunc`). |
| `Papers/arxiv_2608_14628/AndIsing.lean` | Section 5.4 | Proposition 5.23 (`andIsing_properties`), boolean polymatroid (`booleanPolymatroid`), Proposition 5.25 (`andIsing_rankFunc_eq_booleanPolymatroid`), Remark 5.26 transversals (`Hypergraph.IsVertexCover`), Proposition 5.27 (`andIsing_contractEdgeVerts_eq_sdiff`). |
| `Papers/arxiv_2608_14628/Witnesses.lean` | Counterexample & witnesses | Counterexample to unamended Proposition 2.28 (`loopless_uniqueness_unamended_counterexample`) and joint non-vacuity witnesses (`witness_contractionClosed_polymatroid`, `witness_graphWithBlisters_contraction`). |

## Formalization Notes

During formalization of `arXiv:2608.14628v1`, three minor statement-level discrepancies in `mainaxv.tex` were identified, each with an explicit counterexample and a sharp repair preserving all downstream results:

1. **Proposition 2.28 / Definition 2.27 (`prop:loopless_uniqueness`, `def:loopless`, `mainaxv.tex:597-608`, `arXiv:2608.14628v1`)**:
   The text assumes only that the unrestricted function `Φ^{|A|}` is non-constant rather than that the restricted map `s ↦ Φ^{|A|}(s|_A)` is non-constant. For the 2-state Delta Potts family (`deltaPottsFamily 2`), `k = 1`, and the multiset `A = {0, 0}`, `Φ^2` is non-constant, whereas `s ↦ Φ^2(s|_A)` is constantly `1` and matches both `A₁ = ∅` and `A₂ = {0}` (verified in `Papers.arxiv_2608_14628.loopless_uniqueness_unamended_counterexample`). Requiring non-constancy of `s ↦ Φ^{|A|}(s|_A)` yields the unique subset characterization in `InteractionFamily.loopblind_subset_unique` and `InteractionFamily.IsLoopblind`, and all downstream results hold verbatim.

2. **Corollary 5.6 (`cor:isingdelcon`, `mainaxv.tex:1411-1416`, `arXiv:2608.14628v1`)**:
   The contraction term is written with factor `v_e = e^{g_e} - 1`, whereas substituting `2 g` into Corollary 3.23 (`cor:partition_delcon`) via the isomorphism `Z(M(G; I^{Par-Is}); g) = exp(-∑_e g_e) Z(M(G; I^{B-Par-Is}); 2 g)` gives the factor `e^{2 g_e} - 1`. On the 1-vertex, 1-blister loopless hypergraph at `g_e = 1`, the `e^{g_e} - 1` formula evaluates to `1 + e^{-1}` rather than `e + e^{-1}` (verified in `Papers.arxiv_2608_14628.parityIsing_delcon_unamended_counterexample`). The corrected recurrence with `Complex.exp (2 * g e) - 1` is proved in `Papers.arxiv_2608_14628.parityIsing_partitionFunction_delcon`.

3. **Proposition 5.21 (`prop:potts_contraction`, `mainaxv.tex:1662-1676`, `arXiv:2608.14628v1`)**:
   Under Definition 3.20 (`def:induced_hyper_contraction`, `mainaxv.tex:1032-1036`), any edge `f ∈ E \ {e}` whose restricted interaction `ϕ̃^f` is constant contracts to `f^* = ∅`. For Delta Potts, whenever `|π(f)| = 1` (for example `e = {0, 1, 2}`, `f = {0, 1}`, pivot `v = 0`, where `π(f) = {0}`), `ϕ̃^f` is constantly `1` (since `Φ^1 ≡ 1`), so `f^* = ∅ ≠ π(f)` (verified in `Papers.arxiv_2608_14628.deltaPotts_contraction_unamended_counterexample`). The sharp formula `f^* = ∅` if `|π(f)| ≤ 1` and `f^* = π(f)` otherwise is proved in `Papers.arxiv_2608_14628.deltaPotts_contractEdgeVerts_eq`. Moreover, `Papers.arxiv_2608_14628.deltaPotts_projHypergraph_model_phi_eq` and `deltaPotts_projHypergraph_partitionFunction_eq` verify that the projected hypergraph `(V \ D, {π(f)})` induces the exact same interaction functions and partition function as the canonical contraction.
