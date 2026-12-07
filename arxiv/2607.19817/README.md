# Energy and independence number (`arXiv:2607.19817`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hitesh Kumar and Shivaramakrishna Pragada, *Energy and independence number*, proving Fajtlowicz's graph-energy conjecture $\mathcal{E}(G) \ge 2(n - \alpha(G))$ and all companion bounds from the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source checked: `energy_independence.tex` (`arXiv:2607.19817`, staged `SOURCE_LICENSE.txt` dated `2026-07-22` without a `vN` suffix, `arxiv_metadata.json` absent — *Energy and independence number* by Hitesh Kumar and Shivaramakrishna Pragada).

None.

## Source & Attribution

- **Title**: *Energy and independence number*
- **Author(s)**: Hitesh Kumar, Shivaramakrishna Pragada
- **Copyright**: Copyright © 2026 Hitesh Kumar, Shivaramakrishna Pragada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19817 (`arXiv:2607.19817v1`; staged `SOURCE_LICENSE.txt`, dated `2026-07-22`, omits a `vN` suffix and `arxiv_metadata.json` is absent); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live in `namespace Papers.arxiv_2607_19817`, built on canonical `SimpleGraph`, `Matrix`, spectral/SDP, domination, Lovász/Schrijver theta, and fractional-coloring types from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Formalized results**:
  - **Main theorem (Section 1 / Section 3)**: `two_mul_card_sub_indepNum_le_energy` and `fajtlowicz_conjecture_energy_ge` ($\mathcal{E}(G) \ge 2(n - \alpha(G))$), settling Fajtlowicz's Conjecture 1.1.
  - **Section 1 corollaries and structural hierarchy**:
    - Vertex cover bound (`two_mul_vertexCoverNum_toNat_le_energy`, `two_mul_le_energy_of_vertexCoverNum_eq`), proving $\mathcal{E}(G) \ge 2\tau(G)$ via Gallai's identity (`SimpleGraph.indepNum_add_vertexCoverNum`, `vertexCoverNum_toNat_eq_card_sub_indepNum`).
    - Adjacency inertia bounds (`two_mul_max_inertia_le_energy`, `two_mul_posInertia_le_energy`, `two_mul_negInertia_le_energy`, `two_mul_card_pos_adjEigenvalues_le_energy`, `two_mul_card_neg_adjEigenvalues_le_energy`), resolving Aouchiche–Hansen Conjectures #20 and #21 via Cvetković's inertia bound (`indepNum_le_min_card_sub_inertia`).
    - Sandwich hierarchy (`theta_projectiveRank_fractionalChromatic_chain`) connecting $\alpha(G) \le \vartheta^-(G) \le \vartheta(G) \le \xi_f(\overline{G}) \le \chi_f(\overline{G})$, yielding `two_mul_card_sub_schrijverTheta_le_energy`, `two_mul_card_sub_lovaszTheta_le_energy` (resolving Abiad et al. Conjecture 6.1), `two_mul_card_sub_projectiveRank_compl_le_energy`, `two_mul_card_sub_fractionalChromaticNumber_compl_le_energy`, and `energy_ge_hierarchy_bounds`.
  - **Section 2 neighbourhood deletion inequality**:
    - Semidefinite formulation of graph energy (`isLeast_two_mul_trace_energySDPSet`, `isLeast_trace_energySDPSet`, `energy_eq_two_mul_sInf_trace`).
    - Schur-complement vertex-deletion bound (`energy_deleteClosedNeighborhood_le_two_mul_trace`), edge inequality on $B = P + Q$ (`edge_adjAbsMatrix_inequality`), trace sum bound (`two_mul_sum_trace_vertexDeletedSchurPos_le`), and the full neighbourhood deletion inequality (`neighbourhood_deletion_inequality`).
  - **Tightness & canonical examples**: Tightness on $K_n$ (`energy_eq_two_mul_card_sub_indepNum_top`), exact verification on $K_3$ (`benchmark_complete_fin_three`), characteristic polynomial and exact energy $2 + 2\sqrt{5}$ of $C_5$ (`charpoly_adjMatrix_cycleGraph_five`, `energy_cycleGraph_five`), and strict separation $2(5 - \vartheta(C_5)) < 2(5 - \alpha(C_5)) < \mathcal{E}(C_5)$ (`benchmark_cycleGraph_five`).
  - *Note on background citations*: The introduction briefly quotes a prior historical inequality of Wang and Ma involving odd-cycle counts (equation `(1.2)` in the preprint) as motivational context; all original claims and corollaries proved in the paper itself are formalized.

## Module Map

| Module | Summary | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2607_19817.lean`](Papers/arxiv_2607_19817/) | Root export module re-exporting all submodules | — |
| [`EnergySDP.lean`](Papers/arxiv_2607_19817/EnergySDP.lean) | Closed-neighbourhood deletion bounds (`SimpleGraph.deleteClosedNeighborhood`), disjoint-sum additivity, spectral parts `P, Q, B`, and SDP characterization | `indepNum_deleteClosedNeighborhood_add_one_le`, `energy_sum`, `adjPosPart`, `adjNegPart`, `adjAbsMatrix`, `energySDPSet`, `isLeast_trace_energySDPSet`, `energy_eq_two_mul_sInf_trace` |
| [`HierarchyBounds.lean`](Papers/arxiv_2607_19817/HierarchyBounds.lean) | Gallai's identity corollaries, Cvetković's inertia bound, projective rank `ξ_f`, and the full relaxation chain | `indepNum_le_card`, `vertexCoverNum_toNat_eq_card_sub_indepNum`, `indepNum_le_min_card_sub_inertia`, `HasProjectiveRep`, `projectiveRank`, `theta_projectiveRank_fractionalChromatic_chain` |
| [`DeletionInequality.lean`](Papers/arxiv_2607_19817/DeletionInequality.lean) | Diagonal positivity, Schur-complement feasibility, edge inequality on `B`, trace sum bound, and Lemma 2.2 | `vertexDeletedSchurPos`, `vertexDeletedSchurNeg`, `energy_deleteClosedNeighborhood_le_two_mul_trace`, `edge_adjAbsMatrix_inequality`, `two_mul_sum_trace_vertexDeletedSchurPos_le`, `neighbourhood_deletion_inequality` |
| [`MainTheorem.lean`](Papers/arxiv_2607_19817/MainTheorem.lean) | Inductive proof of Theorem 1.2, Section 1 corollaries, and `K_n`, `K_3`, `C_5` benchmarks | `two_mul_card_sub_indepNum_le_energy`, `fajtlowicz_conjecture_energy_ge`, `two_mul_vertexCoverNum_toNat_le_energy`, `two_mul_max_inertia_le_energy`, `energy_ge_hierarchy_bounds`, `benchmark_complete_fin_three`, `benchmark_cycleGraph_five` |

## Verification

Build and inspect axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_19817'
lake exe axioms --module 'Papers.arxiv_2607_19817'
```
