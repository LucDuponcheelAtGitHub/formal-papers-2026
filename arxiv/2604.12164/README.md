# Phylogenetic Inference under the Balanced Minimum Evolution Criterion via Semidefinite Programming (`arXiv:2604.12164v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: P. Skums, *Phylogenetic Inference under the Balanced Minimum Evolution Criterion via Semidefinite Programming*, `arXiv:2604.12164v1` (`main.tex`).

None.

Formalization notes on typographic conventions in `main.tex`:
- Equation `\label{eq:matrformBME}` (`main.tex:178`) writes the upper summation index as $H$ where $K$ denotes the tree height bound (`main.tex:92`).
- McCormick constraints `\label{constr:mccorm1}`–`\label{constr:mccorm4}` (`main.tex:326-329`) write $L$ for the depth upper bound $K$ (`main.tex:204`).

## Source & Attribution

- **Title**: *Phylogenetic Inference under the Balanced Minimum Evolution Criterion via Semidefinite Programming*
- **Author(s)**: P. Skums
- **Copyright**: Copyright © 2026 P. Skums (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12164 (`arXiv:2604.12164v1`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, matrix formulations, Lemma 1, the SDP relaxation (`\label{constr:zdef}`–`\label{obj:SDP}`) and its convexity and structural properties, `s`-rounding, `p`-rounding, and Pauplin cherry agglomeration in Section 2 of `main.tex` (`arXiv:2604.12164v1`), verified inside `namespace Papers.arxiv_2604_12164`. Experimental solver runs, heuristic benchmarks, and performance profile figures in Section 3 (and the supplementary empirical figures/tables in `anc/BME_SDP_supplement.pdf`) are empirical evaluations and are not part of the formalized theorem statements.

## Module Map

- `Papers/arxiv_2604_12164.lean` — Root module re-exporting all five submodules.
- `Papers/arxiv_2604_12164/TreeMatrix.lean` — Exact tree height $K = \max_i \rho_i$, LCA depth $\sigma_{ij}$, distance identity $\delta_{ij} + 2\sigma_{ij} = \rho_i + \rho_j$, Kraft equalities, Gram factorization $B^{(k)} = (U^{(k)})^\top U^{(k)}$ and $\Sigma = \sum_{k=0}^K \beta_k B^{(k)} \succeq 0$ (Lemma 1), rooted BME Hadamard-product formulations, Schur product positivity, and `PhylogeneticTree` specializations.
- `Papers/arxiv_2604_12164/UnrootedBME.lean` — Full binary unrooted trees `IsFullBinaryTree`, edge-subdivision rooting `SimpleGraph.subdivideEdge` with exact path-distance adjustment ($\delta'_{ij} = \delta_{ij}$ on the same side, $\delta'_{ij} = \delta_{ij} + 1$ across the root edge), induced rooted shape `rootShape` and internal-edge cherry characterization `mem_cherries_rootShape_iff`, adjusted weights $\tilde{\beta}_0 = \tilde{\beta}_1 = 2$, unrooted BME matrix identity, and `SimpleGraph.quartetTree` instantiation.
- `Papers/arxiv_2604_12164/SDPRelaxation.lean` — Moment definitions ($z_i, s_i, z_i^{(k)}, s_i^{(k)}, q_i^{(k)}$), the full SDP feasible region `IsBMEFeasible` and its convexity (`convex_isBMEFeasible`), Shor lifting Schur-complement equivalence (`shorBlockMat_posSemidef_iff`), $2\times 2$ Cauchy–Schwarz moment PSD characterization, McCormick box envelope verification (`Optimization.IsMcCormickEnv`), exact lifting of rooted/unrooted trees, SDP lower bounds, and `n = 3, 4` non-vacuity witnesses.
- `Papers/arxiv_2604_12164/Rounding.lean` — `s`-rounding clade recovery (`recoverClusterMatrix`), PSD and $[0,1]$ entry bounds, exact tree recovery, inseparability count $C_{ij}$ cherry selection (`sRounding_cherry_of_max_inseparabilityCount`, `sRounding_cherry_of_max_inseparabilityCount_unrooted`), and `p`-rounding distance profile matrix $\Delta = \sum_{k=0}^K \beta_k Y^{(k)} = (2^{-\delta_{ij}})$, strict cherry separation ($3/2$ vs $\ge 7/4$ for both rooted and unrooted trees), and optimal $L$-matching cherry recovery (`pRounding_matching_cherries_of_min`, `pRounding_matching_cherries_of_min_unrooted`, `exists_cherry_matching_of_card_le`, `exists_cherry_matching_of_card_le_unrooted`).
- `Papers/arxiv_2604_12164/Agglomeration.lean` — Order-preserving remainder reindexing `restOrderEmb`, Pauplin dissimilarity matrix averaging `agglomerateMatrix`, rooted cherry contraction `contractCherry`, unrooted induced-graph cherry contraction `contractCherryGraph` preserving full-binary tree structure and distances, exact rooted/unrooted BME objective update identities, and 3-to-2 and 4-to-3 concrete witnesses.
