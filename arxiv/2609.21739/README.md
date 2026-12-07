# Range of Clique Counts in Graphs (`arXiv:2609.21739`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Range of Clique Counts in Graphs* by Mihir Neve, Alexey Pokrovskiy, and
Andrey Shapiro (`arXiv:2609.21739`).

## Source & Attribution

- **Title**: *Range of Clique Counts in Graphs*
- **Author(s)**: Mihir Neve, Alexey Pokrovskiy, Andrey Shapiro
- **Copyright**: Copyright © 2026 Mihir Neve, Alexey Pokrovskiy, Andrey Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21739 (`arXiv:2609.21739v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a finite simple graph $G$, let $\gamma(G)$ denote the total number of cliques in $G$ (including
the empty clique and singletons), and let $\Gamma(n) = \{\gamma(G) : |V(G)| = n\}$ denote the set
of clique counts attainable by $n$-vertex simple graphs.

This formalization provides a complete, unconditional proof under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of every definition, intermediate lemma, claim, and theorem in
`arXiv:2609.21739`, including:

- **Main lower bound (Theorem 1.2)**: $|\Gamma(n)| \ge 2^{n - 4 \ln(2) \log_2^3(n)}$ for all
  sufficiently large $n$ (`eventually_two_rpow_le_card_cliqueCountRange`,
  `eventually_two_rpow_le_ncard_cliqueCountRange`).
- **Erdős–Erné bounds (Theorem 1.1)**: $2^{n - 6 n^{5/6}} \le |\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$
  for all sufficiently large $n$ (`eventually_erdos_erne_bounds`,
  `card_cliqueCountRange_isLittleO`).
- **Two-sided logarithmic bounds (Section 5)**:
  $n - 4 \ln(2) \log_2^3(n) \le \log_2 |\Gamma(n)| \le n - 0.4 \log_2(n)$ for all sufficiently
  large $n$ (`eventually_logb_card_cliqueCountRange_between`).

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_21739/Defs.lean` | Sections 1, 2, 4 | `cliqueCount`, `indepCount`, `cliqueCountRange`, `card_add_one_le_cliqueCount`, `cliqueCount_le_two_pow_card`, `cliqueCountRange_three`, `IsTransversal`, `transversalEquivPi`, `cliqueSum`, `cliqueCount_cliqueSum`, `familyCliqueSum`, `cliqueCount_familyCliqueSum` |
| `Papers/arxiv_2609_21739/Intervals.lean` | Sections 1, 4 | `coreCliqueSize`, `maxStepExp`, `intervalSeq`, `numIntervals`, `mixedRadixCoord`, `exists_lt_mixedRadixCoord_ne_and_sum_ne`, `relaxedSeq`, `relaxedNumIntervals`, `numIntervals_le_relaxedNumIntervals`, `eventually_vertexCount_le`, `eventually_four_log_two_logb_cube_le_six_rpow` |
| `Papers/arxiv_2609_21739/BaseGraph.lean` | Section 3 (Fig. 1) | `coreCliqueSet`, `satelliteVertex`, `satellitePart`, `psi`, `partA`, `partB`, `partBHalf`, `partD`, `partE`, `activeVectors`, `baseGraph`, `baseGraph_isClique_core`, `baseGraph_adj_satellite_satellite` |
| `Papers/arxiv_2609_21739/BaseGraphCount.lean` | Section 3 (Lemma 3.1) | `commonCoreNeighbors`, `restrictionCount`, `cliqueCount_baseGraph_eq_sum_transversals`, `card_commonCoreNeighbors`, `baseGraphConst`, `baseGraphCarry`, `cliqueCount_baseGraph`, `exists_baseGraph_family` |
| `Papers/arxiv_2609_21739/ErdosErne.lean` | Section 1 (Thm. 1.1) | `binOnes`, `binOnes_add_le`, `card_filter_binOnes_le`, `binOnes_indepCount_le`, `binOnes_cliqueCount_le`, `card_cliqueCountRange_isLittleO`, `eventually_logb_card_cliqueCountRange_le` |
| `Papers/arxiv_2609_21739/MainTheorem.lean` | Sections 1, 4, 5 | `gluedVertexCount`, `gluedBaseGraph`, `constructedGraph`, `cliqueCount_constructedGraph`, `claim_injection`, `exists_injective_cliqueCount_family`, `eventually_two_rpow_le_card_cliqueCountRange`, `eventually_erdos_erne_bounds`, `eventually_logb_card_cliqueCountRange_between` |
