# Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs (Corrigendum)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the corrigendum by Abeer M. Albalahi and Akbar Ali (`arXiv:2609.10561v1`), proving that every $k$-cyclic graph of order $n$ ($0 \le k \le n - 2$) maximizing the symmetric division deg ($\mathrm{SDD}$) index has maximum degree $n - 1$.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Corrigendum to "On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs [J. Math. 2022, (2022) \#7783128]"*
- **Author(s)**: Abeer M. Albalahi, Akbar Ali
- **Copyright**: Copyright © 2026 Abeer M. Albalahi, Akbar Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10561 (`arXiv:2609.10561v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `8bAug26_Corrigendum_Max_SDD.tex` (`arXiv:2609.10561v1`).
- **Coverage**: Formalizes all definitions, intermediate $\mathrm{SDD}$-weight monotonicity and difference identities, the edge-transfer operation and edge-transfer lemma (`lem:transfer`), Claim 1 (independence outside $N_G[v]$), and Proposition 1 (`thm:main`), together with concrete $n = 4$ domain witnesses (`pathGraph 4` edge transfer and `starGraph (0 : Fin 4)` extremality).

## Canonical Library Definitions Reused

- **Neighborhoods**: `SimpleGraph.closedNeighborSet`, `SimpleGraph.closedNeighborFinset` (`PaperLib.Combinatorics.Domination.Basic`).
- **Symmetric division deg index**: `SimpleGraph.sddWeight`, `SimpleGraph.symmetricDivisionDegIndex`, `SimpleGraph.edgeDegreeSum` (`PaperLib.Combinatorics.TopologicalIndex.Ratio` and `Degree`).
- **Cyclomatic number & low-cyclicity classes**: `SimpleGraph.cyclomaticNumber`, `SimpleGraph.IsUnicyclic`, `SimpleGraph.IsBicyclic`, `SimpleGraph.IsTricyclic` (`PaperLib.Combinatorics.SimpleGraph.CycleSpace` and `PendantPruning`), plus Mathlib's `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.starGraph`, and `SimpleGraph.pathGraph`.

## Module & Theorem Map

All declarations live in `namespace Papers.arxiv_2609_10561` and are re-exported by `Papers/arxiv_2609_10561.lean`.

| Module | Source correspondence (`8bAug26_Corrigendum_Max_SDD.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_10561/Transfer.lean` | Definitions (lines 33–42), cited weight monotonicity (lines 43–52), edge-transfer lemma (`lem:transfer`, lines 54–62) | `IsKCyclic`, `isKCyclic_iff_connected_cyclomaticNumber`, `sddWeight_lt_sddWeight_of_le_lt`, `transferEdges`, `sdd_sub_transferEdges_eq`, `sdd_sub_transferEdges_lt_zero` |
| `Papers/arxiv_2609_10561/IndependentComplement.lean` | Claim 1 (lines 73–154) | `isIndepSet_compl_closedNeighborSet_of_isMax_sdd`, `induce_compl_closedNeighborSet_eq_bot_of_isMax_sdd` |
| `Papers/arxiv_2609_10561/MaxDegree.lean` | Proposition 1 (`thm:main`, lines 65–72, 157–374) and $n = 4$ witnesses | `maxDegree_eq_card_sub_one_of_isMax_sdd`, `pathGraph_four_transfer_witness`, `starGraph_four_max_sdd_witness` |
