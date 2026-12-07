# Formalization of `arXiv:2601.00621v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenqian Zhang, *Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`), carried out strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some lemmas on spectral radius of graphs: including an application*
- **Author(s)**: Wenqian Zhang
- **Copyright**: Copyright © 2026 Wenqian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00621 (`arXiv:2601.00621v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Module Map

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| `Papers.«arxiv-2601.00621».Defs` | Walk counts, generating series, multipartite denominator terms, disjoint path unions, $K_2$-joins, planar cycle-free family, extremal candidates | Sections 1–3 (`\label{cycle-planar}`, `\label{multi-set}`) |
| `Papers.«arxiv-2601.00621».MultipartiteWalkSeries` | Subgraph/copy monotonicity, walk-series summability, complete $r$-partite walk-series formula, join comparisons | Section 2: Lemma 2.2 (`\label{subgraph}`), Lemma 2.3 (`\label{exist}`), Theorem 2.1 (`\label{multi-set}`) |
| `Papers.«arxiv-2601.00621».WalkEvaluation` | Walk-count shift identity, binomial partial-sum estimate, `hasse ℤ` reflection bound, crossing-walk series bound | Section 3: Lemma 3.1 (`\label{w-difference}`), Fact 1, Claim 1, Lemma 3.2 (`\label{w-evaluation}`) |
| `Papers.«arxiv-2601.00621».PathShiftLemmas` | One-path, two-path, and three-path shift inequalities for spectral radii of joins | Section 1 & 3: Lemma 1.1 (`\label{1-path}`), Lemma 1.2 (`\label{2-path}`), Lemma 1.3 (`\label{3-path}`) |
| `Papers.«arxiv-2601.00621».PlanarJoinForest` | Straight-line planarity of $K_2 \vee P_m$, $K_2 \vee \bigcup_i P_{n_i}$, and $K_{2,m}$; linear-forest decomposition | Section 4: planarity and forest structure |
| `Papers.«arxiv-2601.00621».PlanarBridgeSurgery` | Common-neighborhood degree (`≤ 2`) and $K_5$-minor acyclicity; bridge and leaf surgery | Section 4 (`\label{spanning}`, Claim 4, Claim 5) |
| `Papers.«arxiv-2601.00621».PlanarCycleSurgery` | Claim 5 surgical rerouting and $C_\ell$-freeness iff $n_1 + n_2 + 3 \le \ell$ | Section 4: Claim 5, Observation (`XLF`) |
| `Papers.«arxiv-2601.00621».PlanarExtremalCandidates` | Claim 6 edge addition and `IsCycleFreePlanar` membership of $K_{2,n-2}$ and both extremal candidates | Section 4 (`\label{spanning}`, `\label{cycle-planar}`) |
| `Papers.«arxiv-2601.00621».PlanarPerronClaims` | Connectedness, $\sqrt{2n-4}$ lower bound, Euler cut bounds, Perron scaling, Claims 1–4 | Section 4 (`\label{spanning}`, Claims 1–4) |
| `Papers.«arxiv-2601.00621».PlanarSpanning` | Claim 5, Claim 6, and spanning $K_2 \vee \overline{K_{n-2}}$ linear-forest decomposition | Section 4: Lemma 4.1 (`\label{spanning}`) |
| `Papers.«arxiv-2601.00621».ExtremalPlanarCycles` | Complete characterization of $\mathrm{SPEX}(\mathcal{G}_{n,\ell})$ for $n \ge 1.8 \times 10^{17}$, $5 \le \ell \le n$, and non-vacuity checks | Section 1 & 4: Theorem 1.4 (`\label{cycle-planar}`) |
| `Papers.«arxiv-2601.00621»` | Root export module re-exporting all submodules | Full paper |

## Main Results

- **Lemma 1.1 (`\label{1-path}`)**: `graphSpectralRadius_join_pathShiftOne_lt` (generalized to allow $n_2 = 0$).
- **Lemma 1.2 (`\label{2-path}`)**: `graphSpectralRadius_join_pathShiftTwo_lt`.
- **Lemma 1.3 (`\label{3-path}`)**: `graphSpectralRadius_join_pathShiftThree_lt`.
- **Theorem 1.4 (`\label{cycle-planar}`)**: `mem_spex_cycleFreePlanar_small_iff`, `spex_cycleFreePlanar_eq_small` (Case (i)), and `mem_spex_cycleFreePlanar_large_iff`, `spex_cycleFreePlanar_eq_large` (Case (ii)).
- **Theorem 2.1 (`\label{multi-set}`)**: `sum_multipartiteTerm_multipartiteEmbed` and `sum_multipartiteTerm_multipartiteEmbed_subset`.
- **Lemma 2.2 (`\label{subgraph}`)**: `Subgraph.graphSpectralRadius_le`, `Connected.graphSpectralRadius_lt_of_subgraph_ne_top`, `Connected.graphSpectralRadius_eq_iff_eq_top`, `Connected.graphSpectralRadius_le_and_eq_top_iff`, `Connected.graphSpectralRadius_lt_of_subgraph_ne_top_of_nonempty`, `Connected.graphSpectralRadius_le_and_eq_top_iff_of_nonempty`, `graphSpectralRadius_mono`, `Connected.graphSpectralRadius_le_and_eq_iff`, `Connected.graphSpectralRadius_lt_of_lt`.
- **Lemma 2.3 (`\label{exist}`)**: `summable_walkCount_div_pow`.
- **Lemma 3.1 (`\label{w-difference}`)**: `walkCount_pathGraph_sum_eq_add_crossing` and `walkCount_pathGraph_sum_sub`.
- **Lemma 3.2 (`\label{w-evaluation}`)**: `crossingWalkCount_series_pathGraph_le` and `crossingWalkCount_series_le_of_iso_pathGraph`.
- **Lemma 4.1 (`\label{spanning}`)**: `exists_adj_dominating_pair_of_mem_spex`, `nonempty_copy_joinK2_bot_of_mem_spex`, `exists_spanning_le_iso_joinK2_bot_of_mem_spex`, and `exists_iso_joinK2_disjointPaths_of_mem_spex`.
