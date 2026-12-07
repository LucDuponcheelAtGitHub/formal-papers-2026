# Signless Laplacian Spectral Conditions for Rainbow Matchings in a Collection of Bipartite Graphs (`arXiv:2608.26712v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhiwei Guo, Nanxi Pan, Li Li, and Yangyang Chen, *Signless Laplacian spectral conditions for rainbow matchings in a collection of bipartite graphs* (`arXiv:2608.26712v2`, `Main.tex`).

## Scope

- Every compiled definition, preliminary lemma (Lemmas 3.1–3.8), intermediate claim (Claim 1 and Cases 1.1–2.2), and main result (Theorems 2.1, 2.2, 2.3, Remark 2.1, Corollaries 2.1, 2.2) in `Main.tex` (`arXiv:2608.26712v2`) is formalized in Lean 4 inside `namespace Papers.arxiv_2608_26712` with **zero `sorry`s** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, together with non-vacuity and extremal tightness witnesses for every headline result.
- In Section 4 Case 1.2 (`Main.tex:331`), after relabeling $s = k$, the proper-subgraph bound applies to $i \in [k-1]$ (which suffices since $k \ge 2$). In Section 4 (`Main.tex:342, 344`), shift-rigidity is formalized both directly for Lemma 3.5 (`ShiftEquality.iso_of_shiftSeq_of_unique_nontrivial_component`) and via backward induction along `BipartiteShiftStep` (`MainResults.isExtremalLeft_backward_of_bipartiteShiftStep`, using `SpectralCalculations.signlessLapSpectralRadius_two_stars_lt` when $k = 2$).
- Section 5 (*Conclusions and final remarks*, `Main.tex:380-388`) quotes Theorem 5.1 (`Thm2b`, `\cite{Chen}`, *Linear Algebra Appl.* 743 (2026) 250–270) solely as external background motivation for future work on rainbow Hamilton cycles; it is neither proved nor used in `arXiv:2608.26712v2` and lies outside the results proved in this paper.

## Source & Attribution

- **Title**: *Signless Laplacian spectral conditions for rainbow matchings in a collection of bipartite graphs*
- **Author(s)**: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang Chen
- **Copyright**: Copyright © 2026 Zhiwei Guo, Nanxi Pan, Li Li, Yangyang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26712 (`arXiv:2608.26712v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2608.26712.lean` | Umbrella module re-exporting all submodules. |
| `Papers/arxiv-2608.26712/Defs.lean` | `HasMatching`, `matchingNumber`, `HasRainbowMatching`, `rainbowMatchingNumber`, `HasRainbowPerfectMatching`, `IsShifted`, `IsBipartiteShifted`, `KelmansShiftStep`, `ShiftStep`, `BipartiteShiftStep`, `extremalBipartiteGraph` ($K_{k-1,b} \cup \overline{K_{a-k+1}}$), `ExtremalBipartiteSet` ($\mathfrak E_{a,b,t}$), `sharpThreshold` ($b + k - 1$), `qDown` ($q_t^\downarrow$), `maxSpectralLevel` ($T$), `ExtremalCollectionClass` ($\mathfrak C_t$), `edgeSymmDiffDist`, `distToExtremalCollection` ($d_\triangle$), `matchingEdge` ($e_j$), `graphHr` ($H_r$), `quotientMatrixHr` ($B$), `cubicFactorHr` ($f$), and `charPolyHr` ($g = x f$). |
| `Papers/arxiv-2608.26712/BudanFourierBounds.lean` | Open-interval Budan–Fourier root bound (`budan_fourier_open_interval`) and positive-derivatives root exclusion (`no_roots_ge_of_derivs_pos`). |
| `Papers/arxiv-2608.26712/CharPolyHr.lean` | Expanded characteristic polynomial of $B$ and positivity of all derivatives at $x \ge b + k - 1$ (`charPolyHr_no_root_ge_sharpThreshold`). |
| `Papers/arxiv-2608.26712/CharPolyMatrixHr.lean` | Determinant computation showing $\det(xI - B) = g(x)$ (`charpoly_quotientMatrixHr`). |
| `Papers/arxiv-2608.26712/GraphHrDegrees.lean` | Connectedness, 4-part partition (`partitionHr`), surjectivity, vertex degrees, and part cardinalities of $H_r$. |
| `Papers/arxiv-2608.26712/GraphHrRowSums.lean` | Block row-sum identities for $Q(H_r)$ with respect to `partitionHr`. |
| `Papers/arxiv-2608.26712/GraphHrPartition.lean` | Verification that `partitionHr` is an equitable partition of $Q(H_r)$ (`isEquitablePartition_graphHr`). |
| `Papers/arxiv-2608.26712/Preliminaries.lean` | Section 3 Lemmas 3.1–3.4 and 3.6–3.7 (`lemma1b`–`lemma4b`, `lemma5b`, `lemma6b`): Kelmans/shift monotonicity and strict monotonicity, shifted-graph downward closure, rainbow-matching preservation (`exists_shifted_family`, `exists_bipartiteShifted_family`), equitable partition spectral radius, and subgraph monotonicity/rigidity. |
| `Papers/arxiv-2608.26712/ShiftEquality.lean` | Section 3 Lemma 3.5 (`lemma-equality-shift`, `iso_of_shiftSeq_of_unique_nontrivial_component`): shift-sequence equality characterization when the shifted graph has a unique nontrivial component and positive spectral radius. |
| `Papers/arxiv-2608.26712/SpectralCalculations.lean` | Exact $Q$-spectral radius of $K_{a,b}$, $G \cup \overline{K_W}$, $K_{k-1,b} \cup \overline{K_{a-k+1}}$, $H_k$, and $H_1$; Lemma 3.8 (`lemma_3_8`); strict spectral bound $q(H_r) < b + k - 1$ for $2 \le r \le k - 1$; and two-star bound for $k = 2$. |
| `Papers/arxiv-2608.26712/MainResults.lean` | Section 4 Claim 1 (`claim1_middle_edges_mem`), Cases 1.1–2.2, backward shift-rigidity, `matchingNumber_extremalBipartiteGraph`, `theorem_2_1`, `remark_2_1`, `corollary_2_1`, and non-vacuity/tightness witnesses. |
| `Papers/arxiv-2608.26712/Extensions.lean` | Section 2 & 4 extensions and stability: `theorem_2_2` (`Thm-high-members`), `theorem_2_3` (`thm-quant`), `corollary_2_2` (`cor-finite-gap`), and non-vacuity/extremal witnesses. |

## Paper-to-Lean Result Correspondence

| Source (`Main.tex`, `arXiv:2608.26712v2`) | Lean Declaration (`Papers.arxiv_2608_26712.*`) |
| :--- | :--- |
| Theorem 2.1 (`Thm1b`, L111–114) | `theorem_2_1` |
| Remark 2.1 (L116–118) | `remark_2_1`, `matchingNumber_extremalBipartiteGraph` |
| Corollary 2.1 (`cor1b`, L155–158) | `corollary_2_1` |
| Theorem 2.2 (`Thm-high-members`, L162–165) | `theorem_2_2` |
| Theorem 2.3 (`thm-quant`, L170–173) | `theorem_2_3` |
| Corollary 2.2 (`cor-finite-gap`, L183–186) | `corollary_2_2` |
| Lemma 3.1 (`lemma1b`, L199–201) | `signlessLapSpectralRadius_le_kelmans` |
| Lemma 3.2 (`lemma2b`, L205–207) | `signlessLapSpectralRadius_lt_kelmans_of_not_iso` |
| Lemma 3.3 (`lemma3b`, L211–213) | `isShifted_adj_of_le`, `isBipartiteShifted_adj_of_le` |
| Lemma 3.4 (`lemma4b`, L217–219) | `hasRainbowMatching_of_kelmans`, `exists_shifted_family`, `exists_bipartiteShifted_family` |
| Lemma 3.5 (`lemma-equality-shift`, L223–225) | `iso_of_shiftSeq_of_unique_nontrivial_component` |
| Lemma 3.6 (`lemma5b`, L252–254) | `signlessLapSpectralRadius_eq_quotient`, `isGreatest_root_charpoly_signlessLapSpectralRadius` |
| Lemma 3.7 (`lemma6b`, L258–260) | `signlessLapSpectralRadius_le_and_eq_iff_iso`, `subgraph_signlessLapSpectralRadius_le_and_eq_iff_iso` |
| Lemma 3.8 (`lemma7b`, L262–264) | `lemma_3_8`, `signlessLapSpectralRadius_completeBipartite_sum_bot`, `signlessLapSpectralRadius_lt_of_lt_completeBipartite_sum_bot` |
| Claim 1 (`claim1a`, L292–294) | `claim1_middle_edges_mem` |
| Cases 1.1, 1.2, 2.1, 2.2 (L326–348) | `case1_1_rainbowMatching`, `case1_2_contradiction`, `case2_1_eq_graphH1`, `case2_2_eq_graphHk` |
