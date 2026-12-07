# Vertex Energies of Splitting and Shadow Graphs (`arXiv:2603.19590v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Harshitha A, Madhumitha K V, and Sabitha D'Souza, *"Vertex energies of splitting and shadow graphs"*, `arXiv:2603.19590v1` (`vertex_energy.tex`).

## Source & Attribution

- **Title**: *Vertex energies of splitting and shadow graphs*
- **Author(s)**: Harshitha A, Madhumitha K, Sabitha D'Souza
- **Copyright**: Copyright © 2026 Harshitha A, Madhumitha K, Sabitha D'Souza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19590 (`arXiv:2603.19590v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, note, theorem, corollary, and remark in Sections 1–3 of `vertex_energy.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and no megatheorem axioms:

- **Section 1 definitions and identities (`Defs.lean`, backed by `PaperLib.Combinatorics.SimpleGraph.Energy`, `PaperLib.Combinatorics.SpectralGraph.ProductMatrix`, and `PaperLib.Combinatorics.SpectralGraph.VertexEnergy`)**: Recalls total graph energy $\mathcal{E}(G)$, vertex energy $\mathcal{E}_G(v) = (\mathrm{cfc}(|\cdot|, A(G)))_{v, v}$, its equivalence with the orthonormal eigenbasis sum $\sum_{i=1}^n |\lambda_i| u_{ik}^2$, the vertex-partition identity $\sum_{v \in V(G)} \mathcal{E}_G(v) = \mathcal{E}(G)$, and the four derived graph constructions: splitting graph $S'(G)$ (Definition 1), $m$-splitting graph $\mathrm{Spl}_m(G)$ (Definition 2), $2$-shadow graph $D_2(G)$ (Definition 3), and $m$-shadow graph $D_m(G)$ (Definition 4).
- **Splitting and $m$-splitting graphs (`Splitting.lean`)**: Proves Theorem 1 ($\mathcal{E}_{\mathrm{Spl}_m(G)}(v) = \frac{2m+1}{\sqrt{4m+1}} \mathcal{E}_G(v)$ on original vertices and $\frac{2}{\sqrt{4m+1}} \mathcal{E}_G(v)$ on split vertices), Remark 1 ($\mathcal{E}(\mathrm{Spl}_m(G)) = \sqrt{4m+1}\, \mathcal{E}(G)$), Corollary 1 ($\frac{3}{\sqrt{5}}$ and $\frac{2}{\sqrt{5}}$ scaling on $S'(G)$), and Remark 2 ($\mathcal{E}(S'(G)) = \sqrt{5}\, \mathcal{E}(G)$), holding unconditionally for all finite simple graphs (including graphs with zero eigenvalues).
- **Shadow and $m$-shadow graphs (`Shadow.lean`)**: Proves Theorem 2 ($\mathcal{E}_{D_m(G)}(r, v) = \mathcal{E}_G(v)$), Remark 3 ($\mathcal{E}(D_m(G)) = m\, \mathcal{E}(G)$), Corollary 2 ($\mathcal{E}_{D_2(G)}(r, v) = \mathcal{E}_G(v)$), and Remark 4 ($\mathcal{E}(D_2(G)) = 2\, \mathcal{E}(G)$).
- **Concrete witnesses (`Witnesses.lean`)**: Evaluates all formulas explicitly on the non-regular singular path graph $P_3$ and the non-bipartite complete graph $K_3$.

## Section-to-Module Mapping

| Source section (`vertex_energy.tex`) | Lean module(s) | Key declarations |
| :--- | :--- | :--- |
| Section 1: Introduction & Definitions 1–4 | `Defs.lean` (recalled from `PaperLib.Combinatorics.SpectralGraph.VertexEnergy`, `PaperLib.Combinatorics.SpectralGraph.ProductMatrix`, `PaperLib.Combinatorics.SimpleGraph.Energy`) | `Papers.arxiv_2603_19590.graphEnergy`, `Papers.arxiv_2603_19590.vertexEnergy`, `Papers.arxiv_2603_19590.vertexEnergy_eq_sum_orthonormalBasis`, `Papers.arxiv_2603_19590.sum_vertexEnergy_eq_energy`, `Papers.arxiv_2603_19590.splittingGraph`, `Papers.arxiv_2603_19590.multiSplittingGraph`, `Papers.arxiv_2603_19590.doubleShadowGraph`, `Papers.arxiv_2603_19590.shadowGraph` |
| Section 2: Theorem 1, Remark 1, Corollary 1, Remark 2 | `Splitting.lean` | `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph_original`, `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph_split`, `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph`, `Papers.arxiv_2603_19590.energy_multiSplittingGraph`, `Papers.arxiv_2603_19590.vertexEnergy_splittingGraph`, `Papers.arxiv_2603_19590.energy_splittingGraph` |
| Section 3: Theorem 2, Remark 3, Corollary 2, Remark 4 | `Shadow.lean` | `Papers.arxiv_2603_19590.vertexEnergy_shadowGraph`, `Papers.arxiv_2603_19590.energy_shadowGraph`, `Papers.arxiv_2603_19590.vertexEnergy_shadowGraph_two`, `Papers.arxiv_2603_19590.vertexEnergy_doubleShadowGraph`, `Papers.arxiv_2603_19590.energy_doubleShadowGraph` |
| Concrete intended-domain witnesses ($P_3$, $K_3$) | `Witnesses.lean` | `Papers.arxiv_2603_19590.pathGraph_three_twoSplitting_witness`, `Papers.arxiv_2603_19590.pathGraph_three_splitting_witness`, `Papers.arxiv_2603_19590.pathGraph_three_shadow_witness`, `Papers.arxiv_2603_19590.completeGraph_fin_three_splitting_shadow_witness` |

## Formalization Notes

None.
