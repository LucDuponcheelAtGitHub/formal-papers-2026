# VeloTree: Inferring Single-Cell Trajectories from RNA Velocity Fields with Varifold Distances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *VeloTree: Inferring single-cell trajectories from RNA velocity fields with varifold distances* (`arXiv:2604.02380v1`).

## Source & Attribution

- **Title**: *VeloTree: Inferring single-cell trajectories from RNA velocity fields with varifold distances*
- **Author(s)**: Elodie Maignant, Tim Conrad, Christoph von Tycowicz
- **Copyright**: Copyright © 2026 Elodie Maignant, Tim Conrad, Christoph von Tycowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02380 (`arXiv:2604.02380v1`); arXiv q-bio.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, and theorems in Sections 2.1, 3, 4.1, 4.2, and Appendix A of `arXiv:2604.02380v1`, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2604_02380`. (Section 5 of the paper consists of empirical benchmarks on synthetic `dyngen` datasets and mouse pancreatic endocrine scRNA-seq data, and contains no mathematical theorems.)

## Section-to-Module Mapping

| Source Section (`arXiv:2604.02380v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Sec. 2.1 & Sec. 3** — Oriented varifolds (Eq. 1), Gaussian tensor kernel $k_{\sigma_x, \sigma_t}$, inner product $\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$ (Eqs. 4–5), squared varifold distance $d_{W^\ast}(\gamma_1, \gamma_2)^2$ (Eq. 6), diffeomorphism stability (, Eq. 7), Nadaraya–Watson velocity smoothing (Eq. 8), dissimilarity matrix $\Delta_{ij}$ (Eq. 9) | `Papers.arxiv_2604_02380.Varifold` | `RegularCurve`, `orientedVarifoldEval`, `orientedVarifoldEval_subcurve_add`, `varifoldKernel`, `varifoldInner`, `varifoldDistSq`, `varifoldDistSq_diffeo_stability`, `nadarayaWatsonVelocity`, `dissimilarityMatrix` |
| **Sec. 4.1 (`\subsection{Assumptions}`) & Sec. 4.2** — Embedded rooted tree $T = (V, E, r) \hookrightarrow \mathbb{R}^d$, Assumptions 1–3, unique-path dissimilarity decomposition, four-case edge-pair classification | `Papers.arxiv_2604_02380.TreeEmbedding` | `EmbeddedRootedTree`, `SatisfiesAssumption1`, `SatisfiesAssumption2`, `SatisfiesAssumption3`, `dissimilarity`, `dissimilarity_eq_diag_add_offDiag`, `uniquePath_edge_pair_cases` |
| **Sec. 4.2 & Appendix A** — Simultaneous scale regime $\sigma_x, \sigma_t \to 0, \sigma_x \asymp \sigma_t$, linear self-norm lower bound, disjoint-edge decay, Lemma 1 (, Eq. 9), Lemma 2 (, Eq. 10) | `Papers.arxiv_2604_02380.AsymptoticOrthogonality` | `varifoldScaleFilter`, `varifoldInner_self_ge_linear`, `varifoldInner_disjoint_isLittleO`, `lemma1_consecutive_edges`, `lemma2_branching_edges` |
| **Sec. 4.2 (`\subsection{Results}`)** — Proposition 1 (, Eq. 8), asymptotic triangle inequality (Eq. 11), asymptotic four-points condition (Eq. 12), concrete $\mathbb{R}^2$ witnesses | `Papers.arxiv_2604_02380.TreeMetricAsymptotics` | `prop1_shortest_path_distance`, `edgeSupDissimilarity`, `asymptotic_triangle_inequality`, `asymptotic_four_points_condition`, `bifurcatingTreeWitness`, `collinearPathWitness` |
