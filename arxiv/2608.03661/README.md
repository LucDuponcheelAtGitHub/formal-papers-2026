# Refined Upper Bounds on Schur-Like Numbers (`arXiv:2608.03661v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Swaroop Hegde, Andrew Lott, Giorgis Petridis, and Nagendar Reddy Ponagandla**, *Refined upper bounds on Schur-like numbers* (`arXiv:2608.03661v1`).

## Source & Attribution

- **Title**: Refined upper bounds on Schur-like numbers
- **Authors**: Swaroop Hegde, Andrew Lott, Giorgis Petridis, and Nagendar Reddy Ponagandla
- **Copyright**: Copyright © 2026 Swaroop Hegde, Andrew Lott, Giorgis Petridis, and Nagendar Reddy Ponagandla (retained under the source license)
- **Source**: https://arxiv.org/abs/2608.03661 (`arXiv:2608.03661v1`, `math.CO`, `math.NT`, submitted August 4, 2026; updated August 5, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_03661/` (together with `Papers/arxiv_2608_03661.lean` and `README.md`) constitute an AI-generated mathematical formalization adapted from the `arXiv:2608.03661v1` LaTeX source, translating the paper's definitions, lemmas, propositions, theorems, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All proved results in Sections 1 and 2 of `arXiv:2608.03661v1` are formalized inside `namespace Papers.arxiv_2608_03661` using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Main upper bound** (`Papers.arxiv_2608_03661.hasMonoSchurLikeSolOn_of_schurLikeProd_le`, `Papers.arxiv_2608_03661.hasMonoSchurLikeSol_of_schurLikeProd_le`, `Papers.arxiv_2608_03661.isSchurLikeRamsey_of_schurLikeProd_le`): For positive integers $r, m, N$ with $N \ge \prod_{k=1}^r (1 + 2 k^{1/m})$, every $r$-coloring of $\{1, \ldots, N\}$ contains a monochromatic solution (with repeated variables allowed) to
  $$x_1 + \cdots + x_{m+1} = y_1 + \cdots + y_m.$$
- **Schur-like number inequalities** (`Papers.arxiv_2608_03661.schurLikeNumber_lt_schurLikeProd`, `Papers.arxiv_2608_03661.schurLikeNumber_lt_three_pow_mul_factorial`, `Papers.arxiv_2608_03661.two_pow_le_schurLikeNumber`): For all $m \ge 1$ and $r \ge 1$,
  $$2^r \le S_m(r) < \prod_{k=1}^r (1 + 2 k^{1/m}) \le 3^r (r!)^{1/m}.$$
- **Asymptotic regimes** (`Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_fixed`, `Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_log`):
  - For fixed $m \ge 1$, $S_m(r) \le 2^{r + o(r)} (r!)^{1/m}$ as $r \to \infty$.
  - Whenever $m(r) / \log r \to \infty$ as $r \to \infty$, $S_{m(r)}(r) \le 3^{r + o(r)}$ eventually.
- **Difference-colored graph induction** (`Papers.arxiv_2608_03661.isIndepSet_walkEndpointSet`, `Papers.arxiv_2608_03661.colorNeighborhood_walkEndpointSet_subset`, `Papers.arxiv_2608_03661.setWeight_verts_le_one`, `Papers.arxiv_2608_03661.setWeight_verts_lt_one`): On induced subgraphs $H$ of the complete graph on $\{1, \ldots, N + 1\}$ with edge coloring $\mathrm{col}(xy) = \phi(|x - y|)$ and vertex weights $w_H(u) = \prod_{k=1}^{d_H(u)} (1 + 2 k^{1/m})^{-1}$, walk-endpoint sets $Z_{i,j}$ ($0 \le j \le i \le m$) are color-$c$ independent in the absence of monochromatic Schur-like solutions, branch via $N_c^H(Z_{i,j}) \subseteq Z_{i+1,j} \cup Z_{i+1,j+1}$, and force $w_H(V(H)) \le 1$ (strictly $w_H(V(H)) < 1$ whenever $|V(H)| \ge 2$).

**Scope boundary**: The unnumbered concluding remark on page 5 stating that more careful bookkeeping with small Schur numbers yields $S_m(r) \le 5 \prod_{k=3}^r (1 + 2^{1 - 1/m} k^{1/m})$ is given without proof in `arXiv:2608.03661v1` and is not formalized here.

## Section-to-Module Mapping

| Paper section / item (`arXiv:2608.03661v1`) | Lean module | Key declarations (in `namespace Papers.arxiv_2608_03661`) |
|:--- |:--- |:--- |
| Section 1: Schur-like equation, $S_m(r)$, monotonicity, classical $m = 1$ specialization, and $2$-adic lower bound $S_m(r) \ge 2^r$ | `Papers/arxiv_2608_03661/Defs.lean` | `Papers.arxiv_2608_03661.HasMonoSchurLikeSol`, `Papers.arxiv_2608_03661.HasMonoSchurLikeSolOn`, `Papers.arxiv_2608_03661.IsSchurLikeRamsey`, `Papers.arxiv_2608_03661.schurLikeNumber`, `Papers.arxiv_2608_03661.schurLikeNumber_one_eq_schurNumber`, `Papers.arxiv_2608_03661.schurLikeNumber_anti_left`, `Papers.arxiv_2608_03661.twoAdicSchurColoring`, `Papers.arxiv_2608_03661.two_pow_le_schurLikeNumber` |
| Section 1 & Section 2: Product functional $\prod_{k=1}^r (1 + 2 k^{1/m})$, factorial comparison, degree-drop inequalities, and asymptotic error terms | `Papers/arxiv_2608_03661/ProductBounds.lean` | `Papers.arxiv_2608_03661.schurLikeProd`, `Papers.arxiv_2608_03661.schurLikeProd_le_three_pow_mul_factorial`, `Papers.arxiv_2608_03661.schurLikeProd_lt_three_pow_mul_factorial`, `Papers.arxiv_2608_03661.schurLikeFixedError`, `Papers.arxiv_2608_03661.isLittleO_schurLikeFixedError`, `Papers.arxiv_2608_03661.schurLikeLogError`, `Papers.arxiv_2608_03661.isLittleO_schurLikeLogError` |
| Section 2: Difference-colored complete graph on $\{1, \ldots, N+1\}$, signed-step walks $Z_{i,j}$, charge representation, color-degree $d_H(u)$, and weights $w_H$ | `Papers/arxiv_2608_03661/Defs.lean` | `Papers.arxiv_2608_03661.schurColorClass`, `Papers.arxiv_2608_03661.diffEdgeLabeling`, `Papers.arxiv_2608_03661.colorSubgraph`, `Papers.arxiv_2608_03661.walkEndpointSet`, `Papers.arxiv_2608_03661.exists_sum_eq_of_mem_walkEndpointSet`, `Papers.arxiv_2608_03661.subgraphColorDegree`, `Papers.arxiv_2608_03661.vertexWeight`, `Papers.arxiv_2608_03661.setWeight` |
| Section 2 & Section 1: Walk independence, branching, total weight bound $w_H(V(H)) \le 1$, and upper bounds on $S_m(r)$ | `Papers/arxiv_2608_03661/UpperBound.lean` | `Papers.arxiv_2608_03661.isIndepSet_walkEndpointSet`, `Papers.arxiv_2608_03661.colorNeighborhood_walkEndpointSet_subset`, `Papers.arxiv_2608_03661.setWeight_verts_le_one`, `Papers.arxiv_2608_03661.setWeight_verts_lt_one`, `Papers.arxiv_2608_03661.hasMonoSchurLikeSolOn_of_schurLikeProd_le`, `Papers.arxiv_2608_03661.schurLikeNumber_lt_schurLikeProd`, `Papers.arxiv_2608_03661.schurLikeNumber_lt_three_pow_mul_factorial`, `Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_fixed`, `Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_log` |
| Umbrella export | `Papers/arxiv_2608_03661.lean` | Re-exports `Defs`, `ProductBounds`, and `UpperBound` |
