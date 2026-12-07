# Effect of Edge-Stretching on Steklov Eigenvalues and Sharp Steklov Eigenvalue Bounds on Leaf-Boundary Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jiangdong Ai, Yizhe Ji, Xiaopan Lian, and Kun Yang**, *"Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds on leaf--boundary trees"*, `arXiv:2603.26251v1`.

## Formalization Notes

The notes below record three boundary-case statement and proof discrepancies encountered while formalizing `arXiv:2603.26251v1` (`final2.tex`), together with their Lean counterexamples and amended formulations.

### 1. Two-Vertex Tree `K₂` (`|V| = 2`) in Corollary 2.3 and Theorem 1.8

- **Source location**: Corollary 2.3 (`final2.tex:411-420`) and Theorem 1.8 (`final2.tex:345-351`).
- **Note**: Section 2.1 states the standing assumption *"Throughout the general graph discussion, we assume that no two boundary vertices are adjacent"* (`final2.tex:362`), and Corollary 2.3 states that $\lambda_k(T, \delta\Omega) \le 1$ for every tree $T$ with leaf boundary $\delta\Omega$, arguing at `final2.tex:417` that *"For a tree with leaf boundary, no two boundary vertices are adjacent and each has degree $1$. Hence $L_{\delta\Omega\delta\Omega} = I$"*, while Theorem 1.8 uses Corollary 2.3 to state $\lambda_k(T, \delta\Omega) \le \min\{1, 16 D k / \ell\}$ for every tree $T$ with $\ell$ leaves and maximum degree at most $D$. Unlike Theorem 1.4 (`final2.tex:235`), which assumes $D \ge 2$, neither Corollary 2.3 nor Theorem 1.8 excludes the two-vertex tree $K_2$. On $K_2$ ($|V| = 2$, $\ell = 2$, $D = 1$), both vertices have degree $1$, so $\delta\Omega = V$ and the two boundary leaves are adjacent, giving $L_{\delta\Omega\delta\Omega} = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix} \neq I$ and $\lambda_2(K_2, \delta\Omega) = 2 > 1 = \min\{1, 16 \cdot 1 \cdot 2 / 2\}$.
- **Counterexample in Lean**: `Papers.arxiv_2603_26251.k2_steklovEigenvalue_two_eq_two` (`Papers/arxiv_2603_26251/NumericalMismatch.lean`).
- **Formalized statement**: Adding `3 ≤ Fintype.card V` (equivalently `2 ≤ T.maxDegree` for trees, proved in `two_le_maxDegree_iff_three_le_card`) ensures that no two leaves are adjacent (`hT.connected.not_adj_of_isLeaf_of_isLeaf`). Under `3 ≤ Fintype.card V`, Corollary 2.3 and Theorem 1.8 are proved in `Papers.arxiv_2603_26251.dtnMatrix_le_one_of_isTree`, `Papers.arxiv_2603_26251.steklovEigenvalue_le_one_of_isTree` (`DirichletToNeumann.lean`), and `Papers.arxiv_2603_26251.steklovEigenvalue_le_min_one_sixteen_mul_of_isTree` (`HigherLambdaK.lean`), with matching versions directly under the standing non-adjacency hypothesis `T.IsIndepSet (T.leafFinset : Set V)` (`*_of_isIndepSet`); moreover, `steklovEigenvalue_le_sixteen_mul_of_isTree` proves the `16 D k / \ell` bound unconditionally for all finite trees including `K₂`.

### 2. Root Branching Factor `m₀ = 1` in Definition 1.5 and Theorem 1.6

- **Source location**: Definition 1.5 (`final2.tex:255-261`) and Theorem 1.6 (`final2.tex:323-330`).
- **Note**: Definition 1.5 fixes $h \ge 1$ and integers $m_0, \dots, m_{h-1} \ge 1$, defines $T(\mathbf{m})$ so that every vertex at depth $t$ has $m_t$ children, and states that *"Its leaves are precisely the vertices at depth $h$, and we take $\delta\Omega$ to be the leaf set."* Under the paper's definition of the leaf set as the set of vertices of degree one (`final2.tex:158`), when $m_0 = 1$ the root at depth $0$ has $m_0 = 1$ child and no parent, so the root also has degree $1$. In that case the degree-one leaf set has cardinality $1 + N_h > N_h$; for $h = 1$ and $\mathbf{m} = (1)$ ($T(1) \cong K_2$), the degree-one leaf set has $2$ vertices with Steklov eigenvalues $0$ and $2$, whereas Theorem 1.6 counts $1 + (1 - 1) \cdot 1 = 1 = N_1$ eigenvalue.
- **Counterexample in Lean**: `Papers.arxiv_2603_26251.balancedTree_one_root_mem_leafFinset` and `Papers.arxiv_2603_26251.balancedTree_one_leafFinset_ne_last_level` (`Papers/arxiv_2603_26251/NumericalMismatch.lean`).
- **Formalized statement**: Defining the rooted depth-$h$ boundary (`levelRegularBoundary h c` on `balancedTree h c` and `depthBoundary T o h` on arbitrary finite rooted balanced trees `(T, hT, o)`) makes Theorem 1.6 hold unconditionally for all $m_0, \dots, m_{h-1} \ge 1$ (`balancedTree_steklovSpectrum_multiset`, `balancedTree_count_steklovEigenvalue_zero`, `balancedTree_count_steklovEigenvalue_eq_levelEigenvalue`, `isBalancedTree_depthBoundary_steklovSpectrum_multiset`, `isBalancedTree_depthBoundary_count_steklovEigenvalue_zero`, and `isBalancedTree_depthBoundary_count_steklovEigenvalue_eq_levelEigenvalue` in `LevelRegularTrees.lean`). Moreover, when $m_0 \ge 2$, `levelRegularBoundary_eq_leafFinset` and `isBalancedTree_depthBoundary_eq_leafFinset` (`LevelRegularFlux.lean`) prove that the depth-$h$ boundary coincides with the unrooted degree-one leaf set `leafFinset`, yielding `isBalancedTree_steklovSpectrum_multiset` and `isBalancedTree_count_steklovEigenvalue_eq_levelEigenvalue` directly on `T.leafFinset`.

### 3. Leaf Centroid Degree When `ℓ = 2` in the Proof of Theorem 1.4

- **Source location**: Proof of Theorem 1.4 (`final2.tex:616-623`, invoking Lemma 2.10 and Lemma 2.11).
- **Note**: The statement of Theorem 1.4 ($D \ge 2 \implies \lambda_2 \le D / \ell$, with equality iff $T$ is a star) holds as written, but its proof begins by choosing an arbitrary leaf centroid $v$ from Lemma 2.10 and immediately applying Lemma 2.11, which requires $\deg(v) \ge 2$. When $\ell = 2$ (for example on the three-vertex path $P_3$, which satisfies $D = 2 \ge 2$), either leaf $x \in \delta\Omega$ has $\deg(x) = 1 < 2$ while its single complement component contains $1 \le \ell / 2 = 1$ leaf, so $x$ is a valid leaf centroid to which Lemma 2.11 does not apply directly.
- **Counterexample in Lean**: `Papers.arxiv_2603_26251.p3_leaf_is_leafCentroid_deg_one` (`Papers/arxiv_2603_26251/NumericalMismatch.lean`).
- **Amended proof step**: Whenever $3 \le |V|$ (equivalently $D \ge 2$), if a leaf centroid $v$ has degree $1$, then $\ell = 2$ and the unique neighbor $w$ of $v$ is an interior vertex of degree $\ge 2$ that is also a leaf centroid (`Papers.arxiv_2603_26251.exists_interior_leafCentroid` in `SharpLambda2.lean`), allowing Lemma 2.11 (`steklovEigenvalue_two_le_vertexTwoValue`) to be applied to $w$ without gap.

## Source & Attribution

- **Title**: *Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds on leaf--boundary trees*
- **Author(s)**: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun Yang
- **Copyright**: Copyright © 2026 Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26251 (`arXiv:2603.26251v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, example, and mismatch observation in `arXiv:2603.26251v1` (`final2.tex`) is formalized inside `namespace Papers.arxiv_2603_26251` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses.

- **Section 1 & Section 2**: All definitions, lemmas, propositions, theorems, corollaries, and worked examples (Definition 1.1, Theorem 1.2, Corollary 1.3, Theorem 1.4, Definition 1.5, Theorem 1.6, Corollary 1.7, Theorem 1.8, Lemma 2.1, Proposition 2.2, Corollary 2.3, Lemma 2.4, Proposition 2.6, Lemma 2.7, Example 2.8, Lemma 2.9, Lemma 2.10, and Lemma 2.11) are formalized on `SimpleGraph` and `SimpleGraph.steklovEigenvalue`.
- **Section 3 & Section 4**: The bounded-degree leaf-count tree family $\mathrm{TS}(\ell, D)$ (Problem 4.1) and the exact Steklov eigenvalues underlying Observation 3.1 (Figure 4) in $\mathrm{TS}(8, 3)$ ($\lambda_2(T_1) = 1/5 > (7 - \sqrt{17})/16 = \lambda_2(T_b^*(8, 3))$) and $\mathrm{TS}(6, 4)$ ($2/5 > 1/3$) are proved in `NumericalMismatch.lean`. Exhaustive unlabeled-tree enumeration tables (Tables 1–3), randomized sampling trials (Table 4), and the open extremal problems (Problems 4.1 and 4.2) are computational/exploratory material outside theorem scope.
- **Boundary-case notes**: Three small boundary-case clarifications (`|V| ≥ 3` on `K₂` in Corollary 2.3 and Theorem 1.8, `m₀ ≥ 2` vs. depth-`h` boundary in Definition 1.5 and Theorem 1.6, and selecting an interior leaf centroid when `ℓ = 2` in the proof of Theorem 1.4) are documented with counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents | Source results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_26251/DirichletToNeumann.lean` | Block Laplacian `(δΩ, Ω)` decomposition, positive definiteness of `L_{Ω,Ω}`, harmonic extension & energy minimization, DtN Schur complement matrix `dtnMatrix` & spectral equivalence, and `λ_k ≤ 1` for trees on `≥ 3` vertices | Lemma 2.1, Proposition 2.2, Eq. (12), Corollary 2.3 |
| `Papers/arxiv_2603_26251/EdgeStretching.lean` | Path quadratic minimization, `L`-stretching `stretchEdge`, Steklov eigenvalue monotonicity, strict decrease for simple eigenvalues, and degree-two contraction & elimination on trees | Definition 1.1, Figure 2, Lemma 2.4, Theorem 1.2, Eq. (5), Proposition 2.6, Corollary 1.3 |
| `Papers/arxiv_2603_26251/LevelRegularFlux.lean` | Level-regular tree boundaries and vertex counts, attached-root branch tree `branchTree`, symmetric radial flux `fluxRho`, and zero-sum subtree Steklov eigenfunctions `levelEigenfunction` | Definition 1.5, Lemma 2.7, Eq. (13), Eq. (7) |
| `Papers/arxiv_2603_26251/LevelRegularTrees.lean` | Orthonormal eigenbasis diagonalization and multiplicity formulas on `balancedTree` and arbitrary balanced trees, complete `m`-ary tree spectrum, and `T(3, 2)` vs. `T(2, 3)` comparison | Theorem 1.6, Corollary 1.7, Eq. (8), Example 2.8 |
| `Papers/arxiv_2603_26251/SharpLambda2.lean` | Cut bound for `λ_2`, leaf and interior leaf centroids, explicit two-value vertex test function & harmonicity on equality, and sharp bound `λ_2 ≤ D / ℓ` with star equality characterization | Lemma 2.9, Eq. (14), Lemma 2.10, Lemma 2.11, Eq. (15), Theorem 1.4, Eq. (6) |
| `Papers/arxiv_2603_26251/HigherLambdaK.lean` | Greedy `4k`-heavy induced-subtree partition, quotient tree `partitionQuotientGraph`, low-degree independent set of size `k`, and higher-eigenvalue bound `λ_k ≤ min(1, 16 D k / ℓ)` | Theorem 1.8, Eq. (9) |
| `Papers/arxiv_2603_26251/NumericalMismatch.lean` | `IsInTSFamily` (`TS(ℓ, D)`), exact `λ_2` mismatch proofs in `TS(8, 3)` and `TS(6, 4)`, and boundary-case counterexamples (`K₂`, `balancedTree 1 ![1]`, `P₃`) | Observation 3.1, Figure 4, Problem 4.1 |
