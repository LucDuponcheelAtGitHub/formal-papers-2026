# On Graphically Local Versions of Metric Embeddings (`arXiv:2608.15779v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Vishesh Jain and Duan Tu
**Source:** [arXiv:2608.15779v1](https://arxiv.org/abs/2608.15779) (*"On graphically local versions of metric embeddings"*)
**Toolchain:** Lean 4 (`v4.36.0`, `module` system)
**Modules:** `Papers.arxiv_2608_15779.{Defs, KTree, TreewidthUpperBounds, ReductionGraph, GeneralReduction, Applications}`

This directory contains a Lean 4 formalization of the preprint *"On graphically local versions of
metric embeddings"* by **Vishesh Jain** and **Duan Tu** (`arXiv:2608.15779v1`). Given a metric space
$(X, d_X)$, a target metric space $(Y, d_Y)$, and a simple graph $G = (X, E)$ on the point set $X$,
the paper studies **$G$-local $D$-embeddings**—mappings $f \colon X \to Y$ that preserve pairwise
distances up to multiplicative distortion $D \ge 1$ along the edges of $G$ rather than across all
pairs of points—and establishes sharp thresholds in terms of treewidth and maximum degree separating
exact local isometric embeddability from global distortion and dimension-reduction lower bounds.

---

## Formalization Notes

1. **Vertex-count condition $|V(T)| \ge 2$ (`[Nontrivial V]`) in Example 2.2 (`main.tex`, Section 2, line 264):**
   Example 2.2 states *"For any tree $T$, $\mathrm{tw}(T) = 1$"*. A $1$-vertex graph satisfies
   `SimpleGraph.IsTree` yet has treewidth $0 \ne 1$
   (`Papers.arxiv_2608_15779.counterexample_isTree_fin_one_treewidth_zero` in
   `Papers/arxiv_2608_15779/KTree.lean`). Accordingly,
   `Papers.arxiv_2608_15779.treewidth_eq_one_of_isTree` explicitly requires `[Nontrivial V]`
   ($|V(T)| \ge 2$).

2. **Vertex-count condition $|V(G)| \ge k + 1$ in the spanning partial-$k$-tree equivalence (`main.tex`, Section 2, lines 331–349):**
   In `arXiv:2608.15779v1`, Definition 2.6 (lines 331–339) defines a $k$-tree ($k \ge 1$)
   inductively starting in step (i) from a clique on $k + 1$ vertices, so every $k$-tree has at
   least $k + 1$ vertices (`Papers.arxiv_2608_15779.IsKTree.card_ge`). Definition 2.7
   (lines 341–343) then defines a partial $k$-tree as a subgraph of some $k$-tree *on the same
   vertex set* (`Papers.arxiv_2608_15779.IsPartialKTree`), rather than as an arbitrary (not
   necessarily spanning) subgraph of a $k$-tree as in the cited reference (R. Diestel, *Graph
   Theory*, Chapter 12).

   Under these spanning-subgraph conventions, Theorem 2.8 at `main.tex` lines 347–349 (*"For any
   integer $k \ge 1$ and any graph $G$, $\mathrm{tw}(G) \le k$ if and only if $G$ is a partial
   $k$-tree"*) requires $|V(G)| \ge k + 1$ for the forward implication: for instance, at $k = 2$,
   the connected $2$-vertex complete graph $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) satisfies
   $\mathrm{tw}(K_2) = 1 \le 2$, whereas no $2$-tree exists on a $2$-element vertex set
   (`Papers.arxiv_2608_15779.counterexample_treewidth_le_two_not_isPartialKTree_fin_two` in
   `Papers/arxiv_2608_15779/KTree.lean`).

   In `Papers/arxiv_2608_15779/KTree.lean`, both natural formulations are proved under standard Lean
   axioms (for all $k \ge 0$, slightly generalizing $k \ge 1$):
   - `Papers.arxiv_2608_15779.treewidth_le_iff_isPartialKTree` establishes the spanning-subgraph
     equivalence $\mathrm{tw}(G) \le k \iff \mathrm{IsPartialKTree}\ k\ G$ under
     $k + 1 \le |V(G)|$; and
   - `Papers.arxiv_2608_15779.treewidth_le_iff_exists_isKTree_embedding` establishes the
     unconditional embedded-subgraph equivalence $\mathrm{tw}(G) \le k \iff \exists (n : \mathbb{N})\ (H : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ n))\ (\iota : V \hookrightarrow \mathrm{Fin}\ n),\ \mathrm{IsKTree}\ k\ H \land (\forall u\,v,\ G.\mathrm{Adj}\ u\ v \to H.\mathrm{Adj}\ (\iota u)\ (\iota v))$ for all finite graphs $G$.

   All downstream geometric embedding results in `Papers/arxiv_2608_15779/TreewidthUpperBounds.lean`—Theorem 2.3 (`exists_localIsometry_euclidean_of_treewidth_le`), Theorem 2.4 (`exists_localIsometry_of_treewidth_le_two_of_two_le_rank`, `exists_localIsometry_normedPlane_of_treewidth_le_two`), and Proposition 3.4 (`exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two`, `exists_localIsometry_normedPlane_of_degree_le_two`)—hold unconditionally for all finite metric spaces $X$ without any cardinality restriction.

3. **Nontriviality (`[Nontrivial X]`), maximum degree $\le 3$, and parameter range in Theorem 3.2 and Corollaries 3.5–3.6 (`main.tex`, Section 3, lines 518–534, 546, 783–807):**
   - **Nontriviality (`[Nontrivial X]`, $|X| \ge 2$):** Definition 3.1 (`main.tex`, lines 518–522)
     defines the aspect ratio $A_X := \max_{x \neq y} d_X(x, y) / \min_{x \neq y} d_X(x, y)$,
     which requires at least two distinct points in $X$ (matching the explicit restriction $n \ge 2$
     in the proof at `main.tex`, line 546; on subsingletons `Metric.aspectRatio X = 0` and
     $\log |X| = 0$). Accordingly, all four Theorem 3.2 declarations in
     `Papers/arxiv_2608_15779/GeneralReduction.lean` (`exists_degree_three_local_distortion_lower_bound`,
     `exists_degree_three_lp_local_distortion_lower_bound`,
     `exists_degree_three_euclidean_local_distortion_lower_bound`, and
     `exists_degree_three_lpSeq_local_distortion_lower_bound`) carry `[Nontrivial X]`. They also
     replace $\delta \in (0, 1/100)$ (`main.tex`, line 530) with the strictly weaker hypothesis
     $0 < \delta \le 1$.
   - **Maximum degree at most $3$ (`∀ v, G.degree v ≤ 3`):** Theorem 3.2 and Corollaries 3.5–3.6 in
     `main.tex` state *"maximum degree $3$"*, whereas the binary-tree plus Kirkman-matching
     construction (`Papers.arxiv_2608_15779.reductionGraph`) has maximum degree $2$ when $|X| = 2$
     (`Papers.arxiv_2608_15779.degree_reductionGraph_le_two_of_card_eq_two`) and attains degree $3$
     for all $|X| \ge 3$ (`Papers.arxiv_2608_15779.exists_degree_reductionGraph_eq_three`). The
     formalized statements in `GeneralReduction.lean` and `Applications.lean` therefore state
     `∀ v, G.degree v ≤ 3`, matching the paper's construction at $|X| = 2$ (including $N = 2$ for
     $2 \le n \le 8$ in Corollary 3.5 and the $2$-point degree-$1$ fallback in the bounded-$n$
     regime of Corollary 3.6) and attaining degree $3$ in the asymptotic regime.

## Source & Attribution

- **Title:** *"On graphically local versions of metric embeddings"*
- **Authors / Creators:** Vishesh Jain and Duan Tu
- **Copyright:** `Copyright © 2026 Vishesh Jain and Duan Tu` (retained from the original work under `CC BY 4.0`)
- **Source:** <https://arxiv.org/abs/2608.15779> (`arXiv:2608.15779v1`; `arXiv cs.CG (2026)`, submitted August 16, 2026; updated August 18, 2026)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical license URL <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties:** The original work and this adapted formalization are provided "as-is" and without warranties of any kind, express or implied (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_2608_15779/` and `README.md` constitute an AI-generated Lean 4 formalization adapted from the original preprint `arXiv:2608.15779v1`, translating its mathematical definitions, constructions, theorems, and proofs into formal Lean 4 declarations.
- **Non-Endorsement Notice:** No endorsement by, or affiliation with, the original authors (Vishesh Jain and Duan Tu) or copyright holders is implied.

---

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries of
`arXiv:2608.15779v1` (Sections 1, 2, and 3) — together with the quantitative optimality remarks
(the complete-graph equivalence after Definition 1.1, the $2/\sqrt{3}$ $K_{1,3}$ star lower bound
after Theorem 2.4, and item 1 of the remark after Theorem 3.2) and all cited external
metric-embedding and dimension-reduction theorems used in Example 1.2 and Section 3.2 — are
proved in Lean under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
additional axioms:

1. **Johnson–Lindenstrauss flattening theorem** (`PaperLib.Geometry.Metric.AspectRatio`:
   `Metric.johnson_lindenstrauss` and `Metric.exists_jl_isBiLipschitzDistortion_of_le`; William B.
   Johnson and Joram Lindenstrauss, *"Extensions of Lipschitz mappings into a Hilbert space"*, in
   *Conference in Modern Analysis and Probability*, Contemporary Mathematics, vol. 26, American
   Mathematical Society, 1984, pp. 189–206), proved in Lean from Gaussian concentration and used in
   Example 1.2 (`Papers.arxiv_2608_15779.Defs`) and Corollary 3.6
   (`Papers.arxiv_2608_15779.Applications`).
2. **Linial–London–Rabinovich expander Hilbert-space distortion lower bound**
   (`PaperLib.Geometry.Metric.ExpanderDistortion`:
   `Metric.linial_london_rabinovich_hilbert_distortion_lower_bound` and
   `Metric.linial_london_rabinovich_l2_distortion_lower_bound`; Jean Bourgain, *Israel Journal of
   Mathematics* **52** (1985), 46–52; Nathan Linial, Eran London, and Yuri Rabinovich,
   *Combinatorica* **15** (1995), 215–245; Jiří Matoušek, *Lectures on Discrete Geometry*, Springer,
   2002, Theorem 3.5.3), proved in Lean from spectral expander Poincaré inequalities and metric-ball
   growth and used in Corollary 3.5 (`Papers.arxiv_2608_15779.Applications`).
3. **Larsen–Nelson optimal Johnson–Lindenstrauss dimension lower bound**
   (`PaperLib.Geometry.Metric.JohnsonLindenstraussOptimality`, via Auerbach bases and volumetric
   packing in `PaperLib.Geometry.Metric.AuerbachPacking`: `Metric.larsen_nelson_jl_lower_bound`;
   Kasper Green Larsen and Jelani Nelson, *"Optimality of the Johnson–Lindenstrauss lemma"*, in
   *Proceedings of the 58th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2017)*,
   pp. 633–638, 2017), proved in Lean and used in Corollary 3.6
   (`Papers.arxiv_2608_15779.Applications`).

### Source Clarification (`## Formalization Notes`)

As documented in `## Formalization Notes`, Example 2.2 requires `[Nontrivial V]` (`|V(T)| ≥ 2`) since
a $1$-vertex tree has treewidth $0$ (`counterexample_isTree_fin_one_treewidth_zero`); Definitions 2.6–2.7
in `main.tex` (lines 331–343) define a $k$-tree starting from a $(k + 1)$-vertex clique and a partial
$k$-tree as a *spanning* subgraph of a $k$-tree on the same vertex set, so Theorem 2.8
(`main.tex`, lines 347–349) requires $|V(G)| \ge k + 1$ for the forward implication
(`counterexample_treewidth_le_two_not_isPartialKTree_fin_two` exhibits $K_2$ at $k = 2$, while
`treewidth_le_iff_exists_isKTree_embedding` proves the unconditional embedded-subgraph equivalence);
all downstream geometric embedding theorems (Theorems 2.3 and 2.4 and Proposition 3.4) hold
unconditionally for all finite metric spaces; and Theorem 3.2 and Corollaries 3.5–3.6 explicitly
carry `[Nontrivial X]` (required for `Metric.aspectRatio X`) and state maximum degree at most $3$
(matching `reductionGraph`, which has maximum degree $2$ at $|X| = 2$ and attains degree $3$ for
$|X| \ge 3$).

Informal motivation, heuristic discussion, and open problems in `arXiv:2608.15779v1`—specifically
the informal $k$-nearest-neighbor analogy in the remark after Definition 1.1 (`main.tex`, lines
211–213), Alon's motivating global lower-bound citation in Example 1.2 (`main.tex`, line 219), the
heuristic Indyk–Wagner sketching discussion in item 2 of the remark after Theorem 3.2 (`main.tex`,
line 540), the informal $\ell_p$ comment preceding Corollary 3.5 (`main.tex`, line 781), and the
open research questions in Section 2 (Question 2.5, lines 325–327) and Section 3 (Questions 3.7–3.8,
lines 810–821)—are expository remarks or unproved open problems in the source paper.

---

## Mathematical Overview

1. **Graphically Local Distortion and Bounded-Degree Equilateral Flattening (Section 1, `Defs.lean`):**
   Given pseudometric spaces $(X, d_X)$ and $(Y, d_Y)$ and a simple graph $G = (X, E)$, a map
   $f \colon X \to Y$ is a *$G$-local $D$-embedding* (Definition 1.1) if $1 \le D$ and there exists
   a scale $r > 0$ such that
   $$r \, d_X(u, v) \le d_Y(f(u), f(v)) \le D \, r \, d_X(u, v) \quad \text{for all } \{u, v\} \in E.$$
   When $f$ preserves all edge distances ($D = 1$, $r = 1$), $f$ is a *$G$-local isometry*. Over
   the complete graph $G = K_X$ (`⊤`), $G$-local $D$-embeddings and $G$-local isometries coincide
   with global bi-Lipschitz distortion and global isometries. For the standard orthonormal basis
   equilateral simplex $\{e_1, \dots, e_n\} \subseteq \ell_2^n$ (pairwise distance $\sqrt{2}$) and
   any graph $G$ of maximum degree at most $\Delta$ (Example 1.2), greedy $(\Delta + 1)$-coloring
   yields a $G$-local isometry into $\ell_2^{\Delta + 1}$, and composing with a non-contracting
   Johnson–Lindenstrauss map yields a $G$-local $(1 + \varepsilon)$-embedding into
   $\ell_2^{\lceil 12 (\varepsilon / (2 + \varepsilon))^{-2} \log(\Delta + 1) \rceil}$ independent of $n$.

2. **Treewidth Upper Bounds, $k$-Trees, and Normed-Plane Sphere Intersections (Section 2, `KTree.lean` & `TreewidthUpperBounds.lean`):**
   - **Theorem 2.3:** Every finite metric space $(X, d_X)$ admitting an isometric embedding into a
     real inner product space $E$ and any graph $G$ on $X$ with $\mathrm{tw}(G) \le k$ admits a
     $G$-local isometry into $\ell_2^k$, constructed inductively along a $k$-tree elimination order
     by matching distances to at most $k$ clique neighbors via orthogonal projection plus a
     perpendicular component.
   - **Theorem 2.4 & Lemma 2.9:** Every finite metric space $(X, d_X)$ and graph $G$ on $X$ with
     $\mathrm{tw}(G) \le 2$ admits a $G$-local isometry into any real normed space $V$ with
     $2 \le \mathrm{rank}_{\mathbb{R}} V$ (in particular, any two-dimensional real normed plane).
     The inductive step uses Lemma 2.9, proving via the intermediate value theorem along connected
     normed-plane sphere arcs that two spheres $S(a, r_1)$ and $S(b, r_2)$ ($r_1, r_2 \ge 0$)
     intersect if and only if $|r_1 - r_2| \le \|a - b\| \le r_1 + r_2$.
   - **Optimality at treewidth $3$:** On the 4-vertex star metric $K_{1,3}$ (`Metric.StarFour`),
     the complete graph $K_4$ has $\mathrm{tw}(K_4) = 3$, admits no local isometry into any real
     inner product space, and requires local Hilbert-space distortion at least $2/\sqrt{3}$.

3. **Maximum-Degree Dichotomy, Degree-$\le 3$ Reduction, and Applications (Section 3, `ReductionGraph.lean`, `GeneralReduction.lean`, & `Applications.lean`):**
   - **Maximum degree $\le 2$ (Proposition 3.4):** Every finite simple graph of maximum degree at
     most $2$ has treewidth at most $2$, so by Theorem 2.4 every finite metric space on such a graph
     admits a $G$-local isometry into any 2-dimensional real normed space.
   - **Maximum degree $\le 3$ (Theorem 3.2 and Claim 3.3):** Given an $n$-point metric space $(X, d_X)$
     ($n \ge 2$), `ReductionVertex X` replaces each $x \in X$ by a $(2n - 1)$-vertex binary tree of
     height at most $\lfloor \log_2 n \rfloor + 1$ (`treeAdj`) and pairs corresponding leaves across
     distinct trees via Kirkman's explicit $1$-factorization of $K_n$ into $q \le n$ edge-disjoint
     matchings (`kirkmanColor`, `matchingAdj`). The resulting graph `reductionGraph X` on
     $n(2n - 1) \le 2n^2$ vertices has maximum degree at most $3$ ($2$ at $n = 2$, and $3$ for
     $n \ge 3$). Realizing `ReductionVertex X` at
     tree-step scale $\alpha = \delta \gamma(X) / (8 D^2 (\lfloor \log_2 n \rfloor + 1))$ in
     $\ell_\infty$, finite-dimensional $\ell_p^d$ / $\ell_2^d$, or sequence space $\ell_p(\mathbb{N})$
     ($1 \le p$) controls the aspect ratio by $O(A_X D^2 \log n / \delta)$ and forces any $G$-local
     $D'$-embedding to satisfy $D - \delta \le D'$.
   - **Applications (Corollaries 3.5 and 3.6):** Instantiating Theorem 3.2 on expander metrics at
     $N = \max(2, \lfloor \sqrt{n} \rfloor)$ yields $\Theta(n)$-point metric spaces and graphs of
     maximum degree at most $3$ requiring $\Omega(\log n)$ $G$-local distortion into *every* real
     inner product space $E$ (covering both $\ell_2(\mathbb{N})$ and $\ell_2^m$; Corollary 3.5).
     Instantiating the Euclidean reduction on Larsen–Nelson hard point clouds at
     $n' = \lfloor \sqrt{n} \rfloor$ and $4\varepsilon$, followed by Johnson–Lindenstrauss
     compression into $\mathbb{R}^d$, yields $O(n)$-point subsets $Z \subseteq \mathbb{R}^d$ of
     aspect ratio $O(\varepsilon^{-2} \log n)$ and graphs of maximum degree at most $3$ for which
     any $G$-local $(1 + \varepsilon)$-embedding into $\mathbb{R}^m$ forces
     $m = \Omega_\eta(\varepsilon^{-2} \log n)$ (Corollary 3.6).

---

## Section-to-Module & Theorem Mapping

| Module | Paper Section & Item | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_15779/Defs.lean` | **Section 1 — Definition 1.1 & Remark:** $G$-local $D$-embeddings, real and `ℝ≥0∞` $G$-local distortion, $G$-local isometries, walk bounds, and complete-graph (`G = ⊤`) equivalence with global distortion / isometries | `Papers.arxiv_2608_15779.IsLocalEmbedding`, `Papers.arxiv_2608_15779.localDistortion`, `Papers.arxiv_2608_15779.localEDistortion`, `Papers.arxiv_2608_15779.IsLocalIsometry`, `Papers.arxiv_2608_15779.walk_dist_le_of_edge_bound`, `Papers.arxiv_2608_15779.isLocalEmbedding_top_iff_isBiLipschitzDistortion`, `Papers.arxiv_2608_15779.isLocalIsometry_top_iff_isometry` |
| `Papers/arxiv_2608_15779/Defs.lean` | **Section 1 — Example 1.2:** Equilateral simplex $(\Delta + 1)$-coloring $G$-local isometry into $\ell_2^{\Delta + 1}$ and Johnson–Lindenstrauss composition into $\ell_2^m$ | `Papers.arxiv_2608_15779.exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le`, `Papers.arxiv_2608_15779.exists_localIsometry_equilateralBasis_of_degree_le`, `Papers.arxiv_2608_15779.exists_isLocalIsometry_equilateralBasis_of_degree_le`, `Papers.arxiv_2608_15779.exists_localEmbedding_equilateral_jl_of_degree_le`, `Papers.arxiv_2608_15779.exists_localEmbedding_equilateralBasis_jl_of_degree_le` |
| `Papers/arxiv_2608_15779/KTree.lean` | **Section 2 — Definition 2.1, Example 2.2 & Degree-2 Treewidth:** Treewidth of trees ($\mathrm{tw} = 1$ for nontrivial trees, $0$ for `Fin 1`), cycles ($\mathrm{tw}(C_n) = 2$), complete graphs ($\mathrm{tw}(K_n) = n - 1$), and graphs of maximum degree $\le 2$ | `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`, `Papers.arxiv_2608_15779.treewidth_eq_one_of_isTree`, `Papers.arxiv_2608_15779.counterexample_isTree_fin_one_treewidth_zero`, `Papers.arxiv_2608_15779.treewidth_cycleGraph`, `Papers.arxiv_2608_15779.treewidth_completeGraph`, `Papers.arxiv_2608_15779.treewidth_le_two_of_ncard_neighborSet_le_two`, `Papers.arxiv_2608_15779.treewidth_le_two_of_degree_le_two` |
| `Papers/arxiv_2608_15779/KTree.lean` | **Section 2 — Definitions 2.6–2.7 & Theorem 2.8:** Constructive $k$-trees, spanning vs. embedded partial $k$-trees, and the $K_2$ cardinality counterexample (`## Formalization Notes`) | `Papers.arxiv_2608_15779.IsKTree`, `Papers.arxiv_2608_15779.IsPartialKTree`, `Papers.arxiv_2608_15779.IsKTree.exists_construction_order`, `Papers.arxiv_2608_15779.IsKTree.exists_two_earlier_neighbors`, `Papers.arxiv_2608_15779.treewidth_le_iff_isPartialKTree`, `Papers.arxiv_2608_15779.treewidth_le_iff_exists_isKTree_embedding`, `Papers.arxiv_2608_15779.counterexample_treewidth_le_two_not_isPartialKTree_fin_two` |
| `Papers/arxiv_2608_15779/TreewidthUpperBounds.lean` | **Section 2 — Lemma 2.9, Theorem 2.3, Theorem 2.4 & $K_{1,3}$ Sharpness:** Sphere intersections in normed spaces of rank $\ge 2$, $\mathrm{tw} \le k$ Euclidean local isometries, $\mathrm{tw} \le 2$ normed-plane local isometries, and $2/\sqrt{3}$ star lower bound | `Papers.arxiv_2608_15779.sphere_inter_nonempty_iff_of_two_le_rank`, `Papers.arxiv_2608_15779.exists_localIsometry_euclidean_of_treewidth_le`, `Papers.arxiv_2608_15779.exists_localIsometry_of_treewidth_le_two_of_two_le_rank`, `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_treewidth_le_two`, `Papers.arxiv_2608_15779.treewidth_top_starFour`, `Papers.arxiv_2608_15779.two_div_sqrt_three_le_of_isLocalEmbedding_starFour`, `Papers.arxiv_2608_15779.not_isLocalIsometry_top_starFour` |
| `Papers/arxiv_2608_15779/TreewidthUpperBounds.lean` | **Section 3.1 — Proposition 3.4:** Local isometric embeddability of finite metric spaces on graphs of maximum degree at most $2$ into any 2-dimensional real normed plane | `Papers.arxiv_2608_15779.exists_localIsometry_of_ncard_neighborSet_le_two_of_two_le_rank`, `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_ncard_neighborSet_le_two`, `Papers.arxiv_2608_15779.exists_localIsometry_normedPlane_of_degree_le_two`, `Papers.arxiv_2608_15779.exists_localIsometry_euclideanPlane_of_degree_le_two` |
| `Papers/arxiv_2608_15779/ReductionGraph.lean` | **Section 3 — Combinatorial Reduction Graph & Claim 3.3:** Binary-tree extension, Kirkman matching factorization of $K_n$ (Figures 1–2), maximum degree $\le 3$ ($2$ at $|X| = 2$, $3$ for $|X| \ge 3$), root-to-leaf walk bound, and distortion transfer | `Papers.arxiv_2608_15779.ReductionVertex`, `Papers.arxiv_2608_15779.kirkmanColor`, `Papers.arxiv_2608_15779.iSup_kirkmanMatching_eq_top`, `Papers.arxiv_2608_15779.reductionGraph`, `Papers.arxiv_2608_15779.degree_reductionGraph_le_three`, `Papers.arxiv_2608_15779.degree_reductionGraph_le_two_of_card_eq_two`, `Papers.arxiv_2608_15779.exists_degree_reductionGraph_eq_three`, `Papers.arxiv_2608_15779.dist_leaf_le_of_isLocalEmbedding`, `Papers.arxiv_2608_15779.isBiLipschitzDistortion_root_of_isLocalEmbedding`, `Papers.arxiv_2608_15779.sub_le_of_isLocalEmbedding_reductionGraph` |
| `Papers/arxiv_2608_15779/GeneralReduction.lean` | **Section 3 — Definition 3.1 & Theorem 3.2:** Aspect ratio and metric realizations of the degree-$\le 3$ reduction in $\ell_\infty$, $\ell_p^d$, $\ell_2^d$, and $\ell_p(\mathbb{N})$ ($1 \le p$) | `Metric.aspectRatio`, `Papers.arxiv_2608_15779.linftyMetricSpace`, `Papers.arxiv_2608_15779.exists_degree_three_local_distortion_lower_bound`, `Papers.arxiv_2608_15779.lpMetricSpace`, `Papers.arxiv_2608_15779.exists_degree_three_lp_local_distortion_lower_bound`, `Papers.arxiv_2608_15779.exists_degree_three_euclidean_local_distortion_lower_bound`, `Papers.arxiv_2608_15779.exists_degree_three_lpSeq_local_distortion_lower_bound` |
| `Papers/arxiv_2608_15779/Applications.lean` | **Section 3.2 — Corollaries 3.5 & 3.6:** $\Omega(\log n)$ $G$-local Hilbert-space distortion lower bound and $\Omega_\eta(\varepsilon^{-2} \log n)$ local Johnson–Lindenstrauss dimension lower bound on degree-$\le 3$ graphs | `Papers.arxiv_2608_15779.exists_degree_three_l2_local_distortion_omega_log`, `Papers.arxiv_2608_15779.equivSimpleGraph`, `Papers.arxiv_2608_15779.degree_equivSimpleGraph`, `Papers.arxiv_2608_15779.exists_degree_three_isLocalEmbedding_jl_dimension_lower_bound`, `Papers.arxiv_2608_15779.exists_degree_three_local_jl_dimension_lower_bound` |
