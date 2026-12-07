# A Sharp Upper Bound on the Number of Spanning Forests of Regular Graphs (`arXiv:2610.05722`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper:

> Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning
> forests of regular graphs*, `arXiv:2610.05722v1` (2026-10-06),
> https://arxiv.org/abs/2610.05722v1.

## Scope

Every definition, construction, lemma, theorem, corollary, and optimality remark in the compiled
source `A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`
is formalized in Lean 4 inside `namespace Papers.arxiv_2610_05722` (exported via
`Papers/arxiv-2610.05722.lean`) under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). No external megatheorem axioms or unproved conjecture hypotheses are assumed.

## Main Formalized Results

- **Resolution of the Bencs–Csikvári conjecture (Theorem 1.2, lines 143–155)**:
  `Papers.arxiv_2610_05722.spanningForestCount_rpow_inv_card_le` and
  `Papers.arxiv_2610_05722.spanningForestCount_le_bencsCsikvariConst_pow` establish that every
  $r$-regular simple graph $G$ on $n$ vertices with $r \ge 3$ satisfies
  $$F(G)^{1/n} \le \frac{(r - 1)^{r - 1}}{(r^2 - 2r - 1)^{r/2 - 1}},$$
  and `Papers.arxiv_2610_05722.spanningForestCount_rpow_inv_card_lt` proves strict inequality for
  every nonempty finite $r$-regular simple graph ($n \ge 1$).
- **Quantitative cycle-correction bound (Corollary 3.1, lines 1204–1220)**:
  `Papers.arxiv_2610_05722.spanningForestCount_le_cycle_correction` proves that for $r \ge 4$,
  $$F(G) \le \left(\frac{(r - 1)^{r - 1}}{(r^2 - 2r - 1)^{r/2 - 1}}\right)^n
    \exp\!\left(-\eta_r \sum_{C \in \mathcal{C}(G)} \rho_r^{-|C|}\right).$$
- **Degree-power upper bound (Theorem 1.1, Bencs–Csikvári 2023, lines 136–141)**:
  `Papers.arxiv_2610_05722.spanningForestCount_le_deg_pow` proves $F(G) \le r^n$ for every
  $r$-regular simple graph on $n$ vertices with $r \ge 2$.
- **Optimality of the exponential constant (Remark 1.1, lines 156–172)**:
  `Papers.arxiv_2610_05722.exists_regular_girth_tendsto_atTop` constructs sequences of nonempty
  finite $r$-regular simple graphs with girth tending to infinity,
  `Papers.arxiv_2610_05722.tendsto_spanningForestCount_rpow_of_girth_tendsto_atTop` proves that
  $F(G_k)^{1/|V(G_k)|}$ converges to `bencsCsikvariConst r` along any such sequence, and
  `Papers.arxiv_2610_05722.isLUB_regularSpanningForestGrowthSet` together with
  `Papers.arxiv_2610_05722.sSup_regularSpanningForestGrowthSet` and
  `Papers.arxiv_2610_05722.bencsCsikvariConst_notMem_regularSpanningForestGrowthSet` establish
  that `bencsCsikvariConst r` is the unattained supremum over all nonempty finite $r$-regular
  simple graphs.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2610.05722/SpanningForest.lean` | Acyclic spanning subgraphs `SpanningForest G`, `spanningForestCount G`, component partitions, and Euler identities |
| `Papers/arxiv-2610.05722/MatrixForest.lean` | Principal-minor Laplacian spanning-forest determinant and weighted matrix-forest theorem (Lemma 2.1, Lemma 2.2) |
| `Papers/arxiv-2610.05722/CycleMatchingPoly.lean` | Valid cycle-matching pairs and bivariate cycle-matching polynomial $P_G(x, t)$ (Equation (1)) |
| `Papers/arxiv-2610.05722/CycleMatchingPolyRecurrence.lean` | Vertex-deletion recurrence and $t$-derivative of $P_G(x, t)$ (Lemma 2.5, Lemma 2.6) |
| `Papers/arxiv-2610.05722/ModMatchingPoly.lean` | Modified matching polynomial $M_G(x) = P_G(x, 0)$, link to `SimpleGraph.matchingPoly`, and vertex-sum derivative (Lemma 2.12) |
| `Papers/arxiv-2610.05722/PathTree.lean` | Godsil's rooted path tree $\mathcal{T}_v$ (`PathTreeVertex`, `pathTree`, `isTree_pathTree`) |
| `Papers/arxiv-2610.05722/CyclePermutations.lean` | Cycle-cover permutations and Harary–Sachs combinatorial bijection |
| `Papers/arxiv-2610.05722/HararySachs.lean` | Harary–Sachs determinant formula $\det(x I - A(G))$ and specialization to $P_G(x, 1/2)$ (Lemma 2.3) |
| `Papers/arxiv-2610.05722/MatchingPolyBounds.lean` | Heilmann–Lieb root bound, cavity parameters $y(x), q(x), h(x), g(x), \mathcal{A}_r(x)$, and vertex-ratio lower bound (Lemma 2.9, Lemma 2.10) |
| `Papers/arxiv-2610.05722/GodsilPathTree.lean` | Disjoint-union matching-polynomial multiplicativity, Godsil's path-tree identity, and cavity recursion $h_\omega, g_v$ |
| `Papers/arxiv-2610.05722/ForestMatchingBijection.lean` | Signed forest-matching involution on acyclic spanning subgraphs |
| `Papers/arxiv-2610.05722/ForestIdentity.lean` | Forest evaluation identity for $P_G(x, 1)$ and $P_G(r + 1, 1) = F(G)$ (Lemma 2.4) |
| `Papers/arxiv-2610.05722/CycleLoss.lean` | Positivity and monotonicity of $P_G(x, t)$ ratios on $[0, 1]$ and logarithmic cycle-loss bound (Lemma 2.7, Corollary 2.1, Lemma 2.8) |
| `Papers/arxiv-2610.05722/RootDefect.lean` | Blocked path extensions $\mathcal{B}_v$ and root-defect estimate $0 \le g(x) - g_v(x)$ (Lemma 2.11) |
| `Papers/arxiv-2610.05722/BlockedSeqCount.lean` | Cycle decomposition of $\mathcal{B}_v$ and cycle-avoiding path counting upper bound (Lemma 2.11) |
| `Papers/arxiv-2610.05722/MatchingExcess.lean` | Matching-excess integral bounds comparing $\ln M_G(x)$ and $n \ln \mathcal{A}_r(x)$ (Lemma 2.13) |
| `Papers/arxiv-2610.05722/MainTheorem.lean` | Main upper bounds (Theorem 1.2, Corollary 3.1, Theorem 1.1), large-girth existence, and concrete graph witnesses |
| `Papers/arxiv-2610.05722/LargeGirthRatio.lean` | Strong-induction vertex-ratio lower bound on $P_H(x, 1) / P_{H - v}(x, 1)$ for graphs without short cycles |
| `Papers/arxiv-2610.05722/GirthOptimality.lean` | Isomorphism invariance, large-girth limit, and supremum optimality over $\mathcal{G}_r$ (Remark 1.1) |

## Formalization Notes

Paper: Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning
forests of regular graphs*, `arXiv:2610.05722v1` (2026-10-06).

None.

## Source & Attribution

- **Title**: *A sharp upper bound on the number of spanning forests of regular graphs*
- **Author(s)**: T. Wu, S. Lu, X. Dong
- **Copyright**: Copyright © 2026 T. Wu, S. Lu, X. Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05722v1 (`arXiv:2610.05722v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
