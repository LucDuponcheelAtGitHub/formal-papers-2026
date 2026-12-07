# Sufficient Conditions for Fractional $k$-Factor-Critical Graphs with Minimum Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiaxu Zhong and Yong Lu, *Sufficient conditions for fractional
$k$-factor-critical graphs with minimum degree to be $k$-factor-critical* (`arXiv:2605.27173`).

## Formalization Notes

1. **Section 1, Remark inequality 1 (`fractional.tex:124`, `arXiv:2605.27173`)**:
   The text asserts
   $$\rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k)K_1)) < \rho(K_k \vee (K_{n - k - 3} \cup K_3))$$
   for all integers $\delta \ge k + 1$ and $n \ge 2\delta - k + 6$ (with $k \ge 1$ and $n \equiv k \pmod{2}$).
   When $k \ge 2$, $\delta = k + 1$, and $n = k + 8$, the inequality is reversed; the smallest counterexample occurs at $(n, \delta, k) = (10, 3, 2)$, where $n - k = 8$ is even and $\rho(K_3 \vee (K_3 \cup K_3 \cup K_1)) > \frac{162}{25} = 6.48 > \rho(K_2 \vee (K_5 \cup K_3))$ (formalized under all standing assumptions in `Papers.arxiv_2605_27173.not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten` in `Papers/arxiv_2605_27173/ExtremalSectionOneComparisons.lean`).
   Adding the sharp boundary condition $2\delta + 7 \le n + k \lor k = 1 \lor k + 2 \le \delta$ repairs the comparison (`adjSpectralRadius_extremalCriticalGraph_lt_connected`), and since Theorem 1.4 assumes $n \ge 8\delta - 5k + 20$, the repaired comparison still implies the Theorem 1.2 corollary `isKFactorCritical_of_adjSpectralRadius_ge_connected` without extra hypotheses.

2. **Section 3, Theorem 1.3 Case 1 proof step (`fractional.tex:380-387`, `arXiv:2605.27173`)**:
   In the proof of Theorem 1.3 under $s \ge \delta + 1$, $n \ge 2s - k + 6$, and $n \ge 6\delta - 5k + 8$, the proof states $|E(G_\delta)| - |E(G'')| \ge \frac{1}{4}(s - \delta)(n - 6\delta + 5k - 8) > 0$ and $|E(G_\delta)| > |E(G'')|$.
   Whenever $n = 6\delta - 5k + 8$ and $s = (n + k - 6)/2 \ge \delta + 1$ (smallest witness $(n, \delta, k, s) = (15, 2, 1, 5)$, formalized in `Papers.arxiv_2605_27173.case1_edge_equality_witness` in `Papers/arxiv_2605_27173/SizeCriticality.lean`), the lower bound equals $0$ and $|E(G'')| = |E(G_\delta)| = 66$.
   Replacing $>$ with $\ge$ (`card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt`) preserves Theorem 1.3 as stated, because $G \not\cong G''$ (minimum degrees satisfy $\delta < s$), giving $|E(G)| < |E(G')| \le |E(G'')| \le |E(G_\delta)|$.

## Source & Attribution

- **Title**: *Sufficient conditions for fractional $k$-factor-critical graphs with minimum degree to be $k$-factor-critical*
- **Author(s)**: Jiaxu Zhong, Yong Lu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.27173 (`arXiv:2605.27173v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical statements and proofs in the compiled source
(`fractional.tex`, `arXiv:2605.27173`) — **Theorems 1.2–1.5**,
**Lemmas 2.1–2.8**, the Section 1 spectral comparison remarks, and the extremal construction of
Figure 1 — are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). **Problem 1.1** is an informal motivating question asking for a tight spectral
radius condition ensuring a fractional $k$-factor-critical graph is $k$-factor-critical,
addressed by Theorem 1.2 (for general connected graphs) and Theorem 1.4 (incorporating the
minimum degree). Two statements in the source note discrepancies resolved in
`## Formalization Notes`: the first Section 1 spectral comparison remark (`fractional.tex:124`)
admits counterexamples when $k \ge 2$, $\delta = k + 1$, and $n = k + 8$ (witnessed at
$(10, 3, 2)$ and repaired sharply via $2\delta + 7 \le n + k \lor k = 1 \lor k + 2 \le \delta$),
and a strict-inequality step in Case 1 of Theorem 1.3 (`fractional.tex:380-387`) admits equality
at $(n, \delta, k, s) = (15, 2, 1, 5)$ while preserving Theorem 1.3 via non-strict $\le$.

## Module Map

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib.Combinatorics.GraphFactor.FractionalMatching` (`PaperLib/Combinatorics/GraphFactor/FractionalMatching.lean`):
  fractional perfect matchings (`SimpleGraph.IsFractionalPerfectMatching`,
  `SimpleGraph.HasFractionalPerfectMatching`), isolated vertex counts
  (`SimpleGraph.isolatedVertsCard`), and the isolated-vertex characterization of fractional
  perfect matchings (`SimpleGraph.hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le`).
- `PaperLib.Combinatorics.GraphFactor.FactorCriticality` (`PaperLib/Combinatorics/GraphFactor/FactorCriticality.lean`):
  $k$-factor-critical graphs (`SimpleGraph.IsKFactorCritical`), fractional $k$-factor-critical
  graphs (`SimpleGraph.IsFractionalKFactorCritical`), Favaron's characterization (**Lemma 2.1**,
  `SimpleGraph.isKFactorCritical_iff_forall_oddComponents_le`), and Ma's characterization
  (**Lemma 2.2**, `SimpleGraph.isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le`).

### Paper Formalization (`Papers/arxiv_2605_27173/`, `namespace Papers.arxiv_2605_27173`)

- `Papers.arxiv_2605_27173.ExtremalEdgeBounds` (`Papers/arxiv_2605_27173/ExtremalEdgeBounds.lean`):
  - Extremal clique-join families `joinCliqueWithTriangle`, `extremalCriticalGraph` (Figure 1,
    $K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)$),
    `extremalConnectedCriticalGraph` ($K_k \vee (K_{n - k - 3} \cup K_3)$), and
    `extremalFanLinGraph` ($K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1)$).
  - **Lemma 2.6** (`card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle`,
    `card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle`,
    `card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff`).
  - **Lemma 2.7** (`card_edgeFinset_kPlusOne_lt_extremalCriticalGraph`).
  - **Lemma 2.8** (`not_isKFactorCritical_extremalCriticalGraph`), together with $(k+1)$-connectivity
    (`isVertexConnected_extremalCriticalGraph`), minimum degree $\delta$
    (`minDegree_extremalCriticalGraph`), and fractional $k$-factor-criticality
    (`isFractionalKFactorCritical_extremalCriticalGraph`).
- `Papers.arxiv_2605_27173.JoinCliqueSpectrum` (`Papers/arxiv_2605_27173/JoinCliqueSpectrum.lean`):
  - Perron eigenvector symmetry reduction (`perronLeftVal`, `perronRightVal`,
    `perron_joinCliqueUnion_eq_left`, `perron_joinCliqueUnion_eq_right`) and clique lower bounds
    (`sub_lt_adjSpectralRadius_extremalCriticalGraph`).
  - **Lemma 2.3** (`adjSpectralRadius_joinCliqueUnion_lt_one`) and **Lemma 2.4**
    (`adjSpectralRadius_joinCliqueUnion_lt_joinCliqueWithTriangle`,
    `adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle`,
    `adjSpectralRadius_joinCliqueUnion_eq_joinCliqueWithTriangle_iff`).
- `Papers.arxiv_2605_27173.SizeCriticality` (`Papers/arxiv_2605_27173/SizeCriticality.lean`):
  - Shared $(k+1)$-connected structural reduction (`add_one_le_minDegree_of_isVertexConnected`,
    `exists_separatedPartition_of_not_isKFactorCritical`), Case 1 and Case 3 edge bounds
    (`card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt`,
    `card_edgeFinset_caseThree_lt_extremalCriticalGraph`).
  - **Theorem 1.3** (`isKFactorCritical_or_iso_extremalCriticalGraph_of_card_edgeFinset_ge`),
    Case 1 equality witness (`case1_edge_equality_witness`), and joint non-vacuity witness
    (`theorem_1_3_extremal_witness`).
- `Papers.arxiv_2605_27173.ExtremalSpectralComparisons` (`Papers/arxiv_2605_27173/ExtremalSpectralComparisons.lean`):
  - **Lemma 2.5** (`adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph`).
- `Papers.arxiv_2605_27173.ExtremalSectionOneComparisons` (`Papers/arxiv_2605_27173/ExtremalSectionOneComparisons.lean`):
  - Section 1 spectral comparison remarks (`adjSpectralRadius_extremalCriticalGraph_lt_fanLin`,
    sharpened `adjSpectralRadius_extremalCriticalGraph_lt_connected`) and the `(10, 3, 2)`
    counterexample (`not_adjSpectralRadius_extremalCriticalGraph_lt_connected_ten`).
- `Papers.arxiv_2605_27173.ConnectedCriticality` (`Papers/arxiv_2605_27173/ConnectedCriticality.lean`):
  - Connected fractional $k$-factor-critical reduction
    (`exists_separatedPartition_of_not_isKFactorCritical_connected`), **Theorem 1.2**
    (`isKFactorCritical_or_iso_extremalConnectedCriticalGraph_of_adjSpectralRadius_ge`),
    properties of `extremalConnectedCriticalGraph`, and joint non-vacuity witness
    (`theorem_1_2_extremal_witness`).
- `Papers.arxiv_2605_27173.SpectralCaseOneAlgebra` (`Papers/arxiv_2605_27173/SpectralCaseOneAlgebra.lean`):
  - Perron eigenvector transport (`perronVec_adjMatrix_eq_comp_iso`), non-complete spectral radius
    bound (`adjSpectralRadius_lt_sub_one_of_not_adj`), and Case 1 algebraic Rayleigh-quotient
    inequality (`case1_spectral_alg`).
- `Papers.arxiv_2605_27173.SpectralCaseOne` (`Papers/arxiv_2605_27173/SpectralCaseOne.lean`):
  - Section 4 Case 1 (`adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt`)
    spectral radius bound.
- `Papers.arxiv_2605_27173.SpectralCaseThree` (`Papers/arxiv_2605_27173/SpectralCaseThree.lean`):
  - Section 4 Case 3 (`adjSpectralRadius_caseThree_lt_extremalCriticalGraph`) spectral radius bound.
- `Papers.arxiv_2605_27173.SpectralCriticality` (`Papers/arxiv_2605_27173/SpectralCriticality.lean`):
  - **Theorem 1.4** (`isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge`),
    Section 1 strengthening corollaries showing Theorem 1.4 implies the **Theorem 1.2** and
    **Theorem 1.5** bounds for $(k+1)$-connected fractional $k$-factor-critical graphs
    (`isKFactorCritical_of_adjSpectralRadius_ge_connected`,
    `isKFactorCritical_of_adjSpectralRadius_ge_fanLin`), and joint non-vacuity witness
    (`theorem_1_4_extremal_witness`).
- `Papers.arxiv_2605_27173.FanLinSpectrum` (`Papers/arxiv_2605_27173/FanLinSpectrum.lean`):
  - 2-block clique-join profile (`fanLinProfile`, `joinCliqueUnionFanLinIso`), Perron shift
    bounds (`adjSpectralRadius_joinCliqueUnion_lt_fanLin`,
    `adjSpectralRadius_joinCliqueUnion_le_fanLin`,
    `adjSpectralRadius_joinCliqueUnion_eq_fanLin_iff`), and `s = k` spectral comparison
    (`adjSpectralRadius_fanLin_k_lt`).
- `Papers.arxiv_2605_27173.FanLinCaseOne` (`Papers/arxiv_2605_27173/FanLinCaseOne.lean`):
  - Case 1 ($s \ge \delta + 1$) spectral radius comparison for Theorem 1.5
    (`adjSpectralRadius_fanLin_lt_of_gt`).
- `Papers.arxiv_2605_27173.FanLinCaseThree` (`Papers/arxiv_2605_27173/FanLinCaseThree.lean`):
  - Connected odd-component reduction (`exists_separatedPartition_of_connected_not_isKFactorCritical`)
    and Case 3 ($k + 1 \le s \le \delta - 1$) spectral comparison
    (`adjSpectralRadius_fanLin_caseThree_lt`).
- `Papers.arxiv_2605_27173.FanLinCriticality` (`Papers/arxiv_2605_27173/FanLinCriticality.lean`):
  - **Theorem 1.5** (`isKFactorCritical_or_iso_extremalFanLinGraph_of_adjSpectralRadius_ge`),
    properties of `extremalFanLinGraph` (`card_extremalFanLinGraph_verts`,
    `connected_extremalFanLinGraph`, `minDegree_extremalFanLinGraph`,
    `not_isKFactorCritical_extremalFanLinGraph`), and joint non-vacuity witness
    (`theorem_1_5_extremal_witness`).
- `Papers.arxiv_2605_27173` (`Papers/arxiv_2605_27173.lean`):
  - Root export module re-exporting all fourteen formalization modules.
