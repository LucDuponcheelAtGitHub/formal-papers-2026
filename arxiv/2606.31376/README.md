# The Sharp Threshold for Rainbow Stackings of Random Edge-Colourings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The sharp threshold for rainbow stackings of random edge‐colourings*
- **Author(s)**: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan
- **Copyright**: Copyright © 2026 Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31376 (`arXiv:2606.31376v1`); DOI: https://doi.org/10.1112/blms.70522; *Bulletin of the London Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $K_n$ be the complete graph on $n$ vertices with $N = \binom{n}{2}$ edges, and let
$\chi_1, \dots, \chi_m : \binom{[n]}{2} \to C_r$ be $m \ge 2$ independent, uniformly random
$r$-edge-colourings of $K_n$. A *rainbow stacking* is a vertex-permutation tuple
$\sigma = (\sigma_1, \dots, \sigma_m) \in \mathfrak{S}_n^m$ such that at every edge position
$e \in \binom{[n]}{2}$, the $m$ superimposed colours
$\chi_1(\sigma_1^{-1}(e)), \dots, \chi_m(\sigma_m^{-1}(e))$ are pairwise distinct.

Setting the critical centre
$$r_0(n) := \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6},$$
this directory formalizes the sharp threshold localization of Liu, Ma, Xiang, and Yan
(`arXiv:2606.31376v1`):

1. **Sharp Threshold (`sharp_threshold_rainbow_stacking`, Theorem 1.1)**: For every fixed integer
   $m \ge 2$ and every diverging window $\omega : \mathbb{N} \to \mathbb{R}$ ($\omega(n) \to
   \infty$),
   - **(a)** if $r(n) \le r_0(n) - \omega(n) / (\log n)^2$ eventually, then
     $\mathbb{P}(\exists\text{ rainbow stacking}) \to 0$ (`tendsto_rainbowStackingProb_zero`);
   - **(b)** if $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ eventually, then
     $\mathbb{P}(\exists\text{ rainbow stacking}) \to 1$ (`tendsto_rainbowStackingProb_one`).
2. **Exact Rounded Threshold on a Density-One Set (`exact_rounded_threshold_on_density_one_set`,
   Abstract & Sections 1 and 6)**: Because $(r_0(n + 1) - r_0(n)) \log n \to m / 4$ while the
   unresolved window $\omega(n) / (\log n)^2$ shrinks to $0$, the subset `exactThresholdNatSet m`
   of integers $n$ at which $r_0(n)$ is separated from $\mathbb{Z}$ by at least
   $\sqrt{\log n} / (\log n)^2$ has natural asymptotic density $1$ (and is infinite), and along
   this set the integer threshold is sharp between $\lceil r_0(n) \rceil - 1$ and
   $\lceil r_0(n) \rceil$, resolving the exact-threshold problem of Alon, Defant, and Kravitz.

Question 6.1 in Section 6 (determining the threshold when the number of layers grows as
$m = m(n) \to \infty$) is a prose open research problem posed for future work.

## Formalization Notes

None.

## Module Map

### Paper Formalization (`Papers/arxiv_2606_31376/`)

All declarations reside in `namespace Papers.arxiv_2606_31376` and are re-exported by
`Papers/arxiv_2606_31376.lean`:

| Module | Paper Coverage & Key Declarations |
| :--- | :--- |
| `Defs.lean` | Sections 1–2: complete-graph edges (`CompleteEdge`, `permCompleteEdge`), stackings (`Stacking`, `IsRainbowStacking`, `HasRainbowStacking`), count $Z$ (`rainbowStackingCount`), parameters $N, L, R_n, c_m, r_0(n)$ (`edgeCount`, `logFact`, `entropyThreshold`, `thresholdConst`, `criticalThreshold`), uniform probability measure (`uniformEdgeColoringMeasure`, `rainbowStackingProb`), first-moment identities (`integral_rainbowStackingCount`), free diagonal $\mathfrak{S}_n$ action (`diagShift`), $n! \mid Z$ (`factorial_dvd_rainbowStackingCount`), and sharp Markov bound (`rainbowStackingProb_le_integral_div_factorial`). |
| `FirstMoment.lean` | Section 2 & Theorem 1.1(a): real-palette monotonicity (`realExpectedStackingProb_mono`), logarithmic Taylor expansion (`abs_log_pow_mul_realExpectedStackingProb_sub_le`), cancellation of $c_m = (2m - 1)/6$ (`main_term_criticalThreshold_sub_eq`), and subcritical non-existence (`tendsto_rainbowStackingProb_zero`, `tendsto_not_hasRainbowStacking_one`). |
| `CollisionWeight.lean` | Section 3: vertex-relabelling symmetry reduction (`relStacking`, `integral_rainbowStackingCount_sq`) and pairwise/total collision weights (`pairWeight`, `totalWeight`, `pairWeight_eq_choose_add_twoCycleCount`). |
| `AuxGraph.lean` | Sections 3–4: auxiliary conflict graph $G_\pi$ (`auxGraph`), proper-colouring equivalence (`auxGraphColoringEquiv`), second-moment chromatic-polynomial identity (`second_moment_eq_sum_chromaticPolynomial`), exact edge count (`card_edgeFinset_auxGraph`), maximum-degree bound $\Delta(G_\pi) \le 2m - 2$ (`maxDegree_auxGraph_le`), and sharp triangle lower bound (`mul_edgeCount_le_three_mul_card_cliqueFinset_add`). |
| `ChromaticBound.lean` | Sections 3–4 (Proposition 3.2): finite-$n$ and uniform $(1 + o(1))$ upper bounds on $P_{G_\pi}(r)$ and $\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ (`aeval_chromaticPolynomial_auxGraph_le`, `exists_tendsto_zero_chromaticPolynomial_auxGraph_le`). |
| `TreeReduction.lean` | Sections 5.1–5.3: normalized weighted permutation sum $S_n(\rho)$ (`normalizedPermSum`), truncated endpoint $\rho_0(n)$ (`rhoEndpoint`), Kruskal maximum spanning tree majorization (`exists_kruskalTree_for_stacking`), small-weight bound (`lowWeightPart_le_exp`, `tendsto_exp_smallWeightK0_one`), and tree-defect overcount (`admissibleTreeDefects`, `highWeightPart_le_treeDefectSum`). |
| `NearEndpoint.lean` | Section 5.3: Kruskal monotone ordering of moved-vertex defects near the identity (`monotone_moved_of_mem_nearEndpointDefects`), difference coordinates and positive suffix sums (`eventually_log_two_le_suffixSum_nearEndpointCoeff`), and near-endpoint vanishing (`tendsto_nearEndpoint_treeDefectSum_zero`). |
| `GammaReduction.lean` | Section 5.4 (first half): non-endpoint cutoff $z = n - y + 2$ (`nonEndpointCutoffZ`), inverse-binomial map $h(K)$ (`invChooseTwo`), and Gamma counting reduction (`gammaCountingSum_le_six_div_gamma`, `nonEndpointDefects_treeDefectSum_le_gammaSum`). |
| `NonEndpoint.lean` | Section 5.4 (second half): continuous Gamma profile (`gammaProfileObj`), digamma convexity and constant-block boundary maximization (`exists_boundary_maximizer`), and non-endpoint vanishing (`tendsto_nonEndpoint_treeDefectSum_zero`). |
| `WeightedSum.lean` | Sections 3 & 5.5 (Proposition 3.3): synthesis of $S_n(\rho) \to 1$ and $S_n(r(n) - c_m) \to 1$ (`tendsto_normalizedPermSum_one`, `tendsto_normalizedPermSum_sub_thresholdConst_one`). |
| `ThresholdSpacing.lean` | Sections 1 & 6: rounded integer threshold $\lceil r_0(n) \rceil$ (`roundedThreshold`), forward-difference scaling $(r_0(n + 1) - r_0(n)) \log n \to m / 4$ (`tendsto_criticalThreshold_succ_sub_mul_log`), and natural asymptotic density $1$ of `exactThresholdNatSet m` (`hasAsymptoticDensity_exactThresholdNatSet`). |
| `Main.lean` | Abstract, Sections 1, 3 & 6: Paley–Zygmund lower bound (`sq_integral_rainbowStackingCount_le_prob_mul_second_moment`), supercritical second-moment concentration $\mathbb{E}[Z^2] / (\mathbb{E}[Z])^2 \to 1$ (`tendsto_second_moment_div_sq_first_moment_one`), Theorem 1.1(b) (`tendsto_rainbowStackingProb_one`), combined Theorem 1.1 (`sharp_threshold_rainbow_stacking`), density-one exact threshold (`exact_rounded_threshold_on_density_one_set`), and joint non-vacuity (`joint_nonvacuity_sharp_threshold`). |

### Supporting General Library Modules (`PaperLib/`)

- `PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.{Basic,SubtreeActivity,RootedSubtrees,ClusterExpansion}`:
  Whitney's spanning-subgraph expansion and leading coefficients of the chromatic polynomial,
  deletion–contraction spanning-tree majorants for connected spanning alternating sums,
  bounded-degree rooted-subtree generating bounds, Sokal–Borgs complex zero-free disk, and
  Fadnavis's second-order logarithmic cluster expansion for bounded-degree graphs.
- `PaperLib.Combinatorics.Derangements.FixedPairs`: enumeration of permutations with prescribed
  fixed points and transpositions and setwise-fixed unordered vertex pairs.
- `PaperLib.Optimization.Combinatorial.{SpanningTree,Bottleneck}`: maximum-weight spanning trees
  and Kruskal path-bottleneck majorization on complete graphs.
- `PaperLib.Analysis.SpecialFunctions.{StirlingBinet,Polygamma}`: Robbins–Stirling factorial
  bounds and digamma/polygamma estimates.
- `PaperLib.Probability.Exchangeability.AsymptoticDensity`: natural asymptotic density on
  $\mathbb{N}$.
