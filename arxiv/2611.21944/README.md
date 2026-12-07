# Decision-Weighted Limit Theorems: Less Conservative Robust Optimization (`arXiv:2611.21944v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Decision-Weighted Limit Theorems: Less Conservative Robust Optimization*
- **Authors**: Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini
- **Source**: [arXiv:2611.21944v2](https://arxiv.org/abs/2611.21944) (`arXiv:2611.21944v2`, `math.OC`)
- **Copyright**: Copyright © 2026 Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini (retained under CC BY 4.0)
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2611_21944.lean`, `Papers/arxiv_2611_21944/*.lean`) and companion documentation (`README.md`) constitute an AI-generated adaptation translated from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original authors or their institutions is implied.

**Entry point**: `Papers.arxiv_2611_21944` (`Papers/arxiv_2611_21944.lean`)

## Overview

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, without `sorry`) of all theoretical results and the knapsack test problem formulation from Dimitris Bertsimas, Danique de Moor, Dick den Hertog, and Federica Donnini, *Decision-Weighted Limit Theorems: Less Conservative Robust Optimization* ([arXiv:2611.21944v2](https://arxiv.org/abs/2611.21944)). All paper-specific declarations live inside `namespace Papers.arxiv_2611_21944`.

### Scope

- **Formalized in full**:
  - **Section 2 (`WeightedCLT`, `UniformWeightedCLT`)**: weighted centered sums $S(\bm{x})$, exact Gaussian chance-constraint equivalence and Lorentz second-order cone reformulation, weighted Lindeberg–Feller central limit theorem, uniform weighted CLT (`\label{prop:uniform-clt}`, $\psi(r) \to 0$ as $r \to 0^+$), finite-sample violation bound, and an intended-domain non-Gaussian Rademacher product witness.
  - **Section 3 (`WeightedStable`)**: canonical closed convex 3D power cone `ProperCone.powerCone`, exact stability of decision-weighted $\alpha$-stable sums ($1 < \alpha < 2$), symmetry and positivity of $q_{1-\varepsilon}^{(\alpha)}$, exact power-norm chance-constraint equivalence, convexity and 3D power-cone epigraph reformulation, weight-ratio bounds $n^{-1/\alpha} \le R_\alpha(\bm{x}) \le 1$, domain-of-attraction asymptotic coverage, and an intended-domain $3/2$-stable product witness.
  - **Section 4 (`DualNormDominance`)**: conjugate exponents $p^* = p / (p - 1)$, Hölder duality characterization of $\mathcal{U}_W^{(p)}$, uncertainty-set and worst-case protection dominance, feasible-region and optimal-value dominance for minimization and maximization, sharpness of $\eta_j \ge C\sigma_j$, and Example 1 strict-inclusion witness on $\mathbb{R}^3$.
  - **Section 5.1 (`KnapsackComparison`)**: binary $0$–$1$ knapsack support and weighted constraint (`\eqref{eq:knap weighted constraint}`), protection terms $\pi_W(S)$ and $\pi_U(S)$ with exact attainment of $\pi_U(S)$ over $\mathcal{U}_U^{(2)}$ (`\eqref{eq:protection-terms}`), protection-ratio lower bound $\pi_U(S)/\pi_W(S) \ge 1/R(\bm{x})$ (`\eqref{eq:ratio-bound}`), and a concrete `Fin 4` witness.
- **Omitted (empirical sections)**: Sections 5.2–5.4 report numerical experiments (48,000 dynamically solved random knapsack instances in Python/NumPy and 5,000-draw Monte Carlo violation probabilities) and are outside the scope of this formalization.

To build this formalization:

```bash
lake build
```

## Module Structure & Source Correspondence

| Paper Section | Module | Lines | Key Declarations & Results |
|:--- |:--- | ---: |:--- |
| Section 2 (`\label{sec:weighted CLT}`, `\eqref{eq:conditions weighted CLT}`) | `Papers.arxiv_2611_21944.WeightedCLT` | 569 | `weightedCenteredSum`, `diagEuclideanNorm`, `weightedNormalApproxError`, `maxWeightRatio`, `uniformNormalApproxError`, `gaussianReal_zero_one_quantile_pos`, `chanceConstraint_iff_soc_of_gaussian`, `weightedDetConstraint_mem_secondOrderCone_iff`, `tendstoInDistribution_weightedSum_of_isLindeberg` |
| Section 2 | `Papers.arxiv_2611_21944.UniformWeightedCLT` | 651 | `chanceConstraint_eventually_of_weightedCLT`, `tendsto_uniformNormalApproxError`, `chanceConstraint_violation_le`, `uniformNormalApproxError_rademacher_witness` |
| Section 3 | `Papers.arxiv_2611_21944.WeightedStable` | 734 | `stableDiagScaleNorm`, `hasLaw_weightedSum_stableMeasure`, `hasLaw_weightedDot_stableMeasure`, `cdf_stableMeasure_zero_skew_zero`, `quantile_stableMeasure_zero_skew_pos`, `chanceConstraint_iff_powerNorm_of_stable`, `convex_weightedStableFeasible`, `norm_toLp_le_iff_exists_powerCone`, `mem_weightedStableFeasible_iff_powerCone`, `stableWeightRatio`, `rpow_neg_inv_le_stableWeightRatio`, `chanceConstraint_eventually_of_stableLimit`, `chanceConstraint_and_powerCone_stableWitness` |
| Section 4 (`\label{sec:theoretical comparison}`, Example 1) | `Papers.arxiv_2611_21944.DualNormDominance` | 782 | `conjExp`, `holderConjugate_ofReal_conjExp`, `unweightedUncertaintySet`, `weightedUncertaintySet`, `isCompact_unweightedUncertaintySet`, `isGreatest_dotProduct_weightedUncertaintySet`, `unweightedFeasibleRegion`, `weightedFeasibleRegion`, `weightedUncertaintySet_subset_unweightedUncertaintySet`, `weightedProtection_le_sSup_unweighted`, `unweightedFeasibleRegion_subset_weightedFeasibleRegion`, `sInf_weighted_le_sInf_unweighted`, `sSup_unweighted_le_sSup_weighted`, `exists_unweighted_not_mem_weighted_of_eta_lt`, `exampleOne_decision_mem_weighted_not_unweighted` |
| Section 5.1 (`\label{subsec:test-problem}`, `\eqref{eq:knap weighted constraint}`, `\eqref{eq:ratio-bound}`) | `Papers.arxiv_2611_21944.KnapsackComparison` | 634 | `knapsackSupport`, `knapsackIndicator`, `mem_weightedFeasibleRegion_binary_iff`, `mem_weightedFeasibleRegion_binary_iff_knapsackSupport`, `knapsackWeightedProtection`, `knapsackUnweightedProtection`, `knapsackWeightedProtection_le_knapsackUnweightedProtection`, `isGreatest_knapsackUnweightedProtection`, `mem_unweightedFeasibleRegion_binary_iff`, `knapsackProtection_ratio_ge_inv_maxWeightRatio`, `knapsackComparison_witness` |
