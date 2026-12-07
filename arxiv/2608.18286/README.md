# Formalization of `arXiv:2608.18286`: How Far Are $d$-Dimensional Copulas with Uniform $(d-1)$-Marginals from (Total) Independence?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Damjana Kokol Bukovšek, Nik Stopar, Wolfgang Trutschnig, *How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from (total) independence?* (`arXiv:2608.18286`, DOI `10.1016/j.spl.2026.110948`).

None.

## Source & Attribution

- **Title**: *How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from (total) independence?*
- **Author(s)**: Damjana Kokol Bukovšek, Nik Stopar, Wolfgang Trutschnig
- **Copyright**: Copyright © 2026 Damjana Kokol Bukovšek, Nik Stopar, Wolfgang Trutschnig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18286 (`arXiv:2608.18286v1`); DOI: https://doi.org/10.1016/j.spl.2026.110948; *Statistics and Probability Letters* 240 (2027)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and remarks in `manuscript.tex` (`arXiv:2608.18286`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical carrier `ProbabilityTheory.MultivariateCopula d`.

All declarations live inside `namespace Papers.arxiv_2608_18286` and are exported through [`Papers/arxiv_2608_18286.lean`](Papers/arxiv_2608_18286/).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_18286/Defs.lean) | Coordinate-erased $(d-1)$-marginals `marginalErase`, the family `HasUniformSubmarginals` ($\mathcal{C}_d^{\Pi_{d-1}}$) with convexity and permutation invariance, the linkage family `IsLinkageCopula` ($\hat{\mathcal{C}}_d$), the uniform metric `uniformDist` ($d_\infty$), the extremal uniform distance `supUniformDistIndep` ($\Delta_{d_\infty}$), and the law-to-copula constructor `copulaOfLaw`. |
| [`MarkovKernel.lean`](Papers/arxiv_2608_18286/MarkovKernel.lean) | `m`-dimensional Lebesgue measure `unitCubeMeasure` on $[0, 1]^m$, regular conditional CDF kernels `IsCopulaMarkovKernel`, the independence kernel, and almost-sure uniqueness `isCopulaMarkovKernel_ae_eq`. |
| [`DyadicKernelApprox.lean`](Papers/arxiv_2608_18286/DyadicKernelApprox.lean) | Dyadic grid partitions, hyperrectangle signed-volume telescoping, and piecewise-constant conditional CDF approximations `approxDensity`. |
| [`MarkovKernelExistence.lean`](Papers/arxiv_2608_18286/MarkovKernelExistence.lean) | Existence of $(d-1)$-Markov kernels `exists_isCopulaMarkovKernel` via weak-$L^2$ compactness, functional realization `isCopulaMarkovKernel_of_ae_eq_fun`, and complete dependence `IsCompletelyDependent`. |
| [`D1Metric.lean`](Papers/arxiv_2608_18286/D1Metric.lean) | The conditioning-based metric `d1Dist` ($D_1$) on $\hat{\mathcal{C}}_d$, metric axioms, diameter bound `d1Dist_le_half` ($1/2$), the upper bound `d1Dist_indep_le_one_third` ($1/3$) from $\Pi_d$, equality iff completely dependent (`d1Dist_indep_eq_one_third_iff`), and `supD1DistIndep` ($\Delta_{D_1}$). |
| [`D1Maximization.lean`](Papers/arxiv_2608_18286/D1Maximization.lean) | Fractional-sum uniformity (`Lemma 3.1`), exact maximal $D_1$-distance $\Delta_{D_1} = 1/3$ and attainment for all $d \ge 3$ (`Theorem 3.2`), permutation minimax distance (`Corollary 3.3`), and uncountable shifted maximizers $A_a$ together with the exchangeable maximizer $B$ (`Remark 3.4`). |
| [`PointwiseBounds.lean`](Papers/arxiv_2608_18286/PointwiseBounds.lean) | Sharp pointwise lower and upper bounds `lowerSubmarginalBound` ($S_d$) and `upperSubmarginalBound` ($T_d$) on $\mathcal{C}_d^{\Pi_{d-1}}$ and attainment via multilinear tent extensions for all $d \ge 2$ (`Proposition 3.5`). |
| [`UniformBounds.lean`](Papers/arxiv_2608_18286/UniformBounds.lean) | Exact negative box volume $-3^{-(d-1)}$ on $[1/3, 2/3]^3 \times [0, 1/3]^{d-3}$ showing $S_d$ and $T_d$ are proper quasi-copulas for $d \ge 3$ (`Lemma 3.6`), and exact extremal uniform distance $\Delta_{d_\infty} = 2^{-d}$ with attainment for all $d \ge 2$ (`Theorem 3.7`). |
| [`JointExtremal.lean`](Papers/arxiv_2608_18286/JointExtremal.lean) | Explicit $3$-dimensional bitwise parity-odd copula attaining both $\Delta_{d_\infty} = 1/8$ and $\Delta_{D_1} = 1/3$ (`Example 3.8`, Figure 2), together with the asymptotic decay $\lim_{d \to \infty} \Delta_{d_\infty} = 0$ versus $\Delta_{D_1} = 1/3$ (`Remark 3.9`). |

## Statement Correspondence

| Source Item (`manuscript.tex`) | Lean Declaration(s) in `Papers.arxiv_2608_18286` |
|:--- |:--- |
| Section 2 ($\mathcal{C}_d^{\Pi_{d-1}}$, $\hat{\mathcal{C}}_d$, $d_\infty$, $D_1$, $K_A$, complete dependence) | `HasUniformSubmarginals`, `IsLinkageCopula`, `uniformDist`, `IsCopulaMarkovKernel`, `exists_isCopulaMarkovKernel`, `isCopulaMarkovKernel_ae_eq`, `IsCompletelyDependent`, `d1Dist`, `d1Dist_le_half`, `d1Dist_indep_le_one_third`, `d1Dist_indep_eq_one_third_iff` |
| Lemma 3.1 | `uniform_fract_add_of_indep` |
| Theorem 3.2 | `modularSumCopula`, `hasUniformSubmarginals_modularSumCopula`, `isCompletelyDependent_modularSumCopula`, `supD1DistIndep_eq_one_third`, `exists_d1Dist_indep_eq_supD1DistIndep` |
| Corollary 3.3 | `minPermD1DistIndep`, `isCompletelyDependent_perm_modularSumCopula`, `sup_minPermD1DistIndep_eq_one_third`, `exists_minPermD1DistIndep_eq_one_third` |
| Remark 3.4 | `shiftedModularSumCopula`, `hasUniformSubmarginals_shiftedModularSumCopula`, `d1Dist_shiftedModularSumCopula_indep`, `injOn_shiftedModularSumCopula`, `symmModularSumCopula`, `perm_symmModularSumCopula`, `hasUniformSubmarginals_symmModularSumCopula`, `d1Dist_symmModularSumCopula_indep` |
| Proposition 3.5 | `lowerSubmarginalBound`, `upperSubmarginalBound`, `lowerSubmarginalBound_le_of_hasUniformSubmarginals`, `le_upperSubmarginalBound_of_hasUniformSubmarginals`, `exists_copula_eq_lowerSubmarginalBound`, `exists_copula_eq_upperSubmarginalBound` |
| Lemma 3.6 (proper quasi-copula counterexample) | `counterexampleRectLower`, `counterexampleRectUpper`, `hyperrectVol_lowerSubmarginalBound_eq`, `hyperrectVol_upperSubmarginalBound_eq`, `not_isMultivariateCopula_lowerSubmarginalBound`, `not_isMultivariateCopula_upperSubmarginalBound` |
| Theorem 3.7 | `supUniformDistIndep_eq`, `exists_uniformDist_indep_eq_supUniformDistIndep` |
| Example 3.8 & Figure 2 | `dyadicParityFlip`, `dyadicParityCopula3`, `hasUniformSubmarginals_dyadicParityCopula3`, `isCompletelyDependent_dyadicParityCopula3`, `d1Dist_dyadicParityCopula3_indep`, `dyadicParityCopula3_half`, `uniformDist_dyadicParityCopula3_indep`, `exists_joint_extremal_copula_three` |
| Remark 3.9 | `tendsto_supUniformDistIndep_atTop` |
