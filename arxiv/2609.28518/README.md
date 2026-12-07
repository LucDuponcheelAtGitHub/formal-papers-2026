# Cutoff on Non-Negatively Curved Chains Without Symmetric Support Condition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kazuki Okamura's paper *Cutoff on non-negatively curved chains without symmetric support condition* (`arXiv:2609.28518v1`), authored completely in the namespace `Papers.arxiv_2609_28518` with reusable Markov-process and mixing-cutoff infrastructure in `PaperLib`.

All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `arXiv:2609.28518v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

## Source & Attribution

- **Title**: *Cutoff on non-negatively curved chains without symmetric support condition*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2026 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28518 (`arXiv:2609.28518v1`); arXiv math.PR (2026), publication date 2026-09-22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`, compiled lines 1–1283).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

### Paper Modules (`Papers/arxiv_2609_28518/`)

- [`Papers/arxiv_2609_28518.lean`](Papers/arxiv_2609_28518/): Root export module importing all 12 formalization leaves.
- [`Defs.lean`](Papers/arxiv_2609_28518/Defs.lean): Stationary distributions (`stationaryDist`), directed step distance and diameter (`directedDist`, `directedDiam`), return-path asymmetry bound (`returnPathBound`), symmetric support predicate (`HasSymmSupport`), and inverse off-diagonal transition bounds (`matrixInvMinOffDiag`, `invMinPosEntry`, `invMinOffDiag`).
- [`PoissonMedian.lean`](Papers/arxiv_2609_28518/PoissonMedian.lean): Poisson median lower bound (`poisson_median_gt_half`, `poissonMeasure_Ici_gt_one_half`, `sum_range_poisson_lt_one_half`).
- [`Curvature.lean`](Papers/arxiv_2609_28518/Curvature.lean): Directed graph Lipschitz seminorm (`graphLipNorm`), variational relaxation time (`relaxationTime`), universal $1/2$ lower bound (`one_half_le_relaxationTime`), zero-pinned iterated carré du champ formula (`two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero`), Bakry–Émery curvature (`bakryEmeryCurvature`), and cutoff predicates (`HasMixingCutoff`, `HasDiscreteMixingCutoff`).
- [`LogGradient.lean`](Papers/arxiv_2609_28518/LogGradient.lean): Non-reversible varentropy mixing-window bound (`ctmcMixingTime_sub_le_two_div_sq_relaxationTime`), semigroup local concentration (`supNorm_mulVec_exp_sq_sub_sq_le`), logarithmic gradient Lipschitz estimate (`graphLipNorm_log_ctmcDensity_le`), time-reversed transition bound (`invMinOffDiag_timeReversed_le`), lower heat-kernel entry bound (`invMinPosEntry_exp_smul_rateOneGenerator_le`), and explicit logarithmic gradient and varentropy bounds (`graphLipNorm_log_ctmcDensity_le_explicit`, `ctmcMaxRelVarentropy_le_mul_sq`).
- [`DiameterBound.lean`](Papers/arxiv_2609_28518/DiameterBound.lean): Monotonicity of continuous-time mixing times (`ctmcMixingTime_le_of_le`), quantitative cutoff-window bound under non-negative Bakry–Émery curvature (`ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg`), stationary mean distance inequality (`stationaryMean_directedDist_le_of_ctmcMixingTime`), and directed diameter bound (`directedDiam_le_of_ctmcMixingTime`).
- [`LazyUnlazy.lean`](Papers/arxiv_2609_28518/LazyUnlazy.lean): $\delta$-laziness (`IsLazyChain`), unlazied kernel construction (`unlazyKernel`) and round-trip identities with `ProbabilityTheory.Kernel.lazyKernel`, plus structural, directed-distance, and off-diagonal probability comparisons (`\label{lem:lazy-comparison}` (1)–(3)).
- [`Cutoff.lean`](Papers/arxiv_2609_28518/Cutoff.lean): Cycle sharpness and symmetric-support $\Delta(P) \ge 2$ remarks, directed Moore bound (`log_card_div_one_add_log_invMinOffDiag_le_directedDiam`), asymptotic varentropy bound (`eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le`), main continuous-time cutoff theorem (`hasMixingCutoff_of_bakryEmeryCurvature_nonneg`), Salez symmetric-support specialization (`main_assumption_iff_salez_of_hasSymmSupport`), and state-space-size sufficiency criterion (`hasMixingCutoff_of_card_sufficient`).
- [`DiscreteCutoff.lean`](Papers/arxiv_2609_28518/DiscreteCutoff.lean): Relaxation time, Bakry–Émery curvature, semigroup, and mixing-time scaling between $P$ and $Q$ (`\label{lem:lazy-comparison}` (4)–(6)), Chen–Saloff-Coste mixing-time ratio (`tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime`), continuous-to-discrete mixing-time equivalence (`tendsto_ctmcMixingTime_div_discreteMixingTime`), and discrete-time cutoff theorem for lazy chains (`hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg`).
- [`AbelianGroups.lean`](Papers/arxiv_2609_28518/AbelianGroups.lean): Multiplicative and additive Cayley random walk kernels (`mulCayleyKernel`, `cayleyKernel`), iterated carré du champ sum-of-squares formula (`markovCarreDuChampIter_mulCayleyKernel_self`), irreducibility, uniform stationary distribution, and non-negative Bakry–Émery curvature on finite abelian groups (`abelian_mulCayleyKernel`, `abelian_cayleyKernel`).
- [`CayleySpectral.lean`](Papers/arxiv_2609_28518/CayleySpectral.lean): Finite abelian Fourier character averages (`charAvg`, `maxNontrivialCharRe`), Plancherel variance and Dirichlet-energy identities, spectral relaxation time and return-path bounds, the asymmetric generating set $\{1, 4, 7\}$ on $\mathbb{Z}/12\mathbb{Z}$ (`returnPathBound_cayleyKernel_zmod12AsymGenSet`), and the bound $k \le 2$ on $(\mathbb{Z}/3\mathbb{Z})^d$ (`returnPathBound_cayleyKernel_zmodThree_le_two`).
- [`RandomSubset.lean`](Papers/arxiv_2609_28518/RandomSubset.lean): Serfling expander tail bound and asymmetry probability bound for uniform $m$-subsets, quantitative and almost-sure cutoff for random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$ (`z3dRandom_part1`, `z3dRandom_part2`), and unconditional common-probability-space realization via `MeasureTheory.Measure.infinitePi` (`exists_z3dRandomSubset_cutoff`).
- [`RandomSubsetDiscrete.lean`](Papers/arxiv_2609_28518/RandomSubsetDiscrete.lean): Scaling comparison for the main cutoff assumption (`main_assumption_ratio_lazyKernel_le`), almost-sure discrete-time cutoff for lazy random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$ (`z3dLazyRandom_cutoff`), and canonical `Measure.infinitePi` realization (`exists_z3dRandomSubset_lazy_cutoff`).

### Supporting `PaperLib/` Prerequisite Modules

- [`PaperLib/Probability/MarkovProcess/NonreversibleVarentropy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovProcess/NonreversibleVarentropy.lean): Time-reversed adjoint density propagation, non-reversible $L^2(\pi)$ contraction, worst-case continuous-time relative varentropy (`ctmcMaxRelVarentropy`), non-reversible varentropy mixing-window estimates, and a directed $3$-cycle witness.
- [`PaperLib/Probability/MixingCutoff/LazyStepRegularity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/LazyStepRegularity.lean): $\delta$-lazy transition matrices (`deltaLazyMatrix`) and $O(k^{-1/2})$ one-step total-variation regularity via binomial unimodality and Petrov's quantitative local limit theorem.
- [`PaperLib/Probability/MixingCutoff/ContCutoffCriteria.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/ContCutoffCriteria.lean): Continuous-time cutoff scale invariance, mixing-time ratio criteria, and threshold equivalence for Markov generators.
- [`PaperLib/Probability/MixingCutoff/PoissonTauberian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/PoissonTauberian.lean): Poisson Chebyshev tail bounds, clamped linear interpolation, Gaussian convolution injectivity, standardized Poisson central limit theorem, and Arzelà–Ascoli diagonal subsequence extraction.
- [`PaperLib/Probability/MixingCutoff/LazyCutoffComparison.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/LazyCutoffComparison.lean): Chen–Saloff-Coste (2013, Theorem 3.1) continuous-to-$\delta$-lazy discrete-time cutoff transfer and asymptotic mixing-time ratio $1 - \delta$.
- [`PaperLib/Probability/MixingCutoff/LazyCutoffSharpness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/LazyCutoffSharpness.lean): Sharpness at $\delta = 0$ via the periodic $2$-state swap chain and deterministic progression chain witness (`transitChainFin`).

## Theorem-to-Section Map (`cutoff_asym_arXiv-v1.tex`)

| Paper item | Source location | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| Definition `\label{def:k}` | §1.1 (L170–173) | `returnPathBound`, `hasSymmSupport_iff_returnPathBound_eq_one` (`Defs.lean`) |
| Theorem `\label{thm:main}` & `\eqref{eq:main-assumption}` | §1.1 (L200–208) | `hasMixingCutoff_of_bakryEmeryCurvature_nonneg`, `hasMixingCutoff_of_three_le_card` (`Cutoff.lean`) |
| Theorem `\label{thm:discrete}` | §1.1 (L231–237) | `hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg`, `hasDiscreteMixingCutoff_of_three_le_card` (`DiscreteCutoff.lean`) |
| Theorem `\label{thm:Thm5Salez}` | §2.1 (L265–270) | `ctmcMixingTime_sub_le_two_div_sq_relaxationTime` (`LogGradient.lean`) |
| Lemma `\label{lem:semigroup}` | §2.1 (L281–285) | `poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm`, `supNorm_mulVec_exp_sq_sub_sq_le` (`LogGradient.lean`) |
| Lemma `\label{lem:log-Pt-Lip}` | §2.1 (L309–313) | `graphLipNorm_log_ctmcDensity_le` (`LogGradient.lean`) |
| Lemma `\label{lem:delta-star}` | §2.1 (L344–346) | `invMinOffDiag_timeReversed_le` (`LogGradient.lean`) |
| Lemma `\label{lem:poisson-median}` | §2.1 (L379–382) | `poisson_median_gt_half`, `poissonMeasure_Ici_gt_one_half`, `sum_range_poisson_lt_one_half` (`PoissonMedian.lean`) |
| Lemma `\label{lem:Pt-upper}` | §2.1 (L399–402) | `invMinPosEntry_exp_smul_rateOneGenerator_le` (`LogGradient.lean`) |
| Proposition `\label{thm:3.14}` | §2.1 (L433–439) | `graphLipNorm_log_ctmcDensity_le_explicit`, `graphLipNorm_log_ctmcDensity_le_mul_sq`, `ctmcMaxRelVarentropy_le_mul_sq` (`LogGradient.lean`) |
| Proposition `\label{thm:5.1}` | §2.1 (L466–472) | `ctmcMixingTime_sub_le_of_bakryEmeryCurvature_nonneg` (`DiameterBound.lean`) |
| Proposition `\label{prop:6.3}` & `\eqref{eq:exp-dist-pi}` | §2.2 (L488–491) | `stationaryMean_directedDist_le_of_ctmcMixingTime`, `directedDiam_le_of_ctmcMixingTime` (`DiameterBound.lean`) |
| Lemma `\label{lem:trel-lower}` | §2.3 (L570–572) | `one_half_le_relaxationTime` (`Curvature.lean`) |
| Proposition `\label{thm:7.2}` & `\eqref{eq:assump-varentropy}` | §2.3 (L590–601) | `eventually_ctmcMaxRelVarentropy_ctmcMixingTime_le`, `exists_nat_ctmcMaxRelVarentropy_ctmcMixingTime_le` (`Cutoff.lean`) |
| Remark `\label{rem:delta-symmetric}` | §2.3 (L682–697) | `two_le_invMinOffDiag_of_hasSymmSupport`, `log_two_le_log_invMinOffDiag_of_hasSymmSupport` (`Cutoff.lean`) |
| Remark `\label{rem:delta-one}` | §2.3 (L699–709) | `invMinOffDiag_cycleKernel_two_and_hasSymmSupport`, `invMinOffDiag_cycleKernel_and_not_hasSymmSupport` (`Cutoff.lean`) |
| Lemma `\label{lem:moore}` | §2.3 (L715–717) | `log_card_div_one_add_log_invMinOffDiag_le_directedDiam` (`Cutoff.lean`) |
| Proposition `\label{prop:sufficient}` & `\eqref{eq:suff}` | §2.3 (L745–757) | `tendsto_ctmcMixingTime_ratio_of_card_sufficient`, `main_assumption_of_card_sufficient`, `hasMixingCutoff_of_card_sufficient` (`Cutoff.lean`) |
| Lemma `\label{lem:lazy-comparison}` (1)–(3) | §2.4 (L816–820) | `isMarkovKernel_unlazyKernel`, `isIrreducible_unlazyKernel`, `stationaryDist_unlazyKernel`, `directedDist_unlazyKernel`, `returnPathBound_unlazyKernel`, `invMinOffDiag_unlazyKernel` (`LazyUnlazy.lean`) |
| Lemma `\label{lem:lazy-comparison}` (4)–(6) | §2.4 (L821–824) | `relaxationTime_unlazyKernel`, `bakryEmeryCurvature_unlazyKernel`, `exp_smul_rateOneGenerator_unlazyKernel`, `ctmcMixingTime_unlazyKernel` (`DiscreteCutoff.lean`) |
| Equation `\eqref{eq:CSC-ratio}` | §2.4 (L928–930) | `tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime` (`DiscreteCutoff.lean`) |
| Remark `\label{rem:discrete-continuous}` | §2.4 (L944–949) | `tendsto_ctmcMixingTime_div_discreteMixingTime` (`DiscreteCutoff.lean`) |
| Theorem `\label{thm:abelian}` & `\eqref{eq:abelian-squares}` | §3.1 (L979–983, L1038) | `abelian_mulCayleyKernel`, `abelian_cayleyKernel`, `markovCarreDuChampIter_mulCayleyKernel_self` (`AbelianGroups.lean`) |
| Lemma `\label{lem:gamma2-formula}` | §3.1 (L988–994) | `two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero` (`Curvature.lean`) |
| Example `\label{exa:z12}` | §3.1 (L1046–1054) | `zmod12AsymGenSet`, `zmod12AsymGenSet_ne_neg`, `addSubgroup_closure_zmod12AsymGenSet`, `returnPathBound_cayleyKernel_zmod12AsymGenSet` (`CayleySpectral.lean`) |
| Lemma `\label{lem:cayley-spectral}` | §3.2 (L1081–1088) | `invMinOffDiag_cayleyKernel`, `relaxationTime_cayleyKernel`, `returnPathBound_cayleyKernel`, `returnPathBound_cayleyKernel_eq_one_iff` (`CayleySpectral.lean`) |
| Lemma `\label{lem:k-exponent-3}` | §3.2 (L1148–1151) | `returnPathBound_cayleyKernel_zmodThree_le_two`, `returnPathBound_cayleyKernel_zmodThree_eq_two_iff` (`CayleySpectral.lean`) |
| Lemma `\label{lem:random-subset}` | §3.2 (L1166–1174) | `uniformOn_powersetCard_maxNontrivialCharRe_le`, `hasLaw_maxNontrivialCharRe_ge_le`, `uniformOn_powersetCard_eq_neg_le`, `hasLaw_eq_neg_le` (`RandomSubset.lean`) |
| Theorem `\label{thm:z3d-random}` | §3.2 (L1201–1213) | `z3dRandom_part1`, `z3dRandom_part2`, `exists_z3dRandomSubset_cutoff` (`RandomSubset.lean`) |
| Corollary `\label{cor:z3d-lazy}` | §3.2 (L1252–1258) | `main_assumption_ratio_lazyKernel_le`, `z3dLazyRandom_cutoff`, `exists_z3dRandomSubset_lazy_cutoff` (`RandomSubsetDiscrete.lean`) |

## Verification

Verified on frozen repository state under Lean `v4.36.0` via scoped `lake build` and all supporting `PaperLib` modules, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
