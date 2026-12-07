# Gaussian Limits for Non-Cyclic and Elementary Abelian Sylow Subgroups of the Multiplicative Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Aimin Guo's paper `arXiv:2611.13753v1`.

## Source & Attribution

- **Title**: *Gaussian limits for non-cyclic and elementary abelian Sylow subgroups of the multiplicative group*
- **Author(s)**: Aimin Guo
- **Copyright**: Copyright © 2026 Aimin Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.13753 (`arXiv:2611.13753v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of every definition, intermediate estimate, lemma, proposition, main theorem (`thm:joint`), and corollary (`cor:scalar`, `cor:normalorders`, `cor:sigma`) in `arXiv:2611.13753v1`.
- **Canonical carriers**: Arithmetic functions (`Nat.totient`, `ArithmeticFunction.cardDistinctFactors`, `ArithmeticFunction.carmichael`, `ArithmeticFunction.dedekindPsi`, `ArithmeticFunction.sigma 1`), Sylow $q$-subgroups (`Sylow q (ZMod n)ˣ`), normal orders (`Nat.HasNormalOrder`), convergence in distribution (`MeasureTheory.TendstoInDistribution`), and Gaussian laws (`ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`) are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` definitions.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module(s) |
|:--- |:--- |
| §1–§2.1 Notation, cutoffs ($y, Q, z$), counts ($W, C, C_\sigma, E_r$), centers, $\Sigma_K$, Bernoulli/geometric models | `Papers/arxiv_2611_13753/Defs.lean` |
| §2.2 Prime sums (`lem:AP`, `eq:APall`, `eq:APmain`, `eq:APtail`, `eq:CRT`) & §2.3 fourth-moment bound (`lem:fourth`) | `Papers/arxiv_2611_13753/PrimeSums.lean` |
| §2.1 Kubilius sieve and geometric-to-Bernoulli total-variation transfer (`eq:TVinput`, `eq:TVsmall`, `eq:TVsecond`) | `Papers/arxiv_2611_13753/KubiliusSieve.lean`, `Papers/arxiv_2611_13753/KubiliusModel.lean` |
| §2.3 Output and input truncation (`lem:trunc`, `eq:Lone`, `eq:Ltwo`) | `Papers/arxiv_2611_13753/OutputTruncation.lean`, `Papers/arxiv_2611_13753/Truncation.lean` |
| §2.4 Local Sylow structure and comparison with group counts (`lem:groups`, `eq:elementaryLtwo`) | `Papers/arxiv_2611_13753/LocalSylow.lean`, `Papers/arxiv_2611_13753/GroupCounts.lean`, `Papers/arxiv_2611_13753/ElemAbelianCounts.lean` |
| §3.1 Positive association covariance inequality (`eq:covbound`) & model means (`eq:modelmean`, `eq:Zmean`) | `Papers/arxiv_2611_13753/BernoulliAssociation.lean`, `Papers/arxiv_2611_13753/ModelMeans.lean` |
| §3.1–§3.2 Small outputs (`eq:smalloutputs`), model dependence (`eq:pivotal`, `eq:mixedcov`), Gamma/Frullani integrals & positive definiteness of $\Sigma_K$ | `Papers/arxiv_2611_13753/ModelSmallOutputs.lean`, `Papers/arxiv_2611_13753/ModelDependence.lean`, `Papers/arxiv_2611_13753/CovarianceIntegrals.lean` |
| §3.2 Prime Number Theorem partial summation, leading center asymptotics & model covariance matrix (`eq:integral`, `eq:modelcov`) | `Papers/arxiv_2611_13753/PNTPartialSum.lean`, `Papers/arxiv_2611_13753/CenterAsymptotics.lean`, `Papers/arxiv_2611_13753/ModelCovariance.lean` |
| §3.3 Association characteristic-function factorization (`eq:blockCF`) & Gaussian limit in the model (`eq:modelCLT`) | `Papers/arxiv_2611_13753/AssociationCF.lean`, `Papers/arxiv_2611_13753/ModelCLT.lean` |
| §3.4 & §1 Return to arithmetic counts (`eq:finalLone`, `eq:finalLtwo`), `thm:joint` (`eq:joint`), `cor:scalar`, `cor:normalorders` | `Papers/arxiv_2611_13753/LimitTheorems.lean` |
| §1 Sum-of-divisors variant (`cor:sigma`) | `Papers/arxiv_2611_13753/SigmaCorollary.lean` |
| Top-level umbrella export | `Papers/arxiv_2611_13753.lean` |

## Key Lean Declarations

- **Arithmetic & model definitions**:
  - `Real.iterLog`, `ArithmeticFunction.nonCyclicSylowCount`, `ArithmeticFunction.commonTotientDedekindPrimes`, `ArithmeticFunction.commonTotientSigmaPrimes`, `ArithmeticFunction.elemAbelianSylowCount`
  - `ArithmeticFunction.cutoffY`, `ArithmeticFunction.cutoffQ`, `ArithmeticFunction.cutoffZ`, `ArithmeticFunction.occupancyCount`, `ArithmeticFunction.centerW`, `ArithmeticFunction.centerC`, `ArithmeticFunction.centerB`
  - `ArithmeticFunction.sylowLimitCovarianceMatrix`, `ArithmeticFunction.sylowLimitCovarianceMatrix_posDef`
  - `ProbabilityTheory.unifIntMeasure`, `ProbabilityTheory.bernoulliPrimeMeasure`, `ProbabilityTheory.geomPrimeMeasure`, `ProbabilityTheory.modelCoordVec`, `ProbabilityTheory.arithCoordVec`, `ProbabilityTheory.truncArithCoordVec`, `ProbabilityTheory.centerVec`
- **Main limit theorems** (`Papers/arxiv_2611_13753/LimitTheorems.lean`, `Papers/arxiv_2611_13753/SigmaCorollary.lean`):
  - `thm:joint`: `ProbabilityTheory.tendstoInDistribution_arithCoordVec`, `ProbabilityTheory.tendstoInDistribution_arithCoordVec_center_mean`, `ProbabilityTheory.tendsto_cov_arithCoordVec`, `ProbabilityTheory.abs_integral_arithCoordVec_sub_centerVec_le`, `ProbabilityTheory.tendsto_centerVec_div_scale`
  - `cor:scalar`: `ProbabilityTheory.tendstoInDistribution_nonCyclicSylowCount_std`, `ProbabilityTheory.tendstoInDistribution_nonCyclicSylowCount_exactStd`, `ProbabilityTheory.tendstoInDistribution_commonTotientDedekindPrimes_std`, `ProbabilityTheory.tendstoInDistribution_commonTotientDedekindPrimes_exactStd`, `ProbabilityTheory.tendsto_var_nonCyclicSylowCount`, `ProbabilityTheory.tendsto_var_commonTotientDedekindPrimes`, `ProbabilityTheory.tendsto_measureReal_Ioc_nonCyclicSylowCount`
  - `cor:normalorders`: `Nat.hasNormalOrder_nonCyclicSylowCount`, `Nat.hasNormalOrder_commonTotientDedekindPrimes`, `Nat.hasNormalOrder_elemAbelianSylowCount`
  - `cor:sigma`: `ProbabilityTheory.arithSigmaCoordVec`, `ProbabilityTheory.abs_integral_commonTotientSigma_sub_centerC_le`, `ProbabilityTheory.abs_integral_arithSigmaCoordVec_sub_centerVec_le`, `ProbabilityTheory.tendsto_cov_arithSigmaCoordVec`, `ProbabilityTheory.tendstoInDistribution_arithSigmaCoordVec`, `ProbabilityTheory.tendstoInDistribution_arithSigmaCoordVec_center_mean`
