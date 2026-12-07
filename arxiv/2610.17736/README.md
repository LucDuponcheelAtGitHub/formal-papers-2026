# Distribution-Dependent Improvements of McDiarmid's Inequality via Rényi Divergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.17736v1` (*Distribution-Dependent Improvements of McDiarmid's Inequality via Rényi Divergence*, by Amedeo Roberto Esposito, Adrien Vandenbroucque, and Michael Gastpar) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distribution-Dependent Improvements of McDiarmid's Inequality via Rényi Divergence*
- **Author(s)**: Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar
- **Copyright**: Copyright © 2026 Amedeo Roberto Esposito, Adrien Vandenbroucque, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17736 (`arXiv:2610.17736v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, corollaries, remarks, and quantitative examples in `arXiv:2610.17736v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or conditional conjecture hypotheses:

- **Section 2 (Preliminaries)**: Marton's squared transportation cost $\mathcal{M}^2(\nu, \mu)$ (`martonCostSq`) over couplings (`TauCeti.IsCoupling`) and the bounded-differences Cauchy–Schwarz expectation-difference bound (`abs_integral_sub_le_sqrt_sum_sq_mul_martonCostSq`).
- **Section 3 (Obstruction for Arbitrary Measures)**: **Theorem 1** (`thm:impossibility`, `impossibility_marton_renyi`, `impossibility_marton_renyi_pi`), proving via the binary mixture counterexample $\nu = (1 - s)\mathrm{Ber}(1/2)^{\otimes n} + s\delta_{1^n}$ that $\mathcal{M}^2(\nu, \mu) = n s^2 / 4$ (`martonCostSq_counterexampleMeasure`) while $\lim_{n \to \infty} D_\alpha(\nu \Vert \mu) = -\frac{\alpha}{1 - \alpha}\log(1 - s)$ (`tendsto_toReal_renyiDiv_counterexampleMeasure`) for $0 < \alpha < 1$, contrasted with linear KL growth $D(\nu \Vert \mu) = s n \log 2 + O(1)$.
- **Section 4 (Additive Functions)**: **Proposition 1** (`prop:boundedDifferencesOfMeans` / `thm:product-transport`, `abs_integral_additiveSum_sub_le_renyiDiv`) and **Remark 1** (`hasBoundedDifferences_additiveSum`).
- **Section 4.1 (Distribution-Dependent Gilardoni Inequality)**: **Proposition 2** (`prop:refined-pinsker`, `sq_integral_sub_le_logMeanWeight_renyiDiv`), **Corollary 1** (`cor:refined-gilardoni`, `probTvDist_sq_le_gilardoniWeight_renyiDiv`), strictness $\Gamma_\alpha(\nu, \mu) < 1/2$ for $\nu \neq \mu$ (`gilardoniWeight_lt_half_of_ne`), Gilardoni's inequality (`ofReal_two_mul_alpha_mul_probTvDist_sq_le_renyiDiv`), and explicit coordinate upper bounds (`coordTransportConst_le_explicit`).
- **Section 4.2 (Concentration via Rényi Divergence)**: Exponential-tilt factorization on product measures (`tilted_pi_additiveSum`), **Theorem 2** (`thm:mgf`, `cgf_additiveSum_le` and `measureReal_additiveSum_ge_le`), **Remark 2** (`tilted_fairCoinProd_allOnesCentered` and `impossibility_marton_renyi_tilted`), KL quadratic comparison (`renyi_bound_lt_kl_bound_iff`), and the tilted-variance lower bound (`renyiCorrection_eq_integral_variance_tilted`, `mul_inf_variance_le_renyiCorrection`).
- **Section 5 (Bernoulli Sums and Continuous Example)**: Binary Rényi coordinate constants and Ordentlich–Weinberger identity $\kappa_1(p) = \psi(p)/2$ (`bernoulliKappa_one_eq`), exact Chernoff, KL–Pinsker, McDiarmid, and Rényi tail bounds (`measureReal_bernoulliSampleMean_sub_ge_le_binaryKL`, `measureReal_bernoulliSampleMean_sub_ge_le_klRate`, `measureReal_bernoulliSampleMean_sub_ge_le_mcdiarmid`, `measureReal_bernoulliSampleMean_sub_ge_le_renyiRate`), **Proposition 3** (`prop:strict`, `bernoulliKLRate_lt_bernoulliRenyiRate`), **Remark 3** ($\alpha > 1$ strict improvement `bernoulliKLRate_lt_bernoulliRenyiRateGtOne` on $1 - 2p < u < 1 - p$ and exact coincidence at $u = 1 - 2p$), and **Example 1** (`ex:continuous`, certified rate and $n = 10$ tail-bound ratio bounds for the truncated exponential density on $[0, 1]$). Figure 1 (`fig:binary`) is a numerical plot of the four rate functions formalized in `BernoulliRates.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_17736/Defs.lean` | `martonCostSq`, `coordTransportConst`, `totalTransportConst`, `logMeanWeight`, `gilardoniSet`, `gilardoniWeight`, `renyiCorrection` |
| `Papers/arxiv_2610_17736/MartonObstruction.lean` | Section 2.2 Marton transport, Section 3 Theorem 1 (`impossibility_marton_renyi`), and Remark 2 (`impossibility_marton_renyi_tilted`) |
| `Papers/arxiv_2610_17736/RefinedGilardoni.lean` | Section 4.1 Proposition 2 (`sq_integral_sub_le_logMeanWeight_renyiDiv`), Corollary 1 (`probTvDist_sq_le_gilardoniWeight_renyiDiv`), and explicit coordinate bounds |
| `Papers/arxiv_2610_17736/AdditiveConcentration.lean` | Section 4 Proposition 1 (`abs_integral_additiveSum_sub_le_renyiDiv`), Remark 1, Section 4.2 Theorem 2 (`cgf_additiveSum_le`, `measureReal_additiveSum_ge_le`), and tilted-variance bounds |
| `Papers/arxiv_2610_17736/BernoulliRates.lean` | Section 5 Bernoulli CGF, `binaryRenyiDiv`, `bernoulliKappa`, `bernoulliKappa_one_eq`, Chernoff/KL/Rényi rates and tail bounds |
| `Papers/arxiv_2610_17736/BernoulliStrictImprovement.lean` | Section 5 Proposition 3 (`bernoulliKLRate_lt_bernoulliRenyiRate`) and Remark 3 (`bernoulliKLRate_lt_bernoulliRenyiRateGtOne`, $u = 1 - 2p$ coincidence) |
| `Papers/arxiv_2610_17736/TruncatedExponentialExample.lean` | Section 5 Example 1 (`ex:continuous`) truncated exponential law, certified KL and Rényi rates, and $n = 10$ ratio bound (`truncExp_ten_bound_ratio_gt`) |
| `Papers/arxiv_2610_17736.lean` | Top-level paper umbrella module |
