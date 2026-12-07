# Weighted Density Bounds for Covering Systems over Dedekind Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Jihui Chen, *Weighted density bounds for covering systems over Dedekind domains*, [arXiv:2610.35139v1](https://arxiv.org/abs/2610.35139).

None.

## Source & Attribution

- **Title**: *Weighted density bounds for covering systems over Dedekind domains*
- **Author**: Jihui Chen
- **Source Preprint**: [arXiv:2610.35139](https://arxiv.org/abs/2610.35139) (arXiv `math.NT`, October 26, 2026)
- **Copyright**: Copyright © 2026 Jihui Chen
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2610_35139.lean`, `Papers/arxiv_2610_35139/*.lean`, the reusable Axiom A modules under `PaperLib/NumberTheory/DedekindAxiomA/`, and `Papers/arxiv_2610_35139/{README,ERRATA}.md`) is an AI-generated adapted work translating the definitions, theorems, and proofs of the source preprint into Lean 4 (licensed under Apache-2.0).
- **Non-Endorsement**: No endorsement by the original author or any affiliated institution is implied.

## Scope

- **Analytic Axiom A prerequisites**: Knopfmacher's abstract Prime Number Theorem (via the Wiener–Ikehara Tauberian theorem and Abel summation), generalized Mertens theorems for arbitrary exponent $\rho > 0$, and concrete instantiations for $\mathbb{Z}$ and the ring of integers $\mathcal{O}_K$ of any algebraic number field $K$ are proved unconditionally in `PaperLib.NumberTheory.DedekindAxiomA`.
- **Exact coverage boundaries**:
  - Every formalizable definition, lemma, proposition, theorem, and corollary in Sections 1–6 of `arXiv:2610.35139` is formalized over an arbitrary Dedekind domain $D$ with finite residue quotients (`Ring.HasFiniteQuotients D`).
  - Remark 3.8 (which notes an analogy with abstract residue arithmetical semigroups and explicitly declines to develop that theory) and the open problem at the end of Section 6 (asking whether the iterated-logarithmic factor in Corollary 1.2 can be removed) are non-theorem remarks/problems and are not formalized.
  - In Section 3's abstract distortion theorem (`thm:abstractDistortion`), the routine tacit convention that covering moduli are proper ideals (`∀ l : Λ, (I l : Ideal D) ≠ ⊤`) is stated explicitly; in the main density theorems of Sections 1, 4, and 5, the threshold $N(I_\lambda) \ge M \ge 2$ satisfies this automatically.

## Module Structure & Source Correspondence

### Reusable Axiom A Foundations

- `PaperLib/NumberTheory/DedekindAxiomA/` (`Defs.lean`, `EulerProduct.lean`, `PrimeCounting.lean`, `Mertens.lean`, re-exported via `PaperLib/NumberTheory/DedekindAxiomA.lean`):
  - Bounded-norm ideal/prime/prime-power counting (`idealsLE`, `idealCount`, `primesLE`, `primeCount`, `PrimeIdealPow`), ideal von Mangoldt & Chebyshev functions (`idealVonMangoldt`, `idealPsi`, `idealTheta`), and Knopfmacher's Axiom A (`IsAxiomA`, `axiomAConstant`) with concrete witnesses (`isAxiomA_int`, `isAxiomA_ringOfIntegers`).
  - Ideal zeta function (`idealZeta`), meromorphic continuation across $\mathrm{Re}(w) = \rho$, Euler product, $3$–$4$–$1$ boundary nonvanishing, Wiener–Ikehara abstract Prime Number Theorem (`IsAxiomA.primeCount_isEquivalent`), and generalized Mertens first and second theorems (`IsAxiomA.isBigO_primeSummatory_inv_rpow_sub_log_log`, `IsAxiomA.exists_primeSummatory_inv_le_log_log_add_of_one`, `IsAxiomA.summable_inv_absNorm_of_lt_one`, `IsAxiomA.tsum_tail_inv_absNorm_isBigO_of_lt_one`).

### Paper Modules (`Papers/arxiv_2610_35139/`)

| Module | Paper Sections & Results | Headline Declarations |
|:--- |:--- |:--- |
| `PeriodicDensity.lean` | Sec. 1–3 (`\eqref{eq:periodicDensity}`, `mult(A)`, `Q`) | `coset`, `IsPeriodicMod`, `IsPeriodic`, `periodicDensityMod`, `periodicDensity`, `uncoveredSet`, `coveringLcm`, `coveringMultiplicity` |
| `Preliminaries.lean` | Sec. 1–2 (`\eqref{eq:MertensUpper}`, `\eqref{eq:AaDef}`, `\eqref{eq:muaDefIntro}`, `\eqref{eq:primeIdealUpper}`) | `HasMertensUpper`, `HasPrimeIdealUpper`, `primeWeightedSum`, `idealMultWeight`, `idealWeightOfFun`, `ideal_gcd_eq_sup`, `ideal_lcm_eq_inf` |
| `PrimeStages.lean` | Sec. 2–3 (`\eqref{eq:Qfactor}`, `lem:measureBasic`) | `stagePrime`, `stageExp`, `stageModulus`, `tailModulus`, `stageIndices`, `stageSet`, `stageCrtEquiv`, `stageAlpha`, `stageFactor`, `distortMeas`, `distortExtMeas`, `distortSetMeas`, `distortSetMeas_succ_eq_of_isPeriodicMod`, `distortSetMeas_succ_le`, `distortSetMeas_succ_le_of_subset` |
| `Distortion.lean` | Sec. 3 (`lem:BiMoment`, `lem:classBound`, `lem:averageDistortion`, `thm:abstractDistortion`) | `distortNu`, `distortExp`, `stageMoment1`, `stageMoment2`, `stageBeta`, `totalBeta`, `distortSetMeas_stageSet_le_stageBeta`, `distortSetMeas_coset_le`, `distortExp_pointwiseDistortion_le`, `uncoveredSet_nonempty_of_totalBeta_lt_one`, `periodicDensity_uncoveredSet_ge_of_totalBeta_lt_one`, `periodicDensity_uncoveredSet_ge_of_totalBeta_le_half` |
| `MomentBounds.lean` | Sec. 3 (`\eqref{eq:alphaUnion}`, `lem:generalMoment`, `prop:firstSecond`) | `stagePrefix`, `stagePrimePartExp`, `stageAlpha_le_sum_stageIndices`, `stageMoment1_le_sharp`, `stageMoment_kth_le`, `sum_lcm_distortNu_div_absNorm_eq`, `stageMoment1_le_prod`, `stageMoment2_le_prod` |
| `MeanValue.lean` | Sec. 1, 2.1, 5.1–5.2 (`thm:meanValueIntro`, `prop:AxiomAanalytic`, `rem:numberFieldAxiomA`, `thm:meanValueRho`) | `axiomA_analytic`, `axiomA_analytic_critical`, `axiomA_analytic_subcritical`, `weightedEulerProduct`, `squarefreePrimeWeight`, `idealMultWeight_eq_sum_squarefreePrimeWeight`, `tendsto_idealSummatory_idealMultWeight_div_rpow`, `idealSummatory_idealMultWeight_sub_isLittleO`, `tendsto_sum_Ioc_idealMultWeight_div_rpow` |
| `WeightedDensity.lean` | Sec. 1, 4, 5.1 (`lem:eulerProduct`, `thm:mainWeighted`, `cor:simpleCriterion`, `cor:explicitWeight`, `cor:AxiomACritical`) | `eulerProduct_bound_of_hasMertensUpper`, `periodicDensity_uncoveredSet_ge_of_weighted_criterion`, `periodicDensity_uncoveredSet_ge_of_simple_criterion`, `iterLog`, `explicitWeightFun`, `periodicDensity_uncoveredSet_ge_explicitWeight`, `explicitWeightFun_isLittleO_log_rpow_div`, `eventually_explicitWeightFun_lt_prime`, `periodicDensity_uncoveredSet_ge_of_isAxiomA_one`, `periodicDensity_uncoveredSet_ge_explicitWeight_int`, `periodicDensity_uncoveredSet_ge_explicitWeight_ringOfIntegers` |
| `Applications.lean` | Sec. 5.3–5.4 (`thm:interval`, `thm:subcritical`, `rem:criticality`) & intended-domain witnesses | `periodicDensity_uncoveredSet_ge_exp_of_Ioc`, `periodicDensity_uncoveredSet_ge_const_of_Ioc`, `periodicDensity_uncoveredSet_ge_const_of_Ioc_explicitWeight`, `subcriticalEulerProduct`, `periodicDensity_uncoveredSet_ge_of_subcritical`, `exists_ne_heightOneSpectrum_absNorm_eq_five`, `exists_equal_norm_covering_interval_witness_cyclotomicFour`, `exists_nondegenerate_covering_weighted_density_witness` |
| `HigherMoments.lean` | Sec. 6 (`\eqref{eq:kDistortionIneq}`, `\eqref{eq:kMomentGrowth}`, `prop:higherMomentBarrier`) | `posPart_sub_le_rpow_mul`, `posPart_sub_eq_of_ratio`, `pow_diff_tsum_sub_le`, `stageMoment_kth_le_log_pow`, `distortSetMeas_stageSet_le_kth_log_pow`, `not_summable_inv_absNorm_of_isAxiomA_one`, `summable_log_rpow_div_absNorm_iff`, `summable_moment_scheme_iff`, `momentExponent`, `strictMonoOn_momentExponent`, `higher_moment_barrier` |
| `Papers/arxiv_2610_35139.lean` | Umbrella export of all 9 submodules | Re-exports `PeriodicDensity` through `HigherMoments` |

## Building

From the repository root:

```bash
lake build --no-ansi -q PaperLib.NumberTheory.DedekindAxiomA 'Papers.arxiv_2610_35139'
```
