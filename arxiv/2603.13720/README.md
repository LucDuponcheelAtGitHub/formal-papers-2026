# Dirichlet Series and Stirling-Type Asymptotics for Generalized Legendre Factorials (`arXiv:2603.13720v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Brian Diaz and Pascal Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized Legendre Factorials* (`generalized_legendre_factorials_strong_revision.tex`, `arXiv:2603.13720v2`), constructed inside `namespace Papers.arxiv_2603_13720` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dirichlet Series and Asymptotics for Generalized Legendre Factorials*
- **Author(s)**: Brian Diaz, Pascal Normanyo
- **Copyright**: Copyright © 2026 Brian Diaz, Pascal Normanyo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13720 (`arXiv:2603.13720v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark in `generalized_legendre_factorials_strong_revision.tex` (`arXiv:2603.13720v2`) is formalized faithfully with zero `sorry` under standard Lean axioms:

- **Section 1 (`thm:main` and exceptional-zero remark):** The main asymptotic formula $\log \mathrm{N}_\Sigma(n!_{K,f,\Sigma}) = \frac{1}{c} n \log n + C_{K,f,\Sigma} n + O_{K,\Sigma,f}(n e^{-a\sqrt{\log n}})$ with $C_{K,f,\Sigma} = \frac{\gamma + \kappa_{K,\Sigma} - \log c - 1}{c} + J_{K,f,\Sigma}(1)$ is proved both directly via the paper's Section 7 Dirichlet hyperbola method (`thm_main_via_hyperbola`, `thm_main_absNorm_via_hyperbola` in `MertensFormula.lean`) and via an alternative analytic contour-shift argument (`thm_main`, `thm_main_with_excZero`, `thm_main_absNorm_natCast` in `MainTheorem.lean`, with the optional exceptional real zero $\beta_1 \in (1/2, 1)$ of $\zeta_K$ isolated via `excZero` in `ZeroFreeBounds.lean`).
- **Section 2 (Arithmetic setup and factorial ideals):** `S.integer K` finite quotients and ideal norms (`Factorial.lean`); **Definition 2.1** (`HasLinearPrimeGrowth`, `hasLinearPrimeGrowth_iff_isBigO` in `DirichletSeries.lean`); **Definition 2.2** (`HasFiniteSublevel`, `legendreVal`, `legendreFactorialIdeal`, `count_integerPrimeOverOfNotMem_legendreFactorialIdeal` in `Factorial.lean`); and **Proposition 2.3 (`prop:increment`)** (`incrementB`, `summatoryS`, `summatoryS_natCast_eq_log_absNorm`, `prop_increment` in `Factorial.lean`).
- **Section 3 (Increment Dirichlet series):** The arithmetic weight $h_{K,f,\Sigma}(m)$ (`weightH`), the convolution identity $B_{K,f,\Sigma} = \mathbf{1} * h_{K,f,\Sigma}$ (`incrementB_eq_sum_divisors`), and **Proposition 3.1 (`prop:dirichlet`)** (`prop_dirichlet_weightH`, `prop_dirichlet_full` in `DeformedSeries.lean`; `dirichletSeriesD`, `dirichletSeriesH`, `prop_dirichlet` in `DirichletSeries.lean`).
- **Section 4 (`sec:zeta-comparison`):** The $\Sigma$-deleted Dedekind zeta function `dedekindZetaS` / `dedekindZetaSC`, the regular part `dedekindZetaSRegLogDeriv` ($\kappa_{K,\Sigma}$ at $s = 1$) (`DirichletSeries.lean`, `LaurentResidue.lean`), `localRemainder`, `seriesJ`, `prop_Jholomorphic`, `cor_decomposition` (`DirichletSeries.lean`), and **Proposition 4.1 (`prop:J`)** (`constBeta_KFS`, `constBeta_KFS_real`, `constC_KFS_real_eq_constBeta`, `dirichletSeriesHCont`, `prop_J_laurent_analyticAt`, `prop_J`, `prop_J_dirichletSeriesH_isBigO` in `DeformedSeries.lean`).
- **Section 5 (Deformed prime-ideal theorem):** The partial prime-ideal Chebyshev function `chebyshevPsiS` ($\psi_{K,\Sigma}$) and effective prime-ideal theorem (`primeIdealTheorem_effective_empty`, `primeIdealTheorem_effective`, `exists_abs_chebyshevPsiS_sub_self_le` in `PrimeIdealAsymptotics.lean`), `deformedPsi` ($\Psi_{K,f,\Sigma}$), **Lemma 5.1 (`lem:interval`)** (`lem_interval`), and **Proposition 5.2 (`prop:deformed-pit`)** (`prop_deformed_pit_diff`, `prop_deformed_pit`, `exists_abs_deformedPsi_sub_div_le` in `DeformedPIT.lean`).
- **Section 6 (`sec:constant`):** **Proposition 6.1 (`prop:mertens`)** (`prop_mertens` in `MertensFormula.lean`), identifying $\frac{1}{c} + \int_1^\infty E_f(t) t^{-2}\,dt = \beta_{K,f,\Sigma}$.
- **Section 7 (Dirichlet hyperbola method):** **Proposition 7.1 (`prop:hyperbola`)** (`summatoryH`, `recipSumH`, `hyperbolaSum`, `dirichlet_hyperbola_identity`, `prop_hyperbola` in `Hyperbola.lean`) and the resulting derivation of `thm:main` (`thm_main_via_hyperbola`, `thm_main_absNorm_via_hyperbola` in `MertensFormula.lean`). (All tacit positivity/regularity conditions such as $b, b' > 0$ in `prop_hyperbola` and `T.Infinite` / `Ring.HasFiniteQuotients` in `IsBhargavaLegendreSubset` are stated explicitly in the Lean signatures.)
- **Section 8 (Legendre subsets and examples):** Bhargava $M$-orderings (`IsDedekindDomain.IsPOrdering`, `IsDedekindDomain.bhargavaVal`, and `IsDedekindDomain.bhargavaFactorial` from `PaperLib.NumberTheory.BhargavaFactorial`) and **Corollary 8.1 (`cor:legendre`)** (`IsBhargavaLegendreSubset` with finite quotients, `E.Infinite`, and untruncated `HasSum`, non-vacuity witnesses `isBhargavaLegendreSubset_int_univ` and `isBhargavaLegendreSubset_int_four_mul`, `cor_legendre`, plus finitely-generated characteristic-zero generalizations `evrard_fares_corollary` and `evrard_fares_corollary_with_excZero` with exact constants $1/c$ and $C_{K,f,\Sigma}$ in `Applications.lean`); **Remark 8.2** (`exists_numberField_sIntegerRingEquiv`, `hasFiniteQuotients_of_finiteType`, `not_exists_numberField_sInteger_polynomial_zmod`, `not_exists_numberField_sInteger_polynomial_zmodTwo` in `DedekindOverring.lean`); **Example 8.3** (`remark_classical_stirling`, `thm_main_rat_stirling`); **Example 8.4** (`ratPredWeight`, `constC_KFS_real_ratPredWeight`, `thm_main_ratPredWeight`); and **Remark 8.5** (`thm_main_empty_and_S_same_leading`, `constC_KFS_real_sub_of_finite_diff`, `thm_main_finite_prime_change` in `Applications.lean`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_13720/Factorial.lean` | Section 2 `S`-integer ideal norms, `legendreVal`, `legendreFactorialIdeal`, `incrementB`, `summatoryS`, `prop_increment`, `ℚ` checks |
| `Papers/arxiv_2603_13720/DedekindOverring.lean` | Classification `exists_numberField_sIntegerRingEquiv`, `hasFiniteQuotients_of_finiteType`, and Section 8 Remark 8.2 (`𝔽_p[t]`) |
| `Papers/arxiv_2603_13720/DirichletSeries.lean` | Definition 2.1 (`HasLinearPrimeGrowth`), Section 3 (`dirichletSeriesD`, `dirichletSeriesH`, `prop_dirichlet`), Section 4 (`localRemainder`, `seriesJ`, `prop_Jholomorphic`, `cor_decomposition`) |
| `Papers/arxiv_2603_13720/LaurentResidue.lean` | Continued `dedekindZetaSC`, `dirichletSeriesDCont`, `dedekindZetaSRegLogDeriv`, `constA_KFS`, `constC_KFS`, `residueAtOne`, rectangle residue helpers |
| `Papers/arxiv_2603_13720/DeformedSeries.lean` | Section 3 `weightH` (`h_{K,f,Σ}`), `B = 1 * h`, `prop_dirichlet_weightH`; Section 4 `constBeta_KFS`, `dirichletSeriesHCont`, `prop_J` |
| `Papers/arxiv_2603_13720/PrimeIdealAsymptotics.lean` | Section 5 `chebyshevPsiS` (`ψ_{K,Σ}`) and effective prime-ideal theorem (`primeIdealTheorem_effective`) |
| `Papers/arxiv_2603_13720/Hyperbola.lean` | Section 7 `summatoryH`, `recipSumH`, `hyperbolaSum`, `dirichlet_hyperbola_identity`, and Proposition 7.1 (`prop_hyperbola`) |
| `Papers/arxiv_2603_13720/DeformedPIT.lean` | Section 5 `deformedPsi` (`Ψ_{K,f,Σ}`), Lemma 5.1 (`lem_interval`), and Proposition 5.2 (`prop_deformed_pit_diff`, `prop_deformed_pit`) |
| `Papers/arxiv_2603_13720/MertensFormula.lean` | Section 6 Proposition 6.1 (`prop_mertens`) and Section 7 hyperbola derivation of `thm:main` (`thm_main_via_hyperbola`) |
| `Papers/arxiv_2603_13720/ChebyshevBounds.lean` | Prime-ideal Chebyshev and linear-growth lower bounds |
| `Papers/arxiv_2603_13720/PerronInterval.lean` | Short-interval bounds on `∑ B_{K,f,Σ}(n)` for the analytic Perron remainder |
| `Papers/arxiv_2603_13720/PerronFormula.lean` | Truncated Perron formula at half-integer cutoffs |
| `Papers/arxiv_2603_13720/ZeroFreeBounds.lean` | Classical zero-free region, `logDeriv` bounds, `excZero`, and simple-pole residue at `β₁` |
| `Papers/arxiv_2603_13720/StripBounds.lean` | `O(log T)` strip bounds for `riemannZeta` and `seriesJ` |
| `Papers/arxiv_2603_13720/ContourBounds.lean` | Shifted-contour nonvanishing and `O((log T)^3)` bounds for `dirichletSeriesDCont` |
| `Papers/arxiv_2603_13720/MainTheorem.lean` | Alternative contour-shift proof (`thm_main`, `thm_main_with_excZero`, `thm_main_absNorm_natCast`, `thm_main_rat_stirling`) |
| `Papers/arxiv_2603_13720/Applications.lean` | Bhargava `M`-orderings, `IsBhargavaLegendreSubset`, Section 8 Corollary 8.1 (`cor_legendre`), `evrard_fares_corollary*`, Examples 8.3–8.4, Remark 8.5 |

## Verification

All 17 Lean 4 modules in this package compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and pass Lean 4 module-system, axiom, and declaration linter checks.
