# Formalization of *Emergence of Correlations Between Records and Maximum in Random Time Series* (`arXiv:2610.23217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of Satya N. Majumdar, Sanjib Sabhapandit, and Grégory Schehr, *Emergence of Correlations Between Records and Maximum in Random Time Series* (`arXiv:2610.23217v1`, compiled source `Draft_prl_sub.tex`, including the Letter and End Matter).

All formalized definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Emergence of Correlations Between Records and Maximum in Random Time Series*
- **Author(s)**: Satya N. Majumdar, Sanjib Sabhapandit, Gregory Schehr
- **Copyright**: Copyright © 2026 Satya N. Majumdar, Sanjib Sabhapandit, Gregory Schehr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.23217 (`arXiv:2610.23217v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Compiled scope**: The formalization covers the mathematical and probabilistic results in the compiled document `Draft_prl_sub.tex` (Main Letter and End Matter; empirical weather-station precipitation analyses, Monte Carlo comparisons, and the open AR(1) future-work outlook at lines 233–235 are non-theorem observational or open items). The separate uncompiled file `SuppMat_prl_sub.tex` is excluded from the compiled manuscript and out of scope, though the combinatorial/analytic results cited from it in `Draft_prl_sub.tex` (the joint record-maximum generating function, product factorization, double generating functions, covariance generating function, and asymptotic scalings) are proved from first principles.
- **Schematic vs. empirical figures**: Schematic figures `Fig_IID.pdf` and `Fig_IID_dry.pdf` illustrate the record values `R_1, ..., R_K = M`, inter-record ages, and dry days (`X_i = 0`, yielding `K = M = 0` when all `n` days are dry) formalized in `Defs.lean` and `DryDayModel.lean`. The remaining figures (`gcn3.pdf`, `gcn7.pdf`, `dwd_cn1.pdf`, `dwd_cn2.pdf`, `Plot_Ct_unif.pdf`, `cn0.pdf`) are Monte Carlo simulation curves and empirical DWD German weather-station precipitation plots, which are observational/numerical comparisons rather than formal theorems (and `Plot_Ct_unif.pdf`'s analytical curve matches the closed-form and unimodality results proved in `RandomRecordUniform.lean` and `RandomRecordShape.lean`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

Root umbrella export: `Papers/arxiv-2610.23217.lean` (`Papers.arxiv_2610_23217`).

1. **`Papers.arxiv_2610_23217.Defs`** (`Papers/arxiv-2610.23217/Defs.lean`): core observables (`prefixMax`, `recordCount`, `IsWetRecord`, `wetRecordCount`), dry-day mixture law (`dryDayMixture`), `wetCdf`, `wetSurvival`, `mixedCdf`, `recordMaxCov`, tail moments `firstTailMoment`/`secondTailMoment`, `criticalDryProb`, and random-record functions (`einFunc`, `randomRecordCov`).
2. **`Papers.arxiv_2610_23217.ContinuousIID`** (`Papers/arxiv-2610.23217/ContinuousIID.lean`): independence of `K_n` and `M_n` (`q = 0`), vanishing covariance `covariance_prefixMax_recordCount_eq_zero` on general continuous real-valued i.i.d. sequences (and `recordMaxCov_eq_zero_of_continuous` for `C_0(n) = 0`), `𝔼[K_n] = H_n`, unsigned Stirling distribution `P(K_n = k) = [n, k] / n!`, and general-CDF joint, marginal, and product generating functions (Eqs. (3) and (4) of `Draft_prl_sub.tex`).
3. **`Papers.arxiv_2610_23217.DryDayModel`** (`Papers/arxiv-2610.23217/DryDayModel.lean`): wet-day count `n_W`, binomial distribution (Eq. (5) of `Draft_prl_sub.tex`), almost-sure `K_n = M_n = 0` when `n_W = 0`, conditional independence and product law given `n_W` (Eq. (6) of `Draft_prl_sub.tex`), and conditional expectations.
4. **`Papers.arxiv_2610_23217.DryDayDoubleGF`** (`Papers/arxiv-2610.23217/DryDayDoubleGF.lean`): binomial mixture decomposition of `𝔼[φ(K_n, M_n)]`, cumulative double generating function `(1 - q v)^{u - 1} / (1 - v g(M))^u` (Eq. (7) of `Draft_prl_sub.tex`), marginal and product generating functions, and the connected CDF / JPDF double generating functions.
5. **`Papers.arxiv_2610_23217.DryDayCovariance`** (`Papers/arxiv-2610.23217/DryDayCovariance.lean`): power-series expansions (End Matter Eqs. (EM1)–(EM3)), covariance generating function (Eq. (8) of `Draft_prl_sub.tex`), and the exact series identity `recordMaxCov_eq_explicitRecordMaxCov` (Eq. (9) of `Draft_prl_sub.tex`).
6. **`Papers.arxiv_2610_23217.ShapeTransition`** (`Papers/arxiv-2610.23217/ShapeTransition.lean`): exact small-`n` formulas `C_q(1)` and `C_q(2)` (End Matter Eqs. (EM4)–(EM7)), strict positivity `explicitRecordMaxCov_pos` (`0 < C_q(n)` for `n ≥ 1`), critical threshold `q_c` (Eq. (10) and End Matter Eq. (EM12)), canonical `ProbabilityTheory.exponentialPDFReal 1` and `TauCeti.Probability.uniformPDFReal 0 1` closed forms, and `C_q(n) → 0`.
7. **`Papers.arxiv_2610_23217.ShapeMonotonicity`** (`Papers/arxiv-2610.23217/ShapeMonotonicity.lean`): full discrete shape characterization—strict monotonicity on `n ≥ 1` for `0 < q < q_c`, boundary monotonicity for `q = q_c`, and strict single-peak unimodality for `q_c < q < 1`.
8. **`Papers.arxiv_2610_23217.GeneralTailDecay`** (`Papers/arxiv-2610.23217/GeneralTailDecay.lean`): shared survival-tail and logarithmic sandwich lemmas together with general Pareto-tail large-`n` (`C_q(n) ~ n^{-(1 - 1 / μ)}`) and large-`t` (`C(t) ~ t^{-(1 - 1 / μ)}`) decay theorems (`μ > 1`).
9. **`Papers.arxiv_2610_23217.StretchedExpTailDecay`** (`Papers/arxiv-2610.23217/StretchedExpTailDecay.lean`): universal large-`n` (`log C_q(n) / log n → -1`) and large-`t` (`log C(t) / log t → -1`) decay exponents (`ν = 1`) for general stretched-exponential densities (`-log f(x) / x^γ → a`, `γ, a > 0`).
10. **`Papers.arxiv_2610_23217.TailDecay`** (`Papers/arxiv-2610.23217/TailDecay.lean`): large-`n` asymptotics `C_q(n) ~ n^{-ν}` specialized to canonical `ProbabilityTheory.exponentialPDFReal 1` (`ν = 1`), `TauCeti.Probability.weibullPDFReal γ 1` (`ν = 1`), and `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` (`ν = 1 - 1 / μ`).
11. **`Papers.arxiv_2610_23217.RandomRecordLimit`** (`Papers/arxiv-2610.23217/RandomRecordLimit.lean`): complementary exponential integral identity `ℋ(x) = γ_E + ln x + E_1(x)` using `Real.expIntegralE1` (End Matter Eqs. (EM15) and (EM16)), scaling convergence `C_q(n) → C(t)` (End Matter Eq. (EM14)), Laplace transform (End Matter Eq. (EM13)), small-`t` linear scaling `μ_1 t`, positivity, and non-monotonicity of `C(t)`.
12. **`Papers.arxiv_2610_23217.RandomRecordUniform`** (`Papers/arxiv-2610.23217/RandomRecordUniform.lean`): closed-form `C(t) = (2 / t) e^{-t} ∫_0^t (cosh x - 1) / x dx` for `TauCeti.Probability.uniformPDFReal 0 1` (End Matter Eq. (EM17)) and small-`t` / large-`t` expansions (End Matter Eq. (EM18)).
13. **`Papers.arxiv_2610_23217.RandomRecordShape`** (`Papers/arxiv-2610.23217/RandomRecordShape.lean`): exact derivative and unique-peak unimodality of `C(t)` on `[0, ∞)` plus large-`t` decay rates across canonical `ProbabilityTheory.exponentialPDFReal 1`, `TauCeti.Probability.weibullPDFReal γ 1`, and `TauCeti.Probability.generalizedParetoPDFReal (1 / μ) (1 / μ)` distributions.
14. **`Papers.arxiv_2610_23217.WetRecordMarginals`** (`Papers/arxiv-2610.23217/WetRecordMarginals.lean`): `wetDensityMeasure` CDF bounds, marginal prefix-maximum CDF `P(M_n ≤ M) = g(M)^n` and generating function, wet-day record generating function `(1 - q v)^{u - 1} / (1 - v)^u`, exact binomial harmonic formula for `𝔼[K_n]`, and `𝔼[K_n] / ln n → 1` for `0 ≤ q < 1`.
15. **`Papers.arxiv_2610_23217.RecordMaxCorollaries`** (`Papers/arxiv-2610.23217/RecordMaxCorollaries.lean`): positivity `0 < μ_2 ≤ μ_1` and `0 < q_c < 1` for general wet-day densities, canonical validations (`exponentialPDFReal_isWetDensity`, `uniformPDFReal_isWetDensity`, `weibullPDFReal_isWetDensity`, `generalizedParetoPDFReal_isWetDensity`), canonical i.i.d. process `dryDayProcessMeasure` (`exists_dryDayMixture_iid_process`), compact-support `[0, x^*]` truncations, and probabilistic `recordMaxCov P X n` lifts (including `recordMaxCov_pos` for all `n ≥ 1`, canonical PDF lifts, and general Pareto/stretched-exponential tail decays).

## Formalization Notes

None. All mathematical results in `Draft_prl_sub.tex` are formalized directly under standard Lean axioms.
