# Formalization of `arXiv:2609.13000`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Ye Liang, *"Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete Monitoring Systems"* (`arXiv:2609.13000`, `arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional megatheorem axioms and zero conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete Monitoring Systems*
- **Author(s)**: Ye Liang
- **Copyright**: Copyright © 2026 Ye Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13000v1 (`arXiv:2609.13000v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical models, definitions, transition kernels, structural propositions, corollaries, algorithms, analytical calibration/benchmark identities, and proofs in `arxiv.tex`:
  - Two-sided integer random-walk monitoring with absorbing boundary `{-k, k}`, raw first-passage time `N_k`, parity-corrected stopping time `T_k` (`eq:Tk`), degenerate boundary regime `k = 1`, signed interior transient matrix `P_sgn`, and conditional remaining-useful-life (RUL) resolvent moments (`eq:RUL`).
  - Even and odd parity-skeleton birth–death transition matrices `Q_even`, `Q_odd`, `P_even`, `P_odd` (`eq:even_prob`, `eq:odd_prob`) and exact signed-reflection equivalence between `T_k` under `integerWalk p` and absorption of the parity skeleton (`eq:surv_even`, `eq:surv_odd`).
  - Appendix A (`app:lr`, `eq:lr`) exact adjacent-row likelihood-ratio identities and strict ordering, order-`2` total nonnegativity (`Matrix.IsTotallyNonnegOfOrder 2`) and Kijima uniform monotonicity (`prop:kijima`), discrete increasing failure rate (`prop:IFR`), log-concavity, hazard-product survival identity, and new-better-than-used submultiplicativity (`cor:main`), together with exact subcritical matrix-resolvent formulas for mean, second moment, and variance (`eq:haz_mean`).
  - Geometric persistence-probability envelopes and relative tightness (`prop:geo`), renewal-cycle derivation of the preventive intervention cost rate `J(τ)` (`eq:cost`), single-crossing quasi-convexity and hazard-crossing optimality (`prop:repl`), finite-horizon grid optimization (`alg:replacement`), and concrete non-degenerate intended-domain witnesses in both symmetric (`p = 1 / 2, k = 4`) and biased (`p = 3 / 5`, even `k = 4` and odd `k = 5`) regimes discharging the crossing-set nonemptiness hypothesis of `isMinOn_parityInterventionCost_sInf_hazard_crossing`.
  - Moment-matching sensor calibration (`eq:cal`), scale invariance, rolling-window adaptive calibration, Weibull and Inverse-Gaussian moment-matching benchmarks, renewal regret and efficiency gain, stationary AR(1) variance matching, operational risk scores `π_H(s)` and `π_t(H)`, three-tier triage decision rules, cross-phenotype personalization, binary classification operating characteristics, and cohort burden standard error.
- **Empirical tables and figures**: Numerical Monte Carlo simulation tables and clinical telemetry illustrations in Sections 5–6 (`sec:numerical`, `sec:case`) are empirical experiments; all analytical formulas, parametric benchmark characterizations, and operating-characteristic identities underlying those sections are formalized in `Calibration.lean` and `Triage.lean`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

All declarations for this paper reside in `namespace Papers.arxiv_2609_13000` and are re-exported by `Papers/arxiv-2609.13000.lean`:

- `Papers/arxiv-2609.13000/RandomWalk.lean`: Two-sided barrier `twoSidedBarrier`, `rawExitTime`, `parityCorrectedTime` (`eq:Tk`), `rawExitSurv`, `paritySurv`, degenerate `k = 1` collapse, `SignedState`, `signedTransientMatrix`, Perron–Frobenius subcriticality, and conditional RUL survival, mean, and second-moment resolvent identities (`eq:RUL`).
- `Papers/arxiv-2609.13000/ParitySkeletonBase.lean`: Conditional sign weights `evenWeight`, `oddWeight` (`eq:even_prob`, `eq:odd_prob`), parity-skeleton transition matrices `evenSkeletonSubmatrix`, `evenSkeletonMatrix`, `oddSkeletonSubmatrix`, `oddSkeletonMatrix`, conditional sign distribution, and exact survival equivalence (`eq:surv_even`, `eq:surv_odd`).
- `Papers/arxiv-2609.13000/ParitySkeleton.lean`: Appendix A adjacent-row likelihood-ratio identities (`app:lr`, `eq:lr`), order-`2` total nonnegativity (`Matrix.IsTotallyNonnegOfOrder 2`) and Kijima uniform monotonicity (`prop:kijima`), discrete IFR (`prop:IFR`), log-concavity and NBU (`cor:main`), and subcritical resolvent formulas for mean, second moment, and variance (`eq:haz_mean`).
- `Papers/arxiv-2609.13000/Decisions.lean`: PMF, conditional-hazard, and product-form survival identities, strict positivity of `paritySurv`, geometric persistence envelopes (`prop:geo`), renewal-reward derivation of `parityInterventionCost` (`eq:cost`), single-crossing quasi-convexity and hazard-crossing optimality (`prop:repl`), finite-horizon optimizer `optimalHorizonAge` (`alg:replacement`), and concrete symmetric (`p = 1 / 2, k = 4`) and biased (`p = 3 / 5`, even `k = 4` and odd `k = 5`) intended-domain witnesses.
- `Papers/arxiv-2609.13000/Calibration.lean`: Moment-matching calibration (`calibratedStep`, `calibratedProb`, `calibratedBuffer`, `eq:cal`), rolling-window estimators, Weibull and Inverse-Gaussian moment-matching benchmarks, reactive cost rate, regret, efficiency gain, and stationary AR(1) variance matching.
- `Papers/arxiv-2609.13000/Triage.lean`: Conditional persistence risk score `triageRiskScore` and rolling risk score `rollingTriageRiskScore`, RUL intensity `rulIntensity`, three-tier `triageDecision`, cross-phenotype personalization, binary classification metrics (sensitivity, specificity, PPV, NPV, FPR, FNR, FDR, FOR), and cohort burden standard error.

Reusable paper-independent background modules added to `PaperLib`:

- `PaperLib/Analysis/TotalPositivity/KijimaMonotonicity.lean`: Order-`2` total nonnegativity characterizations (`Matrix.isTotallyNonnegOfOrder_two_iff`, `Matrix.isTotallyNonnegOfOrder_two_of_tridiagonal`) built on `Matrix.IsTotallyNonnegOfOrder 2`, Kijima upper-tail difference matrix (`Matrix.kijimaMatrix`), Kijima uniform monotonicity (`Matrix.IsUniformlyMonotone`), and Karlin–Keilson–Kijima discrete log-concavity of absorbing Markov chain survival (`Matrix.absorbingSurvival_logConcave_of_isUniformlyMonotone`).
- `PaperLib/Statistics/Survival/DiscreteAging.lean`: Discrete survival PMF, conditional hazard, survival ratio, `IsDiscreteIFR`, `IsDiscreteNBU`, log-concavity → IFR → NBU implications, geometric persistence envelopes, truncated mean `discreteTruncMean`, and single-crossing quasi-convexity of discrete age-replacement renewal cost `ageReplacementCost`.
