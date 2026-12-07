# Formalization of `arXiv:2606.25567v1` (Kanzow & Krüger, 2026)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Christian Kanzow and Jannis Krüger**, *"Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Łojasiewicz constraint qualification for Constrained Composite Optimization"* (`arXiv:2606.25567v1`, submitted 2026-06-24; source file `SALM_PLCQ.tex`).

## Formalization Notes

Source: Christian Kanzow and Jannis Krüger, *"Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Łojasiewicz constraint qualification for Constrained Composite Optimization"*, `arXiv:2606.25567v1` (`SALM_PLCQ.tex`).

- **Punctured Neighborhood Radius in Lemma 4.1(a)**: In the proof of Lemma 4.1(a) (`SALM_PLCQ.tex`, Eq. (4.3)), the punctured interval where the counterexample objective $\varphi$ equals $1$ around $1/n$ is written with half-width $\frac{1}{n+1}$; for $n \ge 2$, the point $\frac{1}{n+1}$ itself lies inside $\left(\frac{1}{n} - \frac{1}{n+1}, \frac{1}{n} + \frac{1}{n+1}\right) \setminus \left\{\frac{1}{n}\right\}$ with $\varphi\!\left(\frac{1}{n+1}\right) = 0$. The sharp isolation radius around $\frac{1}{n}$ is $\frac{1}{n(n+1)}$, which is proved in `NonLipschitzCounterexample.lean` to establish Lemma 4.1(a) (`counterexPhi_frechetSubdiff_eq_univ` and `counterexPhi_limitingSubdiff_eq_univ`) unconditionally.

## Source & Attribution

- **Title**: *Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Łojasiewicz constraint qualification for Constrained Composite Optimization*
- **Author(s)**: Christian Kanzow, Jannis Krüger
- **Copyright**: Copyright © 2026 Christian Kanzow, Jannis Krüger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25567 (`arXiv:2606.25567v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable theoretical definition, assumption, lemma, proposition, theorem, corollary, and example in Sections 1–4, Section 5.2, and Appendix A of `arXiv:2606.25567v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or unproved external pillars. All paper-specific declarations are namespaced under `Papers.arxiv_2606_25567` and exported through `Papers/arxiv_2606_25567.lean`.

### Outside Formal Scope

- **Section 5.1 & Numerical Experiments (`portfolio_MCP.csv`, `portfolio_Lp12.csv`, Tables 1–3, Figures 3–4)**: The empirical solver benchmarks on the 30 randomly generated $n = 200$ Frangioni–Gentile Markowitz portfolio instances comparing Python implementations of SALM (`copt` proximal gradient and `PANOC+` inner solvers) against `Gurobi` MIQP runs are numerical experiments and are not formalized.
- **Cited Literature Equivalences in Prose**: Background equivalences cited in the prose of Section 3 from Andreani et al. (2025) (equivalence of PŁCQ, the Error Bound constraint qualification, and Relaxed Quasi-Normality when constraint gradients are locally Lipschitz) are external results not stated as formal theorems in the preprint; both `HasPLCQ` and `HasErrorBoundCQ` are defined formally, and the paper's dual boundedness and convergence theorems are proved directly under `HasPLCQ`.

## Module Overview & Source Correspondence

| Preprint Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2606_25567.*`) |
|:--- |:--- |:--- |
| **Sec. 1**: Problem `(1.1)` & Assumption 1.1 | `Background.lean` | `CompositeProgram`, `CompositeProgram.IsRegular`, `CompositeProgram.IsFeasible`, `CompositeProgram.feasibleSet`, `CompositeProgram.activeSet`, `posPart`, `vecMin` |
| **Sec. 2**: Extended-real domain, properness, $\varphi$-attentive convergence, Fréchet & limiting subdifferentials, $\varepsilon$-stationarity | `Background.lean` | `effectiveDom`, `IsProper`, `TendstoAttentive`, `mem_innerFrechetSubdiff_iff_liminf`, `innerFrechetSubdiff_subset_innerLimitingSubdiff`, `IsEpsStationary`, `IsEpsStationaryReal` |
| **Sec. 2, Lemma 2.2**: Generalized Fermat rule | `Background.lean` | `fermat_rule_frechet`, `fermat_rule_limiting`, `fermat_rule` |
| **Sec. 2, Theorem 2.4**: Graph robustness of limiting subdifferential | `Background.lean` | `innerLimitingSubdiff_eq_limsup_attentive` |
| **Sec. 2, Theorem 2.5(a)–(b)**: Smooth sum rules | `Background.lean` | `innerFrechetSubdiff_add_coe`, `innerLimitingSubdiff_add_coe`, `innerLimitingSubdiff_add_coe_of_contDiffAt` |
| **Sec. 2, Proposition 2.6**: Subdifferential boundedness under local Lipschitzness | `Background.lean` | `norm_le_of_mem_innerLimitingSubdiff_real`, `norm_le_of_mem_innerLimitingSubdiff` |
| **Sec. 3**: Lagrangian, augmented Lagrangian & Algorithm 3.1 (SALM) | `SALMConvergence.lean` | `CompositeProgram.lagrangian`, `CompositeProgram.augLagrangian`, `CompositeProgram.innerLimitingSubdiff_lagrangian_eq`, `CompositeProgram.innerLimitingSubdiff_augLagrangian_eq`, `CompositeProgram.IsSALMSequence` |
| **Sec. 3, Lemma 3.2**: Primal–dual subdifferential equivalence | `SALMConvergence.lean` | `CompositeProgram.lagrangeEquivalence` |
| **Sec. 3, Definition 3.3 & Theorem 3.4**: Composite M-stationarity & SALM convergence | `SALMConvergence.lean` | `CompositeProgram.IsMStationary`, `CompositeProgram.isMStationary_iff_zero_mem_lagrangian`, `CompositeProgram.mStationary_of_tendsto_salm`, `CompositeProgram.mStationary_of_mapClusterPt_salm` |
| **Sec. 3, Definitions 3.5–3.6**: Infeasibility measure $\Phi$, PŁCQ & Error Bound CQ | `PLCQConvergence.lean` | `CompositeProgram.infeasMeasure`, `CompositeProgram.contDiff_and_hasGradientAt_infeasMeasure`, `CompositeProgram.HasPLCQ`, `CompositeProgram.HasErrorBoundCQ` |
| **Sec. 3, Theorem 3.7**: Boundedness of SALM multipliers under PŁCQ | `PLCQConvergence.lean` | `CompositeProgram.dual_bdd_of_plcq`, `CompositeProgram.dual_bdd_of_isRegular_plcq` |
| **Sec. 3, Definition 3.8 & Corollary 3.9**: CAM-stationarity of SALM limits under PŁCQ | `PLCQConvergence.lean` | `CompositeProgram.IsCAMStationary`, `CompositeProgram.camStationary_of_plcq_salm` |
| **Appendix A, Theorem A.1**: CAM-stationarity as necessary condition for local minima | `PLCQConvergence.lean` | `CompositeProgram.camStationary_of_isLocalMinOn` |
| **Sec. 4**: Counting term & $\ell_0$-pseudonorm properties | `NonLipschitzCounterexample.lean` | `l0Pseudonorm`, `not_norm_l0Pseudonorm`, `not_continuousAt_l0Pseudonorm_zero`, `not_locallyLipschitzAt_l0Pseudonorm_zero`, `lowerSemicontinuous_l0Pseudonorm_ereal`, `isProper_l0Pseudonorm_ereal` |
| **Sec. 4.1, Lemma 4.1(a)–(b) & unbounded multipliers**: 1D non-Lipschitz counterexample | `NonLipschitzCounterexample.lean` | `counterexPhi`, `lowerSemicontinuous_counterexPhi_ereal`, `isProper_counterexPhi_ereal`, `counterexPhi_frechetSubdiff_eq_univ`, `counterexPhi_limitingSubdiff_eq_univ`, `counterexProgram`, `counterexProgram_φ_limitingSubdiff_eq_univ`, `counterexProgram_isFeasible_iff`, `counterexProgram_hasPLCQ`, `counterexPrimalSeq`, `counterexRhoSeq`, `counterexMuSeq`, `counterexSALM_isSALMSequence`, `counterexSALM_tendstoAttentive`, `counterexSALM_mu_unbounded` |
| **Sec. 4.2, Properties `(R1)`–`(R3)` & Examples 4.2–4.3**: Separable surrogates, MCP & SCAD | `SurrogateSparsity.lean` | `separableSurrogate`, `IsSparsitySurrogate`, `lipschitzWith_separableSurrogate`, `mcpPenalty`, `mcpPenalty_isSparsitySurrogate`, `contDiffAt_mcpPenalty_of_ne_zero`, `lipschitzWith_mcpPenalty`, `scadPenalty`, `scadPenalty_isSparsitySurrogate`, `contDiffAt_scadPenalty_of_ne_zero`, `lipschitzWith_scadPenalty` |
| **Sec. 5.2**: MCP sparse Markowitz portfolio model & concrete witness | `SparsePortfolio.lean` | `sparsePortfolioProgram`, `sparsePortfolioProgram_isRegular`, `sparsePortfolioProgram_isFeasible_iff`, `portfolioWitnessProgram`, `portfolioWitnessX`, `portfolioWitnessMuDual`, `portfolioWitnessProgram_isRegular`, `portfolioWitnessX_isFeasible`, `portfolioWitnessX_isLocalMinOn`, `portfolioWitnessProgram_hasPLCQ`, `portfolioWitnessX_isMStationary`, `portfolioWitnessSALM_isSALMSequence`, `portfolioWitnessX_isCAMStationary` |
