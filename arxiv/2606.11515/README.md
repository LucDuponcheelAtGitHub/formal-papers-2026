# Exponential Adaptive Smoothing and Importance Sampling for Optimization of the Conditional Value-at-Risk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential Adaptive Smoothing and Importance Sampling for Optimization of the Conditional Value-at-Risk"* (`arXiv:2606.11515`, `math.OC`).

All sound definitions, propositions, theorems, corollaries, examples, and remarks in the paper are formalized in `namespace Papers.arxiv_2606_11515` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Two key Section 3.3 block-proximal convergence theorems (`th:blockproxcovfvalues` and `th:blockproxconvergence`) are formally disproved under all standing and local hypotheses of the paper (see [Formalization Notes](#formalization-notes)); two minor source omissions (`th:convergencesubprob` and the adjusted Fermi–Dirac remark `eq:expsmoothedcvarnorm`) are accompanied by formal counterexamples and repaired proofs.

## Source & Attribution

- **Title**: *Exponential Adaptive Smoothing and Importance Sampling for Optimization of the Conditional Value-at-Risk*
- **Author(s)**: Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, Stan Uryasev
- **Copyright**: Copyright © 2026 Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, Stan Uryasev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11515 (`arXiv:2606.11515v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Section 3.3 block-proximal convergence (Theorem 3.2 `th:blockproxcovfvalues`, `Sections/2_Algorithm_new.tex:840-850`; Theorem 3.3 `th:blockproxconvergence`, `Sections/2_Algorithm_new.tex:871-880`, `arXiv:2606.11515`)**: Both theorems do not hold as stated under the paper's standing and local hypotheses, because the block-proximal update over a 2-element block $\mathcal{B}_k \subset \{1,2,3\}$ preserves the total probability mass on $\mathcal{B}_k$ and can deterministically stall at a non-optimal interior point $q^0 = (1/3, 1/3, 1/3)$ of the CVaR risk envelope even for smooth affine scenario losses on a compact convex interval (`n = 3`, `d = 1`, `p = (1/3, 1/3, 1/3)`, `α = 1/3`, `X = [0, 1]`, `|B_k| = 2`, constant step size `γ_k = 1`).
   - **Theorem 3.2 (`th:blockproxcovfvalues`)**: Formally disproved under standard Lean axioms by `Papers.arxiv_2606_11515.disproof_blockproxcovfvalues` (and separately for the claimed function-value rate in `Papers.arxiv_2606_11515.disproof_blockproxcovfvalues_rate` and the claimed convergence limit $\varphi(q^k) \to \varphi(q^\star)$ in `Papers.arxiv_2606_11515.disproof_blockproxcovfvalues_limit`). Even when the dual objective $\varphi$ is linear and smooth, the claimed deterministic rate bound fails (`Papers.arxiv_2606_11515.smooth_linear_block_prox_rate_fails`).
   - **Theorem 3.3 (`th:blockproxconvergence`)**: Formally disproved by `Papers.arxiv_2606_11515.disproof_blockproxconvergence` (the iterates stall deterministically at $q^k = q^0 = (1/3, 1/3, 1/3)$ while the unique dual minimizer is $q^\star = (1/2, 1/2, 0)$ with $\|q^k - q^\star\|_1 = 2/3$ almost surely). Moreover, the one-step Bregman Fejér descent inequality used in the proof (`Sections/2_Algorithm_new.tex:904`) fails even for a linear smooth dual objective (`Papers.arxiv_2606_11515.smooth_linear_block_prox_fejer_fails`).
   - **Standing-hypothesis non-vacuity and downstream impact**: Verified by `Papers.arxiv_2606_11515.refuted_block_prox_standing_hypotheses_nonvacuous`, which proves that all standing and local hypotheses of Theorem 3.2 and Theorem 3.3 hold simultaneously on a genuine i.i.d. random-block probability space (`ℕ → Fin 3` with product uniform measure on 2-element blocks). No subsequent theoretical proposition, theorem, or corollary in `arXiv:2606.11515` depends on either theorem; every sound theoretical result in the paper is formalized.
2. **Nonincreasing step sizes in subproblem convergence (Theorem 3.1 `th:convergencesubprob`, `Sections/2_Algorithm_new.tex:758-781`, `arXiv:2606.11515`)**: The theorem statement does not explicitly list that the step-size sequence $\{\beta_j\}_{j=0}^{T-1}$ is nonincreasing, although its proof (`Sections/2_Algorithm_new.tex:819`) explicitly invokes "using nonincreasing $\beta_j$ to telescope with $\beta_{T-1}$". When monotonicity is omitted, the stated ergodic bound fails for increasing step sizes (`T = 2`, `β_0 = 1/10`, `β_1 = 1/2`), as formalized in `Papers.arxiv_2606_11515.convergencesubprob_false_without_antitone`. Adding `Antitone β` restores the theorem in full (`Papers.arxiv_2606_11515.subproblem_convergence`).
3. **Sign of the additive adjustment in Remark "Adjusted exponentially smoothed CVaR" (`Sections/2_Algorithm_new.tex:252-269`, `arXiv:2606.11515`)**: Defining $\hat{\psi}(q) = \psi(q) + \sum_{i=1}^n \frac{p_i}{1-\alpha}\ln\frac{p_i}{1-\alpha}$ doubles the constant $C_\alpha^{\gamma,p}$ rather than cancelling it, as witnessed on `n = 2`, `p = (1/2, 1/2)`, `α = 1/3`, `γ = 1`, `X = 0` by `Papers.arxiv_2606_11515.adjustedFermiDiracEntropy_plus_sign_counterexample`. Subtracting $\sum_{i=1}^n \frac{p_i}{1-\alpha}\ln\frac{p_i}{1-\alpha}$ cancels $C_\alpha^{\gamma,p}$ and yields `eq:expsmoothedcvarnorm` (`Papers.arxiv_2606_11515.expSmoothedAdjusted_eq`).
4. **Numerical experiments (`Sections/4_NumericalExperiments.tex`, Section 5)**: Empirical solver plots (`fig:stoch_const`, `fig:block`) report numerical benchmarks; the underlying convex optimization models (regularized CVaR-SVM `eq:cvar_svm_primal` and minimum-CVaR portfolio optimization `eq:min_cvar_port_primal`) are formalized in `PracticalStability.lean`.

## Modules

- `Papers/arxiv_2606_11515.lean`: top-level export module.
- `Papers/arxiv_2606_11515/Defs.lean`: core definitions and API (`IsPaperLegendre`, `bregmanDivEReal`, `bregmanDivSep`, `cvarBox`, `cvarEnvelope`, `cvarEnvelopeInt`, `cvarBlockSlice`, `fermiDirac*`, `bregmanCVaR`, `dualObjective`, `qUpdateMap`, `qBlockUpdateMap`, `blockSubproblemObj`, `blockBregmanCVaR`, `projectedGradientMap`, `proxStationarityMap`, linear convergence rates).
- `Papers/arxiv_2606_11515/BregmanProximal.lean`: Sections 2.1–2.2 and Appendix A (`thm:BregmanConvergence`, `cor:geomsteps`, `rem:natural-psi-simplex`, separable/Euclidean Bregman divergences, Fejér monotonicity, and simplex redistribution geometry).
- `Papers/arxiv_2606_11515/FermiDiracEpiCVaR.lean`: Section 2.3 (Fermi–Dirac entropy is Legendre, `lem:gen-pinsker`, `ex:ExpSmoothCVaR`, adjusted smoothed CVaR and sign counterexample, `prop:Bregman epi-regularized CVaR`, `cor:optimal_t`).
- `Papers/arxiv_2606_11515/BlockProximal.lean`: Section 2.4 and `alg:block_prox_update` (`dualObjective` convexity, `lem:Prox`, `cor:BlockBregmanStep`, `ProxUpdate` logit equivalence).
- `Papers/arxiv_2606_11515/OptimalityConditions.lean`: Section 2.5, `rem:PD_block_sampling`, and Section 5.2.1 (`thm:OptimalityConditions`, `cor:BlockOpt`, `rem:SizeofBlock`, quadratic-prox boundary collapse vs. Fermi–Dirac interior preservation).
- `Papers/arxiv_2606_11515/SubproblemConvergence.lean`: Section 3.2 and Appendix B (`th:convergencesubprob`, counterexample without `Antitone β`, CVaR subgradient constructions).
- `Papers/arxiv_2606_11515/PracticalStability.lean`: Section 4 and Section 5.1–5.2 (`prop:PG_stability_change_measure`, `rem:PG_stability_l2`, Solodov–Svaiter surrogate bound, `rem:prox_stationarity`, unbiased stochastic gradient estimators, CVaR-SVM and portfolio model convexity).
- `Papers/arxiv_2606_11515/RefutedConvergence.lean`: Section 3.3 formal disproofs (`th:blockproxcovfvalues`, `th:blockproxconvergence`), standing-hypothesis non-vacuity witness, and smooth linear-dual counterexamples.

## Statement Map

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2606_11515.*`) |
| --- | --- | --- |
| Def. (Legendre function) | `Sections/2_Algorithm_new.tex:16-24` | `IsPaperLegendre`, `isPaperLegendre_isLegendre` |
| Thm. `thm:BregmanConvergence` + App. A | `Sections/2_Algorithm_new.tex:69-78`, `main.tex:885-949` | `bregmanConvergence`, `bregmanConvergence_of_legendreProx`, `bregmanConvergence_nonvacuous` |
| Def. (Linear convergence rates) | `Sections/2_Algorithm_new.tex:84-91` | `ConvergesQLinearly`, `ConvergesRLinearly` |
| Cor. `cor:geomsteps` | `Sections/2_Algorithm_new.tex:93-96` | `bregmanConvergence_geomSteps`, `convergesRLinearly_of_geom_steps` |
| Property 3 (Iterate convergence) | `Sections/2_Algorithm_new.tex:115-118` | `bregman_prox_iterates_tendsto_of_strongConvex` |
| Rem. `rem:natural-psi-simplex` | `Sections/2_Algorithm_new.tex:119-130` | `simplex_mass_redistribution_l1_and_l2` |
| Ex. `ex:ExpSmoothCVaR` & `lem:gen-pinsker` | `Sections/2_Algorithm_new.tex:161-250` | `isPaperLegendre_fermiDiracEReal`, `fermiDiracEReal_isLegendre`, `generalized_pinsker_chain`, `expSmoothedCVaR_eq_sInf` |
| Rem. Adjusted exponentially smoothed CVaR | `Sections/2_Algorithm_new.tex:252-269` | `expSmoothedAdjusted_eq`, `adjustedFermiDiracEntropy_plus_sign_counterexample` |
| Prop. `prop:Bregman epi-regularized CVaR` & Cor. `cor:optimal_t` | `Sections/2_Algorithm_new.tex:300-353` | `bregmanCVaR_optimality`, `bregmanCVaR_eq_sSup`, `isMinOn_bregmanCVaRObj_iff` |
| Prop. `lem:Prox` | `Sections/2_Algorithm_new.tex:391-409` | `bregmanStep_cvar_minimax_saddle`, `lem_prox_cvar`, `lem_prox_cvar_nonvacuous`, `exists_isMinOn_bregmanCVaR_of_compact` |
| Cor. `cor:BlockBregmanStep` & `alg:block_prox_update` | `Sections/2_Algorithm_new.tex:488-514`, `main.tex:1107` | `blockBregmanCVaR_optimality`, `cor_blockBregmanStep`, `proxUpdate_logit_equiv` |
| Prop. `thm:OptimalityConditions` | `Sections/2_Algorithm_new.tex:561-573` | `optimalityConditions_differentiable`, `optimalityConditions_convex` |
| Cor. `cor:BlockOpt` | `Sections/2_Algorithm_new.tex:580-591` | `blockOptimalityConditions_differentiable`, `blockOptimalityConditions_convex` |
| Rem. `rem:SizeofBlock` | `Sections/2_Algorithm_new.tex:597-602` | `block_size_one_trivial` |
| Rem. `rem:PD_block_sampling` & Sec. 5.2.1 BPD | `Sections/2_Algorithm_new.tex:668-677`, `Sections/4_NumericalExperiments.tex:310` | `quadratic_prox_hits_boundary_witness` |
| Thm. `th:convergencesubprob` | `Sections/2_Algorithm_new.tex:758-781` | `subproblem_convergence`, `convergencesubprob_false_without_antitone` |
| Thm. `th:blockproxcovfvalues` (Refuted) | `Sections/2_Algorithm_new.tex:840-850` | `disproof_blockproxcovfvalues`, `disproof_blockproxcovfvalues_rate`, `disproof_blockproxcovfvalues_limit`, `smooth_linear_block_prox_rate_fails` |
| Thm. `th:blockproxconvergence` (Refuted) | `Sections/2_Algorithm_new.tex:871-880` | `disproof_blockproxconvergence`, `smooth_linear_block_prox_fejer_fails`, `refuted_block_prox_standing_hypotheses_nonvacuous` |
| Prop. `prop:PG_stability_change_measure` & Rem. `rem:PG_stability_l2` | `Sections/2_Algorithm_new.tex:1038-1124` | `projectedGradientMap_stability_bregman`, `projectedGradientMap_stability_l2`, `solodovSvaiter_surrogate_projectedGradient_le` |
| Rem. `rem:prox_stationarity` | `Sections/2_Algorithm_new.tex:1231-1261` | `proxStationarityMap_zero_tfae`, `proxStationarityMap_eq_zero_iff_normalCone`, `proxStationarityMap_zero_iff_isMinOn_convex` |
| Sec. 4.2 & Sec. 5.1–5.2 Stochastic estimators & models | `Sections/2_Algorithm_new.tex:1263-1362`, `Sections/4_NumericalExperiments.tex:16-348` | `integral_miniBatchGradEstimator_eq`, `integral_importanceGradEstimator_eq`, `convexOn_cvarSVMObj`, `convexOn_minCVaRPortfolioObj` |
| App. B CVaR subgradients | `main.tex:950-1105` | `cvar_subgradient_mem`, `cvar_minibatch_subgradient_mem` |
