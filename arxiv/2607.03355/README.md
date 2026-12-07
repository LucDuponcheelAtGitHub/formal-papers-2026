# Amortized Low-Rank Approximation for Hyperparameter Marginalization in PDE-Governed Bayesian Inverse Problems (`arXiv:2607.03355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Amortized low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse problems*
- **Author(s)**: Sonia Reilly, Georg Stadler
- **Copyright**: Copyright © 2026 Sonia Reilly, Georg Stadler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03355 (`arXiv:2607.03355v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, spectral error bounds, reference-prior domination conditions, complexity comparisons, discretized PDE forward-operator properties, and linear quantity-of-interest (QoI) marginal distributions from `arXiv:2607.03355v1` are formalized inside `namespace Papers.arxiv_2607_03355` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture hypotheses.

In Section 5 (`sec:adv_diff`), the empirical `hIPPYlib`/`FEniCS` software experiments (2D/3D unstructured finite-element meshes, precomputed Navier–Stokes velocity fields, Nelder–Mead optimization traces, and laptop wall-clock timings in Tables 2–3 and Figures 1–6) are numerical benchmarks. Their mathematical content is formalized via the general implicit backward-Euler finite-element advection–diffusion forward operator (with skew-symmetric or Galerkin-least-squares-stabilized non-symmetric advection), exact linear QoI pushforwards to `ProbabilityTheory.gaussianReal` and Gaussian-mixture quadrature, a concrete 3-node P1 finite-element + continuous 3D uniform-hyperprior witness verifying joint satisfiability on the paper's hyperprior intervals, and a counterexample demonstrating sharpness of the weakest-prior Loewner condition.

## Module Mapping (`arXiv:2607.03355v1`)

| Module | Paper sections | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_03355/WeightedBayesian.lean` | Sections 1.1, 2.1, 2.2, 2.4, 3, 3.1, 3.2 | Hierarchical forward model on separable Hilbert spaces, Markov-kernel Bayes disintegration and parameter marginalization, mass-weighted inner product $\langle \cdot, \cdot \rangle_M$, weighted adjoints $F^\sharp = M^{-1} F^\top$ and $V^\diamond = V^\top M$, Cholesky GEVP reduction, discretized linear-Gaussian posterior precision and mean, unique MAP minimality, exact Lebesgue Gaussian marginalization (`eq:pi(theta|y)`), truncation errors $e_1, e_2$, and factored prior/noise precisions (`eq:pr_def`, `eq:Qpost-alt`). |
| `Papers/arxiv_2607_03355/PriorPreconditioned.lean` | Section 3.3 | Canonical descending orthonormal eigendecompositions, rectangular rank-$r$ spectral splits (`eq:pr_precon_approx`), prior-preconditioned approximate posterior precision (`eq:pr_precon_approx_prec`), Sherman–Morrison–Woodbury inverse (`eq:pr_precon_approx_cov`), exact and truncated log-determinant ratios (`eq:pr_precon_det_ratio`, `eq:pr_precon_det_ratio_approx`), tail bound on $e_1$ (`eq:pr_precon_det_ratio_error`), Rayleigh-quotient maximum and CG-free $e_2$ bound (`eq:pr_precon_CG_error`), observation-rank exactness ($q \le r$), and Weyl/Loewner/congruence comparison lemmas. |
| `Papers/arxiv_2607_03355/AmortizedPreconditioning.lean` | Sections 4.1, 4.2, 4.3 | Weakest-prior transfer matrix $B = (R^\sharp)^{-1} \hat{R}^\sharp = (\hat{R} R^{-1})^\top$, equivalence of $\hat{R}^\top \hat{R} \preceq R^\top R$ (`eq:R-cond`) with $B^\top B \preceq I$, rank-$r$ re-orthogonalization, Weyl eigenvalue sandwich and main weakest-prior $e_1$ error bounds (`thm:weakest_precon`, `eq:wk_precon_error`) pointwise and on `π_hyp.support`, discretized Matérn GRF Loewner monotonicity (`lem:matern`), unpreconditioned equivalence ($\hat{Q}_{\mathrm{pr}} = I$) and $\delta^2 = \lambda_{\min}(Q_{\mathrm{pr}})$ calibration, and arithmetic operation-count amortization (`tab:complexity`). |
| `Papers/arxiv_2607_03355/AdvectionDiffusionQoI.lean` | Sections 2.4, 3.1, 4.1, 5 | Single-vector Cholesky GEVP reduction, exact cancellation in $-\log \pi(\theta \mid y)$ yielding $e_1 + e_2$, implicit backward-Euler finite-element advection–diffusion coercivity, nonsingularity, recurrence, and $\theta$-independent sensor forward matrix (`eq:adv-diff`), linear QoI `gaussianReal` pushforwards and Gaussian-mixture quadrature (`sec:QoI`), concrete 3-node P1 FE + continuous 3D uniform-hyperprior witness, and sharpness counterexample when $\hat{R}^\top \hat{R} \preceq R^\top R$ is omitted. |
| `Papers/arxiv_2607_03355.lean` | All | Public umbrella module re-exporting all four formalization modules. |
| `## Formalization Notes` | All | Source discrepancies (`None.`). |
