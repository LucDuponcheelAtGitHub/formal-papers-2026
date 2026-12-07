# Wasserstein Gradient Flows and Forward-Only Diffusion Are Not Enough for Multimodal Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel McBride, Pratik Khandagale, Cristina Garcia-Cardona, and Yen Ting
Lin, *"Wasserstein Gradient Flows and Forward-Only Diffusion Are Not Enough for Multimodal
Sampling"*, `arXiv:2610.02081v1` (2026).

All definitions, theorems, and proofs are formalized inside `namespace Papers.arxiv_2610_02081`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero custom axioms.

## Module Map

- [`Papers/arxiv_2610_02081.lean`](Papers/arxiv_2610_02081/): root export module for
  `Papers.arxiv_2610_02081`.
- [`VariationalWGF.lean`](Papers/arxiv_2610_02081/VariationalWGF.lean): normalization invariance of score fields,
  continuity-equation energy dissipation, $L^2(\rho)$ Cauchy--Schwarz steepest descent, time
  reparametrization invariance, and first variations of the KL and Rényi $\alpha$-divergences
  (Section 1.1, Appendix A).
- [`FokkerPlanckSpectral.lean`](Papers/arxiv_2610_02081/FokkerPlanckSpectral.lean): Fokker--Planck operator
  $\mathcal{L}^\dagger$, backward generator $\mathcal{L}$, weighted $L^2(\nu^{-1})$ symmetry,
  marginal-density equivalence between KL-WGF and overdamped Langevin FODP, path-law distinction
  via Ornstein--Uhlenbeck mean-squared displacement, and spectral eigenexpansion decay
  (Sections 2.1--2.2).
- [`DiscretizedFPO.lean`](Papers/arxiv_2610_02081/DiscretizedFPO.lean): upwind finite-volume discretization of
  $\mathcal{L}^\dagger$ on $[-L, L]$, Péclet positivity condition $|v_j|\Delta < 2$, mass
  conservation, detailed balance, $L^2(\pi_0^{-1})$ symmetrization, real nonpositive spectrum,
  and discrete spectral mixing time (Sections 2.2 & 3.2, Appendix C).
- [`MeanFirstPassageTime.lean`](Papers/arxiv_2610_02081/MeanFirstPassageTime.lean): first hitting times, two-state Markov
  State Modeling mixing time $T_{\mathrm{mix}} = (T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})^{-1}$,
  1D backward Kolmogorov boundary-value problem, absorbing and reflecting one-sided limits,
  closed-form $\mathrm{erfc}$ MFPT formulas, and exponential barrier lower bounds for bimodal
  Gaussian mixtures (Section 2.3, Appendix B).
- [`MultimodalMixture.lean`](Papers/arxiv_2610_02081/MultimodalMixture.lean): $D$-dimensional isotropic Gaussians and
  bimodal Gaussian mixtures, `Fin 1` coordinate bridges, separation-axis Fokker--Planck
  decoupling, and exponential Poincaré constant lower bounds in all dimensions $D \ge 1$
  (Section 2, Sections 3.1--3.2, Appendix D).
- [`EmpiricalMetricsAndSVGD.lean`](Papers/arxiv_2610_02081/EmpiricalMetricsAndSVGD.lean): empirical mean log-probability,
  left-mode fraction, squared empirical Wasserstein-2 distance, mode-mismatch transport bounds,
  RBF-kernel SVGD stabilization, watershed basin trapping, and concrete benchmarks for
  $D \in \{1, 10\}$, $\sigma^2 = 0.012$, $w_1/w_2 = 1/10$ (Sections 3.1--3.2, Section 4,
  Appendices C--D).
- [`AnnealedBimodalBarrier.lean`](Papers/arxiv_2610_02081/AnnealedBimodalBarrier.lean): 1D annealed bimodal Gaussian
  mixtures along log-linear schedules, saddle-barrier bounds, exponential MFPT and Poincaré lower
  bounds for $\beta \in (\sigma^2/(1+\sigma^2), 1]$, and quadratic $d^2$ scaling across
  annealing stages (Section 3.3).
- [`LogLinearAnnealing.lean`](Papers/arxiv_2610_02081/LogLinearAnnealing.lean): $D$-dimensional log-linear annealing
  schedule $\nu_k \propto \rho_0^{1 - k/N_a} \nu^{k/N_a}$, partition-function contraction,
  WGF/FODP stage equilibration-time equivalence, and Fokker--Planck Cauchy--Schwarz
  barrier-transport lower bounds (Section 3.3).
- [`ExtendedSimulationTime.lean`](Papers/arxiv_2610_02081/ExtendedSimulationTime.lean): monotonicity and $T \to \infty$
  asymptotics of eigenexpansion truncation error and logarithmic lower bounds on extended
  simulation horizons $T$ for FODP (Appendix E).

## Scope & Formalization Notes

- Every analytical identity, operator symmetry, boundary-value formula, spectral bound, MFPT
  scaling bound, annealing transport bound, and concrete parameter benchmark in `arXiv:2610.02081v1`
  is proved under standard Lean axioms.
- Empirical Monte Carlo / neural-network simulation plots (Figures 1--5) are represented through
  their exact mathematical definitions, evaluation metrics, deterministic ODE stabilization
  theorems, and concrete benchmark parameter certificates.

## Formalization Notes

Paper: Daniel McBride, Pratik Khandagale, Cristina Garcia-Cardona, Yen Ting Lin, *"Wasserstein
Gradient Flows and Forward-Only Diffusion Are Not Enough for Multimodal Sampling"*,
`arXiv:2610.02081v1` (2026).

None.

## Source & Attribution

- **Title**: *Wasserstein Gradient Flows and Forward-Only Diffusion Are Not Enough for Multimodal Sampling*
- **Author(s)**: Daniel McBride, Pratik Khandagale, Cristina Garcia-Cardona, Yen Ting Lin
- **Copyright**: Copyright © 2026 Daniel McBride, Pratik Khandagale, Cristina Garcia-Cardona, Yen Ting Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02081 (`arXiv:2610.02081v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
