# Markov Chain Convergence in Kernel-Induced Geometry (`arXiv:2610.13916v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Markov Chain Convergence in Kernel-Induced Geometry*
- **Author(s)**: Oleksii Kachaiev, Luc Brogat-Motte, Silvia Villa, Lorenzo Rosasco
- **Copyright**: Copyright © 2026 Oleksii Kachaiev, Luc Brogat-Motte, Silvia Villa, Lorenzo Rosasco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13916 (`arXiv:2610.13916v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers all mathematical definitions, assumptions, lemmas, propositions,
theorems, corollaries, remarks, and concrete dynamical-system and statistical-learning examples in
`arXiv:2610.13916v1` (`background.tex`, `contraction.tex`, `uniform_relaxation.tex`,
`convergence_rate.tex`, `non_stationary.tex`, `bounded_corollary.tex`, `convergence_as.tex`,
`sufficient_conditions.tex`, `hilbert_scale.tex`, `stats_learning.tex`, `non_linear_ls.tex`,
`learning_guarantees.tex`, `proofs_preliminaries.tex`, `main_proof.tex`,
`non_stationary_proof.tex`, `nogap_corollary_proof.tex`, `error_bounds_proof.tex`,
`sample_rate_proof.tex`, `fourier.tex`, and `expanding_map.tex`; `introduction.tex` and
`conclusion.tex` are expository prose).

## Module Map

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Probability/Martingale/PinelisBernstein/CoshIncrement.lean`: hyperbolic-cosine
  martingale increment and Taylor moment bounds in real Hilbert spaces.
- `PaperLib/Probability/Martingale/PinelisBernstein/Concentration.lean`: Pinelis (1994) and
  Tarrès–Yao (2014) exponential supermartingale concentration and localized Hilbert-space
  Pinelis–Bernstein inequality (`thm:pinelis-bernstein`).
- `PaperLib/Probability/MarkovChain/SpectralGapBernstein/MarkovL2.lean`: general-state
  $L^2(\pi)$ and Bochner $L^2(\pi; H)$ Markov operators, spectral radius, and spectral-gap
  transfer (`prop:gap-transfer-on-bochner`).
- `PaperLib/Probability/MarkovChain/SpectralGapBernstein/BlockMGF.lean`: spectral-gap block
  moment generating function bounds for Markov chain trajectories.
- `PaperLib/Probability/MarkovChain/SpectralGapBernstein/JiangBernstein.lean`: stationary and
  non-stationary scalar Markov Bernstein inequalities (`thm:jiang-bernstein-stationary`,
  `thm:jiang-bernstein-nonstationary`).

### Paper Modules (`Papers/arxiv_2610_13916/`)

- `Papers/arxiv_2610_13916.lean`: top-level export importing all paper modules.
- `Papers/arxiv_2610_13916/IntegralProbabilityMetric.lean`: integral probability metrics, TV and
  $W_1$ representations, IPM comparison and uniform relaxation (`prop:ipm-comparison-relaxation`),
  Banach dual contraction, feature maps, mean embeddings, and uniform geometric MMD relaxation
  (`prop:mmd-affine-transformation`, `ass:uniform-mmd-ergodicity`).
- `Papers/arxiv_2610_13916/SufficientConditions.lean`: TV and $W_1$/Dobrushin comparison criteria,
  synchronous coupling for iterated random functions, deterministic contraction map on $[0, 1]$,
  and Cantor autoregressive dynamical system separating MMD relaxation from TV convergence.
- `Papers/arxiv_2610_13916/PoissonMartingale.lean`: Bochner Poisson equation solution
  (`prop:poisson-admits-solution`), martingale-difference decomposition, and predictable quadratic
  variation bounds.
- `Papers/arxiv_2610_13916/OccupationConvergence.lean`: stationary and non-stationary empirical
  occupation measure MMD concentration (`thm:mmd-occupation-measure-whp`,
  `thm:mmd-occupation-measure-whp-nonstationary`), gap-free bound (`cor:no-gap`),
  Kipnis–Varadhan eigenfunction variance limit, almost-sure MMD convergence, and weak convergence
  under characteristic kernels (`cor:mmd-occupation-weak-as`).
- `Papers/arxiv_2610_13916/HilbertScaleOperators.lean`: centered feature/integral operators,
  trace identity, Hilbert-scale power spaces $\mathcal{E}_\alpha$ and dual spaces
  $\mathcal{E}_{-\alpha}$.
- `Papers/arxiv_2610_13916/HilbertScaleContraction.lean`: pointwise Hilbert-scale realizations,
  Hilbert-scale contraction (`ass:hilbert-scale-gap`), uniform $\mathrm{MMD}_\alpha$ relaxation
  (`prop:mmd-alpha-bound`), and commuting Markov–feature contraction (`cor:commuting-hilbert-scale`).
- `Papers/arxiv_2610_13916/TorusFourierKernel.lean`: torus Fourier kernels, weighted Sobolev-type
  reproducing kernel Hilbert spaces, and Fourier Hilbert-scale norms.
- `Papers/arxiv_2610_13916/TorusLinearContraction.lean`: general torus linear-noise Markov
  kernels, exact Fourier mode action, $L^2_0(\pi)$ spectral radius, and weighted Fourier
  contraction (`lem:fourier-contraction`).
- `Papers/arxiv_2610_13916/TorusExamples.lean`: Fourier Hilbert-scale realizations and
  shift-multiplier contraction on $\mathbb{T}^d$.
- `Papers/arxiv_2610_13916/TorusPerturbedMaps.lean`: noisy irrational rotation on $\mathbb{T}^d$
  (`ex:noisy-irrational-rotation`) and noisy expanding map on $\mathbb{T}$ (`ex:noisy-expanding-map`,
  noise-threshold equivalence).
- `Papers/arxiv_2610_13916/TorusExpandingIterates.lean`: multi-step iterate contraction without
  one-step contraction and Koopman drift–noise factorization (`rem:drift-noise`).
- `Papers/arxiv_2610_13916/DoublingDynamics.lean`: noisy doubling map on $[0, 1)$, wrapped
  Gaussian transition density, Doeblin TV ergodicity, and bounded regression innovations.
- `Papers/arxiv_2610_13916/SobolevKernel.lean`: periodic Sobolev kernel, Kolmogorov RKHS, and real
  trigonometric Hilbert bases on $[0, 1)$.
- `Papers/arxiv_2610_13916/SobolevSpectrum.lean`: covariance operator spectrum
  ($\lambda_j \le 5 j^{-2}$), effective dimension $\Theta(\lambda^{-1/2})$, squared-kernel
  partial-fraction expansion, and source-condition vectors $w_\star, g_\star(r)$.
- `Papers/arxiv_2610_13916/KernelRidgeDeterministic.lean`: trajectory KRR estimator, normal
  equations, stability operator decomposition, and effective-dimension polynomial bounds.
- `Papers/arxiv_2610_13916/LearningStochasticBound.lean`: Markov, feature, and learning
  assumptions (`ass:markov-chain`, `ass:feature-map`, `ass:learning-problem`), preconditioned
  covariance concentration, and martingale residual concentration.
- `Papers/arxiv_2610_13916/LearningErrorBounds.lean`: non-asymptotic $L^2(\pi)$ and excess-risk
  bounds (`prop:krr-error-bound`) and $T^{-3/4}$ correction dominance remark.
- `Papers/arxiv_2610_13916/LearningSampleRate.lean`: minimax-optimal polynomial regularization
  schedule and sample-size rate (`thm:final-sample-rate`).
- `Papers/arxiv_2610_13916/DoublingCovariancePower.lean`: covariance Hilbert-scale contraction
  ($\rho_\alpha = \frac{1}{4}(8/5)^{\alpha/2}$, $\rho_1 = 1/\sqrt{10} > \rho = 1/4$) and KRR
  Markov/feature assumptions for the noisy doubling map.
- `Papers/arxiv_2610_13916/DoublingLearning.lean`: KRR learning-problem assumptions ($B = 5$,
  $b = 2$, $r \in [1/2, 1]$), joint non-vacuity witness, and instantiated KRR error and sample-rate
  theorems (`prop:krr-error-bound`, `thm:final-sample-rate`) for the noisy doubling map.
