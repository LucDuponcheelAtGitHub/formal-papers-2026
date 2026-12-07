# Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima,
*Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems*
(`arXiv:2605.06391`, submitted 2026-05-07).

All definitions, propositions, theorems, and corollaries are formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`Papers/arxiv_2605_06391/`)

* [`Papers/arxiv_2605_06391.lean`](Papers/arxiv_2605_06391/): public umbrella module re-exporting
  the complete formalization.
* [`ScaledGaussianKL.lean`](Papers/arxiv_2605_06391/ScaledGaussianKL.lean): nonnegative measures with finite second
  moments (`MemFiniteMomentPlus 2`), mass normalization (`measureMass`, `normalizeMeasure`),
  scaled Gaussian measures $c\,\mathcal{N}(m, \Sigma)$ (`scaledGaussian`), generalized
  Kullback–Leibler divergence formulas (`klDiv_scaledGaussian`, `toReal_klDiv_scaledGaussian`), and
  Gaussian KL projection inequalities (`klDiv_scaledGaussian_le_klDiv`,
  `klDiv_scaledGaussian_covMatrix_le_klDiv`, Section 2 and Section 4.1 Proposition 2).
* [`UOTGaussian.lean`](Papers/arxiv_2605_06391/UOTGaussian.lean): static unbalanced optimal transport (`uotObjective`),
  scaled couplings (`IsScaledCoupling`), transport lower bound (`gelbrich_le_integral_of_isScaledCoupling`,
  Section 4.1 Proposition 1), deterministic affine Gaussian transport plans
  (`uotOptimalAffineMap`, `uotAffineCoupling`), and Gaussian plan optimality
  (`exists_gaussian_coupling_uotObjective_le`, `uotObjective_uotAffineCoupling_le`,
  Section 3.1 and Section 4.1 Theorem 3).
* [`UOTSeparation.lean`](Papers/arxiv_2605_06391/UOTSeparation.lean): finite-dimensional reduction of Gaussian UOT
  (`uotFiniteDimObjective`, `uotSubproblemObjective`), strict convexity and unique global
  minimizer existence on the positive-definite cone (`strictConvexOn_uotSubproblemObjective`,
  `exists_isMinOn_uotSubproblemObjective`, `unique_isMinOn_uotSubproblemObjective`), closed-form
  optimal mass (`uotOptimalMass`, `isMinOn_uotMassObjective`), and global optimality of Algorithm 1
  (`uotObjective_uotAlgorithmSolution_le`, Section 4.2 Algorithm 1 and Theorem 4).
* [`UDCGaussian.lean`](Papers/arxiv_2605_06391/UDCGaussian.lean): discrete-time linear system propagation
  (`linearSystemStep`, `udcStateTrajectory`), UDC objective (`udcObjective`), joint state-control
  moments (`udcStateMean`, `udcControlMean`, `udcStateCov`, `udcControlCov`, `udcCrossCov`),
  Gaussian–affine feedback kernels (`gaussianAffineKernel`, `gaussianMomentInitial`,
  `gaussianMomentKernel`), and optimality of Gaussian–affine policies
  (`udcObjective_gaussianAffine_le`, Sections 3.2 and 5.1 Theorem 5).
* [`UDCSeparation.lean`](Papers/arxiv_2605_06391/UDCSeparation.lean): finite-dimensional feedback trajectory formulation
  (`IsUdcFeedbackTrajectory`, `udcFeedbackSubproblemObj`), Schur-complement LMI reparametrization
  (`IsUdcSdpTrajectory`, `udcSdpSubproblemObj`), joint convexity (`convexOn_udcSdpSubproblemObj`),
  two-stage global optimality (`udcObjective_udcSdpSolution_le`), and balanced Gaussian reference
  mass bounds (`uotSubproblemObjective_add_half_gamma_logDet_nonneg`,
  `balanced_uotOptimalMass_le`, `identical_references_uotOptimalMass_eq`, Sections 5.2 and 6).
* [`Errata.lean`](Papers/arxiv_2605_06391/Errata.lean): formal counterexamples and repairs for statement discrepancies in
  `arXiv:2605.06391`, together with a two-dimensional non-commuting multi-step non-vacuity benchmark
  (`nonvacuity_benchmark_fin_two`). See `## Formalization Notes`.

### Reusable Library Modules (`PaperLib/Optimization/CovarianceSteering/`)

* [`BuresConvexity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/CovarianceSteering/BuresConvexity.lean):
  variational block-PSD characterization and joint convexity of `TauCeti.gaussianWassersteinSq`,
  plus strict convexity, lower bounds, and sublevel compactness of the KL covariance regularizer
  `Matrix.klCovReg`.
* [`FeedbackLMI.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/CovarianceSteering/FeedbackLMI.lean):
  covariance-steering step equations, quadratic stage cost, Schur-complement LMI characterization
  of feasible feedback gains and noise covariances, convexity of the LMI set, and perspective
  convexity of the quadratic SDP stage cost.

## Result Correspondence

| Paper Location (`arXiv:2605.06391`) | Mathematical Content | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| Section 2 (KL display) | Generalized KL divergence & Gaussian formula | `klDiv_scaledGaussian`, `toReal_klDiv_scaledGaussian` |
| Section 3.1, Eq. (1) | Unbalanced optimal transport (UOT) problem | `uotObjective`, `IsScaledCoupling` |
| Section 3.2, Eq. (3) | Discrete-time linear unbalanced density control (UDC) | `linearSystemStep`, `udcStateTrajectory`, `udcObjective` |
| Section 4.1, Prop. 1 & Eq. (4) | Quadratic transport lower bound via Bures–Wasserstein | `gelbrich_le_integral_of_isScaledCoupling`, `isLeast_integral_scaledGaussianCoupling` |
| Section 4.1, Prop. 2 | KL projection inequality onto scaled Gaussian | `klDiv_scaledGaussian_le_klDiv`, `klDiv_scaledGaussian_covMatrix_le_klDiv` |
| Section 4.1, Thm. 3 | Optimality of Gaussian transport plans for UOT | `uotAffineCoupling`, `exists_gaussian_coupling_uotObjective_le`, `uotObjective_uotAffineCoupling_le` |
| Section 4.2, Eq. (10) | Strict convexity & unique attainment of UOT subproblem | `strictConvexOn_uotSubproblemObjective`, `exists_isMinOn_uotSubproblemObjective`, `unique_isMinOn_uotSubproblemObjective` |
| Section 4.2, Alg. 1, Eq. (14) & Thm. 4 | Closed-form optimal mass & global optimality for UOT | `uotOptimalMass`, `isMinOn_uotMassObjective`, `uotObjective_uotAlgorithmSolution_le` |
| Section 5.1, Thm. 5 | Optimality of Gaussian–affine feedback policies for UDC | `gaussianAffineKernel`, `udcStateTrajectory_gaussianAffine_eq`, `udcObjective_gaussianAffine_le` |
| Section 5.2, Eq. (21) | LMI reparametrization, convexity & two-stage UDC optimality | `IsUdcSdpTrajectory`, `convexOn_udcSdpSubproblemObj`, `udcObjective_udcSdpSolution_le` |
| Section 6 | Balanced Gaussian reference mass bounds | `uotSubproblemObjective_add_half_gamma_logDet_nonneg`, `balanced_uotOptimalMass_le`, `identical_references_uotOptimalMass_eq` |

## Scope

All theorems in the paper (Propositions 1–2, Theorems 3–5, the convex separation and global
optimality results of Sections 4.2 and 5.2, and the balanced-reference bounds of Section 6) are
proved in full generality without additional dimensional or commutativity restrictions. Numerical
trajectory plots in Section 6 are outside the scope of theorem formalization; a symbolic
two-dimensional non-commuting multi-step benchmark verifying simultaneous satisfiability of all
standing assumptions is included in `nonvacuity_benchmark_fin_two`.

## Formalization Notes

During the Lean 4 formalization of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima,
*Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems*
(`arXiv:2605.06391`, submitted 2026-05-07), four mathematically significant statement discrepancies
were identified in the compiled LaTeX source (`main.tex`). Each
discrepancy is formalized with a concrete counterexample and amended statement in
[`Papers/arxiv_2605_06391/Errata.lean`](Papers/arxiv_2605_06391/Errata.lean).

### 1. Mass-Correction Sign Convention in Section 2

- **Compiled location**: Section 2 (Preliminary), unnumbered KL definition display.
- **Note**: The Section 2 KL display defines the generalized Kullback–Leibler divergence
  between nonnegative measures $\alpha, \beta$ as
  $$\int_{\mathbb{R}^d} \log\!\left(\frac{\mathrm{d}\alpha}{\mathrm{d}\beta}\right)\mathrm{d}\alpha - \int_{\mathbb{R}^d}\mathrm{d}\beta + \int_{\mathbb{R}^d}\mathrm{d}\alpha,$$
  with reversed signs on the two total-mass terms relative to Csiszár's generalized relative entropy
  $\int \log(\mathrm{d}\alpha/\mathrm{d}\beta)\,\mathrm{d}\alpha - \int\mathrm{d}\alpha + \int\mathrm{d}\beta$.
  With the printed signs, the functional is not nonnegative: for
  $\alpha = \frac{1}{2}\mathcal{N}(0, I_d)$ and $\beta = \mathcal{N}(0, I_d)$, it evaluates to
  $-\frac{1}{2}\log 2 - \frac{1}{2} < 0$. By contrast, Section 4.2, Eq. (9) uses
  the standard non-negative Csiszár convention $c\log(c/c_\alpha) - c + c_\alpha \ge 0$.
- **Formalization**: `printedSectionTwoKL` formalizes the Section 2 expression,
  `printedSectionTwoKL_scaledGaussian_half_one` proves negativity on
  $(\frac{1}{2}\mathcal{N}(0, I_d), \mathcal{N}(0, I_d))$, and `InformationTheory.klDiv` together
  with `klDiv_scaledGaussian` implements the standard nonnegative Csiszár convention used
  throughout the rest of the paper.

### 2. Jointly Lebesgue-AC Coupling Restriction in Section 3.1

- **Compiled location**: Section 3.1, Eq. (1), versus Section 4.1 (Proposition 1 affine-map
  display and Theorem 3) and Section 4.2 (Theorem 4).
- **Note**: Section 3.1 restricts admissible transport plans in Eq. (1) to the
  class of couplings $\pi \in L^1_+(\mathbb{R}^{2d})$ possessing a joint
  Lebesgue density on $\mathbb{R}^{2d}$. However, the optimal Gaussian transport plan constructed
  in Proposition 1 and Theorem 3 is supported on
  the $d$-dimensional graph of an affine map $y = T(x)$, which has zero $2d$-dimensional Lebesgue
  measure for every $d \ge 1$. Consequently, the optimal plan does not belong to
  $L^1_+(\mathbb{R}^{2d})$, and for identical positive-mass Gaussian references
  $\alpha = \beta = \mathcal{N}(0, I_1)$ the infimum over jointly Lebesgue-AC plans is $0$ but is
  never attained.
- **Formalization**: `not_absolutelyContinuous_volume_uotAffineCoupling` proves that
  `uotAffineCoupling c m₁ m₂ S₁ S₂` is never jointly Lebesgue absolutely continuous when $d \ge 1$
  and $c > 0$, `uotObjective_nonattainment_ac_volume_fin_one` proves non-attainment of zero optimal
  value over jointly Lebesgue-AC plans, and `uotObjective` admits arbitrary nonnegative Radon
  measures with finite second moments (`MemFiniteMomentPlus 2`).

### 3. Duplicated $\gamma$ Factor on $\psi(c)$ in Section 5.2 (Eq. (17))

- **Compiled location**: Section 5.2, Eq. (9) and Eq. (17).
- **Note**: Eq. (9) defines $\psi(c)$ with the penalty weight
  $\gamma$ already included:
  $$\psi(c) := \frac{c\gamma}{2}\bigl(\log\det\Sigma_\alpha + \log\det\Sigma_\beta - 2d\bigr) + \gamma\bigl(c\log\tfrac{c}{c_\alpha} - c + c_\alpha\bigr) + \gamma\bigl(c\log\tfrac{c}{c_\beta} - c + c_\beta\bigr).$$
  Eq. (17) then writes $+\,\gamma\psi(c)$, multiplying $\psi(c)$ by a
  second factor of $\gamma$ and introducing an extraneous $(\gamma - 1)\psi(c)$ term whenever
  $\gamma \ne 1$. For $\gamma = 2$, $c_\alpha = 1$, $c_\beta = 2$, $c = 1$, $d = 1$, and stationary
  unit-covariance Gaussian marginals, the true UDC objective is $2(1 - \log 2) > 0$, whereas the
  display with $+\,\gamma\psi(c)$ evaluates to $2 - 4\log 2 < 0$.
- **Formalization**: `printedDuplicatedGammaUdcOneStep_eq_add` establishes the exact discrepancy
  identity with residual $(\gamma - 1)\psi(c)$, `printedDuplicatedGammaUdcOneStep_neg_fin_one`
  verifies the negative value on the one-dimensional benchmark, and `udcFiniteDimObj` /
  `uotMassPenalty` use the un-duplicated $+\,\psi(c)$ expression.

### 4. Omitted Schur-Complement LMI Constraint in Section 5.2 (Eq. (21))

- **Compiled location**: Section 5.2, Eq. (21).
- **Note**: Although the surrounding prose notes the Schur-complement linear matrix
  inequality linking $(Y_k, S_k, \Sigma_k)$, the displayed optimization problem
  Eq. (21) lists only the mean and covariance propagation equations and omits
  the block positive-semidefiniteness constraint
  $$\begin{bmatrix} Y_k & S_k \\ S_k^\top & \Sigma_k \end{bmatrix} \succeq O.$$
  Without this LMI, $Y_k$ can be chosen arbitrarily negative while adjusting $S_k$ to keep
  $\Sigma_{k+1} = A\Sigma_k A^\top + B S_k A^\top + A S_k^\top B^\top + B Y_k B^\top$ fixed,
  making the displayed objective unbounded below ($-\infty$).
- **Formalization**: `one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one` proves the sharp
  lower bound $1$ when the block LMI holds, `exists_printedUnconstrainedSdpOneStep_lt_fin_one`
  proves unboundedness below ($< B_0$ for every $B_0 \in \mathbb{R}$) when the LMI is omitted, and
  `IsUdcSdpTrajectory` enforces the block LMI at every stage $k < N$.

## Source & Attribution

- **Title**: *Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems*
- **Author(s)**: Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima
- **Copyright**: Copyright © 2026 Haruto Nakashima, Siddhartha Ganguly, Kenji Kashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06391 (`arXiv:2605.06391v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
