# A Defense of the Quadratic Model (`arXiv:2607.21716v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical definitions, local Taylor
and Gauss–Newton quadratic approximation models, Lanczos and Gauss–Radau spectral quadrature
algorithms, excess-loss source condition identities, and stochastic linear stability theorems from
*A Defense of the Quadratic Model* (`arXiv:2607.21716v1`).

## Formalization Notes

- **Paper**: *A Defense of the Quadratic Model*
- **Authors**: Alexandru Meterez, Pranav Ajit Nair, Depen Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian
- **Source Version**: `arXiv:2607.21716v1` (https://arxiv.org/abs/2607.21716)

### Note

None.

## Source & Attribution

- **Title**: *A Defense of the Quadratic Model*
- **Author(s)**: Alexandru Meterez, Pranav Ajit Nair, Depen Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian
- **Copyright**: Copyright © 2026 Alexandru Meterez, Pranav Ajit Nair, Depen Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21716 (`arXiv:2607.21716v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, structural identities, quadrature algorithms, propositions, and
counterexamples across Sections 3–5 of `arXiv:2607.21716v1` are formalized and proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2607_21716`, with zero external megatheorems and zero open-conjecture
hypotheses:

- **Section 3 (`LocalModels.lean`)**: Formalizes the composite loss $\mathcal{L}(\theta) =
  \ell(f_\theta)$, the Fréchet-linearized model $f^{\mathrm{lin}}_\theta = f_{\theta_{\mathrm{ref}}}
  + \nabla_\theta f_{\theta_{\mathrm{ref}}}(\theta - \theta_{\mathrm{ref}})$, the proximal
  (NTK-linearized) loss $\mathcal{L}_{\mathrm{prox}}(\theta) = \ell(f^{\mathrm{lin}}_\theta)$,
  multi-class cross-entropy loss and its softmax Hessian $\mathrm{diag}(p) - p p^\top \succeq 0$,
  the Gauss–Newton matrix $G = J^\top \nabla^2 \ell J \succeq 0$, the second-order quadratic
  approximation $\mathcal{L}_{\mathrm{quad}}$, the composite Hessian decomposition
  $H(\theta) = G(\theta) + \nabla_f \ell(f_\theta)^\top \nabla^2_\theta f_\theta$ (both in matrix
  form and via second Fréchet derivatives), convexity of $\mathcal{L}_{\mathrm{prox}}$ and
  $\mathcal{L}_{\mathrm{quad}}$, unboundedness below of an indefinite quadratic along a negative
  curvature ray, the dynamic Adam $\beta_2(t)$ and EMA $\gamma_t$ schedules, and the Table 1
  relative loss-decrease agreement criterion.
- **Section 4 (`HessianSpectrum.lean`)**: Formalizes the Adam diagonal preconditioner
  $P = \mathrm{diag}(\sqrt{\nu} + \epsilon)$, the similarity transformation
  $H_P = P^{-1} H = P^{-1/2} (P^{-1/2} H P^{-1/2}) P^{1/2}$ showing that the preconditioned Hessian
  is similar to a real symmetric matrix and therefore has real eigenvalues, the weighted empirical
  spectral measure $\mu(v) = \sum_{i=1}^p (v \cdot u_i)^2 \delta_{\lambda_i}$ and its isotropic
  random-probe expectation, Algorithm 1 (Lanczos quadrature with reorthogonalization) and its exact
  $2m - 1$ moment-matching guarantee from the three-term Lanczos recurrence, Algorithm 2
  (Gauss–Radau quadrature) and the theorem that the Schur-complement border entry
  $\gamma = \lambda + \beta_m^2 e_m^\top (T_m - \lambda I)^{-1} e_m$ makes the target value
  $\lambda$ an exact eigenvalue of the $(m+1) \times (m+1)$ augmented tridiagonal matrix $T$, the
  rank-$V$ neural-collapse unembedding Hessian $\sum_{v \in [V]} p_v (h_v e_v^\top)^{\otimes 2}$
  with eigenvalues $D p_v$, the eigenvector layer-mass partition identity, the excess-loss source
  decomposition Eq. (1) ($\mathcal{L}(\theta) - \mathcal{L}^\star = \sum_{i=1}^p
  \frac{\langle u_i, \nabla \mathcal{L}(\theta)\rangle^2}{2\lambda_i}$) together with its
  preconditioned generalization, and the power-law source condition summability criterion
  ($\beta > 1$ vs. $\beta \le 1$).
- **Section 5 (`EdgeOfStability.lean`)**: Formalizes the deterministic edge-of-stability step-size
  threshold $\eta_{\mathrm{crit}} = 2 / \lambda_1(H)$, rare-token / dead-neuron exponential decay
  of the Adam second-moment buffer $\nu_t = \beta_2^t \nu_0 \le e^{-(1-\beta_2)t} \nu_0$, the
  affine-gradient SGD linear dynamical system Eq. (2) ($\theta - \theta^\star -
  \eta \nabla \mathcal{L}_{\mathcal{B}}(\theta) = (I - \eta H_{\mathcal{B}})(\theta - \theta^\star)
  - \eta \nabla \mathcal{L}_{\mathcal{B}}(\theta^\star)$), Definition 1 (mean-square stability and
  Lyapunov stability), the proof via Jensen's inequality that mean-square stability implies
  Lyapunov stability ($\mathbb{E}[\log \|\theta\|] = \frac{1}{2}\mathbb{E}[\log \|\theta\|^2] \le
  \frac{1}{2}\log \mathbb{E}[\|\theta\|^2]$), the paper's 1D two-loss stochastic counterexample
  ($\mathcal{L}_1 = \frac{1}{2}\theta^2$, $\mathcal{L}_2 = \frac{3}{2}\theta^2$ at $\eta = B = 1$)
  showing $\mathbb{P}(\theta_t = 0) = 1 - 2^{-t} \to 1$ while $\mathbb{E}[\theta_t^2] = 2^t
  \theta_0^2 \to \infty$, an explicit 1D example proving that Lyapunov stability is not monotonic
  in the learning rate, the second-moment covariance recurrence $\Sigma_{t+1} =
  \Phi_{\eta, B}(\Sigma_t) + \eta^2 C$ and trace identity $\mathbb{E}[\|\theta_t - \theta^\star\|^2]
  = \mathrm{Tr}(\Sigma_t)$, the temperature decomposition $\Phi(\eta, \tau)(\Sigma) =
  (I - \eta H)\Sigma(I - \eta H)^\top + \eta \tau \mathcal{V}(\Sigma)$ for $\tau = \eta / B$, and
  Proposition 1 establishing monotonicity of the mean-square stable hyperparameter set
  $\mathcal{S}_{\mathrm{MSE}}$ in $(\eta, \tau)$ and containment in
  $(0, \eta_{\mathrm{crit}}) \times [0, \tau_{\mathrm{crit}})$ with the resulting $(\eta, B)$ wedge
  bounds (Figure 6).

The empirical 150M-parameter transformer training runs on 3B FineWeb tokens reported in the paper's
plots and tables are large-scale numerical experiments; their analytical objectives, quadrature
algorithms, evaluation metrics, and theoretical stability predictions are formalized in the modules
below.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.21716v1`) | Lean Module | Primary Formalized Results |
|:--- |:--- |:--- |
| Section 3 (`\label{sec:quadratics_are_predictive}`, Table 1 `\label{tab:linearization-accuracy}`) | `Papers/arxiv_2607_21716/LocalModels.lean` | `compositeLoss`, `linearizedModel`, `proxLoss`, `fderiv_proxLoss_self`, `convexOn_proxLoss`, `crossEntropyLoss`, `crossEntropyHessian_quadForm`, `crossEntropyHessian_posSemidef`, `convexOn_crossEntropy_proxLoss`, `gaussNewtonMatrix_posSemidef`, `quadLoss`, `convexOn_quadLoss`, `quadLoss_unbounded_below_of_neg_curvature`, `compositeHessianMatrix`, `fderiv2_compositeLoss_eq_proxLoss_add`, `dynamicBeta2`, `dynamicEmaGamma`, `IsWithinTenPercentLossDecrease` |
| Section 4 (`\label{sec:hessian_llms}`, Algorithm 1 `\label{alg:lanczos_quadrature}`, Algorithm 2 `\label{alg:gauss_radau_quadrature}`, Eq. (1) `\label{eq:source_L*}`) | `Papers/arxiv_2607_21716/HessianSpectrum.lean` | `adamPreconditioner`, `preconditionedHessian`, `symmetrizedPreconditionedHessian`, `preconditionedHessian_eq_similarity`, `preconditionedHessian_eigenvector_iff`, `spectralDistributionEval_pow_eq_quadForm`, `isotropicExpectedSpectralEval_eq_empirical`, `sum_lanczosRitzWeight_eq_one`, `lanczosQuadEval_moment_matching`, `gaussRadauMatrix_mulVec_eigenvector`, `gaussRadauIPlus_le_dim`, `neuralCollapseUnembedHessian_mulVec_sphere`, `sum_layerMass_partition_eq_one`, `quadraticObjective_sub_eq_sum_source`, `quadraticObjective_sub_eq_sum_preconditioned_source`, `summable_powerLawSourceTerm_iff` |
| Section 5 (`\label{sec:edge_of_stability}`, Eq. (2) `\label{eq:sgd_linear_update}`, Definition 1, Proposition 1, Figure 6 `\label{fig:stable_region}`) | `Papers/arxiv_2607_21716/EdgeOfStability.lean` | `deterministicEosThreshold`, `abs_gdModeMultiplier_lt_one_iff`, `zeroGradEmaBuffer_le_exp`, `sgdQuadStep_sub_star`, `IsMeanSquareStableSeq`, `IsLyapunovStableSeq`, `expected_log_norm_le_half_log_expected_sq`, `isLyapunovBoundedSeq_of_isMeanSquareBoundedSeq`, `twoLossSecondMoment_eq`, `tendsto_twoLossSecondMoment_atTop`, `tendsto_twoLossZeroProb_one`, `twoLossLyapunovExponent_pos`, `expected_vecOuter_sgd_step`, `msTempOperator_at_sgdTemperature`, `msStableSet_monotonic`, `msStableSet_lt_eta_crit`, `msStableSet_lt_tau_crit`, `msStableSet_wedge_bounds` |
| Umbrella module | `Papers/arxiv_2607_21716.lean` | Re-exports `LocalModels`, `HessianSpectrum`, and `EdgeOfStability` |
