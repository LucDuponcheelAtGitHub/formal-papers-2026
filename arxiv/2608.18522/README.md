# GCNO: Gramian Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems,
corollaries, and analytical pipeline constructions of `arXiv:2608.18522v1`.

## Formalization Notes

* **Paper**: Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, and Akshay Malhotra,
  *"GCNO: Gramian Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels"*,
  `arXiv:2608.18522v1` (2026).

None.

## Source & Attribution

- **Title**: *GCNO: Gramian Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels*
- **Author(s)**: Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, Akshay Malhotra
- **Copyright**: Copyright © 2026 Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, Akshay Malhotra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18522 (`arXiv:2608.18522v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2608_18522/` is formalized inside `namespace Papers.arxiv_2608_18522` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses.

- **Formalized mathematical scope**:
  - **Problem formulation & channel representation (Section 2, Appendix B.1)**: Centered ULA steering vectors $\mathbf{a}_N(u)$, spatial derivatives $\mathbf{a}'_N(u)$, normalized Dirichlet kernel $\kappa_N(\delta)$ with removable-singularity continuity, $K$-path geometric MIMO channels, $4K$-scalar tuple encoding via $\psi = \arcsin(u)$, exact base-station reconstruction, matched-filter dictionary and evidence map $\mathbf{C}$, and **Lemma B.1** ($\mathbf{C} = \mathbf{B}_r \mathbf{\Gamma} \mathbf{B}_t^{\mathsf{H}}$, $\mathrm{rank}(\mathbf{C}) \le K$, Gramian factorizations, and receive/transmit footprint subspace inclusions).
  - **Local identifiability & minimal latent dimension (Appendix A)**: $4K$-coordinate synthesis maps $\Phi_K$ and $\phi_K$, directional Jacobian columns, **Assumption A.1** (`IsLocallyIdentifiable`) with confluent Vandermonde proof of identifiability for distinct receive coordinates on $N_r \ge 2K$, $N_t \ge 2$ arrays, **Theorem A.1** (chain-rule Jacobian identity $J_d J_e J_{\phi_K} = J_{\phi_K}$, minimal exact latent dimension $m \ge 4K$, exact $4K$-coordinate attainment, and smoothness/monotonicity of $\psi = \arcsin(u)$), and **Corollary A.1** (fixed-width lower bound $m_{\mathrm{fixed}} \ge 4K_{\max}$ and strict pointwise, empirical, and probability-space variable-rate payload advantage).
  - **Gramian–Chebyshev filtering, spectral stability, continuum operator & subspace action (Section 3.2, Appendices B.2–B.4)**: Multi-channel receive and transmit Gramians, regularized trace normalization, shifted operators $\mathbf{A}_r, \mathbf{A}_t$, bilateral Chebyshev filter $\mathcal{F}_\Theta$, **Proposition B.1** (eigenvalue enclosure in $[-1, 1]$ and $(-1, 1]$, Chebyshev spectral-norm contraction $\|T_q(\mathbf{A}_s)\|_2 \le 1$, bilateral Frobenius stability, and size-independent weight dimension), **Appendix B.3** (continuum $L^2$ Hilbert–Schmidt Gramian–Chebyshev operator, uniform sampling quadrature weight cancellation, and uniform midpoint grid convergence of the discrete bilateral filter to the continuum integral kernel), and **Proposition B.2** (joint receive/transmit active subspace invariance, compact and rectangular SVD diagonalization, and separated-path orthonormal footprint bivariate Chebyshev response).
  - **Off-grid Taylor refinement, training objective, ridge LS, deployment & bit accounting (Sections 3.3–3.4, Appendices B.5–B.8, Appendix C)**: Real–complex channel pairing, exact $95{,}253$ trainable real parameter count and comparison against all eight neural baselines, bounded $\frac{\delta_u}{2}\tanh(Z)$ offsets, exact unrefined grid projection error $\epsilon_{\mathrm{grid}} = 1 - |\kappa_{N_r}(\delta_r)|^2 |\kappa_{N_t}(\delta_t)|^2$, explicit quadratic first-order Taylor approximation bounds and $\mathcal{O}(\delta_r^2 + \delta_t^2 + |\delta_r \delta_t|)$ asymptotics, window-softmax smooth candidate selection, unsupervised training loss $\mathcal{L}$, complex ridge least-squares solver via `ContinuousLinearMap.tikhonovOp` (normal equations, global variational optimality and uniqueness, and channel-scale equivariance), greedy admission reduction $\Delta(c \mid \mathcal{A})$, quantized packet bit accounting and compression ratios, single-stream beamforming gain bounds, and deterministic array-size adapter scaling.
- **Empirical / numerical boundary**: Ray-traced DeepMIMO simulation curves, trained neural network weights, seed sweeps, and GPU latency/memory benchmarks in Sections 4–5, Appendix B.9, and Appendix C are empirical evaluations rather than mathematical theorems and are outside the formalization scope.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_18522.lean` | Top-level umbrella re-exporting all modules for `arXiv:2608.18522v1`. |
| `Papers/arxiv_2608_18522/Defs.lean` | Steering vectors, Dirichlet kernel, $K$-path channels, path tuples, direction grids, dictionaries, Frobenius inner product/norm, and evidence maps. |
| `Papers/arxiv_2608_18522/ChannelModel.lean` | Steering normalization, Dirichlet kernel identities and continuity, angle-coordinate bijection, analytical reconstruction, and Lemma B.1. |
| `Papers/arxiv_2608_18522/Identifiability.lean` | Real vectorized synthesis map $\phi_K$, directional derivatives, Assumption A.1 (`IsLocallyIdentifiable`), and confluent Vandermonde identifiability. |
| `Papers/arxiv_2608_18522/LatentDimension.lean` | Theorem A.1 (minimal exact latent dimension $m \ge 4K$ and $4K$ attainment) and Corollary A.1 (variable-rate payload advantage). |
| `Papers/arxiv_2608_18522/BilateralFilter.lean` | Multi-channel Gramians, regularized trace normalization, shifted operators, Chebyshev matrix polynomials, and bilateral Chebyshev filtering. |
| `Papers/arxiv_2608_18522/SpectralStability.lean` | Proposition B.1: eigenvalue enclosure, Chebyshev spectral contraction, bilateral Frobenius stability, and weight-space dimension. |
| `Papers/arxiv_2608_18522/SubspaceAction.lean` | Proposition B.2: joint active subspace invariance, SVD diagonalization, and orthonormal footprint pathwise bivariate Chebyshev transfer. |
| `Papers/arxiv_2608_18522/ContinuumOperator.lean` | Appendix B.3: continuum $L^2$ Gramian kernels and operators, Chebyshev operator contraction, and rank-one $L^2$ spectral witness. |
| `Papers/arxiv_2608_18522/QuadratureCancellation.lean` | Appendix B.3: uniform quadrature weight cancellation across normalized Gramians, shifted operators, and bilateral Chebyshev filters. |
| `Papers/arxiv_2608_18522/QuadratureLimit.lean` | Appendix B.3: iterated continuous Chebyshev kernels, function-space GCNO operator `continuumGCNOOp`, and uniform midpoint grid convergence. |
| `Papers/arxiv_2608_18522/TaylorRefinement.lean` | Parameter accounting ($95{,}253$ scalars), bounded Taylor offsets, $\epsilon_{\mathrm{grid}}$ projection error, quadratic Taylor error bounds, smooth selection, and `gcnoTrainingLoss`. |
| `Papers/arxiv_2608_18522/RidgeReconstruction.lean` | Complex ridge LS solver (`ridgeGainFit`), normal equations, optimality, scale equivariance, greedy admission, bit accounting, beamforming bounds, and array adapter. |
| `## Formalization Notes` | Record of mathematical statement discrepancies in `arXiv:2608.18522v1` (`None.`). |

## Reusable Upstream Additions

Three paper-independent modules live in `PaperLib/` under standard Lean axioms:

- `PaperLib/Analysis/IntegralOperator/HilbertSchmidtAdjoint.lean`: Rectangular $L^2(\Omega_2, \nu) \to L^2(\Omega_1, \mu)$ Hilbert–Schmidt integral operators (`MeasureTheory.hilleTamarkinTwoCLM`), compactness, Hilbert–Schmidt norm bound, and conjugate-transpose kernel adjoint.
- `PaperLib/NumericalAnalysis/Quadrature/CubeMidpoint.lean`: Uniform Cartesian midpoint grid on $[0, 1]^d$ (`Quadrature.midpointGrid`) and uniform Riemann-sum convergence (`Quadrature.tendstoUniformly_midpointGrid_integral`) for continuous families over compact parameter spaces.
- `PaperLib/LinearAlgebra/Matrix/PathEntry/Basic.lean`: Centered ULA steering vectors, spatial coordinate derivatives, normalized Dirichlet kernel, rank-1 spatial steering atoms, multipath channels, `PaperLib.Matrix.PathEntry`, `PaperLib.Matrix.DirectionGrid`, uniform direction grids, steering dictionaries, Frobenius normalization (`PaperLib.Matrix.normalizedChannel`), matched-filter evidence maps, and 1D footprints.
