# Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Zuyev and Julia Kalosha, *Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation* (`arXiv:2607.15802v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Removable singularities and pure-shear eigenmode at $s = \pm i\omega_c$ (`Statement 2.1` concerning `Proposition 2.1`, `Preprint.tex:352-377`)**:
   - Statement 2.1 asserts that the transfer functions $H_1(s)$ and $H_2(s)$ from Proposition 2.1 have poles at $s = \pm i\omega_c$ ($\omega_c = \sqrt{K/I_\rho}$), reasoning from $\det(\mathcal{M}(\pm i\omega_c)) = 0$. Although $\det(\mathcal{M}(\pm i\omega_c)) = 0$ holds (`Papers.arxiv_2607_15802.det_boundaryMatrix_cutoff_eq_zero`), the ODE coefficient $c(s) = (I_\rho s^2 + K)/(EI)$ (`Papers.arxiv_2607_15802.coeffC`) also vanishes at $s = \pm i\omega_c$, making row 2 of $\mathcal{M}(\pm i\omega_c)$ a scalar multiple of row 0 (`Papers.arxiv_2607_15802.boundaryMatrix_cutoff_row2`) so that column 3 of $\operatorname{adj}(\mathcal{M}(\pm i\omega_c))$ is zero (`Papers.arxiv_2607_15802.boundaryMatrix_cutoff_adjugate_col3_eq_zero`). Factoring $\det(\mathcal{M}(s)) = c(s)\det(\widetilde{\mathcal{M}}(s))$ (`Papers.arxiv_2607_15802.det_boundaryMatrix_eq_coeffC_mul_reduced`) cancels $c(s)$ in Cramer's formula; whenever $\sin((\zeta_1/\zeta_2)\ell_0) \neq 0$ or $\sin((\zeta_1/\zeta_2)(\ell_0 - \ell)) \neq 0$, $\det(\widetilde{\mathcal{M}}(\pm i\omega_c)) \neq 0$ (`Papers.arxiv_2607_15802.det_reducedBoundaryMatrix_cutoff_ne_zero`), both $H_1(s)$ and $H_2(s)$ converge to finite limits (`Papers.arxiv_2607_15802.tendsto_transferFunction₁_cutoff`, `Papers.arxiv_2607_15802.tendsto_transferFunction₂_cutoff`), and neither has a pole (`Papers.arxiv_2607_15802.not_isPole_transferFunction_cutoff`), instantiated unconditionally for eq. (3.1) (`Papers.arxiv_2607_15802.TimoshenkoBeamParams.benchmark`) by `Papers.arxiv_2607_15802.not_isPole_transferFunction₁_cutoff_benchmark`.
   - Physically, the pure-shear eigenmode $(W(x), \Psi(x)) = (0, C)$ (`Papers.arxiv_2607_15802.cutoffPureShearLaplace`, time-domain `Papers.arxiv_2607_15802.ClassicalBeamSolution.pureShearMode`) is unobservable in $y_1 = w(\ell_k)$, $y_2 = \psi'(\ell_k)$ and uncontrollable from $U$, so $s = \pm i\omega_c$ is a removable singularity of $H_1$ and $H_2$ rather than a pole.
2. **Complex-valued Loewner data vectors $\mathbb{V}$ and $\mathbb{W}$ (Section 3, `Preprint.tex:396`)**:
   - **Compiled claim**: Line 396 describes the sampled data vectors $\mathbb{V}$ and $\mathbb{W}$ (with entries $v_i = H(\mu_i)$ and $w_j = H(\lambda_j)$ at purely imaginary nodes $\mu_i, \lambda_j \in [-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}$) as "real-valued".
   - **Formalized counterexample and resolution**: Positive damper dissipation $d > 0$ yields generically non-real values on the imaginary axis. For any collocated configuration $\ell_k = \ell_0$, `Papers.arxiv_2607_15802.transferFunction₁_imag_freq_im_eq` proves $\operatorname{Im} H_1(i\omega) = -d\omega \|H_1(i\omega)\|^2$; combined with `Papers.arxiv_2607_15802.transferFunction₁_zero_ne_zero`, `Papers.arxiv_2607_15802.exists_imag_freq_transferFunction₁_im_ne_zero` proves an open interval $(0, \delta)$ of positive frequencies with $\operatorname{Im} H_1(i\omega) < 0$, instantiated on the benchmark configuration by `Papers.arxiv_2607_15802.exists_benchmark_imag_freq_nonreal`. Accordingly, `Papers/arxiv_2607_15802/LoewnerROM.lean` types `v, w : Fin P → ℂ` over $\mathbb{C}$ so that the Sylvester identities and exact interpolation theorems hold over $\mathbb{C}$.

## Source & Attribution

- **Title**: *Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
- **Author(s)**: Alexander Zuyev, Julia Kalosha
- **Copyright**: Copyright © 2026 Alexander Zuyev, Julia Kalosha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15802 (`arXiv:2607.15802v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, equations, remarks, propositions, and reduced-order interpolation constructions in `Preprint.tex` (with two mathematical notes recorded in `## Formalization Notes`):

1. **Physical PDE Model & Energy Dissipation (`Section 2`)**:
   - Positive beam and spring-mass-damper shaker parameters (`TimoshenkoBeamParams`), physical constructor (`ofPhysical`), and the numerical benchmark configuration (`benchmark`, eq. `(3.1)`).
   - Piecewise-smooth classical solutions `(w, ψ)` on `[0, ℓ₀]` and `[ℓ₀, ℓ]` satisfying the Timoshenko PDEs `(2.1)`, simply supported boundary conditions `(2.2)`, and interface transmission and dynamic shaker force laws `(2.3)`–`(2.4)` (`ClassicalBeamSolution`).
   - Exact power balance $\dot{\mathcal{W}}(t) = F_0(t)\dot{w}(\ell_0, t) - d\,\dot{w}(\ell_0, t)^2$ (`hasDerivAt_totalEnergy`) and unforced energy dissipation $\dot{\mathcal{W}}(t) = -d\,\dot{w}(\ell_0, t)^2 \le 0$ (`hasDerivAt_totalEnergy_unforced`), together with deflection ($y_1(t) = w(\ell_k, t)$) and flexural curvature ($y_2(t) = \psi'(\ell_k, t)$) outputs.
2. **Frequency-Domain State-Space System & Operator Resolvent (`Section 2.1`)**:
   - Laplace-domain boundary-value problem `(2.5)`–`(2.7)` (`LaplaceBVP`), `4 × 4` spatial first-order system matrix $\mathcal{A}(s)$ `(2.9)`, and matrix exponential transition propagator $\mathcal{E}^x = e^{x\mathcal{A}(s)}$ (`stateTransition`).
   - Exact equivalence between `LaplaceBVP` solutions and the `4 × 4` boundary-interface linear system $\mathcal{M}(s)\eta = (0, 0, 0, U)^\top$ `(2.10)`–`(2.11)`.
   - Concrete Hilbert state space `TimoshenkoStateSpace` $\mathcal{H} = (L^2([0,\ell]; \mathbb{C}))^4 \times \mathbb{C}^2$ (`L2Beam`), unbounded second-order differential operator `timoshenkoOperator : ... →ₗ.[ℂ] ...` (`TimoshenkoDomainData`), resolvent-uniqueness proof (`Remark 2.1`, `unique_laplaceBVP_of_resolvent`), and non-vacuity witness `0 ∈ (timoshenkoOperator P).resolventSet` (`zero_mem_resolventSet_timoshenkoOperator`).
   - Analytical transfer functions $H_1(s)$ and $H_2(s)$ on $S = \{s \in \mathbb{C} \mid \det(\mathcal{M}(s)) \neq 0\}$ (`Proposition 2.1`, `transferFunction₁`, `transferFunction₂`, `laplaceBVP_output₁_eq`, `laplaceBVP_output₂_eq`).
3. **Static Case `s = 0`, Cutoff Frequencies `s = ±i ω_c` & Pure-Shear Eigenmode (`Section 2.2` & `Section 4`)**:
   - Nilpotency $(x\mathcal{A}(0))^4 = 0$, closed-form polynomial propagator $\mathcal{E}^x$ at $s = 0$, exact determinant formula $\det(\mathcal{M}(0))$, positivity $\det(\mathcal{M}(0)) > 0$, and $\mathrm{rank}(\mathcal{M}(0)) = 4$ (`0 ∈ regularFreqSet P`).
   - Cutoff frequency $\omega_c = \sqrt{K / I_\rho}$, closed-form trigonometric propagator $\mathcal{E}^x$ at $s = \pm i\omega_c$, linear dependence of the second and fourth columns $(0, \pm 1, 0, 0)^\top$ of $\mathcal{M}(\pm i\omega_c)$, and $\det(\mathcal{M}(\pm i\omega_c)) = 0$ (`Statement 2.1`, `det_boundaryMatrix_cutoff_eq_zero`), together with the removable-singularity factorization and refutation of poles (`reducedBoundaryMatrix`, `tendsto_transferFunction₁_cutoff`, `tendsto_transferFunction₂_cutoff`, `not_isPole_transferFunction_cutoff`, `not_isPole_transferFunction₁_cutoff_benchmark`).
   - Explicit pure-shear eigenmode $(W(x), \Psi(x)) = (0, C)$ at $s = \pm i\omega_c$ (`cutoffPureShearLaplace`) and its undamped time-domain oscillation $(w(x, t), \psi(x, t)) = (0, C \cos(\omega_c t))$ (`ClassicalBeamSolution.pureShearMode`).
4. **Loewner Matrix Reduced-Order Modeling (`Section 3`)**:
   - Uniform `2P`-point imaginary-axis sampling grid on $[-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}$ and mutually disjoint alternate splitting $\mu_i = \omega_{2i-1}$, $\lambda_j = \omega_{2j}$.
   - Loewner and shifted Loewner matrices $(\mathbb{L}, \mathbb{M})$, Sylvester identities, horizontal/vertical Loewner pencils `loewnerHorizPencil` and `loewnerVertPencil`, ordered singular value decompositions (`exists_loewner_pencil_svd`), truncation submatrices (`leftTruncProj`, `rightTruncProj`), reduced-order realization `romE`, `romA`, `romB`, `romC`, rational transfer function $\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}\mathbf{B}$ (`romTransferFunction`), exact generic and SVD-projected interpolation theorems (`romTransferFunction_interp_left`, `romTransferFunction_interp_right`, `svdRomTransferFunction_interp_left`, `svdRomTransferFunction_interp_right`, `svdFullOrderLoewner_interp_left`, `svdFullOrderLoewner_interp_right`), collocated imaginary-frequency non-realness counterexample (`transferFunction₁_imag_freq_im_eq`, `exists_imag_freq_transferFunction₁_im_ne_zero`, `exists_benchmark_imag_freq_nonreal`), and discrete maximal error $E_{\max}$ (`maxGridError`).

Figures 1–4 (`Preprint.tex:430-486`) present numerical Bode and singular-value simulations rather than mathematical theorems.

## Module Map

- `Papers/arxiv_2607_15802/Model.lean`: Physical parameters, time-domain PDE/boundary/interface model, energy dissipation, and Laplace BVP.
- `Papers/arxiv_2607_15802/TransferFunction.lean`: First-order matrix exponential propagator, boundary matrix $\mathcal{M}(s)$, regular-set uniqueness, and analytical transfer functions $H_1(s)$, $H_2(s)$ (`Proposition 2.1`).
- `Papers/arxiv_2607_15802/StaticResponse.lean`: Static $s = 0$ nilpotent propagator, closed-form determinant $\det(\mathcal{M}(0))$, positivity $\det(\mathcal{M}(0)) > 0$, and $\mathrm{rank}(\mathcal{M}(0)) = 4$.
- `Papers/arxiv_2607_15802/ImaginaryPoles.lean`: Cutoff frequency $\omega_c$, singular boundary matrix at $s = \pm i\omega_c$ (`Statement 2.1`), removable-singularity factorization, refutation of poles, and pure-shear eigenmode.
- `Papers/arxiv_2607_15802/LoewnerROM.lean`: Alternate-splitting imaginary-axis sampling, Loewner pencil $(\mathbb{L}, \mathbb{M})$, ordered SVD truncation, reduced-order realization, exact rational interpolation, collocated imaginary-frequency non-realness counterexample, and discrete maximal error.
- `Papers/arxiv_2607_15802/ResolventOperator.lean`: Hilbert state space `TimoshenkoStateSpace` $\mathcal{H}$, `W^{2,2}` piecewise domain carrier `TimoshenkoDomainData`, and unbounded second-order Timoshenko differential operator `timoshenkoOperator`.
- `Papers/arxiv_2607_15802/ResolventBVP.lean`: State-space embedding `embedLaplaceBVP` and resolvent uniqueness theorem `unique_laplaceBVP_of_resolvent` (`Remark 2.1`).
- `Papers/arxiv_2607_15802/ResolventZero.lean`: Bounded inverse at `s = 0` and non-vacuity witness `zero_mem_resolventSet_timoshenkoOperator`.
