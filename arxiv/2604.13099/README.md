# Formalization of `arXiv:2604.13099`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `KS-F11.tex` (`arXiv:2604.13099v1`, submitted 2026-04-10, updated 2026-04-16) during formalization, together with formal Lean counterexamples and amended statements.

### 1. Time-Translation Tangent of a Homoclinic Orbit Claimed in $\ker L(t)$

- **Source location**: `KS-F11.tex`, Appendix B.5 ("Physical meaning", line 1022).
- **Note**: The source asserts that time-translation invariance of the homoclinic orbit $u_h(t)$ gives
  $$\dot{u}_h(t) \in \ker L(t), \quad \text{i.e.,} \quad L(t)\dot{u}_h(t) = 0.$$
  In fact, differentiating $\dot{u}_h(t) = \mathcal{K}(u_h(t))$ with respect to $t$ yields the nonautonomous linearized equation
  $$\frac{d}{dt}\dot{u}_h(t) = D\mathcal{K}(u_h(t))\dot{u}_h(t) = L(t)\dot{u}_h(t),$$
  so $(\partial_t - L(t))\dot{u}_h = 0$ rather than $L(t)\dot{u}_h(t) = 0$ pointwise. Conversely, if $L(t)\dot{u}_h(t) = 0$ holds for every $t \in \mathbb{R}$, then $\ddot{u}_h(t) = 0$ everywhere, which together with the homoclinic limits $\lim_{t \to \pm\infty} u_h(t) = u_s$ forces $u_h(t) \equiv u_s$ to be constant.
- **Lean counterexample**:
  - `Papers.arxiv_2604_13099.homoclinic_tangent_in_kernel_implies_const` (`Papers/arxiv_2604_13099/Counterexamples.lean`) proves that in any real normed space $E$, any homoclinic trajectory $u_h$ to $u_s$ satisfying $L(t)\dot{u}_h(t) = 0$ everywhere is identically equal to $u_s$.
  - `Papers.arxiv_2604_13099.duffing_homoclinic_tangent_counterexample` (`Papers/arxiv_2604_13099/Counterexamples.lean`) and `Papers.arxiv_2604_13099.duffing_tangent_not_in_kernel` (`Papers/arxiv_2604_13099/KuramotoSivashinsky.lean`) exhibit the planar Duffing homoclinic orbit $u_h(t) = (\sqrt{2}\,\mathrm{sech}\,t,\, -\sqrt{2}\,\mathrm{sech}\,t \tanh t)$ to $(0, 0)$, verifying $\dot{u}_h(t) = K(u_h(t))$, $\frac{d}{dt}\dot{u}_h(t) = L(u_h(t))\dot{u}_h(t)$, $u_h(0) \neq (0, 0)$, and $L(u_h(0))\dot{u}_h(0) \neq 0$.
- **Amended formalization**: `Papers.arxiv_2604_13099.hasDerivAt_deriv_of_hasDerivAt_comp` and `Papers.arxiv_2604_13099.ks_tangent_evolution_pointwise` (`Papers/arxiv_2604_13099/KuramotoSivashinsky.lean`).

### 2. Bounded/Decaying Adjoint Solution Combined with $\langle \psi(t), \dot{u}_h(t) \rangle = 1$

- **Source location**: `KS-F11.tex`, Section 3.3 (line 271), Section 3.10 (line 396), Section 5.3 (lines 603–607), Section 6 (line 652), Appendix A.4 (lines 838–844), and Appendix B.5 (lines 1025–1029).
- **Note**: The source simultaneously requires the adjoint solution $\psi(t)$ to be bounded (or exponentially decaying as $|t| \to \infty$, ensuring convergence of the Melnikov integral) and imposes the normalization $\langle \psi(t), \dot{u}_h(t) \rangle = 1$. Since $v(t) = \dot{u}_h(t)$ solves the linearized equation $\dot{v} = L(t)v$ and $\psi$ solves $\dot{\psi} = -L(t)^\dagger \psi$, the pairing $\langle \psi(t), \dot{u}_h(t) \rangle$ is constant in $t$. Along a homoclinic orbit with $\dot{u}_h(t) \to 0$ as $t \to +\infty$, boundedness of $\psi$ on $[0, \infty)$ forces $\langle \psi(t), \dot{u}_h(t) \rangle = 0$ everywhere; conversely, enforcing $\langle \psi(t), \dot{u}_h(t) \rangle = 1$ forces $\|\psi(t)\| \to +\infty$ as $t \to +\infty$. The decaying Melnikov adjoint $\psi(t)$ is orthogonal to $\dot{u}_h(t)$ (selecting a normal direction across the homoclinic manifold) rather than satisfying $\langle \psi(t), \dot{u}_h(t) \rangle = 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2604_13099.inner_bounded_adjoint_tangent_eq_zero`, `Papers.arxiv_2604_13099.adjoint_unit_pairing_unbounded`, `Papers.arxiv_2604_13099.ks_bounded_adjoint_tangent_eq_zero`, and `Papers.arxiv_2604_13099.ks_bounded_adjoint_homoclinic_deriv_eq_zero` (`Papers/arxiv_2604_13099/Counterexamples.lean`), along with `Papers.arxiv_2604_13099.inner_adjoint_tangent_eq_zero_of_bounded` (`Papers/arxiv_2604_13099/DeterministicMelnikov.lean`).
  - `Papers.arxiv_2604_13099.duffing_bounded_adjoint_orthogonal` (`Papers/arxiv_2604_13099/Counterexamples.lean`) constructs the explicit nonzero symplectic adjoint $\psi(t) = (-\dot{u}_{h,2}(t), \dot{u}_{h,1}(t))$ along the planar Duffing homoclinic orbit on `EuclideanSpace ℝ (Fin 2)`, proving that $\psi$ solves $\dot{\psi} = -L(t)^\dagger \psi$, stays bounded, and decays to $0$ as $t \to \pm\infty$, while satisfying $\langle \psi(t), \dot{u}_h(t) \rangle = 0$ everywhere.
- **Amended formalization**: The variational splitting theorems `melnikovFunctional_eq_variational_splitting`, `ks_melnikov_eq_variational_splitting`, and `ode_melnikov_eq_variational_splitting` (`Papers/arxiv_2604_13099/DeterministicMelnikov.lean`) omit the incompatible unit-pairing assumption.

### 3. Simple-Zero Condition $A^2 + B^2 \neq 0$ Without $\omega \neq 0$

- **Source location**: `KS-F11.tex`, Section 3.9 (lines 374–390), Section 7.1 (line 749), and Section 6, Table 4 (Parameters for Fig. 4, line 704: frequency range $0 \le \omega \le 2$).
- **Note**: Sections 3.9 and 7.1 state that the periodic Melnikov function $M(t_0) = A \cos(\omega t_0) + B \sin(\omega t_0)$ has simple zeros whenever $A^2 + B^2 \neq 0$, without excluding $\omega = 0$ (even though $\omega = 0$ lies inside Table 4's sweep $0 \le \omega \le 2$). At $\omega = 0$, $M(t_0) = A$ is constant and $\frac{dM}{dt_0} = 0$ identically, so $M$ has no simple zeros even when $A^2 + B^2 > 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2604_13099.harmonicMelnikov_not_hasSimpleZero_of_omega_zero` (`Papers/arxiv_2604_13099/DeterministicMelnikov.lean`).
  - `Papers.arxiv_2604_13099.periodicMelnikov_omega_zero_counterexample` (`Papers/arxiv_2604_13099/Counterexamples.lean`), instantiated on `KSHilbert 22` with Table 3's spatial forcing $G(x) = \sin(2\pi x / 22)$ and exponentially decaying $\psi(t, x) = \mathrm{sech}(t) G(x)$ at $\omega = 0$, proving $A > 0$, $B = 0$, $A^2 + B^2 \neq 0$, yet $M(t_0) = A \neq 0$ and $\frac{dM}{dt_0}(t_0) = 0$ for every $t_0 \in \mathbb{R}$.
- **Amended formalization**: `Papers.arxiv_2604_13099.harmonicMelnikov_hasSimpleZero_iff` and `Papers.arxiv_2604_13099.harmonicMelnikov_infinitely_many_simpleZeros` (`Papers/arxiv_2604_13099/DeterministicMelnikov.lean`) include the sharp condition $\omega \neq 0$.

### 4. Un-Conjugated Transpose $-J(t)^\top$ vs. Conjugate Transpose $-J(t)^*$ in Complex Fourier Galerkin Adjoint

- **Source location**: `KS-F11.tex`, Section 5.1 (line 551) and Section 5.3 (Eq. (31), lines 596–601).
- **Note**: Section 5.1 expands $u(x, t) = \sum_{k=-N}^{N} a_k(t) e^{ikqx}$ in complex Fourier modes, and Section 5.3 writes the Galerkin adjoint ODE as $\dot{\boldsymbol{\psi}} = -J(t)^\top \boldsymbol{\psi}$ rather than using the Hermitian conjugate transpose $\dot{\boldsymbol{\psi}} = -J(t)^* \boldsymbol{\psi}$. Under the $L^2([0, L])$ Parseval inner product $\langle \boldsymbol{\psi}, \mathbf{v} \rangle = L \sum_{k=-N}^N \overline{\psi_k} v_k$ (which coincides with $\int_0^L \psi(x) v(x)\,dx$ on real-valued trigonometric polynomials satisfying $a_{-k} = \overline{a_k}$), the adjoint of the complex Jacobian $J(t)$ is $J(t)^* = \overline{J(t)}^\top$, not $J(t)^\top$. Using $-J(t)^\top$ neither matches the Fourier projection of the PDE adjoint operator $\psi_{xx} + \psi_{xxxx} - u_h \psi_x$ nor preserves $\langle \boldsymbol{\psi}(t), \mathbf{v}(t) \rangle$ in time.
- **Lean counterexample**:
  - `Papers.arxiv_2604_13099.galerkin_transpose_counterexample` (`Papers/arxiv_2604_13099/Counterexamples.lean`) exhibits explicit real-mode states in `GalerkinState 1` on $[0, 2\pi]$ ($a_h$ representing $2\cos x$, $\psi_0$ representing $\sin x$, $v_0$ representing $1$), proves $\langle \psi_0, J(a_h) v_0 \rangle = 2\pi$ and $\langle J(a_h)^* \psi_0, v_0 \rangle = 2\pi$ whereas $\langle J(a_h)^\top \psi_0, v_0 \rangle = -2\pi$, and constructs global real-mode trajectories solving $\dot{v} = J(a_h) v$ and $\dot{\psi} = -J(a_h)^\top \psi$ for all $t \in \mathbb{R}$ along which $\langle \psi(t), v(t) \rangle = 4\pi t$ (with derivative $4\pi \neq 0$).
- **Amended formalization**: `Papers.arxiv_2604_13099.galerkinJacobianAdjoint`, `Papers.arxiv_2604_13099.galerkinInner_jacobian_eq`, `Papers.arxiv_2604_13099.isRealModes_galerkinJacobianAdjoint`, `Papers.arxiv_2604_13099.galerkinAdjoint_eq_pde_projection`, `Papers.arxiv_2604_13099.hasDerivAt_galerkinInner_of_adjoint`, and `Papers.arxiv_2604_13099.galerkinInner_const_of_adjoint` (`Papers/arxiv_2604_13099/Galerkin.lean`).

## Source & Attribution

- **Title**: *Melnikov Analysis of Deterministic and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation*
- **Author(s)**: Sumita Datta
- **Copyright**: Copyright © 2026 Sumita Datta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13099 (`arXiv:2604.13099v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Truthful Scope

This Lean 4 formalization covers the analytical, dynamical-systems, probabilistic, and Fourier spectral Galerkin theory of Sumita Datta's paper *Melnikov Analysis of Deterministic and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation* (`arXiv:2604.13099v1`, compiled LaTeX source `KS-F11.tex`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All paper-specific definitions, lemmas, theorems, and local instances reside inside `namespace Papers.arxiv_2604_13099`.

### Formalized Scope

- **Dynamical systems and Kuramoto--Sivashinsky (KS) PDE operators** (`KuramotoSivashinsky.lean`):
  - Stable/unstable invariant manifolds (`Flow.stableSet`, `Flow.unstableSet`) and homoclinic orbits (`IsHomoclinicOrbit`), with a concrete nontrivial Hilbert-space homoclinic flow witness (`cayleyHilbertFlow`, `cayleyHilbertOrbit`).
  - Periodic $L^2_{\mathrm{per}}([0, L]) = L^2(\mathbb{R}/L\mathbb{Z}, \mathbb{R})$ phase space `KSHilbert L`, nonlinear KS differential operator `ksOp`, Fréchet/Gâteaux linearization `ksLin`, and formal $L^2$-adjoint `ksAdjoint`.
  - Periodic integration by parts up to order 4, exact adjoint duality `inner_toKSHilbert_ksLin_eq_ksAdjoint`, bilinear $L^2$-conservation `ks_adjoint_inner_eq_const_L2`, and the repaired tangent-evolution equation `ks_tangent_evolution_pointwise`.
- **Deterministic Melnikov theory** (`DeterministicMelnikov.lean`):
  - Equilibrium spectral instability for real and complex positive-real-part eigenvalues.
  - Variational Melnikov splitting formula for general real Hilbert spaces (`melnikovFunctional_eq_variational_splitting`), perturbed manifold splitting (`hasDerivAt_perturbed_manifold_splitting`), the periodic KS PDE (`ks_melnikov_eq_variational_splitting`), and finite-dimensional ODEs (`ode_melnikov_eq_variational_splitting`).
  - Persistence of transverse intersections under small perturbations (`exists_perturbed_zero_of_simpleZero`).
  - Periodic forcing decomposition $M(t_0) = A \cos(\omega t_0) + B \sin(\omega t_0)$, amplitude bound, phase representation, repaired $\omega \neq 0$ simple-zero criterion (`harmonicMelnikov_hasSimpleZero_iff`), and existence of infinitely many simple zeros.
  - Exponential decay (`DecaysExponentially`), real-analytic ($C^\infty$) frequency dependence (`contDiff_infty_melnikovPeriodicA`, `contDiff_infty_melnikovPeriodicB`), finite-window convergence with quantitative exponential tail bounds (`tendsto_melnikovWindow`, `abs_melnikovWindow_sub_le_exp`), and a joint non-vacuity witness matching Table 3 (`L = 22`, `G(x) = sin(qx)`, `ω = 1/2`).
- **Stochastic Melnikov analysis** (`StochasticMelnikov.lean`):
  - Product measure `ksSpaceTimeMeasure L` on $\mathbb{R} \times \mathbb{R}/L\mathbb{Z}$ and scaled space-time white noise `IsScaledSpaceTimeWhiteNoise`, together with a canonical `[Nontrivial]` Gaussian path-space realization (`exists_isScaledSpaceTimeWhiteNoise_nontrivial`).
  - Stochastic Melnikov process `stochasticMelnikov`, zero expectation, exact variance $D \int_{-\infty}^{\infty} \|\psi(t)\|_{L^2}^2\,dt$, stationary covariance, Gaussian pushforward law and density, $\sqrt{D}$ RMS scaling, and probability-1 splitting (`stochasticMelnikov_ne_zero_measure_eq_one`) for $D > 0$.
  - Time-discretized approximation `discreteStochasticMelnikov`, discrete variance formula, and Riemann-sum variance convergence (`tendsto_riemannSum_variance`), plus a joint witness matching Table 5 (`L = 22`, `D = 0.02`).
- **Fourier Galerkin spectral truncation** (`Galerkin.lean`):
  - Symmetric mode index `GalerkinMode N` (`[-N, N]`), complex phase space `GalerkinState N`, Parseval identity `galerkinParseval`, exact projection of the KS PDE (`galerkinProjection_ksComplexEval`), reality-subspace invariance `IsRealModes`, and mean-zero conservation.
  - Fréchet Jacobian `galerkinJacobian`, repaired Hermitian conjugate-transpose adjoint `galerkinJacobianAdjoint` (`-J*`), un-conjugated transpose `galerkinJacobianTranspose` (`-Jᵀ`), exact PDE adjoint projection identity, and inner-product conservation (`galerkinInner_const_of_adjoint`).
- **Formalization notes counterexamples** (`Counterexamples.lean`):
  - Formal impossibility theorems and explicit Duffing, `KSHilbert 22`, and `GalerkinState 1` counterexamples verifying the four statement discrepancies listed in `## Formalization Notes`.

### Out-of-Scope Boundaries

The source paper also discusses several analytical existence results and numerical experiments that are **not** formalized here:

- Global PDE well-posedness and invariant-manifold persistence theorems for the forced Kuramoto--Sivashinsky equation in function spaces (cited from the PDE/semiflow literature in Sections 1 and 3.4); the variational formulas here assume smooth PDE/ODE curves satisfying the linearized and adjoint equations.
- Existence of a non-constant homoclinic orbit for the unperturbed Kuramoto--Sivashinsky equation on $L = 22$ (obtained via numerical shooting in Sections 5.2 and 6, and listed as an open rigorous direction in Section 8).
- Construction of Smale horseshoes and symbolic dynamics from transverse homoclinic intersections (Sections 1, 2.5, 3.6, and Appendix A.5).
- Numerical ETDRK4 time-stepping trajectories, Monte Carlo ensemble histograms, Lyapunov exponent calculations, and plots (Sections 5.2, 5.6, 6 Tables 1--6, and Section 7), although the analytical Galerkin projection, finite-window error bounds, Riemann-sum variance convergence, and parameter-domain witnesses for Tables 1, 3, and 5 are formalized.

## Section-to-Module Mapping

| Source section (`KS-F11.tex`) | Topic | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1, 2.3--2.4 | Invariant manifolds and homoclinic orbits | `KuramotoSivashinsky.lean` | `IsHomoclinicOrbit`, `.mem_stableSet_inter_unstableSet`, `.fixed`, `cayleyHilbertFlow` |
| Section 2.2 | Equilibrium spectral instability | `DeterministicMelnikov.lean` | `linearized_unstable_of_pos_eigenvalue`, `linearized_unstable_of_pos_eigenvalue_complex` |
| Section 3.1--3.3, App. B.1--B.4 | KS phase space, linearization, adjoint, IBP, conservation | `KuramotoSivashinsky.lean` | `KSHilbert`, `ksOp`, `ksLin`, `ksAdjoint`, `hasDerivAt_toKSHilbert_ksOp`, `inner_toKSHilbert_ksLin_eq_ksAdjoint`, `ks_adjoint_inner_eq_const_L2` |
| App. B.5 (repaired) | Repaired tangent evolution & counterexample | `KuramotoSivashinsky.lean`, `Counterexamples.lean` | `hasDerivAt_deriv_of_hasDerivAt_comp`, `ks_tangent_evolution_pointwise`, `homoclinic_tangent_in_kernel_implies_const`, `duffing_homoclinic_tangent_counterexample` |
| Section 3.4--3.5, App. A | Variational Melnikov functional & splitting | `DeterministicMelnikov.lean` | `melnikovFunctional`, `melnikovFunctional_eq_variational_splitting`, `hasDerivAt_perturbed_manifold_splitting`, `ks_melnikov_eq_variational_splitting`, `ode_melnikov_eq_variational_splitting` |
| Section 3.6, App. A.5 | Transverse intersection persistence | `DeterministicMelnikov.lean` | `HasSimpleZero`, `exists_perturbed_zero_of_simpleZero` |
| Sections 3.7--3.9, 7.1, Table 4 | Periodic forcing decomposition & repaired `ω ≠ 0` simple-zero criterion | `DeterministicMelnikov.lean`, `Counterexamples.lean` | `melnikovPeriodicA`, `melnikovPeriodicB`, `melnikovFunctional_periodic`, `harmonicMelnikov_hasSimpleZero_iff`, `harmonicMelnikov_infinitely_many_simpleZeros`, `periodicMelnikov_omega_zero_counterexample` |
| Section 3.10, 7.2 | Exponential decay and smooth frequency dependence | `DeterministicMelnikov.lean` | `DecaysExponentially`, `hasDerivAt_melnikovPeriodicA`, `hasDerivAt_melnikovPeriodicB`, `contDiff_infty_melnikovPeriodicA`, `contDiff_infty_melnikovPeriodicB` |
| Section 4, 7.3 | Space-time white noise, stochastic Melnikov moments, density, splitting w.p. 1 | `StochasticMelnikov.lean` | `ksSpaceTimeMeasure`, `IsScaledSpaceTimeWhiteNoise`, `exists_isScaledSpaceTimeWhiteNoise_nontrivial`, `stochasticMelnikov`, `stochasticMelnikov_variance_eq`, `stochasticMelnikov_hasLaw`, `stochasticMelnikov_rms_eq`, `stochasticMelnikov_ne_zero_measure_eq_one` |
| Sections 5.1--5.3 | Fourier Galerkin truncation, Jacobian, conjugate-transpose adjoint | `Galerkin.lean`, `Counterexamples.lean` | `GalerkinMode`, `GalerkinState`, `galerkinParseval`, `galerkinProjection_ksComplexEval`, `isRealModes_galerkinRHS`, `galerkinJacobian`, `galerkinJacobianAdjoint`, `galerkinInner_const_of_adjoint`, `galerkin_transpose_counterexample` |
| Section 5.4 | Finite-window Melnikov convergence & tail bound | `DeterministicMelnikov.lean` | `melnikovWindow`, `tendsto_melnikovWindow`, `abs_melnikovWindow_sub_le_exp` |
| Section 5.5 | Discrete stochastic Melnikov & Riemann-sum variance convergence | `StochasticMelnikov.lean` | `discreteStochasticMelnikov`, `discreteStochasticMelnikov_variance_eq`, `tendsto_riemannSum_variance` |
| Section 6 (Tables 1, 3, 5) | Joint parameter-domain non-vacuity witnesses (`L = 22`, `ω = 1/2`, `D = 0.02`) | `DeterministicMelnikov.lean`, `StochasticMelnikov.lean` | `table3_melnikov_witness`, `table5_stochastic_melnikov_witness`, `table5_riemannSum_variance_tendsto` |

## Verification

Build and check the umbrella module and all submodules in Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_13099
lake exe axioms --module Papers.arxiv_2604_13099
```
