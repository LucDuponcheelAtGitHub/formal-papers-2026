# Formalization of *Beyond PINNs: A Unified Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE Solvers* (`arXiv:2609.20641v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical definitions, variational identities, and derivations in `arXiv:2609.20641v1` hold as stated under the paper's standing regularity and ellipticity assumptions.

## Source & Attribution

- **Title**: *Beyond PINNs: A Unified Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE Solvers*
- **Authors**: Nilo Schwencke and Roland Maier
- **Source**: https://arxiv.org/abs/2609.20641 (`arXiv:2609.20641v1`, `math.NA`, submitted 17 September 2026)
- **Copyright**: Copyright © 2026 Nilo Schwencke, Roland Maier (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the original work is provided as-is and as-available, without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_20641.lean` and `Papers/arxiv_2609_20641/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2609.20641v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by the original authors or licensors.

## Mathematical Scope

All formalized definitions, constructions, and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven conjectures or external axiomatized pillars:

1. **Functional Gauss--Newton and Petrov--Galerkin Equivalence (Sections 2--3)**:
   - Operator boundary value problems $(D, B)$, the $(D, B)$ inner product and its joint-nullspace Hilbert quotient, parametric models $v : \mathbb{R}^p \to \mathcal{H}$, tangent spaces $T_\theta \mathcal{M}_v$, compound models $\Gamma^{\mathcal{F}} = \mathcal{F} \circ v$, linear Galerkin/Petrov--Galerkin discretizations, multi-layer perceptron architectures (`MLPArchitecture`) with locally Lipschitz activations and $C^1$ parameter maps into $C^0(\Omega; \mathbb{R}^{l_L})$, concrete $\tanh$-MLP parameter-dependent tangent spaces, and functional/collocation PINN losses.
   - Finite-dimensional Gauss--Newton linearization, normal equations, orthogonal range projection, and unique minimum-norm Moore--Penrose updates $\xi_\theta^{\mathrm{GN}} = J_\theta^\dagger b_\theta$.
   - Discretized functional Gauss--Newton systems on the extended tangent space $\overline{T_\theta \mathcal{M}_v} = \mathrm{span}\{r_\theta\} + T_\theta \mathcal{M}_v$ ($\dim \le p + 1$), equivalence with Petrov--Galerkin testing under bilinear pairings, unique Riesz representers on $\overline{T_\theta \mathcal{M}_v}$, global observation compound models, Lax--Milgram weak elliptic isomorphisms $\mathfrak{L}_A : H_0^1(\Omega) \simeq_L H^{-1}(\Omega)$, local Green sections, general weak test families, and global Green lifts instantiated on `TauCeti.W1p0`.
2. **Projected Hybrid Finite Element--Neural Method (Section 4)**:
   - Energy-orthogonal projection $\mathfrak{P}_n^a$, complementary projection $\mathfrak{Q}_n^a = I - \mathfrak{P}_n^a$, direct-sum decomposition $V = V_n \oplus V_n^{\perp, a}$, projected hybrid model $v_{\theta, n} = u_n + \mathfrak{Q}_n^a v_\theta = v_\theta + z_{n, \theta}$, exact variational satisfaction on $V_n$ for all neural parameters $\theta$, tangent inclusion in $V_n^{\perp, a}$, projected Petrov--Galerkin update reduction onto $\widetilde{\mathfrak{z}}_i = \mathfrak{Q}_n^a \mathfrak{z}_i$, shared finite-dimensional stiffness-matrix characterizations, and non-degenerate inhabitation on $H_0^1(\Omega)$ over open balls in $\mathbb{R}^{d+1}$.
3. **Analytical Benchmark Identities and Classical Specializations (Section 5 & Appendix A)**:
   - Exact 1D smooth Neumann PDE benchmarks, the $H^1(-1, 1)$ reproducing property and weak-residual integration-by-parts formula for the Neumann Green kernel, first and second variations of the Deep Ritz and Energy Natural Gradient functionals, uniform ellipticity bounds for the multiscale diffusion coefficient, $C^1$ regularity and second-derivative jump of the jump-forcing profile, the $H_0^1(0, 1)$ Green kernel reproducing identity, the 2D distributional line-source weak Green identity, and vanishing of piecewise-affine $C^1$ homogeneous-Dirichlet compensators ($V_n \cap C^1([0, 1]) = \{0\}$).
   - Recovery of natural gradient, RKHS kernel interpolation, empirical natural gradient, pointwise PINN collocation, supervised observational data augmentation, parameter- and residual-side sketching, functional ridge regularization, and SVD cutoff and ridge Gauss--Newton updates.

*Scope boundary*: Empirical floating-point error medians, convergence plots, and wall-clock runtime measurements in Section 5 (`Tables 1--3` and `Figures 5.1--5.5`) are numerical experiments and are not formal theorem targets.

## Module Overview

| Paper section (`arXiv:2609.20641v1`) | Lean module | Summary |
|:--- |:--- |:--- |
| §§2.2--2.3, §§3.2--3.3 (foundations) | `Papers/arxiv_2609_20641/Basic.lean` | Parametric models, differentials, tangent and extended tangent spaces, linear Galerkin/Petrov--Galerkin models, Lax--Milgram weak operator equivalences, Green lifts, and `TauCeti.W1p0` elliptic specialization |
| §§2.1, 2.4, 2.5 | `Papers/arxiv_2609_20641/NeuralPINN.lean` | Strong BVP inner product and nullspace Hilbert quotient, `MLPArchitecture` realization in $C^0(\Omega; \mathbb{R}^{l_L})$, concrete $\tanh$ MLP with parameter-dependent tangent spaces, and functional/collocation PINN losses |
| §§3.1--3.3 | `Papers/arxiv_2609_20641/GaussNewton.lean` | Finite-dimensional and measurement-discretized functional Gauss--Newton, Moore--Penrose minimum-norm updates, Petrov--Galerkin equivalence, Riesz representers, local Green sections, and weak elliptic residuals/Jacobians |
| §§4.1--4.3, §5.2.4 | `Papers/arxiv_2609_20641/HybridMethod.lean` | Energy-orthogonal decomposition $V_n \oplus V_n^{\perp, a}$, projected hybrid model and FEM compensator, projected Petrov--Galerkin reduction, stiffness realization, open-ball $H_0^1(\Omega)$ non-vacuity, and smooth compensator vanishing |
| §5.1.1--5.1.2, §5.2 | `Papers/arxiv_2609_20641/Benchmarks.lean` | Neumann and Dirichlet 1D Green reproducing kernels, weak-residual integration by parts, Deep Ritz and Energy NG variations, multiscale/jump-forcing/line-source PDE benchmarks, and $V_n \cap C^1([0, 1]) = \{0\}$ |
| §5.1.3, Appendix A | `Papers/arxiv_2609_20641/ClassicalMethods.lean` | Natural gradient, RKHS kernel interpolation, empirical natural gradient, pointwise collocation, data augmentation, sketching, functional ridge augmentation, and SVD cutoff/ridge Gauss--Newton solvers |
| Umbrella | `Papers/arxiv_2609_20641.lean` | Re-exports all modules of `arXiv:2609.20641v1` |
