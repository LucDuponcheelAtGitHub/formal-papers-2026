# Self-Similar Singularity of the Euler Equations on $\mathbb{R}^3$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytic and symbolic framework of `arXiv:2609.10867v2` in namespace
`Papers.arxiv_2609_10867`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Title**: *Self-Similar Singularity of the Euler Equations on $\mathbb{R}^3$*
- **Author(s)**: Adarsh Ganeshram, Valentin Duruisseaux, Anima Anandkumar
- **Source**: https://arxiv.org/abs/2609.10867 (`arXiv:2609.10867v2`, 2026-09-24)

None.

## Source & Attribution

- **Title**: *Self-Similar Singularity of the Euler Equations on $\mathbb{R}^3$*
- **Author(s)**: Adarsh Ganeshram, Valentin Duruisseaux, Anima Anandkumar
- **Copyright**: Copyright © 2026 Adarsh Ganeshram, Valentin Duruisseaux, Anima Anandkumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10867 (`arXiv:2609.10867v2`, submitted 2026-09-24); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, operator decompositions, differential and integral identities, and
theorems in `Papers/arxiv_2609_10867/` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no custom axioms or external megatheorems.

In fidelity to `arXiv:2609.10867v2`, the scope reflects the exact division between symbolic/analytic
reductions proved in the preprint and quantitative numerical tasks deferred by the authors:

- **Conditional nonlinear stability framework**: `euler_stability_ode`, `single_radius_stability`,
  `single_radius_stability_closed`, `single_radius_stability_of_pde_evol`, and
  `two_radii_stability` establish forward invariance of the
  full weighted energy ball $\{\mathfrak{E}_k < \delta_*\}$ and the two-radii target region
  $\{\mathfrak{E}_0 < \delta_0,\; \mathfrak{H}_k < \delta_k\}$ conditionally on certified low-order
  and high-order linear, cubic nonlinear, and PDE residual bounds satisfying the closing condition
  $\Lambda_3 \delta_* + \Lambda_{\mathcal{R}} / \delta_* < \Lambda_{\mathrm{stab}}(\mu_k)$. In the
  source preprint, explicit derivations of the remaining non-matrix linear, elliptic, interpolation,
  and nonlinear constants are deferred to a separate companion stability manuscript, and rigorous
  enclosures for a specific fitted spline profile require external interval arithmetic.
- **Conditional physical blowup reconstruction**: `physical_blowup_of_signed_rate` proves that any
  admissible dynamically rescaled Euler trajectory defined for all rescaled times $t \ge 0$ at
  $\lambda = 1/2$ with a uniformly negative amplitude modulation rate $c_u(t) \le -\gamma_u < 0$
  and bounded translation rate $|C(t)| \le C_*$ reconstructs to a finite physical blowup time
  $T < \infty$ with $0 < T - \mathring{t}(t) \le e^{-\gamma_u t} / (\gamma_u \mathrm{s}_u(0))$,
  convergent physical center $\mathring{z}_c(t) \to \mathring{z}_*$, exponential axial vorticity
  growth $|\omega^z(0, \mathring{z}_c(t), \mathring{t}(t))| = 2|\bar u_0|\mathrm{s}_u(t) \to \infty$,
  $\|\tilde\omega(\cdot, \mathring{t}(t))\|_{L^\infty(\mathbb{R}^3)} \to \infty$, and no $C^1$
  spacetime continuation across $((0, 0, \mathring{z}_*), T)$. Local well-posedness and rescaled-time
  continuation are noted in the preprint as separate requirements outside the reconstruction step.
- **Computational discovery and numerical evaluations**: Physics-informed neural network (PINN)
  training heuristics, collocation sampling, numerical spline-fitting experiments and plots
  (`main_short_version.tex` Section 2; `main_supplemental.tex` Section 2 and Section 5.4), and
  floating-point or `Julia`/`Arb` interval evaluations of finite-box eigenvalues and residuals are
  empirical/computational components not represented as analytic theorems.

## Module Mapping

| Module | Source sections (`arXiv:2609.10867v2`) | Principal formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_10867/AxisymmetricScaling.lean` | Short Sec. 1.1; Supp. Secs. 1.1, 3.2.2, 5.1, 10, 14 | Hou–Luo axisymmetric variables, 3D cylindrical curl on and off the symmetry axis, axis-regular elliptic operator $\mathcal{E} = \partial_r^2 + \frac{3}{r}\partial_r + \partial_z^2$, convection-varied and Euler equations, and $(\eta, \alpha)$ scaling symmetries showing equal scaling of $\omega$ and $\nabla_{r,z} u$ |
| `Papers/arxiv_2609_10867/WeightedEnergy.lean` | Short Secs. 3.3–3.4; Supp. Secs. 3.3, 3.4.1, 3.6, 3.7.2 | Meridional half-plane weighted $L^2$ inner products and norms, Cauchy–Schwarz bounds, iterated bivariate derivatives, origin-compensated weights $\Phi_{i,k} = 1 + (r^2 + z^2)^k \Phi_i$, energies $\mathfrak{E}_0, \mathfrak{H}_k, \mathfrak{E}_k$, two-radii containment, polar-coordinate local integrability of singular weights $\rho^{-p}$ ($p < 1$), residual pairing bounds, and exponential differential energy decay |
| `Papers/arxiv_2609_10867/DynamicRescaling.lean` | Short Secs. 1.2, 1.3, 3.1; Supp. Secs. 1.2, 1.3, 2.3, 3.1, 5.2, 5.3, 6–9 | Backward self-similar traveling-wave ansatz and profile equations, kinetic energy scaling and finite-energy exponent bound $\lambda \ge 2/5$, dynamic rescaling equations and steady-state correspondence, and computational-domain $\sinh$ coordinate calculus |
| `Papers/arxiv_2609_10867/Linearization.lean` | Short Sec. 3.2; Supp. Secs. 2.3, 3.1, 3.2, 3.6, 5.3, 11 | Axial profile recentering to the meridional stagnation point, raw and recentered PDE residuals, exact linear-nonlinear-residual perturbation equations, spatial differentiation to scale-consistent variables $(\delta\omega, \partial_r\delta u, \partial_z\delta u)$, origin modulation formulas for $\delta C$ and $\delta c_u$, and closed linearized operator $\mathcal{L}_\nabla$ |
| `Papers/arxiv_2609_10867/LowOrderDamping.lean` | Short Sec. 3.8; Supp. Secs. 4.1–4.4, 12.1 | Real Hermitian largest-eigenvalue Rayleigh theory, 2D meridional half-plane weighted transport integration by parts, exact 28-term low-order operator split and symmetric $3 \times 3$ damping matrix $\mathbb{M}_{\mathcal{L}}$, analytic far-field tail closure across four radial continuation families, meridional fixed points, localized matrix splitting, and $L^\infty$/$L^2$ local concentration bounds |
| `Papers/arxiv_2609_10867/NonlinearStability.lean` | Short Secs. 3.5–3.7; Supp. Secs. 3.4–3.9, 13, 14 | Stability margin $\Lambda_{\mathrm{stab}}(\mu_k)$, optimal bootstrap radius equivalence $2\sqrt{\Lambda_3 \Lambda_{\mathcal{R}}} < \Lambda_{\mathrm{stab}}$, first-contact bootstrap ODE theorems, spacetime differentiation under the integral for $\mathfrak{E}_k^2$, single-radius and two-radii PDE stability theorems, modulation sign test, and finite-time physical blowup reconstruction |
| `Papers/arxiv_2609_10867/HighOrderLeibniz.lean` | Short Sec. 3.8; Supp. Secs. 4.5–4.7, 12.2 | Iterated bivariate Leibniz expansion on $\mathbb{R}^2$, first transport commutators, meridional fixed-point diagonal retention, and exact top-order linearized operator decomposition into transport, retained couplings, and remainders |
| `Papers/arxiv_2609_10867/HighOrderDamping.lean` | Short Secs. 3.7–3.9; Supp. Secs. 3.9, 4.7–4.8, 12.2 | Complete $3(k+1) \times 3(k+1)$ symmetric high-order damping matrix $\mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}$, origin weight-ratio regularity, matrix-level low/high compatibility, assembly of net linear constants, certificate gap functional $\mathcal{J}$, and smooth $k = 4$ strict damping witness |
| `Papers/arxiv_2609_10867.lean` | Paper umbrella | Re-exports all eight modules in `namespace Papers.arxiv_2609_10867` |

## Related formalizations

- **Companion Lean formalization (Adarsh Ganeshram, Valentin Duruisseaux, Anima Anandkumar)** ([https://github.com/lean-dojo/Euler](https://github.com/lean-dojo/Euler)) — Original Lean formalization referenced in arXiv:2609.10867; this Lean 4 package is an independent AI-generated formalization from the paper.
