# Formalization of arXiv:2610.07236v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural Network Potentials"** (`arXiv:2610.07236v1`) by Gonzalo G. de Diego and Georg Stadler.

## Source & Attribution

- **Title**: *Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural Network Potentials*
- **Author(s)**: Gonzalo G. de Diego, Georg Stadler
- **Copyright**: Copyright © 2026 Gonzalo G. de Diego, Georg Stadler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07236 (`arXiv:2610.07236v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies PDE-constrained function inversion for learning complex fluid constitutive laws from indirect velocity snapshots by parameterizing a scalar local dissipation potential $j(\alpha, \beta)$ via even input-convex neural networks (ICNNEs). Convexity, evenness in the shear invariant $\beta$, and vanishing gradient at the origin ensure frame-indifference, thermodynamic dissipativity, and convexity of the global dissipation functional $\mathcal{J}$, yielding well-posed forward variational problems.

All Lean 4 declarations are placed inside `namespace Papers.arxiv_2610_07236` and exported through `Papers/arxiv_2610_07236.lean`. All theoretical statements, constitutive identities, neural architecture properties, and analytical fluid models (compressible Navier–Stokes, regularized Herschel–Bulkley, and Hibler's viscous-plastic sea-ice model) are formalized; the empirical PyTorch/Firedrake finite-element experiments, training curves, and DEM benchmark tables in Section 4 are computational illustrations outside the formal theorem statements.

## Module Structure

- `Papers/arxiv_2610_07236.lean` — Umbrella import module re-exporting all submodules.
- `Papers/arxiv_2610_07236/FrameIndifference.lean` — 2D symmetric and orthogonal matrix invariants $(\alpha, \beta)$, principal invariant bijection on $\{(\alpha, \delta) \in \mathbb{R}^2 : \delta \le \alpha^2 / 4\}$, 2D Rivlin–Ericksen representation theorem (`thm:isotropy`), bulk/shear viscosity characterization (`eq:representation_of_C`), and dissipativity equivalence (`eq:dissipative_visc`).
- `Papers/arxiv_2610_07236/WellPosedness.lean` — Reflexivity of finite products and closed subspaces of vector-valued Sobolev spaces $W^{1,r}(\Omega; \mathbb{R}^d)$ for $r > 1$, sequential coercivity equivalence, and the direct-method existence and uniqueness theorem (`thm:well-posed`, with lower semicontinuity hypothesis).
- `Papers/arxiv_2610_07236/DissipationPotential.lean` — Local potential derivatives, stress-potential relations (`eq:relationship_j_viscosity_2`, `eq:viscous_stresses_j`), dissipativity of potential stresses (`eq:dissipative_visc_j`), integral dissipation functional $\mathcal{J}$ (`eq:dissipation_potential`) on `TauCeti.PDE.SobolevH1Vec`, convexity, and `thm:properties_j`.
- `Papers/arxiv_2610_07236/DissipationDifferentiability.lean` — Pointwise Fréchet differentiability of the integral dissipation functional $\mathcal{J}$ on $H^1(\Omega; \mathbb{R}^2)$ (and global continuity of the local potential stress $\mathcal{C}(\mathbf{D}\mathbf{u})$) for $C^1$ local potentials with $\partial_\beta j(\alpha, 0) = 0$ and linear derivative growth.
- `Papers/arxiv_2610_07236/StokesVariational.lean` — Energy functional $\mathcal{F}$ (`eq:condition_on_F`), first variation (`eq:first_variation_energy`), equivalence between critical points $\langle \mathcal{F}'(u), v \rangle = 0$ and the weak Stokes equation (`eq:weak_form_stokes`), incompressible specialization, depth-integrated sea-ice ocean/atmosphere drag potential Fréchet derivative (`eq:sea_ice_force_potential`, `eq:drag_forces`), and concentration advection equivalence (`eq:advection_A`).
- `Papers/arxiv_2610_07236/ICNNEArchitecture.lean` — Softplus input-convex neural networks (convexity, $C^\infty$ smoothness, Lipschitz and linear growth bounds), ICNNE $\beta$-symmetrization (`eq:null_derivative_evenness`), monotonicity in $\beta \ge 0$, origin gradient penalty (`eq:penalty`), concentration scaling, snapshot misfit loss (`eq:minimization`, `eq:loss`), squared-invariant shear-thickening restriction (`subsubsec:beta_squared_form`), and regularized invariant $\beta_\epsilon$.
- `Papers/arxiv_2610_07236/NewtonianStokes.lean` — Compressible Newtonian quadratic potential (`eq:newtonian_quadratic_potential`), Korn + Poincaré coercivity, strict convexity, unique solvability on $H^1_0(\Omega; \mathbb{R}^2)$, and unconditional non-degenerate joint-hypothesis witnesses on the unit disk $B(0, 1) \subset \mathbb{R}^2$.
- `Papers/arxiv_2610_07236/NonNewtonianModels.lean` — Regularized Herschel–Bulkley yield-stress fluid (`eq:hb_potential`, `eq:hb_effective_visc`), Hibler's viscous-plastic sea-ice model (`eq:vp_potential`, `eq:pressure_vp`), and an unconditional non-degenerate instantiation of `thm:properties_j` for Hibler's model.
- `Papers/arxiv_2610_07236/SharpnessCounterexamples.lean` — Formal counterexamples demonstrating the necessity of three technical side conditions omitted in `arXiv:2610.07236v1` (see `## Formalization Notes`).

## Paper-to-Lean Mapping

| Paper Reference (`arXiv:2610.07236v1`) | Lean Declaration (`Papers.arxiv_2610_07236.*`) |
| --- | --- |
| Eq. (2.2) (`eq:representation_of_C`) | `viscosityStress`, `exists_viscosity_repr_of_isRotationallyInvariant` |
| Eq. (2.3) (`eq:invariants`) | `alphaInv`, `betaInv` |
| Eq. (2.4) (`eq:dissipative_visc`) | `dissipative_viscosityStress_iff` |
| Eq. (2.5) (`eq:dissipation_potential`) | `dissipationPotential` |
| Eq. (2.6) (`eq:condition_on_F`) | `stokesEnergy` |
| Eqs. (2.7)–(2.8) (`eq:weak_form_stokes`, `eq:first_variation_energy`) | `hasFDerivAt_stokesEnergy`, `stokesEnergy_first_variation_eq`, `stokesEnergy_critical_iff_weak_stokes` |
| Eqs. (2.9)–(2.10) (`eq:relationship_j_viscosity_2`, `eq:viscous_stresses_j`) | `potentialBulkViscosity_mul_alpha`, `potentialShearViscosity_mul_four_beta`, `potentialStress_eq_viscosityStress` |
| Theorem 2.1 (`thm:well-posed`) | `exists_minimizer_of_convex_coercive`, `existsUnique_minimizer_of_strictConvex_coercive`, `exists_minimizer_of_convex_continuous_coercive` |
| Theorem 2.2 (`thm:properties_j`) | `thm_properties_j`, `dissipative_potentialStress`, `convexOn_dissipationPotential` |
| Section 2.4.1 (`subsubsec:incompressible`) | `incompressibleDissipationPotential`, `dissipationPotential_eq_incompressible_of_div_eq_zero` |
| Eqs. (2.14)–(2.16) (`eq:drag_forces`, `eq:sea_ice_force_potential`, `eq:advection_A`) | `oceanDragVec`, `atmosDragVec`, `seaIceForcePotential`, `hasFDerivAt_seaIceForcePotential`, `concentration_advection_iff_mass_conservation` |
| Eqs. (3.1)–(3.3) (`eq:minimization`, `eq:null_derivative_evenness`, `eq:penalty`) | `snapshotMisfitLoss`, `symmetrizeBeta`, `ICNNE.eval`, `hasDerivAt_symmetrizeBeta_snd_zero`, `monotoneOn_symmetrizeBeta_snd`, `icnne_eval_properties`, `originAlphaPenalty`, `originAlphaPenalty_symmetrizeBeta_eq_zero_iff` |
| Eq. (3.4) (`subsubsec:beta_squared_form`, `eq:viscous_stresses_j_alternative`) | `squaredInvariantStress`, `squaredInvariantShearVisc`, `monotoneOn_squaredInvariantShearVisc` |
| Section 3.4 ($\beta_\epsilon$) | `betaReg`, `convexOn_betaReg`, `contDiff_betaReg`, `betaReg_conj_orthogonal` |
| Section 4 (`scaledPotential`, `eq:loss`) | `scaledPotential`, `scaledPotential_preserves_structure`, `snapshotMisfitLoss_eq_zero_iff` |
| Section 4.1 (`eq:newtonian_quadratic_potential`) | `newtonianPotential`, `existsUnique_minimizer_stokesNewtonianH10`, `witness_newtonian_thm_properties_j_and_fderiv`, `witness_newtonian_stokes_wellPosed` |
| Section 4.2 (`eq:hb_potential`, `eq:hb_effective_visc`) | `hbPotential`, `hbEffectiveVisc`, `contDiff_hbPotential`, `convexOn_hbPotential_abs`, `strictAntiOn_hbEffectiveVisc_shearThinning` |
| Section 4.3 (`eq:vp_potential`, `eq:pressure_vp`) | `vpPressure`, `vpPotential`, `vpBulkVisc`, `vpShearVisc`, `contDiff_vpPotential`, `fderiv_vpPotential_zero`, `convexOn_vpPotential`, `monotoneOn_beta_vpPotential`, `witness_vp_thm_properties_j` |
| Appendix A, Theorem A.1 (`thm:isotropy`) | `IsRotationallyInvariant`, `isRotationallyInvariant_iff_exists_scalar_repr`, `isRotationallyInvariant_subtype_iff` |
| Appendix A invariant bijection & viscosity representation | `principalInvariantsEquiv`, `exists_symm_with_invariants`, `exists_viscosity_repr_of_isRotationallyInvariant`, `exists_viscosity_repr_with_limit_of_isRotationallyInvariant` |

## Formalization Notes

Three minor statements in `arXiv:2610.07236v1` omit technical side conditions needed for the stated conclusions to hold in full generality; for each, we commit both a counterexample under all standing hypotheses in `Papers/arxiv_2610_07236/SharpnessCounterexamples.lean` and the sharp repaired theorem:

1. **Lower semicontinuity in Theorem 2.1 (`thm:well-posed`, `main.tex:263-265`, `arXiv:2610.07236v1`)**: Theorem 2.1 states existence of a minimizer assuming only convexity and sequential coercivity of $\mathcal{F} : V \to \mathbb{R}$ on a closed subspace $V \subseteq W^{1,r}(\Omega)$ ($r > 1$). Without lower semicontinuity (or continuity/differentiability, as in `main.tex:228` and Evans §8.2), an unbounded discontinuous linear functional $\ell$ on the infinite-dimensional space $W^{1,2}(B(0,1))$ yields $\mathcal{F}(u) = \|u\|^2 + |\ell(u) - 1|$, which is strictly convex and sequentially coercive yet attains no minimizer (`Papers.arxiv_2610_07236.counterexample_wellPosed_without_lsc`). The sharp repaired statements add `LowerSemicontinuous F` (with `Continuous` and `Differentiable` specializations) in `Papers.arxiv_2610_07236.exists_minimizer_of_convex_coercive` and `Papers.arxiv_2610_07236.existsUnique_minimizer_of_strictConvex_coercive` (`WellPosedness.lean`).
2. **Realizable domain of the principal-invariant bijection (`subapp:frame_indifference`, `main.tex:787-797`, `arXiv:2610.07236v1`)**: Appendix A states that $(\mathrm{tr}\,\mathbf{A}, \det\mathbf{A}) \mapsto (\mathrm{tr}\,\mathbf{A}, |\mathrm{dev}\,\mathbf{A}|)$ is bijective from $\mathbb{R}^2$ into $\mathbb{R} \times \mathbb{R}_{\ge 0}$. For every real symmetric $2 \times 2$ matrix $\mathbf{A} \in \mathbb{S}_2$, $\det\mathbf{A} \le \frac{1}{4}(\mathrm{tr}\,\mathbf{A})^2$, so pairs with $\delta > \frac{1}{4}\alpha^2$ (e.g., $(0, 1)$) are not realized (`Papers.arxiv_2610_07236.counterexample_principalInvariants_not_onto_R2`, `Papers.arxiv_2610_07236.counterexample_principalInvariants_witness_01`). The sharp repair restricts the domain to $\{(\alpha, \delta) \in \mathbb{R}^2 : \delta \le \frac{1}{4}\alpha^2\}$ in `Papers.arxiv_2610_07236.principalInvariantsEquiv` (`FrameIndifference.lean`).
3. **Vanishing at $\alpha = 0$ in the viscosity characterization (`subapp:frame_indifference`, `main.tex:799-805`, `arXiv:2610.07236v1`)**: Appendix A states that existence of the punctured limit $\lim_{\alpha \to 0} \psi_1(\alpha, \beta)/\alpha \in \mathbb{R}$ suffices to represent any rotationally invariant constitutive law in terms of bulk and shear viscosities $\zeta, \eta$. Without $\psi_1(0, \beta) = 0$ (implied by continuity at $\alpha = 0$), the discontinuous rotationally invariant law $\mathcal{C}_{\mathrm{jump}}(\mathbf{A}) = \mathbf{1}_{\{\mathrm{tr}\,\mathbf{A}=0\}}\mathbf{I}$ satisfies $\lim_{\alpha \to 0}\psi_1(\alpha, \beta)/\alpha = 0$ yet admits no $(\zeta, \eta)$ representation (`Papers.arxiv_2610_07236.counterexample_viscosity_repr_without_vanishing`). The sharp repairs add $\psi_1(0, -\beta^2) = 0$ in `Papers.arxiv_2610_07236.exists_viscosity_repr_of_isRotationallyInvariant` (pure representation) and combine both $\psi_1(0, -\beta^2) = 0$ and existence of $\lim_{\alpha \to 0} \psi_1(\alpha, \frac{1}{4}\alpha^2 - \beta^2)/\alpha$ to construct the limit-extended bulk viscosity $\zeta$ across $\alpha = 0$ in `Papers.arxiv_2610_07236.exists_viscosity_repr_with_limit_of_isRotationallyInvariant` (`FrameIndifference.lean`).
