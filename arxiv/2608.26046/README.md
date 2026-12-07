# A family of second order, linear, unconditionally stable methods for the Cahn-Hilliard-Navier-Stokes equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.26046` (submitted `2026-08-26`, `math.NA`; compiled source `CHNS_final.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A family of second order, linear, unconditionally stable methods for the Cahn-Hilliard-Navier-Stokes equations*
- **Author(s)**: Daozhi Han, Nan Jiang, Jonah H. Nissan, Sayantan Sarkar
- **Copyright**: Copyright © 2026 Daozhi Han, Nan Jiang, Jonah H. Nissan, Sayantan Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26046 (`arXiv:2608.26046v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized analytical content**:
  - **Continuous CHNS system & energy dissipation**: Ginzburg–Landau free energy, double-well bulk potential $F(\phi) = \frac{1}{4\eta^2}(\phi^2 - 1)^2$, chemical potential derivative $f(\phi)$ and auxiliary variable $q = \frac{1}{\eta^2}(\phi^2 - 1)$, classical CHNS PDE system with no-slip velocity and homogeneous Neumann phase/chemical-potential boundary conditions, continuous phase mass conservation, and continuous energy dissipation law.
  - **Three-level linear IMEX scheme (`\label{Algo-CHNS}`, `\eqref{CHNS1}`–`\eqref{CHNS5}`)**: Curvature-regularized interpolation $\mathcal{J}_{n+\theta}^\epsilon$, extrapolation $\mathcal{H}_{n+\theta}$, $\theta$-BDF divided difference operator, second-order Taylor consistency bounds, and both classical (`C²`/`C¹` Gauss–Green domain) and weak Sobolev ($W^{1,2}(\Omega) \times L^2(\Omega) \times V(\Omega)$ on bounded Lipschitz domains in $\mathbb{R}^d$, $1 \le d \le 3$) formulations.
  - **Unconditional long-time stability**: Symmetry and positive definiteness of $F \in \mathbb{R}^{n\times n}$ and $G \in \mathbb{R}^{2n\times 2n}$, Lemma `\label{lm:G-form}` (`\eqref{G1}`, `\eqref{G2}`), discrete phase mass conservation, step-level energy identities `\eqref{cpf1}`–`\eqref{cpf6}`, telescoping sum `\eqref{cpf7}`, recursion `\eqref{cpf8}`, and Theorem `\label{main-th}` (`unconditional_stability_classical` and `unconditional_stability_weak`) for all $N \ge 2$, $\Delta t > 0$, $\theta > 1/2$ (in particular $\theta \in (1/2, 1]$), $\varepsilon \ge 0$, $\nu > 0$, $M > 0$, $\lambda > 0$, and $\eta \ne 0$, together with intended-domain joint non-vacuity witnesses on $B(0, 1) \subseteq \mathbb{R}^3$ (`nonvacuous_IsClassicalCHNS`, `exists_nondegenerate_classical_scheme`, `exists_nondegenerate_weak_scheme`, `nonvacuous_unconditional_stability_classical`, `nonvacuous_unconditional_stability_weak`).
  - **Numerical benchmark definitions, exact identities, and buoyancy-coupled CHNS (`\label{nume}`, `\S 4.1`–`\S 4.6`)**: Method of Manufactured Solutions (MMS) profiles (`\eqref{eq:mms_u}`–`\eqref{eq:mms_phi}`, $\mu_{ex}$, divergence-freeness, and Dirichlet/Neumann boundary conditions on $[0, 1]^2$), temporal Cauchy convergence rate $r_{\Delta t} = \log_2(E_{\Delta t}/E_{\Delta t/2})$ and its exact value $2$ on quadratic error decay (`\S 4.2.1`), 2D vorticity and enstrophy (`\S 4.2.2`), spinodal decomposition initial profile (`\S 4.3`), square droplet initial profile (`\S 4.4`), lid-driven cavity diffuse interface and regularized top lid speed (`\S 4.5`), and Rayleigh–Taylor phase-interpolated density, perturbed interface curve, and the buoyancy-coupled CHNS PDE system (`IsClassicalBuoyancyCHNS`, mass conservation, hydrostatic balance `rt_hydrostatic_momentum_balance`, and joint non-vacuity `nonvacuous_IsClassicalBuoyancyCHNS`, `\S 4.6`).
- **Scope boundary**: Floating-point finite-element simulation runs, plots, and empirical convergence tables in Section `\label{nume}` (`Figures 1–9`, `Tables 1–2`) are computational experiments rather than mathematical theorems and are not executed numerically; similarly, the `Section 5 Conclusion` paragraph summarizes the theoretical estimates and empirical simulation runs formalized/documented in Sections 2–4.

## Module Map

All declarations live in `namespace Papers.arxiv_2608_26046` and are re-exported by `Papers/arxiv_2608_26046.lean`:

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2608_26046/DiscreteOperators.lean` | Temporal operators (`interpOp`, `extrapOp`, `bdfDiff`), $O(\Delta t^2)$ Taylor consistency, matrices $F, G$, discrete norms `fNormSq`, `gNormSq`, Lemma `\label{lm:G-form}`, inner-product telescoping, and `energy_stability_induction`. |
| `Papers/arxiv_2608_26046/GaussGreenIBP.lean` | Linearity of `gradient`, `Δ`, `fderivDivergence`; classical Gauss–Green cutoff theorems and the five CHNS PDE integration-by-parts identities; Sobolev $W^{1,2}(\Omega) \hookrightarrow L^4(\Omega)$ and $H^1_0(\Omega; \mathbb{R}^d) \hookrightarrow L^4(\Omega; \mathbb{R}^d)$ embeddings (`1 ≤ d ≤ 3`); MMS fields `mmsVel`, `mmsPressure`, `mmsPhi`. |
| `Papers/arxiv_2608_26046/CHNSModel.lean` | Double-well potential `bulkDoubleWell`, Ginzburg–Landau and physical energies, `IsClassicalCHNS` continuous mass conservation and energy dissipation law, semi-discrete schemes `IsChnsSchemeClassical` and `IsChnsSchemeWeak`, and discrete energy functionals. |
| `Papers/arxiv_2608_26046/ClassicalStepIdentities.lean` | Classical discrete phase mass conservation and step-level energy identities `\eqref{cpf1}`–`\eqref{cpf6}`. |
| `Papers/arxiv_2608_26046/ClassicalStability.lean` | Classical telescoping energy identity `\eqref{cpf7}` and Theorem `\label{main-th}` (`unconditional_stability_classical`). |
| `Papers/arxiv_2608_26046/WeakStepIdentities.lean` | Weak Sobolev discrete phase mass conservation and step-level variational energy identities `\eqref{cpf1}`–`\eqref{cpf6}`. |
| `Papers/arxiv_2608_26046/WeakStability.lean` | Weak Sobolev telescoping energy identity `\eqref{cpf7}` and Theorem `\label{main-th}` (`unconditional_stability_weak`). |
| `Papers/arxiv_2608_26046/Witnesses.lean` | Intended-domain joint non-vacuity witnesses on $B(0, 1) \subseteq \mathbb{R}^3$ for `IsClassicalCHNS`, `IsChnsSchemeClassical`, `IsChnsSchemeWeak`, `unconditional_stability_classical`, and `unconditional_stability_weak`, plus nontrivial solenoidal velocity existence. |
| `Papers/arxiv_2608_26046/Benchmarks.lean` | Section `\label{nume}` (`\S 4.1`–`\S 4.6`) benchmark definitions, exact analytical identities, and the buoyancy-coupled CHNS model (`IsClassicalBuoyancyCHNS`, `rt_hydrostatic_momentum_balance`, `nonvacuous_IsClassicalBuoyancyCHNS`). |

## Source Correspondence

| Compiled Source (`CHNS_final.tex`) | Lean Declaration(s) |
| :--- | :--- |
| `\label{eq:free_en}`, `\label{free_en}` (L131–149, L197–200): Ginzburg–Landau free energy $W(\phi, \nabla\phi)$ and double-well $F(\phi)$ | `bulkDoubleWell`, `bulkChemicalDeriv`, `auxChemFactor`, `ginzburgLandauEnergy`, `totalPhysicalEnergy` |
| `\label{eq:CHNS}` (L205–214): Matched-density CHNS PDE system and boundary conditions | `IsClassicalCHNS`, `nonvacuous_IsClassicalCHNS` |
| `\label{eq:en_law}`, `\label{en_law}` (L151–167, L216–218): Continuous phase mass conservation and energy dissipation law | `IsClassicalCHNS.integral_phase_timeDeriv_eq_zero`, `IsClassicalCHNS.energy_dissipation_law` |
| `\S 2.2` (L225–233): Interpolation $\mathcal{J}_{n+\theta}^\epsilon$, extrapolation $\mathcal{H}_{n+\theta}$, and $\theta$-BDF operators | `interpOp`, `extrapOp`, `bdfDiff`, `interpOpSeq`, `extrapOpSeq`, `bdfDiffSeq`, `norm_interpOp_sub_le`, `norm_extrapOp_sub_le`, `norm_bdfDiff_div_dt_sub_deriv_le` |
| Algorithm `\label{Algo-CHNS}`, `\eqref{CHNS1}`–`\eqref{CHNS5}` (L237–253): Three-level linear IMEX scheme | `IsChnsSchemeStepClassical`, `IsChnsSchemeClassical`, `IsChnsSchemeStepWeak`, `IsChnsSchemeWeak`, `exists_nondegenerate_classical_scheme`, `exists_nondegenerate_weak_scheme` |
| `\S 3` (L257–276): Matrices $F \in \mathbb{R}^{n\times n}$, $G \in \mathbb{R}^{2n\times 2n}$, and $F$/$G$-norms | `coeffF`, `matF`, `matG2`, `matG`, `isPosDef_matF`, `isPosDef_matG2`, `isPosDef_matG`, `fNormSq`, `gNormSq`, `not_exists_neg_gNormSq` |
| Lemma `\label{lm:G-form}`, `\eqref{G1}`, `\eqref{G2}` (L277–300): $G$-norm algebraic identities and bounds | `lm_G_form_eq`, `lm_G_form_eq_and_ge`, `lm_G_form_le`, `gNormSq_lm_G_form_eq_and_ge`, `gNormSq_lm_G_form_le` |
| Proof of Theorem `\label{main-th}`: discrete mass conservation & `\eqref{cpf1}`–`\eqref{cpf6}` (L331–393) | `discrete_phase_mass_conservation_{classical,weak}`, `{classical,weak}_step_identity_{cpf1,cpf2,cpf2a,cpf20,cpf3,cpf6}` |
| Proof of Theorem `\label{main-th}`: telescoping `\eqref{cpf7}` (L395–415) | `classical_telescoping_cpf7`, `weak_telescoping_cpf7` |
| Theorem `\label{main-th}`, `\eqref{cpf8}` (L303–330, L417–471): Unconditional long-time stability | `energy_stability_induction`, `unconditional_stability_classical`, `unconditional_stability_weak`, `nonvacuous_unconditional_stability_{classical,weak}` |
| `\S 4.1`, `\eqref{eq:mms_u}`–`\eqref{eq:mms_phi}` (L481–505): MMS profiles, $\mu_{ex}$, divergence-freeness, and BCs | `mmsVel`, `mmsPressure`, `mmsPhi`, `mmsChemPot`, `fderivDivergence_mmsVel_eq_zero`, `mmsVel_eq_zero_on_frontier_unitSquare`, `mmsPhi_normalDeriv_eq_zero_on_faces`, `mmsChemPot_normalDeriv_eq_zero_on_faces` |
| `\S 4.2.1`–`\S 4.2.2` (L570–629): Temporal Cauchy rate $r_{\Delta t}$, 2D vorticity, and enstrophy | `cauchyConvergenceRate`, `cauchyConvergenceRate_quadratic`, `vorticity2D`, `vorticity2D_gradient_eq_zero`, `enstrophy2D` |
| `\S 4.3`–`\S 4.6` (L678–1086): Spinodal, square droplet, lid-driven cavity, Rayleigh–Taylor profiles & buoyancy CHNS | `spinodalInitPhi`, `squareDropletInitPhi`, `cavityInitPhi`, `cavityTopLidSpeed`, `rtDensity`, `rtInterfaceY`, `IsClassicalBuoyancyCHNS`, `IsClassicalBuoyancyCHNS.hasDerivAt_integral_phase_eq_zero`, `rt_hydrostatic_momentum_balance`, `nonvacuous_IsClassicalBuoyancyCHNS` |

## Formalization Notes

Source: `CHNS_final.tex` (`arXiv:2608.26046`, submitted `2026-08-26`).

### 1. Non-negativity of the discrete $G$-norm (Section `\label{uncon_stab}`, line 276)

- **Compiled statement**: In Section `\label{uncon_stab}` (`CHNS_final.tex`, lines 261–276), after defining the symmetric block matrix
  $$G = \begin{pmatrix} g_{00} I_n & g_{01} I_n \\ g_{01} I_n & g_{11} I_n \end{pmatrix} \in \mathbb{R}^{2n \times 2n}$$
  and the quadratic form
  $$\left\| \begin{bmatrix} \mathbf{u} \\ \mathbf{v} \end{bmatrix} \right\|_G^2 = \left( \begin{bmatrix} \mathbf{u} \\ \mathbf{v} \end{bmatrix}, G \begin{bmatrix} \mathbf{u} \\ \mathbf{v} \end{bmatrix} \right)$$
  for $\mathbf{u}, \mathbf{v} \in \mathbb{R}^n$, the text adds the parenthetical remark:
  > `"whose value could be negative."`
- **Mathematical discrepancy**: Under the paper's standing parameter assumptions $\theta \in (1/2, 1]$, $\varepsilon \ge 0$, $\nu > 0$ (and in fact for all $\theta > 1/2$, $\varepsilon \ge 0$, $\nu > 0$), the reduced $2 \times 2$ scalar matrix
  $$G_2(\theta, \nu, \varepsilon) = \begin{pmatrix} \frac{\theta(2\theta+3)}{4} + \frac{\theta\varepsilon}{2\nu} & -\left(\frac{(\theta+1)(2\theta-1)}{4} + \frac{\theta\varepsilon}{2\nu}\right) \\ -\left(\frac{(\theta+1)(2\theta-1)}{4} + \frac{\theta\varepsilon}{2\nu}\right) & \frac{\theta(2\theta-1)}{4} + \frac{\theta\varepsilon}{2\nu} \end{pmatrix}$$
  has strictly positive $(0,0)$-entry
  $$g_{00} = \frac{\theta(2\theta+3)}{4} + \frac{\theta\varepsilon}{2\nu} > 0$$
  and strictly positive determinant
  $$\det G_2(\theta, \nu, \varepsilon) = \frac{2\theta - 1}{16} + \frac{\theta\varepsilon}{4\nu} > 0.$$
  For example, at the paper's representative parameters $\theta = 0.8$, $\nu = 1$, $\varepsilon = 10^{-5}$, we have $g_{00} = 0.920004 > 0$ and $\det G_2 = 0.037502 > 0$. By Sylvester's criterion (and completing the square), $G_2(\theta, \nu, \varepsilon)$ and $G \in \mathbb{R}^{2n \times 2n}$ are symmetric positive definite for every $n \ge 1$ (and positive semidefinite for $n = 0$), so $\|[u, v]\|_G^2 \ge 0$ for all $n \ge 0$ and all $u, v \in \mathbb{R}^n$, vanishing if and only if $u = 0$ and $v = 0$.
- **Lean verification & repair**:
  - `Papers.arxiv_2608_26046.isPosDef_matG2` and `Papers.arxiv_2608_26046.isPosDef_matG` (`Papers/arxiv_2608_26046/DiscreteOperators.lean`) prove `(matG2 θ ν ε).PosDef` and `(matG n θ ν ε).PosDef` whenever `1 / 2 < θ`, `0 ≤ ε`, and `0 < ν`.
  - `Papers.arxiv_2608_26046.gNormSq_nonneg` and `Papers.arxiv_2608_26046.gNormSq_eq_zero_iff` prove `0 ≤ gNormSq θ ν ε u v` and `gNormSq θ ν ε u v = 0 ↔ u = 0 ∧ v = 0`.
  - `Papers.arxiv_2608_26046.not_exists_neg_gNormSq` formally refutes the existence of any negative value under all standing assumptions:
    ```lean
    theorem not_exists_neg_gNormSq :
        ¬ ∃ (n : ℕ) (θ : ℝ) (_ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) (ν : ℝ) (_ : 0 < ν)
          (ε : ℝ) (_ : 0 ≤ ε) (u v : EuclideanSpace ℝ (Fin n)), gNormSq θ ν ε u v < 0
    ```
    All main stability estimates in Lemma `\label{lm:G-form}` and Theorem `\label{main-th}` remain unaffected and hold unconditionally.
