# Robin–Neumann Coupling of PINN and FEM Solvers (`arXiv:2606.14181v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Mikel Landajuela**, *Robin–Neumann Coupling of
PINN and FEM Solvers: A Steklov–Poincaré View, with Application to Fluid–Structure Interaction with
Contact* (`arXiv:2606.14181v1`).

## Formalization Notes

Statement discrepancies identified while formalizing Mikel Landajuela,
*Robin-Neumann Coupling of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to
Fluid-Structure Interaction with Contact* (`arXiv:2606.14181v1`, 2026-06-12). All three items are
isolated to side remarks, an explicit radial formula prefactor, and an intermediate telescoping step
in an appendix argument; the paper's core domain-decomposition diagnoses, inexact-PINN contraction
theorem, added-mass asymptotics, and Alart–Curnier contact results hold in full.

---

### 1. Mismatched-Spectra Contractive-Band Membership of $\alpha^\star$ (`main.tex:543–546`)

- **Compiled source location (`arXiv:2606.14181v1`)**: Section 2.3, Theorem 2 (`\label{thm:rn}`,
  `main.tex`, lines 543–546):
  > *"For mismatched spectra $\alpha^\star$ remains a closed-form, sweep-free default inside the
  > band, but it need not be the iteration optimum (Appendix D.2)."*
- **Note**: Under the shared-eigenbasis hypothesis of Theorem 2 with positive
  eigenvalues $\{\sigma_{\mathrm{F}, k}\}$ and $\{\sigma_{\mathrm{P}, k}\}$, the contractive band
  proved in the first part of Theorem 2 is $(\alpha_{\min}, \infty)$ with
  $\alpha_{\min} = \tfrac{1}{2} \max_k (\sigma_{\mathrm{P}, k} - \sigma_{\mathrm{F}, k})_+$, whereas
  the geometric-mean impedance is $\alpha^\star = \sqrt{\sigma_{\mathrm{F}}^{\min} \sigma_{\mathrm{P}}^{\max}}$.
  When the two spectra are not spectrally aligned ($\sigma_{\mathrm{F}, k} \neq \sigma_{\mathrm{P}, k}$)
  and $\sigma_{\mathrm{P}}^{\max}$ significantly exceeds $\sigma_{\mathrm{F}}^{\min}$ while
  $\sigma_{\mathrm{F}, k}$ stays small on the mode attaining $\sigma_{\mathrm{P}}^{\max}$, the
  threshold $\alpha_{\min}$ grows linearly in $\sigma_{\mathrm{P}}^{\max}$ whereas $\alpha^\star$
  grows only as $\sqrt{\sigma_{\mathrm{P}}^{\max}}$, so $\alpha^\star$ can fall below $\alpha_{\min}$
  (consistent with the `Ma = 0.3` divergent entry for `RN(α⋆)` noted empirically in Table 2,
  `main.tex:939`). Concretely, on two modes with $\sigma_{\mathrm{F}} = (1, 2)$ and
  $\sigma_{\mathrm{P}} = (2, 16)$, one has $\alpha^\star = \sqrt{1 \cdot 16} = 4 \le 7 =
  \tfrac{1}{2}(16 - 2) = \alpha_{\min}$, and the mode-2 factor is
  $|4 - 16| / (4 + 2) = 2 > 1$, so the RN iteration at $\alpha^\star$ diverges geometrically.
- **Lean counterexample & sharp amended statements**:
  - Counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying `HasSharedPosEigenbasis`:
    `Papers.arxiv_2606_14181.exists_mismatched_alphaStar_not_contractive`
    (`Papers/arxiv_2606_14181/SteklovIteration.lean`).
  - Suboptimality witness when $\alpha^\star$ does lie inside the contractive band:
    `Papers.arxiv_2606_14181.exists_mismatched_alphaStar_contractive_not_optimal`
    (`Papers/arxiv_2606_14181/SteklovIteration.lean`).
  - Exact necessary and sufficient characterization ($\alpha_{\min} < \alpha^\star$, equivalently
    $\forall k,\; \sigma_{\mathrm{P}, k} - \sigma_{\mathrm{F}, k} < 2\alpha^\star$) and clean
    sufficient conditions ($\forall k,\; \sigma_{\mathrm{P}, k} \le \sigma_{\mathrm{F}, k}$ in the
    FEM-dominant / large-added-mass regime, or $\sigma_{\mathrm{P}}^{\max} < 4 \sigma_{\mathrm{F}}^{\min}$):
    `Papers.arxiv_2606_14181.HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_one_iff`,
    `Papers.arxiv_2606_14181.HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_one_iff_forall`,
    `Papers.arxiv_2606_14181.HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_one_of_le`, and
    `Papers.arxiv_2606_14181.HasSharedPosEigenbasis.norm_rnErrorOp_alphaStar_lt_one_of_sigmaMax_lt`
    (`Papers/arxiv_2606_14181/SteklovIteration.lean`).

---

### 2. Interface-Radius vs Outer-Radius Prefactor in the Circular-Annulus Steklov Spectrum (`main.tex:680–685`)

- **Compiled source location (`arXiv:2606.14181v1`)**: Section 2.4, Equation (8)
  (`\label{eq:sn-annulus}`, `main.tex`, lines 680–685):
  > *"for an annulus with outer Dirichlet at radius $r$ and interface at radius $R$,
  > $$\sigma_{\mathrm{P}}(k) = -\frac{k}{r}\,\frac{\rho^{2k}+1}{\rho^{2k}-1}, \quad \rho = R/r,
  > \qquad \sigma_0 = -\frac{1}{r\,\ln \rho}$$."*
- **Note**: On the circular annulus $\{x \in \mathbb{R}^2 : R \le |x| \le r\}$
  ($0 < R < r$, $\rho = R / r \in (0, 1)$) with unit trace at the inner interface $|x| = R$ and
  homogeneous Dirichlet data at the outer boundary $|x| = r$, the radial harmonic profiles are
  $u_0(s) = \ln(s / r) / \ln(R / r)$ and
  $u_k(s) = \bigl((s/r)^k - (s/r)^{-k}\bigr) / \bigl((R/r)^k - (R/r)^{-k}\bigr)$ ($k \ge 1$).
  Evaluating the outward normal derivative from the annulus into the disc ($-\partial_s|_{s = R}$)
  differentiates with respect to $s$ at the interface radius $s = R$, yielding $1 / R$ rather than
  $1 / r$ in the leading prefactor:
  $$\sigma_{\mathrm{P}}(k) = -\frac{k}{R}\,\frac{\rho^{2k}+1}{\rho^{2k}-1}
    = \frac{k}{R}\,\frac{1+\rho^{2k}}{1-\rho^{2k}},
    \qquad
    \sigma_0 = -\frac{1}{R\,\ln \rho}.$$
  At $R = 1/4$, $r = 1$ ($\rho = 1/4$), and $k = 1$, the exact outward flux at $s = R$ is
  $68 / 15$, whereas the printed formula with $1 / r$ evaluates to $17 / 15$ (understating the
  eigenvalue by $r / R = 4$ and giving $\sigma_{\mathrm{disc}}(1) / \sigma_{\mathrm{printed}}(1)
  = 60 / 17 > 1$, whereas the true continuum ratio is $(1 - \rho^{2k}) / (1 + \rho^{2k}) = 15 / 17 < 1$
  as stated in Section 3.1, line 813).
- **Lean counterexample & sharp amended statements**:
  - Disproof at $(R, r, k) = (1/4, 1, 1)$ and $k = 0$:
    `Papers.arxiv_2606_14181.annulus_prefactor_discrepancy` and
    `Papers.arxiv_2606_14181.neg_deriv_annulusRadialModePos_ne_printed`
    (`Papers/arxiv_2606_14181/ContinuumSpectra.lean`).
  - Repaired radial Laplace ODEs, exact Steklov eigenvalues, continuum ratio
    $(1 - (R/r)^{2k}) / (1 + (R/r)^{2k}) \in (0, 1)$, and exterior limit $r \to \infty$:
    `Papers.arxiv_2606_14181.neg_deriv_annulusRadialModeZero_inner`,
    `Papers.arxiv_2606_14181.neg_deriv_annulusRadialModePos_inner`,
    `Papers.arxiv_2606_14181.discSteklov_div_annulusSteklovPos`,
    `Papers.arxiv_2606_14181.discSteklov_div_annulusSteklovPos_lt_one`, and
    `Papers.arxiv_2606_14181.tendsto_annulusSteklovPos_atTop`
    (`Papers/arxiv_2606_14181/ContinuumSpectra.lean`).

---

### 3. Target-Shift Cross Term in One-Step Unweighted Co-Training Energy (`main.tex:549–561`, `1493–1522`)

- **Compiled source location (`arXiv:2606.14181v1`)**: Section 2.3, Theorem 3
  (`\label{thm:cotraining}`, lines 549–561) and Appendix D.3 (`\label{app:proofs:cotraining}`,
  Equation (20) `\label{eq:energy-decrease}`, lines 1493–1522).
- **Note**: In Appendix D.3, the per-mode co-training energy is written as
  $E_k^m = \tfrac{1}{2}\sigma_{\mathrm{F}, k}(a_k^{\mathrm{F}, m})^2 +
  \tfrac{1}{2}\sigma_{\mathrm{P}, k}(a_k^{\mathrm{P}, m} - \lambda_k^m)^2 +
  \tfrac{\alpha}{2}(e_k^m)^2$, and Equation (20) writes
  $E^{m+1} - E^m = -\tfrac{\alpha}{2}\sum_k (1 - \mu_k(\alpha)^2)(e_k^m)^2 + O(\eta)$, concluding
  that for zero inhomogeneous forcing ($\chi_{\mathrm{F}} = \chi_{\mathrm{P}} = 0$) and sufficiently
  small learning rate $\eta > 0$, $E^{m+1} \le E^m$ holds in a single outer step whenever $e^m \neq 0$.
  Because the PINN quadratic term $\tfrac{1}{2}\sigma_{\mathrm{P}, k}(a_k^{\mathrm{P}} - \lambda_k)^2$
  is centered at the moving trace $\lambda_k^m$, updating $\lambda_k^m \mapsto \lambda_k^{m+1} =
  \mu_k(\alpha)\lambda_k^m$ shifts the target of that term by
  $(\mu_k(\alpha) - 1)\lambda_k^m = O(\|e^m\|)$ even when $\eta \to 0$. On the spectrally aligned
  two-mode system $\sigma_{\mathrm{F}} = \sigma_{\mathrm{P}} = (1, 4)$ at $\alpha = \alpha^\star = 2$
  (inside the contractive band, $\rho(T_{\mathrm{RN}}(2)) = 1/3 < 1$) with zero forcing
  ($\lambda^\star = 0$) and initial state $\lambda^0 = u_{\mathrm{F}}^0 = u_{\mathrm{P}}^0 =
  (0, 3) \neq 0$, the gradient step at $m = 0$ leaves $u_{\mathrm{P}}^1 = (0, 3)$ unchanged for
  every $\eta \in \mathbb{R}$ while $\lambda^1 = u_{\mathrm{F}}^1 = (0, -1)$, so $E^0 = 27$ whereas
  $E^1 = 2 + 32 + 1 = 35 > 27$ for all $\eta > 0$. The headline boundedness and convergence of
  $E^m$ in Theorem 3 remain completely valid globally across iterations, and strict one-step
  Lyapunov decrease holds for a suitably weighted composite energy.
- **Lean counterexample & sharp amended statements**:
  - Step-1 increase witness for all $\eta \in \mathbb{R}$ at $\alpha = \alpha^\star$ with zero
    forcing on `EuclideanSpace ℝ (Fin 2)`:
    `Papers.arxiv_2606_14181.exists_cotrainingEnergy_step_increase_for_all_lr`
    (`Papers/arxiv_2606_14181/CoTraining.lean`).
  - Repaired global boundedness and convergence of the unweighted `cotrainingEnergy` trajectory,
    stationary-PINN trace monotonicity, and strict single-step Lyapunov decrease of
    `weightedCotrainingEnergy`:
    `Papers.arxiv_2606_14181.cotraining_tendsto_equilibrium`,
    `Papers.arxiv_2606_14181.cotrainingEnergy_bounded`,
    `Papers.arxiv_2606_14181.cotrainingEnergy_tendsto_zero_homogeneous`,
    `Papers.arxiv_2606_14181.unweighted_stationary_pinn_trace_energy_le`, and
    `Papers.arxiv_2606_14181.weightedCotrainingEnergy_step_le`
    (`Papers/arxiv_2606_14181/CoTraining.lean`).

## Source & Attribution

- **Title**: *Robin-Neumann Coupling of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure Interaction with Contact*
- **Author(s)**: Mikel Landajuela
- **Copyright**: Copyright © 2026 Mikel Landajuela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14181 (`arXiv:2606.14181v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, theorems, corollaries, and counterexamples are proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
megatheorem axioms, and zero open-conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2 & Appendices A, C, D, F**: Steklov–Poincaré trace-to-flux substructuring on real
    Hilbert spaces, role-swap symmetry, unique coercive interface solvability, shifted Robin
    resolvent norm, Dirichlet–Neumann (DN) and Robin–Neumann (RN) error recurrences, non-commuting
    left/right similarity (`spectrum ℝ`, point spectrum, and complexified `spectrum ℂ`), interface
    mass-matrix pointwise-flux conversion (`Remark 3`), DN divergence diagnosis (`Theorem 1`), RN
    contractive band $(\alpha_{\min}, \infty)$ and aligned equioscillation minimax impedance
    $\alpha^\star = \sqrt{\sigma_{\mathrm{F}}^{\min}\sigma_{\mathrm{P}}^{\max}}$ (`Theorem 2`),
    RN co-training energy boundedness and weighted Lyapunov decrease (`Theorem 3`), inexact-PINN RN
    contraction to an $O(\varepsilon_{\mathrm{P}})$ floor without any shared-eigenbasis hypothesis
    (`Theorem 4`), high-mode spectral-cap contraction (`Corollary 5`, including a non-commuting
    eigenbasis-mismatched SPD witness), coercive a-posteriori elliptic loss-to-floor control
    $O(\mathcal{L}_{\mathrm{P}}^{1/2})$ (`Remark 1`), and Fourier Rayleigh Steklov probing
    (`Algorithm 2`).
  - **Sections 2.4, 3, 3.1, 3.2 & Appendices H, J, O**: exact real-analytic ODE/PDE derivations of
    all four continuum Steklov–Poincaré model spectra—1D split segment $(0,1)$ at $x = L$
    (including mean-value harmonic uniqueness and $L = 1/2$ DN crossover), 2D circular disc $k / R$,
    2D circular annulus $\{R \le |x| \le r\}$ ($k = 0$ logarithmic and $k \ge 1$ power-law modes,
    continuum ratio $(1 - \rho^{2k}) / (1 + \rho^{2k}) < 1$, and $r \to \infty$ exterior limit),
    and 2D stacked-slab lateral Neumann cosines ($L^2(0,W)$ orthogonality), vertical hyperbolic
    profiles ($\kappa q \coth(q L)$), thin-slab lumped added-mass limit, and asymptotic proof that
    optimal scalar DN relaxation saturates at $(K - 1) / (K + 1) > 0$ as $\mathrm{Ma} \to \infty$
    while RN contraction decays to $0$ ($O(\mathrm{Ma}^{-1})$ and $O(\mathrm{Ma}^{-1/2})$).
  - **Sections 4.1, 4.3 & Appendices I, Q, T**: backward-Euler rigid-disc ODE, Alart–Curnier
    augmented-Lagrangian normal contact projection, discrete Signorini complementarity fixed-point
    equivalence and uniqueness, Lipschitz contraction factor
    $|1 - \omega_{\mathrm{AL}} \gamma_c \Delta t^2 / m_s|$, closed-form optimal one-step
    over-relaxation $\omega_{\mathrm{AL}} = m_s / (\gamma_c \Delta t^2)$ landing exactly at
    $y_c = R + \varepsilon_g$ (versus the $O(\gamma_c^{-1})$ penetration of a pure penalty method),
    hydrostatic steady Stokes momentum/divergence equations, exact circular line-integral derivation
    of Archimedes buoyancy $\rho_f \pi R^2 g$, static contact equilibrium at submerged weight
    $\Pi = (\rho_s - \rho_f) \pi R^2 g$, and collocation-exclusion moving fluid domain geometry.
- **Empirical experiments outside formal scope**: floating-point PyTorch/scikit-fem training sweeps,
  wall-clock timings, random-seed tables, and finite-budget neural optimization curves in Sections
  3–5 and Appendices E, G, J–N, P, R, S are empirical numerical benchmarks rather than mathematical
  theorems and are therefore not formalized as theorem statements.
- **Statement discrepancies**: three localized discrepancies in `arXiv:2606.14181v1` (mismatched
  contractive-band membership of $\alpha^\star$, the $1/R$ vs $1/r$ prefactor in Equation (8), and
  the target-shift cross term in Equation (20) for unweighted one-step co-training energy) are
  documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Layout (`namespace Papers.arxiv_2606_14181`)

| File | Source Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_14181/SteklovIteration.lean` | §2.1–2.3 (`thm:dn`, `thm:rn`), App. A (`rem:units`), App. C, App. D.1–D.2 | Hilbert-space Steklov–Poincaré interface equation, coercive solvability, shifted Robin resolvent norm, DN/RN/relaxed-RN error operators, left/right non-commuting similarity, discrete mass-matrix unit conversion, shared-eigenbasis DN/RN spectral theorems, aligned minimax optimality of $\alpha^\star$, and mismatched-spectra sharpness |
| `Papers/arxiv_2606_14181/ContinuumSpectra.lean` | §2.4 (`eq:sn-annulus`), §3, §3.1, §3.2, App. H, App. J, App. O | 1D split-segment harmonic uniqueness and $(1-L)/L$ DN rate; 2D disc $k/R$ and circular annulus Steklov spectra (with Eq. (8) prefactor repair); 2D stacked-slab Neumann $L^2(0,W)$ eigenbasis, $\kappa q \coth(qL)$ Steklov spectrum, lumped thin-slab limit, and large-added-mass scalar-relaxation saturation vs RN decay |
| `Papers/arxiv_2606_14181/ContactFSI.lean` | §4.1 (`eq:stokes`, `eq:solid`), §4.3, App. I (`eq:al`, `alg:contact-fsi`), App. Q, App. T | Alart–Curnier contact projector, Signorini KKT complementarity, optimal one-step $\omega_{\mathrm{AL}} = m_s / (\gamma_c \Delta t^2)$ exact landing vs penalty $O(\gamma_c^{-1})$ gap error, hydrostatic Stokes field, circular Archimedes traction integral $\rho_f \pi R^2 g$, static contact equilibrium $\Pi$, and collocation-exclusion domain geometry |
| `Papers/arxiv_2606_14181/InexactContraction.lean` | §2.3–2.4 (`thm:pinn-floor`, `cor:cap`, `rem:loss-floor`), App. D.5, App. F (`alg:sn-probe`), App. H | Basis-free inexact-PINN RN contraction to an $O(\varepsilon_{\mathrm{P}})$ floor, spectral-cap contraction on invariant high-mode subspaces (plus non-commuting 2D witness), normal-equation elliptic coercivity loss-to-floor $O(\mathcal{L}_{\mathrm{P}}^{1/2})$ control, Fourier Rayleigh Steklov probe, and end-to-end 2D PDE instantiations |
| `Papers/arxiv_2606_14181/CoTraining.lean` | §2.3 (`thm:cotraining`), App. D.3 (`eq:dirichlet-steklov`, `eq:energy-decrease`) | Dirichlet-to-Steklov quadratic form identity, coupled RN co-training dynamics on interface triples, equilibrium convergence, uniform energy boundedness, weighted one-step Lyapunov decrease, stationary-PINN monotonicity, and sharp 2D counterexample to unweighted one-step decrease |
| `Papers/arxiv_2606_14181.lean` | Umbrella | Re-exports all five modules with source-label correspondence |
