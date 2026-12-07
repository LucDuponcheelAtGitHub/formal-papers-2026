# Linear Approximations Provide Rigorous Conditions for Phase Locking in Oscillator Networks and Power Grids (`arXiv:2610.24595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Linear Approximations Provide Rigorous Conditions for Phase Locking in Oscillator Networks and Power Grids* by Iva Bačić, Carsten Hartmann, Philipp C. Böttcher, David Gross, Andrea Benigni, and Dirk Witthaut (`arXiv:2610.24595v1`).

## Source & Attribution

- **Title**: *Linear Approximations Provide Rigorous Conditions for Phase Locking in Oscillator Networks and Power Grids*
- **Author(s)**: Iva Bačić, Carsten Hartmann, Philipp C. Böttcher, David Gross, Andrea Benigni, Dirk Witthaut
- **Copyright**: Copyright © 2026 Iva Bačić, Carsten Hartmann, Philipp C. Böttcher, David Gross, Andrea Benigni, Dirk Witthaut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24595 (`arXiv:2610.24595v1`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the complete analytical and algebraic theory of Sections 2–6 of `arXiv:2610.24595v1`:
  - Section 2: Kuramoto / lossless AC power flow balance $\boldsymbol{p} = \boldsymbol{E}\boldsymbol{f}$ with $f_e = K_e \sin(\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)})$ and its DC linear approximation $\boldsymbol{f}^{\mathrm{DC}} = \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{p}$.
  - Section 3: Algebraic graph theory of the weighted Laplacian $\boldsymbol{L} = \boldsymbol{E}\boldsymbol{K}\boldsymbol{E}^\top$, Moore–Penrose pseudoinverse $\boldsymbol{L}^+$, $K$-weighted cycle-space orthogonal projector $\boldsymbol{\Pi}_l = \mathds{1} - \boldsymbol{K}\boldsymbol{E}^\top\boldsymbol{L}^+\boldsymbol{E}$, cycle basis matrix $\boldsymbol{C}$, zero-winding condition $\boldsymbol{z} = \boldsymbol{0}$, and bridge vs. non-bridge diagonal properties of $\boldsymbol{\Pi}_l$.
  - Section 4: Separable periodic convex objective $\mathcal{F}(\boldsymbol{f}) = \sum_{e \in \mathcal{E}} \mathcal{F}_e(f_e)$, gradient $\boldsymbol{g}(\boldsymbol{f})$, Hessian $\boldsymbol{H}(\boldsymbol{f}) \succeq \boldsymbol{K}^{-1}$, strong convexity, existence and uniqueness of the constrained minimizer $\boldsymbol{f}^*$, and **Theorem 1** characterizing zero-winding $\gamma$-phase-cohesive solutions ($\gamma \in [0, \pi/2)$) via $|f^*_e| \le K_e \sin\gamma$.
  - Section 5: **Lemma 1** (*a posteriori* error inequality $\|\boldsymbol{\xi}\|_K^2 \le \boldsymbol{g}(\boldsymbol{f}^\circ)^\top \boldsymbol{\xi}$), **Corollary 1** (global $K$-norm error bound), and **Theorem 2** (exact edge-wise trust regions $|\xi_e - \kappa_e| \le \chi_e$ with explicit sharpness vector $\boldsymbol{\zeta}^*$).
  - Section 6: **Corollary 2** (rigorous linear sufficient condition for $\gamma$-phase-cohesive locking), specialization to trees ($\kappa_e = \chi_e = 0$, reducing to $|f^{\mathrm{DC}}_e| \le K_e \sin\gamma$), **Corollary 3** (necessary condition for phase locking), the phase-cohesiveness ratio bound $\sin\max_{\{n,m\}\in\mathcal{E}} |\theta_n - \theta_m| \le \Psi$, and a concrete non-vacuity witness on the meshed triangle network $K_3$.
  - Section 7 contains numerical case studies on IEEE test networks and Monte Carlo experiments (Figures 1–3) and is outside the scope of formalization.

## Module Structure

| Module | Source Reference (`arXiv:2610.24595v1`) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.24595.lean` | Entrypoint | Re-exports all four submodules |
| `Papers/arxiv-2610.24595/NetworkAlgebra.lean` | Sec. 2–3 (`eq:fixed-point`–`eq:DC_flow`) | `incidenceMatrix`, `couplingMatrix`, `invCouplingMatrix`, `weightedLaplacian`, `weightedLaplacian_mulVec_eq_zero_iff_const`, `laplacianPinv`, `dcAngles`, `dcFlow`, `incidenceMatrix_mulVec_dcFlow` |
| `Papers/arxiv-2610.24595/CycleProjection.lean` | Sec. 3 (`eq:winding-condition`), Sec. 5 (`thm:xi-a` proof) | `kInner`, `kNormSq`, `kInner_sq_le_mul_kNormSq`, `cycleProjector`, `cycleProjector_mul_self`, `kInner_cycleProjector_left`, `cycleProjector_diag_mul_coupling_eq_kNormSq`, `cycleBasisMatrix`, `IsZeroWinding`, `isZeroWinding_iff_exists_phases`, `isBridge_imp_cycleProjector_diag_eq_zero`, `not_isBridge_imp_cycleProjector_diag_pos` |
| `Papers/arxiv-2610.24595/ConvexFormulation.lean` | Sec. 4 (`opt:realpower1`–`opt:objfunc`, `thm:realpower1`) | `periodicBranchIndex`, `reducedFlow`, `edgeObjective`, `edgeGradient`, `networkObjective`, `networkGradient`, `networkHessian`, `networkObjective_strong_convex_ineq`, `strictConvexOn_networkObjective`, `isMinOn_feasible_iff_grad_orth_ker`, `existsUnique_minimizer`, `phaseCohesive_iff_minimizer_bounded`, `exists_phaseCohesiveSolution_iff_exists_bounded_minimizer` |
| `Papers/arxiv-2610.24595/ErrorBoundsAndCohesiveness.lean` | Sec. 5–6 (`lem:error-inequality`, `thm:xi-a`, `cor:psi-lin-psi-rp`, `cor:psi-lin-necessary`, `eq:Psi-def`) | `aposteriori_error_inequality`, `global_error_bound`, `trustRegionCenter`, `trustRegionRadius`, `constrainedErrorOptVector`, `edgewise_error_bound`, `flow_mem_trustRegion`, `sufficient_phaseCohesive_of_dc`, `tree_trustRegion_eq_zero`, `tree_sufficient_phaseCohesive`, `necessary_phaseCohesive_of_dc`, `dcCohesivenessBound`, `sin_maxPhaseDiff_le_dcCohesivenessBound`, `triangleNetwork_phaseCohesive_witness` |
