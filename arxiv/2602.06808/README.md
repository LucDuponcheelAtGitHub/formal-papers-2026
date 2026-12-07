# Dynamical Low-Rank Approximation for the Semiclassical Schrödinger Equation with Uncertainties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2602.06808v2** (*Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties*, by Liu Liu, Limin Xu, and Zhenyi Zhu).

All declarations live in `namespace Papers.arxiv_2602_06808` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement and sign discrepancies noted in **arXiv:2602.06808v2** (*Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties*, Liu Liu, Limin Xu, and Zhenyi Zhu) during Lean 4 formalization, together with their amended formulations and formal witness theorems in `namespace Papers.arxiv_2602_06808`.

---

### Note 1: Uniqueness phrasing in Lemma 2.1 (`DLR.tex`, lines 33–42 vs. lines 151–155)

- **Source location**: `DLR.tex`, Lemma 2.1 (lines 33–42) and the orthogonality-variation condition (line 39), compared with the discussion following the proof (lines 151–155) and Lemma 2.2 (lines 157–164).
- **Note**: The statement of Lemma 2.1 phrases the tangent expansion
  $$\eta = \sum_{i,j=1}^r \left(\eta_{X,i} S_{ij} W_j + X_i \eta_{S,ij} W_j + X_i S_{ij} \eta_{W,j}\right)$$
  as a *unique* decomposition under the skew-Hermitian orthogonality derivative conditions
  $$\langle \eta_{X,i}, X_j \rangle_x + \langle X_i, \eta_{X,j} \rangle_x = 0, \qquad \langle \eta_{W,i}, W_j \rangle_\xi + \langle W_i, \eta_{W,j} \rangle_\xi = 0$$
  alone. As the authors note immediately after the proof (`DLR.tex`, lines 151–155), the representation in terms of $(\eta_X, \eta_S, \eta_W)$ is not unique under skew-Hermitian variations alone: for any $r \ge 1$ over $\mathbb{C}$ (and any $r \ge 2$ over $\mathbb{R}$), nonzero skew-Hermitian gauge matrices generate distinct component triples satisfying the orthogonality-variation condition (line 39) with identical tangent evaluation $\eta$. Uniqueness of $(\eta_S, \eta_W, \eta_X)$ holds once the **orthogonal gauge** (lines 152–164)
  $$\langle \eta_{X,i}, X_j \rangle_x = 0, \qquad \langle \eta_{W,i}, W_j \rangle_\xi = 0$$
  is imposed.
- **Resolution & Lean witnesses (`TangentGalerkin.lean`)**:
  - `erratum1_skewHermitian_decomp_not_unique` and `erratum1_real_skewSymm_decomp_not_unique` exhibit explicit distinct triples satisfying `IsSkewHermitianTangent` with identical `tangentEval` (for all $r \ge 1$ over $\mathbb{C}$ and all $r \ge 2$ over $\mathbb{R}$).
  - `exists_isOrthogonalGauge_eq_tangentEval` and `skewHermitianTangentSet_eq_tangentSpace` prove that imposing `IsOrthogonalGauge` preserves the full tangent space $\mathcal{T}_{\psi_A}\mathcal{M}_r$.
  - `tangent_unique_S`, `tangent_unique_W`, `tangent_unique_X`, and `tangentEval_inj_of_isOrthogonalGauge` prove strict uniqueness of $(\eta_S, \eta_W, \eta_X)$ under `IsOrthogonalGauge`.

---

### Note 2: Leading minus sign in the $S$-step ODE of Algorithm 4 (`Appendix.tex`, line 151)

- **Source location**: `Appendix.tex`, Algorithm 4 (unconventional integrator, Step 2, line 151).
- **Note**: In the matrix unconventional (basis-update & Galerkin) integrator of Ceruti and Lubich (2022) for $\dot{Y}(t) = G(t, Y(t))$, after computing $K(t_{n+1}) = U_{n+1} \hat{S}_{n+1}$ and $L(t_{n+1}) = V_{n+1} \tilde{S}_{n+1}$ forward over $[t_n, t_{n+1}]$ and projecting $S(t_n) = M S_n N^{\mathsf{T}}$ with $M = U_{n+1}^{\mathsf{T}} U_n$ and $N = V_{n+1}^{\mathsf{T}} V_n$, the $S$-step ODE evolves forward in time on the updated subspace:
  $$\dot{S}(t) = +\, U_{n+1}^{\mathsf{T}} G\!\left(t, U_{n+1} S(t) V_{n+1}^{\mathsf{T}}\right) V_{n+1}, \qquad t \in [t_n, t_{n+1}].$$
  In `Appendix.tex` (line 151), Step 2 is printed with a leading minus sign:
  $$\dot{S}(t) = -\, U_{n+1}^{\mathsf{T}} G\!\left(t, U_{n+1} S(t) V_{n+1}^{\mathsf{T}}\right) V_{n+1}.$$
  On the linear matrix ODE $\dot{Y} = \lambda Y$ ($\lambda \neq 0$, $1 \le r \le \min(m, n)$), the printed minus sign yields $Y_1^{\mathrm{printed}}(\Delta t) = e^{-\lambda \Delta t} Y_0 \neq e^{\lambda \Delta t} Y_0$ and produces the negated tangent slope $-F(Y_0) \neq P(Y_0) F(Y_0)$ as $\Delta t \to 0^+$.
- **Resolution & Lean witnesses (`MatrixUnconvIntegrators.lean`)**:
  - `IsUnconvPrintedStep` models Algorithm 4 verbatim as printed in `Appendix.tex`, while `IsUnconvRepairedStep` models the positive-sign Ceruti–Lubich $S$-step ODE.
  - `unconvPrinted_linear_step_eq`, `unconvPrinted_erratum_linear`, and `unconvPrinted_erratum_witness_fin2_fin1` prove that for every $\lambda \neq 0$ and every $1 \le r \le \min(m, n)$ (and concretely on $2 \times 2$ rank-$1$ matrices), `IsUnconvPrintedStep` yields $e^{-\lambda \Delta t} Y_0$ with $\Delta t \to 0^+$ slope $-F(Y_0) \neq P(Y_0) F(Y_0)$.
  - `unconvRepaired_qr_gauge_invariant`, `unconvRepaired_linear_step_eq`, and `unconvRepaired_first_order_consistent` prove thin-QR gauge invariance, exact exponential reproduction $e^{\lambda \Delta t} Y_0$, and first-order consistency for all Lipschitz $F$ under the repaired positive sign.

---

### Note 3: Leading minus sign in the $S$-step ODE of Algorithm 2 (`DLR.tex`, line 451)

- **Source location**: `DLR.tex`, Algorithm 2 (unconventional integrator for the uncertain Schrödinger equation, Step 2, line 451).
- **Note**: Matching the sign typo in Algorithm 4 (`Appendix.tex`, line 151), Step 2 of Algorithm 2 for the uncertain semiclassical Schrödinger equation $\mathrm{i}\varepsilon \partial_t \psi = (-\frac{\varepsilon^2}{2}\Delta_x + V)\psi$ prints a leading minus sign in the $S$-step ODE:
  $$\dot{S}_{ij}(t) = -\frac{1}{\mathrm{i}\varepsilon} \sum_{l,k=1}^r \left[-\frac{\varepsilon^2}{2}\mathcal{C}_{il}^{(21)} \delta_{kj} + \mathcal{D}_{iljk}^{(22)}\right] S_{lk}(t),$$
  whereas forward-in-time Galerkin evolution on $\mathrm{span}(X^{n+1}) \otimes \mathrm{span}(W^{n+1})$ requires the positive prefactor $+\frac{1}{\mathrm{i}\varepsilon}$. On the 1D quantum harmonic oscillator ground state ($\varepsilon = 1$, $V(x,\xi) = \frac{1}{2}|x|^2$, $\pi(\xi) = \pi^{-1/2} e^{-|\xi|^2}$, $\psi_0(x,\xi) = \pi^{-1/4} e^{-|x|^2/2}$), the exact solution is $\psi(t) = e^{-\mathrm{i} t / 2}\psi_0 \in \mathcal{M}_1$, whereas every finite-energy printed step produces $e^{+\mathrm{i} \Delta t / 2}\psi_0$ (propagating backward in time and having $\Delta t \to 0^+$ slope $-F(\psi_0) \neq \mathcal{P}(\psi_0)F(\psi_0)$).
- **Resolution & Lean witnesses (`SchrodingerIntegrators.lean`, `SchrodingerQHO.lean`, `SchrodingerKStepUniq.lean`, `SchrodingerErratum.lean`)**:
  - `IsSchrodingerUnconvPrintedStep` models Algorithm 2 verbatim as printed (`DLR.tex`, line 451), while `IsSchrodingerUnconvRepairedStep` models the repaired $+\frac{1}{\mathrm{i}\varepsilon}$ sign.
  - `isUncertainSchrodingerSol_qhoExact` proves that `qhoExactSol t = e^{-i t / 2} ψ₀` is an exact rank-$1$ solution of the uncertain semiclassical Schrödinger equation, and `schrodingerKStep_qho_unique_of_energy` proves $L^2$ energy-flux uniqueness of the 1D QHO $K$-step PDE.
  - `schrodingerUnconv_erratum_qho` (together with `schrodingerUnconvPrinted_qho_step_exists` and `schrodingerUnconvRepaired_qho_step_exists`) proves existence of valid finite-energy steps for both signs, shows that every finite-energy printed step produces $e^{+\mathrm{i} \Delta t / 2}\psi_0$ (strictly disagreeing with `qhoExactSol dt` for all $\Delta t \in (0, 2\pi)$ and having $\Delta t \to 0^+$ slope $-F(\psi_0) \neq \mathcal{P}(\psi_0)F(\psi_0)$), and shows that every finite-energy repaired step reproduces `qhoExactSol dt` identically.

## Source & Attribution

- **Title**: *Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties*
- **Author(s)**: Liu Liu, Limin Xu, Zhenyi Zhu
- **Copyright**: Copyright © 2026 Liu Liu, Limin Xu, Zhenyi Zhu (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2602.06808> (`arXiv:2602.06808v2`, February 2026); `arXiv math.NA (2026)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2602.06808v2`. Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized mathematical content**:
  - **Uncertain semiclassical Schrödinger setup & rank-$r$ manifold** (`Introduction.tex`, `DLR.tex` §2.1): probability density weights $\pi(\xi)$, spatial/random/joint $L^2$ inner products $\langle \cdot, \cdot \rangle_x$, $\langle \cdot, \cdot \rangle_\xi$, $\langle \cdot, \cdot \rangle_{x,\xi}$ and norms, the uncertain semiclassical Schrödinger PDE $\mathrm{i}\varepsilon \partial_t \psi = (-\frac{\varepsilon^2}{2}\Delta_x + V(x,\xi))\psi$, spatial and random orthonormal frames $\{X_i\}_{i=1}^r$ and $\{W_j\}_{j=1}^r$, and the separated rank-$r$ approximation manifold $\mathcal{M}_r$.
  - **Tangent space, gauge uniqueness & Dirac–Frenkel / Galerkin system** (`DLR.tex` §2.1, Lemmas 2.1–2.2 & Theorem 2.1): tangent space $\mathcal{T}_{\psi_A}\mathcal{M}_r$, skew-Hermitian orthogonality variation, the orthogonal gauge $\langle \eta_{X,i}, X_j \rangle_x = 0$ and $\langle \eta_{W,i}, W_j \rangle_\xi = 0$, unique recovery of $(\eta_S, \eta_W, \eta_X)$, and equivalence between $L^2(\mathrm{d}x \otimes \pi\,\mathrm{d}\xi)$ residual minimization, Galerkin projection, and the coupled $S/W/X$ factor PDEs/ODEs.
  - **Orthogonal projectors, tangent projector splitting & time integrators** (`DLR.tex` §2.2–§2.3, Lemma 2.3 & Algorithms 1–2): spatial and random orthogonal projectors $P_{\mathcal{V}_X}, P_{\mathcal{V}_W}$, tangent projector $\mathcal{P}(\psi_A) = P_{\mathcal{V}_W} - P_{\mathcal{V}_W} P_{\mathcal{V}_X} + P_{\mathcal{V}_X}$ (idempotence, self-adjointness, best-approximation optimality, fixed-point characterization), forward and converse $K/S/L$ splitting characterizations (Lemma 2.3), precomputed coefficient matrices/tensors and separable-potential factorizations, projector-splitting integrator (Algorithm 1), and unconventional / basis-update & Galerkin integrator (Algorithm 2).
  - **Observables, conservation & computational complexity** (`DLR.tex` §2.4, `Numerical.tex` §3.1–§3.2): multiplicative separable potentials $V(x,\xi) = V_1(x) V_2(\xi)$, degree-of-freedom dominance bounds $r(N_x + N_\xi + r) < N_x N_\xi$ and $r(N_x + N_\xi + r) < K N_x$, particle density $\rho(t,x,\xi) = |\psi(t,x,\xi)|^2$ and current density $j(t,x,\xi) = \varepsilon\,\mathrm{Im}(\bar{\psi}\nabla_x\psi)$, pointwise quantum continuity equation $\partial_t \rho + \nabla_x \cdot j = 0$, closed-form low-rank expectations $\mathbb{E}[\rho]$ and $\mathbb{E}[j]$, relative $L^2$ error metrics, and the smooth benchmark potentials from Section 3.
  - **Matrix dynamical low-rank background & integrators** (`Appendix.tex`, Theorem A.1, Lemma A.1 & Algorithms 3–4): Stiefel manifold and matrix tangent projector $P(Y)Z = Z V V^{\mathsf{T}} - U U^{\mathsf{T}} Z V V^{\mathsf{T}} + U U^{\mathsf{T}} Z$ bridged to canonical `PaperLib` matrix carriers, forward and converse matrix $K/S/L$ splitting characterizations, projector-splitting integrator (Algorithm 3), and unconventional integrator (Algorithm 4) with thin-QR gauge invariance, rank-$r$ exactness, and first-order consistency.
- **Excluded empirical material**: Floating-point simulation tables, spatial/collocation grid discretizations, and empirical plots in Section 3 (`Numerical.tex`) are non-theorem numerical benchmarks; all analytical definitions, conservation laws, error functionals, storage-complexity bounds, and benchmark potentials from Section 3 are formalized.
- **Formalization notes**: Three minor mathematical/typographical statement discrepancies in `arXiv:2602.06808v2` are documented in `## Formalization Notes` together with formal counterexample and repair theorems.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2602.06808.lean`](Papers/arxiv_2602_06808/) | Root export | Re-exports all 12 submodules in `Papers.arxiv_2602_06808` |
| [`Defs.lean`](Papers/arxiv_2602_06808/Defs.lean) | `Introduction.tex`, `DLR.tex` §2.1 | `IsProbDensity`, `spatialInner`, `randomInner`, `jointInner`, `schrodingerRHS`, `IsUncertainSchrodingerSol`, `IsSpatialOrthonormal`, `IsRandomOrthonormal`, `lowRankEval`, `lowRankManifold` |
| [`TangentGalerkin.lean`](Papers/arxiv_2602_06808/TangentGalerkin.lean) | `DLR.tex` §2.1 (Lemmas 2.1–2.2, Theorem 2.1) + Note 1 | `tangentEval`, `IsSkewHermitianTangent`, `IsOrthogonalGauge`, `tangentSpace`, `erratum1_skewHermitian_decomp_not_unique`, `tangent_unique_S`, `tangent_unique_W`, `tangent_unique_X`, `dlr_galerkin_tfae`, `schrodinger_dlr_galerkin_iff_ae` |
| [`SchrodingerProjectors.lean`](Papers/arxiv_2602_06808/SchrodingerProjectors.lean) | `DLR.tex` §2.2 (Projectors & $\mathcal{P}(\psi_A)$) | `projSpatial`, `projRandom`, `tangentProj`, `tangentProj_eq_sum`, `tangentProj_idem`, `jointInner_tangentProj_left`, `mem_tangentSpace_iff_tangentProj_eq`, `jointNorm_sub_tangentProj_le`, `schrodinger_dlr_eq_tangentProj_iff_ae` |
| [`SchrodingerSplitting.lean`](Papers/arxiv_2602_06808/SchrodingerSplitting.lean) | `DLR.tex` §2.2–§2.4 (Lemma 2.3 & coefficients) | `schrodingerKStep_forward`, `schrodingerKStep_converse`, `schrodingerSStep_forward`, `schrodingerSStep_converse`, `schrodingerLStep_forward`, `schrodingerLStep_converse`, `schrodingerKCoeff`, `schrodingerLaplacianCoeff`, `schrodingerPotentialTensor`, `schrodingerLCoeff` |
| [`SchrodingerIntegrators.lean`](Papers/arxiv_2602_06808/SchrodingerIntegrators.lean) | `DLR.tex` §2.3 (Algorithms 1 & 2) | `IsSchrodingerProjSplitStep`, `IsSchrodingerProjSplitRollout`, `isSchrodingerProjSplitStep_iff_operator`, `exists_substeps_of_isSchrodingerProjSplitStep`, `IsSchrodingerUnconvPrintedStep`, `IsSchrodingerUnconvRepairedStep`, `unconv_init_core_eq_jointInner` |
| [`SchrodingerQHO.lean`](Papers/arxiv_2602_06808/SchrodingerQHO.lean) | `DLR.tex` §2.3 (1D QHO ground-state model) | `qhoPotential`, `gaussDensity1D`, `qhoGroundX`, `qhoGroundW`, `qhoExactSol`, `isUncertainSchrodingerSol_qhoExact`, `hamiltonian_coeff_phase` |
| [`SchrodingerKStepUniq.lean`](Papers/arxiv_2602_06808/SchrodingerKStepUniq.lean) | `DLR.tex` §2.3 (1D QHO $K$-step $L^2$ uniqueness) | `IsFiniteEnergyQHO_KStep`, `ode_scalar_exp_unique`, `schrodingerKStep_qho_unique_of_energy` |
| [`SchrodingerErratum.lean`](Papers/arxiv_2602_06808/SchrodingerErratum.lean) | `DLR.tex` §2.3 (Algorithm 2 sign witness) + Note 3 | `schrodingerUnconvPrinted_qho_step_exists`, `schrodingerUnconvRepaired_qho_step_exists`, `schrodingerUnconv_erratum_qho` |
| [`ObservablesComplexity.lean`](Papers/arxiv_2602_06808/ObservablesComplexity.lean) | `DLR.tex` §2.4, `Numerical.tex` §3.1–§3.2 | `IsSeparablePotential`, `dlrStorageDOF_lt_scStorageDOF`, `dlrStorageDOF_lt_sgStorageDOF`, `particleDensity`, `currentDensity`, `particleDensity_continuity_eq`, `expectedDensity_lowRankEval`, `expectedCurrent_lowRankEval`, `relWaveError`, `relExpectedDensityError`, `relExpectedCurrentError` |
| [`MatrixDLR.lean`](Papers/arxiv_2602_06808/MatrixDLR.lean) | `Appendix.tex` (Theorem A.1, Lemma A.1) | `matrixLowRankManifold`, `matrixLowRankTangent`, `matrixTangentProj`, `matrix_dlr_tfae`, `matrix_dlr_galerkin_iff`, `kStep_subproblem_forward`, `sStep_subproblem_forward`, `lStep_subproblem_forward` |
| [`MatrixIntegrators.lean`](Papers/arxiv_2602_06808/MatrixIntegrators.lean) | `Appendix.tex` (Algorithm 3) | `IsThinQR`, `exists_isThinQR`, `IsProjSplitStep`, `IsProjSplitRollout`, `exists_isProjSplitStep`, `projSplit_qr_gauge_invariant`, `projSplit_exact_of_rank_r`, `projSplit_first_order_consistent` |
| [`MatrixUnconvIntegrators.lean`](Papers/arxiv_2602_06808/MatrixUnconvIntegrators.lean) | `Appendix.tex` (Algorithm 4) + Note 2 | `IsUnconvPrintedStep`, `IsUnconvRepairedStep`, `unconvPrinted_erratum_linear`, `unconvPrinted_erratum_witness_fin2_fin1`, `unconvRepaired_qr_gauge_invariant`, `unconvRepaired_first_order_consistent` |
