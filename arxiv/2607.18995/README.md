# Topological Foundations of Multi-Field Instabilities in Continua (`arXiv:2607.18995v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the three-part series and supplementary materials by **Klaus Regenauer-Lieb,
Francois Nicot, and Amir Saker**, *Topological Foundations of Multi-Field Instabilities in Continua:
Part 1: Foundations Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling*
(`arXiv:2607.18995v1`).

All definitions, lemmas, propositions, theorems, corollaries, and counterexample/repair analyses live
inside `namespace Papers.arxiv_2607_18995` and are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms or conditional hypotheses.

## Overview

The source preprint (`arXiv:2607.18995v1`) comprises six compiled LaTeX documents:

1. **Part 1 (`Paper1_Foundations.tex` & `Paper1_Foundations_Supplement.tex`)** establishes the
   thermodynamic and algebraic foundations of multi-field continua governed by augmented Onsager
   operators $\mathsf{A} = \mathsf{D} + \mathsf{L}$ ($\mathsf{D} = \mathsf{D}^T \succeq 0$,
   $\mathsf{L} = -\mathsf{L}^T$): GENERIC nonlinear degeneracy and tangent linearisation,
   Legendre–Fenchel duality, the $2^N - 1$ Hasse sub-coalition hierarchy, the Parity Theorem via
   Jacobi's identity and the Pfaffian, purely imaginary conjugate-paired spectra of conservative
   blocks, the basis-invariant Gateway number $\mathcal{G}_{\mathrm{inv}} =
   \|\mathsf{D}^{-1/2}\mathsf{L}\mathsf{D}^{-1/2}\|_2^2$, Pauli $\sigma_x$ non-normality, and exact
   two-mode transient null-space amplification $M(\mathcal{G}_{\mathrm{inv}})$ with crossover at
   $\mathcal{G}_{\mathrm{inv}} = 1$.
2. **Part 2 (`Paper2_Analytical1D.tex` & `Paper2_Analytical_Supplement.tex`)** specialises the
   framework to 1-D granular spin chains: the real Hodge–Helmholtz decomposition
   $\mathbb{R}^E = \mathcal{B}^* \oplus \mathcal{Z}$ showing that open path graphs have zero first
   Betti number ($\beta_1 = 0$, cocycle filter) whereas closing the $(V, C)$ chord on $K_3$ yields
   $\beta_1 = 1$, minimality of the $N = 3$ Volumetric–Mechanical–Configurational (VMC) triad, the
   $\mathfrak{so}(3)$ Lie-algebraic spin reformulation, damped steady-state offsets, and exact
   closed-form trajectories contrasting $N = 3$ secular escape with $N = 4$ compact-torus
   confinement (including exact $2:1$ periodic closure at couplings $(2, 3/2, 5/2)$).
3. **Part 3 (`Paper3_Upscaling.tex` & `Paper3_Upscaling_Supplement.tex`)** scales the 1-D chain to
   arbitrary $N$ and connects continuum Onsager dynamics to discrete-element (DEM) contact
   mechanics: exact Toeplitz eigenvalues and standing-wave eigenvectors of $\mathsf{L}_N(\gamma)$,
   permanent axial projection leakage for all odd $N$, even-$N$ continuum softening
   $\omega_{\mathrm{slow}} \sim \gamma\pi/N$ and linear containment-period scaling, Chebyshev $U_N$
   root identities and pairwise irrationality of all $N = 6$ positive frequencies, spatial
   coarse-graining invariance, conjugate-variable duality under free-piston vs. clamped boundaries,
   spontaneous arrest of dilatancy drift as $L_{MC} \to 0$, and the energy-normalised
   Newton-to-Onsager contact mapping with mechanical energy conservation $dH/dt = 0$.

## Module Map

| Module | Coverage & Main Results |
|:--- |:--- |
| `Papers/arxiv-2607.18995/Defs.lean` | Shared operators and invariants (`symmBlock`, `skewBlock`, `entropyProd`, `HasseNode`, `hasseEdge`, `HasseScale`, `skewChain`, `uniformSkewChain`, `vmcSkewFull`, `vmcContactMatrix`, `vmcNullVec`, `so3Hat`, `axialForcing`, `boundaryWorkRate`, `fourChannelMatrix`, `gatewayNumberInv`, `gatewayNumberBound`, `effOp2D`, `pauliX2`, `reducedFreq`, `transientPeakGeneral`, `transientPeakIso`). |
| `Papers/arxiv-2607.18995/HasseAndSatake.lean` | Part 1 §§3, 6 & Supplement §S3: $2^N - 1$ Hasse poset (`card_hasseNode`), covering-edge parity alternation (`stable_and_gateway_or_gateway_and_stable_of_hasseEdge`, `exists_gateway_transit_of_level_two_mul`), Micro/Meso/Macro scale partition, Satake discrete 2-complex (`SatakeCellComplex`, `triangleSatakeComplex`, `satakeChannelProject_eq_vmcContactMatrix`), and Proposition 1 (`vmcFullNullVec_one_eq_zero_iff`). |
| `Papers/arxiv-2607.18995/GenericAndLegendre.lean` | Part 1 §2 & Supplement §§S1–S2: nonlinear GENERIC structure (`GenericStateOperator`, `hasDerivAt_energy_along_genericDrift`, `hasDerivAt_entropy_along_genericDrift`, `generic_linearisation_decomp`), Legendre–Fenchel quadratic transform (`fenchelConjugate_quadPrimalPotential`, `fenchelBiconjugate_quadPrimalPotential`), Love–Weber stress decomposition (`loveWeber_stress_mapping`, `loveWeber_stress_mapping_sign_counterexample`), and Lyapunov exponential decay (`lyapunov_exponential_decay_of_relaxation`). |
| `Papers/arxiv-2607.18995/ParityAndSpectrum.lean` | Part 1 §4 & Supplement §§S4–S5: Parity Theorem (`det_eq_zero_of_skew_of_odd`, `det_eq_pfaffian_sq_of_skew`), open-dense invertibility on `SkewSymmSpace (2 * m)`, tridiagonal chain Pfaffian (`pfaffian_skewChain_even`, `isUnit_skewChain_even_iff`), purely imaginary conjugate-paired spectrum (`re_eq_zero_of_isRoot_charpoly_of_skew`, `rootMultiplicity_charpoly_conj`), orthogonal conservative flow (`transpose_exp_smul_mul_self_of_skew`), Stable Layer vs. Gateway forced response, and 1-D Biot poromechanics (`biotOrbit_dynamics_and_symplectic_invariance`). |
| `Papers/arxiv-2607.18995/GatewayNumber.lean` | Part 1 §5 & Supplement §S6: indirect two-step activation (`stateSpace_null_orth_decomp`, `hasDerivAt_nullMode_along_augmentedFlow`), spectral radius and congruence invariance of $\mathcal{G}_{\mathrm{inv}}$ (`isGreatest_spectrum_gatewayNumberInv`, `gatewayNumberInv_congruence`), Galerkin two-plane analysis (`galerkin2D_nullVec_eq_diagonal`, `galerkin2D_eq_effOp2D`), $N = 2$ equality (`gatewayNumberInv_eq_gatewayNumberBound_fin_two`), and sharp $N$-channel bounds (`gatewayNumberInv_bounds`). |
| `Papers/arxiv-2607.18995/TransientAmplification.lean` | Part 1 §5.2 & Supplement §§S5–S6: Pauli exchange commutator (`commutator_effOp2D`, `frobenius_norm_commutator_effOp2D`), spectral stability of $-\mathsf{A}_{\mathrm{eff}}$ (`charpoly_neg_effOp2D_complex_and_roots`, `tendsto_zero_of_effOp2D_flow`), exact transient trajectory and global peak (`hasDerivAt_transientTraj`, `isGreatest_abs_transientTraj_zero`), and isotropic peak properties (`strictMonoOn_transientPeakIso`, `tendsto_transientPeakIso_atTop`, `transientPeakIso_crossover`). |
| `Papers/arxiv-2607.18995/CocycleAndSpin.lean` | Part 2 §§1–6 & Supplement §§S1–S4: real Hodge–Helmholtz decomposition (`isCompl_realCocycleSpace_realCycleSpace`), path-graph cocycle filter vs. $K_3$ chord (`cyclomaticNumber_pathGraph`, `betti_vmcContactMatrix_vs_chord`), VMC minimality (`eq_zero_of_skew_fin_one`, `det_pos_and_ker_eq_bot_of_skew_fin_two`), $\mathfrak{so}(3)$ Lie algebra (`so3Hat_mem_skewAdjoint`, `lie_so3Hat`, `vmcContactMatrix_eq_neg_so3Hat`), Proposition 1 (`dotProduct_vmcNullVec_axialForcing_ne_zero_iff`), and damped steady state (`dampedSteadyState`, `hasDerivAt_dampedLyapunovEnergy`). |
| `Papers/arxiv-2607.18995/ExactChainSolutions.lean` | Part 2 §6 & Supplement §§S5–S8 + Part 3 §4.1: forced skew-symmetric null drift (`null_projection_eq_mul_time_of_forced_skew`, `forced_skew_ode_unique`), exact $N = 3$ VMC trajectory and secular escape (`vmcExactTraj`, `eq_vmcExactTraj_of_hasDerivAt`, `tendsto_abs_vmcExactTraj_zero_atTop`), exact $N = 4$ torus confinement (`fourChannel_torus_confinement`), and exact $2:1$ resonance periodic closure (`resExactTraj4_periodic_closure`). |
| `Papers/arxiv-2607.18995/ToeplitzSpectrum.lean` | Part 3 §§4.2–5 & Supplement §S1: Toeplitz eigensystem (`mulVec_uniformSkewChain_toeplitzEigvec`, `charpoly_uniformSkewChain`), odd-$N$ null mode and universal axial leakage (`oddChainUnitNullVec`, `dotProduct_oddChainUnitNullVec_axialForcing_ne_zero`), and even-$N$ continuum scaling (`evenMinFreq_le_norm_toeplitzEigval`, `tendsto_two_mul_mul_evenMinFreq`, `tendsto_evenSlowPeriod_div_two_mul`). |
| `Papers/arxiv-2607.18995/ChebyshevSynchronization.lean` | Part 3 §4.2 & Supplement §S2: Chebyshev $U_N$ root identity (`roots_chebyshev_U_eq_image_toeplitzEigval`, `eval_chebyshev_U_six_cos_pi_div_seven`), pairwise irrationality of all $N = 6$ positive eigenfrequencies (`irrational_ω₆_div`), and positive finite-horizon synchronization residuals (`phaseSyncResidual_ω₆_pos`). |
| `Papers/arxiv-2607.18995/DemUpscaling.lean` | Part 3 §§6–7 & Part 2 Supplement §S2: Goldhirsch–Weinhart coarse-graining invariance (`symmBlock_coarseGrainOp`, `skewBlock_coarseGrainOp`, `posDef_coarseGrainOp`, `coarseGrainOp_vmcContactMatrix`, `det_coarseGrainOp_eq_zero_of_skew_of_odd`), conjugate-variable duality and clamped reaction impulse (`not_exists_steadyState_of_skew_null_forcing`, `clamped_lagrange_multiplier_eq`, `hasDerivAt_vmcClampedTraj`), and spontaneous arrest at $L_{MC} = 0$ (`vmcArrest_circle_and_zero_config_drift`, `tendsto_boundaryWorkRate_nhds_zero`). |
| `Papers/arxiv-2607.18995/NewtonOnsagerBridge.lean` | Part 3 Supplement §S3: energy-normalised Newton-to-Onsager contact mapping (`hasDerivAt_newtonNormFlux`, `hasDerivAt_newtonNormFlux_zero_stiffness`, `hasDerivAt_newtonNormFlux_relative_contact`), exact mechanical energy conservation (`hasDerivAt_newtonEnergy`, `newtonEnergy_eq_initial`), strain-controlled wall-spring envelope (`clamped_wall_velocity_envelope`), and $3N_c \times 3N_c$ block-diagonal vs. coupled odd-chain kernel dimension (`finrank_ker_blockDiagVMC`, `finrank_ker_skewChain_odd_eq_one`). |

## Formalization Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and analytical derivation
across all six compiled documents of `arXiv:2607.18995v1` is formalized and proved under standard
Lean axioms. Five localized statement discrepancies encountered during formalization (each equipped
with a concrete domain counterexample and a sharp proved repair) are documented in
`## Formalization Notes`. Discrete Runge–Kutta floating-point integration traces and finite-particle
YADE/PFC numerical ensemble plots in Part 3 are empirical simulation illustrations rather than
mathematical theorems; their underlying analytical governing equations, coarse-graining identities,
incommensurability residuals, boundary-duality laws, spontaneous-arrest orbits, and
Newton-to-Onsager reductions are formalized in `ChebyshevSynchronization.lean`, `DemUpscaling.lean`,
and `NewtonOnsagerBridge.lean`.

## Formalization Notes

While formalizing *Topological Foundations of Multi-Field Instabilities in Continua: Part 1:
Foundations Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling* by Klaus
Regenauer-Lieb, Francois Nicot, and Amir Saker (`arXiv:2607.18995v1`), five localized statement
discrepancies were identified in the compiled LaTeX sources. None of these affect the main
topological parity classification, transient-amplification formula, secular drift laws, or
frequency-irrationality theorems; for each item, both a concrete counterexample on the intended
carriers and a sharp amended theorem are proved under standard Lean axioms.

---

### 1. Two-Plane Galerkin Coupling on $\mathrm{span}\{\mathbf{v}_0, \mathbf{v}_1\}$

- **Compiled location**: `Paper1_Foundations.tex` (§5.2, lines 691–701) and
  `Paper1_Foundations_Supplement.tex` (§S6, *Two-dimensional reduction*, lines 274–287) in
  `arXiv:2607.18995v1`.
- **Source statement**: For $\mathbf{v}_0 \in \ker(\mathsf{L})$ ($\mathsf{L}^T = -\mathsf{L}$) and a
  complementary direction $\mathbf{v}_1$ satisfying $\mathbf{v}_1^T \mathsf{D} \mathbf{v}_0 = 0$, the
  effective $2 \times 2$ Galerkin restriction onto $\mathrm{span}\{\mathbf{v}_0, \mathbf{v}_1\}$ has
  off-diagonal coupling $\omega = |\mathbf{v}_0^T \mathsf{L} \mathbf{v}_1| > 0$ and takes the form
  $$\mathsf{A}_{\mathrm{eff}} = \begin{pmatrix} d_{\min} & \omega \\ -\omega & d_{\max} \end{pmatrix}.$$
- **Mathematical observation**: Because $\mathsf{L}^T = -\mathsf{L}$ and $\mathsf{L}\mathbf{v}_0 =
  \mathbf{0}$, one has $\mathbf{v}_0^T \mathsf{L} \mathbf{v}_1 = -(\mathsf{L}\mathbf{v}_0)^T
  \mathbf{v}_1 = 0$ identically for every $\mathbf{v}_1 \in \mathbb{R}^N$ (consistent with the
  indirect two-step mechanism explained in §5.1 of the same paper). Consequently, when
  $\mathbf{v}_1^T \mathsf{D} \mathbf{v}_0 = 0$, the $2 \times 2$ Galerkin block on
  $(\mathbf{v}_0, \mathbf{v}_1)$ is strictly diagonal (`galerkin2D_nullVec_eq_diagonal`, with $N = 3$
  VMC instantiation `vmc_galerkin2D_nullVec_counterexample` in `GatewayNumber.lean`).
- **Formalization**: On any $\mathsf{D}$-conjugate pair $(\mathbf{u}_1, \mathbf{u}_2)$ satisfying
  $\mathbf{u}_1^T \mathsf{D} \mathbf{u}_2 = 0$ (where $\mathbf{u}_1, \mathbf{u}_2$ need not lie in
  $\ker \mathsf{L}$, e.g. principal directions of the whitened skew-symmetric operator
  $\mathsf{D}^{-1/2} \mathsf{L} \mathsf{D}^{-1/2}$), the Galerkin restriction of
  $\mathsf{D} + \mathsf{L}$ equals `effOp2D` with $d_{\min} = \mathbf{u}_1^T \mathsf{D}
  \mathbf{u}_1$, $d_{\max} = \mathbf{u}_2^T \mathsf{D} \mathbf{u}_2$, and $\omega = \mathbf{u}_1^T
  \mathsf{L} \mathbf{u}_2$ (`galerkin2D_eq_effOp2D` in `GatewayNumber.lean`). All downstream results
  for $\mathsf{A}_{\mathrm{eff}}$ (Theorem 3 / Supplement Theorem 3 and Corollary 4 in
  `TransientAmplification.lean`) hold verbatim for this effective $2 \times 2$ operator.

---

### 2. Comparison Between $\mathcal{G}_{\mathrm{inv}}$ and $\mathcal{G}$ for $N \ge 3$

- **Compiled location**: `Paper1_Foundations_Supplement.tex` (§S6, Eq. (8), lines 290–297) in
  `arXiv:2607.18995v1`.
- **Source statement**: Comparing $\mathcal{G} = \|\mathsf{L}\|_2^2 / (\sigma_{\min}(\mathsf{D})
  \sigma_{\max}(\mathsf{D}))$ with $\mathcal{G}_{\mathrm{inv}} =
  \|\mathsf{D}^{-1/2} \mathsf{L} \mathsf{D}^{-1/2}\|_2^2$, line 297 states that
  $\mathcal{G}_{\mathrm{inv}} \le \mathcal{G}$, so that $\mathcal{G} < 1$ implies
  $\mathcal{G}_{\mathrm{inv}} < 1$.
- **Mathematical observation**: For $N = 2$, $\mathcal{G}_{\mathrm{inv}} = \mathcal{G}$ holds with
  exact equality for every positive definite $\mathsf{D}$ and skew-symmetric $\mathsf{L}$
  (`gatewayNumberInv_eq_gatewayNumberBound_fin_two`). For $N \ge 3$, however, when the active
  skew-symmetric coupling plane lies entirely inside the weakly damped eigenspace of $\mathsf{D}$, a
  large damping eigenvalue in an uncoupled orthogonal direction inflates $\sigma_{\max}(\mathsf{D})$
  without reducing $\|\mathsf{D}^{-1/2} \mathsf{L} \mathsf{D}^{-1/2}\|_2^2$. Concretely, for $N = 3$
  with $\mathsf{D} = \mathrm{diag}(1, 1, 100)$ and $\mathsf{L} = \mathsf{L}_{VMC}(1, 1)$, one has
  $\mathcal{G} = 2 / (1 \cdot 100) = 1/50 < 1$ while $\mathcal{G}_{\mathrm{inv}} = 101/100 > 1$
  (`vmc_gatewayNumberBound_lt_one_lt_gatewayNumberInv` in `GatewayNumber.lean`).
- **Formalization**: For every dimension $n \ge 1$, positive definite $\mathsf{D}$, and matrix
  $\mathsf{L}$, the sharp two-sided spectral bounds are
  $$\frac{\|\mathsf{L}\|_2^2}{\lambda_{\max}(\mathsf{D})^2} \;\le\; \mathcal{G}_{\mathrm{inv}}
    \;\le\; \frac{\|\mathsf{L}\|_2^2}{\lambda_{\min}(\mathsf{D})^2}
    \;=\; \frac{\lambda_{\max}(\mathsf{D})}{\lambda_{\min}(\mathsf{D})}\,\mathcal{G},$$
  proved in `gatewayNumberInv_bounds` (`GatewayNumber.lean`).

---

### 3. Sign Orientation in the $\mathfrak{so}(3)$ Cross-Product Identification

- **Compiled location**: `Paper2_Analytical1D.tex` (§§5.2–5.3, spin-representation equations, lines
  371–408) in `arXiv:2607.18995v1`.
- **Source statement**: Matching
  $$\mathsf{L} = \begin{pmatrix} 0 & L_{VM} & 0 \\ -L_{VM} & 0 & L_{Ms} \\ 0 & -L_{Ms} & 0
  \end{pmatrix} \quad\text{with}\quad \mathsf{L}(\boldsymbol{\omega}) = \begin{pmatrix} 0 & -\omega_3
  & \omega_2 \\ \omega_3 & 0 & -\omega_1 \\ -\omega_2 & \omega_1 & 0 \end{pmatrix}$$
  and setting $\boldsymbol{\omega} = (L_{Ms}, 0, L_{VM})^T$ gives $\mathsf{L}\mathbf{q} =
  \boldsymbol{\omega} \times \mathbf{q}$.
- **Mathematical observation**: Under the standard right-handed hat map $\mathsf{L}(\boldsymbol{\omega})
  \mathbf{q} = \boldsymbol{\omega} \times \mathbf{q}$ (`so3Hat_mulVec`), substituting
  $\boldsymbol{\omega} = +(L_{Ms}, 0, L_{VM})^T$ produces $-\mathsf{L}$ rather than $+\mathsf{L}$
  (`vmcContactMatrix_mulVec_ne_crossProduct_example` in `CocycleAndSpin.lean`).
- **Formalization**: With $\boldsymbol{\omega} = (L_{Ms}, 0, L_{VM})^T$ retained in the positive
  secular-drift orientation, one has $\mathsf{L} = -\mathsf{L}(\boldsymbol{\omega}) =
  \mathsf{L}(-\boldsymbol{\omega})$ and $\mathsf{L}\mathbf{q} = -(\boldsymbol{\omega} \times
  \mathbf{q}) = \mathbf{q} \times \boldsymbol{\omega}$ (`vmcContactMatrix_eq_neg_so3Hat`,
  `vmcContactMatrix_mulVec_eq_neg_crossProduct` in `CocycleAndSpin.lean`). The rotation axis
  $\mathrm{span}\{\boldsymbol{\omega}\}$, unit null vector $\mathbf{v}_0 = \boldsymbol{\omega} /
  |\boldsymbol{\omega}|$, squared Frobenius norm $\|\mathsf{L}\|_F^2 = 2|\boldsymbol{\omega}|^2$, and
  boundary-work rate $\mathbf{v}_0 \cdot \mathbf{f}_0$ hold unchanged.

---

### 4. Chebyshev Polynomial Index for the $N = 6$ Toeplitz Roots

- **Compiled location**: `Paper3_Upscaling.tex` (§4.2, line 233) and
  `Paper3_Upscaling_Supplement.tex` (§S2, lines 70 and 77) in `arXiv:2607.18995v1`.
- **Source statement**: Prose parentheticals refer to the normalized $N = 6$ Toeplitz cosines
  $\cos(j\pi/7)$ ($j = 1, \dots, 6$) as roots of the Chebyshev polynomial of the second kind of
  degree $7$.
- **Mathematical observation**: From the trigonometric identity $U_n(\cos\theta)\sin\theta =
  \sin((n + 1)\theta)$, the $N$ values $\cos(j\pi/(N + 1))$ ($j = 1, \dots, N$) are the roots of
  $U_N$ (which has degree $N$, with trigonometric multiplier $N + 1$). For $N = 6$, the six values
  $\cos(j\pi/7)$ ($j = 1, \dots, 6$) are the roots of $U_6$ (degree $6$), whereas
  $U_7(\cos(\pi/7)) = -1 \ne 0$ (`eval_chebyshev_U_seven_cos_pi_div_seven` in
  `ChebyshevSynchronization.lean`).
- **Formalization**: The exact root identity for all $N$ (`roots_chebyshev_U_eq_image_toeplitzEigval`,
  `eval_chebyshev_U_toeplitz_cos`) and its $N = 6$ specialization
  (`eval_chebyshev_U_six_cos_pi_div_seven`) are proved for $U_N$ and $U_6$, and all substantive
  $N = 6$ pairwise frequency-irrationality and positive phase-synchronization residual theorems
  (`irrational_ω₆_div`, `phaseSyncResidual_ω₆_pos`) hold as stated.

---

### 5. Hydrostatic Sign Convention in the Love–Weber Stress Mapping

- **Compiled location**: `Paper1_Foundations_Supplement.tex` (§S2, Love–Weber stress-mapping
  equation, lines 118–122) in `arXiv:2607.18995v1`.
- **Source statement**: Lines 118–122 simultaneously write
  $$p = \frac{\mathrm{tr}\boldsymbol{\sigma}}{3} = \frac{A_v}{V}, \qquad
    \mathbf{s} = \mathrm{dev}\boldsymbol{\sigma} = \frac{\mathbf{A}_{\mathrm{conf}}}{V}, \qquad
    \boldsymbol{\sigma} = -p\mathbf{I} + \mathbf{s}.$$
- **Mathematical observation**: Because $\mathrm{tr}(\mathrm{dev}\boldsymbol{\sigma}) = 0$, the
  compression-positive decomposition $\boldsymbol{\sigma} = -p\mathbf{I} + \mathbf{s}$ gives
  $\mathrm{tr}(\boldsymbol{\sigma}) / 3 = -p = -A_v / V$, which cannot equal $+A_v / V$ whenever
  $A_v \ne 0$ and $V \ne 0$ (`not_exists_loveWeber_stress_pos_meanStress`, with concrete $3 \times 3$
  instantiation `loveWeber_stress_mapping_sign_counterexample` on $V = 1$, $A_v = 1$, and symmetric
  traceless $\mathbf{A}_{\mathrm{conf}} = \mathrm{diag}(1, -1, 0)$ in `GenericAndLegendre.lean`).
- **Formalization**: Under the compression-positive Cauchy stress tensor
  $\boldsymbol{\sigma} = V^{-1}(-A_v \mathbf{I} + \mathbf{A}_{\mathrm{conf}})$ with $V \ne 0$ and
  $\mathrm{tr}(\mathbf{A}_{\mathrm{conf}}) = 0$, one has $\mathrm{tr}(\boldsymbol{\sigma}) / 3 =
  -A_v / V$ ($p = -\mathrm{tr}(\boldsymbol{\sigma}) / 3 = A_v / V$) and
  $\mathrm{dev}(\boldsymbol{\sigma}) = V^{-1} \mathbf{A}_{\mathrm{conf}}$, recovering both
  $V \cdot \mathrm{meanStress}(\boldsymbol{\sigma}) = -A_v$ and
  $V \cdot \mathrm{dev}(\boldsymbol{\sigma}) = \mathbf{A}_{\mathrm{conf}}$
  (`loveWeber_stress_mapping` in `GenericAndLegendre.lean`).

## Source & Attribution

- **Title**: *Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling*
- **Author(s)**: Klaus Regenauer-Lieb, Francois Nicot, Amir Saker
- **Copyright**: Copyright © 2026 Klaus Regenauer-Lieb, Francois Nicot, Amir Saker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18995 (`arXiv:2607.18995v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
