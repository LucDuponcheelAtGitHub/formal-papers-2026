# Formalization of `arXiv:2606.01358v1` — *A review on the kinetic theory of oscillator chains*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A review on the kinetic theory of oscillator chains*
- **Author(s)**: Pierre Germain, Joonhyun La, Angeliki Menegaki
- **Copyright**: Copyright © 2026 Pierre Germain, Joonhyun La, Angeliki Menegaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01358 (`arXiv:2606.01358v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview, Scope, and Verification

- **Root module**: `Papers.arxiv_2606_01358` (`Papers/arxiv_2606_01358.lean`)
- **Reusable kinetic theory module**: `Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann` (`Papers/arxiv_2606_01358/Prerequisites/Analysis/PDE/PhononBoltzmann.lean`)
- **Axioms and scope**: Every file compiles in Lean 4 with zero `sorry`s, zero custom axioms, and zero conditional `Prop` hypotheses, depending strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Specifically:
  - All theorems, propositions, lemmas, and corollaries in Sections 2.4, 5, 6, 7, 8 (homogeneous well-posedness, unconditional dispersive $\varepsilon^{-4}$-lifespan inhomogeneous local well-posedness Theorem 9, linearized spectral gap, pointwise linearized decay, and global nonlinear stability), and the algebraic/analytic identities in Sections 9–12 are proved unconditionally under standard Lean axioms.
  - Purely heuristic, numerical, and expository sections (e.g., the formal wave-turbulence limit derivations in Sections 3–4 and historical simulation curves in Section 10) contain no formalizable theorem statements beyond the rigorous identities captured in `ResonantSets`, `OscillatorChainModels`, `KineticWaveProperties`, and `HydrodynamicIdentities`.
- **Source discrepancies**: Seven minor statement discrepancies identified in `arXiv:2606.01358v1` are accompanied by compiling standard-Lean-axioms counterexamples and sharp repaired theorems (with all downstream proofs intact), documented under [`## Formalization Notes`](#formalization-notes) below.

---

## Verification Commands

```bash
lake build Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
lake exe runLinter --no-build Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
lake env .lake/build/bin/module-system Papers.arxiv_2606_01358 Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
```

---

## Module Map

| Module | LOC | Mathematical Content |
| :--- | ---: | :--- |
| [`PhononBoltzmann.lean`](Papers/arxiv_2606_01358/Prerequisites/Analysis/PDE/PhononBoltzmann.lean) | 1,489 | Brillouin torus `AddCircle (2 * Real.pi)` & `brillouinMeasure`, `fputDispersion`, `fputGroupVelocity`, resonant denominators `fputDenominatorPlus`/`Minus`, resonant map `fputResonantMap`, collision operator `fputCollisionOp`, Rayleigh–Jeans states, dispersive transport bounds, inhomogeneous norms |
| [`ResonantSets.lean`](Papers/arxiv_2606_01358/ResonantSets.lean) | 676 | Sec. 2.4: three- and four-phonon resonant sets, strict subadditivity of nearest-neighbor dispersion $\omega_\delta$, effective FPUT resonant set parametrization |
| [`OscillatorChainModels.lean`](Papers/arxiv_2606_01358/OscillatorChainModels.lean) | 386 | Sec. 5: $\mathrm{FPUT}(\alpha+\beta)$ potential & kernel, Toda lattice Taylor matching & kernel vanishing, $\mathrm{FPUT}\alpha$ normal-form resonant identity |
| [`KineticWaveProperties.lean`](Papers/arxiv_2606_01358/KineticWaveProperties.lean) | 700 | Sec. 6: four-way collision bracket symmetrization, mass/energy conservation, $H$-theorem and entropy dissipation characterization |
| [`ThermodynamicsAndLocalization.lean`](Papers/arxiv_2606_01358/ThermodynamicsAndLocalization.lean) | 416 | Sec. 6: Rayleigh–Jeans entropy $S(\beta,\gamma)$, Euler identity, thermodynamic partial identities, small-ball localized stationary solutions |
| [`RayleighJeansMoments.lean`](Papers/arxiv_2606_01358/RayleighJeansMoments.lean) | 860 | Sec. 7.1.1 (Theorem 1): condensation thresholds $c_1, c_2$ and complete classification of RJ equilibria with prescribed $(\mathcal{M}_0, \mathcal{E}_0)$ |
| [`EntropyMaximizers.lean`](Papers/arxiv_2606_01358/EntropyMaximizers.lean) | 898 | Sec. 7.1.2 (Theorem 2): Radon–Nikodym entropy maximization across interior, upper, and lower condensation regimes; condensation counterexamples & sharp repairs |
| [`CollisionalInvariants.lean`](Papers/arxiv_2606_01358/CollisionalInvariants.lean) | 1,261 | Sec. 7.2: collisional invariant predicates, smooth FPUT branch calculus, $L^1(\mathbb{T}) \to C^2((0,2\pi))$ regularization, nearest-neighbor dispersion $\omega_\delta$ |
| [`CollisionalClassification.lean`](Papers/arxiv_2606_01358/CollisionalClassification.lean) | 646 | Sec. 7.2 (Theorem 3): Lukkarinen–Spohn $L^1(\mathbb{T})$ classification of FPUT collisional invariants; sign-restriction counterexample & sharp repair |
| [`NearestNeighborResonantMap.lean`](Papers/arxiv_2606_01358/NearestNeighborResonantMap.lean) | 983 | Sec. 7.2: explicit biperiodic resonant map $h_\delta$ for $|\delta| < 1/2$, regularity, and energy conservation |
| [`NearestNeighborBranchCalculus.lean`](Papers/arxiv_2606_01358/NearestNeighborBranchCalculus.lean) | 529 | Sec. 7.2: global real angle lifts and partial derivative bounds $\partial_{\xi_2} h_\delta < 1$ for $|\delta| < 1/2$ |
| [`NearestNeighborClassification.lean`](Papers/arxiv_2606_01358/NearestNeighborClassification.lean) | 636 | Sec. 7.2 (Theorem 4): compactness of $K(\delta)$, finite-dimensionality of $C^1$ invariants for $\delta \in (0, 1/2)$, infinite-dimensionality at $\delta = 0$ |
| [`WeightedCollisionBounds.lean`](Papers/arxiv_2606_01358/WeightedCollisionBounds.lean) | 1,420 | Sec. 8.1–8.2: weighted spaces $\omega^\alpha L^\infty(\mathbb{T})$, Lemma 8.1 boundedness/Lipschitz estimates for $\alpha > -5/4$, optimality at $\alpha \le -5/4$ |
| [`InhomogeneousDispersiveEstimates.lean`](Papers/arxiv_2606_01358/InhomogeneousDispersiveEstimates.lean) | 1,405 | Sec. 8.1 (Theorem 9): fixed-$\xi_0$ resonant involution, fixed-$x$ weighted trilinear $L^\infty_\xi$/$L^1_\xi$/$L^2_\xi$ collision bounds, acoustic dispersive transport & time-convolution estimates |
| [`InhomogeneousDuhamelBounds.lean`](Papers/arxiv_2606_01358/InhomogeneousDuhamelBounds.lean) | 1,440 | Sec. 8.1 (Theorem 9): four-component space-time dispersive norm `InhomDispBound`, trilinear Duhamel operator `duhamelTril`, closed $\sqrt{1+T}$ estimate, clean measurable initial-data representative |
| [`InhomogeneousDispersivePicard.lean`](Papers/arxiv_2606_01358/InhomogeneousDispersivePicard.lean) | 1,051 | Sec. 8.1 (Theorem 9): Picard iteration in `InhomDispBound` and characteristic-ODE lift from clean representative $F_0 =^{\mathrm{a.e.}} F$ to general measurable small data $F$ |
| [`InhomogeneousDispersiveLWP.lean`](Papers/arxiv_2606_01358/InhomogeneousDispersiveLWP.lean) | 602 | Sec. 8.1 (Theorem 9): weighted-$L^\infty$ uniqueness (`eq_ae_of_isInhomogeneousFputSolutionOn_of_weightedLinfty_bdd`) and unconditional $\varepsilon^{-4}$-lifespan local well-posedness (`exists_inhomogeneousFputSolutionOn_quartic_lifespan`) |
| [`LocalWellPosedness.lean`](Papers/arxiv_2606_01358/LocalWellPosedness.lean) | 1,102 | Sec. 8.1–8.2 (Theorem 5, Theorem 9): homogeneous LWP/uniqueness/continuation in $\omega^\alpha L^\infty$, inhomogeneous $\varepsilon^{-2}$ LWP, unconditional Theorem 9 (`xiang_inhomogeneous_lwp_survey`) & non-vacuity witness |
| [`LinearizedOperator.lean`](Papers/arxiv_2606_01358/LinearizedOperator.lean) | 1,248 | Sec. 8.3: linearized operator $L = -A - K_1 + 2K_2$ around RJ states, collision frequency $a(\xi)$, kernel $K_2$, involution splitting |
| [`LinearizedOperatorL2.lean`](Papers/arxiv_2606_01358/LinearizedOperatorL2.lean) | 1,450 | Sec. 8.3 (Lemma 8.2): bounded self-adjoint $L^2(\mathbb{T})$ operators $A, K_1, K_2, L$, Dirichlet form $-\langle Lg, g \rangle \ge 0$, $\operatorname{Ker} L = \mathrm{Span}\{\mathfrak{f}, \omega\mathfrak{f}\}$ |
| [`LinearizedSemigroup.lean`](Papers/arxiv_2606_01358/LinearizedSemigroup.lean) | 247 | Sec. 8.3: self-adjoint contractive semigroup $e^{tL}$ on $L^2(\mathbb{T})$, resonant identity for $F^-$, denominator sign counterexample |
| [`CollisionFreqAsymptotics.lean`](Papers/arxiv_2606_01358/CollisionFreqAsymptotics.lean) | 1,490 | Sec. 8.3 (Lemma 8.3): strict positivity and two-sided asymptotics $a(\xi) \sim_{\beta,\gamma} |\sin(\xi/2)|^{5/3}$ for $\beta \ge 0, \gamma > 0$ |
| [`DenominatorMinusBounds.lean`](Papers/arxiv_2606_01358/DenominatorMinusBounds.lean) | 1,033 | Sec. 8.3–8.4: exact root localization and linear lower bounds for $F^-(\xi_0, \xi_1)$, branch change-of-variables Jacobian bounds |
| [`SymmetricK1Kernel.lean`](Papers/arxiv_2606_01358/SymmetricK1Kernel.lean) | 1,331 | Sec. 8.3–8.4: exact $2$-to-$1$ symmetric kernel `fputK1SymKernel`, algebraic bounds, printed $K_1$ kernel counterexample & sharp representation |
| [`WeightedKernelOperators.lean`](Papers/arxiv_2606_01358/WeightedKernelOperators.lean) | 1,080 | Sec. 8.3: negative-power integrability, $a^{1/2}$ multiplier, compactness of $a^{-1/2} K_2 a^{-1/2}$ via Hilbert–Schmidt kernel (Lemma 8.4), $L^2 \to L^4 \to L^\infty$ bounds |
| [`WeightedK1Compactness.lean`](Papers/arxiv_2606_01358/WeightedK1Compactness.lean) | 1,482 | Sec. 8.3: compactness of $a^{-1/2} K_1 a^{-1/2}$ (Lemma 8.5) and row $L^p$ estimates ($1 \le p < 2$) |
| [`LinearizedSpectralGap.lean`](Papers/arxiv_2606_01358/LinearizedSpectralGap.lean) | 1,214 | Sec. 8.3 (Proposition 8.6, Corollary 8.7, Overview Theorem 6): spectral gap of $\mathrm{Id} - \widetilde{K}$, coercivity, dissipation counterexample & repaired dissipation inequality |
| [`LinearizedDuhamel.lean`](Papers/arxiv_2606_01358/LinearizedDuhamel.lean) | 1,465 | Sec. 8.4 (Lemma 8.9): $L^\infty$ linearized semigroup realization `fputLinearizedSemigroupLinf`, Duhamel formula, and weak $\langle t \rangle^{1+\delta}$ pointwise growth |
| [`LinearizedKernelBounds.lean`](Papers/arxiv_2606_01358/LinearizedKernelBounds.lean) | 844 | Sec. 8.4: $K_1$ cutoff splitting and $K_2$ $L^2 \to L^\infty$ kernel bounds for Lemma 8.10 |
| [`PointwiseDecayBounds.lean`](Papers/arxiv_2606_01358/PointwiseDecayBounds.lean) | 682 | Sec. 8.4 (Lemma 8.8): time bracket $\langle t \rangle$, edge/bulk sets, uniform invertibility of the bulk Gram matrix for $\mathrm{Ker}\,L$, integrating-factor bounds |
| [`PointwiseDecay.lean`](Papers/arxiv_2606_01358/PointwiseDecay.lean) | 1,447 | Sec. 8.4 (Lemma 8.8, Lemma 8.10, Theorem 10, Overview Theorem 7): bulk energy ODE, iteration steps, and $\langle t \rangle^{-\frac{3}{5}(\mu+\nu)+\delta}$ pointwise decay |
| [`PerturbationNonlinearity.lean`](Papers/arxiv_2606_01358/PerturbationNonlinearity.lean) | 1,219 | Sec. 8.5: exact decomposition $\mathfrak{f}^{-1}\mathcal{C}(\mathfrak{f}(1+g)) = Lg + \mathcal{Q}(g) + \mathcal{C}(g)$, $(\ker L)^\perp$ invariance, weighted $L^\infty$ bounds, quadratic perturbation counterexample |
| [`NonlinearDuhamel.lean`](Papers/arxiv_2606_01358/NonlinearDuhamel.lean) | 460 | Sec. 8.5: nonlinear perturbation Duhamel formula and $(\ker L)^\perp$ conservation |
| [`NonlinearBootstrap.lean`](Papers/arxiv_2606_01358/NonlinearBootstrap.lean) | 816 | Sec. 8.5: $\mathcal{B}_t$ bootstrap norm, time-convolution estimates, and closed bootstrap inequality |
| [`NonlinearStability.lean`](Papers/arxiv_2606_01358/NonlinearStability.lean) | 544 | Sec. 8.5 & 8.1 (Theorem 11, Overview Theorem 8): global nonlinear stability around RJ equilibria and non-equilibrium odd perturbation witness |
| [`HydrodynamicIdentities.lean`](Papers/arxiv_2606_01358/HydrodynamicIdentities.lean) | 1,363 | Sec. 9–12: positive-definite hydrodynamic $A, D$ matrices, diagonalizability of $A^{-1}D$, degenerate $\kappa/\nu$ moments, Green–Kubo covariance & conjugation identities, fermionic $[0,1]$-invariance signs |

---

## Source-to-Lean Correspondence

| Compiled Source Result (`arXiv:2606.01358v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2.4: Resonant sets & subadditivity | `ResonantSets` | `nearestNeighborDispersion_strict_subadd`, `quadraticResonantSet_*`, `cubicResonantSet_*`, `effectiveCubicResonantSet_fputDispersion_eq` |
| Sec. 5: Oscillator chains, Toda & FPUT$\alpha$ | `OscillatorChainModels` | `fputAlphaBetaKernel`, `toda_kinetic_kernel_eq_zero`, `fputAlpha_normalForm_resonant_identity`, `fputAlphaBeta_effective_symbol_sq_eq_kernel` |
| Sec. 6: Conservation, $H$-theorem, RJ thermodynamics, small balls | `KineticWaveProperties`, `ThermodynamicsAndLocalization` | `phononMass_fputCollisionOp_eq_zero`, `phononEnergy_fputCollisionOp_eq_zero`, `fput_entropy_dissipation_nonneg`, `fput_entropy_dissipation_eq_zero_iff`, `rj_euler_identity`, `rj_thermodynamic_relations`, `exists_ball_fputCollisionOp_eq_zero` |
| Sec. 7.1.1, **Theorem 1**: Prescribed-moment RJ equilibria | `RayleighJeansMoments` | `existsUnique_rjEquilibrium_interior`, `existsUnique_rjEquilibrium_upperThreshold`, `existsUnique_rjEquilibrium_lowerThreshold`, `not_exists_rjEquilibrium_outside_thresholds` |
| Sec. 7.1.2, **Theorem 2**: Entropy maximizers & condensation | `EntropyMaximizers` | `existsUnique_entropyMaximizer_interior`, `isEntropyMaximizer_upperCondensation_iff`, `isEntropyMaximizer_lowerCondensation_iff`, `counterexample_printed_*` |
| Sec. 7.2, **Theorem 3**: $L^1$ FPUT collisional invariants | `CollisionalInvariants`, `CollisionalClassification` | `fput_collisional_invariants_L1`, `finrank_l1FputCollisionalInvariantSubmodule`, `fput_collisional_invariant_neg_one_counterexample` |
| Sec. 7.2, **Theorem 4**: Finite-dimensionality for $\delta \in (0,1/2)$ & sharpness at $\delta = 0$ | `NearestNeighborClassification` | `finiteDimensional_c1CollisionalInvariants_of_mem_Ioo`, `not_finiteDimensional_c1CollisionalInvariants_zero` |
| Sec. 8.1 **Theorem 5** & Sec. 8.2 **Lemma 8.1**: Collision boundedness & homogeneous LWP | `WeightedCollisionBounds`, `LocalWellPosedness` | `fputCollisionOp_bounded_weightedLinfty`, `fputMajorantKernel_not_integrable_of_le_neg_five_fourths`, `homogeneous_fput_local_well_posedness`, `inhomogeneous_fput_local_well_posedness` |
| Sec. 8.1 **Theorem 9**: Dispersive $\varepsilon^{-4}$-lifespan inhomogeneous LWP | `InhomogeneousDispersiveEstimates`, `InhomogeneousDuhamelBounds`, `InhomogeneousDispersivePicard`, `InhomogeneousDispersiveLWP`, `LocalWellPosedness` | `exists_inhomogeneousFputSolutionOn_quartic_lifespan`, `eq_ae_of_isInhomogeneousFputSolutionOn_of_weightedLinfty_bdd`, `xiang_inhomogeneous_lwp_survey`, `exists_xiang_inhomogeneous_lwp_witness` (unconditional) |
| Sec. 8.3, **Lemma 8.2**: Kernel of the linearized operator $L$ | `LinearizedOperatorL2` | `ker_fputLinearizedOpLp_eq_span`, `rayleighJeansL2_linearIndependent` |
| Sec. 8.3, **Lemma 8.3**: Positivity and asymptotics of $a(\xi)$ | `CollisionFreqAsymptotics` | `exists_fputCollisionFreq_asymptotics`, `fputCollisionFreq_pos_iff` |
| Sec. 8.3, **Lemmas 8.4–8.5**: Compactness of $a^{-1/2} K_2 a^{-1/2}$ and $a^{-1/2} K_1 a^{-1/2}$ | `WeightedKernelOperators`, `WeightedK1Compactness` | `isCompactOperator_fputWeightedK2Lp`, `isCompactOperator_fputWeightedK1Lp` |
| Sec. 8.3 **Proposition 8.6**, **Corollary 8.7**, **Overview Theorem 6** | `LinearizedSpectralGap` | `fputLinearizedOpLp_coercive_of_weighted_orthogonal`, `fputLinearizedSemigroupLp_repaired_dissipation_le`, `counterexample_corodissi_overview_thm6` |
| Sec. 8.4 **Lemmas 8.8, 8.9, 8.10**, **Theorem 10**, **Overview Theorem 7** | `LinearizedDuhamel`, `PointwiseDecay` | `fputLinearizedSemigroup_weak_Linfty_bound`, `exists_bulkL2EnergySq_decay`, `exists_pointwise_step_global`, `exists_pointwise_step_bulk`, `fputLinearizedSemigroup_pointwise_decay`, `overview_thm7_decay_linear_semigroup` |
| Sec. 8.5 **Theorem 11**, **Overview Theorem 8** | `PerturbationNonlinearity`, `NonlinearDuhamel`, `NonlinearBootstrap`, `NonlinearStability` | `fputCollisionOp_rayleighJeans_perturbation`, `isHomogeneousFputSolutionOn_perturbation_duhamel`, `bootstrap_inequality`, `fput_nonlinear_stability`, `overview_thm8_nonlinear_stability`, `exists_nontrivial_nonlinearStability_data` |
| Sec. 9–12: Hydrodynamic, degenerate, Green–Kubo & quantum identities | `HydrodynamicIdentities` | `hydrodynamicAMatrix_posDef`, `hydrodynamicAMatrix_inv_mul_DMatrix_diagonalizable`, `kappa2_sq_lt_kappa1_mul_kappa3`, `hasDerivAt_tilted_gibbs_expectation_zero`, `harmonic_energy_current_identity`, `qke_fermion_bracket_nonneg_at_zero`, `qke_fermion_bracket_nonpos_at_one` |

---

## Formalization Notes

Seven minor statement discrepancies identified in the compiled LaTeX source of `arXiv:2606.01358v1` (`Final_version_kinetic_theory_of_oscillator_chains.tex`) are accompanied by compiling standard-Lean-axioms counterexamples and sharp repaired theorems (with all downstream proofs intact):

1. **Lower-condensation formula in Theorem 2(iii)** (Section 7.1.2, `Final_version_kinetic_theory_of_oscillator_chains.tex:2275-2280`, `arXiv:2606.01358v1`):
   - For a normalized continuous dispersion $\omega$ with $\min \omega = a \ge 0$, $\max \omega = 1$, and thresholds $a \le c_1 < c_2 \le 1$, item (iii) covers $a < \mathcal{E}_0 / \mathcal{M}_0 \le c_1$ but prints $\mathcal{M}(\mathfrak{f}_{\beta,\gamma}) = \frac{\mathcal{M}_0 - \mathcal{E}_0}{1 - c_1}$, $\mathcal{E}(\mathfrak{f}_{\beta,\gamma}) = c_1 \frac{\mathcal{M}_0 - \mathcal{E}_0}{1 - c_1}$, and singular mass/energy $\frac{1}{1 - c_1}(\mathcal{E}_0 - c_1 \mathcal{M}_0)$ supported where $\omega$ is maximal. Because $\mathcal{E}_0 \le c_1 \mathcal{M}_0$ and $c_1 < 1$, the printed singular mass is strictly negative when $\mathcal{E}_0 / \mathcal{M}_0 < c_1$, and condensation occurs at the minimum $\omega = a$ rather than at $\omega = 1$:
     $$\mathcal{M}(\mathfrak{f}_{\beta,\gamma}) = \frac{\mathcal{E}_0 - a \mathcal{M}_0}{c_1 - a}, \qquad \mathcal{M}(\lambda_{\mathrm{sing}}) = \frac{c_1 \mathcal{M}_0 - \mathcal{E}_0}{c_1 - a}, \qquad \mathcal{E}(\lambda_{\mathrm{sing}}) = a\,\frac{c_1 \mathcal{M}_0 - \mathcal{E}_0}{c_1 - a}.$$
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_printed_lowerCondensation_singularMass` (`EntropyMaximizers.lean`), using `lowCuspDispersion` ($\omega_{\mathrm{low}}(\xi) = |\sin(\xi/2)|^{1/2}$) at $(\mathcal{M}_0, \mathcal{E}_0) = (1, c_1/2)$.
   - **Sharp repair**: `Papers.arxiv_2606_01358.isEntropyMaximizer_lowerCondensation_iff` and `Papers.arxiv_2606_01358.exists_entropyMaximizer_lowerCondensation` (`EntropyMaximizers.lean`).

2. **Singular mass parameter in Theorem 2(ii)** (Section 7.1.2, `Final_version_kinetic_theory_of_oscillator_chains.tex:2273`, `arXiv:2606.01358v1`):
   - For $c_2 \le \mathcal{E}_0 / \mathcal{M}_0 < 1$, line 2273 prints the singular mass as $\frac{1}{1-\beta}(\mathcal{E}_0 - \beta \mathcal{M}_0)$ using the Lagrange multiplier $\beta$ instead of the threshold $c_2$ (whereas the proof at line 2325 derives $\frac{1}{1-c_2}(\mathcal{E}_0 - c_2 \mathcal{M}_0)$); since $\beta = -\gamma < 0 < c_2$, these differ whenever $\mathcal{E}_0 < \mathcal{M}_0$.
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_printed_upperCondensation_singularMass` (`EntropyMaximizers.lean`), using `highCuspDispersion` ($\omega_{\mathrm{high}}(\xi) = 1 - (1 - |\sin(\xi/2)|)^{1/4}$) at $(\mathcal{M}_0, \mathcal{E}_0) = (1, (c_2 + 1)/2)$.
   - **Sharp repair**: `Papers.arxiv_2606_01358.isEntropyMaximizer_upperCondensation_iff` and `Papers.arxiv_2606_01358.exists_entropyMaximizer_upperCondensation` (`EntropyMaximizers.lean`).

3. **Sign restriction on $L^1(\mathbb{T})$ collisional invariants in Theorem 3** (Section 7.2, `Final_version_kinetic_theory_of_oscillator_chains.tex:2350-2355`, `arXiv:2606.01358v1`):
   - Theorem 3 states that every $L^1(\mathbb{T})$ collisional invariant $g$ takes the form $g = c_1 + c_2 \omega$ with $c_1, c_2 \ge 0$. However, the defining collisional-invariant equation (Eq. (7.9)) is linear in $g$ (arising from $g = 1/f$ where physical distributions satisfy $f > 0$), so general $L^1(\mathbb{T})$ solutions have arbitrary real coefficients $c_1, c_2 \in \mathbb{R}$.
   - **Counterexample**: `Papers.arxiv_2606_01358.fput_collisional_invariant_neg_one_counterexample` (`CollisionalClassification.lean`), showing $g \equiv -1$ is an integrable collisional invariant admitting no representation with $c_1, c_2 \ge 0$.
   - **Sharp repair**: `Papers.arxiv_2606_01358.fput_collisional_invariants_L1` and `Papers.arxiv_2606_01358.finrank_l1FputCollisionalInvariantSubmodule` (`CollisionalClassification.lean`).

4. **Sign in the resonant denominator $F^-(\xi_0, \xi_1)$** (Section 8.3, `Final_version_kinetic_theory_of_oscillator_chains.tex:2751`, `arXiv:2606.01358v1`):
   - Line 2751 prints $F^-(\xi_0, \xi_1) = [\cos(\xi_0/2) - \cos(\xi_1/2)]^2 - 4\sin(\xi_0/2)\sin(\xi_1/2)$, whereas the squared Jacobian on the effective resonant manifold has a plus sign inside the cosine bracket:
     $$F^-_{\mathrm{actual}}(\xi_0, \xi_1) = \left[\cos\!\left(\frac{\xi_0}{2}\right) + \cos\!\left(\frac{\xi_1}{2}\right)\right]^2 - 4\sin\!\left(\frac{\xi_0}{2}\right)\sin\!\left(\frac{\xi_1}{2}\right).$$
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_printed_fputDenominatorMinus_sign` (`LinearizedSemigroup.lean`), evaluating at the effective resonance $(\xi_0, \xi_1, \xi_2, \xi_3) = (2\pi/3, \pi/3, 4\pi/3, 5\pi/3)$.
   - **Sharp repair**: `PhononBoltzmann.fputDenominatorMinus` (`Papers/arxiv_2606_01358/Prerequisites/Analysis/PDE/PhononBoltzmann.lean`) and `Papers.arxiv_2606_01358.fputDenominatorMinus_resonant_eq` (`LinearizedSemigroup.lean`).

5. **Multiplicity factor of $2$ in the symmetric kernel $K_1(\xi, \xi_1)$** (Section 8.3, `Final_version_kinetic_theory_of_oscillator_chains.tex:2744`, `arXiv:2606.01358v1`):
   - Line 2744 prints $K_1(\xi, \xi_1) = \frac{\mathbf{1}_{F^-_{0,1} > 0}}{\sqrt{F^-_{0,1}}} \omega\omega_1\omega_2\omega_3 \mathfrak{f}_2 \mathfrak{f}_3$. Because $h(\xi_0, \xi_2) = \xi_1$ has two symmetric preimages $\xi_2, \xi_3 \in (0, 2\pi)$ for each $(\xi_0, \xi_1)$ with $F^-_{0,1} > 0$, pulling back the $\xi_2$-integral to $\xi_1$ introduces a factor of $2$.
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_printed_fputK1Kernel_factor` (`SymmetricK1Kernel.lean`), showing at $\beta = 0, \gamma = 1, g \equiv 1, \xi_0 = \pi$ that the printed kernel integral equals half of `fputLinearizedK1 0 1 g ξ₀`.
   - **Sharp repair**: `Papers.arxiv_2606_01358.fputK1SymKernel` and `Papers.arxiv_2606_01358.fputLinearizedK1_eq_integral_symKernel` (`SymmetricK1Kernel.lean`).

6. **Orthogonality condition in Corollary 8.7 and Overview Theorem 6** (Sections 8.1 and 8.3, `Final_version_kinetic_theory_of_oscillator_chains.tex:2498-2506, 2827-2833`, `arXiv:2606.01358v1`):
   - Both statements assume $g_0 \in L^2(\mathbb{T})$ with $g_0 \perp_{L^2_a} \operatorname{Ker} L$ and conclude $\int_0^\infty \int_{\mathbb{T}} a(\xi) |e^{tL} g_0(\xi)|^2\,\mathrm{d}\xi\,\mathrm{d}t \lesssim \|g_0\|_{L^2}^2$. Since $e^{tL}$ is self-adjoint on flat $L^2(\mathbb{T})$ and preserves $(\operatorname{Ker} L)^\perp$ rather than $(\operatorname{Ker} L)^{\perp_a}$ (and $a \cdot \operatorname{Ker} L \neq \operatorname{Ker} L$), a nonzero $g_0 \in (\operatorname{Ker} L)^{\perp_a}$ has a constant-in-time $L^2$-projection onto $\operatorname{Ker} L$ causing the unprojected $L^2_a$ time integral to diverge linearly as $T \to \infty$. Projecting $(e^{tL} g_0)^{\perp_a}$ modulo $\operatorname{Ker} L$ yields the sharp inequality for all $g_0 \in L^2(\mathbb{T})$.
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_corodissi_overview_thm6` (`LinearizedSpectralGap.lean`).
   - **Sharp repair**: `Papers.arxiv_2606_01358.fputLinearizedSemigroupLp_repaired_dissipation_le` (`LinearizedSpectralGap.lean`).

7. **Cross-monomials in the quadratic perturbation operator $\mathcal{Q}(g)$** (Section 8.5, `Final_version_kinetic_theory_of_oscillator_chains.tex:3239`, `arXiv:2606.01358v1`):
   - Expanding $\mathfrak{f}_0^{-1}\mathcal{C}(\mathfrak{f}(1+g)) = Lg + \mathcal{Q}(g) + \mathcal{C}(g)$ produces all six quadratic monomials $g_i g_j$ ($0 \le i < j \le 3$) weighted by the complementary equilibrium factors:
     $$\mathfrak{f}_1\mathfrak{f}_2\mathfrak{f}_3(g_2 g_3 + g_1 g_3 + g_1 g_2) + \mathfrak{f}_0\mathfrak{f}_2\mathfrak{f}_3(g_2 g_3 + g_0 g_3 + g_0 g_2) - \mathfrak{f}_0\mathfrak{f}_1\mathfrak{f}_3(g_1 g_3 + g_0 g_3 + g_0 g_1) - \mathfrak{f}_0\mathfrak{f}_1\mathfrak{f}_2(g_1 g_2 + g_0 g_2 + g_0 g_1),$$
     whereas line 3239 prints only $\frac{2}{\mathfrak{f}_0} \int \frac{\omega_0\omega_1\omega_2\omega_3}{\sqrt{F^+_{0,2}}} [\mathfrak{f}_2\mathfrak{f}_3 g_2 g_3 - \mathfrak{f}_0\mathfrak{f}_1 g_0 g_1]\,\mathrm{d}\xi_2$, omitting the four cross-monomials and the third equilibrium factor in each term.
   - **Counterexample**: `Papers.arxiv_2606_01358.counterexample_printed_fputPerturbQuad` (`PerturbationNonlinearity.lean`), showing at $g \equiv 1$ and $\xi_0 = \pi$ that `fputPerturbQuad` vanishes while `fputPerturbQuadPrinted` is strictly negative for all $\beta, \gamma > 0$.
   - **Sharp repair**: `Papers.arxiv_2606_01358.fputPerturbQuad` and `Papers.arxiv_2606_01358.fputCollisionOp_rayleighJeans_perturbation` (`PerturbationNonlinearity.lean`).
