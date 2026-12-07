# A Structure-Preserving Decorated Particle Method for the Vlasov–Poisson System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, geometric Lie–Poisson constructions,
decorated-particle moment initialization, spatially and temporally discretized Scovel–Weinstein
Hamiltonian dynamics, and one-dimensional periodic continuous Galerkin convergence theory from
`arXiv:2605.21794v1`.

## Source & Attribution

- **Title**: *A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson System*
- **Author(s)**: Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, Qi Tang
- **Copyright**: Copyright © 2026 Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, Qi Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21794 (`arXiv:2605.21794v1`, submitted 20 May 2026); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2605_21794` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and
zero open-conjecture hypotheses.

Every mathematical definition, Lie–Poisson bracket, Poisson map, initialization procedure,
semi-discrete and leapfrog Hamiltonian scheme, exact Green's potential, continuous Galerkin
convergence theorem, sharpness lower bound, analytical test-particle system, and appendix
derivation in Sections 2–6, Sections 7.1–7.2, and Appendices A–B of `arXiv:2605.21794v1` is
formalized. Empirical simulation plots, phase-space snapshots, and serial runtime comparisons in
Section 7 (`sec:numerical`) are numerical experiments rather than mathematical theorems; the
underlying 3-cluster 15-DOF periodic cosine test-particle Hamiltonian system (`sec:toy-example`) and root-mean-square electric-field amplitude diagnostic are formalized in `DiscreteCGHamiltonian.lean`. Four minor statement
discrepancies in `arXiv:2605.21794v1` are documented with compiling counterexamples and sharp
repairs under [`## Formalization Notes`](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_21794.lean` | All | Top-level umbrella re-exporting all 19 modules |
| `Papers/arxiv_2605_21794/HeisenbergTrivialization.lean` | §3.2, App. A–B | $d$-dimensional Heisenberg group $\mathcal{B}$, left trivialization $\lambda : T^*\mathcal{B} \to \mathcal{B} \times \mathfrak{b}^*$, Liouville $1$-form $\theta$, symplectic $2$-form $\omega_{\mathcal{B}\times\mathfrak{b}^*} = -d\theta$, Hamilton equations, and bracket $\{\cdot,\cdot\}_{\mathcal{B}\times\mathfrak{b}^*}$ with Jacobi identity |
| `Papers/arxiv_2605_21794/ScovelWeinsteinBracket.lean` | §3.2, §5 | Phase reduction $\mathcal{B}\times\mathfrak{b}^* \to \mathcal{P}_2$, Poisson submersion, Casimir invariance of $\psi^*$, 1D1V bracket `\label{eq:lp1d}`, and $N_p$-particle product bracket |
| `Papers/arxiv_2605_21794/PhaseSpaceLiePoisson.lean` | §2, §3.1 | Continuum Vlasov–Poisson operators & Hamiltonian, observable Lie algebra $\mathfrak{g} = C^\infty(\mathbb{R}^{2d})$, Lie–Poisson bracket on $\mathfrak{g}^*$, weak Vlasov recovery, and Klimontovich PIC Poisson map $\Gamma_0$ |
| `Papers/arxiv_2605_21794/TaylorMomentTruncation.lean` | §3.2 | Canonical Heisenberg group bridges (`HeisenbergGroupN`, `TauCeti.HeisenbergGroup`), direct sum $\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$, Taylor ideals $\mathcal{I}_k \subset \mathfrak{s}$ & non-ideal witness in $\mathfrak{g}$, quotient Lie algebras $\mathfrak{s}_k$, $\pi_k$, $\pi_k^*$, and jet moments |
| `Papers/arxiv_2605_21794/ScovelWeinsteinMap.lean` | §3.2 | Scovel–Weinstein maps $\Gamma$, $\Gamma_k$, $\bm{\Gamma}_k$, $\Gamma_2$, $\bm{\Gamma}_2$, Poisson map theorems, Klimontovich recovery, Guillemin–Sternberg collectivization, and $d=1, k=3$ quadrupole benchmark |
| `Papers/arxiv_2605_21794/PrescribedDynamics.lean` | §3.3, §3.4 | Prescribed-potential SWPIC Hamiltonian, equations of motion `\label{eq:sw_prescribed_potential}`, equivalence with linearized canonical characteristics, and periodic torus $\mathcal{Q} = \mathbb{T}^d$ Poisson descent |
| `Papers/arxiv_2605_21794/VariationalPoisson.lean` | §3.1, §3.4 | Hilbert-space Riesz variational solver, Fréchet derivative of electrostatic field energy, spatial $H^1$ Galerkin subspaces $\mathcal{E}$, dipole-corrected SWPIC Poisson solver `\label{eq:swpic_poisson}`, and zero-dipole PIC reduction |
| `Papers/arxiv_2605_21794/SelfConsistentDynamics.lean` | §3.4 | Self-consistent SWPIC Hamiltonian `\label{eq:sw_hamiltonian}`, equations of motion `\label{eq:swpic_dynamics}` on $\mathbb{R}^d$ and periodic 1D, energy & $\psi^*_a$ conservation, and weak modified Vlasov–Poisson collectivization |
| `Papers/arxiv_2605_21794/SelfConsistentPIC.lean` | §3.1, §3.4 | Self-consistent PIC Hamiltonian dynamics for $S_h = \delta$ and smooth $S_h$, weak modified VP collectivization along $\Gamma_0$, concrete two-mode periodic Fourier Galerkin subspace, smooth-$S_h$ vs pointwise force counterexample, and non-vacuity benchmark |
| `Papers/arxiv_2605_21794/ClusterInitialization.lean` | §4.1, §4.2 | Cluster moment initialization on $\mathbb{R}^d$ and $\mathbb{T}^d$, affine Taylor and fundamental Fourier sine moment-matching characterizations, mean-placement collapse, two-particle recovery, and cubic narrow-cluster bound |
| `Papers/arxiv_2605_21794/PeriodicGreens.lean` | §6 | Centered periodic displacement $r(q) \in (-L/2, L/2]$, single-source periodic monopole and dipole Green's potentials `\label{eq:solution}`, off-particle smoothness, and jump laws `\label{eq:jumps}` |
| `Papers/arxiv_2605_21794/PeriodicPoisson1D.lean` | §5, §6 | Distributional periodic Poisson solvability and uniqueness, neutrality $n_0 L = \sum_a \psi^*_a$, periodic Weyl lemma, and multi-particle superposition |
| `Papers/arxiv_2605_21794/PeriodicMeshPoly.lean` | §5, §6 | Periodic finite element partitions $\mathcal{T}_h$, quasi-uniformity, uniform meshes, and univariate polynomial $L^\infty$–$L^2$ inverse inequalities |
| `Papers/arxiv_2605_21794/PeriodicCG.lean` | §5, §6 | Periodic $C^0$ Lagrange spaces and zero-mean CG spaces $V_h^{(k)}$ ($k \ge 1$), Poincaré–Wirtinger coercivity, and unique discrete Galerkin solutions `\label{eq:galerkin}` |
| `Papers/arxiv_2605_21794/PeriodicStiffness.lean` | §5 | 1D1V charge density pairing & neutrality, periodic $P_1$ Lagrange hat basis, stiffness matrix $A$ with exact 1D kernel $\mathrm{span}\{\mathbf{1}\}$, uncentered-RHS counterexample, and unique neutralized solvability `\label{eq:lin-sys}` |
| `Papers/arxiv_2605_21794/DiscreteCGHamiltonian.lean` | §5, §7.1, §7.2 | Spatially discretized Hamiltonian $H_h$, semi-discrete flow `\label{eq:sw-evolution}`, time-reversible volume-preserving leapfrog step, 3-cluster 15-DOF cosine test-particle system `\label{eq:swpic_test_particle}`, and $E_{\mathrm{amp}}$ |
| `Papers/arxiv_2605_21794/GalerkinConvergence.lean` | §6 | Exact $L^2((0, L))$ norm, Céa $O(h^{1/2})$ $H^1$ bound, and Aubin–Nitsche $O(h^{3/2})$ $L^2$ duality bound `\label{eq:proof-monopole}` for the monopole CG approximation ($k \ge 1$) |
| `Papers/arxiv_2605_21794/DipoleConvergence.lean` | §6 | Explicit $P_1$ dipole CG solution, $H^1$-orthogonal bubble decomposition for arbitrary degree $k \ge 1$, and $O(h^{1/2}\lvert p^*\rvert)$ dipole $L^2$ bound `\label{eq:proof-dipole}` |
| `Papers/arxiv_2605_21794/GalerkinSharpness.lean` | §6 | Combined single-source and multi-particle $O(h^{1/2})$ $L^2$ convergence, arbitrary-degree best-approximation sharpness lower bound, and impossibility of higher rates $h^\alpha$ ($\alpha > 1/2$) |

## Key Formalized Results

- **Heisenberg left trivialization & Scovel–Weinstein Poisson maps** (`HeisenbergTrivialization`,
  `ScovelWeinsteinBracket`, `TaylorMomentTruncation`, `ScovelWeinsteinMap`):
  `neg_extDeriv_leftTrivializedLiouvilleOneForm`, `extDeriv_leftTrivializedSymplecticForm`,
  `leftTrivializedPoissonBracket_jacobi`, `leftTrivializedPoissonBracket_comp_forgetPhase`,
  `heisenbergLieEquivAffine`, `taylorVanishingIdeal`, `not_lieIdeal_taylorVanishingSubmodule`,
  `scovelWeinsteinGamma_poisson`, `scovelWeinsteinGammaK_poisson`, `multiParticleSWGammaK_poisson`,
  and `multiParticleSWGamma2_collectivization`.
- **Prescribed & self-consistent SWPIC / PIC Hamiltonian dynamics** (`PrescribedDynamics`,
  `VariationalPoisson`, `SelfConsistentDynamics`, `SelfConsistentPIC`):
  `prescribedSW_iff_canonical_and_linearized`, `torusMultiParticleSWBracket_jacobi`,
  `existsUnique_swpic_poisson`, `multiParticleSWHamVecField_swpic_volume`,
  `multiParticleSWHamVecField_swpic_periodic1D`,
  `hasDerivAt_multiMonopoleDipolePairing_swpic_selfConsistent_volume`,
  `selfConsistentPICHamVecField_pointwise`, `selfConsistentPICHamVecField_mollified_volume`, and
  `hasDerivAt_klimontovichMap_pic_selfConsistent_volume`.
- **Cluster moment initialization & discretized 1D1V scheme** (`ClusterInitialization`,
  `PeriodicStiffness`, `DiscreteCGHamiltonian`):
  `cluster_affine_moment_matching_iff`, `cluster_fourier_moment_matching_iff`,
  `cluster_mean_placement_collapse`, `cluster_two_particle_recovery`,
  `periodicClusterDisp_sub_euclidean_le`, `periodicStiffnessMatrix_mulVec_eq_zero_iff`,
  `existsUnique_periodicNeutralLinSys`, `multiParticleSWHamVecField_swDiscreteHamiltonian`,
  `swLeapfrogStep_time_reversible`, `measurePreserving_swLeapfrogStep`, and
  `multiParticleSWHamVecField_testParticle`.
- **Exact 1D periodic Green's potentials & sharp $O(h^{1/2})$ CG $L^2$ convergence**
  (`PeriodicGreens`, `PeriodicPoisson1D`, `GalerkinConvergence`, `DipoleConvergence`,
  `GalerkinSharpness`):
  `periodic_poisson_1d_iff_and_unique`, `hasJumpAt_exactSingleSourcePotential`,
  `hasJumpAt_deriv_exactSingleSourcePotential`, `monopole_h1_error_le`, `monopole_l2_error_le`,
  `dipole_l2_error_le`, `singleSource_cg_l2_error_le`, `singleSource_cg_Lp2_error_le`,
  `multiParticle_cg_l2_error_le`, `singleSource_cg_l2_sharp_lower_bound`, and
  `singleSource_cg_no_higher_rate`.

## Formalization Notes

Four minor statement discrepancies in `arXiv:2605.21794v1` were encountered during formalization.
Each note below identifies the exact compiled LaTeX location, cites a compiling counterexample
theorem proved under standard Lean axioms on the paper's mathematical carriers satisfying all
standing assumptions, and points to the repaired statement proved in the formalization.

1. **Self-consistent PIC momentum equation for smooth shape functions $S_h$ (`main.tex:169–179`,
   `\label{eq:pic_poisson}` and `\label{eq:pic_dynamics}`)**:
   - *Compiled statement (`arXiv:2605.21794v1`, `main.tex:169–179`)*: For a spatial Galerkin
     subspace $\mathcal{E} \subset H^1(\mathbb{R}^d)$ and shape function $S_h$, equation
     `\eqref{eq:pic_poisson}` defines $\varphi \in \mathcal{E}$ by
     $\forall v \in \mathcal{E},\; \epsilon_0 \langle \nabla\varphi, \nabla v\rangle = \langle e(\sum_{A=1}^{N_{\mathrm{PIC}}} \psi^*_A\,S_h(q - Q_A) - n_0), v\rangle$,
     and `\eqref{eq:pic_dynamics}` writes Hamilton's equations as $\dot{Q}_A = P_A / m$ and
     $\dot{P}_A = -e\,\nabla\varphi(Q_A)$.
   - *Discrepancy & repair*: While `\eqref{eq:pic_dynamics}` holds verbatim when $S_h = \delta$ is
     point evaluation (`main.tex:172`, proved in
     `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_pointwise`), differentiating the
     self-consistent field energy $\frac{\epsilon_0}{2}\|\nabla\varphi\|_{L^2}^2$ with respect to
     $Q_A$ for a smooth regularizing shape function $S_h$ (`main.tex:102, 172`) yields the
     shape-mollified force $\dot{P}_A = -e \int S_h(q - Q_A)\,\nabla\varphi(q)\,dq$ (matching
     `\eqref{eq:swpic_dynamics}` at $p^*_a = 0$), proved in
     `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_mollified_volume` and
     `Papers.arxiv_2605_21794.selfConsistentPICHamVecField_mollified_periodic1D`.
   - *Counterexample witness*:
     `Papers.arxiv_2605_21794.pic_dynamics_mollified_force_ne_pointwise_counterexample`
     (`Papers/arxiv_2605_21794/SelfConsistentPIC.lean`) constructs the two-mode periodic Fourier
     Galerkin subspace $\mathcal{E} = \mathrm{span}\{\sin q / \sqrt{\pi}, \cos q / \sqrt{\pi}\}$
     (`fourierGalerkinSubspace1D`), smooth unit-integral shape function
     $S_h(q) = \frac{1}{2\pi}(1 + \frac{1}{2}\cos q)$ (`fourierMollifier1D`), and charge-neutral
     two-marker state ($\psi^*_0 = 1$, $\psi^*_1 = -1$, $Q_0 = 0$, $Q_1 = \pi/2$), showing that
     the Hamiltonian force on marker $0$ is $\frac{1}{16\pi}$ whereas $-e\,\nabla\varphi(Q_0)$
     is $\frac{1}{4\pi}$.

2. **Two-particle cluster recovery signs and marker-weight scaling (`main.tex:447`, following
   `\label{eq:moment-def}`)**:
   - *Compiled statement (`arXiv:2605.21794v1`, `main.tex:447`)*: For a two-particle cluster
     $S_a = \{1, 2\}$ on $\mathcal{Q} = \mathbb{R}^d$ anchored at $(Q_a, P_a) =
     (\overline{Q}_1, \overline{P}_1)$, the discussion writes $(\overline{Q}_2, \overline{P}_2)
     \approx (Q_a + p^*_a, P_a - q^*_a)$.
   - *Discrepancy & repair*: Equation `\eqref{eq:moment-def}` (`main.tex:413–417`) defines
     $p^*_a = \overline{\psi}^*_2 (\overline{Q}_1 - \overline{Q}_2)$ and
     $q^*_a = \overline{\psi}^*_2 (\overline{P}_2 - \overline{P}_1)$, so even at unit weight
     $\overline{\psi}^*_2 = 1$ both signs are reversed and for general $\overline{\psi}^*_2 \ne 0$
     exact recovery is $(\overline{Q}_2, \overline{P}_2) =
     (Q_a - (\overline{\psi}^*_2)^{-1} p^*_a,\, P_a + (\overline{\psi}^*_2)^{-1} q^*_a)$, proved
     in `Papers.arxiv_2605_21794.cluster_two_particle_recovery`.
   - *Counterexample witness*:
     `Papers.arxiv_2605_21794.two_particle_recovery_sign_and_weight_counterexample`
     (`Papers/arxiv_2605_21794/ClusterInitialization.lean`) evaluates `initDecoratedCluster` on
     $\overline{\psi}^*_0 = \overline{\psi}^*_1 = 1$, $(\overline{Q}_0, \overline{P}_0) = (0, 0)$,
     and $(\overline{Q}_1, \overline{P}_1) = (1, 1)$, obtaining $(Q_a + p^*_a, P_a - q^*_a) =
     (-1, -1) \ne (1, 1)$.

3. **Background neutrality term in the nodal stiffness linear system (`main.tex:530–548`,
   `\label{eq:lin-sys}` and `\label{eq:rhs-assembly}`)**:
   - *Compiled statement (`arXiv:2605.21794v1`, `main.tex:530–548`)*: Expanding $\varphi_h(q) =
     \sum_{j=0}^{N-1} \Phi_j\,\phi_j(q)$ in the unconstrained nodal Lagrange hat basis
     $\{\phi_j\}_{j=0}^{N-1}$, equations `\eqref{eq:lin-sys}`–`\eqref{eq:rhs-assembly}` write
     $A\Phi = b$ with $b_j = \sum_{a=1}^{N_p}[\psi^*_a\,\phi_j(Q_a) - p^*_a\,\phi_j'(Q_a)]$.
   - *Discrepancy & repair*: Since $\sum_{j=0}^{N-1} \phi_j(q) = 1$, testing against $\phi_j$
     retains the neutralizing background term $-n_0 \int_0^L \phi_j(q)\,dq$; without subtracting
     it, $\sum_i (A\Phi)_i = 0$ while $\sum_j b_j = \sum_{a=1}^{N_p} \psi^*_a$. Subtracting
     $n_0 \int_0^L \phi_j(q)\,dq$ with $n_0 = (\sum_a \psi^*_a)/L$ (`periodicNeutralLoadVec`)
     restores compatibility and yields unique zero-mean-gauge solvability (`existsUnique_periodicNeutralLinSys`
     and `existsUnique_periodicNeutralLinSys_uniform`).
   - *Counterexample witness*:
     `Papers.arxiv_2605_21794.linSys_uncentered_rhs_unsolvable_counterexample`
     (`Papers/arxiv_2605_21794/PeriodicStiffness.lean`) constructs the $N = 2$ uniform mesh on
     $[0, 1]$ with $Q_0 = 1/4$, $\psi^*_0 = 1$, $p^*_0 = 0$, and $n_0 = 1$ ($n_0 L = \psi^*_0$),
     proving $\neg \exists \Phi \in \mathbb{R}^2,\; A\Phi = b$.

4. **Intermediate Hamiltonian vector field sign convention in Appendix B (`appendix.tex:145` vs
   `\label{eq:HamApp}` and `appendix.tex:154–182`)**:
   - *Compiled statement (`arXiv:2605.21794v1`, `appendix.tex:109–182`)*: Appendix B defines $X_H$
     via $\iota_{X_H}\omega_{\mathcal{B}\times\mathfrak{b}^*} = dH$ with
     $\omega_{\mathcal{B}\times\mathfrak{b}^*} = -d\theta$, then writes
     $\{f, g\}_{\mathcal{B}\times\mathfrak{b}^*} := X_f(g)$ on `appendix.tex:145` before displaying
     the coordinate expansion on `appendix.tex:154–182` (and `main.tex:263–290`).
   - *Discrepancy & repair*: Under $\iota_{X_H}\omega_{\mathcal{B}\times\mathfrak{b}^*} = dH$, the
     displayed coordinate bracket on `appendix.tex:154–182` and `main.tex:263–290` equals
     $X_g(f) = -X_f(g)$, as proved in `leftTrivializedPoissonBracket_eq_fderiv_hamVecField_right`
     and `leftTrivializedPoissonBracket_eq_neg_fderiv_hamVecField_left`.
   - *Counterexample witness*:
     `Papers.arxiv_2605_21794.appendix_line145_sign_counterexample`
     (`Papers/arxiv_2605_21794/HeisenbergTrivialization.lean`) evaluates both expressions on
     $f(y) = Q_0$ and $g(y) = q^*_0$ for any $d \ge 1$, proving
     $\{f, g\}_{\mathcal{B}\times\mathfrak{b}^*} = 1$ whereas $X_f(g) = -1$.
