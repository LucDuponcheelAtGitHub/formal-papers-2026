# A Variational Framework for Bond-Based Peridynamics with Spatially Varying Horizons

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prateek Prateek, Giuseppe Capobianco, Kai Partmann, Kerstin Weinberg,
Michael Ortiz, and Sigrid Leyendecker, *A variational framework for bond-based peridynamics with
spatially varying horizons and its asynchronous time integration* (`arXiv:2608.23121v2`), checked
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Missing factor of $1/2$ in the displayed micro-elastic internal potential energy term of
   the Lagrangian** (`chapter/constitutive_model.tex`, lines 40–47,
   unlabeled displayed Equation (26)):
   - **Compiled claim**: With the micro-elastic bond potential density defined in Equation (23)
     as
     $\pi_{ij}^{\mathrm{int}}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) = \frac{1}{2} c(\delta_j) s_{ij}^2(\mathbf{x}_{ij}) \|\mathbf{X}_{ij}\|$
     and summed in Equations (7)–(8) as
     $\Pi^{\mathrm{int}}(\mathbf{x}) = \sum_{i=1}^N \sum_{j \in \mathscr{H}_i} \pi_{ij}^{\mathrm{int}}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) V_j V_i$,
     Equation (26) (`chapter/constitutive_model.tex`, lines 40–47) displays
     $$L(\mathbf{x}, \dot{\mathbf{x}}, t) = \frac{1}{2}\sum_{i=1}^N \varrho_i V_i \|\dot{\mathbf{x}}_i\|^2 - \sum_{i=1}^N \sum_{j \in \mathscr{H}_i} c(\delta_j) s_{ij}^2 \|\mathbf{X}_{ij}\| V_j V_i - \Pi^{\mathrm{ext}}(\mathbf{x}, t),$$
     omitting the factor of $\frac{1}{2}$ from the internal potential energy contribution
     $\Pi^{\mathrm{int}}(\mathbf{x})$.
   - **Counterexample and formalization**: Under the paper's standing assumptions ($c(\delta_j) > 0$,
     $V_i > 0$, and any active bond with $s_{ij} \neq 0$), the internal potential term without
     $\frac{1}{2}$ equals $2\Pi^{\mathrm{int}}(\mathbf{x}) \neq \Pi^{\mathrm{int}}(\mathbf{x})$ and
     fails to differentiate to the micro-elastic pairwise force $\mathbf{f}_{ij}$ of Equation (24).
     In [`Papers/arxiv_2608_23121/Constitutive.lean`](Papers/arxiv_2608_23121/Constitutive.lean),
     `internalPotentialEnergy_microElastic_eq` and `microElasticLagrangian_eq` prove the exact
     identities with the $\frac{1}{2}$ factor, while
     `internalPotentialEnergy_microElastic_ne_double_of_nonzero`,
     `microElasticLagrangian_ne_omittedHalf_of_nonzero`, and
     `internalPotentialEnergy_microElastic_ne_double` establish the strict inequality on both
     general configurations and an explicit two-point configuration.

2. **Volume weight $V_j$ instead of $V_i$ in the dual-horizon accumulation step of Algorithms 1
   and 2** (`chapter/vi_section.tex`, Algorithm 1, lines 262–265 and 277–280, and Algorithm 2,
   lines 486–489):
   - **Compiled claim**: In the inner loop over $i \in \mathcal{K}(k)$ and $j \in \mathscr{H}_i$,
     Algorithms 1 and 2 accumulate the dual-horizon impulse onto node $j$ as
     $\mathbf{F}_j^\pm \mathrel{-}= w_i V_j \mathbf{f}_{ij}$ (multiplying by $V_j$ rather than
     $V_i$).
   - **Counterexample and formalization**: In the governing update Equations (48) and (52), the
     dual-horizon term at node $i$ sums over $j \in \mathcal{A}'(k, i)$ with weight
     $w_j V_j \mathbf{f}_{ji}$, which upon re-indexing $(i, j) \leftrightarrow (j, i)$ requires
     subtracting $w_i V_i \mathbf{f}_{ij}$ from node $j$ (using $V_i$, not $V_j$). Whenever
     $V_i \neq V_j$ on an active bond with $\mathbf{f}_{ij} \neq \mathbf{0}$, using $V_j$ violates
     total internal impulse balance by
     $\sum_{i \in \mathcal{K}(k)} \sum_{j \in \mathscr{H}_i} w_i V_j (V_i - V_j) \mathbf{f}_{ij}$.
     In
     [`Papers/arxiv_2608_23121/AsynchronousStepEuler.lean`](Papers/arxiv_2608_23121/AsynchronousStepEuler.lean),
     `pqAccumulatedImpulse_eq_avvInternalImpulsePlus` proves exact equivalence when weight $V_i$
     is used, `sum_pqErratumImpulse_eq` derives the exact imbalance formula for weight $V_j$, and
     `sum_pqErratumImpulse_twoPoint_ne_zero` constructs a concrete two-point witness with
     $V_0 = 1$, $V_1 = 2$ on `twoPotentialGrid` where total internal impulse balance fails.

3. **Synchronous trapezoidal left discrete external force time-index** (`chapter/vi_section.tex`,
   Equations (40)–(41)):
   - **Compiled claim**: For the trapezoidal velocity-Verlet quadrature on $[t^k, t^{k+1}]$,
     Equation (40) writes $\mathbf{b}_{d,n}^{\mathrm{ext},-}(\mathbf{x}^k, \mathbf{x}^{k+1}) =
     \frac{h}{2}\mathbf{b}_n^{k+1}$, whereas Equation (41) writes
     $\mathbf{b}_{d,n}^{\mathrm{ext},+}(\mathbf{x}^{k-1}, \mathbf{x}^k) = \frac{h}{2}\mathbf{b}_n^k$.
   - **Formalization**: In the forced discrete Euler–Lagrange equations (Equation (36)), the total
     external force at interior node $k+1$ is
     $\mathbf{b}_d^{\mathrm{ext},+}(\mathbf{x}^k, \mathbf{x}^{k+1}) + \mathbf{b}_d^{\mathrm{ext},-}(\mathbf{x}^{k+1}, \mathbf{x}^{k+2})$.
     With the literal time index $\mathbf{b}_n^{k+1}$ in Equation (40), this sum evaluates to
     $\frac{h}{2}(\mathbf{b}_n^{k+1} + \mathbf{b}_n^{k+2})$ (`paperEqs46_47ExtForce_del_sum` in
     [`Papers/arxiv_2608_23121/DiscreteMechanics.lean`](Papers/arxiv_2608_23121/DiscreteMechanics.lean),
     where the `paperEqs46_47ExtForce*` identifiers retain an earlier draft numbering and
     correspond to Equations (40)–(41) in the compiled preprint), rather than $h\,\mathbf{b}_n^{k+1}$.
     Using $\mathbf{b}_n^k$ for the left discrete force (`syncTrapezoidalExtForceMinus`) yields
     the standard trapezoidal sum $h\,\mathbf{b}_n^{k+1}$ (`syncTrapezoidalExtForce_del_sum`) and
     matches the synchronous limit of the AVV scheme (`isSyncVVStep_trapezoidal_iff`).
     `paperEqs46_47ExtForce_eq_trapezoidal_iff` proves that the literal formula agrees with
     standard trapezoidal quadrature if and only if $h = 0$ or $\mathbf{b}_n^{k+2} = \mathbf{b}_n^{k+1}$.

4. **Minor subscript and loop-indexing typos in Section 4** (`chapter/vi_section.tex`,
   Equations (39), (45)–(46), (50)–(51), and Algorithms 1–2):
   - Equation (39) sums $i = 0, \dots, N$ instead of $i = 1, \dots, N$
     (`syncTrapezoidal_index_convention` in `DiscreteMechanics.lean` records the index shift over
     arbitrary finite index sets `ι`).
   - Equations (45)–(46) and (50)–(51) write $M_k - 1$ as the upper limit of the local-time sum
     over $\tau$ instead of $M_i - 1$ (`g.M_loc i` in `AsyncTimeGrid` in `AsynchronousVI.lean`
     and `AsynchronousStepEuler.lean`).
   - Algorithms 1 and 2 include an extraneous inner $\sum_j$ inside the `for all j ∈ A(k, i)`
     loop for the $\mathbf{F}_i^\pm$ / $\mathbf{F}_i$ accumulation lines, whereas
     `pqAccumulatedImpulse` in `AsynchronousStepEuler.lean` sums each $(i, j)$ pair once.

## Source & Attribution

- **Title**: *A variational framework for bond-based peridynamics with spatially varying horizons and its asynchronous time integration*
- **Author(s)**: Prateek Prateek, Giuseppe Capobianco, Kai Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker
- **Copyright**: Copyright © 2026 Prateek Prateek, Giuseppe Capobianco, Kai Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23121 (`arXiv:2608.23121v2`); arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2608_23121` and are exported through the root
module `Papers/arxiv-2608.23121.lean`:

- [`Papers/arxiv-2608.23121/Defs.lean`](Papers/arxiv_2608_23121/Defs.lean):
  Spatial discretisation on `EuclideanSpace ℝ (Fin d)`, reference and deformed bond vectors,
  horizon family $\mathscr{H}_i$, proper horizon family $\mathscr{H}'_i$, dual-horizon family
  $\mathscr{H}'_i$ with neighborhood duality (`mem_dualHorizonFamily_iff`), kinetic and internal
  potential energies, dual-horizon and single-horizon internal force densities, total internal
  force balance (`sum_dualHorizonInternalForce_eq_zero`), 3D cross product, linear and angular
  momenta, total internal torque balance (`sum_cross_dualHorizonInternalForce_eq_zero`), and the
  non-uniform 1D bar geometry (`barRefPos`, `barHorizon`).
- [`Papers/arxiv-2608.23121/Constitutive.lean`](Papers/arxiv_2608_23121/Constitutive.lean):
  Bond stretch, micro-elastic potential $\pi^{\mathrm{int}}_{ij}$ and pairwise force density
  $\mathbf{f}_{ij}$ with exact Fréchet derivative (`hasFDerivAt_microElasticPotential`),
  calibrated micro-moduli $c(\delta)$ across 1D, 3D, plane-stress, and plane-strain regimes,
  critical stretch $s_c(\delta)$, bond damage indicator $\mu_{ij}$ and point damage $D_i$,
  CFL critical time-step bounds (`criticalTimeStep_le_regionCriticalTimeStep`), and the wave-bar
  velocity boundary condition (`barVelocityBC`).
- [`Papers/arxiv-2608.23121/VariationalEOM.lean`](Papers/arxiv_2608_23121/VariationalEOM.lean):
  Continuous Lagrange–d'Alembert principle (`LagrangeDAlembertPrinciple`), first variation of the
  dual-horizon action (`hasDerivAt_dualHorizonAction`), fundamental-lemma equivalence with the
  DHBB-PD equations of motion (`lagrangeDAlembert_iff_dualHorizonEOM`), reduction to
  single-horizon peridynamics for constant horizons, continuous linear and 3D angular momentum
  conservation (`linearMomentum_const_of_dualHorizonEOM`,
  `angularMomentum_const_of_dualHorizonEOM`), and failure of momentum conservation in
  single-horizon peridynamics with spatially varying horizons
  (`sum_singleHorizonInternalForce_bar_ne_zero`).
- [`Papers/arxiv-2608.23121/DiscreteMechanics.lean`](Papers/arxiv_2608_23121/DiscreteMechanics.lean):
  Step-indexed forced discrete Euler–Lagrange equations and forced discrete Legendre transforms,
  synchronous trapezoidal discrete Lagrangian, equivalence with synchronous Velocity–Verlet
  (`isStepForcedDEL_syncTrapezoidal_dhbbpd_iff_exists_syncVV`), exact discrete linear and 3D
  angular momentum conservation (`linearMomentum_eq_of_syncVV_dhbbpd`,
  `angularMomentum_eq_of_syncVV_dhbbpd`), and a trajectory witness on the non-uniform 8-point bar
  (`nonUniformBar_syncVV_witness`).
- [`Papers/arxiv-2608.23121/AsynchronousVI.lean`](Papers/arxiv_2608_23121/AsynchronousVI.lean):
  Asynchronous time grids (`AsyncTimeGrid`), active potential sets $\mathcal{K}(k)$, local index
  map $\mathcal{J}(k, i)$, active family $\mathcal{A}(k, i)$, active dual family
  $\mathcal{A}'(k, i)$, Figure 7 two-potential grid witness (`twoPotentialGrid`), Asynchronous
  Velocity–Verlet (AVV) action decomposition (`avvDiscreteAction_eq_stepDiscreteActionSum`),
  variational derivation (`isStepForcedDEL_avv_iff_exists_avv`), exact discrete linear and 3D
  angular momentum conservation (`linearMomentum_eq_of_avv`, `angularMomentum_eq_of_avv`), and
  reduction to synchronous Velocity–Verlet (`avv_reduces_to_syncVV`).
- [`Papers/arxiv-2608.23121/AsynchronousStepEuler.lean`](Papers/arxiv_2608_23121/AsynchronousStepEuler.lean):
  Asynchronous Symplectic Euler (ASE) discrete action decomposition
  (`aseDiscreteAction_eq_stepDiscreteActionSum`), variational derivation
  (`isStepForcedDEL_ase_iff_exists_ase`), exact discrete linear and 3D angular momentum
  conservation (`linearMomentum_eq_of_isASEStep`, `angularMomentum_eq_of_isASEStep`), and
  priority-queue pairwise impulse accumulation (`pqAccumulatedImpulse_eq_avvInternalImpulsePlus`).

## Scope

All formal definitions, lemmas, propositions, theorems, and structural witnesses in Sections 2–4
of `arXiv:2608.23121v2` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Numerical simulation benchmarks and empirical plots in Section 5
are outside the mathematical scope of the formalization. Minor typographical discrepancies in
the compiled preprint are documented with formal counterexamples and verified repairs in
[`## Formalization Notes`](#formalization-notes).
