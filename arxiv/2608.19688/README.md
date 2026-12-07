# Formalization of *Learning Deterministic and Stochastic Forced Hamiltonian Systems* (`arXiv:2608.19688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified while formalizing `main.tex` (`arXiv:2608.19688v1`). Each entry cites the compiled source location, states the repaired formalization, and references a compiling counterexample verified under the paper's standing assumptions.

1. **Composition order in the drift–kick factorization of $LDE_{T,U,f}$** (`main.tex`, line 840, proof of Proposition 3.3, Eq. (3.17), `arXiv:2608.19688v1`):
   - **Source statement**: The displayed equation writes $LDE_{T,U,f} = LDE_{T,0,0} \circ LDE_{0,U,f}$.
   - **Mathematical note**: In the explicit Lagrange-d'Alembert-Euler scheme (Eq. (3.2)), the position update $q_{k+1} = q_k + \nabla T(p_k)$ occurs first, and both $\nabla U$ and $f$ are evaluated at the updated position $q_{k+1}$. Consequently, the drift step $LDE_{T,0,0}$ must precede the kick step $LDE_{0,U,f}$: $LDE_{T,U,f} = LDE_{0,U,f} \circ LDE_{T,0,0}$.
   - **Counterexample**: In dimension $n = 1$ with smooth quadratic energies $T(p) = \frac{1}{2}\|p\|^2$, $U(q) = \frac{1}{2}\|q\|^2$, and $f = 0$, evaluating the displayed composition $(LDE_{T,0,0} \circ LDE_{0,U,0})(1, 0)$ yields $(0, -1)$, whereas $LDE_{T,U,0}(1, 0) = (1, -1)$. Formalized in `Papers.arxiv_2608_19688.exists_ldeMap_ne_swapped_comp` (`Basic.lean`).
   - **Amended identity**: `Papers.arxiv_2608_19688.ldeMap_eq_comp` (`Basic.lean`) establishes `ldeMap T U f = ldeMap 0 U f ∘ ldeMap T 0 0` (and `augLdeMap_eq_comp` for augmented parametric blocks), which is used in `NeuralBlockDensity.lean`.

2. **Activation smoothness order in Theorems 3.4 and 4.1** (`main.tex`, lines 823, 896, and 982, `arXiv:2608.19688v1`):
   - **Source statement**: Section 3.3 (`main.tex` line 823) fixes an activation function $\sigma \in \mathcal{A}^{r+1}$, while Theorems 3.4 and 4.1 state $C^r(K)$ approximation by finite compositions of blocks in $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q)$ and $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q, I)$, respectively.
   - **Mathematical note**: By the definitions of $\mathcal{N}^r_\sigma$ (Eq. (3.14)) and $LDE^r_{\mathcal{N}_\sigma}$ (Eq. (3.15) and its parametric counterpart in Section 4), membership in $LDE^{r+1}_{\mathcal{N}_\sigma}$ requires the kinetic and potential MLPs $\tilde{T}_i, \tilde{U}_i$ to lie in $\mathcal{N}^{r+2}_\sigma$, which in turn requires $\sigma \in \mathcal{A}^{r+2}$.
   - **Counterexample**: For every integer $r \ge 0$, `Papers.arxiv_2608_19688.exists_activationClass_not_mem_succ` (`NeuralBlockDensity.lean`) constructs a bounded non-constant activation $\sigma \in \mathcal{A}^{r+1} \setminus \mathcal{A}^{r+2}$ (a compactly supported smooth-bump cutoff of $t \mapsto t^{r+1}|t|$) for which $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q)$ and $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q, I)$ are both empty.
   - **Formalized theorems**: Both sharp versions are formalized: under the standing assumption $\sigma \in \mathcal{A}^{r+1}$, `exists_gfhnn_crNormOn_sub_lt` (`AutonomousUAT.lean`) and `exists_pgfhnn_crNormOn_sub_lt` (`ParametricUAT.lean`) yield $C^r(K)$ approximation in $LDE^r_{\mathcal{N}_\sigma}$; under the strengthened assumption $\sigma \in \mathcal{A}^{r+2}$ (satisfied automatically by $\sigma = \tanh$ via `tanh_mem_activationClass`), `exists_gfhnn_crNormOn_sub_lt_of_activation_succ` (`AutonomousUAT.lean`) and `exists_pgfhnn_crNormOn_sub_lt_of_activation_succ` (`ParametricUAT.lean`) yield $C^r(K)$ approximation in $LDE^{r+1}_{\mathcal{N}_\sigma}$.

## Source & Attribution

- **Title**: *Learning Deterministic and Stochastic Forced Hamiltonian Systems*
- **Author(s)**: Benedikt Brantner, Tomasz M. Tyranowski
- **Copyright**: Copyright © 2026 Benedikt Brantner, Tomasz M. Tyranowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19688 (`arXiv:2608.19688v1`); arXiv math.NA (2026), 2026-08-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and counterexamples in `Papers.arxiv_2608_19688` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

- **Formalized mathematical content**:
  - Standing regularity assumptions for time-dependent and parameter-dependent forced Hamiltonian systems, Euclidean cotangent spaces `PhaseSpace n`, compact-set $C^r(K)$ seminorms `crNormOn`, explicit Lagrange-d'Alembert-Euler maps `ldeMap`/`augLdeMap`, Hénon-like factorizations, symplecticity wrt `TauCeti.stdSymplecticForm`, multilayer perceptrons `MlpSpace`/`MlpScalarSpace`, and GFHNN/PGFHNN architectures and mean squared losses (`gfhnnLoss`, `pgfhnnLoss`).
  - Continuous Lagrange-d'Alembert variational principle (`isForcedHamiltonianTrajectory_iff_variational`), Type-I generating functions (`typeIGeneratingFun`), and exact discrete forces (`exactDiscreteForcePlus`, `exactDiscreteForceMinus`) with exact boundary momentum relations (Section 2.2).
  - Discrete Lagrange-d'Alembert integrators, discrete action principle, integrator composition, and quadratic-kinetic LDE characterization (Section 2.4).
  - First-order one-step $C^r(K)$ convergence (Theorem 2.3) and its extension to parametric systems, implicit general LDE schemes, symplectic Euler, forcing Euler kicks, and Lie-Trotter splitting (Sections 2.4–2.5).
  - Autonomous and parametric GFHNN/PGFHNN universal approximation theorems (Propositions 3.1–3.3, Theorem 3.4, and Theorem 4.1), arbitrary-accuracy training loss bounds (`exists_gfhnn_loss_lt`, `exists_pgfhnn_loss_lt`), and `Real.tanh` specializations (Sections 3–4). Both the literal $\sigma \in \mathcal{A}^{r+1}$ target ($LDE^r_{\mathcal{N}_\sigma}$) and the strengthened $\sigma \in \mathcal{A}^{r+2}$ target ($LDE^{r+1}_{\mathcal{N}_\sigma}$) are formalized; see `## Formalization Notes`.
  - Time-dependent parametric reduction (Section 5.1) and stochastic/parameter-dependent implicit midpoint integrators, discrete Lagrangians/forces, contraction and implicit-function $C^{r+1}$ regularity, `[0, ∞)` multi-dimensional glued Wiener process realization (`canonicalWienerProcess` via `ProbabilityTheory.piGluedWienerProcess` with independent increments across disjoint intervals), and midpoint-sum multiple Stratonovich integrals (`stratonovichIteratedSum` via `ProbabilityTheory.stratonovichSum` with convergence in probability, Section 5.2).
  - Exact analytical formulas, regular flow/membership properties, training/test grids, benchmark error functionals (`avgTrajError`, `avgHamError`), and end-to-end GFHNN/PGFHNN approximation theorems for all four numerical-experiment systems in Section 6 (linearly damped harmonic oscillator, quadratically damped pendulum, sinusoidally driven damped harmonic oscillator, and forced Kubo oscillator).
- **Outside theorem scope**:
  - Empirical optimization experiments in Section 6 (`GeometricMachineLearning.jl`, `Adam` training runs, parameter counts, and empirical comparison plots against non-geometric ResNets) are computational experiments rather than mathematical theorems.
  - Literature remarks in Section 5.2 citing strong convergence orders ($1/2$ vs. $1$) and infinite Stratonovich–Taylor expansions are referenced context alongside the formalized stochastic midpoint variational integrators and pathwise/parametric approximation results.

## Module Map

- [`Papers/arxiv_2608_19688.lean`](Papers/arxiv_2608_19688/) — Umbrella module importing all 22 submodules.
- [`Basic.lean`](Papers/arxiv_2608_19688/Basic.lean) — Spaces, gradients, $C^r(K)$ seminorms, forced Hamiltonian regularity, explicit LDE and Hénon-like maps, symplecticity, LDE composition counterexample, MLPs, and GFHNN/PGFHNN architectures.
- [`VariationalPrinciple.lean`](Papers/arxiv_2608_19688/VariationalPrinciple.lean) — Continuous Lagrange-d'Alembert variational principle, Type-I generating function, and exact discrete forces.
- [`DiscreteIntegrators.lean`](Papers/arxiv_2608_19688/DiscreteIntegrators.lean) — Discrete Lagrange-d'Alembert principle, integrator composition, and quadratic-kinetic LDE characterization.
- [`FaadiBrunoComp.lean`](Papers/arxiv_2608_19688/FaadiBrunoComp.lean) — Compact-set $C^r(K)$ Faà di Bruno composition, difference, and multi-stage chain perturbation bounds.
- [`OdeTimeFlow.lean`](Papers/arxiv_2608_19688/OdeTimeFlow.lean) — Global non-autonomous ODE flows, smooth cutoff localization, and $C^{r+1}(K)$ derivative bounds.
- [`LagrangeDAlembertFlow.lean`](Papers/arxiv_2608_19688/LagrangeDAlembertFlow.lean) — Time-dependent and parametric Lagrange-d'Alembert flows, map classes, and generator non-uniqueness.
- [`NeuralDensity.lean`](Papers/arxiv_2608_19688/NeuralDensity.lean) — Hornik compact-set $C^r(K)$ MLP density and ridge Hamiltonian LDE/Hénon factorizations.
- [`NeuralBlockDensity.lean`](Papers/arxiv_2608_19688/NeuralBlockDensity.lean) — Compact-set $C^r(K)$ density of neural LDE and augmented neural LDE blocks, plus the $\mathcal{A}^{r+1} \setminus \mathcal{A}^{r+2}$ activation counterexample.
- [`OneStepConvergence.lean`](Papers/arxiv_2608_19688/OneStepConvergence.lean) — Multi-step integrator iteration, discrete Grönwall bounds, and short-time Euler error estimates.
- [`OneStepErrorBounds.lean`](Papers/arxiv_2608_19688/OneStepErrorBounds.lean) — Global $C^r(K)$ convergence theorem for first-order one-step methods (Theorem 2.3) and parameter-augmented lifting bounds.
- [`ImplicitEulerSplitting.lean`](Papers/arxiv_2608_19688/ImplicitEulerSplitting.lean) — Implicit general Lagrange-d'Alembert-Euler scheme, contraction uniqueness, and implicit function $C^{r+1}$ bounds.
- [`LieTrotterSplitting.lean`](Papers/arxiv_2608_19688/LieTrotterSplitting.lean) — Symplectic Euler symplecticity, forcing Euler kicks, and autonomous Lie-Trotter splitting $C^r(K)$ convergence.
- [`HamiltonianSplittingApprox.lean`](Papers/arxiv_2608_19688/HamiltonianSplittingApprox.lean) — Smooth spatial cutoff localization and LDE splitting approximation for autonomous Hamiltonian flows.
- [`ParametricLieTrotterSplitting.lean`](Papers/arxiv_2608_19688/ParametricLieTrotterSplitting.lean) — Parametric symplectic Euler, forcing Euler kicks, Lie-Trotter splitting, and augmented lifting bounds.
- [`ParametricSplittingConvergence.lean`](Papers/arxiv_2608_19688/ParametricSplittingConvergence.lean) — Fiberwise symplecticity and global $C^r(K)$ convergence of parametric general LDE and Lie-Trotter integrators.
- [`AutonomousUAT.lean`](Papers/arxiv_2608_19688/AutonomousUAT.lean) — Propositions 3.1–3.3 and Theorem 3.4 (GFHNN universal approximation and training-loss bounds).
- [`ParametricHamiltonianApprox.lean`](Papers/arxiv_2608_19688/ParametricHamiltonianApprox.lean) — Parametric Hamiltonian flow cutoff localization and conservative augmented LDE splitting approximation.
- [`TimeDependentSystems.lean`](Papers/arxiv_2608_19688/TimeDependentSystems.lean) — Time-dependent parametric flow reduction (Section 5.1) and linearly damped harmonic oscillator analysis, grids, and error functionals (Section 6.1).
- [`StochasticMidpoint.lean`](Papers/arxiv_2608_19688/StochasticMidpoint.lean) — Stochastic and parameter-dependent midpoint integrators, discrete Lagrangians/forces, and contraction/IFT regularity (Section 5.2, Eqs. 5.2–5.7).
- [`StochasticWienerStratonovich.lean`](Papers/arxiv_2608_19688/StochasticWienerStratonovich.lean) — Canonical `[0, ∞)` multi-dimensional Wiener process (`piGluedWienerProcess`), independent increments, and midpoint-sum multiple Stratonovich integrals (`stratonovichSum`, Section 5.2, Eq. 5.8).
- [`BenchmarkSystems.lean`](Papers/arxiv_2608_19688/BenchmarkSystems.lean) — Quadratically damped pendulum (Section 6.2), time-dependent damped harmonic oscillator (Section 6.3), and forced Kubo oscillator (Section 6.4).
- [`ParametricUAT.lean`](Papers/arxiv_2608_19688/ParametricUAT.lean) — Parametric splitting and LDE density, Theorem 4.1 (PGFHNN universal approximation and loss bounds), and end-to-end GFHNN/PGFHNN instantiations on Sections 5.1 and 6.1–6.4 systems.
