# Invariant Domain Preserving Limiting for Time-Explicit and Time-Implicit Discretizations (`arXiv:2605.08038`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, invariant domain preserving (IDP) limiter,
iterative convergence theory, constraint mechanisms, time-integration extensions, and spatial
discretizations from:

> Bartolomeo Fanizza and Florent Renac,
> *Invariant domain preserving limiting of time explicit and time implicit discretizations for systems of conservation laws*,
> `arXiv:2605.08038` (`math.NA`, May 2026).

All formalized definitions and theorems compile under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Formalization Notes

Statement discrepancies identified while formalizing Bartolomeo Fanizza and Florent Renac,
*Invariant domain preserving limiting of time explicit and time implicit discretizations for systems
of conservation laws* (`arXiv:2605.08038`, `article_FCT_limiter_for_systems.tex`),
together with Lean-verified counterexamples on genuine carriers and sharp amended theorems in
[`Papers/arxiv-2605.08038/IterativeLimiter.lean`](Papers/arxiv_2605_08038/IterativeLimiter.lean).

1. **Section 2.3, Proposition 2.1 ("Existence of a fixed point", `article_FCT_limiter_for_systems.tex`, lines 507–513)**:
   - *Source statement and argument*: Claims unconditionally that the iterative limiter has at least
     one fixed point, arguing via Brouwer's fixed-point theorem from boundedness in an $\ell^2$-ball
     centered at $\mathbf{U}_{\kappa,\mathrm{HO}}^{i,n+1}$ and continuity of the step map between
     successive limited solutions.
   - *Discrepancies*:
     1. **Open invariant domains**: Remark 2.2 (`rk:iterative_algo`, line 543) refers to $\mathcal{D}$
        as an open convex set (and Example 1.2's admissible set $\Omega^a = \{\rho > 0, e > 0\}$ is
        open). When $\mathcal{D}$ is open and $\mathbf{U}_{\kappa,\mathrm{HO}}^{i,n+1} \notin \mathcal{D}$,
        no state in $\mathcal{D}$ decomposing $\mathbf{U}_{\mathrm{HO}}$ can be a fixed point of any
        positive step-fraction limiter $k > 0$.
     2. **Discontinuity of maximal-step coefficients**: Even when $\mathcal{D}$ is closed and
        convex, the maximal step-fraction map $v \mapsto \sup \{k \in [0, 1] \mid u + k v \in \mathcal{D}\}$
        from Section 2.2.2 is discontinuous at boundary tangencies, so Brouwer's continuity
        hypothesis does not hold in general for the canonical maximal-step iteration.
   - *Counterexamples and repairs (`IterativeLimiter.lean`)*:
     - `counterexample_fixedPoint_openDomain` constructs $\mathcal{D} = (-2, 2)$ (open convex),
       $\mathbf{u}_{\mathrm{LO}} = (0, 0)$, and $\mathbf{u}_{\mathrm{HO}} = (3, -3)$, proving that no
       state $\mathbf{u} \in \mathcal{D}$ decomposing $\mathbf{u}_{\mathrm{HO}}$ satisfies
       `IsLimiterFixedPoint` under `safeSymmetricCoeff` for any strictly positive selector `k > 0`.
     - `counterexample_maximalLimitCoeff_not_continuousAt` constructs $\mathcal{D} = [-1, 1]^2$,
       $\mathbf{u} = (1, 0)$, and $\mathbf{v}_n = (\frac{1}{n+1}, 1) \to (0, 1)$, proving
       `maximalLimitCoeff D u (v n) = 0` for every $n$ while `maximalLimitCoeff D u (0, 1) = 1`.
     - `exists_fixedPoint_of_isClosed` and `exists_fixedPoint_maximalLimitCoeff_of_isClosed_convex`
       establish unconditional fixed-point existence on any closed (resp. closed convex) domain
       $\mathcal{D}$ without requiring continuity by minimizing total remaining flux fraction over a
       compact symmetric constraint set; `exists_fixedPoint_brouwer` formalizes the Brouwer argument
       for continuous self-maps of `limiterInvariantSet` when $\mathcal{D}$ is closed and convex.

2. **Section 2.3, Proposition 2.2 ("Recovering IDP HO solutions", `article_FCT_limiter_for_systems.tex`, lines 516–530)**:
   - *Source statement and argument*: Assumes $\mathbf{U}_{\kappa,\mathrm{HO}}^{i,n+1} \in \mathcal{D}$,
     $\mathcal{B}(\mathbf{U}_{\kappa,\mathrm{LO}}^{i,n+1}, \epsilon) \subset \mathcal{D}$, and
     $\mathcal{B}(\mathbf{U}_\kappa^{i,n+1,(k)} + k_{\kappa'}^{j,(k)} \frac{\Delta t^{(n)}}{M_\kappa^i} \mathbf{A}_{\kappa,\kappa'}^{i,j,n+\theta}, \epsilon) \subset \mathcal{D}$
     for every $k \ge 0$, and concludes $\lim_{k \to \infty} \mathbf{U}_\kappa^{i,n+1,(k)} = \mathbf{U}_{\kappa,\mathrm{HO}}^{i,n+1}$
     by inferring $0 < \epsilon_k \le k_{\kappa'}^{j,(k)}$ and
     $0 < \prod_{l=0}^{k-1} (1 - l_{\kappa,\kappa'}^{i,j,(l)}) \le (1 - \epsilon_k / \mathcal{N}_{\max})^{k+1} \to 0$.
   - *Discrepancies*:
     1. **Boundary $\epsilon$-layer obstruction**: Requiring only $\mathbf{U}_{\mathrm{HO}} \in \mathcal{D}$
        does not prevent $\mathbf{U}_{\mathrm{HO}}$ from lying within distance $\epsilon$ of $\partial\mathcal{D}$.
        Because every iterate remains in the $\epsilon$-interior set $\{x \mid \mathcal{B}(x, \epsilon) \subset \mathcal{D}\}$,
        the sequence cannot converge to $\mathbf{U}_{\mathrm{HO}}$ (and the maximal $\epsilon$-admissible
        selector stalls in a single step on its boundary).
     2. **Iteration-dependent lower bound $\epsilon_k$**: Even when $\overline{\mathcal{B}(\mathbf{U}_{\mathrm{HO}}, \epsilon)} \subset \mathcal{D}$,
        having an iteration-dependent bound $0 < \epsilon_k \le k_{\kappa'}^{j,(k)}$ does not imply
        $\prod_{l=0}^{k-1} (1 - \epsilon_l / \mathcal{N}_{\max}) \le (1 - \epsilon_k / \mathcal{N}_{\max})^{k+1}$
        or convergence to $0$ (if $\sum_k \epsilon_k < \infty$, the product remains strictly bounded
        away from $0$). (In addition, line 517 omits the iteration superscript `,(k)` on
        $\mathbf{A}_{\kappa,\kappa'}^{i,j,n+\theta}$ that appears in the proof at line 526, and line 529
        writes $\prod_{l=0}^{k-1}$ instead of $\prod_{l=0}^k$ for $\mathbf{A}^{(k+1)}$ and strict
        $< 1$, which fails when $\mathcal{N}_{\max} = 1$ and $k = 1$.)
   - *Counterexamples and repairs (`IterativeLimiter.lean`)*:
     - `counterexample_prop22_twoCell_not_tendsto` and `counterexample_prop22_twoCell_stalls`
       construct a two-cell system on $\mathcal{D} = (0, \infty)$ with $\epsilon = 1/2$,
       $\mathbf{u}_{\mathrm{LO}} = (1, 1)$, and $\mathbf{u}_{\mathrm{HO}} = (1/5, 9/5) \in \mathcal{D}$,
       proving every $\epsilon$-ball-admissible selector keeps cell $0$ at $\ge 1/2$ (and the maximal
       selector stalls at $(1/2, 3/2)$ for all $k \ge 1$).
     - `counterexample_prop22_nonuniform_decay` constructs a two-cell system on $\mathcal{D} = (0, \infty)$
       with $\epsilon = 1/2$, $\overline{\mathcal{B}(\mathbf{u}_{\mathrm{HO}}, 1/2)} \subset \mathcal{D}$
       at $\mathbf{u}_{\mathrm{HO}} = (3/4, 5/4)$, and strictly positive admissible step fractions
       $k^{(m)} = 2^{-(m+2)} > 0$, proving cell $0$ stays $\ge 7/8$ for all $k$ and never
       converges to $3/4$.
     - `tendsto_ho_of_uniform_lower_bound` proves geometric convergence to $\mathbf{U}_{\mathrm{HO}}$
       under a uniform positive lower bound $0 < k_0 \le k_{\kappa'}^{j,(m)} \le 1$, and
       `tendsto_ho_of_uniform_interior_margin` proves convergence when iterates retain a uniform
       $(\epsilon + \delta)$-interior margin inside $\mathcal{D}$.

## Source & Attribution

- **Title**: *Invariant domain preserving limiting of time explicit and time implicit discretizations for systems of conservation laws*
- **Author(s)**: Bartolomeo Fanizza, Florent Renac
- **Copyright**: Copyright © 2026 Bartolomeo Fanizza, Florent Renac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08038 (`arXiv:2605.08038v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified scope**: All mathematical models, definitions, algebraic identities, convex-limiting
  theorems, iterative fixed-point and convergence analyses (including sharp counterexamples and
  amended statements recorded in `## Formalization Notes`), five IDP constraint mechanisms,
  explicit/implicit time-integration extensions, and FV/DG/2D-DGSEM spatial antidiffusive flux
  derivations across Sections 1–4, together with the exact Section 5 analytical setups (Toro
  Problem 3 initial data and pressures, 2D Kelvin–Helmholtz initial state admissibility, 2D Burgers
  and KPP flux Lipschitz constants, and Section 5 Runge–Kutta Butcher tableaus), are formalized
  under standard Lean axioms.
- **Unformalized empirical boundary**: Section 5 (`sec:num-xp`) also reports CFD numerical
  simulations, quasi-Newton nonlinear solver runs, mesh convergence figures, and contour plots
  implemented in ONERA's Aghora solver; those empirical benchmark runs and visual comparisons are
  not mathematical theorems and are outside the scope of the Lean formalization.
- **Section 2.5 piecewise guard note**: In Section 2.5 (`sec:IDP_constraints`), the raw unguarded
  secant ratios `rawConcaveBoundCoeff` and `rawConvexBoundCoeff` still preserve the target IDP
  inequalities (`concave_add_rawConcaveBoundCoeff_smul_ge`, `convex_add_rawConvexBoundCoeff_smul_le`,
  `specEntropy_add_rawSpecificEntropyCoeff_ge`), though they evaluate to `0` when the tentative HO
  contribution improves strictly upon `u_LO` or has zero denominator
  (`rawBoundCoeff_unguarded_witnesses`). The piecewise-guarded `concaveBoundCoeff` and
  `convexBoundCoeff` return `1` when the tentative state is already admissible and agree on Dirac
  measures with `NumericalAnalysis.DiscontinuousGalerkin.singleEntropyLimiterParam`.
- **Commented-out source sections**: Blocks inside `\begin{comment}...\end{comment}` in
  `article_FCT_limiter_for_systems.tex` (draft Section 3.1 variants and unpublished Appendix A
  tableaus not used in compiled Sections 1–5) are excluded per compiled-source fidelity.

## Module Map

- [`Papers/arxiv-2605.08038.lean`](Papers/arxiv_2605_08038/) — root export module.
- [`Defs.lean`](Papers/arxiv_2605_08038/Defs.lean) — Section 2.1–2.2 & 2.4: generic HO/LO Euler schemes (`hoEulerStep`,
  `loEulerStep`), skew-symmetric antidiffusive decomposition (`IsAntidiffusiveDecomp`), optimal
  weights (`optimalAlpha`), symmetric and accelerated (`β ≥ 1`) limiting coefficients
  (`symmetricCoeff`, `safeSymmetricCoeff`, `accSymmetricCoeff`), IDP and global conservation
  theorems, and `maximalLimitCoeff`.
- [`IterativeLimiter.lean`](Papers/arxiv_2605_08038/IterativeLimiter.lean) — Section 2.3–2.4: iterative state/flux map
  (`iterPair`, `iterSol`, `iterFlux`), `L²` stopping-criterion flowchart (`algoRun`,
  `algoRun_invariant`), counterexamples and repaired fixed-point theorems (`exists_fixedPoint_of_isClosed`,
  `exists_fixedPoint_maximalLimitCoeff_of_isClosed_convex`, `exists_fixedPoint_brouwer` via
  `TauCeti.brouwerFixedPoint_compactConvex`), high-order recovery counterexamples and repaired
  theorems (`tendsto_ho_of_uniform_lower_bound`, `tendsto_ho_of_uniform_interior_margin`),
  maximum contraction speed `1 - 1 / N_max`, and accelerated `β ≥ 1` contraction bounds.
- [`ConstraintsAndModels.lean`](Papers/arxiv_2605_08038/ConstraintsAndModels.lean) — Section 1, Section 2.5, & Section 5:
  scalar Kružkov compatibility on canonical `TauCeti.PDE.kruzkovEntropy` /
  `MeasureTheory.kruzkovVectorFlux`, compressible Euler invariant domains on canonical
  `CompressibleEuler` carriers (plus `isSystemEntropyPairOn_euler_tadmor` and volumetric internal
  energy concavity on `{ρ > 0}`), component bounds, concave/convex bounds, specific entropy
  perspective concavity and transport (`concaveOn_perspective`, `specificEntropyCoeff`), discrete
  entropy inequality, sequential 3-stage Euler limiting (`euler_three_stage_constructive_mem`),
  Toro Problem 3, 2D Kelvin–Helmholtz state admissibility, and 2D Burgers/KPP Lipschitz bounds.
- [`TimeIntegration.lean`](Papers/arxiv_2605_08038/TimeIntegration.lean) — Section 3 & Section 5: single-step LO reuse,
  convex-combination admissibility, antidiffusive decompositions, IDP, and global conservation for
  Runge–Kutta (`ButcherTableau`, `forwardEulerTableau`, `backwardEulerTableau`,
  `shuOsherRK3Tableau`, `dirk3Tableau`), Adams–Bashforth/Adams–Moulton (`LinearMultistep`,
  `IsAdamsMethod`, `ab2Multistep`, `am2Multistep`), and Gauss–Lobatto–Legendre time-DG
  (`Quadrature.gaussLobattoNodes` / `gaussLobattoWeights`).
- [`SpatialSchemes.lean`](Papers/arxiv_2605_08038/SpatialSchemes.lean) — Section 4: finite-volume residuals with
  multi-dimensional Rusanov flux (`rusanovNormalFlux`, bridged to `laxFriedrichsFlux` and
  `rusanovFlux`), weak DG cell averages and induced straight-sided FV geometry, and 2D
  Gauss–Lobatto–Legendre DGSEM (`SummationByParts.gllDiffMatrix`, `gll_sbp_identity`,
  `SatisfiesMetricIdentities`, Euclidean-`L²` `dgsemGraphViscosity`, nodal DOF lifting
  `dgsemLiftedDOF`, and Zhang–Shu linear scaling via `DiscontinuousGalerkin.entropyScalingPath`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_08038'
lake exe axioms --module 'Papers.arxiv_2605_08038'
```
