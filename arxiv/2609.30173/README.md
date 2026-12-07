# GridSFM: A Foundation Model for Solving AC Optimal Power Flow

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation, architectural operators, physics-informed
fine-tuning calculus, and well-posedness theory of Luke Bhan, Weiwei Yang, Margaret Capetz, and
Baosen Zhang, *"GridSFM: A Foundation Model for Solving AC Optimal Power Flow"* (`arXiv:2609.30173v2`).

## Source & Attribution

- **Title**: *GridSFM: A Foundation Model for Solving AC Optimal Power Flow*
- **Author(s)**: Luke Bhan, Weiwei Yang, Margaret Capetz, Baosen Zhang
- **Copyright**: Copyright © 2026 Luke Bhan, Weiwei Yang, Margaret Capetz, Baosen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30173 (`arXiv:2609.30173v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Scope**: Every theorem, lemma, architectural operator, and counterexample in `Papers/arxiv_2609_30173/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero axiomatized pillars.
- **Formalized mathematical content**: All compiled mathematical definitions, optimization
  formulations, architectural operators, fine-tuning calculus identities, and theoretical results of
  `arXiv:2609.30173v2` (Sections II–V and Appendices A–B):
  - Bus-injection AC-OPF (unlifted and lifted), elastic relaxation $\Omega$, and Euclidean
    feasibility projection.
  - Continuous-surrogate disconnectedness obstruction and **Lemma 1**:
    homeomorphism of $\Omega$ onto the convex nonnegative slack cone, contractibility,
    path-connectedness, and simple connectedness.
  - **Assumption 1** and **Lemma 2**: smoothness of lifted
    constraints, singular-value LICQ characterization, KKT stationarity of nearest feasible points,
    and local exactness of the logarithmic elastic relaxation for $\rho_{\min} > L_c / \underline{\sigma}$.
  - Explicit symmetric AC power-flow Hessians, directional second-order Lagrange Taylor expansion,
    global convexity of lifted inequalities $\tilde{\mathbf{h}}$, $4 \times 4$ branch Frobenius
    bounds, bus-regrouped weighted Hessian spectral-norm estimates, **Lemma 3**, and
    **Theorem 1**: local projection uniqueness, coincidence with the global Euclidean
    projection, connected-component preservation, and explicit Lipschitz continuity with factor
    $(1 - s_0/\delta)^{-1} < 2$.
  - Full `GridSFM` architecture (Section III and Appendix B): 7-type heterogeneous power-grid graph
    carrier `HeteroPowerGraph` (supporting multiple generators per bus via `controlledBusesOfGenMap`
    and `meanGenSetpointOfGenMap`), symmetry and positive semidefiniteness of the four graph
    Laplacians, diffusion positional encoding with two-layer $\mathrm{GELU}$ MLP readout and
    per-type `LayerNorm`, feature lifting, pre-normalized residual `GridBlock` stack (default `8`
    layers, `H = 4` heads) with type-grouped projected $\mathrm{ELU}+1$ linear self-attention,
    signed heterogeneous message passing, two-layer $\mathrm{GELU}$ feed-forward blocks, multi-hop
    output fusion with two-hop cycle aggregation, per-instance descriptor $\chi \in \mathbb{R}^7$,
    two-layer $\mathrm{GELU}$ pre-heads, and box-clamped operational control outputs.
  - Physics-informed fine-tuning and Algorithm 1 (Section IV): composite pretraining
    regression loss $\Phi_{\mathrm{pt}}$, reduced power-flow residual `pfResidual` and closed-state
    restoration `restoreFromPowerFlow`, discrete step-halving $\|\cdot\|_\infty$ Newton solver
    `newtonPowerFlowSolve` with bounded 40-step rollout and strict existence of a
    decreasing halving factor (`exists_newtonStepHalving_of_hasFDerivAt`), wired fine-tuning loss
    `finetuneLossAtControls`, local neighborhood implicit-function adjoint
    gradient (`pfResidual_implicit_adjoint_gradient_eq`), stalled merit-function gradients and
    stationarity reductions, converged vs. stalled gradient dispatch, and `Adam` batch updates.
  - Concrete non-degenerate 2-bus (`witnessGrid`) and 3-bus PQ (`threeBusGrid`) AC-OPF witnesses
    jointly instantiating `MainAssumption`, Lemmas 1–3, Theorem 1, a local power-flow IFT branch
    on a grid with a non-controlled PQ bus, discrete Newton step-halving, the 8-layer `GridSFM`
    model, and Algorithm 1, plus compiling counterexamples for the six minor statement discrepancies
    detailed in `## Formalization Notes`.
- **Convention note & out of scope**: The lifted and unlifted optimization formulations in
  Sections II and V follow `genBus : Fin n_g ↪ Fin (n_b + 1)` ($\mathcal{G} \subseteq \mathcal{N}_0$,
  at most one generator per bus), while the architectural graph carrier `HeteroPowerGraph`,
  `controlledBusesOfGenMap`, and `meanGenSetpointOfGenMap` allow arbitrary many-to-one
  generator-to-bus maps (`Fin nGen → Fin nBuses`). Empirical training runs, benchmark solver
  timings, dataset generation scripts, and experimental plots in Section VI and Appendix C are
  out of scope.

## Formalization Notes

Six minor statement discrepancies in `main.tex` (`arXiv:2609.30173v2`) were identified during formalization; each is accompanied by a compiling Lean 4 counterexample on genuine `ACOPFGrid` or Euclidean carriers under standard Lean axioms and resolved alongside the exact repaired statements:

1. **Omitted upper voltage cap $\overline{v} \le 2$ in Assumption 1, Lemma 3, and Theorem 1**
   (Section V, Assumption 1 / Eq. (23), Theorem 1, Lemma 3, and Appendix A.3): Appendix A.3 bounds
   the quadratic voltage factor $2\sqrt{6}(1 + \overline{v}^2)$ by $\kappa = 10(1 + \overline{v})$
   using $2\sqrt{6}(1 + \overline{v}^2) \le 10(1 + \overline{v})$ for $\overline{v} \le 2$, without
   stating $\overline{v} \le 2$ in Assumption 1, Lemma 3, or Theorem 1. For $\overline{v} > 2$,
   power-flow Hessians scale quadratically in $\overline{v}$ via the $\theta\theta$-block.
   `Papers.arxiv_2609_30173.erratumHighVoltage_refutes_lemma3_and_thm1`
   (`Papers/arxiv_2609_30173/ErrataHighVoltage.lean`) exhibits a passive, zero-shunt 2-bus network
   `erratumHighVoltageGrid` ($v_{\max} = 2000 > 2$, $B_{01} = B_{10} = 10^{-6}$) satisfying
   `MainAssumption` with $R_0 = 100, \underline{\sigma} = 1, \delta = 100000/2001 \le R_0$ where
   a feasible competitor `erratumHighVoltageZeta` ($\theta_1 = \pi/2$) refutes both
   Eq. (25) and Theorem 1(i). Repaired via `ACOPFGrid.lemma3_reach_growth_sharp`
   and `ACOPFGrid.thm1_projection_sharp` (`sharpCurvatureBound` $= 2\sqrt{6}(1+\overline{v}^2)\max_i \sum_k |Y_{ik}|$ for arbitrary $\overline{v} \ge 0$) and explicit `grid.vUpperMax ≤ 2` hypotheses in `ACOPFGrid.lemma3_reach_growth` and `ACOPFGrid.thm1_projection`.

2. **Omitted diagonal self-admittance terms $|Y_{ii}|$ in Eq. (23)**
   (Section V, Eq. (23), Theorem 1, Lemma 3, and Appendix A.3): Appendix
   A.3 includes the diagonal self-admittance $|Y_{ii}|$ from $G_{ii}v_i^2$ and
   $-B_{ii}v_i^2$, whereas Eq. (23) sums only over incident off-diagonal branches
   $\ell=(i,k) \in \mathcal{L}_i$. Without including $|Y_{ii}|$ or assuming diagonal dominance
   $|Y_{ii}| \le \sum_{k \neq i}|Y_{ik}|$ (automatic for passive zero-shunt grids), large bus
   shunts create unbounded $v_i$-curvature even for $\overline{v} \le 2$.
   `Papers.arxiv_2609_30173.erratumSelfAdmittance_refutes_lemma3_and_thm1`
   (`Papers/arxiv_2609_30173/ErrataSelfAdmittance.lean`) constructs `erratumSelfAdmittanceGrid`
   ($v_{\max} = 2 \le 2$, $G_{00} = G_{11} = 100$, $B_{01} = 1/10$) satisfying `MainAssumption`
   ($R_0 = 1/2, \underline{\sigma} = 1/2, M = 3, \delta = 1/6$) yet refuting Eq. (25)
   and Theorem 1(i). Repaired via `ACOPFGrid.lemma3_reach_growth_fullAdmittance` /
   `ACOPFGrid.thm1_projection_fullAdmittance` (`maxFullAdmittanceSum`) and explicit diagonal
   dominance (or zero-shunt cancellation `ACOPFGrid.admittanceMag_self_le_of_zero_shunt`) in
   `lemma3_reach_growth` / `thm1_projection`.

3. **Strict inequality at $\hat{\mathbf{x}}_1 = \hat{\mathbf{x}}_2$ in Theorem 1(iii)**
   (Section V, Theorem 1(iii)):
   Theorem 1(iii) writes
   $\|\Pi^{\mathrm{loc}}_{\mathcal{F}}(\hat{\mathbf{x}}_1) - \Pi^{\mathrm{loc}}_{\mathcal{F}}(\hat{\mathbf{x}}_2)\| \le (1 - s_0/\delta)^{-1}\|\hat{\mathbf{x}}_1 - \hat{\mathbf{x}}_2\| < 2\|\hat{\mathbf{x}}_1 - \hat{\mathbf{x}}_2\|$,
   whose strict `<` fails at $\hat{\mathbf{x}}_1 = \hat{\mathbf{x}}_2$ (`0 < 0`).
   `Papers.arxiv_2609_30173.erratumThm1_iii_strict_fails_at_eq` verifies this on `witnessGrid` at
   $\hat{\mathbf{x}}_1 = \hat{\mathbf{x}}_2 = \text{witnessXStar}$; `ACOPFGrid.thm1_projection`
   proves the non-strict bound universally and the strict $< 2\|\hat{\mathbf{x}}_1 - \hat{\mathbf{x}}_2\|$
   bound whenever $\hat{\mathbf{x}}_1 \neq \hat{\mathbf{x}}_2$.

4. **Missing factor of $2$ in the stalled merit-function gradient Eq. (16)**
   (Section IV-B, Eq. (16)):
   Eq. (16) prints the right-hand side for $\nabla_{\widehat{\bm{u}}}\|\bm{r}\|_2^2$
   without the factor of $2$ (matching $\nabla_{\widehat{\bm{u}}}(\tfrac{1}{2}\|\bm{r}\|_2^2)$).
   `Papers.arxiv_2609_30173.erratumMeritGrad_missing_two` witnesses $\nabla(\|r\|^2)(u_0) = 2 \neq 1$;
   `ArchitectureFinetuning.lean` proves both normalizations (`gradient_half_norm_sq_merit` and
   `gradient_norm_sq_merit` and their stationary-point specializations).

5. **Missing square exponent in projection objective Eq. (6)**
   (Section II, Eq. (6)):
   Eq. (6) prints $\frac{1}{2}\|\mathbf{x} - \hat{\mathbf{x}}\|_2$
   without the square exponent used in the projection Lagrangian and proofs in Section V and
   Appendix A.3 ($\frac{1}{2}\|\mathbf{x} - \hat{\mathbf{x}}\|_2^2$).
   `Papers.arxiv_2609_30173.erratumProjectionObj_missing_sq` witnesses the discrepancy at
   $\|\mathbf{x} - \hat{\mathbf{x}}\|_2 = 2$; `ACOPFGrid.projectionProgram` uses the smooth squared
   objective $\frac{1}{2}\|\mathbf{y} - \hat{\mathbf{x}}\|_2^2$.

6. **Omitted self-admittance terms and outgoing-flow convention in Eq. (3) vs. Appendix A.3 (A28a)–(A28b)**
   (Section II, Eq. (3) vs. Appendix A.3 (A28a)–(A28b)): Literal summation of fixed-orientation
   branch flows $\sum_{\ell \in \mathcal{L}_i} p_\ell$ omits the self-admittance terms
   $G_{ii}v_i^2$ and $-B_{ii}v_i^2$ and reverses sign at to-buses compared to (A28a)–(A28b).
   `Papers.arxiv_2609_30173.erratumNodalInjection_literal_eq3_ne_A28` exhibits the difference on
   `witnessGrid` at unit flat voltage ($-1 \neq 0$); `ACOPFGrid.nodalActiveInjection` and
   `ACOPFGrid.nodalReactiveInjection` implement (A28a)–(A28b).

## Module Map

- [`Papers/arxiv_2609_30173.lean`](Papers/arxiv_2609_30173/): Umbrella module exporting all
  submodules below.
- [`Defs.lean`](Papers/arxiv_2609_30173/Defs.lean): `ACOPFGrid` carrier, unlifted/lifted variable and constraint index
  types (`LiftedState`, `UnliftedState`, `ElasticState`), branch power flows, and nodal active and
  reactive power injections.
- [`Formulation.lean`](Papers/arxiv_2609_30173/Formulation.lean): Unlifted and lifted AC-OPF `NonlinearProgram`s, exact
  lifting bijection, elastic relaxation (`elasticFeasibleSet`, `elasticObjective`,
  `reducedElasticObjective`, `totalViolation`), `projectionProgram`, `IsProjStationaryPoint`,
  `activeJacobian`, `minSingularValue`, curvature constants, and `MainAssumption` /
  `GeneralLICQAssumption`.
- [`ElasticTopology.lean`](Papers/arxiv_2609_30173/ElasticTopology.lean): Continuity and closedness of AC-OPF and elastic
  feasible sets, topological obstruction for continuous feasible surrogates across disconnected
  components, and **Lemma 1** (`contractibleSpace_elasticFeasibleSet`,
  `pathConnectedSpace_elasticFeasibleSet`, `simplyConnectedSpace_elasticFeasibleSet`, plus unlifted
  counterparts).
- [`ExactPenalty.lean`](Papers/arxiv_2609_30173/ExactPenalty.lean): $C^n$ smoothness of `tildeG`/`tildeH`, bidirectional
  coercivity of `minSingularValue`, LICQ bridge to KKT stationarity at nearest feasible points, and
  **Lemma 2** (`localExactness_at_target`, `localExactness_of_licq_bound`).
- [`PowerFlowTaylor.lean`](Papers/arxiv_2609_30173/PowerFlowTaylor.lean): Explicit symmetric Hessians (`selfActiveHessian`,
  `selfReactiveHessian`, `pairActiveHessian`, `pairReactiveHessian`, `tildeGHessian`), directional
  Lagrange Taylor expansion (`exists_taylor_tildeG_on_segment`), and $4 \times 4$ pairwise
  quadratic-form bounds.
- [`CurvatureBounds.lean`](Papers/arxiv_2609_30173/CurvatureBounds.lean): Global convexity of `tildeH`, voltage bounds along
  segments, undirected branch-to-bus admittance regrouping, and weighted equality Hessian operator
  norm bounds (`sharpCurvatureBound`, `kappaFactor * maxFullAdmittanceSum`, and `curvatureBound`).
- [`ReachProjection.lean`](Papers/arxiv_2609_30173/ReachProjection.lean): **Lemma 3** (`lemma3_reach_growth_sharp`,
  `lemma3_reach_growth_fullAdmittance`, `lemma3_reach_growth`, `lemma3_reach_growth_zeroShunt`)
  and **Theorem 1** (`localProj`, `LocalProjWellPosed`, `thm1_projection_sharp`,
  `thm1_projection_fullAdmittance`, `thm1_projection`, `thm1_projection_zeroShunt`).
- [`ArchitectureFinetuning.lean`](Papers/arxiv_2609_30173/ArchitectureFinetuning.lean): Topology Laplacians (`PosSemidef`),
  diffusion positional encoding, `eluPlusOne`, single-head linear self-attention, clamped output
  heads, local neighborhood implicit adjoint fine-tuning gradient, stalled merit gradients
  (`gradient_half_norm_sq_merit_of_stationary`, `gradient_norm_sq_merit_of_stationary`), and
  continuous Newton descent.
- [`NetworkDesign.lean`](Papers/arxiv_2609_30173/NetworkDesign.lean): Projected and type-grouped multi-head linear
  self-attention (`projectedMultiHeadLinearSelfAttention`, `typeGroupedLinearSelfAttention`),
  signed heterogeneous message passing, composite pretraining loss (`pretrainLoss`), reduced
  power-flow residual (`pfResidual`), and closed-state restoration (`restoreFromPowerFlow`,
  `tildeG_restoreFromPowerFlow_eq_zero`).
- [`GridSFMBackbone.lean`](Papers/arxiv_2609_30173/GridSFMBackbone.lean): 7-type heterogeneous graph carrier
  `HeteroPowerGraph`, smooth `gelu` (bridged to canonical `PaperLib` `Real.gelu`), diffusion
  positional encoder (`peInit`, `encodedPosEmbedding`, `encodeGridFeatures`), and pre-normalized
  residual `GridBlock` layers (`forwardFinStack`).
- [`GridSFMModel.lean`](Papers/arxiv_2609_30173/GridSFMModel.lean): Multi-hop output fusion (`busReadout`, `genReadout`,
  `poolReadout`, `globalSummary`), descriptor `gridDescriptor`, multi-generator `meanGenSetpoint`,
  two-layer `GeluControlHead`, and end-to-end `GridSFMParams.forward` / `forward_mem_bounds`.
- [`FinetunePipeline.lean`](Papers/arxiv_2609_30173/FinetunePipeline.lean): Discrete step-halving `linfNorm` Newton
  solver (`newtonStepHalving`, `exists_newtonStepHalving_of_hasFDerivAt`, `newtonPowerFlowSolve`),
  wired fine-tuning loss (`ACOPFGrid.finetuneLossAtControls`), `pfResidual` IFT specialization, and
  Algorithm 1 (`runScenarioPF`, `dispatchScenarioControlGrad`, `finetuneAdamStep`,
  `finetuneBatchStep`).
- [`Witness.lean`](Papers/arxiv_2609_30173/Witness.lean): Shared 2-bus constructor `mkTwoBusGrid` and joint non-vacuity
  witness `witnessGrid` / `witnessXStar` (`witness_joint_theorems`).
- [`FinetuneWitness.lean`](Papers/arxiv_2609_30173/FinetuneWitness.lean): Concrete 3-bus PQ witness `threeBusGrid`
  jointly verifying a non-controlled PQ bus, local `ContDiffAt.implicitFunction` branch on
  `pfResidualMap`, discrete step-halving descent, 8-layer `GridSFMParams.forward_mem_bounds`, and
  Algorithm 1 (`threeBus_ift_and_loss_witness`, `threeBus_pq_pipeline_joint_witness`).
- [`ErrataHighVoltage.lean`](Papers/arxiv_2609_30173/ErrataHighVoltage.lean): Compiling counterexamples for Formalization
  Notes items 1, 3, 4, 5, and 6 (`erratumHighVoltage_refutes_lemma3_and_thm1`,
  `erratumThm1_iii_strict_fails_at_eq`, `erratumMeritGrad_missing_two`,
  `erratumProjectionObj_missing_sq`, `erratumNodalInjection_literal_eq3_ne_A28`).
- [`ErrataSelfAdmittance.lean`](Papers/arxiv_2609_30173/ErrataSelfAdmittance.lean): Compiling counterexample for
  Formalization Notes item 2 (`erratumSelfAdmittance_refutes_lemma3_and_thm1`).
