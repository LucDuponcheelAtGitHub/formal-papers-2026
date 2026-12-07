# General Revenue Adequacy Conditions for Energy Transport Networks (`arXiv:2605.21620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sidhant Misra, Marc Vuffray, Anatoly Zlotnik, and Aleksandr M. Rudkevich**, *"General Revenue Adequacy Conditions for Energy Transport Networks"* (`arXiv:2605.21620v1`, submitted 2026-05-20).

## Formalization Notes

All section, equation, condition, assumption, lemma, and theorem references below follow the numbering of `arXiv:2605.21620v1`.

### 1. Projected vs. Lifted Local Star-Shapedness in General Revenue Adequacy (Theorem 1)

- **Compiled statement**: Theorem 1 states that if `(q, x, y)` and `(μ̲, μ̄, λ, ν_i, ν_e)` form a primal-dual local optimum of Problem (7) satisfying Mangasarian–Fromovitz constraint qualification (Condition 1) and the projected feasible set `S_x = {x | ∃ y, (x, y) ∈ S}` is locally star-shaped (Condition 2) or globally star-shaped (Condition 3), then net revenue `R = -λ^T x ≥ 0`.
- **Note**: Local or global star-shapedness of the *projected* set `S_x` guarantees that `s x ∈ S_x` for `s ∈ [1 - ε, 1]`, i.e., for each `s` there exists *some* `y(s)` with `(s x, y(s)) ∈ S`, but does not guarantee a curve `s ↦ y(s)` starting at `y(1) = y` with a derivative at `s = 1`. In the proof of Theorem 1, the existence of a tangent lift `(-x, δ_y)` in the linearized feasible cone of `S` at `(x, y)` is inferred from `-x ∈ F_x`, which can fail when `∂_y H(x, y)` is singular along the shrinkage ray even while `(∂_x H(x, y), ∂_y H(x, y))` has full row rank (MFCQ).
- **Counterexample**: Formalized in `Papers.arxiv_2605_21620.theorem1_counterexample` (`Papers/arxiv_2605_21620/GeneralModel.lean`). On a 1-participant, 1-state transport market with `H(x, y) = y^2 - x + 1 + y^3 = 0`, `G(x, y) = y - 1 ≤ 0`, `c(q) = q`, `d = 0`, and `q ∈ [-10, 10]`, the projected set is `S_x = (-∞, 3]` (globally star-shaped with respect to `0`), and `(q*, x*, y*) = (1, 1, 0)` is a strict local optimum (though not a global optimum, as e.g. `y = -2` gives feasible `q = x = -3 ∈ [-10, 10]` with lower cost `-3 < 1`) satisfying strict system MFCQ, nonlinear-program MFCQ, and KKT optimality with `λ = 1`, yielding `netRevenue = -1 < 0`.
- **Formalized statement**: Formalized in `Papers.arxiv_2605_21620.revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped` (`Papers/arxiv_2605_21620/GeneralModel.lean`), replacing projected star-shapedness with lifted local star-shapedness (`IsLiftedLocallyStarShaped`: existence of a feasible lift `(s • x, γ s) ∈ S` on `[1 - ε, 1]` with `γ 1 = y` that is left-differentiable at `s = 1`), which holds constructively in DC OPF, steady-state OGF, and AC OPF.

### 2. Pipe Pressure Bounds in the Common-Pressure Assumption (Assumption 1 and Theorem 3)

- **Compiled statement**: Assumption 1 assumes that `(N_g, E_g)` is connected and there exists `π_c > 0` lying in the nodal bounds `[π̲_i, π̄_i]` for all `i ∈ N_g`. Theorem 3 concludes that under Assumption 1, `S_{OGF}` is globally star-shaped and every local optimum satisfying MFCQ is revenue adequate.
- **Note**: In Eq. (16g), pipe inlet and outlet squared pressures `π_{ij}` and `π_{ji}` have independent box bounds `[π̲_{ij}, π̄_{ij}]`. Under the ray scaling `π_{ij}^s = π_c + s^2 (π_{ij} - π_c)` in Eq. (19b), `π_{ij}^s` approaches `π_c` as `s → 0`, which can exit `[π̲_{ij}, π̄_{ij}]` unless `π_c` also lies in the pipe squared-pressure bounds (the proof of Theorem 3 invokes `π_c ∈ [π̲_{ij}, π̄_{ij}]` without assuming it in Assumption 1).
- **Counterexample**: Formalized in `Papers.arxiv_2605_21620.theorem3_counterexample` (`Papers/arxiv_2605_21620/OptimalGasFlowWitnesses.lean`). On a 2-node, 1-pipe network without compressors with nodal bounds `[1, 5]`, pipe inlet bounds `[4, 5]`, pipe outlet bounds `[1, 3]`, and `π_c = 2`, `SatisfiesNodalCommonPressure` and MFCQ hold at the unique global optimum, yet `S_{OGF, x}` is not star-shaped and `netRevenue = -2 < 0`.
- **Formalized statement**: `Papers.arxiv_2605_21620.SatisfiesCommonPressure` (`Papers/arxiv_2605_21620/OptimalGasFlow.lean`) requires `π_c > 0` to lie in both nodal bounds `[piNodeMin i, piNodeMax i]` and pipe bounds `[piInMin e, piInMax e]`, `[piOutMin e, piOutMax e]`.

### 3. Compressor Operating Costs in Steady-State OGF (Problem (17) and Theorem 3)

- **Compiled statement**: The steady-state OGF objective in Problem (17) minimizes `∑_{i ∈ N_g} c_i q_i + ∑_{(i,j) ∈ E_g} c_{ij}(α_{ij})`, and Theorem 3 deduces revenue adequacy directly from Theorem 1 without assumptions on `c_{ij}`.
- **Note**: Unlike the abstract market problem (7) whose objective `c(q)` depends only on `q`, Problem (17) depends on the internal compression ratios `α_{ij}`. Along the ray-scaled curve `(s x, y^s)` in Eq. (19c), `α_{ij}^s ≤ α_{ij}` for `s ∈ [0, 1]`. If `c_{ij}(α_{ij})` decreases with `α_{ij}`, shrinking `s` from `1` increases compressor cost, contributing a negative term to `R = -λ^T x`.
- **Counterexample**: Formalized in `Papers.arxiv_2605_21620.theorem3_compCost_counterexample` (`Papers/arxiv_2605_21620/OptimalGasFlowWitnesses.lean`), where `SatisfiesCommonPressure`, MFCQ, and `C¹` smoothness hold on a 2-node active-compressor network with `c_{ij}(α) = -4 α`, yielding `netRevenue = -2 < 0` at the global optimum.
- **Formalized statement**: `Papers.arxiv_2605_21620.gasOptimal_isRevenueAdequate` (`Papers/arxiv_2605_21620/OptimalGasFlow.lean`) requires `c_{ij}` to be `C¹` at the optimal compression ratio and nondecreasing (`MonotoneOn`) on `[1, ∞)`.

### 4. Compression Ratio Interpolation Identity (Proof of Theorem 3, Eq. (19g))

- **Compiled statement**: In the proof of Theorem 3 (Eq. (19g)), for `α_{ij} ≠ 1` and `π_{ij} = π_i α_{ij}`, the paper writes `(α_{ij}^s - 1) / (α_{ij} - 1) = (s^2 π_c) / ((1 - s^2) π_c + s^2 π_i)`.
- **Note**: Expanding `(π_c + s^2 (π_i α_{ij} - π_c)) / (π_c + s^2 (π_i - π_c)) - 1` yields `(s^2 π_i (α_{ij} - 1)) / ((1 - s^2) π_c + s^2 π_i)`, so the numerator of `(α_{ij}^s - 1) / (α_{ij} - 1)` is `s^2 π_i` rather than `s^2 π_c`. Whenever `π_c > 0`, `π_i > 0`, and `0 < s < 1`, this ratio still lies strictly in `(0, 1)`, so the monotonicity conclusion `α_{ij}^s ∈ [1, ᾱ_{ij}]` remains valid.
- **Verification**: Proved as an exact algebraic identity in `Papers.arxiv_2605_21620.gasAlphaScale_sub_one_div` (`Papers/arxiv_2605_21620/OptimalGasFlow.lean`).

## Source & Attribution

- **Title**: *General Revenue Adequacy Conditions for Energy Transport Networks*
- **Author(s)**: Sidhant Misra, Marc Vuffray, Anatoly Zlotnik, Aleksandr M. Rudkevich
- **Copyright**: Copyright © 2026 Sidhant Misra, Marc Vuffray, Anatoly Zlotnik, Aleksandr M. Rudkevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21620 (`arXiv:2605.21620v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, theorems, and proofs in `arXiv:2605.21620v1` (Sections I–V) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no unproven assumptions. Where the literal statements in `arXiv:2605.21620v1` omit hypotheses needed for validity (see `## Formalization Notes`), both explicit counterexamples to the unamended statements and complete proofs of the amended theorems are formalized.

## Module Overview

- [`Papers/arxiv_2605_21620.lean`](Papers/arxiv_2605_21620/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2605_21620/GeneralModel.lean`](Papers/arxiv_2605_21620/GeneralModel.lean) (Section II):
  - Feasible sets `systemFeasibleSet`, `projectedFeasibleSet`, and `marketFeasibleSet`.
  - Transport market nonlinear program `TransportMarket`, KKT optimality `TransportMarket.IsKKTPoint`, and KKT necessity under MFCQ `TransportMarket.exists_isKKTPoint_of_isLocalOptimal_hasMFCQ`.
  - Net revenue `netRevenue` and revenue adequacy `IsRevenueAdequate`.
  - Mangasarian–Fromovitz constraint qualification (`SatisfiesStrictSystemMFCQ`, `SatisfiesSystemMFCQ`) and star-shapedness conditions (`IsLocallyStarShaped`, `IsGloballyStarShaped`, `IsGloballyStarShaped.isLocallyStarShaped`).
  - Repaired general revenue adequacy theorem (`HasShrinkageFeasibleDirection`, `IsLiftedLocallyStarShaped`, `revenueAdequate_of_isLocalOptimal_hasMFCQ_isLiftedLocallyStarShaped`) and counterexample `theorem1_counterexample`.
- [`Papers/arxiv_2605_21620/DCOptimalPowerFlow.lean`](Papers/arxiv_2605_21620/DCOptimalPowerFlow.lean) (Section III.A):
  - DC optimal power flow network carrier `DCPowerGrid`, skew-symmetric branch power flows `dcEdgeFlow`, feasible sets `dcMarketSet`, `dcSystemSet`, and `dcProjectedSet`, and transport market bridge `DCPowerGrid.toTransportMarket`.
  - Global and lifted local star-shapedness (`dcSystemSet_isGloballyStarShaped`, `dcSystemSet_isLiftedLocallyStarShaped`), DC OPF revenue adequacy (`dcTransportMarket_isRevenueAdequate_of_isLocalOptimal`, `dcOptimal_isRevenueAdequate`), and congested two-bus witness `twoBusDCOptimal_witness`.
- [`Papers/arxiv_2605_21620/OptimalGasFlow.lean`](Papers/arxiv_2605_21620/OptimalGasFlow.lean) (Section III.B):
  - Steady-state natural gas pipeline network `GasPipelineNetwork`, directed pipe flows `pipeIn`, `pipeOut`, and `gasEdgeFlow`, feasible sets `gasMarketSet`, `gasSystemSet`, and `gasProjectedSet`, and transport market / nonlinear program embeddings `GasPipelineNetwork.toTransportMarket` and `GasPipelineNetwork.toNonlinearProgram`.
  - Common-pressure assumptions `SatisfiesNodalCommonPressure` and `SatisfiesCommonPressure`, exact compression ratio interpolation identity `gasAlphaScale_sub_one_div`, quadratic-pressure scaling invariance `gasSystemSet_scale_mem`, star-shapedness (`gasSystemSet_isGloballyStarShaped`, `gasSystemSet_isLiftedLocallyStarShaped`), and repaired OGF revenue adequacy (`gasTransportMarket_isRevenueAdequate`, `gasOptimal_isRevenueAdequate`).
- [`Papers/arxiv_2605_21620/OptimalGasFlowWitnesses.lean`](Papers/arxiv_2605_21620/OptimalGasFlowWitnesses.lean) (Section III.B counterexamples and witness):
  - Two-node counterexamples `theorem3_counterexample` and `theorem3_compCost_counterexample`, together with active-compressor positive-revenue witness `theorem3_positive_witness`.
- [`Papers/arxiv_2605_21620/ACOptimalPowerFlow.lean`](Papers/arxiv_2605_21620/ACOptimalPowerFlow.lean) (Section IV):
  - AC optimal power flow network carrier `ACPowerGrid`, active/reactive branch flow equations and feasible sets `acMarketSet`, `acSystemSet`, and `acProjectedSet`, and transport market embedding `ACPowerGrid.toTransportMarket`.
  - Voltage-shrinkage scaling invariance (`acSystemSet_scale_mem`), lifted local star-shapedness under non-binding lower voltage bounds (`acSystemSet_isLiftedLocallyStarShaped`, `acSystemSet_isLocallyStarShaped`), AC OPF revenue adequacy (`acOptimal_isRevenueAdequate`), and non-degenerate two-bus witness `twoBusACSystem_witness`.
