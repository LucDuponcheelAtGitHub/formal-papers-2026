# Lean 4 Formalization of `arXiv:2610.21139v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When is a better LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*
- **Author(s)**: Swati Gupta, Tianjiao Li
- **Copyright**: Copyright © 2026 Swati Gupta, Tianjiao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21139 (`arXiv:2610.21139v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the mathematical definitions, algorithms, lemmas, propositions, theorems,
corollaries, remarks, and application models in `main_arXiv.tex`
(`arXiv:2610.21139v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms and zero `sorry`s. All declarations live inside
`namespace Papers.arxiv_2610_21139` and are built on canonical Euclidean, convex-analysis,
projection, linear-operator, and probability-measure carriers from `Mathlib`, `TauCeti`, and
`PaperLib`. As documented in `## Formalization Notes`, the literal
unconditioned `C_{\mathrm{sw}}^{\mathrm{PG}}` cost bounds of Theorem 3 and Corollary 2 for
`B > 0` are refuted on non-universal oracle pools (and replaced with weakened/conditional repairs),
while Proposition 4 and Theorem 1 carry explicit parameter refinements.

- **Mathematical scope**: Covers Sections 2–5 and Appendices A–B (GLM noisy labels and missing
  covariates; known-bias switching meta-algorithm; biased SGE recursion, rate, and contraction;
  switching-vs-fixed separation and break-even pricing; projected-gradient certificate; recursive
  regularization with SGE; budgeted sparse certification correctness, economic-switch bound,
  cost analysis, and U-shaped certification-frequency tradeoff).
- **Non-theorem sections**: Section 6 (empirical numerical/LLM-completion experiments, plots, and
  Appendix C prompt templates) contains experimental evaluations rather than mathematical theorems
  and is outside the formal proof scope.
- **Formalization notes**: Three parameter/hypothesis refinements and literal claim refutations for
  the compiled preprint (Proposition 4, Theorem 1, and Theorem 3 / Corollary 2) are documented
  collegially below under `## Formalization Notes`, with compiling
  genuine-carrier counterexamples in `Papers/arxiv_2610_21139/ErrataCounterexamples.lean` and
  repairs proved in `SgeRecursion.lean`, `BiasedSge.lean`, and `BudgetedCost.lean`.

## Formalization Notes

Three compiled statements in `main_arXiv.tex` (`arXiv:2610.21139v1`)
require explicit parameter or hypothesis refinements relative to the printed text. In each case,
we provide a compiling counterexample on a genuine Euclidean carrier (`EuclideanSpace ℝ (Fin 1)`)
satisfying all standing and stated assumptions of the preprint, together with the sharp repaired
statement and all downstream consequences under standard Lean axioms.

1. **Proposition 4 (Appendix A.1, `main_arXiv.tex:2363–2391`)**:
   - *Observation*: Proposition 4 states the general SGE recursion inequality (Proposition 4,
     Appendix A.1) under `\tau_1 \ge 0`, `\tau_t > 0` (`t \ge 2`), `\theta_t \ge 0`, and the
     stepsize/smoothness parameter relations in Proposition 4, without explicitly stating
     `\alpha_1 = 0` or the positivity/nonnegativity conditions `\eta_t > 0` (`1 \le t \le k + 1`),
     `\alpha_t > 0` (`2 \le t \le k`), and `\theta_{k+1} \ge 0` (the proof at `main_arXiv.tex:2665` drops the
     initial term `\theta_1 \mu \alpha_1 \|x_0 - x\|^2 / 2` using `\alpha_1 = 0`, which holds in
     Theorem 1 where `\alpha_t = (t - 1)/t`).
   - *Counterexample*: On `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`\mu = L = 1`), the exact
     noiseless unbiased gradient oracle, `x = 0`, `x_0 = e_0`, `k = 3`, `\alpha_1 = 100`,
     `\alpha_2 = 1/2`, `\alpha_3 = 2/3`, `\theta_t = t`, `\tau_t = (t - 1)/3`, and
     `(\eta_1, \eta_2, \eta_3, \eta_4) = (24, 62, 40, 1)`, every stated hypothesis of Proposition 4
     holds while the Proposition 4 recursion inequality strictly fails. Verified in
     `Papers.arxiv_2610_21139.sge_general_recursion_false_without_alpha_one_zero`
     (`ErrataCounterexamples.lean`).
   - *Repair*: Adding `\alpha_1 = 0`, `\theta_t \ge 0` (`1 \le t \le k + 1`), `\eta_t > 0`
     (`1 \le t \le k + 1`), and `\alpha_t > 0` (`2 \le t \le k`) restores the Proposition 4
     recursion inequality verbatim; proved in
     `Papers.arxiv_2610_21139.sge_general_recursion` (`SgeRecursion.lean`).

2. **Theorem 1 (Section 3.1, `main_arXiv.tex:496–522`)**:
   - *Observation*: Theorem 1 permits any stepsize parameter
     `\eta \ge \max\{24 L, 54 \mathcal{L}/m + 162 \mathcal{L}^2/(\mu m^2)\}` with no upper bound on
     `\eta`, while asserting the Theorem 1 rate inequalities with a fixed leading `\|x_0 - x^*\|^2`
     coefficient `(72 L + 162 \mathcal{L}/m + 486 \mathcal{L}^2/(\mu m^2)) / (k (k + 2))` (and `73 L`
     in the second inequality) and the Theorem 1 contraction guarantee. In the proof
     (`main_arXiv.tex:2491`), `\eta / 2` is bounded by
     `(24 L + 54 \mathcal{L}/m + 162 \mathcal{L}^2/(\mu m^2)) / 2`, which requires
     `\eta \le 24 L + 54 \mathcal{L}/m + 162 \mathcal{L}^2/(\mu m^2)` (e.g., equality at the `max`).
   - *Counterexamples*: On `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`\mu = L = 1`, `x^* = 0`,
     `\nabla f(0) = 0`), the exact noiseless unbiased gradient oracle (`\mathcal{L} = \sigma_*^2 = \mathcal{B} = 0`),
     `m = 1`, and `\|x_0 - x^*\| = 1`:
     - At `k = 13 \ge 3` and `\eta = 10000 \ge 24`, both rate inequalities of Theorem 1
       strictly fail simultaneously; verified in
       `Papers.arxiv_2610_21139.biasedSge_both_rates_false_for_large_eta`
       (`ErrataCounterexamples.lean`) and
       `Papers.arxiv_2610_21139.biasedSge_rate_false_for_large_eta` (`BiasedSge.lean`).
     - At `k = 98` (`k \ge T^{\mathrm{SGE}}(1, \lambda) = 98`) and `\eta = 10^6 \ge 24`, the
       Theorem 1 contraction guarantee also strictly fails; verified in
       `Papers.arxiv_2610_21139.biasedSge_contraction_false_for_large_eta`
       (`ErrataCounterexamples.lean`).
   - *Repair*:
     1. For arbitrary `\eta \ge \max\{24 L, 54 \mathcal{L}/m + 162 \mathcal{L}^2/(\mu m^2)\}`, the
        general `\eta`-dependent rate with leading coefficient `3 \eta / (k (k + 2))` holds
        unconditionally (`Papers.arxiv_2610_21139.biasedSge_general_eta_rate`, `BiasedSge.lean`).
     2. Under `\eta \le 24 L + 54 \mathcal{L}/m + 162 \mathcal{L}^2/(\mu m^2)` (including equality
        at the `max`), both Theorem 1 rate inequalities and the Theorem 1 contraction guarantee hold
        verbatim with the exact constant `2 / (9 k (k + 2))` (`biasedSge_rate`,
        `biasedSge_rate_of_grad_eq_zero`, and `biasedSge_contraction` in `BiasedSge.lean`).

3. **Theorem 3 (Section 5.3, `main_arXiv.tex:1818–1870`) and Corollary 2 (Section 5.3, `main_arXiv.tex:1955–2014`)**:
   - *Observation*: The literal unconditioned `C_{\mathrm{sw}}^{\mathrm{PG}}` bounds of Theorem 3
     and Corollary 2 at `B > 0` fail on non-universal oracle pools (`main_arXiv.tex:1730`), even on
     `noFalseEliminationEvent` under all standing and Proposition 2 hypotheses. In the proof of
     Theorem 3 (`main_arXiv.tex:1730` and `1873–1895`), on the high-probability event of
     Proposition 2 ("no block-admissible oracle is falsely removed"), the analysis asserts that every
     oracle `\lambda \in \mathcal{A}_k^{\mathrm{PG}}` remains in the active pool whenever
     Algorithm 3 executes stage `k`, yielding `C_\lambda(k) \le C_k^\star` (the stagewise switching
     inequality). When `B > 0`, however, an oracle `\lambda` that is PG-admissible at stages `0` and
     `1` but not at stage `2` can be scheduled for a multi-stage block `(0, 3)` whose budget spans
     beyond stage `1`. Because `\lambda` is not PG-admissible at the terminal stage `2`, block
     `(0, 3)` is not block-admissible; it can fail certification at level `3` (even on the
     Proposition 2 event) with partial progress `0` and be permanently eliminated from the pool
     before stage `1` is reached, leaving only expensive oracles at stage `1`.
   - *Counterexamples*: On `X = Set.univ ⊆ ℝ¹` with `f(x) = ‖x‖² / 2` (`\mu = L = 1`, `x^* = 0`),
     two deterministic oracles (`\ell = 2`) with biases `(3/5, 0)`, admissibility predicates
     `b \le R`, exact SGE two-piece stage costs `(1, 100)` (per-query costs `(1/98, 100/98)`),
     `R_0 = 1`, `\epsilon = 1/8` (`K = 3`), `\delta = 5/16` (`\mathcal{R} = 2`), `\zeta = 1`, and
     `c_{\mathrm{cert}} = 1` (with `C_{\mathrm{sw}}^{\mathrm{PG}} = 102` and
     `C_{\mathrm{bad}}^{\mathrm{PG}} = 1`):
     - At `B = 10 \in (0, 102]`, all standing and local Proposition 2 assumptions hold and the run
       lies in `noFalseEliminationEvent` with `level = 3`, yet total realized cost is `311`,
       exceeding both the Theorem 3 bound (`234 < 311`) and the Corollary 2 bound (`276.4 < 311`);
       verified in
       `Papers.arxiv_2610_21139.budgeted_cost_and_u_shape_false_without_pool_retention`
       (`ErrataCounterexamples.lean`).
     - At Corollary 2's optimal budget `B^* = \sqrt{51} \in (0, 102]`, the same run yields total
       realized cost `311` exceeding the Corollary 2 optimal bound `216 + 4\sqrt{204} < 311`;
       verified in
       `Papers.arxiv_2610_21139.budgeted_u_shape_optimal_false_without_pool_retention`
       (`ErrataCounterexamples.lean`).
   - *Repairs*: Both complementary repairs are proved in `BudgetedCost.lean`, and **both
     materially weaken the preprint's original `C_{\mathrm{sw}}^{\mathrm{PG}}` claim** when `B > 0`
     and the oracle pool contains non-universal oracles:
     1. *Pool retention (Version A)*: Under the added trajectory-level pool-retention hypothesis
        `hret` (`\mathcal{A}_k^{\mathrm{PG}} \subseteq \mathcal{P}_b` on active blocks, which is
        only established unconditionally when `B = 0`, proved in `poolRetention_of_budget_zero`, or
        when all oracles in the pool are PG-admissible through `K`, proved in
        `poolRetention_of_all_pgAdmissible`), Theorem 3 and Corollary 2 hold against
        `C_{\mathrm{sw}}^{\mathrm{PG}}` and `C_{\mathrm{bad}}^{\mathrm{PG}}` (`budgeted_cost_le`,
        `budgeted_u_shape_tradeoff`, `budgeted_u_shape_optimal`). Adding this retention hypothesis
        for `B > 0` materially weakens the unconditioned preprint claim.
     2. *Unconditional global benchmark (Version B)*: Without any pool-retention assumption, every
        globally PG-admissible oracle is guaranteed never to be falsely eliminated on
        `noFalseEliminationEvent` (`mem_pool_of_universal_blockAdmissible`), so Theorem 3 and
        Corollary 2 hold unconditionally on the Proposition 2 event against the weaker
        global-admissible benchmark `C_{\mathrm{sw}}^{\mathrm{global}}` and
        `C_{\mathrm{bad}}^{\mathrm{global}}` (`budgeted_cost_le_global`,
        `budgeted_u_shape_tradeoff_global`, `budgeted_u_shape_optimal_global`). Replacing
        `C_{\mathrm{sw}}^{\mathrm{PG}}` with `C_{\mathrm{sw}}^{\mathrm{global}}` materially weakens
        the benchmark relative to the preprint's original `C_{\mathrm{sw}}^{\mathrm{PG}}` claim.
   - *Downstream results not formalized*: None; Corollary 2 is likewise addressed in its literal
     unconditioned `C_{\mathrm{sw}}^{\mathrm{PG}}` form and repaired above.

## Module Map

| Module | Contents |
| :--- | :--- |
| `SmoothConvex.lean` | `IsSmoothStronglyConvex` bridged to `StrongConvexOn` and `TauCeti.HasLipschitzGrad`, constrained minimizer `optPoint` and `optVal`, first-order optimality, and quadratic regularization. |
| `ProjectedGradient.lean` | Euclidean projection `euclidProj` (via `GameTheory.hilbertProjection`), proximal quadratic step `proxQuadStep`, projected-gradient mapping `projGradMap`, and Lemma 1 (`lem:pg-certificate`, including sharp `3/(8L)` canonical descent). |
| `MixedFidelityOracle.lean` | `StochasticOracle`, `IsMixedFidelityOracle` (persistent bias + state-dependent variance + joint measurability), mini-batch `minibatchOracle` with `1/m` variance reduction, and concrete quadratic witnesses. |
| `Applications.lean` | Section 2: population GLM objective (`isMinOn_glmObjective`, `optVal_glmObjective`, `optPoint_glmObjective`) and curvature operators; Section 2.1 noisy-label oracle (`noisyLabelOracle`); Section 2.2 missing-covariate GLM and linear-regression oracles (`missingCovOracle`, spectral/Rayleigh characterization of `fluctuationSecondMomentOp`). |
| `SgeRecursion.lean` | Algorithm 2 (`alg:sge`), measurability and feasibility, Proposition 4 (`prop:general_convergence`, repaired with `\alpha_1 = 0`), tightened `t = 1, 2` recursion, and `t = 1` bound. |
| `BiasedSgeParams.lean` | SGE stepsize/weight schedules (`sgeAlpha`, `sgeTau`, `sgeEta`, `sgeTheta`, `sgeEtaMin`, `sgeEtaSum`), Lipschitz and state-variance absorption inequalities, residual-variance sum, and self-bounding bias lemma. |
| `BiasedSgeTraj.lean` | Product-measure stochastic trajectories (`sgeSingleX`, `sgeTrajX`), joint measurability, `L²` integrability (`memLp_sgeTrajX`), zero-mean martingale cross-terms, and state-dependent variance bounds. |
| `BiasedSge.lean` | Theorem 1 (`thm:sge`): general-`η₀` rate, repaired Theorem 1 rate bounds (with and without `∇f(x^*) = 0`), random warm-start rate, Theorem 1 contraction guarantee, operational query-locality (`sgeContractSubroutine_eq_of_eq_lt`), and `sgeContract_isDistanceContractionSubroutine`. |
| `KnownBiasSwitching.lean` | Section 3–4 & Appendix A.2: Definition 1 (`IsDistanceContractionSubroutine`), Algorithm 1 (`knownBiasIter`, realized cost `sum_knownBias_selected_cost_eq_adaptiveStageCost`), Proposition 1 (`knownBias_stagewise_convergence`), Corollary 1 (`sge_bestFixed_cost_le_log`, `sge_separation_two_oracle`, `sge_separation_two_oracle_eps`, `sge_fixed_le_ratio_adap`), Remark 1 (`sge_domination`, `sge_strict_domination`), and break-even prices (`breakEvenPrice`, `sgeBreakEvenPrice`, fine-regime `sgeBreakEvenPrice_fine`). |
| `RecursiveRegularization.lean` | Recursive regularization objectives (`rrObj`, `rrOptPoint`, `rrOracle`), Lemma 4 (`lem:rr-noise`: `rrOracle_isMixedFidelityOracle`, `rrEffVarSq_expectation_le`), and Proposition 3 (`prop:rr-pg`: `rr_pg_reduction`). |
| `RrSgeSubroutine.lean` | Algorithm 4 (`alg:rr-sge`: `rrSgeHistory`, `rrSgeIterate`, `rrSgeSubroutine`), operational query-locality (`rrSgeSubroutine_eq_of_eq_lt`), complexity bounds (`rrSgeTotalEvals_le_complexity`, `rrSgeTotalEvals_le_sgeComplexity`), and Theorem 2 (`thm:rr-sge-subroutine`: `rrSge_pg_reduction`, `rrSge_isPGReductionSubroutine`). |
| `BudgetedBlocks.lean` | Definition 2 (`IsPGReductionSubroutine`), homogeneous block planner (`planBlockEndpoint`, `planBlockStopReason`), `certifiedLevel`, `IsBlockAdmissible`, Lemma 2 (`lem:block-validity`: `block_validity`), sequential trial execution (`seqBlockOutcome`), and Lemma 3 (`prop:sequential-block-cert`: `sequential_block_certification`). |
| `BudgetedCertification.lean` | Algorithm 3 (`alg:budgeted-certification`: `selectBlockOracle`, `budgetedStep`, `budgetedRun`), deterministic state/disjointness invariants, `noFalseEliminationEvent`, and Proposition 2 (`prop:budgeted-correctness`: `budgeted_correctness`, `budgeted_correctness_of_universal_oracle`). |
| `BudgetedCost.lean` | Section 5.3: switching benchmarks, Lemma 5 (`lem:block-counts`: `economic_switches_le_choose_two`, `sge_economic_switches_le_choose_two`), Theorem 3 (`thm:budgeted-cost`: `budgeted_cost_le` and `budgeted_cost_le_global`), and Corollary 2 (`cor:budgeted-U`: `budgeted_u_shape_tradeoff`, `budgeted_u_shape_optimal`, and global counterparts). |
| `ErrataCounterexamples.lean` | Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)` for Proposition 4, Theorem 1 (rate and contraction), Theorem 3, and Corollary 2. |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and non-singleton oracle pools for all headline theorems across Sections 2–5. |

## Paper-to-Lean Correspondence

| Paper item (`main_arXiv.tex`) | Primary Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2.1 (Noisy labels) | `noisyLabelOracle`, `isMixedFidelityOracle_noisyLabelOracle`, `optVal_glmObjective` | `Applications.lean` |
| Section 2.2 (Missing covariates, GLM & lin. reg.) | `missingCovOracle`, `isMixedFidelityOracle_missingCovOracle`, `isMixedFidelityOracle_linReg_missingCovOracle`, `exists_unit_inner_fluctuationSecondMomentOp_eq_norm` | `Applications.lean` |
| Definition 1 (`def:contraction-routine`) | `IsDistanceContractionSubroutine` | `KnownBiasSwitching.lean` |
| Algorithm 1 (`alg:known`) | `selectKnownBiasOracle`, `knownBiasIter`, `sum_knownBias_selected_cost_eq_adaptiveStageCost` | `KnownBiasSwitching.lean` |
| Proposition 1 (`prop:known-restart`) | `knownBias_stagewise_convergence`, `knownBias_eps_convergence` | `KnownBiasSwitching.lean` |
| Algorithm 2 (`alg:sge`) | `sgeState`, `sgeX`, `sgeZ`, `sgeTrajX` | `SgeRecursion.lean`, `BiasedSgeTraj.lean` |
| Proposition 4 (`prop:general_convergence`) | `sge_general_recursion` (refined; see `## Formalization Notes`) | `SgeRecursion.lean` |
| Theorem 1 (`thm:sge`) | `biasedSge_general_eta_rate`, `biasedSge_rate`, `biasedSge_rate_of_grad_eq_zero`, `biasedSge_contraction` (refined; see `## Formalization Notes`), `sgeContractSubroutine_eq_of_eq_lt`, `sgeContract_isDistanceContractionSubroutine` | `BiasedSge.lean` |
| Corollary 1 (`corollary_known`) | `sge_bestFixed_cost_le_log`, `twoPiece_separation_two_oracle`, `sge_separation_two_oracle`, `sge_separation_two_oracle_eps`, `twoPiece_fixed_le_ratio_adap`, `sge_fixed_le_ratio_adap` | `KnownBiasSwitching.lean` |
| Section 4 & Remark 1 (`rem:domination`) | `sge_domination`, `sge_strict_domination`, `sgeStageCost_lt_of_strict_domination`, `breakEvenPrice`, `price_competitive_iff_le_breakEvenPrice`, `sgeBreakEvenPrice`, `sgeBreakEvenPrice_eq_inf'_pairwise`, `sgeBreakEvenPrice_fine` | `KnownBiasSwitching.lean` |
| Lemma 1 (`lem:pg-certificate`) | `projGradMap_descent_le`, `projGradMapCanonical_descent_le_sharp`, `norm_sub_opt_le_projGradMap`, `norm_sub_opt_sq_le_half_sq_of_projGradMap_le` | `ProjectedGradient.lean` |
| Definition 2 (`def:pg-reduction-routine`) | `IsPGReductionSubroutine` | `BudgetedBlocks.lean` |
| Lemma 2 (`lem:block-validity`) | `block_validity` | `BudgetedBlocks.lean` |
| Algorithm 3 (`alg:budgeted-certification`) | `planBlockEndpoint`, `seqBlockOutcome`, `budgetedStep`, `budgetedRun` | `BudgetedBlocks.lean`, `BudgetedCertification.lean` |
| Lemma 3 (`prop:sequential-block-cert`) | `sequential_block_certification` | `BudgetedBlocks.lean` |
| Proposition 2 (`prop:budgeted-correctness`) | `budgeted_correctness`, `budgeted_correctness_of_universal_oracle` | `BudgetedCertification.lean` |
| Algorithm 4 (`alg:rr-sge`) | `rrSgeHistory`, `rrSgeIterate`, `rrSgeSubroutine`, `rrSgeSubroutine_eq_of_eq_lt` | `RrSgeSubroutine.lean` |
| Lemma 4 (`lem:rr-noise`) | `rrOracle_isMixedFidelityOracle`, `rrEffVarSq_expectation_le` | `RecursiveRegularization.lean` |
| Proposition 3 (`prop:rr-pg`) | `rr_pg_reduction` | `RecursiveRegularization.lean` |
| Theorem 2 (`thm:rr-sge-subroutine`) | `rrSge_pg_reduction`, `rrSge_isPGReductionSubroutine`, `rrSgeTotalEvals_le_sgeComplexity` | `RrSgeSubroutine.lean` |
| Lemma 5 (`lem:block-counts`) | `economic_switches_le_choose_two`, `sge_economic_switches_le_choose_two` | `BudgetedCost.lean` |
| Theorem 3 (`thm:budgeted-cost`) | `budgeted_cost_le`, `budgeted_cost_le_global` (refined; see `## Formalization Notes`) | `BudgetedCost.lean` |
| Corollary 2 (`cor:budgeted-U`) | `budgeted_u_shape_tradeoff`, `budgeted_u_shape_optimal`, `budgeted_u_shape_tradeoff_global`, `budgeted_u_shape_optimal_global` (refined; see `## Formalization Notes`) | `BudgetedCost.lean` |
| Joint non-vacuity witnesses | `noisyLabelOracle_nonvacuity_witness`, `missingCovOracle_nonvacuity_witness`, `linReg_missingCovOracle_nonvacuity_witness`, `biasedSge_nonvacuity_witness`, `knownBias_nonvacuity_witness`, `rr_and_rrSge_nonvacuity_witness`, `budgeted_blocks_and_correctness_nonvacuity_witness`, `budgeted_cost_and_u_shape_nonvacuity_witness` | `Witnesses.lean` |
