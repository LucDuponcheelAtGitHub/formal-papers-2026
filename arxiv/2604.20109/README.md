# Lean 4 Formalization: *Learning to Solve the Quadratic Assignment Problem with Warm-Started MCMC Finetuning* (`arXiv:2604.20109v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning to Solve the Quadratic Assignment Problem with Warm-Started MCMC Finetuning*
- **Author(s)**: Yicheng Pan, Ruisong Zhou, Haijun Zou, Tianyou Li, Zaiwen Wen
- **Copyright**: Copyright © 2026 Yicheng Pan, Ruisong Zhou, Haijun Zou, Tianyou Li, Zaiwen Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20109 (`arXiv:2604.20109v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical formulations, theorems, algorithmic operators,
bandwidth-minimization reduction, and baseline/appendix analyses of `arXiv:2604.20109v1`
in Lean 4 inside `namespace Papers.arxiv_2604_20109`, exported via
[`Papers/arxiv_2604_20109.lean`](Papers/arxiv_2604_20109/). All declarations are verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Two repairable statement discrepancies are documented in [Formalization Notes](#formalization-notes):
1. Appendix B.2 (`main.tex:953`, stating $K = D^\top \otimes F$ for Lawler's QAP specialization
   to Koopmans–Beckmann's QAP) is refuted by explicit `Fin 2` counterexamples
   (`erratum_lawler_koopmans_beckmann_counterexample` and
   `erratum_lawler_koopmans_beckmann_row_counterexample`) and sharply repaired ($K = D \otimes F$
   with `Matrix.vecCol`/`Matrix.vec`, $K = F \otimes D$ with `Matrix.vecRow`, or under
   `D.IsSymm ∨ F.IsSymm`).
2. Section 5 (`alg:bi-plma`, `main.tex:466–480`) returns $\overline{m} = 1 \neq 0 = G.\mathrm{bandwidth}$
   on edgeless graphs (`G = ⊥`, `2 ≤ n`), refuted by `erratum_biPlmaLoop_bot_counterexample` /
   `erratum_biPlmaLoop_bot_fin_two` and sharply repaired both by `1 ≤ G.bandwidth` (`G ≠ ⊥`) and by
   checking $h(0) \le 0$ first (`biPlmaExact_eq_bandwidth`).

Sections 6 and Appendices C–D (`sec:experiments`, `tab:synthetic`, `tab:qaplib_details`,
`tab:taixxeyy_details`, `subsec:architecture_details`, `apx:subsec-batch-wise`, and the three
empirical plots) report numerical benchmark experiments and hyperparameters rather than
mathematical theorems and are not formalized.

## Module Map & Paper Correspondence

1. **[`QAP.lean`](Papers/arxiv_2604_20109/QAP.lean)** — Section 3 (`sec:formulation`) and EBM core (`eq:ebm`):
   - **Koopmans–Beckmann formulations (`eq:qap-pi`, `eq:qap-matrix`)**: `qapFrobeniusCost`,
     `qapFrobeniusCost_eq_trace`, `qapFrobeniusCost_permMatrix`, `IsBinaryDoublyStochastic`,
     `isBinaryDoublyStochastic_iff_isPermutationMatrix`, `isBinaryDoublyStochastic_iff_exists_permMatrix`,
     `isBinaryDoublyStochastic_iff_mem_doublyStochastic`, and
     `sInf_qapFrobeniusCost_eq_minKoopmansBeckmann`.
   - **Simplex equivalence (`eq:prob-form`, `thm:eq`)**: `simplexExpectedCost`, `pmfExpectedCost`,
     `thm_eq_minVal`, `qap_prob_min_eq`, `pmfExpectedCost_sInf_eq`, `thm_eq_minimizer_iff`,
     `pmfExpectedCost_eq_min_iff`, and `qap_prob_minimizer_iff`.
   - **2-swap local search (`alg:local_search`)**: `twoSwapAction`, `twoSwapDelta`,
     `koopmansBeckmannCost_twoSwap_sub` ($O(n)$ incremental delta identity), `localSearchStep`,
     `localImproveMap`, and monotonicity `koopmansBeckmannCost_localImproveMap_le`.
   - **Pushforward transformation (`eq:pushforward-obj`)**: `pushforwardProbDist`,
     `simplexExpectedCost_pushforwardProbDist`, `pmfExpectedCost_map`, and
     `pmfExpectedCost_map_localImproveMap_le`.
   - **EBM core & `Fin 3` witnesses**: `ebmScore`, `ebmPartition`, `ebmProb`, `ebmPMF`,
     `ebmExpectation`, `isBinaryDoublyStochastic_fin_three_swap`, and `twoSwapDelta_fin_three_witness`.

2. **[`EBMAndMCMC.lean`](Papers/arxiv_2604_20109/EBMAndMCMC.lean)** — Section 4.1 (`eq:ebm`, `eq:mh-general`, `eq:mh-symmetric`):
   - **Frobenius distance equivalence**: `ebmFrobeniusEnergy`, `frobenius_norm_sq_permMatrix`,
     `frobenius_norm_sq_permMatrix_sub`, `ebmFrobeniusEnergy_eq`, `ebmProb_eq_normalized_frobenius`,
     and the measure bridge `ebmDensity`, `ebmTargetMeasure`, `ebmTargetMeasure_eq_toMeasure_ebmPMF`,
     `isProbabilityMeasure_ebmTargetMeasure`.
   - **Symmetric 2-swap Metropolis–Hastings kernel**: `twoSwapScoreDiff`, `ebmScore_twoSwap_sub`,
     `ebmProb_twoSwap_div`, `twoSwapProposalDensity` (`twoSwapProposalDensity_symm`,
     `sum_twoSwapProposalDensity`, `lintegral_twoSwapProposalDensity` for `2 ≤ Fintype.card ι`),
     exact $O(1)$ Hastings ratio `mhAcceptProb_ebmDensity_twoSwap`, kernel `ebmMHKernel`,
     reversibility (`isReversible_ebmMHKernel`), stationarity (`invariant_ebmMHKernel`,
     `ebmPMF_bind_toPMF_ebmMHKernel`), and `ebmMHKernel_fin_three_witness`.

3. **[`GradientEstimator.lean`](Papers/arxiv_2604_20109/GradientEstimator.lean)** — Section 4.1 (`thm:unbiased-gradient-estimator`, `eq:gd-est`) & Appendix A (`apx:proof`):
   - **Score-function & covariance gradient identities**: `ebmVecExpectation`,
     `ebmExpectedObjective`, `hasGradientAt_ebmPartition`, `hasGradientAt_log_ebmPartition`,
     `hasGradientAt_log_ebmProb`, `hasGradientAt_ebmProb`, `hasGradientAt_ebmExpectedObjective_score`,
     and `gradient_ebmExpectedObjective_eq_cov`.
   - **Unbiasedness (`2 ≤ N`) and almost-sure consistency**: `gradientEstimator`,
     `thm_unbiased_gradient_estimator_unbiased`, `thm_unbiased_gradient_estimator_consistent`,
     canonical countable product instantiations `thm_unbiased_gradient_estimator_unbiased_infinitePi`
     and `thm_unbiased_gradient_estimator_consistent_infinitePi`, plus `gradientEstimator_fin_two_witness`.

4. **[`BandwidthMinimization.lean`](Papers/arxiv_2604_20109/BandwidthMinimization.lean)** — Section 5 (`sec:application-BM`, `eq:hm`, `eq:bm`, `alg:bi-plma`):
   - **Graph-to-matrix bandwidth equivalence**: `permGraphBandwidth`,
     `permGraphBandwidth_eq_matrixBandwidth`, `simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le`,
     and `simpleGraph_bandwidth_eq_sInf_matrixBandwidth`.
   - **Toeplitz QAP reduction**: `bmToeplitz` (via `Matrix.toeplitz`, with `bmToeplitz_isToeplitz`),
     `bmQapVal`, `bmQapVal_eq_minKoopmansBeckmann`, `bmQapVal_anti`, `bmQapVal_eq_zero_iff_bandwidth_le`,
     `bmQapVal_pos_iff_lt_bandwidth`, `sInf_bmQapVal_eq_zero_eq_bandwidth`, and
     `eq_bandwidth_iff_unique_bm_min`.
   - **Bi-PLMA bisection (`alg:bi-plma`) & edgeless-graph repair**: `biPlmaStep`, `biPlmaLoop`,
     invariant and termination proofs (`biPlmaLoop_eq_of_invariant`), exact convergence
     `biPlmaLoop_eq_bandwidth` / `biPlmaLoop_eq_bandwidth_of_ne_bot` (for `0 < n` and
     `1 ≤ G.bandwidth`, i.e., `G ≠ ⊥`), explicit counterexamples `erratum_biPlmaLoop_bot_counterexample` /
     `erratum_biPlmaLoop_bot_fin_two`, repaired `biPlmaExact` (`biPlmaExact_eq_bandwidth`), and
     `Fin 4` witnesses on `pathGraph 4` and `cycleGraph 4`.

5. **[`ModelAndAlgorithms.lean`](Papers/arxiv_2604_20109/ModelAndAlgorithms.lean)** — Section 4.2–4.4 (`eq:gcn`, `eq:att`, `alg:pretrain`, `alg:finetune`) & Section 5 BM heatmap:
   - **Cross-graph attention & log-Sinkhorn (`eq:gcn`, `eq:att`)**: `cganInitFeatures`,
     `cganInitEmbed`, `block_cganInitEmbed_eq`, `matMean`, `centeredMat`, `gcnLayer`,
     `blockDiag_gcn_eq`, `cganGcnStack`, `crossAttnLayer` (using `Matrix.rowSoftmax`),
     `blockOffDiag_crossAttn_eq`, `cganAttnStack`, `logSinkhornRowStep`, `logSinkhornColStep`
     (using `Finset.logSumExp`), `logSinkhorn`, `logSinkhorn_succ_eq_transpose_logSinkhornPlan`
     (bridging to `TauCeti`'s `Matrix.logSinkhornPlan`), `cganHeatmap`, `cganForward`,
     `abs_cganForwardLogits_lt`, `sum_exp_col_cganForward_succ`, and `bmDirectHeatmap`
     (`sum_exp_col_bmDirectHeatmap_succ`).
   - **Pretraining & finetuning algorithms (`alg:pretrain`, `alg:finetune`)**: `ebmPushforwardLoss`,
     `plmaPushforwardLoss`, `pretrainBatchGradEst`, `pretrainBatchGradEst_unbiased` (`2 ≤ N`),
     `pretrainBatchGradEst_pushforward_unbiased`, `finetuneBatchGradEst`,
     `finetuneBatchGradEst_unbiased_of_iid` (`2 ≤ K * M`, under i.i.d. draws from `ebmPMF`), and
     within-group best retention (`withinGroupBest`, `cost_withinGroupBest_le`,
     `withinGroupBest_localImprove_le`), plus `Fin 2` witnesses.
   *(Note: In `alg:pretrain` and `alg:finetune`, the practical optimizer steps (`Adam`) and
   short-chain warm-started MCMC sampling are procedural heuristics; the proved statistical claims
   are the pushforward identity and unbiasedness under exact `ebmPMF` draws.)*

6. **[`BaselinesAndLawler.lean`](Papers/arxiv_2604_20109/BaselinesAndLawler.lean)** — Appendix B.2 (`apx:subsec-implementation-baseline`, `alg:ipfp`, `AR-Seq`):
   - **Lawler vs. Koopmans–Beckmann QAP (`main.tex:953`)**: `lawlerQapCost` on `Matrix.vecCol`,
     `Matrix.vec`, and `Matrix.vecRow`, refutations `erratum_lawler_koopmans_beckmann_counterexample` /
     `erratum_lawler_koopmans_beckmann_row_counterexample`, and exact repairs
     `lawlerQapCost_kronecker_eq_qapFrobeniusCost`,
     `lawlerQapCost_kronecker_vec_eq_qapFrobeniusCost`,
     `lawlerQapCost_kronecker_row_eq_qapFrobeniusCost`, `lawlerQapCost_transpose_kronecker_eq`, and
     `lawlerQapCost_transpose_kronecker_eq_of_isSymm`.
   - **IPFP for Koopmans–Beckmann QAP (`alg:ipfp`)**: `ipfpGrad`, `hasGradientAt_qapFrobeniusCost`,
     exact quadratic line-search expansion (`ipfpQuadA`, `ipfpQuadB`, `qapFrobeniusCost_line_eq`,
     `ipfpQuadB_eq_inner`), step-size optimality (`ipfpStepSize`, `ipfpStepSize_minimizes`,
     `ipfpStep_cost_le`), and Birkhoff-polytope invariance & Hungarian step descent over both
     `convexHull ℝ` and Mathlib's `doublyStochastic ℝ ι` (`permMatrix_mem_convexHull`,
     `ipfp_convexHull_mem_step`, `ipfp_hungarian_step_descent`,
     `convexHull_permMatrix_eq_doublyStochastic`, `ipfp_doublyStochastic_mem_step`,
     `ipfp_hungarian_step_descent_doublyStochastic`).
   - **Autoregressive `AR-Seq` baseline**: `arSeqProb`, `arSeqProb_pos`, `sum_arSeqProb_eq_one`,
     `isProbDist_arSeqProb`, and `arSeqPMF`, plus `Fin 2` witnesses.

## Verification

Verified on the final commit under Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2604_20109`
- `lake exe axioms --module Papers.arxiv_2604_20109`

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing
*Learning to Solve the Quadratic Assignment Problem with Warm-Started MCMC Finetuning*
(Yicheng Pan, Ruisong Zhou, Haijun Zou, Tianyou Li, Zaiwen Wen, `arXiv:2604.20109v1`,
compiled source `main.tex`).

### 1. Kronecker Product Representation of Koopmans–Beckmann QAP as Lawler's QAP (Repairable)

- **Source location**: Appendix B.2 (*Baseline Details*, `apx:subsec-implementation-baseline`),
  `main.tex:953` (`arXiv:2604.20109v1`).
- **Compiled statement**: The text writes Lawler's QAP over binary doubly stochastic matrices
  $X \in \{0,1\}^{n \times n}$ ($X \mathbf{1}_n = \mathbf{1}_n$, $X^\top \mathbf{1}_n = \mathbf{1}_n$) as
  $\min_X \mathrm{vec}(X)^\top K \mathrm{vec}(X)$ and Koopmans–Beckmann's QAP as
  $\min_X \mathrm{trace}(F^\top X D X^\top)$, and states:
  *"The Koopmans-Beckmann formulation is a special case of Lawler's QAP where $K = D^{\top} \otimes F$."*
- **Discrepancy**: For general (possibly asymmetric) matrices $F, D \in \mathbb{R}^{n \times n}$,
  $K = D^{\top} \otimes F$ does not reproduce $\mathrm{trace}(F^\top X D X^\top) = \langle F, X D X^\top \rangle_F$:
  - Under standard column-major vectorization $\mathrm{vec}_{\mathrm{col}}(X)_{(j, i)} = X_{ij}$
    (`Matrix.vecCol`, definitionally equal to Mathlib's `Matrix.vec`),
    $$\mathrm{vec}_{\mathrm{col}}(X)^\top (D^{\top} \otimes F) \mathrm{vec}_{\mathrm{col}}(X) = \langle F, X D^{\top} X^\top \rangle_F,$$
    which matches the Koopmans–Beckmann objective with $D$ replaced by $D^\top$ (`lawlerQapCost_transpose_kronecker_eq`).
  - Under row-major vectorization $\mathrm{vec}_{\mathrm{row}}(X)_{(i, j)} = X_{ij}$
    (`Matrix.vecRow`), $D^\top \otimes F$ matches neither $\langle F, X D X^\top \rangle_F$
    nor $\langle F, X D^\top X^\top \rangle_F$ in general.
  - Taking $n = 2$, $F = D = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, and $X = I_2$ gives
    $\langle F, X D X^\top \rangle_F = 1$ while
    $\mathrm{vec}_{\mathrm{col}}(X)^\top (D^\top \otimes F) \mathrm{vec}_{\mathrm{col}}(X) = 0$
    and $\mathrm{vec}_{\mathrm{row}}(X)^\top (D^\top \otimes F) \mathrm{vec}_{\mathrm{row}}(X) = 0$.
- **Lean counterexamples (under standard Lean axioms)**:
  - `Papers.arxiv_2604_20109.erratum_lawler_koopmans_beckmann_counterexample`
    ([`BaselinesAndLawler.lean`](Papers/arxiv_2604_20109/BaselinesAndLawler.lean)) exhibits $F, D, X \in \mathbb{R}^{2 \times 2}$
    satisfying `IsBinaryDoublyStochastic X` with
    `lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecCol X) ≠ qapFrobeniusCost F D X`.
  - `Papers.arxiv_2604_20109.erratum_lawler_koopmans_beckmann_row_counterexample`
    ([`BaselinesAndLawler.lean`](Papers/arxiv_2604_20109/BaselinesAndLawler.lean)) exhibits the same failure under row-major
    vectorization `Matrix.vecRow X`.
- **Sharp repairs (proved in [`BaselinesAndLawler.lean`](Papers/arxiv_2604_20109/BaselinesAndLawler.lean))**:
  - `Papers.arxiv_2604_20109.lawlerQapCost_kronecker_eq_qapFrobeniusCost` (and
    `lawlerQapCost_kronecker_vec_eq_qapFrobeniusCost` for `Matrix.vec`): for all $F, D, X$,
    $$\mathrm{vec}_{\mathrm{col}}(X)^\top (D \otimes F) \mathrm{vec}_{\mathrm{col}}(X) = \langle F, X D X^\top \rangle_F$$
    (no transpose on $D$).
  - `Papers.arxiv_2604_20109.lawlerQapCost_kronecker_row_eq_qapFrobeniusCost`: for all $F, D, X$,
    $$\mathrm{vec}_{\mathrm{row}}(X)^\top (F \otimes D) \mathrm{vec}_{\mathrm{row}}(X) = \langle F, X D X^\top \rangle_F.$$
  - `Papers.arxiv_2604_20109.lawlerQapCost_transpose_kronecker_eq_of_isSymm`: under the symmetry
    hypothesis $D^\top = D \lor F^\top = F$ (`D.IsSymm ∨ F.IsSymm`), the stated formula
    $K = D^\top \otimes F$ holds verbatim with column-major vectorization.
  *(Note: The symmetric case covers symmetric QAP benchmarks, whereas asymmetric QAPLIB instances such as `lipa` and `tai*b` have asymmetric $F$ and $D$.)*

### 2. Bi-PLMA Bisection Boundary Case for Edgeless Graphs (`m* = 0`, Repairable)

- **Source location**: Section 5 (`alg:bi-plma`), `main.tex:466–480`
  (`arXiv:2604.20109v1`).
- **Compiled statement**: Algorithm 4 initializes $\underline{m} = 0$, $\overline{m} = n - 1$, iterates
  while $\overline{m} - \underline{m} > 1$ with midpoint $m = \lceil (\underline{m} + \overline{m}) / 2 \rceil$
  (setting $\underline{m} \leftarrow m$ if $\hat{h}(m) > 0$ and $\overline{m} \leftarrow m$ otherwise),
  and returns $\overline{m}$ without an initial check at $m = 0$ or an explicit non-edgeless assumption
  $G \neq \bot$ ($m^* \ge 1$).
- **Discrepancy**: On any edgeless graph $G = \bot$ on $n \ge 2$ vertices (for which the true optimal
  bandwidth is $m^* = 0$ and $h(m) = 0$ for all $m \ge 0$), the midpoint
  $m = \lceil (0 + \overline{m}) / 2 \rceil$ never reaches $0$ while $\overline{m} - 0 > 1$. Thus the
  while-loop halts at $(\underline{m}, \overline{m}) = (0, 1)$ and returns $\overline{m} = 1 \neq 0 = m^*$.
- **Lean counterexamples (under standard Lean axioms)**:
  - `Papers.arxiv_2604_20109.erratum_biPlmaLoop_bot_counterexample`
    ([`BandwidthMinimization.lean`](Papers/arxiv_2604_20109/BandwidthMinimization.lean)): for every $n \ge 2$,
    `(⊥ : SimpleGraph (Fin n)).bandwidth = 0` while `biPlmaLoop (bmQapVal ⊥) 0 (n - 1) = 1`.
  - `Papers.arxiv_2604_20109.erratum_biPlmaLoop_bot_fin_two`
    ([`BandwidthMinimization.lean`](Papers/arxiv_2604_20109/BandwidthMinimization.lean)): concrete `Fin 2` instance
    `biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin 2))) 0 1 = 1 ≠ 0`.
- **Sharp repairs (proved in [`BandwidthMinimization.lean`](Papers/arxiv_2604_20109/BandwidthMinimization.lean))**:
  - `Papers.arxiv_2604_20109.biPlmaLoop_eq_bandwidth` and
    `Papers.arxiv_2604_20109.biPlmaLoop_eq_bandwidth_of_ne_bot`: `biPlmaLoop (bmQapVal G) 0 (n - 1)`
    converges to `G.bandwidth` on every nonempty graph (`0 < n`) with `1 ≤ G.bandwidth` (equivalently
    `G ≠ ⊥`).
  - `Papers.arxiv_2604_20109.biPlmaExact_eq_bandwidth`: checking `h 0 ≤ 0` before entering the
    bisection loop (`biPlmaExact`) unconditionally returns `G.bandwidth` for every finite simple graph
    `G : SimpleGraph (Fin n)` (including `G = ⊥` and `n = 0`).
