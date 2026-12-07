# LOSCAR-SGD (`arXiv:2605.20866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from *LOSCAR-SGD: Local SGD with Communication-Computation Overlap and Delay-Corrected Sparse Model Averaging* (`arXiv:2605.20866v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

## Source & Attribution

- **Title**: *LOSCAR-SGD: Local SGD with Communication-Computation Overlap and Delay-Corrected Sparse Model Averaging*
- **Author(s)**: Yassine Maziane, Ammar Mahran, Artavazd Maranjyan, Peter Richtárik
- **Copyright**: Copyright © 2026 Yassine Maziane, Ammar Mahran, Artavazd Maranjyan, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20866 (`arXiv:2605.20866v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers **100% of the compiled mathematical statements** (Sections 2–4 and Appendix A of `draft.tex`, `arXiv:2605.20866v1`) under standard Lean axioms:

- **Standing setup & algorithm (Sections 2–3)**: Integer clock grid (Assumption 2.1), heterogeneous pre-communication/overlap/total step counts ($N_i$, $Q_i$, $H_i$), active worker sets $A_t$, aggregate statistics ($\bar H$, $H_{\max}$, $S_N$, $S_Q$, $\Psi_H$), harmonic-mean round time identity $\tau_H = (M\tau+\zeta)/\bar H$, shared Rand-$K$ coordinate projections, overwrite and delay-corrected merge rules (Algorithm 1), and Assumptions 2.2–2.7 (lower boundedness, $L$-smoothness, independent samples and masks, unbiased stochastic gradients, bounded variance, and bounded second moment).
- **Auxiliary Appendix A analysis**: Exact average-iterate evolution (Lemma A.1), variance reduction across active workers (Lemma A.2), within-round local drift (Lemma A.3), expected disagreement recursion (Lemma A.4), accumulated disagreement under constant stepsizes (Corollary A.1), and explicit one-round descent (Lemma A.5).
- **Main convergence rate, special cases, and joint non-vacuity (Theorem 4.1)**: Full non-convex convergence bound (`main_convergence_rate`, `main_convergence_rate_of_const_init`), zero-overlap merge equivalence (`xRound_zero_overlap_merge_eq_overwrite`, `xRound_succ_zero_overlap`), reductions to Minibatch SGD (`minibatch_sgd_rate`) and homogeneous Local SGD (`homogeneous_local_sgd_rate`), and a concrete heterogeneous multi-worker witness (`exists_nontrivial_loscar_convergence_witness`) jointly inhabiting all hypotheses of Theorem 4.1 with $n=2$, $d=2$, $K=1$, $\tau_i = (1, 2)$, and $\zeta = 2$.
- **Discrepancy note & sharp repair for Corollary 4.1**: As written in `draft.tex:767, 773` (and `draft.tex:2203, 2210`), the literal statement omits an $\varepsilon$ factor in the stochastic variance denominator ($\Delta L \sigma^2 / (n \varepsilon \bar H)$ instead of $\Delta L \sigma^2 / (n \varepsilon^2 \bar H)$). We prove a concrete 1D pseudo-Huber + Rademacher counterexample (`literal_corollary_time_complexity_false`, `not_literal_corollary_time_complexity`, `not_literal_corollary_time_complexity_randomRound`) under all standing assumptions and standard Lean axioms, and formalize the sharp repaired complexity bounds with $\varepsilon^2$ (`repaired_round_complexity_rate`, `repaired_wall_clock_time_complexity`) over both deterministic round averages and the uniform random output index $\hat r \sim \mathrm{Unif}(\{0,\dots,R-1\})$. See [Formalization Notes](#formalization-notes) for full details.
- **Note on Lemma A.2**: `WithinRound.lean` makes explicit the conditional unbiasedness assumption (`IsUnbiasedGrad`, Assumption 2.5), which Section 2 (`draft.tex:415-420`) and the proof of Lemma A.2 (`draft.tex:1134`) invoke alongside Assumption 2.4 (independent samples) and Assumption 2.6 (bounded variance).
- **Out-of-scope empirical/narrative sections**: Section 5 and Appendix B (empirical LIBSVM `a9a`, CIFAR-10, and Tiny ImageNet experiments and plots Figures 1–15) and Section 6 (conclusion) contain empirical evaluations and narrative commentary rather than formal mathematical claims and are not formalized.

## Module Map

| File | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2605_20866.lean`](Papers/arxiv_2605_20866/) | Full paper entrypoint | Imports all 10 modules below |
| [`Timing.lean`](Papers/arxiv_2605_20866/Timing.lean) | Assumption 2.1, Eqs. (2)–(5) and (7)–(9) | `tauLcm`, `IsWorkerTiming`, `preCommSteps`, `overlapSteps`, `totalLocalSteps`, `activeWorkers`, `avgSteps`, `maxSteps`, `sumSqSteps`, `psiDrift`, `roundDuration`, `harmonicMeanTime`, `IsWorkerTiming.roundDuration_div_avgSteps_eq_harmonicMeanTime` |
| [`Defs.lean`](Papers/arxiv_2605_20866/Defs.lean) | Algorithm 1, Eq. (6), delay-corrected merge rule (Appendix A.1), Assumptions 2.2–2.7 | `sparsityFraction`, `complementFraction`, `maskProj`, `workerAvg`, `serverMessage`, `overwriteMerge`, `delayCorrectedMerge`, `IsRandKMaskSeq`, `integral_norm_sub_maskProj_add_sq`, `IsLowerBoundedBy`, `IsLSmooth`, `AreSamplesAndMasksIndep`, `IsUnbiasedGrad`, `HasBoundedVariance`, `HasBoundedSecondMoment` |
| [`Trajectory.lean`](Papers/arxiv_2605_20866/Trajectory.lean) | Algorithm 1, Section 2 ($\mathcal{F}_{r,t}$), Appendix A.1 | `localTraj`, `xRound`, `wLocal`, `yRound`, `zRound`, `xAvg`, `yAvg`, `zAvg`, `uDrift`, `vDrift`, `disagreementVec`, `disagreementX`–`disagreementV`, `epsNoise`, `avgNoise`, `avgTrueGrad`, `avgStochGrad`, `roundStochGrad`, `xRoundSigma`, `yzRoundSigma`, `xyzRoundSigma`, `filtrationRT` |
| [`StochasticProps.lean`](Papers/arxiv_2605_20866/StochasticProps.lean) | Measurability, independence, $L^2$ bounds, conditional expectation foundations | `measurable_*`, `indep_sample_filtrationRT`, `indep_mask_xyzRoundSigma`, `memLp_xRound`, `memLp_wLocal`, `memLp_gradient_xAvg`, `integrable_f_xAvg`, `condExp_epsNoise_filtrationRT_ae_eq_zero`, `condExp_avgNoise_filtrationRT_ae_eq_zero` |
| [`Counterexample.lean`](Papers/arxiv_2605_20866/Counterexample.lean) | Refutation of literal $\varepsilon$-denominator Corollary 4.1 (`draft.tex:767, 773, 2203, 2210`) | `ceTauWorker`, `ceF`, `ceP`, `ce_joint_nonvacuity`, `literal_corollary_time_complexity_false`, `not_literal_corollary_time_complexity` |
| [`WithinRound.lean`](Papers/arxiv_2605_20866/WithinRound.lean) | Lemmas A.1, A.2, and A.3 | `xAvg_succ_eq_zAvg`, `xAvg_succ_eq_xAvg_sub_smul_roundStochGrad`, `condExp_norm_sq_avgNoise_filtrationRT_le`, `sum_condExp_norm_sq_avgNoise_xRoundSigma_le`, `condExp_norm_sq_wLocal_sub_xRound_le`, `condExp_disagreementU_le`, `condExp_disagreementV_le`, `sum_condExp_norm_sq_wLocal_sub_xRound_le` |
| [`Disagreement.lean`](Papers/arxiv_2605_20866/Disagreement.lean) | Lemma A.4 & Corollary A.1 | `disagreementDecay`, `preCommCoeff`, `overlapCoeff`, `condExp_disagreementX_succ_le`, `integral_disagreementX_succ_le`, `integral_disagreementX_le_geometric`, `integral_disagreementX_le`, `sum_integral_disagreementX_le` |
| [`OneRoundDescent.lean`](Papers/arxiv_2605_20866/OneRoundDescent.lean) | Lemma A.5 | `condExp_f_xAvg_succ_le_init`, `condExp_inner_gradient_xAvg_roundStochGrad_ge`, `condExp_norm_sq_sum_avgTrueGrad_le`, `condExp_norm_sq_sum_avgNoise_le`, `condExp_norm_sq_roundStochGrad_le`, `condExp_f_xAvg_succ_le`, `integral_f_xAvg_succ_le` |
| [`Convergence.lean`](Papers/arxiv_2605_20866/Convergence.lean) | Zero-overlap equivalence, Theorem 4.1, Section 4 special cases | `xRound_zero_overlap_merge_eq_overwrite`, `xRound_succ_zero_overlap`, `main_convergence_rate`, `main_convergence_rate_of_const_init`, `minibatch_sgd_rate`, `homogeneous_local_sgd_rate`, `exists_nontrivial_loscar_convergence_witness` |
| [`TimeComplexity.lean`](Papers/arxiv_2605_20866/TimeComplexity.lean) | Repaired Corollary 4.1 & random-round refutation | `effectiveDriftX`, `repairedStepsize`, `randomRoundMeasure`, `integral_randomRoundMeasure`, `repaired_round_complexity_rate`, `repaired_wall_clock_time_complexity`, `not_literal_corollary_time_complexity_randomRound` |

## Shared Mathematical Foundations Used

The formalization builds directly on canonical shared types and theorems:
- `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) and `gradient` (`Mathlib.Analysis.Calculus.Gradient.Basic`, with `TauCeti.measurable_gradient` from `TauCeti.Analysis.Calculus.Gradient`).
- `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`) for $L$-smooth descent quadratic bounds.
- `Optimization.randKMeasure`, `Optimization.randKApply`, `Optimization.randKRatio`, and `Optimization.unscaled_randKApply_eq` (`PaperLib.Optimization.Compression.RandK`, `PaperLib.Optimization.Compression.Contractive`) for uniform Rand-$K$ coordinate sparsification.
- `MeasureTheory.condExp`, `ProbabilityTheory.iIndep`, `Measure.infinitePi`, `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`, `TauCeti.Probability.rademacherMeasure`, and `PMF.ofFintype` for the stochastic trajectory probability spaces, conditional expectations, counterexample construction, and random round sampling.

## Verification

Every declaration in `Papers.arxiv_2605_20866` builds cleanly under `warningAsError = true`, passes `runLinter`, and uses solely the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

```bash
lake build
lake exe axioms --module Papers.arxiv_2605_20866
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_20866
```

## Formalization Notes

All observations below are anchored to the compiled TeX source `draft.tex` (`arXiv:2605.20866v1`). All counterexample witnesses, refutations, and repaired results are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Variance-term $\varepsilon$ exponent in Corollary 4.1

- **Source location**: Corollary 4.1 (`draft.tex:762-776`), repeated in the appendix proof at `draft.tex:2203` and `draft.tex:2210` (`arXiv:2605.20866v1`).
- **Discrepancy**: In the stated round-complexity condition (`draft.tex:767`, `2203`), the stochastic variance term is written with $\varepsilon$ rather than $\varepsilon^2$ in the denominator:
  $$R \ge c_R \left( \frac{\Delta L \sigma^2}{n \varepsilon \bar H} + \frac{\Delta L G \sqrt{X}}{\varepsilon^{3/2} \bar H \sqrt{n \bar H}} + \frac{\Delta L H_{\max}}{\varepsilon \bar H} \right),$$
  and similarly the wall-clock time-complexity expression (`draft.tex:773`, `2210`) writes $\frac{\Delta L \sigma^2}{n \varepsilon} \cdot \tau_H$. In contrast, substituting the balanced stepsize $\hat\eta \le O(\varepsilon n / (L \sigma^2))$ from `draft.tex:2192, 2196` into $R \ge \Omega(\Delta / (\varepsilon \hat\eta \bar H))$ (`draft.tex:2200`) yields $\frac{\Delta L \sigma^2}{n \varepsilon^2 \bar H}$ for rounds and $\frac{\Delta L \sigma^2}{n \varepsilon^2} \cdot \tau_H$ for wall-clock time, which matches the Minibatch SGD reduction remark at `draft.tex:783` ($\mathcal{O}(\Delta L \sigma^2 \tau / (n \varepsilon^2))$).
- **Formalized counterexample**: Under all standing assumptions of Section 2 (Assumptions 2.1–2.7) and every constant $c_R > 0$, `Counterexample.lean` constructs a valid 1D pseudo-Huber objective $f(x) = \sqrt{1 + x^2}$ ($f^\star = 1$, $L = 1$, $x^0 = 1$) with independent Rademacher gradient noise ($\sigma = 1/2$, $G = 3/2$) and $n = d = K = M = 1, \zeta = 0$ (`Papers.arxiv_2605_20866.ce_joint_nonvacuity`), and proves that for small $\varepsilon > 0$ and $R = \max(1, \lceil C / \varepsilon \rceil)$ no stepsize $0 < \eta \le \frac{1}{8 L H_{\max}}$ achieves $\frac{1}{R} \sum_{r=0}^{R-1} \mathbb{E}[\|\nabla f(\bar x^r)\|^2] \le \varepsilon$:
  - `Papers.arxiv_2605_20866.literal_corollary_time_complexity_false`
  - `Papers.arxiv_2605_20866.not_literal_corollary_time_complexity`
  - `Papers.arxiv_2605_20866.not_literal_corollary_time_complexity_randomRound` (in `TimeComplexity.lean`, matching the uniform random round $\hat r \sim \mathrm{Unif}(\{0,\dots,R-1\})$ formulation)
- **Sharp repair formalized**: `TimeComplexity.lean` proves the corrected Corollary 4.1 bounds using $\varepsilon^2$ in the variance-term denominator, explicit stepsize `repairedStepsize`, and $c_R = 128$ (covering both the round-averaged gradient norm and the uniform random round $\hat r$ expectation under `randomRoundMeasure`, as well as the harmonic-mean wall-clock bound via `IsWorkerTiming.roundDuration_div_avgSteps_eq_harmonicMeanTime`):
  - `Papers.arxiv_2605_20866.repaired_round_complexity_rate`
  - `Papers.arxiv_2605_20866.repaired_wall_clock_time_complexity`

### 2. Conditional unbiasedness hypothesis in Lemma A.2

- **Source location**: Lemma A.2 (`draft.tex:1112-1127`, `arXiv:2605.20866v1`).
- **Formalization note**: The statement of Lemma A.2 (`draft.tex:1113`) lists only Assumption 2.4 (independent samples) and Assumption 2.6 (bounded variance), whereas its proof (`draft.tex:1134`) uses that the worker noise vectors are "conditionally mean zero" across active workers, as justified earlier in Section 2 (`draft.tex:415-420`) under Assumptions 2.4 and 2.5 (independent samples and unbiased stochastic gradients). In `WithinRound.lean`, the corresponding variance-reduction lemmas (`condExp_inner_epsNoise_filtrationRT_ae_eq_zero`, `condExp_norm_sq_avgNoise_filtrationRT_le`, `sum_condExp_norm_sq_avgNoise_xRoundSigma_le`) take `IsUnbiasedGrad` (Assumption 2.5) explicitly, matching the hypotheses of Theorem 4.1.
