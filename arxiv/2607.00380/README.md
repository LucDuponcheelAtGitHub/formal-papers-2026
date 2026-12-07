# Physics Informed Neural Networks for Nonlinear Delay Differential Equations (`arxiv-2607.00380`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Note 1: Example 1 Harmonic DDE Forcing vs. Exact Solution Coefficient Swap

1. **Exact Source Location**:
   `IFAC-WC2026_v2.tex` (`arXiv:2607.00380`), Section 3,
   Example 1 (`\label{ex:harmonic}`, `\eqref{DDE-1}`), lines 248–255:
   > \begin{equation} \label{DDE-1}
   > \begin{aligned}
   >     y'(t)&=y(t)+y(t-\tau)-3\cos(t)-5\sin(t), \\[1ex]
   > y(t)&=3\cos(t)-5\sin(t) \quad \text{for $t \in$ } [-\pi,0],
   > \end{aligned}
   > \end{equation}
   > with delay $\tau = \pi$ and time horizon $T = 20$. This DDE admits the exact solution
   > $y(t)=3 \cos t - 5\sin t$, $t\in [0,20]$.

2. **Mathematical Explanation**:
   For $y(t) = 3\cos t - 5\sin t$ and delay $\tau = \pi$, the delayed state is
   $y(t - \pi) = -3\cos t + 5\sin t$, so $y(t) + y(t - \pi) = 0$ identically. Substituting $y$ into
   the literal differential equation `\eqref{DDE-1}` yields
   $$y'(t) = -3\sin t - 5\cos t, \qquad
   y(t) + y(t - \pi) - 3\cos t - 5\sin t = -3\cos t - 5\sin t.$$
   Because the sine and cosine coefficients in the forcing term are swapped relative to $y'(t)$,
   the pointwise residual is
   $$y'(t) - \bigl(y(t) + y(t - \pi) - 3\cos t - 5\sin t\bigr) = 2\sin t - 2\cos t,$$
   which is nonzero on $(0, 20]$ (for instance, at $t = \pi / 2 \in (0, 20]$, the residual equals
   $2 \ne 0$, and at $t = 0$, $y'(0) = -5 \ne -3$). Solving the literal equation `\eqref{DDE-1}` on
   the first step $[0, \pi]$ (where $y(t - \pi) = -3\cos t + 5\sin t$ reduces the equation to
   $y'(t) = y(t) - 6\cos t$ with $y(0) = 3$) actually yields $y(t) = 3\cos t - 3\sin t$ on
   $[0, \pi]$, so $y(\pi / 2) = -3 \ne -5$.

3. **Compiling Lean Counterexample**:
   In `Papers/arxiv_2607_00380/HarmonicBenchmark.lean`:
   - `SegmentedTrialPINN.harmonicLiteral_claimed_residual_eq` proves the pointwise residual identity
     `deriv harmonicHistory t - harmonicLiteralField t (harmonicHistory t) (harmonicHistory (t - π)) = 2 * Real.sin t - 2 * Real.cos t`.
   - `SegmentedTrialPINN.harmonicLiteral_claimed_residual_at_half_pi` proves that
     `Real.pi / 2 ∈ Set.Ioc 0 20` has residual `2 ≠ 0`.
   - `SegmentedTrialPINN.not_isConstantDelaySolOn_harmonicLiteral_claimed` proves
     `¬ ODE.IsConstantDelaySolOn Real.pi 20 harmonicLiteralField harmonicHistory harmonicHistory`.
   - `SegmentedTrialPINN.isConstantDelaySolOn_harmonicLiteralStep1Sol` and
     `SegmentedTrialPINN.literalSol_half_pi_eq_neg_three` establish the exact step-1 solution
     $3\cos t - 3\sin t$ on $[-\pi, \pi]$ and prove every solution `u` of literal `\eqref{DDE-1}`
     satisfies `u (π / 2) = -3 ≠ -5 = harmonicHistory (π / 2)`.

4. **Sharp Amended Statements**:
   In `Papers/arxiv_2607_00380/HarmonicBenchmark.lean`, both minimal coefficient-swap repairs are
   proved with global uniqueness:
   - **Repair A (repaired forcing `-5\cos t - 3\sin t`)**:
     `SegmentedTrialPINN.isConstantDelaySolOn_harmonicRepaired` and
     `SegmentedTrialPINN.eqOn_harmonicHistory_of_isConstantDelaySolOn_repaired` prove that
     $y(t) = 3\cos t - 5\sin t$ is the unique solution on $[-\pi, 20]$ (and on $[-\pi, \infty)$) of
     $y'(t) = y(t) + y(t - \pi) - 5\cos t - 3\sin t$ with history $3\cos t - 5\sin t$.
   - **Repair B (repaired history/solution `5\cos t - 3\sin t`)**:
     `SegmentedTrialPINN.isConstantDelaySolOn_harmonicLiteral_alt` and
     `SegmentedTrialPINN.eqOn_harmonicAlt_of_isConstantDelaySolOn` prove that
     $y(t) = 5\cos t - 3\sin t$ is the unique solution on $[-\pi, 20]$ (and on $[-\pi, \infty)$) of
     the literal equation $y'(t) = y(t) + y(t - \pi) - 3\cos t - 5\sin t$ with history
     $5\cos t - 3\sin t$.

---

### Formalization Notes (Non-Formalization notes Clarifications)

- **Physics residual loss `\mathcal{L}_{dde}` in `\eqref{eq:lossfunc}` (Section 2, lines 205–220)**:
  The compiled text defines the pointwise residual $r_k(t, w)$ for $t \in C_k \subset C$, the
  history loss $\mathcal{L}_{hist}(w)$, and the interface continuity loss $\mathcal{L}_{bc}(w)$,
  and writes $\mathcal{L}(w) = \lambda_{dde}\mathcal{L}_{dde}(w) + \lambda_{hist}\mathcal{L}_{hist}(w)
  + \lambda_{bc}\mathcal{L}_{bc}(w)$ without displaying the mean-squared average formula for
  $\mathcal{L}_{dde}(w)$ explicitly. In `Segmentation.lean`, this is formalized using standard
  mean-squared collocation losses (`ddeCollocationLoss` and `segmentedDDECollocationLoss`), which
  are proved identical whenever all segment collocation sets have equal cardinality
  (`segmentedDDECollocationLoss_eq_ddeCollocationLoss_of_card_eq`).
- **Numerical tables (Section 3, Tables 1–3)**:
  Reported experimental RMSE, MAE, and training-time entries reflect TensorFlow numerical runs; in
  particular, the MAE entries satisfy `MAE ≤ RMSE` on every row.

## Source & Attribution

- **Title**: *Physics Informed Neural Networks for Nonlinear Delay Differential Equations*
- **Authors**: Stone Yao, Vipin Kumar, Roberto Guglielmi
- **Copyright**: Copyright © 2026 Stone Yao, Vipin Kumar, Roberto Guglielmi (retained under the
  source license).
- **Source**: [arXiv:2607.00380v1](https://arxiv.org/abs/2607.00380)
  (`IFAC-WC2026_v2.tex`, `arXiv math.NA`, 2026-07-01).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is and
  without warranties of any kind, as set forth in Section 5 of CC BY 4.0
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint (translating and formalizing its
  mathematical definitions, formulations, and analytical properties into Lean 4). No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Overview

This formalization is verified in Lean 4 (`v4.36.0`, `module` system) in **Lean with standard
axioms** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`s, zero custom axioms) under the
root umbrella `Papers/arxiv_2607_00380.lean` (`Papers.arxiv_2607_00380`).

It formalizes all mathematical constructions and analytical claims from the compiled text of Sections
2 and 3 of `IFAC-WC2026_v2.tex`:
- **General constant-delay DDE theory** (`PaperLib.Analysis.ODE.ConstantDelay`): reusable
  method-of-steps existence, interior-knot $C^1$ gluing, and uniqueness theory on real Banach spaces
  under the step-Lipschitz condition `ODE.IsStepLipschitzOn` (covering both globally Lipschitz
  systems and bilinear delayed-logistic nonlinearities).
- **Trial-solution formulation, normalized `tanh` MLP, and differentiable history switch**
  (`TrialSolution.lean`): exact history enforcement of $\hat{u}(t) = h(t) + \phi(t) N(t)$ for
  $\phi(t) = \max(0, t) / T$, target representability, $C^\infty$ smoothness and parameter counts of
  normalized `Real.tanh` MLPs (`[1, 10, 10, 10, 10, 1]` = `361` parameters), continuity of the
  history switch, and stopped-gradient Fréchet-derivative decoupling when segment width is strictly
  below $\tau$ (or at most $\tau$ on $[t_{k-1}, t_k)$).
- **Domain segmentation, non-uniform collocation, loss optimality, and discrete metrics**
  (`Segmentation.lean`): `TimePartition T K`, assembled predictors, the continuity equivalence
  `continuousOn_assembledPredictor_iff_bcLoss_eq_zero`, bijection/concavity/measure-theoretic
  rightward-bias proofs for $u \mapsto 1 - (1 - u)^p$ ($p > 1$, expectation $p/(p+1) > 1/2$),
  $K = 1$ reduction to standard PINN loss, exact-solution `IsMinOn` global optimality of the total
  loss, and `MAE ≤ RMSE` plus multi-output RMSE decompositions.
- **Section 3 DDE benchmarks** (`HarmonicBenchmark.lean`, `LogisticBenchmark.lean`,
  `CoupledBenchmark.lean`): full well-posedness, exact closed-form/qualitative analysis (logistic
  first-step transient $5 e^{-4t}$, global positivity, turnaround at $2 + \frac{1}{4}\ln 5$;
  coupled-system Halanay exponential contraction since $\max(0.6, 0.5) < \min(0.8, 0.9)$),
  architecture capacity hierarchies, and zero-loss optimality for Examples 1–3, together with the
  disproof and repairs of Example 1's harmonic forcing coefficient swap.

**Computational boundary**: Empirical TensorFlow/Adam training loops, MATLAB `dde23` numerical
integrations, and observed training times or table RMSE/MAE numbers in Tables 1–3 are empirical
numerical experiments and are not claimed as formal theorems. Commented-out LaTeX draft tables
(commented lines 289–306, 353–372, and 434–452 of `IFAC-WC2026_v2.tex`) are excluded.

## Source-to-Lean Correspondence

| Compiled source section / label | Lean module & key declarations |
|:--- |:--- |
| Sec. 2, Problem Setup (`\label{eq:generalDDE}`, lines 99–106) | `PaperLib.Analysis.ODE.ConstantDelay`: `ODE.IsConstantDelaySolOn`, `ODE.IsGlobalConstantDelaySol`, `ODE.IsStepLipschitzOn`, `ODE.constantDelaySol`, `ODE.existsUnique_isConstantDelaySolOn`, `ODE.existsUnique_isGlobalConstantDelaySol` |
| Sec. 2, Trial Solution (`\label{eq:trial-sol}`, lines 108–116) | `TrialSolution.lean`: `trialActivation`, `trialSolution`, `trialSolution_eq_history_of_nonpos`, `hasDerivAt_trialSolution_of_pos`, `trialSolution_norm_sub_le`, `exists_networkTarget_of_trialSolution_eq` |
| Sec. 2, Neural Approximator (`\label{fig:figure3}`, lines 180–188) | `TrialSolution.lean`: `timeNormalize`, `IsMLPArchitecture`, `IsMLPArchitecture.paramCount_eq`, `mkBaselineMLP`, `evalNormalizedMLP`, `contDiff_evalNormalizedMLP`, `mlpTrialSolution` |
| Sec. 2, Differentiable History Switch (`\label{fig:figure1}`, lines 190–203) | `TrialSolution.lean`: `historySwitch`, `historySwitch_trialSolution`, `continuousOn_historySwitch`, `stoppedDelayValue`, `segmentDelay_gradient_decoupling` |
| Sec. 2, Domain Segmentation (`\label{fig:Fig2}`, lines 121–167) | `Segmentation.lean`: `TimePartition`, `trivialPartition`, `uniformPartition`, `segWidth_benchmark_partitions`, `assembledPredictor`, `bcLoss`, `continuousOn_assembledPredictor_iff_bcLoss_eq_zero` |
| Sec. 2, Collocation Strategies (`\label{eq:non-unifSam}`, lines 168–178) | `Segmentation.lean`: `nonUnifMap`, `nonUnifInverse`, `bijOn_nonUnifMap`, `lt_nonUnifMap_of_mem_Ioo`, `strictConcaveOn_nonUnifMap`, `volume_restrict_Icc_preimage_nonUnifMap_Ici_gt`, `integral_nonUnifMap_Icc_gt_half` |
| Sec. 2, Physics Loss Functions (`\label{eq:lossfunc}`, lines 204–222) | `Segmentation.lean`: `ddeDerivOperator`, `ddeCollocationLoss`, `segmentedDDECollocationLoss`, `historyCollocationLoss`, `historyCollocationLoss_trialSolution_eq_zero`, `totalDDEPINNLoss`, `totalDDEPINNLoss_K_one`, `isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn` |
| Sec. 2, Evaluation (`MAE`, `RMSE`, lines 229–238) | `Segmentation.lean`: `ddeMAE`, `ddeRMSE`, `ddeMultiRMSE`, `ddeMAE_le_ddeRMSE`, `ddeMultiRMSE_sq_eq_mean_sq` |
| Sec. 3, Example 1 (`\label{ex:harmonic}`, lines 247–288) | `HarmonicBenchmark.lean`: `harmonicLiteralField`, `existsUnique_harmonicLiteralSol`, `not_isConstantDelaySolOn_harmonicLiteral_claimed`, `harmonicLiteralStep1Sol`, `harmonicRepairedField`, `harmonicAltSolution`, `harmonicPartition`, `harmonicBaselineMLP`, `totalDDEPINNLoss_harmonicRepaired_eq_zero`, `isMinOn_totalDDEPINNLoss_harmonicRepaired` |
| Sec. 3, Example 2 (`\label{ex:logistic}`, lines 311–383) | `LogisticBenchmark.lean`: `logisticField`, `logisticSol`, `existsUnique_isConstantDelaySolOn_logistic`, `logisticSol_five_eq_exp_on_firstStep`, `logisticSol_pos`, `deriv_logisticSol_two_five_pos_on_turnaround`, `logisticSol_le_mul_exp`, `logisticPartition`, `logisticPartition_delay_decoupling`, `logistic_baseline_capacity_hierarchy`, `totalDDEPINNLoss_logistic_eq_zero`, `isMinOn_totalDDEPINNLoss_logistic` |
| Sec. 3, Example 3 (`\label{ex:coupled}`, lines 386–433) | `CoupledBenchmark.lean`: `coupledField`, `coupledPaperField`, `coupledPaperHistory`, `coupledPaperSol`, `existsUnique_coupledSol`, `halanay_contraction_coupledField`, `coupledPaperHalanayRate_bounds`, `halanay_contraction_coupledPaperField`, `coupledPartition`, `coupledPartition_delay_decoupling`, `coupledDualMLP`, `totalDDEPINNLoss_coupled_eq_zero`, `isMinOn_totalDDEPINNLoss_coupled`, `ddeMultiRMSE_coupled_sq_eq_mean_sq` |

## Module Breakdown

| File | Mathematical scope | Lines |
|:--- |:--- | ---: |
| `PaperLib/Analysis/ODE/ConstantDelay.lean` | Reusable Banach-space method-of-steps well-posedness and knot gluing | 1,210 |
| `Papers/arxiv_2607_00380/TrialSolution.lean` | Trial wrapper, normalized `tanh` MLP, history switch, gradient decoupling | 1,312 |
| `Papers/arxiv_2607_00380/Segmentation.lean` | Domain partitions, `bcLoss`, non-uniform map bias, total PINN loss, metrics | 1,192 |
| `Papers/arxiv_2607_00380/HarmonicBenchmark.lean` | Example 1 well-posedness, formalization note counterexample, step-1 solution, repairs | 749 |
| `Papers/arxiv_2607_00380/LogisticBenchmark.lean` | Example 2 well-posedness (`τ = 1, 2, 4`), transient, positivity, turnaround | 978 |
| `Papers/arxiv_2607_00380/CoupledBenchmark.lean` | Example 3 well-posedness on `EuclideanSpace ℝ (Fin 2)`, Halanay contraction | 999 |
| `Papers/arxiv_2607_00380.lean` | Root umbrella re-exporting all paper modules | 173 |
