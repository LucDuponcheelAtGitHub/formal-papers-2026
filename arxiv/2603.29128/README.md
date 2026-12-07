# Formalization of `arxiv-2603.29128` (`arXiv:2603.29128v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Adaptive Delayed-Update Cyclic Algorithm (`ADUCA`) for generalized
Minty variational inequalities, covering the complete theoretical framework of Sections 1–5,
Appendix A, and the convex elastic-net Support Vector Machine saddle-point formulation in
Section 6.1, together with repaired sharp bounds and genuine-carrier counterexamples for four
statement discrepancies (and one intermediate proof misprint) identified in the preprint.

## Source & Attribution

- **Title**: *Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities*
- **Author(s)**: Yi Wei, Xufeng Cai, Jelena Diakonikolas
- **Copyright**: Copyright © 2026 Yi Wei, Xufeng Cai, Jelena Diakonikolas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29128 (`arXiv:2603.29128v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Verification status**: Every formalized declaration is verified in
  `namespace Papers.arxiv_2603_29128` with zero `sorry`s and relies strictly on standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: All theorems are stated on canonical `Mathlib`, `TauCeti`, and
  `PaperLib` carriers:
  - Block-partitioned Euclidean space `EuclideanSpace ℝ (Σ i : Fin m, Fin (d i))` and its
    block factors `EuclideanSpace ℝ (Fin (d i))`;
  - Positive diagonal matrices `Matrix.PosDef`, positive semidefinite matrices `Matrix.PosSemidef`,
    and `Matrix.diagonal` (`Mathlib.Analysis.Matrix.PosDef`);
  - Mahalanobis weighted norms, distances, and compact closed balls `Matrix.weightedNorm`,
    `Matrix.weightedDist`, `Matrix.weightedClosedBall`, and
    `Matrix.isCompact_weightedClosedBall_of_posDef` (`PaperLib.Analysis.Matrix.WeightedNorm`);
  - Extended-real subdifferentials, properness, and variable-metric proximal maps
    `TauCeti.IsProper`, `TauCeti.variableMetricProxObj`, `TauCeti.variableMetricProxSet`, and
    `TauCeti.variableMetricProx` (`PaperLib.Optimization.FirstOrder.VariableMetricProx`);
  - Monotone operators `GameTheory.IsMonotoneOperatorOn`
    (`PaperLib.Optimization.GameTheory.VariationalInequality`).
- **Source discrepancies & repairs**: Four statement discrepancies (plus one intermediate proof
  misprint) in `arXiv:2603.29128v1` are logged in [Formalization Notes](#formalization-notes) and
  the four false literal statements are refuted via standard-Lean-axioms counterexamples in
  [`Counterexamples.lean`](Papers/arxiv_2603_29128/Counterexamples.lean). Sharp repaired versions of
  Theorem 4.4, the restricted strong monotonicity convergence result, Lemma 5.1, Claim 5.2, and
  Theorem 5.3 — along with all downstream results — are formally proved in full.
- **Empirical / numerical material**: Section 6 (`main.tex:1351-1446`, Figures 2 and 3, together
  with Figure 1 in Section 3.2) reports empirical benchmarks on the LibSVM datasets `a9a`,
  `gisette`, and `SUSY` comparing `ADUCA` against `PCCM`, `CODER`, `CODER-LineSearch`, and
  `GRAAL`, together with an ablation study over $\mu$. While the empirical curves and solver
  executables are non-formalized experimental plots, the underlying Section 6.1 elastic-net SVM
  saddle-point problem `(SVM)`, its diagonal row/column rescaling $\boldsymbol{\Lambda}$
  `(6.1)`–`(6.2)`, its equivalence to a GMVI instance, joint verification of all standing
  assumptions (Assumptions 2.1–2.3) on non-degenerate binary data, and the Section 6.2 attenuation
  bounds (`aducaOmega_mem_Ioo_of_pos`) and parameter regimes (`validHyperparams_ablation_regimes`)
  are completely formalized in [`SaddlePointSVM.lean`](Papers/arxiv_2603_29128/SaddlePointSVM.lean).

---

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_29128/Defs.lean) | Sections 1–2 (Assumptions 2.1–2.3, Facts 2.4–2.5, `(2.2)`) | `TotalVec`, `concatDiag`, `truncateFirstBlocks`, `IsGMVISolution`, `gmviGap`, `MonotoneSolvableVI`, `BlockStronglyConvexReg`, `LocalBlockLipschitzOp`, `meritFunc`, `ergodicAvg` |
| [`ProximalGap.lean`](Papers/arxiv_2603_29128/ProximalGap.lean) | Section 2 (Facts 2.6–2.7) | `proxLinearStep`, `proxLinearStep_concatDiag_three_point`, `proxLinearStep_concatDiag_eq_blockReassemble`, `gmviGap_nonneg_of_isGMVISolution`, `gmviGap_ergodicAvg_le_merit` |
| [`DelayedCyclicOp.lean`](Papers/arxiv_2603_29128/DelayedCyclicOp.lean) | Section 3 (Algorithm 1, `(3.1)`–`(3.6)`, `(2.3)`) | `ValidHyperparams`, `aducaOmega`, `aducaTheta`, `aducaPhi`, `aducaCoeffC`, `delayedCyclicOp`, `localLipL`, `localLipHatL`, `aducaU`, `aducaV`, `aducaFtilde`, `aducaFbar` |
| [`AdaptiveStepSize.lean`](Papers/arxiv_2603_29128/AdaptiveStepSize.lean) | Section 3.2, Appendix A (Lemma 3.1, `(3.7)`–`(3.10)`, `(5.1)`) | `CompleteStepSizeCond`, `SimpleKnownMuStepCond`, `SimpleUnknownMuStepCond`, `completeStepSizeCond_of_simpleKnownMu`, `completeStepSizeCond_of_simpleUnknownMu`, `aducaFullySpecStepRule`, `aducaGlobalStepRule`, `aducaOnlineA`, `aducaOnlineU`, `aducaOnlineV` |
| [`BacktrackingInit.lean`](Papers/arxiv_2603_29128/BacktrackingInit.lean) | Section 5.1, Claim 5.2 (Algorithm 2, Lemma 5.1, Claim 5.2) | `GlobalDualLipschitz`, `aducaStepInf`, `backtrackOutputStep`, `backtrackHalvingCount`, `backtrackRepeatIters`, `lemma_robust_initialization`, `claim_am_gm` |
| [`GlobalComplexity.lean`](Papers/arxiv_2603_29128/GlobalComplexity.lean) | Section 5.2 (Theorem 5.3, `(5.4)`–`(5.5)`, `(5.7)`–`(5.8)`) | `sInf_div_two_lt_a_one`, `excursion_growth_branch`, `excursion_anchor_lt`, `aducaWarmupSteps`, `a0_add_sum_theta_a_ge`, `sum_theta_a_ge_of_warmup`, `goodIters`, `inv_aducaTheta_le_pow_goodIters`, `exists_excursion_of_goodIters_lt`, `global_complexity_from_bounds` |
| [`ErrorBounds.lean`](Papers/arxiv_2603_29128/ErrorBounds.lean) | Section 4 (`(4.1)`, Lemmas 4.1–4.2) | `meritPart1`, `meritPart2`, `meritFunc_eq_add_parts`, `aducaU_eq_proxLinearStep_concatDiag`, `lemma_op_correction`, `lemma_update_merit_error` |
| [`LyapunovError.lean`](Papers/arxiv_2603_29128/LyapunovError.lean) | Section 4 (`(4.11)`, Lemma 4.3) | `aducaUAt`, `aducaFtildeAt`, `aducaFbarAt`, `aducaError`, `lemma_error_k` |
| [`Convergence.lean`](Papers/arxiv_2603_29128/Convergence.lean) | Section 4 (Theorem 4.4, `(4.18)`–`(4.19)`) | `first_step_dist_sq_le`, `aducaGapConst`, `aducaDistConst`, `sum_theta_merit_le`, `theorem_bound_gap`, `theorem_bound_gap_online` |
| [`TrajectoryBounds.lean`](Papers/arxiv_2603_29128/TrajectoryBounds.lean) | Section 3.2 footnote 2, Section 4 | `aduca_iterates_mem_compact_ball` |
| [`RestrictedStrongMonotonicity.lean`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean) | Section 4 (`main.tex:1140-1145`) | `IsRestrictedStronglyMonotone`, `gmviGap_add_sq_le_meritFunc_of_restrictedStrongMonotone`, `shiftedOp`, `shiftedBlockReg`, `isGMVISolution_shiftedOp_iff`, `shifted_aduca_dist_contraction` |
| [`GlobalConvergence.lean`](Papers/arxiv_2603_29128/GlobalConvergence.lean) | Sections 4 & 5 (Theorem 5.3) | `aducaUniformGapConst`, `aducaMonotoneIterBound_le`, `aducaDistGoodBound_le`, `aducaExcursionGapBound_le`, `theorem_global_convergence`, `theorem_global_convergence_of_isBounded`, `theorem_global_convergence_backtrack`, `globalDualLipschitz_shiftedOp`, `theorem_global_convergence_restricted_strong_monotone` |
| [`SaddlePointSVM.lean`](Papers/arxiv_2603_29128/SaddlePointSVM.lean) | Sections 6.1–6.2 (`(SVM)`, `Eq. (6.1)`–`(6.2)`) | `svmOperator`, `svmBlockReg`, `svmDiagWeights`, `isGMVISolution_svm_iff_isSVMSaddlePoint`, `localBlockLipschitzOp_svmOperator`, `svm_joint_standing_assumptions_nonvacuous`, `validHyperparams_ablation_regimes` |
| [`Counterexamples.lean`](Papers/arxiv_2603_29128/Counterexamples.lean) | Genuine-carrier counterexamples | `counterexample_theorem_bound_gap`, `counterexample_shifted_gmvi_iterate_invariance`, `counterexample_lemma_robust_init_repeat_count`, `counterexample_global_convergence_initial_excursion` |
| [Formalization Notes](#formalization-notes) | Compiled TeX vs. formalization audit | Statement discrepancies, counterexample references, and sharp repairs |

## Formalization Notes

All notes below compare the Lean 4 formalization directly against the compiled TeX source
`main.tex` (`arXiv:2603.29128v1`). Every discrepancy identified
is repairable while preserving the paper's core algorithmic results and asymptotic complexity
rates. For each literal statement discrepancy, this formalization proves both a sharp repaired
theorem (together with all downstream consequences) and a standalone genuine-carrier
counterexample on canonical Euclidean carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2603_29128/Counterexamples.lean`](Papers/arxiv_2603_29128/Counterexamples.lean).

---

### 1. Initial boundary constants in Theorem 4.4 (`main.tex:1084-1091, 1098, 1117, 1122`)

- **Compiled source statement**: Theorem 4.4 (`main.tex:1088-1090`) states that for $K \ge 1$ and
  $\mathbf{u} \in \mathrm{dom}(g)$,
  $$A_K \mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}) + \frac{\theta_K}{4(1 - \beta)}
    \|\mathbf{u} - \mathbf{v}_{K+1}\|_{\boldsymbol{\Lambda}}^2
  < (1 + \mu / L_1)\|\mathbf{u} - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 +
    (\eta^2 \beta^2 + 1 + \mu / L_1)\|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2.$$
  In the proof (`main.tex:1098, 1112`), telescoping starts at $k = 1$ with
  $-\frac{1}{2} c_0 \|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$ omitted from the
  error sum at $k = 1$, and at `main.tex:1117` the expansion of $\frac{1 + \mu a_0}{2(1-\beta)}
  \|\mathbf{u} - \mathbf{v}_1\|_{\boldsymbol{\Lambda}}^2$ writes $(1 + \mu/L_1)
  \|\mathbf{u} - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 + \frac{1 + \mu/L_1}{2}
  \|\mathbf{u}_1 - \mathbf{v}_0\|_{\boldsymbol{\Lambda}}^2$ without the $\beta$-dependent factor.
- **Discrepancy**:
  1. Using Fact 2.5 (`main.tex:716-721`) on
     $\mathbf{u} - \mathbf{v}_1 = \beta\bigl(\frac{1}{\beta}(\mathbf{u} - \mathbf{u}_0)\bigr) +
     (1 - \beta)(\mathbf{u}_0 - \mathbf{u}_1)$ gives
     $$\frac{1 + \mu a_0}{2(1 - \beta)}\|\mathbf{u} - \mathbf{v}_1\|_{\boldsymbol{\Lambda}}^2
       \le \frac{1 + \mu a_0}{2\beta(1 - \beta)}\|\mathbf{u} - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2
         + \frac{1 + \mu a_0}{2}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2,$$
     where $\frac{1}{2\beta(1 - \beta)} > 1$ for every $\beta \in (\frac{\sqrt{5}-1}{2}, 1)$
     (for the paper's default $\beta = 4/5$, $\frac{1}{2\beta(1-\beta)} = \frac{25}{8} = 3.125$).
  2. In Lemma 4.3 (`main.tex:1003-1007`), the $k = 1$ positive term
     $\frac{c_0}{8}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$, the $k = 2$ term
     $\frac{c_0}{4}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$, and the $k = 3$ term
     $\frac{c_0}{8}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$ sum to
     $\frac{c_0}{2}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 =
     \frac{1 + \beta \mu a_0}{2\beta}\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$,
     adding $\frac{1 + \beta \mu a_0}{\beta}\|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$
     to the right-hand side after applying $\|\mathbf{u}_1 - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2
     \le 2\|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2$.
- **Counterexample**: [`Papers.arxiv_2603_29128.counterexample_theorem_bound_gap`](Papers/arxiv_2603_29128/Counterexamples.lean)
  verifies all standing, initialization (`BacktrackStopCond` and $a_0 \le 1/(\sqrt{2} L_1)$), and
  step-size hypotheses on the canonical two-block skew-symmetric saddle-point operator
  $\mathbf{F}(x, y) = (y, -x)$ on $\mathbb{R} \oplus \mathbb{R}$ with $\boldsymbol{\Lambda} =
  \mathbf{I}_2$, $g \equiv 0$ ($\mu = 0$), default parameters $(\beta, \gamma, \rho) =
  (4/5, 1/5, 6/5)$, and $\mathbf{u}_0 = (1, 0)$, and proves that at $K = 1$ and $\mathbf{u} =
  (20, 0)$ the inequality printed at `main.tex:1089` fails strictly for every GMVI solution
  $\mathbf{u}^*$.
- **Repair formalized**: [`aducaGapConst`](Papers/arxiv_2603_29128/Convergence.lean), [`aducaDistConst`](Papers/arxiv_2603_29128/Convergence.lean),
  [`sum_theta_merit_le`](Papers/arxiv_2603_29128/Convergence.lean), [`theorem_bound_gap`](Papers/arxiv_2603_29128/Convergence.lean), and
  [`theorem_bound_gap_online`](Papers/arxiv_2603_29128/Convergence.lean) prove the sharp bound with leading factors
  $\frac{1 + \mu a_0}{2\beta(1 - \beta)}$ and
  $\eta^2 \beta^2 + 1 + \mu a_0 + \frac{1 + \beta \mu a_0}{\beta}$ (which retain the same
  $\mathcal{O}\bigl((\|\mathbf{u} - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2 +
  \|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}^2) / A_K\bigr)$ rate for fixed $\beta$).

---

### 2. Shifted GMVI iterate non-invariance under restricted strong monotonicity (`main.tex:1140-1145`)

- **Compiled source statement**: In Section 4 (*"Further implications under relaxed conditions"*,
  `main.tex:1145`), the text states that if `ADUCA` is applied to the shifted GMVI
  $\widehat{\mathbf{F}}(\mathbf{u}) = \mathbf{F}(\mathbf{u}) - \mu \boldsymbol{\Lambda}(\mathbf{u}
  - \mathbf{u}^*)$ and $\widehat{g}(\mathbf{u}) = g(\mathbf{u}) + \mu\|\mathbf{u} -
  \mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2$, *"it exhibits the exact same iterates as when
  applied to the original problem (determined by $\mathbf{F}, g$)."*
- **Discrepancy**: `ADUCA` evaluates $\mathbf{F}$ explicitly in the gradient step while placing
  $g$ inside the implicit proximal step `proxLinearStep`. Moving a linear/quadratic term between
  $\mathbf{F}$ and $g$ strictly changes the proximal subproblem at $k = 1$ (already on the
  one-block strongly monotone identity $\mathbf{F}(\mathbf{u}) = \mathbf{u}$, $g \equiv 0$,
  $\mu = 1$, $\mathbf{u}^* = \mathbf{0}$, $\mathbf{u}_0 = 1$: the original step gives
  $\mathbf{u}_1 = 1 - a_0$, whereas the shifted step gives $(1 + 2a_0)^{-1}$, or $(1 + a_0)^{-1}$
  for the $\frac{\mu}{2}\|\mathbf{u} - \mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2$ shift).
- **Counterexample**: [`Papers.arxiv_2603_29128.counterexample_shifted_gmvi_iterate_invariance`](Papers/arxiv_2603_29128/Counterexamples.lean)
  establishes strict distinctness of the $k = 1$ iterates for both online `ADUCA` and arbitrary
  positive step-size sequences (for both the $\mu$ and $\frac{\mu}{2}$ variants).
- **Repair formalized**: [`Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean)
  and [`theorem_global_convergence_restricted_strong_monotone`](Papers/arxiv_2603_29128/GlobalConvergence.lean) verify the
  paper's underlying mathematical conclusion directly without invoking iterate invariance:
  - [`gmviGap_add_sq_le_meritFunc_of_restrictedStrongMonotone`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean)
    proves the strengthened merit bound $\mathrm{Gap}(\mathbf{u}_k; \mathbf{u}^*) +
    \mu\|\mathbf{u}_k - \mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2 \le h_k(\mathbf{u}^*)/a_k$;
  - [`blockStronglyConvexReg_shiftedBlockReg`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean),
    [`isGMVISolution_shiftedOp_iff`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean), and
    [`globalDualLipschitz_shiftedOp`](Papers/arxiv_2603_29128/GlobalConvergence.lean) show $(\widehat{\mathbf{F}},
    \widehat{g})$ is $(2\mu)$-strongly convex, preserves GMVI solutions, and transfers global
    dual Lipschitz constants to $(L + \mu, \widehat{L} + \mu)$; and
  - running online `ADUCA` directly on $(\widehat{\mathbf{F}}, \widehat{g})$ yields both
    [`shifted_aduca_dist_contraction`](Papers/arxiv_2603_29128/RestrictedStrongMonotonicity.lean) and the near-linear
    gap + distance guarantee
    [`theorem_global_convergence_restricted_strong_monotone`](Papers/arxiv_2603_29128/GlobalConvergence.lean).

---

### 3. Repeat-loop count in Algorithm 2 and Lemma 5.1 (`main.tex:1176, 1206-1211, 1240`)

- **Compiled source statement**: Algorithm 2 line 4 (`main.tex:1176`) prints $a_1 g(\mathbf{u})$
  in the pre-loop trial step where $a_0 = 1$ is active (`main.tex:1175, 1183`). Lemma 5.1
  (`main.tex:1206-1211`) states that if $N_{\mathrm{bt}}$ denotes *"the number of iterations of
  the repeat loop"*, then $N_{\mathrm{bt}} \le \lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil$.
- **Discrepancy**: Because the `REPEAT ... UNTIL` loop (`main.tex:1181-1186`) executes its body at
  least once before testing the exit condition with $i = 0$ on the first pass (`a_0 =
  a_start * 2^{-0}`), the number of **halving updates** $t$ satisfies
  $t \le \lceil \log_2(s_{\mathrm{pr}} / s_\infty) \rceil$, whereas the number of **repeat-loop
  body executions** is $N_{\mathrm{bt}} = t + 1 \le \lceil \log_2(s_{\mathrm{pr}} / s_\infty)
  \rceil + 1$. When $s_{\mathrm{pr}} = s_\infty$, $\lceil \log_2(s_{\mathrm{pr}} / s_\infty)
  \rceil = 0$ while $N_{\mathrm{bt}} = 1$.
- **Counterexample**: [`Papers.arxiv_2603_29128.counterexample_lemma_robust_init_repeat_count`](Papers/arxiv_2603_29128/Counterexamples.lean)
  exhibits the one-block $1$-Lipschitz instance $\mathbf{F} = \mathrm{id}$, $g \equiv 0$, $L =
  \widehat{L} = 1$, $\mathbf{u}_0 = 1$, where $L_{\mathrm{pr}} = \widehat{L}_{\mathrm{pr}} = 1$,
  $s_{\mathrm{pr}} = s_\infty$, `backtrackHalvingCount = 0`, and `backtrackRepeatIters = 1 > 0`.
- **Repair formalized**: [`lemma_robust_initialization`](Papers/arxiv_2603_29128/BacktrackingInit.lean) and
  [`lemma_robust_initialization_of_globalDualLipschitz`](Papers/arxiv_2603_29128/BacktrackingInit.lean) prove both
  `backtrackHalvingCount ≤ ⌈log_2(s_pr / s_∞)⌉₊` and `backtrackRepeatIters ≤ ⌈log_2(s_pr /
  s_∞)⌉ + 1` (with pre-loop trial step `backtrackTrialU1` using $a_0 = 1$ at `main.tex:1176`).

---

### 4. Clerical proof typo in Claim 5.2 (`main.tex:1264, 1267`)

- **Compiled source statement**: Claim 5.2 (`main.tex:1264`) correctly asserts
  $a_k + a_{k-2} \ge 2 s_k / \sqrt{\rho_0}$, while the intermediate line in its proof
  (`main.tex:1267`) prints $\sqrt{a_k a_{k-2}} \ge s_k \sqrt{\rho_0}$ instead of
  $s_k / \sqrt{\rho_0}$ (since $a_k \le \rho_0 a_{k-1}$ gives $a_{k-1}/a_k \ge 1/\rho_0$).
- **Repair formalized**: [`claim_am_gm`](Papers/arxiv_2603_29128/BacktrackingInit.lean) proves the exact stated bound
  `2 * sk / Real.sqrt ρ₀ ≤ ak + ak2` without reproducing the intermediate misprint.

---

### 5. Initial $k = 2$ excursion anchor in Theorem 5.3 (`main.tex:1282-1283, 1331, 1344-1347`)

- **Compiled source statement**: In the proof of Theorem 5.3 (`main.tex:1282`), the text writes
  $a_1 \ge a_0 \ge s_\infty / 2$, and in `(5.8)` (`main.tex:1344-1347`) it claims
  that whenever $|I_1| < \frac{2 + \mu s_\infty}{(1 - \rho\beta)\mu(s_\infty / 2)}
  \ln\bigl(\frac{\|\mathbf{u}^* - \mathbf{u}_0\|_{\boldsymbol{\Lambda}}}{\epsilon}\bigr)$, there
  is a contiguous bad excursion $J$ with $|J| \ge \lfloor K / (|I_1| + 1) \rfloor$ and an index
  $j \in \{1, \dots, K\}$ such that
  $$A_K \ge \frac{s_\infty}{2}\rho_0^{2|J|} \ge \frac{s_\infty}{2}
    \rho_0^{2\lfloor K / (|I_1| + 1) \rfloor}.$$
- **Discrepancy**:
  1. At `main.tex:1282`, rule `(5.1)` together with $a_0 > s_\infty / 2$ guarantees $a_1 >
     s_\infty / 2$ ([`sInf_div_two_lt_a_one`](Papers/arxiv_2603_29128/GlobalComplexity.lean)), though not necessarily
     $a_1 \ge a_0$ when $a_0$ is large.
  2. When a bad excursion $J_k = \{k, \dots, k + t - 1\}$ begins at $k = 2$ (which happens when
     backtracking terminates at a large $a_0 > (s_\infty / 2)\rho_0^2$ and $a_2 < s_\infty / 2$),
     the excursion anchor is $a_{k-2} = a_0$, which lies outside $\{a_1, \dots, a_K\}$ and is
     not included in $A_K = \sum_{j=1}^K \theta_j a_j$. Consequently, both inequalities in `(5.8)`
     (`main.tex:1346`) can fail when $|I_1| = 1$ and $J = \{2, \dots, K\}$.
- **Counterexample**: [`Papers.arxiv_2603_29128.counterexample_global_convergence_initial_excursion`](Papers/arxiv_2603_29128/Counterexamples.lean)
  constructs a two-block monotone symmetric linear problem $\mathbf{F}(x, y) = (x + y, x + y)$
  with $g(\mathbf{u}) = \frac{\mu}{2}\|\mathbf{u}\|^2$ ($\mu = 10^{-5} > 0$, $L = \widehat{L} =
  2$), $\boldsymbol{\Lambda} = \mathbf{I}_2$, $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$,
  $\mathbf{u}_0 = (1, -1)$, $a_0 = 10^5$, and $K = 26$: all assumptions and initialization bounds
  ($s_\infty / 2 < a_0$ and `BacktrackStopCond`) hold, $I_1 = \{1\}$, and $J = \{2, \dots, 26\}$
  satisfies $|J| = 25 \ge \lfloor 26 / (|I_1| + 1) \rfloor = 13$, yet both
  $a_j < (s_\infty / 2)\rho_0^{2\lfloor 26 / 2 \rfloor}$ for every $j \in \{1, \dots, 26\}$ and
  $A_{26} < (s_\infty / 2)\rho_0^{2\lfloor 26 / 2 \rfloor} \le (s_\infty / 2)\rho_0^{2|J|}$ hold
  strictly.
- **Repair formalized**: [`aducaWarmupSteps`](Papers/arxiv_2603_29128/GlobalComplexity.lean) tracks the initial $k = 2$
  anchor prefix length $T_0 = \lfloor \log_{\rho_0}(\sqrt{2 a_0 / s_\infty}) \rfloor_+$
  (which vanishes when $a_0 < (s_\infty / 2)\rho_0^2$ and is $\mathcal{O}(\log(s_{\mathrm{pr}}/s_\infty) + 1)$ under backtracking initialization).
  [`a0_add_sum_theta_a_ge`](Papers/arxiv_2603_29128/GlobalComplexity.lean),
  [`sum_theta_a_ge_of_warmup`](Papers/arxiv_2603_29128/GlobalComplexity.lean),
  [`exists_excursion_of_goodIters_lt`](Papers/arxiv_2603_29128/GlobalComplexity.lean), and
  [`theorem_global_convergence`](Papers/arxiv_2603_29128/GlobalConvergence.lean) /
  [`theorem_global_convergence_backtrack`](Papers/arxiv_2603_29128/GlobalConvergence.lean) prove both the monotone
  $\mathcal{O}\bigl(\frac{(L + \widehat{L}) C_{\mathrm{gap}}}{\epsilon} + T_0\bigr)$ and
  strongly convex near-linear $\mathcal{O}\bigl(\frac{L + \widehat{L}}{\mu}
  \log(\frac{\sqrt{C_{\mathrm{dist}}}}{\epsilon}) (\log(\frac{(L + \widehat{L})
  C_{\mathrm{gap}}}{\epsilon}) + T_0)\bigr)$ complexity bounds rigorously for all $a_0 >
  s_\infty / 2$.
