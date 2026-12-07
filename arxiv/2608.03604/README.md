# Population Structures with Positive Feedback and Asymmetric Division

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Population Structures with Positive Feedback and Asymmetric Division* by
Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young
(`arXiv:2608.03604v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Population Structures with Positive Feedback and Asymmetric Division*
- **Author(s)**: Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, Todd R. Young
- **Copyright**: Copyright © 2026 Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, Todd R. Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03604 (`arXiv:2608.03604v1`); arXiv q-bio.CB (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of
`Asymmetric_Positive_Feedback.tex` (`arXiv:2608.03604v1`, Sections 2–4) are formalized inside
`namespace Papers.arxiv_2608_03604` under standard Lean axioms. Four minor omissions in the
compiled statements of Theorem 2.5, Lemma 4.1, Theorem 3.4, and Theorem 4.4 are formally refuted
via counterexamples, repaired with minimal sharp hypotheses, and verified with standing-hypothesis
non-vacuity witnesses; see [Formalization Notes](#formalization-notes).

- **Section 2 (Models, PCSs, Return Maps, Event Orders, and Polynomial Root Bounds)**:
  - Individual cell models $\mathbf{c_a}$ (alternating), $\mathbf{c_f}$ (fixed), and
    $\mathbf{c_s}$ (switching) on $[0, 1]$ with signaling region $S = [s_1, s_2]$, responsive
    region $R = [r_1, r_2]$ ($0 < s_1 < s_2 < r_1 < r_2 < 1$), and positive feedback $\rho$.
  - Cluster models $\mathbf{C_f}$ and $\mathbf{C_s}$, equal-size cell embedding
    `embedClusterToCells` with full cell-level ODE and reset invariant-subspace proofs
    ($\mathbf{C_f} \hookrightarrow \mathbf{c_f}$ and $\mathbf{C_s} \hookrightarrow \mathbf{c_s}$),
    and ODE-solving mode $p:q$ Perfectly Clustered Solutions (`IsModePCSCycle`, `IsModePCS`).
  - Repaired Theorem 2.5 (`exists_modePCS_clusterODE`, with positive-feedback and $\rho > -1$
    specializations) via time-rescaled responsive-region flow and Brouwer's fixed-point theorem on
    `stdSimplex ℝ (Fin q)`.
  - Poincaré section $\Sigma = \{M_1 = g\}$, factor return coordinate shifts $F_{\mathbf{f}}$ and
    $F_{\mathbf{s}}$ (periods $\mathrm{lcm}(p, q)$ and $p + q$), threshold event sequences
    (`FollowsEventOrder`), cohort-grouped event-close neighborhoods (`CohortEventSpec`,
    `IsEventClose`, `IsCellEventClose`, Definition 2.7), Eneström–Kakeya / Anderson–Saff–Varga
    annulus root bounds (Theorem 2.8, Corollary 2.9), and Schur-to-nonlinear asymptotic stability
    bridge.
- **Section 3 (Mode 1:2 PCS Existence and Asymptotic Stability)**:
  - Exact mother reset formula $g = (\alpha + (1 - \alpha)(r_2 - s_1)) / (1 + \alpha)$ where
    $\alpha = 1 + \rho(1/3)$ under the canonical event order $\mathbf{r_1 s_1 r_2 s_2 1}$ (Lemma
    3.1: `lemma12g_of_ode`, `IsModePCSCycle.g_eq_gFormula12_of_followsEventOrder`), and non-empty
    open parameter existence for every positive feedback function (Lemma 3.2:
    `exists_mode12EventOrderParams`, `exists_open_mode12EventOrderParams`).
  - Perturbed ODE-solving trajectories wrapped on `AddCircle (1 : ℝ)` (`pertFixedTraj12`,
    `pertSwitchingTraj12`), event-close verification (`pertFixedTraj12_isEventClose`,
    `pertSwitchingTraj12_isEventClose`), trajectory-defined return maps $F_{\mathbf{f}},
    F_{\mathbf{s}}, P_{\mathbf{f}}, P_{\mathbf{s}}$, Fréchet derivatives and Jacobians (Equations
    6–7), unit-disk eigenvalue bounds (Lemma 3.3), nonlinear discrete local asymptotic stability,
    repaired Theorem 3.4 (`exists_asymptoticallyStable_mode12PCS`,
    `exists_open_asymptoticallyStable_mode12PCS`), and a concrete rational parameter benchmark
    (`defaultRegionParams_mode12_benchmark`).
- **Section 4 (Mode 2:3 PCS Existence and Asymptotic Stability)**:
  - Repaired Lemma 4.1 (`mode23_gw_formulas`, incorporating $r_2 < M_2(0)$) giving
    $g = (\alpha + (1 - \alpha)(r_2 - s_1)) / (1 + 2\alpha)$ and $w = 1 - g$ where
    $\alpha = 1 + \rho(1/5)$, and non-empty open parameter existence for every positive feedback
    function (Lemma 4.2: `exists_mode23OrderParams`, `exists_open_mode23OrderParams`).
  - Perturbed ODE-solving trajectories wrapped on `AddCircle (1 : ℝ)`, event-close verification,
    trajectory-defined return maps $F_{\mathbf{f}}, F_{\mathbf{s}}, P_{\mathbf{f}} =
    F_{\mathbf{f}}^6, P_{\mathbf{s}} = F_{\mathbf{s}}^5$, Fréchet derivatives and Jacobians
    (Equation 9), characteristic polynomial factorization, unit-disk eigenvalue confinement via
    Eneström–Kakeya (Lemma 4.3), nonlinear discrete local asymptotic stability, repaired Theorem
    4.4 (`exists_asymptoticallyStable_mode23PCS`, `exists_open_asymptoticallyStable_mode23PCS`),
    and a concrete rational benchmark (`benchmark_mode23PCS_linearFeedback`).

Numerical MATLAB simulation plots in Figures 1, 3, and 7 are empirical illustrations of the models
and do not state formal theorems; the mathematical diagrams in Figures 2, 4, 5, 6, and 8 are
incorporated directly into the definitions and trajectory proofs.

## Module Map

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_03604.lean` | Umbrella export | Re-exports all 13 formalization modules |
| `Papers/arxiv_2608_03604/Defs.lean` | Sections 2.1–2.4 | `RegionParams`, `IsPositiveFeedback`, `IsStrictPositiveFeedback`, `CellRole`, `DivisionConvention`, `ClusterState`, `embedClusterToCells`, `fixedClusterShift`, `switchingClusterShift`, `ClusterEvent`, `FollowsEventOrder`, `clusterDist` |
| `Papers/arxiv_2608_03604/ClusterDynamics.lean` | Sections 2.2–2.5 | `IsClusterODESolutionOn`, `HasPositiveClusterSpeed`, `periodicClusterExtend`, `IsModePCSCycle`, `IsModePCS`, `CohortEventSpec`, `IsEventClose`, `anderson_enestrom_kakeya_annulus`, `anderson_enestrom_kakeya_strict_upper`, `isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable` |
| `Papers/arxiv_2608_03604/CellEmbedding.lean` | Sections 2.1–2.2, 2.4 | `IsCellODESolutionOn`, `applyDivisionList`, `IsCellResetStep`, `IsCellPopulationSol`, `IsCellEventClose`, `IsModePCSCycle.exists_cell_embedding`, `IsModePCS.embedded_cell_synchronization` |
| `Papers/arxiv_2608_03604/ClusterFlow.lean` | Section 2.2 | `initDaughter`, `initMother`, `clusterFlow`, `clusterTraj`, `isClusterODESolutionOn_clusterTraj`, `divTime`, `simplexMap`, `continuous_simplexMap`, `mapsTo_simplexMap` |
| `Papers/arxiv_2608_03604/GeneralExistence.lean` | Section 2.2 (Theorem 2.5) | `exists_modePCS_clusterODE`, `exists_modePCS_clusterODE_of_positiveFeedback`, `exists_modePCS_clusterODE_of_gt_neg_one`, `exists_modePCS_cell_embedding` |
| `Papers/arxiv_2608_03604/Mode12Trajectory.lean` | Section 3.1 (Lemma 3.1) | `alpha12`, `gFormula12`, `IsMode12EventOrderParams`, `pcsCycle12`, `pcsTraj12`, `pcsCycle12_isClusterODESolutionOn`, `isModePCS_pcsTraj12`, `lemma12g_of_ode`, `IsModePCSCycle.g_eq_gFormula12_of_followsEventOrder` |
| `Papers/arxiv_2608_03604/Mode12Maps.lean` | Sections 3.1–3.2 (Lemma 3.2) | `witnessMode12Params`, `exists_mode12EventOrderParams`, `exists_open_mode12EventOrderParams`, `pertFixedTraj12_ode`, `pertSwitchingTraj12_ode`, `pertFixedTraj12_isEventClose`, `pertSwitchingTraj12_isEventClose`, `partialReturnMap12Fixed`, `partialReturnMap12Switching`, `poincareMap12Fixed`, `poincareMap12Switching` |
| `Papers/arxiv_2608_03604/Mode12Stability.lean` | Sections 3.2–3.3 (Lemma 3.3, Theorem 3.4) | `jacobian12Fixed`, `jacobian12Switching`, `hasFDerivAt_poincareMap12Fixed`, `hasFDerivAt_poincareMap12Switching`, `isJacobianAsymptoticallyStable_jacobian12Fixed`, `isJacobianAsymptoticallyStable_jacobian12Switching`, `isDiscreteLocallyAsymptoticallyStable_poincareMap12Fixed`, `isDiscreteLocallyAsymptoticallyStable_poincareMap12Switching`, `exists_asymptoticallyStable_mode12PCS`, `exists_open_asymptoticallyStable_mode12PCS`, `defaultRegionParams_mode12_benchmark` |
| `Papers/arxiv_2608_03604/Mode23Trajectory.lean` | Sections 4.1–4.2 (Lemmas 4.1–4.2) | `alpha23`, `gFormula23`, `wFormula23`, `mode23_gw_formulas`, `IsMode23OrderParams`, `explicitMode23Params`, `exists_mode23OrderParams`, `exists_open_mode23OrderParams`, `pertFixedTraj23_ode`, `pertSwitchingTraj23_ode`, `pertFixedTraj23_isEventClose`, `pertSwitchingTraj23_isEventClose`, `mode23Trajectory_isModePCS` |
| `Papers/arxiv_2608_03604/Mode23Maps.lean` | Section 4.2 (Equation 9) | `partialReturnMap23Fixed`, `partialReturnMap23Switching`, `poincareMap23Fixed`, `poincareMap23Switching`, `jacobian23Fixed`, `jacobian23Switching`, `partialReturnMap23Fixed_eq_affine`, `partialReturnMap23Switching_eq_affine`, `fderiv_poincareMap23Fixed`, `fderiv_poincareMap23Switching` |
| `Papers/arxiv_2608_03604/Mode23Stability.lean` | Section 4.3 (Lemma 4.3, Theorem 4.4) | `charpoly_jacobian23Fixed_factor`, `charpoly_jacobian23Switching`, `jacobian23Fixed_asymptoticallyStable`, `jacobian23Switching_asymptoticallyStable`, `isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed`, `isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching`, `exists_asymptoticallyStable_mode23PCS`, `exists_open_asymptoticallyStable_mode23PCS`, `benchmark_mode23PCS_linearFeedback` |
| `Papers/arxiv_2608_03604/Errata.lean` | Errata (Theorem 2.5, Lemma 4.1) | `thm_existence_counterexample`, `thm_existence_refuted`, `thm_existence_repaired_nonvacuous`, `lem23gw_counterexample_without_r2_lt_w`, `lem23gw_unrepaired_refuted`, `lem23gw_repaired_nonvacuous` |
| `Papers/arxiv_2608_03604/ErrataStability.lean` | Errata (Theorems 3.4, 4.4) | `thm34_counterexample_zero_feedback`, `thm34_unrepaired_refuted`, `thm34_repaired_nonvacuous`, `thm44_counterexample_zero_feedback`, `thm44_unrepaired_refuted`, `thm44_repaired_nonvacuous` |

## Formalization Notes

Formalization notes for *Population Structures with Positive Feedback and Asymmetric Division* by
Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young
(`arXiv:2608.03604v1`, `Asymmetric_Positive_Feedback.tex`).

All counterexamples, universal refutations, sharp repairs, and standing-hypothesis non-vacuity
witnesses below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2.5 (`\label{thm:existence}`, `Asymmetric_Positive_Feedback.tex:743-746`)

- **Compiled source statement**: *"For any feedback function (positive or negative), any set of
  parameters $0 < s_1 < s_2 < r_1 < r_2 < 1$ and any $1 \le p \le q$, there is a $g \in [0, 1)$
  such that a $p:q$ PCS exists."*
- **Missing hypothesis**: The statement omits the positive-velocity condition
  $1 + \rho(k / (p + q)) > 0$ for $0 \le k \le p + q$ (needed so cells in the responsive region $R$
  progress forward, which is tacitly invoked later in Section 2.3 at line 766). For strongly
  negative feedback with $1 + \rho(1/3) \le 0$, clusters inside $R$ stall or reverse and cannot
  complete a forward periodic cycle.
- **Formal counterexample & refutation** (`Papers/arxiv_2608_03604/Errata.lean`):
  - `Papers.arxiv_2608_03604.thm_existence_counterexample`: for `defaultRegionParams`
    ($s_1 = 0.1, s_2 = 0.4, r_1 = 0.55, r_2 = 0.7$), $p = 1$, $q = 2$, and negative feedback
    $\rho(x) = -6 x$ (giving $1 + \rho(1/3) = -1 < 0$), no mode $1:2$ PCS exists for any
    $g \in [0, 1)$.
  - `Papers.arxiv_2608_03604.thm_existence_refuted`: universal negation of the unrepaired
    statement.
- **Sharp repair & non-vacuity witness**:
  - `Papers.arxiv_2608_03604.exists_modePCS_clusterODE` (`GeneralExistence.lean`): requires
    `HasPositiveClusterSpeed ρ p q`, i.e., $1 + \rho(k / (p + q)) > 0$ for all $0 \le k \le p + q$,
    with immediate specializations `exists_modePCS_clusterODE_of_positiveFeedback` (all positive
    feedback functions) and `exists_modePCS_clusterODE_of_gt_neg_one` (all feedback functions
    satisfying $\rho(I) > -1$ on $[0, 1]$).
  - `Papers.arxiv_2608_03604.thm_existence_repaired_nonvacuous` (`Errata.lean`): verifies all
    hypotheses and conclusions for `defaultRegionParams` with $\rho(x) = \frac{9}{5} x$.

---

### 2. Lemma 4.1 (`\label{lem:23gw}`, `Asymmetric_Positive_Feedback.tex:1795-1801`)

- **Compiled source statement**: *"If a mode 2:3 PCS follows the order $\mathbf{r_1 s_1 r_2 s_2 1}$
  with positive feedback and $s_2 < g < r_1$, then $g = \frac{\alpha + (1 - \alpha)(r_2 - s_1)}{1 +
  2\alpha}$ and $w = 1 - g$."*
- **Missing hypothesis**: The formal lemma statement omits the condition $r_2 < w = M_2(0)$
  (mentioned in the preceding prose at line 1788 and required as item 4 in Lemma 4.2 at line 1823).
  Without $r_2 < M_2(0)$, the leading pair $(D_2, M_2)$ can start inside $R$ and generate the
  $\mathbf{r_2}$ event itself before $(D_1, M_1)$ reaches $r_2$, realizing the exact event sequence
  $\mathbf{r_1 s_1 r_2 s_2 1}$ with different values of $g$ and $w$.
- **Formal counterexample & refutation** (`Papers/arxiv_2608_03604/Errata.lean`):
  - `Papers.arxiv_2608_03604.lem23gw_counterexample_without_r2_lt_w`: constructs an explicit
    positive-feedback mode $2:3$ PCS ($\rho(x) = 5x$, $\alpha = 2$, $s_1 = 1/20, s_2 = 1/5, r_1 =
    13/50, r_2 = 9/10$) with $s_2 < g = 1/4 < r_1$, $w = M_2(0) = 13/20 < r_2$, and event sequence
    $\mathbf{r_1 s_1 r_2 s_2 1}$, where $g = 1/4 \neq 23/100 = g_{\mathrm{formula}}$,
    $w = 13/20 \neq 77/100 = w_{\mathrm{formula}}$, and $w \neq 1 - g$.
  - `Papers.arxiv_2608_03604.lem23gw_unrepaired_refuted`: universal negation of the unrepaired
    statement.
- **Sharp repair & non-vacuity witness**:
  - `Papers.arxiv_2608_03604.mode23_gw_formulas` (`Mode23Trajectory.lean`): includes the missing
    hypothesis $r_2 < (X\,0).\mathrm{mother}\;1$ and proves both exact reset formulas.
  - `Papers.arxiv_2608_03604.lem23gw_repaired_nonvacuous` (`Errata.lean`): verifies all hypotheses
    and formulas on `explicitMode23Params 2` with $\rho(x) = 5 x$.

---

### 3. Theorem 3.4 (`Asymmetric_Positive_Feedback.tex:1643-1645`)

- **Compiled source statement**: *"In the models $\mathbf{C_f}$ and $\mathbf{C_s}$ under positive
  feedback, there exists a $1:2$ PCS with order $\mathbf{r_1 s_1 r_2 s_2 1}$ that is asymptotically
  stable."*
- **Missing hypothesis**: Section 2.1 (line 547) defines positive feedback as a monotonically
  increasing function $\rho$ with $\rho(0) = 0$ (`IsPositiveFeedback`), which admits the trivial
  zero feedback $\rho \equiv 0$ ($\alpha = 1 + \rho(1/3) = 1$). Lemma 3.3 (line 1612) explicitly
  requires $\alpha > 1$, i.e. $\rho(1/3) > 0$, but Theorem 3.4 omits this strict positivity
  hypothesis. When $\rho \equiv 0$, every cluster moves at constant unit speed, both Poincaré maps
  $P_{\mathbf{f}}, P_{\mathbf{s}}$ coincide locally with the identity near the PCS, and all
  Jacobian eigenvalues have modulus $1$, so the PCS is at most neutrally stable.
- **Formal counterexample & refutation** (`Papers/arxiv_2608_03604/ErrataStability.lean`):
  - `Papers.arxiv_2608_03604.thm34_counterexample_zero_feedback`: proves that $\rho \equiv 0$
    satisfies `IsPositiveFeedback`, admits mode $1:2$ PCSs with order $\mathbf{r_1 s_1 r_2 s_2 1}$,
    and fails both Jacobian asymptotic stability and nonlinear discrete local asymptotic stability
    (and attractivity) for $P_{\mathbf{f}}$ and $P_{\mathbf{s}}$ for every `P : RegionParams`.
  - `Papers.arxiv_2608_03604.thm34_unrepaired_nonlinear_refuted` and
    `Papers.arxiv_2608_03604.thm34_unrepaired_refuted`: universal negations of the unrepaired
    statement.
- **Sharp repair & non-vacuity witness**:
  - `Papers.arxiv_2608_03604.exists_asymptoticallyStable_mode12PCS` (and
    `exists_open_asymptoticallyStable_mode12PCS`, `exists_asymptoticallyStable_mode12PCS_of_strict`
    in `Mode12Stability.lean`): adds the sharp condition $0 < \rho(1/3)$ (equivalently $\alpha > 1$).
  - `Papers.arxiv_2608_03604.thm34_repaired_nonvacuous` (`ErrataStability.lean`): verifies all
    hypotheses and conclusions for $\rho(x) = \frac{9}{5} x$.

---

### 4. Theorem 4.4 (`Asymmetric_Positive_Feedback.tex:1938-1940`)

- **Compiled source statement**: *"In the models $\mathbf{C_f}$ and $\mathbf{C_s}$ under positive
  feedback, there exists a $2:3$ PCS with order $\mathbf{r_1 s_1 r_2 s_2 1}$ that is asymptotically
  stable."*
- **Missing hypothesis**: Exactly as in Theorem 3.4, Lemma 4.3 (line 1884) explicitly assumes
  $\alpha_{1/5} = 1 + \rho(1/5) > 1$, but Theorem 4.4 omits $\rho(1/5) > 0$. For $\rho \equiv 0$,
  which satisfies `IsPositiveFeedback`, both Poincaré maps $P_{\mathbf{f}}, P_{\mathbf{s}}$ act
  as the identity on a box around the mode $2:3$ PCS and all Jacobian eigenvalues have modulus $1$,
  violating linear and nonlinear asymptotic stability.
- **Formal counterexample & refutation** (`Papers/arxiv_2608_03604/ErrataStability.lean`):
  - `Papers.arxiv_2608_03604.thm44_counterexample_zero_feedback`: proves that $\rho \equiv 0$
    satisfies `IsPositiveFeedback`, admits mode $2:3$ PCSs with order $\mathbf{r_1 s_1 r_2 s_2 1}$,
    and fails Jacobian and nonlinear discrete local asymptotic stability (and attractivity) for
    $P_{\mathbf{f}}$ and $P_{\mathbf{s}}$ for every `P : RegionParams`.
  - `Papers.arxiv_2608_03604.thm44_unrepaired_nonlinear_refuted` and
    `Papers.arxiv_2608_03604.thm44_unrepaired_refuted`: universal negations of the unrepaired
    statement.
- **Sharp repair & non-vacuity witness**:
  - `Papers.arxiv_2608_03604.exists_asymptoticallyStable_mode23PCS` (and
    `exists_open_asymptoticallyStable_mode23PCS`, `exists_asymptoticallyStable_mode23PCS_of_strict`
    in `Mode23Stability.lean`): adds the sharp condition $0 < \rho(1/5)$ (equivalently
    $\alpha_{1/5} > 1$).
  - `Papers.arxiv_2608_03604.thm44_repaired_nonvacuous` (`ErrataStability.lean`): verifies all
    hypotheses and conclusions for $\rho(x) = 3 x$.
