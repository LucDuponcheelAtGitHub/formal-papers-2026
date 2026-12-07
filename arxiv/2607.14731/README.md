# Tighter Rates for Local SGD with Bounded Second-Order Heterogeneity (`arXiv:2607.14731v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *What's in a Smoothness Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity*
- **Author(s)**: Kumar Kshitij Patel, Rustem Islamov, Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang
- **Copyright**: Copyright © 2026 Kumar Kshitij Patel, Rustem Islamov, Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14731 (`arXiv:2607.14731v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, problem classes, algorithms, upper bounds, lower bounds,
phase-diagram regime analyses, and fresh-sample SGD lower-bound results in
`neurips_2026.tex` (`arXiv:2607.14731v1`), formalized inside
`namespace Papers.arxiv_2607_14731` on Euclidean spaces `EuclideanSpace ℝ (Fin d)` and the shared
smoothness predicate `TauCeti.HasLipschitzGrad`.

- **Discrepancy repairs**: Four minor statement discrepancies in the source preprint are documented
  with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) (`Heterogeneity.lean`,
  `UpperSingleMachine.lean`, `FreshSGDLower.lean`, and `PhaseDiagrams.lean`); all downstream
  theorems are proved in full.

---

## Module Map

| Module | Lines | Source Sections | Summary |
| :--- | :---: | :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_14731/Defs.lean) | 931 | §1, §2.1, App. B.2, B.5 | Finite averages (`finAvg`, `finAvgVec`), Cauchy-Schwarz/Jensen, empirical variance identity, `ProblemInstance`, base class $\mathcal{P}^{H,B,\sigma}$ |
| [Heterogeneity.lean](Papers/arxiv_2607_14731/Heterogeneity.lean) | 980 | §2.2, App. B.1, B.3 | Machine co-coercivity, $\mathcal{P}_{\mathrm{hom}}$, $\mathcal{P}_{\zeta_\star}$, $\mathcal{P}_\zeta$, $\mathcal{P}_{\zeta_\star,\tau}$, Hessian criterion, interpolation, ball-bound errata & stochastic witness |
| [Algorithms.lean](Papers/arxiv_2607_14731/Algorithms.lean) | 1094 | §2.1, Alg. 1–2, App. A | Cross-client product laws, filtration histories $\mathcal{H}_t$, vanilla Local SGD, Algorithm 1 ($\beta = 1$ bridge), Algorithm 2 Mini-batch SGD |
| [Trajectories.lean](Papers/arxiv_2607_14731/Trajectories.lean) | 905 | App. A, C–E | Inductive measurability & square-integrability, Appendix A sequences $A(t)$–$S(t)$ & maxima, `B = C + A`, `S = R + D + Q` |
| [UpperConsensus.lean](Papers/arxiv_2607_14731/UpperConsensus.lean) | 1417 | §2.1, §3.1, App. B.1, B.4 | Ghost-iterate recursions (Lemmas 1–2), Mini-batch SGD rate (`eq:mbsgd_rate`), homogeneous Local SGD baseline |
| [UpperConsensusBounds.lean](Papers/arxiv_2607_14731/UpperConsensusBounds.lean) | 1266 | §3.1, App. C, D | Lemmas 7–10, Theorems 1 & 6 (`18` constant) on $\mathcal{P}_{\zeta_\star,\tau}^{H,B,\sigma}$, Remark 3 mini-batch comparison |
| [UpperSingleMachine.lean](Papers/arxiv_2607_14731/UpperSingleMachine.lean) | 1364 | §3.2, App. C, D | Lemmas 11–14, Lemma 12 counterexample & repair, Theorems 2 & 7 (`13` constant) |
| [UpperZeta.lean](Papers/arxiv_2607_14731/UpperZeta.lean) | 579 | §3.3, App. E | Lemma 15, Theorems 3 & 8 (`9` constant) on $\mathcal{P}_{\zeta}^{H,B,\sigma}$, Section 3.3 regime comparison |
| [LowerSecondOrder.lean](Papers/arxiv_2607_14731/LowerSecondOrder.lean) | 878 | §4, App. F.1 | Theorem 9 ($\zeta_\star = 0$ lower bound) on $\mathbb{R}^2$ and lifted to all $M \ge 2$ |
| [LowerFirstOrder.lean](Papers/arxiv_2607_14731/LowerFirstOrder.lean) | 1487 | §4, App. F.2 | Lemmas 16–18 and Theorem 10 ($\tau = 0$ lower bound) on $\mathbb{R}^3$ and lifted to all $M \ge 2$ |
| [LowerCombined.lean](Papers/arxiv_2607_14731/LowerCombined.lean) | 1483 | §3 Tab. 1, §4.3–4.4 | Combined Local SGD lower bounds (Theorem 4, four of five Table 1 terms, and Corollary 1) |
| [PhaseDiagrams.lean](Papers/arxiv_2607_14731/PhaseDiagrams.lean) | 884 | App. G, H, Fig. 1–3 | Phase-diagram dominant terms (`diagU`, `diagL`, `diagUK`, `diagLP`), Cases 1–4 matching, Case 5 erratum & repair |
| [FreshSGD.lean](Papers/arxiv_2607_14731/FreshSGD.lean) | 1054 | §5, App. I | Class $\mathcal{P}_{\zeta_\star,\tau}^{H,\hat{H},B,\sigma}$, fresh-sample SGD, known upper bound (`eq:old_sgd_rate`), $\frac{H}{2}B^2$ infimum cap |
| [FreshSGDMartingale.lean](Papers/arxiv_2607_14731/FreshSGDMartingale.lean) | 1462 | App. I (Lem. 19) | `Bernoulli(1/M)` product law, Doob martingale orthogonality, Lemma 19 (`9/16` & `1/(24T)`), orthogonal direct sums |
| [FreshSGDRareBlock.lean](Papers/arxiv_2607_14731/FreshSGDRareBlock.lean) | 609 | App. I (Lem. 20) | 1D quadratic smoothness/convexity helpers, Lemma 20 rare-curvature block (`1/96`), `calibBlock` |
| [FreshSGDLower.lean](Papers/arxiv_2607_14731/FreshSGDLower.lean) | 1031 | §5, App. I (Lem. 21, Thm. 5/11) | Lemma 21 noise block (`1/1000`), uncapped Theorems 5 & 11 refutation, sharp repaired Theorems 5 & 11 (`1/2000`) |

---

## Theorem & Construction Correspondence

### Section 2 & Appendix A–B: Setting, Hierarchy, and Algorithms
- **Problem setup & regularity** (`sec:setting`, `ass:smth_cvx`, `ass:stoch_first_order`,
  `ass:bounded_optima`, `Defs.lean`): `ProblemInstance`, `InProblemClassAt`, `InProblemClass`,
  `InProblemClassAt.bregmanDiv_sandwich`, `InProblemClassAt.hasLipschitzGrad_globalObj`.
- **Empirical variance trick & modified AM-GM** (`eq:luo_trick`, `lem:mod_am_gm`, `Defs.lean`):
  `finAvg_norm_sub_sq_eq`, `empirical_variance_le`, `mod_am_gm`, `norm_add_sq_le_mod_am_gm`,
  `norm_sub_sq_le_mod_am_gm`.
- **Data heterogeneity hierarchy** (`ass:zeta_optimal`, `ass:zeta_everywhere`, `ass:tau`,
  `rem:hessian_implies_tau`, `rem:interpolation`, `Heterogeneity.lean`): `InHomogeneousClassAt`,
  `InZetaStarClassAt`, `InZetaClassAt`, `InZetaStarTauClassAt`,
  `hasSecondOrderHeterogeneity_of_hessian_bound`, `inZetaStarTauClassAt_two_mul_H_iff`,
  `InZetaStarTauClassAt.inZetaClassAt_of_tau_eq_zero`, and joint non-vacuity witness
  `exists_stochastic_inZetaStarTauClass_witness`.
- **Co-coercivity & Appendix B.1/B.4** (`lem:cocoercive_machine`, `Heterogeneity.lean`,
  `UpperConsensus.lean`): `InProblemClassAt.norm_sub_smul_gradF_sq_le`,
  `finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball` (with `exists_counterexample_sup_ball_heterogeneity`
  at $D = 1 > 0$ and `exists_counterexample_sup_ball_center_shift` at $D = 1/2 > 0$),
  `InHomogeneousClassAt.localSGD_single_machine_rate`.
- **Algorithms & trajectories** (`eq:local_updates`, `alg:local-sgd`, `alg:mb-sgd`, App. A,
  `Algorithms.lean`, `Trajectories.lean`): `localSGD`, `ghostIter`, `localSGDOutput`,
  `twoStepLocalSGD_beta_one_eq_ghostIter`, `minibatchSGD`, `seqA`–`seqS`, `maxA`–`maxV`,
  `InProblemClassAt.measurable_localSGD`, `InProblemClassAt.integrable_norm_localSGD_sq`,
  `InProblemClassAt.seqB_eq_seqC_add_seqA`, `InProblemClassAt.seqS_eq_seqR_add_seqD_add_seqQ`.

### Section 3 & Appendix C–E: Convergence Upper Bounds
- **Lemmas 1 & 2** (`lem:avg-recursion`, `lem:lemma7_woodworth`, `UpperConsensus.lean`):
  `InProblemClassAt.avg_iterate_recursion`, `InProblemClassAt.lemma7_woodworth`.
- **Mini-batch SGD rate** (`eq:mbsgd_rate`, `UpperConsensus.lean`):
  `InProblemClassAt.minibatchSGD_rate`, `InProblemClass.minibatchSGD_rate`.
- **Lemmas 7–10** (`lem:consensus_bound_V_max`, `lem:vmax_ub`, `lem:amax_ub`, `lem:cmax_ub`,
  `UpperConsensusBounds.lean`): `InProblemClassAt.seqC_le_of_maxV`,
  `InZetaStarTauClassAt.seqV_le`, `InZetaStarTauClassAt.maxA_le`,
  `InZetaStarTauClassAt.maxC_le_refined`.
- **Theorems 1 & 6 and Remark 3** (`thm:lsgd_consensus_informal`, `thm:lsgd_consensus`,
  Remark 3 ("Beating Mini-batch SGD", `neurips_2026.tex:740–752`), `UpperConsensusBounds.lean`):
  `InZetaStarTauClassAt.localSGD_consensus_rate`, `InZetaStarTauClass.localSGD_consensus_rate`,
  `consensus_rate_le_minibatch_of_regime`.
- **Lemmas 11–14 and Theorems 2 & 7** (`lem:bound_V_max_through_B_max`,
  `lem:bound_C_max_through_B_max`, `lem:descent_Bt_Dt`,
  `lem:bound_B_max_V_max_C_max_through_B2`, `thm:lsgd_singlemachine_informal`,
  `thm:lsgd_singlemachine_new`, `UpperSingleMachine.lean`):
  `InZetaStarTauClassAt.maxV_le_of_maxB`, `exists_counterexample_lemma12`,
  `InZetaStarTauClassAt.maxC_le_of_maxB`, `InProblemClassAt.descent_seqB_seqD`,
  `InZetaStarTauClassAt.maxB_maxV_maxC_le`, `InZetaStarTauClassAt.localSGD_singlemachine_rate`,
  `InZetaStarTauClass.localSGD_singlemachine_rate`.
- **Lemma 15 and Theorems 3 & 8** (`lem:lsgd_zeta_single_machine_step`, `thm:lsgd_zeta_informal`,
  `thm:lsgd_zeta`, `UpperZeta.lean`): `InProblemClassAt.lsgd_zeta_single_machine_step`,
  `InZetaClassAt.localSGD_zeta_rate`, `InZetaClass.localSGD_zeta_rate`, `zeta_term_le_of_le`,
  `sigma_term_le_of_le`.

### Section 4 & Appendix F–H: Lower Bounds and Phase Diagrams
- **Theorem 9 ($\zeta_\star = 0$)** (`thm:tau_sqrtR_lower_bound`, `LowerSecondOrder.lean`):
  `secondOrderInstance`, `inZetaStarTauClassAt_secondOrderInstance`,
  `secondOrder_detGhostIter_subopt_ge`, `exists_secondOrder_lower_bound_two`,
  `exists_secondOrder_lower_bound`.
- **Lemmas 16–18 and Theorem 10 ($\tau = 0$)** (`lem:tau-zero-active`, `lem:tau-zero-aux`,
  `lem:tau-zero-guard`, `thm:tau-zero-lower`, `LowerFirstOrder.lean`):
  `tauZeroActive_lower_bound`, `tauZeroAux_lower_bound`, `tauZeroGuard_lower_bound`,
  `tauZeroInstance`, `exists_tauZero_lower_bound`, `exists_tauZero_lower_bound_two`.
- **Theorem 4, Table 1, and Corollary 1** (`thm:lsgd_lb_informal`, `tab:rates`,
  `cor:zeta_lower_bound`, `LowerCombined.lean`): `exists_combined_lower_bound`,
  `exists_table_combined_lower_bound` (proves four of the five Table 1 lower-bound terms: both
  Theorem 4 heterogeneity terms plus $HB^2/(KR)$ and $\min\{HB^2, \sigma B/\sqrt{MKR}\}$;
  Table 1's fifth homogeneous stochastic client-drift term
  $\min\{\sigma B/\sqrt{KR}, (H\sigma^2 B^4)^{1/3}/(K^{1/3} R^{2/3})\}$ is cited in the source
  from Glasgow et al. (2022)), `exists_table_combined_lower_bound_low_noise`,
  `exists_zeta_lower_bound`, `exists_zeta_table_lower_bound`.
- **Appendices G & H Phase Diagrams** (`app:phase`, `app:phase_diagrams_prior_works`,
  `Figures/lower_upper_bound.png`, `PhaseDiagrams.lean`): `diagU_case1`–`diagU_case5`,
  `diagL_case1`–`diagL_case5`, `diagU_sim_diagL_cases1_to_4`, `diagL_combined_case5_norm`,
  `diagL_combined_case5_orig` (with `exists_counterexample_appendixG_case5_norm`,
  `exists_counterexample_appendixG_case5_orig`), `diagLP_le_two_mul_diagUK`,
  `not_diagUK_le_const_mul_diagLP`.

### Section 5 & Appendix I: Fresh-Sample SGD with Replacement
- **Setting & Upper Bound** (`eq:old_sgd_rate`, `FreshSGD.lean`): `InHeteroSmoothClassAt`,
  `freshSGD`, `freshSGDOutput`, `freshSGDOutput_upper_bound`, `inf_stepsize_freshSGD_le_half_H_B_sq`.
- **Lemmas 19–21** (`lem:fresh_replacement_multiplier_lb`,
  `lem:fresh_replacement_rare_block_lb`, `lem:standard_noise_block`, `FreshSGDMartingale.lean`,
  `FreshSGDRareBlock.lean`, `FreshSGDLower.lean`): `fresh_replacement_multiplier_lb_freshHist`,
  `rareBlock_lower_bound`, `calibBlock_subopt_eq_zero`, `freshNoiseBlock_lower_bound`.
- **Theorems 5 & 11** (`thm:fresh_sgd_heterogeneous_lb_informal`,
  `thm:fresh_sgd_heterogeneous_lb_formal`, `FreshSGDLower.lean`):
  `exists_counterexample_freshSGD_theorem5_and_11`, `not_exists_uncapped_freshSGD_lower_bound`,
  `exists_freshSGD_heterogeneous_lower_bound`,
  `exists_freshSGD_heterogeneous_lower_bound_low_noise`,
  `exists_freshSGD_heterogeneous_lower_bound_exact_regime`.

---

## Verification

All modules compile without `sorry` and pass:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_14731'`
- `lake exe axioms --module 'Papers.arxiv_2607_14731'`

## Formalization Notes

This file records minor statement discrepancies between the literal text of
`neurips_2026.tex` (`arXiv:2607.14731v1`) and the formalized Lean 4
theorems in `Papers.arxiv_2607_14731`. Every counterexample, refutation, and repaired statement
below is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

---

### 1. Appendix B.1: Local-Ball Heterogeneity Lemma (`neurips_2026.tex:1113–1118`)

- **Source statement**: For twice-differentiable problems in
  $\mathcal{P}_{\zeta_\star,\tau}^{H,B,\sigma}$, the unnumbered contextual lemma in Appendix B.1
  states
  $$\sup_{x \in \mathbb{B}_2(D),\, m \in [M]} \|\nabla F_m(x) - \nabla F(x)\|^2 \le (\zeta_\star + \tau D)^2.$$
- **Discrepancy**: Two points require adjustment for the literal bound to hold:
  1. The global minimizer $x^\star$ satisfies $\|x^\star\| \le B$ rather than $x^\star = 0$, so
     $x \in \mathbb{B}_2(D)$ (centered at $0$) does not imply $\|x - x^\star\| \le D$; the ball
     must be centered at $x^\star$.
  2. Assumptions `\label{ass:zeta_optimal}` and `\label{ass:tau}` bound the client average
     $\frac{1}{M}\sum_{m=1}^M$, not the worst-case individual client $\sup_{m\in[M]}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2607_14731.exists_counterexample_sup_ball_heterogeneity`
    (`Heterogeneity.lean`) constructs a $C^2$ deterministic $5$-client instance on $\mathbb{R}^1$
    in $\mathcal{P}_{0,2}^{5,1,0}$ with $x^\star = 0$ and positive radius $D = 1 > 0$ where
    $x = e_0 \in \overline{B}(0, 1) \cap \overline{B}(x^\star, 1)$ satisfies
    $\|\nabla F_0(x) - \nabla F(x)\|^2 = 16 > 4 = (0 + 2 \cdot 1)^2$, refuting the $\sup_m$ claim
    under both origin-centered and $x^\star$-centered ball conventions.
  - `Papers.arxiv_2607_14731.exists_counterexample_sup_ball_center_shift`
    (`Heterogeneity.lean`) constructs a $C^2$ deterministic $2$-client instance on $\mathbb{R}^1$
    in $\mathcal{P}_{0,1}^{2,1,0}$ with $x^\star = e_0$ ($\|x^\star\| = 1 \le B$) and positive
    radius $D = 1/2 > 0$ where $x = 0 \in \mathbb{B}_2(1/2)$ satisfies both
    $\frac{1}{2}\sum_{m=0}^1 \|\nabla F_m(0) - \nabla F(0)\|^2 = 1 > \frac{1}{4} = (0 + 1\cdot\frac{1}{2})^2$
    and $\|\nabla F_0(0) - \nabla F(0)\|^2 = 1 > \frac{1}{4}$, refuting the origin-centered
    $\mathbb{B}_2(D)$ claim even when $\sup_m$ is weakened to the client average.
- **Repaired theorem**: `Papers.arxiv_2607_14731.finAvg_norm_gradF_sub_globalGrad_sq_le_on_ball`
  (`Heterogeneity.lean`) proves that for every $x \in \overline{B}(x^\star, D)$ ($D \ge 0$),
  $$\frac{1}{M}\sum_{m=1}^M \|\nabla F_m(x) - \nabla F(x)\|^2 \le (\zeta_\star + \tau D)^2.$$
  All downstream upper bounds in the paper invoke only the client-averaged inequality at $x^\star$
  and remain intact.

---

### 2. Lemma 12: Missing Step-Size Condition (`\label{lem:bound_C_max_through_B_max}`, `neurips_2026.tex:1427–1435`)

- **Source statement**: Lemma 12 asserts
  $$C_{\max} \le 6 \eta^2 K^2 \tau^2 B_{\max} + 6 \eta^2 K^2 \zeta_\star^2 + 3 \eta^2 K \sigma^2$$
  for all problems in $\mathcal{P}_{\zeta_\star,\tau}^{H,B,\sigma}$ without stating a step-size
  restriction on $\eta$.
- **Discrepancy**: The proof applies Lemma 7, which
  requires $\eta \le 2 / H$ ($\eta H \le 2$). Without $\eta \le 2 / H$, local steps need not be
  nonexpansive and the consensus error can exceed the stated right-hand side.
- **Formal counterexample**: `Papers.arxiv_2607_14731.exists_counterexample_lemma12`
  (`UpperSingleMachine.lean`) constructs a $2$-client quadratic instance in
  $\mathcal{P}_{1,0}^{2,1,0}$ on $\mathbb{R}^1$ with $K = 3$, $R = 1$, and $\eta = 100$ where
  $C(2) = 392040000$ and $C_{\max} \ge 392040000 > 540000 = 6 \eta^2 K^2 \zeta_\star^2$.
- **Repaired theorem**: `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxC_le_of_maxB` and
  `maxC_le_of_maxB_of_le_two_div` (`UpperSingleMachine.lean`) restore the exact bound under
  $0 \le \eta$ and $\eta H \le 2$ (which holds wherever Lemma 12 is applied in Lemma 14 and
  Theorems 2 and 7 since $\eta \le 1 / (4H)$).

---

### 3. Theorems 5 & 11: Uncapped Noise Term in Fresh-Sample SGD Lower Bound (`\label{thm:fresh_sgd_heterogeneous_lb_informal}`, `neurips_2026.tex:975–991, 4413–4466`)

- **Source statement**: Theorems 5 and 11 state that for $M, T \ge 2$, $B > 0$, and
  $\tau \cong H \cong \hat{H}/\sqrt{M}$, there exists an instance in
  $\mathcal{P}_{\zeta_\star,\tau}^{H,\hat{H},B,\sigma}$ such that for every constant step size
  $\eta > 0$, fresh-sample SGD with replacement satisfies
  $$\mathbb{E}[F(\bar{x}_{TM}) - F(x^\star)] \ge c\left(\frac{\hat{H} B^2}{TM} + \frac{(\sigma + \zeta_\star) B}{\sqrt{TM}}\right).$$
- **Discrepancy**: Because $x_0 = 0$, $H$-smoothness of $F$, and $\|x^\star\| \le B$ yield
  $F(0) - F(x^\star) \le \frac{H}{2} B^2$, taking $\eta \to 0^+$ ensures
  $$\inf_{\eta > 0} \mathbb{E}[F(\bar{x}_{TM}(\eta)) - F(x^\star)] \le \frac{H}{2} B^2$$
  for **every** instance in $\mathcal{P}_{\zeta_\star,\tau}^{H,\hat{H},B,\sigma}$
  (`Papers.arxiv_2607_14731.inf_stepsize_freshSGD_le_half_H_B_sq`, `FreshSGD.lean`). In the
  proof's noise-block rescaling ($H_0 = (\sigma + \zeta_\star) / (B_2 \sqrt{TM})$), smoothness of
  $F$ requires $H_0 \le H$, which caps $(\sigma + \zeta_\star) B / \sqrt{TM}$ at $H B^2$.
- **Formal refutation**:
  - `Papers.arxiv_2607_14731.exists_counterexample_freshSGD_theorem5_and_11` (`FreshSGDLower.lean`)
    shows that for any $c > 0$, setting $\sigma = \frac{2}{c} H B \sqrt{TM}$ makes every instance
    in the class achieve expected suboptimality strictly below the uncapped bound at some $\eta > 0$.
  - `Papers.arxiv_2607_14731.not_exists_uncapped_freshSGD_lower_bound` (`FreshSGDLower.lean`)
    formally refutes the existence of any universal $c > 0$ even in the exact regime
    $H = \tau = \hat{H} / \sqrt{M}$.
- **Repaired theorems**: `Papers.arxiv_2607_14731.exists_freshSGD_heterogeneous_lower_bound`,
  `exists_freshSGD_heterogeneous_lower_bound_low_noise`, and
  `exists_freshSGD_heterogeneous_lower_bound_exact_regime` (`FreshSGDLower.lean`) establish the
  sharp capped rate with universal constant $1 / 2000$:
  $$\frac{1}{2000}\left(\frac{\hat{H} B^2}{TM} + \min\left\{H B^2,\, \frac{(\sigma + \zeta_\star) B}{\sqrt{TM}}\right\}\right),$$
  which reduces identically to the source formula in the low-noise/heterogeneity regime
  $(\sigma + \zeta_\star) B / \sqrt{TM} \le H B^2$.

---

### 4. Appendix G Case 5: Combined Lower-Bound Formula (`neurips_2026.tex:3674, 3684`)

- **Source statement**: In the combined phase-diagram displays in Appendix G, Case 5
  ($x_0 \le y_0$, $\frac{1}{K} \le y_0 \le 1$, i.e., $\tau B \le \zeta_\star$,
  $\frac{HB}{K\sqrt{R}} \le \zeta_\star \le \frac{HB}{\sqrt{R}}$) prints the lower-bound component
  of $(U, L)$ as $\max\{\frac{\alpha}{K}, \alpha y_0^2, \alpha x_0^2\}$ (line 3674) and
  $\max\{\frac{HB^2}{KR}, \frac{(H\zeta_\star^2 B^4)^{1/3}}{R^{2/3}}, \frac{(H\tau^2)^{1/3} B^2}{R^{2/3}}\}$
  (line 3684).
- **Discrepancy**: In both lines, the last two entries inside $\max$ differ from the preceding
  Appendix G lower-bound derivation (`neurips_2026.tex:3576–3662`) and from `Figure 3`
  (`Figures/lower_upper_bound.png`), which match the true lower bound
  $$\max\left\{\frac{\alpha}{K},\, \alpha x_0,\, \alpha y_0^2\right\} = \max\left\{\frac{HB^2}{KR},\, \frac{\tau B^2}{\sqrt{R}},\, \frac{\zeta_\star^2}{H}\right\}.$$
- **Formal counterexamples**:
  - `Papers.arxiv_2607_14731.exists_counterexample_appendixG_case5_norm` and
    `not_diagL_le_const_mul_case5_norm_misprint` (`PhaseDiagrams.lean`) witness a concrete ratio
    $> 3$ and prove unbounded asymptotic failure of the line-3674 expression.
  - `Papers.arxiv_2607_14731.exists_counterexample_appendixG_case5_orig` and
    `not_case5_orig_misprint_le_const_mul_diagL` (`PhaseDiagrams.lean`) witness a concrete ratio
    $> 3$ and prove unbounded asymptotic failure of the line-3684 expression.
- **Repaired theorems**: `Papers.arxiv_2607_14731.diagL_combined_case5_norm` and
  `diagL_combined_case5_orig` (`PhaseDiagrams.lean`) prove factor-$3$ equivalence between the full
  lower-bound expression and $\max\{\alpha/K, \alpha x_0, \alpha y_0^2\} = \max\{HB^2/(KR), \tau B^2/\sqrt{R}, \zeta_\star^2/H\}$
  throughout Case 5, matching `Figures/lower_upper_bound.png`.

---

### 5. Minor Proof-Step and Notation Notes (Non-Blocking)

- **Appendix F.1 Case-Split Threshold (`neurips_2026.tex:2571–2572`)**: Splitting
  $\tilde{\eta}\Lambda_{\max}$ at $3$ in the proof of Theorem 9 yields
  $\frac{9R}{64(12R+1)} \cdot \frac{\lambda B^2}{R}$, which equals $\frac{9}{832}\frac{\lambda B^2}{R}$
  at $R = 1$ rather than $\frac{3}{256}\frac{\lambda B^2}{R}$. Splitting the exact same
  $\kappa = 12R$ construction at $\tilde{\eta}\Lambda_{\max} = \frac{5}{2}$ gives the full
  $\frac{3}{256}\frac{\lambda B^2}{R}$ constant uniformly for all $R \ge 1$
  (`secondOrder_detGhostIter_subopt_ge`, `LowerSecondOrder.lean`).
- **Appendix G Case 1 Variable Name (`neurips_2026.tex:3680`)**: The inequality
  $0 \le y_0 \le \frac{HB}{K\sqrt{R}}$ is a variable-name typo for
  $0 \le \zeta_\star \le \frac{HB}{K\sqrt{R}}$ (`diagLOrig`, `PhaseDiagrams.lean`).
