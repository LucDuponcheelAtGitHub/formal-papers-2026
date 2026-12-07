# Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic Optimization (`arXiv:2605.29845`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic Optimization* (`arXiv:2605.29845`, Sections 2–4 and Appendix).

## Formalization Notes

All line citations below refer to `Local_Differential_Privacy_via_Dynamic_Quantization_in_Distributed_Online_Stochastic_Optimization.tex` (`arXiv:2605.29845`). Every counterexample and amended theorem listed here is formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2605_29845`.

### 1. Assumption 4 does not guarantee a strictly positive left Perron eigenvector $u_i > 0$

- **Source location**: Assumption 4 (`:276-278`), Lemma 3 (`:310`), Lemma 4 (`:319`), matrix-vector update prose (`:337`, between Eqs. `(5)` and `(6)`), Theorem 1 (`:354`), Theorem 2 (`:474`).
- **Note**: Assumption 4 (`HasSpanningTreeWeights R C`) only requires directed spanning trees rooted at a common agent $r$ in $\mathcal{G}_R$ and $\mathcal{G}_{C^T}$, which does not make $\mathcal{G}_R$ strongly connected. A non-root agent $i$ with no outgoing edge in $\mathcal{G}_R$ (or in a transient component without return edges to the strongly connected root component) can have left Perron weight $u_i = 0$ and $[z_t^i]_i \to 0$, contradicting Lemma 4 ($\big|\frac{1}{m[z_t^i]_i} - \frac{1}{u_i}\big| \le C_z P_z^t$) and making $U^{-1}$ and $1/|u_i|$ undefined.
- **Formal counterexample**: `Papers.arxiv_2605_29845.exists_hasSpanningTreeWeights_not_lemma4` (`Papers/arxiv_2605_29845/GraphConsensus.lean`) exhibits the $3 \times 3$ matrices $R = \begin{bmatrix} -1/2 & 1/2 & 0 \\ 1/2 & -1/2 & 0 \\ 1/4 & 1/4 & -1/2 \end{bmatrix}$ and $C = R^T$, which satisfy `HasSpanningTreeWeights R C` with common root $0$, yet have unique normalized left Perron eigenvector $u = (3/2, 3/2, 0)$ and eigenvector estimate $m[z_t^2]_2 = 3 \cdot 2^{-t} \to 0$, giving a counterexample to Lemma 4's inverse-tracker bound.
- **Formalization**: Require `HasPositiveLeftEigenvector R` ($\forall i,\, u_i > 0$) alongside `HasSpanningTreeWeights R C` in Lemma 4, Theorem 1, and Theorem 2. Under strong connectivity of $\mathcal{G}_R$ and $\mathcal{G}_C$ (Remark 1, `:280-281`), `HasPositiveLeftEigenvector R` holds automatically (`remark1_stronglyConnected_implies_assumption4_and_posEigenvector` in `QuantizerMoments.lean`).

### 2. Definition 1 vector/matrix norm index convention

- **Source location**: Definition 1 (`:201-206`) vs. `:343-348` and Appendix Steps I–II (`:700-768`).
- **Note**: Definition 1 introduces $\|\cdot\|_A$ as a norm on $\mathbb{R}^d$ applied to $m$ columns $w(1), \dots, w(m) \in \mathbb{R}^d$, whereas the consensus analysis in `:343-348` and Appendix Steps I–II applies the weighted Lyapunov norms $\|\cdot\|_R$ and $\|\cdot\|_C$ on $\mathbb{R}^m$ to the $d$ coordinate columns $\theta_t(\ell), \psi_t(\ell) \in \mathbb{R}^m$ ($1 \le \ell \le d$) stacked across agents.
- **Formalization**: `matrixVecNorm` (`Papers/arxiv_2605_29845/Defs.lean`) matches the operational convention used in `:343-348` and Appendix Steps I–II, taking a norm on $\mathbb{R}^m$ and aggregating the $d$ coordinate column norms in $\ell_2$.

### 3. Appendix Step III conditional empirical-gradient variance bound

- **Source location**: Appendix Step III (`:806-808`), with filtration $\mathcal{F}_t = \{\theta_p^i, \psi_p^i, z_p^i : i \in [m], p \in [0, t]\}$ (`:708`).
- **Note**: Line 807 asserts
  $$\mathbb{E}\big[\|\nabla f_i(\theta_t^i) - \nabla f_t^i(\theta_t^i)\|^2 \mid \mathcal{F}_t\big] = \frac{1}{(t+1)^2}\sum_{k=0}^t \mathbb{E}\big[\|\nabla f_i(\theta_t^i) - \nabla l_i(\theta_t^i, x_k^i)\|^2 \mid \mathcal{F}_t\big] \le \frac{\kappa^2}{t+1}.$$
  However, $x_0^i, \dots, x_{t-1}^i$ enter $\psi_1^i, \dots, \psi_t^i$ and $\theta_1^i, \dots, \theta_t^i$, so these historical samples are generally measurable with respect to $\mathcal{F}_t$ rather than conditionally independent of $\mathcal{F}_t$ (nor are the cross-terms between $k_1 \ne k_2$ conditionally zero). In particular, when $\psi_0^j = 0$, the quantizer satisfies $Q(\psi_0^j) = 0$ deterministically, so $\psi_1^0$ directly encodes $x_0^0$.
- **Formal counterexample**: `Papers.arxiv_2605_29845.erratum3_step3_cond_variance_counterexample` (`Papers/arxiv_2605_29845/JointWitness.lean`) constructs a genuine $2$-agent stochastic system (`m = 2`, `d = 1`, `Data = Bool`, $F(\theta) = \sqrt{1+\theta_0^2}-1$, $\kappa^2 = 3$) satisfying every assumption of Theorem 1 (`joint_nonvacuity_witness`), where at $t = 1$ on an event $E$ of probability $1/4$, $\mu\big[\|\nabla f_0(\theta_1^0) - \nabla f_1^0(\theta_1^0)\|^2 \mid \mathcal{F}_1\big] = \kappa^2 = 3 > \frac{3}{2} = \frac{\kappa^2}{t+1}$ a.s., and the inequality fails for *every* sub-$\sigma$-algebra $m_1$ making $\psi_1^0$ strongly measurable.
- **Formalization**: Theorem 1 (`theorem1_convergence`, `theorem1_part_a`, `theorem1_part_b`) remains valid and is proved without line 807 by establishing a uniform-in-ball empirical gradient concentration bound (`expected_sup_ball_onlineLocalGrad_sub_sq_le` and `summable_algoStepSize_mul_integral_ballGradErrorMajorant` in `GradientNet.lean` and `GradientConcentration.lean`) via an $\varepsilon$-net and Hoeffding's inequality on each bounded initialization event $E_K$.

### 4. Remark 2 pointwise convergence rates

- **Source location**: Remark 2 (`:365-367`), citing Eqs. `(38)`–`(40)` (at `:917`, `:921`, and `:925`).
- **Note**: Remark 2 claims that summability $\sum_{t=0}^\infty \|\psi_t^i - v_i\bar{\psi}_t\|^2 < \infty$, $\sum_{t=0}^\infty \|\theta_t^i - \bar{\theta}_t\|^2 < \infty$, and $\sum_{t=0}^\infty \lambda_t \|\nabla F(\bar{\theta}_t)\|^2 < \infty$ a.s. implies the pointwise decay rates $\mathcal{O}(1/t)$, $\mathcal{O}(1/t)$, and $\mathcal{O}(1/t^{1-\nu})$. Summability of a nonnegative sequence $(a_t)$ (respectively $(\lambda_t a_t)$) does not imply a pointwise bound $a_t \le C / t$ (respectively $a_t \le C / t^{1-\nu}$), since sparse spikes can exceed any $C / t$ infinitely often.
- **Formal counterexamples**: `Papers.arxiv_2605_29845.erratum4_summable_not_pointwise_rate` and `Papers.arxiv_2605_29845.erratum4_weighted_summable_not_pointwise_rate` (`Papers/arxiv_2605_29845/ConvergenceRates.lean`) exhibit summable nonnegative sequences exceeding $C / t$ and $C / t^{1-\nu}$ infinitely often for every $C \in \mathbb{R}$.
- **Formalization**: `remark2_convergence_rates` (`ConvergenceRates.lean`) formalizes the valid $\mathcal{O}(1/t)$ and $\mathcal{O}(1/t^{1-\nu})$ running-minimum and Cesàro-average convergence rates independent of the quantization stepsize $d_0$.

### 5. Lemma 5 printed prefactor $\Xi$

- **Source location**: Lemma 5 (`:391-395`).
- **Note**: Lemma 5 prints $\Xi = \big(\frac{4n}{e \ln(2/(2-\varkappa))}\big)^n \big(\frac{v_{T_1}(1-\varkappa)^{1-T_1}}{\eta_0} + \frac{2}{\varkappa}\big)$ and claims $v_t \le \Xi \eta_t$ for all $t \ge T_1$. At $T_1 = 0$ with $\varkappa \in (0, 1)$ close to $1$, the factor $(1-\varkappa)^{1-T_1} = 1 - \varkappa$ is close to $0$ (e.g., $1/100$ at $\varkappa = 99/100$), whereas for $n = 2$ and $\varkappa = 99/100$ the factor $\big(\frac{4n}{e \ln(2/(2-\varkappa))}\big)^n \approx 18.56 > 1$. Because their product $\big(\frac{4n}{e \ln(2/(2-\varkappa))}\big)^n (1-\varkappa)^{1-T_1} \approx 0.1856 < 1$, choosing $v_0$ sufficiently large makes $\Xi \eta_0 < v_0$, violating the base case $t = T_1 = 0$.
- **Formal counterexample**: `Papers.arxiv_2605_29845.lemma5_paper_const_counterexample` (`Papers/arxiv_2605_29845/StochasticSequences.lean`) refutes `lemma5PaperConst` at $T_1 = 0$, $t = 0$, $\varkappa = 99/100$, $n = 2$, $\eta_0 = 1$, $v_0 = 10^6$, and $v_{t+1} = 0$.
- **Formalization**: `lemma5RepairedConst` and `lemma5_linear_decay_bound` (`StochasticSequences.lean`) formalize the valid prefactor $\Xi'$ securing both the $t = T_1$ base step and the full decay $v_t \le \Xi' \eta_t$ for all $t \ge T_1$.

### 6. Theorem 2(2) sum limit and proof constants

- **Source location**: Theorem 2(2) (`:480`), Eq. `(20)` (`:537`), Eq. `(21)` (`:542`), Eq. `(22)` (`:549`), and `C_2` (`:559-560`).
- **Note**:
  1. Line 480 writes the finite upper limit $\sum_{t=0}^{T-1} \frac{C_3(C_z+C_0)}{(t+1)^{1+\nu-\varsigma^i}}$ instead of the infinite series $\sum_{t=0}^{\infty} \frac{C_3(C_z+C_0)}{(t+1)^{1+\nu-\varsigma^i}}$. Specifically, taking $T = 1$ with $d_0^i = C_{\mathrm{sens}}$ satisfies the printed finite-sum inequality while making the infinite-horizon privacy-loss upper bound $\delta_{\mathrm{inf}} > 1$ (`erratum6_finite_sum_T1_delta_gt_one`), whereas taking $T = 0$ with $d_0^i = 1/4$ (where the empty sum is $0 \le d_0^i$) gives a concrete counterexample that violates $(0, \delta)$-LDP for every $\delta < 1$ (`erratum6_finite_sum_T0_counterexample`).
  2. Line 537 prints $\sqrt{n}$ instead of $\sqrt{d}$ for the $\ell_1$-to-$\ell_2$ norm conversion in $\mathbb{R}^d$; line 542 omits the factor $t$ in $\frac{\sqrt{d} L C_z P_z^t (t\lambda_t)}{t+1}$ (restored at line 549); lines 559–560 define $C_2$ using only the index $T_0$ rather than taking $\max_{0 \le t \le T_0}$ across the finite prefix $t < T_0$.
- **Formal counterexamples**: `Papers.arxiv_2605_29845.erratum6_finite_sum_T1_delta_gt_one` and `Papers.arxiv_2605_29845.erratum6_finite_sum_T0_counterexample` (`Papers/arxiv_2605_29845/PrivacyAnalysis.lean`).
- **Formalization**: `theorem2_infinite_horizon_ldp` and `theorem2SensConst` (`PrivacyAnalysis.lean`) use the infinite sum $\sum_{t=0}^\infty$, the dimension factor $\sqrt{d}$, the amended Lemma 5 constant, and the maximum over all $0 \le t \le T_0$.

## Source & Attribution

- **Title**: *Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic Optimization*
- **Author(s)**: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui Wu
- **Copyright**: Copyright © 2026 Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29845 (`arXiv:2605.29845v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2605_29845` are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` canonical carriers.

- **Formalized theoretical results**: Equations `(1)`–`(6)`, Assumptions 1–4, Definitions 1–4, dynamic stochastic quantizer `(3)`, Algorithm 1 (`algorithm1`, `(4)`), Lemmas 1–6, Theorem 1(a)–(b), Theorem 2(1)–(2), Remarks 1–4, a joint non-vacuity stochastic witness (`joint_nonvacuity_witness`), and formal counterexamples with amended statements where the source text contains errors (see `## Formalization Notes`).
- **Source repairs and side conditions**: As documented in `## Formalization Notes`, Lemma 4 and Theorems 1–2 require positivity of the normalized left Perron eigenvector (`HasPositiveLeftEigenvector R`), Definition 1 aggregates row-space ($\mathbb{R}^m$) column norms, Theorem 1 is proved via a uniform-in-ball Hoeffding gradient bound on bounded initialization events rather than Appendix Step III line 807, Remark 2 establishes running-minimum and Cesàro rates rather than pointwise decay, Lemma 5 uses the amended constant `lemma5RepairedConst`, and Theorem 2(2) requires the infinite-horizon series $\sum_{t=0}^\infty$ with corrected intermediate constants.
- **Empirical benchmark section**: Section 5 (`Numerical Experiments` on Mushrooms, MNIST, and BNCI2014001) and its simulation plots (`network.eps`, `mushrooms_acc.eps`, `mushrooms_delta.eps`, `mnist_acc.eps`, `idlg.eps`, `EEG_acc.eps`, `EEG_idlg.eps`) present experimental evaluations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2605_29845.lean`: Top-level umbrella importing all 16 leaf modules.
- `Papers/arxiv_2605_29845/Defs.lean`: Distributed stochastic/online objectives `(1)`–`(2)`, Assumptions 1–4 (`HasOptimalAndBoundedLevelSets`, `HasBoundedVarianceLipschitzGrad`, `HasBoundedGradL1`, `HasSpanningTreeWeights`, `HasPositiveLeftEigenvector`), Definitions 1–3 (`matrixVecNorm`, `IsAdjacentDataset`, `IsZeroDeltaLDP`, `IsFiniteZeroDeltaLDP`), dynamic quantizer `(3)`, and Algorithm 1 (`IsValidAlgoParams`, `eigenvectorTracker`, `IsAlgoTrajectory`, `IsAlgoStochasticProcess`).
- `Papers/arxiv_2605_29845/StochasticSequences.lean`: Lemma 1 (`lemma1_almostSupermartingale_tendsto_zero`), Lemma 2 (`lemma2_vec_almostSupermartingale`), amended Lemma 5 (`lemma5RepairedConst`, `lemma5_linear_decay_bound`), Lemma 5 printed-constant counterexample (`lemma5_paper_const_counterexample`), and polynomial stepsize summability APIs.
- `Papers/arxiv_2605_29845/GraphConsensus.lean`: Lemma 3 Perron vectors (`leftPerronVec`, `rightPerronVec`), deflated Lyapunov contractions (`lyapR`, `lyapC`, `rhoR`, `rhoC`), norm equivalence constants (`deltaR2`, `delta2R`, `deltaC2`, `delta2C`, `deltaRC`), Lemma 4 (`lemma4_eigenvectorTracker_inv_bound`), and Note 1 counterexample (`exists_hasSpanningTreeWeights_not_lemma4`).
- `Papers/arxiv_2605_29845/QuantizerMoments.lean`: Unbiasedness and variance/weighted-$L^2$ bounds for the quantizer measure, product layer conditional expectation bounds, and Remark 1 (`IsStronglyConnectedWeights`, `remark1_stronglyConnected_implies_assumption4_and_posEigenvector`).
- `Papers/arxiv_2605_29845/ConsensusNorms.lean`: Column-wise consensus matrix decompositions (`psiConsensusMat`, `thetaConsensusMat`), weighted Lyapunov squares (`psiLyapError`, `thetaLyapError`), and uniform tracker inverse bounds.
- `Papers/arxiv_2605_29845/ConsensusCondExp.lean`: Measurability, $L^2$-integrability, cross-term conditional expectation vanishing, and single-step Lyapunov conditional contraction.
- `Papers/arxiv_2605_29845/ConvergenceSteps.lean`: Appendix Steps I–II (`step1_psi_consensus_condExp`, `step1_psi_consensus_tendsto_zero`, `step2_theta_consensus_condExp`, `step2_theta_consensus_tendsto_zero`).
- `Papers/arxiv_2605_29845/GradientNet.lean`: Bounded empirical gradient error majorants and finite covering nets (`ballNet`, `card_ballNet_le`) on compact balls.
- `Papers/arxiv_2605_29845/GradientConcentration.lean`: Uniform-in-ball empirical gradient concentration (`expected_sup_ball_onlineLocalGrad_sub_sq_le`, `summable_algoStepSize_mul_integral_ballGradErrorMajorant`).
- `Papers/arxiv_2605_29845/ConvergenceDescent.lean`: Appendix Step III pathwise smoothness descent on $\bar{\theta}_t$ and bounded-initialization ball growth bounds.
- `Papers/arxiv_2605_29845/ConvergenceInitBall.lean`: Appendix Step IV coupled vector supermartingale contraction and almost-sure convergence on bounded initialization events (`theorem1_on_init_ball`).
- `Papers/arxiv_2605_29845/ConvergenceAnalysis.lean`: Full Theorem 1 convergence (`theorem1_convergence`, `theorem1_part_a`, `theorem1_part_b`) by exhausting bounded initialization events.
- `Papers/arxiv_2605_29845/ConvergenceRates.lean`: Remark 2 running-minimum and Cesàro convergence rates (`remark2_convergence_rates`) and Note 4 counterexamples (`erratum4_summable_not_pointwise_rate`, `erratum4_weighted_summable_not_pointwise_rate`).
- `Papers/arxiv_2605_29845/PrivacyComposition.lean`: Lemma 6 quantizer TV bound (`lemma6_quantizer_tv_bound`), product-law indistinguishability, local trajectory definitions, Definition 4 finite-horizon sensitivity bounds, and finite-horizon privacy composition.
- `Papers/arxiv_2605_29845/PrivacyAnalysis.lean`: Theorem 2(1) (`theorem2_finite_horizon_ldp`), coupled sensitivity decay via amended Lemma 5, Theorem 2(2) (`theorem2_infinite_horizon_ldp`), Remarks 3–4 (`remark3_infinite_horizon_achievable_and_monotone`, `remark4_unified_dp_budget`), and Note 6 counterexamples (`erratum6_finite_sum_T1_delta_gt_one`, `erratum6_finite_sum_T0_counterexample`).
- `Papers/arxiv_2605_29845/JointWitness.lean`: Genuine $2$-agent non-vacuity stochastic model (`joint_nonvacuity_witness`) jointly satisfying all hypotheses and conclusions of Theorem 1, Theorem 2(1)–(2), and Remarks 1–4, plus the Note 3 Step III counterexample (`erratum3_step3_cond_variance_counterexample`).
