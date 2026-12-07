# Subspace Optimization for Efficient Federated Learning under Heterogeneous Data (`arXiv:2604.25467v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical statement and proof discrepancies observed in *Subspace Optimization for Efficient Federated Learning under Heterogeneous Data* (`arXiv:2604.25467v1`) during Lean 4 formalization. All disproofs and non-vacuity witnesses are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Refutation.lean`](Papers/arxiv_2604_25467/Refutation.lean), without introducing conditional workarounds for broken convergence bounds.

### 1. Theorem 1 (`thm:convergence`, `theory.tex:1020`, `arXiv:2604.25467v1`) and Corollary 1 (`eq:corollary_harmonic_refined_main_bound`, `theory.tex:1306`, `arXiv:2604.25467v1`)

- **Compiled claims**: Under Assumptions `ass:A1`–`ass:A3` and stepsize constraints (1)–(4) (`theory.tex:1023-1028`), Theorem 1 (`eq:thm_convergence_statement`, `theory.tex:1030-1036`) asserts
  $$\min_{0 \le t < T} \mathbb{E}\|\nabla F(x^t)\|^2 \le \frac{8(\Delta_F + \mathcal{C}_0)}{\rho \tilde{\eta} T} + \frac{4 L \sigma^2 \tilde{\eta}}{\rho N K} + \frac{8000 L^2 K \eta_l^2 \sigma^2}{\rho}.$$
  Corollary 1 (`eq:corollary_harmonic_refined_main_bound`, `theory.tex:1306-1340`) specializes $\eta_l$ (`eq:eta_l_refined_choice`), $\tilde{\eta}$ (`eq:def_harmonic_tilde_eta_refined`), and $\eta_g = \tilde{\eta}/(\eta_l K)$ (`eq:eta0_eta1_explicit_defs`) to deduce
  $$\min_{0 \le t < T} \mathbb{E}\|\nabla F(x^t)\|^2 \le \frac{112 L}{\rho^2} \frac{\Delta_F + \mathcal{C}_0}{T} + \frac{8\sqrt{2}}{\rho} \frac{\sigma}{\sqrt{N K T}} \sqrt{L(\Delta_F + \mathcal{C}_0)}.$$
- **Note**: In Step 7 of Theorem 1's proof (`theory.tex:1264-1266`), the Lyapunov potential is $\Phi_t = F(x^t) - F^* + M \mathcal{C}_t$ with $M := 72 L^2 \tilde{\eta} K^3 \eta_l^2 / \rho$ (`eq:M_choice_tightened`, `theory.tex:1210`), and the text states that $\Phi_0 \le \Delta_F + \mathcal{C}_0$ holds up to a numerical factor absorbed into $8$. However, when $L \ll 1$, Stepsize Conditions (1)–(4) and Corollary 1's formulas allow $\tilde{\eta} = \Theta(L^{-1})$ and $\eta_l = \Theta(L^{-1})$, so $M = 72 L^2 \tilde{\eta} K^3 \eta_l^2 / \rho$ scales as $\Theta(L^{-1})$ rather than $O(1)$. Because $\Delta_F + \mathcal{C}_0$ can simultaneously satisfy $L(\Delta_F + \mathcal{C}_0) \approx 1$ while $M \mathcal{C}_0$ scales as $L^{-1} \mathcal{C}_0$, $\Phi_0$ is not bounded by a universal constant multiple of $\Delta_F + \mathcal{C}_0$.
- **Formal disproof and non-vacuity (`Papers.arxiv_2604_25467.Refutation`)**:
  - `Papers.arxiv_2604_25467.standing_assumptions_inhabited` constructs an explicit 2-dimensional, 2-client instance ($d = 2, r = 1, N = 2, K = 2, T = 1200, L = 2^{-6000}, b = 2^{2500}, \sigma = 1, F^* = 0$) with client objectives $F_0(x) = \frac{L}{2}\|x\|^2 + b x_0$, $F_1(x) = -b x_0$, symmetric Rademacher gradient noise $\pm e_0$, uniform random coordinate projectors $P_t \in \{e_0^\top, e_1^\top\}$, $x^0 = (2/L)e_0$, and $c_0^0 = c_1^0 = c^0 = 0$, verifying Assumptions `ass:A1`–`ass:A3`, full round and cross-round independence, `IsGLB (Set.range (globalObjective F)) 0`, $c^0 = \frac{1}{2}(c_0^0 + c_1^0)$, positive stepsizes $0 < \eta_l, \eta_g$, and nonzero initial gradient $\nabla F(x^0) = e_0$.
  - Under Corollary 1's exact harmonic stepsize definitions (`eq:eta_l_refined_choice`, `eq:def_harmonic_tilde_eta_refined`, `eq:eta0_eta1_explicit_defs`), all four constraints of Theorem 1 hold, yet $\mathbb{E}\|\nabla F(x^0)\|^2 = 1$ and $\mathbb{E}\|\nabla F(x^t)\|^2 \ge 2^{3764} > 1$ for $1 \le t < 1200$ while Theorem 1's right-hand side is $< 0.63 < 1$ and Corollary 1's right-hand side is $< 0.71 < 1$.
  - `Papers.arxiv_2604_25467.refute_thm_convergence` and `Papers.arxiv_2604_25467.refute_cor_harmonic` formally refute the literal universally quantified claims of Theorem 1 and Corollary 1 under standard Lean axioms. Both positive convergence theorems (which depend directly on this unrepairable Step 7 bound) are therefore omitted; no other downstream claims depend on Theorem 1, and Corollary 1 is the final theoretical result of `theory.tex`.

### 2. Mixed-Term Orthogonality Step in Lemma 3 (`theory.tex:529-542`, `arXiv:2604.25467v1`)

- **Compiled proof claim**: In bounding $\mathbb{E}[T_2]$ within the proof of Lemma 3 (`lemma:one_round_progress`, `theory.tex:529-542`), the text states that
  $$\mathbb{E}\langle \mathcal{P}_t \bar{g}_t, \mathcal{P}_t \bar{\xi}_t \rangle = \frac{1}{NK} \sum_{i=1}^N \sum_{k=0}^{K-1} \mathbb{E}\Bigl[\big\langle \mathcal{P}_t \bar{g}_t, \mathcal{P}_t \, \mathbb{E}[\xi_i^{t,k} \mid \mathcal{F}_{t,i,k}] \big\rangle\Bigr] = 0.$$
- **Note**: Here $\bar{g}_t = \frac{1}{NK} \sum_{i=1}^N \sum_{k=0}^{K-1} \nabla F_i(y_i^{t,k})$ averages the full gradients across *all* local steps $k = 0, \dots, K - 1$. Whenever $K \ge 2$, the later iterates $y_i^{t,k}$ for $k > m$ depend on the earlier stochastic gradient noise $\xi_i^{t,m}$, so $\bar{g}_t$ is not $\mathcal{F}_{t,i,m}$-measurable and cannot be factored outside the conditional expectation given $\mathcal{F}_{t,i,m}$.
- **Formal disproof and verified proof of Lemma 3**:
  - `Papers.arxiv_2604_25467.refute_lemma3_mixed_term_zero` proves under standard Lean axioms (even assuming all standing assumptions `ass:A1`–`ass:A3`, `IsGLB`, $c^t = \frac{1}{N}\sum_i c_i^t$, $\eta_l \le \frac{1}{2KL}$, and $4 L \tilde{\eta} \le 1$) that the round-0 mixed expectation on the counterexample instance equals $-L \eta_l / 32 < 0$.
  - The statement of Lemma 3 (`lemma:one_round_progress`, `theory.tex:279-299`) remains mathematically true and is proved unconditionally under standard Lean axioms in `Papers.arxiv_2604_25467.oneRoundProgress` via a two-regime proof handling $K L \eta_l \le 1$ (via `shifted_baillon_haddad` and cross-term cancellation in `OneRoundProgressRegime1.lean`) and $K L \eta_l > 1$ (via finite Bessel and discrete step lower bounds in `OneRoundProgressRegime2.lean` and `OneRoundProgress.lean`).

## Source & Attribution

- **Title**: *Subspace Optimization for Efficient Federated Learning under Heterogeneous Data*
- **Author(s)**: Shuchen Zhu, Zhengyang Huang, Yuqi Xu, Peijin Li
- **Copyright**: Copyright © 2026 Shuchen Zhu, Zhengyang Huang, Yuqi Xu, Peijin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25467 (`arXiv:2604.25467v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the theoretical development of Subspace-SCAFFOLD (SSF) from `arXiv:2604.25467v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized and proved**: all standing assumptions (`ass:A1`–`ass:A3`), subspace projection and backfill geometry, Algorithm 1 (`alg:ssf-method`), disjoint-block filtration measurability and $L^2$ propagation, **Lemma 1** (`lem:gradient_variance`), **Lemma 2** (`lemma:client_drift_subspace`), **Lemma 3** (`lemma:one_round_progress`, via a two-regime proof replacing the invalid orthogonality claim in `theory.tex:529-542`), **Lemma 4** (`lemma:control_variate`), and a joint standing-hypothesis non-vacuity witness (`Papers.arxiv_2604_25467.standing_assumptions_inhabited`).
- **Disproved and omitted as positive convergence bounds**: **Theorem 1** (`thm:convergence`, `theory.tex:1020`) and **Corollary 1** (`eq:corollary_harmonic_refined_main_bound`, `theory.tex:1306`) do not hold as stated (see [Formalization Notes](#formalization-notes) below); both are formally disproved under standard Lean axioms and omitted as positive convergence theorems rather than wrapped in extra hypotheses.
- **Additional scope notes**:
  - Algorithm 1 (`method.tex:67, 75, 100`) lists `clients S` alongside full-client sums $i = 0, \dots, N - 1$ and $\frac{1}{N}\sum_i$, matching the full-client participation setting ($S = N$, `Fin N`) analyzed throughout Section `sec:theory`.
  - `experiments.tex` (`sec:experiments`) and `conclusion.tex` report empirical evaluations and summary prose with no additional mathematical theorems beyond `sec:theory`.

## Module Map

- `Papers/arxiv_2604_25467.lean`: Umbrella export module for `Papers.arxiv_2604_25467`.
- `Papers/arxiv_2604_25467/Defs.lean`: Subspace ratio `ρ = r / d`, orthonormal projection operators `projMat`, `xProj`, `xRes`, `globalObjective`, `globalGrad`, and standing assumptions `HasClientLipschitzGrad` (`ass:A1`), `IsStochasticGradOracle` (`ass:A2`), and `IsRandomSubspaceProjector` (`ass:A3`).
- `Papers/arxiv_2604_25467/Algorithm.lean`: Algorithm 1 (`alg:ssf-method`) iterates (`localProjIterates`, `localFullIterates`, `localGrad`, `localNoise`, `nextXProj`, `nextX`, `nextClientCtrl`, `nextGlobCtrl`, `RoundState`, `ssfStep`, `ssfIterates`) and deterministic identities including `ssfIterates_ctrl_avg`.
- `Papers/arxiv_2604_25467/ProbAPI.lean`: Disjoint-block `blockSigma` measurability, prefix/leave-one-out independence (`indepFun_localFullIterates_prod_P_noise`), Fubini conditional zero-mean identities (`oracle_indep_facts`), and inductive $L^2$ propagation (`round_memLp_iterates`).
- `Papers/arxiv_2604_25467/GradientVariance.lean`: Lemma 1 (`lem:gradient_variance`, `lem_gradient_variance`) and Algorithm 1 noise-averaging variance bounds (`integral_norm_avgLocalNoise_sq`, `integral_norm_projMat_avgLocalNoise_sq`).
- `Papers/arxiv_2604_25467/ClientDrift.lean`: `clientDrift`, `avgProjectedDrift`, and Lemma 2 (`lemma:client_drift_subspace`, `clientDrift_bound`, `avgProjectedDrift_bound`, `avgProjectedDrift_bound_ctrl`).
- `Papers/arxiv_2604_25467/OneRoundProgressOrtho.lean`: Leave-one-out `blockSigma` orthogonality and cross-term expectation identities for Lemma 3.
- `Papers/arxiv_2604_25467/OneRoundProgressPrep.lean`: `shifted_baillon_haddad`, round $L^2$ preparation (`round_memLp_prep`), and degenerate `η̃ = 0` / `L = 0` boundary cases of Lemma 3.
- `Papers/arxiv_2604_25467/OneRoundProgressRegime1.lean`: Regime 1 ($K L \eta_l \le 1$) proof of Lemma 3 (`oneRoundProgress_regime1`).
- `Papers/arxiv_2604_25467/OneRoundProgressRegime2.lean`: Finite Bessel inequality (`finite_bessel_sq_le`), discrete step lower bound (`discrete_step_lower_bound`), and clientwise Regime 2 ($K L \eta_l > 1$) cross-term bound (`regime2_clientwise_cross_bound`).
- `Papers/arxiv_2604_25467/OneRoundProgress.lean`: Regime 2 completion and main Lemma 3 theorems (`oneRoundProgress`, `oneRoundProgress_of_inv`).
- `Papers/arxiv_2604_25467/ControlVariate.lean`: `ctrlError`, $L^2$ propagation across a round, model-movement bound (`modelMovement_bound`), and Lemma 4 (`lemma:control_variate`, `controlVariate_contraction`).
- `Papers/arxiv_2604_25467/Refutation.lean`: Concrete 2-dimensional, 2-client counterexample (`standing_assumptions_inhabited`) and formal disproofs `refute_thm_convergence`, `refute_cor_harmonic`, and `refute_lemma3_mixed_term_zero`.
- `## Formalization Notes`: Formal statement discrepancies and counterexample details.
