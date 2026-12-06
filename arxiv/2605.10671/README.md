# Natural Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework

Lean 4 formalization of `arXiv:2605.10671v1` inside `namespace Papers.arxiv_2605_10671`, verified
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or conditional conjecture hypotheses. All sound operator equivalences, monotonic
improvement lemmas, contractive recursions, asymptotic convergence, and finite-time geometric
convergence rates across discounted tabular MDPs, linear function approximation, and stochastic
shortest path (SSP) MDPs are proved (with three localized statement discrepancies repaired alongside
compiling counterexamples in `## Formalization Notes`), while Theorem 3 (,
`Paper.tex:292–296`) is formally refuted as literally stated for unrestarted constant-$\beta \in
(0, 1)$ Dual-Averaged Policy Iteration (see `## Refuted Key Results` and `## Formalization Notes`, together with
positive companions for epoch-reset DPI, classical PI, and gap-dependent termination).

## Formalization Notes

The core operator-theoretic framework, DSPI–NPG–PDA equivalences, monotonic policy improvement,
contractive recursions, asymptotic convergence, and finite-time geometric convergence rates across
Sections 2–5 and Appendices B–D of `arXiv:2605.10671v1` (`Paper.tex`)
hold under standard Lean axioms. During formalization, we formally refuted one headline claim as
literally stated (Theorem 3, , for unrestarted constant-$\beta \in
(0, 1)$ DPI; Item 2 below, with positive companions for epoch-reset DPI and gap-dependent
termination) and recorded three localized statement discrepancies (Items 1, 3, and 4 below), each
verified under standard Lean axioms by a concrete counterexample satisfying all standing assumptions
of the paper in `Papers/arxiv_2605_10671/Counterexamples.lean`:

1. **Off-by-one exponent shift in the DSPI and NPG iteration-complexity corollaries**
   (`Paper.tex:247–249`, unlabeled Corollary after , and `Paper.tex:271–273`,
   Corollary ):
   - *Source statement*: For $\beta_0 = 1$, $\beta_k = 1/2$ ($k \ge 1$), and $\tau \nu_{\max} \le 1$
     (respectively $\alpha_0 = \log m$, $\alpha_k = \log(m) \cdot 2^{k-1}$ in NPG),
     $\|V^* - V^{\pi_k}\|_\infty \le \epsilon$ whenever
     $k \ge 2(1 - \gamma)^{-1} \log(\epsilon^{-1}(1 - \gamma)^{-1})$.
   - *Discrepancy*: Theorems `\ref{thm:DSPI}`(2) and `\ref{thm:NPG}` bound $\|V^* - V^{\pi_k}\|_\infty$
     by $(1 - (1 - \gamma)/2)^{k - 1} (1 - \gamma)^{-1}$, whose exponent is $k - 1$ rather than $k$.
     At $k = 1$, the condition $1 \ge 2(1 - \gamma)^{-1} \log(\epsilon^{-1}(1 - \gamma)^{-1})$
     permits $\epsilon < \|V^* - V^{\pi_1}\|_\infty$ both for bounded non-negative concave
     regularizers $\nu$ and for standard NPG with Shannon entropy $\nu = h$.
   - *Counterexamples & adjusted formulations*: Verified on genuine discounted MDPs in
     `Counterexamples.lean` (`counterexample_dspi_complexity_off_by_one` for concave $\nu$ on
     $|S| = |A| = 2$, and `counterexample_npg_complexity_off_by_one` for NPG with Shannon entropy
     on $|S| = 2, |A| = 1296$). Adding $1$ to the threshold,
     $k \ge 1 + 2(1 - \gamma)^{-1} \log(\epsilon^{-1}(1 - \gamma)^{-1})$, yields
     $\|V^* - V^{\pi_k}\|_\infty \le \epsilon$ for all $k \in \mathbb{N}$
     (`dspi_iteration_complexity` and `npg_iteration_complexity` in `DiscountedConvergence.lean`).

2. **Refutation of strongly polynomial termination for unrestarted Dual-Averaged Policy Iteration
   and boundary guard in Lemma **
   (`Paper.tex:292–296`, Theorem 3 / , and `Paper.tex:745–748,
   801–806`, Lemma  and proof of Theorem
   `\ref{thm:strong_polynomial}`):
   - *Source statement*: Unrestarted deterministic DPI with $\beta_0 = 1$ and
     $\beta_k \equiv \beta \in (0, 1)$ ($k \ge 1$) terminates with an optimal policy after at most
     $n(m - 1)\lceil \beta^{-1}(1 - \gamma)^{-1} \log(2(1 - \gamma)^{-1}) \rceil$ iterations, and
     Lemma `\ref{le:DPI_certificate_decrease}` states the strict inequality
     $\|Q^* - \mathcal{H}^{\pi_k}(Q^*)\|_\infty < \|Q^* - \mathcal{H}^{\pi_0}(Q^*)\|_\infty$ for
     all $k \ge k^*$ without excluding an already-optimal initial policy $\pi_0$.
   - *Discrepancy*: First, if $\pi_0$ is already optimal, both Bellman residuals vanish so strict
     inequality $0 < 0$ does not hold. Second, in the proof (`Paper.tex:805–806`), Lemma
     `\ref{le:DPI_certificate_decrease}` is re-applied across consecutive blocks of $k^*$
     iterations as though $\bar{Q}$ were reset to $Q^{\pi_{j k^*}}$ at the start of each block.
     Without resetting $\bar{Q}$, the running average $\bar{Q}_k$ retains weight $(1 - \beta)^{k-1}$
     on initial $Q$-values, which can delay switching a downstream state whose optimal action has an
     arbitrarily small reward advantage $\epsilon > 0$ for $\Omega(\log(1/\epsilon))$ iterations,
     precluding any reward-independent (strongly polynomial) iteration bound for unrestarted DPI
     when $\beta \in (0, 1)$. No downstream claim in `arXiv:2605.10671v1` depends on Theorem 3.
   - *Formal refutations & positive companions*: Under standard Lean axioms only,
     `Counterexamples.lean` proves on $S = \mathrm{Bool}$, $A = \mathrm{Bool}$ ($n = m = 2$,
     $\gamma = 1/2$, $\beta = 1/2$) that for every $K \in \mathbb{N}$ there is a valid
     $[0, 1]$-valued reward function under which every deterministic DPI sequence starting at
     `detPolicy (fun _ ↦ true)` remains strictly suboptimal through $k \le K + 1$
     (`Papers.arxiv_2605_10671.counterexample_unrestarted_dpi_arbitrary_horizon` and
     `Papers.arxiv_2605_10671.counterexample_unrestarted_dpi_strong_polynomial`, accompanied by
     the standing-hypothesis non-vacuity witness
     `Papers.arxiv_2605_10671.exists_nontrivial_unrestarted_dpi_witness` in `Witnesses.lean`),
     and records the $\pi_0$-optimal equality case of Lemma `\ref{le:DPI_certificate_decrease}`
     (`counterexample_dpi_certificate_optimal_init`). `DualAveragedPI.lean` proves:
     (a) `dpi_certificate_strict_decrease` under the sharp condition
     $\mathcal{H}^{\pi_0}(Q^*) \ne Q^*$;
     (b) unconditional finite termination `Papers.arxiv_2605_10671.dpi_eventually_optimal` and
     explicit action-gap bound `Papers.arxiv_2605_10671.dpi_gap_termination` for unrestarted DPI;
     and
     (c) the exact strongly polynomial $|S|(|A| - 1) k^*$ termination bound
     `Papers.arxiv_2605_10671.epochResetDPI_strong_polynomial` when $\bar{Q}$ is reset every
     $k^*$ iterations (witnessed by
     `Papers.arxiv_2605_10671.exists_nontrivial_epochResetDPI_witness` in `Witnesses.lean`, and
     coinciding with unrestarted DPI at $\beta = 1$,
     `Papers.arxiv_2605_10671.pi_strong_polynomial`).

3. **Bellman-operator vs. statewise greedy update at zero-incoming-probability states**
   (`Paper.tex:508–510`, Theorem , `Paper.tex:625`, Lemma (1),
   and `Paper.tex:1262–1264`, Proposition ):
   - *Source statement*: Policy Iteration defined solely via the operator equation
     $\mathcal{H}^{\pi_{k+1}}(Q^{\pi_k}) = \mathcal{H}(Q^{\pi_k})$ (`\eqref{algo:PI:Bellman}`)
     satisfies $\|V^* - V^{\pi_k}\|_\infty \le \gamma^k \|V^* - V^{\pi_0}\|_\infty$; analogously,
     Proposition `\ref{prop:equivalence_SSP}` states policy-sequence identity for Algorithm
     `\ref{alg:DSPI_SSP}` without specifying the explicit statewise argmax implementation
     `\eqref{eq:DSPI_SSP_explicit}` (unlike Proposition `\ref{prop:equivalence}` in the main text,
     which explicitly specifies `\eqref{eq:DSPI_explicit}`).
   - *Discrepancy*: Because $[\mathcal{H}^\pi(Q)](s, a)$ and $[\widetilde{\mathcal{H}}_\eta^\pi(Q)](s, a)$
     weight $\pi(s')$ by incoming transition probabilities $p(s' \mid s, a)$, if a state $s'$ has
     $p(s' \mid s, a) = 0$ for all $(s, a)$, the operator equation places no constraint on
     $\pi_{k+1}(s')$, allowing $\pi_{k+1}(s')$ to remain suboptimal in $V^{\pi_{k+1}}(s')$ or differ
     from the Gibbs policy at $s'$.
   - *Counterexamples & adjusted formulations*: Verified on concrete 2-state discounted and 3-state SSP MDPs
     in `Counterexamples.lean` (`counterexample_isPIBellman_unreachable` and
     `counterexample_isSSPDSPIBellman_unreachable`). Both results hold unconditionally under the
     paper's explicit statewise argmax updates (`norm_vStar_sub_vFunc_le_of_isPIExplicit`,
     `dspi_translation_vFunc`, `eq_of_isSSPDSPIExplicit_shannon_of_isSSPNPG`) and under the
     operator formulation whenever every state has positive incoming transition probability
     (`norm_vStar_sub_vFunc_le_of_isPIBellman_reachable`,
     `eq_of_isSSPDSPIBellman_shannon_of_isSSPNPG_reachable`).

4. **Equality at $Q^* = Q^{\pi_0}$ in the proof display of Corollary **
   (`Paper.tex:1411`):
   - *Source statement*: The statement of Corollary `\ref{coro:norm-equiv}`
     ($(1 - \kappa)\|Q\|_\infty \le \|Q\|_\xi \le \|Q\|_\infty$) uses non-strict inequalities and
     holds for all $Q \in \mathbb{R}^{mn}$ (`one_sub_mul_norm_le_weightedNorm` and
     `weightedNorm_le_norm`), whereas line 1411 in its proof writes strict inequality
     $\|Q^* - Q^{\pi_0}\|_\xi < \|Q^* - Q^{\pi_0}\|_\infty$, which becomes $0 = 0$ when $\pi_0$ is
     optimal (`counterexample_weightedNorm_strict_lt_at_optimal` in `Counterexamples.lean`); strict
     inequality holds whenever $Q \ne 0$.

## Source & Attribution

- **Title**: *Natural Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework*
- **Author(s)**: Phalguni Nanda, Zaiwei Chen
- **Copyright**: Copyright © 2026 Phalguni Nanda, Zaiwei Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10671 (`arXiv:2605.10671v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3 (, `Paper.tex:292–296`, `arXiv:2605.10671v1`)**:
  The paper claims that unrestarted deterministic Dual-Averaged Policy Iteration (Algorithm
  `\ref{alg:DSPI}` with $\nu \equiv 0$, $\beta_0 = 1$, and constant $\beta_k \equiv \beta \in
  (0, 1)$ for $k \ge 1$) terminates with an optimal policy in at most
  $n(m - 1)\lceil \beta^{-1}(1 - \gamma)^{-1} \log(2(1 - \gamma)^{-1}) \rceil$ iterations. Because
  the unreset running average $\bar{Q}_k$ retains weight $(1 - \beta)^{k - 1}$ on initial
  $Q$-values, switching a downstream state whose optimal action has small reward advantage
  $\epsilon > 0$ can be delayed for $\Omega(\log(1/\epsilon))$ iterations, ruling out any
  reward-independent strongly polynomial bound for unrestarted $\beta \in (0, 1)$.
  Formalized as public standard-Lean-axioms-only disproof theorems
  `Papers.arxiv_2605_10671.counterexample_unrestarted_dpi_strong_polynomial` and
  `Papers.arxiv_2605_10671.counterexample_unrestarted_dpi_arbitrary_horizon` in
  `Papers/arxiv_2605_10671/Counterexamples.lean` (with standing-hypothesis non-vacuity witness
  `Papers.arxiv_2605_10671.exists_nontrivial_unrestarted_dpi_witness` in
  `Papers/arxiv_2605_10671/Witnesses.lean`; see `## Formalization Notes`, Item 2).
  Downstream results not formalized (depend on refuted Theorem 3): None (no downstream claim in
  `arXiv:2605.10671v1` depends on ). Positive companions proved in
  `Papers/arxiv_2605_10671/DualAveragedPI.lean`: gap-dependent finite termination for unrestarted
  DPI (`Papers.arxiv_2605_10671.dpi_gap_termination`,
  `Papers.arxiv_2605_10671.dpi_eventually_optimal`), strongly polynomial $|S|(|A| - 1) k^*$
  termination when $\bar{Q}$ is reset every $k^*$ iterations
  (`Papers.arxiv_2605_10671.epochResetDPI_strong_polynomial`, with non-vacuity witness
  `Papers.arxiv_2605_10671.exists_nontrivial_epochResetDPI_witness` in
  `Papers/arxiv_2605_10671/Witnesses.lean`), and classical Policy Iteration at $\beta = 1$
  (`Papers.arxiv_2605_10671.pi_strong_polynomial`).

## Mathematical Scope

All sound mathematical definitions, algorithms, propositions, lemmas, theorems, and corollaries of
`arXiv:2605.10671v1` (Sections 2–5 and Appendices B–D; Appendix A is a literature comparison table
with no mathematical claims) are formalized under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`PMF`, `TauCeti.Probability.markovChainLaw`,
`ProbabilityTheory.randPolicyValue`, `ProbabilityTheory.optValue`, `ProbabilityTheory.gibbsPMF`,
`ProbabilityTheory.stateOccupancy`, `InformationTheory.pmfShannonEntropyReal`, and
`Matrix.IsLeastSquaresSol`), with three localized statement discrepancies repaired alongside
compiling counterexamples in `## Formalization Notes` and Theorem 3 formally
refuted as noted above:

1. **Discounted Tabular MDPs, Smoothed Bellman Operators & Equivalence** (`DiscountedMDP.lean`):
   - Trajectory-series equivalence (`trajQFunc_eq_qFunc`), $Q$-Bellman operators (`bellmanQ`,
     `optBellmanQ`), Policy Iteration (`IsPIBellman`, `IsPIExplicit`, `pi_qFunc_mono`,
     `norm_vStar_sub_vFunc_le_of_isPIExplicit`,
     `norm_vStar_sub_vFunc_le_of_isPIBellman_reachable`), smoothed Bellman operators
     (`smoothBellmanQ`, `smoothOptBellmanQ`) with contraction and monotonicity, DSPI
     (`IsDSPIBellman`, `IsDSPIExplicit`), NPG (`IsNPG`, `npgSeq`), PDA (`IsPDA`), and exact
     DSPI–NPG–PDA equivalence (`isDSPIExplicit_of_isNPG`, `isNPG_of_isDSPIExplicit_shannon`,
     `eq_of_isDSPIExplicit_shannon_of_isNPG`, `isDSPIExplicit_of_isPDA`).
2. **Convergence of Tabular DSPI, NPG, and PDA** (`DiscountedConvergence.lean`):
   - Componentwise monotonic policy improvement (`dspi_qFunc_mono`), contractive recursion
     (`dspi_contraction_recursion`, `dspi_barQ_gap`), value-gap translation
     (`dspi_translation_vFunc`, `dspi_translation_init`), asymptotic convergence under non-summable
     stepsizes (`dspi_asymptotic_convergence`), global geometric convergence
     (`dspi_geometric_convergence`, `npg_geometric_convergence`, `pda_geometric_convergence`), and
     repaired iteration complexity bounds (`dspi_iteration_complexity`,
     `npg_iteration_complexity`).
3. **Dual-Averaged Policy Iteration & Finite Termination** (`DualAveragedPI.lean`):
   - Deterministic DPI (`IsDPIBellman`, `IsDPIExplicit`, `dpiSeq`), Bellman-residual certificate
     and geometric decrease (`dpi_certificate`, `dpi_certificate_bound`,
     `dpi_certificate_strict_decrease`), gap-dependent finite termination of unrestarted DPI
     (`dpi_gap_termination`, `dpi_eventually_optimal`), and strongly polynomial
     $|S|(|A| - 1) k^*$ finite termination of epoch-reset DPI (`epochResetDPI_strong_polynomial`)
     and classical Policy Iteration (`pi_strong_polynomial`).
4. **Linear Function Approximation** (`LinearApprox.lean`):
   - Log-linear policy parameterization (`linEval`, `logLinearPolicy`), discounted state visitation
     distribution (`visitationDist`, `visitationDist_pos`), weighted least-squares regression and
     Moore–Penrose minimizers (`lfaRegressionLoss`, `IsLFARegressionMin`, `lfaMinWeight`,
     `eq_of_isLFARegressionMin`), DSPI–NPG equivalence under linear function approximation with
     linearly independent features and full-support initial distribution
     (`isDSPILFAExplicit_of_isQNPG`, `eq_of_isDSPILFAExplicit_shannon_of_isQNPG`), almost-monotonic
     improvement (`lfa_qFunc_almost_mono`), surrogate domination (`lfaWbar_le_qFunc_add_delta`),
     almost contractive recursion (`norm_qStar_sub_lfaWbar_succ_le`), translation bounds, and
     finite-time geometric convergence up to $2\epsilon / (\beta(1 - \gamma)^2)$
     (`norm_vStar_sub_vFunc_le_of_isDSPILFAAlg`, `norm_vStar_sub_vFunc_le_of_isQNPG`,
     `norm_vStar_sub_vFunc_le_xi_add_of_isQNPG`).
5. **Stochastic Shortest Path MDPs** (`SSPOperators.lean`, `SSPQSeries.lean`,
   `SSPWeightedNorm.lean`, `SSPConvergence.lean`):
   - Absorbing terminal state model (`NonTerm`, `IsSSP`), Markov chain laws and substochastic
     matrices (`sspSubMatrix`, `IsProper`, `AllProper`, `isProper_iff_pow_sum_lt_one`), trajectory
     series summability and Bellman fixed-point uniqueness (`sspBellmanQ_sspQFunc`,
     `sspQFunc_unique`), Bertsekas–Tsitsiklis weighted supremum-norm contraction
     (`exists_weighted_contraction`), optimal values (`sspQStar`, `sspVStar`), norm equivalence
     (`one_sub_mul_norm_le_weightedNorm`, `weightedNorm_le_norm`), smoothed-field bound
     (`sspSmoothField_le`), SSP DSPI–NPG equivalence (`eq_of_isSSPDSPIExplicit_shannon_of_isSSPNPG`),
     monotonic improvement (`ssp_dspi_qFunc_mono`), global geometric convergence and iteration
     complexity (`ssp_dspi_geometric_convergence`, `ssp_npg_geometric_convergence`,
     `ssp_dspi_iteration_complexity`, `ssp_npg_iteration_complexity`), and properness preservation
     and monotonic improvement under the weaker initial-proper assumption
     (`isProper_of_sspQFunc_le_sspBellmanQ`, `ssp_dspi_proper_and_mono_of_weak`).
6. **Counterexamples, Refutations & Non-Vacuity Witnesses** (`Counterexamples.lean`,
   `Witnesses.lean`):
   - Genuine-carrier counterexamples and formal refutations accompanying `## Formalization Notes`
     (`Counterexamples.lean`), together with non-degenerate multi-state, multi-action witnesses
     jointly inhabiting the discounted tabular, epoch-reset DPI, linear function approximation, and
     SSP hypothesis bundles (`Witnesses.lean`).

## Module Overview

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2605_10671.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv_2605_10671/DiscountedMDP.lean` | Discounted MDP model, smoothed Bellman operators, DSPI/NPG/PDA equivalence |
| `Papers/arxiv_2605_10671/DiscountedConvergence.lean` | Monotonic improvement, contractive recursion, asymptotic and geometric convergence |
| `Papers/arxiv_2605_10671/DualAveragedPI.lean` | Deterministic DPI certificates, gap termination, and epoch-reset strongly polynomial bound |
| `Papers/arxiv_2605_10671/LinearApprox.lean` | Log-linear NPG, visitation least-squares, and DSPI-LFA finite-time analysis |
| `Papers/arxiv_2605_10671/SSPOperators.lean` | SSP MDP model, proper policies, and SSP Bellman and smoothed Bellman operators |
| `Papers/arxiv_2605_10671/SSPQSeries.lean` | Trajectory reward/cost series summability and $Q^\pi$ Bellman fixed-point uniqueness |
| `Papers/arxiv_2605_10671/SSPWeightedNorm.lean` | Bertsekas–Tsitsiklis weighted contraction, $Q^*$/$V^*$, norm equivalence, and $g$ bound |
| `Papers/arxiv_2605_10671/SSPConvergence.lean` | SSP DSPI/NPG equivalence, geometric convergence, and weak initial-proper monotonicity |
| `Papers/arxiv_2605_10671/Counterexamples.lean` | Genuine-carrier counterexamples and refutations accompanying `## Formalization Notes` |
| `Papers/arxiv_2605_10671/Witnesses.lean` | Intended-domain non-vacuity witnesses across tabular, DPI, LFA, and SSP settings |
| `## Formalization Notes` | Formalization notes, refuted Theorem 3, and repaired discrepancies with Lean pointers |
