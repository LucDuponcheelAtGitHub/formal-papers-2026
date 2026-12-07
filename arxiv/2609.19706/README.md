# Optimal Strategies in a Sequential Contest with Failures (`arXiv:2609.19706`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Optimal Strategies in a Sequential Contest with Failures* by Alec Pannunzio, Ashley Shaffer, Gregory Shaver, and Shreyas Sundaram (`arXiv:2609.19706v1`, submitted 2026-09-17), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

Formalization notes for *Optimal Strategies in a Sequential Contest with Failures* (`arXiv:2609.19706v1`, compiled source main.tex, submitted 2026-09-17). Both items below concern edge cases in the intermediate lemmas of Section 3.2; Theorem 1, Theorem 2, and Corollary 1 remain valid across the entire parameter domain once the sharpened forms below are used.

### 1. Lemma 1 (`lma:x_thresh`, Equation (5) `eqn:u_two_x_thresh_w_alpha`): Missing Clamping Bound $\alpha \le 1 + \bar{c}_1$

- **Source location**: `main.tex`, lines 232–243 (Lemma 1, `lma:x_thresh`; Equation (5), `eqn:u_two_x_thresh_w_alpha`).
- **Note**: Lemma 1 states unconditionally that
  $$\bar{u}_2(x_{\mathrm{threshold}}) = 1 - \alpha\left(\frac{1 + \bar{c}_2}{1 + \bar{c}_1}\right),$$
  substituting $f_2(x_{\mathrm{threshold}}) = (x_{\mathrm{threshold}} / x_{2_{\max}})^r = \alpha / (1 + \bar{c}_1)$. However, by the failure-function definition (Equation (1), `eqn:failure function`, lines 84–91), $f_2(x)$ clamps to $1$ whenever $x \ge x_{2_{\max}}$. Since $x_{\mathrm{threshold}} > x_{2_{\max}}$ precisely when $\alpha > 1 + \bar{c}_1$, in that regime $f_2(x_{\mathrm{threshold}}) = 1$ and the actual normalized utility is $\bar{u}_2(x_{\mathrm{threshold}}) = -\bar{c}_2$. (The lemma's positivity equivalence $\bar{u}_2(x_{\mathrm{threshold}}) > 0 \iff \alpha < \frac{1 + \bar{c}_1}{1 + \bar{c}_2}$ remains unconditionally true because $-\bar{c}_2 \le 0$ and $\frac{1 + \bar{c}_1}{1 + \bar{c}_2} \le 1 + \bar{c}_1$.)
- **Lean repair & witness**:
  - `SequentialContest.normUtility2_xThreshold_eq` proves the general clamped formula $1 - (1 + \bar{c}_2)\min(\alpha / (1 + \bar{c}_1), 1)$.
  - `SequentialContest.normUtility2_xThreshold_eq_of_le` proves the source formula under the added hypothesis `G.alpha ≤ 1 + G.c1Bar`.
  - `SequentialContest.normUtility2_xThreshold_eq_of_ge` proves `G.normUtility2 G.xThreshold = -G.c2Bar` when `1 + G.c1Bar ≤ G.alpha`.
  - `SequentialContest.normUtility2_xThreshold_pos_iff` proves the positivity equivalence unconditionally.
  - Concrete counterexample (`PreGameUtility.lean`): `lemma1Counterexample` (`x1Max = 10`, `x2Max = 2`, `r = 1`, `c1 = 1`, `c2 = 1`, `W1 = 1`, `W2 = 0`, so $\alpha = 5 > 2 = 1 + \bar{c}_1$), where `lemma1Counterexample_normUtility2_xThreshold` proves $\bar{u}_2(x_{\mathrm{threshold}}) = -1$ and `lemma1_formula_ne` proves $-1 \ne -4$.

### 2. Lemma 2 (`lma:x_hat`): Non-Attainment on the Half-Open Interval $[0, x_{\mathrm{threshold}})$

- **Source location**: `main.tex`, lines 257–260 (Lemma 2, `lma:x_hat`).
- **Note**: For $\alpha \le \frac{1}{\frac{2}{1+\bar{c}_1} + \bar{c}_2}$, Lemma 2 states that $\bar{u}_2(x_2)$ is increasing in $x_2$ on $0 \le x_2 < x_{\mathrm{threshold}}$ and that its optimum on that range is $x_{\mathrm{threshold}}$. Because $\bar{u}_2$ is strictly increasing on $[0, x_{\mathrm{threshold}})$ and $x_{\mathrm{threshold}} \notin [0, x_{\mathrm{threshold}})$, $\bar{u}_2$ attains no maximum on the half-open interval $[0, x_{\mathrm{threshold}})$. Replacing the half-open interval by the closed interval $[0, x_{\mathrm{threshold}}]$ restores attainment at $x_{\mathrm{threshold}}$ (and suffices for the proof of Theorem 2, since $[0, x_{\mathrm{threshold}}] \cup [x_{\mathrm{threshold}}, \infty) = [0, \infty)$).
- **Lean repair & witness**:
  - `SequentialContest.strictMonoOn_normUtility2_Ico_xThreshold` establishes strict monotonicity on $[0, x_{\mathrm{threshold}})$.
  - `SequentialContest.normUtility2_isMaxOn_Icc_xThreshold` proves that $x_{\mathrm{threshold}}$ maximizes $\bar{u}_2$ on the closed interval $[0, x_{\mathrm{threshold}}]$.
  - `SequentialContest.no_isMaxOn_normUtility2_Ico_of_le` proves universally that no maximum exists on $[0, x_{\mathrm{threshold}})$ when $\alpha \le \alpha_{\mathrm{crit}}$.
  - Concrete counterexample (`PreGameUtility.lean`): `lemma2HalfOpenCounterexample` (`x1Max = 1`, `x2Max = 2`, `r = 1`, `c1 = 0`, `c2 = 0`, `W1 = 1`, `W2 = 0`, where $\alpha = \alpha_{\mathrm{crit}} = 1/2$), with `lemma2_xThreshold_not_mem_Ico` and `lemma2_no_max_on_Ico`.

## Source & Attribution

- **Title**: *Optimal Strategies in a Sequential Contest with Failures*
- **Author(s)**: Alec Pannunzio, Ashley Shaffer, Gregory Shaver, Shreyas Sundaram
- **Copyright**: Copyright © 2026 Alec Pannunzio, Ashley Shaffer, Gregory Shaver, Shreyas Sundaram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19706 (`arXiv:2609.19706v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Every compiled mathematical definition, lemma, theorem, corollary, qualitative insight, and representative Table 1 numerical benchmark in `main.tex` is formalized in `Papers.arxiv_2609_19706` under standard Lean axioms.
- **Zero-cost convention ($\bar{c}_2 = 0$)**: The source paper writes $\alpha < 1/\bar{c}_2$ using the extended-real convention $1/0 = +\infty$. To avoid Lean's real-division totalization `1 / 0 = 0`, the primary Lean definitions (`x2HatOpt`, `optStrategy2`) and theorems (`normUtility2_optStrategy2_eq`, `normUtility1_optStrategy1Star_eq`, `corollary1`) use `G.c2Bar * G.alpha < 1`, accompanied by explicit `G.alpha < 1 / G.c2Bar` equivalences under `0 < G.c2Bar` (`normUtility2_x2HatOpt_eq_of_c2Bar_pos`, `optStrategy2_eq_of_lt_of_c2Bar_pos`, `corollary1_of_lt_of_c2Bar_pos`).
- **Indifference boundary ($\bar{c}_1 = 0$, $\alpha = \alpha^*$)**: When $\bar{c}_1 = 0$ and $\alpha = \alpha^* = \alpha_{\mathrm{crit}}$, one has $\hat{x} = x_{\mathrm{threshold}}$, so Player 1's best response `optStrategy1Star` folds (`0`) rather than matching `xHat` (`optStrategy1Star_eq_zero_of_eq_alphaStar_of_c1Bar_eq_zero`). Nevertheless, Player 1's pre-game utility when folding against `xHat` coincides with the interior competition formula (`normUtility1_zero_xHat_of_c1Bar_eq_zero`), so Corollary 1 holds across the entire parameter space.
- **Discrepancies**: Two statement discrepancies in Section 3.2 (missing clamping bound $\alpha \le 1 + \bar{c}_1$ in Lemma 1 and half-open vs. closed interval in Lemma 2) are repaired and witnessed by concrete counterexamples in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2609_19706.lean](Papers/arxiv_2609_19706/): umbrella module exporting the full formalization.
- [Model.lean](Papers/arxiv_2609_19706/Model.lean): failure function `failureProb` (monotonicity, continuity, and $r \to \infty$ limits), `SequentialContest`, `expectedUtility1`, `optStrategy1`, and Theorem 1 (`player1_optStrategy_isMaxOn`).
- [Player2Lemmas.lean](Papers/arxiv_2609_19706/Player2Lemmas.lean): `expectedUtility2`, `normUtility2`, Lemma 1 on $[x_{\mathrm{threshold}}, \infty)$ (`normUtility2_isMaxOn_Ici_xThreshold`, `normUtility2_xThreshold_pos_iff`), and Lemma 2 on $[0, x_{\mathrm{threshold}}]$ and $[0, x_{\mathrm{threshold}})$ (`strictMonoOn_normUtility2_Ico_xThreshold`, `normUtility2_isMaxOn_Icc_xThreshold`, `normUtility2_x2HatOpt_isMaxOn`).
- [RootAnalysis.lean](Papers/arxiv_2609_19706/RootAnalysis.lean): utility curves `uThreshCurve` and `uHatCurve`, Appendix 6.1 critical comparison (`uHatCurve_alphaCrit_le_uThreshCurve_alphaCrit`), and Lemma 3 root analysis (`uThreshCurve_eq_uHatCurve_Ioc_iff`).
- [PreGameUtility.lean](Papers/arxiv_2609_19706/PreGameUtility.lean): `preGameUtility1`, `normUtility1`, equilibrium evaluations, and Section 3.2 counterexamples (`lemma1Counterexample`, `lemma2HalfOpenCounterexample`).
- [OptimalStrategy.lean](Papers/arxiv_2609_19706/OptimalStrategy.lean): `optStrategy2`, `optStrategy1Star`, Theorem 2 (`player2_optStrategy_isMaxOn`), case-3 boundary equivalence (`optStrategy2_c1Bar_mul_c2Bar_eq_one`), and Stackelberg equilibrium verification (`isStackelbergEquilibrium_optStrategy`).
- [OptimalUtilities.lean](Papers/arxiv_2609_19706/OptimalUtilities.lean): direct `normUtility2` Lemma 3 characterization, Corollary 1 (`corollary1`), utility bounds, asymptotic limit (`tendsto_xThreshold_atTop_r`), folding jump (`normUtility1_jump_of_one_le`), equal-player second-mover advantage (`normUtility2_lt_normUtility1_of_symm`), and Table 1 benchmarks (`tableRow1`–`tableRow12`).
