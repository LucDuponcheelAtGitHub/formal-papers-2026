# Formalization of `arXiv:2610.16055v1` (`m`E-RCUSUM Robust Quickest Change Detection)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory and [`Papers/arxiv-2610.16055.lean`](Papers/arxiv_2610_16055/) provide a complete, `sorry`-free Lean 4 formalization of Patrick Vincent Lubenia and Taposh Banerjee, *Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems or conjecture axioms.

## Source & Attribution

- **Title**: *Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change Model*
- **Author(s)**: Patrick Vincent Lubenia, Taposh Banerjee
- **Copyright**: Copyright © 2026 Patrick Vincent Lubenia, Taposh Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16055 (`arXiv:2610.16055v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Axioms**: Every theorem in [`Papers.arxiv_2610_16055`](Papers/arxiv_2610_16055/) relies solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (verified via `lake exe axioms --module 'Papers.arxiv_2610_16055'`).
- **Truncation parameters (`main.tex:1135`)**: Theorems 3 and 5 are proved using integer truncation budgets `N : Fin m → ℕ` with `∀ j, 1 ≤ N j`, which already suffice for every POR constraint `β i > 0`, `∑ i, β i < 1`, without needing randomized fractional truncation.
- **Algorithm 2 (`T2E-RCUSUM`) parameter & stopping rule (`main.tex:874, 879, 908`)**: Both `truncTwoERCUSUMStopTime` and `truncTwoERCUSUMPolicy` require `1 ≤ NY` (`N_Y > 0` at `main.tex:879`) and follow the formal stopping condition at `main.tex:908` (`D_n ≥ A` or total `Y` observations reach `N_Y`) rather than the informal "consecutive observations of experiment $Y$" prose summary at `main.tex:874`.
- **Section 3.4 figure & Section 5 conclusion**: Figure 1 (`3E_RCUSUM.png`, Section 3.4) plots one simulated run (`ν = 50`, `τ_{3RC} = 58`, empirical pre-change observation ratios); Lean formalizes the underlying three-experiment Gaussian model, its LFL ordering reversal, and the exact Figure 1 parameter instantiation (`K_2 = 32`). Section 5 (Conclusion) informally summarizes Theorems 1–5.
- **Errata**: Two repairable wording discrepancies in Step 2(c) of Algorithms 1 and 2 — the literal Step 2(c) continuation loop (`main.tex:859, 901`) and the unshifted starting level `a_X U_X` (`main.tex:857, 899`) — are documented in [Formalization Notes](#formalization-notes), accompanied by formal counterexamples (`literalStepTwoC_counterexample`, `literalStepTwoC_start_exceeds_exit_of_lt_one`) and verification of the Section 3.3 shifted-zero recursive repair (`twoERCUSUMPolicy_exits_stepTwoC`, `twoERCUSUMPolicy_returns_to_expX_after_stepTwoC`).

## Module Architecture

- [`Papers/arxiv-2610.16055.lean`](Papers/arxiv_2610_16055/) — root umbrella module exporting all submodules below.
- [`ProblemFormulation.lean`](Papers/arxiv_2610_16055/ProblemFormulation.lean) — Section 2 problem setup, stochastic boundedness, least favorable laws (LFLs), causal filtration, `preLaw`, `changeLaw`, `arlfa`, `wadd`, `por`, `IsAdmissible`, and `RobustQCDModel`.
- [`LowerBound.lean`](Papers/arxiv_2610_16055/LowerBound.lean) — Theorem 1: universal minimax detection-delay lower bound.
- [`Algorithm.lean`](Papers/arxiv_2610_16055/Algorithm.lean) — Section 3 recursive `m`E-RCUSUM state machine (`MERCUSUMState`, `unwind`, `stepAtLevel`, `stepState`), `ValidSubState`, and deterministic sub-zero sojourn potential `K_{m-1}` (`sojournBound`, `sojournPotential`).
- [`Policy.lean`](Papers/arxiv_2610_16055/Policy.lean) — `m`E-RCUSUM execution trajectory (`mercStateSeq`, `mercStat`, `mercAct`, `mercStopTime`), deterministic `K_{m-1}` reset bound, filtration measurability, and causal `Policy` packaging (`mercPolicy`, `mercPolicyOfModel`).
- [`Specializations.lean`](Papers/arxiv_2610_16055/Specializations.lean) — Algorithm 1 (`2E-RCUSUM`), Algorithm 2 (`T2E-RCUSUM`, requiring `1 ≤ NY`), and Remark 1 specialization to known-law `m`E-CUSUM.
- [`ARLFA.lean`](Papers/arxiv_2610_16055/ARLFA.lean) — Theorem 2: pre-change ARLFA lower bound `ARLFA(Ψ_{mRC}) ≥ e^A` and threshold-`A` invariance of `mercAct` and `por`.
- [`RenewalCycles.lean`](Papers/arxiv_2610_16055/RenewalCycles.lean) — Top-zero Markov restart equivalence (`TopZeroEq`), `WithTop ℕ` cycle length `mercCycleLenWT`, and single-cycle action/length bounds for Theorem 3.
- [`POR.lean`](Papers/arxiv_2610_16055/POR.lean) — Strong-law cycle ratio bound and Theorem 3 threshold-independent POR feasibility.
- [`UpperBoundPathwise.lean`](Papers/arxiv_2610_16055/UpperBoundPathwise.lean) — Arbitrary-state trajectories, drop/reset cycle stopping times (`firstDropTime`, `firstResetTime`), and truncated geometric renewal majorant (`remStopTrunc`).
- [`UpperBoundMeasurability.lean`](Papers/arxiv_2610_16055/UpperBoundMeasurability.lean) — Joint stop-time measurability (`topState`), block-σ-algebra measurability, piecewise cycle decomposition, and shift-independence under `preLaw` and `changeLaw`.
- [`UpperBound.lean`](Papers/arxiv_2610_16055/UpperBound.lean) — Theorem 4: geometric cycle expectation bound, uniform change-point WADD reduction, and asymptotic upper bound.
- [`GaussianExample.lean`](Papers/arxiv_2610_16055/GaussianExample.lean) — Section 3.4 three-experiment Gaussian example, joint non-vacuity witness (`exists_nontrivial_robustQCDModel`), Figure 1 parameters (`K_2 = 32`), and formal Step 2(c) literal-wording counterexamples (`literalStepTwoC_counterexample`, `literalStepTwoC_start_exceeds_exit_of_lt_one`).
- [`Optimality.lean`](Papers/arxiv_2610_16055/Optimality.lean) — Theorem 5: first-order asymptotic robust optimality (`thm_robust_optimality`, `thm_robust_optimality_tendsto`).

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2610_16055.*`) | Module |
|---|---|---|
| Def. 1 (L670) | `StochBounded`, `StochBoundedRV` | `ProblemFormulation.lean` |
| Def. 2 (L677) | `HasLeastFavorableLaw` | `ProblemFormulation.lean` |
| Causal policies `I_n`, `S_n`, `Ψ` (L692–716) | `ExpSample`, `ExpAction`, `infoFiltration`, `Policy` | `ProblemFormulation.lean` |
| Laws `P_∞`, `P_ν^G` (L717–724) | `preLaw`, `changeLaw`, `changeLaw_trim_eq_preLaw`, `indep_tail_infoFiltration` | `ProblemFormulation.lean` |
| Metrics & problem (Eq. (2), L721–747) | `arlfa`, `wadd`, `por`, `IsAdmissible` | `ProblemFormulation.lean` |
| KL order (Eq. (1), L688), Assumps. 1–2 (L802–807) | `RobustQCDModel`, `gaussianExampleModel`, `exists_nontrivial_robustQCDModel` | `ProblemFormulation.lean`, `GaussianExample.lean` |
| Alg. 1 `2E-RCUSUM` (L834) | `twoERCUSUMParams`, `twoERCUSUMPolicy` | `Specializations.lean` |
| Alg. 2 `T2E-RCUSUM` (L876) | `truncTwoERCUSUMStopTime`, `truncTwoERCUSUMPolicy`, `truncTwoERCUSUMStopTime_le_twoERCUSUM` | `Specializations.lean` |
| Alg. 3 `m`E-RCUSUM (L923) | `MERCUSUMParams`, `MERCUSUMState`, `stepState`, `mercPolicy`, `mercPolicyOfModel` | `Algorithm.lean`, `Policy.lean` |
| Remark 1 (`m`E-CUSUM specialization, L970) | `mecusumPolicy`, `mercPolicy_eq_mecusum_of_lfl_eq` | `Specializations.lean` |
| Sec. 3.4 Gaussian example & Fig. 1 (L986–1052) | `gaussianExampleF`, `gaussianExampleFamily`, `gaussianExampleLFL`, `gaussianExampleTrueLaw`, `gaussianExample_true_kl_strictAnti`, `gaussianExample_lfl_kl_strictMono`, `gaussianExampleParams`, `gaussianExampleParams_sojournBound`, `gaussianExamplePolicy` | `GaussianExample.lean` |
| Step 2(c) wording errata (L857, L859, L899, L901, L938–945) | `literalStepTwoC_trapped_of_undershoot`, `literalStepTwoC_counterexample`, `literalStepTwoC_start_exceeds_exit_of_lt_one`, `twoERCUSUMPolicy_exits_stepTwoC`, `twoERCUSUMPolicy_returns_to_expX_after_stepTwoC` | `GaussianExample.lean` |
| Theorem 1 (L1066) | `thm_lower_bound_of_arlfa_ge`, `thm_lower_bound` | `LowerBound.lean` |
| Theorem 2 (L1088) | `ofReal_exp_le_arlfa`, `thm_arlfa_of_log_le`, `thm_arlfa` | `ARLFA.lean` |
| Theorem 3 (L1119) | `exists_mercParams_por_le_of_pos`, `thm_por` | `RenewalCycles.lean`, `POR.lean` |
| Sub-zero sojourn bound `K_{m-1}` (L1149) | `sojournBound`, `sojournBound_eq_sum_prod`, `exists_top_reset_le_sojournBound` | `Algorithm.lean`, `Policy.lean` |
| Theorem 4 (L1140) | `wadd_mercPolicyOfModel_le`, `thm_upper_bound` | `UpperBoundPathwise.lean`, `UpperBoundMeasurability.lean`, `UpperBound.lean` |
| Theorem 5 (L1234) | `mercPolicyAt`, `thm_robust_optimality`, `thm_robust_optimality_tendsto` | `Optimality.lean` |

## Formalization Notes

This note documents two minor, repairable wording discrepancies observed in Algorithms 1 and 2 while formalizing Patrick Vincent Lubenia and Taposh Banerjee, *Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`, `main.tex`). Both coincide with or are resolved by the recursive shifted-zero specification of Algorithm 3 (Section 3.3, `main.tex:915–954`).

### 1. Literal Step 2(c) Continuation in Algorithms 1 and 2 (`main.tex:859`, `main.tex:901`)

#### Compiled source statements

In Algorithm 1 (`main.tex:859`) and Algorithm 2 (`main.tex:901`), after scaling the Step 2(b) undershoot $U_X = D_{\sigma^X(a_Y U_Y)}$ by $a_X$ and updating deterministically via $D_{n+1} = D_n + \mu$, Step 2(c) concludes:

> *"This continues until either $D_n$ goes above $a_Y U_Y$ or $N_0$ number of deterministic updates are used. At this time, we reset $D_n$ to $a_Y U_Y$ and continue updating $D_n$ as in Step $\text{c}$."*

#### Issue under a literal reading

If *"continue updating $D_n$ as in Step c"* is followed literally, then once the initial deterministic block terminates ($D_n \ge a_Y U_Y$ or $N_0$ deterministic steps have elapsed), resetting $D_n := a_Y U_Y$ and staying in Step 2(c) traps the procedure in an absorbing no-experiment loop updating $D_{n+1} = D_n + \mu$ forever. Consequently:

1. Whenever Step 1 undershoots ($U_Y = \bar{\ell}_Y(Y_1) < 0$) and Step 2(b) immediately undershoots ($\bar{\ell}_X(X_2) < 0$), no experiment is ever selected again from time $2 + N_0$ onward, and the statistic reaches any threshold $A > 0$ deterministically within $2 + N_0 + \lceil (A - a_Y U_Y)/\mu \rceil$ steps.
2. On the two-experiment restriction (Experiments 1 and 2) of the three-experiment Gaussian model satisfying all standing assumptions (`Papers.arxiv_2610_16055.exists_nontrivial_robustQCDModel`), there exists an event $E$ of strictly positive pre-change probability independent of $A$ on which the literal stopping time grows only linearly, $O(A)$, rather than satisfying the exponential ARLFA lower bound $\mathsf{ARLFA} \ge e^A$ of Theorem 2.

#### Formalization and repair

- **Literal-wording counterexample** (standard Lean axioms only): formalized in [`GaussianExample.lean`](Papers/arxiv_2610_16055/GaussianExample.lean) as `Papers.arxiv_2610_16055.literalStepTwoC_trapped_of_undershoot` and `Papers.arxiv_2610_16055.literalStepTwoC_counterexample`.
- **Intended recursive transition**: Section 3.3 (Algorithm 3, `main.tex:915–954`, specifically Step 2(d) at `main.tex:944` and the inductive definition of $\Psi_{\text{T}(m-1)\text{RC}}$) resolves the phrasing: upon completing Step 2(c), `D_n` is reset to `a_Y U_Y` and control returns to Step 2(b) (resuming experiment $X$ while its remaining level budget `rem 1 > 0`, i.e., `2 ≤ N_X`), or unwinds to Step 1 (resetting `D_n` to `0` and resuming experiment $Y$ when `N_X = 1`).
- **Repair & downstream proofs**: formalized in [`Algorithm.lean`](Papers/arxiv_2610_16055/Algorithm.lean) (`stepState`, `unwind`) and [`Specializations.lean`](Papers/arxiv_2610_16055/Specializations.lean) (`twoERCUSUMPolicy`), verified against the exact same undershoot trajectories in `twoERCUSUMPolicy_exits_stepTwoC` and `twoERCUSUMPolicy_returns_to_expX_after_stepTwoC` (`GaussianExample.lean`), and used throughout Theorems 2–5 (`thm_arlfa`, `thm_por`, `thm_upper_bound`, `thm_robust_optimality`).

### 2. Unshifted Step 2(c) Starting Level `a_X U_X` in Algorithms 1 and 2 (`main.tex:857`, `main.tex:899`)

#### Compiled source statements

In Algorithm 1 (`main.tex:857`) and Algorithm 2 (`main.tex:899`), Step 2(c) reads:

> *"If $D_{\sigma^X(a_Y U_Y)} < a_Y U_Y$, we do not perform any experiment[,] but still scale the undershoot $U_X = D_{\sigma^X(a_Y U_Y)}$ by a factor of $a_X$ and use $a_X U_X$ as the starting level for deterministically updating $D_n$ as $D_{n+1} = D_n + \mu$."*

#### Issue under a literal reading

In Step 2(b), the active zero level is $a_Y U_Y < 0$ (not $0$), so an undershoot at time $\sigma^X(a_Y U_Y)$ has $U_X = a_Y U_Y + \tilde{U}_X < a_Y U_Y < 0$ with negative increment $\tilde{U}_X := U_X - a_Y U_Y < 0$. Multiplying $U_X$ by $a_X$ directly around $0$ instead of around the shifted zero level $a_Y U_Y$ diverges from Section 3.3 (`main.tex:938–945`) whenever $a_X \neq 1$:

- When $0 < a_X < 1$ and $-(1 - a_X) a_Y (-U_Y) / a_X < \tilde{U}_X < 0$, the literal starting level satisfies

  $$a_X U_X - a_Y U_Y = (1 - a_X) a_Y (-U_Y) + a_X \tilde{U}_X > 0,$$

  so Step 2(c)'s starting level `a_X U_X` already lies strictly above Step 2(c)'s exit threshold `a_Y U_Y` before a single deterministic $+\mu$ update occurs.
- When $a_X = 1$ (as in Section 3.4 / Figure 1), both expressions coincide ($1 \cdot U_X = a_Y U_Y + 1 \cdot (U_X - a_Y U_Y)$).

#### Formalization and repair

- **Literal-wording counterexample** (standard Lean axioms only): formalized in [`GaussianExample.lean`](Papers/arxiv_2610_16055/GaussianExample.lean) as `Papers.arxiv_2610_16055.literalStepTwoC_start_exceeds_exit_of_lt_one`. For every `0 < aX < 1`, `0 < aY`, `1 ≤ N0`, `1 ≤ NX`, `0 < μ`, and `0 < A`, it constructs a positive-probability event `0 < preLaw twoExpGaussianF E` on which Step 1 and Step 2(b) undershoot (`UY < 0`, `UX < aY * UY`), yet `aY * UY < aX * UX`, whereas the shifted-zero `mercStat` value equals `aY * UY + aX * (UX - aY * UY) < aY * UY`.
- **Intended shifted-zero specification**: Section 3.3 (Algorithm 3, `main.tex:938–945`) runs the truncated sub-algorithm relative to its inherited zero level $z = a_Y U_Y$, initializing Step 2(c) at `z + a_X * (d₁ - z) = a_Y U_Y + a_X * (U_X - a_Y U_Y) < a_Y U_Y`. This is implemented in `stepAtLevel` (`Algorithm.lean`), used by `twoERCUSUMPolicy` and `truncTwoERCUSUMPolicy` (`Specializations.lean`), and preserves the negative sublevel invariant `stat < zeroLvl l` required by Theorems 2–5.
