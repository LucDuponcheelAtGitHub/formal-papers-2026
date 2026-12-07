# Formalization of *Output Corridor Impulsive Control of First-order Continuous System with Non-local Attractivity Analysis* (`arXiv:2604.01959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Alexander Medvedev and Anton V. Proskurnikov, *"Output Corridor Impulsive Control of First-order Continuous System with Non-local Attractivity Analysis"*, `arXiv:2604.01959v1` (2026-04-02), `root.tex`.

## Formalization Notes

Formalization notes for Alexander Medvedev and Anton V. Proskurnikov, *"Output Corridor Impulsive Control of First-order Continuous System with Non-local Attractivity Analysis"* (`arXiv:2604.01959v1`, 2026-04-02; compiled source `root.tex`).

### 1. Exponent signs in the corridor compatibility inequality (`root.tex`, line 184)

- **Source location**: Section III, unnumbered display immediately following Proposition 1 (`root.tex`, lines 182–185).
- **Note**: Having proved Proposition 1 (Eqs. (6)–(7), `root.tex` lines 176–177),
  $$\liminf_{t \to \infty} x(t) \ge \frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1}, \qquad \limsup_{t \to \infty} x(t) \le \frac{F_2}{1 - \mathrm{e}^{a \Phi_1}},$$
  the text writes the resulting corridor compatibility condition on line 184 with swapped signs in both exponents:
  $$\frac{F_1}{\mathrm{e}^{a \Phi_2} - 1} \le x_{\min}^* < x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{-a \Phi_1}}.$$
  Under the standing assumptions $a < 0$, $0 < \Phi_1 \le \Phi_2$, $0 < F_1 \le F_2$, and $0 < x_{\min}^* < x_{\max}^*$, one has $\mathrm{e}^{a \Phi_2} - 1 < 0$ and $1 - \mathrm{e}^{-a \Phi_1} < 0$, so both printed fractions are strictly negative and $x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{-a \Phi_1}}$ cannot hold.
- **Lean counterexamples** ([`OneCycle.lean`](Papers/arxiv_2604_01959/OneCycle.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.printed_corridor_lower_bound_neg` and `Papers.arxiv_2604_01959.ImpulsiveCorridor.not_printed_corridor_upper_bound`: show that for every $a < 0$, $\Phi_1 > 0$, $\Phi_2 > 0$, $F_1 > 0$, $F_2 > 0$, and $x_{\max}^* > 0$, $\frac{F_1}{\mathrm{e}^{a \Phi_2} - 1} < 0$ and $\neg \bigl(x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{-a \Phi_1}}\bigr)$.
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.exists_closedLoopSol_tight_corridor_not_printed_bound`: exhibits a concrete locally Lipschitz closed-loop system satisfying all standing assumptions (Eqs. (1)–(3)) whose trajectory tightly spans $[x_{\min}^*, x_{\max}^*]$ at steady state while violating the printed upper inequality.
- **Amended statement** ([`OneCycle.lean`](Papers/arxiv_2604_01959/OneCycle.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.corridor_bounds_of_tight_steadyState`: proves the compatibility condition matching Proposition 1,
    $$\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1} \le x_{\min}^* < x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{a \Phi_1}},$$
    whenever a closed-loop trajectory tightly utilizes $[x_{\min}^*, x_{\max}^*]$ at steady state.

### 2. Strict vs. non-strict comparison $M_n > m_n$ in Lemma 2 (`root.tex`, line 398)

- **Source location**: Section V, Lemma 2 (`root.tex` line 398, with proof steps on lines 415–422 and 452).
- **Note**: Under the hypotheses that $\Phi$ is non-decreasing and $F$ is non-increasing on $[0, \infty)$ (together with the standing bounds in Eq. (3) and local Lipschitz continuity), Lemma 2 states on line 398 that $M_n > m_n$ holds strictly for all $n \ge 0$. Because $\Phi$ and $F$ are only required to be weakly monotone, $\Psi$ is non-increasing rather than strictly decreasing. In particular, for constant modulation functions $\Phi \equiv \Phi_1 > 0$ and $F \equiv F_1 > 0$ — explicitly noted in Footnote 2 (`root.tex`, line 469) as an admissible instance of Lemma 2 and Corollary 1 — one has $m_0 = 0 < \Psi(0) = M_0$, whereas $m_n = \Psi(0) = M_n$ for every $n \ge 1$ (and $\{m_n\}$, $\{M_n\}$ are weakly monotone rather than strictly monotone). In addition, in the upper-limit calculation on line 452 of the proof, $\mathrm{e}^{a \Phi(x_n)} (x_n - \eta)$ is bounded above by $\mathrm{e}^{a \Phi_1} \max\{0, x_n - \eta\}$ rather than $\mathrm{e}^{a \Phi_1} \min\{0, x_n - \eta\}$, which still yields $L \le \eta$ and leaves the conclusion $\Psi(\ell) \ge L$ intact.
- **Lean counterexamples** ([`NegativeFeedback.lean`](Papers/arxiv_2604_01959/NegativeFeedback.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.upperBoundSeq_one_eq_lowerBoundSeq_one_const` and `Papers.arxiv_2604_01959.ImpulsiveCorridor.not_lowerBoundSeq_one_lt_upperBoundSeq_one_const`: prove that for any $a < 0$, $\Phi_1 > 0$, and $F_1 > 0$, the constant negative-feedback controller $\Phi \equiv \Phi_1$, $F \equiv F_1$ satisfies $M_1 = m_1$, giving a counterexample to $m_1 < M_1$.
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.exists_negativeFeedback_not_lowerBoundSeq_lt_upperBoundSeq`: packages a complete admissible locally Lipschitz negative-feedback witness satisfying every standing and local assumption of Lemma 2 while giving a counterexample to $\forall n,\, m_n < M_n$.
- **Amended statements** ([`NegativeFeedback.lean`](Papers/arxiv_2604_01959/NegativeFeedback.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.lowerBoundSeq_zero_lt_upperBoundSeq_zero`, `Papers.arxiv_2604_01959.ImpulsiveCorridor.monotone_lowerBoundSeq`, `Papers.arxiv_2604_01959.ImpulsiveCorridor.antitone_upperBoundSeq`, and `Papers.arxiv_2604_01959.ImpulsiveCorridor.lowerBoundSeq_le_upperBoundSeq`: prove $m_0 < M_0$, weak monotonicity of $\{m_n\}$ and $\{M_n\}$, and $m_n \le M_n$ for all $n \in \mathbb{N}$ (from which all remaining conclusions of Lemma 2 follow without modification).
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.lowerBoundSeq_lt_upperBoundSeq_of_strictAntiOn`: proves strict monotonicity and $m_n < M_n$ for all $n \in \mathbb{N}$ under the sharp additional hypothesis `StrictAntiOn (auxPsi a Φ F) (Set.Ici 0)`.

### 3. Case 1–3 numerical gain scaling and Case 3 printed slope in Section VI.B (`root.tex`, lines 638–642)

- **Source location**: Section VI.B (`Controller design`), Case 1–Case 3 parameter list (`root.tex`, lines 638–642).
- **Statement discrepancies**:
  1. **Line 641 (Case 3 target slope)**: Case 3 specifies the negative-feedback regime $\Phi'(x_*) < \Phi'_*$ (where $\Phi'_* = \frac{-1}{a (x_* + \lambda)} = \frac{5}{28} \approx 0.1786$, line 591) followed immediately by `$\Phi'(x_*)=4$`, carried over from Case 1 on line 638 ($4 \not< \frac{5}{28}$).
  2. **Lines 638–642 (factor-of-$10$ scaling in $k_2, k_4$)**: For the paracetamol pharmacodynamic parameters $E_0 = 10$, $E_{\max} = 5.17$, $E_{C50} = 9.98$ (Eq. (21), `root.tex` line 537), one has $\varphi'(10) = -\frac{5.17 \times 9.98}{(9.98 + 10)^2} \approx -0.12925$. Across Cases 1–3, the printed slope gains $(k_2, k_4)$ are scaled by $\frac{1}{10}$ relative to Eqs. (25) and (28) (for instance, in Case 2, $k_2 = -0.1382$ instead of $\frac{5/28}{\varphi'(10)} \approx -1.3816$), so $(k_4 + a (x_* + \lambda) k_2) \varphi'(10) \approx -0.10 \neq -1$ and $Q'(10) \approx 0.45 \neq 0$.
- **Lean counterexamples** ([`PKPDDesign.lean`](Papers/arxiv_2604_01959/PKPDDesign.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.not_four_lt_paracetamol_criticalFreqSlope`: proves $\neg (4 < \Phi'_*)$ for the paracetamol model ($\Phi'_* = \frac{5}{28}$).
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.printedCase2_not_deadbeat_slope`, `Papers.arxiv_2604_01959.ImpulsiveCorridor.deriv_returnMap_printedCase2_ne_zero`, and `Papers.arxiv_2604_01959.ImpulsiveCorridor.deriv_returnMap_printedCase2_shifted_ne_zero`: prove for the printed Case 2 gains $(k_1 = 3.4996, k_2 = -0.1382, k_3 = 10, k_4 = 0)$ (as well as with exact interpolation shift $k_1$) that Eq. (28) does not evaluate to $-1$ and $Q'(10) \neq 0$.
- **Amended statement** ([`PKPDDesign.lean`](Papers/arxiv_2604_01959/PKPDDesign.lean)):
  - `Papers.arxiv_2604_01959.ImpulsiveCorridor.designGainK1`–`Papers.arxiv_2604_01959.ImpulsiveCorridor.designGainK4` and `Papers.arxiv_2604_01959.ImpulsiveCorridor.wiener_corridor_controller_synthesis` (instantiated on paracetamol in `Papers.arxiv_2604_01959.ImpulsiveCorridor.paracetamol_dualMod_joint_nonvacuity` and `Papers.arxiv_2604_01959.ImpulsiveCorridor.paracetamol_case1_eventTrigger_deadbeat`): solve Eqs. (28) and (29) symbolically for any chosen target slope $\Phi'(x_*)$, guaranteeing exact corridor-spanning fixed-point interpolation together with $Q'(x_*) = 0$ and quadratic local super-exponential convergence.

## Source & Attribution

- **Title**: *Output Corridor Impulsive Control of First-order Continuous System with Non-local Attractivity Analysis*
- **Author(s)**: Alexander Medvedev, Anton V. Proskurnikov
- **Source**: https://arxiv.org/abs/2604.01959v1 (`arXiv:2604.01959v1`, 2026-04-02; `math.OC`)
- **Copyright**: Copyright © 2026 Alexander Medvedev and Anton V. Proskurnikov (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv-2604.01959.lean` and `Papers/arxiv-2604.01959/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint; mathematical statements and proofs have been translated and formalized in Lean 4, and no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled coverage**: Formalizes all mathematical definitions, propositions, lemmas, corollaries, and controller-synthesis equations in Sections II–VI of `root.tex` (strictly up to `\end{document}` at line 779): the single-compartment scalar plant and state-dependent pulse-modulated feedback ODE/jump dynamics (Section II), Proposition 1 ultimate bounds, steady-state corridor equivalence, return-map fixed points, Proposition 2 per-period infimum/supremum, and corridor-spanning 1-cycle parameter synthesis (Section III), Proposition 3 discrete-to-continuous attraction, Lemma 1 global contraction and exponential attraction, Proposition 4 local exponential basin, Proposition 5 super-exponential quadratic convergence, and event-triggered deadbeat initiation (Section IV), Lemma 2 iterative $\Psi \circ \Psi$ tightened ultimate bounds, Corollary 1, and Proposition 6 negative-feedback derivative bound and fixed-point uniqueness (Section V), and the Wiener pharmacodynamic output model, flatness/deadbeat slope equations, saturated-affine modulation synthesis, and intravenous paracetamol dosing benchmark (Section VI).
- **Formalization notes**: Three minor statement and numerical discrepancies in the compiled source (`root.tex` lines 184, 398, and 638–642) are documented with compiling counterexamples on genuine admissible controllers and sharp amended theorems in `## Formalization Notes`. In addition, in Proposition 5 (`root.tex` line 314), the hypothesis printed as $Q'(x) = 0$ (referring to $Q'(x_*) = 0$ from line 307) follows automatically from the assumed quadratic bound $|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$ on $[x_* - \delta, x_* + \delta]$ (`Papers.arxiv_2604_01959.ImpulsiveCorridor.deriv_returnMap_eq_zero_of_sq_bound`), so `Papers.arxiv_2604_01959.ImpulsiveCorridor.abs_preStateSeq_sub_le_superExp` omits that redundant hypothesis.

## Canonical Carriers Reused

- Real derivatives, higher smoothness, and Taylor remainders (`HasDerivAt`, `deriv`, `ContDiffAt`, `ContDiffOn`, `taylor_mean_remainder_lagrange`): `Mathlib.Analysis.Calculus.*`
- Local and global Lipschitz maps, absolute continuity, Lebesgue fundamental theorem of calculus, and Rademacher's theorem (`LipschitzWith`, `LipschitzOnWith`, `LocallyLipschitzOn`, `AbsolutelyContinuousOnInterval`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `LocallyLipschitzOn.ae_differentiableAt_of_mem`): `Mathlib.Topology.MetricSpace.Lipschitz`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`, and `TauCeti.Analysis.Calculus.Rademacher`
- Banach contraction mapping principle, Landau asymptotics, and filter limits superior/inferior (`ContractingWith`, `Asymptotics.IsBigO`, `Filter.liminf`, `Filter.limsup`, `sInf`, `sSup`): `Mathlib.Topology.MetricSpace.Contracting`, `Mathlib.Analysis.Asymptotics.Defs`, and `Mathlib.Order.LiminfLimsup`

All paper-specific declarations are scoped inside the mathematical namespace `Papers.arxiv_2604_01959.ImpulsiveCorridor`.

## Module Architecture & Source Correspondence

| Module | Source items (`root.tex`) | Main Lean declarations (`Papers.arxiv_2604_01959.ImpulsiveCorridor.*`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2604_01959/Defs.lean) | Section II (Eqs. (1)–(3), line 146), Section III (Eqs. (5), (9)–(10)) | `openLoopSol`, `hasDerivAt_openLoopSol`, `returnMap`, `initialPreState`, `preStateSeq`, `postStateSeq`, `firingTime`, `closedLoopSol`, `closedLoopSol_eq_exp_mul_succ_preState`, `preStateSeq_succ_lt_closedLoopSol`, `closedLoopSol_lt_exp_neg_mul_succ_preState`, `IsImpulsiveFeedbackSolution`, `isImpulsiveFeedbackSolution_closedLoopSol`, `IsImpulsiveFeedbackSolution.eq_closedLoopSol`, `locallyLipschitzOn_returnMap`, `absolutelyContinuousOnInterval_returnMap` |
| [OneCycle.lean](Papers/arxiv_2604_01959/OneCycle.lean) | Section III (Proposition 1, Eqs. (6)–(7), line 184, Eqs. (8), (11)–(12), Proposition 2, Eq. (13)) | `le_liminf_closedLoopSol`, `limsup_closedLoopSol_le`, `ultimate_bounds_closedLoopSol`, `IsImpulsiveFeedbackSolution.ultimate_bounds`, `SatisfiesSteadyStateCorridor`, `satisfiesSteadyStateCorridor_closedLoopSol_iff`, `corridor_bounds_of_tight_steadyState`, `not_printed_corridor_upper_bound`, `exists_pos_fixedPt_returnMap`, `oneCycleFixedPt`, `closedLoopSol_periodic_of_fixedPt`, `isLeast_period_closedLoopSol_of_fixedPt`, `sInf_closedLoopSol_Ioo_of_fixedPt`, `sSup_closedLoopSol_Ioo_of_fixedPt`, `IsCorridorSpanning`, `corridorPeriod`, `corridorWeight`, `isCorridorSpanning_iff_eq`, `existsUnique_isCorridorSpanning` |
| [Stability.lean](Papers/arxiv_2604_01959/Stability.lean) | Section IV (Proposition 3, Lemma 1, Eq. (14), Proposition 4, Proposition 5, Eq. (15), initial impulse time) | `IsAttractedToOneCycle`, `isAttractedToOneCycle_of_tendsto_preStateSeq`, `satisfiesSteadyStateCorridor_of_tendsto_corridorSpanning`, `lipschitzOnWith_returnMap_of_locallyLipschitzOn_ae_abs_deriv_le`, `existsUnique_pos_fixedPt_returnMap_of_ae_abs_deriv_le`, `isBigO_preStateSeq_sub_pow`, `isAttractedToOneCycle_of_ae_abs_deriv_le`, `mapsTo_returnMap_Icc_of_local_contraction`, `isAttractedToOneCycle_of_mem_Icc`, `exists_local_contraction_of_contDiffAt_abs_deriv_lt_one`, `abs_returnMap_sub_le_half_sSup_sq`, `deriv_returnMap_eq_zero_of_sq_bound`, `abs_preStateSeq_sub_le_superExp`, `eventTriggerInitTime`, `closedLoopSol_mem_Ioc_corridor_of_ge_eventTriggerInitTime` |
| [NegativeFeedback.lean](Papers/arxiv_2604_01959/NegativeFeedback.lean) | Section V (Eq. (16), Lemma 2, Eqs. (17)–(18), Corollary 1, Eq. (19), Proposition 6) | `auxPsi`, `returnMap_eq_convex_auxPsi`, `antitoneOn_auxPsi`, `isCompact_fixedPts_auxPsi_sq`, `lowerBoundSeq`, `upperBoundSeq`, `minPsiTwoFixedPt`, `maxPsiTwoFixedPt`, `lowerBoundSeq_le_upperBoundSeq`, `lowerBoundSeq_lt_upperBoundSeq_of_strictAntiOn`, `upperBoundSeq_one_eq_lowerBoundSeq_one_const`, `isLeast_minPsiTwoFixedPt`, `isGreatest_maxPsiTwoFixedPt`, `minPsiTwoFixedPt_le_liminf_preStateSeq`, `limsup_preStateSeq_le_maxPsiTwoFixedPt`, `tightened_ultimate_bounds_closedLoopSol`, `fixedPt_mem_Icc_minMaxPsiTwo`, `tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo`, `periodicPt_mem_Icc_minMaxPsiTwo`, `ae_deriv_returnMap_le_exp`, `strictMonoOn_sub_returnMap`, `existsUnique_nonneg_fixedPt_of_negativeFeedback` |
| [PKPDDesign.lean](Papers/arxiv_2604_01959/PKPDDesign.lean) | Section V–VI (Corollary 1, Eqs. (20)–(29), Cases 1–3) | `isAttractedToOneCycle_of_minPsiTwo_eq_maxPsiTwo`, `existsUnique_fixedPt_and_attracted_of_negativeFeedback_deriv_ge`, `pdEffect`, `hasDerivAt_pdEffect`, `image_pdEffect_Icc`, `deriv_returnMap_eq_jacobian`, `deriv_returnMap_eq_zero_iff_deadbeat`, `criticalFreqSlope`, `satAffine`, `wienerFreqMod`, `wienerAmpMod`, `wiener_corridor_controller_synthesis`, `paracetamol_dualMod_joint_nonvacuity`, `paracetamol_case1_eventTrigger_deadbeat`, `not_four_lt_paracetamol_criticalFreqSlope`, `deriv_returnMap_printedCase2_ne_zero` |

## Joint Non-Vacuity & Benchmark Witnesses

- **Non-degenerate dual-modulation paracetamol PKPD controller (`Papers.arxiv_2604_01959.ImpulsiveCorridor.paracetamol_dualMod_joint_nonvacuity`)**: Instantiates the intravenous paracetamol Wiener model ($a = -0.28$, $E_0 = 10$, $E_{\max} = 5.17$, $E_{C50} = 9.98$, $[x_{\min}^*, x_{\max}^*] = [10, 20]$, $\bar{\Phi}_1 = 1$, $\bar{\Phi}_2 = 8$, $\bar{F}_1 = 200/42$, $\bar{F}_2 = 2000/42$) at target slope $\Phi'(10) = \frac{3}{20} \in (0, \Phi'_*)$, proving on one concrete controller where both $\Phi$ and $F$ are strictly non-constant nonlinear functions ($\Phi(0) \neq \Phi(10)$ and $F(0) \neq F(10)$) that all standing modulation bounds, local Lipschitz regularity, negative-feedback monotonicity (Section V), corridor-spanning fixed-point equations (Section III), flatness $Q'(10) = 0$ and quadratic local Taylor bound (Proposition 5), and global almost-everywhere contraction $|Q'(x)| \le \frac{9}{10} < 1$ on $[0, \infty)$ (Lemma 1) hold simultaneously, attracting every initial concentration $x(0) > 0$ to $[10, 20]$ at steady state.
- **Event-triggered Case 1 deadbeat trajectory (`Papers.arxiv_2604_01959.ImpulsiveCorridor.paracetamol_case1_eventTrigger_deadbeat`)**: Verifies for $\Phi'(10) = 4 > \Phi'_*$ (where $F'(10) > 0$ departs from negative feedback) and initial bolus $x(0) = 2000/42 > 20$ that the event-triggered first impulse time $t_0 = \frac{\ln 10 - \ln(2000/42)}{-0.28}$ satisfies $0 < t_0 \le 8 = \Phi_2$ and confines $x(t) \in (10, 20]$ for all $t \ge t_0$.

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2604_01959'`
