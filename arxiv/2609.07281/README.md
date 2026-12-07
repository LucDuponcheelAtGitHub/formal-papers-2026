# Formalization of `arXiv:2609.07281v1` (Xie & Zhou)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of **Semi-Global Exact Prescribed-Time
Stabilization of Linear Systems by Bounded Linear Time-Varying Feedback**, strictly contained in
`namespace Papers.arxiv_2609_07281` under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).

## Source & Attribution

- **Title**: *Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear Time-Varying Feedback*
- **Author(s)**: Qinyu Xie, Bin Zhou
- **Copyright**: Copyright © 2026 Qinyu Xie, Bin Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07281 (`arXiv:2609.07281v1`; `tac0906article.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom profile**: Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`), with
  zero external megatheorem axioms and zero `sorry` placeholders across all modules.
- **Mathematical coverage**: All definitions, problem formulations, standing assumptions, lemmas
  (Lemmas 1–5), main theorems (Theorems 1 and 2), necessity characterization, remarks (Remark 1
  pointwise refined schedule and Remark 2 gain truncation), and the analytical 4th-order Sirisena
  benchmark results from compiled `tac0906article.tex`
  (`arXiv:2609.07281v1`) are formalized.
- **Source statement repairs**: Lemma 3 (`tac0906article.tex:382–402`) omits `0 < c`,
  chain-rule regularity of $V$, and the initial sublevel condition $V(0, x(0)) \le c$ on its upper
  state-norm bound (`line 399`). Both gaps are refuted via verified counterexamples on
  `EuclideanSpace ℝ (Fin 1)` (`counterexampleA_*`, `counterexampleB_*`) and sharply repaired in
  `Papers.arxiv_2609_07281.isExactFiniteTimeStable_of_lyapunov`, enabling full proofs of all
  downstream results. See [Formalization Notes](#formalization-notes).
- **Empirical content**: Simulation plots (`deltac_refined.eps`, `ylog_refined.eps`,
  `tac_song2017.eps` at lines 683, 759, 800), simulation parameter Tables 1–2 (lines 731–745,
  782–795), and Appendix C comparison controller parameters (lines 1346–1361) present empirical
  numerical evaluations rather than mathematical theorems; all underlying analytical Sirisena model
  identities, threshold monotonicity, and solvability theorems are formalized.

## Canonical Upstream Carriers

- State and input Euclidean spaces: `EuclideanSpace ℝ n`, `EuclideanSpace ℝ m`
- System and parametric Lyapunov matrices: `Matrix n n ℝ`, `Matrix n m ℝ`, `Matrix α α ℂ`
- Controllability and algebraic Riccati predicates: `Matrix.IsControllable`,
  `Matrix.reachableSubmoduleUpTo`, `Matrix.IsStabilizingCARE` (from `PaperLib.Optimization.Control`)
- Nonautonomous ODE flow existence and extension: `ODE.nonautFlow`
  (from `PaperLib.Analysis.ODE.NonautonomousFlow`)
- Comparison functions (class $\mathcal{K}$): `ODE.IsClassK`
  (from `PaperLib.Analysis.ODE.ControlBarrier`)

## Module Map

- `Papers/arxiv-2609.07281.lean`: root export module importing all 19 leaf modules below.
- `Papers/arxiv-2609.07281/Defs.lean`: saturation `stdSaturation`, classical trajectory and exact
  $T$-finite-time stability predicates (`IsTrajectoryOn`, `IsExactFiniteTimeStable`),
  `closedLoopField`, `SolvesPrescribedTimeProblem`, `IsControllableClosedLHP`,
  `IsControllableImagAxis`, `controllabilityIndex`, and rational-matrix predicates.
- `Papers/arxiv-2609.07281/ScalarBound.lean`: Lemma 1 scalar constrained minimal
  settling time $T^*(\Omega)$.
- `Papers/arxiv-2609.07281/ParametricLyapunov.lean`: Lemma 2 single-PLE
  uniqueness, rationality, eigenvalue reflection, derivative lower bound Eq. (49), and
  imaginary-axis small-$\gamma$ limit.
- `Papers/arxiv-2609.07281/KrylovBasis.lean`: Luenberger canonical form reduction and high-gain
  similarity/congruence scaling operators.
- `Papers/arxiv-2609.07281/LyapunovFTS.lean`: trajectory directional derivative `systemLieDeriv`,
  piecewise-continuous Grönwall comparison, sharp repaired Lemma 3
  (`isExactFiniteTimeStable_of_lyapunov`), and Counterexamples A and B.
- `Papers/arxiv-2609.07281/NestedPLE.lean`: nested PLE solutions `nestedX`, `nestedY`, `nestedP`,
  Theorem 1 Items 1–3, Item 4 RHS, coupled Riccati identity, and sensitivity equations.
- `Papers/arxiv-2609.07281/JordanBasis.lean`: complex Hurwitz–imaginary Jordan reduction and
  small-$\gamma$ scaling blocks.
- `Papers/arxiv-2609.07281/DerivativeBounds.lean`: Theorem 1 Item 6 (Eq. (12)) two-sided
  Loewner derivative bounds `nestedPDeltaC` and `nestedPFactor`.
- `Papers/arxiv-2609.07281/HighGainScaling.lean`: Lemma 4 (Eqs. (34)–(36)) high-gain Luenberger
  limits and Theorem 1 Item 5 high-gain part ($c_1 > 0$).
- `Papers/arxiv-2609.07281/JordanNestedPLE.lean`: transfer of nested PLEs into complex
  Hurwitz–imaginary Jordan coordinates.
- `Papers/arxiv-2609.07281/JordanSmallGainModel.lean`: small-$\gamma$ scaled Jordan matrices and
  limiting positive-definite block-diagonal matrices $\Xi$, $\Theta$, $\Phi$.
- `Papers/arxiv-2609.07281/SmallGainLimitsXY.lean`: Lemma 5 parts 1–2 (Eqs. (44)–(45))
  convergence of scaled $X_J(\gamma)$ and $Y_J(\gamma)$.
- `Papers/arxiv-2609.07281/SmallGainScaling.lean`: Lemma 5 part 3 (Eq. (46)) and nonzero
  limit $\lim_{\gamma \downarrow 0} \gamma^{-1} P(\gamma) = P_0 \ge 0$.
- `Papers/arxiv-2609.07281/TheoremOne.lean`: small-$\gamma$ Item 4 and Item 5 ($c_2 > 0$),
  $\lim_{\gamma \downarrow 0} P(\gamma) = 0$, and full bundled Theorem 1 (`theorem_one`).
- `Papers/arxiv-2609.07281/ClosedLoopFlow.lean`: saturated feedback law `saturatedFeedback`,
  compact-interval Lipschitz bounds, trajectory existence/uniqueness on $[0, T)$ and $[0, \infty)$,
  and Loewner monotonicity of `nestedP`.
- `Papers/arxiv-2609.07281/PrescribedTimeTrajectory.lean`: time-varying Lyapunov function `lyapV`,
  certified ellipsoid `ellipsoid`, Lie derivative identities and bounds, and post-$T_{\mathrm{c}}$
  gain truncation (`remark_two_truncated_gain`).
- `Papers/arxiv-2609.07281/PrescribedTimeStabilization.lean`: reciprocal schedule
  `prescribedTimeGamma`, Theorem 2 (`theorem_two`), semi-global sufficiency/necessity equivalence
  (`semiGlobal_prescribedTime_iff_isControllableClosedLHP`), Remark 2 (`remark_two_prescribedTimeGamma`),
  and Section 4 Sirisena prescribed-time solvability (`sirisena_prescribedTime_solvable`).
- `Papers/arxiv-2609.07281/RefinedSchedule.lean`: pointwise factor `psiF`, improper-integral
  threshold `refinedThreshold`, inverse ODE schedule `refinedGamma`, exact prescribed-time
  stabilization (`solvesPrescribedTimeProblem_refinedGamma`), Remark 2 gain truncation
  (`remark_two_refinedGamma`), and Sirisena refined-threshold claims.
- `Papers/arxiv-2609.07281/NumericalExample.lean`: 4th-order Sirisena system (`sirisenaA`,
  `sirisenaB`), Kalman controllability, complex spectrum, explicit polynomial matrices `sirisenaX`,
  `sirisenaY`, `sirisenaP`, and closed-loop spectral properties.

## Formalization Notes

This document logs discrepancies identified in the compiled LaTeX source
`tac0906article.tex` (`arXiv:2609.07281v1`,
Qinyu Xie and Bin Zhou, *Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by
Bounded Linear Time-Varying Feedback*) together with the verified counterexamples and sharp
repaired statements formalized in `Papers/arxiv-2609.07281/LyapunovFTS.lean` under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`).

### 1. Lemma 3 (`tac0906article.tex:382–402`) — Missing `0 < c`, Regularity, and Sublevel Restriction on the Upper Norm Bound

### Source Statement Discrepancies

In `tac0906article.tex:382–402` (`arXiv:2609.07281v1`), Lemma 3 states a
time-varying Lyapunov criterion for exact $T$-finite-time stability ($T$-FTS) on $[0, T)$ using a
level parameter $c$ in Eq. (17) ($\dot{V}(t,x)|_{(1)} \le \mu(t) V(t,x)$ whenever
$V(t,x) \le c$), concluding:
1. the system is exact $T$-FTS on $\{x \mid V(0,x) \le c\}$,
2. the global upper state-norm bound
   $$v_1(\|x(t)\|) \le \frac{\kappa_2(0)}{\kappa_1(t)} \exp\left(\int_0^t \mu(s)\,\mathrm{d}s\right) v_2(\|x(0)\|)$$
   holds at line 399 without restricting $x(0)$ to $\{x \mid V(0,x) \le c\}$, and
3. the lower state-norm bound holds on $[0, T)$.

Three hypotheses/scope constraints are omitted in the compiled source text:
1. **Positivity $c > 0$**: Eq. (17) allows $c = 0$, which makes the implication
   $V(t,x) \le 0 \implies \dot{V}(t,x) \le \mu(t) V(t,x)$ vacuous away from the origin (where
   $V(t,x) = 0$ and $\dot{V}(t,0) = 0$) while still satisfying the stated $T$-FTS function
   condition on $\mu$ and $\kappa_1$.
2. **Differentiability / chain-rule regularity of $V$**: the proof applies the chain rule along
   trajectories to relate `systemLieDeriv` to the time derivative of $t \mapsto V(t, x(t))$,
   requiring differentiability of $(t,x) \mapsto V(t,x)$ on $[0, T) \times \mathbb{R}^n$.
3. **Sublevel restriction $V(0, x(0)) \le c$ on the upper norm estimate (line 399)**: without
   assuming $V(0, x(0)) \le c$, trajectories starting outside $\{x \mid V(0,x) \le c\}$ never
   enter the region where Eq. (17) applies, even when $c > 0$ and the system arises from
   the closed-loop Theorem 2 controller itself.

### Verified Counterexamples on `EuclideanSpace ℝ (Fin 1)`

Both literal statement failures are formally verified in `Papers/arxiv-2609.07281/LyapunovFTS.lean`
under standard Lean axioms:

- **Counterexample A ($c = 0$, failing Lyapunov stability and exact $1$-FTS)**:
  With $T = 1$, $c = 0$, $f(t,x) = \frac{2}{1-t} x$ (`counterexampleAField`),
  $V(t,x) = \|x\|^2$ (`counterexampleALyap`), $v_1(s) = v_2(s) = s^2$, $\kappa_1 = \kappa_2 = 1$,
  $\nu(t) = \frac{4}{1-t}$, and $\mu(t) = -\frac{1}{1-t}$:
  - `Papers.arxiv_2609_07281.counterexampleA_satisfies_hypotheses` proves all stated
    hypotheses of Lemma 3 (with $c = 0$), including differentiability of $V$ and the $T$-FTS
    property of $\int_0^t \mu(s)\,\mathrm{d}s - \ln \kappa_1(t)$;
  - `Papers.arxiv_2609_07281.not_isLyapunovStableOn_counterexampleA` and
    `Papers.arxiv_2609_07281.not_isExactFiniteTimeStable_counterexampleA` refute Lyapunov
    stability and exact $1$-FTS via the explicit escaping trajectories $x(t) = (1-t)^{-2} x_0$.

- **Counterexample B ($c = 4 > 0$, failing the unrestricted upper norm bound at line 399)**:
  On the 1D closed-loop single-integrator system from `tac0906article.tex:438–532` with $A = 0$
  (`counterexampleBA`), $B = 1$ (`counterexampleBB`), $T = 3$, $\gamma_0 = 1$, $\eta = 0$,
  $c = 4$, $\gamma(t) = \frac{3}{3-t}$ (`counterexampleBGamma`),
  $U(t,x) = -\gamma(t) x$ (`counterexampleBController`), and
  $V(t,x) = 4\gamma(t)^2 \|x\|^2$ (`counterexampleBLyap`):
  - `Papers.arxiv_2609_07281.counterexampleB_isControllableClosedLHP` verifies the paper's
    standing Assumption 1 (`IsControllableClosedLHP`),
  - `Papers.arxiv_2609_07281.counterexampleB_satisfies_hypotheses` verifies all hypotheses of
    Lemma 3 including $0 < c = 4$,
  - `Papers.arxiv_2609_07281.isTrajectoryOn_counterexampleBTraj` verifies that
    $x(t) = 4 - t$ (`counterexampleBTraj`) is a saturated closed-loop trajectory on $[0, 3)$, and
  - `Papers.arxiv_2609_07281.counterexampleB_violates_upper_bound` proves that
    $V(0, x(0)) = 64 > 4$ and at $t = 14/5 \in [0, 3)$ the unrestricted line-399 upper bound
    fails strictly: $\frac{16}{15} < \frac{36}{25} = \|x(14/5)\|^2$.

### Sharp Repair and Downstream Proofs

Adding the three sharp conditions (`hc : 0 < c`, differentiability of `Function.uncurry V` on
`Set.Ico 0 T ×ˢ Set.univ`, and `V 0 (x 0) ≤ c` on the upper state-norm bound while retaining the
lower state-norm bound unconditionally) yields the repaired theorem
`Papers.arxiv_2609_07281.isExactFiniteTimeStable_of_lyapunov` in
`Papers/arxiv-2609.07281/LyapunovFTS.lean`.

Every downstream theorem in the paper (Theorem 2 `theorem_two`, semi-global stabilization
`semiGlobal_prescribedTime_stabilization`, Remark 1 `solvesPrescribedTimeProblem_refinedGamma`,
Remark 2 `remark_two_prescribedTimeGamma` and `remark_two_refinedGamma`, and Section 4 Sirisena
results `sirisena_prescribedTime_solvable` and `sirisena_refinedTime_solvable`) applies Lemma 3's
upper estimate strictly inside the certified sublevel set $\{x \mid V(0, x) \le 4\} = \mathscr{E}(\gamma_0)$
and is completely proved.
