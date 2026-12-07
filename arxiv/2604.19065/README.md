# Last-Iterate Guarantees for Learning in Co-coercive Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the main mathematical results from Siddharth Chandak, Ramanan Tamizholi,
and Nicholas Bambos, *Last-Iterate Guarantees for Learning in Co-coercive Games*
(`arXiv:2604.19065v1`).

## Formalization Notes

Formalization notes for Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, *Last-Iterate
Guarantees for Learning in Co-coercive Games* (`arXiv:2604.19065v1`,
`main_arXiv.tex`).

### 1. Boundary index $t = 0$ in the $b = 2/3$ logarithmic bound (Lemma 5 and Theorem 3)

#### Source location and statement

In `main_arXiv.tex` (`arXiv:2604.19065v1`):

- **Section IV, Theorem 3** (lines 313–322) and **Appendix A-C**
  (lines 530–532): states that for all $t \ge 0$, when $\mathfrak{b} = 2/3$,
  $$\mathbb{E}\bigl[\|\mathbf{v}(\mathbf{x}_t)\|^2\bigr] \le \frac{C_3 \log(t + 1)}{(t + 1)^{1/3}}.$$
- **Section V, Lemma 5** (lines 388–397): states that for all
  $t \ge 0$, when $\mathfrak{b} = 2/3$,
  $$\mathbb{E}\bigl[\|\mathbf{v}(\mathbf{z}_t)\|^2\bigr] \le
  \frac{\Gamma_7 \log(t + 1)}{(t + 1)^{1/3}}.$$
- **Appendix B-E** (line 859) and **Appendix A-C** (line 532): line 859 defines
  $$\Gamma_7 \coloneqq \frac{\Gamma_4 T_0^{2/3}}{\log 2} + 6 \Gamma_5 T_0^{2/3},$$
  which absorbs the constant $\Gamma_4 T_0^{2/3}$ into $\log(t + 1) / (t + 1)^{1/3}$ using
  $\log(t + 1) \ge \log 2$ — an inequality that requires $t \ge 1$ and fails at $t = 0$.
  Similarly, line 532 absorbs $\frac{2\Gamma_3}{\lambda^2 (t + 1)^{1/3}}$ into
  $C_3 \frac{\log(t + 1)}{(t + 1)^{1/3}}$ for $t \ge 1$ using $1 \le \frac{\log(t + 1)}{\log 2}$
  (formalized via `Papers.arxiv_2604_19065.lastIterConstC₃` with
  $C_3 = 2\Gamma_7 + \frac{2\Gamma_3}{\lambda^2 \log 2}$).

#### Counterexample at $t = 0$

When $t = 0$, $\log(t + 1) = \log 1 = 0$, so the right-hand side evaluates to $0$ regardless of the
positive constants $\Gamma_7$ or $C_3$. However, for the Section II-A.1 two-player non-separable
quadratic game `quadGrad twoPlayerQuadMatrix` with $\lambda = 1/2$, admissible stepsize parameters
$T_0 = 4$, $b = 2/3$, and deterministic initial profile
$x_0(\omega) = (1, 1) = \text{twoPlayerEigenvectorNegTwo} \notin \mathcal{X}^*$ (with zero noise
$M = 0$, $\sigma = 0$), all standing hypotheses hold, yet at $t = 0$:
$$\mathbb{E}\bigl[\|\mathbf{v}(\mathbf{x}_0)\|^2\bigr] =
\mathbb{E}\bigl[\|\mathbf{v}(\mathbf{z}_0)\|^2\bigr] = 8 > 0 =
\frac{C_3 \log(0 + 1)}{(0 + 1)^{1/3}}.$$

#### Compiling Lean counterexample theorems

Both statements are refuted directly in Lean 4 in `Papers/arxiv_2604_19065/MainResults.lean`:

- `Papers.arxiv_2604_19065.not_exists_pos_lastIter_log_add_one_at_zero_twoPlayerQuadMatrix`
- `Papers.arxiv_2604_19065.not_exists_pos_modLastIter_log_add_one_at_zero_twoPlayerQuadMatrix`

#### Formalization resolution

In `Stepsize.lean`, `Trajectory.lean`, and `MainResults.lean`, both corrected versions are proved
unconditionally:

1. **Literal $\log(t + 1)$ bound for $t \ge 1$**:
   `double_sum_div_sum_stepsize_le_of_eq_two_thirds` (`Stepsize.lean`),
   `Ez_le_of_eq_two_thirds` and `Ex_le_of_eq_two_thirds` (`Trajectory.lean`), and
   `integral_norm_v_modIter_sq_le_of_eq_two_thirds` and
   `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds` (`MainResults.lean`).
2. **Shifted $\log(t + 2)$ bound for all $t \ge 0$**:
   `double_sum_div_sum_stepsize_le_of_eq_two_thirds_log_add_two` (`Stepsize.lean`),
   `Ez_le_of_eq_two_thirds_log_add_two` and `Ex_le_of_eq_two_thirds_log_add_two`
   (`Trajectory.lean`), and
   `integral_norm_v_modIter_sq_le_of_eq_two_thirds_log_add_two` and
   `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds_log_add_two` (`MainResults.lean`).

## Source & Attribution

- **Title**: Last-Iterate Guarantees for Learning in Co-coercive Games
- **Author(s)**: Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos
- **Copyright**: Copyright © 2026 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2604.19065> (`arXiv:2604.19065v1`, submitted 2026-04-21,
  updated 2026-04-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Per Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed source material and this
  adaptation are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated Lean 4 formalization adapted from the preprint, translating and formalizing the
  mathematical definitions, lemmas, and convergence theorems into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2604_19065` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, custom axioms,
or unproven conjecture hypotheses.

The formalization covers:

1. **Co-coercive Continuous Games & Benchmark Examples (`Games.lean`)**:
   - $N$-player continuous games (`ContinuousGame N d`) on $\mathbb{R}^{Nd}$, individual player
     gradients (`playerGrad`), joint gradient operator $\mathbf{v}(\mathbf{x})$ (`gameGrad`),
     pure Nash equilibria (`IsNashEquilibrium`), $\lambda$-co-coercivity (`IsCocoerciveGameOp`),
     closedness and convexity of the Nash equilibrium set $\mathcal{X}^*$ (`nashEqSet`), and
     equivalence between pure Nash equilibria and zeros of $\mathbf{v}$ under co-coercivity.
   - Section II-A examples: symmetric NSD quadratic games (`isCocoerciveGameOp_quadGrad`,
     `isCocoerciveGameOp_quadGrad_minEigenvalue`), the two-player non-separable quadratic game
     (`twoPlayerQuadMatrix`, $\lambda = 1/2$), and the $N$-player concave aggregate potential game
     (`aggregateContinuousGame N φ γ`, $\lambda = 1/(\gamma N)$).
2. **Admissible Stepsizes & Summation Estimates (`Stepsize.lean`)**:
   - Polynomial stepsizes $\beta_t = (t + T_0)^{-b}$ with $b \in (1/2, 1)$ and
     $T_0 \ge \max\{1, \lambda^{-1/b}, (2b)^{1/(1-b)}\}$ (`IsAdmissibleStepsize`), non-summability,
     square-summability, $\beta_t - \beta_{t+1} \le \frac{1}{2}\beta_t^2$, auxiliary noise-weight
     bound $S_t \le 2\beta_t$, and three-regime double-summation rate bounds.
3. **ODE Lyapunov, Pathwise Trajectory Convergence & Rate Algebra (`Trajectory.lean`)**:
   - Continuous-time Lyapunov dissipation for $\dot{\mathbf{x}} = \mathbf{v}(\mathbf{x})$,
     deterministic single-path convergence to $\mathcal{X}^*$ and to a limiting Nash equilibrium in
     proper inner product spaces, and deterministic sequence rate derivations for Theorem 2,
     Lemma 5, and Theorem 3.
4. **Stochastic Gradient Dynamics & Lemma 1 (`Dynamics.lean`)**:
   - Stochastic gradient play recursion (`sgdIter`), averaged noise $\mathbf{U}_t$ (`avgNoise`),
     modified iterates $\mathbf{z}_t = \mathbf{x}_t - \mathbf{U}_t$ (`modIter`), residual
     perturbations (`resPerturb`), affine-variance martingale difference noise model
     (`IsMartingaleNoiseModel`), adaptedness and $L^2$ integrability, and Lemma 1 (one-step
     Robbins–Siegmund inequality in conditional, `IsAlmostSupermartingale`, and unconditional
     expectation forms).
5. **Mean-Square Iterate, Residual & Averaged-Noise Moment Bounds (`MomentBounds.lean`)**:
   - Lemma 2 ($\mathbb{E}[\|\mathbf{x}_t - \mathbf{x}^*\|^2] \le \Gamma_1$), Lemma 3
     ($\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le \Gamma_2$), and
     Lemma 4(a, b, c) ($\mathbb{E}[\|\mathbf{x}_t - \mathbf{z}_t\|^2] =
     \mathbb{E}[\|\mathbf{U}_t\|^2] \le \Gamma_3 \beta_t$,
     $\sum_{i=0}^t \beta_i \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2] \le \Gamma_4$, and
     $\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] - \Gamma_5 \sum_{j=i}^{t-1} \beta_j^2 \le
     \mathbb{E}[\|\mathbf{v}(\mathbf{z}_i)\|^2]$).
6. **Main Theorems 1–3 & Lemma 5 (`MainResults.lean`)**:
   - **Theorem 1** (`ae_tendsto_infDist_nashEqSet_zero`,
     `ae_exists_mem_nashEqSet_and_tendsto`): almost sure convergence of $\mathbf{x}_t$ to
     $\mathcal{X}^*$ and pointwise almost sure convergence to a random Nash equilibrium in proper
     inner product spaces.
   - **Theorem 2** (`time_avg_integral_norm_v_sgdIter_sq_le`,
     `exists_pos_time_avg_integral_norm_v_sgdIter_sq_le`): time-average rate
     $\frac{1}{t+1}\sum_{i=0}^t \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le
     C_1 / (t + 1)^{1 - b}$.
   - **Lemma 5 & Theorem 3** (`exists_pos_integral_norm_v_modIter_sq_le_piecewise`,
     `exists_pos_integral_norm_v_sgdIter_sq_le_piecewise`): three-regime last-iterate mean-square
     residual rates for $\mathbf{z}_t$ and $\mathbf{x}_t$, together with end-to-end instantiations on
     the two-player quadratic game and the $N$-player aggregate potential game, a genuinely noisy
     ($\sigma = 1 > 0$, $M \neq 0$) fair-coin witness
     (`exists_nonzero_noise_twoPlayerQuadMatrix_convergence`), and compiling counterexamples to the
     literal $t = 0$ bound for $b = 2/3$
     (`Papers.arxiv_2604_19065.not_exists_pos_lastIter_log_add_one_at_zero_twoPlayerQuadMatrix`,
     `Papers.arxiv_2604_19065.not_exists_pos_modLastIter_log_add_one_at_zero_twoPlayerQuadMatrix`).

See `## Formalization Notes` for details on the boundary-index discrepancy at $t = 0$ in the
$b = 2/3$ logarithmic bound.
