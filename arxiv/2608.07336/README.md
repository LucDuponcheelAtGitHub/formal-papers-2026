# Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic Programming (`arXiv:2608.07336v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, lemmas, algorithms,
game-theoretic MPC formulations, and source repairs for *Solving Monotone Linear-Quadratic
Generalized Nash Equilibrium Problems via Quadratic Programming* by Alberto Bemporad and
Tatiana Tatarenko (`arXiv:2608.07336v1`). All formalized theorems are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic Programming*
- **Author(s)**: Alberto Bemporad, Tatiana Tatarenko
- **Copyright**: Copyright © 2026 Alberto Bemporad, Tatiana Tatarenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07336 (`arXiv:2608.07336v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes on Numerical Experiments

- Every theoretical result in Sections 2–6 and Appendix A.1 of `main.tex`
  is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Table 1 (`tab:random-lqgne`) and Figure 1 (`fig:mpc_timing`, timing plot assets not packaged
  with `main.tex`) report Python/DAQP/Clarabel CPU-time experiments
  on random instances and are not re-implemented as runtime benchmarks; the underlying mathematical
  structures from Sections 7.1 and 7.2 are verified via concrete deterministic witnesses in Lean
  (`exists_nonStrictlyMonotone_invertible_twoPlayer_game` in `VariableElimination.lean`,
  `exists_nonPotential_unbounded_apg_rates` and
  `exists_nonPotential_compactBox_apg_and_extragradient_rates` in `RateComparison.lean`, and the
  strongly monotone 2-agent GT-MPC instance structured after Section 7.2,
  `exists_stronglyMonotone_mpc_benchmark`, in `MPCBenchmark.lean`).
- Six source formula/statement discrepancies found during formalization are logged with explicit
  counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Optimization.FirstOrder.GulerProximal` — Set-constrained proximal operators,
  Tikhonov minimum-norm selection (`Optimization.tendsto_tikhonovRegPoint_minNorm`), and Güler's
  accelerated proximal-point method (`Optimization.guler_prox_sub_le_sum_sqrt`).
- `PaperLib.Optimization.GameTheory.Korpelevich` — Stampacchia and restricted Minty gap
  functionals, Minty-to-Stampacchia gap transfer, and Nemirovski's $\mathcal{O}(1/K)$ ergodic
  Minty-gap rate (`GameTheory.mintyGap_ergodicExtragradient_le`) and $\mathcal{O}(1/\sqrt{K})$
  ergodic Stampacchia-gap rate (`GameTheory.stampacchiaGap_ergodicExtragradient_le_of_diam`) built
  on `Optimization.extragradient*` from `PaperLib.Optimization.Minimax.Extragradient`.

### Paper Modules (`namespace Papers.arxiv_2608_07336`)

- `Papers/arxiv_2608_07336.lean` — Top-level entry point importing all eleven modules below.
- `Papers/arxiv_2608_07336/ProblemFormulation.lean` — Section 2 problem setup, polyhedral shared
  constraints, affine pseudogradient monotonicity, `IsGNE`, `IsAppGNE`, `IsVGNE`, joint KKT
  characterization (`isVGNE_iff_exists_isJointKKT`), augmented game, and a non-potential
  non-variational GNE benchmark (`exists_isGNE_not_isVGNE_nonPotential`).
- `Papers/arxiv_2608_07336/QPReformulation.lean` — Section 3 potential-game QP, Frank–Wolfe
  primal-dual QP attainment and zero-optimal-value v-GNE characterization
  (`lem_qp_reformulation`), compact/strongly monotone existence, and complementarity-gap $\varepsilon$-appGNE
  certification (`isAppGNE_of_primalDualQP_le`).
- `Papers/arxiv_2608_07336/ExtragradientRates.lean` — Section 2.1 primal and augmented-game
  extragradient algorithms, Section 4.4 ergodic Minty/Stampacchia gap rates, and divergence
  counterexample for the literal equations `(7d)–(7f)` (`exists_literalAugForwardSeq_diverges`).
- `Papers/arxiv_2608_07336/RegularizationAndProximal.lean` — Section 4.1 Tikhonov QP regularization
  (`prop_eps_gne_eq`), Remark 4.2 minimum primal-dual norm convergence and primal norm
  counterexample (`exists_regPrimalX_limit_ne_minNorm_isVGNE`), and Section 4.2 accelerated
  proximal-point QP iterations (`prop_acc_pp`).
- `Papers/arxiv_2608_07336/AcceleratedGradient.lean` — Section 4.3 FISTA/Nesterov equivalence and
  $\mathcal{O}(1/k^2)$-appGNE guarantee (`prop_acc_gd`), together with counterexamples for line 502
  (`exists_literalApgSeq_stationary_not_appGNE`) and line 519
  (`exists_apg_complGap_gt_literal_z1_bound`).
- `Papers/arxiv_2608_07336/RateComparison.lean` — Remark 4.4 proximal Hessian conditioning
  (`posDef_proxSubproblemHessian`, `tendsto_inv_proxParam_atTop`), Section 4.4 rate dominance
  $\mathcal{O}(1/k^2) = o(1/\sqrt{k})$ (`apg_vs_extragradient_rate_comparison`), and non-potential
  unbounded/compact-box benchmarks.
- `Papers/arxiv_2608_07336/VariableElimination.lean` — Section 5.1 & Appendix A.1 reduced dual QP
  (`lem_qp_dual`), full-row-rank equality reduction, strict-monotonicity invertibility criterion,
  non-strictly-monotone invertible benchmark, reduced-QP accelerated proximal-point method, and
  counterexample to line 610 (`exists_reducedDual_literal_stop_negative`).
- `Papers/arxiv_2608_07336/GameTheoreticMPC.lean` — Section 5.1 linear-system assembly identities
  and Section 6 discrete-time LTI dynamics, finite-horizon tracking cost, and sparse GT-MPC
  LQ-GNEP casting (`isMonotonePseudograd_mpcSparse`, `mem_mpcSparseConstraintSet_iff`).
- `Papers/arxiv_2608_07336/MPCCondensing.lean` — Sparse GT-MPC equilibrium/QP reformulation,
  linear state rollout elimination (`mpcCondLift`, `mem_mpcSparseConstraintSet_mpcCondLift_iff`),
  and condensed equality-free GT-MPC LQ-GNEP casting (`lqPlayerCost_mpcCond_add_offset`,
  `mpcCond_qp_reformulation` under explicit `(Matrix.symPart F_cond).PosSemidef`).
- `Papers/arxiv_2608_07336/MPCCondensingEquivalence.lean` — Unconditional monotonicity and exact
  `IsAppGNE`/`IsGNE`/`IsVGNE` sparse-vs-condensed equivalence under decoupled inputs
  (`IsMPCDecoupledInput B`, `mpcCond_qp_reformulation_of_decoupled`), together with coupled-input
  counterexamples (`exists_coupled_B_mpcCond_nonMonotone`,
  `exists_coupled_B_mpcCond_equilibrium_mismatch`).
- `Papers/arxiv_2608_07336/MPCBenchmark.lean` — Concrete strongly monotone non-potential 2-agent
  GT-MPC witness structured after Section 7.2 (`exists_stronglyMonotone_mpc_benchmark`).

## Verification Scope

All declarations in `Papers.arxiv_2608_07336` and the supporting `PaperLib` modules compile
with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). See [Formalization Notes](#formalization-notes) for all documented source discrepancies.

## Formalization Notes

The items below document mathematical discrepancies identified in
`main.tex` (`arXiv:2608.07336v1`, *Solving Monotone Linear-Quadratic
Generalized Nash Equilibrium Problems via Quadratic Programming* by Alberto Bemporad and
Tatiana Tatarenko), together with Lean 4 counterexamples and sharp repairs proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2608_07336`.

---

### 1. Augmented-Game Extragradient Corrector Base Point (`eq:extragradient_aug`, lines 191–193)

- **Source location**: `main.tex`, equations `(7d)–(7f)` (lines 191–193).
- **Discrepancy**: Equations `(7d)–(7f)` write the extrapolated vector $(\bar{x}^k, \bar{\lambda}^k,
  \bar{\nu}^k)$ in place of $(x^k, \lambda^k, \nu^k)$ as the base point of the second update:
  $$x^{k+1} = \bar{x}^k - \beta(F\bar{x}^k + f + A^\top \bar{\lambda}^k + E^\top \bar{\nu}^k),$$
  $$\lambda^{k+1} = [\bar{\lambda}^k - \beta(b - A\bar{x}^k)]_+, \qquad \nu^{k+1} = \bar{\nu}^k - \beta(e - E\bar{x}^k).$$
  This turns each iteration into two consecutive projected forward steps rather than a Korpelevich
  extragradient step.
- **Counterexample (`Papers.arxiv_2608_07336.exists_literalAugForwardSeq_diverges`)**: On a
  monotone 1-player equality-constrained LQ-GNEP ($Q = 0$, $c = 0$, $A = 0$, $E = [1]$, $e = 0$)
  with unique v-GNE $0$, unique joint KKT triple $(0, 0)$, and augmented Lipschitz constant
  $L_{\mathrm{aug}} = 1$, starting from $z^0 = (1, 0)$ yields
  $\|z^k_{\mathrm{lit}}\|_2 = (1 + \beta^2)^k \to \infty$ for every $\beta > 0$ (in particular,
  for every $0 < \beta < 1 / L_{\mathrm{aug}}$).
- **Repair (`augExtragradientStep_packPrimalDual`,
  `exists_isJointKKT_tendsto_augExtragradientSeq`)**: Using $(x^k, \lambda^k, \nu^k)$ as the base
  point while evaluating the augmented pseudogradient at $(\bar{x}^k, \bar{\lambda}^k, \bar{\nu}^k)$
  preserves nonnegative-orthant clipping and restores convergence to a joint KKT point for every
  $0 < \beta < 1 / L_{\mathrm{aug}}$.

---

### 2. Tikhonov Regularization Primal Norm Selection (Remark 4.2, line 401)

- **Source location**: `main.tex`, Remark 4.2 (line 401).
- **Discrepancy**: Remark 4.2 states that because the regularized primal-dual QP solution
  $(x(\rho), \lambda(\rho), \nu(\rho))$ converges as $\rho \to 0^+$ to the minimum-Euclidean-norm
  optimal primal-dual solution $(x^\star_{\min}, \lambda^\star_{\min}, \nu^\star_{\min})$ of
  `(eq:QP)`, *"in particular, $x(\rho)$ converges to the minimum-norm v-GNE of `(eq:QPi)` among
  the game's possibly infinitely many equilibria."* Minimizing the joint primal-dual norm
  $\sqrt{\|x\|_2^2 + \|\lambda\|_2^2 + \|\nu\|_2^2}$ over joint KKT triples does not in general
  minimize $\|x\|_2$ over the v-GNE set because the KKT multipliers $(\lambda, \nu)$ depend affinely
  on $x$.
- **Counterexample (`Papers.arxiv_2608_07336.exists_regPrimalX_limit_ne_minNorm_isVGNE`)**: On a
  2-player monotone LQ-GNEP with symmetric player Hessians and compact nonempty polyhedral shared
  constraint set $[-1, 1] \times \{0\}$, the v-GNE set is infinite and $0$ is the unique
  minimum-norm v-GNE, yet for every $\rho > 0$ the regularized primal solution equals $(-1/2, 0)$
  and converges as $\rho \to 0^+$ to $(-1/2, 0) \neq 0$.
- **Repair (`tendsto_regPrimalDualSol_minNormJointKKT`, `tendsto_regPrimalX_minNormJointKKT`,
  `isVGNE_fst_minNormJointKKT`)**: As $\rho \to 0^+$, $(x(\rho), \lambda(\rho), \nu(\rho))$
  converges to `minNormJointKKT` (the minimum joint primal-dual norm optimal triple of `(eq:QP)`),
  and its primal component is a v-GNE of the game.

---

### 3. Missing Factor of $2$ in the APG Gradient (`eq:APG`, line 502)

- **Source location**: `main.tex`, Section 4.3, `\label{eq:APG}`
  (lines 500–508; specifically line 502).
- **Discrepancy**: Line 502 writes $\nabla f_k = [f + (F_s \bar{x}^k)^\top,\; b^\top,\; e^\top]^\top$
  for the gradient of the smooth quadratic objective $x^\top F_s x + f^\top x + b^\top \lambda +
  e^\top \nu$ in `(eq:non-smooth)`, omitting the factor of $2$ on $F_s \bar{x}^k$ (while line 498
  correctly sets the gradient Lipschitz constant to $L = 2\|F_s\|_2$).
- **Counterexample (`Papers.arxiv_2608_07336.exists_literalApgSeq_stationary_not_appGNE`)**: On
  a strictly monotone 1-player inequality-constrained LQ-GNEP with $L = 2\|F_s\|_2 = 2$ and
  feasible $z^0 = (3, 1)$, iterating `\label{eq:APG}` (lines 500–508) with the literal gradient
  `literalApgGrad` keeps all iterates stationary at $z^k = z^0$ for every $k \in \mathbb{N}$ with
  constant complementarity gap $2$ and unilateral suboptimality $1/2$ (`¬ IsAppGNE ... ε z₀` for
  any $\varepsilon < 1/2$).
- **Repair (`primalDualQPGrad`, `hasGradientAt_primalDualQPPackedObj_grad`, `prop_acc_gd`)**:
  Using the exact gradient $[2 F_s \bar{x}^k + f,\; b,\; e]$ with Lipschitz constant $L = 2\|F_s\|_2$
  yields the $\mathcal{O}(1/k^2)$-appGNE convergence rate.

---

### 4. Initial Iterate Index in the APG Complementarity Bound (line 519)

- **Source location**: `main.tex`, Section 4.3 (line 519).
- **Discrepancy**: Line 519 states
  $(\lambda^k)^\top (b - A x^k) \le \frac{4\|F_s\|_2\,\|z^1 - z^\star\|^2}{(k + 1)^2}$
  using $\|z^1 - z^\star\|^2$ in the numerator rather than the initial distance $\|z^0 - z^\star\|^2$
  from Beck and Teboulle (2009, Theorem 4.4).
- **Counterexample (`Papers.arxiv_2608_07336.exists_apg_complGap_gt_literal_z1_bound`)**: On a
  strictly monotone 1-player game with $L = 2\|F_s\|_2 = 2$ and optimal point $z^\star = (2, 0)$,
  starting from feasible $z^0 = (27/10, 7/10)$ produces $z^1 = (21/10, 1/10)$, satisfying
  $(\lambda^1)^\top (b - A x^1) = 11/100 > 2/100 = 4\|F_s\|_2 \|z^1 - z^\star\|^2 / (1 + 1)^2$,
  whereas the bound with $\|z^0 - z^\star\|^2$ holds ($11/100 \le 98/100$).
- **Repair (`apgSeq_complSlack_eq_and_le`, `apgCanonicalSeq_complSlack_le`, `prop_acc_gd`)**:
  Replacing $\|z^1 - z^\star\|^2$ with $\|z^0 - z^\star\|^2$ holds for every $k \ge 1$.

---

### 5. Reduced-QP Proximal Stopping Criterion (Section 5.1, line 610)

- **Source location**: `main.tex`, Section 5.1 (line 610).
- **Discrepancy**: Line 610 prints the stopping quantity as
  $\varepsilon^{k+1} = (\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0) -
  \frac{\rho}{2} \|\lambda^{k+1} - \lambda^k\|_2^2$, subtracting the proximal penalty from the
  *unregularized* dual QP objective rather than from the proximal subproblem optimal value
  $V_{\mathrm{prox}}^{k+1} = (\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0) +
  \frac{1}{2\gamma_k}\|\lambda^{k+1} - \bar\lambda^k\|_2^2$.
- **Counterexample (`Papers.arxiv_2608_07336.exists_reducedDual_literal_stop_negative`)**: On a
  strictly monotone 1-player constrained LQ-GNEP ($\min_{x \le 0} \frac{1}{2} x^2 + x$) with
  $\rho = 1$ ($\gamma = 1$) and $\lambda^0 = 1$, $\lambda^1 = 0$, the literal display evaluates to
  $-1/2 < 0$, which cannot certify `IsAppGNE`.
- **Repair (`reducedDualGuler_prox_stop_eq`, `isAppGNE_reducedDualGulerSeq`)**: Subtracting the
  proximal penalty term from the proximal subproblem value $V_{\mathrm{prox}}^{k+1}$ recovers the
  nonnegative complementarity gap $(\lambda^{k+1})^\top (H_s \lambda^{k+1} + q_0) \ge 0$, which
  certifies an $\varepsilon$-appGNE.

---

### 6. Condensed GT-MPC Monotonicity and Equilibrium Equivalence Under Coupled Inputs (Section 6, lines 665–666)

- **Source location**: `main.tex`, Section 6 (`\label{sec:mpc}`, lines
  665–666).
- **Discrepancy**: Lines 665–666 state that eliminating the predicted state variables $x^i_k$ yields
  a condensed LQ-GNEP with shared inequality constraints that can be solved by the paper's methods
  (which assume monotonicity of the pseudogradient `\label{assum:mon}` and compute a v-GNE). When
  the agents' LTI models `\label{eq:mpc_dyn_state}` have cross-player input coupling $B^i_j \ne 0$
  ($j \ne i$), substituting $x^i_k$ out of the shared equality constraints couples other players'
  inputs into agent $i$'s cost and removes the shared equality multipliers $\nu$ from the variational
  inequality:
  1. Even with $Q_y^{(i)}, Q_{\Delta u}^{(i)} \succ 0$ and $q_{\varepsilon,2} > 0$ (which makes the
     sparse game unconditionally monotone), the condensed pseudogradient matrix can fail
     monotonicity (`¬ (Matrix.symPart F_cond).PosSemidef`).
  2. Even when $(F_{\mathrm{cond}})_s \succ 0$ (strongly monotone condensed game), condensed and
     sparse variational/Nash equilibria need not coincide under `mpcCondLift` and `mpcCondProj`.
- **Counterexamples (`Papers.arxiv_2608_07336.exists_coupled_B_mpcCond_nonMonotone`,
  `Papers.arxiv_2608_07336.exists_coupled_B_mpcCond_equilibrium_mismatch`)**:
  - `exists_coupled_B_mpcCond_nonMonotone`: On a 2-player, $T = 1$ GT-MPC instance with $A^i = 0$,
    $C^i = 1$, $Q_y^{(i)} = Q_{\Delta u}^{(i)} = 1$, $q_{\varepsilon,1} = q_{\varepsilon,2} = 1$,
    $B^1 = [1, 10]$, and $B^2 = [0, 1]$, the sparse game is monotone, yet on $v = (1, -1, 0, 0)$ we
    have $v^\top (F_{\mathrm{cond}})_s v = -12 < 0$, violating `IsMonotonePseudograd`.
  - `exists_coupled_B_mpcCond_equilibrium_mismatch`: Setting $B^1 = [1, 1]$, $r^1 = 1$, $r^2 = 0$
    with nonbinding bounds $[-100, 100]$ yields `(Matrix.symPart F_cond).PosDef`, yet the unique
    condensed v-GNE (and GNE) has $(\Delta u_1, \Delta u_2) = (1/2, 0)$ whose lift `mpcCondLift`
    is not a sparse v-GNE, while the sparse v-GNE (and GNE) with $(\Delta u_1, \Delta u_2) =
    (2/5, 1/5)$ projects via `mpcCondProj` to a profile that is neither a condensed GNE nor a
    condensed v-GNE.
- **Repair (`MPCCondensing.lean`, `MPCCondensingEquivalence.lean`)**:
  - For general coupled $B^i$, `mpcCond_qp_reformulation` explicitly requires
    `(Matrix.symPart F_cond).PosSemidef` (verified directly on coupled benchmarks such as
    `MPCBenchmark.lean`).
  - Under player-decoupled input matrices `IsMPCDecoupledInput B` ($B^i_j = 0$ for $j \ne i$),
    condensed monotonicity (`isMonotonePseudograd_mpcCond_of_decoupled`), the equality-free
    condensed QP reformulation (`mpcCond_qp_reformulation_of_decoupled`), and full `IsAppGNE`,
    `IsGNE`, and `IsVGNE` equivalence between sparse and condensed GT-MPC games hold unconditionally
    (`isAppGNE_mpcCond_iff_isAppGNE_mpcSparse_lift_of_decoupled`,
    `isGNE_mpcCond_iff_isGNE_mpcSparse_lift_of_decoupled`,
    `isVGNE_mpcCond_iff_isVGNE_mpcSparse_lift_of_decoupled`).
