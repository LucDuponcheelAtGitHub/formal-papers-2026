# Complex Markets and Mean Field Games: Beyond Basic Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Agustín Muñoz González, *"Complex Markets and Mean Field Games: Beyond
Basic Models"* (`arXiv:2603.17539v1`).

## Source & Attribution

* **Title**: *Complex Markets and Mean Field Games: Beyond Basic Models*
* **Author(s)**: Agustín Muñoz González (Departamento de Matemáticas, Facultad de Ciencias Exactas
  y Naturales, Universidad de Buenos Aires, Buenos Aires, Argentina)
* **Copyright**: Copyright © 2026 Agustín Muñoz González (retained under the Creative Commons
  Attribution 4.0 International license; no separate copyright line was included in the compiled
  LaTeX source)
* **Source**: <https://arxiv.org/abs/2603.17539> (`arXiv:2603.17539v1`, submitted 2026-03-18;
  `arXiv:math.OC`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (Legal Code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2603.17539.lean`,
  `Papers/arxiv-2603.17539/*.lean`) and accompanying documentation (`README.md`) are
  an AI-generated derivative work adapted from the original preprint, translating the mathematical
  definitions, derivations, optimization problems, and Major–Minor Mean Field Game formulation
  into Lean 4 and documenting five formalization notes below. No endorsement by, or
  affiliation with, the original author is implied.

## Scope and Open Research-Proposal Status

As explicitly stated in its Abstract and Sections 1, 6, and 7 (`Parts/Abstract.tex`,
`Parts/Introduction.tex`, `Parts/Difficulties.tex`, `Parts/Conclusion.tex`), the source
manuscript is an **open research proposal** rather than a collection of closed existence theorems:
it formulates a three-agent constant-product automated market maker (CPAMM) Major–Minor Mean
Field Game (with strategic traders, a dominating liquidity provider, and exogenous arbitrageurs),
identifies the structural technical difficulties (multiplicative nonlinear coupling, reserve
path-dependence, coupled SHJB–Fokker–Planck–Adjoint resolution, and Lions-derivative regularity),
and leaves **general equilibrium existence open**.

Accordingly, this formalization:

* formalizes every mathematical object, algebraic/analytic derivation, stochastic Itô-process
  dynamics, continuous-time LVR decomposition, arbitrage optimization problem, and coupled
  Major–Minor Problem 1–3 formulation across the compiled manuscript (`main.tex`,
  Sections 2–5; commented-out `Parts/Appendix.tex` is excluded, and Sections 1, 6, and 7 are
  programmatic/expository prose);
* proves all tractable analytical and probabilistic results in Lean under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`s, zero custom axioms, and zero
  external axiomatic pillars — including constant-product arbitrage optimality and uniqueness,
  the Milionis–Moallemi–Roughgarden–Zhang continuous-time LVR decomposition, two-dimensional
  independent-Brownian Itô inventory dynamics for both the LP and traders, exact pool price
  time-derivatives, and conditional Wasserstein joint-law identities;
* constructs non-degenerate intended-domain witnesses on canonical product Wiener spaces
  (`MultiWienerSpace (Fin 3)` and `MultiWienerSpace (Fin 5)`) with strictly nonzero volatilities
  ($\sigma = \sigma_X = \sigma_1 = 1$) and genuinely independent 3D LP Brownian motion establishing
  joint satisfiability and optimality for Problem 1 (`IsRepAgentOptimal`, `IsRepAgentTrueOptimal`),
  Problem 2 fixed-point consistency with non-Dirac conditional state law (`IsMeanFieldConsistency`,
  `IsMeanFieldTrueConsistency`), and fixed-mean-field Problem 3 (`IsMajorPlayerOptimalFixed`,
  `IsMajorPlayerTrueOptimalFixed`);
* does **not** assert or prove general equilibrium existence for the fully coupled endogenous
  system `IsMajorMinorEquilibrium` / `IsMajorMinorTrueEquilibrium`, matching the open-problem
  status of the source paper.

## Module Structure and Source Correspondence

The formalization is exported via `Papers/arxiv-2603.17539.lean` and decomposed into nine modules:

| Compiled Source Section | Lean Module | Key Declarations (`Papers.arxiv_2603_17539.*`) |
| :--- | :--- | :--- |
| §2.1–2.2 Working spaces, base trader & pool dynamics, LP proportionality & 3-state SDEs (`Traders.tex`, `Liquidity_Provider.tex`) | `WorkingSpaces.lean` | `IsInitialL2`, `continuousMap_Icc_norm_eq_sSup`, `ProbPsi`, `psiWeakTopology`, `IsAdmissibleControl`, `controlWeakTopology`, `controlMean`, `ammBasePrice`, `ammBaseEthReserve`, `baseTraderEth`, `baseTraderUsdt`, `isItoProcess_baseTraderEth`, `isItoProcess_baseTraderUsdt`, `lpUsdtRate`, `lp_add_preserves_spot_price`, `lpShareRate`, `ammPoolValueUsdt`, `lp_selfFinancing_drift_cancel`, `lpEthProcess`, `lpUsdtProcess`, `lpShareProcess`, `isItoProcess_lpProcesses`, `exists_isItoProcess_lpProcesses_multiWienerSpace` |
| §2.3.1 Arbitrageur optimization & no-arbitrage bands (`Arbitrageur.tex`) | `Arbitrageur.lean` | `arbMarginalEthOut`, `arbMarginalUsdtProceeds`, `arbMarginalEthProceeds`, `IsLinearizedNoArbitrage`, `IsExactNoArbitrage`, `isExactNoArbitrage_iff_marginal_le`, `exists_exact_not_linearized_noArbitrage`, `arbObjective`, `IsArbConstraint`, `arbRequiredInput`, `strictConvexOn_arbRequiredInput`, `strictConcaveOn_arbReducedObjective`, `arbOptAlpha`, `arbOptBeta`, `isArbConstraint_arbOpt_and_optimal`, `arbObjective_arbOpt`, `arbPostTradePrice_arbOpt`, `arbObjective_nonpos_of_le_poolPrice`, `exists_strict_interior_arbOpt`, `exists_infeasible_arbOpt_of_le_poolPrice` |
| §3.3 Loss-versus-rebalancing & LP LVR-adjusted inventory (`Interactions.tex` §3.3) | `LossVersusRebalancing.lean` | `cfmmReserveCurve`, `cpmmReserveCurve`, `cpmmOptReserves`, `cpmmPoolValue`, `isLeast_cpmmPoolValue`, `cpmmPoolValue_eq_iff`, `contDiffOn_cpmmPoolValue`, `deriv_cpmmPoolValue`, `deriv2_cpmmPoolValue`, `lvrIntensity`, `lvrIntensity_cpmmPoolValue`, `isItoProcess_riskNeutralGBM`, `isItoProcess_poolValue_riskNeutralGBM`, `lvrProcess`, `lvrReplication`, `lvrArbGains`, `milionis_lvr_decomposition`, `cpmm_lvr_decomposition`, `lvrProcess_cpmmPoolValue_pos`, `exists_cpmm_lvr_wiener_witness`, `lpAdjustedInventory`, `IsItoProcess.sub_lvrProcess` |
| §3.1, §3.2, §3.4 LP-adjusted price dynamics, slippage, and full pool reserves (`Interactions.tex`) | `Interactions.lean` | `lpAdjustedEthReserve`, `lpAdjustedUsdtReserve`, `twoStageSwapUsdt`, `twoStageUpdatedInvariant`, `twoStageSwap_stageOne_invariant`, `twoStageSwap_stageTwo_invariant`, `twoStageSwap_price_eq_ammBasePrice`, `ammPriceDrift`, `hasDerivAt_ammBasePrice`, `hasDerivWithinAt_lpAdjustedBasePrice_Ici`, `lpAdjustedPoolPrice`, `isItoProcess_lpAdjustedPoolPrice`, `exists_printedPriceDrift_ne_true_deriv`, `ammSlippage`, `ammEffectiveSlippage`, `ammEffectiveSlippage_eq_ammSlippage`, `slippageTraderUsdt`, `isItoProcess_slippageTraderUsdt_of_admissible`, `fullPoolEthReserve` |
| §4 Complete 3-agent game: reserve impact, LP & trader Itô inventory dynamics, objectives (`Complete_Game/*.tex`) | `CompleteGame.lean` | `combinedReserveImpact`, `meanFieldReserveImpact`, `hasDerivWithinAt_meanFieldReserveImpact_Ici`, `ito_product_indep_indist`, `lpTotalInventory_ito_dynamics`, `lpAdjustedInventory_ito_dynamics`, `lpPriceKernel`, `lpCumulativeControl`, `isItoProcess_lpCumulativeControl`, `lpPrintedRunningPayoff`, `lpTrueRunningPayoff`, `lpExpectedPayoff`, `lpTrueExpectedPayoff`, `exists_lpPrintedRunningPayoff_ne_true_drift`, `traderTotalInventory_ito_dynamics`, `trader_drift_simplification`, `traderPrintedRunningPayoff`, `traderTrueRunningPayoff`, `traderFinitePayoff`, `traderMeanFieldPayoff`, `traderTrueMeanFieldPayoff`, `exists_traderPrintedRunningPayoff_ne_true_drift` |
| §5 Major–Minor MFG formulation (`MFG_with_Dominating_Player.tex`) | `MajorMinorMFG.lean` | `realToEuclidOne`, `condJointProb`, `ae_hasFiniteMoment_condJointProb`, `condJointLaw`, `condExp_ae_eq_integral_condJointProb`, `jointLawStateMarginal`, `jointLawControlMarginal`, `meanFieldPoolEthReserve`, `repAgentRunningCost`, `repAgentTerminalCost`, `repAgentExpectedCost`, `IsRepAgentOptimal`, `repAgentTrueExpectedCost`, `IsRepAgentTrueOptimal`, `condStateLaw`, `IsMeanFieldConsistency`, `IsMeanFieldTrueConsistency`, `lpMajorCost`, `IsMajorPlayerOptimal`, `IsMajorPlayerOptimalFixed`, `lpTrueMajorCost`, `IsMajorPlayerTrueOptimal`, `IsMajorPlayerTrueOptimalFixed`, `IsMajorMinorEquilibrium`, `IsMajorMinorTrueEquilibrium` |
| §5 `MultiWienerSpace (Fin 5)` witness setup | `MajorMinorWitnessSetup.lean` | `wienerMajorFiltration`, `wienerLpBrownian`, `isFilteredIndepPreBrownian_wienerLpBrownian` |
| §5 Non-Dirac conditional law & Problem 1–2 witnesses (`MultiWienerSpace (Fin 5)`) | `MajorMinorTraderWitnesses.lean` | `exists_nonDirac_condJointLaw_multiWienerSpace`, `exists_repAgentTrueOptimal_and_fixedPoint_multiWienerSpace`, `exists_repAgentOptimal_and_fixedPoint_multiWienerSpace` |
| §5 Fixed-mean-field Problem 3 witnesses (`MultiWienerSpace (Fin 5)`) | `MajorMinorLpWitnesses.lean` | `exists_lpMajorTrueOptimal_fixedMeanField_multiWienerSpace`, `exists_lpMajorOptimal_fixedMeanField_multiWienerSpace` |

## Formalization Notes

Five mathematical discrepancies found in the compiled LaTeX source (`arXiv:2603.17539v1`,
excluding commented-out `Parts/Appendix.tex`) are formalized with compiling counterexamples on
positive pool parameters under standard Lean axioms together with sharp repaired Lean declarations
(in addition to a convention note on the Section 4–5 objective sign switch):

### 1. Linearized vs. Exact Upper No-Arbitrage Bound (§2.3.1)

* **Compiled source location**: `Parts/Agents/Arbitrageur.tex`,
  lines 19–23, the no-arbitrage condition (`Pool 3: Condicion de no arbitraje`, `arXiv:2603.17539v1`).
* **Formalization note**: Line 19 states that starting from ETH instead of USDT gives the upper
  bound $m_u \le (1 + \tau) m_p$, yielding the linearized no-arbitrage band
  $(1 - \tau) m_p \le m_u \le (1 + \tau) m_p$ (`IsLinearizedNoArbitrage`). Computing the exact
  ETH-first round-trip proceeds $\widetilde{\Delta}_\alpha = (1 - \tau)\Delta_\alpha m_u / m_p$
  yields the exact upper no-arbitrage bound $(1 - \tau) m_u \le m_p$, equivalently
  $m_u \le m_p / (1 - \tau)$ (`IsExactNoArbitrage`). Since $(1 + \tau)(1 - \tau) = 1 - \tau^2 < 1$,
  the exact upper bound is strictly weaker than $(1 + \tau) m_p$ for every $\tau \in (0, 1)$ and
  $m_p > 0$.
* **Lean counterexample**: `Papers.arxiv_2603_17539.exists_exact_not_linearized_noArbitrage` in
  `Papers/arxiv-2603.17539/Arbitrageur.lean` (for $\tau = 1/2$, $m_p = 1$, $m_u = 7/4$,
  `IsExactNoArbitrage` holds since $(1/2)(7/4) \le 1$, whereas `IsLinearizedNoArbitrage` fails
  since $7/4 > 3/2$).
* **Repaired Lean statements**: `Papers.arxiv_2603_17539.IsExactNoArbitrage`,
  `Papers.arxiv_2603_17539.isExactNoArbitrage_iff_marginal_le`, and
  `Papers.arxiv_2603_17539.IsLinearizedNoArbitrage.isExactNoArbitrage`.

### 2. Reversed Side Condition on the Closed-Form Arbitrage Solution (§2.3.1)

* **Compiled source location**: `Parts/Agents/Arbitrageur.tex`,
  line 59, immediately following the closed-form optimal arbitrage equation
  (`Pool 3: solucion optima arbitrador`, `arXiv:2603.17539v1`).
* **Formalization note**: For pool reserves $(R_\alpha, R_\beta)$ with $k = R_\alpha R_\beta$,
  pool spot price $m_u = R_\beta / R_\alpha$, external price $m_p > 0$, and fee-retention factor
  $\phi = 1 - \tau > 0$, line 59 attaches the side condition $\phi m_p \le m_u$ to the
  closed-form optimal arbitrage trade
  $$\Delta_\alpha^* = R_\alpha - \sqrt{\frac{k}{\phi m_p}}, \qquad
    \Delta_\beta^* = \frac{1}{\phi}\Bigl(\sqrt{\phi m_p\, k} - R_\beta\Bigr).$$
  The inequality direction is reversed relative to the marginal profitability condition
  $(1 - \tau) m_p > m_u$ derived in lines 13–17 of the same subsection (and Angeris et al., 2019).
  Both nonnegativity conditions $\Delta_\alpha^* \ge 0$ and $\Delta_\beta^* \ge 0$ (and hence
  feasibility in the constrained arbitrage optimization problem,
  `Pool 3: Arbitrator: Problema de optimizacion`) hold if and only if
  $m_u \le \phi m_p$. Whenever $\phi m_p < m_u$, both $\Delta_\alpha^* < 0$ and
  $\Delta_\beta^* < 0$, violating the nonnegativity constraints $\Delta_\alpha, \Delta_\beta \ge 0$;
  across the entire regime $\phi m_p \le m_u$, the zero trade $(0, 0)$ is the unique feasible
  global maximizer.
* **Lean counterexample**: `Papers.arxiv_2603_17539.exists_infeasible_arbOpt_of_le_poolPrice` and
  `Papers.arxiv_2603_17539.arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice` in
  `Papers/arxiv-2603.17539/Arbitrageur.lean` (for $R_\alpha = 1$, $R_\beta = 4$, $\tau = 1/2$,
  $\phi = 1/2$, $m_p = 2$, $k = 4$, $m_u = 4$, we have $\phi m_p = 1 \le 4 = m_u$, yet
  $\Delta_\alpha^* < 0$, $\Delta_\beta^* < 0$, and `IsArbConstraint` fails).
* **Repaired Lean statements**: `Papers.arxiv_2603_17539.arbOpt_nonneg_iff`,
  `Papers.arxiv_2603_17539.isArbConstraint_arbOpt_iff`,
  `Papers.arxiv_2603_17539.isArbConstraint_arbOpt_and_optimal`,
  `Papers.arxiv_2603_17539.arbObjective_nonpos_of_le_poolPrice`, and
  `Papers.arxiv_2603_17539.arbObjective_eq_zero_iff_of_le_poolPrice`.

### 3. Sign of the Aggregate Trader Rate in the Pool Price Drift (§3.1)

* **Compiled source location**: `Parts/Interactions.tex`, lines
  29–39, the pool price dynamics equation (`Pool 3: Eq: Dinamica del precio`,
  `arXiv:2603.17539v1`).
* **Formalization note**: Line 29 defines the aggregate trader ETH displacement as
  $$\Delta_t^X = -\frac{1}{N} \sum_{i=1}^N \int_0^t \alpha_s^i\,ds,$$
  so its time derivative is $-\frac{1}{N} \sum_{i=1}^N \alpha_t^i$. Line 39 instead states
  $\frac{\partial}{\partial t}\Delta_t^X = \frac{1}{N} \sum_i \alpha_t^i$, which flips the sign of
  both $\frac{1}{N}\sum_i \alpha_t^i$ terms in the drift numerator of lines 34–35. When traders
  buy ETH from the pool ($\bar{\alpha}_t > 0$), $\Delta_t^X$ decreases, pool ETH reserves fall,
  and the pool price $P_t$ increases rather than decreases. The same positive sign for the mean
  trader control integral $\int_A \tilde{a}\,dq_t(\tilde{a})$ is carried into $f^{LP}$ and $f$ in
  Section 4 and $f_1, f^{LP}$ in Section 5.
* **Lean counterexample**: `Papers.arxiv_2603_17539.exists_printedPriceDrift_ne_true_deriv` and
  `Papers.arxiv_2603_17539.printedPriceDrift_sub_true` in `Papers/arxiv-2603.17539/Interactions.lean`
  (on the nontrivial sample space `Bool` with $X_0 = 2$, $Y_0 = 2$, $k_0 = 4$, $\tau = 1/2$,
  $\phi = 1/2$, two traders on `Fin 2` with $\alpha^0 \equiv 1$, $\alpha^1 \equiv 1/2$ giving mean
  trader rate $3/4$, and nonzero LP rate $\alpha^{LP} \equiv 1/2$, the true right-derivative of
  $t \mapsto P_t$ at $t = 0$ is $+1/16$, whereas `printedPriceDrift` evaluates to $-17/16$).
* **Repaired Lean statements**: `Papers.arxiv_2603_17539.hasDerivWithinAt_baseTraderImpact_Ici`,
  `Papers.arxiv_2603_17539.hasDerivWithinAt_lpAdjustedBasePrice_Ici`, and
  `Papers.arxiv_2603_17539.isItoProcess_lpAdjustedPoolPrice` in
  `Papers/arxiv-2603.17539/Interactions.lean`.

### 4. Omitted LVR Drift Terms in the LP Running Payoff (§4.1 and §5)

* **Compiled source location**: `Parts/Complete_Game/LP_Game.tex`,
  lines 1–12 (`Pool 3: Ito_inventario_LP`) and lines 16–24 (`arXiv:2603.17539v1`), and the
  identical formula $f^{LP}$ in `Parts/MFG_with_Dominating_Player.tex`, lines 48–52 (Problem 3).
* **Formalization note**: Line 16 states that $f^{LP}$ is derived from
  the LP inventory Itô equation (`Pool 3: Ito_inventario_LP`) and the LVR-adjusted inventory dynamics
  (`Pool 3: Eq: dinamica Inventario LP - LVR`, $d\widetilde{V}_t^{LP} = dV_t^{LP} - \ell(P_t)\,dt$),
  using pool reserves incorporating the cumulative impact
  $H^q(t) = \int_0^t \ell(P_s)\,ds - \int_0^t \int_A \tilde{a}\,dq_s(\tilde{a})\,ds$
  (whose derivative is $\frac{d}{dt} H^q(t) = \ell(P_t) - \int_A \tilde{a}\,dq_t(\tilde{a})$).
  However, the printed formula for $f^{LP}$ in lines 19–22 (and lines 49–52 of Section 5) omits
  both the running $-\ell(P_t)$ subtraction from $d\widetilde{V}_t^{LP}$ and the $+\ell(P_t)$ term
  in $\frac{d}{dt} H^q(t)$, while inheriting the sign discrepancy on $\int_A \tilde{a}\,dq_t(\tilde{a})$
  from Item 3 above.
* **Lean counterexample**: `Papers.arxiv_2603_17539.exists_lpPrintedRunningPayoff_ne_true_drift` in
  `Papers/arxiv-2603.17539/CompleteGame.lean` (for $k_0 = 4$, $\phi = 1/2$, $x_t = 1$,
  $X^{adj} = 2$, $\alpha_t = 0$, $H = 0$, $\bar{q}_t = 0$, $\sigma = 2$ at $P = 1$, where
  $\ell(1) = 2 > 0$, `lpPrintedRunningPayoff` equals $0$ whereas `lpTrueRunningPayoff` equals
  $-7/2 \ne 0$).
* **Repaired Lean statements**: `Papers.arxiv_2603_17539.lpAdjustedInventory_ito_dynamics`,
  `Papers.arxiv_2603_17539.hasDerivWithinAt_meanFieldReserveImpact_Ici`,
  `Papers.arxiv_2603_17539.lpTrueRunningPayoff`, `Papers.arxiv_2603_17539.lpTrueExpectedPayoff`,
  `Papers.arxiv_2603_17539.lpTrueMajorCost`, `Papers.arxiv_2603_17539.IsMajorPlayerTrueOptimal`,
  and `Papers.arxiv_2603_17539.IsMajorPlayerTrueOptimalFixed` in
  `Papers/arxiv-2603.17539/CompleteGame.lean` and `Papers/arxiv-2603.17539/MajorMinorMFG.lean`.

### 5. Omitted Slippage Factor on the Trader ETH Drift Term (§4.2 and §5)

* **Compiled source location**: `Parts/Complete_Game/Traders_Game.tex`,
  lines 5–9 (`Pool 3: Ito_inventario_trader`) and lines 19–23 (`arXiv:2603.17539v1`), and
  the identical formula $f_1$ in `Parts/MFG_with_Dominating_Player.tex`, lines 27–30 (Problem 1).
* **Formalization note**: Substituting $dX_t^i = \alpha_t^i\,dt + \sigma^i\,dW_t^i$ and
  $dY_t^i = -\alpha_t^i \bigl(1 - S(t, \alpha_t^i)\bigr)\frac{1 + \phi^2}{2\phi} P_t\,dt$ from
  the slippage-adjusted trader dynamics (`Pool 3: dinamica de X con slippage`) into $dV_t^i = dY_t^i + X_t^i\,dP_t + P_t\,dX_t^i$
  gives
  $$\alpha_t^i P_t - \alpha_t^i\bigl(1 - S(t,\alpha_t^i)\bigr)\frac{1+\phi^2}{2\phi} P_t
    = \alpha_t^i S(t,\alpha_t^i) P_t
      + \alpha_t^i\bigl(1 - S(t,\alpha_t^i)\bigr)\Bigl(1 - \frac{1+\phi^2}{2\phi}\Bigr) P_t.$$
  Lines 8–9 of the trader inventory Itô equation (`Pool 3: Ito_inventario_trader`) and line 22 of $f$ (reused in $f_1$,
  Section 5 line 30) omit the slippage factor $S(t, \alpha_t^i)$ multiplying the first
  $\alpha_t^i P_t = \alpha_t^i k_0 G$ term, in addition to inheriting the price-drift discrepancy
  noted in Items 3–4.
* **Lean counterexample**: `Papers.arxiv_2603_17539.exists_traderPrintedRunningPayoff_ne_true_drift`
  and `Papers.arxiv_2603_17539.trader_drift_simplification` in
  `Papers/arxiv-2603.17539/CompleteGame.lean` (for $k_0 = 4$, $\phi = 1/2$, $x_t = 1 > 0$,
  $X^{adj} = 2$, $\alpha^{LP} = 0$, $H = 0$, $\bar{q} = 0$, $\ell = 0$, $\alpha = 1$, and pool
  reserve $X_t = 2$ giving $S = 1/2$ and $P_t = 1$, `traderPrintedRunningPayoff` evaluates to $7/8$
  whereas `traderTrueRunningPayoff` equals $3/8 \ne 7/8$).
* **Repaired Lean statements**: `Papers.arxiv_2603_17539.trader_drift_simplification`,
  `Papers.arxiv_2603_17539.traderTotalInventory_ito_dynamics`,
  `Papers.arxiv_2603_17539.traderTrueRunningPayoff`,
  `Papers.arxiv_2603_17539.traderTrueMeanFieldPayoff`,
  `Papers.arxiv_2603_17539.repAgentTrueExpectedCost`,
  `Papers.arxiv_2603_17539.IsRepAgentTrueOptimal`, and
  `Papers.arxiv_2603_17539.IsMeanFieldTrueConsistency` in
  `Papers/arxiv-2603.17539/CompleteGame.lean` and `Papers/arxiv-2603.17539/MajorMinorMFG.lean`.

### Convention Note: Section 4 Maximization vs. Section 5 Minimization

In Section 4 (`LP_Game.tex:14–15`, `Traders_Game.tex:14–15, 27`), agents maximize
$\mathbb{E}[\int_0^T f^{LP}\,dt - l(X_T, Z_T)]$ and $\mathbb{E}[\int_0^T f\,dt - l(X_T)]$.
In Section 5 (`MFG_with_Dominating_Player.tex:21–32, 42–52`), the paper switches to the
Bensoussan-style minimization convention for $J_1 = \mathbb{E}[\int_0^T f_1\,dt + l(x_1(T))]$ and
$J_0 = \mathbb{E}[\int_0^T f_0\,dt + h_0(x_0(T), \mu(T))]$, flipping the sign on the terminal cost
($-l \to +l$) while copying $f_1 = f$ and $f^{LP}$ verbatim without negation. `MajorMinorMFG.lean`
and its witnesses faithfully formalize Section 5's literal objective expressions.
