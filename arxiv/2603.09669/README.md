# Competition between DEXs through Dynamic Fees (`arXiv:2603.09669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, dynamic Hamilton–Jacobi–Bellman (HJB) equations,
Cole–Hopf matrix-exponential Nash equilibrium solutions, continuous-time jump-process verification
theorems, comparative statics, and order-statistics dispersion results of **Leonardo Baggiani,
Martin Herdegen, and Leandro Sanchez-Betancourt**, *"Competition between DEXs through Dynamic
Fees"* (`arXiv:2603.09669v1`).

## Formalization Notes

The notes below record compiled mathematical statement discrepancies in Leonardo Baggiani, Martin
Herdegen, and Leandro Sanchez-Betancourt, *"Competition between DEXs through Dynamic Fees"*
(`arXiv:2603.09669v1`, compiled from `main_New.tex`), together with
the compiling counterexamples in `Papers/arxiv-2603.09669/ErrataCounterexamples.lean` and the
corresponding amended statements proved under standard Lean axioms.

---

### 1. Sell Step-Size Sign Convention and Level-Curve Convexity (`main_New.tex:185, 227–258`)

- **Compiled locations**:
  - Section 2, item 3 (`main_New.tex:227–230`): defines the risky-asset sell trade size on an
    increasing reserve grid $y^{i,-N^i} < \dots < y^{i,N^i}$ as
    $\Delta_+^i(y^{i,j}) := y^{i,j} - y^{i,j+1}$ and sets
    $Z_+^i(y^{i,j}) := (\varphi^i(y^{i,j}) - \varphi^i(y^{i,j+1})) / \Delta_+^i(y^{i,j})$, whereas
    Section 2, item 2 (`main_New.tex:258`) defines $\Delta_+^i(y^{i,h}) := y^{i,h+1} - y^{i,h} > 0$.
  - Section 2 (`main_New.tex:185, 244`): states the standing hypothesis that each trading function
    $f^i : \mathbb{R}_+ \times \mathbb{R}_+ \to \mathbb{R}_+$ is strictly increasing and twice
    differentiable in both arguments, and asserts the strict bid–mid–ask ordering
    $Z_+(y) < Z(y) < Z_-(y)$.
- **Mathematical analysis**:
  1. Since the grid $y^{i,j}$ is strictly increasing in $j$ (`main_New.tex:188, 193`) and
     $\varphi^i$ is strictly decreasing (`main_New.tex:193`), the difference
     $y^{i,j} - y^{i,j+1}$ is strictly negative, which makes the ratio in `main_New.tex:229`
     strictly negative ($Z_+^i(y^{i,j}) < 0$) and incompatible with both the adjacency identity
     $Z_-^{i,j} = Z_+^{i,j-1}$ (`main_New.tex:239`) and $0 < Z_+(y) < Z(y) < Z_-(y)$
     (`main_New.tex:244`).
  2. Strict monotonicity and smoothness of $f^i$ in both arguments do not by themselves imply
     convexity of the level curve $\varphi^i$: for $f(x,y) = x(1 + y^2)$ at depth $1$, one has
     $\varphi(y) = 1 / (1 + y^2)$, which is strictly concave on $(0, 1 / \sqrt{3})$ and reverses
     both inequalities of $Z_+(y) < Z(y) < Z_-(y)$ on `{0.1, 0.2, 0.3}`.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2603_09669.erratum1_negative_sellDelta_counterexample` (on the calibrated CPMM
    pool `section3BenchmarkPool`).
  - `Papers.arxiv_2603_09669.erratum1b_nonconvex_cfmm_spread_reversal` (on the smooth competitive
    pool $f(x,y) = x(1 + y^2)$ with grid `{1/10, 2/10, 3/10}`, where
    `buyRateAt 1 = 375 / 1313 < marginalRateAt 1 = 125 / 338 < sellRateAt 1 = 625 / 1417`).
- **Formalized statement**:
  - `ProbabilityTheory.ReserveGrid.sellDeltaAt` and `DexPool.sellDeltaAt` adopt the positive
    convention $\Delta_+^i(y^{i,j}) := y^{i,j+1} - y^{i,j} > 0$ from `main_New.tex:258`.
  - `DexPool.sellRateAt_lt_marginalRateAt_lt_buyRateAt` (and the nonnegativity of convexity
    slippage in `pathwiseConvexityCharge_nonneg`) includes the explicit convexity hypothesis
    `StrictConvexOn ℝ (Set.Ioi 0) P.marketMaker.levelFun`, which is discharged unconditionally for
    every constant-product pool via `ProbabilityTheory.strictConvexOn_cpmmMarketMaker`.
  - In cumulative cash and slippage integrals (`main_New.tex:285, 752, 761–770`), integrands are
    evaluated at the left-limit reserve $Y_{u-}^i$ and driven by the buy/sell jump sequences
    $(\tau^{\mathrm{buy}}, \tau^{\mathrm{sell}})$ (`cumFeeRevenue`, `pathwiseSlippage`,
    `pathwiseConvexityCharge`).

---

### 2. Step-Size Factor and Terminal Cash Condition in Theorem 2.2 (`main_New.tex:352–476`)

- **Compiled locations**:
  - Section 2 (`main_New.tex:352, 403`): writes $\Delta_+^a(y^a)$ instead of $\Delta_+^b(y^b)$
    inside $\lambda^{b,+}$ in the coupled HJB (`duopolyCoupledHJBResidualA` uses
    `M.poolB.sellDeltaAt j` per `main_New.tex:275`), and writes $y^a + \Delta_-^a(y^a)$ instead
    of $y^a + \Delta_+^a(y^a)$ in the linearised PDE (`main_New.tex:403`).
  - Theorem 2.2 (`main_New.tex:411–426`): evaluates off-diagonal generator entries at column
    index $j$ rather than row index $i$ (`approxGenUp*` / `approxGenDn*` evaluate at row indices
    `r.castSucc` / `r.succ`).
  - Theorem 2.2 (`main_New.tex:439–450, 457–469`): in the displayed approximated HJB system, the
    first exponent term inside each supremum writes
    $k^a(\frac{k^{a,0}}{k^a} s + \frac{k^{a,b}}{k^a} Z_\mp^b(y^b))$ without the trade-size factor
    $\Delta_\mp^a(y^a)$ (and analogously without $\Delta_\mp^b(y^b)$ for player $b$), whereas both
    the preceding derivation (`main_New.tex:380–395`) and the generator matrices $\mathbf{A}^a$,
    $\mathbf{A}^b$ in Theorem 2.2 (`main_New.tex:411–426`) multiply the entire price spread by
    $\Delta_\mp^a(y^a)$ and $\Delta_\mp^b(y^b)$.
  - Theorem 2.2 (`main_New.tex:455, 476`): writes $v^b(t, s, y^a, y^b, \mathfrak{c}^b)$ with an
    extra $s$ slot in `main_New.tex:455`, and states boundary conditions
    $v^a(T, y^a, y^b, \mathfrak{c}^b) = 0$ and $v^b(T, y^a, y^b, \mathfrak{c}^b) = 0$ even though
    `main_New.tex:432–433` defines
    $v^a(t, y^{a,i}, y^{b,j}, \mathfrak{c}^a) := \mathfrak{c}^a + \frac{1}{k^a}\log w^a(t, y^{a,i}, y^{b,j})$
    with $w^a(T, \cdot) = 1$.
- **Mathematical analysis**:
  - At $t = T$, $\exp(0)\mathbf{1} = \mathbf{1}$ gives $\log w^a(T, \cdot) = 0$, so
    $v^a(T, y^{a,i}, y^{b,j}, \mathfrak{c}^a) = \mathfrak{c}^a$ and
    $v^b(T, y^{a,i}, y^{b,j}, \mathfrak{c}^b) = \mathfrak{c}^b$ (which equal $0$ only when
    $\mathfrak{c}^a = \mathfrak{c}^b = 0$).
  - When $\Delta_\mp^a(y^a) \neq 1$ (as on the calibrated CPMM grid where $\Delta_\mp^a \approx 0.25$),
    omitting $\Delta_\mp^a(y^a)$ on the first exponent term in `main_New.tex:439–450` breaks the
    exponential cancellation with $\mathbf{A}^a$ and leaves a strictly nonzero PDE residual.
- **Counterexample in Lean**:
  - `Papers.arxiv_2603_09669.erratum2_theorem2_1_missing_delta_and_terminal_counterexample` (on
    `section3BenchmarkDuopoly` at $s = 100$, $t = 1/2$, and $\mathfrak{c}^a = \mathfrak{c}^b = 1$).
- **Formalized statement**:
  - `duopolyApproxHJBResidualA`, `duopolyApproxHJBResidualB`, and `duopoly_nash_equilibrium_theorem`
    include $\Delta_\mp^a(y^a)$ and $\Delta_\mp^b(y^b)$ across the full price difference (matching
    `controlledBuyIntensity` / `controlledSellIntensity`) and establish the exact terminal
    identities $v^a(T, \cdot, \mathfrak{c}^a) = \mathfrak{c}^a$ and
    $v^b(T, \cdot, \mathfrak{c}^b) = \mathfrak{c}^b$ for all $\mathfrak{c}^a, \mathfrak{c}^b \in \mathbb{R}$.

---

### 3. Two-Sample Order Statistics Outside a Location-Scale Family (`main_New.tex:756–758`)

- **Compiled location**:
  - Section 4, Remark 4.1 (`main_New.tex:756–758`): states that if $X$ and $Y$ are two i.i.d. random
    variables with $\mathbb{E}[\lvert X \rvert^2] < \infty$, mean $\mu$, and variance $\sigma^2$,
    then $\mathbb{E}[\min(X,Y)]$ is decreasing and $\mathbb{E}[\max(X,Y)]$ is increasing as a
    function of the standard deviation $\sigma$.
- **Mathematical analysis**:
  - Because $\mathbb{E}[\min(X,Y)] = \mu - \frac{1}{2}\mathbb{E}[\lvert X - Y \rvert]$, comparing
    arbitrary two-point or skewed i.i.d. laws with the same mean $\mu$ can simultaneously increase
    $\mathrm{Var}(X) = \frac{1}{2}\mathbb{E}[(X - Y)^2]$ while decreasing
    $\mathbb{E}[\lvert X - Y \rvert]$, strictly increasing $\mathbb{E}[\min(X,Y)]$ (and, upon
    negation, strictly decreasing $\mathbb{E}[\max(-X,-Y)]$). Within a location-scale family
    $X_{\mu,\sigma} = \mu + \sigma Z_1$, $Y_{\mu,\sigma} = \mu + \sigma Z_2$ with non-constant
    i.i.d. $Z_1, Z_2 \in L^1$, linearity in $\sigma \ge 0$ makes $\mathbb{E}[\min]$ strictly
    decreasing and $\mathbb{E}[\max]$ strictly increasing in $\sigma$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2603_09669.erratum3_unconstrained_iid_orderStats_counterexample` (and
    `ProbabilityTheory.exists_iid_twoPoint_variance_lt_and_integral_min_lt`).
- **Formalized statement**:
  - `ProbabilityTheory.strictAntiOn_integral_min_locationScale`,
    `ProbabilityTheory.strictMonoOn_integral_max_locationScale`,
    `Papers.arxiv_2603_09669.duopoly_orderStats_locationScale`, and
    `Papers.arxiv_2603_09669.duopoly_orderStats_iid_locationScale`.

---

### 4. Indexing and Step-Size Scaling in Theorem A.1 (`main_New.tex:1044–1112`)

- **Compiled locations**:
  - Appendix A, Theorem A.1 (`main_New.tex:1044–1079`): writes $j \neq i$,
    $0 \le i \le j \le 2N^i$, $\lambda^{i,\pm}$, and $m \neq i$ in place of player index $h$ and
    full matrix range $0 \le i, j \le 2N^h$, and evaluates $Z_\pm^h(y^{h, j - N^h})$ and
    $\Delta_\pm^h(y^{h, j - N^h})$ at column index $j - N^h$ rather than row index $i - N^h$.
  - Appendix A, Theorem A.1 (`main_New.tex:1085–1110`): carries over a duopoly $v^b$ domain
    annotation (`main_New.tex:1085`), restricts cash to $\mathbb{R}_+$, includes
    $\frac{\sigma^2}{2}\partial_{ss} v^h$ in the decoupled HJB (`main_New.tex:1095`, where
    $S_0 = s$ is held constant), omits $\Delta_\mp^h$ on the first exponent term
    (`main_New.tex:1096–1106`), and omits the cash shift inside jump differences.
- **Mathematical analysis**:
  - Restricting $(i,j)$ to $0 \le i \le j$ sets the entire subdiagonal $i = j + 1$ (taker buy
    transitions) to zero, strictly reducing $w^h(t, \cdot)$ at interior nodes for $t < T$ and
    violating the HJB equation. Similarly, omitting $\Delta_\mp^h$ on the first exponent term in
    `main_New.tex:1096–1106` leaves a nonzero HJB residual whenever $\Delta_\mp^h \neq 1$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2603_09669.erratum4_multiplayer_index_and_delta_counterexample` (proved on both
    heterogeneous `Ns = (1, 2, 3)` and symmetric `Ns = (2, 2, 2)` three-player CPMM markets).
- **Formalized statement**:
  - `multiplayerGenUp`, `multiplayerGenDn`, `multiplayerApproxWeight`, `multiplayerApproxValue`,
    `multiplayerApproxHJBResidual`, and `multiplayer_nash_equilibrium_theorem` index player $h$ and
    row node $i \in \{0, \dots, 2N^h\}$ over the full tridiagonal matrix and include $\Delta_\mp^h$
    across the full price spread for all initial cash values $\mathfrak{c}^h \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Competition between DEXs through Dynamic Fees*
- **Author(s)**: Leonardo Baggiani, Martin Herdegen, Leandro Sanchez-Betancourt
- **Copyright**: Copyright © 2026 Leonardo Baggiani, Martin Herdegen, Leandro Sanchez-Betancourt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09669 (`arXiv:2603.09669v1`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**:
  - **Section 2 (Two-player model)**: Constant-function market maker (CFMM) liquidity pools on
    finite risky-asset reserve grids, marginal/buy/sell exchange rates, fee-adjusted quotes,
    controlled Poisson order-flow intensities, cumulative fee revenue martingale compensator
    identities, full coupled and decoupled HJB systems, explicit Cole–Hopf matrix-exponential value
    functions and optimal feedback fee schedules (Theorem 2.2), Remark 2.3 ($1 / k^a$ scaling),
    continuous-time controlled jump-process verification theorems for both players, and an explicit
    continuous-time Poisson-driven reflected-walk realization proving joint satisfiability and
    strictly positive expected fee revenue on the calibrated CPMM duopoly.
  - **Sections 3 & 4 (Analytical comparative statics, calibrations, and slippage)**: Weighted
    oracle/competitor switching benchmarks, exact two-state Cole–Hopf HJB solution with strict
    oracle-price monotonicity of optimal buy/sell fees and strict convexity of the value function in
    the oracle price, pathwise and expected decomposition of execution slippage into CFMM convexity
    charge plus fee revenue, benchmark and alternative canonical CPMM calibrations, the constant-fee
    benchmark rule, and location-scale two-sample order-statistics monotonicity (Remark 4.1).
  - **Appendix A & Appendix B (Multi-player model)**: General $M$-player competitive DEX market,
    coupled and decoupled multi-player HJB systems, Theorem A.1 (Cole–Hopf value function and
    cash-invariant feedback controls), continuous-time multi-player jump-process verification,
    exact `Fin 2` specialization back to the two-player duopoly, and concrete instantiation on the
    symmetric three-player CPMM split-depth market.
  - **Simulation boundary**: Empirical Monte Carlo trajectory tables and figures in Sections 3–4 and
    Appendix B are numerical illustrations; their underlying analytical formulas, calibrations,
    slippage identities, and comparative-statics claims are formalized above. Statement
    discrepancies in compiled equations of `arXiv:2603.09669v1` are documented with compiling
    counterexamples in `## Formalization Notes` and `Papers/arxiv-2603.09669/ErrataCounterexamples.lean`.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2603_09669` and are exported
by `Papers/arxiv-2603.09669.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2603.09669/Defs.lean` | `DexPool`, `IsCompetitivePool`, `DuopolyMarket`, `IsDuopolyMarket`, `MultiplayerMarket`, `IsMultiplayerMarket`, `cpmmPool`, `cpmmDuopolyMarket`, discrete/marginal/fee-adjusted exchange rates, `controlledBuyIntensity`, `controlledSellIntensity`, `cumFeeRevenue`, `integral_cumFeeRevenue_eq` |
| `Papers/arxiv-2603.09669/DuopolyHJB.lean` | Hamiltonian maximizers (`optBuyFee`, `optSellFee`), coupled and decoupled duopoly HJB residuals, tridiagonal Cole–Hopf generators, `duopolyApproxWeightA`/`B`, `duopolyApproxValueA`/`B`, `duopolyOptBuyFeeA`/`B`, `duopolyOptSellFeeA`/`B`, `duopoly_nash_equilibrium_theorem`, `cpmm_duopoly_nash_equilibrium` |
| `Papers/arxiv-2603.09669/DuopolyVerification.lean` | Continuous-time controlled jump-process HJB verification (`duopoly_continuousTime_hjb_verification`, `duopoly_continuousTime_hjb_verificationB`, `duopoly_approxValue_hjb_verificationA`, `duopoly_approxValue_hjb_verificationB`) |
| `Papers/arxiv-2603.09669/PoissonPathSpace.lean` | Canonical two-channel rate-$1$ Poisson path space (`DuopolyOmega`, `duopolyMeasure`, `duopolyFiltration`) and general jump-integral thinning intensity theorem (`isStochasticIntensity_of_jumpIntegralOn`) |
| `Papers/arxiv-2603.09669/DuopolyPoissonRealization.lean` | Calibrated CPMM reflected inventory jump process and `exists_nontrivial_duopoly_hjb_realization` |
| `Papers/arxiv-2603.09669/ComparativeStatics.lean` | Switching benchmarks (`weightedBenchmarkBuy`/`Sell`), $1/k^a$ spread scaling, `TwoStateCompetitivePool` and `dexPool_twoState_oracle_comparative_statics`, slippage decomposition (`pathwiseSlippage`, `duopoly_pathwise_slippage_eq_convexity_add_fee`, `integral_pathwiseSlippage_eq_convexity_add_fee`), calibrations, `constantFeeBenchmark`, `duopoly_orderStats_locationScale`, `duopoly_orderStats_iid_locationScale` |
| `Papers/arxiv-2603.09669/MultiplayerHJB.lean` | `multiplayerState`, $M$-player controlled intensities and optimal fees, coupled and decoupled multi-player HJB residuals, `multiplayerApproxWeight`, `multiplayerApproxValue`, `multiplayer_nash_equilibrium_theorem`, `sectionBThreePlayerMarket`, `sectionB_threePlayer_nash_equilibrium` |
| `Papers/arxiv-2603.09669/MultiplayerVerification.lean` | `multiplayer_continuousTime_hjb_verification`, `multiplayer_approxValue_hjb_verification`, `duopolyToMultiplayer`, `isMultiplayerMarket_duopolyToMultiplayer`, `multiplayer_finTwo_eq_duopoly` |
| `Papers/arxiv-2603.09669/ErrataCounterexamples.lean` | Compiling counterexamples on genuine market carriers for all statement discrepancies recorded in `## Formalization Notes` |

Reusable paper-independent background modules added in `PaperLib/`:

- `PaperLib/Probability/Finance/MarketMaker.lean`: two-asset constant-function market makers
  (`ProbabilityTheory.ConstantFunctionMarketMaker`, `ProbabilityTheory.IsCFMM`), finite reserve
  grids (`ProbabilityTheory.ReserveGrid`, `ProbabilityTheory.IsReserveGrid`), bid–mid–ask spread
  ordering and zero-mesh limits, slippage decomposition, CPMM price grids, and two-sample
  location-scale order statistics.
- `PaperLib/Analysis/Matrix/TridiagonalExponential.lean`: tridiagonal Markov rate-matrix
  generators (`Matrix.tridiagGenerator`), positivity and monotonicity of matrix-exponential weights,
  exponential-tilt optimization (`Real.expTiltObj`, `Real.expTiltOpt`), Cole–Hopf logarithmic ODE
  systems (`Matrix.coleHopf_tridiag_hjb`), and closed-form $2 \times 2$ hyperbolic ratio and
  second-derivative formulas.
- `PaperLib/Probability/Control/JumpControl.lean`: pathwise Stieltjes jump integrals
  (`ProbabilityTheory.jumpIntegralOn`), stochastic-intensity compensator expectation identities,
  piecewise-constant jump Dynkin telescoping, and continuous-time finite-state controlled jump-process
  HJB verification (`ProbabilityTheory.controlledJump_hjb_verification_eq`).
