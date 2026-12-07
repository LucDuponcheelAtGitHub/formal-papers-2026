# Betting on Moments: Legendre Jumper Martingales for Online Exchangeability Testing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Hallberg Szabadváry, *"Betting on Moments: Legendre Jumper Martingales for Online Exchangeability Testing"* (`arXiv:2606.20859v2`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Betting on Moments: Legendre Jumper Martingales for Online Exchangeability Testing*
- **Author(s)**: Johan Hallberg Szabadváry
- **Copyright**: Copyright © 2026 Johan Hallberg Szabadváry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20859 (`arXiv:2606.20859v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

The umbrella module [`Papers/arxiv-2606.20859.lean`](Papers/arxiv_2606_20859/) exports ten formalization modules inside `namespace Papers.arxiv_2606_20859`:

1. **[`BettingMartingales.lean`](Papers/arxiv_2606_20859/BettingMartingales.lean)** (Section 2):
   - Sequential betting functions (`IsBettingFunction`, `IsSequentialBettingStrategy`), wealth trajectories (`bettingTrajectory`), and stochastic betting processes (`bettingMartingale`).
   - Null hypothesis model `IsIIDUniformUnit` for sequential p-values on `[0, 1]` and its canonical infinite-product realization `(natCoordFiltration, iidUniformMeasure)`.
   - Proof of the martingale property (`martingale_bettingMartingale`, `condExp_bettingMartingale_succ`), conformal test martingale validity (`isTestMartingale_bettingMartingale`), Ville's inequality (`ville_inequality_bettingMartingale`), and anytime-valid stopping-time calibration (`stoppingTime_calibration_bettingMartingale`).

2. **[`ConformalTransducer.lean`](Papers/arxiv_2606_20859/ConformalTransducer.lean)** (Sections 1, 2, and 8.1):
   - Object, label, and example spaces (`ExampleSpace`), measurable nonconformity measures (`IsNonconformityMeasure`, including `isNonconformityMeasure_const` and `isNonconformityMeasure_absResidual`), smoothed conformal p-values (`conformalPValue`, `eq:p-value`), and conformal transducers (`conformalTransducer`).
   - Exchangeability-to-IID theorem (`map_conformalTransducer_eq_uniform`, `iIndepFun_conformalTransducer`, `isIIDUniformUnit_conformalTransducer`; ALRW2 Theorem 11.1) and inductive conformal transducers (`inductiveConformalPValue`, `inductiveConformalTransducer`, `isIIDUniformUnit_inductiveConformalTransducer`).
   - Infinite-horizon de Finetti–Hewitt–Savage equivalence on Borel spaces (`deFinetti_equivalence_borel`, `deFinetti_real_equivalence`, `deFinetti_measure_equivalence`) and finite-horizon exchangeability vs. IID separation (`exchangeable_of_iIndepFun_identDistrib`, `not_iIndepFun_identDistrib_of_not_exchangeable`, `exists_finite_perm_exchangeable_not_iIndep`, Section 1).

3. **[`ExtendedBettingMartingales.lean`](Papers/arxiv_2606_20859/ExtendedBettingMartingales.lean)** (Section 2):
   - Extended `[0, ∞]`-valued betting functions (`IsExtBettingFunction`), sequential betting strategies (`IsExtSequentialBettingStrategy`), and betting martingales (`IsExtBettingMartingale`, `extBettingTrajectory`, `extBettingPrefix`).
   - Almost-sure finiteness (`lintegral_extBettingMartingale_eq_one`, `ae_lt_top_extBettingMartingale`) and real-valued restriction (`extBettingMartingaleReal`, `condExp_extBettingMartingaleReal_succ`, `isTestMartingale_extBettingMartingaleReal`, `isEProcess_extBettingMartingaleReal`, `ville_inequality_extBettingMartingaleReal`).
   - Triviality of full-data-filtration universal martingales and test martingales (`fullFiltration_universal_martingale_eq_const`, `fullFiltration_exchangeable_martingale_eq_const`, `fullFiltration_universal_testMartingale_eq_one`, `fullFiltration_exchangeable_testMartingale_eq_one`, Ramdas et al. 2022).

4. **[`JumperMartingales.lean`](Papers/arxiv_2606_20859/JumperMartingales.lean)** (Section 2):
   - General Jumper expert-weight updates (`jumperInitWeights`, `jumperJumpWeights`, `jumperStepWeights`, `jumperWeights`, `jumperMartingale`) and the Markov chain path measure `jumperMarkovMeasure`.
   - Dynamic-programming equivalence between recursive Jumper updates and path-integral mixtures (`jumperMartingale_eq_mixtureBettingTrajectory`), establishing conformal test martingale validity (`isTestMartingale_jumperMartingale`).
   - Five-point parameter grids `sjGrid = {-1, -1/2, 0, 1/2, 1}` and `stdGrid = {-1/2, -1/4, 0, 1/4, 1/2}`, linear betting function `sjBettingFun`, and Simple Jumper martingale `sjMartingale` (`alg:SJ`).

5. **[`ShiftedLegendre.lean`](Papers/arxiv_2606_20859/ShiftedLegendre.lean)** (Sections 3, 7, and 9):
   - Shifted Legendre polynomials `paperShiftedLegendre n x = (Polynomial.legendre n).eval (2 * x - 1)` matching $\widetilde{P}_n(1) = 1$, bridged to Mathlib's `Polynomial.shiftedLegendre`.
   - Parity `legendre_parity` (`eq:parity`), uniqueness of Legendre and shifted Legendre polynomials from orthogonality on `[-1, 1]` (`legendre_unique_of_orthogonal`) and `[0, 1]` (`paperShiftedLegendre_unique_of_orthogonal`, Section 9), analytic Rodrigues formula (`legendre_rodrigues`), orthogonality and $L^2([0, 1])$ norm (`integral_paperShiftedLegendre_mul`), Table 1 closed forms for $n = 0, \dots, 4$, and vanishing unit-interval integral for $k \ge 1$ (`integral_paperShiftedLegendre_eq_zero`).
   - Sturm–Liouville strict interior bound $|\widetilde{P}_k(p)| < 1$ on $(0, 1)$ for $k \ge 1$ (`abs_paperShiftedLegendre_lt_one_of_mem_Ioo`), global maximum $M_k = 1$ (`shiftedLegendreMax_eq_one`), and exact global minimum characterization $m_k = -1 \iff \mathrm{Odd}\ k$ (`shiftedLegendreMin_eq_neg_one_iff`).

6. **[`SimpleLegendreJumper.lean`](Papers/arxiv_2606_20859/SimpleLegendreJumper.lean)** (Sections 4 and 7):
   - Simple Legendre Jumper betting function `sljBettingFun k ε p = 1 + ε * \widetilde{P}_k(p)` and martingale `sljMartingale` (`alg:SLJ`), including exact recovery of `alg:SJ` at $k = 1$ (`sljMartingale_one_eq_sjMartingale`).
   - Repaired per-degree non-negativity characterization $-1 / M_k \le \epsilon \le -1 / m_k$ (`sljBettingFun_nonneg_iff`) and universal degree-independent characterization $\epsilon \in [-1, 1]$ (`sljBettingFun_nonneg_forall_iff`), justifying the standard grid `stdGrid`.
   - First- and second-moment expectation formulas (`integral_sljBettingFun_one`, `integral_sljBettingFun_two`) and an explicit mean-$1/2$ variance-shift trajectory separating degree $k = 1$ from exponential growth at degree $k = 2$ (`slj_variance_shift_power_witness`).

7. **[`Wigner3jGauntBridge.lean`](Papers/arxiv_2606_20859/Wigner3jGauntBridge.lean)** (Sections 5 and 7):
   - Explicit Neumann–Adams closed form (`neumannAdamsVal`) equating triple integrals of Legendre polynomials on $[-1, 1]$ (`integral_three_legendre_eq`) with squared parity-zero Wigner $3j$ symbols (`wigner3j_zero_closed_form_eq`, `half_integral_three_legendre_eq_wigner3j_sq`).

8. **[`ProductLegendreJumper.lean`](Papers/arxiv_2606_20859/ProductLegendreJumper.lean)** (Sections 5 and 7):
   - Higher-order shifted Legendre product integrals `gauntSubsetCoeff` ($G_S$), parity vanishing (`gauntSubsetCoeff_eq_zero_of_odd`), Wigner $3j$ characterization (`gauntSubsetCoeff_triple`, `gauntSubsetCoeff_triple_eq_wigner3j_sq`), and all Table 2 evaluations for $S \subseteq \{1, 2, 3, 4\}$ (`3/35`, `4/63`, `142/3465`).
   - Subset expansion of the normalization constant $Z(\boldsymbol{\epsilon})$ (`pljNormConst_eq_one_add_sum`), automatic unit normalization for $|K| \le 2$ (`pljNormConst_eq_one_of_card_le_two`), closed form for $K = \{1, 2, 3\}$ (`pljNormConst_123`), and strict positivity $0 < Z(\boldsymbol{\epsilon})$ on $[-1, 1]^K$ (`pljNormConst_pos`).
   - Product Legendre Jumper martingale `pljMartingale` (`alg:PLJ`), conformal test martingale validity (`isTestMartingale_pljMartingale`), exponential state-space scaling $g^{|K|}$ (`productGrid_card`), and the $J / g^{|K|}$ jumping tax (`plj_jumping_tax_share`, `plj_jumping_tax_four_degrees`).

9. **[`VariationalAndComposite.lean`](Papers/arxiv_2606_20859/VariationalAndComposite.lean)** (Sections 5.1 and 6):
   - Variational Legendre Jumper (`alg:VLJ`): marginal consensus parameters `vljConsensus`, predictability (`vljConsensus_congr`), range bound $\bar{\epsilon}_k \in [-1/2, 1/2]$ (`vljConsensus_mem_Icc_half`), decoupled betting strategy `vljBettingStrategy`, and conformal test martingale validity (`isTestMartingale_vljMartingale`).
   - Exact factorization $S_n = \prod_{k \in K} C_k^{(n)}$ when $|K| \le 2$ (`vljMartingale_eq_prod_sljMartingale_of_card_le_two`, Remark 2).
   - Composite Legendre Jumper over $J \in \{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 1\}$ (`compositeRateGrid`, `compositeSLJ`, `compositePLJ`, `compositeVLJ`), martingale preservation by convexity (`isTestMartingale_compositeMartingale`, `isTestMartingale_compositeSLJ`, `isTestMartingale_compositePLJ`, `isTestMartingale_compositeVLJ`), the $J = 1$ unit-martingale identity and $1/5$ wealth floor for SLJ, VLJ, and $|K| \le 2$ PLJ (`compositeSLJ_ge_one_fifth`, `compositeVLJ_ge_one_fifth`, `compositePLJ_ge_one_fifth_of_card_le_two`, Section 6), and joint non-vacuity on `(ℕ → ℝ, natCoordFiltration, iidUniformMeasure)`.

10. **[`LogSpaceAndRetraining.lean`](Papers/arxiv_2606_20859/LogSpaceAndRetraining.lean)** (Sections 2 and 8.1):
    - Log-space martingale representation (`logBettingTrajectory`, `logBettingMartingale`, `exp_logBettingTrajectory_eq`, `logBettingTrajectory_eq_log`, `le_bettingTrajectory_iff_log_le`, `isTestMartingale_exp_logBettingMartingale`, Section 2 Remark 1), strict step positivity and log-space forms for SJ, SLJ, PLJ, and VLJ (`logSpace_sjMartingale`, `logSpace_sljMartingale`, `logSpace_pljMartingale`, `logSpace_vljMartingale`), and boundary zero sharpness (`sljBettingFun_boundary_zero_witness`).
    - End-to-end conformal test martingale validity composing conformal transducers with sequential and extended betting strategies (`isTestMartingale_conformalTestMartingale`, `condExp_conformalTestMartingale_succ`, `isTestMartingale_conformalTestMartingale_wealthFiltration`, `condExp_conformalTestMartingale_pValueFiltration_wealth`, `falseAlarm_conformalTestMartingale_threshold_100`, `isTestMartingale_extConformalTestMartingale`, `condExp_extConformalTestMartingale_pValueFiltration_wealth`, `falseAlarm_extConformalTestMartingale_threshold_100`).
    - Multi-fold Ville union bound (`ville_union_bound_folds`) and 3-fold inductive retraining calibration at $C = 100$ giving false-alarm probability $\le 3/100$ (`ville_three_folds_threshold_100`, `inductiveCTM_three_folds_calibration`, `inductiveCTM_three_folds_threshold_100`, Subsection 8.1).

## Scope & Source Notes

- All mathematical definitions, algorithms (`alg:SJ`, `alg:SLJ`, `alg:PLJ`, `alg:VLJ`), remarks, parameter-space characterizations, transducer validity theorems, log-space formulas, 3-fold retraining bounds, and conformal test martingale results across Sections 1–9 of `arXiv:2606.20859v2` (`main.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 4, 5, and 8 also report empirical benchmarks on the UCI Wine Quality dataset and synthetic Monte Carlo trajectories from Beta distributions; these experimental plots and empirical timings are observational demonstrations rather than formal mathematical theorems.
- Three minor typographical/domain slips identified in `main.tex` are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records mathematical discrepancies found in `main.tex` (*"Betting on Moments: Legendre Jumper Martingales for Online Exchangeability Testing"*, `arXiv:2606.20859v2`) during Lean 4 formalization, together with their formal counterexamples and sharp repairs.

### 1. Non-negativity parameter condition in Section 4 (`main.tex`, line 234)

- **Compiled source statement**: For the Simple Legendre Jumper betting function $f_{\epsilon}^{(k)}(p) = 1 + \epsilon \widetilde{P}_k(p)$ on $p \in [0, 1]$ with $M_k = \max_{p \in [0, 1]} \widetilde{P}_k(p)$ and $m_k = \min_{p \in [0, 1]} \widetilde{P}_k(p)$, Section 4 prints:
  $$\epsilon \geq -\frac{1}{M_k} \quad \text{and} \quad \epsilon \geq -\frac{1}{m_k}.$$
- **Mathematical issue**: Since $m_k < 0$ for every $k \ge 1$ (e.g., $m_1 = -1$ and $m_2 = -1/2$), $-1 / m_k > 0$. Thus $\epsilon \ge -1 / m_k$ reverses the upper bound: it excludes every valid parameter $\epsilon \in [-1 / M_k, 0]$ (including $\epsilon = 0$ and all elements of the standard grid $\mathcal{E} = \{-1/2, -1/4, 0, 1/4, 1/2\}$) while admitting parameters $\epsilon > -1 / m_k$ for which $f_{\epsilon}^{(k)}$ takes negative values on $[0, 1]$ (for example, at $k = 1$, $\epsilon = 2 \ge -1 / m_1 = 1$ gives $f_2^{(1)}(0) = -1 < 0$). Section 7 (`main.tex`, line 613) states the intended upper bound $\epsilon \le -1 / m_k$ for $\epsilon > 0$.
- **Formal verification & repair**:
  - Counterexamples: `Papers.arxiv_2606_20859.slj_nonneg_valid_param_violates_printed_bound` and `Papers.arxiv_2606_20859.slj_nonneg_printed_bound_violates_nonneg` in [`SimpleLegendreJumper.lean`](Papers/arxiv_2606_20859/SimpleLegendreJumper.lean).
  - Sharp repair: `Papers.arxiv_2606_20859.sljBettingFun_nonneg_iff`, establishing $(\forall p \in [0, 1],\, 0 \le f_{\epsilon}^{(k)}(p)) \iff -1 / M_k \le \epsilon \le -1 / m_k$ for all $k \ge 1$.

### 2. Boundary-betting parameter threshold for $k = 2$ in Section 4 (`main.tex`, line 313)

- **Compiled source statement**: Describing the degree-$2$ betting function $f_{\epsilon}^{(2)}(p) = 1 + \epsilon(6p^2 - 6p + 1)$ on the standard grid $\mathcal{E} = \{-1/2, -1/4, 0, 1/4, 1/2\}$, Section 4 writes: *"Here, $\epsilon < 0$ corresponds to betting on p-values concentrated at $1/2$, whereas $\epsilon > 1$ corresponds to betting on p-values concentrated at the boundaries."*
- **Mathematical issue**: None of the elements of the standard grid $\mathcal{E}$ satisfy $\epsilon > 1$, and for $\epsilon > 2$ the function $f_{\epsilon}^{(2)}(1/2) = 1 - \epsilon / 2$ violates non-negativity. Since $f_{\epsilon}^{(2)}(0) = f_{\epsilon}^{(2)}(1) = 1 + \epsilon$ and $f_{\epsilon}^{(2)}(1/2) = 1 - \epsilon / 2$, the boundary-concentrated regime is $\epsilon > 0$ (matching the positive standard-grid points $\epsilon \in \{1/4, 1/2\}$).
- **Formal verification & repair**:
  - Counterexample: `Papers.arxiv_2606_20859.slj_two_boundary_regime_witness` in [`SimpleLegendreJumper.lean`](Papers/arxiv_2606_20859/SimpleLegendreJumper.lean).
  - Sharp repair: `Papers.arxiv_2606_20859.sljBettingFun_two_boundary_gt_center_iff`, proving $f_{\epsilon}^{(2)}(1/2) < f_{\epsilon}^{(2)}(0) \iff 0 < \epsilon$.

### 3. Rate-$1$ unit-bet property for Composite PLJ with $|K| \ge 3$ in Section 6 (`main.tex`, line 606)

- **Compiled source statement**: Section 6 defines the Composite Legendre Jumper as the uniform average over $J \in \{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 1\}$ for any base martingale (SLJ, PLJ, or VLJ) and states: *"The inclusion of $J = 1$ is important because $\EE$ is symmetric around zero; the sub-jumper at $J = 1$ resets to uniform weights every step, producing bets of exactly one and a martingale value that is identically equal to one. This guarantees that the composite martingale never drops below $1/|J| = 1/5$, providing an absolute wealth floor that is absent in any fixed-$J$ variant."* (Here $|J| = 5$ denotes the cardinality of the five-point jumping-rate grid $\{10^{-4}, 10^{-3}, 10^{-2}, 10^{-1}, 1\}$.)
- **Mathematical issue**: For SLJ (all $k$), VLJ (all $K$), and PLJ with $|K| \le 2$ (where $Z(\boldsymbol{\epsilon}) = 1$), symmetry of $\mathcal{E}_k$ around $0$ indeed implies that the $J = 1$ sub-jumper produces unit bets and remains identically equal to $1$, yielding an unconditional $1/5$ wealth floor. However, for PLJ with $|K| \ge 3$, the normalization constant $Z(\boldsymbol{\epsilon})$ contains odd-cardinality products of $\epsilon_k$ and is not invariant under $\boldsymbol{\epsilon} \mapsto -\boldsymbol{\epsilon}$. Specifically, for $K = \{1, 2, 3\}$, $Z(\epsilon_1, \epsilon_2, \epsilon_3) = 1 + \frac{3}{35} \epsilon_1 \epsilon_2 \epsilon_3$, and at $p_0 = 1$ the uniform average over $\mathcal{E}^{\{1, 2, 3\}}$ satisfies $S_1 < 1$.
- **Formal verification & repair**:
  - Counterexample: `Papers.arxiv_2606_20859.plj_k123_rate_one_lt_one_witness` in [`VariationalAndComposite.lean`](Papers/arxiv_2606_20859/VariationalAndComposite.lean), proving that for $K = \{1, 2, 3\}$ and $p_0 = 1$, the $J = 1$ PLJ sub-jumper satisfies $S_1 < 1$.
  - Positive results for all valid regimes: `Papers.arxiv_2606_20859.sljMartingale_at_rate_one`, `Papers.arxiv_2606_20859.compositeSLJ_ge_one_fifth`, `Papers.arxiv_2606_20859.vljMartingale_at_rate_one`, `Papers.arxiv_2606_20859.compositeVLJ_ge_one_fifth`, and `Papers.arxiv_2606_20859.pljMartingale_at_rate_one_of_card_le_two` in [`VariationalAndComposite.lean`](Papers/arxiv_2606_20859/VariationalAndComposite.lean).
