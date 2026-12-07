# An Alternative Settlement Rule for State-of-Charge-Limited Resources in Electricity Markets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited Resources in Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`).

## Formalization Notes

Notes on statement discrepancies identified while formalizing Alexandre Moreira, *An Alternative Settlement Rule for State-of-Charge-Limited Resources in Electricity Markets* (`arXiv:2610.39313v1`, `2026-10-29`, compiled source `BCR_problem_IEEEtran_v14_RO_submitted.tex`).

Every discrepancy below was checked strictly against the active compiled text (before `\end{document}`, excluding commented lines and `\begin{comment}` blocks) and is accompanied by a verified Lean 4 counterexample on genuine resource models (`Papers/arxiv_2610_39313/ErrataCounterexamples.lean`) and the corresponding sharp amended statement (`Generator.lean`, `StorageSinglePeriod.lean`).

---

### 1. Generator Price Inequalities and Strict Positivity of Multipliers (Section III-A)

- **Source location**: Section III-A, prose and displayed inequalities following Eqs. (1)–(2) and Eqs. (8)–(9) (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 534–540 and 554–560; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: From the strong duality equality $-p^{G,DA}_g(\lambda^{DA}_{n|g\in G_n} - C_g) = -\overline{\pi}^{G,DA}_g \overline{P}^G_g$, the text states that $p^{G,DA}_g$, $\overline{\pi}^{G,DA}_g$, and $\overline{P}^G_g$ are all positive and concludes $\lambda^{DA}_{n|g\in G_n} \ge C_g$ (and analogously $\lambda^{RT}_{n|g\in G_n} \ge C_g$ in RT). In the linear program, however, $p^{G}_g$ and $\overline{\pi}^{G}_g$ are constrained only to be *nonnegative*. Whenever $\lambda < C_g$, the unique primal–dual optimum has $p^G_g = 0$ and $\overline{\pi}^G_g = 0$ (with $\underline{\pi}^G_g = C_g - \lambda > 0$), so $\lambda \ge C_g$ fails even though cost recovery ($0 \le \text{profit}$) still holds. *(Minor wording slip on line 544: the RT clearing price $\lambda^{RT}_n$ is referred to in prose as "a certain day-ahead price $\lambda^{RT}_n$".)*
- **Lean counterexample**: `Papers.arxiv_2610_39313.generator_price_lt_cost_counterexample` (`ErrataCounterexamples.lean`) with $C_g = 20$, $\overline{P}^G_g = 50$, $\lambda = 10 < 20$, $p = 0$, and $(\underline{\pi}, \overline{\pi}) = (10, 0)$.
- **Amended theorems**: `Papers.arxiv_2610_39313.generator_profit_nonneg_of_isOptimal` (unconditional nonnegativity of optimal single-period profit) and `Papers.arxiv_2610_39313.generator_price_ge_cost_of_pos_optimal` ($C_g \le \lambda$ whenever $0 < p$ is optimal), in `Generator.lean`.

### 2. Necessary Conditions for Negative Two-Settlement Generator Profit (Section III-A)

- **Source location**: Section III-A, two-settlement generator profit discussion (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, line 571; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: The text states without further qualification that $TP^G_g$ may be negative only if $p^{G,RT}_g < p^{G,DA}_g$ and $\lambda^{RT}_{n|g\in G_n} > \lambda^{DA}_{n|g\in G_n}$. Under joint DA and RT optimality, $TP^G_g < 0$ is impossible (`0 ≤ TP^G_g` always). On arbitrary feasible (e.g. out-of-merit) dispatches $0 \le p^{G,DA}_g, p^{G,RT}_g \le \overline{P}^G_g$, the necessity of $p^{G,RT}_g < p^{G,DA}_g$ and $\lambda^{RT} > \lambda^{DA}$ requires $C_g \le \lambda^{DA}$ and $C_g \le \lambda^{RT}$.
- **Lean counterexample**: `Papers.arxiv_2610_39313.generator_twoSettlement_neg_counterexample` (`ErrataCounterexamples.lean`) with $C_g = 20$, $\overline{P}^G_g = 50$, $\lambda^{DA} = 10$, $\lambda^{RT} = 5$, $p^{G,DA} = 0$ (DA-optimal), and $p^{G,RT} = 10$, giving $TP^G_g = -150 < 0$ despite $p^{G,DA} < p^{G,RT}$ and $\lambda^{RT} < \lambda^{DA}$.
- **Amended theorems**: `Papers.arxiv_2610_39313.generatorTwoSettlementProfit_nonneg_of_isOptimal` and `Papers.arxiv_2610_39313.generatorTwoSettlementProfit_neg_necessary` (under $C_g \le \lambda^{DA}$, $C_g \le \lambda^{RT}$, $0 \le p^{DA}$, and $0 \le p^{RT}$), in `Generator.lean`.

### 3. Day-Ahead Price Typo in Real-Time Storage Strong Duality (Section III-B)

- **Source location**: Section III-B, Eq. (18) (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 602–606; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: The left-hand side of the RT strong duality identity prints $\lambda^{DA}_{n|k\in K_n}$ instead of $\lambda^{RT}_{n|k\in K_n}$.
- **Lean counterexample**: `Papers.arxiv_2610_39313.storage_rt_strong_duality_da_price_counterexample` (`ErrataCounterexamples.lean`) with $\lambda^{DA} = 10$, $\lambda^{RT} = 30$, $v^{RT}_0 = 1$, $p^{dis,RT} = 0.9$, giving RT profit $22.5 = \text{dual objective}$ while evaluating the LHS at $\lambda^{DA} = 10$ gives $4.5 \neq 22.5$.
- **Formalized statement**: `Papers.arxiv_2610_39313.exists_isStorageDualOptimal_of_isOptimal` (`StorageSinglePeriod.lean`), equating `storageProfit s priceRT dRT` and `storageDualProfit s vRT0 μRT`.

### 4. Signs of Minimization-Value Sensitivity Derivatives (Section III-B)

- **Source location**: Section III-B, DA sensitivity discussion (line 598), Step 3 (Eq. (26)) of the proof of Proposition 1 (lines 731–737), and the Remark following Proposition 1 (line 776) (`BCR_problem_IEEEtran_v14_RO_submitted.tex`; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: Both $q^{G,DA}_g$ (Eq. (1)) and $q^{St,DA}_k, q^{St,RT}_k$ (Eq. (12)) are defined as optimal *minimization* values of *negative* profit ($q = -\Pi$). Consequently, their derivatives carry the opposite sign to those of optimal profit $\Pi$:
  - $\partial q^{G,DA}_g / \partial \overline{P}^G_g = -\overline{\pi}^{G,DA}_g \le 0$ (whereas the Remark prints $\partial q^{G,DA}_g / \partial \overline{P}^G_g \ge 0$), and
  - $\partial q^{St}_k / \partial v_0 = -\pi^{St,1}_k$ (whereas line 598 and Eq. (26) print $+\pi^{St,1}_k$).
  Additionally, in the single-period storage LP with $0 \le v_0 \le \overline{V}_k$, dual feasibility enforces $\pi^{St,1}_k + \pi^{St,7}_k = \pi^{St,6}_k \ge 0$, so even when $\pi^{St,1}_k < 0$ (in the negative-price charging regime), the dual objective remains nonnegative (`0 ≤ storageDualProfit s v0 μ`) rather than turning negative as suggested on line 598.
- **Lean counterexamples and guard**: `Papers.arxiv_2610_39313.generator_negProfit_capacity_deriv_counterexample`, `Papers.arxiv_2610_39313.storage_negProfit_initSoc_deriv_counterexample`, and `Papers.arxiv_2610_39313.storage_dualProfit_nonneg_of_dualFeasible` (`ErrataCounterexamples.lean`).
- **Amended theorems**: `Papers.arxiv_2610_39313.hasDerivAt_generatorOptimalProfit_capacity`, `Papers.arxiv_2610_39313.hasDerivAt_generatorOptimalNegProfit_capacity` (`Generator.lean`), and `Papers.arxiv_2610_39313.hasDerivAt_storageDischargeProfit_initSoc`, `Papers.arxiv_2610_39313.hasDerivAt_storageDischargeNegProfit_initSoc` (`StorageSinglePeriod.lean`).

### 5. Simultaneous Charging and Discharging in Step 1 of Proposition 1 (Section III-B)

- **Source location**: Step 1 (Eq. (23)) of the proof of Proposition 1 (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 680–695; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: The inequality $p^{dis,RT}_k \le \eta_k v^{RT,\dagger}_{k,0}$ (and hence $p^{dis,RT}_k < p^{dis,DA}_k$ when $p^{dis,DA}_k = \eta_k v^{DA,\dagger}_{k,0}$ and $\Delta v_{k,0} > 0$) omits the charging contribution in the SOC balance constraint, which only yields $p^{dis,RT}_k - \eta_k^2 p^{ch,RT}_k \le \eta_k v^{RT,\dagger}_{k,0}$. When $\eta_k = 1$ and $C^{\mathrm{deg}}_k = 0$, an RT-*optimal* schedule can charge and discharge simultaneously ($p^{ch,RT}_k = p^{dis,RT}_k - \eta_k v^{RT,\dagger}_{k,0} > 0$), violating $p^{dis,RT}_k \le \eta_k v^{RT,\dagger}_{k,0}$ and allowing $p^{dis,RT}_k = p^{dis,DA}_k$.
- **Lean counterexample**: `Papers.arxiv_2610_39313.prop1_step1_simultaneous_charge_counterexample` (`ErrataCounterexamples.lean`) with $\eta = 1$, $C^{\mathrm{deg}} = 0$, $\overline{P}^{ch} = \overline{P}^{dis} = \overline{V} = 10$, $v^{DA}_0 = 10$, $v^{RT}_0 = 5$, $\lambda^{DA} = 20$, $\lambda^{RT} = 40$, and RT-optimal schedule $d^{RT} = (10, 5, 0)$.
- **Amended theorems**: `Papers.arxiv_2610_39313.storage_discharge_sub_sq_charge_le` (unconditional bound $p^{dis} - \eta^2 p^{ch} \le \eta v_0$) and `Papers.arxiv_2610_39313.storage_rt_charge_eq_zero_of_optimal` ($p^{ch} = 0$ and $p^{dis} \le \eta v_0$ at RT optimum whenever $C^{\mathrm{deg}} < \lambda^{RT}$ and either $0 < C^{\mathrm{deg}}$ or $\eta < 1$), in `StorageSinglePeriod.lean`. (Note that the Step 2 profit inequality Eq. (25) still holds even for $\eta = 1, C^{\mathrm{deg}} = 0$ once $\lambda^{RT} \ge C^{\mathrm{deg}}$ and $\lambda^{DA} > -C^{\mathrm{deg}}$.)

### 6. Omitted Price Hypotheses in Proposition 1 Step 2 (Eq. (22)) (Section III-B)

- **Source location**: Eq. (22) in Proposition 1 and Eq. (25) in Step 2 of its proof (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 655–675 and 696–724; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: Proposition 1 only assumes *"for a high price period when $p^{dis,DA}_k = \eta_k v^{DA,\dagger}_{k,0}$"*, without explicitly imposing $\lambda^{RT}_n \ge C^{\mathrm{deg}}_k$ or $\lambda^{DA}_n > -C^{\mathrm{deg}}_k$.
  - If $\lambda^{RT}_n < C^{\mathrm{deg}}_k$, the RT discharge reduction multiplies a negative margin $\lambda^{RT}_n - C^{\mathrm{deg}}_k < 0$, so Eq. (22) and Eq. (25) do not hold in general.
  - If $\lambda^{DA}_n = -C^{\mathrm{deg}}_k = 0$, a DA-optimal schedule can satisfy $p^{dis,DA}_k = \eta_k v^{DA,\dagger}_{k,0}$ simultaneously with $p^{ch,DA}_k > 0$, so the charging deviation term $-(p^{ch,RT}_k - p^{ch,DA}_k)(\lambda^{RT}_n + C^{\mathrm{deg}}_k)$ in Step 2 need not be non-positive.
- **Lean counterexamples**: `Papers.arxiv_2610_39313.prop1_low_rt_price_counterexample` ($\lambda^{DA} = 10$, $\lambda^{RT} = 1 < 5 = C^{\mathrm{deg}}$, giving $TP^{St} = 81 > 45$) and `Papers.arxiv_2610_39313.prop1_degenerate_da_price_counterexample` ($\lambda^{DA} = 0 = -C^{\mathrm{deg}}$, $\lambda^{RT} = 10$, $p^{ch,DA} = 5$, giving $TP^{St} = 40 > -10$), in `ErrataCounterexamples.lean`.
- **Amended theorems**: `Papers.arxiv_2610_39313.storage_twoSettlementProfit_sub_da_le` and `Papers.arxiv_2610_39313.storageTwoSettlementProfit_le_da_sub_pi1_mul_gap` (under $-C^{\mathrm{deg}}_k < \lambda^{DA}$ and $C^{\mathrm{deg}}_k \le \lambda^{RT}$ / $< \lambda^{RT}$), in `StorageSinglePeriod.lean`.

### 7. Boundary Non-Uniqueness of `\pi^{St,RT,1}_k` at `v^{RT,\dagger}_{k,0} = 0` (Section III-B)

- **Source location**: Eq. (22) in Proposition 1 and Step 3 of its proof (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 659–675 and 725–770; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: Proposition 1 states Eq. (22) for the dual multiplier $\pi^{St,RT,1}_k$ at the RT optimum and notes in Step 3 that $\Delta v_{k,0}$ can reach up to $v^{DA,\dagger}_{k,0}$ (i.e., $v^{RT,\dagger}_{k,0} = 0$). However, at $v^{RT,\dagger}_{k,0} = 0$ the optimal RT discharge is $p^{dis,RT}_k = 0$ (not strictly interior $0 < p^{dis,RT}_k < \overline{P}^{dis}_k$), so complementary slackness no longer pins $\pi^{St,RT,1}_k$ to $\eta_k(\lambda^{RT}_n - C^{\mathrm{deg}}_k)$. Dual-optimal solutions exist with strictly larger $\pi^{St,RT,1}_k$ (up to $(\lambda^{RT}_n + C^{\mathrm{deg}}_k)/\eta_k$), for which Eq. (22) fails.
- **Lean counterexample**: `Papers.arxiv_2610_39313.prop1_zero_vRT_dual_counterexample` (`ErrataCounterexamples.lean`) with $v^{DA}_0 = 10$, $v^{RT}_0 = 0$, $\eta = 9/10$, $C^{\mathrm{deg}} = 5$, $\lambda^{DA} = 10$, $\lambda^{RT} = 30$, and RT dual-optimal $\mu^{RT}$ having $\pi^{St,RT,1} = 350/9$, where $TP^{St} = -180 > -3095/9 = \Pi^{DA} - \pi^{St,RT,1} \Delta v$.
- **Amended theorems**: `Papers.arxiv_2610_39313.storage_rt_pi1_eq_of_interior_discharge`, `Papers.arxiv_2610_39313.storage_rt_pi1_eq_of_pos_initSoc`, and `Papers.arxiv_2610_39313.storageTwoSettlementProfit_le_da_sub_pi1_mul_gap` (requiring $0 < v^{RT}_0$ and $0 < \Delta v_{k,0}$, alongside $C^{\mathrm{deg}}_k < \lambda^{RT}$), in `StorageSinglePeriod.lean`.

### 8. Threshold Reachability and Attainability of `TP^{St}_k < 0` Require `\lambda^{RT} > \lambda^{DA}` (Section III-B)

- **Source location**: Proposition 1 and Eq. (28) (`BCR_problem_IEEEtran_v14_RO_submitted.tex`, lines 655–675 and 756–770; `arXiv:2610.39313v1`, `2026-10-29`).
- **Note**: Proposition 1 asserts that $\Delta v_{k,0}$ can always be chosen larger than $\Pi^{DA}_k / \pi^{St,RT,1}_k$ (within $[0, v^{DA,\dagger}_{k,0}]$) to drive $TP^{St}_k < 0$, without explicitly assuming $\lambda^{RT}_n > \lambda^{DA}_n$ (and $v^{DA,\dagger}_{k,0} > 0$). Whenever $\lambda^{RT}_n \le \lambda^{DA}_n$ and $0 \le v^{RT,\dagger}_{k,0} \le \overline{V}_k$, we have $\Pi^{DA}_k / (\eta_k(\lambda^{RT}_n - C^{\mathrm{deg}}_k)) \ge v^{DA,\dagger}_{k,0}$ and $TP^{St}_k \ge 0$ for every physically valid realized SOC $v^{RT,\dagger}_{k,0} \ge 0$.
- **Lean proofs of obstruction**: `Papers.arxiv_2610_39313.storage_twoSettlementProfit_nonneg_of_priceRT_le` (proving `0 ≤ TP^{St}_k` across all $v^{RT}_0 \in [0, \overline{V}_k]$ whenever $\lambda^{RT} \le \lambda^{DA}$) and `Papers.arxiv_2610_39313.prop1_threshold_unreachable_of_priceRT_le`, in `ErrataCounterexamples.lean`.
- **Formalized statement**: `Papers.arxiv_2610_39313.exists_storage_negative_twoSettlementProfit` (under $0 < v^{DA}_0 \le \overline{V}_k$, $\eta_k v^{DA}_0 \le \overline{P}^{dis}_k$, and $C^{\mathrm{deg}}_k < \lambda^{DA} < \lambda^{RT}$), in `StorageSinglePeriod.lean`.

## Source & Attribution

- **Title**: An Alternative Settlement Rule for State-of-Charge-Limited Resources in Electricity Markets
- **Author**: Alexandre Moreira (Lawrence Berkeley National Laboratory)
- **Copyright**: Copyright © 2026 Alexandre Moreira (retained under the source license)
- **Source**: [arXiv:2610.39313v1](https://arxiv.org/abs/2610.39313v1) (`2026-10-29`; compiled LaTeX source `BCR_problem_IEEEtran_v14_RO_submitted.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and its adapted materials are provided on an "as-is" basis without warranties or representations of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2610_39313/*`), including `README.md`, is an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2610.39313v1`. Mathematical models, definitions, theorems, proofs, and conceptual examples were translated into Lean 4 and augmented with sharp statement hypotheses, non-degenerate intended-domain witnesses, and explicit counterexamples for boundary discrepancies. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized content (Sections III, IV, and V of `arXiv:2610.39313v1`)**:
  - Section III-A: Single-period conventional generator LP, Lagrangian, minimax dual, strong LP duality, unconditional cost recovery, optimal dispatch characterization, two-settlement nonnegativity (`0 ≤ TP^G_g`), capacity sensitivity (`HasDerivAt`), and repaired price/necessary conditions (`Generator.lean`).
  - Section III-B: Single-period energy storage LP, Lagrangian, complementary slackness, strong LP duality, high-price optimal profit closed form, SOC sensitivity (`HasDerivAt`), two-settlement profit decomposition, and Proposition 1 upper bound, SOC-gap threshold criterion, and attainability of negative combined storage profit (`StorageSinglePeriod.lean`).
  - Section IV-A & IV-B1: Proposed `max(Π^{DA}_k + Π^{RT,incr}_k, Π^{RT-only}_k)` settlement rule, Proposition 2 (weak dominance, loss elimination, partial loss reduction when both legs are negative), opportunity-cost limitation witness, and monotonicity of high-price RT-only profit under initial-SOC depletion (`MaxRuleAndExamples.lean`).
  - Section V: Multi-period two-settlement decomposition and exact feasibility/profit verification for Conceptual Examples 1–3 (`Tables II–VII`), including global DA optimality for Conceptual Example 1 (`MaxRuleAndExamples.lean`).
  - Statement discrepancies: Concrete genuine-carrier counterexamples and algebraic guards for Section III boundary hypotheses and sign/subscript slips (`ErrataCounterexamples.lean` and `## Formalization Notes`).
- **Out-of-scope content**:
  - Sections I, II, IV-B2, IV-C, and VII discuss electricity-market context, regulatory history, exceptional dispatch, local market power mitigation, multi-interval optimization, strategic DA overbidding, and CAISO uplift reform options (Options A–C) without formal mathematical theorems.
  - Section VI (Figures 1–14) presents an empirical optimization case study on a reduced 500 kV California Test System using external 2023 EIA and CAISO datasets and is outside the scope of formal Lean verification.

## Module Structure & Source Correspondence

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_39313/Defs.lean` | Sections III–V | `Generator`, `GeneratorDual`, `StorageUnit`, `StorageSchedule`, `StorageDual`, `MultiPeriodStorageSchedule`, `IsGeneratorFeasible`, `IsStorageFeasible`, `IsMultiPeriodStorageFeasible`, `IsGeneratorOptimal`, `IsStorageOptimal`, `IsMultiPeriodStorageOptimal`, `storageTwoSettlementProfit`, `maxRuleProfit`, `multiPeriodMaxRuleProfit` |
| `Papers/arxiv_2610_39313/Generator.lean` | Section III-A & III-B Remark | `exists_isGeneratorDualOptimal_of_isOptimal`, `exists_isGeneratorOptimal_and_isDualOptimal`, `generator_profit_nonneg_of_isOptimal`, `generator_price_ge_cost_of_pos_optimal`, `generatorTwoSettlementProfit_nonneg_of_isOptimal`, `generatorTwoSettlementProfit_neg_necessary`, `hasDerivAt_generatorOptimalProfit_capacity`, `generator_intendedDomain_witness` |
| `Papers/arxiv_2610_39313/StorageSinglePeriod.lean` | Section III-B (Proposition 1) | `exists_isStorageDualOptimal_of_isOptimal`, `exists_isStorageOptimal_and_isDualOptimal`, `storage_profit_nonneg_of_feasible_init`, `hasDerivAt_storageDischargeProfit_initSoc`, `storageTwoSettlementProfit_le_da_sub_pi1_mul_gap`, `storageTwoSettlementProfit_neg_of_threshold`, `storageTwoSettlementProfit_lt_zero_of_threshold`, `exists_storage_negative_twoSettlementProfit`, `storage_prop1_intendedDomain_witness` |
| `Papers/arxiv_2610_39313/MaxRuleAndExamples.lean` | Section IV (Proposition 2) & Section V (Examples 1–3) | `maxRuleProfit_ge_standard`, `maxRuleProfit_eliminates_loss`, `maxRuleProfit_neg_of_both_neg`, `singlePeriod_maxRule_nonneg_of_feasible_init`, `exists_maxRule_opportunity_cost_lt_da`, `storage_maxRule_rtOnly_mono_initSoc`, `multiPeriodTwoSettlementProfit_eq_da_diff_add_rt`, `example1_da_isOptimal`, `example1_profits_eq`, `example2_profits_eq`, `example3_profits_eq` |
| `Papers/arxiv_2610_39313/ErrataCounterexamples.lean` | Discrepancy witnesses for Section III | `generator_price_lt_cost_counterexample`, `generator_twoSettlement_neg_counterexample`, `storage_rt_strong_duality_da_price_counterexample`, `generator_negProfit_capacity_deriv_counterexample`, `storage_negProfit_initSoc_deriv_counterexample`, `storage_dualProfit_nonneg_of_dualFeasible`, `prop1_step1_simultaneous_charge_counterexample`, `prop1_low_rt_price_counterexample`, `prop1_degenerate_da_price_counterexample`, `prop1_zero_vRT_dual_counterexample`, `storage_twoSettlementProfit_nonneg_of_priceRT_le`, `prop1_threshold_unreachable_of_priceRT_le` |
| `## Formalization Notes` | Section III notes | Detailed statement discrepancies, counterexamples, and amended hypotheses |
