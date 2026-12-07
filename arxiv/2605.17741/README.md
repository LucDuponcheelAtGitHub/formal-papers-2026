# From Optimization to Satisficing: Robust Screening under Distributional Ambiguity (`arXiv:2605.17741`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *From Optimization to Satisficing: Robust Screening under Distributional Ambiguity*
- **Author(s)**: Shumin Ma, Lijian Lu, Daniel Zhuoyu Long
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.17741 (`arXiv:2605.17741v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, examples, and counterexamples reside strictly inside `namespace Papers.arxiv_2605_17741` and build atop canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.cdf`, `ProbabilityTheory.survivalFun`, `ProbabilityTheory.unitUniformMeasure`, `TauCeti.Probability.uniformMeasure`, `ProbabilityTheory.truncatedExpMeasure`, `ProbabilityTheory.IsIFR`, `ProbabilityTheory.hazardRate`, `TauCeti.wassersteinEDist`, `TauCeti.IsCoupling`, `Optimization.transportAmbiguityBall`, `Sion.exists_isSaddlePointOn`).
- **Axioms & refutation status**: Every formalization theorem and counterexample in `Papers.arxiv_2605_17741` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — zero custom axioms, zero megatheorems, zero conjecture hypotheses, and zero `sorry`s. Two key claims from the source manuscript (**Theorem 5** `thm_universal-dominance-rs-ro` and **Appendix Lemma A-2** `lem-ifr-sensitivity`) are **irreparably false** as stated under mere increasing hazard rates (`HasIncreasingHazardRate` / `ProbabilityTheory.IsIFR`) and are formally refuted in [Formalization Notes](#formalization-notes); restricted companion theorems (`lem_ifr_sensitivity_repaired`, `thm_rs_ro_dominance_of_increasingConvexHazardRate`, `thm_rs_ro_dominance_of_sensitivity`, `thm_rs_ro_dominance_uniformUnitDist`, `thm_q_singleCrossing_regular`) establish those conclusions under the strictly stronger assumption of increasing *convex* hazard rates (`HasIncreasingConvexHazardRate` / sensitivity inequality). Proposition 9 (`Prop_ComparisonStatistics` / `prop_comparisonStatistics`) concerns only `uniformUnitDist` and is proved independently without relying on Theorem 5 or Appendix Lemma A-2. Algebraic and boundary inaccuracies in Example 2 and Propositions 3–6 are formally refuted and repaired in full.
- **Non-theorem content**: Out-of-sample numerical simulations, plots, and heatmap tables beyond Examples 1–5 (Figures 1–12, Tables 1–2, and the numerical sensitivity discussions in Section 6 / Appendix A) are computational illustrations rather than mathematical theorems; all mathematical definitions, propositions, lemmas, theorems, examples, and counterexamples from `robust-mechanism.tex` are accounted for, with formal disproofs and repairs/restricted companions documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2605_17741.lean`](Papers/arxiv_2605_17741/) | Public umbrella module importing all eleven submodules |
| [`Defs.lean`](Papers/arxiv_2605_17741/Defs.lean) | `[0, 1]` distributions (`IsUnitDist`, `uniformUnitDist`), `ccdf`/`leftCcdf`, `postedRevenue`, `wassersteinDist`/`wassersteinBall`, `DirectMechanism`, Myerson IC characterization, RO/RS/RS-PP objectives |
| [`OptimalMechanism.lean`](Papers/arxiv_2605_17741/OptimalMechanism.lean) | `isoRevDist`, `isoRevMeasure`, `roMaxPostedRev`, `piROPP`, `fragilityAdjRev`, `minFragilityAdjRev`, `piStar`, and `optimalDirectMech` core API |
| [`RobustPricing.lean`](Papers/arxiv_2605_17741/RobustPricing.lean) | Subdifferential characterization at $\pi^*(k)$, Proposition 1 (`Lm_pricing`), and Proposition 2 (`Prop_robustpricing`) |
| [`MechanismsAndEquivalence.lean`](Papers/arxiv_2605_17741/MechanismsAndEquivalence.lean) | Lemma 1 (`Lm_chen`), regularity of $\pi^*$ and $\rho^*$, Theorem 1 (`Prop_optimalPi`), and Theorem 2 (`Thm_optimalmechanism`) |
| [`PostedPricing.lean`](Papers/arxiv_2605_17741/PostedPricing.lean) | Proposition 3 (`Prop_ContinuousPP`), regular posted pricing (Proposition 4 `Prop_ContinuousSol`), uniform/quadratic closed forms, boundary & non-concavity disproofs |
| [`DiscretePostedPricing.lean`](Papers/arxiv_2605_17741/DiscretePostedPricing.lean) | Empirical discrete RS-PP (Proposition 5 `Prop_DiscretePP`), two-point closed form (Proposition 6 `Prop_DiscreteSol`), discrete non-concavity & non-uniqueness disproof |
| [`ROEquivalence.lean`](Papers/arxiv_2605_17741/ROEquivalence.lean) | Optimal RO mechanism (Lemma 2 `Lm_optimalmechanism`), RO–RS equivalence (Theorem 4 `Prop_Connection`), low-valuation comparison (Proposition 8 `Prop_ComparisonU`) |
| [`BuyerSurplusPP.lean`](Papers/arxiv_2605_17741/BuyerSurplusPP.lean) | Buyer surplus dominance over RS-PP (Theorem 3 `Thm_comparison_opt_pp_bs`) for regular and power distributions, and truncated exponential comparison (Example 4 `exap-exponential-opt-PP`) |
| [`ExamplesAndStatistics.lean`](Papers/arxiv_2605_17741/ExamplesAndStatistics.lean) | Appendix Lemma A-1 (`Lm_minimax`, von Neumann–Fan minimax), Examples 1–3 & 5, Example 2 first-branch disproof, Proposition 7 (`prop-statistics-optRS`), Proposition 9 (`Prop_ComparisonStatistics`) |
| [`RSRoDominance.lean`](Papers/arxiv_2605_17741/RSRoDominance.lean) | Sensitivity factor `sensitivityTheta`, `ProbabilityTheory.IsIFR`/`hazardRate` bridges, restricted companions for Appendix Lemma A-2 (`lem-ifr-sensitivity`) & Theorem 5 (`thm_universal-dominance-rs-ro`), uniform sign disproof, allocation single-crossing & `v = 1` boundary disproof |
| [`IHRCounterexample.lean`](Papers/arxiv_2605_17741/IHRCounterexample.lean) | Explicit continuous-density `HasIncreasingHazardRate` / `ProbabilityTheory.IsIFR` distribution `ihrCounterexampleDist` refuting both Appendix Lemma A-2 and Theorem 5 without hazard-rate convexity |

## Source-to-Lean Theorem Index

| Paper Item (`robust-mechanism.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 3 setup & Myerson IC | `DirectMechanism.isIC_iff_monotoneOn_and_envelope`, `isGreatest_expectedRevenue_feasible` | `Defs.lean` |
| Proposition 1 (`Lm_pricing`) | `prop1_maximin_eq_minimax`, `prop1_minimax_eq_sInf_ball` | `RobustPricing.lean` |
| Lemma 1 (`Lm_chen`) | `sInf_maxPostedRevenue_ball_eq_roMaxPostedRev`, `isoRevMeasure_isLeast_ball` | `MechanismsAndEquivalence.lean` |
| Proposition 2 (`Prop_robustpricing`) | `rs_feasible_iff_le_minFragilityAdjRev`, `rsOptimalFragility_eq_sInf` | `RobustPricing.lean` |
| Theorem 1 (`Prop_optimalPi`) | `prop_optimalPi_closed_form`, `eq_piStar_of_disjointIsoIntervals_log_sum` | `MechanismsAndEquivalence.lean` |
| Theorem 2 (`Thm_optimalmechanism`) | `thm_optimalRS_mechanism`, `optimalDirectMech_eq_sum_clamped` | `MechanismsAndEquivalence.lean` |
| Example 1 (`exap-uniform-RS-opt`) | `piStar_uniformUnitDist`, `minFragilityAdjRev_uniformUnitDist`, `uniformRS_endpoints_identities` | `ExamplesAndStatistics.lean` |
| Example 2 (`exap-empirical-RS-opt`) | `empExDist`, `piStar_empExDist`, `minFragilityAdjRev_empExDist`, `empExDist_first_branch_erratum` | `ExamplesAndStatistics.lean` |
| Proposition 3 (`Prop_ContinuousPP`) | `isRSPPFeasible_iff_le_ppFragilityAdjRev`, `rsPPOptimalFragility_eq_continuous`, `not_exists_isRSPPFeasible_at_maxPostedRevenue` | `PostedPricing.lean` |
| Proposition 4 (`Prop_ContinuousSol`) | `unique_max_ppFragilityAdjRev_of_isRegularDist`, `isRSPPFeasible_uniformUnitDist_opt` | `PostedPricing.lean` |
| Proposition 5 (`Prop_DiscretePP`) | `isRSPPFeasible_discreteUnitDist_iff`, `rsPPOptimalFragility_discreteUnitDist_eq` | `DiscretePostedPricing.lean` |
| Proposition 6 (`Prop_DiscreteSol`) | `prop_discreteSol_twoPointUnitDist`, `ppMaxFragilityAdjRev_twoPoint_example`, `not_concaveOn_and_nonunique_max_twoPointUnitDist` | `DiscretePostedPricing.lean` |
| Example 3 (`Exap_2`) & Example 5 (`Exap_5`) | `existsUnique_roOptimalRev_uniformUnitDist_one_fifth`, `exap_uniform_one_fifth_comparison` | `ExamplesAndStatistics.lean` |
| Proposition 7 (`prop-statistics-optRS`) | `prop_statistics_optRS` | `ExamplesAndStatistics.lean` |
| Theorem 3 (`Thm_comparison_opt_pp_bs`) | `thm_buyerSurplus_opt_vs_pp_regular`, `thm_buyerSurplus_opt_vs_pp_power`, `average_ccdf_powerUnitDist_eq` | `BuyerSurplusPP.lean` |
| Example 4 (`exap-exponential-opt-PP`) | `truncExpUnitDist`, `exap_exponential_pp_higher_buyerSurplus` | `BuyerSurplusPP.lean` |
| Lemma 2 (`Lm_optimalmechanism`) | `roOptimalRev_eq_roMaxPostedRev`, `roOptimalMech_closed_form`, `roOptimalPP_uniformUnitDist` | `ROEquivalence.lean` |
| Theorem 4 (`Prop_Connection`) | `thm_ro_rs_equivalence`, `thm_rs_to_ro_equivalence` | `ROEquivalence.lean` |
| Proposition 8 (`Prop_ComparisonU`) | `prop_comparisonU`, `piStar_rsOptimalFragility_lt_roOptimalRev` | `ROEquivalence.lean` |
| Theorem 5 (`thm_universal-dominance-rs-ro`) | Disproofs: `thm_rs_ro_dominance_ihr_counterexample`, `not_q_ge_iff_at_one_regular`; restricted companions: `thm_rs_ro_dominance_of_sensitivity`, `thm_rs_ro_dominance_of_increasingConvexHazardRate`, `thm_rs_ro_dominance_uniformUnitDist`, `thm_q_singleCrossing_regular` | `RSRoDominance.lean`, `IHRCounterexample.lean` |
| Proposition 9 (`Prop_ComparisonStatistics`) | `prop_comparisonStatistics` | `ExamplesAndStatistics.lean` |
| Appendix Lemma A-1 (`Lm_minimax`) | `lm_minimax_ereal`, `lm_minimax` | `ExamplesAndStatistics.lean` |
| Appendix Lemma A-2 (`lem-ifr-sensitivity`) | Disproofs: `lem_ifr_sensitivity_ihr_counterexample`, `lem_ifr_sensitivity_sign_counterexample_uniform`; restricted companion: `lem_ifr_sensitivity_repaired` | `RSRoDominance.lean`, `IHRCounterexample.lean` |

## Formalization Notes

Reference source: `robust-mechanism.tex` (`arXiv:2605.17741v1`, *From Optimization to Satisficing: Robust Screening under Distributional Ambiguity*, Shumin Ma, Lijian Lu, Daniel Zhuoyu Long).

Every inaccuracy listed below was encountered during formalization, checked against the compiled LaTeX source under the paper's standing assumptions, and formally refuted on canonical carriers in Lean 4 under standard Lean axioms; Items 1–2 admit sharp repairs under the source assumptions, while Item 3 refutes the original IHR claims and proves restricted companions under increasing convex hazard rates. No downstream results depending on Theorem 5 or Appendix Lemma A-2 were omitted from formalization.

---

### 1. First-Branch Closed Form in Example 2 (`exap-empirical-RS-opt`, line 619)

- **Compiled source claim** (`robust-mechanism.tex`, line 619): For the two-point empirical reference distribution $P_0 = \frac{1}{2}\delta_{0.3} + \frac{1}{2}\delta_{0.7}$ and fragility $k \in (0, 1 / \ln(14/3))$, the first branch of $\rho^*(k)$ is printed as
  $$\rho^*(k) = k\bigl(0.65 - 1.4\,e^{-1/k}\bigr).$$
- **Why it is false**: On $k \in (0, 1/\ln(14/3))$, the single iso-revenue interval is $[\pi^*(k), 0.7]$ with $\pi^*(k) = 0.7\,e^{-1/k} < 0.15$. Integrating the complementary CDF $\bar{P}_0$ over $[\pi, 0.7]$ crosses the atom at $0.3$:
  $$\int_{\pi}^{0.7} \bar{P}_0(x)\,dx = (0.3 - \pi)\cdot 1 + (0.7 - 0.3)\cdot \frac{1}{2} = 0.5 - \pi,$$
  so the true value is $\rho^*(k) = k(0.5 - 0.7\,e^{-1/k})$, strictly smaller than the printed value $k(0.65 - 1.4\,e^{-1/k})$ for every $k \in (0, 1/\ln(14/3))$.
- **Lean disproof & repair** (`ExamplesAndStatistics.lean`):
  - Disproof: `empExDist_first_branch_erratum` proves `minFragilityAdjRev empExDist k ≠ k * (13 / 20 - (7 / 5) * Real.exp (-1 / k))` for all $k \in (0, 1/\ln(14/3))$, and specifically at $k = 1/2$.
  - Repair: `minFragilityAdjRev_empExDist`.

---

### 2. Boundary Target $\tau = \Pi_0$, Non-Concavity, and Non-Uniqueness in Deterministic Posted Pricing (Propositions 3–6, lines 686, 698, 703, 737, 751, 778, 784, 791)

### 2(a). Unattainability of the Boundary Target $\tau = \Pi_0$ with Finite $k > 0$

- **Compiled source claims** (`robust-mechanism.tex`, lines 698, 703, 751, 778, 784, 791): Section 4.2.1 states that deterministic RS posted pricing is feasible if and only if $\tau \le \Pi_0$ ($\tau \le 1/4$ for the uniform distribution at line 703; $\tau \le \Pi_0$ in Proposition 6 `Prop_DiscreteSol` at lines 778, 784, 791).
- **Why it is false**: For any reference distribution $P_0$ on $[0, 1]$ with $\Pi_0 = \max_{p \in [0, 1]} \mathcal{R}_{P_0}(p) > 0$ and any finite fragility $k > 0$,
  $$\rho^{PP*}(k) \le \frac{k}{k+1}\,\Pi_0 \quad\text{and}\quad \rho^{PP*}(k) \le k \ln\Bigl(1 + \frac{1}{k}\Bigr)\,\Pi_0 < \Pi_0.$$
  In particular, for `uniformUnitDist`, $\rho^{PP*}(k) = \frac{k}{4k+2} < \frac{1}{4}$ for all $k > 0$; for two-point empirical distributions, $\frac{\tau}{\Pi_0 - \tau}$ in lines 784 and 791 is undefined at $\tau = \Pi_0$. Thus $\tau = \Pi_0$ cannot be achieved by any finite $k > 0$ (matching the Appendix proof at lines 1677 and 1679, which restricts to strict inequalities $< \Pi_0$).
- **Lean disproofs & repairs** (`PostedPricing.lean`, `DiscretePostedPricing.lean`):
  - Disproofs: `ppMaxFragilityAdjRev_lt_maxPostedRevenue`, `not_exists_isRSPPFeasible_at_maxPostedRevenue`, and `not_exists_isRSPPFeasible_uniformUnitDist_quarter`.
  - Repairs: strict target range $\tau \in (0, \Pi_0)$ in `exists_isRSPPFeasible_iff_lt_maxPostedRevenue`, `isRSPPFeasible_uniformUnitDist_opt`, and `prop_discreteSol_twoPointUnitDist`.

### 2(b). Non-Concavity and Non-Uniqueness of Maximizers of $p \mapsto \rho^{PP}(p, k)$

- **Compiled source claims** (`robust-mechanism.tex`, lines 686 and 737): The paper states that $\rho^{PP}(p, k) = \mathbb{E}_{P_0}[\min\{p, k(\tilde{v} - p)^+\}]$ (and each $\rho_n^{PP}(p, k) = \min\{p, k(\hat{v}_n - p)^+\}$) is concave in $p \in [0, 1]$, and deduces existence of a unique maximizing posted price $p^{PP*}(k)$.
- **Why it is false**: The function $p \mapsto (\hat{v}_n - p)^+$ is convex (not concave) with a slope jump up from $-1$ to $0$ at $p = \hat{v}_n$. Consequently:
  1. **Failure of concavity**: At $k = 1$, $p \mapsto \rho^{PP}(p, 1)$ fails Jensen's midpoint inequality on $[0, 1]$ for `uniformUnitDist` (using $p = 3/5, 1$ with midpoint $4/5$: $\frac{1}{2}\cdot \frac{2}{25} + \frac{1}{2}\cdot 0 = \frac{1}{25} > \frac{1}{50}$) and for the Example 2 two-point distribution `twoPointUnitDist (3/10) (7/10) (1/2)` (using $p = 1/4, 7/20$ with midpoint $3/10$: $\frac{1}{2}\cdot \frac{3}{20} + \frac{1}{2}\cdot \frac{7}{40} = \frac{13}{80} > \frac{3}{20}$).
  2. **Failure of maximizer uniqueness**: For `twoPointUnitDist (1/2) (3/4) (1/2)` at $k = 1$, $\rho^{PP*}(1) = 1/4$ is attained on the entire non-degenerate interval $[1/4, 3/8]$.
- **Lean disproofs & repairs** (`PostedPricing.lean`, `DiscretePostedPricing.lean`):
  - Disproofs: `not_concaveOn_ppFragilityAdjRev_uniformUnitDist` (`PostedPricing.lean`) and `not_concaveOn_and_nonunique_max_twoPointUnitDist` (`DiscretePostedPricing.lean`).
  - Repairs: `unique_max_ppFragilityAdjRev_of_isRegularDist` establishes uniqueness of $p^{PP*}(k)$ under `IsRegularDist P₀` via the strictly decreasing iso-revenue ratio $w(c)/u(c)$ rather than concavity; `prop_discreteSol_twoPointUnitDist` proves the two-point optimal values and fragilities without concavity.

---

### 3. Appendix Lemma A-2 (`lem-ifr-sensitivity`, `robust-mechanism.tex:1738`) and Theorem 5 (`thm_universal-dominance-rs-ro`, `robust-mechanism.tex:1109`)

### 3(a). Sign Error in `equ-ref-der-assumption` (`robust-mechanism.tex:1741`, `robust-mechanism.tex:1773`)

- **Compiled source claim** (`robust-mechanism.tex:1741`, `robust-mechanism.tex:1773`, `arXiv:2605.17741v1`): With $\kappa(c) = w(c)/u(c) > 1$ and $\vartheta(c) = \frac{\kappa - \ln\kappa - 1}{1/\kappa + \ln\kappa - 1} > 1$, Appendix Lemma A-2 asserts
  $$\mathcal{R}_{P_0}'(u(c)) \le \vartheta(c)\,\mathcal{R}_{P_0}'(w(c)).$$
- **Why it is false**: For any regular distribution and $c \in (0, \Pi_0)$, $\mathcal{R}_{P_0}'(u(c)) > 0 > \mathcal{R}_{P_0}'(w(c))$ and $\vartheta(c) > 1 > 0$, so the left-hand side is strictly positive while the right-hand side is strictly negative. In the Appendix proof (`robust-mechanism.tex:1773`), $-\frac{\kappa - \ln\kappa - 1}{1/\kappa + \ln\kappa - 1}$ is misidentified as $+\vartheta(c)$.
- **Lean disproof** (`RSRoDominance.lean`): `lem_ifr_sensitivity_sign_counterexample_uniform` (`Papers.arxiv_2605_17741.lem_ifr_sensitivity_sign_counterexample_uniform`) refutes the literal positive-sign inequality on `uniformUnitDist` for every $c \in (0, 1/4)$.

### 3(b). Irreparable Refutation Under Increasing Hazard Rate Without Hazard-Rate Convexity (`robust-mechanism.tex:1109`, `robust-mechanism.tex:1738`)

- **Compiled source claims** (`robust-mechanism.tex:1738`, `robust-mechanism.tex:1109`, `arXiv:2605.17741v1`): Appendix Lemma A-2 (even with the sign corrected to $\mathcal{R}_{P_0}'(u(c)) \le -\vartheta(c)\,\mathcal{R}_{P_0}'(w(c))$) and Theorem 5 assume only that $P_0$ has an increasing hazard rate (IHR).
- **Why both are false under mere IHR**: Knowing $h(u) \le \bar{h} \le h(w)$ (where $\bar{h} = \frac{1}{w-u}\int_u^w h(x)\,dx$) does not bound the difference $\bar{h} - h(u)$ above by $h(w) - \bar{h}$. Construct `ihrCounterexampleDist` on $[0, 1]$ with CDF $1 - (1 - x)e^{-H_1(x)}$ where $h_1(x) = H_1'(x)$ ramps linearly from $0$ on $[0, 3/50]$ to $10$ on $[7/100, 1]$; its hazard rate $h(x) = (1-x)^{-1} + h_1(x)$ is continuous, strictly positive, and monotone increasing on $(0, 1)$ (`hasIncreasingHazardRate_ihrCounterexampleDist`, `isIFR_ihrCounterexampleDist`), yet fails convexity across $x = 7/100$. At $c = 141/2500 \in (0, \Pi_0)$ (with $u(c) = 3/50$), both the sign-corrected Appendix Lemma A-2 inequality fails and, at the corresponding RO ambiguity size $r = d(141/2500)$ (`0 < r < distMean P₀`), the optimal RO mechanism charges a strictly smaller top payment and delivers strictly higher top buyer surplus than the optimal RS mechanism: `M_{RO}.m 1 < M_{RS}.m 1` and `M_{RS}.buyerSurplus 1 < M_{RO}.buyerSurplus 1`.
- **Lean disproofs & restricted companions** (`IHRCounterexample.lean`, `RSRoDominance.lean`):
  - Disproofs: `hasIncreasingHazardRate_ihrCounterexampleDist`, `isIFR_ihrCounterexampleDist`, `lem_ifr_sensitivity_ihr_counterexample` (`Papers.arxiv_2605_17741.lem_ifr_sensitivity_ihr_counterexample`), and `thm_rs_ro_dominance_ihr_counterexample` (`Papers.arxiv_2605_17741.thm_rs_ro_dominance_ihr_counterexample`).
  - Restricted companions (`RSRoDominance.lean`): `lem_ifr_sensitivity_repaired` proves the sign-corrected sensitivity inequality under increasing **convex** hazard rate (`HasIncreasingConvexHazardRate`); `thm_rs_ro_dominance_of_sensitivity` and `thm_rs_ro_dominance_of_increasingConvexHazardRate` prove restricted Theorem 5 dominance under either the sign-corrected sensitivity condition or `HasIncreasingConvexHazardRate` (instantiated for `uniformUnitDist` in `thm_rs_ro_dominance_uniformUnitDist`).

### 3(c). Boundary `iff` Failure at $v = 1$ in `robust-mechanism.tex:1112`

- **Compiled source claim** (`robust-mechanism.tex:1112`, `arXiv:2605.17741v1`): Theorem 5 states that there exists $\underline{v}_q \in [0, 1]$ with $q_{RS}^*(v) \ge q_{RO}^*(v) \iff v \le \underline{v}_q$ (globally on $[0, 1]$).
- **Why it is false**: For every regular distribution and $0 < r < \mu(P_0)$, $w_{RO}^* < w_{RS}^* < 1$, so $q_{RS}^*(1) = q_{RO}^*(1) = 1$, while $q_{RS}^*(v) < q_{RO}^*(v)$ on $(\underline{v}_q, w_{RS}^*)$ (in particular at $v = w_{RO}^*$). Evaluating the `iff` at $v = 1$ forces $\underline{v}_q = 1$, contradicting strict reversal at $w_{RO}^* < 1$.
- **Lean disproof & repair** (`RSRoDominance.lean`):
  - Disproof: `not_q_ge_iff_at_one_regular` (`Papers.arxiv_2605_17741.not_q_ge_iff_at_one_regular`).
  - Repair: `thm_q_singleCrossing_regular` establishes the unique crossing threshold $v_q \in (u_{RO}^*, w_{RO}^*)$ with one-sided weak inequalities ($v \le v_q \implies q_{RO}^*(v) \le q_{RS}^*(v)$ and $v_q \le v \implies q_{RS}^*(v) \le q_{RO}^*(v)$), strict separation on $(u_{RS}^*, v_q)$ and $(v_q, w_{RS}^*)$, and $q_{RS}^*(v) = q_{RO}^*(v) = 1$ on $[w_{RS}^*, 1]$. (Notice the analogous `iff` for $m_{RS}^*(v) \ge m_{RO}^*(v)$ holds when $m_{RS}^*(1) < m_{RO}^*(1)$, as recorded in `RsRoDominance`.)

---

### Minor Typographical Notes (Non-Refutative)

- **Theorem 3 threshold interval** (`robust-mechanism.tex`, line 929): prints $\underline{v}_{RS} \in [q_{RS}^{PP}, 1]$ where the proof (line 1702) and statement require $\underline{v}_{RS} \in [p_{RS}^{PP}, 1]$ (`thm_buyerSurplus_opt_vs_pp_regular`).
- **Theorem 3 power-distribution proof** (`robust-mechanism.tex`, line 1705): evaluates $\frac{\int_u^w (1 - x^\alpha)\,dx}{w - u}$ as $\frac{1}{\alpha + 1}$ instead of $\frac{\alpha}{\alpha + 1}$ by omitting the leading $1 -$ (`average_ccdf_powerUnitDist_eq`); both iso-revenue intervals give the same constant, so the ratio still equals $1$ and Theorem 3's statement (`thm_buyerSurplus_opt_vs_pp_power`, $\alpha \ge 1$) holds as stated.
- **Proof typo in Theorem 5** (`robust-mechanism.tex`, line 1778): prints $q_{RS}*(0)=q{RS}^*(0)=0$ and $q_{RS}*(1)=q_{RS}^*(1)=1$ for $q_{RS}^*(0)=q_{RO}^*(0)=0$ and $q_{RS}^*(1)=q_{RO}^*(1)=1$.
