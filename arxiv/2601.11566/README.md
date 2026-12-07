# On Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gurkirat Wadhwa and Priyank Sinha, *"On Analyzing the Conditions for
Stability of Opportunistic Supply Chains Under Network Growth"* (`arXiv:2601.11566v1`).

## Formalization Notes

The notes below record compiled mathematical discrepancies identified while formalizing Gurkirat
Wadhwa and Priyank Sinha, *"On Analyzing the Conditions for Stability of Opportunistic Supply
Chains Under Network Growth"*, `arXiv:2601.11566v1` (`output.tex`,
up to `\end{document}` at line 1671, noting that lines 1426–1657 lie inside `\ignore{...}`). Each
entry cites the exact compiled location, provides a self-contained counterexample formalized on
the model's genuine mathematical carriers satisfying the standing and local assumptions, and
summarizes the proved repair.

---

### 1. Pure Network Stability and the Threshold Correspondence (Section 3.1, Theorem 1, and Appendix B)

- **Source location**:
  - Section 3.1, Theorem 1 (`output.tex` lines 409–427): claims that
    under Assumptions **A.1–A.4** and **S.1–S.2**, there exists at least one pure network
    configuration $G^\ast \in \mathcal{G}$ such that (i) every active link $(i, j) \in G^\ast$
    satisfies $\mathbb{E}[\pi_j^t(i; G^\ast)] > \varepsilon$ and (ii) no agent $i \in V$ can
    unilaterally modify its set of outgoing links in $G^\ast$ to achieve strictly higher expected
    profit subject to threshold $\varepsilon$.
  - Appendix B, Proof of Theorem 1 (`output.tex` lines 1054–1180): defines on
    $\mathrm{conv}(\mathcal{G}) \subseteq \mathbb{R}^{|V|\times |V|}$ the correspondence
    $$\Phi(G) = \big\{ G' \in \mathrm{conv}(\mathcal{G}) : g'_{ij} > 0 \Rightarrow \mathbb{E}[\pi_j^t(i; G)] \ge \varepsilon \big\},$$
    applies Kakutani's fixed-point theorem to obtain $G^\ast \in \Phi(G^\ast)$, extracts an
    extreme point $\tilde G \in \mathcal{G}$ of $\Phi(G^\ast)$ via Krein–Milman, and asserts at
    lines 1166–1170 that continuity of $G \mapsto \mathbb{E}[\pi_j^t(i; G)]$ on $\mathrm{conv}(\mathcal{G})$
    transfers $\mathbb{E}[\pi_j^t(i; G^\ast)] \ge \varepsilon$ at $G^\ast$ to
    $\mathbb{E}[\pi_j^t(i; \tilde G)] \ge \varepsilon$ at the distinct vertex $\tilde G$ and
    prevents profitable unilateral deviations.

- **Statement and proof discrepancy**:
  1. **Cyclic strategic externalities preclude pure rest points**: When link profitability depends
     continuously on the active links of other agents (allowed by **S.1**), unilateral outgoing
     link modifications can form a four-cycle with no pure rest point even when **A.1–A.4** and
     **S.1–S.2** hold globally. On the 4-agent bipartite candidate pool
     `mpCandEdges = {(0, 2), (0, 3), (1, 2), (1, 3)}` (`mpConfigs = mpCandEdges.powerset`), the
     multilinear link profit map `mpProfitCont` / `mpProfit` is continuous on all of
     $\mathbb{R}^{4 \times 4}$ (**S.1**), strictly exceeds $\varepsilon = 1$ everywhere on
     $[0, 1]^{4 \times 4}$ (`mpProfitCont i j x ≥ 2 > 1`, **S.2**), and is realized at every
     configuration as the maximized `expectedDistributorProfit` of a smooth strictly decreasing
     concave linear inverse demand `linearDemandPrice (8 * M + 2) (8 * M)`, a genuine GBM
     supplier spot price (`p_exp = 1` from `p₀ = 1`, `μ = 0`, `σ = 1` solving `IsItoProcess` on
     `stdWienerInfinitePi`), and a smooth nondecreasing convex procurement cost with nonnegative zero
     rebate (`β_i ≡ 0`), with unique interior optimal procurement quantity $q^\ast = 1/2 \in (0, 1)$
     satisfying first-order optimality (**A.1–A.4**; see `mpProfitCont_realized_by_procurement`).
     Yet across all 16 configurations in `mpConfigs`, either agent `0` or agent `1` has a strictly
     profitable unilateral outgoing deviation.
  2. **Non-optimality and non-transfer in $\Phi(G)$**: First, whenever $\emptyset \in \mathcal{G}$,
     $\mathbf{0} = \mathrm{edgeIndicator}(\emptyset)$ vacuously satisfies $g'_{ij} > 0 \Rightarrow \dots$
     and is therefore a fixed point of $\Phi$ even when strictly profitable outgoing links exist
     (`edgeIndicator_empty_fixedPoint_paperThresholdCorr`,
     `paperThresholdCorr_empty_fixedPoint_not_pureStable`). Second, continuity of
     $G \mapsto \mathbb{E}[\pi_j^t(i; G)]$ on $\mathrm{conv}(\mathcal{G})$ does not imply constancy
     across extreme points of $\Phi(G^\ast)$: for $V = \mathrm{Fin}\,2$, $G_0 = \{(0, 1)\}$,
     $G_1 = \{(1, 0)\}$, $\mathcal{G} = \{G_0, G_1\}$, $\varepsilon = 1$, and
     $\mathbb{E}[\pi(g)] = 2 - 2 g_{1,0}$, the midpoint $g^\ast = \frac{1}{2}\mathbf{1}_{G_0} + \frac{1}{2}\mathbf{1}_{G_1}$
     satisfies $g^\ast \in \Phi(g^\ast)$ and $\mathbf{1}_{G_1}$ is an extreme point of
     $\Phi(g^\ast)$, yet $\mathbb{E}[\pi(\mathbf{1}_{G_1})] = 0 < 1 = \varepsilon$.

- **Lean counterexamples**:
  - `Papers.arxiv_2601_11566.matchingPennies_no_pureStableNetwork`
  - `Papers.arxiv_2601_11566.mpProfitCont_realized_by_procurement`
  - `Papers.arxiv_2601_11566.erratum_stableNetwork_matchingPennies_counterexample`
  - `Papers.arxiv_2601_11566.paperThresholdCorr_empty_fixedPoint_not_pureStable`
  - `Papers.arxiv_2601_11566.paperThresholdCorr_extremePoint_unprofitable_counterexample`

- **Proved repairs (`Papers/arxiv_2601_11566/NetworkStability.lean`)**:
  - **Pure stability under acyclic potentials or separable link profits** (matching the finite
    improvement-path argument in the Section 3.1 Remarks at `output.tex` lines 428–430):
    `Papers.arxiv_2601_11566.exists_pureStableNetwork_of_potential` and
    `Papers.arxiv_2601_11566.exists_pureStableNetwork_separable` (instantiated on
    `expectedDistributorProfit` in
    `Papers.arxiv_2601_11566.exists_nonempty_pureStableNetwork_expectedDistributorProfit`).
  - **Mixed-strategy equilibrium existence under general continuous payoffs via Kakutani's
    fixed-point theorem**: `Papers.arxiv_2601_11566.exists_mixedStableNetwork_kakutani`,
    applied to resolve the Matching Pennies network game with strict above-threshold expected link
    profits in `Papers.arxiv_2601_11566.mpProfit_exists_mixed_equilibrium`.

---

### 2. Sign Requirement for Trust Monotonicity of the Node Influence Index (Section 3.3, Theorem 3(1))

- **Source location**:
  - Section 3.3, Theorem 3(1) (`output.tex` lines 620–635) and
    Appendix B, Proof of Theorem 3 (`output.tex` lines 1207–1212): defines
    $$I_i(G) = \sum_{j : (i, j) \in E} \mathbb{E}[\pi_j^t(i)]\, B_{ij}(t)$$
    and states under Assumptions **A.2–A.3** and **C.1** alone (without **S.2**, optimal
    procurement, or a nonnegativity condition on $\mathbb{E}[\pi_j^t(i)]$) that $I_i(G)$ is
    nondecreasing in both expected profitability and downstream trust, whereas the Appendix B proof
    at line 1211 assumes each summand is nonnegative.

- **Note**:
  Under Assumptions **A.2–A.3** and **C.1** (and exact material-balance flow conservation
  $\sum_{k \in K_j} q_{jk} = q_{ij}$), the supplier spot price $p_i^t$ (modeled by Geometric
  Brownian Motion, which is unbounded above) can exceed downstream expected resale revenue per
  unit, yielding $\mathbb{E}[\pi_j^t(i)] < 0$ on an active link $(i, j) \in E$. Because
  $\partial I_i(G) / \partial B_{ij}(t) = \mathbb{E}[\pi_j^t(i)]$, increasing trust
  $B_{ij}(t) \in (0, 1)$ strictly *decreases* $I_i(G)$ whenever $\mathbb{E}[\pi_j^t(i)] < 0$.

- **Lean counterexample**:
  - `Papers.arxiv_2601_11566.influenceIndex_not_monotone_trust_of_neg_profit` (realizing
    $\mathbb{E}[\pi_1^t(0)] = -3/2 < 0$ via `expectedDistributorProfit` under strictly decreasing
    concave `linearDemandPrice 10 1`, nondecreasing convex `effectiveUnitCost 6 0`, exact flow
    balance $q_{\mathrm{down}}(1) = q_{\mathrm{up}} = 1$, downstream belief $1/2 \in (0, 1)$, and
    logistic link-activation probabilities satisfying **C.1**, where $I_0$ strictly drops from
    $-3/8$ to $-9/8$ as trust rises from $1/4$ to $3/4$ in $(0, 1)$).

- **Proved repairs (`Papers/arxiv_2601_11566/VolatilityThreshold.lean`)**:
  - `Papers.arxiv_2601_11566.influenceIndex_mono_expProfit`: $I_i(G)$ is nondecreasing in
    expected profitability when outgoing trust beliefs satisfy $B_{ij}(t) \ge 0$.
  - `Papers.arxiv_2601_11566.influenceIndex_mono_trust`: $I_i(G)$ is nondecreasing in downstream
    trust when outgoing expected profits satisfy $\mathbb{E}[\pi_j^t(i)] \ge 0$.
  - `Papers.arxiv_2601_11566.procurementObjective_max_nonneg` and
    `Papers.arxiv_2601_11566.influenceIndex_mono_trust_of_optimalProcurement`: whenever each
    link's expected profit is realized at an optimal procurement quantity on $[0, q_{\max}]$
    ($q_{\max} \ge 0$), $0 \le \mathbb{E}[\pi_j^t(i)]$ follows automatically from feasibility of
    $q = 0$, restoring trust monotonicity of $I_i(G)$.

---

### 3. Toggle Connectivity of Feasible Configuration Spaces in Ergodicity (Section 3.6, Theorem 6)

- **Source location**:
  - Section 3.6, Theorem 6 (`output.tex` lines 771–798) and Appendix B,
    Proof of Theorem 6 (`output.tex` lines 1370–1392): states that if $\mathcal{G}$ is finite and
    there exists $\eta > 0$ such that (1) every *feasible* single-edge toggle between
    $G, G' \in \mathcal{G}$ has transition probability at least $\eta$ and (2) every self-loop has
    probability $P(G \to G) \ge \eta$, then $\{G_t\}_{t \ge 0}$ is irreducible and admits a unique
    stationary distribution $\pi^\ast$. Line 1378 explicitly lists *reciprocity* restrictions among
    the feasibility constraints defining $\mathcal{G}$, and lines 1385–1389 assert that toggling
    the edges of $E(G) \triangle E(G')$ one at a time produces a path of feasible transitions in
    $\mathcal{G}$.

- **Statement and proof discrepancy**:
  When $\mathcal{G}$ imposes multi-edge structural constraints such as exact reciprocity
  ($(i, j) \in E(G) \Leftrightarrow (j, i) \in E(G)$), intermediate single-edge toggles leave
  $\mathcal{G}$. On the two-state reciprocity-constrained space
  `reciprocityConfigs = {∅, {(0, 1), (1, 0)}}` over `Fin 2`, there are *no* pairs
  $G, G' \in \mathcal{G}$ with $|E(G) \triangle E(G')| = 1$. Consequently, hypothesis (1) holds
  vacuously and hypothesis (2) holds both with $\eta = 1$ for the identity Markov kernel and with
  $\eta = 1/2$ (diagonal $= 1$) for the genuine constrained LOLOG transition kernel
  `lologConstrainedToggleKernel reciprocityConfigs θ s` for arbitrary $(d, \theta, s)$ (where
  every proposed single-edge toggle outside $\mathcal{G}$ is rejected), yet the chain is reducible
  and every convex combination of $\delta_{\emptyset}$ and $\delta_{\{(0,1),(1,0)\}}$ is
  stationary.

- **Lean counterexamples**:
  - `Papers.arxiv_2601_11566.reciprocitySubspace_not_irreducible`
  - `Papers.arxiv_2601_11566.reciprocitySubspace_lolog_not_irreducible`

- **Proved repairs (`Papers/arxiv_2601_11566/Ergodicity.lean`)**:
  - `Papers.arxiv_2601_11566.ae_tendsto_cesaro_ergodicity` (and
    `Papers.arxiv_2601_11566.isIrreducible_of_isToggleConnected`,
    `Papers.arxiv_2601_11566.existsUnique_invariant_of_isToggleConnected`,
    `Papers.arxiv_2601_11566.tendsto_tvDist_ergodicity`): proves irreducibility, aperiodicity,
    unique stationary distribution $\pi^\ast$, total-variation convergence, and almost-sure Cesàro
    ergodic convergence on any nonempty finite configuration set satisfying
    `IsToggleConnected 𝒢`.
  - `Papers.arxiv_2601_11566.isToggleConnected_powerset`,
    `Papers.arxiv_2601_11566.ae_tendsto_cesaro_ergodicity_powerset`,
    `Papers.arxiv_2601_11566.ae_tendsto_cesaro_lologToggleKernel`, and
    `Papers.arxiv_2601_11566.ae_tendsto_cesaro_lologConstrainedToggleKernel`: discharges
    `IsToggleConnected` unconditionally on the full powerset `E_cand.powerset` of any finite
    candidate link pool `E_cand` (such as adjacent-echelon supply-chain links) and constructs the
    explicit lazy LOLOG single-edge toggle Markov chains on both `E_cand.powerset` and any
    toggle-connected feasible subset `𝒢`.

---

*Minor notation note (Appendix A, Eq. (14))*: In Appendix A, Eq. (14) (`output.tex` line 1003), the
latent type index $h$ written in the denominator $B_{ij}^h(t)$ is suppressed in the numerator and
left-hand side; `Papers.arxiv_2601_11566.recursiveTypeBeliefUpdate` passes `h : H` explicitly.

## Source & Attribution

- **Title**: *On Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth*
- **Author(s)**: Gurkirat Wadhwa, Priyank Sinha
- **Copyright**: Copyright © 2025 Gurkirat Wadhwa, Priyank Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11566 (`arXiv:2601.11566v1`); arXiv econ.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All declarations live in `namespace Papers.arxiv_2601_11566` (exported via
`Papers/arxiv_2601_11566.lean`) and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or external megatheorems.

- **Formalized scope**: Every compiled mathematical definition, equation, lemma, and theorem across
  Section 2 (Sections 2.1–2.5), Section 3 (Definitions 1–2, Lemma 1, and Theorems 1–6), Section 4.1
  (resilience metrics $\mathrm{MLSP}(t)$, $\mathrm{NCR}(t)$, and their temporal averages),
  Appendix A (exact binary, multi-type recursive, and log-odds Bayesian belief updates), and
  Appendix B (proofs of Theorems 1–6).
- **Statement discrepancies**: Three compiled statement/proof discrepancies (in Theorem 1 /
  Appendix B, Theorem 3(1), and Theorem 6) are documented in `## Formalization Notes` alongside
  compiling counterexamples on the paper's mathematical carriers and proved adjusted formulations (pure
  stability under acyclic potentials or separable payoffs plus mixed-strategy equilibrium existence
  via Kakutani's fixed-point theorem; nonnegativity of outgoing expected profits for trust
  monotonicity of $I_i(G)$; and single-edge toggle connectivity `IsToggleConnected 𝒢`, proved
  unconditionally on `E_cand.powerset`).
- **Non-theorem simulation boundary**: Section 4.2–4.7 reports 100-period agent-based Monte Carlo
  simulation trajectories and plots for fast-fashion, electronics, and perishable supply chains
  (and lines 1426–1657 of `output.tex` are commented out via `\ignore{...}`); the mathematical
  resilience metrics of Section 4.1 (`meanLinkSurvivalProb`, `nodeChurnRate`,
  `avgMeanLinkSurvivalProb`, `avgNodeChurnRate`) and their structural bounds are formalized, while
  empirical simulation plots are outside deductive theorem scope.

## Module Architecture

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_11566/Defs.lean` | Sections 2.1–2.5, Section 4.1, Appendix A | Directed network predicates, GBM `supplierPrice`, `SupplierContract`, `realizedDistributorProfit`, `expectedDistributorProfit`, consumer surplus (`customerWTP`, `customerUtility`), `smoothedBeliefUpdate`, `bayesBeliefUpdate`, `recursiveTypeBeliefUpdate`, `beliefOdds`, `lologConfigProb`, `lologToggleProb`, `meanLinkSurvivalProb`, `nodeChurnRate` |
| `Papers/arxiv_2601_11566/ModelFormulation.lean` | Sections 2.1–2.5, Section 4.1, Appendix A | GBM positivity, log-normal law, $L^p$ integrability, 1st/2nd moments, and Itô SDE (`isItoProcess_supplierPrice`); conditional & unconditional profit expectation (`condExp_realizedDistributorProfit_eq`); closed-form `customerWTP_eq`, FOC (`hasDerivAt_customerUtility`), and unique optimality of `optimalCustomerQuantity`; Bayesian `[0, 1]`/`(0, 1)` invariance, normalization, probability-space Bayes conditioning (`cond_eq_bayesBeliefUpdate`, `cond_eq_recursiveTypeBeliefUpdate`), and additive log-odds update; 2-state LOLOG reduction to `Real.sigmoid`; resilience metric bounds |
| `Papers/arxiv_2601_11566/NetworkStability.lean` | Section 3.1 (Theorem 1), Appendix B | Pure stability under acyclic potentials (`exists_pureStableNetwork_of_potential`) and separable profits (`exists_pureStableNetwork_separable`); **A.1–A.4** Matching Pennies counterexample (`matchingPennies_no_pureStableNetwork`, `mpProfitCont_realized_by_procurement` with GBM `p_exp = 1` + `IsItoProcess` witness) and $\Phi(G)$ extreme-point counterexample; mixed Nash equilibrium existence via Kakutani (`exists_mixedStableNetwork_kakutani`, `mpProfit_exists_mixed_equilibrium`) |
| `Papers/arxiv_2601_11566/VolatilityThreshold.lean` | Section 3.2 (Definitions 1–2, Theorem 2), Section 3.3 (Theorem 3), Appendix B | Continuity, monotonicity, asymptotic limit, and critical volatility threshold (`volatilityThreshold`, `volatilityThreshold_spec`); continuity and conditional monotonicity of `influenceIndex`, optimal-profit nonnegativity (`procurementObjective_max_nonneg`, `influenceIndex_mono_trust_of_optimalProcurement`), and flow-balanced negative-profit counterexample (`influenceIndex_not_monotone_trust_of_neg_profit`); **C.1** bridge from `linkActivationProb` and `Real.sigmoid` (`hasFDerivAt_linkActivationProb_comp`, `hasFDerivAt_linkActivationProb_sigmoid`) and positive directional derivative/ratio (`hasDerivAt_networkStability_perturbation`, `div_deriv_networkStability_influenceIndex_pos_of_linkActivationProb`) |
| `Papers/arxiv_2601_11566/ProcurementOptimization.lean` | Section 3.4 (Lemma 1), Section 3.5 (Theorems 4–5), Appendix B | Belief derivative and monotonicity (`hasDerivAt_expectedDistributorProfit_belief`, `monotone_expectedDistributorProfit_belief`, `strictMono_expectedDistributorProfit_belief`); strict concavity and unique optimal procurement under both direct concavity (`existsUnique_optimalProcurement_of_concave`) and $C^2$ dominated differentiation (`existsUnique_optimalProcurement`); interior & endpoint optimality (`optimalProcurement_interior_foc_iff`, `optimalProcurement_zero_of_deriv_nonpos`, `optimalProcurement_qmax_of_deriv_nonneg`); global revealed-preference and local $C^1$ Implicit Function Theorem comparative statics (`optimalProcurement_anti_price`, `optimalProcurement_mono_belief`, `comparative_statics_implicit`, `comparative_statics_implicit_from_model` with local `StrictAntiOn`/`MonotoneOn`/`StrictMonoOn`) |
| `Papers/arxiv_2601_11566/Ergodicity.lean` | Section 3.6 (Theorem 6, Eq. (12)), Appendix B | Toggle connectivity (`IsToggleConnected`, `isToggleConnected_powerset`); irreducibility, aperiodicity, unique stationary distribution, total-variation convergence, and almost-sure Cesàro ergodic convergence (`ae_tendsto_cesaro_ergodicity`, `ae_tendsto_cesaro_hasLaw_ergodicity`, `ae_tendsto_cesaro_lologToggleKernel`, `ae_tendsto_cesaro_lologConstrainedToggleKernel`); reciprocity counterexamples (`reciprocitySubspace_not_irreducible`, `reciprocitySubspace_lolog_not_irreducible`) |

## Source-to-Lean Correspondence

| Compiled Source Item (`output.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_11566`) |
|:--- |:--- |
| Section 2.2, Eqs. (1)–(2) | `supplierPrice`, `supplierPrice_pos`, `hasLaw_supplierPrice`, `integrable_supplierPrice`, `integral_supplierPrice`, `integral_sq_supplierPrice`, `isItoProcess_supplierPrice`, `isItoProcess_supplierPrice_gluedWiener`, `exists_isItoProcess_supplierPrice` |
| Section 2.3, Eq. (3) | `SupplierContract`, `effectiveUnitCost`, `totalProcurementCost`, `realizedDistributorProfit`, `expectedDistributorProfit`, `condExp_realizedDistributorProfit_eq`, `integral_realizedDistributorProfit_eq` |
| Section 2.3, Eqs. (4)–(8) | `linearDemandPrice`, `optimalCustomerQuantity`, `customerWTP`, `customerWTP_eq`, `customerUtility`, `customerUtility_eq`, `customerUtility_simplified`, `hasDerivAt_customerUtility`, `deriv_customerUtility_zero_rebate_eq_zero_iff`, `existsUnique_max_customerUtility_optimalCustomerQuantity` |
| Section 2.4 Eq. (9) & Appendix A Eqs. (13)–(16) | `smoothedBeliefUpdate`, `smoothedBeliefUpdate_mem_Ioo`, `bayesBeliefUpdate`, `bayesBeliefUpdate_mem_Ioo`, `recursiveTypeBeliefUpdate`, `sum_recursiveTypeBeliefUpdate_eq_one`, `cond_eq_bayesBeliefUpdate`, `cond_eq_recursiveTypeBeliefUpdate`, `beliefOdds`, `beliefOdds_bayesBeliefUpdate`, `log_beliefOdds_bayesBeliefUpdate` |
| Section 2.5, Eq. (10) | `lologLinearScore`, `lologPartitionFun`, `lologConfigProb`, `sum_lologConfigProb_eq_one`, `lologConfigProb_pair_eq_sigmoid`, `lologToggleProb`, `lologToggleProb_pair_eq_sigmoid` |
| Section 3.1, Theorem 1 | `IsPureStableNetwork`, `exists_pureStableNetwork_of_potential`, `exists_pureStableNetwork_separable`, `exists_mixedStableNetwork_kakutani`, `mpProfitCont_realized_by_procurement`, `matchingPennies_no_pureStableNetwork`, `erratum_stableNetwork_matchingPennies_counterexample`, `paperThresholdCorr_extremePoint_unprofitable_counterexample` |
| Section 3.2, Definitions 1–2 (Eq. (11)) & Theorem 2 | `linkUtility`, `linkActivationProb`, `meanLinkSurvivalFun`, `criticalVolatility`, `continuousOn_meanLinkSurvivalFun`, `antitoneOn_meanLinkSurvivalFun`, `exists_tendsto_meanLinkSurvivalFun_atTop`, `volatilityThreshold_spec`, `volatilityThreshold` |
| Section 3.3, Theorem 3 | `influenceIndex`, `networkStabilityMeasure`, `continuous_influenceIndex`, `influenceIndex_mono_expProfit`, `influenceIndex_mono_trust`, `procurementObjective_max_nonneg`, `influenceIndex_mono_trust_of_optimalProcurement`, `influenceIndex_not_monotone_trust_of_neg_profit`, `hasFDerivAt_linkActivationProb_comp`, `hasFDerivAt_linkActivationProb_sigmoid`, `hasDerivAt_networkStability_perturbation`, `eventually_lt_networkStability_perturbation`, `div_deriv_networkStability_influenceIndex_pos`, `div_deriv_networkStability_influenceIndex_pos_of_linkActivationProb` |
| Section 3.4, Lemma 1 | `hasDerivAt_expectedDistributorProfit_belief`, `monotone_expectedDistributorProfit_belief`, `strictMono_expectedDistributorProfit_belief` |
| Section 3.5, Theorem 4 | `procurementObjective`, `strictConcaveOn_procurementObjective_of_concave`, `existsUnique_optimalProcurement_of_concave`, `strictConcaveOn_procurementObjective`, `existsUnique_optimalProcurement`, `optimalProcurement_interior_foc`, `optimalProcurement_interior_foc_iff`, `optimalProcurement_zero_of_deriv_nonpos`, `optimalProcurement_qmax_of_deriv_nonneg` |
| Section 3.5, Theorem 5 | `optimalProcurement_anti_price`, `optimalProcurement_strictAnti_price_of_interior`, `optimalProcurement_mono_belief`, `procurementFOC`, `comparative_statics_implicit`, `comparative_statics_implicit_from_model` |
| Section 3.6, Theorem 6 & Eq. (12) | `IsToggleConnected`, `isToggleConnected_powerset`, `isIrreducible_of_isToggleConnected`, `isAperiodic_of_self_pos`, `existsUnique_invariant_of_isToggleConnected`, `tendsto_tvDist_ergodicity`, `ae_tendsto_cesaro_ergodicity`, `ae_tendsto_cesaro_hasLaw_ergodicity`, `ae_tendsto_cesaro_lologToggleKernel`, `lologConstrainedToggleKernel`, `ae_tendsto_cesaro_lologConstrainedToggleKernel`, `reciprocitySubspace_not_irreducible`, `reciprocitySubspace_lolog_not_irreducible` |
| Section 4.1, Resilience Metrics | `meanLinkSurvivalProb`, `meanLinkSurvivalProb_mem_Icc`, `nodeChurnRate`, `nodeChurnRate_nonneg`, `nodeChurnRate_eq_zero_iff`, `avgMeanLinkSurvivalProb`, `avgMeanLinkSurvivalProb_mem_Icc`, `avgNodeChurnRate`, `avgNodeChurnRate_nonneg` |
