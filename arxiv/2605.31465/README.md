# Formalization of *The Nonparametric Kiefer--Weiss Problem* (`arXiv:2605.31465v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Fauss, H. Vincent Poor, and Abdelhak M. Zoubir, *"The
Nonparametric Kiefer--Weiss Problem"* ([`arXiv:2605.31465`](https://arxiv.org/abs/2605.31465),
version `v1`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Nonparametric Kiefer--Weiss Problem*
- **Author(s)**: Michael Fauss, H. Vincent Poor, Abdelhak M. Zoubir
- **Copyright**: Copyright © 2026 Michael Fauss, H. Vincent Poor, Abdelhak M. Zoubir (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.31465 (`arXiv:2605.31465v1`); arXiv `math.ST`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) documentation files are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope and Verification

- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Canonical carriers**: Observation sequences live in `ℕ → X` equipped with product and
  infinite-product probability measures (`Measure.infinitePi`, `Measure.pi`), Radon--Nikodym
  likelihood ratios (`Measure.rnDeriv`), Gaussian distributions (`ProbabilityTheory.gaussianReal`,
  `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.cdf`, `ProbabilityTheory.gaussianQ`,
  `ProbabilityTheory.millsRatio`), Bernoulli measures (`ProbabilityTheory.bernoulliMeasure`), and
  Kullback--Leibler divergences (`InformationTheory.klDiv`, `InformationTheory.binaryKL`). All
  declarations reside inside `namespace Papers.arxiv_2605_31465`.
- **Mathematical coverage**: Every mathematical definition, theorem, lemma, corollary,
  approximation bound, model construction, and analytical property from compiled
  `manuscript.tex` (Sections 2–7 and Appendices A–I) is proved
  in Lean 4, including sharp repairs and concrete counterexamples for five local statement or
  proof-step discrepancies documented in [Formalization Notes](#formalization-notes).
- **Numerical simulation notes**: Section 7 includes Monte Carlo stopping-time and
  randomization-count histograms (`Figures/stopping_time.pdf`, `Figures/n_rand.pdf`), empirical
  summary tables (`tab:stopping_time_statistics`, `tab:randomization_statistics`), and Python
  discretized cubic-spline plots (`Figures/rho_z.pdf`, `Figures/rho_c.pdf`, `Figures/m_star.pdf`,
  `Figures/p_err_sum.pdf`); those numerical plots and Monte Carlo experiments are simulation
  illustrations rather than mathematical theorems, whereas every analytical identity, optimality
  statement, involution symmetry, `m*(1) = 1` proof, early-conjecture disproof, and trajectory
  evolution rule in Section 7 is formalized in full.

## Module Map

| Module | Sections / Appendices | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2605.31465.lean`](Papers/arxiv_2605_31465/) | Root exporter | Re-exports all 12 submodules below |
| [`Defs.lean`](Papers/arxiv_2605_31465/Defs.lean) | §§2, 3.1, App. A | `StoppingPolicy`, `DecisionPolicy`, `TestingPolicy`, `kwCap`, `survivalProb`, `stopMass`, `condExpectedSampleSize`, `expectedSampleSize`, `feasibleStoppingPolicies_eq_pointwise`, `fixedSampleStoppingPolicy`, `truncateStoppingPolicy`, `mixStoppingPolicy` |
| [`DecisionReduction.lean`](Papers/arxiv_2605_31465/DecisionReduction.lean) | §§2, 3.2, App. B | `iidSeqMeasure`, `stepLR`, `prefixLR`, `seqLR`, `typeIError`, `typeIIError`, `weightedError`, `stoppingCost`, `optLRDecisionPolicy`, `isMinOn_weightedError_optLRDecisionPolicy`, `minimalStoppingCost`, `convexOn_minimalStoppingCost_c`, `concaveOn_minimalStoppingCost_z` |
| [`Approximations.lean`](Papers/arxiv_2605_31465/Approximations.lean) | §6, App. I | `neg_lt_gaussianPDFReal_div_cdf`, `normalFSSTCostApprox`, `approxUpperBoundObjective`, `approxLowerBound`, `exists_isMaxOn_approxUpperBoundObjective`, `exists_isMaxOn_asymptoticHighLRObjective`, `div_add_sqrt_lt_of_isMaxOn_asymptoticHighLRObjective` |
| [`LimitedRandomness.lean`](Papers/arxiv_2605_31465/LimitedRandomness.lean) | §4.1, Apps. D–E | `HasFiniteRandomizations`, `finiteRandStoppingPolicies`, `finiteRandStoppingCost`, `finiteRandStoppingCost_zero`, `randGain`, `supRandGain`, `finiteRandStoppingCost_succ_lt_one`, `finiteRandStoppingCost_succ_one_le`, `continuousOn_finiteRandStoppingCost_c` |
| [`ExamplesModels.lean`](Papers/arxiv_2605_31465/ExamplesModels.lean) | §§2, 6, 7 | `bernoulliThirdMeasure`, `bernoulliTwoThirdsMeasure`, `standingAssumptions_bernoulli`, `stdGaussianMeasure`, `unitMeanGaussianMeasure`, `standingAssumptions_gaussian`, `klDiv_stdGaussian_unitMeanGaussian`, `stoppingCost_stdGaussian_fixedSampleStoppingPolicy`, `approxUpperBoundObjective_stdGaussian_eq` |
| [`LimitedRandomnessPolicy.lean`](Papers/arxiv_2605_31465/LimitedRandomnessPolicy.lean) | §4.1 (Thm 4.4) | `contCondition`, `literalOptBudgetLimited`, `literalFiniteRandPolicy_not_mem_finiteRandStoppingPolicies_bernoulli`, `optBudgetGain`, `limitedRandPolicy`, `limitedRandPolicy_mem_finiteRandStoppingPolicies`, `isMinOn_stoppingCost_limitedRandPolicy` |
| [`BellmanEquation.lean`](Papers/arxiv_2605_31465/BellmanEquation.lean) | §§4.2, 5, Apps. F–G | `tendsto_finiteRandStoppingCost_minimalStoppingCost`, `unlimitedRandGain`, `supUnlimitedRandGain`, `minimalStoppingCost_bellman`, `minimalStoppingCost_eq_of_bellman`, `minimalStoppingCost_linear_Icc`, `minimalStoppingCost_bellman_nat`, `logStepLR`, `minimalStoppingCostLLR_bellman`, `mStar`, `budgetStoppingPolicy` |
| [`OptimalPolicy.lean`](Papers/arxiv_2605_31465/OptimalPolicy.lean) | §§3.2, 4.2, 5, Apps. C, H | `antitoneOn_unlimitedRandGain_Ici_mStar`, `condExpectedSampleSize_budgetStoppingPolicy_le`, `condExpectedSampleSize_budgetStoppingPolicy_eq_iff`, `optStoppingPolicy`, `isMinOn_stoppingCost_optStoppingPolicy`, `exists_isMinOn_stoppingCost`, `strictAntiOn_minimalStoppingCost_c`, `not_monotoneOn_minimalStoppingCost_c_Ici_mStar`, `minimaxExpectedSampleSize`, `isMinOn_minimaxExpectedSampleSize` |
| [`ExamplesBellman.lean`](Papers/arxiv_2605_31465/ExamplesBellman.lean) | §7 (Eqs. (32)–(33), sym.) | `logStepLR_bernoulliThird_two`, `minimalStoppingCostLLR_bernoulli_bellman`, `logStepLR_stdGaussian_ae_exp`, `minimalStoppingCostLLR_gaussian_bellman`, `mapStoppingPolicy`, `mStar_inv_of_involution`, `mStar_bernoulliThird_pow_neg`, `mStar_stdGaussian_exp_neg` |
| [`ExamplesBounds.lean`](Papers/arxiv_2605_31465/ExamplesBounds.lean) | §7 (`m*(1) = 1`) | `stoppingCost_one_ge_one_sub_sqrt`, `minimalStoppingCost_one_ge_one_sub_sqrt`, `mStar_bernoulliThird_one`, `mStar_stdGaussian_one` |
| [`Examples.lean`](Papers/arxiv_2605_31465/Examples.lean) | §7.3, Apps. G–H | `bernoulli_disproves_literal_early_conjecture`, `bernoulli_disproves_intended_conjecture_z_one`, `bernoulli_disproves_intended_conjecture_nat`, `budgetState_stdGaussian_unitLR`, `optStoppingPolicy_prob_stdGaussian_unitLR`, `budgetState_bernoulliThird_allOnes_fst`, `one_sub_optStoppingPolicy_prob_succ_of_le`, `tildeRho_bernoulli_one_not_affine_Icc_two_three`, `not_monotoneOn_minimalStoppingCost_bernoulli_one` |
| [`EqualizationErrata.lean`](Papers/arxiv_2605_31465/EqualizationErrata.lean) | §5 (bullet 1) | `survivalProb_mul_budget_ge_of_le`, `fastGrowthBudget`, `not_forall_budgetStoppingPolicy_equalization`, `tendsto_mStar_stdGaussian_atTop`, `exists_optStoppingPolicy_condExpectedSampleSize_lt_two`, `exists_optStoppingPolicy_condExpectedSampleSize_lt_one`, `not_forall_optStoppingPolicy_equalization` |

## Formalization Notes

All five discrepancies encountered in `manuscript.tex` (`arXiv:2605.31465v1`)
have sharp repairs and all main theorems of the paper remain valid; see [Formalization Notes](#formalization-notes) for
the full summary, exact line references, and Lean counterexamples.

### Formalization Errata and Statement Notes (`arXiv:2605.31465v1`)

This document records mathematical discrepancies identified during formalization of Michael Fauss,
H. Vincent Poor, and Abdelhak M. Zoubir, *"The Nonparametric Kiefer--Weiss Problem"*
([`arXiv:2605.31465`](https://arxiv.org/abs/2605.31465), version `v1`,
`manuscript.tex`). Every item below admits a sharp repair under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all main optimality
theorems of the paper remain intact.

### 1. Theorem 4.4 (`manuscript.tex:293-318`)

- **Source statement (Eqs. (15)–(16))**:
  1. At `k = 0`, Eq. (15) sets `b_0^*(z, c) = c`, making `\psi_{0,0}^* = 1 - c / c = 0`
     whenever `c > 0` (Eq. (16), line 313) and indeterminate `0 / 0` when `c = 0`.
     For `0 < c < 1`, continuing deterministically at stage `0` violates `\mathbb{E}_\psi[\tau] \le c`
     because at least one sample is taken (`\tau \ge 1 > c`).
  2. When `c ≥ 1` and Eq. (14) fails, Eq. (15) (line 307) writes
     `\argmax_{b \ge 1} r_{k-1}(z, b)` without the feasibility constraint `b \ge c` required so that
     `1 - c / b ∈ [0, 1]` (unlike Lemma 4.3, Eq. (13) at line 280).
  3. Line 298 writes `k_{t-1}` as a typographical subscript slip for `k_{t+1}`.
- **Counterexamples (`LimitedRandomnessPolicy.lean`)**:
  - General non-empty space:
    `Papers.arxiv_2605_31465.not_mem_finiteRandStoppingPolicies_literal_of_Ioo` proves that
    for any nonempty `X` and `0 < c < 1`, matching the literal `\psi_{0,0}^* = 0` forces
    `ψ ∉ finiteRandStoppingPolicies X c 0`.
  - Concrete model under all standing Section 2 hypotheses (`standingAssumptions_bernoulli`):
    `Papers.arxiv_2605_31465.literalFiniteRandPolicy_not_mem_finiteRandStoppingPolicies_bernoulli`
    constructs `literalZeroRandPolicy (1 / 2)` on the Bernoulli(`1/3` vs `2/3`) model at
    `(z, c, k) = (1, 1/2, 0)`, matching the literal recursion at every stage and violating
    `finiteRandStoppingPolicies Bool (1 / 2) 0` (`1 ≤ condExpectedSampleSize`).
- **Sharp repair (`LimitedRandomnessPolicy.lean`)**:
  `limitedRandPolicy` stops deterministically (`\psi = 1`) whenever `c < 1` at `k = 0`, continues
  (`0`) whenever `c ≥ 1` at `k = 0`, and maximizes `r_{k-1}(z, b)` over `b ≥ \max\{1, c\}` (`optBudgetGain`).
  Feasibility, sample-budget equalization (`k ≥ 1`), and optimality are proved in
  `limitedRandPolicy_mem_finiteRandStoppingPolicies`, `stoppingCost_limitedRandPolicy`, and
  `isMinOn_stoppingCost_limitedRandPolicy`.

### 2. Appendix G (`manuscript.tex:996-1020`)

- **Source statement**: To prove piecewise linearity of `\rho(z, \bullet)` in Lemma 4.7, Appendix G
  introduces the auxiliary sequence `\tilde{\rho}_k` (Eq. (54), line 998)
  and claims by induction (lines 1005–1019) that for every finite `k ≥ 0`, `\tilde{\rho}_k(z, \bullet)`
  is piecewise linear on all unit intervals `[n, n + 1]` (`n ∈ \mathbb{N}_{\ge 0}`).
  Because taking a supremum over `b ≥ \max\{1, c\}` switches between `b = c` (constant `\mathbb{E}_0[\tilde{\rho}_{k-1}(\dots, c-1)]`)
  and `b = m` (linear in `c`) inside an interval `(n, n + 1)`, `\tilde{\rho}_k(z, \bullet)` need not
  be affine on `[n, n + 1]` for finite `k`.
- **Counterexample (`Examples.lean`, `ExamplesBounds.lean`)**:
  On the Bernoulli(`1/3` vs `2/3`) model satisfying all standing assumptions (`standingAssumptions_bernoulli`),
  `Papers.arxiv_2605_31465.tildeRho_bernoulli_one_not_affine_Icc_two_three` proves for `k = 1, z = 1`
  that `tildeRho bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 1 2 = 2 / 3`,
  `16 / 27 < tildeRho ... 1 1 (5 / 2)`, and `tildeRho ... 1 1 3 ≤ 14 / 27`, so the midpoint strictly
  exceeds the chord average `(rt 2 + rt 3) / 2 < rt (5 / 2)` and `\tilde{\rho}_1(1, \bullet)` is
  not affine on `[2, 3]`.
- **Sharp repair (`BellmanEquation.lean`)**:
  Lemma 4.7 (`minimalStoppingCost_linear_Icc` and `minimalStoppingCost_eq_of_mem_Icc`) holds in full
  and is proved directly by induction on `n : ℕ` using `convexOn_minimalStoppingCost_c` and the
  limit Bellman equation `minimalStoppingCost_bellman`.

### 3. Appendix H (`manuscript.tex:1043`)

- **Source statement**: In the case `c > m^*(z)` of Theorem 4.9, line 1043 writes:
  *"Since `\rho(z, \bullet)` is convex, it is non-decreasing on `\mathbb{R}_{\ge m^*(z)}`."*
  In fact, `\rho(z, \bullet)` is non-increasing on all of `[0, ∞)` (`antitone_minimalStoppingCost_c`),
  and under the standing Section 2 assumptions it is strictly decreasing on `[0, ∞)` for every `z > 0`.
- **Counterexamples (`OptimalPolicy.lean`, `Examples.lean`)**:
  - General refutation under standing Section 2 assumptions:
    `Papers.arxiv_2605_31465.not_monotoneOn_minimalStoppingCost_c_Ici_mStar` proves from
    `strictAntiOn_minimalStoppingCost_c` that `c ↦ \rho(z, c)` is never `MonotoneOn` on
    `[m^*(z), ∞)` when `P₁ ≪ P₀`, `P₀ ≪ P₁`, `0 < klDiv P₀ P₁`, and `0 < z`.
  - Concrete Bernoulli instantiation:
    `Papers.arxiv_2605_31465.not_monotoneOn_minimalStoppingCost_bernoulli_one`.
- **Sharp repair (`OptimalPolicy.lean`)**:
  `\argmax_{b \ge c} r(z, b) = c` for `c \ge m^*(z)` follows instead from convexity of `\rho(z, \bullet)`
  yielding concavity of `b \mapsto g(z) - \mathbb{E}_0[\rho(z p_1(X)/p_0(X), b - 1)]` on `[1, ∞)`,
  whose slope `r(z, b)` from `(0, 0)` is therefore non-increasing on `[m^*(z), ∞)`
  (`antitoneOn_unlimitedRandGain_Ici_mStar`, `unlimitedRandGain_max_mStar_eq_supUnlimitedRandGain`),
  preserving Theorem 4.9 (`isMinOn_stoppingCost_optStoppingPolicy`) intact.

### 4. Section 5 Bullet 1 (`manuscript.tex:414`) — Universal Equalization

- **Source statement**: Line 414 asserts two universal equalization properties:
  1. `\mathbb{E}_{\psi^*}[\tau(\mathbf{x})] = c` for all trajectories `\mathbf{x} \in \mathcal{X}^\infty`;
  2. by construction, the same equalization holds for *all* functions `m : \mathbb{R}_{\ge 0} \to \mathbb{N}_{\ge 1}`.
  In reality, the telescoping identity `\sum_{t=0}^{N-1} S_{t+1}(\mathbf{x}) = c_0 - S_N(\mathbf{x}) c_N(\mathbf{x})`
  (`sum_survivalProb_budgetStoppingPolicy`) implies `\mathbb{E}_{\psi}[\tau(\mathbf{x})] \le c_0`
  universally (`condExpectedSampleSize_budgetStoppingPolicy_le`), with equality if and only if
  `S_N(\mathbf{x}) c_N(\mathbf{x}) \to 0` (`condExpectedSampleSize_budgetStoppingPolicy_eq_iff`). Along
  trajectories where likelihood ratios drive `\sum_{t=0}^\infty 1 / m(z_t) < \infty`, the remainder
  `S_N(\mathbf{x}) c_N(\mathbf{x})` stays bounded away from `0` and expected sample size falls strictly
  below `c_0`.
- **Counterexamples (`EqualizationErrata.lean`)**:
  - Arbitrary `m : ℝ → ℕ≥1`: `Papers.arxiv_2605_31465.fastGrowthBudget` (`m(z) = \max\{1, \lceil 4z \rceil\}`)
    on the Bernoulli(`1/3` vs `2/3`) model at `z_0 = 1, c_0 = 1`, `x_t = \mathrm{true}` satisfies
    `condExpectedSampleSize \le 1 / 2 < 1` (`exists_budgetStoppingPolicy_condExpectedSampleSize_lt`,
    `not_forall_budgetStoppingPolicy_equalization`).
  - Optimal policy `\psi^*` (`optStoppingPolicy`): proving `m^*(z) \to \infty` as `z \to \infty` in the
    Gaussian `\mathcal{N}(0, 1)` vs `\mathcal{N}(1, 1)` model (`tendsto_mStar_stdGaussian_atTop`),
    `Papers.arxiv_2605_31465.exists_optStoppingPolicy_condExpectedSampleSize_lt_two` constructs a
    trajectory at `z_0 = 1, c_0 = 2` with `condExpectedSampleSize \psi^* x \le 5 / 4 < 2` (and
    `exists_optStoppingPolicy_condExpectedSampleSize_lt_one` gives `≤ 1 / 2 < 1` at `c_0 = 1` for
    large `z_0 \ge 1`), proving `not_forall_optStoppingPolicy_equalization_gaussian` and
    `not_forall_optStoppingPolicy_equalization`.
- **Sharp repair (`OptimalPolicy.lean`)**:
  Equalization holds unconditionally whenever `t \mapsto m(z_t)` is bounded along `\mathbf{x}`
  (`condExpectedSampleSize_budgetStoppingPolicy_eq_of_bounded`), and Theorem 4.9 optimality
  (`stoppingCost_optStoppingPolicy`, `isMinOn_stoppingCost_optStoppingPolicy`) holds via `K`-step
  Bellman contraction without requiring everywhere equalization. Moreover, every optimal pair
  `(\psi^*, \delta^*)` still satisfies worst-case minimax sample-size equalization
  `\sup_{\mathbf{P}} \mathbb{E}_{\mathbf{P}, \psi^*}[T] = c` under the standing Section 2
  assumptions (`expectedSampleSize_sup_eq_of_isOptimal`).

### 5. Section 7.3 (`manuscript.tex:587`) — Early-Conjecture Statement Order

- **Source statement**: Line 587 states *"a conjecture we had at an early stage of this work, namely,
  that `\rho_0(z, c) \le \rho(z, c) \le \rho_0(z, c + 1)`. Clearly, the second bound does not hold in
  general."* Because every deterministic policy belongs to `\mathcal{I}_c^\infty`, the reversed
  inequality `\rho(z, c) \le \rho_0(z, c)` always holds (`minimalStoppingCost_le_finiteRandStoppingCost`),
  while both the literal left bound `\rho_0(z, c) \le \rho(z, c)` and the intended monotonicity bound
  `\rho_0(z, c + 1) \le \rho(z, c)` (explicitly noted as false by the authors) can fail strictly.
- **Counterexamples (`Examples.lean`)**:
  On the Bernoulli(`1/3` vs `2/3`) model satisfying `standingAssumptions_bernoulli`:
  - `Papers.arxiv_2605_31465.bernoulli_disproves_literal_early_conjecture`: proves
    `\rho(1, 2) \le 16 / 27 < 2 / 3 = \rho_0(1, 2)` and `\rho(1, 3 / 2) \le 17 / 27 < 2 / 3 = \rho_0(1, 3 / 2)`.
  - `Papers.arxiv_2605_31465.bernoulli_disproves_intended_conjecture_z_one`: proves
    `\rho(1, 3 / 2) \le 17 / 27 < 2 / 3 = \rho_0(1, 3 / 2 + 1)`.
  - `Papers.arxiv_2605_31465.bernoulli_disproves_intended_conjecture_nat`: proves at integer budget
    `c = 1` and `z = 4` (by mixing `N = 0` and `N = 3` with weight `2 / 3`) that
    `\rho(4, 1) \le 77 / 81 < 1 = \rho_0(4, 1 + 1) = \rho_0(4, 1)`.
