# Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> **Jing Dong, Prakirt Raj Jhunjhunwala, and Yash Kanoria**,
> *Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search*,
> `arXiv:2605.23944v1` (2026).

All declarations are isolated inside `namespace Papers.arxiv_2605_23944`, exported via
`Papers/arxiv_2605_23944.lean`, and verified by the Lean 4 kernel with zero `sorry`s.

## Source & Attribution

- **Title:** Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search
- **Authors:** Jing Dong, Prakirt Raj Jhunjhunwala, Yash Kanoria
- **Original paper copyright:** Copyright (c) 2026 the author(s)
- **Source identifier:** `arXiv:2605.23944v1`, https://arxiv.org/abs/2605.23944
- **License:** CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), full legal text at
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of warranties:** Provided as-is without warranties of any kind (see Section 5 of
  the CC BY 4.0 legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation notice:** This repository directory contains an AI-authored Lean 4 adaptation
  translating and formalizing the mathematical definitions, statements, and proofs of the source
  paper; no endorsement by the original authors is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_23944.lean` | Top-level umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2605_23944/Defs.lean` | Spherical feature space, uniform prior, vMF channel & Bayesian posterior symmetry, three-stage interaction measure, net payoff $\mathcal{P}_d(\kappa, n)$ |
| `Papers/arxiv_2605_23944/FidelityKL.lean` | Message-fidelity marginal density $p_{\kappa, d}(w)$ and KL divergence simplification |
| `Papers/arxiv_2605_23944/Decomposition.lean` | Parallel-orthogonal decomposition on $\mathcal{S}^{d-1}$, equatorial uniform law, mutual independence of $\{X_i\}$, scalar payoff integral |
| `Papers/arxiv_2605_23944/RateFunction.lean` | Large-deviations rate function $I_\rho(w, x)$, asymptotic utility $f(\rho, \alpha)$, inverse rate $J_\rho(t)$, exact rotated representation |
| `Papers/arxiv_2605_23944/Concentration.lean` | Log-Sobolev/Herbst sub-Gaussian MGF, tail, Laplace, and $L^1$ bounds on $W$; KL divergence approximation; concentration of $M_n$ |
| `Papers/arxiv_2605_23944/AsymptoticOpt.lean` | Joint strict concavity & strict submodularity of asymptotic utility, unique maximizer $(\rho^*, \alpha^*)$, global monotonicity, switching curve $\bar{c}_c(c_s)$, pure-policy closed forms |
| `Papers/arxiv_2605_23944/PosteriorUtilityApprox.lean` | Mode replacement, joint density normalization constant $A_{\rho, d}$ (including $d = 5$ counterexample and sharp repair for Claim 12), upper and lower tail bounds on $G(t)$ |
| `Papers/arxiv_2605_23944/PosteriorUtilityLimit.lean` | Uniform compact-box and pointwise product utility approximation (Proposition 2) and limit of $\mathbb{E}[M_n]$ |
| `Papers/arxiv_2605_23944/FinitePhaseTransition.lean` | Existence of finite-dimensional optimal policies, finite-dimensional pure-communication and pure-search phase transitions (Proposition 6), weighted preferences extension (Appendix C) |
| `Papers/arxiv_2605_23944/TiltedOptimality.lean` | General sampling class $\mathcal{Q}$, tilted subclass $\mathcal{Q}^{\mathrm{Tilt}}$, optimality gap of tilted sampling (Theorem 7) |
| `Papers/arxiv_2605_23944/TiltedLimit.lean` | High-dimensional limit of $\mathcal{T}_d$, optimal tilt $v^*(\rho, \alpha)$, sharp phase transition at $c_s = c_c$ (Theorem 8), comparison with posterior sampling |
| `Papers/arxiv_2605_23944/RegimesAndGaps.lean` | Complete Theorem 4, finite-dimensional performance gap (Theorem 5), pure-policy performance gaps (Corollaries 9--10), non-vacuity witnesses |

## Theorem Correspondence

Every compiled mathematical definition, lemma, proposition, theorem, corollary, claim, and
appendix extension in `main.tex` (`arXiv:2605.23944v1`) is
formalized 1-to-1:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_23944.*`) |
| :--- | :--- |
| Section 2 (`main.tex:199-265`), Eq. `eq:vMF_dist` | `FeatureSpace`, `FeatureSphere`, `priorMeasure`, `messageMeasure`, `posteriorMeasure`, `vmfNormalizer`, `jointPrefMsgMeasure_eq_bind_posterior`, `productUtility`, `productUtility_eq_one_sub_half_norm_sub_sq`, `menuMeasure`, `interactionMeasure`, `expectedMenuUtility`, `expectedCommKL`, `payoff`, `payoff_zero_one` |
| Section 2.1 (`main.tex:267-284`), Eqs. `eq:h_decomposition`, `eq:util_representation` | `OrthSubspace`, `OrthSphere`, `sphereFromDecomp`, `orthComponent`, `featureSphere_eq_msgFidelity_add_orthComponent`, `productUtility_eq_msgFidelity_add_orthComponent`, `indepFun_msgFidelity_orthComponent` |
| Lemma 1 (`lem:prelim_results`, `main.tex:285-308`) | (i) `fidelityPDF_eq_normConst_mul`, `map_msgFidelity_posteriorMeasure`, `map_orthSphereComponent_posteriorMeasure`; (ii) `map_orthInner_posterior_prod_menu`, `iIndepFun_orthInner_posterior_prod_menu`; (iii) `klDiv_posteriorMeasure_priorMeasure`, `expectedCommKL_eq`; payoff identity `payoff_eq_integral_scalarDecompMeasure` |
| Proposition 2 (`prop: utility_approx`, `main.tex:337-354`) | `simplifiedUtil`, `rateFun`, `asympUtility`, `minRate`, `exists_expectedMenuUtility_approx_uniform`, `exists_expectedMenuUtility_approx`, `proposition_utility_approx` |
| Proposition 3 (`prop: kl_approx`, `main.tex:356-365`) | `klApproxConst`, `expectedCommKL_approx` |
| Eq. `eq:joint_opt` (`main.tex:368-371`) | `asympPayoff`, `optJoint`, `optRho`, `optAlpha`, `asympPayoff_optRho_optAlpha`, `asympPayoff_lt_optJoint_of_ne` |
| Theorem 4 (`thm:asym_opt`, `main.tex:374-393`) | `tendsto_optFinitePayoff_and_asympPolicy`, `antitoneOn_optRho_right`, `monotoneOn_optRho_left`, `monotoneOn_optAlpha_right`, `antitoneOn_optAlpha_left`, `deriv_optRho_right_nonpos`, `deriv_optRho_left_nonneg`, `deriv_optAlpha_right_nonneg`, `deriv_optAlpha_left_nonpos`, `commThreshold`, `commThreshold_pos`, `commThreshold_lt_self`, `optRho_eq_zero_iff`, `hybrid_regime_strict`, `theorem_asym_opt` |
| Theorem 5 (`thm: perf_gap`, `main.tex:435-443`) | `optFinitePayoff_sub_asympPolicy_le`, `theorem_perf_gap` |
| Proposition 6 (`prop:finite_phase_transition`, `main.tex:450-457`) | `optFinitePayoff`, `IsOptimalFinitePolicy`, `exists_isOptimalFinitePolicy`, `finite_pure_comm_regime`, `finite_pure_search_regime`, `proposition_finite_phase_transition` |
| Section 4 (`sec:tilted_dist`, `main.tex:473-484`) | `samplingKernel`, `tiltedKernel`, `samplingClass`, `tiltedSamplingClass`, `tiltedSamplingClass_subset_samplingClass`, `posteriorMeasure_mem_samplingClass`, `expectedSamplingUtility` |
| Theorem 7 (`thm:tilt_opt`, `main.tex:486-498`) | `expectedSamplingUtility_tiltedKernel`, `tiltOptGapConst`, `expectedSamplingUtility_le_tilted_add`, `sSup_expectedSamplingUtility_le_tilted`, `expectedSamplingUtility_le_tilted_add_of_measurable` |
| Theorem 8 (`thm:tilt`, `main.tex:516-543`) & Section 4.0.1 (`main.tex:560-571`) | `tiltedPayoff`, `tiltedPayoff_eq_expectedSamplingUtility`, `asympTiltedPayoff`, `tendsto_tiltedPayoff_of_scaling`, `tendsto_tiltedPayoff`, `optTilt`, `rho_lt_optTilt`, `tiltOptZ`, `optTiltedPayoff`, `tilted_pure_comm_regime`, `tilted_pure_search_regime`, `tilted_equal_cost_regime`, `theorem_tilt`, `optJoint_le_optTiltedPayoff`, `optJoint_lt_optTiltedPayoff_of_lt`, `optJoint_eq_optTiltedPayoff_of_le`, `tilted_policy_comparison` |
| Appendix A.1 & Corollary 9 (`cor:brute_force_gap`, `main.tex:583-598`) | `optSearchAlpha`, `optSearch`, `isMaxOn_optSearchAlpha`, `corollary_brute_force_gap` |
| Appendix A.2 & Corollary 10 (`cor:comm_gap`, `main.tex:603-627`) | `optCommRho`, `optComm`, `isMaxOn_optCommRho`, `optRho_le_optCommRho`, `tendsto_optRho_optCommRho`, `corollary_comm_gap` |
| Appendix C (`sec:weighted_prefer`, `main.tex:644-670`) | `weightedCombine`, `productUtility_weightedCombine`, `weightedMenuMaxUtility`, `weightedMenuMaxUtility_eq`, `weightedPayoff`, `weightedPayoff_eq_decomp` |
| Lemma 11 (`lem:w_concentration`, `main.tex:725-745`) | `hasSubgaussianMGF_fidelity`, `fidelity_mgf_le`, `fidelity_tail_le`, `laplace_integral_bounds`, `fidelity_laplace_bounds`, `fidelity_abs_sub_rho_le` |
| Claim 12 (`claim:A_rho_d_bound`, `main.tex:887-915`) | `normConstA`, `normConstA_five_ge`, `tendsto_normConstA_five_atTop`, `not_exists_universal_upper_bound_normConstA` (counterexample), `normConstA_bounds`, `normConstA_le_four` (sharp repair; see Formalization Notes) |
| Claim 13 (`claim:g_upper_bound`, `main.tex:918-936`) | `tailUpperConst`, `tailProbG_le` |
| Claim 14 (`claim:g_lower_bound`, `main.tex:939-1026`) | `exists_tailProbG_lower_bound_uniform`, `exists_tailProbG_lower_bound` |
| Non-vacuity witnesses (`d = 15`, hybrid & search-only regimes, tilted & weighted) | `nonvacuity_model_and_regimes`, `nonvacuity_tilted_and_weighted` |

Empirical and qualitative visualization sections (Sections 3.2.2 and 3.3.2, Appendix B, and
Figures 1--6) contain Monte Carlo plots and qualitative illustrations rather than mathematical
theorems and are not formalized.

## Formalization Notes

1. **Claim 12 (`claim:A_rho_d_bound`, `main.tex:887-915`, `arXiv:2605.23944v1`):**
   In the proof of Proposition 2 (Appendix E.1), Claim 12 states that the joint normalization
   constant $A_{\rho, d}$ satisfies $\frac{d - 4}{2\pi} \le A_{\rho, d} \le \frac{d - 3}{K^2}$
   for the universal constant $K$ from Lemma 11 (`lem:w_concentration`). The proof at
   `main.tex:912` drops the factor $(1 - \rho^2)$ from the lower Laplace integral bound of
   Lemma 11 (`main.tex:904`). As $\rho \to 1^-$, $A_{\rho, d}$ diverges for every fixed $d \ge 5$;
   in particular, at $d = 5$ we prove the explicit lower bound
   $A_{\rho, 5} \ge \frac{\rho^2}{2 e (1 - \rho^2)}$
   (`Papers.arxiv_2605_23944.normConstA_five_ge`), divergence
   `Papers.arxiv_2605_23944.tendsto_normConstA_five_atTop`, and the refutation
   `Papers.arxiv_2605_23944.not_exists_universal_upper_bound_normConstA` under standard Lean
   axioms.

   We prove the sharp repaired two-sided bound
   $\frac{d - 4}{2\pi} \le A_{\rho, d} \le \frac{d - 3}{K^2 (1 - \rho^2)}$ for all $d \ge 5$ and
   $\rho \in [0, 1)$ (`Papers.arxiv_2605_23944.normConstA_bounds`, plus `normConstA_le_four` at
   $d = 4$). Crucially, Claim 13 (`claim:g_upper_bound`) and all downstream results (Proposition 2,
   Theorems 4--5, Corollaries 9--10) remain fully valid with no weakened hypotheses: on the
   superlevel set $\{V_\rho(w, x) \ge \rho^2\}$, the width of the $w$-slice satisfies
   $1 - w \le 18 (1 - \rho^2)$
   (`Papers.arxiv_2605_23944.one_sub_le_eighteen_mul_one_sub_sq_of_simplifiedUtil_ge`), which
   cancels the $(1 - \rho^2)^{-1}$ factor in $A_{\rho, d}$ and yields a truly universal constant
   in `Papers.arxiv_2605_23944.tailProbG_le`.
