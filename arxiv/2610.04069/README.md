# Lean 4 Formalization of `arXiv:2610.04069v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, constructions, counterexamples, and proofs in *Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains* (`arXiv:2610.04069v1`). All declarations live in `namespace Papers.arxiv_2610_04069` and compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains*
- **Author(s)**: Romain Azaïs, Benoît Henry, Henri Péchoux
- **Copyright**: Copyright © 2026 Romain Azaïs, Benoît Henry, Henri Péchoux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04069 (`arXiv:2610.04069v1`, 2026-10-02); arXiv `math.ST` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**: Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, remark, and counterexample across Section 1 (`Proposition 1.1`), Part I / Section 2 (`sec-theory-known-kernel.tex`) and Appendix 1 (Known-Kernel Theory: `Remark 2.1`, `Propositions 2.2–2.4`, `Lemma 2.5`, `Theorem 2.6` in all three parts, `Propositions 2.7–2.10`, `Remark 2.11`, `Propositions 2.12–2.17`, and `Lemmas A.1–A.2`), the random-surfer unweighted and weighted reversible Markov chain models of Section 3, Part II / Section 4 (`sec-theory-parametric-kernel.tex`) and Appendix 2 (Parametric-Kernel Theory: `Conditions A–B`, `Remark 4.1`, `Proposition 4.2`, `Remark 4.3`, `Theorem 4.4`, `Remark 4.5`, `Corollaries 4.6–4.8`, and `Remark 4.9`), and Section 5.1 / Appendix 3 (Lazy Birth-and-Death Model: `Proposition 5.1`, `Lemma 5.2`, `Propositions 5.3–5.6`, and symmetry for `θ > 1/2`), together with non-vacuity witnesses for the main comparison and data-partition theorems.
- **Outside theorem scope**: Subsections 3.1–3.2 (numerical Erdős–Rényi Monte Carlo studies and Lyon TCL GTFS transport-network data analysis) and Subsections 5.2–5.3 (numerical birth-and-death Monte Carlo studies and Lyon Vélo'v bike-sharing real-data analysis) contain empirical simulations, plots, and data-processing tables with no mathematical theorems and are not formalized.
- **Source discrepancies**: Two mathematical discrepancies in `arXiv:2610.04069v1` (ambient-`ℤ` counting-measure irreducibility/aperiodicity/positive recurrence at `θ = 0` in Proposition 1.1, and mutual inconsistency of the verbatim moment/rate assumptions in Corollary 4.6) are formally proved, documented, and repaired in [Formalization Notes](#formalization-notes).

## Module Map

Module directory: [`Papers/arxiv_2610_04069/`](Papers/arxiv_2610_04069/).

### Discontinuous Ergodic Regime (`DiscontinuousErgodicity/`)
- [`DiscontinuousErgodicity/Kernel.lean`](Papers/arxiv_2610_04069/DiscontinuousErgodicity/Kernel.lean) — Parametric kernel `paramEscapeKernel` on `ℤ`, Markov property, transition evaluations, and pointwise continuity in `θ`.
- [`DiscontinuousErgodicity/ZeroRegime.lean`](Papers/arxiv_2610_04069/DiscontinuousErgodicity/ZeroRegime.lean) — Proposition 1.1 (`θ = 0`): ambient-`ℤ` counting-measure non-irreducibility/non-aperiodicity/transience on `|x| ≥ 2` (`not_isIrreducible_paramEscapeKernel_zero`, `not_isAperiodic_paramEscapeKernel_zero`, `not_isPositiveRecurrent_paramEscapeKernel_zero_two`), global `δ₀`- and `π₀`-irreducibility on `ℤ` (`isIrreducible_dirac_zero_paramEscapeKernel_zero`, `isIrreducible_invariant_paramEscapeKernel_zero`), global Doeblin minorization and geometric TV mixing (`isDoeblinMinorized_paramEscapeKernel_zero`, `existsUnique_invariant_paramEscapeKernel_zero`), and support restriction `paramEscapeSupportKernel` on `{-1, 0, 1}`.
- [`DiscontinuousErgodicity/EscapeRegime.lean`](Papers/arxiv_2610_04069/DiscontinuousErgodicity/EscapeRegime.lean) — Proposition 1.1 (`θ ≠ 0`): positive escape probability to `+∞`/`-∞` (`markovChainLaw_paramEscapeKernel_escape_pos`) and nonexistence of invariant probability distributions on `ℤ` (`not_exists_invariant_paramEscapeKernel_of_ne_zero`).

### Known-Kernel Theory (`KnownKernel/`)
- [`KnownKernel/Basic.lean`](Papers/arxiv_2610_04069/KnownKernel/Basic.lean) — `IsUniformlyErgodic`, `IsIidScheme`, `IsMarkovScheme`, `lookAheadEst`, `lookAheadFunEst`, `totalMSE`, `asymptoticMSE`, Remark 2.1 (`lookAheadEst_eq_bind_empiricalMeasure`), Proposition 2.2 (`prop_2_1_consistency_unbiasedness`), Proposition 2.12 (`prop_2_8_variance_iid_functional`), and Proposition 2.3 (`prop_2_2_variance_iid_pointwise`).
- [`KnownKernel/MixingAndCov.lean`](Papers/arxiv_2610_04069/KnownKernel/MixingAndCov.lean) — Uniform `L²(π)` geometric mixing contraction and Lemma A.1 (`cov_lookAheadContrib_fun_eq_integral`).
- [`KnownKernel/FunctionalCLT.lean`](Papers/arxiv_2610_04069/KnownKernel/FunctionalCLT.lean) — Functional CLT for all `f ∈ L²(π)`: `asymptoticVarFun` and Proposition 2.13 (`prop_2_9_clt_functional`).
- [`KnownKernel/CLTAndSummability.lean`](Papers/arxiv_2610_04069/KnownKernel/CLTAndSummability.lean) — Proposition 2.4 (`prop_2_3_clt_pointwise`), Lemma 2.5 (`lem_2_1_summability`), and stationary asymptotic MSE formula `asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme`.
- [`KnownKernel/OneStepAMSE.lean`](Papers/arxiv_2610_04069/KnownKernel/OneStepAMSE.lean) — Theorem 2.6, Part 1 (`thm_2_1_one_step_amse`, `asymptoticMSE_one_le_zero`): general one-step AMSE reduction `V₁ ≤ V₀` via Green functions and commute-time bounds.
- [`KnownKernel/ReversibleAMSE.lean`](Papers/arxiv_2610_04069/KnownKernel/ReversibleAMSE.lean) — Theorem 2.6, Part 2 (`thm_2_1_reversible_amse`, `asymptoticMSE_succ_le_of_isReversible`, `eq_totalvariance_from_clt`): monotone AMSE reduction `V_{k+1} ≤ V_k` for reversible chains via `L²(π)` C⋆-operator positivity.
- [`KnownKernel/NonReversibleCounterexample.lean`](Papers/arxiv_2610_04069/KnownKernel/NonReversibleCounterexample.lean) — Theorem 2.6, Part 3 (`thm_2_1_nonreversible_counterexample`): 3-state non-reversible chain `counterKernel` where asymptotic variance strictly increases from `k = 1` (`549/27440`) to `k = 2` (`13851/686000`).
- [`KnownKernel/NonstationaryBias.lean`](Papers/arxiv_2610_04069/KnownKernel/NonstationaryBias.lean) — Non-stationary bias identities, Proposition 2.7 (`prop_2_4_bias_decreasing`) and reversible 3-state counterexample (`prop_2_4_reversible_bias_increase_counterexample`), Remark 2.11 uniform bias bound (`rem_2_2_uniform_bias_bound`), and Proposition 2.9 (`prop_2_6_bias_negligible`).
- [`KnownKernel/NonstationaryVariance.lean`](Papers/arxiv_2610_04069/KnownKernel/NonstationaryVariance.lean) — Proposition 2.8 (`prop_2_5_variance_nonstationary_iid`), Remark 2.11 uniform variance bound (`rem_2_2_uniform_variance_bound`), Proposition 2.10 (`prop_2_7_variance_nonstationary_markov`), and non-stationary `asymptoticMSE_lookAheadEst_eq_of_nonstationary_markov`.
- [`KnownKernel/Aggregation.lean`](Papers/arxiv_2610_04069/KnownKernel/Aggregation.lean) — `aggregatedLookAheadEst`, `aggCovMatrix`, Proposition 2.14 (`prop_2_10_optimal_weights`), Lemma A.2 (`lem_a_2_span_empirical`), Proposition 2.15 (`prop_2_11_invertibility_sigma`), and Propositions 2.16–2.17 (`prop_2_12_covariance_iid`, `prop_2_13_covariance_markov`).

### Random Surfer Models (`RandomSurfer/`)
- [`RandomSurfer/GraphWalk.lean`](Papers/arxiv_2610_04069/RandomSurfer/GraphWalk.lean) — Unweighted (`randomSurferKernel`, `randomSurferPi`) and weighted (`weightedSurferKernel`, `weightedSurferPi`) reversible graph walks, irreducibility, equivalence of aperiodicity and non-bipartiteness, spectral gap contraction (`l2Inner_pow_mulVec_le_randomSurfer`), and non-doubly-stochastic witness (`pawGraph`).

### Parametric-Kernel Theory (`ParametricKernel/`)
- [`ParametricKernel/Regularity.lean`](Papers/arxiv_2610_04069/ParametricKernel/Regularity.lean) — Residual norm `residualNorm`, Remark 4.1 (`rem_3_1_unbounded_l2_opNorm_of_isUniformlyErgodic`, `constZeroKernel`), `ConditionA`, `ConditionB`, Remark 4.3 (`rem_3_2_regularity_of_convex_bounded_hessian`), and Proposition 4.2 (`prop_3_1_regularity_finite`).
- [`ParametricKernel/Expansion.lean`](Papers/arxiv_2610_04069/ParametricKernel/Expansion.lean) — Sample-split estimator `plugInLookAheadEst` and Theorem 4.4 (`thm_3_1_mse_expansion`, `thm_3_1_mse_expansion_finite`).
- [`ParametricKernel/VarianceDegeneracy.lean`](Papers/arxiv_2610_04069/ParametricKernel/VarianceDegeneracy.lean) — Remark 4.5 (`rem_3_3_tsum_asymptoticVarPt_eq_zero_iff`), variance ratios `ratioLookAhead`/`ratioParam`, optimal split `optimalSplitFraction`, improvement interval endpoints `splitIntervalLower`/`splitIntervalUpper`, and plug-in AMSE asymptotics.
- [`ParametricKernel/DataPartition.lean`](Papers/arxiv_2610_04069/ParametricKernel/DataPartition.lean) — Corollary 4.6 verbatim refutation (`cor_3_1_verbatim_trace_inconsistent`, `cor_3_1_verbatim_assumptions_inconsistent`), repaired theorem (`cor_3_1_data_partition1_repaired`) and witness (`cor_3_1_repaired_nonvacuous_witness`), Corollary 4.7 (`cor_3_2_data_partition2`), Corollary 4.8 (`cor_3_3_amse_ratio`, `cor_3_3_data_partition3`), and Remark 4.9 (`rem_3_4_splitInterval_iff`, `rem_3_4_additional_knowledge_improv`, `rem_3_4_nonproportional_split_amse_top`).

### Lazy Birth-and-Death Application (`BirthDeath/`)
- [`BirthDeath/ModelAndVariance.lean`](Papers/arxiv_2610_04069/BirthDeath/ModelAndVariance.lean) — Lazy birth-and-death chain `bdKernel`, stationary law `bdPi`/`bdPiGeneral`, Proposition 5.1 (`prop_4_1_birth_death_law`), and Lemma 5.2 (`lem_4_1_birth_death_variance_general`, `lem_4_1_birth_death_variance`).
- [`BirthDeath/ParameterEstimator.lean`](Papers/arxiv_2610_04069/BirthDeath/ParameterEstimator.lean) — Interior jump-ratio estimator `bdThetaHat` and Proposition 5.5 (`prop_4_4_birth_death_parameter_exact`, `prop_4_4_birth_death_parameter`).
- [`BirthDeath/MSEAsymptotics.lean`](Papers/arxiv_2610_04069/BirthDeath/MSEAsymptotics.lean) — Propositions 5.3 and 5.4 (`prop_4_2_birth_death_mse_pi0`, `prop_4_3_birth_death_mse_pi1`), sensitivity derivatives, and `ε → 0⁺` boundary limits.
- [`BirthDeath/Symmetry.lean`](Papers/arxiv_2610_04069/BirthDeath/Symmetry.lean) — `Fin.rev` symmetry extending Propositions 5.3–5.5 to `θ > 1/2` (`prop_4_2_birth_death_mse_pi0_gt_half`, `prop_4_3_birth_death_mse_pi1_gt_half`, `prop_4_4_birth_death_parameter_gt_half`), and parametric regularity (`conditionA_bdKernel`, `conditionB_bdKernel`, `gradCovTrace_bdKernel_eq`).
- [`BirthDeath/MomentBounds.lean`](Papers/arxiv_2610_04069/BirthDeath/MomentBounds.lean) — Martingale-difference `L²`/`L⁴` bounds, Poisson concentration bounds for `bdJumpCount`, third-moment `O(r^{-3/2})` bound (`bdThetaHat_L3_isBigO`), and covariance rate (`bdThetaHat_cov_sub_isLittleO`).
- [`BirthDeath/ThresholdAndLimits.lean`](Papers/arxiv_2610_04069/BirthDeath/ThresholdAndLimits.lean) — Critical threshold `bdThresholdTheta ∈ (289/1000, 290/1000)` via `bdCubicPoly`, iterated `ε → 0⁺` then `L → ∞` limits, positivity bounds, and convergence of `optimalSplitFraction`.
- [`BirthDeath/Comparison.lean`](Papers/arxiv_2610_04069/BirthDeath/Comparison.lean) — Universal arbitrary-split characterization (`asymptoticMSE_bdPlugIn_eq`), Proposition 5.6 (`prop_4_5_birth_death_comparison`), and joint non-vacuity witness (`prop_4_5_nonvacuous_witness`).

## Formalization Notes

This section records two mathematical discrepancies identified in the source preprint *Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains* (`arXiv:2610.04069v1`, Romain Azaïs, Benoît Henry, Henri Péchoux, 2026-10-02), together with Lean 4 counterexamples and repaired formalizations under standard Lean axioms. All theoretical results outside these two items—together with the Section 3 random-surfer graph-walk models and Section 5.1 birth-and-death theory—formalize cleanly without mathematical discrepancy under the paper's standing assumptions. Note that internal Lean identifiers retain the draft section-based names (`prop_2_1_*`, `thm_2_1_*`, `cor_3_1_*`, `prop_4_1_*`, etc.) corresponding to the compiled TeX statements (`Proposition 2.2`, `Theorem 2.6`, `Corollary 4.6`, `Proposition 5.1`, etc.).

---

### Proposition 1.1 (`sec-introduction.tex:136-160`): Support vs. Ambient `ℤ` at `θ = 0`

- **Compiled source location (`arXiv:2610.04069v1`)**: `sec-introduction.tex`, Proposition 1.1 (`prop:no-continuity`), lines 136–153 (and proof, lines 154–160).
- **Verbatim claim**: For the Markov transition kernel `P_θ` on state space `𝒳 = ℤ` with `P_θ(±1 | 0) = 1/4`, `P_θ(0 | 0) = 1/2`, and for `x ≠ 0`, `P_θ(x + sgn(x) | x) = 1 - (1 + |θ| x²)⁻¹ = 1 - P_θ(0 | x)`, the first bullet states that at `θ = 0`, *"the chain is irreducible, aperiodic, positive recurrent and uniformly ergodic, and admits a unique invariant distribution."*
- **Mathematical discrepancy**: At `θ = 0`, every state `x ≠ 0` satisfies `P_0(0 | x) = 1`, so after `n ≥ 1` steps from any `y ∈ ℤ`, `(P_0^n)(y, {x}) = 0` for every state `x` with `|x| ≥ 2`. While `P_0` is `δ_0`-irreducible and `π_0`-irreducible on `ℤ` in the general Meyn–Tweedie sense (cited in `sec-introduction.tex:160`), on the ambient countable state space `ℤ`:
  1. `P_0` is **not** irreducible with respect to counting measure, because states `x` with `|x| ≥ 2` cannot be reached from `0`.
  2. `P_0` is **not** globally aperiodic on `ℤ`, because states `x` with `|x| ≥ 2` have an empty positive return-length set and hence period `0 ≠ 1`.
  3. Every state `x` with `|x| ≥ 2` is **transient** (visited only at time `0` when started at `x`), hence not positive recurrent.
  (The proof in the manuscript, lines 154–160, itself observes that the chain is supported on `{-1, 0, 1}`, where irreducibility and aperiodicity hold.)
- **Formal refutation and repaired statements** ([`DiscontinuousErgodicity/ZeroRegime.lean`](Papers/arxiv_2610_04069/DiscontinuousErgodicity/ZeroRegime.lean)):
  - **Ambient `ℤ` counting-measure counterexamples**: `not_isIrreducible_paramEscapeKernel_zero`, `not_isAperiodic_paramEscapeKernel_zero`, `isTransient_paramEscapeKernel_zero_of_abs_ge_two`, `not_isPositiveRecurrent_paramEscapeKernel_zero_of_abs_ge_two`, and the concrete witness `not_isPositiveRecurrent_paramEscapeKernel_zero_two` (`2 : ℤ` is not positive recurrent for `paramEscapeKernel 0`).
  - **Valid global `ℤ` properties**: `isIrreducible_dirac_zero_paramEscapeKernel_zero` (`δ_0`-irreducibility), `isIrreducible_invariant_paramEscapeKernel_zero` (`π_0`-irreducibility), `isDoeblinMinorized_paramEscapeKernel_zero` (`2 P_0(· | x) ≥ δ_0(·)` globally on `ℤ`), `tvDist_pow_comp_paramEscapeKernel_zero_le` and `tendsto_iSup_tvDist_pow_paramEscapeKernel_zero` (uniform geometric total-variation mixing on `ℤ`), and `existsUnique_invariant_paramEscapeKernel_zero` (uniqueness of `paramEscapeInvariant₀ = (1/6) δ_{-1} + (2/3) δ_0 + (1/6) δ_1`).
  - **Restricted support `{-1, 0, 1}`**: `paramEscapeSupportKernel` restricts `paramEscapeKernel 0` to `ParamEscapeSupport = {x : ℤ // x ∈ {-1, 0, 1}}`, where `isIrreducible_paramEscapeSupportKernel`, `isAperiodic_paramEscapeSupportKernel`, `isPositiveRecurrent_paramEscapeSupportKernel`, `isDoeblinMinorized_paramEscapeSupportKernel`, and `existsUnique_invariant_paramEscapeSupportKernel` all hold.

---

### Corollary 4.6 (`sec-theory-parametric-kernel.tex:183-219`): Moment and Rate Hypotheses

- **Compiled source location (`arXiv:2610.04069v1`)**: `sec-theory-parametric-kernel.tex`, lines 183–198 (Subsection 4.3, "Reduction of the asymptotic mean squared error") and Corollary 4.6 (`cor:data-partition1`), lines 212–219; `appendix2.tex`, lines 204–245 (Proof of Corollary 4.6).
- **Verbatim claim**: Corollary 4.6 assumes the standing hypotheses introduced on lines 183–198—namely:
  1. `E[‖Δ_m‖³] = O(m^{-3/2})` (`Δ_m = θ̂_m - θ*`),
  2. `E[Δ_m Δ_mᵀ] ~ g(m) Σ` with `Σ` positive semidefinite and `Tr(Gᵀ Σ G) ≠ 0` (`G = ∇(π P_{θ*}^k)`),
  together with the slow-rate hypothesis `m⁻¹ = o(g(m))`, and concludes that `AsymptoticMSE(Π̂_{n-m}^k(θ̂_m)) = +∞`.
- **Mathematical discrepancy**: By Jensen's / Hölder's inequality for `p = 3/2` on a probability space, `(E[‖Δ_m‖²])^{3/2} ≤ E[‖Δ_m‖³]`. Consequently, `E[‖Δ_m‖³] = O(m^{-3/2})` implies `E[‖Δ_m‖²] = O(m⁻¹)`, and therefore `|Tr(Gᵀ E[Δ_m Δ_mᵀ] G)| ≤ C · E[‖Δ_m‖²] = O(m⁻¹)`. Under the non-vanishing trace asymptotic `Tr(Gᵀ E[Δ_m Δ_mᵀ] G) ~ g(m) Tr(Gᵀ Σ G)` with `Tr(Gᵀ Σ G) ≠ 0`, this forces `g(m) = O(m⁻¹)`, directly contradicting `m⁻¹ = o(g(m))`. Thus no estimator sequence `θ̂_m` satisfies the verbatim hypotheses of Corollary 4.6.
- **Formal refutation, repair, and non-vacuity witness** ([`ParametricKernel/DataPartition.lean`](Papers/arxiv_2610_04069/ParametricKernel/DataPartition.lean)):
  - **Inconsistency proofs**: `cor_3_1_verbatim_trace_inconsistent` and `cor_3_1_verbatim_assumptions_inconsistent` derive `False` directly from `E[‖Δ_m‖³] = O(m^{-3/2})`, the trace or entrywise covariance equivalence with `Tr(Gᵀ Σ G) ≠ 0`, and `m⁻¹ = o(g(m))`.
  - **Repaired statement**: `cor_3_1_data_partition1_repaired` replaces the overly strong `O(m^{-3/2})` third-moment condition by the natural slow-rate condition `E[‖Δ_m‖³] = o(g(m))` with `g(m) → 0` (leaving `m⁻¹ = o(g(m))` and the covariance asymptotic intact) and proves `asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q = ⊤` while `asymptoticMSE (lookAheadEst (P θ_star) X 0) π Q < ⊤`.
  - **Joint non-vacuity witness**: `cor_3_1_repaired_nonvacuous_witness` inhabits every hypothesis of `cor_3_1_data_partition1_repaired` on a concrete 2-state parametric Markov chain (`𝒳 = Bool`, `d = 1`, `k = 1`, `g(m) = (m + 1)^{-1/2}`, `m n = n / 2`).
