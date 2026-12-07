# Dual Boundary Condition Inference (`arXiv:2609.27120v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Luis Razo and Eliahu Cohen, *Dual
Boundary Condition Inference: A Two-Boundary Product Rule and Its Implications* (`arXiv:2609.27120v1`,
<https://arxiv.org/abs/2609.27120>), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom or external axioms.

## Source & Attribution

- **Title**: *Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its Implications*
- **Authors**: Luis Razo and Eliahu Cohen
- **Copyright**: Copyright © 2026 Luis Razo and Eliahu Cohen (retained under Creative Commons
  Attribution 4.0 International; no explicit copyright notice was supplied in
  `main.tex`).
- **Source**: [`https://arxiv.org/abs/2609.27120`](https://arxiv.org/abs/2609.27120)
  (`arXiv:2609.27120v1`, categories `quant-ph`, `math.ST`, `stat.TH`, submitted 2026-09-22,
  updated 2026-09-24; compiled LaTeX source in `main.tex`, matching
  `latest_version = v1`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided "as is"
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2609_27120/*.lean`)
  and its accompanying documentation (`README.md`, `## Formalization Notes`) are an AI-generated
  formalization adapted from the source preprint by translating and formalizing its mathematical
  definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) using only the standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Modules**: `Papers/arxiv_2609_27120/` (`Operator.lean`, `QuantumABL.lean`, `MaxEntFamily.lean`,
  `SymmetricKL.lean`, `ExponentSelection.lean`, `Iteration.lean`, `Reducibility.lean`,
  `EffectiveBoundaryBorel.lean`, `InformationalReading.lean`).
- **Scope notes**:
  - Formalizes every mathematical definition, theorem, proposition, lemma, formal remark, and
    Appendix A proof across Sections 2–9 of `main.tex`
    (`arXiv:2609.27120v1`).
  - Expository prose in Section 1 (Introduction), Section 10 (Conclusion), and philosophical or
    literature-survey remarks (such as weak measurement and TSVF interpretive framing, Feynman's
    formulation equivalence, and Bertschinger et al. unique-information comparison) is commentary
    rather than formal theorem statements.
  - Routine domain hypotheses left tacit in the preprint — such as strict positivity of boundary
    weights where logarithms, Kullback–Leibler divergences, or exponential-family parameterizations
    are used, nonzero normalizing sums ($Z > 0$), and finite nonempty outcome spaces — are made
    explicit in the Lean theorem signatures. See `## Formalization Notes` for details.

## Mathematical Overview

1. **The DBCI operator and single-boundary limits (`Operator.lean`)**:
   - Defines weight normalization $\mathcal{C}[w]$ (`normalizeWeight`), uniform weights
     `uniformWeight` (bridged to `PMF.uniformFintype`), the DBCI operator
     $p_{\mathrm{DBCI}}(x) = p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x) / Z$ (`dbciOperator`),
     the equal-exponent exponential family $W^*_\lambda[f,b]$ (`expFamilyWeight`), and Bayesian
     updating $U_L p$ (`bayesianUpdate`).
   - Proves support-overlap well-definedness ($Z > 0 \iff \mathrm{supp}(p_{\mathrm{fwd}}) \cap
     \mathrm{supp}(p_{\mathrm{bwd}}) \neq \emptyset$), positive-scalar rescaling invariance,
     neutral uniform-boundary behavior, prior-correction vs. double-counting in joint models,
     Bayes' rule recovery, and the Boltzmann total-energy identity
     $E(x) = -\log p_{\mathrm{fwd}}(x) - \log p_{\mathrm{bwd}}(x)$.
2. **Quantum rank-one ABL reduction and degenerate counterexamples (`QuantumABL.lean`)**:
   - Defines rank-one basis projectors `rankOneProjector` and `rankOneMeasurement`
     (`QuantumInformation.IsProjectiveMeasurement`), basis Born weights `bornProbBasis` (bridged to
     `QuantumInformation.bornProb` and `bornFinsupp`), pure-state `ablPureProb`, polar-form
     `phaseState`, and general density-operator/positive-effect Lüders `ablLudersProb`.
   - Proves exact phase cancellation and rank-one ABL reduction to `dbciOperator` in both the pure
     and Lüders settings, Section 9 Born limits (`E = cI`, summing over a final basis, and constant
     backward weights) and ABL–Bayes equivalence, coherent rank-2 failure on $\mathbb{C}^3$,
     diagonal non-factorization on the rank-2 two-qubit stabilizer `syndromeMeasurement`, and the
     equal-rank scalar-effect exception.
3. **Maximum-entropy family (`MaxEntFamily.lean`)**:
   - Defines the log-overlap statistic $g(x) = \log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x)$
     (`logOverlapStat`), Shannon entropy `shannonEntropyDist` (bridged to
     `InformationTheory.pmfShannonEntropyReal`), partition function `expFamilyPartition`, and
     expected moment `expFamilyMoment`.
   - Proves positivity of the variance derivative $m'(\lambda) = \mathrm{Var}_{W^*_\lambda}(g)$,
     strict monotonicity and bijection of $\lambda \mapsto m(\lambda)$ onto
     $\mathrm{int}\,\mathrm{conv}(g(X))$, global KL-duality uniqueness on the full simplex
     (interior regime), convergence to uniform distributions on $L_{\max}$ and $L_{\min}$ as
     $\lambda \to \pm\infty$ (extremal regimes), the degenerate constant-$g$ regime, recovery of
     `dbciOperator` at $\lambda = 1$, and strict odds-ratio amplification.
4. **Symmetric KL selection and ordering invariance (`SymmetricKL.lean`)**:
   - Defines $D_{\mathrm{sym}}(p')$ (`symKLObjective`, bridged to `InformationTheory.klDiv`) and
     the normalized geometric mean `geoMeanDist` ($W^*_{1/2}$).
   - Proves unique global minimization of $D_{\mathrm{sym}}$ at `geoMeanDist`, identical outcome
     orderings and $\arg\max$ sets across all $\lambda > 0$, exact coincidence of `geoMeanDist` and
     `dbciOperator` iff $p_{\mathrm{fwd}}\,p_{\mathrm{bwd}}$ is constant, and a `Fin 2` separation
     witness.
5. **Exponent selection, aggregation, and centred log-ratio geometry (`ExponentSelection.lean`)**:
   - Proves the four equivalences characterizing $\lambda = 1/2$ (unanimity preservation and
     external Bayesianity) versus $\lambda = 1$ (neutral backward boundary and individualwise
     Bayesianity), accidental satisfaction on uniform/constant inputs, failure of external
     Bayesianity for `dbciOperator`, reversal of subset mass order under aggregation between
     $\lambda = 1$ and $\lambda = 1/2$, and centred log-ratio ($\mathrm{clr}$) additivity and
     midpoint identities.
6. **Iterated DBCI and equal-energy fixed points (`Iteration.lean`)**:
   - Defines `iterDBCI`, establishes the closed form $T^k[p_{\mathrm{fwd}}]$ and annealing
     form $p_{\mathrm{fwd}}(x) e^{-(k\beta) E(x)} / Z_k$, characterizes fixed points as
     constancy of $p_{\mathrm{bwd}}$ on $\mathrm{supp}(p)$, and proves convergence of
     $T^k[p_{\mathrm{fwd}}]$ to the equal-energy fixed point `iterLimitDist` supported on
     `minEnergySupport`, preserving forward mass ratios within that manifold.
7. **Two-Boundary Reducibility Criterion and informational reading (`Reducibility.lean`,
   `EffectiveBoundaryBorel.lean`, & `InformationalReading.lean`)**:
   - Defines support proportionality `SupportProportional`, the effective backward boundary quotient
     `EffectiveBoundary p`, `TotalEffectiveBoundary X`, stratified Bayes-space perturbation
     (`mulEffective`, `unitEffective`, `invEffective`), and `IsForwardDetermined`.
   - Proves the five-way Two-Boundary Reducibility Criterion (`reducibility_criterion_tfae`) and
     raw-weight form (`dbci_determined_of_raw_iff`), raw-vs.-effective separation ($b$ vs. $7b$),
     forward-derived/model-fixed/injective cases, summary recomputation vs. grouping, rule-class
     closure and non-linearity counterexample, time-indexed histories, and deterministic vs.
     post-selected quantum ABL separation.
   - Endows `TotalEffectiveBoundary X` with its standard Borel σ-algebra (`StandardBorelSpace`
     for finite `X`) via the unit-sphere $L^2$ representative `totalEffectiveEmbed`
     (`EffectiveBoundaryBorel.lean`).
   - Formalizes the Remark 25/26/28 informational reading on general probability spaces using
     regular conditional distributions (`InformationTheory.condMutualInfoRV`):
     $I(Y; D \mid P) = I(Y; \bar{B} \mid P)$ (`condMutualInfoRV_dbci_eq_effective`), universal
     vanishing under forward determination on standard Borel spaces and injective `P`
     (`condMutualInfoRV_eq_zero_of_isForwardDetermined`, `condMutualInfoRV_eq_zero_of_injective`),
     general-space almost-sure converse (`ae_determined_of_condMutualInfoRV_self_eq_zero`,
     `ae_determined_of_forall_condMutualInfoRV_eq_zero`), countable full-support equivalence
     (`isForwardDetermined_iff_forall_condMutualInfoRV_eq_zero`), atomless continuous positive-CMI
     witness on $\mathbb{R} \times \mathrm{Bool}$ (`exists_atomless_pos_condMutualInfoRV`),
     the discrete-conditioning fiber-sum specialization `condMutualInfoENN` (bridged to
     `condMutualInfoRV` via `condMutualInfoENN_eq_condMutualInfoRV`), and PID XOR pure-synergy and
     separation witnesses.

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §2 (The DBCI operator) | `Operator.lean` | `normalizeWeight`, `uniformWeight`, `dbciOperator`, `isProbDist_dbciOperator`, `sum_mul_pos_iff_nonempty_inter_support`, `dbciOperator_smul_left`, `dbciOperator_uniform_right`, `posterior_condIndep_eq_dbciOperator`, `posterior_prior_corrected_eq`, `exists_posterior_double_count_ne` |
| §3 (Quantum selection, rank-one ABL reduction, degenerate & stabilizer remarks) | `QuantumABL.lean` | `rankOneProjector`, `rankOneMeasurement`, `bornProbBasis`, `ablPureProb`, `phaseState`, `ablPureProb_rankOneMeasurement`, `ablPureProb_phaseState`, `ablLudersProb`, `trace_mul_rankOneProjector_mul_rankOneProjector`, `ablLudersProb_rankOneMeasurement`, `exists_degenerate_coherent_ablPureProb_ne_dbciOperator`, `syndromeMeasurement`, `exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator`, `ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect` |
| §4 & App. A (Maximum-entropy family) | `MaxEntFamily.lean` | `logOverlapStat`, `shannonEntropyDist`, `expFamilyPartition`, `expFamilyMoment`, `hasDerivAt_expFamilyMoment`, `bijOn_expFamilyMoment`, `maxEnt_interior_unique`, `maxEnt_extreme_max`, `maxEnt_extreme_min`, `maxEnt_constant_degenerate`, `maxEnt_one_eq_dbciOperator`, `expFamilyWeight_div_lt_div_of_lt` |
| §5 & App. A (Symmetric-KL selection) | `SymmetricKL.lean` | `symKLObjective`, `symKLObjective_eq_half_klDiv`, `geoMeanDist`, `existsUnique_symKLObjective_minimizer`, `argmaxSet`, `argmaxSet_expFamilyWeight_eq`, `argmaxSet_dbciOperator_eq_geoMeanDist`, `geoMeanDist_eq_dbciOperator_iff`, `exists_geoMeanDist_ne_dbciOperator` |
| §6 (Exponent selection & geometry) | `ExponentSelection.lean` | `unanimity_preservation_iff`, `neutral_boundary_iff`, `external_bayesian_iff`, `individualwise_bayesian_iff`, `unanimity_uniformWeight`, `dbciOperator_fails_external_bayesian`, `aggregation_breaks_invariance`, `clr`, `clr_expFamilyWeight`, `clr_dbciOperator`, `clr_geoMean` |
| §7 & App. A (Iterated DBCI & fixed points) | `Iteration.lean` | `iterDBCI`, `iterDBCI_iterate_eq`, `iterDBCI_iterate_boltzmann`, `iterDBCI_fixed_point_iff`, `iterDBCI_eq_self_of_support_subset_levelSet`, `minSupportEnergy`, `minEnergySupport`, `iterLimitDist`, `tendsto_iterDBCI_iterate`, `iterDBCI_iterLimitDist`, `iterLimitDist_ratio_eq`, `tendsto_iterDBCI_iterate_of_pos` |
| §8 (Reducibility criterion & Def. 22 / Prop. 23) | `Reducibility.lean` | `SupportProportional`, `EffectiveBoundary`, `TotalEffectiveBoundary`, `effectiveBoundary`, `IsForwardDetermined`, `mulEffective`, `invEffective`, `dbci_determined_iff_isForwardDetermined`, `reducibility_criterion_tfae`, `dbci_determined_of_raw_iff`, `exists_isForwardDetermined_raw_not_determined`, `exists_grouped_summary_breaks_reducibility`, `induced_factor_mem_ruleClass`, `exists_linear_rules_not_closed_under_dbci`, `exists_history_const_within_vs_across`, `exists_abl_not_forwardDetermined` |
| §8 (Borel structure on `TotalEffectiveBoundary`) | `EffectiveBoundaryBorel.lean` | `totalEffectiveEmbed`, `instMeasurableSpaceTotalEffectiveBoundary`, `instStandardBorelSpaceTotalEffectiveBoundary`, `measurable_effectiveBoundary`, `aemeasurable_effectiveBoundary`, `measurable_totalDBCI` |
| §8 (Remarks 25, 26, 28: informational reading, PID, separation) | `InformationalReading.lean` | `condMutualInfoRV_dbci_eq_effective`, `condMutualInfoRV_eq_zero_of_isForwardDetermined`, `ae_determined_of_condMutualInfoRV_self_eq_zero`, `isForwardDetermined_iff_forall_condMutualInfoRV_eq_zero`, `condMutualInfoRV_eq_zero_of_injective`, `exists_atomless_pos_condMutualInfoRV`, `fiberCondMeasure`, `condMutualInfoENN`, `condMutualInfoENN_eq_condMutualInfoRV`, `exists_non_forwardDetermined_relevance_separation`, `exists_null_outlier_universal_zero_cmi_not_forwardDetermined`, `exists_xor_synergy_marginal_indep_pos_cmi`, `condMutualInfoRVReal_dbci_eq_effective` |
| §9 (Discussion and scope: Born, Bayes, free-energy limits) | `Operator.lean`, `QuantumABL.lean` | `dbciOperator_uniform_right`, `dbciOperator_bayes_rule`, `totalEnergy`, `neg_log_dbciOperator_eq`, `dbciOperator_eq_boltzmann`, `ablLudersProb_smul_one`, `sum_luders_basis_eq_bornFinsupp`, `ablLudersProb_eq_bayesianUpdate` |

## Formalization Notes

- **Standard Borel structure on `TotalEffectiveBoundary X` (`EffectiveBoundaryBorel.lean`)**:
  `InformationTheory.condMutualInfoRV` requires `StandardBorelSpace` on its target random
  variables. For every finite outcome space `X`, `EffectiveBoundaryBorel.lean` embeds
  `TotalEffectiveBoundary X` measurably into `(X → ℝ) × (X → ℝ)` via the canonical unit-sphere
  $\ell^2$-normalized representative `totalEffectiveEmbed`, proving `StandardBorelSpace` on
  `TotalEffectiveBoundary X` and measurability of `effectiveBoundary`, `totalDBCI`, and the
  joint recovery map `(p, d) ↦ ⟨p, effectiveOfOutput p d⟩` under standard Lean axioms.
- **Regular conditional distributions vs. discrete fiber sums in Remark 25 (`InformationalReading.lean`)**:
  - The primary Remark 25/26/28 theorems (`condMutualInfoRV_dbci_eq_effective`,
    `condMutualInfoRV_eq_zero_of_isForwardDetermined`, `condMutualInfoRV_eq_zero_of_injective`,
    `ae_determined_of_condMutualInfoRV_self_eq_zero`,
    `ae_determined_of_forall_condMutualInfoRV_eq_zero`, and
    `isForwardDetermined_iff_forall_condMutualInfoRV_eq_zero`) use
    `InformationTheory.condMutualInfoRV` defined via regular conditional distributions
    (`ProbabilityTheory.condDistrib`), so they hold on general measurable probability spaces
    `(Ω, law)`, including laws with atomless continuous pushforwards `law.map P`
    (`exists_atomless_pos_condMutualInfoRV`).
  - Forward-direction vanishing (`condMutualInfoRV_eq_zero_of_isForwardDetermined`,
    `condMutualInfoRV_dbci_eq_zero_of_isForwardDetermined`,
    `condMutualInfoRV_eq_zero_of_injective`) carries an explicit `[StandardBorelSpace Ω]`
    hypothesis so that Lusin analytic separation and the Doob–Dynkin factorization theorem apply
    to a forward-determined measurable `effectiveBoundary P B`. By contrast, the general-space
    almost-sure converse `ae_determined_of_condMutualInfoRV_self_eq_zero` (and
    `ae_determined_of_forall_condMutualInfoRV_eq_zero`) holds on arbitrary measurable spaces `Ω`
    without `[Countable Ω]` or `[StandardBorelSpace Ω]`.
  - The earlier fiber-sum definition `condMutualInfoENN` is retained as the discrete-conditioning
    specialization: it coincides identically with `InformationTheory.condMutualInfoRV` whenever
    the conditioning space is countable or `Ω` is countable (`condMutualInfoENN_eq_condMutualInfoRV`
    and `condMutualInfoENN_eq_condMutualInfoRV_of_countable_codomain`), whereas on atomless
    continuous components of `law.map P` every singleton fiber has measure zero so
    `condMutualInfoENN` evaluates to `0` while `condMutualInfoRV` can be strictly positive
    (`exists_atomless_pos_condMutualInfoRV`). Accordingly,
    `ae_determined_of_condMutualInfoENN_self_eq_zero` is explicitly scoped to
    `[Countable Ω] [MeasurableSingletonClass Ω]`.
- **Explicit domain and finiteness guards**: Throughout the formalization, hypotheses left tacit
  in the preprint prose — finite nonempty outcome spaces (`[Fintype X]`, `[Nonempty X]`), strictly
  positive overlap $Z > 0$, strictly positive weights where logarithms/KL divergences/exponential
  families appear, and finite discrete alphabets in the real-valued `condMutualInfoRVReal` bridge —
  are stated explicitly in the theorem signatures.

## Verification

- `lake build`
- `lake exe runLinter --no-build` across all nine `Papers.arxiv_2609_27120.*` modules
- `lake exe module-system` across all nine `Papers.arxiv_2609_27120.*` modules
- `lake exe axioms --module` across all nine `Papers.arxiv_2609_27120.*` modules
- `python3 .lake/packages/PaperLib/scripts/pre_commit.py`

