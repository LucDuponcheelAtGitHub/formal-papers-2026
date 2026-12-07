# Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
all 8 sections of Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates
and Symmetric Potential Distributions*, `arXiv:2609.25380v1` (staged source
`MillsBirthDeath_Symmetric.tex`,
dated 2026-09-21).

## Source & Attribution

- **Title**: *Stein Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions*
- **Author(s)**: Peter Eichelsbacher (Ruhr University Bochum)
- **Copyright**: Copyright © 2026 Peter Eichelsbacher (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2609.25380> (`arXiv:2609.25380v1`, `math.PR`, 2026-09-21; versioned URL: <https://arxiv.org/abs/2609.25380v1>)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties (CC BY 4.0 Section 5)**: The original work is provided "as-is" and "as-available", without representations or warranties of any kind, express, implied, statutory, or otherwise (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation & Non-Endorsement Notice**: This directory (`Papers/arxiv-2609.25380/`) and barrel (`Papers/arxiv-2609.25380.lean`) constitute an AI-generated Lean 4 adaptation translating and machine-checking the mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and counterexamples of `arXiv:2609.25380v1`. Modifications were made to express statements on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers; no endorsement by or affiliation with the original author is implied.

## Shared Foundations & Canonical Carriers

Paper-independent discrete birth–death and continuous symmetric-potential Stein-method carriers and
classical prerequisites live in two `PaperLib` leaf modules:

- [`PaperLib/Probability/SteinMethod/BirthDeath/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/SteinMethod/BirthDeath/Basic.lean): unit-death birth–death Stein operator `ProbabilityTheory.birthDeathSteinOp`, detailed-balance class `ProbabilityTheory.IsBirthDeathDetailedBalance`, discrete lower/upper Mills ratios, exact indicator Stein solutions `ProbabilityTheory.birthDeathSteinSetSol`, pointwise envelope `ProbabilityTheory.birthDeathEnvelope`, global factor `ProbabilityTheory.birthDeathSteinFactor`, and the Brown–Xia (2001) first-increment characterization.
- [`PaperLib/Probability/SteinMethod/SymmetricPotential/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/SteinMethod/SymmetricPotential/Basic.lean): symmetric potential densities `ProbabilityTheory.symmetricPotentialPDF`, cumulative distribution functions `ProbabilityTheory.symmetricPotentialCDF`, Stein operator `ProbabilityTheory.symmetricPotentialSteinOp`, indicator solutions `ProbabilityTheory.symmetricPotentialIndSol`, continuous Mills ratios, Kolmogorov envelope `ProbabilityTheory.symmetricPotentialEnvelope`, Kolmogorov factor `ProbabilityTheory.symmetricPotentialKolmogorovFactor`, and general `C¹` even-potential indicator ODE calculus.

All probability target specializations are stated on canonical upstream carriers:
`ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.binomial`, `ProbabilityTheory.gaussianReal`,
`TauCeti.Probability.negativeBinomialMeasure`, `TauCeti.regularizedIncompleteBeta`,
`TauCeti.Probability.generalizedNormalMeasure`, `TauCeti.lowerIncompleteGamma`, and
`TauCeti.regularizedGamma`.

## Module Map (`namespace Papers.arxiv_2609_25380`)

| Module | Sections Covered | Summary |
|---|---|---|
| [`AffineBirthRates.lean`](Papers/arxiv_2609_25380/AffineBirthRates.lean) | Sec. 3, Sec. 4 (`lem:kappa-rho`) | Theorem 3.1 (`thm:affine-max`: coarse & refined affine birth-rate envelope bounds), envelope decay & maximizer attainment for `0 ≤ ρ < 1`, and Lemma 4.1 (`affineNonnegCorrection` `κ(ρ)`, `ρ < κ(ρ)`, and `0.23333 < κ(0) < 0.23334`). |
| [`DiscreteAffine.lean`](Papers/arxiv_2609_25380/DiscreteAffine.lean) | Sec. 1 (Poisson), Sec. 2, Sec. 3 (`rem:poisson-coarse`), Sec. 4.1 | Discrete Mills recurrences, Brown–Xia Proposition 2.1 & condition (C4), Corollary 4.2 (Poisson lattice & `c_*` bounds), Barbour–Holst–Janson comparison, and Poisson increment supremum. |
| [`NegativeBinomialFactor.lean`](Papers/arxiv_2609_25380/NegativeBinomialFactor.lean) | Sec. 2 (`rem:three-increments`), Sec. 4.2 | `NB(r, p)` detailed balance and Stein equation, Lemma 4.4 (`C_0^{NB} ≤ 1` via beta interior-minimum calculus, `C_0^{NB}(1, p) = 1`), Corollary 4.5, Cloez–Delplancke comparison (`eq:CD`), and Brown–Xia increment supremum. |
| [`BinomialStructure.lean`](Papers/arxiv_2609_25380/BinomialStructure.lean) | Sec. 5 (`lem:bin-boundary`, `lem:bin-one`) | Standard binomial Stein operator & scaling, Lemma 5.1 (reflection symmetry & interior maximizer for `n ≥ 2`), and Lemma 5.2 (`C_0^{Bin}(n, p) ≤ 1`, equality at `n = 1`). |
| [`BinomialFactor.lean`](Papers/arxiv_2609_25380/BinomialFactor.lean) | Sec. 2 (`rem:three-increments`), Sec. 5 (`cor:binomial`) | Corollary 5.3 (coarse & refined binomial Stein factors), Röllin comparison (`eq:Rollin`), odd-`n` symmetric correction vanishing, and Ehm's binomial increment bounds. |
| [`ContinuousMills.lean`](Papers/arxiv_2609_25380/ContinuousMills.lean) | Sec. 6.1 | Structural potential classes `(V1)`–`(V3)` and `(OC)`, crossing function `K(x)`, `C¹` first-order sharpness engine, automatic score-density decay `V' p → 0`, and Proposition 6.2 (`prop:cont-mills`: continuous Mills-ratio hierarchy). |
| [`ContinuousFactors.lean`](Papers/arxiv_2609_25380/ContinuousFactors.lean) | Sec. 1 (Gaussian), Sec. 6.2 | Gaussian `(V1)`–`(V3)`/`(OC)` instances & Stein factors (`√(2π)/4`, `1`), Theorem 6.4 (`thm:continuous-main`: basic bounds, variational `B_V` & unique `a_V`, sharp first-order factors `1`, one-crossing factor `1/(4p(0))`), and integral crossing equivalence (`eq:exact-sharp-condition`). |
| [`SymmetricPotentials.lean`](Papers/arxiv_2609_25380/SymmetricPotentials.lean) | Sec. 7 | Example 7.1 (`ex:V3-fail`: sextic potential separating strict convexity from `(V3)`) and Example 7.2 (`ex:OC-fail`: `log cosh` separating `(V1)`–`(V3)` from origin optimality and `(OC)`). |
| [`SubbotinBase.lean`](Papers/arxiv_2609_25380/SubbotinBase.lean) | Sec. 8 (`β ≥ 2`, even powers) | Scaled Subbotin potential `lam * |x|^β`, identification with `generalizedNormalMeasure`, smooth regime `β ≥ 2`, Rapin–Swan normalization (`rem:power-exponential`), even-power targets, Corollary 8.1 (quartic), and critical Curie–Weiss (`x^4 / 12`). |
| [`SubbotinBelowTwo.lean`](Papers/arxiv_2609_25380/SubbotinBelowTwo.lean) | Sec. 8 (`prop:subbotin-below-two`, Kolmogorov) | Unique critical root `u_β > 0` (`1 < β < 2`), two-point global envelope maximizers `± x_{β, lam}`, closed-form Kolmogorov factor `C_K(β, lam)`, and strict inequality `C_K(β, lam) > 1 / (4 p_{β, lam}(0))`. |
| [`SubbotinFirstOrder.lean`](Papers/arxiv_2609_25380/SubbotinFirstOrder.lean) | Sec. 8 (`prop:subbotin-below-two`, 1st order) | Pointwise indicator envelope identities (`sup_x |f_z(x)| = H_{β, lam}(z)` and `sup_z |f_z(x)| = H_{β, lam}(x)`) and sharp unit first-order derivative/drift Stein factors for `1 < β` (including `1 < β < 2`). |
| [`SubbotinTargets.lean`](Papers/arxiv_2609_25380/SubbotinTargets.lean) | Sec. 8 (`rem:subbotin-thresholds`) | Endpoint threshold transitions: Laplace tail supremum `1 / lam` at `β = 1`, Gaussian limit `u_β → 0` and `C_K(β, lam) → √π / (4 √lam)` as `β ↑ 2`, and Laplace limit `u_β → ∞` and `C_K(β, lam) → 1 / lam` as `β ↓ 1`. |

## Theorem Correspondence

| Source Item | Lean Declaration(s) (`Papers.arxiv_2609_25380.*`) | Module |
|---|---|---|
| Intro Gaussian benchmark (`eq:intro-normal-stein`, `eq:intro-normal-factors`) | `gaussian_half_sq_cdf_eq`, `gaussian_half_sq_indicator_stein_ode`, `gaussian_half_sq_stein_factors` | `ContinuousFactors.lean` |
| Intro Poisson benchmark (`eq:intro-poisson-stein`, `eq:intro-poisson-factors`) | `poisson_steinEq`, `poisson_coarse_lt_barbour`, `poisson_increment_bound_le_min` | `DiscreteAffine.lean` |
| Discrete recurrences & envelope (`eq:general-rec`–`eq:C0-general`) | `lowerMills_recurrence`, `upperMills_recurrence`, `indicator_steinSol_mills_decomposition`, `pointwise_envelope_identity`, `global_steinFactor_eq_iSup_unit` | `DiscreteAffine.lean` |
| Proposition 2.1 (`prop:BX-mills`) & Remark 2.2 (`rem:BX`, `eq:C4`) | `brownXia_mills_proposition`, `brownXia_condition_C4` | `DiscreteAffine.lean` |
| Remark 2.4 (`rem:three-increments`) | `poisson_increment_eq_and_le`, `poisson_increment_sup_eq`, `nb_increment_eq_and_le`, `nb_increment_sup_eq`, `binomial_increment_eq`, `binomial_increment_sup_le` | `DiscreteAffine.lean`, `NegativeBinomialFactor.lean`, `BinomialFactor.lean` |
| Theorem 3.1 (`thm:affine-max`) & Remark 3.2 (`rem:poisson-coarse`) | `affine_solution_factor_bound`, `poissonSteinFactor_le_coarse` | `AffineBirthRates.lean`, `DiscreteAffine.lean` |
| Lemma 4.1 (`lem:kappa-rho`) | `affine_nonneg_correction_lemma`, `affine_nonneg_correction_zero_enclosure` | `AffineBirthRates.lean` |
| Corollary 4.2 (`cor:poisson-factor`, `eq:kappa-P`, `eq:cstar`) | `poissonEnvelope_le_one`, `poissonSteinFactor_le_one`, `poissonSteinFactor_le_lattice`, `exists_eq_poissonLatticeCorrection`, `poissonSteinFactor_le_min` | `DiscreteAffine.lean` |
| Lemma 4.4 (`lem:NB-one`) | `nb_tail_product_le`, `nbSteinFactor_le_one`, `nbSteinFactor_one_eq` | `NegativeBinomialFactor.lean` |
| Corollary 4.5 (`cor:NB-factor`) & Remark 4.6 (`eq:CD`) | `nbSteinFactor_le_refined`, `nbSteinFactor_le_simple`, `nb_factor_le_cloezDelplancke` | `NegativeBinomialFactor.lean` |
| Lemma 5.1 (`lem:bin-boundary`) | `binomialEnvelope_symm`, `exists_interior_max_binomialEnvelope` | `BinomialStructure.lean` |
| Lemma 5.2 (`lem:bin-one`) | `binomial_tail_product_le`, `binomialSteinFactor_le_one`, `binomialSteinFactor_one_eq` | `BinomialStructure.lean` |
| Corollary 5.3 (`cor:binomial`) & Remarks (`eq:Rollin`, odd `n`) | `binomialSteinFactor_le_coarse`, `binomialSteinFactor_le_refined`, `binomial_coarse_le_rollin`, `binomialRefinedCorrection_half_of_odd` | `BinomialFactor.lean` |
| Proposition 6.2 (`prop:cont-mills`) & Remark 6.1/6.3 (`eq:cont-mills-identity`) | `continuous_mills_hierarchy`, `continuous_drift_mul_pdf_tendsto_zero`, `continuous_mills_derivative_identity` | `ContinuousMills.lean` |
| Theorem 6.4 (`thm:continuous-main`) & Remark 6.6/6.7 (`eq:aV`, `eq:exact-sharp-condition`) | `continuous_stein_factors_basic`, `continuous_stein_factors_sharp_first_order`, `continuous_stein_factor_one_crossing`, `continuous_indicator_stein_factors`, `continuous_stein_factor_integral_crossing_iff` | `ContinuousFactors.lean` |
| Example 7.1 (`ex:V3-fail`) | `isConvexUnimodalPotential_sexticCounterexample`, `sexticCounterexample_second_deriv_pos`, `not_isReciprocalDriftConvexPotential_sexticCounterexample` | `SymmetricPotentials.lean` |
| Example 7.2 (`ex:OC-fail`) | `isReciprocalDriftConvexPotential_logCosh`, `inv_four_mul_pdf_zero_lt_kolmogorovFactor_logCosh`, `not_hasOneCrossingPotential_logCosh` | `SymmetricPotentials.lean` |
| Even-power, Corollary 8.1 (`cor:quartic`), Curie–Weiss (`rem:CW`), & `β ≥ 2` (`rem:power-exponential`) | `subbotin_kolmogorovFactor_of_two_le`, `subbotin_firstOrder_sharp_of_two_le`, `subbotin_classical_factors_of_two_le`, `evenPower_kolmogorovFactor`, `quartic_kolmogorovFactor`, `curieWeiss_kolmogorovFactor` | `SubbotinBase.lean` |
| Proposition 8.5 (`prop:subbotin-below-two`) | `subbotin_existsUnique_critical`, `subbotin_below_two_maximizers`, `subbotin_below_two_kolmogorovFactor`, `subbotin_below_two_kolmogorovFactor_alt`, `inv_four_mul_pdf_zero_lt_subbotin_kolmogorovFactor`, `subbotin_below_two_iSup_indSol`, `subbotin_below_two_iSup_z_indSol`, `subbotin_below_two_firstOrder_sharp` | `SubbotinBelowTwo.lean`, `SubbotinFirstOrder.lean` |
| Remark 8.6 (`rem:subbotin-thresholds`) | `laplace_kolmogorovFactor`, `tendsto_subbotinCriticalParam_nhdsLT_two`, `tendsto_subbotin_kolmogorovFactor_nhdsLT_two`, `tendsto_subbotinCriticalParam_nhdsGT_one`, `tendsto_subbotin_kolmogorovFactor_nhdsGT_one` | `SubbotinTargets.lean` |

## Formalization Notes

None.
