# Formalization of `arXiv:2603.06489`: *The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications*
- **Author(s)**: Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi
- **Copyright**: Copyright © 2026 Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06489 (`arXiv:2603.06489v1`); DOI: https://doi.org/10.1109/tit.2026.3744572; IEEE Transactions on Information Theory (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, remark, example, and conjecture
from `journal_paper_arxiv.tex` is formalized in Lean 4 inside
`namespace Papers.arxiv_2603_06489` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`, no `axiom` declarations, and no megatheorem axioms.

- Segre's MDS conjecture (referenced in the Section 2 Remark) is passed as the explicit named
  `Prop` hypothesis `InformationTheory.MDSConjecture` in
  `mds_bound_lt_optCoverageDepth_of_mdsConjecture` and
  `mds_bound_lt_optCoverageDepth_of_mdsConjecture_of_ringChar_ne_two`.
- The Section 3 optimality conjecture for projective simplex codes is defined explicitly as the
  `Prop` predicate `Papers.arxiv_2603_06489.simplexOptimalCoverageDepthConjecture` (with
  dimension-wise `simplexOptimalCoverageDepthConjectureFor`), alongside unconditional proofs for
  `k = 1` and `k = 2`.

## Module Map

### Paper Modules (`Papers/arxiv_2603_06489/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2603_06489`](Papers/arxiv_2603_06489/) | Root export umbrella | Public re-export of all 12 paper modules |
| [`Defs`](Papers/arxiv_2603_06489/Defs.lean) | §2 Problems A & B, Prop `independence_from_G_proposition` | `drawMeasure`, `matrixCoverageTime`, `matrixExpectedCoverageDepth`, `expectedCoverageDepth`, `optCoverageDepth`, `matrixExpectedCoverageDepth_eq_of_generatedBy_eq`, `expectedCoverageDepth_eq_of_isMonomialEquivalent` |
| [`InfoSets`](Papers/arxiv_2603_06489/InfoSets.lean) | §4 Def of information sets and $\alpha(\mathcal{C}, s)$ | `IsSpanningInfoSet`, `alpha`, `alpha_eq_choose_of_isMDS`, `alpha_eq_choose_iff_isMDS` |
| [`Basic`](Papers/arxiv_2603_06489/Basic.lean) | §4 Prop `E_k[C]_general_formula` | `lintegral_matrixCoverageTime_ne_top`, `sum_Icc_choose_div_choose`, `expectedCoverageDepth_eq_harmonic_sub_sum_alpha` |
| [`MDSBound`](Papers/arxiv_2603_06489/MDSBound.lean) | §2 `thm_MDS_bound`, §2 Remark, §4 MDS Example | `sum_range_card_div_sub_eq_harmonic`, `expectedCoverageDepth_eq_of_isMDS`, `expectedCoverageDepth_mds_lower_bound`, `expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS`, `optCoverageDepth_eq_mds_bound_of_le_card_add_one`, `mds_bound_lt_optCoverageDepth_of_mdsConjecture` |
| [`Duality`](Papers/arxiv_2603_06489/Duality.lean) | §4 `beta_definition`, `duality_lemma`, `exp_in_terms_of_beta`, §5 `E[C]_general_enhanced` | `beta`, `beta_eq_beta_euclideanDual`, `alpha_eq_beta_euclideanDual`, `expectedCoverageDepth_eq_harmonic_sub_sum_beta_euclideanDual`, `expectedCoverageDepth_eq_harmonic_sub_sum_alpha_sub_hammingMinDist` |
| [`Simplex`](Papers/arxiv_2603_06489/Simplex.lean) | §3 `thm_E_k_simplex` | `simplexGeneratorMatrix`, `expectedCoverageDepth_simplexCode`, `expectedCoverageDepth_simplexCode_fin_one` |
| [`SimplexOptimality`](Papers/arxiv_2603_06489/SimplexOptimality.lean) | §3 Simplex Optimality Conjecture & `k = 1, 2` cases | `simplexOptimalCoverageDepthConjectureFor`, `simplexOptimalCoverageDepthConjecture`, `expectedCoverageDepth_simplexCode_fin_two`, `expectedCoverageDepth_simplexCode_fin_two_eq_opt`, `simplexOptimalCoverageDepthConjectureFor_fin_two` |
| [`Hamming`](Papers/arxiv_2603_06489/Hamming.lean) | §5 `thm_E_k_Hamming` | `beta_simplexCode_eq_prod_div_factorial`, `expectedCoverageDepth_projectiveHammingCode` |
| [`Golay`](Papers/arxiv_2603_06489/Golay.lean) | §5 `exp_ternary_Golay`, `exp_extended_ternary_Golay` | `alpha_eq_choose_sub_weightDistribution_div`, `expectedCoverageDepth_puncturedTernaryGolay`, `expectedCoverageDepth_ternaryGolay` |
| [`WeightCounterexample`](Papers/arxiv_2603_06489/WeightCounterexample.lean) | §6 `example_wd_different_E` | `G1`, `G2`, `C1`, `C2`, `weightEnumerator_C1_eq_C2`, `expectedCoverageDepth_C1`, `expectedCoverageDepth_C2`, `not_isMonomialEquivalent_C1_C2` |
| [`WeightDistribution`](Papers/arxiv_2603_06489/WeightDistribution.lean) | §6 `isomorphism_extension_codes`, `q^jm_inversion`, `first_inversion`, `second_inversion`, `expectation_weight_distr` | `gamma`, `betaHat`, `sum_pow_mul_betaHat_eq`, `alpha_eq_sum_extensionWeightDistribution`, `expectedCoverageDepth_eq_sum_extensionWeightDistribution` |
| [`ReedMuller`](Papers/arxiv_2603_06489/ReedMuller.lean) | §7 `ext_enum_RM`, `ext_weight_enum_relation`, `exp_RM` | `extendedWeightEnumerator_firstOrderRM`, `extensionWeightDistribution_firstOrderRM_sub`, `expectedCoverageDepth_reedMullerCode_one_clog`, `expectedCoverageDepth_reedMullerCode_one`, `expectedCoverageDepth_reedMullerCode_zmod_two_one_one` |

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib.LinearAlgebra.FiniteDimensional.GaussianInversion` — Gaussian $q$-binomial absorption, Cauchy's identity, lower/upper Gaussian Möbius inversion, and Landsberg's power identity.
- `PaperLib.InformationTheory.Coding.PuncturedTernaryGolay` — MacWilliams weight distribution and canonical `Fin 11` model `InformationTheory.TernaryGolay.puncturedCode` of the punctured ternary Golay code.
- `PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.SupportedSubcode` — ambient supported subcodes `TauCeti.LinearCode.supportedSubcode`, Ravagnani support duality, extension codes `TauCeti.LinearCode.extensionCode`, and row-codeword matrix isomorphisms.
- `PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.Basic` — degree-invariant `extensionWeightDistribution` and Jurrius–Pellikaan `extendedWeightEnumerator`.
- `PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.ReedMullerParam` — affine-linear parameterization, dimension, minimum distance, and rank-enumeration counts for first-order generalized Reed–Muller codes.
- `PaperLib.InformationTheory.Coding.ExtendedWeightEnumerator.ReedMuller` — closed formulas for extension weight distributions and Jurrius's three-variable extended weight enumerator of `TauCeti.reedMullerCode F 1 m`.
