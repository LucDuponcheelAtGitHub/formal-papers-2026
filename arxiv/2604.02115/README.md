# Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic Constellations (`arXiv:2604.02115`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Complete Resolution of the Butler-Costello-Graham Conjecture on Monochromatic Constellations*
- **Author(s)**: Gang Yang, Yaping Mao
- **Copyright**: Copyright © 2026 Gang Yang, Yaping Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02115 (`arXiv:2604.02115v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 1--6 of `Ramsey_Minimal_Graphs.tex` (`arXiv:2604.02115`). Every result is proved completely in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_02115`.

## Section-to-Module Mapping

| Source Section | Source Labels / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | `twoPoint_lower_bound`, `con`, `thm:main` | `Preliminaries.lean`, `MainTheorem.lean` | `twoPoint_lower_bound`, `ButlerCostelloGrahamConjecture`, `main_theorem`, `butlerCostelloGraham_resolved` |
| Section 2 (Preliminaries) | `pro-1`, `lem:distinct`, `lem:actual-ordered`, `subsec:total-counts`, `eq:Nact`, `eq:Nact2` | `Preliminaries.lean` | `ConstellationPattern`, `endpointPairs`, `constellations`, `constellationHypergraph`, `isHomotheticConstellation_iff_mem_constellations`, `card_constellation`, `card_constellations_of_not_isSymmetric`, `card_constellations_of_isSymmetric`, `gammaRand`, `expectedUniformMonoCount_eq` |
| Subsection 3.1 (Riemann sums) | `lem:Riemann`, `eq:Riemann-main`, `eq:Riemann-precise` | `RiemannSum.lean` | `residueSampleIndices`, `residueRiemannSum`, `abs_integral_sub_div_mul_residueRiemannSum_le`, `abs_residueRiemannSum_sub_div_mul_integral_le`, `residueRiemannSum_isBigO` |
| Subsections 3.2--3.3 (Transfer & 2nd variation) | `eq:Phi`, `prop:transfer`, `eq:T2`, `lem:even-expansion` | `Transfer.lean` | `affineForm`, `integrandPhi`, `phiFunctional`, `prodColoringPMF`, `abs_expectedMonoOrdered_sub_le`, `expectedMono_isBigO_of_not_isSymmetric`, `expectedMono_isBigO_of_isSymmetric`, `quadFormT2`, `abs_phiFunctional_smul_sub_le`, `phiFunctional_smul_isBigO` |
| Section 4 (Oscillatory & mixed correlations) | `eq:J-def`, `lem:J-product`, `lem:Uab`, `lem:Vab` | `CosineIntegrals.lean` | `expIntervalIntegral`, `expIntervalIntegral_mul_sub`, `expIntervalIntegral_mul_sub_of_ne`, `fourierModeU`, `fourierModeV`, `integral_fourierModeU_affineBlend_mul_eq_zero`, `corrU`, `corrU_eq`, `corrU_pos`, `corrV`, `corrV_eq`, `corrV_pos` |
| Section 4 (Negative direction) | `lem:T2u-zero`, `eq:Lambda`, `cor:Lambda-positive`, `prop:negative-direction` | `NegativeDirection.lean` | `quadFormT2_fourierModeU_eq_zero`, `mixedSumLambda`, `mixedSumLambda_pos`, `bilinearB2`, `exists_smooth_neg_quadFormT2`, `exists_smooth_lipschitz_neg_quadFormT2` |
| Section 5 (Conditional expectations) | `lem:cond-exp` | `ConditionalExpectation.lean` | `prefixCondExp`, `exists_decreasing_condExp_pmf`, `condExpPrefix`, `integral_comp_eq_sum_pi_of_iIndepFun`, `exists_realization_le_integral_of_iIndepFun`, `exists_Icc_coloring_le_sum_prod` |
| Section 5 (Main theorem proof) | `thm:main`, `con` | `MainTheorem.lean` | `exists_bias_phiFunctional_lt`, `exists_coloring_monoCount_le_linear_err`, `main_theorem`, `butlerCostelloGraham_resolved` |
| Section 6 (Applications) | `subsec:linear-system`, `cor:interval-system-uncommon`, `subsec:spin-system`, `prop:spin-ground-state` | `Applications.lean` | `IsLinearSystemSol`, `linearSystemNonconstSols_eq_orderedConstellations`, `intervalSystem_uncommon`, `SpinConfig`, `spinEnergy`, `centeredSpinEnergy`, `spinGroundState_bound`, `centeredSpinEnergy_eq_even_spin` |
