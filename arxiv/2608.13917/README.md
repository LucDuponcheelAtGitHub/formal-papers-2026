# A Structural Characterization of Entropy Functionals (`arXiv:2608.13917v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Structural Characterization of Entropy Functionals*
- **Author(s)**: Daniel Lazarev
- **Copyright**: Copyright © 2026 Daniel Lazarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13917 (`arXiv:2608.13917v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Daniel Lazarev's paper *"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`, `stat-ent-char.tex`), establishing the structural admissibility and characterization theory for generalized $(g,h)$-entropies, their Csiszár $f$-divergence representations and Markov-kernel data processing inequalities, the four-level postulate hierarchy connecting Shannon, Rényi, Tsallis, $g$-, and $(g,h)$-entropies, integral-transform and Table 1 generator families, partition-refinement monotonicity and filtration convergence, effective-support compatibility, and the derivation of Postulate $5'$ from intensivity and structural compatibility.

Every declaration across `Papers/arxiv_2608_13917.lean`, all eleven modules under `Papers/arxiv_2608_13917/`, and the upstream prerequisites in `PaperLib.MeasureTheory.Integral.PowerMean`, `PaperLib.Analysis.QuasiArithmeticMean.*`, and `PaperLib.InformationTheory.FDivergence.Basic` is formalized and checked completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra axioms, zero megatheorems, and zero open-conjecture axioms.

## Formalization Notes

None.

## Module Map

- **`Papers/arxiv_2608_13917.lean`**: Top-level module exporting all eleven submodules (`Papers.arxiv_2608_13917.*`).
- **`Postulates.lean`**: Normalized Radon–Nikodym density `normRnDeriv`, disjoint union `disjointSum`, weighted disjoint-sum reference measure `disjointSumRef`, product-measure Radon–Nikodym identities, and effective-support restrictions `effectiveSupport`, `effectiveMeasure`, `effectiveRefMeasure`.
- **`Definitions.lean`**: Canonical 1-point and 2-point reference structures (`atomicMeasure`, `atomicScale`, `countingTwoPoint`, `uniformTwoPoint`, `twoPointWeightedMeasure`), bounded-density domain closure (`NaturalGHDomain`, `BoundedRnDerivIn`), Rényi/structural postulates (`Postulate1Dom`/`Postulate1`, `Postulate2`, `Postulate3`, `PostulateADom`/`PostulateA`, `Postulate4Dom`/`Postulate4`, `Postulate4At`, `Postulate4QDom`/`Postulate4Q`, `Postulate4Int`, `Postulate5Dom`/`Postulate5`, `Postulate5PrimeOnDom`/`Postulate5PrimeOn`, `Postulate5PrimeDom`/`Postulate5Prime`, `PostulateBDom`/`PostulateB`, `PostulateCDom`/`PostulateC`), `EffectiveSupportInvariantDom`/`EffectiveSupportInvariant`, `SimpleDensityContinuousDom`/`SimpleDensityContinuous`, and entropy functionals (`genGHEntropy`, `genPhiHEntropy`, `genGEntropy`, `tildeGenGEntropy`, `shannonEntropy`, `renyiEntropy`, `tsallisEntropy`, `sharmaMittalEntropy`, `divGenOfEntropyGen`).
- **`PowerMeanEntropies.lean`**: Cauchy logarithmic classification of continuous atomic scales (`rem:h-log`), power-mean expressions and limits for Rényi and Shannon entropies (`lem:M0`, `rem:ren-ent-M`), monotonicity and equality characterization (`lem:M-monotone`), reference-measure upper bounds and entropy maximization (`lem:M`, `prop:ent-max`), internal vs. product-space power-mean factorizations (`lem:mean-factorization`, `lem:prod-space-mean`, `rem:multip-mean-char`), the implication `4_int → 4` (`lem:4int-4`, `postulate4Int_imp_postulate4Dom`), and simple-density $L^1$ approximation.
- **`FDivergenceAndProcessing.lean`**: Admissible generator representations of Csiszár $f$-divergences (`prop:f-divergence-representation`, `ineq:f-div-admit`), equivalence between `AdmissibleGen g` (with sharpness counterexample `not_admissibleGen_neg_inv_sub_one_sq`), strict convexity of `F_g`, and Markov-kernel data processing with conditional-expectation equality (`prop:data-processing`), and minimum-divergence estimating equations (`prop:min-div-estimating`).
- **`Admissibility.lean`**: Closure of `NaturalGHDomain` under `BoundedRnDerivIn`, effective-support restriction, measurable equivalences, and disjoint sums, Entropy Admissibility Theorem (`thm:ent-admit`), differential admissibility test (`cor:differential-admissibility`), and identifications and Postulate A proofs for Shannon, Rényi (`p > 0`), and Tsallis (`q > 0, q ≠ 1`) entropies.
- **`CharacterizationExtra.lean`**: Domain-scoped derivation of Postulate `5'` from Postulates `B`, `C`, and `1` (`prop:derive-5'`, `disjointSumLawDom`) together with atomic-scale monotonicity, simple-function entropy reduction on `BoundedRnDerivIn` domains, and effective-support invariance of `genGHEntropy`.
- **`Characterization.lean`**: All four parts of the Entropy Characterization Theorem (`thm:ent-char`) on `BoundedRnDerivIn` domains, the Tsallis `4_q` scale-characterization branch (`ex:tsallis`, `0 < q`, `q ≠ 1`), and the postulate-hierarchy theorems (`rem:summary`, `fig:postulate-tree`).
- **`ConcreteGenerators.lean`**: Sharma–Mittal and arctangent entropies, the positive-kernel construction (`prop:kernel-construction`), Laplace-transform and Dirac-scale families, and admissibility, inverses, entropy formulas, and divergence connections (including `fDiv_divGenOfEntropyGen_rationalSatGen` under `P ≪ Q`) for all five Table 1 generators (`tab:additional-generators`).
- **`PartitionRefinement.lean`**: Coarsened conditional densities `coarseDensityRatio`, coarsened measures `coarseMeasure`, partition-refinement monotonicity `genGEntropy_coarse_mono`, Lévy upward convergence `ν`-a.e. and in $L^1(\nu)$, and monotone convergence of coarsened entropies along a filtration.
- **`EffectiveSupportAndWitnesses.lean`**: Product and disjoint-sum effective-support compatibility, effective-support invariance of `genGHEntropy` and `genGEntropy`, the penalized Shannon counterexample `shannonPenaltyEntropy` (`H_c`), and joint non-vacuity postulate witnesses (`shannonEntropy_satisfies_postulate_hierarchy`, `renyiEntropy_two_witness`, `arctanEntropy_witness`).
- **`CharacterizationWitnesses.lean`**: Joint characterization and Postulate `5'`-derivation non-vacuity witnesses (`shannonEntropy_characterization_witness`, `renyiEntropy_characterization_witness`, `tsallisEntropy_characterization_witness`, `shannonEntropy_derive_postulate5Prime_witness`).

### Upstream `PaperLib` Modules Used

- `PaperLib.MeasureTheory.Integral.PowerMean`: canonical measure-theoretic and interval $L^p$ power means (`MeasureTheory.powerMean`).
- `PaperLib.Analysis.IntervalJensen.Basic`: 1D interval Jensen inequalities (`ConvexOn.map_average_le_real`, `ConcaveOn.le_map_average_real`, `StrictConvexOn.map_average_eq_iff_real`, `StrictConcaveOn.map_average_eq_iff_real`) on arbitrary convex intervals.
- `PaperLib.Analysis.QuasiArithmeticMean.{Measure,Interval,Comparison,WeightedGrid,WeightedMidpoint,Weighted}`: quasi-arithmetic means, continuous restricted inverses (`Real.invOnSet`), integrable-domain `powerMean` extensions, order monotonicity and homogeneity characterizations, and Aczél/Kitagawa weighted quasi-arithmetic mean characterization.
- `PaperLib.InformationTheory.FDivergence.Basic`: Csiszár $f$-divergences (`InformationTheory.fDiv`), subgradient integrand representation, data processing under Markov kernels (`fDiv_comp_right_le`), and filtration trimming convergence (`tendsto_fDiv_trim_iSup`).

## Source-to-Lean Correspondence

All declarations live inside `namespace Papers.arxiv_2608_13917`.

| Compiled Source Item (`stat-ent-char.tex`) | Primary Lean Declarations |
| :--- | :--- |
| Sec. 2.1, Product & Disjoint Sum (`rem:ent-notation`) | `normRnDeriv`, `disjointSum`, `disjointSumRef`, `normRnDeriv_disjointSum_inl`, `normRnDeriv_disjointSum_inr`, `normRnDeriv_prod`, `normRnDeriv_map` |
| Sec. 2.1, `Postulate 1`–`Postulate 5` | `Postulate1Dom`, `Postulate1`, `Postulate2`, `Postulate3`, `Postulate4Dom`, `Postulate4`, `Postulate5Dom`, `Postulate5` |
| Sec. 2.2, `def:g-mean`, `def:Lp-mean` | `MeasureTheory.quasiArithmeticMean` (from `PaperLib.Analysis.QuasiArithmeticMean.Measure`), `MeasureTheory.powerMean` (from `PaperLib.MeasureTheory.Integral.PowerMean`, re-exported via `Measure`) |
| Sec. 2.2, `Postulate 5'`, `Postulate A`, `eq:atomic-h` | `Postulate5PrimeOnDom`, `Postulate5PrimeOn`, `Postulate5PrimeDom`, `Postulate5Prime`, `PostulateADom`, `PostulateA`, `atomicScale` |
| Sec. 2.2, `def:gh-ent`, `eq:M-h-inside`, `Postulate 4_at`, `rem:h-log`, `def:g-ent` | `genGHEntropy`, `genPhiHEntropy`, `genPhiHEntropy_eq_genGHEntropy`, `Postulate4At`, `atomicScale_eq_neg_log`, `genGEntropy` |
| Sec. 2.2, `Postulate 4_int`, `def:shannon`, `def:renyi-ent` | `tildeGenGEntropy`, `Postulate4Int`, `shannonEntropy`, `renyiEntropy` |
| Sec. 2.2, `thm:ent-admit` | `NaturalGHDomain`, `BoundedRnDerivIn`, `boundedRnDerivIn_naturalGHDomain`, `entAdmit_part_a`, `entAdmit_part_b`, `thm_ent_admit` |
| Sec. 2.2, `def:simple-density-continuity` | `invWeightedRef`, `SimpleDensityContinuousDom`, `SimpleDensityContinuous` |
| Sec. 2.2, `thm:ent-char` (Parts 1–4) | `thm_ent_char_part1`, `thm_ent_char_part2`, `thm_ent_char_part3`, `thm_ent_char_part4_of_postulate4Int`, `thm_ent_char_part4_of_postulate4_5` |
| Sec. 2.2, `rem:summary`, `fig:postulate-tree`, `ex:tsallis`, `Postulate 4_q` | `tsallisEntropy`, `Postulate4QDom`, `Postulate4Q`, `tsallisScale`, `tsallisEntropy_postulate4Q`, `tsallisEntropy_postulateA`, `tsallisEntropy_of_postulate5_postulate4Q`, `tsallisEntropy_postulate5Dom`, `hierarchy_entropy_classes` |
| Sec. 3.2, `cor:differential-admissibility` | `generatorSign`, `differential_admissibility_criterion`, `cor_differential_admissibility`, `cor_differential_admissibility_contDiff` |
| Sec. 3.2, `prop:f-divergence-representation` (`ineq:f-div-admit`) | `fDivEntropyGen`, `prop_f_divergence_representation`, `exists_fDivEntropyGen_iff` |
| Sec. 3.2, `prop:data-processing` | `divGenOfEntropyGen`, `AdmissibleGen`, `not_admissibleGen_neg_inv_sub_one_sq`, `genGEntropy_eq_neg_log_fDiv`, `admissibleGen_iff_strictConvexOn_divGen`, `prop_data_processing_tfae`, `prop_data_processing` |
| Sec. 3.2, `prop:min-div-estimating` | `entropyWeight`, `fisherScore`, `min_div_estimating_eq`, `min_div_estimating_eq_of_dominated`, `min_div_estimating_eq_fDiv` |
| Sec. 3.2, Sharma–Mittal & Arctangent examples | `sharmaMittalEntropy`, `sharmaMittalEntropy_postulateA`, `tendsto_sharmaMittalEntropy_one`, `arctanEntropy`, `arctanEntropy_eq_tan`, `arctan_admissible`, `arctanEntropy_postulateA`, `arctan_weight_bounds` |
| Sec. 3.2, `prop:kernel-construction`, Laplace & Dirac scale | `kernelTransform`, `prop_kernel_construction`, `prop_kernel_construction_of_dominated`, `laplaceKernelGen_admissible`, `genGEntropy_laplaceKernelGen`, `diracLaplaceGen_admissible`, `genGEntropy_diracLaplaceGen`, `entropyWeight_diracLaplaceGen_bounds` |
| Sec. 4, `prop:ent-max`, `lem:M0`, `rem:ren-ent-M`, `lem:M-monotone`, Cor., `lem:M` | `tendsto_powerMean_zero_of_rpow_integrable`, `renyiEntropy_eq_neg_log_powerMean_of_ne`, `tendsto_renyiEntropy_one`, `renyiEntropy_antitone`, `renyiEntropy_eq_iff`, `measure_le_powerMean_mul_ref`, `measure_le_powerMean_sub_one_mul_ref`, `renyiEntropy_le_log_ref`, `shannonEntropy_max` |
| Sec. 4, `lem:mean-factorization`, `lem:prod-space-mean`, `rem:multip-mean-char`, `lem:4int-4` | `powerMean_prod_eq`, `powerMean_internal_mul_iff_zero`, `multiplicative_quasiArithmeticMean_classification`, `genGEntropy_prod_of_postulate4Int`, `postulate4Int_imp_postulate4_on_integrable`, `postulate4Int_imp_postulate4Dom` |
| Sec. 5, Simple-density approximation lemma | `exists_simpleFunc_tendsto_l1` |
| Sec. 5, `tab:additional-generators` (Table 1) | `shiftedLogGen`, `tendsto_shiftedLogGen_normalized_atTop`, `reflectedSoftplusGen`, `sqrtDiffGen`, `divGenOfEntropyGen_sqrtDiffGen`, `diracLaplaceGen`, `rationalSatGen`, `divGenOfEntropyGen_rationalSatGen`, `fDiv_divGenOfEntropyGen_rationalSatGen` |
| Sec. 5, Partition refinement & Lévy's upward theorem | `coarseDensityRatio`, `coarseMeasure`, `genGEntropy_coarse_mono`, `tendsto_coarseDensityRatio_ae`, `tendsto_coarseDensityRatio_l1`, `antitone_genGEntropy_coarseMeasure`, `tendsto_genGEntropy_coarseMeasure` |
| Sec. 5, Effective support compatibility & `H_c` counterexample | `effectiveSupport_prod_ae`, `effectiveSupport_disjointSum_ae`, `genGHEntropy_effectiveSupportInvariant`, `shannonPenaltyEntropy`, `shannonPenaltyEntropy_postulateA`, `shannonPenaltyEntropy_postulate5`, `shannonPenaltyEntropy_not_effectiveSupportInvariant` |
| Sec. 5, `Postulate B`, `Postulate C`, `prop:derive-5'` | `PostulateBDom`, `PostulateB`, `PostulateCDom`, `PostulateC`, `disjointSumLawDom`, `disjointSumLaw`, `prop_derive_postulate5Prime` |
| Joint postulate & characterization non-vacuity witnesses | `shannonEntropy_satisfies_postulate_hierarchy`, `shannonEntropy_characterization_witness`, `shannonEntropy_derive_postulate5Prime_witness`, `renyiEntropy_characterization_witness`, `tsallisEntropy_characterization_witness`, `renyiEntropy_two_witness`, `arctanEntropy_witness` |
