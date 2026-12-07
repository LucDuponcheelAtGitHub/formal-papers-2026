# ExpertMuon-Compass: Alignment-Guided Step Sizes for Mixture-of-Experts Training

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *ExpertMuon-Compass: Alignment-Guided Step Sizes for Mixture-of-Experts Training*
- **Author(s)**: Omatharv Bharat Vaidya, Ashwin Vinod, Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho
- **Copyright**: Copyright © 2026 Omatharv Bharat Vaidya, Ashwin Vinod, Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04140 (`arXiv:2610.04140v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, scalar-factor identities, perturbation bounds, five-step quintic Newton-Schulz spectral and Lipschitz theory, and single-step optimizer invariants from `arXiv:2610.04140v1` inside `namespace Papers.arxiv_2610_04140`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses. Sections 4–5 and Appendices A–B and D–F report empirical Transformer Mixture-of-Experts pretraining and continued-pretraining benchmarks (FineWeb-Edu, FineWeb2, WikiText-2, DCLM-Baseline, and JetMoE-8B); all mathematical equations and algorithmic invariants introduced in those sections (the cosine decay schedule `eq:schedule`, the NorMuon-matched per-step weight decay rule, and Algorithm 1 `alg:compass` in both N/H and N/N configurations) are formalized here.

## Module & Source Correspondence

| Module | Main Lean Declarations | Source Reference (`arXiv:2610.04140v1`) |
| :--- | :--- | :--- |
| `Defs.lean` | `betaDefault`, `weightDecayDefault`, `epsNSDefault`, `epsCosDefault`, `epsScoreDefault`, `tauDefault`, `shapeFactor`, `cosineMultiplier`, `scheduledLR`, `momentumUpdate`, `nesterovDir`, `nsPolyReal`, `nsPoly`, `nsPoly5`, `nsStep`, `nsInit`, `nsMap`, `rowVec`, `rawCosine`, `smoothedCosine`, `expertScore`, `rowScore`, `familyMean`, `rowMean`, `normalizedExpertScore`, `cappedNormalizedScore`, `familyFactor`, `cappedExpertScore`, `cappedFamilyMean`, `familyFactorLiteral`, `cappedRowScore`, `rowFactor`, `scalarRadius`, `radiusMap`, `compassUpdate`, `weightUpdate`, `adamwMoments`, `adamwUpdate`, `compassFamilyStep`, `compassAuxMatrixStep` | `Main_Chapters/03-method.tex` (`eq:momentum`–`eq:update`), `Main_Chapters/04-experiments.tex` (`eq:schedule`), `Main_Chapters/06-supplementary.tex` (`tab:method-symbols`, `eq:expanded-refresh`–`eq:aux-moments`), `Main_Chapters/10-current-details.tex` (`alg:compass`), `theory_supplement.tex` (`eq:cth-scores`–`eq:cth-phi`) |
| `ScalarFactors.lean` | `familyFactor_eq_literal`, `scalarRadius_smul_eq_radiusMap`, `familyFactor_pos`, `familyMean_familyFactor_eq_one`, `one_sub_le_rowFactor`, `rowFactor_le_one`, `scalarRadius_nonneg`, `scalarRadius_le_one`, `one_sub_le_scalarRadius`, `norm_scalarRadius_smul_eq_norm_diagonal_mul`, `compassUpdate_unit_dir_eq`, `expertScore_eq_of_inner_nonpos`, `familyFactor_le_of_inner_nonpos`, `lem_cth_normalization` | `Main_Chapters/06-supplementary.tex` (`sec:properties`, `eq:family-mean-property`–`eq:direction-property`), `theory_supplement.tex` (`eq:cth-cancel`, Lemma `lem:cth-normalization`, `eq:cth-cpert`, `eq:cth-hpert`) |
| `Perturbation.lean` | `frobenius_norm_diagonal_mul_le`, `radiusMap_norm_le`, `lem_cth_radial`, `thm_cth_stability`, `thm_cth_stability_shapeFactor`, `abs_smoothedCosine_sub_le`, `abs_posPart_smoothedCosine_sub_le`, `lem_cth_cosine`, `abs_expertScore_sub_le`, `abs_rowScore_sub_le` | `theory_main.tex` (Theorem `thm:cth-stability`, `eq:cth-stability`), `theory_supplement.tex` (Lemma `lem:cth-radial`, `eq:cth-phi-norm`, `eq:cth-phi-lip`, Lemma `lem:cth-cosine`, `eq:cth-cosine-lip`, `sec:cth-routing`) |
| `NewtonSchulz.lean` | `nsPolyReal_pos_of_pos`, `nsPolyReal_le_of_mem_Icc`, `nsPoly5_mem_Icc`, `nsPoly5_pos_of_pos`, `nsPoly5_one_bounds`, `abs_deriv_nsPolyReal_le`, `abs_nsPolyReal_sub_le`, `nsStep_svd`, `nsMap_svd`, `rank_nsMap_eq`, `spectralNorm_nsMap_le`, `frobenius_norm_nsMap_le`, `compassUpdate_svd_eq`, `compassUpdate_div_norm_eq`, `frobenius_norm_aeval_nsPoly_sub_le`, `blockDilation_nsStep_eq`, `frobenius_norm_nsStep_sub_le`, `frobenius_norm_nsMap_sub_le`, `prop_cth_polynomial` | `theory_supplement.tex` (Proposition `prop:cth-polynomial`, `eq:cth-spectral`, `eq:cth-nslip`, `eq:cth-oneiter`–`eq:cth-rectlip`), `Main_Chapters/06-supplementary.tex` (`eq:direction-property`) |
| `EndToEnd.lean` | `frobenius_norm_nesterovDir_nsMap_sub_le`, `compass_gradient_stability`, `compass_gradient_lipschitz`, `thm_cth_stability_zero_lr`, `thm_cth_stability_defaults`, `matched_weight_decay_per_step`, `compassFamilyStep_inactive`, `compassFamilyStep_zero_lr`, `compassFamilyStep_active_invariants`, `compassAuxMatrixStep_invariants`, `adamwUpdate_invariants`, `thm_cth_stability_nonvacuous`, `expert_scale_gt_one_witness`, `scalarRadius_preserves_dir_vs_diagonal_witness`, `nsMap_ne_polar_witness` | `theory_supplement.tex` (`sec:cth-routing`, polar-factor remark), `theory_main.tex` (`λ = 0` specialization), `Main_Chapters/10-current-details.tex` (`alg:compass`, matched decay), `Main_Chapters/06-supplementary.tex` (`sec:properties`, Figure `fig:geometry`) |

## Formalization Notes

* **Paper**: *ExpertMuon-Compass: Alignment-Guided Step Sizes for Mixture-of-Experts Training* (`arXiv:2610.04140v1`)
* **Authors**: Omatharv Bharat Vaidya, Ashwin Vinod, Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho
