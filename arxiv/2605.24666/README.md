# Finding Koopman Invariant Subspaces via Personalized PageRank (`arXiv:2605.24666`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
and Hanbaek Lyu, *"Finding Koopman Invariant Subspaces via Personalized PageRank"*
(`arXiv:2605.24666`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All declarations live in `namespace Papers.arxiv_2605_24666` and are exported through the
top-level module [`Papers/arxiv_2605_24666.lean`](Papers/arxiv_2605_24666/).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Finding Koopman Invariant Subspaces via Personalized PageRank*
- **Author(s)**: Hyukpyo Hong, Qin Li, Matthew J. Colbrook, Hanbaek Lyu
- **Copyright**: Copyright © 2026 Hyukpyo Hong, Qin Li, Matthew J. Colbrook, Hanbaek Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24666 (`arXiv:2605.24666v3`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and analytical worked
example in the compiled source
`neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems or conditional conjecture hypotheses. Section 4 and Appendix D of the source
paper report empirical numerical experiments and benchmark tables without formal theorem statements
and are outside the scope of formal proof.

## Module Structure & Source Correspondence

| Module | Paper Section / Appendix | Main Formalized Results |
|:--- |:--- |:--- |
| `Basic.lean` | Sections 2–3 & Appendix A | Nonsingular Koopman operator (`koopmanOp`), empirical/population EDMD (`evalMatrix`, `edmdMatrix`, `popGramMatrix`, `popCrossMatrix`, `popEdmdMatrix`), row-normalized transition matrix (`rowNorm`), auxiliary chain (`zeroTopRightAndRenorm`), damped resolvents (`dampedResolvent`), PageRank and multi-seed PPR (`pprVec`, `prVec`, `multiSeedPprVec`, `prGap`, `pprGap`) |
| `UnconditionalLeakage.lean` | Section 2 & Appendix E.2 | Multi-step entrywise coupling bound (`norm_pow_apply_le_linfty_opNorm_pow_mul_rowNorm`) and unconditional `γ`-discounted multi-step leakage bound (`discountedLeakage_le`) |
| `ErrorBoundsAndBlockStructure.lean` | Section 3.1 & Appendix E.1 | Exact block-upper-triangular EDMD structure and sample-independence on invariant subspaces (`topLeftBlock_edmdMatrix_eq_of_invariant`, `bottomLeftBlock_edmdMatrix_eq_zero_of_invariant`, `edmdMatrix_eq_popEdmdMatrix_of_invariant`, `topLeftBlock_edmdMatrix_eq_other_dataset_of_invariant`, `edmdMatrix_invariant_of_ae`), prediction error bounds (`exists_edmd_prediction_error_le_true`, `exists_edmd_prediction_error_le_block_add_tail`) |
| `PageRankBaselines.lean` | Section 3.4 & Appendix E.3.1 | Block-triangular resolvent inversion (`dampedResolvent_zeroTopRight_blocks`), effective seed weights (`one_le_effectiveSeedWeight`), closed-form auxiliary PR/PPR gaps (`prGap_zeroTopRight_eq`, `pprGap_zeroTopRight_eq`), PR baseline bounds (`prVec_zeroTopRight_bottom_le`, `prVec_zeroTopRight_top_ge`, `prGap_zeroTopRight_ge`), and multi-seed PPR baseline (`multiSeedPprVec_zeroTopRight_top_eq`, `multiSeedPprVec_zeroTopRight_bottom_eq_zero`) |
| `PageRankDetection.lean` | Section 3.2 & Appendix E.3.2–E.4 | Row-normalization stability (`linfty_opNorm_rowNorm_sub_le`, `linfty_opNorm_rowNorm_sub_le_of_pos_left`), resolvent `ℓ¹` stability (`l1Norm_pprVec_sub_le`, `linfty_opNorm_sub_zeroTopRight_eq`, `l1Norm_pprVec_sub_zeroTopRight_le`), abstract gap criterion (`vecGap_pos_of_linfty_opNorm_topRight_lt`), reachability characterization (`IsReachableInBlock`, `isReachableInBlock_iff_exists_pos_walk`), and main PR/PPR detection theorems (`pr_detection_of_mixing`, `ppr_detection_of_reachable`, `ppr_detection_of_invariant_subspace`, `ppr_detection_of_invariant_subspace_eq_pop`) |
| `FiniteSampleSpectral.lean` | Appendix F | Minimum Gram eigenvalue Rayleigh bounds (`popGramMinEig_pos`, `popGramMinEig_eq_inf_abs`, `popGramMinEig_le_sq_of_bound`, `popGramMinEig_le_l2OpNorm`), spectral whitening (`gramInvSqrt`), realification norm/Loewner bridges, deterministic whitened EDMD perturbation (`edmd_error_of_whitened_bounds`), and Matrix Bernstein helpers |
| `FiniteSampleConcentration.lean` | Appendix F | High-probability finite-sample EDMD full-column-rank and transpose `L^∞` concentration (`edmd_concentration_lt`, `edmd_concentration`) via intrinsic Matrix Bernstein and Girko hermitization |
| `FiniteSample.lean` | Section 3.3 & Appendix F–F.1 | End-to-end PR/PPR `ℓ¹` perturbation (`pprVec_edmd_sub_zeroTopRight_l1Norm_le`, `end_to_end_ppr_l1_error`), PPR and PR sample complexity (`ppr_sample_complexity`, `pr_sample_complexity`), and finite-sample multi-step leakage (`finite_sample_discountedLeakage_le`, `finite_sample_discountedLeakage_le_of_zeroBottomLeft`) |
| `Examples.lean` | Appendices B–C | Analytical 2D polynomial EDMD block-triangular example (`toy2dDict3`, `toy2dDict9`, `toy2dDict9Perm`) and exact 3-state PR vs. multi-seed PPR detection window comparisons (Examples A and B) |
