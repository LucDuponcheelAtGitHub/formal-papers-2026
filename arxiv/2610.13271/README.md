# On Surjective Max-Phase Isometries of Schatten $p$-Classes ($0 < p < 1$) (`arXiv:2610.13271`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wenwen Zhang and Qi Liu, *"On Surjective Max-Phase Isometries of Schatten $p$-Classes ($0 < p < 1$)"* (`arXiv:2610.13271v1`), proving every compiled definition, lemma, proposition, theorem, corollary, remark, and example under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` foundations (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *On Surjective Max-Phase Isometries of Schatten p-Classes (0<p<1)*
- **Author(s)**: Wenwen Zhang, Qi Liu
- **Copyright**: Copyright © 2026 Wenwen Zhang, Qi Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13271v1 (`arXiv:2610.13271v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `On_Surjective_Max-Phase_Isometries.tex` (`arXiv:2610.13271`, 1179 lines; no figures).
- **Canonical carriers**: Built directly over `Mathlib` and `TauCeti` / `PaperLib` singular-value, Schatten quasi-norm, trace-class, partial-isometry, and matrix functional-calculus foundations (`ContinuousLinearMap.MemSchatten`, `ContinuousLinearMap.singularValue`, `Matrix.schattenNorm`, `Matrix.toEuclideanCLM`, `Matrix.unitaryGroup`, `InnerProductSpace.rankOne`, `ContinuousLinearMap.IsPartialIsometry`, `LinearIsometryEquiv`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2610.13271.lean`](Papers/arxiv_2610_13271/) | Umbrella module re-exporting all 14 leaf modules |
| [`SchattenQuasiClass.lean`](Papers/arxiv_2610_13271/SchattenQuasiClass.lean) | `SchattenClass`, `schattenQuasiNorm`, `leftSupport`, `rightSupport`, `SupportOrthogonal` |
| [`SupportGeometry.lean`](Papers/arxiv_2610_13271/SupportGeometry.lean) | Rotfel'd–McCarthy $p$-power subadditivity and support-orthogonality equality |
| [`RankOneProfiles.lean`](Papers/arxiv_2610_13271/RankOneProfiles.lean) | `rankOneProfilePhi` monotonicity, `rankOneZ`/`rankOneD`, scalar classification on $\mathbb{C}$ |
| [`RankOneFormula.lean`](Papers/arxiv_2610_13271/RankOneFormula.lean) | Symmetrized rank-one Schatten $p$-power formula and unit-circle profile inversion |
| [`MaxPhaseSupport.lean`](Papers/arxiv_2610_13271/MaxPhaseSupport.lean) | `maxPhaseKernel`, `IsMaxPhaseIsometry`, `orthComplement`, rank-one & finite-rank recognition |
| [`MolnarTheorem.lean`](Papers/arxiv_2610_13271/MolnarTheorem.lean) | `Umin` and Molnár's rank-one partial-isometry trace-preserver classification |
| [`MaxProfileUniqueness.lean`](Papers/arxiv_2610_13271/MaxProfileUniqueness.lean) | Rank-one functional phase retrieval, `matrixJp`, and directional trace derivative |
| [`MaxProfileTheorem.lean`](Papers/arxiv_2610_13271/MaxProfileTheorem.lean) | `matrixToSchattenEquiv`, max-profile uniqueness theorem, and single-value counterexamples |
| [`StandardIsometries.lean`](Papers/arxiv_2610_13271/StandardIsometries.lean) | `antiComp`, four standard real-linear Schatten isometry constructors, `IsStandardSchattenIsometry` |
| [`RankOneLineAction.lean`](Papers/arxiv_2610_13271/RankOneLineAction.lean) | Hilbert–Schmidt metric `hsDist`, rank-one line action, orientation constancy `σ`, sign dichotomy |
| [`RankOneSignLifting.lean`](Papers/arxiv_2610_13271/RankOneSignLifting.lean) | Discrete chain/grid sign lifting and Heine–Cantor homotopy invariance on `Umin H` |
| [`RankOneRigidity.lean`](Papers/arxiv_2610_13271/RankOneRigidity.lean) | Rank-one rigidity `prop_rankone_rigidity` for complete Hilbert spaces of dimension $\ge 2$ |
| [`MatrixClassification.lean`](Papers/arxiv_2610_13271/MatrixClassification.lean) | Finite-dimensional & concrete four-form classifications, $n=1$ case, singular values, $M_2(\mathbb{C})$ witnesses |
| [`InfiniteDimensional.lean`](Papers/arxiv_2610_13271/InfiniteDimensional.lean) | Metric completeness, finite-rank density & core theorem, continuous classification, Borel counterexample |

## Source-to-Lean Correspondence

| Compiled Source Item (`On_Surjective_Max-Phase_Isometries.tex`) | Lean Declaration(s) in `Papers.arxiv_2610_13271` |
|:--- |:--- |
| Theorem 1.1 (`thm:intro-main`, `eq:maxidentity-intro`, `eq:main-form-intro`, L170–184) | `matrix_intro_main_classification_iff` |
| Section 2 Schatten quasi-class $\mathcal{S}_p(H)$, metric $d_p$, completeness (L225–237) | `SchattenClass`, `schattenQuasiNorm`, `schattenDist`, `schattenMetricSpace`, `completeSpace_schattenClass` |
| Equation (2.1) (`eq:p-triangle`, L238–240) | `schattenQuasiNorm_add_rpow_le`, `schattenQuasiNorm_sub_rpow_le` |
| Supports $\ell(A), r(A)$ and Equation (2.2) (`eq:support-orth`, L244–255) | `leftSupport`, `rightSupport`, `leftSupportProj`, `rightSupportProj`, `SupportOrthogonal`, `supportOrthogonal_iff_support_le_orthogonal`, `supportOrthogonal_iff_supportProj_mul_eq_zero` |
| Lemma 2.1 (`lem:p-additivity`, `eq:equality-ptriangle`, L273–282) | `schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal`, `schattenQuasiNorm_sub_rpow_eq_iff_supportOrthogonal` |
| Definition 2.2 (`def:maxphase`, L293–300) | `maxPhaseKernel`, `IsMaxPhaseIsometry` |
| Proposition 2.3 (`prop:norm-orth`, `eq:orth-max-character`, L302–324) | `maxPhaseKernel_rpow_eq_iff_supportOrthogonal`, `prop_norm_orth`, `IsMaxPhaseIsometry.norm_map`, `IsMaxPhaseIsometry.supportOrthogonal_iff`, `IsMaxPhaseIsometry.orthComplement_subset_iff` |
| Lemma 2.4 (`lem:rankone-recognition`, L337–345) | `rank_range_eq_one_iff_orthComplement_maximal`, `IsMaxPhaseIsometry.rank_range_eq_one_iff`, `IsMaxPhaseIsometry.isPartialIsometry_and_rank_one_iff` |
| Lemma 2.5 (`lem:finite-rank-recognition`, L370–375) | `hasFiniteRange_iff_bddAbove_orthRankOneSystem`, `finrank_range_eq_iff_max_orthRankOneSystem`, `IsMaxPhaseIsometry.hasFiniteRange_iff`, `IsMaxPhaseIsometry.finrank_range_eq`, `IsMaxPhaseIsometry.finrank_leftSupport_eq`, `IsMaxPhaseIsometry.finrank_rightSupport_eq` |
| Equations (2.5)–(2.6) (`eq:zD`, `eq:Phi`, L390–412) | `Umin`, `mem_Umin_iff`, `rankOneZ`, `rankOneD`, `rankOneProfilePhi` |
| Lemma 2.6 (`lem:Phi-monotone`, L421–428) | `strictMonoOn_rankOneProfilePhi_right`, `strictMonoOn_rankOneProfilePhi_two_of_lt_two`, `strictAntiOn_rankOneProfilePhi_two_of_two_lt`, `strictMonoOn_or_strictAntiOn_rankOneProfilePhi_two` |
| Lemma 2.7 (`lem:rankone-formula`, `eq:sym-rankone-formula`, `eq:trace-det`, L431–452) | `tsum_singularValue_rankOne_sub_rpow`, `max_tsum_singularValue_rankOne_rpow`, `eq_and_norm_eq_of_rankOneProfilePhi_eq`, `rankOne_profile_eq_of_isMaxPhaseIsometry` |
| Lemma 2.8 (`lem:scalar`, L481–500) | `exists_even_sign_mul_linearIsometryEquiv_of_complex_maxPhase`, `exists_even_sign_id_or_conj_of_complex_maxPhase` |
| Proposition 2.9 (`prop:rankone-rigidity`, `eq:rankone-sign`, L524–535; Molnár's theorem at L655–662) | `exists_unitary_or_antiunitary_of_trace_rankOne_eq`, `exists_unitary_or_antiunitary_of_trace_rankOne_eq_star`, `sigma_const_of_isMaxPhaseIsometry`, `hsDist_fU_pair_dichotomy`, `liftRange_homotopy_eq_self`, `prop_rankone_rigidity`, `prop_rankone_rigidity_mkRankOne`, `prop_rankone_rigidity_ofHasFiniteRange` |
| Lemma 2.10 (`lem:functional-phase-retrieval`, `eq:functional-phase`, L677–685) | `eq_or_eq_neg_of_abs_re_trace_conjTranspose_mul_rankOne_eq`, `eq_or_eq_neg_of_abs_re_trace_adjoint_comp_eq` |
| Theorem 2.11 (`thm:max-profile`, `eq:profile-hyp`, `eq:same-supports`, `eq:directional-derivative`, `eq:max-expansion`, L703–763) | `leftSupport_eq_of_supportOrthogonal_mkRankOne_iff`, `rightSupport_eq_of_supportOrthogonal_mkRankOne_iff`, `matrixJp`, `hasDerivAt_schattenNorm_rpow_add_smul`, `eq_or_eq_neg_of_abs_re_trace_matrixJp_eq`, `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq_hasFiniteRange`, `eq_or_eq_neg_of_maxPhaseKernel_rankOne_eq`, `matrix_eq_or_eq_neg_of_maxPhase_rankOne_eq` |
| Remark 2.12 (`rem:why-profile`, L774–780) | `exists_noncollinear_unit_lp_two_maxPhase_eq_two`, `exists_noncollinear_unit_diag_matrix_maxPhase_eq_two`, `exists_noncollinear_unit_schatten_maxPhase_eq_two` |
| Theorem 3.1 (`thm:matrix-classification`, `eq:abstract-classification`, L787–795) | `exists_standardSchattenIsometry_of_isMaxPhaseIsometry`, `isMaxPhaseIsometry_of_evenSign_linearSurj`, `hilbert_finiteDim_maxPhase_classification_iff`, `matrix_maxPhase_classification_iff` |
| Theorem 3.2 (`thm:concrete`, `eq:fourforms`, L839–849) | `stdUnitaryMap`, `stdAntiunitaryAdjMap`, `stdAntiunitaryMap`, `stdUnitaryAdjMap`, `IsStandardSchattenIsometry`, `standardSchattenIsometry_matrix_fourForms`, `surjective_realLinear_matrix_schattenIsometry_fourForms`, `matrix_concrete_classification_iff` |
| Remark 3.3 (`rem:scalar-case`, L864–870) | `schattenNorm_fin_one`, `linearIsometryEquiv_complex_eq_matrix_mul_or_conj`, `matrix_fourForms_induce_linearIsometryEquiv_complex`, `scalar_case_matrix_maxPhase_iff` |
| Theorem 3.4 (`thm:finite-rank-core`, `eq:finite-rank-core`, L875–886) | `thm_finite_rank_core` |
| Corollary 4.1 (`cor:singular-values`, L913–920) | `singularValues_eq_and_rank_eq_of_matrix_maxPhase` |
| Equation (4.1) (`eq:orth-additivity`, L933–936) | `supportOrthogonal_map_add_sub_rpow` |
| Theorem 4.2 (`thm:continuous`, `eq:continuous-form`, L945–953) | `exists_hasFiniteRange_schattenQuasiNorm_sub_lt`, `exists_seq_hasFiniteRange_tendsto_schatten`, `exists_path_punctured_finiteRange`, `thm_continuous` |
| Remark 4.3 (`rem:weaker-regularity`, L974–980) | `thm_continuous_of_punctured_and_seq`, `measurable_even_smul_standard`, `exists_discontinuous_borel_isMaxPhaseIsometry` |
| Example 4.4 (`ex:line-test`, L985–999) | `lineTestX`, `lineTestY`, `lineTest_lp_two_norm_and_max_lt_one`, `lineTest_matrix_schattenNorm_and_maxPhase_lt_one` |
| Section 4 general converse & non-vacuity witnesses (L1002–1005) | `isMaxPhaseIsometry_even_smul_standard`, `nonlinearMaxPhaseExample_is_surjective_maxPhase_and_nonlinear`, `l2_nat_complex_continuous_isMaxPhaseIsometry_witness`, `l2_nat_complex_borel_discontinuous_witness` |

## Formalization Notes

- **Author metadata**: The title page of `On_Surjective_Max-Phase_Isometries.tex` lists Wenwen Zhang and Qi Liu as authors, whereas the `\hypersetup{pdfauthor={...}}` preamble metadata lists `Yacan Liu and Qi Liu`; `formalization.yaml` and attribution headers follow the title-page authorship (`Wenwen Zhang`, `Qi Liu`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_13271'
```
