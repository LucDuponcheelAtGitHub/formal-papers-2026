# Outcome-adapted Automatic Debiased Machine Learning (`arXiv:2607.03351v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, analytical examples, and semiparametric efficiency results of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), all formalized inside `namespace Papers.arxiv_2607_03351` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical simulation studies and benchmark plots in Section 6 and Appendix C (`sec:sim`, `sec:sim_study_details`, IHDP experiments, and simulation plots) are computational experiments outside the theorem-proving scope, though the exact analytical variance formulas for the toy model (`Example 7`) and ASE counterexample (`Example 6`) are proved in full.

## Source & Attribution

- **Title**: *Outcome-adapted Automatic Debiased Machine Learning*
- **Author(s)**: Asger Waagepetersen, Asbjørn Risom, Niels Richard Hansen, Anton Rask Lundborg
- **Copyright**: Copyright © 2026 Asger Waagepetersen, Asbjørn Risom, Niels Richard Hansen, Anton Rask Lundborg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03351 (`arXiv:2607.03351v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_03351.Basic` | Section 2, Section 2.1 | `IsAutoDMLOperator`, `autoDMLFunctional`, `rieszRep`, `prop_existence_of_riesz_rep` (`Proposition 1`), `estimatingFn`, `doubleRobustness`, `asymptoticVar_eq_variance_add`, `rieszPopLoss_eq_sq_error_sub`, `crossFitPsiHat`, `crossFitVHat` |
| `Papers.arxiv_2607_03351.CovariateRep` | Section 3, Appendix A.1 | `IsPermissibleRep` (`Definition 3`), `pushMeasure`, `gammaRep`, `alphaRep`, `repFunctional`, `prop_rep_functional_*` (`Proposition 2`), `thm_delete_overadjust` (`Theorem 1`) |
| `Papers.arxiv_2607_03351.RieszAdaptedRep` | Section 3.1, Appendix A.1 | `HasCondDensity`, `integralKernelOp`, `lem_int_treat_func_*` (`Lemma 1`), `rieszAdaptedResidual`, `thm_supp_with_precision` (`Theorem 2`) |
| `Papers.arxiv_2607_03351.Examples` | Section 2, Appendix A.1 | `ateOp` (`Example 1`), `aseOp` (`Example 2`), `apeOp` (`Example 3`), `mmoOp` (`Example 4`), `hNotPerm` and discrete witness (`Example 5`) |
| `Papers.arxiv_2607_03351.AseCounterexample` | Appendix A.1 | `aseCounterexampleLaw`, `ex_counterexample_ase` (`Example 6`) proving $V_{h,P} < V_P \iff \delta < \log 2$ |
| `Papers.arxiv_2607_03351.ToyExamples` | Section 6.1, Appendix A.4 | `toyExampleLaw`, `ex_toy_example` (`Example 7`) establishing joint non-vacuity for `thm_delete_overadjust` and exact $V_{h,P}, V_P$ formulas |
| `Papers.arxiv_2607_03351.UniformNotations` | Section 4.1 | `TendstoInProbUnifOn`, `TendstoInProbUnif`, `TendstoInProbUnifDep`, `TendstoInDistGaussianUnif*`, algebraic closure lemmas |
| `Papers.arxiv_2607_03351.UniformWLLN` | Appendix A.2 | Uniform continuous mapping, conditional probability convergence, independent conditional expectation, and uniform WLLN |
| `Papers.arxiv_2607_03351.UniformAsymptotics` | Section 4.1, Appendix A.2 | Uniform CLT, uniform Slutsky addition/multiplication/division, and uniform Gaussian quantile interval coverage |
| `Papers.arxiv_2607_03351.SamplingErrorSetup` | Section 4.2, Appendix A.3 | `oaPsiHat`, `oaVHat` (`Algorithm 1`), `IsUniformMeanSqCont` (`Assumption 1`), `AssumpAsymptotics` (`Assumption 2`), `lemma_asymp_alt` (`Lemma 2`) |
| `Papers.arxiv_2607_03351.SamplingError` | Section 4.2, Appendix A.3 | `lem_asymptotic_linearity` (`Lemma 3`), `thm_inferens` (`Theorem 3`), `corr_inference` (`Corollary 1`), `exists_assumpAsymptotics_witness` |
| `Papers.arxiv_2607_03351.RepresentationError` | Section 4.1, Section 4.3 | `repError_decomposition`, `thm_rep_error` (`Proposition 3`), uniform Studentized limit and coverage under the representation error rate, `coordProj`, `varSupport`, `cor_var_select_*` (`Corollary 2`) |
| `Papers.arxiv_2607_03351.RepErrorAndNeuralNet` | Section 4.3, Section 5 | `cor_var_select_coverage`, `exists_varSelect_sureScreening_witness`, `SharedTrunkNet` (`Figures 1 & 3`), group LASSO sparsity/convexity, empirical and population Riesz loss decompositions, TMLE expansion, and RieszNet Hypotheses 1–2 |
| `Papers.arxiv_2607_03351.SemiparametricPaths` | Appendix B | DQM paths, tangent sets, efficient influence function (`Definition` / `def-eif`), bounded score spaces |
| `Papers.arxiv_2607_03351.TiltedPaths` | Appendix B | Linearly tilted parametric submodels (`lem: def of paths`), regularity, and `L^2` conditional bounds |
| `Papers.arxiv_2607_03351.EfficientInfluenceFunction` | Appendix B | Pathwise derivative along tilted submodels and `thm_eif` / `thm_eif_of_boundedTiltModel_subset` |
| `Papers.arxiv_2607_03351.SemiparametricEfficiency` | Appendix B | `boundedTiltModel`, full tangent space closure, `hasPathwiseDerivativeAt_boundedTiltModel_aux`, and `isCanonicalGradientAt_boundedTiltModel_autoDMLFunctional` |
