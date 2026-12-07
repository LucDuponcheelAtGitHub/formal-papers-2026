# On the Universality of Simple Trust-Region Algorithms (`arXiv:2607.19647`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"* (`arXiv:2607.19647v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero unproved conjecture hypotheses.

## Formalization Notes

- **Author**: Clemens Sirotenko
- **Source**: `arXiv:2607.19647v1` (`arxiv_submission1.tex`)

None.

## Source & Attribution

- **Title**: *On the Universality of Simple Trust-Region Algorithms*
- **Author(s)**: Clemens Sirotenko
- **Copyright**: Copyright © 2026 Clemens Sirotenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19647 (`arXiv:2607.19647v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, standing assumption, algorithmic variant, lemma, theorem, corollary, and mathematical remark in `arxiv_submission1.tex` (Sections 1–5) is formalized in `namespace Papers.arxiv_2607_19647` over canonical real Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`, specializing to `[FiniteDimensional ℝ H]` strictly for the Moré–Sorensen compactness existence assertion and local uniform-continuity Hessian arguments where assumed in the paper). All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Reusable paper-independent trust-region subproblem theory—the Moré–Sorensen global optimality characterization for possibly indefinite symmetric operators on real Hilbert spaces, finite-dimensional closed-ball subproblem existence, Cauchy-point decrease, integral Taylor remainder bounds under Hölder-continuous Hessians, and coercive continuous linear operator inverses—is formalized in `PaperLib.Optimization.TrustRegion.IndefiniteSubproblem`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `PaperLib/Optimization/TrustRegion/IndefiniteSubproblem.lean` | Reusable indefinite trust-region subproblem KKT characterization (`Optimization.IsSymmBallKKT`, `Optimization.isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT`), finite-dimensional subproblem existence, Cauchy decrease, Hölder Taylor remainders, and coercive operator inverses. |
| `Papers/arxiv_2607_19647/Algorithm.lean` | Sections 1–2: parameterized quadratic trust-region framework (`IsTRFrameworkTrajectory`), inexact basic trust-region (`IsBasicTRTrajectory`, Variant I) and exact UniCAT (`IsUniCATTrajectory`, Variant II) trajectories, `NonconvexAssumptions`, `BoundedHessian`, `ConvexAssumptions`, model-approximation bounds, subproblem characterization, Cauchy decrease, well-definedness, infinite successful-iteration lemmas, and general successful/unsuccessful iteration relation. |
| `Papers/arxiv_2607_19647/AbstractConvex.lean` | Section 3: function-gap model-decrease inequality (`convex_model_decrease_alpha`) under `ν`-Hölder continuous Hessians and the abstract convex complexity mechanism (`cvx_abstract_thm_lower_bound_radii`, `successful_rate_abstract`, `main_abstract_convex_result`). |
| `Papers/arxiv_2607_19647/BasicTR.lean` | Section 4: `O(ε^{-2})` nonconvex stationarity complexity (`tr_nonconvex_complexity`), small-radius acceptance (`small_radi_accepted_ver1`), universal `O(ε^{-1/(1+ν)})` convex complexity (`tr_convex_complexity_explicit`, `tr_convex_complexity`), and local Q-superlinear and order-`(1 + ν)` convergence (`tr_local_fast_convergence_merely_c2`, `tr_local_fast_convergence`, `tr_fast_convergence_strong_convex`) for the inexact basic trust-region method. |
| `Papers/arxiv_2607_19647/UniCAT.lean` | Section 5: trial-point gradient control (`cat_gradient_control`), nonconvex radius lower bounds (`cat_nonconvex_radius_lower_bound`), optimal universal `O(ε^{-(2+ν)/(1+ν)})` nonconvex complexity (`cat_nonconvex_complexity`), convex small-radius acceptance (`cat_small_radii_accepted`), universal `O(ε^{-1/(1+ν)})` convex complexity (`cat_convex_complexity_explicit`, `cat_convex_complexity`), and local Q-superlinear and order-`(1 + ν)` convergence (`tr_local_fast_convergence_cat_merely_c2`, `tr_local_fast_convergence_cat`, `cat_fast_convergence_strong_convex`) for exact UniCAT. |
| `Papers/arxiv_2607_19647/Instances.lean` | Gradient-based fractional Cauchy decrease obstruction when `α ≠ 1` (`gradient_fcd_iff_alpha_eq_one`), constructive finite-dimensional trajectory builders (`exists_inexact_basicTRTrajectory`, `exists_uniCATTrajectory`), and non-quadratic two-dimensional strongly convex and nonconvex witnesses (`cosPerturbedStrongConvex`, `cosPerturbedNonconvex`) with end-to-end instantiations across all `ν ∈ [0, 1]`. |
| `Papers/arxiv_2607_19647.lean` | Top-level umbrella module re-exporting all five paper modules. |

## Main Results & Source Correspondence

| Source item (`arxiv_submission1.tex`) | Lean declaration(s) |
|:--- |:--- |
| Algorithm 1 (Parameterized quadratic trust-region framework) | `IsTRParameters`, `IsTRFrameworkTrajectory`, `IsBasicTRTrajectory`, `IsUniCATTrajectory` |
| Assumptions 1–3 (Nonconvex regime, Boundedness of the Hessians, Convex regime) | `NonconvexAssumptions`, `BoundedHessian`, `ConvexAssumptions`, `boundedHessian_of_nu_eq_zero`, `hasLipschitzGrad_of_boundedHessian` |
| Lemma 1 (Model approximation) | `model_approximation_func`, `model_approximation_grad` |
| Theorem 1 (Characterization of the subproblems) | `global_solution_subproblem_iff`, `global_solution_subproblem_univ` |
| Lemma 2 (Cauchy decrease) | `normal_cauchy_decrease`, `predDecrease_min_ge_cauchy` |
| Lemma 3 (Well-definedness and monotonicity) | `well_definedness_basic`, `well_definedness_unicat` |
| Lemma 4 (Infinitely many successful iterations) | `infinite_successful_set_basic`, `infinite_successful_set_unicat` |
| Lemma 5 (General complexity bound) | `relation_successful_unsuccessful` |
| Lemma 6 & Remark 3 (Function-gap model-decrease property & testability) | `convex_model_decrease_alpha`, `gradient_fcd_holds_of_alpha_eq_one`, `gradient_fcd_obstruction_of_alpha_ne_one`, `gradient_fcd_iff_alpha_eq_one` |
| Theorem 2 (Abstract convex complexity theorem) | `main_abstract_convex_result` |
| Lemma 7 (Lower bound on the trust-region radii in the convex regime) | `cvx_abstract_thm_lower_bound_radii` |
| Lemma 8 (Rate on successful steps) | `successful_rate_abstract` |
| Theorem 3 (Nonconvex complexity, Variant I) | `tr_nonconvex_complexity`, `norm_gradient_kTRNcvx_le` |
| Lemma 9 (Small-radius acceptance, Variant I) | `small_radi_accepted_ver1` |
| Theorem 4 (Universal convex complexity, Variant I) | `tr_convex_complexity_explicit`, `tr_convex_complexity`, `tendsto_functionGap_zero_basic` |
| Theorem 5 & Remark 6 (Local fast convergence, Variant I) | `tr_local_fast_convergence_merely_c2`, `tr_local_fast_convergence`, `tr_local_fast_convergence_nonterminating` |
| Corollary 1 (Strong convexity, Variant I) | `tr_fast_convergence_strong_convex` |
| Lemma 10 (Trial-point gradient control, Variant II) | `cat_gradient_control` |
| Lemma 11 (Nonconvex radius lower bound, Variant II) | `cat_nonconvex_radius_lower_bound` |
| Theorem 6 (Universal nonconvex complexity, Variant II) | `cat_nonconvex_complexity`, `norm_gradient_le_at_kCATNcvx` |
| Lemma 12 (Small-radius acceptance, Variant II) | `cat_small_radii_accepted` |
| Theorem 7 (Universal convex complexity, Variant II) | `cat_convex_complexity_explicit`, `cat_convex_complexity`, `tendsto_functionGap_zero_cat` |
| Theorem 8 & Remark 9 (Local fast convergence, Variant II) | `tr_local_fast_convergence_cat_merely_c2`, `tr_local_fast_convergence_cat`, `tr_local_fast_convergence_cat_nonterminating`, `cat_fast_convergence_strong_convex` |
