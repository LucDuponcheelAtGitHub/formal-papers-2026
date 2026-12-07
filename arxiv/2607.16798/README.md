# Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Giovanni Fasano, Christian Piermarini, and Massimo Roma**, *Benchmarking Optimization
> Algorithms with Quality Profiles and Test Set Profiles*, `arXiv:2607.16798` (`math.OC`),
> July 2026.

## Formalization Notes

1. **Lemma 2.4 (`QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 2, lines 408–416)**
   - **Standard choice ($f_L^{(p)} = \min_{s \in \mathcal{S}} f_s^{(p)}(x^\ast)$)**: Under the Section 2 choice $f_L^{(p)} = \min_{s \in \mathcal{S}} f_s^{(p)}(x^\ast)$ (line 330) and Eq. (2.2) ($f_s^{(p)}(x^\ast) \le f^{(p)}(x_0^{(p)})$, line 336, cited in the proof on line 415), the literal Lemma 2.4 assumption $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$ already implies $f_L^{(p)} < f^{(p)}(x_0^{(p)})$. `Papers.arxiv_2607_16798.weakQualityProfile_eq_one_of_ge_thresholdRatio_minSolverObj` formalizes Lemma 2.4 directly from $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$, Eq. (2.2), and solver completeness on $\mathcal{P}$.
   - **Solver failures and exogenous $f_L^{(p)}$**: When solvers may fail on some problems in $\mathcal{P}$, $Q_s(\tau)$ equals the solver's success rate $|\mathcal{P}_s|/|\mathcal{P}|$ for $\tau \ge \tau_M$ (`Papers.arxiv_2607_16798.weakQualityProfile_eq_successRate_of_ge_thresholdRatio`). Moreover, for exogenous reference values $f_L^{(p)}$ exceeding $f^{(p)}(x_0^{(p)})$ (cf. items 2–3 on line 326–328), dividing $f_s^{(p)}(x^\ast) - f_L^{(p)} \le \tau (f^{(p)}(x_0^{(p)}) - f_L^{(p)})$ by the negative denominator $f^{(p)}(x_0^{(p)}) - f_L^{(p)}$ reverses the inequality, so $\tau \ge \tau_M$ does not imply $Q_s(\tau) = 1$. Both `Papers.arxiv_2607_16798.counterexample_lem3_negative_gap` ($|\mathcal{S}| = 1$) and `Papers.arxiv_2607_16798.counterexample_lem3_negative_gap_two_solvers` ($|\mathcal{S}| = 2 \ge 2$) verify this failure, while `Papers.arxiv_2607_16798.weakQualityProfile_eq_one_of_ge_thresholdRatio` formalizes the general-$f_L^{(p)}$ theorem under $f_L^{(p)} < f^{(p)}(x_0^{(p)})$ and solver completeness.

2. **Base-10 Logarithmic Accuracy Bounds (`QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 2.1, lines 480–490)**
   - `Papers.arxiv_2607_16798.relative_absolute_log10_accuracy_bound` and `Papers.arxiv_2607_16798.log10_accuracy_digits_bound` preserve the source paper's non-strict upper bound $f_s^{(p)}(x^\ast) \le f^{(p)}(x_0^{(p)})$ (line 481) and assume the strict lower bound $f_L^{(p)} < f_s^{(p)}(x^\ast)$ to keep the argument of `Real.logb 10` strictly positive (guarding Lean's totalization $\log_{10}(0) = 0$).

3. **Pairwise Separation Integral in Eq. (2.5) (`QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 2, Observation 2.10, lines 842–860)**
   - Analogous to footnote 2 (line 500) writing $[Q_s(\tau)]^{r_2}$ as shorthand for $[Q_s(\tau^{r_1})]^{r_2}$, line 851 defines $\phi_2[Q_s(\tau)]$ as $\phi_2(Q_s(\phi_1(\tau)))$ and Eq. (2.5) (lines 855–856) optimizes over $(\phi_1, \phi_2)$ using that shorthand. `Papers.arxiv_2607_16798.pairwiseSeparationIntegral` formalizes the full $(\phi_1, \phi_2)$ integrand $\bigl(\phi_2(Q_s(\phi_1(\tau))) - \phi_2(Q_t(\phi_1(\tau)))\bigr)^2$.

4. **Monotone Descent Inequality Direction in Section 3 (`QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 3, line 916)**
   - In Section 3, Eq. (3.2) (line 904–905) imposes the Armijo-type sufficient decrease condition $f(x_{k+1}) = f(x_k - \alpha_k \nabla_s f(x_k)) \le f(x_k) - \eta \alpha_k \|\nabla_s f(x_k)\|^2$ with $0 < \eta < 1$ and $\alpha_k > 0$, which yields nonincreasing objective values $f(x_0) \ge f(x_1) \ge \cdots$ (and strict decrease $f(x_{k+1}) < f(x_k)$ whenever $\nabla_s f(x_k) \neq 0$). On line 916, the inequality signs are printed in the opposite direction ($f(x_0) < f(x_1) < \cdots$). `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_le` and `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_lt` in `Papers/arxiv_2607_16798/DerivativeFree.lean` formalize the descending inequalities $f(x_{k+1}) \le f(x_k)$ and $f(x_{k+1}) < f(x_k)$.

## Source & Attribution

- **Title**: *Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles*
- **Author(s)**: G. Fasano, C. Piermarini, M. Roma
- **Copyright**: Copyright © 2026 G. Fasano, C. Piermarini, M. Roma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16798 (`arXiv:2607.16798v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, and observation across Sections 1–5 of the
compiled source `QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`
(`arXiv:2607.16798`) is formalized inside `namespace Papers.arxiv_2607_16798` on canonical shared
carriers (`PaperLib.Optimization.FirstOrder.QualityProfile`,
`PaperLib.Statistics.Resampling.Bootstrap`,
`PaperLib.Probability.Concentration.MartingaleBernstein`, and `Mathlib`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Lemma 2.4 (lines 408–416)**: Under $f_L^{(p)} = \min_{s \in \mathcal{S}} f_s^{(p)}(x^\ast)$
   and Eq. (2.2), `weakQualityProfile_eq_one_of_ge_thresholdRatio_minSolverObj` derives the result
   directly from $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$ and solver completeness; for general
   exogenous reference values $f_L^{(p)}$, `weakQualityProfile_eq_one_of_ge_thresholdRatio` uses
   $f_L^{(p)} < f^{(p)}(x_0^{(p)})$ (see `## Formalization Notes`).
2. **Numerical experiments and figures**: The empirical CUTEst solver runs, MATLAB plotting
   scripts, and simulated bootstrap plots in Sections 2.2, 3.1, and 4 (Figures 1–21 and Tables
   1–2) are computational benchmarks rather than mathematical theorems; their underlying
   analytical properties (monotone budget scaling, sample-size variance scaling $1/|\mathcal{P}|$,
   and finite benchmark evaluations) are proved in full.

## Module Overview & Source Correspondence

| Source section & item | Module (`Papers/arxiv_2607_16798/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Eq. (2.1), Definition 2.1, lines 321–370) | `QualityProfiles.lean` | `weakQualityProfile`, `strongQualityProfile`, `minSolverObj_ref_properties`, `scaledMinSolverObj_ref_lt_best`, `meanSolverObj_between_min_and_max`, `weakQualityProfile_bounds`, `weakQualityProfile_zero_characterization`, `weakQualityProfile_one_eq_one_of_all_solved`, `weakQualityProfile_one_lt_one_of_failure` |
| Section 2 (Lemmas 2.2–2.4, lines 374–416) | `QualityProfiles.lean` | `weakQualityProfile_affine_invariant`, `strongQualityProfile_affine_invariant`, `weakQualityProfile_monotoneOn_unit`, `strongQualityProfile_monotoneOn_unit`, `thresholdRatio`, `weakQualityProfile_eq_one_of_ge_thresholdRatio`, `weakQualityProfile_eq_one_of_ge_thresholdRatio_minSolverObj`, `weakQualityProfile_eq_successRate_of_ge_thresholdRatio`, `counterexample_lem3_negative_gap`, `counterexample_lem3_negative_gap_two_solvers` |
| Section 2 (Observation 2.5, Eq. (2.3), Lemma 2.6, lines 417–467) | `QualityProfiles.lean` | `scaledQualityProfilePaper`, `scaledQualityProfile_r1_compression_expansion`, `scaledQualityProfile_r2_compression_expansion`, `midpoint_abscissa_scaling_r1_five`, `midpoint_ordinate_scaling_r2_six`, `scaledQualityProfile_subinterval_ranking_invariant`, `scaledQualityProfile_unit_ranking_invariant`, `scaledQualityProfile_finset_unit_ranking_invariant` |
| Section 2.1 (Lemma 2.7, Observation 2.8, lines 471–543) | `QualityProfiles.lean` | `relative_absolute_log10_accuracy_bound`, `log10_accuracy_digits_bound`, `weakQualityProfile_solver_set_independent`, `weakQualityProfile_depends_on_reference_solvers`, `qualityProfile_dataProfile_precision_match` |
| Section 2 (Observations 2.9–2.10, Eq. (2.5), lines 829–860) | `QualityProfiles.lean` | `areaUnderQualityProfile`, `areaUnderQualityProfile_bounds`, `areaUnderQualityProfile_mono`, `areaUnderQualityProfile_one_one_closed_form`, `reparamQualityProfilePaper`, `reparamQualityProfile_unit_bijection_properties`, `pairwiseSeparationIntegral`, `pairwiseSeparationIntegral_nonneg`, `pairwiseSeparationIntegral_sum_symm`, `pairwiseSeparationIntegral_eq_zero_of_eq` |
| Section 3 (Eqs. (3.1)–(3.3), lines 863–920, 1128–1131) | `DerivativeFree.lean` | `simplexEdgeMatrix`, `simplexRadius`, `simplexGradient`, `simplexGradient_linear`, `norm_gradient_sub_simplexGradient_le`, `norm_gradient_sub_simplexGradient_le_linear`, `ArmijoSimplexDecrease`, `ArmijoSimplexDecrease.obj_le`, `ArmijoSimplexDecrease.obj_lt`, `armijoSimplexDecrease_telescope`, `armijoSimplexDecrease_min_sq_le`, `budgetIterations`, `budgetQualityProfile_mono`, `simplexGradient_fin2_witness` |
| Section 4 (lines 1267–1394) & Section 5 (Eq. (5.1), lines 1429–1432) | `TestSetProfiles.lean` | `indexedQualityProfile`, `indexedScaledQualityProfile`, `testSetProfile`, `testSetProfile_nonneg`, `testSetProfile_eq_zero_of_const`, `testSetProfile_eq_zero_at_one_of_all_solved`, `testSetProfile_eq_zero_at_zero_of_none_optimal`, `integral_bootstrap_indexedQualityProfile`, `variance_bootstrap_indexedQualityProfile`, `variance_bootstrap_indexedQualityProfile_le_quarter_div`, `variance_bootstrap_indexedQualityProfile_antitone_card`, `variance_bootstrap_indexedQualityProfile_lt_iff`, `measureReal_bootstrap_indexedQualityProfile_tail_le`, `stochasticQualityProfile`, `integral_stochasticQualityProfile_gaussian`, `stochasticQualityProfile_gaussian_witness`, `testSetProfile_fin2_witness` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_16798'`
- `lake exe axioms --module 'Papers.arxiv_2607_16798'`
