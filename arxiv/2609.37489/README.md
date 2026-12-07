# Two-Stage Stochastic Facility Location with Endogenous Demand Learning (`arXiv:2609.37489v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mahbod Abtahi, Hamed Rahimian, and Amin
Khademi, *A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`arXiv:2609.37489v1`).

## Formalization Notes

Formalization notes on compiled LaTeX statements and proofs in Mahbod Abtahi, Hamed Rahimian, and
Amin Khademi, *A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`main_IJOC.tex`, `arXiv:2609.37489v1`, math.OC, submitted
2026-09-27).

1. **Nonnegativity and affine offset in second-stage recourse (`lem: affine_cost_j`,
   `main_IJOC.tex:1625-1642`; `prop: recourse_j`, `main_IJOC.tex:325-351`)**:
   - *Discrepancy*: `lem: affine_cost_j` states
     `R(x, \xi) = \max_{k=0}^{|\mathcal{I}|} \{a_k(x) + c_k \xi\}` for arbitrary fixed `x` and
     `\xi`, omitting the feasibility assumptions `\xi \ge 0` and `D_i x_i \ge 0`. In the
     customer-`j` recourse LP (from Equation (2)), `y_i \ge 0`, `s \ge 0`, and
     `\sum_i y_i + s = \xi` force `\xi \ge 0`; when `\xi < 0`, the primal recourse LP is
     infeasible (`recourseCostTop = \top`), whereas `recourseMaxAffine` evaluates to a finite
     number. Correspondingly, `prop: recourse_j` evaluates `\mathbb{E}_{\xi_j}[R_j(x, \xi_j)]`
     under `\xi \sim \mathrm{N}(\mu, \Sigma_n)` (whose support includes negative demands) by
     integrating the max-affine form rather than the constrained LP, and describes
     `g_{ij}(x) = \hat{\xi}_{\pi(i)j}(x) - \mu_j` as linear in `x` rather than affine in `x`
     (owing to the `-\mu_j` shift).
   - *Lean counterexample*: `Papers.arxiv_2609_37489.recourseLP_infeasible_neg_demand_counterexample`
     (`Papers/arxiv_2609_37489/Recourse.lean:433`).
   - *Repaired formalizations*: `recourseCost_eq_recourseMaxAffine` and
     `recourseCost_eq_recourseMaxAffine_of_perm` (explicitly assuming `0 \le \xi` and
     `\forall i, 0 \le D i * x i`), `facilityLocationLearningObj_eq_abstractObj`,
     `facilityLocationLearningObj_perm_eq_abstractObj`, and `isAffine_recourseThreshold_sub`
     (`Papers/arxiv_2609_37489/Recourse.lean`).

2. **Missing positivity hypothesis `0 < d` in `lem:char-g` part (iii) (`main_IJOC.tex:505`)**:
   - *Discrepancy*: Part (iii) of Lemma 1 states that `\varphi'` has a unique root
     `n_{\min} \in (0, \infty)` on `[0, \infty)` if and only if `d < d_0`, omitting the condition
     `0 < d` (which is used in the proof at `main_IJOC.tex:528` and explicitly stated in `lem:min-g`
     part (ii)). When `d \le 0`, `\varphi'(n) = d + h'(n) A(n) < 0` for all `n \ge 0`, so `\varphi'`
     has no root on `[0, \infty)`.
   - *Lean counterexample*: `Papers.arxiv_2609_37489.lem_char_g_nonpos_d_counterexample`
     (`Papers/arxiv_2609_37489/Subproblem.lean:621`).
   - *Repaired formalization*: `subproblem_existsUnique_root_iff` establishing the equivalence under
     `0 < d \land d < d_0` (`Papers/arxiv_2609_37489/Subproblem.lean:516`).

3. **Boundary case `d = d_0`, interior `C^2` and positive-curvature requirement in `cor:min-g`
   (`main_IJOC.tex:553-563`) and `thm:cs_min` (`main_IJOC.tex:443-449, 460-469`), and sign note
   in `lem:g-signs` (`main_IJOC.tex:593-598`)**:
   - *Discrepancy*: `cor:min-g` asserts that if `n^* = 0` is the global minimizer of `\varphi` over
     `[0, \infty)`, then `\varphi'(0) > 0` and `\varphi` satisfies local linear growth around
     `n^* = 0`. At the threshold `d = d_0`, `n^* = 0` remains the unique global minimizer of
     `\varphi` on `[0, \infty)` (`lem:min-g` part (i)), yet `\varphi'(0) = d - d_0 = 0` and local
     linear growth fails. For an interior minimizer `n^* = n_{\min} > 0`, both
     `\varphi''(n_{\min}) > 0` in `cor:min-g` and the implicit-function differentiability of
     `n^*(\theta)` in `thm:cs_min` (`main_IJOC.tex:443-449, 460-469`) require `C^2` regularity of
     `h` near `n^*` together with `h''(n^*; \sigma) > 0` or `\exists i, g_i(x_0) \ne 0` (Assumption
     1 only imposes `C^1` smoothness and strict convexity). Even for the jointly `C^\infty`
     intended-domain function `flatLearningStdDev(n, \sigma) = \sigma (1 + (n^2 + 2n + 3) e^{-n})`
     with `g = 0`, `\varphi''(1) = 0`, quadratic growth fails at `n_{\min} = 1`, and `n^*(\theta)`
     fails differentiability in both `d` and `\sigma`. By contrast, global monotonicity
     (`strictAntiOn_nStar_d`, `strictMonoOn_nStar_sigma`, `strictMonoOn_value_d`,
     `strictMonoOn_value_sigma`) and the value-function derivatives in `thm:cs_value`
     (`hasDerivAt_valueStar_d_and_pos`, `hasDerivAt_valueStar_sigma_and_pos`) hold under
     Assumption 1 (`IsLearningStdDev`) and Assumption 2 (`IsLocalRegularAt`) alone. (Separately,
     the proof of `lem:g-signs` at `main_IJOC.tex:593-598` writes `g_i(x)` instead of `g_i(x)^2`
     in the cross-derivative sum and remarks `g_i(x) \ge 0`; with the exact `g_i(x)^2` factor,
     the statement of `lem:g-signs` holds without restricting the sign of `g_i(x)`.)
   - *Lean counterexamples*: `Papers.arxiv_2609_37489.cor_min_g_boundary_d0_counterexample`
     (`Papers/arxiv_2609_37489/Subproblem.lean:714`),
     `Papers.arxiv_2609_37489.cor_min_g_flat_curvature_counterexample`
     (`Papers/arxiv_2609_37489/Subproblem.lean:1109`), and
     `Papers.arxiv_2609_37489.thm_cs_min_flat_nondiff_counterexample`
     (`Papers/arxiv_2609_37489/ComparativeStaticsWitnesses.lean:480`).
   - *Repaired formalizations*: `subproblem_zero_min_linearGrowth` (`d_0 < d`),
     `subproblem_root_min_quadraticGrowth`, `hasDerivWithinAt_derivSigma_n`, and
     `derivWithin_derivSigma_n_neg` (`Papers/arxiv_2609_37489/Subproblem.lean:750, 778, 1315,
     1358`), together with `strictMonoOn_nStar_sigma`, `hasDerivAt_nStar_d_and_neg`,
     `hasDerivAt_valueStar_d_and_pos`, `hasDerivAt_nStar_sigma_and_pos`, and
     `hasDerivAt_valueStar_sigma_and_pos` (`Papers/arxiv_2609_37489/ComparativeStatics.lean:439,
     659, 720, 934, 1087`).

4. **O-minimal definability under Assumption 1 (`lem:KL`, `main_IJOC.tex:2157-2164`) and
   nonconvexity of `F_M(x, \cdot)` (`eq: n_step`, `main_IJOC.tex:683`)**:
   - *Discrepancy*: `lem:KL` asserts that `F`, `F_M`, and `S_M` are tame (definable in an
     o-minimal structure) and KL functions under Assumption 1 (`assum:properties`). However,
     Assumption 1 allows non-tame oscillating functions such as
     `h(n; \sigma) = \sigma (1 + (n + 10)^{-1} + \frac{1}{100}\sin(n) / (n + 10)^3)`, for which
     none of `F(0, \cdot)`, `F_M(0, \cdot)`, or `S_M(0, \cdot)` is definable in any o-minimal
     structure over `(\mathbb{R}, +, \cdot)`. Assuming the sharp definability repair that each
     `n_j \mapsto h_j(n_j; \sigma_j)` is definable on `[0, b]` in an o-minimal structure `D` (any
     geometric `D` for `F_M` and `S_M`, and any `D` expanding `Real.restrictedAnalyticFamily`,
     such as `\mathbb{R}_{\mathrm{an}, D, \mathrm{inv}, (\cdot)^{1/k}}`
     [`Real.anDivOMinimalStructure`], for `F`), all three objectives are genuinely `D`-definable
     and `IsSubdiffKLFun` (both fixed-`x` and jointly in `(x, n)`), using only standard Lean
     axioms. In addition, Section 5 (`eq: n_step`, `main_IJOC.tex:683`) requires
     `Q(x, \cdot; M) = F_M(x, \cdot)` to be convex in `n` for every `x` and `M`; when some Gaussian
     sample realization satisfies `\zeta^t < 0`, `F_M(x, \cdot)` need not be convex in `n`.
   - *Lean counterexamples*: `Papers.arxiv_2609_37489.lem_KL_not_definable_counterexample`
     (`Papers/arxiv_2609_37489/KLAndDefinability.lean:416`) and
     `Papers.arxiv_2609_37489.saaObj_not_convexOn_n_counterexample`
     (`Papers/arxiv_2609_37489/KLAndDefinability.lean:476`).
   - *Repaired formalizations*:
     - General `D`-definable `lem:KL` (`Papers/arxiv_2609_37489/DefinableObjectives.lean`):
       `isDefinableEReal_saaObj`, `isSubdiffKLFun_saaObj`, `isSubdiffKLFun_saaObj_joint`,
       `isSubdiffKLFun_saaObj_joint_of_finite` (`745, 761, 779, 798`);
       `isDefinableEReal_pwlObj`, `isSubdiffKLFun_pwlObj`, `isSubdiffKLFun_pwlObj_joint`,
       `isSubdiffKLFun_pwlObj_joint_of_finite` (`817, 833, 851, 870`); and
       `isDefinableEReal_abstractObj`, `isSubdiffKLFun_abstractObj`,
       `isSubdiffKLFun_abstractObj_of_isLearningStdDev`, `isSubdiffKLFun_abstractObj_anDiv`,
       `isSubdiffKLFun_abstractObj_joint`, `isSubdiffKLFun_abstractObj_joint_of_isLearningStdDev`,
       `isSubdiffKLFun_abstractObj_joint_anDiv`, `isSubdiffKLFun_abstractObj_joint_benchmark`
       (`889, 907, 925, 941, 956, 1001, 1017, 1032`).
     - Semialgebraic / quadratic-growth `benchmarkStdDev` specializations
       (`Papers/arxiv_2609_37489/KLAndDefinability.lean`): `isSubdiffKLFun_saaObj_benchmark`,
       `isSubdiffKLFun_pwlObj_benchmark`, `hasQuadraticGrowthAt_abstractObj_benchmark`, and
       `isSubdiffKLFun_abstractObj_benchmark` (`617, 646, 1069, 1234`).

5. **Stepsize bounds in `lem:convergence` and `thm:min_convergence` (`main_IJOC.tex:682, 732-736,
   2201-2205`) and boundary/regularity notes in `thm:saa_stationary_consistency`**:
   - *Discrepancy*: `lem:convergence` assumes only `\lambda_k > 0` (`main_IJOC.tex:682`), omitting
     uniform positive lower and upper bounds `0 < \lambda_{\min} \le \lambda_k \le \lambda_{\max}`
     (used at `main_IJOC.tex:2221, 2340`). Correspondingly, `thm:min_convergence`
     (`main_IJOC.tex:732-736`, whose proof at `main_IJOC.tex:2351` directly invokes
     `lem:convergence`) asserts convergence to a local minimum under `{n^k}` convergence and
     `assum:stability` without an upper stepsize bound. When `\lambda_k \to \infty`, proximal BCD
     iterates for `benchmarkStdDev` on `X = \{0\}` can satisfy `IsLocalStableAt` and converge to
     an interior non-critical point failing blockwise local optimality. (In the proofs of
     `thm:min_convergence` at `main_IJOC.tex:2359` and `thm:saa_stationary_consistency` at
     `main_IJOC.tex:2546`, the boundary cases `n^*_j = b` and `d_j = d_0` and the strict convexity
     argument on compact `[0, b]^k \setminus B_\eta(n^*)` are handled directly without assuming
     `C^2` quadratic growth on `F`.)
   - *Lean counterexamples*: `Papers.arxiv_2609_37489.lem_convergence_unbounded_stepsize_counterexample`
     (`Papers/arxiv_2609_37489/Convergence.lean:533`) and
     `Papers.arxiv_2609_37489.thm_min_convergence_unbounded_stepsize_counterexample`
     (`Papers/arxiv_2609_37489/Convergence.lean:555`).
   - *Repaired formalizations*: `proximalBCD_tendsto_critical`,
     `proximalBCD_tendsto_critical_abstractObj_benchmark`,
     `proximalBCD_tendsto_critical_abstractObj_of_isDefinable`,
     `proximalBCD_tendsto_critical_saaObj_of_isDefinable`, `thm_min_convergence`,
     `thm_min_convergence_benchmark`, `thm_min_convergence_of_isDefinable`,
     `thm_min_convergence_SAA_benchmark_ae`, `thm_min_convergence_SAA_of_isDefinable_ae`
     (`Papers/arxiv_2609_37489/Convergence.lean:632, 711, 739, 766, 942, 990, 1038, 1210, 1276`),
     and `thm_saa_stationary_consistency` (`Papers/arxiv_2609_37489/SAAConsistency.lean:626`).

## Source & Attribution

- **Title**: *A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
- **Author(s)**: Mahbod Abtahi, Hamed Rahimian, Amin Khademi
- **Copyright**: Copyright © 2026 Mahbod Abtahi, Hamed Rahimian, Amin Khademi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37489 (`arXiv:2609.37489v1`, math.OC, submitted 2026-09-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, lemmas, corollaries, and main theorems (Sections 3–5 and
Appendices EC.1–EC.2 of `main_IJOC.tex`) are proved with zero
`sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the root
module [`Papers.arxiv_2609_37489`](Papers/arxiv_2609_37489/). No custom axioms or external
unproved pillars are assumed.

The empirical runtime benchmarks and computational plots in Section 6 (Tables and Figures comparing
Python/Gurobi/Knitro runs on Holmberg instances `p41`, `p51`, and `p56`) are outside the scope of
deductive verification; the algebraic performance metrics (`valueOfLearning`, `algGap`) and the
benchmark learning function (`benchmarkStdDev`, `\sigma / \sqrt{1 + \omega n}`) are formalized and
used in joint intended-domain witnesses across the comparative statics, convergence, PWLA, and SAA
consistency theorems.

Discrepancies identified between compiled statements and their exact hypotheses—together with
Lean counterexamples on genuine carriers and sharp amended versions—are recorded in
`## Formalization Notes`.

## Module Overview

| File | Source sections / labels | Main formalized results |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2609_37489/Defs.lean) | Eq. (1), Eq. (2), `assum:properties`, `prop: recourse_j`, `eq: abstract_model`, `assum:regularity`, `assum:stability`, `alg:bcd`, `eq: abstract_SAA`, `eq: pwl`, `def: quadratic_growth`, `def:local_min`, `eq: VoL` | `normalLoss`, `facilitySet`, `learningBox`, `recourseCost`, `IsLearningStdDev`, `benchmarkStdDev`, `abstractObj`, `customerSubproblemObj`, `HasQuadraticGrowthAt`, `IsBlockwiseLocalMin`, `blockStationarySet`, `IsLocalRegularAt`, `IsLocalStableAt`, `IsProximalBCDSeq`, `saaObj`, `pwlInterp`, `pwlObj`, `valueOfLearning`, `algGap` |
| [Recourse.lean](Papers/arxiv_2609_37489/Recourse.lean) | `lem: affine_cost_j`, `prop: piecewise_cost_j`, `lem:2`, `prop: recourse_j`, `prop:convexity_x`, `prop:convexity_n`, `lem:SAA`, `lem:SAA_phi` | LP duality & max-affine recourse (`recourseCost_eq_recourseMaxAffine_of_perm`), Gaussian expectation reformulation (`facilityLocationLearningObj_perm_eq_abstractObj`), blockwise convexity (`convexOn_abstractObj_x`), strict convexity (`strictConvexOn_abstractObj_n`), SAA/PDF identities (`normalLoss_eq_integral_max`, `gaussianPDFReal_eq_integral_indicator_mul`) |
| [Subproblem.lean](Papers/arxiv_2609_37489/Subproblem.lean) | `lem:char-g`, `lem:min-g`, `cor:min-g`, `lem:g-signs` | First/second derivatives of `customerSubproblemObj`, uniqueness & characterization of interior roots (`subproblem_existsUnique_root_iff`), global minimizers, linear/quadratic growth (`subproblem_zero_min_linearGrowth`, `subproblem_root_min_quadraticGrowth`), partial derivative signs in `\sigma` and `(n, \sigma)` |
| [ComparativeStatics.lean](Papers/arxiv_2609_37489/ComparativeStatics.lean) | `sec: comparativestatics`, `thm:cs_min`, `thm:cs_value` | Global & local monotonicity, Assumption-1 envelope derivatives (`hasDerivAt_valueStar_d_and_pos`, `hasDerivAt_valueStar_sigma_and_pos`), and implicit-function derivatives `hasDerivAt_nStar_d_and_neg`, `hasDerivAt_nStar_sigma_and_pos` |
| [ComparativeStaticsWitnesses.lean](Papers/arxiv_2609_37489/ComparativeStaticsWitnesses.lean) | `thm:cs_min`, `thm:cs_value` | Joint `benchmarkStdDev` non-vacuity witnesses (`benchmark_isLocalRegularAt_witness`, `benchmark_sigma_isLocalRegularAt_witness`) and flat-curvature non-differentiability counterexample (`thm_cs_min_flat_nondiff_counterexample`) |
| [DefinableObjectives.lean](Papers/arxiv_2609_37489/DefinableObjectives.lean) | `lem:KL` | Real-analyticity `analyticOnNhd_normalLoss`, general `D`-definability and fixed-`x` / joint `(x, n)` KL regularity for `F_M`, `S_M` (arbitrary `D`) and `F` (any `D` expanding `Real.restrictedAnalyticFamily`, including `Real.anDivOMinimalStructure`) (`isSubdiffKLFun_saaObj*`, `isSubdiffKLFun_pwlObj*`, `isSubdiffKLFun_abstractObj*`) |
| [KLAndDefinability.lean](Papers/arxiv_2609_37489/KLAndDefinability.lean) | `lem:KL`, `eq: n_step` | Non-definability counterexample (`lem_KL_not_definable_counterexample`), `F_M` nonconvexity witness (`saaObj_not_convexOn_n_counterexample`), semialgebraic / quadratic-growth KL proofs for `benchmarkStdDev` (`isSubdiffKLFun_saaObj_benchmark`, `isSubdiffKLFun_pwlObj_benchmark`, `isSubdiffKLFun_abstractObj_benchmark`) |
| [Convergence.lean](Papers/arxiv_2609_37489/Convergence.lean) | `lem:sifficient_decrease`, `lem:convergence`, `rem:stability`, `thm:min_convergence`, `thm:min_convergence_SAA` | Descent (`proximalBCD_sufficient_decrease`), stepsize counterexample, critical-point convergence (`proximalBCD_tendsto_critical`, `proximalBCD_tendsto_critical_{abstractObj,saaObj}_of_isDefinable`), local stability (`isLocalStableAt_of_unique_argmin`), and local-minimum convergence (`thm_min_convergence`, `thm_min_convergence_of_isDefinable`, `thm_min_convergence_benchmark`, `thm_min_convergence_SAA_of_isDefinable_ae`, `thm_min_convergence_SAA_ae`) |
| [PWLConsistency.lean](Papers/arxiv_2609_37489/PWLConsistency.lean) | `lem:uniform_convergence_PWL`, `thm:pwl_stationary_consistency` | Uniform PWLA error & convergence (`pwlObj_uniform_convergence`), closedness/compactness/nonemptiness of `S`, `sup_{p \in S_M} dist(p, S) \to 0`, Hausdorff convergence `d_H(S_M, S) \to 0` (`thm_pwl_stationary_consistency`), and joint witness |
| [SAALemmas.lean](Papers/arxiv_2609_37489/SAALemmas.lean) | `lem:uniform_convergence`, `lem:saa_subdiff_consistency` | A.s. uniform convergence (`saaObj_uniform_convergence_ae`, `saaObj_uniform_convergence_finite_ae`) and subdifferential consistency on `N(0, 1)^{\otimes \mathbb{N}}` (`saaObj_subdiff_consistency_subseq_ae`, `saaObj_subdiff_consistency_ae`) |
| [SAAConsistency.lean](Papers/arxiv_2609_37489/SAAConsistency.lean) | `thm:saa_stationary_consistency` | Nonemptiness of `S_M`, `S`/`S_M` local-minimizer characterizations, a.s. subsequential convergence & `sup_{p \in S_M} dist(p, S) \to 0`, a.s. Hausdorff convergence `d_H(S_M, S) \to 0` (`thm_saa_stationary_consistency`), and joint `benchmarkStdDev` witness |
