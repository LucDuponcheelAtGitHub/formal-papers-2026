# Stable Evaluation of Derivatives for Barycentric and Continued Fraction Representations of Rational Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Tobin A. Driscoll and Yuxing Zhou:

* **Title**: *Stable evaluation of derivatives for barycentric and continued fraction representations of rational functions*
* **Authors**: Tobin A. Driscoll, Yuxing Zhou
* **Source**: `arXiv:2601.10667v2`, compiled TeX in `main.tex` (`\date{January 2026}`; provenance metadata in `Papers/arxiv_2601_10667/formalization.yaml`; DOI `10.1007/s40687-026-00655-6`). All line citations below refer to compiled `main.tex` prior to `\end{document}` (line 395).
* **Umbrella module**: `Papers.arxiv_2601_10667`
* **Namespace**: `Papers.arxiv_2601_10667` (every declaration in all six modules is isolated strictly inside `Papers.arxiv_2601_10667`).

## Source & Attribution

- **Title**: *Stable evaluation of derivatives for barycentric and continued fraction representations of rational functions*
- **Author(s)**: Tobin A. Driscoll, Yuxing Zhou
- **Copyright**: Copyright © 2026 Tobin A. Driscoll, Yuxing Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10667 (`arXiv:2601.10667v2`); DOI: https://doi.org/10.1007/s40687-026-00655-6; arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized scope**:
  * **Section 2 (, `main.tex` lines 65--175)**: Barycentric representation (with exact bridges to `Complex.barycentric*`), removable-singularity regularity (`ContDiffAt` across nodes), Schneider--Werner first-derivative formulas (off-node, nodal, and limit as $z \to z_j$), near-node subtractive cancellation analysis and double-sum formula, shifted representation $\tilde{N}/\tilde{D}$, higher-order Leibniz quotient recurrence, nearest-node pivot selection, executable Algorithm 1 (`baryDerivAlg` / `baryDerivAlgVec`), and exact agreement with `iteratedDeriv` of every order $m \ge 0$.
  * **Section 3 (, `main.tex` lines 177--270)**: Thiele continued fraction (TCF) representation, iterative weight construction and interpolation theorem (with exact bridges to `NumericalAnalysis.thieleFieldInvDiff` and `NumericalAnalysis.thieleConvergentEval`), generic tail-ordered (`cfTailEval`) and single-division (`cfOneDivEval`) continued fraction evaluators, TCF-to-generic embedding, Theorem 1 exact arithmetic equivalence, step-wise addition condition-number equality (`relAddCondNum`, bridged to `NumericalAnalysis.cancellationRatio` over `ℝ`), IEEE relative-rounding step bridges and forward/backward error analysis (`flCfTailEval`, `flCfOneDivEval`, bridged to `FloatingPoint.IsFloatRound` over `ℝ`), unified `theorem1_same_stability`, forward-mode higher derivatives, underflow rescaling invariance (`tcfAlgPairScaled`, `tcfDerivAlgScaled`), executable Algorithm 2 (`tcfDerivAlg` / `tcfDerivAlgVec`), and exact agreement with `iteratedDeriv`.
  * **Section 4 setup (, `main.tex` lines 272--319)**: Domains `[-1, 1]` and the unit circle, scaling wrapper, Table 1 and Table 2 test functions with smoothness/analyticity and complex singularity/pole-accumulation characterizations, max-norm normalization $\|f^{(m)}\|_\infty = 1$, uniform and near-node test grids $T_f$ (`± 10^{-16}, ..., ± 10^{-3}`), exact error functionals (`baryFormulaError`, `tcfFormulaError`, `swDerivEval`, `swFirstDerivError`), zero-error self-evaluation theorems, and concrete non-degenerate 3-node witnesses.
* **Out of scope**: Empirical Julia (`RationalFunctionApproximation.jl` / `Double64`) floating-point error measurements in Tables 3--4 (`main.tex` lines 321--357), the numerical error plots in Figures 1--3 (`main.tex` lines 99--105 and 363--375), and the Section 5 empirical discussion (, lines 378--384).

## Module Overview

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [BarycentricExpansion.lean](Papers/arxiv_2601_10667/BarycentricExpansion.lean) | Section 2 (`main.tex` lines 65--131) | `baryEval`, `baryExclNum`/`Den`, `baryShiftedNum`/`Den`, `contDiffAt_baryEval`, Schneider--Werner off-node/nodal/limit derivatives, near-node cancellation, double-sum formula, shifted first derivative, and `Complex.barycentric*` bridges |
| [BarycentricHigherDeriv.lean](Papers/arxiv_2601_10667/BarycentricHigherDeriv.lean) | Section 2 (`main.tex` lines 133--175) | Nearest-node selection `closestNodeIdx`, Leibniz quotient rule, shifted derivative recurrences, Algorithm 1 (`baryDerivAlg`), and exact `iteratedDeriv` correctness |
| [ThieleContinuedFraction.lean](Papers/arxiv_2601_10667/ThieleContinuedFraction.lean) | Section 3 (`main.tex` lines 177--230) | `tcfEval`, iterative weights `tcfCoeffsFromValues`, generic evaluators `cfTailEval` & `cfOneDivEval`, Theorem 1 exact ratio identity, repaired `cfGenericEval`, and `NumericalAnalysis.thiele*` bridges |
| [ThieleHigherDeriv.lean](Papers/arxiv_2601_10667/ThieleHigherDeriv.lean) | Section 3 (`main.tex` lines 233--270) | Forward-mode pair `tcfAlgPair`, smoothness `contDiffAt_tcfEval`, higher-order recurrences, underflow rescaling invariance (`tcfAlgPairScaled`, `tcfDerivAlgScaled`), Algorithm 2 (`tcfDerivAlg`), and exact off-node & nodal `iteratedDeriv` agreement |
| [ContinuedFractionStability.lean](Papers/arxiv_2601_10667/ContinuedFractionStability.lean) | Section 3 (`main.tex` lines 199--230) | IEEE rounding model `IsRelFloatRound`, addition condition number `relAddCondNum`, `FloatingPoint`/`cancellationRatio` bridges, Theorem 1 step-wise conditioning equality, step-wise `IsRelFloatRound` bridges, backward stability of `flCfTailEval` & `flCfOneDivEval`, and `theorem1_same_stability` |
| [TestFunctions.lean](Papers/arxiv_2601_10667/TestFunctions.lean) | Section 4 (`main.tex` lines 272--376) | Interval & unit-circle domains, Table 1 & Table 2 functions and singularities, `derivInfNorm`, test grids $T_f$, error functionals (`baryFormulaError`, `tcfFormulaError`, `swFirstDerivError`), and zero-error self-evaluation theorems |

## Source-to-Lean Correspondence

All declarations below are in `namespace Papers.arxiv_2601_10667`.

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Eq.  (lines 69--73): barycentric formula $r(z) = N(z)/D(z)$ and nodal interpolation | `baryNum`, `baryDen`, `baryEval`, `baryEval_support`, `baryEval_of_forall_ne`, `baryEval_eq_complex` | Exact |
| Eq.  (lines 75--80): Schneider--Werner off-node derivative formula | `hasDerivAt_baryEval_of_forall_ne`, `deriv_baryEval_eq_schneiderWerner`, `hasDerivAt_baryEval_of_ne_complex` | Exact |
| Eq.  (lines 80--85): excluded-node partial sums $N_j(z), D_j(z)$ | `baryExclNum`, `baryExclDen` | Exact |
| Near-node expansion of $r(z)$ (lines 86--91) | `baryEval_eq_split`, `baryEval_eq_factorized_split`, `baryEval_isBigO_sq_nhds`, `baryEval_isBigO_sq_nhds_const` | Exact |
| Expansion of $N'(z) - r(z) D'(z)$ (lines 92--96) | `deriv_baryNum_sub_baryEval_mul_deriv_baryDen_eq`, `exists_isBigO_bary_eq7` | Exact (v2 fixed v1 signs) |
| Eq.  (lines 107--111): double-sum first-derivative formula | `deriv_baryNum_mul_baryDen_sub_eq_double_sum`, `deriv_baryEval_eq_double_sum` | Exact |
| Shifted representation $\tilde{N}, \tilde{D}$, , and nodal limit/formula (lines 114--131) | `baryShiftedNum`, `baryShiftedDen`, `contDiffAt_baryEval`, `hasDerivAt_baryEval_eq_shifted_sw1`, `deriv_baryEval_eq_shifted_sw1`, `deriv_baryEval_support`, `tendsto_deriv_baryEval_support` | Exact |
| Eq.  (lines 133--137): Leibniz recurrence for $r^{(m)}(z)$ | `iteratedDeriv_eq_of_mul_eventuallyEq`, `iteratedDeriv_baryEval_eq_leibniz` | Exact |
| Eq.  (lines 138--142): shifted higher-derivative formulas | `iteratedDeriv_baryShiftedNum_eq`, `iteratedDeriv_baryShiftedDen_eq`, `iteratedDeriv_baryShiftedNum_self`, `iteratedDeriv_baryShiftedDen_self`, `iteratedDeriv_baryShiftedNum_eq_baryNum`, `iteratedDeriv_baryShiftedDen_eq_baryDen` | Exact |
| Algorithm 1 (, lines 145--175) | `closestNodeIdx`, `baryDerivAlg`, `baryDerivAlgVec`, `baryDerivAlg_eq_iteratedDeriv`, `baryDerivAlgVec_eq_iteratedDeriv`, `bary_higher_deriv_three_node_witness` | Exact (v2 fixed v1 `w_k` typo) |
| Eq.  (lines 180--184): Thiele continued fraction representation | `tcfTailEval`, `tcfEval`, `tcfEval_fin_three`, `tcfEval_eq_thieleConvergentEval` | Exact |
| Iterative TCF weight recurrence (lines 185--192) | `tcfCoeffsFromValues`, `tcfInnerSeq`, `tcfEval_tcfCoeffsFromValues_eq`, `tcfInnerSeq_eq_thieleFieldInvDiff`, `tcfCoeffsFromValues_eq_thieleFieldInvDiff` | Exact |
| Eq.  (lines 194--198): generic continued fraction expression | `cfGenericEval`, `cfGenericEval_eq_cfTailEval`, `cfGenericLiteralBuggy`, `cfGeneric_literal_erratum_counterexample` | Index discrepancy repaired (see [Formalization Notes](#formalization-notes)) |
| Eq.  (lines 199--207): tail-ordered CF evaluator | `cfTailSeq`, `cfTailEval`, `cfTailEval_tcfNumVec` | Exact |
| Eq.  (lines 208--217): single-division CF evaluator | `cfOneDivPair`, `cfOneDivEval`, `cfOneDivEval_tcfNumVec` | Exact |
| Theorem 1 & Eq.  (lines 218--230): ratio invariant, rounding step bridges, and equal numerical stability | `cfOneDivPair_ratio_eq_cfTailSeq`, `cfOneDivEval_eq_cfTailEval`, `relAddCondNum_cfOneDiv_eq_cfTail`, `relAddCondNum_tcfOneDiv_eq_tcfTail`, `isRelFloatRound_flCfTailEval`, `isRelFloatRound_flCfOneDivEval`, `flCfTailEval_eq_cfTailEval_perturbed`, `flCfOneDivEval_eq_cfTailEval_perturbed`, `theorem1_same_stability` | Exact |
| Eq.  & underflow rescaling (lines 233--243) | `iteratedDeriv_cfOneDivPair_tcfNumVec_succ`, `iteratedDeriv_cfOneDivPair_tcfNumVec_of_one_le`, `iteratedDeriv_cfOneDivPair_tcfNumVec_zero`, `iteratedDeriv_tcfEval`, `tcfScaleProd`, `tcfAlgPairScaled`, `tcfDerivAlgScaled`, `tcfDerivAlgScaled_eq_tcfDerivAlg`, `tcfDerivAlgScaled_eq_iteratedDeriv`, `tcf_rescaled_three_node_witness` | Exact |
| Algorithm 2 ( / , lines 245--270) | `tcfAlgPair`, `tcfDerivAlg`, `tcfDerivAlgVec`, `tcfAlgPair_eq_iteratedDeriv`, `tcfDerivAlg_eq_iteratedDeriv`, `tcfDerivAlgVec_eq_iteratedDeriv` | Exact |
| Section 4 setup & normalization (lines 275, 288, 303) | `intervalDomain`, `unitCircleDomain`, `scaledFun`, `derivInfNorm`, `exists_pos_derivInfNorm_scaled_eq_one` | Exact |
| Table 1 (, lines 277--290): $f_E, f_C, f_T, f_L, f_A$ on `[-1, 1]` | `intervalExpSinRaw`, `intervalCos20Raw`, `intervalTanhRaw`, `intervalTanhRaw_nearest_poles`, `intervalLogRaw`, `intervalArctanRaw`, singularity characterizations & `analyticAt_*` | Exact |
| Table 2 (, lines 292--305): $f_E, f_O, f_L, f_S, f_M$ on the unit circle | `circleExpSinRaw`, `circleCosPow10Raw`, `circleLogRaw`, `circleSqrtRaw`, `circleTanInvPow4Raw`, `sin_ne_zero_of_cos_eq_zero`, `circleTanInvPow4Raw_poles_accum_zero` & `analyticAt_*` | Exact |
| Test set $T_f$, error functionals, & zero-error sanity checks (lines 307--319) | `intervalTestSet`, `circleTestSet`, `baryFormulaError`, `tcfFormulaError`, `swDerivEval`, `swDerivEval_eq_deriv`, `swFirstDerivError`, `baryFormulaError_self_eq_zero`, `tcfFormulaError_self_eq_zero`, `swFirstDerivError_self_eq_zero`, `section4_three_node_witness` | Exact |
| Empirical Tables 3--4, Figures 2--3, & Section 5 (lines 321--384) | — | Out of scope (Julia/`Double64` empirical benchmarks) |

## Formalization Notes

In `arXiv:2601.10667v2`, the authors fixed the two Section 2 discrepancies that were present in `v1` (the signs on $N_j'(z)$ and $D_j'(z)$ at lines 94--95, and the Algorithm 1 initialization $w_j f_j, w_j$ at lines 164--165). One minor index discrepancy remains in compiled `main.tex` (`arXiv:2601.10667v2`, prior to `\end{document}` at line 395) and is formalized with an explicit standard-Lean-axioms counterexample alongside its sharp repair and all downstream proofs:

1. **Tail numerator index discrepancy in  (`main.tex`, line 196, `arXiv:2601.10667v2`)**:
   - **Observation**: The generic continued fraction is displayed as
     $$r(z) = b_0 + \frac{a_1}{b_1 + \cfrac{a_2}{b_2 + \dots \cfrac{a_{n-2}}{b_{n-1} + \cfrac{a_{n-1}}{b_n}}}},$$
     printing the tail numerators as $a_{n-2}/(b_{n-1} + a_{n-1}/b_n)$ instead of $a_{n-1}/(b_{n-1} + a_n/b_n)$ (whereas lines 199--207 in  and lines 208--217 in  use $a_k$ above $b_k$ at every step $k = n, n - 1, \dots, 1$).
   - **Lean counterexample**: `Papers.arxiv_2601_10667.cfGeneric_literal_erratum_counterexample` evaluates `Papers.arxiv_2601_10667.cfGenericLiteralBuggy` for $n = 4$ with $a = (0, 1, 2, 3, 4)$ and $b = (0, 1, 1, 1, 1)$ over $\mathbb{Q}$, showing that every denominator in both `cfGenericLiteralBuggy` and the tail-ordered evaluator `cfTailEval` is nonzero, yet `cfGenericLiteralBuggy a b = 3 / 7 ≠ 4 / 9 = cfTailEval a b`.
   - **Repaired statement and downstream proofs**: `Papers.arxiv_2601_10667.cfGenericEval` restores $a_{n-1}/(b_{n-1} + a_n/b_n)$ (so each step $k$ has numerator $a_k$), and `Papers.arxiv_2601_10667.cfGenericEval_eq_cfTailEval` proves exact equality `cfGenericEval a b = cfTailEval a b` over every field $\mathbb{k}$ and all $n \ge 0$, matching , , Theorem 1, and Algorithm 2.
