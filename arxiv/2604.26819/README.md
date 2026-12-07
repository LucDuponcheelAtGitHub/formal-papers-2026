# Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order (`arXiv:2604.26819v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of
all compiled definitions, lemmas, propositions, theorems, and mathematical remarks of Yihan Zhang,
*Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order* (`arXiv:2604.26819v2`).

## Source & Attribution

- **Title**: *Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order*
- **Author**: Yihan Zhang (School of Mathematics, University of Bristol)
- **Source**: [https://arxiv.org/abs/2604.26819](https://arxiv.org/abs/2604.26819) (`arXiv:2604.26819v2`)
- **Copyright**: Copyright © 2026 Yihan Zhang (retained from the source preprint under the license below)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the licensed source work is
  provided as-is and as-available, without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2604.26819.lean` and
  `Papers/arxiv-2604.26819/`, together with `README.md`, are an AI-generated
  formalization adapted from the `arXiv:2604.26819v2` LaTeX source.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by, or affiliation
  with, the original author.

## Mathematical Overview and Scope

Every formalizable result in the compiled LaTeX source of `arXiv:2604.26819v2` is proved under standard
Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
imported external megatheorems:

1. **Sharp 1D sub-Gaussian comparison (`OneDimComparison.lean`)**:
   For $G \sim \mathcal{N}(0, 1)$, a real random variable $X$ is $1$-sub-Gaussian in the MGF sense
   if $\mathbb{E}[e^{\lambda X}] \le e^{\lambda^2 / 2}$ for all $\lambda \in \mathbb{R}$. Defining
   $$c_{\mathrm{mgf}} := \inf\{c > 0 : \forall X \in \mathcal{G},\; X \preceq_{\mathrm{cx}} c\,G\},$$
   Theorem 1 (`cmgf_eq_sqrt_pi_div_two`, `isLeast_subgaussianComparisonSet1D`,
   `cmgf_eq_inv_integral_abs_stdGaussianReal`) proves
   $$c_{\mathrm{mgf}} = \sqrt{\frac{\pi}{2}} = \frac{1}{\mathbb{E}[|G|]},$$
   attained by $c = \sqrt{\pi / 2}$ (`isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal`,
   `isRVConvexOrderLe_div_integral_abs_of_hasSubgaussianMGF_one`) and saturated by the Rademacher
   law $\mathrm{Unif}(\{-1, 1\})$ against $f(x) = |x|$ (`hasSubgaussianMGF_one_rademacher`,
   `integral_abs_rademacher_eq_integral_abs_sqrt_pi_div_two_gaussianReal`).

2. **Hinge characterization and two-point threshold reduction (`ConvexSubgaussian.lean`)**:
   Proposition 4 (`isRVConvexOrderLe_iff_integral_eq_and_stopLoss_le`), Lemma 5
   (`integral_eq_zero_of_hasSubgaussianMGF_one`), and Lemma 6
   (`hasSubgaussianMGF_thresholdTwoPointLaw`, `stopLoss_thresholdTwoPointLaw`) reduce 1D convex
   domination to stop-loss transforms $S_X(t) = \mathbb{E}[(X - t)_+]$ of centered two-point laws
   $p \delta_{(1 - p)\nu} + (1 - p)\delta_{-p\nu}$.

3. **Sharp elementary lower bound on the Gaussian isoperimetric function (`GaussianIsoperimetric.lean`)**:
   Lemma 3 (`isoperimetricElemBound_le_gaussianIsoperimetric`,
   `mul_sqrt_log_div_le_gaussianIsoperimetric`) and Appendix A Lemmas 7–9 (`isoperimetricAuxH_nonneg`,
   `isoperimetricAuxR_pos`, `strictAntiOn_isoperimetricAuxM`) prove that for all $p \in [0, 1]$,
   $$I(p) = \varphi(\Phi^{-1}(p)) \ge \frac{2}{\sqrt{\pi}} \, p(1 - p)
     \sqrt{\frac{\log((1 - p) / p)}{1 - 2p}},$$
   with Remark 5 (`le_two_div_sqrt_pi_of_forall_le_gaussianIsoperimetric`) proving optimality of
   the constant $2 / \sqrt{\pi}$.

4. **High-dimensional regular-simplex lower bound and dimension dependence (`SimplexKearnsSaul.lean`, `HighDimComparison.lean`)**:
   Appendix B characterizes regular simplex tight frames (`IsRegularSimplexFrame`,
   `isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec`), proves the spherical zero-sum
   exponential maximization Lemma 10 (`isGreatest_exp_mean_sphereZeroSumSet`) and the Kearns–Saul
   inequality (`bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio`), and verifies
   $1$-sub-Gaussianity of the scaled regular-simplex uniform law in Lemma 11
   (`isSubgaussianVec_one_simplexUniformLaw`). Theorem 2 (`simplexLowerBound_le_cmgfDim`) proves
   $$c_{\mathrm{mgf}}(d) \ge \underline{c}(d)
     = \frac{d}{\sqrt{d + 1}\,\sigma_d\,m_{d + 1}} \qquad (d \ge 2),$$
   evaluating at $d = 2$ to $\underline{c}(2) = \frac{8}{9}\sqrt{\pi \log 2} > \sqrt{\pi / 2}$
   (`simplexLowerBound_two`, `cmgf_lt_cmgfDim_of_two_le`), while Remark 4
   (`tendsto_simplexLowerBound_atTop`, `not_monotoneOn_simplexLowerBound`,
   `eventually_simplexLowerBound_lt_cmgfDim`) establishes $\underline{c}(d) \to 1 <
   \underline{c}(2)$ as $d \to \infty$, hence non-monotonicity and eventual non-sharpness of
   $\underline{c}(d)$.

5. **Planar regular-simplex martingale coupling and sharpness (`PlanarSimplexSharpness.lean`)**:
   Appendix C Lemma 12 (`isMartingaleCoupling_planarConeCouplingRV`,
   `isConvexOrderLe_simplexUniformLaw_two`, `isRVConvexOrderLe_simplexUniformLaw_two`) and Remark 3
   (`isLeast_planar_simplex_comparison`) construct the explicit three-cone martingale coupling
   $\mathbb{E}[Z \mid Y] = Y$ for $Z = \frac{8}{9}\sqrt{\pi \log 2}\,G$ and prove that
   $\frac{8}{9}\sqrt{\pi \log 2}$ is the exact minimal Gaussian convex-order comparison constant
   for the planar regular-simplex law.

6. **Dimension monotonicity, tail-vs-MGF equivalence, and uniform high-dimensional upper bound (`DimensionMonotonicity.lean`, `UniformUpperBound.lean`)**:
   Appendix D Lemma 13 (`cmgfDim_le_succ`, `cmgfDim_monotone`) proves $c_{\mathrm{mgf}}(d) \le
   c_{\mathrm{mgf}}(d + 1)$ for all $d \ge 1$. Section 1 and Remark 1
   (`exists_pos_universal_constants_tail_mgf_euclideanSpace`, `cmgf_le_ctail`) establish the
   universal-constant equivalence between tail-sense and MGF-sense $1$-sub-Gaussianity, and
   `UniformUpperBound.lean` (`vanHandelUpperConst_mem_subgaussianComparisonSet`,
   `exists_pos_universal_subgaussian_convexOrder_const`, `bddAbove_range_cmgfDim`,
   `tendsto_cmgfDim_atTop`) proves van Handel's dimension-free sub-Gaussian convex-order upper
   bound (Theorem 1.1 of van Handel) via Fernique–Talagrand generic chaining with dyadic drift
   peeling, concluding that $\lim_{d \to \infty} c_{\mathrm{mgf}}(d)$ exists and is finite.

## Formalization Notes

- All paper-specific declarations live in `namespace Papers.arxiv_2604_26819`.
- The source preprint uses a single shared counter for theorems, lemmas, propositions, and remarks
  (Theorem 1, Remarks 1–2, Theorem 2, Remarks 3–4, Lemma 3, Remark 5, Proposition 4, Lemmas 5–6,
  Lemmas 7–9, Lemmas 10–11, Lemma 12, Lemma 13).
- In Section 1, van Handel's dimension-free convex-order comparison result is cited as Theorem 1.1
  of van Handel under the tail sub-Gaussianity notion in Eq. (1), which is equivalent up to
  universal constants to the MGF sub-Gaussianity notion in Eq. (2); both the equivalence and the
  dimension-free upper bound are formalized in `DimensionMonotonicity.lean` and
  `UniformUpperBound.lean`.

## Section-to-Module Mapping

| Source section / appendix (`cx_mgf.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: Theorem 1.1 of van Handel, Eq. (1), Eq. (2)) | `ConvexSubgaussian.lean`, `DimensionMonotonicity.lean`, `UniformUpperBound.lean` | `isSubgaussianVec_one_iff_forall_mem_sphere`, `IsTailSubgaussianVec`, `exists_pos_universal_constants_tail_mgf_euclideanSpace`, `vanHandelUpperConst_mem_subgaussianComparisonSet`, `exists_pos_universal_subgaussian_convexOrder_const` |
| Section 2 (Main results: Theorem 1, Remarks 1–2, Theorem 2, Remarks 3–4) | `ConvexSubgaussian.lean`, `OneDimComparison.lean`, `DimensionMonotonicity.lean`, `HighDimComparison.lean`, `PlanarSimplexSharpness.lean`, `UniformUpperBound.lean` | `cmgf`, `cmgf_eq_sqrt_pi_div_two`, `ctail`, `cmgf_le_ctail`, `hasSubgaussianMGF_one_of_isConvexOrderLe_gaussianReal`, `cmgfDim`, `simplexSigma`, `gaussianMaxMean`, `simplexLowerBound_le_cmgfDim`, `simplexLowerBound_two`, `cmgf_lt_cmgfDim_of_two_le`, `tendsto_simplexLowerBound_atTop`, `tendsto_cmgfDim_atTop` |
| Section 2 Preliminaries (Lemma 3, Remark 5) | `GaussianIsoperimetric.lean` | `erfc_eq_two_mul_one_sub_cdf_gaussianReal`, `gaussianIsoperimetric`, `isoperimetricElemBound_le_gaussianIsoperimetric`, `le_two_div_sqrt_pi_of_forall_le_gaussianIsoperimetric` |
| Section 3 (Proposition 4, Lemmas 5–6, proof of Theorem 1) | `ConvexSubgaussian.lean`, `OneDimComparison.lean` | `stopLoss`, `isRVConvexOrderLe_iff_integral_eq_and_stopLoss_le`, `integral_eq_zero_of_hasSubgaussianMGF_one`, `thresholdTwoPointLaw`, `hasSubgaussianMGF_thresholdTwoPointLaw`, `stopLoss_thresholdTwoPointLaw`, `stopLoss_mul_gaussianReal`, `isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal`, `hasSubgaussianMGF_one_rademacher`, `isLeast_subgaussianComparisonSet1D` |
| Appendix A (Lemmas 7–9) | `GaussianIsoperimetric.lean` | `isoperimetricAuxR`, `deriv_isoperimetricAuxR_pos`, `isoperimetricAuxR_pos`, `isoperimetricAuxM`, `strictAntiOn_isoperimetricAuxM`, `isoperimetricAuxH`, `isoperimetricAuxH_nonneg` |
| Appendix B (Lemmas 10–11, simplex sub-Gaussianity, proof of Theorem 2) | `SimplexKearnsSaul.lean`, `HighDimComparison.lean` | `IsRegularSimplexFrame`, `isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec`, `sphereZeroSumSet`, `isGreatest_exp_mean_sphereZeroSumSet`, `bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio`, `simplexUniformLaw`, `isSubgaussianVec_one_simplexUniformLaw`, `simplexMaxFun`, `map_inner_multivariateGaussian_eq_centeredGaussian` |
| Appendix C (Lemma 12) | `PlanarSimplexSharpness.lean` | `planarTriangleUnitVertex`, `planarSimplexFrame`, `planarClosedCone`, `planarConeCouplingRV`, `isMartingaleCoupling_planarConeCouplingRV`, `isConvexOrderLe_simplexUniformLaw_two`, `isLeast_planar_simplex_comparison` |
| Appendix D (Lemma 13) | `DimensionMonotonicity.lean` | `subgaussianComparisonSet_succ_subset`, `cmgfDim_le_succ`, `cmgfDim_monotone` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_26819'
```
