# Bijectivity Analysis of Rational T-Spline Surfaces via Bernstein Representations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin Li, Ye Ji, Chun-Gang Zhu
- **Source**: `arXiv:2608.09838v1` (2026-08-10; `jssc-module.tex`)
- **Lean module**: `Papers.arxiv_2608_09838` (`Papers/arxiv_2608_09838.lean`)

## Formalization Notes

All references below are to the compiled LaTeX source `jssc-module.tex` (`arXiv:2608.09838v1`, 2026-08-10).

---

### 1. Section 3.4 (, lines 506–573): Corner-sign necessity and interior regularity of injective Bézier patches

- **Compiled source statements**:
  - Theorem (, lines 506–530) states that if a non-rational Bézier surface $\mathbf{S}(u, v)$ on $[0, 1]^2$ is injective on $[0, 1]^2$, then its four corner Gram coefficients $D_{0,0}$, $D_{4m-2,0}$, $D_{0,4n-2}$, and $D_{4m-2,4n-2}$ must share the same (nonnegative) sign.
  - The proof (lines 533–538) asserts that if $\mathbf{S}$ is injective and $C^1$ on $[0, 1]^2$, then it is locally invertible on $(0, 1)^2$, hence its Jacobian $\bm{\mathcal{J}}(u, v)$ has full column rank and $\det(\bm{\mathcal{J}}^\top \bm{\mathcal{J}})(u, v) > 0$ for all $(u, v) \in (0, 1)^2$.
  - Lines 569–572 extend the same corner sign-consistency rejection test to rational Bézier patches, stating that any inconsistency in corner coefficient signs implies that the Gram determinant vanishes somewhere and prevents injectivity.
- **Note**:
  1. Corner nonnegativity ($D_{\text{corner}} \ge 0$) holds unconditionally by Cauchy–Schwarz for every Bézier patch, without any injectivity assumption (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_nonneg` and `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_nonneg`).
  2. Global injectivity and $C^\infty$ smoothness do not imply interior regularity or strict positivity of $\det(\bm{\mathcal{J}}^\top \bm{\mathcal{J}})$ on $(0, 1)^2$: a smooth injective parametrization can possess an interior critical point where the Jacobian drops rank without breaking injectivity.
  3. Global injectivity on $[0, 1]^2$ does not force all four corner Gram coefficients to share the same sign (zero versus strictly positive), in either the non-rational or the rational setting.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_09838.counterexample_injective_interior_gramDet_zero` (`Papers/arxiv_2608_09838/RegularityConditions.lean`): constructs the bi-degree $(3, 1)$ polynomial Bézier surface $S_1(u, v) = ((u - 1/2)^3, v, 0)$, which is globally injective on $\mathbb{R}^2$ (hence on $[0, 1]^2$) and smooth, yet satisfies $\det(\bm{\mathcal{J}}^\top \bm{\mathcal{J}})(1/2, 1/2) = 0$ and `¬ Papers.arxiv_2608_09838.IsRegularAt` at $(1/2, 1/2) \in (0, 1)^2$ (counterexample to lines 533–538).
  - `Papers.arxiv_2608_09838.counterexample_injective_unequal_corner_signs` (`Papers/arxiv_2608_09838/RegularityConditions.lean`): constructs the bi-degree $(3, 1)$ polynomial Bézier surface $S_2(u, v) = (u^3, v, 0)$, which is globally injective on $\mathbb{R}^2$ (hence on $[0, 1]^2$) and smooth, yet has corner Gram coefficients $D_{0,0} = D_{0,2} = 0$ and $D_{10,0} = D_{10,2} = 9 > 0$ (counterexample to equal corner signs in ).
  - `Papers.arxiv_2608_09838.counterexample_rational_injective_unequal_corner_signs` (`Papers/arxiv_2608_09838/RegularityConditions.lean`): wraps $S_2$ as a rational Bézier patch with constant unit weights ($W^e \equiv 1 > 0$) and shows `P.gramNumerator 0 0 = P.gramNumerator 0 6 = 0` while `P.gramNumerator 22 0 = P.gramNumerator 22 6 = 9 > 0` (directly refuting lines 569–572).
- **Amended statements**:
  - Replacing injectivity by regularity (`Papers.arxiv_2608_09838.IsRegularAt`) at the four corners yields strict positivity of all four corner coefficients in both the non-rational and rational settings (`Papers.arxiv_2608_09838.nonRationalGramNumerator_corners_pos_of_regular` and `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_corners_pos_of_regular`, assuming $W^e \neq 0$ at the four corners in the rational case).

---

### 2. Section 3.3 (lines 412–413) & Section 3.6 (, line 732): Nonpositive Gram-coefficient case and exact corner rejection

- **Compiled source statements**:
  - Lines 412–413 state: *"Without loss of generality, we restrict our discussion to the case where the Bernstein coefficients are nonnegative, as the analysis for the negative case follows analogously."*
  - Line 732 of Algorithm 1 rejects any patch whose corner coefficients violate sign consistency as `Invalid`.
- **Note**:
  - Unlike a signed $2 \times 2$ Jacobian determinant of a planar map $\mathbb{R}^2 \to \mathbb{R}^2$, the Gram determinant $\det((\bm{\mathcal{J}}^e)^\top \bm{\mathcal{J}}^e) = N^e / (W^e)^8$ of a surface parametrization into $\mathbb{R}^d$ is a Gramian and therefore unconditionally nonnegative everywhere by Cauchy–Schwarz (`Papers.arxiv_2608_09838.RationalBezierPatch.patch_gramNumerator_nonneg`).
  - Because Bernstein basis polynomials are strictly positive on $(0, 1)^2$, a configuration with $D^e_{rs} \le 0$ for all $(r, s)$ and $D^e_{r_0 s_0} < 0$ for some $(r_0, s_0)$ cannot occur for any rational Bézier patch; thus the negative-coefficient branch has no realizations.
  - Likewise, all four corner coefficients satisfy $D^e_{\text{corner}} \ge 0$ unconditionally, so checking corner nonnegativity (`Papers.arxiv_2608_09838.hasCornerNonneg`) in exact real arithmetic can never return `Invalid`, while rejecting mixed zero/positive corner coefficients excludes valid injective parametrizations such as $S_2(u, v) = (u^3, v, 0)$ above.
- **Counterexample and formalization**:
  - `Papers.arxiv_2608_09838.RationalBezierPatch.not_exists_nonpos_gramNumerator` (`Papers/arxiv_2608_09838/RegularityConditions.lean`): proves `¬ ∃ P : RationalBezierPatch (p + 1) (q + 1) d, (∀ r s, P.gramNumerator r s ≤ 0) ∧ ∃ r₀ s₀, P.gramNumerator r₀ s₀ < 0`.
  - `Papers.arxiv_2608_09838.hasCornerNonneg_gramNumerator` and `Papers.arxiv_2608_09838.checkTSplinePatches_ne_invalid` (`Papers/arxiv_2608_09838/SubdivisionAlgorithm.lean`): prove unconditional corner nonnegativity and that Algorithm 1 (`checkTSplinePatches`) never returns `.invalid` in exact real arithmetic.
- **Formalized statement**:
  - The nonnegative-coefficient sufficient condition (`Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_pos_of_nonneg` and `isRegularAt_interior_of_nonneg`) covers the sole realizable uniform-sign regime for Gram determinants; detecting fold-overs or boundary critical curves on surfaces requires monitoring vanishing of $N^e$ rather than negative Gram values (or tracking a signed determinant in planar domains).

## Source & Attribution

- **Title**: *Bijectivity analysis of rational T-spline surfaces via Bernstein representations*
- **Author(s)**: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin Li, Ye Ji, Chun-Gang Zhu
- **Copyright**: Copyright (c) 2026 the author(s) (template `jsscN.tex` also carries © The Editorial Office of JSSC & Springer-Verlag GmbH)
- **Source**: https://arxiv.org/abs/2608.09838 (`arXiv:2608.09838v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is and provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: Modifications: these Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, with mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are checked in Lean 4 (`v4.36.0`) using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external megatheorems. Source discrepancies identified during formalization (the Section 3.3 nonpositive-coefficient remark and Section 3.4 ) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

- **In scope**:
  - Global rational T-spline surfaces (`Papers.arxiv_2608_09838.RationalTSpline`, backed by `NURBS.basis` and `NURBS.point`), element-wise Bézier extraction matrices (`Papers.arxiv_2608_09838.TSplineElement`, `Papers.arxiv_2608_09838.TSplineElement.IsExtractedFrom`), partial derivatives of active rational basis functions, and a concrete non-planar watertight 3-element T-junction surface (`Papers.arxiv_2608_09838.tJunctionSurface`, built from `BSpline.clampedBasis`).
  - Explicit Bernstein representation of the Gram determinant numerator (`Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator` of bi-degree $(8p + 6, 8q + 6)$ for positive bi-degree $(p + 1, q + 1)$ patches, following Appendix A) and its non-rational bi-degree $(4m + 2, 4n + 2)$ counterpart (`Papers.arxiv_2608_09838.nonRationalGramNumerator`), together with Fréchet differentiability and $C^\infty$ regularity where $W^e \neq 0$.
  - Gram–rank foundations, sufficient Bernstein-coefficient regularity (`det_gramMatrix_pos_of_nonneg`, `isRegularAt_interior_of_nonneg`), a degree-$(2, 1)$ sharpness witness for Remark 1 (`exists_pos_regular_patch_with_neg_gramCoeff`), and corner-sign analysis including polynomial and rational counterexamples and repaired corner-regularity theorems (`## Formalization Notes`).
  - Homogeneous box-restriction scaling, dyadic subdivision asymptotic sign consistency (`subdivision_sign_consistency`), Algorithm 1 (`checkTSplinePatches`), soundness (`checkTSplinePatches_valid_sound`), and finite certification (`finite_certification_tspline`).
  - Concrete Section 4.2 patch constructions (`table1CubicPatch` and `section4RationalPatch`), exact evaluation and regularity certification of the Table 1 bi-cubic patch (`table1CubicPatch_certifies`), denominator positivity, $C^\infty$ smoothness, and Bernstein Gram-determinant identity for the elevated rational patch (`section4RationalPatch_contDiffAt`, `section4RationalPatch_det_gramMatrix_eq`), and end-to-end Algorithm 1 certification of the 3-element T-junction surface (`tJunction_certified`).
- **Outside scope (empirical / experimental sections)**:
  - Empirical C++/MATLAB implementations, machine-precision floating-point error measurements (Section 4.2, Fig. 4), qualitative classification plots and summary statistics without underlying patch formulas (Section 4.3, Figs. 5–6, Table 2), random degree $1$–$10$ timing tables (Section 4.4, Table 3, Fig. 7), and large CAD mesh runs (Section 4.5, Fig. 8: the 7,372-patch bicycle frame and 13,180-patch chair models).
- **Explicit formalization conventions**:
  - Positive bi-degrees $p, q \ge 1$ and $m, n \ge 1$ (implicit in source expressions such as $p - 1$ and $8p - 2$) are indexed as $(p + 1, q + 1)$ and $(m + 1, n + 1)$ on `Fin`.
  - Nonvanishing denominators $W^e(\xi, \eta) \neq 0$ (and $W^e > 0$ on $[0, 1]^2$) are stated explicitly where rational evaluation or differentiation is used.
  - Local regularity (`Papers.arxiv_2608_09838.IsRegularAt`) denotes differentiability with full column rank $2$; local injectivity (`locallyInjectiveAt_of_contDiffAt_isRegularAt`) and local $C^1$-diffeomorphism in dimension $2$ (`localOpenPartialHomeomorph_of_contDiffAt_isRegularAt`) explicitly require `ContDiffAt ℝ 1`, which holds automatically on rational Bézier patches wherever $W^e \neq 0$.
  - Table 1 1-based indices $(1, 1)$–$(4, 4)$ are indexed 0-based on `Fin 4 × Fin 4`.

## Module Overview

- [`Papers/arxiv_2608_09838.lean`](Papers/arxiv_2608_09838/): Top-level module re-exporting all five paper modules inside `Papers.arxiv_2608_09838`.
- [`Defs.lean`](Papers/arxiv_2608_09838/Defs.lean): `Papers.arxiv_2608_09838.RationalBezierPatch`, `Papers.arxiv_2608_09838.RationalTSpline`, `Papers.arxiv_2608_09838.TSplineElement`, `Papers.arxiv_2608_09838.SubpatchBox`, and `Papers.arxiv_2608_09838.BijectivityStatus` (Sections 2.1, 2.2, 3.1, 3.5–3.6).
- [`TSplineExtraction.lean`](Papers/arxiv_2608_09838/TSplineExtraction.lean): Local extracted Bernstein basis calculus, rational basis partition of unity and derivatives, `eval_paramMap_eq_extractedPatch`, and the 3-element watertight non-planar T-junction surface `tJunctionSurface` (Sections 2.1–2.2, 3.1).
- [`GramBernstein.lean`](Papers/arxiv_2608_09838/GramBernstein.lean): `jacobianMatrix`, `gramMatrix`, Cauchy–Schwarz determinant nonnegativity, Appendix A Bernstein control nets, `det_gramMatrix_evalVec_eq_bernstein`, and `nonRationalGramNumerator` (Sections 3.1–3.2, 3.4, Appendix A).
- [`RegularityConditions.lean`](Papers/arxiv_2608_09838/RegularityConditions.lean): Rank identity, `IsRegularAt`, inverse-function consequences, sufficient interior regularity, Remark 1 sharpness witness, and Section 3.4 corner-sign counterexamples and amended theorems (Sections 3.3–3.4).
- [`SubdivisionAlgorithm.lean`](Papers/arxiv_2608_09838/SubdivisionAlgorithm.lean): Homogeneous subdivision scaling, `subdivision_sign_consistency`, Algorithm 1 (`checkTSplinePatches`), `checkTSplinePatches_valid_sound`, `finite_certification_tspline`, Table 1 and Section 4.2 constructions, and `tJunction_certified` (Sections 3.5–3.6, 4.2).
- Supporting library: `PaperLib.NumericalAnalysis.BezierSubdivision` provides univariate/bivariate Bernstein polar forms (blossoms), box restrictions, dyadic subdivision convergence, and Bernstein derivative/product closure (`Univariate.lean`, `Bivariate.lean`, `Subdivision.lean`, `Calculus.lean`).
- `## Formalization Notes`: Source discrepancies, Lean counterexamples, and amended statements.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_09838'
lake exe axioms --module 'Papers.arxiv_2608_09838'
```
