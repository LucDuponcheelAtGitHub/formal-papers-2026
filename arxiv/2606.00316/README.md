# High-level convexity for products of squared Euclidean distance functions (`arXiv:2606.00316`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source formalized: `high_level_convexity_squared_distances__1_.tex` (`arXiv:2606.00316`, submitted `2026-05-29`).

No formalization notes or statement discrepancies were found in the compiled statements of Sections 2–6 of `arXiv:2606.00316`.

### Formalization Notes

- **Extended-real suprema and infima**: In `Defs.lean`, `hMax`, `criticalSup`, and `infVal` take values in `EReal`, matching the paper's convention $\sup \emptyset = -\infty$ (`sSup ∅ = ⊥`).
- **Self-contained proof of upper-truncation convexity**: In Section 5 (`cor:two-centre-truncation-levels`), the paper invokes C. Pintea (`arXiv:2603.03516`, Theorem 3.1) for the bound $\operatorname{scl}(F_{p,q}) \le \max\{\operatorname{sql}(F_{p,q}), h_{\max}(F_{p,q})\}$. In `TwoCentreThreshold.lean`, `convexOn_truncFn_of_superlevel_subset_hessPosSet` and `smallestConvexLevel_le_max_infVal_hMax` prove directly under standard Lean axioms that `f⁻¹([τ, ∞)) ⊆ Hess⁺(f)` implies global convexity of `T_τ(f)` (and hence `scl(f) ≤ max (infVal f) (hMax f)`), without requiring finiteness of `C(f)` or compactness of `K_f`.
- **Natural domain generalizations**: `isBounded_hessPosCompl_finiteProd` holds for all `n : ℕ` (including `n = 0`), `twoCentreProd_gradient` and `twoCentreProd_hessianOperator` hold without requiring `p ≠ q`, `truncation_levels_twoCentreProd` holds without requiring `p ≠ q`, and `convex_sublevel_twoCentreProd` holds for all `n : ℕ` and all `p, q`.

## Source & Attribution

- **Title**: *High-level convexity for products of squared Euclidean distance functions*
- **Author(s)**: Tudor Micu, Cornel Pintea, George C. Țurcaș
- **Copyright**: Copyright © 2026 Tudor Micu, Cornel Pintea, George C. Țurcaș (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00316 (`arXiv:2606.00316v1`, submitted 2026-05-29; staged source `high_level_convexity_squared_distances__1_.tex`; no separate versioned metadata file is present in the staged source); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 2–6 of `arXiv:2606.00316` inside `namespace Papers.arxiv_2606_00316`, verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms or external postulates.

In Section 5 (`cor:two-centre-truncation-levels`), the paper cites an upper-truncation convexity theorem from C. Pintea (*Convex and quasiconvex truncations of nonconvex functions*, `arXiv:2603.03516`, Theorem 3.1). Rather than assuming that external preprint as a hypothesis, [`TwoCentreThreshold.lean`](Papers/arxiv_2606_00316/TwoCentreThreshold.lean) proves the required global convexity of high upper truncations directly under standard Lean axioms (`convexOn_truncFn_of_superlevel_subset_hessPosSet` and `smallestConvexLevel_le_max_infVal_hMax`).

Minor generalizations relative to the printed prose hypotheses (all preserving or strengthening the source statements):
- `isBounded_hessPosCompl_finiteProd` holds for all `n : ℕ` (including `n = 0`, where `ℝ⁰ \ Hess⁺(F_P) = ∅`).
- `twoCentreProd_gradient`, `twoCentreProd_hessianOperator`, `convex_sublevel_twoCentreProd`, and `truncation_levels_twoCentreProd` hold without requiring `p ≠ q` (`convex_sublevel_twoCentreProd` also holds for all `n : ℕ`).

## Module Structure

- [`Papers/arxiv_2606_00316.lean`](Papers/arxiv_2606_00316/): Root exporter importing all five modules below.
- [`Defs.lean`](Papers/arxiv_2606_00316/Defs.lean): Definitions and core API for `hessPosSet`, `hessPosCompl`, `isNormCoercive`, `criticalSet`, `hMax`, `criticalSup`, `finiteProd`, `centroidVec`, `centeredOffsets`, `twoCentreProd`, `midpointVec`, `halfDiffVec`, `twoCentreDisc`, `truncFn`, `infVal`, `smallestQuasiconvexLevel`, and `smallestConvexLevel`.
- [`HighLevelCriterion.lean`](Papers/arxiv_2606_00316/HighLevelCriterion.lean): Section 2 convexity criterion, bounded critical set theorem, and high-level sublevel/level-set consequences (compactness, convexity, nonempty interior, regular value, frontier coincidence, embedded `C²` hypersurface manifold structure, and connectedness).
- [`FiniteProducts.lean`](Papers/arxiv_2606_00316/FiniteProducts.lean): Section 3 norm-coercivity, boundedness of `ℝⁿ \ Hess⁺(F_P)` via multivariate polynomial leading-term and Hessian bounds, centroid expansion (`secondMomentMatrix`), and high-level consequences for `finiteProd P`.
- [`TwoCentre.lean`](Papers/arxiv_2606_00316/TwoCentre.lean): Section 4 explicit gradient, Hessian operator, critical set `{p, c, q}`, exact Hessian-positive region `D(x - c) > 0`, Hessian determinant formula, and compact ball containment `K ⊆ closedBall c ‖u‖` for `n ≥ 2`.
- [`TwoCentreThreshold.lean`](Papers/arxiv_2606_00316/TwoCentreThreshold.lean): Sections 5–6 upper-truncation convexity (`convexOn_truncFn_of_superlevel_subset_hessPosSet`), exact threshold `h_max(F_{p,q}) = 4 a⁴ = ‖p - q‖⁴ / 4`, convexity above `4 a⁴`, nonconvexity for `0 ≤ λ < 4 a⁴`, exact truncation levels `sql = scl = h_max = ‖p - q‖⁴ / 4`, and planar Cassini shift comparison (`cassiniPoly`).

## Source Correspondence

| Source item | Lean declaration(s) |
|:--- |:--- |
| Section 2 (`Hess⁺(f)`, `K_f`, `h_max(f)`, `C(f)`, `γ(f)`) | `hessPosSet`, `hessPosCompl`, `isNormCoercive`, `hMax`, `criticalSet`, `criticalSup` |
| Section 2, Proposition `prop:convexity-criterion` | `convex_sublevel_of_superlevel_subset_hessPosSet` |
| Section 2, Proposition `prop:bounded-critical-set` | `isBounded_criticalSet_of_isBounded_hessPosCompl` |
| Section 2, Corollary `cor:high-level-consequences` | `exists_criticalSup_eq_of_isNormCoercive`, `highLevelConsequences`, `isManifold_regularLevel_of_highLevel`, `isSmoothEmbedding_regularLevel_of_highLevel` |
| Section 3, Theorem `thm:finite-products-bounded-complement` | `isBounded_hessPosCompl_finiteProd` |
| Section 3, Proposition `prop:centroid-expansion` | `centroidVec`, `centeredOffsets`, `secondMomentMatrix`, `trace_secondMomentMatrix`, `dotProduct_secondMomentMatrix_mulVec`, `finiteProd_centroid_expansion`, `finiteProd_centroid_moment_expansion` |
| Section 3, Corollary `cor:finite-products-high-levels` | `isNormCoercive_finiteProd`, `finiteProd_high_level_consequences`, `isManifold_regularLevel_finiteProd`, `isSmoothEmbedding_regularLevel_finiteProd` |
| Section 4, Lemma `lem:two-centre-hessian` | `hasGradientAt_twoCentreProd`, `twoCentreProd_gradient`, `twoCentreProd_hessianOperator`, `twoCentreProd_hessianOperator_apply` |
| Section 4, Proposition `prop:two-centre-critical-set` | `criticalSet_twoCentreProd`, `twoCentreProd_left`, `twoCentreProd_right`, `twoCentreProd_midpoint` |
| Section 4, Theorem `thm:two-centre-hess-region` | `mem_hessPosSet_twoCentreProd_iff`, `mem_hessPosSet_twoCentreProd_iff_lt`, `det_hessianOperator_twoCentreProd` |
| Section 4, Corollary `cor:two-centre-complement-bound` | `hessPosCompl_twoCentreProd_eq`, `hessPosCompl_twoCentreProd_subset_closedBall`, `isCompact_hessPosCompl_twoCentreProd` |
| Section 5, Theorem `thm:two-centre-hmax` | `twoCentreProd_eq_four_norm_pow_four_of_twoCentreDisc_eq_zero`, `twoCentreProd_le_four_norm_halfDiffVec_pow_four_of_mem_hessPosCompl`, `exists_mem_hessPosCompl_twoCentreProd_eq`, `hMax_twoCentreProd`, `hMax_twoCentreProd_eq_norm_sub_pow_four_div_four` |
| Section 5, Corollary `cor:two-centre-high-sublevels-convex` | `convex_sublevel_twoCentreProd` |
| Section 5, Theorem `thm:two-centre-sharpness` | `not_convex_sublevel_twoCentreProd` |
| Section 5, Corollary `cor:two-centre-truncation-levels` | `convexOn_truncFn_of_superlevel_subset_hessPosSet`, `smallestConvexLevel_le_max_infVal_hMax`, `infVal_twoCentreProd`, `truncation_levels_twoCentreProd` |
| Section 6 (`Cassini comparison`) | `cassiniPoly`, `twoCentreProd_planar_eq_cassiniPoly_add`, `twoCentreProd_planar_origin`, `hMax_twoCentreProd_planar` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_00316'
lake exe axioms --module 'Papers.arxiv_2606_00316'
```
