# Variants of the Damascus Inequality (`arXiv:2601.00916v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Variants of the Damascus inequality*
- **Author(s)**: Chanatip Sujsuntinukul, Christophe Chesneau
- **Copyright**: Copyright © 2026 Chanatip Sujsuntinukul, Christophe Chesneau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00916 (`arXiv:2601.00916v4`); DOI: https://doi.org/10.1007/s11139-026-01345-1; Ramanujan J, 69: 68 (2026), no. 3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, claims, theorems, examples, remarks, and Conjecture 5.5 from `main.tex` (`arXiv:2601.00916v4`) inside `namespace Papers.arxiv_2601_00916`:

- **Section 1 & Table 1 (`Classification.lean`: `damascus_holds_iff`, `eq_ones_of_damascusSum_eq_zero_of_valid`)**: Complete classification of positive integer pairs `(m, n)` for which the generalized Damascus inequality
  $$S_n^m(x_1, \dots, x_m) := \sum_{j=1}^m \frac{x_j^n - 1}{x_j^{n+1} + 1} \le 0$$
  holds on $\mathcal{H}_m = \{(x_1, \dots, x_m) \in (0, \infty)^m : \prod_{j=1}^m x_j = 1\}$, with equality if and only if $(x_1, \dots, x_m) = (1, \dots, 1)$:
  - $m = 1$, all $n \ge 1$ (Section 2, `SmallCases.lean`),
  - $m = 2$, all $n \ge 1$ (Section 2, Theorem 2.1, `SmallCases.lean`),
  - $m = 3$, $n \in \{1, 2\}$ (Section 3 background / Kalinin–Pankratova cases, `SmallCases.lean`) and $n = 3$ (Section 3, Theorem 3.2, `TripleCubic.lean`),
  - $m \in \{4, 5\}$, $n = 1$ (Section 4, `(4, 1)` corollary and Theorem 4.3, `FiveLinear.lean`),
  - Failure for $m = 3, n \ge 4$ (Section 3, Theorem 3.1, `Counterexamples.lean`),
  - Failure for $m \ge 4, n \ge 2$ and $m \ge 6, n \ge 1$ (Section 4, Theorem 4.1 and Remark 4.2, `Counterexamples.lean`).
- **Section 3 (`SmallCases.lean`, `Defs.lean`, `TripleCubic.lean`, `Counterexamples.lean`)**: Strict local maximality of $(1, 1, 1)$ for $S_n^3$ on $\mathcal{H}_3$ for every $n \ge 1$ (`exists_nhds_strict_max_damascusSum_three_ones`, `isLocalMaxOn_damascusSum_three_ones` in `SmallCases.lean`), GA-convexity/concavity definitions (Definition 3.3 and Eq. (6), `Defs.lean`: `IsGeomConvexSet`, `IsGAConvexOn`, `IsGAConcaveOn`), exponential-composition characterization (Remark 3.4, `isGAConvexOn_iff_convexOn_comp_exp`), multi-variable weighted GA-Jensen inequalities (Remark 3.5, `gaConvexOn_le_weighted_prod`, `gaConcaveOn_weighted_prod_le`), and the second-derivative interval criterion (Lemma 3.6, `isGAConvexOn_of_deriv_add_mul_deriv_deriv_nonneg`, `isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos` in `Defs.lean`).
- **Section 5 (`ViolationMeasure.lean`, `ViolationTopology.lean`, `ViolationBounds.lean`, `ViolationSeparation.lean`, & `Defs.lean`)**: Openness of $\mathcal{I}_n^m$ in $\mathcal{H}_m$ (`isOpen_violationSet_subtype`), positive $(m-1)$-dimensional Euclidean Hausdorff and Hausdorff measure of $\mathcal{I}_n^m$ embedded in $\mathbf{R}^m$ (`measure_pos_euclideanHausdorff_violationSet`, `measure_pos_hausdorff_violationSet`), and positive $(m-1)$-dimensional Lebesgue measure in global logarithmic coordinates (`logChart`, `measure_pos_logChart_preimage_violationSet` in `ViolationMeasure.lean`), emptiness of $\mathcal{I}_n^2$ (`violationSet_two_eq_empty`) and separation from $\{x_j = 1\}$ for $m = 3, n \ge 4$ (Theorem 5.1, `exists_delta_disjoint_violationSet_three` in `ViolationTopology.lean`), boundedness and box containment $\mathcal{I}_n^3 \subseteq [c, c^{-1}]^3$ (Theorem 5.2, `exists_box_violationSet_three`, `isBounded_violationSet_three` in `ViolationBounds.lean`), Example 5.4 / Figure 1 (`example_three_six_violation`, `(1/2, 3/2, 4/3) ∈ I_6^3`), Claim 5.3 (`damascusSum_three_neg_on_shifted_closedBall` with witness `exists_ref_ball_damascusSum_three_lt`), failure of separation from $1$ for arbitrary $m$ (`not_exists_uniform_separation_from_one`, `not_exists_separation_from_one_of_padding` in `ViolationSeparation.lean`), and Conjecture 5.5 (`chainOfSubsetsConjecture` in `Defs.lean`).
- **Segregated historical `arXiv:2601.00916v1` Section 3 modules (`SymmetricSimplex.lean` & `SymmetricSimplexInequalities.lean`)**: Section 3 of the earlier `arXiv:2601.00916v1` preprint was removed before the checked-in `arXiv:2601.00916v4` source (`main.tex`). These two segregated modules retain the verified formalizations of `arXiv:2601.00916v1` Sections 3.1–3.2: general and $\mathcal{S}$-restricted sharp fiber-wise ABC theorems (`elemSymmW_mem_fiber_interval_general`, `abc_linear_general_fiber_bounds`, `abc_linear_fiber_le`, `abc_linear_fiber_ge`, `abc_convex_quad_fiber_le`, `abc_concave_quad_fiber_le`), the `v1` counterexample `not_abc_concave_endpoint_only` (see [Formalization Notes](#formalization-notes)), existence of global maxima for Euclidean-coercive continuous functions on $\mathcal{S}$ (`v1` Section 3.1 global-maximum lemma, `exists_isMaxOn_simplexPlane_of_tendsto_cobounded`), non-positivity and unique equality at $(1/3, 1/3, 1/3)$ for $P_1, \dots, P_{12}$ (`v1` Section 3.1 basic-polynomials lemma), and both six-inequality rational families on $\mathcal{S}$ (`v1` Section 3.2 quadratic- and cubic-denominator families).

## Module Map

- [Papers/arxiv-2601.00916.lean](Papers/arxiv_2601_00916/) — Pure barrel module re-exporting all submodules.
- [Classification.lean](Papers/arxiv_2601_00916/Classification.lean) — Complete Section 1 / Table 1 characterization (`damascus_holds_iff`, `eq_ones_of_damascusSum_eq_zero_of_valid`).
- [Defs.lean](Papers/arxiv_2601_00916/Defs.lean) — Core definitions (`damascusTerm`, `damascusSum`, `constraintHypersurface`, `violationSet`), monotonicity/comparison lemmas, Remark 3.4, Remark 3.5 (weighted GA-Jensen), Lemma 3.6, and Conjecture 5.5 (`chainOfSubsetsConjecture`).
- [SmallCases.lean](Papers/arxiv_2601_00916/SmallCases.lean) — Cases $m = 1$, $m = 2$ (Theorem 2.1), $(3, 1)$, $(3, 2)$, and strict local maximality of $(1, 1, 1)$ on $\mathcal{H}_3$ (Section 3).
- [TripleCubic.lean](Papers/arxiv_2601_00916/TripleCubic.lean) — Case $(m, n) = (3, 3)$ (Section 3, Theorem 3.2).
- [FiveLinear.lean](Papers/arxiv_2601_00916/FiveLinear.lean) — Cases $(m, n) = (5, 1)$ and $(4, 1)$ (Section 4, Theorem 4.3 and `(4, 1)` corollary).
- [Counterexamples.lean](Papers/arxiv_2601_00916/Counterexamples.lean) — Counterexamples for $m = 3, n \ge 4$ (Section 3, Theorem 3.1), $m \ge 4, n \ge 2$ and $m \ge 6, n \ge 1$ (Section 4, Theorem 4.1), and coordinate-padding propagation (Section 4, Remark 4.2).
- [ViolationMeasure.lean](Papers/arxiv_2601_00916/ViolationMeasure.lean) — Section 5: openness of $\mathcal{I}_n^m$ in $\mathcal{H}_m$, positive $(m-1)$-dimensional Euclidean Hausdorff / Hausdorff measure on $\mathcal{H}_m$, and positive $(m-1)$-dimensional Lebesgue measure in `logChart` coordinates.
- [ViolationTopology.lean](Papers/arxiv_2601_00916/ViolationTopology.lean) — Section 5: emptiness of $\mathcal{I}_n^2$ and separation from $\{x_j = 1\}$ (Theorem 5.1).
- [ViolationBounds.lean](Papers/arxiv_2601_00916/ViolationBounds.lean) — Section 5: boundedness and box containment of $\mathcal{I}_n^3$ (Theorem 5.2).
- [ViolationSeparation.lean](Papers/arxiv_2601_00916/ViolationSeparation.lean) — Section 5: Example 5.4 (Figure 1), failure of separation from $1$ for arbitrary $m$, and Claim 5.3.
- [SymmetricSimplex.lean](Papers/arxiv_2601_00916/SymmetricSimplex.lean) — Segregated `arXiv:2601.00916v1` Section 3.1 (removed in `v4`): simplex plane $\mathcal{S}$, elementary symmetric polynomial identities, sharp fiber-wise ABC theorems, `v1` counterexample `not_abc_concave_endpoint_only`, `v1` Section 3.1 global-maximum lemma, and `v1` Section 3.1 basic-polynomials lemma.
- [SymmetricSimplexInequalities.lean](Papers/arxiv_2601_00916/SymmetricSimplexInequalities.lean) — Segregated `arXiv:2601.00916v1` Section 3.2 (removed in `v4`): quadratic- and cubic-denominator rational inequalities on $\mathcal{S}$ (`v1` Section 3.2, both non-singular and cancelled-factor forms).
- [Formalization Notes](#formalization-notes) — Version-provenance notes on `arXiv:2601.00916v4` and the segregated `arXiv:2601.00916v1` Section 3 modules.

## Formalization Notes

### Checked-in `arXiv:2601.00916v4` source (`main.tex`)

All compiled definitions, lemmas, claims, theorems, remarks, examples, and Conjecture 5.5 in `main.tex` (`arXiv:2601.00916v4`) are faithfully formalized under standard Lean axioms without source discrepancies.

### Historical `arXiv:2601.00916v1` Section 3 context (removed prior to `v4`)

The earlier `arXiv:2601.00916v1` preprint contained a Section 3 (`Sections 3.1–3.2`, including the linear and quadratic ABC lemmas and the rational simplex inequalities) that was removed entirely before the checked-in `arXiv:2601.00916v4` revision (`main.tex`). The segregated modules `SymmetricSimplex.lean` and `SymmetricSimplexInequalities.lean` retain the formalization of that `v1`-only Section 3:

1. In `arXiv:2601.00916v1` Section 3.1, the linear and quadratic ABC lemmas stated that a symmetric linear or quadratic polynomial in $w = xyz$ attains its extrema on $\mathbf{R}$ iff $(x - y)(y - z)(z - x) = 0$, without explicitly stating that $u = x + y + z$ and $v = xy + xz + yz$ are fixed (restricting $w$ to the compact fiber interval $[w_-(u, v), w_+(u, v)]$) or requiring a non-vanishing leading $w$-coefficient in the "only if" direction.
2. Moreover, for a concave quadratic $a(u, v) w^2 + b(u, v) w + c(u, v)$ with $a(u, v) < 0$ whose unconstrained vertex $w_* = -b(u, v)/(2 a(u, v))$ lies strictly inside $(w_-, w_+)$, the fiber maximum occurs at an interior point where $(x - y)(y - z)(z - x) \neq 0$, as illustrated by $f(x, y, z) = -(xyz + 2/27)^2$ on $\mathcal{S} \cap \{xy + xz + yz = 0\}$.
3. `SymmetricSimplex.lean` formalizes both the sharp fiber-wise ABC theorems (`abc_linear_general_fiber_bounds`, `abc_linear_fiber_le`, `abc_linear_fiber_ge`, `abc_convex_quad_fiber_le`, `abc_concave_quad_fiber_le`) and the `v1` counterexample `not_abc_concave_endpoint_only`.
