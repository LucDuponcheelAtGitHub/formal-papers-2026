# Lean 4 Formalization of `arXiv:2604.20387v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: *A sharp $p$-subadditive bound for the $\ell_p$ Hausdorff distance from convex hull*
- **Author**: Mark Meyer
- **Source**: `generalized_measure/v2_main.tex` (`arXiv:2604.20387v2`)
- **Axiom dependencies**: **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms or external `megatheorem` axioms are introduced anywhere in the formalization.
- **Umbrella export**: [`Papers/arxiv_2604_20387.lean`](Papers/arxiv_2604_20387/) (`namespace Papers.arxiv_2604_20387`).

## Source & Attribution

- **Title**: *A sharp $p$-subadditive bound for the $l_p$ Hausdorff distance from convex hull*
- **Author(s)**: Mark Meyer
- **Copyright**: Copyright © 2026 Mark Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20387 (`arXiv:2604.20387v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope and Completeness

Every compiled definition, lemma, proposition, theorem, corollary, and remark in `generalized_measure/v2_main.tex` (`arXiv:2604.20387v2`) is formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1.1 (`\label{theorem:p-subadditive_bound}`, `\eqref{eq:p-subadditive_bound_formula}`)**: sharp $p$-subadditive bound $d^{(\ell_p)}(A + B)^p \le \max\{1, 2^{p-2}\} (d^{(\ell_p)}(A)^p + d^{(\ell_p)}(B)^p)$ for all $1 \le p < \infty$ on nonempty compact planar sets $A, B \subset \mathbb{R}^2$, together with sharpness of the constant $\max\{1, 2^{p-2}\}$ (`lpConvHausdorffDist_rpow_add_le`, `lpConvHausdorffDist_add_le`, `lpConvHausdorffDist_rpow_add_sharp_const`, `theorem_p_subadditive_bound`).
- **Proposition 1.1 & Convex-Set Remark (lines 86–90)**: global sharpness on all $(\alpha, \beta) \in [0, \infty)^2$ for $1 \le p \le 2$ and diagonal sharpness on $(\alpha, \alpha)$ ($\alpha > 0$) for $p > 2$ (`lpConvHausdorffDist_rpow_add_sharp_of_le_two`, `lpConvHausdorffDist_rpow_add_sharp_of_two_lt`, `proposition_sharpness_of_constant`), plus the strict improvement $d^{(\ell_p)}(A + B)^p \le \max\{d^{(\ell_p)}(A)^p, d^{(\ell_p)}(B)^p\}$ when one of $A, B$ is convex (`lpConvHausdorffDist_rpow_add_le_max_of_convex`, `lpConvHausdorffDist_rpow_add_lt_of_convex_of_not_convex`).
- **Corollary 1.1**: subadditive $\ell_\infty$ bound $d^{(\ell_\infty)}(A + B) \le d^{(\ell_\infty)}(A) + d^{(\ell_\infty)}(B)$ and global sharpness via the linear isometry $T(x, y) = (x + y, x - y)$ between $(\mathbb{R}^2, \|\cdot\|_1)$ and $(\mathbb{R}^2, \|\cdot\|_\infty)$ (`l1ToLinftyEquiv`, `lpNorm_top_l1ToLinftyEquiv`, `lpConvHausdorffDist_top_image_l1ToLinftyEquiv`, `lpConvHausdorffDist_top_add_le`, `lpConvHausdorffDist_top_add_sharp`, `corollary_l_infty_bound`).
- **Lemmas 2.1–2.4**: opposite half-space minimum distance (attained, with every minimizing pair bounded by $2 d^{(K)}(B)$), relative-boundary sum decomposition $L + V = V \cup (\partial V + L)$ for $0 \in L \cap V$, line-slice translation and disjointness lemma, and planar nonparallel parallelogram reduction (`exists_halfspace_min_gauge`, `zero_mem_affineSpan_and_add_eq_union_relFrontier`, `line_inter_convexHull_translate_eq_and_disjoint`, `exists_parallelogram_of_mem_convexHull_add_sdiff`, `parallelogram_reduction_K_norm`, `parallelogram_reduction_K_norm_nonvacuous`).
- **Lemma 2.5**: triangle $\ell_p$ bound $d^{(\ell_p)}(\mathrm{vert}(T))^p \le \max\{1, 2^{p-2}\} ((a/2)^p + (b/2)^p)$ proved via the midpoint coordinates $U = (u+v)/2$, $V = (u-v)/2$, convexity of $t \mapsto t^p$, and Clarkson's inequality (`lpConvHausdorffDist_triple_rpow_le`, `lpConvHausdorffDist_isPlanarTriangle_rpow_le`, `lpConvHausdorffDist_triangle_rpow_le_sides`, `lpConvHausdorffDist_triangle_rpow_le`, `lpConvHausdorffDist_triangle_le`).

## Module Map

| File | Coverage & Key Declarations |
| --- | --- |
| [`../arxiv-2604.20387.lean`](Papers/arxiv_2604_20387/) | Root umbrella exporting all 5 submodules in `Papers.arxiv_2604_20387` |
| [`Defs.lean`](Papers/arxiv_2604_20387/Defs.lean) | Canonical `PaperLib` aliases (`IsSymmetricConvexBody := Convex.IsCenteredSymmetricConvexBody`, `lpNorm := Convex.lpNorm`, `IsPlanarTriangle := Convex.IsSimplex`), Minkowski gauge distances (`kPointSetDist`, `kConvHausdorffDist`), $\ell_p$ unit balls and distances (`lpUnitBall`, `lpPointSetDist`, `lpConvHausdorffDist`, `lpNorm_one_eq_add_two`, `lpNorm_top_eq_max_two`, `lpConvHausdorffDist_two_eq_hausdorffDist`), affine dimension (`setAffineDim`), parallelism (`AreParallelSets`), and parallelograms (`parallelogram`, `IsParallelogram`, `parallelogram_eq_union_triangles`) |
| [`ClarksonInequality.lean`](Papers/arxiv_2604_20387/ClarksonInequality.lean) | Scalar, $\ell_p$, and `lpNorm` Clarkson inequalities (`clarkson_inequality_real`, `clarkson_inequality_lp`, `clarkson_inequality_lpNorm`, `clarkson_inequality_lpNorm_one_div_two`, `clarkson_inequality_lpNorm_unscaled`) |
| [`SumsetCharacterization.lean`](Papers/arxiv_2604_20387/SumsetCharacterization.lean) | Lemma 2.1 (`exists_halfspace_min_gauge`), Lemma 2.2 (`zero_mem_affineSpan_and_add_eq_union_frontier`, `zero_mem_affineSpan_and_add_eq_union_relFrontier`), Lemma 2.3 (`line_inter_convexHull_translate_eq_and_disjoint`), and Lemma 2.4 (`exists_parallelogram_of_mem_convexHull_add_sdiff`, `exists_isParallelogram_of_mem_convexHull_add_sdiff`, `parallelogram_reduction_K_norm`, `parallelogram_reduction_K_norm_nonvacuous`) |
| [`TriangleLemma.lean`](Papers/arxiv_2604_20387/TriangleLemma.lean) | Lemma 2.5 (`lpConvHausdorffDist_triple_rpow_le`, `lpConvHausdorffDist_isPlanarTriangle_rpow_le`, `lpConvHausdorffDist_triangle_rpow_le_sides`, `lpConvHausdorffDist_triangle_rpow_le`, `lpConvHausdorffDist_triangle_le`; `\label{lemma:triangle_lemma}`) |
| [`LpSubadditive.lean`](Papers/arxiv_2604_20387/LpSubadditive.lean) | Theorem 1.1 (`lpConvHausdorffDist_rpow_add_le`, `lpConvHausdorffDist_add_le`, `lpConvHausdorffDist_rpow_add_sharp_const`, `theorem_p_subadditive_bound`; `\label{theorem:p-subadditive_bound}`), Proposition 1.1 (`lpConvHausdorffDist_rpow_add_sharp_of_le_two`, `lpConvHausdorffDist_rpow_add_sharp_of_two_lt`, `proposition_sharpness_of_constant`; `\label{proposition:sharpness_of_constant}`), convex-set remark (`lpConvHausdorffDist_rpow_add_le_max_of_convex`, `lpConvHausdorffDist_rpow_add_lt_of_convex_of_not_convex`), and Corollary 1.1 (`l1ToLinftyEquiv`, `lpNorm_top_l1ToLinftyEquiv`, `lpConvHausdorffDist_top_image_l1ToLinftyEquiv`, `lpConvHausdorffDist_top_add_le`, `lpConvHausdorffDist_top_add_sharp`, `corollary_l_infty_bound`; `\label{l_infty_bound}`) |
