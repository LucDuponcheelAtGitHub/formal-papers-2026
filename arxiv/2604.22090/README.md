# `arxiv-2604.22090` — Diameter-Ramsey Triangles Below the $135^\circ$ Threshold

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yaping Mao, *Diameter-Ramsey triangles below the $135^\circ$ threshold* (`arXiv:2604.22090`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external or custom axioms.

## Formalization Notes

**Paper**: Yaping Mao, *Diameter-Ramsey triangles below the $135^\circ$ threshold*, `arXiv:2604.22090` (2026).

None.

## Source & Attribution

- **Title**: *Diameter-Ramsey triangles below the $135^\circ$ threshold*
- **Author(s)**: Yaping Mao
- **Copyright**: Copyright © 2026 Yaping Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22090 (`arXiv:2604.22090v1`, updated 2026-04-27); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every definition, lemma, theorem, corollary, and boundary remark in `diameter_ramsey_triangles_below_135_revised.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Canonical Euclidean & Ramsey Foundations**: Triangles and simplices are represented by `Affine.Triangle ℝ P` (`Affine.Simplex ℝ P 2`) in arbitrary real inner product / Euclidean affine spaces (`NormedAddTorsor V P`), using `Metric.diam`, `EuclideanGeometry.angle`, `Affine.Simplex.circumcenter`, and `Affine.Simplex.circumradius` from `Mathlib`, Jung's circumradius–diameter inequality from `PaperLib.Geometry.Convex.Jung`, multicolor uniform hypergraph Ramsey numbers `Finset.hypergraphRamsey` from `PaperLib.Combinatorics.Ramsey.HypergraphRamsey`, and Euclidean Ramsey / diameter-Ramsey predicates together with the circumradius obstruction theorem and simplex conjecture of Corsten and Frankl (2018) in `PaperLib.Combinatorics.Ramsey.DiameterRamsey`.
- **Paper-Specific Constructions (`namespace Papers.arxiv_2604_22090`)**: All constructions and proofs specific to `arXiv:2604.22090` reside inside `namespace Papers.arxiv_2604_22090`, including the ordered overlap form $\mu_\alpha(U, V)$, the Euclidean weighted $k$-subset configuration $X_\alpha(n) \subseteq \mathbb{R}^n$, the finite binary-tree representation over level-lexicographically ordered binary words $\mathcal{T}_M$, the cosine-rule translation between $\gamma < 3\pi/4$ and $p^2 + q^2 < L^2$, the hypergraph Ramsey coloring argument for Theorem 1.2, the open-interval classification around $135^\circ$ (Corollary 5.1), the existence of obtuse diameter-Ramsey triangles and disproof of Corsten and Frankl's simplex conjecture (Corollary 5.2), and concrete planar witnesses in $\mathbb{R}^2$ for $\gamma \in (\pi/2, 3\pi/4)$, $\gamma = 3\pi/4$, and $\gamma > 3\pi/4$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/Ramsey/DiameterRamsey.lean` | Reusable Euclidean Ramsey (`EuclideanGeometry.IsEuclideanRamsey`) and diameter-Ramsey (`EuclideanGeometry.IsDiameterRamsey`) predicates, isometry and scaling invariance, 0-/1-simplex base cases, Corsten and Frankl's (2018) circumradius obstruction theorem (`not_isDiameterRamsey_of_cospherical_radius_gt`, `Affine.Simplex.not_isDiameterRamsey_of_circumradius_gt`), obtuse-triangle circumcenter separation (`Affine.Triangle.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle`), and `EuclideanGeometry.CorstenFranklSimplexConjecture`. |
| `Papers/arxiv_2604_22090/WeightedSubsetModel.lean` | Ordered overlap form `orderedOverlapForm` (Equation (1)), order-embedding invariance, weighted $k$-subset vectors `weightedSubsetVec` and configurations `weightedSubsetConfig`, inner-product formula (Equation (2)), and Lemma 2.1 (`diam_weightedSubsetConfig`, `lem_model`). |
| `Papers/arxiv_2604_22090/BinaryTreeRepresentation.lean` | Intermediate-value choice `treeRatioFun` / `exists_eta_treeRatioFun` (Equation (3)), binary words `BinaryWordLe M` with level-lexicographic `LinearOrder`, recursive coefficients `treeWordWeight`, ordered symbol set `TreeSymbol M` with subsets $A, B, C$, and Lemma 2.2 (`lem_tree`, `lem_tree_with_card_bound`). |
| `Papers/arxiv_2604_22090/AngularCondition.lean` | Interior angles `triangleAngle` and largest angle `maxTriangleAngle`, diameter-attaining edge and opposite-angle maximization, normalized cosine rule (Equation (4)), Lemma 3.1 (`lem_angle_disk`, `lem_angle_disk_lt`, `lem_angle_disk_eq`, `lem_angle_disk_gt`), and circumradius threshold criteria (`circumradius_gt_diam_div_sqrt_two_iff`, `circumradius_eq_diam_div_sqrt_two_iff`). |
| `Papers/arxiv_2604_22090/MainTheorem.lean` | Proof of Theorem 1.2 (`isDiameterRamsey_of_maxTriangleAngle_lt`), Corollary 5.1 (`not_isDiameterRamsey_of_three_pi_div_four_lt`, `cor_threshold`), Corollary 5.2 (`IsObtuseTriangle`, `isObtuse_and_isDiameterRamsey_of_mem_Ioo`, `exists_obtuse_isDiameterRamsey_triangle`, `not_corstenFranklSimplexConjecture_dim_two`, `not_corstenFranklSimplexConjecture`), and planar witnesses `obtuseBelow135Triangle`, `above135Triangle`, and `endpoint135Triangle` (Remark 5.3). |
| `Papers/arxiv_2604_22090.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2604_22090`. |

## Source Correspondence Table

| Source item (`diameter_ramsey_triangles_below_135_revised.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (lines 66–72) | `EuclideanGeometry.IsDiameterRamsey`, `EuclideanGeometry.isDiameterRamsey_iff` | Finite nonempty Euclidean sets admitting same-diameter $r$-color witnesses in $\mathbb{R}^D$ for every $r \ge 2$. |
| Theorem 1.2 (lines 78–80; proof lines 304–363) | `Papers.arxiv_2604_22090.isDiameterRamsey_of_maxTriangleAngle_lt` | Every non-degenerate triangle `T : Affine.Triangle ℝ P` with `maxTriangleAngle T < 3 * Real.pi / 4` is diameter-Ramsey. |
| Equation (1) (lines 96–105) | `Papers.arxiv_2604_22090.orderedOverlapForm`, `orderedOverlapForm_map_orderEmbedding` | Ordered overlap form $\mu_\alpha(U, V)$ on $k$-subsets of a linearly ordered set. |
| Lemma 2.1 and Equation (2) (lines 107–133) | `Papers.arxiv_2604_22090.weightedSubsetVec`, `weightedSubsetConfig`, `inner_weightedSubsetVec`, `diam_weightedSubsetConfig`, `lem_model` | Inner product $\langle x_I, x_J\rangle = \mu_\alpha(I, J)$ and $\mathrm{diam}(X_\alpha(n)) = \sqrt{2L}$ for $n \ge 2k$. |
| Lemma 2.2 and Equation (3) (lines 137–248) | `Papers.arxiv_2604_22090.lem_tree`, `lem_tree_with_card_bound` | Finite binary-tree realization of $(p, q)$ in the open quarter disk $p^2 + q^2 < L^2$ ($p, q \ge 0, L > 0$). |
| Lemma 3.1 and Equation (4) (lines 254–300) | `Papers.arxiv_2604_22090.cos_opposite_angle_eq_normalized`, `lem_angle_disk`, `lem_angle_disk_lt`, `lem_angle_disk_eq`, `lem_angle_disk_gt` | Equivalence between $\gamma \lessgtr 3\pi/4$ and $p^2 + q^2 \lessgtr L^2$ (and equality). |
| Corollary 5.1 (lines 369–383) | `Papers.arxiv_2604_22090.cor_threshold`, `not_isDiameterRamsey_of_three_pi_div_four_lt` | Open-interval classification around $3\pi/4$, combining Theorem 1.2 with $\mathrm{cr}(T) = c / (2\sin\gamma)$ and Corsten–Frankl's obstruction theorem. |
| Corollary 5.2 (lines 385–391) | `Papers.arxiv_2604_22090.exists_obtuse_isDiameterRamsey_triangle`, `isObtuse_and_isDiameterRamsey_of_mem_Ioo`, `not_corstenFranklSimplexConjecture_dim_two`, `not_corstenFranklSimplexConjecture` | Existence of obtuse diameter-Ramsey triangles, characterization on $(\pi/2, 3\pi/4)$, and refutation of Corsten and Frankl's simplex conjecture (already in dimension $2$). |
| Remark 5.3 (`Endpoint`, lines 393–395) | `Papers.arxiv_2604_22090.circumradius_eq_diam_div_sqrt_two_iff`, `endpoint135Triangle`, `maxTriangleAngle_endpoint135Triangle`, `circumradius_endpoint135Triangle` | Boundary equivalence $\gamma = 3\pi/4 \iff p^2 + q^2 = L^2 \iff \mathrm{cr}(T) = \mathrm{diam}(T)/\sqrt{2}$ and planar witness. |
