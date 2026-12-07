# Formalization of `arXiv:2609.23605`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Snellman's paper on Hilbert functions of graded exterior modules, $r$-vectors of simplicial complexes, and Kozlov polytopes.

## Formalization Notes

The following two statement discrepancies were identified while formalizing Jan Snellman, *Hilbert functions over the exterior algebra and $f$-vectors in higher rank I: Amata--Crupi monomial modules, Kozlov polytopes, and $r$-vectors of simplicial complexes* (`arXiv:2609.23605`, source file `exterior-convex_article1_latest.tex`). Each entry records the exact compiled source location, a formally verified counterexample under the printed hypotheses, and the amended theorem proved in Lean 4.

### 1. Missing membership hypothesis in Lemma `lem-exposed-vertex` (Appendix A.1)

- **Source location**: `exterior-convex_article1_latest.tex`, lines 2135–2146.
- **Printed statement**: Let $S \subseteq \mathbb{R}^N$ be a finite non-empty set and $P = \mathrm{conv}(S)$. For $x \in \mathbb{R}^N$, the following are stated to be equivalent: (1) $x$ is a vertex of $P$; (2) $x \in S$ and $x \notin \mathrm{conv}(S \setminus \{x\})$; (3) there exists a linear functional $\varphi$ with $\langle \varphi, x \rangle > \langle \varphi, y \rangle$ for every $y \in S \setminus \{x\}$.
- **Note**: Because $x$ is quantified over all of $\mathbb{R}^N$ rather than $x \in P$ (or $x \in S$), the implication (3) $\Rightarrow$ (1) fails for points outside $P$. Taking $N = 1$, $S = \{0, 1\} \subseteq \mathbb{R}^1$, $x = 2$, and the coordinate functional $\varphi(y) = y_1$, one has $S \ne \emptyset$ and $\varphi(y) < \varphi(x)$ for all $y \in S$, yet $x \notin \mathrm{conv}(S)$ and $x$ is not an extreme point of $\mathrm{conv}(S)$.
- **Formal counterexample**: `Papers.arxiv_2609_23605.counterexample_exposed_vertex_without_mem` in `Papers/arxiv_2609_23605/ExtremalRegimes.lean` (lines 215–238), and the two-dimensional library witness `Convex.exists_strict_max_not_mem_extremePoints_fin_two` in `PaperLib/Geometry/Convex/Polytope/MinkowskiVertex.lean`.
- **Formalized statement**: Adding the membership hypothesis `x ∈ convexHull ℝ S` restores the full three-way equivalence, proved in `Papers.arxiv_2609_23605.tfae_exposed_vertex` (`Papers/arxiv_2609_23605/ExtremalRegimes.lean`, line 204) and `Convex.tfae_mem_extremePoints_convexHull_finset` (`PaperLib/Geometry/Convex/Polytope/MinkowskiVertex.lean`). Every subsequent application of `lem-exposed-vertex` in the paper satisfies $x \in P$, so no downstream result is affected.

### 2. Ambient hyperplane equation in Example `ex-ones-facets` (Section 9.2)

- **Source location**: `exterior-convex_article1_latest.tex`, line 1764.
- **Printed statement**: For $n = 5$, $d = 2$, and the all-ones leg vector $\vec a = \vec{\mathbf{1}}(5) = (1, 1, 1, 1, 1)$, the facet list of $\mathrm{RA}(\vec{\mathbf{1}}(5); 0, 2)$ is introduced with the phrase "with the equation $x_1 = 5$ understood".
- **Note**: Every vertex of $\mathrm{rasimp}(\vec{\mathbf{1}}(5))$ has first coordinate $a_1 = 1$, and every vertex of $\mathrm{shift}^2(\mathrm{rasimp}(\vec{\mathbf{1}}(5)))$ has first coordinate $0$. Consequently every point $x \in \mathrm{RA}(\vec{\mathbf{1}}(5); 0, 2)$ satisfies $x_1 = 1 \ne 5$ (agreeing with the general equation $x_1 = 1$ in Conjecture `conj-ones-hrep`, line 1736; $x_1 = 5$ is the equation for the Kozlov leg vector $\vec\kappa(5) = (5, 10, 10, 5, 1)$ in Example `ex-kozlov-facets`, line 1910).
- **Formal counterexample**: `Papers.arxiv_2609_23605.counterexample_ex_ones_facets_first_coord` in `Papers/arxiv_2609_23605/RankTwoHRep.lean` (lines 1037–1048), proving both that every point of $\mathrm{RA}(\vec{\mathbf{1}}(5); 0, 2)$ satisfies $x_1 = 1 \ne 5$ and that the polytope is nonempty.
- **Formalized statement**: Replacing $x_1 = 5$ by $x_1 = 1$ yields the exact halfspace description and 9-facet classification of $\mathrm{RA}(\vec{\mathbf{1}}(5); 0, 2)$, proved in `Papers.arxiv_2609_23605.mem_rightAnglePolytope_onesVec_five_two_iff` and `Papers.arxiv_2609_23605.isFacet_rightAnglePolytope_onesVec_five_two` (`Papers/arxiv_2609_23605/RankTwoHRep.lean`).

## Source & Attribution

- **Title**: *Hilbert functions over the exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov polytopes, and r-vectors of simplicial complexes*
- **Author(s)**: Jan Snellman
- **Copyright**: Copyright © 2026 Jan Snellman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23605 (`arXiv:2609.23605v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, worked examples, and both rank-two halfspace conjectures across Sections 3–9 and Appendix A of `exterior-convex_article1_latest.tex` (`arXiv:2609.23605`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

Specifically, in addition to the combinatorial and vertex-structure results of the paper, this formalization proves under standard Lean axioms:

- **Algebraic exterior-module theory** (Sections 3, 4, 6, 7): Hilbert functions and Laurent-polynomial Hilbert series of graded quotients $F/M$, invariance under initial submodules $\mathrm{in}_>(M)$ over arbitrary fields and generic initial submodules $\mathrm{gin}_>(M)$ over infinite fields, the exterior Stanley–Reisner correspondence and Artinian Stanley–Reisner comparison, the Kruskal–Katona / Aramova–Herzog–Hibi characterization, the four-class submodule hierarchy with sharp strictness thresholds, direct-sum splitting, and the module-theoretic form of the main theorem.
- **Polyhedral geometry and facets** (Sections 5, 5.1, 8, 9, Appendix A): affine independence and exact facet classifications of the Kozlov simplex $\mathrm{Koz}(n)$ and the permissive simplex $\mathrm{rasimp}(\vec b)$, the fibre decomposition $S_n^+ = \bigsqcup_{k=0}^n \iota_k(S_k)$, the projected right-angle comparison with its explicit translation term, the dimension formula, the three degenerate rank-two regimes (with explicit affine equivalences), the all-ones and Kozlov extremal matrices and vertex counts, and **unconditional proofs** of both rank-two halfspace conjectures (`conj-ones-hrep` and `conj-kozlov-hrep2`) together with their complete facet classifications and irredundancy.

Non-theorem expository artifacts of the paper—namely the SageMath 10.9 and Macaulay2 verification script tables in Section 10 (`sec-methods`) and embedded raster/PDF illustrations (`fig:permissive-fibres`, `fig:summands-and-sum`, `fig:schlegel`)—are outside the formal theorem scope; the mathematical claims illustrated in those figures (`ex-worked`, `ex-digraph`, `permissiveFVecSet_fin_four_counts`) are formalized directly.

Two minor statement discrepancies discovered in `arXiv:2609.23605` (in `lem-exposed-vertex` and `ex-ones-facets`) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2609_23605` and are re-exported by [`Papers/arxiv_2609_23605.lean`](Papers/arxiv_2609_23605/):

| Module | Paper Sections | Key Results Formalized |
|:--- |:--- |:--- |
| [`SimplicialComplex.lean`](Papers/arxiv_2609_23605/SimplicialComplex.lean) | Sections 2, 4, 7, 8 | `IsSimplicialComplex`, `simplicialComplexEquivAbstract`, `fVec`, `properFVecSet` ($S_n$), `permissiveFVecSet` ($S_n^+$), `projDropZero`, `shiftLinearMap`, `rightAngleSimplex`, `rightAnglePolytope`, `kozlovVec`, `onesVec`, non-injectivity witness at $n = 3$ |
| [`KozlovSimplex.lean`](Papers/arxiv_2609_23605/KozlovSimplex.lean) | Section 5 | `local_lym_mul`/`div` (`lem-lym`), `lymRatioMap` (`def-lym-ratios`), `convexHull_completeSkeletonVec_eq_lymChainSet` & `isFacet_completeSkeletonVec_iff` (`lem-mu`), `convexHull_projDropZero_properFVecSet` (`thm-kozlov`), `kozlovSimplex` (`def-kozsimplex`), `mem_projDropZero_kozlovSimplex_iff` & `isFacet_projDropZero_kozlovSimplex_iff` (`cor-facets`), `ex-facets` |
| [`PermissiveConvention.lean`](Papers/arxiv_2609_23605/PermissiveConvention.lean) | Section 5.1 | $n = 2$ counterexample, `convexHull_insert_zero_completeSkeletonVec_eq` & `isSimplex_convexHull_insert_zero_completeSkeletonVec` (`lem-mu-permissive`), `projDropZero_convexHull_permissiveFVecSet` & `convexHull_permissiveFVecSet_eq_rightAngleSimplex` (`prop-permissive-hull`), `kozlovSimplex_eq_inter_and_isFacet` (`prop-properness-facet`), `permissiveFVecSet_eq_biUnion` & `pairwiseDisjoint_iotaEmbed_properFVecSet` (`prop-permissive-fibres`), `permissiveFVecSet_fin_four_counts` |
| [`ExteriorModule.lean`](Papers/arxiv_2609_23605/ExteriorModule.lean) | Sections 3, 4, 6 | `quotientHilbertFn`, `quotientHilbertSeries`, `hilbertFn_initialSubmodule_eq` & `hilbertFn_genericInitialSubmodule_eq` (`thm-invariance`), `stanleyReisnerEquivMonomialIdeal` & `hilbertFn_set_eq_faceCount_set` (`prop-dictionary`), `idealQuotientHilbertFn_eq_artinianStanleyReisner` (`rem-three-rings`), `exists_homogeneousIdeal_hilbertFn_iff` (`thm-kk` + footnote check), `IsProperIdeal`/`IdsSubmodule`/`MonomialSubmodule`, `prop_hierarchy_*`, `exists_homogeneous_*_iff` (`prop-hierarchy-strict`), `ex_nonids`, `rem_ac_reduction`, `prop_in_ids_split` & `prop_in_ids_proper_iff` |
| [`KozlovPolytope.lean`](Papers/arxiv_2609_23605/KozlovPolytope.lean) | Sections 7, 8 | `ffVec` (`def-ffvector`), `ex_ffvector`, `indicatorSubmodule` & `indicatorModule` (`def-indicator-module`), `quotientDirectSumEquiv` & `quotientHilbertSeries_directSumSubmodule` (`prop-splitting`), `properMonomialHilbertFVecSet_eq_ffVecSet` & `ffVecSet_eq_minkowski_sum` (`prop-sumset`), `kozlovPolytope`, `projDropZero_kozlovPolytope_eq_rightAnglePolytope_add` (`eq:koz-as-ra`), `lem-convex`, `convexHull_properMonomialHilbertFVecSet_eq_kozlovPolytope` (`thm-main`), `cor-normalization`, `prop-edge-cases`, `ex_worked`, `affineDim_kozlovPolytope` & `affineDim_kozlovPolytope_eq_mul_iff` (`prop-dimension`) |
| [`ExtremalRegimes.lean`](Papers/arxiv_2609_23605/ExtremalRegimes.lean) | Sections 9.1–9.2, App. A.1–A.3 | `extremalTensor`, `extremalMatrix` (`def-extten`), `tfae_exposed_vertex` & `counterexample_exposed_vertex_without_mem` (`lem-exposed-vertex`), `mem_extremePoints_sum_iff_unique_max` & `eq_of_sum_eq_of_mem_extremePoints_sum` (`lem-vertexdecomp`), `prop-regimes-{tie,disjoint,boundary}` (including affine equivalences), `ineqDigraph`, `thm_ones`, `ncard_extremePoints_onesVec`, `ex_digraph` |
| [`KozlovMatrix.lean`](Papers/arxiv_2609_23605/KozlovMatrix.lean) | Section 9.3, App. A.4–A.6 | `kozlovBinomialRatio_strict_anti` (`lem-binomial-ratio`), `free_shaping_strict_max` (`lem-shape`), six region propositions (`prop_row_below`, `prop_col_beyond`, `prop_diagonal`, `prop_adjacent`, `prop_below_diagonal`, `prop_gapK`), `ex_gapK`, `thm_kozlov_matrix`, `ncard_extremePoints_kozlovVec`, and comparison with the all-ones vertex count |
| [`RankTwoHRep.lean`](Papers/arxiv_2609_23605/RankTwoHRep.lean) | Section 9.2 | `mem_rightAngleSimplex_iff`, `onesRankTwoHRep`, unconditional proof `rightAnglePolytope_onesVec_eq_hRep` (`conj-ones-hrep`), `isFacet_onesRankTwoHRep_all` ($n + d + 2$ facets for $m \ge 2$), `isFacet_onesRankTwoHRep_overlap_one` ($n + d + 1$ facets for $m = 1$), `mem_rightAnglePolytope_onesVec_five_two_iff`, `isFacet_rightAnglePolytope_onesVec_five_two`, and `counterexample_ex_ones_facets_first_coord` (`ex-ones-facets`) |
| [`RankTwoFacets.lean`](Papers/arxiv_2609_23605/RankTwoFacets.lean) | Section 9.4 | `kozlovOffset`, `kozlov_chain_support_offsets` (`rem-hrep2-offsets`), `kozlovRankTwoHRep`, `kozlovRankTwoHRepIrredundant`, unconditional proof `rightAnglePolytope_kozlovVec_eq_hRep_and_irredundant` (`conj-kozlov-hrep2`), `isFacet_kozlovRankTwoHRepIrredundant` ($2n$ facets), and `mem_rightAnglePolytope_kozlovVec_five_two_iff` / `isFacet_rightAnglePolytope_kozlovVec_five_two` (`ex-kozlov-facets`) |

### Supporting Library Modules in `PaperLib`

Paper-independent textbook prerequisites formalized to support this work:

- `PaperLib/Combinatorics/SetFamily/Cascade.lean`: Kruskal–Katona $k$-cascade representations, upper/lower shadow operators, colexicographic initial segments, downward local LYM, and the Kruskal–Katona order-ideal theorem.
- `PaperLib/Geometry/Convex/Polytope/MinkowskiVertex.lean`: exposed-point equivalence for finite convex hulls and Minkowski-sum extreme-point decomposition and uniqueness.
- `PaperLib/LinearAlgebra/ExteriorAlgebra/MonomialIdeal.lean`: monomial ideals in exterior algebras, the Stanley–Reisner order isomorphism, surviving monomial bases, and comparison with Artinian Stanley–Reisner rings.
- `PaperLib/LinearAlgebra/ExteriorAlgebra/InitialSubmodule.lean`: $\mathbb{Z}$-graded free exterior modules, ideal-direct-sum submodules, monomial orders, initial submodules/ideals, and Hilbert-function preservation.
- `PaperLib/LinearAlgebra/ExteriorAlgebra/GenericInitial.lean`: $\mathrm{GL}_n(k)$ linear changes of variables on graded free exterior modules, generic initial submodules over infinite fields, Zariski-generic constancy, and Hilbert-function invariance.
