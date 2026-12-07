# Formalization of arXiv:2610.26744 — *Finite convexification by Minkowski summation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Mark Meyer, *Finite convexification by Minkowski summation* ([arXiv:2610.26744v1](https://arxiv.org/abs/2610.26744))
- **Compiled source**: `generalized_schneider_index/2_MEYER_generalized_index.tex`
- **Root module**: [`Papers/arxiv_2610_26744.lean`](Papers/arxiv_2610_26744/) (`Papers.arxiv_2610_26744`)

## Formalization Notes

All 17 theorems, propositions, lemmas, and corollaries in Sections 1–5 of `arXiv:2610.26744v1` are formalized faithfully and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

A few Lean declarations omit hypotheses that are not needed in the formal proof and are therefore slightly more general than the corresponding printed statements:

- **Theorem 1.1** (`theorem_finite_condition_universal_translate`): omits the ambient dimension assumption $n \ge 2$ (the proof via Lemmas 3.3 and 3.4 holds for all $n$ once $\dim(K) \ge 1$, which also implies that $K$ is nonempty).
- **Lemma 3.4** (`lemma_cover_convex_index_equivalence`): establishes $c^{(G)}(B) = \Delta^{(G)}(B)$ in $\mathbb{R}_{\ge 0}^\infty$ for compact convex $G$ and compact $B$ without requiring nonemptiness (when $G = \emptyset$ or $B = \emptyset$, both sides equal $0$).
- **Lemma 4.1** (`lemma_covering_bound_schneider`): establishes $\rho^{(v +ᵥ G)}(B) \le c^{(G)}(B)$ for any convex $G$ with $0 \in \operatorname{relint}(v +ᵥ G)$, omitting unused compactness and nonemptiness hypotheses.
- **Lemma 5.1** (`lemma_one_level_polytope`): allows arbitrary tuples $u : \operatorname{Fin} j \to \mathbb{R}^n$ when exposing $P_u$ via $w_\varepsilon = \sum_{i < j} \varepsilon^i u_i$, paired with `weightedSum_ne_zero_of_orthoFrame` showing $w_\varepsilon \ne 0$ whenever $u \in O_j$ and $j \ge 1$.

Two external literature results cited in the paper are proved directly inside this formalization without extra axioms: Minkowski's centroid inclusion $-G \subseteq (\dim G) \cdot G$ for $g(G) = 0$ (used in Lemma 3.2) is proved in [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) (`neg_subset_finrank_smul_of_relativeCentroid_eq_zero`), and the affine-hull translation identity for strongly isomorphic polytopes (used in Corollary 5.1) is proved in [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) (`vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`).

## Source & Attribution

- **Title**: *Finite convexification by Minkowski summation*
- **Author(s)**: Mark Meyer
- **Copyright**: Copyright © 2026 Mark Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26744 (`arXiv:2610.26744v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, and corollary in the compiled source (`2_MEYER_generalized_index.tex`, Sections 1–5) is formalized and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms, zero custom `megatheorem`s, zero open-conjecture hypotheses, and zero `sorry`s.

Minkowski's centroid inclusion (`-G ⊆ (dim G) • G` when the relative centroid `g(G) = 0`, cited as `[Lemma 1.11.4]{BKFR-2026}` in Lemma 3.2) is proved unconditionally inside [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) (`neg_subset_finrank_smul_of_relativeCentroid_eq_zero`) via Cavalieri's principle and Brunn's concavity theorem for hyperplane sections (`Convex.concaveOn_volume_real_hyperplaneSection_rpow`). Similarly, the affine-hull translation identity for strongly isomorphic polytopes cited in Corollary 5.1 is proved directly in [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) (`vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`) using polytope normal cones.

## Source-to-Lean Correspondence

| Source Item (`2_MEYER_generalized_index.tex`) | Lean Module | Key Declaration(s) |
|:--- |:--- |:--- |
| §1–§2, Defs & Eq. (2) (ll. 23–66, 96–100) | [`Defs.lean`](Papers/arxiv_2610_26744/Defs.lean) | `convexificationIndex`, `coveringRadius`, `universalCoveringRadius`, `supportFun`, `exposedSet`, `OrthoFrame`, `iteratedExposedSet`, `relativeCentroid`, `centeredSet`, `convexHull_iteratedExposedSet`, `iteratedExposedSet_eq_inter_convexHull` |
| §1 & §3, Thm. 1.1 (ll. 49–54, 429–440) | [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | `theorem_finite_condition_universal_translate` |
| §1 & §4, Thm. 1.2 (Eq. (1), ll. 68–73, 500–516) | [`CentroidCriterion.lean`](Papers/arxiv_2610_26744/CentroidCriterion.lean) | `theorem_main_centroid_criterion` |
| §1 & §5, Thm. 1.3 (ll. 77–82, 585–600) | [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) | `theorem_polygone_equivalence` |
| §2.1, Prop. 2.1 (ll. 106–124) | [`SpecialCases.lean`](Papers/arxiv_2610_26744/SpecialCases.lean) | `HasStrictlyConvexBoundary`, `exposedSet_subsingleton_of_hasStrictlyConvexBoundary`, `proposition_strictly_convex` |
| §2.2, Prop. 2.2 (ll. 131–165) | [`LowerDimensional.lean`](Papers/arxiv_2610_26744/LowerDimensional.lean) | `proposition_hausdorff_distance_finite_condition`, `exists_mem_exposedSet_of_mem_frontier`, `frontier_eq_iUnion_exposedSet` |
| §2.2, Cor. 2.1 (ll. 167–176) | [`LowerDimensional.lean`](Papers/arxiv_2610_26744/LowerDimensional.lean) | `corollary_projection_covering_condition` |
| §2.3 ($n=2$), Thm. 2.1 (ll. 182–200) | [`SpecialCases.lean`](Papers/arxiv_2610_26744/SpecialCases.lean) | `coveringRadius_mul_diam_eq_two_mul_hausdorffDist`, `planar_exposedSet_coveringRadius_mul_diam`, `theorem_planar_length_gap_characterization` |
| §2.3 ($n=2$), Prop. 2.3 (ll. 204–246) | [`ZonotopeCounterexample.lean`](Papers/arxiv_2610_26744/ZonotopeCounterexample.lean) | `proposition_planar_uniform_boundedness_essential` |
| §3, Lem. 3.1 (Eq. (3), ll. 250–283) | [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | `lemma_characterizing_sumset` |
| §3, Lem. 3.2 (ll. 285–299) | [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | `neg_subset_finrank_smul_of_relativeCentroid_eq_zero`, `lemma_translate_face_containment` |
| §3, Lem. 3.3 (ll. 301–389) | [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | `faceConvexificationSup`, `lemma_finite_convex_faces_condition` |
| §3, Lem. 3.4 (ll. 391–427) | [`UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | `lemma_cover_convex_index_equivalence` |
| §4, Lem. 4.1 (Eqs. (4)–(5), ll. 444–467) | [`CentroidCriterion.lean`](Papers/arxiv_2610_26744/CentroidCriterion.lean) | `lemma_covering_bound_schneider`, `lemma_iterative_bound_schneider` |
| §4, Lem. 4.2 (Eqs. (6)–(7), ll. 469–498) | [`CentroidCriterion.lean`](Papers/arxiv_2610_26744/CentroidCriterion.lean) | `lemma_iterative_bounded_faces` |
| §5, Lem. 5.1 (ll. 520–556) | [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) | `lemma_one_level_polytope` |
| §5, Lem. 5.2 (ll. 558–583) | [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) | `lemma_polytope_equivalence_simultaneous` |
| §5, Cor. 5.1 (ll. 608–630) | [`Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) | `IsStronglyIsomorphic`, `vectorSpan_exposedSet_eq_of_isStronglyIsomorphic`, `corollary_strongly_isomorphic_polytopes` |

## Module Breakdown

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2610_26744/Defs.lean`](Papers/arxiv_2610_26744/Defs.lean) | 1,060 | Core definitions and foundational API |
| [`Papers/arxiv_2610_26744/LowerDimensional.lean`](Papers/arxiv_2610_26744/LowerDimensional.lean) | 491 | Supporting hyperplanes, Proposition 2.2, Corollary 2.1 |
| [`Papers/arxiv_2610_26744/ZonotopeCounterexample.lean`](Papers/arxiv_2610_26744/ZonotopeCounterexample.lean) | 1,483 | Infinite planar zonotope counterexample (Proposition 2.3) |
| [`Papers/arxiv_2610_26744/UniversalTranslate.lean`](Papers/arxiv_2610_26744/UniversalTranslate.lean) | 1,339 | Minkowski centroid lemma, Lemmas 3.1–3.4, Theorem 1.1 |
| [`Papers/arxiv_2610_26744/CentroidCriterion.lean`](Papers/arxiv_2610_26744/CentroidCriterion.lean) | 970 | Iterated face bounds, Lemmas 4.1–4.2, Theorem 1.2 |
| [`Papers/arxiv_2610_26744/Polyhedral.lean`](Papers/arxiv_2610_26744/Polyhedral.lean) | 697 | Polyhedral exposed faces, Lemmas 5.1–5.2, Theorem 1.3, Corollary 5.1 |
| [`Papers/arxiv_2610_26744/SpecialCases.lean`](Papers/arxiv_2610_26744/SpecialCases.lean) | 780 | Strictly convex case (Prop. 2.1) and planar characterization (Thm. 2.1) |
| [`Papers/arxiv_2610_26744.lean`](Papers/arxiv_2610_26744/) | 88 | Umbrella root module |
