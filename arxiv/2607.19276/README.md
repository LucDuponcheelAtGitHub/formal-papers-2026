# A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture (`arXiv:2607.19276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture"* by Hehui Wu and Ningyuan Yang (`arXiv:2607.19276v1`).

## Formalization Notes

- **Paper**: Hehui Wu and Ningyuan Yang, *"A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture"*, `arXiv:2607.19276v1` (`arXiv:2607.19276`, https://arxiv.org/abs/2607.19276).

None.

## Source & Attribution

- **Title**: *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture*
- **Author(s)**: Hehui Wu, Ningyuan Yang
- **Copyright**: Copyright © 2026 Hehui Wu, Ningyuan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19276 (`arXiv:2607.19276`, `arXiv:2607.19276v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, lemma, proposition, corollary, and theorem in the compiled source `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, custom axioms, or unproved hypotheses.

For every dimension $n \ge 2$, the main result (`Papers.arxiv_2607_19276.hasMonochromaticAntipodalPath` and `Papers.arxiv_2607_19276.exists_monochromatic_antipodal_path`) establishes Norine's 2008 conjecture: every red--blue edge-coloring of the $n$-dimensional hypercube `SimpleGraph.hypercubeGraph n` in which antipodal edges receive opposite colors admits a monochromatic simple path connecting some vertex $x$ to its antipode `SimpleGraph.cubeAntipode x`.

The proof proceeds in five stages:

1. **Combinatorial reduction to diagonal rook labelings** (Section 2): a hypothetical antipodal edge-coloring of $Q_n$ with no monochromatic antipodal path and $r$ red connected components yields an antipodally equivariant rook labeling $q : V(Q_K) \to \Omega_K$ for every $K \ge \max\{n, r\}$.
2. **Algebraic chain-level Borsuk--Ulam obstruction** (Section 3): over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, there is no equivariant, augmentation-preserving chain map from an augmented chain complex exact through degree $d$ with surjective augmentation into an augmented chain complex vanishing above degree $d$ whose antipodal norm operator $\mathrm{id} + A$ satisfies $\ker(\mathrm{id} + A) = \mathrm{im}(\mathrm{id} + A)$ in degrees $0 \le i \le d$.
3. **Subdivision-invariant spherical polyhedral chains** (Section 4): on the unit sphere of a finite-dimensional real inner product space, spherical polytopes modulo spherical polyhedral subdivisions form an augmented $\mathbb{F}_2$-chain complex whose antipodal involution satisfies $\ker(\mathrm{id} + A_{\#, j}) = \mathrm{im}(\mathrm{id} + A_{\#, j})$ in every degree $j$.
4. **Freudenthal cubical-to-simplicial chains, rook galleries, and radial cones** (Sections 5.1–5.3): maximal simplices of the Freudenthal triangulation of each cubical face trace monotone hypercube paths whose rook labels form rook galleries; combining the rook-gallery rank bound ($\dim_{\mathbb{R}} \mathrm{span}(v_0, \ldots, v_j) \le j - 1$ whenever $0 \in \mathrm{conv}(v_0, \ldots, v_j)$) with mod-$2$ codimension-one radial face cancellation for linearly dependent tuples shows that sending each simplex to the radial spherical chain of its root vectors commutes with the boundary and antipodal operators.
5. **The forbidden chain map and completion of the proof** (Section 5.4): composing the Freudenthal chain map on $\partial_{\mathrm{top}} I^K$ with the radial rook evaluation produces a morphism in `AlgebraicTopology.ZModTwoAugComplexHom` into the spherical polyhedral complex of the $(K - 1)$-dimensional zero-sum hyperplane $W_K$, which vanishes above degree $d = K - 2$. Applying the chain-level Borsuk--Ulam obstruction rules out any diagonal rook labeling for $K \ge 2$ (`Papers.arxiv_2607_19276.isEmpty_rookLabeling`) and establishes Norine's conjecture.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2607_19276` and are re-exported by the top-level module `Papers/arxiv_2607_19276.lean`:

| Module | Paper Section(s) | Main Contents & Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_19276/RookReduction.lean` | Sections 1–2 | `antipodalEdge`, `IsAntipodalEdgeColoring`, `HasMonochromaticAntipodalPath`, `redSubgraph`, `redComponentCount`, `Omega`, `RookLabeling`, and Lemma 2.2 (`exists_rookLabeling_of_not_hasMonochromaticAntipodalPath`), plus antipodal colorings for $n \ge 2$ and impossibility at $n = 1$. |
| `Papers/arxiv_2607_19276/RookGalleries.lean` | Section 5.1 | Zero-sum root vectors `omegaRoot` in `EuclideanSpace.zeroSumHyperplane K`, rook galleries `IsRookGallery`, and Lemma 5.1 (`finrank_span_rookGallery_le`, `finrank_span_rookGallery_le_sub`), together with rank-achieving and sharpness witnesses. |
| `Papers/arxiv_2607_19276/RadialCones.lean` | Section 5.3 (Part 1) | Positive cones `posCone`, radial spherical polytopes `radialSphericalPolytope`, radial chains `radialChain`, normalized hyperplane section points `radialSectionPoint`, and Lemma 5.2 (`affineHyperplane_inter_posCone_restrict`, `normInvSmul_image_convexHull_radialSectionPoint`, `linearIndependent_restrict_iff_affineIndependent`). |
| `Papers/arxiv_2607_19276/RadialChains.lean` | Section 5.3 (Part 2) | Degenerate affine simplex fibers (`simplexBaryMap`, `degenerateSkeletonImage`, Lemma 5.3 `generic_degenerate_fiber`), Lemma 5.4 (`sum_radialChain_succAbove_eq_zero`), and Corollary 5.5 (`polyBoundary_radialChain`, `polyAntipodalMap_radialChain`). |
| `Papers/arxiv_2607_19276/RookChainMap.lean` | Sections 4 & 5.4 | Zero-sum hyperplane dimension (`finrank_zeroSumHyperplane`, `subsingleton_sphericalPolyChain_zeroSumHyperplane`), cubical boundary complex (`cubeBoundaryTop`, `cubeBoundaryAugComplex`), Freudenthal--rook chain maps (`rookSimplicialMap`, `rookPolyMap`), Lemma 5.6 (`polyBoundary_rookSimplexEval`, `polyBoundary_comp_rookPolyMap`), and Proposition 5.7 (`rookAugComplexHom`). |
| `Papers/arxiv_2607_19276/Main.lean` | Sections 1, 2 & 5.4 | Theorem 2.3 (`isEmpty_rookLabeling`, `not_nonempty_rookLabeling`, `isEmpty_rookLabeling_all`), Theorem 1.1 (`hasMonochromaticAntipodalPath`, `exists_monochromatic_antipodal_path`), and joint non-vacuity and sharpness witnesses (`exists_antipodalColoring_and_monochromaticAntipodalPath`, `sharpness_not_antipodal_two`, `sharpness_dim_one`, `sharpness_rookLabeling_without_antipode`, `sharpness_rookLabeling_without_rook_adj`, `sharpness_rookLabeling_without_offDiag_two`). |

### Reusable `PaperLib/` Prerequisites Imported

The paper modules build on the following reusable domain modules in `PaperLib/`:

- **Hypercube graphs and zero-sum root hyperplanes**:
  - `PaperLib/Combinatorics/SimpleGraph/FoldedGraph.lean` (`SimpleGraph.hypercubeGraph`, `SimpleGraph.cubeAntipode`)
  - `PaperLib/LinearAlgebra/IntegralLattice/RootLatticeDecomp.lean` (`EuclideanSpace.zeroSumHyperplane`)
- **Equivariant $\mathbb{F}_2$-augmented chain complexes (Section 3)**:
  - `PaperLib/AlgebraicTopology/Equivariant/AugComplex/Basic.lean` (`AlgebraicTopology.ZModTwoAugComplex`, `AlgebraicTopology.ZModTwoAugComplexHom`, `AlgebraicTopology.no_equivariant_aug_chainMap`, `AlgebraicTopology.ZModTwoAugComplexHom.isEmpty_of_exact`)
- **Cubical cellular complexes and Freudenthal triangulation (Section 5.2)**:
  - `PaperLib/Combinatorics/CubicalComplex/ChainComplex/Basic.lean` and `PaperLib/Combinatorics/CubicalComplex/ChainComplex/Acyclicity.lean`
  - `PaperLib/Combinatorics/CubicalComplex/Freudenthal/Basic.lean` and `PaperLib/Combinatorics/CubicalComplex/Freudenthal/Triangulation.lean`
  - `PaperLib/AlgebraicTopology/PersistentHomology/SimplicialFiltration.lean`
- **Convex polytope subdivisions and spherical polyhedral chain complexes (Section 4)**:
  - `PaperLib/Geometry/Convex/Polytope/Diamond.lean` and `PaperLib/Geometry/Convex/Polytope/SubdivisionParity.lean`
  - `PaperLib/Geometry/Convex/SphericalPolytope/Basic.lean`, `PaperLib/Geometry/Convex/SphericalPolytope/AffineModel.lean`, `PaperLib/Geometry/Convex/SphericalPolytope/Refinement.lean`, and `PaperLib/Geometry/Convex/SphericalPolytope/ChainComplex.lean` (`Convex.SphericalPolyChain`, `Convex.sphericalPolyComplex`, `Convex.ker_normOp_sphericalPolyComplex`)
