# Signotopes Induce Unique Sink Orientations on Grids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a faithful Lean 4 formalization of:

* **Author**: Sandro M. Roch (Technische Universität Berlin)
* **Title**: *Signotopes Induce Unique Sink Orientations on Grids*
* **arXiv Version**: `arXiv:2604.04097v1` (submitted 5 April 2026, revised 7 April 2026)
* **URL**: <https://arxiv.org/abs/2604.04097>
* **Categories**: `cs.CG`, `math.CO`

## Overview and Mathematical Scope

A unique sink orientation (USO) of a polytope is an orientation of its 1-skeleton in which every
nonempty face has a unique sink (and consequently a unique source). When the polytope is a
Cartesian product of $r$ simplices $\Delta_{|C_1|-1} \times \cdots \times \Delta_{|C_r|-1}$, its
1-skeleton is the $r$-dimensional grid on $C_1 \times \cdots \times C_r$ and its faces are the
nonempty subgrids $C_1' \times \cdots \times C_r'$ ($C_i' \subseteq C_i$). An orientation is
*admissible* if every subgrid $S$ satisfies the Holt–Klee condition: there exist $\dim S =
\sum_{i=1}^r (|S_i| - 1)$ pairwise internally disjoint directed paths from the unique source of $S$
to the unique sink of $S$. A grid orientation is *realizable* if it is induced by a generic linear
objective function on a compact simple $H$-polytope combinatorially equivalent to a product of
simplices.

For $r = 2$, Felsner, Gärtner, and Tschirschnitz (2005) showed that a two-dimensional grid USO is
admissible if and only if it avoids the $2 \times 3$ double twist $\mathrm{DT}$, and if and only if
it is induced by a block-colored pseudoline arrangement (characterized by a rank-3 signotope on two
color blocks), and is realizable if and only if it is induced by a simple non-parallel
block-colored arrangement of straight lines. Roch (`arXiv:2604.04097v1`) generalizes this framework
to arbitrary dimension $r$ by introducing *block signotopes* of rank $r + 1$ on ordered block
partitions $[n] = C_1 \dot{\cup} \cdots \dot{\cup} C_r$ and proving:

1. **Theorem 1** & **Theorem 2**: Complete 2D equivalences between admissible
   USOs, rank-3 block-colored pseudoline arrangements modulo monochromatic triangle flips, linear
   extensions of $(\mathcal{B}, \prec_{\mathcal{B}})$ and $(\mathcal{R}, \prec_{\mathcal{R}})$,
   and polytope-realizability via simple non-parallel straight-line arrangements (`Gale` duality).
2. **Theorem 3**: Every block signotope $\chi$ of rank $r + 1$
   induces an acyclic unique sink orientation $\mathcal{O}_\chi$ on $C_1 \times \cdots \times C_r$
   (via Felsner–Weil Lemma 10 and Joswig–Kaibel–Körner Theorem 4 / Hamming-layer Lemma 5).
3. **Corollary 1**: For every $(r + 1)$-signotope $\chi$
   and block partition $[n] = C_1 \dot{\cup} \cdots \dot{\cup} C_r$, the signotope refined index
   $\mathrm{rf}_\chi$ is a bijection from $C_1 \times \cdots \times C_r$ onto
   $\{0, \ldots, |C_1| - 1\} \times \cdots \times \{0, \ldots, |C_r| - 1\}$.
4. **Theorem 5** & **Theorem 6**: Every unique sink orientation on a grid of
   dimension at most $3$ induced by a block signotope is admissible (proved by showing no block
   signotope contains $\mathrm{DT}$, $\mathrm{NAC}_1$, or $\mathrm{NAC}_2$ across all $48$
   hyperoctahedral cube symmetries in $S_2 \wr S_3$, Table 1 and Table 2).
5. **Failure of the 3D converse** (Figure 8 and Table 3): There exists an admissible 3-dimensional
   cube unique sink orientation (`fig8Cube`) that is not induced by any block signotope across all
   $48$ symmetries in $S_2 \wr S_3$.

All results in this formalization are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s, inside
`namespace Papers.arxiv_2604_04097`.

## Section-to-Module Mapping

| Module | Paper Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`GridBasics.lean`](Papers/arxiv_2604_04097/GridBasics.lean) | Section 1 | $r$-dimensional grids and subgrids (`Subgrid`, `gridDim`, `polytopeDim`), coordinate adjacency (`AdjInDim`, `GridAdj`, `SameDim`), grid orientations and dimension-preserving isomorphisms (`GridOrientation`, `GridIso`, `IsGridIso`, `ContainsOrientation`), sinks, sources, USOs, and acyclicity (`IsSinkIn`, `IsSourceIn`, `IsUSO`, `IsAcyclicIn`). |
| [`RefinedIndex.lean`](Papers/arxiv_2604_04097/RefinedIndex.lean) | Section 1 | Refined index (`rfCoord`, `rf`, `rfTarget`), binomial subgrid counting, upper-triangular Pascal inversion, **Lemma 1** (`IsUSO.bijOn_rf`), unique source characterization (`IsUSO.existsUnique_isSourceIn`, `isUSO_iff_forall_existsUnique_isSourceIn`), and uniqueness (`eq_of_isUSO_of_rf_eq`). |
| [`DoubleTwist.lean`](Papers/arxiv_2604_04097/DoubleTwist.lean) | Section 1 | Directed paths and internal vertex-disjointness (`DirPath`, `DirPath.InternallyDisjoint`), Holt–Klee admissibility (`HasHoltKleePaths`, `IsAdmissibleUSO`), and the $2 \times 3$ double twist $\mathrm{DT}$ (`dtSubgrid`, `doubleTwist`, `isAcyclicIn_doubleTwist`, `isUSO_doubleTwist`, `not_isAdmissibleUSO_doubleTwist`). |
| [`SignotopeBasics.lean`](Papers/arxiv_2604_04097/SignotopeBasics.lean) | Sections 2 & 3 | Sign sequences and monotonicity (`signChanges`, `IsMonotoneSignSeq`, `isMonotoneSignSeq_four_iff`), $A^{\lfloor i \rfloor}$ (`sortedList`, `omitNth`, `omitNth_example`), $r$-signotopes and contraction (`signSeq`, `IsSignotope`, `contractSignotope`, `IsSignotope.contract`), and block partitions/signotopes (`BlockPartition`, `exampleBlockPartition`, `BlockSignotope`). |
| [`FelsnerWeil.lean`](Papers/arxiv_2604_04097/FelsnerWeil.lean) | Sections 2 & 3 | Felsner–Weil graph $G_\chi$ and **Felsner–Weil Lemma 10** (`LexLt`, `FelsnerWeilArc`, `felsnerWeilArc_acyclic`), block-colored arrangements (`plaBlockPartition`, `BlockColoredArrangement`), crossing index (`crossingIndex`), flip equivalence (`MonochromaticFlipEquiv`), Figures 3–4 benchmark (`fig3RefinedIndex`, `fig4BlockSignotope`), and linear extension helpers (`IsLinearExtensionOf`, `AvoidsDoubleCrossings`). |
| [`InducedOrientation.lean`](Papers/arxiv_2604_04097/InducedOrientation.lean) | Section 3 | Induced grid orientation $\mathcal{O}_\chi$ (`signotopeArc`, `inducedOrientation`, `BlockSignotope.inducedOrientation`), **Lemma 2** (`BlockSignotope.isAcyclicIn_inducedOrientation`), and **Lemma 4** (`BlockSignotope.restrict`, `BlockSignotope.contractToGridDim`, `BlockSignotope.gridIsoContractToGridDim`, `BlockSignotope.exists_blockSignotope_isGridIso`). |
| [`BlockSignotopeUSO.lean`](Papers/arxiv_2604_04097/BlockSignotopeUSO.lean) | Section 3 | Hamming distance (`diffCoords`, `hammingDist`, `spanSubgrid`), **Lemma 3** (`BlockSignotope.unique_sink_of_gridDim_le_two`), Hamming-layer reduction and **Lemma 5** (`exists_two_sinks_subgrid_gridDim_two`, `BlockSignotope.unique_sink_inducedOrientation`), **Theorem 3** (`BlockSignotope.isUSO_inducedOrientation`), and **Corollary 1** (`BlockSignotope.rfSignotope`, `BlockSignotope.bijOn_rfSignotope`). |
| [`GridIsoInvariance.lean`](Papers/arxiv_2604_04097/GridIsoInvariance.lean) | Sections 1 & 2 | Dimension invariance (`GridIso.polytopeDim_eq`, `GridIso.gridDim_eq`), subgrid transport (`GridIso.mapSubgrid`, `GridIso.restrictSubgrid`), invariance of Holt–Klee paths, USOs, admissibility, and containment (`GridIso.hasHoltKleePaths_iff`, `GridIso.isUSO_iff`, `GridIso.isAdmissibleUSO_iff`, `GridIso.containsOrientation_iff`). |
| [`TwoDimAdmissibility.lean`](Papers/arxiv_2604_04097/TwoDimAdmissibility.lean) | Sections 2 & 3.1 | 2D coordinate transposition (`swapVec`, `Subgrid.swap`, `GridOrientation.swap`, `GridIso.swap`), characterization of 2D admissibility via avoiding $\mathrm{DT}$ (`isAdmissibleUSO_iff_not_containsOrientation_doubleTwist`), and proof that no rank-3 block signotope contains $\mathrm{DT}$ (`BlockSignotope.not_isGridIso_doubleTwist`, `BlockSignotope.isAdmissibleUSO_dim_two`). |
| [`PseudolineArrangement.lean`](Papers/arxiv_2604_04097/PseudolineArrangement.lean) | Section 2 | Section 2 orientation (`BlockSignotope.plaSubgrid`, `BlockSignotope.plaInducedOrientation`), **Theorem 1** forward (`BlockSignotope.isAdmissibleUSO_plaInducedOrientation`), crossing index bijection (`crossingIndex_vec_eq_rf_plaInducedOrientation`, `BlockSignotope.bijOn_crossingIndex`), monochromatic flips (`monochromaticFlipEquiv_iff_inducedOrientation_arc_iff`), grid curves (`blueCurve`, `redCurve`, `bluePrec`, `redPrec`), and Figures 3–4 verification (`fig3Orientation`, `blueRowOf_fig3Orientation`, `redColOf_fig3Orientation`). |
| [`GridCurves.lean`](Papers/arxiv_2604_04097/GridCurves.lean) | Section 2.2 | Coordinate transpose duality (`rf_swap_zero`, `redCurve_eq_blueCurve_swap`), single-crossing of blue and red grid curves (`blueCurve_single_crossing`, `redCurve_single_crossing`), strict partial orders (`BluePoset`, `RedPoset`), and existence of linear extensions via `PaperLib.Order.Extension.LinearExtension` (`exists_isLinearExtensionOf_bluePrec`, `exists_isLinearExtensionOf_redPrec`). |
| [`ExteriorCompletion.lean`](Papers/arxiv_2604_04097/ExteriorCompletion.lean) | Section 2.2 | Exterior 3-signotope completion (`completeSignotopeChi`, `isSignotope_completeSignotopeChi`, `completeArrangement`), `GridIso` reconstruction (`completeArrangement_gridIso`), and **Theorem 1 (Part 1)** reverse and full equivalence (`exists_blockColoredArrangement_isGridIso`, `isAdmissibleUSO_iff_exists_blockColoredArrangement_isGridIso`). |
| [`PseudolineBijection.lean`](Papers/arxiv_2604_04097/PseudolineBijection.lean) | Section 2.2 | Quotient modulo monochromatic triangle flips (`monochromaticFlipSetoid`), admissible grid record (`ValidPlaGrid`), `blueRowOf`/`redColOf` linear extension proofs (`pla_blueRowOf_isLinExt`, `pla_redColOf_isLinExt`), and **Theorem 2** explicit bijection (`felsnerGaertnerTschirschnitzEquiv`). |
| [`CubeOrientations.lean`](Papers/arxiv_2604_04097/CubeOrientations.lean) | Section 3.1 | 3-cube subgrid `cube3Subgrid`, non-admissible 3-cube USOs `nac1` and `nac2`, admissible Figure 8 orientation `fig8Cube`, hyperoctahedral group $S_2 \wr S_3$ of order $48$ (`hyperoctahedralGroup`, `card_hyperoctahedralGroup`), Figure 7 example (`figure7_nac1_permuted_example`), and sign pullback (`ImposesCubeSigns`). |
| [`CubeTables.lean`](Papers/arxiv_2604_04097/CubeTables.lean) | Appendices A & B | 48-row Appendix tables (`table1Rows`, `table2Rows`, `table3Rows`), machine verification (`table1Rows_valid`, `table2Rows_valid`, `table3Rows_valid`), and non-containment proofs (`BlockSignotope.not_containsOrientation_nac1`, `BlockSignotope.not_containsOrientation_nac2`, `BlockSignotope.not_containsOrientation_fig8Cube`). |
| [`ThreeDimSlices.lean`](Papers/arxiv_2604_04097/ThreeDimSlices.lean) | Section 3.1 | `AvoidsThreeDimForbidden`, 3D coordinate permutations (`Subgrid.perm`, `GridOrientation.perm`, `GridIso.perm`), invariance (`GridIso.avoidsThreeDimForbidden_iff`), and 2D slice reductions for **Theorem 5**. |
| [`ThreeDimPaths.lean`](Papers/arxiv_2604_04097/ThreeDimPaths.lean) | Section 3.1 | Core and fiber path construction proving `HasHoltKleePaths` for 3D USOs avoiding $\mathrm{DT}$, $\mathrm{NAC}_1$, and $\mathrm{NAC}_2$ (`hasHoltKleePaths_dim_three`). |
| [`ThreeDimAdmissible.lean`](Papers/arxiv_2604_04097/ThreeDimAdmissible.lean) | Section 3.1 | Embedding active coordinates into 3D, **Theorem 5** (`isAdmissibleUSO_iff_avoidsThreeDimForbidden`), **Theorem 6** (`BlockSignotope.isAdmissibleUSO_of_gridDim_le_three`, `BlockSignotope.isAdmissibleUSO_dim_three`), and the Figure 8 counterexample (`isAdmissibleUSO_fig8Cube`, `fig8Cube_isAdmissibleUSO_and_not_contains`, `exists_three_dim_admissible_not_induced`). |
| [`PolytopeSkeleton.lean`](Papers/arxiv_2604_04097/PolytopeSkeleton.lean) | Sections 1 & 3 | Bridge to `PaperLib.Combinatorics.SimplePolytope` (`combPolytopeOfGeom`, `prodSimplexCombPolytope`, `isSimpleCombPolytope_prodSimplexCombPolytope`), **Figure 1** (`fig1Delta1xDelta2`, `fig1Delta1xDelta2_dim_and_facets`), `simplexGrid`, `faceSubgridEquiv`, 1-skeleton (`polytopeSkeleton`), simplex pivot (`existsUnique_edge_neighbor`), skeleton connectedness, and `PolytopeOrientation`. |
| [`PolytopeJoswig.lean`](Papers/arxiv_2604_04097/PolytopeJoswig.lean) | Section 3 | **Theorem 4** (`joswig_kaibel_koerner_multi_sink`), vertex bijection (`prodSimplexVertexEquiv`), and independent polytope deduction of **Lemma 5** (`BlockSignotope.unique_sink_inducedOrientation_via_joswig`). |
| [`PolytopeHoltKlee.lean`](Papers/arxiv_2604_04097/PolytopeHoltKlee.lean) | Section 1 | Linear polytope orientations (`linearPolytopeOrientation`), acyclicity (`linearPolytopeOrientation_isAcyclic`), and **Holt–Klee condition** on every face of any compact simple $H$-polytope (`linearPolytopeOrientation_hasHoltKlee` via Menger's theorem `TauCeti.forall_reachableAvoiding_iff_exists_paths`). |
| [`PolytopeRealizability.lean`](Papers/arxiv_2604_04097/PolytopeRealizability.lean) | Section 1 | Combinatorial vertex transport (`vertexEquivOfCombEquiv`), linear realizability (`realizedGridOrientation`, `IsRealizableGridOrientation`), realizable $\Rightarrow$ admissible (`isAdmissibleUSO_of_isRealizableGridOrientation`), non-realizability of $\mathrm{DT}$ (`not_isRealizableGridOrientation_doubleTwist`), and concrete Figure 1 realizable $2 \times 3$ witness (`exists_isRealizableGridOrientation_dtSubgrid`). |
| [`StraightLineArrangements.lean`](Papers/arxiv_2604_04097/StraightLineArrangements.lean) | Section 2 | Block-colored straight-line arrangements (`BlockStraightLineArrangement`) via `HyperplaneArrangement.IsNonzeroAffine`, crossing-$x$ characterization (`plaInducedOrientation_arc_iff_crossX`), projective completion to `TopologicalSpace.IsTopologicalLineArrangement` (`isTopologicalLineArrangement_projLines`), and concrete $2 \times 3$ witness (`fig1StraightLineArrangement`). |
| [`StraightLinePerturb.lean`](Papers/arxiv_2604_04097/StraightLinePerturb.lean) | Section 2 | Vandermonde slope-intercept perturbation (`PerturbedLineData`, `exists_perturbed_arrangement`) separating parallel/concurrent 2D Gale lines while preserving crossing orders. |
| [`StraightLineForward.lean`](Papers/arxiv_2604_04097/StraightLineForward.lean) | Section 2 | Forward Gale extraction from polytope realization (`exists_straightLine_of_isRealizableGridOrientation`) for **Theorem 1 (Part 2)**. |
| [`GaleBackwardPolytope.lean`](Papers/arxiv_2604_04097/GaleBackwardPolytope.lean) | Section 2 | Backward Gale-dual compact simple $H$-polytope construction (`galeLinMap`, `GaleBackwardData`, `makeGaleBackwardData`, `galeBackward_bounded`, `galeBackward_irredundant_and_simple`) combinatorially equivalent to $\Delta_{b-1} \times \Delta_{r-1}$. |
| [`StraightLineRealizability.lean`](Papers/arxiv_2604_04097/StraightLineRealizability.lean) | Section 2 | Backward realization (`isRealizableGridOrientation_of_straightLine`) and full **Theorem 1 (Part 2)** equivalences (`isRealizableGridOrientation_iff_exists_straightLine_of_gridDim_eq_two`, `isRealizableGridOrientation_iff_gridDim_eq_two_and_exists_straightLine`). |

## Mathematical Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1, lines 64–75, Fig. 1 | `prodSimplexCombPolytope`, `fig1Delta1xDelta2`, `fig1Delta1xDelta2_dim_and_facets`, `isCompactSimpleHPolytope_fig1Delta1xDelta2`, `faceSubgridEquiv` | Implicit positive simplex dims `hn : ∀ i, 0 < n i` made explicit for simplicity; no extra assumptions on `fig1Delta1xDelta2` | Matches $\dim(\Delta_1 \times \Delta_2) = 3$, facet count $5$, simplicity, and order-reversing face-subgrid bijection | `PaperLib` `CombPolytope`, `GeomHPolytope.prodSimplex`, `Subgrid`, `simplexGrid` | Genuine `GeomHPolytope`/`CombPolytope` carriers; no surrogates; exact `![1, 2]` instantiation | `FAITHFUL` |
| Sec. 1, lines 64–67, 94–96 (Holt–Klee & realizability) | `linearPolytopeOrientation_hasHoltKlee`, `IsRealizableGridOrientation`, `isAdmissibleUSO_of_isRealizableGridOrientation`, `not_isRealizableGridOrientation_doubleTwist`, `exists_isRealizableGridOrientation_dtSubgrid` | `P.IsCompactSimpleHPolytope`, generic linear objective `c` (`∀ u ≠ v, c ⬝ᵥ u ≠ c ⬝ᵥ v`), face `τ ∈ P.geomNerve`, `IsRealizableGridOrientation O S₀` | Proves `d - τ.card` internally disjoint directed paths from source to sink on every face, `IsAdmissibleUSO O S₀`, `¬IsRealizableGridOrientation doubleTwist dtSubgrid`, and realizable witness on `dtSubgrid` | `GeomHPolytope`, `TauCeti.ArrowWalk`, `TauCeti` Menger's theorem, `CombPolytope.CombEquiv`, `DirPath` | Proved unconditionally under standard Lean axioms via dual cones and Menger's theorem; instantiated on `prodSimplex ![1, 2]` | `FAITHFUL` |
| Sec. 1, line 83 (Gärtner–Morris–Rüst 2008 Thm. 1) | `IsUSO.existsUnique_isSourceIn`, `isUSO_iff_forall_existsUnique_isSourceIn` | `O : GridOrientation r`, `S₀ : Subgrid r` (implicit dimension `r : ℕ`) | Every subgrid $S \le S_0$ has a unique sink iff every subgrid $S \le S_0$ has a unique source | `Subgrid`, `GridOrientation`, `IsSinkIn`, `IsSourceIn`, `IsUSO` | Exact quantifier correspondence; no extra restrictions; instantiated on concrete grids | `FAITHFUL` |
| Sec. 1, lines 85–92, Fig. 2 | `dtSubgrid`, `doubleTwist`, `isAcyclicIn_doubleTwist`, `isUSO_doubleTwist`, `not_isAdmissibleUSO_doubleTwist` | Concrete $2 \times 3$ subgrid `{0,1} × {0,1,2}` and orientation `doubleTwist` | Proves acyclicity, unique sink property, and failure of 3 internally disjoint directed paths via `{![1,0], ![0,2]}` cut | `Subgrid`, `GridOrientation`, `IsUSO`, `DirPath`, `IsAdmissibleUSO` | Explicit 6-vertex concrete object matching Fig. 2; zero proxy simplifications | `FAITHFUL` |
| Sec. 1, lines 98–102, **Lemma 1** | `rf`, `rfTarget`, `IsUSO.bijOn_rf`, `eq_of_isUSO_of_rf_eq` | `IsUSO O S₀` and `S ≤ S₀` (exact source assumptions) | `Set.BijOn (rf O S) S.verts (rfTarget S)` and uniqueness of USO from `rf` | `rfCoord`, `rf`, `rfTarget`, `IsUSO` | Binomial subgrid-sink counting identity and upper-triangular Pascal inversion; non-vacuous on 5×5 & 3-cubes | `FAITHFUL` |
| Sec. 2, lines 118–124 ($r$-signotopes & $A^{\lfloor i \rfloor}$) | `omitNth`, `omitNth_example`, `IsSignotope`, `isMonotoneSignSeq_four_iff` | `n r : ℕ`, `χ : Finset ℕ → Bool` on $r$-subsets of `Finset.Icc 1 n` | Verifies `{2, 5, 7, 8}^{\lfloor 2 \rfloor} = \{2, 7, 8\}$ and exact 8 valid sign patterns on 4-tuples | `sortedList`, `omitNth`, `signSeq`, `signChanges` | General `Finset ℕ` representation with explicit index bounds; instantiated on `fig4Chi` | `FAITHFUL` |
| Sec. 2, lines 114–116, 137–145, **Theorem 1 (Part 1, pseudolines)** | `isAdmissibleUSO_iff_not_containsOrientation_doubleTwist`, `BlockSignotope.isAdmissibleUSO_plaInducedOrientation`, `completeArrangement`, `isAdmissibleUSO_iff_exists_blockColoredArrangement_isGridIso` | Any `O : GridOrientation 2`, `S₀ : Subgrid 2` (or `B : BlockSignotope 2` / `A : BlockColoredArrangement r b`) | Full equivalence: `IsAdmissibleUSO O S₀` $\iff$ $\mathrm{DT}$-free $\iff$ isomorphic to `plaInducedOrientation` of some `BlockColoredArrangement r b` | `IsAdmissibleUSO`, `BlockColoredArrangement`, `completeSignotopeChi`, `GridIso` | Reuses `PaperLib.Order.Extension.LinearExtension`; non-vacuous on 5×5 Fig. 3/4 arrangement | `FAITHFUL` |
| Sec. 2, lines 114–116, 143–145, **Theorem 1 (Part 2, straight lines)** | `BlockStraightLineArrangement`, `isTopologicalLineArrangement_projLines`, `exists_straightLine_of_isRealizableGridOrientation`, `isRealizableGridOrientation_of_straightLine`, `isRealizableGridOrientation_iff_gridDim_eq_two_and_exists_straightLine` | `O : GridOrientation 2`, `S₀ : Subgrid 2` (non-degenerate 2D subgrid `S₀.gridDim = 2` implicit in 2D USO wording made explicit) | `IsRealizableGridOrientation O S₀` $\iff$ `S₀.gridDim = 2` $\wedge$ isomorphic to `plaInducedOrientation` of a simple non-parallel `BlockStraightLineArrangement r b`, plus projective completion | `HyperplaneArrangement.IsNonzeroAffine`, `TopologicalSpace.IsTopologicalLineArrangement`, `GeomHPolytope`, `GaleBackwardData` | Genuine `ℝ²` affine lines, projective completion in `ℙ ℝ (Fin 3 → ℝ)`, Vandermonde perturbation, and Gale duality; instantiated on `fig1StraightLineArrangement` | `FAITHFUL` |
| Sec. 2.1, lines 139–140, 151–158, Figs. 3–4 | `crossingIndex`, `crossingIndex_vec_eq_rf_plaInducedOrientation`, `BlockSignotope.bijOn_crossingIndex`, `crossingIndex_fig4BlockSignotope_one_six`, `monochromaticFlipEquiv_iff_inducedOrientation_arc_iff` | `A : BlockColoredArrangement r b` (or `B : BlockSignotope 2`) | Coincidence of $\mathrm{cri}_{\mathcal{A}}$ with `rf`, bijectivity, $\mathrm{cri}_{\mathcal{A}}(1, 6) = (4, 2)$, and flip invariance characterization | `crossingIndex`, `MonochromaticFlipEquiv`, `fig3RefinedIndex`, `fig4BlockSignotope` | Exact match with Figs. 3–4 values on all 25 grid vertices; distinct flip-equivalent witnesses | `FAITHFUL` |
| Sec. 2.2, lines 171–195, Figs. 3–4, **Theorem 2** | `blueCurve`, `redCurve`, `bluePrec`, `redPrec`, `blueCurve_single_crossing`, `redCurve_single_crossing`, `monochromaticFlipSetoid`, `ValidPlaGrid`, `felsnerGaertnerTschirschnitzEquiv` | `1 ≤ r`, `1 ≤ b`; quotient by `MonochromaticFlipEquiv` vs `ValidPlaGrid r b hr hb` | Explicit `Equiv` between `Quotient (monochromaticFlipSetoid r b)` and admissible $(b, r)$-grid orientations paired with linear extensions of `bluePrec` and `redPrec`, plus Fig. 4 labels | `IsLinearExtensionOf`, `BluePoset`, `RedPoset`, `restrictToStdPla` | Matches Theorem 2 including flip-quotient precision from p. 139–140; verified on `fig3Orientation` | `FAITHFUL` |
| Sec. 3, lines 202–223, **Felsner–Weil Lemma 10** & **Lemma 2** | `BlockPartition`, `exampleBlockPartition`, `FelsnerWeilArc`, `felsnerWeilArc_acyclic`, `BlockSignotope.inducedOrientation`, `BlockSignotope.isAcyclicIn_inducedOrientation` | Arbitrary rank `r + 1` signotope and block partition `B : BlockSignotope r`, `S ≤ B.toSubgrid` | Acyclicity of $G_\chi$ on `Finset.powersetCard r` and acyclicity of `B.inducedOrientation` on every subgrid `S` | `LexLt`, `FelsnerWeilArc`, `vertexSet`, `IsAcyclicIn` | Complete inductive proof of Felsner–Weil Lemma 10 (`V₀⁺, V₁, V₀⁻`); instantiated on `exampleBlockPartition` | `FAITHFUL` |
| Sec. 3, lines 227–279, Fig. 5, **Lemma 3** & **Lemma 4** | `BlockSignotope.restrict`, `BlockSignotope.contractToGridDim`, `BlockSignotope.exists_blockSignotope_isGridIso`, `BlockSignotope.unique_sink_of_gridDim_le_two` | `B : BlockSignotope r`, `S ≤ B.toSubgrid`, `S.gridDim ≤ 2` | Subgrid orientation inherited by rank-`(S.gridDim + 1)` contracted block signotope; at most one sink for `gridDim ≤ 2` via Fig. 5 4-case analysis | `contractSignotope`, `GridIso`, `IsSinkIn` | Faithful 4-case monotonicity analysis matching Fig. 5; no degenerate base-case omissions | `FAITHFUL` |
| Sec. 3, lines 283–313, **Theorem 4** & **Lemma 5** | `joswig_kaibel_koerner_multi_sink`, `exists_two_sinks_subgrid_gridDim_two`, `BlockSignotope.unique_sink_inducedOrientation`, `BlockSignotope.unique_sink_inducedOrientation_via_joswig` | `P.IsCompactSimpleHPolytope`, `2 ≤ k ≤ d - 1`, acyclic orientation with two global sinks; `B : BlockSignotope r`, `S ≤ B.toSubgrid` | Existence of $k$-face with two sinks (`Theorem 4`), Hamming-layer reduction proof and Joswig polytope proof of sink uniqueness (`Lemma 5`) | `polytopeSkeleton`, `IsSinkOnFace`, `diffCoords`, `hammingDist`, `spanSubgrid` | Formalizes both the author's self-contained Hamming-layer proof and the cited Joswig polytope deduction | `FAITHFUL` |
| Sec. 3, lines 206–208, 315–333, **Theorem 3** & **Corollary 1** | `BlockSignotope.isUSO_inducedOrientation`, `BlockSignotope.rfBlock`, `BlockSignotope.rfSignotope`, `BlockSignotope.bijOn_rfSignotope` | `B : BlockSignotope r` (arbitrary `r : ℕ`, `n ≥ r` implicit in block partition) | `IsUSO B.inducedOrientation B.toSubgrid` and bijectivity of `B.rfSignotope` onto the target box | `BlockSignotope`, `IsUSO`, `rf`, `IsUSO.bijOn_rf` | Direct combination of Lemma 2, Lemma 5, and Lemma 1; instantiated on `exampleBlockPartition` & `fig4BlockSignotope` | `FAITHFUL` |
| Sec. 3.1, lines 351–353, Fig. 6, **Theorem 5** | `nac1`, `nac2`, `not_isAdmissibleUSO_nac1`, `not_isAdmissibleUSO_nac2`, `AvoidsThreeDimForbidden`, `isAdmissibleUSO_iff_avoidsThreeDimForbidden` | `S₀.gridDim ≤ 3`, `IsUSO O S₀` | `IsAdmissibleUSO O S₀` $\iff$ `AvoidsThreeDimForbidden O S₀` (avoids $\mathrm{DT}$, $\mathrm{NAC}_1$, $\mathrm{NAC}_2$) | `cube3Subgrid`, `ContainsOrientation`, `DirPath`, `HasHoltKleePaths` | Full proof of Gärtner 2002 Thm. 4.1 via core/fiber disjoint path construction | `FAITHFUL` |
| Sec. 3.1, lines 357–381, Fig. 7, App. A (Tables 1–2), **Theorem 6** | `hyperoctahedralGroup`, `card_hyperoctahedralGroup`, `literalS2WreathS3Subgroup_eq_top`, `card_repairedS2WreathS3Subgroup`, `figure7_nac1_permuted_example`, `table1Rows_valid`, `table2Rows_valid`, `BlockSignotope.isAdmissibleUSO_of_gridDim_le_three`, `BlockSignotope.isAdmissibleUSO_dim_three` | `B : BlockSignotope r`, `S ≤ B.toSubgrid`, `S.gridDim ≤ 3` (or `B : BlockSignotope 3`) | `IsAdmissibleUSO B.inducedOrientation S` (verified 48-row Tables 1–2 across $S_2 \wr S_3$, plus disproof of literal generator $(24)(35)$ and repair $(35)(46)$ in `## Formalization Notes`) | `cube3Subgrid`, `table1Rows`, `table2Rows`, `ValidTableRow` | Kernel-checked verification of all 48 group elements and sign violations; instantiated on `cube3BlockPartition` | `FAITHFUL` |
| Sec. 3.1, lines 383–390, Fig. 8, App. B (Table 3) | `fig8Cube`, `isAdmissibleUSO_fig8Cube`, `table3Rows_valid`, `fig8Cube_isAdmissibleUSO_and_not_contains`, `exists_three_dim_admissible_not_induced` | Concrete 3-cube USO `fig8Cube` on `cube3Subgrid` | `IsAdmissibleUSO fig8Cube cube3Subgrid` $\wedge$ $\forall B, \neg\text{ContainsOrientation } \mathcal{O}_\chi \text{ fig8Cube}$ | `cube3Subgrid`, `fig8Cube`, `table3Rows`, `IsAdmissibleUSO` | Holt–Klee verified on all 27 nonempty subgrids; all 48 rows of Table 3 kernel-checked | `FAITHFUL` |

## Formalization Notes

1. **Generator presentation of $S_2 \wr S_3$ in the proof of Theorem 6 (`fullversion.tex:368`,
   `arXiv:2604.04097v1`)**:
   The text defines $S_2 \wr S_3 \le S_6$ as the subgroup generated by $(12)$, $(34)$, $(56)$,
   $(13)(24)$, and $(24)(35)$, stating that this subgroup is isomorphic to the hyperoctahedral
   group of order $48$. However, the fifth generator $(24)(35)$ does not preserve the coordinate
   block partition $\{\{1, 2\}, \{3, 4\}, \{5, 6\}\}$ (it fixes $1$ and maps $2 \mapsto 4$;
   `Papers.arxiv_2604_04097.permGen24_35_not_preserves_blocks`), and the five printed generators
   generate all of $S_6$, of order $720 \ne 48$
   (`Papers.arxiv_2604_04097.literalS2WreathS3Subgroup_eq_top`,
   `Papers.arxiv_2604_04097.card_literalS2WreathS3Subgroup`,
   `Papers.arxiv_2604_04097.card_literalS2WreathS3Subgroup_ne_48`).
   Replacing the fifth generator $(24)(35)$ with $(35)(46)$ yields the exact order-$48$
   hyperoctahedral subgroup (`Papers.arxiv_2604_04097.repairedS2WreathS3Subgroup`,
   `Papers.arxiv_2604_04097.mem_repairedS2WreathS3Subgroup_iff`,
   `Papers.arxiv_2604_04097.card_repairedS2WreathS3Subgroup`), matching the $48$ permutations
   listed in Appendix Tables 1–3, and the proof of Theorem 6 and the Figure 8 example proceed
   unchanged with this corrected generator.

## Source & Attribution

* **Title**: *Signotopes Induce Unique Sink Orientations on Grids*
* **Author / Creator**: Sandro M. Roch (Technische Universität Berlin, `sandro.m.roch@posteo.de`,
  ORCID `0000-0002-9353-9413`)
* **Funding Note (retained from source footnote)**: S. Roch was funded by the DFG-Research Training
  Group 'Facets of Complexity' (DFG-GRK 2434).
* **Copyright Notice**: Copyright © 2026 Sandro M. Roch. Retained under the terms of the Creative
  Commons Attribution 4.0 International license.
* **Source Preprint**: `arXiv:2604.04097v1` (<https://arxiv.org/abs/2604.04097>)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  * Canonical summary: <https://creativecommons.org/licenses/by/4.0/>
  * Full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and
  Limitation of Liability) of the CC BY 4.0 Legal Code
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2604_04097.lean` and
  `Papers/arxiv_2604_04097/` together with this `README.md` constitute an
  AI-generated formalization adapted from the mathematical definitions, statements, figures, tables,
  and proofs of the source preprint `arXiv:2604.04097v1`.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original author or attribution parties endorse this adaptation or its
  use.
