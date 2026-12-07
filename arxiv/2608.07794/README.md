# Solving Polynomial Inequalities Over Spaces of Convex Sets and Applications (`arXiv:2608.07794v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solving polynomial inequalities over spaces of convex sets and applications*
- **Author(s)**: Saugata Basu, Hamidreza Amini Khorasgani, Hemanta K. Maji, Hai H. Nguyen
- **Copyright**: Copyright © 2026 Saugata Basu, Hamidreza Amini Khorasgani, Hemanta K. Maji, Hai H. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07794 (`arXiv:2608.07794v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2608.07794v1` inside `namespace Papers.arxiv_2608_07794` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems
and zero open-conjecture hypotheses:

- **Section 1 (Introduction and Main Results)**:
  - Good closure families (`Convex.HasGoodClosure`, `Convex.EffectiveGoodClosure`), hemihedra
    (`Convex.IsHemihedron`, `Convex.isHemihedron_iff_isBounded_convex_isSemilinear`), Figure 1(a)
    and Figure 1(b) planar hemihedra (`Convex.figHemihedraExampleA`,
    `Convex.isHemihedron_figHemihedraExampleA`, `Convex.figHemihedraExampleB`,
    `Convex.isHemihedron_figHemihedraExampleB`), and sharpness witnesses
    (`Convex.not_isHemihedron_Ici_zero`, `Convex.not_isSemilinear_parabolaArc`).
  - Main Result I (`\label{thm:hemihedra}` and `\label{cor:hemihedra}`): preservation of every
    good-closure family $\mathcal{B}$ by smallest convex solutions
    (`Convex.smallestSol_mem_of_hasGoodClosure`), constructive description and quantifier-free
    ordered-ring formula transformation (`Convex.EffectiveGoodClosure.solveSystemDesc`,
    `Convex.EffectiveGoodClosure.solveSystemQFFormula`), hemihedral and quantifier-free affine
    formula solvers (`Convex.isHemihedron_smallestSol_of_hemihedraUnionFamily`,
    `Convex.solveSystemHemihedraDesc`, `Convex.realizeSet_solveSystemHemihedraDesc`), and
    semilinearity/semialgebraicity under singleton parameters
    (`Convex.isSemilinear_smallestSol_of_singletons`,
    `Convex.isSemialgebraicSet_smallestSol_of_singletons`).
  - Lamination operators and hulls (`Lamination.step`, `Lamination.iter`, `Lamination.hull`),
    logarithmic convex-hull stabilization when $\Lambda = V$
    (`Lamination.iter_clog_univ_eq_convexHull`), Main Result II (`\label{thm:laminar}`:
    `Lamination.Decomp.isSemialgebraicSet_hull`, `Lamination.isSemialgebraicSet_hull_of_directSum`,
    and the constructive quantifier-free ordered-ring formula algorithms
    `Lamination.Decomp.laminarHullQFFormula` /
    `Lamination.laminarHullDirectSumQFFormula` /
    `Lamination.isQF_and_realize_laminarHullDirectSumQFFormula`), $D$-convex hull recovery
    (`Lamination.isSemialgebraicSet_dConvexHull`, `Lamination.isSemialgebraic_dConvexHull`),
    $2 \times 2$ upper-triangular rank-one matrix lamination hulls
    (`Lamination.isSemialgebraicSet_hull_upperTriangular`,
    `Lamination.isSemialgebraicSet_hull_upperTriangular_detZero`,
    `Lamination.isSemialgebraicSet_hull_upperTriangular_matrix`), and the hyperbolic paraboloid
    non-semilinearity example (`Lamination.hull_hyperbolicSeed`,
    `Lamination.not_isSemilinear_hull_hyperbolicSeed`).
- **Section 2 (Solving Polynomial Inequalities Over Spaces of Convex Sets)**:
  - Positive geometric joins (`Convex.posGeomJoin`, `Convex.finsetPosGeomJoin`,
    `Convex.iteratedPosGeomJoin`), Carathéodory convex-hull stabilization
    (`Convex.iteratedPosGeomJoin_finrank_succ_eq_convexHull`), convex-hull equivalence
    `Convex.SameConvexHull`, and affine half-line rearrangement equivalences
    (`Convex.subset_smul_add_iff_posGeomJoin`, `Convex.subset_smul_add_posGeomJoin_iff`).
  - Formal convex-set polynomial inequality systems (`Convex.FormalCL`, `Convex.SetMonomial`,
    `Convex.SetPoly`, `Convex.IneqSystem`), smallest convex solutions (`Convex.smallestSol`),
    Knaster–Tarski fixed-point characterization (`Convex.lfp_knasterTarskiOp`), and Kleene iteration
    (`Convex.itr`, `Convex.itrFromEmpty`, `Convex.itrLimFromEmpty_eq_smallestSol`).
  - Formal substitution (`Convex.substCL`, `Convex.substMonomial`, `Convex.substPoly`,
    `Convex.evalPoly_substPoly_sameConvexHull`), Rearrangement, Cancellation, and Substitution
    Lemmas (`Convex.rearrangePoly_subset_iff`, `Convex.smallestSol_cancel`,
    `Convex.smallestSol_subst`, `Convex.smallestSol_substAll`), Gaussian Elimination
    (`\label{thm:gaussian-elim}`: `Convex.gaussianElim`, `Convex.gaussianElimSystem`,
    `Convex.smallestSol_eq_convexHull_evalPoly_gaussianElim`), good-closure verification of the four
    canonical families $\mathcal{B}_1 \supseteq \mathcal{B}_2(D) \supseteq \mathcal{B}_3 \supseteq
    \mathcal{B}_4$ (`Convex.hasGoodClosure_boundedConvexUnionFamily`,
    `Convex.hasGoodClosure_ominimalBoundedConvexUnionFamily`,
    `Convex.hasGoodClosure_semialgebraicBoundedConvexUnionFamily`,
    `Convex.hasGoodClosure_hemihedraUnionFamily`) and syntactic formula-level effective good closure
    instances (`Convex.effectiveGoodClosureHemihedra`, `Convex.effectiveGoodClosureSemialgebraic`),
    running example closed-form solutions
    (`Convex.smallestSol_runningExampleSystem_zero`, `Convex.smallestSol_runningExampleSystem_one`),
    and Figure 3 planar three-piece union solutions
    (`Convex.smallestSol_figOurSolParams_zero_eq_threePieceUnion`,
    `Convex.smallestSol_figOurSolParams_one_eq_threePieceUnion`).
- **Section 3 (Application to Lamination Hulls)**:
  - Direct-sum decompositions `Lamination.Decomp`, projections, fibers, and equivalence of truncated
    and full lamination hulls (`Lamination.Decomp.tildeHull_eq_hull`).
  - Witness trees (`Lamination.WitnessTree`, `Lamination.mem_hull_iff_exists_witnessTree`), gridded
    witness trees (`Lamination.Decomp.IsGridded`, `Lamination.Decomp.IsSufficientlyFineGrid`), and
    Minkowski–Carathéodory extreme-point barycentric decomposition
    (`Lamination.exists_convexComb_barycentric_eq`).
  - Grid-fiber polynomial inequality system $I_{\mathcal{G}, S}$ (`Lamination.Decomp.gridFiberSystem`)
    and exact identification of grid fibers of the lamination hull with smallest solutions
    (`Lamination.Decomp.fiberAt_hull_eq_smallestSol_gridFiberSystem`,
    `Lamination.Decomp.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid`).
  - Semialgebraic fiber-to-hull reconstruction and syntactic quantifier-free ordered-ring formula
    synthesis (`Lamination.Decomp.isSemialgebraicSet_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.reconstructHullQFFormula`,
    `Lamination.Decomp.laminarHullOfFineGridQFFormula`).
  - Immediate grid simplices (`Lamination.Decomp.immediateSimplex`), $i$-immediate witness trees
    (`Lamination.Decomp.IsImmediateGridded`), synchronized averaging and root-immediacy repair
    (`Lamination.Decomp.exists_immediateGriddedWitnessTree_of_lower_immediate`), coordinate
    permutation invariance (`Lamination.Decomp.exists_immediateGriddedWitnessTree_of_perm`,
    `Lamination.Decomp.exists_immediateGriddedWitnessTree_of_equivPerm`), existence of immediate
    gridded witness trees (`Lamination.Decomp.exists_immediateGriddedWitnessTree`), and sufficiency
    of the product projection grid (`Lamination.Decomp.isSufficientlyFineGrid_projGrid`).
- **Section 4 (Example Computations and Iterated Evolution)**:
  - Worked polynomial substitutions (`Convex.evalPoly_substPoly_exampleOnePhi_sameConvexHull`,
    `Convex.evalPoly_substPoly_exampleTwoPhi_sameConvexHull`) and hemihedral / polytopal-closure
    structure of finite Kleene iterates (`Convex.isHemihedron_itrFromEmpty_figOurSolParams`,
    `Convex.isPolytope_closure_itrFromEmpty_figOurSolParams`).

## Section-to-Module Mapping

| Source section / figure (`arXiv:2608.07794v1`) | Lean 4 module(s) |
| --- | --- |
| §1.1–1.2, §2.3 (hemihedra, semilinear/semialgebraic/o-minimal sets, ordered-ring formulas, good closure families $\mathcal{B}_1$–$\mathcal{B}_4$) | `Hemihedra.lean`, `OrderedRingFormula.lean`, `GoodClosure.lean` |
| §1.2 (`thm:hemihedra`, `cor:hemihedra`), §1.3 (`rem:obs2`, upper-triangular setup) | `FiberReconstruction.lean` |
| §1.3 (`thm:laminar`, $D$-convex & $2 \times 2$ upper-triangular specializations), Fig. 1(b), §4.3 / Fig. 4 | `SemialgebraicLamination.lean` |
| §2.1–2.2, §2.4 (set algebra, `posGeomJoin`, `SameConvexHull`, `smallestSol`, Knaster–Tarski & Kleene iteration) | `SetAlgebra.lean` |
| §2.3 (`thm:gaussian-elim`, substitution, rearrangement, cancellation), §2.2 running example, §4.1–4.2 (`eg:1`, `eg:2`) | `GaussianElimination.lean` |
| §3.1 (`tildeHull_eq_hull`, direct-sum decomposition `Decomp`, projections, fibers), §1.3 (`rem:convex`) | `LaminationHulls.lean` |
| §3.2–3.3 (witness trees, gridded witness trees, sufficiently fine grids, extreme-point barycentric lemma) | `WitnessTrees.lean` |
| §3.3 (fiber convexity, barycentric uniqueness, `gridFiberSystem`, grid-fiber reduction `prop:reduction`) | `GridReduction.lean` |
| §3.4 (`prop:struc`, `prop:laminar`), Fig. 1(a), Fig. 3 (`fig:our-sol`) | `SemialgebraicHull.lean` |
| §3.5 (`not:immediate`, `rem:immediate`, `immediateSimplex`, `IsImmediateGridded`, `projGrid`) | `ImmediateSimplices.lean` |
| §3.5 (`lem:root-immediacy-repair`, `lem:permute`, `prop:gridded-witness`, `prop:existence-of-grid`) | `ImmediateTrees.lean` |
| Top-level re-export | `Papers/arxiv_2608_07794.lean` |
