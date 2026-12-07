# On the Intrinsic Geometry of Polyhedra: Convex Polygon Coordinates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anna B. Romanowska, Jonathan D. H. Smith, and Anna Zamojska-Dzienio,
*On the intrinsic geometry of polyhedra: Convex polygon coordinates* (`arXiv:2603.08757v1`).

## Source & Attribution

- **Title**: *On the intrinsic geometry of polyhedra: Convex polygon coordinates*
- **Author(s)**: Anna B. Romanowska, Jonathan D. H. Smith, Anna Zamojska-Dzienio
- **Copyright**: Copyright © 2026 Anna B. Romanowska, Jonathan D. H. Smith, Anna Zamojska-Dzienio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08757 (`arXiv:2603.08757v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete formalization under standard Lean axioms**: Every compiled definition, lemma,
  proposition, theorem, remark, table, and worked example in Sections 2--5 of
  `BACPCem_4.tex` (`arXiv:2603.08757v1`) is formalized and verified
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
  zero extra axioms.
- **Shared library prerequisites**: The paper-independent equational theory of barycentric algebras,
  their canonical affine/convex/semilattice models, and free barycentric algebras with intrinsic
  finite combinations (Section 2.1--2.3.2) are developed in
  `PaperLib.Algebra.Universal.Barycentric.{Basic,Models,Free}`, building on canonical polygon
  and convexity carriers from `Mathlib`, `TauCeti`, and `PaperLib.Geometry.Polygon`.
- **Statement discrepancies**: Two minor statement discrepancies in `arXiv:2603.08757v1`
  (Lemma 2.11 under ambient vector sums when the origin lies in the polytope, and Lemma 4.14(c)
  when $S = \varnothing$) are documented with compiling counterexamples in
  [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Sections / Items | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Algebra.Universal.Barycentric.Basic` | §2.1--2.2 | `Barycentric.Algebra`, `Barycentric.entropic`, `Barycentric.IsCancellative`, `Barycentric.Subalgebra`, `Barycentric.Hom`, `Barycentric.Equiv` |
| `PaperLib.Algebra.Universal.Barycentric.Models` | §2.1--2.2 Examples | `AddTorsor.toBarycentricAlgebra`, `Convex.toBarycentricAlgebra`, `Barycentric.Subalgebra.coe_span_eq_convexHull`, `Barycentric.Semilattice` |
| `PaperLib.Algebra.Universal.Barycentric.Free` | §2.3.1--2.3.2 | `Barycentric.Free`, `Barycentric.Free.existsUnique_chain`, `Barycentric.Free.lift`, `Barycentric.baryComb`, `Barycentric.uniformComb` |
| `Papers.arxiv_2603_08757.CoordinateSystems` | §2.3.3--2.3.5, §3 | `IsIntrinsicCoordKernel`, `isPartitionOfUnity_of_isIntrinsicCoordKernel`, `isIdempotentElem_fun_iff`, `charUnit_mul`, `charUnit_dualMul`, `IsCoordSystem`, `coordKernelSubalgebra`, `convex_coordKernelSet`, `nonempty_coordKernelSubalgebra` |
| `Papers.arxiv_2603_08757.ArealFunctions` | §4.1.1, §4.1.3--4.1.4 | `StdOrderRel`, `StdPair`, `stdPair_finRotate`, `signedArea3_affine_first`, `triangleArealCoord`, `arealFun`, `arealFunHom`, `mem_directedLine_iff_arealFun_eq_zero`, `external_arealFun_nonneg`, `forall_external_arealFun_pos_iff_mem_interior` |
| `Papers.arxiv_2603_08757.ChordalDecompositions` | §4.1.2, §4.2.2 | `IsPolygonChord`, `ChordsCross`, `card_noncrossing_chords_le`, `ChordalDecomposition`, `chordalDegreeSeq`, `OrientedRegion`, `ChordalDecomposition.regions`, `ChordalDecomposition.existsUnique_base_apex`, `ChordalDecomposition.baseApex_cases` |
| `Papers.arxiv_2603_08757.ChordalTrees` | §4.2.1--4.2.3 | `ChordalDecomposition.leftDecomp`, `ChordalDecomposition.rightDecomp`, `ChordalDecomposition.glueDecomp`, `parsingTree`, `card_chordalDecomposition` (`catalan (n - 2)`) |
| `Papers.arxiv_2603_08757.RegionIdentification` | §4.2.2--4.2.4 | `ChordalDecomposition.regions_eq_union`, `ChordalDecomposition.card_regions`, `existsUnique_region_of_boundary_edge`, `card_regions_of_mem_chords`, `ChordalDecomposition.regionAtEquiv`, `ChordalDecomposition.regionDualGraphIso` |
| `Papers.arxiv_2603_08757.DihedralDecompositions` | §4.1.2, §4.1.5--4.1.6 | `dihedralActVert`, `cycleGraphDihedralIso`, `ChordalDecomposition.act`, `ChordalDecomposition.chordalDegreeSeq_act`, `pos_chordalDegreeSeq_of_lt_six`, `hexDecompFan`, `hexDecompZigzag`, `hexDecompCentral`, `univ_chordalDecomposition_six` |
| `Papers.arxiv_2603_08757.ChordalCoordinates` | §4.2.2, §4.2.4, §4.3 | `ChordalDecomposition.hull_eq_biUnion_regions`, `regionChordCode_injective`, `regionOdot`, `coe_regionOdot_insert`, `regionOdot_insert_eq_*`, `chordalCoord`, `chordalCoord_isCoordSystem`, `chordalCoord_linear_precision`, `chordalCoord_partition_of_unity` |
| `Papers.arxiv_2603_08757.CartographicCoordinates` | §5.1 | `cartographicCoord`, `coe_cartographicCoord_apply`, `cartographicCoord_isCoordSystem`, `cartographicCoord_act_eq`, `cartographicCoord_of_two_orbit` |
| `Papers.arxiv_2603_08757.HexagonTables` | §4.1.5--4.1.6, §4.2.4--4.2.5, §4.3, §5.1--5.2 | `quadPoly`, `hexPoly`, Tables 2--4, parsing tree of `2^3`, exact chordal and cartographic coordinates for Example 4.16, Example 5.3, §4.2.5, and §5.2 |
| `Papers.arxiv_2603_08757.Counterexamples` | Errata & Non-Vacuity | `quadOriginCounterexample_linear_precision`, `quadOriginCounterexample_not_partitionOfUnity`, `quadEmptyOdotCounterexample`, `intendedDomain_nonvacuity_quad`, `intendedDomain_nonvacuity_hex` |

## Verification

Build and check the full paper umbrella module:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_08757'
```

## Formalization Notes

This document records two minor statement discrepancies encountered while formalizing
`arXiv:2603.08757v1` (`BACPCem_4.tex`), together with the exact
hypotheses formalized and compiling counterexamples on concrete convex polygons.

### 1. Ambient Vector-Space Reading of Lemma 2.11 and Remark 3.4(a)

- **Location**: `BACPCem_4.tex`, lines 337--344 and lines 501--503
  (`\label{R:PolCoSys}`(a)), `arXiv:2603.08757v1`.
- **Source statement**: Lemma 2.11 asserts that if the barycentric property
  $a = \sum_{v \in V} p(a, v) v$ holds with $p(a, v) \in I = [0, 1]$, then
  the partition of unity property $\sum_{v \in V} p(a, v) = 1$ follows, by
  applying the constant barycentric homomorphism $k : A \to \{1\}$.
- **Discrepancy note**: Within the intrinsic theory of barycentric algebras, a barycentric
  combination $\sum_{v \in V} p(a, v) v$ is by construction evaluated via a probability
  distribution in the free barycentric algebra $VB$ (Section 2.3.2), in which case applying the
  constant barycentric homomorphism $k : A \to \{1\}$ indeed recovers $\sum_{v \in V} p(a, v) = 1$
  (`Papers.arxiv_2603_08757.isPartitionOfUnity_of_isIntrinsicCoordKernel`). However, when
  $\Pi \subseteq W$ is realized as a convex polytope in a real vector space $W$ with chosen origin
  $0 \in \Pi$ (as in Remark 3.2 at lines 474--481 and Example 4.16, where $\mathbf{v}_1 = (0, 0)$)
  and `\label{E:brycmbkn}` is read literally as a vector-space linear combination
  $\sum_{v \in V} p(a, v) v = a$ with $p(a, v) \in [0, 1]$, the constant map $x \mapsto 1$ is
  affine rather than linear, so vector linear precision alone does not imply partition of unity.
  The deduction does hold in a real vector space whenever $\Pi$ lies in an affine hyperplane
  $\ell^{-1}(\{1\})$ (`Papers.arxiv_2603_08757.isPartitionOfUnity_of_hyperplane_linear_precision`),
  for example after homogeneous lifting $x \mapsto (1, x) \in \mathbb{R} \times W$.
- **Compiling counterexample**: On the strictly positively convex quadrilateral `quadPoly` of
  Example 4.16, whose first vertex is $\mathbf{v}_1 = (0, 0)$, the kernel
  `Papers.arxiv_2603_08757.quadOriginCounterexampleKernel` (in
  `Papers/arxiv_2603_08757/Counterexamples.lean`) agrees with the chordal coordinate kernel of
  $\delta = \{1 \wedge 3\}$ away from $(0, 0)$ and assigns all four weights to $0$ at $(0, 0)$. It
  satisfies ambient vector linear precision everywhere on `quadPoly.hull ℝ`
  (`quadOriginCounterexample_linear_precision`), while failing partition of unity at $(0, 0)$
  (`quadOriginCounterexample_not_partitionOfUnity`).
- **Formalization**: `IsIntrinsicCoordKernel` and `IsCoordSystem` adopt the paper's intrinsic
  barycentric combination reading, proved equivalent on convex subsets of a real vector space to
  the conjunction of partition of unity and vector linear precision (`isCoordSystem_convex_iff`).

### 2. Empty-Set Edge Case in Lemma 4.14(c)

- **Location**: `BACPCem_4.tex`, lines 1567--1583 and 1609--1610 (`\label{L:RcStOdot}`(c)),
  `arXiv:2603.08757v1`.
- **Source statement**: For $S \subset T_\delta$, $\tau \in T_\delta$, $\mathbf{a} \in \Pi$, and
  $\mathbf{v} \in V$, Lemma 4.14(c) states that if $\mathbf{a}$ lies in all
  $\rho \in S \cup \{\tau\}$, then
  $$
  \langle \mathbf{a} | \bigodot_{\sigma \in S \cup \{\tau\}} \mathds{1}_\sigma \cdot |\mathbf{v}\rangle_\sigma
  = \langle \mathbf{a} | \bigodot_{\sigma \in S} \mathds{1}_\sigma \cdot |\mathbf{v}\rangle_\sigma.
  $$
  The proof asserts $\langle \mathbf{a} | \mathds{1}_{\tau \cap \bigcup \{\sigma \mid \sigma \in S\}} \rangle = 1$
  and $\langle \mathbf{a} | \mathds{1}_\tau \rangle = 1$.
- **Discrepancy note**: When $S = \varnothing$, the hypothesis "$\mathbf{a}$ lies in all
  $\rho \in \varnothing \cup \{\tau\} = \{\tau\}$" reduces to $\mathbf{a} \in \tau$, whereas
  $\bigcup \{\sigma \mid \sigma \in \varnothing\} = \varnothing$, so
  $\langle \mathbf{a} | \mathds{1}_{\tau \cap \varnothing} \rangle = 0 \ne 1$. In Theorem 4.15
  (lines 1701--1705), Lemma 4.14(c) is only ever invoked for $S = \{\tau_1, \dots, \tau_{k-1}\}$
  with $k \ge 2$, where $S$ is nonempty. Adding the missing hypothesis $S \ne \varnothing$
  (`S.Nonempty`) repairs Lemma 4.14(c) completely without affecting any downstream application.
- **Compiling counterexample**: `Papers.arxiv_2603_08757.quadEmptyOdotCounterexample` (in
  `Papers/arxiv_2603_08757/Counterexamples.lean`) exhibits `quadPoly`, `quadDecompDiag02`,
  $S = \varnothing$, $\tau = 1 \wedge 2 \wedge 3 \in T_\delta$, and $\mathbf{a} = \mathbf{v}_1$,
  for which $\mathbf{a}$ lies in every $\rho \in S \cup \{\tau\}$ while the left-hand side equals
  $1$ (`regionOdot_singleton_vertex_eq_one`) and the right-hand side equals $0$
  (`regionOdot_empty`).
- **Formalization**: `Papers.arxiv_2603_08757.regionOdot_insert_eq_of_forall_mem` includes the
  explicit hypothesis `hS : S.Nonempty`.
