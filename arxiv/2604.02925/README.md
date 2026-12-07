# Formalization of arXiv:2604.02925 — *On the Maximum Volume Solid Wrappable by a Given Sheet of Paper*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the maximum volume solid wrappable by a given sheet of paper*
- **Author(s)**: R. Nandakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.02925v1 (`arXiv:2604.02925v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work (Apache-2.0 for the Lean 4 formalization). No endorsement by or affiliation with the original authors or copyright holders is implied.

**Source Paper**: R. Nandakumar, *On the Maximum Volume Solid Wrappable by a Given Sheet of Paper*
(`arXiv:2604.02925v1`, `math.MG`, `math.CO`, submitted 2026-04-03, updated 2026-04-06;
`wrapping.tex`).  
**Modules**: `Papers/arxiv_2604_02925/{Defs,SphereWrapping,Conjecture,BarrelGeometry,QuestionOne}.lean` (`namespace Papers.arxiv_2604_02925`).  
**Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only);
zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Scope

This formalization covers all definitions, explicit constructions, structural equivalences,
implications, and the resolution of Question 1 in `wrapping.tex`, under both the Section 1
Paragraph 2 path-crossing definition (`Wraps`) and Karasev's Section 1 Paragraph 3 boundary-glued
definition (`BoundaryGluedWraps`):

- **Proved results**:
  - Setup, bounded-interval path equivalence (`wrapsWith_iff_bounded_paths`), Euclidean isometry
    invariance, diameter enclosure (`WrapsWith.subset_closedBall_diam`), finiteness/positivity of
    `maxWrappableVolume`, `maxWrappableConvexVolume`, `maxBoundaryGluedWrappableVolume`, and
    `maxBoundaryGluedWrappableConvexVolume`, and scaled positive-radius ball wrapping for every
    valid planar sheet (`IsSheet.exists_closedBall_wrapped`,
    `IsSheet.exists_closedBall_boundaryGluedWrapped`).
  - The spherical exponential wrap `sphereExpMap` from the closed disk `diskPi` of radius $\pi$
    onto `frontier unitBall3` ($S^2$), with exact area $\pi^3 \in (31, 31.1)$, surface area
    $4\pi$, area ratio $\pi^2 / 4 \in (2.46, 2.47)$, pointwise boundary gluing
    (`boundaryGluedWraps_diskPi_unitBall3`), and failure of neatness (`not_isNeatWrap_sphereExpMap`).
  - The equivalence between the supremum and existential formulations of the main conjecture
    (`mainConjectureFor_iff_existential`, `boundaryGluedMainConjectureFor_iff_existential`) via the
    convex-solid denting lemma (`exists_nonConvex_dimple_of_convex`), together with the
    non-attainment implications (`mainConjectureFor_of_not_supremumAttained`,
    `mainConjectureExistentialFor_of_not_supremumAttained`, and their `boundaryGlued*` counterparts)
    and specialization to convex sheets (`mainConjecture_implies_constrained`,
    `boundaryGluedMainConjecture_implies_constrained`).
  - Affirmative resolution of Question 1 (`diskPiWrapsLargerNonConvex_true` and the
    pointwise boundary-glued strengthening `diskPiBoundaryGluedWrapsLargerNonConvex_true`) via an
    explicit dimpled axisymmetric barrel `nonConvexBarrel` of volume $> \frac{4}{3}\pi$.
  - Multi-layered wrapping (`IsLayeredWrap`), equivalence at $k = 1$, a $2$-layered pointwise
    boundary-glued wrapping witness (`isLayeredWrap_two_diskPi_halfBall`,
    `isPointwiseBoundaryGlued_doubleSphereExpMap`), and the obstruction showing `sphereExpMap` is
    not $2$-layered (`not_isLayeredWrap_two_sphereExpMap`).
- **Open conjectures and qualitative remarks**:
  - The main claim (`Papers.arxiv_2604_02925.MainConjecture`,
    `Papers.arxiv_2604_02925.BoundaryGluedMainConjecture`), its convex-sheet specialization
    (`Papers.arxiv_2604_02925.ConstrainedMainConjecture`,
    `Papers.arxiv_2604_02925.BoundaryGluedConstrainedMainConjecture`), and the attainment question
    (`Papers.arxiv_2604_02925.AttainmentConjecture`,
    `Papers.arxiv_2604_02925.BoundaryGluedAttainmentConjecture`) are open conjectures stated as
    `Prop` predicates.
  - Section 3's background literature discussion (Bleecker, Pak, Karasev) and Section 5's
    qualitative singularity question and general $2$-layered maximization question are omitted as
    non-theorem prose/open-ended inquiries.

## Highlights & Mathematical Formulation

- **Canonical Euclidean & Measure-Theoretic Carriers**: Planar sheets (`IsSheet`) and solids
  (`IsSolid`) live on `Set (EuclideanSpace ℝ (Fin 2))` and `Set (EuclideanSpace ℝ (Fin 3))` using
  ambient Lebesgue volume (`Measure.real`) and $2$-dimensional Euclidean Hausdorff measure
  (`μHE[2]`, via `TauCeti.euclideanHausdorffMeasure_sphere`).
- **Topological $1$-Lipschitz Wrapping & Boundary Gluing**: `WrapsWith D B f` enforces
  `LipschitzOnWith 1 f D` and requires every continuous path $\gamma : [0, \infty) \to \mathbb{R}^3$
  from $\partial B$ to infinity to intersect $f(D)$. Boundary gluing (`IsPointwiseBoundaryGlued`,
  `IsBoundaryGlued`, `BoundaryGluedWrapsWith`, `BoundaryGluedWraps`), neat wraps (`IsNeatWrap`),
  and $k$-layered wraps (`IsLayeredWrap`) are modeled directly via topological, metric, and
  measure-theoretic conditions.
- **Explicit Piecewise-Linear Barrel Witnesses**: `BarrelGeometry.lean` and `QuestionOne.lean`
  construct the convex piecewise-linear barrel `convexBarrel` (volume
  $\frac{4078083}{3000000}\pi > \frac{4}{3}\pi$) and non-convex star-convex dimpled barrel
  `nonConvexBarrel` (volume $\ge \frac{4072083}{3000000}\pi > \frac{4}{3}\pi$) together with
  explicit piecewise-linear $1$-Lipschitz maps `convexBarrelMap` and `nonConvexBarrelMap` from
  `diskPi` onto their boundaries, collapsing $\partial(\mathrm{diskPi})$ to a single point.

## Module Architecture

| Module | Role & Source Coverage |
|:--- |:--- |
| `Defs.lean` | Sections 1, 2, and 5 (item 2): `IsSheet`, `IsSolid`, `WrapsWith`, `Wraps`, `IsPointwiseBoundaryGlued`, `IsBoundaryGlued`, `BoundaryGluedWrapsWith`, `BoundaryGluedWraps`, `IsNeatWrap`, `IsLayeredWrap`, `maxWrappableVolume`, `maxWrappableConvexVolume`, `maxBoundaryGluedWrappableVolume`, `maxBoundaryGluedWrappableConvexVolume`, bounded-path equivalence, diameter enclosure bound, and supremum bounds. |
| `SphereWrapping.lean` | Sections 3, 4, and 5 (item 2): `radialRevMap` $1$-Lipschitz criterion, `sphereExpMap` onto $S^2$ with area ratio $\approx 2.47$, boundary gluing, and non-neatness, scaled/clamped ball wrapping and strict positivity of `maxWrappableVolume` and `maxBoundaryGluedWrappableVolume` for every sheet, and $2$-layered wrap witnesses (`doubleSphereExpMap`) vs. obstructions. |
| `Conjecture.lean` | Sections 2 and 5 (item 3): `MainConjecture`, `MainConjectureExistentialFor`, `ConstrainedMainConjecture`, `AttainmentConjecture`, their `BoundaryGlued*` counterparts, the convex-solid denting lemma (`exists_nonConvex_dimple_of_convex`), equivalences (`mainConjectureFor_iff_existential`, `boundaryGluedMainConjectureFor_iff_existential`), and non-attainment implications. |
| `BarrelGeometry.lean` | Supporting geometry for Section 4 Question 1: piecewise-linear curve arc-length lemma (`plCoord_sq_diff_le`), Fubini slice integration (`volume_real_slice_closedBall`), and exact/bounded volumes for `convexBarrel` and `nonConvexBarrel`. |
| `QuestionOne.lean` | Section 4 Question 1 and statement discrepancy: explicit $1$-Lipschitz boundary-glued wraps of `convexBarrel` and `nonConvexBarrel` by `diskPi`, proof of `DiskPiWrapsLargerNonConvex` and `DiskPiBoundaryGluedWrapsLargerNonConvex`, and counterexample/repair theorems for lines 111–113 of `wrapping.tex` (both with and without boundary gluing). |

## Formalization Notes

### Modeling Clarifications (`wrapping.tex`, Sections 1 and 5)

1. **Non-degenerate planar sheets (`IsSheet`, `wrapping.tex:34–37`)**:
   `wrapping.tex` specifies a connected planar region $D \subset \mathbb{R}^2$ that is
   non-degenerate in having positive area and no infinitely thin parts. In `Defs.lean`,
   `IsSheet D` formalizes this as `IsCompact D ∧ closure (interior D) = D ∧ IsConnected (interior D)`.
   Compactness guarantees finite diameter and hence a finite wrappable volume supremum
   (`Wraps.volume_real_le_of_isSheet`), regular closedness (`closure (interior D) = D`) rules out
   $1$-dimensional tendrils, and connected nonempty interior rules out $0$-width pinch bottlenecks
   while ensuring positive area (`IsSheet.volume_pos`) and connectedness (`IsSheet.isConnected`).

2. **Path-crossing wrapping vs. Karasev's boundary-gluing condition (`Wraps` / `BoundaryGluedWraps`, `wrapping.tex:39–49`)**:
   Section 1 of `wrapping.tex` gives both a topological path-crossing definition (`lines 39–44`)
   without boundary conditions and Karasev's closed-surface formulation (`lines 46–49`) requiring
   $\partial D$ to be glued to itself in the image. Both are formalized side by side:
   - `WrapsWith`, `Wraps`, `maxWrappableVolume`, `MainConjecture`, `ConstrainedMainConjecture`,
     `AttainmentConjecture`, and `DiskPiWrapsLargerNonConvex` capture the Paragraph 2 path-crossing
     formulation.
   - `BoundaryGluedWrapsWith`, `BoundaryGluedWraps`, `maxBoundaryGluedWrappableVolume`,
     `BoundaryGluedMainConjecture`, `BoundaryGluedConstrainedMainConjecture`,
     `BoundaryGluedAttainmentConjecture`, and `DiskPiBoundaryGluedWrapsLargerNonConvex` enforce
     Karasev's Paragraph 3 boundary-gluing condition (`IsBoundaryGlued`, permitting isolated crease
     vertices where a dense subset of $\partial D$ is glued).
   All explicit wrapping witnesses (`sphereExpMap`, `doubleSphereExpMap`, `convexBarrelMap`,
   `nonConvexBarrelMap`, and the clamped scaled sphere maps in
   `IsSheet.exists_closedBall_boundaryGluedWrapped`) satisfy the stronger pointwise gluing property
   `IsPointwiseBoundaryGlued`.

3. **Multi-layered wrapping (`IsLayeredWrap`, `wrapping.tex:124–128`)**:
   Section 5 item 2 characterizes a $k$-layered wrap as requiring every path from infinity to
   $\partial B$ to cross the image of $D$ at least $k$ times. `IsLayeredWrap k D B f` models $k$
   crossings via $k$ pairwise disjoint domain subsheets `layers : Fin k → Set (EuclideanSpace ℝ (Fin 2))`
   with `layers i ⊆ D`, each obstructing every escape path from $\partial B$ to infinity. Expressing
   layering in the domain $D$ rather than via $k$ distinct crossing times in $\mathbb{R}^3$
   accommodates flush, zero-gap coincident image layers (such as `doubleSphereExpMap` in
   `isLayeredWrap_two_diskPi_halfBall`), while still ruling out single-cover wraps
   (`not_isLayeredWrap_two_sphereExpMap`).

### Section 4 Question 1 Discussion (`wrapping.tex:111–113`)

1. **Exact Source Location**: `wrapping.tex` (`arXiv:2604.02925v1`, submitted 2026-04-03, updated
   2026-04-06), Section 4 (*A key subquestion: wrapping a sphere with a disk*), lines 111–113
   (immediately following Question 1):
   > *"A positive answer to this subquestion would constitute the first concrete instance of the
   > main conjecture, for the specific case of a disk sheet."*

2. **Note**: In Section 2 (`lines 59–66`), the main conjecture for a given planar
   sheet $D$ states that no convex compact connected solid wrappable by $D$ attains the supremum
   `maxWrappableVolume D`, or equivalently that for *every* convex solid $B$ wrappable by $D$ there
   exists a non-convex solid $B'$ wrappable by $D$ with $\mathrm{Vol}(B') > \mathrm{Vol}(B)$.

   Question 1 (`lines 98–101`) asks only whether the disk $D = \overline{B}(0, \pi)$ wraps a
   non-convex solid of volume strictly greater than $\frac{4}{3}\pi = \mathrm{Vol}(B^3)$. A
   positive answer to Question 1 does not establish the main conjecture for $D = \overline{B}(0,
   \pi)$, because the unit ball $B^3$ does not maximize volume among convex solids wrappable by a
   disk of radius $\pi$.

3. **Machine-Checked Witnesses**: All declarations below live in
   `Papers/arxiv_2604_02925/QuestionOne.lean` on the canonical Euclidean carriers `diskPi` (verified
   to satisfy `IsSheet` via `isSheet_diskPi`), `unitBall3`, `convexBarrel`, and `nonConvexBarrel`:
   - `Papers.arxiv_2604_02925.exists_convex_wrappedBy_diskPi_volume_gt_unitBall` (and
     `Papers.arxiv_2604_02925.exists_convex_boundaryGluedWrappedBy_diskPi_volume_gt_unitBall`) proves
     that `Papers.arxiv_2604_02925.convexBarrel` is a compact, connected, convex solid
     (`isSolid_convexBarrel`, `convex_convexBarrel`) wrappable by `diskPi` (`wraps_diskPi_convexBarrel`,
     `boundaryGluedWraps_diskPi_convexBarrel`, and pointwise boundary-glued via
     `isPointwiseBoundaryGlued_convexBarrelMap`) whose volume is
     $\frac{4078083}{3000000}\pi > \frac{4}{3}\pi$ (`volume_real_convexBarrel_eq`,
     `volume_real_convexBarrel_gt`).
   - `Papers.arxiv_2604_02925.questionOne_witness_not_max_among_convex` (and
     `Papers.arxiv_2604_02925.questionOne_boundaryGlued_witness_not_max_among_convex`) further
     exhibits that the affirmative Question 1 witness `nonConvexBarrel` (which also admits a
     pointwise boundary-glued wrap of volume $> \frac{4}{3}\pi$) itself satisfies
     $\mathrm{Vol}(\mathrm{nonConvexBarrel}) < \mathrm{Vol}(\mathrm{convexBarrel})$. Thus a single
     non-convex solid surpassing the unit ball does not establish that no convex solid attains
     `maxWrappableVolume diskPi` (or `maxBoundaryGluedWrappableVolume diskPi`).

4. **Amended Statements**:
   - **Specialization at the unit ball**:
     `Papers.arxiv_2604_02925.mainConjectureFor_diskPi_at_unitBall` (and
     `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_diskPi_at_unitBall`) formalizes what a
     positive answer to Question 1 directly proves—namely, the existential conclusion of the main
     conjecture for `diskPi` specialized to the single convex solid `B = unitBall3`.
   - **Sufficient condition for the disk-sheet conjecture**:
     `Papers.arxiv_2604_02925.mainConjectureFor_of_beats_convexSup` (and
     `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_of_beats_convexSup`) proves that for
     any valid sheet $D$ (and in particular `diskPi`), exhibiting a wrappable solid $B'$ with
     $\mathrm{Vol}(B') > \mathrm{maxWrappableConvexVolume}(D)$ (respectively
     `maxBoundaryGluedWrappableConvexVolume D`)—rather than merely $\mathrm{Vol}(B') > \frac{4}{3}\pi$—suffices
     to deduce `MainConjectureFor D` (respectively `BoundaryGluedMainConjectureFor D`).
