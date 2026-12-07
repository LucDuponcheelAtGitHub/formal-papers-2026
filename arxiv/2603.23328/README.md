# Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows Conjecture (`arXiv:2603.23328v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below correspond to `gp2-1.tex` (`arXiv:2603.23328v1` / `arXiv:2603.23328v1`).

### 1. Section 3.1 Small-Circle Expansion: Single Decagonal Great Circle vs. All Six Decagonal Great Circles

- **Compiled location**: Section 3.1 (*Counterexample 1: 50-point expansion of the icosidodecahedron*, `gp2-1.tex` line 211).
- **Statement note**: The prose description writes:
  > *"Next we consider all pairs of points of icosidodecahedron that lie at a spherical distance of $2\pi/5$, which is double the angular distance between adjacent vertices on the 6 great circles of icosidodecahedron (they are different from the 10 great circles mentioned above). For each such pair of points we intersect the two corresponding small circles. This produces new points on $S^2$ that, together with the original 30, form a set of 50 points with 40 great-circle triples."*
  On the unit icosidodecahedron $\mathcal{ICOS} \subseteq S^2$, each of the 6 decagonal great circles contains 10 vertices and 10 unordered pairs at spherical distance $2\pi / 5$ ($\langle p, q \rangle = (\varphi - 1) / 2$), giving 60 such unordered pairs in total across $\mathcal{ICOS}$. Intersecting the small circles $\langle x, p \rangle = -1 / 2$ and $\langle x, q \rangle = -1 / 2$ over **all** pairs $p, q \in \mathcal{ICOS}$ at spherical distance $2\pi / 5$ yields 120 new points on $S^2$, forming a 150-point set rather than a 50-point set.
- **Lean counterexample to the literal all-pairs cardinality**:
  - `Papers.arxiv_2603_23328.ce1AllCirclesExpansionSet` in [`Counterexample1Coords.lean`](Papers/arxiv_2603_23328/Counterexample1Coords.lean) defines the union of `icosidodecahedronSet` with all intersections `smallCircleNegHalf p ∩ smallCircleNegHalf q` ranging over all pairs $p, q \in \mathcal{ICOS}$ at spherical distance `InnerProductGeometry.angle p q = 2 * Real.pi / 5`.
  - `Papers.arxiv_2603_23328.ncard_ce1AllCirclesExpansionSet` and `Papers.arxiv_2603_23328.ce1AllCirclesExpansionSet_ncard_ne_fifty` prove `ce1AllCirclesExpansionSet.ncard = 150` and `ce1AllCirclesExpansionSet.ncard ≠ 50`.
- **Formalized statement**:
  - Restricting the pairs $p, q \in \mathcal{ICOS}$ at spherical distance $2\pi / 5$ to **one** fixed decagonal great circle of $\mathcal{ICOS}$ (`icosDecagonalCircle`, the 10 vertices orthogonal to $(\varphi, 1, 0)$, corresponding to the 5 shared antipodal edge-orbits) produces 20 new points on $S^2$ whose union with `icosidodecahedronSet` is the exact 50-point set `counterexample1Set` (`counterexample1Set_eq_singleCircleExpansion`, `ncard_counterexample1Set`), with 40 unordered great-circle triples (`ce1SphereTriples_ncard`) and antipodal quotient decomposing into `SimpleGraph.petersenGraph` and the $10$-vertex Möbius ladder sharing a $5$-edge perfect matching (`ce1OldTripleGraphIsoPetersen`, `ce1NewTripleGraphIsoMobiusLadder`, `isPerfectMatching_petersenSharedSubgraph`, `isPerfectMatching_mobiusSharedSubgraph`).
  - Both the 50-point single-circle expansion `counterexample1Set` and the 150-point all-circles expansion `ce1AllCirclesExpansionSet` admit no nowhere-zero $5$-flow labeling (`not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five`, `not_exists_isSphereNowhereZeroKFlowOn_ce1AllCirclesExpansionSet_five`), so either version refutes `JainSphereNZ5FlowConjecture`.

### 2. Section 3.2 Pruned Base Triples vs. Induced Great-Circle Triples on the 36-Point Set

- **Compiled location**: Section 3.2 (*Counterexample 2: 36-point construction based on square root arithmetic*, `gp2-1.tex` line 236).
- **Statement note**: After iterative pruning, the text states *"we finally converge to a subset of 36 points and 13 triples"*. On the resulting 36-point subset `counterexample2Set` (`18` antipodal point-pairs in `Sphere2`), the `13` pruned constraints (`ce2Triple` in [`Counterexample2.lean`](Papers/arxiv_2603_23328/Counterexample2.lean)) represent `13` antipodal pairs of equidistant great-circle triples (`26` unordered sphere triples). However, classifying all equidistant great-circle triples induced by `counterexample2Set` itself yields an additional antipodal pair (`ce2AllBaseTriple 13 = ((0, false), (8, false), (6, true))` and its antipode), for `14` antipodal base triple-pairs (`28` unordered great-circle triples on `Sphere2`).
- **Lean verification and full-triple handling**:
  - `Papers.arxiv_2603_23328.ce2Triple_isEquidistantGreatCircleTriple` verifies all `13` pruned base triples, and `Papers.arxiv_2603_23328.card_ce2UnorderedTriples` and `Papers.arxiv_2603_23328.ce2SphereTriples_ncard` prove that the complete set of unordered equidistant great-circle triples induced on `counterexample2Set` has exact cardinality `28` (`≠ 13`).
  - The nowhere-zero `5`-flow obstruction (`not_exists_ce2_zmod5_flow`, `not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five`) requires only the `13` triples of `ce2Triple`, whereas the nowhere-zero `6`-flow witness `ce2NZ6Labeling` (`isSphereNowhereZeroKFlowOn_counterexample2Set_six`) is verified against all `28` induced triples on `counterexample2Set`.

## Source & Attribution

- **Title**: *Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows Conjecture*
- **Author(s)**: Nikolay Ulyanov
- **Copyright**: Copyright © 2026 Nikolay Ulyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23328 (`arXiv:2603.23328v1` / `arXiv:2603.23328v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the definitions, conjectures, conditional implication, polyhedral and algebraic sphere constructions, quotient-graph identifications, and both counterexamples to Jain's second unit vector flows conjecture from `arXiv:2603.23328v1` (`gp2-1.tex`):

- **Open conjectures as `Prop` predicates**: In Section 1, Jain's first unit vector flows conjecture (`Graph.JainUnitVectorFlowConjecture`) and Tutte's $5$-flow conjecture (`Graph.TutteFiveFlowConjecture`, `Graph.TutteCubicFiveFlowConjecture`) are defined as `Prop` predicates in `PaperLib.Combinatorics.NowhereZeroFlow.UnitVectorFlow` and appear only in the conditional implications `tutteCubicFiveFlowConjecture_of_jain` (and `exists_simpleGraph_intFiveFlow_of_jain`) in `Defs.lean` and `tutteFiveFlowConjecture_of_jain` (via the cubic reduction `tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture`) in `CubicReduction.lean`. Jain's second conjecture (`JainSphereNZ5FlowConjecture`) is defined as a `Prop` in `Defs.lean` and unconditionally disproved twice (`not_jainSphereNZ5FlowConjecture_of_counterexample1` and `not_jainSphereNZ5FlowConjecture_of_counterexample2`).
- **Scope notes**:
  - External CNF/PicoSAT solver runs (`200` variables / `19,765` clauses in Section 3.1; `144` variables / `6,710` clauses and `180` variables / `13,048` clauses in Section 3.2) and floating-point search tolerances ($\varepsilon = 10^{-7}$ in Section 4) are replaced in Lean by exact algebraic coordinate proofs over $\mathbb{Q}(\sqrt{5}, \sqrt[4]{5})$ and $\mathbb{Q}(\sqrt{3}, \sqrt{\sqrt{3} - 1})$ together with verified linear elimination in `ZMod 5` and `ℤ` and explicit integer $6$-flow witnesses.
  - Open discussion questions in Section 4 (whether subsets requiring $\pm 6$ exist, minimum counterexample cardinality, restricted algebraic subsets of $S^2$, and general equivalence between nowhere-zero $k$-flows and mod-$k$ flows on $S^2$ subsets) are exploratory remarks rather than theorem claims; for both constructed counterexamples we additionally prove non-existence of nowhere-zero `ZMod 5` labelings (`not_exists_ce1Rep_zmod5_solution`, `not_exists_ce2_zmod5_flow`).
  - See `## Formalization Notes` for geometric formalization notes on Section 3.1 (`gp2-1.tex` line 211) and Section 3.2 (`gp2-1.tex` line 236).

## Module Map

| Source Section (`gp2-1.tex`) | Module | Main Results |
|:--- |:--- |:--- |
| Background on unit vector flows & open flow conjectures | [`PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean) | `Graph.Orientation.IsUnitVectorFlow`, `Graph.not_exists_isUnitVectorFlow_of_isBridge`, `Graph.IsEven.exists_isUnitVectorFlow`, `Graph.JainUnitVectorFlowConjecture`, `Graph.TutteFiveFlowConjecture`, `Graph.TutteCubicFiveFlowConjecture` |
| Section 1 (*Introduction*, lines 147–170) | [`Defs.lean`](Papers/arxiv_2603_23328/Defs.lean) | `Sphere2`, `IsEquidistantGreatCircleTriple`, `isEquidistantGreatCircleTriple_iff_sum_eq_zero`, `IsSphereNowhereZeroKFlowOn`, `IsSphereNowhereZeroKFlow`, `JainSphereNZ5FlowConjecture`, `tutteCubicFiveFlowConjecture_of_jain`, `exists_simpleGraph_intFiveFlow_of_jain` |
| Abstract & Section 1 (cubic reduction to Tutte's full $5$-flow conjecture, lines 120, 161–165) | [`CubicReduction.lean`](Papers/arxiv_2603_23328/CubicReduction.lean) | `forall_exists_isIntKFlow_of_cubic`, `tutteFiveFlowConjecture_of_tutteCubicFiveFlowConjecture`, `tutteFiveFlowConjecture_of_jain` |
| Section 2 (*Icosidodecahedron, Petersen graph and $nz5$-flow*, lines 171–202) | [`Icosidodecahedron.lean`](Papers/arxiv_2603_23328/Icosidodecahedron.lean) | `icosidodecahedronSet`, `icosidodecahedronSet_eq_evenPerm`, `ncard_icosidodecahedronSet`, `icosExampleTriple1`, `icosExampleTriple2`, `icosSphereTriples_ncard`, `icosSphereTriples_containing_ncard`, `icosQuotientGraphIsoPetersen`, `not_exists_intFourFlow_petersenGraph`, `not_exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_four`, `exists_intFiveFlow_petersenGraph`, `exists_isSphereNowhereZeroKFlowOn_icosidodecahedronSet_five` |
| Section 3.1 (*Counterexample 1*, coordinates & small-circle geometry, lines 207–217) | [`Counterexample1Coords.lean`](Papers/arxiv_2603_23328/Counterexample1Coords.lean) | `ce1ParamX`, `ce1ParamY`, `ce1HalfEval_injective`, `counterexample1Set`, `ncard_counterexample1Set`, `two_smul_counterexample1Set_coords`, `smallCircleNegHalf`, `angle_sphere2_eq_two_pi_div_five_iff`, `counterexample1Set_eq_singleCircleExpansion`, `ce1AllCirclesExpansionSet`, `ncard_ce1AllCirclesExpansionSet`, `ce1AllCirclesExpansionSet_ncard_ne_fifty` |
| Section 3.1 (*Counterexample 1*, triples, Möbius ladder & flows, lines 211–223) | [`Counterexample1.lean`](Papers/arxiv_2603_23328/Counterexample1.lean) | `ce1SphereTriples_ncard`, `mobiusLadder10`, `ce1OldTripleGraphIsoPetersen`, `ce1NewTripleGraphIsoMobiusLadder`, `ce1OrbitPartition_union`, `isPerfectMatching_petersenSharedSubgraph`, `isPerfectMatching_mobiusSharedSubgraph`, `not_exists_ce1Rep_zmod5_solution`, `not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five`, `not_jainSphereNZ5FlowConjecture_of_counterexample1`, `exists_isSphereNowhereZeroKFlowOn_counterexample1Set_six` |
| Section 3.2 (*Counterexample 2*, square-root coordinates & 36-point set, lines 224–244) | [`Counterexample2Coords.lean`](Papers/arxiv_2603_23328/Counterexample2Coords.lean) | `ce2RatCandidate`, `ce2SqrtCandidate`, `ce2CandidateCoords`, `ce2AbsVal_strictMono`, `ncard_range_ce2AbsVal`, `ce2AbsVal_mem_candidateCoords`, `ce2CandidateSphereSet_eq_perm_sign`, `counterexample2Set`, `ncard_counterexample2Set`, `counterexample2Set_subset_ce2CandidateSphereSet`, `abs_coord_counterexample2Set_eq_range_ce2AbsVal` |
| Section 3.2 (*Counterexample 2*, triples & flows, lines 236–248) | [`Counterexample2.lean`](Papers/arxiv_2603_23328/Counterexample2.lean) | `ce2Triple_isEquidistantGreatCircleTriple`, `ce2SphereTriples_ncard`, `not_exists_ce2_zmod5_flow`, `not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five`, `not_jainSphereNZ5FlowConjecture_of_counterexample2`, `isSphereNowhereZeroKFlowOn_counterexample2Set_six`, `exists_isSphereNowhereZeroKFlowOn_counterexample2Set_six`, `exists_abs_eq_five_ce2NZ6Labeling` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_23328'
```
