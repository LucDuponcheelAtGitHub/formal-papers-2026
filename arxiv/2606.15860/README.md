# Lean 4 Formalization of `arXiv:2606.15860v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of all mathematical definitions, constructions,
intermediate lemmas, propositions, remarks, and theorems of:

> Ryosuke Mizuno, *New lower bounds for the degree/diameter problem via interaction with a
> browser-accessible LLM*, `arXiv:2606.15860v1` (2026).

All declarations in `Papers/arxiv_2606_15860/` reside inside `namespace Papers.arxiv_2606_15860`
and compile unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms and zero unproved hypotheses.

## Formalization Notes

No mathematical discrepancies or statement discrepancies were found in `arXiv:2606.15860v1`. Every
compiled definition, lemma, proposition, remark, and theorem in Section 2 and Appendix A holds as
stated, and all finite certificate conditions in Appendix A.5 (`864` base pair–voltage
nonbacktracking walk targets over $C_4 \times C_6$) and Appendix A.6 (`324` reduced-word
controllability determinants of order $5$ over $\mathbb{F}_3$ and $\mathbb{F}_4$) are verified in
Lean under standard Lean axioms.

## Source & Attribution

- **Title**: *New lower bounds for the degree/diameter problem via interaction with a browser-accessible LLM*
- **Author(s)**: Ryosuke Mizuno
- **Copyright**: Copyright © 2026 Ryosuke Mizuno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15860 (`arXiv:2606.15860v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

Sections 3–7 and Appendix B of `arXiv:2606.15860v1` document the browser-LLM dialogue process,
meta-level user interventions, and supplementary verification script layout. Every mathematical
definition, lemma, proposition, remark, and theorem in Section 2 and Appendix A (`\S A.1`–`\S A.7`,
together with the finite certificate verifications summarized in `\S A.8`) is formalized in full on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Degree/diameter extremal function and Moore diameter bound**
  (`PaperLib/Combinatorics/SimpleGraph/DegreeDiameter.lean`):
  `SimpleGraph.degreeDiameterOrderSet`, `SimpleGraph.degreeDiameterMaxOrder` ($N(\Delta, D)$),
  `SimpleGraph.card_le_mooreBoundOdd_of_diam_le`, `SimpleGraph.mooreBoundOdd_eq_div`
  ($\frac{\Delta(\Delta - 1)^D - 2}{\Delta - 2}$ for $\Delta \ge 3$), and universe-polymorphic
  order transfer `SimpleGraph.card_le_degreeDiameterMaxOrder`.
- **Multigraphs, nonbacktracking walks, and abelian voltage lifts** (`Defs.lean`,
  `VoltageLift.lean`):
  `multigraphOfBoundary` into `Graph V E`, `IsNonbacktrackingMultigraphWalk` on `Graph.Walk`,
  `IsNonbacktrackingSimpleWalk` on `SimpleGraph.Walk`, `IsExactNBController`, `DirectedEdge`,
  `VoltageAssignment`, orientation-independent quotient `VoltageLiftEdge`, `voltageLift`,
  `voltageLiftSimpleGraph`, `voltageSum`, the coset walk-lifting lemma
  `exists_nb_multigraphWalk_voltageLift_of_forall_voltageSum`, multigraph
  simplicity criterion `simple_voltageLift_iff`, degree preservation
  `isRegularOfDegree_voltageLiftSimpleGraph_of_forall_degree`, and closed-walk voltage
  connectivity `connected_voltageLiftSimpleGraph_of_closedWalkVoltageSubgroup_eq_top`.
- **The $144$-vertex $C_4 \times C_6$ voltage-lift controller** (`Controller144.lean`):
  the $6$-vertex, $12$-edge $4$-regular loopless base multigraph `baseMultigraph` and voltage
  assignment `baseVoltage` into `ZMod 4 × ZMod 6`, the $144$-vertex lift
  `controllerMultigraph` and `controllerGraph`, explicit inverse-consistent labeling
  `controllerLabeling`, closed-walk subgroup generation by $(0, 5)$ and $(1, 2)$, kernel
  verification of all $6 \times 6 \times 24 = 864$ base pair–voltage length-$5$ nonbacktracking
  walk conditions (`baseMultigraph_exists_nb5_walk_of_voltage`), and `controllerGraph_properties`.
- **Symmetric alphabets, Petersen $2$-factor labelings, and route-chart lifts** (`Defs.lean`,
  `RouteChartLift.lean`):
  `SymmetricAlphabet`, `fourSymbolAlphabet`, `IsReducedWord`, `InverseConsistentLabeling`,
  `walkWord`, `isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk`, existence of
  inverse-consistent labelings for every finite $2r$-regular simple graph
  `nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul` (combining Petersen's
  $2$-factor theorem `SimpleGraph.isKFactorable_two_of_isRegularOfDegree` and Veblen's cycle
  decomposition `SimpleGraph.forall_even_degree_iff_hasCycleDecomposition`), `RouteChart` over
  `Matrix.GeneralLinearGroup (Fin s) Fq`, `wordMatrix`, `controllabilityMatrix`,
  `RouteChart.IsUniversal`, `routeChartLiftMultigraph`, `routeChartLift`, `\label{lem:lift}`
  (`routeChartLiftMultigraph_simple`, `routeChartLift_isRegularOfDegree`,
  `routeChartLift_connected`, `routeChartLift_diam_le`, `card_routeChartLift_verts`), the
  permutation-voltage formulation `chartStepPerm` (`\S A.4` Remark), and the route-chart lift
  principle `routeChartLift_principle`.
- **Universal route charts on $\mathbb{F}_3^5$ and $\mathbb{F}_4^5$** (`UniversalCharts.lean`):
  exact count `card_reducedWords_five_fourSymbolAlphabet` ($= 324$), `routeChartGF3` and
  `routeChartGF3_isUniversal` over `ZMod 3`, and `routeChartGF4` /
  `routeChartAdjoinRootGF4` with `routeChartGF4_isUniversal` and
  `routeChartAdjoinRootGF4_isUniversal` over both `GaloisField 2 2` and
  $\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ (`AdjoinRoot gf4Poly`) using the canonical
  encoding `TauCeti.finFourEquiv`.
- **Main graphs and lower bounds** (`MainTheorem.lean`):
  `graphG3` ($12$-regular, $34{,}992$ vertices, $\mathrm{diam}(G_3) = 5$), `graphG4` ($16$-regular,
  $147{,}456$ vertices, $\mathrm{diam}(G_4) = 5$), `main_explicit_graphs`, and
  `degree_diameter_lower_bounds` (`\label{thm:bounds}`:
  $N(12, 5) \ge 34{,}992$ and $N(16, 5) \ge 147{,}456$).

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_15860.lean` | Root umbrella exporting the complete formalization |
| `Papers/arxiv_2606_15860/Defs.lean` | Core definitions |
| `Papers/arxiv_2606_15860/VoltageLift.lean` | Appendix A.1–A.2 walk lifting, simplicity, regularity, and closed-walk connectivity |
| `Papers/arxiv_2606_15860/Controller144.lean` | Appendix A.5 $6$-vertex base multigraph, $C_4 \times C_6$ voltage lift, and `\label{prop:controller}` |
| `Papers/arxiv_2606_15860/RouteChartLift.lean` | Section 2.3 & Appendix A.3–A.4 Petersen labeling existence, permutation-voltage Remark, and `\label{prop:lift}` |
| `Papers/arxiv_2606_15860/UniversalCharts.lean` | Appendix A.6 universal route charts on $\mathbb{F}_3^5$ and $\mathbb{F}_4^5$ |
| `Papers/arxiv_2606_15860/MainTheorem.lean` | Section 2.2 `\label{thm:main}` ($G_3, G_4$) and Appendix A.7 `\label{thm:bounds}` ($N(12, 5) \ge 34{,}992$, $N(16, 5) \ge 147{,}456$) |
