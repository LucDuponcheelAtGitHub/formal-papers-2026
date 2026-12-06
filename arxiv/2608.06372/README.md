# Squarefree Matrix Formulas for the $CWR$ Invariant of Alternating Knots and Links

Lean 4 formalization of `arXiv:2608.06372` (`arXiv:2608.06372v1`, submitted 2026-08-06) inside
`namespace Papers.arxiv_2608_06372`.

## Source & Attribution

- **Title**: *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and Links*
- **Author(s)**: Michał Jabłonowski (Michal Jablonowski)
- **Copyright**: Copyright © 2026 Michal Jablonowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06372 (`arXiv:2608.06372`, `arXiv:2608.06372v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2608_06372/` reside in `namespace Papers.arxiv_2608_06372` and
are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.PDCode`,
`TauCeti.OrientedPDCode`, `SimpleGraph`, `Matrix`, `MvPolynomial`, `Polynomial`, `PowerSeries`),
covering every definition, lemma, proposition, theorem, corollary, remark identity, and worked
example in Sections 2–7 on finite simple loopless weighted graphs, consolidated Tait graphs of
alternating planar diagrams, and well-defined link-level invariants on the quotient type
`AlternatingLink` (via Reidemeister invariance of $CWR$ sequences in
`PaperLib.KnotTheory.PDCode.TaitGraph.Invariance`).

## Axioms

All purely graph-theoretic, weighted-matrix, formal power-series, and diagram-level theorems in
Sections 2–7 (including crossing-number well-definedness on `AlternatingLink` via
Kauffman–Murasugi–Thistlethwaite crossing-minimality) are proved strictly under Lean 4's standard
foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

Link-level well-definedness of `cbLink`, `cwLink`, `cwr`, `wrp`, `writhe`, and `cwrTrimmed` on the
Reidemeister quotient `AlternatingLink` (and downstream link-level corollaries) additionally relies
on a single audited `PaperLib` literature megatheorem:

- `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` (kernel axiom
  `_private.PaperLib.KnotTheory.PDCode.TaitGraph.Invariance.0.PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv.megatheoremAx`),
  formalizing Reidemeister invariance of the $CWR$ sequence on non-split reduced planar alternating
  link diagrams (M. Jabłonowski, *J. Knot Theory Ramifications* **33** (2024), 2450052, Theorem 2.1;
  Menasco–Thistlethwaite, *Ann. of Math.* **138** (1993)), cited as background Theorem 2.4 in
  `arXiv:2608.06372`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_06372/Defs.lean` | Section 2 (`sec:cwr-background`) | `IsReducedAlternatingLinkDiagram`, `AlternatingLink` quotient carrier, `cbLink`, `cwLink`, `cwr`, `cwrRat`, trailing-zero-trimmed `cwrTrimmed`, `wrp`, Theorem 2.4 (`thm:cwr-invariance`), Remark 2.6 (`rem:cr-writhe`), Equations (2.1)–(2.2), and Proposition 2.10 (`prop:cwr23`) |
| `Papers/arxiv_2608_06372/SquarefreeDefs.lean` | Sections 2–3 (`def:sq`, `rem:vertex-order`) | `weightedAdjMatrix`, `cycleWeight`, `cycleWeightSum`, consolidated Tait-graph matrix bridges, `IsSquarefreeMonomial`, `squarefreePart`, `squarefreeExtract`, `vertexVarMatrix`, and vertex-relabelling similarity invariance |
| `Papers/arxiv_2608_06372/CycleExtraction.lean` | Section 3 (`sec:vertex-variables`) | Lemma 3.2 (`lem:walk-expansion`), Theorem 3.4 (`thm:sq-extraction`), diagram-level Corollary 3.5 (`cor:cwrk-sq`), and Remark 3.6 (`rem:k12`, including `evenExpHalf` recovery of $CB_2(w, r)$) |
| `Papers/arxiv_2608_06372/LogDet.lean` | Sections 3–4 (`sec:logdet`) | Link-level Corollary 3.5 (`cor:cwrk-sq`), Definition 4.1 (`logDetSeries`), Lemma 4.2 (`lem:logdet-trace`), Theorem 4.3 (`thm:logdet-main`, `cycleGeneratingPoly`), Corollary 4.5 (`cor:cwr-logdet`), Corollary 4.6 (`cor:wrp` at $t = 1$), and Remark 4.7 (`rem:role-of-x`) |
| `Papers/arxiv_2608_06372/InclusionExclusion.lean` | Section 5 (`sec:inclusion-exclusion`) | `principalSubmatrix`, `indicatorVec`, Lemma 5.2 (`lem:restriction`), Lemma 5.3 (`lem:mobius`), Theorem 5.4 (`thm:incl-excl` double-sum, binomial-sum, and link forms), Corollary 5.5 (`cor:incl-excl-det`), and Remark 5.6 (`rem:hamiltonian`) |
| `Papers/arxiv_2608_06372/LowOrder.lean` | Section 6 (`sec:low-order`) | Proposition 6.1 (`prop:k3`), Hadamard operators `eightPhiFour` / `phiFour` and `tenPhiFive` / `phiFive`, Theorem 6.2 (`thm:cwr4`), Remark 6.3 (`rem:cwr4-walks`), Theorem 6.5 (`thm:cwr5`), and Remark 6.6 (`rem:cwr5-unweighted`) |
| `Papers/arxiv_2608_06372/Examples.lean` | Section 6 (`ex:k7a1-again`, `ex:k7a1-cwr5`) | Complete symbolic verifications on the $4 \times 4$ white and $5 \times 5$ black consolidated Tait matrices of the knot $K7a1$, plus concrete evaluations on trefoil, Hopf, and figure-eight links |
| `Papers/arxiv_2608_06372/OddCycles.lean` | Section 7 (`sec:odd-cycles`) | Proposition 7.1 (`prop:cwr-bipartite` five-way `List.TFAE` including algebraic `rootMultiplicity` and geometric `eigenspace` symmetry), Corollary 7.2 (`cor:first-odd-cwr`), and Remark 7.3 (`rem:q1`) |
