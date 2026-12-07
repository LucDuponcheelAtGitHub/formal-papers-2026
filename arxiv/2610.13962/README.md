# Formalization of `arXiv:2610.13962v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayush Agarwal, *A Power-Diagram Upper Bound for Twenty-Six Variable-Radius Disks in a Square* (`arXiv:2610.13962v1`, 24 August 2026), proving under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that every packing of $26$ positive-radius closed disks with pairwise disjoint interiors in the unit square $Q = [0, 1]^2$ satisfies

$$L \le S_{26} \le U = \sqrt{\frac{2577}{2500} + \frac{11}{\sqrt{3}}},$$

where $L = 263598308491760778318656948544348173039667679824847 / 10^{50} = 2.635983084917607783\ldots$ and $2.716919756 < U < 2.716919757$.

## Formalization Notes

None.

All definitions, propositions, lemmas, and theorems in the source archive (`main.tex`, `arXiv:2610.13962v1`) hold as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Power-Diagram Upper Bound for Twenty-Six Variable-Radius Disks in a Square*
- **Author(s)**: Ayush Agarwal
- **Copyright**: Copyright © 2026 Ayush Agarwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13962 (`arXiv:2610.13962v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, propositions, lemmas, and theorems in the source archive (with compiled root `main.tex`) are formalized and proved inside `namespace Papers.arxiv_2610_13962` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared convex-polygon and Laguerre power-diagram foundations. Both external computational artifacts cited in the manuscript—the exact 50-decimal-place lower-bound packing verification and the outward-rounded rational enclosures in the finite certificate—are verified directly in Lean without external scripts or unproved axioms. Sections outside mathematical proof claims (introductory literature benchmarks, figure rendering, SHA-256 manifest listings, and open problems in the conclusion) are not formalized as propositions.

## Module Map

| Module | Summary & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2610_13962.lean`](Papers/arxiv_2610_13962/) | Public root module importing all sub-modules |
| [`Defs.lean`](Papers/arxiv_2610_13962/Defs.lean) | Unit-square packing predicates, $S_n$, Cauchy–Schwarz area bound (`eq:intro-area-bound`), benchmark constants $L, U$ (`eq:intro-main-bracket`), clipped Laguerre power cells (`eq:disk-in-power-cell`), area partition, half-plane representation |
| [`LowerBound.lean`](Papers/arxiv_2610_13962/LowerBound.lean) | Exact 50-decimal 26-disk configuration, integer wall/pair verification, `isStrictUnitSquareDiskPacking_exactPacking26`, `lowerBound26_le_maxRadiiSum` (`prop:lower-certificate`) |
| [`PolygonInequality.lean`](Papers/arxiv_2610_13962/PolygonInequality.lean) | Outward unit edge normals, exterior angles, containing-polygon area bound (`lem:polygon`, `eq:polygon-area`), half-plane polygonization (`eq:m-range`) |
| [`MarkedAngleCost.lean`](Papers/arxiv_2610_13962/MarkedAngleCost.lean) | Marked-angle tangent/reciprocal costs `markedTanCost` / `markedRecipCost` (`lem:marked-cost`, `eq:ck-definition`), Cauchy–Schwarz bridge (`eq:master-cauchy`), concavity of $g_m$ (`lem:g-concavity`, `eq:g-affine`), balanced 22-cell bound $O(R)$ (`eq:ordinary-balanced`) |
| [`FourTransitions.lean`](Papers/arxiv_2610_13962/FourTransitions.lean) | Simplex functional `invSumTan` concavity (`eq:Phi-concave`), corner relaxation (`eq:Fms`), penalized supremum $H_m$ (`eq:Hm`), scalar bounds and linear envelope (`lem:H-bounds`, `eq:H-envelope`), four-corner sum (`eq:corner-contribution`) |
| [`GenericDefs.lean`](Papers/arxiv_2610_13962/GenericDefs.lean) | Corner/open-side unit-square stratification, `IsGenericClippedPowerDiagram`, canonical cell polygons (`cellSideCount`, `cellPolygon`, `eq:m-range`), boundary and interior vertex sets |
| [`EulerBudget.lean`](Papers/arxiv_2610_13962/EulerBudget.lean) | Vertex classification across corners/transitions/interior, exterior-angle sum identities, Euler side budget $M = 6n - 2 - T$ and $M = 154 - T$ (`lem:euler-budget`, `eq:euler-budget`) |
| [`BoundaryRuns.lean`](Papers/arxiv_2610_13962/BoundaryRuns.lean) | Three-boundary-cell bound, counterclockwise boundary runs, even incident transition counts (`lem:boundary-runs`), $T \ge 4$ for distinct corner owners, $T = 4$ corner-cycle angle reduction |
| [`FiniteCertificate.lean`](Papers/arxiv_2610_13962/FiniteCertificate.lean) | Taylor/rational enclosures for old-plane and five-plane affine inequalities, slacks $\delta_*, \delta_0$, slope and branch intervals, $T = 4$ optimum at $R = 18$ (`lem:finite-certificate`, `eq:old-plane`–`eq:global-comparison-intervals`) |
| [`MultiCornerArea.lean`](Papers/arxiv_2610_13962/MultiCornerArea.lean) | Multi-corner cell area bound $|P_*| \ge r_*$ (`eq:multicorner-area`) and 25-cell bound $S(\mathcal{D}) \le \sqrt{2 g_5 + 23 g_6} < U$ (`eq:multicorner-qsum`, `eq:multicorner-bound`) |
| [`GenericDensity.lean`](Papers/arxiv_2610_13962/GenericDensity.lean) | Affine-coefficient local homeomorphism with Jacobian $-8r$, slope/intercept genericity perturbation, sequential generic density (`lem:generic-density`) |
| [`UpperBound.lean`](Papers/arxiv_2610_13962/UpperBound.lean) | Boundary marking, master Cauchy–Schwarz, $T = 4$ (`eq:T4-bound`), $T = 5$ (`lem:T5-no-four-marks`, `eq:V5`, `eq:T5-bound`), $T \ge 6$ (`eq:Tge6-affine`, `eq:Tge6-bound`), removal of genericity, global theorem `radiiSum_le_upperBound26` (`thm:global-upper-bound`) and main bracket |
