# Counting with Hiccup Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Benoît Cloitre
- **Source**: `arXiv:2610.13908v1` (`math.CO`, October 2026)
- **Umbrella Module**: `Papers.arxiv_2610_13908` (`Papers/arxiv_2610_13908.lean`)

## Source & Attribution

- **Title**: *Counting with Hiccup Sequences*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2026 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13908 (`arXiv:2610.13908v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all definitions, theorems, propositions, corollaries, and numbered
identities across Sections 1–7 of Benoît Cloitre, *Counting with Hiccup Sequences*
(`arXiv:2610.13908v1`).

Every declaration is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional open
conjecture assumptions. External results used in the paper — including Klein and Schönheim's
(1993) complete-graph degeneracy decomposition and Bickle's (2012) multicolor Ramsey core number
formula (`PaperLib.Combinatorics.SimpleGraph.RamseyCore`), Harary and Harborth's extremal bounds
on planar lattice polyominoes (`PaperLib.Combinatorics.Grid.HararyHarborth`), and the Jacobi
triple product factorization for Ramanujan's theta series
(`PaperLib.NumberTheory.QSeries.JacobiTripleProduct` and
`PaperLib.NumberTheory.QSeries.RamanujanTheta`) — are proved under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section (`arXiv:2610.13908v1`) | Module | Main Formalized Results |
|:--- |:--- |:--- |
| §1 Introduction & §2.0–2.1 Complements, Closed Formulas | `Papers/arxiv_2610_13908/Basic.lean` | General `(j, x, y, z)`-hiccup sequences (`hiccupSeq`), degenerate cases `x = 1, 2`, infinitude of missing values, `a_q(n) = n + q + C_q(n)`, gap rule `c_q(j + 1) - c_q(j) = ⌈j / q⌉`, quadratic closed form for `c_q`, and block closed formulas for `C_q` and `a_q` |
| §2.2–2.3 Radical Formulas & Error Bounds | `Papers/arxiv_2610_13908/RadicalBounds.lean` | Ceiling/floor radical formulas for `1 ≤ q ≤ 7` and sharpness counterexamples for `q ≥ 8`, odd-square formula for `a_8`, OEIS formulas for `a_1, a_2`, and bounds on `θ_q(n)` (`hiccupError`) with infinite endpoint attainment at `q = 8` |
| §3.0–3.1 Characteristic Words & Missing-Value Series | `Papers/arxiv_2610_13908/GeneratingFunctions.lean` | Concatenation factorization of `w_q`, Fokkink–Joshi morphism fixed point, rational generating function `G_q(z)` (formal and complex-analytic on `‖z‖ < 1`), and `A008748` partition count for `c_3(j)` |
| §3.2 Ramanujan Theta Functions | `Papers/arxiv_2610_13908/ThetaSeries.lean` | Indicator series `H_q(z)`, generating functions of `C_q` and `a_q`, representation via Ramanujan's theta functions `f(z^r, z^{q-r})` and `ψ(z)` (formal power series and analytic on `‖z‖ < 1`), `q = 1, 2` specializations, and Jacobi triple product factorization |
| §4 Nested Recurrences, General Increments & Trees | `Papers/arxiv_2610_13908/NestedRecurrences.lean` | Nested recurrence and uniqueness for `C_q`, general miss-increment transform and `k`-term meta-Fibonacci recurrence (`x ≥ 2, k ≥ 1`), Ruskey–Deugau case `x = k + 1`, and postorder leaf-labeling tree model on `OrderedTree Unit` |
| §5 Polygonal Numbers, Partial Complements, Iteration & Dispersions | `Papers/arxiv_2610_13908/PolygonalNumbers.lean` | Polygonal numbers `P_q`, Kimberling–Brown complements `widehat P_q` and partial complements `T(widehat P_q) = P_q`, closed formulas for `a_q^[t]`, Cloitre's nested recurrence `f_q` and `f_q^[q](n) = n + 1 - C_q(n)`, non-polygonal iterate identity `b_q^[q](n) = a_q(n) - 1`, generalized Connell sequences `K_{d,q}`, and Kimberling–Brown dispersions `D_q` and pair ranks `R_q` |
| §6 Combinatorial Interpretations | `Papers/arxiv_2610_13908/CombinatorialInterpretations.lean` | Consecutive row-position labelings, minimum corner vertices `n + 1 + ⌈2√n⌉ = a_2(n)` over planar lattice `n`-ominoes (`Combinatorics.Grid.polyominoVertices`), and minimum monochromatic pairs `E_q(N)` in `q`-colorings of `K_N` |
| §7 Ramsey Core Numbers | `Papers/arxiv_2610_13908/RamseyCoreNumbers.lean` | Bickle's formula via `C_1` and `a_1`, two-color formula `rc(s, t)`, forest-core identity `rc(2, t) = t + r + 1 = a_1(t)`, and fixed-sum maximum `R_q(D)` |
