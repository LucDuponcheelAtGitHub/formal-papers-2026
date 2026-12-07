# Obstructions to Jacobi-Finiteness of Quivers with Potentials (`arXiv:2609.11200v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Obstructions to Jacobi-Finiteness of Quivers with Potentials*
- **Author(s)**: Wen Chang, QuanYu Tang
- **Copyright**: Copyright © 2026 Wen Chang, QuanYu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11200 (`arXiv:2609.11200v1`); arXiv `math.RT` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Wen Chang and QuanYu Tang, *Obstructions to Jacobi-Finiteness of Quivers with Potentials* (`arXiv:2609.11200v1`, source file `20260910.tex`).

Every compiled definition, lemma, proposition, theorem, corollary, example, and diagram-defined quiver in the paper is formalized on canonical completed path algebra and quiver carriers and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external megatheorems and no conjecture axioms. Note that the introductory remark citing Derksen–Weyman–Zelevinsky (Corollary 7.4) for the existence of non-degenerate potentials over uncountable fields is an external bibliographic link to Schröer's question rather than a numbered claim proved in the paper.

## Module Map

### Supporting Reusable Modules (`PaperLib`)

* `PaperLib.RepresentationTheory.Quiver.CompletedPath.Basic` — completed path algebra $\widehat{KQ}$ (`Quiver.CompletedPathAlgebra`), vertex idempotents, path and arrow embeddings, and multiplication API.
* `PaperLib.RepresentationTheory.Quiver.CompletedPath.Distance` — loopless, `2`-acyclic, simply-laced, and regular quivers; arrow adjacency matrix `Quiver.arrowAdjMatrix`; directed distance `Quiver.edist`, return distance `Quiver.returnDist`, return-distance matrix `Quiver.returnMatrix`; and the circulant step quiver family `Quiver.CirculantStepQuiver`.
* `PaperLib.RepresentationTheory.Quiver.CompletedPath.ArrowIdeal` — powers of the arrow ideal `arrowIdealPow`, $\mathfrak{m}$-adic order `mAdicOrder`, deconcatenation via `tailArrow`, and closed-ideal quotient identities.
* `PaperLib.RepresentationTheory.Quiver.CompletedPath.Potential` — formal potentials, cyclic derivatives `cyclicDerivative`, completed Jacobian ideals `jacobianIdeal`, completed Jacobian algebras `CompletedJacobianAlgebra`, and return-distance lower bounds on the $\mathfrak{m}$-adic order of cyclic derivatives.

### Paper Modules (`Papers/arxiv_2609_11200/`)

* `Papers.arxiv_2609_11200.FilteredSpanning` (`Papers/arxiv_2609_11200/FilteredSpanning.lean`) — filtered Hilbert polynomials `filteredHilbertPoly`, exact-sequence additivity, telescoping quotient formula, and the filtered spanning estimate (`lemma:filtered-spanning`).
* `Papers.arxiv_2609_11200.CoarseMinimality` (`Papers/arxiv_2609_11200/CoarseMinimality.lean`) — coarse and return-distance obstruction matrices `coarseObstructionMatrix` and `returnObstructionMatrix`, regular-quiver evaluations, coarse minimality for simply-laced `2`-acyclic quivers (`proposition:coarse-minimality`), circulant return-distance evaluations for $Q_{3,9}$ and $Q_{2,n}$, `FourRegularTriangle`, and sharpness witnesses.
* `Papers.arxiv_2609_11200.MatrixGS` (`Papers/arxiv_2609_11200/MatrixGS.lean`) — completed relation ideals `relationIdeal`, nilpotency of the quotient arrow radical `rA`, left-corner deconcatenation kernel spanning, vertex Hilbert series `vertexHilbertSeries`, the completed matrix Golod–Shafarevich–Vinberg inequality (`theorem:completed-matrix-gs`), and the general relation obstruction (`corollary:relation-obstruction`).
* `Papers.arxiv_2609_11200.JacobianObstruction` (`Papers/arxiv_2609_11200/JacobianObstruction.lean`) — potential-order matrix `potentialOrderMatrix`, specialization of the matrix inequality to cyclic derivatives (`theorem:potential-order`, `corollary:potential-order-obstruction`), return-distance bound (`lemma:return-order`), return-distance obstruction (`theorem:return-obstruction`), and coarse quadratic obstruction (`corollary:coarse-obstruction`).
* `Papers.arxiv_2609_11200.Counterexamples` (`Papers/arxiv_2609_11200/Counterexamples.lean`) — `d`-regular quivers for $d \ge 4$ (`proposition:regular-quivers`), the `4`-regular `3`-cycle (`fig:four-regular-triangle`), coarse minimality (`proposition:coarse-minimality`), non-detectability of `d`-regular quivers with $d \le 3$ by the coarse criterion, the sparse `9`-vertex example $Q_{3,9}$ (`fig:q-nine`), the infinite simply-laced `2`-in/`2`-out family $Q_{2,n}$ for $n \ge 10$ (`proposition:q-n`, `fig:q-n`), and the main theorem (`theorem:main-counterexamples`).
* `Papers.arxiv_2609_11200` (`Papers/arxiv_2609_11200.lean`) — umbrella module re-exporting all five paper modules.

## Paper-to-Lean Correspondence

| Paper Item (`20260910.tex`) | Lean 4 Declaration(s) |
| --- | --- |
| Lemma `lemma:filtered-spanning` | `Papers.arxiv_2609_11200.filteredHilbertPoly_le_sum_pow`, `Papers.arxiv_2609_11200.filteredHilbertPoly_eq_add_of_exact` |
| Theorem `theorem:completed-matrix-gs` | `Papers.arxiv_2609_11200.completed_matrix_gs` |
| Corollary `corollary:relation-obstruction` | `Papers.arxiv_2609_11200.relation_obstruction`, `Papers.arxiv_2609_11200.infinite_of_relation_obstruction` |
| Theorem `theorem:potential-order` | `Papers.arxiv_2609_11200.potential_order` |
| Corollary `corollary:potential-order-obstruction` | `Papers.arxiv_2609_11200.potential_order_obstruction`, `Papers.arxiv_2609_11200.infinite_of_potential_order_obstruction` |
| Lemma `lemma:return-order` | `Papers.arxiv_2609_11200.return_order_le` |
| Theorem `theorem:return-obstruction` | `Papers.arxiv_2609_11200.return_obstruction`, `Papers.arxiv_2609_11200.infinite_of_return_obstruction` |
| Corollary `corollary:coarse-obstruction` | `Papers.arxiv_2609_11200.coarse_obstruction`, `Papers.arxiv_2609_11200.infinite_of_coarse_obstruction` |
| Proposition `proposition:regular-quivers` | `Papers.arxiv_2609_11200.proposition_regular_quivers`, `Papers.arxiv_2609_11200.infinite_of_regular_quiver` |
| Remark & Figure `fig:four-regular-triangle` | `Papers.arxiv_2609_11200.FourRegularTriangle`, `Papers.arxiv_2609_11200.fourRegularTriangle_jacobiInfinite`, `Papers.arxiv_2609_11200.fourRegularTriangle_summary` |
| Proposition `proposition:coarse-minimality` | `Papers.arxiv_2609_11200.proposition_coarse_minimality`, `Papers.arxiv_2609_11200.nine_le_card_of_vecMul_coarseObstructionMatrix_le_zero` |
| Example $Q_{3,9}$ & Figure `fig:q-nine` | `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_jacobiInfinite`, `Papers.arxiv_2609_11200.circulantStepQuiver_nine_three_summary` |
| Proposition `proposition:q-n` & Figure `fig:q-n` | `Papers.arxiv_2609_11200.proposition_q_n`, `Papers.arxiv_2609_11200.infinite_q_n`, `Papers.arxiv_2609_11200.q_n_summary` |
| Theorem `theorem:main-counterexamples` | `Papers.arxiv_2609_11200.main_counterexamples`, `Papers.arxiv_2609_11200.main_counterexamples_infinite`, `Papers.arxiv_2609_11200.schroer_question_counterexample_witnesses` |
