# Lean-Certified Infinite Counterexamples to Written on the Wall II Conjecture 194

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `wowii194-counterexamples-v1.2.tex` (`arXiv:2609.19195`, manuscript version 1.2, 15 September 2026), Cameron Beeley, *Lean-Certified Infinite Counterexamples to Written on the Wall II Conjecture 194*.

None.

## Source & Attribution

- **Title**: *Lean-Certified Infinite Counterexamples to Written on the Wall II Conjecture 194*
- **Author(s)**: Cameron Beeley
- **Copyright**: Copyright © 2026 Cameron Beeley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19195 (`arXiv:2609.19195v1`, manuscript version 1.2, 15 September 2026); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, concrete certificates, sample table entries, and concluding remarks from `wowii194-counterexamples-v1.2.tex` (`arXiv:2609.19195`, manuscript version 1.2, 15 September 2026).

All declarations are proved in Lean 4 (`v4.36.0`) using Mathlib **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `axiom`, and zero unproved external pillars. In addition to the two-parameter equality subfamily $G_{s,t}$ and the $18$-vertex disproof $G_{1,3}$, this formalization proves the full four-parameter theorem for $F^{(s)}_{m,r,t}$, the strict-inequality family for $m > M_s(r,t)$, pairwise non-isomorphism and arbitrarily large minimum-degree counterexamples, and all six rows of the paper's sample table.

All paper-specific definitions, theorems, and instances reside in `namespace Papers.arxiv_2609_19195`.

## Module Overview & Source Mapping

| Source section / label | Mathematical content | Lean module & key declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (Introduction) | Traceability, $\ell_G(v)$, $\ell_{\mathrm{avg}}(G)$, Written on the Wall II Conjecture 194, and `Fin n` equivalence | [`Defs.lean`](Papers/arxiv_2609_19195/Defs.lean): `IsTraceable`, `neighborIndepNum`, `avgNeighborIndepNum`, `WowIIConjecture194`, `wowIIConjecture194_iff_fin` |
| Section 2 (Construction) | Four-parameter graph $F^{(s)}_{m,r,t}$, parts $C, H, B_i$, neighborhoods, degrees, minimum degree, threshold $M_s(r,t)$, and equality family $G_{s,t}$ | [`Defs.lean`](Papers/arxiv_2609_19195/Defs.lean): `FamilyVertex`, `familyGraph`, `cliquePart`, `indepPart`, `endBlockPart`, `minDegree_familyGraph`, `thresholdM`, `EqualityVertex`, `equalityGraph` |
| Section 2 | Connectivity, $\alpha(F^{(s)}_{m,r,t}) = r$, local independence numbers, sum $mr + r + (s+1)t$, and threshold equivalence $m \ge M_s(r,t)$ | [`Invariants.lean`](Papers/arxiv_2609_19195/Invariants.lean): `connected_familyGraph`, `indepNum_familyGraph`, `neighborIndepNum_familyGraph_*`, `sum_neighborIndepNum_familyGraph`, `indepNum_le_one_add_avgNeighborIndepNum_familyGraph_iff`, `indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff`<br>[`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `familyGraph_counterexample`, `card_familyVertex_ge_eighteen` |
| Section 2 (Obstruction) | Single-attachment endpoint forcing and non-traceability from $\ge 3$ disjoint end blocks | [`Obstruction.lean`](Papers/arxiv_2609_19195/Obstruction.lean): `mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`, `not_both_mem_endpoints_of_isHamiltonian_of_unique_outside_neighbor`, `not_isTraceable_of_three_endBlocks`, `not_isTraceable_familyGraph`, `not_isTraceable_equalityGraph` |
| Section 2 | Exact order $(s+1)t^2$, $\alpha = t+1$, sum $(s+1)t^3$, $\ell_{\mathrm{avg}} = t$, $\delta = s$, equality $\alpha = 1 + \ell_{\mathrm{avg}}$, non-traceability | [`Invariants.lean`](Papers/arxiv_2609_19195/Invariants.lean): `card_equalityVertex`, `indepNum_equalityGraph`, `sum_neighborIndepNum_equalityGraph`, `avgNeighborIndepNum_equalityGraph`, `minDegree_equalityGraph`<br>[`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `equalityGraph_counterexample` |
| Section 2 | Arbitrarily large minimum-degree counterexamples, pairwise non-isomorphism, and $\delta(G_{d,3}) = \|V(G_{d,3})\|/9 - 1$ | [`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `card_equalityVertex_three`, `minDegree_equalityGraph_three`, `equalityGraph_not_iso_of_ne`, `exists_ge_counterexample_of_minDegree`, `infinite_counterexamples_of_minDegree` |
| Section 2 | Six explicit sample graphs $(1,3)$, $(2,3)$, $(3,3)$, $(1,4)$, $(2,4)$, $(5,3)$ | [`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `sample_equality_family_table` |
| Section 3 | Parametric `family_certificate`, $18$-vertex witness $G_{1,3}$, and formal disproof of Conjecture 194 | [`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `family_certificate`, `equalityGraph_one_three_counterexample`, `not_wowIIConjecture194` |
| Section 4 (Concluding remarks) | Strict inequality for $m > M_s(r,t)$ and failure of the equality-boundary variant | [`Invariants.lean`](Papers/arxiv_2609_19195/Invariants.lean): `indepNum_lt_one_add_avgNeighborIndepNum_familyGraph_iff`<br>[`MainResults.lean`](Papers/arxiv_2609_19195/MainResults.lean): `familyGraph_strict_counterexample`, `not_wowIIConjecture194_equality` |
| Top-level export | Re-exports all definitions, invariants, obstruction proofs, and main theorems | [`../arxiv-2609.19195.lean`](Papers/arxiv_2609_19195/) |

## Related formalizations

- **Companion Lean formalization (Cameron Beeley)** ([https://github.com/anagnorisis2peripeteia/formal-conjectures](https://github.com/anagnorisis2peripeteia/formal-conjectures)) — Original Lean formalization referenced in arXiv:2609.19195; this Lean 4 package is an independent AI-generated formalization from the paper.
