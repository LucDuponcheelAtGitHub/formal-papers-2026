# Formalization of arXiv:2609.35836 (*A Tight Fractional Version of Generalized Tuza's Conjecture*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: A Tight Fractional Version of Generalized Tuza's Conjecture
- **Author**: Sichen Wang
- **Copyright**: Copyright © 2026 Sichen Wang (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [arXiv:2609.35836v1](https://arxiv.org/abs/2609.35836) (`arXiv:2609.35836`, staged from `fractional-tuza.tex`; no separate version metadata file is present in the staged source directory)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The underlying source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_35836.lean`, `Papers/arxiv_2609_35836/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All proofs are verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

The formalization covers every definition, inequality, lemma, theorem, and remark proved in `fractional-tuza.tex`, all isolated in `namespace Papers.arxiv_2609_35836` on canonical `TauCeti.UniformHypergraph` and `LinearProgramming` carriers:

1. Codimension-one $(r - 1)$-matchings ($\nu(H)$), $(r - 1)$-transversals ($\tau(H)$), and the integral inequalities $\nu(H) \le \tau(H) \le r\,\nu(H)$.
2. Fractional $(r - 1)$-transversals ($\tau^*(H)$), fractional $(r - 1)$-matchings ($\nu^*(H)$), strong LP duality $\tau^*(H) = \nu^*(H)$ derived directly from inequality-form LP strong duality (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`), and the sandwich $\nu(H) \le \tau^*(H) \le \tau(H)$.
3. The edge partition $H \setminus M = P \sqcup R$ and fiber decomposition $P = \bigsqcup_{e \in M} P_e$ relative to a maximum-weight maximum-size $(r - 1)$-matching $M$, $|\mathcal{S}| = r\,\nu(H)$, and Equation `(1)` ($r\,y(M) + y(P) + 2\,y(R) \le r\,\nu(H)$).
4. The local fiber bound ($y(P_e) \le 1 + (r - 2)\,y_e$), the main theorem $\tau^*(H) \le \frac{r+1}{2}\,\nu(H)$ for all $r \ge 2$, and its ceiling corollary $\tau^*(H) \le \lceil\frac{r+1}{2}\rceil\,\nu(H)$.
5. Tightness on $K^{(r)}_{r+1}$ ($\nu = 1$, $\tau = \lceil (r + 1) / 2 \rceil$, $\tau^* = \frac{r+1}{2}$), the counterexample for $r \ge 3$ showing that maximizing $y(M)$ is necessary in the local fiber lemma, and concrete separation and non-vacuity witnesses (`K^{(4)}_5` and disjoint triples on `Fin 6`).

Historical bounds and open conjectures from earlier cited literature (Tuza, Krivelevich, Füredi, Aharoni–Zerbib, Basit–McGinnis–Simmons–Sinnwell–Zerbib, Guruswami–Sandeep) mentioned in the introduction are outside the scope of this formalization.

## Module Structure

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Paragraph 1 (Definitions and integral bounds) | `Papers/arxiv_2609_35836/Basic.lean` | `IsCodimOneMatching`, `codimOneMatchingNum`, `IsCodimOneTransversal`, `codimOneTransversalNum`, `exists_subset_of_isMaximalCodimOneMatching`, `codimOneMatchingNum_le_codimOneTransversalNum`, `codimOneTransversalNum_le_mul_codimOneMatchingNum` |
| Paragraph 2 (Fractional relaxation and LP duality) | `Papers/arxiv_2609_35836/FractionalDuality.lean` | `IsFracCodimOneTransversal`, `fracCodimOneTransversalNum`, `IsFracCodimOneMatching`, `fracCodimOneMatchingNum`, `fracCodimOneTransversalNum_eq_fracCodimOneMatchingNum`, `codimOneMatchingNum_le_fracCodimOneTransversalNum`, `fracCodimOneTransversalNum_le_codimOneTransversalNum` |
| Proof setup, fibers, Equation `(1)` | `Papers/arxiv_2609_35836/Partition.lean` | `sharedCodimOneEdges`, `uniqueOverlapEdges`, `multiOverlapEdges`, `uniqueOverlapFiber`, `codimOneSubsets`, `card_codimOneSubsets_eq`, `count_ineq_of_isMaxCodimOneMatching` |
| Lemma `\label{lem:local}` and Theorem `\label{thm:main}` upper bound | `Papers/arxiv_2609_35836/MainTheorem.lean` | `sum_uniqueOverlapFiber_le`, `IsFracCodimOneMatching.weight_le_mul_codimOneMatchingNum`, `fracCodimOneTransversalNum_le`, `fracCodimOneTransversalNum_le_ceil` |
| $K^{(r)}_{r+1}$ invariants, `\label{thm:main}` equality, `\label{lem:local}` sharpness remark | `Papers/arxiv_2609_35836/Tightness.lean` | `codimOneMatchingNum_complete_succ`, `codimOneTransversalNum_complete_succ`, `codimOneTransversalNum_complete_succ_eq_ceil`, `isFracCodimOneMatching_half_complete_succ`, `fracCodimOneTransversalNum_complete_succ`, `fractional_generalized_tuza`, `local_bound_counterexample_without_maxWeight`, `k4_5_separation_witness`, `disjointTwoEdges_witness` |
| Paper umbrella | `Papers/arxiv_2609_35836.lean` | Re-exports `Basic`, `FractionalDuality`, `Partition`, `MainTheorem`, `Tightness` |
