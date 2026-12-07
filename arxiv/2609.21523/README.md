# What Must Survive? Exact Task-Information--State Frontiers Under Partial Task Revelation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ronald Katende, *"What Must Survive? Exact Task-Information--State Frontiers Under Partial Task Revelation"*, `arXiv:2609.21523v2`.

All mathematical results in Sections 1–3 of the compiled preprint (definitions, Lemma 2.1, Theorem 2.2, Corollary 2.3, Proposition 2.4, Corollary 2.5, Proposition 2.6, Theorem 2.7, Proposition 2.8, Corollary 2.9, and all three Section 3 analytical demonstrations and benchmark tables) are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 presents empirical stress tests on learned vision networks and a Burgers shock dataset, and Sections 5–6 discuss related literature and conclusions; those non-theorem sections are not formalized.

## Source & Attribution

- **Title**: *What Must Survive? Exact Task-Information--State Frontiers Under Partial Task Revelation*
- **Author(s)**: Ronald Katende
- **Copyright**: Copyright © 2026 Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21523 (`arXiv:2609.21523v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2609_21523.lean` — Root module re-exporting all 19 leaf modules under `namespace Papers.arxiv_2609_21523`.
- `Papers/arxiv_2609_21523/Defs.lean` — Stacked operators $T_C$, continuous width, branchwise cell error $E_p^{\max}(C)$, exact/approximate recovery protocols, frontiers $p^*(K)$, $p_b^*$, $p^*_{K,\varepsilon}$, $p^*_{b,\varepsilon}$, $\kappa(p)$, $b^*(p)$, numerical rank $r_\tau(L)$, common core, quotient innovations, makespan $M_K(g)$, and overlap deficit $\Delta$.
- `Papers/arxiv_2609_21523/Width.lean` — Single-operator truncated-SVD upper bound, Borsuk–Ulam lower bound, continuous width identity `continuousWidth_eq_singularValues`, and exact recovery criterion (Lemma 2.1).
- `Papers/arxiv_2609_21523/ExactFrontier.lean` — Exact frontier partition characterization, bit and dual frontiers (Theorem 2.2), common-core envelope and direct-sum laws (Corollary 2.3), and bounded-overlap bracket (Proposition 2.4).
- `Papers/arxiv_2609_21523/ApproxFrontier.lean` — Branchwise error sandwich, numerical-rank frontier bracket, $b$-bit and $\varepsilon = 0$ recovery (Theorem 2.7), and sharpness constructions (Proposition 2.8).
- `Papers/arxiv_2609_21523/AttentionMatrix.lean` — Softmax matrix $A = \frac{1}{2} I_s + \frac{1}{2s}\mathbf{1}\mathbf{1}^\top$, norm bounds, and exact singular-value spectrum (Section 3.1, eq. `eq:softmaxA`).
- `Papers/arxiv_2609_21523/AttentionDemo.lean` — Continuation-block Kronecker tasks $\widetilde{T}_u = I_{d_v} \otimes (R_u A)$, exact frontier `eq:attnfrontier`, Gram eigenvalues in $[1/4, 1]$, threshold stability for $\tau < 1/2$, and benchmark table (Section 3.1).
- `Papers/arxiv_2609_21523/DigitalTwinDemo.lean` — Interface/interior digital-twin operators, heterogeneous weighted frontier `eq:weightedrom`, homogeneous frontier `eq:digitaltwin`, and benchmark table (Section 3.2).
- `Papers/arxiv_2609_21523/HierarchyFrontier.lean` — Exact two-level hierarchical multi-task frontier `eq:hierarchyfrontier` and no-advice total rank formula (Section 3.3, Proposition 3.1).
- `Papers/arxiv_2609_21523/HierarchyDemo.lean` — Concrete Euclidean realization of $W_{j,\ell} = W_0 \oplus G_j \oplus V_{j,\ell}$ and numerical table verification (Section 3.3).
- `Papers/arxiv_2609_21523/ComplexityDefs.lean` — Integer-matrix task-frontier instances, binary/unary encodings, exact/disjoint-coordinate/approximate decision languages, and concrete yes/no witnesses.
- `Papers/arxiv_2609_21523/ComplexityWitness.lean` — Polynomial-time binary witness tape reader and instance field extractors.
- `Papers/arxiv_2609_21523/ComplexityRank.lean` — Cell-masked integer matrices and exact integer rank-factorization certificates.
- `Papers/arxiv_2609_21523/ComplexityNP.lean` — Unconditional polynomial-time $\mathrm{NP}$ membership for exact and disjoint-coordinate task-frontier languages (`exactTaskFrontierLanguage_inNP`, `disjointCoordTaskFrontierLanguage_inNP`).
- `Papers/arxiv_2609_21523/ComplexityHardness.lean` — Polynomial-time reductions from 3-Partition establishing strong $\mathrm{NP}$-completeness (Corollary 2.5) and positive-tolerance strong $\mathrm{NP}$-hardness (Corollary 2.9).
- `Papers/arxiv_2609_21523/SchedulingLPT.lean` — Direct-sum makespan equivalence and Graham's $(4/3 - 1/(3K))$ LPT approximation guarantee (Proposition 2.6, eq. `eq:lpt`).
- `Papers/arxiv_2609_21523/SchedulingDiv.lean` — Polynomial-time binary division, list max, bit-buffer packing/slicing, mixed-radix packing, and minimum-load selection primitives.
- `Papers/arxiv_2609_21523/SchedulingDP.lean` — Constant-width configuration table, mixed-radix DP reachability layers, witness backtracking, polynomial-time proofs, and correctness.
- `Papers/arxiv_2609_21523/SchedulingPTASPoly.lean` — Hochbaum–Shmoys PTAS algorithm `ptasScheduleList` and polynomial-time computability `computableInPolyTime_ptasScheduleList`.
- `Papers/arxiv_2609_21523/SchedulingPTAS.lean` — $(1 + 3/s)$-makespan bound `ptasScheduleList_length_and_bound` and full PTAS guarantee `prop_ptas` (Proposition 2.6, eq. `eq:ptas`).

## Statement-to-Formalization Index

| Source Result | Location (`main.tex`) | Lean Declaration(s) |
| :--- | :--- | :--- |
| Lemma 2.1 (`lem:width`) | L98–106 | `continuousWidth_eq_singularValues`, `exists_exactRecovery_single_iff_rank_le`, `exists_exactRecovery_continuous_iff_rank_le` |
| Theorem 2.2 (`thm:exact`, `eq:frontier`, `eq:dualfrontier`) | L112–137 | `exactFrontier_eq_sInf_sup_stackedRank`, `bitExactFrontier_eq_sInf_sup_stackedRank`, `minAdviceBits_eq_clog` |
| Corollary 2.3 (`cor:core`, `eq:coreenvelope`–`eq:coreexact`) | L148–183 | `exactFrontier_core_envelope`, `exactFrontier_eq_commonCore_add_makespan_of_iSupIndep`, `exactFrontier_eq_commonCore_add_const_ceil` |
| Proposition 2.4 (`prop:overlap`, `eq:overlapbracket`) | L196–212 | `exactFrontier_overlap_bracket` |
| Corollary 2.5 (`cor:nphard`) | L225–227 | `disjointCoordTaskFrontierLanguage_isStronglyNPComplete`, `exactTaskFrontierLanguage_isStronglyNPComplete` |
| Proposition 2.6 (`prop:ptas`, `eq:lpt`, `eq:ptas`) | L239–252 | `exactFrontier_sub_commonCore_eq_makespan`, `prop_ptas_lpt`, `prop_ptas` |
| Theorem 2.7 (`thm:approx`, `eq:sandwich`, `eq:approxfrontier`) | L261–287 | `cellMaxError_sandwich`, `approxFrontier_bracket`, `bitApproxFrontier_eq_and_zero_eq` |
| Proposition 2.8 (`prop:sharp`, `eq:lowersharp`, `eq:uppersharp`) | L293–309 | `sharp_identical_branches`, `sharp_single_active_branch` |
| Corollary 2.9 (`cor:approxhard`) | L315–317 | `approxTaskFrontierLanguage_isStronglyNPHard` |
| Section 3.1 Attention (`eq:softmaxA`, `eq:attnfrontier`, table) | L336–375 | `attentionMatrix_eq`, `attentionMatrix_singularValues`, `attnTaskOp_exactFrontier`, `attnBlockOp_gram_eigenvalues_mem_Icc`, `attnTaskOp_approxFrontier_eq_exact`, `attnTaskOp_benchmark_table` |
| Section 3.2 Digital twins (`eq:digitaltwin`, `eq:weightedrom`, text) | L377–409 | `digitalTwinOp_exactFrontier`, `digitalTwinOp_exactFrontier_const`, `digitalTwinOp_benchmark_table` |
| Section 3.3 Hierarchy (`prop:hierarchy`, `eq:hierarchyfrontier`, table) | L411–465 | `exactFrontier_hierarchy`, `exactFrontier_hierarchy_total`, `hierarchyOp_exactFrontier`, `hierarchyOp_benchmark_table` |

## Formalization Notes

Source: Ronald Katende, *"What Must Survive? Exact Task-Information--State Frontiers Under Partial Task Revelation"*, `arXiv:2609.21523v2`.
