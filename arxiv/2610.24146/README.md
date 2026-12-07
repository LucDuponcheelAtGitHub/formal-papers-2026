# Energy of Signed Graphs and the Vertex Cover Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Energy of signed graphs and the vertex cover number* by Aniruddha
Samanta, Deepshikha, and Kinkar Chandra Das (`arXiv:2610.24146`, 2026-10-16).

## Formalization Notes

None.

All definitions, lemmas, propositions, theorems, corollaries, and examples in
`main.tex` (`arXiv:2610.24146`, 2026-10-16) formalized as stated
without mathematical discrepancies. (Note: `main.tex` contains two
identical copies of `\label{lem-edge}` and `\label{lem-local}` at lines 420–457 and 462–503,
formalized once cleanly in `Papers/arxiv_2610_24146/LowerBound.lean`.)

## Source & Attribution

- **Title**: *Energy of signed graphs and the vertex cover number*
- **Author(s)**: Aniruddha Samanta, Deepshikha, Kinkar Chandra Das
- **Copyright**: Copyright © 2026 Aniruddha Samanta, Deepshikha, Kinkar Chandra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24146 (`arXiv:2610.24146v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and examples from
`main.tex` are formalized inside `namespace Papers.arxiv_2610_24146`
on canonical shared carriers (`SimpleGraph.SignedGraph`, `SimpleGraph.vertexCoverNum`,
`SimpleGraph.indepNum`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.energy`,
`SimpleGraph.UnitGain`, `SimpleGraph.k3CycleGain`, `Matrix.PosSemidef`, `CFC.posPart`,
`CFC.negPart`, `CFC.abs`). Every declaration is verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no custom axioms. See
`## Formalization Notes` for formalization notes status (`None.`).

## Module Map

- [`Papers/arxiv_2610_24146.lean`](Papers/arxiv_2610_24146/) — root export module for the paper.
- [`Basic.lean`](Papers/arxiv_2610_24146/Basic.lean) — preliminaries (Section 1 and Section 3): `signedEnergy`, Gallai's
  identity (`τ + α = n`) and vertex-deletion/component formulas, balance and antibalance,
  spectral-part identities and Gram factorizations `(F1)`–`(F4)`, variational energy bound
  (`lem-var`), and positive/negative spectral part lemmas (`lem-parts`).
- [`RookGraphs.lean`](Papers/arxiv_2610_24146/RookGraphs.lean) — graph families (`graphH` alongside Mathlib's
  `completeEquipartiteGraph`) and Section 2: signed grid graphs (`def-grid`), incidence matrices
  and cell graph (`def-incidence`), additive rook graphs (`def-rook`), examples (`ex-members`),
  signed grid properties (`lem-grid`), rook placement weight identities (`lem-rook`, `rem-nonneg`),
  and invariants of additive rook graphs (`cor-rookinv`).
- [`LowerBound.lean`](Papers/arxiv_2610_24146/LowerBound.lean) — Section 3 proof of `2 τ(G) ≤ ℰ(Γ)`: edge inequality
  (`lem-edge`), local orthogonal-projection bound (`lem-local`), global sum upper bound
  (`lem-sum`), edge defect nonnegativity and equality (`lem-F`), inductive main lower bound
  (`thm-ineq`, `eq-sumlower`), and component equality splitting (`cor-comp`).
- [`EqualityStructure.lean`](Papers/arxiv_2610_24146/EqualityStructure.lean) — Section 4.1 sufficiency (`thm-suff`) and
  first half of Section 4.2: extremal ratios `coverRatio` / `indepRatio`, rigidity (`prop-rigid`),
  spectral-part values (`lem-values`), row/column equivalence relations `approxP` / `approxQ`
  (`def-classes`), boundary case `α = n / 2` (`prop-boundary`), and XOR adjacency / signed grid
  realization for `α < n / 2` (`lem-xor`).
- [`EqualityMain.lean`](Papers/arxiv_2610_24146/EqualityMain.lean) — second half of Section 4.2 and Section 5: normal
  form switching (`prop-normal`), board dimension bound (`lem-few`), additive decomposition
  (`lem-additive`), necessity for connected graphs with `n ≥ 2` (`thm-nec`), and full main
  theorem (`thm-main`).
- [`Consequences.lean`](Papers/arxiv_2610_24146/Consequences.lean) — Section 6: parameters and uniform vertex energy of
  connected extremal graphs (`cor-inv`), balance/antibalance trichotomy (`thm-balance` and overlap
  remark), Mojallal's characterization of extremal unsigned graphs (`cor-unsigned`), the
  `K_3 □ K_3` separation example (`ex-K3K3`), and the `K_3` complex unit gain counterexample
  (`ex-gain`).

## Source-to-Lean Correspondence

| Source label | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| `thm-main` | Main bound `ℰ(Γ) ≥ 2 τ(G)` and equality iff every component switches to `Rook_N(a, b)` | `main_signedEnergy_bound_and_equality`, `signedEnergy_eq_two_mul_vertexCoverNum_iff` |
| `(F1)`–`(F4)` | Spectral decomposition, Gram representations, and Cauchy–Schwarz equality | `adjMatrix_parts_identities`, `exists_gram_of_posSemidef`, `posSemidef_of_gram`, `inner_eq_sq_iff_eq`, `abs_inner_eq_sq_iff` |
| §1 families | `K_{x,...,x}` and `H_r(x, y)` | `SimpleGraph.completeEquipartiteGraph`, `graphH`, `graphH_two_iso` |
| `def-grid` | Signed grid graph `Γ[W]` | `GridVertex`, `signedGridGraph` |
| `def-incidence` | Incidence matrices `R`, `C` and cell graph `ℬ(W)` | `rowIncMatrix`, `colIncMatrix`, `cellGraph` |
| `def-rook` | Additive rook graph `Rook_N(a, b)` and order `ℓ` | `additiveMatrix`, `additiveRookGraph`, `rookOrder` |
| `ex-members` | Extremal families as additive rook graphs | `ex_members_k1_switchingIso`, `ex_members_completeEquipartite_pos_switchingIso`, `ex_members_graphH_pos_switchingIso`, `ex_members_completeEquipartite_neg_switchingIso`, `ex_members_graphH_neg_switchingIso`, `ex_members_boxProd_signedIso`, `ex_members_glued_structure` |
| `lem-grid` (i)–(v) | Adjacency matrix, independence criterion, transpose, padding, cell connectivity | `signedGridGraph_adjMatrix_eq`, `signedGridGraph_isIndepSet_iff`, `signedGridGraph_transpose_isSignedIso`, `signedGridGraph_iso_of_embeddings`, `signedGridGraph_padRows_iso`, `signedGridGraph_padCols_iso`, `cellGraph_connected_of_signedGridGraph_connected` |
| `lem-rook` (a)–(d), `rem-nonneg` | Rook placements, averaging, and constant-weight characterization | `indepNum_signedGridGraph_eq_sup`, `avg_rookWeight_eq`, `div_le_indepNum_signedGridGraph`, `indepNum_signedGridGraph_eq_div_iff`, `forall_rookWeight_eq_iff_row_const`, `forall_rookWeight_eq_iff_add_nat` |
| `cor-rookinv` | Order, independence number, and vertex cover number of `Rook_N(a, b)` | `additiveRookGraph_invariants` |
| `lem-var` | Variational upper bound `ℰ(M) ≤ tr X + tr Y` | `energy_le_trace_add_trace`, `signedEnergy_le_trace_add_trace` |
| `lem-parts` (1)–(4) | Spectral parts `P`, `Q`, `B = \|A\|`, diagonal squares, switching conjugation | `adjMatrix_parts_identities`, `adjPosPart_eq_half_abs_add`, `adjNegPart_eq_half_abs_sub`, `sum_sq_adjAbs_eq_degree`, `adjSwitchBy_parts` |
| `lem-edge` | Edge PSD bound `B_{uu} B_{vv} ≥ (1 + \|B_{uv}\|)^2` | `adjAbs_diag_mul_ge`, `adjAbs_diag_pos_of_nonisolated` |
| `lem-local` | Local bound on `ℰ(Γ - N[v])` | `signedEnergy_induce_sdiff_closedNeighbor_le` |
| `lem-sum` | Global upper bound on `∑_v ℰ(Γ - N[v])` | `sum_signedEnergy_induce_sdiff_closedNeighbor_le` |
| `lem-F` | Edge defect `F_{uv} ≥ 0` and equality condition | `edgeDefect_nonneg`, `edgeDefect_eq_zero_iff` |
| `thm-ineq`, `eq-sumlower` | `ℰ(Γ) ≥ 2 τ(G)` and global lower sum bound | `signedEnergy_ge_two_mul_vertexCoverNum`, `sum_induce_sdiff_closedNeighbor_signedEnergy_ge` |
| `cor-comp` | Componentwise characterization of equality | `signedEnergy_eq_two_mul_vertexCoverNum_iff_components` |
| `thm-suff` | Every additive rook graph attains `ℰ(Γ) = 2 τ(G)` | `signedEnergy_additiveRookGraph_self`, `signedEnergy_additiveRookGraph` |
| `prop-rigid` | Constant `B_{vv} = 2d`, edge `\|B_{uv}\| = d - e`, `α ≤ n/2` | `adjAbs_diag_eq_two_mul_coverRatio`, `abs_adjAbs_eq_coverRatio_sub_indepRatio`, `indepRatio_le_coverRatio` |
| `lem-values` (1)–(4) | Gram norms, edge `(P_{uv}, Q_{uv})` pairs, non-edge equality | `norm_sq_eq_coverRatio_of_gram`, `adjParts_pair_of_adj`, `adjPosPart_eq_adjNegPart_of_not_adj`, `abs_adjPosPart_eq_coverRatio_iff`, `abs_adjNegPart_eq_coverRatio_iff` |
| `def-classes` | Equivalence relations `≈_P` and `≈_Q` | `approxP`, `approxQ`, `approxP_equivalence`, `approxQ_equivalence` |
| `prop-boundary` | Boundary case `α = n / 2` gives `K_{a,a} = Rook_2((a,0),(0,0))` | `switchingIso_completeEquipartite_two_of_indepRatio_eq_coverRatio`, `switchingIso_rook_two_of_indepRatio_eq_coverRatio` |
| `lem-xor` | Adjacency iff XOR of `≈_P`, `≈_Q`; signed grid ground isomorphism | `adj_iff_xor_approx`, `exists_signedGridGraph_of_extremal_lt` |
| `prop-normal` | Normal form switching `A(Γ^D) = R Rᵀ - C Cᵀ` and `P, Q` formulas | `exists_switch_normalForm_of_extremal_lt` |
| `lem-few` | Board dimensions `max(s, t) ≤ n / α` | `grid_dims_le_card_div_indepNum`, `max_grid_dims_le_card_div_indepNum` |
| `lem-additive` | Padding zero rows/columns gives `Γ[W] ≃ Rook_N(a, b)` | `signedGridGraph_signedIso_additiveRookGraph_of_extremal_lt` |
| `thm-nec` | Connected extremal graph (`n ≥ 2`) switches to `Rook_N(a, b)` (`N ≥ 2`) | `isSwitchingIso_additiveRookGraph_of_connected_extremal` |
| `cor-inv` | Invariants and uniform vertex energy `2(N - 1)/N` | `connected_extremal_invariants` |
| `thm-balance` (a)–(c), overlap | Balanced / antibalanced / neither trichotomy and overlap | `isBalanced_tfae_of_connected_switchingIso_rook`, `isAntibalanced_tfae_of_connected_switchingIso_rook`, `not_isBalanced_and_not_isAntibalanced_of_three_rows_cols`, `isBalanced_and_isAntibalanced_of_connected_switchingIso_rook` |
| `cor-unsigned` | Mojallal's characterization of extremal unsigned graphs | `unsigned_energy_eq_two_mul_vertexCoverNum_iff` |
| `ex-K3K3` | `Rook_3((1, 1, 1), 0)` extremal (`ℰ = 12`), while `ℰ(K_3 □ K_3) = 16 > 12` | `rook_three_one_zero_counterexample`, `spectrumMultiset_rook_three_one_zero`, `spectrumMultiset_k3_boxProd_k3` |
| `ex-gain` | Complex unit gain graph on `K_3` with `ℰ(Ψ) = 2√3 < 4 = 2 τ(K_3)` | `k3CycleGain_counterexample`, `charpoly_k3CycleGain_adjMatrix`, `eigenvalues_k3CycleGain_adjMatrix`, `sum_abs_eigenvalues_k3CycleGain` |
