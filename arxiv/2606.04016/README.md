# Formalization of `arXiv:2606.04016`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, structural reductions, encoding
equivalences, exact constraint counts, lower-bound witness, unit-gap theorem, LP-relaxation
separation, and recursive refinement soundness in Mehmet Ergezer, *"Witness-split +
window-cardinality refinement for $r_3(N)$: architecture, empirical results, and a structural hard
pocket"* (`arXiv:2606.04016v1`).

All theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom axioms, and zero `native_decide`.

## Source & Attribution

- **Title**: *Witness-split + window-cardinality refinement for $r_3(N)$: architecture, empirical results, and a structural hard pocket*
- **Author(s)**: Mehmet Ergezer
- **Copyright**: Copyright © 2026 Mehmet Ergezer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04016 (`arXiv:2606.04016v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint is a computational study of the OEIS A003002 frontier case $N = 212$, $K = 44$
for the Salem–Spencer / Roth number $r_3(N)$. Empirical SLURM solver logs, runtime tables, and the
open conjecture $r_3(212) = 43$ (`Problem (R3-212-UB)`) are outside deductive proof; this
formalization proves all mathematical claims underlying the paper's architecture and frontier
reduction:

- Exact equivalence between the paper's definition of $r_3(N)$ on $[1, N]$ and Mathlib's canonical
  `rothNumberNat N` and `ThreeAPFree`.
- Unconditional kernel-verified 43-element lower-bound witness proving $43 \le r_3(211)$ and
  $43 \le r_3(212)$ (`r3_211_ge_43`, `r3_212_ge_43`).
- Monotonicity, unit-step upper bound $r_3(N) \le r_3(N - 1) + 1$, and unit-gap theorem
  $r_3(212) \in \{43, 44\}$ under the explicit OEIS A003002 hypothesis $r_3(211) = 43$.
- General endpoint forcing ($r_3(N - 1) < K \implies 1, N \in A$) and specialization to
  $N = 212$, $K = 44$.
- Exact 3-AP triple count $\lfloor (N - 1)^2 / 4 \rfloor$ ($11{,}130$ for $N = 212$) and
  AP-incidence degree handshaking and reflection invariance.
- Pseudo-Boolean decision-form vs. inequality-form equisatisfiability, reflection lexicographic
  symmetry breaking (`Pi.Lex`), window-cardinality inequality validity and exact active count
  $(N - 1)(N - 2)/2 - 1$ ($22{,}154$ for $N = 212, K = 44$), strict LP-relaxation separation from
  3-AP triples alone, multi-window partition bound, CNF encoding, LRAT refutation soundness
  (`Cslib.Logic.PL.CNF.checkLRAT`), and pair-AND Tseitin redundancy.
- Witness-variable splitting via $d$-bit chunk IDs, AP-prefix pruning soundness and completeness,
  exact $3 \cdot 2^{d-2}$ survival count ($12{,}582{,}912$ at depth $d = 24$), within-prefix
  variable reorder invariance, and inductive recursive refinement tree certification.
- Unconditional non-degenerate intended-domain joint witnesses exercising the feasible full model
  at $(N, K) = (5, 4)$, a closed refinement tree at $(N, K) = (6, 5)$, and a kernel-checked LRAT
  certificate.

## Axioms

- **Explicit external-data hypotheses (not kernel axioms):** Frontier specializations at $N = 212$
  that depend on Cariboni's OEIS A003002 tabulation take `(h211 : rothNumberNat 211 = 43)` as an
  explicit theorem hypothesis rather than an axiom.

## Module Structure & Source Correspondence

All declarations live inside `namespace Papers.arxiv_2606_04016` and are re-exported by
[`Papers/arxiv_2606_04016.lean`](Papers/arxiv_2606_04016/).

| Module | Source sections (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2606_04016/Defs.lean) | §1 (`164-194`), §2.1 (`302-355`), §2.2 (`365-366`), §4.6 (`1141`), §6.1 (`1404-1406`) | `r3`, `threeAPFree_iff_no_ordered_triple`, `addRothNumber_Icc_one`, `rothNumberNat_le_pred_add_one`, `endpoint_forcing`, `endpoint_forcing_of_eq`, `threeAPTriples`, `card_threeAPTriples`, `card_threeAPTriples_212`, `apDegree`, `sum_apDegree_eq_three_mul_card_triples`, `apDegree_reflect`, `reflectSet`, `threeAPFree_reflectSet_iff`, `lexSymBreak`, `lexSymBreak_or_reflectAssign` |
| [`Model.lean`](Papers/arxiv_2606_04016/Model.lean) | §2.1 (`302-348`), §2.3 (`394-413`), §3.2 (`688-691`), §4.3 (`1040-1056`), §4.4 (`1092-1102`), §5.3 (`1252-1264`), §5.4 (`1291-1295`) | `threeAPPBConstr`, `ineqFormModel`, `decisionFormModel`, `endpointForcedModel`, `decisionForm_iff_ineqForm`, `rothNumberNat_le_pred_iff_decisionForm_infeasible`, `windowPBConstr`, `window_cardinality_bound`, `activeWindows`, `card_activeWindows`, `card_activeWindows_212`, `SatisfiesFullModel`, `satisfiesFullModel_feasible_iff`, `rothNumberNat_seven`, `window_not_implied_by_threeAP_lp`, `multi_window_partition_bound`, `threeAPCNF`, `eval_threeAPCNF_iff`, `infeasible_of_sound_cnf_checkLRAT`, `pairAndTseitin_iff_threeAPFree`, `eval_pairAndTseitinTripleCNF_iff` |
| [`Splitting.lean`](Papers/arxiv_2606_04016/Splitting.lean) | §2.2 (`371-383`), §2.4 (`421-458`), §2.5 (`488-490`), §3.5 (`829-834`), §5.3 (`1243-1265`) | `Chunk`, `Chunk.not_feasible_of_not_apFree`, `chunkIdEquiv`, `chunkFromId`, `existsUnique_chunkId_satisfies`, `survivingChunkIds`, `chunk_feasible_iff_exists_surviving`, `card_survivingChunkIds_of_single_forbidden_pair`, `depth24_three_quarters_count`, `survivingChunks_perm_eq`, `card_survivingChunkIds_perm_eq`, `RefinementTree`, `not_feasible_of_refinementTree`, `rothNumberNat_le_pred_of_refinementTree`, `rothNumberNat_le_pred_of_depth_sweep` |
| [`Witness212.lean`](Papers/arxiv_2606_04016/Witness212.lean) | §1 (`189-194`), §3.1 (`535-539`), §4.6 (`1140-1143`), §5.1 (`1163-1174`), §5.3 (`1243-1265`) | `witness43`, `card_witness43`, `threeAPFree_witness43`, `r3_211_ge_43`, `r3_212_ge_43`, `r3_212_bounds`, `r3_212_unit_gap`, `endpoint_forcing_212`, `ProblemR3_212_UB`, `problemR3_212_UB_iff_eq_44`, `not_problemR3_212_UB_iff_eq_43`, `problemR3_212_UB_iff_full_model`, `r3_212_eq_43_of_refinementTree`, `r3_212_eq_43_of_depth_sweep`, `nonvacuity_fullModel_feasible_5_4`, `nonvacuity_refinementTree_infeasible_6_5`, `nonvacuity_lrat_refutation_chunk` |

## Upstream Carriers Used

- `Mathlib.Combinatorics.Additive.AP.Three.Defs`: `ThreeAPFree`, `addRothNumber`, `rothNumberNat`,
  `addRothNumber_Ico`, `rothNumberNat_add_le`, `rothNumberNat_spec`.
- `Mathlib.Order.PiLex`: `toLex` and the lexicographic linear order on `Fin N → Bool`.
- `CslibFrontier.Logics.Propositional.PseudoBoolean`: `Cslib.Logic.PL.PBConstr`, `PBConstr.Holds`,
  `PBConstr.lhs`.
- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.CNF`, `Clause`, `Literal`, `CNF.eval`,
  `CNF.Satisfiable`.
- `CslibFrontier.Logics.Propositional.CNF.LRAT`: `Cslib.Logic.PL.CNF.checkLRAT`,
  `Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRAT`.

## Formalization Notes

- **Canonical 1-indexed vs. 0-indexed intervals**: Mathlib defines `rothNumberNat N` on
  `Finset.range N = {0, ..., N - 1}` whereas the paper works on `[1, N]`. Translation invariance
  (`addRothNumber_Ico`) establishes `addRothNumber (Finset.Icc 1 N) = rothNumberNat N`
  (`addRothNumber_Icc_one`), so `r3` is defined directly as an abbreviation for `rothNumberNat`.
- **Verified 43-element witness**: The preprint references `results/N212_K43_witness.json` as an
  external repository file not embedded in `main.tex`. `Witness212.lean` supplies an explicit
  kernel-verified 43-element 3-AP-free subset `witness43 ⊆ Finset.Icc 1 211 ⊆ Finset.Icc 1 212`
  (containing `{48, 67, 68, 70, 75, 76, 91}`), establishing `43 ≤ rothNumberNat 211` and
  `43 ≤ rothNumberNat 212` unconditionally without external files or `native_decide`.
- **External OEIS value $r_3(211) = 43$**: Where the paper invokes Cariboni's OEIS A003002 value
  $r_3(211) = 43$ (endpoint forcing at $N = 212$, active window count $22{,}154$, and the unit gap
  $r_3(212) \in \{43, 44\}$), the formalization proves every underlying theorem for general
  $(N, K)$ under `rothNumberNat (N - 1) < K` and passes `(h211 : rothNumberNat 211 = 43)`
  explicitly in the $N = 212$ corollaries.
- **AP-prefix pruning with ground assumptions**: In §2.1–§2.2, endpoint forcing pins $x_1 = x_{212} = 1$
  as ground assumptions in every chunk alongside the depth-$24$ split prefix. Modeling each chunk
  with its full pinned-IN set `c.forcedIn` (combining ground assumptions and prefix pins) captures
  both the general AP-prefix pruning soundness (`Chunk.not_feasible_of_not_apFree`) and the exact
  $3/4$ survival count $3 \cdot 2^{22} = 12{,}582{,}912$ when a single prefix pair forms a 3-AP
  with a forced endpoint (`card_survivingChunkIds_of_single_forbidden_pair`).
