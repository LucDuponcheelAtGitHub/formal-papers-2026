# Randomized Separations in Black-Box TFNP (`arXiv:2606.04697`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Fedor Kiselev's paper *Randomized separations in black-box TFNP*
(`arXiv:2606.04697v1`), proving the general lifting theorem from deterministic to randomized
black-box TFNP non-reducibility (Theorem 3.1) and all four applications to `PPP` (`Pigeon`), `PPAD`
(`BijPigeon`), `t-PPP` (`t-Pigeon`, including the parameter-reduction step for arbitrary
nondecreasing polylogarithmic `t`), and `PPA` (`Lonely`), together with Appendices A–C.

## Source & Attribution

- **Title**: *Randomized separations in black-box TFNP*
- **Author(s)**: Fedor Kiselev
- **Copyright**: Fedor Kiselev
- **Source**: https://arxiv.org/abs/2606.04697 (`arXiv:2606.04697v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2606_04697`, with module files in
`Papers/arxiv_2606_04697/` exported by `Papers/arxiv_2606_04697.lean`.

| Module | Contents |
|---|---|
| `QueryTree.lean` | Multi-valued decision trees (`QueryTree`), partial assignments (`PartialAssignment`), execution paths, `bind`, `substitute`, `relabelByPath`, `restrict`, `ofFunction`. |
| `BlackBoxTFNP.lean` | Section 2: `IsPolyLog`, `SearchProblemInstance`, `SearchProblem`, `InTFNP` (Definition 2.1), `PseudoReduction`, `ReducibleOn`/`Reducible` (Definition 2.2), `RandReducibleOn`/`RandReducible` (Definition 2.3), Yao's principle (Lemma 2.4), partial assignments & witnessing (Definitions 2.5–2.6), honesty & perceptiveness (Definitions 2.7–2.8, Lemma 2.9, Corollary 2.10), restrictions (`restrict`, Definition 2.11, Lemma 2.12). |
| `MainTheorem.lean` | Section 3: `UniformExtension`, Main Lifting Theorem (Theorem 3.1, `no_randReducible_of_no_reducible`), dense input subset equivalence (Lemma 3.2), bipartite stratum expansion (Lemma 3.3), tiling optimality (Lemma 3.4), and Claim 3.5. |
| `Symmetry.lean` | Reusable permutation-symmetry helpers for `UniformExtension`, constant singleton ratios, and stratified neighborhood regularity. |
| `PigeonPPPBasic.lean` | Section 4.1 definitions: `pigeonInst`, `pigeonProblem`, `InPPP` (Definition 4.1), `pigeonHard`, `pigeonP`, symmetry action, stabilizer transitivity, and Condition (2c). |
| `PigeonPPP.lean` | Section 4.1 & Appendix A: exact stratum counting (`pigeon_stratum_card`), ratio bound, Conditions (2b) and (2d), and `pigeon_no_randReducible_of_no_reducible` / `pigeon_reducible_iff_randReducible`. |
| `BijPigeonPPAD.lean` | Section 4.2: `injPigeonInst`/`InPPADS`, `bijPigeonInst`/`InPPAD` (Definition 4.2), depth-2 reductions to consistent inputs, order-preserving bijection with `Pigeon`, and `bijPigeon_no_randReducible_of_no_reducible` / `bijPigeon_reducible_iff_randReducible`. |
| `TPigeonBasic.lean` | Section 4.3 definitions: `tPigeonInst`, `tPigeonProblem`, `InTPPP` (Definition 4.3), unconditional padding (`tPigeon_reducible_of_le`), fibers, `tPigeonHard`, `tPigeonP`, refinement. |
| `TPigeonSymmetry.lean` | Section 4.3 symmetry: `Perm (Fin ((t-1)*N+1)) × Perm (Fin N)` action, consistency characterization, stabilizer transitivity, and Condition (2c). |
| `TPigeonCount.lean` | Appendix B & Condition (2d): exact stratum count (`tPigeon_stratum_card_mul`, `tPigeon_stratum_card`), ratio bound (`tPigeon_appendix_b_step_real`), and `tPigeon_tiling_bound`. |
| `TPigeonTPPP.lean` | Section 4.3 completion: discrete IVT (`exists_tPigeon_preimage`), Condition (2b) (`tPigeon_reducible_restrict`), parameter reduction to `t ≤ √(log₂ N)` (`tPigeon_reduce_to_sqrt`), and `tPigeon_no_randReducible_of_no_reducible` / `tPigeon_reducible_iff_randReducible`. |
| `LonelyBasic.lean` | Section 4.4 definitions: `lonelyInst`, `lonelyProblem`, `InPPA` (Definition 4.4), `lonelyConsistent`, depth-2 reduction to consistent inputs, `lonelyHard`, `lonelyP`, dense extension, refinement. |
| `LonelySymmetry.lean` | Section 4.4 symmetry: `Perm (Fin (2*N+1))` action, consistency characterization, canonical smaller-endpoint sets (`lonelyLowSet`), stabilizer transitivity, and Condition (2c). |
| `LonelyPPA.lean` | Section 4.4 & Appendix C: exact stratum count (`lonely_stratum_card_mul`, `lonely_stratum_card`), Appendix C counterexample (`appendix_c_lonely_formula_counterexample`), repaired step bound (`lonely_appendix_c_step`), Conditions (2b) and (2d), and `lonely_no_randReducible_of_no_reducible` / `lonely_reducible_iff_randReducible`. |
| `Witnesses.lean` | Concrete non-degenerate (`N ≥ 2`, `t = 3`) non-vacuity witnesses for all problem instances, Lemma 3.2, Lemma 3.3, Lemma 3.4, Theorem 3.1, and an unconditional randomized non-reducibility witness (`pigeon_not_randReducible_trivialTFNP`). |

## Paper-to-Lean Correspondence

| Paper Item | Source Location (`arxiv_1.tex`) | Lean Declaration (`Papers.arxiv_2606_04697.*`) |
|---|---|---|
| Def. 2.1 (`TFNP`, black-box search problem) | §2.1 | `SearchProblemInstance`, `SearchProblem`, `SearchProblem.InTFNP` |
| Def. 2.2 (pseudo-reduction, complexity, `Reducible`) | §2.1 | `PseudoReduction`, `PseudoReduction.complexity`, `ReducibleOn`, `Reducible` |
| Def. 2.3 (randomized reduction) | §2.1 | `RandReducibleOn`, `RandReducible` |
| Lemma 2.4 (Yao's principle) | §2.1 | `randReducibleOn_iff_distributional`, `randReducible_iff_distributional` |
| Def. 2.5–2.6 (partial assignment, witnessing) | §2.2 | `PartialAssignment`, `SearchProblemInstance.Witnesses`, `SearchProblemInstance.IsWitnessing` |
| Def. 2.7–2.8 (honesty, perceptiveness) | §2.3 | `PseudoReduction.IsHonest`, `PseudoReduction.IsPerceptive` |
| Lemma 2.9 (bad-input witness) | §2.3 | `PseudoReduction.exists_bad_pa_of_isBadInput` |
| Corollary 2.10 (bad-input set structure) | §2.3 | `PseudoReduction.exists_bad_pa_finset` |
| Def. 2.11 & Lemma 2.12 (restriction property) | §2.4 | `SearchProblem.restrict`, `PseudoReduction.restrict`, `PseudoReduction.isBadInput_of_restrict` |
| Theorem 3.1 (Main lifting theorem) | §3 | `no_randReducible_of_no_reducible` |
| Lemma 3.2 (dense input subset) | §3.1 | `reducibleFrom_iff_of_dense_subset` |
| Lemma 3.3 (good graph expansion) | §3.1 | `good_graph_expansion` |
| Lemma 3.4 & Claim 3.5 (tiling optimality) | §3.1 | `tiling_optimality`, `consistentOn_iff_exists_extendsPA` |
| Def. 4.1 & §4.1 (`PPP` / `Pigeon` + Appendix A) | §4.1; App. A | `pigeonProblem`, `InPPP`, `pigeon_stratum_card`, `pigeon_no_randReducible_of_no_reducible`, `pigeon_reducible_iff_randReducible` |
| Def. 4.2 & §4.2 (`PPADS` / `InjPigeon`, `PPAD` / `BijPigeon`) | §4.2 | `injPigeonProblem`, `InPPADS`, `bijPigeonProblem`, `InPPAD`, `bijPigeon_no_randReducible_of_no_reducible`, `bijPigeon_reducible_iff_randReducible` |
| Def. 4.3 & §4.3 (`t-PPP` / `t-Pigeon` + Appendix B) | §4.3; App. B | `tPigeonProblem`, `InTPPP`, `tPigeon_stratum_card`, `tPigeon_reduce_to_sqrt`, `tPigeon_no_randReducible_of_no_reducible`, `tPigeon_reducible_iff_randReducible` |
| Def. 4.4 & §4.4 (`PPA` / `Lonely` + Appendix C) | §4.4; App. C | `lonelyProblem`, `InPPA`, `lonely_stratum_card`, `lonely_no_randReducible_of_no_reducible`, `lonely_reducible_iff_randReducible` |

## Formalization Notes

1. **Appendix C free-vertex count (`arxiv_1.tex:913, 918-919`, `arXiv:2606.04697v1`)**: In the
   `Lonely_N` instance on `2N + 1` vertices, fixing `r` pairs (covering `2r` vertices) leaves
   `2N + 1 - 2r` unassigned vertices, matching Figure 4 (`arxiv_1.tex:798`, which writes
   `2N - 2r + 1`). In Appendix C (`arxiv_1.tex:913, 918-919`), the formula for `a_l` and the
   subsequent ratio step write `2N - 1 - 2r` in place of `2N + 1 - 2r`. The theorem
   `Papers.arxiv_2606_04697.appendix_c_lonely_formula_counterexample` exhibits `N = 2, r = 1,
   k = 1, l = 1` where the true stratum cardinality is `3` while the printed expression with
   `2N - 1 - 2r` evaluates to `0`. Using the true count `2N + 1 - 2r` gives the exact step identity
   `lonely_appendix_c_step_nat` and the clean bound `a_{l+1} / a_l ≤ 3 r s² / (N - s - r + 1)`
   (`lonely_appendix_c_step`), leaving Condition (2d) and the main `PPA` theorem unaffected.
2. **Lemma 3.3 (`good_graph_expansion`) zero-degree strata**: In `good_graph_expansion`, we require
   strict positivity `0 < d₁ k` on the return degrees `d_{k → 0}` (so dividing by `d_{k → 0}` is
   well-defined), while permitting `d₀ k ≥ 0` on the outgoing degrees `d_{0 → k}`. This is strictly
   more general than assuming both `d_{0 → k}, d_{k → 0} > 0` and handles empty or zero-outgoing
   strata uniformly without affecting the proof.
