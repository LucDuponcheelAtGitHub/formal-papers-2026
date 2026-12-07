# Resolution Width Lifts to Near-Quadratic-Depth $\operatorname{Res}(\oplus)$ Size (`lipics-ccc-2026-13`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2026.13`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Resolution Width Lifts to Near-Quadratic-Depth $\operatorname{Res}(\oplus)$ Size** by Dmitry Itsykson, Vladimir Podolskii, and Alexander Shekhovtsov (LIPIcs CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.13`).

## Source & Attribution

- **Title**: *Resolution Width Lifts to Near-Quadratic-Depth Res(⊕) Size*
- **Author(s)**: Dmitry Itsykson, Vladimir Podolskii, and Alexander Shekhovtsov
- **Copyright**: Copyright © Dmitry Itsykson, Vladimir Podolskii, and Alexander Shekhovtsov (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2026-13`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.13; LIPIcs CCC 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.lipics_ccc_2026_13`, building on `Cslib.Logic.PL.{Literal, Clause, CNF}`, `Mathlib.Probability.ProbabilityMassFunction.{Basic, Monad}`, and `CslibFrontier.Logics.Propositional.Resolution.{Proof, Restrict}`:

| Module | Contents |
|---|---|
| `Defs.lean` | $\mathbb{F}_2$ linear forms/systems, $\operatorname{Res}(\oplus)$ refutations (Remark 2.1), parity decision DAGs (Lemma 2.2, §2.5 transformation). |
| `Gadgets.lean` | Clause-wise gadget lifting, 1-stifling & 1-subspace-resilient gadgets (Defs 2.3–2.4, Lemmas 2.5–2.6, `MAJ₃` / Cor 2.7), affine restrictions & block-size. |
| `Closure.lean` | Safe sets/subspaces, Hall-type characterization, canonical closure $\mathrm{Cl}(V)$, uniqueness (Lemma 2.8), monotonicity, span invariance, and cardinality bound $|\mathrm{Cl}(V)| + \dim(\mathrm{Cl}(V)\text{-removed}) \le \dim(V)$ (Lemma 2.9). |
| `WinningStrategy.lean` | Width–depth tracked resolution derivations (`ResDerivesWD`, `ResRefutation`), $w$-good sets (Def 3.1), $(w, h)$-winning strategies (§3.1), Lemma 3.2 and its converse, Lemma 3.3, and the Ben-Sasson–Wigderson single-variable width restriction lemma (Lemma 7.3). |
| `Restriction.lean` | Restricting parity decision DAGs (`ParityDAG.restrict`, Proposition 4.1), restricting lifted CNFs (Proposition 4.2), $\mathcal{H}$-good affine restrictions (Def 4.3), subgraph restriction (Lemma 4.4), and satisfying low-rank linear systems by $\mathcal{H}$-good restrictions (Lemma 4.5). |
| `PMFUtils.lean` | `ENNReal` expectation, event-probability, Markov inequality, finite union bound, pushforward (`mapPMF`), and uniform finset/fintype distributions (`uniformFinsetPMF`, `uniformFintypePMF`) over `Mathlib.Probability.ProbabilityMassFunction`. |
| `RandomWalk.lean` | Disjoint restriction composition, random-walk state & invariants (`WalkState`), Claims 5.2, 5.3, 5.5, and the martingale analysis proving Claim 5.4. |
| `RandomPath.lean` | Inconsistency monotonicity, branch-step inconsistency probability (Lemma 5.7), potential-function induction (Lemma 5.6), and Theorem 5.1 (`exists_path_distribution`). |
| `Lifting.lean` | One-time rollback property, Lemma 6.2, Main Lifting Theorem (Theorem 6.1 / Theorem 1.2), and width-to-size-depth lifting (Corollary 1.3). |
| `ExpanderMatrices.lean` | Elementary logarithmic/binomial bounds and Counting Lemmas 1–2 constructing sparse boundary-expanding supports and linear weight-expanding $\mathbb{F}_2$ matrices. |
| `MatClosure.lean` | Canonical minimal-maximizer closure `matClosure`, size bound, monotonicity, and independent surjectivity off `matClosure`. |
| `SupercriticalFormula.lean` | Binary-tree resolution elimination, `LOCAL-ITER(M, K)` composed with sparse linear maps, poly-size $O(\log n)$-width resolution refutation, Bob's $(w+1, h)$-winning strategy, and self-contained proof of Theorem 6.3. |
| `Supercritical.lean` | Lifting narrow poly-size resolution refutations across $\mathrm{MAJ}_3$, pullback of $\operatorname{Res}(\oplus)$ refutations along injective variable embeddings, Theorem 6.4 / Theorem 1.4, and Corollary 6.5 / Corollary 1.5. |
| `QuadraticSize.lean` | Linear-algebraic subspace sequence lemma (Lemma 7.1), unconditional proof of Alekseev–Itsykson width lifting (Theorem 7.2), and the pure quadratic size lower bound $\frac{w(w+1)}{2}$ (Theorem 7.4 / Theorem 1.6). |
| `Umbrella.lean` | Root re-export plus unconditional non-degenerate joint-hypothesis non-vacuity witnesses (`witness_lifting_and_quadratic_nonvacuous`, `witness_linear_depth_isLittleO`). |

## Claim Correspondence

| Paper Claim | Lean Declaration (`Papers.lipics_ccc_2026_13.*`) |
|---|---|
| Remark 2.1 | `exists_resXorRefutation_of_isProof`, `ResRefutation.toResXor` |
| Lemma 2.2 | `ParityDAG.path_implies`, `ParityDAG.path_implies_of_src` |
| §2.5 Transformation | `ResXorRefutation.toParityDAG` + `_refutes`, `_size_le`, `_width_le`, `_depth_le` |
| Def 2.3 & Def 2.4 | `IsOneStifling`, `IsOneSubspaceResilient` |
| Lemma 2.5 & Lemma 2.6 | `oneSubspaceResilient_prob_notMem`, `IsOneStifling.isOneSubspaceResilient` |
| Corollary 2.7 | `isOneStifling_maj3`, `isOneSubspaceResilient_maj3` |
| Lemma 2.8 & Lemma 2.9 | `closure_unique`, `closure_mono`, `closure_span_eq`, `closure_card_add_finrank_le`, `closure_card_le_finrank` |
| Def 3.1, Lemma 3.2, Lemma 3.3 | `IsGoodSet`, `IsWinningStrategy`, `exists_winningStrategy_of_not_refutableInWidthDepth`, `not_refutableInWidthDepth_of_winningStrategy`, `isGoodSet_of_winningStrategy` |
| Prop 4.1 & Prop 4.2 | `ParityDAG.refutes_restrict`, `liftCNF_restrict_block`, `liftCNF_restrictBy_blocks` |
| Def 4.3, Lemma 4.4, Lemma 4.5 | `IsHGoodWith`, `IsHGood`, `ParityDAG.refutes_subgraph_restrict`, `exists_hGood_satisfies_of_closure_mem` |
| Claims 5.2–5.5 | `claim_5_2`, `claim_5_3`, `claim_5_4`, `claim_5_5` |
| Lemmas 5.6–5.7 & Theorem 5.1 | `lemma_5_7`, `lemma_5_6`, `exists_path_distribution` |
| Lemma 6.2 | `lemma_6_2_with`, `lemma_6_2` |
| Theorem 1.2 / Theorem 6.1 | `lifting_width_depth_to_parityDAG_size_depth`, `lifting_width_depth_to_resXor_size_depth`, `theorem_1_2` |
| Corollary 1.3 | `lifting_width_to_resXor_size_depth`, `corollary_1_3` |
| Theorem 6.3 | `exists_supercritical_resolution_width_depth` |
| Theorem 1.4 / Theorem 6.4 | `exists_supercritical_resXor_size_depth` |
| Corollary 1.5 / Corollary 6.5 | `depth_bounded_resXor_not_pSimulates_resolution`, `depth_bounded_resXor_not_pSimulates_resolution_formula_size` |
| Lemma 7.1 | `exists_ne_zero_card_mem_subspace_ge_finrank_of_pos`, `exists_ne_zero_card_mem_subspace_ge_finrank` |
| Theorem 7.2 | `parityDAG_width_ge_of_resolution_width`, `lifting_resolution_width_to_resXor_width` |
| Lemma 7.3 | `exists_restrict_not_refutableInWidth` |
| Theorem 1.6 / Theorem 7.4 | `parityDAG_size_ge_quadratic_of_resolution_width`, `resXor_size_ge_quadratic_of_resolution_width` |
