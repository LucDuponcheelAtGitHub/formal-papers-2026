# ZOR filters: fast and smaller than fuse filters (`arXiv:2602.03525v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, deterministic peeling algorithm,
correctness and invariance properties, probabilistic false-positive analysis, space-overhead lower
bounds, and constrained auxiliary-fingerprint optimization in Antoine Limasset's *ZOR filters: fast
and smaller than fuse filters* (`arXiv:2602.03525v1`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *ZOR filters: fast and smaller than fuse filters*
- **Author(s)**: Antoine Limasset
- **Copyright**: © 2026 Antoine Limasset
- **Source**: https://arxiv.org/abs/2602.03525v1 (`arXiv:2602.03525v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, algorithms, termination/correctness properties,
  invariance results, uniform-fingerprint false-positive analyses, multi-stage cascading bounds,
  hard space-overhead lower bounds, and the full Appendix A optimization proof from Section 2
  (Methods) and Appendix A of `main.tex` (`arXiv:2602.03525v1`).
- **Out of formal scope**: Section 3 (Results, `main.tex:321–415`) consists of empirical C++
  prototype benchmarks and figures (`Plot/*.png`) rather than formal mathematical theorems.

## Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2602_03525.lean](Papers/arxiv_2602_03525/) | Root re-export module |
| [Papers/arxiv_2602_03525/Defs.lean](Papers/arxiv_2602_03525/Defs.lean) | `xorFold`, consecutive-segment `SegmentHash`, incidence hypergraph, peeling orders, `reverseAssign`, `xorQuery`, Section 2.3 intervention scores and tie-breaking policies |
| [Papers/arxiv_2602_03525/Peeling.lean](Papers/arxiv_2602_03525/Peeling.lean) | Reverse-assignment correctness, always-terminating `zorPeel`, zero-abandonment characterization, `m < n` abandonment lower bound, kept-key invariance, degree-2 unlocking, degree-≥ 2 count+XOR impossibility |
| [Papers/arxiv_2602_03525/Auxiliary.lean](Papers/arxiv_2602_03525/Auxiliary.lean) | Two-stage `zorQuery`, opportunistic skip `opportunisticRemainder`, `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` bridge, exact uniform-fingerprint false-positive probabilities, multi-stage cascading |
| [Papers/arxiv_2602_03525/Optimization.lean](Papers/arxiv_2602_03525/Optimization.lean) | Section 2.5 and Appendix A constrained optimization (`G★ = F★ + log₂(1/α)`) with strict global optimality, `α = 1%` ceiling example, and Section 2.7 hard overhead lower bound `ρ(α, F, G) > 1 + α` |
| [Papers/arxiv_2602_03525/Witness.lean](Papers/arxiv_2602_03525/Witness.lean) | Concrete non-degenerate witnesses on a 6-key 3-regular 3-wise consecutive-segment 2-core, a 3-key peelable instance, and the `α = 1%`, `ε = 2^(-16)` benchmark regime |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2602_03525` and reuse `Mathlib.Data.LawfulXor`,
`Mathlib.Data.FinEnum`, `Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Event`, and
`CslibFrontier.DataStructure.ApproximateMembership.Spec`.

| Source section (`main.tex`) | Lean declaration(s) | Statement summary |
| :--- | :--- | :--- |
| §2.1 (`main.tex:129`) | `SegmentHash.card_cellSet`, `SegmentHash.cellSet_locality` | Consecutive-segment fuse hashing produces `arity` distinct cells within a contiguous window of `arity * segSize` cells |
| §2.1 (`main.tex:132–138`) | `xorFold_update_solve`, `xorFold_reverseAssign_of_mem`, `xorQuery_reverseAssign_of_isPeelingOrder` | Reverse cell-payload assignment over any valid peeling order satisfies `⨁_{u ∈ H(x)} T[u] = f(x)` for all peeled keys |
| §2.2 (`main.tex:141–160`) | `minActiveDeg_ge_two_of_degOneCells_empty`, `zorPeel`, `zorPeel_abandoned_subset`, `zorPeel_isPeelingOrder`, `zorPeel_length_add_abandoned`, `pureZOR_noFalseNegatives_on_kept`, `zorPeel_abandoned_eq_empty_iff` | Always-terminating deterministic ZOR peeling partitions `S` into a valid peeling order on `S \ A` and `A ⊆ S`, with zero false negatives on `S \ A` and `A = ∅` iff `(S, H)` admits a fuse peeling order |
| §2.2 (`main.tex:166`) | `IsPeelingOrder.card_le_cells`, `zorPeel_abandoned_lower_bound` | Choosing `m < |S|` forces at least `|S| - m` abandoned keys |
| §2.3 (`main.tex:173–207`) | `zorPeel_abandoned_card_indep_of_keptKey`, `cellDeg_after_intervention`, `cellDeg_after_intervention_eq_one`, `selectInterventionCell_mem` | Abandoned count is invariant under kept-key selection; degree-2 neighbors sharing one active key with the intervention cell drop to degree 1; all four bounded-scan policies return a minimal-degree active cell |
| §2.4 & §2.6 (`main.tex:211–228, 266–272`) | `zorQuery_noFalseNegatives_of_aux_on_opportunistic`, `staticFilter_noFalseNegatives`, `card_opportunisticRemainder_le`, `combinedFPR_eq`, `combinedFPR_le_add`, `uniform_bitVec_match_prob_real`, `uniform_twoStage_fp_prob_real` | Storing only `A' ⊆ A` eliminates all false negatives on `S`; under uniform independent `BitVec F × BitVec G` fingerprints, single-stage FPR and skip probability equal `2^(-F)` and combined FPR equals `1 - (1 - 2^(-F))(1 - 2^(-G)) ≤ 2^(-F) + 2^(-G)` |
| §2.5 & App. A (`main.tex:232–263, 437–512`) | `bitsPerKey_eq_phiObjective_div_log_two`, `hasDerivAt_phiObjective`, `deriv_phiObjective_eq_zero_iff`, `phiObjective_strict_global_min`, `optimal_auxiliary_fingerprint_size`, `ceil_logb_two_inv_one_percent` | Minimizing `F + α G` subject to `2^(-F) + 2^(-G) = ε` (`α > 0`, `ε ∈ (0, 1)`) has unique global minimizer satisfying `2^(-G★) = α * 2^(-F★)` and `G★ = F★ + log₂(1/α)`; at `α = 1%`, `⌈log₂(1/α)⌉ = 7` |
| §2.7 (`main.tex:275–304`) | `CascadeCovers`, `cascadeQuery_noFalseNegatives`, `cascade_remainder_le_prod`, `cascade_two_stage_remainder_eq`, `cascade_fpr_le_sum`, `auxRelativeOverhead_zorFuse_example`, `auxRelativeOverhead_zorZorFuse_example`, `overheadRatio_gt_one_add_alpha`, `overheadRatio_with_factor_gt` | Multi-stage cascades preserve zero false negatives, decay remainders multiplicatively, obey the FPR union bound, evaluate to `0.80625%` (`ZOR+FUSE`) and `0.7575%` (`ZOR+ZOR+FUSE`) at `α₁ = 0.5%, F = 16`, and satisfy the unconditional lower bound `ρ(α, F, G) > 1 + α` |
| §2.8 (`main.tex:309–317`) | `xorAgg_of_incidentKeys_singleton`, `xorAgg_erase`, `exists_disjoint_deg_two_same_count_xorAgg` | Per-cell `(count, xorAgg)` recovers the unique key at degree 1 and updates incrementally, but fails to identify any incident key for `F ≥ 2` at degree `≥ 2` |

## Formalization Notes

- **Active-cell minimum degree (§2.2, `main.tex:150`)**: The displayed equation writes
  `d_min = min_u d(u)` with `d_min ≥ 2`, which in context (`main.tex:141, 171`) ranges over
  currently *active* cells (`0 < cellDeg H R u`). We formalize `minActiveDeg` over
  `activeCells H R` and prove `2 ≤ minActiveDeg H R` whenever `activeCells H R` is nonempty and
  `degOneCells H R = ∅`.
- **Global optimality in Appendix A (`main.tex:479–512`)**: Appendix A derives the unique
  interior stationary point `φ'(a) = 0 ↔ a = ε / (1 + α)` on `(0, ε)`. In addition to proving
  this exact derivative identity (`hasDerivAt_phiObjective`, `deriv_phiObjective_eq_zero_iff`),
  `phiObjective_strict_global_min` and `optimal_auxiliary_fingerprint_size` verify via
  `ln x ≤ x - 1` that this stationary point is the strict global minimizer over all feasible
  `(F, G)` satisfying `2^(-F) + 2^(-G) = ε`.
