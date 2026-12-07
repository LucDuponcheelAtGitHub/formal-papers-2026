# Improved Algorithms for Beck--Fiala with Bounded Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"* (`arXiv:2609.19714v1`).

## Formalization Notes

No substantive statement discrepancies were identified in the compiled TeX of Dylan J. Altschuler, *"Improved Algorithms for Beck--Fiala with Bounded Sets"* (`arXiv:2609.19714v1`).

### Formalization Notes

- **Degenerate `n = 0` column case in bootstrapping (`thm:main`, `main.tex:163–184`)**: In the informal proof of Theorem `thm:main`, the block-size recurrence sets `N_0 = n` and `g(N) = ⌈C d s log(e N)⌉`, which implicitly presupposes `n ≥ 1` so `log(e N)` is real-valued. For `n = 0`, any signing in `{-1, 1}^0` trivially attains discrepancy `0 ≤ C min {d, ...}`. The Lean formalization handles `n = 0` explicitly via the Beck--Fiala fallback branch (`bootstrapNext a 0 = 0`, `fixedDepthRoundPMF`, `uniformRoundPMF`), so `thm_main_fixed`, `thm_main_uniform`, `thm_main`, and `cor_sqrt` hold for all `m, n : ℕ`.
- **Generalizations at `k = 0` and `j = 0`**: Both `thm:main` (`k ≥ 1`) and `cor:sqrt` (`j ≥ 1`) remain valid at `k = 0` and `j = 0` (using `terminalBlockPMF` with `ℓ_1(n) = log(e + n)`), and `cor_sqrt` establishes hereditary discrepancy in both conclusions; the formalization states these results at full generality (`k : ℕ`, `j : ℕ`).

## Source & Attribution

- **Title**: *Improved Algorithms for Beck--Fiala with Bounded Sets*
- **Author(s)**: Dylan J. Altschuler
- **Copyright**: Copyright © 2026 Dylan J. Altschuler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19714 (`arXiv:2609.19714v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope notes**:
  - **Main discrepancy and bootstrapping results**: All theorems, propositions, lemmas, corollaries, and remarks in Sections 1–3 (`thm:main` equations `eq:fixed` and `eq:uniform`, hereditary discrepancy Remark, `cor:sqrt`, `lem:components`, `eq:linear`, `prop:partial`, `lem:covariance`, `alg:partial`, `eq:potential-final`) are formalized unconditionally under standard Lean axioms, with `thm_main_fixed`, `thm_main`, and `cor_sqrt` generalized from `k ≥ 1` / `j ≥ 1` to all `k, j : ℕ` and the second part of `cor_sqrt` also generalized to hereditary discrepancy.
  - **Algorithmic representation**: The randomized algorithms (`alg:partial`, `terminalBlockPMF`, `bootstrapRecPMF`, `fixedDepthRoundPMF`, `uniformRoundPMF`) are formalized as explicit finite-support discrete probability mass functions (`PMF`), together with quantitative deterministic iteration counts (`walkDetSteps_walkEps_le`, `beckFiala_rounding`), subproblem counts (`sum_card_inducedComponent_le`, `card_nonempty_inducedComponents_le`), and geometric retry tail/expected overhead bounds (`retry_tail_and_expected_overhead`). Bit-complexity / Turing-machine runtime models for SDP solvers are not formalized (matching the paper, which black-boxes polynomial-time SDP solving from Bansal--Jiang).

## Shared Foundations (`PaperLib`)

Paper-independent discrepancy foundations proved under standard Lean axioms and reused by this formalization:

- `PaperLib/Combinatorics/Discrepancy/Basic.lean` — hypercube sign vectors (`Discrepancy.IsSignVector`, `Discrepancy.SignVec`) and discrepancy predicates (`Discrepancy.HasDiscrepancyAtMost`).
- `PaperLib/Combinatorics/Discrepancy/BeckFiala.lean` — Beck--Fiala (1981) linear-algebraic rounding (`eq:linear`, `Discrepancy.beckFialaRound`, `Discrepancy.beckFialaSteps`).
- `PaperLib/Combinatorics/Discrepancy/SdpMatrixExistence.lean` — Bansal--Jiang PSD matrix existence with diagonal-dominance constraints via Hahn--Banach separation.
- `PaperLib/Combinatorics/Discrepancy/SdpCovariance.lean` — spectral `PMF` covariance sampling (`Discrepancy.exists_pmf_covariance_tenth`, establishing Lemma `lem:covariance`).

## Module Map (`Papers/arxiv-2609.19714/`)

All declarations live inside `namespace Papers.arxiv_2609_19714`:

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Defs.lean` | `matrixDiscrepancy`, `colSubmatrix`, `matrixHereditaryDiscrepancy`, `colSupportCard`, `rowSupportCard`, `absColSum`, `iterLog`, `iterLogStar` (`eq:logs`), `columnGraph` (`def:columngraph`) |
| `Components.lean` | `PlaneTree` Catalan counting, greedy distance-2 independent set extraction, Lemma `lem:components` (`eq:component-probability`, `eq:component-size`) |
| `WalkDefs.lean` | `signedRows` (`D = 2d`), explicit parameters (`d₀_val`, `C_val`, `c₀_val`, `walkK`, `walkL`, `walkB`, `walkH`, `walkBeta`, `walkAlpha`, `expLambda`, `expP`, `expTheta`), `WalkState`, `rowPotential`, `rowGrad`, `WalkInvariant` |
| `WalkStep.lean` | `walkCovPMF` (via `SdpCovariance`), sequential `walkForLoop` vs `walkBatchUpdate` (`walkForLoop_eq_batch`), `walkStepPMF`, `iterWalkPMF` (`alg:partial`) |
| `BootstrapBounds.lean` | `glueBlockSignings` and non-additive block gluing, `piFinPMF`/`piFintypePMF`, `acceptedPMF` retry bounds, `bootstrapNext`/`bootstrapRecSize`, `fixed_depth_error_le`, `uniform_depth_error_le` |
| `WalkTermination.lean` | `WalkInvariant` and `FrozenNonBInvariant` preservation, deterministic termination in `walkDetSteps n eps` steps, `walkFinalX`, `walkFinalPMF`, `eq:walk-error` |
| `PotentialDefs.lean` | `indepRows`, `rawYHat` (`eq:raw-Y`), `TrackedWalkState`, `trackedX`/`trackedPsi`, `trackedPsi_init_lt` (`eq:potential-initial`), `eq:tracked-row-sum`, `{R ⊆ B} ⟹ {Ψ > r/100}` |
| `AuxProcessEquiv.lean` | Pathwise stopping times `entryTime` (`σ`) and `exitTime` (`ρ`), `auxProcessX` (`eq:process-update`), exact equivalence with `trackedX` |
| `RowDrift.lean` | Elementary exponential Taylor bounds, `eq:row-expansion`, `eq:increment-bounds`, `eq:lambda-theta`, `row_expected_drift_le` (`eq:row-drift`) |
| `PotentialExpansion.lean` | `walkZ`, `walkD` (`eq:drift`), `eq:potential-expansion`, `eq:potential-drift` |
| `PotentialVariance.lean` | Level variance bound (`eq:level-variance`) and Cauchy--Schwarz level sum (`eq:all-variance`) |
| `PotentialMoment.lean` | `walkNu`, `walkQ`, `walkEps`, `eq:multiplicative`, `iterTrackedPMF_exp_moment_final` (`eq:potential-final`) |
| `PartialRounding.lean` | Finite-support `PMF` Markov inequality, `walkFinalPMF_joint_tail` (`eq:joint-tail`), `partialRoundPMF`, `exists_partial_rounding` (`prop:partial`), `walkDetSteps_walkEps_le` |
| `Bootstrap.lean` | `beckFiala_rounding` (`eq:linear`), `terminalBlockPMF`, `bootstrapStep_accept_prob`, `glueSignVec`, `bootstrapRecPMF`, `bootstrapRecPMF_spec` |
| `Main.lean` | `fixedDepthRoundPMF`, `uniformRoundPMF`, `thm_main_fixed`, `thm_main_uniform`, `thm_main` (`eq:fixed`, `eq:uniform`), hereditary Remark, `cor_sqrt` (`cor:sqrt`), retry/component complexity |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_19714'
lake exe axioms --module 'Papers.arxiv_2609_19714'
```
