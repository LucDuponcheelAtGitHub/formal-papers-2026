# Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Toshiharu Minematsu and Shunsuke Inenaga,
*Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

Every compiled definition, lemma, theorem, corollary, and algorithm (Lemmas 1–7, Theorems 1–2,
Corollary 1, and Algorithms 1–5) from `main.tex` is formalized in
`namespace Papers.arxiv_2607_00389` under standard Lean axioms, together with concrete
`StateTransitionImpl` realizations and non-degenerate multi-step witnesses over `Fin 3`.

## Source & Attribution

- **Title**: *Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees*
- **Author(s)**: Toshiharu Minematsu, Shunsuke Inenaga
- **Copyright**: Copyright © 2026 Toshiharu Minematsu, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00389 (`arXiv:2607.00389v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Approach

The formalization covers all 15 compiled mathematical and algorithmic items in `main.tex`:

- **String combinatorics & periodic representatives (Section 3, Lemmas 1–2)**: proved directly on
  arbitrary lists `S : List α` (`[DecidableEq α]` / `[LinearOrder α]`), reusing `List.lcpLen` and
  the KMP border–period equivalence `Cslib.Algorithms.Lean.KMP.isProperBorderLen_iff_isPeriod`.
- **Modular data-structure specifications, refinements, and amortized complexity
  (Sections 4–5 & Appendix A)**: formalized in the `CslibFrontier.DataStructure.StateTransition`
  framework (`StateTransitionSpec`, `Refinement`, `Refinement.comp`, `Refinement.Amortized`,
  `StateTransitionImpl`, `Amortized`).
  - **Theorem 1 (`thm:lce`)** refines `slidingLCESpec` onto `slidingSuffixTreeLCASpec` with zero
    extra potential, `1` shift call per shift (`cShift`), and at most `4` worst-case query calls
    (`4 * cQuery`) per LCE query.
  - **Lemma 4 (`lem:generic-deque`)** refines `slidingMinimizerSpec` onto
    `keyedWindowSpec × dequeSpec` with explicit monotone-deque potential
    `(2 * cDeq + cCmp) * D.length`, amortized `cShift + 2 * cKeyQ + 2 * cCmp + 7 * cDeq` per
    shift, and worst-case `cDeq` per query.
  - **Corollary 1 (`cor:lce-min`)** composes `genericDequeRefinement`, `lceKeyOracleRefinement`,
    and `lceRefinement` algebraically via `Refinement.comp` and `Refinement.Amortized.comp`.
  - **Lemma 7 (`lem:token-lifecycle`)** refines `keyedWindowSpec` onto an LCE-free, LCA-free lower
    specification `bpLinkedTreeOMSpec × tokenStoreSpec`, where `tokenStoreCharge` meters the exact
    Appendix A step count of Algorithms 2–5 (including `DeleteToken` handle-list clearing and
    `RepairRepresentatives` loop iterations). The joint potential
    `6 * cTok * numImplicit (currentWindow d T) + cTok * totalHandles st` certifies amortized
    `cShift + 18 * cTok` per shift and worst-case `2 * cTok + cOM` per key comparison, with linear
    space `≤ d` for window length, active tokens, queued occurrences, and attached handles.
  - **Theorem 2 (`theo:lcefree-min`)** composes `genericDequeRefinement` with
    `tokenLifecycleRefinement` via `Refinement.comp`, establishing exact leftmost lexicographic
    `k`-mer minimizers in `O(d)` space (`≤ d` per component), `cShift + 24 * cTok + 4 * cOM +
    7 * cDeq` amortized time per shift (i.e., `O(1)` amortized over constant-size alphabets and
    `O(log σ)` over general alphabets of size `σ` when parameterized by the sliding suffix tree's
    shift cost `cShift`), and `cDeq` (`O(1)`) worst-case query time, with zero LCE or dynamic LCA
    operations.
- **Concrete realizations & non-vacuity (`Witnesses.lean`)**: every lower specification
  (`slidingSuffixTreeLCASpec`, `windowBufSpec`, `dequeSpec`, `bpLinkedTreeOMSpec`,
  `tokenStoreSpec`) is realized by a concrete, `sorry`-free `StateTransitionImpl`, instantiating
  `thm_lce_realized`, `cor_lce_min_realized`, `lem_token_lifecycle_realized`, and
  `theo_lcefree_min_realized` unconditionally for all `[LinearOrder α]` and `d, k : ℕ`, alongside
  concrete multi-step witnesses over `Fin 3`.

## Source-to-Lean Mapping

All declarations below reside in `namespace Papers.arxiv_2607_00389`.

| Paper item (`main.tex` lines) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Lemma 1 (`lem:period`, `212–215`) | `Defs.lean` | `induced_period` |
| Lemma 2 (`lem:representative`, `235–242`) | `Defs.lean` | `periodicRep`, `representative_leaf`, `repMap`, `repMap_spec` |
| Algorithm 1 (`alg:lce`, `288–313`) | `LCE.lean` | `lceByRep`, `lceMethods` |
| Lemma 3 (`lem:lce-correct`, `315–318`) | `LCE.lean` | `lceByRep_eq_lce`, `cmpKmerByLce_eq_compare` |
| Theorem 1 (`thm:lce`, `327–330`) | `LCE.lean` | `slidingLCESpec`, `slidingSuffixTreeLCASpec`, `lceRefinement`, `lceRefinement_amortized`, `thm_lce_realized` |
| Lemma 4 (`lem:generic-deque`, `349–354`) | `GenericDeque.lean` | `dequeSlide`, `DequeInv`, `dequeInv_slide`, `genericDequeRefinement`, `genericDequeRefinement_amortized`, `lem_generic_deque_realized` |
| Corollary 1 (`cor:lce-min`, `381–384`) | `LCEMinimizer.lean` | `lceKeyOracleRefinement`, `lceMinimizerRefinement`, `cor_lce_min_space`, `cor_lce_min_amortized`, `cor_lce_min_realized` |
| Theorem 2 (`theo:lcefree-min`, `397–401`) | `LCEFreeMinimizer.lean` | `lceFreeMinimizerRefinement`, `theo_lcefree_min_space`, `theo_lcefree_min_amortized`, `theo_lcefree_min_realized` |
| Lemma 5 (`lem:short-activation`, `626–630`) | `FrontierTokens.lean` | `short_leaf_activation`, `short_leaf_activation_stream` |
| Lemma 6 (`lem:token-order`, `639–649`) | `FrontierTokens.lean` | `kmer_interval_contiguous`, `compareTokens`, `lem_token_order_eq_iff`, `lem_token_order_cmp_ne`, `lem_token_order_lt_iff`, `lem_token_order_cmp` |
| Lemma 7 (`lem:token-lifecycle`, `659–663`) | `FrontierTokens.lean`, `TokenLifecycle.lean`, `TokenLifecyclePhase1.lean`, `TokenLifecycleShift.lean`, `LCEFreeMinimizer.lean` | `leafEvent_amortized_budget`, `TokenInv`, `TokenInv.space_bounds`, `applyLeafEvents_midInv`, `tokenShiftStep_inv`, `tokenLifecycleRefinement`, `lem_token_lifecycle_amortized`, `lem_token_lifecycle_realized` |
| Algorithm 2 (`alg:minimizer`, `734–777`) | `TokenLifecycle.lean`, `LCEFreeMinimizer.lean` | `tokenShiftStep`, `tokenLifecycleMethods`, `lceFreeMinimizerRefinement` |
| Algorithm 3 (`alg:token-leaf-events`, `779–841`) | `TokenLifecycle.lean`, `TokenLifecyclePhase1.lean` | `detachHandle`, `locateFrontierNode`, `processHandle`, `onNewLeaf`, `onDeleteLeaf`, `onRetargetLeaf`, `applyLeafEvent`, `applyLeafEvents` |
| Algorithm 4 (`alg:token-repair`, `843–867`) | `TokenLifecycle.lean`, `TokenLifecycleShift.lean` | `clearHandleTokens`, `deleteToken`, `repairListLoop`, `repairRepresentatives` |
| Algorithm 5 (`alg:token-deque`, `869–909`) | `TokenLifecycle.lean`, `TokenLifecycleShift.lean`, `GenericDeque.lean` | `getToken`, `insertOccurrence`, `deleteOccurrence`, `genericDequeMethods` |

## Modules

- `Papers/arxiv_2607_00389.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2607_00389/Defs.lean` — Core definitions (`lce`, `kmer`, `IsLeftmostMinimizer`,
  `leftmostMinimizer`, `slideWindow`, `winStart`, `currentWindow`, `IsActiveKmerPos`,
  `leftmostMinimizerAbs`, `IsImplicit`, `IsLeafRepresented`, `firstImplicit`, `periodicRep`,
  `repMap`) and Lemmas 1–2.
- `Papers/arxiv_2607_00389/LCE.lean` — Algorithm 1, Lemma 3, and Theorem 1.
- `Papers/arxiv_2607_00389/GenericDeque.lean` — Pure monotone deque invariants, Lemma 4, and
  `refinementProdLeft` composition helpers.
- `Papers/arxiv_2607_00389/LCEMinimizer.lean` — Section 4.3 character-buffer key oracle and
  Corollary 1.
- `Papers/arxiv_2607_00389/FrontierTokens.lean` — Lemma 5 (`short_leaf_activation`), suffix-leaf
  lexicographic interval contiguity, Lemma 6 (`lem_token_order_*`), and implicit-suffix potential
  (`numImplicit`, `leafEvent_amortized_budget`).
- `Papers/arxiv_2607_00389/TokenLifecycle.lean` — Appendix A data structures and routines,
  handle-potential work lemmas, `TokenInv`, and `TokenInv.space_bounds`.
- `Papers/arxiv_2607_00389/TokenLifecyclePhase1.lean` — Phase 1 (`applyLeafEvents_midInv`)
  preservation and amortized handle-potential bound.
- `Papers/arxiv_2607_00389/TokenLifecycleShift.lean` — Phases 2–4 (`deleteOccurrence_phase2`,
  `repairListLoop_phase3`, `postDelInv_processHandle_last`) and full shift preservation
  (`tokenShiftStep_inv`).
- `Papers/arxiv_2607_00389/LCEFreeMinimizer.lean` — Decoupled LCE-free, LCA-free
  `bpLinkedTreeOMSpec` and `tokenStoreSpec`, Lemma 7, and Theorem 2.
- `Papers/arxiv_2607_00389/Witnesses.lean` — Concrete `StateTransitionImpl` realizations
  (`sstLCAImpl`, `lceMinimizerLowerImpl`, `bpLinkedTreeOMImpl`, `tokenLifecycleLowerImpl`,
  `lceFreeMinimizerLowerImpl`) and concrete ground witnesses over `Fin 3`.

## Upstream Reuse

- **CSLib**: `Cslib.Algorithms.Lean.KMP.isProperBorderLen_iff_isPeriod`,
  `Cslib.Algorithms.Lean.KMP.IsPeriod`, `Cslib.Algorithms.Lean.KMP.IsProperBorderLen`.
- **cslib-frontier**: `List.lcpLen` (`CslibFrontier.Foundations.Data.List.LCP`), lexicographic
  prefix ordering lemmas (`CslibFrontier.Foundations.Data.List.Lex`), and the state-transition
  refinement and amortized-analysis framework
  (`CslibFrontier.DataStructure.StateTransition.{Refinement,Amortized,Impl}`).
- **Mathlib**: `LinearOrder`, `List.Lex`, `List.Nodup`, `Function.update`, `compareOfLessAndEq`.
