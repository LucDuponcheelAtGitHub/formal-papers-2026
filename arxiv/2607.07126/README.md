# Separation Logic for Memory Conflict Detection in High-Level Synthesis (`arXiv:2607.07126`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the spatial memory model, polymorphic bank predicates, Conflict-Free Unrolling (CFU) condition, algebraic SMT translation, conservative sequential fallback, and Theorem 1 (Hardware Safety via Spatial Soundness) from Yeonseok Lee, *Separation Logic for Memory Conflict Detection in High-Level Synthesis* (`arXiv:2607.07126`).

All definitions and theorems live in `namespace Papers.arxiv_2607_07126` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib's `Finmap` for finite partial SRAM heaps.

## Source & Attribution

- **Title**: *Separation Logic for Memory Conflict Detection in High-Level Synthesis*
- **Author(s)**: Yeonseok Lee
- **Copyright**: Copyright © 2026 Yeonseok Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07126 (`arXiv:2607.07126v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2607_07126.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2607_07126/Syntax.lean` — Formal BNF syntax (`Expr`, `Pure`, `Spatial`), hardware values and strict subset `𝕃 ⊂ Val` (`Val.addrSet_ssubset_univ`), monotonic SSA store (`Store`, `Store.Extends`, evaluation monotonicity), finite partial heap (`Heap := Finmap (fun _ : Loc ↦ Val)`), heap disjointness (`heap_disjoint_iff_keys`), separating conjunction (`sepPred`), and iterated separating conjunction (`bigSep`, `Spatial.bigSepFin`).
- `Papers/arxiv_2607_07126/BankPredicates.lean` — Static hardware environment (`HardwareEnv`), ceiling block size (`blockSize`), cyclic/block/complete/polymorphic bank predicates (`bankPredCyc`, `bankPredBlk`, `bankPredComp`, `bankPred`), complete partitioning boundary-case equivalences (`bankPredCyc_eq_bankPredComp`, `bankPredBlk_eq_bankPredComp`), pairwise bank disjointness (`bankAddrs_disjoint`), Array Composition Rule (`arrayCompositionRule`), full `Spatial.Sat` semantics (including pointer non-aliasing `Spatial.pointsTo_sep_ne`), and symbolic/semantic bank mapping (`bankMapExpr`, `bankMapVal`, `bankMapExpr_evalNat`).
- `Papers/arxiv_2607_07126/Soundness.lean` — Conflict-Free Unrolling spatial formula (`cfuSpatial`, `cfuSpatial_sat_iff`), Spatial Collapse (`cfu_spatial_collapse`, `cfu_spatial_collapse_inBounds`), algebraic SMT translation (`translateVC`, `pairwiseNeq_sat_iff`), algebraic–spatial equivalence on in-bounds traces (`translateVC_valid_iff_cfu_satisfiable`), SMT verification status and permission mapping `M(S)` (`SmtStatus`, `permissionMap`), conservative sequential fallback safety (`conservative_fallback_safety`), **Theorem 1 (Hardware Safety via Spatial Soundness)** (`hardwareSafety_via_spatialSoundness`, `hardwareSafety_with_arrayFrame`), and intended-domain non-vacuity witnesses (`witness_nonAffine_cyclic_theorem1`, `witness_block_spatial_collapse`, `witness_oracle_parallel_and_fallback`, `witness_complete_partitioning_frame`).

## Paper-to-Lean Correspondence (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_07126.*`) | Summary |
| :--- | :--- | :--- |
| §3 BNF Grammar (`main.tex:245-249`) | `Expr`, `Pure`, `Spatial` | Flat LLVM IR expressions (with non-affine multiplication, modulo, division), pure conditions, and spatial assertions |
| §3.1 Store & Heap (`main.tex:260-414`) | `Store`, `Store.Extends`, `Heap`, `Val.addrSet_ssubset_univ`, `heap_disjoint_iff_keys`, `sepPred`, `Spatial.pointsTo_sep_ne` | Monotonic SSA store, finite partial `Finmap` heap, strict subset `𝕃 ⊂ Val`, heap disjointness, separating conjunction, pointer non-aliasing |
| §3.2 Bank Predicates (`main.tex:422-462`) | `HardwareEnv`, `blockSize`, `bankPredCyc`, `bankPredBlk`, `bankPredComp`, `bankPred`, `mem_bankOffsetsCyc_iff`, `mem_bankOffsetsBlk_iff`, `bankPredCyc_eq_bankPredComp`, `bankPredBlk_eq_bankPredComp` | Cyclic, block, complete, and polymorphic bank predicates matching exact integer bounds and `N = M` boundary collapse |
| §3.2 Array Composition (`main.tex:463-471`) | `arrPred`, `bankAddrs_disjoint`, `arrayCompositionRule`, `bankPred_sep_self_false` | `arr(A) ↔ ⊛_{k=0}^{N-1} bank(k, A, N)`, pairwise bank disjointness, and non-empty bank self-separation contradiction |
| §4.1 Bank Mapping & CFU (`main.tex:587-611`) | `bankMapVal`, `bankMapExpr`, `bankMapExpr_evalNat`, `cfuSpatial`, `cfuSpatial_sat_iff` | Hardware bank mapping `B(expr, N)` and Conflict-Free Unrolling `cfu(E, A, N)` |
| §4.2 Spatial Collapse (`main.tex:613-631`) | `sepPred_self_false_of_mem`, `cfu_spatial_collapse`, `cfu_spatial_collapse_inBounds` | Concurrent same-bank accesses collapse `cfu(E, A, N)` to `⊥` |
| §5.1 SMT Translation (`main.tex:761-781`) | `VerificationCondition`, `pairwiseNeq`, `translateVC`, `translateVC_valid_iff_cfu_satisfiable` | Pairwise inequality matrix `T(π ⊢ cfu(K, A, N))` and equivalence with spatial satisfiability on in-bounds traces |
| §5.2 Conservative Fallback (`main.tex:783-803`) | `SmtStatus`, `ScheduleMode`, `permissionMap`, `SoundSmtOracle`, `sequentialSchedule_collisionFree`, `conservative_fallback_safety` | Permission mapping `M(S)` routing `Unsat`/`Unknown`/`T_out` to collision-free sequential RTL |
| §6 Theorem 1 (`main.tex:811-844`) | `hardwareSafety_via_spatialSoundness`, `hardwareSafety_with_arrayFrame` | Full 4-step proof of Hardware Safety via Spatial Soundness plus physical SRAM array framing |

## Scope & Modeling Notes

- Every mathematical definition, predicate, equivalence, fallback guarantee, and Theorem 1 in `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Expression division and modulo (`Expr.div`, `Expr.mod`) require a strictly positive divisor (`0 < b`) so that division-by-zero totalization cannot fabricate spurious evaluations.
- Concrete intended-domain witnesses verify all main hypotheses jointly on an unbounded symbolic non-affine cyclic loop (`expr_i = %x · %Y + %y + i`, `M = 16`, `N = 4`, `U = 4`), Figure 3's block-partitioned conflict/parallel cases (`M = 8`, `N = 4`, `B = 2`) with a computable sound SMT oracle (`basicSmtOracle`), and Figure 3's complete-partitioned array framing (`M = 8`, `N = 8`).
