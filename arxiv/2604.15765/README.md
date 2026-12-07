# Orkan: Cache-Friendly Simulation of Quantum Operations on Hermitian Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Timo Ziegler, *"Orkan: Cache-friendly simulation of quantum operations on hermitian operators"* (`arXiv:2604.15765`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Orkan: Cache-friendly simulation of quantum operations on hermitian operators*
- **Author(s)**: Timo Ziegler
- **Copyright**: Copyright © 2026 Timo Ziegler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15765 (`arXiv:2604.15765v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces a lower-triangular tiled memory layout for $N \times N$ ($N = 2^n$) Hermitian matrices together with cache-friendly gather–transform–scatter algorithms for simulating $k$-local quantum operations $\Phi(H) = \sum_\alpha K_\alpha H K_\alpha^\dagger$ on density matrices and observables. All mathematical foundations, index bijections, storage formulas, native-gate conjugations, Algorithms 1–3, Appendix A Subroutines 2–4, and tiled expectation-value identities from `main.tex` are formalized without `sorry` inside `namespace Papers.arxiv_2604_15765`, building directly on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_15765` | Root umbrella re-exporting all six submodules. |
| `Papers.arxiv_2604_15765.BitInsert` | Subroutine 1 (`insertBits`, `sub:InsertBits`), `insertBitsEquiv`, bridge to `Cslib.Quantum.splitEquiv`, and single-qubit cross-tile ordering laws. |
| `Papers.arxiv_2604_15765.KrausOps` | Kraus representation (`eq:KrausRep`), Hermiticity/CP-TNI/CPTP preservation, Frobenius-inner-product Schrödinger–Heisenberg duality, `k`-local block updates (`eq:BlockUpdate`), transfer-matrix identities (`eq:KrausMap`), and Algorithm 1 (`alg:k-localKraus`). |
| `Papers.arxiv_2604_15765.NativeGates` | Native local gate conjugation formulas (Pauli-$X$, Pauli-$Y$, diagonal phase gates, permutation gates) and the single-qubit depolarising channel. |
| `Papers.arxiv_2604_15765.TiledLayout` | Packed column-major storage and stride formula, tiled storage count/overhead/Table 1 bounds, lossless Hermitian `encodeTiled`/`decodeTiled`, `k`-local tile span, and the tiled Frobenius expectation-value formula. |
| `Papers.arxiv_2604_15765.IntraTile` | Algorithm 2 (`alg:SingleQubitSingleTile`), intra-tile bit splitting, block disjointness, and exact simulation theorems. |
| `Papers.arxiv_2604_15765.CrossTile` | Appendix A Subroutines 2–4 (`sub:crossTile`, `sub:MultiTileAdj`, `sub:Diagonal`), Algorithm 3 (`alg:SingleQubitMultiTile`), three-way tile-grid partition theorem, unified single-qubit tiled simulation, and a 4-qubit density-matrix witness. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_15765` |
| :--- | :--- |
| Kraus map, CP-TNI/CPTP & Hermiticity (`eq:KrausRep`, `main.tex:189-195, 337`) | `krausMap`, `krausDual`, `krausMap_isHermitian`, `krausMap_posSemidef`, `trace_krausMap_eq_of_tp`, `trace_krausMap_re_le_of_tni`, `isDensityMatrix_krausMap`, `trace_krausMap_mul`, `frobenius_inner_krausMap` |
| Subroutine 1 (`sub:InsertBits`, `main.tex:197-224`) | `insertBitAt`, `insertBits`, `insertBitsEquiv`, `testBit_insertBits_of_mem`, `testBit_insertBits_of_not_mem`, `splitEquiv_fst_insertBitsEquiv`, `splitEquiv_snd_eq_iff_subspace_eq` |
| $k$-local block update (`eq:BlockUpdate`, `main.tex:228-239`) | `embedLocalOp`, `embedLocalOp_eq_place`, `submatrixBlock`, `submatrixBlock_krausMap`, `singleQubit_krausMap_apply` |
| Algorithm 1 & transfer matrix (`alg:k-localKraus`, `eq:KrausMap`, `main.tex:241-291`) | `vecCol`, `transferMatrixCol`, `transferMatrixCol_mulVec_vecCol`, `twoPass_vecCol_eq`, `kLocalKrausAlg`, `kLocalKrausAlg_eq_krausMap`, `vecRow`, `transferMatrixRow`, `transferMatrixRow_mulVec_vecRow`, `transferMatrixRow_two_apply` |
| Native gates (`main.tex:296-303`) | `pauliX2_eq_cslib`, `pauliZ2_eq_cslib`, `pauliX_local_conj_swaps`, `pauliY_local_conj_apply`, `diagonal_local_conj_apply`, `diagonal_local_conj_diag`, `pauliZ_local_conj_apply`, `phaseS_offdiag_shuffle`, `permMatrix_conj_apply`, `embedLocalOp_permMatrix` |
| Depolarising channel (`main.tex:590-597`) | `depolarisingKraus`, `depolarisingKraus_eq_formula`, `depolarisingKraus_tp`, `depolarisingKraus_isDensityMatrix`, `depolarisingKraus_transferMatrixRow_eq_col` |
| Packed storage & stride (`sec:PackedLimitations`, `main.tex:336-350`) | `isHermitian_eq_of_lowerTriangular_eq`, `packedStorageCount`, `packedOffset`, `packedOffset_inj`, `packedOffset_stride` |
| Tiled storage, overhead & Table 1 (`sec:TiledFormat`, `tab:MemoryFootprint`, `main.tex:355-389`) | `tileGridDim`, `numTiles`, `tiledStorageCount`, `tiledStorageCount_of_le`, `tiledStorageCount_sub_packed`, `tiledStorageCount_of_lt`, `tiledStorageCount_zero_eq_packed`, `tiled_overhead_lt_point_one_percent`, `table_memory_footprint_bytes`, `lowerTriTileEquiv`, `encodeTiled`, `decodeTiled`, `decodeTiled_encodeTiled`, `isHermitian_decodeTiled`, `encodeTiled_decodeTiled` |
| $k$-local tile span (`main.tex:454`) | `intraTile_kLocal_same_tile`, `kLocal_tile_span_card` |
| Algorithm 2 (`alg:SingleQubitSingleTile`, `main.tex:394-450`) | `insertBits_intraTile_split`, `intraTileBaseCount`, `intraTileBlockStep`, `intraTileOnTile`, `intraTileUpdate`, `intraTile_block_disjoint`, `intraTileUpdate_encodeTiled`, `decodeTiled_intraTileUpdate` |
| Subroutines 2–4 (`sub:crossTile`, `sub:MultiTileAdj`, `sub:Diagonal`, `main.tex:716-835`) | `crossTile`, `tileTransposeIdx`, `crossTileAdj`, `crossTileDiag`, `crossTileDiag_diag_consistent` |
| Algorithm 3 (`alg:SingleQubitMultiTile`, `main.tex:465-532`) | `insertBits_crossTile_split`, `insertBits_single_zero_gt_one_iff`, `crossTile_lowerTri_invariants`, `crossTileTouched`, `crossTileTouched_nodup`, `crossTile_tile_partition`, `crossTileStep`, `crossTileUpdate`, `crossTileUpdate_encodeTiled`, `decodeTiled_crossTileUpdate` |
| Unified single-qubit tiled simulation & 4-qubit witness | `singleQubitTiledUpdate`, `singleQubitTiledUpdate_encodeTiled`, `decodeTiled_singleQubitTiledUpdate`, `fourQubit_tiled_nonvacuity_witness` |
| Tiled expectation value (`main.tex:537-542`) | `trace_mul_eq_tiled_frobenius` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix.IsHermitian`, `Matrix.PosSemidef`, `Matrix.kroneckerMap` (`⊗ₖ`), `Matrix.trace`, `Matrix.reindex`, `Matrix.IsHermitian.spectral_theorem`.
- **TauCeti**: `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.frobeniusInnerProductSpace`, `Matrix.frobenius_inner_eq_trace_conjTranspose_mul`, `Matrix.frobenius_inner_eq_sum_conj_mul`), `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, `TauCeti.isHermitian_pauli`, `TauCeti.pauli_mul_self`).
- **CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.posSemidef_pureState`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.splitEquiv`, `Cslib.Quantum.place`.

## Formalization Notes

Three minor indexing and summation conventions in `main.tex` (`arXiv:2604.15765`) require clarification for exact machine-checked equality. Each has a compiling counterexample under standard Lean axioms and a corresponding repaired theorem used throughout the package:

1. **Row-major vs. column-major transfer-matrix convention (`main.tex:290`, `main.tex:429-442`, `main.tex:733-830`).**
   Section 2.1 (`main.tex:290`) defines the transfer matrix as $S = \sum_\alpha \overline{L_\alpha} \otimes L_\alpha$ paired with column-major vectorisation (`vecCol`), matching Algorithm 1 (`main.tex:264`, proved in `Papers.arxiv_2604_15765.kLocalKrausAlg_eq_krausMap`). In contrast, Algorithm 2 (`main.tex:429-442`) and Appendix A Subroutines 2–4 (`main.tex:733-830`) gather and scatter $2 \times 2$ blocks in row-major order $(h_{00}, h_{01}, h_{10}, h_{11})$, which requires the row-major transfer matrix $S_{\mathrm{row}} = \sum_\alpha L_\alpha \otimes \overline{L_\alpha}$ (`Papers.arxiv_2604_15765.transferMatrixRow`). Using the column-major $S$ with row-major gather/scatter disagrees on complex channels such as the phase gate $U = \mathrm{diag}(1, i)$ applied to Pauli-$X$, yielding $i$ instead of $-i$ in entry $(0, 1)$ (`Papers.arxiv_2604_15765.transferMatrixCol_vecRow_counterexample`). Notably, for the benchmarked depolarising channel (and real gates such as Pauli-$X$, Hadamard, and CNOT), the two conventions coincide (`Papers.arxiv_2604_15765.depolarisingKraus_transferMatrixRow_eq_col`). Algorithms 2 and 3 are formalized and proved exact using `transferMatrixRow` (`intraTileUpdate_encodeTiled`, `crossTileUpdate_encodeTiled`, `singleQubitTiledUpdate_encodeTiled`).

2. **Prose cross-tile branch condition vs. Algorithm 3 (`main.tex:470-471` vs. `main.tex:509`).**
   Algorithm 3 (`main.tex:509`) branches on the exact condition $t_{i_0} > t_{j_1}$, which is equivalent to $\lfloor t_i / 2^{a'} \rfloor > \lfloor t_j / 2^{a'} \rfloor$ (`Papers.arxiv_2604_15765.insertBits_single_zero_gt_one_iff`). The accompanying prose (`main.tex:470-471`) writes "If $t_i > t_j + 2^{a'}$ ... Otherwise, if $t_i < t_j + 2^{a'}$, then $t_{j_1} > t_{i_0}$", which omits the boundary case $t_i = t_j + 2^{a'}$ (e.g., $a' = 0, t_j = 0, t_i = 1$, where $t_{i_0} = 2 > 1 = t_{j_1}$; `Papers.arxiv_2604_15765.crossTile_prose_eq_counterexample`) and misclassifies pairs where $t_i < t_j + 2^{a'}$ yet $\lfloor t_i / 2^{a'} \rfloor > \lfloor t_j / 2^{a'} \rfloor$ (e.g., $a' = 1, t_j = 1, t_i = 2$, where $2 < 1 + 2$ yet $t_{i_0} = 4 > 3 = t_{j_1}$; `Papers.arxiv_2604_15765.crossTile_prose_lt_counterexample`). The formalization follows Algorithm 3's exact condition $t_{i_0} > t_{j_1}$, under which `Papers.arxiv_2604_15765.crossTile_tile_partition` and `Papers.arxiv_2604_15765.crossTileUpdate_encodeTiled` hold unconditionally.

3. **Off-diagonal index condition in the tiled expectation-value formula (`main.tex:539`).**
   Line 539 states $\operatorname{tr}(\rho O) = \sum_{t_i} \operatorname{Re}\langle O_{t_i, t_i}, \rho_{t_i, t_i}\rangle_F + 2 \sum_{t_i \ge t_j} \operatorname{Re}\langle O_{t_i, t_j}, \rho_{t_i, t_j}\rangle_F$, whose non-strict inequality $t_i \ge t_j$ counts every diagonal tile three times instead of once (for $\rho = O = I_2$, $n = 1, m = 0$, the literal formula evaluates to $6$ rather than $\operatorname{tr}(I_2) = 2$; `Papers.arxiv_2604_15765.tiled_expectation_ge_counterexample`). Replacing $t_i \ge t_j$ with the strict inequality $t_i > t_j$ yields the exact identity proved in `Papers.arxiv_2604_15765.trace_mul_eq_tiled_frobenius`.

## Verification

Built and checked with zero `sorry` under Lean `v4.36.0` (`module` system):

```bash
lake build
lake exe module-system 'Papers.arxiv_2604_15765'
lake exe axioms --module 'Papers.arxiv_2604_15765'
lake exe runLinter --no-build
```
