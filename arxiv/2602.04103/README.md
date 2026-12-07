# QuadRank: Engineering a High Throughput Rank (`arXiv:2602.04103`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *QuadRank: Engineering a High Throughput Rank*
- **Author(s)**: R. Groot Koerkamp
- **Copyright**: \Copyright{Ragnar Groot Koerkamp} (Copyright © 2026 Ragnar Groot Koerkamp)
- **Source**: https://arxiv.org/abs/2602.04103 (`arXiv:2602.04103`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical data structures, bit-packing layouts, overflow/underflow
invariants, space-overhead bounds, and algorithmic correctness results of R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`), proved unconditionally
under standard Lean axioms inside `namespace Papers.arxiv_2602_04103`.

Empirical CPU/RAM throughput benchmarks and hardware latency plots (§5, Appendix C.1–C.2, and
Appendix D.1) are experimental measurements rather than mathematical claims and are outside the
scope of formal proof. Every mathematical definition, bit-width guarantee, query equation,
bit-parallel implementation snippet (Appendix A Listing 1), paired-superblock construction
(Appendix B), and count-only FM-index backward-search algorithm (Appendix C) in the compiled
source (`main.tex`) is formalized with concrete non-degenerate
witnesses.

## Module Structure & Source Correspondence

| Module | Source section (`main.tex`) | Main definitions & theorems |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2602_04103/Defs.lean) | §1 (`170–183`), §3 (`490–495`), §4 (`641–656`) | `textRank`, `seqRank`, `binRank`, `binRank_full_eq_weight`, `binRank_eq_fourRussians_rank1`, `quad_transposed_match`, `bvOfBits`, `bvPopcount`, `twoLevel_mid_reconstruct`, `twoLevelBlockDelta_le`, `twoLevel_suffix_le_blockDelta`, `twoLevel_query_eq_seqRank` |
| [BiRank.lean](Papers/arxiv_2602_04103/BiRank.lean) | §3 (`490–589`), §3.1 (`591–613`) | `BiRankBlock`, `biRankMask`, `BiRank16`, `biRank_superOffset_lt_two_pow_32`, `biRank_blockDelta_lt_two_pow_16`, `biRank_eq_one`, `biRank_suffix_le_blockDelta`, `BiRank16.query_eq_binRank`, `biRank16_totalOverhead`, `biRank16_l3_capacity_exact`, `biRank_variants_overheads`, `biRank_twoAnchor_quarter_correct`, `biRank16_nonvacuity_witness` |
| [QuadRank.lean](Papers/arxiv_2602_04103/QuadRank.lean) | §4 (`614–676`), §4.1 (`677–705`), App. A (`887–918`) | `QuadRankBlock`, `QuadRankBlock.getU16_deltaU16Index_build`, `quadRankBlock_match_bit`, `quadRankMask`, `QuadRank16`, `quadRank_superOffset_lt_two_pow_32`, `quadRank_blockDelta_lt_two_pow_16`, `QuadRank16.rank1_eq_textRank`, `nibblePopcountLUT_eq_bvPopcount`, `mulaPopcount64_eq_bvPopcount`, `simdSignMul_eq_branch`, `QuadRank16.rank4_eq_textRank`, `quadRank16_totalOverhead`, `quadRank16_l3_capacity_exact`, `quadRank_variants_overheads`, `quadRank16_nonvacuity_witness` |
| [PairedSuperblocks.lean](Papers/arxiv_2602_04103/PairedSuperblocks.lean) | App. B (`920–953`) | Literal Appendix B counterexamples (`pairedQueryLiteral_threshold_counterexample`, `pairedQueryLiteral_lowerHalf_offset_counterexample`, `pairedDelta_upperHalf_exceeds_halfSuper_counterexample`, `pairedDelta_lowerHalf_exceeds_halfSuper_counterexample`, `pairedSuperCount_floor_insufficient`), repaired `PairedBiRank16`, `pairedDeltaRepaired_lt_two_pow_16`, `PairedBiRank16.query_eq_binRank`, `pairedBiRank16_superOverhead_halved`, `pairedBiRank16_nonvacuity_witness` |
| [QuadFm.lean](Papers/arxiv_2602_04103/QuadFm.lean) | App. C (`1025–1047`) | `cumCount`, `fmStep`, `fmSearch`, `fmSearch_interval_spec`, `sentinelWord`, `bwtDNA`, `QuadFm`, `QuadFm.lfStep`, `QuadRank16.rank1_eq_rankTable`, `QuadFm.lfStep_eq_lfMap`, `QuadFm.search_append`, `QuadFm.search_eq_fmSearch`, `QuadFm.search_count_eq_bwtMatrix_filter`, `QuadFm.search_count_eq_occurrences`, `swapPop`, `swapPop_perm_eraseIdx`, `quadFm_nonvacuity_witness` |

## Upstream Declarations Reused

- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`)
- `CslibFrontier.Foundations.Data.BitString.{Basic,Weight}` (`Cslib.BitString.equivFin`, `Cslib.BitString.weight`)
- `CslibFrontier.DataStructure.Dictionary.KickTree.Metadata` (`FourRussians.popcount`, `FourRussians.rank1`)
- `CslibFrontier.Algorithms.Lean.BurrowsWheeler.{Basic,Decode}` (`bwtMatrix`, `bwtLast`, `bwtFirst`, `bwtIndex`, `lfMap`, `rankTable`)

## Formalization Notes

During formalization of the compiled source (`arXiv:2602.04103`, `main.tex`),
several minor statement discrepancies were identified and resolved with concrete compiling
witnesses under standard Lean axioms:

1. **Appendix B block-index vs. bit-offset branch threshold (`main.tex:931–934`)**:
   In the definition of $b'_j$ for paired superblocks, the compiled equation writes
   $j \ge 256 \cdot i_j + S'/2$ vs. $j < 256 \cdot i_j + S'/2$, comparing block index
   $j \in [256 i_j, 256 i_j + 255]$ against bit offset $S'/2 = 63{,}488$ instead of block
   midpoint $128$. Because $j < 256 i_j + 256 < 256 i_j + 63{,}488$, the lower-half branch
   triggers even for upper-half blocks, causing upper-half queries to overshoot by
   $S'/2 - 240 = 63{,}248$ (`Papers.arxiv_2602_04103.pairedQueryLiteral_threshold_counterexample`).
   The repaired construction uses $256 \cdot i_j + 128 \le j$.

2. **Appendix B lower-half bias mismatch (`main.tex:928, 933, 946`)**:
   Even with the corrected block-midpoint threshold $256 \cdot i_j + 128 \le j$, the delta
   definition adds $S'/2 - 240 = 63{,}248$ (`main.tex:933`; the preceding prose at `main.tex:928`
   says $S'$), whereas the query formula subtracts $S'/2 = 63{,}488$ (`main.tex:946`), leaving
   every lower-half query off by $-240$
   (`Papers.arxiv_2602_04103.pairedQueryLiteral_lowerHalf_offset_counterexample`). The repaired
   construction `PairedBiRank16` works for any matching lower-half bias
   `bias ∈ [S'/2 - 240, S'/2]` (encompassing both `63248` and `63488`), proving exactness
   (`Papers.arxiv_2602_04103.PairedBiRank16.query_eq_binRank`) and 16-bit no-overflow
   (`Papers.arxiv_2602_04103.pairedDeltaRepaired_lt_two_pow_16`) throughout.

3. **Appendix B upper bound `< S'/2` on `b'_j` (`main.tex:936, 940`)**:
   The prose states that $b'_j < S'/2 = 63{,}488$ in both halves, omitting the shifted L1
   remainder $r_i = \mathsf{rank}(i S' + S'/2) \bmod 2^{11} \in [0, 2047]$. Concrete binary
   texts achieve $b'_{255} = 65{,}279 \ge 63{,}488$ in the upper half
   (`Papers.arxiv_2602_04103.pairedDelta_upperHalf_exceeds_halfSuper_counterexample`) and
   $b'_{127} = 65{,}295 \ge 63{,}488$ in the lower half
   (`Papers.arxiv_2602_04103.pairedDelta_lowerHalf_exceeds_halfSuper_counterexample`). Both
   remain strictly below $2^{16} = 65{,}536$, so 16-bit storage still holds without overflow.

4. **Array sizing at $q = n$ and Appendix B superblock count (`main.tex:514–515, 926`)**:
   Appendix B writes $\lfloor n / S' \rfloor$ superblock offsets (`main.tex:926`), which allocates
   zero entries whenever $0 < n < S'$ (`Papers.arxiv_2602_04103.pairedSuperCount_floor_insufficient`).
   Similarly, to support the endpoint query $q = n$ (`0 ≤ q ≤ n`, `main.tex:174, 493`) even when
   $B \mid n$ or $S \mid n$, `BiRank16`, `QuadRank16`, and `PairedBiRank16` allocate
   $\lfloor n / B \rfloor + 1$ blocks and $\lfloor n / S \rfloor + 1$ superblocks (zero-padded
   beyond $n$).

5. **Exact L3 cache capacities and Equation (1) index typo (`main.tex:546–547, 569–570, 635`)**:
   - In `main.tex:546–547`, a 16 MiB L3 cache holds $4 \cdot 2^{20}$ 32-bit `BiRank16` superblock
     offsets covering **exact 31 GiB** ($31 \cdot 2^{30} = 33{,}285{,}996{,}544$ bytes, exceeding
     33 GB in decimal gigabytes and slightly below 32 GiB; proved in
     `Papers.arxiv_2602_04103.biRank16_l3_capacity_exact`).
   - In `main.tex:635`, a 16 MiB L3 cache holds $2^{20}$ 16-byte `QuadRank16` superblock entries
     covering **exact 14 GiB** ($14 \cdot 2^{30}$ bytes $= 60{,}129{,}542{,}144$ bp; proved in
     `Papers.arxiv_2602_04103.quadRank16_l3_capacity_exact`).
   - In Equation (1) (`main.tex:569–570`, repeated at `main.tex:950–951`), the summand is written
     $t_i$ inside $\sum_{k \in \dots} t_i$, an evident summation-index typo for $t_k$.
