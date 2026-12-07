# Formalization of `arXiv:2605.25528`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the succinct bit-vector data structures, query algorithms, combinatorial RRR
coding bijection, space-overhead identities, and probabilistic/information-theoretic models from
Ishant Garg, *"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple
Silicon ARM64 Cores"* (`arXiv:2605.25528`).

## Source & Attribution

- **Title**: *Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores*
- **Author(s)**: Ishant Garg
- **Copyright**: Copyright © 2026 Ishant Garg
- **Source**: https://arxiv.org/abs/2605.25528 (`arXiv:2605.25528v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all algorithmic constructions, correctness invariants, combinatorial
bijections, space-overhead equations (Equations (1)–(10)), and probabilistic/entropy models in
Sections 1, 3, and 5.2–5.3 of `arXiv:2605.25528` inside `namespace Papers.arxiv_2605_25528`,
reusing canonical upstream carriers from `Cslib` (`Cslib.BitString`), `CslibFrontier`
(`Cslib.BitString.{weight, positions, equivFin, bernoulliAverage}`,
`Cslib.DataStructure.Dictionary.KickTree.FourRussians.{popcount, rank1, rank0, select1, select0}`),
and `Mathlib` (`ProbabilityTheory.binomial`, `Real.binEntropy`, `Nat.clog`).

The paper's empirical microbenchmark measurements on Apple Silicon M-series hardware (nanosecond
latencies, hardware L1/L2 cache behavior, and Clang code generation in Sections 4.1–4.2, 5.1, 5.4,
Figure 1, and Tables 1, 2, 4–6) are experimental observations outside the scope of formal proof.
By contrast, the finite fuzzing and exhaustive 15-bit table checks of Section 4.3 are strengthened
here to universal correctness proofs over all lengths `N : ℕ`, all bit vectors `B : BitString N`,
and all `2^15 = 32768` RRR blocks.

## Modules & Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_25528.*`) | Module |
| :--- | :--- | :--- |
| §1 (L48–52): `rank₁(B, i)`, `select₁(B, j)` | `rank1`, `select1`, `rank1_eq_fourRussians`, `select1_eq_fourRussians`, `select1_eq_some_iff_least` | `Basic.lean` |
| §3.4 Eq. (7) (L142): `rank₀(B, i) = (i + 1) - rank₁(B, i)` | `rank0`, `rank0_eq_sub_rank1`, `select0`, `select0_eq_some_iff_least` | `Basic.lean` |
| §5.3 (L333, L339): Binary search & `⌈log₂ 107⌉ = 7` | `lowerBound`, `lowerBound_spec`, `lowerBoundSteps_le_clog`, `lowerBoundSteps_107_le_seven` | `Basic.lean` |
| §3.1 Eq. (1) (L73–79): `BlockBitVec` (`S=2048, B=512`, `6.25%`) | `BlockBitVec`, `blockBitVec_overhead`, `BlockBitVec.blockRelRank_fits_uint16`, `blockBitVec_fullWords_le_seven`, `BlockBitVec.queryRank1_build`, `BlockBitVec.querySelect1_build`, `BlockBitVec.select_steps_le_clog` | `TwoLevelBitVec.lean` |
| §3.2 Eq. (2) (L81–94): `FastBitVec` (`S=4096, B=256`, `7.8125%`) | `FastBitVec`, `fastBitVec_overhead`, `FastBitVec.blockRelRank_fits_uint16`, `fastBitVec_fullWords_le_three`, `FastBitVec.queryRank1_build` | `TwoLevelBitVec.lean` |
| §3.2 Eq. (3) (L95–99): `R=256` sampler & `j >>> 8` | `shiftRight_eight_eq_div_256`, `SelectSampler.buildOnes_window`, `FastBitVec.select1_window`, `FastBitVec.querySelect1_build`, `FastBitVec.querySelect0_build` | `TwoLevelBitVec.lean` |
| §3.3.1 Eq. (4) (L104–127): Class/offset bijection & `W(c)` | `rrrClass`, `lexRank`, `lexUnrank`, `lexRank_strictMono_lex`, `rrrBlockEquiv`, `rrrOffsetWidth_eq_ceil_logb`, `rrrOffsetWidth15_boundaries_and_peaks`, `rrrOffsetWidth15_eq_zero_iff`, `rrrOffsetWidth15_le_13`, `rrrOffsetWidth15_table` | `RRRBlockCoding.lean` |
| §3.3.2 & §4.3 (L128–135, L168): Lookup tables (`2^15`) | `classTable`, `offsetTable`, `decodeTable`, `decodeTable_classTable_offsetTable`, `lookup_table_entry_bounds` | `RRRBlockCoding.lean` |
| §3.3.1 & §5.2 (L124, L243): Boundary `c ∈ {0, 15}` bypass | `rank1_of_class_zero`, `rank1_of_class_full` | `RRRBlockCoding.lean` |
| §3.4 Eq. (8) (L148): `zeros_in_block = 15 - c` | `rrrZerosInBlock_eq_sub_class` | `RRRBlockCoding.lean` |
| §3.3.2 & §5.2 (L136, L247): Packed bitstream & `0.8` bpe index | `RRRBitVec`, `rrrStructuralOverhead_eq`, `rrrStructuralOverhead_oneMillion`, `RRRBitVec.offsetStream_length_build`, `RRRBitVec.decodeBlock_build` | `RRRBitVec.lean` |
| §3.3–3.4 & §5.3 Eq. (9) (L142–150, L298, L345): `RRRBitVec` queries | `RRRSuperblockSampler.buildOnes_window`, `RRRBitVec.select1_superblock_window`, `RRRBitVec.queryRank1_build`, `RRRBitVec.queryRank0_build`, `RRRBitVec.querySelect1_build`, `RRRBitVec.querySelect0_build` | `RRRBitVec.lean` |
| §3.3.1 Eq. (5) (L118): Binomial class distribution | `classProb`, `bernoulliAverage_weight_eq`, `classProb_eq_binomial_measure`, `sum_classProb_eq_one` | `EntropyModel.lean` |
| §3.3.1 Eq. (6) & §5.2 (L122–125, Table 3): `E[W](p)` bell-curve | `expectedOffsetWidth`, `bernoulliAverage_rrrOffsetWidth`, `expectedOffsetWidth_one_sub`, `expectedOffsetWidth_strictMonoOn`, `expectedOffsetWidth_strictAntiOn`, `expectedOffsetWidth_le_half`, `expectedOffsetWidth_lt_half_of_ne`, `expectedOffsetWidth_half`, `expectedOffsetWidth_half_bounds`, `expectedOffsetWidth_one_percent_bounds`, `expectedOffsetBpe_ten_percent_bounds` | `EntropyModel.lean` |
| §1 & §3.3.1 (L58, L124): Zeroth-order entropy `H₂(p)` bound | `binaryEntropyBits`, `expectedLogChoose_le_binEntropy`, `expectedOffsetWidth_le_binEntropy_add`, `expectedOffsetBpe_le_binEntropy_add` | `EntropyModel.lean` |
| §5.3 Eq. (10) & Table 3 (L247–266, L309–341): Select window & total footprint | `expectedCandidateSuperblocks_rrr`, `expectedCandidateSuperblocks_strictAntiOn`, `expectedCandidateSuperblocks_sparse_and_dense`, `expected_superblock_ones`, `candidateSuperblocks_deterministic_bound`, `selectSampleBpe_table3`, `rrr_sub_bit_footprint_extreme_densities` | `EntropyModel.lean` |
| §4.3 (L165–173): Cross-structure equivalence & boundary sizes | `all_structures_rank1_agree`, `all_structures_rank0_agree`, `all_structures_select1_agree`, `all_structures_select0_agree`, `rank_overhead_ordering`, `boundary_witness_4097`, `rrr_nontrivial_block_witness` | `Verification.lean` |

## Formalization Notes

- **Indexing conventions**: Following §1 (`main.tex:50-51`) and Equation (7) (`main.tex:142`),
  `rank1 B i` and `rank0 B i` count bits in the 0-indexed inclusive prefix `B[0 .. i]` of length
  `i + 1`, while `select1 B j` and `select0 B j` use 0-indexed rank `j` and return `Option (Fin N)`
  (`none` when fewer than `j + 1` matching bits exist).
- **Select sampling rate (`main.tex:247` vs. Equations (3), (9), and (10))**: Equations (3), (9),
  and (10) (`main.tex:95-99, 298-309`) consistently specify power-of-two select sampling rate
  `R = 256` (`j >>> 8`), and Table 3's select-sample space column (`0.0013, 0.0125, 0.0625,
  0.1125, 0.1237` bpe across densities `1%, 10%, 50%, 90%, 99%`) matches `32 * d / 256 = d / 8`
  (`selectSampleBpe_table3`). A passing parenthetical phrase at `main.tex:247` writes "every 240th
  set bit" (matching the superblock size `240` rather than `R = 256`); the formalization follows
  the `R = 256` specification of Equations (3), (9), and (10).
- **Peak offset bit-width classes (`main.tex:126`)**: The binomial coefficient `C(15, c)` attains
  its unique maximum `6435` at `c = 7` and `c = 8` (`choose_15_eq_max_iff`), giving
  `W(7) = W(8) = 13`. Because `2^12 = 4096 < 5005 = C(15, 6) = C(15, 9) ≤ 8192 = 2^13`, ceiling
  rounding also yields `W(6) = W(9) = 13`, as recorded in `rrrOffsetWidth15_table`.
