# Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key Search in the Cloud

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical, cryptographic, algorithmic, combinatorial,
probabilistic, and statistical results in Curi Martínez and Ramele (`arXiv:2607.23443`), verified
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key Search in the Cloud*
- **Author(s)**: Gonzalo Sharif Curi Martínez, Rodrigo Ramele
- **Copyright**: Copyright © 2026 Gonzalo Sharif Curi Martínez, Rodrigo Ramele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23443 (`arXiv:2607.23443v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live inside `namespace Papers.arxiv_2607_23443` and are re-exported by
[`Papers/arxiv_2607_23443.lean`](Papers/arxiv_2607_23443/).

### 1. [`DES.lean`](Papers/arxiv_2607_23443/DES.lean) — FIPS PUB 46 DES Specification, Invertibility & Parity-Bit Invariance

Covers Section 2.1 (`main.tex:109-115`), Section 3.2 KPA verification (`main.tex:234-236`),
Section 3.4 test vector (`main.tex:315-317`), and Section 4.3 (`main.tex:464-472`).

- **Full FIPS PUB 46 specification**: `ip`, `ipInv`, `expandE`, `permP`, `pc1`, `pc2`, all 8
  official S-boxes (`sboxLookup`, `sboxLayer`), `desRoundFn`, `keySchedule`, `desEncrypt`, and
  `desDecrypt`.
- **Feistel invertibility via `CslibFrontier`**: bridges the 16-round DES Feistel network directly
  to `Cslib.Crypto.LubyRackoff.feistelNetwork` and `Cslib.BitString.equivBitVec`, proving
  `desCipher_symm_apply` (decryption equals encryption with reversed subkeys via
  `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`),
  `desDecrypt_desEncrypt`, `desEncrypt_desDecrypt`, and `desCipher_kpa_iff`.
- **Parity-bit invariance & canonical keyspace**: `parityEquiv : BitVec 64 ≃ BitVec 56 × BitVec 8`,
  `pc1_parity_invariant`, `desEncrypt_parity_invariant`, `desDecrypt_parity_invariant`,
  `desEncrypt_canonicalKey_stripParity`, `card_effectiveKeys` (`2^56`), and `card_parityEquivClass`
  (`2^8 = 256` equivalent 64-bit keys per effective key).
- **Official FIPS-46 test vector**: `fips46_test_vector_encrypt` and `fips46_test_vector_decrypt`
  verify in the Lean kernel that key `0x133457799BBCDFF1` encrypts `0x0123456789ABCDEF` to
  `0x85E813540F0AB405`.

### 2. [`Optimizations.lean`](Papers/arxiv_2607_23443/Optimizations.lean) — Algebraic Correctness of DES Optimizations

Covers Section 3.3 (`main.tex:255-286`).

- **SP-tables (`main.tex:261-265`)**: `permP_xor` (`P(A ⊕ B) = P(A) ⊕ P(B)`), `spTable_disjoint`,
  `spTable_byteSize` (`8 * 64 * 4 = 2048` bytes), `spRoundOr_eq_desRoundFn`, and
  `spRoundXor_eq_desRoundFn`.
- **Byte-indexed LUTs (`main.tex:267-270`)**: general decomposition theorems
  `evalByteLutOr_eq_bitSelect` and `evalByteLutXor_eq_bitSelect` for any `π : Fin m → Fin (8 * B)`,
  instantiated to `ipByteLut_eq_ip`, `ipInvByteLut_eq_ipInv`, `pc1ByteLut_eq_pc1`, and
  `pc2ByteLut_eq_pc2`, plus exact L2 cache footprint `byteLut_total_bytes` (`62 * 1024` bytes).
- **Direct bit-shift expansion `E` fused with SP-tables (`main.tex:272-274`)**:
  `directExpandSlice_eq_extract6_expandE`, `fusedRoundFn_eq_desRoundFn`, and end-to-end equivalence
  theorems `desEncryptFast_eq_desEncrypt` and `desDecryptFast_eq_desDecrypt`.

### 3. [`KeyspaceAndScoring.lean`](Papers/arxiv_2607_23443/KeyspaceAndScoring.lean) — Partitioning, Trials, Scoring & Early Rejection

Covers Sections 3.1, 3.2, 3.3 (early rejection), 3.4, Table 1, and 4.3
(`main.tex:140-145, 232-254, 276-280, 294-305, 342-358, 469-470`).

- **Keyspace partitioning**: `workerRange_pairwiseDisjoint`, `workerRange_biUnion_eq_range`,
  `existsUnique_worker_of_lt`, `workerRange_card_lt`, `workerRange_card_last`, `awsWorkerChunk_eq`
  (`⌊2^56 / 37⌋ = 1947502541565619`), and `exhaustiveSearch_complete`.
- **All 15 Table 1 recovered canonical keys**: `trial1_canonicalKey` (`10^6 ↦ 0x00000000007a0880`)
  and `all_15_trial_canonicalKeys` verify every trial's canonical 64-bit key bit-for-bit.
- **COA log-frequency scoring (Eq. (1))**: `coaScore_bounds_of_printable`,
  `coaScore_gt_threshold_of_spanish`, `coaScore_lt_threshold_of_random`,
  `coaScore_singleBlock_nonPrintable_lt_threshold`, and non-vacuity witness
  `coaScore_separation_nonvacuity`.
- **Early-rejection probability**: `card_printableAscii` (`95`), `prob_uniformBlock_printable`
  (exact `(95 / 256)^8` via `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`),
  `prob_uniformBlock_printable_bounds` (`0.0359% < p < 0.0360%`),
  `prob_uniformBlock_rejected_bounds` (`99.964% < 1 - p < 99.965%`), and
  `expectedBlocksEvaluated_bounds` (`1 ≤ E[blocks] < 1.0004` for all `N ≥ 1`).

### 4. [`CostAndScaling.lean`](Papers/arxiv_2607_23443/CostAndScaling.lean) — Empirical Statistics, OLS & Cloud Scaling

Covers Section 4 (`main.tex:323-462`, Table 1, Eq. (2), Figures 2 and 3).

- **General OLS linear regression**: `sumSqResiduals_decomp`, `ols_minimizes_sumSqResiduals`,
  `sumSqResiduals_ols_eq`, and `olsRSquared_mem_Icc` (`0 ≤ R² ≤ 1`).
- **Group A & Group B statistics**: `groupA_mean_time` (`116.8 s`), `groupA_sd_time_bounds`
  (`20.1 < s < 20.15`), `groupA_mean_reportedCost` (`$0.408`), `groupA_exactCost_stats_bounds`,
  `groupB_ols_throughput_bounds` (`2.909M < r < 2.910M` keys/s), and `groupB_ols_rSquared_bounds`
  (`0.99938 < R² < 0.99939`).
- **Elastic cloud cost-time scaling**: `worstCaseCost_indep_of_fleetSize` (Eq. (2)),
  `expectedCost_indep_of_fleetSize`, `doubling_fleet_halves_time`,
  `instancesForTargetTime_hyperbolic` (Figure 3), `sequentialLaunch_cost_upperBound`,
  `fullExhaustion_time_bounds`, `fullExhaustion_cost_bounds` (`≈ $2.3M` worst case / `≈ $1.2M`
  expected case), `oneDay_fleetSize_bounds` (`≈ 1.43 × 10^5` instances), and
  `costAndScaling_nonvacuity`.

## Upstream Libraries Reused

- `CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff` (`feistelNetwork`, `feistelRoundEquiv`,
  `prodComm_trans_feistelNetwork_reverse_trans_prodComm`)
- `CslibFrontier.Foundations.Data.BitString.Basic` and
  `CslibFrontier.Foundations.Data.BitString.BitVec` (`Cslib.BitString.equivBitVec`,
  `Cslib.BitString.card`, `Cslib.BitString.add_self`)
- `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype`,
  `toOuterMeasure_uniformOfFintype_toReal`)
- `Mathlib` (`Fintype`, `FinEnum`, `Finset`, `Real.sqrt`, geometric sums, and arithmetic tactics)
