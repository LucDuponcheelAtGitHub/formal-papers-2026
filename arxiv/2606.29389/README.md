# Formalization of *Exploring the Cryptographic Limits of Transformer Networks* (`arXiv:2606.29389`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Stefan Domunco, Andis Draguns, Philip Torr, Isaac Robinson,
and Christian Schroeder de Witt, *Exploring the Cryptographic Limits of Transformer Networks*
(`arXiv:2606.29389`). Every definition, cryptographic primitive, threshold-circuit construction,
exact and asymptotic depth/width scaling law, table verification (Tables 1–4), transformer mapping
(No-Attention and Tokens-as-Gates), end-to-end cryptographic transformer construction, and joint
non-vacuity witness is proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Exploring the Cryptographic Limits of Transformer Networks*
- **Author(s)**: Stefan Domunco, Andis Draguns, Philip Torr, Isaac Robinson, Christian Schroeder de Witt
- **Copyright**: Copyright © 2026 Stefan Domunco, Andis Draguns, Philip Torr, Isaac Robinson, Christian Schroeder de Witt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29389 (`arXiv:2606.29389v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2606_29389` and are re-exported from
`Papers/arxiv_2606_29389.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2606_29389/Defs.lean` | Transformer primitives (`softmaxRow`, `scaledDotProductAttention`, `silu`, `swiglu`, `swigluFFN`, `saturatedAttention`, temperature-limit convergence), `TC0`, integer-weighted `IntThresholdGate`, `ThresholdLayer`, `LayeredThresholdCircuit`, 2-layer XOR circuits (`xorCircuit`, `vecXorCircuit`), and semantic embedding `toCslibCircuit` into `Cslib.Circuits.Circuit`. |
| `Papers/arxiv_2606_29389/Keccak.lean` | Parameterized Keccak-`f[25 · 2^l]` (`θ, ρ, π, χ, ι`), `GF(2)[X]` polynomial verification of `rc[t]`, bit-for-bit FIPS 202 equivalence (`keccakF_six_24_eq_cslib`) with `Cslib.Crypto.Keccak.keccakP1600Rounds24`, `pad10*1`, and sponge absorb/squeeze equivalence (`ofFn_keccakSponge_eq_cslib`) with `Cslib.Crypto.Sponge`. |
| `Papers/arxiv_2606_29389/KeccakCircuit.lean` | Constructive strictly layered threshold circuits for `θ`, `χ`, `ι` (standard and zero-constant-omitted), Keccak rounds, single-block (Eqs. 3–4, Table 1), arbitrary-input (Eqs. 5–6, Table 2), and full arbitrary-output sponge (Eqs. 7–10), plus explicit discrepancy/counterexample witnesses for the squeeze-phase width and joint-asymptotic depth notes. |
| `Papers/arxiv_2606_29389/MerkleDamgard.lean` | Algorithm 1 (`mdIter`), semantic bridge (`ofFn_mdIter_eq_cslib`) to `Cslib.Crypto.merkleDamgardChain`, injective length-appended padding (`mdPad`), general and toy-Keccak Merkle–Damgård circuits (`mdCircuit`, `mdKeccakCompressionCircuit`, `mdKeccakCircuit`), Eqs. (11)–(14), and Table 3 verification (`md_table3_verified`). |
| `Papers/arxiv_2606_29389/MerkleTree.lean` | Section 2.5 interval recurrence (`merkleIntervalHash`), complete binary trees (`merkleTreeEval`), semantic bridge (`ofFn_merkleTreeEval_eq_cslib`) to `Cslib.Crypto.merkleRoot`, general and toy-Keccak Merkle Tree circuits (`merkleTreeCircuit`, `mtKeccakLeafCircuit`, `mtKeccakCircuit`), Eqs. (15)–(18), Table 4 verification (`mt_table4_verified`), and Section 6 MD–MT depth–width and `O(N_b · n_c)` total work comparison (`md_vs_mt_tradeoff`, `md_vs_mt_keccak_tradeoff`). |
| `Papers/arxiv_2606_29389/TransformerMapping.lean` | Section 5.1 No-Attention mapping (`NoAttentionTransformer`, `noAttentionOfCircuit`, Eqs. 19–20, Minsky–Papert witness `xor_two_not_single_threshold_gate`), Section 5.2 Tokens-as-Gates mapping (`CountLayeredCircuit`, `QMat`, `KMat`, `VMat`, Eqs. 21–24, Appendix E algebraic identities, masked vs. unmasked residual theorems), Appendix E NOT-gate extension (`CountNotLayeredCircuit`), and compilation of arbitrary `{-1, 0, 1}`-weight circuits (`exists_tokensAsGatesNot_of_unitSigned`). |
| `Papers/arxiv_2606_29389/EndToEnd.lean` | `IsUnitSigned` proofs for Keccak sponge, Merkle–Damgård, and Merkle Tree circuits; end-to-end No-Attention and Tokens-as-Gates transformer theorems for all three hash families; Section 6 transformer trade-off corollary; and five concrete non-degenerate joint non-vacuity witnesses. |

## Upstream Libraries Reused

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers
and verifies semantic equivalence with upstream cryptographic and circuit specifications:

- **Circuits & `TC0`**: `Cslib.Circuits.Circuit`, `Circuit.pi`, `Circuit.oneGate`,
  `Circuit.comp`, `Circuit.wiring` (`Cslib.Computability.Circuit.Basic`,
  `CslibFrontier.Computability.Circuit.Pi`, `CslibFrontier.Computability.Circuit.CompositionDepth`);
  `Cslib.Circuits.Boolean.TC0`, `Cslib.Circuits.Boolean.WeightedThreshold.signature`,
  `WeightedThreshold.interpretation`, `Cslib.threshold`, `Cslib.parity`,
  `Cslib.BitString.weight`, `Cslib.BitString.blocksEquiv`
  (`CslibFrontier.Computability.Circuit.Boolean.{TC0,Threshold,WeightedThreshold}`,
  `CslibFrontier.Foundations.Data.BitString.*`).
- **Keccak & Sponge**: `Cslib.Crypto.Keccak.keccakP1600Rounds24`, `theta`, `rho`, `pi`, `chi`,
  `iota`, `roundConstants`, `rotationOffset`, `stateBits`, `pad10star1`
  (`CslibFrontier.Crypto.Primitives.Hash.Keccak`); `Cslib.Crypto.Sponge.sponge`, `absorb`,
  `squeeze` (`CslibFrontier.Crypto.Primitives.Hash.Sponge`).
- **Merkle–Damgård & Merkle Trees**: `Cslib.Crypto.merkleDamgardChain`
  (`CslibFrontier.Crypto.Computational.MerkleDamgard`); `Cslib.Crypto.merkleRoot`,
  `merkleLevel`, `merkleParents` (`CslibFrontier.Crypto.Computational.MerkleTree`).

## Source-to-Lean Map

| Paper section / item (`main.tex`) | Key Lean declarations (`Papers.arxiv_2606_29389.*`) |
| :--- | :--- |
| §2.1 Attention & SwiGLU (L122–136) | `softmaxRow`, `softmaxRow_not_zero_one`, `scaledDotProductAttention`, `silu`, `swiglu`, `swigluFFN` |
| §2.2 Threshold gates & `TC0` (L138–149) | `TC0`, `IntThresholdGate`, `IntThresholdGate.eval_eq_weightedThreshold`, `IntThresholdGate.eval_eq_countThreshold_literals`, `LayeredThresholdCircuit.toCslibCircuit` |
| §2.4 Merkle–Damgård & Alg. 1 (L158–191) | `mdIter`, `ofFn_mdIter_eq_cslib`, `mdPad`, `dvd_length_mdPad`, `mdPad_injective` |
| §2.5 Merkle Tree recurrence (L193–217) | `merkleIntervalHash`, `merkleIntervalHash_self`, `merkleIntervalHash_of_lt`, `merkleIntervalHash_eq_merkleTreeEval`, `ofFn_merkleTreeEval_eq_cslib` |
| §2.6, App. A Keccak & Alg. 2–3 (L218–234, L623–710) | `keccakTheta`, `keccakRho`, `keccakPi`, `keccakChi`, `keccakIota`, `keccakRcBit_eq_poly_coeff_zero`, `keccakF`, `keccakF_six_24_eq_cslib`, `keccakPad10star1_spec`, `keccakAbsorb`, `keccakSqueeze`, `keccakSponge`, `ofFn_keccakSponge_eq_cslib` |
| §2.7 Saturated transformers (L235–248) | `argmaxSet`, `saturatedAttention`, `sum_saturatedAttention_eq_one`, `saturatedAttention_of_unique_max`, `tendsto_softmaxRow_saturatedAttention` |
| §4.1.2 Single-block Keccak, Eqs. (3)–(4), App. B, Table 1 (L279–303, L713–762) | `thetaCircuit`, `chiCircuit`, `iotaCircuit`, `iotaCircuitOpt`, `keccakRoundCircuit`, `keccakSingleBlockCircuit`, `depth_keccakSingleBlockCircuit`, `width_keccakSingleBlockCircuit`, `depth_keccakSingleBlockCircuitOpt`, `keccak_table1_verified` |
| §4.1.3 Arbitrary-input Keccak, Eqs. (5)–(6), Table 2 (L304–323, L764–786) | `keccakAbsorbCircuit`, `eval_keccakAbsorbCircuit`, `depth_keccakAbsorbCircuit`, `width_keccakAbsorbCircuit`, `keccak_table2_verified` |
| §4.1.4 Arbitrary-output sponge, Eqs. (7)–(10) (L324–363) | `keccakSpongeCircuit`, `eval_keccakSpongeCircuit`, `depth_keccakSpongeCircuit`, `width_keccakSpongeCircuit`, `keccakSpongeCircuit_width_bound`, `keccakSpongeCircuit_depth_bound_fixed_rounds`, `keccakSpongeCircuit_depth_bound_joint` |
| §4.2 MD scaling laws, Eqs. (11)–(14), App. C, Table 3 (L365–415, L804–861) | `mdCircuit`, `eval_mdCircuit`, `depth_mdCircuit`, `width_mdCircuit`, `mdCircuit_width_bound`, `mdCircuit_depth_bound`, `mdKeccakCompressionCircuit`, `mdKeccakCircuit`, `md_table3_verified` |
| §4.3 MT scaling laws, Eqs. (15)–(18), App. D, Table 4 (L417–466, L878–929) | `merkleTreeCircuit`, `eval_merkleTreeCircuit`, `depth_merkleTreeCircuit`, `width_merkleTreeCircuit`, `merkleTreeCircuit_width_bound`, `merkleTreeCircuit_depth_bound`, `mtKeccakLeafCircuit`, `mtKeccakCircuit`, `depth_mtKeccakCircuit`, `width_mtKeccakCircuit`, `mt_table4_verified` |
| §5.1 No-Attention mapping, Eqs. (19)–(20) (L475–488) | `NoAttentionTransformer`, `noAttentionOfCircuit`, `length_noAttentionOfCircuit`, `extractBits_noAttentionOfCircuit`, `layerByLayer_depth_lower_bound`, `xor_two_not_single_threshold_gate` |
| §5.2 & App. E Tokens-as-Gates, Eqs. (21)–(24) (L490–550, L949–997) | `CountLayeredCircuit`, `QMat`, `KMat`, `VMat`, `queryVec_tokenEmbed`, `keyVec_tokenEmbed_apply`, `valueVec_tokenEmbed_apply`, `attnScore_tokenEmbed`, `unnormHardAttn_tokenEmbed`, `tokensAttnOut_tokenEmbed_apply`, `tokensAsGates_correct`, `tokensAsGates_value_eq`, `CountNotLayeredCircuit`, `tokensAsGatesNot_correct`, `exists_tokensAsGatesNot_of_unitSigned` |
| §5–§6 End-to-end cryptographic transformers & MD–MT trade-off (L555–574) | `md_vs_mt_tradeoff`, `md_vs_mt_keccak_tradeoff`, `keccakSponge_noAttention_transformer`, `keccakSponge_tokensAsGates_transformer`, `mdKeccak_noAttention_transformer`, `mdKeccak_tokensAsGates_transformer`, `mtKeccak_noAttention_transformer`, `mtKeccak_tokensAsGates_transformer`, `md_vs_mt_transformer_tradeoff` |

## Formalization Notes

Four minor technical points arose when translating exact equations and architectural descriptions from `main.tex` (`arXiv:2606.29389`) into machine-checked proofs; in each case, the paper's overall architectural conclusion holds and is proved alongside a compiling witness under standard Lean axioms:

1. **Squeeze-phase exact width (`main.tex:333–337`, Section 4.1.4, Eq. 7, `arXiv:2606.29389`)**:
   During the `s`-th squeeze permutation (`s = ⌈(o - r) / r⌉ ≥ 1`), the `s * r` already-squeezed
   output bits are carried through the `θ` threshold layer of width `11 * 25w` (not only alongside
   the `25w`-bit state), yielding exact layered width
   `max (11 * 25w + p - r) (11 * 25w + r * s)` (`Papers.arxiv_2606_29389.width_keccakSpongeCircuit`)
   rather than Eq. (7)'s `max (11 * 25w + p - r) (25w + r * s)`. At the paper's own squeeze
   parameters (`l = 2, w = 4, r = 25, n_b = 1, n_rounds = 1, o = 64`), the exact layered width is
   `1150` versus `1100` (`Papers.arxiv_2606_29389.keccakSponge_eq7_width_discrepancy`).
   Nonetheless, the asymptotic width law in Eq. (9) holds unconditionally with explicit constant `2`
   (`Papers.arxiv_2606_29389.keccakSpongeCircuit_width_bound`).

2. **Joint asymptotic sponge depth (`main.tex:356–358`, Section 4.1.4, Eq. 10, `arXiv:2606.29389`)**:
   Eq. (8) gives exact depth `2 + n_b (2 + 6 n_rounds) + 6 ⌈(o - r) / r⌉ n_rounds`, whereas
   Eq. (10) writes `O(n_b · n_rounds + ⌈(o - r) / r⌉)` omitting the `n_rounds` factor on the
   squeeze term. This bound holds whenever `n_rounds` is fixed
   (`Papers.arxiv_2606_29389.keccakSpongeCircuit_depth_bound_fixed_rounds`), while no uniform
   constant bounds Eq. (8) by `C · (n_b · n_rounds + s)` when `n_rounds` and `s = ⌈(o - r) / r⌉`
   vary jointly (`Papers.arxiv_2606_29389.keccakSponge_eq10_joint_counterexample`). The sharp
   joint bound `O((n_b + ⌈(o - r) / r⌉) · n_rounds)` holds uniformly with explicit constant `10`
   (`Papers.arxiv_2606_29389.keccakSpongeCircuit_depth_bound_joint`).

3. **Skip connection on coordinate `T + 1` in Tokens-as-Gates (`main.tex:515–518` & Appendix E, `arXiv:2606.29389`)**:
   Section 5.2 specifies retrieving the one-hot encoding and threshold via the skip connection
   while setting entry `T + 1` to the predecessor sum (formalized as the masked residual
   `Papers.arxiv_2606_29389.tokensSkipConnect`, proved exact in
   `Papers.arxiv_2606_29389.tokensAsGates_correct` and
   `Papers.arxiv_2606_29389.tokensAsGatesNot_correct`). For monotone circuits with all
   positive-layer thresholds `≥ 1`, an unmasked additive residual `x + out` is also exact
   (`Papers.arxiv_2606_29389.tokensAsGates_unmaskedResidual_correct_of_monotone`), whereas when
   NOT gates or threshold-`0` constant gates are present, unmasked addition can carry stale `1`
   values and corrupt downstream layers
   (`Papers.arxiv_2606_29389.tokensAsGates_unmaskedResidual_counterexample`), confirming that
   the masked skip connection described in Section 5.2 is necessary in full generality.

4. **Discrete threshold-gate FFN abstraction (`main.tex:128–136`, `253–254`, `475–550`, Sections 2.1, 3, 5.1, 5.2, `arXiv:2606.29389`)**:
   While Section 2.1 introduces smooth SwiGLU feed-forward layers (`Papers.arxiv_2606_29389.swigluFFN`
   in `Papers/arxiv_2606_29389/Defs.lean`), Sections 3 and 5 analyze the compiled Reifier circuits
   via discrete threshold-gate MLPs. Accordingly, `Papers.arxiv_2606_29389.NoAttentionBlock`
   (Section 5.1) and `Papers.arxiv_2606_29389.tokensFFN` / `Papers.arxiv_2606_29389.tokensNotFFN`
   (Section 5.2) formalize an idealized discrete threshold-gate FFN abstraction rather than smooth
   `swigluFFN`.
