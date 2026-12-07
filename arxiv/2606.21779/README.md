# FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical specification and structural theorems of
Victor Duarte Melo, *FrogBard-512: Design and Experimental Evaluation of a Four-Voice
Permutation-Based Hash Function* (`arXiv:2606.21779`). All formal proofs are verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function*
- **Author(s)**: Victor Duarte Melo
- **Copyright**: Copyright © 2026 Victor Duarte Melo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21779 (`arXiv:2606.21779v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic and cryptographic properties,
exact permutation inversions, hashing modes, streaming/SIMD equivalences, tree-mode domain
separation and encoding injectivity, and idealized sponge/avalanche formulas from
`arXiv:2606.21779` (`main.tex`):

- **Included**:
  - 64-bit word modular ring structure (`Word ≃+* ZMod (2^64)`), 2048-bit four-voice state,
    1024-bit rate/capacity decomposition, little-endian encodings, `Mix64`, `SplitMix64`
    bijectivity, `"FROGBARD"` seed `σ₀`, and round-constant involution (`§§2–3`).
  - General affine-equivalence invariance of bijectivity, differential uniformity, Walsh
    spectrum / nonlinearity (bridged to `Cslib.BitString.fourierCoeff`), and algebraic degree
    over `𝔽₂` (bridged to `Cslib.BitString.totalDegree`), together with Nyberg's theorem
    (`δ(inv) = 4` in `𝔽_{2^{2m}}`) (`§3.3`).
  - Explicit AES finite field `GF256 ≃+* 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)`, exact differential
    uniformity `4`, algebraic degree `7`, and nonlinearity `112` (via Kloosterman sums and
    Frobenius orbits) of finite-field inversion, `S_AES`, and all four Table 2 CroackBoxes
    `S_0, …, S_3`, plus exhaustive verification of zero fixed points and zero opposite fixed
    points (`§3.3`, Table 2).
  - All five round layers (`K_r`, `S_r`, ARX quarter-round and within-voice mixer `M_r`,
    cross-voice braid `B_r`, and Appendix A Table 8 lane permutations `Π_r` with affine closed
    forms), exact two-sided inverses and bijectivities of every round, every reduced-round
    prefix `P_k` (`k ≤ 16`), and the full 16-round permutation `P` on `State` and `{0, 1}^{2048}`
    (`§4`, `§8.4`, Appendix A).
  - Sequential hashing mode (`0x0b` / `0x80` padding injectivity, rate-only absorption, ASCII
    final domain words `"In Frog "` and `"we Trust"`, 64-byte digest length), exact absorption
    conjugacy with `Cslib.Crypto.Sponge.absorb` and collision bad-event transfer, arbitrary
    chunk-segmentation streaming equivalence, 4-way SIMD independent-message lane equivalence,
    domain-separated binary tree mode (160-byte parent / 112-byte root encodings, pairwise domain
    separation, encoding injectivity, and 4-way batched determinism), generic ideal sponge
    target exponents (`256` / `512`), and ideal 512-bit uniform binomial avalanche mean (`256`),
    variance (`128`), and standard deviation (`√128 ∈ (11.313708, 11.313709)`) (`§§5–7, 9`,
    Appendix D).
- **Parameterized / outside formal scope**:
  - As noted in `main.tex:239`, the exact versioned IV/RC generator script is external to the
    manuscript; accordingly, the permutation and hashing modes are parameterized over arbitrary
    `(iv : State, rc : RoundConstants, sboxSchedule : Fin 16 → Fin 4 → Fin 4)` inside
    `FrogBardConfig` (with explicit non-degenerate witness `sampleConfig` and
    `sampleConfig_nontrivial`), so every structural theorem holds uniformly across all valid
    instantiations. Fixed hex conformance vectors in Appendix B depend on that external
    generated header and are therefore not reproduced as concrete byte literals.
  - Empirical software-engineering and statistical campaign measurements in Sections 8–9 and
    Appendix C (compiler builds, Valgrind/sanitizer logs, AFL++/libFuzzer, PractRand,
    Dieharder, and sampled reduced-round scan tables) are experimental observations rather than
    mathematical theorems.

## Module Overview

| Module | Source sections | Main declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2606_21779.Defs` | §§2.1–2.2, 3.1–3.2, 3.4 | `Word`, `State`, `wordEquivZMod`, `stateEquivRateCapacity`, `stateEquivBits`, `le64Equiv`, `voiceEquivDigest`, `block128EquivRate`, `publicPhrases`, `mix64`, `splitMix64StateEquiv`, `splitMix64MixEquiv`, `toBe64List_sigma0`, `roundConstTransform_involutive`, `card_roundConst_indices` |
| `Papers.arxiv_2606_21779.AffineEquiv` | §3.3 (`main.tex:208`) | `Vec2`, `diffUniformity`, `walshTransform`, `nonlinearity`, `algDegree`, `bijective_affineEquiv_iff`, `diffUniformity_affineEquiv`, `walshTransform_eq_fourierCoeff`, `nonlinearity_affineEquiv`, `algDegree_affineEquiv`, `algDegree_le_pred_of_bijective`, `diffUniformity_invMap_le_four`, `diffUniformity_invMap_eq_four` |
| `Papers.arxiv_2606_21779.AESField` | §3.3 (`main.tex:201-208`) | `Bits8`, `GF256`, `gf256RingEquivQuotient`, `vec2EquivGF256`, `aesInvVec`, `aesInvVec_diffUniformity`, `aesInvVec_algDegree`, `aesInvVec_maxWalshAbs`, `aesInvVec_nonlinearity` |
| `Papers.arxiv_2606_21779.CroackBox` | §3.3, Table 2 (`main.tex:200-226`) | `aesSBox`, `aesSBoxInv`, `aesSBox8_fips197_checks`, `croackPin`, `croackPout`, `croackA`, `croackB`, `croackBox`, `croackBoxInv`, `croackBox_bijective`, `croackBox_diffUniformity`, `croackBox_nonlinearity`, `croackBox_algDegree`, `croackBox_no_fixed_point`, `croackBox_no_opposite_fixed_point` |
| `Papers.arxiv_2606_21779.Permutation` | §4, §8.4, App. A (`main.tex:244-308, 454, 651-671`) | `addRoundConst`, `subBytesLayer`, `quarterRound`, `mixVoice`, `mixLayer`, `braidLayer`, `lanePerm`, `lanePerm_eq_affine`, `round`, `permPrefix`, `perm`, `quarterRoundInv_quarterRound`, `permPrefixInv_permPrefix`, `perm_bijective`, `permBitsEquiv` |
| `Papers.arxiv_2606_21779.Modes` | §§5–7, 9.3, App. D (`main.tex:310-382, 404-413, 480, 738-766`) | `FrogBardConfig`, `sampleConfig_nontrivial`, `padMessage_injective`, `xorRate_capacity_eq`, `toBe64List_finalDomainWord0`, `toBe64List_finalDomainWord1`, `frogBard512`, `injectLength_hiLo_eq_loHi_iff`, `finalizeState_hiLo_ne_loHi_of_pos_lt`, `absorb_shiftedSpongePerm_eq`, `frogBard512_capacityCollision_or_zeroCapacity`, `frogBard512_badEvent_of_absorbed_out_eq`, `streamFinalize_foldl_eq_frogBard512`, `frogBard512FourWay_lane_eq`, `treeMessage_domain_separated`, `leafMessage_injective`, `parentMessage_injective`, `rootMessage_injective`, `hashBatch4_eq_map`, `frogBard512_generic_sponge_targets`, `ideal_avalanche_mean_512`, `ideal_avalanche_variance_512`, `ideal_avalanche_std_bounds_512` |

## Upstream Libraries Used

- **Mathlib**: `ZMod`, `Polynomial`, `Ideal.Quotient`, `AffineEquiv`, `LinearEquiv`, `BitVec`,
  `Fintype`, `Finset`, `Real.sqrt`.
- **Cslib / CslibFrontier**:
  - `CslibFrontier.Foundations.Data.BitString.BitVec` (`BitString`, `BitString.equivBitVec`)
  - `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`BitString.fourierCoeff`, `BitString.signVal`, `BitString.chi`)
  - `CslibFrontier.Foundations.BooleanAnalysis.Degree` (`BitString.totalDegree`, `BitString.lowDegree`, `BitString.subsetMobius`)
  - `CslibFrontier.Crypto.Primitives.Hash.Sponge` (`Cslib.Crypto.Sponge.absorb`, `capacityCollision_or_zeroCapacity`, `badEvent_of_out_eq`)

## Formalization Notes

- **128-bit byte-length lane order (`main.tex:332` vs. `main.tex:755-756`, `arXiv:2606.21779`)**:
  Section 5.1 (`main.tex:332`) states that *"the 128-bit byte length $(L_{\mathrm{hi}}, L_{\mathrm{lo}})$ is injected into $v_{2,6}, v_{2,7}$"*, whereas the Compact Pseudocode in Appendix D (`main.tex:755-756`) specifies `V[2][6] XOR= total_length_low64` and `V[2][7] XOR= total_length_high64`.
  To formalize both specifications faithfully without silently favoring one over the other, `FrogBardConfig` carries an explicit `lengthOrder : LengthInjectionOrder` field (`.hiLo` for Section 5.1, `.loHi` for Appendix D), and all structural theorems hold for both conventions.
  In `Papers/arxiv_2606_21779/Modes.lean`, we prove unconditionally under standard Lean axioms:
  - `Papers.arxiv_2606_21779.injectLength_hiLo_eq_loHi_iff`: the two conventions yield the same post-injection state if and only if `lenLo totalLen = lenHi totalLen`.
  - `Papers.arxiv_2606_21779.injectLength_agree_empty`: they agree identically on the empty message (`L = 0`).
  - `Papers.arxiv_2606_21779.finalizeState_hiLo_ne_loHi_of_pos_lt` and `Papers.arxiv_2606_21779.finalizeState_hiLo_ne_loHi_abc`: for every message length `0 < L < 2⁶⁴` (in particular for `"abc"`, `L = 3`), the two conventions produce strictly distinct pre-truncation 2048-bit final states.
  - `Papers.arxiv_2606_21779.sampleConfig_nontrivial`: provides a concrete non-degenerate `FrogBardConfig` witness.
