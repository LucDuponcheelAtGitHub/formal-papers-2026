# Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Duarte Melo, *"Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)"* (`arXiv:2602.17900`, DOI `10.5281/zenodo.18705686`).

Every formalizable specification, algebraic property, and ideal-permutation security theorem in `main.tex` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)*
- **Author(s)**: Victor Duarte Melo
- **Copyright**: Copyright © 2026 Victor Duarte Melo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17900 (`arXiv:2602.17900v1`); DOI: https://doi.org/10.5281/zenodo.18705686
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

All declarations live in `namespace Papers.arxiv_2602_17900` and build directly on canonical carriers and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Cryptographic primitives & AEAD interfaces (`Cslib` / `CslibFrontier`)**:
  - `Cslib.Crypto.NonceCipher` and `Cslib.Crypto.NonceCipher.Correct` (`Cslib.Crypto.Symmetric.NonceCipher`)
  - `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.FixedBytes.toList`, `Cslib.Crypto.FixedBytes.ofListExact`, and `Cslib.Crypto.Keccak.byteXof` for SHAKE256 round-constant derivation (`CslibFrontier.Crypto.Primitives.Hash.Keccak`)
  - `Cslib.Crypto.OracleSpec`, `Cslib.Crypto.OracleComp`, `Cslib.Crypto.OracleComp.IsCostBounded`, `Cslib.Crypto.ProbOracleComp`, `Cslib.Crypto.ProbOracleComp.coinLaw_bind_runWith_fixCoins`, and `Cslib.Crypto.Game` (`CslibFrontier.Crypto.Model.*`)
  - `Cslib.RandomPermutation.PermOracleSpec`, `Cslib.RandomPermutation.PermQuery`, `Cslib.RandomPermutation.evalPerm`, `Cslib.RandomPermutation.forgetfulAnswer`, and `Cslib.RandomPermutation.abs_sub_uniformPerm_forgetful_le` (`CslibFrontier.Crypto.RandomPermutation.*`)
- **Discrete probability (`CslibFrontier` & `Mathlib`)**:
  - `PMF.uniformOfFintype`, `Cslib.Probability.PMF.*` (`Bind`, `Event`, `Map`), and `Cslib.Probability.Product` (`uniformOfFintype_bind_map`, `uniformOfFintype_map_equiv`, `uniformOfFintype_prod_map_fst`, `uniformOfFintype_prod_map_snd`).

## Module Overview

- `Papers/arxiv_2602_17900.lean`: top-level public entrypoint re-exporting all 14 submodules.
- `Papers/arxiv_2602_17900/Defs.lean`: SymFrog-512 parameters (`r = 512`, `c = 512`, `t = 256`, 1024-bit state), exact cardinalities, little-endian word/byte serialization, `10*1` rate padding (`splitPadBlocks_injective`), SplitMix64 bijectivity (`splitMix64_bijective`), and both Section 5.4 (`outputTransform`) and Appendix A.2 (`appendixOutputTransform`) output transforms.
- `Papers/arxiv_2602_17900/Permutation.lean`: SHAKE256 round-constant derivation (`symfrogRoundConstant`), all five `P1024-v2` layers (`p1024v2`), bijectivity of layers 1/2/4/5, non-injectivity witnesses for parallel 4-word `Chi` and `P1024-v2`, and bijectivity of sequential 4-word `Chi`.
- `Papers/arxiv_2602_17900/AEAD.lean`: domain separation bytes, `initState`, duplex sponge encryption and decryption (`symfrogEncrypt`, `symfrogDecrypt`, `symfrogNonceCipher`), universal decryption correctness (`symfrogNonceCipher_correct`), file-size overhead (`encryptedFileSize_eq`), keyed header tag (`headerTag`), FrogHash-512 (`frogHash512`), prefix-free block-domain transcripts (`aeadTranscript`, `headerTranscript`), nonce-reuse XOR leakage (`nonceReuse_first_block_xor`), and the unbounded-length cycle-forgery witness (`cycle_forgery_tag_eq`).
- `Papers/arxiv_2602_17900/Birthday.lean`: Definition 1 (`HasCapacityCollision`), Lemma 1 in both i.i.d. and adapted sequential forms (`birthday_bound_iid`, `birthday_bound_sequential`, `symfrog_birthday_bound_sequential`), uniform decoupling of `outputTransform` and `tagFromRate`, and exact birthday-margin algebra.
- `Papers/arxiv_2602_17900/DeferredBounds.lean`: deferred-sampling call schedules (`ValidCallSchedule`) and exact capacity/state collision bounds (`prob_scheduleCollision_le_budget`).
- `Papers/arxiv_2602_17900/IdealModel.lean`: bidirectional ideal-permutation AEAD oracle (`IdealAEADSpec`, `realAEADOracle`, `idealAEADOracle`, `realGame`, `idealGame`), forgetful switching bounds (`abs_sub_realDet_realForgetful_le`, `abs_sub_idealDet_idealForgetful_le`), and bad-event coupling lemmas.
- `Papers/arxiv_2602_17900/LoggedCompile.lean`: compiled permutation-oracle execution with flat state trace (`compileRealLogged`, `HasRawCollision`, `sampleVals`).
- `Papers/arxiv_2602_17900/Transcript.lean`: shadow transcript oracle (`idealTranscriptOracle`, `idealTranscriptRun`) and structural schedule invariants (`TransStateInv`, `transStateInv_validCallSchedule`).
- `Papers/arxiv_2602_17900/StepCoupling.lean`: per-step deferred-sampling couplings (`step_internal_unobserved`, `step_internal_observed`, `step_internal_unobserved_transcript`, `step_symfrogEncrypt`).
- `Papers/arxiv_2602_17900/Coupling.lean`: full adversary-level real-to-ideal coupling (`coupling_compileRealLogged`, `shadowRun`, `shadowRun_good_le_realForgetful`, `shadowRun_bad_le_budget`).
- `Papers/arxiv_2602_17900/INDCPA.lean`: **Theorem 1** (`indCpa_realIdeal_bound`, `indCpa_lr_guessing_bound`, `indCpa_lr_distinguishing_bound`), Section 8.5 nonce-reuse distinguisher (`nonceReuse_distinguisher_advantage`), and joint non-vacuity witness (`nonvacuity_indCpa`).
- `Papers/arxiv_2602_17900/ForgeSchedule.lean`: total permutation-call budgets including verification (`IsTotalCostBounded`), smart prefix-reusing forgery verifier (`verifySmart`, `compileForgeSmart`), and extended deferred-schedule validity (`validCallSchedule_extSpecs`).
- `Papers/arxiv_2602_17900/ForgeBound.lean`: shadow-to-forgetful forgery coupling and unified deterministic forgery bound (`forge_transcript_det_bound`).
- `Papers/arxiv_2602_17900/INTCTXT.lean`: **Theorem 2** (`intCtxt_bound`), Section 7.2 zero-encryption exactness (`intCtxt_zero_enc_exact`), Section 8.4 header-tag authenticity (`headerTag_forge_bound`), and joint non-vacuity witnesses (`nonvacuity_intCtxt`, `nonvacuity_headerTag`).

## Source-to-Lean Coverage

| Source section / claim (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_17900` |
| :--- | :--- |
| §3.1–3.3 Parameters, bit/byte conventions, `10*1` padding (`main.tex:70–93`) | `Rate`, `Capacity`, `State`, `Key`, `Nonce`, `IV`, `Tag`, `card_state`, `card_capacity`, `card_tag`, `splitPadBlocks`, `splitPadBlocks_injective` |
| §4.1–4.3 & App. A.1 `P1024-v2` and SHAKE256 round constants (`main.tex:95–138, 473–508`) | `symfrogRoundConstant`, `addRoundConstants`, `mixer`, `chiLayer`, `kickLayer`, `rotateAndShuffle`, `p1024v2Round`, `p1024v2`, `addRoundConstants_bijective`, `mixer_bijective`, `kickLayer_bijective`, `rotateAndShuffle_bijective`, `chiGroup_not_injective`, `p1024v2_not_injective`, `chiGroupSeq_bijective` |
| §5.1–5.6 & App. A.2 AEAD mode, `Out(S)`, decryption correctness (`main.tex:145–221, 510–543`) | `splitMix64_bijective`, `outputTransform`, `outputTransformEquiv`, `appendixOutputTransform`, `outputTransform_ne_appendixOutputTransform`, `initState`, `symfrogEncrypt`, `symfrogDecrypt`, `symfrogNonceCipher`, `symfrogNonceCipher_correct` |
| §6.1, §6.3, §9.3, Table 1, App. B, App. E File size, header tag, FrogHash-512 (`main.tex:223–262, 374–419, 545–553, 594–605`) | `encryptedFileSize`, `encryptedFileSize_eq`, `headerTag`, `frogHash512`, `aeadTranscript_injective`, `aeadTranscript_not_prefix`, `aeadTranscript_ne_headerTranscript`, `headerTranscript_injective` |
| §7.2 Direct tag-guessing probability `2^(-256)` (`main.tex:270–272`) | `NoEncQueries`, `intCtxt_zero_enc_exact` |
| §8.1 Definition 1 — Capacity collision event (`main.tex:294–296`) | `HasCapacityCollision`, `HasListCollision` |
| §8.1 Lemma 1 — Birthday bound (`main.tex:298–304`) | `birthday_bound_iid`, `symfrog_birthday_bound_iid`, `birthday_bound_sequential`, `symfrog_birthday_bound_sequential` |
| §8.2 Theorem 1 — IND-CPA confidentiality bound (`main.tex:308–317`) | `indCpa_realIdeal_bound`, `indCpa_lr_guessing_bound`, `indCpa_lr_distinguishing_bound`, `nonvacuity_indCpa` |
| §8.3 Theorem 2 — INT-CTXT authenticity bound (`main.tex:321–331`) | `intCtxt_bound`, `cycle_forgery_tag_eq`, `nonvacuity_intCtxt` |
| §8.4 Header-tag forgery bound (`main.tex:333–335`) | `headerTag_forge_bound`, `nonvacuity_headerTag` |
| §8.5 Nonce reuse XOR leakage (`main.tex:337–339`) | `nonceReuse_first_block_xor`, `nonceReuse_distinguisher_advantage` |

*Scope note on empirical and engineering sections*: Section 6.2 (Argon2id/libsodium passphrase KDF integration), Sections 9.1–9.2 (timing benchmarks and 400-trial empirical avalanche histograms), and Section 10 / Appendices C–D (CLI flags, `fsync`, and companion archive layout) describe empirical measurements and systems engineering rather than mathematical theorems. The mathematical claims in Section 9.3 and Table 1 — exact byte-for-byte decryption recovery for arbitrary plaintext lengths and the constant `ℓ + 184`-byte encrypted file size — are proved universally by `symfrogNonceCipher_correct` and `encryptedFileSize_eq`.

## Formalization Notes

The following observations arose while translating the specification and security theorems of `arXiv:2602.17900` into Lean 4. Every observation is accompanied by a compiling theorem proved unconditionally under standard Lean axioms.

1. **Parallel 4-word `Chi` layer and invertibility of `P1024-v2` (`Section 4.3, main.tex:120–127`; `Appendix A.1, main.tex:486–492`)**:
   The paper introduces `P1024-v2` as a 1024-bit permutation whose third layer applies the 4-word nonlinear map
   `x_i ↦ x_i ⊕ (¬x_{i+1} ∧ x_{i+2})` (`i ∈ {0,1,2,3}` mod 4) in parallel to each 4-word group. Unlike odd-width `χ` in Keccak (width 5), the even-width 4-word parallel `χ` map is non-injective: for example, `(1, 0, 1, 0)` and `(0, 0, 0, 0)` produce the same output (`Papers.arxiv_2602_17900.chiGroup_not_injective`). Because layers 1, 2, 4, and 5 are proved bijective (`addRoundConstants_bijective`, `mixer_bijective`, `kickLayer_bijective`, `rotateAndShuffle_bijective`), both a single round (`p1024v2Round_not_injective`) and the full 24-round iterate (`p1024v2_not_injective`) fail to be injective on `State`. By contrast, applying the same four update equations sequentially in place is bijective (`chiGroupSeq_bijective`). Importantly, this does not affect any of the paper's AEAD results: decryption correctness (`symfrogNonceCipher_correct`) holds for every underlying function `P : State → State`, and all Section 8 security theorems are proved in the ideal-permutation model where `P1024-v2` is replaced by a uniformly random bijection `π : Equiv.Perm State`.

2. **Output transform specification in Section 5.4 vs. Appendix A.2 (`main.tex:179–201` vs. `main.tex:523–525`)**:
   Section 5.4 defines the output transform `Out(S)` via `X_i = S_i ⊕ ROTL(S_{8+i}, 17) ⊕ ROTL(S_{8+((i+3) mod 8)}, 41) ⊕ γ·(i+1)` followed by SplitMix64 (`outputTransform`), whereas the summary pseudocode in Appendix A.2 writes `T[i] = S[i] ^ S[i+8]` followed by SplitMix64 (`appendixOutputTransform`). Both maps are proved bijective in the rate half for every fixed capacity (`outputTransform_bijective_rate`, `appendixOutputTransform_bijective_rate`), and they disagree on the all-zero state (`outputTransform_ne_appendixOutputTransform`). The AEAD mode and all security theorems follow the primary specification in Section 5.4 (`outputTransform`).

3. **Inclusion of forgery-verification calls in the query budget `q` of Theorem 2 (`Section 8.3, main.tex:321–327`)**:
   Theorem 2 states that an adversary *"making at most `q` permutation calls and then outputting one forgery attempt"* has INT-CTXT advantage at most `q(q - 1) / 2^(c + 1) + 2^(-t)`. If the permutation calls executed while verifying the candidate forgery were excluded from `q`, an adversary issuing a single empty-message encryption query `(n, ad, [])` (cost `q = 4`) could output the non-empty zero ciphertext of length `64 · (2^1024)!` bytes. Because the single-block zero-absorption map `s ↦ π(s.1, applyDS dsCT s.2)` is a permutation of `State`, iterating it `(2^1024)!` times equals the identity, so that non-empty ciphertext shares the exact same valid tag as `[]` with probability `1` (`Papers.arxiv_2602_17900.cycle_forgery_tag_eq`), exceeding `q(q - 1) / 2^513 + 2^(-256)`. Accounting for total permutation calls including verification (`IsForgeQueryBounded`, matching standard sponge/duplex conventions where `q` bounds total primitive evaluations in the experiment) restores the exact stated bound unconditionally in `intCtxt_bound` and `headerTag_forge_bound`.

4. **IND-CPA advantage convention and nonce-respecting adversaries in Theorem 1 (`Sections 8.1–8.2 & 8.5, main.tex:288, 308–317, 337–339`)**:
   Section 8.5 notes that SymFrog-512 is not nonce-misuse resistant; indeed, reusing a single nonce across two 1-byte plaintexts exposes `p₁ ⊕ p₂ = c₁ ⊕ c₂` (`nonceReuse_first_block_xor`) and yields an exact distinguishing advantage of `255 / 256` (`nonceReuse_distinguisher_advantage`). Theorem 1 is therefore stated for nonce-respecting adversaries (enforced by the encryption oracle rejecting repeated nonces). In addition, the exact bound `q(q - 1) / 2^(c + 1)` holds for both the real-vs-ideal (`IND$-CPA`) distinguishing advantage (`indCpa_realIdeal_bound`) and the standard left-or-right bit-guessing advantage `|Pr[guess = b] - 1/2|` (`indCpa_lr_guessing_bound`); for the unhalved two-world left-or-right distinguishing advantage `|Pr[A(LoR_0) = 1] - Pr[A(LoR_1) = 1]| = 2 |Pr[guess = b] - 1/2|`, the triangle inequality yields `2 · q(q - 1) / 2^(c + 1)` (`indCpa_lr_distinguishing_bound`).
