# Formalization of *A Note on the Influence of a Zero Length Nonce on GCM and GMAC* (`arXiv:2608.06061`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, algebraic identity, key-recovery attack,
universal forgery attack, confidentiality counter-collision observation, and ISO/IEC vs. NIST
nonce-length comparison in Yaobin Shen's *A Note on the Influence of a Zero Length Nonce on GCM
and GMAC* (`arXiv:2608.06061`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A Note on the Influence of a Zero Length Nonce on GCM and GMAC*
- **Author(s)**: Yaobin Shen
- **Copyright**: Copyright © 2026 Yaobin Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06061 (`arXiv:2608.06061v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2608_06061` and are re-exported from
`Papers/arxiv_2608_06061.lean`. The formalization reuses `Cslib.BitString`,
`Cslib.Crypto.ghash`, `Cslib.Crypto.ghashBits`, `Cslib.Crypto.gcmBlocks`,
`Cslib.Crypto.gcmLengthBlock`, `Cslib.Crypto.gcmHashInput`, `Cslib.Crypto.NonceCipher`, and
`Cslib.Probability.PMF.uniformOfFintype` from `Cslib` and `CslibFrontier`, together with
Mathlib's `GaloisField 2 128` (`GF(2^128)`).

| Module | Source Coverage (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_06061/Defs.lean` | Section 2 (`main.tex:1127–1217`) | Big-endian bit/integer conversions, `gcmInc32`, `gcmGhash` (and Horner/polynomial equivalents), GCM encryption/decryption (`NonceCipher.Correct`), and GMAC specialization. |
| `Papers/arxiv_2608_06061/Attack.lean` | Section 3 (`main.tex:1241–1298`) | Zero-length nonce $Y_0 = 0^{128}$ collapse, tag equations, `zeroNonceKeyPoly` root recovery (general, one-block cubic, GMAC, and direct empty-query), GCM/GMAC Forgery Attacks 1 & 2, and counter-collision plaintext recovery. |
| `Papers/arxiv_2608_06061/NistComparison.lean` | Abstract, Sections 1–2 (`main.tex:1054–1058, 1112–1114, 1221–1231`) | ISO/IEC vs. NIST minimal nonce-length separation (`forall_gcmJ0_eq_zero_iff` and uniform-key probability bounds), `GaloisField 2 128 ≃+ BitString 128`, and unconditional intended-domain non-vacuity witness. |

## Formalized Results

### Section 2: GCM and GMAC Specification (`Defs.lean`)

- **Bit-string and counter primitives (`main.tex:1143–1147, 1191–1195`):**
  `intToStr`, `strToInt`, `intToStr_strToInt`, `strToInt_intToStr`, `gcmLengthBlock_eq_append`,
  `gcmInc32`, `fstBits_gcmInc32`, `sndBits_gcmInc32`, `gcmInc32_zero`.
- **`GHASH` and polynomial view (`main.tex:1156–1169`):**
  `gcmGhash` (via `Cslib.Crypto.ghashBits` and `Cslib.Crypto.gcmHashInput`),
  `gcmGhash_eq_foldl` (proving agreement with the six-step Horner recurrence),
  `gcmGhash_nil_nil`, `gcmGhash_one_block`, `gcmGhash_one_block_aad_nil`, `ghashPoly`,
  `eval_ghashPoly`, `coeff_ghashPoly`, `coeff_one_ghashPoly`, `natDegree_ghashPoly_le`,
  `ghashPoly_one_block`.
- **GCM and GMAC (`main.tex:1171–1217`):**
  `gcmHashKey`, `gcmJ0`, `gcmCtrCrypt`, `gcmCtrCrypt_involutive`, `gcmTag`, `gcmEncrypt`,
  `gcmDecrypt`, `gcmDecrypt_gcmEncrypt`, `gcmNonceCipher`, `gcmNonceCipher_correct`,
  `gmacTag`, `gmacVerify`, `gmacVerify_gmacTag`.

### Section 3: Zero-Length Nonce Attack (`Attack.lean`)

- **Step 1(a) — Initial counter collapse (`main.tex:1270`):**
  `gcmJ0_nil` ($Y_0 = \mathsf{GHASH}(H, \emptyset, \emptyset) = 0^{128}$) and `gcmMask_nil`
  ($E_K(Y_0) = E_K(0^{128}) = H$).
- **Step 1(b) — Tag equations (`main.tex:1274–1276`):**
  `gcmEncrypt_nil_tag` ($T = \mathsf{GHASH}(H, A, C) \oplus H$ for arbitrary $A, M$),
  `gcmEncrypt_nil_tag_one_block` (explicit one-block cubic identity
  $T = A \cdot H^3 \oplus C \cdot H^2 \oplus (\mathsf{str}_{64}(128) \Vert \mathsf{str}_{64}(128)) \cdot H \oplus H$),
  `gmacTag_nil`, `gmacTag_nil_one_block`, and direct single-query recovery
  `gcmEncrypt_nil_empty_tag` / `gmacTag_nil_empty` ($T = H$ when $A = M = \emptyset$).
- **Step 2 — Hash-key recovery via polynomial roots (`main.tex:1277`):**
  `zeroNonceKeyPoly`, `eval_zeroNonceKeyPoly_eq_zero`, `eval_zeroNonceKeyPoly_gmac_eq_zero`,
  `zeroNonceKeyPoly_mem_roots_and_card_le` (at most $\lceil |A|/128 \rceil + \lceil |M|/128 \rceil + 1$
  roots whenever the polynomial is nonzero, guaranteed by
  `zeroNonceKeyPoly_ne_zero_of_lengthBlock_ne_one` or
  `zeroNonceKeyPoly_ne_zero_of_data_block_ne_zero`), `zeroNonceKeyPoly_one_block_cubic`
  (exact degree `3`, `e.symm H ∈ roots`, and `roots.card ≤ 3` when $|A| = |M| = 128$ and
  $A \neq 0^{128}$), and `zeroNonceKeyPoly_nil_nil_unique` (unique linear root when $A = M = \emptyset$).
- **Step 3, Bullet 1 — Forgery reusing the zero-length nonce (`main.tex:1280–1284`):**
  `gcmForgeNilTag`, `gcmDecrypt_nil_ne_none_iff`, `gcmForgeNil_passes_decrypt`, and
  `gmacForgeNil_passes_verify`.
- **Step 3, Bullet 2 — Forgery using any observed valid tuple (`main.tex:1285–1291`):**
  `gcmForgeObservedTag`, `gcmDecrypt_observed_forge_iff`, `gcmForgeObserved_passes_decrypt`,
  `gcmForgeObservedTag_passes_decrypt`, `gmacForgeObserved_passes_verify`, and
  `gmacForgeObservedTag_passes_verify`.
- **Confidentiality loss via counter collision (`main.tex:1294–1297`):**
  `gcmMask_recovery_of_encrypt` ($E_K(Y_0') = T' \oplus \mathsf{GHASH}(H, A', C')$),
  `gcmPlaintextBlock_recovery_of_counter_collision` ($M_i = C_i \oplus T' \oplus \mathsf{GHASH}(H, A', C')$),
  `gcmPlaintextBit_recovery_of_counter_collision` (covering partial final blocks $M_m^*$),
  `gcmCounter_collision_nil_zero96` ($Y_1(\emptyset) = Y_0(0^{96})$), and
  `gcmPlaintextBlock_recovery_nil_zero96`.

### ISO/IEC vs. NIST Separation & Non-Vacuity (`NistComparison.lean`)

- **NIST minimal-length protection (`main.tex:1054–1058, 1112–1114, 1221–1231`):**
  `gcmJ0_ne_zero_of_length_96`, `ghashPoly_nil_ne_zero_of_nist_nonce`,
  `card_gcmJ0_eq_zero_of_length_96`, `card_gcmJ0_eq_zero_le_of_nist_nonce`,
  `forall_gcmJ0_eq_zero_iff` ($(\forall H,\; Y_0(H, N) = 0^{128}) \iff N = \emptyset$ for all
  $|N| < 2^{64}$), `prob_gcmJ0_eq_zero_nil` (probability `1`),
  `prob_gcmJ0_eq_zero_of_length_96` (probability `0`), and
  `prob_gcmJ0_eq_zero_le_of_nist_nonce` (probability at most $(\lceil |N|/128 \rceil + 1) / 2^{128}$).
- **Intended-domain instantiation:**
  `galoisField128EquivBitString : GaloisField 2 128 ≃+ BitString 128` and
  `zeroLengthNonceAttack_intended_domain_witness`, jointly inhabiting all main theorems on
  `GaloisField 2 128` with a concrete keyed permutation `sampleBlockCipher`, nonzero hash subkey,
  nonzero one-block inputs, fresh forgeries, and counter-collision plaintext recovery.

## Modeling Conventions & Scope

- **Block size `n = 128`:** Section 2 (`main.tex:1174–1180, 1228`) specifies standard 128-bit
  GCM parameters (`|N| = 96` with `0^{31} ‖ 1` padding, 32-bit counter increment, plaintext bound
  `2^{39} - 256`, and associated-data bound `2^{64} - 1`), which match `Cslib.Crypto.gcmHashInput`
  over 128-bit blocks and an arbitrary field `F` with additive bit encoding `e : F ≃+ BitString 128`
  (covering the standard GCM polynomial basis as well as `GaloisField 2 128`).
- **Parenthesization of `\mathrm{inc}(X)` (`main.tex:1191–1195`):** The informal display on
  `main.tex:1194` places `+ 1 \bmod 2^{32}` inside `\mathsf{int}(\cdot)`; following the prose
  definition immediately preceding it (`main.tex:1191–1192`), `gcmInc32` computes
  `(\mathsf{int}(\mathsf{lsb}_{32}(X)) + 1) \bmod 2^{32}`.
- **General block-cipher map:** Because GCM encryption, decryption, and all attacks invoke only
  forward encryption `E_K`, the definitions and theorems hold for any keyed block map
  `E : K → BitString 128 → BitString 128`, specializing immediately to any block cipher
  `E : K → Equiv.Perm (BitString 128)` (as instantiated in
  `zeroLengthNonceAttack_intended_domain_witness`).
- **Non-degeneracy of the key-recovery polynomial (`main.tex:1277`):** The one-block tag identity
  (`gcmEncrypt_nil_tag_one_block`) and root identity (`eval_zeroNonceKeyPoly_eq_zero`) hold
  unconditionally for all `A, M`. Exact cubic degree `3` and the `≤ 3` root bound
  (`zeroNonceKeyPoly_one_block_cubic`) require `A ≠ 0^{128}` so the leading $H^3$ coefficient is
  nonzero; more generally, `zeroNonceKeyPoly_mem_roots_and_card_le` gives a finite candidate set
  whenever any data block of `A` or `C` is nonzero or the length block differs from `1_F`, and
  `A = M = \emptyset` yields `T = H` uniquely (`zeroNonceKeyPoly_nil_nil_unique`).
