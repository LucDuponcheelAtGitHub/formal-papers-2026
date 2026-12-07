# Towards Post-Quantum Secure Pharmacovigilance with ML-KEM and ML-DSA (`arXiv:2606.09412`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards Post-Quantum Secure Pharmacovigilance with ML-KEM and ML-DSA*
- **Author(s)**: Saee Desai, Tom Shimoni, Eddie Cameron, David Akamine, Aniketh Chunduri
- **Copyright**: Copyright © 2026 Saee Desai, Tom Shimoni, Eddie Cameron, David Akamine, Aniketh Chunduri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09412 (`arXiv:2606.09412v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The source preprint (`arXiv:2606.09412`) is an educational systems-architecture and empirical evaluation paper presenting **Algorithm 1** (*Secure Data Transmission Pipeline*, `main.tex:225–266`), a qualitative network-attacker security analysis (§6, `main.tex:274–328`), an explicit metadata-manipulation limitation (§6.2, §6.4, §8.4), an authenticated-metadata remediation (§6.4, §10), and NIST post-quantum parameter choices (`ML-KEM-768`, `HKDF-SHA-256`, `AES-256-GCM`, `ML-DSA-65`). The LaTeX manuscript does not contain formal `\begin{theorem}` or `\begin{proof}` environments.

This Lean 4 formalization models Algorithm 1, its security properties, its metadata limitation, its authenticated-packet remediation, and its NIST PQC parameter choices directly on canonical `CslibFrontier.Crypto` carriers (`Cslib.Crypto.KEM`, `Cslib.Crypto.Cipher`, `Cslib.Crypto.PKE`, `Cslib.Crypto.KEM.hybrid`, `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.MLKEM.mlkem768`, `Cslib.Crypto.MLDSA.Params.mldsa65`, `Cslib.Crypto.Protocols.FujisakiOkamoto`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules & Source Mapping

| Source section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_09412` | Summary |
| :--- | :--- | :--- |
| §4.2–4.5, §5.1–5.4, Algorithm 1 (`main.tex:126–269`) | `FileFormat`, `FileCodec`, `StandardMetadata`, `Packet`, `deriveKEM`, `Pipeline`, `Pipeline.send`, `Pipeline.receive`, `Pipeline.receiveAlg1` (`Defs.lean`) | Core four-primitive pipeline (KEM + KDF + AEAD + signature over `ctAes`), structured packet, and raw byte-stream codec |
| §4.3 vs. Algorithm 1 (`main.tex:152–161, 250–264`) | `Pipeline.receiveAlg1_eq_receive` (`Defs.lean`) | Extensional equivalence of decapsulate-then-verify and verify-then-decapsulate receiver orders |
| Algorithm 1 `Ensure` (`main.tex:229`) | `deriveKEM_correct`, `Pipeline.hybridPKE_correct`, `Pipeline.correct` (`Defs.lean`) | End-to-end verification and decryption correctness from KEM, cipher, and signature correctness |
| §4.5, §5.3 (`main.tex:167–169, 210–213`) | `Pipeline.format_roundtrip` (`Defs.lean`) | Format-independent byte-stream reconstruction across TXT, CSV, JSON, and PDF codecs |
| §6.3 Confidentiality & Post-Quantum Security (`main.tex:308–309, 317–318`) | `kdfExperiment`, `advantage_deriveKEM_cpa_le`, `Pipeline.cpaExperiment`, `Pipeline.eval_cpaExperiment_eq_hybrid`, `Pipeline.advantage_cpa_le_two_mul`, `Pipeline.advantage_cpa_le` (`Confidentiality.lean`) | Concrete IND-CPA reductions bounding signed-pipeline advantage by KEM IND-CPA, KDF pseudorandomness, and one-time symmetric cipher security |
| §6.1–6.3 Integrity, Authenticity & Tampering Attacks (`main.tex:276–298, 311–315`) | `NetworkAttacker`, `Pipeline.ciphertextTamperingExperiment`, `tamperingToForger`, `Pipeline.succProbability_tampering_le_eufCma` (`Integrity.lean`) | Active adaptive tampering of `ctAes` (bit modification, random corruption, truncation, replay-based modification) reduces black-box to signature EUF-CMA |
| §6.2, §6.4, §8.4 Metadata Manipulation Limitation (`main.tex:299–300, 325, 444–446`) | `Pipeline.receive_withMetadata`, `Pipeline.fullPacketIntegrityExperiment`, `Pipeline.metadataTamperingAttacker`, `Pipeline.eval_fullPacketIntegrity_metadataAttacker`, `Pipeline.succProbability_fullPacketIntegrity_metadataAttacker_eq_one` (`Integrity.lean`) | Constructive one-query metadata manipulation attack succeeding with probability `1` on any correct Algorithm 1 pipeline with distinct metadata values |
| §6.4, §10 Authenticated-Metadata Remediation (`main.tex:325, 473`) | `AuthPipeline`, `AuthPipeline.correct`, `AuthPipeline.succProbability_tampering_le_eufCma`, `AuthPipeline.advantage_cpa_le_two_mul` (`Integrity.lean`) | Authenticating `(ctKem, ctAes, metadata)` stops metadata and KEM-ciphertext tampering via EUF-CMA while preserving correctness and the exact IND-CPA bound |
| Abstract, §5.1 NIST PQC Primitives (`main.tex:43, 58, 182`) | `mlkem768Params`, `mlkem768_isStandard`, `mlkem768_spec`, `mlkem768KEM`, `mlkem768KEM_decaps_encaps_of_noise_le`, `mldsa65Params`, `mldsa65_valid`, `mldsa65_spec`, `mldsa65_verify_sign` (`Instantiation.lean`) | Direct connection to canonical FIPS 203 ML-KEM-768 (with Fujisaki–Okamoto `FO^⊥̸` implicit-rejection KEM) and FIPS 204 ML-DSA-65 in `CslibFrontier.Crypto` |
| Non-vacuity & concrete behavior witnesses | `witnessPipeline`, `witnessAuthPipeline`, `witnessPipeline_components_correct`, `witnessPipeline_tampered_ciphertext_rejected`, `witnessPipeline_truncated_ciphertext_rejected`, `witnessPipeline_metadata_attack_prob_one`, `witnessAuthPipeline_rejects_metadata_tampering`, `witnessPipeline_cpa_bound_nonvacuous` (`Instantiation.lean`) | Unconditional concrete witnesses inhabiting all main theorems on non-degenerate `Fin 4` / `List Bool` / `StandardMetadata` carriers |

## Formalization Notes

1. **Key-pair separation in Algorithm 1 (`main.tex:228, 234, 243, 251, 257`)**: Algorithm 1 abbreviates the pre-shared keys as a single pair `(pk, sk)` and omits key arguments in `Decaps(ct_kem)` and `Verify(ct_aes, σ)`. Following the prose specification in Sections 4.2–4.3 (`main.tex:130–161`), the formalization explicitly separates the gateway's KEM key pair `(pkKem, skKem)` from the hospital's signature key pair `(pkSig, skSig)`.
2. **Receiver verification order (`main.tex:152–161` vs. `main.tex:250–264`)**: Section 4.3 describes verifying the ML-DSA signature before ML-KEM decapsulation, whereas Algorithm 1 lists decapsulation and key derivation before signature verification. `Pipeline.receiveAlg1_eq_receive` proves both orders yield identical `Option (M × Meta)` outputs for all packets.
3. **Metadata manipulation and unsigned KEM ciphertexts (`main.tex:299–300, 325, 444–446, 473`)**: As noted by the authors, signing only `ctAes` leaves metadata unauthenticated; `Pipeline.succProbability_fullPacketIntegrity_metadataAttacker_eq_one` proves this attack succeeds with exact probability `1`. Likewise, `ctKem` is not covered by `P.sig` in Algorithm 1, so `AuthPipeline` authenticates the complete tuple `(ctKem, ctAes, metadata)` under `sig`, closing both gaps while preserving IND-CPA confidentiality (`AuthPipeline.advantage_cpa_le_two_mul`).
4. **Empirical evaluation and missing figure files (§7, `main.tex:118–123, 329–427`)**: Section 7 reports Python execution-time benchmarks (Table 1) rather than mathematical claims, and the referenced PNG figure files (`sys_overview.png`, `figure1_total_latency_by_format.png`, `figure2_stage_breakdown_10mb.png`) are not present in the staged LaTeX directory; these empirical and visual artifacts fall outside formal proof scope.
