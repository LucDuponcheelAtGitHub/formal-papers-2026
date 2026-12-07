# Formalization of *Search-Bound Proximity Proofs* (`arXiv:2604.03902`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yoshiyuki Ootani, *Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to Zero-Knowledge Verification* (`arXiv:2604.03902`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Search-Bound Proximity Proofs: Binding Encrypted Geographic Search to Zero-Knowledge Verification*
- **Author(s)**: Yoshiyuki Ootani
- **Copyright**: Copyright © 2026 Yoshiyuki Ootani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03902 (`arXiv:2604.03902v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live inside `namespace Papers.arxiv_2604_03902` and are re-exported from [`Papers/arxiv_2604_03902.lean`](Papers/arxiv_2604_03902/). Cryptographic security experiments, uniform strict PPT / oracle-PPT complexity classes, Merkle trees, collision-resistant hash families, and unrestricted-message EUF-CMA digital signatures are built directly on upstream `Cslib` and `CslibFrontier` primitives (`Cslib.Crypto.HashFamily`, `Cslib.Crypto.CollisionResistant`, `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.WordSignatureScheme`, `Cslib.Crypto.Game`, `Cslib.Crypto.Negligible`, `Cslib.ProbOracleComp`, and `Turing.MultiTapeTM.ComputableInPolyTime`).

- **Keyed hash families & Merkle commitments**: Following uniform-PPT cryptographic foundations (`Cslib.Crypto.HashFamily`), unkeyed SHA-256 is modeled via a keyed uniform-PPT collision-resistant hash family `H : List Bool → List Bool → List Bool` (`k ← {0,1}^n`). For `sbppMerkleScheme`, the `O(1)` commitment `MerkleCommitment` stores both the tree depth `⌈log₂ |R|⌉` and the root digest so that offline Merkle path verification against `Cslib.Crypto.merkleRoot` is strictly target-binding under `HashFamily H` alone (`sbppMerkleScheme_targetBinding_of_hashFamily`).
- **Non-vacuity & sharpness witnesses**: [`Witnesses.lean`](Papers/arxiv_2604_03902/Witnesses.lean) verifies joint non-vacuity on concrete multi-drop, multi-session Euclidean proximity inputs (`end_to_end_sbpp_honest_witness`, `proofExternalScheme_nonvacuous_witness`, `digestCommittingNIZK_sound`, `digestCommittingNIZK_digestBinding`) and proves drop-one necessity of collision resistance (`exists_non_cr_hash_breaks_crossSession`), NIZK digest binding (`exists_sound_nizk_not_digestBinding`), and EUF-CMA receipt signatures (`exists_trivial_sig_breaks_win3`).

| Module | Contents |
| :--- | :--- |
| [`Encoding.lean`](Papers/arxiv_2604_03902/Encoding.lean) | Unary length-prefixed encoding `lpEncode` + injectivity (`lpEncode_injective`), ASCII domain separators (`SBPP-v1`, `SBPP-LEAF`, `SBPP-NODE`, `SBPP-RECEIPT`), challenge digests (`contextDigest`, `coreDigest`, `fullDigest`, Eq. 1–4), downgrade separation, and polytime certificates |
| [`Primitives.lean`](Papers/arxiv_2604_03902/Primitives.lean) | `PublicInput`, `NIZKScheme` (`Soundness`, `DigestBinding`), `MerkleAuthScheme` (`TargetBinding`), concrete `sbppMerkleScheme` with zero-loss reduction from `HashFamily H`, `SessionRecord`, `SignedReceipt`, `CoreTranscript`, `FullTranscript`, `AuditTranscript`, encodings, and decoders |
| [`Protocol.lean`](Papers/arxiv_2604_03902/Protocol.lean) | `verifyCore`, `verifyFull`, `verifyAudit` (5-step offline audit), completeness (`verifyCore_honest`, `verifyFull_honest`, `verifyAudit_honest`), replay defense (`verifyCore_consume_eq_false`, `verifyFull_consume_eq_false`, `verifyCore_expired`, `verifyFull_expired`), and property-level fault localization (`diagnoseAudit` vs. `diagnoseV8`, Table 2) |
| [`SAPFoundations.lean`](Papers/arxiv_2604_03902/SAPFoundations.lean) | Authorization Provenance Gap (§3.3), Search-Authorized Proof (`def:sap`, §5.1), Observation 1 (`thm:necessity`, §5.2), P2 compact-state pigeonhole remark (§5.2), Proof-External Authorization and Audit Re-Association Attack Proposition (§5.3) |
| [`CoreSecurity.lean`](Papers/arxiv_2604_03902/CoreSecurity.lean) | Theorem 1 (`thm:core-binding`), Theorem 2 (`thm:cross-session`), Theorem 3 (`thm:transcript-auth`) with quantitative zero-loss bounds and asymptotic negligibility |
| [`SAPState.lean`](Papers/arxiv_2604_03902/SAPState.lean) | SAP Security Game (`def:sap-game`) data structures (`SearchProtocol`, `IssuedSession`, `ProofLogEntry`, `SAPState`, `SAPOutput`, `SAPOp`, `SAPAdversary`), canonical encodings, length bounds, and total polytime request decoders |
| [`SAPGame.lean`](Papers/arxiv_2604_03902/SAPGame.lean) | Four-oracle (`O_Issue`, `O_Search`, `O_Prove`, `O_Verify`) closed and open handlers, `SAPStateInv` preservation, exact distributional equivalence against `WordSignatureScheme.signingOracle`, and uniform strict PPT / oracle-PPT execution certificates |
| [`SAPSecurity.lean`](Papers/arxiv_2604_03902/SAPSecurity.lean) | Definition 5 winning predicates (`isWin1`, `isWin2`, `isWin3`, `isSAPWin`), explicit adaptive reductions, Theorems 5–7 (Appendix A), Theorem 4 (`thm:sap`) exact four-term union bound, and concrete `sbppMerkleScheme` corollary |
| [`Witnesses.lean`](Papers/arxiv_2604_03902/Witnesses.lean) | Concrete Euclidean proximity relation `(x - tx)^2 + (y - ty)^2 ≤ r^2`, non-degenerate joint non-vacuity witnesses, and drop-one sharpness counterexamples |

## Statement-by-Statement Mapping

Every compiled mathematical definition, observation, remark, proposition, and theorem in `main.tex` is formalized 1:1:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Canonical length-prefixed encoding & Eq. (1)–(4) (§4.3–4.6) | `lpEncode`, `lpEncode_injective`, `contextDigest`, `coreDigest`, `fullDigest`, `coreDigestInput_ne_fullDigestInput` | `Encoding.lean` |
| Definition: Authorization Provenance Gap (§3.3, L294–300) | `HasAuthProvenanceGap`, `authorization_provenance_gap_unattributable` | `SAPFoundations.lean` |
| Definition: Search-Authorized Proof (`def:sap`, §5.1, L596–624) | `SAPScheme`, `SatisfiesP1`, `SatisfiesP2`, `SatisfiesP3Deterministic` | `SAPFoundations.lean` |
| Observation 1: Formal Requirements (`thm:necessity`, §5.2, L639–651) | `observation1_p1_requires_session_pub`, `p1_implies_session_distinguishing_pub`, `observation1_p3_requires_server_auth` | `SAPFoundations.lean` |
| Remark: Design Rationale for P2 (§5.2, L653–660) | `remark_p2_compact_state_pigeonhole`, `remark_p2_sublinear_bits_pigeonhole` | `SAPFoundations.lean` |
| Definition: Proof-external authorization (§5.3, L683–688) | `ProofExternalScheme`, `ProofExternalScheme.audit` | `SAPFoundations.lean` |
| Proposition: Audit Re-Association Attack (§5.3, L690–695) | `proposition_audit_reassociation_attack`, `proposition_log_enrichment_insufficient`, `proposition_sbpp_blocks_reassociation` | `SAPFoundations.lean` |
| Definition: Core SBPP Verification (§5.5, L768–774) | `verifyCore`, `verifyCore_eq_true_iff`, `verifyCore_honest`, `verifyCore_consume_eq_false`, `verifyCore_expired` | `Protocol.lean` |
| Theorem 1: Core Session Binding (`thm:core-binding`, §5.5, L776–784) | `coreSessionBindingGame`, `succProbability_coreSessionBindingGame_le`, `theorem_core_session_binding` | `CoreSecurity.lean` |
| Theorem 2: Cross-Session Isolation (`thm:cross-session`, §5.6, L798–805) | `crossSessionIsolationGame`, `succProbability_crossSessionIsolationGame_le`, `theorem_cross_session_isolation` | `CoreSecurity.lean` |
| Definition: Full SBPP Verification (§5.7, L816–820) | `verifyFull`, `verifyFull_eq_true_iff`, `verifyFull_honest`, `verifyFull_consume_eq_false`, `verifyFull_expired` | `Protocol.lean` |
| Theorem 3: Transcript-Level Authorization (`thm:transcript-auth`, §5.7, L822–830) | `transcriptAuthGame`, `succProbability_transcriptAuthGame_le`, `theorem_transcript_level_authorization`, `theorem_transcript_level_authorization_of_hashFamily` | `CoreSecurity.lean` |
| Offline Audit & Fault Localization (§4.7, §7.2 Table 2, Appendix A L1390–1400) | `verifyAudit`, `verifyAudit_honest`, `diagnoseAudit`, `diagnoseAudit_forged_signature`, `diagnoseAudit_nonce_mismatch`, `diagnoseAudit_merkle_failure`, `diagnoseV8_undifferentiated` | `Protocol.lean` |
| Definition: SAP Security Game (`def:sap-game`, §5.8, L850–876) | `SearchProtocol`, `SAPState`, `SAPOutput`, `sapClosedHandler`, `sapOpenHandler`, `sapRunClosed`, `isWin1`, `isWin2`, `isWin3`, `isSAPWin`, `sapGame` | `SAPState.lean`, `SAPGame.lean`, `SAPSecurity.lean` |
| Theorem 4: SAP Security of Full SBPP (`thm:sap`, §5.8, L878–889) | `succProbability_sapGame_le`, `theorem_sap_security`, `theorem_sap_security_of_hashFamily` | `SAPSecurity.lean` |
| Theorem 5: `Win₁` Reduction (Appendix A, L1406–1422) | `sapWin1Game`, `succProbability_sapWin1Game_le`, `theorem_win1_reduction` | `SAPSecurity.lean` |
| Theorem 6: `Win₂` Reduction (Appendix A, L1424–1439) | `sapWin2Game`, `succProbability_sapWin2Game_le`, `theorem_win2_reduction` | `SAPSecurity.lean` |
| Theorem 7: `Win₃` Reduction (Appendix A, L1441–1470) | `sapWin3Game`, `succProbability_sapWin3Game_le`, `theorem_win3_reduction` | `SAPSecurity.lean` |

## Formalization Notes

1. **Public-input digest binding vs. bare language soundness (`main.tex` Section 4.4 L491–498, Theorem 1 L776–794, Theorem 5 L1406–1422, Theorem 7 L1441–1462 of `arXiv:2604.03902`)**:
   The paper's proximity circuit accepts `challengeDigest` (`pub[7]`) as an unconstrained public input (to avoid recomputing SHA-256 inside the R1CS circuit) and states that *"Groth16 soundness ensures $\pi^*$ fixes $\text{pub}^*[7]$"*. In the abstract NIZK model, bare language soundness (`NIZKScheme.Soundness` — rejecting statements outside the language) does not prevent a single proof $\pi^*$ from verifying under two distinct public challenge digests `pub₁[7] ≠ pub₂[7]`, because a language-sound verifier can ignore the unconstrained `pub[7]` field.
   - **Formal counterexample (standard Lean axioms)**: `Papers.arxiv_2604_03902.exists_sound_nizk_not_digestBinding` (`Witnesses.lean`) constructs a concrete `NIZKScheme` (`digestIgnoringNIZK`) over the Euclidean proximity relation `(x - tx)^2 + (y - ty)^2 ≤ r^2` that satisfies unconditional language `Soundness` (error `0`), yet fails `DigestBinding` and breaks `coreSessionBindingGame` (Theorem 1) with probability `1` for every polynomial-time hash function `H` (including any collision-resistant `H`).
   - **Repair & non-vacuity**: We isolate the exact Groth16 property invoked by the proofs as `NIZKScheme.DigestBinding` (`Primitives.lean`, capturing that no strict PPT adversary can produce one proof $\pi$ verifying under two distinct `challengeDigest` values), witness joint satisfiability of `Soundness` and `DigestBinding` on the same Euclidean proximity relation via `digestCommittingNIZK` (`digestCommittingNIZK_sound`, `digestCommittingNIZK_digestBinding`), and prove Theorems 1, 4, 5, and 7 directly under `NIZKScheme.DigestBinding`.
