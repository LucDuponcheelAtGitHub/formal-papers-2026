# FoSAM: Forward Secret Messaging in Ad-Hoc Networks (`arXiv:2603.12871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the cryptographic definitions, algorithms, security games,
and proofs from *FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *FoSAM: Forward Secret Messaging in Ad-Hoc Networks*
- **Author(s)**: Daniel Schadt, Christoph Coijanovic, Thorsten Strufe
- **Copyright**: Copyright © 2026 Daniel Schadt, Christoph Coijanovic, Thorsten Strufe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12871 (`arXiv:2603.12871v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2603_12871` under
[`Papers/arxiv_2603_12871/`](Papers/arxiv_2603_12871/):

| Module | Contents |
| --- | --- |
| [`EpochTree.lean`](Papers/arxiv_2603_12871/EpochTree.lean) | Binary identity-epoch tree, preorder traversal (`epochId`), `O(D)` stack evolution (`stackIds`), non-prefix forward-secrecy invariant, and Figure 1 trace. |
| [`Defs.lean`](Papers/arxiv_2603_12871/Defs.lean) | Bilinear pairings, `KePKE`, `fs-CPA`, Kuhn's privacy game & `RM\bar{L}`, `HIBE` (`PR-HID-CPA`, `IND-HID-CPA`, `DelegationInvariant`), `SymCipher`, and `FS-ANON`. |
| [`Ratchet.lean`](Papers/arxiv_2603_12871/Ratchet.lean) | Algorithms 2–5 (`fosamKeyGen`, `fosamUpdate`, `fosamEncrypt`, `fosamDecrypt`, `fosamKePKE`), stack-simulation invariance, `ke-PKE` correctness, and PPT bounds (`isPPT_fosamKePKE`, `isPPTOn_fosamKeyGen`, `isPPTOn_fosamUpdate_constDepth`, `isPPTOn_fosamUpdateIter_constDepth`). |
| [`FSAnon.lean`](Papers/arxiv_2603_12871/FSAnon.lean) | Games 0 & 1, Lemma 1 (`lemma_1_negligible`), Lemma 2 (`lemma_0_1_indistinguishable`), Theorem 1 (`theorem_1_fosam_isFSAnon`), and multi-epoch `FS-ANON` (`theorem_fosam_isFSAnonAt`). |
| [`RMLHybrid.lean`](Papers/arxiv_2603_12871/RMLHybrid.lean) | Multi-user broadcast flooding model, hybrid reduction `rmlHybridToPRHIDAdv`, and concrete `2q`-term hybrid advantage bound (`eval_fosamFloodProtoIdeal_eq_of_rmlValidAt`, `advantage_fosamFloodProto_le_sum_prHIDCPA`). |
| [`RMLPrivacy.lean`](Papers/arxiv_2603_12871/RMLPrivacy.lean) | Uniform strict oracle-PPT certificate (`isPPT_rmlHybridToPRHIDAdv`) and end-to-end asymptotic `RM\bar{L}` privacy (`fosamFloodProto_satisfies_rml`) in Kuhn's privacy game. |
| [`HIBEReduction.lean`](Papers/arxiv_2603_12871/HIBEReduction.lean) | Adaptive oracle-PPT reduction `isPRHIDCPA_imp_isINDHIDCPA` for product-space public-parameter samplers (`HasProductSampleKC`). |
| [`SemanticSecurity.lean`](Papers/arxiv_2603_12871/SemanticSecurity.lean) | Section 6.1 semantic security (`fosamKePKE_isFSCPA_of_isINDHIDCPA`, `fosamKePKE_isFSCPA`) via Canetti's transformation + one-time IND-CPA DEM for arbitrary poly-time depth schedules. |
| [`TimeSync.lean`](Papers/arxiv_2603_12871/TimeSync.lean) | Algorithm 1 (`threeMajorityVote`), neighbor clearing, consensus preservation, exact two-opinion probability `3p^2 - 2p^3`, and strict majority amplification. |
| [`Witnesses.lean`](Papers/arxiv_2603_12871/Witnesses.lean) | Unconditional non-degenerate intended-domain witnesses inhabiting all structures and headline theorem hypotheses (`fosam_security_joint_witness`, `fosam_rml_satisfies_witness`). |

## Paper-to-Lean 1:1 Coverage

Every mathematical definition, algorithm, game, lemma, and theorem in the source preprint
(`arXiv:2603.12871v1`, `main.tex`) is formalized faithfully below:

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2603_12871.*`) | Module |
| --- | --- | --- |
| Bilinear groups & pairing (§3, L202–212) | `BilinearGroupPairing`, `BilinearGroupPairing.pair_mul_left`, `pair_mul_right` | `Defs.lean` |
| Definition 1: `ke-PKE` (§3.1, L222–240) | `KePKE`, `KePKE.updateIter`, `KePKE.Correct`, `KePKE.IsPPT` | `Defs.lean` |
| Definition 2: `fs-CPA` (§3.1, L244–265) | `FSCPAAdversary`, `KePKE.fsCPATrial`, `KePKE.fsCPAGame`, `KePKE.IsFSCPA` | `Defs.lean` |
| Definition 3: Kuhn's Privacy Game & `RM\bar{L}` (§4.3, L322–348) | `ConversationMessage`, `Scenario`, `KuhnAdversary`, `kuhnPrivacyGame`, `SatisfiesPrivacyNotion`, `rmlValid` | `Defs.lean` |
| Algorithm 1: Three-Majority-Vote (§5.1, L435–452) | `threeMajorityStep`, `threeMajorityVote`, `threeMajorityVote_clears_neighbors`, `threeMajorityVote_unanimous`, `threeMajorityVote_twoOpinion_prob`, `threeMajority_strict_amplification` | `TimeSync.lean` |
| Definition 4: HIBE (§5.2, L472–491) | `HIBE`, `HIBE.Correct`, `HIBE.DelegationInvariant`, `HIBE.IsPPT`, `PRHIDOp`, `prHIDCPAGame`, `HIBE.IsPRHIDCPA`, `indHIDCPAGame`, `HIBE.IsINDHIDCPA` | `Defs.lean` |
| Algorithm 2: `FS.KeyGen` (§5.2, L508–517) | `fosamKeyGen`, `isPPTOn_fosamKeyGen` | `Ratchet.lean` |
| Algorithm 3: `FS.Update` (§5.2, L519–532) | `fosamUpdate`, `eval_fosamUpdateIter_eq_skGenStack`, `isPPTOn_fosamUpdate_constDepth`, `isPPTOn_fosamUpdateIter_constDepth` | `Ratchet.lean` |
| Algorithm 4: `FS.Encrypt` (§5.2, L534–542) | `fosamEncrypt`, `eval_fosamEncrypt` | `Ratchet.lean` |
| Algorithm 5: `FS.Decrypt` (§5.2, L544–552) | `fosamDecrypt`, `fosamKePKE`, `fosamKePKE_correct`, `isPPT_fosamKePKE` | `Ratchet.lean` |
| Figure 1: Identity-Epoch Tree (§5.2, L556–586) | `preorderList`, `epochId`, `stackIds`, `stackIds_length_le`, `not_prefix_of_mem_stackIds`, `preorderList_two`, `figure1_stack_trace` | `EpochTree.lean` |
| Section 6.1: Semantic Security (`fs-CPA`, L690–695) | `isPRHIDCPA_imp_isINDHIDCPA`, `fosamKePKE_isFSCPA_of_isINDHIDCPA`, `fosamKePKE_isFSCPA` | `HIBEReduction.lean`, `SemanticSecurity.lean` |
| Definition 5: `FS-ANON` (§6.2, L711–742) | `FSAnonAdversary`, `KePKE.fsAnonTrial`, `KePKE.fsAnonGameAt`, `KePKE.fsAnonGame`, `KePKE.IsFSAnonAt`, `KePKE.IsFSAnon` | `Defs.lean` |
| Game 0 (§6.2, L750–752) | `fsAnonGame0At`, `fsAnonGame0` | `FSAnon.lean` |
| Game 1 (§6.2, L754–762) | `fsAnonGame1At`, `fsAnonGame1` | `FSAnon.lean` |
| Lemma 1 (§6.2, L764–771) | `lemma_1_at_guessingAdvantage_eq_zero`, `lemma_1_guessingAdvantage_eq_zero`, `lemma_1_negligible` | `FSAnon.lean` |
| Lemma 2 (§6.2, L773–817) | `fsAnonToPRHIDAdv`, `isPPT_fsAnonToPRHIDAdv`, `lemma_0_1_at_indistinguishable`, `lemma_0_1_indistinguishable` | `FSAnon.lean` |
| Theorem 1 (`FS-ANON` secrecy, §6.2, L819–825) | `theorem_1_fosam_isFSAnon`, `theorem_fosam_isFSAnonAt` | `FSAnon.lean` |
| Section 6.2: Flooding `RM\bar{L}` unlinkability (L696–708) | `fosamFloodProto`, `rmlValidAt`, `eval_fosamFloodProtoIdeal_eq_of_rmlValidAt`, `rmlHybridToPRHIDAdv`, `advantage_fosamFloodProto_le_sum_prHIDCPA`, `isPPT_rmlHybridToPRHIDAdv`, `fosamFloodProto_satisfies_rml` | `RMLHybrid.lean`, `RMLPrivacy.lean` |

## Upstream Library Reuse and Assumptions

- **Complexity & cryptographic foundations (`Cslib`, `CslibFrontier`, `Mathlib`)**:
  All adversaries and reductions are formalized using real multi-tape probabilistic Turing-machine
  uniform strict PPT (`Cslib.Probability.IsPPTOn`, `Cslib.Probability.IsOraclePPT`,
  `Turing.MultiTapeTM.ComputableInPolyTime`) and `CslibFrontier` game/negligibility abstractions
  (`Cslib.Crypto.Game`, `Cslib.Crypto.Experiment.guessBit`, `Cslib.Crypto.Negligible`,
  `Cslib.ProbOracleComp`, `Cslib.Crypto.Encryption.otpKeyWordEncrypt`). Bilinear group pairings
  use Mathlib's `Group`, `Subgroup.zpowers`, and `IsCyclic`; Algorithm 1 uses
  `Cslib.Probability.PMF.uniformOfFinset` and `PMF.uniformOfFintype`.
- **Standard HIBE assumptions made explicit**:
  Following Blazy et al. (2014) and Canetti et al. (2003), our theorems state explicitly the
  rerandomizing delegation-invariance property (`HIBE.DelegationInvariant`, required to simulate
  `FS.Update` via `USKGen`) and uniform strict PPT efficiency (`HIBE.IsPPT`, `SymCipher.IsPPT`).
  For `fs-CPA` semantic security from `PR-HID-CPA` (§6.1), we also state explicitly that the
  public-parameter random sampler draws from a product distribution `K^FS × C^FS`
  (`HasProductSampleKC`, matching `main.tex:757, 780–782`) and that the symmetric cipher is
  one-time IND-CPA secure (`SymCipher.IsOneTimeINDCPA`).
- **Empirical and systems sections (no formal theorems)**:
  Sections 5.4 (Android/Rust/BLS12-381 implementation), 6.3 (qualitative discussion of Sybil
  mitigations for time synchronization), and 7 (microbenchmarks and network simulations) present
  empirical measurements and systems engineering rather than formal theorems.

## Formalization Notes

- **Typographical clarification in `FS-ANON` Step 6**: In the preprint (`main.tex:731–732`), Step 6
  of the `FS-ANON` definition writes `sk'_1 ← FS.Update(sk'_1)`; the formalization uses the
  intended `sk'_1 ← FS.Update(sk_1)`.
- **Multi-message flooding `RM\bar{L}` formalization (`RMLHybrid.lean`, `RMLPrivacy.lean`)**:
  The preprint (`main.tex:696–708`) argues informally that key-privacy (`FS-ANON`) yields
  `RM\bar{L}` receiver-message unlinkability for implicit-addressing flooding. Our formalization
  models multi-user broadcast flooding (`fosamFloodProto`), proves the concrete `2q`-term hybrid
  advantage bound (`advantage_fosamFloodProto_le_sum_prHIDCPA`), certifies uniform strict oracle
  PPT of the hybrid reductions (`isPPT_rmlHybridToPRHIDAdv`), and derives asymptotic Kuhn privacy
  (`fosamFloodProto_satisfies_rml`, `SatisfiesPrivacyNotion`) for fixed `(D, tChal, tBreak, U, q)`
  with `tChal < tBreak ≤ totalEpochs D`.
