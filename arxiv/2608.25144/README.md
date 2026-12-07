# CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmytro Diikun's paper *"CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation"* (`arXiv:2608.25144`), proving all definitions, Lemma 1, Proposition 1, Theorems 1–3, and the constructive security/sharpness remarks (Remarks 2, 3, and 5) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation*
- **Author(s)**: Dmytro Diikun
- **Copyright**: Copyright © 2026 Dmytro Diikun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25144 (`arXiv:2608.25144v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2608_25144.lean` | Root re-export module for `Papers.arxiv_2608_25144` |
| `Papers/arxiv_2608_25144/Encoding.lean` | Escaped & TLV field encodings, Lemma 1 (`lem:inj`), Remark 2 sharpness & TLV, Appendix B 31/39-field composite `finalHash` records |
| `Papers/arxiv_2608_25144/Protocol.lean` | Two-stage anchors `h_1`, `h_2`, role-separated chained messages `m_A`, `m_B`, verifier `Vrfy*`, honest two-turn completeness, attestation `cdh = H(c \|\| H(pk))`, and collision extraction |
| `Papers/arxiv_2608_25144/AnchorBinding.lean` | Definition 1 (`def:bind`) and Theorem 1 (`thm:bind`) concrete, escaped, TLV, `Cslib.Crypto.collisionExperiment`, and keyed setup reductions |
| `Papers/arxiv_2608_25144/Inseparability.lean` | Definition 2 (`def:insep`), Theorem 2 (`thm:insep`), and Remark 3 (`rem:chain`) 1-query re-pasting attack when chaining is omitted |
| `Papers/arxiv_2608_25144/Provenance.lean` | Raw attestation soundness `Adv^{snd}_{Att}`, Definition 3 (`def:prov`), and Proposition 1 (`prop:prov`) |
| `Papers/arxiv_2608_25144/TamperEvidence.lean` | Definition 4 (`def:tamper`), Theorem 3 (`thm:tamper`), and Remark 5 (`rem:cover`) binding of the 39-field composite `finalHash` |
| `Papers/arxiv_2608_25144/AsymptoticPPT.lean` | Uniform strict PPT (`IsPPT`) and oracle-PPT (`IsOraclePPT`) versions of Theorems 1–3 directly consuming `Cslib.Crypto.HashFamily` and `Cslib.Crypto.WordSignatureScheme.EUFCMA` |
| `Papers/arxiv_2608_25144/Witnesses.lean` | Concrete, non-degenerate intended-domain joint non-vacuity witnesses for every main definition and theorem |

## Statement Map

Every numbered definition, lemma, proposition, theorem, and constructive remark in `main.tex` is formalized inside `namespace Papers.arxiv_2608_25144`:

| Paper item (`main.tex`) | Lean declaration(s) |
| --- | --- |
| §5.1 Escaped & TLV encoding (`L306–L322`) | `encodeEscaped`, `decodeEscaped`, `Admissible`, `encodeTLV`, `decodeTLV`, `encodeDomainTLV` |
| §5.2 Two-stage anchors `h_1`, `h_2` (`L323–L356`) | `anchor1`, `anchor2`, `anchor1Preimage_ver_sep`, `anchor1Preimage_inj`, `anchor2Preimage_inj`, `anchor2PreimageSep_inj` |
| §5.3 Chained messages `m_A`, `m_B` & §6 `Vrfy*` (`L357–L387`, `L488–L499`) | `msgA`, `msgB`, `msgA_ne_msgB`, `msgA_injective`, `msgB_injective`, `CoSignedRecord`, `vrfyStar`, `vrfyStar_honest` |
| §5.4 Attestation `cdh = H(c \|\| H(pk))` (`L388–L403`) | `clientDataHash`, `deviceTokenDigestA`, `deviceTokenDigestB`, `AttestationScheme`, `attVer`, `extractClientDataHashCollision_spec` |
| §5.6 & Appendix B 39-field `finalHash` (`L434–L487`, `L803–L864`) | `compositeSchemaSingle`, `compositeSchemaMutual`, `CompositeRecord`, `encodeCompositeRecord`, `encodeCompositeRecord_injective` |
| **Lemma 1** (`lem:inj`, `L502–L528`) | `decodeEscaped_encodeEscaped`, `encodeEscaped_injective_on_admissible`, `lemma1_encoding_injectivity` |
| **Remark 2** (`rem:domain`, `L530–L541`) | `escapeBytes_collision_outside_admissible`, `encodeEscaped_compound_collision_outside_admissible`, `decodeTLV_encodeTLV`, `encodeTLV_injective`, `encodeDomainTLV_injective` |
| **Definition 1** (`def:bind`, `L543–L548`) | `BindOutput`, `bindWins`, `anchorBindingExperiment`, `advBind`, `wordBindGame` |
| **Theorem 1** (`thm:bind`, `L550–L565`) | `theorem1_anchor_binding`, `theorem1_anchor_binding_escaped`, `theorem1_anchor_binding_tlv`, `theorem1_anchor_binding_cslib`, `theorem1_anchor_binding_withSetup`, `theorem1_anchor_binding_negligible`, `theorem1_word_anchor_binding_ppt` |
| **Definition 2** (`def:insep`, `L571–L584`) | `InsepQuery`, `InsepAdversary`, `insepSigner`, `insepExperiment`, `advInsep`, `wordInsepGame` |
| **Theorem 2** (`thm:insep`, `L586–L612`) | `isQueryBounded_insepToEufCma`, `theorem2_inseparability`, `theorem2_inseparability_negligible`, `theorem2_word_inseparability_ppt` |
| **Remark 3** (`rem:chain`, `L614–L620`) | `msgBNoChain`, `vrfyStarNoChain`, `insepExperimentNoChain`, `remark3_chaining_load_bearing` |
| **Definition 3** (`def:prov`, `L627–L635`) | `AttSoundOp`, `attSoundExperiment`, `advAttSound`, `ProvOp`, `provOracle`, `provExperiment`, `advProv` |
| **Proposition 1** (`prop:prov`, `L637–L655`) | `proposition1_provenance`, `proposition1_provenance_cslib`, `proposition1_provenance_negligible` |
| **Definition 4** (`def:tamper`, `L670–L676`) | `TamperQuery`, `TamperOutput`, `TamperAdversary`, `tamperSigner`, `tamperExperiment`, `advTamper`, `wordTamperGame` |
| **Theorem 3** (`thm:tamper`, `L678–L700`) | `isQueryBounded_tamperToEufCma`, `theorem3_tamper_evidence_withId`, `theorem3_tamper_evidence`, `theorem3_tamper_evidence_escaped`, `theorem3_tamper_evidence_tlv`, `theorem3_tamper_evidence_cslib`, `theorem3_tamper_evidence_negligible`, `theorem3_word_tamper_evidence_ppt` |
| **Remark 5** (`rem:cover`, `L702–L712`) | `compositeFinalHash`, `compositeBindingExperiment`, `remark5_composite_finalHash_binding` |

Remarks 1 (`rem:prod`, `L240–L248`) and 4 (`rem:root`, `L657–L663`) are scoping remarks describing the production hardware attestation soundness premise `Adv^{snd}_{Att}`, reflected directly in `AttestationScheme` and `proposition1_provenance`.

## Upstream Libraries Used

- **`CslibFrontier` (`Cslib.Crypto`, `Cslib.Probability`, `Turing.MultiTapeTM`)**: `Byte`, `FixedBytes`, `bytesToBitsBE`, `Game`, `Experiment`, `Signer`, `forgeExperiment`, `freshMessage`, `Signature.Scheme`, `WordSignatureScheme`, `WordSignatureScheme.EUFCMA`, `HashFamily`, `CollisionResistant`, `collisionExperiment`, `collisionGameFor`, `collisionGame`, `Negligible`, `ProbComp`, `ProbOracleComp`, `WordOracleComp`, `IsPPT`, `IsOraclePPT`, `ComputableInPolyTime`, and `Decoder`.
- **`Mathlib`**: `PMF` distribution theory and natural-number base-10 digit lemmas (`Mathlib.Data.Nat.Digits`).

## Verification

Built and checked against the pinned Lean `v4.36.0` toolchain with zero `sorry`s, zero linter violations, and only standard Lean axioms:

```bash
lake build
lake exe module-system Papers.arxiv_2608_25144
lake exe axioms --module Papers.arxiv_2608_25144
lake exe runLinter --no-build
```
