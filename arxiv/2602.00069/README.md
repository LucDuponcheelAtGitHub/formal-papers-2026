# Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks (`arXiv:2602.00069`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ailsa Robertson, Christian Schaffner, and Sebastian R. Verschoor,
*Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks*
(`arXiv:2602.00069`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks*
- **Author(s)**: Ailsa Robertson, Christian Schaffner, Sebastian R. Verschoor
- **Copyright**: Copyright © 2026 Ailsa Robertson, Christian Schaffner, Sebastian R. Verschoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00069 (`arXiv:2602.00069v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All public declarations live in `namespace Papers.arxiv_2602_00069` and are exported via
[Papers/arxiv_2602_00069.lean](Papers/arxiv_2602_00069/):

- [AMD.lean](Papers/arxiv_2602_00069/AMD.lean): `δ`-AMD codes (`defn:amd-code`), Construction 1 (`const:encode`, polynomial CDFPW AMD code), and the `((d + 1) / |F|)`-AMD security proof.
- [SecretSharing.lean](Papers/arxiv_2602_00069/SecretSharing.lean): secret-sharing schemes, `(m + 1)`-out-of-`(m + 1)` additive secret sharing, Construction 2 (`constr:robust-share`), `Ind-SSS` (`alg:ind-sss`), `Shift-Robust-SSS` (`fig:shiftsss`), and Lemma 2 (`lem:shift-sss`).
- [QuantumPrivacy.lean](Papers/arxiv_2602_00069/QuantumPrivacy.lean): `ε`-privacy and collective `ε`-privacy against quantum side information (`def:statprivacyqsideinfo`, `def:collectivestatprivacyqsideinfo`), Lemma 1 (`lem:nQKDsystems`), and the POVM distinguishing bound.
- [RelayProtocol.lean](Papers/arxiv_2602_00069/RelayProtocol.lean): multipath trusted-repeater relay protocol (`alg:protocol`), key-difference coordinates and path-telescoping identity, adaptive adversaries with quantum side information, formal security games `Ind-Relay` (`alg:ind-relay`) and `Forge-Relay` (`fig:int-relay`), and Game Hop 1 (`eq:ind-sss-g1`, `eq:int-hop1`).
- [GameHop2.lean](Papers/arxiv_2602_00069/GameHop2.lean): lazy key-sampling oracle simulator and Game Hop 2 black-box reductions (`alg:ind-reduction`, `alg:integrity-reduction`).
- [SecurityProofs.lean](Papers/arxiv_2602_00069/SecurityProofs.lean): Confidentiality (`thm:conf`, `thm:relay`), Integrity (`thm:integrity`, `thm:gamehop`), counterexample for qualified adversaries, complete end-to-end instantiation, and concrete 3-path `ZMod 5` witness.
- [SECOQCAttack.lean](Papers/arxiv_2602_00069/SECOQCAttack.lean): Appendix A forgery attack against the Salvail et al. / SECOQC multipath relaying protocol (`sec:disproof`).

## Results Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2602_00069.*`) | Module |
|---|---|---|
| Definition 1 (Sec. 2.1, L440) & Additive SSS (L467) | `SecretSharingScheme`, `additiveSSS`, `additiveSSS_isPerfectlyConfidential`, `additiveSSS_isLinear` | `SecretSharing.lean` |
| Definition 2 (`defn:amd-code`, L550) | `AMDCode`, `AMDCode.IsDeltaAMD` | `AMD.lean` |
| Construction 1 (`const:encode`, L569) | `cdfpwAMDCode`, `cdfpwAMDCode_isDeltaAMD` | `AMD.lean` |
| Construction 2 (`constr:robust-share`, L589) | `robustSSS`, `robustSSS_isPerfectlyConfidential` | `SecretSharing.lean` |
| Definition 3 (`def:statprivacyqsideinfo`, L711) | `cqStateXE`, `IsEpsPrivate` | `QuantumPrivacy.lean` |
| Definition 4 (`def:collectivestatprivacyqsideinfo`, L747) | `IsCollectiveEpsPrivate`, `jointLinkState` | `QuantumPrivacy.lean` |
| Lemma 1 (`lem:nQKDsystems`, L760) | `lem_nQKDsystems`, `lem_nQKDsystems_fintype` | `QuantumPrivacy.lean` |
| Protocol (`alg:protocol`, L789) | `aliceEncrypt`, `relayStep`, `bobDecrypt`, `protocol_correct` | `RelayProtocol.lean` |
| Theorem 1 (`thm:conf`, L913) | `thm_relay_unqualified`, `thm_relay_collective_unqualified` | `SecurityProofs.lean` |
| Definition 5 (`defn:shift-robust`, L953) & `fig:shiftsss` (L1534) | `applyShiftVector`, `shiftRobustSSSGame`, `SecretSharingScheme.IsDeltaShiftRobust` | `SecretSharing.lean` |
| Lemma 2 (`lem:shift-sss`, L981) | `lem_shift_sss`, `lem_shift_sss_static` | `SecretSharing.lean` |
| Theorem 2 (`thm:integrity`, L1016) | `thm_gamehop`, `thm_gamehop_collective` | `SecurityProofs.lean` |
| Appendix A (`sec:disproof`, L1165) | `wegmanCarterMAC`, `secoqc_attack_recovered_output`, `secoqc_attack_corrupted_path_accepted`, `secoqc_attack_honest_path_rejected` | `SECOQCAttack.lean` |
| `Ind-SSS` (`alg:ind-sss`, `eq:ind-sss`, L1330–1356) | `indSSSGame`, `indSSS_succProbability_eq_half_of_unqualified`, `indSSS_succProbability_le_half`, `indSSS_counterexample_qualified` | `SecretSharing.lean` |
| `Ind-Relay` (`alg:ind-relay`, L1358) & Hop 1 (`eq:ind-sss-g1`, L1434) | `indRelayWinProb`, `indRelayGameUniform`, `indRelay_hop1_le` | `RelayProtocol.lean` |
| Theorem 3 (`thm:relay`, L1414) | `thm_relay_unqualified`, `thm_relay_le`, `thm_relay_counterexample_qualified` | `SecurityProofs.lean` |
| Confidentiality reduction (`alg:ind-reduction`, `eq:ind-sss-g2`, L1456–1509) | `simRelayHandler`, `indReduction`, `indRelayGameUniform_eq_indSSS`, `indReduction_isUnqualified` | `GameHop2.lean` |
| `Forge-Relay` (`fig:int-relay`, L1573) & Hop 1 (`eq:int-hop1`, L1642) | `forgeRelayWinProb`, `forgeRelayGameUniform`, `forgeRelay_hop1_le` | `RelayProtocol.lean` |
| Theorem 4 (`thm:gamehop`, L1624) | `thm_gamehop`, `protocol_confidentiality_and_integrity` | `SecurityProofs.lean` |
| Integrity reduction (`alg:integrity-reduction`, `eq:int-hop2`, L1669–1735) | `integrityReduction`, `forgeRelayGameUniform_eq_shiftRobustSSS` | `GameHop2.lean` |
| Concrete witnesses (`fig:protocol_simple`, L1037) | `cdfpwAMDCode_zmod5_witness`, `robustSSS_zmod5_witness`, `secoqc_attack_witness`, `protocol_3path_zmod5_witness` | `AMD`, `SecretSharing`, `SECOQCAttack`, `SecurityProofs` |

## Formalization Notes

1. **Unqualified-adversary condition in `eq:ind-sss` and `thm:relay` (`main.tex:1330, 1419`, `arXiv:2602.00069`)**:
   Both `alg:ind-sss` (`main.tex:1348`) and `alg:ind-relay` (`main.tex:1378`) output `1` only when
   `b = b'` *and* the corrupted set `T` is unqualified. While the surrounding text
   (`main.tex:695, 1322`) and Theorem 1 (`thm:conf`, `main.tex:920`) restrict to unqualified
   adversaries, the formal equations in `eq:ind-sss` (`main.tex:1330`) and `thm:relay`
   (`main.tex:1419`) quantify over all adversaries `A`. For an unrestricted adversary that corrupts
   a qualified set of shares or paths, the winning probability is forced to `0`, giving
   `|0 - 1/2| = 1/2` (which exceeds `0` in `eq:ind-sss` and exceeds `n ℓ ε` in `thm:relay`
   whenever `n ℓ ε < 1/2`). We formalize:
   - explicit counterexamples `Papers.arxiv_2602_00069.indSSS_counterexample_qualified` and
     `Papers.arxiv_2602_00069.thm_relay_counterexample_qualified` achieving winning probability
     `0`;
   - sharp two-sided equalities/bounds for unqualified adversaries:
     `Papers.arxiv_2602_00069.indSSS_succProbability_eq_half_of_unqualified`
     (`Pr[Ind-SSS = 1] = 1/2`) and `Papers.arxiv_2602_00069.thm_relay_unqualified`
     (`|Pr[Ind-Relay = 1] - 1/2| ≤ n ℓ ε`);
   - unconditional one-sided upper bounds valid for *all* adversaries:
     `Papers.arxiv_2602_00069.indSSS_succProbability_le_half` (`Pr[Ind-SSS = 1] ≤ 1/2`) and
     `Papers.arxiv_2602_00069.thm_relay_le` (`Pr[Ind-Relay = 1] ≤ 1/2 + n ℓ ε`).

2. **Branch condition in `alg:ind-reduction` (`main.tex:1477`, `arXiv:2602.00069`) and caption in `alg:integrity-reduction` (`main.tex:1670`)**:
   In `alg:ind-reduction`, `main.tex:1477` writes `\If{$i \in T$}` immediately above the comment
   `Return random ciphertext on uncorrupted paths` (opposite to the `\Else` branch
   `Re-encrypt with keys computed at corruption` and `main.tex:1490`); `simRelayHandler` implements
   the intended `i ∉ T` branch. Similarly, the caption of `alg:integrity-reduction`
   (`main.tex:1670`) writes `\oIndSSS{} adversary` whereas the proof (`main.tex:1646, 1732`) and
   body construct a `Shift-Robust-SSS` adversary (`integrityReduction`).

3. **Multi-link QKD independence vs. arbitrary collective states**:
   Lemma 1 (`lem:nQKDsystems`, formalized as `Papers.arxiv_2602_00069.lem_nQKDsystems` and
   `Papers.arxiv_2602_00069.lem_nQKDsystems_fintype`) formalizes the proof sketch's independence
   assumption across individual QKD links via product key distributions (`PMF.pi`) and
   tensor-product conditional quantum states (`jointLinkState`). The collective security theorems
   `Papers.arxiv_2602_00069.thm_relay_collective_unqualified` and
   `Papers.arxiv_2602_00069.thm_gamehop_collective` hold more generally for arbitrary collectively
   `εTotal`-private classical-quantum states without requiring link independence.

## Upstream Reuse

The formalization directly builds on upstream declarations from `Mathlib`, `Cslib`, and
`CslibFrontier`, including:
- `Cslib.Crypto.Protocols.SecretSharing.AccessStructure`, `additiveAccessStructure`,
  `additiveShare`, `additiveUniform_viewDist_eq`;
- `Cslib.Crypto.Game`;
- `Cslib.OracleComp`, `OracleSpec.sum` (`⊕ₒ`), `OracleComp.sumHandler`,
  `OracleComp.run_interpret_invariant`, `OracleComp.run_interpret_simulation_of_invariant`,
  `OracleComp.run_interpret_run_interpret`;
- `Cslib.Quantum.IsDensityMatrix`, `traceDistance`, `classicalQuantumState`,
  `partialTraceRight_classicalQuantumState`, `traceDistance_densityConj`,
  `traceDistance_triangle`, `POVM`, `POVM.abs_sum_densityProb_sub_le_traceDistance`;
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`,
  `Cslib.Probability.PMF.pi_bind_update`, `Cslib.Probability.PMF.pi_bind_update_pair`.
