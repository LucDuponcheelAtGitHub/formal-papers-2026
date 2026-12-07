# Multi-Timescale Latent-Action DRL for Joint Optimization in Edge-Cloud Networks (`arXiv:2607.18288`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical system model, structural binary-variable lemmas, latency reformulation, two-timescale optimization decomposition, and DRL objective/action-space identities in *Multi-Timescale Latent-Action DRL for Joint Optimization in Edge-Cloud Networks* (`arXiv:2607.18288`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Multi-Timescale Latent-Action DRL for Joint Optimization in Edge-Cloud Networks*
- **Author(s)**: Vo Phi Son, Van-Dinh Nguyen, Ngoc Hung Nguyen, Trinh Van Chien, Symeon Chatzinotas
- **Copyright**: Copyright © 2026 Vo Phi Son, Van-Dinh Nguyen, Ngoc Hung Nguyen, Trinh Van Chien, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18288 (`arXiv:2607.18288v1`); arXiv:2607.18288
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, numbered lemmas, propositions, and analytical identities in Sections II–V.B of `main.tex` (`arXiv:2607.18288`):

- **System model & JSCP formulation (Sections II and III.A)**: multi-antenna wireless channels (`EuclideanSpace ℂ (Fin L)`), SNR and FDMA uplink rates, radio/fronthaul/backhaul transmission latencies, local/edge/cloud queuing and processing latencies, dynamic ES capacity sharing, monetary placement/operation/cloud costs, UE energy consumption, and the JSCP, L-SP, and S-SP feasible regions.
- **Structural lemmas & Proposition 1 (Sections III.B and III.C)**: binary implication logic, Table II truth-table exhaustion, Lemmas 1–3 (`LM_lemma1`–`LM_lemma3`), the coupled-to-decoupled latency reformulation (Proposition 1, `pro1`), single-node execution selection corollaries, strict tightening of $\mathscr{B}'[t]$ under Lemma 2, and exact feasibility equivalence between JSCP (with Lemmas 1–3) and the coupled L-SP/S-SP subproblems.
- **Latent-action DRL & metrics (Sections IV and V.B)**: PPO policy ratio, clipped surrogate objective properties, GAE recurrence and $\lambda \in \{0, 1\}$ specializations, full long-term action space cardinality $|\mathscr{A}_L| = 2^{D_{\mathrm{full}}}$, action mapping table size $K(K+1)N$, bijectivity of binary-to-scalar action indexing, discretized transmit power feasibility, two-timescale reward alignment ($R^L[t] = -\xi = \frac{1}{S}\sum_{s} R^s[t_s]$), and bounds on average resource utilization.
- **Intended-domain non-vacuity**: concrete non-degenerate finite HECC instances ($M = K = N = S = L = 2$) proving joint satisfiability of all JSCP, L-SP, S-SP, and Lemma 1–3 constraints under both ES–ES delegation and ES–CS cloud forwarding.

Empirical PyTorch DRL training runs, BARON branch-and-bound numerical experiments, and simulation plots in Section V are outside the scope of formal proof.

## Module Map & Source Correspondence

Entrypoint module: `Papers/arxiv_2607_18288.lean` (namespace `Papers.arxiv_2607_18288`).

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Sec. II.A (`eq:SNR`, `eq:Rm`, `eq:T_mk_radio`–`T_tot_ts`, L373–410) | `SystemModel` | `channelVec`, `channelVec_norm_sq`, `snr`, `uplinkRate`, `uplinkRate_of_unique_assoc`, `radioLatency`, `fronthaulLatency`, `backhaulLatency`, `totalTransLatency` |
| Sec. II.B (`eq:T_ue_cp`–`T_tot_cp`, L412–445) | `SystemModel` | `localProcLatency`, `edgeServiceRate`, `edgeServiceRate_pos`, `edgeServiceRate_le_max`, `edgeServiceRate_ge_div_max`, `queueDelay`, `edgeProcLatency`, `cloudServiceRate`, `cloudProcLatency`, `totalProcLatency` |
| Sec. II.C (`eq:deploy_cost`, L446–460) | `SystemModel` | `deployChange`, `servicePlacementCost`, `servicePlacementCost_install`, `servicePlacementCost_uninstall`, `servicePlacementCost_unchanged`, `totalMonetaryCost`, `totalMonetaryCost_nonneg`, `totalMonetaryCost_le` |
| Sec. II.D (L461–469) | `SystemModel` | `localEnergy`, `transEnergy`, `totalUserEnergy`, `totalUserEnergy_local`, `totalUserEnergy_offload` |
| Sec. III.A (`eq:Main`, `setb`–`setp`, L473–515) | `SystemModel` | `e2eLatency`, `avgE2ELatency`, `InFeasibleB`, `InFeasibleBPrime`, `InFeasiblePsi`, `InFeasibleP`, `JSCPFeasible`, `LSPFeasible`, `SSPFeasible` |
| Lemma 1 (`LM_lemma1`, `lemma1`, L523–528, L547–553) | `StructuralReformulation` | `lemma1_service_deployment_availability` |
| Lemma 2 (`LM_lemma2`, `lemma2`, L531–539, L554) | `StructuralReformulation` | `lemma2_association_constrained_delegation`, `lemma2_of_combined`, `lemma2_single_delegate_le_assoc` |
| Lemma 3 (`LM_lemma3`, `lemma3`, L540–544, L554) | `StructuralReformulation` | `lemma3_service_constrained_assistant_es` |
| Table II & Proof logic (`tab:true_table`, `proof_logic_simplify`, `proof_logic_simplify_2`, L571–609) | `StructuralReformulation` | `binary_le_iff_zero_imp`, `truth_table_valid_rows`, `binary_mul_three_eq_first_iff`, `binary_mul_eq_left_iff` |
| Proof displays (`proof_23a`–`proof_23b`, L613–634) | `StructuralReformulation` | `fronthaul_binary_sum_user_eq`, `fronthaul_binary_sum_eq`, `proof_23a_missing_sum_counterexample`, `backhaul_binary_sum_eq` |
| Proposition 1 (`pro1`, `eq_pro1`, L558–568) | `StructuralReformulation` | `proposition1_fronthaul_reform`, `proposition1_backhaul_reform`, `proposition1_total_proc_reform`, `proposition1_latency_reformulation`, `totalTransLatency_eq_reform`, `avgE2ELatency_eq_reform` |
| Sec. III.C (`eq:long-term`, `eq:short-term`, L638–658) | `StructuralReformulation` | `inFeasibleB_of_BPrime_and_lemma2`, `inFeasibleBPrime_and_lemma2_iff`, `lemma2_strictly_tighter_than_setb_cd`, `jscp_feasible_and_lemmas_iff_lsp_ssp` |
| Sec. IV.A (`eq:clip_objective`, `eq:total_loss_PPO`, L664–676) | `LatentActionDRL` | `ppoPolicyRatio`, `ppoPolicyRatio_eq_div`, `ppoClipSurrogate`, `ppoClipSurrogate_of_nonneg`, `ppoClipSurrogate_of_nonpos`, `tdError`, `gae`, `gae_zero_lambda`, `gae_succ_rec`, `gae_one_lambda_telescope`, `ppoTotalObjective` |
| Sec. IV.B (`eq:binary_to_scalar_index`, L678–722) | `LatentActionDRL` | `fullActionDim`, `longTermBinaryEquiv`, `card_longTermBinary_eq_two_pow`, `ActionTriplet`, `card_actionTriplet`, `binaryToScalarIndex`, `binaryToScalarIndex_lt`, `binaryToScalarIndex_bijective` |
| Sec. IV.C & V.B (`eq:reward_longterm`, L842–915, L996–1001) | `LatentActionDRL` | `discretizedPower`, `discretizedPower_inFeasibleP`, `longTermReward`, `shortTermReward`, `longTermReward_eq_neg_avgE2ELatency`, `longTermReward_eq_avg_shortTermReward`, `avgResourceUtilization`, `avgResourceUtilization_mem_Icc` |
| Joint non-vacuity witnesses | `NonVacuity` | `jscp_and_structural_lemmas_joint_nonvacuity`, `cloud_forwarding_and_local_exec_nonvacuity` |

## Formalization Notes

- **Omitted outer summation in intermediate display `proof_23a` (`main.tex:614–622`, `arXiv:2607.18288`)**: In the proof of Proposition 1, display `proof_23a` writes $\sum_{m \in \mathcal{M}} b_m^k[t] \sum_{k' \in \mathcal{K}\setminus\{k\}} b_m^{k,k'}[t] b_n^{k'}[t]$ on the left-hand side (`main.tex:616`) and $\sum_{k' \in \mathcal{K}\setminus\{k\}} b_m^{k,k'}[t]$ on the right-hand side (`main.tex:619`), omitting the outer $\sum_{m \in \mathcal{M}}$ that is present in Proposition 1's target identity `eq:T_kk_ts_reform` (`main.tex:562`). As verified by `Papers.arxiv_2607_18288.proof_23a_missing_sum_counterexample` on a feasible instance with $M = 2, K = 2, N = 1$ satisfying `InFeasibleB` and Lemmas 1–3, the literal right-hand side without $\sum_{m \in \mathcal{M}}$ can differ from the left-hand side. Restoring $\sum_{m \in \mathcal{M}}$ on the right-hand side (`Papers.arxiv_2607_18288.fronthaul_binary_sum_eq`), or applying the corresponding per-user identity (`Papers.arxiv_2607_18288.fronthaul_binary_sum_user_eq`) term-by-term, completes the proof of Proposition 1 (`Papers.arxiv_2607_18288.proposition1_fronthaul_reform`) identically.
