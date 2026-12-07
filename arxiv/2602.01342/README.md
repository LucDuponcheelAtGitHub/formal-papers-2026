# Adaptive Quantum-Safe Cryptography for 6G Vehicular Networks via Context-Aware Optimization (`arXiv:2602.01342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, and theoretical
guarantees of *Adaptive Quantum-Safe Cryptography for 6G Vehicular Networks via Context-Aware
Optimization* (`arXiv:2602.01342v1`). Every formalizable compiled mathematical claim in Sections
III–V and Appendix A of `main.tex` is formalized and proved without `sorry` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical trace-driven simulations and
runtime tables in Section VI (`sec:experiments`) are outside the theorem-proving scope.

## Source & Attribution

- **Title**: *Adaptive Quantum-Safe Cryptography for 6G Vehicular Networks via Context-Aware Optimization*
- **Author(s)**: Poushali Sengupta, Mayank Raikwar, Sabita Maharjan, Frank Eliassen, Yan Zhang
- **Copyright**: Copyright © 2026 Poushali Sengupta, Mayank Raikwar, Sabita Maharjan, Frank Eliassen, Yan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01342 (`arXiv:2602.01342v1`); DOI: https://doi.org/10.14722/futureg.2026.240099 (note: `main.tex` carries the pre-publication placeholder `10.14722/futureg.2026.23xxx`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2602_01342/Defs.lean`: message urgency classes (`UrgencyClass`, `UrgencyWeights`),
  intrinsic PQC cost vector (`IntrinsicCost`), extensible vehicular context (`VehicularContext`,
  with the 7 named features of eq. (2) plus arbitrary extra contextual features `Extra` such as
  visibility and ambient temperature, and embeddings `toCoreEuclidean : EuclideanSpace ℝ (Fin 7)`
  and `toEuclidean : EuclideanSpace ℝ (Fin (7 + k))`), multi-objective cost and latency model
  (`CostModel`, `ObjectiveWeights`, `ObjectiveVector`), Pareto dominance (`CostModel.ParetoDominates`,
  `CostModel.IsParetoOptimal`), APMOEA weighted loss (`CostModel.loss`), RL reward (`rlReward`), finite
  minimizers (`IsMinimizer`, `IsUniqueMinimizer`), loss separation (`HasLossGap`, `minLossGap`),
  maximal candidate latency (`maxLatency`), Lipschitz derivation under Assumption (A1)
  (`CostModel.lipschitzWith_latency`, `CostModel.lipschitzWith_loss`), and Pareto optimality of
  positively weighted minimizers (`CostModel.isParetoOptimal_of_isMinimizer`).
- `Papers/arxiv_2602_01342/DecisionStability.lean`: Theorem 5.1 (**Decision Stability**) and
  Lemma A.1 (**Robustness Under Small Prediction Error**), pairwise-difference Lipschitz refinement,
  compiling counterexamples to the literal factor-of-1 stability bound `K ε < Δ_min` and boundary
  equality `2 K ε = Δ_min`, and a 4-profile non-vacuity witness over `EuclideanSpace ℝ (Fin 2)`.
- `Papers/arxiv_2602_01342/LatencyBoundedness.lean`: Theorem 5.3 (**Latency Boundedness**),
  covering the literal eq. (7) bound at `X_t`, the one-step drifted latency bound at `X_{t+1}`
  from Appendix A, speed-and-SNR sensitivity bounds over `VehicularContext Extra`, an
  Assumption-(A1)-only speed/SNR derivation (`latency_bounded_of_lipschitz_speed_snr`), a
  necessity counterexample (`counterexample_unbounded_other_features`), uniform
  `Asymptotics.IsBigO` formulations, a multi-step drift bound, and a 4-profile non-vacuity witness
  on `VehicularContext (Fin 2 → ℝ)`.
- `Papers/arxiv_2602_01342/TransitionProtocol.lean`: Algorithm 2 (**Secure PQC Transition
  Protocol**), Figure 2, Table II, and Theorem 5.2 (**Monotonic Upgrade Security**) built on
  `Cslib.Crypto.WordSignatureScheme` (`EUFCMA`), `Cslib.Crypto.HashFamily` (`CollisionResistant`),
  `Cslib.Crypto.Negligible`, `Cslib.Probability.IsOraclePPT`, and
  `Turing.MultiTapeTM.ComputableInPolyTime`, together with the Figure 2 `ACK OK`-drop
  counterexample, the Two Generals' impossibility theorem for asynchronous message-dropping
  channels, and unconditional non-vacuity witnesses (`transition_policy_nonvacuity`,
  `two_generals_nonvacuity`, `figure2_honest_nonvacuity`).

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_01342` | Notes |
| :--- | :--- | :--- |
| Eq. (1)–(6), Algorithm 1 (`main.tex:639-933`) | `IntrinsicCost`, `VehicularContext`, `CostModel`, `CostModel.latency`, `CostModel.loss`, `rlReward`, `CostModel.isParetoOptimal_of_isMinimizer`, `CostModel.lipschitzWith_loss` | Uses Mathlib `LipschitzWith`, `EuclideanSpace ℝ (Fin (7 + k))`, and `Finset.sup'`/`Finset.inf'`. |
| Theorem 5.1: Decision Stability (`main.tex:889-892`, proof `1406-1435`) | `decision_stability_on_interval`, `decision_stability_of_drift_ball`, `decision_stability_one_step`, `counterexample_literal_decision_stability`, `decision_stability_nonvacuity` | Repaired sharp condition `2 K ε < Δ_min`; see Formalization Note 1. |
| Lemma A.1: Robustness Under Small Prediction Error (`main.tex:1489-1492`, proof `1495-1510`) | `robustness_under_small_prediction_error`, `robustness_under_small_prediction_error_minLossGap`, `robustness_under_pairwise_lipschitz`, `counterexample_literal_robustness`, `counterexample_boundary_equality` | Repaired sharp condition `2 K ε < Δ_min` (and factor-of-1 under pairwise-difference Lipschitzness); see Formalization Note 1. |
| Algorithm 2 & Theorem 5.2: Monotonic Upgrade Security (`main.tex:838-863, 925-927`, proof `1438-1464`) | `receiverChecks`, `senderAckChecks`, `receiverStep_monotonic`, `receiverChecks_false_of_lt`, `receiverChecks_false_of_replay`, `receiverChecks_false_of_ctx_mismatch`, `honest_upgrade_succeeds`, `monotonic_upgrade_no_downgrade_negligible`, `no_forged_ack_negligible`, `atomic_monotonic_upgrade_security`, `context_hash_collision_negligible`, `transition_policy_nonvacuity`, `figure2_ack_drop_desynchronizes`, `two_generals_no_sync_upgrade`, `two_generals_nonvacuity`, `figure2_honest_nonvacuity` | Full computational EUF-CMA reduction on `Cslib.Crypto.WordSignatureScheme` under atomic two-phase commit, plus Figure 2 / Two Generals' asynchronous analysis; see Formalization Note 2. |
| Theorem 5.3: Latency Boundedness (`main.tex:936-950`, proof `1465-1486`) | `abs_latency_sub_le_of_drift`, `latency_bounded_current`, `latency_bounded_next_step_drift`, `maxLatency_next_step_le`, `latency_bounded_speed_snr`, `latency_bounded_of_lipschitz_speed_snr`, `counterexample_unbounded_other_features`, `latency_excess_isBigO_drift`, `latency_excess_isBigO_speed_snr`, `latency_bounded_multi_step`, `latency_boundedness_nonvacuity` | Proves both literal eq. (7) at `X_t` and the one-step drifted bound at `X_{t+1}` from Appendix A; see Formalization Note 3. |

## Formalization Notes

1. **Factor-of-2 stability condition in Theorem 5.1 and Lemma A.1 (`main.tex:889-892, 1413-1431, 1489-1492`, `arXiv:2602.01342v1`):**
   Both Theorem 5.1 (**Decision Stability**) and Lemma A.1 (**Robustness Under Small Prediction
   Error**) state the stability condition as `K ε < Δ_min`, where `K` is the individual Lipschitz
   constant of `x ↦ L(a, x)` (`|L(a, X) - L(a, X')| ≤ K ‖X - X'‖`, `main.tex:1413`) and
   `Δ_min = min_{a ≠ b} |L_{t+1}(a) - L_{t+1}(b)|` (`main.tex:1421-1422`). Because the predicted
   loss of the true minimizer `a⋆` can increase by up to `K ε` while the predicted loss of a
   competing algorithm `b ≠ a⋆` can simultaneously decrease by up to `K ε`, the pairwise gap
   `L(b) - L(a⋆)` can shrink by up to `2 K ε`. Consequently, the literal inequality `K ε < Δ_min`
   does not prevent minimizer reversal when `(1/2) Δ_min ≤ K ε < Δ_min`.
   - **Counterexamples (standard Lean axioms):** On a strictly positive 2-action `CostModel`
     satisfying all standing assumptions (A1)–(A4) with `K = 1`, `Δ_min = 1`, and `ε = 3/4`
     (so `K ε = 3/4 < 1 = Δ_min`), `Papers.arxiv_2602_01342.counterexample_literal_robustness`
     shows that the unique minimizer of `L̂_{t+1}` is `1 ≠ 0 = a⋆`, and
     `Papers.arxiv_2602_01342.counterexample_literal_decision_stability` shows that APMOEA
     switches between `0` and `1` across a zero-drift (`δ = 0`) interval. At the boundary
     `2 K ε = Δ_min` (`ε = 1/2`), `Papers.arxiv_2602_01342.counterexample_boundary_equality`
     exhibits a tie `L̂(0) = L̂(1)` showing that strict inequality `2 K ε < Δ_min` is sharp.
   - **Sharp repair and interval formalization:** Replacing `K ε < Δ_min` by `2 K ε < Δ_min`
     preserves the full strict ordering of losses (`loss_lt_of_two_mul_lt_gap`) and recovers
     Lemma A.1 (`robustness_under_small_prediction_error`,
     `robustness_under_small_prediction_error_minLossGap`) and Theorem 5.1
     (`decision_stability_on_interval` when the true oracle minimizer is invariant on the interval,
     and `decision_stability_of_drift_ball` when the true context remains within radius `ρ` of a
     reference context `x₀` with `2 K (ρ + ε) < Δ_min(x₀)`). When the Lipschitz constant `K_diff`
     instead bounds pairwise loss differences `x ↦ L(b, x) - L(a, x)`, the factor-of-1 condition
     `K_diff ε < Δ_min` holds directly (`robustness_under_pairwise_lipschitz`).

2. **Atomic two-phase commit vs. asynchronous message dropping in Theorem 5.2 (`main.tex:622, 757-767, 838-863, 925-927, 1454-1464`, `arXiv:2602.01342v1`):**
   Algorithm 2 (`main.tex:856-861`) and Table II (`main.tex:907`) describe an atomic two-phase
   confirmation step in which both parties either commit `v_{t+1}` together or revert to `v_t`.
   Under this atomic two-phase commit semantics (`atomicTransitionStep`), Theorem 5.2 holds in full
   (`Papers.arxiv_2602_01342.atomic_monotonic_upgrade_security`): endpoints remain synchronized,
   neither endpoint can ever roll back below `v_t` even against an unbounded adversary
   (`receiverStep_monotonic`, `receiverChecks_false_of_lt`), and under EUF-CMA-secure
   `Cslib.Crypto.WordSignatureScheme` instances, any uniform strict oracle-PPT adversary has
   `Negligible` probability of inducing a transition to any `v < v_{t+1}`
   (`monotonic_upgrade_no_downgrade_negligible`) or forging a peer confirmation acknowledgment
   (`no_forged_ack_negligible`).
   - **Asynchronous message-drop counterexample (standard Lean axioms):** If instead endpoints
     execute the two-message local-update protocol drawn in Figure 2 (`main.tex:757-767`,
     `asyncFigure2Step`) over an unreliable asynchronous channel controlled by Table I's active
     network attacker who can drop messages (`main.tex:622`), forwarding `Propose` and dropping
     the signed `ACK OK` leaves the receiver at `v_{t+1}` and the sender at `v_t < v_{t+1}`
     (`Papers.arxiv_2602_01342.figure2_ack_drop_desynchronizes`). More generally,
     `Papers.arxiv_2602_01342.two_generals_no_sync_upgrade` proves the classical Two Generals'
     obstruction: no finite-round deterministic two-party message-passing protocol over a
     message-dropping channel can simultaneously guarantee upgrade liveness and zero endpoint
     desynchronization (jointly witnessed on a concrete 2-round protocol by
     `two_generals_nonvacuity`, alongside `figure2_honest_nonvacuity` witnessing
     `honest_upgrade_succeeds` and `figure2_ack_drop_desynchronizes`). Monotonicity
     (`asyncFigure2Step_monotonic`) and cryptographic no-downgrade security
     (`monotonic_upgrade_no_downgrade_negligible`) remain valid even in the asynchronous model.

3. **One-step drifted latency bound in Theorem 5.3 (`main.tex:885, 936-950, 1465-1486`, `arXiv:2602.01342v1`):**
   The displayed inequality in Theorem 5.3 (eq. (7), `main.tex:944-947`) and Appendix eq. (11)
   (`main.tex:1476-1480`) writes `T_lat(a_t, X_t)` on the left-hand side, which is already
   bounded by `max_{a ∈ A} T_lat(a, X_t)` (`latency_bounded_current`). The substantive drift
   step in the Appendix proof (`main.tex:1473`) bounds the next-step latency `T_lat(a_t, X_{t+1})`
   in terms of `max_{a ∈ A} T_lat(a, X_t)` plus a Lipschitz drift term derived from standing
   Assumption (A1) (`main.tex:885`, noting that continuity alone on an unbounded domain does not
   imply Lipschitzness without Assumption (A1)). Moreover, if only speed and SNR variations
   `|v_{t+1} - v_t| ≤ Δv` and `|γ_{t+1} - γ_t| ≤ Δγ` are bounded without constraining the
   remaining coordinates of `X_t`, even a `1`-Lipschitz latency model under Assumption (A1) can
   exceed `max_{a ∈ A} T_lat(a, X_t) + C (Δv + Δγ)` (`counterexample_unbounded_other_features`);
   accordingly, the `O(Δv + Δγ)` next-step theorems (`latency_bounded_speed_snr`,
   `latency_excess_isBigO_speed_snr`) assume speed-and-SNR sensitivity on `T_net`, while
   `latency_bounded_of_lipschitz_speed_snr` derives the same bound directly from Assumption (A1)
   when non-`(speed, snr)` context coordinates remain invariant. Both the literal inequality at
   `X_t` and the stronger one-step drifted bounds at `X_{t+1}` (under general metric drift `δ` and
   under speed-and-SNR sensitivity `Δv + Δγ`, including uniform `Asymptotics.IsBigO` statements)
   are formalized in `Papers/arxiv_2602_01342/LatencyBoundedness.lean`.
