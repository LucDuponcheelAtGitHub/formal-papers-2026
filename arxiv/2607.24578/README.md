# Communication Security via Temporal Dependency (`arXiv:2607.24578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`).

### 1. Normalization Factor $\frac{2^N}{2^N - 1}$ in Bob's Full-Rank Decoding-Time PMF and Block Asynchronization Probability (Section IV, Theorems 1 and 2; Appendices A and D)

- **Compiled Location**:
  - Section IV, Theorem 1 (Bob's full-rank decoding-time PMF) and Appendix A (proof of Theorem 1):
    $$\mathrm{F}_1(M, N) = \frac{2^{-(M-2)N - 1}}{2^N - 1}.$$
  - Section IV, Theorem 2 (block asynchronization probability) and Appendix D (derivation of asynchronization probability):
    $$\mathrm{f}_{\mathrm{B}, M}(T, M) = 2^{-(M-1)N} \Phi(M-1, N, N-1) \binom{T-1}{M-1} \mathrm{P}_{\mathrm{B}}^{M-1}(1 - \mathrm{P}_{\mathrm{B}})^{T-M} \mathrm{P}_{\mathrm{B}} \frac{2^N - 2^{N-1}}{2^N - 1}.$$
- **Note**:
  In Section II, each RLNC packet transmitted by Alice uses an independent coding vector $\mathbf{a}_t \in \mathbb{F}_2^N$ whose coordinates are i.i.d. $\mathrm{Bern}(0.5)$ random variables, so $\mathbf{a}_t$ is uniformly distributed over all $2^N$ vectors in $\mathbb{F}_2^N$ (including the zero vector with probability $2^{-N}$). Given that Bob's cumulative decoding matrix $\mathbf{B}_{T-1}$ has rank $N - 1$, its row space $\mathrm{row}(\mathbf{B}_{T-1})$ has cardinality $2^{N-1}$, leaving $2^N - 2^{N-1} = 2^{N-1}$ innovative vectors in $\mathbb{F}_2^N \setminus \mathrm{row}(\mathbf{B}_{T-1})$. Under uniform sampling from $\mathbb{F}_2^N$, the transition probability to rank $N$ is therefore
  $$\frac{2^N - 2^{N-1}}{2^N} = \frac{1}{2},$$
  rather than $\frac{2^N - 2^{N-1}}{2^N - 1} = \frac{2^{N-1}}{2^N - 1}$ (which would only arise if the all-zero coding vector were excluded).
  Consequently, both printed expressions `bobAckTimePdfPaper` and `asyncProbPaper` exceed the exact probabilities `bobAckTimePmf` and `asyncProbExact` by the constant factor $\frac{2^N}{2^N - 1} > 1$ for every $N \ge 1$. In particular, for every $N \ge 1$ and $\mathrm{P}_{\mathrm{B}} \in (0, 1]$,
  $$\sum_{T=N}^\infty \mathrm{f}_{\mathrm{B}}^{\mathrm{paper}}(T) = \frac{2^N}{2^N - 1} > 1,$$
  and at $\mathrm{P}_{\mathrm{E}} = 0$ (or for sufficiently small positive $\mathrm{P}_{\mathrm{E}}$), $\mathrm{P}_{\mathrm{asy}}^{\mathrm{paper}} > 1$.
- **Formalized Counterexamples & Adjusted formulations**:
  - `bobAckTimePdfPaper_eq_mul_exact`, `tsum_bobAckTimePdfPaper`, `one_lt_tsum_bobAckTimePdfPaper`, and `bobAckTimePdfPaper_ne_bobAckTimePmf_colocated` (`Papers/arxiv-2607.24578/RankFunctions.lean`, `Papers/arxiv-2607.24578/AsynchronizationAnalysis.lean`) establish the exact scaling $\mathrm{f}_{\mathrm{B}}^{\mathrm{paper}}(T) = \frac{2^N}{2^N - 1}\mathrm{f}_{\mathrm{B}}^{\mathrm{exact}}(T)$, prove $\sum_{T=0}^\infty \mathrm{f}_{\mathrm{B}}^{\mathrm{paper}}(T) = \frac{2^N}{2^N - 1} > 1$, exhibit a concrete co-located Rayleigh fading counterexample at $N = 2, T = 2$, and prove unit normalization $\sum_{T=0}^\infty \mathrm{f}_{\mathrm{B}}^{\mathrm{exact}}(T) = 1$ (`tsum_bobAckTimePmf`) and exact first-passage identity (`toReal_bobSlotPMF_first_fullRank`).
  - `asyncProbPaper_eq_mul_exact`, `asyncProbPaper_zero`, `one_lt_asyncProbPaper_zero`, and `one_lt_asyncProbPaper_rayleigh_counterexample` (`Papers/arxiv-2607.24578/RankFunctions.lean`, `Papers/arxiv-2607.24578/AsynchronizationAnalysis.lean`) prove $\mathrm{P}_{\mathrm{asy}}^{\mathrm{paper}} = \frac{2^N}{2^N - 1}\mathrm{P}_{\mathrm{asy}}^{\mathrm{exact}}$, show $\mathrm{P}_{\mathrm{asy}}^{\mathrm{paper}} > 1$ both at $\mathrm{P}_{\mathrm{E}} = 0$ and at strictly positive co-located Rayleigh fading parameters, and prove $\mathrm{P}_{\mathrm{asy}}^{\mathrm{exact}} \in [0, 1]$ (`asyncProbExact_nonneg`, `asyncProbExact_le_one`), matching the stochastic joint block model (`blockProb_bobDecodeEvent_and_notMem_eveRowSpace` in `AsynchronizationProbability.lean` and `tsum_fAck_mul_blockProb_eq_asyncProbExact` in `AsynchronizationExpectation.lean`).

### 2. Constant $1.6$ Approximation in Place of the Finite Full-Rank Overhead $\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}$ (Section IV, Corollaries 1 and 2; Section V-B)

- **Compiled Location**:
  - Section IV, Corollary 1 (expected time to first asynchronization incidence):
    $$\tau_{\mathrm{asy}} = \frac{\tau_q}{\mathrm{P}_{\mathrm{asy}}}\left(\frac{N + 1.6}{\mathrm{P}_{\mathrm{B}}} + \mathbb{E}[T_{\mathrm{ack}}]\right).$$
  - Section IV, Corollary 2 (resynchronization computational complexity):
    $$\tau_{\mathrm{cmp}} = \binom{N}{D}\frac{D\,\mathrm{P}_{\mathrm{B}}\,\mathrm{P}_{\mathrm{asy}}\,C_{\mathrm{E}}^{-1}}{\tau_q\bigl(N + 1.6 + \mathrm{P}_{\mathrm{B}}\mathbb{E}\{T_{\mathrm{ack}}\}\bigr)}.$$
  - Section V-B (packet latency $\ell$ and block throughput $\eta$ definitions).
- **Note**:
  Under uniform $\mathbb{F}_2^N$ RLNC, the expected number of received packets needed for Bob's matrix to reach full rank $N$ is $\mathbb{E}[M_{\mathrm{full}}] = N + \delta_N$, where
  $$\delta_N = \sum_{k=1}^N \frac{1}{2^k - 1}.$$
  Its limit as $N \to \infty$ is the Erdős–Borwein constant $E_{\mathrm{EB}} = \sum_{k=1}^\infty \frac{1}{2^k - 1} \approx 1.606695$. Replacing $\delta_N$ by the truncated decimal $1.6 = \frac{8}{5}$ is never exact for any finite block size $N \in \mathbb{N}$: since $2^k - 1$ is odd for all $k \ge 1$, the denominator of $\delta_N$ in lowest terms is odd, whereas $8/5$ has denominator $5$ only when $5 \mid (2^k - 1)$, and monotonically $\delta_7 \approx 1.5988 < 1.6 < 1.6027 \approx \delta_8$. Thus using $1.6$ overestimates $\tau_{\mathrm{asy}}$ and $\ell$ (and underestimates $\eta$) for $N \le 7$, and underestimates $\tau_{\mathrm{asy}}$ and $\ell$ (and overestimates $\eta$) for $N \ge 8$.
- **Formalized Counterexamples & Adjusted formulations**:
  - `erdosBorweinConst_bounds`, `erdosBorweinPartial_lt_eight_fifths_of_le`, `eight_fifths_lt_erdosBorweinPartial_of_ge`, `erdosBorweinPartial_ne_eight_fifths`, `tauAsyExact_lt_tauAsyPaper_of_le`, `tauAsyPaper_lt_tauAsyExact_of_ge`, and `tauAsyExact_ne_tauAsyPaper` (`Papers/arxiv-2607.24578/RenewalComplexity.lean`) establish $1.602 < E_{\mathrm{EB}} < 1.607$, prove $\delta_N \neq 8/5$ for every $N \in \mathbb{N}$, and compare `tauAsyExact` against `tauAsyPaper` across both regimes $N \le 7$ and $N \ge 8$.
  - `packetLatencyExact_lt_packetLatencyPaper_of_le`, `packetLatencyPaper_lt_packetLatencyExact_of_ge`, `blockThroughputPaper_lt_blockThroughputExact_of_le`, and `blockThroughputExact_lt_blockThroughputPaper_of_ge` (`Papers/arxiv-2607.24578/DesignOptimization.lean`) establish the corresponding exact inequalities for packet latency and block throughput.

## Source & Attribution

- **Title**: *Communication Security via Temporal Dependency*
- **Author(s)**: Mohsen Abedi, Ahmed Badawy, Amr Mohamed
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.24578 (`arXiv:2607.24578v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, constructions, theorems, corollaries, appendices, and optimization formulations in `arXiv:2607.24578v1` (Sections II–VI and Appendices A–D). Numerical Monte Carlo simulation plots in Section VI and commented-out draft passages are outside the theorem scope; key analytical benchmark evaluations (such as the $N = 120, D = 20, C_{\mathrm{E}} = 10^{12}$ brute-force search time bound and worst-case eavesdropper outage caps) are formalized directly.

## Module Map

### `PaperLib` Reusable Prerequisite

| Module | Description |
|:--- |:--- |
| `PaperLib/LinearAlgebra/FiniteDimensional/RowSpaceCount.lean` | Exact cardinality formulas over finite fields $\mathbb{F}_q$ for prescribed-row-space matrices, vertical row extensions, prescribed row-subset rank strata, and nonzero-vector incidence/avoidance (`Matrix.natCard_rank_eq_and_submatrix_rank_eq`, `Matrix.natCard_rank_eq_and_notMem_range_vecMulLinear`). |

### `Papers/arxiv-2607.24578` Modules

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.24578.lean` | All | Top-level module re-exporting all 14 paper modules. |
| `Papers/arxiv-2607.24578/PacketInsertion.lean` | Sections II, III-A | RLNC encoding (`rlncPacket`), square/rectangular full-rank recovery (`rlncDecode`), rank-deficiency non-identifiability, weight-$D$ synchronization state shell, and dummy-packet insertion bijection (`insertDummy`, `extractData`, `extractDummy`, `insertDummyEquiv`). |
| `Papers/arxiv-2607.24578/SecretSharing.lean` | Section III-B | $(D, D)$-threshold dummy-packet secret sharing (`mkDummyShares`, `secretSharePMF`, `combineShares`), zero-padded linear shares, perfect subset secrecy (`map_secretSharePMF_proper_subset`), $n$-bit Shannon entropy per share, and block subset uniformity. |
| `Papers/arxiv-2607.24578/StateChaining.lean` | Section III-C | Row-space synchronization recovery (`eveRowSpaceNextState`), kernel dual separation (`exists_mulVec_eq_zero_and_dotProduct_eq_one`), statistical independence of Eve's coded observation from the next state when $\mathbf{s} \notin \mathrm{row}(\mathbf{E})$, multi-block state chaining (`bobChainedState`, `eveChainedState`), and concrete $N = 4, D = 2, n = 6$ benchmark verification. |
| `Papers/arxiv-2607.24578/RayleighOutage.lean` | Section V-A | Point-to-point Rayleigh fading SINR (`channelSINR`, `powerSINR`) with independent data and intentional-interference channels (`rayleighPairMeasure`) and closed-form outage-based packet success probability (`packetSuccessGeneral`, `measureReal_rayleighPairMeasure_channelSINR`). |
| `Papers/arxiv-2607.24578/IntentionalInterference.lean` | Sections V-A, V-D, VI | Co-located transmit-antenna simplification (`packetSuccessColocated`), monotonicity in $P, \Omega, \alpha$, infinite-channel-gain worst-case eavesdropper upper bound $\mathrm{P}_{\mathrm{E}}^{\infty}(\alpha, R_t) = \frac{\alpha}{\alpha + \nu(R_t)(1 - \alpha)}$ (`packetSuccessEveWorstCase`), and Section VI rate/outage benchmarks. |
| `Papers/arxiv-2607.24578/RankFunctions.lean` | Sections IV–V, Apps. B–C | Closed-form rank-enumeration helpers $\Phi, \Psi, \Theta$ (`rankCountPhi`, `rankProbPsi`, `submatrixRankTheta`), Bob's exact vs. printed decoding-time distributions, conditional and unconditional asynchronization series (`condAsyncProb`, `asyncProbExact`, `asyncProbPaper`), Erdős–Borwein overhead $\delta_N$, and performance metrics. |
| `Papers/arxiv-2607.24578/BobDecodingTime.lean` | Section IV (Thm. 1), Apps. A–B | Full-rank matrix factorization $B = C D$ over $\mathbb{F}_2$, $\mathrm{GL}_r(\mathbb{F}_2)$ gauge-fiber cardinality, $T$-slot Bernoulli RLNC process (`bobSlotPMF`), and exact first-passage full-rank PMF (`toReal_bobSlotPMF_first_fullRank`). |
| `Papers/arxiv-2607.24578/AsynchronizationSeries.lean` | Section IV (Thms. 1–2, Cor. 1), Apps. B–D | Sharp $[0, 1]$ bounds, zero-reception lower bound $(1 - P_{\mathrm{E}})^{T'}$, endpoint evaluations at $P_{\mathrm{E}} \in \{0, 1\}$, strict positivity of `condAsyncProb`, geometric tail bound `sum_bobJointRankPmf_le_geom`, unit normalization `hasSum_bobJointRankPmf`, and coupon-collector diagonal rank-hitting first moment `hasSum_mul_rankProbPsi_diag`. |
| `Papers/arxiv-2607.24578/BlockProbabilitySpace.lean` | Section IV (Thm. 2), App. D | Joint $T'$-slot Bernoulli/uniform-$\mathbb{F}_2^N$ block probability space (`blockProb`), cumulative row spaces (`bobRowSpace`, `eveRowSpace`), Bernoulli-splitting and rank-counting helpers, Bob's marginal decoding probability (`blockProb_bobDecodeEvent`), and `bobJointRankPmf_pos`. |
| `Papers/arxiv-2607.24578/AsynchronizationProbability.lean` | Section IV (Thm. 2), App. D | Exact Appendix D joint block asynchronization factorization (`blockProb_bobDecodeEvent_and_notMem_eveRowSpace`), weight-$D$ corollary, conditional probability identity (`condProb_notMem_eveRowSpace_eq_condAsyncProb`), and disjointness sum across $(T, M)$ (`blockProb_exists_bobDecodeEvent_and_notMem_eveRowSpace`). |
| `Papers/arxiv-2607.24578/AsynchronizationAnalysis.lean` | Section IV (Thms. 1–2) | Unit normalization of `bobAckTimePmf` and `aliceStopDist`, $[0, 1]$ bounds, boundary values, strict positivity (`asyncProbExact_pos`), deterministic ACK specialization, Bernoulli-coupling antitonicity (`antitoneOn_asyncProbExact`), Weierstrass $M$-test joint continuity (`continuousOn_asyncProbExact`), and scaling-factor formalization notes witnesses. |
| `Papers/arxiv-2607.24578/AsynchronizationExpectation.lean` | Section IV (Thms. 1–2, Cor. 1), Sec. V-B | Shifted negative-binomial first moment (`hasSum_mul_negBinom`), Bob's exact decoding-time expectation $\mathbb{E}[T] = (N + \delta_N)/P_{\mathrm{B}}$ (`tsum_mul_bobAckTimePmf`), convolution mean additivity (`tsum_mul_aliceStopDist_bobAckTimePmf`), and `blockProb`-to-`asyncProbExact` and joint block PMF normalization bridges (`tsum_fAck_mul_blockProb_eq_asyncProbExact`, `hasSum_delay_rank_blockProb_one`). |
| `Papers/arxiv-2607.24578/RenewalComplexity.lean` | Section IV (Cors. 1–2), Sec. VI | Abstract geometric renewal Wald identity (`integral_elapsedTimeToFirstAsyncReal_eq_div`), genuine i.i.d. RLNC multi-block product space (`rlncBlockPMF`, `rlncMultiBlockMeasure`) proving Corollary 1 (`integral_elapsedTimeToFirstAsyncReal_rlncMultiBlock_eq_tauAsyExact`), Erdős–Borwein bounds (`erdosBorweinConst_bounds`), disproof of $\delta_N = 1.6$, and brute-force complexity $\tau_{\mathrm{cmp}}$ (`resyncSearchTime_gpu_benchmark`). |
| `Papers/arxiv-2607.24578/DesignOptimization.lean` | Sections V-B, V-C, V-D, VI | Section V-B expectation bridges (`packetLatencyExact_eq_tau_mul_tsum_bobAckTimePmf`, `blockThroughputExact_eq_div_tau_mul_tsum_aliceStopDist`), metric trade-offs/surrogate comparisons, transmit-power optimization $\mathbb{P}_1$ (`PowerOptProblem`, `exists_isMinOn_p1_compact`, `p1_strong_eavesdropper_limitation`), intentional-interference optimization $\mathbb{P}_2$ (`InterferenceOptProblem`, `exists_isMinOn_p2_compact`, `tauAsyExact_le_p2TauAsyUpp`), and joint non-vacuity (`joint_intended_domain_nonvacuity`). |

## Statement Correspondence

| Paper Item (`arXiv:2607.24578v1`) | Lean 4 Declaration(s) in `Papers.arxiv_2607_24578` |
|:--- |:--- |
| Section II (RLNC packet encoding and Bob/Eve decoding equations) | `rlncPacket`, `rlncDecode`, `nonsing_inv_mul_recover`, `leftInverse_mul_recover`, `exists_ne_and_mul_eq_of_rank_lt` |
| Section III-A (dummy-packet insertion) | `card_weightShell_zmod_two`, `insertDummy`, `extractData`, `extractDummy`, `insertDummyEquiv`, `rlncPacket_insertDummy_self` |
| Section III-B (dummy-packet secret sharing and entropy) | `mkDummyShares`, `secretSharePMF`, `combineShares`, `combineShares_mkDummyShares`, `map_secretSharePMF_proper_subset`, `pmfEntropyBase_map_secretSharePMF_row`, `map_insertedBlockPMF_of_not_subset` |
| Section III-C (asynchronization condition) | `eveRowSpaceNextState_eq_of_mem_range`, `exists_mulVec_eq_zero_and_dotProduct_eq_one`, `bind_insertedBlockPMF_joint_eq_prod`, `bobRecoverData_eq`, `eveResync_propagates` |
| Section IV, Theorem 1 (Bob's decoding-time PMF) & Apps. A–B | `toReal_bobSlotPMF_first_fullRank`, `tsum_bobAckTimePmf`, `tsum_mul_bobAckTimePmf`, `exists_fullRank_factorization`, `natCard_fullRank_factorization_fiber` |
| Section IV (Alice's stopping-time convolution distribution) | `aliceStopDist`, `tsum_aliceStopDist_bobAckTimePmf`, `tsum_mul_aliceStopDist_bobAckTimePmf` |
| Section IV, Theorem 2 (asynchronization probability) & Apps. C–D | `condAsyncProb`, `asyncProbExact`, `blockProb_bobDecodeEvent`, `blockProb_bobDecodeEvent_and_notMem_eveRowSpace`, `condProb_notMem_eveRowSpace_eq_condAsyncProb`, `tsum_fAck_mul_blockProb_eq_asyncProbExact`, `asyncProbExact_nonneg`, `asyncProbExact_le_one`, `asyncProbExact_pos`, `continuousOn_asyncProbExact`, `antitoneOn_asyncProbExact` |
| Section IV, Corollary 1 (expected time to first asynchronization) | `lintegral_elapsedTimeToFirstAsync_wald`, `integral_elapsedTimeToFirstAsyncReal_eq_div`, `rlncMultiBlockMeasure`, `integral_elapsedTimeToFirstAsyncReal_rlncMultiBlock_eq_tauAsyExact` |
| Section IV, Corollary 2 (brute-force resynchronization computational time) | `resyncSearchTime`, `resyncSearchTime_div_tauAsyExact`, `strictMono_tauCmpExact_pAsy`, `strictMonoOn_tauCmpExact_dummy`, `resyncSearchTime_gpu_benchmark` |
| Section V-A (Rayleigh fading SINR and outage probability) | `channelSINR`, `packetSuccessGeneral`, `measureReal_rayleighPairMeasure_channelSINR`, `packetSuccessColocated`, `packetSuccessGeneral_same_gain` |
| Section V-B ($\ell, \eta, \epsilon$) | `packetLatencyExact_eq_tau_mul_tsum_bobAckTimePmf`, `blockThroughputExact_eq_div_tau_mul_tsum_aliceStopDist`, `blockThroughputExact_mul_latency_add_ack`, `interpretationUncertainty_pos` |
| Section V-C, Problem $\mathbb{P}_1$ (transmit power optimization) | `PowerOptProblem`, `p1Feasible`, `p1OptimalValue`, `exists_isMinOn_p1_compact`, `p1_strong_eavesdropper_limitation` |
| Section V-D, Problem $\mathbb{P}_2$ (intentional-interference optimization and worst-case eavesdropper bound) | `InterferenceOptProblem`, `p2Feasible`, `p2OptimalValue`, `exists_isMinOn_p2_compact`, `packetSuccessColocated_le_eveWorstCase`, `tauAsyExact_le_p2TauAsyUpp` |
