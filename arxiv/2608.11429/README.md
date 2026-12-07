# On the Swapping Capacity of a Quantum Repeater (`arXiv:2608.11429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all analytical results (Sections III–V and the multiplexed-rate model of
Section VI-B) of Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, and Cory Nunn,
*"On the Swapping Capacity of a Quantum Repeater"*, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Swapping Capacity of a Quantum Repeater*
- **Author(s)**: Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn
- **Copyright & Government Work Notice**: Copyright © 2026 Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn (retained for co-authored contributions under CC BY 4.0). Source notice (`Final.tex`, line 88): *"Any mention of commercial products in this paper is for information only; it does not imply any recommendation or endorsement by NIST. U.S. Government work not protected by U.S. copyright."*
- **Source**: https://arxiv.org/abs/2608.11429 (`arXiv:2608.11429v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors, copyright holders, or NIST is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem in this formalization and its supporting `PaperLib` library modules
  depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No
  external axioms or unproved conjectures are assumed.
- **Formalized analytical content**:
  - **Section III** (Qubit noise, quantum memory, elementary links, noisy entanglement swapping,
    and end-to-end Bell-diagonal density matrices and fidelity).
  - **Section IV-B** (Unit-memory renewal-reward model, **Theorem 1** in both closed-form
    algebraic and measure-theoretic renewal-reward formulations, and large-holding-time /
    zero-delay limits).
  - **Section IV-C** (Multiple-memory four-dimensional perishable double-ended queue CTMC,
    conservativity, irreducibility, **Lemma 1**, **Theorem 2**, the fast-reset one-dimensional
    birth–death process and **Corollary 1**, and the repaired change-of-variables identity).
  - **Section V-A & V-B** (Total dephasing age, conditional waiting-time mixture probability
    density, expected age entropy formula, maximum end-to-end fidelity, and the repaired
    fidelity-to-age threshold equivalence).
  - **Section V-C** (Unified linear-fractional swapping rate, **Theorem 3** corner-point
    optimality for both unit-memory and fast-reset multiple-memory queues, optimal maximum holding
    times under strict fidelity constraints, and link-asymmetry characterization).
  - **Section V-D** (General time-dependent memory noise fidelity monotonicity, existence and
    uniqueness of optimal holding-time thresholds via the intermediate value theorem, end-to-end
    reduction to Theorem 3 on `e2eState`, and explicit Markovian depolarizing–dephasing and
    Gaussian dephasing rate-maximization instantiations).
  - **Section VI-B** (State-dependent arrival-rate formula for multiplexed optical channels and
    instantiation in the CTMC / birth–death framework).
- **Out of scope**: Numerical discrete-event simulation experiments and performance plots in
  Section VI (Figures 2–5) are empirical evaluations rather than mathematical theorems and are not
  replicated in Lean.
- **Source discrepancies**: Three minor statement discrepancies in `arXiv:2608.11429v1` are
  documented with compiling counterexamples and sharp repairs under
  [Formalization Notes](#formalization-notes) and `Papers/arxiv_2608_11429/Errata.lean`.

## Section-to-Module Map

| Paper section (`Final.tex`, `arXiv:2608.11429v1`) | Lean module | Headline declarations (`Papers.arxiv_2608_11429`) |
| :--- | :--- | :--- |
| Sec. III-A–E: Qubit noise, memory, links, swapping, E2E state & fidelity | `QuantumNoiseFidelity.lean` | `depolarizing1q`, `dephasing1q`, `bellDiagonalPsi_closed_under_noise_submonoid`, `linkState`, `isDensityMatrix_linkState`, `e2eState`, `e2eFidelityFormula`, `re_trace_e2eState`, `v02_markovian`, `w02_markovian`, `w02_gaussian` |
| Sec. IV-B: Unit-memory queues, Theorem 1, limiting regimes | `UnitMemoryRenewal.lean` | `unitMatchProb`, `unitExpectedCycleDuration`, `unitMemoryRate`, `theorem1_unitMemoryRate_eq`, `theorem1_unitMemoryRate_ae`, `theorem1_unitMemoryRate_expected`, `tendsto_unitMemoryRate_largeMHT`, `tendsto_unitMemoryRate_largeMHT_zeroDelay` |
| Sec. IV-C & VI-B: Multiple-memory CTMC, Lemma 1, Theorem 2, Corollary 1, multiplexing | `MultiMemoryCTMC.lean` | `repeaterCTMCGenerator`, `isMarkovGenerator_repeaterCTMCGenerator`, `isIrreducible_offDiagPart_repeaterCTMCGenerator`, `lemma1_ctmc_steady_state`, `theorem2_ctmc_throughput`, `corollary1_bdp_throughput`, `bdpThroughput_eq_tildeAlpha`, `muxArrivalRate` |
| Sec. V-A–B: Total dephasing age, waiting-time mixture PDF, fidelity threshold | `TotalAgeAndFidelity.lean` | `totalDephasingAge`, `totalAgeMax`, `randomAgeMixturePDF`, `map_randomAgeRV_cond_matchEvent`, `expectedTotalAge_eq_entropy_form`, `expectedTotalAge_pdf_eq_entropy_form`, `markovianE2EFidelity`, `ageThreshold`, `markovianE2EFidelity_ge_iff_le_ageThreshold` |
| Sec. V-C: Optimal maximum holding times, Theorem 3, symmetry | `OptimalHoldingTimes.lean` | `unifiedSwapRate`, `hasDerivAt_unifiedSwapRate_left`, `hasDerivAt_unifiedSwapRate_right`, `isMaxOn_unifiedSwapRate_box`, `theorem3_unitMemory_mht_optimal`, `theorem3_multiMemory_mht_optimal`, `optMHT0`, `optMHT1`, `optMHT0_eq_optMHT1_of_eq_endDephasing`, `theorem3_unitMemory_fidelity_constrained`, `theorem3_multiMemory_fidelity_constrained` |
| Sec. V-D: General memory noise model, IVT thresholds, concrete decay laws | `GeneralMemoryNoise.lean` | `generalE2EFidelity`, `generalE2EFidelity_antitone`, `existsUnique_generalOptMHT0`, `existsUnique_generalOptMHT1`, `unitFidelityFeasibleSet`, `multiFidelityFeasibleSet`, `OptMHTSolution`, `generalE2EFidelity_unitMemory_mht_optimal`, `generalE2EFidelity_multiMemory_mht_optimal`, `generalOptMHT_markovian_depol_dephasing_unitMemory_optimal`, `generalOptMHT_markovian_depol_dephasing_multiMemory_optimal`, `generalOptMHT_gaussian_dephasing_unitMemory_optimal`, `generalOptMHT_gaussian_dephasing_multiMemory_optimal` |
| Source discrepancies & repairs | `Errata.lean` | `erratum1_tildeAlpha_counterexample`, `erratum1_tildeAlpha_repair`, `erratum2_tableI_rate_discrepancy_unit_capacities`, `erratum2_tableI_stationary_discrepancy_unit_capacities`, `erratum2_tableI_repaired_irreducible`, `erratum3_ageThreshold_counterexample`, `erratum3_ageThreshold_repair` |

## Shared Mathematical Infrastructure (`PaperLib`)

General, paper-independent prerequisites formalized in `PaperLib` and imported directly by this
paper:

- `PaperLib.InformationTheory.QuantumChannel.PauliDepolarizing`: 1- and 2-qubit Pauli matrices,
  density-matrix predicate `Matrix.IsDensityMatrix`, Pauli depolarizing and dephasing channels,
  and Bell-diagonal state families.
- `PaperLib.Probability.Distributions.ExponentialTruncation`: truncated exponential probability
  measures, densities, moments, and two-exponential competition identities.
- `PaperLib.Probability.Queueing.DoubleEndedPerishable`: finite-state four-dimensional
  double-ended perishable queue CTMC generators, conservativity, irreducibility, and global
  balance.
- `PaperLib.Probability.Queueing.PerishableBirthDeath`: one-dimensional double-ended perishable
  birth–death process generators and closed-form stationary distributions.
- `PaperLib.Probability.Renewal.Reward.Basic`: renewal-reward theorems (almost-sure and
  expected long-run rates).
- `PaperLib.LinearAlgebra.Matrix.NonnegCyclic`: irreducibility and Perron–Frobenius steady-state
  uniqueness for finite Markov generators.

## Formalization Notes

This document records three minor discrepancies identified in the compiled LaTeX source of
Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, and Cory Nunn, *"On the Swapping
Capacity of a Quantum Repeater"*, `arXiv:2608.11429v1`
(`Final.tex`). Each item is backed by a compiling Lean 4
counterexample on the paper's mathematical models and a sharp repaired statement in
`Papers/arxiv_2608_11429/Errata.lean`.

## 1. Index swap in the Corollary 1 change of variables

- **Location (`arXiv:2608.11429v1`)**: Section IV-C, following Corollary 1 (`Final.tex`,
  lines 821–826).
- **Discrepancy**: Starting from the fast-reset birth–death throughput in eq. (12),
  $$R_{mm} = \frac{q(\lambda_{1|0} E_0 + \lambda_{0|0} E_1)}{1 + E_0 + E_1},$$
  the text defines $\tilde{\alpha}_i = (\lambda_{i|0} / \lambda_{1-i|0}) E_{1-i}$ and states that
  eq. (12) becomes
  $$R_{mm} = \frac{q(\tilde{\alpha}_0 \lambda_{0|0} + \tilde{\alpha}_1 \lambda_{1|0})}{1 + \sum_{i=0}^1 \tilde{\alpha}_i \lambda_{i|0} / \lambda_{1-i|0}}.$$
  Because $\tilde{\alpha}_0$ uses $E_1$ while the denominator multiplies $\tilde{\alpha}_0$ by
  $\lambda_{0|0} / \lambda_{1|0}$, the ratio squared $(\lambda_{0|0}/\lambda_{1|0})^2$ appears
  instead of canceling to $E_1$, and similarly for $E_0$. Thus the rewritten formula disagrees
  with eq. (12) whenever $\lambda_{0|0} \ne \lambda_{1|0}$ (outside a codimension-one algebraic
  locus).
- **Counterexample**: In `Papers.arxiv_2608_11429.erratum1_tildeAlpha_counterexample`, at
  $K_0 = K_1 = 1$, $\lambda_{0|k} \equiv 1$, $\lambda_{1|k} \equiv 2$, $W_0 = W_1 = 1$, and
  $q = 1$, eq. (12) yields $5 / 7$ whereas the literal substitution yields $22 / 31$. The exact
  coincidence locus is characterized in
  `Papers.arxiv_2608_11429.erratum1_bdpThroughput_eq_sourceRewrite_iff`.
- **Repair**: Setting $\tilde{\alpha}_0 = (\lambda_{1|0} / \lambda_{0|0}) E_0$ and
  $\tilde{\alpha}_1 = (\lambda_{0|0} / \lambda_{1|0}) E_1$ (i.e.
  $\tilde{\alpha}_i = (\lambda_{1-i|0} / \lambda_{i|0}) E_i$) recovers eq. (12) identically for
  all nonzero $\lambda_{0|0}, \lambda_{1|0}$ (`Papers.arxiv_2608_11429.erratum1_tildeAlpha_repair`
  and `bdpThroughput_eq_tildeAlpha`).

## 2. Subscript mismatch in Table I transition rates

- **Location (`arXiv:2608.11429v1`)**: Section IV-C, Table I (`Final.tex`, lines 743–746).
- **Discrepancy**: Table I uses 0-based state coordinates $(n, m_p, m_0, m_1)$ and conditions
  $m_0 > 0$ (queue-0 memory reset) and $m_1 > 0$ (queue-1 memory reset), while printing 1-based
  rate labels carried over from a 1-based indexing convention (`|n|\theta_1`, `n\theta_2`,
  `m_1\mu_1`, `m_2\mu_2`). In particular, the queue-0 reset row (`m_0 > 0`, decrementing $m_0$)
  prints `m_1\mu_1` instead of `m_0\mu_0` (and references undefined 1-based labels `\theta_2`,
  `m_2`, `\mu_2`). Reading the printed coordinate factor `m_1` literally on the queue-0 reset
  transition yields a different conservative Markov generator $Q_{\mathrm{lit}}$ that assigns
  transition rate $0$ to every transition out of states with $m_0 > 0, m_1 = 0$, altering the
  stationary distribution even on the paper's standing two-link domain $K_0, K_1 \ge 1$.
- **Counterexample**: Strictly inside the standing two-link domain at $K_0 = K_1 = 1$ with unit
  positive rates and mean times, the conservative generator $Q_{\mathrm{lit}}$ built from the
  literal queue-0 reset rate $m_1 \mu_0$ assigns off-diagonal rate $0$ to
  $(0, 0, 1, 0) \to (0, 0, 0, 0)$ whereas the intended generator $Q_{\mathrm{rep}}$ assigns rate
  $1$ (`Papers.arxiv_2608_11429.erratum2_tableI_rate_discrepancy_unit_capacities`). Moreover,
  the unique strictly positive stationary distribution $\boldsymbol{\pi}_{\mathrm{rep}}$ of
  $Q_{\mathrm{rep}}$ fails global balance for $Q_{\mathrm{lit}}$ at $(0, 0, 0, 0)$ with
  $(\boldsymbol{\pi}_{\mathrm{rep}} Q_{\mathrm{lit}})_{(0,0,0,0)} = -\pi_{\mathrm{rep}}(0, 0, 1, 0) < 0$,
  so every stationary distribution of $Q_{\mathrm{lit}}$ differs from
  $\boldsymbol{\pi}_{\mathrm{rep}}$
  (`Papers.arxiv_2608_11429.erratum2_tableI_stationary_discrepancy_unit_capacities`).
- **Repair**: Using consistent 0-based rates $|n|\theta_0$, $n\theta_1$, $m_0\mu_0$, and
  $m_1\mu_1$ (`repeaterCTMCGenerator`) recovers the intended conservative irreducible Markov
  generator and unique strictly positive stationary distribution for every $K_0, K_1 \ge 1$ (in
  fact all $K_0 + K_1 > 0$) and strictly positive active rates
  (`Papers.arxiv_2608_11429.erratum2_tableI_repaired_irreducible`,
  `erratum2_tableI_repaired_unit_capacities`, and `lemma1_ctmc_steady_state`).

## 3. Missing lower bound and subscript typo in the fidelity-to-age threshold eq. (19)

- **Location (`arXiv:2608.11429v1`)**: Section V-B, eq. (19) (`Final.tex`, lines 950–954).
- **Discrepancy**: Under the sole stated hypothesis $F_{\mathrm{req}} < F_{\max}$, eq. (19)
  claims that the fidelity requirement $f_{e2e} \ge F_{\mathrm{req}}$ is equivalent to
  $$A \le \ln \frac{2 v_{02} w^{\mathrm{B}}_{01} w^{\mathrm{B}}_{12}}{4 F_{\mathrm{req}} - 1 - v_{0n}} =: A_{\mathrm{thr}},$$
  with a subscript typo $v_{0n}$ for $v_{02}$ in the denominator. Under pure Markovian dephasing,
  $f_{e2e}(A) = \bigl(1 + v_{02}(1 + 2 w^{\mathrm{B}}_{01} w^{\mathrm{B}}_{12} e^{-A})\bigr) / 4$
  approaches $(1 + v_{02}) / 4$ strictly from above as $A \to \infty$. Consequently, whenever
  $F_{\mathrm{req}} \le (1 + v_{02}) / 4$, the denominator $4 F_{\mathrm{req}} - 1 - v_{02}$ is
  nonpositive, $f_{e2e}(A) > F_{\mathrm{req}}$ holds for every real $A$, and no finite threshold
  $A_{\mathrm{thr}} \in \mathbb{R}$ exists.
- **Counterexample**: In `Papers.arxiv_2608_11429.erratum3_ageThreshold_counterexample` (and
  generally in `erratum3_no_finite_threshold_of_le`), at $v_{02} = 4/5$, $w^{\mathrm{B}}_{01} = w^{\mathrm{B}}_{12} = 1$,
  $A_0 = 0$, and $F_{\mathrm{req}} = 9/20 = (1 + v_{02}) / 4 < 17/20 = F_{\max}$, every $A \ge 0$
  gives a valid two-qubit Bell-diagonal density matrix with fidelity strictly exceeding $9/20$, so
  no finite real threshold satisfies the equivalence.
- **Repair**: Correcting $v_{0n}$ to $v_{02}$ and adding the lower bound
  $(1 + v_{02}) / 4 < F_{\mathrm{req}}$ yields the exact equivalence
  $f_{e2e}(A) \ge F_{\mathrm{req}} \iff A \le A_{\mathrm{thr}}$
  (`Papers.arxiv_2608_11429.erratum3_ageThreshold_repair` and
  `markovianE2EFidelity_ge_iff_le_ageThreshold`), while $F_{\mathrm{req}} < F_{\max}$ ensures
  $A_0 < A_{\mathrm{thr}}$ (`erratum3_ageThreshold_strict_pos_budget`).
