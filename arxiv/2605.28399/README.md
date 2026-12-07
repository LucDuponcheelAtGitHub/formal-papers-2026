# Information Age-Controllability Trade-offs in Communication-Constrained Networks (`arXiv:2605.28399v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Songita Das, Gourab Ghatak, Chen Quan, and Geethu Joseph
- **Title**: *Information Age-Controllability Trade-offs in Communication-Constrained Networks*
- **Source**: `arXiv:2605.28399v1` (`main.tex`, CC BY 4.0)
- **Umbrella module**: [`Papers/arxiv_2605_28399.lean`](Papers/arxiv_2605_28399/)

## Formalization Notes

The notes below record verified formula discrepancies encountered while formalizing Songita Das, Gourab Ghatak, Chen Quan, and Geethu Joseph, *Information Age-Controllability Trade-offs in Communication-Constrained Networks* (`arXiv:2605.28399v1`, staged in `main.tex`).

---

### 1. Pre-Controllability Boundary Weight at $\tau = k$ in Peak Control Latency (Eq. (14) and Eq. (16))

#### Source Location
- `main.tex`, Section III.B (Theorem 4, Eq. (14), lines 509–527; Eq. (16), lines 529–548) and Appendix E (lines 1085–1106) of `arXiv:2605.28399v1`.

#### Discrepancy Analysis
In Theorem 4, the conditional PMF of peak control latency $\Theta^{\rm pcl}_k \in \{1, \dots, k\}$ given instantaneous block controllability $\tilde{O}_k = 1$ is written in Eq. (14) as
$$
  \mathbb{P}(\Theta^{\rm pcl}_k = \tau \mid \tilde{O}_k = 1)
  = \frac{P_{\tilde{\rm O}_{k-\tau}} \prod_{i=k-\tau+1}^{k-1} \bigl(1 - \chi(\delta_{{\rm C}_i}\varrho_i)\bigr)}
         {\sum_{\kappa=1}^{k} P_{\tilde{\rm O}_{k-\kappa}} \prod_{i=k-\kappa+1}^{k-1} \bigl(1 - \chi(\delta_{{\rm C}_i}\varrho_i)\bigr)},
$$
with corresponding conditional expectation Eq. (16). In Appendix E (lines 1099–1104), the derivation writes
$$
  \mathbb{P}(\Theta^{\rm pcl}_k = \tau \mid \tilde{O}_k = 1)
  = \frac{P_{\tilde{\rm O}_{k-\tau}}}{P_{\tilde{\rm O}_k}}
    \prod_{i=k-\tau+1}^{k-1}\bigl(1 - \chi(\delta_{{\rm C}_i}\varrho_i)\bigr)\chi(\delta_{{\rm C}_k}\varrho_k)
$$
and cancels $\chi(\delta_{{\rm C}_k}\varrho_k)$ between numerator and denominator across all $\tau \in \{1, \dots, k\}$.

For $1 \le \tau \le k - 1$, block $k - \tau \ge 1$ was genuinely controllable ($\tilde{O}_{k-\tau} = 1$), so all subsequent blocks $i > k - \tau$ operate in the post-controllability regime $\Phi_{\rm C}$ with block-controllability probability $\chi(\delta_{{\rm C}_i}\varrho_i)$. At the boundary $\tau = k$ ($k - \tau = 0$), however, $\tilde{O}_0 = 1$ is only a virtual baseline convention (Definition 5, footnote 2): no block in $\{1, \dots, k - 1\}$ achieved controllability ($\tilde{O}_1 = \dots = \tilde{O}_{k-1} = 0$, equivalently $O_{k-1} = 0$). Consequently, the controller remains in the pre-controllability regime $\Phi^-$ throughout blocks $1, \dots, k$, so the joint probability of the event $\{\Theta^{\rm pcl}_k = k,\; \tilde{O}_k = 1\} = \{\tilde{O}_1 = \dots = \tilde{O}_{k-1} = 0,\; \tilde{O}_k = 1\}$ is
$$
  \mathbb{P}(\tilde{O}_1 = \dots = \tilde{O}_{k-1} = 0,\; \tilde{O}_k = 1)
  = \Bigl(\prod_{i=1}^{k-1} (1 - \pi_i)\Bigr)\pi_k
  = (1 - P_{{\rm O}_{k-1}})\pi_k,
$$
rather than $P_{\tilde{\rm O}_0}\prod_{i=1}^{k-1}(1 - \chi(\delta_{{\rm C}_i}\varrho_i))\chi(\delta_{{\rm C}_k}\varrho_k)$. In particular, the unnormalized terms in Eq. (14) do not sum to $P_{\tilde{\rm O}_k} = (1 - P_{{\rm O}_{k-1}})\pi_k + P_{{\rm O}_{k-1}}\chi(\delta_{{\rm C}_k}\varrho_k)$ (Eq. (15)) whenever $\pi_k \ne \chi(\delta_{{\rm C}_k}\varrho_k)$ or $\pi_i \ne \chi(\delta_{{\rm C}_i}\varrho_i)$.

#### Compiling Lean Counterexample on Genuine Carriers
In [`PeakControlLatency.lean`](Papers/arxiv_2605_28399/PeakControlLatency.lean) (`erratum_peakControlLatency_counterexample`), we evaluate the exact two-regime Markov chain measure `controlChainMeasure 2 π post` on `Fin 2 → Bool` for $T = 1$, $v = 1$, $k = 2$, access probabilities $(\delta_{\rm B}, \delta_{\rm S}, \delta_{\rm C}) = (1/2, 0, 1/4)$, and any conditional slot-success probability $\varrho \in (0, 1]$ (giving $\pi_m = \varrho/2$ and $\chi(\delta_{\rm C}\varrho) = \varrho/4$):
- The true conditional PMF at $\tau = 1$ and true conditional expectation $\mathbb{E}[\Theta^{\rm pcl}_2 \mid \tilde{O}_2 = 1]$ under `controlChainMeasure 2 π post` are
  $$
    \mathbb{P}(\Theta^{\rm pcl}_2 = 1 \mid \tilde{O}_2 = 1) = \frac{\varrho}{4 - \varrho},
    \qquad
    \mathbb{E}[\Theta^{\rm pcl}_2 \mid \tilde{O}_2 = 1] = \frac{8 - 3\varrho}{4 - \varrho}.
  $$
- Equations (14) and (16) (`paperPeakControlPMF` and `paperExpectedPeakControlLatency`) yield
  $$
    \frac{2\varrho}{4 + \varrho} \ne \frac{\varrho}{4 - \varrho},
    \qquad
    \frac{8}{4 + \varrho} \ne \frac{8 - 3\varrho}{4 - \varrho}
  $$
  for every $\varrho \in (0, 1]$ (at $\varrho = 1$: $1/3 \ne 2/5$ and $5/3 \ne 8/5$).

#### Sharp Amended Statements Formalized
In [`PeakControlLatency.lean`](Papers/arxiv_2605_28399/PeakControlLatency.lean), defining the joint probability `repairedPeakControlJointProb` with $(1 - P_{{\rm O}_{k-1}})\pi_k$ at $\tau = k$ and $P_{\tilde{\rm O}_{k-\tau}}\bigl(\prod_{i=k-\tau+1}^{k-1}(1 - \chi(\delta_{{\rm C}_i}\varrho_i))\bigr)\chi(\delta_{{\rm C}_k}\varrho_k)$ for $1 \le \tau \le k - 1$ restores:
1. Exact marginalization $\sum_{\tau=1}^k \mathbb{P}(\Theta^{\rm pcl}_k = \tau, \tilde{O}_k = 1) = P_{\tilde{\rm O}_k}$ (`sum_repairedPeakControlJointProb`, `prob_instControl_eq`).
2. Exact conditional PMF `repairedPeakControlPMF` (`prob_peakControlLatency_cond`) and conditional expectation `repairedExpectedPeakControlLatency` (`condExp_peakControlLatency`) under `controlChainMeasure`.
3. The Section IV steady-state limit $\lim_{k \to \infty} \mathbb{E}[\Theta^{\rm pcl}_k \mid \tilde{O}_k = 1] = 1 / \chi(\delta_{\rm C}^*\varrho)$ (`tendsto_expectedPeakControlLatency_steadyState`), since $(1 - P_{{\rm O}_{k-1}})\pi_k \to 0$ geometrically as $k \to \infty$.

---

### 2. Regime-Fraction Normalization in Conditional Mode Probabilities (Eq. (20) and Eq. (19))

#### Source Location
- `main.tex`, Section III.C (Eq. (17), Eq. (19), and Eq. (20), lines 557–591) of `arXiv:2605.28399v1`.

#### Discrepancy Analysis
In Section III.A (`main.tex` line 372), the paper states that each controller in $\Phi$ belongs to one of the three access modes $\Phi_{\rm B}$, $\Phi_{\rm S}$, or $\Phi_{\rm C}$ with prior probabilities
$$
  \mathbb{P}(\Phi_{\rm B}) = (1 - P_{{\rm O}_{k-1}})\delta_{{\rm B}_k},
  \qquad
  \mathbb{P}(\Phi_{\rm S}) = (1 - P_{{\rm O}_{k-1}})(1 - \delta_{{\rm B}_k}),
  \qquad
  \mathbb{P}(\Phi_{\rm C}) = P_{{\rm O}_{k-1}},
$$
which partition the controller population and sum to $1$. Conditioned on belonging to mode $\phi$, Eq. (18) specifies the per-slot transmission success probability $p_{k,\phi}$ as $\varrho_k$ for $\Phi_{\rm B}$, $\delta_{{\rm S}_k}\varrho_k$ for $\Phi_{\rm S}$, and $\delta_{{\rm C}_k}\varrho_k$ for $\Phi_{\rm C}$ (already incorporating the independent per-slot access thinning $\delta_{{\rm S}_k}$ and $\delta_{{\rm C}_k}$), so the conditional probability of block success $Z(k) = 1$ given mode $\phi$ is $1 - q_{k,\phi}^T = 1 - (1 - p_{k,\phi})^T$.

In Section III.C (Eq. (20), lines 585–590), however, $P_{k,\phi}$ is defined as
$$
  P_{k,\Phi_{\rm B}} = (1 - P_{{\rm O}_{k-1}})\delta_{{\rm B}_k},
  \qquad
  P_{k,\Phi_{\rm S}} = (1 - P_{{\rm O}_{k-1}})(1 - \delta_{{\rm B}_k})\delta_{{\rm S}_k},
  \qquad
  P_{k,\Phi_{\rm C}} = P_{{\rm O}_{k-1}}\delta_{{\rm C}_k},
$$
which are the per-slot active-transmitting controller fractions (summing to $\lambda_{\rm eff}/\lambda \le 1$, matching Eq. (9)), and Eq. (19) substitutes $P_{k,\phi}$ into Bayes' rule alongside $1 - q_{k,\phi}^T$. Because $p_{k,\Phi_{\rm S}} = \delta_{{\rm S}_k}\varrho_k$ and $p_{k,\Phi_{\rm C}} = \delta_{{\rm C}_k}\varrho_k$ already include $\delta_{{\rm S}_k}$ and $\delta_{{\rm C}_k}$ inside $1 - q_{k,\phi}^T$, using Eq. (20) in Eq. (19) multiplies the $\Phi_{\rm S}$ and $\Phi_{\rm C}$ terms by $\delta_{{\rm S}_k}$ and $\delta_{{\rm C}_k}$ twice.

#### Compiling Lean Counterexample on Genuine Carriers
In [`OptimizationAndTradeoffs.lean`](Papers/arxiv_2605_28399/OptimizationAndTradeoffs.lean) (`erratum_regimeFraction_counterexample`), we construct the canonical product-mixture probability measure `blockRegimeOutcomeMeasure T pO_prev ϱ δB δS δC` on `AccessMode × (Fin T → Bool)` at block $k = 1$ ($P_{{\rm O}_0} = 0$) with $(\delta_{\rm B}, \delta_{\rm S}, \delta_{\rm C}) = (1/2, 1/2, 0)$:
- The Eq. (20) weights sum to $3/4 \ne 1$.
- For $T = 1$ and any $\varrho \in (0, 1]$, the true block-success probability $\mathbb{P}(Z(1) = 1)$ is $3\varrho/4$ (matching $P_{\tilde{\rm O}_1}$ from Eq. (15) at $T = v = 1$) and the true posterior mode probability $\mathbb{P}(\Phi_{\rm B} \mid Z(1) = 1)$ is $2/3$, whereas Eq. (19) with Eq. (20) yields denominator $5\varrho/8$ and posterior mode probability $4/5$.
- For $T = 2$ and $\varrho = 1/2$, the true conditional expectation $\mathbb{E}[X_1 \mid Z(1) = 1]$ equals `exactThetaCurr 2 0 (1/2) (1/2) (1/2) 0 = 7/19`, whereas Eqs. (17)–(20) evaluate to `paperThetaCurr 2 0 (1/2) (1/2) (1/2) 0 = 11/31 ≠ 7/19`.

#### Sharp Amended Statements Formalized
In [`OptimizationAndTradeoffs.lean`](Papers/arxiv_2605_28399/OptimizationAndTradeoffs.lean), replacing Eq. (20) in Bayes' rule by the prior regime membership probabilities `trueRegimeProb` from Section III.A (`exactBlockSuccessProb`, `exactCondRegimeProb`, `exactThetaCurr`) restores exact agreement with both Eq. (15) at $T = v = 1$ (`exactBlockSuccessProb_one_eq_instControlProb`) and the conditional expectation $\mathbb{E}[X_k \mid Z(k) = 1]$ on `blockRegimeOutcomeMeasure` (`condExp_initialFailureRun_eq_exactThetaCurr`), while coinciding with Eq. (19) whenever $\delta_{{\rm S}_k} = \delta_{{\rm C}_k} = 1$ (`exactCondRegimeProb_eq_paperCondRegimeProb_of_ones`).

---

### 3. Minor Editorial Notes (Non-Blocking)

- **LaTeX appendix label offset (Appendices C–F)**: In `main.tex` (lines 748–1145), Appendix B carries the source label `Appendix:Chi`, so the subsequent source label names `AppendixB` (line 775), `AppendixC` (line 1022), `AppendixD` (line 1084), and `AppendixE` (line 1117) correspond to rendered Appendices C, D, E, and F, respectively. This is a source-label naming offset only and does not affect any mathematical statement.

## Source & Attribution

- **Title**: *Information Age-Controllability Trade-offs in Communication-Constrained Networks*
- **Author(s)**: Songita Das, Gourab Ghatak, Chen Quan, Geethu Joseph
- **Copyright**: Copyright © 2026 Songita Das, Gourab Ghatak, Chen Quan, Geethu Joseph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28399 (`arXiv:2605.28399v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory formalizes `arXiv:2605.28399v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero custom axioms and zero imported megatheorems**.

- **Canonical carriers**: Every dynamical, probabilistic, and stochastic-geometric object is modeled on shared `Mathlib`, `TauCeti`, and `PaperLib` types: discrete-time linear state dynamics and Moore–Penrose controllability matrices on `Matrix` and `Fin n → ℝ` (including the 2D double integrator `doubleIntegratorA`, `doubleIntegratorB`); word run-length predicates via `List.longestRun` and `List.leadingRun`; spatial controller locations on `EuclideanSpace ℝ (Fin 2)` via 4-way marked and thinned Poisson point processes (`TauCeti.Probability.IsPoissonRandomMeasure`) and reduced Palm kernels (`TauCeti.Probability.IsReducedPalmKernel`); Rayleigh channel fading via `TauCeti.Probability.expMeasure 1`; slot acknowledgment sequences on `Fin T → Bool` under `MeasureTheory.Measure.pi`; and two-regime block-controllability Markov chains on `Fin k → Bool`.
- **Formalized coverage**: Every mathematical definition, lemma, theorem, proposition, algorithm, and appendix proof in Sections II–V and Appendices A–F of `arXiv:2605.28399v1` is proved under standard Lean axioms, including the analytical Section IV steady-state asymptote $\lim_{k \to \infty} \mathbb{E}[\Theta^{\rm pcl}_k \mid \tilde{O}_k = 1] = 1 / \chi(\delta_{\rm C}^* \varrho)$ (`tendsto_expectedPeakControlLatency_steadyState`). The Section IV numerical figures (Figs. 4–5: `a_all_v2.eps`, `a_all.eps`, `a_v_xaxis.eps`, `a_v_pcl_log.eps`) plot empirical grid-search evaluations alongside the analytical steady-state limit.
- **Documented formula discrepancies (`## Formalization Notes`)**: Two exact formula discrepancies in `arXiv:2605.28399v1` are analyzed with compiling Lean counterexamples on genuine carriers and sharp amended theorems:
  1. **Peak control latency boundary term at $\tau = k$ (Eq. (14), Eq. (16))**: Canceling $\chi(\delta_{{\rm C}_k}\varrho_k)$ across all $\tau \in \{1, \dots, k\}$ omits the pre-controllability factor $(1 - P_{{\rm O}_{k-1}})\pi_k$ at $\tau = k$ ($k - \tau = 0$), where the trajectory starts from the virtual baseline $\tilde{O}_0 = 1$ in $\Phi^-$ rather than $\Phi_{\rm C}$ (`erratum_peakControlLatency_counterexample`, `prob_peakControlLatency_cond`, `condExp_peakControlLatency` in [`PeakControlLatency.lean`](Papers/arxiv_2605_28399/PeakControlLatency.lean)).
  2. **Regime-fraction normalization in conditional mode probabilities (Eq. (20), Eq. (19))**: Substituting the per-slot active-transmitter fractions $P_{k,\phi}$ from Eq. (20) into Eq. (19) alongside $1 - q_{k,\phi}^T$ (Eq. (18)) multiplies by $\delta_{{\rm S}_k}$ and $\delta_{{\rm C}_k}$ twice instead of conditioning against the prior regime membership probabilities from Section III.A (`erratum_regimeFraction_counterexample`, `condExp_initialFailureRun_eq_exactThetaCurr` in [`OptimizationAndTradeoffs.lean`](Papers/arxiv_2605_28399/OptimizationAndTradeoffs.lean)).

## Section-to-Module Mapping

| Paper Section | Paper References | Module | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| **Section II** (System Model, SINR, Control Dynamics & Controllability) | Eqs. (1)–(5), Definition 1 | [`ControlSystem.lean`](Papers/arxiv_2605_28399/ControlSystem.lean) | `stateStep`, `stateTraj`, `sinr`, `ackIndicator`, `stateEstimate`, `controllabilityMatrix`, `matrixMoorePenrose`, `plannedControlInputs`, `IsBlockControllable`, `stateEstimate_reaches_target_of_isBlockControllable`, `doubleIntegratorA`, `doubleIntegratorB`, `surjective_mulVec_controllabilityMatrix_doubleIntegrator` |
| **Section III.A** (Run-Length Probability & Block Controllability Recursion) | Lemma 2, Appendix B, Theorem 1, Eqs. (10)–(11) | [`RunLengthProbability.lean`](Papers/arxiv_2605_28399/RunLengthProbability.lean) | `chi`, `chi_rec`, `bernoulliBlockMeasure`, `hasRunEvent`, `prob_hasRunEvent_eq_chi`, `prob_iIndepFun_longestRun_eq_chi`, `firstTimeControlProb`, `cumControlProb`, `firstTimeControlProb_eq_mixture_prob` |
| **Section III.A & Appendix A** (2D PPP Thinning, Slivnyak/Palm & SINR Success) | Eq. (9), Lemma 1, Appendix A | [`StochasticGeometry.lean`](Papers/arxiv_2605_28399/StochasticGeometry.lean) | `lambdaEff`, `effectiveAccessProb`, `thinnedModeProcess`, `activeInterfererProcess`, `isPoissonRandomMeasure_activeInterfererProcess`, `isReducedPalmKernel_activeInterfererProcess`, `condSlotSuccessProb`, `prob_ackIndicator_sinr_eq_condSlotSuccessProb`, `exists_coupled_sinr_ppp_model` |
| **Section III.B & Appendices C–D** (Peak Latency & PAoI) | Definitions 2–4, Theorem 2 (Eq. (12)), Theorem 3 (Eq. (13)) | [`LatencyAndAge.lean`](Papers/arxiv_2605_28399/LatencyAndAge.lean) | `initialFailureRun`, `trailingFailureRun`, `singleBlockCondExp`, `peakLatencyFirstInput`, `paoiAtReception`, `paoiFirstInput`, `paoiAtReception_eq_paoiFirstInput`, `multiBlockMeasure`, `expectedPeakLatency`, `expectedPAoI`, `condExp_peakLatencyFirstInput`, `condExp_paoiFirstInput` |
| **Section III.B, Appendix E & Section IV** (Peak Control Latency & Steady-State Limit) | Definition 5, Eq. (15), Theorem 4 (Eqs. (14), (16)), Appendix E, Section IV | [`PeakControlLatency.lean`](Papers/arxiv_2605_28399/PeakControlLatency.lean) | `instControlProb`, `peakControlLatency`, `controlChainMeasure`, `repairedPeakControlPMF`, `repairedExpectedPeakControlLatency`, `prob_instControl_eq`, `prob_peakControlLatency_cond`, `condExp_peakControlLatency`, `erratum_peakControlLatency_counterexample`, `tendsto_expectedPeakControlLatency_steadyState` |
| **Section III.C & Appendix F** (Access Optimization, Proposition 1, Algorithm 1 & Joint Witness) | Eqs. (17)–(24), Proposition 1, Appendix F, Algorithm 1 | [`OptimizationAndTradeoffs.lean`](Papers/arxiv_2605_28399/OptimizationAndTradeoffs.lean) | `AccessMode`, `trueRegimeProb`, `exactCondRegimeProb`, `exactThetaCurr`, `condExp_initialFailureRun_eq_exactThetaCurr`, `erratum_regimeFraction_counterexample`, `repairedPeakControlJointCDF`, `prob_peakControlLatency_le_joint_and_cond`, `blockTradeoffCost`, `exists_grid_optimal_policy`, `proposition1_appendixE_separation`, `proposition1_no_common_global_maximizer`, `exists_joint_paper_system_witness` |
