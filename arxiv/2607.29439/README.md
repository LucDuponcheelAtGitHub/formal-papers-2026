# Formalization of `arXiv:2607.29439v1`: *When does admission control reduce congestion? A stochastic ordering approach*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *When does admission control reduce congestion? A stochastic ordering approach*
- **Author(s)**: Royi Jacobovic, Daniel Stiebel
- **Copyright**: Copyright © 2026 Royi Jacobovic, Daniel Stiebel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29439 (`arXiv:2607.29439v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository entry formalizes all mathematical definitions, constructions, examples, counterexamples, applications, and main theorems of Royi Jacobovic and Daniel Stiebel, *"When does admission control reduce congestion? A stochastic ordering approach"* (`arXiv:2607.29439v1`, compiled source `SyS.tex`), in Lean 4 (`v4.36.0`).

All declarations compile under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, conjecture axioms, or `sorry`s.

- **Arrival-epoch non-explosion & Remark 3 scope**: As documented in [Formalization Notes](#formalization-notes), baseline and controlled arrival-epoch sequences include non-explosion $T_n \to \infty$ a.s. so workload paths lie in $\mathcal{D}([0, \infty))$ (`exists_strictMono_pos_not_isCadlag_rawWorkload`), and Remark 3's joining-service independence claim is shown to fail under **(A1)**–**(A3)** alone (`exists_baselineModel_not_indepFun_joiningService`) and proved under Property **(P2)** (`iIndepFun_joiningService_of_typeIndep`).
- **Existence of optimal/general policies**: All results hold on arbitrary measurable sample spaces and arbitrary Borel customer-type spaces `YType`.

## Module Map

- [`Papers/arxiv_2607_29439.lean`](Papers/arxiv_2607_29439/): top-level import hub exporting all 15 paper modules.
- [`Workload.lean`](Papers/arxiv_2607_29439/Workload.lean): Section 2.1 & 3.1/5.1 unit-rate Skorokhod-reflected workload trajectories `rawWorkload` / `workloadPath` in `ProbabilityTheory.SkorokhodSpace ℝ`, Lindley recursions `preJumpWorkload` / `postJumpWorkload`, `IsValidArrivalSeq` and non-explosion erratum witness `exists_strictMono_pos_not_isCadlag_rawWorkload`, `truncateBefore`, joint left-limit measurability `measurable_uncurry_leftLim`, zero-hitting time `zeroHitTime`, stopped path `stopAtZeroMap`, and positive occupation time.
- [`Model.lean`](Papers/arxiv_2607_29439/Model.lean): Section 2.1 `BaselineModel` (**A1**–**A3**), Section 2.2 `ControlledModel` (**Â0**–**Â5**), Section 2.2 Remark 5 (shared intrinsic balking rule `Φ`) and Remark 6 canonical embedding `ControlledModel.toBaselineModel_of_admitAll`, causal policy representation `ControlledModel.exists_policyFun`, Section 3.1 Definition 1 `IsEffectivePolicy`, Section 5.1 Definition 3 `IsInitiallyBusyPeriodEffective`, Remark 9 `IsEffectivePolicy.isInitiallyBusyPeriodEffective`, and Section 5 Property **(P2)** `IsTypeIndepKernel` (with Remark 10 requiring no finiteness assumption on `hitZero`).
- [`Uniqueness.lean`](Papers/arxiv_2607_29439/Uniqueness.lean): Section 6 marginal-law uniqueness `ControlledModel.map_workload_eq_of_samePolicy` and `ControlledModel.map_stoppedWorkload_eq_of_samePolicy` under `IsTypeIndepKernel`, matching arrival laws, and matching admission policy `g`.
- [`Coupling.lean`](Papers/arxiv_2607_29439/Coupling.lean): Section 6.1 product coupling space `CouplingSpace` and `couplingMeasure`, coupled controlled primitives (`cplY`, `cplS`, `cplJ`, `cplI`, `cplJump`), and Fubini step factorizations.
- [`CouplingDominance.lean`](Papers/arxiv_2607_29439/CouplingDominance.lean): Section 6.1 inductive pathwise invariant `cpl_invariant` and a.s. stopped-workload dominance `stoppedWorkload_coupled_le_ae`.
- [`CouplingMeasurability.lean`](Papers/arxiv_2607_29439/CouplingMeasurability.lean): finite-prefix coupling simulators (`simHist4`, `simTuple4`) and measurability of `cplY`, `cplS`, `cplJ`, `cplI`, and `cplJump`.
- [`CouplingServiceValidity.lean`](Papers/arxiv_2607_29439/CouplingServiceValidity.lean): case-wise conditional service-time independence proofs (`cplA3_ge`, `cplA3_kl`) for Assumption **(Â3)** on `CouplingSpace`.
- [`CouplingValidity.lean`](Papers/arxiv_2607_29439/CouplingValidity.lean): verification of **(Â0)**–**(Â5)** for `coupledControlledModel`, Section 5.2 Theorem 3 (`isInitiallyBusyPeriodEffective_of_typeIndep`), and the expected busy-period inequality (`lintegral_hitZero_le_of_typeIndep`).
- [`Examples.lean`](Papers/arxiv_2607_29439/Examples.lean): Section 2.1–2.2 canonical constructions `BaselineModel.ofIndepPrimitives` / `BaselineModel.canonicalOfArrivalLaw` (Example 1) and `ControlledModel.ofIndepPolicy` / `ControlledModel.ofExogenousRandomization` / `ControlledModel.ofThinning` (Example 2), Remark 3 balking non-independence witness `exists_baselineModel_not_indepFun_service`, Section 3.2 pathwise dominance `isEffectivePolicy_of_naturalCoupling`, and Section 3.3 sample-path overtaking witness `exists_samplePath_overtaking_under_stateDepJoining`.
- [`PoissonThinning.lean`](Papers/arxiv_2607_29439/PoissonThinning.lean): Section 4.1 Definition 2 impatient FCFS queue (`impatientJoinRule`, `impatientBaselineModel`, `impatientControlledModel`), Remark 7 reduction under constant thinning rate, Remark 8 antitonicity of joining decisions, and Poisson renewal-restart factorization.
- [`CounterexamplesSetup.lean`](Papers/arxiv_2607_29439/CounterexamplesSetup.lean): Section 4.2 two-type cutoff thinning construction (`cutoffRate`, `twoTypeMeasure`, `detServiceKernel`, `noEarlyJoinEvent`), exact probability `measureReal_noEarlyJoinEvent_compl`, post-$t=1$ renewal-restart dynamics, and workload integrability at $t = 2$.
- [`Counterexamples.lean`](Papers/arxiv_2607_29439/Counterexamples.lean): Section 4.3 Counterexample 1 (Theorem 1, eqs. (1)–(2), `counterexample_one`) and Section 4.4 Counterexample 2 (Theorem 2, eqs. (3)–(4), `counterexample_two`), including Remark 9 initial busy-period ineffectiveness.
- [`JoiningIndependence.lean`](Papers/arxiv_2607_29439/JoiningIndependence.lean): Remark 3 joining-service counterexample `exists_baselineModel_not_indepFun_joiningService` and its sharp repair `iIndepFun_joiningService_of_typeIndep` under `IsTypeIndepKernel`.
- [`StateDependentQueue.lean`](Papers/arxiv_2607_29439/StateDependentQueue.lean): Section 5.3 Definition 4 state-dependent FCFS impatient queue `StateDepImpatientQueue` (including `fcfsPreArrivalQueueLength`, `ennrealImpatientJoinRule`, and `homogImpatientBaselineModel`) and Equation (5) expected busy-period linear bound and finiteness under drift $< 1$ (`exists_linear_bound_lintegral_hitZero_of_drift`, `lintegral_hitZero_homogImpatient_lt_top_of_drift`).
- [`StateDependentStability.lean`](Papers/arxiv_2607_29439/StateDependentStability.lean): Section 5.3 Lewis–Shedler retention probability law (`StateDepImpatientQueue.thinning_prob_eq`), application of Theorem 3 and Equation (5) to state-dependent queues (`StateDepImpatientQueue.isInitiallyBusyPeriodEffective`, `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_drift`, `StateDepImpatientQueue.lintegral_hitZero_lt_top_of_tailLimit_drift`), and unconditional finite expected first busy period and regenerative cycle length for the initially empty $\mathrm{M}_{\ell,w}/\mathrm{G}/1+\mathrm{H}$ queue (`lintegral_emptyQueue_firstBusyPeriod_lt_top_of_drift`, `lintegral_emptyQueue_firstBusyPeriod_lt_top_of_tailLimit_drift`, `lintegral_emptyQueue_cycleLength_lt_top_of_drift`).
- [Formalization Notes](#formalization-notes): compiled-source discrepancies, formal counterexamples, and repairs.

## Formalization Notes

This document records statement-level mathematical discrepancies identified during the Lean 4 formalization of:

- **Title**: *When does admission control reduce congestion? A stochastic ordering approach*
- **Authors**: Royi Jacobovic and Daniel Stiebel
- **Source**: `arXiv:2607.29439v1` (`SyS.tex`, lines 1–1970)

### 1. Non-explosion of arrival epochs ($T_n \to \infty$ a.s.)

- **Compiled source location**: `SyS.tex`, Section 2.1 (`\subsection{Baseline model: no admission control}`, line 502) and Section 3.1 (line 740).
- **Statement in source**: Section 2.1 specifies only $0 < T_1 < T_2 < \cdots$ almost surely (line 502), and similarly for $\hat{\mathcal{T}}$ in Section 2.2 (line 608), while Section 3.1 (line 740) asserts that $W^x$ and $\hat{W}^x$ have right-continuous sample paths with left limits and hence lie in $\mathcal{D}([0, \infty))$.
- **Discrepancy**: Strictly increasing positive arrival epochs without non-explosion ($\lim_{n \to \infty} T_n = \infty$) allow an accumulation point $T_n \uparrow 1$ with unit jumps $u_n = 1$, making the netput and reflected workload blow up on $[0, 1)$ and fail to have finite left limits at $t = 1$ (and fail to be bounded on $[0, 1]$).
- **Counterexample witness**: `Papers.arxiv_2607_29439.exists_strictMono_pos_not_isCadlag_rawWorkload` in `Papers/arxiv_2607_29439/Workload.lean`, with $\tau_n = 1 - 2^{-(n+1)}$, $u_n = 1$, and $x = 1$.
- **Repair**: Include non-explosion `Tendsto τ atTop atTop` in `IsValidArrivalSeq τ` (`Papers/arxiv_2607_29439/Workload.lean`), under which `rawWorkload x τ u` is proved càdlàg on $[0, \infty)$ (`isCadlag_rawWorkload`).

### 2. Independence of joining customers' service requirements (Remark 3)

- **Compiled source location**: `SyS.tex`, Section 2.1, Remark 3 (lines 576–579).
- **Statement in source**: Remark 3 states that Assumptions **(A1)**–**(A3)** jointly imply that the service requirements of customers who join the system are mutually independent.
- **Discrepancy**: When the conditional service kernel $\Psi(\cdot; y)$ depends on the customer type $y$ and the balking rule $\Phi(y, w)$ depends on the pre-arrival workload $w$, the realized service time of the first joining customer alters the workload seen by subsequent arrivals and therefore correlates which customer joins next and that next joining customer's type-dependent service requirement. In the constructed witness (where $T_n = n + 1$, $x = 2$, $Y_n \sim \mathrm{Bernoulli}(1/2)$ on $\mathrm{Bool}$ with $S_n = 4$ if $Y_n = \mathrm{true}$ and $S_n = 1$ if $Y_n = \mathrm{false}$, and $\Phi(y, w) = y \lor \mathbf{1}_{w \le 1}$), every model satisfies **(A1)**–**(A3)** and infinitely many customers join a.s., yet the first two joining service requirements satisfy $\mathbb{P}(S_{n_1} = 4, S_{n_2} = 1) = 1/32 \ne \mathbb{P}(S_{n_1} = 4)\,\mathbb{P}(S_{n_2} = 1) = (1/2)(9/32) = 9/64$ (proved in Lean via the strict separation $\mathbb{P}(S_{n_1} = 4, S_{n_2} = 1) \le 1/16 < 1/8 \le \mathbb{P}(S_{n_1} = 4)\,\mathbb{P}(S_{n_2} = 1)$).
- **Counterexample witness**: `Papers.arxiv_2607_29439.exists_baselineModel_not_indepFun_joiningService` in `Papers/arxiv_2607_29439/JoiningIndependence.lean`.
- **Sharp repair**: Assuming Property **(P2)** (`IsTypeIndepKernel Ψ`, i.e. $\Psi(\cdot; y) = \Psi_0(\cdot)$ independent of $y$) in addition to **(A1)**–**(A3)** and a.s. infinitely many joins restores mutual i.i.d. independence with common law $\Psi_0$: proved in `hasLaw_and_iIndepFun_joiningService_of_typeIndep` and `iIndepFun_joiningService_of_typeIndep` (`Papers/arxiv_2607_29439/JoiningIndependence.lean`).
