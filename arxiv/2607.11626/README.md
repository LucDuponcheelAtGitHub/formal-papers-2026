# On the Policy Convergence of Policy Mirror Descent Methods (`arxiv-2607.11626`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Policy Convergence of Policy Mirror Descent Methods*
- **Author(s)**: Wenye Li, Ke Wei
- **Copyright**: Copyright © 2026 Wenye Li, Ke Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11626 (`arXiv:2607.11626`, `arXiv:2607.11626v1`); arXiv math.OC (2026; submitted 2026-07-13, updated 2026-07-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Wenye Li and Ke Wei,
*On the Policy Convergence of Policy Mirror Descent Methods* (`arXiv:2607.11626v1`, submitted
2026-07-13, updated 2026-07-14), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems or open-conjecture assumptions.

All declarations live inside `namespace Papers.arxiv_2607_11626` and are stated on canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Discounted finite Markov decision processes, Bellman operators, policy/optimal value functions,
  and state occupancy flows (`ProbabilityTheory.bellmanActionVal`,
  `ProbabilityTheory.randPolicyValue`, `ProbabilityTheory.optValue`,
  `ProbabilityTheory.stateOccupancy`) on finite probability mass functions (`PMF`).
- Proper lower-semicontinuous convex extended-real potentials (`VariationalAnalysis.InGamma0`,
  `VariationalAnalysis.IsEssentiallySmooth`, `VariationalAnalysis.IsRockafellarEssentiallySmooth`,
  `VariationalAnalysis.IsLegendre`).

The paper classifies admissible 1D mirror-map potentials $\psi : \mathbb{R} \to (-\infty, +\infty]$
(Assumption 1.1, `IsAdmissiblePotential`) into four exhaustive boundary differentiability regimes at
$0$ and $1$:

1. **Case 1** (`IsCase1`, $0, 1 \in \mathrm{int}(\mathrm{dom}\,\psi)$): finite-time termination to
   an exact optimal policy $\pi_{T_{\mathrm{ter}}} \in \Pi^*$ with explicit $C_\psi$-based upper
   bounds (squared Euclidean / PQA and Tsallis $q > 1$).
2. **Case 2** (`IsCase2`, $0 \notin \mathrm{int}(\mathrm{dom}\,\psi)$ and
   $1 \in \mathrm{int}(\mathrm{dom}\,\psi)$): two-sided local $\varphi^{-1}$ value-error bounds,
   value-error summability, policy convergence to an optimal policy with interior optimal support on
   $\mathcal{S}_{>1}$, and local policy convergence rates (negative Shannon / softmax NPG and
   Tsallis $0 < q < 1$).
3. **Case 3** (`IsCase3`, $0 \in \mathrm{int}(\mathrm{dom}\,\psi)$ and
   $1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$): policy convergence in general, finite-time
   termination when $\mathcal{S}_{>1} = \mathcal{S}$, and two-sided local $\chi^{-1}$ value bounds
   together with a sharp rate dichotomy between $\mathcal{S}_{=1}$ and $\mathcal{S}_{>1}$ when
   $\mathcal{S}_{=1} \neq \varnothing$ (Hellinger mapping: $O(k^{-2})$ on $\mathcal{S}_{=1}$ vs.
   $O(k^{-1})$ on $\mathcal{S}_{>1}$).
4. **Case 4** (`IsCase4`, $0, 1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$): two-sided local
   $(\varphi^{-1}, \chi^{-1})$ value bounds holding directly from $T(\sigma)$, policy convergence,
   and local policy convergence rates (Fermi–Dirac entropy).

### Scope Note on Numerical Plots

Section 3.5 of the paper presents empirical convergence plots on two tabular grid worlds. All
mathematical results of the paper — including the constructive Section 3.5 1D Lagrange-multiplier
root-finding solver (`PMDSolver.lean`) — are formalized in full, and the two optimal-action regimes
illustrated in Section 3.5 — mixed unique/multi-optimal states ($\mathcal{S}_{=1} \neq \varnothing$
and $\mathcal{S}_{>1} \neq \varnothing$, Grid World A) and purely multi-optimal states
($\mathcal{S}_{>1} = \mathcal{S}$, Grid World B) — are instantiated by concrete multi-state
discounted MDPs `mixedP`/`mixedR` and `multiOptP`/`multiOptR` in `Examples34.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_11626.lean` | Top-level umbrella re-exporting all 18 formalization modules. |
| `Papers/arxiv_2607_11626/MDP.lean` | Section 2.1: action values, advantages, Bellman identities, range/Lipschitz bounds, optimal action/policy sets, state partitions, and gaps $\Delta, \Delta_{=1}$. |
| `Papers/arxiv_2607_11626/Visitation.lean` | Section 2.1: suboptimal action probabilities, $\mathrm{dist}_{\ell_1}(\pi, \Pi^*)$, visitation `PMF`, performance difference lemma, and Lemma 2.1. |
| `Papers/arxiv_2607_11626/Legendre1D.lean` | Sections 1.2, 2.2, 3, 5.1: `IsAdmissiblePotential` (Assumption 1.1), automatic $[0, 1]$ continuity, $C^1$ strict monotonicity, Legendre equivalence, and `IsCase1`–`IsCase4`. |
| `Papers/arxiv_2607_11626/MonotoneInverses.lean` | Sections 3.2–3.5: interval monotone inverses `strictAntiInv`/`strictMonoInv` and dual inverse profiles `phiFun`/`phiInv` and `chiFun`/`chiInv`. |
| `Papers/arxiv_2607_11626/BregmanConvergence.lean` | Sections 2.2, 5.1: 1D and decomposable policy Bregman divergences and Bauschke–Borwein (1997) Proposition 3.3 and Theorems 3.8(iii) / 3.9 (Lemmas 5.1 and 5.2). |
| `Papers/arxiv_2607_11626/PMDSolver.lean` | Sections 2.2, 3.5: unregularized PMD objective, 1D Lagrange-multiplier root-finding solver, and existence/uniqueness of `pmdStep`, `pmdNext`, and `pmdSeq`. |
| `Papers/arxiv_2607_11626/PMDCore.lean` | Section 2.2: interior invariance, KKT conditions (Lemma 2.2 & Eq. (9)), three-point descent (Lemma 2.3), value monotonicity, and Xiao's $O(1/(k+1))$ rate (Lemma 2.4). |
| `Papers/arxiv_2607_11626/IntegralSummability.lean` | Sections 3, 5.3: integral discrimination criterion (Lemma 3.3) and summability of $\varphi^{-1}(c_0 + c_1 k)$ and $\chi^{-1}(c_0 + c_1 k)$. |
| `Papers/arxiv_2607_11626/ScoreGapDynamics.lean` | Sections 3, 5.1–5.2: policy-to-value Lipschitz continuity (Lemma 5.3), dual $\psi'$-score gaps, $T(\sigma)$, and one-step gap evolution / absorption (Lemma 3.2). |
| `Papers/arxiv_2607_11626/ConvergenceCriteria.lean` | Sections 3, 5.1: summable value-error policy convergence criterion and interior optimal support on $\mathcal{S}_{>1}$ (Lemma 3.1 & Eq. (12)). |
| `Papers/arxiv_2607_11626/Case1.lean` | Sections 3.1, 4.1: uniform Bregman bound $C_\psi$ and Case 1 finite-time termination (Theorem 3.4). |
| `Papers/arxiv_2607_11626/Case2.lean` | Sections 3.2, 4.2–4.4: Case 2 local value bounds, policy convergence, shared $C^2$ $\mathcal{S}_{>1}$ rate lemma, and local policy rates (Theorems 3.7–3.9). |
| `Papers/arxiv_2607_11626/Case3.lean` | Sections 3.3, 4.5–4.7: Case 3 policy convergence, uniform $\psi'$-bound on $\mathcal{S}_{>1}$ (Lemma 4.1), finite-time termination ($\mathcal{S}_{>1} = \mathcal{S}$), and local $\chi^{-1}$ bounds (Theorems 3.12–3.14). |
| `Papers/arxiv_2607_11626/Case3Rate.lean` | Sections 3.3, 4.8: Case 3 local policy convergence rates on $\mathcal{S}_{=1}$ and $\mathcal{S}_{>1}$ (Theorem 3.15). |
| `Papers/arxiv_2607_11626/Case4.lean` | Sections 3.4, 4.9–4.10: Case 4 local value bounds, policy convergence, and local policy convergence rates (Theorems 3.17–3.19). |
| `Papers/arxiv_2607_11626/Potentials.lean` | Section 1.2: concrete verification of all six standard mirror potentials (`sqPotential`, `tsallisGt1Potential`, `shannonPotential`, `tsallisLt1Potential`, `hellingerPotential`, `fermiDiracPotential`). |
| `Papers/arxiv_2607_11626/Examples12.lean` | Sections 1.1, 3.1, 3.2: Softmax NPG & PQA updates, Examples 3.5, 3.6, 3.10, 3.11, non-$L$-coercivity of Tsallis ($1 < q < 2$), exact two-armed PQA termination sharpness, and bandit witnesses. |
| `Papers/arxiv_2607_11626/Examples34.lean` | Sections 3.3, 3.4, 3.5: Examples 3.16 (Hellinger) and 3.20 (Fermi–Dirac), and multi-state discounted-MDP non-vacuity witnesses across Cases 1–4. |

## Mathematical Fidelity Map

| Paper Item | Lean Declaration(s) (`Papers.arxiv_2607_11626`) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Sec. 1.1, Eq. (2) (softmax NPG) | `pmdStep_shannonPotential_toReal`, `pmdNext_shannonPotential_toReal`, `isPMDSeq_shannonPotential_toReal` | `Examples12.lean` | Exact multiplicative-weights / softmax NPG closed form |
| Sec. 1.1, Eq. (3) (PQA) | `policyBregmanDiv_sqPotential`, `pmdStep_sqPotential_proj`, `pmdStep_sqPotential_proj_unique` | `Examples12.lean` | Exact Euclidean simplex projection identity for PQA |
| Assumption 1.1 | `IsAdmissiblePotential`, `IsAdmissiblePotential.continuousOn_toReal_Icc`, `IsAdmissiblePotential.isLegendre` | `Legendre1D.lean` | Proper closed convex on $\mathbb{R}$, $[0, 1] \subseteq \mathrm{dom}\,\psi$, $C^1$ strictly convex on $\mathrm{int}(\mathrm{dom}\,\psi)$ |
| Sec. 1.2, six mirror maps | `sqPotential`, `tsallisGt1Potential`, `shannonPotential`, `tsallisLt1Potential`, `hellingerPotential`, `fermiDiracPotential` | `Potentials.lean` | Full `IsAdmissiblePotential`, `IsCase1`–`IsCase4`, `ContDiffOn ℝ 2`, $\psi'' > 0$, and closed-form $\varphi^{-1}, \chi^{-1}$ |
| Sec. 2.1, MDP & $\ell_1$-distance remark | `policyActionVal`, `optActionVal`, `IsOptimalPolicy`, `statesEq1`, `statesGt1`, `suboptGap`, `suboptGapEq1`, `distL1OptimalPolicySet_eq_two_mul_sup_suboptProb` | `MDP.lean`, `Visitation.lean` | Built on `ProbabilityTheory.randPolicyValue`, `optValue`, `stateOccupancy` |
| Lemma 2.1 | `suboptGap_mul_suboptProb_le_optValue_sub`, `optValue_sub_le_inv_sq_mul_visitation_suboptProb`, `norm_optValue_sub_randPolicyValue_le_inv_sq_mul_sum` | `Visitation.lean` | Exact two-sided suboptimal probability inequalities |
| Sec. 2.2 (Eq. (8)) & Sec. 3.5 solver | `IsPMDStep`, `IsPMDSeq`, `pmdNu_spec`, `pmdNu_unique`, `pmdStep`, `pmdNext`, `pmdSeq`, `isPMDStep_iff_eq_pmdNext`, `isPMDSeq_pmdSeq` | `PMDSolver.lean` | Constructive 1D root-finding solver and trajectory uniqueness |
| Lemma 2.2 & Eq. (9) | `IsPMDSeq.mem_interior`, `kkt_of_isPMDSeq`, `pos_of_isPMDSeq_notMem_interior`, `kkt_eq_of_isPMDSeq_notMem_interior` | `PMDCore.lean` | Interior persistence and KKT variational / equality conditions |
| Lemma 2.3 | `three_point_descent_step`, `three_point_descent` | `PMDCore.lean` | Exact three-point Bregman descent inequality |
| Lemma 2.4 | `randPolicyValue_mono_succ`, `policyActionVal_mono_succ`, `norm_optValue_sub_randPolicyValue_le_xiao`, `tendsto_randPolicyValue_optValue`, `tendsto_suboptProb_zero` | `PMDCore.lean` | Monotonicity and global $O(1/(k+1))$ value convergence |
| Lemmas 5.1 & 5.2 (Bauschke–Borwein 1997) | `eq_of_tendsto_bregman1D_zero`, `eq_of_tendsto_bregman_zero`, `tendsto_bregman1D_zero_of_tendsto` | `BregmanConvergence.lean` | Proved directly under standard Lean axioms in 1D and general finite-dimensional inner product spaces |
| Lemma 5.3 | `norm_randPolicyValue_sub_le`, `tendsto_randPolicyValue_of_tendsto` | `ScoreGapDynamics.lean` | Explicit $(1 - \gamma)^{-2}$ Lipschitz bound for $\pi \mapsto V^\pi$ |
| Lemma 3.1 & Eq. (12) | `summable_error_gives_policy_convergence` | `ConvergenceCriteria.lean` | Summable value errors imply $\pi_k \to \pi_\infty \in \Pi^*$ with interior support on $\mathcal{S}_{>1}$ |
| Lemma 3.2(a)–(c) | `scoreGapAt_add_one_ge`, `scoreGapAt_add_one_ge_gap`, `scoreGapAction_add_one_le`, `suboptProb_eq_zero_of_le`, `isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero` | `ScoreGapDynamics.lean` | Dual $\psi'$-score gap growth and optimal-face absorption |
| Sec. 3 four-case partition & Lemma 3.3 | `IsCase1`–`IsCase4`, `exhaustive_cases`, `summable_strictAntiInv_linear_of_improper_integral`, `summable_phiInv_linear`, `summable_chiInv_linear` | `Legendre1D.lean`, `IntegralSummability.lean` | Exhaustive boundary partition and improper-integral summability test |
| Theorem 3.4 | `case1BoundConst`, `policyBregmanDiv_le_case1BoundConst`, `case1_finite_time_termination` | `Case1.lean` | Finite-time termination and explicit $C_\psi$ iteration bound |
| Examples 3.5 & 3.6 and Case 1 remarks | `example_tsallisGt1_finite_time_termination`, `example_sqPotential_finite_time_termination`, `not_exists_isLCoerciveOnSimplex_tsallisGt1Potential`, `twoArmed_pqa_exact_termination` | `Examples12.lean` | Tsallis $q > 1$ (no $L$-coercivity for $1 < q < 2$), PQA bound, and exact two-armed bandit sharpness |
| Theorem 3.7 | `case2_local_suboptProb_upper`, `case2_local_value_bounds` | `Case2.lean` | Two-sided local $\varphi^{-1}$ suboptimal-probability and value-error bounds |
| Theorem 3.8 | `case2_summable_value_error`, `case2_policy_convergence` | `Case2.lean` | Value-error summability and policy convergence in Case 2 |
| Theorem 3.9 | `policy_rate_statesGt1_of_pos_mem_interior`, `case2_policy_convergence_rate_eq1`, `case2_policy_convergence_rate_gt1`, `case2_policy_convergence_rate` | `Case2.lean` | State-dependent local policy convergence rates in Case 2 |
| Examples 3.10 & 3.11 | `example_shannon_local_value_bounds`, `example_shannon_policy_convergence`, `example_shannon_policy_rate`, `example_tsallisLt1_local_value_bounds`, `example_tsallisLt1_policy_convergence`, `example_tsallisLt1_policy_rate` | `Examples12.lean` | Explicit linear (Shannon) and polynomial $O(k^{-1/(1-q)})$ (Tsallis $0 < q < 1$) rates |
| Theorem 3.12 | `case3_summable_value_error`, `case3_policy_convergence` | `Case3.lean` | Value-error summability and policy convergence in Case 3 |
| Theorem 3.13 | `case3_exists_stop_time_statesGt1`, `case3_finite_time_termination` | `Case3.lean` | Finite-time optimal-action absorption on $\mathcal{S}_{>1}$ and finite-time termination when $\mathcal{S}_{>1} = \mathcal{S}$ |
| Theorem 3.14 | `nontrivialStates_nonempty_of_statesEq1`, `case3_local_suboptProb_upper`, `case3_local_value_bounds` | `Case3.lean` | Two-sided local $\chi^{-1}$ value bounds when $\mathcal{S}_{=1} \neq \varnothing$ |
| Theorem 3.15 | `case3_policy_convergence_rate_eq1`, `case3_policy_convergence_rate_gt1`, `case3_policy_convergence_rate` | `Case3Rate.lean` | Case 3 policy convergence rates across $\mathcal{S}_{=1}$ and $\mathcal{S}_{>1}$ ($\mathcal{B}^*_s = \varnothing$ and $\mathcal{B}^*_s \neq \varnothing$) |
| Example 3.16 (Hellinger) | `example_hellinger_policy_convergence`, `example_hellinger_finite_time_termination`, `example_hellinger_local_value_bounds`, `example_hellinger_policy_rate` | `Examples34.lean` | Hellinger dichotomy: finite-time termination vs. $\Theta(k^{-2})$ value error and $O(k^{-2})$ / $O(k^{-1})$ policy rates |
| Theorem 3.17 | `case4_local_suboptProb_upper`, `case4_local_value_bounds` | `Case4.lean` | Two-sided local $(\varphi^{-1}, \chi^{-1})$ value bounds from $T(\sigma)$ |
| Theorem 3.18 | `case4_summable_value_error`, `case4_policy_convergence` | `Case4.lean` | Value-error summability and policy convergence in Case 4 |
| Theorem 3.19 | `case4_policy_convergence_rate_eq1`, `case4_policy_convergence_rate_gt1`, `case4_policy_convergence_rate` | `Case4.lean` | State-dependent local policy convergence rates in Case 4 |
| Example 3.20 (Fermi–Dirac) | `example_fermiDirac_local_value_bounds`, `example_fermiDirac_policy_convergence`, `example_fermiDirac_policy_rate` | `Examples34.lean` | Fermi–Dirac local exponential value bounds and $O(\exp(-k\eta(\Delta - 2\sigma)/2))$ policy rate |
| Lemma 4.1 | `case3_deriv_bddAbove_statesGt1` | `Case3.lean` | Uniform upper bound on $\psi'(\pi_k(a \mid s))$ over $k \ge 0$, $s \in \mathcal{S}_{>1}$, and $a \in \mathcal{A}$ |
| Intended-domain non-vacuity witnesses | `case1_nonvacuity_mixed_sqPotential`, `case2_nonvacuity_mixed_shannon`, `case3_nonvacuity_mixed_hellinger`, `case3_nonvacuity_allGt1_hellinger`, `case4_nonvacuity_mixed_fermiDirac`, `case1_nonvacuity_witness_sqPotential`, `case1_nonvacuity_witness_tsallisGt1Potential`, `case2_nonvacuity_witness_shannonPotential`, `case2_nonvacuity_witness_tsallisLt1Potential` | `Examples34.lean`, `Examples12.lean` | Concrete discounted finite MDPs jointly inhabiting all hypotheses and state regimes across Cases 1–4 |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_11626
lake exe axioms --module Papers.arxiv_2607_11626
```
