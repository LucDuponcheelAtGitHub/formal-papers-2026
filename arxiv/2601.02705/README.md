# Diffusion Limit for the Stationary Distribution of a History-Dependent Two-Level M/M/1 Queue

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the stationary distribution, heavy-traffic diffusion limit, and mean queue-length asymptotics for the history-dependent two-level $M/M/1$ queue (`arXiv:2601.02705v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`). Every item below includes a compiling Lean counterexample in [`Errata.lean`](Papers/arxiv_2601_02705/Errata.lean) on genuine `QueueState` or `IsHeavyTraffic` objects, alongside the amended theorem in the main modules.

### 1. Closed-form exponents on $S_{2,2}$ in Remark 2.1 and Lemma 5.1 proof

- **Source location (`arXiv:2601.02705v1`)**: Section 2, Remark 2.1 (`rem:closed form`, line 355), and repeated in Section 5, proof of Lemma 5.1 (`lem:mean dif`, lines 718–723).
- **Note**: Line 355 displays
  $$\pi(\ell, 2) = \left(\frac{\rho_1^{\ell_u} - \rho_1^{\ell_u+1}}{1 - \rho_1^{\ell_u - \ell_d + 2}} 1(\rho_1 \neq 1) + \frac{1}{\ell_u - \ell_d + 2} 1(\rho_1 = 1)\right) \frac{1 - \rho_2^{\ell_u - \ell_d}}{1 - \rho_2} \rho_{12} \rho_2^{\ell - \ell_u + 1} \pi(0, 1)$$
  for $(\ell, 2) \in S_{2,2}$, with numerator exponent $\ell_u - \ell_d$ instead of $\ell_u - \ell_d + 2$ and tail exponent $\ell - \ell_u + 1$ instead of $\ell - (\ell_u + 1)$. Theorem 2.1 (`thr:sta exact`, line 330) has the exact exponents $\ell_u - \ell_d + 2$ and $\ell - (\ell_u + 1)$.
- **Counterexample (`Errata.lean`)**: `erratum_rem_closed_form_S22` evaluates both expressions at $(3, 2) \in S_{2,2}$ for $\ell_d = 1, \ell_u = 2, \lambda_1 = \lambda_2 = 1, \mu_1 = \mu_2 = 2$.
- **Amended declaration (`Stationary.lean`)**: `stationaryPi_S22_eq`.

### 2. Boundary balance equations `\eqn{sta2}`–`\eqn{sta3}` when $\ell_d = 1$

- **Source location (`arXiv:2601.02705v1`)**: Section 2, `\eqn{sta2}` and `\eqn{sta3}` (lines 287–289), under the standing assumption $\ell_d, \ell_u \in \mathbb{N}$ with $\ell_d < \ell_u$ (line 221).
- **Note**: Equation `\eqn{sta2}` states $\lambda_1 \pi(0, 1) = \mu_1 \pi(1, 1)$. When $\ell_d = 1$, $(0, 1) = (\ell_d - 1, 1)$ coincides with the lower switching boundary, so $(0, 1)$ also receives downward transitions from $(1, 2)$ at rate $\mu_2$ (and `\eqn{sta3}` references $\pi(\ell_d - 2, 1)$ outside $S$). The correct balance equation at $(0, 1)$ for $\ell_d = 1$ is $\lambda_1 \pi(0, 1) = \mu_1 \pi(1, 1) + \mu_2 \pi(1, 2)$; Theorem 2.1 (`thr:sta exact`) itself holds for all $\ell_d \ge 1$.
- **Counterexample (`Errata.lean`)**: `erratum_balance_zero_one_of_ld_eq_one` exhibits the valid stationary distribution for $\ell_d = 1 < \ell_u = 2, \lambda_1 = \lambda_2 = 1, \mu_1 = \mu_2 = 2$ where $\lambda_1 \pi(0, 1) \neq \mu_1 \pi(1, 1)$.
- **Amended declarations (`Basic.lean`, `Stationary.lean`)**: `balanceResidual_zero_one_eq_of_eq_one` and `isStationaryBalance_stationaryPi`.

### 3. Omitted $\rho_1 e^\theta \neq 1$ side condition in `\eqn{psi 11}`–`\eqn{psi 21}` and exponent in `\eqn{varphi n 11}`

- **Source location (`arXiv:2601.02705v1`)**: Section 2, `\eqn{psi 11}` and `\eqn{psi 21}` (lines 381–383); Section 4, `\eqn{varphi n 11}` (line 533, and line 539).
- **Note**:
  - Equations `\eqn{psi 11}` and `\eqn{psi 21}` omit the side condition $\rho_1 e^\theta \neq 1$ (equivalently $\theta \neq -\log \rho_1$). At $\rho_1 e^\theta = 1$, the denominator $1 - \rho_1 e^\theta$ vanishes while $\psi_{1,1}(\theta) = \ell_d \pi(0, 1) > 0$.
  - Line 533 writes exponent $\ell_d^{(n)} + 1$ in $(1 - (\rho_1^{(n)} e^{\theta/\sqrt{n}})^{\ell_d^{(n)} + 1}) / (1 - \rho_1^{(n)} e^{\theta/\sqrt{n}})$, whereas $S_{1,1}^{(n)} = \{0, \dots, \ell_d^{(n)} - 1\} \times \{1\}$ has $\ell_d^{(n)}$ terms and exact exponent $\ell_d^{(n)}$. (The asymptotic limit on line 534 is unaffected since $\ell_d^{(n)} / \sqrt{n} \to \widetilde{\ell}_d$.)
- **Counterexamples (`Errata.lean`)**: `erratum_psi11_boundary` ($\ell_d = 1, \ell_u = 2, \rho_1 = 1/2, \theta = \log 2$) and `erratum_varphi11_exponent` ($n = 1, \ell_d = 1, \ell_u = 2, \rho_1 = 1/2, \theta = 1$).
- **Amended declarations (`Mgf.lean`, `DiffusionLimit.lean`)**: `psiComp11_eq_of_mul_exp_ne_one`, `psiComp11_eq_of_mul_exp_eq_one`, `psiComp21_eq_of_rho1_ne_one`, and `IsHeavyTraffic.tendsto_varphiComp11`.

### 4. Universal Borel convergence vs. continuity-set convergence in `\eqn{lim nu i,j}`

- **Source location (`arXiv:2601.02705v1`)**: Section 4, `\eqn{lim nu i,j}` (lines 520 and 678).
- **Note**: Lines 520 and 678 state $\lim_{n \to \infty} \nu_{i,j}^{(n)}(E) = \nu_{i,j}(E)$ for all Borel sets $E \in \mathcal{B}(\mathbb{R})$. Since each $\nu_{i,j}^{(n)}$ is purely atomic on $(1/\sqrt{n})\mathbb{Z} \subseteq \mathbb{Q}$ along square indices $n_m = (m + 1)^2$ while $\nu_{i,j}$ is absolutely continuous with respect to Lebesgue measure, the equality fails on the Borel set $E = \mathbb{Q}$; weak convergence instead yields convergence on continuity sets $E$ satisfying $\nu_{i,j}(\partial E) = 0$.
- **Counterexample (`Errata.lean`)**: `erratum_lim_nu_all_borel` constructs a concrete `IsHeavyTraffic` system ($b_1 = 0, b_2 = -1, \widetilde{\ell}_d = 1, \widetilde{\ell}_u = 2$) with $\nu_{1,1}(\mathbb{Q}) = 0$ where $\nu_{1,1}^{(n)}(\mathbb{Q})$ fails to converge to $0$.
- **Amended declarations (`ComponentConvergence.lean`, `DiffusionLimit.lean`)**: `IsHeavyTraffic.tendsto_scaledCompFiniteMeasure11`–`22`, `IsHeavyTraffic.tendsto_scaledCompMeasure11_of_null_frontier`–`22`, and `IsHeavyTraffic.tendsto_scaledQueueLengthMeasure_of_null_frontier`.

### 5. Tail-sum index shift in Lemma 5.1 and missing $\theta$ in Appendix B

- **Source location (`arXiv:2601.02705v1`)**: Section 5, proof of Lemma 5.1 (`lem:mean dif`, line 727), and Appendix B (`app:det comp`, line 952).
- **Note**:
  - Line 727 evaluates $\frac{1}{\sqrt{n}} \sum_{\ell = \lceil \sqrt{n}\alpha \rceil}^{\infty} \ell \pi^{(n)}(\ell, 2)$ without the geometric index-shift factor $\rho_2^{-(\ell_u^{(n)} + 1)}$ (or $\rho_2^{-(\ell_u^{(n)} - 1)}$ relative to line 718).
  - Line 952 writes $(e^{\widetilde{\ell}_d} - e^{\widetilde{\ell}_u}) / \theta$ in the numerator of the $o(1/\sqrt{n})$ expansion for $\varphi_{2,1}^{(n)}(\theta)$ when $\rho_1^{(n)} = 1$, omitting the factor $\theta$ in the exponents $e^{\theta \widetilde{\ell}_d} - e^{\theta \widetilde{\ell}_u}$ (already present in the displayed limit on line 945).
- **Counterexamples (`Errata.lean`)**: `erratum_lem_mean_dif_tail_shift` and `erratum_appB_missing_theta`.
- **Amended declarations (`MeanConvergence.lean`, `DiffusionLimit.lean`)**: `IsHeavyTraffic.tendsto_iSup_setIntegral_Ici_scaledQueueLengthMeasure`, `IsHeavyTraffic.tendsto_integral_id_scaledQueueLengthMeasure`, and `IsHeavyTraffic.tendsto_varphiComp21`.

## Source & Attribution

- **Title**: *Diffusion limit for the stationary distribution of a history-dependent two-level M/M/1 queue*
- **Author(s)**: Masahiro Kobayashi, Masakiyo Miyazawa, Yutaka Sakuma
- **Copyright**: Copyright © 2026 Masahiro Kobayashi, Masakiyo Miyazawa, Yutaka Sakuma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02705 (`arXiv:2601.02705v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized under standard Lean axioms**: all analytical definitions, propositions, lemmas, theorems, and corollaries across Sections 2–5 and Appendices A–B of `arXiv:2601.02705v1`:
  - State space, four-region partition, conservative generator $Q$, global balance equations, exact stationary distribution $\pi$, stability characterization ($\rho_2 < 1$), and closed-form formulas (`thr:sta exact`, repaired `rem:closed form`).
  - Exact component moment-generating functions $\psi_{i,j}(\theta)$ for both $\rho_1 \neq 1$ and $\rho_1 = 1$, and pushforward measures $\nu^{(n)}$ and $\nu_{i,j}^{(n)}$.
  - Heavy-traffic scaling framework, binomial asymptotic expansions (`lem:expand lem`), normalization asymptotics $\sqrt{n}\,\pi^{(n)}(0, 1)$ (`lem:n pin 0`), limiting density $f = f_{1,1} + f_{2,1} + f_{1,2} + f_{2,2}$ and probability measure $\nu$, component/total MGF convergence, weak convergence $\nu^{(n)} \Rightarrow \nu$ (`thr:main`), and continuity-set convergence $\nu_{i,j}^{(n)}(E) \to \nu_{i,j}(E)$.
  - Mean convergence $\mathbb{E}[L^{(n)} / \sqrt{n}] \to \int_0^\infty x \, \nu(dx)$ (`lem:mean dif`), uniform integrability tail bound, idle-probability mean scaling (`cor:asy Ln`), closed-form limiting mean, asymptotic ratio justification of the practical mean approximation, and concrete joint non-vacuity witnesses for both the Section 5 parameter family ($b_1 = 1, b_2 = -1, \widetilde{\ell}_d = 3, \widetilde{\ell}_u = 10, \rho_{12}^{(n)} = 0.8 - 1/\sqrt{n}$ for $n \ge 2$) and the critical $b_1 = 0$ regime.
- **Outside scope**: numerical decimal evaluations and plots in Table 1 and Figures 1–3 of `arXiv:2601.02705v1` are not reproduced as floating-point tables; instead, exact symbolic proofs establish the asymptotic ratio convergence $\mathbb{E}[L^{(n)}] / ((-b_2/(1 - \rho_2^{(n)}))\int_0^\infty x\,\nu(dx)) \to 1$ and confirm that the Section 5 parameter choice satisfies all heavy-traffic hypotheses.
- **Source discrepancies**: minor statement and proof discrepancies in the compiled preprint (such as the $S_{2,2}$ exponent shift in Remark 2.1, the $\ell_d = 1$ boundary balance collision, omitted $\rho_1 e^\theta \neq 1$ boundary guards, Borel vs. continuity-set convergence for $\nu_{i,j}^{(n)}$, and typographical exponent/factor shifts in Section 4, Section 5, and Appendix B) are documented with compiling Lean counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2601_02705/Errata.lean).

## Module Map

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2601_02705/Basic.lean) | Section 2 | `BackgroundState`, `QueueState`, `S11Set`–`S22Set`, `rateMatrix`, `hasSum_rateMatrix_right`, `IsStationaryBalance`, `balanceResidual`, `rho1`, `rho2`, `rho12`, `phiAux` |
| [`Stationary.lean`](Papers/arxiv_2601_02705/Stationary.lean) | Section 2, Appendix A | `stationaryWeight`, `stationaryNormSum`, `piZero`, `stationaryPi`, `isStationaryBalance_stationaryPi`, `hasSum_stationaryPi`, `stationaryPi_unique`, `exists_stationary_distribution_iff`, `stationaryPi_S21_eq`, `stationaryPi_S12_eq`, `stationaryPi_S22_eq`, `piZero_eq_closed` |
| [`StationaryMeasure.lean`](Papers/arxiv_2601_02705/StationaryMeasure.lean) | Sections 2–5 | `stationaryMeasure`, `stationaryProbMeasure`, `scaledQueueLengthRV`, `scaledQueueLengthMeasure`, `scaledQueueLengthProbMeasure`, regionwise expectation identities, exponential and first-moment integrability |
| [`LimitDensity.lean`](Papers/arxiv_2601_02705/LimitDensity.lean) | Sections 3–5, Appendix B | `limitC0`, `f11`–`f22`, `limitDensity`, `limitComponentPhi11`–`limitTotalPhi`, `limitCompMeasure11`–`limitMeasure`, `limitNu`, `hasPDF_limitNu`, `integral_id_limitNu_eq_closed` |
| [`Asymptotics.lean`](Papers/arxiv_2601_02705/Asymptotics.lean) | Sections 3–4 | `IsHeavyTraffic`, `isHeavyTraffic_iff_tendsto`, `exists_isHeavyTraffic`, `exists_binomial_expand_one`, `exists_binomial_expand_two`, `IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed` |
| [`Mgf.lean`](Papers/arxiv_2601_02705/Mgf.lean) | Sections 2, 4 | `scaledCompMeasure11`–`scaledCompMeasure22`, `scaledQueueLengthMeasure_eq_sum_comp`, `psiComp11`–`psiTotal`, `varphiComp11`–`varphiTotal`, `piZero_eq_piZeroClosed` |
| [`DiffusionLimit.lean`](Papers/arxiv_2601_02705/DiffusionLimit.lean) | Sections 3–4, Appendix B | `IsHeavyTraffic.tendsto_varphiComp11`–`tendsto_varphiTotal`, `mgfIntervalRadius`, `IsHeavyTraffic.tendsto_scaledQueueLengthProbMeasure`, `IsHeavyTraffic.tendstoInDistribution_scaledQueueLengthRV`, `IsHeavyTraffic.tendsto_scaledQueueLengthMeasure_of_null_frontier` |
| [`ComponentConvergence.lean`](Papers/arxiv_2601_02705/ComponentConvergence.lean) | Section 4 | `scaledCompFiniteMeasure11`–`22`, `limitCompFiniteMeasure11`–`22`, `IsHeavyTraffic.tendsto_scaledCompFiniteMeasure11`–`22`, `IsHeavyTraffic.tendsto_scaledCompMeasure11_of_null_frontier`–`22` |
| [`MeanConvergence.lean`](Papers/arxiv_2601_02705/MeanConvergence.lean) | Section 5 | `expectedQueueLength`, `integral_id_limitNu_pos`, `IsHeavyTraffic.tendsto_expectedQueueLength_div_sqrt`, `IsHeavyTraffic.tendsto_iSup_setIntegral_Ici_scaledQueueLengthMeasure`, `IsHeavyTraffic.tendsto_piZero_mul_expectedQueueLength`, `IsHeavyTraffic.tendsto_expectedQueueLength_div_approx`, `section5Example_joint_main_theorems`, `criticalExample_joint_main_theorems` |
| [`Errata.lean`](Papers/arxiv_2601_02705/Errata.lean) | Sections 2, 4, 5, Appendix B | Compiling Lean counterexamples on genuine `QueueState` and `IsHeavyTraffic` objects for every item in `## Formalization Notes` |
