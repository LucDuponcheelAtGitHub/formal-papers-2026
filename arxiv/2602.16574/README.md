# Optimal Bounds for Numerical Approximations of Finite Horizon Problems Based on Dynamic Programming Approach (`arXiv:2602.16574v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies identified while formalizing Javier de Frutos and Julia Novo, *Optimal bounds for numerical approximations of finite horizon problems based on dynamic programming approach* (`arXiv:2602.16574v1`), together with machine-checked counterexamples in `Papers/arxiv_2602_16574/ErrataScheme.lean` and `Papers/arxiv_2602_16574/Errata.lean` (all proved under standard Lean axioms on canonical conforming meshes `TaylorHood.unitSquareOpen` / `TaylorHood.uniformTriMesh` while verifying all standing assumptions of the paper).

---

### 1. Discrete Cost Terminal Discount Factor and Time-Step Positivity (Eq. (17), Theorem 1)

- **Source location**: `finite_horizon_rev.tex:178-180` (Eq. (17)), `finite_horizon_rev.tex:167-171` (Eq. (16)), `finite_horizon_rev.tex:201-209` (Theorem 1), `arXiv:2602.16574v1`.
- **Note**:
  1. Eq. (17) (`finite_horizon_rev.tex:179-180`) writes the terminal payoff weight as `e^{-\lambda(T - t_n)}`, whereas Eq. (16) (`finite_horizon_rev.tex:168-171`) and Theorem 1 (`finite_horizon_rev.tex:204-207`) propagate the one-step discount factor `\delta_h = 1 - \lambda h`. Across `N - n` discrete steps, Theorem 1 produces terminal weight `\delta_h^{N - n}`, which differs from `e^{-\lambda(T - t_n)}` whenever `\lambda > 0` and `h > 0`. With the literal `e^{-\lambda(T - t_n)}` terminal factor (`discreteValueWPaper`), Theorem 1 fails even for `N = 1`, `f = 0`, `L = 0`, `g = 1`, `U = {0}`, `\lambda = 1/2`, `T = 1` (`e^{-1/2} \ne 1/2`).
  2. Eq. (16), Theorem 1, and Lemma 1 (`finite_horizon_rev.tex:168-171, 201-209, 232-238`) omit the nonnegativity condition `\delta_h = 1 - \lambda h \ge 0` (i.e., `\lambda h \le 1`). When `\delta_h < 0`, multiplying `w_{h,k}^{n+1}` by `\delta_h` reverses the inequality inside `\inf`, causing Theorem 1 to fail even when `\lambda \ge 0` (`N = 2`, `T = 4`, `\lambda = 1`, `h = 2`, `\delta_h = -1`, giving `-2 \ne 0`).
- **Counterexamples**:
  - `Papers.arxiv_2602_16574.erratum_discreteValueWPaper_violates_dpp` (`ErrataScheme.lean`)
  - `Papers.arxiv_2602_16574.erratum_neg_deltaH_violates_dpp` (`ErrataScheme.lean`)
- **Formalization**:
  - `Defs.lean` defines both the literal functional (`discreteCostPaper`, `discreteValueWPaper`) and the geometrically consistent functional with `\delta_h^{N - n}` terminal weight (`discreteCost`, `discreteValueW`).
  - Under the explicit hypothesis `0 ≤ deltaH t₀ T N lam` (alongside `0 ≤ lam`), `ConsistencyLemma.lean` proves Lemma 1, Eq. (21), for both `discreteCost` (`abs_continuousCost_sub_discreteCost_le`) and `discreteCostPaper` (`abs_continuousCost_sub_discreteCostPaper_le`), and `DiscreteScheme.lean` proves Theorem 1 (`discreteValueW_dpp`, `discreteValueW_dpp_vertex`) for `discreteValueW`.

---

### 2. Literal Theorem 2 Characterization

- **Source location**: `finite_horizon_rev.tex:211-218` (Theorem 2), `arXiv:2602.16574v1`.
- **Note**: Theorem 2 asserts three properties that fail in general under the standing assumptions:
  1. Setting `u_n^{i,j} = 0` when `\mu_i(\hat{y}_j) = 0` (`finite_horizon_rev.tex:217`) need not lie in `U` when `0 \notin U`. (Any element of `U`, such as `u_n^i`, preserves admissibility without changing Eq. (19).)
  2. Setting `u_n^{i,j} = u_n^i` for *all* `n \le j \le N - 1` (`finite_horizon_rev.tex:217`) reuses step-`n` nodal minimizers at later time steps `j > n`. On non-autonomous problems (`L(x, u, s) = (1 - 2s) u_0`), even at a mesh node `P` and with `0 \in U`, freezing the step-`0` minimizer at step `1` yields an `O(1)` suboptimality gap (`discreteCost - discreteValueW \ge 2`).
  3. Claiming that nodal DPP minimizers `{u_n^i}` realize the infimum defining `w_{h,k}^n(x)` at *arbitrary* off-node points `x \in \overline{\Omega}` (`finite_horizon_rev.tex:215-217`) does not hold even for `N = 1`, `n = 0`, autonomous `f` and `L`, and `0 \in U`: when `f` varies spatially and `g` is non-affine (`g(y) = |y_0 - 1/2|`), feeding the nodal DPP minimizers at `x = (1/4, 0)` strictly exceeds `discreteValueW` (`0 < 1/8`).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2602_16574.erratum_th2_zero_outside_support` (`Errata.lean`)
  - `Papers.arxiv_2602_16574.erratum_th2_frozen_time_index` (`Errata.lean`)
  - `Papers.arxiv_2602_16574.erratum_th2_fails_off_nodes` (`Errata.lean`)
- **Formalization scope**: Because literal off-node and time-stationary optimality in Theorem 2 admits counterexamples under the standing assumptions, it is not formalized as a global characterization; downstream results that depend on it—literal off-node nodal-minimizer optimality for `discreteValueW` (`finite_horizon_rev.tex:215-217`), `w_{h,k}^n ∈ V^k` and `w_{h,k}^n = v_{h,k}^n` (`finite_horizon_rev.tex:219-220`), and Theorem 3 applied to `fullyDiscreteV` (`v_{h,k}^n`)—are omitted. Instead, `DiscreteScheme.lean` proves nodewise DPP minimizer existence (`exists_nodewise_dpp_minimizers`) and the valid vertex one-step extension property (`exists_min_discreteCost_at_vertex_extending`).

---

### 3. `w_{h,k}^n \in V^k`, `w_{h,k}^n = v_{h,k}^n`, and `O(h + k)` Convergence of `v_{h,k}^n`

- **Source location**: `finite_horizon_rev.tex:219-220` (`w_{h,k}^n \in V^k`, `w_{h,k}^n = v_{h,k}^n`), `finite_horizon_rev.tex:391-402` (Theorem 3, Eq. (34)), `finite_horizon_rev.tex:579-583` (Remark 1), `arXiv:2602.16574v1`.
- **Note**:
  1. Relying on Theorem 2 off nodes, `finite_horizon_rev.tex:219-220` claims that `w_{h,k}^n \in V^k` and hence `w_{h,k}^n = v_{h,k}^n`. Under all standing assumptions (`N = 2`, `T = 1/2`, `\lambda = 0` on `(0, 1)^2`), `discreteValueW ... 2 1` is not in `lagrangeSimplexSubmodule Ω mesh 1` (`V^k`) and `discreteValueW ... 2 0 (0, 0) \ne fullyDiscreteV ... 2 0 (0, 0)` (`0 \ne 1/8`).
  2. Consequently, Theorem 3, Eq. (34), cannot be transferred from `w_{h,k}^n` (`discreteValueW`) to `v_{h,k}^n` (`fullyDiscreteV`): for `f(y, u, s) = (\min(1, 4(1 - y_0)), 0)`, `L = 0`, `g(y) = |y_0 - 1/4|`, `U = {0}` (so `L_u = 0`), `T = 1/4`, `N = 2m`, and uniform triangulation `4m`, all standing hypotheses hold with `(h, k)`-independent constants, yet `fullyDiscreteV` at `x = (0, 1/2)` satisfies
     `|v_{h,k}^0(0, 1/2) - v((0, 1/2), 0)| = \binom{2m}{m} / (4 \cdot 4^m) \ge 1 / (4 \sqrt{4m + 1})`,
     an `\Omega(m^{-1/2}) = \Omega(\sqrt{h} + \sqrt{k})` lower bound that strictly exceeds `C_1 h + C_2 k = O(1/m)` for sufficiently large `m`.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2602_16574.erratum_discreteValueW_not_in_Vk_and_ne_fullyDiscreteV` (`Errata.lean`)
  - `Papers.arxiv_2602_16574.erratum_fullyDiscreteV_fails_linear_convergence` (`Errata.lean`)
- **Formalization scope**: The identification `w_{h,k}^n = v_{h,k}^n` (`finite_horizon_rev.tex:219-220`) and the `0 ≤ n ≤ N - 1` convergence statements of Theorem 3, Eq. (34), and Remark 1 (`finite_horizon_rev.tex:579-583`) read for `fullyDiscreteV` (`v_{h,k}^n`) are omitted. Both Theorem 3 (`abs_discreteValueW_sub_continuousValue_le`, `exists_optimal_discreteCtrl_abs_discreteValueW_sub_le`) and Remark 1 (`abs_discreteValueW_sub_continuousValue_le_rpow`, `abs_discreteValueW_sub_continuousValue_le_rpow_of_diam_le_one`) are proved in full in `MainTheorem.lean` for the variational discrete value function `discreteValueW` (`w_{h,k}^n`), and the terminal time bound at `n = N` (`finite_horizon_rev.tex:379`) is proved for both `discreteValueW` and `fullyDiscreteV`.

---

### 4. Appendix Lemma 2, Eq. (49), and Theorem 3 Proof with Stationary Nodal Controls `u_n^j`

- **Source location**: `finite_horizon_rev.tex:412-416` (Theorem 3 proof), `finite_horizon_rev.tex:587-610, 644` (Appendix Lemma 2, Eq. (49)), `arXiv:2602.16574v1`.
- **Note**: In both the Theorem 3 lower bound and Appendix Lemma 2, the sequence `\bu = \{u_n, \dots, u_{N-1}\}` is written as `u_l = \sum_{j=1}^{n_s} \mu_j(\hat{y}_l) u_n^j` using the time-`n` nodal minimizers `{u_n^j}` at every step `l \ge n` (with Eq. (35) likewise measuring spatial quotients at step `n` only). On non-autonomous problems (`L(x, u, s) = (1 - 2s) u_0`), using the step-`0` nodal minimizer `uNode₀ = (-1)` (`L_u = 0`) at all steps produces an `O(1)` error `discreteCost - discreteValueW = 2` on every uniform mesh `m_mesh \ge 1`.
- **Counterexample**:
  - `Papers.arxiv_2602_16574.erratum_appendix_stationary_u` (`Errata.lean`)
- **Formalization**: `InterpolationAppendix.lean` defines the time-varying interpolated feedback sequence `discreteFeedbackCtrlSeq` evaluating `uArr l` at step `l`, together with the space-time Lipschitz quotient `discreteCtrlLip` over `n \le l < N` (`finite_horizon_rev.tex:399`, Eq. (35) generalized to time-dependent `uArr`). Under these definitions, Appendix Lemma 2 (`abs_discreteCost_feedback_sub_le`, `abs_discreteCostPaper_feedback_sub_le`) and the Theorem 3 lower bound (`continuousValue_sub_discreteValueW_le`) hold under standard Lean axioms.

---

### 5. Tacit Convexity Assumptions on `U` and `closure Ω`

- **Source location**: `finite_horizon_rev.tex:105` (compact `U`), `finite_horizon_rev.tex:158-161` (Eq. (15)), `arXiv:2602.16574v1`.
- **Note**:
  1. Without convexity of `U`, nodal `P_1` interpolation of `U`-valued nodal controls can leave `U`, breaking admissibility of the feedback control in Theorem 3 and Appendix Lemma 2 (`U = {(-1), (1)}` produces interpolant `0 \notin U`).
  2. Without convexity of `closure Ω`, `P_1`-interpolated Euler steps can leave `closure Ω`, and step-`h` invariance (Eq. (15)) need not imply substep invariance `\tau < h` needed for continuous trajectory viability (`closure Ω_L` on an L-shaped domain satisfies `IsInwardDyn` at `h = 1` yet violates it at `h = 1/2`).
- **Counterexamples**:
  - `Papers.arxiv_2602_16574.erratum_nonconvex_U` (`ErrataScheme.lean`)
  - `Papers.arxiv_2602_16574.erratum_nonconvex_Omega_inward` (`ErrataScheme.lean`)
- **Formalization**: Explicit hypotheses `Convex ℝ U` and `Convex ℝ (closure Ω)` are included in the corresponding continuous viability, discrete trajectory invariance, consistency, appendix interpolation, and main convergence theorems.

## Source & Attribution

- **Title**: *Optimal bounds for numerical approximations of finite horizon problems based on dynamic programming approach*
- **Author(s)**: Javier de Frutos, Julia Novo
- **Copyright**: Copyright © 2026 Javier de Frutos, Julia Novo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16574 (`arXiv:2602.16574v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Verification Scope

This formalization covers Javier de Frutos and Julia Novo, *Optimal bounds for numerical approximations of finite horizon problems based on dynamic programming approach* (`arXiv:2602.16574v1`, source in `finite_horizon_rev.tex`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem`s.

- **Sound and repaired theory proved in full**: All continuous problem definitions, Carathéodory ODE well-posedness and viability, the semi-Lagrangian `$P_1$` finite-element scheme (`discreteValueW` and `fullyDiscreteV`), Theorem 1 (discrete DPP for `discreteValueW` under `\delta_h^{N - n}` terminal discounting and `0 ≤ \delta_h`), vertex attainment and one-step vertex extension for Theorem 2, Lemma 1 (`O(h + k)` consistency for both `discreteCost` and `discreteCostPaper`), Appendix Lemma 2 (time-varying interpolated feedback comparison), Theorem 3 (`O(h + (1 + L_u) k)` convergence for `discreteValueW`), Remark 1 (`O(h + k^{1 - \alpha})` under `L_u ≤ C_u k^{-\alpha}`), terminal error at `t = T` for both `discreteValueW` and `fullyDiscreteV`, and a non-degenerate joint witness on `(0, 1)^2` are formalized on canonical `Mathlib` and `PaperLib` carriers.
- **Disproved claims and omitted dependents**: Three compiled claims in the source preprint (literal off-node/stationary Theorem 2, `w_{h,k}^n ∈ V^k` and `w_{h,k}^n = v_{h,k}^n`, and `O(h + k)` convergence of `fullyDiscreteV` in Theorem 3 / Remark 1) are formally disproved under standard Lean axioms in `Errata.lean` with all standing assumptions verified, and their strictly dependent downstream assertions are omitted rather than wrapped in false hypotheses (see `## Formalization Notes`).

---

## Module Architecture and Key Declarations

- **Shared `PaperLib` infrastructure**:
  - `PaperLib/NumericalAnalysis/FiniteElement/ConformingMesh/P1NodalInterp.lean`: vector/scalar `$P_1$` nodal interpolation `FiniteElement.p1NodalInterp`, `FiniteElement.p1NodalScalarInterp`, convexity preservation (`p1NodalInterp_mem_convex`), continuity (`continuousOn_p1NodalInterp`), `O(k)` nodal interpolation error (`norm_p1NodalInterp_sub_self_le`), shape-regular `(σ * L)`-Lipschitz continuity (`norm_p1NodalInterp_sub_le`), and unit-square non-vacuity (`exists_p1NodalInterp_nondegenerate`).
- **Paper modules (`Papers/arxiv_2602_16574.lean` and `Papers/arxiv_2602_16574/*.lean`, `namespace Papers.arxiv_2602_16574`)**:
  - `Defs.lean`: standing assumptions (`IsDynBounded`, `IsCostBounded`, `IsDynStateLip`, `IsDynTimeLip`, `IsDynCtrlLip`, `IsCostStateLip`, `IsCostTimeLip`, `IsCostCtrlLip`, `IsFinalCostLip`, `IsInwardDyn`, `HasConvexDynCostImage`), continuous definitions (`IsAdmissibleCtrl`, `IsStateTrajectory`, `continuousTrajectory`, `continuousCost`, `continuousValue`), and discrete semi-Lagrangian objects (`hstep`, `gridTime`, `deltaH`, `pcControl`, `interpDyn`, `interpCost`, `interpFinal`, `IsDiscreteCtrl`, `discreteTraj`, `discreteCost`, `discreteCostPaper`, `discreteValueW`, `discreteValueWPaper`, `fullyDiscreteV`).
  - `ContinuousProblem.lean`: Carathéodory ODE well-posedness (`existsUnique_isStateTrajectory`), trajectory Lipschitz estimate (`continuousTrajectory_norm_sub_le`), forward viability in `closure Ω` (`continuousTrajectory_mem_closure`), cost integrability, and `\varepsilon`-optimal control existence (`exists_eps_optimal_continuousCtrl`).
  - `DiscreteScheme.lean`: uniform discrete bounds, compactness/continuity (`continuousOn_discreteCost_prod`, `uniformContinuousOn_discreteValueW`), attainment (`exists_min_discreteCost`), Theorem 1 DPP (`discreteValueW_dpp`, `discreteValueW_dpp_vertex`, `exists_min_discreteValueW_vertex`), Theorem 2 vertex results (`exists_nodewise_dpp_minimizers`, `exists_min_discreteCost_at_vertex_extending`), and `fullyDiscreteV` vertex attainment (`continuousOn_fullyDiscreteV`, `exists_min_fullyDiscreteV_vertex`).
  - `ConsistencyLemma.lean`: exponential/discount bounds (`abs_deltaH_pow_sub_exp_le`), trajectory consistency (`norm_continuousTrajectory_pcControl_sub_discreteTraj_le`), and Lemma 1 (`abs_continuousCost_sub_discreteCost_le`, `abs_continuousCost_sub_discreteCostPaper_le`).
  - `InterpolationAppendix.lean`: discrete nodal-control Lipschitz quotient (`discreteCtrlLip`), interpolated feedback sequence (`discreteFeedbackCtrlSeq`), trajectory stability (`norm_discreteTraj_feedback_sub_le`), and Appendix Lemma 2 (`abs_discreteCost_feedback_sub_le`, `abs_discreteCostPaper_feedback_sub_le`).
  - `MainTheorem.lean`: terminal error at `t = T` (`abs_discreteValueW_N_sub_continuousValue_T_le`, `abs_fullyDiscreteV_N_sub_continuousValue_T_le`), `(CA)` averaging (`exists_mean_dyn_cost_ctrl`), piecewise-constant surrogate estimate (`continuousCost_pcControl_mean_sub_le`), Theorem 3 (`abs_discreteValueW_sub_continuousValue_le`, `exists_optimal_discreteCtrl_abs_discreteValueW_sub_le`), Remark 1 (`abs_discreteValueW_sub_continuousValue_le_rpow`, `abs_discreteValueW_sub_continuousValue_le_rpow_of_diam_le_one`), and non-degenerate witness (`exists_mainTheorem_nondegenerate`).
  - `ErrataScheme.lean`: shared unit-square witness toolkit and formal counterexamples for Note 1 (`erratum_discreteValueWPaper_violates_dpp`, `erratum_neg_deltaH_violates_dpp`) and Note 5 (`erratum_nonconvex_U`, `erratum_nonconvex_Omega_inward`).
  - `Errata.lean`: formal counterexamples and disproofs for Note 2 (`erratum_th2_zero_outside_support`, `erratum_th2_frozen_time_index`, `erratum_th2_fails_off_nodes`), Note 3 (`erratum_discreteValueW_not_in_Vk_and_ne_fullyDiscreteV`, `erratum_fullyDiscreteV_fails_linear_convergence`), and Note 4 (`erratum_appendix_stationary_u`).
