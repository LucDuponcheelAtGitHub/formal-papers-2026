# A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator (`arXiv:2606.06756`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu**, *"A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator"*, `arXiv:2606.06756`.

## Formalization Notes

- **Paper**: *A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*
- **Authors**: Regina S. Burachik, C. Yalçın Kaya, Xuemei Liu
- **Source**: `arXiv:2606.06756v2` (https://arxiv.org/abs/2606.06756, `PDP_DI.tex`, submitted 2026-06-12)

All counterexamples and amended statements below are formalized on the canonical Hilbert carrier
`L2Unit := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))` inside
`namespace Papers.arxiv_2606_06756` under standard Lean axioms (`Papers/arxiv_2606_06756/Errata.lean`,
`DualCharacterization.lean`, and `ExactPenalty.lean`).

---

### 1. Table 2 (`\label{table:thm_9cases}`, `PDP_DI.tex:594`), Case 4 Control Slope

- **Compiled statement**: Row 4, column `(B)` of Table 2 (`PDP_DI.tex:594`) prints
  $u_c^{(4)}(t) = c t + 2 c$ for $(\mathrm{sign}(h_1(u_c)), \mathrm{sign}(h_2(u_c))) = (-, -)$ and
  $(r_1, r_2, c) \in V^4$. By contrast, the Appendix proof of Case 4 (`PDP_DI.tex:1652`) derives
  $u_c^{(4)}(t) = -c t + 2 c$ from $\alpha_1 = -1$ and $\alpha_2 = -1$ via $a = c \alpha_1 = -c$ and
  $b = -c(\alpha_1 + \alpha_2) = 2 c$.
- **Counterexample (`Errata.lean`)**:
  - `counterexample_table2_case4_printed_slope`: for boundary data
    $(s_0, s_f, v_0, v_f) = (0, 1, 0, 1)$ (giving $(r_1, r_2) = (-1, -1)$) and $c = 1/2 > 0$,
    $(-1, -1, 1/2) \in V^4$ and the unique minimizer `diMinimizer (-1) (-1) (1/2)` has sign pair
    $(-1, -1)$, equals `affineL2 (-1/2) 1`, strictly beats the printed candidate
    `affineL2 (1/2) (2 * (1/2))` in `diLagrangian`, and satisfies $h_2 < 0$ whereas the printed
    candidate has $h_2 > 0$.
  - `table2_case4_printed_ne_diMinimizer` and `diLagrangian_lt_printed_of_mem_V4`: for every
    $(r_1, r_2, c) \in V^4$, `diMinimizer r₁ r₂ c = affineL2 (-c) (2 * c)` and
    `diMinimizer r₁ r₂ c ≠ affineL2 c (2 * c)`.
- **Formalization**: `caseSlope 3 r₁ r₂ c = -c` and `caseControl 3` (`DualCharacterization.lean`) use
  the Appendix formula $u_c^{(4)}(t) = -c t + 2 c$, for which Theorem 3.1 holds across all of $V^4$.

---

### 2. Theorem 3.1 (`\label{th:dualCarUnconstrIFF}`, `PDP_DI.tex:578`) and Appendix Step 2 (`PDP_DI.tex:1910--1915`), Switching Boundaries

- **Compiled statement**: Theorem 3.1 states that for every $c > 0$ and every $i \in \{1, \dots, 9\}$,
  conditions `(iA)` (sign pair of $(h_1(u_c), h_2(u_c))$), `(iB)` ($u_c = u_c^{(i)}$), and `(iC)`
  ($(r_1, r_2, c) \in V^i$ and $q(c) = q^{(i)}(c)$) are equivalent. Step 2 of the Appendix proof
  (`PDP_DI.tex:1910--1915`) argues `(iB) → (iA)` by claiming that $(a^{(j)}, b^{(j)}) \ne (a^{(s)}, b^{(s)})$
  whenever $j \ne s$.
- **Discrepancy and counterexamples (`Errata.lean`)**: Because $c \mapsto u_c$ is continuous across
  switching values of $c$ where one component of $h(u_c)$ reaches zero, adjacent case formulas
  coincide at the boundary while the sign vector already belongs to the zero-component case:
  - `counterexample_thm31_case1B_not_case1A`: for $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$
    ($(r_1, r_2) = (1, 1)$) and $c = 2/3 > 0$, `(1B)` holds because
    `diMinimizer 1 1 (2/3) = caseControl 0 1 1 (2/3) = caseControl 6 1 1 (2/3) = affineL2 (2/3) (-4/3)`,
    whereas $h_2(u_{2/3}) = 0$, so `(1A)` and `(1C)` do not hold (`(1, 1, 2/3) ∈ VSet 6` and
    `(1, 1, 2/3) ∉ VSet 0`).
  - `counterexample_thm31_case7B_not_case7A`: at $(r_1, r_2) = (1, 1)$ and $c = 6 > 0$, `(7B)` holds
    (`diMinimizer 1 1 6 = caseControl 6 1 1 6 = affineL2 6 (-4)`), while $h(u_6) = (0, 0)$, so `(7A)`
    and `(7C)` do not hold (`(1, 1, 6) ∈ VSet 8` and `(1, 1, 6) ∉ VSet 6`).
- **Adjusted formulation (`DualCharacterization.lean`, `Errata.lean`)**:
  - `(iA) ↔ (iC)` holds unconditionally for all $c > 0$ and all $i \in \{1, \dots, 9\}$
    (`caseSign_diMinimizer_iff_mem_VSet_and_dual`, `caseSign_diMinimizer_iff_mem_VSet`), and both
    imply `(iB)` (`caseSign_eq_imp_control_vset_dual`, `diMinimizer_eq_of_mem_VSet`).
  - `(9A) ↔ (9B) ↔ (9C)` holds unconditionally for all $c > 0$ (`case9_tfae`).
  - Full three-way equivalence `(iA) ↔ (iB) ↔ (iC)` for all $i \in \{1, \dots, 9\}$ holds at every
    non-switching parameter `IsNonSwitching r₁ r₂ c` (`case_equiv_of_isNonSwitching`), while `(iB)`
    alone is characterized for every $c > 0$ by subgradient feasibility (`diMinimizer_eq_caseControl_iff`)
    and topological closure of the active interval (`caseControl_eq_diMinimizer_iff_closure_one_one`).

---

### 3. Corollary 3.2(ii) (`\label{cor:solution_exactParameter_p1}`, `PDP_DI.tex:925--940`), Least Exact Penalty Parameter at $(r_1, r_2) = (0, 0)$

- **Compiled statement**: Lines 925--929 define an exact penalty parameter and a least exact penalty
  parameter as strictly positive numbers ($c^* > 0$, $\bar{c} > 0$), and Corollary 3.2(ii) states that
  $\bar{c} = \max\{\lvert 12 r_1 - 6 r_2 \rvert, \lvert -6 r_1 + 4 r_2 \rvert\}$ is the least exact
  penalty parameter for Problem (P).
- **Counterexample (`Errata.lean`)**:
  - `counterexample_cor32_pos_least_exact_zero_zero` and
    `not_exists_isPosLeastExactPenaltyParam_zero_zero`: for non-stationary constant-velocity boundary
    data $(s_0, s_f, v_0, v_f) = (0, 1, 1, 1)$ ($x_1(t) = t$, $x_2(t) = 1$, $u(t) = 0$),
    $(r_1, r_2) = (0, 0)$ (Region XIII) gives $\bar{c}(0, 0) = 0$. Moreover, because $u = 0$ solves
    Problem (P) and minimizes $L(\cdot, c)$ for every $c > 0$, no strictly positive real number
    satisfies `Optimization.IsPosLeastExactPenaltyParam` at $(r_1, r_2) = (0, 0)$.
- **Adjusted formulation (`ExactPenalty.lean`, `Errata.lean`)**:
  - Allowing $\bar{c} \ge 0$ (`Optimization.IsLeastExactPenaltyParam`), `isLeastExactPenaltyParam_cBar`
    holds unconditionally for all $(r_1, r_2) \in \mathbb{R}^2$.
  - Requiring strict positivity $\bar{c} > 0$ (`Optimization.IsPosLeastExactPenaltyParam`),
    `isPosLeastExactPenaltyParam_cBar_iff` and `exists_isPosLeastExactPenaltyParam_iff` hold if and
    only if $(r_1, r_2) \ne (0, 0)$ (equivalently, $(s_f - s_0, v_f) \ne (v_0, v_0)$).

---

### 4. Remark 3.5 (`\label{rem:Newton_PDP_P1}`, `PDP_DI.tex:1282`), Dual Solution Threshold Typo

- **Compiled statement**: For the Section 3.4/3.5 worked example $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$
  ($(r_1, r_2) = (1, 1)$), Remark 3.5 (`PDP_DI.tex:1282`) writes *"Note that $q'(c) = 0$ near the
  solution $c^* \ge 2$"*, writing the optimal dual value $\bar{q} = 2$ in place of the least exact
  penalty threshold $\bar{c}(1, 1) = 6$.
- **Counterexample (`Errata.lean`)**:
  - `counterexample_rem35_c_star_ge_two` and `counterexample_rem35_mem_Ico_two_six`: for every
    $c \in [2, 6)$, $q(c) < 2$, $q'(c) = (6 - c)/12 > 0$, and $u_c \notin \mathrm{Sol}(P)$; in
    particular at $c = 2$, $q(2) = 4/3 < 2$, $q'(2) = 1/3 \ne 0$, and $h(u_2) = (1/3, 0) \ne (0, 0)$.
- **Adjusted formulation (`Errata.lean`)**: `rem35_dual_solution_iff_six_le` (and in general
  `dual_solution_tfae_of_pos`) proves that for $c > 0$, $q(c) = 2$, dual optimality
  `IsMaxOn (diDualFun 1 1) (Set.Ici 0) c`, and vanishing derivative `HasDerivAt (diDualFun 1 1) 0 c`
  are all equivalent to $c \ge 6$ ($c \ge \bar{c}(r_1, r_2)$ in general).

## Source & Attribution

- **Title**: *A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*
- **Author(s)**: Regina S. Burachik, C. Yalçın Kaya, Xuemei Liu
- **Copyright**: Copyright © 2026 Regina S. Burachik, C. Yalçın Kaya, Xuemei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06756 (`arXiv:2606.06756`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, tables, and algorithmic convergence results in `arXiv:2606.06756` (`PDP_DI.tex`) are formalized inside `namespace Papers.arxiv_2606_06756` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses. Numerical plots in Figures 1–6 are represented mathematically via their exact closed-form state/control formulas, region partitions, trajectory segments, rational PDP/Polyak iterates, and common intersection properties.

## Canonical Carriers & Shared Prerequisites

- **Control space**: `L2Unit := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))` from Mathlib's `Lp` Hilbert space library.
- **Clarke generalized gradient on Hilbert spaces**: `VariationalAnalysis.clarkeGradSubdiff` from `PaperLib.Optimization.VariationalAnalysis.HilbertClarke` and coercive Hilbert minimization from `PaperLib.Analysis.Variational.DirectMethod`.
- **Exact-penalty duality, PDP step-size bounds, and Polyak–Newton steps**: `PaperLib.Optimization.ExactPenalty.Duality` (`Optimization.penaltyLagrangian`, `Optimization.penaltyDualFun`, `Optimization.IsExactPenaltyParam`, `Optimization.IsLeastExactPenaltyParam`, `Optimization.IsPosLeastExactPenaltyParam`, `Optimization.hasDerivAt_penaltyDualFun_of_isMinOn`, `Optimization.pdpUpdate`, `Optimization.exists_ge_of_not_summable_pdp2`, `Optimization.polyakPenaltyStep`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_06756.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2606_06756`. |
| `Papers/arxiv_2606_06756/Problem.lean` | Section 2.1 integral constraint reformulation (`diState1`, `diState2`, `diH`), $\ell_1$-penalized Lagrangian `diLagrangian`, dual function `diDualFun`, and Section 2.3 unique optimal control `optControlL2` and value `diMinVal`. |
| `Papers/arxiv_2606_06756/Subdifferential.lean` | Remark A.1 Riesz Fréchet derivative, Lemma A.1 double-integrator functional derivative, Section 2.4 Clarke subdifferential chain rule, and Lemma 3.1 strong convexity, unique minimizer `diMinimizer`, and subgradient optimality characterization. |
| `Papers/arxiv_2606_06756/Regions.lean` | Section 3.1 Table 1 partition `SRegion`/`regionSet` of $\mathbb{R}^2$ into Regions `I`–`XIII`, threshold `cBar`, and sets `V1`–`V9` (`VSet`). |
| `Papers/arxiv_2606_06756/Partition.lean` | Remark 3.1, Lemma 3.2 (`VSet_pairwise_disjoint`), Remark 3.2 (`existsUnique_mem_VSet_of_pos`), Table 3 regional interval characterizations, and boundary-condition example classification. |
| `Papers/arxiv_2606_06756/DualCharacterization.lean` | Table 2 closed-form controls and dual pieces across Cases 1–9 (`caseSign`, `caseControl`, `caseDual`, `caseZTraj`) and Theorem 3.1 (`caseSign_diMinimizer_iff_mem_VSet_and_dual`, `case9_tfae`, `case_equiv_of_isNonSwitching`). |
| `Papers/arxiv_2606_06756/ExactPenalty.lean` | Table 3 and Remark 3.3 regional dual functions, Corollary 3.1, Remark 3.4, Corollary 3.2 (`isLeastExactPenaltyParam_cBar`, `isPosLeastExactPenaltyParam_cBar_iff`), Lipschitz regularity of `c ↦ diMinimizer`, and envelope derivative `hasDerivAt_diDualFun`. |
| `Papers/arxiv_2606_06756/Trajectories.lean` | Section 3.2 constraint residual trajectory `zTraj`, continuity on $[0, \infty)$, parametric and Cartesian equations (Tables 6–7), and piecewise-linear segments and junctions across Regions `I`–`XII` (Tables 4–5). |
| `Papers/arxiv_2606_06756/Algorithm.lean` | Section 2.2 Algorithm 1 (`IsPDP1Seq`, `IsPDP2Seq`) strict dual ascent and finite termination, Section 3.4 Table 8 rational iterates and Figure 4 intersection $u_c(1/2) = -1$ for $c \ge 2/3$, and Section 3.5 / Remark 3.5 Polyak–Newton identity, linear $1/2$ rate, and 23-iteration verification. |
| `Papers/arxiv_2606_06756/Errata.lean` | Certified `L2Unit` counterexamples and adjusted formulations for the four statement discrepancies documented in `## Formalization Notes`. |
