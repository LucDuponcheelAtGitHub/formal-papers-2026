# Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (verified under standard Lean axioms) of the mathematical theory,
algorithms, invariants, certificates, and structural counterexamples of Thomas Schmelzer and
Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing*
(`arXiv:2608.30933v1`, submitted `2026-08-31`, updated `2026-09-01`).

## Formalization Notes

All references below are to the compiled LaTeX source of Thomas Schmelzer and Martin Stoll,
*Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing*
(`arXiv:2608.30933v1`, submitted `2026-08-31`, updated `2026-09-01`).

### 1. Equality-Constraint Complementarity in Proposition 2.3

- **Source location**: Section 2.3 (`sections/s2_problem.tex`), Proposition 2.3, referencing
  stationarity (3) and complementarity (6).
- **Note**: The second sentence of Proposition 2.3 states:
  > If $(x,\lambda)$ satisfies stationarity (3) and complementarity (6), then $\psi(\lambda) = f(x)$.

  However, complementarity (6) is explicitly restricted to inequality indices:
  $\lambda_i (c_i^\top x - b_i) = 0$ for $i > m_{\mathrm{eq}}$. In the proof of Proposition 2.3,
  the equality $b^\top \lambda = (Gx - a)^\top x$ invokes $c_i^\top x = b_i$ on the equality
  indices $i \le m_{\mathrm{eq}}$ as well. Without requiring complementarity (or primal equality
  $c_i^\top x = b_i$) on equality indices $i \le m_{\mathrm{eq}}$, the conclusion
  $\psi(\lambda) = f(x)$ does not follow even when $G \succ 0$, $C$ has full column rank, and
  the feasible set $\Omega$ is nonempty.
- **Lean counterexample**: `Papers.arxiv_2608_30933.errata_propDual_equality_counterexample`
  in `Papers/arxiv_2608_30933/Problem.lean`. With $n = m = m_{\mathrm{eq}} = 1$, $G = I_1 \succ 0$,
  $a = 0$, $C = I_1$ (injective), $b = (1)$ (nonempty feasible set $\{1\}$), $x = (2)$, and
  $\lambda = (2)$, both stationarity (`IsStationaryGI G a C x lam`) and inequality
  complementarity (`IsCompSlackGI 1 C b x lam`, vacuously since no index satisfies $1 \le i$)
  hold, yet $\psi(\lambda) = 0 \ne 2 = f(x)$.
- **Formalized statement**: `Papers.arxiv_2608_30933.dualObjGI_eq_qpObjGI_of_stationary_and_comp`
  in `Papers/arxiv_2608_30933/Problem.lean` proves `dualObjGI G a b C lam = qpObjGI G a x` under
  `G.PosDef`, `IsStationaryGI G a C x lam`, and full complementarity
  `∀ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i) = 0` across all indices (applied to working-set
  subproblem iterates in `dualObjGI_eq_qpObjGI_of_isSubproblemSol`).

### 2. Step-Length Comparison Under Reversed Equality Steps in Algorithm 1

- **Source location**: Section 4.3–4.4 (`sections/s4_iteration.tex`), Remark 4.3 and Algorithm 1
  (steps 9–10).
- **Note**: Under Remark 4.3, when an equality constraint $i_* \le m_{\mathrm{eq}}$ is violated
  from above ($s_{i_*} > 0$), the iteration moves along $-z$ with signed primal limit
  $t_2 = -|s_{i_*}| / (n_*^\top z) < 0$ and runs the dual ratio test of Section 4.3 against $-r$
  (yielding a nonnegative dual magnitude $\tau_1 \ge 0$, or equivalently a negative step limit
  $-\tau_1 \le 0$). In Algorithm 1, step 9 writes $t \leftarrow \min(t_1, t_2)$ and step 10
  branches on if $t_2 \le t_1$:
  - If $t_1 = \tau_1 > 0$ (nonnegative ratio bound) is compared directly with signed $t_2 < 0$,
    then $t_2 \le t_1$ and $\min(t_1, t_2) = t_2$ always select the full step even when the
    reversed dual limit $\tau_1 < |t_2|$ requires dropping an active inequality first, making an
    active inequality multiplier strictly negative.
  - Symmetrically, if $t_1 = -\tau_1 \le 0$ is also signed negatively, then $\min(-\tau_1, t_2)$
    would select the primal step whenever $-\tau_1 \ge t_2$ (i.e., $t_2 \le -\tau_1$), which
    inverts the condition on step 10 and enters the full-step branch precisely when a partial
    drop is required.
- **Lean counterexample**: `Papers.arxiv_2608_30933.errata_algGI_reverse_min_counterexample`
  in `Papers/arxiv_2608_30933/Iteration.lean`. With $n = m = 2$, $m_{\mathrm{eq}} = 1$,
  $G = I_2 \succ 0$, $a = 0$, invertible $C = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$,
  $b = (-3, 1)^\top$ (nonempty feasible set), working set $\mathcal{A} = (1)$, $x = (0, 1)^\top$,
  and $u = (1)$ satisfying `IsDualActiveState`, entering equality $0$ has $s_0 = 2 > 0$,
  $z = (1, 0)^\top \ne 0$, $r = (-1)$, signed $t_2 = -2$, primal magnitude $\tau_2 = 2$, and
  reversed dual magnitude $\tau_1 = 1 < \tau_2$. Evaluating `min(1, t2)` and `t2 ≤ 1` directly
  takes $t = -2$ and produces negative multiplier $u_0(-2) = -1 < 0$, whereas taking the partial
  step of magnitude $\min(\tau_1, \tau_2) = 1$ ($t = -1$) maintains dual feasibility
  ($u_0(-1) = 0 \ge 0$).
- **Amended algorithm and theorem**: `giInnerLoop` in `Papers/arxiv_2608_30933/Termination.lean`
  computes the nonnegative magnitudes $\tau_1$ against `if reverse then -r else r` and
  $\tau_2 = |s_{i_*}| / (n_*^\top z)$, branches on $\tau_2 \le \tau_1$, and applies the signed
  step $t = (\text{if reverse then } -1 \text{ else } 1)\,\min(\tau_1, \tau_2)$, preserving
  `IsDualActiveState` and finite termination unconditionally (`giInnerLoop_fullStep_invariant`,
  `runGI_terminates`).

### 3. IEEE-754 Extended Arithmetic and Signed-Zero Behaviour in Proposition 3.2

- **Source location**: Section 3.2 (`sections/s3_factorisation.tex`), Proposition 3.2.
- **Extended IEEE-754 arithmetic**: Beyond the unbounded-exponent binade theorems
  `rnGiVecZ_sign_flip` and `rnGiVecR_sign_flip`, `Papers/arxiv_2608_30933/Factorisation.lean`
  proves `extGiVecZ_sign_flip` and `extGiVecR_sign_flip` over `PaperLib`'s `ExtFloat` for any
  `BinaryFormat` (e.g. `binary64Format`), covering normal round-to-nearest-even, subnormal
  underflow / flush-to-zero, overflow to $\pm\infty$, and `NaN` (with nonzero diagonal `R i i ≠ 0`
  matching `IsUnit R`).
- **Signed-zero edge case (`+0.0` vs `-0.0`)**: Under IEEE-754-2019 §6.3 round-to-nearest-even
  (`IEEE754Float` in `Papers/arxiv_2608_30933/FactorisationIEEE.lean`), exact cancellation
  $a + (-a) = +0.0$ in $d_1 = J_1^\top n_*$ produces positive zero $+0.0$ regardless of operand
  order ($-a + a = +0.0$ as well). When $\hat{R}_{ii} = -R_{ii}$, dividing that cancelled $+0.0$
  by $\hat{R}_{ii}$ yields $-0.0$ whereas dividing by $R_{ii}$ yields $+0.0$, so $\hat{r}$ and $r$
  have the same mathematical value `0` (`toExtFloat = .finite 0`) but opposite zero sign bits.
- **Lean theorems and witness**: `Papers.arxiv_2608_30933.ieeeGiVecZ_sign_flip_toExtFloat` and
  `ieeeGiVecR_sign_flip_toExtFloat` establish unconditional numerical-value invariance (modulo zero
  sign bits via `toExtFloat`) across overflow, subnormal underflow, signed zero, and `NaN`;
  `ieeeGiVecZ_sign_flip_strict` and `ieeeGiVecR_sign_flip_strict` establish strict bit-for-bit
  invariance (including zero sign bits) under the non-cancellation predicate `IeeeSumNoZero`
  (jointly inhabited on `binary64Format` by `ieeeSignFlip_strict_nonvacuity_witness`); and
  `errata_propInvariance_signedZero_counterexample` constructs an explicit `Fin 2` `IsGIInvariant`
  witness where `r 0 = +0.0` (`.zero false`) and `rHat 0 = -0.0` (`.zero true`) in
  `binary64Format`.

## Source & Attribution

- **Title**: Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing (A working note)
- **Author(s)**: Thomas Schmelzer and Martin Stoll
- **Copyright**: Copyright © 2026 Thomas Schmelzer and Martin Stoll (retained by the authors under CC BY 4.0).
- **Source**: [arXiv:2608.30933](https://arxiv.org/abs/2608.30933) (`arXiv:2608.30933v1`, submitted `2026-08-31`, updated `2026-09-01`, arXiv `math.OC`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The underlying source work and this adaptation are provided on an "as-is" basis without warranties of any kind (see Section 5 of `CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all files under `Papers/arxiv_2608_30933/` and `README.md`, building on reusable optimization, numerical linear algebra, and IEEE-754 floating-point modules in `PaperLib/`) is an AI-generated adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source preprint into Lean 4, including repaired hypotheses and explicit counterexamples documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

- **Compiled Section Scope**: The source `quadprog_paper.tex` (`arXiv:2608.30933v1`, submitted `2026-08-31`, updated `2026-09-01`) includes compiled sections whose filenames jump across sections:
  - Sections 2–6 (`s2_problem.tex`–`s6_updates.tex`)
  - Section 7 (`s8_pdas.tex`)
  - Section 8 (`s9_sweep.tex`)
  - Section 9 (`s11_experiments.tex`)
  - Section 10 (`s12_portfolio.tex`)
  - Section 11 (`s13_conclusions.tex`) and unnumbered Reproducibility (`s14_reproducibility.tex`)
- **What is formalized vs. out of formal scope**: All mathematical definitions, propositions, lemmas, algorithms, structural theorems, and analytical portfolio/convergence results across compiled Sections 2–6, 7, 8, and 10 are formalized faithfully. Empirical benchmark timings, floating-point residual tables, software comparisons (`cvx-quadprog` 0.4.2, C reference, DAQP, OSQP, Clarabel), random-family statistics, and empirical S&P 500 / FTSE 100 market-data runs in Sections 1, 9, 10 (Tables/Figures), 11, and Reproducibility are empirical software evaluations outside the scope of formal mathematical theorems; instead, the formalization verifies the exact IEEE-754 sign-flip arithmetic invariance, general-constraint rank-deficiency and cycling obstructions, and concrete `Fin 2` end-to-end witnesses.

## Module Structure & Source Mapping

Package directory: [`Papers/arxiv_2608_30933/`](Papers/arxiv_2608_30933/). All paper declarations live in the `Papers.arxiv_2608_30933` namespace (building on reusable optimization, numerical linear algebra, and IEEE-754 floating-point modules in `PaperLib`).

| Compiled Source Section | Key Numbered Items | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |:--- |
| §2 The problem and its optimality conditions | Equations (2)–(9), Propositions 2.1–2.3, Remark 2.1 | [`Problem.lean`](Papers/arxiv_2608_30933/Problem.lean) | `qpObjGI`, `IsFeasibleGI`, `existsUnique_isOptimalGI_of_posDef`, `IsKKTGI`, `isOptimalGI_of_isKKTGI`, `eq_of_isKKTGI`, `dualHessian`, `posDef_dualHessian_iff_injective`, `subproblemPrimal_isSubproblemSol`, `isSubproblemSol_iff_eq`, `qpObjGI_unconstrainedMinGI`, `dualObjGI_le_lagrangianGI`, `concaveOn_dualObjGI`, `concaveOn_dualObjGI_dualFeasible`, `dualObjGI_eq_qpObjGI_of_stationary_and_comp`, `weak_duality_sandwich`, `errata_propDual_equality_counterexample` |
| §3 The matrix the solver carries | Propositions 3.1–3.2, Remark 3.1 | [`Factorisation.lean`](Papers/arxiv_2608_30933/Factorisation.lean) | `IsGIInvariant`, `coldStartJ`, `isGIInvariant_coldStart`, `isGIInvariant_of_foldedQR`, `R_transpose_mul_R_eq_dualHessian`, `upperTriangular_gram_unique_up_to_sign`, `range_splitJ2_eq_ker_transpose`, `splitJ1_eq_inv_mul_A_mul_inv`, `reducedInvHessian_eq_splitJ2_mul_transpose`, `eq_transform_of_isGIInvariant`, `giVecZ_eq_of_isGIInvariant`, `giVecR_eq_of_isGIInvariant`, `rnGiVecZ_sign_flip`, `rnGiVecR_sign_flip`, `extGiVecZ_sign_flip`, `extGiVecR_sign_flip` |
| §3 (IEEE-754-2019 signed zero) | Proposition 3.2 | [`FactorisationIEEE.lean`](Papers/arxiv_2608_30933/FactorisationIEEE.lean) | `IEEE754Float`, `ieeeSum`, `ieeeDot`, `ieeeMulVec`, `ieeeBackSub`, `ieeeGiVecZ_sign_flip_toExtFloat`, `ieeeGiVecR_sign_flip_toExtFloat`, `IeeeSumNoZero`, `ieeeGiVecZ_sign_flip_strict`, `ieeeGiVecR_sign_flip_strict`, `ieeeSignFlip_strict_nonvacuity_witness`, `errata_propInvariance_signedZero_counterexample` |
| §4 One iteration | Propositions 4.1–4.3, Lemma 4.1, Remarks 4.1–4.3, Algorithm 1 | [`Iteration.lean`](Papers/arxiv_2608_30933/Iteration.lean) | `IsDualActiveState`, `constraintViolation`, `scaledViolation`, `singleConstraint_scale_invariance`, `argmax_scaledViolation_scaleConstraints`, `dotProduct_giVecZ_eq_sq`, `G_mulVec_giVecZ`, `giProjPi`, `giVecR_leastSquares_Ginv`, `affinePath_workingSet_eq`, `affinePath_stationarity`, `dualStepBound`, `primalStepBound`, `affinePathU_nonneg_neg_iff_le_dualStepBound`, `qpObjGI_affinePath_sub_pos`, `errata_algGI_reverse_min_counterexample` |
| §5 Termination (and Algorithm 1) | Propositions 5.1–5.3, Remarks 5.1–5.2 | [`Termination.lean`](Papers/arxiv_2608_30933/Termination.lean) | `feasibleSetGI_eq_empty_of_zero_col_violation`, `farkas_infeasible_of_giVecZ_eq_zero`, `farkas_requires_strict_violation_witness`, `giInnerLoop`, `giInnerLoop_passes_le`, `giInnerLoop_fullStep_invariant`, `giInnerLoop_fullStep_ascent`, `giInnerLoop_infeasible_farkas`, `giInnerLoop_empty_workingSet_fullStep`, `selectEnteringConstraint`, `selectEnteringConstraint_scaleConstraints`, `giOuterStep`, `runGIFrom_terminates`, `runGI_terminates`, `remDegeneracy_zero_step_witness` |
| §6 Updating the factorisation | Sections 6.1–6.2, Proposition 6.1, Remarks 6.1–6.4 | [`Updates.lean`](Papers/arxiv_2608_30933/Updates.lean) | `isGIInvariant_insert`, `insert_full_column_rank`, `householderInsertV1_eq_nocancel`, `insertJ`, `insertR`, `isGIInvariant_householderInsert`, `isUnit_insertR`, `refl2Block_transpose_mul_self`, `swapBlock2_degenerate_step`, `deleteChaseJ`, `deleteChaseR`, `isGIInvariant_delete`, `isUnit_deleteChaseR`, `packedUpperOffset_bijective` |
| §7 Guessing the active set instead of walking to it | Sections 7.1–7.3, Remark 7.1 | [`Guessing.lean`](Papers/arxiv_2608_30933/Guessing.lean) | `pdasLambda`, `pdasPrimal`, `pdasRepairStep`, `isOptimalGI_of_pdasRepairStep_eq_self`, `workingDualHessian_one_eq_basicPrincipalSubmatrix`, `isPMatrix_inv_of_posDef`, `workingDualHessian_one_posDef_for_all_sets`, `murty_bound_qp_finite_termination`, `not_injective_workingCols_of_card_gt`, `duplicated_column_failure_witness`, `blockExchangeStep_oscillation_witness`, `IsEpsKKTGI`, `qpObjGI_sub_le_of_isEpsKKTGI`, `pdas_certificate_nonvacuity_witness` |
| §8 A family of programs differing only in the linear term | Propositions 8.1–8.2, Remark 8.1 | [`Sweep.lean`](Papers/arxiv_2608_30933/Sweep.lean) | `sweepUnconstrainedMin`, `sweepRho`, `sweepY`, `sweepX`, `sweepU`, `sweepRecover_isSubproblemSol`, `isSubproblemSol_of_recover_rels`, `sweepHit_isKKTGI`, `sweepHit_eq_cold_optimal`, `sweepRepair`, `sweepRepair_passes_le`, `sweepRepair_invariant`, `sweepRepair_resume_terminates`, `sweepRepair_resume_eq_cold_optimal`, `sweepRepair_resume_infeasible_iff`, `sweep_hit_nonvacuity_witness`, `sweep_repair_resume_witness` |
| §10 Long-only Markowitz portfolio & frontier sweep | Section 10, Section 10.2 | [`Portfolio.lean`](Papers/arxiv_2608_30933/Portfolio.lean) | `portfolioC`, `portfolioB`, `IsLongOnlyPortfolio`, `portfolio_existsUnique_optimal`, `portfolio_injective_submatrix_of_notMem_succ`, `not_injective_portfolioC`, `sampleCov_flat_not_posDef`, `not_isGIInvariant_of_flat_asset`, `sampleCov_dropAssetReturns`, `posDef_sampleCov_iff_injective`, `portfolio_sweepHit_optimal`, `portfolio_sweepRepair_resume_eq_cold`, `portfolio_frontier_return_mono`, `portfolio_frontier_variance_mono`, `portfolio_concentrates_single_asset`, `portfolio_correlated_fin2_witness` |
