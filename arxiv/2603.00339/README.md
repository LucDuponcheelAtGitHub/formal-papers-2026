# Laplace Problem with an Exponential Nonlinear Boundary Condition (`arXiv:2603.00339v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Laplace problem with an exponential nonlinear boundary condition* by
Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda (`arXiv:2603.00339v1`, math.AP, 2026).

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled source
`LaplaceP-RobinCond.tex` (`arXiv:2603.00339v1`) during
formalization, together with their machine-checked counterexamples and adjusted formulations under
standard Lean axioms.

### 1. Trace Operator Norm Bound `‖τ‖ ≤ 1` and `β_p ≤ λ_p` (Section 2, `LaplaceP-RobinCond.tex:258`)

- **Compiled claim**: In Section 2 (`LaplaceP-RobinCond.tex:256–258`,
  `arXiv:2603.00339v1`), after stating the sound inequality $\beta_p \le \lambda_p \|\tau\|$
  (`eq-lambda--beta`), the paper writes:
  > "By the definition $\|.\|_{H^{1/2}}$, we get $\|\|\tau\|\| \le 1$, which implies $\beta_p \le \lambda_p$."
  This bound $\|\tau\| \le 1$ is then invoked in Section 4 (`LaplaceP-RobinCond.tex:561–565`) to drop
  powers of $\|\tau\|$ when estimating $J_{k,3}$.
- **Why it does not hold as stated**: The space $V = \{u \in H^1(\Omega) : u|_{\Gamma_D} = 0\}$ is
  endowed with the gradient seminorm $\|u\|_V = \|\nabla u\|_{L^2(\Omega)}$, whereas the quotient
  trace norm on $H^{1/2}(\partial\Omega)$ dominates $\|u|_{\partial\Omega}\|_{L^2(\partial\Omega)}$
  and $\|\nabla u\|_{L^2(\Omega)}$ vanishes on constants. In two dimensions, points have zero
  $H^1$-capacity: for a shrinking Dirichlet arc $\Gamma_D$ of small angular length around a point
  $x_0 \in \partial B_1$, smooth logarithmic cutoffs $u_\varepsilon \in V$ that vanish near $x_0$
  and equal $1$ away from $x_0$ satisfy $\|u_\varepsilon\|_V \to 0$ while
  $\|u_\varepsilon|_{\Gamma_R}\|_{L^p(\Gamma_R)}$ stays bounded away from $0$. Hence neither
  $\|\tau\| \le 1$ nor $\beta_p \le \lambda_p$ holds uniformly over admissible boundary partitions
  $(\Gamma_D, \Gamma_N, \Gamma_R)$.
- **Machine-checked counterexamples** (all proved under standard Lean axioms in
  `Papers/arxiv_2603_00339/TraceNormCounterexample.lean`):
  - `Papers.arxiv_2603_00339.exists_partition_betaConst_gt`: for every $p \ge 2$ and every
    $M \in \mathbb{R}$, there exists a valid `BoundaryPartition` $P$ with $M < \beta_p(P)$.
  - `Papers.arxiv_2603_00339.exists_partition_traceOpNorm_gt`: for every $M \in \mathbb{R}$,
    there exists a valid `BoundaryPartition` $P$ with $M < \|\tau_P\|$.
  - `Papers.arxiv_2603_00339.not_forall_partition_traceOpNorm_le_one`:
    `¬ ∀ P : BoundaryPartition, traceOpNorm P ≤ 1`.
  - `Papers.arxiv_2603_00339.not_forall_partition_betaConst_le_lambdaConst`:
    for every $p \ge 2$, `¬ ∀ P : BoundaryPartition, betaConst P p ≤ lambdaConst p`.
- **Formalization**: Retain the sound inequality $\beta_p \le \lambda_p \|\tau\|$
  (`betaConst_le_lambdaConst_mul`, `betaConst_le_lambdaConstGeThree_mul`) without assuming
  $\|\tau\| \le 1$. Because $\beta_{m+2}^{m+2} \le (m + 2)^{m/2} \mathcal{C}^m \|\tau\|^{m+2}$
  and $\|\tau\|^{m+2} \le (\max(\|\tau\|, \|\tau\|^2))^m$ for all $m \ge 2$, setting
  $$C = \mathcal{C} \max(\|\tau\|, \|\tau\|^2)$$
  (`Papers.arxiv_2603_00339.constantC`) yields
  $$\beta_{m+2}^{m+2} \le (m + 2)^{m/2} C^m \quad \forall m \ge 2$$
  (`Papers.arxiv_2603_00339.betaConst_pow_add_two_le`) for every boundary partition $P$, with
  $C = \mathcal{C}\|\tau\|$ whenever $\|\tau\| \le 1$. Substituting this $C$ into
  $\Lambda = [\beta_3^3 M_0 + \beta_4^4 M_0^2 + (C M_0)^3 R(C M_0)]^{-1}$ preserves the entire
  downstream proof (Sections 3–6 and Main Theorem 2.1) verbatim; non-vacuity of the repaired
  admissibility condition is verified in
  `Papers.arxiv_2603_00339.exists_admissible_robinBoundaryData` and
  `Papers.arxiv_2603_00339.exists_nontrivial_isWeakSolutionS`.

### 2. Sign / Term-Splitting Typo in Section 6 Uniqueness Proof (`LaplaceP-RobinCond.tex:673–685`)

- **Compiled proof step**: In Section 6 (`LaplaceP-RobinCond.tex:673–685`,
  `arXiv:2603.00339v1`), after subtracting the weak formulations for two solutions $v_1, v_2$ with
  $w = v_1 - v_2$, the proof moves the entire Robin difference to the right-hand side inside an
  absolute value and splits $f_\alpha(v_1)v_1 - f_\alpha(v_2)v_2 = f_\alpha(v_1)w + (f_\alpha(v_1) - f_\alpha(v_2))v_2$,
  bounding both $I = \int_{\Gamma_R} |f_\alpha(v_1)| |w|^2$ and
  $J = \int_{\Gamma_R} |f_\alpha(v_1) - f_\alpha(v_2)| |v_2| |w|$ by $\Lambda$ (which contains only
  the $J$-type terms and not a $\beta_2^2$ term for $I$; line 675 also prints `$f_\alpha(v_1)v_2$` for
  `$f_\alpha(v_1)v_1$`, and line 677 drops the square on $\|w\|_V$).
- **Resolution**: As already done in Section 4 (`LaplaceP-RobinCond.tex:476`), keeping the
  nonnegative term $\int_{\Gamma_R} \varphi f_\alpha(v_1) w^2 \, d\sigma \ge 0$ on the left-hand side
  directly yields $\|w\|_V^2 \le \xi \|w\|_V^2$ using the exact same contraction bound
  (`Papers.arxiv_2603_00339.eq_of_isWeakSolutionS_on_closedBall`). Moreover, because
  $r \mapsto f_\alpha(r) r = e^{\alpha r} - e^{-(1-\alpha)r}$ is strictly increasing on $\mathbb{R}$,
  uniqueness holds globally in all of $V$ for any nonnegative continuous Robin weight $\varphi \ge 0$
  (`Papers.arxiv_2603_00339.eq_of_isWeakSolutionS`).

## Source & Attribution

- **Title**: *Laplace problem with an exponential nonlinear boundary condition*
- **Author(s)**: Jamel Benameur, Chokri Elhechmi, Gmar Benhenda
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.00339 (`arXiv:2603.00339v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, analytic estimates, periodic and disk Sobolev trace
embeddings, variational setup, linearized approximation scheme, contraction and convergence
proofs, existence and uniqueness arguments, and Appendices A–C of `LaplaceP-RobinCond.tex`
(`arXiv:2603.00339v1`) on the unit disk $\Omega = B_1(0) \subset \mathbb{R}^2$.

- **Section 2 trace-norm formalization note and repair**: Section 2 (`LaplaceP-RobinCond.tex:258`) asserts
  $\|\tau\| \le 1$ (and hence $\beta_p \le \lambda_p$) for the trace operator
  $\tau : V \to H^{1/2}(\Gamma_R)$. For a shrinking Dirichlet arc $\Gamma_D$, logarithmic $C^1$
  cutoffs show that $\|\tau\|$ and $\beta_p$ are unbounded across partitions; this is proved
  explicitly in `TraceNormCounterexample.lean` (`not_forall_partition_traceOpNorm_le_one`,
  `not_forall_partition_betaConst_le_lambdaConst`). Retaining the sound bound
  $\beta_p \le \lambda_p \|\tau\|$ and setting $C = \mathcal{C}\max(\|\tau\|, \|\tau\|^2)$ in
  $\Lambda$ repairs the estimate sharply so that all downstream results (Sections 3–6 and Main
  Theorem 2.1) hold verbatim for every admissible boundary partition. See `## Formalization Notes` for full
  details.

## Module Map

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2603_00339.AnalyticHelpers` | Sec. 1 `(P1)`–`(P3)`, App. A, App. B, Sec. 3 & 5 series | `expRobinFactor`, `expRobinNonlin`, `expRobinFactor_pos`, `expRobinFactor_mul_sq_bounds`, `expRobinFactor_le_bound`, `abs_expRobinFactor_sub_le`, `entireR`, `differentiable_entireR`, `summable_aCoeff_mul_pow` |
| `Papers.arxiv_2603_00339.PeriodicSobolev` | Section 7.3 / Appendix C (Lemma 7.1, Def. 7.2, Prop. 7.1, Prop. 7.2, Rem. 7.2) | `sum_rpow_neg_le`, `PeriodicSobolev2Pi`, `completeSpace_periodicSobolev2Pi`, `periodicSobolev2PiIncl`, `periodicSobolev2Pi_memLp_and_eLpNorm_le`, `periodicSobolev2Pi_half_memLp_and_norm_le` |
| `Papers.arxiv_2603_00339.LipschitzTraceEmbedding` | Section 2, Lemma 2.1 (`lem02`), disk geometry | `exists_lipschitz_trace_Lp_embedding`, `unitDisk`, `isBoundedLipschitzDomain_unitDisk`, `diskTraceL`, `diskSurfaceMeasure_eq_map_haarAddCircle`, `integral_unitDisk_polar` |
| `Papers.arxiv_2603_00339.DiskTraceSobolev` | Section 2, Prop. 2.1 (`th:ineg-sob1`), Rem. 2.1 (`rem21`) | `diskTraceToH12`, `boundaryTraceToH12L`, `curlyC`, `lambdaConst`, `lambdaConstGeThree`, `disk_trace_Lp_embedding`, `disk_trace_Lp_embedding_ge_three` |
| `Papers.arxiv_2603_00339.VariationalSetup` | Section 2 variational space `V`, constants `M_0`, `Λ`, `Φ_ad`, problem `(S)` | `BoundaryPartition`, `DirichletSpace`, `dirichletTraceH12L`, `traceOpNorm`, `betaConst`, `constantC`, `betaConst_pow_add_two_le`, `RobinBoundaryData`, `constantM0`, `constantLambda`, `AdmissibleRobinWeight`, `IsWeakSolutionS` |
| `Papers.arxiv_2603_00339.TraceNormCounterexample` | Section 2 (`LaplaceP-RobinCond.tex:258`) refutation & non-vacuity | `exists_partition_betaConst_gt`, `exists_partition_traceOpNorm_gt`, `not_forall_partition_traceOpNorm_le_one`, `not_forall_partition_betaConst_le_lambdaConst`, `exists_admissible_robinBoundaryData` |
| `Papers.arxiv_2603_00339.ApproximationSystem` | Section 3, Lemma 3.1 (`th:ex_0`), Prop. 3.1 (`th:ex_k`) | `expTraceIntegralBound`, `robinBilinearForm`, `isCoercive_robinBilinearForm`, `IsWeakSolutionSk`, `existsUnique_isWeakSolutionSk`, `approxSeq`, `approxSeq_norm_le`, `existsUnique_approx_one` |
| `Papers.arxiv_2603_00339.ContractionConvergence` | Section 4, Lemma 4.1 (`lem4.1`), Remark 4.1 | `lintegral_abs_expRobinFactor_sub_mul_mul_le`, `abs_integral_phi_expRobinFactor_sub_le`, `approxDiff`, `approxDiff_contraction_succ`, `exists_contraction_const`, `cauchySeq_approxSeq`, `exists_tendsto_approxSeq` |
| `Papers.arxiv_2603_00339.MainTheorem` | Sections 5–6, Main Theorem (Theorem 2.1), non-vacuity | `tendsto_nonlin_L1_gammaR`, `tendsto_robin_pairing`, `isWeakSolutionS_of_tendsto_approxSeq`, `eq_of_isWeakSolutionS_on_closedBall`, `eq_of_isWeakSolutionS`, `exists_unique_isWeakSolutionS_in_closedBall`, `exists_isWeakSolutionS_and_unique`, `exists_nontrivial_isWeakSolutionS` |
| `Papers.arxiv_2603_00339` | Umbrella export | Re-exports all nine modules above |

## Correspondence with Paper Statements

| Paper Statement | Source Location | Lean Declaration (`Papers.arxiv_2603_00339.*`) |
|:--- |:--- |:--- |
| Properties `(P1)`–`(P3)` & Appendix A | `LaplaceP-RobinCond.tex:116–123, 688–702` | `expRobinFactor_pos`, `expRobinFactor_mul_sq_bounds`, `expRobinFactor_le_bound` |
| Lemma 2.1 (`lem02`) | `LaplaceP-RobinCond.tex:164–174` | `exists_lipschitz_trace_Lp_embedding` |
| Proposition 2.1 (`th:ineg-sob1`) | `LaplaceP-RobinCond.tex:176–186` | `disk_trace_Lp_embedding` |
| Remark 2.1 (`rem21`) | `LaplaceP-RobinCond.tex:187–211` | `disk_trace_Lp_embedding_ge_three` |
| Trace-norm bound repair (Sec. 2) | `LaplaceP-RobinCond.tex:246–260` | `betaConst_le_lambdaConst_mul`, `betaConst_pow_add_two_le` (and refutations in `TraceNormCounterexample.lean`) |
| Main Theorem (Theorem 2.1) | `LaplaceP-RobinCond.tex:278–280` | `exists_unique_isWeakSolutionS_in_closedBall`, `exists_isWeakSolutionS_and_unique` |
| Lemma 3.1 (`th:ex_0`) | `LaplaceP-RobinCond.tex:294–302` | `existsUnique_approx_one` |
| Proposition 3.1 (`th:ex_k`) | `LaplaceP-RobinCond.tex:304–436` | `existsUnique_isWeakSolutionSk`, `approxSeq_isWeakSolutionSk`, `approxSeq_norm_le` |
| Lemma 4.1 (`lem4.1`) | `LaplaceP-RobinCond.tex:503–599` | `approxDiff_contraction_succ`, `exists_contraction_const` |
| Remark 4.1 | `LaplaceP-RobinCond.tex:600–602` | `cauchySeq_approxSeq`, `exists_tendsto_approxSeq` |
| Section 5 (Existence) | `LaplaceP-RobinCond.tex:603–669` | `tendsto_nonlin_L1_gammaR`, `tendsto_robin_pairing`, `isWeakSolutionS_of_tendsto_approxSeq` |
| Section 6 (Uniqueness) | `LaplaceP-RobinCond.tex:670–686` | `eq_of_isWeakSolutionS_on_closedBall`, `eq_of_isWeakSolutionS` |
| Appendix B (Entirety of `R`) | `LaplaceP-RobinCond.tex:703–712` | `entireR`, `differentiable_entireR` |
| Section 7.3 / Appendix C, Lemma 7.1 (`lem1`) | `LaplaceP-RobinCond.tex:716–720` | `sum_rpow_neg_le` |
| Section 7.3 / Appendix C, Proposition 7.1 | `LaplaceP-RobinCond.tex:765–771` | `completeSpace_periodicSobolev2Pi`, `periodicSobolev2PiIncl` |
| Section 7.3 / Appendix C, Proposition 7.2 (`th:ineg-sob72`) & Remark 7.2 | `LaplaceP-RobinCond.tex:773–790` | `periodicSobolev2Pi_memLp_and_eLpNorm_le`, `periodicSobolev2Pi_half_memLp_and_norm_le` |
