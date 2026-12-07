# Lean 4 Formalization of `arXiv:2605.16687v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New Bounds for Exact Penalized Cardinality-Constrained Optimization with Pseudonormality Conditions*
- **Author(s)**: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan Tao
- **Copyright**: Copyright © 2026 Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16687 (`arXiv:2605.16687v1`); arXiv `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, variational-analytic characterizations, exact $\ell_1$ penalization theorems, and deterministic/stochastic projected subgradient convergence bounds of `arXiv:2605.16687v1` in Lean 4 on canonical `EuclideanSpace ℝ (Fin n)`, `Optimization.NonlinearProgram`, `EuclideanSpace.l0Norm`, `NormedSpace.metricProjSet`, `VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`, `Optimization.erealSubdifferential`, `StrongConvexOn`, and Bochner integral / conditional-expectation carriers.

All proofs are verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms. Six mathematical inaccuracies identified in `arXiv:2605.16687v1` are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2605_16687.lean`](Papers/arxiv_2605_16687/): Root umbrella re-exporting all modules in `namespace Papers.arxiv_2605_16687`.
- [`Defs/SparseSets.lean`](Papers/arxiv_2605_16687/Defs/SparseSets.lean): Support sets $\Gamma(x)$, coordinate restrictions $x_J$, coordinate gradients $\nabla_J f(x)$, sparsity set $S(n, s) = \{x \in \mathbb{R}^n \mid \|x\|_0 \le s\}$, super-support families $\mathcal{J}(x^*)$ (both $|J| \le s$ and maximal $|J| = s$), and sparse metric projection (`NormedSpace.metricProjSet`) existence and top-$s$ orthogonality identities (Eq. (4.7)).
- [`Defs/Optimization.lean`](Papers/arxiv_2605_16687/Defs/Optimization.lean): Canonical `Optimization.NonlinearProgram` bridge, active inequality index set $\mathcal{I}(x^*)$, linearized cone $L_\Omega(x^*)$ and polar $L_\Omega(x^*)^\circ$, classical and cardinality-constrained CQs (Definitions 2.1–2.3, 3.1–3.2), exact $\ell_1$ penalty objective $F_\tau$, subgradient multiplier selections, and shared calculus helpers.
- [`SparseCones.lean`](Papers/arxiv_2605_16687/SparseCones.lean): Contingent tangent cone $T_S(x^*)$, Fréchet normal cone $\widehat{N}_S(x^*)$, Mordukhovich limiting normal cone $N_S(x^*)$, and sequential outer semicontinuity of normal cones to $S(n, s)$ (Section 2.2).
- [`ClassicalNLP/ConstraintQualifications.lean`](Papers/arxiv_2605_16687/ClassicalNLP/ConstraintQualifications.lean): Polar cone characterization $L_\Omega(x^*)^\circ$, classical CQ implications ($\text{MFCQ} \implies \text{pseudonormality / Abadie CQ}$), Lemma 2.1 (KKT necessity under MFCQ), and unconstrained penalty subgradient optimality $0 \in \partial_P F_\tau(x)$.
- [`ClassicalNLP/Pseudonormality.lean`](Papers/arxiv_2605_16687/ClassicalNLP/Pseudonormality.lean): Multiplier-limit contradiction helper, local metric error bound $\mathrm{dist}(x, \Omega) \le C(\|g^+(x)\|_1 + \|h(x)\|_1)$, and $\text{pseudonormality} \implies \text{Abadie CQ}$ (Section 2.3).
- [`ClassicalNLP/ExactPenalty.lean`](Papers/arxiv_2605_16687/ClassicalNLP/ExactPenalty.lean): Exact $\ell_1$ penalization under classical pseudonormality (Lemma 2.2).
- [`CardinalityPenalty/ConstraintQualifications.lean`](Papers/arxiv_2605_16687/CardinalityPenalty/ConstraintQualifications.lean): Positive independence under `HasMaxCCMFCQ` and `HasCCMFCQ`, restricted MFCQ and Example 3.1, $\text{CC-MFCQ} \implies \text{MFCQ}$, equality $N_\Omega(x^*) = L_\Omega(x^*)^\circ$, and Eq. (3.1) $N_{\Omega \cap S}(x^*) \subseteq L_\Omega(x^*)^\circ + N_S(x^*)$.
- [`CardinalityPenalty/ExactPenalization.lean`](Papers/arxiv_2605_16687/CardinalityPenalty/ExactPenalization.lean): First-order M- and S-stationarity under CC-MFCQ (Theorem 3.1), $\text{CC-MFCQ} \implies \text{CC-pseudonormality}$, and exact $\ell_1$ penalization over $S(n, s)$ under CC-pseudonormality (Theorem 3.2).
- [`PSM/SubgradientProperties.lean`](Papers/arxiv_2605_16687/PSM/SubgradientProperties.lean): Strong-convexity subgradient inequality (Eq. (4.16)), convex subgradient existence, Lipschitz–subgradient equivalence, and Assumption 4.1 bounds on $F_\tau$.
- [`PSM/ConvergenceBounds.lean`](Papers/arxiv_2605_16687/PSM/ConvergenceBounds.lean): One-step projected subgradient identity (Lemma 4.1), iterate and best-objective bounds (Theorem 4.1), and constant/normalized/square-summable stepsize convergence rates (Corollary 4.1).
- [`PSM/Polyak.lean`](Papers/arxiv_2605_16687/PSM/Polyak.lean): Polyak stepsize convergence (Theorem 4.2): monotone squared distance, finite-step sublevel reachability, subsequential convergence, and full-sequence convergence.
- [`PSM/StrongConvexity.lean`](Papers/arxiv_2605_16687/PSM/StrongConvexity.lean): Linear-recurrence helper and $\sigma$-strongly convex PSM convergence bounds (Theorem 4.3).
- [`SPSM/ConstStepsize.lean`](Papers/arxiv_2605_16687/SPSM/ConstStepsize.lean): Sub-$\sigma$-algebra filtration, $L^2$ iterate integrability, conditional-expectation unbiasedness helper, Jensen inequality, and constant-stepsize SPSM bound (Theorem 4.4).
- [`SPSM/StrongConvexity.lean`](Papers/arxiv_2605_16687/SPSM/StrongConvexity.lean): Strongly convex SPSM iterate and weighted-ergodic expectation bounds (Theorem 4.5).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2605_16687/ErrataCounterexamples.lean): Formal counterexamples on genuine Euclidean carriers for the six mathematical inaccuracies in `arXiv:2605.16687v1`.

## Paper-to-Lean Theorem Correspondence

| Paper Result (`arXiv:2605.16687v1`) | Lean 4 Declaration (`Papers.arxiv_2605_16687`) | Module |
| --- | --- | --- |
| Problems (1.1) & (1.2) | `toNonlinearProgram`, `sparseSet`, `exactPenaltyObj` | `Defs/Optimization.lean` |
| Section 2.1 ($\Gamma(x)$, $x_J$, $S_J$, $\mathcal{I}(x^*)$, $\mathcal{J}(x^*)$) | `supportSet`, `restrictSupport`, `subspaceOfSupport`, `activeIneqSet`, `superSupportFamily`, `maximalSuperSupportFamily` | `Defs/SparseSets.lean`, `Defs/Optimization.lean` |
| Sparse metric projection (Section 2.1, Eq. (4.7)) | `IsSparseProj`, `isSparseProj_iff_mem_metricProjSet`, `exists_isSparseProj`, `IsSparseProj.apply_eq_of_mem_supportSet`, `IsSparseProj.abs_le_of_mem_of_notMem`, `IsSparseProj.inner_sub_self_eq_zero`, `IsSparseProj.inner_sub_right_eq_neg_norm_sq` | `Defs/SparseSets.lean` |
| Section 2.2 ($T_S(x^*)$, $\widehat{N}_S(x^*)$, $N_S(x^*)$) | `tangentConeAt_sparseSet_eq_iUnion`, `innerFrechetNormalCone_sparseSet_eq_of_card_eq`, `innerFrechetNormalCone_sparseSet_eq_singleton_zero_of_card_lt`, `innerLimitingNormalCone_sparseSet_eq_iUnion`, `tendsto_mem_innerLimitingNormalCone_sparseSet` | `SparseCones.lean` |
| Polar cone $L_\Omega(x^*)^\circ$ (Section 2.2) | `polarCone_linearizedCone_eq` | `ClassicalNLP/ConstraintQualifications.lean` |
| Definitions 2.1–2.3 (MFCQ, Pseudonormality, Abadie CQ) | `HasClassicalMFCQ`, `IsClassicalPseudonormal`, `HasAbadieCQ`, `HasClassicalMFCQ.isClassicalPseudonormal`, `HasClassicalMFCQ.hasAbadieCQ` | `Defs/Optimization.lean`, `ClassicalNLP/ConstraintQualifications.lean` |
| Pseudonormality error bound & $\implies$ Abadie CQ | `IsClassicalPseudonormal.localErrorBound`, `IsClassicalPseudonormal.hasAbadieCQ` | `ClassicalNLP/Pseudonormality.lean` |
| Lemma 2.1 (KKT under MFCQ) | `exists_kkt_of_isLocalMinOn_hasClassicalMFCQ`, `neg_grad_mem_polarLinearizedCone_of_isLocalMinOn_hasClassicalMFCQ` | `ClassicalNLP/ConstraintQualifications.lean` |
| Lemma 2.2 (Exact penalization under pseudonormality) | `exists_exactPenalty_of_isClassicalPseudonormal` | `ClassicalNLP/ExactPenalty.lean` |
| Definition 3.1 & Motzkin independence | `HasCCMFCQ`, `HasMaxCCMFCQ`, `HasMaxCCMFCQ.posIndependent_active_eq`, `HasMaxCCMFCQ.posIndependent_full_basis`, `HasCCMFCQ.posIndependent_full_basis` | `Defs/Optimization.lean`, `CardinalityPenalty/ConstraintQualifications.lean` |
| Restricted MFCQ & Example 3.1 | `HasRestrictedMFCQ`, `HasRestrictedMFCQ.hasCCMFCQ`, `example3_1_not_hasRestrictedMFCQ`, `example3_1_not_hasCCMFCQ`, `example3_1_hasMaxCCMFCQ`, `example3_1_hasCCMFCQ_of_card_eq` | `CardinalityPenalty/ConstraintQualifications.lean` |
| CC-MFCQ $\implies$ MFCQ & Eq. (3.1) | `HasMaxCCMFCQ.hasClassicalMFCQ`, `HasCCMFCQ.hasClassicalMFCQ`, `innerLimitingNormalCone_inter_sparseSet_subset`, `innerLimitingNormalCone_inter_sparseSet_subset_of_hasCCMFCQ` | `CardinalityPenalty/ConstraintQualifications.lean` |
| Theorem 3.1 (KKT / M- & S-stationarity under CC-MFCQ) | `exists_mStationary_of_isLocalMinOn_hasMaxCCMFCQ`, `exists_mStationary_of_isLocalMinOn_hasCCMFCQ`, `exists_sStationary_of_isLocalMinOn_hasMaxCCMFCQ_of_card_eq`, `exists_sStationary_of_isLocalMinOn_hasCCMFCQ_of_card_eq` | `CardinalityPenalty/ExactPenalization.lean` |
| Definition 3.2 & CC-MFCQ $\implies$ CC-pseudonormality | `IsCCPseudonormal`, `HasMaxCCMFCQ.isCCPseudonormal`, `HasCCMFCQ.isCCPseudonormal` | `Defs/Optimization.lean`, `CardinalityPenalty/ExactPenalization.lean` |
| Theorem 3.2 (Exact penalization on $S(n, s)$) | `exists_exactPenalty_sparseSet_of_isCCPseudonormal` | `CardinalityPenalty/ExactPenalization.lean` |
| Assumption 4.1 (Convexity & Lipschitz subgradients of $F_\tau$) | `convexOn_exactPenaltyObj`, `lipschitzWith_exactPenaltyObj`, `isPenaltySubgrad_mem_erealSubdifferential`, `lipschitzWith_iff_forall_mem_erealSubdifferential_norm_le`, `norm_le_of_isPenaltySubgrad` | `PSM/SubgradientProperties.lean` |
| Lemma 4.1 (One-step PSM distance identity, Eq. (4.6)) | `psm_step_norm_sq_eq` | `PSM/ConvergenceBounds.lean` |
| Theorem 4.1 (PSM iterate & best-objective bounds, Eq. (4.9)) | `psm_iterate_bound`, `psm_best_obj_bound` | `PSM/ConvergenceBounds.lean` |
| Corollary 4.1 (Constant, normalized, square-summable stepsizes) | `psm_const_stepsize_bound`, `psm_normalized_stepsize_bound`, `psm_nonsummable_sq_summable_limsup` | `PSM/ConvergenceBounds.lean` |
| Theorem 4.2 (Polyak stepsize convergence) | `psm_polyak_norm_sq_converges`, `psm_polyak_inf_le`, `psm_polyak_subseq_converges`, `psm_polyak_full_converges` | `PSM/Polyak.lean` |
| Strong convexity Eq. (4.16) & Theorem 4.3 (Eqs. (4.17)–(4.18)) | `StrongConvexOn.subgrad_le`, `psm_strongly_convex_iterate_bound`, `psm_strongly_convex_best_obj_bound` | `PSM/SubgradientProperties.lean`, `PSM/StrongConvexity.lean` |
| Theorem 4.4 (SPSM constant-stepsize expectation bound, Eq. (4.22)) | `spsm_const_stepsize_expectation_bound` | `SPSM/ConstStepsize.lean` |
| Theorem 4.5 (SPSM strong-convexity expectation bounds, Eq. (4.23)) | `spsm_strongly_convex_iterate_expectation_bound`, `spsm_strongly_convex_weighted_expectation_bound` | `SPSM/StrongConvexity.lean` |

## Formalization Notes

### Mathematical Adjustments and Counterexamples for `arXiv:2605.16687v1`

This note records mathematical inaccuracies identified in the compiled LaTeX source (`main.tex`, `arXiv:2605.16687v1`) during formalization, together with compiling Lean 4 counterexamples in `Papers.arxiv_2605_16687` and the repaired formal statements proved in this repository.

### 1. Test Sequence Domain in Classical Pseudonormality (Definition 2.2 & Lemma 2.2)

- **Source location**: Section 2.3, Definition 2.2 (`main.tex`, lines 595–602) and Section 2.4, Lemma 2.2 (`main.tex`, lines 624–625).
- **Issue**: Definition 2.2 quantifies over sequences $\{x^k\} \subseteq \Omega$ inside the feasible set $\Omega = \{x \in \mathbb{R}^n \mid g(x) \le 0,\, h(x) = 0\}$ rather than $\{x^k\} \subseteq \mathbb{R}^n$ (contrast Bertsekas and Ozdaglar, *SIAM J. Control Optim.* 40(6), 2002, Definition 3.1, and Definition 3.2 of the same preprint which uses $\{x^k\} \subseteq S$). Because $x^k \in \Omega$ forces $g_i(x^k) \le 0$ and $h_j(x^k) = 0$ for all $k$, any multipliers with $\lambda \ge 0$ satisfy $\sum_{i=1}^m \lambda_i g_i(x^k) + \sum_{j=1}^p \mu_j h_j(x^k) \le 0$, making the literal condition vacuously true at every feasible point and invalidating Lemma 2.2.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_16687.erratum1_literalOmegaPseudonormal_always_holds` proves that `IsLiteralOmegaPseudonormal g h xStar` holds unconditionally for all $g, h, x^*$.
  - `Papers.arxiv_2605_16687.erratum1_literalOmegaPseudonormal_no_exactPenalty` exhibits $n = 1, m = 1, p = 0$, $f(x) = x_0 + x_0^2$ (globally bounded below by $-1/4$ on $\mathbb{R}$), $g_0(x) = x_0^2$, and $x^* = 0$, where $x^* = 0$ is a strict global minimizer of $f$ on $\Omega = \{0\}$ and satisfies `IsLiteralOmegaPseudonormal`, yet for every $\tau > 0$, $F_\tau(-t) = -t + (\tau + 1) t^2 < 0 = F_\tau(0)$ for $0 < t < 1/(\tau + 1)$, so $x^* = 0$ is not a local minimizer of $F_\tau$.
- **Repair**: Quantify over $\{x^k\} \subseteq \mathbb{R}^n$ (`IsClassicalPseudonormal` in `Defs/Optimization.lean`), under which Lemma 2.2 is proved in `exists_exactPenalty_of_isClassicalPseudonormal` (`ClassicalNLP/ExactPenalty.lean`).

### 2. Super-Support Cardinality in the Mordukhovich Normal Cone & Example 3.1 (Section 2.2 & Example 3.1)

- **Source location**: Section 2.1–2.2 (`main.tex`, lines 533 and 566) and Section 3.1, Example 3.1 (`main.tex`, lines 669–675).
- **Issue**: Line 533 defines $\mathcal{J}(x^*) = \{J \subseteq \{1,\dots,n\} \mid \Gamma(x^*) \subseteq J,\, |J| \le s\}$, and line 566 writes $N_S(x^*) = \bigcup_{J \in \mathcal{J}(x^*)} S_{\overline{J}}$. When $|\Gamma(x^*)| < s$, $\mathcal{J}(x^*)$ includes index sets $J$ with $|J| < s$ (such as $J = \Gamma(x^*)$), for which $S_{\overline{J}}$ is strictly larger than $N_S(x^*)$. Likewise, in Example 3.1 ($n = 4, s = 3, x^* = (1, 1, 0, 0)^\top$), line 669 lists $\mathcal{J}(x^*) = \{\{1,2,3\}, \{1,2,4\}\}$ (the maximal-cardinality super-supports $|J| = s$), whereas under $|J| \le s$ the set $J = \Gamma(x^*) = \{1, 2\}$ also belongs to $\mathcal{J}(x^*)$ and collapses CC-MFCQ to restricted MFCQ on $\Gamma(x^*)$.
- **Counterexamples (`ErrataCounterexamples.lean`, `CardinalityPenalty/ConstraintQualifications.lean`)**:
  - `Papers.arxiv_2605_16687.erratum2_limitingNormalCone_formula_fails_when_card_lt` proves that for $n = 2, s = 1, x^* = (0, 0)$, $(1, 1) \in \bigcup_{J \in \mathcal{J}(0)} S_{\overline{J}}$ (via $J = \emptyset$) while $(1, 1) \notin N_S(0)$.
  - `Papers.arxiv_2605_16687.example3_1_not_hasCCMFCQ`, `example3_1_hasMaxCCMFCQ`, and `example3_1_hasCCMFCQ_of_card_eq` prove that `HasCCMFCQ 3` fails at $x^* = (1,1,0,0)^\top$ when $J = \{0,1\}$ is included, whereas `HasMaxCCMFCQ 3` (the Slater condition for every $J \in \mathcal{J}(x^*)$ with $|J| = 3$) holds.
- **Repair**: Restrict the union for $N_S(x^*)$ to maximal super-supports $J \supseteq \Gamma(x^*)$ with $|J| = s$ (`maximalSuperSupportFamily` in `Defs/SparseSets.lean`, `innerLimitingNormalCone_sparseSet_eq_iUnion` in `SparseCones.lean`), and treat maximal CC-MFCQ (`HasMaxCCMFCQ` in `Defs/Optimization.lean`) alongside `HasCCMFCQ`.

### 3. Normal Cone in First-Order KKT Optimality Under CC-MFCQ (Theorem 3.1)

- **Source location**: Section 3.1, Theorem 3.1 (`main.tex`, line 688).
- **Issue**: Line 688 states $-\nabla f(x^*) - \sum_{i=1}^m \lambda_i^* \nabla g_i(x^*) - \sum_{j=1}^p \mu_j^* \nabla h_j(x^*) \in \widehat{N}_S(x^*)$ (the Fréchet normal cone, i.e., S-stationarity) even when $|\Gamma(x^*)| < s$, although the preceding inclusion Eq. (3.1) (`main.tex`, line 679) uses the Mordukhovich limiting normal cone $N_S(x^*)$ (M-stationarity). When $|\Gamma(x^*)| < s$, $\widehat{N}_S(x^*) = \{0\}$, so S-stationarity can fail even when restricted MFCQ, `HasCCMFCQ`, and `HasMaxCCMFCQ` all hold.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_16687.erratum3_kkt_frechetNormalCone_fails` exhibits $n = 3, s = 2, m = 2, p = 0$, $x^* = (1, 0, 0)$ (so $|\Gamma(x^*)| = 1 < 2$), $f(x) = -2(x_0 - 1) - x_1 - x_2 + (x_0 - 1)^2 + x_1^2 + x_2^2$, $g_0(x) = x_0 - 1 + x_1 - x_2 \le 0$, and $g_1(x) = x_0 - 1 - x_1 + x_2 \le 0$, where $x^*$ is a strict global minimizer on $\Omega \cap S(3, 2)$ satisfying `HasRestrictedMFCQ`, `HasCCMFCQ 2`, and `HasMaxCCMFCQ 2`, yet $\widehat{N}_S(x^*) = \{0\}$ while $-\nabla f(x^*) - \sum_{i=0}^1 \lambda_i \nabla g_i(x^*) = (2 - \lambda_0 - \lambda_1,\, 1 - \lambda_0 + \lambda_1,\, 1 + \lambda_0 - \lambda_1) \ne (0, 0, 0)$ for all $\lambda \in \mathbb{R}^2$, whereas M-stationarity in $N_S(x^*)$ holds at $\lambda^* = (3/2, 1/2)$.
- **Repair**: Replace $\widehat{N}_S(x^*)$ by $N_S(x^*)$ for general $|\Gamma(x^*)| \le s$ (`exists_mStationary_of_isLocalMinOn_hasMaxCCMFCQ` and `exists_mStationary_of_isLocalMinOn_hasCCMFCQ` in `CardinalityPenalty/ExactPenalization.lean`), and retain $\widehat{N}_S(x^*)$ when $|\Gamma(x^*)| = s$ (`exists_sStationary_of_isLocalMinOn_hasMaxCCMFCQ_of_card_eq` and `exists_sStationary_of_isLocalMinOn_hasCCMFCQ_of_card_eq`).

### 4. Non-Convexity of $|h_j(x)|$ for Nonlinear Convex Equality Constraints (Assumption 4.1)

- **Source location**: Section 4.1, Assumption 4.1 (`main.tex`, lines 813–820).
- **Issue**: Assumption 4.1 states that when $f$, $g_i$ ($i=1,\dots,m$), and $h_j$ ($j=1,\dots,p$) are Lipschitz continuous and convex on $\mathbb{R}^n$, the exact penalty function $F_\tau(x) = f(x) + \tau(\|g^+(x)\|_1 + \|h(x)\|_1)$ is convex. Because $t \mapsto |t|$ is not monotone on $\mathbb{R}$, $|h_j(x)|$ need not be convex when $h_j$ is smooth, globally Lipschitz, and convex but nonlinear (only affine $h_j$ preserves convexity of $|h_j|$).
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_16687.erratum4_abs_convex_eq_constraint_nonconvex_penalty` proves on $n = 2, s = 1$ ($0 < s < n$), $m = 0, p = 1$ with $f(x) = 0$, $h_0(x) = \sqrt{x_0^2 + 9/16} - 5/4$, and $\tau = 1$ that $f$ and $h_0$ are $C^\infty$, globally Lipschitz (`LipschitzWith 1 (h 0)`), and convex on $\mathbb{R}^2$, while $F_1(x) = |h_0(x)|$ violates midpoint convexity at $x = (-1, 0), y = (1, 0)$ ($F_1(0) = 1/2 > 0 = \frac{1}{2} F_1(-1, 0) + \frac{1}{2} F_1(1, 0)$).
- **Repair**: Assume $h_j$ is both convex and concave (i.e., affine) on $\mathbb{R}^n$, under which convexity of $F_\tau$ is proved in `convexOn_exactPenaltyObj` (`PSM/SubgradientProperties.lean`).

### 5. Inconsistent Target-Level Condition in Polyak Stepsize Convergence (Theorem 4.2(3))

- **Source location**: Section 4.1, Theorem 4.2(3) (`main.tex`, line 961 vs. line 1008).
- **Issue**: Theorem 4.2(3) states that $\{x^k\}$ converges to $\tilde{x} \in S$ and $\{F_\tau(x^k)\}$ converges to $\rho \ge F_\tau(\tilde{x}) + L_\tau \|x^*\|$ (`main.tex`, line 961), while the proof concludes $F_\tau(\tilde{x}) = \rho$ (`main.tex`, line 1008). Whenever $L_\tau > 0$ and $x^* \ne 0$, these two relations are mutually inconsistent.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_16687.erratum5_polyak_rho_inequality_inconsistent` instantiates all hypotheses of Theorem 4.2 on $n = 2, s = 1$ ($0 < s < n$) with $f = 0$, $h_0(y) = y_0 - 1$, $\tau = 1$ ($F_\tau(y) = |y_0 - 1|$), $x^* = (1, 0)$, $L_\tau = 1$, $\rho = 1$, $s_k = 1/2 \le \beta = 1 < 2$, and $x^k = (2 + (1/2)^{k-1}, 0) \to \tilde{x} = (2, 0)$, proving $F_\tau(x^k) \to F_\tau(\tilde{x}) = 1 = \rho$ while refuting $\rho \ge F_\tau(\tilde{x}) + L_\tau \|x^*\|$.
- **Repair**: Assume $\rho \ge F_\tau(x^*) + L_\tau \|x^*\|$ (as in Eq. (4.5), `main.tex`, line 808), under which `psm_polyak_subseq_converges` and `psm_polyak_full_converges` are proved for every $s \in \mathbb{N}$ in `PSM/Polyak.lean`.

### 6. Typographical Exponent on $\|x^*\|$ in Strong-Convexity Objective Bound (Theorem 4.3)

- **Source location**: Section 4.1, Theorem 4.3, Eq. (4.18) (`main.tex`, line 1030).
- **Issue**: Eq. (4.18) prints $2\alpha_i L_\tau \|x^*\|^2$ in the numerator instead of $2\alpha_i L_\tau \|x^*\|$, whereas the preceding recurrence Eq. (4.19) (`main.tex`, line 1041) and iterate bound Eq. (4.17) (`main.tex`, lines 1022–1023) both carry the linear factor $2\alpha_i L_\tau \|x^*\|$. When $0 < \|x^*\| < 1$, $\alpha_i > 0$, and $L_\tau > 0$, $2\alpha_i L_\tau \|x^*\|^2 < 2\alpha_i L_\tau \|x^*\|$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2605_16687.erratum6_printed_rhs_lt_proved_rhs` proves $2\alpha_i L_\tau \|x^*\|^2 < 2\alpha_i L_\tau \|x^*\|$ whenever $0 < \|x^*\| < 1$, $\alpha_i > 0$, and $L_\tau > 0$.
  - `Papers.arxiv_2605_16687.erratum6_printed_bound_counterexample` exhibits a full Theorem 4.3 instance on $\mathbb{R}^2$ ($s = 1 < 2 = n$, $k = 5$) with $1$-strongly convex $F_\tau(y) = \frac{1}{2}((y_0 - \frac{1}{8})^2 + (y_1 - \frac{1}{32})^2)$, unique minimizer on $S(2, 1)$ at $x^* = (\frac{1}{8}, 0)$, constant trajectory $x^i = (0, \frac{1}{32})$, $d^i = \nabla F_\tau(x^i) = (-\frac{1}{8}, 0)$, $L_\tau = \frac{1}{8}$, and $\alpha_i = \frac{1}{4}$, where printed Eq. (4.18) gives $\frac{10379}{1599488} < \frac{11715}{1599488} = \frac{15}{2048} = \underline{F}^5_\tau - F_\tau(x^*)$ while the repaired bound holds.
- **Repair**: Use the linear factor $2\alpha_i L_\tau \|x^*\|$ (`psm_strongly_convex_best_obj_bound` in `PSM/StrongConvexity.lean`).
