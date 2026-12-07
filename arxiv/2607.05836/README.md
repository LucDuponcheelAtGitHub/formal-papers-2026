# On the Condition Number Upper Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope Safeguarding Mechanism

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of `arXiv:2607.05836` by Don Li.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Don Li,
*On the Condition Number Upper Bound of the L-BFGS Inverse Hessian Approximation Matrix with a
Two-Sided Geometric Envelope Safeguarding Mechanism*, `arXiv:2607.05836`
(`Li_26.tex`), together with machine-checked Lean 4 counterexamples
on canonical Euclidean and matrix carriers and the corresponding verified formulations.

Crucially, both main theorems of the paper — the uniform condition number ceiling
$\kappa(H_{k+1}) \le \kappa_{\max} = M_1 / m_1$ in Theorem 6 and the non-convex asymptotic global
convergence $\lim_{k \to \infty} \|\nabla f(x_k)\| = 0$ in Theorem 9 — **hold unconditionally as
stated** under standard Lean axioms.

---

### 1. Primal vs. Inverse Matrix Formulation in Lemma 5 (`Li_26.tex`, lines 410–423)

- **Source location**: Section 3, Lemma 5 (*Trace-Determinant Lemma*, `Li_26.tex`, lines 410–423,
  citing Byrd & Nocedal, *SIAM J. Numer. Anal.* 26(3), 1989), in `arXiv:2607.05836`.
- **Statement in source**: For the updated inverse Hessian approximation $H_{k+1}$ and potential
  $\psi(H) := \mathrm{tr}(H) - \ln(\det H)$, under $y_k^\top s_k > 0$,
  $$\psi(H_{k+1}) \le \psi(H_k) + \frac{\|s_k\|^2}{y_k^\top s_k} - 1 - \ln\!\left(\frac{y_k^\top s_k}{s_k^\top B_k s_k}\right).$$
- **Mathematical analysis**: In Byrd & Nocedal (1989), the trace-determinant recurrence is formulated
  for the **primal** BFGS Hessian approximation $B_{k+1} = B_k - \frac{B_k s_k s_k^\top B_k}{s_k^\top B_k s_k} + \frac{y_k y_k^\top}{y_k^\top s_k}$:
  $$\psi(B_{k+1}) = \psi(B_k) - \frac{\|B_k s_k\|^2}{s_k^\top B_k s_k} + \frac{\|y_k\|^2}{y_k^\top s_k} - \ln\!\left(\frac{y_k^\top s_k}{s_k^\top B_k s_k}\right) \le \psi(B_k) + \frac{\|y_k\|^2}{y_k^\top s_k} - \ln\!\left(\frac{y_k^\top s_k}{s_k^\top B_k s_k}\right)$$
  (where the subtracted Rayleigh term $\|B_k s_k\|^2 / (s_k^\top B_k s_k)$ equals $1$ when $B_k = I$
  and is positive for all $B_k \succ 0$ and $s_k \ne 0$). For the **inverse** BFGS update
  $H_{k+1} = (I - \rho_k s_k y_k^\top) H_k (I - \rho_k y_k s_k^\top) + \rho_k s_k s_k^\top$,
  $\det(H_{k+1}) = \frac{s_k^\top B_k s_k}{y_k^\top s_k} \det(H_k)$ has the reciprocal determinant
  factor (entering $-\ln\det(H_{k+1})$ with a $+$ sign rather than $-$), and $\mathrm{tr}(H_{k+1})$
  contains the quadratic curvature term $\frac{y_k^\top H_k y_k}{(y_k^\top s_k)^2} \|s_k\|^2$.
  Consequently, on $f(x_1, x_2) = \frac{1}{2} x_1^2 + 5 x_2^2$ starting from $x_0 = (-1, -1/10)$
  with $H_0 = B_0 = I_2$ and exact Strong-Wolfe step $\alpha_0 = 2/11$, one has
  $s_0 = (2/11, 2/11)$, $y_0 = (2/11, 20/11)$, $y_0^\top s_0 = 4/11 > 0$,
  $y_0^\top s_0 / \|s_0\|^2 = 11/2$, and $\|y_0\|^2 / (y_0^\top s_0) = 101/11$, yet
  $$\psi(H_1) = \frac{224}{121} + \ln\!\left(\frac{11}{2}\right) > \frac{13}{11} - \ln\!\left(\frac{11}{2}\right) = \psi(H_0) + \frac{\|s_0\|^2}{y_0^\top s_0} - 1 - \ln\!\left(\frac{y_0^\top s_0}{s_0^\top B_0 s_0}\right).$$
- **Lean counterexample & verified formulations** (`Papers/arxiv_2607_05836/ConditionNumberBound.lean`):
  - Counterexample: `Papers.arxiv_2607_05836.lemma5_inverse_psi_counterexample`.
  - Primal identity and inequality: `Papers.arxiv_2607_05836.byrdNocedalPsi_bfgsUpdate_eq`,
    `Papers.arxiv_2607_05836.byrdNocedalPsi_bfgsUpdate_le_sharp`,
    `Papers.arxiv_2607_05836.byrdNocedalPsi_bfgsUpdate_le`,
    `Papers.arxiv_2607_05836.byrdNocedalPsi_bfgsUpdate_one_eq`.
  - Exact dual identity for $H_{k+1}$: `Papers.arxiv_2607_05836.byrdNocedalPsi_bfgsInvUpdate_eq`.

---

### 2. Intermediate Potential and Eigenvalue-Enclosure Claims in the Proof of Theorem 6 (`Li_26.tex`, lines 566–602)

- **Source location**: Section 3, proof of Theorem 6 (Eqs. 28 and 33, `Li_26.tex`, lines 566–602)
  and Section 4, proof of Theorem 9 (Eq. 40, `Li_26.tex`, lines 825–829), in `arXiv:2607.05836`.
- **Intermediate claim in proof**: Summing the inverse-matrix inequality from Lemma 5 yields
  $\psi(H_{k+1}) \le C^*(n, m, \epsilon, M)$ (Eq. 28) and hence every eigenvalue of $H_{k+1}$ lies
  in $[m_1, M_1]$ (Eq. 33), where $0 < m_1 \le 1 \le M_1$ solve
  $\lambda - \ln\lambda = C^*(n, m, \epsilon, M) - n + 1$.
- **Mathematical analysis**: Because Lemma 5 does not bound $\psi(H_{k+1})$ directly in that form,
  a valid Two-Sided L-BFGS buffer can have $\psi(H_{k+1}) > C^*(n, m, \epsilon, M)$ and
  $\lambda_{\max}(H_{k+1}) > M_1$. Specifically, for $n = 2$, $m = 2$, $\epsilon = 1$, $M = 101$,
  admissible pairs $s_1 = (1, 0), y_1 = (1, 10)$ and $s_2 = (0, 1), y_2 = (0, 1)$ (or scaled
  multiples arising along a smooth Strong-Wolfe trajectory of Algorithm 3) yield $\gamma = 1$ and
  $H = \mathrm{diag}(101, 1)$, so $\lambda_{\max}(H) = 101 > 30 > M_1(2, 2, 1, 101)$ and
  $\psi(H) = 102 - \ln 101 > 25 > C^*(2, 2, 1, 101)$.

  Nevertheless, **Theorem 6's main conclusion $\kappa_2(H_{k+1}) \le M_1 / m_1$ is completely
  true** for all $n \ge 1$, $m \ge 0$, and $0 < \epsilon \le M$: combining the primal Loewner
  bound $\lambda_{\max}(H_{k+1}^{-1}) \le (\hat{m} + 1) M$ with the inverse BFGS Rayleigh bound
  $\lambda_{\max}(H_{k+1}) \le \frac{\hat{m} + 1}{\epsilon} (4 M / \epsilon)^{\hat{m}}$ gives
  $\kappa_2(H_{k+1}) \le (\hat{m} + 1)^2 \frac{M}{\epsilon} (4 M / \epsilon)^{\hat{m}}$, which is
  bounded above by $M_1 / m_1$ via concavity of $\ln$ and root lower bounds on
  $\lambda - \ln\lambda = C^* - n + 1$. Likewise, in Theorem 9, the search-direction cosine bound
  $\cos\theta_k \ge 1 / \kappa_2(H_k) \ge 1 / \kappa_{\max}$ follows directly from $H_k$'s own
  extremal eigenvalues $[\lambda_{\min}(H_k), \lambda_{\max}(H_k)]$ without requiring
  $\lambda_i(H_k) \in [m_1, M_1]$.
- **Lean counterexamples & unconditional proofs**:
  - Algebraic `Fin 2` counterexample to intermediate claims:
    `Papers.arxiv_2607_05836.psi_and_maxEigenvalue_exceed_cStar_and_M1_witness`
    (`Papers/arxiv_2607_05836/ConditionNumberBound.lean`).
  - Full `C^∞` non-convex Strong-Wolfe Algorithm 3 trajectory counterexample satisfying all
    hypotheses of Theorems 6 and 9:
    `Papers.arxiv_2607_05836.erratum2_trajectory_counterexample`
    (`Papers/arxiv_2607_05836/GlobalConvergence.lean`).
  - Unconditional proofs of Theorem 6 and Theorem 9:
    `Papers.arxiv_2607_05836.twoSidedLbfgs_spectralCond_le`,
    `Papers.arxiv_2607_05836.twoSidedLbfgs_l2CondNumber_le`,
    `Papers.arxiv_2607_05836.IsTwoSidedLBFGSTrajectory.l2CondNumber_invMatrix_le`,
    `Papers.arxiv_2607_05836.tendsto_norm_gradient_zero_of_twoSidedLBFGS`.

---

### 3. Minor Typographical Notes (Formalized Quietly)

The following benign typographical slips in displayed equations and proof prose are handled quietly
using the standard mathematical formulas stated elsewhere in `Li_26.tex`:

- **Eq. (10) (`Li_26.tex`, line 248)**: The left-hand side of the strong Wolfe curvature condition
  is printed as $|\nabla f(x_k + \alpha_k p_k)^\top|$, omitting the search-direction vector $p_k$;
  Theorem 9 (`Li_26.tex`, line 652) prints the complete expression
  $|\nabla f(x_k + \alpha_k p_k)^\top p_k| \le c_2 |\nabla f(x_k)^\top p_k|$.
- **Proof of Theorem 6 (`Li_26.tex`, lines 439, 444)**: Line 439 omits `$\le M$` after
  `$\frac{\|y_k\|^2}{y_k^T s_k}$` (stated in Eq. 16 and line 514), and Eq. (19) writes $\rho_k$ for
  $\rho_j$ on the first factor.
- **Proof of Theorem 9 (`Li_26.tex`, lines 727, 738, 781)**: Line 738 writes
  $x_{k+1} = x_k - \alpha_k p_k$ for $x_{k+1} = x_k + \alpha_k p_k$ (cf. Eq. 3 and Algorithm 3,
  line 384), and lines 727 and 781 omit a factor of $\|p_k\|$ and an exponent $2$ that are
  immediately restored on lines 741 and 785.

## Source & Attribution

- **Title**: *On the Condition Number Upper Bound of the L-BFGS Inverse Hessian Approximation Matrix with a Two-Sided Geometric Envelope Safeguarding Mechanism*
- **Author(s)**: Don Li
- **Copyright**: Copyright © 2026 Don Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05836 (`arXiv:2607.05836v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, algorithmic transitions,
and analytical benchmark functions in Sections 1–5 of `arXiv:2607.05836` in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorems or unproven
conjecture hypotheses:

- **Quasi-Newton foundations and Two-Sided L-BFGS (Sections 1–2)**: secant equations for primal and
  inverse BFGS updates, the `C^2` fundamental-theorem integral secant identity along line segments,
  unique strict minimization of the local quadratic model by $p_k = -B_k^{-1} \nabla f(x_k)$,
  directional-ray characterizations of Armijo, weak Wolfe, and strong Wolfe step lengths,
  equivalence of the two-loop L-BFGS recursion with the dense inverse-Hessian update, operator and
  Euclidean spectral condition numbers, Oren–Spedicato scaling bounds under the two-sided
  $[\epsilon, M]$ geometric envelope, and the Algorithm 3 FIFO buffer and scaling state machine.
- **Trace-determinant calculus and uniform condition number bound (Section 3)**: Byrd–Nocedal
  potential $\psi(A) = \mathrm{tr}(A) - \ln(\det A)$, exact primal and inverse BFGS identities,
  existence and uniqueness of the positive roots $0 < m_1 \le 1 \le M_1$ of
  $\lambda - \ln\lambda = C^*(n, m, \epsilon, M) - n + 1$, and an unconditional proof of Theorem 6
  establishing $\kappa_2(H_{k+1}) \le \kappa_{\max} = M_1 / m_1$ for all $n \ge 1$, $m \ge 0$, and
  $0 < \epsilon \le M$ across every iteration of Algorithm 3 (initial, accepted, and skipped).
- **Non-convex global convergence and analytical benchmarks (Sections 4–5)**: uniform search-direction
  cosine lower bound $\cos\theta_k \ge 1 / \kappa_2(H_k) \ge 1 / \kappa_{\max}$, Zoutendijk's
  summability theorem on bounded sublevel sets without convexity assumptions, Theorem 9 proving
  $\sum_{k=0}^\infty \|\nabla f(x_k)\|^2 < \infty$ and $\lim_{k \to \infty} \|\nabla f(x_k)\| = 0$,
  smooth non-convex trajectory witnesses, and the high-dimensional Rosenbrock and modified DIXMAAN
  benchmark objectives from Sections 5.1–5.2. Empirical wall-clock plots and MNIST autoencoder
  experiments in Section 5.3 are numerical simulations outside formal theorem statements.

See `## Formalization Notes` for mathematical notes on the primal vs. inverse statement of Lemma 5
and the intermediate eigenvalue-interval step in Theorem 6's proof, along with compiling Lean
counterexamples confirming why both headline theorems (Theorem 6 and Theorem 9) hold unconditionally.

## Section-to-Module Mapping

| Paper Section (`Li_26.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §1–§1.3 Introduction, BFGS, L-BFGS, OS Scaling, Condition Number, Envelope (lines 46–370) | `Papers.arxiv_2607_05836.QuasiNewtonEnvelope` | `integral_fderiv_gradient_stepVec_eq_gradDiff`, `bfgsUpdate_secant_condition`, `bfgsInvUpdate_secant_condition`, `isStrictMin_quasiNewtonQuadModel_iff`, `satisfiesStrongWolfe_line_iff_euclidean`, `opCondNumber`, `l2CondNumber_eq_spectralCond`, `InTwoSidedEnvelope`, `InTwoSidedEnvelope.orenSpedicato_mem_Icc` |
| §2 Two-Sided L-BFGS Algorithm 3 (lines 371–405) | `Papers.arxiv_2607_05836.QuasiNewtonEnvelope` | `TwoSidedLBFGSState`, `twoSidedLBFGSInit`, `twoSidedLBFGSUpdateBuffer`, `twoSidedLBFGSInvMatrix`, `twoSidedLBFGSDir`, `IsExactTwoSidedState`, `IsTwoSidedLBFGSTrajectory` |
| §3 Trace-Determinant Lemma & Theorem 6 Condition Number Upper Bound (lines 406–614) | `Papers.arxiv_2607_05836.ConditionNumberBound` | `byrdNocedalPsi`, `byrdNocedalPsi_bfgsUpdate_le`, `byrdNocedalPsi_bfgsInvUpdate_eq`, `lemma5_inverse_psi_counterexample`, `traceDetBoundCStar`, `twoSidedLowerRoot`, `twoSidedUpperRoot`, `twoSidedKappaMax`, `twoSidedLbfgs_spectralCond_le`, `twoSidedLbfgs_l2CondNumber_le` |
| §4 Global Convergence Analysis, Definitions 7–8 & Theorem 9 (lines 615–876) | `Papers.arxiv_2607_05836.GlobalConvergence` | `IsTwoSidedLBFGSTrajectory.l2CondNumber_invMatrix_le`, `searchDirCosine`, `IsTwoSidedLBFGSTrajectory.inv_kappaMax_le_searchDirCosine`, `HasBoundedLevelSet`, `HasLipschitzGradientOn`, `IsTwoSidedLBFGSTrajectory.summable_zoutendijk`, `summable_norm_gradient_sq_of_twoSidedLBFGS`, `tendsto_norm_gradient_zero_of_twoSidedLBFGS` |
| §5 Analytical Benchmark Functions & Trajectory Witnesses (lines 877–952) | `Papers.arxiv_2607_05836.GlobalConvergence` | `rosenbrockObjective`, `rosenbrockObjective_eq_zero_iff`, `contDiff_rosenbrockObjective`, `modifiedDixmaanObjective`, `modifiedDixmaanObjective_eq_one_iff`, `contDiff_modifiedDixmaanObjective`, `erratum2_trajectory_counterexample`, `exists_intendedDomain_twoSidedLBFGS_convergence_witness` |
| Umbrella Export | `Papers.arxiv_2607_05836` | Re-exports `QuasiNewtonEnvelope`, `ConditionNumberBound`, and `GlobalConvergence` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_05836
lake exe axioms --module Papers.arxiv_2607_05836
```
