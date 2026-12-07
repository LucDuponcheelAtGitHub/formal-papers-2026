# Lean 4 Formalization of `arxiv-2605.20770`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Data-informed posterior approximation for Bayesian linear inverse problems*, Haibo Li
(`arXiv:2605.20770v1`).

All theorems are proved using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`.

## Formalization Notes

The notes below record every difference from the source statement identified in
`arXiv:2605.20770v1` (*Data-informed posterior approximation for Bayesian linear inverse problems*,
Haibo Li), together with its counterexample, compiling Lean disproof, and sharp amended theorem.

### Note 1: Third Q-GKB Bidiagonal Relation at $k = k_b$ (Section 3.1, Proposition 3.1 Part (a))

1. **Source location**: Section 3.1, Proposition 3.1, Part (a), third displayed bidiagonal matrix
   relation (stated for all $1 \le k \le k_b$):
   $$\Gamma^{-1} U_{k+1} = V_k B_k^\top + \alpha_{k+1} v_{k+1} e_{k+1}^\top.$$
2. **Counterexample explanation**: When the Q-GKB breakdown step $k_b$ occurs with
   $\alpha_{k_b+1} = 0$ and $\beta_{k_b+1} > 0$ (1-based paper indexing; 0-based Lean index
   $k = k_b$), the unnormalized residual vector
   $s_{k_b+1} = \Gamma^{-1} u_{k_b+1} - \beta_{k_b+1} v_{k_b}$ lies in $\ker(M)$ (so
   $\alpha_{k_b+1} = 0$ and the normalized iterate $v_{k_b+1}$ is $0$), yet $s_{k_b+1}$ need not be
   $0$ in $\mathbb{R}^m$. For $m = 2$, $n = 1$, $G = (1, 0)^\top$, $\Sigma = (1)$, $\Gamma = I_2$,
   and $y = (1, 1)^\top$, we have $\Sigma \succ 0$, $\Gamma \succ 0$, $y \neq 0$, $k_b = 1$,
   $\beta_2 = 1/\sqrt{2} > 0$, $\alpha_2 = 0$, and $s_2 = (0, -\sqrt{2})^\top \neq 0$. Thus the
   $(2, 2)$ entry of $\Gamma^{-1} U_2$ is $-1/\sqrt{2}$ while the $(2, 2)$ entry of
   $V_1 B_1^\top + \alpha_2 v_2 e_2^\top$ is $1/\sqrt{2}$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2605_20770.not_qgkb_third_bidiag_at_breakdown` in
   `Papers/arxiv_2605_20770/QuotientKrylov.lean` (proves `S.PosDef`, `Γ.PosDef`, `y ≠ 0`,
   `qgkbBreakdownStep (dataGram G S) Γ y = 1`, and the inequality of the two matrices).
4. **Sharp amended Lean theorems** (`Papers/arxiv_2605_20770/QuotientKrylov.lean`):
   - Unconditional raw residual identity for all $k \le k_b$:
     `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq_raw`
     (`Γ⁻¹ * U_{k+1} = V_k * B_kᵀ + vecMulVec s_k (Pi.single (Fin.last k) 1)`).
   - Conditional normalized identity under the sharp hypothesis
     `k < k_b ∨ α_k ≠ 0 ∨ β_k = 0`: `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq`.
   - Unconditional left-multiplied identities after $M$ or $G^\top$ (annihilating $\ker(M)$
     components): `Papers.arxiv_2605_20770.mul_inv_mul_qgkbMatU_eq`,
     `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_eq`, and
     `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_breakdown`.

### Note 2: Initial-Step Frobenius Error Recurrence at $k = 0$ (Section 4.2, Lemma 4.1)

1. **Source location**: Section 4.2, Lemma 4.1 (squared Frobenius-error recurrence) and its
   Appendix A proof:
   $$\gamma_{k+1}^2 = \gamma_k^2 - 2\alpha_{k+1}^2\beta_{k+1}^2 - (\alpha_{k+1}^2 + \beta_{k+2}^2)^2.$$
2. **Counterexample explanation**: At step $k = 0$, $\widehat{A}_0 = 0$ and
   $T_1 = B_1^\top B_1 = [\alpha_1^2 + \beta_2^2]$ is a $1 \times 1$ matrix, so passing from
   $\widehat{A}_0 = 0$ to $\widehat{A}_1$ involves no off-diagonal $2 \alpha_1^2 \beta_1^2$ coupling
   term ($v_0 = 0$, $P_0 = 0$, and $e_k$ in the Appendix A proof requires $k \ge 1$). The true
   step-$0$ difference is $\gamma_1^2 = \gamma_0^2 - (\alpha_1^2 + \beta_2^2)^2$, so the literal
   formula fails whenever $\alpha_1 \beta_1 \neq 0$ (i.e., whenever $k_b \ge 1$). Explicitly, for
   $m = n = 1$, $G = \Sigma = \Gamma = (1)$, and $y = (1)$, we have $\Sigma \succ 0$,
   $\Gamma \succ 0$, $y \neq 0$, $k_b = 1 \ge 0 + 1$, $\gamma_0^2 = 1$, $\gamma_1^2 = 0$,
   $\alpha_1 = \beta_1 = 1$, $\beta_2 = 0$, and the literal right-hand side evaluates to
   $1 - 2\cdot 1 \cdot 1 - (1 + 0)^2 = -2 < 0$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2605_20770.not_lanczosFrobError_recurrence_at_zero` in
   `Papers/arxiv_2605_20770/PosteriorAccuracy.lean` (proves `S.PosDef`, `Γ.PosDef`, `y ≠ 0`,
   `0 + 1 ≤ qgkbBreakdownStep (dataGram G S) Γ y`, and provides a counterexample to the literal
   $k = 0$ identity).
4. **Sharp amended Lean theorems** (`Papers/arxiv_2605_20770/PosteriorAccuracy.lean`):
   - Sharp all-$k$ recurrence for every $k + 1 \le k_b$:
     `Papers.arxiv_2605_20770.lanczosFrobError_sq_succ`
     (0-based `if k = 0 then 0 else 2 * α_k² * β_k²`).
   - Literal recurrence for $1 \le k$ and $k + 1 \le k_b$:
     `Papers.arxiv_2605_20770.lanczosFrobError_sq_succ_of_pos`.

### Additional Non-Breaking Edge Cases and Proof Clarifications

The following minor hypotheses and conventions in the source paper do not affect the main results
when read under the paper's $1 \le k \le k_b$ index convention (Section 3.1), and are handled
explicitly in Lean:

* **Section 4.1, Proposition 4.1 (proof)**: The proof states that $W = \Gamma^{-1/2} U_{k+1}$ is
  column 2-orthonormal, which fails at $k = k_b$ when $\beta_{k_b+1} = 0$ ($u_{k_b+1} = 0$). The
  stated formula `Papers.arxiv_2605_20770.approxNegLogMarginalLik_eq_compactSVD` still holds
  unconditionally for all $k \le k_b$ via
  `Papers.arxiv_2605_20770.qgkbMatU_transpose_mul_inv_mul_qgkbBidiag`.
* **Section 4.1, Proposition 4.2**: The equality $\widehat{x}_\lambda^{(k)} = x_\lambda^{(k)}$
  requires $1 \le k$ (matching the Section 3.1 and Algorithm 2 scope), since at $k = 0$,
  $\widehat{x}_\lambda^{(0)} = \lambda^{-1} \Sigma G^\top \Gamma^{-1} y$ whereas
  $x_\lambda^{(0)} = 0$; proved sharply in
  `Papers.arxiv_2605_20770.approxPosteriorMean_eq_hybridPosteriorMean` and
  `Papers.arxiv_2605_20770.exists_approxPosteriorMean_zero_ne_hybridPosteriorMean_zero`.
* **Section 4.2, Lemma 4.2 and Theorem 4.1**: Lemma 4.2 is stated for SPD matrices and the proof of
  Theorem 4.1 refers to $\widehat{A}_k$ as SPD, although $\widehat{A}_k$ has rank at most $k$ and is
  only positive semidefinite for $k < n$;
  `Papers.arxiv_2605_20770.l2_opNorm_inv_one_add_sub_inv_one_add_le` is generalized to all
  positive-semidefinite matrices.
* **Section 4.2, Lemma 4.1 (Appendix A proof)**: The proof writes $\zeta_k > 0$ instead of
  $\zeta_k \ge 0$ (as stated in Lemma 4.1); at $k = k_b$ when $k_b = \mathrm{rank}(G)$,
  $\zeta_{k_b} = 0$, so only $0 \le \zeta_k$ holds
  (`Papers.arxiv_2605_20770.lanczosTraceError_nonneg`).

## Source & Attribution

- **Title**: *Data-informed posterior approximation for Bayesian linear inverse problems*
- **Author(s)**: Haibo Li
- **Copyright**: Copyright © 2026 Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20770v1 (`arXiv:2605.20770v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Layer 3 (`PaperLib/`)
- [`PaperLib/Analysis/Matrix/ForstnerDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/ForstnerDistance.lean)
  and `PaperLib/Analysis/ForstnerDistance`:
  general affine-invariant Förstner–Moonen SPD distance `Matrix.forstnerDist` over `[RCLike 𝕜]`
  (positivity, exact separation, spectral & generalized-pencil characterizations, symmetry,
  inversion/congruence/scaling invariances, symmetrized trace-ratio and quadratic difference upper
  bounds, and concrete `Fin 2` witnesses).

### Layer 4 (`Papers/arxiv_2605_20770/`)
- [`Papers/arxiv_2605_20770.lean`](Papers/arxiv_2605_20770/): umbrella module re-exporting all six
  paper modules.
- [`Papers/arxiv_2605_20770/Posterior.lean`](Papers/arxiv_2605_20770/Posterior.lean): Sections 1–2 (Propositions 2.1 and
  2.2, `covUpdate` localization, and `paramObjective` MAP uniqueness).
- [`Papers/arxiv_2605_20770/DataSpace.lean`](Papers/arxiv_2605_20770/DataSpace.lean): Sections 2–3.1 (`WeightedSpace`,
  `DataQuotientSpace`, Theorem 2.1, LIS Hessian/covariance equivalence, `dataForward`, and
  Lemma 3.1).
- [`Papers/arxiv_2605_20770/QuotientKrylov.lean`](Papers/arxiv_2605_20770/QuotientKrylov.lean): Section 3.1
  (`quotientObjective`, `QGKBStep`, `qgkbRec`, `qgkbBreakdownStep`, Algorithm 1, Proposition 3.1
  Part (a), and Note 1 disproof `not_qgkb_third_bidiag_at_breakdown`).
- [`Papers/arxiv_2605_20770/KrylovSpectral.lean`](Papers/arxiv_2605_20770/KrylovSpectral.lean): Sections 3.1–3.2
  (Proposition 3.1 Part (b), Theorem 3.1, Theorem 3.2, `approxHessian` / `approxPosteriorCov` /
  `approxPosteriorMean`, and concrete kernel witness `exists_krylov_spectral_witness_fin_one`).
- [`Papers/arxiv_2605_20770/EmpiricalBayes.lean`](Papers/arxiv_2605_20770/EmpiricalBayes.lean): Section 4.1 (exact
  marginalization Gaussian integral, `negLogMarginalLik`, `qgkbDataGramApprox`, Proposition 4.1,
  projected least-squares equivalence, Proposition 4.2, Algorithm 2, and $k = 0$ sharpness).
- [`Papers/arxiv_2605_20770/PosteriorAccuracy.lean`](Papers/arxiv_2605_20770/PosteriorAccuracy.lean): Section 4.2 and
  Appendix A (Lemma 4.1, Lemma 4.2, Theorem 4.1, Note 2 disproof
  `not_lanczosFrobError_recurrence_at_zero`, and concrete $3 \times 4$ non-diagonal rank-deficient
  joint intended-domain witness `exists_intended_domain_joint_witness_fin_three_four`).
