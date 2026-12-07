# Formalization of `arXiv:2601.13756v1` — *A turnpike property in an eigenvalue optimization problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor mathematical statement discrepancies encountered while formalizing
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot,
*A turnpike property in an eigenvalue optimization problem*
(`main.tex`, `arXiv:2601.13756v1`). Each item cites the compiled
TeX source location, states the exact discrepancy, links a compiling counterexample in Lean 4,
and links the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Induced Euclidean Norm Identity `‖A‖₂ = σ(A)` for Symmetric Matrices (Remark 2)

- **Source location (`arXiv:2601.13756v1`)**: `main.tex`, Section 2,
  Remark 2 (line 233).
- **Note**: Line 233 states:
  > The induced $L_2$ matrix norm of a matrix $A$ is $\lVert A\rVert_2 = \sqrt{\sigma(A^\top A)}$,
  > and if $A$ is symmetric this gives $\lVert A\rVert_2 = \sigma(A)$.
  For a general real symmetric matrix $A$, $\lVert A\rVert_2 = \max_{i} \lvert \lambda_i(A)\rvert = \max\{\sigma(A), -\lambda_{\min}(A)\}$, which coincides with the largest eigenvalue $\sigma(A)$ when $A$ is positive semidefinite or entrywise nonnegative (via Perron–Frobenius), but can strictly exceed $\sigma(A)$ when $A$ has a negative eigenvalue of larger modulus.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2601_13756.l2_opNorm_ne_maxEigenvalue_symm_counterexample`
  (`Papers/arxiv_2601_13756/MatrixFormulas.lean`), exhibiting the $2 \times 2$ real symmetric diagonal matrix $A = \operatorname{diag}(1, -2)$, for which $A^\top = A$, $\sigma(A) = 1$, and $\lVert A\rVert_2 = 2 \neq 1$.
- **Amended theorems**:
  - For arbitrary entrywise nonnegative real symmetric matrices (covering $B(\lambda)$ for all $\lambda \in \mathbb{R}_{>0}^{n+1}$):
    `Papers.arxiv_2601_13756.isSymm_nonneg_l2_opNorm_eq_maxEigenvalue` and
    `Papers.arxiv_2601_13756.l2_opNorm_rfmMatrix_eq_perronRoot`
    (`Papers/arxiv_2601_13756/MatrixFormulas.lean`).

---

### 2. Lower Index Bound $i = 0$ in the Elementary Inequality of Remark 19

- **Source location (`arXiv:2601.13756v1`)**: `main.tex`, Section 4.3,
  Remark 19 (lines 1725–1728).
- **Note**: Lines 1725–1728 state that the identities in Section 4 allow for an elementary proof of
  $$\bar{q} > \bar{a}_i > \bar{q} - C_{\bar{r}} \beta^i \quad \text{for } 0 \le i \le \lfloor (n + 3) / 2 \rfloor,$$
  with $\beta = 1/2$ and $C_{\bar{r}} = 2 \bar{q} \ln \bar{q} < 3/2$. At $i = 0$, the boundary definition in Eq. (44) sets $\bar{a}_0 = 0$, whereas for every $n \ge 1$ one has $1 < \bar{q}(n) \le 2^{2/3}$, so $2 \ln \bar{q}(n) \le \frac{4}{3} \ln 2 < 1$ and hence
  $$\bar{q}(n) - C_{\bar{r}} (1/2)^0 = \bar{q}(n)\bigl(1 - 2 \ln \bar{q}(n)\bigr) > 0 = \bar{a}_0.$$
  Thus the strict lower inequality fails at $i = 0$ for every $n \ge 1$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2601_13756.optA_hartman_zero_counterexample`
  (`Papers/arxiv_2601_13756/UniversalRecursion.lean`), proving that for every $n \ge 1$,
  $$\bar{q}(n) - (2 \bar{q}(n) \ln \bar{q}(n)) \cdot (1/2)^0 > \bar{a}_0(n).$$
- **Formalized statement**:
  - For all $n \ge 2$ and all $1 \le i \le \lfloor (n + 3) / 2 \rfloor$:
    `Papers.arxiv_2601_13756.optA_hartman_bound`
    (`Papers/arxiv_2601_13756/UniversalRecursion.lean`), proving
    $$\bar{q}(n) - (2 \bar{q}(n) \ln \bar{q}(n)) \cdot (1/2)^i < \bar{a}_i(n) < \bar{q}(n)$$
    with $2 \bar{q}(n) \ln \bar{q}(n) < 3/2$ (`Papers.arxiv_2601_13756.hartman_const_lt`).
  - Note also on `n = 1` in Eq. (54) (line 1694): the strict upper bound $\bar{q}(n) < 2^{2/3}$ is stated for $n > 1$ and proved as `Papers.arxiv_2601_13756.optQ_lt_twoPowTwoThirds`, while at $n = 1$ equality holds: $\bar{q}(1) = 2^{2/3}$ (`Papers.arxiv_2601_13756.optQ_one_eq`), and $\bar{q}(n) \le 2^{2/3}$ holds for all $n \ge 1$ (`Papers.arxiv_2601_13756.optQ_le_twoPowTwoThirds`).

## Source & Attribution

- **Title**: *A turnpike property in an eigenvalue optimization problem*
- **Authors**: Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot
- **Copyright**: Copyright © 2026 Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2601.13756](https://arxiv.org/abs/2601.13756) (`arXiv:2601.13756v1`, staged LaTeX source in `main.tex`, `arXiv math.OC`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under CC BY 4.0 and provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2601_13756.lean` and `Papers/arxiv_2601_13756/` together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2601.13756v1`, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

- **Umbrella module**: `Papers.arxiv_2601_13756` (`Papers/arxiv_2601_13756.lean`), with all paper declarations scoped inside `namespace Papers.arxiv_2601_13756`.
- **Axiom & conjecture status**: Proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero open-conjecture assumptions, and zero external `megatheorem`s.
- **Mathematical scope**: Covers all mathematical definitions, propositions, lemmas, theorems, examples, and dynamical-systems / optimal-control applications in Sections 1–6 of `main.tex`, built on `Mathlib`, `TauCeti` (`TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative`), and `PaperLib` (`PaperLib.Analysis.Matrix.TridiagonalSpectrum`, `PaperLib.LinearAlgebra.Matrix.SymmetricPerron`, `PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality`). Numerical MATLAB plots (Fig. 1 in Example 3, Fig. 3 in Example 9, and the numerical illustration in Section 5) are numerical illustrations; the exact algebraic equations for $n = 1, 2, 3$ and all analytical bounds for $n \ge 2$ and $n \ge 36$ are proved formally.

## Module Mapping & Highlights

1. **`Papers/arxiv_2601_13756/MatrixFormulas.lean` — RFM Matrices, Irreducibility, Norm Identities, and Explicit Spectra**:
   - Defines the $(n + 2) \times (n + 2)$ symmetric tridiagonal matrix $B(\lambda)$ (`rfmMatrix`, Eq. (1)), its $\omega$-reparametrization $A(\omega) = \sum_{i=0}^n \omega_i E_i$ (`omegaMatrix`, `elementarySymTridiag`, Remark 6), and its cyclic extension $C(\lambda)$ (`cyclicRfmMatrix`, Section 6).
   - Proves entrywise nonnegativity, symmetry, irreducibility (`isIrreducible_rfmMatrix`, `isIrreducible_cyclicRfmMatrix`), positivity of the Perron root, coincidence of $\lVert A\rVert_2 = \sigma(A) = \rho(A)$ for entrywise nonnegative symmetric matrices (`isSymm_nonneg_l2_opNorm_eq_maxEigenvalue`, `l2_opNorm_rfmMatrix_eq_perronRoot`), the blow-up lower bound $\lambda_i^{-1} \le \sigma(B(\lambda))^2$ (`inv_le_sq_perronRoot_rfmMatrix`), homogeneity under scaling (`perronRoot_rfmMatrix_smul`, Remark 4), continuity (`continuousOn_perronRoot_rfmMatrix`), and strict antitonicity in $\lambda$ (`perronRoot_rfmMatrix_strictAnti_of_le_ne`).
   - Computes the complete spectrum and normalized Perron eigenvector of $B(1_{n+1})$ (`spectrum_rfmMatrix_allOnes`, `perronRoot_rfmMatrix_allOnes`, `perronVec_rfmMatrix_allOnes`, Eq. (3)) and the exact Perron root and eigenvector of $B(\tilde{\lambda}(n))$ (`tildeLambda`, `perronRoot_rfmMatrix_tildeLambda`, `perronVec_rfmMatrix_tildeLambda`, Eq. (13)).

2. **`Papers/arxiv_2601_13756/OptimalityAndSensitivities.lean` — Feasibility, Strict Convexity, Uniqueness, Symmetry, and Sensitivities**:
   - Formalizes Problem 1 (`IsFeasibleLambda`, `IsOptimalLambda`), proves strict convexity of $\lambda \mapsto \sigma(B(\lambda))$ on $\mathbb{R}_{>0}^{n+1}$ (`strictConvexOn_perronRoot_rfmMatrix`), compactness via the blow-up bound, and existence and uniqueness of the optimal vector $\bar{\lambda}(n)$ (`existsUnique_isOptimalLambda`, `optLambda`, `optSigma`, `optPerronVec`), together with budget saturation $\sum_{i=0}^n \bar{\lambda}_i = n + 1$ (`sum_optLambda_eq`).
   - Proves reflection symmetry $\bar{\lambda}_i = \bar{\lambda}_{n-i}$ and $\bar{v}_i = \bar{v}_{n+3-i}$ (`optLambda_rev`, `optPerronVec_rev`, Eq. (21), Lemma 14 / Eq. (31)), derives the first-order production-rate sensitivity formula $s_i(\lambda) = 2 R(\lambda)^{3/2} v_{i+1} v_{i+2} / \lambda_i^{3/2}$ (`deriv_rfmRate_coord_eq_sensitivity`, Eq. (17)), and establishes equality of all sensitivities at $\bar{\lambda}$ (`rfmRateSensitivity_optLambda_eq`, Eq. (18)).
   - Proves Lemma 13 (`allOnes_not_isOptimalLambda`, `tildeLambda_not_isOptimalLambda`), solves the $n = 1$ case explicitly (`optLambda_one_eq`, `optSigma_one_eq`, Example 8), and proves that $1_{n+2}$ uniquely minimizes $\sigma(C(\lambda))$ on the cyclic simplex (`existsUnique_cyclicRfmMatrix_min`, Section 6).

3. **`Papers/arxiv_2601_13756/UniversalRecursion.lean` — Universal Recursion, Hyperbolic Planar Map, and Growth Bounds**:
   - Transforms the spectral equation $B(\bar{\lambda})\bar{v} = \bar{\sigma}\bar{v}$ into the one-parameter universal recursion $\bar{a}_{i-1} + \bar{a}_{i+1} = \bar{r}\bar{a}_i^2$ (`optA_rec`, Eq. (44)) with $\bar{a}_0 = \bar{a}_{n+3} = 0$, $\bar{a}_1 = 1$, and $\bar{r} = (\bar{\sigma}^2 \bar{\lambda}_0)^{1/3}$, verifies explicit formulas for $\bar{a}_2, \dots, \bar{a}_5$ and exact algebraic equations for $n = 2, 3$ (`optR_two_poly`, `optR_three_eq`), and recovers $\bar{\lambda}_i = (\bar{\lambda}_0/\bar{\sigma})^{2/3} \bar{a}_{i+1}\bar{a}_{i+2}$ (`optLambda_eq_mul_optA`, Eq. (49)).
   - Formalizes the hyperbolic map $F_s(u, v) = (s u^2 - v, u)$ (`hyperbolicMap`, Eq. (51)), its hyperbolic fixed point $(2/s, 2/s)$ (`hyperbolicMap_fixed_point`, Eq. (52)), its Jacobian $\begin{psmallmatrix} 4 & -1 \\ 1 & 0 \end{psmallmatrix}$ (`hasFDerivAt_hyperbolicMap_fixed_point`), and eigenvalues $2 \mp \sqrt{3}$ (`hyperbolicJacobian_mulVec_stable`, `hyperbolicJacobian_mulVec_unstable`).
   - Proves Lemma 21 (`optA_lt_optQ`: $\bar{a}_i < \bar{q} := 2/\bar{r}$), strict concavity and strict monotonicity of $\bar{a}_i$ and $\bar{\lambda}_i$ up to the midpoint (`strictMonoOn_optA_half`, `strictMono_optLambda_half`, `optA_mono_odd_even`, Eq. (22), Lemma 18), uniform bounds $2^{1/3} < \bar{q}(n) < 2^{2/3}$ (`optQ_gt_cubeRootTwo`, `optQ_lt_twoPowTwoThirds`, Eq. (54)), Lemma 20 (`optA_growth`), Lemmas 23 and 24 (`optLambda_lt_four_div_sq_sigma`, `optLambda_gt_interior`, `optLambda_gt_even_mid`, `optLambda_gt_odd_mid`), and the repaired elementary bound of Remark 19 (`optA_hartman_bound`, `optA_hartman_zero_counterexample`).

4. **`Papers/arxiv_2601_13756/MainTheorem.lean` — Main Theorem (Theorem 12), Asymptotic Limits, and Turnpike Properties**:
   - Proves Theorem 12 (`turnpike_main_theorem`), comprising the Perron-root bounds in Eq. (25) (`optSigma_bounds`), the exponential-decay bounds on $\bar{\lambda}_i$ for interior indices in Eq. (26) (`optLambda_interior_bounds`), even midpoints in Eq. (27) (`optLambda_even_mid_bounds`), and odd midpoints in Eq. (28) (`optLambda_odd_mid_bounds`), and the quantitative bound $0 < 4/\bar{\sigma}^2 - \bar{\lambda}_i < 2^{-i}$ for $n \ge 36$ in Eq. (29) (`four_div_sq_optSigma_sub_optLambda_lt_of_ge36`).
   - Deduces the three asymptotic consequences in Section 3: convergence $\lim_{n\to\infty}\bar{\sigma}(n) = 2$ and $\lim_{n\to\infty}\bar{R}(n) = 1/4$ (`tendsto_optSigma_atTop`, `tendsto_optRate_atTop`), the uniform optimal-control turnpike property in Eq. (30) with unique turnpike value $\lambda^* = 1$ (`hasUniformTurnpike_optLambda_at_one`, `eq_one_of_uniformTurnpike_optLambda`), and the lower bound $4/\bar{\sigma}^2 > 1 + 1/n$ refuting exponential turnpike convergence to $\lambda^* = 1$ (`four_div_sq_optSigma_gt_one_add_inv`, `optLambda_mid_lower_bound_nonexp`, `not_exponential_turnpike_at_one`).

5. **`Papers/arxiv_2601_13756/Applications.lean` — Ribosome Flow Model, Linear Mass-Spring Chain, and Discrete-Time Optimal Control**:
   - Formalizes the RFM ODE (`rfmVectorField`, `IsRfmTrajectory`, Eqs. (5)–(6)), interior equilibria (`IsRfmEquilibrium`), equal-flow characterization (`isRfmEquilibrium_iff_eq_flow`, Eq. (7)), spectral steady-state formulas (`rfmSteadyState`, `rfmRate_eq_steady_flow`, Eqs. (10)–(11)), existence and uniqueness of the RFM equilibrium (`existsUnique_isRfmEquilibrium`), specializations at $\tilde{\lambda}(n)$ and $n = 1$, and symmetry/ratio identities at $\bar{\lambda}$ (`optRfmSteadyState_rev`, `optRfmSteadyState_ratio`, Eqs. (23)–(24)).
   - Formalizes the $N$-mass linear spring chain (`massSpringAccel`, `IsMassSpringSolution`, Eq. (19)), Dyson's coordinate transformation to $\dot{u} = S u$ (`dysonMatrix`, `hasDerivAt_dysonState`), diagonal unitary similarity between $S$ and $(-i) B(\lambda_{\mathrm{Dyson}})$ (`dysonUnitary`, `dysonMatrix_conj_eq_rfmMatrix`), equivalence of the maximal characteristic frequency $\omega_{N-1}$ with $\sigma(B(\lambda_{\mathrm{Dyson}}))$ (`isGreatest_dysonFreq_perronRoot`), equivalence of the mechanical budget in Eq. (20) with Eq. (2) (`mechConstraint_iff_sum_dysonLambda`), and the $N = 2$ oscillator reduction (`massSpring_two_freq_eq_perronRoot`).
   - Formalizes the discrete-time optimal control boundary-value system $x(k+1) = 1 - R / (u(k) x(k))$ with $x(0) = 1$, $x(n+1) = 0$ from Section 6 (`rfmSteadyState_discrete_control_eq`, `eq_rfmSteadyState_of_discrete_control`).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Matrix $B(\lambda)$ Eq. (1) & Remark 2 | `MatrixFormulas.lean`, `OptimalityAndSensitivities.lean` | `rfmMatrix`, `isIrreducible_rfmMatrix`, `isSymm_nonneg_l2_opNorm_eq_maxEigenvalue`, `l2_opNorm_rfmMatrix_eq_perronRoot`, `inv_le_sq_perronRoot_rfmMatrix`, `continuousOn_perronRoot_rfmMatrix` |
| Sec. 2, Problem 1 & Eq. (2) | `OptimalityAndSensitivities.lean` | `IsFeasibleLambda`, `IsOptimalLambda`, `strictConvexOn_perronRoot_rfmMatrix`, `existsUnique_isOptimalLambda`, `optLambda`, `optSigma`, `sum_optLambda_eq` |
| Sec. 2, Remarks 4–6 & Eq. (4) | `MatrixFormulas.lean` | `perronRoot_rfmMatrix_smul`, `spectrum_rfmMatrix_allOnes`, `perronRoot_rfmMatrix_allOnes`, `omegaMatrix`, `elementarySymTridiag`, `rfmMatrix_eq_omegaMatrix` |
| Sec. 2.1, RFM ODE & steady state Eqs. (5)–(9), Eqs. (10)–(11) | `Applications.lean` | `rfmVectorField`, `IsRfmTrajectory`, `IsRfmEquilibrium`, `isRfmEquilibrium_iff_eq_flow`, `rfmSteadyState`, `rfmRate_eq_steady_flow`, `existsUnique_isRfmEquilibrium`, `rfmRate_lt_lam` |
| Sec. 2.1, Example 8 & Remark 10 | `MatrixFormulas.lean`, `OptimalityAndSensitivities.lean`, `Applications.lean` | `optLambda_one_eq`, `optSigma_one_eq`, `rfmSteadyState_one`, `tildeLambda`, `perronRoot_rfmMatrix_tildeLambda`, `rfmSteadyState_tildeLambda`, `tildeRate_lt_optRate` |
| Sec. 2.1, Sensitivities Eqs. (16)–(18) | `OptimalityAndSensitivities.lean` | `rfmRate`, `rfmRateSensitivity`, `hasDerivAt_rfmRate_coord`, `deriv_rfmRate_coord_eq_sensitivity`, `rfmRateSensitivity_optLambda_eq` |
| Sec. 2.2, Mass-spring chain Eqs. (19)–(24) | `OptimalityAndSensitivities.lean`, `Applications.lean` | `massSpringAccel`, `IsMassSpringSolution`, `dysonMatrix`, `hasDerivAt_dysonState`, `dysonMatrix_conj_eq_rfmMatrix`, `isGreatest_dysonFreq_perronRoot`, `mechConstraint_iff_sum_dysonLambda`, `optLambda_rev`, `optRfmSteadyState_rev`, `optRfmSteadyState_ratio` |
| Sec. 3, Main Theorem 12 (Eqs. (25)–(29)) & consequences (Eq. (30)) | `MainTheorem.lean` | `optSigma_bounds`, `optLambda_interior_bounds`, `optLambda_even_mid_bounds`, `optLambda_odd_mid_bounds`, `four_div_sq_optSigma_sub_optLambda_lt_of_ge36`, `turnpike_main_theorem`, `tendsto_optSigma_atTop`, `tendsto_optRate_atTop`, `hasUniformTurnpike_optLambda_at_one`, `eq_one_of_uniformTurnpike_optLambda`, `not_exponential_turnpike_at_one` |
| Sec. 4, Lemmas 13, 14, and 15 | `OptimalityAndSensitivities.lean`, `UniversalRecursion.lean` | `allOnes_not_isOptimalLambda`, `tildeLambda_not_isOptimalLambda`, `optPerronVec_rev`, `optMu`, `optMu_eq` |
| Sec. 4.2–4.3, Universal recursion Eqs. (37)–(48), Lemma 18, hyperbolic map Eqs. (51)–(52) | `UniversalRecursion.lean` | `optZ`, `optKappa`, `optZExt_rec`, `optR`, `optA`, `optA_rec`, `optA_symm`, `optR_two_poly`, `optR_three_eq`, `optLambda_eq_mul_optA`, `optA_mono_odd_even`, `hyperbolicMap`, `hyperbolicJacobian`, `hasFDerivAt_hyperbolicMap_fixed_point` |
| Sec. 4.3, Remark 19 & Lemmas 20, 21, 23, and 24 | `UniversalRecursion.lean` | `optQ`, `optA_lt_optQ`, `strictMonoOn_optA_half`, `optQ_gt_cubeRootTwo`, `optQ_lt_twoPowTwoThirds`, `optA_growth`, `optLambda_lt_four_div_sq_sigma`, `optLambda_gt_interior`, `optA_hartman_bound`, `optA_hartman_zero_counterexample` |
| Sec. 6, Cyclic matrix $C(\lambda)$ & discrete-time optimal control | `MatrixFormulas.lean`, `OptimalityAndSensitivities.lean`, `Applications.lean` | `cyclicRfmMatrix`, `isIrreducible_cyclicRfmMatrix`, `existsUnique_cyclicRfmMatrix_min`, `rfmSteadyState_discrete_control_eq`, `eq_rfmSteadyState_of_discrete_control` |
