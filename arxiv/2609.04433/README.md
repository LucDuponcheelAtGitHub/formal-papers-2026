# Improving the Efficiency of a Hyperpower Method for Approximating Inverse Matrices (`arXiv:2609.04433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (proved under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical results in Alicia Cordero and Juan R. Torregrosa, *Improving the efficiency of a Hyperpower method for approximating inverse matrices* (`arXiv:2609.04433v1`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Alicia Cordero and Juan R. Torregrosa, *Improving the efficiency of a Hyperpower method for approximating inverse matrices* (`arXiv:2609.04433v1`, compiled source `ex_article.tex`).

### 1. Initial Residual Threshold and Convergence Order in Theorem 2.1

- **Location**: `ex_article.tex`, Section 2, Theorem 2.1, lines 108–110 and proof lines 144–175.
- **Source statement**: Theorem 2.1 states that if $A \in \mathbb{C}^{n \times n}$ is nonsingular and $X_0 \in \mathbb{C}^{n \times n}$ satisfies $\|I - A X_0\| \le \sigma < 1$, then the CTM iteration converges to $A^{-1}$ with order of convergence six.
- **Discrepancies**:
  1. **Contraction threshold ($\sigma < 1$ vs. $3 \sigma^3 < 1$)**: Inside the proof (`ex_article.tex:148`), the geometric contraction bound $\|R_{k+1}\| \le M \|R_k\|$ with $M = 3 \sigma^3 < 1$ requires $\sigma < (1 / 3)^{1/3} \approx 0.69336$ rather than $\sigma < 1$. In `MainConvergence.lean`, `tendsto_ctmSeq_inv` states this exact hypothesis `3 * σ ^ 3 < 1` (proved equivalent to `σ < (1 / 3)^(1 / 3)` in `three_mul_cube_lt_one_iff`). Moreover, `exists_fin_two_diverges_of_norm_lt_one` in `Papers/arxiv_2609_04433/OrderAndErrata.lean` constructs an explicit counterexample ($A = I_2$, $X_0 = (1 - \frac{4}{5} i) I_2$ under `linftyAlgebraNorm`) with $\|I_2 - A X_0\| = 4 / 5 < 1$ for which $\|R_k\| > 1$ for all $k \ge 1$ and the CTM sequence does not converge to $A^{-1}$.
  2. **Convergence order ($p = 6$ vs. $p = 4$ for matrix dimension $n \ge 2$)**: In the error expansion (`ex_article.tex:158–173`),
     $$e_{k+1} = -\nu_k e_k (A e_k) + (1 + \nu_k) e_k (A e_k)^3 = -e_k\bigl(\nu_k A e_k - (A e_k)^3\bigr) + \nu_k e_k (A e_k)^3,$$
     the proof estimates $\nu_k A e_k - (A e_k)^3 = (-\nu_k I + R_k^2) R_k$ as tending to zero faster than $\|e_k\|^3$ so that the first term becomes $O(\|e_k\|^6)$. In the scalar ($1 \times 1$) real-residual case, $\nu_k I = R_k^2$ holds identically and the quartic term cancels, yielding exact sixth-order decay `‖e_{k+1}‖ ≤ ‖A‖⁵ ‖e_k‖⁶` (`norm_ctmError_ctmStep_le_sixth_order_of_balanced` and `norm_ctmError_ctmStep_le_sixth_order_of_real_scalar`). For $n \ge 2$, however, $\nu_k = \|R_k^2\|^2 / \|R_k\|^2$ is a scalar while $R_k^2$ is a matrix, so $\nu_k I - R_k^2$ is $\Theta(\|R_k\|^2)$ in general, giving unconditional fourth-order convergence `‖e_{k+1}‖ ≤ (2 ‖A‖³ + ‖A‖³ σ²) ‖e_k‖⁴` (`norm_ctmError_ctmSeq_succ_le_fourth_order`).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_04433.exists_fin_two_diverges_of_norm_lt_one` ($A = I_2$, $X_0 = (1 - \frac{4}{5} i) I_2$): satisfies $\|I_2 - A X_0\| = 4/5 < 1$, yet diverges from $A^{-1}$.
  - `Papers.arxiv_2609_04433.exists_fin_two_fourth_order_lower_bound` ($A = I_2$, $X_0 = \operatorname{diag}(1 - \varepsilon, 1 - \varepsilon / 2)$ for $\varepsilon \in (0, 1/4)$): satisfies all standing hypotheses including $\|I_2 - A X_0\| = \varepsilon < (1/3)^{1/3} < 1$, yet
    $$e_1 = R_1 = \operatorname{diag}\!\left(\varepsilon^6,\, -\frac{3}{16}\varepsilon^4 + \frac{1}{16}\varepsilon^6\right),$$
    so $\|e_1\| > \frac{1}{8}\|e_0\|^4 > (1 + \|A\|^5)\|e_0\|^6$.

### 2. Monotonicity and Efficiency Index in Section 3

- **Location**: `ex_article.tex`, Section 3, lines 185–201 (Eq. `(3.2)`–`(3.3)`).
- **Discrepancies**:
  1. **Monotonicity of $EI_{HPp} = p^{1/p}$ (`ex_article.tex:189`)**: The manuscript asserts that $EI_{HPp} = p^{1/p}$ monotonically decreases as $p$ increases. For integer orders $p \ge 2$, however, $2^{1/2} < 3^{1/3}$ (`hyperpowerEfficiencyIndex_two_lt_three`, since $2^3 = 8 < 9 = 3^2$) and $4^{1/4} = 2^{1/2}$ (`hyperpowerEfficiencyIndex_four_eq`). Strict decrease holds on $\{p \in \mathbb{N} \mid p \ge 3\}$ (`hyperpowerEfficiencyIndex_strictAntiOn`).
  2. **Conditional sixth-order assumption in $EI_{CTM} = 6^{1/4}$ (`ex_article.tex:191–194`)**: Eq. `(3.3)` defines `ctmEfficiencyIndex = 6^(1/4)` using local order $p = 6$ and $M = 4$ matrix-matrix products. Because $p = 6$ requires the balanced residual condition $\nu_k I = R_k^2$ (note 1 above), `ctmEfficiencyIndex` and `hyperpowerEfficiencyIndex_lt_ctmEfficiencyIndex` reflect that conditional regime; for general matrix dimension $n \ge 2$, the unconditional fourth-order convergence rate gives unconditional efficiency index $4^{1/4} = \sqrt{2} = EI_{HP4} = EI_{NS}$ (`ctmUnconditionalEfficiencyIndex_eq`).

### 3. Symmetry Description of the Riemann Benchmark Matrix

- **Location**: `ex_article.tex`, Section 5, lines 359–367.
- **Source note**: In the prose introducing the benchmark matrices for Table 6, the Riemann matrix $a_{i,j} = i - 1$ (if $i \mid j$) and $-1$ (otherwise) is referred to as symmetric, whereas for $n \ge 2$ one has $a_{1,2} = 0 \ne -1 = a_{2,1}$ (`riemannMatrix_not_isSymm` in `Papers/arxiv_2609_04433/ImageRestoration.lean`). The symmetric test matrices in that benchmark suite (the Lehmer matrix and the shifted Hilbert/Hankel matrix) are proved symmetric in `lehmerMatrix_isSymm` and `hilbertHalfMatrix_isSymm`.

## Source & Attribution

- **Title**: *Improving the efficiency of a Hyperpower method for approximating inverse matrices*
- **Author(s)**: Alicia Cordero, Juan R. Torregrosa
- **Copyright**: Copyright © 2026 Alicia Cordero, Juan R. Torregrosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04433 (`arXiv:2609.04433v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, algebraic identities, convergence and order-of-convergence theorems, Ostrowski efficiency comparisons, discrete dynamical stability results, and Tikhonov image-restoration spectral contraction bounds from `ex_article.tex` (`arXiv:2609.04433v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Iterative Matrix Inversion Schemes (`Papers/arxiv_2609_04433/Defs.lean`)**:
   - Classical Newton–Schulz iteration `newtonSchulzStep` / `newtonSchulzSeq` (Eq. `(1.1)`, `ex_article.tex:62–64`).
   - Standard `p`-th order Hyperpower iteration `hyperpowerStep` / `hyperpowerSeq` (Eq. `(1.2)`, `ex_article.tex:70–72`).
   - Proposed two-step CTM scheme `ctmPredictor`, scalar norm-type accelerator `ctmAccel`, `ctmStep`, and `ctmSeq` (Eq. `(1.4)`, `ex_article.tex:89–93`), parameterized over any submultiplicative matrix algebra norm `AlgebraNorm ℂ (Matrix n n ℂ)` (instantiated in particular by `frobeniusAlgebraNorm` and `linftyAlgebraNorm`).

2. **Residual Identities & Convergence to `A⁻¹` (`Papers/arxiv_2609_04433/MainConvergence.lean`)**:
   - Residual power laws `ctmResidual_newtonSchulzStep` (`R_{k+1} = R_k^2`) and `ctmResidual_hyperpowerStep` (`R_{k+1} = R_k^p`).
   - Predictor residual identity `ctmPredictorResidual_eq_sq` (`R_k^Y = R_k^2`, Eq. `(2.1)`, `ex_article.tex:114–116`).
   - Accelerator upper bound `ctmAccel_le_norm_sq` (`0 ≤ ν_k ≤ ‖R_k‖²`, `ex_article.tex:118–120`).
   - Exact residual polynomial `ctmResidual_ctmStep_eq` (`R_{k+1} = -ν_k R_k^2 + (1 + ν_k) R_k^4`, Eq. `(2.4)`, `ex_article.tex:134–136`) and quartic norm bound `norm_ctmResidual_ctmStep_le_three` (`‖R_{k+1}‖ ≤ 3 ‖R_k‖⁴` when `‖R_k‖ ≤ 1`, Eq. `(2.5)`, `ex_article.tex:138–142`).
   - Geometric residual contraction `norm_ctmResidual_ctmSeq_le` (`‖R_k‖ ≤ (3 σ³)^k ‖R₀‖`) and convergence `tendsto_ctmSeq_inv` (`lim_{k → ∞} X_k = A⁻¹`) for nonsingular `A` under `‖I - A X₀‖ ≤ σ` with `3 σ³ < 1` (`σ < (1 / 3)^(1 / 3)`, Theorem 2.1, `ex_article.tex:108–152`).

3. **Order of Convergence & Dimension-`2` Counterexamples (`Papers/arxiv_2609_04433/OrderAndErrata.lean`)**:
   - Exact error recurrence `ctmError_ctmStep_eq` for `e_k = A⁻¹ - X_k` (`ex_article.tex:154–159`).
   - Unconditional fourth-order convergence `norm_ctmError_ctmStep_le_fourth_order` and `norm_ctmError_ctmSeq_succ_le_fourth_order` valid for every matrix dimension `n` and every submultiplicative matrix norm.
   - Exact sixth-order convergence `norm_ctmError_ctmStep_le_sixth_order_of_balanced` whenever `ν_k I = R_k^2`, and `norm_ctmError_ctmStep_le_sixth_order_of_real_scalar` for scalar real residuals (covering `1 × 1` real-residual matrices).
   - Explicit `2 × 2` counterexamples `exists_fin_two_diverges_of_norm_lt_one` (`‖I₂ - A X₀‖ = 4 / 5 < 1` yet sequence fails to converge to `A⁻¹`) and `exists_fin_two_fourth_order_lower_bound` (`A = I₂`, `X₀ = diag(1 - ε, 1 - ε / 2)`) demonstrating `‖e₁‖ > (1 / 8) ‖e₀‖⁴ > (1 + ‖A‖⁵) ‖e₀‖⁶` for `n ≥ 2` (see `## Formalization Notes`).

4. **Ostrowski Efficiency & Discrete Dynamical Stability (`Papers/arxiv_2609_04433/EfficiencyAndStability.lean`)**:
   - Ostrowski efficiency index identities (`EI_{NS} = EI_{HP4} = 4^(1/4) = √2`, `newtonSchulzEfficiencyIndex_eq_sqrt_two`, `hyperpowerEfficiencyIndex_four_eq`, `ctmUnconditionalEfficiencyIndex_eq`), counterexample `hyperpowerEfficiencyIndex_two_lt_three` (`2^(1/2) < 3^(1/3)`), strict decrease `hyperpowerEfficiencyIndex_strictAntiOn` for `p ≥ 3`, and `hyperpowerEfficiencyIndex_lt_ctmEfficiencyIndex` (`6^(1 / 4) > p^(1 / p)` for all integers `p ≥ 2`, Section 3, `ex_article.tex:177–201`).
   - Complete real fixed-point classification `isFixedPt_ctmRationalMap_iff` (`{0, 1}`) and Theorem 4.2 (`ex_article.tex:235–251`, Eq. `(4.1)` at `ex_article.tex:230–232`): `x = 1` is a superattracting fixed point (`isSuperattractingFixedPt_ctmRationalMap_one`), `x = 0` is a repelling strange fixed point with `|T'(0)| = 6 > 1` (`isRepellingFixedPt_ctmRationalMap_zero`), and `x = ∞` is superattracting via the chart `In(x) = 1 / T(1 / x)` (`isSuperattractingFixedPt_ctmInversionMap_zero`).
   - Unique finite critical point `x = 1` (`deriv_ctmRationalMap_eq_zero_iff`), exact real attracting basin `attractingBasin_ctmRationalMap_one` (`(0, 2)`), real exterior divergence `tendsto_abs_ctmRationalMap_iterate_atTop`, and complex Fatou/Julia sets (`fatouSet_ctmComplexMap` and `juliaSet_ctmComplexMap`, Section 4, `ex_article.tex:253–264`).

5. **Benchmark Matrices & Tikhonov Image Restoration (`Papers/arxiv_2609_04433/ImageRestoration.lean`)**:
   - Symmetry and trace `tr(A) = n` of the Lehmer matrix (`lehmerMatrix_isSymm`, `trace_lehmerMatrix`), non-symmetry of the Riemann matrix for `n ≥ 2` (`riemannMatrix_not_isSymm`), symmetry of the shifted Hilbert/Hankel matrix (`hilbertHalfMatrix_isSymm`), and the exact determinant and invertibility criterion for Leslie population matrices (`det_leslieMatrix`, `isUnit_leslieMatrix`, Section 5, `ex_article.tex:350–383`).
   - Symmetry, positive definiteness, invertibility, quadratic-form contraction `0 ≤ ⟪x, (I - A_reg X₀) x⟫ ≤ (1 - λ² / ‖A_reg‖_F²) ‖x‖²` (`tikhonov_initial_residual_quadratic_bound`), and direct spectral radius bounds `ρ(I - A_reg X₀) ≤ 1 - λ² / ‖A_reg‖_F² < 1` (`tikhonov_initial_residual_spectralRadius_real_lt_one` and `tikhonov_initial_residual_spectralRadius_lt_one`) for the Tikhonov-regularized system `A_reg = Aᵀ A + λ I` (`λ > 0`) with initial guess `X₀ = A_regᵀ / ‖A_reg‖_F²` (Subsection 5.1, `ex_article.tex:454–485`).

**Scope notes**:
- Empirical floating-point CPU timings, iteration counts, and numerical `coc` tables (Tables 2, 4, and 6 in Section 5) are empirical measurements rather than formal mathematical theorems and are omitted.
- The classical Fatou–Julia theorem (Theorem 4.1, `ex_article.tex:223–225`, Fatou 1919 / Julia 1918) is cited in Section 4 as historical motivation for the prose remark after Theorem 4.2; Theorem 4.2 and the exact basin and Fatou/Julia set characterizations for `T` are proved directly without invoking Theorem 4.1.
