# The Marcus–Minc Transform Inequality (`arXiv:2609.29262v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Yair Lavi's preprint *"The Marcus–Minc Transform Inequality"* (`arXiv:2609.29262v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms.

## Source & Attribution

- **Title**: *The Marcus-Minc Transform Inequality*
- **Author(s)**: Yair Lavi
- **Copyright**: Copyright © 2026 Yair Lavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29262 (`arXiv:2609.29262v1`); arXiv math.CO (2026), dated 24 September 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.29262v1` (`marcus-minc-transform-inequality.tex`), covering every definition, proposition, lemma, theorem, and equation across Sections 1–6.

## Main Formalized Results

All public definitions and theorems live inside `namespace Papers.arxiv_2609_29262`:

1. **Theorem 1.1 — The Marcus–Minc Transform Inequality and Equality Cases (`marcusMinc_ineq`, `marcusMinc_eq_iff`)**:
   For every integer $n \ge 2$ and every $n \times n$ doubly stochastic matrix $A \in \Omega_n$, with $J_n = \frac{1}{n}\mathbf{1}\mathbf{1}^{\mathsf T}$ and $\tau_n(A) = \frac{n J_n - A}{n - 1}$,
   $$\mathrm{per}\,A \ge \mathrm{per}\,\tau_n(A).$$
   Equality holds if and only if:
   - $n = 2$ (every $A \in \Omega_2$),
   - $n = 3$ and $A = J_3$ or $A = (\mathbf{1}\mathbf{1}^{\mathsf T} - P)/2$ for some $3 \times 3$ permutation matrix $P$ (giving seven distinct equality cases, verified by `card_fin_three_equalityCases`), or
   - $n \ge 4$ and $A = J_n$.

2. **Theorem 1.2 — Two-Scale Exponential Lower and Quadratic Upper Bounds (`marcusMinc_two_scale_bounds`, `exp_le_permanent_div_vdwConstant`, `permanent_marcusMincTransform_div_vdwConstant_le`)**:
   With $d_n = n!/n^n$, $a_n = \frac{1}{2n} + \frac{1}{3n^2}$, and $\beta_n = \frac{T_n(1/(n-1)) - 1}{n - 1}$,
   $$\frac{\mathrm{per}\,A}{d_n} \ge \exp\!\left(a_n \|A - J_n\|_F^2\right), \qquad \frac{\mathrm{per}\,\tau_n(A)}{d_n} \le 1 + \beta_n \|A - J_n\|_F^2.$$

3. **Quantitative Separation in Orders $n \ge 4$ (`quantGapCoeff_pos`, `marcusMincGap_ge`, `one_div_eight_lt_upperCoeff_four_lt_lowerCoeff_four`)**:
   For every $n \ge 4$, $\beta_n < a_n$ (with $\frac{1}{8} < \beta_4 = \frac{31}{243} < a_4 = \frac{7}{48}$), and the permanent gap $G_n(A) = \mathrm{per}\,A - \mathrm{per}\,\tau_n(A)$ satisfies
   $$G_n(A) \ge d_n \epsilon_n \|A - J_n\|_F^2,$$
   where $\epsilon_4 = \frac{71}{3888} > 0$ and $\epsilon_n = \frac{1}{2n} - \frac{n}{(n-1)(2(n-2)^2 - n)} > 0$ for $n \ge 5$.

4. **Gurvits's Coefficient Inequality (`gurvits_coeff_bound`)**:
   For every real-stable homogeneous polynomial $p \in \mathbb{R}[x_1, \dots, x_m]$ of degree $m$ in $m$ variables with nonnegative coefficients,
   $$[x_1 \cdots x_m]p \ge \frac{m!}{m^m}\,\mathrm{Cap}(p).$$

5. **Zero-Margin Subpermanent Bound (`abs_subpermanentSum_le`)**:
   For $2 \le k \le n$ and every $n \times n$ real matrix $X$ with zero row and column sums and $\|X\|_{2 \to 2} \le 1$,
   $$|\sigma_k(X)| \le \frac{\sigma_k(Q)}{n - 1} \|X\|_F^2,$$
   where $Q = I_n - J_n$ and $\sigma_k(X)$ denotes the sum of permanents of all $k \times k$ submatrices of $X$.

6. **Direct Low-Order Analysis and Non-Vacuity Witnesses (`marcusMinc_ineq_fin_three`, `marcusMinc_eq_iff_fin_three`, `marcusMinc_eq_of_fin_two`, `witness_fin_two_nonuniform_eq`, `witness_fin_three_nonuniform_eq`, `witness_fin_three_strict`, `witness_fin_four_and_five_strict`)**:
   Direct proofs for orders $3$ and $2$ along with explicit doubly stochastic matrices verifying non-uniform equality in orders $2$ and $3$ and strict inequality in orders $3$, $4$, and $5$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella Export | [`Papers/arxiv_2609_29262.lean`](Papers/arxiv_2609_29262/) | Re-exports all modules below |
| Section 1 & Eq. `(3.1)` | [`Defs.lean`](Papers/arxiv_2609_29262/Defs.lean) | `uniformMatrix`, `marcusMincTransform`, `vdwConstant`, `lowerCoeff`, `upperPoly`, `upperCoeff`, `marcusMincGap`, `quantGapCoeff`, `HasZeroMargins`, `zeroSumProj`, `subpermanentSum` |
| Section 2 (Prop. 2.1, Eq. `(1.6)` lower) | [`LowerBound.lean`](Papers/arxiv_2609_29262/LowerBound.lean) | `gurvits_coeff_bound`, `permanent_ge_one_col_bound`, `colEntropy`, `colSqDev`, `sum_cube_sub_sq_inv_ge`, `sum_colEntropy_sub_ge`, `exp_le_permanent_div_vdwConstant` |
| Section 3 (Lemma 3.1, Eqs. `(3.2)`–`(3.9)`) | [`SubpermanentBound.lean`](Papers/arxiv_2609_29262/SubpermanentBound.lean) | `TensorPow`, `tensorPowMatrix`, `projIsotropicTensor`, `norm_sq_contractTensor_projIsotropicTensor`, `abs_subpermanentSum_le`, `l2_opNorm_le_one_of_mem_doublyStochastic` |
| Sections 4–5 (Thm. 1.2, Eqs. `(1.6)`–`(1.9)`) | [`UpperAndSeparation.lean`](Papers/arxiv_2609_29262/UpperAndSeparation.lean) | `permanent_uniformMatrix_add_smul`, `permanent_uniformMatrix_add_smul_zeroSumProj`, `permanent_marcusMincTransform_div_vdwConstant_le`, `marcusMinc_two_scale_bounds`, `quantGapCoeff_pos`, `marcusMincGap_ge`, `marcusMinc_ineq_of_four_le`, `marcusMinc_eq_iff_of_four_le` |
| Section 6 & Thm. 1.1 (Eq. `(1.3)`) | [`LowOrdersAndMain.lean`](Papers/arxiv_2609_29262/LowOrdersAndMain.lean) | `marcusMincGap_fin_three`, `row_cubic_identity_fin_three`, `schur_identity_fin_three`, `halfComplementPermMatrix`, `marcusMinc_ineq_fin_three`, `marcusMinc_eq_iff_fin_three`, `card_fin_three_equalityCases`, `marcusMinc_eq_of_fin_two`, `marcusMinc_ineq`, `marcusMinc_eq_iff` |
