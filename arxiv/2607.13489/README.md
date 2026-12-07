# Formalization of *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm* (`arXiv:2607.13489v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the paper by Taekyun Kim and Dae San Kim, [`arXiv:2607.13489v1`](https://arxiv.org/abs/2607.13489) (`TK_Kim.tex`).

## Scope & Status

All formalizable definitions, constructions, generating functions, matrix transforms, theorems, and corollaries compiled in `TK_Kim.tex` (Sections 2–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with five typographical/statement discrepancies verified via concrete Lean counterexamples and proved in amended form in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note documents five local statement and display discrepancies encountered while formalizing Taekyun Kim and Dae San Kim, *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm* (`arXiv:2607.13489v1`, `TK_Kim.tex`). Each discrepancy is verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with an explicit counterexample and its amended statement.

1. **Section 2, Eq. (2) (`TK_Kim.tex:118`, `arXiv:2607.13489v1`) — lower summation bound in $\log_\lambda(1 + t)$**:
   The printed series for the degenerate logarithm reads
   $$\log_\lambda(1 + t) = \sum_{k=0}^{\infty} \frac{\lambda^{k-1} (1)_{k, 1/\lambda}}{k!} t^k = \frac{1}{\lambda}\big((1+t)^\lambda - 1\big)$$
   for nonzero $\lambda \in \mathbb{R}$. Because $(1)_{0, 1/\lambda} = 1$, the $k = 0$ summand equals $\lambda^{-1} \neq 0$, whereas $\log_\lambda(1 + 0) = 0$.
   - **Counterexample**: `Papers.arxiv_2607_13489.degenerateLog_eq2_printed_zero_term_disproof` proves that for every $\lambda \neq 0$ in $\mathbb{R}$, evaluating the printed $k \ge 0$ series at $t = 0$ gives $\lambda^{-1} \neq \log_\lambda(1 + 0)$.
   - **Formalization**: Starting the series at $k = 1$ ($k = m + 1$ for $m \in \mathbb{N}$) removes the constant term $\lambda^{-1}$ and converges to $\log_\lambda(1 + t)$ for all $|t| < 1$ and $\lambda \neq 0$ (`Papers.arxiv_2607_13489.hasSum_degenerateLog_one_add`), matching the formal series `Papers.arxiv_2607_13489.degLogOneAdd`.

2. **Section 3, Theorem 3.1 (`TK_Kim.tex:268`, `arXiv:2607.13489v1`) — first relation between $N_n(x)$ and $M_n(x)$**:
   The first display of Theorem 3.1 states $N_n(x) = M_n(x) - n N_{n-1}(x)$ for $n \ge 1$, whereas Eq. (17) (`TK_Kim.tex:233`) in the proof immediately above derives $N_n(x) = M_n(x) - n M_{n-1}(x)$.
   - **Counterexample**: At $n = 2 \ge 1$, $N_2(x) = 2x^2 + 6x + 2$ while $M_2(x) - 2 N_1(x) = 2x^2 + 6x + 4$, differing by $-2 \neq 0$ for every $x \in \mathbb{R}$ (`Papers.arxiv_2607_13489.thm3_1_printed_first_rel_disproof_real`, `Papers.arxiv_2607_13489.thm3_1_printed_first_rel_disproof_poly`).
   - **Formalization**: `Papers.arxiv_2607_13489.polyN_eq_polyM_sub` and `Papers.arxiv_2607_13489.eval_polyN_eq_sub` prove $N_n(x) = M_n(x) - n M_{n-1}(x)$ for all $n \ge 1$.

3. **Section 3, Euler–Seidel matrix display for $(N_n(x))_{n \ge 0}$ (`TK_Kim.tex:323-324`, `arXiv:2607.13489v1`)**:
   In the $N_n(x)$ Euler–Seidel matrix display, entries $(1, 1)$ and $(2, 0)$ are printed with leading term $2x^3$ ($2x^3 + 7x + 3$ and $2x^3 + 8x + 5$), whereas the recurrence $a_{k,n} = a_{k-1,n} + a_{k-1,n+1}$ yields $2x^2 + 7x + 3$ and $2x^2 + 8x + 5$ (the quadratic polynomials actually used in the display to form entries $(2, 1)$ and $(3, 0)$).
   - **Counterexample**: `Papers.arxiv_2607_13489.eulerSeidel_polyN_display_typo_disproof` proves inequality in $\mathbb{R}[X]$ and at $x = 2 \in \mathbb{R}$.
   - **Formalization**: `Papers.arxiv_2607_13489.eulerSeidel_polyN_1_1` and `Papers.arxiv_2607_13489.eulerSeidel_polyN_2_0` verify the exact quadratic entries.

4. **Section 3, Euler–Seidel generating function displays for $K_n(x)$ and $J_n(x)$ (`TK_Kim.tex:371, 433`, `arXiv:2607.13489v1`)**:
   In both displays for $\sum_{n=0}^{\infty} a_{n,0}(x) \frac{t^n}{n!}$, the denominator in the exponent is typeset as `(1-t^{2` rather than `(1 - t)^2`.
   - **Counterexample**: Interpreting the malformed denominator as $1 - t^2$ disagrees with the degree-$2$ coefficient at $x = 1$ ($11 \neq 9$ for $K_n$, $7 \neq 5$ for $J_n$; `Papers.arxiv_2607_13489.egf_eulerSeidel_polyKJ_one_sub_sq_typo_disproof`).
   - **Formalization**: `Papers.arxiv_2607_13489.egf_eulerSeidel_polyK_col_zero` and `Papers.arxiv_2607_13489.egf_eulerSeidel_polyJ_col_zero` prove the exact identities with $(1 - X)^2$.

5. **Section 3, Eq. (36) and Theorem 3.7 (`TK_Kim.tex:468, 478`, `arXiv:2607.13489v1`) — missing sign in $\phi_{n-k}(-x)$**:
   The final sum in Eq. (36) and the statement of Theorem 3.7 omit the minus sign in the second Bell polynomial factor, printing $\sum_{k=0}^{n} \binom{n}{k} 2^k \phi_k(x) \phi_{n-k}(x) = \sum_{k=0}^{n} (-1)^{n-k} {n \brace k} L_k(x)$ instead of $\phi_{n-k}(-x)$ arising from $e^{-x(e^t - 1)}$ at `TK_Kim.tex:467`.
   - **Counterexample**: At $n = 1$, the printed left-hand side evaluates to $3x$ while the right-hand side evaluates to $x$, failing for every nonzero $x \in \mathbb{R}$ (`Papers.arxiv_2607_13489.thm3_7_printed_disproof_real`) and in $\mathbb{R}[X]$ (`Papers.arxiv_2607_13489.thm3_7_printed_disproof_poly`).
   - **Formalization**: `Papers.arxiv_2607_13489.sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL` and `Papers.arxiv_2607_13489.sum_choose_degenerateBell_eq_sum_stirlingSecond_polyL` prove the amended identity with $\phi_{n-k}(-x)$ over any commutative $\mathbb{Q}$-algebra.

## Source & Attribution

- **Title**: *Study on Morgan-Voyce type polynomials with Euler-Seidel algorithm*
- **Author(s)**: Taekyun Kim, Dae san Kim
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.13489 (`arXiv:2607.13489v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2607_13489.lean`](Papers/arxiv_2607_13489/) — Umbrella module re-exporting all formalization submodules.
- [`DegenerateLogAndStirling.lean`](Papers/arxiv_2607_13489/DegenerateLogAndStirling.lean) — Section 2 preliminaries (lines 98–141): formal exponential generating function bridges via canonical `PowerSeries.egf`, compositional-inverse degenerate logarithm $\log_\lambda(1+t)$ (`degLogOneAdd`, `degenerateLog`), and generating-function and limit bridges for canonical `Combinatorics.degUnsignedStirlingFirst`, `degenerateStirlingSecond`, and `Combinatorics.touchardBellPoly`.
- [`EulerSeidelAndMorganVoyce.lean`](Papers/arxiv_2607_13489/EulerSeidelAndMorganVoyce.lean) — Section 2 preliminaries (lines 142–200): standard and degenerate Euler–Seidel matrices (`eulerSeidel`, `degEulerSeidel`), binomial transform bridges (`Combinatorics.binomialTransform`, `Combinatorics.invBinomialTransform`), inversion equivalences, and classic Morgan–Voyce polynomials $b_n(x), B_n(x)$ (`morganVoyceLower`, `morganVoyceUpper`).
- [`FactorialMorganVoyce.lean`](Papers/arxiv_2607_13489/FactorialMorganVoyce.lean) — Section 3 (Part A): factorial Morgan–Voyce type polynomials $M_n(x)$ and $N_n(x)$ (`polyM`, `polyN`), recurrences and explicit formulas (Theorem 3.1, Corollaries 3.2–3.3), and associated Euler–Seidel matrices.
- [`BellMorganVoyce.lean`](Papers/arxiv_2607_13489/BellMorganVoyce.lean) — Section 3 (Part B): polynomials $K_n(x)$, $J_n(x)$, and $L_n(x)$ (`polyK`, `polyJ`, `polyL`), explicit binomial sums, low-degree evaluations, and formal exponential generating functions.
- [`BellConvolutions.lean`](Papers/arxiv_2607_13489/BellConvolutions.lean) — Section 3 (Part B): structural interrelations (Theorems 3.5 and 3.8) and Bell-polynomial convolution identities (Theorems 3.4, 3.6, and amended Theorem 3.7 with counterexamples).
- [`BellEulerSeidel.lean`](Papers/arxiv_2607_13489/BellEulerSeidel.lean) — Section 3 (Part B): Euler–Seidel matrices, generating functions, exponent-typo counterexamples, and displayed entries for $K_n(x)$, $J_n(x)$, and $L_n(x)$.
- [`DegenerateMorganVoyce.lean`](Papers/arxiv_2607_13489/DegenerateMorganVoyce.lean) — Section 4 (lines 517–576): degenerate polynomials $K_{n,\lambda}(x)$, $J_{n,\lambda}(x)$, and $L_{n,\lambda}(x)$ (`degPolyK`, `degPolyJ`, `degPolyL`), exponential generating functions, $\lambda \to 0$ limits, and interrelations (Theorems 4.1–4.2).
- [`DegenerateEulerSeidel.lean`](Papers/arxiv_2607_13489/DegenerateEulerSeidel.lean) — Section 4 (lines 577–602): low-degree formulas, degenerate Euler–Seidel generating function and binomial transform for $L_{n,\lambda}(x)$, displayed matrix entries, and non-vacuity witnesses.

## Source Coverage

| Source item (`TK_Kim.tex`) | Lean declarations (`Papers.arxiv_2607_13489.*`) | Notes |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2) (lines 100–119) | `degExp_eq_egf`, `degLogOneAdd`, `subst_degExp_one_degLogOneAdd`, `subst_degLogOneAdd_degExp_sub_one`, `subst_degExp_one_negDegLogSub`, `degenerateLog`, `degenerateLog_degenerateExp`, `degenerateExp_degenerateLog`, `tendsto_degenerateLog_zero`, `hasSum_degenerateLog_one_add` | Reuses `PowerSeries.egf`, `PowerSeries.degExp`, `PowerSeries.negDegLogSub`, `Real.degenerateExp`; Eq. (2) $k=0$ bound logged in `## Formalization Notes` |
| Section 2, Eqs. (3)–(6) (lines 120–141) | `sum_degenerateDescFactorial_one_mul_degUnsignedStirlingFirst_neg`, `egf_degUnsignedStirlingFirst`, `egf_degenerateStirlingSecond`, `tendsto_degUnsignedStirlingFirst_zero`, `tendsto_neg_degenerateLog_pow_div_factorial_zero`, `tendsto_degenerateExp_sub_one_pow_div_factorial_zero`, `eval_degenerateBell_zero`, `egf_touchardBellPoly` | Reuses `Combinatorics.degUnsignedStirlingFirst`, `degenerateStirlingSecond`, `Combinatorics.touchardBellPoly` |
| Section 2, Eqs. (7)–(13) (lines 142–199) | `eulerSeidel`, `eulerSeidel_col_zero_eq_binomialTransform`, `eulerSeidel_inversion_iff`, `egf_eulerSeidel_col_zero`, `degEulerSeidel`, `degEulerSeidel_eq_sum`, `degEulerSeidel_inversion_iff`, `egf_degEulerSeidel_col_zero`, `morganVoyceLower`, `morganVoyceUpper`, `morganVoyceLower_eq_sum`, `morganVoyceUpper_eq_sum` | Standard/degenerate Euler–Seidel transforms and classic Morgan–Voyce polynomials |
| Section 3, Eqs. (14)–(20), Theorem 3.1 (lines 204–278) | `polyM`, `polyN`, `polyN_eq_polyM_sub`, `polyM_succ_eq_three_term`, `polyM_eq_sum` | Printed $N_{n-1}(x)$ typo in first relation logged in `## Formalization Notes` |
| Section 3, Corollaries 3.2–3.3 & $M_n, N_n$ Euler–Seidel matrices (lines 280–329) | `morganVoyceUpper_add`, `polyM_add_eq`, `polyN_eq_sum`, `eulerSeidel_polyM_col_zero`, `eulerSeidel_polyM_0_0`..`3_0`, `eulerSeidel_polyN_col_zero`, `eulerSeidel_polyN_0_0`..`3_0` | Matrix display typos for $N_n$ at $(1,1)$ and $(2,0)$ logged in `## Formalization Notes` |
| Section 3, Eqs. (22)–(25), Theorem 3.4, $K_n$ Euler–Seidel (lines 330–388) | `polyK`, `egf_polyK`, `mul_sum_stirlingSecond_polyK_eq`, `X_mul_sum_stirlingSecond_polyK_eq`, `eulerSeidel_polyK_col_zero`, `egf_eulerSeidel_polyK_col_zero`, `eulerSeidel_polyK_entries` | Generating exponent typo `(1-t^{2` logged in `## Formalization Notes` |
| Section 3, Theorem 3.5, Eqs. (28)–(30), Theorem 3.6, $J_n$ Euler–Seidel (lines 389–450) | `polyK_eq_factorial_mul_sum_polyJ`, `polyJ`, `polyJ_eq_sum`, `egf_polyJ`, `mul_sum_stirlingSecond_polyJ_eq`, `mul_sum_stirlingSecond_polyJ_zpow_eq`, `eulerSeidel_polyJ_col_zero`, `egf_eulerSeidel_polyJ_col_zero`, `eulerSeidel_polyJ_entries` | Generating exponent typo `(1-t^{2` logged in `## Formalization Notes` |
| Section 3, Eqs. (33)–(38), Theorems 3.7–3.8, $L_n$ Euler–Seidel (lines 451–515) | `polyL`, `polyL_eq_sum`, `egf_polyL`, `sum_choose_touchardBellPoly_eq_sum_stirlingSecond_polyL`, `polyJ_eq_sum_choose_polyL_stirlingFirst`, `eulerSeidel_polyL_col_zero`, `egf_eulerSeidel_polyL_col_zero`, `eulerSeidel_polyL_entries` | Missing minus sign in $\phi_{n-k}(-x)$ in Theorem 3.7 logged in `## Formalization Notes` |
| Section 4, Eqs. (39)–(49), Theorems 4.1–4.2, $L_{n,\lambda}$ degenerate Euler–Seidel (lines 517–602) | `degPolyK`, `degPolyJ`, `degPolyL`, `egf_degPolyK`, `egf_degPolyJ`, `egf_degPolyL`, `tendsto_degPolyK_zero`, `tendsto_degPolyJ_zero`, `tendsto_degPolyL_zero`, `degPolyK_eq_factorial_mul_sum_degPolyJ`, `degPolyJ_eq_sum_choose_degPolyL_degUnsignedStirlingFirst`, `egf_degEulerSeidel_degPolyL_col_zero`, `degEulerSeidel_degPolyL_col_zero`, `degEulerSeidel_degPolyL_entries` | All degenerate polynomial definitions, EGFs, interrelations, and displayed entries |

## Verification

Built and checked under Lean `v4.36.0` using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_13489'`
- `lake exe axioms --module 'Papers.arxiv_2607_13489'`
