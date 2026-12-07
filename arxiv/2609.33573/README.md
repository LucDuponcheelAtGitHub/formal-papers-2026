# $k$-Fibonacci and $k$-Lucas Numbers with the Hölder Inequality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Herbert Batte and Prosper Kaggwa, *"$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality"* (`arXiv:2609.33573v1` / `arXiv:2609.33573v1`).

## Source & Attribution

- **Title**: *$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality*
- **Author(s)**: Herbert Batte, Prosper Kaggwa
- **Copyright**: Copyright © 2026 Herbert Batte, Prosper Kaggwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33573 (`arXiv:2609.33573v1` / `arXiv:2609.33573v1`, submitted 2026-09-27); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, and corollaries in the preprint — including the four cited general power-sum theorems of Dujella, Jakšetić, and Pečarić recalled in Section 2.2 and the classical specializations at $k = 1$ (Fibonacci and Lucas numbers) and $k = 2$ (Pell and Pell–Lucas numbers) — are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven assumptions. All paper-specific declarations live in `namespace Papers.arxiv_2609_33573`.

## Module Structure

- `Papers/arxiv_2609_33573/Identities.lean` (**Sections 1.1, 1.2, 2.1, 3.1, and 4.2**):
  - Recursive definitions `kFib` ($F_{k,n}$) and `kLucas` ($L_{k,n}$), bridges to `Nat.fib`, `Nat.lucas`, `Nat.pell`, `Nat.pellLucas`, `LucasSequence.lucasU`, `LucasSequence.lucasV`, `Polynomial.fibonacciPoly`, and `Polynomial.lucasPoly`, and characteristic roots `sigmaOne` and `sigmaTwo` with Binet representations (`kFib_real_eq_binet`, `kLucas_real_eq_binet`).
  - Preliminary identities and monotonicity (Lemmas 2.1–2.4): two-step difference identities (`kLucas_succ_sub_pred_int`, `kFib_succ_sub_pred_int`), index-doubling formulas for $L_{k,m}^2$ (`kLucas_sq_eq_int`) and $L_{k,i} L_{k,i+1}$ (`kLucas_mul_succ_eq_int`), and strict monotonicity on $\{i \ge 1\}$ (`strictMonoOn_kLucas`, `strictMonoOn_kLucas_mul_succ`).
  - Quadratic and cross-family identities (Theorem 1.1): closed forms `kLucasSqSum` ($D_k(n)$) and `kLucasAdjSum` ($P_k(n)$), $\sum_{i=1}^n L_{k,i}^2 = D_k(n)$ (`sum_kLucas_sq_eq`), $\sum_{i=1}^n F_{k,i}^2 = F_{k,n} F_{k,n+1} / k$ (`sum_kFib_sq_eq`), $\sum_{i=1}^n L_{k,i} L_{k,i+1} = P_k(n)$ (`sum_kLucas_mul_succ_eq`), $F_{k,i} L_{k,i} = F_{k,2i}$ (`kFib_mul_kLucas_eq`), and their $k = 1$ reductions.
  - Further linear sum identities (Theorem 4.1, Equations (4.1)–(4.6)): `sum_kFib_eq`, `sum_kLucas_eq`, `sum_kFib_odd_eq`, `sum_kFib_even_eq`, `sum_kLucas_odd_eq`, `sum_kLucas_even_eq`, and their $k = 1$ specializations.
- `Papers/arxiv_2609_33573/PowerSumInequalities.lean` (**Sections 1.1, 2.2, and 3.3**):
  - Power-sum functional `powerSum` ($S_n^{[\alpha]}(x) = \sum_{i=1}^n x_i^\alpha$) and endpoint extrema lemmas (`inf'_Icc_rpow_eq_min`, `sup'_Icc_rpow_eq_max`, `min_rpow_lt_max_rpow_of_strictMonoOn`).
  - Complete proofs under standard Lean axioms of Theorems 2.1–2.4: Hölder/Jensen/power-mean chains for $p > 1$ (`djp_holder_sandwich_of_le`, `djp_holder_sandwich_of_lt`), reverse-Hölder chains for $0 < p < 1$ (`djp_reverse_holder_sandwich_of_le`, `djp_reverse_holder_sandwich_of_lt`, `djp_reverse_holder_zero_exp`), converse-Hölder linear and $\lambda$-factor refinements for $p > 1$ and $0 < p < 1$ (`djp_converse_holder_of_one_lt`, `djp_converse_holder_of_lt_one`), and the five-part Cauchy-conversion inequalities (`djp_cauchy_conversion`: Cauchy–Schwarz ratio, Pólya–Szegő, Shisha–Mond, Ozeki on power curves, and Díaz–Metcalf).
- `Papers/arxiv_2609_33573/MainTheorems.lean` (**Sections 1.2, 3.2–3.4, 4.1, 4.2, and 5**):
  - Theorem 1.2 ($k$-Lucas Hölder sandwich): `kLucas_holder_sandwich_one_lt_ge_two`, `kLucas_holder_sandwich_one_lt_lt_two`, `kLucas_holder_sandwich_lt_one_ge_two`, `kLucas_holder_sandwich_lt_one_lt_two`, and the $\alpha = 0$ endpoint chain `kLucas_holder_sandwich_lt_one_zero`.
  - Theorem 1.3 (Converse-Hölder refinement): `kLucas_converse_holder_one_lt` ($p > 1$) and `kLucas_converse_holder_lt_one` ($0 < p < 1$).
  - Theorem 1.4 (Cauchy-conversion refinement): `kLucas_cauchy_conversion`.
  - Theorem 1.5 (Cross-family Cauchy–Schwarz inequality and equality characterization): `kFib_kLucas_cross_cauchy_schwarz`, `kFib_kLucas_cross_cauchy_schwarz_lt_of_two_le`, and `kFib_kLucas_cross_cauchy_schwarz_eq_iff`.
  - Corollary 4.2 (Explicit odd-index closed form): `kFib_odd_sub_one_div_sq_le` and `kFib_odd_sub_one_div_sq_eq_iff`.
  - Section 5 specializations and Corollary 5.1: ordinary Lucas chains (`lucas_holder_sandwich_one_lt_ge_two`, `lucas_converse_holder_one_lt`, `lucas_cauchy_conversion`), the Fibonacci–Lucas cross bound $(F_{2n+1} - 1)^2 \le F_n F_{n+1} (L_n L_{n+1} - 2)$ with equality iff $n = 1$ (`fib_lucas_cross_ineq_int`, `fib_lucas_cross_eq_iff_int`, `fib_lucas_cross_ineq_real`, `fib_lucas_cross_ratio_two`), and Pell/Pell–Lucas specializations at $k = 2$ (`pell_pellLucas_cross_ineq`, `pell_pellLucas_cross_eq_iff`).
- `Papers/arxiv_2609_33573.lean`: top-level umbrella module re-exporting all three modules.
