# Two Hornich–Hlawka-Type and Gram Matrix-Based Inequalities

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Nizar El Idrissi and Hicham Zoubeir,
*Two Hornich-Hlawka-type and Gram matrix-based inequalities* (`arXiv:2601.18768v4`, submitted
`2026-10-24`, updated `2026-10-27`, `arXiv math.CA`).

## Scope

This formalization covers all definitions, theorems, propositions, corollaries, remarks, and
sharpness witnesses in Sections 1–3 of the compiled preprint
`article.tex` (`arXiv:2601.18768v4`, stopping strictly at
`\end{document}`), formalized faithfully with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2601_18768`.

Formalization scope summary:
* In Section 2, Theorem 2.1 (: `strong_hornich_hlawka`,
  `hornichHlawkaXi_nonneg`, `hornichHlawkaXi_pos_of_det_gram_ne_zero`,
  `hornichHlawkaXi_pos_of_linearIndependent`, `strong_hornich_hlawka_lt_of_det_gram_ne_zero`,
  `strong_hornich_hlawka_lt_of_linearIndependent`) and Remark 2.2
  (`strong_hornich_hlawka_complex`, `strong_hornich_hlawka_normedField`,
  `hornich_hlawka_iff_cyclic_strong_sum`, `hornich_hlawka_of_strong`, `hornich_hlawka`) are proved
  unconditionally in `StrongHornichHlawka.lean`.
* For Proposition 2.3, the full equality characterization in
  terms of linear dependence and the four regimes `HornichHlawkaEqCaseA`–`HornichHlawkaEqCaseD`
  (`strong_hornich_hlawka_eq_imp`, `strong_hornich_hlawka_eq_iff`,
  `strong_hornich_hlawka_eq_iff_cases`), Gram matrix singularity
  (`hornichHlawkaEqCases_det_gram_eq_zero`), subspace flatness `finrank ≤ 2`
  (`hornichHlawkaEqCases_finrank_span_le_two`, `strong_hornich_hlawka_eq_det_gram_and_flat`), and
  explicit non-degenerate witnesses (`strong_hornich_hlawka_witness_caseA`–`caseD`,
  `strong_hornich_hlawka_strict_collinear_unit`, `strong_hornich_hlawka_witness_strict_three_dim`)
  are formalized in `StrongHornichHlawkaEquality.lean`.
* In Section 3, Theorem 3.1 (`gram_quadratic_form_eq`, `gram_quadratic_inequality`), Corollary 3.2
  (`gram_inner_sq_sum_ge_three_mul`, `gram_inner_sq_sum_ge_neg_six_mul`,
  `gram_inner_sq_sum_div_ge_three_of_pos`, `gram_inner_sq_sum_ge_six_mul_abs_of_neg`), their
  sharpness (`gram_inner_sq_sum_pos_sharp`, `gram_inner_sq_sum_neg_sharp`,
  `gram_inner_sq_sum_neg_sharp_witness_euclidean3`), and Remark 3.3 (`gram_det_reverse_inequality`,
  `gram_sandwich`, `cauchy_schwarz_of_gram_corollary`) are formalized in full generality in
  `GramMatrixInequality.lean`.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_2601_18768.*`) |
| :--- | :--- | :--- |
| `Papers.arxiv_2601_18768.StrongHornichHlawka` | Section 2 (Thm 2.1, Rem 2.2) | `hornichHlawkaSignExpr`, `hornichHlawkaXi`, `hornichHlawkaXi_nonneg`, `hornichHlawkaXi_pos_of_det_gram_ne_zero`, `hornichHlawkaXi_pos_of_linearIndependent`, `strong_hornich_hlawka`, `strong_hornich_hlawka_lt_of_det_gram_ne_zero`, `strong_hornich_hlawka_lt_of_linearIndependent`, `strong_hornich_hlawka_normedField`, `strong_hornich_hlawka_complex`, `hornich_hlawka_iff_cyclic_strong_sum`, `hornich_hlawka_of_strong`, `hornich_hlawka` |
| `Papers.arxiv_2601_18768.StrongHornichHlawkaEquality` | Section 2 (Prop 2.3) | `HornichHlawkaEqCaseA`, `HornichHlawkaEqCaseB`, `HornichHlawkaEqCaseC`, `HornichHlawkaEqCaseD`, `HornichHlawkaEqCases`, `hornichHlawkaEqCases_not_linearIndependent`, `hornichHlawkaEqCases_det_gram_eq_zero`, `hornichHlawkaEqCases_finrank_span_le_two`, `strong_hornich_hlawka_eq_imp`, `strong_hornich_hlawka_eq_iff`, `strong_hornich_hlawka_eq_iff_cases`, `strong_hornich_hlawka_eq_det_gram_and_flat`, `strong_hornich_hlawka_witness_caseA`, `strong_hornich_hlawka_witness_caseB`, `strong_hornich_hlawka_witness_caseC`, `strong_hornich_hlawka_witness_caseD`, `strong_hornich_hlawka_strict_collinear_unit`, `strong_hornich_hlawka_witness_strict_three_dim` |
| `Papers.arxiv_2601_18768.GramMatrixInequality` | Section 3 (Thm 3.1, Cor 3.2, Rem 3.3) | `gram_quadratic_form_eq`, `gram_quadratic_inequality`, `gram_inner_sq_sum_ge_three_mul`, `gram_inner_sq_sum_ge_neg_six_mul`, `gram_inner_sq_sum_div_ge_three_of_pos`, `gram_inner_sq_sum_ge_six_mul_abs_of_neg`, `gram_inner_sq_sum_pos_sharp_eq`, `gram_inner_sq_sum_pos_sharp`, `gram_inner_sq_sum_neg_sharp_witness_euclidean3`, `gram_inner_sq_sum_neg_sharp_orthonormal`, `gram_inner_sq_sum_neg_sharp`, `det_gram_three_eq`, `gram_det_reverse_inequality`, `gram_sandwich`, `cauchy_schwarz_of_gram_corollary`, `gram_strict_witness_euclidean3` |
| `Papers.arxiv_2601_18768` | Umbrella | Re-exports all three modules above |

## Main Results

1. **Strong Hornich–Hlawka Inequality (`strong_hornich_hlawka`, `strong_hornich_hlawka_normedField`,
   `hornich_hlawka`)**: For all vectors $x, y, z$ in a real inner product space $H$,
   $$\|x + z\| \|y + z\| \le \|x\| \|y\| + \|z\| \|x + y + z\|.$$
   Strict inequality holds whenever $\det G \ne 0$ (equivalently when $x, y, z$ are linearly
   independent, `strong_hornich_hlawka_lt_of_linearIndependent`). The inequality extends to
   complex inner product spaces (`strong_hornich_hlawka_complex`), admits a direct
   norm-multiplicativity proof on normed fields (`strong_hornich_hlawka_normedField`), and implies
   the classical Hornich–Hlawka inequality (`hornich_hlawka_iff_cyclic_strong_sum`,
   `hornich_hlawka_of_strong`, `hornich_hlawka`)
   $$\|x + y\| + \|x + z\| + \|y + z\| \le \|x\| + \|y\| + \|z\| + \|x + y + z\|.$$
2. **Equality Characterization & Flatness (`strong_hornich_hlawka_eq_iff`,
   `strong_hornich_hlawka_eq_det_gram_and_flat`)**: Equality holds if and only if $x, y, z$ are
   linearly dependent and one of the four conditions `HornichHlawkaEqCaseA`–`HornichHlawkaEqCaseD`
   holds:
   - `(a)` $x, y$ are linearly independent, $z = \lambda x + \mu y$ with
     $\|x\|^2\lambda(\lambda+1) = \|y\|^2\mu(\mu+1)$ and
     $(\lambda+\mu+2\lambda\mu)\|x\|^2\|y\|^2 + (\lambda(\lambda+1)\|x\|^2 + \mu(\mu+1)\|y\|^2)\langle x, y \rangle \ge 0$;
   - `(b)` $y, z$ are linearly independent, $x = \lambda y + \mu z$ with
     $\lambda(\lambda+1)\|y\|^2 + \mu(\mu+1)\|z\|^2 + 2\lambda(\mu+1)\langle y, z \rangle = 0$
     and $\mu \ge \lambda$;
   - `(c)` $x, z$ are linearly independent, $y = \lambda x + \mu z$ with
     $\lambda(\lambda+1)\|x\|^2 + \mu(\mu+1)\|z\|^2 + 2\lambda(\mu+1)\langle x, z \rangle = 0$
     and $\mu \ge \lambda$;
   - `(d)` no two of $x, y, z$ are linearly independent and $\langle x, y \rangle \langle z, x + y + z \rangle \ge 0$.
   Whenever equality holds, the Gram matrix of $(x, y, z)$ has determinant zero and
   $\mathrm{span}\{x, y, z\}$ has dimension at most $2$.
3. **Gram Matrix Quadratic Inequality (`gram_quadratic_inequality`)**: For all $x, y, z \in H$
   and $\alpha, \beta, \gamma \in \mathbb{R}$,
   $$\alpha^2 \|x\|^2 \langle y, z \rangle^2 + \beta^2 \|y\|^2 \langle x, z \rangle^2 + \gamma^2 \|z\|^2 \langle x, y \rangle^2 + 2(\alpha\beta + \alpha\gamma + \beta\gamma)\langle x, y \rangle \langle x, z \rangle \langle y, z \rangle \ge 0.$$
4. **Sharp Cubic Inner-Product Bounds & Cauchy–Schwarz (`gram_inner_sq_sum_ge_three_mul`,
   `gram_inner_sq_sum_ge_neg_six_mul`, `gram_inner_sq_sum_div_ge_three_of_pos`,
   `gram_inner_sq_sum_ge_six_mul_abs_of_neg`, `cauchy_schwarz_of_gram_corollary`)**: Letting
   $S = \|x\|^2 \langle y, z \rangle^2 + \|y\|^2 \langle x, z \rangle^2 + \|z\|^2 \langle x, y \rangle^2$
   and $D = \langle x, y \rangle \langle x, z \rangle \langle y, z \rangle$, we have $S \ge 3D$
   (and $S / D \ge 3$ when $D > 0$, sharp for $x = y = z \ne 0$), $S \ge -6D$ (and
   $S \ge 6|D|$ when $D < 0$, sharp in dimension $\ge 2$ for
   $(1, 0, 0), (\frac{1}{2}, \frac{\sqrt{3}}{2}, 0), (\frac{1}{2}, -\frac{\sqrt{3}}{2}, 0)$),
   $S \le \|x\|^2 \|y\|^2 \|z\|^2 + 2D$ via $\det \mathrm{Gram}(x, y, z) \ge 0$, and the
   Cauchy–Schwarz inequality $|\langle x, y \rangle| \le \|x\| \|y\|$ by specializing $z = y$.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Two Hornich-Hlawka-type and Gram matrix-based inequalities*
- **Author(s)**: Nizar El Idrissi, Hicham Zoubeir
- **Copyright**: Copyright © 2026 Nizar El Idrissi, Hicham Zoubeir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18768 (`arXiv:2601.18768v4`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
