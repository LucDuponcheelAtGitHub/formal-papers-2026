# From Sidelnikov-Welch bounds to projection constants (`arXiv:2609.29422`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Beata Deregowska and Barbara Lewandowska,
*From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`), proved entirely under
standard Lean axioms.

## Source & Attribution

- **Title**: *From Sidelnikov-Welch bounds to projection constants*
- **Author(s)**: Beata Deregowska, Barbara Lewandowska
- **Copyright**: Copyright © 2026 Beata Deregowska, Barbara Lewandowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29422 (`arXiv:2609.29422v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Formalization Scope

The paper establishes a recursive form of the weighted Sidelnikov–Welch inequality relating two
consecutive even power sums for real and complex unit vectors (together with its equality
characterization and lower-power identities), derives a Bukh–Cox-type Parseval frame estimate at
order `t = 2`, and applies it to determine exact maximal relative projection constants in
complementary dimensions: whenever $\mathbb{K}^m$ ($m \ge 2$, $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$)
admits a maximal equiangular tight frame of $M_{\mathbb{K}}$ vectors ($M_{\mathbb{R}} = m(m+1)/2$,
$M_{\mathbb{C}} = m^2$), every integer $k \ge 1$ satisfies

$$\lambda_{\mathbb{K}}(k M_{\mathbb{K}} - m, k M_{\mathbb{K}}) = \lambda_{\mathbb{K}}(m) - \frac{2m}{k M_{\mathbb{K}}} + 1,$$

attained by an equiangular tight frame when $k = 1$ and by a biangular tight frame when $k \ge 2$.

Every compiled theorem, lemma, and corollary in `main.tex` —
including the `[RCLike 𝕜]` variational characterization (Theorem 1.1), the Foucart–Skrzypek Welch
bound and ETF equality criterion (Theorem 1.2), the König–Tomczak-Jaegermann bounds and maximal
ETF evaluations (Theorems 1.3–1.4), the Fischer–Laplacian identities (Lemmas 2.1–2.2), the real
and complex recursive Sidelnikov–Welch inequalities and equality cases (Theorem 2.1 and Corollary
2.1), the Parseval-frame estimate (Lemma 3.1), Basso's sporadic evaluation $\lambda_{\mathbb{R}}(4, 6) = 5/3$
and nonexistence of a maximal real ETF in $\mathbb{R}^4$, and the main theorem with attainment and
explicit non-vacuity witnesses in $\mathbb{R}^2$ and $\mathbb{C}^2$ (Theorem 3.1) — is formalized
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Result Correspondence

| Paper Result (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2609_29422`) |
| --- | --- |
| Theorem 1.1 (`lammbda`) | `maxRelProjConstOf_isGreatest_parseval`, `maxRelProjConstOf_eq_sSup_parseval` |
| Theorem 1.2 (`SF`) | `maxRelProjConstOf_le_welchProjBound`, `hasETF_iff_maxRelProjConstOf_eq_welchProjBound` |
| Theorem 1.3 (`nMPC`) | `maxProjConstOf_real_le`, `maxProjConstOf_complex_le` |
| Theorem 1.4 (`jakis`) | `maxProjConstOf_real_eq_of_hasMaximalRealETF`, `maxProjConstOf_complex_eq_of_hasMaximalComplexETF` |
| Lemma 2.1 (`lemlaplacidentity`) | `laplacian_realNormSqPoly_mul`, `fischerNorm_sq_realNormSqPoly_mul` |
| Lemma 2.2 (`lempolynomials`) | `fischerNorm_sq_powerSumPoly`, `fischerInner_powerSumPoly_succ_mul`, `fischerInner_powerSumPoly_succ_mul_eq_sum`, `laplacian_powerSumPoly`, `fischerNorm_sq_realNormSqPoly_mul_powerSumPoly` |
| Theorem 2.1 (`ddineq`, real) | `recursive_sidelnikov_welch_real`, `recursive_sidelnikov_welch_real_eq_iff`, `recursive_sidelnikov_welch_real_eq_lower` |
| Theorem 2.1 (`ddineq`, complex) | `recursive_sidelnikov_welch_complex`, `recursive_sidelnikov_welch_complex_eq_iff`, `recursive_sidelnikov_welch_complex_eq_lower` |
| Corollary 2.1 | `weighted_sidelnikov_welch_real`, `weighted_sidelnikov_welch_complex` |
| Lemma 3.1 (`BukhCox`) | `bukh_cox_parseval_real`, `bukh_cox_parseval_complex` |
| Basso's $\lambda_{\mathbb{R}}(4,6) = 5/3$ & $m=4$ obstruction | `maxRelProjConst_real_four_six`, `not_hasMaximalRealETF_four` |
| Theorem 3.1 (real) | `main_theorem_real`, `main_theorem_real_attained_etf`, `main_theorem_real_attained_btf` |
| Theorem 3.1 (complex) | `main_theorem_complex`, `main_theorem_complex_attained_etf`, `main_theorem_complex_attained_btf` |
| Non-vacuity witnesses (`ℝ^2`, `ℂ^2`) | `hasMaximalRealETF_two`, `maxProjConstOf_real_two`, `maxRelProjConstOf_real_three_mul_sub_two`, `hasMaximalComplexETF_two`, `maxProjConstOf_complex_two`, `maxRelProjConstOf_complex_four_mul_sub_two` |

## Module Map

### Paper Modules (`Papers/arxiv_2609_29422/`)

- `Papers/arxiv_2609_29422.lean`: top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2609_29422/Defs.lean`: ETF/BTF predicates, Gerzon maximal ETF counts, Welch
  projection bound, Sidelnikov–Welch constants, and Fischer/Laplacian polynomial definitions.
- `Papers/arxiv_2609_29422/FischerLaplacian.lean`: Euler's homogeneous identity, Lemma 2.1,
  reproducing identities for powers of linear forms, and Lemma 2.2.
- `Papers/arxiv_2609_29422/SidelnikovWelch.lean`: Theorem 2.1 (real and complex recursive
  inequalities, equality characterizations, and lower-power identities) and Corollary 2.1.
- `Papers/arxiv_2609_29422/ParsevalEstimate.lean`: Lemma 3.1 (real and complex Bukh–Cox Parseval
  estimates), Parseval-level König–Tomczak-Jaegermann bounds, and the Parseval-level Welch bound
  and ETF characterization.
- `Papers/arxiv_2609_29422/ComplementaryFrame.lean`: orthonormal row completion, complementary
  Gram estimates, quadratic coefficient nonnegativity, and attaining complementary ETF (`k = 1`)
  and BTF (`k ≥ 2`) constructions.
- `Papers/arxiv_2609_29422/BassoFourSix.lean`: Neumann integrality obstruction in `ℝ^4` and
  Basso's exact formula $\lambda_{\mathbb{R}}(4, 6) = 5/3$ via rational PSD dual certificates.
- `Papers/arxiv_2609_29422/ProjectionBounds.lean`: Theorems 1.1, 1.2, 1.3, and 1.4 on canonical
  `NormedSpace.maxRelProjConstOf` and `NormedSpace.maxProjConstOf`.
- `Papers/arxiv_2609_29422/MainTheorem.lean`: Theorem 3.1 (real and complex formulas and ETF/BTF
  attainment) together with concrete non-vacuity witnesses in `ℝ^2` and `ℂ^2`.

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/Normed/ComplexMaximalProjection.lean`: `[RCLike 𝕜]` maximal relative and
  absolute projection constants `NormedSpace.maxRelProjConstOf` and `NormedSpace.maxProjConstOf`,
  cross-universe isometric invariance, and the monotone approximation limit
  `⨆ n ≥ r, λ_𝕜(r, n) = λ_𝕜(r)`.
- `PaperLib/Analysis/Normed/FoucartSkrzypek.lean`: `[RCLike 𝕜]` Foucart–Skrzypek variational
  characterization of `NormedSpace.maxRelProjConstOf 𝕜 m N` in terms of
  `Matrix.parsevalGramAbsSum U t`.

## Formalization Notes

- **Title**: *From Sidelnikov-Welch bounds to projection constants*
- **Authors**: Beata Deregowska, Barbara Lewandowska
- **Source**: `arXiv:2609.29422` (`main.tex`)
