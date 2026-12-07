# Palindromicity of Multivariate Eulerian Polynomials (`arXiv:2601.15527v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alejandro González Nevado, *Palindromicity of multivariate Eulerian polynomials* (`arXiv:2601.15527v1`).

## Formalization Notes

- **Title**: *Palindromicity of multivariate Eulerian polynomials*
- **Author**: Alejandro González Nevado
- **Source**: `main.tex` (`arXiv:2601.15527v1`)

None.

## Source & Attribution

- **Title**: *Palindromicity of multivariate Eulerian polynomials*
- **Author(s)**: Alejandro González Nevado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.15527 (`arXiv:2601.15527v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, convention, reminder, warning, proposition, theorem, corollary, remark, and example in the compiled source (`main.tex`, `arXiv:2601.15527v1`) is formalized inside `namespace Papers.arxiv_2601_15527` on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`, exported through `Papers/arxiv_2601_15527.lean`, with zero `sorry`s.

## Module Overview

- `Papers/arxiv_2601_15527.lean` — top-level export module.
- `Papers/arxiv_2601_15527/Defs.lean` — univariate and multivariate Eulerian polynomials, descent-top/ascent-top sets, univariate reciprocal and palindromicity (Section 1–2), multivariate reciprocals and monomialmaximality (Section 3), mirror maps and mirrorpalindromicity (Section 4), exact/subset descent-top sets and operators $\alpha$, $\hat{!}$, $\tau_s$ (Section 5), excedance-top sets (Section 8), and completeness/degree-completeness (Section 9).
- `Papers/arxiv_2601_15527/MultivariateReciprocal.lean` — strict variable appearance, minimum-degree cofactor uniqueness, ghost-variable invariance, monomialmaximality of Eulerian polynomials and their reciprocals (Section 3), completeness of Eulerian polynomials, and the 3-variable non-mirrorpalindromic counterexample (Section 9).
- `Papers/arxiv_2601_15527/DescentCounting.lean` — one-line cuts and permutation-set liftings (Section 4), subset and exact descent-top counting formulas $|X(\mathfrak{S}_m)| = \alpha(X)\hat{!}$ and $|R(n-1, X)| = \sum_{J \subseteq X} (-1)^{|X \setminus J|} \alpha(J)\hat{!}$ with level-invariance (Section 5), and Riordan's bijection between excedance-top sets and descent-top sets (Section 8).
- `Papers/arxiv_2601_15527/MirrorPalindromicity.lean` — explicit 4-step bijection $R(n, [2, n+1] \setminus K) \xrightarrow{\sim} R(n, \tau_n(K))$ via lifting to $\mathfrak{S}_{n+2}^{n+2 \to n+2}$, cut-through-$1$ cyclic rotation into $\mathfrak{S}_{n+2}^{n+2 \to 1}$ (with strict-subset witness), value reversal by $\tau$, and unlifting, yielding multivariate Eulerian mirrorpalindromicity (Section 6).
- `Papers/arxiv_2601_15527/CombinatorialSums.lean` — full 12-way combinatorial sums chain and equivalent dual identity (Corollary 7.1), sequential combinatorial sums (Corollary 7.2), reordering sums (Corollary 7.3), twin corollaries and composed bijection for exact excedance-top sets (Remark 8.2), and joint non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_15527.*`) |
| --- | --- |
| Def. 1.1 (`main.tex:151-153`) | `univariateEulerianPoly`, `univariateEulerianPoly_eq_hirzebruchEulerianPoly` |
| Def. 1.2 (`main.tex:157-160`) | `Equiv.Perm.descentTopSet`, `Equiv.Perm.ascentTopSet`, `zero_notMem_descentTopSet`, `zero_notMem_ascentTopSet` |
| Def. 1.3 (`main.tex:164-169`) | `eulerianAscentDescentPoly`, `multivariateEulerianPoly`, `activeEulerianPoly` |
| Def. 2.1–2.2, Thm. 2.3 (`main.tex:175-193`) | `Polynomial.reverse`, `Polynomial.IsSelfReciprocal`, `reverse_univariateEulerianPoly`, `isSelfReciprocal_univariateEulerianPoly` |
| Def. 3.1, Conv. 3.2 (`main.tex:201-210`) | `cofactorExponent`, `cofactorMonomial`, `mvReciprocal`, `IsStrictlyInAllVars`, `isStrictlyInAllVars_iff_not_exists_ssubset_range`, `eval_mvReciprocal_inv`, `cofactorExponent_unique_minDegree` |
| Def. 3.3 (`main.tex:214-216`) | `IsMonomialMaximal` |
| Prop. 3.4 (`main.tex:220-226`) | `isMonomialMaximal_activeEulerianPoly`, `isMonomialMaximal_multivariateEulerianPoly` |
| Prop. 3.5 (`main.tex:230-235`) | `isMultilinear_mvReciprocal`, `isMonomialMaximal_mvReciprocal`, `eval_zero_mvReciprocal_ne_zero`, `isMonomialMaximal_mvReciprocal_and_eval_zero_ne_zero` |
| Rem. 3.6, Warn. 3.7 (`main.tex:239-247`) | `cofactorMonomial_rename_of_injective`, `mvReciprocal_rename_of_injective`, `cofactorMonomial_multivariateEulerianPoly`, `mvReciprocal_multivariateEulerianPoly` |
| Not. 4.1, Def. 4.2 (`main.tex:255-263`) | `mirrorTuple`, `conditionedPerms`, `IsMirrorPalindromic` |
| Def. 4.3, Rem. 4.4 (`main.tex:267-275`) | `cutPrefix`, `cutSuffix`, `toWord_eq_cutPrefix_append_cutSuffix`, `liftPermConcat`, `liftPermSet`, `liftPermConcat_castAdd_lt_natAdd`, `liftFixLast` |
| Def. 5.1, Rem. 5.2, Not. 5.3–5.4 (`main.tex:281-302`) | `exactDescentSet`, `subsetDescentSet`, `alphaOp`, `hatFactorial` |
| Prop. 5.5 (`main.tex:304-306`) | `card_subsetDescentSet` |
| Cor. 5.6 (`main.tex:310-316`) | `card_exactDescentSet_eq_sum`, `card_exactDescentSet_pred`, `card_exactDescentSet_eq_of_subset` |
| Not. 6.1, Thm. 6.2 (`main.tex:322-335`) | `step1LiftEquiv`, `cutThroughOneEquiv`, `conditionedPerms_exactDescentSet_ne`, `step2CutEquiv`, `step3TauEquiv`, `exactDescentMirrorEquiv`, `isMirrorPalindromic_activeEulerianPoly`, `isMirrorPalindromic_activeEulerianPoly_real`, `mvReciprocal_multivariateEulerianPoly_eq_rename` |
| Cor. 7.1 (`main.tex:342-350`) | `card_exactDescentSet_sdiff_eq_all_sums`, `sum_sdiff_tauSet_alpha_eq_sum_subset_alpha` |
| Cor. 7.2 (`main.tex:354-362`) | `card_exactDescentSet_succ_sdiff_withMaxElem`, `card_exactDescentSet_succ_sdiff_eq_sequential_sums`, `hatFactorial_alphaOp_tauSet_succ` |
| Cor. 7.3 (`main.tex:366-374`) | `sum_sdiff_alpha_withMaxElem_eq` |
| Rem. 8.1–8.2 (`main.tex:382-390`) | `excedanceTopSet`, `exactExcedanceSet`, `riordanEquiv`, `exactExcedanceEquivExactDescent`, `multivariateEulerianPoly_eq_sum_excedanceTopSet`, `exactExcedanceMirrorEquiv`, `card_exactExcedanceSet_sdiff_eq_all_sums`, `card_exactExcedanceSet_succ_sdiff_withMaxElem`, `card_exactExcedanceSet_succ_sdiff_eq_sequential_sums` |
| Def. 9.1 (`main.tex:398-400`) | `IsCompleteMultiaffine`, `IsDegreeCompleteMultiaffine` |
| Prop. 9.2 (`main.tex:404-410`) | `exists_perm_activeDescentTopSet_eq`, `isCompleteMultiaffine_activeEulerianPoly`, `isDegreeCompleteMultiaffine_activeEulerianPoly` |
| Ex. 9.3 (`main.tex:414-416`) | `counterexamplePoly`, `mvReciprocal_counterexamplePoly`, `mvReciprocal_counterexamplePoly_ne_rename_perm`, `not_isMirrorPalindromic_counterexamplePoly` |
