# Abelian-normal decimal expansions (`arXiv:2603.04396v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Abelian-normal decimal expansions*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04396 (`arXiv:2603.04396v2`); arXiv math.CO (2026) (`PureAbelianV446.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes John M. Campbell's paper *Abelian-normal decimal expansions* (`arXiv:2603.04396v2`, compiled TeX `PureAbelianV446.tex`) in Lean 4 strictly inside `namespace Papers.arxiv_2603_04396`. In `v2`, the paper defines abelian normality directly via normalization by permutation equivalence class size `|[E]_~|` (Section 1, Definition 2) and constructs the explicit base-`10` constant `Ξ₁₀ = 0.ϕ(c₁)ϕ(c₂)ϕ(c₃)⋯` from the base-`100` Champernowne sequence `C₁₀₀`, proving that `Ξ₁₀` is abelian-normal in base `10` yet not normal in base `10` (Section 2, Theorem 1).

All proofs verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or external megatheorems.

## Canonical Shared Foundations

This formalization builds directly on canonical types and theorems across `Mathlib` and `PaperLib`:

- **Borel normality, radix expansions, & Champernowne sequences**: `Real.IsNormalInBase`, `Real.digitCount`, `Real.wordCount`, `Real.IsProperDigits`, `Real.ofDigits`, `Real.digits` (`PaperLib.NumberTheory.NormalNumber.Basic`), `Nat.champernowneSeq`, `Nat.IsNormalWordSeq`, `Nat.subwordCount`, `Nat.isNormalWordSeq_champernowneSeq` (`PaperLib.NumberTheory.NormalNumbers.Champernowne`), `List.infPrefix`, `List.infSlice` (`PaperLib.Combinatorics.Words.Bifix`), and `List.abelianVector` (`PaperLib.Combinatorics.Words.Standardization`).
- **Multivariate polynomials**: `MvPolynomial` (`Mathlib.Algebra.MvPolynomial.Basic`, `Mathlib.Algebra.MvPolynomial.CommRing`).

## Module Map

| Module | Summary | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2603_04396`](Papers/arxiv_2603_04396/) | Root umbrella re-exporting all eight paper modules | — |
| [`PillaiBridge`](Papers/arxiv_2603_04396/PillaiBridge.lean) | Self-contained Pillai word-frequency normality bridge over `Real.digits` | `isNormalInBase_of_isNormalWordSeq`, `isNormalWordSeq_digits_fract_of_isNormalInBase`, `isNormalInBase_iff_isNormalWordSeq`, `isNormalInBase_ofDigits_of_isNormalWordSeq` |
| [`AbelianNormality`](Papers/arxiv_2603_04396/AbelianNormality.lean) | Permutation classes, multinomial sizes, block counts `A_{E,B}` / `B_{E,B}`, `C₁₀` example, Definition 2 & normal→abelian-normal | `permFinset`, `pureWeight`, `prod_factorial_count_mul_pureWeight`, `wordOccCount`, `abelianWordCount`, `digitBlockCount`, `abelianBlockCount`, `c10Digits`, `c10Const`, `digitBlockCount_and_abelianBlockCount_c10Const`, `IsAbelianNormal`, `IsAbelianNormalInBase`, `isAbelianNormalInBase_of_isNormalInBase`, `isAbelianNormalInBase_c10Const` |
| [`Xi10Defs`](Papers/arxiv_2603_04396/Xi10Defs.lean) | Base-`100` Champernowne `C₁₀₀`, substitution `ϕ`, joint/marginal counts, `Ξ₁₀`, generating polynomials | `c100Digits`, `c100Const`, `isNormalInBase_c100Const`, `phiPair`, `phi1`, `phi2`, `card_filter_phiPair_eq`, `card_filter_phi1_eq_ten`, `card_filter_phi2_eq_ten`, `xi10Digits`, `xi10Const`, `polyS`, `polyP1`, `polyP2`, `polyQ`, `wordMonomial` |
| [`Xi10Polynomials`](Papers/arxiv_2603_04396/Xi10Polynomials.lean) | Polynomial identities `P₁ = P₂ = S`, `Q = S²`, monomial coefficient extraction & multinomial formula | `polyP1_eq_polyS`, `polyP2_eq_polyS`, `polyQ_eq_polyS_sq`, `wordMonomial_eq_monomial`, `coeff_sum_wordMonomial_eq_abelianWordCount`, `coeff_polyS_pow_eq_pureWeight`, `coeff_polyS_pow_eq_multinomial` |
| [`Xi10Averaging`](Papers/arxiv_2603_04396/Xi10Averaging.lean) | Properness & greedy digits of `Ξ₁₀`, `24`-digit prefix, normal window averaging, even/odd density split | `isProperDigits_xi10Digits`, `xi10Const_pos`, `xi10Const_lt_one`, `digits_fract_xi10Const`, `infPrefix_xi10Digits_twentyFour`, `tendsto_sum_div_of_isNormalWordSeq`, `tendsto_c100Digits_window_avg`, `sum_range_split_even_odd`, `tendsto_sum_range_sub_of_evenOdd` |
| [`Xi10AbelianNormal`](Papers/arxiv_2603_04396/Xi10AbelianNormal.lean) | Four parity monomial limits, full-horizon convergence to `S^m`, abelian normality of `Ξ₁₀` | `avg_windowPoly_even_even`, `avg_windowPoly_even_odd`, `avg_windowPoly_odd_even`, `avg_windowPoly_odd_odd`, `tendsto_coeff_avg_wordMonomial_xi10Digits`, `isAbelianNormal_xi10Digits`, `isAbelianNormalInBase_xi10Const` |
| [`Xi10NonNormal`](Papers/arxiv_2603_04396/Xi10NonNormal.lean) | Aligned (`2/100`) and crossing (`1/100`) `01`-frequencies, `3/200` limit, non-normality of `Ξ₁₀` | `aligned01_iff`, `tendsto_aligned01_freq`, `crossing01_iff`, `tendsto_crossing01_freq`, `tendsto_digitBlockCount_zero_one_xi10Const`, `not_isNormalInBase_xi10Const` |
| [`MainTheorem`](Papers/arxiv_2603_04396/MainTheorem.lean) | Main Theorem 1, existence witnesses in `(0, 1)` and `[1, ∞)`, joint sanity checks | `xi10Const_abelianNormal_not_normal`, `exists_abelianNormalInBase_not_isNormalInBase`, `one_add_xi10Const_abelianNormal_not_normal`, `exists_abelianNormalInBase_not_isNormalInBase_ge_one`, `c10Const_abelianNormal_and_normal`, `xi10Const_witness_summary` |

## Source-to-Lean Correspondence (`PureAbelianV446.tex`)

| Paper Item | Location (`PureAbelianV446.tex`) | Lean Declaration(s) |
| :--- | :--- | :--- |
| Normal in base `B` (Eq. (1)) | Sec. 1, L74–78 | `Real.IsNormalInBase`, `isNormalInBase_iff_tendsto_digitBlockCount` |
| Definition 1 | Sec. 1, L98–101 | `permFinset`, `abelianBlockCount`, `abelianBlockCount_eq_sum_permFinset` |
| Example 1 and Eq. (2) | Sec. 1, L103–114 | `c10Digits`, `c10Const`, `champernowneDisplay50`, `digitBlockCount_and_abelianBlockCount_c10Const` |
| Definition 2 (Eq. (3)) | Sec. 1, L116–123 | `IsAbelianNormal`, `IsAbelianNormalInBase` |
| Normal implies abelian-normal | Sec. 1, L125–130 | `isAbelianNormal_of_isNormalWordSeq`, `isAbelianNormalInBase_of_isNormalInBase`, `isAbelianNormalInBase_c10Const` |
| Base-`100` Champernowne `C₁₀₀` (Eq. (4)) | Sec. 2, L138–152 | `c100Digits`, `c100Const`, `isNormalInBase_c100Const` |
| Substitution `ϕ` (Eq. (5)) | Sec. 2, L154–170 | `phiPair`, `phi1`, `phi2`, `card_filter_phiPair_eq`, `card_filter_phi1_eq_ten`, `card_filter_phi2_eq_ten` |
| Constant `Ξ₁₀` (Eq. (6)) | Sec. 2, L171–181 | `xi10Digits`, `xi10Const`, `infPrefix_xi10Digits_twentyFour` |
| Polynomial identities `P₁ = P₂ = S` (Eq. (9)), `Q = S²` | Sec. 2, L217–245 | `polyS`, `polyP1`, `polyP2`, `polyQ`, `polyP1_eq_polyS`, `polyP2_eq_polyS`, `polyQ_eq_polyS_sq` |
| Normal averaging (Eq. (10)) | Sec. 2, L247–259 | `tendsto_sum_div_of_isNormalWordSeq`, `tendsto_c100Digits_window_avg` |
| Parity limits & all starts (Eqs. (13)–(18)) | Sec. 2, L268–327 | `avg_windowPoly_*`, `tendsto_coeff_avg_wordMonomial_xi10Digits` |
| Coefficient & multinomial size (Eqs. (19)–(20)) | Sec. 2, L329–351 | `coeff_polyS_pow_eq_pureWeight`, `coeff_polyS_pow_eq_multinomial`, `isAbelianNormalInBase_xi10Const` |
| `01` frequency `3 / 200` & non-normality (Eqs. (21)–(22)) | Sec. 2, L353–388 | `tendsto_aligned01_freq`, `tendsto_crossing01_freq`, `tendsto_digitBlockCount_zero_one_xi10Const`, `not_isNormalInBase_xi10Const` |
| **Theorem 1** | Sec. 2, L183–186 | `xi10Const_abelianNormal_not_normal`, `exists_abelianNormalInBase_not_isNormalInBase` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build 'Papers.arxiv_2603_04396.PillaiBridge' 'Papers.arxiv_2603_04396.AbelianNormality' 'Papers.arxiv_2603_04396.Xi10Defs' 'Papers.arxiv_2603_04396.Xi10Polynomials' 'Papers.arxiv_2603_04396.Xi10Averaging' 'Papers.arxiv_2603_04396.Xi10AbelianNormal' 'Papers.arxiv_2603_04396.Xi10NonNormal' 'Papers.arxiv_2603_04396.MainTheorem'
lake env .lake/build/bin/module-system 'Papers.arxiv_2603_04396'
```

## Formalization Notes

None.
