# The Wang--Sun Sum over Affine Derangements

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over Affine Derangements* (`arXiv:2610.02806`), covering all definitions, theorems, propositions, lemmas, corollaries, remarks, and Table 1 numerical evaluations (`n = 6` through `n = 24`) in Sections 2--9 of the compiled preprint (`wang_sun_affine_derangements.tex`).

## Source & Attribution

- **Title**: *The Wang--Sun Sum over Affine Derangements*
- **Author(s)**: Octavio A. Agustín-Aquino
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.02806 (`arXiv:2610.02806v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Complete formalization of Sections 2--9 of `wang_sun_affine_derangements.tex` (`arXiv:2610.02806`, manuscript date September 29, 2026 / publication date October 2, 2026). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no imported axiomatic pillars, and no open-conjecture assumptions.
- **Canonical carriers**:
  - The finite affine group `TauCeti.AffineGroup (ZMod n)` acting faithfully on `ZMod n`, together with `derangements (ZMod n)` and permutation signs `Equiv.Perm.sign`.
  - The cyclic translation subgroup (`translationSubgroup`) and dihedral subgroup (`dihedralSubgroup`, isomorphic to `DihedralGroup n` for `3 ≤ n` via `dihedralGroupMulEquiv`).
  - Arithmetic functions `ArithmeticFunction.moebius` and `Nat.totient`, Bernoulli polynomials `Polynomial.bernoulli`, formal power series `PowerSeries ℚ` / `PowerSeries ℂ`, and trigonometric/sign functions `Real.cot`, `Real.sign`, and `Complex.exp`.
- **Formalization notes**: None.

## Module Architecture

All paper-specific declarations live inside `namespace Papers.arxiv_2610_02806` and are re-exported by [Papers/arxiv_2610_02806.lean](Papers/arxiv_2610_02806/):

- [Defs.lean](Papers/arxiv_2610_02806/Defs.lean) — Section 2: affine parametrization (`affineElem`, `affineEquivProd`), gcd parameter `sigmaParam`, `affineDerangements`, Wang--Sun sums (`wangSunTerm`, `wangSunSubsetSum`, `wangSunSum`), auxiliary blocks (`psiBlock`, `cotSum`, `cotSumReal`, `epsSign`, `localCount`, `jBlock`), primitive-root invariance (`wangSunSubsetSum_primitiveRoot_eq`, `wangSunSum_eq_of_isPrimitiveRoot`), and the power representation (`prod_wangSun_factor_eq_psiBlock_pow`).
- [SignsAndCounts.lean](Papers/arxiv_2610_02806/SignsAndCounts.lean) — Section 3: permutation sign splitting (`sign_affineElem`), translation signs and residue sign sums (`sign_affineElem_translation`, `sum_zmod_translation_sign_modEq`), Lerch's unit-multiplication sign formula (`sign_affineElem_mulLeft`, `sign_affineElem_mulLeft_eq_epsSign`), V. Sita Ramaiah's character identity (`sitaRamaiah_sum`), and local multiplicities (`localCount_mul_of_coprime`, `localCount_prime_pow`, `localCount_eq_prod_primeFactors_formula`).
- [CotangentEvaluation.lean](Papers/arxiv_2610_02806/CotangentEvaluation.lean) — Section 6: unsigned cotangent power sums `cotPowSum`, even-index splitting (`cotSumReal_two_mul`, `cotSum_two_mul`), Cvijović--Klinowski polynomial `ckPoly` with simple cotangent roots (`ckPoly_map_eq_C_mul_prod`, `ckPoly_separable`), Newton--Girard recurrences (`cotPowSum_odd_eq_zero`, `cotPowSum_two_mul_eq_newtonGirard`), closed formulas for `P_2(q)` and `P_4(q)`, and computable rational evaluators (`cotPowSumRat`, `cotSumRat`, `cotSumPair`).
- [SubgroupsAndReduction.lean](Papers/arxiv_2610_02806/SubgroupsAndReduction.lean) — Sections 4--5: subgroup evaluations over translations (`wangSunSubsetSum_translationFinset`), reflections (`wangSunSubsetSum_reflections`), dihedral derangements (`wangSunSubsetSum_dihedralFinset`), and dihedral quasipolarities (`wangSunSubsetSum_dihedralQuasipolarities`); the full divisor reduction (`wangSunSum_eq_sum_even_divisors`), the `2`-primary remark (`factorization_two_eq_of_not_even_div`, `epsSign_eq_one_of_not_even_div`), and the rational evaluator `wangSunSumRat`.
- [ClosedFormula.lean](Papers/arxiv_2610_02806/ClosedFormula.lean) — Section 7: Liu--Xin generating series (`dSeries`, `uSeries`, `rCoeff`, `rCoeff_generating`), closed expression for `C_σ` (`cotSum_eq_closed`, `cotSumRat_eq_closed`, `cotSumReal_eq_closed`) and Liu--Xin's alternating cotangent identity (`altCotPowSum_two_mul_eq_closed`), and the closed formula for `S_n` (`wangSunSum_eq_closed_formula`, `wangSunSumRat_eq_closed_formula`).
- [Patterns.lean](Papers/arxiv_2610_02806/Patterns.lean) — Section 8: integrality for `n = 2^ℓ` (`wangSunSum_two_pow_isInt`), exact prime denominator `p` for `S_{2p}` with prime `p > 3` (`wangSunSumRat_two_mul_prime_den`, `wangSunSum_two_mul_prime_den`), sign of `C_{2m}` (`cotSumReal_two_eq_zero`, `cotSumReal_two_mul_sign`), and alternating signs of `S_n` for even `n ≥ 6` (`wangSunSumRat_sign`, `wangSunSum_sign`).
- [Computations.lean](Papers/arxiv_2610_02806/Computations.lean) — Section 9: kernel-reducible prime-power evaluator `localCountNat` and integer-pair evaluator `wangSunSumPair`, Table 1 values (`wangSunSum_six` through `wangSunSum_twentyFour`), and intermediate divisor/sign/multiplicity/cotangent evaluations for `n = 8, 20, 22, 24`.

## Source-to-Lean Correspondence

| Source section / label | Key Lean declarations | Module |
|:--- |:--- |:--- |
| Sec. 2 (eq. `eq:Sn`, `S_n(A)`, primitive-root invariance) | `affineDerangements`, `wangSunTerm`, `wangSunSubsetSum`, `wangSunSum`, `wangSunSubsetSum_primitiveRoot_eq`, `wangSunSum_eq_of_isPrimitiveRoot` | `Defs.lean` |
| Sec. 2 (`lem:compression`, `eq:compressed`, `eq:Psi`) | `sigmaParam`, `mem_affineDerangements_iff_not_dvd`, `psiBlock`, `prod_wangSun_factor_eq_psiBlock_pow` | `Defs.lean` |
| Sec. 3 (`lem:translation-sign`, `eq:residue-sign-sum`) | `sign_affineElem`, `sign_affineElem_translation`, `sum_neg_one_pow_modEq`, `sum_zmod_translation_sign_modEq` | `SignsAndCounts.lean` |
| Sec. 3 (`eq:multiplication-sign`, `lem:refl`) | `sign_affineElem_mulLeft`, `sign_affineElem_mulLeft_eq_epsSign`, `epsSign` | `SignsAndCounts.lean` |
| Sec. 3 (Sita Ramaiah's theorem, `prop:local-counts`, `N_1(1)`, `N_{12}(4)`) | `sitaRamaiah_sum`, `localCount_mul_of_coprime`, `localCount_prime_pow`, `localCount_eq_prod_primeFactors_formula`, `localCount_one_one`, `localCount_twelve_four` | `SignsAndCounts.lean` |
| Sec. 4 (Prop. Translations, `Thm:DihDer`, Cor. Dihedral quasipolarities) | `translationSubgroup`, `dihedralSubgroup`, `dihedralGroupMulEquiv`, `dihedralQuasipolarities`, `wangSunSubsetSum_translationFinset`, `wangSunSubsetSum_dihedralFinset`, `wangSunSubsetSum_dihedralQuasipolarities` | `SubgroupsAndReduction.lean` |
| Sec. 5 (`thm:reduction`, `eq:divisor-formula`, `eq:Jnd`, `rem:2part`) | `jBlock`, `wangSunSum_eq_sum_even_divisors`, `factorization_two_eq_of_not_even_div`, `epsSign_eq_one_of_not_even_div`, `wangSunSum_eq_sum_even_divisors_simplified`, `wangSunSumRat` | `SubgroupsAndReduction.lean` |
| Sec. 6 (`C_{2m}`, Cvijović--Klinowski, Newton--Girard, `P_2`, `P_4`) | `cotPowSum`, `cotSumReal_two_mul`, `ckPoly`, `ckPoly_separable`, `esymm_cot_eq_ckCoeff`, `cotPowSum_odd_eq_zero`, `cotPowSum_two_mul_eq_newtonGirard`, `cotPowSum_two_eq`, `cotPowSum_four_eq`, `cotSumRat` | `CotangentEvaluation.lean` |
| Sec. 7 (`r_{q,t}`, `prop:Cclosed`, `eq:Cclosed`, Cor. `eq:final`) | `rCoeff`, `rCoeff_generating`, `cotSum_eq_closed`, `cotSumRat_eq_closed`, `altCotPowSum_two_mul_eq_closed`, `wangSunSum_eq_closed_formula`, `wangSunSumRat_eq_closed_formula` | `ClosedFormula.lean` |
| Sec. 8 (Cor. Integer values) | `ckCoeff_two_pow_isInt`, `cotPowSumRat_two_pow_isInt`, `wangSunSumRat_two_pow_isInt`, `wangSunSum_two_pow_isInt` | `Patterns.lean` |
| Sec. 8 (Thm. Prime denominators) | `cotPowSumRat_two_mul_sub_isInt`, `wangSunSumRat_two_mul_prime_den`, `wangSunSum_two_mul_prime_den` | `Patterns.lean` |
| Sec. 8 (`L:Signo`, Thm. Alternating signs) | `cotSumReal_two_eq_zero`, `cotSumReal_two_mul_sign`, `wangSunSumRat_sign`, `wangSunSum_sign` | `Patterns.lean` |
| Sec. 9 (Table 1 and `n = 8, 20, 22, 24`) | `localCountNat`, `wangSunSumPair`, `wangSunSum_six`..`wangSunSum_twentyFour`, `wangSunSum_eight_divisor_sum`, `wangSunSum_twenty_divisor_sum`, `wangSunSum_twentyTwo_eq_cotSum`, `wangSunSum_twentyFour_divisor_sum` | `Computations.lean` |

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2610_02806
lake exe module-system --require-oleans Papers.arxiv_2610_02806
```
