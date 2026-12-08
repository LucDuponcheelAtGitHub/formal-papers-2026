# The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$ (`arXiv:2610.07214`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shen Harman and Dana Paquin, *"The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`Harman-Paquin-arXiv.tex`).

## Source & Attribution

- **Title**: *The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$*
- **Author(s)**: Shen Harman, Dana Paquin
- **Copyright**: Copyright © 2026 Shen Harman, Dana Paquin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07214 (`arXiv:2610.07214v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open Conjectures**: Conjectures (`conj:onepower`, `conj:class`, `conj:cofinite`) are defined as `Prop` statements (`Nat.ErdosOnePowerPrimeConjecture` from `PaperLib.NumberTheory.Sieve.ErdosOnePower`, `ErdosOnePowerClassConjecture`, and `ErdosOnePowerClassCofiniteConjecture`) rather than assumed as axioms.
- **Source Discrepancies**: Every stated definition, lemma, proposition, theorem, and corollary of `arXiv:2610.07214` holds as proved. One minor numerical typo in an intermediate display inside the proof of `lem:herchercorrected` (`Harman-Paquin-arXiv.tex:698`) is documented and proved in [Formalization Notes](#formalization-notes).
- **Descriptive Table Commentary**: Section 5 (`sec:computation`) contains descriptive sample statistics (`tab:decades`, `tab:exponents`, `tab:obstructors`, and binomial/Poisson/$\chi^2$ prose remarks) summarizing the authors' Python sieve run. All mathematical theorems and data tables of the section (`thm:computational`, all 11 complete failures and obstruction quadruples in `tab:failures`, and every asymptotic density prediction $e_j, \rho_r, d_j, \rho_4^{\mathbb{Z}}$) are formally proved in Lean 4.

## Module Architecture

- **Public entry point**: `Papers/arxiv_2610_07214.lean` (`Papers.arxiv_2610_07214`) re-exports all public modules below.
- **Upstream canonical dependencies**:
  - `PaperLib.NumberTheory.Sieve.ErdosOnePower`: `Nat.IsOnePowerSquarefree`, `Nat.ErdosOnePowerOddConjecture`, `Nat.ErdosOnePowerPrimeConjecture`, square-divisor Möbius inclusion–exclusion, and tuple-LCM counting.
  - `PaperLib.NumberTheory.Sieve.{ProgressionAsymptotic,PrimeModulusEquidistribution,BrunTitchmarsh}`, `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes`, `PaperLib.NumberTheory.RomanoffSumset.Basic`, `PaperLib.Combinatorics.Additive.ProgressionDensity`, `PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`, `TauCeti.Analysis.SpecialFunctions.LogIntegral`, and `Mathlib`.
- **Paper modules (`Papers/arxiv_2610_07214/`)**:
  - `Basic.lean`: Radical, CRT characterization modulo $36$, reduced coordinate $x = (p - 1)/6$, reduction to linear forms (`lem:forms`), complete failures (`def:completefailure`), and excluded exponents $a \equiv 4 \pmod{6}$ (`lem:excluded`).
  - `Structure.lean`: Pairwise coprimality (`thm:coprime`), strong separation (`cor:separation`), primary failure lemma (`lem:primaryfailure`), squarefree quartic reformulation (`prop:poly`), multiplicative order of $2$ modulo prime squares (`lem:ord`, `rem:wieferich`), and windowed separation up to width $< 20$ including six-form $a = 5$ analysis (`prop:extended`).
  - `Conjectures.lean`: Open conjectures (`conj:onepower`, `conj:class`, `conj:cofinite`) and unboundedness of the minimal usable exponent (`prop:unbounded`).
  - `Moments.lean`: Local densities in residue classes modulo $36q^2$ (`lem:local`), squarefree tuple-LCM lattice sums (`lem:lattice`), and fourth, sixteenth, and general $2^m$-th moment bounds (`lem:moments`).
  - `NumericsTables.lean`, `NumericsBridges.lean`, `NumericsCVZ.lean`, `NumericsZeta.lean`, `NumericsEuler.lean`, `Numerics.lean`: Rigorous interval-certified Euler products and inclusion–exclusion densities (`artinConstant`, `eFactor`, `rhoFactor` including $\rho_5$, `dFactor`, `rhoZ4`, `dFactor_one_eq = 9 / π²`).
  - `SingleFormDensityBase.lean`, `SingleFormDensity.lean`: Mirsky's theorem (`thm:mirsky`) and unconditional single-form squarefree density $e_1$ for primes $p \equiv 7 \pmod{36}$ (`thm:singleform`).
  - `MultiFormDensityBase.lean`, `MultiFormDensity.lean`: Multi-form squarefree equidistribution (`thm:sf`, `rem:sfscope`), main density theorem (`thm:conditional`), infinitude of complete failures (`cor:infinitude`, `rem:density`), and $\rho_{16} < 10^{-26}$ cofinite-locus upper density (`rem:cofinite`).
  - `IntegerDensityBase.lean`, `IntegerDensity.lean`: Unconditional integer-argument density theorem (`thm:integer`), prime-vs-integer density comparisons, and resultant separation bound (`rem:abcrole`).
  - `ComputationTables.lean`, `ComputationSieve.lean`, `ComputationFailForms.lean`, `ComputationBatch0.lean`–`ComputationBatch5.lean`, `Computation.lean`: Segmented sieve proof verifying all primes $p \equiv 7 \pmod{36}$ with $p < 10^8$ via exponents $a \in \{0, 1, 2, 3, 5\}$ and certifying all 11 complete failures (`thm:computational`, `tab:failures`).
  - `HercherAppendix.lean`: Refutation of Hercher's `arXiv:2411.01964` Lemma 2 bound $|e(x)| < 18x^3$, sharp corrected bound `7637 x³` (`lem:herchercorrected`), propagated tail bound, and proof of the Appendix A display discrepancy (`Harman-Paquin-arXiv.tex:698`).

## Source-to-Lean Correspondence

| TeX Label / Section | Module | Main Lean Declarations (`Papers.arxiv_2610_07214.`) |
| --- | --- | --- |
| `conj:onepower` (Sec. 1) | `Conjectures.lean` | `erdosOnePowerPrimeConjecture`, `erdosOnePowerPrimeConjecture_def` |
| `def:squarefree` (Sec. 2) | `Basic.lean` | `nat_radical_eq_self_iff_squarefree`, `associated_radical_iff_squarefree`, `polynomial_monic_radical_eq_self_iff_squarefree`, `squarefree_iff_forall_prime_sq_not_dvd` |
| Sec. 2 CRT | `Basic.lean` | `int_modEq_36_iff`, `nat_modEq_36_iff`, `nat_modEq_36_iff_exists` |
| `def:x` (Sec. 2.1) | `Basic.lean` | `xCoord`, `xCoordZ`, `six_mul_xCoord_add_one`, `coprime_xCoord_six` |
| `lem:forms` (Sec. 2.1) | `Basic.lean` | `squarefree_sub_*_iff`, `exists_le_three_squarefree_sub_iff`, `isOnePowerSquarefree_of_forms` |
| `def:completefailure` (Sec. 2.1) | `Basic.lean` | `IsCompleteFailure`, `isCompleteFailure_iff_forms`, `isCompleteFailure_iff_no_le_three` |
| `lem:excluded` (Sec. 2.1) | `Basic.lean` | `IsAdmissibleExponent`, `nat_nine_dvd_sub_two_pow_iff_not_admissible`, `not_squarefree_sub_sixteen` |
| `thm:mirsky` (Sec. 2.2) | `SingleFormDensity.lean`, `Numerics.lean` | `mirsky_squarefree_sub_one_density`, `artinConstant`, `artinConstant_bounds` |
| `thm:coprime` (Sec. 3) | `Structure.lean` | `pairwise_coprime_int`, `pairwise_coprime_nat`, `int_gcd_*`, `nat_gcd_*` |
| `cor:separation` (Sec. 3) | `Structure.lean` | `fourFormZ`, `fourFormNat`, `strong_separation_int_*`, `strong_separation_of_isCompleteFailure` |
| `lem:primaryfailure` (Sec. 3) | `Structure.lean` | `primary_failure_int`, `primary_failure_nat` |
| `prop:poly` (Sec. 3) | `Structure.lean` | `quarticP`, `quarticP_factored`, `squarefree_quarticP`, `radical_quarticP`, `discr_quarticP_eq_pow`, `sub_prod_eq_eighteen_mul_quarticPEvalNat_of_isCompleteFailure` |
| `lem:ord`, `rem:wieferich` (Sec. 3) | `Structure.lean` | `twenty_le_orderOf_two_zmod_sq`, `orderOf_two_zmod_twentyfive`, `twentyfive_dvd_sub_two_pow_iff_add_twenty` |
| `prop:extended` (Sec. 3) | `Structure.lean` | `windowed_separation_int`, `windowed_separation_nat`, `sixFormNat`, `six_form_separation_nat_*` |
| `lem:local` (Sec. 4) | `Moments.lean` | `localResidueZ`, `isCoprime_localResidueZ`, `tendsto_local_density_two_pow`, `tendsto_local_density_fourForm`, `localResidueZ_not_modEq_of_ne` |
| `thm:singleform` (Sec. 4) | `SingleFormDensity.lean`, `Numerics.lean` | `tendsto_single_admissible_form_density`, `tendsto_single_form_c_density`, `tendsto_single_fourFormNat_density`, `eFactor`, `eFactor_bounds` |
| `lem:lattice` (Sec. 4) | `Moments.lean` | `tupleLcmFinset`, `card_tupleLcmFinset_eq_of_squarefree`, `summable_fifteen_omega_div_rpow`, `tsum_fifteen_omega_div_sq_gt_le` |
| `lem:moments` (Sec. 4) | `Moments.lean` | `sqfreeDivCount`, `sqfreeDivTailCount`, `fourth_moment_sqfreeDivCount`, `fourth_moment_sqfreeDivTailCount`, `sixteenth_moment_sqfreeDivCount` |
| `thm:sf`, `rem:sfscope` (Sec. 4) | `MultiFormDensity.lean` | `tendsto_fourForm_subset_squarefree_density`, `tendsto_admissible_window_squarefree_density` |
| `thm:conditional` (Sec. 4) | `MultiFormDensity.lean`, `Numerics.lean` | `tendsto_first_admissible_exponents_all_fail_density`, `tendsto_representable_le_three_density`, `rhoFactor`, `rhoFactor_bounds` |
| `cor:infinitude`, `rem:density` (Sec. 4) | `MultiFormDensity.lean`, `Numerics.lean` | `tendsto_complete_failure_density`, `infinite_completeFailures`, `rhoFactor_four_pos` |
| `thm:integer`, `rem:abcrole` (Sec. 4) | `IntegerDensity.lean`, `Numerics.lean` | `tendsto_integer_subset_squarefree_density`, `tendsto_integer_complete_failure_density`, `dFactor_one_eq`, `dFactor_and_rhoZ4_bounds`, `integer_vs_prime_density_comparisons`, `linearForm_sq_dvd_card_le_one_of_large_prime` |
| `rem:cofinite` (Sec. 4) | `MultiFormDensity.lean`, `Numerics.lean` | `upper_density_cofinite_exceptional_le`, `upper_density_cofinite_exceptional_lt_ten_pow_neg_26`, `rhoFactor_sixteen_lt` |
| `thm:computational`, `tab:failures` (Sec. 5) | `Computation.lean`, `ComputationTables.lean` | `computational_verification_10Pow8`, `setOf_lt_10Pow8_and_isCompleteFailure_eq`, `ncard_setOf_lt_10Pow8_and_isCompleteFailure`, `table2Rows_verified` |
| `conj:class`, `conj:cofinite` (Sec. 6) | `Conjectures.lean` | `ErdosOnePowerClassConjecture`, `ErdosOnePowerClassCofiniteConjecture`, `erdosOnePowerPrimeConjecture_imp_class`, `erdosOnePowerClassConjecture_imp_cofinite` |
| `prop:unbounded` (Sec. 6) | `Conjectures.lean` | `exists_infinite_primes_no_usable_exponent_le`, `minUsableExponent`, `limsup_minUsableExponent_eq_top` |
| `sec:hercher`, `lem:herchercorrected` (App. A) | `HercherAppendix.lean` | `hercher_original_bound_false`, `hercher_original_lemma_false`, `hercher_sup_sharp_and_display_erratum`, `hercher_corrected_bound`, `hercher_propagated_bound` |

## Formalization Notes

Source: Shen Harman and Dana Paquin, *"The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$"*, `arXiv:2610.07214` (`Harman-Paquin-arXiv.tex`, CC BY 4.0).

### Minor Proof Discrepancy (Case 1 — Statement and Downstream Results Unaffected)

1. **Appendix A, proof of Lemma `lem:herchercorrected` (`Harman-Paquin-arXiv.tex:698`, `arXiv:2610.07214`)**:
   In the evaluation of the supremum at $(k, x) = (20, 1/25)$, the intermediate displayed equality prints
   $$25^3 \left| \log \tfrac{1}{5} - 20 \log \tfrac{24}{25} - 190 \log\bigl(1 - \tfrac{1}{625}\bigr) \right| = 7636.7967\ldots < 7637.$$
   The fourth decimal digit `7636.7967...` is inaccurate: the exact value is `7636.7900359995... < 7636.7901`.
   - **Formalization & Repair**:
     - `Papers.arxiv_2610_07214.abs_hercherErr_at_20_inv_25` establishes the exact logarithmic identity for $|e(1/25)| / (1/25)^3$ at $k = 20$.
     - `Papers.arxiv_2610_07214.hercher_sup_sharp_and_display_erratum` proves under standard Lean axioms that
       `7636.79 < |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 < 7636.7901`
       (which excludes `7636.7967...`).
     - Both the statement of `lem:herchercorrected` (`7636.79...` and `< 7637`) and all downstream results (`Papers.arxiv_2610_07214.hercher_corrected_bound` and `Papers.arxiv_2610_07214.hercher_propagated_bound`) hold as stated.

*(Note: Appendix A of `arXiv:2610.07214` itself identifies and corrects an error in Lemma 2 of the cited preprint C. Hercher, `arXiv:2411.01964`; that external literature refutation is formalized in `Papers.arxiv_2610_07214.hercher_original_bound_false` and `Papers.arxiv_2610_07214.hercher_original_lemma_false`.)*

## Related formalizations

- **erdos-7-mod-36 (Lean 4 formalization by Shen Harman)** ([https://github.com/shenharman/erdos-7-mod-36](https://github.com/shenharman/erdos-7-mod-36)) — First author's partial Lean 4 formalization (covering the elementary reductions in Section 2.1) accompanying arXiv:2610.07214 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
