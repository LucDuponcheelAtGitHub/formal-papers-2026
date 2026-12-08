# Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of John Fairfax-Ball, *Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`, dated 2026-10-01; source file `main.tex`).

## Formalization Notes

Source: John Fairfax-Ball, *Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`, `main.tex`).

None.

## Source & Attribution

- **Title**: *Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs*
- **Author(s)**: John Fairfax-Ball
- **Copyright**: Copyright © 2026 John Fairfax-Ball (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01328 (`arXiv:2610.01328v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, examples, and boundary remarks across Sections 2–8 of `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Formalization note on generality: Proposition 3.1 holds without using the standing coprimality assumption $p \nmid m$, and is formalized in that unconditional form (`RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_minPowGt`). Similarly, the leading-block decomposition `RestrictedBinomialGcd.leadingBlock_spec` derives $p \le m$ directly from $r_p(m) \ge 2$ without needing $2 \le m$ separately.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_01328/Basic.lean` | Section 2 | Admissible rows, $G(N; m)$, $r_p(m)$, `\eqref{eq:gcdmin}`, Kummer residue/borrow & carry shifts |
| `Papers/arxiv_2610_01328/UpperBound.lean` | Section 3 | Leading-digit witness construction and universal upper bound |
| `Papers/arxiv_2610_01328/Attainment.lean` | Sections 4–5 | Attainment for $r_p(m)=1$ and $r_p(m)\ge 2$, sharp maximum, $\mathcal{E}_{p,m}$ & $T_p(m)$ |
| `Papers/arxiv_2610_01328/PowerPlusOneAttainment.lean` | Section 6 | Factorization with $\Phi_6(p^a)$ and exact target-row valuation $v_p(G(p^{3a}+1; p^a+1)) = a + 1$ |
| `Papers/arxiv_2610_01328/PowerPlusOneMinimality.lean` | Section 7 | Pure-power, nonzero-suffix, and fallback witnesses; strict lower-row non-attainment; least extremal row $T_p(p^a+1) = p^{3a}+1$ |
| `Papers/arxiv_2610_01328/Examples.lean` | Section 8 | $T_2(5) = 65$, $v_5(G(15; 3)) = 1$, $(2,3,6)$ boundary instance, $a=1$ sharpness witness, and $(2,7,35)$ instantiation |

## Source-to-Lean Correspondence

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 2 Definition (Admissible row, $G(N; m)$, $r_p(m)$) | `RestrictedBinomialGcd.IsAdmissibleRow`, `RestrictedBinomialGcd.restrictedBinomGcd`, `RestrictedBinomialGcd.minPowGt`, `RestrictedBinomialGcd.minPowGt_eq_sInf`, `RestrictedBinomialGcd.selectedIndices_nonempty` |
| Equation `(1)` | `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_eq_inf'`, `RestrictedBinomialGcd.le_padicValNat_restrictedBinomGcd_iff`, `RestrictedBinomialGcd.exists_padicValNat_choose_eq_restrictedBinomGcd` |
| Lemma | `RestrictedBinomialGcd.padicValNat_choose_eq_ncard_mod_lt`, `RestrictedBinomialGcd.padicValNat_choose_eq_card_mod_lt`, `RestrictedBinomialGcd.padicValNat_choose_add_eq_radixCarry`, `RestrictedBinomialGcd.padicValNat_choose_eq_radixCarry` |
| Proposition | `RestrictedBinomialGcd.exists_choose_padicValNat_le_of_lt_pow`, `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_of_lt_pow`, `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_minPowGt` |
| Proposition | `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_mul_prime` |
| Proposition | `RestrictedBinomialGcd.leadingBlock_spec`, `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_pow_add` |
| Theorem | `RestrictedBinomialGcd.exists_extremalRow_constructive`, `RestrictedBinomialGcd.isGreatest_padicValNat_restrictedBinomGcd` |
| Definition | `RestrictedBinomialGcd.extremalRows`, `RestrictedBinomialGcd.extremalRows_nonempty`, `RestrictedBinomialGcd.leastExtremalRow`, `RestrictedBinomialGcd.isLeast_extremalRows` |
| Section 6 Setup (`q_0 = \Phi_6(Q)`, $N_0 = p^{3a}+1$) | `RestrictedBinomialGcd.pow_add_one_mul_targetMultiplier`, `RestrictedBinomialGcd.cyclotomic_six_eval_pow`, `RestrictedBinomialGcd.minPowGt_pow_add_one` |
| Proposition | `RestrictedBinomialGcd.padicValNat_choose_pow_three_mul_add_one_witness`, `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_pow_three_mul_add_one` |
| Section 7 Strict Witness (`\eqref{eq:strictgoal}`) | `RestrictedBinomialGcd.radixCarry_pow_add_one_mul_sub_one_eq_two`, `RestrictedBinomialGcd.padicValNat_choose_pure_pow_witness`, `RestrictedBinomialGcd.exists_strict_witness_pow_add_one` |
| Proposition | `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one` |
| Theorem | `RestrictedBinomialGcd.leastExtremalRow_pow_add_one`, `RestrictedBinomialGcd.isLeast_multiplier_pow_add_one` |
| Example ($T_2(5) = 65$) | `RestrictedBinomialGcd.example_two_five_minPowGt`, `RestrictedBinomialGcd.example_two_five_leastExtremalRow`, `RestrictedBinomialGcd.example_two_five_isLeast_multiplier`, `RestrictedBinomialGcd.example_two_five_valuation`, `RestrictedBinomialGcd.example_two_five_witness` |
| Example ($r_p(m) = 1$ at $(5, 3)$) | `RestrictedBinomialGcd.example_five_three_minPowGt`, `RestrictedBinomialGcd.example_five_three_valuation` |
| Remarks ($a \ge 2$ and $(2, 3, 6)$ instance) | `RestrictedBinomialGcd.example_two_three_minPowGt`, `RestrictedBinomialGcd.example_two_three_radixCarry`, `RestrictedBinomialGcd.example_two_three_valuation`, `RestrictedBinomialGcd.example_two_three_leastExtremalRow`, `RestrictedBinomialGcd.pow_add_one_leastExtremalRow_ne_at_one` |
| Non-$p^a+1$ instantiation ($(2, 7, 35)$) | `RestrictedBinomialGcd.example_two_seven_minPowGt`, `RestrictedBinomialGcd.example_two_seven_thirtyFive` |

## Related formalizations

- **jfairfaxball-348/Pascal-Extremes (Lean 4 formalization by John Fairfax-Ball)** ([https://github.com/jfairfaxball-348/Pascal-Extremes](https://github.com/jfairfaxball-348/Pascal-Extremes)) — Author's original Lean 4/Mathlib formalization (registered on Palomar as PALOMAR-2026-09-30-000033 v1) accompanying arXiv:2610.01328 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
