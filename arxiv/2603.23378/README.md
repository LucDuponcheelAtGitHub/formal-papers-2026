# Formalization of arXiv:2603.23378

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"Letters of a given type in Catalan words: A continued
fraction approach"* (`arXiv:2603.23378v2`).

## Source & Attribution

- **Title**: *Letters of a given type in Catalan words: A continued fraction approach*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2026 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23378 (`arXiv:2603.23378v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (Modifications: mathematical definitions, continued-fraction identities, rational generating functions, subword counting identities, and enumerative expansions translated and proved in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Mapping

This formalization covers all definitions, bijections, continued-fraction representations,
continuant unwinding identities, bounded-height Chebyshev specializations, single-letter rational
generating functions, contiguous-subword generating functions, and worked series expansions in
`arXiv:2603.23378v2`:

| Paper Section (`catalan-words-extended.tex`) | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| Section 1 (*Catalan words*, Figures 1–3) | `Papers.arxiv_2603_23378.CatalanWords` | `catalanGF`, binomial formula `succ_mul_coeff_catalanGF` & `coeff_catalanGF_rat`, first-return equation `catalanGF_mul_one_sub_X_mul` & `catalanGF_eq_inv_one_sub_X_mul`, formal and real radical closed forms `sqrtOneSubFourX_sq`, `eq_sqrtOneSubFourX_of_sq`, `catalanReal_eq_one_add_mul_sq`, S-fraction identity `catalanGF_eq_sFraction`, `CatalanWord`, Figure 2 `n = 3` witness `catalanWords_three_letters`, constructive automaton bijection `dyckPathEquivCatalanWord`, height-bound equivalence `isBounded_dyckPathEquivCatalanWord_iff`, Figure 3 weight transport `weight_dyckPathEquivCatalanWord`, and Catalan enumeration `card_catalanWord`. |
| Section 2 (*Catalan words and continued fractions*, Table 1, bounded height & $F(z; v_1, \dots, v_n)$) | `Papers.arxiv_2603_23378.ContinuedFractions` | Multivariate generating series `catalanWordGF` and continued-fraction theorem `catalanWordGF_eq_sFraction`, Table 1 continuants `tableH` & `tableK` with recurrences `tableH_succ` & `tableK_succ` and Table 1 entries (`n = -1..4`), unwinding operator `unwindCF` and general continuant quotient identity `unwindCF_succ_eq_div` (plus depth-4 display `unwound_four_catalan_eq`), bounded-letter / bounded-height specialization `boundedCatalanWordGF_succ_eq_div`, unweighted Chebyshev identities `coeff_unweightedKPoly`, `unweightedKPoly_eval_eq_chebyshev_S`, `unweightedKPoly_eval_eq_chebyshev_U`, and `firstNLettersGF_succ_eq_div` for $F(z; v_1, \dots, v_n)$. |
| Section 2 (Worked examples & Blecher–Knopfmacher $\mathscr{A}_i(z)$) | `Papers.arxiv_2603_23378.SingleLetter` | Explicit $h_5 / k_5$ numerator/denominator (`unwoundNum_five_catalan`, `unwoundDen_five_catalan`) and expansions through $z^4$ (`firstNLettersGF_five_coeffs`) and $z^3$ (`firstNLettersGF_three_coeffs`), general single-letter rational theorem `singleLetterGF_succ_eq_div` ($\mathscr{A}_{m+1}(z; V) = D_m(z, V) / D_{m+1}(z, V)$ for all $m \ge 0$) and telescoping product `prod_singleLetterGF_mul_blecherDen`, all ten displayed rational formulas `singleLetterGF_one_eq` … `singleLetterGF_ten_eq`, and the complete expansion `singleLetterGF_five_coeffs` of $\mathscr{A}_5(z)$ through $z^{10}$. |
| Section 3 (Subword definitions & counter) | `Papers.arxiv_2603_23378.SubwordDefs` | Prefix words `prefixWord` (`12…h`), contiguous subword counter `countSubword` with shift invariance `countSubword_map_add` and excursion splitting `countSubword_append_of_head_eq_one`, and subword generating series `subwordGF` ($F_{\text{pat}}(z, w)$) with `subwordGF_at_one` ($F_{\text{pat}}(z, 1) = C(z)$). |
| Section 3 (*Counting subwords 12 and variations*) | `Papers.arxiv_2603_23378.Subwords` | First-return equivalence `firstReturnEquiv`, general shift recurrence `subwordGF_map_add_one` and iterated continued-fraction theorem `subwordGF_map_add` / `subwordGF_map_add_succ_succ_eq_div` (yielding `subwordGF_consec_pair_eq` for $F_{m-1,m}$, `subwordGF_two_three_eq`, `subwordGF_three_four_eq`, `subwordGF_two_three_four_eq`), prefix generating series `prefixCatalanGF_eq`, general prefix formula `subwordGF_prefixWord_eq_inv` / `subwordGF_prefixWord_eq_inv_of_two_le` ($F_{12\dots h}(z, w)$ for all $h \ge 2$), explicit `subwordGF_one_two_eq`, `subwordGF_one_two_three_eq`, `subwordGF_one_two_three_four_eq`, and line 263 discrepancy witness `prose_F12_omitted_sq_ne`. |
| Section 3 (Subword witnesses & series expansions) | `Papers.arxiv_2603_23378.SubwordExpansions` | Explicit `n = 3` Catalan-word witnesses `countSubword_one_two_three_letters` and `countSubword_two_three_three_letters`, and complete power-series expansions through $z^5$ for $F_{12}$ (`subwordGF_one_two_coeffs`), $F_{23}$ (`subwordGF_two_three_coeffs`), $F_{34}$ (`subwordGF_three_four_coeffs`), $F_{123}$ (`subwordGF_one_two_three_coeffs`), and $F_{1234}$ (`subwordGF_one_two_three_four_coeffs`). |

Section 4 (*Final thoughts*) is a two-sentence concluding prose remark with no additional mathematical claims.

## Formalization Notes

### Formal Power Series Representation of Continued Fractions

Infinite and unwound continued fractions are formalized in the formal power series ring `A⟦X⟧` over
an arbitrary commutative ring `A`, building on `PowerSeries.cfLimit`, `PowerSeries.cfNum`,
`PowerSeries.cfDen`, and `PowerSeries.sFraction` from
`PaperLib.RingTheory.PowerSeries.ContinuedFraction` and
`PaperLib.Combinatorics.LatticePath.ContinuedFraction`. Reciprocals of unit power series (whose
constant coefficient equals `1`) are expressed via `Ring.inverse`.

### Minor Prose Misprint in Section 3 Repeated-Excursion Expression

In `v2`, the author corrected the Section 1 prose misprint ($C(z) = \frac{1}{1 - z C(z)}$ at
`catalan-words-extended.tex:133`). In the newly added Section 3 (`catalan-words-extended.tex:263`,
`arXiv:2603.23378v2`), the inline prose shorthand writes $(z + z w (z + z C(z))^*)^*$ with $zw$
instead of $z^2 w$, whereas the immediately preceding excursion generating function on line 260
($z + z^2 w (z + z C(z))^*$) and the displayed formula for $F_{12}(z, w)$ on line 265 both contain
the exact factor $z^2 w$. We formalize the exact $z^2 w$ identity `subwordGF_one_two_eq` and record
the compiled discrepancy theorem `Papers.arxiv_2603_23378.prose_F12_omitted_sq_ne` confirming
that substituting $zw$ yields $[z^1] = 1 + w \ne 1$ whenever $w \ne 0$.
