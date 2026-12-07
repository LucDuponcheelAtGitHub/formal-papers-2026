# Polychromatic Blocks and Explicit Lower Bounds for Multicolour Van der Waerden Numbers (`arXiv:2610.32000`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seonbin Kim, *Polychromatic blocks and explicit lower bounds for multicolour van der Waerden numbers* (`arXiv:2610.32000`, `main.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Source & Attribution

- **Title**: *Polychromatic blocks and explicit lower bounds for multicolour van der Waerden numbers*
- **Author(s)**: Seonbin Kim
- **Copyright**: Copyright © 2026 Seonbin Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32000v1 (`arXiv:2610.32000v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code; the underlying source paper remains under CC BY 4.0.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Axioms**: Every theorem in `Papers/arxiv-2610.32000/` depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Theoretical results (Sections 1–6)**: All definitions, constructions, lemmas, propositions, theorems, corollaries, and proofs in `main.tex`—including the palette blow-up (Theorem 2.1), polychromatic block recurrence (Corollary 2.2), mod-`3` shift construction, BCT / pigeonhole / Xu special cases, power-residue window criterion (Lemma 3.1) and cubic root-of-unity formula, arc-palette criterion (Lemma 3.2), Legendre and cyclic-zipper base constructions (Lemmas 4.1 and 4.2), `W(2, k)` modulus limits (Proposition 6.1), and cubic character-sum bounds (Proposition 6.2, parts (a) and (b), plus `k^(4 - ε) ≪ q_3(k) < k^2 4^k`)—are proved in full on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Verified small certificates vs. conditional table recurrences (Sections 3–5)**: All Section 5 power-residue and pigeonhole block moduli with `q ≤ 229` (`15` power-residue certificates verified via the certified bitmask checker `checkPRWindowBool` and `4` pigeonhole blocks) are verified directly inside Lean's kernel in `PowerResidueBlocks.lean`. Concrete table recurrences that combine blocks of modulus `q > 229` (up to `1,376,317`), `(5, 3)` arc palettes (`q = 1931, 2861, 6131, 9791`), or Monroe/Pouly/zipper two-colour base colourings (`W(2, k)` up to length `115,957,444,078`) are established via the parameterized recurrence theorems (`lt_vanDerWaerden_three_of_cubic`, `lt_vanDerWaerden_four_of_quartic`, `lt_vanDerWaerden_five_of_quintic`, `lt_vanDerWaerden_five_of_arc`, `lt_vanDerWaerden_six_of_sextic`, `lt_vanDerWaerden_of_legendre`, `lt_vanDerWaerden_of_zipper`, and `q ≤ 229` concrete step bounds such as `lt_vanDerWaerden_three_nine` and `lt_vanDerWaerden_four_eleven`) conditioned on the corresponding base bound `n < Nat.vanDerWaerden s k` and block/base check rather than re-running multi-billion-progression C/OpenMP searches in the kernel.

## Module Architecture (`namespace Papers.arxiv_2610_32000`)

| Module | Key Declarations & Mathematical Content |
|:--- |:--- |
| `Papers/arxiv-2610.32000.lean` | Root module re-exporting all submodules below. |
| `Papers/arxiv-2610.32000/Defs.lean` | `arithProgTermZMod`, `IsKPolychromatic`, `AvoidsMonoKArithProgZMod`, `SatisfiesPaletteCond`, `cyclicWindow`, `cyclicArc`, monotonicity in `k`, and bridges to `Nat.vanDerWaerden`. |
| `Papers/arxiv-2610.32000/PaletteBlowup.lean` | `paletteBlowupColoring`, `lt_vanDerWaerden_of_palette` (Theorem 2.1), `lt_vanDerWaerden_of_isKPolychromatic` (Corollary 2.2), `modThreeShiftColoring`, BCT / pigeonhole / Xu special cases (`lt_vanDerWaerden_bct`, `lt_vanDerWaerden_pigeonhole`, `lt_vanDerWaerden_xu_product`), and `W(2, k)` modulus limits (`lt_vanDerWaerden_of_palette_limits`, `le_vanDerWaerden_sub_one_div_of_isKPolychromatic`, `mul_vanDerWaerden_sub_one_le_sq_div` for Proposition 6.1). |
| `Papers/arxiv-2610.32000/PowerResidueBlocks.lean` | `discreteIndex`, `powerResidueColoring`, `powerResidueShift`, `isKPolychromatic_powerResidue_iff_window` (Lemma 3.1), `powerResidueColoring_three_eq_piecewise`, `arcPalette`, `satisfiesPaletteCond_arcPalette_iff` (Lemma 3.2), `checkPRWindowBool`, `exists_isKPolychromatic_*` (`q ≤ 229`), `isKPolychromatic_pigeonhole_*`, and parameterized/concrete table recurrences (`lt_vanDerWaerden_*`). |
| `Papers/arxiv-2610.32000/BaseColorings.lean` | `legendreBaseColoring`, `LegendreRunCondition`, `lt_vanDerWaerden_of_legendre`, `isKPolychromatic_legendreCyclic` (Lemma 4.1), `zipperBaseColoring`, `IsValidZipperSpine`, `exists_zipper_spine_of_three_le`, `ZipperWindowCondition`, `lt_vanDerWaerden_of_zipper`, `isKPolychromatic_zipperCyclic` (Lemma 4.2), and non-vacuity checks. |
| `Papers/arxiv-2610.32000/CubicWeil.lean` | Generalized Weil character-sum bound `norm_sum_mulChar_prod_pow_add_le` for cubic characters over `ZMod p`. |
| `Papers/arxiv-2610.32000/CubicBurgess.lean` | Sharp Pólya–Vinogradov bound (`norm_sum_fin_mulChar_lt_sqrt_mul_log`) and Burgess short-interval bound (`burgess_cubic_fin`) for cubic characters. |
| `Papers/arxiv-2610.32000/CubicWindowBounds.lean` | `exists_cubic_mulChar`, `isKPolychromatic_cubic_iff_forall_primRoot`, `isKPolychromatic_cubic_of_window_sum_lt`, `isKPolychromatic_cubic_of_sqrt_mul_log`, `window_sum_lt_of_burgess`, `isKPolychromatic_cubic_of_le_rpow`, and `not_isKPolychromatic_cubic_of_le` (Proposition 6.2, parts (a) and (b)). |
| `Papers/arxiv-2610.32000/CubicCharacterBounds.lean` | `IsCubicPolychromaticPrime`, `largestCubicPolychromaticPrime` (`q_3(k)`), `exists_prime_mod_three_in_half_Ioc` (via Siegel–Walfisz), `rpow_isBigO_largestCubicPolychromaticPrime`, `rpow_isBigO_largestCubicPolychromaticPrimeWithZero`, `nonvacuity_cubic_mod_seven_bounds`, and `cubic_ninety_seven_le_largest`. |

## Source Correspondence

- **Section 2 (A polychromatic blow-up)**: `Defs.lean` and `PaletteBlowup.lean` (Theorem 2.1, Corollary 2.2, mod-`3` shift remark, BCT, pigeonhole, and Xu special cases).
- **Section 3 (Power-residue blocks)**: `PowerResidueBlocks.lean` (Lemma 3.1, cubic residue formula, Lemma 3.2, and `s = r - 1` reduction).
- **Section 4 (Base colourings)**: `BaseColorings.lean` (Lemma 4.1, Lemma 4.2).
- **Section 5 (Results)**: `PowerResidueBlocks.lean` (kernel-verified `q ≤ 229` and pigeonhole blocks; parameterized and concrete `q ≤ 229` table recurrences for Tables 1–3).
- **Section 6 (Limits and block sizes)**: `PaletteBlowup.lean` (Proposition 6.1), `CubicWeil.lean`, `CubicBurgess.lean`, `CubicWindowBounds.lean`, and `CubicCharacterBounds.lean` (Proposition 6.2).

## Verification

See `## Formalization Notes` for source-discrepancy status (`None.`). Verified with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_32000'`, and `lake exe axioms --module 'Papers.arxiv_2610_32000'`.
