# Bounds on Arithmetic Rainbow Ramsey Multiplicities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gabriel Elvin, Alexis Gonzales, Alejandro Rodriguez, and Israel Wilbur,
*Bounds on Arithmetic Rainbow Ramsey Multiplicities*, `arXiv:2601.05442v1`.

## Source & Attribution

- **Title**: *Bounds on Arithmetic Rainbow Ramsey Multiplicities*
- **Author(s)**: Gabriel Elvin, Alexis Gonzales, Alejandro Rodriguez, Israel Wilbur
- **Copyright**: Copyright © 2026 Gabriel Elvin, Alexis Gonzales, Alejandro Rodriguez, Israel Wilbur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05442 (`arXiv:2601.05442v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_05442/Defs.lean` | Section 1 (`arXiv_rainbow_ramsey.tex:129-313`) | `ThreeTermEq`, `unitCoeffEq`, `apEq`, `schurEq`, `ThreeTermEq.IsReduced`, `IsRColoring`, `IsRainbowTriple`, `IsMonochromaticTriple`, `solutionsIcc`, `rainbowSolutionsIcc`, `monochromaticSolutionsIcc`, `rbIccOf`, `rbIcc`, `rbSurjIcc`, `rbSurjIcc_eq_rbIcc`, `solutionsZMod`, `rainbowSolutionsZMod`, `monochromaticSolutionsZMod`, `rbZModOf`, `rbZMod`, `rbSurjZMod`, `rbSurjZMod_eq_rbZMod`, `monoPropZModOf`, `minMonoPropZMod`, `IsBigOmega`, `IsThreeRainbowUncommonIcc` (Eq. (1)), `IsThreeRainbowUncommonZMod` (Eq. (1)), `IsThreeUncommonZMod` |
| `Papers/arxiv_2601_05442/IntervalAP.lean` | Section 2 (`arXiv_rainbow_ramsey.tex:313-347`) | `card_solutionsIcc_unitCoeffEq_mul` (Eq. (5)), `lem_soln_n` (Lemma 2.1), `card_solutionsIcc_apEq_isBigO`, `modThreeColoringIcc` (Eq. (6)), `isRColoring_modThreeColoringIcc`, `isMonochromaticTriple_modThreeColoringIcc_iff_modEq_six`, `card_monochromaticSolutionsIcc_apEq_isBigO`, `card_rainbowSolutionsIcc_apEq_isBigO`, `result_n` (Eqs. (2) and (7)), `two_thirds_le_liminf_rbIcc_apEq`, `isThreeRainbowUncommonIcc_apEq` |
| `Papers/arxiv_2601_05442/ModularSolutions.lean` | Section 2 (`arXiv_rainbow_ramsey.tex:349-397`) | `thm_nt_1_int`, `thm_nt_1_zmod` (Theorem 2.2), `thm_nt_2` (Theorem 2.3), `thm_nt_3_zmod`, `thm_nt_3_range` (Theorem 2.4), `card_solutionsZMod` (Lemma 2.5, Eqs. (8)–(11)), `card_solutionsZMod_apEq`, `card_solutionsZMod_schurEq` |
| `Papers/arxiv_2601_05442/ModularAP.lean` | Section 1 & Section 2 (`arXiv_rainbow_ramsey.tex:287-296, 399-475`) | `apSolutionOfFirstLast`, `apSolutionOfDiff`, `card_monochromaticPairs_eq_sum_sq`, `three_mul_card_rainbowSolutionsZMod_apEq_le`, `rbZModOf_apEq_le_two_thirds`, `rbZMod_apEq_le_two_thirds`, `modThreeColoringZMod` (Eq. (12)), `isRColoring_modThreeColoringZMod`, `isRainbowTriple_apSolutionOfDiff_of_dvd`, `three_mul_card_rainbowSolutionsZMod_apEq_of_dvd`, `result_Zn_is` (Eq. (4)), `isRainbowTriple_apSolutionOfDiff_iff_of_le_half` (Figure 1), `figOneTriangle`, `card_rainbowSolutionsZMod_apEq_eq_two_mul_triangle_of_not_dvd`, `two_mul_card_figOneTriangle_eq_card_rainbowSolutionsIcc_of_not_dvd` (Eq. (13)), `result_Zn_not` (Eq. (3)), `isThreeRainbowUncommonZMod_apEq`, `thm_main` (Theorem 1.1, Eqs. (2)–(4)) |
| `Papers/arxiv_2601_05442/ModularSchur.lean` | Section 1 & Section 3 (`arXiv_rainbow_ramsey.tex:298-303, 477-556`) | `modFiveColoringZMod` (Eq. (15)), `isRColoring_modFiveColoringZMod`, `card_monochromaticSolutionsZMod_schurEq_of_dvd` (Eq. (16)), `minMonoPropZMod_schurEq_le_one_twentyfifth_of_dvd`, `lowerTriangle`, `upperTriangle`, `card_monochromaticSolutionsZMod_schurEq_of_not_dvd_bounds` (Eqs. (17)–(19)), `minMonoPropZMod_schurEq_le_of_not_dvd`, `limsup_minMonoPropZMod_schurEq_le_one_tenth`, `isThreeUncommonZMod_schurEq` (Theorem 1.2), `thm_alexis` (Theorem 3.1, Eq. (14)) |

## Formalization Notes

* **Paper**: Gabriel Elvin, Alexis Gonzales, Alejandro Rodriguez, and Israel Wilbur,
  *Bounds on Arithmetic Rainbow Ramsey Multiplicities*, `arXiv:2601.05442v1`.
* **Coverage & Axioms**: All eight proved theorems and lemmas of the paper (Theorems 1.1, 1.2, 2.2, 2.3, 2.4, 3.1 and Lemmas 2.1, 2.5) are formalized under `Papers.arxiv_2601_05442` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Conjecture 4.2 in Section 4 (Future Work) is an open conjecture cited from Thanatipanonda and Wong (2017) and is left unformalized.
