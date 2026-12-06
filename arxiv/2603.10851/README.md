# New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$

Lean 4 formalization of Luis Boza, *"New Upper Bounds for the Classical Ramsey Numbers
$R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$"*, `arXiv:2603.10851v1` (`math.CO`, 2026).

## Formalization Notes

No mathematical statement discrepancies or hypothesis repairs were required for any numbered
lemma or theorem in Luis Boza, *"New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$,
$R(3,4,5)$ and $R(3,3,6)$"*, `arXiv:2603.10851v1` (`UpperBoundsClassicalRamsey.tex`). Every
numbered result (`\label{or}`, `\label{ti}`, `\label{lem}`, and `\label{t1}`–`\label{t4}`) holds as stated under the standing Section 1 assumption
$k_1, \dots, k_r \ge 2$ (line 82).

## Source & Attribution

- **Title**: *New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$*
- **Author(s)**: Luis Boza
- **Copyright**: Copyright © 2026 Luis Boza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10851 (`arXiv:2603.10851v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, and theorems in `UpperBoundsClassicalRamsey.tex` (`arXiv:2603.10851v1`) are formalized in `Papers/arxiv_2603_10851/`:

- `Papers.arxiv_2603_10851.Basic` and `Papers.arxiv_2603_10851.MainCriterion`: the Greenwood–Gleason sum bound `ramseySumBound`, neighborhood color pullbacks, Lemma `\label{ti}` (regularity and color-class edge counts on $P(k) - 1$ vertices), Theorem `\label{or}` ($R(k) \le P(k)$ and the even-parity strict refinement), monochromatic triangle double counting, Theorem `\label{lem}` (the general modulo-three improvement criterion), and concrete non-vacuity checks on `![2, 3, 6]` and `![3, 6]` (alongside supporting textbook bounds in `PaperLib.Combinatorics.Ramsey.ExactValues` and `PaperLib.Combinatorics.Ramsey.TriangleSixBound`).
- `Papers.arxiv_2603_10851.SmallApplications` and `Papers.arxiv_2603_10851.ElevenColorBound`: Theorems `\label{t1}`–`\label{t4}` and their intermediate upper-bound chains (`R(3,4,4) ≤ 77`, `R(3,3,5) ≤ 57`, `R_5(3)`–`R_{11}(3)`, and `R(3^3, 4)`–`R(3^9, 4)`), using the literature small-order bounds in `PaperLib.Combinatorics.Ramsey.ExactBoundsPillars`.
- The closing remark at lines 266–267 of the preprint ("any further improvement obtained from Theorem \ref{lem} is a consequence of Theorems \ref{t1}--\ref{t4}") is an informal survey remark rather than a numbered theorem/lemma environment and is not formalized separately.

## Module Inventory & Source Correspondence

| Source reference (`UpperBoundsClassicalRamsey.tex`) | Lean module / declaration(s) |
|:--- |:--- |
| Section 1, lines 88–92: $P(k_1, \dots, k_r)$ | `Papers.arxiv_2603_10851.Basic`: `ramseySumBound` |
| Section 1, Theorem `\label{or}` (lines 94–97, 150–152) | `Papers.arxiv_2603_10851.Basic`: `multicolorCliqueRamsey_le_ramseySumBound`, `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even`, `multicolorCliqueRamsey_lt_ramseySumBound_of_even` |
| Section 1, Lemma `\label{ti}` (lines 114–148) | `Papers.arxiv_2603_10851.Basic`: `degree_labelGraph_le`, `degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one`, `two_mul_card_edgeFinset_labelGraph_eq_of_card_eq`, `card_edgeFinset_labelGraph_eq_div_two_of_card_eq` |
| Section 2, Theorem `\label{lem}` (lines 160–192) | `Papers.arxiv_2603_10851.MainCriterion`: `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three`, `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three_at`, `multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three` |
| Section 2, Theorem `\label{t1}` (lines 196–205) | `Papers.arxiv_2603_10851.SmallApplications`: `multicolorCliqueRamsey_four_four_four_le`, `multicolorCliqueRamsey_vec_four_four_four_le` ($R_3(4) \le 229$) |
| Section 2, Theorem `\label{t2}` (lines 207–219) | `Papers.arxiv_2603_10851.SmallApplications`: `multicolorCliqueRamsey_three_four_five_le` ($R(3,4,5) \le 157$) |
| Section 2, Theorem `\label{t3}` (lines 221–233) | `Papers.arxiv_2603_10851.SmallApplications`: `multicolorCliqueRamsey_three_three_six_le` ($R(3,3,6) \le 91$) |
| Section 2, Theorem `\label{t4}` (lines 235–264) | `Papers.arxiv_2603_10851.ElevenColorBound`: `multicolorCliqueRamsey_ten_three_four_le`, `multicolorCliqueRamsey_vec_ten_three_four_le` ($R(3^{10}, 4) \le 608152553$) |

## Building

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
