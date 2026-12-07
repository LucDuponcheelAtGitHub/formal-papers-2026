# Formalization of *"The n-queens solution count Q(n) is divisible by 4"* (`arXiv:2601.05856`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The n-queens solution count Q(n) is divisible by 4*
- **Author(s)**: Hugo Nielsen
- **Copyright**: Copyright © 2026 Hugo Nielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05856 (`arXiv:2601.05856v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This directory contains a complete Lean 4 formalization of every definition, lemma, proposition,
theorem, and proof in `Qn_div_4.tex` (`arXiv:2601.05856`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2601_05856` and build directly on the canonical
chessboard carrier `Combinatorics.Chessboard.squareBoard` / `queenAdj` / `queenGraph`
(`PaperLib.Combinatorics.Chessboard.Basic`) and Mathlib's `DihedralGroup 4` and orbit-stabilizer
theorem (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`).

In the source paper, $\mathbb{N} = \{1, 2, 3, \dots\}$ denotes the positive integers (matching the
notation $[N] = \{1, \dots, N\}$ and the abstract statement $n \ge 6$); accordingly, Theorem 1 is
formalized for all `n : ℕ` with `1 ≤ n` and `n ≠ 1`, `n ≠ 4`, `n ≠ 5` (together with the
exact evaluations `queenCount 0 = 1`, `queenCount 1 = 1`, `queenCount 2 = 0`, `queenCount 3 = 0`,
`queenCount 4 = 2`, and `queenCount 5 = 10` demonstrating sharpness of the exclusions).

## Section-to-Module Mapping

| Source item (`Qn_div_4.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2.1: grid, lines, configurations, completions, $Q(n)$ | `Defs.lean` | `boardGrid`, `rowLine`, `colLine`, `diagMinus`, `diagPlus`, `IsNQueensConfig`, `IsCompletion`, `queenCount`, `isNQueensConfig_iff_isIndepSet_queenGraph` |
| Section 2.2: $D_4$ action, symmetry classes $F_r, F_{r^2 \setminus r}, F_e$ | `Symmetry.lean` | `rotSymm`, `reflSymm`, `boardSymmCell`, `boardSymm`, `instMulActionDihedralGroupNQueensConfig`, `fixedR`, `fixedR2Only`, `fixedIdOnly` |
| Small boards ($n \le 5$), Figure 2, and $n = 6, 12$ witnesses | `SmallBoards.lean` | `nQueensConfigs_two`, `nQueensConfigs_three`, `nQueensConfigs_four`, `queenCount_five`, `fig2RSymmetricFive_mem_fixedR`, `fig2AsymmetricFive_mem_fixedIdOnly`, `configSix_mem_fixedR2Only`, `configTwelveR_mem_fixedR` |
| Lemma  | `Decomposition.lean` | `no_reflection_fixed` |
| Proposition  | `Decomposition.lean` | `even_queenCount` |
| Equation  | `Decomposition.lean` | `queenCount_eq_sum_fixed` |
| Theorem  | `Decomposition.lean` | `queenCount_decomposition`, `queenCount_decomposition_canonical` |
| Lemma  | `RotOrbits.lean` | `queenCount_mod_four_eq_zero_of_mod_two_or_three`, `four_dvd_queenCount_of_mod_two_or_three` |
| Section 3: $U_\ell$, $Q_r^{(\ell)}$, $D^{(\ell)}$,  | `Divisibility.lean` | `borderConfig`, `rSymmCompletions`, `borderComplements`, `card_fixedR_eq_sum_rSymmCompletions`, `card_borderComplements_eq` |
| Lemma  & Figure 3 line pairing | `Divisibility.lean` | `reflSymm_preserves_attack_borderConfig`, `even_card_borderComplements` |
| Equation  | `Divisibility.lean` | `card_fixedR_eq_two_mul_sum_borderComplements`, `four_dvd_card_fixedR` |
| Theorem  | `Divisibility.lean` | `queenCount_mod_four_eq_zero`, `four_dvd_queenCount`, `four_dvd_queenCount_of_six_le` |
| Umbrella re-export | `Papers/arxiv_2601_05856.lean` | Re-exports all six modules |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s via scoped `lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module`.
