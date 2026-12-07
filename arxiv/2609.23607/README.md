# Circular $s$-Choice Parking Functions (`arXiv:2609.23607`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Circular $s$-choice parking functions: an exact closed formula via rotational symmetry* under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Increment-Class Count for `(m, d, s) = (5, 1, 4)` in Section 4 Table

- **Source location**: `ARXIV_Papier3.tex` (`arXiv:2609.23607`), Section 4, Remark `\label{rem:verif}`, line 136 (`(5,1,4)` row of the numerical verification table).
- **Note**: The table prints `1` in the `classes (\kappa)` column for `(m, d, s) = (5, 1, 4)` (`n = m - 1 = 4`). By Section 4, the number of admissible increment matrices is $\binom{m - sd + s - 1}{s - 1}^n$, which evaluates for $(m, d, s, n) = (5, 1, 4, 4)$ to
  $$\binom{5 - 4\cdot 1 + 4 - 1}{4 - 1}^4 = \binom{4}{3}^4 = 4^4 = 256.$$
  Correspondingly, the four admissible increment vectors $(k_1, k_2, k_3)$ per car are $(1, 1, 1)$, $(2, 1, 1)$, $(1, 2, 1)$, and $(1, 1, 2)$, and the total empty-spot count $32\,000$ in the preceding column factors as $256 \times 5^{4 - 1} = 256 \times 125 = 32\,000$.
- **Lean counterexample**: `Papers.arxiv_2609_23607.rem_verif_row9_counterexample` in [`Verification.lean`](Papers/arxiv_2609_23607/Verification.lean) proves `(circularIncrementMatrices 5 4 4 1).card ≠ 1` and exhibits two distinct admissible increment matrices `row9ConstOne` (`![1, 1, 1]` for all four cars) and `row9ConstTwoOneOne` (`![2, 1, 1]` for all four cars) in `circularIncrementMatrices 5 4 4 1`.
- **Formalized statement**: `Papers.arxiv_2609_23607.rem_verif_row9_repaired` and `Papers.arxiv_2609_23607.rem_verif_row9` in [`Verification.lean`](Papers/arxiv_2609_23607/Verification.lean) prove `(circularIncrementMatrices 5 4 4 1).card = 256` alongside the matching tuple count `20`, overall empty-spot fiber count `32000`, and per-class fiber count `125`.

## Source & Attribution

- **Title**: *Circular $s$-choice parking functions: an exact closed formula via rotational symmetry*
- **Author(s)**: Asma Recioui, Hacène Belbachir, Abdelhakim AitZai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.23607 (`arXiv:2609.23607v1`, staged from `ARXIV_Papier3.tex`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, lemmas, theorems, corollaries, remarks, and table entries from Sections 2–4 of `ARXIV_Papier3.tex` (`arXiv:2609.23607`) are formalized inside `namespace Papers.arxiv_2609_23607` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 5 states three open problems for future research and contains no proved mathematical claims.

For the two-choice specialization (`Corollary 1`, $s = 2$, $m = n + 1$), the hypothesis $2d \le n + 1$ is inherited from Theorem 1 ($m \ge sd$), and the expression $n - 2d + 2$ is written as `n + 2 - 2 * d` over `ℕ` (`card_circularPreferences_two_choices`) to avoid truncating `ℕ`-subtraction at $2d = n + 1$ (e.g. `n = 1, d = 1` or `n = 3, d = 2`). One numerical table discrepancy in Section 4 (`Remark 2`, row `(5, 1, 4)`) is documented with a Lean counterexample and repaired count in `## Formalization Notes`.

## Module Mapping

| Source Section / Item | Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable Kaplansky / circular-gap tuple library | [`PaperLib.Combinatorics.Enumerative.Kaplansky`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/Kaplansky.lean) | `Combinatorics.circularGapIncrements`, `Combinatorics.circularGapTuple`, `Combinatorics.circularGapTuples`, `SimpleGraph.ncard_isNDistIndepSet_cycleGraph` |
| Section 2 (`Definition 1`, Eq. (1), `Definition 2`) | [`CircularModel.lean`](Papers/arxiv_2609_23607/CircularModel.lean) | `IsAdmissibleTuple`, `card_admissibleTuples`, `circularPreferences`, `card_circularPreferences_of_le`, `parkStep`, `occupiedSet`, `emptySpot` |
| Section 3 (`Lemma 1`, `Theorem 1`, `Corollary 1`, Remark) | [`ClosedFormula.lean`](Papers/arxiv_2609_23607/ClosedFormula.lean) | `rotateSpot`, `rotatePref`, `emptySpot_rotatePref`, `card_circularPreferences_emptySpot_eq`, `card_circularPreferences_two_choices`, `card_circularPreferences_two_choices_d1_eq_parkingFunctions` |
| Section 4 (`Theorem 2`, `Corollary 2`, Kaplansky Remark) | [`RefinedEquidistribution.lean`](Papers/arxiv_2609_23607/RefinedEquidistribution.lean) | `circularIncrementMatrices`, `incrementClass`, `card_incrementClass`, `card_incrementClass_emptySpot_eq`, `card_circularPreferences_emptySpot_eq_of_refined`, `card_circularGapTuples_eq_mul_ncard_indepSet` |
| Section 4 (`Remark 2` table & sweep witnesses) | [`Verification.lean`](Papers/arxiv_2609_23607/Verification.lean) | `rem_verif_row1`–`rem_verif_row9`, `rem_verif_row9_counterexample`, `rem_verif_row9_repaired`, `parking_example_3_2_2_1`, `parking_sweep_4_3_2_1` |
| Paper entry point | [`Papers/arxiv_2609_23607.lean`](Papers/arxiv_2609_23607/) | Re-exports all four paper modules under `Papers.arxiv_2609_23607` |
