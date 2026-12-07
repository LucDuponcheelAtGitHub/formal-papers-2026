# A Divisibility Theorem for Odd $J$-Characteristics of Two-Level Designs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pieter Thijs Eendebak, *"A divisibility theorem for odd
$J$-characteristics of two-level designs"* (`arXiv:2607.09478v1` / `arXiv:2607.09478v1`).

## Formalization Notes

Source: Pieter Thijs Eendebak, *"A divisibility theorem for odd $J$-characteristics of two-level
designs"*, `arXiv:2607.09478v1` (`arXiv:2607.09478v1`, 2026).

None.

## Source & Attribution

- **Title**: *A divisibility theorem for odd $J$-characteristics of two-level designs*
- **Author(s)**: Pieter Thijs Eendebak
- **Copyright**: Copyright © 2026 Pieter Thijs Eendebak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09478 (`arXiv:2607.09478v1` / `arXiv:2607.09478v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries of the compiled
source `divisibility_arxiv.tex` (`arXiv:2607.09478v1`) are formalized in
`namespace Papers.arxiv_2607_09478` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses.

### Carriers

- Two-level factor values $\{-1, +1\}$ are modeled by the multiplicative group of integer units
  `ℤˣ`, runs on $n$ factors by `Fin n → ℤˣ` (and on general finite index sets $\iota$ by
  `ι → ℤˣ`), and $N$-run two-level designs on $n$ factors by multisets `Multiset (Fin n → ℤˣ)`
  with row-multiplicity vector `rowMultiplicity : Multiset (Fin n → ℤˣ) → (Fin n → ℤˣ) → ℤ`.

## Module Map & Source Correspondence

| Module | Paper section(s) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_09478/Defs.lean` | §1 Introduction, §2 Preliminaries (`eq:jchar-intro`, `eq:chi-jc`, Lemma `lem:orth`, Lemma `lem:inv`) | `walshChar`, `walshCharHom`, `jChar`, `designJChar`, `designAbsJChar`, `VanishesAtOrder`, `HasStrength`, `IsEvenOddDesign`, `rowMultiplicity`, `jChar_rowMultiplicity`, `abs_jChar_le_sum`, `abs_designJChar_le_card`, `walshChar_orthogonality`, `walshChar_inversion` |
| `Papers/arxiv_2607_09478/Divisibility.lean` | §3 Divisibility theorem (`thm:divis`, `eq:key`, Corollary `cor:runbound`), §4 Projection & main corollary (`eq:projdef`, Lemma `lem:proj`, Corollary `cor:main`) | `two_pow_pred_mul_sub_neg_eq`, `divisibility_top_odd_jChar`, `abs_top_odd_jChar_ge_two_pow_pred`, `sum_ge_two_pow_pred_of_nonneg`, `project`, `jChar_project_subtype`, `minOddOrder`, `run_bound_of_strength_three`, `not_exists_strength_three_of_lt_256`, `not_exists_strength_three_56_or_64`, `not_exists_evenOddDesign_56_or_64` |
| `Papers/arxiv_2607_09478/Sharpness.lean` | §5 Sharpness (Proposition `prop:sharp` and $q = 7$ sharpness) | `evenWeightHalfFraction`, `evenWeightDesign`, `card_evenWeightHalfFraction`, `designJChar_evenWeightDesign_univ`, `designJChar_evenWeightDesign_eq_zero`, `evenWeightDesign_sharp`, `evenWeightDesign_seven`, `evenWeightDesign_nine_attains_bound`, `exists_evenOddDesign_vanishes_five_seven` |
| `Papers/arxiv_2607_09478.lean` | Umbrella | Re-exports `Defs`, `Divisibility`, and `Sharpness` |
