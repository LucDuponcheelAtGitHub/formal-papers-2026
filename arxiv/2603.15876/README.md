# A Non-Binary Method for Finding Interpolants: Theory and Practice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Adam Trybus, Karolina Rożko, and Tomasz Skura,
*A Non-Binary Method for Finding Interpolants: Theory and Practice* (`arXiv:2603.15876`).

## Source & Attribution

- **Title**: *A Non-Binary Method for Finding Interpolants: Theory and Practice*
- **Author(s)**: Adam Trybus, Karolina Rożko, Tomasz Skura
- **Copyright**: Copyright © 2026 Adam Trybus, Karolina Rożko, Tomasz Skura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15876 (`arXiv:2603.15876v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all theoretical results, refutation systems, normal-form conversions,
constructive interpolant-finding algorithms, and worked mathematical examples from
`arXiv:2603.15876` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building directly on upstream propositional logic carriers from `Cslib` and
`CslibFrontier`:

- `Cslib.Logic.PL.Proposition` (`Cslib.Logics.Propositional.Defs`) and
  `Cslib.Logic.PL.Proposition.eval` (`CslibFrontier.Logics.Propositional.Semantics`) for classical
  propositional formulas and Boolean valuations;
- `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`,
  `Cslib.Logic.PL.Term`, `Cslib.Logic.PL.DNF`, and `Cslib.Logic.PL.ClauseSet`
  (`CslibFrontier.Logics.Propositional.{CNF,DNF,ClauseSet.Basic}`) for literals, clauses,
  conjunctive and disjunctive normal forms, and finite clause sets.

**Scope notes:**

- All mathematical definitions and theorems in Sections 2, 4, 5, and 6.1 (including the clausal and
  normal-form refutation systems, properties ($\dagger$) and ($\ddag$), the Extended Interpolation
  Theorem, classical propositional Craig interpolation, total correctness of the Section 5 and
  Section 6.1 algorithms for arbitrary literal-selection strategies, the Footnote 6 simultaneous
  removal variant, and the worked examples from Sections 5 and 6) are formalized and verified
  without `sorry`.
- Following the paper's worked Example (`main.tex:329`, where the four-variable formula has rank
  `4`), `rank Z` counts the number of complementary literal pairs `{v, ¬v}` (equivalently,
  propositional variables `v`) occurring in opposite polarities in distinct clauses of `Z`.
- The empirical Python runtime benchmarks and regression plots in Section 6.2 (`main.tex:575-615`,
  Figures 1–3) are experimental measurements rather than mathematical theorems and are not
  formalized.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2603_15876`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2: Propositional validity, CNF/DNF equivalence (`main.tex:110-120`) | `PropValid`, `NormalForm`, `toCNF`, `toDNF`, `toNormalForm`, `sat_toCNF_iff`, `sat_toDNF_iff`, `propValid_iff_toCNFProp`, `propValid_iff_toDNFProp` |
| Section 4: Rank-`0` refutation axioms are non-valid (`main.tex:142, 170`) | `rank`, `exists_sat_of_rank_zero`, `empty_mem_of_rank_zero_of_clausalValid` |
| Section 4: Property ($\dagger$) (`main.tex:168`) | `clausalSplitLeft`, `clausalSplitRight`, `clausalValid_iff_split` |
| Section 4: Clausal refutation soundness & completeness (`main.tex:138-166`) | `ClausalRefutable`, `ClausalRefutable.not_clausalValid`, `clausalRefutable_of_not_clausalValid`, `clausalRefutable_iff_not_clausalValid` |
| Section 5: Normal-form refutation system & Property ($\ddag$) (`main.tex:176-211`) | `NormalForm.splitLeft`, `NormalForm.splitRight`, `normalFormValid_iff_split`, `NormalFormRefutable`, `normalFormRefutable_iff_not_valid`, `normalFormRefutable_iff_clausalRefutable` |
| Section 5: Disjoint-variable dichotomy (`main.tex:213`) | `clausalValid_lhs_or_dnfValid_rhs_of_disjoint` |
| Section 5: Three-branch interpolant combinator & inductive step (`main.tex:290-318`) | `combineInterpolant`, `exists_interpolant_of_rank_zero`, `isNormalFormInterpolant_combine` |
| Section 5: **Theorem (Extended Interpolation Theorem)** (`main.tex:221-224`) | `IsInterpolant`, `IsExtendedInterpolant`, `normalForm_interpolation`, `extended_interpolation`, `craig_interpolation`, `cnf_dnf_interpolation` |
| Section 5: Worked Example (`main.tex:324-337`) | `sec5Example`, `sec5Example_valid`, `sec5Example_rank`, `sec5Example_splitLeft_p`, `sec5Example_splitRight_p`, `sec5Example_G1_interpolant`, `sec5Example_G2_interpolant`, `sec5Example_interpolant` |
| Section 6.1: Constructive procedures & total correctness (`main.tex:454-484, 551-568`) | `SplitSelector`, `isClausalValidBool`, `findInterpolantWith`, `algoInterpolantWith`, `isNormalFormInterpolant_findInterpolantWith`, `isNormalFormInterpolant_algoInterpolantWith`, `isInterpolant_findInterpolantOfProp`, `not_lhs_empty_and_rhs_empty_of_valid` |
| Section 6.1: Footnote 6 simultaneous literal removal (`main.tex:533-549`) | `rawClausalSplitLeft`, `NormalForm.rawSplitLeft`, `rawClausalValid_iff_split`, `normalFormValid_iff_rawSplit`, `isNormalFormInterpolant_combine_raw`, `footnote6Example_interpolant` |
| Section 6.1: Single-variable & D'Silva et al. examples (`main.tex:551-570`) | `sec6SingleVarExample_algo_eq`, `sec6SingleVarExample_equiv_p`, `dsilvaExample_valid`, `dsilvaExample_two_step_interpolant` |

## Module Structure

- `Papers/arxiv_2603_15876.lean` — root export module.
- `Papers/arxiv_2603_15876/Defs.lean` — formula validity, variable sets, literal/clause-set
  complementation, normal forms, rank, literal-pair splitting, Properties ($\dagger$) and
  ($\ddag$), and rank-`0` satisfiability.
- `Papers/arxiv_2603_15876/Refutation.lean` — clausal and normal-form refutation calculi with
  soundness, completeness, and equivalence.
- `Papers/arxiv_2603_15876/NormalForms.lean` — variable-preserving CNF and DNF conversions for
  arbitrary propositions.
- `Papers/arxiv_2603_15876/Interpolation.lean` — interpolant predicates, disjoint-variable
  dichotomy, three-branch combinator, normal-form interpolation, Extended Interpolation Theorem,
  classical Craig interpolation, and the `CNF`/`DNF` bridge.
- `Papers/arxiv_2603_15876/Algorithm.lean` — computable Section 5 and Section 6 interpolant-finding
  procedures parameterized over arbitrary literal selectors, computable tautology testing, and the
  Footnote 6 simultaneous-removal variant.
- `Papers/arxiv_2603_15876/Examples.lean` — formal verifications of all worked examples from
  Sections 5 and 6 plus intended-domain witnesses over `ℕ`.
