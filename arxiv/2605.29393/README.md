# Unifying Semantic Path Order and Weighted Path Order (`arXiv:2605.29393`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Teppei Saito and Nao Hirokawa, *Unifying Semantic Path Order
and Weighted Path Order* (`arXiv:2605.29393`), verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Unifying Semantic Path Order and Weighted Path Order*
- **Author(s)**: Teppei Saito, Nao Hirokawa
- **Copyright**: \Copyright{Teppei Saito and Nao Hirokawa}
- **Source**: https://arxiv.org/abs/2605.29393 (`arXiv:2605.29393v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, theorems, propositions, corollaries, and concrete
examples in Sections 2 and 3 of `arXiv:2605.29393` (Section 3's concluding experimental
evaluation on TPDB 11.5 is empirical and outside the mathematical claims).

First-order terms and term-algebra semantics reuse Mathlib's `FirstOrder.Language.Term` and
`FirstOrder.Language.Term.realize` (`Mathlib.ModelTheory.Syntax`, `Mathlib.ModelTheory.Semantics`),
list lexicographic comparisons reuse `List.Lex` (`Mathlib.Data.List.Lex`), and termination /
strong normalization reuse Cslib's `Relation.Terminating` and `Relation.SN`
(`Cslib.Foundations.Relation.Termination`).

Wherever the source paper globally assumes a finite signature (`main.tex:272`), the reduction-order
and reduction-pair theorems are proved under the strictly weaker hypothesis `HasBoundedArity L`
(with `HasBoundedArity.of_finite` deriving it from `[Finite (Σ n, L.Functions n)]`), and
Proposition `prop:kbo-like-gwpo` is proved requiring only the subterm property of the strict
order `⊐_A`.

## Formalized Results

All public declarations live inside `namespace Papers.arxiv_2605_29393`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Reduction orders & TRS termination (`main.tex:213-216`) | `IsReductionOrder`, `terminating_iff_exists_reductionOrder` | `Defs` |
| Reduction triples & canonical examples (`main.tex:218-238`) | `IsReductionTriple`, `IsReductionPair.toReductionTriple`, `isReductionTriple_algebra`, `isReductionTriple_precedence`, `isReductionTriple_trivial` | `Defs` |
| Definition `def:gwpo` (`main.tex:243-267`) | `gwpo`, `gwpo_iff`, `mgwpo`, `mgwpo_iff` | `ReductionOrders` |
| Theorem `thm:mgwpo` (`main.tex:277-282`) | `isReductionOrder_mgwpo` | `ReductionOrders` |
| Example 1 (`main.tex:283-302`) | `ex1TRS`, `ex1_tripleA`, `ex1_tripleB`, `ex1_subtermA`, `ex1_oriented`, `ex1_terminating` | `Examples` |
| WPO & MSPO as MGWPO instances (`main.tex:304-314`) | `wpo`, `isReductionOrder_wpo`, `spo_eq_gwpo_trivial`, `mspo_eq_mgwpo_trivial` | `ReductionOrders` |
| Definition `def:spo` (`main.tex:316-337`) | `spo`, `spo_iff`, `mspo`, `mspo_iff` | `ReductionOrders` |
| Theorem `thm:mspo` (`main.tex:339-342`, citing BFR00) | `isReductionOrder_mspo` | `ReductionOrders` |
| Theorem `thm:mgwpo-mspo` (`main.tex:346-355`) | `gwpo_iff_spo_lexComb`, `mgwpo_eq_mspo_lexComb` | `ReductionOrders` |
| Proposition `prop:kbo-like-gwpo` (`main.tex:393-407`) | `gwpo_iff_kbo`, `gwpoKbo`, `gwpoKbo_iff`, `gwpo_eq_gwpoKbo` | `ReductionOrders` |
| Reduction pairs & Dependency Pairs (`main.tex:422-428`) | `IsReductionPair`, `dependencyPairs`, `terminating_of_dependencyPairs` | `Defs`, `DependencyPairs` |
| Partial statuses & simplicity (`main.tex:430-438, 478-483`) | `PartialStatus`, `PartialStatus.IsTotal`, `PartialStatus.IsSimple` | `Defs` |
| Definition `def:gwpo-reduction-pair` (`main.tex:440-476`) | `gwpoPairGe`, `gwpoPairGt`, `mgwpoPairGe`, `gwpoPairGe_iff`, `gwpoPairGt_iff` | `ReductionPairs` |
| Theorem `thm:gwpo-reduction-pair` (`main.tex:485-491`) | `isReductionPair_mgwpoPair` | `ReductionPairs` |
| Definition `def:spo-reduction-pair` (`main.tex:499-530`) | `spoPairGe`, `spoPairGt`, `mspoPairGe`, `spoPairGe_iff`, `spoPairGt_iff` | `ReductionPairs` |
| Corollary `cor:mspo-reduction-pair` (`main.tex:532-537`) | `isReductionPair_mspoPair` | `ReductionPairs` |
| Fresh-root algebra triple `t^!` (`main.tex:539-545`) | `algebraBangSqge`, `algebraBangSqgt`, `isReductionTriple_algebraBang` | `Defs` |
| Example `ex:spo` (`main.tex:547-583`) | `ex2TRS`, `ex2_dependencyPairs_eq`, `ex2_triple`, `ex2_trs_oriented`, `ex2_dp_oriented`, `ex2_terminating` | `Examples` |
| Theorem `thm:mgwpo-mspo2` (`main.tex:591-598`) | `mspoPairGe_le_mgwpoPairGe`, `spoPairGt_le_gwpoPairGt`, `mspoPairGe_eq_mgwpoPairGe_of_isTotal`, `spoPairGt_eq_gwpoPairGt_of_isTotal` | `ReductionPairs` |
| Example `ex:non-simulation` (`main.tex:602-616`) | `ex3_gwpo_ge`, `ex3_gwpo_gt`, `ex3_spo_not_ge`, `ex3_spo_not_gt`, `ex3_strict_inclusion` | `Examples` |

## Module Structure

- `Papers/arxiv_2605_29393.lean`: Root export module importing all submodules.
- `Papers/arxiv_2605_29393/Defs.lean`: Core rewriting, context, order-pair, reduction-triple,
  lexicographic-extension, partial-status, and canonical algebra/precedence definitions.
- `Papers/arxiv_2605_29393/ReductionOrders.lean`: Section 2 GWPO, MGWPO, SPO, MSPO, WPO,
  simulation, reduction-order proofs, and KBO-like characterization.
- `Papers/arxiv_2605_29393/ReductionPairs.lean`: Section 3 partial-status GWPO and SPO reduction
  pairs, reduction-pair theorems, and simulation/identity theorem.
- `Papers/arxiv_2605_29393/DependencyPairs.lean`: Marked signatures, dependency pairs `DP(R)`,
  and soundness of the dependency pair method.
- `Papers/arxiv_2605_29393/Examples.lean`: Formalizations of all three paper examples and
  non-vacuity witnesses.
