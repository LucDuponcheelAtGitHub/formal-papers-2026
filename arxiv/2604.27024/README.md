# Finite-Horizon First-Order Rank Profiles of Regular Languages

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Finite-Horizon First-Order Rank Profiles of Regular Languages*
by Madina Bazarova and Faruk Alpay (`arXiv:2604.27024`).

## Source & Attribution

- **Title**: *Finite-Horizon First-Order Rank Profiles of Regular Languages*
- **Author(s)**: Madina Bazarova, Faruk Alpay
- **Copyright**: Copyright © 2026 Madina Bazarova, Faruk Alpay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27024 (`arXiv:2604.27024v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a formal language $L \subseteq \Sigma^\ast$ over a finite alphabet $\Sigma$, the finite-horizon
first-order rank profile $\rho_L(n)$ is the smallest quantifier rank $q$ such that rank-$q$
$\mathrm{FO}[<]$ equivalence $\equiv_q$ separates $L \cap \Sigma^{\le n}$ from
$\Sigma^{\le n} \setminus L$ (equivalently, the smallest quantifier rank of an $\mathrm{FO}[<]$
sentence classifying $L$ on words of length at most $n$).

This formalization covers every definition, fact, lemma, proposition, theorem, corollary, remark,
and inline quantitative result in `arXiv:2604.27024` (note that Problems 9.1, 9.2, and 9.3 in
Section 9 are open research questions rather than proved claims; all accompanying definitions and
proved statements from Sections 9.1–9.3 are formalized).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_27024.RankEquiv` | Rank-$q$ equivalence $\equiv_q$, Hintikka characteristic sentences (Fact 2.1), compositional congruence $T_q(\Sigma)$ (Lemma 2.2), finite linear orders (Fact 2.3), block-power and contexted-power lemmas (Lemma 6.1, Corollary 6.2). |
| `Papers.arxiv_2604_27024.ExactWord` | Logarithmic-rank distance, exact-length, exact-word, and horizon-classifier formulas (Lemmas 4.1–4.3), horizon word counts (Remark 4.5), and formula-tree size bounds (Section 9.1). |
| `Papers.arxiv_2604_27024.RankProfile` | Rank profile $\rho_L(n)$ (Definition 3.1, Propositions 3.2–3.3), automaton defect characterization (Section 3.1), universal upper bound (Theorem 4.4), boundedness vs. $\mathrm{FO}[<]$-definability (Theorem 5.1), separator profiles (Definition 5.2, Theorem 5.3), and rank-size / fragment / separator-defect profiles (Sections 9.1–9.3). |
| `Papers.arxiv_2604_27024.StarFreeBlocks` | Star-free closure, character erasure, block-decoding preservation, and monoid power fibers supporting Schützenberger's theorem. |
| `Papers.arxiv_2604_27024.Schutzenberger` | Aperiodic monoids and an unconditional proof of the Schützenberger–McNaughton–Papert theorem (Section 2.2). |
| `Papers.arxiv_2604_27024.AperiodicityGap` | Syntactic cycle extraction (Lemma 7.1), cycle lower bound (Lemma 7.2), regular aperiodicity gap dichotomy (Theorem 7.3, Corollary 7.4), quantitative syntactic witness bounds (Section 7.1), unary regular languages and explicit examples (Section 8, Proposition 8.1, Corollary 8.2), Pareto rank lower bound (Section 9.1), and concrete non-vacuity witnesses. |
| `Papers.arxiv_2604_27024` | Root module re-exporting all submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2604_27024`.

| Paper reference | Lean declaration(s) |
| :--- | :--- |
| Section 2.1 ($\equiv_q$) | `foEquiv`, `foEquiv_iff`, `foEquiv_iff_wordDuplicatorWins`, `foEquiv_iff_wordRankType_eq` |
| Fact 2.1 (`fact:types`) | `rankCharSentence`, `quantifierRank_rankCharSentence_le`, `mem_language_rankCharSentence_iff`, `exists_rankCharSentence` |
| Lemma 2.2 (`lem:composition`) | `foEquiv_append`, `foEquivCon`, `finite_foEquivCon_quotient` |
| Fact 2.3 (`fact:linearorders`) | `linearOrder_realize_iff_of_two_pow_le`, `foEquiv_replicate_of_two_pow_le` |
| Section 2.2 (Schützenberger–McNaughton–Papert) | `IsAperiodic`, `isAperiodic_iff_subgroups_trivial`, `isStarFree_preimage_of_isAperiodic`, `foDefinable_iff_isAperiodic_syntacticMonoid`, `isStarFree_iff_isAperiodic_syntacticMonoid` |
| Definition 3.1 (`def:rank-profile`) | `foDistance`, `rankProfile`, `rankProfile_le_iff`, `rankProfile_mono`, `rankProfile_compl` |
| Proposition 3.2 (`prop:profile-sup`) | `rankProfile_eq_sSup_foDistance` |
| Proposition 3.3 (`prop:saturation`) | `rankProfile_le_tfae`, `rankProfile_le_iff_saturated`, `rankProfile_le_iff_exists_sentence` |
| Section 3.1 (automaton defect) | `automatonDefect`, `rankProfile_eq_sInf_automatonDefect_empty`, `rankProfile_le_iff_ker_subset` |
| Lemma 4.1 (`lem:dist`) | `distFormula`, `realize_distFormula`, `quantifierRank_distFormula_zero`, `quantifierRank_distFormula_le` |
| Lemma 4.2 (`lem:exact-length`) | `exactLengthSentence`, `mem_language_exactLengthSentence_iff`, `quantifierRank_exactLengthSentence_zero`, `quantifierRank_exactLengthSentence_le` |
| Lemma 4.3 (`lem:exact-word`) | `exactWordSentence`, `mem_language_exactWordSentence_iff`, `quantifierRank_exactWordSentence_nil`, `quantifierRank_exactWordSentence_le` |
| Theorem 4.4 (`thm:upper`) | `rankProfile_le_clog_add_four`, `rankProfile_le_ceil_logb_add_four` |
| Remark 4.5 (`rem:rank-versus-size`) | `card_words_le_eq_sum`, `card_words_le_of_card_eq_one`, `card_words_le_of_two_le_card` |
| Theorem 5.1 (`thm:bounded`) | `iSup_rankProfile_eq_iInf_quantifierRank`, `iSup_rankProfile_lt_top_iff_foDefinable`, `exists_bound_rankProfile_iff_foDefinable` |
| Definition 5.2 (`def:separator-profile`) | `separatorProfile`, `separatorProfile_le_iff`, `separatorProfile_mono`, `separatorProfile_compl_eq_rankProfile` |
| Theorem 5.3 (`thm:separator`) | `FOSeparable`, `iSup_separatorProfile_eq_iInf_quantifierRank`, `iSup_separatorProfile_lt_top_iff_foSeparable` |
| Lemma 6.1 (`lem:block-power`) | `wordPow`, `wordDuplicatorWins_wordPow_of_two_pow_le`, `foEquiv_wordPow_of_two_pow_le` |
| Corollary 6.2 (`cor:context-power`) | `foEquiv_context_wordPow_of_two_pow_le` |
| Lemma 7.1 (`lem:syntactic-extraction`) | `exists_syntactic_cycle_of_not_isAperiodic` |
| Lemma 7.2 (`lem:cycle-lower`) | `IsResidueNonconstant`, `log_le_rankProfile_of_cycle`, `natFloor_logb_le_rankProfile_of_cycle` |
| Theorem 7.3 (`thm:aperiodicity-gap`) | `aperiodicity_gap` |
| Corollary 7.4 (`cor:no-intermediate`) | `no_intermediate_regular_rank_growth` |
| Section 7.1 (quantitative witnesses) | `SyntacticWitness`, `syntacticWitnessSet`, `witnessLowerBound`, `witnessLowerBound_le_rankProfile`, `sSup_witnessLowerBound_le_rankProfile`, `witnessLowerBound_asymptotic` |
| Section 8 (ultimate periodicity) | `isUltimatelyPeriodic_of_isRegular_unary` |
| Proposition 8.1 (`prop:unary-fo`) | `unary_foDefinable_iff_finite_or_cofinite` |
| Corollary 8.2 (`cor:unary-dichotomy`) | `unary_regular_dichotomy` |
| Section 8 (explicit unary families) | `modLang`, `modLang_rankProfile_bounds`, `evenLang`, `evenLang_rankProfile_bounds`, `thresholdLang`, `thresholdLang_rankProfile_le_clog`, `iSup_thresholdLang_rankProfile_le` |
| Section 9.1 (rank-size Pareto profiles) | `formulaSize`, `formulaSize_distFormula_le`, `formulaSize_exactWordSentence_le`, `formulaSize_horizonClassifierSentence_le_exp`, `rankSizeFeasible`, `sizeProfile`, `paretoFrontier`, `rankProfile_eq_sInf_rankSizeFeasible`, `horizonClassifier_mem_rankSizeFeasible`, `pareto_rank_lower_bound_of_not_isStarFree` |
| Section 9.2 (fragment profiles) | `fragmentEquiv`, `fragmentProfileSem`, `fragmentProfileSyn`, `fragmentProfileBool`, `fragmentProfiles_eq_rankProfile_univ` |
| Section 9.3 (separator defects) | `separatorDefect`, `separatorProfile_eq_sInf_separatorDefect_empty`, `exists_foEquiv_of_separatorProfile_unbounded` |

## Upstream Libraries Reused

This formalization builds directly on canonical carriers from `Mathlib`, `Cslib`, and
`CslibFrontier`:

- `Cslib.Logic.WordMSO` (`wordLanguage`, `wordStructure`, `WordFO.language`, `FODefinable`,
  `WordDuplicatorWins`, `wordRankType`, `wordCon`, `wordCon.finite_quotient`),
- `Cslib.Logic.FO` (`quantifierRank`, `hintikka`, `duplicatorWins_iff_forall_sentence`,
  `FiniteLinearOrder.duplicatorWins_iff_card`, `FiniteLinearOrder.realize_iff_of_two_pow_le_card`),
- `Cslib.Language.IsStarFree` (`StarFreeExpression`, `IsStarFree`),
- `Cslib.Computability.Languages.SyntacticMonoid` (`Language.SyntacticMonoid`,
  `Language.homSyntacticMonoid`, `Language.IsRegular.iff_finite_syntacticMonoid`,
  `Language.IsRegular.of_finite_monoid`),
- `CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert`
  (`Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`).

## Verification

Verified with:

```bash
lake build
lake exe module-system Papers.arxiv_2604_27024
lake exe axioms --module Papers.arxiv_2604_27024
lake exe runLinter --no-build
```
