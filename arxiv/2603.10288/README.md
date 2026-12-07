# Version-Robust Methods for Identifying Minimal Sufficient Statistics (`arXiv:2603.10288v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Version-Robust Methods for Identifying Minimal Sufficient Statistics*
- **Author(s)**: Rafael Oliveira Cavalcante, Alexandre Galvão Patriota
- **Copyright**: Copyright © 2026 Rafael Oliveira Cavalcante, Alexandre Galvão Patriota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10288 (`arXiv:2603.10288v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, counterexample, preliminary lemma/proposition/corollary, minimal-sufficiency method, and worked example in `Cavalcante-Patriota.tex` (`arXiv:2603.10288v2`). All declarations reside in `namespace Papers.arxiv_2603_10288` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_10288.lean` | Umbrella module re-exporting all submodules below. |
| `Papers/arxiv_2603_10288/Defs.lean` | Appendix A definitions (Definitions A.1–A.6), sufficiency & minimal sufficiency for sub-`σ`-algebras and statistics, dominance/equivalence, `propLocus`, `propLocusUniv`, `tvDistModel`, `tvTopology`, and `initTop`. |
| `Papers/arxiv_2603_10288/SufficiencyInfra.lean` | Halmos–Savage countable reductions, density sufficiency (`isSufficientSigma_iff_exists_isDensity`), Heyer monotonicity, Neyman–Fisher factorization, a.e. invariance of sufficiency/minimal sufficiency, and order statistics (`orderStats`, `minOrderStat`, `maxOrderStat`). |
| `Papers/arxiv_2603_10288/Counterexamples.lean` | Sections 1–2 counterexamples (Counterexamples 2.1, 2.2, and the equivalent-probability refinement) refuting Criteria 1.1 and 1.2. |
| `Papers/arxiv_2603_10288/Preliminaries.lean` | Section 4 preliminaries: Propositions 4.1–4.9 (`prop_4_1`–`prop_4_9`), Corollary 4.1 (`cor_4_1`), and Doob–Dynkin results (`doob_lemma`, `lemma_doob`, `cor_doob`). |
| `Papers/arxiv_2603_10288/Methods.lean` | Sections 3–4 main theorems: Lemma 4.2 (`lemma_4_1`), Corollary 4.3 (`cor_4_2`), Method 3.1 (`meth_3_1`), Lemma 4.3 (`lemma_4_2`), Sato's Method 3.2 (`meth_3_2`), and Exponential-Family Method 3.3 (`meth_3_3`). |
| `Papers/arxiv_2603_10288/ExamplesMethod31.lean` | Section 3 Method 3.1 applications: Examples 3.1–3.4 and Example 3.5 (2D null-locus modification). |
| `Papers/arxiv_2603_10288/ExamplesSatoExp.lean` | Section 3 applications of Methods 3.2 and 3.3: Example 3.6 (Cauchy location order statistics) and Example 3.7 (curved normal `N(θ, k θ^2)`). |

## Source-to-Lean Correspondence

| Source Reference (`Cavalcante-Patriota.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_10288`) |
|:--- |:--- |
| Definition A.1 (Statistical model) | `IsStatisticalModel`, `iidSampleLaw` (`Defs.lean`) |
| Definition A.2 (Sufficient and minimal sufficient statistic) | `IsSufficientSigma`, `nullSets`, `nullAugment`, `IsMinimalSufficientSigma`, `IsSufficientStat`, `IsMinimalSufficientStat` (`Defs.lean`) |
| Definition A.3 (Standard Borel space) | `StandardBorelSpace`, `standardBorelSpace_iff_exists_complete_separable_metricSpace` (`Defs.lean`) |
| Definition A.4 (Countably generated measurable space) | `MeasurableSpace.CountablyGenerated`, `countablyGenerated_iff_exists_countable_measurableSet` (`Defs.lean`) |
| Definition A.5 (Separable measurable space) | `SeparableMeasurableSpace` (`Defs.lean`) |
| Definition A.6 (Analytic Borel space) | `AnalyticBorelSpace` (`Defs.lean`) |
| Criterion 1.1 & Counterexample 2.1 | `counterexample_crit_1` (`Counterexamples.lean`) |
| Criterion 1.2 & Counterexample 2.2 | `counterexample_crit_2`, `counterexample_crit_2_equiv_prob` (`Counterexamples.lean`) |
| Method 3.1 | `meth_3_1` (`Methods.lean`) |
| Example 3.1 (Symmetric densities) | `isSufficientStat_absOrderStats`, `isMinimalSufficientStat_absOrderStats` (`ExamplesMethod31.lean`) |
| Example 3.2 (Lower truncation model) | `isMinimalSufficientStat_minOrderStat_trunc` (`ExamplesMethod31.lean`) |
| Example 3.3 (Shifted half-normal model) | `isMinimalSufficientStat_halfNormalStat` (`ExamplesMethod31.lean`) |
| Example 3.4 (Triangular simplex model) | `isMinimalSufficientStat_simplexMaxSumStat` (`ExamplesMethod31.lean`) |
| Example 3.5 (2D null-locus modification) | `radialSumSq_fails_meth_3_1_hypothesis`, `isMinimalSufficientStat_radialSumSqMod`, `isMinimalSufficientStat_radialSumSq` (`ExamplesMethod31.lean`) |
| Method 3.2 (Sato) | `meth_3_2` (`Methods.lean`) |
| Example 3.6 (Cauchy location order statistics) | `isMinimalSufficientStat_orderStats_cauchyLocation` (`ExamplesSatoExp.lean`) |
| Method 3.3 (Exponential family) | `meth_3_3` (`Methods.lean`) |
| Example 3.7 (Curved normal model) | `isMinimalSufficientStat_curvedNormalStat` (`ExamplesSatoExp.lean`) |
| Proposition 4.1 | `prop_4_1`, `prop_4_1_iff` (`Preliminaries.lean`) |
| Proposition 4.2 | `prop_4_2` (`Preliminaries.lean`), `exists_countable_equiv_probabilityMeasure` (`SufficiencyInfra.lean`) |
| Proposition 4.3 | `prop_4_3`, `tvDistModel_eq_half_integral_abs_sub` (`Preliminaries.lean`) |
| Proposition 4.4 | `prop_4_4` (`Preliminaries.lean`) |
| Corollary 4.1 | `cor_4_1` (`Preliminaries.lean`) |
| Proposition 4.5 (Doob–Dynkin Lemma) | `doob_lemma` (`Preliminaries.lean`) |
| Proposition 4.6 | `prop_4_5` (`Preliminaries.lean`) |
| Proposition 4.7 | `prop_4_7_i`, `prop_4_7_ii`, `prop_4_7` (`Preliminaries.lean`) |
| Proposition 4.8 | `prop_4_8` (`Preliminaries.lean`) |
| Proposition 4.9 | `prop_4_9` (`Preliminaries.lean`) |
| Lemma 4.1 | `lemma_doob` (`Preliminaries.lean`) |
| Corollary 4.2 | `cor_doob` (`Preliminaries.lean`) |
| Lemma 4.2 | `lemma_4_1` (`Methods.lean`) |
| Corollary 4.3 | `cor_4_2` (`Methods.lean`) |
| Lemma 4.3 | `lemma_4_2` (`Methods.lean`) |

## Formalization Notes

- **Implicit nonemptiness conventions**: In `doob_lemma` (Proposition 4.5), `prop_4_5` (Proposition 4.6), and `prop_4_9` (Proposition 4.9), the standard probability-theory convention that codomain measurable spaces are nonempty is recorded explicitly as `[Nonempty Z]` / `[Nonempty Y]`, matching Mathlib's `MeasurableSpace.comap_le_comap_iff_exists_measurable_comp`.
- **Universe polymorphism in `IsMinimalSufficientStat`**: Following Lean 4's type theory (which does not quantify over arbitrary universes inside a `Prop`), `IsMinimalSufficientStat` quantifies over competing sufficient statistics `U : X → S` whose codomain `S` lies in the same universe `Type u₁` as the sample space `X`.
- **Declaration naming vs. rendered numbering**: Some Lean declaration names mirror the internal LaTeX label keys in `Cavalcante-Patriota.tex` (for example, `prop_4_5` corresponds to Proposition 4.6, `lemma_4_1` to Lemma 4.2, `cor_4_2` to Corollary 4.3, and `lemma_4_2` to Lemma 4.3).
