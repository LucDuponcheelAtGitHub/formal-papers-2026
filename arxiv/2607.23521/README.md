# Additive Bases from Primitive Dyck Words (`arXiv:2607.23521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Additive Bases from Primitive Dyck Words: Regular Underapproximations, Motzkin Coding, and Digit Lifting*
- **Author(s)**: Takayuki Kuriyama
- **Copyright**: Copyright © 2026 Takayuki Kuriyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23521 (`arXiv:2607.23521v1`); arXiv cs.FL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and finite certificates from `arXiv:2607.23521v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All paper-specific declarations reside inside `namespace Papers.arxiv_2607_23521`, built on `Mathlib` (`DyckWord`, `DyckWord.IsNested`, `Language`, `DFA`, `Nat.digits`) and `PaperLib.NumberTheory.AsymptoticBasis.{Basic,DigitLifting}` (`Set.IsAsymptoticAddBasisOfOrder`, interval digit lifting, base-4 tail propagation, and the constructive logarithmic-stage tail algorithm).

## Section-to-Module Map

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Sections 1–2 (`sec:introduction`, `sec:preliminaries`) | `Papers/arxiv_2607_23521/Preliminaries.lean` | `dyckLanguage`, `primitiveDyckLanguage`, `not_isRegular_primitiveDyckLanguage`, `NpDPos`, `NpD`, `eq_two_or_dvd_four_of_mem_NpDPos` (`lem:mod4`), `boundedSumset`, `Pset`, `NpD_eq_decomp`, `repCount` |
| Section 3 (`sec:base4`) | `Papers/arxiv_2607_23521/MotzkinCoding.lean` | `blockMorphism`, `motzkinLanguage`, `primitiveDyckLanguage_eq_blockMorphism` (`thm:block-coding`), `mem_Pset_iff_quadDigits` (`cor:base4`), `Pset_digit_closure` (`cor:Pclosure`), `motzkin_extremal_bounds` (`lem:extremal`), `generation_bounds`, `no_Pset_in_generation_gap`, `three_mul_genLower_succ` (`cor:gen`) |
| Sections 4–6 (Finite Certificates & Verification) | `Papers/arxiv_2607_23521/FiniteCertificates.lean` | Kernel-verified `ℕ`-bitmask sumset evaluator, `boundedSumsetDP`, `mem_boundedSumsetDP_iff`, and all finite interval and exceptional-set certificates (`lem:Ecertificate`, `lem:finitefive`, `lem:smallmultiples`, `lem:finiteexception`) |
| Section 4.0–4.1 (`sec:lifting`) | `Papers/arxiv_2607_23521/RegularCovering.lean` | `interval_digit_lifting` (`thm:general-digit-lifting`), `base4_digit_lifting` (`lem:digit-lifting`), `tail_propagation` (`cor:tail-propagation`), `constructiveTailRep` & `constructiveTail_stages_isBigO` / `constructiveTail_work_isBigO` (`cor:constructive-tail`), `regLanguage`, `regLanguage_isRegular`, `Eset`, `EsetPos`, `Ici_25_subset_six_Eset` (`prop:E`) |
| Section 4.2 (`sec:lifting`) | `Papers/arxiv_2607_23521/FiveSummandCovering.lean` | Complete Motzkin enumerations of lengths `0`–`3`, `LSet_eq_generations_le_three`, `HSet_eq_generation_four`, `Pset_inter_Icc_212_eq_LSet`, `NpDPos_inter_Iio_100_eq`, `Ici_215_subset_five_Pset`, `Ici_212_subset_boundedSumset_five_Pset`, `notMem_boundedSumset_five_Pset_209_210_211` (`prop:fiveP`) |
| Sections 5–6 (`sec:exceptions`, `sec:asymptotic`) | `Papers/arxiv_2607_23521/ModFourCriterion.lean` | `repCount_46` (`prop:46`), `mem_boundedSumset_NpDPos_mod4_iUnion_iff` (`lem:mod4-sumcriterion`), `mem_boundedSumset_six_NpDPos_iff` (`cor:sixcriterion`), `repCount_le_five_of_mod4_eq_two_iff` (`cor:fivecrit`), `finite_exception_certificate` (`lem:finiteexception`), relative additive basis definitions |
| Section 6 (`sec:asymptotic`) | `Papers/arxiv_2607_23521/RecurringObstruction.lean` | `obstructionSeq`, `recurring_obstruction` (`lem:obstruction`: $x_k = 10 \cdot 4^k - 2 \notin F_4(\mathcal{P})$ and $x_k - 1 \notin F_2(\mathcal{P})$ for $k \ge 2$) |
| Section 5 & Theorem 1 (`thm:classification`) | `Papers/arxiv_2607_23521/Classification.lean` | `small_multiples_of_four` (`lem:smallmultiples`), `exceptionalSetSeven`, `classification` (`thm:classification`), `threshold_848` (`cor:threshold`), `cor_eight` (`cor:eight`), `NpD_exact_relative_order_eight` |
| Section 6 & Theorem 2 (`thm:asymptotic-order`) | `Papers/arxiv_2607_23521/AsymptoticOptimality.lean` | `cor_orderfive` (`cor:orderfive`), `repCount_multiplesOfFourSeq` (`cor:five-multiples`), `asymptotic_order` (`thm:asymptotic-order`), `NpD_exact_relative_asymptotic_order_six`, `repCount_four_mul_le_five_of_ge_212` |
| Reusable Prerequisite | `Papers/arxiv_2607_23521/Prerequisites/NumberTheory/AsymptoticBasis/DigitLifting.lean` | General interval digit lifting on `ℤ` and `ℕ`, base-`b` and base-`4` tail propagation, computable recursive tail algorithm `Nat.digitLiftingTailRep`, logarithmic stage complexity `Nat.digitLiftingStages`, and concrete base-`4` sharpness witnesses |

## Verification

Build and audit the full paper formalization:

```bash
lake build Papers.arxiv_2607_23521.Prerequisites.NumberTheory.AsymptoticBasis.DigitLifting
lake exe axioms --module 'Papers.arxiv_2607_23521'
lake exe axioms --module Papers.arxiv_2607_23521.Prerequisites.NumberTheory.AsymptoticBasis.DigitLifting
```

## Related formalizations

- **Companion Lean formalization (Takayuki Kuriyama)** ([https://github.com/growupkuriyama-hub/lean_cfg_project](https://github.com/growupkuriyama-hub/lean_cfg_project)) — Original Lean formalization referenced in arXiv:2607.23521; this Lean 4 package is an independent AI-generated formalization from the paper.
