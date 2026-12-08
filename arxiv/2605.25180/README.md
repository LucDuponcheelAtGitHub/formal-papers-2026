# DateSAT: A Framework for Solving Date and Period Constraints (`arXiv:2605.25180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, properties, theorems, and corollaries in *DateSAT: A Framework for Solving Date and Period Constraints* (`arXiv:2605.25180v1`), together with the additional properties, encoding variants, and direct equisatisfiability/interpretability packaging from the PLDI 2026 / v2 revision.

## Source & Attribution

- **Title**: *DateSAT: A Framework for Solving Date and Period Constraints*
- **Author(s)**: Leyi Cui, Shrey Tiwari, Rohan Padhye
- **Copyright**: Copyright © 2026 Leyi Cui, Shrey Tiwari, Rohan Padhye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25180 (`arXiv:2605.25180v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers Sections 3–4 and Appendix A of `arXiv:2605.25180v1` unconditionally under standard Lean axioms:

- **Date and Period Semantics (Section 3.1):** Proleptic Gregorian dates `Date`, lexicographic total ordering, calendar periods `Period` as an additive `ℤ`-module, the seven small-step rules of Figure 3 (`Step`, `MultiStep`), the order isomorphism `dateOrderIsoEpoch : Date ≃o ℤ` relative to March 1, 2000, Theorem 1 (Normalization and Well-Formedness), Properties 1–4 (Monotonicity, Non-commutativity, Non-associativity, and Non-invertibility), and equivalence with one-day-at-a-time Naive stepping.
- **Constraint Languages, Bounding, and Computable Decidability (Sections 3.2–3.3, Appendix A):** Full `DateSAT` syntax and semantics (`Constraint`, `DateSAT.Satisfiable`), bounded instances `boundConstraint` (`DateSAT^[lb, ub]`), restricted core `DateSAT#` (`SharpConstraint`, `SharpConstraint.Satisfiable`), equisatisfiable sort-preserving desugaring (`desugarConstraint_equisat`, `desugarConstraint_sortConsistent`), the target SMT theory `𝒯_LIA` (quantifier-free linear integer arithmetic extended with Euclidean division/modulo by positive constants and `ITE`), and a computable decision procedure (`decidableDateSAT`, `decideDateSAT`) built via `Matrix.exists_int_mulVec_le_abs_le` from `CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution`.
- **SMT Encodings, Equivalence, and Interpretability Proofs (Section 4):** Explicit `𝒯_LIA` encoders for the Naive, Epoch-based, Hybrid (`Hybrid_init_ymd` and `Hybrid_init_epoch`, with concrete encoder-level validity flags and lazy synchronization), and Alpha-Beta strategies, Definition 7 (`eval`), Theorems 3–5 (evaluation equivalence to Naive), Corollaries 1–3 (model-level and `𝒯_LIA`-formula-level equisatisfiability), standalone direct semantic equisatisfiability and `𝒯_LIA` interpretability (`equisat_naive`, `equisat_hybrid_epoch`, `sharp_interpretability`, `dateSAT_interpretability`), plus the Alpha-Beta-Table lookup tables (`dim48`, `dbm48`) and verified witnesses for the paper's motivating examples.

Empirical benchmark curation and Z3 solver timing experiments in Sections 5–6 and Appendix B (`DateSATBench`) are experimental evaluations rather than mathematical claims and are outside the formalization scope.

## Modules

- `Papers/arxiv_2605_25180/DatePeriod.lean` — Dates, periods, Figure 3 small-step semantics, epoch bijection, Theorem 1, Properties 1–4, and Naive day-stepping equivalence.
- `Papers/arxiv_2605_25180/QF_LIA.lean` — Target theory `𝒯_LIA` (`LIATerm`, `LIAFormula`, `LIASatisfiable`) and computable decidability `decidableLIASatisfiable`.
- `Papers/arxiv_2605_25180/Syntax.lean` — Full `DateSAT` grammar, bounded instances, `DateSAT#` core language, sort-consistency, and Definitions 5–6 (`WellFormed`, `Closed`).
- `Papers/arxiv_2605_25180/Desugar.lean` — Equisatisfiable sort-preserving desugaring from full `DateSAT` to well-formed `DateSAT#` (`desugarConstraint_wellFormed`, `desugarConstraint_equisat`, `desugarConstraint_sortConsistent`).
- `Papers/arxiv_2605_25180/Encodings.lean` — `𝒯_LIA` compilers for Naive, Epoch-based, Hybrid (`Hybrid_init_ymd` and `Hybrid_init_epoch`), and Alpha-Beta encodings, Definition 7 (`eval`), and Alpha-Beta-Table lookup tables.
- `Papers/arxiv_2605_25180/Equivalence.lean` — Theorems 2–5, Corollaries 1–3, `𝒯_LIA`-level equisatisfiability, motivating-example witnesses, and formalization-note counterexamples.
- `Papers/arxiv_2605_25180/Equisatisfiability.lean` — Direct semantic equisatisfiability for all five encoding variants (`equisat_naive`, `equisat_epoch_sem`, `equisat_hybrid_ymd`, `equisat_hybrid_epoch`, `equisat_alphaBeta_sem`), `𝒯_LIA` interpretability lemmas (`sharp_interpretability`, `dateSAT_interpretability`), and witnesses for `Hybrid_init_epoch` and the 9-month IRC §338(g) statute constraint.

## Main Results

All declarations below live in `namespace Papers.arxiv_2605_25180`.

| Paper item (`main.tex`, `arXiv:2605.25180v1` + PLDI 2026 additions) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Date (`def:date`, L354–358) | `daysInMonth`, `RawDate`, `ValidDate`, `Date` |
| Definition 2: Date Comparison (`def:date-comparison`, L360–369) | `instLinearOrderDate`, `Date.le_iff`, `Date.lt_iff` |
| Definition 3: Period (`def:period`, L371–378) | `Period`, `instAddCommGroupPeriod`, `instModuleIntPeriod` |
| Definition 4 & Fig. 3: Date and Period Addition (`def:date-period-add`, L380–423) | `ArithExpr`, `Step`, `MultiStep`, `addPeriod` |
| Theorem 1: Normalization and Well-Formedness (`thm:normalization`, L432–435) | `normalization_and_well_formedness`, `multiStep_addPeriod_iff` |
| Property 1: Monotonicity (L438–442) | `addPeriod_mono`, `addPeriod_not_strictMono` |
| Property 2: Non-commutativity (L444–448) | `addPeriod_not_comm` |
| Property 3: Non-associativity (L450–455) | `addPeriod_not_assoc` |
| Property 4: Non-invertibility (PLDI 2026 / v2) | `addPeriod_not_invertible`, `addPeriod_not_injective` |
| Theorem 2: Decidability (L544–546) | `decidableDateSAT`, `decideDateSAT_eq_true_iff`, `decidableSharpSatBy`, `decidableDateSATBounded` |
| Section 3.3: Bounded Instances (`sec:bounding`, L550–555) | `dateSubexprs`, `boundConstraint`, `defaultLB`, `defaultUB` |
| Definition 5: Well-formedness of `DateSAT#` (L654–656) | `SharpConstraint.WellFormed` |
| Definition 6: Closed `DateSAT#` constraints (L659–661) | `Val`, `Env`, `SharpConstraint.Closed` |
| Definition 7: Evaluation (L663–665) | `EncodingStrategy`, `encode`, `envToLIA`, `eval` |
| Theorem 3: Equivalence of Epoch-based encoding (`thm:eq-epoch`, L670–673) | `eq_epoch` |
| Theorem 4: Equivalence of Hybrid encodings (`thm:eq-hybrid`, L676–679) | `eq_hybrid`, `eq_hybridInitEpoch`, `encodeHybridInitYmd`, `encodeHybridInitEpoch` |
| Theorem 5: Equivalence of Alpha-Beta encoding (`thm:eq-ab`, L682–685) | `eq_alphaBeta` |
| Corollary 1: Equisatisfiability of Epoch-based encoding (L687–689) | `equisat_epoch`, `lia_equisat_epoch`, `equisat_epoch_sem` |
| Corollary 2: Equisatisfiability of Hybrid encodings (L692–694) | `equisat_hybrid`, `lia_equisat_hybrid`, `equisat_hybrid_ymd`, `equisat_hybridInitEpoch`, `lia_equisat_hybridInitEpoch`, `equisat_hybrid_epoch` |
| Corollary 3: Equisatisfiability of Alpha-Beta encoding (L697–699) | `equisat_alphaBeta`, `lia_equisat_alphaBeta`, `equisat_alphaBeta_sem` |
| Standalone Naive equisatisfiability & Interpretability in `𝒯_LIA` (PLDI 2026 / v2) | `equisat_naive`, `lia_equisat_naive`, `sharp_interpretability`, `dateSAT_interpretability`, `dateSAT_interpretability_of_sortConsistent` |
| Motivating & running examples (L236–249, L316, L326, L342, L502–519, L565) | `birthday_puzzle_sat`, `refactoring_counterexample_sat`, `legal_irc338g_sat`, `legal_irc338g_9month_sat`, `running_example_all_encodings_witness`, `running_example_hybridInitEpoch_witness` |

## Formalization Notes

1. **Zero-indexed day clamping in the Alpha-Beta encoding (`main.tex:633`, `arXiv:2605.25180v1`):**
   Section 4.4 defines the Alpha-Beta day component `a_{βΔ}` as zero-indexed (`0 ≤ a_{βΔ} < dim(a_{αΔ})`, `main.tex:629, 634`), while the prose equation in Step 1 (`main.tex:633`) writes `a''_{βΔ} = min(a_{βΔ}, dim(a''_{αΔ}))`. Under the literal unshifted upper bound `dim(a''_{αΔ})`, adding `Period(0, 1, 0)` to `|2020, 1, 31|` (`(238, 30)`) produces intermediate `(239, 29)`, which lies outside `[0, 29)` and rolls over to `|2020, 3, 1|` instead of `|2020, 2, 29|` (verified by `Papers.arxiv_2605_25180.alphaBeta_literal_clamp_counterexample`). The formalization uses the zero-indexed clamp `min(a_{βΔ}, dim(a''_{αΔ}) - 1)` in `alphaBetaAddPeriod` and `alphaBetaAddPeriodTerm`, under which Theorem 5 (`Papers.arxiv_2605_25180.eq_alphaBeta`) and Corollary 3 (`Papers.arxiv_2605_25180.equisat_alphaBeta`) hold unconditionally.
2. **Alpha-Beta-Table prose formulas and February 2100 boundary (`main.tex:641, 645-646`, `arXiv:2605.25180v1`):**
   Section 4.5 (which is not among the encodings covered by Theorems 3–5 in Section 4.6) presents two table-based optimizations for the bounded window `[|1900, 3, 1|, |2100, 2, 28|]`:
   - In the prose equation `a_Δ = DBM_48[a_{αΔ} mod 48] + a_{βΔ}` (`main.tex:646`), the 4-year cycle multiple `1461 * (a_{αΔ} div 48)` is omitted (yielding `0` rather than `1461` on `|2004, 3, 1|`; verified by `Papers.arxiv_2605_25180.alphaBetaTable_literal_epoch_counterexample`). Including that term (`alphaBetaTableToEpoch`) restores exact agreement with `alphaBetaToEpoch` over the full window `[|1900, 3, 1|, |2100, 2, 28|]` (`Papers.arxiv_2605_25180.alphaBetaTableToEpoch_eq_alphaBetaToEpoch`).
   - At the final month of the default window (`|2100, 2, 1|`–`|2100, 2, 28|`, `α = 1199`), `1199 mod 48 = 47` indexes February of a leap year (`DIM_48[47] = 29`), whereas 2100 is a non-leap century year with 28 days (`Papers.arxiv_2605_25180.alphaBetaTable_feb2100_counterexample`). Over March 1900 through January 2100 (`-1200 ≤ α ≤ 1198`), `DIM_48[α mod 48]` agrees identically with `dimAlpha α` (`Papers.arxiv_2605_25180.dim48_eq_dimAlpha_of_bounds`).
3. **PLDI 2026 / v2 revision additions beyond staged `arXiv:2605.25180v1` (`main.tex`):**
   In addition to preserving 100% of the `arXiv:2605.25180v1` definitions and theorems, the formalization includes the additions introduced in the later PLDI 2026 revision:
   - **Property 4 (Non-invertibility):** `addPeriod_not_invertible` and `addPeriod_not_injective` in `DatePeriod.lean`.
   - **`Hybrid_init_epoch` variant:** `encodeHybridInitEpoch` (alongside `encodeHybrid` / `encodeHybridInitYmd`) in `Encodings.lean` and its evaluation equivalence and equisatisfiability theorems (`eq_hybridInitEpoch`, `equisat_hybridInitEpoch`, `lia_equisat_hybridInitEpoch`, `equisat_hybrid_epoch`, `lia_equisat_hybrid_epoch_sem`).
   - **Direct semantic equisatisfiability and `𝒯_LIA` interpretability:** `equisat_naive`, `sharp_interpretability`, and `dateSAT_interpretability` in `Equisatisfiability.lean`, as well as `legal_irc338g_9month_sat` using `Period(0, 9, 0)` (matching the 26 U.S.C. §338(g) statute text at `main.tex:326`) alongside `legal_irc338g_sat` (`Period(0, 8, 0)` from `main.tex:511-514`).

## Related formalizations

- **cmu-pasta/DateSAT proofs (Verus formalization by Leyi Cui, Shrey Tiwari, and Rohan Padhye)** ([https://github.com/cmu-pasta/DateSAT/tree/main/proofs](https://github.com/cmu-pasta/DateSAT/tree/main/proofs)) — Authors' original Verus formalization proving equisatisfiability of the DateSAT encodings accompanying arXiv:2605.25180 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
