# Formalization of *The Cardinalities of Intervals of Equational Theories and Logics* (`arXiv:2603.27203v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Cardinalities of Intervals of Equational Theories and Logics*
- **Author(s)**: Juan P. Aguilera, Nick Bezhanishvili, Tenyo Takahashi
- **Copyright**: Copyright © 2026 Juan P. Aguilera, Nick Bezhanishvili, Tenyo Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27203 (`arXiv:2603.27203v2`); DOI: https://doi.org/10.1017/s1755020326101269
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, theorems, and mathematical remarks in `main.tex` (`arXiv:2603.27203v2`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no external megatheorem axioms:

- **Section 2 (Preliminaries)**: Equivalence between finite boldface Borel classes $\boldsymbol{\Sigma}^0_n, \boldsymbol{\Pi}^0_n$ and relativized arithmetical classes $\Sigma^0_n(a), \Pi^0_n(a)$ on Cantor space for all $n \ge 1$ (`isBoldfaceSigma0_iff_exists_isSigma0In`, `isBoldfacePi0_iff_exists_isPi0In`), Borel perfect-set cardinality dichotomy in Polish spaces and Cantor space (`Fact 2.1`), replacement and substitution instances (`Definition 2.2`), and the syntactic characterization of equational closures (`Theorem 2.3`).
- **Section 3 (Equational theories & varieties)**: Countable-language Gödel coding and primitive-recursive replacement/substitution checkers, the $\Pi^0_1(\Phi_0 \oplus \Phi_1)$ complexity of $[\Phi_0, \Phi_1]$ (`Lemma 3.1`), cardinality dichotomies for intervals and extensions of equational theories (`Lemma 3.2`, `Lemma 3.3`), and the variety/subvariety lattice dichotomy via Birkhoff's HSP theorem (`Theorem 3.4`).
- **Remark 3.5 (Continuum chain without an independent system)**: Rather than treating Ježek–Pudlák–Tůma (1990, Theorem 3.1) as an external axiom, the formalization directly constructs the countably infinite join-semilattice-with-operators equational theory `jmtTheory : EqTheory JmtLang` and its quotient chain algebras `downChainAlg D`, proves syntactic completeness, constructs `extJmtTheoryOrderIso : EqTheoryExt jmtTheory ≃o LowerSet RatUnit`, and derives all claims of `Remark 3.5` (`mk_ext_jmtTheory_eq_continuum`, `jmtTheory_principal_extensions_comparable`, `not_exists_independentSystem_jmtTheory`) under standard Lean axioms.
- **Section 3 (Degrees of fmp)**: Finite Kripke frame validity, fmp spans, and degrees of the finite model property (`Definition 3.6`), $\Pi^0_2(L_0 \oplus L)$ complexity (`Lemma 3.7`), the normal modal dichotomy (`Theorem 3.8`), the superintuitionistic analogue (`Remark 3.9`), and the lattice-interval characterization of superintuitionistic fmp spans (`Remark 3.10`, `siFmpSpan_eq_Icc`).
- **Section 3 (Pretabular tense logics)**: Chagrov–Shehtman's finite-component tabularity formulas `tabFormula k` and criterion `IsTabular L ↔ ∃ k, tabFormula k ∈ L` (`Fact 3.11` / Chagrov–Shehtman 1995, Lemma 11, proved directly in `PaperLib.Logic.Modal.TenseTabularity`), the finite-axiomatization criterion (`Lemma 3.12`), the $\Pi^0_2(L)$ bound (`Lemma 3.13`), and the pretabular cardinality dichotomy (`Theorem 3.14`).

## Formalization Notes

None.

### Non-Theorem Prose & Open Questions Out of Theorem Scope

The following parts of `main.tex` are historical literature citations, meta-mathematical remarks, or open research directions rather than proved theorems of the paper:

- **Section 1 (`main.tex:259–266`)**: Historical survey of results by Jackson (2006), Jackson–Lee (2018), Jankov (1968), Fine (1971), Bezhanishvili et al. (2025), and Chen (2025).
- **Section 3 (`main.tex:455`)**: Metamathematical remark that Cohen forcing over $L$ yields a $\bm{\Pi}^1_1$ set of cardinality $\aleph_1 < \aleph_2 = 2^{\aleph_0}$.
- **Section 4 (`main.tex:495–502`)**: Open questions and future research directions, including Jackson–Lee Question 6.4(i) restricted to finite languages/monoids, extensions to quasivarieties and universal classes, Kripke-complete logics / degrees of Kripke incompleteness, and Lebesgue measurability / Baire property consequences.

## Module Architecture

### Paper Modules (`Papers.arxiv_2603_27203`)

| Module | Contents |
|---|---|
| [Papers/arxiv_2603_27203.lean](Papers/arxiv_2603_27203/) | Top-level public re-export module for all 12 paper modules |
| [DescriptiveCoding.lean](Papers/arxiv_2603_27203/DescriptiveCoding.lean) | Cantor-space oracle coding, `IsRecFam`, `IsSigma0In`/`IsPi0In`, full $n \ge 1$ boldface Borel bridge, and `Fact 2.1` |
| [EquationalCoding.lean](Papers/arxiv_2603_27203/EquationalCoding.lean) | `IsReplacementInstance`, `IsSubstitutionInstance` (`Def 2.2`), `EqThClosure` (`Thm 2.3`), `eqTheoryOfClass`, Gödel codes, `codedEqInterval`, `VarietyInterval`, `isRepTermCode`, `substTermCode` |
| [EquationalIntervals.lean](Papers/arxiv_2603_27203/EquationalIntervals.lean) | Effective $\Pi^0_1$ interval bounds (`setInterval_isPi0In_one`, `interval_isPi0In_one`) and table-parameterized term validity (`isTermCodeWithTable`, `validTermCode_iff_withTable`) |
| [VarietyIntervals.lean](Papers/arxiv_2603_27203/VarietyIntervals.lean) | Countable-language $\Pi^0_1(\Phi_0 \oplus \Phi_1)$ interval complexity (`Lem 3.1`), interval/extension dichotomies (`Lem 3.2`, `Lem 3.3`), and Birkhoff variety dichotomy (`Thm 3.4`) |
| [ContinuumChainOrder.lean](Papers/arxiv_2603_27203/ContinuumChainOrder.lean) | `IsIndependentSystem`, `exists_nondegenerate_isIndependentSystem`, `lowerSet_ratUnit_le_total`, algebraic lattice properties and continuum cardinality of `LowerSet RatUnit` |
| [ContinuumChainTheory.lean](Papers/arxiv_2603_27203/ContinuumChainTheory.lean) | Countable language `JmtLang`, `JmtAxiom`, `jmtTheory : EqTheory JmtLang`, Łukasiewicz multiplication `lukMul`, and `downChainStruct D` |
| [ContinuumChainNorm.lean](Papers/arxiv_2603_27203/ContinuumChainNorm.lean) | Normal forms `normVec D t`, `termOfVec`, syntactic equivalence `derives_normVec`, and `lowerOfTheory` |
| [ContinuumChainCompleteness.lean](Papers/arxiv_2603_27203/ContinuumChainCompleteness.lean) | Syntactic completeness `eqTheoryOfClass_downChain_eq` and `finEquationalTheory_downChain_eq` for `downChainAlg D` |
| [ContinuumChainExtensions.lean](Papers/arxiv_2603_27203/ContinuumChainExtensions.lean) | `extJmtTheoryOrderIso`, `mk_ext_jmtTheory_eq_continuum`, `jmtTheory_principal_extensions_comparable`, and `not_exists_independentSystem_jmtTheory` |
| [ModalFmp.lean](Papers/arxiv_2603_27203/ModalFmp.lean) | Hilbert characterization of normal modal logics, `FinKripkeFrame`, `modalFFr`, `modalFmpSpan`, `modalDegreeFmp` (`Def 3.6`), `modalValBool`, `modalFmpSpan_isPi0In_two` (`Lem 3.7`), and `modal_degree_fmp_dichotomy` (`Thm 3.8`) |
| [SuperintuitionisticFmp.lean](Papers/arxiv_2603_27203/SuperintuitionisticFmp.lean) | Hilbert coding for `IntermediateLogic`, `FinPosetFrame`, `siFFr`, `siFmpSpan`, `siDegreeFmp`, `siValBool`, `siFmpSpan_isPi0In_two`, `si_degree_fmp_dichotomy` (`Remark 3.9`), and `siFmpSpan_eq_Icc` (`Remark 3.10`) |
| [TensePretabular.lean](Papers/arxiv_2603_27203/TensePretabular.lean) | `tensePTAB`, `tense_isPretabular_iff_fin_ax` (`Lem 3.12`), coded Hilbert proofs `tenseProofFam`, `mem_tensePTAB_iff_char`, `tensePTAB_isPi0In_two` (`Lem 3.13`), and `tense_ptab_card_dichotomy` (`Thm 3.14`) |

### Shared Reusable Prerequisite Modules (`PaperLib`)

| Module | Contents |
|---|---|
| `PaperLib.ModelTheory.UniversalAlgebra.EquationalTheoryLattice` | Complete algebraic lattice `EqTheory L` and interval `EqTheoryExt T` with compact top |
| `PaperLib.Logic.Modal.TenseLogic` | Propositional tense formulas `TenseFormula`, Kripke semantics, pairing Gödel coding, Hilbert derivability, `ktLogic`, `IsTabular`, `IsPretabular` |
| `PaperLib.Logic.Modal.TenseTabularity` | Tabularity formulas `tabFormula k`, Lindenbaum/canonical frame construction, connected components, and `isTabular_iff_exists_tabFormula_mem` |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| `Section 2.1` (boldface $\boldsymbol{\Sigma}^0_n / \boldsymbol{\Pi}^0_n$, line 286) | `isSigma0In_imp_isBoldfaceSigma0`, `isPi0In_imp_isBoldfacePi0`, `isBoldfaceSigma0_iff_exists_isSigma0In`, `isBoldfacePi0_iff_exists_isPi0In` |
| `Fact 2.1` (`\label{fact Borel}`, line 290) | `fact_borel_card_dichotomy_space`, `fact_borel_card_dichotomy`, `IsPi0In.card_dichotomy`, `IsSigma0In.card_dichotomy` |
| `Definition 2.2` (`\label{2: Def replacement substitution}`, line 299) | `IsReplacementInstance`, `IsSubstitutionInstance` |
| `Theorem 2.3` (`\label{2: Thm equational theory}`, line 306) | `EqThClosure`, `eqThClosure_eq_derives`, `eqThClosure_eq_finEquationalTheory_modelsFinEquations` |
| `Lemma 3.1` (`\label{Lem interval Pi01}`, line 339) | `interval_isPi0In_one_of_countable`, `interval_isPi0In_one` |
| `Lemma 3.2` (`\label{Lem interval}`, line 361) | `interval_card_dichotomy` |
| `Lemma 3.3` (`\label{Lem eq th}`, line 369) | `extensions_card_dichotomy` |
| `Theorem 3.4` (`\label{TheoremVarieties}`, line 377) | `mk_varietyInterval_eq_mk_eqTheoryInterval`, `variety_interval_card_dichotomy`, `subvarieties_card_dichotomy` |
| `Remark 3.5` (`\label{remark open 1}`, line 388) | `IsIndependentSystem`, `IsIndependentSystem.card_extensions_eq_continuum`, `exists_nondegenerate_isIndependentSystem`, `jmtTheory`, `extJmtTheoryOrderIso`, `mk_ext_jmtTheory_eq_continuum`, `jmtTheory_principal_extensions_comparable`, `not_exists_independentSystem_jmtTheory` |
| `Definition 3.6` (`\label{Def degree fmp}`, line 404) | `FinKripkeFrame`, `modalFFr`, `modalFmpSpan`, `modalDegreeFmp`, `modalKLogic_nonvacuous` |
| `Lemma 3.7` (`\label{Lem degree fmp Pi02}`, line 413) | `modalValBool`, `modalFmpSpan_isPi0In_two` |
| `Theorem 3.8` (`\label{Thm degree fmp}`, line 432) | `modal_degree_fmp_dichotomy`, `modal_degree_fmp_dichotomy_of_mem` |
| `Remark 3.9` (`\label{remark degree si}`, line 440) | `FinPosetFrame`, `siFFr`, `siFmpSpan`, `siDegreeFmp`, `siValBool`, `siFmpSpan_isPi0In_two`, `si_degree_fmp_dichotomy`, `si_degree_fmp_dichotomy_of_mem` |
| `Remark 3.10` (`main.tex`, line 448) | `siFmpSpan_ordConnected`, `siFFr_sSup_eq_iInter`, `siFmpSpan_eq_Icc` |
| `Fact 3.11` (`\label{fact tense tab}`, line 459) | `TenseLogic.tabFormula`, `TenseLogic.primrec_encode_tabFormula`, `TenseLogic.isTabular_iff_exists_tabFormula_mem` |
| `Lemma 3.12` (`\label{Lem tense pretabular fin ax}`, line 463) | `tensePTAB`, `tense_isPretabular_iff_fin_ax`, `tense_isPretabular_iff_finset_ax` |
| `Lemma 3.13` (`\label{Lem pretabular Pi02}`, line 471) | `mem_tensePTAB_iff_char`, `tensePTAB_isPi0In_two` |
| `Theorem 3.14` (`\label{Thm tense pretab}`, line 485) | `tense_ptab_card_dichotomy`, `tense_ptab_card_dichotomy_ktLogic` |
