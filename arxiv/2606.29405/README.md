# Finite-State Transducers in the Wheeler Setting (`arXiv:2606.29405`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Finite-State Transducers in the Wheeler Setting* by Giovanna D'Agostino and Andrea Paradiso (`arXiv:2606.29405`). All compiled definitions, lemmas, corollaries, theorems, remarks, worked examples, and separation counterexamples in `main.tex` are formalized unconditionally under standard Lean axioms in `namespace Papers.arxiv_2606_29405`.

## Source & Attribution

- **Title**: *Finite-State Transducers in the Wheeler Setting*
- **Author(s)**: Giovanna D'Agostino, Andrea Paradiso
- **Copyright**: Copyright © 2026 Giovanna D'Agostino, Andrea Paradiso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29405 (`arXiv:2606.29405`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2606_29405.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2606_29405/Order.lean` | Co-lexicographic order (`ColexWord`, `colexLT`, `colexLE`), intervals `[u, v]±`, order convexity, monotone subsequences, piecewise monotone partial functions, and composition closure (`lem:comp_piecewise`) |
| `Papers/arxiv_2606_29405/Defs.lean` | Partial DFAs (`PartialDFA`, `Cslib.Automata.Acceptor`), Wheeler DFAs and languages, subsequential transducers (`SubsequentialTransducer`, `Cslib.Automata.Transducer`), Wheeler transducers and functions (`def:WheelerTransducers`), identity transducers (`rem:1`), and Wheeler-continuity |
| `Papers/arxiv_2606_29405/WheelerLanguage.lean` | Regularity of partial DFAs, Myhill–Nerode equivalence (bridged to `Mathlib.Computability.MyhillNerode` and `Cslib.Computability.Languages.MyhillNerode`), sequential characterization of Wheeler languages, and unary finite/cofinite characterization |
| `Papers/arxiv_2606_29405/Choffrut.lean` | Longest common prefix `f̂`, Choffrut's syntactic congruence `~_f` (`def:synct_congruence`), canonical transducer `T_f` (`def:Choffrut`), finite-index characterization of subsequential functions, and quotient transducers `T_~` (`lem:sim_quotient`) |
| `Papers/arxiv_2606_29405/Closure.lean` | Product transducer `T_f × T_g` (`eq:1`, `eq:2`), Wheeler-continuity of Wheeler transducers, and closure of Wheeler functions under composition |
| `Papers/arxiv_2606_29405/Minimization.lean` | Convex syntactic congruence `~_f^c`, convexity and piecewise-monotonicity equivalences (`rem:eq_convex`), right-invariance (`lem:right_invariance`), Myhill–Nerode characterization of Wheeler functions (`lem:Wheeler_versus_finite`, `lem:finite_versus_Wheeler`, `thm:subseq_wheeler_finite_index`), and transducer-free characterization (`transducerFree`) |
| `Papers/arxiv_2606_29405/Examples.lean` | Example 1 and Figure 1 (`exampleWheelerTrans`): 8-state Wheeler transducer, exact domain and output formulas, and full Wheeler verification |
| `Papers/arxiv_2606_29405/Counterexamples.lean` | All three separation counterexamples from Remark `rem:not_all`: 2-state unary parity identity, 1-state bit complementation with `L = 0* ∪ 110*1`, and `f(a^n) = a^⌊n/2⌋` |

## Upstream Reuse

The formalization builds directly on upstream libraries:

- **`Mathlib`**: `Mathlib.Computability.Language`, `Mathlib.Computability.DFA`, `Mathlib.Computability.MyhillNerode` (`Language.leftQuotient`, `Language.isRegular_iff_finite_range_leftQuotient`), `Mathlib.Data.List.Lex`, and finite-set/order theory.
- **`Cslib`**: `Cslib.Automata.Acceptor` (instantiated by `PartialDFA`), `Cslib.Automata.Transducer` (instantiated by `SubsequentialTransducer`), and `Cslib.Computability.Languages.MyhillNerode` (`Language.NerodeCongruence`, bridged via `nerodeEquiv_iff_cslib`).

## Paper-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2606_29405`.

| Paper item (`main.tex`) | Lean declaration(s) |
|---|---|
| Co-lexicographic order (`L89–92`) | `ColexWord`, `colexLT`, `colexLE`, `colexLT_iff_index` |
| Partial DFA, Wheeler DFA & Wheeler language (`L96–105`) | `PartialDFA`, `PartialDFA.stateLT`, `PartialDFA.IsWheelerDFA`, `PartialDFA.isWheelerDFA_iff_strictTotalOrder`, `IsWheelerLanguage` |
| Subsequential transducer & `||T||` (`L107–111`) | `SubsequentialTransducer`, `SubsequentialTransducer.compute`, `IsSubsequential` |
| Example 1 & Figure 1 (`exampleWheelerTrans`, `L114–157, 337–339`) | `exampleTransducer`, `exampleTransducer_partDom`, `exampleTransducer_compute_branchA`, `exampleTransducer_compute_branchC`, `exampleTransducer_isWheeler` |
| Longest common prefix `f̂` & `~_f` (`def:synct_congruence`, `L164–172`) | `fHat`, `syntacticCongr`, `syntacticCongrSetoid` |
| Remark on `~_f` (`rem:eq_convex`, `L174–184`) | `syntacticCongr_dom_iff`, `syntacticCongr_exists_suffix` |
| Choffrut transducer `T_f` (`def:Choffrut`, `L188–209`) | `choffrutTransducer` |
| Lemma on `T_f` realizing `f` (`L211–235`) | `choffrutTransducer_compute` |
| `~_T` refines `~_f` (`eq:simT`, `L237–247`) | `SubsequentialTransducer.stateEquiv`, `stateEquiv_le_syntacticCongr` |
| Corollary: `f` subsequential iff `~_f` finite index (`L250–251`) | `isSubsequential_iff_finite_syntacticQuotient` |
| Quotient transducer `T_~` (`L255–265`) | `quotientTransducer` |
| Lemma `lem:sim_quotient` (`L267–291`) | `quotientTransducer_outFrom`, `quotientTransducer_compute` |
| Piecewise monotone function (`def:piecewise`, `L296–300`) | `IsPiecewiseMonotoneOn`, `IsPiecewiseMonotone`, `IsColexPiecewiseMonotoneOn`, `IsColexPiecewiseMonotone` |
| Lemma `lem:comp_piecewise` (`L304–310`) | `IsPiecewiseMonotone.comp`, `IsColexPiecewiseMonotone.comp` |
| Wheeler transducer & function (`def:WheelerTransducers`, `L323–334`) | `SubsequentialTransducer.IsWheeler`, `IsWheelerFunction` |
| Remark `rem:1` (identity transducer `Id_D`, `L343–347`) | `identityTransducer`, `isWheelerDFA_iff_identityTransducer_isWheeler` |
| Wheeler-continuous function (`L351–353`) | `IsWheelerContinuous` |
| Sequential characterization of Wheeler languages (`L369–372, 511–512`) | `isWheelerLanguage_iff_isRegular_and_monotone_eventually_nerode` |
| Lemma: Wheeler transducers are Wheeler-continuous (`L357–517`) | `SubsequentialTransducer.IsWheeler.wheelerContinuous`, `IsWheelerFunction.wheelerContinuous` |
| Lemma: composition of Wheeler functions (`L521–671`, `eq:1`, `eq:2`) | `productTransducer`, `productTransducer_eval`, `productTransducer_output`, `productTransducer_compute`, `IsWheelerFunction.comp` |
| Convex syntactic congruence `~_f^c` (`L691–700`) | `convexSyntacticCongr`, `convexSyntacticSetoid`, `convexSyntacticClass` |
| Remark `rem:eq_convex` (`L703–717`) | `convexSyntacticCongr_equivalence`, `convexSyntacticClass_convex`, `fHat_compute_eq_output_append`, `isColexPiecewiseMonotoneOn_output_iff_fHat`, `isColexPiecewiseMonotoneOn_output_iff_compute` |
| Lemma `lem:right_invariance` (`L721–743`) | `convexSyntacticCongr_right_invariant` |
| Lemma `lem:Wheeler_versus_finite` (`L748–765`) | `IsWheelerFunction.finite_convexSyntacticQuotient_and_piecewiseMonotone` |
| Lemma `lem:finite_versus_Wheeler` (`L768–790`) | `isWheelerFunction_of_finite_convexSyntacticQuotient` |
| Theorem `thm:subseq_wheeler_finite_index` (`L794–795`) | `isWheelerFunction_iff_convexSyntacticCongr` |
| Theorem `transducerFree` (`L800–829`) | `isWheelerFunction_iff_monotone_eventually_syntactic_and_piecewiseMonotone` |
| Remark `rem:not_all`, Part 1 (drop Condition 1, `L1086–1087`) | `evenIdentityTransducer`, `evenIdentityTransducer_piecewiseMonotone`, `evenIdentityTransducer_not_isWheelerDFA`, `evenIdentityTransducer_not_wheelerContinuous` |
| Remark `rem:not_all`, Part 2 (drop Condition 2, `L1089–1188`) | `bitComplement`, `bitComplementTransducer`, `bitComplementTransducer_isWheelerDFA`, `bitComplement_not_piecewiseMonotone`, `ex2Lang`, `ex2DFA`, `ex2Lang_isWheelerLanguage`, `bitComplement_preimage_ex2Lang_not_wheeler`, `bitComplement_not_wheelerContinuous` |
| Remark `rem:not_all`, Part 3 (`f(a^n) = a^⌊n/2⌋`, `L1190–1230`) | `isWheelerLanguage_unary_iff_finite_or_cofinite`, `halfUnaryFunction`, `halfUnaryTransducer`, `halfUnaryFunction_isSubsequential`, `halfUnaryFunction_isColexPiecewiseMonotone`, `halfUnaryFunction_wheelerContinuous`, `halfUnaryFunction_not_isWheelerFunction` |
