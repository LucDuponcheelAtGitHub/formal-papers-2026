# $n$-th Tropical Nevanlinna Theory (`arXiv:2602.03500`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *n-th Tropical Nevanlinna Theory* by Risto Korhonen and Chengliang Tan (`arXiv:2602.03500`).

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and worked example in `tropical_tan.tex` (`arXiv:2602.03500`) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

All declarations specific to this paper reside strictly inside `namespace Papers.arxiv_2602_03500` and are re-exported by `Papers/arxiv_2602_03500.lean`. The paper-independent real-analytic Borel growth theory (Cherry–Ye logarithmic Borel growth lemma and Halburd–Korhonen–Tohge hyper-order shift lemma outside a measurable set of finite logarithmic measure) is formalized under standard Lean axioms in `PaperLib/Analysis/Nevanlinna/LogarithmicBorel.lean`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.Analysis.Nevanlinna.LogarithmicBorel` | Cited Borel / shift growth prerequisites (Lemma 4.6) | `MeasureTheory.logHyperOrder`, `MeasureTheory.exists_hasFiniteLogMeasure_cherry_ye`, `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le` |
| `Papers.arxiv_2602_03500.PiecewisePoly` | Section 2: tropical operations, Taylor matrices (`2a1`), piecewise polynomials | `tropAdd`, `tropMul`, `tropDiv`, `tropShift`, `taylorShiftMatrix`, `signedTaylorMatrixRight`, `signedTaylorMatrixLeft`, `IsPiecewisePolyOn`, `IsTropicalMeromorphic` |
| `Papers.arxiv_2602_03500.Defs` | Section 2: local polynomials, jumps (`2a2`–`2a3`), entire functions | `rightPoly`, `leftPoly`, `HasExactTropDegree`, `polyDerivJump`, `tropJump`, `tropJump_fin_eq_mulVec`, `IsTropicalEntire`, `IsTropicalNowhereVanishingEntire` |
| `Papers.arxiv_2602_03500.Telescoping` | Section 2 Example 2.1, Proposition 2.2 (`p2.2`), Section 3 Lemma 3.1 (`3p1`–`3p4`) | `example1Fun`, `polyDerivJump_telescoping`, `right_telescoping`, `left_telescoping`, `jensen_sum_identity`, `tropJensen_ineq_of_entire`, `tropJensen_eq_of_nowhereVanishingEntire`, `example2ConverseFun` |
| `Papers.arxiv_2602_03500.Entire` | Section 2 Proposition 2.3 (`2p2.3`) | `exists_tropEntire_with_jumps`, `tropMeromorphic_div_tropEntire` |
| `Papers.arxiv_2602_03500.Basic` | Section 3: proximity, counting (`3aN`), characteristic, Jensen formula (`3j1`), First Main Theorem | `tropProximity`, `tropCounting`, `tropPartialCounting`, `tropChar`, `tropJensenFormula`, `tropChar_tropInv`, `tropChar_nonneg`, `tropChar_add_le`, `tropChar_mono_one` |
| `Papers.arxiv_2602_03500.PoissonJensen` | Section 3 Lemmas 3.1–3.2, Theorem 3.3 (`3pj`, `3j`), Example 3.4 (Table 1), integral formula (`3aN`) | `telescoping_right_eq`, `telescoping_left_eq`, `pjB`, `pjD`, `pjE`, `pjRegion`, `pjOmega_eq_piecewise`, `pjGamma_eq_piecewise`, `tropPoissonJensenFormula`, `tropJensenFormula_at_zero`, `example3Fun`, `tropUnintegratedCounting`, `tropCounting_eq_integral` |
| `Papers.arxiv_2602_03500.HyperExp` | Section 3 order/hyper-order, Definitions 3.6–3.7, Proposition 3.8 (`pro3.8`) | `tropOrder`, `tropHyperOrder`, `tropHyperExp`, `tropHyperExpN`, `tropHyperExpN_isTropicalEntire`, `tropHyperExpN_exactDeg`, `tropHyperExpN_hyperOrder` |
| `Papers.arxiv_2602_03500.WellDefined` | Section 4 Example 4.1, Definition 4.2 (`def4.2`), Lemmas 4.3–4.4 (`4.3.0`, `lemma4.3`) | `example4Fun`, `example4Fun_tropChar_not_mono`, `example4Fun_tropChar_not_convex`, `IsWellDefinedPoly`, `IsWellDefinedTropical`, `wellDefinedPoly_deriv_uniform_sign`, `tropCharLeftDeriv_nonneg`, `tropCharLeftDeriv_mono`, `tropChar_mono_of_wellDefined`, `tropChar_convexOn_of_wellDefined` |
| `Papers.arxiv_2602_03500.LogDeriv` | Section 4 Lemmas 4.5–4.6 (`lemma4.4`, `lemma4.5`), Theorem 4.7 (`theorem 4.6`), Corollary 4.8 (`cor4.7`) | `tropChar_linear_lower_bound_of_not_const`, `tropShift_sub_abs_le`, `halburdKorhonenTohge_shift_le`, `pointwise_tropLogDeriv_estimate`, `pointwise_tropLogDeriv_isLittleO`, `tropLogDeriv_lemma`, `tropLogDeriv_isLittleO` |
| `Papers.arxiv_2602_03500.HolomorphicCurve` | Section 5 Definition 5.1, Propositions 5.2–5.4 (`p5.2`–`p5.4`), Example 5.5, Theorem 5.6 (`theorem5.6`), Corollary 5.7 | `IsTropHolomorphicCurve`, `IsReducedRep`, `tropCartanChar`, `tropCartanChar_eq_of_reduced`, `tropCartanChar_pair_eq`, `tropChar_div_le_tropCartanChar`, `example5F0`, `example5F1`, `example5_cartan_isLittleO_counting`, `evalTropHomogPoly`, `tropSMT_homogPoly`, `evalTropFermatPoly`, `tropSMT_tropFermat_one` |
| `Papers.arxiv_2602_03500.FermatSMT` | Section 5 Theorem 5.8 (`theorem5.8`, `5f1`–`5f2`) | `evalOrdinaryFermatPoly`, `tropJump_pow_one`, `sum_tropCounting_pow_isBigO`, `tropSMT_ordinaryFermat`, `tropSMT_ordinaryFermat_of_isLittleO`, `tropSMT_ordinaryFermat_eps` |
| `Papers.arxiv_2602_03500.FermatSMTExamples` | Section 5 Examples 5.9–5.10 | `example59Curve`, `example59_upper_fails`, `example510F1`, `example510F2`, `example510G_counting_eq`, `example510H_counting_sharp_upper` |
| `Papers.arxiv_2602_03500.Casoratian` | Section 6 finite-roots warm-up (`6a111`, `6a222`), Lemma 6.1 | `tropCasoratian`, `tropCasoratian_meromorphic`, `tropCasoratian_entire_one`, `tropCasoratian_tropMul`, `finite_roots_casoratian_counting_bounds`, `finite_roots_casoratian_isLittleO` |
| `Papers.arxiv_2602_03500.TruncatedSMT` | Section 6 Theorem 6.2 (`theorem6.2`, `6f1`–`6f2`), Corollary 6.4 (`cor6.3`, `6f3`–`6f4`) | `tropShift_counting_diff_estimate`, `tropCasoratian_sub_diagShift_estimate`, `tropTruncatedSMT_estimate`, `tropTruncatedSMT_isLittleO`, `tropTruncatedSMT_one_estimate`, `tropTruncatedSMT_one_isLittleO` |
| `Papers.arxiv_2602_03500.TruncatedSMTExamples` | Section 6 Example 6.3 and Corollary 6.4 sharpness example | `example63Curve`, `example63_simplified_rhs_fails`, `sharpness64Curve`, `sharpness64_hyperOrder`, `sharpness64_cor63_fails` |

## Related formalizations

- [https://github.com/czdg7tg2jk-crypto/nth-tropical-nevanlinna-formalization](https://github.com/czdg7tg2jk-crypto/nth-tropical-nevanlinna-formalization) — Independent Lean 4 formalization referencing arXiv:2602.03500.

## Verification

Build and check the full paper umbrella and its supporting `PaperLib` module:

```bash
lake build PaperLib.Analysis.Nevanlinna.LogarithmicBorel
lake exe runLinter --no-build PaperLib.Analysis.Nevanlinna.LogarithmicBorel
lake exe module-system 'Papers.arxiv_2602_03500' PaperLib.Analysis.Nevanlinna.LogarithmicBorel
lake exe axioms --module 'Papers.arxiv_2602_03500'
lake exe axioms --module PaperLib.Analysis.Nevanlinna.LogarithmicBorel
```

## Source & Attribution

- **Title**: *n-th Tropical Nevanlinna Theory*
- **Author(s)**: Risto Korhonen, Chengliang Tan
- **Copyright**: Copyright © 2026 Risto Korhonen, Chengliang Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03500 (`arXiv:2602.03500v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
