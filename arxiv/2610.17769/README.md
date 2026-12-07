# Quandles with Isomorphic Representation Categories (`arXiv:2610.17769v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Mohamad Maassarani, *"Quandles with isomorphic representation categories"* (`arXiv:2610.17769v1`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Quandles with isomorphic representation categories*
- **Author(s)**: Mohamad Maassarani
- **Copyright**: Copyright © 2026 Mohamad Maassarani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17769 (`arXiv:2610.17769v1`); arXiv math.QA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, and examples in the compiled manuscript `Quandles_with_isomorphic_representation_categories.tex` (lines 58–193), verified unconditionally in Lean under standard Lean axioms:

- **Section 1**: Quandles (`Quandle`), conjugation quandles (`Quandle.Conj`), enveloping groups (`Rack.EnvelGroup`), finite-dimensional `k`-linear quandle representation categories (`Quandle.FDRep k Q`), the unbundled 1-to-1 correspondence and Hom bijection between representations of `Q` and `Rack.EnvelGroup Q` (Proposition 1.1), and the strict isomorphism in `Cat` between `Quandle.FDRep k Q` and `FDRep k (Rack.EnvelGroup Q)` whose mutually inverse functors are `Additive`, `Linear k`, and `Monoidal` (Proposition 1.2).
- **Section 2**: Injective quandles (`Rack.IsInjective`), the conjugation-image subquandle `Rack.envelRange Q` for finite non-injective quandles together with a concrete `3`-element non-injective finite quandle `ThreeElemQuandle` (Proposition 2.1), dual quandles `Qᵐᵒᵖ` and preservation of enveloping groups, representation categories, and injectivity (Proposition 2.2), and finite injective Alexander quandles `Al(A, t)` (`Nat.Coprime t (Nat.card A)`), the explicit non-isomorphic dual pair `Al(ZMod 5, 2)` and `Al(ZMod 5, 3)`, and the general prime-modulus family `Al(ZMod p, t)` with `t ^ 2 ≠ 1` modulo `p` (Example 2.3).

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.1–1.4, Proposition 1.1 | `Papers/arxiv_2610_17769/EnvelopingAndRep.lean` | `repEquivEnvelGroupRep`, `intertwinerToEnvelGroup`, `intertwinerBijective` |
| Section 1.4, Proposition 1.2 | `Papers/arxiv_2610_17769/EnvelopingAndRep.lean` | `fdRepIsoEnvelGroup`, `fdRepEquivEnvelGroup`, `instAdditiveFdRepIsoHom`, `instLinearFdRepIsoHom`, `instMonoidalFdRepIsoHom` |
| Section 2 carriers & examples | `Papers/arxiv_2610_17769/Defs.lean` | `ThreeElemQuandle`, `card_threeElemQuandle`, `coprimeMulAddAut`, `finiteAbelianAlexander`, `zmod5Two`, `zmod5Three` |
| Section 2, Proposition 2.1 | `Papers/arxiv_2610_17769/DualityAndQuotient.lean` | `not_equiv_envelRange`, `envelRange_isInjective`, `fdRepIsoEnvelRange`, `not_isInjective_threeElemNonInjectiveQuandle`, `threeElemNonInjectiveQuandle_witness`, `threeElemNonInjectiveQuandle_card_and_witness` |
| Section 2, Proposition 2.2 | `Papers/arxiv_2610_17769/DualityAndQuotient.lean` | `envelGroupIsoOpposite`, `fdRepIsoOpposite`, `isInjective_iff_opposite` |
| Section 2, Example 2.3 | `Papers/arxiv_2610_17769/AlexanderExamples.lean` | `finiteAbelianAlexander_isInjective`, `finiteAbelianAlexanderZModEquiv`, `zmod5TwoDualEquivThree`, `zmod5Two_not_equiv_three`, `zmod5Two_envelGroupIso_three`, `zmod5Two_fdRepIso_three`, `primeAlexanderDual_not_equiv`, `primeAlexander_not_equiv_opposite`, `primeAlexanderNat_not_equiv_opposite`, `primeAlexander_envelGroupIso_dual`, `primeAlexander_fdRepIso_dual` |
| Section 2 umbrella re-export | `Papers/arxiv_2610_17769/NonIsomorphicExamples.lean` | Re-exports `Defs`, `DualityAndQuotient`, and `AlexanderExamples` |
| Reusable quandle representation & injectivity library | `PaperLib/Algebra/Quandle/Representations.lean`, `PaperLib/Algebra/Quandle/Injectivity.lean` | `RackAction`, `Quandle.FDRep`, `RackAction.catIsoActionEnvelGroup`, `Rack.IsInjective`, `Rack.EnvelGroup.envelRangeEquiv`, `Rack.EnvelGroup.oppositeEquiv`, `Quandle.Alexander.toEnvelGroup_injective`, `Quandle.Alexander.zmod_prime_equiv_iff` |
