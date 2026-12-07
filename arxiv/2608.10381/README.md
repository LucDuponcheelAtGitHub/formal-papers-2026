# Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jinyu Lin and Xiaodong Wang, *Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields* (`arXiv:2608.10381v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields*
- **Author(s)**: Jinyu Lin, Xiaodong Wang
- **Copyright**: Copyright © 2026 Jinyu Lin, Xiaodong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10381v1 (`arXiv:2608.10381v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion Formalization Notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and remark in the compiled paper is formalized inside `namespace Papers.arxiv_2608_10381`. In particular, the cited external result of Rickard (2020) on the bounded-sequence group `A` over `ℤ[√2]` (`A ≃+ A × ℤ²` and `A ≇ A × ℤ`) is also proved completely from first principles in `RickardGroup.lean`.

## Module Map

- [`Papers/arxiv_2608_10381.lean`](Papers/arxiv_2608_10381/): Top-level export module.
- [`Papers/arxiv_2608_10381/Defs.lean`](Papers/arxiv_2608_10381/Defs.lean): Rational group fields `K_k(G) = Frac(k[G])`, formal monomials, monomial subgroups `k^× X^G`, monomial defect groups `Δ_k(G)` (Definition 4.1), functoriality, and Lemma 4.3 (`monomialDefectMap_injective`, `monomialDefectSubgroupMap_injective`).
- [`Papers/arxiv_2608.10381/FreeAbelian.lean`](Papers/arxiv_2608_10381/FreeAbelian.lean): Transfinite continuous filtration criterion for free abelian groups and Lemma 4.2 (`moduleFree_of_addSubgroup`, `moduleFree_additive_of_subgroup`, `moduleFree_additive_of_injective`).
- [`Papers/arxiv_2608_10381/TranscendenceDegree.lean`](Papers/arxiv_2608_10381/TranscendenceDegree.lean): Quotient rational rank `quotientRatRank`, Section 2 Lemma 2.1 (`trdeg_rationalGroupField_eq_quotientRatRank`), and pure transcendental stabilization equivalences `K_k(G × ℤ^{(I)}) ≃+* Frac(K_k(G)[X_i : i ∈ I])`.
- [`Papers/arxiv_2608.10381/PuiseuxQuotient.lean`](Papers/arxiv_2608_10381/PuiseuxQuotient.lean): Section 3 Lemma 3.1 (`puiseuxQuotient_free`, `canonicalPuiseuxQuotient_free`, `monomialDefect_rat_free`): freeness of the one-variable Puiseux quotient `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)` in characteristic zero.
- [`Papers/arxiv_2608.10381/PuiseuxCharP.lean`](Papers/arxiv_2608_10381/PuiseuxCharP.lean): Remark 4.6 (`charPPuiseuxHom_injective`, `not_moduleFree_dyadicSubgroup`, `not_moduleFree_puiseuxQuotient_charP`, `not_moduleFree_puiseuxQuotient_of_charP_pos`, `not_moduleFree_canonicalPuiseuxQuotient_charP`): embedding of `ℤ[1/p]` into `P(F, t)` and non-freeness in characteristic `p > 0`.
- [`Papers/arxiv_2608.10381/MonomialDefect.lean`](Papers/arxiv_2608_10381/MonomialDefect.lean): Section 4 Proposition 4.4 (`monomialDefect_divisible_free`) and Theorem 4.5 (`monomialDefect_free`).
- [`Papers/arxiv_2608.10381/RickardGroup.lean`](Papers/arxiv_2608_10381/RickardGroup.lean): Self-contained proof of Rickard's bounded-sequence group `A` over `ℤ[√2]` (`RickardGroup`, `rickardGroupEquivProdIntSq`, `isEmpty_rickardGroup_addEquiv_prod_int`).
- [`Papers/arxiv_2608.10381/Reconstruction.lean`](Papers/arxiv_2608_10381/Reconstruction.lean): Section 5 Theorem 5.1 (`two_frame_reconstruction`), Section 1 Theorem 1.1 (`reconstruction_iff`), and Section 6 Corollaries 6.1 (`stabilization_profile_iff`, `stabilization_profile_fractionRing_iff`) and 6.2 (`dimension_two_field_stabilization`, `dimension_two_field_stabilization_ratFunc`, `exists_field_equiv_ratFunc_two_not_one`).

## Correspondence with Source Paper

| Source Item | Lean Declaration (`Papers.arxiv_2608_10381.*`) |
| --- | --- |
| Theorem 1.1 (`thm:intro-main`) | `reconstruction_iff` |
| Lemma 2.1 (`lem:rank-trdeg`) | `trdeg_rationalGroupField_eq_quotientRatRank`, `trdeg_rationalGroupField_rat_eq_quotientRatRank` |
| Lemma 3.1 (`lem:puiseux-free`) | `puiseuxQuotient_free`, `canonicalPuiseuxQuotient_free`, `monomialDefect_rat_free` |
| Definition 4.1 | `MonomialDefect`, `monomialSubgroup`, `monomialDefectMk` |
| Lemma 4.2 (`lem:subgroup-free`) | `moduleFree_of_addSubgroup`, `moduleFree_additive_of_subgroup`, `moduleFree_additive_of_injective` |
| Lemma 4.3 (`lem:defect-injective`) | `monomialDefectMap_injective`, `monomialDefectSubgroupMap_injective` |
| Proposition 4.4 (`prop:defect-vector-space`) | `monomialDefect_divisible_free` |
| Theorem 4.5 (`thm:defect-free`) | `monomialDefect_free` |
| Remark 4.6 (`rem:char-p`) | `charPPuiseuxHom_injective`, `not_moduleFree_dyadicSubgroup`, `not_moduleFree_puiseuxQuotient_charP`, `not_moduleFree_puiseuxQuotient_of_charP_pos`, `not_moduleFree_canonicalPuiseuxQuotient_charP` |
| Theorem 5.1 (`thm:reconstruction`) | `two_frame_reconstruction` |
| Corollary 6.1 (`cor:stabilization`) | `stabilization_profile_iff`, `stabilization_profile_fractionRing_iff` |
| Corollary 6.2 (`cor:field-example`) | `dimension_two_field_stabilization`, `dimension_two_field_stabilization_ratFunc`, `exists_field_equiv_ratFunc_two_not_one` |

## Formalization Notes

There are zero mathematical divergences between the Lean 4 formalization and the source preprint: every definition, lemma, proposition, theorem, corollary, and remark (including Remark 4.6 and Rickard's bounded-sequence group theorem) is formalized faithfully under standard Lean axioms.

Source: Jinyu Lin and Xiaodong Wang, *Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields*, `arXiv:2608.10381`.
