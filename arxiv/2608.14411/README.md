# Detecting Essential Ideals in Polynomial Rings (`arXiv:2608.14411`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amartya Goswami and Luca Mesiti, *Detecting Essential Ideals in Polynomial Rings* (`arXiv:2608.14411`).

## Source & Attribution

- **Title**: *Detecting Essential Ideals in Polynomial Rings*
- **Author(s)**: Amartya Goswami, Luca Mesiti
- **Copyright**: Copyright © 2026 Amartya Goswami, Luca Mesiti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14411 (`arXiv:2608.14411v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, and remarks in Sections 2–4 of `arXiv:2608.14411` for multivariate polynomial rings `MvPolynomial Λ R` with an arbitrary variable index type `Λ` over nonzero commutative unital coefficient rings `R` (matching the standing assumption in Section 1 of the paper). Every declaration is proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Guide

- [`Papers/arxiv_2608_14411.lean`](Papers/arxiv_2608_14411/): top-level module re-exporting all formalization modules under `namespace Papers.arxiv_2608_14411`.
- [`Papers/arxiv_2608_14411/GeneralNoetherian.lean`](Papers/arxiv_2608_14411/GeneralNoetherian.lean) (Section 2):
  - `isEssential_iff_forall_annihilator_contentIdeal_ne_bot`: McCoy zero-divisor essentiality criterion over arbitrary nonzero commutative rings.
  - `exists_smul_ne_zero_annihilator_contentIdeal_mem_associatedPrimes`, `isEssential_iff_forall_annihilator_contentIdeal_mem_associatedPrimes`: reduction of the test class to polynomials whose content annihilator lies in `associatedPrimes R R` when `R` is Noetherian.
  - `isEssential_mvPolynomial_iff_ne_bot_of_isDomain`, `noetherian_testClass_subset_general_testClass`, `finite_associatedPrimes`: domain specialization, test-class comparison, and finiteness of associated primes.
  - `exists_mem_associatedPrimes_contentIdeal_le`: prime containment of content ideals of Noetherian test polynomials.
  - `isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes`, `isEssential_of_cm`, `isEssential_of_isReduced`, `exists_mem_minimalPrimes_contentIdeal_le` (`\label{theorconditionS1}` and Section 2.2 Proposition): reduction to minimal primes under Serre's condition `(S_1)`, with specializations to Noetherian Cohen–Macaulay and Noetherian reduced rings.
- [`Papers/arxiv_2608_14411/ArtinianGorenstein.lean`](Papers/arxiv_2608_14411/ArtinianGorenstein.lean) (Section 3):
  - `socle_eq_socle_jacobson_of_isArtinianRing`, `isEssential_iff_forall_contentIdeal_le_socle`: socle characterization over Artinian rings.
  - `associatedPrimes_eq_setOf_isMaximal_of_isArtinianRing`, `socle_eq_iSup_annihilator_isMaximal`: associated primes versus maximal ideals and socle decomposition.
  - `isEssential_iff_forall_contentIdeal_le_annihilator_maximalIdeal`, `annihilator_contentIdeal_mem_ass_iff_le_annihilator_maximalIdeal` (`\label{corollartinianlocal}` and Section 3 Proposition): Artinian local characterization and test-class equivalence.
  - `isEssential_iff_inf_span_C_ne_bot_of_isGorensteinArtin`: single-constant-ideal detection over Gorenstein Artinian local rings.
  - `mvPolynomialPiRingEquiv`, `isEssential_pi_mvPolynomial_iff`, `isEssential_iff_forall_map_proj_of_ringEquiv_pi`: finite product decomposition of polynomial essentiality.
  - `exists_socle_generator_of_ringEquiv_pi_isGorensteinArtin`, `isEssential_iff_forall_inf_span_C_idem_mul_ne_bot`: global Gorenstein Artinian socle generator and essentiality criterion.
  - `isEssential_zmod_iff`: prime-factor essentiality criterion over `ZMod n` (`n > 1`).
- [`Papers/arxiv_2608_14411/ExcellentCompletions.lean`](Papers/arxiv_2608_14411/ExcellentCompletions.lean) (Section 4):
  - `associatedPrimes_flat_eq_biUnion`, `isReduced_adicCompletion_of_isGRing`, `isReduced_adicCompletion_quotient_map`, `associatedPrimes_adicCompletion_eq`, `isEssential_iff_forall_annihilator_contentIdeal_mem_minimalPrimes_map`: essential-ideal detection over ideal-adic completions `AdicCompletion I A` of excellent rings `A`.
