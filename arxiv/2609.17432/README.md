# Normal sequences without strongly normal subsequences (`arXiv:2609.17432`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Normal sequences without strongly normal subsequences*
- **Author(s)**: Jerzy Kąkol
- **Copyright**: Copyright © 2026 Jerzy Kąkol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17432 (`arXiv:2609.17432v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all mathematical definitions, constructions, propositions, theorems,
corollaries, structural remarks, and equivalence observations across Sections 1–4 of
`Kakol_normal_sequences_revised.tex` (`arXiv:2609.17432`).
All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without additional axioms or `sorry`. Note that Corollary 3.2 includes the conditional ZFC
consequences of `CH` (`Cardinal.ContinuumHypothesis`), `𝔟 > ℵ₁`, `MA(ℵ₁)`
(`Cardinal.MartinsAxiom (Cardinal.aleph 1)`), and `MA + ¬CH` (`Cardinal.MartinsAxiomFull`); as in
the paper, the metamathematical relative consistency of `CH` and `MA + ¬CH` with ZFC is noted as
metatheoretic background rather than a formal object-level axiom.

## Module Map

- `Papers/arxiv_2609_17432.lean` — Root umbrella importing all formalization leaves.
- `Papers/arxiv_2609_17432/Defs.lean` — Core definitions (`IsNormalSequence`,
  `summabilityDomain`, `IsStronglyNormalSequence`, `subseqSummabilityDomain`,
  `HasStronglyNormalSubseqProp`, `thresholdCardinal`) and basic lemmas
  (`IsStronglyNormalSequence.isNormalSequence`, `infDist_eq_one_of_norm_functional_tendsto`).
- `Papers/arxiv_2609_17432/Construction.lean` — Section 2 Proposition 2.1 (`constructionSeq`,
  `norm_constructionSeq`, `tendsto_toWeakSpace_constructionSeq_zero`,
  `norm_constructionPartialSum`, `infDist_single_subseqSummabilityDomain_constructionSeq`,
  `prop_construction`).
- `Papers/arxiv_2609_17432/LargeSets.lean` — Section 1–2 Theorem A (`restrictLpOne`,
  `extendDualByZero`, `exists_weaklyNull_normalSequence_no_stronglyNormal_subseq`,
  `not_hasStronglyNormalSubseqProp_of_continuum_le`,
  `not_forall_normalSequence_has_stronglyNormal_subseq`).
- `Papers/arxiv_2609_17432/DomainRemarks.lean` — Section 2 Remarks 2.2 and 2.3 (`domainBasisVec`,
  `linearIsometryEquiv_lp_continuum_closure_span_domainBasisVec`,
  `closure_span_domainBasisVec_le_subseqSummabilityDomain`,
  `not_separableSpace_subseqSummabilityDomain`,
  `single_mem_subseqSummabilityDomain_of_finite_inter`, `exists_isStronglyNormalSequence_lp_one`,
  `isCompact_of_isCompact_toWeakSpace_lp_one`, `not_wcg_lp_one_of_uncountable`).
- `Papers/arxiv_2609_17432/CardinalBounds.lean` — Section 3 Proposition 3.1
  (`exists_stronglyNormalSequence_subseq_of_topologicalDensity_lt_boundingNumber`),
  `topologicalDensity_lp_one_eq`, Theorem B (`thm_bounds`), Corollary 3.2 (`cor_independence`),
  and bounds/monotonicity for `thresholdCardinal` and Problem 3.3 equivalence
  (`not_hasStronglyNormalSubseqProp_aleph_one_of_eq_iff_iff_lt`).
- `Papers/arxiv_2609_17432/CoinitialObstruction.lean` — Section 3 Proposition 3.5 (`AlmostSubset`,
  `mk_eq_continuum_of_forall_infinite_exists_almostSubset`) and the harmonic distance obstruction
  along `A ⊆* B` (`count_nth_inter_le_add_ncard`, `norm_constructionPartialSum_inter_le`,
  `harmonicPartial_sub_le_re_constructionPartialSum_inter_single`,
  `infDist_single_subseqSummabilityDomain_of_almostSubset`).
- `Papers/arxiv_2609_17432/WeakL2Space.lean` — Section 4 weak-`ℓ₂` Marcinkiewicz Banach sequence
  space `WeakL2Space` and coordinate functionals `coordFunctional` (`norm_coordFunctional`,
  `norm_sum_smul_coordFunctional_le`).
- `Papers/arxiv_2609_17432/MarcinkiewiczSubseq.lean` — Section 4 Proposition 4.1
  (`tendsto_toWeakSpace_coordFunctional`, `isNormalSequence_coordFunctional`,
  `infDist_marcinkiewiczVec_subseqSummabilityDomain`,
  `not_isStronglyNormalSequence_coordFunctional_subseq`, `lpTwoToWeakL2`, `not_hasSchurProperty`,
  `prop_marcinkiewicz_not_isomorphic_lp_one`, `prop_marcinkiewicz`).
