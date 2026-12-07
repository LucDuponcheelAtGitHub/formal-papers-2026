# Formalization of `arXiv:2604.24412v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dömötör Pálvölgyi, *"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1` / `arXiv:2604.24412v1`, `h_heavy_polychromatic_paper_final_v11.tex`, submitted 27 April 2026), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` hypergraph and probability carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Note on polychromatic coloring of hereditary hypergraph families II*
- **Author(s)**: Dömötör Pálvölgyi
- **Copyright**: Copyright © 2026 Dömötör Pálvölgyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.24412 (`arXiv:2604.24412v1` / `arXiv:2604.24412v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2604_24412` and are re-exported by [`Papers/arxiv_2604_24412.lean`](Papers/arxiv_2604_24412/):

- [`Defs.lean`](Papers/arxiv_2604_24412/Defs.lean): `h`-heaviness (`IsHeavy`), hypergraph trace (`trace`, wrapping `Hypergraph.trace`), restricted subhypergraphs (`IsRestrictedSubhypergraph`), `h`-heavy part (`heavyPart`), polychromatic `k`-coloring (`IsPolychromaticColoring`, `IsPolychromaticColorable`), equivalence with `Hypergraph.IsTwoColorable` and `Hypergraph.HasPropertyB` for `k = 2`, and non-vacuity separation witnesses on `Fin 3`.
- [`Complement.lean`](Papers/arxiv_2604_24412/Complement.lean): conditions `(K1)`–`(K3)` (`PropertyK1`, `PropertyK2`, `PropertyK3`), the complement construction (`complementAux`, `complementHypergraph`), `(2 * h - 1)`-uniformity (`complementHypergraph_isUniform`), **Lemma 3 (`lem:sufficient`)** (`complementHypergraph_no_polychromatic_three_coloring`, `complementHypergraph_heavy_restricted_twoColorable`, `complementHypergraph_properties_of_K123`), the SplitMix64 family (`finsetBitmask`, `splitMixSigma`, `appendixMaskMem`, `appendixFamily`), and **Theorem 1 (`thm:h3`)** (`exists_five_uniform_no_polychromatic_three_coloring`).
- [`Random.lean`](Papers/arxiv_2604_24412/Random.lean): Section 2 union-bound functional `phiBound` ($\Phi_h(q)$), probabilistic existence via product Bernoulli measure (`exists_K_of_phiBound_lt_one`), exact rational evaluations for `9 ≤ h ≤ 30` (`exists_K_of_nine_le_le_thirty`), analytic exponential/ratio estimates at `q = 7 / 20` for `h ≥ 31` (`phiBound_lt_one_of_thirty_one_le`), and **Lemma 4 (`lem:large`)** (`exists_K_of_nine_le`, `exists_K_of_nine_le_of_card`).
- [`Barrier.lean`](Papers/arxiv_2604_24412/Barrier.lean): Section 3 covering-design barrier analysis (`m = 2 * h + c`, `n = 3 * h + 3 * c + 2`), realization expectation asymptotics (`isTheta_blocks_ratio`), central binomial growth (`isTheta_log_central_choices`), non-`2`-colorability when all `(h - 1)`-intersections in a `(2 * h - 1)`-set are realized (`not_isPolychromaticColorable_two_trace_of_all_inter_realized`), and **Problem 6 (`prob:2h`)** (`Problem2hProp`, `problem2h_no_witness_zero`, `problem2h_no_witness_one`, `problem2hProp_iff_exists_ge_two`, `exists_complement_barrier_witness`).
- [`FiniteChecker.lean`](Papers/arxiv_2604_24412/FiniteChecker.lean): bitmask tree enumeration (`allMasksAll`, `allMasksCount`, `recAll`, `recCount`), single-bit step combinators (`allMasksAll_step`, `allMasksCount_step`, `recAll_step`, `recCount_step`), `PropertyK1` and `PropertyK2` bitmask checkers (`checkK1Bits`, `checkK2Bits`, `recK1`, `recK2`), union-pruned star pools (`StarPool`, `recAny`), and soundness theorems (`propertyK1_of_recAll`, `propertyK2_of_recAll`, `propertyK3_of_recAll`, `card_appendixFamily_of_recCount`).
- [`FiniteSmall4567.lean`](Papers/arxiv_2604_24412/FiniteSmall4567.lean): Appendix A (`app:finite`) kernel verification of `PropertyK1`–`PropertyK3` and exact cardinalities `|K_h|, |G_h|` for `4 ≤ h ≤ 7`.
- [`FiniteH8Cert.lean`](Papers/arxiv_2604_24412/FiniteH8Cert.lean) and [`FiniteH8Shard0.lean`](Papers/arxiv_2604_24412/FiniteH8Shard0.lean)–[`FiniteH8Shard7.lean`](Papers/arxiv_2604_24412/FiniteH8Shard7.lean): Appendix A union-pruned `StarPool` certificate (`poolU8`, `3,433` `7`-subsets of `Fin 23`, `allValid_poolU8`) and top-`3`-bit shard verifications for `h = 8, n = 23, s_8 = 3, t_8 = 470000`.
- [`Main.lean`](Papers/arxiv_2604_24412/Main.lean): assembled `h = 8` properties and cardinalities (`|K_8| = 230726`, `|G_8| = 259588`), **Lemma 7 (`lem:small`)** (`propertyK123_appendixWitnessFamily_small`, `exists_K_of_four_le_le_eight`), **Theorem 2 (`thm:main`)** (`exists_two_mul_sub_one_uniform_no_polychromatic_three_coloring`, `exists_two_mul_sub_one_uniform_isTwoColorable`, `exists_two_mul_sub_one_uniform_hasPropertyB`), and the combined `h ≥ 3` theorem (`exists_two_mul_sub_one_uniform_of_three_le`).

## Scope

- Every definition, construction, numbered lemma, theorem, corollary, open problem statement, and appendix parameter/cardinality entry in `h_heavy_polychromatic_paper_final_v11.tex` is formalized in Lean 4 and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Appendix B (`h_heavy_auxiliary_verifier.py`) and Appendix C (informal prompting history) are auxiliary non-theorem code and historical commentary sections; the mathematical verifications they describe (the finite checks for `4 ≤ h ≤ 8` and union-bound evaluations for `9 ≤ h ≤ 30`) are formalized and verified directly in the Lean kernel.
