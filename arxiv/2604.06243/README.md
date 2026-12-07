# The Thue-Morse Transform (`arXiv:2604.06243`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Benoît Cloitre, *The Thue-Morse Transform*, `arXiv:2604.06243` (compiled TeX source `TM_transform_New_english_V44.tex`).

## Source & Attribution

- **Title**: *The Thue-Morse Transform*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2026 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06243 (`arXiv:2604.06243v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems, corollaries, and concrete examples in the compiled manuscript (Notations & Definitions, Sections 1–6).

## Section-to-Module Map

| Source section | Primary Lean declarations | Module |
|---|---|---|
| Notations & §1 (Introduction) | `InDomain`, `zeroPos`, `onePos`, `rankIn`, `tmTransform`, `tmTransform_unique`, `inDomain_tmTransform` | [`Basic.lean`](Papers/arxiv_2604_06243/Basic.lean) |
| §2 (Thue-Morse orbit, comb. & alg. proofs) | `orbit`, `orbit_one_eq_thueMorse`, `isPairBalanced_orbit`, `choose_mod_two_eq_one_iff_land_eq_zero`, `binXorMask`, `orbit_eq_binXorMask`, `sigmaWord`, `InCalS`, `bijOn_tmTransform_inCalS`, `orbit_eq_binXorMask_alg`, `orbit_vertical_const_zero_one`, `orbit_vertical_periodic` | [`Basic.lean`](Papers/arxiv_2604_06243/Basic.lean) |
| §3 (Prouhet-Tarry-Escott identities) | `IsPTESolution`, `IsIdealPTESolution`, `signedGenPoly_eq_prod`, `rootMultiplicity_one_signedGenPoly`, `isPTESolution_xorFinset`, `isPTESolution_orbit`, `isPTESolution_zeroPos_onePos_orbit`, `isPTESolution_orbit_two`, `not_isIdealPTESolution_orbit_two` | [`ProuhetTarryEscott.lean`](Papers/arxiv_2604_06243/ProuhetTarryEscott.lean) |
| §4 (Generalized evil & odious composition) | `odiousSeq`, `evilSeq`, `uvSeq`, `odiousSeq_eq`, `evilSeq_eq`, `correctionSet`, `correctionFn`, `orbit_four_mul_add_two`, `xor_decide_land_even_shift`, `correctionFn_even`, `correctionFn_odd`, `uvSeq_comp` | [`Composition.lean`](Papers/arxiv_2604_06243/Composition.lean) |
| §4 (`2`-automaticity of `c_m`) | `isAutomatic_correctionFn_zero`, `isAutomatic_correctionFn` | [`ComplexityClosedForm.lean`](Papers/arxiv_2604_06243/ComplexityClosedForm.lean) |
| §5 (Morphic structure of iterates) | `clog2`, `blockExp`, `blockLen`, `localPattern`, `orbit_block_split`, `orbitMorphism`, `fixedPoint_orbitMorphism`, `isPureMorphic_orbit`, `isMorphic_orbit`, `isAutomatic_orbit`, `localSignedPoly_eq_prod`, `rootMultiplicity_localSignedPoly_one` | [`Morphic.lean`](Papers/arxiv_2604_06243/Morphic.lean) |
| §6.1.1 (Derivative word & reduction) | `derivWord`, `gammaFn`, `derivWord_eq_gammaFn`, `thetaPattern`, `etaBit`, `no_false_false_derivWord`, `wordComplexity_eq_two_mul_derivComplexity`, `SynchronizesAt`, `derivComplexity_desubstitution`, `wordComplexity_recurrence_zero_of_sync`, `wordComplexity_recurrence_pos_of_sync` | [`Derivative.lean`](Papers/arxiv_2604_06243/Derivative.lean) |
| §6.1.2–§6.1.3 & §6.1 Theorem (Synchronization & recurrence) | `derivMorphism`, `fixedPoint_derivMorphism`, `derivWord_two_pow_next_false_gap`, `synchronizesAt_two_pow`, `thetaPeriod`, `hasPeriod_thetaWord`, `minimalPeriod_thetaWord`, `punctured_translation_const`, `synchronizesAt_derivWord`, `wordComplexity_recurrence_zero`, `wordComplexity_recurrence_pos` | [`Synchronization.lean`](Papers/arxiv_2604_06243/Synchronization.lean) |
| §6.2 (Initial values & closed forms) | `derivComplexity_two_pow_le`, `derivComplexity_two_pow_gt`, `derivComplexity_two_pow_first_branch`, `derivComplexity_two_pow_second_branch`, `wordComplexity_two_pow_initial`, `intCast_wordComplexity_two_pow`, `wordComplexity_two_first_values`, `wordComplexity_three_recurrence_zero`, `wordComplexity_three_recurrence_pos`, `wordComplexity_three_seed`, `wordComplexity_three_32` | [`ComplexityClosedForm.lean`](Papers/arxiv_2604_06243/ComplexityClosedForm.lean) |

## Verification

All Lean 4 modules build without warnings or `sorry` placeholders and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
