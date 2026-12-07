# Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys (`arXiv:2609.38668v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys*
- **Author(s)**: Andrea Rondelli
- **Copyright**: Copyright © 2026 Andrea Rondelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38668 (`arXiv:2609.38668v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, corollaries, and quantitative bounds in Andrea Rondelli, *Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys* (`arXiv:2609.38668v1`, compiled source `Z-Sigil_version2.tex`). All declarations live inside `namespace Papers.arxiv_2609_38668` and are re-exported by `Papers/arxiv_2609_38668.lean`.

The formalization covers the mathematical content of Sections 2–14 and Appendices A–D, including the earlier collinearity exposure analysis, centered binomial tail bounds, negacyclic ring and flat Kähler torus bundle geometry, key generation, block/stream encryption and decryption, odd-modulus boundary analysis, family-conditioned stream correctness with the sharp Fourier-saddle exceptional-family bound, the augmented public lattice, Decisional Module-LWE and the two-route IND-CPA composition proof, partial-exposure direct-prefix and fragment-suppression laws, the known-key membership experiment, candidate-table decryption equivalence and work/depth comparison, integral orthogonal transport rigidity, and smooth vector-bundle lattice-preservation flatness. Concrete empirical benchmarks, reference script invocations, and SHA-3/SHAKE256 known-answer byte vectors are outside the abstract mathematical statements; the formalization parameterizes the hash/XOF layer via `DomainHash` and instantiates non-vacuity witnesses explicitly.

## Modules

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2609_38668/EarlierProposal.lean` | Section 2 collinearity, public scalar exposure, diagonal cancellation, and Section 4.2 noiseless key recovery. |
| `Papers/arxiv_2609_38668/CbdAndTail.lean` | Section 4.1 centered binomial distribution (`CBD_η`), moments, MGF, sub-Gaussianity, weighted Chernoff, and averaged Bernstein tail bounds. |
| `Papers/arxiv_2609_38668/NegacyclicAndBundle.lean` | Section 3 negacyclic rings, flat Kähler torus, `q`-torsion, key bundle (Def. 3.1), and plaintext-fed message walk and pullback bundle (Def. 3.2). |
| `Papers/arxiv_2609_38668/Scheme.lean` | Definition 4.1 (`keyGenPMF`), Sections 5–6.1 block/stream maps and inversion (Props. 5.1–5.2, Thm. 6.1, odd-modulus boundary), framing, Appendix A encodings, Section 11 sizes and non-injectivity. |
| `Papers/arxiv_2609_38668/AugmentedLattice.lean` | Section 7 augmented public lattice, determinant `q^D`, `IsZLattice`, Proposition 7.1 (`prop:planted`), and Section 7.2 invertibility degeneracy. |
| `Papers/arxiv_2609_38668/ModuleLwe.lean` | Section 8 Definition 8.1 (Decisional Module-LWE), finite-PMF distinguishing combinators, and row-projection monotonicity. |
| `Papers/arxiv_2609_38668/BlockNoise.lean` | Section 6.2 averaged error variance and Bernstein bound, and Lemma 6.2 (`lem:fixedkey`) fixed-key noise tail. |
| `Papers/arxiv_2609_38668/Security.lean` | Section 8 Lemma 8.2 (`lem:hybrid`) shared-matrix public-key hybrid reduction. |
| `Papers/arxiv_2609_38668/Composition.lean` | Section 8.1 pseudorandomness and IND-CPA game definitions, bit-guessing equivalence, and framing lift. |
| `Papers/arxiv_2609_38668/CompositionHybrids.lean` | Section 8.1 hybrid games interpolating between real and uniform ciphertexts over uniform public keys. |
| `Papers/arxiv_2609_38668/CompositionRoutes.lean` | Section 8.1 Route 1 (`(k + 1, k)`-MLWE) and Route 2 (`(k + T, k)`-MLWE) single-block distinguishers. |
| `Papers/arxiv_2609_38668/CompositionReduction.lean` | Section 8.1 Theorem 8.3 (`thm:composition`) pseudorandomness and IND-CPA bounds, Section 8.2 fixed-message improvement, default factors, and non-vacuity witness. |
| `Papers/arxiv_2609_38668/StreamCorrectness.lean` | Lemma 6.2 conditional MGF, Section 6.2 multi-block union bounds, Section 6.3 exact squared-norm law (`eq:Slaw`), and Section 14.1 polynomial ODE/recurrence (`eq:recurrence`). |
| `Papers/arxiv_2609_38668/ExceptionalFamily.lean` | Sharp Fourier-saddle analytic bound `16 * Pr(S ≥ 2400) < 2 ^ (-194)` at default parameters. |
| `Papers/arxiv_2609_38668/StreamBound.lean` | Section 6.3 Theorem 6.3 (`thm:stream`), Section 13.4 and Appendix D.4 conditional noise budgets, and Section 14.4 compression error bound. |
| `Papers/arxiv_2609_38668/PartialExposure.lean` | Section 9 Definition 9.1, Theorem 9.2 (`thm:prefix`), Section 9.1 multi-stream/padded recovery, Section 9.3 guessing bounds, Section 10.1 conditional divergence, and Appendix C Proposition C.1 (`prop:fragment`) and distinct keys visited. |
| `Papers/arxiv_2609_38668/MembershipTest.lean` | Section 9.2 membership test predicate, `1666 / 3329` residue counting, and quantitative false-negative/false-positive tail bounds. |
| `Papers/arxiv_2609_38668/Membership.lean` | Section 9.2 Proposition 9.3 (`prop:membership`) fixed-index membership experiment, two-hybrid Module-LWE reduction, and distinguishing gap. |
| `Papers/arxiv_2609_38668/CandidateTable.lean` | Section 10 candidate-table decryption equivalence (`eq:table`, Listing 4), work/depth comparisons (Appendix C.3), delayed divergence trace, and conditional min-entropy guessing bound. |
| `Papers/arxiv_2609_38668/Transport.lean` | Section 13.2 discrete connection and holonomy, Proposition 13.1 (`prop:isometry`), Corollary 13.2 (`cor:monomial`), Appendix D.2 chart/dual cocycles, and Appendix D.3 Proposition D.1 (`prop:normgap`). |
| `Papers/arxiv_2609_38668/LatticeFlatness.lean` | Appendix D.3 Proposition D.2 (`prop:flat`): smooth local lattice preservation forces zero curvature on a smooth real vector bundle. |

## Correspondence with Source (`Z-Sigil_version2.tex`)

| Paper Item (`Z-Sigil_version2.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_38668`) |
| --- | --- |
| Prop. 2.1 (`prop:collinear`, L260–269) | `earlierCipher_coord_ratio`, `earlierCipher_basis_invariant`, `earlierCipher_first_block_ratio`, `earlierCipher_int_gcd` |
| Prop. / Crit. 2.2 (`crit:scalar`, L273–275) | `public_scalar_exposure`, `bilinear_scalar_exposure` |
| Def. 3.1 (`def:bundle`, `eq:sections`, L317–337) | `KeyBundle`, `bundleProj`, `secretSection`, `errorSection`, `publicSection`, `publicSection_eq_fibreEndo_add_errorSection` |
| Def. 3.2 (`def:walk`, L339–345) | `DomainHash`, `chainState`, `blockSelector`, `blockMask`, `messageWalk`, `PullbackBundle`, `pullbackSecretSection` |
| Def. 4.1 (`def:keygen`, L419–424) | `keyGenPMF`, `cbdPolyPMF` |
| Prop. 5.1 (`prop:blockinv`, L470–475) | `decBlock_encBlock_of_margin`, `decBlockAt_encBlockAt_of_margin` |
| Prop. 5.2 (`prop:chaininv`, L477–482) | `decStream_encStream_of_margin`, `decStream_eq_of_margin_lt` |
| Thm. 6.1 (`thm:cancel`, `eq:cancel`, `eq:margin`, L574–587) | `decResidual_eq_encode_add_error`, `decodeCoeff_encode_add_eq`, `decodeCoeff_boundary_counterexample` |
| Lemma 6.2 (`lem:fixedkey`, `eq:fixedkey`, L626–634) | `fixedKeyError_expectation`, `fixedKeyError_variance`, `fixedKeyError_tail`, `fixedKeyError_mgf_le` |
| Thm. 6.3 (`thm:stream`, `eq:streambound`, L646–655) | `stream_failure_prob_le`, `stream_failure_prob_le_of_adversary`, `default_exceptional_family_bound`, `stream_failure_prob_default_lt` |
| Prop. 7.1 (`prop:planted`, `eq:planted`, L713–722) | `augLattice`, `isZLattice_augLattice`, `plantedPoint_mem_augLattice`, `norm_sq_target_sub_plantedPoint`, `plantedPoint_unique_closest` |
| Def. 8.1 (`def:mlwe`, L743–749) | `MlweSample`, `mlweRealPMF`, `mlweUniformPMF`, `mlweDistAdv`, `mlweAdv`, `mlweAdv_two_le_three` |
| Lemma 8.2 (`lem:hybrid`, L753–758) | `shared_matrix_hybrid_sum`, `shared_matrix_hybrid_avg`, `shared_matrix_hybrid` |
| Thm. 8.3 (`thm:composition`, `eq:advpr`, `eq:advcpa`, L769–793) | `prAdv_le`, `cpaAdv_le`, `cpaBitGuessAdv_le`, `framedPrAdv_le`, `framedCpaAdv_le`, `prAdv_fixedMessage_le` |
| Def. 9.1 (`def:prefix`, L815–817) | `exposedFrac`, `directPrefixLen` |
| Thm. 9.2 (`thm:prefix`, `eq:prefixlaw`–`eq:prefixmean`, L821–832) | `prob_directPrefixLen_eq`, `prob_directPrefixLen_eq_full`, `expectation_directPrefixLen_closed` |
| Prop. 9.3 (`prop:membership`, `eq:fn`, `eq:fp`, L906–919) | `membershipExpPMF`, `membership_falseNegative_le`, `membership_falsePositive_le`, `proposition_9_3_distinguishing_gap` |
| Sec. 10 (`eq:table`, Listing 4, L946–985) | `candidateTable`, `decStreamFromTable_eq_decStream`, `decMessageFromTable_eq_decMessage`, `candidateTableWork_eq`, `candidateTableDepth_eq` |
| Prop. 13.1 (`prop:isometry`, L1063–1068) | `IntegralOrthogonalGroup`, `signedPermEquivIntegralOrthogonal`, `card_integralOrthogonalGroup` |
| Cor. 13.2 (`cor:monomial`, L1070–1075) | `integral_isometry_of_preserves_sq_norm`, `monomialUnitSubgroup`, `monomialUnitSubgroup_isCyclic`, `natCard_monomialUnitSubgroup` |
| Prop. C.1 (`prop:fragment`, `eq:fragmean`–`eq:gfrag`, L1324–1337) | `directPrefixLen_le_baselineCount`, `baselineCount_hasLaw_binomial`, `expectation_baselineCount`, `fragment_suppression_ratio` |
| Prop. D.1 (`prop:normgap`, L1424–1429) | `isSignedPerm_of_det_ne_zero_of_opNorm_lt_sqrt_two`, `isSignedPerm_of_det_ne_zero_of_opNorm_le_budget` |
| Prop. D.2 (`prop:flat`, L1435–1440) | `HasLocalLatticeFrame`, `PreservesFibreLattice`, `curvatureTensor_eq_zero_of_lattice_preserving`, `curvatureForm_eq_zero_of_lattice_preserving` |

## Formalization Notes

Source: Andrea Rondelli, *Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys* (`arXiv:2609.38668v1`, `Z-Sigil_version2.tex`).
