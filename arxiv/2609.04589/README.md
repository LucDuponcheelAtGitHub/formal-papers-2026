# Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All mathematical definitions, identities, lemmas, propositions, explicit quaternary Legendre
pairs (`42`, `46`, `52`, `58`, `66`, `72`, `80` and `34`, `74`, `82`, `122`, `158`), reversible
witnesses (`10`, `26`), Diophantine and compressed-row censuses (`52`, `66`, `72`), and structural
audits (`42`, `46`, `52`) in `main.tex` (`arXiv:2609.04589`) agree
with the formalized Lean 4 statements.

## Source & Attribution

- **Title**: *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80*
- **Author(s)**: Nikita Lebedev
- **Copyright**: Copyright © 2026 Nikita Lebedev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04589 (`arXiv:2609.04589v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the mathematical reductions, explicit quaternary Legendre pairs,
Hadamard matrix constructions, Diophantine and compressed-row censuses, and structural audits
of Nikita Lebedev's preprint `arXiv:2609.04589` in Lean 4 strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

### What is proved in Lean

* **Explicit pairs & Hadamard matrices (Section 2, Section 7, Appendix A)**:
  - All seven newly settled normalized reversible pairs at lengths `42, 46, 52, 58, 66, 72, 80`
    (`seqA42`–`seqB80`, `isQuaternaryLegendrePair_42`–`isQuaternaryLegendrePair_80`,
    `exists_qlp_42_46_52_58_66_72_80`), their exact normalization sums (`sums_*`), inverse
    Gray-row reflection symmetries (`reversible_*`), midpoint power-spectral splits
    (`midpoint_psd_*`), and implied quaternary Hadamard matrices of orders
    `86, 94, 106, 118, 134, 146, 162` and binary Hadamard matrices of orders
    `172, 188, 212, 236, 268, 292, 324`.
  - All five recorded pairs at already-resolved lengths `34, 74, 82, 122, 158`
    (`KnownPairs.lean`), including swap normalization (`74, 82, 122, 158`), realness of one word,
    midpoint splits, reversibility at `74, 82`, and literal asymmetry (`not_even_34`) at `34`.
  - Reversible witnesses at lengths `2`, `10`, and `26` (`qlp_two_reversible_witness`,
    `Structure.lean`).
* **Reductions & boundary theory (Section 3, Section 4, Section 7)**:
  - Total PAF sum identity, `even_length_normalization`, frequency-zero sharpness
    (`psd_without_zero_freq_insufficient`), spectral duality `qlp_iff_powerSpectralDensity`,
    and the midpoint Diophantine identity `midpoint_equation`.
  - Gray bijection (`gray_map_bijection`), PAF expansion (`gray_paf_expansion`), symmetric
    cross-correlation Lemma (`sym_cross_corr_eq`), asymmetric counterexample
    (`asymmetric_four_row_counterexample`), reversible four-row binary PAF equivalence and
    supplementary difference family equivalence (`symmetric_gray_row_qlp_iff`,
    `symmetric_gray_row_sdf_iff`, `qlp_sdf_parameter_double_count`).
  - Gray-row even/odd subsequence sums (`gray_row_even_odd_sums`) and divisor compression
    identities (`divisor_compression_even`, `divisor_compression_paf`,
    `divisor_compression_energy`, integer forms `divisor_compression_int_*`).
  - Jedwab–Pender second-family prime-power applicability list below `83` and exact obstruction
    at `p = 83` (`165 = 3 * 5 * 11`, `jedwab_pender_second_family_admissible_primes`,
    `jedwab_pender_second_family_fails_at_83`).
* **Censuses & structural audits (Section 1, Section 4, Section 6, Section 8 Tier C)**:
  - Length-`52` factor-`4` compressed symmetric row census (`5,123` zero-sum and `3,437` one-sum
    rows; `factor4SymRow52_zero_sum_card`, `factor4SymRow52_one_sum_card`,
    `normalized_52_compress_in_census`).
  - Length-`66` exhaustive `136`-profile midpoint Diophantine census (`midpointProfile66_card`,
    `midpointProfile66_split_counts`, `midpointProfile66_admissible_splits`).
  - Length-`72` exhaustive `14`-profile reversible midpoint Diophantine census
    (`revMidpointProfile72_card`, `revMidpointProfile72_split_counts`,
    `revMidpointProfile72_admissible_splits`, `seq72_midpointProfile`).
  - `14`-to-`7` open even length reduction up to `100` (`openEvenLengthsUpTo100_sdiff`), exact
    `50`-length partition into `12` verified reversible, `31` known-existence, and `7` open
    lengths (`evenLengthsUpTo100_partition`), and explicit realization of all `12` reversible
    lengths (`verifiedReversibleEvenLengths_realized`).
  - Reversible SDF parameters (`sdf_42`, `sdf_46`, `sdf_52`), full periods (`full_period_*`),
    ordered affine stabilizers `{(1, 0), (-1, 0)}` (`ordered_affine_stab_*`), pairwise
    affine+complement non-equivalence (`no_affine_comp_pairwise_*`,
    `no_affine_or_compl_blocks_*`), and prime-quotient `(7, 23, 13)` multiplier stabilizers
    `{1, -1}`, nonzero value multiplicities, and non-one-character obstructions against
    `α + β χ` (`quotient_mul_stab_*`, `quotient_multiplicities_*`, `quotient_not_one_char_*`).

### External computational search artifacts outside Lean scope

* **External C++/SAT queue exhaustions & large-scale search logs (Section 4, Section 5, Section 8
  Tier D)**: The recorded factor-2 queue exhaustions at lengths `64` (`5,964` ranks), `70` (`170`
  ranks), and `76` (`9,298` ranks), together with large-scale intermediate search-history pair
  counts (`1,013,530,896`, `5,841,238,095`, `2,669,773,437`, `29,642,598`, `1,825,988,440`),
  the length-`52` `20,074` quadruple enumeration (`O(2562^2)` candidates), the length-`80` queue
  rank trace, and external Zenodo SHA-256 manifests/logs, are computational artifacts of the
  paper's external search software rather than claims re-executed in the Lean kernel.

## Module Architecture

### Reusable Library Foundations (`PaperLib/Combinatorics/LegendrePair/`)

* `PaperLib.Combinatorics.LegendrePair.Autocorrelation`: periodic cross/autocorrelation on
  `ZMod ℓ`, DFT and power spectral density, `PAF`-`PSD` duality, even/odd index sums, complex and
  integer divisor compression, supplementary difference families, and negative-closed symmetry.
* `PaperLib.Combinatorics.LegendrePair.Quaternary`: `GaussianInt` fourth roots of unity,
  bijective Gray map (`gaussianInt` ↔ `±1 × ±1`), quaternary Legendre pairs (`ZMod.QLPEquiv`,
  `ZMod.IsQuaternaryLegendrePair`), normalized length-2 representatives, and inverse Gray rows.

### Paper Modules (`Papers/arxiv_2609_04589/`)

* `Papers/arxiv_2609_04589.lean`: public umbrella exporting all modules of the formalization.
* `Papers/arxiv_2609_04589/Defs.lean`: digit decoding and verified `List` autocorrelation/sum
  decision procedures.
* `Papers/arxiv_2609_04589/TreeCheck.lean`: balanced `StringTree`/`DigitTree` decoding and
  packed base-1024 half-shift verifiers up to length `511`.
* `Papers/arxiv_2609_04589/Hadamard.lean`: quaternary (`2ℓ + 2`) and binary (`4ℓ + 4`) Hadamard
  matrix constructions.
* `Papers/arxiv_2609_04589/Reduction.lean`: normalization, spectral equivalence, midpoint equation,
  symmetric Gray reduction, divisor compression, length-2 witness, and Jedwab–Pender boundary.
* `Papers/arxiv_2609_04589/Pairs.lean`: verified new pairs (`42, 46, 52, 58, 66, 72, 80`),
  midpoint splits, reversibility, and Hadamard corollaries.
* `Papers/arxiv_2609_04589/KnownPairs.lean`: verified pairs (`34, 74, 82, 122, 158`) and
  non-reversibility at length `34`.
* `Papers/arxiv_2609_04589/Census.lean`: length-`52` factor-`4` compressed row census and
  length-`66` `136`-profile midpoint census.
* `Papers/arxiv_2609_04589/Census72.lean`: length-`72` `14`-profile reversible midpoint census.
* `Papers/arxiv_2609_04589/Structure.lean`: length-`10`/`26` reversible witnesses, `50`-length
  partition up to `100`, and reversible SDF parameters (`42, 46, 52`).
* `Papers/arxiv_2609_04589/StructureBridge.lean`: verified `List ℤ` checkers for structural
  period, affine, and prime-quotient audits.
* `Papers/arxiv_2609_04589/StructureAudits.lean`: full-period, affine stabilizer, block
  non-equivalence, and prime-quotient (`7, 23, 13`) theorems at lengths `42, 46, 52`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build \
  PaperLib.Combinatorics.LegendrePair.Autocorrelation \
  PaperLib.Combinatorics.LegendrePair.Quaternary
lake exe runLinter --no-build \
  PaperLib.Combinatorics.LegendrePair.Autocorrelation \
  PaperLib.Combinatorics.LegendrePair.Quaternary
lake exe module-system 'Papers.arxiv_2609_04589' \
  PaperLib.Combinatorics.LegendrePair.Autocorrelation \
  PaperLib.Combinatorics.LegendrePair.Quaternary
lake exe axioms --module 'Papers.arxiv_2609_04589'
```
