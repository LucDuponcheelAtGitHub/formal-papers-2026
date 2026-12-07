# Pattern Avoidance in Permutations and Their Rotations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in
permutations and their rotations* (`arXiv:2607.20750v1`).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Ömer Eğecioğlu, Collier
Gaiser, and Mei Yin, *Pattern avoidance in permutations and their rotations* (`arXiv:2607.20750v1`,
compiled source `Rotations_7-22-2026.tex`).

### 1. Table 1 (`\label{Table1}`, line 715): Value of `|S_6^{(3)}(q)|` for `q ∈ {2413, 3142}`

- **Source location**: Section 6, Table 1 (`\label{Table1}`,
  `Rotations_7-22-2026.tex`, line 715, `arXiv:2607.20750v1`).
- **Source text**: The bottom row of Table 1 (`q = 2413, 3142`) lists `22, 92, 424, 2108` for
  `|S_n^{(2)}(q)|` (`n = 4, 5, 6, 7`) and `21, 82, 535, 1649` for `|S_n^{(3)}(q)|`
  (`n = 4, 5, 6, 7`), asserting `|S_6^{(3)}(2413)| = |S_6^{(3)}(3142)| = 535`.
- **Note**: The entry `535` for `n = 6, k = 3` is a transposed-digit misprint for `353`.
  By definition of rotational avoidance, `S_6^{(3)}(2413) ⊆ S_6^{(2)}(2413)`, whereas Table 1
  already records `|S_6^{(2)}(2413)| = 424 < 535`. Exact enumeration over `S_6` gives
  `|S_6^{(3)}(2413)| = |S_6^{(3)}(3142)| = 353`. Because the eight `n = 6, k = 3` orbit counts
  (`323, 314, 329, 320, 327, 340, 342, 353`) remain pairwise distinct, the qualitative conclusion
  drawn from Table 1 — that `S_n^{(3)}(q)` partitions `S_4` into eight Wilf-equivalence classes
  determined by complements and reverses — holds without modification.
- **Lean disproof and amended statement (`Papers/arxiv_2607_20750/LengthFour.lean`)**:
  - `Papers.arxiv_2607_20750.card_posRotCommonFinset_six_two_pat2413`: proves
    `(posRotCommonFinset 6 2 pat2413).card = 424`.
  - `Papers.arxiv_2607_20750.card_posRotCommonFinset_six_three_pat2413_lt_535`: proves
    `(posRotCommonFinset 6 3 pat2413).card < 535` directly from monotonicity
    `S_6^{(3)}(2413) ⊆ S_6^{(2)}(2413)`.
  - `Papers.arxiv_2607_20750.card_posRotCommonFinset_six_three_pat2413_ne_535`: proves
    `(posRotCommonFinset 6 3 pat2413).card ≠ 535` on the canonical carriers `Equiv.Perm (Fin 6)`
    and `PatternPerm`.
  - `Papers.arxiv_2607_20750.card_posRotCommonFinset_six_three_pat2413` and
    `Papers.arxiv_2607_20750.card_posRotCommonFinset_six_three_pat3142`: prove the exact value
    `(posRotCommonFinset 6 3 q).card = 353` for `q ∈ {pat2413, pat3142}`, incorporated into
    `Papers.arxiv_2607_20750.card_posRotCommonFinset_orbit_pat2413`.

## Source & Attribution

- **Title**: *Pattern avoidance in permutations and their rotations*
- **Author(s)**: Ömer Eğecioğlu, Collier Gaiser, Mei Yin
- **Copyright**: Copyright © 2026 Ömer Eğecioğlu, Collier Gaiser, Mei Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20750 (`arXiv:2607.20750v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every numbered definition, example, lemma, proposition, theorem, remark, and table across Sections
1–6 of `arXiv:2607.20750v1` — including the classical length-3 single-pattern and pair-avoidance
theorems of Knuth (Theorem 1.1) and Simion–Schmidt (Theorem 5.1) — is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
imported megatheorems, and zero `sorry`s:

- **Carriers**: Linear permutations of `{1, ..., n}` are modeled as `Equiv.Perm (Fin n)` and finite
  patterns as `PatternPerm`, with `posRot p k = p * finRotate n ^ (k - 1)` and
  `negRot p k = p * (finRotate n)⁻¹ ^ (k - 1)` modeling positive and negative rotations,
  `circularOrbit p` modeling circular permutations `[p]`, `SetPerm X` and `IsSubpermOn` modeling
  induced subpermutations on finite subsets `X ⊆ ℕ`, and `posRotChainFinset`, `negRotChainFinset`,
  `posRotCommonFinset`, `posRot2ChainFinset`, `posRot3ChainFinset`, and `posRotSelfChainFinset`
  modeling all rotational pattern-avoidance sets studied in the paper.
- **Introductory background remarks and open questions**: Unnumbered introductory prose citations to
  Callan and Vella on circular avoidance of length-4 patterns (`Av_n[q]` for `q ∈ S_4` in Section 1)
  appear solely as historical motivation and are not numbered statements of the paper. In Section 6,
  Open Question 6.1 (whether `S_n^{(k)}(q)` has eight Wilf-equivalence classes on `q ∈ S_4` for
  every `k ≥ 4`) is formalized as the proposition `OpenQuestionLengthFourCommonWilf : Prop` and
  proved equivalent to the quotient cardinality identity `= 8`, while Open Question 6.2 asks
  informally for closed-form formulas for `|S_n^{(4)}(q : q^{(2)} : q^{(3)} : q^{(4)})|` (`q ∈ S_4`).
- **Source statement discrepancy**: One numerical misprint in Table 1 (`|S_6^{(3)}(2413)| = 353`,
  printed as `535` on line 715) is disproved and repaired in `LengthFour.lean`; see
  `## Formalization Notes` for details.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2607_20750` and are re-exported
by the top-level module [`Papers/arxiv_2607_20750.lean`](Papers/arxiv_2607_20750/):

| Paper section | Module | Main formalized content |
|:--- |:--- |:--- |
| Sections 1 & 2 | [`Defs.lean`](Papers/arxiv_2607_20750/Defs.lean) | Positive and negative rotations (`posRot`, `negRot`, `patternPosRot`, `patternNegRot`), circular permutations (`circularOrbit`, `CircularContainsPattern`, `circularAvoidsFinset`), rotational chain finsets (`posRotChainFinset`, `negRotChainFinset`, `posRotCommonFinset`, `posRot2ChainFinset`, `posRot3ChainFinset`, `posRotSelfChainFinset`), `\|S_n^{(n)}(q)\| = n \|Av_n[q]\|` (`card_posRotCommonFinset_self`), Examples 1.2 and 1.3, Lemma 2.2 (`posRotChainEquivNegRotChain`, `card_posRotChainFinset_eq_negRotChainFinset`), Definition 2.3 (`permComplement`, `permReverse`), Lemma 2.4 (`permReverse_posRot`), Theorem 2.5 (`card_posRotChainFinset_complement`, `card_posRotChainFinset_reverse`), and Definition 2.6 (`SetPerm`, `IsSubpermOn`, `existsUnique_isSubpermOn`). |
| Sections 1 & 5 (Theorems 1.1 & 5.1) | [`ClassicalAvoidance.lean`](Papers/arxiv_2607_20750/ClassicalAvoidance.lean) | Theorem 1.1 (`avoids123Equiv213`, `card_avoidsFinset_of_size_three`, `card_avoidsFinset_of_size_three_eq_choose`, `isWilfEquivalent_of_size_three`), Erdős–Szekeres emptiness for `S_n(123, 321)` when `n ≥ 5` (`avoidsPairFinset_perm123_perm321_eq_empty`), structural decomposition of `S_n(123, 231)` (`splitDecrPerm`, `eq_splitDecrPerm_of_avoidsPair_perm123_perm231`), and Theorem 5.1 (`theorem_pairs3`). |
| Section 3 | [`SinglePattern.lean`](Papers/arxiv_2607_20750/SinglePattern.lean) | Theorem 3.1 (`card_posRotCommonFinset_perm123`, `card_posRotCommonFinset_perm321` giving `2^{n - k + 1} + k - 2`), Theorem 3.2 (`card_posRotCommonFinset_perm213`, `_perm231`, `_perm312`, `_perm132` giving `k - 2 + ∑_{i=0}^{n-k+1} C_i`), `k = 2` and `k = n` specializations (`card_posRotCommonFinset_two_nonmonotone`, `card_posRotCommonFinset_self_of_size_three`), and the two-class Wilf-equivalence characterization for `k ≥ 2` (`posRotCommon_wilfEquiv_iff_of_size_three`, `posRotCommon_wilfEquiv_iff_compRev_of_size_three`). |
| Section 4 | [`RotationalThreeChain.lean`](Papers/arxiv_2607_20750/RotationalThreeChain.lean) | Lemma 4.1 (`exists_posRot_containsPattern_iff`, `circularContainsPattern_circularOrbit_iff`), circular avoidance characterizations `Av_n[123]` and `Av_n[321]` (`circularAvoidsFinset_perm123`, `circularAvoidsFinset_perm321`), Lemma 4.2 (`avoids_all_patternPosRot_decr_iff`, `avoids_all_patternPosRot_incr_iff`), Theorem 4.3 (`card_posRotSelfChainFinset_linear` giving `5n - 10`), Theorem 4.4 (`two_mul_card_posRot3ChainFinset_312_123_231`, `card_posRotSelfChainFinset_quadratic` giving `(n + 7)(n - 2) / 2`), and rotational 3-chain Wilf-equivalence (`posRotSelfChain_wilfEquiv_iff_of_size_three`). |
| Section 5 (`\label{Section:2Chain}`, matching & Erdős–Szekeres pairs) | [`TwoChainMatch.lean`](Papers/arxiv_2607_20750/TwoChainMatch.lean) | Emptiness `\|S_n^{(2)}(123 : 321)\| = \|S_n^{(2)}(321 : 123)\| = 0` for `n ≥ 6` (`card_posRot2ChainFinset_perm123_perm321`) with sharpness at `n = 5`, Proposition 5.2 (`card_posRot2ChainFinset_perm123_perm132`, `card_posRot2ChainFinset_perm132_perm312`), Remark 5.3 (`remark53Perm`, `posRot2ChainFinset_perm123_perm132_ne_avoidsPair`), Proposition 5.4 (`card_posRot2ChainFinset_perm132_perm231`, `card_posRot2ChainFinset_perm213_perm312`, plus complement partner `(231 : 132)` and printed equality with `(231 : 321)`), and Proposition 5.5 (`card_posRot2ChainFinset_perm123_perm312`). |
| Section 5 (`\label{Section:2Chain}`, linear & A045623 2-chains) | [`TwoChainDistinct.lean`](Papers/arxiv_2607_20750/TwoChainDistinct.lean) | Proposition 5.6 (`card_posRot2ChainFinset_perm123_perm213` giving `2n - 2`), Proposition 5.7 (`card_posRot2ChainFinset_perm132_perm213` giving `2n - 2`), and Proposition 5.10 & Remark 5.11 (`two_mul_card_posRot2ChainFinset_perm213_perm132`, `card_posRot2ChainFinset_perm213_perm132_rat` for `n ≥ 2`, and `card_posRot2ChainFinset_perm213_perm132` for `n ≥ 3` giving `(n + 2) · 2^{n - 3}`, OEIS A045623), together with dihedral orbits and strict separation from `\|S_n(q_1, q_2)\|`. |
| Section 5 (`\label{Section:2Chain}`, cubic A116731 2-chain) | [`TwoChainCubic.lean`](Papers/arxiv_2607_20750/TwoChainCubic.lean) | Proposition 5.8 & Remark 5.9 (`card_posRot2ChainFinset_perm123_perm231` giving `n + 2 C(n, 3)`, OEIS A116731), its four-element complement/reverse orbit (`(321 : 213)`, `(132 : 321)`, `(312 : 123)`), and strict inequality `\|S_n(123, 231)\| < \|S_n^{(2)}(123 : 231)\|` for `n ≥ 3`. |
| Sections 1 & 5 (30-pair synthesis) | [`TwoChainSummary.lean`](Papers/arxiv_2607_20750/TwoChainSummary.lean) | Complete 10-orbit symmetry table (`card_posRot2ChainFinset_ten_orbits`), exhaustive 30-pair classification across all `q₁ ≠ q₂` in `S_3` (`posRot2Chain_classification_of_size_three`), and the non-matching trichotomy (`posRot2Chain_nonmatching_trichotomy`). |
| Section 6 | [`LengthFour.lean`](Papers/arxiv_2607_20750/LengthFour.lean) | All 24 length-4 patterns (`pat1234` .. `pat4321`, `patternsOfSizeFour`), self-chain dihedral symmetries (`card_posRotSelfChainFinset_complement`, `card_posRotSelfChainFinset_reverse_last`), verified prefix-pruning enumeration of every entry in Table 1 and Table 2 for `n = 4, 5, 6, 7` (with Table 1 repair `\|S_6^{(3)}(2413)\| = 353 ≠ 535`), the eight Wilf-equivalence classes for `S_n^{(2)}(q)` and `S_n^{(3)}(q)` (`posRotCommon_two_wilfEquiv_iff_of_size_four`, `posRotCommon_three_wilfEquiv_iff_of_size_four`, `card_quotient_posRotCommonWilfSetoid_two`, `card_quotient_posRotCommonWilfSetoid_three`), Open Question 6.1 (`OpenQuestionLengthFourCommonWilf`, `openQuestionLengthFourCommonWilf_iff_card_quotient`), and the six Wilf-equivalence classes for rotational 4-chains (`posRotSelfChain_wilfEquiv_iff_of_size_four`, `card_quotient_posRotSelfChainWilfSetoid`). |
