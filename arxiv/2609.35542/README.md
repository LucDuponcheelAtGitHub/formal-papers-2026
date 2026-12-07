# Classification of Finite Left-Simple Skew Braces (`arXiv:2609.35542v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Damele, *Classification of finite left-simple skew braces*
(`mainA.tex`, `arXiv:2609.35542v1`).

## Formalization Notes

Reference source: Marco Damele, *Classification of finite left-simple skew braces*,
`mainA.tex` (`arXiv:2609.35542v1`).

### 1. Proof Inequality in Lemma 2.2 (`lem:out-bounds`, `mainA.tex:209`)

- **Compiled statement (`mainA.tex:204–206`)**: For every finite non-abelian simple group $S$,
  $q(S) < m(S)$ and $q(S)^3 < |S|$, where $q(S) = |\mathrm{Out}(S)|$ and
  $m(S) = \min\{[S : M] : M < S\}$.
- **Discrepancy in proof (`mainA.tex:209`)**: The proof of Lemma 2.2 states:
  > "Holt and Tracey prove that $2 P(S) > 3 |\mathrm{Out}(S)|$ for every finite non-abelian
  > simple group [HoltTracey, Lemma 8], and hence $q(S) < m(S)$."
  Here $P(S) = m(S)$ for non-abelian simple $S$. In Holt and Tracey (*Minimal sized generating
  sets of permutation groups*, J. Algebra **703** (2026), 128–139, Lemma 8), the bound
  established is the non-strict inequality $2 P(S) \ge 3 |\mathrm{Out}(S)|$, not a strict
  inequality. Equality is attained at $S = A_6$, where $P(A_6) = m(A_6) = 6$ and
  $|\mathrm{Out}(A_6)| = 4$, so $2 m(A_6) = 12 = 3 |\mathrm{Out}(A_6)|$.
- **Lean 4 counterexample theorem (standard Lean axioms)**:
  `Papers.arxiv_2609_35542.not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six`
  in `Papers/arxiv_2609_35542/Preliminaries.lean` (wrapping
  `PaperLib.alternatingGroup.not_three_mul_card_outAut_lt_two_mul_minimalProperIndex_fin_six` in
  `PaperLib/GroupTheory/FiniteSimpleGroup/OutAutBounds.lean`) constructs the exotic outer
  automorphism of $A_6$ explicitly via the affine Frobenius subgroup of order $20$ in
  $\mathrm{Sym}(\mathbb{Z}/5\mathbb{Z})$ and proves under standard Lean axioms that $A_6$ is finite
  and non-abelian simple with $\neg (2 m(A_6) > 3 |\mathrm{Out}(A_6)|)$.
- **Impact on downstream results**: None. Because $|\mathrm{Out}(S)| \ge 1$, the non-strict bound
  $3 |\mathrm{Out}(S)| \le 2 m(S)$ immediately implies
  $2 |\mathrm{Out}(S)| < 3 |\mathrm{Out}(S)| \le 2 m(S)$, hence $|\mathrm{Out}(S)| < m(S)$
  (`Papers.arxiv_2609_35542.outAut_card_lt_minimalProperIndex_and_cubed_lt_card`). All
  downstream claims (Proposition 3.1, Theorem A, Corollary 3.2, and Corollary 3.3) remain valid
  as stated.

## Source & Attribution

- **Title**: *Classification of finite left-simple skew braces*
- **Author(s)**: Marco Damele
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.35542v1 (`arXiv:2609.35542v1`); arXiv math.GR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations of the paper formalization live inside `namespace Papers.arxiv_2609_35542`:

- [`Preliminaries.lean`](Papers/arxiv_2609_35542/Preliminaries.lean): Section 1 definitions (`IsLeftSimple`,
  `IsAlmostTrivial`, `AlmostTrivialSkewLeftBrace`), canonical actions $\lambda$ and $\rho$,
  Tsang's left ideals $J_1 = \mathrm{conj}^{-1}(\mathrm{Im}(\lambda))$ and $J_2 = \ker(\rho)$,
  Lemma 2.1 (`tsang_setup`), Lemma 2.2 (`outAut_card_lt_minimalProperIndex_and_cubed_lt_card` and
  `not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six`), Lemma 2.3
  (`scott_subdirect_diagonal_decomposition`), and Lemma 2.4 (`padicValNat_factorial_lt_div`,
  `padicValNat_factorial_lt`).
- [`Classification.lean`](Papers/arxiv_2609_35542/Classification.lean): Proposition 3.1
  (`not_isLeftSimple_of_multiplicative_mulEquiv_finPi`), Tsang's prime-power and single
  non-abelian simple cases (`exists_skewLeftBraceEquiv_trivial_zmod_of_isLeftSimple_of_prime_power`,
  `isAlmostTrivial_of_isLeftSimple_of_isNonabelianSimple`), Theorem A
  (`classification_leftSimple_skewLeftBrace`,
  `isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial`), Corollary 3.2 on subbrace-free
  skew braces (`exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree`), Corollary 3.3 classifying
  minimal field Hopf–Galois structures (`isMinimalFieldHopfGalois_iff`), and concrete positive and
  negative non-vacuity witnesses.

### Shared Library Dependencies

- [`PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FiniteSimpleGroup/OutAutBounds.lean):
  direct-power automorphism/outer-automorphism structure ($\mathrm{Out}(T^n) \cong \mathrm{Out}(T)^n \rtimes S_n$),
  Rowley's fixed-point-free automorphism solvability `@[megatheorem]` (`PaperLib.Group.isSolvable_of_fixedPointFree_mulAut`),
  the CFSG-derived Holt–Tracey and Fawcett outer-automorphism bounds
  (`PaperLib.Group.three_mul_card_outAut_le_two_mul_minimalProperIndex` and
  `PaperLib.Group.card_outAut_cubed_lt_card`) and their corollaries, and
  concrete base-case/sharpness results on $F_2$, $C_5$, $A_5$, and $A_6$.
- [`PaperLib.FieldTheory.Galois.HopfGalois.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Galois/HopfGalois/Basic.lean):
  field Hopf–Galois structures, Greither–Pareigis regular subgroups, regular embeddings, and
  classical/canonical non-classical structures.
- [`PaperLib.FieldTheory.Galois.HopfGalois.GreitherPareigis`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Galois/HopfGalois/GreitherPareigis.lean):
  full Greither–Pareigis classification equivalence and base-change group-algebra isomorphism.
- [`PaperLib.FieldTheory.Galois.HopfGalois.SkewBraceBridge`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Galois/HopfGalois/SkewBraceBridge.lean):
  group Hopf-algebra subalgebras, Greither–Pareigis skew left braces, and Galois-descent order
  isomorphisms between Hopf $K$-subalgebras, Galois-invariant subgroups of $N_H$, and left ideals.

## Summary of Main Results

| Source reference | Lean declaration (`Papers.arxiv_2609_35542.*`) |
|:--- |:--- |
| Section 1 (`IsLeftSimple`, `aTriv(G)`) | `IsLeftSimple`, `IsAlmostTrivial`, `AlmostTrivialSkewLeftBrace` |
| Lemma 2.1 (`lem:TsangSetup`) | `tsang_setup` |
| Lemma 2.2 (`lem:out-bounds`) | `outAut_card_lt_minimalProperIndex_and_cubed_lt_card` |
| Lemma 2.3 (`lem:Scott`) | `scott_subdirect_diagonal_decomposition` |
| Lemma 2.4 (`lem:vp-bound`) | `padicValNat_factorial_lt_div`, `padicValNat_factorial_lt` |
| Proposition 3.1 (`prop:no-power`) | `not_isLeftSimple_of_multiplicative_mulEquiv_finPi` |
| Theorem A (`Theorem A`) | `classification_leftSimple_skewLeftBrace`, `isLeftSimple_iff_exists_equiv_trivial_zmod_or_almostTrivial` |
| Corollary 3.2 (`cor:subbracefree`) | `exists_skewLeftBraceEquiv_trivial_zmod_of_subbraceFree` |
| Corollary 3.3 (`cor:HG`) | `isMinimalFieldHopfGalois_iff_classical_zmod_xor_canonicalNonclassical_simple`, `isMinimalFieldHopfGalois_iff` |
| Concrete witnesses | `witness_isLeftSimple_trivialZModFive`, `witness_isLeftSimple_almostTrivialAlternatingFive`, `witness_not_isLeftSimple_trivialProdAlternatingFive`, `witness_isMinimalFieldHopfGalois_real_complex` |
