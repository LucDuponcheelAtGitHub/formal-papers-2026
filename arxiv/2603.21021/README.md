# Formalization of *More minor summation formulae* (`arXiv:2603.21021v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Shane Chern, Theresia Eisenkölbl, Ilse Fischer, Moritz Gangl,
Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu Kumari, Markus Reibnegger,
Marcus Schönfelder, and Atsuro Yoshida, *More minor summation formulae* (`arXiv:2603.21021v2`,
`minorsum.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *More minor summation formulae*
- **Author(s)**: Shane Chern, Theresia Eisenkölbl, Ilse Fischer, Moritz Gangl, Mona Gatzweiler,
  Álvaro Gutiérrez, Christian Krattenthaler, Nishu Kumari, Markus Reibnegger, Marcus Schönfelder,
  Atsuro Yoshida
- **Copyright**: Copyright © 2026 Shane Chern, Theresia Eisenkölbl, Ilse Fischer, Moritz Gangl,
  Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu Kumari, Markus Reibnegger,
  Marcus Schönfelder, Atsuro Yoshida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21021v2 (`arXiv:2603.21021v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_21021` and are re-exported by
`Papers/arxiv-2603.21021.lean`:

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2603_21021/Basic.lean` | Strict upper-ones `U_n`, all-ones `𝒥`, `evenPfaffian`, Proposition 7, `subCols`, `colConcat`, `prependOnesCol`, `minorSumF`, `minorSumG` (Theorems 3 and 4), interlacing chains, and column-shuffle signs (Theorems 1, 2, 17, and 19). |
| `Papers/arxiv_2603_21021/PfaffianIrreducibility.lean` | Characteristic-free irreducibility of the generic `(2 * m) × (2 * m)` Pfaffian over any integral domain for `1 ≤ m` (Appendix Lemma A), plus `m = 0` and `ZMod 6` sharpness witnesses. |
| `Papers/arxiv_2603_21021/UpperTriangularMinors.lean` | Minor evaluations for upper-triangular matrices with superdiagonal ones (Lemma 15, Eq. (5.3)) and bordered extensions (Lemma 16, Eq. (5.4)), plus specializations to `U_n` and `U_n + 1`. |
| `Papers/arxiv_2603_21021/RankOnePerturbation.lean` | Determinant of an alternating matrix plus a rank-one perturbation in even (Proposition 8, Eq. (2.2)) and odd (Proposition 9, Eq. (2.3)) dimensions, symmetric specializations (Corollary 11), `2`-torsion-free `Yᵀ = -Y` corollaries, and `ZMod 2` sharpness witnesses. |
| `Papers/arxiv_2603_21021/PfaffianExpansion.lean` | Even-size Pfaffian minor summation (Theorem 4, Eq. (1.9)), block factorization (Remarks 5--6), and odd-size cofactor Pfaffian expansion (Lemma 10, Eq. (3.1)). |
| `Papers/arxiv_2603_21021/IshikawaWakayama.lean` | Ishikawa--Wakayama Pfaffian minor summation (Lemma 14, Eq. (5.2); Theorem 13, Eq. (5.1)) and Okada's minor summation formula (Theorem 1, Eq. (1.1), including odd-`m` augmentation). |
| `Papers/arxiv_2603_21021/MainFactorization.lean` | Main determinantal-Pfaffian minor summation factorizations (Theorem 3, Eqs. (1.7)--(1.8)), convex-combination interpolation (Eq. (1.6)), symmetric specialization (Corollary 12), and `m = 4, n = 2` reducibility witness. |
| `Papers/arxiv_2603_21021/AsymmetricMinorSummation.lean` | Asymmetric extension of Byun's minor summation (Theorem 17, Eq. (5.6)), Byun's minor summation formula (Theorem 2, Eq. (1.2)), and asymmetric Okada Pfaffian minor summations (Theorem 19, Eqs. (5.7)--(5.8)). |
| `Papers/arxiv_2603_21021/SkewSchurCauchy.lean` | Stable skew Jacobi--Trudi identity (Eq. (5.9)) and Cauchy-type Pfaffian identity for skew Schur functions (Theorem 20, Eq. (5.10)) in `TauCeti.SymmetricFunction.BiSym R`. |

## Generality & Source Notes

- **Characteristic-free ring generality**: All determinantal and Pfaffian identities are proved
  over arbitrary commutative rings `R` (including characteristic `2`), modeling skew-symmetric
  matrices with zero diagonal (`minorsum.tex`, lines 506--510) by `Matrix.IsAlternating` along with
  `2`-torsion-free `Yᵀ = -Y` corollaries (`*_of_transpose_eq_neg`) and `ZMod 2` sharpness checks in
  `RankOnePerturbation.lean`. Appendix Lemma A is proved for every `1 ≤ m` over
  every integral domain `R`, accompanied by `m = 0` and `ZMod 6` sharpness checks in
  `PfaffianIrreducibility.lean`.
- **Unconditional algebraic proof (`m > n`)**: While Section 4 of `minorsum.tex` proves Theorem 3
  (Eq. (1.7)) first for `m ≤ n` using generic Pfaffian irreducibility and then handles `m > n`
  separately by zero-padding, `det_add_allOnes_sub_transpose_of_even` proves Eq. (1.7) directly
  and uniformly for all `m, n : ℕ` over arbitrary commutative rings `R` without irreducibility
  assumptions, and `not_irreducible_minorSumF_four_two` records that generic irreducibility of
  `minorSumF` indeed fails when `m > n` (for `m = 4, n = 2`).
