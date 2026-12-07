# Formalization of *The Narayana transformation* (`arXiv:2607.01572v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of Jianxi Mao and Lijie Wang, *The
Narayana transformation* (`arXiv:2607.01572v1`, submitted 2026-07-02), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Formalization Notes

Formalization notes: None.

All mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and explicit
counterexamples in `MW-Narayana.tex` (`arXiv:2607.01572v1`,
submitted 2026-07-02) hold as stated and are formalized without modification.

## Source & Attribution

- **Title**: *The Narayana transformation*
- **Author(s)**: Jianxi Mao, Lijie Wang
- **Copyright**: Copyright © 2026 Jianxi Mao, Lijie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01572 (`arXiv:2607.01572v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open problems & numerical motivation**: Section 4 poses an open conjecture
  (`EulerianDelannoySquareConjecture`) that all row generating polynomials of the matrix squares
  $A^2$ and $D^2$ of the Eulerian and Delannoy triangles have only real nonpositive roots, noting
  numerical verification of the first 30 rows of $A^2$. The open conjecture is formalized as
  `def EulerianDelannoySquareConjecture : Prop`, accompanied by proofs of the Riordan
  representations, bivariate generating function, four-term recurrence, and concrete
  real-rootedness witnesses for rows $0 \le n \le 3$ of both $A^2$ and $D^2$
  (`isNonposRealRooted_eulerianSquare_and_delannoySquare_initial`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Structure & Main Results

All declarations live inside `namespace Papers.arxiv_2607_01572` and are exported by
`Papers/arxiv_2607_01572.lean`:

1. **`NarayanaPolynomials.lean`** (Sections 1 and 2):
   - `narayanaA`, `narayanaB`, `narayanaAPoly`, `narayanaBPoly`: Type-$A$ and type-$B$ Narayana
     numbers and polynomials (`\eqref{NAB}`), connected to `Nat.narayanaNumber` and
     `Polynomial.modNarayanaPoly`.
   - `narayanaGenCoeff`, `narayanaGenPoly`, `narayanaGenCoeff_eq_choose_mul_factorial`,
     `narayanaGenCoeff_symm`: Generalized Narayana numbers and polynomials $N_{n,m}(X)$
     (`\eqref{eqf}`), binomial-factorial product formula (`\eqref{GM}`), specializations
     $N_{n,1} = N_n^A$ and $N_{n,0} = N_n^B$, and symmetry $N_m(n, k) = N_m(n, n - k)$ (Lemma 2.1,
     `\ref{sym}`).
   - `eval_jacobiPoly_eq_mul_narayanaGenPoly`, `narayanaGenPoly_eq_jacobiReciprocalPoly`,
     `isNonposRealRooted_narayanaGenPoly`, `nodup_and_neg_roots_narayanaGenPoly`: Jacobi-polynomial
     identity and proof that $N_{n,m}(X)$ is nonpositive real-rooted with simple negative roots
     (Lemma 2.2, `\ref{DJJ}`).

2. **`NarayanaTransform.lean`** (Sections 1 and 2):
   - `narayanaTransform`, `gribinski_marcus_rectAddConv`: Linear basis transformation
     $\mathcal{T}_{N_m}$ and Gribinski–Marcus rectangular additive convolution (Lemma 2.3,
     `\ref{GM2.3}`).
   - `isNonposRealRooted_narayanaTransform`, `splitsNonpos_narayanaTransform_of_coeff_nonneg`,
     `isNonposRealRooted_narayanaATransform_and_narayanaBTransform`,
     `splitsNonpos_narayanaATransform_and_narayanaBTransform`: Theorem 1.1 (`\ref{RZNARAYANA}`) and
     Corollary 1.2 (`\ref{RZcoro}`).
   - `isNonposRealRooted_narayanaTransform_witness`, `not_splits_narayanaTransform_counterexample`:
     Intended-domain witness $(X + 1)(X + 2) \mapsto X^2 + 6 X + 6$ and Remark 2.4's quadratic
     counterexample $(X - 4)(X - 6) \mapsto X^2 - 7 X + 15$ showing that $p \in \mathbb{R}_{\ge
     0}[X]$ cannot be omitted.

3. **`TriangularRecurrence.lean`** (Section 3 and Section 1 Theorem 1.3):
   - `narayanaGenMatrix`, `narayanaAMatrix`, `narayanaBMatrix`, `rowGenPoly_triMul_eq_basisTransform`,
     `rowGenPoly_triMul_eq_sum`: Infinite lower-triangular Narayana matrices and Lemma 3.1
     (`\ref{mul}`).
   - `brenti_falling_factorial`, `stirlingSecondPoly_egf`,
     `splitsNonpos_stirlingSecondTransform_of_coeff_nonneg`,
     `isNonposRealRooted_stirlingSecondTransform_paper`, `coeff_genAscPochhammer_recurrence`,
     `splitsNonpos_nodup_genAscPochhammer_of_coeff_nonneg`,
     `isNonposRealRooted_nodup_genAscPochhammer_paper`: Lemma 3.2 (`\ref{SST2}`), `\eqref{egfs2}`,
     Corollary 3.3 (`\ref{ST2}`), and Lemma 3.4 (`\ref{ST1}`).
   - `recTriPoly`, `recTriMatrix`, `recTriPoly_case1_closed_form`, `derivative_egfRecTriPoly`,
     `recTriPoly_case2_egf`, `recTriPoly_eq_sum_stirlingSecondPoly`,
     `recTriPoly_case3_closed_form`, `splitsNonpos_basisTransform_recTriPoly`,
     `splitsNonpos_rowGenPoly_triMul_pow`, `isNonposRealRooted_rowGenPoly_triMul_pow`: Theorem 1.3
     (`\ref{rr}`) and its full three-case Section 3 proof.

4. **`ClassicalTriangles.lean`** (Section 3):
   - `pascalMatrix`, `stirlingSecondMatrix`, `stirlingFirstMatrix`, `lahMatrix`,
     `triMul_stirlingFirstMatrix_stirlingSecondMatrix`, `isNonposRealRooted_rowGenPoly_lahMatrix`:
     Classical parameter specializations, Lah factorization $S_1 S_2 = L$, and real-rootedness of
     unsigned Lah row polynomials.
   - `IsClassicalTriangle`, `isNonposRealRooted_rowGenPoly_foldl_triMul`,
     `splitsNonpos_rowGenPoly_foldl_triMul`, `isNonposRealRooted_rowGenPoly_triPow_classical`,
     `not_splits_left_mul_pascalMatrix_counterexample`: Finite right products (Corollary 3.5),
     powers $B^r$ (Corollary 3.6, `\ref{ke}`), and Remark 3.7's left-multiplication counterexample.

5. **`EulerianDelannoy.lean`** (Section 4):
   - `eulerianTriangle`, `eulerianTriangle_eq_card_filter_descentCount`,
     `eulerianTriangle_recurrence`, `rowGenPoly_eulerianTriangle_eq`: The Eulerian triangle $A$,
     permutation-descent interpretation, entry recurrence, and row polynomials.
   - `delannoyTriangle`, `delannoyTriangle_eq_card_delannoyPaths`, `rowGenPoly_delannoyTriangle`,
     `delannoyTriangle_recurrence`, `not_splits_delannoyTransform_counterexample`: The Delannoy
     triangle $D$, lattice-path counting, three-term recurrence, and cubic counterexample
     $\mathcal{T}_D((X + 3)^3) = X^3 + 14 X^2 + 59 X + 64$.

6. **`DelannoySquare.lean`** (Section 4):
   - `riordanMatrix`, `IsProperRiordan`, `riordanMatrix_one_X`, `isProperRiordan_one_X`,
     `isProperRiordan_triMul`, `triMul_riordanMatrix`, `delannoyTriangle_eq_riordanMatrix`,
     `delannoySquare_eq_riordanMatrix`: Riordan group law (`\eqref{FTRA}`) and explicit Riordan
     pairs for $D$ and $D^2$.
   - `hasBivarGenFun_delannoySquare`, `rowGenPoly_delannoySquare_initial`,
     `rowGenPoly_delannoySquare_recurrence`, `EulerianDelannoySquareConjecture`,
     `isNonposRealRooted_eulerianSquare_and_delannoySquare_initial`: Bivariate generating function
     and four-term recurrence for $D^2$, Section 4 conjecture, and initial-row verification.
