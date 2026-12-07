# Quantum LDPC Codes from Polynomial Minors (`arXiv:2610.19459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vahid Nourozi, Roxana Smarandache, and David G. M. Mitchell,
*Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`).

All declarations live inside `namespace Papers.arxiv_2610_19459` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source
`Minors-Code-latest.tex` (`arXiv:2610.19459v1`).

### 1. Monomial Factor $x^7$ in $\gamma_3(x)$ in the Section II Worked Example (Lines 214–220)

- **Source statement**: In the worked example of Section II (lines 211–220), for the $3 \times 4$
  polynomial matrix
  $$H(x) = \begin{bmatrix}
    1+x^2 & 1+x^4 & 1+x^6 & 1+x^8 \\
    x^4+x^{12} & x^{20}+x^{22} & x^{30}+x^{42} & x^{40}+x^{14} \\
    1+x^4 & x^{30}+x^{24} & x^{12}+x^{14} & x^3+x^{13}
  \end{bmatrix}$$
  over $\mathbb{F}_2[x]$, the paper lists the greatest common divisors of the $i \times i$ minors
  as $\gamma_1 = x^2 + 1$, $\gamma_2 = (x^2 + 1)^2$, and $\gamma_3 = (x^2 + 1)^3$, and infers
  $\gamma_3 / \gamma_2 = x^2 + 1$.
- **Note**: In $\mathbb{F}_2[x]$, the four $3 \times 3$ minors of $H(x)$ have the form
  $x^7 (x^2 + 1)^3 \cdot p_j(x)$ with $\gcd(p_1, p_2, p_3, p_4) = 1$, so the exact
  monic greatest common divisor is
  $$\gamma_3(x) = x^7 (x^2 + 1)^3$$
  rather than $(x^2 + 1)^3$, giving $\gamma_3(x) / \gamma_2(x) = x^7 (x^2 + 1)$.
- **Impact & Formalization**: Because $\gcd(x^7, x^N + 1) = 1$ for every $N \ge 1$ ($x$ is a unit
  in $R_N = \mathbb{F}_2[x]/(x^N + 1)$), the invariant factor
  $d_3(x) = \gcd(\gamma_3(x)/\gamma_2(x), x^N + 1) = \gcd(x^2 + 1, x^N + 1)$ and all subsequent
  rank and code-dimension calculations in Section II ($[[176, 10, 8]]$ and $[[176, 52, 8]]$ at
  $N = 44$) are unchanged. In `Papers/arxiv_2610_19459/WorkedExamples.lean`, the exact identity
  $\gamma_3(x) = X^7 (X^2 + 1)^3$ is proved in `secII_gammaMinor_three`, and the invariant-factor
  and dimension formulas are proved in `secII_invariantFactor`, `secII_cssDimension_44`, and
  `secII_cssDimension_44_sub`.

## Source & Attribution

- **Title**: *Quantum LDPC Codes from Polynomial Minors*
- **Authors**: Vahid Nourozi, Roxana Smarandache, David G. M. Mitchell
- **Source**: `arXiv:2610.19459v1` (`quant-ph`, `math.QA`, October 14, 2026),
  https://arxiv.org/abs/2610.19459
- **Copyright**: Copyright (c) 2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
  warranties.
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from the original LaTeX
  source `Minors-Code-latest.tex`; mathematical definitions,
  statements, and proofs were translated and formalized in Lean 4. No endorsement by the
  original authors is implied.

## Module Overview

- `Papers/arxiv_2610_19459/CirculantRing.lean` — Quotient polynomial ring
  $R_N = \mathbb{F}_2[X]/(X^N + 1)$ (`PolyQuotRing`), canonical quotient-to-codeword equivalence
  (`polyQuotEquivCodeword`), circulant ring homomorphism (`polyCirculantHom`), polynomial
  transpose involution (`polyTranspose`), shift-transpose identity (Eq. (4)),
  and block-circulant matrix expansion (`blockCirculant`).
- `Papers/arxiv_2610_19459/InvariantRank.lean` — Minor determinants (`minorDet`), minor gcds
  $\gamma_i$ (`gammaMinor`), invariant factors $d_i$ (`invariantFactor`), Smith normal form over
  $\mathbb{F}_2[X]$ (`exists_smithNormalForm`), and the circulant block-matrix rank formula
  (`rank_blockCirculant_eq`, Theorem 1).
- `Papers/arxiv_2610_19459/CSSMinors.lean` — CSS orthogonality (`binaryCSSOrthogonal_iff`),
  dimension (`cssDimension`, Eq. (5)), X/Z and overall minimum distances
  (`binaryCSSDistX`, `binaryCSSDistZ`, `cssDist`, Eq. (6)), minor kernel vectors
  (`mulVec_minorKernelVec_eq_zero`, Lemma 1), general
  polynomial-minor CSS code construction and dimension formula (`minorsCode_orthogonal`,
  `minorsCode_dimension_eq_of_succ`, Theorem 2, Eq. (7)),
  submatrix supercodes (`remark3_submatrix_supercode`), and generalized bicycle codes
  (`remark3_generalized_bicycle`, Remark 3).
- `Papers/arxiv_2610_19459/TwoByThreeConstruction.lean` — $2 \times 3$ polynomial minor
  construction over $\langle g(x) \rangle$ (`twoByThreeCheckX`, `twoByThreeCheckZ`,
  Eqs. (8)–(9)), orthogonality and cyclic-code membership
  (`twoByThreeCheck_orthogonal`, `twoByThreeCheck_cyclicCode_orthogonal`, Proposition 4),
  shifted $2 \times 3$ matrices (`shiftedTwoByThreeCheckX`,
  `shiftedTwoByThreeCheckZ`, Eqs. (10)–(11)), row and column weight
  formulas (Section III-A), and the dimension formula for odd $N$
  (`shiftedTwoByThree_dimension_of_odd`, Theorem 5, Eqs. (1), (12), and (13)).
- `Papers/arxiv_2610_19459/ResidueAndMultiplier.lean` — Residue conditions modulo an irreducible
  factor $p(x)$ (`shiftMinors_dvd_iff_exists_cubic`, `shiftMinors_zero_dvd_iff_exists_unity`,
  `shiftMinors_zero_dvd_of_mk_eq`, Proposition 6, Eqs. (14)–(16)),
  cube-root existence and counting over $\mathbb{F}_{2^r}$, general-shift CRT assembly
  (`exists_poly_of_crt_residue_conditions`, Section III-D), multiplier invariance of $\ker(H_Z)$
  (`blockCirculant_smul_checkedBy_eq_iff`, Proposition 7, Eq. (18)), and
  low-weight cyclic codeword generation via remainder collisions
  (`polyToCodeword_sum_X_pow_add_mem_cyclicCodeOfGenPoly`, Section IV-C,
  Eq. (31)).
- `Papers/arxiv_2610_19459/BitmaskVerification.lean` — Bitmask-to-polynomial bridge (`bpoly`)
  and reusable certificate lemmas for polynomial divisibility, Hamming weights, logical operator
  orthogonality/non-triviality, and pairwise distinct cyclic columns.
- `Papers/arxiv_2610_19459/WorkedExamples.lean` — Section II $3 \times 4$ worked example over
  $\mathbb{F}_2[X]$ and at $N = 44$ ($K = 10$ and supercode $K = 52$) and Section III-C residue
  construction modulo $p(x) = 1 + x + x^2$.
- `Papers/arxiv_2610_19459/TableExamples.lean` — Verification of $(\deg g, \deg g_1, K, w_X, w_Z)$
  for Examples 1–11 in Tables I and II,
  together with coprimality and parity-check invariance for the nonconstant multipliers
  $q_3, q_4, q_{10}, q_{11}$ (Eq. (18)).
- `Papers/arxiv_2610_19459/ConstructedCodes.lean` — Section IV-A Example 13 (`[[255, 80, 12]]`,
  Eqs. (19) and (21)) and Section IV-B Example 12
  (`[[189, 58, 10]]`, Eq. (25)), including exact gcds, residue congruences,
  ranks, code dimensions, row weights, explicit logical operators, all-ones membership in
  $\operatorname{row}(H_Z)$, and absence of weight-2 codewords in $\ker(H_Z)$ in Example 13.

## Scope Notes

- All algebraic, rank, dimension, row-weight, residue, multiplier-invariance, and explicit
  logical-operator statements in Sections II–IV and Tables I–II are formally proved under
  standard Lean axioms.
- Exact minimum-distance lower bounds obtained in the paper by exhaustive/computer search
  (such as $d = 8$ in Section II, $d = 12$ in Example 13, $d = 10$ in Example 12, and the
  minimum-distance column $d$ in Table I) are not formalized; where explicit logical operators
  are given in Section IV, the corresponding upper bounds ($d_X \le 12$ in Example 13;
  $d_X \le 10$ and $d_Z \le 12$ in Example 12) and the absence of weight-2 codewords in
  $\ker(H_Z)$ in Example 13 are formally proved.
