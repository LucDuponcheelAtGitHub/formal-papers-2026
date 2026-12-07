# `Papers/arxiv_2602_19132`: Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second Kind

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `main.tex` (`arXiv:2602.19132v2`) in
`namespace Papers.arxiv_2602_19132`.

## Source & Attribution

- **Title**: *Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second Kind*
- **Author(s)**: Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos
- **Copyright**: Copyright © 2026 Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19132 (`arXiv:2602.19132v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Polynomials, reversals, self-reciprocity, closed-unit-disk root stability, multivariable syzygies,
and Chebyshev polynomials of the first and second kinds are stated directly on canonical carriers
from `Mathlib`, `TauCeti`, and `PaperLib` (`Polynomial.Chebyshev.{U,T}`, `Polynomial.reverse`,
`Polynomial.IsSelfReciprocal`, `Polynomial.HasRootsInClosedUnitDisk`, `MvPolynomial`,
`TauCeti.Algebra.Polynomial.Reverse`, and
`PaperLib.Analysis.OrthogonalPolynomials.{ChebyshevDeriv,ChebyshevII}`). Seven typographical,
sign, prefactor, or boundary-hypothesis discrepancies in `arXiv:2602.19132v2` are recorded in
[Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2602_19132.lean](Papers/arxiv_2602_19132/) — root export umbrella importing all 15
  modules.
- [CohnCriterion.lean](Papers/arxiv_2602_19132/CohnCriterion.lean) — self-reciprocal (`Polynomial.IsSelfReciprocal`) and
  antisymmetric reciprocal polynomials, A. Cohn's unit-circle criterion (Theorem 1.1) via
  `Polynomial.HasRootsInClosedUnitDisk`, dominant-leading-term disk bound,
  `antisymmetricReciprocalPoly` (Eq. (8)), `coeffSpacePoly`, and `quadrinomialP` / `quadrinomialQ`.
- [AuxiliaryResults.lean](Papers/arxiv_2602_19132/AuxiliaryResults.lean) — Section 2 Chebyshev-II expansions
  (Eqs. (1)–(3)), simple real roots in `(-1, 1)`, positive
  zero enumeration `chebyshevDerivPosRoot`, and paired quadratic factorizations of $U_N^{(s)}$.
- [JoukowskyLift.lean](Papers/arxiv_2602_19132/JoukowskyLift.lean) — half-angle Joukowsky lift `chebyshevDerivJoukowsky`,
  Lemma 2.1 unit-circle factorization, self-reciprocity, and Lemma 2.2 for
  $s = 0, 1$.
- [MainIdentities.lean](Papers/arxiv_2602_19132/MainIdentities.lean) — Section 3 Theorem 3.1 (Eq. (4)),
  Chebyshev-$T$/$U$ and $\Theta_{N,s}$ formulas, normalized polynomial `normalizedJoukowskyPoly`
  ($F_{N, s}(z)$) with items 1–6 (plus item 5 and Abstract discrepancy witnesses), Theorem 3.2
  (Eqs. (6)–(7)), and Corollary 3.3 extremal factorization.
- [ExtremalBounds.lean](Papers/arxiv_2602_19132/ExtremalBounds.lean) — Section 4 Lemma 4.1, Theorem 4.2 (Eq. (9)),
  inner/outer box inclusions `innerL1Cube` ($\tilde\Pi$) $\subseteq$
  `unitCircleCoeffSet` ($\mathcal{U}_{N,s}$) $\subseteq$ `outerParallelepiped` ($\hat\Pi$),
  box and $\ell^1$ sharpness, direct Abstract coefficient-bound refutation
  (`abstract_coeff_bound_refutation`), sparse $s = 2$ parity and $\bmod\ 4$ analysis
  (`sparseGamma2Poly`), and Section 5 reflected positive-coefficient extremal polynomial $P(-z)$
  (`main.tex` line 582).
- [BoundaryExamples.lean](Papers/arxiv_2602_19132/BoundaryExamples.lean) — Section 5 trigonometric sums `trigSinSum`
  ($S(t)$) and `trigCosSum` ($C(t)$), unit-circle evaluation formulas for $P(e^{it}), P'(e^{it}),
  P'(1), P'(-1)$, semicircle multiplicity criterion (Condition A), and boundary slices
  `boundarySetTau` ($U_\tau$), `boundarySetZero` ($U_0$), `boundarySetPi` ($U_\pi$).
- [IntroQuadrinomials.lean](Papers/arxiv_2602_19132/IntroQuadrinomials.lean) — Section 1 unit-circle ranges for $p(z)$ and
  $q(z)$ and the four extreme factorizations (i)–(iv) of $q(z)$ (including case (iii) sign repair
  and counterexample).
- [LowOrderBoundaries.lean](Papers/arxiv_2602_19132/LowOrderBoundaries.lean) — Section 5 $s = 1$ boundary slices and
  unconditional $s = 2$ Cramer curve `s2Curve` unit-circle membership (`s2Curve_mem_boundarySetTau`),
  `mem_boundarySetTau_two_iff`, and full union equality `iUnion_boundarySetTau_two_eq_image_s2Curve`
  for $U_\tau$ ($\tau \in (0, \pi)$).
- [S2EndpointAnalysis.lean](Papers/arxiv_2602_19132/S2EndpointAnalysis.lean) — endpoint sign/derivative constraints,
  $s = 2$ trigonometric derivatives (`trigSinSum_two_eq`, `s2_trig_derivs`), and
  higher-multiplicity alternating-chain root builders for $s = 2$.
- [S2VerticesAndReflections.lean](Papers/arxiv_2602_19132/S2VerticesAndReflections.lean) — $s = 2$ boundary corners, odd-$N$
  reflection between $U_0$ and $U_\pi$, and even-$N$ trigonometric reduction for $U_\pi$.
- [S2BoundaryZeroSlices.lean](Papers/arxiv_2602_19132/S2BoundaryZeroSlices.lean) — complete $s = 2$ characterizations of
  $U_0$ (odd and even $N$) and odd-$N$ $U_\pi$, plus universal refutation and sharp repair for the
  even-$N$ $U_0$ lower endpoint.
- [S2BoundaryPiSlices.lean](Papers/arxiv_2602_19132/S2BoundaryPiSlices.lean) — complete $s = 2$ characterization of $U_\pi$
  for even $N \ge 2$.
- [FigureOneWitnesses.lean](Papers/arxiv_2602_19132/FigureOneWitnesses.lean) — Section 5 Figure 1 (`fig1a.eps`,
  `fig1b.eps`) concrete geometric, Cramer curve, and discrepancy witnesses at $N = 11$ and $N = 12$.
- [ChebyshevExpansions.lean](Papers/arxiv_2602_19132/ChebyshevExpansions.lean) — Section 6 Theorem 6.1 (Eq. (10))
  Chebyshev-II derivative expansion in terms of shifted $U_k$ and specializations $s = 1, 2, 3$.
- [ChebyshevSyzygy.lean](Papers/arxiv_2602_19132/ChebyshevSyzygy.lean) — Section 6 specializations $s = N - 2, N - 1, N$,
  Corollary 6.2 odd–even relations, and the Bedratyuk–Lunio multivariate polynomial
  syzygy (`chebyshevSyzygyMvPoly`).

## Source Correspondence

| Source location (`main.tex`, `arXiv:2602.19132v2`) | Lean module(s) | Key declaration(s) |
| :--- | :--- | :--- |
| Abstract (lines 32–55) | `MainIdentities`, `ExtremalBounds`, `ChebyshevExpansions` | `abstract_coeff_bound_refutation`, `abstract_display_formula_ne_extremal`, `extremalAntisymmetricPoly_eq_prod`, `one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU` |
| Section 1, $p(z), q(z)$ ranges & factorizations (lines 58–94) | `IntroQuadrinomials` | `allRootsOnUnitCircle_quadrinomialP_iff`, `allRootsOnUnitCircle_quadrinomialQ_iff`, `quadrinomialQ_neg_extremal_eq_prod_of_odd`, `quadrinomialQ_neg_extremal_eq_prod_of_even`, `quadrinomialQ_pos_extremal_eq_prod_of_even`, `quadrinomialQ_one_eq_prod_of_odd` |
| Section 1, reciprocal symmetry & Cohn criterion, Theorem 1.1 (lines 96–110) | `CohnCriterion` | `Polynomial.IsSelfReciprocal`, `Polynomial.HasRootsInClosedUnitDisk`, `IsAntisymmetricReciprocal`, `IsReciprocal`, `allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk` |
| Section 2, Eqs. (1)–(3) (lines 124–146) | `AuxiliaryResults` | `chebyshevU_eq_sum`, `chebyshevU_neg`, `iterate_derivative_chebyshevU_eq_sum`, `iterate_derivative_chebyshevU_eq_sum_prodinger` |
| Section 2, Lemmas 2.1–2.2, Joukowsky lift (lines 148–200) | `JoukowskyLift` | `chebyshevDerivJoukowsky`, `chebyshevDerivJoukowsky_eq_prod`, `allRootsOnUnitCircle_chebyshevDerivJoukowsky`, `chebyshevDerivJoukowsky_zero`, `chebyshevDerivJoukowsky_one` |
| Section 3, Theorem 3.1, Eq. (4), $T$/$U$ & $\Theta_{N,s}$ (lines 204–282) | `MainIdentities` | `chebyshevDerivJoukowsky_eq_sum_choose`, `iterate_derivative_chebyshevU_eq_sum_chebyshevT`, `iterate_derivative_chebyshevU_eq_theta_add_sum` |
| Section 3, $F_{N,s}(z)$ and items 1–6 (lines 285–357) | `MainIdentities` | `normalizedJoukowskyPoly`, `normalizedJoukowskyPoly_eq_prod`, `normalizedJoukowskyPoly_sub_two`, `normalizedJoukowskyPoly_sub_one` |
| Section 3, Theorem 3.2, Eqs. (6)–(7), Corollary 3.3 (lines 361–415) | `MainIdentities` | `one_sub_X_pow_mul_normalizedJoukowskyPoly`, `extremalGamma`, `extremalAntisymmetricPoly_eq_prod` |
| Section 4, Eq. (8), Lemma 4.1, Theorem 4.2, Eq. (9), $\hat\Pi, \tilde\Pi$, sparse $s=2$ (lines 417–466) | `ExtremalBounds` | `allRootsOnUnitCircle_coeffSpacePoly_of_sum_abs_le_one`, `abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle`, `innerL1Cube_subset_unitCircleCoeffSet`, `unitCircleCoeffSet_subset_outerParallelepiped`, `outerParallelepiped_minimal`, `not_l1Ball_subset_unitCircleCoeffSet_of_one_lt`, `le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three`, `abs_le_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one` |
| Section 5, $S(t), C(t)$, Condition A, $U_\tau, U_0, U_\pi$ (lines 467–510) | `BoundaryExamples` | `trigSinSum`, `trigCosSum`, `aeval_exp_I_mul_antisymmetricReciprocalPoly`, `aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly`, `allRootsOnUnitCircle_iff_semicircle_multiplicity`, `boundarySetTau`, `boundarySetZero`, `boundarySetPi` |
| Section 5, $s=1$ & $s=2$ Cramer curve (lines 511–548) | `LowOrderBoundaries` | `boundarySetTau_one_eq_empty`, `mem_unitCircleCoeffSet_one_iff`, `s2Curve`, `allRootsOnUnitCircle_coeffSpacePoly_s2Curve`, `s2Curve_mem_boundarySetTau`, `mem_boundarySetTau_two_iff`, `iUnion_boundarySetTau_two_eq_image_s2Curve` |
| Section 5, $s=2$ $U_0, U_\pi$ slices & Figure 1 (lines 549–580) | `S2EndpointAnalysis`, `S2VerticesAndReflections`, `S2BoundaryZeroSlices`, `S2BoundaryPiSlices`, `FigureOneWitnesses` | `mem_boundarySetZero_two_iff_of_odd`, `mem_boundarySetPi_two_iff_of_odd`, `mem_boundarySetZero_two_iff_of_even`, `mem_boundarySetPi_two_iff_of_even`, `figureOne_witnesses_eleven_twelve` |
| Section 5, positive-coefficient $P(-z)$ remark (line 582) | `ExtremalBounds` | `comp_neg_X_antisymmetricReciprocalPoly_of_even`, `coeff_nonneg_comp_neg_X_extremalAntisymmetricPoly`, `coeff_pos_comp_neg_X_extremalAntisymmetricPoly_self` |
| Section 6, Theorem 6.1, Eq. (10), $s = 1, 2, 3, N-2, N-1, N$, Corollary 6.2, syzygy (lines 585–688) | `ChebyshevExpansions`, `ChebyshevSyzygy` | `one_sub_X_sq_pow_mul_iterate_derivative_chebyshevU`, `two_mul_one_sub_X_sq_mul_derivative_chebyshevU`, `sum_choose_mul_chebyshevU_two_mul`, `sum_odd_chebyshevU_eq_X_mul_sum_even_chebyshevU`, `chebyshevSyzygyMvPoly`, `chebyshevSyzygyMvPoly_ne_zero`, `aeval_chebyshevU_chebyshevSyzygyMvPoly` |

## Formalization Notes

This document records the seven mathematical, typographical, sign, and hypothesis discrepancies found
while formalizing `main.tex` (`arXiv:2602.19132v2`: *Reciprocal
Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev Polynomials of the Second
Kind* by Dmitriy Dmitrishin, Daniel Gray, and Alexander Stokolos). Every mathematical discrepancy
below is accompanied by a compiling Lean counterexample on canonical carriers satisfying all
standing hypotheses of the source paper, together with the repaired theorem proved in
`Papers/arxiv_2602_19132/`.

### 0. Sign Misprint in Introductory Antisymmetric Polynomial Display (Introduction, `main.tex` line 109)

- **Source statement (`arXiv:2602.19132v2`)**: Line 109 introduces "a reciprocal antisymmetric
  polynomial of the form $P(z) = \sum_{j = 0}^s (-1)^j \gamma_j (z^j + z^{N + s + 1 - j})$ with
  $(\gamma_0 = 1)$", writing $+$ instead of $-$ between $z^j$ and $z^{N + s + 1 - j}$. Everywhere
  else in the paper (Abstract line 35, Theorem 3.2 line 364, Eq. (8) line 421, line 433, line 465,
  and line 469), the antisymmetric definition $P(z) = \sum_{j = 0}^s (-1)^j \gamma_j (z^j -
  z^{N + s + 1 - j})$ is used.
- **Formalized carrier in Lean**: `Papers.arxiv_2602_19132.antisymmetricReciprocalPoly`
  (`CohnCriterion.lean`), verified antisymmetric reciprocal in
  `Papers.arxiv_2602_19132.isAntisymmetricReciprocal_antisymmetricReciprocalPoly`.

### 1. Abstract Extremal Coefficient Display (Abstract, `main.tex` lines 38, 40–41)

- **Source statement (`arXiv:2602.19132v2`)**: Lines 38 and 40–41 write the extremal bound and
  coefficients as $\binom{s}{j}\binom{N + s + 1}{j}^{-1}$, omitting the binomial factor
  $\binom{N}{j}^{-1}$ and placing $\binom{N + s + 1}{j}$ in the denominator instead of the
  numerator. By contrast, Section 3 (Corollary 3.3, line 402) and Section 4 (Theorem 4.2, line
  441) give the accurate formula $\binom{s}{j}\binom{N + s + 1}{j}\binom{N}{j}^{-1}$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2602_19132.abstract_coeff_bound_refutation` (`ExtremalBounds.lean`) directly
    refutes the coefficient inequality on line 38 at $N = 1, s = 1$: `coeffExt 1 ![3]` gives a
    valid unit-circle polynomial (`antisymmetricReciprocalPoly 1 1 (coeffExt 1 ![3]) = (1 - X)^3`)
    with $|\gamma_1| = 3 > \frac{1}{3} = \binom{1}{1}\binom{3}{1}^{-1}$.
  - `Papers.arxiv_2602_19132.abstract_display_formula_ne_extremal` (`MainIdentities.lean`) shows
    at $N = 1, s = 1$ that the abstract display on lines 40–41 produces
    $1 - z^3 - \frac{1}{3}(z - z^2) \ne (1 - z)^3$.
- **Repaired statement in Lean**: `Papers.arxiv_2602_19132.extremalGamma`,
  `Papers.arxiv_2602_19132.extremalAntisymmetricPoly_eq_prod` (`MainIdentities.lean`), and
  `Papers.arxiv_2602_19132.abs_gamma_le_extremalGamma_of_allRootsOnUnitCircle`
  (`ExtremalBounds.lean`).

### 2. Sign in Factorization (iii) of $q(z)$ for Even $N$ (Section 1, `main.tex` line 87)

- **Source statement (`arXiv:2602.19132v2`)**: For even $N \ge 4$ and $\kappa = \frac{N}{N - 2}$,
  item (iii) writes
  $q(z) = (1 - z)(1 + z)^3 \prod_{j = 1}^{(N - 4) / 2} (1 + z^2 + 2z\gamma_j)$, where
  $\gamma_j = 1 - 2(\nu_j^{(1)})^2$ and $\nu_j^{(1)}$ are the positive roots of $U_{N - 2}'$.
  Since $N$ is even, $q_\kappa(z) = q_{-\kappa}(-z)$, so substituting $z \mapsto -z$ into case (ii)
  flips the linear term in each quadratic factor to $1 + z^2 - 2z\gamma_j$.
- **Counterexamples in Lean**: `Papers.arxiv_2602_19132.quadrinomialQ_even_extremal_pos_ne_paper_plus_sign`
  (`IntroQuadrinomials.lean`) refutes the $+2z\gamma_j$ sign for every even $N \ge 6$ by showing the
  $[z^1]$ coefficient equals $4 - \frac{N}{N - 2} \ne \frac{N}{N - 2}$; concretely at $N = 6$
  (`quadrinomialQ_six_extremal_pos_ne_paper_plus_sign`), $[z^1]$ is $\frac{5}{2} \ne \frac{3}{2}$.
- **Repaired statement in Lean**: `Papers.arxiv_2602_19132.quadrinomialQ_pos_extremal_eq_prod_of_even`
  (`IntroQuadrinomials.lean`).

### 3. Closed Form of $F_{N, N - 2}(z)$ (Section 3, item 5, `main.tex` line 354)

- **Source statement (`arXiv:2602.19132v2`)**: Item 5 writes $F_{N, N - 2}(z) = (1 + z)^2$, whereas
  from the definition on line 285,
  $F_{N, N - 2}(z) = 1 + \frac{2(N - 1)}{N}z + z^2$ for all $N \ge 2$.
- **Counterexamples in Lean**: `Papers.arxiv_2602_19132.normalizedJoukowskyPoly_sub_two_ne_one_add_X_sq`
  (`MainIdentities.lean`) shows $F_{N, N - 2} \ne (1 + X)^2$ for every $N \ge 2$, and
  `Papers.arxiv_2602_19132.normalizedJoukowskyPoly_two_zero` witnesses
  $F_{2, 0}(z) = 1 + z + z^2 \ne (1 + z)^2$ at $N = 2$.
- **Repaired statement in Lean**: `Papers.arxiv_2602_19132.normalizedJoukowskyPoly_sub_two`
  (`MainIdentities.lean`).

### 4. Upper Bound on $\gamma_2$ for Odd $N \equiv 1 \pmod 4$ in the Sparse $s = 2$ Example (Section 4, `main.tex` line 465)

- **Source statement (`arXiv:2602.19132v2`)**: For $P(z) = (1 - z^{N + 3}) + \gamma_2(z^2 - z^{N + 1})$,
  line 465 states $\gamma_2 \le 1$ unconditionally for odd $N$. Substituting $z^2 = w$ gives
  $P(z) = q_{(N + 3) / 2}(w)$: when $N \equiv 3 \pmod 4$, $(N + 3)/2$ is odd so $\gamma_2 \le 1$
  holds, whereas when $N \equiv 1 \pmod 4$ (`N = 4m + 1`, $m \ge 1$), $(N + 3)/2 = 2m + 2$ is even,
  allowing $|\gamma_2| \le \frac{N + 3}{N - 1} = \frac{m + 1}{m} > 1$.
- **Counterexamples in Lean**: `Papers.arxiv_2602_19132.allRootsOnUnitCircle_sparseGamma2Poly_five_two`
  (`ExtremalBounds.lean`) verifies that at $N = 5, \gamma_2 = 2 > 1$,
  $P(z) = (1 - z^2)(1 + z^2)^3$ has all complex zeros on the unit circle, and
  `not_forall_odd_le_one_of_allRootsOnUnitCircle_sparseGamma2Poly` refutes the universal odd-$N$
  upper bound $\gamma_2 \le 1$.
- **Repaired statements in Lean**:
  `Papers.arxiv_2602_19132.le_one_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_three`
  ($\gamma_2 \le 1$ for $N = 4m + 3$),
  `Papers.arxiv_2602_19132.abs_le_of_allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one`
  ($|\gamma_2| \le \frac{N + 3}{N - 1} = \frac{m + 1}{m}$ for $N = 4m + 1$, $m \ge 1$), and
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_sparseGamma2Poly_four_mul_add_one_extremal`
  (`ExtremalBounds.lean`).

### 5. Endpoint Multiplicity in Condition A and Prefactor/Sign Conventions for $P'(e^{it}), P'(1), P'(-1)$ (Section 5, `main.tex` lines 471, 475, 483, 486–489)

- **Source statements (`arXiv:2602.19132v2`)**:
  1. Line 471 ("Condition A") asserts that all zeros of $P(z)$ lie on the unit circle iff $S(t)$
     has $\lfloor \frac{N + s + 3}{2} \rfloor$ zeros on $[0, \pi]$ counted with multiplicity. This
     count requires $m_1 = 1$ and $m_{-1} \le 1$, since interior roots of $S$ contribute twice to
     $\deg P = N + s + 1$ while endpoint roots $z = \pm 1$ contribute once.
  2. Line 475 writes an extra factor $i$ in $P'(e^{it})$ (making the expression for $P'(1)$ on line
     483 purely imaginary), and lines 487–488 write the opposite sign for $P'(-1)$ when $N - s$ is
     odd and an extra $-i$ factor when $N - s$ is even.
- **Counterexamples in Lean (`BoundaryExamples.lean`)**:
  - `closedUpperSemicircleMultSum_ne_paper_bound_extremal_one_one`: at the extremal polynomial
    $N = 1, s = 1, \gamma_1 = 3$ ($P(z) = (1 - z)^3$), all roots lie on the unit circle yet the
    closed-upper-semicircle multiplicity sum is $3 \ne 2 = \lfloor 5/2 \rfloor$.
  - `aeval_exp_I_mul_derivative_ne_paper_i_prefactor` ($N = 2, s = 1, \gamma = (1, 0), t = 0$:
    $P'(1) = -4 \ne -4i$), `eval_one_derivative_ne_paper_i_prefactor`,
    `eval_neg_one_derivative_of_odd_ne_paper_neg` ($N = 2, s = 1$: $P'(-1) = 4 \ne -4$), and
    `eval_neg_one_derivative_of_even_ne_paper_i_prefactor` ($N = 1, s = 1$: $P'(-1) = -3 \ne 3i$).
- **Repaired statements in Lean (`BoundaryExamples.lean`)**:
  `allRootsOnUnitCircle_iff_semicircle_multiplicity` ($m_1 + m_{-1} + 2\sum_{z \in S^1_+} m_z =
  N + s + 1$), `closedUpperSemicircleMultSum_eq_of_simple_endpoints`,
  `aeval_exp_I_mul_derivative_antisymmetricReciprocalPoly`,
  `eval_one_derivative_antisymmetricReciprocalPoly`,
  `eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd`, and
  `eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even`.

### 6. Even-$N$ Lower Endpoint of $U_0$ for $s = 2$ (Section 5, `main.tex` line 551)

- **Source statement (`arXiv:2602.19132v2`)**: Line 551 gives
  $U_0 = \{(\gamma_1, \gamma_2) : \gamma_2 = \frac{N + 1}{N - 1}\gamma_1 - \frac{N + 3}{N - 1},\
  \gamma_1 \in [0, 2\frac{N + 3}{N}]\}$ without restricting $N$ to be odd. For every even $N \ge 2$,
  nonnegativity of $P(-1) = 2(1 + \gamma_1 + \gamma_2) = \frac{4(N\gamma_1 - 2)}{N - 1} \ge 0$
  requires $\gamma_1 \ge \frac{2}{N}$, matching the intersection vertex
  $(\frac{2}{N}, -\frac{N + 2}{N}) \in U_0 \cap U_\pi$ shown in Figure 1(b) (`fig1b.eps`, $N = 12$)
  at $(1/6, -7/6)$.
- **Counterexamples in Lean**: `Papers.arxiv_2602_19132.zero_bottom_not_mem_boundarySetZero_two_of_even`
  and `Papers.arxiv_2602_19132.not_forall_even_boundarySetZero_two_zero_left`
  (`S2BoundaryZeroSlices.lean`) prove for every even $N \ge 2$ that $(0, -\frac{N + 3}{N - 1})$
  yields $P(-1) = -\frac{8}{N - 1} < 0$ and fails membership in both $\mathcal{U}_{N, 2}$ and $U_0$;
  at $N = 12$, `figureOne_witnesses_eleven_twelve` (`FigureOneWitnesses.lean`) records
  $(0, -15/11) \in \hat\Pi_{12}$ with $P(-1) = -8/11 < 0$.
- **Repaired statement in Lean**: `Papers.arxiv_2602_19132.mem_boundarySetZero_two_iff_of_even`
  (`S2BoundaryZeroSlices.lean`), establishing the exact segment $\frac{2}{N} \le \gamma_1 \le
  2\frac{N + 3}{N}$ (and `mem_boundarySetZero_two_iff_of_odd` for odd $N \ge 3$).
