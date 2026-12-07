# Formalization of `arXiv:2608.19276v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *${}_5F_4$ evaluations and a family of $\pi^2+\log^2$ identities*
- **Author(s)**: Cetin Hakimoglu-Brown
- **Copyright**: Copyright © 2026 Cetin Hakimoglu-Brown (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.19276> (`arXiv:2608.19276v1`; arXiv math.NT, 2026-08-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Overview

All mathematical definitions, lemmas, theorems, explicit algebraic evaluations, and boundary
classifications from `main.tex` (`arXiv:2608.19276v1`) are
formalized inside `namespace Papers.arxiv_2608_19276` and exported by
`Papers/arxiv_2608_19276.lean`.

Three minor remark slips in `main.tex` (`arXiv:2608.19276v1`) are documented below under
`## Formalization Notes` together with their formalized counterexamples and sharp repairs; all
main theorems and evaluations hold as stated. Numerical decimal approximations in Table 1 and
the non-rigorous heuristic search remarks (`N ≤ 25` quadratic degree survey at
`main.tex:561-571` and `N ≤ 50` precision-$10^{-25}$ quintic search at `main.tex:690-727`,
explicitly described in the paper as evidence rather than proof) are not formalized as theorems,
while all exact symbolic identities, admissibility proofs, irrationality theorems, and boundary
results are formalized.

## Formalization Notes

Three minor statement discrepancies in remarks of `main.tex`
(`arXiv:2608.19276v1`) have been formalized with explicit counterexamples, sharp repairs, and
all downstream consequences under standard Lean axioms:

1. **Admissibility hypothesis in rational-$z$ necessity (`main.tex:551-552`, `arXiv:2608.19276v1`)**:
   The remark on rational arguments states that `"rationality of z requires \kappa \in \Q"`.
   Without the admissibility condition ($S^2 - 4P > 0$), $\kappa(\theta)$ can be irrational while
   $z$ is rational. In `Papers/arxiv_2608_19276/RationalArguments.lean`,
   `Papers.arxiv_2608_19276.pi_div_ten_rational_z_irrational_kappa` proves that at
   $\theta = \pi / 10$, $\kappa(\pi/10) = 2\cos(\pi/10)$ is irrational, whereas
   $r = \sqrt{1 + 2\sqrt{5}/5} > 0$ solves the matching cubic and yields
   `matchingZ (Real.pi / 10) r = 5` $\in \mathbb{Q}$ (with `cofactorDisc < 0`, hence
   inadmissible). The sharp repair `Papers.arxiv_2608_19276.no_rational_z_admissibleMember`
   proves that for every `AdmissibleMember ((j : ℝ) * Real.pi / (N : ℝ)) r z`, both $z$ and
   the ${}_5F_4$ argument $27z / 256$ are irrational (restoring the conclusion at
   `main.tex:556`).

2. **Irrationality of $r$ at $\theta = \pi / 2$ (`main.tex:553`, `arXiv:2608.19276v1`)**:
   The same remark states that `"among the three Niven angles only \theta=\pi/2 in fact yields rational r and z"`.
   While $z = 9 / 8$ is rational at $\theta = \pi / 2$ (as stated immediately afterward at
   `main.tex:553-554`), the unique positive root of the degenerated matching equation $3r^2 - 1 = 0$
   is $r = 1 / \sqrt{3}$, which is irrational. In `Papers/arxiv_2608_19276/RationalArguments.lean`,
   `Papers.arxiv_2608_19276.pi_div_two_niven_analysis` proves `Irrational (1 / Real.sqrt 3)`,
   uniqueness of the positive root $r = 1 / \sqrt{3}$, `matchingZ (Real.pi / 2) r = 9 / 8`,
   `cofactorDisc (Real.pi / 2) r = -5 / 3 < 0`, and inadmissibility of every $(r', z')$ at
   $\theta = \pi / 2$.

3. **Parameter $z = -2$ vs. $z = -1/2$ in the $s = 5$ quintic remark (`main.tex:708-709`, `arXiv:2608.19276v1`)**:
   In the computational evidence remark for $s = 5$, forcing the factor $x^2 + 1$ in the quintic
   fiber $x^3(1 - x)^2 = 1/z$ is reported to occur uniquely at $z = -2$, yielding the fiber
   $(x^2 + 1)(x^3 - 2x^2 + 2)$. Expanding $(x^2 + 1)(x^3 - 2x^2 + 2) = x^3(1 - x)^2 + 2$ matches
   $x^3(1 - x)^2 - z^{-1}$ when $z^{-1} = -2$, i.e., $z = -1 / 2$ rather than $z = -2$. In
   `Papers/arxiv_2608_19276/Boundary.lean`,
   `Papers.arxiv_2608_19276.not_isRoot_I_generalFiberPolyC_three_two_neg_two` proves
   `¬ (generalFiberPolyC 3 2 (-2 : ℂ)).IsRoot Complex.I`,
   `Papers.arxiv_2608_19276.isRoot_I_generalFiberPolyC_three_two_iff` proves
   `(generalFiberPolyC 3 2 z).IsRoot Complex.I ↔ z = -(1 / 2 : ℂ)`, and
   `Papers.arxiv_2608_19276.generalFiberPoly_three_two_neg_half` proves
   `(X ^ 2 + 1) * (X ^ 3 - 2 * X ^ 2 + 2) = generalFiberPoly 3 2 (-1 / 2)`. Moreover, in
   `Papers/arxiv_2608_19276/QuinticCofactor.lean`,
   `Papers.arxiv_2608_19276.quintic_cubic_cofactor_irrational_angle` proves that the cubic
   cofactor $X^3 - 2X^2 + 2$ has a unique real root $a \in (-1, 0)$ and a complex-conjugate pair
   with angle outside $\mathbb{Q}\pi$.

## Module Map

- **`Papers/arxiv_2608_19276.lean`**: Top-level umbrella module exporting all eight paper modules.
- **`Papers/arxiv_2608_19276/Defs.lean`**: Core definitions and algebraic matching identities
  (`criticalThreshold`, `baseIntegral`, `quarticIntegral`, `baseSeriesTerm`, `hypergeom5F4`,
  `fiberPoly`, `generalFiberPoly`, `fiberPolyC`, `generalFiberPolyC`, `kappa`, `matchingCubic`,
  `cofactorSum`, `cofactorProd`, `matchingZ`, `cofactorDisc`, `cofactorRootLarge`,
  `cofactorRootSmall`, `quadForm`, `AdmissibleMember`, `IsPureValue`, `oddParityCount`,
  `leftoverPairs`).
- **`Papers/arxiv_2608_19276/BetaSeries.lean`**: Beta-integral bounds, term-by-term series expansion
  of `baseIntegral` and `quarticIntegral`, reciprocal binomial ${}_5F_4$ identification
  (`quarticIntegral_eq_hypergeom5F4`), exact integer factor lemma (`exact_integer_factor_integral`),
  and symmetric weight reduction (`symmetric_weight_baseIntegral`,
  `symmetric_weight_quarticIntegral`, `mirror_quarticIntegral_eq`, `baseIntegral_three_one_eq`).
- **`Papers/arxiv_2608_19276/DilogarithmReduction.lean`**: Slit-plane complex Landen identity
  (`polylog_two_landen_slit`), fiber logarithm splitting (`fiber_log_one_sub_eq_sum_log`,
  `fiber_sum_log_one_sub_inv_eq_zero`), reduction of `quarticIntegral` to dilogarithms and squared
  logarithms (`quarticIntegral_eq_sum_integral_log_one_sub_div`,
  `quarticIntegral_eq_neg_sum_polylog_two`, `symmetric_weight_eq_half_sum_log_sq`,
  `quarticIntegral_eq_three_eighths_sum_log_sq_of_sym`), and conjugate Clausen cancellation
  (`polylog_two_inv_add_conj_im`, `polylog_two_I_add_polylog_two_neg_I`,
  `log_sq_add_log_conj_sq`).
- **`Papers/arxiv_2608_19276/MatchingAndMain.lean`**: Admissible member signs and root
  factorization (`admissibleMember_fiberPolyC_factorization`, `admissibleMember_signs`,
  `admissibleMember_iff_roots`), squared-log collapse (`collapse_log_identities`,
  `quarticIntegral_eq_split`), trisection angle and modulus uniqueness (`arg_one_sub_forced_root`,
  `arg_one_sub_inv_forced_root`, `modulus_formula_of_admissibleMember`,
  `matchingCubic_isRoot_modulus_formula`, `admissibleMember_of_angle_lt`,
  `unique_admissible_radius`), the main evaluation theorem (`main_evaluation_angle`,
  `main_evaluation`), and algebraic purity (`isAlgebraic_admissible_generators`,
  `admissibleMember_isPureValue`).
- **`Papers/arxiv_2608_19276/Examples.lean`**: Closed-form matching formula
  (`matchingZ_modulus_formula`) and the four explicit evaluations from Table 1 and Section 4:
  pentagon (`pentagon_kappa`, `pentagon_modulus_formula`, `pentagon_admissibleMember`,
  `pentagon_factors`, `pentagon_evaluation`), octagon (`octagon_kappa`, `octagon_matchingCubic_eq`,
  `octagon_modulus_eq`, `octagon_inadmissible_small_root`, `octagon_admissibleMember`,
  `octagon_factors`, `octagon_evaluation`), heptagon (`heptagon_kappa_cubic`,
  `heptagon_modulus_eq_kappa`, `heptagon_admissibleMember`, `heptagon_evaluation`), and nonagon
  (`nonagon_admissibleMember`, `nonagon_evaluation`).
- **`Papers/arxiv_2608_19276/RationalArguments.lean`**: Rational-argument equivalence
  (`rational_z_iff_rational_5F4_arg`, `irrational_z_iff_irrational_5F4_arg`), Niven angle
  characterization (`kappa_rat_iff_niven_angles`), irrationality at $\pi/3$ and $2\pi/3$
  (`pi_div_three_matchingZ_irrational`, `two_pi_div_three_matchingZ_irrational`), exact $\pi/2$
  analysis (`pi_div_two_niven_analysis`), non-admissible rational-$z$ counterexample
  (`pi_div_ten_rational_z_irrational_kappa`), and the Galois-theoretic irrationality theorem for
  all admissible members (`no_rational_z_admissibleMember`).
- **`Papers/arxiv_2608_19276/Boundary.lean`**: Real- and complex-root counts
  (`real_root_count_generalFiberPoly`, `complex_root_count_generalFiberPoly`), maximality of
  automatic purity at $s \le 4$ (`leftoverPairs_eq_zero_iff_cases`,
  `maximality_of_automatic_purity`), convergent $s = 3$ cubic witness (`cubicWitness_neg`,
  `cubicWitness_lt_criticalThreshold`, `cubicWitness_factorization`), and the $s = 5$ quintic
  parameter correction (`quintic_leftoverPairs`, `isRoot_I_generalFiberPolyC_three_two_iff`,
  `not_isRoot_I_generalFiberPolyC_three_two_neg_two`, `generalFiberPoly_three_two_neg_half`).
- **`Papers/arxiv_2608_19276/QuinticCofactor.lean`**: Galois-theoretic proof that the cubic cofactor
  $X^3 - 2X^2 + 2$ in the $(3, 2)$ quintic fiber at $z = -1/2$ has a unique real root and a
  complex-conjugate pair whose angle is not a rational multiple of $\pi$
  (`quintic_cubic_cofactor_irrational_angle`).
