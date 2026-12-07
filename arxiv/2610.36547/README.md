# Formalization of *On an Exponent-Preserving Duality for Coxeter Multiarrangements of Type $B_2$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Shota Maehara, *"On an Exponent-Preserving Duality for Coxeter Multiarrangements of Type $B_2$"* ([arXiv:2610.36547v1](https://arxiv.org/abs/2610.36547)), all inside `namespace Papers.arxiv_2610_36547`.

## Source & Attribution

- **Title**: *On an exponent-preserving duality for Coxeter multiarrangements of type $B_2$*
- **Author(s)**: Shota Maehara
- **Copyright**: Copyright © 2026 Shota Maehara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36547 (`arXiv:2610.36547v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Over any field $K$ with $\mathrm{char}\,K \neq 2$, the Coxeter arrangement $\mathcal{A}(B_2)$ in $K^2$ consists of the four reflecting lines $x = 0$, $y = 0$, $x - y = 0$, and $x + y = 0$. Given a balanced multiplicity $m : \mathcal{A}(B_2) \to \mathbb{Z}_{>0}$ of even size $|m|$, its apolar-dual multiplicity $m^\perp(H) := |m| / 2 - m(H)$ preserves positivity, balancedness, and size. The main theorem (`theorem:main`) proves that when $\mathrm{char}\,K = 0$ or $p := \mathrm{char}\,K \ge 3$ with $|m| \le 2p + 2$, the logarithmic derivation modules $D(\mathcal{A}(B_2), m)$ and $D(\mathcal{A}(B_2), m^\perp)$ share the same exponents.

The proof combines:
1. Graded kernel characterizations $\ker \Psi \cong D(\mathcal{A}, m)$ and $\ker \Psi_n \cong D(\mathcal{A}, m)_n$ for $n \ge \max_{H \in \mathcal{A}} m(H)$.
2. Linear-algebraic duality via a non-degenerate bilinear form $B$ on $S_n$, producing $\sigma : \bigoplus_{H \in \mathcal{A}} (\alpha_H^{m(H)} S_{n - m(H)})^\perp \to S_n^{\oplus \ell}$ and $\dim_K D(\mathcal{A}, m)_n = \dim_K \ker \sigma + 2(n + 1) - |m|$ for $\ell = 2$.
3. The two-dimensional apolar pairing $B_n(f, g) = g(\partial_y, -\partial_x)(f)$, which is non-degenerate when $p = 0$ or $n < p$ and satisfies $(\alpha^m S_{n - m})^\perp = \alpha^{n - m + 1} S_{m - 1}$.
4. The prime-characteristic border case ($|m| \in \{2p, 2p + 2\}$) handled via the Frobenius derivation $\theta_F = x^p \partial_x + y^p \partial_y$, and the remaining range ($p = 0$ or $|m| \le 2p - 2$) via the linear isomorphism $\ker \sigma \simeq_K D(\mathcal{A}(B_2), m^\perp)_{s - 1}$ at degree $s - 1 = |m| / 2 - 1$.

## Module Structure

Shared hyperplane-arrangement carriers, textbook Section 2 theorems, the Coxeter $B_2$ arrangement, balanced peak points, and open arrangement conjectures—including `HyperplaneArrangement.logDerMultiSubmodule`, `HyperplaneArrangement.multi_saito_criterion`, `HyperplaneArrangement.multi_saito_criterion_span`, `HyperplaneArrangement.IsBalancedMulti`, `HyperplaneArrangement.isFreeMultiCentral_of_finrank_eq_two`, `HyperplaneArrangement.multiExponents_of_half_le` (Wakefield–Yuzvinsky), `HyperplaneArrangement.abs_sub_le_card_sub_two_of_isBalancedMulti` (Abe's balanced difference bound), `HyperplaneArrangement.coxeterB2Arrangement`, `HyperplaneArrangement.IsBalancedPeakPoint`, `HyperplaneArrangement.TeraoConjecture`, and `HyperplaneArrangement.CoxeterB2NonPeakConjecture`—are imported from `PaperLib.Geometry.HyperplaneArrangement.*`.

The paper-specific formalization in [../arxiv-2610.36547.lean](Papers/arxiv_2610_36547/) exports six modules:

- [GradedDerivations.lean](Papers/arxiv_2610_36547/GradedDerivations.lean): graded polynomial dimension formula $\dim_K S_n = \binom{n + \ell - 1}{\ell - 1}$ (`finrank_homogeneousSubmodule`), graded derivation spaces `(Der S)_n` and `D(A, m)_n` (`homogDerivSubmodule`, `logDerHomogSubmodule`), internal direct sum decomposition (`isInternal_logDerMultiSubmodule`), and kernel characterizations `kerPsiEquiv` and `kerPsiHomogEquiv`.
- [SigmaDuality.lean](Papers/arxiv_2610_36547/SigmaDuality.lean): bilinear form extension `piBilinForm` (`nondegenerate_piBilinForm`), orthogonal complement equivalence `perpendicularComplementEquiv`, the linear map `sigmaMap`, its dual-composition factorization `sigmaMap_eq_comp`, rank equality `finrank_range_sigmaMap`, and dimension formulas `homogLogDerDim_eq_of_sigmaMap`, `homogLogDerDim_dimTwo_eq_int`, and `homogLogDerDim_dimTwo_eq`.
- [ApolarPairing.lean](Papers/arxiv_2610_36547/ApolarPairing.lean): differential operator algebra homomorphism `apolarDiffOp`, apolar pairing `apolarPairing` (`C_apolarPairing_eq`), non-degeneracy (`nondegenerate_apolarPairing`), and orthogonal complement identity `leftOrthogonal_apolarPairing_eq`.
- [DimensionTwoReduction.lean](Papers/arxiv_2610_36547/DimensionTwoReduction.lean): Section 2 recalls (`saitoCriterion`, `saitoCriterion_basis`, `saitoCriterion_sum_degrees`, `IsBalanced`, `unbalanced_multiExponents`, `balanced_exponent_diff_le`, `isFree_dimTwo`), minimal-exponent bound `mul_minExponent_le_sum` / `minExponent_le_sum_div`, half-minus-one dimension formula `logDerZDim_half_sub_one_eq` / `homogLogDerDim_half_sub_one_eq`, exponent determination (`multiExponents_eq_of_homogLogDerDim_half_sub_one_eq`), Frobenius derivation `frobeniusDeriv`, border-case propositions `multiExponents_border` / `multiExponents_border_central`, and non-vacuity witness `exists_isDefinedOverPrimeField_border`.
- [CoxeterB2Duality.lean](Papers/arxiv_2610_36547/CoxeterB2Duality.lean): Coxeter arrangement recall `coxeterB2Arrangement` (`associated_definingPoly_coxeterB2`, `coxeterB2Arrangement_char_two`), dual multiplicity `dualMultiplicity` (`pos_dualMultiplicity`, `dualMultiplicity_add`, `sum_dualMultiplicity`, `dualMultiplicity_involutive`, `isBalancedMulti_dualMultiplicity`), border corollary `multiExponents_coxeterB2_border`, isomorphism `kerSigmaEquivLogDerDual`, main duality theorem `multiExponents_coxeterB2_dual`, and non-vacuity witnesses `exists_multiExponents_coxeterB2_dual_charZero` and `exists_multiExponents_coxeterB2_dual_charPos`.
- [ApplicationsAndExamples.lean](Papers/arxiv_2610_36547/ApplicationsAndExamples.lean): characteristic-$p \ge 3$ sharpness example at $|m| = 2p + 4$ (`sharpness_multiExponents`, `exists_sharpness_zmod3`), `example:132-66-37-33` (`example_132_66_37_33`), odd-balanced exponent formula `multiExponents_coxeterB2_of_isBalanced_of_odd` (with witness `exists_odd_balanced_coxeterB2_exponents`), even-balanced duality reduction `exists_min_add_max_le_half_dual`, $p = 0$ classification reduction `classification_reduction_coxeterB2`, and recalls of `TeraoConjecture`, `IsBalancedPeakPoint`, `b2NonPeakConjecture`, and `exists_b2NonPeakHypotheses`.

## Conditional Hypotheses

Section 4's open non-peak-point conjecture (`b2NonPeakConjecture`) and Section 1's Terao conjecture (`TeraoConjecture`) are formalized strictly as `Prop` definitions (`PaperLib.Geometry.HyperplaneArrangement.AbeExponentBound` and `PaperLib.Geometry.HyperplaneArrangement.PeakPoint`) without being assumed as axioms or hypotheses of any theorem; the three open problems in Section 4 are non-theorem research questions.

## Formalization Notes

None.
