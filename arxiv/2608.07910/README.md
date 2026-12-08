# Positive Lower Density for Hofstadter's $ab-1$ Problem (`arXiv:2608.07910`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky, *Positive Lower Density for Hofstadter's $ab-1$ Problem* (`arXiv:2608.07910v1`), proving that Hofstadter's $ab - 1$ set $A$ has positive lower asymptotic density (Theorem 1, Erdős Problem #424 / OEIS A005244).

## Formalization Notes

Source: Samuel Korsky, *Positive Lower Density for Hofstadter's $ab-1$ Problem*, `arXiv:2608.07910v1` (manuscript dated July 20, 2026 in `Hofstadter.tex`; `SOURCE_LICENSE.txt` publication date `2026-08-08`; `updated_date` `2026-08-11`).

None.

## Source & Attribution

- **Title**: *Positive Lower Density for Hofstadter's $ab-1$ Problem*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07910v1 (`arXiv:2608.07910v1`, manuscript dated July 20, 2026 in `Hofstadter.tex`; `SOURCE_LICENSE.txt` publication date `2026-08-08`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`Hofstadter.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Coverage**: Formalizes the complete mathematical argument of `Hofstadter.tex` inside `namespace Papers.arxiv_2608_07910`:
  - Section 1 (Introduction): inductive and least-set characterizations of $A$ in `ℕ` and `ℤ`, seed and multiplier memberships $2, 3, 5, 9, 14, 17 \in A$, non-freeness witness $T_9 \circ T_2 = T_3 \circ T_2 \circ T_3$, and the main theorem (Theorem 1) in natural-number, real-variable, and `natInitialDensity` forms.
  - Section 2 (A Finite Interval Coding): the $20$ rational endpoints $(e_1, \dots, e_{20})$, $19$ coding intervals $K_1, \dots, K_{19}$, all $23$ interval covering identities, four multiplier assignments $\alpha_0, \dots, \alpha_3$, transition matrices $P_\alpha$, irreducibility/unichain structure via $K_{19}$, path telescoping (Equation (1)), prime-exponent imbalance $H(\nu)$, common return slope base $q = 2^{31} 3^{26} 5^{11} 7$, exact rational stationary distributions $\pi_\alpha P_\alpha = \pi_\alpha$, drift vectors $d_\alpha$, and $0 \in \mathrm{int}(\mathrm{conv}\{d_{\alpha_0}, d_{\alpha_1}, d_{\alpha_2}, d_{\alpha_3}\})$.
  - Section 3 (Recurrence): finite-unichain vector Poisson equation $g_\alpha - P_\alpha g_\alpha = \xi_\alpha - d_\alpha$, uniform $N$-step averaging bound (Equation (2)), deterministic feedback policy $\alpha(h)$, smooth Euclidean norm Foster–Lyapunov drift estimate, induced first-return chain on the finite ball $\mathcal{C}$, and positive recurrence of a base state $s = (i_*, h_*)$ (Lemma 2).
  - Section 4 (Return Paths and Renewal): first-return path family $\mathcal{R}$, branching disjointness and injectivity of finite concatenations (Lemma 3), reciprocal-slope return probabilities $\mathbb{P}(\gamma) = Q_\gamma^{-1} = q^{-m}$, length bounds $L \le 69 m \le 2 L$, finiteness of $b_m$, excursion measure normalization $\sum_{m \ge 1} b_m q^{-m} = 1$ (Equation (3)), finite mean exponent $\mu = \sum_{m \ge 1} m b_m q^{-m} < \infty$ (Equation (4)), arithmetic renewal limit $c_{rd} / q^{rd} \to d/\mu > 0$, intercept bounds $0 < C < Q$, evaluation localization $16 Q < G(17) < 17 Q$, and positive lower density of $A$.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `Hofstadter.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2608_07910` | Re-exports all modules below |
| Section 1 (setup, multipliers, seed $17$, non-freeness) & Section 4 ($G(x) = Q x - C$, $16 Q < G(17) < 17 Q$) | Lines 43–103, 108–112, 354–362 | `Papers.arxiv_2608_07910.AffineMaps` | `hofstadterSet`, `isLeast_hofstadterSet`, `isAllowedMultiplier`, `affineStep`, `invStep`, `nonfree_affineStep_nine_two`, `affineComp`, `natAffineComp`, `affineIntercept`, `natAffineComp_seventeen_bounds`, `natAffineComp_seventeen_mem_hofstadterSet` |
| Section 2 (endpoints, intervals $K_1, \dots, K_{19}$, 23 table rows, assignments $\alpha_0, \dots, \alpha_3$) | Lines 113–158 | `Papers.arxiv_2608_07910.IntervalCoding` | `endpoint`, `stateInterval`, `multiplier`, `imageLo`, `imageHi`, `affineStep_image_stateInterval`, `biUnion_invStep_stateInterval`, `codingTable`, `affineStep_image_of_mem_codingTable` |
| Section 2 ($P_\alpha$, irreducibility, telescoping path-weight identity (Equation (1))) & Section 4 (pullback containment & branching) | Lines 154–166, 291–305 | `Papers.arxiv_2608_07910.TransitionMatrix` | `IsAllowedStep`, `transMatrixRat`, `transMatrix`, `isStochasticMatrix_transMatrix`, `isIrreducible_transMatrix`, `isUnichain_transMatrix`, `prod_transMatrix_of_isAllowedStep`, `pullback_stateInterval_subset`, `disjoint_preimage_affineComp_of_branch` |
| Section 2 ($\pi_\alpha$, $d_\alpha$, origin in interior of convex hull) & Section 3 ($\delta$, feedback $\alpha(h)$) | Lines 186–199, 219–227 | `Papers.arxiv_2608_07910.DriftVectors` | `stationaryRat`, `driftRat`, `driftVec`, `driftDelta`, `ball_subset_convexHull_driftVec`, `zero_mem_interior_convexHull_driftVec`, `chooseAssignment`, `inner_unit_chooseAssignment_le_neg_driftDelta` |
| Section 3 (Poisson equation, uniform averaging bound (Equation (2)), Foster norm drift, choice of $N, R$) | Lines 208–251 | `Papers.arxiv_2608_07910.PoissonFoster` | `exists_poisson_solution_of_isUnichain`, `exists_uniform_averaging_bound`, `norm_add_sub_norm_le_inner_add_sq_div`, `expected_norm_drift_chooseAssignment_le`, `exists_blockSteps_and_radius` |
| Section 2 ($H(\nu)$, $q$, $\pi_\alpha P_\alpha = \pi_\alpha$, $d_\alpha$ verification) & Section 3 ($C_0$, $M_0$) | Lines 168–194, 212–217, 235, 320–323 | `Papers.arxiv_2608_07910.Imbalance` | `qSlope`, `expVec`, `imbalanceLinear`, `imbalanceLinear_eq_zero_iff`, `length_le_sixty_nine_mul_and_le_two_mul_length`, `stationaryRat_vecMul_transMatrixRat`, `sum_stationaryRat_mul_stepImbalance`, `exists_transMatrix_averaging_bound` |
| Section 3 (Lemma 2, block Markov chain, finite ball $\mathcal{C}$, induced first-return chain) | Lines 228–281 | `Papers.arxiv_2608_07910.Recurrence` | `BlockState`, `blockSteps`, `driftRadius`, `blockKernel`, `blockBall`, `blockKernel_foster_drift`, `firstReturnBallKernel`, `baseState`, `isPositiveRecurrent_baseState`, `exists_isPositiveRecurrent_blockKernel` |
| Section 4 (first-return paths $\mathcal{R}$, $\mathbb{P}(\gamma) = q^{-m}$, $L \le 69 m \le 2 L$) | Lines 285–294, 310–324 | `Papers.arxiv_2608_07910.ReturnPaths` | `BlockChoiceSeq`, `IsReturnPath`, `ReturnPath`, `ReturnPath.mults`, `ReturnPath.exp`, `ReturnPath.prob`, `ReturnPath.prob_eq_inv_qSlope_pow`, `ReturnPath.steps_le_sixty_nine_mul_exp` |
| Section 4 (Lemma 3, finiteness of $b_m$) | Lines 296–308, 323 | `Papers.arxiv_2608_07910.ConcatInjectivity` | `concatMults`, `pullback_concatMults_subset_and_nonempty`, `affineComp_concatMults_injective`, `returnPathSet`, `returnPathSet_finite`, `returnPathCount` |
| Section 4 (return-law normalization (Equation (3)), finite mean exponent (Equation (4))) | Lines 316–333 | `Papers.arxiv_2608_07910.ReturnMeasure` | `ReturnPath.blockExcursion`, `tsum_returnPath_prob_eq_one`, `tsum_returnPathCount_div_qSlope_pow_eq_one`, `summable_mul_returnPathCount_div_qSlope_pow`, `meanReturnExp` |
| Section 1 & Section 4 (Theorem 1, arithmetic renewal limit, positive lower density) | Lines 47–53, 335–372 | `Papers.arxiv_2608_07910.MainTheorem` | `returnExpDist`, `concatSet`, `concatCount`, `concatCount_div_qSlope_pow_eq_sum_discreteRenewalConv`, `tendsto_concatCount_mul_period_div_qSlope_pow`, `positive_lower_density_hofstadterSet`, `positive_lower_density_hofstadterSet_real`, `positive_lower_density_natInitialDensity` |

## Related formalizations

- **Companion Lean formalization (Samuel Korsky)** ([https://github.com/plby/lean-proofs](https://github.com/plby/lean-proofs)) — Original Lean formalization referenced in arXiv:2608.07910; this Lean 4 package is an independent AI-generated formalization from the paper.
