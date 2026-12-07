# Formalization of `arXiv:2603.00391v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Shulin Lyu and Yuanfei Lyu, *Hankel Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé III' Equation*, `arXiv:2603.00391v1` (`pLUEdoubletime.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hankel Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé III' Equation*
- **Author(s)**: Shulin Lyu, Yuanfei Lyu
- **Copyright**: Copyright © 2026 Shulin Lyu, Yuanfei Lyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00391 (`arXiv:2603.00391v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Monic orthogonal polynomials, three-term recurrence coefficients, Christoffel--Darboux kernels, ladder-operator compatibility conditions `(S_1)`, `(S_2)`, `(S_2')`, parameter derivatives, Hankel determinants via Heine's formula, and the equilibrium arcsine measure logarithmic potential are built on shared `Mathlib` and `PaperLib` carriers.
- **Double-scaling assumptions (Section 4.1)**: As in Proposition 4.1 and Theorems 4.2--4.3 of `arXiv:2603.00391v1`, the asymptotic limit statements (`doubleScaling_RRStarH`, `coupled_pde1_doubleScaling`, `coupled_pde2_doubleScaling`, `H_doubleScaling_eq`, `sigmaPDE_doubleScaling`) take explicit `Filter.Tendsto` convergence hypotheses for the scaled functions and their derivatives as $n \to \infty$, while the finite-$n$ exact $1/n$-expansions (`doubleScaled_pde1_expansion`, `doubleScaled_pde2_expansion`, `scaledH2_eq_expansion`, `sigmaPDE_doubleScaled_expansion`) are proved unconditionally.
- **Theorem 4.2 repair**: In Theorem 4.2, Eq. (4.11a), the printed equation carries a spurious duplicate factor $s_1$ in the squared term. The formalization proves the repaired equation (`coupled_pde1_doubleScaling`) together with an explicit smooth cubic counterexample refuting the printed form (`coupled_pde1_doubleScaling_printed_erratum`); see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| `Weight` | Secs. 1, 6 | `ValidParam`, `perturbedWeight`, `laurentMoment`, `contDiffOn_laurentMoment`, `hasWeightParamDeriv_perturbedWeight` |
| `AppendixIntegrals` | Appendix, Sec. 4.2 | All 6 Appendix integrals on `[a, b]` (`integral_one_div_sqrt`--`integral_inv_cube_div_sqrt`), `(5.18)` (`integral_log_abs_sub_div_sqrt`), Fubini energy identity |
| `OrthogonalSystem` | Sec. 1 | `monicPoly`, `normSq`, `hankelDet`, `hankelDet_eq_heine_integral`, `hasLadderIBP_perturbedWeight`, `paperA_eq_chenIsmailA`, `paperB_eq_chenIsmailB`, `paper_compatibility_s1`/`s2`/`s2prime`, `auxR`, `auxr` |
| `EquilibriumDensity` | Sec. 4.2 | `strictConvexOn_coulombPotential`, Prop. 4.4 (`equilibriumDensity_eq_closedForm`, `integral_equilibriumDensity_eq`, `lagrangeMultiplier_eq`, `endpointEq1_iff`, `endpointEq2_iff`), Lemma 4.5 (`geomMean_degree_nine_eq`, `geomMean_doubleScaling_degree_five_eq`), $t_2 \to 0^+$ and Marchenko--Pastur remarks (`tendsto_marchenkoPastur`), `equilibrium_endpoints_witness` |
| `GeneralM` | Sec. 6 | Lemma 6.1 (`paperA_laurent_generalM`, `paperB_laurent_generalM`), Sec. 6.1 `(S_1)`/`(S_2')` relations (`recAlpha_eq_generalM`, `s1_step_generalM`, `recBeta_eq_sum_generalM`, `s2prime_high_generalM`, `s2prime_top_generalM`), Sec. 6.2 Toda equations & `logHankelDeriv` |
| `TwoTimeDifference` | Sec. 2 | Lemma 2.1 (`A2_eq`, `B2_eq`), Lemma 2.2 (`alpha2_eq`, `beta2_eq`), Prop. 2.3 (`diffEq_r2`, `diffEq_r2Star`, `diffEq_R2Star`, `diffEq_R2`, `R2_zero_eq`, `R2Star_zero_eq`), Remark 1 (`alpha2_tendsto_zero`--`diffEq_R2_tendsto_zero`), Lemma 2.4 (`p2_eq_neg_sum`, `p2_eq_r_sub_beta2`) |
| `TwoTimePainleve` | Secs. 3.1--3.2 | Lemma 3.1, Prop. 3.2 (`toda_alpha2`, `toda_log_beta2`, `toda_secondOrder_log_beta2`), Lemma 3.3 (`riccati_S2_1`--`riccati_r2_2`), Theorem 3.4 (`coupled_pde1_twoTime`, `coupled_pde2_twoTime`), Remark 2 (`painleve_III_prime_reduction`, `painleve_III_prime_neg_reduction`) |
| `TwoTimeSigmaForm` | Sec. 3.3 | Lemma 3.5, Remark 3 (`beta2_eq_todaOp2_log_D2`, `todaOp2_log_beta2_from_D2`), `Delta2`, `R2_sol`, `R2Star_sol`, Theorem 3.6 (`H2_eq_R2_R2Star`, `sigmaPDE_twoTime_H2`), Remark 4 (`sigmaPDE_t2_indep_ode`, `jimbo_miwa_okamoto_sigma_eq`) |
| `DoubleScaling` | Sec. 4.1 (Prop. 4.1) | `dsT1`, `dsT2`, `scaledR2`, `scaledR2Star`, `scaledH2`, chain-rule identities (`pderiv1_dsScale`--`pderiv22_dsMulScale`), Prop. 4.1 (`doubleScaling_RRStarH`) |
| `DoubleScalingCoupled` | Sec. 4.1 (Thm. 4.2, Rmk. 5--6) | `doubleScaled_pde1_expansion`, `doubleScaled_pde2_expansion`, `coupled_pde1_doubleScaling`, `coupled_pde2_doubleScaling`, `printed_pde1_sub_repaired_eq`, `coupled_pde1_doubleScaling_printed_discrepancy`, `coupled_pde1_r_doubleScaling`, `coupled_pde2_r_doubleScaling`, `doubleScaling_painleve_III_reduction` |
| `DoubleScalingSigma` | Sec. 4.1 (Thm. 4.3, Rmk. 7--8) | `scaledH2_eq_expansion`, `H_doubleScaling_eq`, `sigmaPDE_doubleScaled_expansion`, `sigmaPDE_doubleScaling`, `H_and_RRStar_to_sigmaPDE_doubleScaling`, `sigmaPDE_doubleScaling_s2_zero`, `sigmaPDE_doubleScaling_s2_tendsto_zero`, `H_doubleScaling_s2_zero`, `ohyama_painleve_III_shift_eq`, `coupled_pde1_doubleScaling_printed_erratum` |
| `ThreeTime` | Sec. 5--5.1 | Lemma 5.1 (`A3_eq`, `B3_eq`), Lemma 5.2 (`alpha3_eq`, `beta3_eq`), Prop. 5.3 (`diffEq3_r3`--`diffEq3_R3`), $t_3 \to 0^+$ remark (`alpha3_tendsto_zero`--`diffEq3_R3Star_tendsto_zero`), Lemma 5.4 (`p3_eq_neg_sum`, `p3_eq_r_sub_beta3`) |
| `ThreeTimePainleve` | Secs. 5.2--5.3 | Lemma 5.5, Prop. 5.6 (`toda3_alpha3`--`toda3_secondOrder_log_beta3`), Lemma 5.7 (`riccati3_R_1`--`riccati3_r_3`), `H3` relations, `Delta3`, `R3_sol`, `R3Star_sol`, `R3Hat_sol` |

## Formalization Notes

Reference source: Shulin Lyu and Yuanfei Lyu, *Hankel Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé III' Equation*, `arXiv:2603.00391v1` (`pLUEdoubletime.tex`).

### 1. Theorem 4.2, Eq. (4.11a) (`pLUEdoubletime.tex`, lines 751–754)

#### Statement discrepancy

In Theorem 4.2, the first coupled second-order PDE, Eq. (4.11a), is printed with an extra factor of $s_1$ inside the squared first-order gradient term:

$$s_1^2 \partial_{s_1 s_1} U + 2 s_1 s_2 \partial_{s_1 s_2} U + 2 s_1 s_2 \left( \frac{s_1 R^{\star}}{2 s_2 R} \cdot s_1 \partial_{s_1} U - \partial_{s_2} U \right)^2 + s_1 \partial_{s_1} U \left( 1 - \frac{s_1 \partial_{s_1} U}{R} \right) - 2 R U - \frac{s_1^3}{8 s_2} \frac{(R^{\star})^2}{R^2} - \frac{\alpha}{2} s_1 + \frac{s_1^2}{4 R} = 0.$$

Because $t_1 = s_1 / (2n)$, $t_2 = s_2 / (4n^2)$, $R_n = x_n / n$, $R_n^{\star} = y_n / n$, $T_n = R_n^{\star} / R_n = y_n / x_n$, $\partial_{t_1} S_n = (2 / n)\,\partial_{s_1} U_n$, and $\partial_{t_2} S_n = 4\,\partial_{s_2} U_n$, the factor $\frac{T_n}{2 t_2} \cdot t_1 \partial_{t_1} S_n - \partial_{t_2} S_n$ inside Eq. (3.12a) satisfies

$$\frac{T_n}{2 t_2} \cdot t_1 \partial_{t_1} S_n - \partial_{t_2} S_n = 4 \left( \frac{s_1 y_n}{2 s_2 x_n} \partial_{s_1} U_n - \partial_{s_2} U_n \right),$$

so the coefficient of $\partial_{s_1} U$ in the $n \to \infty$ limit is $\frac{s_1 R^{\star}}{2 s_2 R}$ (matching Eq. (4.17) and Eq. (4.11b)), without the additional factor $s_1$.

#### Repaired statement

Removing the spurious factor of $s_1$ yields the repaired equation proved in `Papers.arxiv_2603_00391.coupled_pde1_doubleScaling` (using `doubleScaledPDE1` in [`DoubleScalingCoupled.lean`](Papers/arxiv_2603_00391/DoubleScalingCoupled.lean)):

$$s_1^2 \partial_{s_1 s_1} U + 2 s_1 s_2 \partial_{s_1 s_2} U + 2 s_1 s_2 \left( \frac{s_1 R^{\star}}{2 s_2 R} \partial_{s_1} U - \partial_{s_2} U \right)^2 + s_1 \partial_{s_1} U \left( 1 - \frac{s_1 \partial_{s_1} U}{R} \right) - 2 R U - \frac{s_1^3}{8 s_2} \frac{(R^{\star})^2}{R^2} - \frac{\alpha}{2} s_1 + \frac{s_1^2}{4 R} = 0.$$

#### Compiling counterexample

At $(\alpha, s_1, s_2) = (1, 2, 1)$, [`DoubleScalingSigma.lean`](Papers/arxiv_2603_00391/DoubleScalingSigma.lean) constructs an explicit smooth cubic potential `erratumWitnessH` and associated fields `erratumWitnessR` ($= -u\,\partial_u H$) and `erratumWitnessRStar` ($= -2v\,\partial_v H$) satisfying all standing domain bounds ($\alpha > -1$, $s_1 > 0$, $s_2 > 0$, $R = 1 > 0$, $R^{\star} = 1 > 0$, $\partial_{s_1} H = -1/2 < 0$) and solving Eq. (4.18), Eq. (4.17), the repaired Eq. (4.11a), and Eq. (4.11b), while the printed Eq. (4.11a) (`doubleScaledPDE1Printed`) evaluates to $4 \neq 0$ (`coupled_pde1_doubleScaling_printed_erratum`). See also `printed_pde1_sub_repaired_eq` and `coupled_pde1_doubleScaling_printed_discrepancy` in [`DoubleScalingCoupled.lean`](Papers/arxiv_2603_00391/DoubleScalingCoupled.lean).
