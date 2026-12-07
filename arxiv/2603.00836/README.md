# Formalization of `arXiv:2603.00836v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cetin Hakimoglu-Brown, *On a conjecture due to Kanade related to Nahm sums* (`arXiv:2603.00836v3` / `arXiv:2603.00836`, submitted 2026-09-01, updated 2026-09-03; source `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a conjecture due to Kanade related to Nahm sums*
- **Author(s)**: Cetin Hakimoglu-Brown
- **Copyright**: Copyright © 2026 Cetin Hakimoglu-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00836 (`arXiv:2603.00836` / `arXiv:2603.00836v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Proved Results & Coverage

- **Section 1 (Rogers dilogarithm foundations, Eqs. (1)–(4); Conjecture 1, Eqs. (5)–(6))**:
  - `Papers.arxiv_2603_00836.rogersDilog` defined directly on `Complex.polylog` (`PaperLib.Analysis.SpecialFunctions.ComplexPolylog`), with proofs of series expansion on $(0, 1)$, Basel evaluation $\mathrm{L}(1) = \pi^2 / 6$, open-interval differentiability, continuity on $[0, 1]$, Euler's reflection identity (Eq. (2)), Rogers' five-term functional equation (Eq. (3)), and the duplication formula (Eq. (4)).
  - Uniqueness of $Q_2 \in (0, 1)$ (`existsUnique_kanadeQ₂`) and formulation of Kanade's conjecture (Conjecture 1, Eqs. (5)–(6); `kanadeQ₁`, `kanadeQ₂`).
- **Section 2 (Proof of Kanade's conjecture, Lemma 2, Lemma 3, Theorem 4, Eqs. (7)–(25))**:
  - Exact algebraic and trigonometric setup (`kanadeX`, `kanadeY`, `kanadeZ`, `kanadeA`, `kanadeB`, `kanadeC`, `kanadeH`, `kanadeJ`, `kanadeBeta`), cubic relations $x^3 + 3x^2 - 1 = 0$ and $j^3 - 3j^2 + 1 = 0$, uniqueness of $j \in (0, 1)$ (`kanadeJ_unique_Ioo`), and strict $(0, 1)$ membership (`kanadeParams_mem_Ioo`).
  - All seven identities of Kirillov's array (`kanade_rel_k12`–`kanade_rel_k18`, bundled as `kirillov_five_term_array`), elimination of $a, a^2, c, c^2, h$ (`kanade_reduced_eq1`, `kanade_reduced_eq2`), an unconditional proof of Loxton's $\pi / 9$ identity (`loxton_pi_div_nine`), and Kanade's conjecture (`kanade_conjecture`, `kanade_conjecture_pow`, `kanade_conjecture_of_cube`) together with $3\,\mathrm{L}(j) - \mathrm{L}(\beta) = 5\pi^2 / 18$ (`kanadeJ_kanadeBeta_relation`).
- **Section 3 (Rank-$2$ exponent-matrix reduction, Lemma 5, Lemma 6, Subsection 3.1)**:
  - General rank-$2$ exponent matrices $B = \frac{1}{u}\bigl(\begin{smallmatrix} a & M \\ m & d \end{smallmatrix}\bigr)$, diagonal symmetrizers $D = \mathrm{diag}(M, m)$, and symmetry of $BD$ (`rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm`).
  - Wedge cancellation (Lemma 5) in $\bigwedge^2(F^\times \otimes_{\mathbb{Z}} \mathbb{Q})$ both for arbitrary fields $F$ (`wedge_cancellation_field`) and for real rational exponent solutions (`wedge_cancellation_real`), with non-vacuity witnesses (`wedge_cancellation_field_nonvacuous`, `wedge_cancellation_real_nonvacuous`).
  - One-variable reduction (Lemma 6) when $M = 1$ (`one_variable_reduction`) and its converse (`isRankTwoExponentSolution_of_one_variable_reduction`), plus non-vacuity (`one_variable_reduction_nonvacuous`).
  - Subsection 3.1 realization of Kanade's cubic via $(B_K, D_K)$: positive definiteness of $B_K D_K = \bigl(\begin{smallmatrix} 2 & 3 \\ 3 & 6 \end{smallmatrix}\bigr)$ (`kanadeSymmetricProduct_posDef`), solution $(j, Q_2^3)$ (`kanade_exponent_solution`), reduction `kanade_exponent_poly`, and wedge cancellation `kanade_wedge_cancellation`.
- **Section 4 & Appendix A (Weight-$19$ identity Theorem 7, Corollary 8, and explicit five-term certificate in Appendix A)**:
  - Interval enclosures $0.1736 < \sin(\pi / 18) < 0.17365$ and $0.6527 < j < 0.6528$ (`kanadeJ_bounds`), $(0.051, 0.968)$ bounds on all $13$ left-hand inputs of $F_1,\dots,F_{11}$ (`m19_fiveTerm_inputs_bounds`), and $(0, 1)$ membership for all $24$ Appendix A arguments (`m19_all_args_mem_Ioo`).
  - All eleven five-term and duplication rows $F_1,\dots,F_{11}$ (`m19_F1`–`m19_F11`, `m19_five_term_array`), the nine remainder formulas $\Delta_1,\dots,\Delta_9$ (`m19_delta_identities`), the nine complementary Euler reflections $R_1,\dots,R_9$ (`m19_R1`–`m19_R9`, `m19_complementary_pair_table`), and the exact linear cancellation $\Sigma_F + \Sigma_R = 0$ proving Theorem 7 (`weight19_identity`, `weight19_identity_of_root`): $19\,\mathrm{L}(j) + \mathrm{L}(\alpha) = 2\pi^2$.
  - Reflected weight-$19$ realization via $B_1 = \frac{1}{5}\bigl(\begin{smallmatrix} 2 & 1 \\ 19 & 2 \end{smallmatrix}\bigr)$ (Eqs. (38)–(39), `weight19_B1_solution`) and degree-$7$ factorization Eq. (40) (`weight19_clean_factorization`).
  - Corollary 8 (Eq. (41), `weight19_second_identity`: $19\,\mathrm{L}(\beta) + 3\,\mathrm{L}(\alpha) = 13\pi^2 / 18$), reflected realization via $B_2 = \bigl(\begin{smallmatrix} 8 & 3 \\ 19 & 8 \end{smallmatrix}\bigr)$ (Eqs. (42)–(44), `weight19_B2_solution`), and irreducible minimal polynomials over $\mathbb{Q}$ for $\alpha$, $\beta$, and $1 - \beta = Q_2^3$ (`kanadeAlpha_minpoly`, `kanadeBeta_minpoly`, `one_sub_kanadeBeta_minpoly`).
- **Section 5 (Numerical modularity check realizations)**:
  - Realization $(B_1, D_1)$: $B_1 D_1 = \frac{1}{5}\bigl(\begin{smallmatrix} 2 & 19 \\ 19 & 38 \end{smallmatrix}\bigr)$ has $\det = -57 / 5 < 0$, is symmetric and indefinite with opposite-sign eigenvalues (`weight19_B1_mul_D1_indefinite`, `not_weight19_B1_mul_D1_posDef`), yet has strictly positive entries, nonnegative quadratic form on $\mathbb{R}_{\ge 0}^2$ (`weight19_B1_mul_D1_quad_nonneg_on_cone`), summable Nahm series on $(0, 1)$ (`weight19_B1_nahmSeries_summable`), Neumann–Zagier reflection `(j, α)` (`weight19_B1_nz_reflected`), and effective central charge `12` (`weight19_B1_centralCharge`).
  - Realization $(B_2, D_2)$: $B_2 D_2 = \bigl(\begin{smallmatrix} 24 & 57 \\ 57 & 152 \end{smallmatrix}\bigr)$ has $\det = 399 > 0$ and is symmetric positive definite (`weight19_B2_mul_D2_posDef`), its associated Nahm series converges for all $q \in (0, 1)$ (`weight19_B2_nahmSeries_summable`), $(\beta, \alpha)$ solves Mizuno's Neumann–Zagier system (`weight19_B2_nz_solution`), and its effective central charge is $13 / 3$ (`weight19_B2_centralCharge`).
  - *Scope note on empirical search prose*: Section 5's finite-difference residual search reports (`The searches`) and the accompanying Python verification scripts (`anc/`) are numerical computations outside the formal theorem scope.

## Module Map

| Source section | Lean module | Key declarations |
| :--- | :--- | :--- |
| Upstream polylog & Nahm carriers | `PaperLib.Analysis.SpecialFunctions.ComplexPolylog`, `PaperLib.NumberTheory.QSeries.NahmSeries` | `Complex.polylog`, `Complex.hasDerivAt_polylog`, `QSeries.nahmTerm`, `QSeries.summable_nahmTerm`, `QSeries.rankTwoQuadMatrix` |
| Spine definitions | `Papers/arxiv_2603_00836/Defs.lean` | `rogersDilog`, `kanadeQ₁`, `kanadeQ₂`, `kanadeX`–`kanadeH`, `kanadeJ`, `kanadeBeta`, `kanadeAlpha`, `m19Eta`, `m19Lambda`, `rankTwoExponentMatrix`, `symmetrizerDiag`, `IsRankTwoExponentSolution`, `IsNeumannZagierSolution`, `effectiveCentralCharge`, `kanadeExponentMatrixB`, `weight19MatrixB₁`, `weight19MatrixB₂` |
| Section 1 (Eqs. (1)–(4)) | `Papers/arxiv_2603_00836/RogersDilog.lean` | `rogersDilog_zero`, `rogersDilog_eq_tsum`, `rogersDilog_one`, `hasDerivAt_rogersDilog`, `continuousOn_rogersDilog_Icc`, `rogersDilog_add_rogersDilog_one_sub`, `rogersDilog_five_term`, `rogersDilog_sq` |
| Section 1 (Conjecture 1) & Section 2 (Lemmas 2–3, Theorem 4) | `Papers/arxiv_2603_00836/KanadeConjecture.lean` | `kanadeX_cubic`, `kanadeJ_unique_Ioo`, `existsUnique_kanadeQ₂`, `kanade_rel_k12`–`kanade_rel_k18`, `kirillov_five_term_array`, `kanade_reduced_eq1`, `kanade_reduced_eq2`, `loxton_pi_div_nine`, `kanade_conjecture`, `kanade_conjecture_of_cube`, `kanadeJ_kanadeBeta_relation` |
| Section 3 (Lemmas 5–6) | `Papers/arxiv_2603_00836/ExponentMatrix.lean` | `rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm`, `unitTensorQ`, `wedgeQ`, `wedge_cancellation_field`, `wedge_cancellation_real`, `wedge_cancellation_real_nonvacuous`, `one_variable_reduction`, `isRankTwoExponentSolution_of_one_variable_reduction` |
| Appendix A (Lemmas 9–10) | `Papers/arxiv_2603_00836/WeightNineteenAppendix.lean` | `sin_pi_div_eighteen_bounds`, `kanadeJ_bounds`, `m19_fiveTerm_inputs_bounds`, `m19_all_args_mem_Ioo`, `m19_F1`–`m19_F11`, `m19_five_term_array`, `m19_delta_identities`, `m19_R1`–`m19_R9`, `m19_complementary_pair_table`, `m19_sigmaF`, `m19_sigmaR`, `m19_appendix_identity` |
| Subsection 3.1 & Section 4 (Theorem 7, Corollary 8) | `Papers/arxiv_2603_00836/WeightNineteen.lean` | `kanadeSymmetricProduct_posDef`, `kanade_exponent_solution`, `kanadeAlpha_minpoly`, `kanadeBeta_minpoly`, `weight19_identity`, `weight19_identity_of_root`, `weight19_reflected`, `weight19_B1_solution`, `weight19_clean_factorization`, `weight19_second_identity`, `weight19_B2_solution`, `one_sub_kanadeBeta_minpoly` |
| Section 5 | `Papers/arxiv_2603_00836/ModularityCheck.lean` | `isNeumannZagierSolution_iff_exponentSolution`, `weight19_B1_mul_D1_indefinite`, `not_weight19_B1_mul_D1_posDef`, `weight19_B1_mul_D1_quad_nonneg_on_cone`, `weight19_B1_nahmSeries_summable`, `weight19_B1_centralCharge`, `weight19_B2_mul_D2_posDef`, `weight19_B2_nahmSeries_summable`, `weight19_B2_nz_solution`, `weight19_B2_centralCharge` |
| Umbrella export | `Papers/arxiv_2603_00836.lean` | Re-exports all seven paper submodules inside `Papers.arxiv_2603_00836` |

## Formalization Notes

None.
