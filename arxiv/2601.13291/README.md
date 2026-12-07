# Second order periodic boundary value problems with reflection and piecewise constant arguments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Cabada and Paula Cambeses-Franco, *Second order periodic boundary value problems with reflection and piecewise constant arguments* (`arXiv:2601.13291v1`).

## Source & Attribution

- **Title**: *Second order periodic boundary value problems with reflection and piecewise constant arguments*
- **Author(s)**: Alberto Cabada, Paula Cambeses-Franco
- **Copyright**: Copyright © 2026 Alberto Cabada, Paula Cambeses-Franco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13291 (`arXiv:2601.13291v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit open conjectures formalized as named `Prop` definitions (not kernel axioms):**
  - `Papers.arxiv_2601_13291.ConjectureNegRegionLargeT` (`SignRegionSmallT.lean`, §5, `L916`) — conjectured negative constant-sign region of $H_{m,M}$ for $T > 1$.
  - `Papers.arxiv_2601_13291.ConjectureEigenPiecewiseMinAtT` (`TableEigenvalues.lean`, §6, `L1094–1107`) — conjectured attainment at $s_0 = T$ of the smallest shifted Dirichlet eigenvalue for $m = 0$.
  - `Papers.arxiv_2601_13291.ConjecturePosRegionDirichletEigen` (`EigenvalueSignShift.lean`, §6, Conjecture 6.11, `L1305–1313`) — conjectured extension of Corollary 6.9 to all $T > 0$ (incorporating the necessary $m < (\pi / (2T))^2$ guard).

## Overview & Module Structure

All paper declarations live inside `namespace Papers.arxiv_2601_13291` and are re-exported by `Papers/arxiv_2601_13291.lean`. Two reusable operator-theoretic modules were also contributed to `PaperLib/Analysis/Normed/KreinRutman/` (`SemiNonSupporting.lean` and `Sawashima.lean`) proving Sawashima's characterization of semi-non-supporting compact operators and Marek's strict spectral-radius comparison theorem under standard Lean axioms.

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/Normed/KreinRutman/SemiNonSupporting.lean`: non-support points (`IsNonSupportPoint`), strictly positive dual functionals (`IsStrictlyPositiveFunctional`), semi-non-supporting operators (`IsSemiNonSupportingOp`), Neumann series resolvent positivity, and Marek's strict spectral-radius monotonicity theorem (`ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact`).
- `PaperLib/Analysis/Normed/KreinRutman/Sawashima.lean`: Sawashima's characterization of compact semi-non-supporting operators via simple resolvent poles, 1-dimensional primal/dual eigenspaces, non-support eigenvectors, and strictly positive eigenfunctionals (`ContinuousLinearMap.isSemiNonSupportingOp_iff_of_isCompactOperator`).

### Paper Modules (`Papers/arxiv_2601_13291/`)

| Module | Contents |
| --- | --- |
| `Defs.lean` | Core definitions: symmetric interval $I = [-T, T]$, involutions, piecewise-constant argument $[t]$, spaces $\Lambda$, $W^{2,1}(I)$, $\Omega^2$, linear/nonlinear BVPs, Green's functions $G_m$ and $H_{m,M}$, shifted/full/piecewise Dirichlet eigenvalue predicates, Carathéodory functions, and stationary nonlocal NLS BVP. |
| `GreensGm.lean` | Preliminaries on reflection involutions, piecewise-constant argument cells, $\Lambda$/$\Omega^2$ regularity, symmetry of $G_m$, and non-resonance conditions. |
| `GreensGmKernel.lean` | Continuity, first and second $t$-derivatives, ODE satisfaction, diagonal and endpoint derivative jumps, and $t$-periodicity of $G_m$. |
| `GreensGmProps.lean` | Remaining items of Proposition 4.3 ($s$-regularity, $s$-periodicity, $s$-ODE), integral identity (4.5), Green's kernel representation/uniqueness for (4.2), and $m = 0$ non-uniqueness. |
| `GreensGmSign.lean` | Remark 4.4, critical root $\overline{c} \in (0.937, 0.938)$ of $\tan c = \coth c$, resolvent monotonicity of $G_m$, and all five parts of Theorem 4.5. |
| `GreensHmm.lean` | Coupling matrix $A$, small-$T$ explicit formulas (4.16) and (4.17), and all eight items of Proposition 4.6 for $H_{m,M}$ (both non-resonant $m$ and small-$T$ $m = 0$). |
| `GreensHmmKernel.lean` | Full `IsGreensKernelTot1` representation and uniqueness for $H_{m,M}$, plus the general resolvent identity (5.1). |
| `GreensHmmZeroBase.lean` | Zero-mean periodic base kernel, cell weights, tilted Green's kernel, cell integrals, and general-$T$ coupling matrix $A_0(T, M)$ and explicit kernel `greensHmmZeroGeneral` for $m = 0$, $T > 0$. |
| `GreensHmmZero.lean` | Continuity, `IsGreensKernelTot1`, derivative jumps, Proposition 4.6, small-$M > 0$ positivity, and endpoint matrix invertibility along a positive branch for `greensHmmZeroGeneral`. |
| `SignRegion.lean` | Necessary conditions $m + M > 0$ / $m + M < 0$, eigenvalue curve $M = -m$, and both parts of Proposition 5.3 on extremal locations of $H_{m,M}$. |
| `SignRegionSmallTTaylor.lean` | Degree-8/9 Taylor polynomials (`pCos8`, `pSin9`, `pCosh8`, `pSinh9`) and rigorous rational bracketing helpers supporting small-`T` constant-sign proofs. |
| `SignRegionSmallTAlpha.lean` | Lower negative-region boundary curve `negRegionF` and existence, transcendental root equation, scale-invariance, and decimal bounds `-2.70 < negAlpha3 < -2.69`. |
| `SignRegionSmallTBase.lean` | Non-resonance bounds, `m + M` sign-necessity lemmas, and non-resonant negative-`m` Green's kernel formulas (`greensGm_neg_corners`, `greensHmm_neg_diag_one`). |
| `SignRegionSmallT.lean` | Explicit $T \in (0, 1]$ negative constant-sign region (`m = 0`, `0 < m < (π/(2T))²`, and necessary bounds for `m < 0`), `negRegion_L859_reversed_counterexample`, and `ConjectureNegRegionLargeT`. |
| `SignRegionSmallTNegApprox.lean` | Counterexamples showing the `L863–865` negative-region candidate-point bounds at `m < 0` are not globally sufficient (`negRegion_L863_approx_counterexample`, `negRegion_L864_approx_counterexample`). |
| `SignRegionSmallTPos.lean` | Explicit $T \in (0, 1]$ positive constant-sign region (`0 ≤ m < (π/(2T))²` and necessary bounds for `m < 0`), root $\alpha_2 \in (-2.10, -2.08)$, and approximate-bound counterexamples. |
| `EigenvalueSign.lean` | Theorem 6.2 (`theorem_autovalorm`, `isNonResonantSimp_of_isGreensKernelTot1_zero`, $M = 0$ first Dirichlet eigenvalue $\lambda_1 = (\pi / (2T))^2$), small-$T$ first full Dirichlet eigenvalue `firstDirichletEigenFullSmall`, and key cosine comparison inequality for $G_m$. |
| `EigenvalueSignShift.lean` | Small-$T$ Corollary 6.9 (`coltmenor_repaired`), small-$T$ Theorem 6.1 (`teoautovalor_repaired`), unguarded counterexample `teoautovalor_unguarded_counterexample`, and `ConjecturePosRegionDirichletEigen` (Conjecture 6.11). |
| `EigenvalueSignGeneral.lean` | General-$T$ Green's kernel uniqueness, Proposition 4.6 & unit-jump packaging, upper bound $M \le (\pi / T)^2$ for positivity, and construction of nonnegative shifted eigenfunctions from diagonal zeros. |
| `EigenvalueSignGeneralUnshift.lean` | General-$T$ unshifting representation, exclusion of shifted eigenvalues on the positivity branch, and non-positivity beyond any nonnegative shifted eigenfunction. |
| `EigenvalueSignGeneralMain.lean` | General-$T$ coupling-matrix invertibility from kernel existence and along positive branches, full general-$T$ Theorem 6.1 (`teoautovalor_general`), and a `T > 1` non-vacuity witness (`teoautovalor_general_witness_gt_one`). |
| `SpectralMonotonicity.lean` | Sawashima/Marek bridges and source-clause refutations (Theorems 6.6–6.7), failure of semi-non-supportingness of $K_T$ on $C(I)$, reduction to the strictly positive interior-integer operator `dirichletIntCLM`, and strict monotonicity of $\lambda^T$ (Proposition 6.8, `firstPiecewiseEigen_strictAnti`). |
| `TableEigenvalues.lean` | Exact spectral characterizations of (6.5) for $0 < T \le 1$, $1 < T < 2$ (with counterexample to the literal $T^3$ formula and proof of the repaired $T^2$ formula), and $2 < T < 3$ (full casus irreducibilis cubic analysis of Table 1), plus `ConjectureEigenPiecewiseMinAtT`. |
| `NonlinearExistence.lean` | Krasnosel'skii's fixed-point theorem (Theorem 7.1, `kranoselskii_fixedPoint_open`), Carathéodory counterexample, Theorem 7.2 (`exists_pos_nonlinearBVPSol`), and Corollary 7.3 (`exists_neg_nonlinearBVPSol`). |
| `NonlocalNLSExample.lean` | Stationary nonlocal nonlinear Schrödinger equation (2.2) (Example 7.4): Carathéodory equivalence, positive and negative periodic solution theorems, counterexamples to literal Condition (2) and literal $M = 0$ Condition (1), repaired $M = 0$ existence (`exists_pos_nonlocalNLSSol_M0`), and explicit witnesses. |

## Results Coverage

| Paper Reference (`Second_order_piecewise_reflection-Cabada-Cambeses.tex`) | Lean Declaration (`Papers.arxiv_2601_13291.*`) |
| --- | --- |
| §3 Definition 3.1 (`L206–216`), reflection involution | `IsInvolutionOn`, `IsStrongInvolution`, `involution_neg_on_symInterval`, `strongInvolution_neg` |
| §3 Piecewise argument $[t]$, $\Lambda$, $W^{2,1}(I)$, $\Omega^2$ (`L222–253`) | `piecewiseArgInt`, `piecewiseArg`, `LambdaSpace`, `IsW21On`, `Omega2Space` |
| §4.1 Remarks 4.1–4.2 (`L383–398`, (4.5)) | `isSimpBVP1Sol_integral_greensGm`, `isSimpBVP1Sol_eq_integral_greensGm`, `isSimpBVP1Sol_unique`, `simpBVP1_zero_nonunique`, `integral_greensGm_eq_inv` |
| §4.1 Proposition 4.3 (`L404–420`, items 1–11) | `greensGm_continuousOn`, `greensGm_deriv_t_continuousOn_off_diag`, `greensGm_secondDeriv_t_continuousOn_off_diag`, `greensGm_deriv_t_jump`, `greensGm_secondDeriv_t_add_mul_neg`, `greensGm_periodic_t`, `greensGm_deriv_t_periodic`, `greensGm_neg_neg`, `greensGm_symm`, `greensGm_periodic_s`, `greensGm_deriv_s_periodic`, `greensGm_secondDeriv_s_add_mul_neg` |
| §4.1 Remark 4.4 (`L426–432`) | `mul_greensGm_nonneg_of_constantSign` |
| §4.1 Theorem 4.5 (`L436–462`, items 1–5) | `greensGm_pos_of_pos_lt_pi_div_two_sq`, `greensGm_nonneg_of_eq_pi_div_two_sq`, `greensGm_eq_zero_iff_of_pi_div_two_sq`, `tanCothRoot_spec`, `greensGm_neg_of_neg_gt`, `greensGm_nonpos_of_eq_neg_c`, `greensGm_boundary_neg_c_zero`, `greensGm_sign_change_outside` |
| §4.2 Explicit $H_{m,M}$ (`L591–633`, (4.16), (4.17)) | `greensMatrix`, `greensHmmExplicit`, `greensHmm`, `greensHmmExplicit_eq_htpequeno_of_le_one`, `greensHmm_eq_casosencillo_of_le_one`, `isGreensKernelTot1_greensHmm_of_nonResonant`, `isGreensKernelTot1_greensHmm_of_zero_small`, `isGreensKernelTot1_greensHmmZeroGeneral` |
| §4.2 Proposition 4.6 (`L648–679`, items 1–8) | `SatisfiesPropCarah`, `satisfiesPropCarah_greensHmm_of_nonResonant`, `satisfiesPropCarah_greensHmmZeroGeneral`, and individual item lemmas in `GreensHmm.lean` |
| §5 Proposition 5.1 (`L689–691`) & Remark 5.2 (`L697–699`) | `add_pos_of_isGreensKernelTot1_pos`, `add_neg_of_isGreensKernelTot1_neg`, `isLinearBVP1Sol_const_one_neg` |
| §5 Proposition 5.3 (`L707–714`, items 1–2) | `propPosicion_part1`, `propPosicion_part2_pos`, `propPosicion_part2_neg` |
| §5 Resolvent identity (5.1) (`L726–729`) | `greensKernelTot1_resolvent_eq`, `greensHmm_resolvent_eq` |
| §5 Explicit $T \le 1$ sign regions & conjecture (`L796–917`) | `greensHmm_pos_iff_of_nonneg_lt`, `greensHmm_pos_bounds_of_neg_m`, `posAlpha2_bounds`/`_eq`, `greensHmm_neg_iff_of_zero_m`, `greensHmm_neg_iff_of_pos_lt`, `greensHmm_neg_bounds_of_neg_m`, `negAlpha3_bounds`/`_eq`, `ConjectureNegRegionLargeT` |
| §6 Theorem 6.1 (`L925–959`) | `teoautovalor_general` (all $T > 0$), `teoautovalor_repaired` ($0 < T \le 1$), `teoautovalor_unguarded_counterexample`, `teoautovalor_general_witness_gt_one` |
| §6 Theorem 6.2 (`L1031–1037`) | `theorem_autovalorm`, `theorem_autovalorm_greensGm`, `theorem_autovalorm_witness`, `isNonResonantSimp_of_isGreensKernelTot1_zero`, `not_isGreensKernelTot1_zero_of_resonant` |
| §6 Conjecture (`L1094–1107`) & Table 1 (`L1122–1156`) | `ConjectureEigenPiecewiseMinAtT`, `isDirichletEigenPiecewise_of_le_one`, `isDirichletEigenPiecewise_of_one_lt_two`, `table1M12Repaired_pos_and_lt`, `table1M12Paper_counterexample`, `isDirichletEigenPiecewise_of_two_lt_three`, `isDirichletEigenPiecewise_table1M23`, `table1M23_is_smallest_root` |
| §6 Definitions 6.3–6.5 (`L1170–1185`), Theorem 6.6 (`L1188–1199`), Theorem 6.7 (`L1202–1212`) | `IsSemiNonSupportingOp`, `sawashima_char_repaired`, `sawashima_backward_refutation`, `sawashima_forward_refutation`, `marek_spectralRadius_lt` |
| §6 Proposition 6.8 (`L1215–1224`, strict monotonicity of $\lambda^T$) | `firstPiecewiseEigen_pos`, `isDirichletEigenPiecewise_firstPiecewiseEigen`, `firstPiecewiseEigen_le_of_isDirichletEigenPiecewise`, `firstPiecewiseEigen_strictAnti`, `KT_not_semiNonSupporting_C` |
| §6 Corollary 6.9 (`L1266–1273`) & Conjecture 6.11 (`L1305–1313`) | `coltmenor_repaired`, `ConjecturePosRegionDirichletEigen` |
| §7 Theorem 7.1 (`L1560–1572`) | `kranoselskii_fixedPoint_open` |
| §7 Theorem 7.2 (`L1586–1608`) & Corollary 7.3 (`L1688–1708`) | `exists_pos_nonlinearBVPSol`, `exists_neg_nonlinearBVPSol`, `caratheodory_L1539_unguarded_counterexample` |
| §7 Example 7.4 (`L1746–1795`, stationary nonlocal NLS (2.2)) | `isNonlinearBVPSol_nonlocalNLS_iff`, `exists_pos_nonlocalNLSSol`, `exists_neg_nonlocalNLSSol`, `exists_pos_nonlocalNLSSol_M0`, `nonlocalNLS_M0_joint_witness`, `nonlocalNLS_const_pos_sol` |

Note on numerical plots and code appendices: Figures 1–6 and the Appendix Python/Wolfram Mathematica scripts in the preprint illustrate numerical explorations and plots; all mathematical definitions, exact formulas, tables, conjectures, and theorems from the compiled manuscript are formalized above.

## Formalization Notes

During formalization of `arXiv:2601.13291v1` (`Second_order_piecewise_reflection-Cabada-Cambeses.tex`), several minor precision and typographical points in the compiled text were identified, verified via explicit counterexamples under standard Lean axioms, and paired with sharp repaired statements covering all downstream results:

1. **Missing upper bound $m < (\pi / (2T))^2$ in Theorem 6.1, Corollary 6.9, and Conjecture 6.11 (`Second_order_piecewise_reflection-Cabada-Cambeses.tex:927`, `:1268`, `:1305–1313`, `arXiv:2601.13291v1`)**:
   - The literal statement of Theorem 6.1 assumes only $m \ge 0$, $M \ge 0$, $m + M > 0$. At $T = 1$, $m = (7\pi/4)^2$, $M = 0$, the Green's kernel $H_{m,0} = G_m$ exists and the shifted Dirichlet problem at $s_0 = 1$ admits a positive eigenvalue $\lambda > 0$, so $-m < M < \lambda_1$ holds for every $\lambda_1 > 0$, yet $H_{m,0}(1,0) < 0$ (`Papers.arxiv_2601_13291.teoautovalor_unguarded_counterexample`).
   - Adding the sharp hypothesis $m < (\pi / (2T))^2$ yields the full general-$T$ characterization `Papers.arxiv_2601_13291.teoautovalor_general` (all $T > 0$), the $T \in (0, 1]$ specializations `Papers.arxiv_2601_13291.teoautovalor_repaired` and `Papers.arxiv_2601_13291.coltmenor_repaired`, and the guarded open conjecture `Papers.arxiv_2601_13291.ConjecturePosRegionDirichletEigen` (Conjecture 6.11).

2. **Reversed inequality and approximate $m < 0$ bounds in the $T \le 1$ sign-region tables (`Second_order_piecewise_reflection-Cabada-Cambeses.tex:800–866`, `arXiv:2601.13291v1`)**:
   - At `L859`, the negative-region display writes $-m < M < \text{bound}$, which is empty whenever the bound lies below $-m$ (`Papers.arxiv_2601_13291.negRegion_L859_reversed_counterexample`). Placing $-m$ as the upper bound yields the exact characterizations `Papers.arxiv_2601_13291.greensHmm_neg_iff_of_zero_m` and `Papers.arxiv_2601_13291.greensHmm_neg_iff_of_pos_lt`.
   - For $m < 0$, the candidate-point formulas at `L804–805` and `L863–865` provide sharp necessary bounds (`Papers.arxiv_2601_13291.greensHmm_pos_bounds_of_neg_m`, `Papers.arxiv_2601_13291.greensHmm_neg_bounds_of_neg_m`), but are not globally sufficient on all of $I \times I$, as witnessed by `Papers.arxiv_2601_13291.posRegion_L804_approx_counterexample`, `Papers.arxiv_2601_13291.posRegion_L805_approx_counterexample`, `Papers.arxiv_2601_13291.negRegion_L863_approx_counterexample`, and `Papers.arxiv_2601_13291.negRegion_L864_approx_counterexample`.

3. **Typographical exponent $T^3$ vs. $T^2$ in Table 1 for $1 < T < 2$ (`Second_order_piecewise_reflection-Cabada-Cambeses.tex:1130`, `arXiv:2601.13291v1`)**:
   - The second row of Table 1 prints $(T^3 - \sqrt{-4 + 8T - 4T^2 + T^4}) / (1 - 2T + T^2)$; at $T = 3/2$ this value is not a Dirichlet eigenvalue of (6.5) (`Papers.arxiv_2601_13291.table1M12Paper_counterexample`). Replacing $T^3$ by $T^2$ gives the exact smallest positive eigenvalue on $(1, 2)$ (`Papers.arxiv_2601_13291.isDirichletEigenPiecewise_of_one_lt_two`, `Papers.arxiv_2601_13291.table1M12Repaired_pos_and_lt`).

4. **Hypotheses in Theorem 6.6, Theorem 6.7, and operator reduction in Proposition 6.8 (`Second_order_piecewise_reflection-Cabada-Cambeses.tex:1188–1212`, `:1252`, `arXiv:2601.13291v1`)**:
   - Theorem 6.6 (`L1188–1199`) omits positivity ($K_T(K) \subseteq K$) in the backward direction and writes "interior of the cone $K$" instead of a non-support point in the forward direction; both literal clauses fail (`Papers.arxiv_2601_13291.sawashima_backward_refutation`, `Papers.arxiv_2601_13291.sawashima_forward_refutation`). The sharp characterization on a total cone for positive compact operators is proved in `Papers.arxiv_2601_13291.sawashima_char_repaired` (backed by `PaperLib/Analysis/Normed/KreinRutman/Sawashima.lean`).
   - Theorem 6.7 (`L1202–1212`) omits cone totality/non-degeneracy hypotheses on $K$. `Papers.arxiv_2601_13291.marek_spectralRadius_lt` repairs this by requiring a total cone (`IsTotalCone K`) and specializes Marek's strict spectral-radius comparison theorem to compact positive operators with `0 < gelfandRadius T₁`, which is sufficient for Proposition 6.8.
   - In the proof of Proposition 6.8 (strict monotonicity of $\lambda^T$, `L1252`), the full operator $K_T = Gd_T \circ B$ on $C(I)$ is not semi-non-supporting because non-negative functions vanishing at interior integers lie in $\ker K_T$ (`Papers.arxiv_2601_13291.KT_not_semiNonSupporting_C`). Reducing to the finite-dimensional interior-integer operator `dirichletIntCLM T` on `interiorJumpIndices T → ℝ` (which is compact and strongly positive) rigorously completes the proof of `Papers.arxiv_2601_13291.firstPiecewiseEigen_strictAnti` via Marek's theorem (`Papers.arxiv_2601_13291.marek_spectralRadius_lt`).

5. **Carathéodory bound and Example 7.4 nonlocal NLS hypotheses (`Second_order_piecewise_reflection-Cabada-Cambeses.tex:1539`, `:1766–1767`, `:1774`, `:1784`, `arXiv:2601.13291v1`)**:
   - The Carathéodory $L^1$-domination bullet at `L1539` omits $|z| < R$, which fails even for $f(t,x,y,z) = |z|$ (`Papers.arxiv_2601_13291.caratheodory_L1539_unguarded_counterexample`); `IsCaratheodoryFun` includes $|x| < R$, $|y| < R$, and $|z| < R$.
   - In Example 7.4 (the nonlocal NLS equation (2.2)), literal Condition (2) at `L1766–1767` leaves the constants $L/(2Tl^2)$ and $1/(2TL)$ unswapped relative to Condition (2) of Theorem 7.2 (`Papers.arxiv_2601_13291.nonlocalNLS_literal_cond2_counterexample`), the literal $M = 0$ Condition (1) box at `L1784` is empty for $0 < l \le L$ and $0 < r < R$ (`Papers.arxiv_2601_13291.nonlocalNLS_M0_literal_cond1_impossible`), and the closed endpoint bounds $m = 0$ and $m = (\pi / (2T))^2$ at `L1774` do not yield a strictly positive Green's function (`Papers.arxiv_2601_13291.greensGm_boundary_not_pos`). Tightening Condition (2) to match Theorem 7.2 and using strict interior bounds for $\beta$ yield `Papers.arxiv_2601_13291.exists_pos_nonlocalNLSSol`, `Papers.arxiv_2601_13291.exists_neg_nonlocalNLSSol`, and `Papers.arxiv_2601_13291.exists_pos_nonlocalNLSSol_M0` (with non-vacuity witness `Papers.arxiv_2601_13291.nonlocalNLS_M0_joint_witness`).
