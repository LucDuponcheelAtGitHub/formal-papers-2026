# Formalization of `arXiv:2609.33406v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang**, *Some new
numerical schemes for delay sub-diffusion equations via the idea of symmetry* (`arXiv:2609.33406v1`,
compiled TeX `2026_SFRD_Eqs.tex`).

## Source & Attribution

- **Title**: *Some new numerical schemes for delay sub-diffusion equations via the idea of symmetry*
- **Author(s)**: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo Wang
- **Copyright**: Copyright © 2026 Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33406 (`arXiv:2609.33406`, `arXiv:2609.33406v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions, theorems, counterexamples, repairs, and non-vacuity witnesses live inside
`namespace Papers.arxiv_2609_33406` and depend strictly on standard Lean axioms with zero
megatheorems.

All mathematically sound compiled definitions, lemmas, propositions, theorems, remarks, and
model examples of `arXiv:2609.33406v1` (Sections 1–5) are formalized under standard Lean axioms.
One literal branch in Section 4 (Theorem 4 Case 4, $\gamma > (2 - \beta)/\beta$, at
`2026_SFRD_Eqs.tex:1313`) is false as stated because it drops the prior-block history sum
$l < \ell$; it is refuted under standard Lean axioms at both the error-system level and the full 1D
PDE regularity level, and replaced by the sharp repaired multi-block envelope
`localErrorMRepaired` (while Corollary 4.1 at `2026_SFRD_Eqs.tex:1431–1446` holds
verbatim away from block corners; see `## Formalization Notes` below).

**Excluded non-compiled and empirical material in `2026_SFRD_Eqs.tex`:**
- Disabled `\iffalse ... \fi` blocks in `2026_SFRD_Eqs.tex` (notably lines 202–563 on spectral
  Mittag–Leffler regularity, lines 636–646 on $L1^+$, lines 754–773, lines 1086–1167, lines
  1183–1188, lines 1287–1291, lines 1458–1468, lines 1476–1481, lines 1595–1614, lines 1622–1641,
  and lines 1685–1699) are excluded from compiled PDF output and not formalized.
- Figures (`multi_singularity.jpg`, `tau.png`; the mesh property $\rho_{2\ell N + 1} = \rho$ noted
  alongside Figure 2 is proved in `GradedMesh.lean`), empirical MATLAB runtime/convergence tables
  (Section 5, Tables 1–7, lines 1489–1683), and prose discussion/future-work remarks (Section 6,
  lines 1702–1706) are not mathematical theorem statements; the exact PDE/data formulations for
  Example 1 and Example 2 and concrete converging solution witnesses are formalized.

## Formalization Notes

### Refutation and Repair Details

1. **Theorem 4 Case 4 $\gamma > (2 - \beta)/\beta$ (`2026_SFRD_Eqs.tex:1313`, `arXiv:2609.33406v1`)**:
   - **Compiled statement**: In Theorem 4 (`2026_SFRD_Eqs.tex:1302–1317`), literal Case 4
     ($\gamma > (2 - \beta)/\beta$, `2026_SFRD_Eqs.tex:1313`, formalized as `localErrorMLiteral`)
     defines
     $$\mathbb{M}^n := N^{\beta - 2}(t_n - (\ell - 1)\tau)^{\beta - (2 - \beta)/\gamma},$$
     retaining only the single active-block term $l = \ell$ and dropping all earlier history blocks
     $l < \ell$.
   - **Why the literal statement fails**: When $\gamma > (2 - \beta)/\beta$, the exponent
     $\beta - (2 - \beta)/\gamma$ is strictly positive. At the first time step $n = 4N + 1$ of block
     $\ell = 2$, $t_{4N+1} - \tau = \rho \asymp N^{-\gamma}$, so the literal formula gives
     $N^{\beta - 2} \rho^{\beta - (2-\beta)/\gamma} \asymp N^{-\gamma\beta} \ll N^{-(2 - \beta)}$,
     whereas first-block truncation error ($l = 1$, where $t_{4N+1} - 0 > \tau$) leaves a genuine
     $O(N^{-(2 - \beta)})$ error in $v_h$. The literal statement is disproved under standard Lean
     axioms at both levels:
     - At the discrete error-system level ($L_1 = 1$, $\tau = 1$, $\alpha = 2/3$, $\beta = 1/3$,
       $\gamma = 6 > 5 = (2 - \beta)/\beta$, $K = 2$, $\ell = 2$, $n = 4N + 1$, $m = 4N - 1$,
       $h_1 = 1/(4N)$), `eV (4N + 1)` decays only as $\gtrsim N^{-5/3}$ while the literal formula
       yields $O(N^{-2})$ (`Papers.arxiv_2609_33406.not_thm_error_literal_case_four` and
       standing-hypothesis non-vacuity witness
       `Papers.arxiv_2609_33406.thm_error_case_four_counterexample_witness` in
       `LocalErrorCounterexample.lean`).
     - At the full 1D delayed sub-diffusion PDE regularity level ($\tau = 1$, $\alpha = 2/3$,
       $\beta = 1/3$, $\gamma = 9 > 5 = (2 - \beta)/\beta$, $K = 2$, $\ell = 2$, $n = 4N + 1$, with
       exact smooth-in-space solution $u(x, t) = \sin(\pi x / L_1) \max(0, t)^2$),
       $\|v_h(t_{4N+1}) - V^{4N+1}\|$ decays only as $\gtrsim N^{-5/3}$ while
       $t_{4N+1}^\beta h_1^2 + \mathbb{M}^{4N+1} = O(N^{-3})$
       (`Papers.arxiv_2609_33406.not_thm_error_pde_literal_case_four` and standing-hypothesis
       non-vacuity witness `Papers.arxiv_2609_33406.thm_error_pde_case_four_witness` in
       `LocalErrorPDECounterexample.lean`).
   - **Repaired bound and downstream coverage**: No downstream results are omitted. Restoring the
     full block sum
     $\sum_{l=1}^\ell N^{\beta - 2}(t_n - (l - 1)\tau)^{\beta - (2 - \beta)/\gamma}$ in
     `localErrorMRepaired` (`LocalError.lean`) makes Theorem 4 hold for all $\gamma \ge 1$
     (`Papers.arxiv_2609_33406.symL1_1D_local_error` in `LocalErrorTheorem.lean` and
     `Papers.arxiv_2609_33406.symL1_1D_local_error_of_regularity` in `LocalErrorPDE.lean`).
     Away from block corners ($t_* \le t_n \le \ell\tau$ with $t_* > (\ell - 1)\tau$), every factor
     $(t_n - (l - 1)\tau)^{\beta - (2-\beta)/\gamma}$ is bounded on $[t_*, \ell\tau]$, so
     Corollary 4.1 (`2026_SFRD_Eqs.tex:1431–1446`) holds verbatim as stated
     (`Papers.arxiv_2609_33406.symL1_1D_local_error_away_from_singularity`,
     `symL1_1D_local_error_away_from_singularity_max`,
     `Papers.arxiv_2609_33406.symL1_1D_local_error_away_from_singularity*`, and the
     `*_of_regularity` PDE versions).

### Repaired Statement Discrepancies and Notation Notes

1. **Lemma 3.1 (`2026_SFRD_Eqs.tex:649–654`)**: States strict inequality
   $0 < P_{n-k}^{(n)} < \Gamma(2 - \beta)\rho_k^\beta$ for $2N + 1 \le k \le n$. At the diagonal
   $k = n$, Eq. (3.4) gives $P_0^{(n)} = 1 / A_0^{(n)} = \Gamma(2 - \beta)\rho_n^\beta$, so
   equality holds instead.
   - **Counterexample**: `Papers.arxiv_2609_33406.not_l1CompKernelP_lt_self` (`GradedMesh.lean`).
   - **Repair**: `Papers.arxiv_2609_33406.l1CompKernelP_pos_and_le` ($0 < P_{n-k}^{(n)} \le
     \Gamma(2 - \beta)\rho_k^\beta$ for $2N + 1 \le k \le n$), `l1CompKernelP_eq_of_eq` ($k = n$),
     and `l1CompKernelP_lt_of_lt` ($k < n$); the block-weighted sum holds explicitly with constant
     $\Gamma(1 - \beta)$ in `sum_l1CompKernelP_mul_block_rpow_le` (`GradedMesh.lean`).

2. **Lemma 3.4 (`2026_SFRD_Eqs.tex:680–686`)**: Prose writes `"For v^n, 1 \le n \le N"`,
   while the displayed inequality ranges over $2N + 1 \le n \le 2(K + 1)N$. The discrete fractional
   coercivity inequality holds for all $n \in \mathbb{N}$
   (`Papers.arxiv_2609_33406.inner_l1CaputoDiff_self_ge_discreteL2`, `Schemes1D.lean`).

3. **Zero-superscript initialization, truncation-error signs, and misprinted indices in Theorems 1 and 2
   (`2026_SFRD_Eqs.tex:704–751, 777–845, 863–869`)**:
   - `V_h^0 = 0`, `v_h^0 = 0`, and `\bar v_h^0 = 0` (`L708, L718, L778, L788, L794, L819`) denote
     physical time $t = 0 = t_{2N}$ (mesh index $2N$), not index $0$ ($t = -\tau$).
   - With $\mathcal{R}_v^n = \partial_t^\beta v^n - \bar\partial_t^\beta v^n$ (`L657`) and
     $\bar v_h^n = v_h^n - V_h^n$ (`L714, L815`), substituting the exact PDE and discrete scheme
     yields $-\mathcal{R}_v^n + R_s^n$ in the first error equation (Eq. (3.7) `L716`,
     Eqs. (3.8)–(3.9) `L778, L788`, Eq. (3.11) `L817`).
   - In Theorem 1 (`L748`), $\|\nabla_h \mathcal{R}_u^{n-\theta}\|$ is a misprint for
     $\|\nabla_h \mathcal{R}_u^n\|$ (`L747`). In the factored 2D ADI equation (`L804`),
     $\partial_t^\beta U_h^n$ stands for $\bar\partial_t^\beta U_h^n$ (`L794`). In Eq. (3.11)
     (`L817`), $\Delta \bar u_h^n$ omits the subscript $h$ ($\Delta_h$); in Theorem 2 (`L831`),
     $(\nabla_h \mathcal{R}_1^n, \nabla_h \bar u_h^n)$ is a misprint for
     $(\nabla_h \mathcal{R}_2^n, \nabla_h \bar u_h^n)$ (`L835`).

4. **Lemma 4.2 (`2026_SFRD_Eqs.tex:892–912`) & Lemma 4.7 (`2026_SFRD_Eqs.tex:1242–1260`)**:
   Setting $B^{2N} = 0$ and $B^n = \Gamma(2 - \beta)\rho_n^\beta \sum_{j=2N+1}^n G_{n,j}\mathrm{g}^j$
   gives $\bar\partial_t^\beta B^n = \mathrm{g}^n$ without the factor $\Gamma(2 - \beta)$ stated on
   the right-hand side of `L896` (and repeated in `L1257`). The source proof (`L911`) uses
   $A_0^{(n)} = \rho_n^{-\beta}$, whereas by Eq. (3.3) (`L619`) $A_0^{(n)} =
   \rho_n^{-\beta} / \Gamma(2 - \beta)$.
   - **Counterexample**: `Papers.arxiv_2609_33406.not_lem_B_with_gamma_factor`
     (`LocalBarrierTheorem.lean`).
   - **Repair**: `Papers.arxiv_2609_33406.l1CaputoDiff_sum_l1CompKernelG_symGraded`
     (`LocalBarrier.lean`), `localKernelB_caputoDiff`, and `localKernelB_le_localBarrierM`
     (`LocalBarrierTheorem.lean`).

5. **Barrier truncation (Eq. (4.3), `2026_SFRD_Eqs.tex:978–980`) and Lemma 4.6
   (`2026_SFRD_Eqs.tex:1209–1236`)**:
   - In Eq. (4.3) (`L979`), each block summand must vanish for $s \le (l - 1)\tau$ (with
     block-local cutoff $2 l N + d_0$) so that $\mathbf{B}^{2N} = 0$ holds simultaneously for one
     global barrier sequence (`localBarrierSingle`, `LocalBarrier.lean`).
   - Lemma 4.6 (`L1210`) states $V^0 = 0$ instead of $V^{2N} = 0$; a sequence with $V^0 = 0$ and
     constant positive values for $k \ge 1$ has $\bar\partial_t^\beta |V^j| = 0$ on $j \ge 2N + 1$
     while $|V^n|$ is unbounded.
   - **Counterexample**: `Papers.arxiv_2609_33406.not_case_four_with_V0`
     (`LocalBarrierTheorem.lean`).
   - **Repair**: `Papers.arxiv_2609_33406.theorem_M_case_four_eq_zero`,
     `theorem_M_case_four_neg`, `theorem_M_case_four` (`LocalBarrierTheorem.lean`, with
     $V^{2N} = 0$; `L1235` also writes $\mathbf{B}^j$ and $t_j$ for $\mathbf{B}^n$ and $t_n$).

6. **Lemma 4.8 (`2026_SFRD_Eqs.tex:1268–1277`) & Lemma 4.10
   (`2026_SFRD_Eqs.tex:1294–1300`)**:
   - Lemma 4.8 (`L1275`) writes $u^0 + v^0$ instead of $u^{2N} + v^{2N}$ and omits the
     nonnegativity assumptions $\xi^j, \Psi^j \ge 0$ (`L1269`).
   - **Counterexamples**: `Papers.arxiv_2609_33406.not_gronwall_G_with_zero_base` and
     `Papers.arxiv_2609_33406.not_gronwall_G_without_nonneg_forcing`
     (`LocalErrorCounterexample.lean`).
   - **Repair**: `Papers.arxiv_2609_33406.symGraded_l1_gronwall_kernel_G` (`LocalError.lean`).
   - Lemma 4.10 (`L1295`) assumes $u_i^n \ge 0$, which is redundant
     (`Papers.arxiv_2609_33406.l1CaputoDiff_sqrt_sum_sq_le_symGraded`, `LocalError.lean`).

7. **Lemma 3.5 (`2026_SFRD_Eqs.tex:690–698`)**:
   - Proved in general variable-step form in
     `PaperLib/NumericalAnalysis/TimeIntegration/FractionalL1Gronwall.lean` as
     `NumericalAnalysis.l1_gronwall_coupled_sq_ratio` (with the exact paper constants `(4, 4)`),
     while `Schemes1D.lean`, `Schemes2D.lean`, and `CompactADIConvergence2D.lean` prove
     unconditional convergence block-by-block ($\lambda = 0$) without step-size restrictions.

8. **PDE regularity bridge hypotheses (`2026_SFRD_Eqs.tex`, `LocalErrorPDE.lean`, `CompactADIPDE2D.lean`)**:
   - Where `2026_SFRD_Eqs.tex` assumes the paper's named regularity conditions `(regularity)` and
     `(regularity_v)` while invoking the cited L1 quadrature bounds (`OuCNSNS`, `Delay01-Tan`,
     `QingyangSi`), the end-to-end PDE theorems
     (`symL1_1D_unconditional_convergence_of_regularity`, `symL1_1D_local_error_of_regularity`,
     `symL1_1D_local_error_away_from_singularity*_of_regularity`,
     `compactSymL1ADI_2D_convergence_of_pde`, and `symL1ADI_2D_convergence_of_pde`) explicitly state
     the spatial $C^4$/$C^6$ bounds, piecewise block regularity `BlockReg` bounds for $u$ and $v$,
     the first- and second-order temporal-spatial derivative bounds (`hu_grad1`, `hu_grad2`), and
     for 2D compact ADI the mixed spatial derivative bound `hMix`, with concrete smooth and
     singular PDE witnesses verifying joint satisfiability.

## Module Map (`Papers/arxiv_2609_33406/`)

| Module | Mathematical Content | Key Declarations / Source Labels |
| :--- | :--- | :--- |
| `SFOR.lean` | Continuous SFOR composition & Hilbert stability | `sfor_caputoDeriv_comp_half` (Lemma 2.1), `fractional_weighted_coercivity` (Lemma 2.2), `sfor_coupled_system_energy_stability*` (Lemma 2.3) |
| `SFORContinuousL2_1D.lean` | Continuous 1D $L^2(0, L_1)$ SFOR stability via IBP | `sfor_coupled_system_energy_stability_L2_1D`, `_sup`, `_witness` (Lemma 2.3) |
| `SFORContinuousL2_2D.lean` | Continuous 2D $L^2((0, L_1)\times(0, L_2))$ SFOR stability | `sfor_coupled_system_energy_stability_L2_2D`, `_sup`, `_witness` (Lemma 2.3) |
| `DiscreteOperators.lean` | 1D/2D discrete gradient, Laplacian & Green's identities | `discreteGrad1DCLM`, `dirichletLaplacian1DCLM`, `discreteGrad2DCLM`, `sfor_coupled_system_energy_stability_{1D,2D}*`, `sfor_coupled_system_1D_witness` |
| `SingularQuadrature.lean` | Piecewise-$C^2$ singular FTC, IBP & secant bounds | `integral_deriv_eq_sub_of_sing_bound`, `norm_integral_rpow_smul_sub_secant_ibp_le` |
| `GradedMesh.lean` | Symmetric multi-singularity mesh (Eqs. (3.1)–(3.2)), Lemma 3.1 | `symGradedNode`, `symGradedRho`, `symGradedStep_le`, `l1CompKernelP_pos_and_le`, `not_l1CompKernelP_lt_self`, `sum_l1CompKernelP_mul_block_rpow_le` |
| `Schemes1D.lean` | 1D spatial consistency, Lemma 3.4, 1D SYM L1 & convergence | `centeredSecondDiff_error_le` (Lemma 3.3), `inner_l1CaputoDiff_self_ge_discreteL2` (Lemma 3.4), `IsSymL1Scheme1D` (Eq. (3.6)), `IsSymL1ErrorSystem1D` (Eq. (3.7)), `symL1_1D_unconditional_convergence` (Theorem 1), `example1D_data` (Example 1), `symL1_1D_concrete_witness` |
| `TruncationError.lean` | Kernel-weighted L1 quadrature split & block bounds | `l1CaputoError`, multi-singularity split lemmas (Lemma 3.2) |
| `TruncationErrorRightHalf.lean` | Right-half and previous-block L1 quadrature estimates | `active_right_half_*`, `prev_block_*`, step-ratio conversions (Lemma 3.2) |
| `TruncationErrorBlock.lean` | Multi-singularity & pointwise L1 truncation bounds | `norm_l1CaputoError_symGraded_le_multi*`, `norm_l1CaputoError_symGraded_le_pointwise*` (Lemma 3.2, `L1350–1357`) |
| `TruncationErrorBounds.lean` | $P$-kernel-weighted L1 truncation sums & power witness | `sum_l1CompKernelP_mul_l1CaputoError_le*`, `l1CaputoError_symGraded_power_witness` (Lemma 3.2) |
| `Schemes2D.lean` | 2D weighted SYM L1-ADI scheme & convergence | `IsSymL1ADIScheme2D` (Eq. (3.10)), `symL1ADIStep_iff_factored`, `IsSymL1ErrorSystem2D` (Eq. (3.11)), `symL1ADI_2D_unconditional_convergence` (Theorem 2), `symL1ADI_2D_concrete_witness` |
| `CompactADI2D.lean` | Compact operators $\mathcal{H}_x, \mathcal{H}_y$, inverses & $O(h^4)$ consistency | `compact1DMatrix`, `compactOp*CLM`, `compactLaplacianCLM`, `compactGrad2DCLM`, `compactCenteredSecondDiff_*`, `compactLaplacian2D_consistency_le` |
| `CompactADIScheme2D.lean` | Compact 2D ADI scheme (Eqs. (3.12)–(3.13)), factorization & energy | `IsCompactSymL1ADIScheme2D`, `compactSymL1ADIStep_iff_factored`, `exists_isCompactSymL1ADIScheme2D`, `compactSymL1ADI_2D_step_energy_ineq` |
| `CompactADIConvergence2D.lean` | Compact 2D ADI convergence, Example 2 & witness | `compactSymL1ADI_2D_unconditional_convergence` (Remark 3.1), `example2D_data` (Example 2), `compactSymL1ADI_2D_concrete_witness` |
| `CompactADIPDE2D.lean` | Mesh-independent 2D compact ADI PDE regularity bridge | `compactSymL1ADI_2D_convergence_of_pde` (Remark 3.1 from $C^6$/`BlockReg` PDE assumptions) |
| `LocalBarrier.lean` | Complementary kernel $G$, `localBarrierM` & `localBarrierSingle` | `sum_l1CompKernelG_symGraded_le` (Lemma 4.1), `l1CaputoDiff_sum_l1CompKernelG_symGraded`, `localBarrierM`, `theorem_M_case_le_beta_sub_one` (Lemma 4.3) |
| `LocalStability.lean` | Single-block barrier quadrature estimates (Lemma 4.4) | `localBarrierSingle_caputoDiff_ge` |
| `LocalBarrierTheorem.lean` | Four-regime stability `theorem_M`, Lemma 4.7 & counterexamples | `localBarrier_case_two` (Lemma 4.4), `localBarrier_case_three` (Lemma 4.5), `theorem_M_case_four*` (Lemma 4.6), `theorem_M` (Theorem 3), `localKernelB_le_localBarrierM` (Lemma 4.7), `not_lem_B_with_gamma_factor`, `not_case_four_with_V0` |
| `LocalError.lean` | Lemma 4.8, Lemma 4.9, Lemma 4.10 & delay induction | `symGraded_l1_gronwall_kernel_G`, `l1CaputoDiff_norm_mul_norm_le_discreteL2`, `l1CaputoDiff_sqrt_sum_sq_le_symGraded`, `localErrorMLiteral`, `localErrorMRepaired`, `localError_base_step`, `localError_delay_split` |
| `LocalErrorBounds.lean` | Four-regime inhomogeneous & delay barrier estimates | `localError_inhomog_and_delay` |
| `LocalErrorTheorem.lean` | Repaired Theorem 4 & verbatim Corollary 4.1 | `symL1_1D_local_error`, `localErrorAwayRate`, `symL1_1D_local_error_away_from_singularity*` |
| `LocalErrorCounterexample.lean` | Lemma 4.8 & Case-4 literal Theorem 4 counterexamples | `not_gronwall_G_with_zero_base`, `not_gronwall_G_without_nonneg_forcing`, `not_thm_error_literal_case_four`, `thm_error_case_four_counterexample_witness` |
| `LocalErrorPDE.lean` | End-to-end 1D PDE regularity bridges & `u = sin(x) t^2` witness | `dirichletLaplacian1D_consistency_le`, `symL1_1D_unconditional_convergence_of_regularity`, `symL1_1D_local_error_of_regularity`, `symL1_1D_local_error_away_from_singularity*_of_regularity`, `symL1_1D_local_error_concrete_witness` |
| `LocalErrorPDEModel.lean` | Single-mode 1D PDE regularity model & truncation lower bounds | `pde_model_satisfies_all`, `isSymL1Scheme1D_of_scalarPair`, `l1CaputoError_temporalW_nonneg`, `l1CaputoError_temporalW_ge_step` |
| `LocalErrorPDECounterexample.lean` | Genuine PDE refutation of literal Theorem 4 Case 4 | `not_thm_error_pde_literal_case_four`, `thm_error_pde_case_four_witness` |

## Upstream `PaperLib` & `TauCeti` Reuse

- `PaperLib.Analysis.SpecialFunctions.{FractionalDerivative,RiemannLiouville,MittagLeffler,MittagLefflerStieltjes}`
- `PaperLib.NumericalAnalysis.TimeIntegration.{FractionalL1,FractionalL1Gronwall}`
- `PaperLib.NumericalAnalysis.FiniteDifference.{DirichletLaplacian,DirichletLaplacian2D}`
- `TauCeti.Analysis.SpecialFunctions.{Beta,Gamma.Real}`, `TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker`
