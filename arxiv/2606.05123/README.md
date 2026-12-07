# Formalization of `arXiv:2606.05123v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Coppini and Barbara Prinari, *"Novel periodic solutions and rogue
waves of the defocusing scalar and coupled Ablowitz-Ladik systems on a nonzero background"*
(`arXiv:2606.05123v1`). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside
`namespace Papers.arxiv_2606_05123`.

## Source & Attribution

- **Title**: *Novel periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik systems on a nonzero background*
- **Author(s)**: Francesco Coppini, Barbara Prinari
- **Copyright**: Copyright © 2026 Francesco Coppini, Barbara Prinari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05123 (`arXiv:2606.05123v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Architecture

Every compiled mathematical definition, Hirota bilinear reduction, exact solution, regularity
criterion, asymptotic limit, and concrete figure parameter witness in Sections 2–3 of
`paper.tex` (`arXiv:2606.05123v1`, lines 1–1307; excluding the
uncompiled `\iffalse...\fi` block at lines 845–921 and trailing material after `\end{document}` at
line 1307) is formalized and verified; numerical 3D/density plot rendering in Figures 1–9 is outside
Lean's scope, while every mathematical parameter regime and regularity claim illustrated by those
figures is proved symbolically.

| Module | Paper Section | Key Formalized Content |
| --- | --- | --- |
| [`Papers/arxiv_2606_05123.lean`](Papers/arxiv_2606_05123/) | Umbrella | Re-exports all 19 leaf modules in `Papers.arxiv_2606_05123` |
| [`Defs.lean`](Papers/arxiv_2606_05123/Defs.lean) | Sec. 2, 2.2 | `IsStandardAL`, `IsDefocusingAL`, gauge/conjugation symmetries, plane-wave background, Hirota bilinear operators `scalarHirotaH1`/`scalarHirotaH2`, exact reduction, linearizations, and errata (`paper.tex:284, 483`) |
| [`DarkSolitonIST.lean`](Papers/arxiv_2606_05123/DarkSolitonIST.lean) | Sec. 2.1, 2.2.1 | IST spectral variables, branch points, uniformization, regular IST dark soliton (`isStandardAL_istDarkSoliton`); Hirota dark soliton (`\|δ\| < 1`), rational/`tanh` equivalence, IST–Hirota correspondence, Fig. 1 witness, and errata (`paper.tex:354, 385-392, 541, 563`) |
| [`KMBreather.lean`](Papers/arxiv_2606_05123/KMBreather.lean) | Sec. 2.2.2, 2.2.3 | Kuznetsov–Ma breathers (`δ > 1`), singular curve `n(t)`, width function `g(ρ, k)`, global lattice regularity, Fig. 3 witness; critical `δ → 1` singular and regular limits and erratum (`paper.tex:684`) |
| [`KMDarkInteraction.lean`](Papers/arxiv_2606_05123/KMDarkInteraction.lean) | Sec. 2.3 | Third-order dark–KM interaction ansatz, phases `z₁, z₂`, coupling coefficients `a₁₁, a₁₂` |
| [`KMDarkDecomp.lean`](Papers/arxiv_2606_05123/KMDarkDecomp.lean) | Sec. 2.3 | Degree-by-degree symbolic monomial decompositions for `H₁` and `H₂` |
| [`KMDarkBilinear.lean`](Papers/arxiv_2606_05123/KMDarkBilinear.lean) | Sec. 2.3 | Exact time derivatives, `scalarHirotaH1_kmDarkHirota`, `scalarHirotaH2_kmDarkHirota`, `isDefocusingALAt_kmDarkSol` |
| [`KMDarkErrata.lean`](Papers/arxiv_2606_05123/KMDarkErrata.lean) | Sec. 2.3 | Printed `f^{(2)}` and `f^{(3)}` counterexamples (`paper.tex:723, 737`) |
| [`KMDarkRegularity.lean`](Papers/arxiv_2606_05123/KMDarkRegularity.lean) | Sec. 2.3 | Asymptotic shifts `Δn₁, Δt₁, Δn₂`, elastic `Filter.Tendsto` collision limits, global regularity criterion, repaired Fig. 4 witnesses, and errata (`paper.tex:750, 763`) |
| [`DoubleKMBreather.lean`](Papers/arxiv_2606_05123/DoubleKMBreather.lean) | Sec. 2.4 | Fourth-order double KM breather ansatz and interaction coefficients `a₁₁, a₂₂, a₁₂, a₂₁` |
| [`DoubleKMOrbits.lean`](Papers/arxiv_2606_05123/DoubleKMOrbits.lean) | Sec. 2.4 | Monomial orbit structure and algebraic identities for the double KM breather |
| [`DoubleKMDecomp.lean`](Papers/arxiv_2606_05123/DoubleKMDecomp.lean) | Sec. 2.4 | Symbolic degree-by-degree monomial vanishing of `H₁` and `H₂` |
| [`DoubleKMBilinear.lean`](Papers/arxiv_2606_05123/DoubleKMBilinear.lean) | Sec. 2.4 | Exact derivatives, `scalarHirotaH1`/`scalarHirotaH2` verification, pointwise `IsDefocusingALAt` |
| [`DoubleKMRegularity.lean`](Papers/arxiv_2606_05123/DoubleKMRegularity.lean) | Sec. 2.4 | Stationary two-breather regularity bounds, singular-curve confinement, and global `IsDefocusingAL` for Fig. 5 |
| [`IDMDefs.lean`](Papers/arxiv_2606_05123/IDMDefs.lean) | Sec. 3, 3.1 | `IsGeneralIDM`, `IsDefocusingIDM`, scalar reduction, dark-bright and two-wave vector Hirota bilinear reductions |
| [`IDMDarkBright.lean`](Papers/arxiv_2606_05123/IDMDarkBright.lean) | Sec. 3.1.1 | Regular `c > 0` `tanh`/`cosh` dark-bright solitons, singular `c < 0` `coth`/`sinh` and stationary anti-dark-bright solitons, Fig. 6 witness, and errata (`paper.tex:980, 1032`) |
| [`IDMCounterAlgebra.lean`](Papers/arxiv_2606_05123/IDMCounterAlgebra.lean) | Sec. 3.1.2 | Linearized system ↔ depressed quartic `P₄(Σ) = 0`, Ferrari–Cardano resolvent cubic, discriminant `Δ`, Cardano errata (`paper.tex:1156-1157`), `Δ > 0` non-real root existence, and universal `γ > 1` sum-of-squares bound |
| [`IDMCounterBreather.lean`](Papers/arxiv_2606_05123/IDMCounterBreather.lean) | Sec. 3.1.2 | Counter-propagating Akhmediev-type breathers, exact `idmVectorH1`/`idmVectorH3` verification, global all-time `IsDefocusingIDM`, spatial periodicity, homoclinic `t → ±∞` asymptotics, and Figs. 7–8 witness |
| [`IDMRogueWave.lean`](Papers/arxiv_2606_05123/IDMRogueWave.lean) | Sec. 3.2* | Coupled rational rogue waves, `k → 0` parameter asymptotics, quartic equivalence, `γ̃ > 0`, exact bilinear verification, global `IsDefocusingIDM`, spatiotemporal localization, and Fig. 9 witness |
| [`IDMRogueLimit.lean`](Papers/arxiv_2606_05123/IDMRogueLimit.lean) | Sec. 3.2* | Exact `k → 0` `Filter.Tendsto` scaling limits of `f_n / k²`, `g_n^{(j)} / k²`, and physical fields `idmCounterSol1`/`idmCounterSol2` (at `ε = -1`) to `idmRogueSol1`/`idmRogueSol2` |

## Formalization Notes

Thirteen genuine mathematical errata in `arXiv:2606.05123v1` were identified, disproved by
formalized counterexamples under the paper's standing assumptions, and repaired; see
[Formalization Notes](#formalization-notes) for the complete list.

This document records mathematical discrepancies found in the compiled text of
`paper.tex` (`arXiv:2606.05123v1`, lines 1–1307) during
formalization. Each entry cites the exact compiled location, states the counterexample formalized
under `namespace Papers.arxiv_2606_05123`, and identifies the corresponding sharp repair.

1. **Sign of the scalar defocusing Ablowitz–Ladik equation (`paper.tex:284`)**
   - **Printed statement**: `i \dot{q}_n = (q_{n+1} + q_{n-1})(1 - |q_n|^2)`.
   - **Discrepancy**: With the plane-wave background `q_n(t) = \rho e^{i(k_0 n + \omega_0 t)}`,
     `\omega_0 = 2(1 - \rho^2)\cos k_0`, and the Hirota equations (`paper.tex:421-468`), the
     left-hand side requires `+` rather than `=`, matching `i \dot{q}_n + (q_{n+1} + q_{n-1})(1 -
     |q_n|^2) = 0` (the scalar reduction `q_n^{(2)} = 0` of `\label{e:IDM}` at `paper.tex:835`).
   - **Counterexample & repair**: `not_isPrintedSignAL_planeWaveAL` disproves the printed equation
     for all `0 < \rho < 1` (`Defs.lean`); `IsDefocusingAL` and `isDefocusingAL_scalarHirotaAnsatz`
     formalize the consistent equation and its exact Hirota reduction.

2. **Sign of the IST dark-soliton weight `d` (`paper.tex:354`)**
   - **Printed statement**: `d = |\bar{C}_1(t)|(|\bar{\zeta}_1| - |\bar{\zeta}_1|^{-1})`.
   - **Discrepancy**: Since `|\bar{\zeta}_1| = \lambda \in (0, 1)`, this formula gives `d < 0`,
     causing the denominator `1 + |\bar{\zeta}_1| d \lambda^{2n}` to vanish in finite time
     whenever `\mathrm{Im}(z_1) \neq 0`.
   - **Counterexample & repair**: `istDarkDenomPrinted_eq_zero_of_im_ne_zero` exhibits finite-time
     denominator zeros (`DarkSolitonIST.lean`); `istRegWeight`, `istDarkDenom_pos`, and
     `isStandardAL_istDarkSoliton` formalize the regular branch using `\lambda^{-1} - \lambda > 0`.

3. **Uniformization coordinate `\zeta_1` vs. `\bar{\zeta}_1` (`paper.tex:385-392`)**
   - **Printed statement**: Using `\lambda(\bar{z}_1) < 1` rather than `\lambda(\bar{z}_1)^{-1} > 1`
     in `\zeta_1 = \lambda / z_1` yields `|1 / \zeta_1^*| > 1` rather than `|\bar{\zeta}_1| < 1`.
   - **Counterexample & repair**: `one_lt_norm_inv_conj_istZetaPrinted` (`DarkSolitonIST.lean`);
     repaired by `istZetaOuter` and `istZetaBar` (`norm_istZetaBar`).

4. **Linearized scalar Hirota operator `L_1` (`paper.tex:483`)**
   - **Printed statement**: `L_1` omits `\cos k_0` on `-2 g_n^{(1)}` and `-2 f_n^{(1)}` and writes
     `e^{i k_0} f_{n+1}^{(1)}` instead of `e^{-i k_0} f_{n+1}^{(1)}`.
   - **Counterexample & repair**: `not_scalarLinearL1Printed_eq_scalarLinearL1` disproves equality
     with the true linearization for all `0 < \rho < 1` (`Defs.lean`); `scalarLinearL1` and
     `scalarHirotaH1_perturb2` formalize the exact linearization (used in `paper.tex:502-503`).

5. **Dark-soliton rational-to-`tanh` shift parameter (`paper.tex:541`)**
   - **Printed statement**: `\xi_0 = -\frac{1}{2}\log \epsilon`.
   - **Discrepancy**: Comparing the rational form (`paper.tex:537`) with the `tanh` form
     (`paper.tex:544`) requires `\xi_0 = -\log \epsilon`.
   - **Counterexample & repair**: `norm_hirotaDarkSolitonRatPos_ne_printedShift` disproves the
     printed shift; `hirotaDarkSolitonRatPos_eq_tanhPos` establishes the exact identity with
     `-\log \epsilon` (`DarkSolitonIST.lean`).

6. **Dark-soliton spectral inequality (`paper.tex:563`)**
   - **Printed statement**: `\cos \alpha_1 > \sqrt{1 + \rho^2}`.
   - **Discrepancy**: For `\rho > 0`, `\sqrt{1 + \rho^2} > 1 \ge \cos \alpha_1`, so the printed
     inequality has no real solutions; the actual bound from `\cos \alpha_1 = \sqrt{1 - \rho^2}
     \cosh(k/2)` is `\cos \alpha_1 > \sqrt{1 - \rho^2}`.
   - **Counterexample & repair**: `not_cos_gt_sqrt_one_add_sq` and `istR_mul_cosh_bounds`
     (`DarkSolitonIST.lean`).

7. **Time-evolution sign in the critical `\delta \to 1^-` regular dark soliton (`paper.tex:684`)**
   - **Printed statement**: `\tanh((\tilde{k} n + \tilde{\sigma} t) / 2)`.
   - **Discrepancy**: Taking `\theta \to 0` (`\delta \to 1^-`) in `\label{dark1}` yields
     `-\tilde{\sigma} t`; with `+\tilde{\sigma} t`, the displayed function fails `IsDefocusingAL`.
   - **Counterexample & repair**: `not_isDefocusingAL_criticalRegularSolPrinted` disproves the
     printed formula for all `0 < \rho < 1` at `k_0 = \pi / 2`; `criticalRegularSol` and
     `isDefocusingAL_criticalRegularSol` formalize the repaired solution (`KMBreather.lean`).

8. **Second-order denominator `f_n^{(2)}` in the dark–KM interaction (`paper.tex:723`)**
   - **Printed statement**: `f_n^{(2)} = e^{z_1 + z_1^*} + e^{z_1 + z_2} + e^{z_1^* + z_2}` omits
     the interaction factors `a_{11}`, `a_{12}`, and `a_{12}^*`.
   - **Counterexample & repair**: `not_scalarHirotaH2_kmDarkFPrinted723` and
     `not_isDefocusingALAt_kmDarkSolPrinted723` (`KMDarkErrata.lean`); repaired by `kmDarkF2`,
     `scalarHirotaH2_kmDarkHirota`, and `isDefocusingALAt_kmDarkSol` (`KMDarkInteraction.lean`,
     `KMDarkBilinear.lean`).

9. **Third-order denominator `f_n^{(3)}` in the dark–KM interaction (`paper.tex:737`)**
   - **Printed statement**: `f_n^{(3)} = -g_n^{(3)}` retains the complex phase factor
     `e^{2 i \theta_2}`, making `f_n^{(3)}` non-real whenever `\sin(2\theta_2) \neq 0`, while its
     real part fails `H_2` and `IsDefocusingALAt`.
   - **Counterexample & repair**: `kmDarkFRawPrinted737_im_ne_zero`,
     `not_scalarHirotaH2_kmDarkFPrinted737Re`, and `not_isDefocusingALAt_kmDarkSolPrinted737Re`
     (`KMDarkErrata.lean`); repaired by `kmDarkF3` (`KMDarkInteraction.lean`,
     `KMDarkBilinear.lean`).

10. **Dark–KM regularity condition and Figure 4 parameters (`paper.tex:750, 763`)**
    - **Printed statements**: Figure 4 caption lists `k_1 = 3.1, k_2 = 1.1, \rho = 0.6, n_1 = 1.4,
      n_2 = 3, t_1 = 0, \epsilon = 1` as a regular dark–KM interaction, and `paper.tex:763` prints
      the regularity condition as `g(\rho, k_1) + |\mathrm{Re}\log a_{12}| < 1`.
    - **Discrepancy**: At those exact Figure 4 parameters, the denominator `kmDarkF` changes sign
      at site `n = 2` and vanishes in finite time; moreover `|\mathrm{Re}\log a_{12}|` omits the
      factor `1 / k_1` present in `|\Delta n_1| = |\mathrm{Re}\log a_{12}| / k_1`.
    - **Counterexamples & repair**: `exists_singularity_kmDarkSol_printedFig4`,
      `not_isDefocusingAL_kmDarkSol_printedFig4`, and `not_kmWidthG_add_abs_re_log_lt_one_erratum`;
      repaired by `kmWidthG_add_abs_deltaN1_lt_one_iff`, `isDefocusingAL_kmDarkSol_regular`,
      `kmDark_fig4_repaired_regularity`, and `kmDark_shifted_n1_regularity`
      (`KMDarkRegularity.lean`).

11. **Sign of `g_n^{(1,2)}` in the IDM dark-bright Hirota expansion (`paper.tex:980`)**
    - **Printed statement**: `g_n^{(1,2)} = +c |a|^2 e^{2 i \theta} e^{2(k n - \sigma t)}`.
    - **Discrepancy**: The bilinear system and the assembled solution at `paper.tex:994` require
      `-c |a|^2 e^{2 i \theta} e^{2(k n - \sigma t)}`.
    - **Counterexample & repair**: `not_dbHirotaG1Printed_hirota_and_idm` disproves the `+` sign
      at `\rho = 7/10, k = 2/5, l = 0, a = 1, \epsilon = 1`; repaired by `dbHirotaG1` and
      `isDefocusingIDM_dbSol` (`IDMDarkBright.lean`).

12. **Stationary anti-dark-bright exclusion set (`paper.tex:1032`)**
    - **Printed statement**: Lattice regularity on `\mathbb{Z}` for the stationary (`\sigma = 0`)
      `c < 0` solution is stated under `\xi_0 / k \in \mathbb{R} \setminus \mathbb{N}`.
    - **Discrepancy**: Because the lattice index ranges over `\mathbb{Z}`, negative integer values
      `-n \in \mathbb{Z}_{> 0}` can still produce denominator zeros; the exact condition is
      `-\xi_0 / k \notin \mathbb{Z}`.
    - **Counterexample & repair**: `stationary_antiDarkBright_nat_exclusion_counterexample` exhibits
      a singularity at `n = -2` when `\xi_0 = -2 k`; repaired by
      `isDefocusingIDM_stationary_antiDarkBright` (`IDMDarkBright.lean`).

13. **Cardano resolvent formulas for the depressed quartic (`paper.tex:1156-1157`)**
    - **Printed statements**: `u^3 = -\frac{1}{532}(72 s_0 s_2 - 2 s_2^3 - 27 s_1^2) + \sqrt{\Delta}`
      and `v^3 = \frac{1}{532}(72 s_0 s_2 - 2 s_2^3 - 27 s_1^2) - \sqrt{\Delta}`.
    - **Discrepancy**: From `u^3 - v^3 = -q` and `u^3 v^3 = -p^3 / 27` with `q = \frac{1}{216}(72
      s_0 s_2 - 2 s_2^3 - 27 s_1^2)`, the factor `1/(2 \cdot 216)` is `1/432` (not `1/532`), and
      `v^3` requires `+\sqrt{\Delta}` (not `-\sqrt{\Delta}`).
    - **Counterexamples & repair**: `not_idmCardano_printed_diff_at_zero` and
      `not_idmCardano_printed_at_neg_one`; repaired by `idmCardanoU3`, `idmCardanoV3`,
      `idmCardano_repaired_eqs`, and `idmCardano_depressedCubic_of_cube_roots`
      (`IDMCounterAlgebra.lean`).
