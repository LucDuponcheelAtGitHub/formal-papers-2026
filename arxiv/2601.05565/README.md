# On consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pengyu Sun, Cheng Zhang, and Frank Nijhoff, *On consistency around a
$3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq equation* (`arXiv:2601.05565v1`).

## Source & Attribution

- **Title**: *On consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq equation*
- **Author(s)**: Pengyu Sun, Cheng Zhang, Frank Nijhoff
- **Copyright**: Copyright © 2026 Pengyu Sun, Cheng Zhang, Frank Nijhoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05565 (`arXiv:2601.05565v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, reductions, and geometric constructions (including
Figures 1–9) across Sections 1–4 of `arXiv:2601.05565v1` (`main.tex`)
are formalized in `namespace Papers.arxiv_2601_05565` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and explicit
non-vacuity witnesses on `ℚ` for all main consistency and lattice systems (`lpKdV_3d_nonvacuous`,
`kdvQ3_3d_nonvacuous`, `absQ3_3d_nonvacuous`, `bsq3Comp_cube_nonvacuous`,
`theorem_3_8_nonvacuous`, `theorem_4_1_nonvacuous`, `pgl3ZUV_cube_nonvacuous`, and
`schwarzianBSQ9Pt_nonvacuous`). Fifteen typographical, sign, factor, and initial-value discrepancies
in `arXiv:2601.05565v1` are witnessed by explicit rational or finite-field counterexamples and
formally repaired in [Formalization Notes](#formalization-notes), with all downstream theorems established in full.
Section 5 (`Conclusion`, `main.tex:1886–1900`) consists of open-problem outlook discussion (exact
solutions via eigenfunctions, Q2/Q1$_{\delta \neq 0}$ degenerations, modified and Schwarzian BSQ
$3 \times 3 \times 3$ extensions, and $Gr(2,4)$/$Gr(3,6)$ geometry) containing no formal claims to
prove.

## Module Architecture

| Module | Sections / Figures Covered | Key Formalized Results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2601_05565/Defs.lean) | Shared lattice & algebra | 2D/3D shift operators, `IsDiagConst`, `minor3`, `3 × 3` adjugate/trace identities (`trace_adjugate_eq_det_mul_trace_inv`), and generic localization transfer (`RatPoly`, `FracPoly`, `ratLiftπ_eq_of_ratLiftι_eq`) |
| [KdVQ3.lean](Papers/arxiv_2601_05565/KdVQ3.lean) | §2.1–2.2 `(2.1)–(2.8)`, Fig. 2, Rem. 2.1 | `lpKdV` quadrilateral equation, `2 × 2` Lax compatibility, 3D consistency (`lpKdV_3d_consistency`, `lpKdV_3d_nonvacuous`), scalar spectral reduction (`kdvVecLaxSol_iff_scalarLin`), non-autonomous KdV-Q3 (`kdvQ3_3d_consistency`, `kdvQ3_3d_nonvacuous`) |
| [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean) | §1 `(1.1)`, §2.2 `(2.7)–(2.26)`, Rem. 2.2 | Autonomous KdV-Q3 `(2.11)`, ABS Q3 (`absQ3_3d_consistency`, `absQ3_3d_nonvacuous`, `kdvQ3Auto_iff_absQ3`), Schwarzian KdV (`kdv_schwarzian_of_q3_degenerate`, `kdv_schwarzian_moebius_invariant`), `GL_2` gauge derivation (`kdvGauge_to_kdvQ3`), and `(1.1)`, `(2.7)–(2.8)`, `(2.10)–(2.12)`, `(2.25)` errata counterexamples |
| [LpBSQ.lean](Papers/arxiv_2601_05565/LpBSQ.lean) | §3.1 `(3.1)–(3.13)`, Prop. 3.1, Lemma 3.2 | `3 × 3` Lax pair, zero-curvature iff (`bsqLax_compatibility_iff`), 3-component lpBSQ evolutionary equivalence (`lpBSQ3Comp3D_iff_exists_ev`), 3D cube consistency (`bsq3Comp_cube_consistency`, `bsq3Comp_cube_nonvacuous`), `(3.12)` & `(3.13)` counterexamples |
| [LpBSQNinePoint.lean](Papers/arxiv_2601_05565/LpBSQNinePoint.lean) | §1 `(1.3)`, §3.1 Rem. 3.3 & Lemma 3.4 | Discrete Gel'fand–Dikii scalar spectral problems (`bsqLaxVec_iff_scalarSpectral`), nine-point lpBSQ (`lpBSQ9Pt`), and derivation from 3-component lpBSQ (`lpBSQ9Pt2D_of_lpBSQ3Comp2D`) |
| [LpBSQCompanion.lean](Papers/arxiv_2601_05565/LpBSQCompanion.lean) | §3.2 Lemma 3.5, Rems. 3.6–3.7, Figs. 3–7 | 3D companions `C_{αβ}`, `C_{βγ}`, `C_{γα}` (`lemma_3_5`), cyclic identity (`lpBSQCompanion_cyclic_sum`), literal `C_{αβ}` sum counterexample, lattice KP `(3.21)` (`lpKPEq`), L-shaped equations `(3.22)–(3.24)` (`lpBSQLShape`), unique solvers `(3.25)` (`solvePlanarQ`, `solveCubeMode1/2/3`) |
| [LpBSQCubeFrac.lean](Papers/arxiv_2601_05565/LpBSQCubeFrac.lean) | §3.2 Theorem 3.8 (`FracPoly 15`) | Universal rational-function proof (`fracCube27_identities`) of all 6 Step-3 planar checks and all 5 Step-4 compatibility identities |
| [LpBSQCube.lean](Papers/arxiv_2601_05565/LpBSQCube.lean) | §3.2 Theorem 3.8, Figs. 8–9 | $3 \times 3 \times 3$ cube grid (`lpBSQCubeGrid`), full `27`-vertex consistency (`theorem_3_8_cube_consistency`, `theorem_3_8_nonvacuous`), `Figure 9` reduction (`fig9_valid_initial_reduction`), and `(2,0,1)/(0,2,1)` yellow-dot erratum (`fig9_yellow_erratum_counterexample`) |
| [BSQQ3.lean](Papers/arxiv_2601_05565/BSQQ3.lean) | §1 `(1.4)–(1.8)`, §4.1 `(4.1)–(4.13)` | BSQ-Q3 parameters `\eqref{sstt}`, differences `\eqref{eq:fguv}`, `3 × 3` Lax gauge derivation (`bsqGaugeLaxMat`, `(4.8)–(4.10)`, `(4.12)`, `(1.7a–d)`), and `GL_3` determinant scaling |
| [BSQQ3Properties.lean](Papers/arxiv_2601_05565/BSQQ3Properties.lean) | §4.1 `(4.14)–(4.21)` | Eigenfunction minor formulas (`gaugeU_gl3_eq_cols`, `gaugeV_gl3_eq_cols`, `gaugeZ_gl3_eq_cols`), autonomous BSQ-Q3 (`bsqQ3System_iff_auto`), internal consistency (`bsqQ3_internal_consistency_z`), and `(1.7a,b)`, `(4.14b)`, `(4.19a,b,d)`, `(4.20)–(4.21)` counterexamples |
| [BSQQ3CubeFrac.lean](Papers/arxiv_2601_05565/BSQQ3CubeFrac.lean) | §4.1 Theorem 4.1 (`FracPoly 15`) | Generic `FracPoly 15` cube consistency (`frac_bsqQ3_cube_consistency`) via gauge transport |
| [BSQQ3Consistency.lean](Papers/arxiv_2601_05565/BSQQ3Consistency.lean) | §4.1 Theorem 4.1 | 3D consistency around an elementary `(α, β, γ)` cube over any field `K` (`theorem_4_1_cube_consistency`) and rational non-vacuity (`theorem_4_1_nonvacuous`) |
| [PGL3System.lean](Papers/arxiv_2601_05565/PGL3System.lean) | §4.2 `(4.22)–(4.24)` | `δ = 0` and `r = 0` degenerations (`PGL3ZUVSystem`), `(4.22b,c)` counterexample, 3D consistency (`pgl3ZUV_cube_consistency`, `pgl3ZUV_cube_nonvacuous`), equivalence with 5-point `PGL_3` system `(4.23a,b)` (`pgl3ZUVSystem_to_5pt`, `pgl3_5pt_to_zuv`), and `PGL(3, K)` projective invariance `(4.24)` (`pgl3System5Pt_invariant`) |
| [SchwarzianBSQ.lean](Papers/arxiv_2601_05565/SchwarzianBSQ.lean) | §4.2 `(4.25)–(4.32)` | Cross-ratio equations `(4.25a,b)`, two-component `(u, z)` & `(v, z)` systems `(4.26a,b)`, `(4.31)` counterexample & repair (`schwarzian_4_31_repaired`), lattice-Schwarzian BSQ `(4.32)` (`twoCompUZ_to_schwarzianBSQ`, `twoCompVZ_to_schwarzianBSQ`), `PGL(2, K)` Möbius invariance (`isSchwarzianBSQ_moebius_invariant`), and joint witness (`schwarzianBSQ9Pt_nonvacuous`) |

Top-level umbrella module: [../arxiv-2601.05565.lean](Papers/arxiv_2601_05565/).

## Formalization Notes

This file logs typographical, sign, factor, and initial-value discrepancies identified in the
compiled LaTeX source `main.tex` (`arXiv:2601.05565v1`: Pengyu Sun,
Cheng Zhang, and Frank Nijhoff, *On consistency around a $3 \times 3\times 3$ cube and Q3 analogue
of the lattice Boussinesq equation*) during Lean 4 formalization. Each item is witnessed by an
unconditional counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the repaired formulation used to establish all downstream results in
`Papers.arxiv_2601_05565`.

### Section 1 & Section 2 (`KdV-Q3` and `GL_2` Gauge Derivation)

1. **Eq. `(1.1)` (`main.tex:220–224`)**: The ABS Q3 formula swaps $\widetilde{\chi}$ and
   $\widehat{\chi}$ in the second summands on the left-hand side (writing
   $(P - 1/P)(\chi \widetilde{\chi} + \widetilde{\chi} \widehat{\widetilde{\chi}}) - (Q - 1/Q)(\chi \widehat{\chi} + \widehat{\chi} \widehat{\widetilde{\chi}})$
   instead of pairing $\chi \widetilde{\chi} + \widehat{\chi} \widehat{\widetilde{\chi}}$ and
   $\chi \widehat{\chi} + \widetilde{\chi} \widehat{\widetilde{\chi}}$) and writes the constant
   term as $\delta/(PQ)$ instead of $\delta(P - 1/P)(Q - 1/Q)$.
   - Witnessed by `Papers.arxiv_2601_05565.literal_1_1_inconsistent_and_ineq` in
     [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean), showing the literal equation fails 3D consistency and
     differs from autonomous KdV-Q3.
   - Repaired in `Papers.arxiv_2601_05565.absQ3Quad` and proved 3D-consistent in
     `Papers.arxiv_2601_05565.absQ3_3d_consistency` and equivalent to autonomous KdV-Q3 in
     `Papers.arxiv_2601_05565.kdvQ3Auto_iff_absQ3`.

2. **Eqs. `(2.7)`–`(2.8)` (`main.tex:462–468`)**: In the non-autonomous lattice KdV-Q3
   equation, the right-hand side writes $(\alpha^2 - \beta^2)(\widetilde{u}\widehat{u} + u\widehat{\widetilde{u}} + \Delta)$
   without the face scaling factor $\frac{1}{(\alpha^2 - p^2)(\beta^2 - p^2)}$ multiplying
   $\Delta$ (compare Step 4 and the autonomous reduction).
   - Witnessed by `Papers.arxiv_2601_05565.literal_kdvQ3_3d_inconsistent` in
     [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean), proving the unscaled equation fails 3D consistency around
     a cube.
   - Repaired via `Papers.arxiv_2601_05565.kdvQ3FaceDelta` in [KdVQ3.lean](Papers/arxiv_2601_05565/KdVQ3.lean) and
     proved 3D-consistent in `Papers.arxiv_2601_05565.kdvQ3_3d_consistency`.

3. **Eqs. `(2.10)`–`(2.11)` (`main.tex:482, 486`)**: The autonomous transformation prints
   $\chi = u \frac{\mu^n \nu^m}{s^n t^m}$ and $+\frac{s t}{\mu \nu}\delta$ instead of
   $\chi = u \frac{s^n t^m}{\mu^n \nu^m}$ and $+\frac{\delta}{s t \mu \nu}$ (matching the
   face factor in `(2.7)`).
   - Witnessed by `Papers.arxiv_2601_05565.literal_2_10_2_11_counterexample` in
     [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean).
   - Repaired in `Papers.arxiv_2601_05565.kdvQ3ToAuto`, `Papers.arxiv_2601_05565.kdvQ3AutoQuad`,
     and `Papers.arxiv_2601_05565.kdvQ3_iff_kdvQ3Auto`.

4. **Eq. `(2.12)` (`main.tex:494`)**: In the degenerate $\delta = 0, q = p$ limit (lattice
   Schwarzian KdV), the right-hand side prints $\frac{\alpha^2 - p^2}{\alpha^2 - p^2}$ instead of
   $\frac{\alpha^2 - p^2}{\beta^2 - p^2}$.
   - Witnessed by `Papers.arxiv_2601_05565.literal_2_12_counterexample` in
     [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean).
   - Repaired and proved in `Papers.arxiv_2601_05565.kdv_schwarzian_of_q3_degenerate` and
     `Papers.arxiv_2601_05565.kdv_schwarzian_moebius_invariant`.

5. **Step 4 & Eq. `(2.25)` (`main.tex:568, 588`)**: The gauge derivation states
   $\delta = (\alpha^2 - p^2)(\beta^2 - p^2)$ (and $\delta = \det M (\alpha^2 - p^2)(\beta^2 - p^2)$)
   instead of $\Delta_{(\alpha,\beta)} = \frac{(p^2 - q^2)^2}{(\alpha^2 - p^2)(\beta^2 - p^2)} \det G$
   and $\delta = (p^2 - q^2)^2 \det M$.
   - Witnessed by `Papers.arxiv_2601_05565.literal_2_25_counterexample` in
     [KdVQ3Gauge.lean](Papers/arxiv_2601_05565/KdVQ3Gauge.lean).
   - Repaired and proved in `Papers.arxiv_2601_05565.kdvGauge_to_kdvQ3`.

### Section 3 (`lpBSQ` and $3 \times 3 \times 3$ Cube Consistency)

6. **Eq. `(3.12)` (`main.tex:695–697`)**: Writing
   $w \widetilde{w} - x - \widetilde{y} = \kappa_1$ and $w \widehat{w} - x - \widehat{y} = \kappa_2$
   with $\kappa_1 = \kappa_2 = \kappa$ omits the minus sign and lattice shifts appearing in `(3.9a,b)`
   ($w \widetilde{w} - x - \widetilde{y} = -\widetilde{\kappa}$,
   $w \widehat{w} - x - \widehat{y} = -\widehat{\kappa}$).
   - Witnessed by `Papers.arxiv_2601_05565.literal_3_12_counterexample` in
     [LpBSQ.lean](Papers/arxiv_2601_05565/LpBSQ.lean).
   - Repaired in `Papers.arxiv_2601_05565.LpBSQ3CompEv2D` and
     `Papers.arxiv_2601_05565.lpBSQ3Comp2D_iff_exists_ev`.

7. **Eq. `(3.13)` / `\eqref{eq:thbwxy}` (`main.tex:703`)**: The evolutionary update for
   $\widehat{\widetilde{y}}$ prints $-\widetilde{\kappa}$ instead of $+\widehat{\widetilde{\kappa}}$.
   - Witnessed by `Papers.arxiv_2601_05565.literal_3_13_counterexample` and
     `Papers.arxiv_2601_05565.literal_3_13_nonconst_counterexample` in
     [LpBSQ.lean](Papers/arxiv_2601_05565/LpBSQ.lean).
   - Repaired in `Papers.arxiv_2601_05565.lpBSQ3CompStep` and proved equivalent in
     `Papers.arxiv_2601_05565.lpBSQ3Comp2D_iff_exists_ev` and
     `Papers.arxiv_2601_05565.bsq3Comp_cube_consistency`.

8. **Remark 3.6 (`main.tex:1034, 1037, 1353`)**: The cyclic companion identity prints
   $C_{\alpha\beta}(w) + C_{\beta\gamma}(w) + C_{\alpha\beta}(w) = 0$ (duplicating
   $C_{\alpha\beta}(w)$ in place of $C_{\gamma\alpha}(w)$), and similarly repeats $C_{\alpha\beta}$
   when enumerating the three companions at lines 1034 and 1353.
   - Witnessed by `Papers.arxiv_2601_05565.literal_C_ab_sum_counterexample` in
     [LpBSQCompanion.lean](Papers/arxiv_2601_05565/LpBSQCompanion.lean).
   - Repaired and proved in `Papers.arxiv_2601_05565.lpBSQCompanion_cyclic_sum` and
     `Papers.arxiv_2601_05565.lpBSQCompanion_third_of_two`.

9. **Figure 9 (`main.tex:1590, 1594, 1607`)**: Lists four yellow initial-value vertices
   $\{(2,0,1), (0,2,1), (1,0,2), (0,1,2)\}$ as interchangeable choices complementing the $10$ black
   and $1$ of $2$ red vertices; however, $(2,0,1)$ and $(0,2,1)$ lie on the $\ell = 1$ slice and
   are already uniquely fixed by the $10$ black and $1$ red vertices via the $\ell \le 1$ companion
   and planar equations, leaving the $\ell = 2$ slice undetermined. Assigning any one of the two
   slice-2 yellow vertices $(1,0,2)$ or $(0,1,2)$ cleanly determines the full $27$-vertex grid.
   - Witnessed by `Papers.arxiv_2601_05565.fig9_yellow_erratum_counterexample` in
     [LpBSQCube.lean](Papers/arxiv_2601_05565/LpBSQCube.lean).
   - Repaired in `Papers.arxiv_2601_05565.fig9ToStep0` and
     `Papers.arxiv_2601_05565.fig9_valid_initial_reduction`.

### Section 4.1 (`BSQ-Q3` System, Eigenfunctions, Autonomous Form, and `(4.20)–(4.21)`)

10. **Eqs. `(1.7a,b)` (`main.tex:318–324`)**: In `(1.7a)`, the linear $z$-numerator prints
    $+r(\widehat{v} - \widetilde{v})$ instead of $-r(\widehat{v} - \widetilde{v})$ and the
    $\Delta$-term prints $+\rho r^2 \Delta$ instead of $-\rho r^2 \Delta$. In `(1.7b)`, the
    $\Delta$-term in the $z$-coefficient prints $+\rho r^2 \Delta$ instead of $-\rho r^2 \Delta$.
    - Witnessed by `Papers.arxiv_2601_05565.literal_1_7ab_inconsistent` in
      [BSQQ3Properties.lean](Papers/arxiv_2601_05565/BSQQ3Properties.lean).
    - Repaired in `Papers.arxiv_2601_05565.bsqQ3StepU` and `Papers.arxiv_2601_05565.bsqQ3StepV`
      in [BSQQ3.lean](Papers/arxiv_2601_05565/BSQQ3.lean), derived from the $3 \times 3$ gauge matrix and proved
      3D-consistent in [BSQQ3Consistency.lean](Papers/arxiv_2601_05565/BSQQ3Consistency.lean).

11. **Eq. `(4.14b)` (`main.tex:1729–1735`)**: In the eigenfunction formula for $v$, the printed
    sum writes $(-1)^{1+j} (M^{1j} |\Phi_p^j\,\Phi_q^2\,\Phi_q^3| + M^{2j} |\Phi_p^j\,\Phi_q^3\,\Phi_q^1| + M^{3j} |\Phi_p^j\,\Phi_q^1\,\Phi_q^2|)$,
    omitting the alternating factor $(-1)^{1+i}$ inside the three $i$-terms (equivalently placing
    the cyclic minor indices in column $1,2,3$ without alternating signs on the $(1,j)$-cofactor
    expansion of $M$).
    - Witnessed by `Papers.arxiv_2601_05565.gaugeV_gl3_literal_counterexample` in
      [BSQQ3Properties.lean](Papers/arxiv_2601_05565/BSQQ3Properties.lean).
    - Repaired and proved in `Papers.arxiv_2601_05565.gaugeV_gl3_eq_cols`.

12. **Eqs. `(4.19a,b,d)` (`main.tex:1759–1761, 1763, 1775`)**: In the autonomous BSQ-Q3 system:
    (i) `(4.19a)` swaps $s^2 \tau^2 \widetilde{\xi} - \sigma^2 t^2 \widehat{\xi}$ for
    $\sigma^2 t^2 \widetilde{\xi} - s^2 \tau^2 \widehat{\xi}$ (and signs $+\rho r \delta$ instead of
    $-\rho r \delta$); (ii) `(4.19b)` prints $+\rho r \delta$ instead of $-\rho r \delta$ in its
    $\zeta$-numerator; and (iii) `(4.19d)` duplicates the right-hand side of `(4.19c)` in $\mathfrak{f}_u, \mathfrak{f}_v$
    instead of using $\mathfrak{g}_u, \mathfrak{g}_v$.
    - Witnessed by `Papers.arxiv_2601_05565.literal_4_19abd_counterexample` in
      [BSQQ3Properties.lean](Papers/arxiv_2601_05565/BSQQ3Properties.lean).
    - Repaired in `Papers.arxiv_2601_05565.BSQQ3AutoSystem` and proved equivalent to the
      non-autonomous system in `Papers.arxiv_2601_05565.bsqQ3System_iff_auto`.

13. **Eqs. `(4.20)–(4.21)` / `\eqref{eq:thzz}` (`main.tex:1780–1789`)**: In the evolutionary
    equation for $\widehat{\widetilde{z}}$: (i) the numerator adds $+E_1$ instead of subtracting
    $-E_1$, while `(4.21)` prints $E_1 = (r(\sigma g_u - \tau f_u)(f_u - g_u) + r^2 \rho (g_v - f_v) \delta \Delta$
    using first powers $\sigma, \tau$ instead of $\sigma^3, \tau^3$, omitting a closing parenthesis
    before $\Delta$ (so $\Delta$ fails to multiply $r(\sigma^3 g_u - \tau^3 f_u)(f_u - g_u)$), and
    inserting a stray factor $\delta$ (already absorbed into $\Delta = \Lambda^3 \delta$), in place
    of $-(r(\sigma^3 g_u - \tau^3 f_u)(f_u - g_u) + r^2 \rho (g_v - f_v))\Delta$; (ii) the
    denominator prints $+r^2 \rho (g_u - f_u) \delta \Delta$ instead of $-r^2 \rho (g_u - f_u) \Delta$;
    and (iii) $E_2$ prints $+ r s^3 t^3 (\widehat{v} - \widetilde{v})(f_v - g_v)$ instead of
    $- r s^3 t^3 (\widehat{v} - \widetilde{v})(f_v - g_v)$.
    - Witnessed over `ZMod 31` (with genuine cube roots $\sigma^3 = q^3 - \alpha^3$,
      $\tau^3 = q^3 - \beta^3$, $\delta \notin \{0, 1\}$, $\Delta \neq 0$, and all step/side
      denominators nonzero) by `Papers.arxiv_2601_05565.literal_4_20_4_21_counterexample` in
      [BSQQ3Properties.lean](Papers/arxiv_2601_05565/BSQQ3Properties.lean).
    - Repaired in `Papers.arxiv_2601_05565.bsqQ3StepZ` and proved internally consistent
      ($\widetilde{\widehat{z}} = \widehat{\widetilde{z}}$) in
      `Papers.arxiv_2601_05565.bsqQ3_internal_consistency_z` and 3D-consistent in
      `Papers.arxiv_2601_05565.theorem_4_1_cube_consistency`.

### Section 4.2 (`PGL_3`-Invariant System and Lattice-Schwarzian BSQ)

14. **Eqs. `(4.22b,c)` (`main.tex:1811–1812`)**: In the $r = 0$ degeneration for $\widehat{\widetilde{u}}$
    and $\widehat{\widetilde{v}}$, the printed denominators write $-(\beta^3 - p^3)(z)$ in `(4.22b)`
    and $(\alpha^3 - p^3)(z)$ in `(4.22c)`, omitting the factors $(\widehat{v} - v + \widehat{u}z - uz)$
    and $(\widetilde{v} - v + \widetilde{u}z - uz)$ multiplying $z$ inside the parentheses.
    - Witnessed by `Papers.arxiv_2601_05565.literal_4_22bc_counterexample` in
      [PGL3System.lean](Papers/arxiv_2601_05565/PGL3System.lean).
    - Repaired in `Papers.arxiv_2601_05565.pgl3ZUVDen`, `Papers.arxiv_2601_05565.pgl3ZUVStepU`,
      and `Papers.arxiv_2601_05565.pgl3ZUVStepV`, and proved both internally consistent,
      3D-consistent (`pgl3ZUV_cube_consistency`), and equivalent to the $PGL_3$-invariant
      five-point system (`pgl3ZUVSystem_to_5pt`, `pgl3_5pt_to_zuv`).

15. **Eq. `(4.31)` (`main.tex:1877`)**: The printed identity omits the cross-ratio factor
    $\widehat{\Gamma}(u)$ multiplying $\frac{\widetilde{\mathbf{s}}}{\widehat{\mathbf{z}}} \frac{\beta^3 - p^3}{\alpha^3 - p^3} \cdots$
    on the right-hand side.
    - Witnessed by `Papers.arxiv_2601_05565.literal_4_31_counterexample` in
      [SchwarzianBSQ.lean](Papers/arxiv_2601_05565/SchwarzianBSQ.lean).
    - Repaired in `Papers.arxiv_2601_05565.schwarzian_4_31_repaired` and used to derive the
      nine-point lattice-Schwarzian BSQ equation `(4.32)` in
      `Papers.arxiv_2601_05565.twoCompUZ_to_schwarzianBSQ` and
      `Papers.arxiv_2601_05565.twoCompVZ_to_schwarzianBSQ`.
