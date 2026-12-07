# Formalization of *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`, 2026-02-12), implemented in `namespace Papers.arxiv_2602_12434` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern compiled LaTeX source in the source archive (`arXiv:2602.12434v1`, 2026-02-12). Each discrepancy is accompanied by a compiling counterexample witness and a sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2602_12434`.

---

### 1. Pitchfork Feedforward Networks (Sections 3.2–3.4, Appendix A, `cubic_poly.tex`)

1. **Scaled critical equation factor (`main.tex:278`)**
   - **Preprint statement**: Dividing `2(μ + ε)^{3/2} = 3√3 λ μ^{1/2}` by `λ^{3/2}` yields `3(μ̃ + ε̃)^{3/2} = 3√3 μ̃^{1/2}`.
   - **Clarification & repair**: The leading coefficient on the left-hand side remains `2`, not `3` (`pitchforkCriticalEq_div_lam_iff`).
   - **Counterexample**: `Papers.arxiv_2602_12434.pitchforkCriticalEq_typo_counterexample` (`BackgroundAndPitchforkSystem.lean`) shows `(μ, ε, λ) = (1/2, 1, 1)` satisfies `pitchforkCriticalEq (1/2) 1 1` while the printed equation with `3` fails.

2. **Complete parameter regime for four sinks (Section 3.3, `main.tex:305, 324`)**
   - **Preprint statement**: Line 305 states that four sinks exist if `0 < ε < λ` and `0 < μ < μ₁*(ε)` and "Otherwise, system (5) has two sinks"; line 324 states that for `ε > λ`, "the system has two sinks at any positive `μ`".
   - **Clarification & repair**: For `μ > 0` and `λ > 0`, `pitchforkTwoCellField` has exactly four distinct locally asymptotically stable equilibria if and only if `0 < μ + ε` and `3√3 λ μ^{1/2} < 2(μ + ε)^{3/2}` (`pitchforkTwoCell_four_sinks_of_gt_critical`, `pitchforkTwoCell_sink_dichotomy`, `pitchforkTwoCell_regime_*`). In particular, four sinks also occur for `0 < ε < λ` with `μ > μ₂*(ε)`, for `ε = λ` with `μ ≠ λ/2`, for all `μ > 0` when `ε > λ`, for `ε = 0` with `μ > (3√3/2)λ`, and for `ε < 0` with `μ > μ*(ε)`.
   - **Counterexamples**: `pitchforkTwoCell_line305_witness_eps_between`, `pitchforkTwoCell_line324_witness_eps_gt_lam`, `pitchforkTwoCell_line305_witness_eps_zero`, `pitchforkTwoCell_line305_witness_eps_neg` (`PitchforkSinkClassification.lean`).

3. **Three-cell macroscopic jump threshold missing `- μ₀` (Eq. (11), `main.tex:364`)**
   - **Preprint statement**: Requiring `μ₁*(ε) < μ₀` (with `0 < μ₀ < λ/2` and `0 < ε < λ`) is written as `ε < 3 μ₀^{1/3} λ^{2/3} / 4^{1/3}`.
   - **Clarification & repair**: Subtracting `μ₀` from the right-hand side gives the exact necessary and sufficient condition `ε < 3 μ₀^{1/3} λ^{2/3} / 4^{1/3} - μ₀` (`pitchforkThreeCell_macroscopic_jump_threshold_iff`).
   - **Counterexample**: `pitchforkThreeCell_epsilon_choice_counterexample` (`PitchforkJumpAndSingularity.lean`) exhibits `(λ, μ₀, ε) = (1, 1/8, 9/10)` satisfying `ε < 3 μ₀^{1/3} λ^{2/3} / 4^{1/3}` with no critical root `μ₁* ≤ μ₀`.

4. **Lower bound on `φ₁(μ)` for `ε = 0` (Appendix A, `main.tex:1267`)**
   - **Preprint statement**: For `0 < μ < (3√3/2)λ`, the positive magnitude `φ₁(μ)` of the unique root of `p₊` satisfies `φ₁(μ) > μ / 3`.
   - **Clarification & repair**: The sharp universal lower bound is `φ₁(μ) > √μ` (hence `φ₁(μ) > √(μ / 3)`), proved in `pitchforkZeroEps_phi1_gt_sqrt`. The printed bound `μ / 3` fails for sufficiently large `μ, λ` with `μ < (3√3/2)λ`.
   - **Counterexample**: `pitchforkZeroEps_phi1_typo_counterexample` (`PitchforkJumpAndSingularity.lean`) at `λ = 1000`, `μ = 100`, where `φ₁(100) < 25 < 100 / 3 = μ / 3`.

5. **Small-`μ` remainder order for `y*_{0,1}` (Appendix A, `main.tex:1297`)**
   - **Preprint statement**: For fixed `ε > 0, λ > 0`, the three roots of `p₊` satisfy `y*_{0,1} = ±√ε - λ√μ/(2ε) + O(μ^{3/2})` as `μ → 0⁺` (alongside `y*₂ = λ√μ/ε + O(μ^{3/2})`).
   - **Clarification & repair**: While `y*₂(μ) - λ√μ/ε = O(μ^{3/2})` holds (`pitchforkSmallMu_y2_isBigO`), the outer branches `y*_{0,1}(μ)` have a linear `O(μ)` remainder `±(4ε² - 3λ²)/(8 ε^{5/2}) · μ` whenever `4ε² ≠ 3λ²`.
   - **Counterexample**: `pitchforkSmallMu_y0_order_counterexample` (`PitchforkJumpAndSingularity.lean`) constructs an actual root branch `y₀(μ) → 1` at `ε = 1, λ = 1` where `(y₀(μ) - (1 - √μ/2)) / μ → 1/8 ≠ 0`, giving a counterexample to `O(μ^{3/2})`.

6. **Sign of `±φ₃(μ)` at `x = √μ` (Appendix A, `main.tex:1306`)**
   - **Preprint statement**: In the three-root regime, the four stable nodes are listed as `(x = √μ, y = -φ₁(μ))`, `(x = √μ, y = -φ₃(μ))`, `(x = -√μ, y = φ₁(μ))`, and `(x = -√μ, y = -φ₃(μ))`.
   - **Clarification & repair**: Since `p₊(-φ₃) = -2λ√μ < 0` for any root `φ₃` of `p₊`, `(√μ, -φ₃)` is not an equilibrium; the fourth sink at `x = √μ` is `(√μ, +φ₃)` (`pitchforkPosCubic_eval_neg_of_root`, `pitchforkLine1306_largest_root_pos_las`).
   - **Counterexample**: `pitchforkLine1306_typo_witness` (`PitchforkSinkClassification.lean`) at `(μ, ε, λ) = (1/16, 5/6, 1)` with `φ₃ = 3/4`.

7. **Caption inequality in the Appendix A cubic-roots figure (`Figures/TikzFigures/cubic_poly.tex:74`)**
   - **Preprint statement**: Panel `(c)` (`λ = 1, ε = 0.8, μ = 1.5`) is described as "Three roots at `μ < μ₂*(ε)`".
   - **Clarification & repair**: At `(λ, ε, μ) = (1, 4/5, 3/2)`, `μ₂*(ε) < μ` (`not (μ < μ₂*(ε))`), placing panel `(c)` in the supercritical three-root regime `μ > μ₂*(ε)`.
   - **Counterexample / benchmarks**: `pitchforkCubicPoly_caption_case_a`, `pitchforkCubicPoly_caption_case_b`, and `pitchforkCubicPoly_caption_case_c` (`PitchforkSinkClassification.lean`).

---

### 2. Stuart–Landau Network with Frequency Inhomogeneity (Section 4.1, Appendix B)

8. **Coupling sign reversal `λ ↦ -λ` (Section 4.1.1, `main.tex:494`)**
   - **Preprint statement**: "Making `λ < 0` has the same effect as multiplying `u` by the factor of `e^{iπ/2}`."
   - **Clarification & repair**: Replacing `λ` by `-λ` negates the constant `-λ√μ` in Eq. (19), matching `u ↦ -u = e^{iπ} u`; multiplying `u` by `i = e^{iπ/2}` fails to conjugate the field whenever `μ > 0` and `λ ≠ 0`.
   - **Witness**: `stuartLandauFreqCoRotField_neg_lam` (`StuartLandauFrequency.lean`).

9. **Central cap `|σ̃| ≤ 1` in Proposition 1, item 4 (Section 4.1.2, `main.tex:601`)**
   - **Preprint statement**: "Two asymptotically stable equilibria exist in the two subregions lying inside this ellipse [`μ̃²/8 + σ̃²/2 = 1`] and above the curve (31)."
   - **Clarification & repair**: Inside `μ̃²/8 + σ̃²/2 < 1` and above Eq. (31), the central cap `|σ̃| ≤ 1` has only ONE locally asymptotically stable equilibrium (together with one saddle and one source with `|v₁|² < 1/3`). Two locally asymptotically stable equilibria exist precisely in the two subregions satisfying `|σ̃| > 1 ∧ μ̃²/8 + σ̃²/2 < 1` (`stuartLandauFreq_three_equilibria_subregions`).
   - **Counterexample**: `stuartLandauFreq_prop1_4_centralCap_counterexample` (`StuartLandauFrequencyPhaseDiagram.lean`) at `(σ̃, μ̃) = (0, 11/4)`.

---

### 3. Stuart–Landau Network with Excitation and Frequency Inhomogeneities (Section 4.2)

10. **Minor semiaxis direction of Eq. (39) (Section 4.2.1, `main.tex:796`)**
    - **Preprint statement**: Describes Eq. (39) as having "major semiaxis `|v|^{-1}` in the direction of `σ̃` and minor semiaxis `(1+|v|²)^{-1}|v|^{-1}` in the direction of `σ̃`."
    - **Clarification**: By Eq. (39), `(1 + |v|²)^{-1} |v|^{-1}` is the minor semiaxis in the `μ̃`-direction (`r_μ̃ < r_σ̃` verified in `stuartLandauExcitNeg_unique_eq`, `StuartLandauExcitationFrequency.lean`).

11. **Origin exclusion in Proposition 2, item 3 (Section 4.2.1, `main.tex:828`)**
    - **Preprint statement**: States Eq. (41) "has a unique equilibrium solution at any `μ̃` and `σ̃`."
    - **Clarification**: Under the standing Proposition 2 assumptions `μ > 0, λ > 0`, one automatically has `μ̃ = μ / λ > 0`, for which uniqueness holds (`stuartLandauExcitZero_unique_eq`). At `(μ̃, σ̃) = (0, 0)`, Eq. (41) reduces to `v̇ = -1` and has no equilibrium (`not_exists_eq_stuartLandauExcitZero_zero_zero`, `StuartLandauExcitationFrequency.lean`).

---

### 4. Stuart–Landau Network with Cubic Imaginary Term (Sections 4.3–4.5, `BH.tex`)

12. **Nonpositive effective excitation `μ + ε ≤ 0` with `γ ≠ 0` (Section 4.3, `main.tex:912`)**
    - **Preprint statement**: States that `μ + ε ≤ 0` "can be analyzed using the same variable changes as those used for this case when `γ = 0`" (for which Proposition 2, items 2–3 yield a unique, globally stable equilibrium).
    - **Clarification & repair**: For `μ + ε ≤ 0`, uniqueness and negative trace with `det J ≥ 0` hold throughout `|γ| ≤ √3` (with `det J > 0` and local asymptotic stability whenever `μ + ε < 0 ∧ |γ| ≤ √3` or `μ + ε = 0 ∧ |γ| < √3`, `stuartLandauCubic_coRot_nonpos_unique_stable_of_abs_gamma_le_sqrt_three`), whereas when `|γ| > √3` multiple equilibria and unstable saddles (`det J < 0`) appear.
    - **Counterexample**: `stuartLandauCubic_coRot_nonpos_gt_sqrt_three_saddle_counterexample` (`StuartLandauCubicAmplitudeScaling.lean`) exhibits both `μ + ε < 0` at `(1, 8, -3/2, √73/2, 4)` and `μ + ε = 0` at `(1, 4, -1, √5, 2)`.

13. **Missing exponent on `γ` in the ellipse matrix `M(|v|², γ)` (Section 4.3, `main.tex:944`)**
    - **Preprint statement**: The `(2, 2)` entry of `M(|v|², γ)` is printed as `(1 - |v|²)² |v|² + γ |v|⁶`.
    - **Clarification & repair**: Completing `(σ̃ - μ̃ γ |v|²)² |v|²` yields `(1 - |v|²)² |v|² + γ² |v|⁶`, making `M(x, γ)` positive definite for all `x > 0, x ≠ 1` (`stuartLandauCubicEllipseMatrix`, `stuartLandauCubicEllipseMatrix_quadForm`, `stuartLandauCubicEllipseMatrix_posDef`).
    - **Counterexample**: `stuartLandauCubicEllipseMatrix_typo_counterexample` (`StuartLandauCubic.lean`) shows the printed `(2, 2)` entry gives quadratic form `-1 ≠ 1` at equilibrium `(μ̃, σ̃, γ) = (1, 0, -1), p = (0, -1)` and determinant `-28 < 0` at `(x, γ) = (2, -1)`.

14. **Missing exponent on `γ` in the trace-zero ellipse (Section 4.3, `main.tex:967`)**
    - **Preprint statement**: Prints `(μ̃²/8)(1 + γ) - (γ/2) σ̃ μ̃ + σ̃²/2 = 1`.
    - **Clarification & repair**: The true trace-zero ellipse (`|v|² = 1/2`) is `(μ̃²/8)(1 + γ²) - (γ/2) σ̃ μ̃ + σ̃²/2 = 1` (`stuartLandauCubicTraceZero_ellipse_iff`).
    - **Counterexample**: `stuartLandauCubicTraceZero_ellipse_typo_counterexample` (`StuartLandauCubic.lean`) at `(μ̃, σ̃, γ) = (2, 3, 2)` and `p = (1/2, -1/2)`.

15. **Hysteresis `-` branch at `γ > √3` (`main.tex:1096` & `Figures/TikzFigures/BH.tex:15-16,154-166`)**
    - **Preprint statement**: States that at `γ > √3`, "the `𝓗`-slices with the `'-'` sign in front of `(1/√3)γ` disappear."
    - **Clarification & repair**: On the restricted plotting half-space `0 ≤ μ + ε` (`domain=-0.2:1.5` at `μ = 0.2` in `BH.tex`), only the `+` branch remains (`stuartLandauCubic_hysteresis_nonneg_sum_of_gt_sqrt_three_iff`). Over unrestricted `ε ∈ ℝ`, however, `stuartLandauHysteresisMinus` remains a valid real hysteresis locus (`G = G_x = G_{xx} = 0`, `|u|² > 0`) lying in `μ + ε < 0`.
    - **Counterexample**: `stuartLandauCubic_hysteresis_gt_sqrt3_counterexample` (`StuartLandauCubicSingularitySlices.lean`) at `(μ, γ, λ) = (1/5, 10, 1)`.

16. **Closed boundary & open-strip triple roots in the phase-locked strip (Section 4.5, item 2, `main.tex:1152`)**
    - **Preprint statement**: Asserts phase-locked attractors exist throughout the closed strip `|σ - γ(μ + ε)| ≤ λ √(μ / (μ + ε))`.
    - **Clarification & repair**: On the boundary `|σ - γ(μ + ε)| = λ √(μ / (μ + ε))`, equilibria can lose Lyapunov stability. Even on the open strip `<`, hyperbolicity (`det J > 0`) holds everywhere for `|γ| ≤ 1/√3` and `|γ| ≥ √3` (`stuartLandauCubic_openStrip_las_of_gamma`, `stuartLandauCubicCoRot_openStrip_las_of_gamma`), while for `1/√3 < |γ| < √3` an isolated triple-root cusp point `x_c > 1` with `det J = 0` can lie inside the open strip (`stuartLandauCubic_openStrip_eq_and_tripleRoot`).
    - **Counterexamples**: `stuartLandauCubic_closedStrip_counterexample` at `(μ̃, σ̃, γ) = (2, 3/2, 1/4)` (boundary failure) and `stuartLandauCubic_openStrip_cusp_witness` at `γ = 1` (`StuartLandauCubicStrip.lean`).

17. **Inverted ratio in the asymptotic phase-locked range (Section 4.5, item 2, `main.tex:1157`)**
    - **Preprint statement**: As `μ + ε → 0⁺`, writes the phase-locked interval as `|σ| < λ √((μ + ε) / μ) √2`.
    - **Clarification & repair**: The square-root ratio is inverted: the true asymptotic detuning interval as `s := μ + ε → 0⁺` (for all `γ ∈ ℝ`) is `|σ| < λ √(μ / (μ + ε)) √2`, tending to `+∞` rather than `0` (`stuartLandauFreq_phaseLocked_range_asymptotic`, `stuartLandauCubic_phaseLocked_range_asymptotic`).
    - **Counterexample**: `stuartLandauCubic_phaseLocked_range_erratum_witness` (`StuartLandauResponsePhaseRange.lean`) shows `(μ, ε, λ, γ, σ) = (1, -3/4, 1, 0, 1)` exceeds the printed bound `√2/2` yet still admits a locally asymptotically stable equilibrium, and proves the limit dichotomy as `s → 0⁺`.

18. **Exponent on `(1 + γ²)` in small-`μ` amplitude growth (`main.tex:1161`, Section 4.5, item 3)**
    - **Preprint statement**: At `σ = 0` (and `ε = 0`) for small `μ`, states `|u| ≈ λ^{1/3} μ^{1/6} (1 + γ²)^{-1/3}`.
    - **Clarification & repair**: Balancing `(1 + γ²) |u|⁶ ≈ λ² μ` gives `|u| ~ λ^{1/3} μ^{1/6} (1 + γ²)^{-1/6}` (exponent `-1/6`, not `-1/3`); dividing `‖u μ‖` by `λ^{1/3} μ^{1/6} (1 + γ²)^{-1/3}` converges to `(1 + γ²)^{1/6} > 1` whenever `γ ≠ 0`.
    - **Verification**: `tendsto_stuartLandauCubic_zero_sigma_zero_eps_scaling` (`StuartLandauCubicAmplitudeScaling.lean`).

19. **Nonzero-`σ` amplitude upper bound (`main.tex:1162`, Section 4.5, item 3)**
    - **Preprint statement**: States "If `σ ≠ 0`, then `|u| ≤ (λ² / σ²) √μ`."
    - **Clarification & repair**: From `((μ + ε - |u|²)² + (σ - γ |u|²)²) |u|² = λ² μ`, the universal `γ = 0` bound is `|u| ≤ (|λ| / |σ|) √μ`, whereas `|u| ≤ (λ² / σ²) √μ` requires `γ = 0` and `μ ≤ |u|²` (`stuartLandauCubic_zero_gamma_sigma_nonzero_bound`).
    - **Counterexamples**: `stuartLandauCubic_line1162_sigma_bound_counterexamples` (`StuartLandauCubicAmplitudeScaling.lean`) provides counterexamples at `(μ, ε, λ, γ, σ) = (1, 0, 1, 0, 10)`, on small-`μ` branches at `(ε, λ, γ, σ) = (0, 1, 0, 2)`, and at `(1, 0, 1, 10, 10)` (`γ ≠ 0`).

20. **Additional hypotheses in `ε < 0` vs `ε > 0` comparisons (`main.tex:1165–1166`, Section 4.5, item 4)**
    - **Preprint statement**: States unconditionally that for `ε < 0` the periodic solution is asymptotically stable and has smaller amplitude than at `ε = 0`, and for `ε > 0` larger amplitude than at `ε = 0`.
    - **Clarification & repair**: With `γ = 0`, amplitude decrease `‖u_ε‖ < ‖u₀‖` holds when `μ ≤ ‖u₀‖²` (always realized for `|σ| ≤ |λ|`), and for `ε > 0` a branch with `‖u₀‖ < ‖u_ε‖` exists when `μ + ε/2 < ‖u₀‖²` (`stuartLandauCubic_eps_neg_amp_lt_zero`, `stuartLandauCubic_eps_pos_amp_gt_zero_and_small_mu`). Without those preconditions (or when `γ ≠ 0`), all three unrestricted claims admit counterexamples.
    - **Counterexamples**: `stuartLandauCubic_item4_unrestricted_counterexamples` (`StuartLandauCubicAmplitudeScaling.lean`) exhibits an unstable `ε < 0` equilibrium at `(1, 1, -1/2, 1/4, 0)`, an `ε < 0` amplitude increase at `(2, 2, -1, 1, 0)`, and a `γ ≠ 0, ε > 0` amplitude decrease at `(1/100, 1/2, 1/5, 1, 1)`.

## Source & Attribution

- **Title**: *Effects of Heterogeneity in Two-Cell Feedforward Networks*
- **Author(s)**: Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo
- **Copyright**: Copyright © 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12434 (`arXiv:2602.12434v1`, published 2026-02-12); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers/arxiv_2602_12434/` is proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — without external theorem axioms or conjecture axioms.
- **Canonical ODE Infrastructure**: Reuses `Mathlib` real/complex analysis and `PaperLib` dynamical-systems foundations (`PaperLib.Analysis.ODE.PlanarEquilibrium`, `PaperLib.Analysis.ODE.AutonomousFlow`, `PaperLib.Analysis.ODE.PlanarSource`, `PaperLib.Analysis.ODE.LyapunovComparison`), including `ODE.IsLyapunovStable`, `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`, `ODE.IsGlobalForwardODESol`, `ODE.IsPositivelyInvariant`, `ODE.planar_hopf_eigenvalue_crossing`, and `ODE.planar_hopf_stability_switch`.
- **Mathematical Coverage**: Covers all analytical definitions, ODE reductions, equilibrium/root classifications, Jacobian determinant/trace formulas, Hopf and saddle-node bifurcation crossings, singularity theory normal forms and loci, asymptotic amplitude scalings, and exact algebraic formulas from the compiled TikZ figures (`Figures/TikzFigures/{BH,cubic_poly,WitchOfAgnesi,system2_mu_cubic}.tex`) across Sections 2, 3.1–3.4, 4.1–4.5, and Appendices A–D. Numerical continuation runs and qualitative quiver/trajectory plots (such as XPPAUT diagrams in Section 4.2.2) are not simulated numerically; instead, their exact equilibria, bifurcation conditions, stability transitions, parameter paths, and concrete parameter witnesses are formally proved.
- **Formalization notes**: Several typographical and missing-hypothesis discrepancies in `arXiv:2602.12434v1` were identified during formalization; each has a compiling counterexample witness and a sharp amended theorem in Lean 4, documented collegially in [Formalization Notes](#formalization-notes).

## Module Map

Root barrel module: [Papers/arxiv_2602_12434.lean](Papers/arxiv_2602_12434/)

1. [BackgroundAndPitchforkSystem.lean](Papers/arxiv_2602_12434/BackgroundAndPitchforkSystem.lean) — Section 2.1 three-cell Hopf signal amplification (`threeCellHopfField`, `threeCellHopfFieldNoSelf`, `tendsto_cellTwo_norm_div_rpow_of_threeCellHopfFieldNoSelf`), Section 2.2 array factor & broadside radiation field (`arrayFactor`, `radiationField`), Section 3.1 two-cell pitchfork network global ODE well-posedness and trapping boxes (`pitchforkTwoCellField`, `existsUnique_globalForwardODESol_pitchforkTwoCellField`, `isPositivelyInvariant_pitchforkTrapBox`), and Section 3.2/Appendix A cubic equilibrium polynomials, critical curve `pitchforkCriticalEq`, root-count theorems, Jacobian, and scaled-equation formalization note (`pitchforkCriticalEq_typo_counterexample`).
2. [PitchforkJumpAndSingularity.lean](Papers/arxiv_2602_12434/PitchforkJumpAndSingularity.lean) — Appendix A critical curve Viète roots and small-`μ` asymptotics (`pitchforkCritical_viete_roots`, `pitchforkZeroEps_phi1_gt_sqrt`, `pitchforkSmallMu_y2_isBigO`), Section 3.3 jump response and three-cell upgrade (`pitchforkThreeCellField`, `pitchforkThreeCell_macroscopic_jump_threshold_iff`), Section 3.4 singularity unfolding (`pitchforkCellTwoGerm`, `pitchforkCellTwoUnfolding`, `pitchforkBifLocus_iff_criticalEq`), and formalization notes witnesses (`pitchforkThreeCell_epsilon_choice_counterexample`, `pitchforkZeroEps_phi1_typo_counterexample`, `pitchforkSmallMu_y0_order_counterexample`).
3. [PitchforkSinkClassification.lean](Papers/arxiv_2602_12434/PitchforkSinkClassification.lean) — Complete global sink/saddle/source dichotomy for `pitchforkTwoCellField` (`pitchforkTwoCell_sink_dichotomy`, `pitchforkTwoCell_four_sinks_of_gt_critical`), verification of all five Appendix A parameter regimes (`pitchforkTwoCell_regime_*`), and formalization notes witnesses for lines 305, 324, 1306, and `Figures/TikzFigures/cubic_poly.tex:74` (`pitchforkTwoCell_line305_witness_*`, `pitchforkTwoCell_line324_witness_eps_gt_lam`, `pitchforkLine1306_typo_witness`, `pitchforkCubicPoly_caption_case_{a,b,c}`).
4. [StuartLandauFrequency.lean](Papers/arxiv_2602_12434/StuartLandauFrequency.lean) — Section 4.1.1–4.1.2 & Appendix B co-rotating reduction (`stuartLandauFreqFullField`, `stuartLandauFreqCoRotField`, `stuartLandauFreqPlanarField`), `λ ↦ -λ` symmetry formalization note (`stuartLandauFreqCoRotField_neg_lam`), Witch of Agnesi (`witchOfAgnesi`), semi-axes, Jacobian, trace-zero ellipse, and local stability/instability lemmas.
5. [StuartLandauFrequencyBifurcations.lean](Papers/arxiv_2602_12434/StuartLandauFrequencyBifurcations.lean) — Proposition 1 (items 1–2), the Remark (items 1–3), Witch of Agnesi root-count structure (`witchRoots_three_in_Ioo_witness`, `stuartLandauFreq_unique_large_eq_stable`, `tendsto_stuartLandauFreq_zero_sigma_blowup`), bifurcation cubic (`stuartLandauFreqCritCubic`), and parametric fold curve (`stuartLandauFreqCritSigma`, `stuartLandauFreqCritMu`, `stuartLandauFreqCritCurve_eq_det_zero_trace`).
6. [StuartLandauFrequencyPhaseDiagram.lean](Papers/arxiv_2602_12434/StuartLandauFrequencyPhaseDiagram.lean) — Proposition 1 (items 3–4) & Appendix B (items 3–4) (`stuartLandauFreqTraceEllipse`, `stuartLandauFreqEllipseSigmaSq`, `stuartLandauFreq_phaseLocked_region_iff`, `stuartLandauFreq_three_equilibria_subregions`), plus the Proposition 1 (item 4) central-cap bistability formalization note witness (`stuartLandauFreq_prop1_4_centralCap_counterexample`).
7. [StuartLandauFrequencyCrossings.lean](Papers/arxiv_2602_12434/StuartLandauFrequencyCrossings.lean) — Section 4.1.3 invariant tori mechanisms: positive invariance of a trapping disk surrounding a unique source (`stuartLandauFreq_blueRegion_trapping`), transverse Hopf crossing (`stuartLandauFreq_hopf_crossing`), and saddle-node crossing across the fold curve (`stuartLandauFreq_saddleNode_crossing`).
8. [StuartLandauCubic.lean](Papers/arxiv_2602_12434/StuartLandauCubic.lean) — Section 4.3 & Appendix D Stuart–Landau network with cubic imaginary parameter `γ` (`stuartLandauCubicFullField`, `stuartLandauCubicCoRotField`, `stuartLandauCubicPlanarField`), slanted-ellipse matrix (`stuartLandauCubicEllipseMatrix`, `stuartLandauCubicEllipseMatrix_posDef`), Jacobians, trace-zero ellipse (`stuartLandauCubicTraceZero_ellipse_iff`), and formalization notes witnesses (`stuartLandauCubicEllipseMatrix_typo_counterexample`, `stuartLandauCubicTraceZero_ellipse_typo_counterexample`).
9. [StuartLandauCubicStrip.lean](Papers/arxiv_2602_12434/StuartLandauCubicStrip.lean) — Section 4.5 item 2 phase-locked strip analysis (`stuartLandauCubic_strip_redef_iff`, `stuartLandauCubic_openStrip_eq_and_tripleRoot`, `stuartLandauCubic_openStrip_las_of_gamma`, `stuartLandauCubicCoRot_openStrip_las_of_gamma`), closed-strip boundary counterexample (`stuartLandauCubic_closedStrip_counterexample`), and open-strip triple-root cusp witness at `γ = 1` (`stuartLandauCubic_openStrip_cusp_witness`).
10. [StuartLandauCubicSingularity.lean](Papers/arxiv_2602_12434/StuartLandauCubicSingularity.lean) — Section 4.4 & Appendix C singularity analysis: squared-amplitude cubic `G` (`stuartLandauCubicSingularityG`), `ℤ₂`-symmetric germ (`stuartLandauCubicZ2Germ`), hysteresis locus `𝓗` (`stuartLandauHysteresisPlus`, `stuartLandauHysteresisMinus`, `stuartLandauCubic_hysteresis_iff`), and bifurcation locus `𝓑` (`stuartLandauCubic_bifurcation_iff`).
11. [StuartLandauCubicSingularitySlices.lean](Papers/arxiv_2602_12434/StuartLandauCubicSingularitySlices.lean) — `(ε, λ)` slice symmetries, `γ → √3` limits, Section 4.4.1 reduced-diagram reconciliation (`stuartLandauReducedHysteresisPlus`, `stuartLandauReducedHysteresisMinus`, `stuartLandauCubic_reduced_hysteresis_{plus,minus}`, `stuartLandauCubic_reduced_bifurcation_locus`), and `γ > √3` slice formalization note (`stuartLandauCubic_hysteresis_nonneg_sum_of_gt_sqrt_three_iff`, `stuartLandauCubic_hysteresis_gt_sqrt3_counterexample`).
12. [StuartLandauCubicAmplitudeScaling.lean](Papers/arxiv_2602_12434/StuartLandauCubicAmplitudeScaling.lean) — Section 4.3 nonpositive `μ + ε ≤ 0` stability threshold `|γ| ≤ √3` (`stuartLandauCubic_coRot_nonpos_unique_stable_of_abs_gamma_le_sqrt_three`, `stuartLandauCubic_coRot_nonpos_gt_sqrt_three_saddle_counterexample`), Section 4.5 items 1, 3, 4, 5 (`stuartLandauCubic_maxAmpSq_existsUnique`, `stuartLandauCubic_amp_sq_le_maxAmpSq`, `stuartLandauCubic_shear_equivalence`, `tendsto_stuartLandauCubic_zero_sigma_zero_eps_scaling`, `stuartLandauCubic_eps_nonzero_small_mu_scaling`, `stuartLandauCubic_zero_gamma_sigma_nonzero_bound`, `stuartLandauCubic_eps_neg_amp_lt_zero`, `stuartLandauCubic_eps_pos_amp_gt_zero_and_small_mu`), and formalization notes counterexamples (`stuartLandauCubic_line1162_sigma_bound_counterexamples`, `stuartLandauCubic_item4_unrestricted_counterexamples`).
13. [StuartLandauExcitationFrequency.lean](Papers/arxiv_2602_12434/StuartLandauExcitationFrequency.lean) — Section 4.2 & Proposition 2 (items 1–3) for `μ + ε > 0`, `μ + ε < 0`, and `μ + ε = 0`, including global asymptotic stability (`isGloballyAsymptoticallyStableIn_stuartLandauExcitFreq_{neg,zero}_coRot`), semi-axis characterization (`stuartLandauExcitNeg_unique_eq`, `stuartLandauExcitZero_unique_eq`), zero-detuning scaling, and the `(μ̃, σ̃) = (0, 0)` equilibrium nonexistence witness (`not_exists_eq_stuartLandauExcitZero_zero_zero`).
14. [StuartLandauExcitationPaths.lean](Papers/arxiv_2602_12434/StuartLandauExcitationPaths.lean) — Section 4.2.2 parameter paths in the `(σ̃, μ̃)`-plane (`stuartLandauExcitPathSigma`, `stuartLandauExcitPathMu`, `stuartLandauExcitPath_lam_scaling_and_sigma_line`, `tendsto_stuartLandauExcitPath_*`), zero-`z₁` Hopf bifurcations `HB₁` and `HB₂` (`stuartLandauExcitFreqFullField_hopf_HB1_HB2`), and multi-crossing `μ`-path witness matching Figure 9 (`stuartLandauExcitPath_samirMasha_witness`).
15. [StuartLandauResponsePhaseRange.lean](Papers/arxiv_2602_12434/StuartLandauResponsePhaseRange.lean) — Complete Proposition 2 (item 1) transfer of Proposition 1 (items 3–4) (`stuartLandauExcitFreq_coRot_pos_phaseLocked_region_iff`, `stuartLandauExcitFreq_coRot_pos_three_equilibria_iff`), sharp `μ + ε → 0⁺` asymptotic detuning interval `|σ| < λ √(μ / (μ + ε)) √2` for `γ = 0` and general `γ ∈ ℝ` (`stuartLandauFreq_phaseLocked_range_asymptotic`, `stuartLandauCubic_phaseLocked_range_asymptotic`), and refutation of the printed asymptotic phase-locked range ratio in Section 4.5 (`stuartLandauCubic_phaseLocked_range_erratum_witness`).

## Summary of Repaired Formalization Notes

Twenty minor typographical or missing-hypothesis discrepancies in `arXiv:2602.12434v1` were identified and repaired with compiling counterexamples and sharp statements under standard Lean axioms. These include: pitchfork critical-curve scaling (`main.tex:278`), complete four-sink conditions and signs (`main.tex:305, 324, 1306`, `Figures/TikzFigures/cubic_poly.tex:74`), three-cell threshold `- μ₀` (Eq. (11), `main.tex:364`), `ε = 0` lower bound and small-`μ` remainder order (Appendix A, `main.tex:1267, 1297`), Stuart–Landau `λ ↦ -λ` rotation (Section 4.1.1, `main.tex:494`) and Proposition 1 (item 4) `|σ̃| > 1` condition (`main.tex:601`), excitation semi-axis label (Eq. (39), `main.tex:796`) and `(0, 0)` boundary of Eq. (41) (`main.tex:828`), cubic `|γ| ≤ √3` threshold for `μ + ε ≤ 0` (Section 4.3, `main.tex:912`), `γ²` coefficients in the ellipse matrix and trace-zero ellipse (Section 4.3, `main.tex:944, 967`), `γ > √3` hysteresis `-`-branch persistence (`main.tex:1096`, `Figures/TikzFigures/BH.tex`), open-strip/cusp condition (Section 4.5, item 2, `main.tex:1152`), inverted ratio in the asymptotic phase-locked range (Section 4.5, item 2, `main.tex:1157`), and Section 4.5 amplitude-scaling exponent and norm/parameter conditions (`main.tex:1161–1166`). See [Formalization Notes](#formalization-notes) for full details and Lean theorem names.
