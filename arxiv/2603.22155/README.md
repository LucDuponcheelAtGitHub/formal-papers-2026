# RAMPAGE: RAndomized Mid-Point for debiAsed Gradient Extrapolation (`arXiv:2603.22155v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source `arXiv.tex` (`arXiv:2603.22155v2`; line numbers refer to `arXiv.tex`). Each discrepancy is verified by a compiling counterexample on genuine domain carriers in [ErrataAndWitnesses.lean](Papers/arxiv_2603_22155/ErrataAndWitnesses.lean) alongside the amended theorem in the corresponding module.

### 1. Omitted `η²` Factor in Theorem 2 (`thm:es_ramp_general`, line 289 & proof line 875)

- **Compiled statement**: Defines `C_{RA+}^{ρ,η} := 3/4 - 2ρ/η - 16 L² (ρ + η/2)² - 4 L² η (ρ + η/2) > 0` at line 285 and states `‖θ₀ - θ*‖² / (C_{RA+}^{ρ,η} (k + 1))` at line 289, whereas proof line 875 derives descent `-η² C_{RA+}^{ρ,η} ‖F(θ_t)‖²`.
- **Note**: Without the `η²` factor in the denominator, the bound at line 289 does not hold for small `η` (for example `η = 1/10` on `F(x) = x`).
- **Counterexample**: [`erratum_thm2_missing_eta_sq`](Papers/arxiv_2603_22155/ErrataAndWitnesses.lean) (`F(x) = x`, `L = 1`, `ρ = 0`, `η = 1/10`, `θ₀ = 1`, `θ* = 0`, `u ≡ 1/2`, `k = 1`).
- **Formalization**: [`rampagePlus_cohypo_step_le`](Papers/arxiv_2603_22155/RampagePlusRootFinding.lean), [`rampagePlus_general`](Papers/arxiv_2603_22155/RampagePlusRootFinding.lean), [`rampagePlus_general_hasLaw`](Papers/arxiv_2603_22155/RampagePlusRootFinding.lean), and [`rampagePlus_monotone`](Papers/arxiv_2603_22155/RampagePlusRootFinding.lean) retain `η ^ 2` multiplying `rampagePlusCohypoConst L ρ η`.

### 2. Omitted `η²` Factor in Theorem 8 (`thm:es_rmp_convergence`, line 664 & proof line 1274)

- **Compiled statement**: Defines `C_{RA}^{ρ,η} := 1/2 - 2ρ/η - (4/3) L² (η² + 2ηρ + 2(η + 2ρ)²) > 0` at line 660 and states `‖θ₀ - θ*‖² / (C_{RA}^{ρ,η} (k + 1))` at line 664 (and omits `η²` at proof line 1274, though line 1270 tracks `-η² (1/2 - 2ρ/η - (4/3) β L²) ‖F(θ_t)‖²`).
- **Note**: Without the `η²` factor in the denominator, the bound fails for small `η` (for example `η = 1/10` on `F(x) = x`).
- **Counterexample**: [`erratum_thm8_missing_eta_sq`](Papers/arxiv_2603_22155/ErrataAndWitnesses.lean) (`F(x) = x`, `L = 1`, `ρ = 0`, `η = 1/10`, `θ₀ = 1`, `θ* = 0`, `k = 2`).
- **Formalization**: [`es_rmp_convergence_descent`](Papers/arxiv_2603_22155/RampageRootFinding.lean), [`es_rmp_convergence`](Papers/arxiv_2603_22155/RampageRootFinding.lean), and [`thm_es_rmp_monotone`](Papers/arxiv_2603_22155/RampageRootFinding.lean) include the exact factor `η ^ 2` multiplying `rampageCohypoConst L ρ η`.

### 3. Omitted `O(η⁴)` Third-Derivative Cross Term in Proposition 3 (`prop:estimation_error`, lines 522, 551 & 564)

- **Compiled statement**: Lines 522 (`eq:error_comparison`), 551, and 564 expand `F_{RAMPAGE} - I_γ` only through order `O(η²)` (line 544) and state `Var(F_{RAMPAGE}) = (1/3) η² ‖J_t F_t‖² - (2/3) η³ ⟨J_t F_t, H_t[F_t, F_t]⟩ + (16/45) η⁴ ‖H_t[F_t, F_t]‖² + O(η⁵)`.
- **Note**: For `C⁴` operators, the `O(η³)` Taylor term `η³ (1/3 - 4/3 u³) D³F(θ_t)[F_t, F_t, F_t]` interacts with the `O(η)` term `η (1 - 2u) J_t F_t` to produce an additional `O(η⁴)` contribution `+(2/5) η⁴ ⟨J_t F_t, D³F(θ_t)[F_t, F_t, F_t]⟩` (matching the same `η⁴` order as `(16/45) η⁴ ‖H_t[F_t, F_t]‖²`).
- **Counterexample**: [`erratum_prop3_missing_d3f`](Papers/arxiv_2603_22155/ErrataAndWitnesses.lean) (`F(x) = x³` at `θ = 1`, where `+(2/5) J₁ T₃ = 36/5 ≠ 0`).
- **Formalized statements**: [`prop_estimation_error_rampage_c3`](Papers/arxiv_2603_22155/EstimationError.lean) establishes the `O(η³)` Taylor residual and exact quadratic `L²` norm matching line 522, while [`prop_estimation_error_rampage_c4`](Papers/arxiv_2603_22155/EstimationError.lean) proves the complete `C⁴` `O(η⁵)` asymptotic expansion including `+(2/5) ⟨J₁, D³F[F, F, F]⟩ η⁴`.

## Source & Attribution

- **Title**: *RAMPAGE: RAndomized Mid-Point for debiAsed Gradient Extrapolation*
- **Author(s)**: Zhankun Luo, M. Berk Sahin, Antesh Upadhyay, Behzad Sharif, Abolfazl Hashemi
- **Copyright**: Copyright © 2026 Zhankun Luo, M. Berk Sahin, Antesh Upadhyay, Behzad Sharif, Abolfazl Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22155 (`arXiv:2603.22155v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, operator inequalities, convergence theorems, corollaries, remarks, and asymptotic / stability analyses from Sections 1–3 and Appendices C–G of `arXiv.tex` (`arXiv:2603.22155v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2603_22155`, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Motivating background and empirical evaluation boundary**: Section 1.1's infinite-width Dirac-GAN motivating example (expanded in Appendix B, `sec:gan`), Appendix A (`sec:prior`, *Related Work*), and Appendix H (`sec:exp`, *Numerical Verification*, Figure 1 `fig:main`) contain motivating background, literature review, and Monte Carlo experiments without theorem/lemma claims and are outside the formal scope.
- **`L₁ = 0` specialization in Theorems 3 and 9**: For `α`-symmetric `(L₀, L₁)`-Lipschitz operators, Theorems 3 (`thm:rampage_plus_alpha_monotone`, line 306) and 9 (`thm:rampage_alpha_monotone`, line 674) use `C_α > 0` (`0 < L₁`), while the immediate prose at lines 314 and 682 handles the `L₁ = 0` Lipschitz limit separately via constant step sizes `η ≤ √6 / (16 L)` and `η ≤ 1 / (8 L)`. Lean formalizes both regimes cleanly (`rampagePlus_alpha_monotone` / `rampage_alpha_monotone` for `0 < L₁`, and `rampagePlus_alpha_monotone_lip_zero` / `rampage_alpha_monotone_L1_zero` for `L₁ = 0`).
- **Restricted gap in Corollary 2 (`cor:cp_rmp_gap`, `arXiv.tex:701–706`)**: Compiled `arXiv:2603.22155v2` specifies `u_l ~ Unif([δ, 1])` for `δ ∈ (0, 1]` (unlike `Theorem 10`, which uses `Unif([0, 1])`, where `𝔼[1 / (2 η u_{l*})] = +∞`). Lean formalizes both the literal `Unif([δ, 1])` bound [`cor_cp_rmp_gap_of_mem_Icc`](Papers/arxiv_2603_22155/VariationalInequality.lean) (all `δ ∈ (0, 1]`, including the degenerate `δ = 1` point mass since `TauCeti.Probability.uniformMeasure 1 1 = 0`) / [`cor_cp_rmp_gap_unif`](Papers/arxiv_2603_22155/VariationalInequality.lean) (`δ ∈ (0, 1)`), rigorously justifying the expectation decoupling at `arXiv.tex:1433–1435` via Chebyshev's association inequality, and a finite `O(1/√k)` bound on untruncated `Unif([0, 1])` [`cor_cp_rmp_gap`](Papers/arxiv_2603_22155/VariationalInequality.lean) via Gafni–Bertsekas step-size monotonicity.
- **Discrepancies documented in `## Formalization Notes`**: Where a compiled theorem or proposition in `arXiv:2603.22155v2` omits a factor (`η²` in Theorems 2 and 8, or the `O(η⁴)` `D³F` cross term in Proposition 3), the formalization proves a genuine-carrier counterexample alongside the sharp theorem; see [Formalization Notes](#formalization-notes).
- **Canonical shared carriers**: Constrained variational inequalities and Hilbert projections use `GameTheory.hilbertProjection`, `GameTheory.IsVariationalInequalitySol`, and `GameTheory.IsMonotoneOperatorOn`; co-coercive and co-hypomonotone relations use `MonotoneOperator.IsCocoerciveOn` and `MonotoneOperator.IsSetCohypomonotone`; smooth convex-concave saddle games use `Optimization.saddleGradOp` and `Optimization.ergodicAvg` on `WithLp 2 (E₁ × E₂)`; uniform draws use `TauCeti.Probability.uniformMeasure`.

## Module Map

| File | Paper Coverage & Key Declarations |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2603_22155/Defs.lean) | Operator classes (`IsLipschitzOp`, `IsAlphaSymmetricLipschitz`, `IsMonotoneOp`, `IsCocoerciveOp`, `IsCohypomonotoneOp`, `IsStochasticFirstOrderOracle`), rate constants, RAMPAGE / RAMPAGE+ / SS / SFO iterations, `scaledLineIntegral`, `restrictedGap`, and prefix Fubini lemma `integral_comp_finPrefix_step` |
| [GeneralizedLipschitzAndGap.lean](Papers/arxiv_2603_22155/GeneralizedLipschitzAndGap.lean) | Section 2 & Remark 2: Assumption 1 class bridges, Proposition 2 (`norm_sub_le_of_isAlphaSymmetricLipschitz`), adaptive continuity (`continuous_alphaStepSize_smul`, `continuous_alphaStepSize_sq_norm_sq`), Lemma 1 (`restrictedGap_le`), Gafni–Bertsekas monotonicity (`norm_sub_hilbertProjection_mono`), and Remark 2 (`convexOn_alphaScaleSq`, `rem_alpha_rampage_jensen`, `rem_alpha_rampage_half_corrected`) |
| [RampagePlusRootFinding.lean](Papers/arxiv_2603_22155/RampagePlusRootFinding.lean) | Section 3.1 & Appendix F: Theorem 1 (`rampagePlus_cocoercive`, `rampagePlus_cocoercive_hasLaw`), Theorem 2 (`rampagePlus_general`, `rampagePlus_general_hasLaw`, `rampagePlus_monotone`), Remark 1 (`rampagePlusCohypoConst_zero_sub_rampageCohypoConst_zero`), Theorem 3 (`rampagePlus_alpha_monotone`, `rampagePlus_alpha_monotone_exists_best_iterate`, `rampagePlus_alpha_monotone_lip_zero`), and Remark 2 (`rampagePlus_alpha_half_rate`) |
| [RampageRootFinding.lean](Papers/arxiv_2603_22155/RampageRootFinding.lean) | Appendix E.1 & Appendix G: Theorem 7 (`esrmp_cocoercive`), Theorem 8 (`es_rmp_convergence`, `thm_es_rmp_monotone`), Theorem 9 (`rampage_alpha_monotone`, `rampage_alpha_monotone_exists_tendstoInMeasure`, `rampage_alpha_monotone_L1_zero`), and Remark 2 (`rampage_alpha_monotone_half_rate`) |
| [VariationalInequality.lean](Papers/arxiv_2603_22155/VariationalInequality.lean) | Section 3.2, Appendix E.2, & Appendices F/G: Theorem 4 (`thm_cp_ramp_monotone`, `thm_cp_ramp_monotone_ae`), Corollary 1 (`cor_best_iterate_gap`, `cor_best_iterate_gap_ae`), Theorem 10 (`thm_cp_rmp_monotone`, `thm_cp_rmp_monotone_of_mem_Icc`), and Corollary 2 (`cor_cp_rmp_gap`, `cor_cp_rmp_gap_of_mem_Icc`, `cor_cp_rmp_gap_unif`) |
| [MinMaxDeterministic.lean](Papers/arxiv_2603_22155/MinMaxDeterministic.lean) | Section 3.3.1, Appendix E.3.1, & Appendices F/G (Deterministic): Theorem 5 (`ergodic_esramp`, `ergodic_esramp_hasLaw`) and Theorem 11 (`ergodic_esrmp`) |
| [MinMaxSfoTools.lean](Papers/arxiv_2603_22155/MinMaxSfoTools.lean) | Measurable-product reindexing (`sfo_indep_step`), `L²` integrability, and conditional SFO variance identities supporting stochastic min-max theorems |
| [MinMaxStochastic.lean](Papers/arxiv_2603_22155/MinMaxStochastic.lean) | Section 3.3.2, Appendix E.3.2, & Appendices F/G (Stochastic): Theorem 6 (`sfo_ergodic_rampage_plus`) and Theorem 12 (`sfo_ergodic_rampage`) |
| [EstimationError.lean](Papers/arxiv_2603_22155/EstimationError.lean) | Section 1.2 (`prop:estimation_error1`) & Appendix C (`prop:estimation_error`): `prop_estimation_error_eg`, `prop_estimation_error_eg_mse`, `prop_estimation_error_rampage_c3`, `prop_estimation_error_rampage_c4`, and `prop_estimation_error_rampage_plus` |
| [ScaledIntegration.lean](Papers/arxiv_2603_22155/ScaledIntegration.lean) | Appendix D (`app:scale`): `scaledLineIntegral_continuousLinearMap`, `app_scale_conservative_scalar`, `app_scale_conservative_scalar_iff_max`, `reid_inequality_of_isSelfAdjoint`, `app_scale_conservative_hilbert`, `app_scale_skew_energy_identity`, `app_scale_skew_contraction`, `app_scale_opt_deriv`, and `app_scale_opt_max` |
| [ErrataAndWitnesses.lean](Papers/arxiv_2603_22155/ErrataAndWitnesses.lean) | Non-trivial models (`rotOp`, `noisyBilinearFhat`), 3 compiling counterexamples (`erratum_thm2_missing_eta_sq`, `erratum_thm8_missing_eta_sq`, `erratum_prop3_missing_d3f`), and 8 joint non-vacuity witnesses (`witness_*`) |
| [Formalization Notes](#formalization-notes) | Detailed mathematical record of discrepancies between compiled `arXiv:2603.22155v2` text and the formalization |
