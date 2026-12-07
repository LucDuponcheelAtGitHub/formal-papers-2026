# OptEMA: Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Ganzhao Yuan, *OptEMA: Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2603.09923`), from the compiled TeX source `main.tex` inside `namespace Papers.arxiv_2603_09923`.

## Formalization Notes

Source: Ganzhao Yuan, *OptEMA: Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2603.09923`, `main.tex`).

## Source & Attribution

- **Title**: *OptEMA: Adaptive Exponential Moving Average for Stochastic Optimization with Zero-Noise Optimality*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2026 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09923 (`arXiv:2603.09923v4`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled theoretical scope**: Every definition, standing assumption (`ass:F`, `ass:sigma`, `ass:f`, `ass:BG`), algorithm specification (`alg:main`), supporting lemma, OptEMA-M lemma and theorem (`the:it:EMA:M`), and OptEMA-V lemma and theorem (`the:it:EMA:V`) in the compiled source `main.tex` is formalized in full without `sorry`. (The separate file `myinit.tex` is unused per `00README.json`, and the two `%`-commented empirical sentences in the abstract and conclusion of `main.tex` are excluded from compilation.)
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2603_09923.lean` | Root paper export importing all 10 submodules |
| `Papers/arxiv_2603_09923/Defs.lean` | Elementwise `EuclideanSpace ℝ (Fin n)` operations, assumptions (`ass:F`–`ass:BG`), `correctedRho`, and closed-loop `optEMA` / `optEMAM*` / `optEMAV*` trajectories |
| `Papers/arxiv_2603_09923/Measurability.lean` | Filtration measurability, conditional unbiasedness and variance bounds, a.s. bounds, `L^1` integrability, and `R ~ Unif{1,...,T}` identity |
| `Papers/arxiv_2603_09923/SupportingLemmas.lean` | Log/sqrt partial-sum bounds (`lemma:adaptive:important`), summation by parts (`lemma:sum_by_parts`), self-normalized noise (`lemma:self:normalized:noise`), and corrected schedule bounds (`lemma:corrected`) |
| `Papers/arxiv_2603_09923/OptEMAMBasic.lean` | OptEMA-M momentum/second-moment bounds (`lemma:bound:m:using:g:1`, `lemma:bound:EMA:M:v`), tracking recursion (`lemma:bound:eee:1`), and one-step descent (`lemma:OptEMA:M:suff:dec`) |
| `Papers/arxiv_2603_09923/OptEMAMRate.lean` | OptEMA-M rate constants (`optEMAM*`), tail tracking bound (`lemma:sum:tail`), and logarithmic objective growth (`lemma:OptEMAM:G:bound`) |
| `Papers/arxiv_2603_09923/OptEMAMBridge.lean` | OptEMA-M squared weighted tracking error (`lemma:M:U2`) and weighted momentum-energy bridge (`lemma:M:weighted:m`) |
| `Papers/arxiv_2603_09923/OptEMAMConvergence.lean` | OptEMA-M gradient norm accumulation (`lemma:M:sum:m`) and unified noise-adaptive / zero-noise convergence rates (`the:it:EMA:M`) |
| `Papers/arxiv_2603_09923/OptEMAVBasic.lean` | OptEMA-V momentum/stepsize bounds (`lemma:bound:m:using:g:2`, `lemma:bound:v`), EMA accumulation bound (`lemma:alpha:b:gamma`), and nonlocal one-step descent (`lemma:OptEMA:V:suff:dec`) |
| `Papers/arxiv_2603_09923/OptEMAVRate.lean` | OptEMA-V rate constants (`optEMAV*`), logarithmic objective growth (`lemma:OptEMAV:G:bound`), gradient energy bridge (`lemma:bound:sum:nabla`), and convergence rates (`the:it:EMA:V`) |
| `Papers/arxiv_2603_09923/Witnesses.lean` | Non-degenerate nonconvex `regLogisticLoss` + Rademacher product-space joint witnesses instantiating all standing hypotheses and headline convergence guarantees |

## Source Correspondence

| Source label (`main.tex`) | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| `\label{ass:F}` (L323) | Lower-bounded objective | `IsLowerBounded` (`Defs.lean`) |
| `\label{ass:sigma}` (L328) | Unbiased stochastic gradient oracle with variance `≤ σ²` | `IsStochGradOracle` (`Defs.lean`) |
| `\label{ass:f}` (L332) | Average `L`-smoothness of `f` | `Optimization.IsLipschitzGrad` (`PaperLib.Optimization.FirstOrder.AverageSmoothness`) |
| `\label{ass:BG}` (L339) | Adapted i.i.d. noise, a.s. bounded stochastic gradients `≤ \hat{G}`, Jensen gradient bound | `IsAdaptedIIDNoise`, `HasBoundedStochGrad` (`Defs.lean`); `condExp_optEMAG_ae_eq_gradient`, `ae_norm_gradient_optEMAX_le` (`Measurability.lean`) |
| `\label{alg:main}` (L368) | Closed-loop OptEMA, OptEMA-M, and OptEMA-V recurrences | `optEMAX`, `optEMAM`, `optEMAV`, `optEMAG`, `optEMARho`, `optEMAAlpha`, `optEMABeta`, `optEMAGamma`, `optEMAM*`, `optEMAV*` (`Defs.lean`) |
| `\label{lemma:corrected}` (L414) | Bounds and monotonicity of `ρ_t` | `correctedRho_ge_sqrt_div`, `correctedRho_le_one`, `correctedRho_ratio_bounds`, `correctedRho_antitone`, `correctedRho_sq_le`, `correctedRho_diff_sq_div_le` (`SupportingLemmas.lean`) |
| `\label{lemma:adaptive:important}` (L809) | Log and power partial-sum inequalities | `sum_Icc_div_one_add_partialSum_le_log`, `sum_Icc_div_sqrt_one_add_partialSum_le`, `sum_Icc_div_one_add_partialSum_rpow_le` (`SupportingLemmas.lean`) |
| `\label{lemma:sum_by_parts}` (L833) | Summation by parts for bounded/antitone factors | `sum_Icc_mul_sub_le_mul_of_bdd`, `sum_Icc_mul_sub_pred_le_mul_of_bdd`, `sum_Icc_mul_sub_le_mul_sup` (`SupportingLemmas.lean`) |
| `\label{lemma:self:normalized:noise}` (L1076) | Self-normalized noise domination | `condExp_selfNormalizedNoise_ae_le`, `integral_mul_selfNormalizedNoise_le`, `condExp_optEMA_selfNormalizedNoise_ae_le`, `integral_mul_optEMA_selfNormalizedNoise_le` (`SupportingLemmas.lean`) |
| `\label{lemma:bound:m:using:g:1}` (L503) | OptEMA-M momentum-gradient energy bound `∑‖m_t‖² ≤ κ ∑‖g_t‖²` | `sum_Icc_norm_optEMAMM_sq_le_of_forall`, `ae_sum_Icc_norm_optEMAMM_sq_le` (`OptEMAMBasic.lean`) |
| `\label{lemma:bound:EMA:M:v}` (L511) | OptEMA-M `‖v_t‖ ≤ \hat{G}²` and `‖s_t‖ ≤ 2\hat{G}` | `ae_optEMAM_v_and_s_bounds` (`OptEMAMBasic.lean`) |
| `\label{lemma:bound:eee:1}` (L520) | OptEMA-M predictable-multiplier tracking recursion | `condExp_optEMAMS_sq_ae_le`, `integral_mul_optEMAMS_sq_le` (`OptEMAMBasic.lean`) |
| `\label{lemma:OptEMA:M:suff:dec}` (L536) | OptEMA-M one-step descent inequalities (`eq:OptEMA:M:suff:dec`, `eq:OptEMA:M:suff:dec:2`) | `optEMAM_descent_ineq_of_norm_v_le`, `ae_optEMAM_descent_ineq` (`OptEMAMBasic.lean`) |
| `\label{lemma:sum:tail}` (L553) | OptEMA-M logarithmic bound on `∑ B_t` and `𝔼[∑ α_t ‖s_t‖²]` | `sum_Icc_optEMAMB_le_of_forall`, `ae_sum_Icc_optEMAMB_le`, `integral_sum_Icc_optEMAMGamma_mul_s_sq_le_alpha`, `integral_sum_Icc_optEMAMAlpha_mul_s_sq_le` (`OptEMAMRate.lean`) |
| `\label{lemma:OptEMAM:G:bound}` (L558) | OptEMA-M logarithmic objective growth `𝔼[f(x_T) - f_*] ≤ C_f log(e+T)` | `sum_Icc_optEMAMGamma_sq_mul_m_sq_le_of_forall`, `ae_sum_Icc_optEMAMGamma_sq_mul_m_sq_le`, `integral_f_sub_optEMAMX_le` (`OptEMAMRate.lean`) |
| `\label{lemma:M:U2}` (L567) | OptEMA-M squared weighted tracking error `𝔼[U_T²] ≤ C_u log²(e+T)` | `integral_optEMAMU_sq_le` (`OptEMAMBridge.lean`) |
| `\label{lemma:M:weighted:m}` (L570) | OptEMA-M weighted momentum-energy bridge `𝔼[α_T M_T] ≤ C_v log²(e+T)` | `integral_optEMAMAlpha_mul_MNormSum_le` (`OptEMAMBridge.lean`) |
| `\label{lemma:M:sum:m}` (L578) | OptEMA-M gradient norm accumulation `𝔼[√(∑‖∇f(x_t)‖²)] ≤ C_z √Z_T log(e+T)` | `integral_sqrt_sum_Icc_norm_grad_optEMAMX_le` (`OptEMAMConvergence.lean`) |
| `\label{the:it:EMA:M}` (L588) | OptEMA-M explicit, big-O, zero-noise, and random-output rates | `optEMAM_convergence_explicit`, `optEMAM_convergence_bigO`, `optEMAM_zero_noise_rate`, `optEMAM_random_output_convergence` (`OptEMAMConvergence.lean`) |
| `\label{lemma:bound:m:using:g:2}` (L610) | OptEMA-V momentum-gradient bound `∑‖m_t‖² ≤ (α₁/α_T) ∑‖g_t‖²` | `sum_Icc_norm_optEMAVM_sq_le` (`OptEMAVBasic.lean`) |
| `\label{lemma:bound:v}` (L614) | OptEMA-V `‖v_t‖ ≤ \hat{G}²`, `‖m_t‖ ≤ \hat{G}`, `γ_t ≤ γ_{t-1} ≤ (1+\hat{G})γ_t` | `ae_optEMAV_bounds` (`OptEMAVBasic.lean`) |
| `\label{lemma:OptEMA:V:suff:dec}` (L625) | OptEMA-V nonlocal one-step descent (`eq:OptEMA:V:suff:dec`) | `integral_optEMAV_descent_ineq` (`OptEMAVBasic.lean`) |
| `\label{lemma:alpha:b:gamma}` (L656) | EMA accumulation bound | `sum_Icc_le_sum_emaProd_and_le` (`OptEMAVBasic.lean`) |
| `\label{lemma:OptEMAV:G:bound}` (L667) | OptEMA-V logarithmic objective growth | `ae_sum_Icc_emaProd_optEMAVE_le`, `integral_f_sub_optEMAVX_le` (`OptEMAVRate.lean`) |
| `\label{lemma:bound:sum:nabla}` (L673) | OptEMA-V weighted true-gradient energy bridge | `integral_optEMAV_weighted_grad_energy_le`, `integral_sqrt_sum_Icc_norm_grad_optEMAVX_le` (`OptEMAVRate.lean`) |
| `\label{the:it:EMA:V}` (L682) | OptEMA-V explicit, big-O, zero-noise, and random-output rates | `optEMAV_convergence_explicit`, `optEMAV_convergence_bigO`, `optEMAV_zero_noise_rate`, `optEMAV_random_output_convergence` (`OptEMAVRate.lean`) |

## Joint Non-Vacuity Witnesses

`Papers/arxiv_2603_09923/Witnesses.lean` constructs an explicit, non-degenerate joint realization on `EuclideanSpace ℝ (Fin 2)` using `Optimization.regLogisticLoss` (`L = 3 / 2`, `fStar = 0`, `¬ ConvexOn ℝ Set.univ witnessObj`, `gradient witnessObj (1, 1) ≠ 0`) paired with a Rademacher noise distribution on `Fin T × (ℕ → ℝ)` (`σ = 1`, `\hat{G} = 7 / 2` and zero-noise `σ = 0`, `\hat{G} = 5 / 2`) and instantiates both `optEMAM_*` and `optEMAV_*` convergence and zero-noise theorems for all `T ≥ 1` (`witness_optEMAM_random_output_convergence`, `witness_optEMAM_zero_noise_rate`, `witness_optEMAV_random_output_convergence`, `witness_optEMAV_zero_noise_rate`, and `witness_T2_nondegenerate`).
