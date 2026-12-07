# The Hardy--Littlewood Asymptotic for Prime Pairs of Fixed Even Difference from a Uniform Zeta-Ratios Conjecture (`arXiv:2610.32672v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672v2`).

## Source & Attribution

- **Title**: *The Hardy-Littlewood asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture*
- **Author(s)**: SeungJu Lee
- **Copyright**: Copyright © 2026 SeungJu Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32672v2 (`arXiv:2610.32672v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Assuming a restricted uniform two-over-two zeta-ratios conjecture (`Hypothesis 2.1`, formalized canonically as `RiemannZeta.ZetaRatiosConjecture ϑ ν` in `PaperLib/NumberTheory/LSeries/ZetaRatiosConjecture.lean` and aliased as `Papers.arxiv_2610_32672.ZetaRatiosHypothesis ϑ ν` for fixed `1/2 ≤ ϑ < (39 - √177)/32` and `0 < ν ≤ 1/4`), this formalization proves the Hardy--Littlewood prime-pair asymptotics for every positive even difference `h`:

- Quantitative smoothed correlation asymptotics (`Theorem 1.2`) for both `Λ(n) Λ(n + h)` and `log p log(p + h)` with power-saving error `O_{h, W, ε}(x^{-Δ(ϑ) + ε})`, where `Δ(ϑ) = 7/16 - ϑ + ϑ/(3 - ϑ) > 0`, and the sharper error `O_{h, W, ε}(x^{ϑ - 7/8 + ε})` when the Riemann Hypothesis is also assumed.
- Unsmoothed Hardy--Littlewood asymptotics (`Theorem 1.1`) for `∑_{n ≤ x} Λ(n) Λ(n + h)`, `A_h(x)`, and `π_h(x) ~ 𝔖(h) x / (log x)^2`.
- Logarithmic asymptotic and eventual lower bound for the weighted prime-pair series `B_h(x)` (`Corollary 1.3`).
- Finite Nyman--Beurling jump identities (`Proposition 8.1`), Mellin transform of the Bettin--Conrey--Farmer residual (`(8.3)`), second-difference Chebyshev energy identities and conditional asymptotic (`Proposition 8.2`), and the unconditional integral comparison between the second difference and `B_h(x)` (`Proposition 8.3`).

An unconditional proof of Ingham's zero-density theorem `N(σ, T) ≤ C T^{3(1 - σ)/(2 - σ)} (log T)^7` (`RiemannZeta.exists_ingham_zero_density`), required in Section 6.1 (`Lemma 6.1`), is formalized independently under standard Lean axioms in `PaperLib/NumberTheory/ExplicitPrimeAbundancy/InghamZeroDensity.lean`.

## Modules

All paper declarations live in `namespace Papers.arxiv_2610_32672` under `Papers/arxiv_2610_32672/`:

- `PaperLib/NumberTheory/LSeries/ZetaRatiosConjecture.lean`: Paper-independent definitions of `invRiemannZetaCont`, `ratioEulerFactor`, `ratioEulerProduct`, diagonal cancellation `ratioEulerProduct_diag_eq_one`, `ratioMainFactor`, `zetaRatioIntegrand`, and the open conjecture `RiemannZeta.ZetaRatiosConjecture`.
- `PaperLib/NumberTheory/LSeries/RiemannHypothesis.lean`: Registered canonical Riemann Hypothesis megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` and corollary `PaperLib.RiemannZeta.riemannHypothesis`.
- `PaperLib/NumberTheory/ExplicitPrimeAbundancy/InghamZeroDensity.lean`: Paper-independent proof of Ingham's zero-density theorem `RiemannZeta.exists_ingham_zero_density`.
- `Papers/arxiv_2610_32672/Defs.lean`: Standing parameters (`kappa`, `thetaStar`, `delta`, `eta`, `sigma0`), twin-prime constant `twinPrimeConst`, singular series `singularSeries`, counting functions (`primePairVonMangoldtSum`, `primePairLogSum`, `primePairCount`, `primePairWeightedSeries`), smooth weight predicate `IsSmoothCompactWeight`, transforms, `ZetaRatiosHypothesis` (aliasing `RiemannZeta.ZetaRatiosConjecture`), and `zeroCountAbove`.
- `Papers/arxiv_2610_32672/RatiosZeroFree.lean`: Zero-free strip `35/64 ≤ Re s ≤ 37/64`, logarithmic-derivative bound on `Re s = 9/16`, and ratios zero-density bound `N_>(9/16, T) ≪_ε T^{ϑ + ε}` (`Lemma 2.2`).
- `Papers/arxiv_2610_32672/RatiosLogDeriv.lean`: Differentiated two-ratio mean value formula (`Lemma 2.3`).
- `Papers/arxiv_2610_32672/FourierWeights.lean`: Nonnegative time weights `g_±`, Fourier support properties, shift weight `a(u)`, Dirichlet polynomial `P_x(t)`, and gap separation `I_±(x) = D_x ± T J_W(x)` (`Lemma 3.1`).
- `Papers/arxiv_2610_32672/MellinTransforms.lean`: Mellin transform regularity, rapid decay, Mellin inversion for smooth compact weights, and definitions of `Q_x`, `R_x`, `Z_x`, and `G`.
- `Papers/arxiv_2610_32672/MellinContour.lean`: Contour shift `P_x = Q_x + R_x - Z_x` and pointwise bounds on `Q_x`, `R_x`, and `Z_x` (`Lemma 4.1`).
- `Papers/arxiv_2610_32672/MellinConvolution.lean`: Mellin convolution identities, truncation of `Q_x`, and decay of `G(s)` and the ratios constant factor.
- `Papers/arxiv_2610_32672/MellinMomentPrep.lean`, `MellinMomentError.lean`, `MellinMomentBounds.lean`, `MellinMoment.lean`: Integration of the uniform ratios error and Mellin inversion of the two main terms (`Proposition 4.2`).
- `Papers/arxiv_2610_32672/SingularSeriesDirichlet.lean`: Singular-series Dirichlet series `D_𝔖(z)`, Euler product factorization, relation to `c(z)`, analytic continuation, and simple pole of residue `1` at `z = 1` (`Lemma 5.1`).
- `Papers/arxiv_2610_32672/FourierMellinInversion.lean`: Analyticity and rapid decay of `Φ(z)`, functional identity `Φ(z) = χ(1 - z) G(1 - z)`, and holomorphy of `D_𝔖(z) Φ(z)` at `z = 1` (`Lemma 5.2`).
- `Papers/arxiv_2610_32672/SingularSeriesMellin.lean`: Evaluation of the weighted mean square of `Q_x` in terms of `D_x` and `𝔖(h) K_{W, a}` (`Proposition 5.3`).
- `Papers/arxiv_2610_32672/MixedError.lean`: Mixed pole and crossed-zero integral bounds combining Ingham's zero-density estimate with `Lemma 2.2` (`Lemma 6.1`).
- `Papers/arxiv_2610_32672/CorrelationError.lean`: Opposite-sign bounds for `J_W(x)`, weight division `W = V / √a`, and localized correlation estimates unconditionally from `Hypothesis 2.1` (`Proposition 6.2`) and with explicit `(hRH : RiemannHypothesis)` (`Proposition 6.3`).
- `Papers/arxiv_2610_32672/Unsmoothing.lean`: Removal of proper prime powers and abstract integral unsmoothing (`Lemma 7.1`).
- `Papers/arxiv_2610_32672/MainAsymptotics.lean`: Unsmoothed asymptotics for `∑ Λ(n) Λ(n + h)`, `A_h(x)`, `π_h(x)`, and `B_h(x)` from localized smoothed bounds.
- `Papers/arxiv_2610_32672/NymanBeurling.lean` & `NymanBeurlingMellin.lean`: Bettin--Conrey--Farmer Nyman--Beurling residual, Mellin transform `(8.3)`, jump identity (`Proposition 8.1`), Chebyshev increment energy second difference (`Proposition 8.2`), and unconditional comparison with `B_h(x)` (`Proposition 8.3`).
- `Papers/arxiv_2610_32672/MainResults.lean`: Positivity of `C_2` and `𝔖(h)`, non-vacuity witnesses, numerical examples, and assembly of `Theorem 1.1`, `Theorem 1.2` (both zero-axiom `*_of_RH` and headline RH-megatheorem forms), `Corollary 1.3`, `Proposition 6.3` (headline RH-megatheorem form), and `Proposition 8.2`.

## Statement Correspondence

| Paper Item (`prime_pairs_fixed_even_difference.tex`) | Lean Declaration (`Papers.arxiv_2610_32672.*`) |
|---|---|
| `§1` positivity `C_2 > 0`, `𝔖(h) > 0` (L85--86) | `twinPrimeConst_pos`, `singularSeries_pos` |
| `§1` numerical examples (`ϑ = 3/4, 4/5, 1/2`, L133--141) & test-weight non-vacuity | `delta_one_half`, `delta_three_fourths`, `delta_four_fifths`, `exists_smoothCompactWeight_nondegenerate`, `standing_parameters_nonvacuous` |
| `Theorem 1.1` (L97--107) | `theorem_main_vonMangoldt`, `theorem_main_logSum`, `theorem_main_primePairCount`, `theorem_main_primePairCount_isEquivalent` |
| `Theorem 1.2` (L112--131) | `theorem_smoothed_vonMangoldt`, `theorem_smoothed_primePair`, `theorem_smoothed_vonMangoldt_of_RH`, `theorem_smoothed_primePair_of_RH`, `theorem_smoothed_vonMangoldt_RH`, `theorem_smoothed_primePair_RH` |
| `Corollary 1.3` (L153--160) | `corollary_series_asymptotic`, `corollary_series_eventually_ge` |
| `Hypothesis 2.1` (L221--243) | `RiemannZeta.ZetaRatiosConjecture` / `ZetaRatiosHypothesis` |
| `Lemma 2.2` (L261--275) | `riemannZeta_ne_zero_of_ratios`, `exists_norm_logDeriv_riemannZeta_sigma0_le`, `exists_zeroCountAbove_sigma0_le` |
| `Lemma 2.3` (L369--383) | `exists_norm_logDeriv_mean_sub_le` |
| `Lemma 3.1` (L475--487) | `weightedMoment_eq_diagonal_add_sub_shifted` |
| `Lemma 4.1` (L535--550) | `dirichletPoly_eq_contourRemainder_add_pole_sub_zero`, `norm_contourRemainderQ_le`, `norm_poleResidueR_le`, `norm_zeroResidueZ_le` |
| `Proposition 4.2` (L579--591) | `contourRemainder_weighted_mean_sq_asymptotic` |
| `Lemma 5.1` (L716--726) | `singularSeriesDirichlet_eq_cont`, `singularSeriesDirichlet_eq_euler`, `ratiosConstantFactor_eq_chi_mul_singularSeriesDirichletCont`, `analyticOnNhd_singularSeriesDirichletCont`, `singularSeriesDirichletCont_residue_one` |
| `Lemma 5.2` (L764--770) | `fourierMellinPhi_eq_chi_mul_weightMellinG`, `analyticOnNhd_singularSeriesDirichletCont_mul_fourierMellinPhi` |
| `Proposition 5.3` (L802--812) | `contourRemainder_weighted_mean_sq_evaluated` |
| `Lemma 6.1` (L844--855) | `mixedZero_integral_le`, `mixedPole_integral_le` |
| `Proposition 6.2` (L932--941) | `localized_vonMangoldt_correlation_asymptotic` |
| `Proposition 6.3` (L993--1002) | `localized_vonMangoldt_correlation_asymptotic_of_RH`, `proposition_localized_RH` |
| `Lemma 7.1` (L1048--1056) | `tendsto_sum_div_self_of_smoothed_asymptotic` |
| `§8` Mellin transform `(8.3)` (L1163--1167) | `nymanBeurlingResidual_mellin` |
| `Proposition 8.1` (L1179--1189) | `nymanBeurlingInvResidual_eq_sub_chebyshev`, `vonMangoldt_eq_bcfBeta_sub_jump` |
| `Proposition 8.2` (L1219--1231) | `chebyshevIncrementEnergy_second_diff`, `proposition_energy_asymptotic`, `proposition_energy_eventually_ge` |
| `Proposition 8.3` (L1254--1262) | `chebyshevIncrementEnergy_integral_sub_primePairWeightedSeries_bounds` |

## Formalization Notes

- **Convergence threshold in `Lemma 4.1`, `(4.7)` (`norm_zeroResidueZ_le`)**: The source paper states `(4.7)` for every fixed `M > 0`, whereas the real-valued infinite sum over crossed zeros `∑_{β > σ_0} x^{β - 1/2} (1 + |t - γ|)^{-M}` can diverge for `0 < M ≤ 1`. Lean formalizes `norm_zeroResidueZ_le` over the sharp real convergence range `1 < M` (all downstream applications take `M = 8`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `RiemannZeta.ZetaRatiosConjecture` (`PaperLib.NumberTheory.LSeries.ZetaRatiosConjecture`, aliased as `Papers.arxiv_2610_32672.ZetaRatiosHypothesis`, formalizing `Hypothesis 2.1`, the restricted uniform two-over-two zeta-ratios open conjecture of Conrey--Snaith, passed as an explicit `Prop` hypothesis to every conditional theorem); `_root_.RiemannHypothesis` (passed as an explicit `Prop` hypothesis to `localized_vonMangoldt_correlation_asymptotic_of_RH`, `theorem_smoothed_vonMangoldt_of_RH`, and `theorem_smoothed_primePair_of_RH`).

## Conditional Axiom Dependencies (RH / GRH)

The source paper includes two results that assume the Riemann Hypothesis (`RH`) in addition to `Hypothesis 2.1`. Each is formalized both as a zero-axiom theorem taking `(hRH : RiemannHypothesis)` explicitly (using only the standard Lean axioms) and as a headline theorem instantiating the registered `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`:

- **RH** — `Theorem 1.2` (`prime_pairs_fixed_even_difference.tex:121`): *"Assume Hypothesis 2.1 ... If RH is also assumed, then for each fixed `0 < ε < 7/8 - ϑ` the error can be replaced by"* `O_{h,W,ε}(x^{ϑ - 7/8 + ε})` for the von Mangoldt sum. Headline theorem (uses registered `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`): `Papers.arxiv_2610_32672.theorem_smoothed_vonMangoldt_RH`; zero-axiom explicit-`(hRH : RiemannHypothesis)` companion: `Papers.arxiv_2610_32672.theorem_smoothed_vonMangoldt_of_RH`.
- **RH** — `Theorem 1.2` (`prime_pairs_fixed_even_difference.tex:121`): *"Assume Hypothesis 2.1 ... If RH is also assumed, then for each fixed `0 < ε < 7/8 - ϑ` the error can be replaced by"* `O_{h,W,ε}(x^{ϑ - 7/8 + ε})` for the prime-pair logarithmic sum. Headline theorem (uses registered `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`): `Papers.arxiv_2610_32672.theorem_smoothed_primePair_RH`; zero-axiom explicit-`(hRH : RiemannHypothesis)` companion: `Papers.arxiv_2610_32672.theorem_smoothed_primePair_of_RH`.
- **RH** — `Proposition 6.3` (`prime_pairs_fixed_even_difference.tex:993`): *"Assume Hypothesis 2.1 and RH. For every real `V ∈ C_c^∞((1, κ_h))` and each fixed `0 < ε < 7/8 - ϑ`,"* `∑_{n ≥ 1} (Λ(n) Λ(n+h)/n) V(n/x)^2 = 𝔖(h) ∫_0^∞ V(u)^2 du/u + O_{h,V,ε}(x^{ϑ - 7/8 + ε})`. Headline theorem (uses registered `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`): `Papers.arxiv_2610_32672.proposition_localized_RH`; zero-axiom explicit-`(hRH : RiemannHypothesis)` companion: `Papers.arxiv_2610_32672.localized_vonMangoldt_correlation_asymptotic_of_RH`.
