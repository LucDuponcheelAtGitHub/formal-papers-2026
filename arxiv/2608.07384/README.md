# A Formalization of the Laplace Transform and Its Inversion in Lean 4 (`arXiv:2608.07384`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of Daniel Goldberg and Antoine Vinciguerra, *"A Formalization of the Laplace Transform and Its Inversion in Lean 4"* (`arXiv:2608.07384`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_07384`.

## Source & Attribution

- **Title**: *A Formalization of the Laplace Transform and Its Inversion in Lean 4*
- **Author(s)**: Daniel Goldberg, Antoine Vinciguerra
- **Copyright**: Copyright © 2026 Daniel Goldberg, Antoine Vinciguerra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07384 (`arXiv:2608.07384v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, operational rules, Bromwich-type inversion results, and the harmonic-oscillator application presented in `arXiv:2608.07384` (`main.tex`), reusing Mathlib's Bochner integral, Fubini–Tonelli, improper-integral, and `Real.sinc` libraries together with the Dirichlet integral (`TauCeti.Contour.tendsto_integral_sinc_atTop` and `Real.exists_norm_integral_sinc_le` from `TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`).

## Module Layout

- `Papers/arxiv_2608_07384.lean` — Top-level umbrella re-exporting all four formalization modules.
- `Papers/arxiv_2608_07384/AbstractKernel.lean` — Abstract exponential Laplace kernel `laplaceKernel`, `fullLaplaceKernel`, and `generalizedLaplaceTransform` on a complete normed `ℂ`-algebra; scalar/additive linearity and commuting parameter-addition rules; real-axis pushforward specialization (`realLine`, `realToRealLine`, `realLineToReal`, `muReal`, `muRealLine`, `realLaplaceTransform`, `realLaplaceTransform_eq`); and the direct positive half-line and truncated Laplace transforms (`laplaceTransform`, `finiteLaplaceTransform`, `realLaplaceTransform_eq_laplaceTransform`).
- `Papers/arxiv_2608_07384/Properties.lean` — Dominated-convergence limit of truncated transforms (`tendsto_finiteLaplaceTransform`), linearity (`laplaceTransform_add`, `laplaceTransform_const_mul`, `laplaceTransform_smul`), exponential frequency shift (`laplaceTransform_exp_mul`), positive scaling (`laplaceTransform_comp_mul_left`), finite and infinite first- and `n`-th-derivative rules (`finiteLaplaceTransform_deriv`, `laplaceTransform_deriv_of_tendsto`, `laplaceTransform_deriv`, `finiteLaplaceTransform_iteratedDeriv`, `laplaceTransform_iteratedDeriv`), and closed-form transform pairs (`laplaceTransform_one`, `laplaceTransform_const`, `laplaceTransform_pow`, `laplaceTransform_pow_div_factorial`, `laplaceTransform_exp`, `laplaceTransform_cos`, `laplaceTransform_sin`, `laplaceTransform_sin_exp`, plus `sq_add_sq_eq_mul` and `sq_add_sq_ne_zero`).
- `Papers/arxiv_2608_07384/Inversion.lean` — Vertical-line Bromwich parameterization (`imNbFromReals`, `inverseLaplaceKernel`, `inverseLaplaceAt`, `inverseLaplaceBounded`, `inverseLaplaceFunction`), linearity, bounded-to-full limit (`tendsto_inverseLaplaceBounded_atTop`), Fubini interchange (`fubini_inverseLaplaceBounded`), oscillatory Dirichlet kernel (`integral_cexp_Icc_dirichlet`, `integral_cexp_Icc_eq_sinc`, `inverseLaplaceBounded_eq_sinc`), Dirichlet cutoff and Heaviside step limit (`dirichletCutoff`, `heaviside`, `hasDerivAt_dirichletCutoff_scaled`, `exists_abs_dirichletCutoff_le`, `tendsto_dirichletCutoff_atTop`, `tendsto_dirichletCutoff_atBot`, `tendsto_dirichletCutoff_mul`), integration by parts at infinity (`tendsto_weighted_zero_atTop`, `inverseLaplaceBounded_eq_ibp`), dominated-convergence inversion (`tendsto_dirichletCutoff_endpoint`, `tendsto_dirichletCutoff_integral`, `tendsto_inverseLaplaceBounded_self`, `isInverseLaplace_at`, `isInverseLaplace`), and a concrete non-degenerate joint-hypothesis witness (`isInverseLaplace_witness_t_mul_exp_neg`, for `f(t) = t e^{-t}` with `γ = 0` on `(0, ∞)`).
- `Papers/arxiv_2608_07384/HarmonicOscillator.lean` — Laplace-domain algebraic equation (`harmonic_oscillator_algebra`), closed form (`harmonic_oscillator_laplace_value`), identification with the exponential and trigonometric sine transforms (`harmonic_oscillator_laplace_eq`, `harmonic_oscillator_laplace_eq_sin`), and a concrete joint-hypothesis witness (`harmonic_oscillator_witness_sin`, for `y(t) = sin (ω t)`).

## Correspondence with `arXiv:2608.07384`

| Paper section / equation | Lean declaration(s) |
| :--- | :--- |
| §3.1 Abstract kernel, linearity & parameter addition | `laplaceKernel`, `fullLaplaceKernel`, `generalizedLaplaceTransform`, `generalizedLaplaceTransform_smul`, `generalizedLaplaceTransform_add`, `generalizedLaplaceTransform_add_param` |
| §3.2 Real axis, mapped measure & direct transforms (`eq:laplace`, `eq:finite-laplace`) | `realLine`, `realToRealLine`, `realLineToReal`, `muReal`, `muRealLine`, `realLaplaceTransform`, `realLaplaceTransform_eq`, `laplaceTransform`, `finiteLaplaceTransform`, `realLaplaceTransform_eq_laplaceTransform` |
| §2.1, §3.3 Truncation limit (`finite_laplace_tendsto_laplace`) | `tendsto_finiteLaplaceTransform` |
| §2.1, §3.4 Standard pairs & operational rules (`eq:one`–`eq:factor`) | `finiteLaplaceTransform_one`, `laplaceTransform_one`, `laplaceTransform_const`, `laplaceTransform_pow_div_factorial`, `laplaceTransform_pow`, `laplaceTransform_exp`, `sq_add_sq_eq_mul`, `sq_add_sq_ne_zero`, `laplaceTransform_cos`, `laplaceTransform_sin`, `laplaceTransform_sin_exp`, `laplaceTransform_exp_mul`, `laplaceTransform_comp_mul_left` |
| §2.2, §3.3 Derivatives & iterated derivatives (`eq:deriv-intro`, `eq:finite-deriv`, `eq:nth-deriv`) | `finiteLaplaceTransform_deriv`, `tendsto_cexp_mul_zero_of_integrable`, `laplaceTransform_deriv_of_tendsto`, `laplaceTransform_deriv`, `finiteLaplaceTransform_iteratedDeriv`, `laplaceTransform_iteratedDeriv` |
| §2.3, §3.5 Inverse transform definitions & limit (`eq:bromwich`, `eq:bounded-inverse`) | `imNbFromReals`, `inverseLaplaceKernel`, `inverseLaplaceAt`, `inverseLaplaceBounded`, `inverseLaplaceFunction`, `inverseLaplaceBounded_add`, `inverseLaplaceBounded_smul`, `inverseLaplaceAt_add`, `inverseLaplaceAt_smul`, `tendsto_inverseLaplaceBounded_atTop` |
| §2.3, §3.6 Fubini & sinc kernel (`eq:fubini-result`, `eq:complex-dirichlet`, `eq:sinc-kernel`) | `fubini_inverseLaplaceBounded`, `integral_cexp_Icc_dirichlet`, `integral_cexp_Icc_eq_sinc`, `inverseLaplaceBounded_eq_sinc` |
| §2.3, §3.7 Dirichlet cutoff, IBP & inversion (`eq:dirichlet-cutoff`, `eq:heaviside-limit`, `eq:inverse-ibp`, `IsInverseLaplace`) | `dirichletCutoff`, `heaviside`, `hasDerivAt_dirichletCutoff_scaled`, `exists_abs_dirichletCutoff_le`, `tendsto_dirichletCutoff_mul`, `tendsto_weighted_zero_atTop`, `inverseLaplaceBounded_eq_ibp`, `tendsto_dirichletCutoff_endpoint`, `tendsto_dirichletCutoff_integral`, `tendsto_inverseLaplaceBounded_self`, `isInverseLaplace_at`, `isInverseLaplace` |
| §1, §2.4, §3.8 Harmonic oscillator (`eq:oscillator`, `eq:oscillator-algebra`, `harmonic_oscillator_laplace_eq`) | `harmonic_oscillator_algebra`, `harmonic_oscillator_laplace_value`, `harmonic_oscillator_laplace_eq`, `harmonic_oscillator_laplace_eq_sin` |

## Formalization Notes

- **Dirichlet integral dependency:** The manuscript imports the Dirichlet integral from a companion development; this package proves the cutoff bounds and Heaviside limits (`exists_abs_dirichletCutoff_le`, `tendsto_dirichletCutoff_atTop`, `tendsto_dirichletCutoff_atBot`, `tendsto_dirichletCutoff_mul`) directly from the upstream Lean 4 formalization `TauCeti.Contour.tendsto_integral_sinc_atTop` and `Real.exists_norm_integral_sinc_le` under standard Lean axioms.
- **Strictly weakened / streamlined hypotheses:**
  - `realLaplaceTransform_eq` uses `MeasurableEmbedding.integral_map` and holds for arbitrary `f : ℝ → ℂ` without an explicit measurability hypothesis.
  - Standard transform pairs (`laplaceTransform_one`, `laplaceTransform_pow`, `laplaceTransform_exp`, `laplaceTransform_cos`, `laplaceTransform_sin`) prove integrability directly on their open half-planes of convergence rather than requiring external integrability hypotheses.
  - `laplaceTransform_deriv` derives the vanishing of `e^{-sT} f(T)` automatically from integrability of `f(t) e^{-st}` and `f'(t) e^{-st}` via `tendsto_cexp_mul_zero_of_integrable`, while `laplaceTransform_deriv_of_tendsto` also preserves the explicit boundary-limit interface.
  - In `isInverseLaplace`, integrability of `f(t) e^{-γt}` and `f'(t) e^{-γt}` is required only on `[0, ∞)` (`IntegrableOn ... (Ici 0)`) rather than on all of `ℝ`, and continuity and measurability of `f` are inferred from `Differentiable ℝ f`. The domain-restricted map `inverseLaplaceFunction` omits the unused proof argument while `isInverseLaplace` retains the integrability hypothesis `h_inv` on `S`.

## Related formalizations

- **Original Lean formalization (Daniel Goldberg, Antoine Vinciguerra)** — Original Lean formalization described in arXiv:2608.07384; this Lean 4 package is an independent AI-generated formalization from the paper.
