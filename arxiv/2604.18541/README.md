# The Role of Fourier Analysis in Two Dimensional Tomography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andre Mas, Fatma Terzioglu, and Ilse C. F. Ipsen,
*The Role of Fourier Analysis in Two Dimensional Tomography* (`arXiv:2604.18541v1`).

## Source & Attribution

- **Title**: *THE ROLE OF FOURIER ANALYSIS IN TWO DIMENSIONAL TOMOGRAPHY*
- **Author(s)**: Andre Mas, Fatma Terzioglu, Ilse C. F. Ipsen
- **Copyright**: Copyright © 2026 Andre Mas, Fatma Terzioglu, Ilse C. F. Ipsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18541 (`arXiv:2604.18541v1`); arXiv physics.optics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results, derivations, and operator identities in
Sections 1–3 and Appendix A of `arXiv:2604.18541v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- Attenuation functions $f : \mathbb{R}^2 \to \mathbb{R}$ and $f : \mathbb{R}^2 \to \mathbb{C}$
  are modeled on `EuclideanSpace ℝ (Fin 2)` using Mathlib's `SchwartzMap` (`𝓢(E, F)`),
  `TemperedDistribution` (`𝓢'(E, F)`), and `LineDeriv.lineDeriv`, together with `PaperLib`'s
  1D Heaviside/Dirac distributions and Poisson kernel (`Fourier.poissonKernel`) and `TauCeti`'s
  Cauchy approximate identity and Euclidean coordinate slicing.
- The physical-space divergent beam inversion formula `-∂_u 𝒳_u f = f` (`ftoc1`) is proved both
  for Schwartz functions (`neg_lineDeriv_dbtFixed_eq_of_schwartz`) and for `C^1` compactly
  supported functions (`neg_lineDeriv_dbtFixed_eq_of_hasCompactSupport`), as well as via the
  Fourier-domain distributional derivation (`neg_lineDeriv_dbtFixed_eq_of_fourier`).
- The distributional identity of Appendix A (`keyint` / `appendix_eq`) and Sections 2–3 (`ftdbt`,
  `deltavanish`, `ft_inv_dbt`, `bigvlteq`, `VLTimp*`, `VLTinv`, `VLTinv2`) are rigorously
  formalized via exponential regularization (`ε → 0⁺`), Cauchy principal value distributions
  (`pvInvTwoPiIDist`, `dirPVInvTwoPiI`), hyperplane Dirac distributions (`hyperplaneDelta`), and
  Fubini/dominated-convergence arguments on Schwartz functions.
- Expository remarks in Section 1 (e.g., MATLAB Shepp–Logan test image in Fig. 1),
  literature/numerical-FFT discussions in Sections 3.2–3.3, and the summary in Section 4 contain
  no formal mathematical claims beyond the inversion theorems and are out of scope.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2604_18541.lean`](Papers/arxiv_2604_18541/) | Umbrella | Imports all four paper modules |
| [`Papers/arxiv_2604_18541/Defs.lean`](Papers/arxiv_2604_18541/Defs.lean) | Sections 1 & 3 | `dbt`, `dbtFixed`, `regDbtFixed`, `vline`, `vlineFixed`, `bisectorVec`, `vlineScale`, compact-support reduction, direct FTC inversion, temperate growth, `dbtDist`, `vlineDist` |
| [`Papers/arxiv_2604_18541/Appendix.lean`](Papers/arxiv_2604_18541/Appendix.lean) | Appendix A | Regularized exponential integral `integral_cexp_reg_Ioi`, Poisson kernel limit `tendsto_integral_re_reg_kernel`, principal value distribution `pvInvTwoPiIDist`, `fourierInv_heavisideReal` |
| [`Papers/arxiv_2604_18541/DivergentBeam.lean`](Papers/arxiv_2604_18541/DivergentBeam.lean) | Section 2 | `fourier_eq_integral_inner`, `fourier_lineDerivOp_apply`, `regDbtDist`, `orthoRotEquiv`, `hyperplaneDelta`, `dirPVInvTwoPiI`, `fourier_dbtDist`, `smulLeftCLM_inner_hyperplaneDelta`, `fourier_neg_lineDeriv_dbtDist`, `neg_lineDeriv_dbtFixed_eq_of_fourier` |
| [`Papers/arxiv_2604_18541/VLine.lean`](Papers/arxiv_2604_18541/VLine.lean) | Section 3 | Pointwise V-line multiplier algebra (`vline_rational_sum`, `vline_rational_mul_two_pi_I`, `vline_fourier_multiplier_solve`), `fourier_vlineDist`, `fourier_lineDeriv_vlineDist_eq`, bisector ray integrability, `lineDeriv_second_vlineFixed_eq`, `vline_inversion_integral`, `vline_inversion`, `vline_inversion_real`, `exists_nondegenerate_vline_example` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2604_18541`
- `lake exe axioms --module Papers.arxiv_2604_18541`
