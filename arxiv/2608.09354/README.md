# A new example of crystalline-type measure with unit masses and an application to tiling of the real line by translates of a function (`arXiv:2608.09354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of Anton Tselishchev's paper
*A new example of crystalline-type measure with unit masses and an application to tiling of the
real line by translates of a function* (`arXiv:2608.09354v1`, 2026-08-10), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A new example of crystalline-type measure with unit masses and an application to tiling of the real line by translates of a function*
- **Author(s)**: Anton Tselishchev (St. Petersburg Department of Steklov Mathematical Institute)
- **Copyright**: Copyright © 2026 Anton Tselishchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09354 (`arXiv:2608.09354v1`); arXiv math.CA (2026); source file `cryst_and_tiling_v5.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Set $\omega_1 = 1$, $\omega_2 = \sqrt{2}$, $\omega_3 = \sqrt{3}$,
$a = (\omega_1 + \omega_2 + \omega_3) / 2$, $P = \omega_1 \omega_2 \omega_3 = \sqrt{6}$, and
$Q = \omega_1^2 + \omega_2^2 + \omega_3^2 = 6$. Define
$$\Lambda_1 = \{a + n_1 \omega_1 + n_2 \omega_2 + n_3 \omega_3 : n_1, n_2, n_3 \in \mathbb{Z}_+\}, \qquad \Lambda = \Lambda_1 \cup (-\Lambda_1).$$
The formalization establishes all results of `arXiv:2608.09354v1` on canonical Mathlib tempered
distributions `𝓢'(ℝ, ℂ)` (`TemperedDistribution ℝ ℂ`) and Schwartz functions `𝓢(ℝ, ℂ)`
(`SchwartzMap ℝ ℂ`) under standard Lean axioms:

1. **Growth and non-periodicity of $\Lambda$ (`ncard_lambdaSet_inter_Icc_le`, `not_isUniformlyDiscrete_lambdaSet`, `not_hasBoundedDensity_lambdaSet`, `not_isPeriodicSet_lambdaSet`)**:
   $\Lambda$ is not uniformly discrete (`¬ Metric.IsUniformlyDiscrete lambdaSet`), does not have bounded density, is not periodic (and is not a
   finite disjoint union of arithmetic progressions), and satisfies $\#(\Lambda \cap [-R, R]) = O(R^3)$.
2. **Distributional Fourier transform of $\delta_\Lambda$ (`fourier_deltaLambda_eq_rhsDistribution` and `dsupport_fourier_deltaLambda_eq_spectrumS`, Theorem 1.1)**:
   in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$,
   $$\widehat{\delta}_\Lambda = -\frac{1}{8\pi^2 P}\delta_0'' - \frac{Q}{24P}\delta_0 + \sum_{k \neq 0} \bigl(b_k \delta_k + c_k \delta_{k/\sqrt{2}} + d_k \delta_{k/\sqrt{3}}\bigr),$$
   with unconditional convergence in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ and distributional
   support $\operatorname{supp}(\widehat{\delta}_\Lambda) = S = \mathbb{Z} \cup (\frac{1}{\sqrt{2}}\mathbb{Z}) \cup (\frac{1}{\sqrt{3}}\mathbb{Z})$.
3. **Translational tiling of unbounded density by compactly supported Schwartz functions (`exists_compactSupport_schwartz_tiling`, Theorem 1.2)**:
   for every complex level $w \in \mathbb{C}$, there exists a nonzero compactly supported Schwartz
   function $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfying $\sum_{\lambda \in \Lambda} f(x - \lambda) = w$
   for every $x \in \mathbb{R}$, answering the open question of Kolountzakis and Lev.

## Section-to-Module Mapping

| Paper Section / Result (`cryst_and_tiling_v5.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1.1 (definition of $\Lambda$ and growth bound) | [`Papers/arxiv-2608.09354/Defs.lean`](Papers/arxiv_2608_09354/Defs.lean) | `omega1`, `omega2`, `omega3`, `shiftA`, `paramP`, `paramQ`, `lambdaOne`, `lambdaSet`, `spectrumS`, `HasBoundedDensity`, `TilesRealAtLevel`, `TilesRealEverywhereAtLevel`, `ncard_lambdaSet_inter_Icc_le`, `not_isUniformlyDiscrete_lambdaSet`, `not_hasBoundedDensity_lambdaSet`, `not_isPeriodicSet_lambdaSet`, `coeffB`, `coeffC`, `coeffD`, `abs_coeffB_le`, `abs_coeffC_le`, `abs_coeffD_le` |
| §1.1 & §2.1 (Theorem 1.1, spectral support $S$, tempered distributions $\delta_\Lambda$, right-hand side series, density reduction) | [`Papers/arxiv-2608.09354/Distribution.lean`](Papers/arxiv_2608_09354/Distribution.lean) | `summable_eval_lambdaSet`, `deltaLambda`, `summable_rhsTerm`, `rhsSeriesDistribution`, `rhsDistribution`, `dsupport_rhsDistribution_eq_spectrumS`, `fourier_deltaLambda_eq_rhs_of_eq_on_compactSupport_fourier` |
| §2.2 (Paley--Wiener extension, strip decay, contour shift, lower bounds on $\Phi$) | [`Papers/arxiv-2608.09354/PaleyWiener.lean`](Papers/arxiv_2608_09354/PaleyWiener.lean) | `paleyWienerExt`, `differentiable_paleyWienerExt`, `paleyWienerExt_ofReal`, `neg_four_pi_sq_mul_sq_mul_paleyWienerExt`, `exists_bound_paleyWienerExt_strip`, `integral_paleyWienerExt_mul_exp_add_I_mul_of_nonneg`, `phiTrig`, `inv_phiTrig_eq_upper`, `inv_phiTrig_eq_lower`, `norm_phiTrig_horiz_ge`, `exists_good_contour_radius` |
| §2.2.1 (rectangular boundary integral and direct geometric-series evaluation) | [`Papers/arxiv-2608.09354/ContourAndResidues.lean`](Papers/arxiv_2608_09354/ContourAndResidues.lean) | `rectBoundaryIntegral`, `rectBoundaryIntegral_eq_zero_of_differentiableOn`, `tendsto_rectBoundaryIntegral_paleyWiener_div_phiTrig`, `rectBoundaryIntegral_paleyWiener_div_phiTrig_tendsto_direct` |
| §2.2.2 (Residue Theorem setup, principal parts at $0$ and $k/\omega_j$, boundary integrals, local removable singularities) | [`Papers/arxiv-2608.09354/RemovableSingularities.lean`](Papers/arxiv_2608_09354/RemovableSingularities.lean) | `principalPartZero`, `principalPartNonzero`, `rectBoundaryIntegral_principalPartZero`, `rectBoundaryIntegral_principalPartNonzero`, `exists_holomorphic_sub_principalPartZero`, `exists_holomorphic_sub_simplePole` |
| §1.1 & §2.2.2 (Theorem 1.1, spectral support $S$, Residue Theorem on $\gamma_n$, dominated convergence) | [`Papers/arxiv-2608.09354/MainTheorem.lean`](Papers/arxiv_2608_09354/MainTheorem.lean) | `fourier_deltaLambda_eq_rhsDistribution`, `dsupport_fourier_deltaLambda_eq_spectrumS` |
| §1.2 & §3 (Theorem 1.2, translational tiling identity, eight-translate kernel, compactly supported antiderivative) | [`Papers/arxiv-2608.09354/Tiling.lean`](Papers/arxiv_2608_09354/Tiling.lean) | `exists_nonzero_compactSupport_schwartz_fourier_zero_ne`, `tilingKernelPre`, `fourier_tilingKernelPre`, `tilingKernelPre_ne_zero`, `antiderivSchwartz`, `tilesRealEverywhereAtLevel_of_rhsDistribution_fourier`, `exists_compactSupport_schwartz_tiling_of_fourier_eq`, `exists_compactSupport_schwartz_tiling` |
| Umbrella module | [`Papers/arxiv-2608.09354.lean`](Papers/arxiv_2608_09354/) | Re-exports all formalization modules above |
