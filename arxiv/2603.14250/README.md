# Lower and Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Maha Daoud and Hichem Hajaiej, *"Lower and Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian"* (`arXiv:2603.14250v2`), proving all main definitions, propositions, lemmas, theorems, remarks, and corollaries under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Summary

The paper establishes leading-order Berezin–Li–Yau lower bounds and Kröger-type upper bounds for partial sums $\sum_{j=1}^k \lambda_j^{s+\ln}(\Omega)$ of Dirichlet eigenvalues of the fractional-logarithmic Laplacian $(-\Delta)^{s+\ln}$ (with Fourier symbol $|\xi|^{2s} \ln |\xi|^2$, $0 < s < 1$) on bounded open domains $\Omega \subset \mathbb{R}^n$:

1. **Weyl Constants & Karamata Tauberian Summation (`Definition 2.1`, `Propositions 2.2–2.3`)**:
   - Formulates slow variation at infinity (`IsSlowlyVaryingAtInf`), proves Karamata's Tauberian theorem for power series (`proposition_2_2`) from the PaperLib Karamata integral/series infrastructure, and deduces the Weyl partial-sum asymptotic law (`proposition_2_3`)
     $$\sum_{j=0}^{k-1} \lambda_j \sim \frac{2}{n+2s}(2\pi)^{2s}(\omega_n |\Omega|)^{-2s/n} k^{1+2s/n} \ln k \quad (k \to \infty).$$
2. **Berezin–Li–Yau Lower Bound (`Lemma 2.4`, `Theorem 2.5`, `Remark 2.6`, `Corollary 2.7`)**:
   - Proves the symbol-moment lower bounds on measurable functions $0 \le f \le M_1$ (`lemma_2_4_global`, `lemma_2_4_lower`, `lemma_2_4_asymptotic`), yields the non-asymptotic and large-$k$ Berezin–Li–Yau eigenvalue sum lower bounds (`theorem_2_5_global`, `theorem_2_5`), separates the leading $k^{1+2s/n}\ln k$ term (`remark_2_6_decomp`, `remark_2_6_asymptotic`), and derives explicit positivity thresholds for $\sum_{j=0}^{k-1} \lambda_j$, $\lambda_{k-1}$, and $\lambda_0$ (`corollary_2_7_i`, `corollary_2_7_ii`).
3. **Cutoff Plane-Wave Estimates & Kröger-Type Upper Bound (`Lemma 3.1`, `Theorem 3.2`)**:
   - Constructs the quintic $C^2$ boundary-layer cutoff $w_\sigma(x) = \eta_0(\operatorname{dist}(x, \partial\Omega)/\sigma)$, establishes interior volume bounds `(3.1)`–`(3.2)` and Plancherel $H^1$ gradient bounds (`CutoffEstimates.lean`), derives the singular-kernel representation of $|\xi|^{2s}\ln|\xi|^2$ and uniform-in-$z$ Fubini–Plancherel remainder bound (`FracLogKernel.lean`), and establishes the three-regime polar-coordinate boundary-layer kernel estimate (`BoundaryLayerEnergy.lean`).
   - Evaluates the ball symbol integral $\mathcal{M}_{s,\ln}(r)$ (`(3.4)`) and proves the full active `Lemma 3.1` in `RemainderEstimates.lean`: the exact decomposition `(3.3)`, positivity `(3.4)`, three-regime $O(r^n)$ bound `(3.5)` (`lemma_3_1`), and coupled remainder bound `(eq:psi-coupled)` (`lemma_3_1_coupled`) for $\sigma = c_0 r^{-\beta}$ with $0 < \beta < \min\{1, 2s\}$.
   - Combines the averaged Rayleigh–Ritz projection estimates (`eq:rayleigh-upper`, `eq:denominator-upper`, `eq:numerator-upper` in `RayleighRitz.lean`, `PlaneWaveProjection.lean`, `PlaneWaveEnergy.lean`, and `BallRayleighRitz.lean`) with `lemma_3_1_coupled` (`\beta = \frac{1}{2}\min\{1,2s\}`, `\alpha = 1 - \beta/n`) to establish the Kröger-type upper bound (`theorem_3_2` in `UpperBound.lean`):
     $$\sum_{j=0}^{k-1} \lambda_j \le \frac{2}{n+2s}(2\pi)^{2s}(\omega_n |\Omega|)^{-2s/n} k^{1+2s/n} \ln k + C\,k^{1+2s/n}$$
     for all $k > \frac{\omega_n |\Omega|}{(2\pi)^n}\exp\!\bigl(\frac{n}{n+2s}\bigr)$ under the boundary-layer volume hypothesis $|\Omega_t| \le C_\Omega t$ for $0 < t \le t_0$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Section-to-Module Map

| Source Section / Item (`arXiv:2603.14250v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 84–240`), Section 2 (`Definition 2.1`, `lines 246–252`; `Propositions 2.2–2.3`, `lines 263–365`) | `Papers/arxiv_2603_14250/Constants.lean` | `unitBallVolume`, `weylConstant`, `fracWeylConstant`, `weylAsymptoticCoeff`, `weylSumLeadingCoeff`, `IsSlowlyVaryingAtInf`, `proposition_2_2`, `proposition_2_3` |
| Section 2 (`Lemma 2.4`, `lines 367–552`; `Theorem 2.5`, `lines 554–683`; `Remark 2.6`, `lines 685–712`; `Corollary 2.7`, `lines 714–811`) | `Papers/arxiv_2603_14250/LowerBound.lean` | `lemma_2_4_global`, `lemma_2_4_lower`, `lemma_2_4_asymptotic`, `theorem_2_5_global`, `theorem_2_5`, `remark_2_6_decomp`, `remark_2_6_asymptotic`, `corollary_2_7_i`, `corollary_2_7_ii` |
| Section 3 (`lines 815–863`, equations `(3.1)`–`(3.2)`) | `Papers/arxiv_2603_14250/CutoffEstimates.lean` | `stdCutoff`, `boundaryLayer`, `domainCutoff`, `integral_domainCutoff_sq_bounds`, `integral_norm_sq_mul_bochnerFourier_le_of_lipschitz` |
| Section 3 (`Lemma 3.1`, Step 4, `lines 1155–1266`) | `Papers/arxiv_2603_14250/BoundaryLayerEnergy.lean` | `integrable_domainCutoff_sub_shift_sq`, `boundaryLayer_kernel_integral_bound` |
| Section 3 (`Lemma 3.1`, Steps 1–4, `lines 981–1163`) | `Papers/arxiv_2603_14250/FracLogKernel.lean` | `exists_fracLogKernel_repr`, `abs_integral_fracLogSymbol_sub_planeWave_le` |
| Section 3 (`Lemma 3.1`, `lines 912–971`, equations `(3.3)`–`(3.5)`, `eq:psi-coupled`) | `Papers/arxiv_2603_14250/RemainderEstimates.lean` | `ballSymbolIntegral`, `planeWaveCutoff`, `cutoffRemainder`, `lemma_3_1`, `lemma_3_1_coupled` |
| Section 3 (`lines 1340–1375`, Step 1, Rayleigh–Ritz principle) | `Papers/arxiv_2603_14250/RayleighRitz.lean` | `rayleigh_ritz_orth` |
| Section 3 (`lines 1340–1407`, Step 2, `eq:denominator-upper`) | `Papers/arxiv_2603_14250/PlaneWaveProjection.lean` | `projCoeff`, `projPlaneWave`, `integral_norm_projCoeff_sq_le`, `projPlaneWave_l2_norm_sq` |
| Section 3 (`lines 1411–1500`, Step 3, `eq:numerator-upper`) | `Papers/arxiv_2603_14250/PlaneWaveEnergy.lean` | `projPlaneWave_energy_re` |
| Section 3 (`lines 1340–1375`, `eq:rayleigh-upper`) | `Papers/arxiv_2603_14250/BallRayleighRitz.lean` | `rayleigh_ritz_projPlaneWave_ball` |
| Section 3 (`lines 1505–1861`, `Theorem 3.2` Step 5 algebra) | `Papers/arxiv_2603_14250/UpperBoundAlgebra.lean` | `upperBound_denom_pos`, `upperBound_alpha_log_step` |
| Section 3 (`lines 1505–1861`, `Theorem 3.2` Step 5 main term) | `Papers/arxiv_2603_14250/UpperBoundEstimates.lean` | `upperBound_main_term_le` |
| Section 3 (`lines 1304–1861`, `Theorem 3.2`) | `Papers/arxiv_2603_14250/UpperBound.lean` | `theorem_3_2` |
| Umbrella re-export | `Papers/arxiv_2603_14250.lean` | Re-exports all modules above |

## Supporting PaperLib Modules

- `PaperLib/Analysis/Asymptotics/KaramataPowerSeries.lean`: Tauberian summation for sequences asymptotically equivalent to $c \cdot k^{\rho - 1} L(k)$ with $L$ slowly varying at infinity.
- `PaperLib/Analysis/FractionalSobolev/FractionalLogLaplacian.lean`: Fourier symbol $m_{s,\ln}(\xi) = \|\xi\|^{2s}\ln(\|\xi\|^2)$, ball integral $\mathcal{M}_{s,\ln}(r)$, global Berezin–Li–Yau symbol bound, Plancherel–Bessel Fourier bound, energy quadratic form $\mathcal{E}_{s,\ln}$, and Dirichlet spectral decomposition `IsFracLogDirichletSpectrum`.

## Source & Attribution

- **Title**: *Lower and Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian*
- **Author(s)**: Maha Daoud, Hichem Hajaiej
- **Copyright**: Copyright © 2026 Maha Daoud, Hichem Hajaiej (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14250 (`arXiv:2603.14250v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
