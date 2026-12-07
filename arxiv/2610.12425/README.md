# On Large Drift Enhancement for the Relaxation Time of Averages

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alain-Sol Sznitman and Klaus Widmayer, *On Large Drift Enhancement for the Relaxation Time of Averages* (`arXiv:2610.12425v1`, submitted 2026-10-08).

## Formalization Notes

Formalized version: `arXiv:2610.12425v1` (`Enhancement_arXiv.tex`).

### 1. Omitted lower bound `u / λ_N < v` in Equation `(2.18)` (`Enhancement_arXiv.tex`, lines 557–560)

- **Source statement (`arXiv:2610.12425v1`, Section 2, Example 3, lines 557–560)**:
  Given even `N = 2n ≥ 8` and paired eigenvalues `1 = λ_1 = λ_2 < λ_3 = λ_4 < ⋯ < λ_{N-1} = λ_N`, the text states:
  > For `0 < v < u` such that `u / v ≠ λ_ℓ`, `1 ≤ ℓ ≤ N`, the space
  > `𝕏_{u,v} = {x ∈ ℝ^N; |x|^2 = u, |x|^2_1 = v}` (2.18)
  > is a smooth compact connected, submanifold of `ℝ^N`, see (A.10) of `[SzniWidm26b]`.

  *(Note also the subscript typographical slip `|x|^2_1 = v` in `(2.18)` for `|x|^2_{-1} = v`, which is written `|x|^2 = u, |x|^2_{-1} = v` on line 561 immediately below.)*

- **Note**:
  Because `λ_ℓ ≤ λ_N` for all `1 ≤ ℓ ≤ N` and `λ_ℓ > 0`, every `x ∈ ℝ^N` satisfies
  $$|x|_{-1}^2 = \sum_{\ell=1}^N \frac{x_\ell^2}{\lambda_\ell} \ge \frac{1}{\lambda_N} \sum_{\ell=1}^N x_\ell^2 = \frac{|x|^2}{\lambda_N}.$$
  Consequently, whenever `0 < v < u / λ_N` (even if `0 < v < u` and `u / v ≠ λ_ℓ` for every `1 ≤ ℓ ≤ N`), the set `𝕏_{u,v}` is empty rather than a nonempty smooth compact connected submanifold of `ℝ^N` (and at `v = u / λ_N`, `𝕏_{u,v}` collapses to a 1-dimensional circle rather than an `(N - 2)`-dimensional submanifold). The required parameter range (matching `(A.10)` of `[SzniWidm26b]`) is `u / λ_N < v < u` (in 0-indexed notation, `u / λ_{N-1} < v < u`).

- **Lean counterexample & amended statement (`Papers/arxiv_2610_12425/EnergyEnstrophyExample.lean`)**:
  - `EnergyEnstrophySpectrum.energyEnstrophyManifold_empty_of_lt_div`: proves `E.energyEnstrophyManifold u v = ∅` whenever `v < u / E.topLam`.
  - `errata_2_18_empty_counterexample`: exhibits `N = 8` (`n = 4`), `1 = λ_0 = λ_1 < 2 = λ_2 = λ_3 < 3 = λ_4 = λ_5 < 4 = λ_6 = λ_7`, `u = 10`, `v = 1`, where `0 < v < u` and `u / v = 10 ≠ λ_ℓ` for all `ℓ`, yet `canonicalSpectrum8.energyEnstrophyManifold 10 1 = ∅`.
  - `EnergyEnstrophySpectrum.exists_pos_mem_energyEnstrophyManifold`: proves that under the amended hypothesis `u / E.topLam < v < u`, there exists an explicit point `x⁰ ∈ E.energyEnstrophyManifold u v` with strictly positive coordinates `0 < x⁰ ℓ` for every `ℓ`.

## Source & Attribution

- **Title**: *On Large Drift Enhancement for the Relaxation Time of Averages*
- **Author(s)**: Alain-Sol Sznitman, Klaus Widmayer
- **Copyright**: Copyright © 2026 Alain-Sol Sznitman, Klaus Widmayer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12425 (`arXiv:2610.12425v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2610_12425/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses:

- **Section 1 (Complete)**: The full abstract Hilbert-space framework `(1.1)`–`(1.4)`, variational singular value gap `(1.5)`, Lemma 1.1 (`(1.6)`), Proposition 1.2 (`(1.11)`–`(1.12)`), Theorem 1.3 (`(1.17)`–`(1.23)`), semigroup generation via Lax–Milgram and Lumer–Phillips, energy dissipation `(1.24)`–`(1.26)`, mild-solution identity `(1.27)`, two-sided relaxation-time bounds `(1.33)`–`(1.34)`, and Theorem 1.4 (`(1.35)`–`(1.37)`).
- **Section 2, Example 1 (Complete)**: The irrational shear `Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²; ℝ)` (`(2.1)`), constructed on the genuine zero-average `L²` space over `𝕋² = (ℝ / 2πℤ)²` with its real trigonometric orthonormal Hilbert basis, PDE bridge theorems equating `D` and `B` with classical `Δ` and `∂_x + α ∂_y` on `(2πℤ)²`-periodic `C²` functions, and proofs of both `lim_{a → ∞} \overline{τ}_{rel}(a) = 0` and `inf_{a ≥ 0} τ_{rel}(a) ≥ 1 / λ_0 > 0`.
- **Section 2, Example 2 (`(2.2)`, `(2.4)`–`(2.13)`, `(2.15)`–`(2.16)`)**: Construction of the Diophantine sequence `(2.4)`–`(2.5)` for any positive Liouville number (witnessed by `liouvilleNumber 2`), `(2πℤ)²`-periodic potential `u ∈ C(𝕋²) \ H¹(𝕋²)` `(2.6)`–`(2.10)`, `C^∞`-smooth `(2πℤ)²`-periodic profile `v` (`(2.7)`, `(2.10)`), `C^∞`-smooth `(2πℤ)³`-periodic incompressible vector field `b(x, y) = (v(y), 1, -α)` `(2.11)`–`(2.12)`, ODE generation and trajectory uniqueness `d/dt Φ_t = b(Φ_t)` (`(2.2)`, `(2.13)`), continuous non-constant flow invariant `F(x, y) = exp(i(x - u(y)))` along every ODE trajectory `(2.13)`, integrating-factor identity `(2.15)`–`(2.16)` along `y_0 = (1, -α)`, Fourier-mode rigidity, and `H¹(𝕋²)` mode-coefficient vanishing `g_m(y) = c_m e^{-i m u(y)} ∈ H¹(𝕋²) → c_m = 0` for `m ≠ 0`. The `L²(𝕋³)` Fourier-series expansion `(2.14)` and `L²(𝕋²)` irrational-rotation ergodicity step reducing `G ∈ H¹(𝕋³), b · ∇ G = 0` (`(2.3)`) to `g_m(y) = c_m e^{-i m u(y)}` are outside the scope of this formalization.
- **Section 2, Example 3 (Core algebraic, geometric, and graph-theoretic results)**: Paired eigenvalue spectrum, energy and enstrophy `(2.17)`, energy-enstrophy manifold `𝕏_{u,v}` `(2.18)`, divergence-free Euler-type fields `T_J` and rotations `R_i` (`(2.19)`–`(2.21)`), drift field `ℬ` (`(2.24)`), support graph on active triples `𝒥^s`, conserved component energy `F_S` (`(2.27)`–`(2.28)`), `3 × 3` gradient determinant test, and explicit two-point non-constancy of `F_S` on `𝕏_{u,v}` (`(2.26)`). Differential-geometric smoothness/compactness of `𝕏_{u,v}` and hypoelliptic self-adjointness of `𝒟` on `L²(μ_{u,v})` (cited from `[SzniWidm26b]` in `(2.22)`–`(2.23)`) are outside the scope of this formalization.

## Module Inventory & Source Correspondence

| Module | Source Section / Equations | Key Declarations |
| --- | --- | --- |
| [`AbstractSetup.lean`](Papers/arxiv_2610_12425/AbstractSetup.lean) | Sec. 1, `(1.1)`–`(1.5)` | `AbstractSetup`, `memH1`, `memH2`, `normH1`, `normH2`, `diffusionOp`, `L`, `singularValueGapSq`, `lowestSingularValue` |
| [`SemigroupGeneration.lean`](Papers/arxiv_2610_12425/SemigroupGeneration.lean) | Sec. 1, `(0.1)`–`(0.2)`, `(1.24)`–`(1.34)` | `isMDissipative_generatorOp`, `semigroup`, `orbit`, `inner_orbit_ge_of_B_eq_zero`, `L_integral_orbit_eq_sub`, `relaxationTime`, `avgOperator`, `relaxationTimeAvg`, `two_mul_sub_exp_div_le_relaxationTimeAvg`, `relaxationTimeAvg_le_two_mul_exp_div` |
| [`MainTheorem.lean`](Papers/arxiv_2610_12425/MainTheorem.lean) | Sec. 1, Lemma 1.1, Prop. 1.2, Thm. 1.3, Thm. 1.4 (`(1.6)`–`(1.23)`, `(1.35)`–`(1.37)`) | `exists_minimizer_singularValueGapSq`, `singularValueGapSq_pos`, `singularValueGapSq_ge_sub_sq_add`, `singularValueGapSq_add_ge`, `bddAbove_singularValueGapSq_of_exists_ker`, `exists_ker_of_not_tendsto_singularValueGapSq`, `tendsto_singularValueGapSq_atTop_iff`, `bddAbove_singularValueGapSq_of_not_tendsto`, `tendsto_relaxationTimeAvg_atTop_iff`, `exists_pos_lower_bound_relaxationTimeAvg` |
| [`TorusL2.lean`](Papers/arxiv_2610_12425/TorusL2.lean) | Sec. 2, Example 1 & 2 | `Torus1`, `Torus2`, `Torus3`, `haarTorus1`, `haarTorus2`, `L2Torus2`, `L2ZeroTorus2`, `IsPosFreq2`, `freq2`, `cosModeFun`, `sinModeFun`, `torus2FourierBasis` |
| [`TorusExamples.lean`](Papers/arxiv_2610_12425/TorusExamples.lean) | Sec. 2, Example 1 `(2.1)` | `torus2Eigenval`, `shearFreq2`, `torus2ShearOp`, `torus2ShearSetup`, `liftTorus2Zero_memH2`, `torus2ShearSetup_D_eq_laplacian2D`, `torus2ShearSetup_B_eq_shearDeriv2D`, `torus2ShearSetup_ker_trivial`, `torus2Shear_tendsto_relaxationTimeAvg`, `torus2Shear_inf_relaxationTime_pos` |
| [`LiouvilleFlowExample.lean`](Papers/arxiv_2610_12425/LiouvilleFlowExample.lean) | Sec. 2, Example 2 `(2.2)`, `(2.4)`–`(2.13)`, `(2.15)`–`(2.16)` | `exists_liouville_approx_seq`, `liouvillePotentialU`, `liouvilleDriftV`, `continuous_liouvillePotentialU`, `liouvillePotentialU_not_H1`, `hasDerivAt_liouvillePotentialU_dir`, `contDiff_liouvilleDriftV`, `contDiff_liouvilleVectorField`, `liouvilleVectorField_div_free`, `hasDerivAt_liouvilleFlow`, `liouvilleFlow_eq_of_hasDerivAt`, `liouvilleInvariant_flow_invariant`, `liouvilleInvariant_eq_const_of_hasDerivAt`, `liouvilleInvariant_periodic`, `hasDerivAt_exp_mul_liouvilleMode`, `liouville_fourier_mode_vanish`, `liouville_mode_coeff_eq_zero_of_H1` |
| [`EnergyEnstrophyExample.lean`](Papers/arxiv_2610_12425/EnergyEnstrophyExample.lean) | Sec. 2, Example 3 `(2.17)`–`(2.28)` | `EnergyEnstrophySpectrum`, `energySq`, `enstrophySq`, `energyEnstrophyManifold`, `exists_pos_mem_energyEnstrophyManifold`, `eulerFieldT_identities`, `rotationFieldR_identities`, `supportGraph`, `componentSupport`, `componentEnergy_drift_zero`, `gradientDet_nonzero`, `exists_nontrivial_conserved_component`, `componentEnergy_nonconst_on_manifold` |
