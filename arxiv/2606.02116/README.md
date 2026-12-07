# Retraction-Based Regression Methods on Riemannian Manifolds (`arXiv:2606.02116v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Retraction based regression methods on
Riemannian manifolds*, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

### 1. Initial covariant stationarity hypothesis in Theorem 3.2 (`Chapters/retraction_regression.tex`, lines 98–168)

- **Source location (`arXiv:2606.02116v1`)**: Theorem 3.2, `Chapters/retraction_regression.tex`, lines 98–168 (proof lines 155–166).
- **Note**: Theorem 3.2 states that for any smooth retraction `R : TM → M`, connection with covariant derivative `∇` and connector `K`, and associated vector transport `𝒯 : TM ⊕ TM → TM` (citing Absil–Mahony–Sepulchre 2008, where a vector transport satisfies `𝒯_{0_x} = \mathrm{id}_{T_x M}` and smoothness), the map
  `ℛ_{(x, v)}(ξ) = (R_x(ξ^{\mathrm{hor}}), 𝒯_{ξ^{\mathrm{hor}}}(v + ξ^{\mathrm{ver}}))`
  is a retraction on `TM`. In the proof (`retraction_regression.tex:161–163`), the difference quotient
  `\lim_{t → 0} t⁻¹ (\mathcal{P}_{t, 0}^{\gamma_ξ}(𝒯_{t ξ^{\mathrm{hor}}}(v)) - v)`
  is claimed to vanish. However, by definition of parallel transport differentiation, this limit equals `(D_t 𝒯_{x, t ξ^{\mathrm{hor}}}(v))|_{t=0}`, which need not vanish for a general vector transport `𝒯` (even though `𝒯_{x, 0_x} = \mathrm{id}_{T_x M}` fixes the value at `t = 0`).
- **Counterexample (verified in Lean)**: On `M = ℝ` with the flat Levi–Civita connection, standard addition retraction `R_x(η) = x + η`, and smooth global vector transport `𝒯_{x, η}(ξ) = (1 + η)ξ` (which satisfies `𝒯_{x, 0}(ξ) = ξ` and smoothness), at `z = (0, 1) ∈ Tℝ` and horizontal tangent vector `ξ = (1, 0) ∈ T_{(0, 1)} Tℝ` we have `K_z(ξ) = 0`, whereas `K_z((dℛ_z)_{0_z}(ξ)) = 1 ≠ 0` (`Papers.arxiv_2606_02116.theorem_retraction_tangent_bundle_counterexample`, proved via `RiemannianGeometry.tangentBundleRetraction_scaling_counterexample`).
- **Amended statement (formalized)**: Adding initial covariant stationarity `IsInitiallyParallelTransport cov R T`, i.e., `(D_t 𝒯_{x, tη}(v))|_{t=0} = 0` along `t ↦ R_x(tη)` for all `x ∈ M` and `η, v ∈ T_x M` (together with `C^n` regularity of the retraction `R`, vector transport `𝒯`, and covariant derivative `∇`, specialized to the Levi–Civita connection in `theorem_retraction_tangent_bundle_leviCivita`), makes `ℛ` a `C^n` retraction on `TM`; moreover, initial covariant stationarity is both necessary and sufficient (`Papers.arxiv_2606_02116.theorem_retraction_tangent_bundle` and `Papers.arxiv_2606_02116.theorem_retraction_tangent_bundle_iff`).

### 2. Minor routine adjustments in compiled equations

- **Section 3, Eq. `(9)` (`Chapters/retraction_regression.tex`, line 60)**: The prose summary following `(9)` writes `\grad f_i(x, v) = (dh_i)_{(x, v)}^*(h_i(x, v))`, omitting the factor `2` from `(df_i)_{(x, v)}(δ) = 2 g_{y_i}((dh_i)_{(x, v)}(δ), h_i(x, v))` in `(9)`; the objective gradient `(10)` includes the `1/2` factor from `ℱ_R`, so `(10)` holds verbatim (`sasakiGradient_retractionObjective`).
- **Section 3, Eq. `(11)` (`Chapters/retraction_regression.tex`, line 74)**: The summation index upper bound is written `n` (the ambient Euclidean dimension) rather than `m` (the number of data points), and `(8)` writes `i ∈ {1, ..., n}` (`retraction_regression.tex:44`). Formalized with the data-set cardinality `m` (`embeddedGradientFormula`, `embedded_gradient_objective`).
- **Section 4 (`Chapters/application.tex`, lines 37–41 & 66–71)**: Second-order differentiation of `φ_p(x) = ∑_{i=1}^n |x_i|^p` (`Hess φ_p` and `J_ψ`) requires `2 ≤ p` for Fréchet differentiability of `x ↦ |x|^{p-1} \operatorname{sign}(x)` at coordinate hyperplanes `x_i = 0` (`lpSphereTangentBundleJacobian`), while first-order `C^1` submanifold and retraction properties hold for all `1 < p`. In addition, the partial derivative displays in lines 66–71 write `∂_{x_j} g_i(x, v)` and `∂_{v_j} g_i(x, v)` for the residual map denoted `h_i` in lines 48–50 (`hasFDerivAt_lpSphereResidualMap_fst`, `fderiv_lpSphereResidualMap_snd_eq_smul_fst`).

## Source & Attribution

- **Title**: *Retraction based regression methods on Riemannian manifolds*
- **Author(s)**: Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker
- **Copyright**: Copyright © 2026 Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02116 (`arXiv:2606.02116v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

The formalization covers the mathematical definitions, propositions, theorems, coordinate gradient
derivations, and `ℓ_p`-sphere specializations in Sections 2–4 of `arXiv:2606.02116v1`, built on
canonical Mathlib and TauCeti manifold/Riemannian-geometry carriers (`TangentBundle`,
`RiemannianBundle`, `leviCivitaConnection`, `mgradient`, `riemannianExp`, `riemannianLog`,
`regularLevelChartedSpace`, `Metric.sphere`) and four reusable Riemannian-geometry modules in
`PaperLib.Geometry.Riemannian`:

- `PaperLib.Geometry.Riemannian.SasakiMetric`: connection connectors `K_z`, horizontal/vertical
  splitting `T_z(TM) ≃L[ℝ] T_x M × T_x M`, curve splitting velocities, and the bundled `C^n` Sasaki
  metric `g^S`.
- `PaperLib.Geometry.Riemannian.TangentRetraction`: `C^n` retractions on `TM`, invertible
  retraction charts via the manifold inverse function theorem, retraction-based distances
  `dist^R_x`, and exponential/logarithmic specialization on normal balls.
- `PaperLib.Geometry.Riemannian.VectorTransportRetraction`: `C^n` vector transports associated
  with a retraction, initial covariant stationarity `(D_t 𝒯_{x, tη}(v))|_{t=0} = 0`, and the
  induced candidate retraction `ℛ` on `T(TM)` together with its necessary and sufficient initial
  covariant stationarity criterion.
- `PaperLib.Geometry.Riemannian.LpSphereRetraction`: `ℓ_p`-norm potential `φ_p`, Euler's
  identity, Hessian `Hess φ_p`, tangent-bundle defining map `ψ_p` (`p ≥ 2`), normalization
  retraction `R_x(v) = (x + v) / ‖x + v‖_p`, explicit open-hemisphere inverse `R_x⁻¹`, and
  differentiated normalization transport for all `1 < p` (Fréchet derivative `(dR_x)_η = 𝒯_{x, η}`,
  tangent-space membership `𝒯_{x, η}(ξ) ∈ T_{R_x(η)} S_p^{n-1}`, zero-consistency `𝒯_{x, 0}(ξ) = ξ`,
  and `p = 2` Euclidean orthogonal-projection specialization).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms. Scope notes:

1. **Theorem 3.2 (`theorem_retraction_tangent_bundle` / `theorem_retraction_tangent_bundle_iff`)**:
   Includes the initial covariant stationarity hypothesis `(D_t 𝒯_{x, tη}(v))|_{t=0} = 0`
   (`IsInitiallyParallelTransport`) together with `C^n` regularity of the retraction `R`, vector
   transport `𝒯` (`IsVectorTransport`), and covariant derivative `∇` (specialized to the
   Levi-Civita connection in `theorem_retraction_tangent_bundle_leviCivita`); sharpness is
   established by `theorem_retraction_tangent_bundle_counterexample` (see `## Formalization Notes`).
2. **Second-order `ℓ_p`-sphere regularity**: First-order `C^1` regular level-set submanifold
   structure on `S_p^{n-1}`, normalization retraction, inverse retraction, and differentiated
   vector transport hold for all `1 < p`; second-order differentiation of `∇φ_p` and the
   tangent-bundle Jacobian `J_ψ` (`lpSphereTangentBundleJacobian`) assumes `2 ≤ p`.
3. **Section 4.1 numerical benchmarks**: Empirical Pymanopt experiments on synthetic noisy datasets
   (`Tables 1–2`, `Figures 1–3`) are not formalized; instead, `sphereTwoRegressionWitness` and
   `sphereTwo_mgradient_zero_witness` verify non-emptiness of `V`, zero objective value, and
   vanishing Riemannian gradient `mgradient` at a synthetic ground-truth trajectory on `S² = S_2²`.

## Module Map

| Source section | Module | Main formalized declarations |
|:--- |:--- |:--- |
| Root re-export | `Papers.arxiv_2606_02116` (`Papers/arxiv_2606_02116.lean`) | Re-exports `RegressionFramework` and `EmbeddedRegression` |
| Section 3 (`retraction_regression.tex`: Eq. `(5)`–`(10)`, Prop. 3.1, Thm. 3.2) | `Papers.arxiv_2606_02116.RegressionFramework` | `RegressionDataSet`, `geodesicModel`, `geodesicObjective`, `retractionModel`, `feasibleDomain`, `retractionObjective`, `prop_well_posed`, `mfderiv_summandObjective`, `sasakiGradient_retractionObjective`, `exponential_adjoint_specialization`, `theorem_retraction_tangent_bundle`, `theorem_retraction_tangent_bundle_leviCivita`, `theorem_retraction_tangent_bundle_iff`, `theorem_retraction_tangent_bundle_counterexample` |
| Section 2, Section 3 & Section 4 (`preliminaries.tex`, `retraction_regression.tex` Eq. `(11)`, `application.tex`) | `Papers.arxiv_2606_02116.EmbeddedRegression` | `embedded_covariantDerivative_inner_eq`, `embedded_gradient_eq_starProjection`, `orthProjMatrix`, `orthProjMatrix_mulVec_eq_starProjection_ker`, `isUnit_det_mul_transpose_of_surjective`, `hasFDerivAt_tangentBundleDefiningMap_general`, `tangentBundleJacobianMatrix`, `embeddedGradientFormula`, `embedded_gradient_objective`, `embedded_gradient_objective_from_sasaki`, `isRegularValue_lpPotential_one`, `lpUnitSphereChartedSpace`, `isManifold_lpUnitSphere`, `isSmoothEmbedding_coe_lpUnitSphere`, `lpUnitSphere_two_eq_sphere`, `lpSphere_feasible_and_residual_eq`, `lpSphereTangentBundleJacobian`, `hasFDerivAt_lpSphereResidualMap_fst`, `fderiv_lpSphereResidualMap_snd_eq_smul_fst`, `lpSphereDiffNormalizationTransport`, `hasFDerivAt_lpSphereNormalizationRetraction`, `lpSphereDiffNormalizationTransport_mem_lpTangentSubspace`, `lpSphereDiffNormalizationTransport_zero`, `lpSphereDiffNormalizationTransport_two`, `sphereTwoRegressionWitness`, `sphereTwo_mgradient_zero_witness` |
