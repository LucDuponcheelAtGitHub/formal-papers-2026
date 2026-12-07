# Cylindrical Generalized Ricci Solitons in Three Dimensions (`arXiv:2606.03983`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three dimensions* (`arXiv:2606.03983`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cylindrical generalized Ricci solitons in three dimensions*
- **Author(s)**: Miguel Pino Carmona
- **Copyright**: Copyright © 2026 Miguel Pino Carmona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03983 (`arXiv:2606.03983v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization note (`Proposition 2.1`)**: On noncompact manifolds, the steady gradient generalized Ricci soliton equations alone do not force $\beta := \delta^g H + \iota_{\nabla f} H$ to vanish or the dilaton functional $\Delta^g f + |\nabla f|_g^2 - |H|_g^2$ to be constant (see [Formalization Notes](#formalization-notes)). `PropTwoOneErratum.lean` proves the exact differential identity $d(\Delta^g f + |\nabla f|_g^2 - |H|_g^2)_p(v) = \langle \beta_p, \iota_v H_p \rangle_g$, the compact connected case, the smooth diagonal cylindrical case (via `Lemma 3.1`), and an explicit noncompact 3-dimensional counterexample; all subsequent cylindrical results (`Section 3.1` onward) hold without modification.
- **Formalization note (`Remark 5.2`)**: Remark 5.2 (Section 5.2, unlabeled, following the proof of Corollary 1.2) asserts that for fixed $k > 0$, the asymptotic cylinder radii satisfy $\phi_\infty \sim 2/\sqrt{\mathcal{C}}$ (blowing up) and $\psi_\infty \to 1$ as $\mathcal{C} \to 0^+$. In fact, for fixed $k > 0$, $\phi_\infty(k, \mathcal{C}) = 2/\sqrt{\mathcal{C} + k^2} \to 2/k$ and $\psi_\infty(k, \mathcal{C}) = \sqrt{\mathcal{C}}/\sqrt{\mathcal{C} + k^2} \to 0$ as $\mathcal{C} \to 0^+$ (see [Formalization Notes](#formalization-notes)); `Asymptotics.lean` proves both the true $\mathcal{C} \to 0^+$ limits (`tendsto_asymptotic_radii_nhdsGT_zero`) and the explicit refutation (`not_tendsto_asymptotic_radii_remark_five_two`), with no downstream impact.

## Module Structure

- [Papers/arxiv_2606_03983.lean](Papers/arxiv_2606_03983/): root export module re-exporting all ten submodules below.
- [ExplicitProfiles.lean](Papers/arxiv_2606_03983/ExplicitProfiles.lean): explicit $C = 0$ and $C > 0$ radial warping and potential profiles (`phiZero`, `psiZero`, `fZero`, `phiPos`, `psiPos`, `fPos`, `explicitPhi`, `explicitPsi`, `explicitF`), smoothness, parity, $C \to 0^+$ convergence (`tendsto_explicit_nhdsGT_zero`), direct reduced ODE verification (`isNormalizedCylindricalReducedODE_explicit`), constant-$f$ triviality (`eq_zero_of_explicitF_const`), and $C = 0$ derivative checks (`remark_sanityCheck_zero_C`, `Remarks 4.7–4.8`).
- [ExplicitIntegration.lean](Papers/arxiv_2606_03983/ExplicitIntegration.lean): radial reparametrization $\tau(t) = \int_0^t e^{f(s)}\,ds$, explicit integration of $A(\tau)$ (`orbitArea_invTauOf`, `Lemma 4.1`) and $\mu(\tau)$ (`warpRatio_invTauOf`, `Lemma 4.2`), $y(\tau)$ and radial completeness obstruction for $C < 0$ (`exp_f_invTauOf_eq_yProfile`, `finite_radial_diameter_of_neg_C`, `no_global_normalized_ode_of_neg_C`, `Proposition 4.3`), explicit $f(\tau)$ (`Proposition 4.4`) and $t(\tau)$ (`Corollary 4.5`), and uniqueness of normalized solutions on $[0, \infty)$ (`eq_explicit_of_isNormalizedCylindricalReducedODE`, `Proposition 4.6`).
- [AxisSmoothness.lean](Papers/arxiv_2606_03983/AxisSmoothness.lean): Hadamard even/odd smooth factorization (`even_contDiff_factor`, `odd_contDiff_factor`), smooth Cartesian extensions across the $z$-axis ($t = 0$) (`AxisMetricSmoothCond`, `AxisThreeFormSmoothCond`, `AxisPotentialSmoothCond`, `cartCylMetric`, `cartCylThreeForm`, `cartCylPotential`, `Lemma 2.2`), reduced ODE symmetries (`homothetyRescale`, `potentialShift`, `orientationReverse`), and normalization (`exists_normalized_soliton`, `Section 3.4`).
- [Completeness.lean](Papers/arxiv_2606_03983/Completeness.lean): monotonicity of $\psi$ and $L / \psi(L)$ (`strictAntiOn_explicitPsi`, `strictMonoOn_id_div_explicitPsi`), smooth global Riemannian manifold `SolitonManifold hk hC` (`TauCeti.WithMetric`), radial and axial distance bounds (`cylRad_le_dist`, `mul_abs_z_le_dist`), properness (`properSpace_soliton`), metric completeness (`completeSpace_soliton`), geodesic completeness via Hopf–Rinow (`isGeodesicallyCompleteAt_soliton`, `expDomain_eq_univ_soliton`), and radial classification (`theorem_main`, `Section 4.2`).
- [Asymptotics.lean](Papers/arxiv_2606_03983/Asymptotics.lean): $C = 0$ power-law decay (`Section 5.1`), $k \to 0$ trivial-flat limit (`tendsto_zero_C_profiles_at_zero_k`), $C > 0$ exponential asymptotics (`Section 5.2`), $C \to 0^+$ asymptotic radii limits and `Remark 5.2` refutation (`tendsto_asymptotic_radii_nhdsGT_zero`, `not_tendsto_asymptotic_radii_remark_five_two`), `Corollary 1.2` radial invariants (`corollary_asymptotics`), and parameter uniqueness (`remark_nonisometric_parameter_uniqueness`, `Remark 5.3`).
- [CylindricalCurvature.lean](Papers/arxiv_2606_03983/CylindricalCurvature.lean): diagonal warped cylindrical Levi-Civita connection (`diagModel_covDeriv`), Ricci tensor (`diagModel_ricciTensor_eq`), sectional and scalar curvature, Hessian (`diagModel_hessian_radial`), Laplace–Beltrami operator (`diagModel_laplaceBeltrami_radial`), smooth local-isometry transfer from `cylToCart` to `WithMetric (cartCylMetric ...)`, and $z$-axis scalar curvature continuity (`soliton_scalarCurvature_zAxis`, `Sections 3.2–3.3`).
- [CylindricalMaxwell.lean](Papers/arxiv_2606_03983/CylindricalMaxwell.lean): smooth cylindrical Hodge star, codifferential, interior product, Maxwell equation reduction on diagonal cylindrical manifolds (`h_eq_exp_mul_of_maxwell`, `maxwell_of_h_eq_exp_mul`), and vanishing of the gauge 2-form at the axis (`lemma_maxwell_cartCyl`, `Section 3.1` / `Lemma 3.1`).
- [PropTwoOneErratum.lean](Papers/arxiv_2606_03983/PropTwoOneErratum.lean): repaired `Proposition 2.1` (`prop_sgsolitonsaresgrs_repaired`, `prop_sgsolitonsaresgrs_compact`, `prop_sgsolitonsaresgrs_cartCyl`) and compiling noncompact 3-dimensional counterexample (`not_dilaton_const_of_isSteadyGradientGeneralizedRicciSoliton`).
- [GlobalSolitonBridge.lean](Papers/arxiv_2606_03983/GlobalSolitonBridge.lean): global `IsSteadyGradientGeneralizedRicciSoliton` equivalence on `cartCylMetric` (`isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff`), global soliton objects (`solitonThreeForm`, `solitonPotential`, `isSteadyGradientGeneralizedRicciSoliton_soliton`, `dilatonFunctional_soliton_eq`), full diagonal classification (`classification_diagonal_cylindrical_soliton`), constant-potential triviality (`h_eq_zero_of_const_potential`), and manifold-level `Theorem 1.1` (`theorem_main_global`).
- [GlobalInvariants.lean](Papers/arxiv_2606_03983/GlobalInvariants.lean): manifold-level `Corollary 1.2` asymptotics (`soliton_threeFormNormSq_cylToCart`, `corollary_asymptotics_global`) and `Remark 5.3` global pairwise non-isometry (`zTranslationIso`, `solitonManifold_nonisometric`).

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| `Theorem 1.1` (lines 128–148) | `theorem_main` (`Completeness.lean`), `theorem_main_global` (`GlobalSolitonBridge.lean`) |
| `Corollary 1.2` (lines 152–158) | `corollary_asymptotics` (`Asymptotics.lean`), `corollary_asymptotics_global` (`GlobalInvariants.lean`) |
| `Proposition 2.1` (lines 172–220) | `prop_sgsolitonsaresgrs_repaired`, `prop_sgsolitonsaresgrs_compact`, `prop_sgsolitonsaresgrs_cartCyl`, `not_dilaton_const_of_isSteadyGradientGeneralizedRicciSoliton` (`PropTwoOneErratum.lean`; see [Formalization Notes](#formalization-notes)) |
| `Lemma 2.2` (lines 236–258) | `axisMetricSmoothCond_of_cart`, `axisThreeFormSmoothCond_of_cart`, `axisPotentialSmoothCond_of_cart`, `cartCylMetric`, `cartCylThreeForm`, `cartCylPotential` (`AxisSmoothness.lean`) |
| `Section 3.1` & `Lemma 3.1` (lines 271–352) | `lemma_maxwell_cartCyl`, `h_eq_exp_mul_of_maxwell`, `maxwell_of_h_eq_exp_mul` (`CylindricalMaxwell.lean`) |
| `Sections 3.2–3.3` (lines 359–428) | `diagModel_ricciTensor_eq`, `diagModel_hessian_radial`, `diagModel_laplaceBeltrami_radial`, `cartCyl_ricciTensor_cylToCart`, `cartCyl_hessian_potential`, `cartCyl_laplaceBeltrami_potential` (`CylindricalCurvature.lean`), `isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff` (`GlobalSolitonBridge.lean`) |
| `Section 3.4` (lines 435–499) | `homothetyRescale`, `potentialShift`, `orientationReverse`, `exists_normalized_soliton` (`AxisSmoothness.lean`), `classification_diagonal_cylindrical_soliton` (`GlobalSolitonBridge.lean`) |
| `Lemma 4.1` (lines 547–584) | `orbitArea_invTauOf` (`ExplicitIntegration.lean`) |
| `Lemma 4.2` (lines 588–647) | `warpRatio_invTauOf` (`ExplicitIntegration.lean`) |
| `Proposition 4.3` (lines 651–736) | `exp_f_invTauOf_eq_yProfile`, `finite_radial_diameter_of_neg_C`, `no_global_normalized_ode_of_neg_C`, `tendsto_tOfTauExplicit_atTop` (`ExplicitIntegration.lean`) |
| `Proposition 4.4` (lines 740–774) | `tauMax_eq_pi_div_of_zero_C`, `tauMax_mem_Ioo_of_pos_C`, `yProfile_pos_on_Ico_tauMax`, `f_invTauOf_eq_log_yProfile` (`ExplicitIntegration.lean`) |
| `Corollary 4.5` (lines 778–805) | `integral_inv_yProfile_eq_tOfTauExplicit`, `invTauOf_eq_tOfTauExplicit` (`ExplicitIntegration.lean`) |
| `Proposition 4.6` (lines 809–862) | `eq_explicit_of_isNormalizedCylindricalReducedODE` (`ExplicitIntegration.lean`), `isNormalizedCylindricalReducedODE_explicit`, `tendsto_explicit_nhdsGT_zero` (`ExplicitProfiles.lean`) |
| `Remarks 4.7–4.8` (lines 864–916) | `eq_zero_of_explicitF_const`, `remark_sanityCheck_zero_C` (`ExplicitProfiles.lean`), `h_eq_zero_of_const_potential` (`GlobalSolitonBridge.lean`) |
| `Section 4.2` (Completeness, lines 923–956) | `cylRad_le_dist`, `mul_abs_z_le_dist`, `isCompact_closedBall_origin`, `properSpace_soliton`, `completeSpace_soliton`, `isGeodesicallyCompleteAt_soliton`, `expDomain_eq_univ_soliton` (`Completeness.lean`) |
| `Section 5` & `Remarks 5.1–5.3` (lines 963–1091) | `sectionalCurvatures_zero_C_signs`, `tendsto_*`, `sectionalCurvatures_pos_C_exact`, `isBigO_*`, `not_tendsto_asymptotic_radii_remark_five_two`, `remark_nonisometric_parameter_uniqueness` (`Asymptotics.lean`; see [Formalization Notes](#formalization-notes)), `zTranslationIso`, `solitonManifold_nonisometric` (`GlobalInvariants.lean`) |

## Formalization Notes

Formalization notes for Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three dimensions* (`arXiv:2606.03983`, `main.tex`).

### 1. Statement Discrepancy in `Proposition 2.1`

- **Compiled location**: `Section 2`, `Proposition 2.1`, Equations (2.1)–(2.2) (`main.tex`, lines 172–220; also cited at line 289 in `Section 3.1`).
- **Source statement**: For any oriented Riemannian manifold $(M, g)$, closed $3$-form $H$, and smooth function $f \in C^\infty(M)$ solving the steady gradient generalized Ricci soliton equations
  $$\mathrm{Ric}^g + \mathrm{Hess}^g f - \frac{1}{2} H \circ_g H = 0, \qquad \Delta^g H + \mathcal{L}_{\nabla f} H = 0,$$
  Proposition 2.1 concludes without compactness or orthogonality hypotheses that $\delta^g H + \iota_{\nabla f} H = \beta$ is closed and that $\Delta^g f + |\nabla f|_g^2 - |H|_g^2 = \mathcal{C}$ is globally constant on $M$ (where $\Delta^g f = -\mathrm{Tr}_g\,\mathrm{Hess}^g f$ in the paper's sign convention).
- **Discrepancy in the proof**: In `main.tex`, lines 205–206, taking the divergence of the Einstein equation yields the term $-\frac{1}{2}\langle \delta^g H, \iota_v H \rangle_g$. Substituting $\delta^g H = \beta - \iota_{\nabla f} H$ produces
  $$-\frac{1}{2}\langle \delta^g H, \iota_v H \rangle_g = \frac{1}{2}(H \circ_g H)(\nabla f, v) - \frac{1}{2}\langle \beta, \iota_v H \rangle_g,$$
  whereas line 206 retains only $\frac{1}{2}(H \circ_g H)(\nabla f, v)$ and drops $-\frac{1}{2}\langle \beta, \iota_v H \rangle_g$. Consequently, the exact differential identity on any oriented boundaryless preconnected manifold is
  $$d\left(\Delta^g f + |\nabla f|_g^2 - |H|_g^2\right)_p(v) = \langle \beta_p, \iota_v H_p \rangle_g.$$
  Without compactness (or another condition forcing $\langle \beta_p, \iota_v H_p \rangle_g = 0$), neither $\beta = 0$ nor constancy of the dilaton functional follows unconditionally from the steady gradient generalized Ricci soliton equations.
- **Counterexample (`PropTwoOneErratum.lean`)**: `not_dilaton_const_of_isSteadyGradientGeneralizedRicciSoliton` constructs a smooth, connected, oriented, boundaryless, noncompact $3$-dimensional Riemannian manifold $U = (-\delta, \delta) \times \mathbb{R}^2$ (for an explicit Picard–Lindelöf radius $\delta > 0$) with diagonal warped metric $dt^2 + \Phi(t)^2(d\theta^2 + dz^2)$, closed $3$-form $H = h(t)\,dt \wedge d\theta \wedge dz$, and radial potential $f(t)$ satisfying all steady gradient generalized Ricci soliton hypotheses (`Manifold.IsSteadyGradientGeneralizedRicciSoliton`) while having $\beta = d\theta \wedge dz \neq 0$ and non-constant dilaton functional (whose $t$-derivative equals $1$ at $t = 0$).
- **Repaired statements & impact on downstream sections (`PropTwoOneErratum.lean`, `CylindricalMaxwell.lean`)**:
  - `prop_sgsolitonsaresgrs_repaired` proves under standard Lean axioms that $\beta := \delta^g H + \iota_{\nabla f} H$ is closed, that $d(\mathrm{dilatonFunctional}\;H\;f)_p(v) = \langle \beta_p, \iota_v H_p \rangle_g$, and that $\forall p\, v,\ \langle \beta_p, \iota_v H_p \rangle_g = 0$ suffices for constancy of the dilaton functional on preconnected manifolds.
  - `prop_sgsolitonsaresgrs_compact` proves the unconditional statement ($\beta = 0$ and constant dilaton functional) under `[CompactSpace M]`.
  - `prop_sgsolitonsaresgrs_cartCyl` proves that for smooth diagonal cylindrical metrics on $\mathbb{R}^3$ (`cartCylMetric`), axis smoothness forces $\beta = 0$ (`Lemma 3.1` / `lemma_maxwell_cartCyl` in `CylindricalMaxwell.lean`), so the dilaton functional is constant in the cylindrical setting and all results from `Section 3.1` onward are unaffected.

### 2. Statement Discrepancy in Remark 5.2 (C → 0⁺ Limit of Asymptotic Radii)

- **Compiled location**: Remark 5.2 (Section 5.2, unlabeled, following the proof of Corollary 1.2; `main.tex`, lines 1084–1086).
- **Source statement**: For $\mathcal{C} > 0$ and fixed $k > 0$, lines 1062–1063 of `Section 5.2` define the asymptotic cylinder radii
  $$\phi_\infty := \lim_{t\to\infty}\phi(t) = \frac{2}{\sqrt{\mathcal{C}+k^2}}, \qquad \psi_\infty := \lim_{t\to\infty}\psi(t) = \frac{\sqrt{\mathcal{C}}}{\sqrt{\mathcal{C}+k^2}}.$$
  Remark 5.2 (line 1085) then asserts that as $\mathcal{C} \to 0^+$, *"the constant radii blow up ($\phi_\infty \sim 2/\sqrt{\mathcal{C}}$, $\psi_\infty \to 1$)"* while the exponential decay rates tend to zero.
- **Discrepancy and actual behavior**: For any fixed $k > 0$, taking $\mathcal{C} \to 0^+$ in the formulas of lines 1062–1063 gives finite limits
  $$\lim_{\mathcal{C}\to 0^+} \phi_\infty(k, \mathcal{C}) = \frac{2}{k}, \qquad \lim_{\mathcal{C}\to 0^+} \psi_\infty(k, \mathcal{C}) = 0,$$
  so $\phi_\infty$ remains bounded above by $2/k$ (never diverging to $+\infty$) and $\psi_\infty$ converges to $0$ rather than $1$. (By contrast, for any fixed $t \ge 0$ and $k > 0$, the radial profiles $(\phi_{k,\mathcal{C}}(t), \psi_{k,\mathcal{C}}(t), f_{k,\mathcal{C}}(t))$ converge pointwise to the $\mathcal{C} = 0$ soliton as $\mathcal{C} \to 0^+$—formalized as `tendsto_explicit_nhdsGT_zero` in `ExplicitProfiles.lean`—while $2/\sqrt{\mathcal{C}}$ and $1$ are instead the $k \to 0^+$ limits of $\phi_\infty$ and $\psi_\infty$ for fixed $\mathcal{C} > 0$, reflecting the non-commuting limits $t \to \infty$ and $\mathcal{C} \to 0^+$.)
- **Formalization (`Asymptotics.lean`)**:
  - `tendsto_asymptotic_radii_nhdsGT_zero` proves $\psi_\infty(k, \cdot) \to 0$ and $\phi_\infty(k, \cdot) \to 2/k$ as $\mathcal{C} \to 0^+$ for every $k > 0$.
  - `not_tendsto_asymptotic_radii_remark_five_two` explicitly refutes the stated limits in `Remark 5.2` by proving `¬ Tendsto (phiInf k) (𝓝[>] 0) atTop ∧ ¬ Tendsto (psiInf k) (𝓝[>] 0) (𝓝 1)` for every $k > 0$.
  - No downstream results depend on this remark.
