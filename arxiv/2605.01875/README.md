# Hardy Criticality in Axisymmetric Swirl (`arXiv:2605.01875`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rishad Shahmurov, *Hardy Criticality in Axisymmetric Swirl*
(`arXiv:2605.01875`), classifying the sharp two-parameter coercivity phase diagram of power-weighted
swirl-rate energies $\int |F|^p r^\alpha\,dr\,dz$ ($p > 1$, $\alpha > 1$), their exact conjugation
to weighted circulation energies, the vorticity-ratio energy spectrum, and the intrinsic
characterization of the five-dimensional weight $r^3\,dr\,dz$.

## Source & Attribution

- **Title**: *Hardy Criticality in Axisymmetric Swirl*
- **Author(s)**: Rishad Shahmurov
- **Copyright**: Copyright © 2026 Rishad Shahmurov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01875 (`arXiv:2605.01875v4`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Formalizes every numbered lemma, theorem, corollary, and remark in
  `main.tex` (`arXiv:2605.01875`), together with explicit
  non-degenerate axisymmetric solutions and active-strain velocity fields verifying joint
  satisfiability of the main theorem hypotheses.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2605_01875`, built on the
  shared cylindrical half-plane and differential operators `TauCeti.PDE.meridionalHalfPlane`,
  `TauCeti.PDE.partialRho`, `TauCeti.PDE.partialZ`,
  `TauCeti.PDE.IsAxisymmetricDivergenceFreeAt`, and `TauCeti.PDE.gradShafranovOp`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2605_01875.Defs` | Power-weighted meridional measure $d\mu_\alpha = r^\alpha\,dr\,dz$, operators ($\lvert\nabla\cdot\rvert^2$, $\Delta_5$, $\mathrm{div}_{\mu_\alpha}$), axisymmetric equations for $F, G, \Gamma$, smooth compact test space $C_c^\infty((0,\infty)\times\mathbb{R})$, and 1D/2D integration by parts. |
| `Papers.arxiv_2605_01875.WeightedCalculus` | Weighted divergence and transport identities (Lemma 2.1), convex renormalization $\Phi_\varepsilon$ for $1 < p < 2$, and the almost-everywhere half-power chain rule for $H = \lvert f\rvert^{p/2}$. |
| `Papers.arxiv_2605_01875.HardyInequality` | Sharp 1D/2D weighted Hardy inequalities (Lemma 2.3) and explicit smooth two-scale near-extremizers $H_{R,L}(r,z) = h_R(r)\,\eta(z/L)$ with asymptotic diffusion-to-gradient limits. |
| `Papers.arxiv_2605_01875.DiffusionIdentity` | Unified radial-Laplacian $L^p$ integration by parts for $L_\kappa$ covering $\Delta_5$ (Lemma 2.2 for all $p > 1$, including $1 < p < 2$ via $\Phi_\varepsilon$), Grad--Shafranov $\Delta^*$, and bilinear self-adjointness pairing for $\Delta_5$. |
| `Papers.arxiv_2605_01875.SwirlSpectrum` | Weighted $F^p$ energy identity (Theorem 3.1), parameter dictionary (Remark 3.2), sharp coercivity phase diagram (Theorem 3.3), compression-to-coercivity ratio (Corollary 3.4), form-bound threshold (Corollary 3.5), and Navier--Stokes scaling gap (Corollary 3.6). |
| `Papers.arxiv_2605_01875.CirculationConjugation` | Conjugation to weighted circulation energies $\int \lvert\Gamma\rvert^p r^\beta\,dr\,dz$ with $\beta = \alpha - 2p$ (Theorem 4.1), endpoint identification at $\alpha = 2p + 1$ with the physical-space $L^p$ circulation identity (Theorem 5.1), and quadratic/limit observations (Remark 5.2). |
| `Papers.arxiv_2605_01875.VorticitySpectrum` | Source factorization $\partial_z(F^2) = 2\Gamma W / r^3$, weighted $G^2$ energy identity and sharp phase diagram (Theorem 6.1), compression-to-gap ratio (Corollary 6.2), expansive-strain form-bound threshold (Corollary 6.3), and the three quadratic weights $\alpha \in \{2, 3, 5\}$ (Remark 6.4). |
| `Papers.arxiv_2605_01875.FiveDimCharacterization` | Intrinsic triple characterization and optimality of the five-dimensional weight $r^3\,dr\,dz$ (Theorem 7.1) and the three-regime classification for $\alpha \ge 3$ (Section 8). |
| `Papers.arxiv_2605_01875.NonVacuity` | Explicit global 5D viscous heat-kernel solution ($p = 3/2$ subquadratic and general $p > 1$ axis limits) and smooth compactly supported active-strain divergence-free velocity fields jointly inhabiting the main theorem hypotheses. |
| `Papers.arxiv_2605_01875` | Top-level entry point re-exporting all submodules. |

## Theorem Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_01875` |
| :--- | :--- |
| Lemma 2.1 (`lem:weighteddiv`) | `weightedDiv_eq_mul_radialStrain`, `weighted_transport_integral_eq` |
| Lemma 2.2 (`lem:diffusion`) | `diffusion_identity`, `diffusion_identity_eq_neg_diffusionForm`, `diffusion_renormalized_eq`, `diffusion_renormalized_tendsto` |
| Lemma 2.3 (`lem:hardy`) | `weighted_hardy_inequality`, `weighted_hardy_sharp` |
| Theorem 3.1 (`thm:Fidentity`) | `swirl_weighted_energy_identity`, `swirl_weighted_energy_identity_diffusionForm`, `swirl_radial_strain_coeff_eq_zero_iff` |
| Remark 3.2 (`rem:parameter-dictionary`) | `parameter_dictionary_d_iff`, `parameter_dictionary_d_critical`, `parameter_dictionary_weighted_swirl_norm`, `parameter_dictionary_weighted_circ_norm`, `parameter_dictionary_scale_balanced` |
| Theorem 3.3 (`thm:phase`) | `diffusionForm_coercive_le_three`, `diffusionForm_coercive_le_three_sharp`, `diffusionForm_coercive_gap`, `diffusionForm_coercive_gap_sharp`, `diffusionForm_critical_nonneg`, `diffusionForm_critical_no_gap`, `diffusionForm_supercritical_indefinite`, `no_power_weight_cancels_strain_and_retains_gap` |
| Corollary 3.4 (`cor:ratio`) | `compressionCoercivityRatio_eq`, `compressionCoercivityRatio_strictMono`, `compressionCoercivityRatio_min_at_three` |
| Corollary 3.5 (`cor:F-formbound`) | `swirl_formbound_threshold_iff`, `swirl_formbound_threshold_max_at_three`, `swirl_formbound_absorption` |
| Corollary 3.6 (`cor:scaling-gap`) | `swirlEnergy_navierStokesScaling`, `scaling_exponent_eq_zero_iff`, `scaling_vs_cancellation_gap`, `no_scale_invariant_weight_cancels_strain` |
| Theorem 4.1 (`thm:Gammaweighted`) | `circulation_weighted_energy_identity`, `circulation_weighted_energy_equiv_swirl`, `circulation_strain_coeff_eq_zero_iff`, `circulation_strain_coeff_swirl_eq_zero_iff` |
| Theorem 5.1 (`thm:circulationendpoint`) | `circulation_endpoint_energy_conjugate`, `circulation_endpoint_diss_conjugate`, `circulation_endpoint_Lp_identity`, `circulation_endpoint_Lp_equiv_swirl`, `circulation_endpoint_Lp_identity_of_swirl` |
| Remark 5.2 | `circulation_endpoint_quadratic`, `tendsto_cancellation_weight_at_one` |
| Theorem 6.1 (`thm:Gidentity`) | `vorticityRatio_weighted_energy_identity`, `vorticityRatio_diffusion_coercive_le_three`, `vorticityRatio_diffusion_coercive_le_three_sharp`, `vorticityRatio_diffusion_coercive_gap`, `vorticityRatio_diffusion_coercive_gap_sharp`, `vorticityRatio_diffusion_critical_nonneg`, `vorticityRatio_diffusion_critical_no_gap`, `vorticityRatio_diffusion_supercritical_indefinite` |
| Corollary 6.2 (`cor:Gopt`) | `vorticityCompressionRatio_eq`, `vorticityCompressionRatio_strictMono`, `vorticityCompressionRatio_three`, `vorticityCompressionRatio_min_at_three` |
| Corollary 6.3 (`cor:G-formbound`) | `vorticity_formbound_threshold_iff`, `vorticity_formbound_threshold_max_at_three`, `vorticity_formbound_absorption` |
| Remark 6.4 (`rem:threeweights`) | `three_weights_quadratic` |
| Theorem 7.1 (`thm:triple`) | `five_dim_weight_characterization`, `isConservativeSwirlWeight_iff_eq_three`, `isBessel5FormallySelfAdjoint_iff_eq_three`, `hasFlatVorticitySourcePairing_iff_eq_three` |
| Section 8 summary | `power_weight_three_regimes`, `swirlEnergy_critical_eq_circulation_energy` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_01875'
lake exe axioms --module 'Papers.arxiv_2605_01875'
```

## Formalization Notes

Source: Rishad Shahmurov, *Hardy Criticality in Axisymmetric Swirl*, `arXiv:2605.01875`
(`main.tex`).
