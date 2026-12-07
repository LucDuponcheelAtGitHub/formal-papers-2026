# Threshold Decomposition of Vorticity Stretching and Palinstrophy (`arXiv:2605.01873v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Rishad Shahmurov, *"Threshold Decomposition of Vorticity Stretching and Palinstrophy"* (`arXiv:2605.01873v3`, compiled TeX `Threshold_Palinstrophy_20260910_v2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_01873`.

## Formalization Notes

None. All mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs in Rishad Shahmurov, *"Threshold Decomposition of Vorticity Stretching and Palinstrophy"* (`arXiv:2605.01873v3`) hold as stated under the paper's standing smoothness and decay hypotheses.

## Source & Attribution

- **Title**: *Threshold Decomposition of Vorticity Stretching and Palinstrophy*
- **Author(s)**: Rishad Shahmurov
- **Copyright**: Copyright © 2026 Rishad Shahmurov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01873 (`arXiv:2605.01873v3`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and remark in `arXiv:2605.01873v3` (`Threshold_Palinstrophy_20260910_v2.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- Smooth 3D incompressible Navier–Stokes solutions on $[t_0, t_1]$ are modeled on canonical upstream carriers (`PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs`, `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`, `TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport`, `TauCeti.MeasureTheory.Function.Coarea.Real`, and `PaperLib.MeasureTheory.Measure.VagueCompactness`).

## Module Map

- [`Papers/arxiv_2605_01873.lean`](Papers/arxiv_2605_01873/): Top-level export module importing all 12 formalization modules.
- [`Defs.lean`](Papers/arxiv_2605_01873/Defs.lean): Spacetime vorticity $\omega = \nabla \times u$, magnitude $f = \|\omega\|$, direction $\xi = \omega/f$, stretching rate $\alpha = \langle S\xi, \xi \rangle$, smooth Navier–Stokes predicate `IsSmoothNavierStokesOn`, uniform decay `HasUniformVorticityDecayOn`, and the pointwise vector and scalar vorticity magnitude PDEs.
- [`BeltramiWitness.lean`](Papers/arxiv_2605_01873/BeltramiWitness.lean): Explicit non-degenerate 3D divergence-free Beltrami / Arnold–Beltrami–Childress (ABC) velocity fields (`abcVel`, `ckVel`) satisfying `IsSmoothNavierStokesOn` with positive viscosity $\nu > 0$, non-vanishing vorticity, and uniform spatial vorticity decay.
- [`SmoothTruncation.lean`](Papers/arxiv_2605_01873/SmoothTruncation.lean): Smooth $C^\infty$ threshold approximations $\eta_\varepsilon(f - a)$ (`smoothStep`, `smoothPosPart`), moving-window cutoff derivatives, smooth superlevel balance (`smoothPosPart_vorticityMag_evolution_eq`), and localized smooth threshold slab identity (`localized_smooth_threshold_slab_eq`).
- [`ThresholdIdentity.lean`](Papers/arxiv_2605_01873/ThresholdIdentity.lean): Main global threshold identity proved via $2$-dimensional Hausdorff coarea convergence (`ae_smooth_threshold_eq`, `ae_thresholdFunctional_eq`) and explicit evaluations on Beltrami / ABC flows (`ae_thresholdFunctional_ckVel`, `ae_localizedThresholdFunctional_abcVel`).
- [`LocalizedThreshold.lean`](Papers/arxiv_2605_01873/LocalizedThreshold.lean): Space-time localized threshold identity (`\label{thm:localized-threshold}`, `ae_localizedThresholdFunctional_eq`) for compactly supported $C^\infty$ cutoffs $\varphi(x,t)$, including moving parabolic/cylindrical cutoff windows (`\label{rem:moving-window}`, `ae_localizedThresholdFunctional_movingWindowCutoff`).
- [`NonlinearRoot.lean`](Papers/arxiv_2605_01873/NonlinearRoot.lean): Nonlinear vorticity root $Z = f^{p/2 - 1}\omega$ for $p > 1$, pointwise gradient norm decomposition $\|\nabla Z\|_{\mathrm{HS}}^2 = \frac{p^2}{4} f^{p-2}\|\nabla f\|^2 + f^p\|\nabla\xi\|_{\mathrm{HS}}^2$ (`velGradNormSq_nonlinearVorticityRoot_eq`), two-sided critical $H^1$ comparison at $p = 3/2$, and parabolic rescaling.
- [`LayerCake.lean`](Papers/arxiv_2605_01873/LayerCake.lean): Weighted threshold layer-cake reconstruction in both $[0,\infty]$ (`weightedThresholdIntegral_eq_dissipativeLayerCake`) and $\mathbb{R}$ (`weightedThresholdReal_eq_dissipativeLayerCakeReal`).
- [`PalinstrophyBalance.lean`](Papers/arxiv_2605_01873/PalinstrophyBalance.lean): Classical $L^p$ vorticity balance, palinstrophy recombination at $p = 2$, critical $p = 3/2$ bounds on $\widehat{\mathfrak{Q}}_{3/2,I}$, and parabolic scaling invariance $\widehat{\mathfrak{Q}}_p[u_r; [t_a, t_b]] = r^{2p-3}\widehat{\mathfrak{Q}}_p[u; [t_0 + r^2 t_a, t_0 + r^2 t_b]]$.
- [`TwistSheath.lean`](Papers/arxiv_2605_01873/TwistSheath.lean): Orthogonal decomposition $\nabla f = \nabla_\parallel f + \nabla_\perp f$ into directional twist and transverse amplitude sheath and Liouville vanishing of divergence-free $L^q(\mathbb{R}^3)$ fields with zero directional twist $\nabla \xi = 0$ on $\{f > 0\}$.
- [`ThresholdMeasure.lean`](Papers/arxiv_2605_01873/ThresholdMeasure.lean): Positive threshold dissipation Radon measure $\mu_{p,I}$ on $I \times \mathbb{R}^3 \times (0,\infty)$, arbitrary-overlap first assignment $F_j = E_j \setminus \bigcup_{i < j} E_i$, and persistent reuse core and smooth interior non-atomicity at $p = 2$.
- [`Renormalization.lean`](Papers/arxiv_2605_01873/Renormalization.lean): Parabolic blow-up packets $Q_k = (x_k, t_k, r_k)$, normalized rescaled fields $\tilde{u}_k$, packet invariance of `IsSmoothNavierStokesOn`, threshold measure renormalization covariance, and concrete Chandrasekhar–Kendall packet chains.
- [`StationaryLaw.lean`](Papers/arxiv_2605_01873/StationaryLaw.lean): Vague sequential compactness of Radon measures, standard Borel compact decorated state chambers, stationary Markov renormalization laws, atomless irrational circle rotation benchmark, transition scale/shift parameters, and positive time-atom boundary alternative.

## Theorem Correspondence (`arXiv:2605.01873v3`)

| Paper Label | Module | Lean Declaration(s) |
| --- | --- | --- |
| `\label{lem:magnitude}`, `\label{eq:vorticity-vector}` | `Defs.lean` | `vorticity_evolution_eq`, `vorticityMag_evolution_eq` |
| `\label{thm:threshold}`, `\label{eq:smooth-threshold}` | `SmoothTruncation.lean`, `ThresholdIdentity.lean`, `BeltramiWitness.lean` | `smoothPosPart_vorticityMag_evolution_eq`, `ae_smooth_threshold_eq`, `ae_thresholdFunctional_eq`, `ae_thresholdFunctional_ckVel` |
| `\label{thm:localized-threshold}` | `SmoothTruncation.lean`, `LocalizedThreshold.lean`, `ThresholdIdentity.lean` | `localized_smooth_threshold_slab_eq`, `ae_localizedThresholdFunctional_eq`, `ae_localizedThresholdFunctional_abcVel` |
| `\label{rem:moving-window}` | `SmoothTruncation.lean`, `LocalizedThreshold.lean` | `timeDeriv_movingWindowCutoff`, `convection_movingWindowCutoff`, `materialDeriv_movingWindowCutoff`, `laplacian_movingWindowCutoff`, `ae_localizedThresholdFunctional_movingWindowCutoff` |
| `\label{thm:layercake}` | `LayerCake.lean` | `weightedThresholdIntegral_eq_dissipativeLayerCake`, `weightedThresholdReal_eq_dissipativeLayerCakeReal` |
| `\label{cor:classical-lp}` | `PalinstrophyBalance.lean` | `classical_lp_vorticity_balance` |
| `\label{cor:pal}` | `PalinstrophyBalance.lean` | `dissipativeLayerCake_two_eq`, `weightedThresholdIntegral_two_eq`, `weightedThresholdReal_two_eq`, `enstrophy_palinstrophy_balance` |
| `\label{prop:root}` | `NonlinearRoot.lean`, `PalinstrophyBalance.lean` | `velGradNormSq_nonlinearVorticityRoot_eq`, `dissipativeLayerCake_three_halves_bounds`, `dissipativeLayerCakeReal_three_halves_bounds`, `weightedThresholdIntegral_three_halves_bounds`, `weightedThresholdReal_three_halves_bounds` |
| `\label{prop:scaling}` | `NonlinearRoot.lean`, `PalinstrophyBalance.lean` | `dissipativeLayerCake_rescaledVel`, `weightedThresholdIntegral_rescaledVel`, `scale_critical_exponent_iff` |
| `\label{prop:twist-sheath}` | `TwistSheath.lean` | `inner_vorticityDir_grad_vorticityMag`, `sq_spatialDiv_vorticityDir_le_two_mul_velGradNormSq`, `norm_gradParallel_sq_le`, `twist_sheath_dissipative_bounds`, `twist_sheath_dissipative_bounds_real`, `dissipativeLayerCake_three_halves_ne_top_iff` |
| `\label{lem:zerotwist}` | `TwistSheath.lean` | `eq_zero_of_continuous_memLp_divFree_weakZeroTwist`, `eq_zero_of_continuous_memLp_divFree_zero_twist`, `eq_zero_of_contDiff_memLp_spatialDiv_eq_zero_zero_twist`, `exists_contDiff_divFree_zero_twist_ne_zero` |
| `\label{prop:threshold-measure}` | `ThresholdMeasure.lean` | `thresholdMeasure_apply`, `thresholdMeasure_toReal_apply`, `thresholdMeasure_univ_eq_dissipativeLayerCake`, `ambientThresholdRadonMeasure` |
| `\label{thm:first-assigned}` | `ThresholdMeasure.lean` | `firstAssigned`, `pairwise_disjoint_firstAssigned`, `iUnion_firstAssigned`, `tsum_thresholdMeasure_firstAssigned`, `ncard_setOf_thresholdMeasure_firstAssigned_ge_le`, `tendsto_toReal_thresholdMeasure_firstAssigned_div_atTop` |
| `\label{cor:reuse-core}` | `ThresholdMeasure.lean` | `firstAssigned_eq_self_of_pairwise_disjoint`, `firstAssigned_eq_self_of_time_disjoint`, `persistentReuseCore`, `measure_persistentReuseCore_ge`, `tendsto_map_thresholdMeasure_two_parabolicCyl_nhdsGT_zero`, `map_thresholdMeasure_two_singleton_eq_zero` |
| `\label{prop:renorm-covariance}` | `Renormalization.lean` | `isSmoothNavierStokesOn_packetVel`, `packetMeasure_transition`, `packetMeasure_transition_three_halves`, `packetThresholdMeasure_transition`, `packetThresholdRadonMeasure_transition`, `packetDecoratedState_transition` |
| `\label{thm:stationary-law}` | `StationaryLaw.lean`, `Renormalization.lean` | `isCompact_closure_of_uniform_bound`, `exists_stationary_markov_law_of_compact_chamber`, `exists_stationary_markov_law_decoratedState`, `exists_stationary_markov_law_ckVel_packets`, `exists_stationary_markov_law_ckVel_oscillating_packets` |
| `\label{rem:atomless-stationary}` | `StationaryLaw.lean` | `circleRotation`, `circleRotationKernel`, `circleRotationGraph`, `irrational_circleRotation_stationary_atomless` |
| `\label{rem:transition-parameters}` | `StationaryLaw.lean`, `Renormalization.lean` | `exists_stationary_markov_law_of_compact_chamber`, `transitionScale`, `transitionShift`, `transitionTimeShift`, `packetDecoratedState_transition` |
| `\label{prop:time-atom}` | `StationaryLaw.lean`, `Renormalization.lean` | `measure_singleton_ge_of_shrinking_sets`, `measure_singleton_ge_of_shrinking_closed_intervals`, `endpoint_four_way_alternative_decoratedState` |
| `\label{prop:appendix-lp}` | `PalinstrophyBalance.lean` | `classical_lp_vorticity_balance`, `enstrophy_palinstrophy_balance` |
