# Optimal Polynomial Stabilization of the Linearized Periodic Whitham--Boussinesq System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Roberto de A. Capistrano-Filho and William Artiles Roqueta,
*Optimal Polynomial Stabilization of the Linearized Periodic Whitham--Boussinesq System*
(`arXiv:2608.25226`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Optimal Polynomial Stabilization of the Linearized Periodic Whitham--Boussinesq System*
- **Author(s)**: Roberto de A. Capistrano-Filho, William Artiles Roqueta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.25226 (`arXiv:2608.25226v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Conventions

All definitions, intermediate lemmas, propositions, theorems, and corollaries of the paper are
formalized in `namespace Papers.arxiv_2608_25226` on canonical periodic Sobolev and semigroup
carriers (`AddCircle (2 * Real.pi)`, `TauCeti.CircleSobolev`, `LinearPMap`,
`TauCeti.Semigroups.StronglyContinuousGroup`, and `TauCeti.Semigroups.ContractionSemigroup`).

- **Haar normalization**: On $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$, `TauCeti.CircleSobolev 0 ℂ`
  is isometric to $L^2(\mathbb{T}, \mu)$ with normalized Haar measure
  $\mu = (2\pi)^{-1}\,dx$, so $\|v\|_{H^0}^2 = \sum_{k \in \mathbb{Z}} |\widehat v(k)|^2$.
  Rescaling the inner product by the constant $2\pi$ leaves all operator norms, adjoint formulas,
  spectral sets, energy dissipation identities, and polynomial decay rates unchanged; in the
  quasimode normalization identity (`quasimode_norm_sq_eq`), the $k = 0$ correction term takes the
  normalized form $\|Z_N\|_{\mathcal{H}}^2 = 2\|h_N\|_{L^2}^2 - |\widehat h_N(0)|^2$.
- **Sobolev weight**: `TauCeti.CircleSobolev` uses the equivalent weight $(1 + |k|)^s$ in place of
  $(1 + k^2)^{s/2}$, inducing the same Sobolev Hilbert spaces and equivalent norms.
- **External spectral/semigroup results**: Every classical theorem invoked by the paper (Stone's
  theorem, Lumer--Phillips and bounded perturbation, compact resolvent spectral theory, the
  $i\mathbb{R} \subset \rho(A)$ strong-stability criterion of Arendt--Batty--Lyubich--Vũ, the
  Gearhart--Prüss theorem, the Borichev--Tomilov theorem, and the Alazard--Marzuola--Wang
  high-frequency resolvent estimate on $\mathbb{T}$) is proved under standard Lean axioms in
  `TauCeti` and `PaperLib` (including `PaperLib.Analysis.Fourier.HalfWaveResolvent`).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2608.25226/Defs.lean` | Secs. 1.3--1.4, 2.1, 2.4 | `mSymbol`, `pSymbol`, `omega`, `kappa`, `ellSymbol`, `Tβ`, `Pβ`, `PβSqrt`, `EnergySpace`, `toL2Prod`, `toStdProd`, `domainEmb`, `conservativeOp`, `controlOp`, `controlAdjointOp`, `dampingOp`, `dampedOp`, `dampedGraphNorm` |
| `Papers/arxiv-2608.25226/WellPosedness.lean` | Sec. 2 (all 9 items) | `inner_conservativeOp_eq_neg`, `isUnit_fourierMatrix`, `resolventSubEquiv`, `resolventAddEquiv`, `adjoint_conservativeOp_eq_neg`, `existsUnique_conservativeGroup`, `dampingOp_isSelfAdjoint`, `existsUnique_dampedSemigroup`, `hasDerivWithinAt_energy_damped`, `dampedSemigroup_norm_le` |
| `Papers/arxiv-2608.25226/SpectralConservative.lean` | Sec. 3 (all 3 items) | `modeMatrix`, `omega_pos`, `strictMono_omega_nat`, `tendsto_omega_div_sqrt`, `hasCompactResolvent_conservativeOp`, `spectrum_conservativeOp`, `ker_conservativeOp_zero`, `ker_conservativeOp_pos_I_omega`, `ker_conservativeOp_neg_I_omega`, `finrank_eigenspace_conservativeOp`, `finrank_rieszProjection_conservativeOp` |
| `Papers/arxiv-2608.25226/SpectralDamped.lean` | Sec. 4 (all 6 items) | `hasCompactResolvent_dampedOp`, `spectrum_dampedOp_discrete`, `ker_imag_dampedOp_eq_inf`, `no_imaginary_eigenvalues_damped`, `imag_mem_resolventSet_dampedOp`, `re_neg_of_mem_spectrum_dampedOp`, `strong_stability_damped`, `tendsto_energy_damped_zero` |
| `Papers/arxiv-2608.25226/QuasimodeEstimates.lean` | Secs. 5.1--5.2 (all 3 lemmas) | `exists_smooth_bump_on_open`, `quasimode`, `quasimode_normalization`, `conservative_quasimode_error`, `damping_quasimode_error`, `damped_quasimode_error` |
| `Papers/arxiv-2608.25226/StationaryResolvent.lean` | Sec. 5.4 (Steps 1--3) | `Kβ`, `Lβ`, `Cb`, `Rβ`, `transformed_resolvent_system`, `stationaryOp`, `exists_norm_le_stationaryOp`, `exists_stationaryOpEquiv_and_Kβ_ext`, `norm_PβSqrt0_v_le` |
| `Papers/arxiv-2608.25226/ResolventUpperBound.lean` | Sec. 5.4 (Step 4) | `KβCb`, `h_elimination_eq`, `abs_norm_h_sub_norm_v_le`, `exists_norm_le_mul_sub_dampedOp`, `linear_resolvent_upper_bound` |
| `Papers/arxiv-2608.25226/MainTheorem.lean` | Secs. 1.4, 5.3, 5.4, 6 | `resolvent_not_uniformly_bounded`, `not_isUniformlyExponentiallyStable_damped`, `resolvent_polynomial_exponent_sharp`, `isPolynomiallyStableOfOrder_one_damped`, `main_polynomial_stabilization`, `main_polynomial_stabilization_optimal`, `main_theorem_joint_witness` |
| `Papers/arxiv-2608.25226.lean` | Umbrella | Publicly re-exports all modules above |
