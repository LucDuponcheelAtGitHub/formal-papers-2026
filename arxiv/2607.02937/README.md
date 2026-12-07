# In-Context Learning from Self-Generated Trajectories for Adaptive Model Reduction

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, diagnostics, and closed-form spiral
benchmark in `arXiv:2607.02937v3`.

## Formalization Notes

- **Title**: *In-context learning from self-generated trajectories for adaptive model reduction*
- **Author(s)**: Amirpasha Hedayat, Laura Balzano, Karthik Duraisamy
- **Source**: https://arxiv.org/abs/2607.02937 (`arXiv:2607.02937v3`)

None.

## Source & Attribution

- **Title**: *In-context learning from self-generated trajectories for adaptive model reduction*
- **Author(s)**: Amirpasha Hedayat, Laura Balzano, Karthik Duraisamy
- **Copyright**: Copyright © 2026 Amirpasha Hedayat, Laura Balzano, Karthik Duraisamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02937 (`arXiv:2607.02937v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations are defined inside `namespace Papers.arxiv_2607_02937`, exported through
`Papers/arxiv-2607.02937.lean`, and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero open-conjecture
or preprint hypotheses.

All mathematical definitions, theorems, propositions, symbolic core and diagnostic identities,
fixed-rank update rules, algorithmic recursions, query and in-span update counts, exact rational
`3 × 2` comparison witnesses, and closed-form spiral derivations in `draft.tex`
(`arXiv:2607.02937v3`) are formalized on shared upstream carriers from `Mathlib`, `TauCeti`, and
`PaperLib` (`Matrix.IsOrthonormalCols`, `Matrix.FullSVD`, `Matrix.CompactSVD`,
`Matrix.orthogonalGroup`, `Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvalues₀`,
`Submodule.principalCosines`, `Submodule.directedProjectionGap`, `Submodule.maxPrincipalAngle`,
`Submodule.sinThetaFrobenius`, `Submodule.vecAngle`, `TauCeti.cosPrincipalAngles`,
`Matrix.deimSelectionMatrix`, `Matrix.deimIndices`, `NormedSpace.exp`, and
`TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt`). Empirical PDE simulation plots,
iterative nonlinear solver runs, and hyperparameter sensitivity sweeps (Sections 2.4–2.5, Figures
4–6, and Appendix D, Figures D1–D3), floating-point decimal numerical evaluations in Sections
2.2–2.3 and Appendices B–C (Tables B1 and C1), and informal asymptotic big-`O` cost expressions in
Section 4.9 are outside deductive theorem statements; the underlying backward-Euler residual,
periodic viscous Burgers and Fisher–KPP spatial discretizations, affine scaled ROM manifold, POD
initialization, sampled LSPG objective (parameterized over a general sampling matrix `S` and
selection callback `qdeimSelect`, specialized to `Matrix.deimSelectionMatrix` and greedy DEIM
`Matrix.deimIndices`), and SPIN/baseline/static recursions are formalized in `SpinAlgorithm.lean`.

## Module Map

| Module | Source Correspondence (`arXiv:2607.02937v3`) | Principal Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2607.02937/SnapshotAndISVD.lean` | Sections 4.3, 4.4 (`def:out_in_span_snapshots`, `def:truncated_isvd`, `eq:isvd_core`–`eq:isvd_update`, `eq:weighted_covariance_full`) | Projection coefficients, orthogonal residual and norm, in-span vs. out-of-span snapshot channels, `(r + 1) × (r + 1)` and `r × (r + 1)` iSVD core matrices, augmented basis `[Φ ∣ r̂]`, truncated out-of-span iSVD update, and weighted history second-moment recursion. |
| `Papers/arxiv-2607.02937/InSpanPreconditioning.lean` | Sections 2.1, 2.3, 4.5 (`thm:inspan_update`, `eq:inspan_update_result`–`eq:inspan_interlacing`, `eq:inspan_covariance_after_s`, `def:directional_reinforcement`, `eq:directional_energies`–`eq:coordinate_reinforcement_threshold`) and Appendix B.2 | Subspace-preserving in-span iSVD update (`inSpan_subspace_preserving_preconditioning`), rank-one Cauchy singular-value interlacing, multi-step reduced covariance recursion, directional reinforcement/suppression thresholds (Definition 4), and local rank-competition ratio `η = ρ² / λ_min(C_corr)`. |
| `Papers/arxiv-2607.02937/SpinAlgorithm.lean` | Sections 4.1, 4.2, 4.6, 4.7, 4.9 (`sec:methods_fom`, `sec:methods_rom`, `sec:methods_query`, `alg:inspan_outspan_rom`, `sec:methods_complexity`) | Implicit backward-Euler residual, periodic viscous Burgers and Fisher–KPP finite-difference operators, affine scaled ROM reconstruction/encoding, POD basis initialization, full and sampled LSPG objectives with orthogonal rotation invariance, SPIN/baseline/static ROM recursions, and FOM query-count identities. |
| `Papers/arxiv-2607.02937/Diagnostics.lean` | Sections 2.5, 4.8 (`sec:methods_diagnostics`, `eq:diagnostic_correction_residual`–`eq:diagnostic_principal_angle_methods`) and Appendix B.3 (Table B1) | Residual capture, correction error, retained alignment, principal plane angle, basis rotation, subspace motion, pure in-span algebraic fingerprint (`pureInSpan_fingerprint_iff`), Frobenius Pythagorean identity, and Weyl singular-value bound. |
| `Papers/arxiv-2607.02937/AlternativeUpdates.lean` | Appendix C (`app:alternative_updates`, Table C1) | Rank-one interpolation update and its non-orthonormality obstruction, modal slot angle, greedy residual replacement update, and optimal one-slot rotation update with closed-form diagnostic identities. |
| `Papers/arxiv-2607.02937/CoreMatrixDiagnostics.lean` | Sections 2.3, 4.8 and Appendix B.3–B.4 (`fig:rank_competition`, Table B1) | Core-matrix overlap and bottom-row formulas for truncated-iSVD slot angle, retained alignment, residual capture, subspace motion, principal plane angle, and post-update correction error, together with a `3 × 2` comparison theorem (`witnessPhi0_preconditioned_isvd_absorption`). |
| `Papers/arxiv-2607.02937/SpiralModel.lean` | Sections 2.2–2.3, 4.1–4.2, 4.6, Appendix B (`app:spiral_details`), and Appendix E (`app:reproducibility`, Table E1) | Closed-form 3D helical trajectory `q(t) = (cos t, sin t, α t)ᵀ`, affine ODE `q'(t) = A q(t) + b`, exact matrix-exponential discrete flow `G = exp(dt • A)`, rank-2 POD initial plane, third-snapshot and universal 3D out-of-span escape, step-1 alignment `a¹ ↦ a²`, and end-to-end Galerkin ROM trajectory and query equivalence (`spiral_benchmark_endToEnd`). |
