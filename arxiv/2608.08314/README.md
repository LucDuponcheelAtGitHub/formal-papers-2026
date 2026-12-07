# Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller, and Multitrace Müller Integral Equations (`arXiv:2608.08314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chien V. Le and Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller, and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`), covering all analytical formulations, quasi-Helmholtz projector rescalings, low-frequency block scaling and conditioning theorems, stabilized far-field evaluations, static-extraction and hyper-singularity cancellation mechanisms, and complexity estimates in Sections I–V. (Section VI reports numerical GMRES experiments and radiation-pattern plots.)

## Source & Attribution

- **Title:** Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller, and Multitrace Müller Integral Equations
- **Authors:** Chien V. Le and Kristof Cools
- **Source:** [arXiv:2608.08314](https://arxiv.org/abs/2608.08314) (`arXiv:2608.08314v1`)
- **Copyright & License:** Copyright (c) 2026 Chien V. Le and Kristof Cools, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer:** Provided on an "as-is" basis without warranties or conditions of any kind (see [CC BY 4.0 Section 5](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice:** AI-generated Lean 4 formalization translating and formalizing the mathematical statements and proofs of the source paper. No endorsement by the original authors is implied.

## Formalization Notes

- **Dual-basis block row ordering in  and unscaled Helmholtz block displays** (`arXiv_qHP_MFIE_Mueller.tex:297-306`, `310-319`, `333-340`, `506-518`, `arXiv:2608.08314v1`):
  In Section II.B (line 292), the trial and dual discrete Helmholtz coordinate matrices are defined as $D = [\Sigma \;\; \mathrm{H} \;\; \Lambda]$ and $\widetilde{D} = [\Lambda \;\; \mathrm{H} \;\; \Sigma]$, with $\Sigma \in \mathbb{R}^{N_e \times (N_f - 1)}$, $\mathrm{H} \in \mathbb{R}^{N_e \times 2g}$, and $\Lambda \in \mathbb{R}^{N_e \times (N_v - 1)}$. On any closed orientable triangulated surface mesh ($3 N_f = 2 N_e$ and $N_v - N_e + N_f = 2 - 2g$ imply $N_v < N_f$, so $N_v - 1 < N_f - 1$), the top-left block of $D^{-1} G^{-1} \widetilde{D}^{-\top}$ has dimensions $(N_f - 1) \times (N_v - 1)$, so its linearly independent first $N_f - 1$ rows cannot be supported solely in the first $N_v - 1$ columns. Thus $D^{-1} G^{-1} \widetilde{D}^{-\top}$ cannot be block lower-triangular under the literal column order of $\widetilde{D}$ (`Papers.arxiv_2608_08314.not_isBlockLowerTri3_invGram_literalDual`, instantiated concretely on `octahedronMesh` and `torus7Mesh` in `not_isBlockLowerTri3_invGram_octahedronMesh` and `not_isBlockLowerTri3_invGram_torus7Mesh`, all proved under standard Lean axioms).
  Instead, under the literal dual basis $\widetilde{D} = [\Lambda \;\; \mathrm{H} \;\; \Sigma]$, the zero blocks of $\widetilde{D}^\top G D$ make it block anti-upper-triangular and $D^{-1} G^{-1} \widetilde{D}^{-\top}$ block anti-lower-triangular (`Papers.arxiv_2608_08314.isBlockAntiLowerTri3_invGram_literalDual`), while reordering $\widetilde{D}_{\mathrm{ord}} = [\Sigma \;\; \mathrm{H} \;\; \Lambda]$ restores exact block lower-triangularity (`Papers.arxiv_2608_08314.isBlockLowerTri3_invGram_reorderedDual`) and matches the paper's printed unscaled block-scaling tables. Both conventions are formalized in full (`mfieUnscaledExponentsLiteralDual` / `mfieUnscaledExponentsReordered` and `muellerUnscaledExponentsLiteralDual` / `muellerUnscaledExponentsReordered`), and all downstream stabilized formulations, exponent tables, right-hand-side scalings, and conditioning theorems hold verbatim under both conventions.

## Module Structure

### `Papers/arxiv_2608_08314/`

- `Papers/arxiv_2608_08314.lean`: Umbrella export for all paper modules.
- `ExcitationScaling.lean`: Section I low-frequency Helmholtz component order conventions (`HasComponentOrder`, `0 = O(\omega^\infty)`), equal-order far-field criterion, and the seven-excitation PEC classification.
- `FarField.lean`: Section I Helmholtz current sum, unextracted and stabilized far-field operators, phase bounds, and dielectric harmonic-negligibility corollary.
- `IntegralOperators.lean`: Continuous boundary integral operators $K^{(\kappa)}$, $K_{\mathrm{ext}}^{(\kappa)}$, $T^{(\kappa)}$, $T_{\mathrm{ext}}^{(\kappa)}$, static-extracted kernels, intrinsic tangential cross-gradient scalar potential, and hyper-singularity cancellation.
- `SingleLayerWitnesses.lean`: Genuine 2D flat unit-disk non-vacuity witnesses (pointwise and $\sigma$-a.e.) showing that non-solenoidal currents violate 3D ambient differentiability while satisfying all intrinsic tangential hypotheses of single-layer hyper-singularity cancellation.
- `GalerkinMatrices.lean`: Mixed Petrov–Galerkin (BC–RWG) and classical rotated-RWG Galerkin matrices, static-extracted block scalings, and surface-divergence orthogonality.
- `MFIE.lean`: Section II.A–II.B continuous and mixed/classical discrete MFIE, quasi-Helmholtz projectors, right rescaling, Euler's formula, BC left-rescaling breakdown for $g > 0$, dual-basis Gram inversion analysis, and counterexamples/repairs on `octahedronMesh` and `torus7Mesh`.
- `MFIEScaling.lean`: Section II.B transformed and stabilized MFIE systems, block scaling tables, balanced RHS, conditioning bound, and discrete stabilized far field.
- `Mueller.lean`: Section III.A–III.B continuous, mixed, and classical Müller equations, $2 \times 2$ block extensions, and $c_0$ vs $c_1$ rescaling invariance.
- `MuellerScaling.lean`: Section III.B stabilized Müller system, $6 \times 6$ block scaling under both dual-basis conventions, balanced RHS, conditioning, and discrete stabilized far field.
- `MultitraceGeometry.lean`: Embedded 3D triangular meshes (`EmbeddedTriangularMesh`, `octahedronEmbedded`, `tetrahedronEmbedded`), shared-interface non-conformity (`AreMutuallyConformalOnInterface`), and `SimpleGraph` single-trace BC dual-cell vs RWG interface spaces.
- `MultitraceMueller.lean`: Section IV global multitrace Müller equation with geometric interface identity restriction, 3D non-conformal product discretization, single-trace BC junction obstruction vs `Fin 2` / RWG contrasts, and local $(c_k, d_k)$ vs uniform $(c_0, d)$ rescaling.
- `MultitraceMuellerScaling.lean`: Section IV stabilized MT-Müller system, full $(j, k)$ $6 \times 6$ subdomain block scaling and conditioning, discrete far field, and joint non-vacuity witnesses on `octahedronMesh` and `torus7Mesh`.
- `Implementation.lean`: Section V.A–V.D incident plane wave, static MFIE cancellation, 4-block $R^{sl}$ decomposition and quadrature amplification vs static kernel extraction, RHS extraction for both magnetic and electric plane-wave excitations, $T_{\mathrm{ext}}^{(\kappa)}$ hyper-singularity cancellation, multitrace diagonal vs off-diagonal joint static extraction, and complexity analysis.
- `ImplementationWitnesses.lean`: Unconditional non-degenerate joint-hypothesis witnesses for `HasWeakSurfaceDiv`,  (magnetic and electric excitations), `HasStaticMFIECancellation`, and `HasStaticMFMTCancellation` on circle measures and `octahedronMesh` / `torus7Mesh`.

### Supporting `PaperLib/NumericalAnalysis/BoundaryElement/` Modules

- `SurfaceMesh.lean`, `QuasiHelmholtzProjector.lean`, `ProjectionRescaling.lean`, `HelmholtzKernel3D.lean`, `MaxwellPlaneWave.lean`, `BlockScaling.lean`, `BlockVectorScaling.lean`, `BlockConditioning.lean`: Reusable paper-independent boundary-element carriers and lemmas (each paired 1-to-1 with its English TeX fragment in `PaperLib/NumericalAnalysis/BoundaryElement/`).
