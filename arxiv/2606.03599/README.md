# Formalization of `arXiv:2606.03599v1`: Parity-Blocked Band-Structure Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Efficient Parity-Blocked Method for Band-Structure Computation of 3D Anisotropic Phononic Crystals*
- **Author(s)**: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li, Wen-Wei Lin
- **Copyright**: Copyright © 2026 Jingkai Zhang, Xing-Long Lyu, Tiexiang Li, Wen-Wei Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03599 (`arXiv:2606.03599v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, constructions, lemmas, theorems, corollaries, remarks, and appendices in `main.tex` (`arXiv:2606.03599v1`) inside `namespace Papers.arxiv_2606_03599`.

- **Covered mathematical sections**:
  - **Section 2 & Appendix A (`ContinuumElasticity.lean`, `ContinuumBlochAdjoint.lean`)**: Oblique lattice coordinate change (`x = A_lat r`), inverse-transpose gradient relation, Voigt strain/divergence equivalence (`[11, 22, 33, 23, 13, 12]`, engineering shear `γ_{ij} = 2 ε_{ij}`), canonical bridges to `Elasticity` and `Matrix.infinitesimalStrain`, Bloch-periodic integration-by-parts adjoint identity `⟨B τ, v⟩ = ⟨τ, Bᴴ v⟩`, exact spectral equivalence between the first-order velocity-stress block eigenvalue problem and the second-order linear elastic eigenvalue problem (`firstOrderBlock_iff_secondOrderLEEP`), and a 3D anisotropic plane-wave non-vacuity witness (`contElasticWave_nonvacuity`).
  - **Section 3 & Appendix B (`BlochDefs.lean`, `OperatorDefs.lean`, `DiscreteOperatorDefs.lean`, `BlochShift1D3D.lean`, `BodyDiagShiftSymbols.lean`, `RotatedDerivConsistency.lean`)**: 1D and 3D Bloch shift operators `K₁, K₂, K₃`, unitary Bloch DFT diagonalization (`K_ℓ = X_ℓ Λ_ℓ X_ℓᴴ`), body-diagonal shifts `S_{d_ℓ}`, rotated staggered difference and derivative reconstruction operators (`recon_bodyDiagDir_eq_basis`, `recon_directionalDeriv_eq_partial`), Remark 3.1 (`reconSymbol_zero`/`one`/`two`, `norm_reconSymbol_sub_I_mul_le`), discrete Voigt divergence `B_h`, and Hermitian positive semidefinite discrete stiffness `A_h = B_h C_h B_hᴴ`.
  - **Section 4 (`Defs.lean`, `ParityOperatorAlgebra.lean`, `ParityBlocking.lean`)**: Physical half-period parity operators `Γ₁₂, Γ₁₃` on even grids (`Even n₁`, `Even n₂`, `Even n₃`), exact commutation with nodewise-local material matrices (`C_h`, `M_h`) and parity block invariance (Theorem 4.1, `block_invariance`), orthogonal projectors `P_σ` and fourfold direct-sum decomposition `V = ⨁_σ V_σ`, reduced generalized eigenvalue problem (Corollary 4.2), characteristic polynomial factorization `det(A - λ M) = ∏_σ det(A_σ - λ M_σ)`, and explicit orthonormal sector bases `Q_σ`.
  - **Section 5 (`ParityFourierOrbits.lean`, `ParityFourierBasis.lean`, `FourierSymbolBlocks.lean`, `WeightedLocalSVD.lean`, `FourierSVDReduction.lean`)**: Fourfold parity orbits on the Fourier grid, quotient representative sets `R`, unitary block Fourier bases `T_σ`, unified `BlockMode` symbol blocks `B̂_{ξ,h}(m)`, `Ψ`-weighted local rectangular SVD (`PaperLib.Analysis.Matrix.RectangularSVD`), generalized inverse support projection (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), material core matrix `A_{ξ,h,e}`, compact positive-singular-value reduction, and two-sided linear-system equivalence (`reducedVelOp_mulVec_iff_compactCoreSystem_of_pos`).
  - **Section 6 & Appendix C (`GammaZeroModes.lean`, `GammaNullspace.lean`, `ShiftInvertDeflation.lean`, `GammaPointDeflation.lean`)**: 12-dimensional nullspace `ker(B_hᴴ) = ker(A_h)` at the `Γ` point (`finrank_gammaNullspace_eq_twelve`), 3-dimensional sector intersections (`finrank_gammaNullspace_inf_paritySubspace_eq_three`), shift-invert positive definiteness (`posDef_discreteStiffMat_shifted`, `posDef_reducedBlockMat_shifted`), and rank-12 full / rank-3 sectorwise `Γ`-point deflation preserving all positive eigenvalues (`posDef_fullGammaDeflatedStiffMat`, `posDef_sectorGammaDeflatedStiffMat`).
  - **Section 7.1 (`FCCCrystalParams.lean`, `FCCCrystalBenchmark.lean`)**: Two-phase anisotropic low-quartz / silicon FCC phononic crystal instantiation (`fccLatticeMat`, high-symmetry IBZ points `Γ, X, W, K, L, U`, 9-segment 91-point Bloch path, positive definiteness of Voigt stiffness and subpixel-mixed matrices, shift parameter `δ = 0.30 C_max`), instantiated invariance/shift-invert/deflation theorems, and a concrete `2 × 2 × 2` heterogeneous non-vacuity witness (`fccDemoNonVacuity`).
- **Non-theorem benchmark/conclusion sections**: Sections 7.2–7.7 report numerical band-structure experiments, COMSOL FEM comparisons, grid-refinement convergence curves, and runtime/PCG iteration benchmarks, and Section 8 is a prose conclusion; Section 7.1's mathematical benchmark setup and spectral guarantees are formalized in `FCCCrystalParams.lean` and `FCCCrystalBenchmark.lean`.

## Formalization Notes

- **Local symbol block lattice transform (`main.tex:681`, `arXiv:2606.03599v1`)**: In Section 5.3, Eq. (5.11) writes the entries of `\widehat B_{\xi,h}(m)` as `\eta_{j,\xi}(m) = -\mathrm i\,\delta_{j,\xi}(m)`, omitting the inverse lattice transform `(A_{\rm lat}^{-1})_{sj}` from Eq. (3.13) (`main.tex:353`), whereas `B_h(\bk)` (Eq. (3.14), `main.tex:358`) is assembled from `\mathcal D_m` and Section 7.1 uses the non-orthogonal FCC cell `A_lat`. As proved under standard Lean axioms in `Papers.arxiv_2606_03599.transformedDivMat_ne_naiveBlockDiagonal`, the literal formula fails to equal `\widehat B_{\xi,h}` when `A_lat ≠ 1` (witnessed by invertible `A_lat = 2 • 1` on a `2 × 2 × 2` grid). The formalization incorporates `A_lat⁻¹` into `localSymbolBlock` in `FourierSymbolBlocks.lean` via `cartDerivSymbol`, establishes `transformedDivMat_eq_blockDiagonal` and all downstream Section 5.4 SVD reduction theorems for general `A_lat`, and recovers the `A_lat = 1` orthonormal-cell formula (`main.tex:356`) in `Papers.arxiv_2606_03599.localSymbolBlock_one`.

## Module Map

| File | Mathematical Role |
| :--- | :--- |
| [Papers/arxiv_2606_03599.lean](Papers/arxiv_2606_03599/) | Root module re-exporting all 22 submodules |
| [BlochDefs.lean](Papers/arxiv_2606_03599/BlochDefs.lean) | 3D grid indexing (`Grid3D`, `VelIdx`, `StressIdx`) and 1D/3D Bloch shift and DFT definitions |
| [OperatorDefs.lean](Papers/arxiv_2606_03599/OperatorDefs.lean) | Body-diagonal shift, difference, rotated reconstruction, and Cartesian discrete operators |
| [DiscreteOperatorDefs.lean](Papers/arxiv_2606_03599/DiscreteOperatorDefs.lean) | Discrete Voigt divergence `B_h` (`discreteDivMat`) and stiffness `A_h` (`discreteStiffMat`) |
| [Defs.lean](Papers/arxiv_2606_03599/Defs.lean) | Parity operators `Γ₁₂, Γ₁₃`, projectors `P_σ`, subspaces `𝒱_σ`, `IsNodewiseLocal`, `IsGeneralizedEigenpair`, `BlockMode`, `FCCHighSymmetryPoint` |
| [ContinuumElasticity.lean](Papers/arxiv_2606_03599/ContinuumElasticity.lean) | Section 2.1–2.2 coordinate transform, Bloch periodicity, and canonical Voigt/Cauchy strain |
| [ContinuumBlochAdjoint.lean](Papers/arxiv_2606_03599/ContinuumBlochAdjoint.lean) | Section 2.3 & App. A Bloch-periodic `L²` adjoint and first/second-order eigenvalue equivalence |
| [RotatedDerivConsistency.lean](Papers/arxiv_2606_03599/RotatedDerivConsistency.lean) | Section 3.2 rotated derivative reconstruction and Remark 3.1 trig/error bounds |
| [BlochShift1D3D.lean](Papers/arxiv_2606_03599/BlochShift1D3D.lean) | Appendix B 1D and 3D Bloch shift unitarity, commutation, and unitary DFT diagonalization |
| [BodyDiagShiftSymbols.lean](Papers/arxiv_2606_03599/BodyDiagShiftSymbols.lean) | Section 3.2–3.3 body-diagonal shift unitarity, Fourier symbols, DFT diagonalization, and Hermitian/PSD `A_h` |
| [ParityOperatorAlgebra.lean](Papers/arxiv_2606_03599/ParityOperatorAlgebra.lean) | Section 4.1–4.2 half-period symbol invariance, parity algebra, and shift-parity commutation |
| [ParityBlocking.lean](Papers/arxiv_2606_03599/ParityBlocking.lean) | Section 4.2–4.3 parity invariance (Theorem 4.1), projectors, direct sum, and reduced GEP (Corollary 4.2) |
| [ParityFourierOrbits.lean](Papers/arxiv_2606_03599/ParityFourierOrbits.lean) | Section 5.2 half-period Fourier orbits, quotient representative sets `R`, and canonical representative set |
| [ParityFourierBasis.lean](Papers/arxiv_2606_03599/ParityFourierBasis.lean) | Section 5.2 folding vectors, folding matrices `F_σ`, orthonormal block Fourier bases `T_σ`, and GEP reduction |
| [FourierSymbolBlocks.lean](Papers/arxiv_2606_03599/FourierSymbolBlocks.lean) | Section 5.3 unified full/block Fourier modes, symbol blocks `B̂_{ξ,h}(m)`, and transformed velocity operator |
| [WeightedLocalSVD.lean](Papers/arxiv_2606_03599/WeightedLocalSVD.lean) | Section 5.4 matrix square roots `Ψ^{±1/2}`, local `Ψ`-weighted rectangular SVD, and global SVD factors |
| [FourierSVDReduction.lean](Papers/arxiv_2606_03599/FourierSVDReduction.lean) | Section 5.4 global weighted SVD, material core matrix `A_{ξ,h,e}`, and two-sided compact core equivalence |
| [GammaZeroModes.lean](Papers/arxiv_2606_03599/GammaZeroModes.lean) | Appendix C four scalar zero-derivative modes `χ_μ` at `Γ` and annihilation by `B_h(0)ᴴ` |
| [GammaNullspace.lean](Papers/arxiv_2606_03599/GammaNullspace.lean) | Appendix C & Section 6.2 exact 12D full / 3D sector `Γ`-point nullspace characterization |
| [ShiftInvertDeflation.lean](Papers/arxiv_2606_03599/ShiftInvertDeflation.lean) | Section 6.1–6.2 shift-invert positive definiteness, abstract rank-deficiency deflation, and `M`-orthonormal basis construction |
| [GammaPointDeflation.lean](Papers/arxiv_2606_03599/GammaPointDeflation.lean) | Section 6.2 full rank-12 and sectorwise rank-3 `Γ`-point deflation positivity and spectral preservation |
| [FCCCrystalParams.lean](Papers/arxiv_2606_03599/FCCCrystalParams.lean) | Section 7.1 FCC crystal lattice, IBZ points, low-quartz/silicon parameters, subpixel mixing, and `PosDef` proofs |
| [FCCCrystalBenchmark.lean](Papers/arxiv_2606_03599/FCCCrystalBenchmark.lean) | Section 7.1 91-point IBZ Bloch path, instantiated benchmark spectral theorems, and `2 × 2 × 2` non-vacuity witness |

## Verification

Verified on a single frozen commit `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `runLinter --no-build 'Papers.arxiv_2606_03599'`, `module-system 'Papers.arxiv_2606_03599'`, and static hygiene checks.
