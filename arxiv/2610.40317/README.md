# Formalization of `arXiv:2610.40317v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Transport in spinful non-Hermitian gauge lattices* inside `namespace Papers.arxiv_2610_40317`. All mathematical results are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

## Formalization Notes

None. All compiled mathematical definitions, constructions, and claims in `V3.tex` (`arXiv:2610.40317v2`) were formalized faithfully as stated under their stated and standard standing hypotheses.

## Source & Attribution

- **Title**: *Transport in spinful non-Hermitian gauge lattices*
- **Author(s)**: Hamed Ghaemi-Dizicheh, Shahram Dehdashti, Janis Nötzel
- **Copyright**: Copyright © 2026 Hamed Ghaemi-Dizicheh, Shahram Dehdashti, Janis Nötzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40317 (`arXiv:2610.40317v2`); arXiv cond-mat.mes-hall (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file**: `V3.tex` (`arXiv:2610.40317v2`, English). Every compiled mathematical definition, construction, identity, proposition, and theorem across Sections II–V and Appendix A (excluding `%`-commented-out lines in `V3.tex`) is formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical figures & floating-point illustrations**: Floating-point root solves and plotted sweeps in Sections III–V are formalized via their exact algebraic, spectral, singular-value, and differential laws, paired with exact algebraic witnesses (`bipolar_nhse_fig2_witness`, `benchmark_nonCommute_hop`, `benchmark_orthoMax_eq`, `sensing_joint_nonvacuity_witness`, `polarimetric_nonvacuity_witness`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Canonical Carriers Reused

- `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`) for spin-1/2 Pauli operators and trace/determinant/commutator identities.
- `Polynomial.Chebyshev.U`, `Polynomial.Chebyshev.S` (`Mathlib.RingTheory.Polynomial.Chebyshev`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema`) and `Matrix.pow_eq_chebyshevS_smul_sub` (`PaperLib.LinearAlgebra.UnimodularTrace.ChebyshevPower`) for unimodular transfer powers and exact OBC roots.
- `Matrix.fromBlocks` (`Mathlib.LinearAlgebra.Matrix.SchurComplement`), `NormedSpace.exp` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), and `Matrix.unitaryGroup` / `Matrix.specialUnitaryGroup`.
- `Matrix.minSingularValue` (`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`) and `Matrix.l2_opNorm_eq_singularValues_zero` (`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`) for SVD residuals.
- `Matrix.blochMap` (`PaperLib.Analysis.Matrix.NumericalRangeTwo`) for the spinor Bloch-sphere geometry and projective uniqueness.
- `HasDerivAt` (`Mathlib.Analysis.Calculus.Deriv.Basic`) for first-order polarimetric and threshold sensitivities.

## Module Inventory

| Module | Sections Covered | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.40317.lean` | Umbrella export | Public re-export of all 8 submodules |
| `Papers/arxiv-2610.40317/SpinfulAlgebra.lean` | Sec. III | `SpinAxis`, `pauliMat`, `pauliVec`, `onsiteMatrix`, `gaugeMatrix`, `gaugeMatrix_eq_cos_add_sin`, `gaugeMatrix_comm_leviCivita`, `not_commute_of_ne_axis`, `compCos`, `compAxisVec`, `gaugeMatrix_mul_gaugeMatrix_exp` |
| `Papers/arxiv-2610.40317/SpinfulModel.lean` | Sec. III | `hopL`, `hopR`, `basisV₀`, `basisW₀`, `spinfulJL`, `spinfulJR`, `spinfulK`, `oneSiteTransfer`, `spinfulSupercellTransfer`, `det_oneSiteTransfer`, `oneSiteTransfer_mulVec_iff`, `spinfulSupercellTransfer_mulVec_iff` |
| `Papers/arxiv-2610.40317/TransferFramework.lean` | Sec. II & App. A | `rangeTwoJL`, `rangeTwoJR`, `rangeTwoK`, `ActiveChannelDecomp`, `reducedTransfer`, `activeChannel_recursion_iff_reducedTransfer`, `wideBandOneSiteLead`, `modalBasisQ`, `modalTransfer`, `rL`, `tLR`, `rR`, `tRL`, `scatteringMatrix`, Table 1 equivalences, `Fin 2` counterexamples |
| `Papers/arxiv-2610.40317/AbelianSpectra.lean` | Sec. III.A.1 | `spinSign`, `spinBasisVec`, `spinDiagUnitary`, `abelianSectorTransfer`, `abelianDecouplingUnitary`, `oneSiteTransfer_abelian_decoupling`, `abelianPBCEnergy`, `abelianGBZRadius`, `bipolar_nhse_fig2_witness`, `chebyshevU_complex_eval_eq_zero_iff`, `abelianOBCEnergy`, `abelianOBCEigenstate` |
| `Papers/arxiv-2610.40317/NonAbelianSpectra.lean` | Sec. III.A.2 | `nonBlochH`, `nonBlochHVec`, `nonBlochQuartic`, `det_oneSiteTransfer_sub_smul_scalar`, `nonBlochAnsatz`, `nonAbelianBoundaryMatrix`, `det_oneSiteTransfer_pow_sub_one_iff`, `det_pow_toBlocks₁₁_eq_zero_iff`, `transferBlockRec`, `orthoMaxTransfer`, `benchmark_orthoMax_eq` |
| `Papers/arxiv-2610.40317/AbelianTransport.lean` | Secs. II–III, IV, IV.A | `leftLeadTransfer`, `rightLeadTransfer`, `spinfulTransportTransfer`, `spinfulModalTransfer`, `abelianTransportTransfer`, `modalTransfer1x1`, `abelianFPlus`, `abelianFMinus`, `abelianR`, `chebyshevU_cassini`, `abelian_scattering_eq`, `norm_abelianTLR_div_abelianTRL_eq_gbz`, `spinfulModalTransfer_abelian_rR_eq_rL` |
| `Papers/arxiv-2610.40317/SpinorsAndResiduals.lean` | Sec. IV.B | `pumpedOnsite`, `lossOnsite`, `zeemanPumpedOnsite`, `signedCrossingGain`, `svMin`, `svMax`, `poleResidual`, `zeroResidual`, `leftReflResidual`, `rightReflResidual`, `leftTranspResidual`, `rightTranspResidual`, `leftInvisMatrix`, `rightInvisMatrix`, `leftInvisResidual`, `rightInvisResidual`, `blochVec`, `spinFidelity`, counterexamples |
| `Papers/arxiv-2610.40317/SensingSymmetry.lean` | Sec. V | `effectiveChainMatrix`, `modalTransfer_relation_iff_effectiveChainMatrix`, `reflectPerp`, `rL_eq_unitary_conj_rR_reflectPerp_transpose`, `unpolarizedReflectance`, `directionalContrast`, `directionalContrast_reflectPerp`, `hasDerivAt_blochVec_of_leftInvisible`, `hasMatrixDerivAt_spinfulModalTransfer_linear`, `sensing_joint_nonvacuity_witness`, `polarimetric_nonvacuity_witness` |
