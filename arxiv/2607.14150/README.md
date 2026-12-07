# Tensor Network Methods for Advection–Diffusion–Reaction Systems Using Quantum-Inspired Representations (`arXiv:2607.14150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and truncation-error propagation theory in Nahid Binandeh Dehaghani, Rafal Wisniewski, and A. Pedro Aguiar, *Tensor Network Methods for Advection–Diffusion–Reaction Systems Using Quantum-Inspired Representations* (`arXiv:2607.14150v1`).

## Formalization Notes

None.

All formalizable mathematical definitions, constructions, and Proposition 1 (*Propagation of truncation errors*) in `Final.tex` (`arXiv:2607.14150v1`) hold verbatim as stated without repair hypotheses.

## Source & Attribution

- **Title**: *Tensor Network Methods for Advection–Diffusion–Reaction Systems Using Quantum-Inspired Representations*
- **Author(s)**: Nahid Binandeh Dehaghani, Rafal Wisniewski, A. Pedro Aguiar
- **Copyright**: Copyright © 2026 Nahid Binandeh Dehaghani, Rafal Wisniewski, A. Pedro Aguiar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14150 (`arXiv:2607.14150v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**: All mathematical definitions, constructions, algebraic identities, finite-difference MPO realizations, SVD manifold compression operators, and Proposition 1 (*Propagation of truncation errors* across neutral $q = 1$, contractive $0 \le q < 1$, and dissipative explicit Euler regimes) from `Final.tex` (`arXiv:2607.14150v1`), together with concrete non-vacuity and sharpness witnesses.
- **Empirical simulations not formalized as theorems**: The numerical RK45 reference simulations and empirical bond-dimension plots reported in Section V are computational benchmarks rather than formal mathematical propositions; the underlying discrete operators, grid dimensions (`d = 2, L = 9, \chi_{\max} = 60`), and spatial bond-profile diagnostics (`bondProfile`, `meanBondDim`) are formalized and verified to jointly satisfy the theoretical hypotheses.

## Module Architecture

All paper-specific declarations reside inside `namespace Papers.arxiv_2607_14150` and are re-exported by `Papers/arxiv_2607_14150.lean`:

1. **`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator`** (reusable foundation):
   - Matrix product operators (`TensorTrain.TTOperator`), composite `PiTensorProduct` state-space isomorphisms (`piTensorEquiv`, `piTensorKet`), modewise Kronecker MPO-to-TT contractions (`applyTT`), identity/scaling/direct-sum/composition operations, spatial mode concatenation (`appendMode`, `splitModeEquiv`, `appendRank`, `append`), left- and right-canonical core conditions (`IsLeftCanonicalAt`, `IsRightCanonicalAt`), and mixed-canonical Frobenius and Schmidt singular-value invariance (`sum_sq_mul_center_mul_eq`, `posSingularValueSet_mul_center_mul`).
2. **`PaperLib.NumericalAnalysis.TimeIntegration.ProjectedStep`** (reusable foundation):
   - Projected discrete time-stepping rollouts `x_{k+1} = P(F(x_k))` vs. untruncated rollouts `y_{k+1} = F(y_k)` (`projectedRollout`, `untruncatedRollout`, `projectedTruncationError`), affine norm recurrences, finite geometric-series error bounds, closed-form neutral/contractive/expansive envelopes, automatic nonnegativity of tolerances and Lipschitz constants on nontrivial normed spaces, coercive Hilbert-space dissipativity contraction for `I + Δt (-γ I + B)`, and scalar attainment / subsingleton counterexample benchmarks.
3. **`Papers/arxiv_2607_14150/Background.lean`**:
   - Little-endian base-`d` grid encoding (`baseDigitEquiv`), 2D row-major indexing (`rowMajorEquiv`), quantum-inspired tensorization isomorphism (`tensorizeEquiv`, `encodeKet`, `decodeKet`), `MPSState` (`paramCount_le`, `bondProfile`, `meanBondDim`, canonical forms, mixed-canonical Schmidt spectrum), and `MPOOperator` (`applyMPS`, `coreMat_applyMPS`, `reactionOp`, `append`, 2D slice actions).
4. **`Papers/arxiv_2607_14150/Framework.lean`**:
   - Continuous `p`-dimensional ADR PDE (`continuousADROp`, `IsContinuousADRSolution`, exact exponential wave/reaction solutions `adrExpMode`), general `p`-dimensional ADR MPO assembly (`adrMPO`, `adrEulerMPS`), explicit 3-channel Kazeev–Khoromskij binary finite-difference tridiagonal MPOs (`tridiagMPO`, `maxBondDim_tridiagMPO_eq_three`), 1D and 2D centered advection/Laplacian/ADR MPOs (`centeredAdvection1DMPO`, `centeredLaplacian1DMPO`, `adr1DMPO`, `adr2DMPO`), discrete skew-symmetry (`inner_centeredAdvection1DMPO_self_eq_zero`), negative semidefiniteness (`inner_centeredLaplacian1DMPO_self_nonpos`), and operator-norm bounds.
5. **`Papers/arxiv_2607_14150/Methodology.lean`**:
   - Admissible bounded-rank MPS sets (`admissibleMPSGridSet`, `admissibleMPSKetSet`), mixed-canonical center-matrix SVD truncation (`svdTruncateCenter`), constructive bipartite SVD-truncated MPS compressor (`bipartiteMatrixMPS`, `bipartiteSVDCompressMPS`, `bipartiteSVDProject`), explicit Euler MPO–MPS and grid rollouts (`mpoExplicitEulerStep`, `adrExplicitEulerMap`, `qtnProjectedTrajectory`, `mpsProjectedRollout`), Proposition 1 global truncation error bounds (`norm_qtnTruncationError_succ_le`, `norm_qtnTruncationError_le_of_eq_one`, `norm_qtnTruncationError_le_of_lt_one`, `norm_qtnTruncationError_piecewise_le`, `norm_qtnTruncationError_contractive_adr_le`, `norm_mpsProjectedRollout_sub_untruncated_le`), and an intended-domain joint witness (`exists_contractive_adr_methodology_witness`).

## Statement-to-Declaration Map

| Source Reference (`Final.tex`) | Mathematical Content | Lean Declaration(s) in `Papers.arxiv_2607_14150` |
|:--- |:--- |:--- |
| Section II (`\label{sec:background}`, Eq. (1)) | Base-`d` grid tensorization & basis expansion | `baseDigitEquiv`, `ketBasis`, `tensorizeEquiv`, `encodeKet`, `decodeKet`, `tensorizeEquiv_apply_eq_sum_ket` |
| Section II | Matrix product states & $O(L d \chi^2)$ parameter count | `MPSState`, `MPSState.coreMat`, `MPSState.amplitude`, `MPSState.maxBondDim`, `MPSState.paramCount_le` |
| Section II | Left/right canonical forms & mixed-canonical Schmidt spectrum | `MPSState.IsLeftCanonicalAt`, `MPSState.IsRightCanonicalAt`, `MPSState.posSingularValueSet_mixedCanonical`, `MPSState.sum_sq_mixedCanonical_sub_eq` |
| Section II (`\label{sec:background}`, Eq. (2)) & Remark 1 | Matrix product operators, Kronecker action & reaction MPO | `MPOOperator`, `MPOOperator.applyMPS`, `MPOOperator.coreMat_applyMPS`, `MPOOperator.reactionOp` |
| Section III (`\label{sec:QTN}`, Eq. (3)) | Continuous `p`-dimensional ADR PDE | `coordDeriv1`, `coordDeriv2`, `continuousADROp`, `IsContinuousADRSolution`, `adrExpMode`, `isContinuousADRSolution_adrExpMode` |
| Section III | 2D row-major ordering $n = \ell_x + 2^{L_x}\ell_y$ & tensor concatenation | `rowMajorEquiv`, `baseDigitEquiv_append`, `MPSState.append`, `MPOOperator.append`, `toGridLinearMap_append_idOp_rowMajorEquiv` |
| Section III | `p`-dimensional ADR MPO & explicit Euler MPS step | `mpoFinSum`, `adrMPO`, `adrEulerMPS`, `toKet_adrEulerMPS`, `toGrid_adrEulerMPS` |
| Section III (`\label{sec:QTN}`, Example) | Bond-3 finite-difference MPOs in 1D and 2D | `tridiagMPO`, `maxBondDim_tridiagMPO_eq_three`, `centeredLaplacian1DMPO`, `centeredAdvection1DMPO`, `adr1DMPO`, `adr2DMPO` |
| Section IV | Admissible MPS manifold & SVD compression $\Pi_{\chi_{\max}, \varepsilon_{\mathrm{SVD}}}$ | `admissibleMPSGridSet`, `admissibleMPSKetSet`, `svdTruncateCenter`, `bipartiteSVDCompressMPS`, `bipartiteSVDProject` |
| Section IV (`\label{sec:method}`, Proposition 1) | Global propagation of truncation errors ($q = 1$, $0 \le q < 1$, and dissipative Euler) | `norm_qtnTruncationError_succ_le`, `norm_qtnTruncationError_le_of_eq_one`, `norm_qtnTruncationError_le_of_lt_one`, `norm_qtnTruncationError_piecewise_le`, `norm_qtnTruncationError_contractive_adr_le`, `norm_mpsProjectedRollout_sub_untruncated_le` |
| Remarks 2–4 & Section V | CFL dissipativity bounds, rank growth & bond-dimension profiles | `inner_centeredAdvection1DMPO_self_eq_zero`, `inner_centeredLaplacian1DMPO_self_nonpos`, `norm_centeredAdvection1DMPO_le`, `norm_centeredLaplacian1DMPO_le`, `MPSState.bondProfile`, `MPSState.meanBondDim_le_maxBondDim`, `exists_contractive_adr_methodology_witness` |
