# Analog Computing with Hybrid Couplers and Phase Shifters

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two compiled-source discrepancies were observed while formalizing *Analog Computing with Hybrid Couplers and Phase Shifters* (`arXiv:2603.24604v2`, `main.tex`). Both have compiling counterexamples on genuine carriers in Lean and straightforward amended statements that leave all downstream theorems intact.

### 1. Permutation Network Port-Connection Index Order (`main.tex:334`, Section III)

- **Source location**: `main.tex`, line 334 (discussion following Definition 4 in Section III, `arXiv:2603.24604v2`).
- **Observed discrepancy**: Definition 4 defines a $2N$-port permutation network with scattering matrix
  $$\mathbf{S} = \begin{bmatrix} \mathbf{0}_N & \mathbf{P}^T \\ \mathbf{P} & \mathbf{0}_N \end{bmatrix},$$
  so that reflected output waves satisfy $\mathbf{b}_2 = \mathbf{S}_{21}\mathbf{a}_1 = \mathbf{P}\mathbf{a}_1$ and reflected input waves satisfy $\mathbf{b}_1 = \mathbf{S}_{12}\mathbf{a}_2 = \mathbf{P}^T\mathbf{a}_2$. Consistent with this formula, Eq. (10) and Fig. 2(e) depict port $1$ connected to port $6$ ($N + 2$) with $[\mathbf{P}]_{2,1} = 1$ (0-indexed `(1, 0)`) and $[\mathbf{P}]_{1,2} = 0$ (0-indexed `(0, 1)`). However, the prose at `main.tex:334` states that port $i$ and port $N+k$ are interconnected if and only if $[\mathbf{P}]_{i,k} = 1$, reversing the row and column indices relative to $\mathbf{S}_{21} = \mathbf{P}$.
- **Lean counterexample**: [`Papers.arxiv_2603_24604.permNetwork_interconnection_erratum_counterexample`](Papers/arxiv_2603_24604/Interconnection.lean) shows on the paper's own permutation matrix `examplePermMatrix4` (Eq. (10), satisfying `Matrix.IsPermutationMatrix`) that injecting a unit wave at port $1$ (`Sum.inl 0`) produces a unit wave at port $6$ (`Sum.inr 1`), while `examplePermMatrix4 0 1 = 0` and `examplePermMatrix4ᵀ 0 1 = 1`, giving a counterexample to the biconditional with $[\mathbf{P}]_{i,k} = 1$.
- **Formalized statement**: [`Papers.arxiv_2603_24604.permNetwork_interconnection_iff`](Papers/arxiv_2603_24604/Interconnection.lean) establishes that, under Definition 4, input port $i$ and output port $N+k$ are bidirectionally connected if and only if $[\mathbf{P}]_{k,i} = 1$ (equivalently $[\mathbf{P}^T]_{i,k} = 1$).

### 2. Hybrid Coupler Phase Parameters in Necessity Proof (`main.tex:782`, Section IV.B)

- **Source location**: `main.tex`, line 782 (Section IV.B, Proof of Necessity, `arXiv:2603.24604v2`).
- **Observed discrepancy**: After factoring each subnetwork transmission matrix as $\bar{\mathbf{S}}_\ell = \mathbf{P}_{\ell,\mathrm{out}}\mathbf{D}_\ell\mathbf{P}_{\ell,\mathrm{in}}$ with each hybrid coupler block $\mathbf{D} = \frac{1}{\sqrt{2}}\begin{bmatrix} j & 1 \\ 1 & j \end{bmatrix}$ (`main.tex:768`), the text at `main.tex:782` identifies $\mathbf{D}$ as a block of the form Eq. (29),
  $$\mathbf{D}_{\ell,c} = \frac{1}{\sqrt{2}} \begin{bmatrix} e^{j\theta_{\ell,c,11}} & e^{j\theta_{\ell,c,12}} \\ e^{j\theta_{\ell,c,21}} & e^{j\theta_{\ell,c,22}} \end{bmatrix}, \quad \theta_{\ell,c,22} = \pi - \theta_{\ell,c,11} + \theta_{\ell,c,12} + \theta_{\ell,c,21},$$
  by setting $\theta_{\ell,c,11} = \theta_{\ell,c,22} = 0$ and $\theta_{\ell,c,12} = \theta_{\ell,c,21} = \pi/2$. These diagonal and off-diagonal phase assignments are swapped: $(\theta_{11}, \theta_{12}, \theta_{21}) = (0, \pi/2, \pi/2)$ produces $\frac{1}{\sqrt{2}}\begin{bmatrix} 1 & j \\ j & 1 \end{bmatrix} \neq \mathbf{D}$ (and $\theta_{22} = 2\pi$ in Eq. (29)).
- **Lean counterexample**: [`Papers.arxiv_2603_24604.couplerPhaseBlock_erratum_counterexample`](Papers/arxiv_2603_24604/MainTheorem.lean) proves `couplerPhaseBlock 0 (Real.pi / 2) (Real.pi / 2) ≠ hybridCouplerTransmission` together with `Real.pi - 0 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi`.
- **Formalized statement**: [`Papers.arxiv_2603_24604.hybridCouplerTransmission_eq_couplerPhaseBlock`](Papers/arxiv_2603_24604/MainTheorem.lean) proves `hybridCouplerTransmission = couplerPhaseBlock (Real.pi / 2) 0 0` ($\theta_{\ell,c,11} = \theta_{\ell,c,22} = \pi/2$ and $\theta_{\ell,c,12} = \theta_{\ell,c,21} = 0$), which completes the necessity direction of Theorem 1 in `IsImplementableNetwork.exists_hasCouplerPhaseDecomposition`.

## Source & Attribution

- **Title**: *Analog Computing with Hybrid Couplers and Phase Shifters*
- **Author(s)**: Matteo Nerini, Xuekang Liu, Bruno Clerckx
- **Copyright**: Copyright © 2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24604 (`arXiv:2603.24604v2`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, and examples are inside namespace `Papers.arxiv_2603_24604`, proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

### Covered Mathematical Content (`arXiv:2603.24604v2`)

- **Multiport MiLAC wave model & scattering algebra (Sections II–III, Appendices A–B)**: Port voltages/currents and transfer equation $\mathbf{v}_2 = \frac{1}{2}\mathbf{S}_{21}\mathbf{u}$ (`milac_outputVoltage_eq`); definitions, unitarity, and reciprocity of hybrid couplers, phase shifters, interconnections, and permutation networks (Definitions 1–4); inductive network implementability (Definition 5) and matched/reciprocal scattering matrices (Definition 6); series and parallel scattering formulas for general and matched networks (Propositions 1–2, Corollaries 1–2).
- **Main characterization theorem (Sections III–IV, Theorem 1)**: Coupler-phase block synthesis (`couplerPhaseBlock_synthesis`) and the bidirectional characterization `isImplementableNetwork_iff` / `isImplementableNetwork_matchedReciprocal_iff` connecting implementable $2N$-port microwave networks to alternating layered products of permutation matrices and coupler-phase block-diagonal layers, together with global reciprocity (`IsImplementableNetwork.transpose_eq`), unitarity (`IsImplementableNetwork.mem_unitaryGroup`), and a nontrivial 8-port witness (`nondegenerate_eightPort_implementable`).
- **DFT realization & explicit circuits (Sections V–VI, Appendix C)**: Odd-even permutation matrix $\tilde{\mathbf{P}}_N$ (Definition 7), radix-2 FFT butterfly factorization (Lemma 1), conjugation equivalence and recursive Kronecker identity (Appendix C), $2^L$-point DFT layered decomposition (Proposition 3), MiLAC implementability and coupler count $C^{\mathrm{DFT}} = 2^{L-1}L = \frac{N}{2}\log_2 N$ (Corollary 3), and concrete layered circuits and coupler counts $(1, 4, 12, 32)$ for $N \in \{2, 4, 8, 16\}$ (Note: in `figs/fig-DFT16-v1.pdf`, the rightmost layer labels accidentally repeat $\mathbf{D}_3, \mathbf{P}_3$ in place of $\mathbf{D}_4, \mathbf{P}_4$, whereas Eq. (57) and the proof are accurate).
- **Hadamard & Haar transforms (Sections VII–VIII, Appendices D–E)**: Recursive normalized Hadamard matrices $\mathbf{H}_{2^L}$ (Definition 8) bridged to `Matrix.hadamardPowTwo` and `Matrix.isHadamard_hadamardPowTwo`, layered decomposition and MiLAC implementability (Proposition 4, Corollary 4), coupler count $C^{\mathrm{Hadamard}} = 2^{L-1}L$; recursive normalized Haar matrices $\mathbf{W}_{2^L}$ (Definition 9), orthogonality/unitarity, layered decomposition and MiLAC implementability (Proposition 5, Corollary 5), and coupler count comparison $C^{\mathrm{Haar}} = 2^L - 1 \le 2^{L-1}L$ (strictly smaller for $L \ge 2$).
- **Calibration metrics & Algorithm 1 structure (Section IX)**: Ideal/raw/phase-calibrated outputs, NMSE and cosine similarity/distance, Cauchy–Schwarz bounds and exact-alignment characterizations, global phase sensitivity vs. rotation invariance, Monte Carlo sample mean/variance identities, diagonal input-output calibration and regularized Frobenius objective $J$ (with opposite-phase gauge invariance and physical realization via phase shifters and amplitude scalings), and closed-form column/row least-squares optimality and multi-start selection optimality for Algorithm 1.

### Out of Formal Theorem Scope

Hardware fabrication, VNA S-parameter measurements (and the empirical numerical values reported in Table I, S-parameter plots, and CDF curves in Section IX), pseudo-random draws, and numerical MATLAB `fminunc` Quasi-Newton iterations in Step 2 of Algorithm 1 are experimental/numerical procedures outside the scope of mathematical Lean theorems (multi-start minimization in Step 2 is captured mathematically via optimality over finite candidate starts in `algMultiStartBest_le`).

### Canonical Carriers Reused

- `Matrix.IsPermutationMatrix` (`PaperLib.LinearAlgebra.Matrix.NonnegCyclic`)
- `Matrix.dftMatrix` (`PaperLib.LinearAlgebra.Matrix.Spark`)
- `Matrix.IsHadamard`, `Matrix.hadamardTwo`, `Matrix.hadamardPowTwo`, `Matrix.isHadamard_hadamardPowTwo` (`PaperLib.Combinatorics.BlockDesign.Hadamard`)
- `Matrix.unitaryGroup`, `Matrix.permMatrix_mem_unitaryGroup` (`Mathlib.LinearAlgebra.UnitaryGroup`, `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic`)
- `EuclideanSpace ℂ (Fin N)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `Matrix.frobeniusInnerProductSpace`, `Matrix.frobenius_norm_sq_eq_sum_normSq` (`TauCeti.Analysis.Matrix.Frobenius`)

## Module Structure & Source Correspondence

| Module | Source Section(s) | Key Lean Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2603_24604/Defs.lean) | Sec. II (Eqs. (1)–(5)), Sec. III (Defs. 1–6), Sec. V (Def. 7) | `portVoltage`, `portCurrent`, `hybridCouplerScattering`, `phaseShifterScattering`, `interconnectionScattering`, `permNetworkScattering`, `examplePermMatrix4`, `seriesScattering`, `parallelScattering`, `couplerPhaseBlock`, `layerBlockDiag`, `IsLayerBlockDiag`, `HasCouplerPhaseDecomposition`, `IsImplementableNetwork`, `oddEvenPerm` |
| [Interconnection.lean](Papers/arxiv_2603_24604/Interconnection.lean) | Sec. II, Sec. III (Props. 1–2, Cors. 1–2), Apps. A–B | `milac_outputVoltage_eq`, `oddEvenPerm_conj_blockDiagTwo`, `oddEvenPerm_conj_kroneckerFin_one_left`, `permNetwork_interconnection_iff`, `examplePermMatrix4_mulVec`, `permNetwork_interconnection_erratum_counterexample`, `seriesScattering_wave_eq`, `parallelScattering_wave_eq`, `seriesScattering_matched`, `parallelScattering_matched`, `IsMatchedScattering.series`, `IsMatchedScattering.parallel` |
| [MainTheorem.lean](Papers/arxiv_2603_24604/MainTheorem.lean) | Sec. III (Thm. 1), Sec. IV | `couplerPhaseBlock_synthesis`, `hybridCouplerTransmission_eq_couplerPhaseBlock`, `couplerPhaseBlock_erratum_counterexample`, `isImplementableNetwork_iff`, `isImplementableNetwork_matchedReciprocal_iff`, `IsImplementableNetwork.transpose_eq`, `IsImplementableNetwork.mem_unitaryGroup`, `nondegenerate_eightPort_implementable` |
| [DFT.lean](Papers/arxiv_2603_24604/DFT.lean) | Sec. V (Lem. 1, Prop. 3, Cor. 3), App. C | `oddEvenPerm_four`, `oddEvenPerm_eight`, `dftMatrix_two_mul_fft`, `dftMatrix_fft_factorization`, `oddEvenPerm_conj_dftLayerBlock`, `dftMatrix_pow_two_succ`, `dftMatrix_eq_alternatingLayerProd`, `isImplementableNetwork_dftMatrix`, `dftNetwork_milac_computes_dft`, `dftCouplerCount` |
| [DFTExamples.lean](Papers/arxiv_2603_24604/DFTExamples.lean) | Sec. VI (Eqs. (51), (55)–(57)) | `dftMatrix_two_eq_F2`, `dft2CircuitScattering_eq`, `dftMatrix_four_eq_F4`, `dft4CircuitScattering_eq`, `dftMatrix_eight_eq_F8`, `dftMatrix_sixteen_eq_F16`, `dftCouplerCount_examples`, `dftCouplerCount_eq_logb` |
| [Hadamard.lean](Papers/arxiv_2603_24604/Hadamard.lean) | Sec. VII (Def. 8, Prop. 4, Cor. 4), App. D | `hadamardMatrixReal`, `hadamardMatrix`, `hadamardMatrixReal_eq_inv_sqrt_smul`, `hadamardMatrix_mem_unitaryGroup`, `hadamardMatrix_eq_alternatingLayerProd`, `isImplementableNetwork_hadamardMatrix`, `hadamardNetwork_milac_computes_hadamard`, `hadamardCouplerCount_eq_logb` |
| [Haar.lean](Papers/arxiv_2603_24604/Haar.lean) | Sec. VIII (Def. 9, Prop. 5, Cor. 5), App. E | `haarMatrixReal`, `haarMatrix`, `haarMatrixReal_mul_transpose`, `haarMatrix_mem_unitaryGroup`, `haarMatrix_eq_alternatingLayerProd`, `isImplementableNetwork_haarMatrix`, `haarNetwork_milac_computes_haar`, `haarCouplerCount_sum`, `haarCouplerCount_le_dft`, `haarCouplerCount_lt_dft` |
| [Experiment.lean](Papers/arxiv_2603_24604/Experiment.lean) | Sec. IX (ideal/raw output models, calibration metrics, Algorithm 1, objective $J$) | `idealDftOutput`, `norm_idealDftOutput`, `nmseError`, `cosineSimilarity`, `cosineDistance`, `cosineSimilarity_le_one`, `cosineDistance_phaseCalibratedOutput`, `monteCarloStd_sq_eq`, `calibrationObjective`, `calibrationObjective_opposite_phase_gauge`, `algInputInit_optimal`, `algOutputInit_optimal`, `algStep1Init_frobenius_le`, `algMultiStartBest_le`, `diagonal_amp_phase_factorization` |
| [Papers/arxiv_2603_24604.lean](Papers/arxiv_2603_24604/) | Top-level umbrella | Re-exports all eight modules above |
