# Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Facundo Franchino, Eloi Moliner, and Vesa Välimäki**, *"Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms"*, `arXiv:2609.29119v1` (2026).

## Source & Attribution

- **Title**: *Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms*
- **Author(s)**: Facundo Franchino, Eloi Moliner, Vesa Välimäki
- **Copyright**: Copyright © 2026 Facundo Franchino, Eloi Moliner, Vesa Välimäki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29119 (`arXiv:2609.29119v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, identities, theorems, executable circuit constructions, adjoint derivations, and arithmetic depth and block-width bounds of `arXiv:2609.29119v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Invertible Nonstationary Gabor / Constant-$Q$ Transform (Section 2)**:
   - Unnormalised discrete Fourier transform (DFT) matrix $F_n \in \mathbb{C}^{n \times n}$ with $[F_n]_{kj} = e^{-2\pi i k j / n}$ and normalised inverse $F_n^{-1} = \frac{1}{n} F_n^H$, with exact two-sided matrix inversion (`dftMatrix_mul_invDftMatrix`, `invDftMatrix_mul_dftMatrix`, `dftMatrix_inv`).
   - Multi-band constant-$Q$ filterbank `CQTFilterbank` with ragged band lengths $M_\lambda$, real spectral windows $g_\lambda \in \mathbb{R}^N$, and selection matrices $E_\lambda \in \mathbb{R}^{M_\lambda \times N}$.
   - Painless frame condition $a_k = \sum_\lambda M_\lambda g_{\lambda,k}^2 > 0$, canonical dual synthesis weights $h_{\lambda,k} = M_\lambda g_{\lambda,k} / a_k$, partition of unity $\sum_\lambda h_{\lambda,k} g_{\lambda,k} = 1$ (`sum_dualWindow_mul_window_eq_one`), and exact full-spectrum synthesis reconstruction $S(T(x)) = x$ (`fullSpectrumSynthesis_cqtAnalysis`).

2. **Packed Routing and Exact Factorisation (Section 3, Figure 1)**:
   - Conjugate symmetry $X_{N-k} = \overline{X_k}$ ($1 \le k < N$) and realness at DC ($k = 0$) and Nyquist ($k = N/2$) for real signals $x \in \mathbb{R}^N$ of even length $N = 2L$ (`fullSpectrum_sub_eq_conj`, `fullSpectrum_zero_im`, `fullSpectrum_nyquist_im`).
   - Real-to-complex sample packing $P : \mathbb{R}^{2L} \simeq_{\mathbb{R}} \mathbb{C}^L$, $z_j = x_{2j} + i x_{2j+1}$ (`packSignal`, `unpackSignal`, `packLinearEquiv`), and packed spectrum $Z = F_L P x$.
   - Exact spectral untangling $X_k = \frac{1}{2}(1 - i\omega_k) Z_{k \bmod L} + \frac{1}{2}(1 + i\omega_k)\overline{Z_{-k \bmod L}}$ (`fullSpectrum_eq_untangleBin`) and spectral retangling $Z_q = \frac{1}{2}\bigl[(1 + i\overline{\omega_q}) X_q + (1 - i\overline{\omega_q})\overline{X_{L-q}}\bigr]$ (`packedSpectrum_eq_retangleBin`, `retangleBin_untangleBin`).
   - Band router $R_\lambda : Z \mapsto u_\lambda$ (`bandRouter`), its real-linearity (`bandRouterLinearMap`) and failure of complex-linearity (`bandRouter_not_complexLinear_example`), and exact packed analysis factorisation $c_\lambda = T_\lambda x = F_{M_\lambda}^{-1} R_\lambda F_L P x$ (`bandRouter_packedSpectrum_eq_bandSpectrum`, `bandAnalysis_eq_packed_factorisation`, `cqtAnalysis_eq_packed_factorisation`).
   - Dual router $\widetilde{R}_\lambda : u_\lambda \mapsto Z^{(\lambda)}$ (`dualRouter`), packed synthesis $S(\{c_\lambda\}_\lambda) = P^{-1} F_L^{-1} \sum_\lambda \widetilde{R}_\lambda F_{M_\lambda} c_\lambda$ (`packedSynthesis`), equivalence with conjugate-symmetrically completed full-spectrum synthesis (`packedSynthesis_eq_completedFullSpectrumSynthesis`), and exact packed waveform reconstruction $S(T(x)) = x$ (`packedSynthesis_cqtAnalysis`).

3. **Layered Block-Linear Circuits, Cooley–Tukey Factorisation, and Theorem 1 (Section 3.1)**:
   - Minimum bounded-radix factorisation length $\tau_r(n)$ (`radixDepth r n`), general power-of-two depth formula $\tau_{2^k}(2^a) = \lceil a / k \rceil$ (`radixDepth_two_pow`), and radix-$32$ depth formula $\tau_{32}(2^a) = \lceil a / 5 \rceil$ with $\tau_{32}(32768) = 3$ (`radixDepth_32_two_pow`, `radixDepth_32_32768`).
   - Non-duplicating monomial wiring (`MonomialWiring`), independent real block-linear layers (`BlockLayer`), and sequential layered circuits (`LayeredCircuit`), with exact `2m × 2n` real matrix embeddings `complexToRealMatrix` and `conjLinearToRealMatrix`.
   - Cooley–Tukey mixed-radix DFT and inverse DFT identities (`dftMatrix_mulVec_cooleyTukey`, `invDftMatrix_mulVec_cooleyTukey`) and executable layered Fourier circuits `dftCircuit` and `invDftCircuit` achieving depth `factors.length` and real block width at most $2r$.
   - Disjoint unordered packed pairs $\{q, (-q) \bmod L\}$ (`packedPair`, `packedPairEquiv`), pair fan-out $D_q$ (`pairFanOut`), maximum fan-out $D = \max_q D_q$ (`maxFanOut`), executable forward and dual router layers (`routerBlockLayer`, `dualRouterBlockLayer`), and **Theorem 1** (`ragged_fourier_factorisation`): executable three-stage `LayeredCircuit` implementations (`cqtAnalysisCircuit`, `packedSynthesisCircuit`) of analysis and synthesis with depth $d = \tau_r(L) + 1 + \max_\lambda \tau_r(M_\lambda)$ (`factorisationDepthBound`), real block width at most $w = \max\{2r, 4, 2D\}$ (`factorisationWidthBound`), and exact round-trip reconstruction, plus concrete non-vacuity instantiation on `exampleMultiBandFilterbank` (`ragged_fourier_factorisation_exampleMultiBandFilterbank`).

4. **Real Adjoints for Backpropagation (Section 3.2)**:
   - Real inner product $\langle u, v \rangle_{\mathbb{R}} = \mathrm{Re}(u^H v)$ on complex arrays (`complexRealInner`) and isometry of sample packing $P^\dagger = P^{-1}$ (`complexRealInner_packSignal`, `packSignal_realAdjoint`).
   - Real adjoint $R^\dagger y = A^H y + B^\top \overline{y}$ of any conjugate-linear matrix operator $R z = A z + B \overline{z}$ (`complexRealInner_conjLinearOp`).
   - Factored band analysis and synthesis adjoints $T_\lambda^\dagger = \frac{L}{M_\lambda} P^{-1} F_L^{-1} R_\lambda^\dagger F_{M_\lambda}$ (`bandAnalysis_realAdjoint`) and $S_\lambda^\dagger = \frac{M_\lambda}{L} F_{M_\lambda}^{-1} \widetilde{R}_\lambda^\dagger F_L P$ (`bandPackedSynthesis_realAdjoint`), together with the structural retangling identity for $R_\lambda^\dagger$ (`bandRouterAdjoint_eq_retangleBin`, reading the same packed pairs as $\widetilde{R}_\lambda$ with $g_{\lambda,k}$ in place of $h_{\lambda,k}$ and twice the weight at DC and Nyquist) and the dual untangling identity for $\widetilde{R}_\lambda^\dagger$ (`dualRouterAdjoint_eq_untangleBin`).

5. **Principal Configuration, 7-Layer Circuit Necessity Bound, Sliced Streaming, and Differentiable Round Trip (Sections 4 & 5, Tables 1 & 2)**:
   - Routing table weight identity $\frac{1}{2} g(1 + i\omega_k) = g - \alpha$ (`routerWeightBeta_eq_sub`), Table 1 9-octave 154-band layout at $N = 65536$ (`principalOctaveSpecs`, `principalPositiveBandCount_eq`, `principalTotalCoeffCount_eq`, `principalStftRelativeDiff_lt`, `principalFactorisationDepthBound_eq`, `principalFactorisationWidthBound_eq`).
   - 7-layer necessity lower bound under radix cap $r = 32$ proved directly for complex-entry-preserving layered circuits (`ComplexBlockLayer`, `ComplexLayeredCircuit`, `ComplexLayeredCircuit.rowSupport_card_le_pow`, `seven_layers_necessary_for_dft_and_bandIfft`, `seven_layers_necessary_of_maxWidth`, `principalDepth_eq_seven_and_necessary_circuit`) alongside the combinatorial dependency-cone version (`card_dependencyCone_le_pow`, `seven_layers_necessary_of_radix32`, `principalDepth_eq_seven_and_necessary`).
   - 50%-overlap sliced streaming reconstruction with an explicit Tukey raised-cosine transition window (`tukeyTransitionWindow`, `isHalfOverlapPartitionOfUnity_tukeyTransitionWindow`, `slicedOverlapAdd_reconstructs_signal`, `slicedOverlapAdd_tukeyTransitionWindow`), reconstruction SNR (`reconstructionSNR`, `reconstructionSNR_eq_logb`), and exact quadratic perturbation and Fréchet differentiability of the round-trip squared-error loss (`roundTripSquaredLoss_expansion`, `hasFDerivAt_roundTripSquaredLoss`).
   - Empirical GPU runtime benchmarks on NVIDIA A100 and V100 devices and single-precision FP32 empirical measurements in Section 5 are hardware experiments outside the scope of mathematical formalization; their underlying mathematical definitions and identities (reconstruction SNR, Table 1 coefficient counts, and backpropagation gradient formulas) are formalized.

## Module Mapping

| Source Section | Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2, Sec. 3, Eqs. (1)–(10) | `Papers/arxiv_2609_29119/PackedDFT.lean` | `dftMatrix`, `invDftMatrix`, `dftMatrix_mul_invDftMatrix`, `fullSpectrum_sub_eq_conj`, `packSignal`, `unpackSignal`, `packLinearEquiv`, `fullSpectrum_eq_untangleBin`, `packedSpectrum_eq_retangleBin`, `CQTFilterbank`, `bandRouter`, `dualRouter`, `packedSynthesis` |
| Sec. 3.1, Sec. 4, Table 1, Sec. 5 | `Papers/arxiv_2609_29119/RadixLayouts.lean` | `IsRadixFactorisation`, `IsRadixFactorable`, `radixDepth`, `radixDepth_32_two_pow`, `radixDepth_32_32768`, `factorisationDepthBound`, `factorisationWidthBound`, `principalOctaveSpecs`, `principalTotalCoeffCount_eq`, `card_dependencyCone_le_pow`, `seven_layers_necessary_of_radix32` |
| Sec. 3.1 (block-linear circuit model) | `Papers/arxiv_2609_29119/LayeredCircuits.lean` | `MonomialWiring`, `BlockLayer`, `LayeredCircuit`, `complexToRealMatrix`, `conjLinearToRealMatrix`, `packSignal_conjLinearToRealMatrix_mulVec` |
| Sec. 3.1, Sec. 4 (complex layered circuits & fan-in bound) | `Papers/arxiv_2609_29119/ComplexCircuits.lean` | `MonomialWiring.evalComplex`, `ComplexBlockLayer`, `ComplexLayeredCircuit`, `ComplexLayeredCircuit.rowSupport_card_le_pow`, `ComplexLayeredCircuit.toRealCircuit` |
| Sec. 3.1, Sec. 4 (Cooley–Tukey circuits) | `Papers/arxiv_2609_29119/FourierCircuits.lean` | `dftMatrix_mulVec_cooleyTukey`, `invDftMatrix_mulVec_cooleyTukey`, `complexDftCircuit`, `complexInvDftCircuit`, `dftCircuit`, `invDftCircuit` |
| Sec. 4 (7-layer necessity for complex circuits) | `Papers/arxiv_2609_29119/SevenLayerNecessity.lean` | `dftMatrix_complexCircuit_depth_bound`, `invDftMatrix_restricted_complexCircuit_depth_bound`, `seven_layers_necessary_for_dft_and_bandIfft`, `seven_layers_necessary_of_maxWidth`, `principalDepth_eq_seven_and_necessary_circuit`, `principalDepth_eq_seven_and_necessary_circuit_witness` |
| Sec. 2, Sec. 3, Sec. 3.1, Sec. 4 (painless CQT, fan-out & Tukey slicing) | `Papers/arxiv_2609_29119/PainlessCQT.lean` | `IsPainlessFullSpectrum`, `IsPainlessHalfSpectrum`, `sum_dualWindow_mul_window_eq_one`, `fullSpectrumSynthesis_cqtAnalysis`, `routerWeightBeta_eq_sub`, `cqtAnalysis_eq_packed_factorisation`, `packedSynthesis_cqtAnalysis`, `packedPair`, `pairFanOut`, `maxFanOut`, `exampleMultiBandFilterbank`, `tukeyTransitionWindow`, `slicedOverlapAdd_tukeyTransitionWindow` |
| Sec. 3, Sec. 3.2, Eqs. (13)–(14), Sec. 5 | `Papers/arxiv_2609_29119/Adjoints.lean` | `complexRealInner`, `packSignal_realAdjoint`, `complexRealInner_conjLinearOp`, `bandRouter_not_complexLinear_example`, `bandAnalysis_realAdjoint`, `bandPackedSynthesis_realAdjoint`, `bandRouterAdjoint_eq_retangleBin`, `dualRouterAdjoint_eq_untangleBin`, `cqtAnalysis_realAdjoint`, `packedSynthesis_realAdjoint`, `reconstructionSNR_eq_logb`, `roundTripSquaredLoss_expansion`, `hasFDerivAt_roundTripSquaredLoss` |
| Sec. 3.2, Sec. 5.2 (Hilbert-space `EuclideanSpace` & `PiLp 2` adjoints) | `Papers/arxiv_2609_29119/EuclideanAdjoints.lean` | `realInner_euclidean_eq_realVecInner`, `realInner_bandFamily_eq_bandFamilyRealInner`, `adjoint_packEuclideanCLM`, `adjoint_bandAnalysisEuclideanCLM`, `adjoint_packedSynthesisEuclideanCLM`, `roundTripBackpropGradEuclidean`, `hasFDerivAt_roundTripSquaredLossEuclidean` |
| Sec. 3.1 (unordered pair partition & forward router layer) | `Papers/arxiv_2609_29119/RouterBlocks.lean` | `pairComplexCount`, `packedPairEquiv`, `packBandFamily`, `unpackBandFamily`, `pairSlotList`, `routerBlockLayer`, `routerBlockLayer_maxWidth_le`, `routerBlockLayer_eval` |
| Sec. 3.1, Theorem 1, Eqs. (11)–(12) | `Papers/arxiv_2609_29119/RaggedFactorisation.lean` | `dualRouterBlockLayer`, `dualRouterBlockLayer_eval`, `cqtAnalysisCircuit`, `packedSynthesisCircuit`, `cqtAnalysisCircuit_eval`, `packedSynthesisCircuit_eval`, `ragged_fourier_factorisation`, `ragged_fourier_factorisation_exampleMultiBandFilterbank` |

## Formalization Notes

None.
