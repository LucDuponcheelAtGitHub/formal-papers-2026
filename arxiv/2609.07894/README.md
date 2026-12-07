# Quantum Hilbert Transform Steganography (`arXiv:2609.07894v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nitin Jha and Abhishek Parakh, *A Novel Steganography Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`), based on the compiled source `main.tex` (excluding the redundant `QHT_ARXIV/` tree marked `"ignore"` in `00README.json`).

All declarations live in `namespace Papers.arxiv_2609_07894` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. Every analytical definition, proposition, operator identity, Helstrom optimality theorem, error-correction recovery/threshold result, Hoeffding concentration bound, fidelity-loss expansion, trace-distance covertness scaling, and depolarizing-channel contraction claim in Sections 1–4 and Appendices A–B is formalized; Figures 2–5 in Section 4.2 are empirical simulation plots validating the proved analytical scaling laws, and Figure 1 (`results/microgrid_stego.png`) is a schematic illustrating the microgrid covert-channel application in Section 3.4.

## Formalization Notes

Source: Nitin Jha and Abhishek Parakh, *A Novel Steganography Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`, compiled source `main.tex`).

None.

## Source & Attribution

- **Title**: *A Novel Steganography Scheme Using Quantum Hilbert Transform*
- **Author(s)**: Nitin Jha, Abhishek Parakh
- **Copyright**: Copyright © 2026 Nitin Jha, Abhishek Parakh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07894 (`arXiv:2609.07894v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Contents

- **`Papers/arxiv_2609_07894.lean`**: Public entry point importing all four submodules.
- **`Papers/arxiv_2609_07894/QHT.lean`** (§1.1, §1.2, §2, §2.1, Appendix A):
  - Classical DFT/IDFT inversion (`classicalIDFT_classicalDFT`, `classicalDFT_classicalIDFT`), discrete Hilbert transform (`discreteHilbertTransform`), analytic signal (`analyticSignal`), and non-unitarity of the analytic-signal operator for even `N ≥ 4` (`not_analyticSignalMatrix_mem_unitaryGroup`).
  - Finite-dimensional QFT matrix `qftMatrix` (bridged to `QuantumQuery.qftUnitary`), QHT diagonal phase operator `qhtDiagMatrix`, QHT operator `U_H = F_N† D_H F_N` (`qhtMatrix`, `qhtUnitary`), and Appendix A unitarity (`qhtMatrix_conjTranspose_mul_self`, `qhtMatrix_mem_unitaryGroup`).
  - Skew-Hermitian generator `G_H` (`qhtGenerator`), Hermitian observable `K_H = i G_H` (`qhtObservable`, `trace_qhtObservable_eq_zero`, `trace_qhtObservable_sq_eq`), exponential representations `D_H = exp((π/2) A_H)` and `U_H = exp((π/2) G_H)` (`qhtDiagMatrix_eq_exp`, `qhtMatrix_eq_exp`), `U_H²` Fourier-subspace decomposition (`qhtMatrix_sq_eq`, `qhtMatrix_sq_ne_neg_one`, `qhtMatrix_pow_four`), and fractional embedding unitary `V_α(ε) = exp(α ε G_H) = exp(-i α ε K_H)` (`stegoEmbedding`, `stegoState`, `qftMatrix_mul_stegoEmbedding`, `stegoEmbedding_fourier_coeff`).
- **`Papers/arxiv_2609_07894/HelstromDecoding.lean`** (§3.3, Appendix B):
  - Pure-state density evolution and trace-distance bridge via canonical `Matrix.pureStateDensity` (`pureStateDensity_stegoState`, `traceDist_pureStateDensity`) and `IsDensityMatrix.traceDist_eq_posPartTrace`.
  - Helstrom operator `helstromOperator`, spectral projector `helstromProjector`, binary POVM `helstromPOVM` (`isEffect_helstromProjector`, `isPOVM_helstromPOVM`), optimality lower bound (`helstrom_lower_bound`), and attainment (`binaryDiscriminationError_helstromProjector`).
  - Pure-state Helstrom error formula (`helstrom_pureState_minError`), QHT overlap identity `⟨ψ₊|ψ₋⟩ = ⟨c|exp(-2ε G_H)|c⟩` (`inner_stegoCandidate_eq`), steganographic decoding error (`helstrom_stego_minError_eq`), and explicit 2-qubit (`Fin 4`) non-vacuity witness (`exists_helstrom_stego_fin_four`).
- **`Papers/arxiv_2609_07894/SteganographyProtocol.lean`** (§3, §4.2):
  - Binary ECC abstraction `BinaryECC` and `[7, 4, 3]_2` Hamming(7, 4) instance `hamming74ECC` constructed from `TauCeti.binaryHammingCode 3`, with 1-error recovery vs 2-error miscorrection (`hamming74ECC_decode_ne_of_hammingDist_eq_two`).
  - XOR whitening (`xorWhiten`, including keyless `xorWhiten_false`), sign encoding via `QuantumInformation.bitSpin`, block-spread states `stegoProtocolBlockStates` / `encodeProtocolStates` (with `L = 1` basic single-carrier specialization), block sign sum `blockSignSum`, majority voting `majorityDecision`, and deterministic end-to-end message recovery (`decodeProtocolMessage_eq_of_block_error_count_le`).
  - Hoeffding block-majority concentration bounds (`hoeffding_blockMajority_pos`, `hoeffding_blockMajority_neg`, `hoeffding_blockMajority_error`) and the small-`ε` scaling `exp(-2 L c² ε²)` (`hoeffding_blockMajority_small_eps`), plus `N = 16`, `L = 3`, Hamming(7, 4) end-to-end recovery and threshold witnesses.
- **`Papers/arxiv_2609_07894/CovertnessAndDisturbance.lean`** (§4.1, §4.2):
  - Spectral band weights `fourierBandWeightPos`, `fourierBandWeightNeg`, expectation and variance of `K_H` (`expectationValue_qhtObservable`, `variance_qhtObservable`), exact fidelity loss expansion (`one_sub_pureStateFidelity_stegoState`), global `O(ε⁴)` remainder bound (`abs_one_sub_pureStateFidelity_sub_variance_le`), and asymptotics (`isBigO_one_sub_pureStateFidelity_sub_variance`).
  - Side-informed linear trace-distance bound and small-`ε` rate (`traceDist_stego_cover_le`, `tendsto_traceDist_stego_cover_div_abs`, `tendsto_traceDist_stego_cover_div_abs_pos`), 4-qubit (`N = 16`) positive-variance cover witness (`fourQubitBalancedCover`, `exists_coverState_variance_pos_sixteen`), XOR-whitened stego ensemble `whitenedStegoDensity`, quadratic trace-distance bound (`traceDist_whitenedStegoDensity_le`, `isBigO_traceDist_whitenedStegoDensity`).
  - Global depolarizing quantum channel `depolarizingChannel` (`isQuantumChannel_depolarizingChannel` via Kraus operators) and contraction bounds for `TD_true` and `TD_avg` (`traceDist_depolarizingChannel`, `traceDist_depolarizing_true_eq`, `traceDist_depolarizing_true_le`, `traceDist_depolarizing_whitened_le`).
