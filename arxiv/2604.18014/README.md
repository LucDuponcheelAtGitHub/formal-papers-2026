# Exponential Quantum Space Advantage for Shannon Entropy Estimation in Data Streams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde Guo, and Song Lin**, *"Exponential quantum space advantage for Shannon entropy estimation in data streams"* (`arXiv:2604.18014`).

All compiled definitions, algorithms, lemmas, and theorems—including the underlying Brassard–Høyer–Mosca–Tapp (2002) Quantum Amplitude Estimation theorem and the Chakrabarti–Regev (2012) / Sherstov (2012) $\Omega(m)$ Gap Hamming Distance communication lower bound—are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *Exponential quantum space advantage for Shannon entropy estimation in data streams*
- **Author(s)**: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde Guo, Song Lin
- **Copyright**: Copyright © 2026 Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde Guo, Song Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18014 (`arXiv:2604.18014`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results (1:1 Source Mapping)

All declarations live under `namespace Papers.arxiv_2604_18014` and are exported via `Papers/arxiv_2604_18014.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Empirical distribution, Shannon entropy $H(p)$, $(\varepsilon,\delta)$-approx (`main.tex:139-156`) | `empiricalPMF`, `streamEntropy`, `IsApproxValue`, `IsApproxPMF` | `Defs.lean` |
| Quantum streaming model (`main.tex:158-170`) | `QuantumStreamUnitary`, `QuantumStreamAlg` | `Defs.lean` |
| Suffix-count estimator $X_q$ and $\mathbb{E}[X_q] = H(p)$ (`main.tex:231-238, 408-415`) | `lambdaM`, `suffixEstimator`, `suffixCount`, `streamSuffixEstimator`, `expect_suffixEstimator_eq_streamEntropy`, `streamSuffixEstimator_mem_Icc` | `Defs.lean`, `EntropyEstimator.lean` |
| **Definition 1** — Quantum Oracle $O$ (`main.tex:242-248`) | `QuantumQueryOracle` | `Defs.lean` |
| **Lemma 1** — Quantum query algorithm (`main.tex:253-266`, Supp. Note 1 `main.tex:403-475`) | `expectationPrepState`, `expectationEstimatorPMF`, `lemma_expectation` | `ExpectationQuery.lean` |
| **Algorithm 1** & **Lemma 2** — 2-pass streaming Oracle $O$ (`main.tex:270-272, 486-544`) | `oracleStreamUnitary`, `oracleStreamAdjointUnitary`, `oracleOfStream`, `lemma_oracle_construction` | `QuantumOracle.lean` |
| QIPC and left-to-right 1-pass inverse `QIPC†` (Supp. Note 3 `main.tex:640-760`) | `qipcForwardPerm`, `qipcForwardPerm_lt_iff`, `qipcInvPrefixPerm`, `qipcInvPrefixPerm_full` | `QuantumOracle.lean` |
| **Algorithm 2** — Two-stage quantum streaming algorithm (`main.tex:551-578`) | `stage1MajorityAlg`, `case1SingleShotAlg`, `case2SingleShotAlg`, `twoStageEntropyPMF` | `EntropyEstimator.lean`, `CaseSubroutines.lean`, `QuantumStreaming.lean` |
| **Lemma S1** — Error analysis of Algorithm 2 (`main.tex:777-804`) | `lemma_S1_error_analysis` | `QuantumStreaming.lean` |
| **Lemma S2** — Space complexity of Algorithm 2 (`main.tex:806-821`) | `stage1Bits`, `twoStageEntropyQubits`, `twoStageAggBits`, `lemma_S2_space_complexity` | `QuantumStreaming.lean` |
| **Lemma S3** — Pass complexity of Algorithm 2 (`main.tex:824-845`) | `twoStageEntropyPasses`, `lemma_S3_pass_complexity` | `QuantumStreaming.lean` |
| **Theorem 1** — Quantum streaming upper bound (`main.tex:327-333`) | `theorem_quantum_upper_bound` | `QuantumStreaming.lean` |
| **Definition (GHD)** — Gap Hamming Distance (`main.tex:337-345, 856-869`) | `ghdNear`, `ghdFar`, `ghdRel`, `ghd_publicCoin_depth_lower_bound` | `Defs.lean`, `GapHammingLowerBound.lean` |
| **Theorem 2** — Classical multi-pass lower bound (`main.tex:366-372`, Supp. Note 4 `main.tex:848-946`) | `ghdAliceStream`, `ghdBobStream`, `streamEntropy_ghd_concat`, `ghd_entropy_threshold_sep`, `theorem_classical_lower_bound` | `ClassicalLowerBound.lean` |
| **Table 1** — Exponential quantum–classical space separation (`main.tex:175-208`) | `exponential_quantum_space_advantage` | `ClassicalLowerBound.lean` |
| Non-vacuity witnesses (Case 1, Case 2, GHD stream, classical streaming) | `witness_theorem1_nonvacuous`, `witness_ghd_concat_nonvacuous`, `witness_classical_streaming_nonvacuous` | `ClassicalLowerBound.lean` |

## Upstream Libraries Used

- **`Mathlib`**: `EuclideanSpace`, `Matrix`, `ZMod`, `PMF`, `Real.logb`, `stdGaussian`, `gaussianReal`, `gramSchmidt`, `InnerProductGeometry.angle`, `hammingDist`, `HasSubgaussianMGF`.
- **`Cslib`**: `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, `Cslib.Streaming.misraGries`, `Cslib.BitString`, `Cslib.median`.
- **`CslibFrontier`**: `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.iid`, `Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div`, `Cslib.Communication.Protocol`, `Cslib.Communication.PublicCoin`, `Cslib.Streaming.MultiPass` (`toProtocol`, `Randomized`, `SpaceLE`), `measureReal_stdGaussian_zero_mem_uIoc_eq_angle`, `lintegral_fintype_prod_eq_prod`.

## Module Structure

- `Papers/arxiv_2604_18014.lean` — root export module.
- `Papers/arxiv_2604_18014/Defs.lean` — core stream, entropy, quantum streaming, oracle, and GHD definitions.
- `Papers/arxiv_2604_18014/EntropyEstimator.lean` — suffix-count estimator identities, Case 1/2 bounds, and Stage 1 Boyer–Moore / Misra–Gries majority detection.
- `Papers/arxiv_2604_18014/AmplitudeEstimation.lean` — unconditional BHMT (2002) Quantum Amplitude Estimation and PMF median amplification.
- `Papers/arxiv_2604_18014/ExpectationQuery.lean` — controlled rotations, unit rescaling, and Lemma 1 (`lemma_expectation`).
- `Papers/arxiv_2604_18014/StreamingQAE.lean` — compiled left-to-right streaming QAE circuit (`qaeStreamAlg`).
- `Papers/arxiv_2604_18014/QuantumOracle.lean` — Algorithm 1, Lemma 2, QIPC, and 1-pass left-to-right `QIPC†`.
- `Papers/arxiv_2604_18014/CaseSubroutines.lean` — Case 1 and Case 2 single-shot streaming QAE circuits.
- `Papers/arxiv_2604_18014/QuantumStreaming.lean` — Algorithm 2, Lemmas S1–S3, and Theorem 1.
- `Papers/arxiv_2604_18014/GaussianAntiConc.lean` — chi-squared tails, Gram–Schmidt Gaussian slab bound, and Sherstov's Gaussian rectangle anti-concentration theorem.
- `Papers/arxiv_2604_18014/GaussianGORT.lean` — Gaussian orthogonality (`GORT`) deterministic protocol lower bound and GHD majority amplification.
- `Papers/arxiv_2604_18014/GapHammingLowerBound.lean` — random hyperplane rounding reduction and unconditional $\Omega(m)$ GHD public-coin communication lower bound.
- `Papers/arxiv_2604_18014/ClassicalLowerBound.lean` — GHD-to-entropy reduction, Theorem 2, exponential separation corollary, and non-vacuity witnesses.

## Implementation Notes

- **Space accounting in Lemma S2 and Theorem 1**: `lemma_S2_space_complexity` and `theorem_quantum_upper_bound` report three explicit quantities: Stage 1 streaming classical bits (`stage1Bits m n ≤ log₂ m + log₂ n + 4`), Stage 2 quantum workspace qubits (`twoStageEntropyQubits m n ε ≤ 4 log₂ m + log₂ n + log₂(1/ε) + 12`, independent of $\delta$ since repetitions reuse the quantum register sequentially), and the classical median-aggregation buffer (`twoStageAggBits m ε δ ≤ 20 log₂(1/δ) (log₂ m + log₂(1/ε) + 7)`). For any fixed $\delta \in (0, 1/2]$, all three quantities are $O(\log m + \log n + \log(1/\varepsilon))$.
- **Threshold in Supplemental Note 4**: In `ghd_entropy_threshold_sep`, the decision threshold for distinguishing the `ghdNear` upper bound $(1+\varepsilon)(\log_2 m + \tfrac{1}{2} - \tfrac{1}{\sqrt{m}})$ from the `ghdFar` lower bound $(1-\varepsilon)(\log_2 m + \tfrac{1}{2} + \tfrac{1}{\sqrt{m}})$ is their exact midpoint $\tau = \log_2 m + \tfrac{1}{2} - \tfrac{\varepsilon}{\sqrt{m}}$ (strictly separating both intervals whenever $\varepsilon(\log_2 m + \tfrac{1}{2}) < \tfrac{1}{\sqrt{m}}$), yielding Theorem 2 unconditionally.
- **Zero-entropy boundary case in Algorithm 2**: When all stream elements are identical ($m_x = m$), `twoStageEntropyPMF` outputs `0` deterministically (exact entropy `0`), avoiding division by $m - m_x = 0$ in Case 2.
