# Sampling Two-Dimensional Isometric Tensor Network States (`arXiv:2602.02245`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alec Dektor, Eugene Dumitrescu, and Chao Yang,
*"Sampling two-dimensional isometric tensor network states"* (`arXiv:2602.02245v1`,
DOI `10.1016/j.jocs.2026.102939`). All definitions, algorithmic correctness theorems, truncation
error bounds, complexity bounds, Section 4 analytical benchmarks (GHZ state, W-state, and
hyperspherical W-state preparation circuit), and formalization-note counterexamples are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Sampling two-dimensional isometric tensor network states*
- **Author(s)**: Alec Dektor, Eugene Dumitrescu, Chao Yang
- **Copyright**: Copyright © 2026 Alec Dektor, Eugene Dumitrescu, Chao Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02245 (`arXiv:2602.02245v1`); DOI: https://doi.org/10.1016/j.jocs.2026.102939
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2602_02245` and are publicly re-exported by
`Papers/arxiv_2602_02245.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2602_02245.lean` | Public package umbrella re-exporting all nine submodules. |
| `Papers/arxiv_2602_02245/LinearAlgebra.lean` | Rank-revealing `ThinQR` / `ThinLQ`, §3.2 Born-probability & Frobenius-norm perturbation bounds, deterministic `topKList` / `topKFun`. |
| `Papers/arxiv_2602_02245/MPS.lean` | 1D MPS (`MPSChain`, `MPS`), right-canonicalization, local unitary basis change (`IsDensityMatrix`), Algorithms 1–2, and two formalization-note counterexamples. |
| `Papers/arxiv_2602_02245/IsoTNSDefs.lean` | 2D PEPS & isoTNS (`DimVec`, `RowMPO`, `PEPSGrid`, `PEPS`, `IsIsoTNS`), isometry contractions, `RowMPS`, `DownMPS`, and exact right-to-left thin-LQ canonicalization. |
| `Papers/arxiv_2602_02245/IsoTNSSampling.lean` | Algorithm 3 (`sampleRowPMF`, `sampledDownMPS`), Algorithm 4 (`isoSamplePMF`, `isoSamplePMF_eq_measure`), and §3.2 truncation-error bounds. |
| `Papers/arxiv_2602_02245/IsoTNSRowTopK.lean` | Top-$K$ boundary MPS (`DownMPSTopK`), exact top-$K$ canonicalization, Algorithm 5 (`RowTopKState.sweep`), and the Algorithm 5 probability-scaling counterexample. |
| `Papers/arxiv_2602_02245/IsoTNSTopK.lean` | Algorithm 6 (`PEPSGrid.isoTopKRun`), pairwise distinctness, exact Born probabilities, and complete support recovery. |
| `Papers/arxiv_2602_02245/Complexity.lean` | Polynomial operation-count bounds for 1D MPS and Algorithms 1–6, Algorithm 5 row-cost counterexample & repair, and `klDivReal` bridged to `InformationTheory.klDiv` and `Cslib.Probability.PMF`. |
| `Papers/arxiv_2602_02245/BenchmarksGHZ.lean` | Shared vertical-tree infrastructure, exact bond-dimension-2 GHZ 2D isoTNS (`ghzIsoTNS`), zero-KL theorems, and `2 × 2` entangled witness. |
| `Papers/arxiv_2602_02245/BenchmarksW.lean` | Exact bond-dimension-2 W-state 2D isoTNS (`wIsoTNS`), zero-KL theorems, hyperspherical W-state preparation circuit (`wCircuitState_eq_wState1D`), and `3 × 3` entangled witness. |

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` of `arXiv:2602.02245v1`.

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2602_02245.*`) |
| :--- | :--- |
| §2.1, Eqs. (2)–(4) (lines 100–130) | `MPSChain`, `MPS`, `IsRightIsometry`, `MPSChain.IsRightCanonical`, `MPSChain.canonicalize`, `MPSChain.norm_sq_eq_center` |
| §2.1, Eqs. (5)–(11) & Algorithm 1 (lines 145–233) | `MPSChain.firstMarginal_eq`, `MPSChain.condStep`, `MPSChain.samplePMF`, `MPSChain.samplePMF_eq_measure` |
| §2.1, Local basis change (lines 200–212) | `MPSChain.reducedDensityMatrix`, `MPSChain.isDensityMatrix_reducedDensityMatrix`, `MPSChain.rotateSiteZero`, `MPSChain.reducedDensityMatrix_rotateSiteZero`, `MPSChain.isDensityMatrix_rotateSiteZero`, `MPSChain.exists_unitary_diagonalizing_reducedDensityMatrix` |
| §2.1, Eqs. (12)–(16) & Algorithm 2 (lines 236–320) | `MPSChain.topKRun`, `MPSChain.topKRun_exact`, `MPSChain.topKRun_recovers_support` |
| §3, Eqs. (17)–(19) (lines 325–352) | `DimVec`, `IsUpLeftIsometry`, `RowMPO`, `PEPSGrid`, `PEPS`, `PEPSGrid.IsIsoTNS`, `PEPSGrid.sum_evalVec_mul_star` |
| §3.1, Eqs. (22)–(32) & Algorithm 3 (lines 374–481) | `RowMPS`, `DownMPS`, `RowMPS.qrShiftStep`, `RowMPS.sampleRowPMF`, `RowMPS.sampledDownMPS`, `RowMPS.sampleRowPMF_apply`, `RowMPS.sampledDownMPS_evalVec`, `RowMPS.contractAndCanonicalize` |
| §3.1, Algorithm 4 (lines 484–503) | `PEPSGrid.stackSamplePMF`, `PEPSGrid.isoSamplePMF`, `PEPSGrid.isoSamplePMF_eq_measure` |
| §3.1.1, Computational cost of Algs. 1, 3, 4 (lines 129, 198, 505–512) | `mpsCanonicalizeCost`, `mpsSampleCost_le`, `isoRowSampleCost_le`, `isoSampleCost_le` |
| §3.1.2, Eqs. (33)–(39) & Algorithm 5 (lines 513–613) | `DownMPSTopK`, `DownMPSTopK.contractAndCanonicalizeChain`, `RowTopKState`, `RowTopKState.mkTopKQRStep`, `RowTopKState.sweep`, `RowTopKState.sweep_exact`, `RowTopKState.sweep_recovers_support` |
| §3.1.2, Algorithm 6 (lines 616–635) | `PEPSGrid.contractTopKToRowState`, `PEPSGrid.stackTopKRun`, `PEPSGrid.isoTopKRun`, `PEPSGrid.isoTopKRun_injective`, `PEPSGrid.isoTopKRun_probs_eq`, `PEPSGrid.isoTopKRun_recovers_support` |
| §3.1.3, Computational cost of Algs. 5 & 6 (lines 581–588) | `isoRowTopKCost_repaired_le`, `isoTopKCost_le`, `alg5_row_cost_missing_qr_term_counterexample` |
| §3.2, Truncation error propagation (lines 638–647) | `bornProb_l1_sub_le`, `bornProb_l1_sub_le_of_eps`, `measure_dist_le_norm_sub`, `PEPSGrid.stackState_sub_norm_sq`, `PEPSGrid.truncation_bornProb_l1_le`, `PEPSGrid.truncation_samplePMF_dist_le`, `PEPSGrid.firstRow_marginal_exact_of_approx` |
| §4.1–4.3, Eq. (42) & GHZ benchmark Eq. (40) (lines 655–662, 719–721, 743) | `klDivReal`, `klDivReal_eq_toReal_klDiv`, `klDivReal_nonneg`, `klDivReal_eq_zero_iff`, `dist_le_sqrt_klDivReal_div_two`, `ghzState`, `ghzIsoTNS`, `ghzIsoTNS_isIsoTNS`, `ghzIsoTNS_maxBond_le_two`, `ghzIsoTNS_eval`, `ghzIsoTNS_sample_klDiv_eq_zero`, `ghzIsoTNS_topK_klDiv_eq_zero`, `nondegenerate_2x2_ghz_witness` |
| §4.1–4.3, W-state benchmark Eq. (41) & circuit (lines 666–674, 721, 744) | `wState`, `wIsoTNS`, `wIsoTNS_isIsoTNS`, `wIsoTNS_maxBond_le_two`, `wIsoTNS_eval`, `wIsoTNS_sample_klDiv_eq_zero`, `wIsoTNS_topK_klDiv_eq_zero`, `ctrlRY_unitary`, `revCNOT_unitary`, `ampShiftGate_unitary`, `wCircuitState_eq_wState1D`, `nondegenerate_3x3_w_witness` |

## Upstream Library Declarations Reused

- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.{measure, measure_apply, IsDensityMatrix, densityConj, densityConj_apply}` (`CslibFrontier.Foundations.Quantum.{Measurement, DensityMatrix, DensityMatrix.Isometry}`) and `Cslib.Probability.PMF.{dist_eq, toReal_klDiv_toMeasure, sum_mul_log_div_nonneg, sum_mul_log_div_eq_zero_iff, two_mul_dist_sq_le_sum_mul_log_div}` (`Cslib.Probability.StatisticalDistance`, `CslibFrontier.Probability.Divergence`).
- **`TauCeti`**: `Matrix.re_trace_mul_conjTranspose_self` (`TauCeti.Analysis.Matrix.Frobenius`).
- **`Mathlib`**: `InformationTheory.klDiv`, `EuclideanSpace`, `PMF`, `Matrix.unitaryGroup`, and finite-dimensional spectral / Hilbert-space infrastructure.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2602.02245v1`), we recorded
three quantitative discrepancies in the pseudocode and complexity summary — each backed below by an
explicit compiling counterexample theorem under standard Lean axioms and repaired in our formalized
algorithms and bounds — together with minor notation clarifications:

1. **Returned sample probability in Algorithms 1 and 3 (`main.tex`, lines 223, 226, 468, 473)**:
   The `Ensure` clauses label `p_L` (Algorithm 1) and `p_{iL}` (Algorithm 3) as the joint
   probability associated with the drawn configuration, whereas lines 226 and 473 assign the
   single-site conditional probability `p_i ← p(s_i | s_1 … s_{i-1})` without multiplying by the
   accumulated prefix probability `p_{i-1}`. On the normalized 2-qubit product state `|+⟩ ⊗ |+⟩`,
   the conditional probability at site 2 is `1/2`, whereas the joint Born probability is `1/4`.
   This is verified by
   `Papers.arxiv_2602_02245.MPSChain.alg1_conditional_prob_ne_joint_counterexample`. The exact
   joint distribution is obtained by multiplying the conditional factors along the chain rule
   (`MPSChain.samplePMF_eq_measure`, `PEPSGrid.isoSamplePMF_eq_measure`).

2. **Prefix-probability scaling in top-$K$ Algorithms 2 and 5 (`main.tex`, lines 282, 313, 549, 605)**:
   In both top-$K$ algorithms, projecting out the selected top-$K$ indices (lines 245, 308, 518,
   607) deliberately omits the `1 / √p` rescaling used in independent sampling. Consequently, the
   contracted norm `p(k, σ) = Tr[B^{k, σ} (B^{k, σ})ᴴ]` at step `i` is already the unconditioned
   joint marginal probability `p(s_{i-1}(k), σ)` rather than a conditional probability; multiplying
   it again by `p_{i-1}(k)` as written in lines 282, 313, 549, and 605 squares the prefix factor.
   On the normalized 2-qubit GHZ state `(|00⟩ + |11⟩) / √2` with `K = 2`, the trace yields the exact
   joint probability `1/2`, while the multiplied formula gives `1/4 ≠ 1/2`. This is verified for
   Algorithm 2 by `Papers.arxiv_2602_02245.MPSChain.alg2_double_mul_prob_counterexample` and for
   Algorithm 5 by `Papers.arxiv_2602_02245.alg5_double_mul_prob_counterexample`. Using the direct
   trace score yields exact Born probabilities and full support recovery (`MPSChain.topKRun_exact`,
   `RowTopKState.sweep_exact`, `PEPSGrid.isoTopKRun_probs_eq`,
   `PEPSGrid.isoTopKRun_recovers_support`).

3. **Step-6 QR term in the Algorithm 5 row-cost summary (`main.tex`, line 585)**:
   In the per-row cost analysis of Algorithm 5, line 585 explicitly accounts for the step-6 QR
   decomposition on a matrix of size at most `χ² × (χ K)` at cost `O(χ⁴ K²)` (under `K ≤ χ`), but
   omits this `χ⁴ K²` term when summing the row cost as `O(L (d² K² χ³ + d K χ⁴))`. For fixed
   qubit dimension `d = 2` and `K = χ`, `χ⁴ K² = χ⁶` grows strictly faster than
   `d² K² χ³ + d K χ⁴ = 6 χ⁵`, so no constant bounds the QR cost by the stated row summary; this is
   verified by `Papers.arxiv_2602_02245.alg5_row_cost_missing_qr_term_counterexample`. Including
   the QR term gives the repaired row bound `O(L (d² K² χ³ + χ⁴ K² + d K χ⁴))`
   (`Papers.arxiv_2602_02245.isoRowTopKCost_repaired_le`), while the overall 2D Algorithm 6
   scaling `O(L² K² d² χ⁶)` (`Papers.arxiv_2602_02245.isoTopKCost_le`) remains unchanged because
   the `O(L K² d² χ⁶)` MPO-MPS zip-up contraction still dominates.

4. **Minor notation and indexing clarifications**:
   - Line 202 omits conjugation completely in `ρ(σ_1, σ_1') = B_1^{σ_1} B_1^{σ_1'}`, whereas
     line 206 (as well as lines 225 and 472) writes element-wise conjugation `*` where the
     Hermitian adjoint `ᴴ` is required for matrix-product reduced density matrices and traces.
   - Algorithm 2 line 309 writes `Q_{i+1}` outside the loop where `Q_2` is intended.
   - Line 369 refers to "column-major ordering" while Eq. (21) (line 367) sweeps across
     rows in row-major order `σ_{11}, σ_{12}, …`.
   - Algorithm 3 line 474 and Algorithm 5 line 606 write `if i < L` inside the `j = 1 … L` inner
     loop where `j < L` is intended.
   - Section 4.1 (line 673) writes `C_2 R_{X_1}` for the reversed CNOT `C_2 X_1` (correctly named
     `C_2 X_1` earlier in the same sentence) and states the serial angle range as `0 ≤ i ≤ L² - 1`,
     whereas `L² - 1` adjacent two-qubit gates on `L²` qubits use `0 ≤ i ≤ L² - 2`
     (`wCircuitState_eq_wState1D`).
