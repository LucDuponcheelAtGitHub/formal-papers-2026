# Minimal Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexey Peregudin and Ngoc Tuan Dinh, *Minimal Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration* (`arXiv:2610.02187v1`, 2026).

## Source & Attribution

- **Title**: *Minimal Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration*
- **Author(s)**: Alexey Peregudin, Ngoc Tuan Dinh
- **Copyright**: Copyright © 2026 Alexey Peregudin, Ngoc Tuan Dinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02187 (`arXiv:2610.02187v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Library Addition

- `PaperLib.Analysis.Matrix.LeastSingularValue` (`PaperLib/Analysis/Matrix/LeastSingularValue.lean`): least row singular value `Matrix.leastSingularValue` (over `ℝ`) and `Matrix.leastSingularValueC` (over `ℂ`), variational characterizations, rank and positive-definiteness equivalences, Weyl-type Lipschitz stability, Moore–Penrose pseudoinverse operator-norm and perturbation bounds, and block-column monotonicity.

## Paper Results Coverage

All paper-specific declarations reside in `namespace Papers.arxiv_2610_02187` and are re-exported by `Papers/arxiv_2610_02187.lean`.

| Paper Item | Source Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Model, compatibility sets, certificates `(1)–(4)` | `main.tex:18–20` | `stateTrajMat`, `compatibilitySet`, `algCompatibilitySet`, `IsCertificate`, `IsCertifiable` | `Model.lean` |
| Tolerance `ε_T^κ`, causal oracle `Γ(A, B)`, controllability blocks `(5)–(8)` | `main.tex:21–24` | `IsCausalPolicy`, `IsPhysicalRun`, `IsCertifiedLevel`, `tolerance`, `oracleTolerance`, `controllabilityBlock` | `Tolerance.lean` |
| Theorem 1 (Information required for positive robustness, `(9)`) | `main.tex:28`, `app:information` | `exact_record_certifiable_iff_rank_eq`, `exact_local_robustness_of_rank_eq`, `measured_record_certifiable_iff_rank_eq`, `measured_not_stabilizable_of_rank_lt`, `measured_local_robustness_of_rank_eq` | `InformationCriteria.lean` |
| Example (A scalar discontinuity) | `main.tex:31` | `scalarDiscA`, `scalarDiscB`, `scalarDiscU`, `scalarDisc_exact_isCertificate`, `scalarDisc_exact_certifiable`, `scalarDisc_measured_not_stabilizable` | `InformationCriteria.lean` |
| Theorem 2 (Exact universal minimum durations, `(10)–(11)`) | `main.tex:33`, `app:experiments` | `exactPulseInput`, `measPulseInput`, `isUniversalPredetermined_exactPulseInput`, `isUniversalPredetermined_measPulseInput`, `exists_diagonal_realization_of_poly`, `exists_diagonal_zero_tolerance_exact_of_lt`, `exists_diagonal_zero_tolerance_measured_of_lt`, `causal_zero_tolerance_single_input_of_le`, `theorem_minimal` | `MinimumDuration.lean` |
| Lemma 1 (Record certificates and obstructions, `(13)–(15)`) | `main.tex:39`, `app:records` | `recordMargin`, `exactRecordCertificate_isCertificate`, `isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit`, `recordMarginSq_eq_sInf_dualMarginObj`, `abs_recordMargin_sub_le`, `recordMargin_le_pencil`, `lemma_margin` | `RecordMargin.lean`, `RecordDuality.lean` |
| Lemma 2 (Conditional measured-state enclosure, `(16)–(18)`) & data-normalized certificate procedure | `main.tex:41–43`, `app:measured` | `lsFitA`, `lsFitB`, `lsFitY`, `sigmaPerp`, `enclosureRadius`, `lemma_measured`, `dataNormalizedExactCert`, `dataNormalizedMeasuredCert`, `dataNormalizedExactCert_isCertificate`, `dataNormalizedMeasuredCert_isCertificate` | `MeasuredEnclosure.lean` |
| Theorem 3(i) (Uniform short-experiment guarantee, `(20)`) | `main.tex:45–46`, `app:short-floor` | `short_experiment_floor` | `SpectralFloorCompact.lean`, `SpectralFloor.lean` |
| Corollary 1 (Stable-disk comparison, `(22)` & sharper `(24)`) | `main.tex:51`, `app:stable` | `oracleTolerance_le_stable_sharper`, `stable_sharper_le_ceiling`, `oracleTolerance_le_stable_ceiling`, `corollary_stable` | `TransferAndParseval.lean`, `StableComparison.lean` |
| Theorem 3(ii) & full Theorem 3 (Boundary margin `(19)`, oracle ceiling `(21)`, shortest sequences vs. causal oracle) | `main.tex:44–46`, `app:boundary` | `boundaryMargin`, `modal_bound_of_isCertifiedLevel`, `complex_actuator_certificate_of_real`, `oracle_boundary_ceiling`, `theorem_competitive` | `ComplexPerturbations.lean`, `SpectralGroupBounds.lean`, `SpectralBoundaryCRT.lean`, `SpectralBoundaryBezout.lean`, `SpectralBoundary.lean` |
| Theorem 4 (Necessary and sufficient duration order, `(24)–(25)`) | `main.tex:53–54`, `app:duration` | `controllabilityDepth`, `slowStateMatrix`, `slow_causal_obstruction`, `slow_hold_attainment`, `slowHoldDataCert`, `slowHoldDataCert_isCertificate`, `slowHoldDataCert_succeeds_small`, `theorem_duration` | `SlowObstruction.lean`, `SlowHoldGramian.lean`, `SlowAttainmentEuler.lean`, `SlowAttainment.lean`, `SlowDuration.lean` |
| Sharpness of the stable-gap exponent `d - 1` | `main.tex:58` | `sharpDiagG`, `sharpDiagB`, `stable_gap_exponent_sharp`, `stable_gap_exponent_sharp_nat` | `Examples.lean` |
| Section 6.1 (Weak link, slow actuation, fully actuated slow plant) | `main.tex:59–61` | `weakLink_competitive`, `slowAct_noncompetitive_and_duration`, `slowAct_fullyAct_competitive` | `ExamplesSpectral.lean`, `Examples.lean` |
| Section 6.2 (Nonnormal oscillator) | `main.tex:62` | `oscA_competitive`, `l2OpNorm_oscA`, `boundaryMargin_oscA`, `leastSingularValue_controllabilityMatrix_oscA`, `oracleTolerance_oscA_le` | `ExamplesSpectral.lean` |
| Non-degenerate joint-hypothesis witnesses for all headline results | `main.tex:28–54` | `witness_theorem_information`, `witness_theorem_minimal`, `witness_lemma_margin`, `witness_lemma_measured`, `witness_theorem_competitive`, `witness_corollary_stable`, `witness_theorem_duration` | `Examples.lean` |

## Formalization Notes

None.
