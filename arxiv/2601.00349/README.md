# Random Frame Decompositions from Weighted Residual Flows (`arXiv:2601.00349`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Random Frame Decompositions from Weighted Residual Flows* by James Tian
(`arXiv:2601.00349v1`, dated 2026-01-01).

## Formalization Notes

None.

All formalizable statements in the compiled source `wr-frame.tex`
(`arXiv:2601.00349`, dated 2026-01-01) hold under their stated hypotheses and have been formalized
directly in `Papers/arxiv_2601_00349/`.

## Source & Attribution

- **Title**: *Random Frame Decompositions from Weighted Residual Flows*
- **Author**: James Tian
- **Copyright**: Copyright © 2026 James Tian (retained under the source license below; no separate
  copyright line appears in `wr-frame.tex`).
- **Source**: [https://arxiv.org/abs/2601.00349](https://arxiv.org/abs/2601.00349)
  (`arXiv:2601.00349`, dated `2026-01-01`; compiled LaTeX source
  `wr-frame.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation / Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2601_00349.lean`,
  the modules under `Papers/arxiv_2601_00349/`, and `README.md`) is an AI-generated
  adaptation created by translating and formalizing the mathematical definitions, statements, and
  proofs of the original preprint into Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original author (James
  Tian) is implied.

## Scope & Formalization Notes

- Complete formalization of all definitions, theorems, propositions, and corollaries in the
  compiled source `wr-frame.tex` (`arXiv:2601.00349`, dated
  `2026-01-01`), with zero `sorry`.
- General reusable operator-theoretic and probabilistic prerequisites (Loewner-monotone trace
  bounds, monotone SOT continuity of `operatorTrace`, spectral rank-one expansions for compact
  positive operators, and Ionescu–Tulcea tree-indexed Markov path measures) are factored into
  `PaperLib.Analysis.PositiveTrace` and `PaperLib.Probability.TreeMeasure`.
- Sections 6 and 7 hold on arbitrary complex Hilbert spaces without assuming separability, since
  every compact positive operator automatically admits a countable orthonormal family of strictly
  positive eigenvectors.

## Module & Source Mapping

| Source section / label | Module (`Papers.arxiv_2601_00349.*`) | Key Lean declarations (`Papers.arxiv_2601_00349.*`) |
|:--- |:--- |:--- |
| Section 1 | Expository introduction | — |
| Section 2 (`\eqref{eq:b1}`, `\eqref{eq:b-4}`, ), `\eqref{eq:c-2}`,  | `EnergyTree` | `wrStep`, `wrSeq`, `wrSeqLimit`, `hasSum_wrSeqDiss_sot`, `wrResidual`, `wrDissipated`, `wrBranchResidual`, `wrBranchDissipated`, `wrLimit`, `existsUnique_wrLimit`, `hasSum_wrBranchDissipated_sot`, `hasSum_wrScalarDiss`, `thm_b_1_pathwise_energy_decomposition`, `wrInitialSupport`, `HasLeakage`, `hasLeakage_iff_sum_norm_sq`, `HasLeakage.le_natCast` |
| Section 3 (, , `\eqref{eq:c-1}`, `\eqref{eq:c-3}`) | `PathMeasures` | `wrEnergyCoeff`, `wrEnergyTotal`, `IsEnergyAlive`, `wrEnergyProb`, `wrEnergyMeasure`, `wrEnergyMeasure_wordCylinder`, `eq_wrEnergyMeasure_of_borel_forall_wordCylinder`, `wrEnergyMeasure_deadEvent_eq_sum`, `thm_c_4_wr_path_measure`, `wrEnergyTotal_eq_zero_iff_mem_iInf_ker`, `wrResidual_posSqrt_range_le`, `IsSplittingOnSupport`, `wrResidualProb`, `wrResidualMeasure`, `wrEnergyProb_zero_eq_wrResidualMeasure_div`, `wrEnergyProb_one_eq_wrResidualMeasure_div` |
| Section 4 (, `\eqref{eq:d-1}`, , , Corollary) | `EnergyBalance` | `prop_d_1_measurability`, `wrEnergyProcess`, `supermartingale_wrEnergyProcess`, `tendsto_wrEnergyProcess_ae_and_L1`, `thm_d_2_energy_supermartingale`, `wrExtinctionEvent`, `prop_d_4_energy_balance`, `cor_d_4_extinction_tfae`, `cor_d_4_tail_identity`, `integral_wrLimit_eq_sInf` |
| Section 5 (, Splitting Corollary) | `UniformExtinction` | `sum_wrEnergyProb_mul_re_inner_le`, `condExp_wrEnergyProcess_succ_le_mul`, `thm_5_3_uniform_extinction_explicit`, `thm_5_3_uniform_extinction`, `cor_5_4_splitting_extinction` |
| Section 6.1 (, spectral atoms) | `SpectralAtoms` | `IsTraceClassOp`, `isTraceClassOp_wrResidual`, `isTraceClassOp_wrBranchDissipated`, `wrAtomIndex`, `wrEigenvector`, `wrEigenvalue`, `wrAtom`, `wrBranchAtom`, `hasSum_wrAtom_rankOne`, `tsum_norm_inner_wrAtom_sq`, `hasSum_inner_smul_wrAtom`, `tsum_wrEigenvalue_eq_re_operatorTrace`, `wrBranchAtom_mem_wrInitialSupport` |
| Section 6.2 (, multi-state observation) | `AtomicExpansion` | `hasSum_wrScalarDiss_succ_of_re_inner_wrLimit_eq_zero`, `re_inner_eq_tsum_tsum_norm_inner_wrAtom_sq_of_ext`, `hasSum_norm_inner_wrBranchAtom_sq_of_ext`, `thm_6_2_atomic_expansion`, `thm_6_2_atomic_expansion_of_exists_leakage`, `cor_6_3_family_atomic_expansion` |
| Sections 7.1–7.2 | `TraceExtinction` | `wrTraceWeight`, `wrTraceTotal`, `IsTraceAlive`, `wrTraceProb`, `wrTraceMeasure`, `eq_wrTraceMeasure_of_borel_forall_wordCylinder`, `wrTraceProcess`, `condExp_wrTraceProcess_succ_le`, `supermartingale_wrTraceProcess`, `thm_7_1_trace_extinction_explicit`, `thm_7_1_trace_extinction` |
| Section 7.3 | `TraceParsevalFrame` | `isBesselFamily_wrBranchAtom_of_wrLimit_eq_zero`, `frameCLM_wrBranchAtom_eq_of_wrLimit_eq_zero`, `topologicalClosure_span_range_wrBranchAtom_eq_of_wrLimit_eq_zero`, `wrSubspaceBranchAtom`, `isParsevalFrame_wrSubspaceBranchAtom_of_wrLimit_eq_zero`, `thm_7_3_trace_parseval_frame_of_hasLeakage`, `thm_7_3_trace_parseval_frame`, `thm_7_3_parseval_frame_subspace` |

Concrete non-vacuity and sharpness witnesses accompany the formalization across `EnergyTree`,
`PathMeasures`, `EnergyBalance`, `UniformExtinction`, `AtomicExpansion`, `TraceExtinction`, and
`TraceParsevalFrame` (including finite-dimensional non-commuting projections on `ℂ³`,
infinite-dimensional geometric diagonal operators on `ℓ²(ℕ, ℂ)`, and counterexamples when the
uniform leakage condition fails).

## Discrepancies & Formalization Notes

See `## Formalization Notes` (`None.`).
