# The Min-Rains Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Chengkai Zhu and Xin Wang, *"The Min-Rains Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation"* (`arXiv:2608.12135`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Min-Rains Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation*
- **Author(s)**: Chengkai Zhu, Xin Wang
- **Copyright**: Copyright © 2026 Chengkai Zhu, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12135 (`arXiv:2608.12135v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_12135` and are re-exported by `Papers/arxiv_2608_12135.lean`.

| Module | Contents |
| :--- | :--- |
| `MatrixTools.lean` | Coordinate reindex invariance, Loewner trace monotonicity, orthogonal projections `IsOrthProj`, canonical support projections `supportProj`, partial transpose `partialTranspose`, bipartite Kronecker products `bipartiteKron`, and tensor powers `bipartitePow`. |
| `MatrixNorms.lean` | `ℓ²` operator norm and trace norm tensor multiplicativity, matrix Hölder inequality, and block-diagonal norm identities. |
| `Defs.lean` | Maximally entangled states `maxEntangledState`, swap and symmetric/antisymmetric projections (`swapOp`, `symProj`, `antisymProj`), completely positive trace-preserving maps and PPT operations (`IsCPTP`, `IsPPTOperation`), the exact distillation SDP `W₀`, Wang–Duan (2016) one-shot characterization, the Rains set `rainsSet`, order-zero divergence `divZero`, and min-Rains support programs `minRainsVal`, `minRainsDualVal`, `minRainsRelativeEntropy`. |
| `RainsDuality.lean` | Strong duality `minRainsVal_eq_minRainsDualVal` via Hahn–Banach separation and Helstrom sign observables, order-zero divergence infimum characterization `minRainsRelativeEntropy_eq_sInf_divZero`, and multiplicativity `minRainsVal_bipartiteKron` / `minRainsVal_bipartitePow`. |
| `Regularization.lean` | Appendix A Lemma A.1 (`regularized_rate_exists`) via Fekete's subadditivity lemma, equivalence of operational and continuous regularizations (`tendsto_oneShotDistillable_div_regularizedDistillable`, `regularizedDistillable_eq_iSup_continuousRateSeq`), and the general min-Rains upper bound `regularizedDistillable_le_minRains`. |
| `RangeWitness.lean` | Section 2.1 Lemma 2.1 (`support_rigidity`), Theorem 2.2 (`range_supported_witness_W0`, `range_supported_witness_rate`), and Corollary 2.3 (`two_certificate_chain`, `two_certificate_separation`). |
| `Counterexample.lean` | Section 3 Theorem 3.1 (`qutrit_counterexample`, `qutrit_counterexample_strict`, `qutrit_counterexample_witness`), explicit qutrit–qutrit support `counterexampleProj`, range witness `counterexampleT`, min-Rains dual certificate `counterexampleR`, exact norm/characteristic-polynomial certifications, and the Section 4 weighted triangle-cycle family (`cycleVec`, `cycleProj`, `cycleVec_counterexample_params`). |
| `Antisymmetric.lean` | Appendix B exact single-copy and `n`-copy tensorization on antisymmetric supports `P_-` for all `d ≥ 2`: `traceNorm_partialTranspose_antisymProj`, `antisym_W0_and_minRainsVal_eq`, `antisym_bipartitePow_eq`, `antisym_regularizedDistillable_eq_minRains`, and `antisymState_tight`. |

## Upstream Carriers Reused

- **Cslib / CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.maxEntangled`, `Cslib.Quantum.helstromObservable`, `Matrix.traceNorm`, `Matrix.exists_unitary_polar`, `Matrix.traceNorm_eq_max_re_trace`, `Matrix.fromBlocks_posSemidef_diagonal`.
- **TauCeti**: `Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues`, `Matrix.l2_opNorm_one_le`, `Matrix.norm_trace_le_card_mul_l2_opNorm`, `Matrix.l2OpNormedAlgebraReal`, `Matrix.posSemidef_fin_two_ofReal_iff`.
- **Mathlib**: `Matrix.PosSemidef`, `Submodule.starProjection`, `CFC.sqrt`, `Subadditive.tendsto_lim`, `geometric_hahn_banach_closed_point`, `Matrix.charpoly`.

## Source-to-Lean Mapping

Every compiled mathematical definition, lemma, theorem, corollary, and appendix result in `main.tex` is formalized 1:1:

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2608_12135.*`) |
| :--- | :--- |
| Section 2, Eqs. (2.1)–(2.4), Wang–Duan (2016) characterization | `oneShotDistillableOperational`, `W₀`, `oneShotDistillable`, `regularizedDistillable`, `exists_pptOperation_iff_le_inv_W0`, `oneShotDistillableOperational_eq_logb_floor`, `oneShotDistillable_sub_one_le_and_le` |
| Section 2, Eqs. (2.6)–(2.10), Rains strong duality & multiplicativity | `rainsSet`, `divZero`, `minRainsVal`, `minRainsDualVal`, `minRainsRelativeEntropy`, `minRainsVal_eq_minRainsDualVal`, `minRainsRelativeEntropy_eq_sInf_divZero`, `minRainsVal_bipartiteKron`, `minRainsVal_bipartitePow` |
| Section 2, Eqs. (2.11)–(2.12), General min-Rains upper bound | `oneShotDistillable_pow_div_le_minRains`, `regularizedDistillable_le_minRains` |
| Lemma 2.1 (`lem:support-rigidity`, L471) | `support_rigidity`, `support_rigidity_iff` |
| Theorem 2.2 (`thm:range-supported-witness`, L505) | `range_supported_witness_W0`, `range_supported_witness_rate` |
| Corollary 2.3 (`cor:two-certificate`, L551) | `two_certificate_chain`, `two_certificate_separation` |
| Section 3, Eqs. (3.1)–(3.7), Qutrit support `P` & state `ρ_⋆` | `counterexampleU`, `counterexampleU_orthonormal`, `counterexampleProj`, `counterexampleState`, `counterexampleProj_eq_mkEdgeBlockOp`, `isOrthProj_counterexampleProj`, `isDensityMatrix_counterexampleState`, `supportProj_counterexampleState` |
| Section 3.1, Eqs. (3.10)–(3.26), Range witness `T` | `counterexampleT`, `counterexampleProj_mul_T`, `trace_counterexampleT`, `counterexampleK`, `partialTranspose_counterexampleT_reindex`, `traceNorm_counterexampleK`, `traceNorm_partialTranspose_counterexampleT` |
| Section 3.2, Eqs. (3.28)–(3.41), Dual certificate `R` | `counterexampleR`, `isHermitian_counterexampleR`, `not_counterexampleR_le_one`, `counterexampleProj_le_R`, `counterexampleG`, `counterexampleG_charpoly`, `l2_opNorm_counterexampleG_lt`, `l2_opNorm_partialTranspose_counterexampleR`, `minRainsVal_counterexampleProj_le` |
| Theorem 3.1 (`thm:qutrit-counterexample`, L659) | `qutrit_counterexample`, `qutrit_counterexample_strict`, `qutrit_counterexample_witness` |
| Section 4, Eqs. (4.1) & (4.6), Weighted triangle-cycle family | `cycleVec`, `cycleVec_orthonormal`, `cycleProj`, `isOrthProj_cycleProj`, `cycleVec_counterexample_params` |
| Lemma A.1 (`lem:regularized-rate-exists`, L1169) | `W0_bipartiteKron_le`, `W0_bipartitePow_bounds`, `continuousRateSeq`, `integerRateSeq`, `continuousRateSeq_superadditive`, `integerRateSeq_superadditive`, `continuousRateSeq_sub_one_le_integerRateSeq`, `regularized_rate_exists`, `tendsto_oneShotDistillable_div_regularizedDistillable`, `regularizedDistillable_eq_iSup_continuousRateSeq` |
| Appendix B (`app:antisym`, L1259–1325), Antisymmetric supports | `traceNorm_partialTranspose_antisymProj`, `antisymEffect`, `antisymPrimalWitness`, `antisym_W0_and_minRainsVal_eq`, `antisym_bipartitePow_eq`, `antisymState`, `antisym_regularizedDistillable_eq_minRains`, `antisymState_tight` |
