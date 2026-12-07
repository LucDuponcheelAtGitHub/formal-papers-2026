# Formalization of arXiv:2607.01799v1 — *Expander Sparse Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Expander Sparse Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability*
- **Author(s)**: Rodrigo Mendoza-Smith
- **Copyright**: Copyright © 2026 Rodrigo Mendoza-Smith (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` file).
- **Source**: [`https://arxiv.org/abs/2607.01799`](https://arxiv.org/abs/2607.01799) (`arXiv:2607.01799v1`, `cs.LG`, `cs.AI`, `cs.IT`, `math.IT`, submitted 2026-07-02, updated 2026-07-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (Section 5 of CC BY 4.0; see [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (under `Papers/arxiv_2607_01799/` and `Papers/arxiv_2607_01799.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external-pillar axioms.
- **Namespace**: Every declaration sits strictly inside `Papers.arxiv_2607_01799`.
- **Canonical library dependencies**: `Mathlib` together with:
  - `PaperLib.Statistics.HighDimensional.RestrictedIsometry` (`Matrix.vecL1Norm`, `Matrix.vecL2Norm`, `Matrix.vecL2NormSq`, `Matrix.sparseSupport`, `Matrix.IsSparseVec`, `Matrix.vecRestrict`, `Matrix.IsRestrictedIsometry`)
  - `PaperLib.InformationTheory.Coding.ExpanderCode` (`BipartiteGraph.rightNeighbors`, `BipartiteGraph.IsLeftRegular`, `BipartiteGraph.IsVertexExpander`, `BipartiteGraph.IsUniqueNeighborExpander`)
  - `PaperLib.Combinatorics.ExpanderRouting.UnbalancedExpander` (`BipartiteGraph.ofMatrixSupport`, `BipartiteGraph.topNeighborsFinset`, `BipartiteGraph.topDegree`, `BipartiteGraph.topNeighborSetFinset`, `BipartiteGraph.cutEdgeCount`, `BipartiteGraph.IsUnbalancedExpander`)
  - `PaperLib.Order.Extension.TopK` (`Order.topKRel`, `Order.topKFinset`, `Order.topKIndicator`)
  - `PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection` & `PaperLib.Statistics.HighDimensional.BasisPursuit` (`Matrix.pinv`, `Matrix.pinvLsCoeffs`, `Matrix.colSubspace`, `Matrix.colRangeProj`)
  - `PaperLib.LinearAlgebra.Matrix.Spark` & `PaperLib.Analysis.EquiangularTightFrame.Spark` (`Matrix.spark`, `Matrix.sparkNat`)
- **Umbrella module**: `Papers/arxiv_2607_01799.lean` (`Papers.arxiv_2607_01799`).
- **Scope notes**:
  - Covers every mathematical definition, lemma, theorem, corollary, algorithm, counting remark, training/evaluation formula, and control claim in `paper.tex` (Sections 2–4 and Appendices A–B, G.1, and M).
  - Tropp's cumulative-coherence exact support recovery theorem for Orthogonal Matching Pursuit (invoked in Corollary 3.2 and Corollary M.4) is proved directly under standard Lean axioms (`Papers.arxiv_2607_01799.omp_exact_support_recovery_of_cumulativeCoherence`).
  - Includes concrete $4 \times 6$ strictly overcomplete ($m = 4 < 6 = n$, $d = 2$, $k = 1$, $\varepsilon = 1/4$) Expander SAE witnesses (`overcompleteMask4x6`, `overcompleteDecoder4x6`, `overcompleteSAE4x6`) that simultaneously inhabit every hypothesis of Theorem 3.1, Corollary 3.2, Corollary M.3, Corollary M.4, and Corollary M.5, alongside anti-tautology controls for signed `topK` (`topK_one_signed_neg_witness`) and clustered-sparse masks (`clusteredControlMask4x6_not_isExpanderMask`).
  - Empirical language-model training sweeps (Pythia-70M/160M, Qwen2.5-3B, Llama-3.2-1B), GPU kernel throughput tables, blinded LLM-judge evaluations, and synthetic Monte Carlo plots in Section 4 and Appendices A–L are experimental benchmarks rather than formal theorems; their mathematical evaluation metrics, training rules, certificate ratios, active-support collision diagnostics, and clustered-sparse non-expansion lower bounds are formalized in `CollisionBounds.lean`, `DecoderGeometry.lean`, and `Witness.lean`.

## Mathematical Overview

1. **Core Expander SAE definitions and API (`Defs.lean`)**:
   - Formalizes binary masks (`IsBinaryMask`), column neighbor sets (`colNeighbors`), subset neighborhoods $\Gamma(S)$ (`neighborhood`), left $d$-regular masks (`IsLeftRegularMask`), and $(s, \varepsilon, d)$-expander masks (`IsExpanderMask`).
   - Formalizes the Expander SAE weight parameterization $\mathbf{W}_{\mathrm{dec}} = (\mathbf{V} \odot \mathbf{M})\mathrm{diag}(\boldsymbol{\nu})^{-1}$ and $\mathbf{W}_{\mathrm{enc}} = \mathbf{W}_{\mathrm{dec}}^\top$ (over Mathlib `Matrix.hadamard`, `colNorms`, `expanderDecoder`, `expanderEncoder`, `IsExpanderDecoder`, `decoderFlatness`), the encoder-decoder structure `SparseAutoencoder` and `expanderSAE`, signed `topK`, ideal $\ell_0$ decoding (`sparseObjective`, `IsSparseDecoderMinimizer`), cumulative coherence `cumulativeCoherence`, and OMP residuals/traces (`colSpan`, `ompResidual`, `IsOMPSelection`, `IsOMPTrace`).
2. **Combinatorial collision bounds, canonical graph bridges, counting bounds, and clustered controls (`CollisionBounds.lean`)**:
   - Connects `IsLeftRegularMask` and `IsExpanderMask` directly to canonical `BipartiteGraph.ofMatrixSupport` expanders (`IsLeftRegular`, `IsVertexExpander`, `IsUniqueNeighborExpander`, `IsUnbalancedExpander`).
   - Proves Lemma M.1 (`sum_collisionCount_prefix_le`), Lemma M.2 (`weighted_collision_bound`), the neighborhood packing bound $2(1-\varepsilon)d\rho \le 1$ (`two_mul_one_sub_eps_mul_degree_mul_rho_le_one`), active-support collision diagnostics (`rowActiveDegree`, `duplicateEdgeCount`, `empiricalExpansionDeficit`, `card_neighborhood_add_duplicateEdgeCount`), and clustered-sparse non-expansion (`blockClusteredMask`, `clustered_block_not_isExpanderMask`, `blockClusteredMask_not_isExpanderMask`).
3. **Decoder geometry, signed $\mathrm{TopK}_k$, RIP-2 decoding, and training/evaluation formulas (`DecoderGeometry.lean`)**:
   - Proves `isExpanderDecoder_expanderDecoder`, `isExpanderDecoder_expanderSAE`, flatness bounds $1 \le \beta(\mathbf{W}) \le \sqrt{d}$ (`one_le_decoderFlatness`, `decoderFlatness_le_sqrt`), and the column $\ell_1$ lower bound $\|\mathbf{w}_j\|_1 \ge \sqrt{d}/\beta(\mathbf{W})$ (`sqrt_div_decoderFlatness_le_vecL1Norm_col`, Appendix M.2).
   - Connects signed `topK` to canonical `Order.topKFinset` / `Order.topKIndicator`, proves RIP-2 uniqueness (`unique_sparse_decoder_of_isRestrictedIsometry`, `unique_sparse_decoder_sae_of_isRestrictedIsometry`), formalizes guarded evaluation/training definitions (`relReconstructionError`, `ceLossRecovered`, `identifiabilityRatio`, `ompCertificateRatio`, `batchMSELoss`, `cosineLR`, `resampleColumn`), and proves parameter feasibility (`exists_expansion_param_of_two_mul_sq_lt`).
4. **Moore–Penrose OMP projections and Tropp's exact support recovery (`OMPTheory.lean`)**:
   - Connects Algorithm 1 directly to canonical Moore–Penrose least squares (`colSpan_eq_colSubspace_submatrix`, `ompResidual_eq_sub_mulVec_pinvLsCoeffs`, `ompResidual_eq_sub_mulVec_pinv`, `ompResidual_eq_sub_colRangeProj`) and proves Tropp's exact support recovery theorem (`isOMPSelection_mem_sparseSupport`, `omp_exact_support_recovery_of_cumulativeCoherence`, `omp_exact_support_recovery_card_eq`, `omp_exact_support_subset_of_isSparseVec`) for all $k \ge 0$.
5. **Weighted-expander identifiability, RIP-1, canonical spark, and $\ell_1$ stability (`Identifiability.lean`)**:
   - Proves classical RIP-1 (`expanderMask_rip1`, `rip1_constant_pos`), row-wise collision decomposition (`collision_decomposition_l1_lower_bound`), Theorem 3.1 (`weighted_expander_l1_lower_bound_two_mul`, `expander_sae_nullspace_trivial`, `expander_sae_identifiability`, `expander_sae_unique_sparse_decoder`, `expanderSAE_identifiability`, `expanderSAE_unique_sparse_decoder`), Corollary M.3 canonical spark bounds (`two_mul_lt_spark`, `two_mul_lt_sparkNat`, `unique_sparsest_explanation`), and Corollary M.5 $\ell_1$ stability (`l1_sub_le_of_l1_mulVec_sub_le`).
6. **Cumulative coherence and OMP recovery on Expander SAEs (`CoherenceOMP.lean`)**:
   - Proves Corollary M.4 (`cumulativeCoherence_le_of_isExpanderMask`, `cumulativeCoherence_add_lt_one_of_isExpanderMask`) and Corollary 3.2 (`expander_sae_omp_recovery`, `expander_sae_omp_recovery_in_k_steps`, `expanderSAE_omp_recovery`, `expanderSAE_omp_recovery_in_k_steps`).
7. **Overcomplete $4 \times 6$ witnesses and anti-tautology controls (`Witness.lean`)**:
   - Constructs `overcompleteMask4x6`, `overcompleteDecoder4x6`, and `overcompleteSAE4x6`, certifying Theorem 3.1, Corollaries 3.2, M.3, M.4, and M.5 jointly (`overcompleteDecoder4x6_identifiability_witness`, `overcompleteDecoder4x6_omp_witness`, `overcompleteDecoder4x6_stability_witness`), alongside `topK_one_signed_neg_witness` and `clusteredControlMask4x6_not_isExpanderMask`.

## Source-to-Module Mapping

| Paper Item (`paper.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2607_01799.*`) |
|:--- |:--- |:--- |
| Sec. 2, Eq. (SAE) (encoder–decoder model) | `Defs.lean` | `SparseAutoencoder`, `SparseAutoencoder.preActivation`, `SparseAutoencoder.encode`, `SparseAutoencoder.decode`, `SparseAutoencoder.reconstruct` |
| Sec. 2 & Sec. 3, Signed $\mathrm{TopK}_k$ | `Defs.lean`, `DecoderGeometry.lean`, `Witness.lean` | `IsTopSignedSupport`, `topK`, `isSparseVec_topK`, `isTopSignedSupport_topKFinset`, `topK_eq_topKFinset_vecRestrict_of_strict_margin`, `topK_one_signed_neg_witness` |
| Sec. 2, Eq. (4) (ideal $\ell_0$ sparse decoding) | `Defs.lean`, `DecoderGeometry.lean` | `sparseObjective`, `IsSparseDecoderMinimizer`, `isSparseDecoderMinimizer_noiseless_iff` |
| Sec. 2, Eq. (5) (RIP-2) | `DecoderGeometry.lean` | `unique_sparse_decoder_of_isRestrictedIsometry`, `unique_sparse_decoder_sae_of_isRestrictedIsometry` |
| Sec. 2.1, Combinatorial compressed sensing & Eq. (6) | `Defs.lean`, `CollisionBounds.lean` | `IsBinaryMask`, `colNeighbors`, `neighborhood`, `IsLeftRegularMask`, `IsExpanderMask`, `isLeftRegular_ofMatrixSupport_iff`, `IsExpanderMask.isVertexExpander_ofMatrixSupport`, `IsExpanderMask.isUnbalancedExpander_ofMatrixSupport` |
| Sec. 2.1, Eq. (7) (RIP-1) | `Identifiability.lean` | `expanderMask_l1_upper_bound`, `expanderMask_l1_lower_bound`, `expanderMask_rip1`, `rip1_constant_pos` |
| Sec. 3, Eq. (8) (Expander SAE parameterization) | `Defs.lean`, `DecoderGeometry.lean` | `colNorms`, `expanderDecoder`, `expanderEncoder`, `expanderSAE`, `expanderSAE_tied`, `IsExpanderDecoder`, `isExpanderDecoder_expanderDecoder`, `isExpanderDecoder_expanderSAE` (via Mathlib `Matrix.hadamard`) |
| Sec. 3, Algorithm 1 (OMP for Expander SAE) | `Defs.lean`, `OMPTheory.lean` | `colSpan`, `ompResidual`, `colSpan_eq_colSubspace_submatrix`, `ompResidual_eq_sub_mulVec_pinvLsCoeffs`, `ompResidual_eq_sub_mulVec_pinv`, `ompResidual_eq_sub_colRangeProj`, `IsOMPSelection`, `IsOMPTrace`, `exists_isOMPTrace` |
| Sec. 3, Eq. (9) (decoder flatness $\beta$) | `Defs.lean`, `DecoderGeometry.lean` | `decoderFlatness`, `IsExpanderDecoder.one_le_decoderFlatness`, `IsExpanderDecoder.decoderFlatness_le_sqrt` |
| Sec. 3, Theorem 3.1 & Eqs. (10)–(11) | `Identifiability.lean`, `Witness.lean` | `weighted_expander_l1_lower_bound`, `weighted_expander_l1_lower_bound_two_mul`, `weighted_expander_constant_pos`, `expander_sae_nullspace_trivial`, `expander_sae_identifiability`, `expander_sae_unique_sparse_decoder`, `expanderSAE_identifiability`, `expanderSAE_unique_sparse_decoder`, `overcompleteDecoder4x6_identifiability_witness` |
| Sec. 3, Corollary 3.2 (OMP recovery on Expander SAEs) | `CoherenceOMP.lean`, `Witness.lean` | `expander_sae_omp_recovery`, `expander_sae_omp_recovery_in_k_steps`, `expanderSAE_omp_recovery`, `expanderSAE_omp_recovery_in_k_steps`, `overcompleteDecoder4x6_omp_witness` |
| Sec. 3, Counting & feasibility remarks | `CollisionBounds.lean`, `DecoderGeometry.lean` | `two_mul_one_sub_eps_mul_degree_mul_le_card`, `two_mul_one_sub_eps_mul_degree_mul_rho_le_one`, `exists_expansion_param_of_two_mul_sq_lt` |
| Sec. 4 & Appendices A–B, G.1 (Eqs. (13)–(16), App. B.3 geometry diagnostics, active-support collisions, clustered-sparse controls, CE-loss recovered) | `CollisionBounds.lean`, `DecoderGeometry.lean`, `Witness.lean` | `relReconstructionError`, `ceLossRecovered`, `identifiabilityRatio`, `ompCertificateRatio`, `batchMSELoss`, `cosineLR`, `resampleColumn`, `rowActiveDegree`, `duplicateEdgeCount`, `empiricalExpansionDeficit`, `card_neighborhood_add_duplicateEdgeCount`, `blockClusteredMask`, `clustered_block_not_isExpanderMask`, `clusteredControlMask4x6_not_isExpanderMask` |
| App. M.1, Lemma M.1 (prefix collision bound) | `CollisionBounds.lean` | `prefixSet`, `collisionSet`, `collisionCount`, `card_neighborhood_prefixSet_add_sum_collisionCount`, `sum_collisionCount_prefix_le`, `sum_collisionCount_le` |
| App. M.1, Lemma M.2 (weighted collision bound) | `CollisionBounds.lean` | `weighted_collision_bound` |
| App. M.2, column $\ell_1$ lower bound | `DecoderGeometry.lean` | `IsExpanderDecoder.sqrt_div_decoderFlatness_le_vecL1Norm_col` |
| App. M.3, row-wise collision decomposition | `Identifiability.lean` | `collision_decomposition_l1_lower_bound` |
| App. M.4, Corollary M.3 (spark identifiability) | `Identifiability.lean` | `two_mul_lt_card_sparseSupport_of_mulVec_eq_zero`, `two_mul_lt_spark`, `two_mul_lt_sparkNat`, `unique_sparsest_explanation` |
| App. M.4, Corollary M.4 (cumulative-coherence OMP bound) | `Defs.lean`, `OMPTheory.lean`, `CoherenceOMP.lean` | `cumulativeCoherence`, `omp_exact_support_recovery_of_cumulativeCoherence`, `cumulativeCoherence_le_of_isExpanderMask`, `cumulativeCoherence_add_lt_one_of_isExpanderMask` |
| App. M.4, Corollary M.5 ($\ell_1$ stability) | `Identifiability.lean`, `Witness.lean` | `l1_sub_le_of_l1_mulVec_sub_le`, `overcompleteDecoder4x6_stability_witness` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2607_01799/Defs.lean` | Core Expander SAE definitions (`IsBinaryMask`, `IsLeftRegularMask`, `IsExpanderMask`, `expanderDecoder`, `expanderSAE`, `IsExpanderDecoder`, `decoderFlatness`, `SparseAutoencoder`, `topK`, `IsSparseDecoderMinimizer`, `cumulativeCoherence`, `ompResidual`, `IsOMPTrace`) and `@[simp]`/`_def`/`_apply`/`_iff` APIs |
| `Papers/arxiv_2607_01799/CollisionBounds.lean` | Canonical `BipartiteGraph.ofMatrixSupport` bridges, Lemmas M.1–M.2 prefix/weighted collision bounds, counting bound $2(1-\varepsilon)d\rho \le 1$, active-support collision diagnostics, and clustered-sparse control bounds (Appendix G.1) |
| `Papers/arxiv_2607_01799/DecoderGeometry.lean` | Decoder flatness bounds $1 \le \beta \le \sqrt{d}$, column $\ell_1$ lower bound, canonical `Order.topKFinset` bridge, RIP-2 uniqueness, training/evaluation formulas, and parameter feasibility |
| `Papers/arxiv_2607_01799/OMPTheory.lean` | Cumulative-coherence API, canonical Moore–Penrose (`pinv`, `pinvLsCoeffs`, `colRangeProj`) OMP residual projections, and Tropp's exact support recovery theorem |
| `Papers/arxiv_2607_01799/Identifiability.lean` | Classical RIP-1, row-wise collision decomposition, Theorem 3.1 identifiability and `expanderSAE` wiring, canonical `Matrix.spark` / `Matrix.sparkNat` bounds (Corollary M.3), and Corollary M.5 $\ell_1$ stability |
| `Papers/arxiv_2607_01799/CoherenceOMP.lean` | Corollary M.4 cumulative-coherence bound $\mu_1(s; \mathbf{W}) \le \beta^2 \varepsilon (s+1)$ and Corollary 3.2 exact OMP support recovery on Expander SAEs |
| `Papers/arxiv_2607_01799/Witness.lean` | Strictly overcomplete $4 \times 6$ Expander SAE dictionary witnesses and signed-`topK` / clustered-sparse anti-tautology controls |
| `Papers/arxiv_2607_01799.lean` | Umbrella module re-exporting all submodules under `Papers/arxiv_2607_01799/` |
