# Strong Inapproximability for a Promise Rank Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Strong Inapproximability for a Promise Rank Problem* by Venkatesan
Guruswami, Xuandi Ren, and Shaoxuan Tang (`arXiv:2605.11545`).

All definitions, intermediate lemmas, reductions, and main inapproximability theorems (including
the characteristic-2 construction over $\mathbb{F}_{2^r}$, the elementary pseudo-moment matrix
construction over arbitrary finite fields $\mathbb{F}_q$, the Appendix A parameter trade-offs, and
the Appendix B proofs of the binary Reed–Muller / Khot–Saket correlation bound and symmetric
rank-one decomposition over $\mathbb{F}_2$) are formalized in `namespace Papers.arxiv_2605_11545`
and proved unconditionally under **standard Lean axioms**.

## Source & Attribution

- **Title**: *Strong Inapproximability for a Promise Rank Problem*
- **Author(s)**: Venkatesan Guruswami, Xuandi Ren, Shaoxuan Tang
- **Copyright**: Copyright © 2026 Venkatesan Guruswami, Xuandi Ren, Shaoxuan Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11545 (`arXiv:2605.11545v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_11545.lean` | Top-level barrel re-exporting all submodules |
| `Papers/arxiv_2605_11545/Defs.lean` | Core definitions (`minRank`, `MatrixSubspaceInstance`, `gapMinRank`, `pseudoMomentMatrix`, `SquarefreeQuadPoly`, `BoolQuadEq`), binary encodings, and **Lemma 1.3** |
| `Papers/arxiv_2605_11545/ReedMuller.lean` | Binary Reed–Muller codes $\mathrm{RM}(d, m)$, duality, minimum weight, **Lemma 3.2**, **Lemma 3.3**, and linear pullback/pushforward |
| `Papers/arxiv_2605_11545/PushforwardWeight.lean` | Unconditional proof of the binary pushforward weight lemma supporting **Lemma 3.6** |
| `Papers/arxiv_2605_11545/KhotSaketCorrelation.lean` | Multiplier codimension lower bound and **Lemma 3.6** (Khot–Saket correlation bound, Appendix B) |
| `Papers/arxiv_2605_11545/Superposition.lean` | Constant-free polynomial system (**Theorem 3.4**), superposition satisfaction (**Definition 3.5**), and exact-superposition soundness (**Theorem 3.7**) |
| `Papers/arxiv_2605_11545/RankGapChar2.lean` | Symmetric rank-one decomposition over $\mathbb{F}_2$ (**Lemma 3.8**), linearized superposition subspace (**Lemmas 3.9–3.10**, **Theorem 3.11**), and field-extension rank descent (**Lemma 3.12**, **Theorem 3.1**) |
| `Papers/arxiv_2605_11545/QuadEqHardness.lean` | Polynomial-time reduction from `ThreeSAT` to `BoolQuadEq` over any finite field (**Lemma 4.1**) |
| `Papers/arxiv_2605_11545/MomentMatrix.lean` | Elementary pseudo-moment subspace over any field (**Lemmas 4.3–4.7**, algebraic completeness/soundness of **Theorem 4.2**) |
| `Papers/arxiv_2605_11545/SubsetEnum.lean` | Computable subset enumeration, bijections, matrix padding, and polynomial-time certificates |
| `Papers/arxiv_2605_11545/MomentReduction.lean` | Computable Section 4 reduction with $n^{O(d)}$ time/size bounds (**Theorem 4.2**) |
| `Papers/arxiv_2605_11545/Char2Reduction.lean` | Computable Section 3 reduction over finite characteristic-2 fields with $n^{O(d)}$ time/size bounds (**Theorems 3.1 & 3.11**) |
| `Papers/arxiv_2605_11545/TimeBridge.lean` | Complexity classes `QP` and `SUBEXP`, padded reduction time bridges, real/logarithmic bounds, and computable integer $q$-th roots |
| `Papers/arxiv_2605_11545/MainTheorems.lean` | Headline inapproximability theorems (**Theorem 1.1**, **Theorem 1.2**, Appendix A) and unconditional non-vacuity witness |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2605_11545`.

| Paper Item (`arXiv:2605.11545`) | Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** (Strong inapproximability over $\mathbb{F}_{2^r}$) | `sec/intro.tex:65-88`, `sec/inapprox_corollaries.tex` | `thm_1_1_a_npHard`, `thm_1_1_a`, `thm_1_1_b`, `thm_1_1_c`, `thm_1_1_galoisField_a`, `thm_1_1_galoisField_b`, `thm_1_1_galoisField_c` | `MainTheorems.lean` |
| **Theorem 1.2** (Inapproximability over any finite field $\mathbb{F}_q$) | `sec/intro.tex:107-130`, `sec/inapprox_corollaries.tex` | `thm_1_2_a_npHard`, `thm_1_2_a`, `thm_1_2_b`, `thm_1_2_c` | `MainTheorems.lean` |
| **Lemma 1.3** (Equal-union minimal nonzero rank bound) | `sec/intro.tex:168-177` | `rank_ge_choose_of_min_nonzero` | `Defs.lean` |
| **Theorem 3.1** ($n^{O(\log k)}$ rank-gap construction over $\mathbb{F}_{2^r}$) | `sec/f2.tex:6-21` | `linSuperposSubspace_completeness_ext`, `linSuperposSubspace_soundness_ext`, `linSuperposSubspace_soundness_ext_of_le`, `char2Reduction_polyTime`, `char2Reduction_computableInO` | `RankGapChar2.lean`, `Char2Reduction.lean` |
| **Lemma 3.2** (Monomial assignments as sums of points) | `sec/f2.tex:138-149` | `exists_finset_repr_linear_functional`, `exists_min_finset_repr`, `odd_card_of_repr_one` | `ReedMuller.lean` |
| **Lemma 3.3** (Point isolator) | `sec/f2.tex:158-165` | `exists_point_isolator` | `ReedMuller.lean` |
| **Theorem 3.4** (Constant-free low-weight soundness) | `sec/f2.tex:186-199` | `homogPolySystem`, `homogPolySystem_completeness`, `homogPolySystem_soundness` | `Superposition.lean` |
| **Definition 3.5** (Superposition satisfaction & aggregate assignment) | `sec/f2.tex:290-307` | `ConstFreeQuadPoly`, `aggregateAssignment`, `SatisfiesInSuperposition` | `Superposition.lean` |
| **Lemma 3.6** (Khot–Saket correlation bound) | `sec/f2.tex:315-329`, `sec/proof_Khot_Saket.tex` | `ks_correlation_bound`, `codim_rmMultiplierSubspace_ge`, `exists_rmDual_dist_lt_of_pushforward_lt` | `KhotSaketCorrelation.lean`, `PushforwardWeight.lean` |
| **Theorem 3.7** (Constant-free exact-superposition soundness) | `sec/f2.tex:332-358` | `superposQuadSystem`, `superposQuadSystem_completeness`, `superposQuadSystem_soundness`, `superposQuadSystem_soundness_log` | `Superposition.lean` |
| **Lemma 3.8** (Symmetric rank-one decomposition over $\mathbb{F}_2$) | `sec/f2.tex:510-519`, `sec/proof_Khot_Saket.tex` | `symmetric_rank_one_decomp_f2` | `RankGapChar2.lean` |
| **Lemma 3.9** (Low rank gives superposition assignments) | `sec/f2.tex:522-532` | `low_rank_gives_superposition` | `RankGapChar2.lean` |
| **Lemma 3.10** (Zero aggregate assignment forces high rank) | `sec/f2.tex:573-588` | `zero_aggregate_rank_ge_choose` | `RankGapChar2.lean` |
| **Theorem 3.11** (Rank gap over $\mathbb{F}_2$) | `sec/f2.tex:628-639` | `linSuperposSubspace_completeness_f2`, `linSuperposSubspace_soundness_f2`, `linSuperposSubspace_soundness_f2_of_le`, `char2Reduction_polyTime` | `RankGapChar2.lean`, `Char2Reduction.lean` |
| **Lemma 3.12** (Field-extension rank descent) | `sec/f2.tex:684-693` | `rank_map_linearFunctional_le`, `matrixSubspaceExtend`, `rank_descent_extension` | `RankGapChar2.lean` |
| **Lemma 4.1** (Boolean `QuadEq` NP-hardness) | `sec/moment.tex:7-20` | `threeSATToBoolQuadEq`, `computableInPolyTime_threeSATToBoolQuadEq`, `boolQuadEq_npHard` | `QuadEqHardness.lean` |
| **Theorem 4.2** ($n^{O(k)}$ moment-matrix rank gap over any $\mathbb{F}_q$) | `sec/moment.tex:22-40` | `momentSubspace_completeness`, `momentSubspace_soundness`, `momentReduction_polyTime`, `momentReduction_computableInO` | `MomentMatrix.lean`, `MomentReduction.lean` |
| **Lemma 4.3** (Finding a nonzero flat level) | `sec/moment.tex:153-161` | `exists_flat_level` | `MomentMatrix.lean` |
| **Lemma 4.4** (Flatness lifts multiplication) | `sec/moment.tex:246-262` | `flatness_lifts_multiplication` | `MomentMatrix.lean` |
| **Lemma 4.5** (Multiplication operators at a flat level) | `sec/moment.tex:322-341` | `multiplication_operators_at_flat_level` | `MomentMatrix.lean` |
| **Lemma 4.6** (Common eigenvector of commuting projections) | `sec/moment.tex:406-416` | `exists_common_eigenvector_commuting_projections` | `MomentMatrix.lean` |
| **Lemma 4.7** (Decoding a satisfying assignment from an eigenvector) | `sec/moment.tex:441-455` | `decode_common_eigenvector` | `MomentMatrix.lean` |
