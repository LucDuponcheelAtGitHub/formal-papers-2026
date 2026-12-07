# A Solution to 2-Copy Distillability of Werner States

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.21367v3` by Jinshi Fu, Li Gao, and Sang-Jun Park, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A solution to 2-copy distillability of Werner states*
- **Author(s)**: Jinshi Fu, Li Gao, Sang-Jun Park
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.21367 (`arXiv:2607.21367v3`); arXiv quant-ph (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, lemma, and theorem of `arXiv:2607.21367v3`
(`main.tex` prior to `\end{document}`, excluding the uncompiled
`\iffalse ... \fi` block on lines 708–718) is formalized inside `namespace Papers.arxiv_2607_21367`
under standard Lean axioms, with zero external `megatheorem` axioms and zero open-conjecture
hypotheses. Cited textbook prerequisites — including the Autonne–Takagi factorization of complex
symmetric matrices (`PaperLib.Analysis.Matrix.TakagiFactorization`), the 4-factor
Schatten–Hölder trace inequality (`PaperLib.Analysis.Matrix.SchattenDuhamel`), the top-two
Schmidt-coefficient variational bound of Johnston and Kribs, and the convex-combination reduction
of DiVincenzo et al. from $\alpha \in [-1/2, 1]$ to the boundary point $\alpha = -1/2$ — are
proved in full under standard Lean axioms.

## Module Structure and Source Mapping

- [`Papers/arxiv_2607_21367.lean`](Papers/arxiv_2607_21367/): Top-level export module re-exporting
  all formalization modules for `arXiv:2607.21367v3`.
- [`Papers/arxiv_2607_21367/Defs.lean`](Papers/arxiv_2607_21367/Defs.lean) (Sections 1 and 2 definitions):
  - Local, bipartite, and two-copy Hilbert spaces (`LocalH`, `BipartiteH`, `TwoCopyH`), partial
    transpose (`partialTranspose`), PPT/NPT predicates (`IsPPT`, `IsNPT`), separable density
    matrices (`IsSeparableState`, `IsSeparableState.isPPT`), and Schmidt rank at most $r$
    (`HasSchmidtRankAtMost`).
  - $r$-copy distillability and undistillability (`tensorPowMatrix`, `IsRCopyDistillable`,
    `IsRCopyUndistillable`, `IsPPT.isRCopyUndistillable`, `isTwoCopyUndistillable_iff_kronecker`).
  - Flip operators, symmetric and antisymmetric projections and eigenspaces (`flipOp`, `symmProjOp`,
    `antisymmProjOp`, `symmSubspace`, `antisymmSubspace`, `subspaceSymm`), Werner states
    (`wernerState`, `isDensityMatrix_wernerState`, `partialTranspose_wernerState`,
    `isPPT_wernerState_iff`), row-major vectorization (`vecKet`, `vecKetEquiv`), and four-party
    flip and antisymmetric projection operators (`flip13Op`, `flip24Op`, `projA13_A24`).
- [`Papers/arxiv_2607_21367/SymmetricSubspace.lean`](Papers/arxiv_2607_21367/SymmetricSubspace.lean) (Section 2):
  - Proposition 2.1: `exists_orthonormal_schmidt_of_mem_symmSubspace`.
  - Lemma 2.2: `inner_flip13_vecKet_tmul`, `inner_flip24_vecKet_tmul`
    (matching the tensor-network contraction in Figure 1).
  - Lemma 2.3: `norm_projA13_A24_sq_le_half_of_mem_subspaceSymm`.
  - Bipartite Schmidt decomposition and Johnston–Kribs bound:
    `exists_orthonormal_schmidt_decomposition`,
    `norm_inner_sq_le_sum_sq_schmidt_of_hasSchmidtRankAtMost`.
  - Theorem 2.4:
    `re_inner_projA13_A24_le_half_of_hasSchmidtRankAtMost_two`, `psi0Witness`,
    `isGreatest_re_inner_projA13_A24`.
- [`Papers/arxiv_2607_21367/EndpointReduction.lean`](Papers/arxiv_2607_21367/EndpointReduction.lean) (Section 3.1):
  - Direct-sum matrix Hilbert space $\mathcal{K} = M_d(\mathbb{C}) \oplus M_d(\mathbb{C})$
    (`MatPair`, `innerK`, `normSqK`, `IsOrthonormalMatPair`), operator $S_V$ (`sOp`, `sAdjointOp`),
    and Schur-complement quantities $(h_V, g_V, K_V)$ (`hVal`, `gVec`, `projVPerp`, `kOp`,
    `kOpApply`).
  - Lemma 3.1: `endpoint_reduction_tfae` and
    `isTwoCopyUndistillable_wernerState_neg_half_of_schur`.
- [`Papers/arxiv_2607_21367/Variations.lean`](Papers/arxiv_2607_21367/Variations.lean) (Sections 3.2–3.3 and Theorem 1.1):
  - Isometric embedding $U_V$ (`uOp`, `uGram`), restricted antisymmetric projection $\mathcal{Q}_V$
    (`qOp`), directional derivative $D\mathcal{Q}_V[W]$ (`dqOp`), and Hilbert–Schmidt inner product
    (`hsInnerSymm2`, `hsNormSqSymm2`).
  - Lemma 3.2: `hsInnerSymm2_qOp`, `hsNormSqSymm2_qOp`.
  - Lemma 3.3: `hsInnerSymm2_qOp_dqOp`,
    `hsInnerSymm2_qOp_dqOp_of_ortho`.
  - Lemma 3.4: `hsNormSqSymm2_dqOp`, `hsNormSqSymm2_dqOp_le`.
  - Theorem 1.1: `isTwoCopyUndistillable_wernerState_neg_half`,
    `wernerState_isTwoCopyUndistillable_iff`,
    `wernerState_isTwoCopyDistillable_iff_isOneCopyDistillable`,
    `wernerState_isNPT_and_isTwoCopyUndistillable`, and concrete $d = 3$ NPT 2-copy-undistillable
    witness `exists_npt_twoCopyUndistillable_wernerState_dim_three`.
- [`PaperLib/Analysis/Matrix/TakagiFactorization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/TakagiFactorization.lean):
  Paper-independent Autonne–Takagi factorization of complex symmetric matrices (`Matrix.IsSymm`).
