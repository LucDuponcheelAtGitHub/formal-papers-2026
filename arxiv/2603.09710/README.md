# $(\lambda^+)$-injective Banach spaces (`arXiv:2603.09710`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$(\lambda^+)$-injective Banach spaces*
- **Author(s)**: Tomasz Kania, Grzegorz Lewicki
- **Copyright**: Copyright © 2026 Tomasz Kania, Grzegorz Lewicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09710 (`arXiv:2603.09710v1`, staged 2026-03-10); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of Tomasz Kania and Grzegorz Lewicki, *$(\lambda^+)$-injective Banach spaces* (`arXiv:2603.09710`), over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms:

1. **Theorem A (`theorem_A`, `exists_closed_submodule_lp_infty_gt_one`):** For every $\lambda > 1$ and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, there exists a Banach space over $\mathbb{K}$ (explicitly realized as a closed subspace of $\ell_\infty(\mathbb{N}, \mathbb{K})$ with unattained relative projection constant $\lambda$) that is $(\lambda^+)$-injective yet not $\lambda$-injective. This combines the hyperplane construction for $\lambda \in (1, 2]$ (proved from scratch via Blatter–Cheney norm additivity, the Isbell–Semadeni singular functional at $\lambda = 2$, and the Kania–Lewicki $\ell_1$–singular hyperplane family on $(1, 2)$) with iterated zero-sum subspaces $\Sigma_N(Y) \subseteq Z_\infty^N$, which multiply unattained relative projection constants by $\mu_N = 2 - 2/N$ while preserving non-attainment (`lem:multiplication`).
2. **Theorem B (`theorem_B`, `exists_equiv_norm_mul_symm_le_optG`):** If $X$ and $Y$ are isometrically square normed/Banach spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ such that each is linearly isometric to a $1$-complemented subspace of the other, then $X$ and $Y$ are topologically linearly isomorphic with Banach–Mazur distance
   $$d_{\mathrm{BM}}(X, Y) \le 9 + 6\sqrt{3},$$
   obtained by minimizing $g(a) = 2a + 9 + 12/a + 4/a^2$ over the explicit one-parameter decomposition $W_a = U_a \circ S \circ T_a$ at $a = 1 + \sqrt{3}$.
3. **Corollary (`cor_LInfty_unitInterval_lp_infty`, `cor_LInfty_Icc_lp_infty`):** Combining $1$-injectivity, isometric squareness, and mutual isometric embeddings between $L_\infty([0, 1], \mathbb{K})$ and $\ell_\infty(\mathbb{N}, \mathbb{K})$ yields
   $$d_{\mathrm{BM}}\bigl(L_\infty([0, 1], \mathbb{K}),\, \ell_\infty(\mathbb{N}, \mathbb{K})\bigr) \le 9 + 6\sqrt{3} < (3 + \sqrt{2})^2.$$

Note: the source archive does not include an `arxiv_metadata.json` version pin; the staged source corresponds to `arXiv:2603.09710` (2026-03-10).

## Module Organization & Source Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2603_09710` and state results on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`NormedSpace.IsBanachInjective`, `NormedSpace.IsBanachPlusInjective`, `NormedSpace.IsIsometricallySquare`, `Submodule.relativeProjectionConstant`, `Submodule.IsRelativeProjConstAttained`, `Submodule.IsContractiveComplemented`, `TauCeti.banachMazurDist`, `lp`, `MeasureTheory.Lp`).

| Paper Section (`main.tex`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2 (`sec:prelim`: `def:injective`, `fig:lambda-injectivity`, `lem:sum-injective`, `lem:from-proj-to-inj`) | `Papers/arxiv_2603_09710/Preliminaries.lean` | `boundedProjections`, `relativeProjectionConstant_eq_sInf_boundedProjections`, `isBanachInjective_iff_comp_subtypeL`, `isBanachInjective_one_piLp_infty_fin`, `completeSpace_and_isBanachPlusInjective_not_isBanachInjective` |
| §3 (`sec:zerosum`: `lem:Sn`, `lem:multiplication`) | `Papers/arxiv_2603_09710/ZeroSum.lean` | `zeroSumSubspace`, `zeroSumInAmbient`, `zeroSumFactor`, `centeringProj`, `centeringProj_isProjection_and_norm`, `symmetrizeProj`, `relativeProjectionConstant_zeroSum_and_not_attained` |
| §1 Theorem A & §4 (`sec:main_proof`: `thm:KL`, `thm:main_real`, `rem:ambient_linf`, `rem:thm_A_summary`) | `Papers/arxiv_2603_09710/MainTheoremA.lean` | `kania_lewicki_interval`, `iteratedAmbient`, `iteratedZeroSum`, `iteratedAmbientEquivLpInfty`, `exists_closed_submodule_lp_infty_gt_two`, `theorem_main_real`, `theorem_A` |
| §1 Theorem B, Corollary & §5 (`sec:optimised`: `thm:optimised`, `cor:linfty-ellinfty`) | `Papers/arxiv_2603_09710/OptimisedDecomposition.lean` | `optG`, `decompW`, `norm_decompW_mul_symm_le`, `exists_equiv_norm_mul_symm_le_optG`, `theorem_B`, `cor_LInfty_unitInterval_lp_infty`, `cor_LInfty_Icc_lp_infty`, `nine_add_six_sqrt_three_lt_korpalski_plebanek` |
| Umbrella export | `Papers/arxiv_2603_09710.lean` | Re-exports all modules of `Papers.arxiv_2603_09710` |

Reusable Banach-space prerequisites (quantitative $\lambda$-injectivity, Blatter–Cheney hyperplane projection norms, Isbell–Semadeni and Kania–Lewicki unattained hyperplanes in $\ell_\infty$, separable dual embeddings, and $1$-injectivity/squareness of $L_\infty[0, 1]$) are developed in `PaperLib/Analysis/BanachLocalTheory/Injective/{Basic,HyperplaneProjection,NonAttainedHyperplane,SeparableDualEmbedding,LinftyUnitInterval}.lean`.
