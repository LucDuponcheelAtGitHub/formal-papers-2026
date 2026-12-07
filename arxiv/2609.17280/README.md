# Concise Tensors with Maximal Symmetries (`arXiv:2609.17280`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Annika Holtrup and Jeroen Zuiddam, *Concise tensors with maximal symmetries* (`arXiv:2609.17280`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture hypotheses.

## Source & Attribution

- **Title**: *Concise tensors with maximal symmetries*
- **Author(s)**: Annika Holtrup, Jeroen Zuiddam
- **Copyright**: Copyright © 2026 Annika Holtrup, Jeroen Zuiddam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17280 (`arXiv:2609.17280v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Summary

We formalize all definitions, constructions, lemmas, remarks, examples, propositions, corollaries, and theorems in `main-stripped.tex` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- 3-tensors live in `CubeTensor n := ⨂[ℂ] _ : Fin 3, (Fin n → ℂ)` under the natural `GL_n(ℂ)^3` action.
- Algebraic-group stabilizer dimensions `stabDim T` and `tupleStabDim M` are defined via the Krull dimension of the quotient coordinate Hopf algebra by the comodule stabilizer Hopf ideal (`TauCeti.Comodule.stabilizerHopfIdeal`), and orbit dimensions `orbitDim T` are defined via the Zariski topological Krull dimension of the orbit (`Module.zariskiTopology`).
- The classical classifications of matrix subspaces of bounded rank 1 (Westwick / Atkinson–Lloyd) and bounded rank 2 over algebraically closed fields (Atkinson–Lloyd / Eisenbud–Harris) are formalized as reusable, universe-polymorphic `PaperLib` modules (`PaperLib.LinearAlgebra.Matrix.BoundedRankSubspace` and `PaperLib.LinearAlgebra.Matrix.BoundedRankTwo`).
- One minor boundary discrepancy in Section 1.5 (`rem:conventions` (2), `δ(N_n) = 3` requires `n ≥ 2` since `δ(N_1) = 2`) is documented with both a disproof at `n = 1` and the sharp `n ≥ 2` statement in [Formalization Notes](#formalization-notes).

## Headline Results

| Source Reference | Lean Declaration (`Papers.arxiv_2609_17280`) |
| --- | --- |
| Sec. 1.1 Lemma (1)–(4) | `stabilizer_dim_basics` (`stabDim_eq_finrank_stabLie`, `stabDim_eq_sub_orbitDim`, `stabDim_eq_of_areTensorIso`, `stabDim_le_of_degeneratesTo`) |
| Sec. 1.1 Definition (Concise) | `IsConcise`, `isConcise_iff_flattening_finrank` |
| Sec. 1.1 Concise subtensor remark | `exists_areTensorIso_zeroPadRectTensor_isConcise` |
| Sec. 1.1 Remark (`rem:padding`) | `stabDim_zeroPadTensor` |
| Sec. 1.1 Example (`ex:unit`) & direct sum | `stabDim_unitTensor`, `mem_stabilizerSubgroup_unitTensor_iff`, `stabDim_directSumTensor` |
| Sec. 1.1 Example (`ex:matmul`) | `sandwichHom`, `ker_sandwichHom`, `range_sandwichHom_eq_stabilizerSubgroup`, `stabDim_matMulTensor` |
| Sec. 1.1 Example (`ex:null-algebra`) | `isConcise_nullAlgebraTensor`, `isBinding_nullAlgebraTensor`, `stabDim_nullAlgebraTensor` |
| Sec. 1.1 Example (`ex:skew`) | `isConcise_skewTensor`, `not_isBinding_skewTensor`, `slThreeDiag_mem_stabilizerSubgroup`, `stabDim_skewTensor` |
| Sec. 1.2 Binding implies concise | `isConcise_of_isBinding` |
| Sec. 1.2 Theorem (`th:CGLV`) | `stabDim_le_of_isBinding`, `stabDim_eq_of_isBinding_iff` |
| Sec. 1.3 / Sec. 3 Theorem (`th:main`) | `stabDim_le_of_isConcise`, `stabDim_eq_sq_add_one_iff_of_isConcise` |
| Sec. 1.4 Theorem (`th:matrix-tuple`) | `tupleStabDim_le` |
| Sec. 1.5 Remark (`rem:conventions`) | `finrank_stabLie_quot_trivialSymmetry`, `slThreeStabDim_eq_sub`, `detImageDim_eq_two_or_three`, `detImageDim_skewTensor`, `detImageDim_nullAlgebraTensor`, `detImageDim_nullAlgebraTensor_one` |
| Sec. 2 Lemma (`lem:bounded-rank-one`) | `Matrix.exists_areSubspaceEquiv_le_compressionSubspace_of_rank_le_one` (`PaperLib`) |
| Sec. 2 Lemma (`lem:max-rank-at-least-2`) | `two_le_maxRank_of_isConcise` |
| Sec. 2 Lemma (`lem:bounded-rank-two`) | `Matrix.exists_areSubspaceEquiv_of_rank_le_two` (`PaperLib`) |
| Sec. 2 Lemma (`lem:max-rank-equals-2`) | `binding_or_iso_skewTensor_of_maxRank_two`, `binding_or_iso_skewTensor_of_maxRank_eq_two` |
| Sec. 3 / Sec. 5 Theorem (`th:stab-dim-max-rank` + Footnote 2) | `stabDim_le_of_maxRank_lt`, `stabDim_le_of_isConcise_maxRank` |
| Sec. 3 Corollary (`cor:n-squared`) | `stabDim_le_sq_of_two_lt_maxRank_lt` |
| Sec. 4 Lemma (`lemma: existance of good basis`) | `exists_goodBasis_action`, `exists_areTensorIso_isInGoodBasis` |
| Sec. 5 Theorem (`th:dim-stab-good-basis`) | `stabDim_le_of_isInGoodBasis` |
| Sec. 5 Lemma (`lem:aux`) | `profile_numerics_aux` |
| Sec. 6 Claims (`claim:1`, `claim:2`) | `finrank_range_filtrationMap_le`, `finrank_range_filtrationMap_zero_le_sub`, `finrank_range_filtrationMap_zero_le` |

## Module Structure

- `Papers/arxiv-2609.17280.lean`: Root export module.
- `Papers/arxiv-2609.17280/Defs.lean`: `CubeTensor`, `TensorGroup`, coordinate equivalence, `GL_n(ℂ)^3` action, orbits, Zariski degeneration, Hopf-algebra stabilizer Krull dimension `stabDim`, and `stabLie`.
- `Papers/arxiv-2609.17280/SliceDefs.lean`: Slices, `IsConcise`, `maxRank`, `IsBinding`, and explicit tensors (`unitTensor`, `zeroPadTensor`, `directSumTensor`, `matMulTensor`, `nullAlgebraTensor`, `skewTensor`).
- `Papers/arxiv-2609.17280/TupleDefs.lean`: Matrix-tuple group `GL_n(ℂ) × GL_n(ℂ)`, Hopf-algebra stabilizer dimension `tupleStabDim`, `tupleStabLie`, row/column profiles, `IsInGoodBasis`, and `tupleMaxRank`.
- `Papers/arxiv-2609.17280/AlgebraicGroup.lean`: Algebraic-group dimension identities (`dim 𝔤_T = dim G_T`, `dim G_T = 3 n^2 - dim G · T`, isomorphism invariance, and degeneration upper semi-continuity).
- `Papers/arxiv-2609.17280/Conventions.lean`: Rectangular concise subtensor reduction, zero-padding formula (`rem:padding`), and Section 1.5 `K`-quotient and `SL_n^3` conventions.
- `Papers/arxiv-2609.17280/Examples.lean`: Diagonal tensor (`ex:unit`), direct-sum additivity, null algebra tensor (`ex:null-algebra`), and skew-symmetric tensor (`ex:skew`).
- `Papers/arxiv-2609.17280/MatMulExample.lean`: Matrix multiplication tensor (`ex:matmul`) and de Groote's sandwiching characterization.
- `Papers/arxiv-2609.17280/Binding.lean`: Binding implies concise, strict semi-continuity for non-isomorphic degenerations, and `th:CGLV`.
- `Papers/arxiv-2609.17280/BoundedRank.lean`: Tensor consequences (`lem:max-rank-at-least-2` and `lem:max-rank-equals-2`) of the bounded-rank matrix subspace classifications.
- `Papers/arxiv-2609.17280/Profiles.lean`: Existence of a good basis (`lemma: existance of good basis`) and profile-numerics inequalities (`lem:aux`).
- `Papers/arxiv-2609.17280/Filtration.lean`: Third-factor reduction, filtration `F_k`, linear maps `θ_k`, and `claim:1`.
- `Papers/arxiv-2609.17280/FiltrationBounds.lean`: `claim:2`, matrix-tuple Lie bound, and good-basis Lie bound.
- `Papers/arxiv-2609.17280/MainTheorem.lean`: Assembly of `th:main`, `th:CGLV`, `th:matrix-tuple`, `th:dim-stab-good-basis`, `th:stab-dim-max-rank`, Footnote 2, `cor:n-squared`, and `stabDim` formulas for Section 1.1 examples.
- Reusable `PaperLib` modules:
  - `PaperLib/LinearAlgebra/Matrix/BoundedRankSubspace.lean`: Compression spaces, skew-symmetric 3×3 subspace, left-right subspace equivalence, and the bounded-rank-1 classification.
  - `PaperLib/LinearAlgebra/Matrix/BoundedRankTwo.lean`: Classification of matrix subspaces of bounded rank at most 2 over algebraically closed fields.

## Formalization Notes

### Section 1.5, Remark `rem:conventions` (2) (`main-stripped.tex:481`, `arXiv:2609.17280`)

- **Compiled statement**: Item (2) of Section 1.5 (`main-stripped.tex:481`) defines $\delta(T)$ as the dimension of the image of $G_T$ under $(\det, \det, \det) : G_T \to (\mathbb{C}^*)^3$, notes $\delta(T) \in \{2, 3\}$, and states: *"For instance, $\delta(\mathsf{D}) = 2$ while $\delta(\mathsf{N}_n) = 3$."*
- **Issue**: Under the paper's standing convention $n \in \mathbb{N}$ with $n \ge 1$ (explicitly used at $n = 1$ in the proof of Theorem 1.10, `main-stripped.tex:569`, and in Example `ex:null-algebra`, `main-stripped.tex:347`), the equality $\delta(\mathsf{N}_n) = 3$ fails at $n = 1$. For $n = 1$, $\mathsf{N}_1 = e_1 \otimes e_1 \otimes e_1 \in \mathbb{C}^1 \otimes \mathbb{C}^1 \otimes \mathbb{C}^1$, whose stabilizer is the two-dimensional trivial-symmetry subgroup $K = \{(\lambda, \mu, \nu) \in (\mathbb{C}^*)^3 : \lambda \mu \nu = 1\}$, so $\delta(\mathsf{N}_1) = 2 \neq 3$.
- **Formalized counterexample (standard Lean axioms)**: `Papers.arxiv_2609_17280.detImageDim_nullAlgebraTensor_one` proves `detImageDim (nullAlgebraTensor 1) = 2` (with `nullAlgebraTensor 1` concise and binding by `isConcise_nullAlgebraTensor` and `isBinding_nullAlgebraTensor`).
- **Sharp repair**: Requiring $n \ge 2$ makes the assertion exact. `Papers.arxiv_2609_17280.detImageDim_nullAlgebraTensor` proves that `detImageDim (nullAlgebraTensor n) = 3` for all `2 ≤ n`. No downstream theorem in the paper is affected (the example is used only to show $\delta(T)$ is non-constant, which already holds by comparing $\delta(\mathsf{D}) = 2$ with $\delta(\mathsf{N}_n) = 3$ for any $n \ge 2$).
