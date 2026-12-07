# Vanishing Moment Dilations and Applications to Balanced and Graph Frames (`arXiv:2610.11043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Deguang Han, Shankhadeep Mondal, Kai Liu, Omar Nour, *"Vanishing Moment Dilations and Applications to Balanced and Graph Frames"*, `arXiv:2610.11043` (`main.tex`).

### 1. Complex Conjugation in the Matrix-Vector Definition of Vanishing `A`-Moments

- **Location**: `main.tex`, Section 2, Definition 2.1 (lines 203–206), compared with lines 210, 234, 620, and 663 in `arXiv:2610.11043`.
- **Issue**: With the paper's inner-product convention $\Theta_F(f) = (\langle f, f_1 \rangle, \dots, \langle f, f_N \rangle)^t$ (conjugate-linear in the second argument), Definition 2.1 defines a sequence $\{g_j\}_{j=1}^N$ over $\mathbb{C}$ to have vanishing $A$-moment if
  $$A \left[ \langle f, g_1 \rangle, \dots, \langle f, g_N \rangle \right]^t = 0 \quad \forall f \in \mathcal{H}_n,$$
  whereas subsequent equations in Sections 2 and 3 (e.g., lines 210, 234, 620, and 663) write the equivalent condition as
  $$\sum_{j=1}^N a_{ij} g_j = 0, \quad i = 1, \dots, k.$$
  For $\mathbb{F} = \mathbb{C}$ and a matrix $A = (a_{ij})$ with non-real entries,
  $$\sum_{j=1}^N a_{ij} \langle f, g_j \rangle = \left\langle f, \sum_{j=1}^N \overline{a_{ij}}\, g_j \right\rangle,$$
  so the literal matrix-vector equation in Definition 2.1 is equivalent to $\sum_{j=1}^N \overline{a_{ij}}\, g_j = 0$ ($\overline{A}\,G = 0$) rather than $\sum_{j=1}^N a_{ij} g_j = 0$ ($A\,G = 0$).
- **Counterexample**: Take $N = 2$, $\mathcal{H}_1 = \mathbb{C}$, $g = (1, i)$, and $A = \begin{pmatrix} i & 1 \end{pmatrix} \in \mathbb{C}^{1 \times 2}$. Then $g$ is a tight frame for $\mathbb{C}$ with frame bounds $A_{\mathrm{frame}} = B_{\mathrm{frame}} = 2$, and for every $f \in \mathbb{C}$,
  $$i \langle f, 1 \rangle + 1 \langle f, i \rangle = i f + 1 (-i f) = 0,$$
  so $A[\langle f, g_1 \rangle, \langle f, g_2 \rangle]^t = 0$ holds identically, whereas $i \cdot 1 + 1 \cdot i = 2i \neq 0$. Formalized in [`Papers.arxiv_2610_11043.hasVanishingAMomentLiteral_complex_counterexample`](Papers/arxiv_2610_11043/DualFrames.lean).
- **Resolution**: We formalize the intended linear relation $\sum_{j=1}^N a_{ij} g_j = 0$ as `HasVanishingAMoment` and the literal matrix-vector equation $A[\langle f, g_j \rangle]_{j}^t = 0$ as `HasVanishingAMomentLiteral`, proving their exact relationship via entrywise complex conjugation (`hasVanishingAMomentLiteral_iff_conj`) and their coincidence whenever $A$ has real entries (`hasVanishingAMomentLiteral_iff_hasVanishingAMoment_of_isReal`).

### 2. Explicit Side-Condition Clarifications

Several results in the source preprint implicitly assume non-degenerate index sets, nontrivial ambient spaces, or the standing frame/spanning convention. In Lean 4 these side conditions are stated explicitly:

- **Nontrivial ambient space (`[Nontrivial E]`, i.e., $n = \dim \mathcal{H}_n \ge 1$)**:
  - *Section 2 (Infinitude of dual frames)*: When $E = \{0\}$ ($n = 0$), there is only one sequence $\iota \to E$, so even for $N > 0$ there is a unique dual frame. Both `infinite_dualFrames_of_card_gt_finrank` and `IsFrame.infinite_dualFrames` in `DualFrames.lean` therefore include `[Nontrivial E]`.
  - *Proposition 3.3*: `exists_vanishingAMoment_matrix` and `isErasureRobust_iff_isFullSpark_of_hasVanishingAMoment` in `VanishingMomentDilations.lean` include `[Nontrivial E]` so that $r = N - \dim E < N$ holds, matching the paper's $n$-dimensional Hilbert space convention ($n \ge 1$) and ensuring `Matrix.IsFullSpark` is non-degenerate.
- **Nonempty index set (`[Nonempty ι]`, i.e., $N \ge 1$)**:
  - *Proposition 4.9*: The empty family `Fin 0 → {0}` in the zero-dimensional space vacuously satisfies the balanced, linearly connected, and off-diagonal inner-product hypotheses while having $N = 0 \neq 0 + 1$. Accordingly, `card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem` in `GraphFrames.lean` explicitly assumes `[Nonempty ι]`. (Similarly, in Lemma 4.8, `IsGraphFrame.preconnected_associatedGraph` requires no nonemptiness assumption, while `IsGraphFrame.connected_associatedGraph` assumes `[Nonempty ι]` as required by Mathlib's `SimpleGraph.Connected`.)
- **Standing spanning hypothesis in Theorem 4.10**:
  - In `main.tex`, Theorem 4.10 states that a sequence $F = \{f_i\}_{i=1}^N$ in $\mathcal{H}_n$ admits a unique partition into linearly connected subsequences whose spans decompose $\mathcal{H}_n$ as a direct sum, implicitly relying on the standing assumption from the preceding paragraph that $F$ is a frame (i.e., spans $\mathcal{H}_n$). In `LinearConnectedDecomp.lean`, `existsUnique_linearlyConnectedDecomp` proves the unique `Finpartition` decomposition of $\operatorname{span}(F)$ for an arbitrary finite sequence (placing any zero vectors in singleton parts), while `existsUnique_linearlyConnectedDecomp_of_span_eq_top`, `IsFrame.existsUnique_linearlyConnectedDecomp`, and `IsFrame.sum_finrank_linearlyConnectedDecomp` derive the full direct-sum decomposition of $E$ under the explicit spanning/frame hypothesis.

## Source & Attribution

- **Title**: *Vanishing Moment Dilations and Applications to Balanced and Graph Frames*
- **Author(s)**: Deguang Han, Shankhadeep Mondal, Kai Liu, Omar Nour
- **Copyright**: Copyright © 2026 Deguang Han, Shankhadeep Mondal, Kai Liu, Omar Nour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11043 (`arXiv:2610.11043v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, and worked example in `arXiv:2610.11043`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Module Map

- [`Papers/arxiv_2610_11043.lean`](Papers/arxiv_2610_11043/): root export module importing all eight submodules below.
- [`DualFrames.lean`](Papers/arxiv_2610_11043/DualFrames.lean): Section 2 preliminaries (`IsNormalized`, `IsDualFrame`, canonical dual perturbation parametrization `isDualFrame_iff_canonicalDual_add`, infinitude of dual frames `infinite_dualFrames_of_card_gt_finrank`, `HasVanishingAMoment`, `HasVanishingAMomentLiteral`, `HasVanishingAMomentDilation`, `AreEquivalentFrames`, `areEquivalentFrames_iff_ker_synthesisMap_eq`, and algebraic kernel-factorization / polynomial non-vanishing helpers).
- [`TotalNonsingularity.lean`](Papers/arxiv_2610_11043/TotalNonsingularity.lean): total nonsingularity (`IsTotallyNonsingular`), bridges from total positivity (`isTotallyNonsingular_of_isTotallyPositive`) and to full spark (`IsTotallyNonsingular.isFullSpark`), total positivity and total nonsingularity of rectangular Vandermonde matrices (`vandermondeRect`, `isTotallyPositive_vandermondeRect`, `isTotallyNonsingular_vandermondeRect`), and full-spark / `m`-erasure-robust frames (`IsFullSparkFrame`, `IsErasureRobust`).
- [`ErasureRecovery.lean`](Papers/arxiv_2610_11043/ErasureRecovery.lean):
  - **Subsection 2.1 (Exact Recovery)**: submatrix/subvector restrictions (`colSubmatrix`, `erasedSubvec`, `survivingSubvec`), exact recovery via full-column-rank and square-invertible submatrices, uniform recovery for totally nonsingular matrices, explicit 1- and 2-erasure formulas (`single_erasure_recovery`, `two_erasure_recovery`), rectangular Vandermonde recovery and Lagrange interpolation inverse (`vandermondeRect_submatrix_inv_apply`, `vandermonde_erasure_recovery_lagrange`), and **Example 2.3** (`example21_erasure_zero_two_four`, `example21_uniform_erasure_recovery`).
  - **Subsection 2.2 (Approximation)**: Restricted Isometry Property (`HasRIP` and equivalence `hasRIP_real_iff_isRestrictedIsometry` with `Matrix.IsRestrictedIsometry`), erasure and surviving operators (`erasureOp`, `survivingOp`), operator-norm characterizations (`hasRIP_iff_forall_opNorm_le`), non-erased data reformulation (`mul_erasureDiagMatrix_mulVec_analysisMap`), iterative approximations (`approxIterMat`, `approxSignal`), and exponential convergence (`norm_sub_approxSignal_le`).
- [`VanishingMomentDilations.lean`](Papers/arxiv_2610_11043/VanishingMomentDilations.lean):
  - Linear dependence preorder (`DepLe`, `depLe_iff_exists_linearMap`).
  - **Theorem 3.1**: five-way characterization of vanishing `A`-moment dilations (`vanishingAMomentDilation_tfae`).
  - **Proposition 3.3**: existence of full-row-rank `(N - dim E) × N` vanishing-moment relation matrices and characterization of `(N - dim E)`-erasure robustness (`exists_vanishingAMoment_matrix`, `isErasureRobust_iff_isFullSpark_of_hasVanishingAMoment`).
  - **Theorem 3.5**: existence of a `k`-erasure-robust dual frame for any frame of length `N = dim E + k` (`exists_dualFrame_isErasureRobust`).
  - **Theorem 3.8 & Algorithm 3.4**: characterization of `m`-erasure robustness via totally nonsingular relation matrices (`isErasureRobust_iff_exists_isTotallyNonsingular`) and deterministic Vandermonde left-multiplication (`exists_vandermonde_mul_isTotallyNonsingular`).
  - **Examples 3.2, 3.7, 3.9, and 3.10**: explicit Euclidean-space witnesses (`ex32Frame`, `ex37Frame`, `ex39Frame`, `ex310Frame`).
- [`LinearConnectedness.lean`](Papers/arxiv_2610_11043/LinearConnectedness.lean): linear connectedness of finite vector families (`IsLinearlyConnected`), pairwise circuit connectedness (`LinearlyConnectedRel`), and their equivalence for nonzero vector families (`isLinearlyConnected_iff_forall_linearlyConnectedRel`).
- [`LinearConnectedDecomp.lean`](Papers/arxiv_2610_11043/LinearConnectedDecomp.lean): **Theorem 4.10** canonical linearly connected `Finpartition` decomposition (`linearlyConnectedDecomp`, `existsUnique_linearlyConnectedDecomp`, `existsUnique_linearlyConnectedDecomp_of_span_eq_top`, `IsFrame.existsUnique_linearlyConnectedDecomp`, `IsFrame.sum_finrank_linearlyConnectedDecomp`) and concrete multi-component witness (`twoCompBalancedFrame`).
- [`HigherVanishingMoments.lean`](Papers/arxiv_2610_11043/HigherVanishingMoments.lean):
  - `k`-vanishing moments (`HasKVanishingMoments`), moment vectors `momentVec`, and the `k`-dimensional moment subspace `momentSpan` (`finrank_momentSpan`).
  - **Proposition 4.1 & Remark 4.2**: existence and redundancy bound `k ≤ N - dim E` for dual frames with `k`-vanishing moments (`exists_isDualFrame_hasKVanishingMoments_iff`, `le_sub_finrank_of_exists_isDualFrame_hasKVanishingMoments`, `hasKVanishingMoments_iff_momentSpan_le_ker`).
  - **Propositions 4.3, 4.4, and 4.5**: polynomial cancellation characterization (`hasKVanishingMoments_iff_forall_polynomial_degree_lt`), Vandermonde-kernel factorization (`hasKVanishingMoments_iff_exists_factorization`), moment analysis range inclusion (`range_analysisMap_momentFamily_le`), and Example 4.6 (`example46Frame`, `example46Dual`).
- [`GraphFrames.lean`](Papers/arxiv_2610_11043/GraphFrames.lean):
  - Balanced frames (`IsBalancedFrame`), graph frames (`IsGraphFrame`), associated simple graph (`associatedGraph`), and Example 4.7 (`example47Frame`, `not_isGraphFrame_example47Frame`).
  - **Lemma 4.8**: connectivity of the associated graph for a linearly connected graph frame (`IsGraphFrame.connected_associatedGraph`).
  - **Proposition 4.9**: realization of linearly connected balanced frames with off-diagonal inner products in `{-1, 0}` as graph frames with `N = n + 1` (`isGraphFrame_of_isBalancedFrame_of_inner_mem`, `card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem`).
  - **Theorem 4.11 & Example 4.12**: componentwise excess-one characterization `N_j = d_j + 1` for equivalence of a balanced frame to a graph frame (`exists_sameSpace_equivalent_graphFrame_iff`, `exists_equivalent_graphFrame_iff`, `exists_equivalent_graphFrame_twoCompBalancedFrame`).

## Scope

- Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 1 (Introduction) and Section 5 (Conclusion and Future Directions) contain narrative background and open future directions rather than numbered mathematical statements.
- A minor complex-conjugation discrepancy in Section 2's matrix-vector definition of vanishing `A`-moments over `ℂ`, together with explicit side-condition clarifications (`[Nontrivial E]`, `[Nonempty ι]`, and the standing spanning hypothesis in Theorem 4.10), is documented in `## Formalization Notes`.
