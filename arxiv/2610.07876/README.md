# A Very Short Proof of the Subgaussian Convex-Order Comparison Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Antoine Song** and **Michel Talagrand**, *"A very short proof of the subgaussian convex-order comparison theorem"* (`arXiv:2610.07876v1`).

## Source & Attribution

- **Title**: *A very short proof of the subgaussian convex-order comparison theorem*
- **Authors**: Antoine Song, Michel Talagrand
- **Copyright**: Copyright © 2026 Antoine Song, Michel Talagrand (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2610.07876 (`arXiv:2610.07876v1`, 2026-10-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files in `Papers/arxiv-2610.07876/` together with `Papers/arxiv-2610.07876.lean`, and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2610.07876v1`, translating its definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in `arXiv:2610.07876v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars, no conditional conjecture hypotheses, and no omitted arguments:

1. **Directional sub-Gaussian random vectors and centering**: Characterizes `ProbabilityTheory.IsSubgaussianVec X 1 μ` on `EuclideanSpace ℝ (Fin N)` (and general finite-dimensional real inner product Borel spaces `E`) by the directional exponential-moment bound $\mathbb{E}[\exp\langle a, X\rangle] \le \mathbb{E}[\exp\langle a, G\rangle] = \exp(\|a\|^2 / 2)$, proves automatic measurability, square-integrability, and zero mean $\mathbb{E}[X] = 0$, establishes $M$-fold i.i.d. product stability for sub-Gaussian and standard Gaussian random vectors, and proves that for any convex $\varphi : E \to \mathbb{R}$ and integrable $Y$, `Integrable (φ ∘ Y)` is equivalent to finiteness of the positive-part expectation $\int^- \mathrm{ofReal}(\varphi(Y)) < \infty$.
2. **Seminorm comparison and convex-set dilation (Lemma 0.2)**: Proves Borell's Gaussian seminorm expectation bound ($\mathbb{P}(p(G) \le 1) \ge 3/4 \implies \mathbb{E}[p(G)] \le 8$) and Talagrand's dimension-free sub-Gaussian seminorm comparison ($\mathbb{E}[p(X)] \le L_{\mathrm{semi}} \mathbb{E}[p(G)]$) via the Fernique–Talagrand majorizing measure theorem and sub-Gaussian generic chaining, then deduces the measurability-free convex-set dilation comparison $\mathbb{P}(G \in C) \ge 7/8 \implies \mathbb{P}(X \in L C) \ge 1/2$ for every convex set $C \subseteq \mathbb{R}^N$.
3. **Subgaussian convex-order comparison (Theorem 0.1)**: Formalizes Song and Talagrand's $M$-fold i.i.d. tensor-power and law-of-large-numbers argument for maxima of finitely many continuous affine functions, lifts to arbitrary convex functions $\varphi : \mathbb{R}^N \to \mathbb{R}$ with $\mathbb{E}[\varphi(G)] < \infty$ by countable affine approximation and monotone convergence (establishing both integrability of $\varphi(L^{-1} X)$ and $\mathbb{E}[\varphi(L^{-1} X)] \le \mathbb{E}[\varphi(G)]$), connects the result to `ProbabilityTheory.ConvexOrder` and `ProbabilityTheory.IsConvexOrderLe`, and provides a simultaneous two-dimensional Rademacher witness together with an uncentered sharpness counterexample.

## Module Structure & Source Mapping

| Module | Source Location (`subgaussian_comparison.tex`) | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_07876/SubgaussianVector.lean` | Lines 115–117, 122, 156–158 (standing definitions, centering, i.i.d. product stability, convex expectation finiteness) | `Papers.arxiv_2610_07876.isSubgaussianVec_one_iff_exp_inner_le`, `Papers.arxiv_2610_07876.HasLaw.integral_exp_inner_stdGaussian`, `Papers.arxiv_2610_07876.isSubgaussianVec_one_iff_le_stdGaussian`, `Papers.arxiv_2610_07876.IsSubgaussianVec.integral_eq_zero_of_finiteDimensional`, `Papers.arxiv_2610_07876.IsSubgaussianVec.iidEuclideanVec`, `Papers.arxiv_2610_07876.HasLaw.iidEuclideanVec_stdGaussian`, `Papers.arxiv_2610_07876.integrable_comp_iff_lintegral_ofReal_lt_top_of_convexOn` |
| `Papers/arxiv_2610_07876/ConvexSetLemma.lean` | Lines 126, 145–150 (Lemma 0.2, Borell seminorm bound, Talagrand seminorm comparison) | `Papers.arxiv_2610_07876.subgaussianComparisonConst`, `Papers.arxiv_2610_07876.integral_seminorm_le_subgaussianSeminormConst_mul_stdGaussian`, `Papers.arxiv_2610_07876.exists_universal_const_seminorm_comparison`, `Papers.arxiv_2610_07876.integral_seminorm_stdGaussian_le_borellSeminormConst`, `Papers.arxiv_2610_07876.prob_mem_smul_convex_ge_half`, `Papers.arxiv_2610_07876.exists_universal_const_prob_mem_smul_convex_ge_half` |
| `Papers/arxiv_2610_07876/ComparisonTheorem.lean` | Lines 111, 121–124, 155–161 (Theorem 0.1, tensor-power LLN proof, convex stochastic order, witnesses) | `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison`, `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison_same_space`, `Papers.arxiv_2610_07876.integral_convex_inv_smul_le_stdGaussian`, `Papers.arxiv_2610_07876.convexOrder_map_inv_smul_stdGaussian`, `Papers.arxiv_2610_07876.isConvexOrderLe_map_inv_smul_stdGaussian`, `Papers.arxiv_2610_07876.exists_rademacher_subgaussian_comparison_witness`, `Papers.arxiv_2610_07876.exists_not_integral_convex_inv_smul_le_stdGaussian_of_uncentered` |
| `Papers/arxiv_2610_07876.lean` | Full paper (`arXiv:2610.07876v1`) | Top-level paper umbrella re-exporting all modules |
