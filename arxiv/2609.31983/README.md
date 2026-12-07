# Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix (`arXiv:2609.31983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Class-proportion weighting in Theorem 4 (Section 4.1, line 225)**:
   - **Compiled source statement**: In `main.tex` (`arXiv:2609.31983v1`, line 225), Theorem 4 defines `G' ∈ ℝ^{C × p}` to have `c`-th row `g'_c` (without class-proportion weights) and states
     `σ_min(Uᵀ U')^2 ≥ 1 - ‖Σ_bulk(θ)‖_2 / (4 σ_C(G')^2)`.
   - **Note**: In Appendix E (`main.tex`, lines 451–467), the proof defines the matrix whose `c`-th column/row is weighted by `√(n_c / n) g'_c(θ)` so that `∑_{c=1}^C (n_c / n) (qᵀ g'_c)^2 ≤ (1/4) qᵀ Σ q`. Without the class-proportion weights `√(n_c / n)`, the main-text inequality fails when class sample counts `n_c` are imbalanced.
   - **Counterexample (`Papers.arxiv_2609_31983.thm_g_subspace_diff_unweighted_counterexample` in `Papers/arxiv_2609_31983/Errata.lean`)**: For `C = 2`, `p = 3`, `n = 20` with class counts `n_0 = 2`, `n_1 = 18`, softmax probabilities `p_{i,c} = softmax(z_i)_c`, and cross-entropy gradients `ĝ_i = J_iᵀ(p_i - e_{y_i})` yielding `ĝ_0 = (0, 0, 1)`, `ĝ_1 = (0, 1, 0)`, and `ĝ_i = (1, 0, 0)` for `2 ≤ i < 20`:
     - `‖Σ_bulk‖_2 = 1 / 20`,
     - `σ_2(G')^2 = 5 / 32`, giving `1 - ‖Σ_bulk‖_2 / (4 σ_2(G')^2) = 23 / 25 = 0.92`,
     - whereas `σ_min(Uᵀ U')^2 = 4 / 5 = 0.80 < 23 / 25`.
   - **Formalization**: `Papers.arxiv_2609_31983.thm_g_subspace_diff` (`Papers/arxiv_2609_31983/CrossClassAlignment.lean`) proves the exact class-weighted bound `1 - ‖Σ_bulk‖_2 / (4 σ_C(G̃)^2) ≤ σ_min(Uᵀ U')^2` where the `c`-th row of `G̃` is `√(n_c / n) g'_c` (giving `1 / 5 ≤ 4 / 5` on the counterexample), and `Papers.arxiv_2609_31983.thm_g_subspace_diff_minWeight` states the corresponding bound on unweighted `G'` with denominator `4 w_min σ_C(G')^2` where `w_min = min_c (n_c / n)`.

## Source & Attribution

- **Title**: *Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
- **Author(s)**: Fangshuo Liao, Anastasios Kyrillidis
- **Copyright**: Copyright © 2026 Fangshuo Liao, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31983 (`arXiv:2609.31983v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, lemmas, and theorems of Fangshuo Liao and Anastasios Kyrillidis, *Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix* (`arXiv:2609.31983v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Subspace overlap and instability metrics (Section 2, Equations 1–3)**: equivalence between the trace-cosine overlap, Frobenius inner-product norm `(1 / K) ‖U_Kᵀ U_K'‖_F^2`, and projector difference `1 - (1 / (2K)) ‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2`; unconditional Frobenius Davis–Kahan bound `‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2 ≤ (8 / δ^2) ‖H - H'‖_F^2` and Fréchet-derivative Lipschitz overlap lower bound; and the step-normalized instability metric with its `‖θ - θ'‖_2⁻¹` upper bound.
- **Cross-entropy Fisher identity and gradient covariance decomposition (Sections 2–3.1, Equations 4–6)**: softmax and cross-entropy logit derivatives, second-derivative chain-rule Hessian decomposition `H(θ) = N(θ) + S(θ)` for twice-differentiable logit maps, equality `N(θ) = F(θ)` between the Gauss–Newton matrix and the Fisher information matrix, empirical Fisher identity `Σ(θ) = F̃(θ) - g(θ)g(θ)ᵀ`, between-class / within-class orthogonal decomposition `Σ(θ) = Σ_top(θ) + Σ_bulk(θ)`, uncentered second-moment decomposition `∑_c (n_c / n) g_c g_cᵀ = Σ_top + g gᵀ`, and exact rank-`(C - 1)` span characterization `range(Σ_top) = span{g_c - g}_{c=1}^C = span{g_c - g}_{c=1}^{C-1}`.
- **Gradient-flow subspace dynamics (Section 3.2 & Appendix B, Equations 7–8, Theorem 1)**: exact time derivative `Ṗ(t) = X(t) + X(t)ᵀ` of the orthogonal projector `P(G) = Gᵀ(G Gᵀ)⁻¹G` and the gradient-flow Frobenius-norm bound on `‖Ṗ(t)‖_F^2` in terms of `σ_min(G(t))` and bulk-projected Hessian-gradient norms.
- **Matrix Cauchy–Schwarz and bulk-subspace Hessian projection bounds (Section 3.2 & Appendices C, F, Lemma 1, Theorem 2)**: operator-norm Cauchy–Schwarz inequality `‖Qᵀ M P‖_2^2 ≤ ‖Qᵀ M Q‖_2 ‖Pᵀ M P‖_2` for positive semidefinite `M`, and operator-norm bounds on `(I - P)H` and `(I - P)H_c` from the bulk restriction `‖(I - P)H(I - P)‖_2 ≤ ε` and lower eigenvalue bound `λ_min(H_c) ≥ -ν`.
- **Cross-class gradient aggregation and subspace alignment (Section 4.1 & Appendices D, E, F, Equation 9, Lemma 2, Theorems 3–4)**: reduction of the nested cross-class gradients `g̃_c` to `-(ω_c C)⁻¹ g'_c`, equality of `range(Ĝ) = span{g̃_1, ..., g̃_C} = span{g'_1, ..., g'_C}`, variance-weighted inner-product bound `(qᵀ(g'_c - p̄_c g_c))^2 ≤ (1/4) qᵀ Σ_c q`, and the subspace alignment bound `σ_min(Uᵀ U')^2 ≥ 1 - ‖Σ_bulk‖_2 / (4 σ_C(G̃)^2)` (together with its minimum-class-weight corollary on unweighted `G'`).

Empirical training curves and experimental hyperparameters on MNIST and CIFAR-10 (Section 2, Section 3, Section 4.2, and Appendix A) are numerical benchmarks and are outside the theorem scope.

## Module Map

- `Papers/arxiv_2609_31983.lean`: Root export module importing all formalization leaves.
- `Papers/arxiv_2609_31983/SubspaceMetrics.lean`: Equations 1–3 (`subspaceOverlap`, `davis_kahan_proj_diff_sq_le`, `subspaceOverlap_ge_of_hessian_fderiv_bound`, `subspaceInstability`, and norm identities).
- `Papers/arxiv_2609_31983/CrossEntropyFisher.lean`: Cross-entropy derivatives, Equations 4–6 (`hessian_eq_gaussNewton_add_residual`, `hessianGaussNewtonTerm_eq_fisherInformationMatrix`), and between/within-class gradient covariance decomposition.
- `Papers/arxiv_2609_31983/SubspaceDynamics.lean`: Equations 7–8, projector derivative `hasDerivAt_rowSpaceProj`, and Theorem 1 (`thm_subspace_change`).
- `Papers/arxiv_2609_31983/HessianBulkProjection.lean`: Lemma 1 (`matrix_cauchy_schwarz`) and Theorem 2 (`thm_hessian_proj`).
- `Papers/arxiv_2609_31983/CrossClassAlignment.lean`: Equation 9, Theorem 3 (`thm_simplify_g_prime`), Lemma 2 (`lem_q_inner_diff`), and Theorem 4 (`thm_g_subspace_diff`, `thm_g_subspace_diff_minWeight`).
- `Papers/arxiv_2609_31983/Errata.lean`: Concrete imbalanced cross-entropy counterexample to the unweighted display of Theorem 4 and full 4-theorem quadratic cross-entropy witness (`intended_domain_all_theorems_witness`).
- [Formalization Notes](#formalization-notes): Formalization note on the class-proportion weighting in Theorem 4.
