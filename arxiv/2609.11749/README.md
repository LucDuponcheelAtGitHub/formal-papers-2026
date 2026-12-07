# Sparsity Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Sparsity Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty* (`arXiv:2609.11749`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sparsity Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty*
- **Author(s)**: Deniz Akkaya, Emre Can Yayla, Buse Şen, Mustafa Ç. Pınar
- **Copyright**: Copyright © 2026 Deniz Akkaya, Emre Can Yayla, Buse Şen, Mustafa Ç. Pınar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11749 (`arXiv:2609.11749v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all mathematical definitions, assumptions, lemmas, propositions, theorems, and algorithmic correctness statements** in Sections 2–5 of `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Section 2 (Problem Definition & Ellipsoidal Counterparts)**: subvector/submatrix/zero-padding operators, coordinate support, $\ell_0$/$\ell_1$/$D$-norms, and deterministic robust counterpart equivalences for the semi-infinite risk-minimization and return-maximization problems.
- **Section 3 (Analysis of $(\mathcal{P}^1)$)**: Rayleigh-quotient spectral bounds, Assumptions 1–2, Fenchel quadratic duality, subproblem Sharpe-ratio monotonicity, unique subproblem minimizers $\xi(\omega)$ and Lagrange multipliers, local minimizer neighborhood stability and support characterization, global variance and $\ell_\infty$ upper bounds, componentwise nonzero lower bounds, coercivity, lower semicontinuity, existence of global minimizers, penalty thresholds $\beta_k$, and the $2^N - 1$ local minimizer count bound.
- **Section 4 (Analysis of $(\mathcal{P}^2)$)**: Assumption 3 ruling out the zero portfolio, unique subproblem minimizers $\pi(\omega)$ and Lagrange multipliers, local minimizer neighborhood stability and support characterization, active variance budget and $\ell_\infty$ bounds, componentwise nonzero lower bounds, compactness, lower semicontinuity, existence of global minimizers, penalty thresholds $\beta_k$, and the $2^N - 1$ nonzero local minimizer count bound.
- **Section 5 (Branch-and-Bound Algorithm)**: node state $(x, \mathrm{lb}, \mathrm{ub}, P, S)$, warm-start deficit and candidate elimination, Lagrangian-gradient and variance-to-return branching rules, left/right child transitions, the right-subtree pruning theorem and exponential support count $2^{|P^R|} - 1$ for both $(\mathcal{P}^1)$ and $(\mathcal{P}^2)$, Algorithm 1 upper-bound and support-partition soundness, plus a concrete non-degenerate 3-asset correlated market witness jointly satisfying Assumptions 1, 2, and 3.
- **Out of mathematical theorem scope**: Section 6 reports empirical CPU-time/Gurobi benchmarking tables (`tab:datasets`, `tab:results1`, `tab:results2`) and out-of-sample financial backtests (`tab:oos`) on market datasets; these empirical benchmarks are outside the mathematical theorem inventory.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_11749.Formulation` | Section 2, Remark 1 | `subvec`, `submat`, `zeroPad`, `support`, `l0Norm`, `matNorm`, `uncertaintySet`, `feasibleSetP1`, `feasibleSetP2`, `objP1`, `objP2`, `robust_constraint_iff_deterministic` |
| `Papers.arxiv_2609_11749.SpectralAndAssumptions` | Section 2 (`s_N(D)`), Section 3 (Assumptions 1–2, Lemma 1, Remarks 2–3) | `minSingVal`, `spectralNorm`, `TargetWealthAssumption`, `FeasibilityAssumption`, `sharpeRatio`, `subproblemSharpeRatio`, `fenchel_quad_max`, `min_subproblemSharpeRatio_eq` |
| `Papers.arxiv_2609_11749.RiskMinimizationSubproblem` | Sections 3.1–3.2 (Propositions 1–4, Lemmas 2–3, Remark 5) | `xiSubproblem`, `xiPadded`, `xiSubproblem_isUniqueMin`, `xiSubproblem_lagrange_multiplier`, `subproblemP1_equiv`, `rhoP1`, `local_off_support_obj_ge_P1`, `xiPadded_isLocalMinOn`, `localMin_eq_xiPadded_support` |
| `Papers.arxiv_2609_11749.RiskMinimizationGlobal` | Section 3.3 (Propositions 5–6, Lemma 4, Theorems 1–2, Remark 7) | `IsGlobalMinP1`, `etaP1`, `globalMin_linfty_bound_P1`, `rhoEntryP1`, `globalMin_component_lower_bound_P1`, `globalMin_component_lower_bound_P1_singleton`, `objP1_coercive`, `exists_globalMin_P1`, `exists_penalty_threshold_P1`, `card_localMins_le_P1` |
| `Papers.arxiv_2609_11749.ReturnMaximizationSubproblem` | Sections 4, 4.1–4.2 (Assumption 3, Propositions 7–10, Lemma 5, Remarks 8–10) | `ReturnMaxRiskAssumption`, `exists_neg_objP2`, `piSubproblem`, `piPadded`, `piSubproblem_isUniqueMin`, `piSubproblem_lagrange_multiplier`, `subproblemP2_equiv`, `rhoP2`, `piPadded_isLocalMin_P2`, `nonzero_localMin_eq_piPadded_support` |
| `Papers.arxiv_2609_11749.ReturnMaximizationGlobal` | Section 4.3 (Lemma 6, Theorems 3–4, Remark 11 and line 731) | `IsGlobalMinP2`, `globalMin_matNorm_eq_P2`, `globalMin_linfty_bound_P2`, `globalMin_component_lower_bound_P2`, `isCompact_feasibleSetP2`, `objP2_lowerSemicontinuous`, `exists_globalMin_P2`, `exists_penalty_threshold_P2`, `card_nonzero_localMins_le_P2` |
| `Papers.arxiv_2609_11749.BranchAndBound` | Sections 5.1–5.3 (Proposition 11) | `BnBNode`, `warmStartDeficit`, `lagrangianGradEntry`, `varianceToReturnRatio`, `right_node_pruning_P1`, `card_pruned_supports_eq`, `right_node_pruning_P2`, `leftChildP1_ub_sound`, `branching_partition_supports` |
| `Papers.arxiv_2609_11749.BranchAndBoundAlgorithm` | Section 5.4 (Algorithm 1, 3-asset market witness) | `warmStartElimSet`, `selectBranchIndex`, `NodeBoundInvariant`, `BnBState`, `bnbRun`, `bnbRun_terminates`, `bnbRun_eps_optimal`, `witnessCov_posDef`, `witness_joint_assumptions` |
| `Papers.arxiv_2609_11749` | Umbrella | Re-exports all eight modules |
