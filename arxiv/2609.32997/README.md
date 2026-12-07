# A Riemannian Inertial Adaptive Gradient Method with Momentum Restart

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the optimization theory from *A Riemannian Inertial Adaptive Gradient Method with Momentum Restart* (`arXiv:2609.32997`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

* **Title**: A Riemannian Inertial Adaptive Gradient Method with Momentum Restart
* **Authors**: Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane
* **Copyright**: Copyright © 2026 Lateef O. Jolaoso, Professer V. Ndlovu, and Maggie Aphane (retained under CC BY 4.0)
* **Source**: [arXiv:2609.32997v1](https://arxiv.org/abs/2609.32997) (staged `RIAG-R_Main_paper.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is" basis without warranties or representations of any kind (see Section 5 of CC BY 4.0).
* **Modifications / Adaptation Notice**: This directory and the companion reusable Riemannian gradient modules constitute an AI-generated Lean 4 formalization adapted from the definitions, lemmas, propositions, and theorems of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, proposition, and remark in Sections 2 and 3 of `RIAG-R_Main_paper.tex` (`arXiv:2609.32997`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 2 (Riemannian geometry preliminaries and Young's inequalities)**: intrinsic complete Riemannian manifolds, minimizing-geodesic logarithms (`Optimization.riemannianMinLog`), $L$-Lipschitz Riemannian gradients (`Optimization.HasRiemannianLipschitzGrad`), parallel-transport propagation along arbitrary radial geodesics, the Riemannian Descent Lemma (`Optimization.riemannianDescent_le`), and Young's inequalities (`Papers.arxiv_2609_32997.young_scalar_le`, `young_half_add_sq`, `young_add_sq_le`).
* **Section 3.1 (RIAG-R algorithm and safeguards)**: adaptive inertial weight `riagRMuBar`, gradient-alignment momentum restart `riagRMuTilde`, deterministic trajectory `riagRSeq`, stopping predicate `riagRStopsAt`, relational specification `IsRIAGRSeq`, and all Remark 3.1 safeguard bounds together with the Remark 3.3 Lyapunov constants.
* **Section 3.2 (Convergence analysis)**:
  * **Lemma 3.2** (`riagR_one_step_descent`) and **Remark 3.3** (`riagR_one_step_descent_zero_momentum`): generalized to $\mu \ge 0$ without requiring a lower bound $f_*$.
  * **Lemma 3.4** (`riagR_telescoping_sum_le`, `riagR_dist_succ_sq_le`, `riagR_lyapunov_step_le`, `riagR_summability`, `riagR_liminf_grad_eq_zero`, `riagR_tendsto_grad_zero_of_pos_inf`), plus the AdaGrad positive-infimum bridge (`riagR_summable_of_alpha_pos_inf`, `riagR_pos_inf_alpha_of_stability`).
  * **Theorem 3.5** (`riagR_iteration_complexity`): $\mathcal{O}(\varepsilon^{-2})$ iteration complexity bound derived solely from $0 < \inf_n \alpha_n$ and $\alpha_n \le \bar{\alpha} < 1/L$ via the AdaGrad bridge.
  * **Theorem 3.6** (`riagR_cluster_points_critical`): existence and criticality of every cluster point for bounded RIAG-R trajectories via Hopf–Rinow properness.
  * **Proposition 3.7** (`riagR_linear_rate_pl`) and **Remark 3.8** (`riagR_linear_rate_pl_zero_momentum`): geometric decay up to an inertia-dependent residual under the Riemannian Polyak–Łojasiewicz inequality.
* **Joint intended-domain witnesses**: concrete non-degenerate satisfiability theorems on the curved round unit 2-sphere `Metric.sphere 0 1` with its intrinsic Riemannian metric for symmetric Rayleigh quotients (matching Section 4.1) and on `EuclideanSpace ℝ (Fin 2)` for the Polyak–Łojasiewicz linear convergence rate.

Section 4 of the preprint presents empirical Python benchmarks on external `scikit-learn` datasets (`Wine`, `Digits`, `Breast Cancer`, `Diabetes`) across sphere, Stiefel, SPD, and Grassmann manifolds; those empirical runs are outside formal theorem-proving scope, while the theoretical Rayleigh-quotient structure on $S^2$ is verified formally.

## Module Map

| Source Section / Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2, Definition 2.5, Lemma 2.6 | `PaperLib.Optimization.RiemannianGradient.Basic`, `.Smoothness` | `Optimization.IsMinimizingLog`, `Optimization.riemannianMinLog`, `Optimization.HasRiemannianPL`, `Optimization.HasRiemannianLipschitzGrad`, `Optimization.riemannianDescent_le`, `Optimization.hasRiemannianLipschitzGrad_rayleigh_sphere` |
| §2 Lemma 2.7, §3.1 Algorithm 1, Remark 3.1, Remark 3.3 | `Papers.arxiv_2609_32997.Algorithm` | `Papers.arxiv_2609_32997.young_scalar_le`, `young_add_sq_le`, `riagRMuBar`, `riagRMuTilde`, `riagRStep`, `riagRSeq`, `IsRIAGRSeq`, `riagRSeq_isRIAGRSeq`, `betaConst`, `kappaMu`, `lyapSmoothConst` |
| §3.2 Lemma 3.2, Remark 3.3, Lemma 3.4, Theorem 3.5, Theorem 3.6, Proposition 3.7 | `Papers.arxiv_2609_32997.Convergence` | `riagR_one_step_descent`, `riagR_one_step_descent_zero_momentum`, `riagR_summability`, `riagR_liminf_grad_eq_zero`, `riagR_summable_of_alpha_pos_inf`, `riagR_pos_inf_alpha_of_stability`, `riagR_iteration_complexity`, `riagR_cluster_points_critical`, `riagR_linear_rate_pl`, `riagR_linear_rate_pl_zero_momentum` |
| Joint intended-domain witnesses (§4.1 `S²` Rayleigh quotient, PL `ℝ²` quadratic) | `Papers.arxiv_2609_32997.Witnesses` | `s2_rayleigh_joint_satisfiability`, `s2_diag_rayleigh_witness`, `fin2_quadratic_pl_joint_satisfiability`, `fin2_quadratic_pl_zero_momentum_witness` |
| Umbrella export | `Papers.arxiv_2609_32997` | Re-exports all modules above |
