# Resolving Gradient Pathology in Physics-Informed Epidemiological Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Strict Positivity of the Instantaneous CGGS Weight

- **Source location**: `Final_work.tex` (`arXiv:2603.23799v1`), Section 4.2, Lemma 4.4 (`\label{lem:bounded}`, lines 401–413).
- **Note**: Lemma 4.4 states that under Assumption 4.3 (`\label{ass:gradnorm}`, bounded gradient norms), the instantaneous weight
  $$\lambda(t) = \frac{\|\mathbf{g}_{data}\|}{\|\mathbf{g}_{phy}\| + \epsilon}\,\sigma(\kappa\, S_{cos})$$
  satisfies the strict lower bound $0 < \lambda(t) < G / \epsilon$ for all $t \ge 0$. When $\mathbf{g}_{data} = \mathbf{0}$ (for instance, at a critical point of $\mathcal{L}_{data}$ while $\mathbf{g}_{phy} \ne \mathbf{0}$), the numerator $\|\mathbf{g}_{data}\|$ vanishes, so $\lambda(t) = 0$.
- **Compiling counterexample**: `Papers.arxiv_2603_23799.exists_seir_pinn_bounded_weight_counterexample` in `Papers/arxiv_2603_23799/Instantiation.lean` constructs an explicit point $\theta^* = (-(1 + 0.14 \tanh 1) / \tanh 1, 2)$ on the two-layer `Real.tanh` SEIR PINN objective (`paperSEIRParams`, $G = 10 > 0$, $\epsilon = 1 > 0$) where $\|\mathbf{g}_{data}\| \le G$, $\|\mathbf{g}_{phy}\| \le G$, and $\mathbf{g}_{phy} \ne \mathbf{0}$, yet $\mathbf{g}_{data} = \mathbf{0}$ and `cggsInstWeight` equals $0$.
- **Formalized statement**: Nonnegativity $0 \le \lambda(t) < G / \epsilon$ holds unconditionally under $0 < \epsilon$, $0 < G$, and $\|\mathbf{g}_{data}\| \le G$ (`cggsInstWeight_bounds` and `cggsRegInstWeight_bounds` in `Papers/arxiv_2603_23799/CGGS.lean`), and strict positivity $0 < \lambda(t) \iff \mathbf{g}_{data} \ne \mathbf{0}$ holds whenever $0 < \epsilon$ (`cggsInstWeight_pos_iff`).

### 2. Regularization Cutoff in the Sufficient-Descent Constant

- **Source location**: `Final_work.tex` (`arXiv:2603.23799v1`), Section 4.2, Lemma 4.5 (`\label{lem:descent}`, lines 419–445).
- **Formalization note**: The statement of Lemma 4.5 uses exact $S_{cos}$ in Eq. (6), whereas its proof explicitly assumes $\|\mathbf{g}_{data}\|\,\|\mathbf{g}_{phy}\| > \epsilon$ corresponding to the regularized cosine similarity $S_{cos} = \langle \mathbf{g}_{data}, \mathbf{g}_{phy}\rangle / \max(\|\mathbf{g}_{data}\|\,\|\mathbf{g}_{phy}\|, \epsilon)$ in Algorithm 1 (line 6). Both variants are formalized in `Papers/arxiv_2603_23799/CGGS.lean`:
  - For exact `cosineSim` (`cggsCoreDir`), the descent constant $1 - M_\kappa$ holds unconditionally for all $\epsilon \ge 0$ (`cggsCoreDir_inner_ge`).
  - For regularized `regCosineSim` (`cggsRegCoreDir`), the constant $1 - M_\kappa$ holds whenever $\epsilon \le \|\mathbf{g}_{data}\|\,\|\mathbf{g}_{phy}\|$ (`cggsRegCoreDir_inner_ge_of_le_mul_norms`), while the uniform constant $1/2$ holds unconditionally for all $\kappa \ge 0$ and $\epsilon \ge 0$ (`cggsRegCoreDir_inner_ge_half`). `exists_regCosineSim_descent_sharpness` in `Papers/arxiv_2603_23799/Instantiation.lean` shows that $1 - M_\kappa$ can fail when $\|\mathbf{g}_{data}\|\,\|\mathbf{g}_{phy}\| < \epsilon$.

## Source & Attribution

- **Title**: *Resolving gradient pathology in physics-informed epidemiological models*
- **Author(s)**: Nickson Golooba, Woldegebriel Assefa Woldegerima
- **Copyright**: Copyright © 2026 Nickson Golooba, Woldegebriel Assefa Woldegerima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23799 (`arXiv:2603.23799v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, structural properties, lemmas, propositions, and convergence theorems of Golooba and Woldegerima (`arXiv:2603.23799v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_23799`:

- **SEIR PINN formulation (Section 2 & Section 5)**: The autonomous SEIR vector field on `EuclideanSpace ℝ (Fin 4)`, total-population conservation, inward-pointing boundary behavior, local Lipschitz continuity on `[0, N]^4`, existence/uniqueness and mass-simplex invariance on `[a, b]`, monotonicity of the removed compartment `R(t)`, the physics residual and mean-squared collocation loss (Eq. 1), the ReLU discrete logical penalty enforcing nonnegativity and monotonicity of `R(t)` (Eq. 2), the unified data-physics-logic objective (Eq. 3), benchmark epidemiological parameters (`N = 1000`, `β = 1`, `σ = 0.2`, `γ = 0.14`), and `C^∞` neural network trajectories.
- **Gradient conflict regimes & Pareto deadlock (Section 3)**: Pairwise cosine similarity (Eq. 4) on arbitrary real inner product spaces, the generalized multi-gradient alignment score `A(g_1, …, g_n)` and its reduction to pairwise cosine similarity for `n = 2` nonzero vectors, exhaustive trichotomy across cooperative (`S_cos > 0`), orthogonal (`S_cos = 0`), and conflicting (`S_cos < 0`) regimes, and Pareto stationarity and zero-update deadlock under magnitude-balanced fixed weights when gradients are anti-parallel (Proposition 3.1).
- **Conflict-Gated Gradient Scaling (CGGS) & non-convex convergence (Section 4)**: The smooth sigmoid gate `σ(κ · S_cos)`, instantaneous and regularized adaptive physics weights (Eqs. 5–6), exponential moving average (EMA) weight recursion and full Algorithm 1 trajectories, uniform weight boundedness and unrolled EMA bounds (Lemma 4.4), existence and sharp bounds (`M_κ < 1`, `M_κ ≤ 1/2` for `κ ≥ 0`, `M_5 < 3/50`, `σ(-5) < 7/1000`) for the worst-case conflict penalty `M_κ`, sufficient descent and step-norm bounds (Lemma 4.5 & Remark 4.6), the `O(1/T)` non-convex stationarity rate for `L`-smooth objectives (Theorem 4.7), one-step perturbation bounds for the fixed-weight logical loss (Remark 4.9), and anti-parallel non-stagnation compared to PCGrad (Remark 4.11).
- **End-to-end SEIR PINN instantiation**: Concrete realization on a two-layer `Real.tanh`-activated neural network with `paperSEIRParams`, uniting `O(1/T)` CGGS convergence, Pareto deadlock escape, and compiling boundary/counterexample checks.

Empirical simulation plots and stochastic training runs in Section 5 (`fig1_baseline.png`, `fig2_cggs.png`, `fig3_ablation.png`) are outside the scope of deductive formalization; the mathematical setup (`paperSEIRParams`, infected-compartment MSE loss, and exact SEIR trajectory properties) is formalized in `SEIR.lean` and `Instantiation.lean`.

## Module Map

| Source (`Final_work.tex`, `arXiv:2603.23799v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, Eq. (1) | `Papers/arxiv_2603_23799/SEIR.lean` | `SEIRParams`, `seirField`, `sum_seirField_eq_zero`, `existsUnique_seir_sol_on_Icc`, `monotoneOn_removed_of_seir_sol`, `seirDiffOp`, `seirResidual`, `seirODELoss`, `seirODELoss_eq_zero_iff` |
| Section 2.2, Eq. (2) | `Papers/arxiv_2603_23799/SEIR.lean` | `seirLogicTerm`, `seirLogicTerm_eq_zero_iff`, `seirLogicLoss`, `seirLogicLoss_eq_zero_iff`, `seirODELoss_and_seirLogicLoss_eq_zero_of_exact` |
| Section 2.3, Eq. (3) & Section 5 | `Papers/arxiv_2603_23799/SEIR.lean` | `seirDataLoss`, `seirInfectedDataLoss`, `seirTotalLoss`, `isMinOn_seirTotalLoss_of_exact`, `annTrajectory`, `contDiff_annTrajectory_tanh`, `paperSEIRParams` |
| Section 3.1, Eq. (4) & Alignment | `Papers/arxiv_2603_23799/GradientConflict.lean` | `cosineSim`, `abs_cosineSim_le_one`, `gradientAlignment`, `gradientAlignment_two_eq_cosineSim`, `IsCooperative`, `IsOrthogonalRegime`, `IsConflicting`, `IsCompleteConflict`, `regime_trichotomy` |
| Section 3.2, Proposition 3.1 (`prop:deadlock`) | `Papers/arxiv_2603_23799/GradientConflict.lean` | `zero_mem_convexHull_pair_iff`, `isParetoCritical_two_iff_exists_convexComb`, `pareto_deadlock_fixed_weight`, `paretoCritical_of_antiParallel_gradients`, `steepestDescentDir_pair_eq_zero_of_antiParallel` |
| Section 4.1, Eq. (5) & Algorithm 1 (`alg:cggs`) | `Papers/arxiv_2603_23799/CGGS.lean` | `regCosineSim`, `cggsGate`, `cggsInstWeight`, `cggsRegInstWeight`, `cggsCoreDir`, `cggsRegCoreDir`, `cggsLogicDir`, `cggsEmaWeightSeq`, `cggsCoreTraj`, `cggsAlgTraj` |
| Section 4.2, Lemma 4.4 (`lem:bounded`) | `Papers/arxiv_2603_23799/CGGS.lean` | `cggsInstWeight_bounds`, `cggsRegInstWeight_bounds`, `cggsInstWeight_pos_iff`, `cggsEmaWeightSeq_eq_unrolled`, `cggsEmaWeightSeq_le_max`, `cggsAlgTraj_weight_bounds` |
| Section 4.2, Lemma 4.5 (`lem:descent`) & Remark 4.6 | `Papers/arxiv_2603_23799/CGGS.lean` | `cggsConflictCoeff`, `cggsMaxPenalty`, `cggsMaxPenalty_lt_one`, `cggsMaxPenalty_le_half`, `cggsMaxPenalty_five_lt`, `sigmoid_neg_five_lt`, `cggsCoreDir_inner_ge`, `norm_cggsCoreDir_le`, `cggsRegCoreDir_inner_ge_half` |
| Section 4.2, Theorem 4.7 (`thm:main`) & Remarks | `Papers/arxiv_2603_23799/CGGS.lean` | `cggs_one_step_descent`, `cggs_sum_grad_norm_sq_le`, `cggs_convergence`, `cggs_exists_stationary_point`, `cggsLogicAlg_one_step_perturbation`, `pcgradDir`, `cggs_antiParallel_vs_pcgrad` |
| Sections 2–5 Integrated Witness | `Papers/arxiv_2603_23799/Instantiation.lean` | `seirHiddenTanhANN`, `seirBenchDataLoss`, `seirBenchODELoss`, `exists_seir_pinn_cggs_convergence`, `exists_seir_pinn_pareto_deadlock`, `exists_seir_pinn_bounded_weight_counterexample` |
