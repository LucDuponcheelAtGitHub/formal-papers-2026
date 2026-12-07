# Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results of Zimeng Wang and Alp Yurtsever, *"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization"* (`arXiv:2602.23444v1`, `math.OC`, 2026). All declarations live inside `namespace Papers.arxiv_2602_23444` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three statement discrepancies appear in Section 4.2 of Zimeng Wang and Alp Yurtsever, *"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization"* (`arXiv:2602.23444v1`, `main.tex`). Each item is documented below with its exact compiled source location, a compiling Lean 4 counterexample on a genuine globally `1`-smooth convex objective (`Papers.arxiv_2602_23444.huberFour`) in [`Counterexamples.lean`](Papers/arxiv_2602_23444/Counterexamples.lean), and the amended theorem in [`ConvexVarying.lean`](Papers/arxiv_2602_23444/ConvexVarying.lean).

### 1. Division by $\eta_1 = 0$ in the Divided Parameter Compatibility Condition (Theorem 3, Eq. (4.23))

- **Source location (`arXiv:2602.23444v1`)**: `main.tex`, Section 4.2, Eq. (4.23) (line 527) and Theorem 3 (line 592), instantiated by Corollary 1(i) (lines 701 and 708).
- **Note**: Theorem 3 assumes
  $$\frac{\beta_k \eta_k}{\eta_{k-1}} = \theta_{k+1}\left(\frac{1}{\theta_k} - 1\right), \quad \forall k \ge 2.$$
  However, in Corollary 1(i), setting $\gamma = 1/L$ in $\eta_1 := \frac{L\gamma^2 - \gamma}{2(1-\beta_1)}$ yields $\eta_1 = 0$ for every $L > 0$ and $\beta_1 \in [0, 1)$. At $k = 2$, the denominator $\eta_{k-1} = \eta_1$ vanishes, so the literal divided relation Eq. (4.23) is undefined (and fails under Lean's division-by-zero totalization `x / 0 = 0`, where `0 ≠ 2 / 5`).
- **Counterexample**: `Papers.arxiv_2602_23444.erratum_thm_cvx_vary_div_zero` in [`Counterexamples.lean`](Papers/arxiv_2602_23444/Counterexamples.lean) proves that for every $L > 0$ and $\beta_1 \in [0, 1)$, `gsgdmGenEta L β₁ (1 / L) 1 = 0` and the literal divided equation at $k = 2$ evaluates to `0 ≠ 2 / 5`.
- **Formalization**: Using the cleared-denominator compatibility condition
  $$\beta_k \eta_k = \theta_{k+1}\left(\frac{1}{\theta_k} - 1\right)\eta_{k-1}, \quad \forall k \ge 2,$$
  used directly in the proof of Lemma 2 (`main.tex`, line 564), avoids dividing by $\eta_{k-1}$ while remaining equivalent whenever $\eta_{k-1} \neq 0$. This is formalized in `Papers.arxiv_2602_23444.lem_v_sgd` and `Papers.arxiv_2602_23444.suboptimality_convex_varying` (with `lem_v_sgd_of_div` and `suboptimality_convex_varying_of_div` recovering the divided form under `∀ k, 2 ≤ k → η (k - 1) ≠ 0`).

### 2. Possible Vanishing of $\eta_k$ in the Stochastic Parameter Schedule (Corollary 1(ii), Eq. (4.47))

- **Source location (`arXiv:2602.23444v1`)**: `main.tex`, Section 4.2, Corollary 1, Eqs. (4.46)–(4.47) (lines 703–704), Eq. (4.48) (line 714), and Eqs. (4.49)–(4.50) (lines 730–734).
- **Note**: For $\gamma \in (0, 1/L)$, the recursion Eq. (4.46) starts from $\eta_1 = \frac{L\gamma^2 - \gamma}{2(1-\beta_1)} < 0$ and adds positive increments for large $k$, so $\eta_k$ crosses zero and can hit $\eta_k = 0$ at an integer step $k \ge 2$. When $\eta_k = 0$, the momentum update $\beta_k = \frac{k \eta_{k-1}}{(k+3)\eta_k}$ in Eq. (4.47) divides by zero, and the cleared-denominator identity $(1 - \beta_k)\eta_k = \frac{(k+1)L\gamma^2 - 2\gamma}{k+3}$ in Eq. (4.49) has left-hand side $0$ and strictly negative right-hand side for **every** real choice of $\beta_k \in \mathbb{R}$.
- **Counterexample**: `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_eta_two_eq_zero` in [`Counterexamples.lean`](Papers/arxiv_2602_23444/Counterexamples.lean) constructs an explicit stochastic parameter tuple $L = 1$, $\sigma = 1$, $\beta_1 = 0$, $C = 36$, $t = 16$ ($\gamma = 3/4 \in (0, 1]$) on the globally $1$-smooth convex objective `huberFour` with a positive-variance Rademacher stochastic gradient oracle, proving $\eta_1 = -3/32$ and $\eta_2 = 0$, so Eq. (4.47) divides by zero at $k = 2$ and Eqs. (4.23), (4.49), (4.50), and Lemma 2 fail at $k = 2$ for every $b_2 \in \mathbb{R}$.
- **Formalization**: Adding the explicit nonvanishing hypothesis `∀ k, 2 ≤ k → gsgdmGenEta L β₁ γ k ≠ 0` (which holds, for instance, whenever $\gamma = 1/(3L)$ and $\beta_1 = 0$, proved in `Papers.arxiv_2602_23444.gsgdmGenEta_ne_zero_of_eq_inv_three_mul`) ensures Eqs. (4.47) and (4.49) hold for all $k \ge 1$.

### 3. Missing Factor of `2` on the Initial-Distance Noise Term (Corollary 1(ii), Eq. (4.54))

- **Source location (`arXiv:2602.23444v1`)**: `main.tex`, Section 4.2, Corollary 1(ii) (line 718) and proof lines 781–786.
- **Note**: Eq. (4.54) (line 781) bounds
  $$\Phi_1 \le f(x_1) - f^* + \left(L + \frac{\sigma t^{3/2}}{C}\right)\|x_1 - x^*\|^2,$$
  and Eq. (4.51) (line 750) gives $\Theta_{t-1} = \frac{2}{t(t+1)}$. Multiplying $\Phi_1$ by $\Theta_{t-1}$ yields
  $$\Phi_1 \Theta_{t-1} \le \frac{2(f(x_1) - f^* + L\|x_1 - x^*\|^2)}{t(t+1)} + \frac{2t}{t+1} \cdot \frac{\sigma \|x_1 - x^*\|^2}{C \sqrt{t}},$$
  whereas line 718 and line 786 omit the factor $\frac{2t}{t+1} \in [1, 2)$ on $\frac{\sigma \|x_1 - x^*\|^2}{C \sqrt{t}}$.
- **Counterexample**: `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_stoch_factor` in [`Counterexamples.lean`](Papers/arxiv_2602_23444/Counterexamples.lean) evaluates the trajectory on the globally $1$-smooth convex objective `huberFour` ($x^* = 0$, $f(x^*) = 0$) starting at $x_1 = 100$ with $L = 1$, $\sigma = 1$, $\beta_1 = 0$, $C = 125/9$, $t = 25$ ($\gamma = 1/3$, where $\eta_k \neq 0$ for all $k \ge 2$) under a positive-variance Rademacher stochastic gradient oracle. The exact expected objective gap is
  $$\mathbb{E}[f(y_{25})] - f^* = \frac{121688}{585} \approx 208.014,$$
  which strictly exceeds the un-repaired right-hand side $\frac{1633559}{8775} \approx 186.161$, while satisfying the amended bound $\frac{2799959}{8775} \approx 319.084$.
- **Formalization**: `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch_sharp` retains the exact coefficient $\frac{2t}{t+1}$ on $\frac{\sigma \|x_1 - x^*\|^2}{C \sqrt{t}}$, and `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch` bounds $\frac{2t}{t+1} \le 2$ to give the simplified constant factor `2`.

## Source & Attribution

- **Title**: *Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization*
- **Author(s)**: Zimeng Wang, Alp Yurtsever
- **Copyright**: Copyright © 2026 Zimeng Wang, Alp Yurtsever (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23444 (`arXiv:2602.23444v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized under standard Lean axioms**: Every mathematical definition, unification identity, intermediate lemma, proposition, and theorem in Sections 1–5 of `arXiv:2602.23444v1` is formalized over real Hilbert spaces (`InnerProductSpace ℝ E`) and filtered probability spaces (`MeasureTheory.Filtration`), together with the convex binary logistic regression model and full-batch parameter admissibility/convergence results of Section 6.1 and concrete Euclidean (`EuclideanSpace ℝ (Fin 2)`) and positive-variance Rademacher stochastic-oracle instantiations.
- **Arbitrary global minimizers in Section 4.2**: Where Section 4.2 states bounds relative to `f^* = f(x^*)` for a global minimizer `x^*`, the formalized theorems hold for any reference point `xStar : E` with `f xStar ≤ f (y t)` (or `IsMinOn f Set.univ xStar`), strictly generalizing the minimizer specialization.
- **Source statement repairs**: Three algebraic/division-by-zero discrepancies in Section 4.2 of `arXiv:2602.23444v1` (Theorem 3 and Corollary 1) are documented in `## Formalization Notes`, disproved on genuine globally `1`-smooth convex objectives and positive-variance filtered stochastic oracles in `Papers.arxiv_2602_23444.Counterexamples`, and proved in amended form in `Papers.arxiv_2602_23444.ConvexVarying`.
- **Out of scope**: Empirical training plots on MNIST and CIFAR-10 / ResNet-18 in Section 6.1–6.2 (`Figures 1–3`) are experimental benchmarks rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Source section (`arXiv:2602.23444v1`) | Lean module | Key declarations (`Papers.arxiv_2602_23444.*`) |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1)) | [`Defs.lean`](Papers/arxiv_2602_23444/Defs.lean) | `expectedLoss`, `empiricalRisk`, `gradient_empiricalRisk`, `convexOn_empiricalRisk` |
| Section 2 (Definition 1, Eq. (2.1)) | [`Defs.lean`](Papers/arxiv_2602_23444/Defs.lean) | `IsLSmooth`, `IsGLipschitz`, `strongConvexOn_univ_iff_gradient_lower`, `convexOn_univ_iff_gradient_lower`, `IsLSmooth.apply_le_add_inner_add_half_norm_sq`, `IsLSmooth.add_inner_add_div_two_mul_norm_grad_sub_sq_le` |
| Section 3 ((G-SGDM), Proposition 1, Assumption 1) | [`Defs.lean`](Papers/arxiv_2602_23444/Defs.lean) | `gsgdmMomentum`, `gsgdmIter`, `gsgdmConstIter`, `gsgdmDetIter`, `gsgdmLookaheadY`, `gsgdmIter_sgd_of_beta_zero`, `gsgdmIter_polyak_hb`, `gsgdmIter_nesterov`, `gsgdmConstIter_sum`, `gsgdmConstIter_qhm`, `gsgdmConstIter_mass`, `IsStochasticGradOracle`, `IsConstStochasticGradOracle` |
| Section 4.1 (Lemma 1, Theorem 1, Theorem 2, Remarks 1–2) | [`Defs.lean`](Papers/arxiv_2602_23444/Defs.lean), [`ConvexConstant.lean`](Papers/arxiv_2602_23444/ConvexConstant.lean) | `gsgdmAuxW`, `gsgdmAuxW_succ`, `ergodicAvg`, `avg_suboptimality_convex_const`, `ergodic_suboptimality_convex_const`, `avg_suboptimality_convex_const_det`, `ergodic_suboptimality_convex_const_det`, `detStepUpperBound`, `inv_lt_detStepUpperBound_of_half_lt`, `ergodic_suboptimality_heavyBall_det`, `ergodic_suboptimality_nag_const_det` |
| Section 4.2 (Lemma 2, Theorem 3, Corollary 1) | [`ConvexVarying.lean`](Papers/arxiv_2602_23444/ConvexVarying.lean) | `gsgdmAuxV`, `lem_v_sgd`, `gsgdmTheta`, `gsgdmVaryingLyapunov`, `suboptimality_convex_varying`, `gsgdmGenTheta`, `gsgdmGenEta`, `gsgdmGenBeta`, `gsgdmStochStep`, `suboptimality_convex_varying_sigma_zero`, `suboptimality_convex_varying_det`, `suboptimality_convex_varying_stoch_sharp`, `suboptimality_convex_varying_stoch` |
| Section 5 (Lemma 3, Theorem 4, Polyak–Łojasiewicz condition, Theorem 5) | [`Nonconvex.lean`](Papers/arxiv_2602_23444/Nonconvex.lean) | `integral_norm_gsgdmConstMomentum_sq_le`, `integral_apply_gsgdmAuxW_succ_le`, `avg_grad_norm_sq_nonconvex_const`, `avg_grad_norm_sq_nonconvex_heavyBall`, `isPolyakLojasiewicz_gradient_of_strongConvexOn`, `isLSmooth_plNonconvexWitness`, `isPolyakLojasiewicz_gradient_plNonconvexWitness`, `gsgdmPlLyapunov`, `plStepBound`, `suboptimality_pl_const`, `suboptimality_pl_const_min`, `suboptimality_pl_heavyBall` |
| Section 6.1 (binary logistic regression) & concrete instantiations | [`Examples.lean`](Papers/arxiv_2602_23444/Examples.lean) | `logisticSampleLoss`, `binaryLogisticRisk`, `convexOn_binaryLogisticRisk`, `isLSmooth_binaryLogisticRisk_of_unit_of_binary`, `ergodic_suboptimality_binaryLogisticRisk_det`, `suboptimality_binaryLogisticRisk_varying_det`, `rademacherProb`, `rademacherStochGrad`, `rademacherVaryingStochGrad`, `quadTwoDimObjective`, `plTwoDimObjective` |
| Section 4.2 statement counterexamples | [`Counterexamples.lean`](Papers/arxiv_2602_23444/Counterexamples.lean) | `huberFour`, `isLSmooth_huberFour`, `convexOn_huberFour`, `erratum_thm_cvx_vary_div_zero`, `erratum_cor_cvx_vary_eta_two_eq_zero`, `erratum_cor_cvx_vary_stoch_factor` |
