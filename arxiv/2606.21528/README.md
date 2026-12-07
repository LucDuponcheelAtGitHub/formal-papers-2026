# Formalization of *Accelerated and Stable Convergence with Anchored Generalized Optimistic Method*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Appendix A.5 (Analysis of the Bilinear Game, asymptotic rate equation of `arXiv:2606.21528v2`)**:
   - **Source statement**: For $f(x, y) = L x y$ ($G(x, y) = (L y, -L x)$, $x^\star = (0, 0)$), anchoring $\beta_k = a / (k + b)$ ($0 < a < b$), constant step size $\eta_\star = 1 / (\theta L)$ with $\theta > 0$, and initialization $x_0 = \frac{a\theta}{b - a}(-q, p)$, the asymptotic rate equation in Appendix A.5 asserts
     $$\|G(x_k)\|^2 = \frac{(a\theta L)^2}{(k + b - a)^2}\|x_0 - x^\star\|^2(1 + o(1)).$$
   - **Note**: The proof assumes that the limiting characteristic equation $\lambda^2 - (1 + 2i/\theta)\lambda + i/\theta = 0$ (equivalently $(1 + 2g i)$ with $g = 1/\theta$) has both roots inside the unit disk for all $\theta > 0$. Evaluating $|\lambda_+|^2 < 1$ via the exact root formula / Schur–Cohn stability criterion shows that the spectral radius is strictly less than $1$ if and only if $3g^2 < 1$, i.e., $\theta > \sqrt{3}$ (corresponding to $\eta_\star < 1 / (\sqrt{3} L)$). For $0 < \theta \le \sqrt{3}$, the larger root satisfies $|\lambda_+| \ge 1$ (strictly $> 1$ for $\theta < \sqrt{3}$).
   - **Formal counterexample (`Papers.arxiv_2606_21528.bilinearGoma_theta_one_diverges` and `Papers.arxiv_2606_21528.bilinearGoma_pq_counterexample` in [`BilinearGame.lean`](Papers/arxiv_2606_21528/BilinearGame.lean))**: Setting $L = 1$, $a = 1$, $b = 2$, $\theta = 1$ ($\eta_\star = 1$, $\beta_k = 1/(k+2)$), and $(p, q) = (1, 0)$ (so $x_0 = (0, 1) \neq x^\star$), the characteristic polynomial $\lambda^2 - (1 + 2i)\lambda + i = 0$ has eigenvalue $\lambda_1 = \frac{1}{2} + i\frac{2 + \sqrt{3}}{2}$ with $|\lambda_1| \ge \frac{3}{2} > 1$, giving $\|G(x_k)\|^2 \to +\infty$ as $k \to \infty$ and giving a counterexample to the claimed asymptotic rate in Appendix A.5.
   - **Amended theorem (`Papers.arxiv_2606_21528.bilinearGoma_rate_of_gt_sqrt_three` and `Papers.arxiv_2606_21528.bilinearGoma_rate_of_gt_sqrt_three_pq` in [`BilinearGame.lean`](Papers/arxiv_2606_21528/BilinearGame.lean))**: Under the sharp stability condition $\theta > \sqrt{3}$ (satisfied by all Case I admissible steps $\theta > 2\sqrt{3}$), the Schur–Cohn energy yields a two-step contraction of the homogeneous system and establishes $((k + b - a))^2 \|G(x_k)\|^2 \to (a\theta L)^2 \|x_0 - x^\star\|^2$ as $k \to \infty$ for all $L > 0$, $0 < a < b$, and $x_0 \in \mathbb{R}^2$. Note that the paper's subsequent comparison with Theorem 1 ($\theta = 2\sqrt{3} > \sqrt{3}$, formalized as `bilinear_comparison_ratio`) already lies inside the corrected $\theta > \sqrt{3}$ regime.

## Source & Attribution

- **Title**: *Accelerated and Stable Convergence with Anchored Generalized Optimistic Method* (compiled preprint title: *Accelerated and Stable Convergence with Anchored Optimistic Method*)
- **Author(s)**: Motahareh Sohrabi, Jianxin You, Simon Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel
- **Copyright**: Copyright © 2026 Motahareh Sohrabi, Jianxin You, Simon Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21528 (`arXiv:2606.21528v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical theorem, proposition, lemma, assumption reduction, and benchmark verification in
`arXiv:2606.21528v2` is formalized in Lean 4 inside `namespace Papers.arxiv_2606_21528` and proved
strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms and zero `sorry`s.

- **Canonical carriers**: Monotonicity and unconstrained variational inequality solutions are bridged
  directly to `PaperLib.Optimization.GameTheory.VariationalInequality`
  (`GameTheory.IsMonotoneOperatorOn`, `GameTheory.IsVariationalInequalitySol`), $\rho$-comonotonicity
  is bridged to `PaperLib.Optimization.MonotoneOperator.Cohypomonotone`
  (`MonotoneOperator.IsSetCohypomonotone`, via `isRhoComonotone_iff_isSetCohypomonotone`), and
  saddle points are bridged to `Mathlib.Order.SaddlePoint` (`IsSaddlePointOn`). Operators act on
  real Hilbert spaces `E` (`NormedAddCommGroup E`, `InnerProductSpace ℝ E`) and Euclidean products
  `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`.
- **Statement repair**: Appendix A.5 (Analysis of the Bilinear Game) claims an asymptotic
  residual rate for all $\theta > 0$; we formalize both an explicit divergence counterexample at
  $\theta = 1$ (`bilinearGoma_theta_one_diverges`, `bilinearGoma_pq_counterexample`) and the sharp
  amended theorem under the exact Schur–Cohn stability threshold $\theta > \sqrt{3}$
  (`bilinearGoma_rate_of_gt_sqrt_three`, `bilinearGoma_rate_of_gt_sqrt_three_pq`). See
  `## Formalization Notes`.
- **Empirical plots & baseline literature**: Empirical training curves (Figures 1–3) and comparative
  rates cited in Table 1 for external baselines (DSEG, FEG, E-Halpern, RAIN++, GABP) are not
  formalized; the analytical benchmark setups and oracle verifications in Section 6 and Appendix C
  are formalized in full.

## Section-to-Module Map

| Source Section / Appendix | Formalized Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2 (Preliminaries, (VI)) | Monotone & $L$-Lipschitz operators, VI/saddle-point equivalence | [`Deterministic.lean`](Papers/arxiv_2606_21528/Deterministic.lean) | `IsMonotoneOperator`, `isVariationalInequalitySol_univ_iff_eq_zero`, `isSaddlePoint_iff_saddleGradOp_eq_zero` |
| §4 (Deterministic Analysis, (GOMA), potential $V_k$) | GOMA updates, special cases, Lyapunov potential $V_k$ | [`Deterministic.lean`](Papers/arxiv_2606_21528/Deterministic.lean) | `gomaX`, `gomaY`, `goma_beta_zero_eq`, `goma_gamma_eq_eta`, `goma_popov_eq`, `gomaPotential` |
| §4 Lemma 1 & Theorem 1, App. A.1–A.2 | Case I ($\gamma_k = (1-\beta_k)\eta_\ast$) potential decrease & $\mathcal{O}(1/k^2)$ rate | [`Deterministic.lean`](Papers/arxiv_2606_21528/Deterministic.lean) | `potential_decrease_eta_of_conds`, `gomaTriangle_last_iterate_bound`, `gomaTriangle_last_iterate_edge_bound` |
| §4 Lemma 2 & Theorem 2, App. A.3–A.4 | Case II ($\eta_k = (1-\beta_k)\gamma_\ast$) potential decrease & $\mathcal{O}(1/k^2)$ rate | [`DeterministicCaseII.lean`](Papers/arxiv_2606_21528/DeterministicCaseII.lean) | `potential_decrease_gamma_of_conds`, `gomaSquare_last_iterate_bound`, `gomaSquare_last_iterate_edge_bound` |
| App. A.5 (Analysis of the Bilinear Game) | Bilinear game $\theta = 1$ divergence, repaired $\theta > \sqrt{3}$ rate, $11/2$ ratio | [`BilinearGame.lean`](Papers/arxiv_2606_21528/BilinearGame.lean) | `bilinearGoma_theta_one_diverges`, `bilinearGoma_pq_counterexample`, `bilinearGoma_rate_of_gt_sqrt_three`, `bilinear_comparison_ratio` |
| §5.2 (Simplified GOMA, $\gamma_k = 0$), App. B.5 (Theorem 5) | Simplified GOMA ($\gamma_k = 0$), momentum form, $\mathcal{O}(1/(k+1))$ deterministic rate | [`SimplifiedDeterministic.lean`](Papers/arxiv_2606_21528/SimplifiedDeterministic.lean) | `simplifiedGomaX`, `simplifiedGoma_momentum_eq`, `simplifiedGoma_det_last_iterate_bound` |
| §5.2 Lemma 3, App. B.2 | Reference trajectory $\bar{x}_N$, $\bar{y}_k$ residual & boundedness bounds | [`SimplifiedDeterministic.lean`](Papers/arxiv_2606_21528/SimplifiedDeterministic.lean) | `simplifiedGoma_ref_x_bound`, `simplifiedGoma_ref_y_bound`, `simplifiedGoma_det_reference_bounds` |
| §5.2 Assumption 3, Lemma 4, Theorem 4, App. B.1, B.3 & B.4 | Stochastic oracle ($\kappa_0 > 0 \rightsquigarrow \kappa \ge 1$), stability & $\mathcal{O}(1/\sqrt{N+1})$ rate | [`Stochastic.lean`](Papers/arxiv_2606_21528/Stochastic.lean) | `IsStochasticOracle`, `stochasticOracle_mono_kappa`, `stochasticGoma_stability_bound`, `stochasticGoma_last_iterate_bound`, `stochasticGoma_last_iterate_bound_of_pos` |
| §6.1 & App. C.1 | $\rho$-comonotonicity & negative-comonotone quadratic saddle family | [`BilinearGame.lean`](Papers/arxiv_2606_21528/BilinearGame.lean) | `IsRhoComonotone`, `isRhoComonotone_iff_isSetCohypomonotone`, `negComonQuadFunGeneral`, `negComonQuadGeneral_lipschitz_comonotone`, `negComonQuadFun` |
| §6.2.1–6.2.2, App. C.4 & C.5 | Additive/multiplicative-noise oracle proofs, `n = 10` stochastic game, `n = 200` QP | [`Benchmarks.lean`](Papers/arxiv_2606_21528/Benchmarks.lean) | `additiveNoise_isStochasticOracle`, `finiteSumSaddle_isStochasticOracle`, `finiteSumSaddle10_last_iterate_bound`, `qp200_goma_last_iterate_bound` |
