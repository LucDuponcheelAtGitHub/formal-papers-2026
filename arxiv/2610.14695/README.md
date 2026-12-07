# Inference Under Nonignorable Missingness with a Weak Shadow Variable (`arXiv:2610.14695v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michael Bücker, *"The price of a weak shadow variable: inference under nonignorable missingness as relevance vanishes"*, `arXiv:2610.14695v3` (`manuscript.tex`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Source & Attribution

- **Title:** The price of a weak shadow variable: inference under nonignorable missingness as relevance vanishes
- **Author:** Michael Bücker
- **Copyright:** Original paper copyright © 2026 the author(s)
- **Source:** https://arxiv.org/abs/2610.14695 (`arXiv:2610.14695v3`, `manuscript.tex`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty (§5):** The work is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice:** These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement:** No endorsement by or affiliation with the original author(s) or copyright holders is implied.

## Formalization Notes

Every numbered condition, definition, lemma, proposition, theorem, and corollary in `arXiv:2610.14695v3` (`manuscript.tex`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with genuine-carrier counterexamples and sharp repaired statements for four source discrepancies:

1. **Global continuation along the identified curve (Proposition 2.1, `manuscript.tex:396-419`):** Local existence and uniqueness (`existsUnique_local_identifiedCurve`) hold unconditionally under the implicit-function hypothesis, whereas global continuation across an interval $\mathcal{S}$ requires precompactness of zeros over compact subintervals $[a,b] \subseteq \mathcal{S}$ so that solutions cannot escape to the boundary or infinity in finite parameter distance (witnessed by $\Phi(s,x) = \arctan x - s$ escaping at $s = \pi/2 \in (-2,2)$ in `Papers.arxiv_2610_14695.erratum_prpCurve_counterexample`; repaired in `Papers.arxiv_2610_14695.existsUnique_global_identifiedCurve`).
2. **Ridge resolvent operator norm and difference bounds (Lemma 5.2, `manuscript.tex:1531-1544`, `manuscript.tex:3224-3247`):** For any fixed nonsingular matrix $M$ with $0 < s < s_2$, `Papers.arxiv_2610_14695.resolvent_fixed_matrix_bound` proves $\|E_\lambda\| \le C_M / (s_2 - \lambda)$ and $\|E_\lambda - E_0\| \le C_M (\lambda / s_2)$ for arbitrary $-1 \le \cos\theta \le 1$ and $0 \le \lambda < s$. Uniformly in $M$ (the small-$s$ regime $s \asymp \rho \to 0$), $\|E_\lambda\| = O\{(s_2 - \lambda)^{-1}\}$ fails when $\cos\theta < 0$ approaches $-1$ (`Papers.arxiv_2610_14695.erratum_lemResolvent_negCos_unbounded`), whereas at exact $\cos\theta = -1$ the off-diagonal coupling vanishes so $\|E_\lambda\| \le (s_2 - \lambda)^{-1}$ holds (`Papers.arxiv_2610_14695.resolvent_cosTheta_eq_neg_one`) while $s + \lambda\cos\theta = s - \lambda \to 0$ as $\lambda \to s^-$; moreover, the uniform difference bound $\|E_\lambda - E_0\| = O\{\lambda / (s(s_2 - \lambda))\}$ requires the $s^{-1}$ factor in the denominator (witnessed in `Papers.arxiv_2610_14695.erratum_lemResolvent_diff_not_unif_s2`; uniform explicit bounds are proved in `Papers.arxiv_2610_14695.resolvent_schur_bound_uniform` under $\cos\theta \ge 0$ and $2\lambda^2 \le s(s_2 - \lambda)$, and in `Papers.arxiv_2610_14695.resolvent_schur_bound_of_le_third` whenever $s \le s_2 / 3$).
3. **Ridge representer influence scaling (Proposition 5.2, `manuscript.tex:1566-1579`, `manuscript.tex:3249-3277`):** Non-vanishing of the leading $O\{(s + \lambda\cos\theta)^{-1}\}$ influence component requires $u_1^{\mathrm{T}} r \neq 0$ (witnessed in `Papers.arxiv_2610_14695.erratum_prpSdlambda_orth_r`), while uniform-in-$\rho$ relative standard-deviation control requires $\cos\theta > -1$ (e.g. $\cos\theta \ge 0$ with $2\lambda^2 \le s(s_2 - \lambda)$) and carries an additional $O(\lambda / \rho)$ remainder when $\lambda \asymp \rho$ (witnessed in `Papers.arxiv_2610_14695.erratum_prpSdlambda_cross_term_rho`; repaired in `Papers.arxiv_2610_14695.ridgeRepresenterIF_scaling_fixed` and `Papers.arxiv_2610_14695.ridgeRepresenterIF_scaling_uniform`).
4. **Optimizing selector invariance and converse (Proposition 9.1 and Proposition 9.2, `manuscript.tex:2534-2569`, `manuscript.tex:2608-2623`):** For a binary threshold selector $\eta(t,u) = \mathbf{1}\{u \le t\}$, strict monotonicity holds for the marginal response probability $g(t) = \mathbb{E}_U[\eta(t,U)]$ (`strictMono_selectorResponseProb_threshold`, alongside the pointwise bridge `strictMono_selectorResponseProb_of_pointwise`) rather than pointwise in $u$ (`Papers.arxiv_2610_14695.erratum_prpSelection_threshold_not_pointwise_strictMono`), and recovering shadow exclusion from conditional invariance of optimal prediction requires conditional non-determinism `NonDeterministicOutcome P Y Vj Vrest` (`Papers.arxiv_2610_14695.erratum_prpConverse_deterministic_outcome`; repaired in `Papers.arxiv_2610_14695.optimizingSelector_exclusion_implies_invariant`, `Papers.arxiv_2610_14695.exclusion_iff_invisibility`, `Papers.arxiv_2610_14695.coordDrop_exclusion_implies_invariant`, `Papers.arxiv_2610_14695.coordDrop_exclusion_iff_invisibility`, and `Papers.arxiv_2610_14695.binaryThresholdGaussian_witness`).

*(Note: `figures/frontier.pdf` and `figures/profile.pdf` are empirical illustrations of dataset $R^2$ frontiers and profile likelihood curves and do not enter theorem statements.)*

## Module Structure

All declarations live in `namespace Papers.arxiv_2610_14695` across the following modules under `Papers/arxiv_2610_14695/`:

- `Model.lean` — Working propensity (eq. (1)), shadow exclusion (eq. (2)), moment coordinates (eq. (3)), identified curve continuation (Proposition 2.1), and relevance factorization (Lemma 2.1).
- `TiltDecomposition.lean` — Overlap (Condition 3.1), exponential moments (Condition 3.2), intercept identification (Lemma 3.1), and tilt / $\chi^2$-divergence decomposition (Theorem 3.1).
- `EffectiveSampleSize.lean` — Empirical and population effective sample size convergence and upper bounds (Corollary 3.1, Corollary 3.2).
- `IntegralRepresentation.lean` — Cumulant/tilted-variance integral representation (Theorem 3.2), Gaussian exact form (Corollary 3.3), variance sandwich (Corollary 3.4), and atom, power-law, Bernoulli, and uniform tail asymptotics (Corollary 3.5, Appendix Corollary C.1).
- `VariancePropagation.lean` — Brascamp–Lieb and Location Fisher information variance propagation bounds (Lemma 3.2, Appendix Lemma C.1).
- `DichotomyAndReach.lean` — Bounded vs. unbounded tilt dichotomy (Proposition 3.1), relevance-free tilt functional (Proposition 4.1), quadratic tail behavior (Proposition 4.2), and maximum tilt reach / overflow ceiling (Theorem 4.1).
- `RepresenterSetup.lean` — Sieve design matrices, representer coefficients/weights, population estimating equations, and regularity conditions (Appendix Conditions B.1–B.6).
- `RepresenterFactorization.lean` — Relevance-parametrized sieve factorization (Lemma 5.1, Appendix Lemma C.2) and spectral norm / condition-number scaling (Theorem 5.1).
- `RepresenterVarianceOrder.lean` — Exact $L^2$ variance decomposition of the representer influence function into $\rho$-free base and $O(\rho^{-2})$ noise components (Theorem 5.1, eq. (19)).
- `DriftingInvertibility.lean` & `DriftingRelevance.lean` — Block cancellation and drifting-relevance ($\rho_n = c / \sqrt{n}$) non-consistency limits (Theorem 5.3).
- `SieveGram.lean` & `SieveMisspecification.lean` — Sieve Gram matrix uniform invertibility and $O(\rho^{-2})$ misspecification bias (Proposition 5.1, Appendix Proposition C.1).
- `NeumannRemainder.lean` — Matrix resolvent / Neumann expansion (Appendix Lemma C.3) and $O_p(n^{-1})$ stochastic remainder bounds.
- `RepresenterInfluence.lean` — Asymptotic normality of the regularized sieve estimating function (Theorem 5.2).
- `ZEstimatorAsymptotics.lean` — Asymptotic normality and influence-function expansion of the sieve Z-estimator $\hat{\beta}_\lambda$ (Theorem 5.2).
- `RidgeResolvent.lean`, `RidgeInfluenceScaling.lean`, & `RidgeVarianceScaling.lean` — Singular-subspace Schur complement resolvent bounds (Lemma 5.2), ridge influence scaling (Proposition 5.2), and MSE surrogate quartic optimal ridge tuning (eq. (24)).
- `OptimizingSelector.lean` & `OptimizingSelectorCoord.lean` — Optimizing selector risk-minimization invariance (Proposition 9.1), converse (Proposition 9.2), coordinate-drop specializations, and Gaussian binary-threshold witness.
- `ErrataCounterexamples.lean` — Genuine-carrier counterexamples for all four source discrepancies plus joint intended-domain non-vacuity witnesses (`representerIF_joint_witness`, `zEstimator_regularity_joint_witness`).
