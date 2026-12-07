# Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Kuehn and Giacomo Landi, *Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold* (`arXiv:2608.24453`).

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary, and appendix calculation in `arXiv:2608.24453` (`Intro.tex`, `Spectral_Analysis.tex`, `Unstable_Man.tex`, `MFL_CL_connection.tex`, and `Appendix.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All declarations live in `namespace Papers.arxiv_2608_24453` on canonical shared carriers:

- Finite-dimensional phase spaces: `EuclideanSpace ℝ (Fin N)` and `Fin N → AddCircle (2 * Real.pi)`
- Global Kuramoto flows and unstable sets: `TauCeti.flowOfLipschitz` and `Flow.unstableSet`
- Circle probability measures and $p$-Wasserstein metric space: `Measure (AddCircle (2 * Real.pi))`, `TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.wassersteinEDist`, and `TauCeti.WassersteinSpace`
- Continuum-limit function space and Hausdorff distances: `MeasureTheory.Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))`, `MeasureTheory.Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))`, and `Metric.hausdorffDist`

Four minor mathematical discrepancies identified in `arXiv:2608.24453` (a merged 2-dimensional eigenspace case in Proposition 0.2(v), a sign flip $\delta_{-\alpha(0)}$ vs. $\delta_{\alpha(0)}$ in Theorem 0.8(i), branch-shift synchronization around $\delta_{-\alpha_N(t)}$ rather than $\delta_q$ in Theorem 0.8(ii), and inverted upper/lower hitting-time multipliers in Lemma 0.9) are documented with compiling Lean counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2608_24453.lean`](Papers/arxiv_2608_24453/): Public umbrella re-exporting all 12 modules below.
- [`KuramotoModel.lean`](Papers/arxiv_2608_24453/KuramotoModel.lean): Homogeneous all-to-all Kuramoto vector field, global flows on $\mathbb{R}^N$ and $\mathbb{T}^N$, conserved mean phase, Jacobian operator, equilibrium classification (Definition 0.1), and Appendix A trigonometric identities (Lemma 0.1).
- [`SpectralAnalysis.lean`](Papers/arxiv_2608_24453/SpectralAnalysis.lean): Proposition 0.2 Parts (i)–(iv) — complete eigenvalue and eigenspace analysis for coherent, $1$-partially coherent, $J$-partially coherent, and $J$-partially incoherent equilibria.
- [`SpectralIncoherent.lean`](Papers/arxiv_2608_24453/SpectralIncoherent.lean): Proposition 0.2 Part (v) (general incoherent equilibria, Remark 0.1, and `counterexample_prop_spectral_v_dim_two`) and the independent Appendix B circulant-matrix proof for symmetric incoherent equilibria (Lemma 0.4).
- [`AnsatzAndIdentities.lean`](Papers/arxiv_2608_24453/AnsatzAndIdentities.lean): Continuous and discrete ansatz $\phi(\alpha, \beta, A, \xi)$, coupling coefficients $B_N(A, \beta)$ and $D_N(A, \beta)$, Lemma 0.3 (discrete ansatz identity), monotonicity and $2\pi$-spread Lemma 0.4, Appendix A Lemma 0.2 (first-integral expression for $A$) and Lemma 0.3 (partial derivatives of $\phi$), and Lemma 0.6 (limiting mean-phase constraint).
- [`OttAntonsenManifolds.lean`](Papers/arxiv_2608_24453/OttAntonsenManifolds.lean): Ott–Antonsen densities $f_{\alpha,\beta}$ and measures on $\mathbb{T}$, explicit reduced dynamics $\beta(t)$, $W_p$/$W_q$ monotonicity and equivalence on $\mathbb{T}$, and Lemma 0.10 (Wasserstein Lipschitz regularity of $(\alpha, \beta) \mapsto f_{\alpha, \beta}$).
- [`OttAntonsenSynchronization.lean`](Papers/arxiv_2608_24453/OttAntonsenSynchronization.lean): Theorem 0.8 Part (i) (exponential synchronization rates on $\mathcal{M}_{\mathrm{OA}}$ for $p > 1$ and $p = 1$, plus `counterexample_conv_rate_synchro_i_sign`) and Appendix C spectral analysis of the linearized mean-field operator on $L^1(\mathbb{T})$.
- [`UnstableManifold.lean`](Papers/arxiv_2608_24453/UnstableManifold.lean): Mean-phase reduction $\alpha_N(q, \beta, A)$, hypercube containment (Step 1 of Theorem 0.5), torus/Euclidean manifold parametrizations, and the globally Lipschitz coupled $\mathrm{SU}(1,1)$ Möbius cocycle flow.
- [`UnstableManifoldParam.lean`](Papers/arxiv_2608_24453/UnstableManifoldParam.lean): Global existence and uniqueness for the reduced 3D ODE system, forward inclusion $\mathcal{M} \subseteq W^{\mathrm{u}}(\theta^N_q)$ (Step 2), Cartesian parametrization $\hat{\phi}$ with rank-2 tangent space and disk injectivity (Step 3), and reverse inclusion $W^{\mathrm{u}}(\theta^N_q) \subseteq \mathcal{M}$ completing Theorem 0.5 (Step 4).
- [`ManifoldConvergence.lean`](Papers/arxiv_2608_24453/ManifoldConvergence.lean): Empirical-measure lift $\mu^N$, step-function lift $\mathrm{L}_N$, continuum-limit manifold $W^{\mathrm{u}}(y_{q-\pi})$, Theorem 0.7 ($O(1/N)$ convergence in $W_p$ Hausdorff distance and in $L^\infty$ and $L^p$ Hausdorff distance), and the subsequent $W_p$/$W_q$ Hausdorff equivalence remark.
- [`ReducedDynamicsEstimates.lean`](Papers/arxiv_2608_24453/ReducedDynamicsEstimates.lean): Global drift bound $|\alpha_N(t_2) - \alpha_N(t_1)| \le \pi / N$, Lemma 0.9 (sharp hitting-time bounds, exact $e^{Kt/2}$ Gronwall comparison on $[0, \tau_N]$, and the $\beta(0) = \beta_N(0) = 0$ case), plus `counterexample_estimate_finite_dim_parameters_upper`.
- [`FiniteSynchronization.lean`](Papers/arxiv_2608_24453/FiniteSynchronization.lean): Repaired Theorem 0.8 Part (ii) (circle-grid static bounds and exponential synchronization rates against $\delta_{-\alpha_N(t)}$ for $p > 1$ and $p = 1$) together with the even-$N$ counterexample family (`counterexample_conv_rate_synchro_ii_real_limit`, `counterexample_conv_rate_synchro_ii_wasserstein`, `counterexample_conv_rate_synchro_ii_wasserstein_one`).
- [`UniformMeanFieldLimit.lean`](Papers/arxiv_2608_24453/UniformMeanFieldLimit.lean): Theorem 0.11 (uniform-in-time mean-field limit for $\beta(0) \in (0, 1)$ and long-time limit on $[0, T_N]$ for $\beta(0) = 0$), Corollary 0.12 (quantitative $W_p$ and $W_1$ rates and the $\beta(0) = \beta_N(0) = 0$ $O(1/N)$ bound), closing log/Wasserstein inequalities, and the joint intended-domain non-vacuity witness `unif_MFL_nonvacuity_witness`.

## Source & Attribution

- **Title**: *Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold*
- **Author(s)**: Christian Kuehn, Giacomo Landi
- **Copyright**: Copyright © 2026 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24453 (`arXiv:2608.24453v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Mathematical Notes for `arXiv:2608.24453`

Source preprint: Christian Kuehn, Giacomo Landi, *Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold* (`arXiv:2608.24453`, submitted 2026-08-30).

During formalization, four mathematical statements in the compiled TeX were found to require minor corrections under the paper's standing assumptions. Each discrepancy is accompanied below by a compiling Lean 4 counterexample and the corresponding sharp repaired theorem in `Papers/arxiv_2608_24453/`.

---

### 1. Eigenspace Dimension in Proposition 0.2 Part (v) (`Spectral_Analysis.tex`)

- **Compiled statement**: Proposition 0.2(v) states that for a general incoherent equilibrium $\theta^\star$ (satisfying $\sum_{j=1}^N e^{i\theta^\star_j} = 0$ and not all pairwise differences in $\pi\mathbb{Z}$), the two positive eigenvalues
  $$\lambda_{2,3} = \frac{K}{2}\left(1 \pm \frac{1}{N}\left|\sum_{j=1}^N e^{2i\theta^\star_j}\right|\right)$$
  "both ... have a one-dimensional associated eigenspace."
- **Discrepancy**: Whenever $\sum_{j=1}^N e^{2i\theta^\star_j} = 0$ — which includes the paper's main symmetric incoherent equilibrium $\theta^N_q$ itself for every $N \ge 3$ — the two formulas coincide at $\lambda_2 = \lambda_3 = K/2$, forming a single eigenvalue with a **2-dimensional** eigenspace $\operatorname{span}\{\underline{c}, \underline{s}\}$ (as the paper itself observes in Remark 0.1 immediately afterward).
- **Compiling counterexample**: `Papers.arxiv_2608_24453.counterexample_prop_spectral_v_dim_two` in [`SpectralIncoherent.lean`](Papers/arxiv_2608_24453/SpectralIncoherent.lean) proves at $N = 3$, $K = 1$, $\theta^\star = \theta^3_0$ that all hypotheses of Proposition 0.2(v) hold while $\dim_{\mathbb{R}} \ker(DV(\theta^3_0) - \lambda_2 I) = 2 \neq 1$.
- **Repaired theorems**: In [`SpectralIncoherent.lean`](Papers/arxiv_2608_24453/SpectralIncoherent.lean), `eigenspace_pos_finrank_of_sum_ne_zero`, `eigenspace_neg_finrank_of_sum_ne_zero`, and `eigenspace_sup_of_sum_ne_zero` prove the 1-dimensional splitting whenever $\sum_j e^{2i\theta^\star_j} \neq 0$, while `eigenspace_half_of_sum_eq_zero` and `finrank_eigenspace_half_of_sum_eq_zero` prove the merged 2-dimensional eigenspace at $K/2$ whenever $\sum_j e^{2i\theta^\star_j} = 0$.

---

### 2. Sign of the Limiting Dirac Point in Theorem 0.8 Part (i) (`MFL_CL_connection.tex`)

- **Compiled statement**: Theorem 0.8 Part (i) states that for every $(\alpha(0), \beta(0)) \in [-\pi, \pi] \times (0, 1)$, the Ott–Antonsen trajectory $f_{\alpha(t),\beta(t)}\,\mathrm{d}\theta$ converges exponentially in $W_p$ ($p \ge 1$) towards $\delta_{\alpha(0)}$.
- **Discrepancy**: Because the Ott–Antonsen Poisson kernel is defined in `Intro.tex` as
  $$f_{\alpha,\beta}(\theta) = \frac{1}{2\pi}\frac{1-\beta^2}{1 - 2\beta\cos(\alpha + \theta) + \beta^2},$$
  the denominator attains its minimum $(1 - \beta)^2$ at $\alpha + \theta \equiv 0 \pmod{2\pi}$, i.e. at $\theta = -\alpha(0)$ rather than $\theta = \alpha(0)$. Consequently $f_{\alpha(0),\beta(t)}\,\mathrm{d}\theta \to \delta_{-\alpha(0)}$, which differs from $\delta_{\alpha(0)}$ whenever $2\alpha(0) \notin 2\pi\mathbb{Z}$.
- **Compiling counterexample**: `Papers.arxiv_2608_24453.counterexample_conv_rate_synchro_i_sign` in [`OttAntonsenSynchronization.lean`](Papers/arxiv_2608_24453/OttAntonsenSynchronization.lean) proves at $K = 1$, $\alpha(0) = \pi/2$, $\beta(0) = 1/2$ that for every $p \ge 1$,
  $$\lim_{t \to +\infty} W_p\big(f_{\pi/2,\beta(t)}\,\mathrm{d}\theta,\, \delta_{\pi/2}\big) = \pi > 0.$$
- **Repaired theorems**: `conv_rate_synchro_oa_gt_one` ($p > 1$) and `conv_rate_synchro_oa_one` ($p = 1$) in [`OttAntonsenSynchronization.lean`](Papers/arxiv_2608_24453/OttAntonsenSynchronization.lean) prove the exact exponential convergence rates to $\delta_{-\alpha(0)}$.

---

### 3. Limiting State in Theorem 0.8 Part (ii) (`MFL_CL_connection.tex`)

- **Compiled statement**: Theorem 0.8 Part (ii) asserts that for every $q \in \mathbb{T}^1$, $N \ge 3$, and $\theta(0) \in W^{\mathrm{u}}(\theta^N_q)$,
  $$\lim_{t \to +\infty} |\theta(t) - q\underline{1}| = 0,$$
  and that there exist constants $\tilde{D}_p > 0$ (independent of $N$) such that for all $t \in \mathbb{R}$, $W_p(\mu^N(\theta(t)), \delta_q)^p \le \tilde{D}_p\big(N^{-1} + \frac{1-\beta(0)^2}{\beta(0)^2} e^{-Kt/3}\big)$ ($p > 1$), with the analogous log-corrected bound for $p = 1$.
- **Discrepancy**:
  1. At the equilibrium itself ($\beta(0) = 0$), $\theta(t) \equiv \theta^N_q$ is stationary and the factor $(1 - \beta(0)^2)/\beta(0)^2$ is undefined; non-trivial convergence requires $\beta(0) > 0$ (and $t \ge 0$).
  2. Even for $\beta(0) > 0$ and $t \ge 0$, the proof drops the $+2\pi k_i$ branch shifts in $\varphi_i(\beta, A) = \phi_i(\alpha, \beta, A) + \alpha$. On $\mathbb{R}^N$, oscillators split into branches differing by $2\pi$ whose common circle limit is $-\alpha_N(\infty) \pmod{2\pi}$, which satisfies $N(\alpha_N(\infty) + q) \in 2\pi\mathbb{Z}$ (so $-\alpha_N(\infty) \equiv q + 2\pi m / N \pmod{2\pi}$) rather than $-\alpha_N(\infty) \equiv q \pmod{2\pi}$.
- **Compiling counterexamples**: In [`FiniteSynchronization.lean`](Papers/arxiv_2608_24453/FiniteSynchronization.lean), for every even $N = 2k \ge 4$ with $K = 1$, $q = 0$, $A(0) = 0$, $\beta(0) = 1/2$, we have $\alpha_N(t) \equiv \pi$ and $A_N(t) \equiv 0$, so the first $k$ oscillators converge in $\mathbb{R}^N$ to $-\pi$ and the last $k$ to $+\pi$ (`counterexample_even_real_limit`), while on $\mathbb{T}$ the empirical measure converges to $\delta_\pi$ at distance $\pi$ from $\delta_0$ (`counterexample_even_wasserstein_tendsto`):
  - `counterexample_conv_rate_synchro_ii_real_limit` ($N = 4$) refutes $\lim_{t \to +\infty} \|\theta(t) - q\underline{1}\| = 0$.
  - `counterexample_conv_rate_synchro_ii_wasserstein` (every $p \ge 1$) and `counterexample_conv_rate_synchro_ii_wasserstein_one` ($p = 1$) refute the existence of any $N$-independent constant $\tilde{D}_p > 0$ for the $\delta_q$ Wasserstein bounds.
- **Repaired theorems**: `conv_rate_synchro_finite_gt_one` ($p > 1$) and `conv_rate_synchro_finite_one` ($p = 1$) in [`FiniteSynchronization.lean`](Papers/arxiv_2608_24453/FiniteSynchronization.lean) prove the exact quantitative bounds against $\delta_{-\alpha_N(t)}$ for all $\beta_N(0) > 0$ and $t \ge 0$. Combined with the global drift bound $|\alpha_N(t_2) - \alpha_N(t_1)| \le \pi/N$ (`reduced3DSolution_alpha_sub_le` in [`ReducedDynamicsEstimates.lean`](Papers/arxiv_2608_24453/ReducedDynamicsEstimates.lean)), this completely recovers Theorem 0.11 and Corollary 0.12 in [`UniformMeanFieldLimit.lean`](Papers/arxiv_2608_24453/UniformMeanFieldLimit.lean).

---

### 4. Inverted Hitting-Time Multipliers in Lemma 0.9 (`MFL_CL_connection.tex`)

- **Compiled statement**: Lemma 0.9 asserts that the splitting time $\tau_N = \inf\{t \ge 0 : \beta(t) = \tilde{\beta} \text{ or } \beta_N(t) = \tilde{\beta}\}$ satisfies
  $$\frac{1}{K}\min\!\left\{L, \frac{1}{3} L_N\right\} \le \tau_N \le \frac{1}{K}\min\!\left\{L, \frac{4}{3} L_N\right\},$$
  where $L = \ln\frac{\tilde{\beta}^2(1-\beta(0)^2)}{\beta(0)^2(1-\tilde{\beta}^2)}$ and $L_N = \ln\frac{\tilde{\beta}^2(1-\beta_N(0)^2)}{\beta_N(0)^2(1-\tilde{\beta}^2)}$.
- **Discrepancy**: Integrating $\frac{\mathrm{d}}{\mathrm{d}t}\ln\frac{\beta_N^2}{1-\beta_N^2} = K B_N(A_N, \beta_N)$ using $\frac{1}{3} \le B_N \le \frac{4}{3}$ gives $\frac{K}{3} t_N \le L_N \le \frac{4K}{3} t_N$, which inverts to
  $$\frac{3}{4K} L_N \le t_N \le \frac{3}{K} L_N.$$
  The paper's proof placed the multipliers $1/3$ and $4/3$ on the wrong sides without taking reciprocals. Its lower bound $\frac{1}{3K} L_N$ remains valid (since $\frac{1}{3} < \frac{3}{4}$), whereas its upper bound $\frac{4}{3K} L_N$ fails whenever $B_N$ is close to $1/3$.
- **Compiling counterexample**: `Papers.arxiv_2608_24453.counterexample_estimate_finite_dim_parameters_upper` in [`ReducedDynamicsEstimates.lean`](Papers/arxiv_2608_24453/ReducedDynamicsEstimates.lean) proves at $K = 1$, $N = 3$, $A_3(0) = 0$, $\beta_3(0) = 4/5$, $\beta(0) = 1/10$, $\tilde{\beta} = 9/10$ that $B_3(0, \beta) = (1 + \beta + \beta^2)^{-1} \le 25/61$ on $[4/5, 9/10]$, yielding $\tau_3 \ge \frac{61}{25} L_3 > \frac{4}{3} L_3 = \min\{L, \frac{4}{3} L_3\}$.
- **Repaired theorem**: `splittingTime_bounds` in [`ReducedDynamicsEstimates.lean`](Papers/arxiv_2608_24453/ReducedDynamicsEstimates.lean) proves the sharp two-sided bounds $\frac{1}{K}\min\{L, \frac{3}{4} L_N\} \le \tau_N \le \frac{1}{K}\min\{L, 3 L_N\}$ (along with the paper's weaker lower bound $\frac{1}{K}\min\{L, \frac{1}{3} L_N\} \le \tau_N$), which also yields an $N$-independent Gronwall constant in `estimate_finite_dim_parameters` and suffices for all downstream applications in [`UniformMeanFieldLimit.lean`](Papers/arxiv_2608_24453/UniformMeanFieldLimit.lean).
