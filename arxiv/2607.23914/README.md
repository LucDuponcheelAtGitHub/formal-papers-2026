# Formalization of `arXiv:2607.23914`: *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor repairable statement discrepancies in `arXiv:2607.23914v2` were identified during
formalization; for both, we prove genuine-carrier counterexamples to the literal printed sub-claims
together with the adjusted formulations and all downstream theorems (Theorem 3.3 and Theorem 5.1):

1. **Lemma 6.1 (`sections/proofs.tex:106-108` & `142-144`)**: The bound
   $\mathbb{E}|\rho_k|^3 \le C \exp(3\alpha k/d) / d^{3/2}$ requires $\alpha > 0$; for $\alpha < 0$
   and $\delta > 0$, persistent $O(1/d)$ Gaussian step noise keeps $\inf_{k \ge 1} \mathbb{E}|\rho_k|^3 > 0$
   while $\exp(3\alpha k/d) \to 0$ as $k \to \infty$
   (`Papers.arxiv_2607_23914.counterexample_uniform_bounds_rho_neg_alpha`). For $\alpha > 0$, the
   exponential bound holds (`Papers.arxiv_2607_23914.lemma_uniform_bounds_rho_pos_alpha`), while
   for $\alpha < 0$ ($d > 4|\alpha|$) the sharp uniform bound $\mathbb{E}|\rho_k|^3 \le C / d^{3/2}$
   holds (`Papers.arxiv_2607_23914.lemma_uniform_bounds_rho_neg_alpha`) and yields Theorem 3.3
   (`Papers.arxiv_2607_23914.thm_alpha0`).
2. **Lemma 6.8, unfolded spherical recursion (`sections/proofs.tex:527-529`)**:
   The unfolded spherical recursion prints $\frac{1}{d^2}\sum_{k=1}^n R_k^{\mathrm{sph}}$ without
   the geometric weights $c_d^{n-k}$ (`Papers.arxiv_2607_23914.counterexample_BAGJ_unfolded_missing_weight`,
   `Papers.arxiv_2607_23914.exists_counterexample_BAGJ_unfolded_missing_weight`). Restoring
   $c_d^{n-k}$ (`Papers.arxiv_2607_23914.sphericalOjaOverlap_unfolded`,
   `Papers.arxiv_2607_23914.lemma_BAGJ_recursion`) preserves all downstream spherical Oja results,
   including Theorem 5.1 (`Papers.arxiv_2607_23914.thm_BAGJ`).

Full details are documented below.

### Formalization notes for `arXiv:2607.23914v2`

- **Paper**: Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*,
  `arXiv:2607.23914v2` (`math.ST`, 2026), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/).

During the Lean 4 formalization of `arXiv:2607.23914v2` (proved under standard Lean axioms), two
minor, locally repairable statement discrepancies were identified in Section 6 (`sections/proofs.tex`).
Neither affects the validity of any main theorem in the paper (Theorem 3.3, Theorem 3.4,
Theorem 3.5, Theorem 3.6, or Theorem 5.1). Both discrepancies, their counterexamples on
the canonical streaming probability space, and their adjusted formulations are formalized in
`namespace Papers.arxiv_2607_23914`.

---

### 1. Sign Condition on $\alpha$ in Lemma 6.1 (`sections/proofs.tex:106-108`)

#### Printed statement
In `sections/proofs.tex` (lines 106–108), Lemma 6.1 states that there exists
a constant $C > 0$ such that for all $k \ge 1$,
$$\mathbb{E}|\rho_k|^3 \le \frac{C \exp(3\alpha k / d)}{d^{3/2}},$$
prior to restricting to $\alpha > 0$, and lines 142–144 apply this bound directly when $\alpha < 0$
to deduce Theorem 3.3.

#### Issue
In the proof of Lemma 6.1:
- Line 122 sums the geometric series $\sum_{l=0}^{k-1} c_d^{2l} = (c_d^{2k} - 1)/(c_d^2 - 1)$ and
  writes $(c_d^{2k} - 1)/(c_d^2 - 1) \le C d \exp(2\alpha k / d)$ using $c_d^2 - 1 \approx 2\alpha/d$,
  which reverses sign when $\alpha < 0$ (since $c_d^{2k} - 1 < 0$ and $c_d^2 - 1 < 0$, the ratio
  converges to $1/(1 - c_d^2) \approx d / (2|\alpha|) > 0$ rather than decaying like
  $d \exp(2\alpha k / d) \to 0$).
- Line 136 similarly uses $\exp(2\alpha/d) - 1 \ge 2\alpha/d > 0$ in the denominator.

For any fixed $d \ge 2$, $\theta \in \mathbb{R}$, and $\delta > 0$ with $\alpha = \delta(\theta^2 - \delta/2) < 0$,
the right-hand side $C \exp(3\alpha k / d) / d^{3/2}$ tends to $0$ as $k \to \infty$, whereas each
streaming step injects fresh non-degenerate Gaussian noise of scale $\delta / d$, keeping
$\inf_{k \ge 1} \mathbb{E}|\rho_k|^3$ strictly positive.

#### Formalized counterexample and adjusted formulation
- **Uniform positive lower bound & counterexamples** (`Papers/arxiv_2607_23914/Counterexamples.lean`):
  - `Papers.arxiv_2607_23914.exists_pos_lower_bound_integral_abs_cube`: for every $d \ge 2$,
    $\theta \in \mathbb{R}$, $\delta > 0$, and unit spike $v_0 \in \mathbb{R}^d$, there exists
    $c > 0$ independent of $k$ such that $c \le \mathbb{E}[|\rho_k|^3]$ for all $k \ge 1$ under
    `streamingMeasure θ v₀`.
  - `Papers.arxiv_2607_23914.counterexample_uniform_bounds_rho_neg_alpha`: refutes the existence
    of $C > 0$ satisfying $\mathbb{E}[|\rho_k|^3] \le C \exp(3\alpha k / d) / d^{3/2}$ for all
    $k \ge 1$ whenever $\alpha < 0$ and $\delta > 0$.
  - `Papers.arxiv_2607_23914.counterexample_uniform_bounds_rho_d2_theta1_delta3`: concrete
    specialization at $d = 2, \theta = 1, \delta = 3$ ($\alpha = -3/2 < 0$).
- **Adjusted formulation & preservation of Theorem 3.3** (`Papers/arxiv_2607_23914/MomentBounds.lean`,
  `Papers/arxiv_2607_23914/SubcriticalAndMartingale.lean`):
  - For $\alpha > 0$ ($0 < \delta < 2\theta^2$), the printed exponential bound holds for all
    $d \ge 2$ and $k \ge 0$: `Papers.arxiv_2607_23914.lemma_uniform_bounds_rho_pos_alpha` (and
    spherical counterpart `Papers.arxiv_2607_23914.spherical_uniform_bounds_rho_pos_alpha`).
  - For $\alpha < 0$ ($\delta > 2\theta^2$) and $d > 4|\alpha|$ (hence all sufficiently large $d$),
    the linear contraction factor $1 + 2\alpha/d \in (-1, 1)$ balances the $O(1/d^2)$ noise
    variance to give the uniform-in-$k$ bounds $\mathbb{E}[\rho_k^2] \le C / d$
    (`Papers.arxiv_2607_23914.ojaOverlap_sq_moment_bound_neg_alpha`) and
    $\mathbb{E}[|\rho_k|^3] \le C / d^{3/2}$
    (`Papers.arxiv_2607_23914.lemma_uniform_bounds_rho_neg_alpha`).
  - Consequently, $\mathbb{E}[\rho_{n_d}^2] \le C / d \to 0$ as $d \to \infty$ for every schedule
    $n_d$, proving Theorem 3.3 (`Papers.arxiv_2607_23914.thm_alpha0`) in full generality.

---

### 2. Omitted Geometric Weights in the Unfolded Recursion of Lemma 6.8 (`sections/proofs.tex:527-529`)

#### Printed statement
In Lemma 6.8 (`sections/proofs.tex`, lines 527–529), unfolding the one-step
spherical Oja recursion
$$\rho_k^{\mathrm{sph}} = \rho_{k-1}^{\mathrm{sph}}\left(1 + \frac{\alpha}{d}\right) - \frac{\beta (\rho_{k-1}^{\mathrm{sph}})^3}{d} + \frac{M_k^{\mathrm{sph}}}{d} + \frac{R_k^{\mathrm{sph}}}{d^2}$$
is written as
$$\rho_n^{\mathrm{sph}} = c_d^n \rho_0^{\mathrm{sph}} - \frac{\beta}{d}\sum_{k=1}^n c_d^{n-k}(\rho_{k-1}^{\mathrm{sph}})^3 + \frac{1}{d}\sum_{k=1}^n c_d^{n-k} M_k^{\mathrm{sph}} + \frac{1}{d^2}\sum_{k=1}^n R_k^{\mathrm{sph}},$$
without the factor $c_d^{n-k}$ inside the final remainder sum (compare the unfolded recursion in
Lemma 3.2, `sections/main_results.tex:66`, which includes $c_d^{n-k}$).

#### Issue
At $n = 2$, unfolding the one-step recursion twice multiplies the $k = 1$ remainder term
$R_1^{\mathrm{sph}} / d^2$ by $c_d = 1 + \alpha/d$. Omitting $c_d^{n-k}$ drops the term
$(\alpha / d^3) R_1^{\mathrm{sph}}$, which is non-zero with positive probability whenever
$\alpha \ne 0$.

#### Formalized counterexample and adjusted formulation
- **Counterexample & witness** (`Papers/arxiv_2607_23914/Counterexamples.lean`):
  - `Papers.arxiv_2607_23914.counterexample_BAGJ_unfolded_missing_weight` and
    `Papers.arxiv_2607_23914.exists_counterexample_BAGJ_unfolded_missing_weight`: at $d = 2$,
    $\theta = 2$, $\delta = 6$ ($\alpha = 6 > 0, \beta = 96 > 0$) on
    `(StreamingSpace 2, streamingMeasure 2 stdUnitTwo)`, for any integrable martingale difference
    $M_k$ and remainder $R_k$ satisfying the one-step recursion a.s., the unweighted $n = 2$
    identity fails on a set of positive probability.
- **Adjusted formulation & preservation of Theorem 5.1** (`Papers/arxiv_2607_23914/SphericalRecursion.lean`,
  `Papers/arxiv_2607_23914/SupercriticalAndBAGJ.lean`):
  - Restoring the geometric weights $\frac{1}{d^2}\sum_{k=m+1}^n c_d^{n-k} R_k^{\mathrm{sph}}$
    yields the exact unfolded identity for all $m \le n$
    (`Papers.arxiv_2607_23914.sphericalOjaOverlap_unfolded`,
    `Papers.arxiv_2607_23914.sphericalOjaOverlap_unfolded_zero`,
    `Papers.arxiv_2607_23914.lemma_BAGJ_recursion`).
  - Because $c_d^{n-k} \ge 0$ satisfies the same upper bound $\exp(\alpha(n-k)/d)$ as in ordinary
    Oja, all asymptotic bounds and Theorem 5.1 (`Papers.arxiv_2607_23914.thm_BAGJ`) hold
    unchanged.

## Source & Attribution

- **Title**: *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
- **Author(s)**: Apratim Dey
- **Copyright**: Copyright © 2026 Apratim Dey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23914 (`arXiv:2607.23914v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2607.23914v2` inside
`namespace Papers.arxiv_2607_23914`, proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry` placeholders.

The paper studies online principal component analysis (Oja's streaming algorithm with constant
rescaled step size $\delta / d$ and uniform initialization $\hat v_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$)
in the Johnstone rank-one spiked covariance model $\Sigma = \theta^2 v_0 v_0^\top + I_d$ with
i.i.d. Gaussian observations $X_k \sim \mathcal{N}(0, \Sigma)$:

1. **Step-size failure regime (Theorem 3.3)**: When $\alpha = \delta(\theta^2 - \delta/2) < 0$
   (i.e. $\delta > 2\theta^2$), the overlap $\rho_{n_d} = \langle \hat v_{n_d}, v_0 \rangle$
   converges to $0$ in probability for any sample schedule $n_d$.
2. **Sharp $d \log d$ phase transition (Theorems 3.4 and 3.5)**: When
   $\alpha > 0$ (i.e. $0 < \delta < 2\theta^2$), setting $\gamma_* = 1 / (2\alpha)$ and
   $\rho_* = \sqrt{\alpha / \beta}$ with $\beta = \delta\theta^2(1 + \delta/2)$, if
   $n_d / (d \log d) \to \gamma$:
   - $\gamma < \gamma_* \implies \rho_{n_d} \stackrel{p}{\to} 0$,
   - $\gamma > \gamma_* \implies |\rho_{n_d}| \stackrel{p}{\to} \rho_*$.
3. **Critical-window distribution (Theorem 3.6) and normalizing transformation (Section 4)**:
   At $n_d = \lfloor \gamma_* d \log d + \eta d \rfloor$ ($\eta \in \mathbb{R}$),
   $$|\rho_{n_d}| \stackrel{d}{\to} \frac{\rho_* \exp(\alpha\eta) |G|}{\sqrt{\rho_*^4 + \exp(2\alpha\eta) G^2}}, \qquad G \sim \mathcal{N}(0, 1),$$
   and at $\eta = 0$ ($n_* = \lfloor \gamma_* d \log d \rfloor$), the transformation
   $T(\hat\rho, \rho) = \hat\rho \rho^2 / \sqrt{\rho^2 - \hat\rho^2}$ satisfies both
   $T(\rho_{n_*}, \rho_*) \stackrel{d}{\to} G$ and $|T(\rho_{n_*}, \rho_*)| \stackrel{d}{\to} |G|$.
4. **Spherical-gradient Oja equivalence (Theorem 5.1)**: Replacing the Euclidean loss gradient by
   the Riemannian spherical gradient yields identical $\gamma_*$, $\rho_*$, and critical-window
   overlap law.

Note on high-dimensional indexing: because the unit sphere $\mathbb{S}^{d-1}$ is empty at $d = 0$
and $d - 2$ chi-squared degrees of freedom require $d \ge 2$, asymptotic theorems as $d \to \infty$
index the family of probability spaces $(\Omega_d, P_d)$ over `d : {d : ℕ // 2 ≤ d}` along
`Filter.atTop`, ensuring every factor space is genuinely inhabited (witnessed end-to-end on the
canonical infinite-product space `(StreamingSpace d, streamingMeasure θ (v₀ d))` in
`Papers.arxiv_2607_23914.canonicalStreaming_phase_transition_witness`).

---

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2607_23914.lean` | Umbrella module re-exporting all leaf modules |
| `Papers/arxiv_2607_23914/Defs.lean` | `spikedCov`, `alpha`, `beta`, `gammaStar`, `rhoStar`, `gammaBBP`, `criticalLimit`, `criticalTransform`, ordinary and spherical Oja iterates and exact one-step overlap recursions |
| `Papers/arxiv_2607_23914/FiltrationAndProb.lean` | Orthogonal unit-vector decomposition `orthoUnitVec`, natural filtration `streamingFiltration`, and `TendstoInProb` |
| `Papers/arxiv_2607_23914/ParametersAndODE.lean` | Behavior of $\gamma_*$ and $\rho_*$ (Lemmas 3.7 and 3.8), discrete Gronwall inequality (Lemma 6.4), logistic ODE solution (Lemma 6.5) and Taylor/Lipschitz bounds, critical-profile identities |
| `Papers/arxiv_2607_23914/ComponentIndependence.lean` | Joint Gaussian / $\chi^2_{d-2}$ laws and independence of $(A_k, C_k, \|D_k\|^2)$ (Lemma 3.1), i.i.d. simplified martingale increments, uniform polynomial moment bounds |
| `Papers/arxiv_2607_23914/SphereInitLimit.lean` | Exact moments $\mathbb{E}[\rho_0^2] = 1/d$ and $\mathbb{E}[\rho_0^4] = 3/(d(d+2))$, $\sqrt{d}\,\rho_0 \stackrel{d}{\to} \mathcal{N}(0, 1)$, canonical space `(StreamingSpace d, streamingMeasure θ v₀)` |
| `Papers/arxiv_2607_23914/MainRecursion.lean` | Stochastic recursion and unfolded identity for ordinary Oja (Lemma 3.2) |
| `Papers/arxiv_2607_23914/SphericalRecursion.lean` | Stochastic recursion and repaired weighted unfolded identity for spherical Oja (Lemma 6.8) |
| `Papers/arxiv_2607_23914/Counterexamples.lean` | Genuine-carrier counterexamples on `(StreamingSpace d, streamingMeasure θ v₀)` for the two minor statement discrepancies in `arXiv:2607.23914v2` |
| `Papers/arxiv_2607_23914/MomentBounds.lean` | Uniform second, third, and fourth overlap moment bounds for $\alpha > 0$ and repaired uniform $O(d^{-3/2})$ bounds for $\alpha < 0$ (Lemma 6.1) |
| `Papers/arxiv_2607_23914/SubcriticalAndMartingale.lean` | Negative-drift failure (Theorem 3.3), subcritical phase (Theorem 3.4), martingale simplification (Lemma 6.2), subcritical-boundary error negligibility |
| `Papers/arxiv_2607_23914/GaussianLeadingSum.lean` | Deterministic scaling asymptotics, Lyapunov CLT for the simplified martingale sum, and joint Gaussian limit $U_d + W_d \stackrel{d}{\to} \mathcal{N}(0, 1 + \gamma_* \delta^2(\theta^2 + 1))$ |
| `Papers/arxiv_2607_23914/ODETracking.lean` | Logistic ODE tracking (Lemma 6.6), $\log\log d$ error decay, and supercritical Lyapunov energy drift |
| `Papers/arxiv_2607_23914/CriticalPhase.lean` | Subcritical-boundary Gaussian limit (Lemma 6.3), critical phase (Theorem 3.6), and Section 4 transformation $T(\rho_{n_*}, \rho_*)$ |
| `Papers/arxiv_2607_23914/SupercriticalAndBAGJ.lean` | Upper-critical boundary (Lemma 6.7), supercritical phase (Theorem 3.5), complete spherical Oja theorem (Theorem 5.1), and canonical witness |

---

## Source-to-Lean Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2607_23914`.

| Source Item (`arXiv:2607.23914v2`) | Location | Lean 4 Declaration(s) |
|---|---|---|
| Oja update & exact overlap recursion | `sections/intro.tex:12-16`, `sections/main_results.tex:11-29` | `ojaUnnormStep`, `ojaStep`, `ojaIterate`, `ojaUnnormIterate`, `ojaOverlap`, `ojaOverlap_succ`, `norm_sq_ojaUnnormStep`, `inner_sphere_decomp` |
| Parameters $\alpha, \beta, \gamma_*, \rho_*, \gamma_{\mathrm{BBP}}$ | `sections/main_results.tex:58, 88-91, 189` | `spikedCov`, `alpha`, `beta`, `gammaStar`, `rhoStar`, `gammaBBP`, `gammaStar_eq_inv`, `rhoStar_eq_sqrt`, `variance_mul_rhoStar_sq` |
| **Lemma 3.1**: mutual independence & $\mathcal{N}(0,\theta^2+1), \mathcal{N}(0,1), \chi^2_{d-2}$ laws of $(A_k, C_k, \|D_k\|^2)$ independent of $\mathcal{F}_{k-1}$ | `sections/main_results.tex:46-51`, `sections/proofs.tex:4-47` | `lemma_Xk_components_indep_joint`, `hasLaw_compA`, `hasLaw_compC`, `hasLaw_compD_norm_sq`, `iIndepFun_compA_compC_compD`, `indepFun_past_triple` |
| **Lemma 3.2**: one-step recursion, martingale difference & moment bounds, unfolded recursion | `sections/main_results.tex:57-68`, `sections/proofs.tex:51-101` | `ojaMartingaleDiff`, `ojaRemainder`, `ojaOverlap_main_recursion`, `condExp_ojaMartingaleDiff_eq_zero`, `ojaMartingaleDiff_moment_bound`, `ojaRemainder_moment_bound`, `ojaOverlap_unfolded`, `lemma_main_recursion` |
| **Theorem 3.3**: $\langle \hat v_n, v_0 \rangle \stackrel{p}{\to} 0$ when $\alpha < 0$ | `sections/main_results.tex:78-83`, `sections/proofs.tex:142-145` | `thm_alpha0` (spherical counterpart: `thm_alpha0_spherical`) |
| **Theorem 3.4**: $\gamma < \gamma_* \implies \rho_n \stackrel{p}{\to} 0$ | `sections/main_results.tex:95-100`, `sections/proofs.tex:191-235` | `thm_subcritical` (spherical counterpart: `spherical_subcritical`) |
| **Theorem 3.5**: $\gamma > \gamma_* \implies |\rho_n| \stackrel{p}{\to} \rho_*$ | `sections/main_results.tex:103-108`, `sections/proofs.tex:500-516` | `thm_supercritical` (spherical counterpart: `spherical_supercritical`) |
| **Theorem 3.6**: critical-window overlap distribution at $n = \lfloor \gamma_* d \log d + \eta d \rfloor$ | `sections/main_results.tex:115-120`, `sections/proofs.tex:439-461` | `criticalIndex`, `criticalLimit`, `thm_critical`, `thm_critical_gammaStar`, `thm_critical_signed`, `thm_critical_signed_of_abs_sub_le` |
| **Lemma 3.7**: unique minimum of $\delta \mapsto \gamma_*(\theta,\delta)$ at $\delta_* = \theta^2$ with value $\gamma_{\mathrm{BBP}} = 1/\theta^4$; strict antitonicity in $\theta$ | `sections/main_results.tex:139-147` | `gammaStar_unique_min`, `gammaStar_optimal_value`, `gammaStar_strictAnti_theta`, `gammaStar_optimal_strictAnti` |
| **Lemma 3.8**: monotonicity & boundary values of $\rho_*(\theta,\delta)$ and antitonicity of $\theta \mapsto \rho_*(\theta, \theta^2)$ | `sections/main_results.tex:155-169` | `rhoStarExt`, `rhoStarExt_zero`, `rhoStarExt_two_mul_sq`, `rhoStarExt_strictAnti_delta`, `rhoStar_strictAnti_delta`, `rhoStar_strictMono_theta`, `rhoStar_optimal_eq`, `rhoStar_optimal_strictAnti` |
| **Section 4 Normalizing Transformation** $T(\hat\rho, \rho)$: $T(\rho_{n_*}, \rho_*) \stackrel{d}{\to} G$ and $|T(\rho_{n_*}, \rho_*)| \stackrel{d}{\to} |G|$ | `sections/empirics.tex:23-28`, `sections/BAGJ.tex:55` | `criticalTransform`, `criticalTransform_criticalLimit_zero`, `tendstoInDistribution_criticalTransform`, `tendstoInDistribution_abs_criticalTransform`, `spherical_tendstoInDistribution_criticalTransform`, `spherical_tendstoInDistribution_abs_criticalTransform` |
| Spherical Oja update & **Theorem 5.1** | `sections/BAGJ.tex:18-49`, `sections/proofs.tex:563-569` | `sphericalGradLoss`, `sphericalOjaUnnormStep`, `sphericalOjaStep`, `sphericalOjaIterate`, `sphericalOjaOverlap`, `sphericalOjaOverlap_succ`, `thm_BAGJ`, `spherical_subcritical`, `spherical_supercritical`, `spherical_critical_gammaStar`, `spherical_critical`, `spherical_critical_signed` |
| **Lemma 6.1**: uniform bound on $\mathbb{E}|\rho_k|^3$ *(repaired; see [Formalization Notes](#formalization-notes))* | `sections/proofs.tex:106-138` | Positive $\alpha$: `lemma_uniform_bounds_rho_pos_alpha`, `spherical_uniform_bounds_rho_pos_alpha` (plus $L^2$/$L^4$ bounds `ojaOverlap_sq_moment_bound_pos_alpha`, `ojaOverlap_pow_four_moment_bound_pos_alpha`); Negative $\alpha$: `lemma_uniform_bounds_rho_neg_alpha`, `ojaOverlap_sq_moment_bound_neg_alpha`; Counterexamples: `counterexample_uniform_bounds_rho_neg_alpha`, `counterexample_uniform_bounds_rho_d2_theta1_delta3` |
| **Lemma 6.2**: $(1/d)\sum c_d^{n-k}(M_k - \tilde M_k) \stackrel{p}{\to} 0$ for $\limsup n/(d\log d) \le \gamma_*$ | `sections/proofs.tex:148-177` | `ojaSimpleMartingaleDiff`, `integral_sq_martingale_diff_sum_le`, `lemma_martingale_simplified`, `spherical_martingale_simplified` |
| **Lemma 6.3**: $\exp(\alpha t_d)\rho_{n_-} \stackrel{d}{\to} \mathcal{N}(0, 1 + \gamma_*\delta^2(\theta^2+1))$ | `sections/proofs.tex:245-313` | `subcriticalIndex`, `tendstoInDistribution_sqrt_mul_init_overlap`, `tendstoInDistribution_simplifiedMartingale_sum`, `tendstoInDistribution_init_plus_simplifiedMartingale`, `oja_scaled_error_terms_tendstoInProb`, `lemma_exact_behavior_rho_subcritical`, `spherical_exact_behavior_rho_subcritical` |
| **Lemma 6.4**: discrete Gronwall inequality | `sections/proofs.tex:332-343` | `discrete_gronwall_le` |
| **Lemma 6.5**: closed-form solution of $d\rho/dt = \rho(\alpha - \beta\rho^2)$ | `sections/proofs.tex:351-370` | `logisticDrift`, `logisticOdeSol`, `hasDerivAt_logisticOdeSol`, `lemma_ODE_solution` |
| **Lemma 6.6**: $\mathbb{E}|\rho_{n_- + k} - \rho(k/d)| \le C(\sqrt{t_d/d} + t_d/d)\exp(C t_d)$ for $k \le 2 t_d d$ | `sections/proofs.tex:374-424` | `oja_ode_tracking_step`, `lemma_ode_tracking_of_le_mul`, `lemma_ode_tracking`, `spherical_ode_tracking`, `tendsto_log_log_ode_error` |
| **Lemma 6.7**: $|\rho_{n_+}| \stackrel{p}{\to} |\rho_*|$ at $n_+ = \lfloor \gamma_* d \log d + t_d d \rfloor$ | `sections/proofs.tex:473-488` | `upperCriticalIndex`, `lemma_critical_upper_boundary`, `lemma_critical_upper_boundary_abs`, `lemma_critical_upper_boundary_signed`, `spherical_critical_upper_boundary`, `spherical_critical_upper_boundary_signed` |
| **Lemma 6.8**: spherical Oja stochastic recursion & unfolded form *(repaired; see [Formalization Notes](#formalization-notes))* | `sections/proofs.tex:522-558` | `sphericalOjaMartingaleDiff`, `sphericalOjaRemainder`, `sphericalOjaOverlap_main_recursion`, `sphericalOjaOverlap_unfolded`, `lemma_BAGJ_recursion`; Counterexamples: `counterexample_BAGJ_unfolded_missing_weight`, `exists_counterexample_BAGJ_unfolded_missing_weight` |

*(Note: Empirical Monte Carlo simulation descriptions and figure plots in Sections 3–5 carry no
additional mathematical theorem obligations beyond Lemma 3.7, Lemma 3.8, Theorem 5.1, and the
Section 4 transformation limits formalized above.)*

---
