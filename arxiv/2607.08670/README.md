# Sharp Bounds for Stochastic Proximal and Projection Estimators via Radial Dominance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches**, *Sharp bounds for
stochastic proximal and projection estimators via radial dominance* (`arXiv:2607.08670v2`).

## Formalization Notes

The notes below record four minor statement and proof discrepancies encountered while formalizing
Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and
projection estimators via radial dominance* (`arXiv:2607.08670v2`,
`Rate.tex`). In each case, the Lean 4 formalization includes both a
verified counterexample to the literal text on Euclidean carriers satisfying the paper's standing
hypotheses and a proof of the repaired mathematical statement under standard Lean axioms.

### 1. Positivity of the Gibbs Partition Integral in the Abstract and General Bounds

- **Source location**: `Rate.tex` (`arXiv:2607.08670v2`), Section 4,
  Theorem 4.1 (lines 574–601, proof lines 693–704) and Theorem 4.5 (lines 753–789).
- **Observation**: In Section 2 (lines 295–298 and 338–340) and Section 5 (Theorem 5.1, line 911),
  the authors explicitly require $\int_{\mathbb{R}^n} e^{-g(y)/\delta}\,dy > 0$ or
  $\mathrm{int}(\mathrm{dom}\,f) \neq \emptyset$. In Theorem 4.1, however, this positivity
  requirement is omitted from the hypotheses, and assertion (i) states that $\mu_\delta$ is well
  defined solely from properness, lower semicontinuity, $G(0) = 0$, unique minimizer at $0$, and
  radial $\psi$-dominance (with lines 698–704 proving only the upper bound
  $\int_{\mathbb{R}^n} e^{-G(z)/\delta}\,dz \le \omega_{n-1} M_\psi < \infty$). Likewise, Theorem
  4.5 omits positivity of $\int_{\mathbb{R}^n} e^{-F_x(y)/\delta}\,dy$. For the singleton indicator
  $G = \iota_{\{0\}}$ on $\mathbb{R}^n$ ($n \ge 1$), $G$ is proper, lower semicontinuous, convex,
  satisfies $G(0) = 0$ with strict unique minimizer at $0$, and is radially $\psi$-dominated for
  every admissible profile $\psi$, yet $\int_{\mathbb{R}^n} e^{-G(z)/\delta}\,dz = 0$. Similarly,
  for any $p_0 \in \mathbb{R}^n$, taking $f = \iota_{\{p_0\}}$ at $x = p_0$ satisfies every
  hypothesis stated in Theorem 4.5 while both the proximal Gibbs partition integral and the
  Gaussian normalizing denominator of $m_\delta(p_0; f)$ vanish.
- **Counterexamples**:
  - `Papers.arxiv_2607_08670.erratum_zero_partition_counterexample` (`AbstractBound.lean`)
  - `Papers.arxiv_2607_08670.erratum_general_theorem_zero_partition` (`WeakConvexRate.lean`)
- **Resolution**: `abstractRadialDominance_wellPosed` and `norm_gibbsBarycenter_le` include the
  positivity hypothesis `0 < gibbsPartition G δ`, while `norm_proxEstimator_sub_le` and
  `norm_proxEstimator_sub_le_of_nonempty_interior` formulate Theorem 4.5 under either
  `0 < gibbsPartition (proxEnergy f lam x) δ` or `(interior {y | f y ≠ ⊤}).Nonempty` (verified
  sufficient in `proxEnergy_sub_gibbsPartition_pos_of_nonempty_interior`).

### 2. Unique Minimizer at the Origin in the Extremal Cone Sharpness Construction

- **Source location**: `Rate.tex` (`arXiv:2607.08670v2`), Section 4,
  proof of Theorem 4.1(iii) (lines 727–751) and Theorem 4.5(ii) (lines 776–778).
- **Observation**: To witness optimality within the class of Theorem 4.1 (which assumes a unique
  minimizer at $0$), line 731 defines $G_\alpha(z) := \psi(\|z\|) + \iota_{C_\alpha}(z)$. Because an
  admissible profile $\psi$ is only required to be convex, nondecreasing, satisfy $\psi(0) = 0$, and
  have $\int_0^\infty r^{n-1} e^{-\psi(r)/\delta}\,dr < \infty$, $\psi$ may vanish identically on
  $[0, 1]$ — for example $\psi(r) = \max(r - 1, 0)^2$. For such a profile, $G_\alpha(z) = 0$ on the
  entire truncated cone $\{z \in C_\alpha : \|z\| \le 1\}$, so $0$ is not the unique minimizer of
  $G_\alpha$.
- **Counterexample**:
  - `Papers.arxiv_2607_08670.erratum_cone_nonunique_minimizer` (`AbstractBound.lean`)
- **Resolution**: Adding an arbitrarily small linear radial term $\eta \|z\|$ ($\eta > 0$) yields
  $G_{\alpha,\eta}(z) := \psi(\|z\|) + \eta \|z\| + \iota_{C_\alpha}(z)$, which preserves radial
  $\psi$-dominance, restores a strict unique minimizer at $0$ together with positive partition
  mass, and converges to $\mathbb{E}[\widetilde{R}]$ as $\eta \downarrow 0$ and $\alpha \downarrow 0$
  (`exists_sharp_gibbsBarycenter` and `general_theorem_sharpness` in `AbstractBound.lean`).

### 3. Scaling Factor in the Jacobian Loewner Upper Bound

- **Source location**: `Rate.tex` (`arXiv:2607.08670v2`), Section 6.1,
  Proposition 6.1(i) (lines 1319–1321).
- **Observation**: The displayed formula in Proposition 6.1(i) writes
  $$Dm_\delta(x; f) = \frac{1}{\delta \lambda} \mathrm{Cov}_{\sigma_\delta}(Y) \preceq \frac{\delta \lambda}{1 - \lambda \rho} I.$$
  Here $\frac{\delta \lambda}{1 - \lambda \rho} I$ is the upper bound for
  $\mathrm{Cov}_{\sigma_\delta}(Y)$ itself; multiplying by $\frac{1}{\delta \lambda}$ yields the
  dimensionless upper bound $\frac{1}{1 - \lambda \rho} I$, as written in the authors' proof at
  line 1348 ($0 \preceq Dm_\delta(x; f) \preceq \frac{1}{1 - \lambda \rho} I$). For $n = 1$,
  $f \equiv 0$, $\rho = 0$, $\lambda = 1$, and $\delta = 1/2$, one has $m_{1/2}(x; 0) = x$ and
  $Dm_{1/2}(0; 0) = 1 > 1/2 = \frac{\delta \lambda}{1 - \lambda \rho}$.
- **Counterexample**:
  - `Papers.arxiv_2607_08670.erratum_nonexpansive_upper_bound_counterexample`
    (`BarycentricOperator.lean`)
- **Resolution**: The exact identity $Dm_\delta(x; f) = \frac{1}{\delta \lambda}\mathrm{Cov}_{\sigma_\delta}(Y)$
  and the sharp Loewner bounds $0 \preceq Dm_\delta(x; f) \preceq \frac{1}{1 - \lambda \rho} I$ are
  proved in `fderiv_proxEstimator_apply`, `inner_fderiv_proxEstimator_nonneg_and_le`,
  `fderivMatrix_proxEstimator_eq_inv_smul_covMatrix`, and
  `fderivMatrix_proxEstimator_nonneg_and_le` (`BarycentricOperator.lean`).

### 4. Polynomial vs. Exponential Decay Rate in the Final Corollary

- **Source location**: `Rate.tex` (`arXiv:2607.08670v2`), Section 6.2,
  Corollary 6.6(i) (lines 1498–1504).
- **Observation**: Under the assumptions of Theorem 6.4 with $\gamma$-strong
  convexity of $f$, item (i) of the final corollary states:
  *"If $\delta_k = \mathcal{O}(k^{-r})$ for some $r > 2$, then $\|x_k - x^\ast\| = \mathcal{O}(p^{k/2})$."*
  Here $p$ is an unbound variable carried over typographically from item (ii), and polynomial decay
  of $(\delta_k)$ cannot produce geometric convergence of $(x_k)$ in general: on $\mathbb{R}$ with
  $f(y) = \frac{1}{2} y^2 + \iota_{[0,\infty)}(y)$ ($\gamma = 1$), $h \equiv 0$, $\lambda = 1$,
  $x_0 = 0$, $x^\ast = 0$, and $\delta_k = (k + 1)^{-4}$ ($r = 4 > 2$), every iterate satisfies
  $\|x_{k+1} - x^\ast\| \ge \pi^{-1/2} (k + 1)^{-2}$, which is not $\mathcal{O}(p^{k/2})$ for any
  $p \in (0, 1)$. Combining Theorem 6.4(ii) with Lemma 6.5(i) instead yields
  $\|x_k - x^\ast\| = \mathcal{O}(k^{-r/2})$ for every $r > 0$.
- **Counterexample**:
  - `Papers.arxiv_2607_08670.erratum_corollary_polynomial_not_exponential`
    (`BarycentricRates.lean`)
- **Resolution**: The polynomial rate $\|x_k - x^\ast\| = \mathcal{O}(k^{-r/2})$ is proved for all
  $r > 0$ in `isBigO_barycentricFBIter_rpow_of_strongConvex` (`BarycentricRates.lean`), alongside
  item (ii)'s geometric rate $\mathcal{O}(\max\{p^{k/4}, q^{k/2}\})$ in
  `isBigO_barycentricFBIter_max_of_strongConvex`.

## Source & Attribution

- **Title**: *Sharp bounds for stochastic proximal and projection estimators via radial dominance*
- **Author(s)**: Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches
- **Copyright**: Copyright © 2026 Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08670 (`arXiv:2607.08670v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated and formalized in Lean 4, with four minor statement/proof adjustments documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, analytical examples, and theoretical
remarks across Sections 1–6 of `Rate.tex` (`arXiv:2607.08670v2`),
together with the exact closed-form corner displacement for projection onto the nonnegative orthant
(Section 7.1) and the nonconvex separable weakly convex nonsmooth potential (Section 7.3), are
formalized inside `namespace Papers.arxiv_2607_08670` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture assumptions.

- **Empirical simulation boundary**: Monte Carlo sampling runs, numerical quadrature curves, and
  benchmark tables in Section 7 (`Figures 1–3` and `Table 1`) are empirical illustrations rather
  than mathematical theorems and are outside formal theorem scope; the analytical identities and
  models underlying Sections 7.1 and 7.3 are proved in `PolyhedralAndRates.lean`.
- **Statement adjustments**: Four minor statement or proof discrepancies in the source preprint
  (partition-integral positivity in Theorems 4.1 and 4.5, strict uniqueness of the origin minimizer
  in the cone sharpness construction when an admissible profile vanishes near `0`, the
  $(\delta\lambda)^{-1}$ factor in the Jacobian Loewner bound of Proposition 6.1(i), and the
  polynomial rate $\mathcal{O}(k^{-r/2})$ in Corollary 6.6(i)) are accompanied by compiling
  counterexamples and amended theorems; see [Formalization Notes](#formalization-notes) for details.

## Module Map

### Reusable Foundation Modules (`PaperLib/`)

- `PaperLib/MeasureTheory/Integral/StrongLogConcave/ExtendedCovariance.lean`: extends
  strongly log-concave measures and Brascamp–Lieb directional variance and Loewner covariance
  matrix bounds (`Cov ≤ κ⁻¹ I`) to proper, lower semicontinuous, `EReal`-valued strongly convex
  potentials via epigraph affine minorants and Prékopa–Leindler marginal projection.
- `PaperLib/MeasureTheory/Integral/StrongLogConcave/ExtendedWitnesses.lean`: constrained
  half-line quadratic and exponential witnesses establishing non-vacuity and sharpness of strict
  strong convexity `0 < κ` on `[0, ∞)`.

### Paper Formalization (`Papers/arxiv_2607_08670/`)

- `Papers/arxiv_2607_08670.lean`: top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2607_08670/WeakConvexity.lean`: Section 2 weak convexity (`IsWeakConvexEReal`),
  proximal energy (`proxEnergy`), Moreau–Yosida attainment, proximal Lipschitz continuity, and
  `C^1` envelope gradient calculus.
- `Papers/arxiv_2607_08670/GibbsEstimators.lean`: Sections 1–2 Gibbs measures (`gibbsMeasure`),
  isotropic Gaussians (`isotropicGaussian`), stochastic proximal and projection estimators
  (`proxEstimator`, `projEstimator`), indicator-projection reduction, and Lemma 2.1.
- `Papers/arxiv_2607_08670/AdmissibleProfile.lean`: Sections 3–4 admissible radial profiles
  (`IsAdmissibleRadial`), comparison radial probability measures (`comparisonRadialMeasure`), and
  explicit Gamma-ratio expectations for power-law profiles.
- `Papers/arxiv_2607_08670/RadialDominance.lean`: Section 3 radial $\psi$-dominance
  (`IsRadialDominated`), ray-monotonicity characterization (Lemma 3.2), strong convexity
  sufficiency (Proposition 3.3), and stability under convex additions and closed star-shaped
  indicator constraints (Proposition 3.4).
- `Papers/arxiv_2607_08670/AbstractBound.lean`: Section 4 polar radial decomposition
  (Lemma 4.2), monotone likelihood ratio (Lemma 4.3), first-order stochastic dominance
  (Proposition 4.4), abstract radial dominance bound and extremal spherical-cap cone sharpness
  (Theorem 4.1), and general proximal reduction (Theorem 4.5).
- `Papers/arxiv_2607_08670/PolyhedralMixture.lean`: Section 4 polyhedral convex example (`fPoly`)
  and cellwise convex-combination representation in terms of truncated Gaussian means.
- `Papers/arxiv_2607_08670/PolyhedralAndRates.lean`: Section 5 Wendel Gamma-ratio bounds and
  $\sqrt{n/2}$ asymptotics, Section 6.2 geometric-square-root sequence remainder bounds
  (Lemma 6.5), Section 7.1 exact $\sqrt{2n\delta/\pi}$ projection bias at the corner of
  $\mathbb{R}^n_+$, and Section 7.3 separable weakly convex nonsmooth witness (`fSep`).
- `Papers/arxiv_2607_08670/WeakConvexRate.lean`: Section 5 sharp proximal estimator bound and
  asymptotic sharpness (Theorem 5.1), stochastic projection estimator corollary (Corollary 5.2), and
  Section 4 Lasso composite regression bound (`lassoObjective`).
- `Papers/arxiv_2607_08670/BarycentricOperator.lean`: Section 6.1 $C^\infty$ smoothness of
  $m_\delta(\cdot; f)$, Tweedie's formula, Jacobian covariance identity, Loewner bounds,
  $(1 - \lambda\rho)$-cocoercivity, monotonicity, and firm nonexpansiveness (Proposition 6.1).
- `Papers/arxiv_2607_08670/BarycentricAlgorithm.lean`: Section 6.2 exact and barycentric
  forward–backward operators, fixed-point optimality equivalence $\mathrm{Fix}(T) = \mathrm{argmin}(f+h)$,
  Baillon–Haddad averagedness, and inexact convergence under summable errors and strong convexity
  (Theorem 6.4).
- `Papers/arxiv_2607_08670/BarycentricRates.lean`: Section 6.2 explicit polynomial and geometric
  convergence rates under strong convexity (Corollary 6.6), fixed-parameter SoftMax fixed-point
  existence and deterministic bias bounds, and polynomial smoothing counterexample.
