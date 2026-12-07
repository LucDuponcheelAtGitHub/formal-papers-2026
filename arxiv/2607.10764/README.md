# Lean 4 Formalization of `arXiv:2607.10764v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below pertain strictly to the compiled source
`_used_paper_TWC_FULL.tex` of
Changhao He, Xiaojuan Zhang, and Francois Chin Po Shin, *"A Unified Dual Framework for
Sparse-Array Near-Field Beam Focusing With Spatial Interference Suppression"*,
`arXiv:2607.10764v1` (`https://arxiv.org/abs/2607.10764`).

---

### 1. Section III-B, Theorem 1 (lines 1490–1578 of `arXiv:2607.10764v1`)

- **Source location**: `_used_paper_TWC_FULL.tex`,
  lines 1490–1497 (statement of Theorem 1) and lines 1560–1578 (proof sketch) in
  `arXiv:2607.10764v1`.
- **Note**: Theorem 1 assumes that $\mathcal{G}$ is compact,
  $a : \mathcal{G} \to \mathbb{C}^M$ is continuous, and the strict Slater condition holds, and states that the canonical program
  admits a unique primal optimum $w^\star$ given by
  $w^\star = \frac{1}{2} R_{\mathrm{eff}}(\mu^\star, \nu^\star)^{-1} a_t$
  with $R_{\mathrm{eff}}(\mu^\star, \nu^\star) \succ 0$. When the transmit-power constraint
  $\|w\|_2^2 \le P_{\mathrm{tot}}$ is slack at the optimum (forcing $\nu^\star = 0$ by
  complementary slackness) and the active leakage set
  $\mathcal{G}^\star = \{q \in \mathcal{G} : |a(q)^H w^\star|^2 = \tau\}$ spans a proper subspace
  of $\mathbb{C}^M$ — even when $a_t \neq 0$ and $\{a(q) : q \in \mathcal{G}\}$ spans all of
  $\mathbb{C}^M$ — the effective covariance
  $R_{\mathrm{eff}}(\mu^\star, 0) = \int_{\mathcal{G}^\star} a(q) a(q)^H\, d\mu^\star(q)$ is
  singular and the primal optimum $w^\star$ is not unique.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2607_10764.thm1_leo_nonuniqueness_and_singular_reff_counterexample`
  (`Papers/arxiv_2607_10764/OptimalStructure.lean`), instantiated on the two-satellite 3D
  spherical-wave LEO formation $p_0 = (-150, 0, 600)$, $p_1 = (150, 0, 600)$, airborne target
  $q^\star = (0, 0, 10)$, wavelength $\lambda = 3/20$, compact ground segment
  $\mathcal{G} = [-20, 20] \times \{0\} \times \{0\}$, $\tau = 1$, and $P_{\mathrm{tot}} = 10^7$.
  All standing and local hypotheses hold ($\mathcal{G}$ is compact, $a$ is continuous on
  $\mathcal{G}$, $a_t \neq 0$, $\mathrm{span}_{\mathbb{C}}\, a(\mathcal{G}) = \mathbb{C}^2$, and
  the strict Slater condition holds), yet two distinct primal optima $w_1 \neq w_2$ exist and
  $R_{\mathrm{eff}}(\mu^\star, \nu^\star)$ is neither positive definite nor invertible at any
  dual optimum $(\mu^\star, \nu^\star)$.
- **Amended statements**:
  - `Papers.arxiv_2607_10764.exists_primal_dual_optimal_and_strong_duality`
    (`Papers/arxiv_2607_10764/OptimalStructure.lean`): proves primal and dual attainment, zero
    duality gap, complementary slackness, and linear KKT stationarity
    $R_{\mathrm{eff}}(\mu^\star, \nu^\star) w^\star = \frac{1}{2} a_t$ unconditionally under the
    exact hypotheses of Theorem 1.
  - `Papers.arxiv_2607_10764.unique_primal_and_closedForm_of_posDef_effectiveCovariance`
    (`Papers/arxiv_2607_10764/OptimalStructure.lean`), paired with the positive-definiteness
    criteria `posDef_effectiveCovariance_of_pos` ($\nu^\star > 0$) and
    `posDef_effectiveCovariance_of_span`
    ($\mathrm{span}_{\mathbb{C}}\, a(\mathrm{supp}(\mu^\star|_{\mathcal{G}})) = \mathbb{C}^M$) in
    `Papers/arxiv_2607_10764/EffectiveCovariance.lean`: proves primal uniqueness and the closed
    form $w^\star = \frac{1}{2} R_{\mathrm{eff}}(\mu^\star, \nu^\star)^{-1} a_t$ whenever
    $R_{\mathrm{eff}}(\mu^\star, \nu^\star) \succ 0$.

---

### 2. Section III-E, Proposition 5 (lines 1892–1953 of `arXiv:2607.10764v1`)

- **Source location**: `_used_paper_TWC_FULL.tex`,
  lines 1892–1906 (statement of Proposition 5) and lines 1929–1953 (proof) in
  `arXiv:2607.10764v1`.
- **Statement discrepancies**:
  1. *High-frequency off-diagonal decorrelation regime*: Proposition 5 states that for
     $\varepsilon = \max\{D/h_s, L/h_s, h_t/h_s\}$,
     $R_g = h_s^{-2} I + h_s^{-2} \Delta + \mathcal{O}(\varepsilon^4 / h_s^2)$ with
     $\|\Delta\|_{\mathrm{op}} = \mathcal{O}(\varepsilon^2)$ and
     $\rho^\star = M(1 + \mathcal{O}(\varepsilon^2))$, without constraining
     the carrier wavenumber $k$ or minimum element spacing $d_{\min} = \min_{m \neq n} |x_m - x_n|$
     in the statement. The proof of part (a) (lines 1936–1943) invokes the high-frequency window
     oscillation regime $k h_s \gg 1$ to bound off-diagonal entries $|[R_g]_{m,n}|$. When $k > 0$
     and $h_s > 0$ are held fixed while $(D, L, h_t) = (s h_s, s h_s, s h_s / 2)$ scales to zero
     as $s \to 0^+$, the range differences $r_m(q) - r_n(q)$ vanish, so $h_s^2 R_g(s)$ converges
     entrywise to the all-ones matrix and $\rho^\star(s) \to 1 \neq M$ for $M \ge 2$.
  2. *Vertical target-altitude standoff factor*: Line 1948 of the proof writes
     $\|a_t\|_2^2 = (M / h_s^2)(1 + \mathcal{O}(\varepsilon^2))$. Because the exact target-element
     range satisfies $r_m(q^\star)^2 = x_m^2 + (h_s - h_t)^2$, the free-space path-loss factor at
     altitude $h_t$ contributes $(1 - h_t / h_s)^{-2} = 1 + 2(h_t / h_s) + \mathcal{O}((h_t / h_s)^2)$,
     which introduces a first-order $\mathcal{O}(h_t / h_s)$ term in $\rho^\star$ whenever
     $h_t / h_s$ scales linearly with $\varepsilon$.
- **Lean counterexamples on genuine carriers** (`Papers/arxiv_2607_10764/CollinearGeometry.lean`):
  - `Papers.arxiv_2607_10764.prop5_nearCollinear_counterexample`: for $M = 2$, symmetric element
    positions $x_0 = -s h_s / 2$, $x_1 = s h_s / 2$ at altitude $h_s > 0$, fixed wavenumber
    $k > 0$, ground segment $[-s h_s, s h_s] \times \{0\} \times \{0\}$, and target
    $(0, 0, s h_s / 2)$, proves $\varepsilon(s) = s$, $R_g(s) \succ 0$ for all $s \in (0, 1)$,
    $h_s^2 \mathrm{Re}([R_g(s)]_{0,1}) \to 1$, and $\rho^\star(s) \to 1 \neq 2$ as $s \to 0^+$.
  - `Papers.arxiv_2607_10764.prop5_targetAltitude_linear_drift`: for $M = 1$, $p_0 = (0, 0, h_s)$
    ($h_s > 0$), any wavenumber $k \in \mathbb{R}$, ground segment
    $[-s h_s, s h_s] \times \{0\} \times \{0\}$, and target $q^\star = (0, 0, s h_s)$ with
    $s \in (0, 1)$, proves $\varepsilon(s) = s$ and $R_g(s) \succ 0$ while
    $\rho^\star(s) \ge (1 - s)^{-2} \ge 1 + 2s$ and
    $\rho^\star(s) - 1 \notin \mathcal{O}(s^2)$ as $s \to 0^+$.
- **Amended statements** (`Papers/arxiv_2607_10764/NearCollinearAsymptotics.lean`):
  - `Papers.arxiv_2607_10764.nearCollinear_spatialCovarianceMatrix_expansion`: proves the exact
    decomposition $R_g = h_s^{-2} I + h_s^{-2} \Delta + E$ with Hermitian $\Delta$, explicit
    remainder bound $\|E\|_{\mathrm{op}} \le \frac{81}{16} \varepsilon^4 / h_s^2$, and operator-norm
    bound on $\Delta$ in terms of $\varepsilon^2$ and the dimensionless inverse-Fresnel oscillation
    ratio $\mathrm{invFresnelOsc}(h_s, k, d_{\min}, L) = h_s / (k d_{\min} L)$.
  - `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_approx`,
    `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_sub_card_le`, and
    `Papers.arxiv_2607_10764.nearCollinear_asymptotics_isBigO`: establish quantitative non-asymptotic
    and `IsBigO` bounds both around the exact vertical-standoff scaling
    $M / (1 - h_t / h_s)^2$ for general $0 \le h_t < h_s$ and around $M$ when
    $h_t / h_s = \mathcal{O}(\varepsilon^2)$ and
    $h_s / (k d_{\min} L) = \mathcal{O}(\varepsilon^2)$.
  - *Harmonic-number refinement*: `Papers.arxiv_2607_10764.harmonicOffDiagSum`,
    `Papers.arxiv_2607_10764.harmonicOffDiagSum_le`,
    `Papers.arxiv_2607_10764.nearCollinear_spatialCovarianceMatrix_expansion_harmonic`,
    `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_harmonic_sandwich`, and
    `Papers.arxiv_2607_10764.nearCollinear_optimalMeanSIR_sub_card_harmonic_le` tighten the
    off-diagonal factor $M$ to $S_M = 2 H_{M - 1} \le 2 (1 + \ln M)$ and provide the explicit
    two-sided sandwich bound around $M / (1 - h_t / h_s)^2$.

---

### 3. Section III-C, Theorem 2 ($K \le M^2$ and Tightened $K \le 2M - 1$ Sparsity)

- **Lean formalization** (`Papers/arxiv_2607_10764/SupportSparsity.lean`):
  - Retains the full moment-matrix preservation theorem
    `Papers.arxiv_2607_10764.exists_sparse_atomic_dual_optimal` and
    `Papers.arxiv_2607_10764.exists_atomic_dual_optimal_le_sq` ($K \le M^2$), together with
    `Papers.arxiv_2607_10764.exists_finite_working_set_le_sq_eq_optimalValue`.
  - Additionally proves the tightened Carathéodory bound $K \le 2M - 1$ preserving the KKT
    action $R_{\mathrm{eff}}(\mu^\star, \nu^\star) w^\star = \frac{1}{2} a_t$ and the dual
    optimum via orthogonality inside $\ker(\langle w^\star, -\rangle) \subset \mathbb{C}^M$ of
    real dimension $2M - 2$: `Papers.arxiv_2607_10764.exists_sparse_atomic_dual_optimal_le_two_mul_sub_one`,
    `Papers.arxiv_2607_10764.exists_atomic_dual_optimal_le_two_mul_sub_one`, and
    `Papers.arxiv_2607_10764.exists_finite_working_set_le_two_mul_sub_one_eq_optimalValue`.

---

### 4. Section IV-D, Proposition 6 (Canonical SIP and Soft-Penalty Reference SOCP Cutting Planes)

- **Lean formalization** (`Papers/arxiv_2607_10764/AdaptiveAlgorithms.lean`):
  - Formalizes outer-iteration cutting-plane monotonicity, asymptotic value convergence
    $J_k \downarrow J^\star$, and finite $\varepsilon$-termination both for v1's canonical
    hard-constrained SIP (`IsCuttingPlaneBeamSeq`, `tendsto_cuttingPlaneValue`,
    `exists_finite_eps_termination_cuttingPlane`) and for the soft-penalty reference SOCP
    (`referenceSOCPOptimalValue`, `IsCuttingPlaneSOCPSeq`, `cuttingPlaneSOCPValue_antitone`,
    `referenceSOCPOptimalValue_le_cuttingPlaneSOCPValue`, `exists_isCuttingPlaneSOCPSeq`,
    `tendsto_cuttingPlaneSOCPValue`, `exists_finite_eps_termination_cuttingPlaneSOCP` with
    $|a(q_k)^H w_k| - t_{g,k} \le \varepsilon$).

---

### 5. Parameter Conventions (Sections II-A and III-F)

- **Main-lobe radius** (`Papers/arxiv_2607_10764/GeometryChannel.lean`): provides both
  `mainLobeRadius lam h_t D = lam * h_t / D` and the standoff separation form
  `mainLobeRadiusStandoff lam h_s h_t D = lam * (h_s - h_t) / D` with
  `mainLobeRadiusStandoff_eq_mainLobeRadius`.
- **Gaussian position perturbation variance** (`Papers/arxiv_2607_10764/MeanSIRBound.lean`):
  formalizes both the total-displacement convention $\mathbb{E}[\|\xi\|^2] = \sigma_p^2$
  (`effectivePhaseVar k σ_p = (k * σ_p)^2 / 3`, `integral_sum_sq_isotropicGaussian3`,
  `integral_exp_los_isotropicGaussian3`) and the per-axis convention
  $\mathbb{E}[\xi \xi^T] = \sigma_p^2 I_3$ (`perAxisEffectivePhaseVar k σ_p = (k * σ_p)^2`,
  `integral_sum_sq_perAxisGaussian3`, `integral_exp_los_perAxisGaussian3`).

## Source & Attribution

- **Title**: *A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial Interference Suppression*
- **Author(s)**: Changhao He, Xiaojuan Zhang, Francois Chin Po Shin
- **Copyright**: Copyright © 2026 Changhao He, Xiaojuan Zhang, Francois Chin Po Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10764 (`arXiv:2607.10764v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical definitions, propositions, theorems, corollaries,
algorithms, and analytical remarks of `arXiv:2607.10764v1` under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`), with all declarations isolated inside
`namespace Papers.arxiv_2607_10764` and stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `Circle`, `MeasureTheory.Measure`,
`Matrix (Fin M) (Fin M) ℂ`, and `Optimization.SemiInfiniteProgram`):

- **Section II**: 3D sparse-array geometry, spherical-wave near-field
  steering vectors, two-tier hierarchical per-platform array factors, constant-modulus torus
  homeomorphism onto `Fin M → Circle`, spatial interference covariance operators, mean and peak
  SIR metrics, global $U(1)$ phase invariance, and the reference SOCP / canonical semi-infinite
  programming (SIP) scalarization equivalence.
- **Section III**:
  - *Sections III-A & III-B*:
    effective covariance $R_{\mathrm{eff}}(\mu, \nu)$, strict Slater condition, Wirtinger
    Lagrangian stationarity, closed-form dual function, unconditional semi-infinite strong duality
    and KKT conditions, repaired primal uniqueness and closed-form theorem under
    $R_{\mathrm{eff}}(\mu^\star, \nu^\star) \succ 0$, and a 3D spherical-wave LEO counterexample
    showing singular $R_{\mathrm{eff}}(\mu^\star, \nu^\star)$ and primal non-uniqueness when
    $\nu^\star = 0$ (see `## Formalization Notes` §1).
  - *Section III-C*:
    complementary-slackness support confinement to the compact active set $\mathcal{G}^\star$,
    real dimension $M^2$ of $M \times M$ Hermitian matrices, conic Tchakaloff theorem, Theorem 2
    optimal atomic dual sparsity ($K \le M^2$ and tightened $K \le 2M - 1$), Remark 2
    finite-working-set optimality certificates, and Remark 3 uniform linear array (ULA)
    $K \le M$ sharpening via the finite-dimensional Carathéodory–Toeplitz Vandermonde
    decomposition together with a proper-subset 3-atom sharpness example on `Circle`.
  - *Section III-D*: Theorem 3 positive definiteness
    of $R_g$ under full steering span and Rayleigh-quotient mean-SIR upper bound
    $\mathrm{SIR}_{\mathrm{mean}}(w) \le \rho^\star = \mathrm{Re}(a_t^H R_g^{-1} a_t)$ with
    projective equality characterization, plus Corollary 4 spectral decomposition and weighted
    eigenvalue harmonic-mean form.
  - *Section III-E*: counterexamples to unqualified fixed-wavenumber / target-altitude
    asymptotics (`## Formalization Notes` §2), quantitative high-frequency near-collinear covariance and
    $\rho^\star$ expansions (`IsBigO`, linear-$M$, and harmonic $S_M = 2 H_{M-1}$ sandwich bounds),
    per-platform separable multiplicative / dB array-factor scaling, and hierarchical-versus-joint
    $MN$-element SIR dominance.
  - *Section III-F*: isotropic 3D Gaussian
    position perturbations (both total-variance and per-axis conventions), quadratic
    range-perturbation remainder bound, line-of-sight characteristic-function evaluation, Cox's exact
    phase-perturbation matrix expectation identity, and conservative expected-SIR ratio lower bound.
- **Section IV**: dual-specialization bridges from
  $R_{\mathrm{eff}}(\mu, \nu)$ to MVDR and atomic-penalized LCMV, Algorithm 1 (MVDR with empirical
  sample covariance, diagonal loading, and power normalization), Algorithm 2 (LCMV/Frost closed
  form, Woodbury penalty-limit convergence as $\mu_i \to +\infty$, and Remark 7 target collapse
  under correlated nulls), Algorithm 3 & Proposition 6 (Kelley cutting-plane SOCP monotonicity,
  asymptotic value convergence $J_k \downarrow J^\star$, and finite $\varepsilon$-termination for
  both the canonical SIP and soft-penalty reference SOCP), and Algorithm 4 & Remark 9
  (constant-modulus tangent projection, directional derivatives of $\mathrm{SIR}_{\mathrm{mean}}$,
  element-wise retraction tangency, MRT stationarity under symmetric geometries, and
  MVDR-projected Riemannian iteration).
- **Section V**: analytical validation on a concrete 3D spherical-wave LEO
  satellite formation benchmark (reflection-symmetric MRT stationarity, full steering span,
  $R_g \succ 0$, strict Slater interiority, and constant-modulus MVDR initialization feasibility).
  Empirical solver runtimes and floating-point Monte Carlo plots in Section V are outside the scope
  of deductive formalization.

---

## Module Mapping

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_10764/GeometryChannel.lean` | Section II-A | Protection regions, aperture span, main-lobe radius conventions (`mainLobeRadius`, `mainLobeRadiusStandoff`), spherical-wave steering vector `nearFieldSteeringVec`, hierarchical array factor, constant-modulus torus & `Fin M → Circle` homeomorphism |
| `Papers/arxiv_2607_10764/MetricsProgram.lean` | Sections II-B, II-C | `steeringMomentMatrix`, `spatialCovarianceMatrix`, `meanSIR`, `peakSIR`, $U(1)$ phase invariance, reference SOCP, canonical SIP `canonicalBeamOptimalValue`, SOCP-to-canonical scalarization |
| `Papers/arxiv_2607_10764/EffectiveCovariance.lean` | Sections III-A, III-B | `effectiveCovariance`, positive-definiteness criteria, `HasSlaterBeamCondition`, `beamLagrangian`, Wirtinger stationarity, closed-form `beamDualFunction` |
| `Papers/arxiv_2607_10764/OptimalStructure.lean` | Sections II-C, III-B | Weak & strong semi-infinite duality, KKT & complementary slackness, unconditional canonical-to-SOCP Pareto scalarization, repaired primal uniqueness under $R_{\mathrm{eff}} \succ 0$, 3D LEO non-uniqueness counterexample |
| `Papers/arxiv_2607_10764/SupportSparsity.lean` | Section III-C | `activeLeakageSet`, complementary-slackness support confinement, Hermitian real dimension $M^2$, conic Tchakaloff theorem, Theorem 2 atomic dual sparsity ($K \le M^2$ and $K \le 2M - 1$), finite-working-set optimality certificates |
| `Papers/arxiv_2607_10764/ToeplitzSparsity.lean` | Sections III-C, IV-A–C | `ulaSteeringVec`, finite-dimensional Carathéodory–Toeplitz Vandermonde decomposition, ULA $K \le M$ dual sparsity on `Circle`, proper-subset 3-atom sharpness, dual-specialization bridges to MVDR & LCMV |
| `Papers/arxiv_2607_10764/MeanSIRBound.lean` | Sections III-D, III-E, III-F | Theorem 3 `meanSIR` upper bound & equality iff collinear with $R_g^{-1} a_t$, Corollary 4 spectral harmonic mean, per-platform & hierarchical-vs-joint scaling, Gaussian Cox perturbation identities (isotropic and per-axis) |
| `Papers/arxiv_2607_10764/CollinearGeometry.lean` | Section III-E | 1D near-collinear ground-segment geometry, interval-integral covariance representation, Proposition 5 counterexamples (`## Formalization Notes` §2) |
| `Papers/arxiv_2607_10764/NearCollinearAsymptotics.lean` | Section III-E | Quantitative high-frequency near-collinear $R_g$ and $\rho^\star$ expansions, harmonic-number $S_M = 2 H_{M-1}$ sandwich bounds & `IsBigO` asymptotics |
| `Papers/arxiv_2607_10764/AdaptiveAlgorithms.lean` | Sections IV-B, IV-C, IV-D, V-D | MVDR (Alg. 1), LCMV (Alg. 2), Woodbury penalty limit, correlated-null target collapse, Kelley cutting-plane SOCP (Alg. 3) & Proposition 6 convergence (canonical SIP and soft-penalty reference SOCP) |
| `Papers/arxiv_2607_10764/ManifoldOptimization.lean` | Sections IV-E, V-A | Constant-modulus tangent space, Wirtinger & Riemannian gradients, retraction tangency, MRT stationarity under symmetry, Alg. 4 iteration, 3D LEO formation benchmark witness |
