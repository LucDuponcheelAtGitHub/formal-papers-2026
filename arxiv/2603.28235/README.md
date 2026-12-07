# Quasi-Local Probability Averaging in the Context of Cutoff Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. V. Ivanov and I. V. Korenev, *Quasi-local probability averaging in the context of cutoff regularization* (`arXiv:2603.28235v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing `35-eng.tex` (`arXiv:2603.28235v1`, A. V. Ivanov and I. V. Korenev, *Quasi-local probability averaging in the context of cutoff regularization*). Each entry cites the exact location in `35-eng.tex` (`arXiv:2603.28235v1`), links a compiling Lean 4 counterexample in [`ThreeDimBridgeAndErrata.lean`](Papers/arxiv_2603_28235/ThreeDimBridgeAndErrata.lean) on canonical carriers satisfying the paper's standing assumptions, and points to the amended theorem proved in the formalization.

### 1. Scaling exponent in Eq. (4)

- **Source location**: Section 1, Eq. (4), `35-eng.tex` line 123 (`arXiv:2603.28235v1`).
- **Note**: For $n \neq 2$, the paper writes $G_n(r / \Lambda) = \Lambda^{2 - n} G_n(r)$. Because $G_n(r) = \frac{r^{2 - n}}{(n - 2) S_{n - 1}}$, substituting $r / \Lambda$ multiplies by $(1/\Lambda)^{2 - n} = \Lambda^{n - 2}$ rather than $\Lambda^{2 - n}$.
- **Counterexample**: `erratum_eq_35_06_counterexample` in `ThreeDimBridgeAndErrata.lean` verifies at $n = 3$, $r = 1$, $\Lambda = 2$ that $G_3(1/2) \neq 2^{2 - 3} G_3(1)$.
- **Formalized statement**: `fundamentalSolution_div` (`Defs.lean`) and `deformedGreenLambda_of_ne_two_eq` (`AveragedGreenBasic.lean`) prove $G_n(r / \Lambda) = \Lambda^{n - 2} G_n(r)$ and $G_{n, \omega}^\Lambda(x) = \Lambda^{n - 2} G_{n, \omega}(\Lambda x)$.

### 2. One-dimensional remainder $g_1(r, s, t)$ in Theorem 1 and Section 4.1

- **Source location**: Section 2, Theorem 1, `35-eng.tex` line 181; repeated in Section 4.1, `35-eng.tex` line 479 (`arXiv:2603.28235v1`).
- **Note**: For $n = 1$, the paper writes $g_1(r, s, t) = (r - t - s) / 2$ (and $g_1(r, 1/2, 1/2) = (r - 1) / 2$ at $s = t = 1/2$). Since $G_1(u) = -u / 2$ and the double average over $\{\pm 1\}^2$ for $|t - s| \le r \le t + s$ equals $k_1(r, s, t) = -(r + s + t)/4$, the difference $k_1(r, s, t) - G_1(t + s)$ is $(t + s - r) / 4$ (and $(1 - r) / 4$ at $s = t = 1/2$).
- **Counterexample**: `erratum_g1_counterexample` in `ThreeDimBridgeAndErrata.lean` verifies at $n = 1$, $r = s = t = 1$ that $k_1(1, 1, 1) \neq G_1(2) + (1 - 1 - 1)/2$.
- **Formalized statement**: `sphereKernelGap_one` (`Defs.lean`), `sphereKernel_one_eq` and `sphereKernel_piecewise` (`SphereKernel.lean`), and `sphereKernelGap_one_half_half` (`ExtremalSphere.lean`) use $g_1(r, s, t) = (t + s - r) / 4$.

### 3. Monotonicity, $r = 0$ value, and boundary-axis jump of $\partial_r k_n(r, s, t)$ in Theorem 1, Property 3

- **Source location**: Section 2, Theorem 1, Property 3 and Eq. (12), `35-eng.tex` lines 197–202 (`arXiv:2603.28235v1`).
- **Note**:
  1. Property 3 states that for fixed $(s, t) \in \mathbb{R}_+^2 \setminus \{(0, 0)\}$ and $n \ge 2$, the derivative $\partial_r k_n(r, s, t)$ is decreasing on $\mathbb{R}_+$. On $(t + s, \infty)$, however, $\partial_r k_n(r, s, t) = -r^{1 - n} / S_{n - 1}$, which is strictly increasing in $r$ for every $n \ge 2$. The quantity that is decreasing on $(0, \infty)$ is the weighted derivative $r^{n - 1} \partial_r k_n(r, s, t) = -S_{n - 1}^{-1} h_n(r; s, t)$.
  2. Eq. (12) states $\partial_r k_n(r, s, t) = 0$ for all $r \le |t - s|$. When $s = t > 0$, we have $|t - s| = 0$, and the right derivative $\lim_{r \to 0^+} \partial_r k_n(r, t, t) = -\frac{S_{n - 2}}{(n - 1) S_{n - 1}^2 t^{n - 1}}$ is strictly negative rather than zero.
  3. On the boundary axes $s = 0, t > 0$ (and symmetrically $t = 0, s > 0$) inside $\mathbb{R}_+^2 \setminus \{(0, 0)\}$, we have $k_n(r, 0, t) = G_n(\max(r, t))$, so $\partial_r k_n(r, 0, t)$ has a jump discontinuity at $r = t = |t - 0|$ (left limit $0$, right limit $-t^{1 - n} / S_{n - 1} < 0$) for every $n \ge 2$. Continuity of $\partial_r k_n(\cdot, s, t)$ on $(0, \infty)$ and vanishing at $r = |t - s|$ require $s > 0, t > 0$ (whereas $\partial_r k_n(r, s, t) = 0$ for $0 \le r < |t - s|$ and $\partial_r k_n(r, s, t) < 0$ for $r > |t - s|$ hold for all $s, t \ge 0$).
- **Counterexamples**:
  - `erratum_thm1_prop3_monotone_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves $\partial_r k_3(2, 1/2, 1/2) < \partial_r k_3(3, 1/2, 1/2)$.
  - `erratum_thm1_prop3_zero_self_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves that $r \mapsto k_3(r, 1/2, 1/2)$ has right derivative $-(4\pi)^{-1} < 0$ at $r = 0$.
  - `erratum_thm1_prop3_axis_jump_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves at $n = 3$, $(s, t) = (0, 1) \in \mathbb{R}_+^2 \setminus \{(0, 0)\}$ that $\partial_r k_3(r, 0, 1)$ has left limit $0$ and right limit $-(4\pi)^{-1} \neq 0$ as $r \to 1$.
- **Amended statements**: `antitoneOn_pow_mul_deriv_sphereKernel`, `deriv_sphereKernel_eq_zero_of_lt`, `deriv_sphereKernel_eq_zero_of_le`, `deriv_sphereKernel_zero_eq_zero_of_ne`, `deriv_sphereKernel_neg_of_gt`, `tendsto_deriv_sphereKernel_zero_eq_self`, and `hasDerivWithinAt_sphereKernel_zero_self` in `SphereKernelProps.lean`.

### 4. Boundary singularities and sign in Theorem 1, Property 4 and Eq. (15)

- **Source location**: Section 2, Theorem 1, Property 4 and Eq. (15), `35-eng.tex` lines 205 and 210 (`arXiv:2603.28235v1`).
- **Note**:
  1. Line 205 states that for $n \ge 4$, $A_n(x) k_n(r, s, t)$ is continuous on all of $\mathbb{R}_3 = \mathbb{R}_+^3 \setminus \{(0, 0, 0)\}$. At $(0, t, t) \in \mathbb{R}_3$ ($t > 0$) — and symmetrically at the boundary-axis points $(t, 0, t)$ and $(t, t, 0)$ — formula (30) diverges to $+\infty$. Continuity holds on $(0, \infty)^3$ and at $(0, s, t)$ whenever $s, t > 0$ and $s \neq t$.
  2. Line 205 states that for $n = 3$ and all fixed $(s, t) \in \mathbb{R}_+^2 \setminus \{(0, 0)\}$, the break points at $r \in \{|t - s|, t + s\}$ are of the *first kind*. When $s = t > 0$, however, $|t - s| = 0$ and $A_3 k_3(r, t, t) = (8\pi t^2 r)^{-1} \to +\infty$ as $r \to 0^+$, so $r = 0$ is a break point of the *second kind*. Moreover, on the boundary axes $s = 0, t > 0$ (or $t = 0, s > 0$) for $n \in \{2, 3\}$, $|t - s| = t + s$, so the open shell $(|t - s|, t + s)$ is empty and $A_n k_n$ vanishes pointwise off $r = t$ (carrying a distributional surface delta on $|x| = t$).
  3. Eq. (15) (line 210) writes $A_n(x) k_n(r, s, t) < 0$ for $r \in (|t - s|, |t + s|)$. With the paper's sign convention $A_n = -\Delta$ (for which $A_n G_n(|x|) = +\delta^n(x)$), the explicit expression in Eq. (30) (lines 298–302) is strictly positive on $(|t - s|, t + s)$.
- **Counterexamples**:
  - `erratum_thm1_prop4_continuity_self_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves `sphereKernelLapExpr 4 r (1 / 2) (1 / 2) → +∞` as $r \to 0^+$.
  - `erratum_thm1_prop4_continuity_axis_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves `sphereKernelLapExpr 4 (1 / 2) s (1 / 2) → +∞` as $s \to 0^+$.
  - `erratum_thm1_prop4_three_self_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves `sphereKernelLapExpr 3 r (1 / 2) (1 / 2) → +∞` as $r \to 0^+$.
  - `erratum_eq_35_26_sign_counterexample` (`ThreeDimBridgeAndErrata.lean`) proves $A_3(x) k_3(1/2, 1/2, 1/2) = 1/\pi > 0$ at $\|x\| = 1/2$.
- **Amended statements**: `continuousOn_sphereKernelLapExpr_pos`, `continuousOn_sphereKernelLapExpr_of_ne`, `tendsto_sphereKernelLapExpr_self_zero`, `tendsto_sphereKernelLapExpr_three_abs_sub`, `tendsto_sphereKernelLapExpr_three_add`, `tendsto_sphereKernelLapExpr_two_abs_sub`, `tendsto_sphereKernelLapExpr_two_add`, and `negLaplacian_sphereDoubleAvg_pos_of_mem` in `SphereKernelProps.lean`.

### 5. Missing sphere-area factor $S_{n - 1}$ in Eq. (20) (Theorem 2, Point 4)

- **Source location**: Section 2, Theorem 2, Point 4, Eq. (20), `35-eng.tex` line 244 (`arXiv:2603.28235v1`).
- **Note**: Eq. (20) writes $A_n(x) G_{n, \omega}(r)\big|_{r = 0} = \big\| |\cdot|^{\nu_n - (1 - \delta_{1n})/2} w(|\cdot|) \big\|_{L_2(\Omega)}^2$, omitting the unit-sphere surface area factor $S_{n - 1}$. The proof itself (Eq. (37), line 447) correctly derives $A_n(x) G_{n, \omega}(0) = \|\omega(|\cdot|)\|_{L_2(\mathrm{B}_{1/2})}^2 = S_{n - 1} \big\| |\cdot|^{\nu_n - (1 - \delta_{1n})/2} w(|\cdot|) \big\|_{L_2(\Omega)}^2$.
- **Counterexample**: `erratum_eq_35_e_10_missing_sphereArea_counterexample` (`ThreeDimBridgeAndErrata.lean`) verifies for $n = 3$, $\nu = 1/2$, $w(t) = 2/\pi$ (`expKernel3D 0`) that $A_3 G_{3, \omega}(0) = 8/\pi = 4\pi \cdot (2/\pi^2) \neq 2/\pi^2$.
- **Formalized statement**: `negLaplacian_deformedGreen_zero` in `AveragedGreenDeriv.lean` includes the prefactor `sphereArea n`.

### 6. Missing factor $k^2$ in the origin integral of $G_{n, \hat{\omega}_k}(0)$ (Section 4.1)

- **Source location**: Section 4.1, unnumbered display equation on `35-eng.tex` lines 511–515 (`arXiv:2603.28235v1`).
- **Note**: Substituting $\hat{\omega}_k$ from Eq. (40) into Eq. (18) gives $\int_0^s t^{n - 1} \hat{\omega}_k(t)\,dt = \frac{k}{S_{n - 1}}(s - 1/2 + 1/k)$ for $s \in [1/2 - 1/k, 1/2]$, so the excess integral carries the factor $k^2 / S_{n - 1}$ rather than $1 / S_{n - 1}$. The limit as $k \to \infty$ remains $G_n(1/2)$ because the integral itself is $O(k^{-3})$.
- **Counterexample**: `erratum_sec4_1_shell_zero_missing_k_sq_counterexample` (`ThreeDimBridgeAndErrata.lean`) verifies at $n = 1$, $k = 4$ that omitting $k^2 = 16$ gives a strictly different value.
- **Formalized statement**: `deformedGreenRadial_shellKernel_zero_eq` and `tendsto_deformedGreenRadial_shellKernel_zero` in `ExtremalSphere.lean`.

### 7. Missing square on $\|\omega\|_{L_2}$ and missing $(2\pi t)^{-1}$ asymptotic factor (Section 4.2)

- **Source location**: Section 4.2, unnumbered display equations on `35-eng.tex` lines 620 and 635 (`arXiv:2603.28235v1`).
- **Note**:
  1. Line 620 writes $A_3 G_{3, \omega_\alpha}\big|_{r = 0} = \frac{\alpha^3}{2\pi} \frac{e^\alpha - 1}{(e^{\alpha/2}(\alpha - 2) + 2)^2} = \|\omega\|_{L_2} \equiv \psi_\alpha$, omitting the exponent $2$ on $\|\omega\|_{L_2}^2$ (the explicit formula equals $\|\omega_\alpha\|_{L_2(\mathbb{R}^3)}^2$).
  2. Line 635 writes $\omega_\alpha(t) = \alpha e^{\alpha(t - 1/2)}(1 + o(1))$ for fixed $t \in [0, 1/2)$, omitting the prefactor $(2\pi t)^{-1}$ from $\omega_\alpha(t) = \rho_\alpha e^{\alpha t}/(2\pi t)$ (and $t = 0$ is a pole). For every fixed $t \in (0, 1/2)$, $\omega_\alpha(t) = \frac{\alpha}{2\pi t} e^{\alpha(t - 1/2)}(1 + o(1))$.
- **Counterexamples**:
  - `erratum_sec4_2_psi3D_l2_sq_counterexample` (`ThreeDimBridgeAndErrata.lean`) verifies at $\alpha = 0$ that $\psi_0 = 8/\pi \neq \sqrt{8/\pi} = \|\omega_0\|_{L_2(\mathbb{R}^3)}$.
  - `erratum_sec4_2_asymptotic_factor_counterexample` (`ThreeDimBridgeAndErrata.lean`) verifies at $t = 1/4$ that $\omega_\alpha(1/4) / (\alpha e^{\alpha(1/4 - 1/2)}) \to 2/\pi \neq 1$.
- **Amended statements**: `l2_sq_expKernel3D` and `tendsto_expKernel3D_asymptotic` (`ThreeDimExample.lean`), and `negLaplacian_deformedGreen_expKernel3D_zero` (`ThreeDimBridgeAndErrata.lean`).

*(Minor typographical misprints in unnumbered displays that do not affect formalized theorem statements: line 100 writes $\omega(|x|)$ instead of $\omega(|y|)$ in the display for $O_x^\Lambda \phi(x)$, corrected in Eq. (3) on line 116; line 335 writes $\sqrt{1 - z}$ instead of $\sqrt{1 + z}$ in a quoted ${}_2 F_1$ identity; line 497 writes $2^{2n - 4}$ instead of $2^{2n - 2}$ in the formal $\delta$-function rewrite (41).)*

## Source & Attribution

- **Title**: *Quasi-local probability averaging in the context of cutoff regularization*
- **Author(s)**: A. V. Ivanov, I. V. Korenev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.28235 (`arXiv:2603.28235v1`); arXiv math-ph (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results from Sections 1–4 of `35-eng.tex` (`arXiv:2603.28235v1`) are formalized under standard Lean axioms with zero `sorry`s and zero external axioms:

- **Section 1 (Introduction)**: Euclidean fundamental solutions $G_n(r)$ of $A_n = -\Delta$, unit sphere areas $S_{n-1}$, quasi-local double averaging $G_{n,\omega}^\Lambda$, scale-transformation laws, and the radial decomposition $G_{n,\omega}(|x|) = \mathbf{f}_n(|x|^2) + G_n(\max(1, |x|))$.
- **Sections 2–3 (Theorem 1, Theorem 2, Corollary 1, and Proofs)**:
  - **Theorem 1**: Double spherical average kernel $k_n(r, s, t)$, piecewise representation with incomplete-Beta remainder $g_n(r, s, t)$, continuity, full $S_3$ symmetry, monotonicity, positivity for $n \ge 3$, origin maximum, exact first radial derivative $\partial_r k_n$ (with $n = 1$ jump discontinuities and monotonicity of $r^{n-1} \partial_r k_n$), exact negative Laplacian $A_n(x) k_n(r, s, t)$ (continuity for $n \ge 4$, first-kind jumps for $n = 3$, second-kind blow-ups for $n = 2$), and uniform derivative bound.
  - **Theorem 2**: Double-integral representation of $G_{n,\omega}(r)$, Points 1–2 (continuity, monotonicity, positivity for $n \ge 3$, $\nu_n \to 0^+$ limit for $n \neq 2$, equivalence $G_{n,\omega}(0) = \mathrm{I}_1[w] = \mathrm{I}_2[w] \ge G_n(1/2)$), Point 3 (uniform radial derivative bound, continuous derivative on $[0, \infty)$ vanishing at $r = 0$ and matching $G_n'(r)$ for $r \ge 1$), and Point 4 (classical $C^2$ regularity on $\mathbb{R}^n$, auto-convolution formula $A_n G_{n,\omega} = \omega * \omega$, continuity, origin value, and vanishing for $|x| \ge 1$).
  - **Corollary 1**: Extension of Theorem 2 Points 1–3 to arbitrary $\nu_n \in \mathbb{R}$ when $w$ vanishes a.e. on $(0, \epsilon)$, together with the two-sided estimate $G_n(1/2) \le G_{n,\omega}(0) \le G_n(\epsilon)$.
- **Section 4.1 ($t = s = 1/2$)**: Explicit spherical-shell kernel $k_n(r, 1/2, 1/2)$, approximating shell sequence $\hat{\omega}_k$, distributional convergence on $C(\mathbb{R}_+)$, limit transition $G_{n,\hat{\omega}_k}(r) \to k_n(r, 1/2, 1/2)$, and attainment of the infimum $G_n(1/2)$ at $r = 0$.
- **Section 4.2 ($n = 3$ exponential family)**: Exponential radial kernel $\omega_\alpha(t) = \rho_\alpha e^{\alpha t} / (2\pi t)$, explicit Laplacian pieces $A_3 R_{\alpha,1}$ and $A_3 R_{\alpha,2}$, closed-form potentials $R_{\alpha,1}$ and $R_{\alpha,2}$ proved equal to $G_{3,\omega_\alpha}(r)$ for all $\alpha \neq 0$ and $r > 0$, zero-value functionals $\varphi_\alpha = G_{3,\omega_\alpha}(0)$ and $\psi_\alpha = A_3 G_{3,\omega_\alpha}(0) = \|\omega_\alpha\|_{L^2(\mathbb{R}^3)}^2$, strict monotonicity and limits of $\varphi_\alpha$, unique critical point $\alpha_c \in (3.71, 3.73)$ and limits of $\psi_\alpha$, and large-$\alpha$ asymptotics.
- **Section 4.3 ($n = 2$ mixed cutoff and Lemma 1)**: Arcsine representation of $g_2$, 2D Fourier transform of the unit ball $J_1(s)/s$, mixed cutoff kernel $\omega_\alpha$, Hankel transform $\hat{\upsilon}(\alpha, t)$, Weber–Schafheitlin limit integral, all five steps of Lemma 1 yielding the four asymptotic bounds on $\theta_{j,1}^\alpha, \theta_{j,2}^\alpha, \theta_{j,3}^\alpha, \theta_j^\alpha$, and convergence $\theta_j^\alpha \to 0$ as $\alpha \to +\infty$.

Minor formula discrepancies identified in `arXiv:2603.28235v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Canonical Carriers

All definitions and theorems are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

- Euclidean space: `EuclideanSpace ℝ (Fin n)`
- Unit sphere surface area $S_{n-1}$ and uniform sphere measure: `TauCeti.roundSphereVolume`, `TauCeti.Probability.uniformSphereMeasure`
- Fundamental solutions and Laplacian $A_n = -\Delta$: `TauCeti.newtonianKernel`, `TauCeti.planarNewtonianKernel`, `InnerProductSpace.laplacian`
- Special functions: `Real.besselJ`, `Real.sineIntegral`, `Real.cosineIntegral`, `Real.fresnelC`, `Real.fresnelS`, `ProbabilityTheory.beta`, `TauCeti.regularizedIncompleteBeta`

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Eqs. (1)–(6)) | [`Defs.lean`](Papers/arxiv_2603_28235/Defs.lean) | `sphereArea`, `fundamentalSolution`, `negLaplacian`, `sphereDoubleAvg`, `sphereKernel`, `sphereKernelGap`, `deformedGreenLambda`, `deformedGreen`, `kernelOfWeight`, `IsNormalizedRadialWeight`, `greenZeroVal1`, `greenZeroVal2`, `radialDeformAux` |
| Sections 2–3: Theorem 1 (Eqs. (7)–(9), (31), Props. 1–2) | [`SphereKernel.lean`](Papers/arxiv_2603_28235/SphereKernel.lean) | `sphereKernel_piecewise`, `sphereKernelGap_abs_sub`, `sphereKernelGap_add`, `continuousOn_sphereKernel`, `sphereKernel_symm_left`, `sphereKernel_symm_right`, `sphereKernel_antitone_left`, `sphereKernel_pos`, `sphereKernel_zero_eq_max`, `sphereKernel_le_zero` |
| Sections 2–3: Theorem 1 Props. 3–4 & derivative bound (Eqs. (12)–(15), (30), (32)–(34)) | [`SphereKernelProps.lean`](Papers/arxiv_2603_28235/SphereKernelProps.lean) | `hasDerivAt_sphereKernel`, `continuousOn_deriv_sphereKernel`, `deriv_sphereKernel_eq_zero_of_le`, `deriv_sphereKernel_neg_of_gt`, `antitoneOn_pow_mul_deriv_sphereKernel`, `negLaplacian_sphereDoubleAvg_eq_of_mem`, `negLaplacian_sphereDoubleAvg_pos_of_mem`, `continuousOn_sphereKernelLapExpr_pos`, `abs_deriv_sphereKernel_le` |
| Sections 2–3: Theorem 2 representation (Eqs. (2), (16)) | [`AveragedGreenRep.lean`](Papers/arxiv_2603_28235/AveragedGreenRep.lean) | `integral_kernelOfWeight_norm_eq_one`, `deformedGreen_eq_double_integral`, `deformedGreenRadial_eq_double_integral`, `deformedGreenRadial_even` |
| Section 1 & Sections 2–3: Scaling (Eq. (4)), decomposition (Eqs. (5)–(6)), Theorem 2 Points 1–2 (Eqs. (17)–(18)) | [`AveragedGreenBasic.lean`](Papers/arxiv_2603_28235/AveragedGreenBasic.lean) | `deformedGreenLambda_two_eq`, `deformedGreenLambda_of_ne_two_eq`, `continuousOn_deformedGreenRadial`, `antitoneOn_deformedGreenRadial`, `deformedGreenRadial_pos`, `deformedGreenRadial_zero_eq_greenZeroVal1`, `tendsto_deformedGreenRadial_nu_zero`, `deformedGreen_eq_radialDeformAux`, `greenZeroVal1_eq_greenZeroVal2`, `deformedGreenRadial_zero_eq_greenZeroVal2`, `fundamentalSolution_half_le_deformedGreenRadial_zero` |
| Sections 2–3: Theorem 2 Points 3–4 (Eqs. (19)–(20), (35)–(37)) & Corollary 1 (Eq. (21)) | [`AveragedGreenDeriv.lean`](Papers/arxiv_2603_28235/AveragedGreenDeriv.lean) | `abs_deriv_deformedGreenRadial_le`, `continuousOn_deriv_deformedGreenRadial`, `deriv_deformedGreenRadial_zero`, `deriv_deformedGreenRadial_of_one_le`, `kernelAutoConv`, `contDiff_deformedGreenRadial_two`, `negLaplacian_deformedGreen_eq_autoConv`, `continuous_negLaplacian_deformedGreen`, `negLaplacian_deformedGreen_zero`, `negLaplacian_deformedGreen_of_one_le`, `cor_1_theorem_2_points_1_to_3`, `cor_1_origin_bounds` |
| Section 4.1: $t = s = 1/2$ (Eqs. (38)–(42)) | [`ExtremalSphere.lean`](Papers/arxiv_2603_28235/ExtremalSphere.lean) | `sphereKernel_half_half_piecewise`, `sphereKernelGap_half_half`, `shellKernel`, `integral_shellKernel_norm_eq_one`, `tendsto_integral_shellKernel_mul`, `tendsto_deformedGreenRadial_shellKernel`, `deformedGreenRadial_shellKernel_zero_eq`, `tendsto_deformedGreenRadial_shellKernel_zero`, `isGLB_deformedGreenRadial_zero` |
| Section 4.2: $n = 3$ exponential family | [`ThreeDimExample.lean`](Papers/arxiv_2603_28235/ThreeDimExample.lean) | `rho3D`, `expKernel3D`, `isNormalizedRadialWeight_expKernel3D`, `lapR1_3D_eq_doubleIntegral`, `lapR2_3D_eq_doubleIntegral`, `r1ThreeD`, `r2ThreeD`, `g3ExpClosedForm`, `radialLaplacian_R1_3D`, `radialLaplacian_R2_3D`, `phi3D`, `psi3D`, `strictAnti_phi3D`, `exists_unique_crit_psi3D`, `tendsto_expKernel3D_asymptotic` |
| Section 4.3: $n = 2$ setup & Lemma 1 Step 1 (Eqs. (43)–(53)) | [`BesselCutoff.lean`](Papers/arxiv_2603_28235/BesselCutoff.lean) | `sphereKernelGap_two_eq_arcsin`, `fourier_ball_2D`, `mixedKernel2D`, `upsilon2D_eq_upsilonHat`, `integral_upsilon2D_eq_theta2D`, `theta2D_eq_add`, `tendsto_integral_besselJ_zero_mul_one`, `lemma_1_step1` |
| Section 4.3: Lemma 1 Steps 2–3 | [`TwoDimHighMomentum.lean`](Papers/arxiv_2603_28235/TwoDimHighMomentum.lean) | `abs_fresnelC_sub_half_le`, `abs_fresnelS_sub_half_le`, `lemma_1_step2`, `lemma_1_step3` |
| Section 4.3: Lemma 1 Steps 4–5 & full Lemma 1 | [`TwoDimCutoff.lean`](Papers/arxiv_2603_28235/TwoDimCutoff.lean) | `lemma_1_step4`, `lemma_1_step5`, `lemma_1_theta_bounds`, `tendsto_theta2D_atTop` |
| Section 4.2 bridge, `## Formalization Notes` counterexamples, and non-vacuity checks | [`ThreeDimBridgeAndErrata.lean`](Papers/arxiv_2603_28235/ThreeDimBridgeAndErrata.lean) | `negLaplacian_deformedGreen_expKernel3D_inner`, `negLaplacian_deformedGreen_expKernel3D_middle`, `negLaplacian_deformedGreen_expKernel3D_zero`, `deformedGreenRadial_expKernel3D_zero`, `deformedGreenRadial_expKernel3D_eq`, `erratum_*`, `nonvacuity_*` |
