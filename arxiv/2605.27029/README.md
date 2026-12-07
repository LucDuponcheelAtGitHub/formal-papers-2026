# Generalization of Newton's minimal resistance problem to Riemannian surfaces (`arXiv:2605.27029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael López, *Generalization of Newton's minimal resistance problem to
Riemannian surfaces*, `arXiv:2605.27029v1`
(`newton-Riemannian-surfaces.tex`, compiled lines 1–797 up to
`\end{document}`; post-`\end{document}` lines 799–875 are excluded), proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
megatheorems.

## Source & Attribution

- **Title**: *Generalization of Newton's minimal resistance problem to Riemannian surfaces*
- **Author(s)**: Rafael López
- **Copyright**: Copyright © 2026 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27029 (`arXiv:2605.27029v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Refutation Summary

Every compiled mathematical definition, construction, intermediate lemma, proposition, theorem, and
corollary in `newton-Riemannian-surfaces.tex` (Sections 1–6,
lines 1–797) is formalized strictly inside `namespace Papers.arxiv_2605_27029` under standard Lean
axioms.

Two compiled claims in `arXiv:2605.27029v1` are mathematically false as stated under the paper's
standing hypotheses and are explicitly refuted by zero-`sorry` standard-Lean-axioms counterexample
theorems, alongside sharp repaired formulations for the valid parameter regimes:

- **Theorem 5.1 (Eq. (20), `newton-Riemannian-surfaces.tex:554-571`)** is
  refuted by `Papers.arxiv_2605_27029.weierstrassErdmann_counterexample_one_three` and
  `Papers.arxiv_2605_27029.weierstrassErdmann_broken_curve_counterexample` (and its smooth
  `π/3` boundary coincidence is witnessed by
  `Papers.arxiv_2605_27029.GeodesicSurface.smooth_pi_div_three_satisfies_weierstrassErdmann`).
  Downstream **Corollary 5.2 (`newton-Riemannian-surfaces.tex:577-584`)** remains
  true and is proved directly from the simultaneous Weierstrass–Erdmann system without using the
  false `p * q = f(u)^2 / 3` equivalence.
- **Corollary 5.6 (`newton-Riemannian-surfaces.tex:649-655`)** is refuted as a
  blanket non-strong-minimality claim for all `3 u'^2 > f(u)^2` by
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_isStrongLocalMinOn_of_ge_one` and
  `Papers.arxiv_2605_27029.exp_loxodrome_counterexample_corollary56`; the repaired theorem on the
  strictly intermediate slope regime `1 / √3 < k < 1` is
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_strictWeakMin_not_strongMin_of_lt_one`.

Additional domain-condition and proof-detail discrepancies across Sections 3–6 (all proved and
witnessed under standard Lean axioms) are documented in
[Formalization Notes](#formalization-notes).

## Module Overview

| Module | Source Coverage (`arXiv:2605.27029v1`) | Key Highlights |
| :--- | :--- | :--- |
| [`GeodesicSurface.lean`](Papers/arxiv_2605_27029/GeodesicSurface.lean) | Sections 2 & 4 (Eqs. (2)–(6), (10), (16), (17)) | `GeodesicSurface`, elastic reflection, `divergence_radialFlow_eq_zero_iff`, space-form immersions ($\mathbb{S}^2$, $\mathbb{R}^2$, $\mathbb{H}^2$), `resistanceParametric`, `resistance`, `radialPotential`, `invRadialPotential`, admissible classes, `loxodromeProfile`, `truncatedLoxodrome`. |
| [`Extremals.lean`](Papers/arxiv_2605_27029/Extremals.lean) | Section 3 (items 3.1–3.8; Eqs. (7)–(9), (11)–(13)) | `IsParametricExtremal`, `exists_conservation_const`, meridian/parallel global optimality, `eq_meridian_of_exists_derivWithin_snd_eq_zero`, `IsGraphExtremal`, `secondFactor_eq_zero_iff_const_slope`, space-form loxodrome classifications (`sphereLoxodrome`, `euclideanSpiral`, `hyperbolicLoxodrome`), `π/3` extremals. |
| [`AerodynamicCircle.lean`](Papers/arxiv_2605_27029/AerodynamicCircle.lean) | End of Section 3 (Proposition 3.10, Eq. (14)) & Section 4 (Example 4.1–Corollary 4.5, Eqs. (17)–(19)) | `circularArc`, `tangentCircleUpper`, `tangentCircleLower`, acute-sector resistance and limits (`0` and `π/2`), polar-segment / oscillating-profile non-existence in `AdmissibleInitial` and `AdmissibleBounded`, `optimal_truncatedLoxodrome`, `loxodromeProfile_not_minimizer_of_lt_amplitude`. |
| [`GlobalMinimizers.lean`](Papers/arxiv_2605_27029/GlobalMinimizers.lean) | Section 1, Section 4 ($\Phi(u)$), & Section 6 (Theorems 6.1–6.2, Remark 6.3) | `potentialIntegrand`, `convexEnvelope` ($g^{**}$), `le_convexEnvelope_of_convexOn_minorant`, `global_minimizer_dichotomy`, `loxodromeProfile_isUniqueGlobalMin_of_amplitude_le`, `truncatedLoxodrome_isGlobalMin_of_lt_amplitude`, `delayedTruncatedLoxodrome`, space-form potentials and benchmarks. |
| [`LocalMinDefs.lean`](Papers/arxiv_2605_27029/LocalMinDefs.lean) | Infrastructure for Section 3 (Proposition 3.9) & Section 5 | `graphMomentum`, `graphHamiltonian`, `secondDeriv_graphLagrangian_snd`, `IsWeakLocalMinOn`, `IsStrictWeakLocalMinOn`, `IsStrictPiecewiseWeakLocalMinOn`, `IsBrokenWeakLocalMinOn`, `IsStrongLocalMinOn`, conformal pullback neighborhoods. |
| [`LocalMinimizers.lean`](Papers/arxiv_2605_27029/LocalMinimizers.lean) | Section 3, Proposition 3.9 | `legendre_nonneg_of_isWeakLocalMin` ($f(u)^2 \le 3 u'^2$) and `legendre_pos_of_isGraphExtremal_of_isWeakLocalMin` ($f(u)^2 < 3 u'^2$ for weak-minimum graph extremals). |
| [`CentralField.lean`](Papers/arxiv_2605_27029/CentralField.lean) | Section 5: Lemma 5.4 (Eq. (21)), Theorem 5.5, Corollary 5.6 | `centralFieldDomain`, `centralFieldParam`, `centralFieldJacobian`, `centralFieldParam_contDiffOn_equiv`, `centralField_hilbertInvariant_exact`, `loxodrome_in_centralField_isWeakLocalMin`, `loxodrome_strictWeakMin_not_strongMin_of_lt_one`, `loxodrome_isStrongLocalMinOn_of_ge_one`, `exp_loxodrome_counterexample_corollary56`. |
| [`WeierstrassErdmann.lean`](Papers/arxiv_2605_27029/WeierstrassErdmann.lean) | Section 5: Theorem 5.1 (Eq. (20)), Corollary 5.2, Theorem 5.3 | `IsWeakPiecewiseGraphLocalMinOn`, `weierstrassErdmann_of_isBrokenWeakLocalMin`, `weierstrassErdmann_iff_eq`, `weierstrassErdmann_broken_curve_counterexample`, direct `smooth_at_of_isBrokenWeakLocalMin` & `smooth_at_of_piecewiseWeakLocalMin_of_pos`, `weierstrassExcess`, `not_isStrongLocalMin_of_exists_deriv_lt_warping`, `not_isStrongLocalMin_of_isGraphExtremal_lt`, `isStrongLocalMinOn_const`. |

## Formalization Notes

This document records statement discrepancies, domain-condition refinements, and proof-detail
adjustments identified while formalizing Rafael López, *Generalization of Newton's minimal
resistance problem to Riemannian surfaces* (`arXiv:2605.27029v1`, source file
`newton-Riemannian-surfaces.tex`, compiled lines 1–797 up to
`\end{document}`) in Lean 4 under standard Lean axioms. Items 6 and 8 below refute compiled
claims in `arXiv:2605.27029v1` and are accompanied by zero-`sorry` counterexample theorems and
sharp repaired formulations in the valid parameter regimes; the remaining items refine domain
bounds or clarify proof arguments without affecting validity of the main conclusions.

### 1. Theorem 3.6 (`newton-Riemannian-surfaces.tex:293-314`): Sign of the loxodrome slope constant $k$

- **Source statement**: Theorem 3.6 states that solutions to the second Euler–Lagrange factor
  $$f(u)u'' - \frac{f(u)u'}{v'}v'' - f'(u)u'^2 = 0$$
  are given by $u' = k v' f(u)$ where $k$ is a *positive* constant ($k > 0$), and the proof
  integrates $\frac{u''}{u'} - \frac{v''}{v'} - \frac{f'(u)}{f(u)} u' = 0$ to deduce $k > 0$.
- **Mathematical observation**: Integrating the second factor (together with the parallel branch
  $u' \equiv 0$) yields an arbitrary real constant $k \in \mathbb{R}$, not necessarily positive.
  Positivity $k > 0$ holds if and only if $u'$ and $v'$ share the same sign ($u' v' > 0$).
- **Formalization**:
  - `Papers.arxiv_2605_27029.GeodesicSurface.secondFactor_eq_zero_iff_const_slope` (`Extremals.lean`)
    establishes the exact equivalence for general $k \in \mathbb{R}$.
  - `Papers.arxiv_2605_27029.GeodesicSurface.pos_slope_iff_exists_deriv_mul_pos` and
    `Papers.arxiv_2605_27029.GeodesicSurface.pos_slope_iff_forall_deriv_mul_pos` (`Extremals.lean`)
    characterize $k > 0$ by $u' v' > 0$.
  - `Papers.arxiv_2605_27029.neg_exp_satisfies_second_factor_no_pos_slope` (`Extremals.lean`)
    provides an explicit witness on `euclideanGeodesicSurface` ($f(u) = u$): $u(v) = e^{-v}$ on
    $[0, 1]$ satisfies `IsGraphExtremal` and the second-factor ODE while admitting no $k > 0$ with
    $u'(v) = k f(u(v))$.

### 2. Corollary 3.7 (`newton-Riemannian-surfaces.tex:320-327`): Parameter range for space-form loxodromes

- **Source statement**: Corollary 3.7 lists the explicit space-form loxodromes for $A \in \mathbb{R}$:
  - $\mathbb{S}^2$: $u(v) = 2\arctan(A e^{kv}) - \frac{\pi}{2}$,
  - $\mathbb{R}^2$: $u(v) = A e^{kv}$,
  - $\mathbb{H}^2$: $u(v) = 2\operatorname{artanh}(A e^{kv})$.
- **Mathematical observation**: Requiring the curve to remain inside the radial domain where
  $f(u) > 0$ (i.e., $(-\pi/2, \pi/2)$ on $\mathbb{S}^2$ and $(0, \infty)$ on $\mathbb{R}^2$ and
  $\mathbb{H}^2$) restricts $A$ to $A > 0$ in all three space forms, together with $A e^{kv} < 1$ on
  the domain interval in $\mathbb{H}^2$ (matching the range of $\tanh(u/2)$ for $u > 0$).
- **Formalization**:
  - `Papers.arxiv_2605_27029.isGraphExtremal_sphereLoxodrome`,
    `Papers.arxiv_2605_27029.exists_eqOn_sphereLoxodrome_of_isGraphExtremal`,
    `Papers.arxiv_2605_27029.isGraphExtremal_euclideanSpiral`,
    `Papers.arxiv_2605_27029.exists_eqOn_euclideanSpiral_of_isGraphExtremal`,
    `Papers.arxiv_2605_27029.isGraphExtremal_hyperbolicLoxodrome`, and
    `Papers.arxiv_2605_27029.exists_eqOn_hyperbolicLoxodrome_of_isGraphExtremal`
    (`Extremals.lean`) establish exact two-sided characterizations with $A > 0$ (and $A e^{kv} < 1$
    on $\mathbb{H}^2$).

### 3. Proposition 3.9 (`newton-Riemannian-surfaces.tex:361-371`): Non-strict vs. strict Legendre condition in the proof

- **Source statement & proof**: Proposition 3.9 states that if an extremal curve $\gamma(t) =
  \Psi(u(t), t)$ is a weak local minimum, then $3u'^2 > f(u)^2$. The proof computes
  $\frac{\partial^2 \mathcal{L}}{\partial u'^2} = \frac{2 f(u)^2 (3 u'^2 - f(u)^2)}{(f(u)^2 + u'^2)^3}$
  and invokes the Legendre necessary condition as strict positivity
  $\frac{\partial^2 \mathcal{L}}{\partial u'^2} > 0$.
- **Mathematical observation**: For a general Lagrangian, weak local minimality implies only the
  *non-strict* Legendre necessary condition $\frac{\partial^2 \mathcal{L}}{\partial u'^2} \ge 0$,
  i.e., $f(u)^2 \le 3 u'^2$, which alone does not rule out the inflection boundary $3 u'^2 = f(u)^2$.
  Nevertheless, for graph extremals $u' = k f(u)$ of Newton's resistance functional, the boundary
  slope $3 k^2 = 1$ can still be excluded using a cubic boundary-vanishing perturbation $\zeta$
  since $\frac{\partial^3 \mathcal{L}}{\partial u'^3} \neq 0$ along $3 u'^2 = f(u)^2$, so the strict
  statement of Proposition 3.9 remains true.
- **Formalization**:
  - `Papers.arxiv_2605_27029.GeodesicSurface.secondDeriv_graphLagrangian_snd_pos_iff` and
    `Papers.arxiv_2605_27029.GeodesicSurface.secondDeriv_graphLagrangian_snd_nonneg_iff`
    (`LocalMinDefs.lean`) give the exact algebraic characterizations of strict and non-strict
    Legendre inequalities.
  - `Papers.arxiv_2605_27029.GeodesicSurface.legendre_nonneg_of_isWeakLocalMin`
    (`LocalMinimizers.lean`) proves the general non-strict Legendre condition $f(u)^2 \le 3 u'^2$
    for all $C^1$ weak local minimizers.
  - `Papers.arxiv_2605_27029.GeodesicSurface.legendre_pos_of_isGraphExtremal_of_isWeakLocalMin`
    (`LocalMinimizers.lean`) proves Proposition 3.9 rigorously ($f(u)^2 < 3 u'^2$ for weak-minimum
    graph extremals) by ruling out $3 k^2 = 1$ with an asymmetric cubic bump variation.

### 4. Proposition 3.10 (Eq. (14), `newton-Riemannian-surfaces.tex:382-398`): Acute-sector restriction $0 < v_0 < \pi / 2$

- **Source statement**: Proposition 3.10 asserts for $0 < v_0 < \pi$ that a circle $C_{\mathrm{tan}}$
  centered at $(u_c, 0)$ tangent to the rays $v = \pm v_0$ on $v \in [-v_0, v_0]$ has resistance
  $\mathcal{R}[C_{\mathrm{tan}}] = \cot v_0 + v_0(1 - \cot^2 v_0)$ (Eq. (14)). (Note also the minor symbol
  inconsistency $C_{\mathrm{tan}}$ vs. $C_{\mathrm{tang}}$ at `newton-Riemannian-surfaces.tex:388`.)
- **Mathematical observation**: Tangent circles centered on the positive $x$-axis meet both rays
  $v = \pm v_0$ in $[-v_0, v_0]$ only for acute half-angles $0 < v_0 < \pi / 2$. When
  $\pi / 2 < v_0 < \pi$, the discriminant $\cos^2 v - \cos^2 v_0$ becomes negative at
  $v = \pi / 2 \in [-v_0, v_0]$, and $\cot v_0 + v_0(1 - \cot^2 v_0)$ can be negative (for instance
  $-1$ at $v_0 = 3\pi / 4$) whereas the resistance functional is everywhere nonnegative.
- **Formalization**:
  - `Papers.arxiv_2605_27029.obtuse_sector_cot_formula_neg` (`AerodynamicCircle.lean`) witnesses
    that at $v_0 = 3\pi / 4 \in (0, \pi)$, $\cot v_0 + v_0(1 - \cot^2 v_0) = -1 < 0$,
    $\cos^2(\pi / 2) - \cos^2 v_0 < 0$, while `euclideanGeodesicSurface.resistance u (-v₀) v₀ ≥ 0`
    for every function `u`.
  - `Papers.arxiv_2605_27029.resistance_tangentCircleUpper`,
    `Papers.arxiv_2605_27029.resistance_tangentCircleLower`,
    `Papers.arxiv_2605_27029.tendsto_tangentCircle_ratio_zero`, and
    `Papers.arxiv_2605_27029.tendsto_tangentCircle_ratio_pi_div_two` (`AerodynamicCircle.lean`)
    prove the closed form and both asymptotic limits ($2/3$ as $v_0 \to 0^+$ and $1/2$ as
    $v_0 \to (\pi / 2)^-$) on the sharp acute-sector domain $v_0 \in (0, \pi / 2)$.

### 5. Section 4 (`newton-Riemannian-surfaces.tex:470-475`): Latitude shift in the spherical conformal potential $\Phi(u)$

- **Source statement**: For the sphere $\mathbb{S}^2$ ($c = 1$) with warping $f(u) = \cos u$,
  Section 4 writes $\Phi(u) = \log(\tan \frac{u}{2})$.
- **Mathematical observation**: In the latitude parametrization of Section 2, $u \in (-\pi/2, \pi/2)$
  and $f(u) = \cos u$, whose antiderivative is $\int \frac{du}{\cos u} =
  \log \tan\!\left(\frac{u + \pi / 2}{2}\right)$ up to an additive constant (matching colatitude
  $\tilde{u} = \frac{\pi}{2} - u$, whereas unshifted $\log \tan(u / 2)$ fails to be increasing or
  real-logarithm-defined across $(-\pi/2, 0]$).
- **Formalization**:
  - `Papers.arxiv_2605_27029.radialPotential_sphereGeodesicSurface` (`GlobalMinimizers.lean`) proves
    `sphereGeodesicSurface.radialPotential u₀ u₁ = log(tan((u₁ + π/2)/2)) - log(tan((u₀ + π/2)/2))`
    on $(-\pi/2, \pi/2)$.
  - `Papers.arxiv_2605_27029.sphereGeodesicSurface_unshifted_log_tan_neg`
    (`GlobalMinimizers.lean`) witnesses at $u_0 = 0 < u_1 = \pi/3$ that the true spherical radial
    potential is strictly positive while the unshifted difference
    $\log \tan((\pi/3)/2) - \log \tan(0/2)$ is strictly negative.

### 6. Theorem 5.1 (Eq. (20), `newton-Riemannian-surfaces.tex:554-571`) [Refuted]: Spurious corner equation $p \cdot q = \frac{1}{3} f(u(v_0))^2$

- **Source claim**: Theorem 5.1 states that a piecewise-$C^1$ extremal $u = u(v)$ with nonzero
  one-sided slopes $p = u'(v_0^-) \neq 0$ and $q = u'(v_0^+) \neq 0$ has a corner at $v_0$ if and
  only if $p \cdot q = \frac{1}{3} f(u(v_0))^2$ (Eq. (20)).
- **Refutation**: The proof divides the Weierstrass–Erdmann Hamiltonian continuity equation
  $H(u, p) = H(u, q)$ by the momentum continuity equation $p_u(u, p) = p_u(u, q)$. Equating only
  the ratio $H / p_u$ discards an overall scale and admits spurious solutions satisfying
  $p \cdot q = \frac{1}{3} f(u_0)^2$ where neither momentum nor Hamiltonian is continuous. Indeed,
  solving the two-equation system $p_u(u_0, p) = p_u(u_0, q)$ and $H(u_0, p) = H(u_0, q)$
  simultaneously yields $p = q$ unconditionally on `S.radialDomain`, so no piecewise-$C^1$ minimizer
  can satisfy both corner equations with $p \neq q$; conversely, $p = q = f(u_0) / \sqrt{3}$
  satisfies $p \cdot q = \frac{1}{3} f(u_0)^2$ without presenting a corner.
- **Formalization**:
  - `Papers.arxiv_2605_27029.weierstrassErdmann_counterexample_one_three`
    (`WeierstrassErdmann.lean`) shows at $(u_0, p, q) = (3, 1, 3)$ on `euclideanGeodesicSurface`
    that $p \cdot q = f(u_0)^2 / 3$ and $H(u_0, p)/p_u(u_0, p) = H(u_0, q)/p_u(u_0, q)$ hold, yet
    $p \neq q$, $p_u(u_0, p) \neq p_u(u_0, q)$, and $H(u_0, p) \neq H(u_0, q)$.
  - `Papers.arxiv_2605_27029.weierstrassErdmann_broken_curve_counterexample`
    (`WeierstrassErdmann.lean`) constructs the broken Euclidean extremal $u(v) = 3 e^{v/3}$ for
    $v \le 0$ and $u(v) = 3 e^v$ for $v > 0$ on $[-1, 1]$ satisfying `IsGraphExtremal` on both
    subintervals, $p = 1$, $q = 3$, $p \cdot q = f(u(0))^2 / 3$, and equal $H / p_u$ ratios, while
    both `graphMomentum` and `graphHamiltonian` jump at $v = 0$ and both parametric and vertical
    piecewise-$C^1$ weak local minimality fail.
  - `Papers.arxiv_2605_27029.GeodesicSurface.smooth_pi_div_three_satisfies_weierstrassErdmann`
    (`WeierstrassErdmann.lean`) witnesses the smooth boundary case $p = q = f(u_0) / \sqrt{3}$
    satisfying $p \cdot q = \frac{1}{3} f(u_0)^2$.
  - `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassErdmann_ratio_iff` and
    `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassErdmann_iff_eq`
    (`WeierstrassErdmann.lean`) prove both the ratio equivalence and the full equivalence
    $(p_u(u_0, p) = p_u(u_0, q) \land H(u_0, p) = H(u_0, q)) \iff p = q$.
  - **Downstream Corollary 5.2 (`newton-Riemannian-surfaces.tex:577-584`)**: In the
    paper, Corollary 5.2 relies on $p \cdot q = \frac{1}{3} f(u(v_2))^2$; our formalization proves
    Corollary 5.2 validly without the false equivalence, via
    `Papers.arxiv_2605_27029.GeodesicSurface.smooth_at_of_isBrokenWeakLocalMin`,
    `Papers.arxiv_2605_27029.GeodesicSurface.not_isBrokenWeakLocalMin_of_corner`
    (from `weierstrassErdmann_iff_eq`),
    `Papers.arxiv_2605_27029.GeodesicSurface.smooth_at_of_piecewiseWeakLocalMin_of_pos`, and
    `Papers.arxiv_2605_27029.GeodesicSurface.not_isWeakPiecewiseGraphLocalMin_of_pos_corner`
    (from monotonicity of $p_u$ on $[f / \sqrt{3}, \infty)$ and the Legendre condition). The
    algebraic lemma `Papers.arxiv_2605_27029.GeodesicSurface.no_positive_corner_of_legendre` is
    also retained separately.

### 7. Theorem 5.3 (`newton-Riemannian-surfaces.tex:588-605`): Positive-slope / strict endpoint monotonicity requirement

- **Source statement**: Theorem 5.3 states that if $u \in \mathcal{C}_{0,1}^m$ is an extremal
  connecting $A = (u_0, v_0)$ and $B = (u_1, v_1)$ with $u'(v) < f(u(v))$ at some point, then
  there is no strong local minimizer among smooth extremals in $\mathcal{C}_{0,1}^m$.
- **Mathematical observation**: When $u_0 = u_1$ (as remarked in Section 4,
  `newton-Riemannian-surfaces.tex:453`), the class $\mathcal{C}_{0,1}^m$ consists solely of the
  constant function $u(v) = u_0$ (a parallel), whose slope is $0 < f(u_0)$ everywhere yet which is
  trivially a strong local minimizer in $\mathcal{C}_{0,1}^m$ because no other admissible curves
  exist. Ruling out strong local minimality requires $u_0 < u_1$ (equivalently $0 < u'(v^*) <
  f(u(v^*))$ for some $v^* \in [v_0, v_1]$).
- **Formalization**:
  - `Papers.arxiv_2605_27029.GeodesicSurface.eqOn_const_of_mem_admissibleMonotone` and
    `Papers.arxiv_2605_27029.GeodesicSurface.isStrongLocalMinOn_const`
    (`WeierstrassErdmann.lean`) verify the equal-endpoint degeneracy.
  - `Papers.arxiv_2605_27029.GeodesicSurface.not_isStrongLocalMin_of_exists_deriv_lt_warping`
    and `Papers.arxiv_2605_27029.GeodesicSurface.not_isStrongLocalMin_of_isGraphExtremal_lt`
    (`WeierstrassErdmann.lean`) establish the variational failure of strong local minimality under
    $0 < u'(v^*) < f(u(v^*))$ and for strictly increasing graph extremals ($u(v_0) < u(v_1)$).

### 8. Corollary 5.6 (`newton-Riemannian-surfaces.tex:649-655`) [Refuted]: Strong local minimality for loxodromes with $k \ge 1$

- **Source claim**: Corollary 5.6 asserts that every regular loxodromic extremal connecting two
  points $A$ and $B$ and satisfying the strict Legendre condition $3u'^2 > f(u)^2$ is a strict
  weak local minimizer, *but fails to be a strong local minimizer*.
- **Refutation**: For positive-slope loxodromes $u' = k f(u)$, the strict Legendre condition
  $3 u'^2 > f(u)^2$ is equivalent to $k > 1 / \sqrt{3}$, whereas non-strong-minimality requires
  $u' < f(u)$, i.e., $k < 1$ (equivalently $\Delta v > \Phi_{u_0}(u_1)$). Whenever
  $\Delta v \le \Phi_{u_0}(u_1)$, one has $k \ge 1$, so $3 u'^2 \ge 3 f(u)^2 > f(u)^2$ holds, and
  Theorem 6.1 shows that the loxodrome is the unique global minimizer in
  $\mathcal{C}_{0,1}^m$ and therefore IS a strong local minimizer. Thus Corollary 5.6 holds on
  $1 / \sqrt{3} < k < 1$ and is false for $k \ge 1$.
- **Formalization**:
  - `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_isStrongLocalMinOn_of_ge_one`
    (`CentralField.lean`) proves that for every `GeodesicSurface` and every $u_0 < u_1$ in
    `radialDomain`, $v_0 < v_1$ with $v_1 - v_0 \le \Phi_{u_0}(u_1)$, `S.loxodromeProfile` is
    both a strict weak local minimizer and a strong local minimizer.
  - `Papers.arxiv_2605_27029.exp_loxodrome_counterexample_corollary56` (`CentralField.lean`)
    exhibits the concrete Euclidean witness $u(v) = e^v$ on $[0, 1]$ ($k = 1$), proving
    simultaneously `IsGraphExtremal`, $f(u)^2 < 3 u'^2$, `IsStrictPiecewiseWeakLocalMinOn`,
    `IsStrictWeakLocalMinOn`, and `IsStrongLocalMinOn`.
  - `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_strictWeakMin_not_strongMin_of_lt_one`
    (`CentralField.lean`) proves the valid sharp corollary on the regime $1 / \sqrt{3} < k < 1$.
  - No downstream results in Section 6 are affected, as Section 6 explicitly restricts to
    $\Delta v > L$ (i.e., $k < 1$) when constructing truncated minimizers.

### 9. Section 6 (`newton-Riemannian-surfaces.tex:682`, proof of Theorem 6.1): Inflection point of $g(p) = (1 + p^2)^{-1}$

- **Source statement**: In the proof of Theorem 6.1, the text writes that
  $g(p) = \frac{1}{1 + p^2}$ is concave on $[0, 1)$ and convex on $(1, \infty)$.
- **Mathematical observation**: Because $g''(p) = \frac{2(3p^2 - 1)}{(1 + p^2)^3}$, the actual
  inflection point of $g$ is $p = 1 / \sqrt{3}$: $g$ is concave on $[0, 1 / \sqrt{3}]$ and convex on
  $[1 / \sqrt{3}, \infty)$ (failing to be either convex or concave on $[0, 1]$). The formula for the
  lower convex envelope $g^{**}$ on $[0, \infty)$ nonetheless still transitions at $p = 1$, where
  the line $1 - \frac{1}{2} p$ from $(0, 1)$ is tangent to $g$, so the proof's global lower bound
  and Theorems 6.1–6.2 remain completely valid.
- **Formalization**:
  - `Papers.arxiv_2605_27029.concaveOn_potentialIntegrand_Icc`,
    `Papers.arxiv_2605_27029.convexOn_potentialIntegrand_Ici`,
    `Papers.arxiv_2605_27029.not_convexOn_potentialIntegrand_Icc`, and
    `Papers.arxiv_2605_27029.not_concaveOn_potentialIntegrand_Icc` (`GlobalMinimizers.lean`)
    prove the exact inflection decomposition at $1 / \sqrt{3}$ and its failure on $[0, 1]$.
  - `Papers.arxiv_2605_27029.le_convexEnvelope_of_convexOn_minorant` (`GlobalMinimizers.lean`)
    establishes that $g^{**}$ is the exact greatest convex minorant of $g$ on $[0, \infty)$.
