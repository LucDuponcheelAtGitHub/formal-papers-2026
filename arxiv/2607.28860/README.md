# Some Remarks on Structured Keyfitz–Kranzer Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ralph Saxton and Katarzyna Saxton**, *"Some remarks on structured Keyfitz-Kranzer systems"*, `arXiv:2607.28860` (v1), *Journal of Elasticity* (2026), DOI: `10.1007/s10659-026-10220-5`.

## Formalization Notes

Source examined: Ralph Saxton and Katarzyna Saxton, *"Some remarks on structured Keyfitz-Kranzer systems"*, `arXiv:2607.28860` (v1, `Ohio-finref4.tex`), DOI: `10.1007/s10659-026-10220-5`.

During formalization, five minor typographical or hypothesis discrepancies in compiled equations and statements of `Ohio-finref4.tex` were identified, counterexampled on genuine domain carriers, and proved in amended form under standard Lean axioms:

1. **Characteristic derivative of $z_x^{-1}$ (Section 3.1, line 501; Section 3.3.1, eq. (3.6), line 566; Section 3.3.2, eq. (3.10), line 606)**.
   - *Source text*: Line 501 writes $D_\mu z_x^{-1} = \mu_0'(\beta)$, line 566 (eq. (3.6)) writes $D_\mu z_x^{-1} = \mu_0'(\alpha)$, and line 606 (eq. (3.10)) writes $D_\lambda z_x^{-1} = 2\phi_z(0) z_0'$.
   - *Mathematical note*: Differentiating $D_\mu z = 0$ in $x$ gives $D_\mu z_x = -\mu_x z_x$ with $\mu_x = \mu_z(z)\, z_x$. Consequently, when $z_x \neq 0$, the chain rule gives $D_\mu(z_x^{-1}) = -z_x^{-2} D_\mu z_x = \mu_x / z_x = \mu_z(z_0(\beta)) = \mu_0'(\beta) / z_0'(\beta)$ (omitting the factor $z_0'(\beta)^{-1}$ in the differential form, and giving $D_\lambda(z_x^{-1}) = 2\phi_z(0)$ in eq. (3.10)). Integrating $D_\mu(z_x^{-1}) = \mu_0'(\beta) / z_0'(\beta)$ immediately yields the source's own integrated identity (3.3) ($z_x^{-1}(t, x(t)) = z_0'(\beta)^{-1}(1 + \mu_0'(\beta)t)$ on line 502).
   - *Lean declarations*: Amended in `dirDeriv_kkMu_inv_deriv_z_eq_repaired` and `radialWeighted_characteristic_formulas` (`SmoothBreakdown.lean`) and `subcase2i_along_sigma` (`SigmaCharacteristics.lean`); counterexample on the smooth classical solution `witnessSol` proved in `erratum_zx_nontrivialblow_counterexample` (`SigmaCharacteristics.lean`).

2. **Leading sign in the $\overleftarrow{S} + J$ singular limit (Section 4.1.2, eq. (4.24), line 867)**.
   - *Source text*: Equation (4.24) writes $\mathbf{0} = \lim_{z_- \to 0^-} \int_s^{\phi(z_+)}(-\xi \mathbf{u}_\xi + (\phi(z)\mathbf{u})_\xi)\,\mathrm{d}\xi = -\phi(z_+)\mathbf{u}_- + \int_{\phi(z_+)^-}^{\phi(z_+)} \mathbf{u}\,\mathrm{d}\xi$.
   - *Mathematical note*: Integrating $-\xi \mathbf{u}_\xi + (\phi(z)\mathbf{u})_\xi = ((-\xi + \phi(z))\mathbf{u})_\xi + \mathbf{u}$ across the backward shock $\xi = s$ (where $(s - \phi(z_-))\mathbf{u}_- = (s - \phi(z_+))\mathbf{u}_*$ and $s \to \phi(z_+)^-$ as $z_- \to 0^-$ with $\phi(0) = 0$) produces $+\phi(z_+)\mathbf{u}_- + \int_s^{\phi(z_+)} \mathbf{u}_*\,\mathrm{d}\xi \to \mathbf{0}$ rather than $-\phi(z_+)\mathbf{u}_- + \int_s^{\phi(z_+)} \mathbf{u}_*\,\mathrm{d}\xi$.
   - *Lean declarations*: Amended in `limit_sj_u_integral_repaired` (`ClassicalRiemann.lean`); counterexample showing the printed expression converges to $(0, 2) \neq (0, 0)$ proved in `erratum_d4_counterexample` (`ClassicalRiemann.lean`).

3. **Secant injectivity hypothesis in the nonlinear $\tilde{K}(q)$ bisector corollary (Section 5.1, Corollary on lines 1364–1384)**.
   - *Source text*: For odd smooth $\tilde{K}$ with $\tilde{K}'(q) > 0$ on $[-1, 1]$ and $\tilde{K}(q_-)/q_- = \tilde{K}(q_+)/q_+$ ($q_- > 0 > q_+$), the corollary concludes $q_+ = -q_-$ and $\Theta_\sigma = (\Theta_+ + \Theta_-)/\|\Theta_+ + \Theta_-\|$.
   - *Mathematical note*: Oddness and $\tilde{K}' > 0$ imply that $q \mapsto \tilde{K}(q)/q$ is positive and even on $[-1, 1]\setminus\{0\}$ and that $q_\sigma = 0$, $K(\Theta_\sigma) = 0$ hold unconditionally (`zDeltaShock_ktilde_zero_cond`), whereas deducing $q_+ = -q_-$ from $\tilde{K}(q_-)/q_- = \tilde{K}(-q_+)/(-q_+)$ additionally requires injectivity of the secant slope $q \mapsto \tilde{K}(q)/q$ on $(0, 1]$ (satisfied, for example, whenever $\tilde{K}$ is strictly convex or strictly concave on $[0, 1]$, as in $\tilde{K}(q) = q^3$), together with $\Theta_+ \neq -\Theta_-$ (as noted in the paper's immediately following Remark on lines 1386–1389).
   - *Lean declarations*: Amended in `zDeltaShock_ktilde_corollary_repaired` (`DeltaShocks.lean`); counterexample $\tilde{K}(q) = 511 q + 20 q^3 - 64 q^5$ (odd, $C^1$, $\tilde{K}' > 0$ on $[-1, 1]$, with $\tilde{K}(1/2)/(1/2) = 512 = \tilde{K}(-1/4)/(-1/4)$) proved in `erratum_ktilde_corollary_counterexample` (`DeltaShocks.lean`).

4. **Sign of the first orthonormal basis vector $\mathbf{e}$ (Section 5.2, Footnote 1 / global Footnote 6, line 1512)**.
   - *Source text*: Footnote 1 (global Footnote 6) writes $\mathbf{e} = (\sin\beta)^{-1}(\Theta_+ \sin\gamma_- - \Theta_- \sin\gamma_+)$ and $\mathbf{f} = (\sin\beta)^{-1}(\Theta_+ \cos\gamma_- - \Theta_- \cos\gamma_+)$, where $\beta = \gamma_+ - \gamma_- \in (0, \pi)$, to represent $\Theta(\gamma) = \cos\gamma\,\mathbf{e} + \sin\gamma\,\mathbf{f}$ with $\Theta(\gamma_\pm) = \Theta_\pm$.
   - *Mathematical note*: Evaluating $\cos\gamma_\pm\,\mathbf{e} + \sin\gamma_\pm\,\mathbf{f} = \Theta_\pm$ requires the opposite sign $\mathbf{e} = (\sin\beta)^{-1}(\Theta_- \sin\gamma_+ - \Theta_+ \sin\gamma_-)$.
   - *Lean declarations*: Amended in `kkBasisE`, `orthonormal_kkBasis`, `cos_smul_kkBasisE_add_sin_smul_kkBasisF_left`, and `cos_smul_kkBasisE_add_sin_smul_kkBasisF_right` (`DeltaShocksTheta.lean`); general refutation of the negated sign when $\cos\gamma_- \neq 0$ proved in `neg_kkBasisE_fails_reconstruction` (`DeltaShocksTheta.lean`) with an explicit `Fin 2` counterexample in `erratum_kkBasisE_counterexample` (`PressurelessGasAndProjection.lean`).

5. **Third-coordinate denominator in relativistic pressureless gas delta shocks (Section 5.2.2, eq. (5.81), line 1638)**.
   - *Source text*: Equation (5.81) writes $\varrho\Theta_\sigma = [v]\sqrt{E_- E_+}\,\bigl(1,\, s,\, (\rho_+\sqrt{E_-} + \rho_-\sqrt{E_+})/(\sqrt{E_-} + \sqrt{E_+})\bigr)$ for $(u_1, u_2, u_3) = (E, E v, \rho)$.
   - *Mathematical note*: Substituting $u_1 = E$, $u_3 = \rho$ into the linear-flux delta-shock formulas of Section 5.2 yields third component $(\rho_+\sqrt{E_-} + \rho_-\sqrt{E_+})/(E_+\sqrt{E_-} + E_-\sqrt{E_+})$ inside the parenthesized vector; multiplying by the outer scalar factor $\sqrt{E_- E_+}$ cancels $E_+\sqrt{E_-} + E_-\sqrt{E_+}$ to $\sqrt{E_-} + \sqrt{E_+}$, so the third coordinate of $\varrho\Theta_\sigma$ itself is $[v](\rho_+\sqrt{E_-} + \rho_-\sqrt{E_+})/(\sqrt{E_-} + \sqrt{E_+})$.
   - *Lean declarations*: Amended in `relState_deltaRH` and `relState_exists_deltaRH`, with exact cancellation identity `relState_gasrel_third_coord_eq` and physical relativistic counterexample `erratum_gasrel_counterexample` (`PressurelessGasAndProjection.lean`).

## Source & Attribution

- **Title**: *Some remarks on structured Keyfitz-Kranzer systems*
- **Authors**: Ralph Saxton, Katarzyna Saxton
- **Copyright**: Copyright © 2026 Ralph Saxton, Katarzyna Saxton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28860 (`arXiv:2607.28860v1`, v1); DOI: https://doi.org/10.1007/s10659-026-10220-5; *Journal of Elasticity* (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documents are an AI-generated mathematical formalization adapted from the source preprint (`Ohio-finref4.tex`). Minor mathematical repairs to typographical formulas in the source are documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every definition, lemma, proposition, theorem, corollary, remark, and appendix identity in `arXiv:2607.28860` (Sections 1–5 and Appendix A) is formalized inside `namespace Papers.arxiv_2607_28860` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses.

## Mathematical Overview & Module Map

The paper studies $n \times n$ structured Keyfitz–Kranzer conservation laws $\mathbf{u}_t + (\phi(\mathbf{u})\mathbf{u})_x = \mathbf{0}$ in polar decomposition $\mathbf{u} = r\Theta$ ($r = \|\mathbf{u}\|$, $\Theta \in S^{n-1}$), classifying reduced systems ($D_\mu\mu = 0$), smooth breakdown on and off the eigenvalue coincidence locus $\Sigma = \{\lambda = \mu\}$, classical self-similar Riemann wave fans and cavitation, and measure-valued delta-shock solutions for weighted-radial ($\phi = \phi(r K(\Theta))$) and purely angular ($\phi = \phi(\Theta)$) fluxes, together with relativistic and nonrelativistic pressureless gas dynamics.

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `LinearHyperbolic.lean` | Section 1 | Flux `kkFlux`, Jacobian `kkJacobianLin` / `kkJacobianMatrix`, characteristic polynomial `(λ(u) - X)^{n-1}(μ(u) - X)`, coincidence locus `kkSigma`, right/left eigenvector basis existence off `Σ` and deficiency on `Σ`. |
| `NonlinearityAndRadial.lean` | Section 1 & Section 3.3.3 | Linear degeneracy of `λ`, nonlinearity failure locus `kkUpsilon`, radial strict-convexity spheres in `Σ`, and radial/angular/weighted-radial gradient identities. |
| `PolarDecomposition.lean` | Section 2 | Radial norm `rad` and unit direction `unitTheta`, classical solutions `IsClassicalKKSol`, polar decoupling `(r_t + (φ r)_x = 0, Θ_t + φ Θ_x = 0)`, and Riemann-invariant transport `D_μ λ = 0`. |
| `HypersphericalCoordinates.lean` | Section 2 | Hyperspherical map `polarSphere`, antipodal angles `antipodeAngles`, angular transport `D_λ ϑ_i = 0` away from coordinate poles, and pole sharpness witness. |
| `CharacteristicScaling.lean` | Section 2 | Characteristic scaling laws `D_λ(r⁻¹ Θ_x) = 0` and `D_λ(r⁻¹ ϑ_x) = 0`, constancy along `λ`-characteristics, and explicit classical blowup solution `witnessSol`. |
| `ReducedSystems.lean` | Section 2 & Section 3.1 | Reduced fluxes `IsReducedFlux`, polar commutator and determinant criteria, Poincaré-lemma classification into radial $\phi(r)$, weighted radial $\phi(r K(\Theta))$, and angular $\phi(\Theta)$ fluxes, $\Sigma/\Upsilon$ reductions, and elastic entropies `r J(Θ)`. |
| `SmoothBreakdown.lean` | Sections 3.1 & 3.2 | Characteristic Riccati and transport ODEs for `μ_x`, `λ_x`, and `z_x`, repaired $D_\mu(z_x^{-1})$ identity, non-entry into `Σ`, and uniform `(r, ϑ_x)` bounds and finite-time `r_x` blowup off `Σ`. |
| `SigmaCharacteristics.lean` | Section 3.3 | Persistence of $\sigma$-characteristics on `Σ`, Subcases 1 & 2ii, Subcase 2i explicit blowup $(1 + 2\phi_z(0) z_0'(\alpha)t)^{-1/2}\mathbf{u}_0(\alpha)$, Subcase 3 explicit blowup $(1 + \phi_0'(\alpha)t)^{-1}\mathbf{u}_0(\alpha)$, eigenvector deficiency on `Σ`, and unboundedness of $\Sigma_C$ and $\Sigma_D$. |
| `ClassicalRiemann.lean` | Section 4 | Scalar $z$-conservation law, Lax/overcompressive shock inequalities, rarefaction waves, all five classical Riemann wave fans for $z_- z_+ > 0$, singular limits as $z_\pm \to 0$, delta-shock deficit for $z_- > 0 > z_+$, and angular cavitation / geometric-optics level sets for $\phi = \phi(\Theta)$. |
| `DeltaShocks.lean` | Section 5 & Section 5.1 | Vector-valued Radon measure `deltaShockVecMeasure`, Reynolds transport and generalized Rankine–Hugoniot balance, two-scale cone Radon measures and weak-$*$ Dirac convergence, polar $\delta$-shock ansatz, $\varrho = 0$ trichotomy, and $\phi = \phi(z)$ delta-shock representation, orthogonal projection onto $\mathrm{span}\{\Theta_-, \Theta_+\}$, and odd monotone $\tilde{K}(q)$ analysis. |
| `DeltaShocksTheta.lean` | Section 5.2 | Fixed-point map `kkFixedPointMap` on $\mathrm{span}\{\Theta_-, \Theta_+\} \cap S^{n-1}$, intermediate-value existence and strict-monotonicity uniqueness, orthogonal/trigonometric/tangent speed and amplitude formulas, and quadratic root solution for linear angular fluxes $\phi(\Theta) = \mathbf{a}\cdot\Theta$. |
| `PressurelessGasAndProjection.lean` | Section 5.2.2 & Appendix A | Relativistic 4-current and stress-energy reduction to $3 \times 3$ angular Keyfitz–Kranzer form, relativistic delta shocks, $c \to \infty$ nonrelativistic limit, nonrelativistic pressureless gas delta shocks and zero-internal-energy overdeterminacy, and projective-tangent Möbius parametrization. |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2607_28860
```
