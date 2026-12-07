# Formalization of *Duck hunting with quantum mechanics* (`arXiv:2608.00579v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Artem Alexandrov, *"Duck hunting with quantum mechanics"* (`arXiv:2608.00579v3`, compiled source `main.tex`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry` placeholders.

## Formalization Notes

All line and label references below refer to the compiled source `main.tex` (`arXiv:2608.00579v3`). Each mathematical discrepancy is backed by a compiling counterexample or witness in [`ErrataAndWitnesses.lean`](Papers/arxiv_2608_00579/ErrataAndWitnesses.lean).

### 1. Complex Fold Points in the Central Diamond (`NFP-c`) (`main.tex:374`)

- **Source statement**: For $|B| < 1$ and $|A| + |B| < 1$, `main.tex:374` writes
  $$\tau_\pm = \frac{\pi(1 \pm \delta)}{2} \mp i \delta \operatorname{arccosh}\!\left(\frac{1 \mp B}{A}\right), \qquad \delta = \operatorname{sgn}(A).$$
- **Note**: Because $f_\pm(\tau) = \frac{1}{2}(1 \pm (B + A \cos \tau))$, solving $f_\pm(\tau_\pm) = 0$ requires $\cos \tau_\pm = \frac{\mp 1 - B}{A}$, i.e., $\cosh y_\pm = \frac{1 \pm B}{|A|}$ rather than $\frac{1 \mp B}{A}$:
  1. The sign of $B$ inside $\operatorname{arccosh}$ is inverted between $\tau_+$ and $\tau_-$.
  2. Using $A$ instead of $|A|$ makes $(1 \mp B)/A < 0$ when $A < 0$ (outside the real domain $[1, \infty)$ of $\operatorname{arccosh}$).
- **Amended statement & witness**: `Defs.lean` defines `rsjComplexFoldDiamondPlus` using $\operatorname{arccosh}((1 + B)/|A|)$ and `rsjComplexFoldDiamondMinus` using $\operatorname{arccosh}((1 - B)/|A|)$, proved exact roots in `rsjFPlusC_rsjComplexFoldDiamondPlus` and `rsjFMinusC_rsjComplexFoldDiamondMinus`. Theorem `errata_nfp_diamond_counterexample` verifies that at $(A, B) = (0.3, 0.2)$ the source formula yields $f_+(\tau_+^{\text{paper}}) = 1/5 \neq 0$, and at $(-0.3, 0.2)$ yields $(1 - B)/A = -8/3 < 1$.

### 2. Closed Inequalities in Regime Table `tab:FP-regimes` (`main.tex:332–335`)

- **Source statement**: `tab:FP-regimes` defines the four regimes (`2FP`, both `SFP` strips, and `NFP`) using non-strict inequalities ($\ge, \le$), stating that `2FP` has $\tau_\pm \in \mathbb{R}$, `SFP` has one real and one complex fold, and `NFP` has $\tau_\pm \in \mathbb{C}$.
- **Note**: At the boundary lines $|A| = |1 \pm B|$ (and at $A = 0, |B| = 1$), the closed regions overlap and fold points are neither distinct, simple, nor absent:
  - $(A, B) = (0, 1)$ satisfies the closed `SFP` inequalities with $B > 0$, yet $f_-(\tau) \equiv 0$ identically (`deriv f₋ ≡ 0`, violating simple-fold nondegeneracy).
  - $(A, B) = (2, 1)$ lies in both closed `2FP` and closed `SFP` (`rsjFoldPlus 2 1 = π` with `deriv (f₊) π = 0`); $(A, B) = (1, 2)$ lies in both closed `SFP` and closed `NFP` (`rsjFoldMinus 1 2 = π` with `deriv (f₋) π = 0`).
- **Amended statement & witness**: `Defs.lean` introduces strict open regimes `IsTwoFoldRegime`, `IsSingleFoldRegime`, and `IsNoFoldRegime` (proving mutual disjointness and off-boundary trichotomy), alongside the closed predicates `IsTwoFoldRegimeClosed`, `IsSingleFoldRegimeClosed`, and `IsNoFoldRegimeClosed`. Theorem `errata_closed_regime_boundary_counterexample` witnesses all three boundary degeneracies.

### 3. Negative-`A` Fold Symmetry Notation (`main.tex:445`)

- **Source statement**: On `main.tex:445`, *"Let $A > 0$ and we have a single fold point, say $\tau_+$. When $A < 0$, we still have a real fold point $\tau_- = \pi - \tau^+$."*
- **Note**: Negating $A \mapsto -A$ shifts $\tau \mapsto \tau + \pi$, mapping $\cos\tau \mapsto -\cos\tau$, which reflects each fold type into itself ($\tau_\pm(-A, B) = \pi - \tau_\pm(A, B)$) rather than swapping $\tau_+$ into $\tau_-$. The swap $\tau_+ \leftrightarrow \tau_-$ corresponds instead to $B \mapsto -B$ (noted accurately on `main.tex:341, 357`).
- **Witness**: `rsjFoldPlus_neg_A`, `rsjFoldMinus_neg_A`, `rsjLinearMatrix_neg_A_eq_shift`, and `rsjMonodromy_neg_A_invariants` verify the exact $\tau \mapsto \tau + \pi$ shift and monodromy invariance.

### 4. Weierstrass Action-Form Prefactor `C` (`main.tex:802–804` vs. `970–972`)

- **Source statement**: Appendix B (`main.tex:802–804`) writes $\Omega = 2C\sqrt{(u^2 - u_0^2)(u^2 - u_\infty^2)}/(1 + u^2)^2\,du$ with $C = \sqrt{1 - (A - B)^2}$ and $\Omega = 2\sqrt{f_-(\tau)f_+(\tau)}\,d\tau$, whereas Appendix D (`main.tex:970–972`) writes $I = C \int_0^{u_0} \sqrt{(u_0^2 - u^2)(u_\infty^2 - u^2)}/(1 + u^2)^2\,du$ with $C = 2\sqrt{(A - B)^2 - 1} > 0$.
- **Note**: In the `2FP` regime ($1 + |B| < A$), $(A - B)^2 > 1$, so $1 - (A - B)^2 < 0$ (whose real square root vanishes and complex norm misses the factor of $2$ relative to $du = \frac{1}{2}(1 + u^2)\,d\tau$ when multiplying $2\sqrt{f_- f_+}\,d\tau = \sqrt{(B + A\cos\tau)^2 - 1}\,d\tau$). Including the factor $2$ from $d\tau = 2\,du/(1+u^2)$ and algebraic sign matching gives $C = 2\sqrt{(A - B)^2 - 1}$.
- **Amended statement & witness**: `EllipticWeierstrass.lean` defines `rsjActionFormConst A B = 2 * √((A - B)² - 1)` and proves `rsjActionIntegrand_weierstrass_eq`. Theorem `errata_weierstrass_constant_counterexample` checks $(A, B) = (2.5, 0.7)$.

### 5. Dehn-Twist Third-Kind Elliptic Modulus `1 / k'` (`main.tex:943–944` vs. `796, 935`)

- **Source statement**: `main.tex:943–944` writes the imaginary term of the Dehn twist ($k > 1$, $\kappa = 1/k \in (0, 1)$) for $\Pi(n, k)$ with modulus $1/k'$, where $k' = \sqrt{1 - k^2}$ (`main.tex:796`) or $(k')^2 = -k^2/(1 - k^2)$ (`main.tex:935`).
- **Note**: Under the standard definition $k' = \sqrt{1 - k^2}$, $1 - k^2 < 0$ for $k > 1$; if instead $k' = \sqrt{1 - \kappa^2}$ were substituted into $1/k'$, one would get $1/\sqrt{1 - \kappa^2} > 1$ outside the real Legendre domain $[0, 1)$. Consistency holds only under the T-duality sign convention $(k')^2 = -k^2/(1 - k^2) = 1/(1 - \kappa^2) > 1$, so $1/k' = \sqrt{1 - \kappa^2} \in (0, 1)$, matching the $K$ and $E$ formulas (`main.tex:940, 942`).
- **Amended statement & witness**: `rsjDehnTwist_ellipticPi` uses modulus $\sqrt{1 - \kappa^2} \in (0, 1)$; theorem `errata_dehnTwist_kprime_modulus_witness` verifies the numeric bounds at $k = 8/5$.

### 6. Typo `\sin^2\phi^2` in `main.tex:974`

- **Source statement**: `main.tex:974` prints `(1 + u_0^2 \sin^2 \phi^2)^2` in the denominator after substituting $u = u_0 \sin \phi$.
- **Note**: Applying $u = u_0 \sin \phi$ to $(1 + u^2)^2$ produces $(1 + u_0^2 \sin^2\phi)^2$, not $\sin^2(\phi^2)$.
- **Formalized statement**: `EllipticCycleIntegrals.lean` uses $(1 + u_0^2 \sin^2\phi)^2$ throughout the proof of `rsjHalfAlphaIntegral_eq_ellipticParam`.

### 7. Overloaded Barrier Exponent `γ`, Finite-`γ` DDP Identity, Phase Labels, and `SFP` `θ₂` (`main.tex:670–671` vs. `1037–1050`)

- **Source statement & discrepancies**:
  1. *Factor-of-2 overloading of $\gamma$*: On `main.tex:671`, $\gamma = (2\operatorname{Re}\mathcal{I}_\beta - \operatorname{Im}\mathcal{I}_\alpha)/(2\omega)$, whereas Appendix E (`main.tex:1037`) sets $\gamma = I_\beta / (2\omega)$ (a factor of $2$ smaller when $\operatorname{Im}\mathcal{I}_\alpha = 0$ in `2FP`). Using Appendix E's $\gamma_1 = I_\beta / (2\omega)$, $2 s^2 = 2 e^{2\gamma_1} - 1 + \frac{1}{8}e^{-2\gamma_1} = 2 e^{\gamma_2} - 1 + \frac{1}{8}e^{-\gamma_2}$ strictly differs from $2 e^{\gamma_2}$ at finite $\gamma$ (`errata_ddp_gamma_and_sfp_theta2_witness`).
  2. *WKB edge formula*: Replacing $2s^2$ by $2 e^{\gamma_2}$ in `main.tex:670` holds only asymptotically as $\gamma_1 \to +\infty$, whereas `main.tex:1048` gives the exact DDP transfer-matrix half-trace $D_A = \cos(\theta_1 - \theta_2) + 2 s^2 \cos\theta_1 \cos\theta_2$.
  3. *Notation shift*: `main.tex:1039` writes $\mathcal{M}_A = H_\gamma R(\theta_0) H_\gamma R(-\theta_\pi)$ using $\theta_0, \theta_\pi$ whereas `main.tex:1037, 1048` write $\theta_1, \theta_2$.
  4. *`SFP` `θ₂` formula*: `main.tex:671` already defines $\theta_2 = \theta_1 - (\operatorname{Im}\mathcal{I}_\beta + \pi B)/\omega$, which vanishes identically in the $A > 0, B > 0$ `SFP` regime by the modified phase relation $2\pi B = \operatorname{Re}\mathcal{I}_\alpha - 2\operatorname{Im}\mathcal{I}_\beta$ (`rsjSFP_ddp_theta2_eq_zero`), whereas `main.tex:1050` remarks *"we have to add $-\operatorname{Im}\mathcal{I}_\beta$ contribution to $\theta_2$"* on top of $\theta_2 = (I_\alpha - 2\pi B)/(2\omega)$. Subtracting $\operatorname{Im} I_\beta/\omega$ a second time from `main.tex:671`'s $\theta_2$ would instead give $-\operatorname{Im} I_\beta/\omega > 0$ (`errata_ddp_gamma_and_sfp_theta2_witness`).

## Source & Attribution

- **Title**: *Duck hunting with quantum mechanics*
- **Author(s)**: Artem Alexandrov
- **Copyright**: Copyright © 2026 Artem Alexandrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00579 (`arXiv:2608.00579v3`); arXiv nlin.PS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact analytical coverage**: Every formalizable analytical definition, construction, symmetry, contour evaluation, elliptic identity, Airy/Stokes/after-fold reduction, Poincaré/Floquet correspondence, variational/canard balance law, phase-locking persistence statement, harmonic quantization, DDP transfer-matrix quantization, regime-boundary degeneration, and recursive WKB formula in `main.tex` (Sections 1–5 and Appendices A–E) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Gauge-transformation domain & Airy-connection DDP model**:
  - `rsjGauge_schrodinger_of_linearODE` and `rsjGauge_linearODE_of_schrodinger` in [`SchrodingerFloquet.lean`](Papers/arxiv_2608_00579/SchrodingerFloquet.lean) hold on every open set where $f_+(\tau) \neq 0$, covering both the $0$-centered well ($f_+ > 0$) and the $\pi$-centered well ($f_+ < 0$, using the real gauge factor $\sqrt{|f_+|}$ in place of $\sqrt{f_+}$, which differs only by a constant factor $i$ inside the homogeneous linear equation `eq:RSJ-Schrod-app`).
  - [`DdpQuantization.lean`](Papers/arxiv_2608_00579/DdpQuantization.lean) formalizes the Appendix E Airy-connection DDP transfer-matrix model $\mathcal{M}_{\mathrm{A}}$ and discriminant $D_{\mathrm{A}} = \cos(\theta_1 - \theta_2) + 2 s(\gamma)^2 \cos\theta_1 \cos\theta_2$ (`eq:RSJ-2FP-discriminant`) together with its thick-barrier limits, rather than deriving the full ODE asymptotic error estimate $D - D_{\mathrm{A}} = O(\omega e^{2\gamma})$ (`main.tex:1050`) relating the exact Floquet discriminant $D = \operatorname{tr}\mathcal{M}/2$ to $D_{\mathrm{A}}$.
- **Scope exclusions**:
  - Divergent formal WKB series resummation (`\epsilon`-series Borel–Écalle resurgence beyond exact finite-order WKB recursions and exact Schrödinger/DDP transfer-matrix quantization) and numerical ODE/elliptic-integral simulations (and the 12 numerical figures `fig:vdp-canards`, `fig:riccati_flow`, `fig:airy-traj`, `fig:quantized-trajs`, `fig:regimes-chart`, `fig:bandgap-leading-order`, `fig:V0-plots`, `fig:canards`, `fig:balanced-canards`, `fig:two-types-canards`, `fig:bandgap-compar`, `fig:airy-stokes`) are outside the formalized theorem set; where the paper writes informal asymptotics (`~`, `\sim`, `O(\cdot)`), the formalization proves the exact local differential/integral/algebraic identities, quantitative Taylor remainders, and Airy/Hankel/DDP limit statements.
  - Background survey remarks on the Van der Pol oscillator (Section 1.1) and Section 6 speculative directions (Melnikov/Treschev splitting, additive white noise) contain no RSJ theorems.

## Module & Section Map

| Lean Module | Source Sections / Labels | Main Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_00579/Defs.lean) | §2 (`eq:RSJ-model`, `eq:RSJ-Ricc`, `eq:critical-curve`, `tab:FP-regimes`, §2.4, §3 `eq:RSJ-Schrod-V`, `eq:RSJ-Schrod-U`, `eq:QM-elliptic-curve`, `eq:RSJ-regular`) | RSJ forcing `q`, coefficients `f_±`, potentials `V_0, U, V`, `rsjLinearMatrix`, half-angle Riccati reduction and mirror/reciprocal symmetries, `2FP`/`SFP`/`NFP-c`/`NFP-t` partition, real & corrected complex fold roots |
| [`SchrodingerFloquet.lean`](Papers/arxiv_2608_00579/SchrodingerFloquet.lean) | §1.2, §2, §3 (`tab:QM-classical`), §4.5, §5, App. A, App. E | Linear ODE ↔ Riccati ↔ Schrödinger gauge equivalence (`x = √|f₊| ψ` on `f₊ ≠ 0`), `(τ - τ₀)² U(τ) → 3/4` pole, `SL(2, ℝ)` monodromy, Hill discriminant dichotomy (`|Δ| < 2`, `|Δ| = 2`, `2 < |Δ|`, `Δ = 0`), lifted torus flow & `CircleDeg1Lift` Poincaré map, quantized rotation numbers |
| [`FloquetVariationalPersistence.lean`](Papers/arxiv_2608_00579/FloquetVariationalPersistence.lean) | §4.2–§4.3 (`eq:precision`), §4.5 (`eq:balance`, `eq:unstable-bank`), App. A (`main.tex:761`) | Torus variational norm `‖Y‖²` and multiplier `exp(±(1/ω) ∫ μ₀)` along `rsjTorusFlow`, periodic-orbit SFP (`2 S_inst`) & 2FP (`4 S_inst`) balance laws, seed calibration, continuity of `rsjHillDiscriminant`, openness of `2 < |Δ|` & local constancy of `unitTranslationNumber` |
| [`MaslovAiry.lean`](Papers/arxiv_2608_00579/MaslovAiry.lean) | §2.2 (`eq:fold-scaling`–`eq:after-fold`), App. C (`eq:app-normal-form`–`eq:app-osc`, `main.tex:892–894`) | Rescaled fold normal form `η' = η² + a ξ`, mirror fold symmetry, Airy recessive solution, Stokes matrix connection, oscillatory match to `2 √π Ai(-r)`, joint-parameter overlap after-fold match `eq:after-fold` (+ witness), second-type fold swap `Φ ↦ 1/Φ` |
| [`ResidueAndNodeCounting.lean`](Papers/arxiv_2608_00579/ResidueAndNodeCounting.lean) | §2.3 (`eq:leading-order-int`, lines 255–300) | Phase-slip duration integrals `ω π / √(-f₋ f₊)`, well actions & nodes `N_>, N_<`, complex-strip contour proof of `ω(N_> - N_<) = π B` (both `A > 0` and physical-well `A < 0`), double-resonance quantization `B = (n - m) ω` |
| [`EllipticWeierstrass.lean`](Papers/arxiv_2608_00579/EllipticWeierstrass.lean) | §2.1 (`eq:crit-ell-curve`), App. B (`app:ell-curve`, `main.tex:787–813`) | Half-angle `u = tan(τ/2)` reduction, branch points `±u₀, ±u_∞`, Legendre form, holomorphic 1-form, torus periods `Ω_α, Ω_β` and modulus `T`, repaired action 1-form constant `rsjActionFormConst A B = 2 √((A - B)² - 1)`, Cauchy residues `Res_{u = ±i} Ω = ±B`, biholomorphism `(u, Φ) ↔ (u, p₀)` |
| [`EllipticModuliAndDualities.lean`](Papers/arxiv_2608_00579/EllipticModuliAndDualities.lean) | App. D (`eq:k-alpha`, `eq:k-beta`, lines 918–955), App. E | Elliptic moduli `k_α², k_β², (k')²`, third-kind characteristics `n_α, n_β`, S-duality `k_α² + k_β² = 1`, T-duality & Dehn-twist identities on Legendre `K, E, Π`, action cycle integral definitions |
| [`EllipticCycleIntegrals.lean`](Papers/arxiv_2608_00579/EllipticCycleIntegrals.lean) | App. D (lines 958–1016) | Exact Legendre complete elliptic integral formulas for `rsjHalfAlphaIntegral` (2FP and T-dual SFP) and `rsjBetaIntegral` (2FP) |
| [`EllipticSfpIntegrals.lean`](Papers/arxiv_2608_00579/EllipticSfpIntegrals.lean) | App. D (lines 937–955), App. E | Real-axis SFP `β`-cycle evaluation matching the real part of the Dehn-twisted continuation |
| [`EllipticSfpSymmetries.lean`](Papers/arxiv_2608_00579/EllipticSfpSymmetries.lean) | §2.4 (`main.tex:341, 357`), App. D (`main.tex:937–955, 1007–1016`), App. E | Exact Legendre closed form for `rsjSfpBetaImagPart`, third-kind complement law, `SFP` Dehn-twist specialization, `B < 0` SFP cycle reductions & modified phase law, `A < 0` `2FP`/`SFP` reductions |
| [`SfpContourHelpers.lean`](Papers/arxiv_2608_00579/SfpContourHelpers.lean), [`SfpModifiedPhase.lean`](Papers/arxiv_2608_00579/SfpModifiedPhase.lean) | App. E (line 1050) | Rectangular complex-contour proof of the exact SFP modified phase identity `2 π B = Re I_α - 2 Im I_β` |
| [`EllipticNfpDiamond.lean`](Papers/arxiv_2608_00579/EllipticNfpDiamond.lean), [`EllipticNfpDiamondComplex.lean`](Papers/arxiv_2608_00579/EllipticNfpDiamondComplex.lean) | §2.4 (`main.tex:372–376`), App. D (`main.tex:1017`) | `NFP-c` moduli bounds, real `β`-integral, imaginary `α`/`β`-branch Legendre evaluations, third-kind addition law, residue conservation `I_β_im - I_α_im = π B`, and negative-`A` symmetries |
| [`EllipticNfpTails.lean`](Papers/arxiv_2608_00579/EllipticNfpTails.lean), [`EllipticNfpTailsImag.lean`](Papers/arxiv_2608_00579/EllipticNfpTailsImag.lean), [`EllipticNfpTailsDualities.lean`](Papers/arxiv_2608_00579/EllipticNfpTailsDualities.lean) | §2.4 (`main.tex:368–376`), App. D (`main.tex:938–954, 1017`) | `NFP-t` moduli bounds, real/imaginary `α`/`β` cycle evaluations, third-kind addition law, modified phase conservation `I_{t,α}^real + I_{t,β}^seg = π B`, SFP-to-`NFP-t` Dehn-twist continuation, negative-`B`/`A` symmetries |
| [`HarmonicCanardWKB.lean`](Papers/arxiv_2608_00579/HarmonicCanardWKB.lean) | §4.4 (`eq:callot`), §5 (`tab:ducks-hybrid`, lines 693–715), App. E (`eq:RSJ-2FP-discriminant`) | Quadratic Taylor bound for `V₀`, Callot harmonic quantization & `α`-cycle limit, `ddpMonodromy` half-trace `D_A`, WKB recursions, `μ₂` Schwarzian identity, parity & odd-order exact derivatives |
| [`DdpQuantization.lean`](Papers/arxiv_2608_00579/DdpQuantization.lean) | §5.1 (`main.tex:655–688`), App. D (`main.tex:949–954`), App. E (`main.tex:1037–1050`) | RSJ `2FP`/`SFP` instantiations of `ddpMonodromy` with genuine barrier actions, RSJ band/gap-center & band-edge quantization (`|D_A| = 1`), `(1/2) e^{-2γ}` bandwidth scaling, non-vacuous band-restricted `ω → 0⁺` thick-barrier limits on RSJ actions, exact vs. asymptotic trace bound, `2FP → SFP` & `SFP → NFP-t` boundary limits, joint non-vacuity |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2608_00579/ErrataAndWitnesses.lean) | §2.4, §3 (`main.tex:445`), §4.1, §4.3, §5.1, App. B, D, E | Negative-`A` Floquet conjugacy & fold reflection, SFP `θ₂ = 0`, `S_inst = I_β / 2`, seed-calibration cancellation, compiling counterexamples for `## Formalization Notes` items, joint non-vacuity across all four RSJ regimes, both gauge-domain wells (`f₊ > 0` and `f₊ < 0`), & constant-driving realizations |

## Verification

All modules compile under `warningAsError = true` with zero `sorry` placeholders and pass scoped `lake build`, `lake exe runLinter --no-build` (including `auditAxioms`), and `lake env .lake/build/bin/module-system` verification strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
