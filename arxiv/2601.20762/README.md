# A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of G. Basti, D. Ferretti, and A. Teta, *A Zero-Range Model for the Efimov Effect in
the Born-Oppenheimer Approximation* (`arXiv:2601.20762v1`).

## Formalization Notes

1. **Domain and Regularizer Bound in Theorem 1.1(i) (`Proceeding_28-1-2026.tex`, lines 467–468 and 545–549, `arXiv:2601.20762v1`)**:
   - **Note**: In Section 1 (lines 467–468), the paper assumes only that $\theta$ is smooth with $\theta(0) = 1$ and $\theta(r) = 0$ for $r \ge r_0 > 0$, without requiring $\theta(r) < 1$ on $(0, r_0)$. Theorem 1.1(i) (lines 545–549) then states that for every $\vec{y} \in \mathbb{R}^3$, $h(\vec{y})$ admits the negative eigenvalue $\mathcal{E}(|\vec{y}|) = -\big(W(e^{\theta(|\vec{y}|)}) - \theta(|\vec{y}|)\big)^2 / (\nu |\vec{y}|^2)$. Three regimes occur:
     1. At $\vec{y} = \vec{0}$, $\mathcal{E}(0) = -\theta'(0)^2 / (4\nu)$ (`boEffectivePotential_zero`), where the two centers $\pm\vec{y}/2$ coalesce to a single interaction point rather than defining a two-center domain (`IsFastDomainDecomp`).
     2. When $\vec{y} \neq \vec{0}$ and $\theta(\|\vec{y}\|) = 1$, `boEffectivePotential_of_ne_zero` and `lambertW_exp_eq_self_iff` give $\mathcal{E}(\|\vec{y}\|) = 0$, which is not strictly negative and cannot yield a negative eigenvalue (`fast_eigenvalue_counterexample_eq_one`).
     3. When $\vec{y} \neq \vec{0}$ and $\theta(\|\vec{y}\|) > 1$, $\mathcal{E}(\|\vec{y}\|) < 0$, yet $W(e^{\theta(\|\vec{y}\|)}) < \theta(\|\vec{y}\|)$ reverses the sign in the secular equation so $h(\vec{y})$ admits no negative eigenvalue (`fast_eigenvalue_counterexample_gt_one`).
   - **Resolution**: Theorem 1.1(i) holds sharply for all $\vec{y} \neq \vec{0}$ satisfying $\theta(\|\vec{y}\|) < 1$ (`theorem_fast_eigenvalue`, `exists_fastNegativeEigenpair_theta_lt_one`, and unconditionally for $\|\vec{y}\| \ge r_0$ in `theorem_fast_eigenvalue_of_ge`). All Section 3 results and Theorem 1.1(ii) (`prop_eigenvaluesEigenfunctions`, `theorem_efimov_born_oppenheimer`) hold unconditionally for every smooth compactly supported `ThreeBodyCutoff`.

2. **Quadrant Phase Definition in the Trigonometric Quantization Equation (Section 3, Eqs. (3.13) and (3.14), Proposition 3.1, and Proposition 3.2, `Proceeding_28-1-2026.tex`, lines 850–884 and 893, `arXiv:2601.20762v1`)**:
   - **Note**: In Eq. (3.13) (line 850), the unperturbed eigenvalues $\lambda_n^0 = \frac{2}{r_0} e^{(\vartheta_\beta - \alpha)/\beta} e^{-n\pi/\beta}$ are parameterized using $\alpha := \arctan(b/a)$ (with $\alpha = \pi/2$ when $a = 0$, line 852), where $a = \frac{w_0(r_0)}{2} - r_0 w_0'(r_0)$ and $b = \beta w_0(r_0)$, and Proposition 3.2 (line 893) repeats $\arctan(b/a)$ in the closed form for $E_{\mathrm{BO};\,n}$. In the proof of Proposition 3.1 (line 881), the identities $\cos\alpha = \frac{a}{\sqrt{a^2 + b^2}}$ and $\sin\alpha = \frac{b}{\sqrt{a^2 + b^2}}$ are invoked to obtain Eq. (3.14),
     $$\sin\eta_n = \frac{(-1)^n}{\sqrt{a^2 + b^2}} F_{r_0}\!\big(\lambda_n^0 e^{\eta_n/\beta}\big).$$
     However, since $\arctan(b/a) \in (-\pi/2, \pi/2)$ always satisfies $\cos(\arctan(b/a)) > 0$, whenever $a < 0$ one has $\cos(\arctan(b/a)) = \frac{-a}{\sqrt{a^2 + b^2}}$ and $\sin(\arctan(b/a)) = \frac{-b}{\sqrt{a^2 + b^2}}$, reversing the sign on the right-hand side of Eq. (3.14) to $(-1)^{n+1}$.
   - **Counterexamples**: Consider the square-well potential $v(r) \equiv -\lambda_0^2$ from Section 3 (line 782) with $\lambda_0 = 1/2$, $r_0 = 1$, and $\beta = 1$. Here $w_0(1) = 2\sin(1/2) > 0$ and $w_0'(1) = \cos(1/2) > 0$, so $b = 2\sin(1/2) > 0$ while $a = \sin(1/2) - \cos(1/2) < 0$. In `Papers/arxiv_2601_20762/EfimovQuantization.lean`, `arctan_ratio_sign_flip_counterexample` proves that $a < 0$, $b > 0$, and $\cos(\arctan(b/a)) = -a / \sqrt{a^2 + b^2} \neq a / \sqrt{a^2 + b^2}$, and `arctan_phaseEq_sign_flip_counterexample` proves that substituting $\alpha_{\mathrm{naive}} = \arctan(b/a)$ flips the sign of $-a\sin(\cdots) + b\cos(\cdots)$ to $-(-1)^n \sqrt{a^2 + b^2} \sin\eta$.
   - **Resolution**: Defining $\alpha = \operatorname{atan2}(b, a) = \arg(a + ib) \in (-\pi, \pi]$ (`boundaryPhaseAngle`) preserves $\cos\alpha = \frac{a}{\sqrt{a^2 + b^2}}$ and $\sin\alpha = \frac{b}{\sqrt{a^2 + b^2}}$ across all $(a, b) \neq (0, 0)$ (agreeing with $\arctan(b/a)$ for $a > 0$, $\pi/2$ for $a = 0$, and $\arctan(b/a) + \pi$ for $a < 0$), so Eq. (3.14), Proposition 3.1 (`prop_nonhomogeneousSolutions`), and Proposition 3.2 (`prop_eigenvaluesEigenfunctions`) hold as stated.

3. **Inner Initial Slope Normalization (Section 3, Eqs. (3.3) and (3.6), `Proceeding_28-1-2026.tex`, lines 778 and 798–803, `arXiv:2601.20762v1`)**:
   - **Note**: Line 778 specifies the initial condition $w_\lambda'(0) = c \neq 0$ alongside the amplitude $A$ in $u_\lambda = A w_\lambda$ (Eq. (3.6), line 800). Since the homogeneous inner ODE is linear, any nonzero $c$ is absorbed into $A$ ($A w_\lambda = (c A)(c^{-1} w_\lambda)$), so we fix $w_\lambda'(0) = 1$ (`innerSolutionDeriv_zero`) without loss of generality.

4. **Reduced-Mass Parameter Ordering in $\dot{H}_0$ (Section 1, Eq. (1.6) $\dot{H}_0$, `Proceeding_28-1-2026.tex`, lines 446–448 vs. Eqs. (1.4)–(1.5), lines 431–439, `arXiv:2601.20762v1`)**:
   - **Note**: Line 447 (lines 446–448) writes $\dot{H}_0 = -\frac{1}{\mu}\Delta_{\vec{x}} - \frac{1}{\nu}\Delta_{\vec{y}}$, transposing $\mu$ and $\nu$ relative to Eq. (1.4) (line 432, $\widetilde{H} = -\frac{1}{\mu}\Delta_{\vec{y}} - \frac{1}{\nu}\Delta_{\vec{x}} + \cdots$), $h(\vec{y})$ in Section 2 ($-\frac{1}{\nu}\Delta_{\vec{x}}$), $h_{\mathcal{E}}$ in Section 3 ($-\frac{1}{\mu}\Delta_{\vec{y}}$), and $\beta = \sqrt{\frac{\mu}{\nu}W(1)^2 - \frac{1}{4}}$ in Eq. (1.17). Our formalization follows the consistent assignment $\mu = M$ (`MassParams.reducedMassY`) and $\nu = \frac{4Mm}{2M+m}$ (`MassParams.reducedMassX`) used throughout Eqs. (1.4), (1.12), (1.13), and (1.17).

## Source & Attribution

- **Title**: *A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation*
- **Author(s)**: G. Basti, D. Ferretti, A. Teta
- **Copyright**: Copyright © 2026 G. Basti, D. Ferretti, A. Teta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20762 (`arXiv:2601.20762v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate lemmas, propositions, and main theorems of
`arXiv:2601.20762v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-Body Setup & Bosonic Hilbert Space (Section 1)**:
   - Center-of-mass and relative Jacobi coordinates $(\vec{r}_{\mathrm{cm}}, \vec{x}, \vec{y}) \in
     (\mathbb{R}^3)^3$, reduced mass parameters $\mu = M$ and $\nu = \frac{4Mm}{2M+m}$,
     coincidence hyperplanes $\pi_\pm$, and the bosonic exchange-symmetric subspace
     $L^2_s(\mathbb{R}^6) \subset L^2(\mathbb{R}^3 \times \mathbb{R}^3; \mathbb{C})$.
2. **Fast One-Body Dynamics & Lambert $W$ Eigenvalue Formula (Section 2 & Theorem 1.1(i))**:
   - Yukawa Green's function $G^\lambda(\vec{x}) = \frac{e^{-\sqrt{\lambda\nu}\|\vec{x}\|}}
     {\|\vec{x}\|} \in L^2(\mathbb{R}^3)$, short-distance asymptotics $G^\lambda(\vec{x}) =
     \frac{1}{\|\vec{x}\|} - \sqrt{\lambda\nu} + o(1)$, and off-origin screened Helmholtz equation.
   - Verification of the non-local point-interaction boundary conditions `(c-1)` (`isFastDomainDecomp_free_of_tendsto_zero`) and `(c-2)` (`isFastDomainDecomp_satisfiesFastBoundaryCond`), trivial kernel of $h_0 + \lambda$ on $H^2(\mathbb{R}^3)$, and exact reduction of the negative-eigenvalue problem for $h(\vec{y})$ ($\vec{y} \neq \vec{0}$) to $s e^s = e^{\theta(\|\vec{y}\|)}$ with $s = \sqrt{\nu\lambda}\|\vec{y}\| + \theta(\|\vec{y}\|)$, yielding for $\theta(\|\vec{y}\|) < 1$ the unique negative eigenvalue
     $$\mathcal{E}(|\vec{y}|) = -\frac{\big(W(e^{\theta(|\vec{y}|)}) - \theta(|\vec{y}|)\big)^2}{\nu |\vec{y}|^2} < 0$$
     and explicit eigenfunction (`theorem_fast_eigenvalue`, `theorem_fast_eigenvalue_of_ge`), alongside $\theta \ge 1$ counterexamples (`fast_eigenvalue_counterexample_eq_one`, `fast_eigenvalue_counterexample_gt_one`).
   - $C^2(\mathbb{R})$ regularity, lower boundedness, and attained minimum of $\mathcal{E}$ on $[0, \infty)$, exact inverse-square tail $\mathcal{E}(r) = -W(1)^2 / (\nu r^2)$ for $r \ge r_0$, and numerical enclosure $0.5671 < W(1) < 0.5672$.
3. **Slow Born-Oppenheimer Dynamics & Efimov Geometric Law (Section 3, Propositions 3.1–3.2 & Theorem 1.1(ii))**:
   - Self-contained Schläfli-integral construction of Macdonald's function $K_{i\beta}$ (`besselKImag`) built on `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`, exact $O(z^2)$ small-argument remainder asymptotics for $K_{i\beta}(z)$ and $z K_{i\beta}'(z)$ as $z \to 0^+$, the two-term $O(z^{-2})$ large-argument asymptotic expansion Eq. (3.5a) as $z \to +\infty$, and $H^2(r_0, \infty)$ Sobolev membership.
   - Radial $s$-wave substitution $u(r) = r\zeta(r)$ reducing $-\frac{1}{\mu}\Delta + \mathcal{E}(|\cdot|)$ to $u'' - (\mu\mathcal{E} + \lambda^2) u = 0$ in $H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$, regular inner solution $w_\lambda \in C^3([0, r_0])$ via two-parameter linear propagators, non-vanishing of $a^2 + b^2$ at $\lambda = 0$, $O(\lambda^2)$ perturbation bounds as $\lambda \to 0$, $C^2$ Hadamard smooth extension of $w_\lambda(r)/r$ at $r = 0$, and full 3D $H^2(\mathbb{R}^3)$ lifting (`IsSlowHamiltonianEigenpair`).
   - Existence and uniqueness of the phase shifts $\eta_n \in (-\pi/2, \pi/2)$ with $\eta_n \to 0$ (`prop_nonhomogeneousSolutions`), explicit negative eigenvalues $E_{\mathrm{BO};\,n} < 0$ accumulating at $0$ with matched radial modes $u_n \in H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$, $C^2([0,\infty))$ radial modes $\zeta_n$, and 3D $H^2(\mathbb{R}^3)$ eigenfunctions $\psi_n$ (`prop_eigenvaluesEigenfunctions`), and the universal Efimov geometric scaling law
     $$\lim_{n \to \infty} \frac{E_{\mathrm{BO};\,n}}{E_{\mathrm{BO};\,n+1}} = e^{2\pi/\beta}$$
     (`theorem_efimov_geometric_law`, `theorem_efimov_born_oppenheimer`), verified non-vacuously by `exists_efimov_bo_witness`.

As noted in Section 1 of the preprint, proving that the Born-Oppenheimer eigenvalues $E_{\mathrm{BO};\,n}$ approximate the true three-body eigenvalues of $H$ as $M/m \to \infty$ is left by the authors to future work and is not part of `arXiv:2601.20762v1`.

## Module Map

| Module | Source correspondence (`arXiv:2601.20762v1`) | Main declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2601_20762/Defs.lean`](Papers/arxiv_2601_20762/Defs.lean) | Section 1, Eqs. (1.1)–(1.17), (2.1)–(2.2), (3.1)–(3.2) | `MassParams`, `jacobiCM`, `jacobiY`, `jacobiX`, `bosonicL2`, `ThreeBodyCutoff`, `yukawaGreen3D`, `boEffectivePotential`, `efimovExponent`, `efimovGammaPhase`, `IsSlowHamiltonianEigenpair`, `IsSWaveEigenpair`, `IsRadialSWaveEigenpair` |
| [`Papers/arxiv_2601_20762/FastDynamics.lean`](Papers/arxiv_2601_20762/FastDynamics.lean) | Section 2, Theorem 1.1(i), Eqs. (1.16)–(1.17) | `yukawaGreen3D_short_distance`, `yukawaGreen3D_memLp`, `isFastDomainDecomp_satisfiesFastBoundaryCond`, `isFastDomainDecomp_free_of_tendsto_zero`, `freeFastShiftedL2_eq_zero_iff`, `theorem_fast_eigenvalue`, `theorem_fast_eigenvalue_of_ge`, `fast_eigenvalue_counterexample_eq_one`, `fast_eigenvalue_counterexample_gt_one`, `contDiff_boEffectivePotential`, `boEffectivePotential_attains_min`, `lambertW_one_bounds` |
| [`Papers/arxiv_2601_20762/ImaginaryBessel.lean`](Papers/arxiv_2601_20762/ImaginaryBessel.lean) | Section 3, Macdonald function $K_{i\beta}$ | `besselKImag`, `abs_besselKImag_le_besselK_zero`, `hasDerivAt_besselKImag`, `contDiffOn_besselKImag_Ioi`, `sq_mul_deriv_deriv_sqrt_mul_besselKImag`, `exists_besselKImag_pos_of_large` |
| [`Papers/arxiv_2601_20762/RadialH2Bridge.lean`](Papers/arxiv_2601_20762/RadialH2Bridge.lean) | Section 3, Eq. (1.13) ($s$-wave $H^2(\mathbb{R}^3)$ lifting) | `contDiff_comp_norm_of_derivWithin_zero`, `laplacian_comp_norm_zero_of_derivWithin_zero`, `laplacian_comp_norm_ne_zero`, `exists_h2_of_contDiff_memLp`, `exists_slowHamiltonianEigenpair_of_radialMode` |
| [`Papers/arxiv_2601_20762/MacdonaldSmallArg.lean`](Papers/arxiv_2601_20762/MacdonaldSmallArg.lean) | Section 3, Eqs. (3.4), (3.5a)–(3.5b), (3.9) | `norm_Gamma_one_add_mul_I`, `exterior_besselKImag_ode`, `exterior_besselKImag_decay`, `tendsto_besselKImag_add_asymp`, `tendsto_mul_deriv_besselKImag_add_asymp` |
| [`Papers/arxiv_2601_20762/MacdonaldAsymptotics.lean`](Papers/arxiv_2601_20762/MacdonaldAsymptotics.lean) | Section 3, Eqs. (3.5a)–(3.5b), (3.9) | `abs_mulDerivBesselKImagSmallArgRem_le_sq`, `abs_besselKImagSmallArgRem_le_sq`, `besselKImagSmallArgRem_isBigO_sq`, `mulDerivBesselKImagSmallArgRem_isBigO_sq`, `exists_besselKImag_asymptotic_large`, `besselKImag_asymptotic_large_isBigO` |
| [`Papers/arxiv_2601_20762/SlowInnerODE.lean`](Papers/arxiv_2601_20762/SlowInnerODE.lean) | Section 3, Eqs. (3.1)–(3.11) | `radial_sWave_ode_iff`, `innerSolution`, `contDiffOn_three_innerSolution`, `innerBoundaryA_sq_add_innerBoundaryB_sq_pos`, `exists_innerSolution_sub_zero_bound`, `square_well_innerSolution_lt`, `matchingLinearSystem_of_vanishingDeterminant`, `vanishingDeterminantLHS_eq_zero_iff`, `tendsto_quantizationRemainder_nhdsGT_zero` |
| [`Papers/arxiv_2601_20762/RadialModeRegularity.lean`](Papers/arxiv_2601_20762/RadialModeRegularity.lean) | Section 3, Eqs. (3.1)–(3.2) | `innerSWaveMode`, `contDiffOn_two_innerSWaveMode`, `derivWithin_innerSWaveMode_zero`, `contDiffOn_two_of_piecewise_hasDerivAt`, `sInf_le_of_radial_ode`, `wkp_ne_zero_of_continuous_ne_zero` |
| [`Papers/arxiv_2601_20762/EfimovQuantization.lean`](Papers/arxiv_2601_20762/EfimovQuantization.lean) | Section 3, Eqs. (3.12)–(3.16), Proposition 3.1 | `boundaryPhaseAngle`, `arctan_ratio_sign_flip_counterexample`, `arctan_phaseEq_sign_flip_counterexample`, `homogeneousQuantizationSol`, `nonhomogeneousPhaseEq`, `prop_nonhomogeneousSolutions` |
| [`Papers/arxiv_2601_20762/EfimovAsymptotics.lean`](Papers/arxiv_2601_20762/EfimovAsymptotics.lean) | Section 3, Proposition 3.2, Theorem 1.1 | `radialEigenfunction`, `contDiffOn_two_radialEigenfunction`, `exists_radialEigenfunction_wkp`, `radialSWaveFunction`, `exists_slowHamiltonianEigenpair_of_vanishingDeterminant`, `prop_eigenvaluesEigenfunctions`, `theorem_efimov_geometric_law`, `theorem_efimov_born_oppenheimer`, `exists_efimov_bo_witness` |
| [`Papers/arxiv_2601_20762.lean`](Papers/arxiv_2601_20762/) | Root module | Re-exports all formalized modules above |
