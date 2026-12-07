# The Heavy Chain PDE: Rapid Stabilization by Backstepping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Heavy Chain PDE: Rapid Stabilization by Backstepping*
- **Author(s)**: Miroslav Krstic
- **Copyright**: Copyright © 2026 Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14947 (`arXiv:2609.14947v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the analytical and operator-theoretic theory of `arXiv:2609.14947v1` (`chain05.tex`, Sections 1–4 and Appendix A), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or unproven conjecture hypotheses:

- **Included**:
  - Energy space $V = \mathrm{ChainV}\,c_0$, phase space $\mathcal{H} = V \times L^2(0, 1)$, Poincaré inequality (`eq:poincare`), supremum norm $\mathcal{X}$ and regular class $\mathcal{X}_0$ (`def:class`), disk focusing non-estimate (`rem:focusing`), Riemann coordinates (`lem:riemann`, `eq:isometry`, `eq:tipbehavior`), impulse displacement companion (`eq:uwsystem`), radial 2D disk equivalence (`rem:hardy`), and coupling-product invariance (`rem:invariant`).
  - Backstepping kernel polynomial recursion (`eq:Rn`–`eq:Rndiag`), $\sigma$-weighted energy cancellation (`eq:sigcancel`), rapid series decay (`eq:coeffrec`), divided-difference bounds (`eq:divdiff`), diagonal cancellation (`lem:cancel`), kernel well-posedness (`prop:existence`) with repaired uniqueness, Hilbert–Schmidt Volterra operator $\mathcal{T}_\lambda$ and $\mathcal{T}_\lambda^{-1} = \mathcal{T}_{-\lambda}$ (`lem:HS`), single-kernel symmetry (`sec:onekernel`), repaired distributed feedback gains (`gainVelTrue`, `gainStrainTrue`), and Abel–Poisson transmutation (`prop:explicit`, `eq:PO`–`eq:shift`).
  - Shifted-state Fredholm index-0 invertibility (`lem:shift`), trolley-trace equivalence (`lem:trace`), augmented topological equivalence `augmentedBackstepEquiv` (`eq:normequiv`), skew-adjoint target generator and unitary group (`lem:skew`), pointwise and smooth Volterra intertwining (`eq:identA`, `eq:tgt`), Figure 1 block passivity (`fig:blocks`) and exact target Lyapunov decay (`eq:tgtdecay`), closed-loop $C_0$-semigroup well-posedness, exponential decay (`eq:ratedecay`), static-equilibrium uniqueness, impedance asymptotics (`rem:impedance`), vanishing free-end strain gain (`fig:gains`: `gainStrainTrue_zero`), and unified Theorem 1 (`thm:rapid`).
- **Out of scope**: Section 1 experimental bicycle-chain photographs (`fig:chain`) and Section 5 (`sec:sim`) numerical PDE trajectories, 12-term plotted kernel snapshots, and numerical force plots (`fig:snapshots`, `fig:force`); the free-end vanishing of the distributed strain gain (`fig:gains`) is formalized in `gainStrainTrue_zero`.
- **Source discrepancies**: Two statement discrepancies in `arXiv:2609.14947v1` (`eq:gain1`–`eq:gain2` and `eq:Egron`) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella module | [`Papers/arxiv_2609_14947.lean`](Papers/arxiv_2609_14947/) | Public exports for all 18 leaves |
| §2 (`eq:state`, `eq:normc0`), App. A (`V`, `ℋ`) | [`ChainSpaces.lean`](Papers/arxiv_2609_14947/ChainSpaces.lean) | `μ01`, `μ02`, `L2Chain`, `L2Riemann`, `L2RiemannPair`, `ChainV`, `ChainStateSpace`, `chainVEquiv` |
| §2 (`eq:xhdef`, `eq:poincare`, `eq:wdef`, `eq:psiomegadef`) | [`Defs.lean`](Papers/arxiv_2609_14947/Defs.lean) | `poincareIntegralOp`, `impulseWeightedOp`, `chainVToL2`, `poincare_bound`, `xhCoord`, `xFromXh`, `targetDispFromRiemann`, `targetCompanionFromRiemann` |
| §2 (`eq:supnorm`, `def:class`, `rem:focusing`) | [`RiemannFocusing.lean`](Papers/arxiv_2609_14947/RiemannFocusing.lean) | `riemannSupNorm`, `IsSupNormBounded`, `no_supNorm_estimate`, `no_supNorm_estimate_of_uniform_supNorm` |
| §2 (`lem:riemann`, `eq:sys`, `eq:isometry`, `eq:uwsystem`, `rem:hardy`, `rem:invariant`) | [`Riemann.lean`](Papers/arxiv_2609_14947/Riemann.lean) | `ClassX0State`, `plant_to_physical`, `physical_to_zyscaled`, `zyscaled_to_xietax`, `xietax_to_sysxieta`, `sysxieta_to_sys`, `impulse_to_uwsystem`, `riemannL2Equiv`, `riemann_energy_isometry`, `riemannXiBar_tip_littleO`, `riemannEtaBar_tip_littleO`, `riemann_flux_tendsto_zero`, `hardy_radial_disk_laplacian`, `rescaledCoupling_product`, `not_bddAbove_rescaledCoupling` |
| §4.1 (`eq:Rn`–`eq:Rndiag`, `eq:Klead`, `eq:sigcancel`) | [`KernelPolynomials.lean`](Papers/arxiv_2609_14947/KernelPolynomials.lean) | `polyA`, `polyB`, `polyC`, `polyD`, `poly_system_unique`, `sigma_ibp_identity_zero_one` |
| §4.1 (`eq:coeffrec`, `eq:divdiff`, `eq:scaledk`) | [`KernelSeries.lean`](Papers/arxiv_2609_14947/KernelSeries.lean) | `kernelCoeffNorm_rapid_decay`, `scaledKXX`, `scaledKXY`, `scaledKYX`, `scaledKYY`, `scaledK_pde` |
| §4.1 (`prop:existence`, `lem:cancel`, `eq:Ksystem`, `eq:Kbound`, `eq:Egron`) | [`Kernels.lean`](Papers/arxiv_2609_14947/Kernels.lean) | `kernelXX`–`kernelYY`, `kernel_well_posedness`, `diagonal_rhs_cancel_xx`, `scaled_kernel_unique`, `physical_kernel_unique`, `errata_weighted_energy_ode_counterexample` |
| §3.2 (`eq:PO`–`eq:PPderiv`, `Ψ_s`, Stone–Weierstrass) | [`AbelOperators.lean`](Papers/arxiv_2609_14947/AbelOperators.lean) | `abelP0`, `abelP1`, `abelP0Inv`, `abelP1Inv`, `riemannFromVelStrain`, `riemannSpatialOp`, `radialEigenPsi` |
| §4.1 (`lem:HS`, `eq:transf`, `eq:HScalc`, `eq:inverse`) | [`KernelSymmetry.lean`](Papers/arxiv_2609_14947/KernelSymmetry.lean) | `backstepVolterraCLM`, `expMultCLM`, `backstepTransform`, `backstepTransformPointwise`, `backstepTransform_radialEigenPsiLp` |
| §3.2 (`prop:explicit`, `eq:expl`–`eq:shift`) | [`AbelTransmutation.lean`](Papers/arxiv_2609_14947/AbelTransmutation.lean) | `prop_explicit`, `backstepTransform_riemannFromVelStrainLp` |
| §4.1–4.2 (`lem:HS`, `sec:onekernel`, `eq:symmlam`–`eq:aseries`, `eq:gain1`–`eq:gain2`) | [`KernelGains.lean`](Papers/arxiv_2609_14947/KernelGains.lean) | `backstepTransformEquiv`, `scalarKernelA`, `gainVelTrue`, `gainStrainTrue`, `integral_trueGains_eq_rapidfb`, `errata_gain_formula_counterexample` |
| §3.3 (`lem:shift`, `eq:B0inv`, `eq:shiftker`, `eq:shiftequiv`) | [`ShiftInvertibility.lean`](Papers/arxiv_2609_14947/ShiftInvertibility.lean) | `shiftB0Equiv`, `shiftBLamOp`, `shiftBLamEquiv`, `norm_equiv_shiftBLamOp` |
| §3.3 (`eq:bridge`, `lem:trace`, `eq:trolley`, `eq:tracefwd`, `eq:normequiv`) | [`WeightedSpaces.lean`](Papers/arxiv_2609_14947/WeightedSpaces.lean) | `dispRiemannLift`, `trolleyPsi`, `trolleyOmega`, `augmentedBackstepEquiv`, `trolleyPsi_le`, `chainVTrace_le_targetNorm`, `norm_equiv_targetState` |
| App. A (`lem:skew`, `eq:genA`, `eq:formIBP`, `eq:phispring`) | [`TargetGenerator.lean`](Papers/arxiv_2609_14947/TargetGenerator.lean) | `chainStiffnessL`, `isSelfAdjoint_chainStiffnessL`, `targetWaveGen`, `targetWaveGen_adjoint_eq_neg`, `targetConservativeGroup` |
| §3.1 (`eq:tilt`, `eq:identA`, `eq:tgt`, `fig:blocks`, `eq:tgtdecay`, `eq:rapidfb`) | [`TargetIntertwining.lean`](Papers/arxiv_2609_14947/TargetIntertwining.lean) | `backstepTransformPointwise_intertwining`, `fig_blocks_passivity`, `tgt_lyapunov_decay`, `rapidFeedbackLaw`, `rapidFeedbackLaw_iff_targetBC` |
| §3.1 (`eq:wdef`, `eq:psiomega`, `eq:goal`, `eq:tgtbc`, `eq:tgtbcode`) | [`TargetRegularity.lean`](Papers/arxiv_2609_14947/TargetRegularity.lean) | `impulseWeightedVal_contDiffOn_two`, `contDiffOn_backstepTransformPointwise_one`, `psiomega_to_goal`, `psi_damped_to_phispring`, `tgtbc_time_deriv_iff_tgtbcode` |
| §1.2, §3.1 (`eq:goal`, `thm:rapid`, `eq:ratedecay`, `rem:impedance`) | [`ClosedLoopSemigroup.lean`](Papers/arxiv_2609_14947/ClosedLoopSemigroup.lean) | `targetDampedSemigroup`, `closedLoopSemigroup`, `closedLoopGen`, `isMildSolution_closedLoop_decay`, `static_equilibrium_unique`, `tendsto_tanh_two_mul_atTop` |
| §3.1, §5 (`thm:rapid`, `eq:rapidfb`, `eq:ratedecay`, `eq:normc0`, `fig:gains`) | [`RapidStabilization.lean`](Papers/arxiv_2609_14947/RapidStabilization.lean) | `closedLoopGen_smooth_iff`, `closedLoopGen_smooth_apply`, `closedLoopGen_smooth_integral_gains`, `isClassicalSolution_targetWaveGen_of_closedLoop`, `isMildSolution_closedLoop_tendsto_zero`, `gainStrainTrue_zero`, `rapid_stabilization` |

## Formalization Notes

This file documents mathematical statement discrepancies observed during the Lean 4 formalization of Miroslav Krstic, *"The Heavy Chain PDE: Rapid Stabilization by Backstepping"*, `arXiv:2609.14947v1` (`chain05.tex`). Standing domain conventions (such as positivity of spatial parameters on `(0, 1]` and `(0, 2]`) are treated silently as part of the standard PDE setting and are not listed here.

### 1. Distributed Feedback Gain Formulas (`eq:gain1`–`eq:gain2`)

- **Source location**: `arXiv:2609.14947v1`, `chain05.tex:704-708` (Section 4.2, `sec:onekernel`, equations `eq:gain1`–`eq:gain2`), compared against the trolley feedback law `eq:rapidfb` (`chain05.tex:418-421`, `eq:rapidfb`).
- **Discrepancy**: Substituting the single-kernel symmetries `eq:symmlam`–`eq:symm` ($K^{\xi\xi}(2, 2\sqrt{x}) = \frac{1}{2} x^{1/4} a(2\lambda, \sqrt{x})$, $K^{\xi\eta}(2, 2\sqrt{x}) = -\frac{1}{2} x^{1/4} a(2\lambda, -\sqrt{x})$, $K^{\eta\xi}_\lambda = K^{\xi\eta}_{-\lambda}$, $K^{\eta\eta}_\lambda = K^{\xi\xi}_{-\lambda}$) and the change of variables $\hat{y} = 2\sqrt{x}$ into the distributed integral term
  $$\frac{e^{2\lambda} I_1 + e^{-2\lambda} I_2}{\sqrt{2}\cosh(2\lambda)}$$
  of `eq:rapidfb` yields $e^{2\lambda} + e^{-2\lambda} = e^{-2\lambda}(e^{4\lambda} + 1)$ in the denominator and adds the two terms with matching signs, giving
  $$g_1^{\lambda,\mathrm{true}}(x) = \frac{e^{4\lambda}\, a_e(2\lambda, \sqrt{x}) - a_e(-2\lambda, \sqrt{x})}{e^{4\lambda} + 1}, \qquad g_2^{\lambda,\mathrm{true}}(x) = \sqrt{x}\,\frac{e^{4\lambda}\, a_o(2\lambda, \sqrt{x}) + a_o(-2\lambda, \sqrt{x})}{e^{4\lambda} + 1},$$
  where $a_e$ and $a_o$ are the even and odd parts of $a(z, \sigma)$ in $\sigma$. In contrast, `eq:gain1`–`eq:gain2` print $e^{4\lambda} - 1$ in the denominator and flip the signs on $a_e(-2\lambda, \sqrt{x})$ and $a_o(-2\lambda, \sqrt{x})$, which instead evaluates to
  $$\frac{e^{2\lambda} I_1 - e^{-2\lambda} I_2}{\sqrt{2}\sinh(2\lambda)}$$
  for $\lambda \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2609_14947.errata_gain_formula_counterexample` (`Papers/arxiv_2609_14947/KernelGains.lean:1420`, supported by `integral_paperGains_eq` at `KernelGains.lean:1320`). At $\lambda = 1$ and smooth constant state $(y, v) \equiv (0, 1)$ (corresponding to $u_x \equiv 0$, $u_t \equiv 1$ in `eq:rapidfb`),
  $$\int_0^1 \Bigl(g_1^{\lambda}(x)\, v(x) + g_2^{\lambda}(x)\, \frac{y(x)}{\sqrt{x}}\Bigr)\,dx = \frac{\cosh 2 - I_0(2)}{\sinh 2} \neq \frac{\sinh 2 - I_1(2)}{\cosh 2} = \frac{e^2 I_1 + e^{-2} I_2}{\sqrt{2}\cosh 2},$$
  proved using $\cosh(2) I_0(2) - \sinh(2) I_1(2) = e^{-2} I_0(2) + \sinh(2)(I_0(2) - I_1(2)) > 2 > 1$.
- **Repaired formalization**: `gainVelTrue`, `gainStrainTrue`, and `integral_trueGains_eq_rapidfb` in `Papers/arxiv_2609_14947/KernelGains.lean`, and `closedLoopGen_smooth_integral_gains` in `Papers/arxiv_2609_14947/RapidStabilization.lean`.

### 2. Singular Differential Factor in Kernel Weighted-Energy Inequality (`eq:Egron`)

- **Source location**: `arXiv:2609.14947v1`, `chain05.tex:655-661` (Section 4.1, `sec:rapidkernels`, equation `eq:Egron`, referencing `eq:Edef`).
- **Discrepancy**: Differentiating $E(z) = \frac{1}{2}\int_0^1 \sigma \bigl(|k^{\xi\xi}|^2 + |k^{\xi\eta}|^2 + |k^{\eta\xi}|^2 + |k^{\eta\eta}|^2\bigr)\,d\sigma$ (written $E(\rho)$ in `eq:Edef`–`eq:Egron`) with respect to $z$ and substituting the scaled kernel PDE system
  $$z k^{\xi\xi}_z = -(1-\sigma)k^{\xi\xi}_\sigma + \tfrac{3}{2} k^{\xi\xi} - \frac{k^{\xi\xi}+k^{\xi\eta}}{2\sigma} - \frac{e^{-2z}}{2} k^{\eta\xi}, \quad \dots$$
  produces a factor of $z$ on the left-hand side:
  $$z\, E'(z) \le (1 + \cosh 2z)\, E(z) + \bigl|k^{\xi\eta}(z, 1)\bigr|^2 + \bigl|k^{\eta\xi}(z, 1)\bigr|^2,$$
  rather than the stated $E'(z)$ without the factor $z$. Because $z = 0$ is a regular singular point of $z\, y'(z) \le (1 + \cosh 2z)\, y(z)$, the hypotheses $y \ge 0$ and $y(0) = 0$ alone do not force $y \equiv 0$.
- **Lean counterexample**: `Papers.arxiv_2609_14947.errata_weighted_energy_ode_counterexample` (`Papers/arxiv_2609_14947/Kernels.lean:569`). The smooth nonnegative function $y(z) = z^2$ vanishes at $z = 0$, is nonzero on $(0, \infty)$, and satisfies
  $$z\, y'(z) = 2z^2 \le (1 + \cosh 2z)\, z^2 \qquad (z \ge 0)$$
  since $\cosh(2z) \ge 1$.
- **Repaired formalization**: `scaled_kernel_unique` (`Papers/arxiv_2609_14947/Kernels.lean:1005`) and `physical_kernel_unique` (`Papers/arxiv_2609_14947/Kernels.lean:776`). Uniqueness holds once the order-$1$ term $k_1(\sigma) = \partial_z k(0, \sigma)$ is first shown to vanish via the homogeneous order-$1$ two-point problem at $z = 0$, so that the rescaled energy $\tilde{E}(z) = E(z)/z^2 \to 0$ as $z \to 0^+$ (equivalently, applying the corrected energy balance on $[\varepsilon, Z]$ and taking $\varepsilon \to 0^+$), yielding `kernel_well_posedness`.
