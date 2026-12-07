# Dirichlet problems and exit distributions for the telegraph process and its planar extensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the boundary-value ODE/PDE systems, exact exit-point probabilities, mean
first exit times, Fourier transform representations, singular/continuous exit-measure decomposition,
Dirichlet improper Fourier inversion, `w`-integral formulas, and hydrodynamic Brownian limits for
the one-dimensional telegraph process (symmetric and with drift) and the planar orthogonal
finite-velocity random motion studied by Manfred Marvin Marchione and Enzo Orsingher.

## Source & Attribution

- **Title**: *Dirichlet problems and exit distributions for the telegraph process and its planar extensions*
- **Author(s)**: Manfred Marvin Marchione, Enzo Orsingher
- **Copyright**: Copyright © 2026 Manfred Marvin Marchione, Enzo Orsingher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05430 (`arXiv:2605.05430v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2605.05430` (`MarchioneOrsingher_Dirichlet.tex`, submitted 2026-05-06;
  no explicit `vN` tag is present in the local arXiv metadata).
- **Mathematical scope**: Every mathematical construction, boundary-value differential system,
  explicit closed-form solution (Theorems 1–7), singular/continuous Fourier transform analysis,
  Dirichlet improper Fourier inversion (including the jump midpoint `z = x` for `j = 0, 2`),
  `w`-integral change of variables, extended planar Laplace/Poisson PDE, and asymptotic/hydrodynamic
  limit in Sections 1–4 of the preprint is formalized. Section 3 closed-form formulas explicitly
  carry the natural non-degeneracy hypotheses `lam₀ * c₁ ≠ lam₁ * c₀` and `μ ≠ 0`; numerical
  quadrature plots (`Figures 1–7`) are outside theorem scope; and one hydrodynamic ODE remark at
  line 365 of `MarchioneOrsingher_Dirichlet.tex` is documented with a compiling counterexample and
  repair in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-2605.05430.lean](Papers/arxiv_2605_05430/) — root library umbrella (`Papers.arxiv_2605_05430`).
- [ExitTimeRenewal.lean](Papers/arxiv_2605_05430/ExitTimeRenewal.lean) — strict first exit times, canonical unit-exponential
  product space, shift splitting, renewal contraction uniqueness, and exponential-kernel calculus.
- [TelegraphProcess.lean](Papers/arxiv_2605_05430/TelegraphProcess.lean) — canonical and abstract 1D telegraph process with
  drift, law invariance across process realizations, geometric tail bounds, and exit-time
  integrability.
- [TelegraphRenewal.lean](Papers/arxiv_2605_05430/TelegraphRenewal.lean) — boundary conditions, first-jump renewal integral
  equations, continuity on `[a, b]`, and coupled interior ODE systems (Sections 2–3).
- [SymmetricIntervalDirichlet.lean](Papers/arxiv_2605_05430/SymmetricIntervalDirichlet.lean) — Section 2 symmetric telegraph
  second-order ODEs, nilpotent matrix exponential, Theorems 1–2, endpoint return probability
  formula, and `c → ∞`, `λ → ∞`, and hydrodynamic limits.
- [DriftIntervalDirichlet.lean](Papers/arxiv_2605_05430/DriftIntervalDirichlet.lean) — Section 3 telegraph process with
  drift: second-order ODEs, generator power recurrence and matrix exponential (Proof of Theorem 3),
  variation of constants (Proof of Theorem 4), Theorems 3–4, hydrodynamic limits with drift, and the
  line-365 ODE repair and counterexample.
- [PlanarOrthogonalProcess.lean](Papers/arxiv_2605_05430/PlanarOrthogonalProcess.lean) — Section 4 planar 4-direction
  orthogonal random motion on the horizontal strip `Γ = ℝ × [0, L]` and first exit time `τ`,
  canonical coupling, horizontal-strip exit times, uniform geometric tail bounds, and exit-time
  integrability.
- [PlanarStripTransfer.lean](Papers/arxiv_2605_05430/PlanarStripTransfer.lean) — law transfers across arbitrary
  `IsPlanarOrthogonalProcess` realizations and the equiprobable `Fin 4` unconditional strip model.
- [PlanarStripDirichlet.lean](Papers/arxiv_2605_05430/PlanarStripDirichlet.lean) — Section 4 Volterra kernel calculus and
  exact conditional and unconditional lower-boundary exit probabilities from `ℝ × [0, L]`
  (Theorem 6).
- [PlanarStripMeanExitTime.lean](Papers/arxiv_2605_05430/PlanarStripMeanExitTime.lean) — Section 4 conditional and
  unconditional mean first exit times from `ℝ × [0, L]` (Theorem 7).
- [PlanarExtendedPDE.lean](Papers/arxiv_2605_05430/PlanarExtendedPDE.lean) — open-domain finite-velocity extended planar
  Laplace and Poisson PDEs (Section 4), hydrodynamic PDE coefficient limits, and instantiations on
  `ℝ × (0, L)`.
- [PlanarStripFourier.lean](Papers/arxiv_2605_05430/PlanarStripFourier.lean) — Section 4 strip Fourier formulas, algebraic
  identities, boundary conditions, conjugate parity, reduced/unreduced Fourier ODEs, matrix modes,
  and BVP uniqueness.
- [PlanarStripCharFun.lean](Papers/arxiv_2605_05430/PlanarStripCharFun.lean) — sub-probability exit-point measures,
  characteristic functions, first-jump renewal ODEs, and Theorem 5.
- [PlanarStripSingularAtom.lean](Papers/arxiv_2605_05430/PlanarStripSingularAtom.lean) — exact Dirac point mass
  (`exp(-λ y / c)`), continuous component measure `u₃*`, and Fourier decomposition (Section 4).
- [PlanarStripFourierIntegrability.lean](Papers/arxiv_2605_05430/PlanarStripFourierIntegrability.lean) — uniform
  `O(1 / (1 + α²))` bounds, large-`|α|` asymptotic bound for `ũ₃`, `L¹` density recovery for
  `j = 1, 3*`, and `w`-integral representations for `u₁` and `u₃*`.
- [PlanarStripFourierInversion.lean](Papers/arxiv_2605_05430/PlanarStripFourierInversion.lean) — exponential-convolution
  representations, smooth plus one-sided exponential jump densities for `j = 0, 2`, Radon–Nikodym
  measure recovery, and double-integral representation (Section 4, `L625`).
- [PlanarStripSingularKernels.lean](Papers/arxiv_2605_05430/PlanarStripSingularKernels.lean) — exact symmetric-exponential
  Fourier integrals, Dirichlet kernel limits for `singularPlusKer` and `singularMinusKer`, and
  large-`|α|` asymptotic equivalences (`L554–563`).
- [PlanarStripDirichletInversion.lean](Papers/arxiv_2605_05430/PlanarStripDirichletInversion.lean) — two-sided and
  one-sided Dirichlet improper Fourier inversion for `j = 0, 1, 2, 3*`, including the jump midpoint
  limit at `z = x` for `j = 0, 2`.
- [PlanarStripWaveInversion.lean](Papers/arxiv_2605_05430/PlanarStripWaveInversion.lean) — `w`-integral pullback
  identities, improper `b → 1⁻` `w`-integral convergence (Section 4, `L578–600`), and combined
  `u₃` singular-atom plus continuous `w`-integral measure evaluation.

## Formalization Notes

Formalization source: Manfred Marvin Marchione and Enzo Orsingher, *"Dirichlet problems and exit
distributions for the telegraph process and its planar extensions"*, `arXiv:2605.05430`
(`MarchioneOrsingher_Dirichlet.tex`, submitted 2026-05-06).

1. **Section 3, hydrodynamic limit of the drift ODE (`MarchioneOrsingher_Dirichlet.tex`, line 365)**
   - **Compiled claim**: Following the unconditional drift exit-probability ODE ($\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} + (\frac{\lambda_1}{c_1} - \frac{\lambda_0}{c_0}) \frac{\mathrm{d}u}{\mathrm{d}x} = 0$), line 365 remarks that under the hydrodynamic scaling $\frac{\lambda_0}{c_0^2} \to 1$, $\frac{\lambda_1}{c_1^2} \to 1$, and $\frac{1}{2}(\frac{\lambda_1}{c_1} - \frac{\lambda_0}{c_0}) \to \mu$, that ODE reduces to $\Delta u + 2\mu u = 0$ as the equation governing the exit distribution of Brownian motion with drift.
   - **Discrepancy & counterexample**: Under $\frac{1}{2}(\frac{\lambda_1}{c_1} - \frac{\lambda_0}{c_0}) \to \mu$, the first-order derivative coefficient $\frac{\lambda_1}{c_1} - \frac{\lambda_0}{c_0}$ converges to $2\mu$ (`tendsto_drift_ode_coeff_hydrodynamic`), yielding the drift-Laplace equation $u''(x) + 2\mu u'(x) = 0$ rather than the Helmholtz-type equation $\Delta u + 2\mu u = 0$. Evaluated on the Brownian drift exit distribution $u_\infty(x) = \frac{e^{-2\mu x} - e^{-2\mu a}}{e^{-2\mu b} - e^{-2\mu a}}$ stated earlier on line 365 with standing parameters $a = 0 < b = 1$, $\mu = -1 \neq 0$, and interior point $x = 1/2 \in (0, 1)$, we have $u_\infty''(1/2) + 2\mu u_\infty(1/2) = \frac{2e + 2}{e^2 - 1} \neq 0$ (`brownianDriftExitUpperProb_not_helmholtz` in [DriftIntervalDirichlet.lean](Papers/arxiv_2605_05430/DriftIntervalDirichlet.lean)).
   - **Formalized resolution**: `tendsto_drift_ode_coeff_hydrodynamic` establishes the exact coefficient limit $\frac{\lambda_1}{c_1} - \frac{\lambda_0}{c_0} \to 2\mu$, and `hasDerivAt_deriv_brownianDriftExitUpperProb` proves that $u_\infty$ satisfies $u_\infty''(x) + 2\mu u_\infty'(x) = 0$ everywhere on $\mathbb{R}$.

### Formalization Notes on Tacit Hypotheses

- In Section 3 (`Theorem 3`, `Theorem 4`, and hydrodynamic limits), the closed-form exponential expressions divide by $\lambda_0 c_1 - \lambda_1 c_0$ and $\mu$, respectively; the formalized theorems explicitly take the corresponding non-degeneracy hypotheses `lam₀ * c₁ ≠ lam₁ * c₀` and `μ ≠ 0`.
