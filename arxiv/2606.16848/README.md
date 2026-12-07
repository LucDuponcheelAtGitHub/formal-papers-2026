# Exact Solution of the Glauber–Ising Model on the Finite-Length Semi-Open Chain

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Malte Henkel, *Exact solution of the Glauber-Ising model on the finite-length
semi-open chain* (`arXiv:2606.16848v2`).

## Source & Attribution

- **Title**: *Exact solution of the Glauber-Ising model on the finite-length semi-open chain*
- **Author(s)**: Malte Henkel
- **Copyright**: Copyright © 2026 Malte Henkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16848 (`arXiv:2606.16848v2`); DOI: https://doi.org/10.3390/e28070771; Entropy 28, 771 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, PDE/ODE derivation, Fourier-series expansion, Jacobi theta
  modular/integral identity, finite-size scaling limit, and Glauber–coagulation duality result in
  Sections 1–3 and Appendices A–C of `Glauber-semiouvert.tex`
  (`arXiv:2606.16848v2`) is formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Four typographical/prefactor discrepancies in the source TeX are documented with formal
  counterexamples and repaired identities under `## Formalization Notes` below.
- Empirical/numerical plots in Figures 2, 3, and C1 illustrate the analytically proved scaling
  functions, deviations, and parameter curves rather than separate mathematical claims.

## Module Map

- `Papers/arxiv-2606.16848.lean`: Top-level umbrella importing all paper modules.
- `Papers/arxiv-2606.16848/ThetaAndScaling.lean`: Abramowitz–Stegun nome parameterizations
  $\vartheta_2(z, q)$, $\vartheta_3(z, q)$, $\vartheta_4(z, q)$, complex Jacobi imaginary
  transformation (Equation (2.3.5)), and repaired integral identities (Equations (2.6) and (2.3.4)).
- `Papers/arxiv-2606.16848/PeriodicGlauberChain.lean`: Discrete 1D Glauber–Ising ring on `ZMod N`,
  nearest-neighbor Hamiltonian (Equation (1.2)), heat-bath flip rate (Equation (1.3)), and master
  equation for the two-point spin correlator from a shift-invariant initial distribution
  $p_0$ at $T > 0$, together with the $T \to 0^+$ limit (Equation (1.4)).
- `Papers/arxiv-2606.16848/PeriodicContinuumChain.lean`: Continuum periodic ring diffusion PDE
  (Equation (2.1)), spatial-symmetry continuation and $2N$-periodicity (Equation (2.2)), Fourier
  coefficients (Equation (2.3)), exact $\vartheta_3$ integral solution (Equation (2.4)), finite-size
  scaling function $F_C^{\mathrm{per}}$ (Equations (2.5)–(2.6)), and $N \to \infty$ bulk `erfc`
  limit (Footnote 4).
- `Papers/arxiv-2606.16848/SemiOpenGlauberChain.lean`: Semi-open chain diffusion PDE (Equation
  (2.2.1)), spatial-symmetry continuation and remainder anti-symmetry (Equations (2.2.2)–(2.2.4)),
  Fourier sine mode evolution (Equation (2.2.5)), and Appendix A series decomposition
  (Equations (A.1)–(A.10)).
- `Papers/arxiv-2606.16848/SemiOpenCorrelator.lean`: Exact semi-open $\vartheta_3$ correlator
  (Equations (2.2.6) and (2.2.7a)), infinite-size $\mathrm{erfc}(|x|/\sqrt{2t})$ limit, and
  approximate single-variable scaling ansatz $C^{\mathrm{scal}}$ (Equations (2.3.1)–(2.3.3)).
- `Papers/arxiv-2606.16848/CoagulationDiffusion.lean`: Dual 1D coagulation-diffusion empty-interval
  probability $E(t, x)$ on a periodic ring (Equations (3.1)–(3.2)), particle concentration $c(t)$
  and integration by parts (Equations (3.3)–(3.5) and Appendix B Equations (B.1)–(B.5)), truncated
  Poissonian and reversible coagulation-decoagulation stationary states (Equation (3.6) and
  Appendix C Equations (C.1)–(C.7)), hole-statistics initial condition and $\vartheta_4$ integral
  (Equations (3.7)–(3.8)), and long-time scaling decay $c(t) \simeq (2\pi t)^{-1/2}$.
- `Papers/arxiv-2606.16848/ErrataCounterexamples.lean`: Compiling counterexamples disproving the
  literal printed formulas in Equations (2.6)/(2.2.7b), Equation (2.3.4), Appendix B (line 806),
  and Appendix C (line 904).

## Formalization Notes

The following four minor typographical and prefactor discrepancies appear in the compiled LaTeX
source `Glauber-semiouvert.tex` of `arXiv:2606.16848v2`. Each is paired with a compiling
standard-Lean-axioms counterexample in `Papers/arxiv-2606.16848/ErrataCounterexamples.lean` and the
repaired identity in the main modules.

### 1. Prefactor `2 / π` vs. `2` in Equations (2.6) and (2.2.7b)

- **Source location**: `Glauber-semiouvert.tex:358` (Equation (2.6)) and
  `Glauber-semiouvert.tex:439` (Equation (2.2.7b)), `arXiv:2606.16848v2`.
- **Printed statement**:
  $$C^{\mathrm{per}}(t; x) = 1 - \frac{2}{\pi} \int_0^{|x|/N} \mathrm{d}v\,
    \vartheta_2\left(\pi v, e^{-4\pi^2 t / N^2}\right).$$
- **Resolution**: Integrating the Fourier series
  $\vartheta_3(\frac{\pi}{2}(u + y), e^{-\pi^2 s}) = 1 + 2\sum_{k=1}^\infty
  e^{-\pi^2 s k^2} \cos(\pi k(u + y))$ over $u \in [0, 1]$ annihilates even $k \ge 2$ and yields
  $-\frac{4}{\pi}\sum_{m=0}^\infty e^{-4\pi^2 s (m + 1/2)^2} \frac{\sin((2m+1)\pi y)}{2m+1}
  = -2 \int_0^y \mathrm{d}v\, \vartheta_2(\pi v, e^{-4\pi^2 s})$. The prefactor in front of the
  $\vartheta_2$ integral is $2$ rather than $2 / \pi$ (matching $C^{\mathrm{per}}(t; N) = 1$ at
  $|x| = N$).
- **Counterexample**: `Papers.arxiv_2606_16848.erratum_eq_2_6_counterexample` evaluates at
  $(s, y) = (1, 1/4)$, where $\int_0^{1/4} \vartheta_2(\pi v, e^{-4\pi^2})\,\mathrm{d}v > 0$.
- **Repaired formalization**:
  `Papers.arxiv_2606_16848.integral_jacobiThetaThree_eq_sub_integral_jacobiThetaTwo`
  (`ThetaAndScaling.lean`) and
  `Papers.arxiv_2606_16848.periodicScalingCorrelator_eq_one_sub_two_mul_integral_jacobiThetaTwo`
  (`PeriodicContinuumChain.lean`).

### 2. Gaussian Exponent and Complex Theta Argument in Equation (2.3.4)

- **Source location**: `Glauber-semiouvert.tex:532` (Equation (2.3.4)), `arXiv:2606.16848v2`.
- **Printed statement**:
  $$\int_0^{x/y} \mathrm{d}u\, \vartheta_3\left(\frac{\pi}{2} u, e^{-\pi^2 / (4 y^2)}\right)
    = \frac{2y}{\sqrt{\pi}} \int_0^{x/y} \mathrm{d}u\, e^{-y u^2 / 2}\,
      \vartheta_3\left(\mathrm{i} u y, e^{-4 y^2}\right).$$
- **Resolution**: Applying the modular transformation (2.3.5) with
  $\pi u_{\mathrm{mod}} = \frac{\pi}{2} u$ ($u_{\mathrm{mod}} = u / 2$) and
  $\pi t_{\mathrm{mod}} = \pi^2 / (4 y^2)$ ($t_{\mathrm{mod}} = \pi / (4 y^2)$) gives
  $\exp(-\pi u_{\mathrm{mod}}^2 / t_{\mathrm{mod}}) = e^{-y^2 u^2}$ and complex argument
  $\mathrm{i}\pi u_{\mathrm{mod}} / t_{\mathrm{mod}} = 2 \mathrm{i} u y^2$. Thus the right-hand
  side integrand carries $e^{-y^2 u^2} \mathrm{Re}\,\vartheta_3(2\mathrm{i} u y^2, e^{-4 y^2})$
  rather than $e^{-y u^2 / 2} \vartheta_3(\mathrm{i} u y, e^{-4 y^2})$. (As noted on lines 531 and
  552 of the paper, the first relation $f(x, y) \stackrel{?}{=} \cdots$ is explicitly presented as
  an approximation for large $y$ rather than an exact identity.)
- **Counterexample**: `Papers.arxiv_2606_16848.erratum_eq_2_3_4_counterexample` shows at
  $(x, y) = (2, 4)$ that the left-hand side is strictly less than $1$, whereas the printed
  right-hand side exceeds $\frac{10}{3\sqrt{\pi}} > 1$.
- **Repaired formalization**: `Papers.arxiv_2606_16848.jacobiThetaThree_half_pi_modular` and
  `Papers.arxiv_2606_16848.integral_jacobiThetaThree_modular` (`ThetaAndScaling.lean`).

### 3. Duplicate Argument Typo in Appendix B Trigonometric Difference

- **Source location**: `Glauber-semiouvert.tex:806` (Appendix B), `arXiv:2606.16848v2`.
- **Printed statement**:
  $$2 \left.\sum_{k=1}^\infty e^{-(2\pi^2 t / N^2) k^2} \frac{\partial}{\partial x}
    \left(\cos\left(\frac{\pi}{N}(x - x')k\right) - \cos\left(\frac{\pi}{N}(x - x')k\right)\right)
    \right|_{x=0}.$$
- **Resolution**: Both cosines inside the difference are printed with $(x - x')$, which evaluates
  identically to $0$. From lines 801–802, the second cosine has argument $\frac{\pi}{N}(x + x')k$,
  giving $\cos(\frac{\pi}{N}(x - x')k) - \cos(\frac{\pi}{N}(x + x')k)
  = 2\sin(\frac{\pi}{N} x k)\sin(\frac{\pi}{N} x' k)$ (up to the overall sign in lines 801–802 vs.
  line 819).
- **Counterexample**: `Papers.arxiv_2606_16848.erratum_appendix_B_trig_counterexample` verifies
  at $(N, x, x', t) = (2, 1, 1, 1)$ that the printed derivative at $x = 0$ is $0$ while the
  subsequent line is strictly positive.
- **Repaired formalization**:
  `Papers.arxiv_2606_16848.coagulationConcentration_eq_integral_leftEmptyProb`
  (`CoagulationDiffusion.lean`).

### 4. Sign of Exponent in Appendix C Equilibrium IPDF Normalization

- **Source location**: `Glauber-semiouvert.tex:904` (Appendix C), `arXiv:2606.16848v2`.
- **Printed statement**:
  $$p_{\mathrm{eq}}(x) = \frac{c_{\mathrm{eq}} e^{-c_{\mathrm{eq}} x}}{1 - e^{c_{\mathrm{eq}} L}}
    = P_{\mathrm{eq}}(x).$$
- **Resolution**: Normalizing $\int_0^L p_{\mathrm{eq}}(x)\,\mathrm{d}x = 1$ with
  $p_{\mathrm{eq}}(x) = p_0 c_{\mathrm{eq}} e^{-c_{\mathrm{eq}} x}$ requires
  $p_0 = 1 / (1 - e^{-c_{\mathrm{eq}} L})$, which the paper itself uses on lines 908–909 and in
  Equation (3.6). With the printed denominator $1 - e^{+c_{\mathrm{eq}} L}$, the density is strictly
  negative on $[0, L]$ and integrates to $-e^{-c_{\mathrm{eq}} L} \ne 1$ for all
  $c_{\mathrm{eq}} > 0$ and $L > 0$.
- **Counterexample**: `Papers.arxiv_2606_16848.erratum_appendix_C_ipdf_counterexample` proves
  both negativity on $[0, L]$ and $\int_0^L p_{\mathrm{eq}}(x)\,\mathrm{d}x = -e^{-c_{\mathrm{eq}} L} \ne 1$
  for all $c_{\mathrm{eq}} > 0$ and $L > 0$.
- **Repaired formalization**: `Papers.arxiv_2606_16848.truncPoissonLeftEmptyProb`,
  `Papers.arxiv_2606_16848.integral_truncPoissonLeftEmptyProb_zero_length`, and
  `Papers.arxiv_2606_16848.integral_truncPoissonLeftEmptyProb_eq_truncPoissonEmptyProb`
  (`CoagulationDiffusion.lean`).
