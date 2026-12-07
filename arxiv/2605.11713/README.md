# The Role of Asymmetric Time Delay and Its Structure in 1D Swarmalators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in Rommel Tchinda Djeudjo, Gourab Kumar Sar, and Timoteo Carletti, *"The role of asymmetric time delay and its structure in 1D swarmalators"* (`arXiv:2605.11713v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

The following minor discrepancies were identified between the compiled LaTeX source (`TCarlettiEtAl.tex`, `arXiv:2605.11713v1`) and the corresponding algebraic identities:

1. **Sign reversal before the radical in Eq. (31) (Section III.B.1, lines 419–425)**
   - **Source statement**: From $\omega_{\pm} = \frac{-(J+K) \pm \sqrt{(J+K)^2 - 8JK}}{8}$ (Eq. (28)) and $\tau_c^{\pm} = \frac{\pi}{2\omega_{\pm}}$ (Eq. (30)), Eq. (31) writes
     $$\tau_c^{\pm} = \frac{\pi}{2JK}\left[-(J+K) \pm \sqrt{(J+K)^2 - 8JK}\right], \quad JK \neq 0.$$
   - **Note**: Because $\omega_+ \omega_- = \frac{JK}{8}$, rationalizing $\tau_c^{\pm} = \frac{\pi}{2\omega_{\pm}} = \frac{4\pi\omega_{\mp}}{JK}$ exchanges $\omega_+$ and $\omega_-$, reversing the sign before the radical from $\pm$ to $\mp$:
     $$\tau_c^{\pm} = \frac{\pi}{2JK}\left[-(J+K) \mp \sqrt{(J+K)^2 - 8JK}\right].$$
   - **Counterexample and formalization**: For $(J, K) = (-6, -1)$, $(J+K)^2 - 8JK = 1 > 0$, $\omega_+ = 1$, and $\tau_c^+ = \pi / 2$, whereas the printed formula evaluates to $2\pi / 3$, at which $\Delta(-6, -1, 2\pi / 3)(\iota\omega_+) \neq 0$. This counterexample is proved in `Papers.arxiv_2605_11713.asyncCritDelayPlus_sign_counterexample` (`Papers/arxiv_2605_11713/Errata.lean`), and the rationalized identities are proved in `asyncCritDelayPlus_eq` and `asyncCritDelayMinus_eq` (`Papers/arxiv_2605_11713/AsyncStability.lean`).

2. **Double-zero degeneracy at $J + K = 0$ in the $\tau = 0$ async stability equivalence (Section III.B.1, Eqs. (18)–(20), lines 352–363; Appendix A, Section A.1, Eqs. (A13)–(A14), lines 1290–1297)**
   - **Source statement**: At $\tau = 0$, $\Delta(\lambda) = \lambda\left(\lambda - \frac{J+K}{4}\right)$, and the text states that the uniform asynchronous state is linearly stable (all nonzero eigenvalues having negative real part) if and only if $J + K < 0$.
   - **Note**: When $J + K = 0$, $\lambda = 0$ is a double root ($\Delta(\lambda) = \lambda^2$, $\Delta'(0) = 0$) and there are no nonzero eigenvalues, so the nonzero-eigenvalue condition holds vacuously even though $J + K < 0$ is false. Excluding the double-zero degeneracy ($J + K \neq 0$, equivalently $\Delta'(0) \neq 0$) restores the equivalence.
   - **Counterexample and formalization**: For $(J, K) = (1, -1)$, $\Delta(\lambda) = \lambda^2$ has no nonzero roots while $J + K = 0 \not< 0$ (`Papers.arxiv_2605_11713.async_tau_zero_double_root_counterexample` in `Papers/arxiv_2605_11713/Errata.lean`). The sharp equivalences are proved in `async_tau_zero_stable_iff`, `async_tau_zero_stable_iff_of_add_ne_zero` (`Papers/arxiv_2605_11713/AsyncStability.lean`), and `cosineAsync_tau_zero_stable_iff` (`Papers/arxiv_2605_11713/CosineAsync.lean`).

3. **Positive-branch sign condition for modes $k = 2, N - 2$ under cosine delay (Appendix A, Section A.2, Eqs. (A29)–(A30), lines 1451–1470)**
   - **Source statement**: For $JK < 0$ and any positive root $u_c = \omega_c^2 > 0$ of the cubic $256 u^3 + 32(J^2 + 8JK + K^2) u^2 + (J^4 + 16 J^3 K + 66 J^2 K^2 + 16 J K^3 + K^4) u + 2 J^3 K^3 = 0$, the text gives the critical delays $\tau_{c,n}^{(2)} = (\mathrm{Arg}(c_c + \iota s_c) + 2\pi n) / \omega_c$ with $c_c = -1 + \sqrt{-8u_c/(JK)}$ and $s_c = -\frac{2(J+K)\omega_c}{JK(2+c_c)}$.
   - **Note**: Eliminating $r = \sqrt{-8 u_c / (JK)} > 0$ from $2 J^2 K^2 r = 4 u_c(16 u_c + J^2 + 8JK + K^2)$ by squaring introduces spurious positive cubic roots with $16 u_c + J^2 + 8JK + K^2 < 0$. Selecting the genuine Hopf branch requires $16\omega_c^2 + J^2 + 8JK + K^2 > 0$.
   - **Counterexample and formalization**: For $(J, K) = (1, -1)$ and $u_c = 1/8$ ($\omega_c = 1/\sqrt{8}$), $u_c$ solves the cubic while $16\omega_c^2 + J^2 + 8JK + K^2 = -4 < 0$, $c_c = s_c = 0$, and $\Delta_{2,\mathrm{cos}}(\iota\omega_c) \neq 0$ for all delays $\tau \in \mathbb{R}$ (and in particular at every branch delay) (`Papers.arxiv_2605_11713.cosinePhaseWaveMode2_spurious_cubic_root_counterexample` in `Papers/arxiv_2605_11713/Errata.lean`). Necessity and sufficiency of $16\omega_c^2 + J^2 + 8JK + K^2 > 0$ are proved in `cosinePhaseWaveMode2_hopf_necessary` and `cosinePhaseWaveMode2_hopf_branch_eq_zero` (`Papers/arxiv_2605_11713/CosineDelay.lean`).

## Source & Attribution

- **Title**: *The role of asymmetric time delay and its structure in 1D swarmalators*
- **Author(s)**: Rommel Tchinda Djeudjo, Gourab Kumar Sar, Timoteo Carletti
- **Copyright**: Copyright © 2026 Rommel Tchinda Djeudjo, Gourab Kumar Sar, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11713 (`arXiv:2605.11713v1`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical models, global delay-differential well-posedness results, order-parameter identities, steady-state propositions, Fréchet linearizations, Fourier modal decompositions, and closed-form stability boundaries across Sections II–III and Appendices A–B of `arXiv:2605.11713v1`. Direct numerical ODE/DDE integrations and Monte Carlo basin-fraction simulations (the empirical phase diagrams in Section III.A and the bistability ensemble statistics in Section III.B.4) are outside the analytical scope.

## Module Structure

| Source Section (`TCarlettiEtAl.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section II, Section III.A, Appendices A–B vector fields | `Papers.arxiv_2605_11713.Model` | Lifted (`SwarmState`) and torus (`CircleSwarmState`) carriers, $2\pi$-periodic quotient lifts, sine-delayed (`sineDelayRHS`), cosine-delayed (`cosineDelayRHS`), and symmetric-delayed (`symmDelayRHS`) vector fields, global step-Lipschitz DDE well-posedness, mean speed $V$, spatial-phase order parameters $S_{\pm}$, and exact evaluations on correlated, $\pi$, phase-wave, and uniform lattice configurations. |
| Section III.B.1 (Async state) | `Papers.arxiv_2605_11713.AsyncStability` | Continuum linearized operators around $f_0 = (4\pi^2)^{-1}$, torus Fourier decoupling ($|m| = |n| = 1$), characteristic quasipolynomial $\Delta(\lambda)$, $\tau = 0$ stability criterion, even/odd Hopf bifurcation branches and critical delays $\tau_c^{\pm}$, zero-eigenvalue curve $2J + 2K + \tau JK = 0$, and positive real root existence. |
| Section III.B.2 (Phase wave) | `Papers.arxiv_2605_11713.PhaseWaveStability` | Steady-state proof for $x_i^* = \theta_i^* = 2\pi i / N$, Fréchet linearization, discrete Fourier sums $S_k^c, S_k^s$ ($N \ge 5$), non-exceptional modes ($k \neq 0, 2, N - 2$), mode $k = 0$ Lambert $W$ branch characterization, and modes $k = 2, N - 2$ Hopf frequency $\omega_c$ and critical delay $\tau_c(J, K)$. |
| Section III.B.3 (Active $\pi$ state) | `Papers.arxiv_2605_11713.PiStateStability` | Two-cluster $\pi$-state existence equations $\omega_1 = -J\sin(\omega_1\tau)$ and $\omega_2 = -K\sin(\omega_2\tau)$, Fréchet linearization, nonuniform stability $J\cos(\omega_1\tau) > 0, K\cos(\omega_2\tau) > 0$, uniform-mode Lambert $W$ characterization, coexisting higher-order branches, and full $(J, K)$ stability region. |
| Appendix A.1 (Cosine-delayed async state) | `Papers.arxiv_2605_11713.CosineAsync` | Continuum async linearization, $2 \times 2$ eigenvector-determinant bridge, $\tau = 0$ stability criterion, nonexistence of async Hopf bifurcations, zero-eigenvalue curve $2J + 2K - \tau JK = 0$, and real-root instability for $J > 0, K > 0$. |
| Appendix A.2–A.3 (Cosine-delayed phase wave & $\pi$ states) | `Papers.arxiv_2605_11713.CosineDelay` | Phase-wave steady state, discrete Fourier modal decoupling, non-exceptional modes ($k \neq 0, 2, N - 2$), mode $k = 0$ crossings and $\Delta_{0,\mathrm{cos}}''(0) = 0 \iff JK\tau^2 = 4$ multiplicity boundary, modes $k = 2, N - 2$ cubic Hopf equation, and nonexistence of active two-cluster $\pi$ states ($\omega_x = \omega_\theta = 0$, static stability $J > 0, K > 0$). |
| Appendix B (Symmetric delay) | `Papers.arxiv_2605_11713.SymmetricDelay` | Two-cluster $\pi$-state existence equations $\omega_1 = -J\sin(\omega_1\tau)\cos(\omega_2\tau)$ and $\omega_2 = -K\sin(\omega_2\tau)\cos(\omega_1\tau)$, coupled Fréchet linearization, zero-mode and nonzero-mode characteristic equations, Routh–Hurwitz stability criteria, and static/active $\pi$-state witnesses. |
| Section III.B.1 & Appendix A formalization notes | `Papers.arxiv_2605_11713.Errata` | Compiling counterexamples on genuine carriers for the sign reversal in Eq. (31), the $J + K = 0$ double-zero degeneracy at $\tau = 0$ in Eqs. (18)–(20) and Eqs. (A13)–(A14), and the spurious cubic root in Eqs. (A29)–(A30). |
