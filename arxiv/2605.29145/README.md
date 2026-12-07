# On the Solvability of the Discrete Nonlinear Schrödinger Equation with Subcubic Potential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the preprint:

> Daniel Maroncelli, *"On the solvability of the discrete nonlinear Schrödinger equation with subcubic potential"*, `arXiv:2605.29145v1` (2026).

All definitions, intermediate operator estimates, Brouwer degree and Borsuk odd-mapping arguments, main existence theorems, steady-state corollaries, and subcubic power examples from the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *On the solvability of the discrete nonlinear Schrödinger equation with subcubic potential*
- **Author(s)**: Daniel Maroncelli
- **Copyright**: Copyright © 2026 Daniel Maroncelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29145 (`arXiv:2605.29145v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

For integer lattice periods $T \ge 1$ and $K \ge 2$, real coupling constants $\beta, \varepsilon \in \mathbb{R}$ and $\gamma \in \mathbb{R} \setminus \{0\}$, and a continuous $T$-time-periodic potential $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$, the paper studies $(T, K)$-periodic solutions $\varphi : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ to the discrete nonlinear Schrödinger equation (DNLS)

$$
i \beta (\Delta_t + \nabla_t)\varphi(t, k) + \gamma |\varphi(t, k)|^2 \varphi(t, k) + \varepsilon \Delta_k^2 \varphi(t, k - 1) = g(t, \varphi(t, k)),
$$

where $(\Delta_t \varphi)(t, k) = \varphi(t + 1, k) - \varphi(t, k)$, $(\nabla_t \varphi)(t, k) = \varphi(t, k) - \varphi(t - 1, k)$, and $(\Delta_k^2 \varphi)(t, k - 1) = \varphi(t, k + 1) - 2\varphi(t, k) + \varphi(t, k - 1)$.

The formalization is organized into the following modules (all paper-specific declarations reside in `namespace Papers.arxiv_2605_29145`, re-exported by `Papers/arxiv_2605_29145.lean`):

| Paper Section (`arXiv:2605.29145v1`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 1 & Section 2.1 (up to Theorem 2.4) | `Papers/arxiv_2605_29145/Operators.lean` | Double periodicity (`IsDoublyPeriodic`), time periodicity (`IsTimePeriodic`), finite-difference and discrete Laplacian identities (`rawForwardDiffK_sq_shift_eq_laplacian`, `forwardDiffK_sq_shift_eq_laplacian`), DNLS solution predicates (`IsDNLSSolution`, `IsSteadyStateDNLSSolution`), the supremum-normed Banach space $X_{T,K}$ (`PeriodicSpace T K`) and its linear isometric equivalences with $\mathrm{Fin}\,T \times \mathrm{Fin}\,K \to \mathbb{C}$ and $\mathrm{Fin}\,(T K) \to \mathbb{C}$ (`periodicSpaceLinearIsometryEquiv`, `periodicSpaceEquivFinMul`, `finrank_complex_periodicSpace`), operators $L, F, G$ (`linearOp`, `cubicOp`, `nemitskiiOp`), operator equation equivalence (`isDNLSSolution_iff_operator_eq`), and continuity of $L, F, G$ (`continuous_operators`). |
| Section 2.1.1 (Brouwer Degree & Theorem 2.5) | `Papers/arxiv_2605_29145/PeriodicSolutions.lean` | Brouwer degree $\mathrm{deg}(f, \Omega, 0)$ on $X_{T,K}$ (`periodicBrouwerDegree` via `TauCeti.brouwerDegree`), Kronecker zero existence (`exists_zero_of_periodicBrouwerDegree_ne_zero`), homotopy invariance (`periodicBrouwerDegree_homotopy_invariance`), Borsuk's odd-mapping theorem (`odd_periodicBrouwerDegree_of_odd`, proved generally in `PaperLib/Analysis/BrouwerDegree/BorsukExt.lean` as `BrouwerDegree.odd_brouwerDegree_of_symmetric_of_odd`), spectrum exclusion $s \notin \sigma(L)$ for $s > \|L\|$ (`notMem_spectrum_linearOpCLM_of_norm_lt`), resolvent operators $P, H, S, Q$, asymptotic norm estimates, and periodic DNLS solvability (`exists_periodic_solution_dnls`). |
| Section 2.2 (Steady-State Solutions, Proposition 2.6) | `Papers/arxiv_2605_29145/PeriodicSolutions.lean` | Existence of $K$-periodic spatial steady-state solutions (`exists_periodic_steadyState_dnls`) via $T = 1$ reduction for $\gamma \neq 0$, plus the $\gamma = 0$ counterexample (`not_exists_periodic_steadyState_dnls_gamma_zero`). |
| Section 2.3 (Subcubic Power Nonlinearity Example) | `Papers/arxiv_2605_29145/PeriodicSolutions.lean` | Periodicity and uniform-in-$t$ subcubic decay for $f(t) z^r$ (`isTimePeriodic_principalPowerPotential`, `uniform_subcubic_principalPowerPotential`), branch-cut discontinuity of principal $z^{1/2}$ (`not_continuous_principalPowerPotential_half`), continuous gauge-covariant radial power $f(t)|z|^{r-1}z$, modulus power $f(t)|z|^r$, and integer power $f(t)z^n$ solvability (`exists_periodic_solution_dnls_radialPower`, `exists_periodic_solution_dnls_modulusPower`, `exists_periodic_solution_dnls_natPower`), and a non-constant $(2, 3)$-periodic witness (`intended_domain_nontrivial_dnls_solution`). |

See [Formalization Notes](#formalization-notes) for two minor formalization notes regarding $\gamma \neq 0$ in Proposition 2.6 and branch-cut continuity of non-integer complex powers in Section 2.3.

## Verification

From the repository root, build and verify with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_29145'
```

## Formalization Notes

### Source Statement Notes (`arXiv:2605.29145v1`)

This document records two formalization notes on compiled statements in Daniel Maroncelli, *"On the solvability of the discrete nonlinear Schrödinger equation with subcubic potential"*, `arXiv:2605.29145v1` (`OnthesolvabilityoftheDiscreteSchrodingerequation.tex`), together with the corresponding Lean 4 counterexamples and repaired statements in `Papers/arxiv_2605_29145/PeriodicSolutions.lean`.

---

### 1. Nonzero Cubic Coefficient $\gamma \neq 0$ in Proposition 2.6

- **Compiled source location**: `arXiv:2605.29145v1`, Section 2.2 (*Periodic steady-state solutions*), Equation (2.12) and Proposition 2.6 (`OnthesolvabilityoftheDiscreteSchrodingerequation.tex`, lines 375–391).
- **Statement note**: In the Abstract (line 114) and Introduction (line 132), $\gamma$ is introduced as a nonzero real parameter ($\gamma \neq 0$). In Section 2.2, line 378 introduces the steady-state equation
  $$
    \varepsilon \Delta_k^2 u(k - 1) + \gamma |u(k)|^2 u(k) = h(u(k))
  $$
  with $\varepsilon > 0$, $\gamma \in \mathbb{R}$, and $h : \mathbb{C} \to \mathbb{C}$ continuous, and Proposition 2.6 asserts that for $K \ge 2$, if $\lim_{|z| \to \infty} h(z) / |z|^3 = 0$, then Equation (2.12) admits a $K$-periodic solution (proved on line 390 by setting $g(t, z) = h(z)$ and applying Theorem 2.5 with $T = 1$). Because Theorem 2.5 requires $\gamma \neq 0$ so that the cubic term dominates on large spheres, the case $\gamma = 0$ does not hold in general: summing $\varepsilon (u(k + 1) - 2 u(k) + u(k - 1))$ over one period $k \in \{0, \dots, K - 1\}$ yields $0$ for every $K$-periodic sequence $u$, which is incompatible with a nonzero constant right-hand side such as $h(z) = 1$.
- **Lean counterexample**: `Papers.arxiv_2605_29145.not_exists_periodic_steadyState_dnls_gamma_zero` (`Papers/arxiv_2605_29145/PeriodicSolutions.lean`) proves that for every $K \ge 2$ and every $\varepsilon \in \mathbb{R}$ (in particular every $\varepsilon > 0$), $h(z) = 1$ is continuous on $\mathbb{C}$ and satisfies $\lim_{|z| \to \infty} h(z) / |z|^3 = 0$, yet Equation (2.12) with $\gamma = 0$ has no $K$-periodic solution $u : \mathbb{Z} \to \mathbb{C}$.
- **Sharp repaired statement**: `Papers.arxiv_2605_29145.exists_periodic_steadyState_dnls` proves Proposition 2.6 under the paper's standing assumption $\gamma \neq 0$ (and for arbitrary $\varepsilon \in \mathbb{R}$).

---

### 2. Branch-Cut Continuity of Complex Power Potentials in Section 2.3

- **Compiled source location**: `arXiv:2605.29145v1`, Section 2.3 (*Example*), lines 398–408 (`OnthesolvabilityoftheDiscreteSchrodingerequation.tex`).
- **Statement note**: Section 2.3 considers potentials of the form $g(t, z) = f(t) z^r$ on $\mathbb{Z} \times \mathbb{C}$ with $0 < r < 3$ and $f$ $T$-periodic, noting that $g$ is $T$-periodic in $t$, satisfies $\lim_{|z| \to \infty} g(t, z) / |z|^3 = 0$ uniformly in $t$, and therefore yields a $(T, K)$-periodic solution to Equation (1.1) by Theorem 2.5. While $T$-periodicity and uniform subcubic decay hold for the principal complex power $z \mapsto z^r$ (`Complex.cpow`) for all $r < 3$, for non-integer exponents $r \in (0, 3) \setminus \{1, 2\}$ (such as $r = 1/2$) no single-valued branch of $z^r$ is continuous on all of $\mathbb{C}$: the principal branch jumps across the negative real axis, so $g$ does not satisfy the standing assumption that $g : \mathbb{Z} \times \mathbb{C} \to \mathbb{C}$ is continuous (used in Theorem 2.4 and Theorem 2.5 to make the Nemitskii operator $G$ continuous).
- **Lean counterexample**: `Papers.arxiv_2605_29145.not_continuous_principalPowerPotential_half` (`Papers/arxiv_2605_29145/PeriodicSolutions.lean`) verifies for $r = 1/2 \in (0, 3)$ and $f(t) = 1$ that `principalPowerPotential (fun _ ↦ 1) (1 / 2)` is $T$-time-periodic and satisfies $\lim_{|z| \to \infty} g(t, z) / |z|^3 = 0$, but fails to be continuous on $\mathbb{Z} \times \mathbb{C}$ at $(0, -1)$.
- **Sharp formalized statements**: `Papers/arxiv_2605_29145/PeriodicSolutions.lean` proves both:
  1. Algebraic $T$-periodicity (`isTimePeriodic_principalPowerPotential`) and uniform-in-$t$ subcubic decay (`uniform_subcubic_principalPowerPotential`, `tendsto_subcubic_principalPowerPotential`) for the literal complex power $f(t) z^r$ whenever $r < 3$; and
  2. Full $(T, K)$-periodic DNLS solvability via Theorem 2.5 for the standard continuous subcubic power realizations on $\mathbb{Z} \times \mathbb{C}$: the gauge-covariant radial power $g_{\mathrm{rad}}(t, z) = f(t) |z|^{r - 1} z$ for all $0 < r < 3$ (`exists_periodic_solution_dnls_radialPower`), the modulus power $g_{\mathrm{mod}}(t, z) = f(t) |z|^r$ for all $0 \le r < 3$ (`exists_periodic_solution_dnls_modulusPower`), and the holomorphic integer powers $g(t, z) = f(t) z^n$ for $n \in \{0, 1, 2\}$ (`exists_periodic_solution_dnls_natPower`).
