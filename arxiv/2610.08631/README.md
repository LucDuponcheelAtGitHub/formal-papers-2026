# Exponential investors with weakly mean-reverting prices (`arXiv:2610.08631v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Balázs Hoffmann and Miklós Rásonyi,
*"Exponential investors with weakly mean-reverting prices"*, `arXiv:2610.08631v1`
(`weak_mean_reversion_arxiv1.tex`).

## Scope

All definitions, intermediate lemmas, and main results of `arXiv:2610.08631v1` (Sections 2–10,
including Lemma 5.1, Lemma 6.1, Lemma 7.1, and Theorem 3.1) are formalized inside
`namespace Papers.arxiv_2610_08631` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2610_08631/SmoothedPower.lean` — Section 5 (`\label{lem:5.1}`, eqs. (5.1)–(5.11)):
  $C^2(\mathbb{R})$ odd quintic smoothing $\varphi_\varepsilon$ of
  $x \mapsto \mathrm{sgn}(x)|x|^\beta$, $C^3(\mathbb{R})$ even primitive
  $F_\varepsilon(x) = \int_0^x \varphi_\varepsilon(u)\,du$, integration constant $D_\varepsilon < 0$,
  and global bounds $0 \le F_\varepsilon(x)$,
  $F_\varepsilon(x) \ge |x|^{\beta+1}/(\beta+1) - K_\varepsilon$, and
  $\|F_\varepsilon''\|_\infty \le M_\varepsilon$.
- `Papers/arxiv_2610_08631/ItoAlgebra.lean` — Calculus rules for continuous Brownian Itô
  processes (`IsItoProcess`): scalar multiplication, negation, subtraction, polarization product
  rule, deterministic $C^1$ time functions, and exponentials of cumulative time integrals.
- `Papers/arxiv_2610_08631/WeakMeanRevSDE.lean` — Section 2 (eq. (2.2)): pathwise existence via
  locally uniform convergence of smoothed-power Lipschitz SDE solutions, pathwise uniqueness via
  dissipativity $(b(x)-b(y))(x-y) \le 0$, strong adaptedness, and `IsItoProcess` representation
  for $dX_t = -\alpha\,\mathrm{sgn}(X_t)|X_t|^\beta\,dt + dB_t$, $X_0 = 0$.
- `Papers/arxiv_2610_08631/Model.lean` — Section 2 (eqs. (2.1), (2.3)–(2.6)): risky price
  $S_t = \mu t + X_t$, market price of risk $\theta_t = \mu - \alpha\,\mathrm{sgn}(X_t)|X_t|^\beta$,
  $S$-integrability, gains process $V_t^H = (H \cdot S)_t$, admissible strategy class
  $\mathcal{A}_T$, optimal value $u_T$, certainty equivalent $c_T$, and certainty-equivalent
  growth order $C(\mathbb{H})$.
- `Papers/arxiv_2610_08631/CandidateStrategy.lean` — Section 6 (`\label{lem:6.1}`,
  eqs. (6.1)–(6.8)): Itô decomposition $V_T^{\beta,\varepsilon} = I_1(T) - I_2(T)$, bound
  $|I_2(T)| \le B_\varepsilon T^{\beta+1}$, and admissibility $H^{\beta,\varepsilon,T} \in
  \mathcal{A}_T$ of $H_t^{\beta,\varepsilon,T} = ((T+1-t)^\beta - 1)\varphi_\varepsilon(S_t)$.
- `Papers/arxiv_2610_08631/ExponentialMoment.lean` — Section 7 (`\label{lem:7.1}`,
  eqs. (7.1)–(7.3)): $C^2$ Foster–Lyapunov drift inequality and $(\alpha, \beta)$-dependent
  exponential moment and tail bounds for the occupation functional
  $\Xi_t = \int_0^t |X_s|^{2\beta}\,ds$.
- `Papers/arxiv_2610_08631/EntropyDuality.lean` — Section 4 (eqs. (4.1)–(4.7)) and Theorem 3.1(i)
  (eqs. (3.1)–(3.2)): Beneš martingale verification for the Doléans–Dade stochastic exponential
  $Z_t^T$, Girsanov measure $Q^T$, weak entropy duality
  $-\log \mathbb{E}^{\mathbb{P}}[e^{-V_T^H}] \le \mathrm{Ent}(Q^T \mid \mathbb{P}) \le
  C_{\alpha,\beta,\mu} T^{2\beta+1}$, and certainty-equivalent upper bounds.
- `Papers/arxiv_2610_08631/LowerBound.lean` — Sections 8 and 9 (eqs. (8.1)–(8.6), (9.1)–(9.4)):
  exponential moment upper bounds $\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le
  C e^{-b T^{2\beta+1}}$ in both the convex regime $1/2 \le \beta < 1$ and the non-convex regime
  $0 < \beta < 1/2$.
- `Papers/arxiv_2610_08631/MainTheorem.lean` — Sections 3 and 10 (`\label{thm:3.1}`,
  eqs. (3.1)–(3.4) and (10.1)): optimality of the certainty-equivalent growth order
  $C(\mathbb{H}^{\beta,\varepsilon}) = 2\beta + 1$ and instantiation on the canonical glued
  Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`.
- `Papers/arxiv_2610_08631.lean` — Root umbrella importing all submodules above.

## Source & Attribution

- **Title**: *Exponential investors with weakly mean-reverting prices*
- **Author(s)**: Balázs Hoffmann, Miklós Rásonyi
- **Copyright**: Copyright © 2026 Balázs Hoffmann, Miklós Rásonyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08631 (`arXiv:2610.08631v1`); arXiv q-fin.PM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
