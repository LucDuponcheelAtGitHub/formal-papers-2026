# From a Windowed Square Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet $L$-Values (`arXiv:2607.15304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Peter Bevelacqua, *"From a Windowed Square Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet $L$-Values"* (`arXiv:2607.15304v1`, `math.GM`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

The paper windows a delayed $1$-periodic zero-mean square wave $s(t - d)$ by an exponentially tapered signum function $\mathrm{sgn}(a, t)$ ($a > 0$) and evaluates the total integral $\int_{-\infty}^{\infty} p(a, d, t)\,dt$ in two independent ways:

1. **Frequency domain**: expanding $s(t - d)$ in symmetric Fourier partial sums $s_N(t - d)$, applying dominated convergence via uniform boundedness of $s_N$, and integrating termwise against the Fourier transform $\mathrm{SGN}(a, f) = \frac{-4\pi i f}{a^2 + 4\pi^2 f^2}$ yields at $f = 0$ an absolutely convergent series over odd integers.
2. **Time domain**: folding the negative half-line onto $(0, \infty)$ via oddness of $s$, periodizing onto $[0, 1]$, and integrating piecewise for $0 \le d \le 1/2$ yields $\frac{2}{a}\frac{\sinh(a(1 - 4d)/4)}{\cosh(a/4)}$.

Equating the two evaluations and extending to all $z \in \mathbb{R}$ establishes the two-parameter odd-integer cosine identity (Theorem 1), from which the paper deduces the partial-fraction expansion of $\tanh z$ (Corollary 2), the Fourier series of $E_1(2d)$ and the Basel sum $\zeta(2) = \pi^2/6$ (Corollary 3), and an inductive integral ladder in $d$ yielding $\beta(3)$, Dirichlet $L$-values at $s = 3$ modulo $6$ and $8$ (Corollaries 4–6), $\zeta(4) = \pi^4/90$ (Corollary 7), and $\zeta(2k)$ for every $k \ge 1$ in terms of rational polynomials $Q_{2k-1}(0)$ (Theorem 8).

## Main Declarations & Paper Correspondence

All Lean declarations live in `namespace Papers.arxiv_2607_15304`.

| Paper reference (`main.tex`) | Lean declaration(s) | Summary |
|:--- |:--- |:--- |
| Eq. (1) | `squareWave`, `squareWave_add_one`, `squareWave_of_mem_Ico_half`, `squareWave_of_mem_Ico_one` | $1$-periodic square wave $s(t) \in \{+1, -1\}$ |
| Eq. (2) | `decayingSignum`, `decayingSignum_of_nonneg`, `decayingSignum_of_neg` | Decaying signum window $\mathrm{sgn}(a, t)$ |
| Product $p(a, d, t)$ | `windowedSquareWave`, `integrable_windowedSquareWave` | Delayed product $p(a, d, t) = s(t - d)\mathrm{sgn}(a, t)$ and $L^1$ integrability |
| Eq. (3) | `squareWaveFourierCoeff`, `squareWaveFourierCoeff_odd`, `squareWaveFourierCoeff_even` | Fourier coefficients $s_n$ of $s(t)$ |
| Eqs. (4), (5) | `decayingSignumFourier`, `integral_decayingSignum_mul_exp` | Fourier transform $\mathrm{SGN}(a, f) = \frac{-4\pi i f}{a^2 + 4\pi^2 f^2}$ |
| Eqs. (6), (8) | `squareWavePartialSum`, `tendsto_squareWavePartialSum_of_not_half_int`, `norm_squareWavePartialSum_le` | Pointwise convergence away from $\frac{1}{2}\mathbb{Z}$ and uniform bound $\|s_N(t)\| \le 8$ |
| Eqs. (7), (9)–(11) | `tendsto_freq_sum_integral_windowedSquareWave` | Frequency-domain symmetric partial-sum limit at $f = 0$ |
| Eqs. (12)–(20) | `integral_windowedSquareWave_eq_Ioi`, `integral_windowedSquareWave_eq_period_integral`, `integral_period_squareWave_shift`, `integral_windowedSquareWave_time` | Half-line folding, periodization, piecewise integration, and closed-form time-domain total integral |
| Theorem 1 (Eq. (22)); Eq. (21) | `hasSum_main_cosine_identity`, `main_cosine_identity` | $\frac{8z}{\pi^2}\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2 + 4z^2/\pi^2} = \frac{\sinh(z(1 - 4d))}{\cosh z}$ for $0 \le d \le 1/2$, $z \in \mathbb{R}$ |
| Corollary 2 | `hasSum_tanh_partial_fraction`, `tanh_partial_fraction` | Mittag-Leffler expansion $\tanh z = \frac{8z}{\pi^2}\sum_{n=0}^{\infty}\frac{1}{(2n+1)^2 + 4z^2/\pi^2}$ |
| Corollary 3; Eqs. (23)–(25) | `hasSum_cosine_sq_series`, `cosine_sq_series`, `euler_poly_one_fourier`, `hasSum_odd_sq_recip`, `hasSum_basel`, `basel_sum` | $\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2} = \frac{\pi^2}{8}(1 - 4d)$, $E_1(2d)$ expansion, and $\zeta(2) = \frac{\pi^2}{6}$ |
| Corollary 4; Eqs. (26)–(28) | `hasSum_sine_param_series`, `sine_param_series` | Integrated sine series $\sum_{n=0}^{\infty}\frac{\sin(2\pi(2n+1)d)}{(2n+1)((2n+1)^2 + 4z^2/\pi^2)} = \frac{\pi^3}{8z^2}\frac{\sinh(z(1-2d))\sinh(2zd)}{\cosh z}$ |
| Corollary 5; Eq. (29) | `hasSum_sine_cube_series`, `sine_cube_series` | $\sum_{n=0}^{\infty}\frac{\sin(2\pi(2n+1)d)}{(2n+1)^3} = \frac{\pi^3(d - 2d^2)}{4}$ |
| Corollary 6 | `hasSum_dirichlet_beta_three_series`, `dirichletBeta_three_re`, `oddCharMod6`, `hasSum_dirichlet_L_mod6_three`, `dirichlet_L_mod6_three`, `oddCharMod8`, `hasSum_dirichlet_L_mod8_three`, `dirichlet_L_mod8_three` | $\beta(3) = \frac{\pi^3}{32}$, $L(3, \chi_{6,\mathrm{odd}}) = \frac{\pi^3}{18\sqrt{3}}$, and $L(3, \chi_{8,\mathrm{odd}}) = \frac{3\pi^3}{64\sqrt{2}}$ |
| Corollary 7; Eqs. (30)–(32) | `hasSum_cosine_fourth_series`, `cosine_fourth_series`, `hasSum_odd_fourth_recip`, `hasSum_zeta_four_series`, `zeta_four_sum` | $\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^4} = \pi^4(\frac{1}{96} - \frac{d^2}{4} + \frac{d^3}{3})$ and $\zeta(4) = \frac{\pi^4}{90}$ |
| Theorem 8 (Eqs. (33)–(36)); Eqs. (37)–(40) | `ladderPoly`, `ladderPoly_one`, `aeval_ladderPoly_two_mul`, `aeval_ladderPoly_two_mul_add_one`, `ladderPoly_natDegree_le`, `hasSum_ladder_cosine_series`, `hasSum_ladder_sine_series`, `hasSum_odd_even_pow_recip`, `hasSum_zeta_two_mul_nat_eq_ladderPoly`, `riemannZeta_two_mul_nat_eq_ladderPoly` | Recursive rational polynomials $Q_m \in \mathbb{Q}[X]$ of degree $\le m$ and $\zeta(2k) = \frac{(2\pi)^{2k} Q_{2k-1}(0)}{2^{2k} - 1}$ for all $k \ge 1$ |
| Section 4 Remark | `no_delay_all_sine_one` | Nonexistence of $d \in \mathbb{R}$ with $\sin(2\pi(2n+1)d) = 1$ for all $n \in \mathbb{N}$ |

## Module Structure

- `Papers/arxiv_2607_15304.lean`: root barrel module re-exporting the formalization.
- `Papers/arxiv_2607_15304/WindowedSquareWave.lean`: definitions and frequency-domain Fourier analysis of $s(t)$, $\mathrm{sgn}(a, t)$, and $p(a, d, t)$.
- `Papers/arxiv_2607_15304/MainIdentity.lean`: time-domain integral evaluation, Theorem 1, Corollary 2 ($\tanh z$), Corollary 3 ($E_1(2d)$ and $\zeta(2)$).
- `Papers/arxiv_2607_15304/IntegralLadder.lean`: Corollaries 4–7 ($\beta(3)$, Dirichlet $L$-values at $s = 3$, $\zeta(4)$), Theorem 8 ($\zeta(2k)$ polynomial ladder), and the Section 4 remark.

## Formalization Notes

None.

All mathematical statements, definitions, and derivations in Peter Bevelacqua, *"From a Windowed Square Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet $L$-Values"* (`arXiv:2607.15304v1`, `main.tex`), formalize faithfully without modification. (Standard Lean representation choices—such as indexing positive odd integers by $2n + 1$ for $n \in \mathbb{N}$ and specifying $s(t) \in \{+1, -1\}$ pointwise at half-integer jump points $t \in \frac{1}{2}\mathbb{Z}$, a Lebesgue null set where the symmetric Fourier partial sums converge to the midpoint $0$—leave every integral and series identity unchanged.)

## Source & Attribution

- **Title**: *From a Windowed Square Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet $L$-Values*
- **Author**: Peter Bevelacqua
- **arXiv Identifier**: `arXiv:2607.15304v1` (<https://arxiv.org/abs/2607.15304>)
- **Original Copyright & License**: Copyright © 2026 the author(s), licensed under **CC BY 4.0** (<https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications & Non-Endorsement**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2607.15304v1` into Lean 4. No endorsement by the original author is implied.
