# Asymptotics of the d'Arcais Numbers at Small $k$

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main theorems, corollaries, and lemmas in Shannon Starr, *"Asymptotics of the d'Arcais Numbers at Small $k$"* (`arXiv:2601.18599` / `arXiv:2601.18599v4`, `dArcaisSmall.tex`) hold as stated. During formalization we noted two minor sign typos in intermediate displayed equations, neither of which affects the paper's main conclusions:

### 1. Logarithmic Sign in the Modular Relation for $F(t)$ (Section 3, p. 5, lines 436–438)

- **Source location**: `dArcaisSmall.tex`, Section 3 (*Heuristics from the circle method*), lines 436–438 (`arXiv:2601.18599` / `arXiv:2601.18599v4`).
- **Note**: For $t > 0$ and $F(t) = -\ln((e^{-t}; e^{-t})_\infty)$, line 438 displays
  $$F(t) = \frac{\zeta(2)}{t} - \frac{\ln(t)}{2} + \frac{\ln(2\pi)}{2} - \frac{t}{24} + F\!\left(\frac{4\pi^2}{t}\right)$$
  (preceded on line 436 by $\eta(\tau) = e^{\pi i\tau/2}\exp(-F(-2\pi i\tau))$ in place of $e^{\pi i\tau/12}\exp(-F(-2\pi i\tau))$ from line 226). From Dedekind's modular inversion $\eta(-1/\tau) = \sqrt{-i\tau}\,\eta(\tau)$ at $\tau = it/(2\pi)$, one has $(e^{-t}; e^{-t})_\infty^{-1} = \sqrt{t/(2\pi)}\,e^{\pi^2/(6t) - t/24}(e^{-4\pi^2/t}; e^{-4\pi^2/t})_\infty^{-1}$, so taking logarithms gives $+\frac{\ln(t)}{2} - \frac{\ln(2\pi)}{2}$ rather than $-\frac{\ln(t)}{2} + \frac{\ln(2\pi)}{2}$. Because $\zeta(2)/t$ dominates $|\ln t|$ as $t \to 0^+$, the leading-order asymptotics used in Section 3 are unaffected.
- **Lean counterexample**: `Papers.arxiv_2601_18599.circleMethodF_ne_source_modular_display_one` in `Papers/arxiv_2601_18599/GeneratingFunctions.lean` verifies at $t = 1 > 0$ that $F(1) \ne \frac{\zeta(2)}{1} - \frac{\ln 1}{2} + \frac{\ln(2\pi)}{2} - \frac{1}{24} + F(4\pi^2)$ (the two sides differ by $\ln(2\pi) \ne 0$).
- **Formalized statement**: `Papers.arxiv_2601_18599.circleMethodF_modular_eq` in `Papers/arxiv_2601_18599/GeneratingFunctions.lean` proves for all $t > 0$ that
  $$F(t) = \frac{\zeta(2)}{t} + \frac{\ln(t)}{2} - \frac{\ln(2\pi)}{2} - \frac{t}{24} + F\!\left(\frac{4\pi^2}{t}\right).$$

### 2. Exponent Sign in the Intermediate Zeta Bound (Appendix C, p. 9, lines 836–838)

- **Source location**: `dArcaisSmall.tex`, Appendix C (*A calculus formula*), lines 836–838 (`arXiv:2601.18599` / `arXiv:2601.18599v4`).
- **Note**: For integers $k \ge 3$, lines 836–838 write
  $$\ln\!\left(\frac{\zeta(2k+2)\zeta(2k-2)}{(\zeta(2k))^2} \cdot \frac{(\zeta(2k-1))^2}{\zeta(2k-3)\zeta(2k+1)}\right) \ge -\sum_p \sum_{r=1}^\infty \frac{p^{-(2k-3)r}}{r} = -\ln\!\big(\zeta(2k+3)\big),$$
  with $2k + 3$ in place of $2k - 3$ inside $\zeta(\cdot)$ on the right-hand side. Since $\sum_p \sum_{r=1}^\infty p^{-sr}/r = \ln\zeta(s)$ for $s > 1$, the double sum equals $-\ln(\zeta(2k - 3))$, which is the expression immediately bounded on line 842 and inverted on line 846.
- **Lean counterexamples**: At $k = 3$ (the first integer in $\{3, 4, \dots\}$), `Papers.arxiv_2601_18599.neg_tsum_primes_three_ne_neg_log_realZeta_nine` and `Papers.arxiv_2601_18599.log_zetaCrossRatio_three_lt_neg_log_realZeta_nine` in `Papers/arxiv_2601_18599/CalculusBounds.lean` verify both $-\sum_p \sum_{r=1}^\infty p^{-3r}/r \ne -\ln(\zeta(9))$ and $\ln(\mathrm{zetaCrossRatio}(3)) < -\ln(\zeta(9))$.
- **Amended statements**: `Papers.arxiv_2601_18599.tsum_primes_rpow_two_mul_sub_three` and `Papers.arxiv_2601_18599.neg_log_realZeta_lt_log_zetaCrossRatio` in `Papers/arxiv_2601_18599/CalculusBounds.lean` establish $-\sum_p \sum_{r=1}^\infty p^{-(2k-3)r}/r = -\ln(\zeta(2k - 3))$ and the strict lower bound $\ln(\mathrm{zetaCrossRatio}(k)) > -\ln(\zeta(2k - 3))$ for every integer $k \ge 3$.

## Source & Attribution

- **Title**: *Asymptotics of the d'Arcais Numbers at Small $k$*
- **Author(s)**: Shannon Starr
- **Copyright**: Copyright © 2026 Shannon Starr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18599 (`arXiv:2601.18599`, `arXiv:2601.18599v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the mathematical definitions, lemmas, theorems, corollaries, and exact analytic identities of Shannon Starr's preprint *"Asymptotics of the d'Arcais Numbers at Small $k$"* (`arXiv:2601.18599` / `arXiv:2601.18599v4`). No external megatheorems or unproved conjecture hypotheses are used.

- **Combinatorial definitions and Bell-transform structure**: The generalized numbers $A(\ell, n, k)$ (`dArcaisGen`) and two-dimensional d'Arcais numbers $A(2, n, k)$ (`dArcais`) are defined directly as cardinalities of commuting permutation tuples in $\mathrm{Perm}(\mathrm{Fin}\,n)$ partitioning $\mathrm{Fin}\,n$ into $k$ joint orbits. The single-orbit formula $A(2, n, 1) = (n - 1)!\,\sigma_1(n)$, the Bell-transform expansion of $A(2, n, k)$ and $\alpha(n, k) = k!\,A(2, n, k)/n!$, and the additive convolution recurrence for $\alpha(n, k)$ are proved from first principles.
- **Generating functions and circle-method identities**: The infinite $q$-Pochhammer generating series for $\alpha(n, 1)$ and the two-variable exponential generating function $\sum_{n=0}^\infty \sum_{k=0}^n \frac{A(2, n, k)}{n!} x^k z^n = ((z; z)_\infty)^{-x}$ ($|z| < 1$) are formalized alongside every exact analytic identity in Section 3's circle-method discussion (Cauchy integral representation, Dedekind-eta modular transformation of $F(t)$, major-arc Fourier–Laplace integral, and Ramanujan's trigonometric-sum Dirichlet series). As in the source preprint, the heuristic major-arc ansatz of Section 3 serves only as informal motivation for the formulas proved rigorously in Section 4 and Appendices A–C.
- **Weighted divisor convolutions and small-$k$ asymptotics**: The weighted negative-exponent divisor-sum convolution asymptotic formula $S_{-r,-s}^{(a,b)}(n) \sim \frac{\Gamma(a+1)\Gamma(b+1)}{\Gamma(a+b+2)} \frac{\zeta(r+1)\zeta(s+1)}{\zeta(r+s+2)} \sigma_{-r-s-1}^{(a+b+1)}(n)$ ($a, b \ge 0$, $r, s \ge 1$), Ramanujan's unweighted specialization $S_{r,s}(n)$, and the fixed-$k$ asymptotic equivalence $\alpha(n, k) \sim \frac{(\zeta(2))^k \sigma_{2k-1}(n)}{\Gamma(k)\zeta(2k)n^k}$ ($k \ge 2$) are proved unconditionally.
- **Limit inferior formulas and the Heim–Neuhauser conjecture**: Combining the Euler-product prime factorization and primorial-power / factorial saturation sequences (Appendix B) with the prime-power logarithmic series and midpoint-convexity bounds for $\zeta(2k - 3)$ (Appendix C), the formalization establishes the exact $\liminf_{n \to \infty}$ values for the adjacent ratios of $\alpha(n, k)$ and $A(2, n, k)$, proving that the Heim–Neuhauser log-concavity inequality fails infinitely often at $k = 2$ and holds strictly for every fixed $k \ge 3$ and all sufficiently large $n$.

All paper-specific declarations reside in `namespace Papers.arxiv_2601_18599` and are exported via `Papers/arxiv_2601_18599.lean`.

## Section-to-Module Mapping

| Source section (`dArcaisSmall.tex`) | Lean 4 module | Principal formalized results |
|:--- |:--- |:--- |
| Section 1 (combinatorial array & Bell transform), Section 2 ($\alpha(n,k)$), Appendix A (recurrence) | `Papers/arxiv_2601_18599/DArcaisNumbers.lean` | `IsCommutingTuple`, `orbitCount`, `dArcaisGen`, `dArcais`, `alpha`, `dArcais_one`, `alpha_eq_bell_sum`, `dArcais_cast_eq_bell_sum`, `alpha_succ_eq_sum`, `alpha_pos`, `dArcais_pos` |
| Abstract, Section 1 ($q$-Pochhammer series), Section 3 (circle-method identities) | `Papers/arxiv_2601_18599/GeneratingFunctions.lean` | `hasSum_alpha_one_mul_pow`, `hasSum_dArcais_two_var`, `tsum_dArcais_two_var_eq_exp_neg_tsum_log`, `circleMethodF`, `alpha_eq_exp_mul_cauchy_integral`, `circleMethodF_modular_eq`, `integral_majorArc_kernel`, `hasSum_ramanujanSum_div_pow_two_mul` |
| Section 2 (Theorem 2.1, Ramanujan specialization), Section 4 (progression Beta bound, coprime double zeta series, main proof) | `Papers/arxiv_2601_18599/DivisorConvolution.lean` | `realSigma`, `weightedSigma`, `divisorConv`, `unweightedDivisorConv`, `realBeta`, `realZeta`, `isBigO_sum_Icc_modEq_rpow_sub_realBeta`, `tsum_coprime_rpow_neg_mul`, `isEquivalent_divisorConv`, `isEquivalent_unweightedDivisorConv` |
| Section 2 (Corollary 2.2), Appendix A (induction step), Appendix B (divisor functions) | `Papers/arxiv_2601_18599/AlphaAsymptotics.lean` | `beta`, `isEquivalent_alpha_beta`, `isEquivalent_alpha`, `isEquivalent_dArcais_ratio`, `divisorRatio`, `isEquivalent_alpha_sq_div`, `divisorRatio_eq_mul_factors`, `zetaRatio_lt_divisorRatio`, `liminf_divisorRatio`, `liminf_divisorRatio_two` |
| Appendix C (calculus formula) | `Papers/arxiv_2601_18599/CalculusBounds.lean` | `zetaCrossRatio`, `alphaLiminfConst`, `log_zetaCrossRatio_eq_neg_tsum`, `neg_log_realZeta_lt_log_zetaCrossRatio`, `realZeta_two_mul_sub_three_le`, `div_lt_zetaCrossRatio`, `one_lt_alphaLiminfConst` |
| Abstract, Section 1, Section 2 (Corollary 2.4), Appendix B (Remark B.2) | `Papers/arxiv_2601_18599/LogConcavity.lean` | `liminf_alpha_sq_div_two`, `liminf_alpha_sq_div`, `one_lt_liminf_alpha_sq_div`, `dArcais_sq_div_eq_mul_alpha_sq_div`, `liminf_dArcais_sq_div_two`, `frequently_dArcais_two_not_logConcave_div`, `liminf_dArcais_sq_div`, `eventually_dArcais_strict_logConcave_div`, `eventually_dArcais_logConcave_div` |
