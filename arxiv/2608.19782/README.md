# Irrationality Exponent Upper Bound for $\arctan(1/2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yufei Bai, *The irrationality measure of $\arctan\frac{1}{2}$ is at most $8.585166$* (`arXiv:2608.19782v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled text of `main.tex` (`arXiv:2608.19782v1`, Yufei Bai, *The irrationality measure of $\arctan\frac{1}{2}$ is at most $8.585166$*).

### 1. Unscaled $j = 0$ Claim $\Phi_n^{-1} \times A_0 \in \mathbb{Z}$ in Lemma 3 (`main.tex`, lines 248 and 265)

- **Source statement**: Lemma 3 asserts $\Phi_n^{-1} \times A_0 \in \mathbb{Z}$, arguing from $p \mid A_0$ ($p$-adically) for every prime $p \in \mathcal{P}_n$ and the definition $\Phi_n = \prod_{p \in \mathcal{P}_n} p$.
- **Note**: While every prime $p \in \mathcal{P}_n$ divides the reduced numerator of $A_0(n) \in \mathbb{Q}$ (`dvd_num_coeffA_of_mem_primeSet`) and is coprime to its reduced denominator (`coprime_den_coeffA_of_mem_primeSet`), $A_0(n)$ can carry prime factors of $2$ and $17$ in its reduced denominator:
  - At $n = 0$, $\mathcal{P}_0 = \emptyset$, $\Phi_0 = 1$, and $A_0(0) = 1 / 34 \notin \mathbb{Z}$.
  - At $n = 1$, $\mathcal{P}_1 = \emptyset$, $\Phi_1 = 1$, and $A_0(1) = -293248 / 17 \notin \mathbb{Z}$.
- **Compiling Lean counterexamples (`Papers.arxiv_2608_19782.CyclotomicDivisibility`)**:
  - `not_exists_int_inv_phiProd_mul_coeffA_zero_zero`: `¬ ∃ m : ℤ, (m : ℚ) = (phiProd 0 : ℚ)⁻¹ * coeffA 0 0`.
  - `not_exists_int_inv_phiProd_mul_coeffA_zero_one`: `¬ ∃ m : ℤ, (m : ℚ) = (phiProd 1 : ℚ)⁻¹ * coeffA 1 0`.
  - `not_exists_int_seventeen_mul_inv_phiProd_coeffA_zero_zero`: sharpness of $n \ge 1$ for $17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$, showing $17 \Phi_0^{-1} A_0(0) = 1/2 \notin \mathbb{Z}$.
- **Amended theorems (`Papers.arxiv_2608_19782.CyclotomicDivisibility`)**:
  - `exists_int_seventeen_mul_inv_phiProd_coeffA_zero`: for all $n \ge 1$, $17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$.
  - `exists_int_scaled_inv_phiProd_coeffA_zero`: for all $n \ge 0$, $2^{-3n+1} 5^n 17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$.
  - `exists_int_scaled_reducedLcm_coeffA_zero`: for all $n \ge 0$, $2^{-3n+1} 5^n 17^2 L_n A_0(n) \in \mathbb{Z}$, leaving the downstream simple-pole integrality on line 352 unaffected.

### 2. Numerical Rounding in Proposition 2 and the Final Irrationality Exponent (`main.tex`, lines 15, 368, 370, 390, and 391)

- **Source statements**:
  - Proposition 2 (lines 368 and 370) displays $|N_3| = N_3 = 2621725.228\dots$ for $N_3 = |g(y_3)|$ at the positive critical root $y_3 = 740.528203\dots$ of $2y^3 - 1445y^2 - 26588y - 83521 = 0$.
  - Lines 15, 390, and 391 display $\lim_{n \to \infty} \frac{\log b'_n}{n} = 17.664067\dots$ and conclude that the irrationality measure of $\arctan(1/2)$ is at most $1 + \frac{17.664067\dots}{2.328764\dots} = 8.585166\dots$.
- **Note**:
  - Evaluating $g(y_3)$ at $y_3 = 740.5282031116\dots$ yields $N_3 = 2621724.542431\dots < 2621725$, with $\log N_3 = 14.77934288\dots$.
  - Combining $\log N_3$ with $-3\log 2 + \log 5 + 4 - \left(\frac{\pi}{2\sqrt{3}} - \log\frac{3\sqrt{3}}{4}\right)$ gives growth exponent $L_1 = 17.66406364\dots \in (17.6640636, 17.6640637)$ (rather than the displayed $17.664067\dots$) and decay exponent $L_2 = 2.32876418\dots \in (2.3287641, 2.3287642)$, so the exact saddle-point bound evaluates to
    $$1 + \frac{L_1}{L_2} = 8.5851663125\dots \in (8.5851662, 8.5851667).$$
    The preprint displays $8.585166$ by truncating at $6$ decimal places rather than rounding up, so $8.585166 < 1 + L_1 / L_2$.
- **Compiling Lean verification and amended bounds (`Papers.arxiv_2608_19782.SaddlePoints` and `Papers.arxiv_2608_19782.IrrationalityMeasure`)**:
  - `saddleExtremum3_bounds` and `saddleExtremum3_lt_printed`: $(2621724542 / 1000 : \mathbb{R}) < N_3 < 2621724543 / 1000 < 2621725$.
  - `irrationalityExponent_bound_enclosure` and `printed_bound_lt_exact_exponent`: $(8585166 / 1000000 : \mathbb{R}) < 85851662 / 10000000 < 1 + L_1 / L_2 < 85851667 / 10000000$.
  - `irrationalityMeasure_arctan_half_le_exact`: $\mu(\arctan(1/2)) \le 1 + L_1 / L_2$ (exact symbolic bound).
  - `irrationalityMeasure_arctan_half_le`: $\mu(\arctan(1/2)) \le 8.585167$ (sharp $6$-decimal upper bound).

### 3. Formalization Note on Negative Factorial Notation in Lemma 2 (`main.tex`, lines 210–214)

- In the hypergeometric rewrite of $Z(n, m, j)$, the preprint writes $(4n - 2n_1 - 2n_2 - j)!$ in the numerator of the factorial ratio multiplying $(1 + t)^{3n}(1 - t)^{3n - j}$. For admissible indices $(n_1, n_2)$ with $2(n_1 + n_2) + j > 4n$ (for example $n = 12, p = 19, n_1 = 1, n_2 = 24, j = 0$, where $4n - 2(n_1 + n_2) - j = -2$), this integer argument is negative. In `Papers.arxiv_2608_19782.CyclotomicDivisibility.dvd_binomProdTHat_of_mem_primeSet`, this step is formalized directly via the generating series $(1 - X)^{4n - 2(n_1 + n_2) - j}$ in $\mathbb{Z}\llbracket X \rrbracket$ (`PowerSeries.binomialSeries`), which holds uniformly for all integer exponents.

### 4. Domain Guard $n \ge 1$ and Absolute Value in $\log |b'_n|$ (`main.tex`, lines 41, 286, 390)

- **Polynomial degree and Lemma 4 index range ($1 \le n$)**: At $n = 0$, the quotient polynomial is $P_0(x) = 0$ (`quotPoly_zero`), whose mathematical degree is $-\infty$ rather than $4n - 2 = -2$, and the index range $0 \le k \le 4n - 2$ is empty (whereas `4 * 0 - 2 = 0` under truncated natural-number subtraction). Accordingly, `Papers.arxiv_2608_19782.natDegree_quotPoly` (`PartialFractions.lean`) and `Papers.arxiv_2608_19782.exists_gaussianInt_two_zpow_mul_shiftedCoeffB` (`TaylorShift.lean`) explicitly assume `1 ≤ n` (while `shiftedCoeffB_zero_left` gives $B_k(0) = 0$ for all $k$).
- **Absolute value in $\lim_{n \to \infty} \frac{\log |b'_n|}{n}$**: Because $b'_n = 2^{-3n+1} 5^n 17^2 L_n (2 A_0(n))$ alternates sign (for example $b'_1 < 0$ since $A_0(1) = -293248 / 17$), `Papers.arxiv_2608_19782.tendsto_log_abs_scaledApproxCoeffB_div` (`IrrationalityMeasure.lean`) states the logarithmic asymptotic using `Real.log |(scaledApproxCoeffB n : ℝ)|`—matching the absolute-value convention already used in Proposition 2 (`main.tex`, line 368)—rather than relying on `Real.log` totalization on negative reals.

## Source & Attribution

- **Title**: *The irrationality measure of $\arctan\frac{1}{2}$ is at most $8.585166$*
- **Author(s)**: Yufei Bai
- **Copyright**: Copyright © 2026 Yufei Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19782 (`arXiv:2608.19782v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions, identities, lemmas, propositions, and the main irrationality-exponent bound in `main.tex` (`arXiv:2608.19782v1`) are formalized under standard Lean axioms without external axiomatic pillars:

- **Arithmetic & Partial-Fraction Structure**: Centered complex segment test integrals $I_n$, partial-fraction decomposition $R_n(z) = P_n(z) + \sum_{j=0}^{3n} A_j(n)\bigl((17+z)^{-j-1} + (17-z)^{-j-1}\bigr)$ with $P_n \in \mathbb{Z}[X^2]$, Gaussian-integer Leibniz divisibility bounds on $A_j(n)$ (Lemma 1), $p$-adic divisibility $A_j(n) \equiv 0 \pmod{p}$ for primes $p \in \mathcal{P}_n$ dividing $j$ (Lemma 2), and reduced-LCM integrality with $L_n = \mathrm{lcm}(1, \dots, 4n) / \Phi_n$ (Lemma 3).
- **Shifted Taylor Expansion & Linear-Form Integrality**: Taylor expansion of $P_n$ around $-1 - 4i$ with $2$-adic Gaussian-integer divisibility (Lemma 4), reduced-LCM integrality of the polynomial and higher-pole vertical segment integrals (Lemmas 5 and 6), and the integer linear-form representation $2^{-3n+1} 5^n 17^2 L_n (-i I_n) = a'_n + b'_n \arctan(1/2) \in \mathbb{Z} + \mathbb{Z}\arctan(1/2)$ (Proposition 1).
- **Saddle-Point Asymptotics & Irrationality Exponent**: Gauss digamma evaluation $\psi(2/3) - \psi(1/2) = \frac{\pi}{2\sqrt{3}} - \log\frac{3\sqrt{3}}{4}$ and prime-product asymptotic $\frac{1}{n}\log\Phi_n \to \psi(2/3) - \psi(1/2)$ (Lemma 3), steepest-descent contour asymptotics $|I'_n|^{1/n} \to N_2$ and $|b_n|^{1/n} \to N_3$ (Proposition 2), and the resulting upper bound on `TauCeti.irrationalityExponent (Real.arctan (1 / 2))`.
- **Upfront Notes on Source Discrepancies (`## Formalization Notes`)**:
  1. In Lemma 3 (`main.tex`, lines 248 and 265), $A_0(n) \in \mathbb{Q}$ retains denominator factors dividing $34$ ($A_0(0) = 1/34$, $A_0(1) = -293248/17$); we formalize the sharp amended statements $17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$ ($n \ge 1$) and $2^{-3n+1} 5^n 17 \Phi_n^{-1} A_0(n) \in \mathbb{Z}$ ($n \ge 0$).
  2. In Proposition 2 and the final bound (`main.tex`, lines 15, 368, 370, 390, and 391), evaluating the positive saddle extremum gives $N_3 = 2621724.542431\dots < 2621725$ (rather than $2621725.228\dots$), $L_1 = 17.66406364\dots$ (rather than $17.664067\dots$), and $1 + L_1 / L_2 = 8.5851663125\dots \in (8.5851662, 8.5851667)$ rather than its $6$-decimal truncation $8.585166$. We prove both the exact symbolic bound `irrationalityMeasure_arctan_half_le_exact` ($\mu(\arctan(1/2)) \le 1 + L_1 / L_2$) and the sharp $6$-decimal bound `irrationalityMeasure_arctan_half_le` ($\mu(\arctan(1/2)) \le 8.585167$).
  3. Precision guards: $\deg P_n = 4n - 2$ (`natDegree_quotPoly`) and Lemma 4 (`exists_gaussianInt_two_zpow_mul_shiftedCoeffB`) explicitly include `1 ≤ n` (as $P_0 = 0$), and `tendsto_log_abs_scaledApproxCoeffB_div` uses $\log |b'_n|$ since $b'_n$ alternates sign.

## Source-to-Module Mapping

| Source (`main.tex`, `arXiv:2608.19782v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Eq. (1), lines 23–30 ($I_n$ shift) | `PartialFractions.lean` | `origTestIntegral`, `testIntegral`, `origTestIntegral_eq_testIntegral` |
| Eqs. (2)–(3), lines 32–41 ($R(x), P(x), A_j$) | `PartialFractions.lean` | `numPoly`, `denPoly`, `quotPoly`, `coeffA`, `integrandR_eq_partial_fractions` |
| Lemma 1, Eq. (4), lines 43–151 | `PartialFractions.lean` | `exists_int_coeffA_scaled`, `exists_int_seventeen_mul_zpow_coeffA` |
| Eq. (20), lines 152–176 (Laurent & shifted $P$) | `PartialFractions.lean` | `quotPoly_map_rat_eq_shifted_sum`, `quotPoly_eval_eq_shifted_sum` |
| Lemma 2 prime set $\mathcal{P}_n$, lines 178–182 | `PrimeFactorSet.lean` | `primeSet`, `mem_primeSet_iff`, `mem_primeSet_iff_nat` |
| Lemma 2 ($p \mid A_j$), lines 178–235 | `CyclotomicDivisibility.lean` | `binomSumZ`, `binomProdTHat`, `coeffA_eq_sum_binomProdTHat`, `dvd_binomProdTHat_of_mem_primeSet`, `dvd_num_coeffA_of_mem_primeSet` |
| Lemma 3 arithmetic part, Eq. (21), lines 241–266 | `PrimeFactorSet.lean`, `CyclotomicDivisibility.lean` | `phiProd`, `lcmFourN`, `reducedLcm`, `exists_int_seventeen_mul_reducedLcm_coeffA_div`, `exists_int_seventeen_mul_inv_phiProd_coeffA_zero` |
| Lemma 3 asymptotic & digamma, lines 250–252, 267–278 | `PrimeFactorSet.lean` | `digamma_two_thirds_sub_one_half`, `tendsto_log_phiProd_div`, `tendsto_log_lcmFourN_div`, `tendsto_log_reducedLcm_div`, `phiAsympConst_bounds` |
| Lemma 4, Eqs. (22)–(28), lines 280–316 | `TaylorShift.lean` | `shiftBase`, `shiftedCoeffB`, `two_pow_dvd_shiftedCoeffB`, `exists_gaussianInt_two_zpow_mul_shiftedCoeffB` |
| Lemma 5, Eqs. (29)–(30), lines 319–339 | `TaylorShift.lean`, `LinearFormIntegrality.lean` | `exists_gaussianInt_lcmFourN_mul_quotPoly_integral`, `exists_int_seventeen_mul_reducedLcm_mul_quotPoly_integral`, `exists_int_two_zpow_mul_reducedLcm_mul_quotPoly_integral` |
| Lemma 6, lines 343–350 | `IntegralAsymptotics.lean`, `LinearFormIntegrality.lean` | `mul_I_segmentIntegral_higher_poles`, `exists_int_scaled_reducedLcm_mul_higher_poles_integral` |
| Proposition 1, lines 352–364 | `IntegralAsymptotics.lean`, `LinearFormIntegrality.lean` | `segmentIntegral_simple_poles`, `realTestIntegral_eq_ratPartA_add_arctanCoeffB`, `scaledApproxConstA`, `scaledApproxCoeffB`, `exists_int_linear_form_realTestIntegral` |
| Proposition 2 (saddle points & $N_j$), lines 369–383 | `SaddlePoints.lean` | `saddleFunReal`, `saddleFunComplex`, `saddleRoot1`, `saddleRoot2`, `saddleRoot3`, `saddleExtremum1`, `saddleExtremum2`, `saddleExtremum3` |
| Proposition 2 ($\lvert I'_n\rvert^{1/n} \to N_2$), lines 365–367, 381–382 | `IntegralAsymptotics.lean` | `tendsto_abs_realTestIntegral_rpow`, `tendsto_log_abs_realTestIntegral_div` |
| Proposition 2 ($\lvert b_n\rvert^{1/n} \to N_3$), lines 368, 382 | `ResidueAsymptotics.lean` | `coeffA_zero_eq_circle_integral`, `tendsto_abs_arctanCoeffB_rpow`, `tendsto_log_abs_arctanCoeffB_div` |
| Main result ($\mu(\arctan(1/2))$), lines 15, 385–392 | `IrrationalityMeasure.lean` | `approxDenomExponent`, `approxErrorExponent`, `irrationalityExponent_le_of_linear_forms`, `irrationalityMeasure_arctan_half_le_exact`, `irrationalityMeasure_arctan_half_le` |
