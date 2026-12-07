# On the digits of the sum of proper divisors (`arXiv:2607.18981`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the digits of the sum of proper divisors* by Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, and Lola Thompson (`arXiv:2607.18981`, `s_n_digitsarxiv.tex`).

## Scope

All definitions, intermediate lemmas, propositions, theorems, and proofs in the paper (Introduction Theorems 1.1, 1.2, 1.4, 1.5, Conjecture 1.3 / EGPS Conjecture, Definition 1.6, Section 2, Section 3 including the natural-density disproof Proposition 3.6, Section 4, and Appendix A) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

Four compiled-source discrepancies in the preprint (one missing constant in the stated form of Proposition 3.3, and three local proof-step gaps in Theorem 2.2, Lemma 4.3, and Theorem 1.5) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2607_18981` and are re-exported by `Papers/arxiv_2607_18981.lean`:

| Module | Paper Section | Headline Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_18981/Defs.lean` | §1.1, §2, §3, Appendix A | `missingDigitsSet` ($\mathcal{W}_{\mathcal{D}}$), `missingDigitsUpTo`, `suffixDigitsFinset`, `lastKDigits`, `firstKDigits`, `hasAllDigitsInLastK`, `hasAllDigitsInFirstK`, `specialPrimeDivisor` ($\gamma(n)$), `isConvenient`, `oddPrimeOddValCount` ($R(n)$), `modNegOneOddValCount` ($R_q(n)$). |
| `Papers/arxiv_2607_18981/DigitalHits.lean` | §2 (Lemma 2.1 – Lemma 2.4) | `pollack_not_dvd_sigma_bound` (Lemma 2.1), `thm_lastk` & `thm_lastk_density_one` (Theorem 2.2), `erratum_thm_lastk_binary_counterexample`, `lem_n_to_nz` (Lemma 2.3), `lem_digit_count_diff` (Lemma 2.4). |
| `Papers/arxiv_2607_18981/DigitalHitsFirst.lean` | §2 (Theorem 2.5) & §1 (Theorem 1.1) | `thm_firstk` & `thm_firstk_density_one` (Theorem 2.5), `thm_firstlastk` & `thm_firstlastk_joint` (Theorem 1.1). |
| `Papers/arxiv_2607_18981/BenfordLaw.lean` | §3 (Prop. 3.1 – Thm. 3.5) & §1 (Theorem 1.2) | `erratum_prop_gs_const_one_counterexample`, `thm_slogmean` (Theorem 3.5), `thm_benford_logDensity` & `thm_benford_leadingDigits` (Theorem 1.2). |
| `Papers/arxiv_2607_18981/BenfordNaturalDisproof.lean` | §3 Remark & Proposition 3.6 | `prop_not_benford_naturalDensity` (Proposition 3.6), `prop_not_equidistributedModOne_logb_sumProperDivisors`. |
| `Papers/arxiv_2607_18981/EllipsephicLemmas.lean` | §4.1 (Lemmas 4.1 – 4.3) | `lem_smooth_exp_sqrt_log` (Lemma 4.1), `lem_large_prime_sq_dvd` (Lemma 4.2), `lem_dvd_sumProperDivisors_range` (Lemma 4.3), `erratum_lemma3_smooth_bound_counterexample`. |
| `Papers/arxiv_2607_18981/EllipsephicComposite.lean` | §4.2 & §1 (Theorem 1.5) | `erratum_thm_general_exponent_neg`, `thm_ellipsephic_composite` (Theorem 1.5). |
| `Papers/arxiv_2607_18981/BinaryExtension.lean` | Appendix A & §1 (Theorem 1.4) | `oddPrimeOddValCount_le_factorization_sigma_two`, `sum_half_pow_oddPrimeOddValCount_le`, `thm_bcddt_binary` (Appendix A), `thm_bcddt` (Theorem 1.4 for all $g \ge 2$). |

## Shared Library Modules Used

Paper-independent definitions and textbook results are developed in reusable `PaperLib` modules:

- `PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors`: `Nat.sumProperDivisors`, `Nat.ErdosGranvillePomeranceSpiroConjecture` (Conjecture 1.3), `Nat.tendsto_card_rough_div_zero`, and `Nat.exists_card_not_dvd_sigma_le`.
- `PaperLib.NumberTheory.Equidistribution.LogarithmicDensity`: `Nat.HasLogarithmicDensity` (Definition 1.6) and its basic API.
- `PaperLib.NumberTheory.Equidistribution.LogarithmicWeyl`: `Real.IsLogEquidistributedModOne`, `Real.IsLogBenfordSeq`, Proposition 3.1 (`Real.isLogBenfordSeq_iff_isLogEquidistributedModOne_logb`), Theorem 3.2 (`Real.isLogEquidistributedModOne_iff_tendsto_stdExp_int`), and `Nat.leadingDigits_eq_iff_mantissa_mem`.
- `PaperLib.NumberTheory.Pretentious.LogarithmicMeanSquare` & `PaperLib.NumberTheory.Pretentious.LogarithmicBound`: Proposition 3.3 (`Pretentious.exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq`, `Pretentious.tendsto_log_inv_mul_sum_Icc_div_zero`, and sharpness witness `Pretentious.lt_log_inv_mul_norm_sum_Icc_div_one`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled preprint source `s_n_digitsarxiv.tex` (`arXiv:2607.18981`: Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, and Lola Thompson, *On the digits of the sum of proper divisors*, 2026), together with Lean 4 counterexamples and the adjusted formulations used in the formalization. All main theorems of the paper (Theorems 1.1, 1.2, 1.4, 1.5, 2.2, 2.5, 3.5, Proposition 3.6, and Lemmas 2.1, 2.3, 2.4, 4.1, 4.2, 4.3) hold as stated.

### 1. Missing multiplicative constant in Proposition 3.3 (, lines 435–438)

- **Printed statement**: For every multiplicative function $f$ with $|f(n)| \le 1$,
  $$\frac{1}{\log x}\left|\sum_{n \le x} \frac{f(n)}{n}\right| \le \exp\!\left(-\frac{1}{2} \sum_{\substack{q \le x \\ q\text{ prime}}} \frac{1 - \Re(f(q))}{q}\right).$$
- **Note**: The inequality omits a universal multiplicative constant $C > 0$ (i.e. $\ll$ rather than $\le$). For the constant multiplicative function $f \equiv 1$, the right-hand side equals $1$, whereas $\frac{1}{\log x} \sum_{n \le x} \frac{1}{n} > 1$ for every $x > 1$ since $\sum_{n=1}^{\lfloor x \rfloor} \frac{1}{n} \ge \log(\lfloor x \rfloor + 1) > \log x$.
- **Lean counterexample**: `Pretentious.lt_log_inv_mul_norm_sum_Icc_div_one` in `PaperLib/NumberTheory/Pretentious/LogarithmicBound.lean`, re-exported as `Papers.arxiv_2607_18981.erratum_prop_gs_const_one_counterexample` in `Papers/arxiv_2607_18981/BenfordLaw.lean`.
- **Formalization**: Formalized with an explicit existential absolute constant $C > 0$ for all $x \ge 2$ in `Pretentious.exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq`, which yields the same vanishing logarithmic mean conclusion (`Pretentious.tendsto_log_inv_mul_sum_Icc_div_zero`) needed in the proof of Theorem 3.5.

### 2. Reduction for $g = 2$ in the proof of Theorem 2.2 (, line 268)

- **Printed proof step**: The proof remarks that the case $g = 2$ reduces to Appendix A because the statement "boils down to showing that the number of $n \le x$ for which all digits of $s(n)$ are $1$ is $o(x)$."
- **Note**: Missing a binary digit among the *last* $k$ digits of $s(n)$ also occurs whenever the last $k$ binary digits of $s(n)$ are all $0$ (e.g. $2^k \mid s(n)$), even though $s(n)$ contains the digit $1$ in higher positions. For instance, at $n = 12$ and $k = 4$, $s(12) = 16 = (10000)_2$ misses the digit $1$ among its last $4$ binary digits, yet $16 \notin \mathcal{W}_{\{1\}}$.
- **Lean counterexample**: `Papers.arxiv_2607_18981.erratum_thm_lastk_binary_counterexample` in `Papers/arxiv_2607_18981/DigitalHits.lean`.
- **Formalization**: Theorem 2.2 holds verbatim for $g = 2$ as well as $g \ge 3$ by applying the same congruence argument modulo $g^k$ uniformly for all $g \ge 2$ (covering both trailing-zero residues and trailing-one residues via `suffixDigitsFinset g ((Finset.range g).erase a) k`).

### 3. Smooth-number error absorption in the proof of Lemma 4.3 (, line 732)

- **Printed proof step**: After bounding the $y^2$-smooth contribution to $\{x^\alpha < m \le X : q \mid s(m)\}$ by $\Psi(X, y^2) \ll X \exp(-\frac{\log X}{4\sqrt{\log x}}) \le X y^{-\alpha/4}$, the proof absorbs this term into the target upper bound $O\!\left(\frac{\tau(q)}{\varphi(q)} X \log X\right)$.
- **Note**: When $q$ is close to $y$, the factor $\frac{\tau(q)}{\varphi(q)} \log X$ can be much smaller than $y^{-\alpha/4}$. For example, taking $\alpha = 1/2$, $\beta = 1/16$, $X = x^{1/2}$, and $q = 2^{8m} = y$, we have $\frac{\tau(q)}{\varphi(q)} X \log X \asymp m^3 X / y$, which is strictly smaller than $X y^{-1/8}$ for every fixed constant $C$ and every threshold $X_0$ (with $x \ge \max(X_0, 10)$).
- **Lean counterexample**: `Papers.arxiv_2607_18981.erratum_lemma3_smooth_bound_counterexample` in `Papers/arxiv_2607_18981/EllipsephicLemmas.lean` (quantifying over arbitrary `C X₀ : ℝ` with `X₀ ≤ x`).
- **Formalization**: Lemma 4.3 holds as stated by applying Rankin's smooth-number bound directly to $\Psi(X, y^2)$ (using the sharper saving $\Psi(X, y^2) \ll X / y^2$ for $X \ge x^\alpha$), which is always $O(X / q) \ll \frac{\tau(q)}{\varphi(q)} X \log X$ since $q \le y < y^2$.

### 4. Small-gcd summation and exponent in the proof of Theorem 1.5 (, lines 862–869)

- **Printed proof step**: In bounding the large-$m$, small-gcd ($d = \gcd(s(m), g^k) \le y_1$) contribution for $g \ge 3$, line 863 introduces an extraneous factor $1/y$ (bounding $\sum_{m, d} \frac{x}{m} \frac{d}{g^k}$ by $\frac{x y_1^2 \log(x/y)}{g^k y} \ll x / y^{1/2}$) and line 868 sums over $b \in \mathcal{W}_{\mathcal{D}}(g^k)$ to obtain $x / y^{1/2 - \log(g-1)/\log g}$.
- **Note**: For every base $g \ge 3$, $\frac{\log(g - 1)}{\log g} \ge \frac{\log 2}{\log 3} > \frac{1}{2}$, so the exponent $\frac{1}{2} - \frac{\log(g - 1)}{\log g}$ is strictly negative and $x / y^{1/2 - \log(g-1)/\log g}$ grows faster than $x$ rather than decaying as $x \exp(-c \sqrt{\log x})$.
- **Lean counterexample**: `Papers.arxiv_2607_18981.erratum_thm_general_exponent_neg` in `Papers/arxiv_2607_18981/EllipsephicComposite.lean`.
- **Formalization**: Theorem 1.5 holds as stated by keeping $d = \gcd(s(m), g^k)$ fixed for each $m$ (without summing over $d$) and retaining $1 / g^k$ directly against $\#\mathcal{W}_{\mathcal{D}}(g^k) = (g - 1)^k$: this yields the factor $((g - 1) / g)^k \ll y^{-\delta_g}$ with $\delta_g = 1 - \frac{\log(g - 1)}{\log g} > 0$, and choosing $\beta \le \frac{\delta_g}{4 r}$ so that $y_1 = y^{2 r \beta} \le y^{\delta_g / 2}$ gives an overall bound of $O(x (\log x + 1) y^{-\delta_g / 2}) \ll x \exp(-c \sqrt{\log x})$.

## Source & Attribution

- **Title**: *On the digits of the sum of proper divisors*
- **Author(s)**: Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson
- **Copyright**: Copyright © 2026 Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18981 (`arXiv:2607.18981v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
