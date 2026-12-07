# On the Euler Transform and the Floor Function (`arXiv:2609.25190`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert Frontczak**, *On the Euler transform and the floor function* (`arXiv:2609.25190`). Every theorem, proposition, corollary, remark identity, and generating-function proof step in the compiled paper is formalized inside `namespace Papers.arxiv_2609_25190` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

Source paper: Robert Frontczak, *On the Euler transform and the floor function*, `arXiv:2609.25190v1` (compiled file `arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, dated 2026-09-21).

Below we record minor statement and intermediate-display discrepancies encountered while formalizing the compiled manuscript under standard Lean axioms, together with the corresponding compiling counterexamples and amended statements in `namespace Papers.arxiv_2609_25190`.

---

### 1. Boundary Convergence Hypothesis in Corollary 2 (Equation (6), lines 187–192)

- **Compiled statement** (`arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, lines 187–192):
  > If $f(1)$, $f(-1)$ and $f'(1)$ exist, then
  > $$\sum_{k=1}^{\infty} \lfloor k/2 \rfloor a_k = \frac{1}{2}\left(f'(1) - \sum_{n=0}^{\infty} a_{2n+1}\right).$$

- **Analysis**: In the proof (lines 194–209), setting $t = 1$ after applying Theorem 1 (Equation (5)) and interchanging summation order requires termwise convergence of the power-series evaluations at $z = \pm 1$ and of the differentiated series $\sum_{n=1}^{\infty} n a_n$ at $z = 1$, rather than mere analytic continuation of $f$ to $\pm 1$ (or conditional partial-sum convergence of $\sum a_n$ and $\sum (-1)^n a_n$).

- **Counterexample (`erratum_cor2_counterexample` in `EulerTransform.lean`)**: Take
  $$a_0 = 0, \qquad a_{2m} = \frac{(-1)^m}{m}\quad (m \ge 1), \qquad a_{2m+1} = 0,$$
  with generating function $f(z) = -\log(1 + z^2)$ on $\{z \in \mathbb{C} : \mathrm{Re}(1 + z^2) > 0\} \supseteq \{0, 1, -1\}$. Here $f$ is holomorphic on a domain containing $0$, $1$, and $-1$, $\sum_{n=0}^{\infty} a_n z^n = f(z)$ for $|z| < 1$, the partial sums of $\sum_{n=0}^{\infty} a_n$ and $\sum_{n=0}^{\infty} (-1)^n a_n$ converge to $f(1) = f(-1) = -\ln 2$, $f'(1) = -1$ exists, and $\sum_{n=0}^{\infty} a_{2n+1} = 0$. However, for $k = 2m \ge 2$ one has $\lfloor k/2 \rfloor a_k = (-1)^m$, so $\sum_{k=1}^{\infty} \lfloor k/2 \rfloor a_k$ diverges both unconditionally (`¬ Summable`) and in partial sums.

- **Amended statements (`EulerTransform.lean`)**:
  - `floorEulerSum_limit_hasSum` / `floorEulerSum_limit_real_hasSum` (and `tsum` forms `floorEulerSum_limit_tsum` / `floorEulerSum_limit_real_tsum`): assuming unconditional convergence (`HasSum`) of $\sum_{n=0}^{\infty} a_n = f_1$, $\sum_{n=0}^{\infty} (-1)^n a_n = f_{-1}$, and $\sum_{n=0}^{\infty} n a_n = df_1$, the odd subseries $\sum_{n=0}^{\infty} a_{2n+1}$ converges to $(f_1 - f_{-1})/2$ and $\sum_{k=0}^{\infty} \lfloor k/2 \rfloor a_k = (df_1 - \sum_{n=0}^{\infty} a_{2n+1})/2$.
  - `floorEulerSum_limit_of_radius_gt_one`: when $f$ is holomorphic on a disc $|z| < R$ with $R > 1$ (covering every infinite-series application in Sections 2, 3.2, and 3.3 except Equation (7), where $\sum n / n^m = \zeta(m-1)$ converges directly for $m \ge 3$), all three series hypotheses hold automatically.
  - `floorEulerSum_limit_of_summable_mul_nat`: on the unit disc $|z| < 1$, summability of $\sum_{n=0}^{\infty} n a_n$ suffices (covering Equation (7) for $m \ge 3$).

---

### 2. Sign in the Diagonal Series of Remark 3 (Section 2, Equation (8), lines 228–233)

- **Compiled statement** (`arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, lines 229–233):
  > The series in Equation (7) is known. It appeared recently in [Somu et al., Corollary 1], stated there in the equivalent form
  > $$\sum_{n=1}^{\infty}\left(\frac{1}{n^m} + \frac{1}{(n+2)^m} + \frac{1}{(n+4)^m} + \cdots\right) = \frac{1}{2}\left(\zeta(m-1) - \frac{2^m - 1}{2^m}\zeta(m)\right).$$

- **Analysis**: Grouping $k = n + 2j$ ($n \ge 1$, $j \ge 0$) counts each positive integer $k$ with multiplicity $\lceil k/2 \rceil = \lfloor (k+1)/2 \rfloor = \lfloor k/2 \rfloor + \mathbf{1}_{k\text{ odd}}$, rather than $\lfloor k/2 \rfloor$. Adding the odd-integer series $\sum_{r=0}^{\infty} (2r+1)^{-m} = (1 - 2^{-m})\zeta(m)$ to Equation (7) flips the sign of the second term from $-$ to $+$. (Equation (7) itself on line 223 and its $m = 3$ evaluation on line 226 hold as written.)

- **Counterexample and repair (`EulerTransform.lean`)**:
  - `erratum_gap_remark_counterexample`: proves at $m = 3$ that $\sum_{n=1}^{\infty}\sum_{j=0}^{\infty} (n + 2j)^{-3} \ne \frac{1}{2}\left(\zeta(2) - \frac{7}{8}\zeta(3)\right)$.
  - `tsum_gap_diagonal_series`: proves for all $m \ge 3$ that
    $$\sum_{n=1}^{\infty}\sum_{j=0}^{\infty} \frac{1}{(n + 2j)^m} = \frac{1}{2}\left(\zeta(m-1) + (1 - 2^{-m})\zeta(m)\right).$$

---

### 3. Intermediate Lower Summation Index in Proof of Corollary 7 (Section 3.1, lines 416–417)

- **Compiled display** (`arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, lines 416–417):
  In the proof of the third displayed equation of Corollary 7 (Equation (15), line 411), setting $\mu = -1$ and $\lambda = 1$ in Equation (11) is written as
  $$\sum_{k=0}^{n}\binom{n}{k}\left\lfloor\frac{k}{2}\right\rfloor (-1)^k H_k = \frac{1}{4}\left(2^n H_n + H_{n-1} - 2H_{n-2}\right) - \sum_{k=1}^{n-1} 2^{k-2} H_{n-1-k}.$$

- **Analysis**: In Equation (11), the $k = 0$ term of $-\frac{\mu}{4}\sum_{k=0}^{n-1}((\lambda+\mu)^k - (\lambda-\mu)^k)\lambda^{n-1-k} H_{n-1-k}$ vanishes because $0^0 - 2^0 = 1 - 1 = 0$, whereas $-2^{0-2} H_{n-1} = -\frac{1}{4} H_{n-1}$ was absorbed into $+\frac{1}{4} H_{n-1}$ inside the leading parenthesis, requiring the subtracted sum to begin at $k = 0$ rather than $k = 1$. Notably, the next proof step (line 419) applies the $k = 0$ convolution $\sum_{k=0}^{n-1} 2^{k-2} H_{n-1-k}$, so the third displayed equation of Corollary 7 (Equation (15), line 411) holds without modification for all $n \ge 2$.

- **Counterexample and repair (`HarmonicSums.lean`)**:
  - `erratum_harmonic_cor_proof_step`: proves that at $n = 2$, the left-hand side equals $3/2$ while the literal $k = 1$ right-hand display evaluates to $7/4 \ne 3/2$, and establishes the repaired intermediate identity with $\sum_{k=0}^{n-1} 2^{k-2} H_{n-1-k}$ for all $n \ge 2$.
  - `sum_floor_choose_neg_one_pow_harmonic`: proves the third displayed equation of Corollary 7 (Equation (15), line 411) as written for all $n \ge 2$.

---

### 4. Principal Square-Root Branch Cut in Proposition 12 (Equation (21), Section 3.2, lines 509–516 & 534–535)

- **Compiled statement** (`arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, lines 509–516):
  Line 509 introduces a real or complex parameter $p$ with $|p| \ge 2$, and Proposition 12 (lines 511–516) states
  $$\sum_{k=0}^{\infty}\binom{2k}{k}\left\lfloor\frac{k}{2}\right\rfloor 2^{-2k} p^{-k} = \frac{1}{4}\left(\frac{1}{p}\left(\frac{p}{p-1}\right)^{3/2} + \frac{(\sqrt{p-1} - \sqrt{p+1})\sqrt{p}}{\sqrt{(p-1)(p+1)}}\right),$$
  specializing to $p = 2$ (Equation (22), line 519) and $p = -2$ (Equation (23), line 523).

- **Analysis**: In the proof (lines 534–535), $\sqrt{\frac{p}{p+1}} - \sqrt{\frac{p}{p-1}}$ is rewritten as $\frac{(\sqrt{p-1} - \sqrt{p+1})\sqrt{p}}{\sqrt{(p-1)(p+1)}}$. Under the standard principal complex square root, $\sqrt{p-1}\sqrt{p+1} = \sqrt{(p-1)(p+1)}$ holds for real $p > 1$, but fails on the negative real axis $p < -1$: at $p = -2$ ($|p| = 2$), $\sqrt{-3} = i\sqrt{3}$, $\sqrt{-1} = i$, $\sqrt{-2} = i\sqrt{2}$, and $\sqrt{(-3)(-1)} = \sqrt{3}$, so the factored radical term changes sign. (Both numerical evaluations at $p = 2$ on line 519 and at $p = -2$ on line 523 hold as stated in the paper, since line 523 was computed from the unsplit fractional powers.)

- **Counterexample and amended statements (`CentralBinomial.lean`)**:
  - `erratum_p_series_neg_two`: proves at $p = -2 \in \mathbb{C}$ ($|p| = 2 \ge 2$) that the series converges to $\frac{1}{2\sqrt{2}} - \frac{\sqrt{2}}{3\sqrt{3}}$, whereas the literal principal-branch radical formula evaluates to $\frac{\sqrt{2}}{6\sqrt{3}} - \frac{1}{2\sqrt{2}} \ne \frac{1}{2\sqrt{2}} - \frac{\sqrt{2}}{3\sqrt{3}}$.
  - `hasSum_floor_centralBinom_p_series_real` / `tsum_floor_centralBinom_p_series_real`: proves the paper's exact radical formula for all real $p > 1$.
  - `hasSum_floor_centralBinom_p_series_complex` / `hasSum_floor_centralBinom_p_series_complex_of_two_le` / `tsum_floor_centralBinom_p_series_complex`: proves the unsplit principal-power closed form
    $$\frac{1}{4}\left(\frac{1}{p}\left(\frac{p}{p-1}\right)^{3/2} + \left(\frac{p}{p+1}\right)^{1/2} - \left(\frac{p}{p-1}\right)^{1/2}\right)$$
    for all $p \in \mathbb{C}$ with $|p| > 1$ (and in particular $|p| \ge 2$), from which both `tsum_floor_centralBinom_eight_pow` ($p = 2$, Equation (22), line 519) and `tsum_floor_centralBinom_alt_eight_pow` ($p = -2$, Equation (23), line 523) are derived.

---

### 5. Lower Summation Index in Proof of Proposition 13 (Section 3.3, line 593)

- **Compiled display** (`arxiv_RF_On_the_Euler_transform_and_the_floor_function_20260921.tex`, line 593):
  In the proof of Equation (25) (Proposition 13), the odd-argument zeta generating series is written as
  $$\sum_{n=2}^{\infty} \zeta(2n+1) z^{2n} = -\frac{1}{2}\left(\psi(1+z) + \psi(1-z)\right) - \gamma, \qquad |z| < 1.$$

- **Analysis**: Extracting the odd-degree terms from Equation (26) ($\sum_{m=2}^{\infty} \zeta(m) z^m = -z(\psi(1-z) + \gamma)$) and dividing by $z$ yields $\sum_{n=1}^{\infty} \zeta(2n+1) z^{2n} = -\frac{1}{2}(\psi(1+z) + \psi(1-z)) - \gamma$, starting at $n = 1$ rather than $n = 2$. Starting at $n = 2$ omits the leading term $\zeta(3) z^2$. Notably, line 599 immediately applies the $n = 1$ version to evaluate $\frac{1}{4}\sum_{n=1}^{\infty} \zeta(2n+1)/2^{4n} = -\frac{1}{2} + \frac{3}{4}\ln 2$, so Proposition 13's identity Equation (25) (line 559) holds as written.

- **Counterexample and repair (`ZetaSeries.lean`)**:
  - `erratum_odd_zeta_gf_lower_index`: proves at $z = 1/2$ ($|z| < 1$) that the series starting at $n = 2$ differs from $-\frac{1}{2}(\psi(3/2) + \psi(1/2)) - \gamma$ (by $\zeta(3)/4 > 0$).
  - `hasSum_riemannZeta_odd_mul_pow_real`: proves the repaired generating series starting at $n = 1$ for all $|x| < 1$, which yields `tsum_floor_zeta_div_four_pow` (Equation (25)).

## Source & Attribution

- **Title**: *On the Euler transform and the floor function*
- **Author(s)**: Robert Frontczak
- **Copyright**: Copyright © 2026 Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25190 (`arXiv:2609.25190v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Umbrella module: [`Papers/arxiv_2609_25190.lean`](Papers/arxiv_2609_25190/)

- [`Papers/arxiv_2609_25190/EulerTransform.lean`](Papers/arxiv_2609_25190/EulerTransform.lean) — **Sections 1–2 (Motivation & Main Results)**:
  - Floor-weighted binomial sum `floorEulerSum` ($S_n(\mu, \lambda, a)$) over commutative rings, with real and complex $\lfloor k/2 \rfloor$ bridges (`floorEulerSum_eq_floor_real`, `floorEulerSum_eq_floor_complex`).
  - Classical Euler transformation (`eulerTransform_hasSum`, `eulerTransform_one_one_hasSum`, `eulerTransform_subst_hasSum`) and the partial-sum / `HasSum` Euler series relation Equation (2) (`tendsto_euler_series_rel`, `euler_series_rel_hasSum`).
  - Constant-sequence evaluation Equation (9) (`four_mul_floorEulerSum_const`, `floorEulerSum_const`) and inner sum (`floorEulerSum_inv_one`).
  - Theorem 1 (Equations (4)–(5)): `floorEulerSum_hasSum`, `floorEulerSum_hasSum_of_differentiableOn`, `floorEulerSum_hasSum_of_analyticAt`, `floorEulerSum_one_one_hasSum`, `floorEulerSum_real_hasSum`.
  - Amended Corollary 2 (Equation (6)) and analytic-disc / summable-derivative bridges (`floorEulerSum_limit_hasSum`, `floorEulerSum_limit_real_hasSum`, `floorEulerSum_limit_of_radius_gt_one`, `floorEulerSum_limit_of_summable_mul_nat`), plus counterexample `erratum_cor2_counterexample`.
  - Polylogarithm-zeta application Equation (7) ($m \ge 3$) and $m = 3$ specialization (`polylog_one_eq_riemannZeta`, `hasSum_floor_div_pow_eq_zeta`, `tsum_floor_div_pow_eq_zeta`, `hasSum_floor_div_cube`, `tsum_floor_div_cube`), plus repaired diagonal series for Remark 3 (`tsum_gap_diagonal_series`) and counterexample `erratum_gap_remark_counterexample`.
- [`Papers/arxiv_2609_25190/HarmonicSums.lean`](Papers/arxiv_2609_25190/HarmonicSums.lean) — **Section 3.1 (Applications Involving Harmonic Numbers)**:
  - Integral representation $H_n = \int_0^1 \frac{1 - x^n}{1 - x}\,dx$ (`harmonic_eq_integral`), ordinary generating function Equation (10) (`hasSum_harmonic_mul_pow_complex`, `hasSum_harmonic_mul_pow_real`), and prefix sum (`sum_range_harmonic`).
  - Proposition 5 (Equation (11)): convolution-form parametric identity (`bin_fl_har`, `bin_fl_har_real`).
  - Boyadzhiev logarithmic series (`boyadzhiev_log_div_hasSum`) and Proposition 6 (Equation (12)) in unconditional polynomial form (`bin_fl_har2_poly`) and quotient form for $\lambda + \mu \ne 0$ (`bin_fl_har2`).
  - Corollary 7 (Equations (13)–(15)) at $\mu = \pm 1, \lambda = 1$ (`sum_floor_choose_harmonic_eq_conv`, `sum_floor_choose_harmonic_eq_series`, `sum_floor_choose_neg_one_pow_harmonic`), Remark 8 classical Boyadzhiev comparison identities (`sum_choose_harmonic`, `sum_choose_neg_one_pow_harmonic`), and Corollary 9 (Equation (16)) alternating/odd harmonic evaluation at $\mu = 2, \lambda = -1$ (`altHarmonic`, `harmonic_add_altHarmonic`, `sum_floor_choose_alt_two_pow_harmonic`).
- [`Papers/arxiv_2609_25190/CentralBinomial.lean`](Papers/arxiv_2609_25190/CentralBinomial.lean) — **Section 3.2 (Applications Involving Central Binomial Coefficients)**:
  - Central binomial generating function Equation (17) on $|z| < 1/4$ (`hasSum_centralBinom_mul_pow_real`, `hasSum_centralBinom_mul_pow_complex`).
  - Proposition 10 (Equation (18): `bin_fl_cbc`, `bin_fl_cbc_real`) and Corollary 11 (Equations (19)–(20)) at $\lambda = \pm 4\mu$ (`sum_floor_choose_centralBinom_div_four_pow`, `sum_floor_choose_centralBinom_alt_div_four_pow`).
  - Proposition 12 (Equations (21)–(23)) in real radical form for $p > 1$ (`hasSum_floor_centralBinom_p_series_real`, `tsum_floor_centralBinom_p_series_real`), unsplit principal-power complex form on $\|p\| > 1$ (`hasSum_floor_centralBinom_p_series_complex`, `hasSum_floor_centralBinom_p_series_complex_of_two_le`), specializations at $p = 2$ (`tsum_floor_centralBinom_eight_pow`) and $p = -2$ (`tsum_floor_centralBinom_alt_eight_pow`), and principal-branch counterexample `erratum_p_series_neg_two`.
- [`Papers/arxiv_2609_25190/ZetaSeries.lean`](Papers/arxiv_2609_25190/ZetaSeries.lean) — **Section 3.3 (Series Involving the Zeta Function)**:
  - Catalan constant `catalanConstant` (`hasSum_catalanConstant`), digamma functional equation Equation (27) (`digamma_one_add_complex`, `digamma_one_add_real`), digamma values at `1/4`, `1/2`, `3/4`, `5/4`, `3/2`, `7/4`, Kölbig's trigamma evaluation (`polygamma_one_three_fourths`, `polygamma_one_one_fourth`), and `Gamma_three_fourths_div_five_fourths`.
  - Digamma and log-Gamma zeta generating series Equations (26) and (30), odd-zeta series (`hasSum_riemannZeta_mul_pow_complex`, `hasSum_riemannZeta_mul_pow_real`, `hasSum_riemannZeta_odd_mul_pow_real`, `hasSum_riemannZeta_div_mul_pow_real`, `hasSum_riemannZeta_odd_div_mul_pow_real`), shifted $(\zeta(n) - 1)$ series on $|z| < 2$ (`hasSum_riemannZeta_sub_one_mul_pow_real`, `hasSum_riemannZeta_sub_one_div_mul_pow_real`, `hasSum_riemannZeta_odd_sub_one`), and lower-index counterexample `erratum_odd_zeta_gf_lower_index`.
  - Propositions 13–16 (Equations (24)–(25), (28)–(29), and (31)–(36)) in both `HasSum` and `tsum` forms (`tsum_floor_zeta_div_two_pow`, `tsum_floor_zeta_div_four_pow`, `tsum_floor_zeta_div_mul_two_pow`, `tsum_floor_zeta_div_mul_four_pow`, `tsum_floor_zeta_sub_one`, `tsum_floor_zeta_sub_one_div`, `tsum_floor_zeta_sub_one_div_two_pow`, `tsum_floor_zeta_sub_one_div_four_pow`, `tsum_floor_alt_zeta_div_two_pow`, `tsum_floor_odd_zeta_div_four_pow`, `tsum_nat_odd_zeta_div_four_pow`).
