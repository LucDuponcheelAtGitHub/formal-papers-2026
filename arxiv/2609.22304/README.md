# Formalization of *On series involving $\binom{4k}{k}^{-1}$* (`arXiv:2609.22304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Roman Le Lan, *On series involving $\binom{4k}{k}^{-1}$*, `arXiv:2609.22304v1` (September 2026, https://arxiv.org/abs/2609.22304).

All numbered lemmas and proved main theorems of `arXiv:2609.22304v1` — **Lemma 1**, **Lemma 2**, **Lemma 3**, **Theorem 1**, and **Theorem 2** — hold verbatim as stated and are proved under standard Lean axioms. Below we record six minor statement and display discrepancies in background definitions, intermediate steps, and quoted formulas in `main.tex` (`arXiv:2609.22304v1`), together with their Lean counterexample witnesses and amended statements in `namespace Papers.arxiv_2609_22304`.

---

### 1. Section 1, Equation (1.1) (`main.tex` line 37): Linear vs. Quadratic Numerator in Au's Series

- **Compiled source (`arXiv:2609.22304v1`, Section 1, `main.tex` lines 36–39)**:
  $$\sum_{k=1}^\infty \frac{(35k - 29k + 6)3^k}{k(3k-1)(3k-2)\binom{4k}{k}} = \pi\sqrt{3}.$$
- **Explanation**: When recalling Au's evaluation (K. C. Au, *J. Symbolic Comput.* **130** (2025), Article 102421) as an instance of the quadratic family $\sum_{k=1}^\infty \frac{ak^2 + bk + c}{k(3k-1)(3k-2)m^k\binom{4k}{k}}$, Equation (1.1) prints `35k - 29k + 6` in place of the quadratic numerator $35k^2 - 29k + 6$. With the printed linear numerator $35k - 29k + 6$, the series still converges, and since $35k^2 - 29k + 6 \ge 35k - 29k + 6$ for every $k \ge 1$ with strict inequality at $k = 2$ (contributing a positive difference of $9/16$), its sum is strictly smaller than $\pi\sqrt{3}$.
- **Lean counterexample (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.summable_literal_au_series`
  - `Papers.arxiv_2609_22304.literal_au_series_ne_pi_mul_sqrt_three`
- **Amended statement (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.au_series_hasSum`
  - `Papers.arxiv_2609_22304.au_series_tsum`
  - `Papers.arxiv_2609_22304.au_series_hasSum_nat`
  - `Papers.arxiv_2609_22304.au_series_tsum_nat`

---

### 2. Section 1, Equation (1.2) (`main.tex` line 42): Cubic vs. Quadratic Numerator in Sun's $\log 2$ Series

- **Compiled source (`arXiv:2609.22304v1`, Section 1, `main.tex` lines 41–44)**:
  $$\sum_{k=1}^\infty \frac{415k^3 - 343k + 62}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}} = -3\log 2.$$
- **Explanation**: When recalling Sun's identity (Z.-W. Sun, *Acta Math. Sin. (Engl. Ser.)* **42** (2026)), Equation (1.2) prints `415k^3 - 343k + 62` in place of the quadratic numerator $415k^2 - 343k + 62$ (cf. $P(X) = 415X^2 - 343X + 62$ in Section 5, line 250). With the printed cubic numerator $415k^3 - 343k + 62$, the alternating series converges absolutely to a value strictly greater than $-3\log 2$ (differing primarily by the $k = 2$ discrepancy $83/3584$, which dominates the remaining alternating tail).
- **Lean counterexample (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.summable_literal_sun_cubic_series`
  - `Papers.arxiv_2609_22304.literal_sun_cubic_series_ne_neg_three_mul_log_two`
- **Amended statement (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.sun_log_two_series_hasSum`
  - `Papers.arxiv_2609_22304.sun_log_two_series_tsum`
  - `Papers.arxiv_2609_22304.sun_log_two_series_hasSum_nat`
  - `Papers.arxiv_2609_22304.sun_log_two_series_tsum_nat`

---

### 3. Section 1 (`main.tex` lines 54–55): Convergence Domain of the Clausen Trigonometric Series

- **Compiled source (`arXiv:2609.22304v1`, Section 1, `main.tex` lines 54–55)**:
  States that $\mathrm{Cl}_2$ is defined on $\mathbb{C}$ by $\mathrm{Cl}_2(z) = \sum_{k=1}^\infty \frac{\sin(kz)}{k^2}$.
- **Explanation**: The Fourier sine series $\sum_{k=1}^\infty \sin(kz)/k^2$ converges for all real arguments $z \in \mathbb{R}$ (including $z = \pi/3$ and $z = 2\pi/3$, the only evaluations used in the paper), whereas for any complex argument with $\mathrm{Im}\,z \ne 0$ the numerator grows exponentially and the series diverges. At $z = i \in \mathbb{C}$, $|\sin(ki)| = \sinh k$, so the general term does not tend to $0$.
- **Lean counterexample (`Papers/arxiv_2609_22304/Preliminaries.lean`)**:
  - `Papers.arxiv_2609_22304.not_summable_clausenTwo_I`
- **Amended real-axis convergence statements (`Papers/arxiv_2609_22304/Preliminaries.lean`)**:
  - `Papers.arxiv_2609_22304.hasSum_clausenTwo_ofReal`
  - `Papers.arxiv_2609_22304.summable_clausenTwo_ofReal`
  - `Papers.arxiv_2609_22304.clausenTwo_ofReal`

---

### 4. Section 3, Remark (`main.tex` line 184): Constant Term in $u^2 + v^2$

- **Compiled source (`arXiv:2609.22304v1`, Section 3, Remark, `main.tex` line 184)**:
  Writes $u^2 + v^2 = 9X^4 - 9X^3 + 2$ when describing the polynomial ansatz behind Equation (3.2) (`main.tex` line 177).
- **Explanation**: For the polynomials $u(x) = 3x^2 - \frac{3}{2}x - \frac{1}{2}$ and $v(x) = \frac{\sqrt{3}}{2}(x - 1)$ defined on line 174, one has $u(x)^2 + v(x)^2 = 9x^4 - 9x^3 + 1$ (matching the denominator $9x^4 - 9x^3 + 1$ actually used in Equations (3.1) and (3.2)), rather than $9x^4 - 9x^3 + 2$ (as witnessed at $x = 0$, where $u(0)^2 + v(0)^2 = 1 \ne 2$).
- **Lean counterexample (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.section_three_u_sq_add_v_sq_ne_add_two`
- **Amended statement (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.section_three_u_sq_add_v_sq`

---

### 5. Section 4, Intermediate Display (`main.tex` line 233): Sign in $S_1 - S_2$ Before Equation (4.2)

- **Compiled source (`arXiv:2609.22304v1`, Section 4, `main.tex` line 233)**:
  Prints
  $$S_1 - S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$$
  immediately before Equation (4.2) (`main.tex` line 236), which writes $S_1 + S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$.
- **Explanation**: Combining $-\frac{4}{27}(S_1 + S_2) = \int_0^1 \frac{\log(1-t)}{3t^2 - 6t + 4}\,dt$ (line 231) with Lemma 3 gives the expression for $S_1 + S_2$ stated on line 236. Because every summand of $S_2$ has negative numerator $-25k + 12 < 0$ and positive denominator for $k \ge 1$, one has $S_2 < 0$, so $S_1 - S_2$ is strictly larger than $S_1 + S_2$ and does not equal $\frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$.
- **Lean counterexample (`Papers/arxiv_2609_22304/HarmonicSeries.lean`)**:
  - `Papers.arxiv_2609_22304.harmonicSeriesS2_lt_zero`
  - `Papers.arxiv_2609_22304.harmonicSeriesS1_sub_harmonicSeriesS2_ne`
- **Amended statement (`Papers/arxiv_2609_22304/HarmonicSeries.lean`)**:
  - `Papers.arxiv_2609_22304.harmonicSeriesS1_add_harmonicSeriesS2`

---

### 6. Section 5, Conjecture 1 (`main.tex` lines 249–252): Omitted Harmonic Factor $H_{4k-1} - H_{k-1}$ in Sun's Quoted Conjecture

- **Compiled source (`arXiv:2609.22304v1`, Section 5, Conjecture 1, `main.tex` lines 249–252)**:
  For $P(X) = 415X^2 - 343X + 62$ and $Q(X) = 581X^2 - 229X - 6$, displays
  $$\sum_{k=1}^\infty \frac{P(k) - Q(k)/(4k)}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}} = -\frac{\pi^2}{4}.$$
- **Explanation**: When quoting Equation (4.25) of Z.-W. Sun (*Acta Math. Sin. (Engl. Ser.)* **42** (2026)), the display omits the harmonic weight $H_{4k-1} - H_{k-1}$ multiplying $P(k)$. Without $H_{4k-1} - H_{k-1}$, the rational series converges absolutely to approximately $-0.7311$ (provably bounded below by $-1329/896 > -9/4 > -\pi^2/4 \approx -2.4674$) and therefore does not equal $-\pi^2/4$. Sun's harmonic-weighted open conjecture
  $$\sum_{k=1}^\infty \frac{P(k)(H_{4k-1} - H_{k-1}) - Q(k)/(4k)}{k(3k-1)(3k-2)(-8)^k\binom{4k}{k}} = -\frac{\pi^2}{4}$$
  is formalized as a `Prop` predicate, together with a proof under standard Lean axioms that the harmonic-weighted series converges.
- **Lean counterexample (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.summable_literal_concluding_series`
  - `Papers.arxiv_2609_22304.literal_concluding_series_ne_neg_pi_sq_div_four`
- **Formalized open conjecture `Prop` and convergence (`Papers/arxiv_2609_22304/RationalSeries.lean`)**:
  - `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture`
  - `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture_def`
  - `Papers.arxiv_2609_22304.summable_sun_pi_sq_series`
  - `Papers.arxiv_2609_22304.sunPiSqSeriesConjecture_iff_tsum_eq`

## Source & Attribution

- **Title**: *On series involving $\binom{4k}{k}^{-1}$*
- **Author(s)**: Roman Le Lan
- **Copyright**: Copyright © 2026 Roman Le Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22304 (`arXiv:2609.22304v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2609.22304v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every numbered lemma and proved theorem of the paper — Lemmas 1, 2, and 3, Theorem 1, and Theorem 2 — together with the motivating series identities of Au and Sun recalled in Sections 1 and 5, is proved under standard Lean axioms in both `HasSum` (establishing series convergence) and `tsum` (`∑'`) form, as both `0`-shifted and `1`-indexed `ℕ` series. Sun's open conjecture quoted in Section 5 (`Conjecture 1`) remains open in the paper and is formalized as a `Prop` predicate (`sunPiSqSeriesConjecture`), with series summability proved in `summable_sun_pi_sq_series`. All paper-specific declarations reside inside `namespace Papers.arxiv_2609_22304`.

## Section-to-Module Mapping

| Paper Section | Source Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 52–71) & Section 2 (lines 74–152) | Euler Beta integral representation (Equation (1.3)); quadratic polynomial basis (Lemma 1); Beta-binomial and harmonic partial-derivative transformation (Lemma 2, Equation (2.1)); Clausen function $\mathrm{Cl}_2$, character $\chi_{-3}$, Gieseking's constant $K = L(2, \chi_{-3})$, and logarithmic rational integral (Lemma 3, Equation (2.2), proved via Equations (2.3)–(2.5)) | `Papers/arxiv_2609_22304/Preliminaries.lean` | `quadBasisOne`, `quadBasisTwo`, `quadBasisThree`, `linearIndependent_quadBasis`, `exists_quadratic_decomposition`, `existsUnique_quadratic_decomposition`, `quad_decomp_thirteen`, `quad_decomp_ninety_five`, `one_div_mul_choose_eq_beta`, `hasDerivAt_beta_left`, `harmonic_sub_div_mul_choose_eq_neg_deriv_beta_left`, `deriv_beta_right_eq_integral`, `clausenTwo`, `clausenTwo_ofReal`, `hasSum_clausenTwo_ofReal`, `summable_clausenTwo_ofReal`, `not_summable_clausenTwo_I`, `chiNegThree`, `giesekingLValue`, `lFunction_chiNegThree_two`, `giesekingLValue_eq_tsum`, `giesekingLValue_eq_multipleClausen`, `integral_log_one_sub_div_quadratic` |
| Section 1 (lines 35–50), Section 3 (lines 154–197) & Section 5 (lines 247–253) | General Beta-integral reduction on $\lvert z \rvert < 256 / 27$; Theorem 1 (Section 1) and its Section 3 proof via Equations (3.1)–(3.2); Beta-integral proofs of Au's identity (Equation (1.1)) and Sun's $\log 2$ identity (Equation (1.2)); Section 5 open conjecture (Conjecture 1) | `Papers/arxiv_2609_22304/RationalSeries.lean` | `cube_mul_one_sub_le`, `hasSum_quadratic_pow_div_choose_four_mul`, `section_three_u_sq_add_v_sq`, `section_three_u_sq_add_v_sq_ne_add_two`, `hasDerivAt_arctan_section_three`, `integral_neg_three_sq_add_six_sub_two_div`, `hasSum_nine_pow_series`, `tsum_nine_pow_series`, `hasSum_nine_pow_series_nat`, `tsum_nine_pow_series_nat`, `au_series_hasSum`, `au_series_tsum`, `au_series_hasSum_nat`, `au_series_tsum_nat`, `summable_literal_au_series`, `literal_au_series_ne_pi_mul_sqrt_three`, `sun_log_two_series_hasSum`, `sun_log_two_series_tsum`, `sun_log_two_series_hasSum_nat`, `sun_log_two_series_tsum_nat`, `summable_literal_sun_cubic_series`, `literal_sun_cubic_series_ne_neg_three_mul_log_two`, `sunPiSqSeriesConjecture`, `summable_sun_pi_sq_series`, `sunPiSqSeriesConjecture_iff_tsum_eq`, `summable_literal_concluding_series`, `literal_concluding_series_ne_neg_pi_sq_div_four` |
| Section 1 (lines 58–64) & Section 4 (lines 199–246) | Theorem 2 (Section 1) and its Section 4 proof: parametric Beta-derivative series exchange, Equation (4.1) splitting $S = \frac{8}{9}(S_1 + S_2)$, harmonic sub-series $S_1, S_2, S_3, S_4$, relation $5S_3 - 7S_4 = S_2$, quartic factorization $9X^4 - 9X^3 + 8 = (3X^2 + 3X + 2)(3X^2 - 6X + 4)$, and evaluation of $S_1 + S_2$ in Equation (4.2) | `Papers/arxiv_2609_22304/HarmonicSeries.lean` | `harmonicSeriesPoly`, `harmonicSeriesPoly_eq_quadBasis`, `hasSum_z_pow_mul_deriv_beta_three_mul`, `five_mul_harmonicSeriesS3_sub_seven_mul_harmonicSeriesS4`, `harmonic_poly_quartic_factor_poly`, `harmonic_poly_quartic_factor`, `harmonicSeriesS1_add_harmonicSeriesS2`, `harmonicSeriesS2_lt_zero`, `harmonicSeriesS1_sub_harmonicSeriesS2_ne`, `hasSum_harmonic_binomial_series`, `tsum_harmonic_binomial_series`, `hasSum_ninety_five_harmonic_series`, `tsum_ninety_five_harmonic_series`, `hasSum_harmonic_binomial_series_nat`, `tsum_harmonic_binomial_series_nat` |
| Umbrella | Re-exports all paper modules | `Papers/arxiv_2609_22304.lean` | — |

## Source Notes & Formalization Notes

All numbered lemmas and proved main theorems (Lemmas 1–3, Theorem 1, and Theorem 2) hold verbatim as stated in `arXiv:2609.22304v1`. Six minor statement and display discrepancies in background definitions, intermediate steps, and quoted displays are documented with Lean counterexample witnesses and amended statements in `## Formalization Notes`:

1. **Section 1, Equation (1.1) (`main.tex` line 37)**: prints `35k - 29k + 6` for Au's quadratic numerator $35k^2 - 29k + 6$ (counterexample: `summable_literal_au_series`, `literal_au_series_ne_pi_mul_sqrt_three`; amended identity: `au_series_hasSum`, `au_series_tsum`, `au_series_hasSum_nat`, `au_series_tsum_nat`).
2. **Section 1, Equation (1.2) (`main.tex` line 42)**: prints `415k^3 - 343k + 62` for Sun's quadratic numerator $415k^2 - 343k + 62$ (counterexample: `summable_literal_sun_cubic_series`, `literal_sun_cubic_series_ne_neg_three_mul_log_two`; amended identity: `sun_log_two_series_hasSum`, `sun_log_two_series_tsum`, `sun_log_two_series_hasSum_nat`, `sun_log_two_series_tsum_nat`).
3. **Section 1 (`main.tex` lines 54–55)**: states that $\mathrm{Cl}_2$ is defined on $\mathbb{C}$ by $\sum_{k=1}^\infty \sin(kz)/k^2$, whereas the trigonometric series converges on $\mathbb{R}$ and diverges for $\mathrm{Im}\,z \ne 0$ (counterexample at $z = i$: `not_summable_clausenTwo_I`; real convergence: `hasSum_clausenTwo_ofReal`, `summable_clausenTwo_ofReal`, `clausenTwo_ofReal`).
4. **Section 3, Remark (`main.tex` line 184)**: writes $u^2 + v^2 = 9X^4 - 9X^3 + 2$ for the denominator $9X^4 - 9X^3 + 1$ of Equation (3.2) (counterexample: `section_three_u_sq_add_v_sq_ne_add_two`; true identity: `section_three_u_sq_add_v_sq`).
5. **Section 4, intermediate display (`main.tex` line 233)**: prints $S_1 - S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$ immediately before Equation (4.2) (`main.tex` line 236), which gives $S_1 + S_2 = \frac{3\pi\sqrt{3}}{8}\log 3 + \frac{135}{32}K$ (counterexample: `harmonicSeriesS2_lt_zero`, `harmonicSeriesS1_sub_harmonicSeriesS2_ne`; true identity: `harmonicSeriesS1_add_harmonicSeriesS2`).
6. **Section 5, Conjecture 1 (`main.tex` lines 249–252)**: omits the harmonic factor $H_{4k-1} - H_{k-1}$ multiplying $P(k) = 415k^2 - 343k + 62$ when quoting Sun's open conjecture (4.25) (counterexample for the unweighted series: `summable_literal_concluding_series`, `literal_concluding_series_ne_neg_pi_sq_div_four`; Sun's intended open conjecture `Prop`: `sunPiSqSeriesConjecture`).
