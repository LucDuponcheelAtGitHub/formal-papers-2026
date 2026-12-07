# On Wagstaff Primes in the $k$-Lucas Number Sequence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor discrepancies were identified while formalizing the compiled source
`Wagstaff_k-Lucas_numbers.tex` (`arXiv:2602.20387v1`). None
affects the truth of the main result (Theorem 1.1).

### 1. Missing sign $(-1)^{k+1}$ in Lemma 2.1 (ii)

- **Source location:** Section 2.2, Lemma 2.1 (cited as Lemma 2.8 in Gómez–Gómez–Luca, 2020),
  item (ii) (`Wagstaff_k-Lucas_numbers.tex`, line 191, `arXiv:2602.20387v1`);
  used in the proof of Lemma 3.1 (lines 324–328).
- **Discrepancy:** The source states $N_{\mathbb{K}/\mathbb{Q}}(2\alpha - 1) = 2^{k+1} - 3$ for
  $\mathbb{K} = \mathbb{Q}(\alpha)$, omitting the alternating sign $(-1)^{k+1}$. For even $k$,
  the norm is negative rather than positive. (Taking absolute values in lines 324–328 preserves
  the contradiction establishing $\Gamma_1 \ne 0$.)
- **Lean counterexample:**
  `Papers.arxiv_2602_20387.norm_two_mul_dominantRoot_two_sub_one_ne`
  (`Papers/arxiv_2602_20387/NormAndHeight.lean`), which proves at $k = 2$ (where
  $\alpha = (1 + \sqrt{5}) / 2$ and $2\alpha - 1 = \sqrt{5}$) that
  $N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(2\alpha - 1) = -5 \ne 2^{2+1} - 3 = 5$.
- **Amended statement:**
  `Papers.arxiv_2602_20387.norm_two_mul_dominantRoot_sub_one` proves
  $N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(2\alpha - 1) = (-1)^{k+1}(2^{k+1} - 3)$ for all $k \ge 2$,
  `abs_norm_prod_lt_one` proves $|N((2\alpha - 1) f_k(\alpha))| < 1$ for $k \ge 3$ (with
  $|N(\cdot)| = 1$ at $k = 2$ in `norm_prod_pos_and_le_one`), and `gammaOne_ne_zero` in
  `MatveevBound.lean` uses absolute values of norms to establish $\Gamma_1 \ne 0$ for all $k \ge 2$.

### 2. Strict inequality at $x = 0$ in Eq. (3.5)

- **Source location:** Section 3.2.2, Eq. (3.5)
  (`Wagstaff_k-Lucas_numbers.tex`, lines 405–410, `arXiv:2602.20387v1`).
- **Discrepancy:** The source states that if $x \in \mathbb{R}$ satisfies $|x| < 1 / 2$, then
  $|\log(1 + x)| < \frac{3}{2}|x|$. At $x = 0$, both sides equal $0$, so the strict inequality
  requires $x \ne 0$ (which holds in the paper's application at line 426 where $x = \Gamma_1 \ne 0$).
- **Lean counterexample:**
  `Papers.arxiv_2602_20387.not_abs_log_one_add_lt_at_zero`
  (`Papers/arxiv_2602_20387/AnalyticLemmas.lean`), showing $|0| < 1 / 2$ while
  $\neg(|\log(1 + 0)| < \frac{3}{2}|0|)$.
- **Amended statement:**
  `Papers.arxiv_2602_20387.abs_log_one_add_le_three_halves_mul` establishes the non-strict bound
  $|\log(1 + x)| \le \frac{3}{2}|x|$ for all $|x| < 1 / 2$, and
  `Papers.arxiv_2602_20387.abs_log_one_add_lt_three_halves_mul` establishes the strict bound
  $|\log(1 + x)| < \frac{3}{2}|x|$ under the additional hypothesis $x \ne 0$.

### 3. Floor rounding paired with half-threshold $T$ in Lemma 2.3

- **Source location:** Section 2.3, approximation matrix $\mathcal{A}$, target vector $y$, and
  Lemma 2.3 (cited as Lemma VI.1 in Smart, 1998;
  `Wagstaff_k-Lucas_numbers.tex`, lines 256–269, `arXiv:2602.20387v1`).
- **Discrepancy:** The source constructs the approximation lattice $\mathcal{A}$ and target vector
  $y = (0, \dots, 0, -\lfloor C \eta_0 \rfloor)$ using floor rounding $\lfloor C \eta_i \rfloor$,
  whose rounding error satisfies $|C\eta_i - \lfloor C\eta_i \rfloor| < 1$, giving a total last-row
  rounding error bounded by $1 + \sum_{i=1}^k X_i = 2T$. However, Lemma 2.3
  states the threshold $\delta^2 \ge T^2 + S$ and logarithmic argument $\sqrt{\delta^2 - S} - T$
  with $T = (1 + \sum_{i=1}^k X_i) / 2$, which corresponds to Smart's nearest-integer rounding
  $\lfloor C \eta_i \rceil$ (error $\le 1/2$) and additionally requires strict inequality
  $\delta^2 > T^2 + S$ so that $\sqrt{\delta^2 - S} - T > 0$.
- **Lean counterexample:**
  `Papers.arxiv_2602_20387.counterexample_smart_inhomogeneous_reduction_floor_threshold`
  (`Papers/arxiv_2602_20387/AnalyticLemmas.lean`), taking $k = 1$,
  $\eta_0 = -111/10 + \sqrt{2} \cdot 10^{-6}$, $\eta_1 = 111/20$ (proved $\mathbb{Q}$-linearly
  independent), $C = c_3 = c_4 = 1$, $H = 10$, $X_1 = x_1 = 2$, and $\delta = 2$, where
  $S = 0$, $T = 3/2$, $\delta^2 = 4 > 9/4 = T^2 + S$, $\|w - y\| \ge 2$ for every lattice vector
  $w$, and $|\eta_0 + x_1 \eta_1| \le e^{-10}$, while both disjuncts of the stated conclusion fail.
- **Amended statement:**
  `Papers.arxiv_2602_20387.smart_inhomogeneous_reduction` proves Smart's bound with threshold
  $T$ and strict inequality $\delta^2 > T^2 + S$ under nearest-integer rounding `round (C * η i)`,
  and `Papers.arxiv_2602_20387.smart_inhomogeneous_reduction_floor` proves the corresponding
  bound under floor rounding `⌊C * η i⌋` with threshold $2 T = 1 + \sum_{i=1}^k X_i$ and strict
  inequality $\delta^2 > (2T)^2 + S$.

## Source & Attribution

- **Title**: *On Wagstaff primes in the $k$-Lucas number sequence*
- **Author(s)**: Herbert Batte
- **Copyright**: Copyright © 2026 Herbert Batte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20387 (`arXiv:2602.20387v1`, 23 February 2026); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Namespace:** `Papers.arxiv_2602_20387`
- **Entrypoint:** `Papers/arxiv_2602_20387/MainTheorem.lean`

## Main Result

Theorem 1.1 (`Papers.arxiv_2602_20387.theorem_1_1`) proves that for integers $n \ge 0$,
$k \ge 2$, and odd primes $\mathfrak{p} \ge 3$, the Diophantine equation
$$L_n^{(k)} = \frac{2^{\mathfrak{p}} + 1}{3}$$
(cleared denominator $3 L_n^{(k)} = 2^{\mathfrak{p}} + 1$, with equivalent rational and two-sided
integer forms `theorem_1_1_rat` and `theorem_1_1_int`) has the exact solution set
$$(n, k, \mathfrak{p}) \in \{(5, 2, 5), (6, 4, 7)\} \cup \{(2, k, 3) : k \ge 2\}.$$
Consequently (`wagstaff_primes_in_kLucas`), the only Wagstaff primes occurring in any
$k$-generalized Lucas sequence ($k \ge 2$) are $3$, $11$, and $43$.

## Axioms

All declarations in `Papers.arxiv_2602_20387` depend only on Lean's three standard foundational
axioms (`propext`, `Classical.choice`, `Quot.sound`) plus a single `PaperLib` megatheorem:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev, 2000, Corollary 2.3;
  used via the `@[megatheorem_corollary]` theorem `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`, corresponding to Theorem 9.4
  of Bugeaud–Mignotte–Siksek, *Annals of Mathematics* **163** (2006), 969–1018).

## Scope

- All definitions, characteristic-polynomial and Pisot properties, field norms and logarithmic
  height estimates, analytic and lattice-reduction lemmas, Binet formula and Pisot error bounds,
  certified 60-digit prime logarithms and smooth-log interval arithmetic, Baker–Davenport
  certificate verification (`decide +kernel`), and exhaustive finite checks are proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The linear-form lower bound in Lemma 3.1 (`lemma3_1_bound`) and its downstream consequences
  (`index_lt_ten_pow_twentyNine_of_le_190`, `index_sub_one_le_ten_pow_twentyFive_of_le_86`,
  `no_solution_of_gt_190`, `no_solution_of_ge_87`, `SmallKReduction`, and `MainTheorem`) rely on
  Matveev's published theorem on linear forms in logarithms (Theorem 9.4 of Bugeaud–Mignotte–Siksek,
  *Annals of Mathematics* **163** (2006), 969–1018), imported as `PaperLib.Real.matveev_linearForm_log`
  from `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent` (derived from
  `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).
- For Section 3.2.3 ($k \le 190$), the paper reduces $2 \le k \le 190$ via SageMath LLL
  computations and a finite search. In Lean, we formalize the paper's LLL reduction theory
  (Lemmas 2.2 and 2.3 in `AnalyticLemmas.lean`) and execute the computational reduction in a
  self-contained, kernel-verified way: sharp exponential comparison (`no_solution_of_ge_87`)
  eliminates $k \ge 87$, certified 60-digit rational Baker–Davenport reduction (`SmallKCertsLow`,
  `SmallKCertsHigh`, `SmallKReduction`) reduces $10 \le k \le 86$ to $n \le 100$ (eliminated by
  `no_solution_of_ten_le_k_and_small_n`) and $2 \le k \le 9$ in two rounds to $n \le 25$, and an
  exhaustive `decide +kernel` check on the verified linear-time evaluator `kLucasFast` classifies
  all remaining triples.

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
| --- | --- | --- |
| §1, Eq. (1.1), §2.1 Eqs. (2.1)–(2.2), §3.1 Eq. (3.1) | `Papers/arxiv_2602_20387/KLucas.lean` | `IsWagstaffPrime`, `kLucas`, `kLucasNat`, `kLucasFast`, `kLucas_eq_three_mul_two_pow`, `kLucas_lt_three_mul_two_pow`, `solution_of_le_k` |
| §2.1 $\Psi_k$, Eq. (2.3), Pisot property, irreducibility | `Papers/arxiv_2602_20387/CharacteristicPoly.lean` | `charPoly`, `dominantRoot`, `two_mul_one_sub_inv_two_pow_lt_dominantRoot`, `isPisot_dominantRoot`, `irreducible_charPoly_rat`, `finrank_adjoin_dominantRoot` |
| §2.1 Eq. (2.6), §2.2 Eq. (2.10), Lemma 2.1 | `Papers/arxiv_2602_20387/NormAndHeight.lean` | `auxRatFun`, `norm_dominantRoot_eq`, `norm_two_mul_dominantRoot_sub_one`, `norm_auxRatFun_dominantRoot`, `abs_norm_prod_lt_one`, `absLogHeight₁_auxRatFun_lt`, `absLogHeight₁_gammaTwo_lt` |
| §2.3 Lemmas 2.2–2.4, §3.2.2 Eq. (3.5) | `Papers/arxiv_2602_20387/AnalyticLemmas.lean` | `guzman_luca_bound`, `abs_log_one_add_lt_three_halves_mul`, `smart_shortest_dist_lower_bound`, `smart_inhomogeneous_reduction`, `smart_inhomogeneous_reduction_floor` |
| §2.1 Eqs. (2.4)–(2.5), (2.7)–(2.9) | `Papers/arxiv_2602_20387/GrowthAndBinet.lean` | `dominantRoot_pow_sub_one_le_kLucasNat`, `index_bounds_of_solution`, `kLucas_binet_formula`, `abs_kLucas_sub_dominant_lt_three_halves`, `abs_dominant_sub_three_mul_two_pow_lt`, `no_solution_of_ten_le_k_and_small_n` |
| §3.2.1 Lemma 3.1, Eqs. (3.2)–(3.3), §3.2.2 ($k > 190$, Eq. (3.4)) | `Papers/arxiv_2602_20387/MatveevBound.lean` | `abs_gammaOne_lt`, `gammaOne_ne_zero`, `abs_linearForm_div_log_two_lt`, `lemma3_1_bound`, `index_lt_ten_pow_twentyNine_of_le_190`, `no_solution_of_gt_190`, `no_solution_of_ge_87` |
| §3.2.3 certified log enclosures & Baker–Davenport verifier | `Papers/arxiv_2602_20387/LogCert.lean` | `primeLog_mem_Icc`, `log_mem_Icc_of_logIntervalQ`, `SmallKCert`, `verifySmallKCert`, `baker_davenport_of_verifySmallKCert` |
| §3.2.3 certified small-$k$ reduction tables ($2 \le k \le 86$) | `Papers/arxiv_2602_20387/SmallKCertsLow.lean`, `Papers/arxiv_2602_20387/SmallKCertsHigh.lean` | `exists_round1Cert_low`, `exists_round1Cert_high`, `exists_round2Cert` |
| §3.2.3 small-$k$ reduction & exhaustive search | `Papers/arxiv_2602_20387/SmallKReduction.lean` | `no_solution_of_ten_le_k_le_86`, `index_le_25_of_le_nine`, `solutions_of_le_nine_and_le_25`, `solutions_of_gt_k` |
| §1.2 Theorem 1.1 | `Papers/arxiv_2602_20387/MainTheorem.lean` | `theorem_1_1`, `theorem_1_1_rat`, `theorem_1_1_int`, `theorem_1_1_wagstaffPrime`, `wagstaff_primes_in_kLucas` |
