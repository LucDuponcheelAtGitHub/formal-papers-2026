# The Minimal Absolute Value of Sums of Fifth Roots of Unity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.00825v2`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical theorem, proposition, and lemma statements in Akihiro Munemasa and Guillermo
Núñez Ponasso, *The Minimal Absolute Value of Sums of Fifth Roots of Unity* (`arXiv:2607.00825v2`),
hold as stated. Two minor arithmetic details in an illustrative example and an intermediate finite
case-split cutoff were noted during formalization:

### 1. Illustrative Value of $\kappa_2(7)$ (`Section 1`, `2605_minsums.tex`, line 178, `arXiv:2607.00825v2`)

- **Compiled source text**: Following the definitions
  $\mathcal{K}_i(n) = \{k : n \ge i L_k \text{ and } i L_k \equiv n \pmod{5}\}$ and
  $\kappa_i(n) = \max \mathcal{K}_i(n)$, line 178 writes:
  *"For example, $\kappa_1(7) = 4$ because $L_4 = 7 \le 7$, and $\kappa_2(7) = 2$ since
  $2 L_2 = 6 \le 7$."*
- **Mathematical note**: Since $L_2 = 3$, $2 L_2 = 6 \equiv 1 \not\equiv 7 \pmod{5}$, so $k = 2$
  does not belong to $\mathcal{K}_2(7)$. Using $L_1 = 1$ ($2 L_1 = 2 \equiv 7 \pmod{5}$), $L_3 = 4$
  ($2 L_3 = 8 > 7$), and monotonicity of $L_k$ for $k \ge 1$, the greatest integer $k \in \mathbb{Z}$
  satisfying $2 L_k \le 7$ and $2 L_k \equiv 7 \pmod{5}$ is $k = 1$, giving $\kappa_2(7) = 1$.
  Because $\kappa_1(7) = 4$, the combined exponent
  $\kappa(7) = \max \{\kappa_1(7) - 1, \kappa_2(7)\} = \max \{3, 1\} = 3$ is unchanged.
- **Lean declarations** (`Papers/arxiv_2607_00825/Defs.lean`):
  - `Papers.arxiv_2607_00825.lucasMaxIdx_one_seven`: `lucasMaxIdx 1 7 = (4 : ℤ)`
  - `Papers.arxiv_2607_00825.lucasMaxIdx_two_seven`: `lucasMaxIdx 2 7 = (1 : ℤ)`
  - `Papers.arxiv_2607_00825.lucasMaxIdx_two_seven_ne_two`: `lucasMaxIdx 2 7 ≠ (2 : ℤ)`

### 2. Finite Search Cutoff in the Proof of Theorem 1 (`Section 3`, `2605_minsums.tex`, lines 620, 622, 640, `arXiv:2607.00825v2`)

- **Compiled source text**: In the proof of Theorem 1 (, line 620), after checking
  $n \le \max \{L_7, 2 L_6\} = 36$ computationally, the argument asserts:
  *"Now suppose $n \ge 36$ and that $s$ is a weight $n$ sum. Then $n \equiv L_m \pmod{5}$ and
  $n \in [L_m, 2 L_{m + 1})$ for some $m \ge 7$, or $n \equiv 2 L_m \pmod{5}$ and
  $n \in [2 L_m, L_{m + 3})$ for some $m \ge 6$."* The same threshold $n = 36$ is used when
  splitting the minimal-sum characterization into asymptotic and finite ranges on lines 622 and 640.
- **Mathematical note**: Here $\max \{L_7, 2 L_6\} = \max \{29, 36\} = 36$ is the maximum of the
  left endpoints of the $m = 7$ Lucas interval and $m = 6$ doubled-Lucas interval, whereas the
  preceding intervals $[L_6, 2 L_7) = [18, 58)$ ($n \equiv 3 \pmod{5}$) and
  $[2 L_5, L_8) = [22, 47)$ ($n \equiv 2 \pmod{5}$) extend past $36$ up to
  $\max \{2 L_7, L_8\} = \max \{58, 47\} = 58$. Consequently, the six weights
  $n \in \{37, 38, 42, 43, 48, 53\}$ satisfy $n \ge 36$ and $5 \nmid n$ while lying in the $m = 5$
  or $m = 6$ intervals rather than an $m \ge 7$ or $m = 6$ interval. Extending the finite
  verification from $n \le 36$ to $1 \le n < 58$ covers these six weights and leaves Theorem 1 and
  the minimal-sum orbit characterizations completely unchanged.
- **Lean declarations** (`Papers/arxiv_2607_00825/SmallWeights.lean` and
  `Papers/arxiv_2607_00825/MainTheorems.lean`):
  - `Papers.arxiv_2607_00825.not_asymptotic_lucas_split_thirty_eight`: verifies that $n = 38$
    satisfies $36 \le 38$ and $5 \nmid 38$, yet belongs neither to $[L_m, 2 L_{m + 1})$
    ($38 \equiv L_m \pmod{5}$) for any $m \ge 7$ nor to $[2 L_m, L_{m + 3})$
    ($38 \equiv 2 L_m \pmod{5}$) for any $m \ge 6$.
  - `Papers.arxiv_2607_00825.exists_lucas_asymptotic_interval_of_fifty_eight_le`: proves the sharp
    asymptotic interval split for all $n \ge 58$ with $5 \nmid n$.
  - `Papers.arxiv_2607_00825.minReducedFifthNorm_ge_of_lt_fifty_eight`,
    `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_of_lucas_interval_lt_seven`, and
    `Papers.arxiv_2607_00825.eq_zeta5_pow_mul_of_two_mul_lucas_interval_lt_six`: kernel-verified
    bounds and minimal-sum characterizations across the full finite range $1 \le n < 58$, yielding
    the unconditional Theorem 1 (`Papers.arxiv_2607_00825.minRootSumNorm_five_of_not_dvd`) and full
    orbit characterizations for all $n \ge 1$.

## Source & Attribution

- **Title**: *The Minimal Absolute Value of Sums of Fifth Roots of Unity*
- **Authors**: Akihiro Munemasa and Guillermo Núñez Ponasso
- **Copyright**: Copyright © 2026 Akihiro Munemasa and Guillermo Núñez Ponasso (retained under the
  source license).
- **Source**: https://arxiv.org/abs/2607.00825 (`arXiv:2607.00825v2`, dated July 1, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  stated in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_00825/`,
  `Papers/arxiv_2607_00825.lean`, and the accompanying `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2607.00825v2` by translating and formalizing its
  definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Mathematical Overview & Scope

For an integer $\ell > 1$, a primitive $\ell$-th root of unity $\zeta_\ell \in \mathbb{C}$, and a
positive integer weight $n \ge 1$, define the finite set of weight-$n$ cyclotomic sums
$$\Sigma_\ell(n) = \left\{\sum_{i = 0}^{\ell - 1} a_i \zeta_\ell^i \;\middle|\; a_i \in \mathbb{N},\; \sum_{i = 0}^{\ell - 1} a_i = n\right\}$$
and the minimal nonzero modulus
$$\sigma_\ell(n) = \min \{|s| : s \in \Sigma_\ell(n) \setminus \{0\}\}.$$

Every definition, lemma, proposition, theorem, minimal-sum orbit characterization, and finite
verification from Sections 1–4 of `arXiv:2607.00825v2` is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
unproved assumptions:

1. **Primitive-root invariance and quadratic cyclotomic cases ($\ell \in \{2, 3, 4, 6\}$)**:
   $\Sigma_\ell(n)$ and $\sigma_\ell(n)$ are independent of the choice of primitive $\ell$-th root
   of unity (`Papers.arxiv_2607_00825.weightRootSums_eq_cyclotomicWeightSums`,
   `Papers.arxiv_2607_00825.sInf_norm_weightRootSums_eq_minRootSumNorm`), and $\sigma_\ell(n)$
   satisfies the exact closed forms of Section 1 for $\ell = 2, 3, 4, 6$
   (`Papers.arxiv_2607_00825.minRootSumNorm_two`,
   `Papers.arxiv_2607_00825.minRootSumNorm_three`,
   `Papers.arxiv_2607_00825.minRootSumNorm_four`,
   `Papers.arxiv_2607_00825.minRootSumNorm_six`).
2. **Continued fractions and Ostrowski numeration for $\varphi$ and $\alpha = \varphi + 2$**:
   general Ostrowski representations of positive integers with respect to an irrational parameter
   $t > 0$, two-sided signed convergent-difference bounds, nearest-integer distance and rounding
   identities when the minimal active index satisfies $r \ge 2$, and specialization to the
   non-consecutive Fibonacci representations shared by $\varphi = (1 + \sqrt{5}) / 2$ and
   $\alpha = \varphi + 2$, including the universal lower bound $\|b t\| > 1 / \varphi^{r + 1}$.
3. **Exact formulas for $\sigma_5(n)$**:
   - When $n \ge 1$ and $5 \nmid n$,
     $$\sigma_5(n) = \frac{1}{\varphi^{\kappa(n)}},$$
     where $\kappa(n) = \max \{\kappa_1(n) - 1, \kappa_2(n)\}$ and $\kappa_i(n)$ is the greatest
     $k \in \mathbb{Z}$ with $i L_k \le n$ and $i L_k \equiv n \pmod{5}$
     (`Papers.arxiv_2607_00825.minRootSumNorm_five_of_not_dvd`).
   - When $k \ge 1$ and $n = 5 k$,
     $$\sigma_5(n)^2 = \frac{\sqrt{5}}{\varphi^{2 \nu(k) - 1}},$$
     where $\nu(k) = \max \{m \in \mathbb{N} : F_m \le k\}$
     (`Papers.arxiv_2607_00825.minRootSumNorm_five_mul_five_sq`,
     `Papers.arxiv_2607_00825.minRootSumNorm_five_sq_of_dvd`).
4. **Extremal sums, congruence-class monotonicity, and jump weights**:
   - Non-vanishing sums in $\Sigma_5(n)$ attaining $\sigma_5(n)$ form the $5$-element phase orbit
     $\mathcal{M}$ on $[L_m, 2 L_{m + 1})$ (`Papers.arxiv_2607_00825.lucasMinimalOrbit`), the
     $5$-element phase orbit $\mathcal{M}'$ on $[2 L_m, L_{m + 3})$
     (`Papers.arxiv_2607_00825.twoLucasMinimalOrbit`), and the union
     $\mathcal{M}'' \cup \overline{\mathcal{M}''}$ on $[5 F_m, 5 F_{m + 1})$
     (`Papers.arxiv_2607_00825.fibFiveMinimalOrbit`), proved across both asymptotic and small
     weights.
   - As a function of $n \ge 1$, $\sigma_5(n)$ is monotone non-increasing along congruence classes
     modulo $5$ (`Papers.arxiv_2607_00825.minRootSumNorm_five_le_of_le_of_modEq`), and strict
     jumps $\sigma_5(n + 5) < \sigma_5(n)$ occur if and only if $n + 5$ equals $5 F_m$, $L_m$, or
     $2 L_m$ (`Papers.arxiv_2607_00825.minRootSumNorm_five_add_five_lt_iff`).

## Module Layout

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_00825/Defs.lean` | Sections 1, 3 | Integer-indexed Lucas sequence `intLucas`, weight-$n$ cyclotomic sums $\Sigma_\ell(n)$ and $\sigma_\ell(n)$, formulas for $\ell \in \{2, 3, 4, 6\}$, $\kappa_i(n)$ and $\kappa(n)$, and modulo-$5$ interval characterizations. |
| `Papers/arxiv_2607_00825/FifthRootCoupling.lean` | Section 2 | Fifth-root identities for $\zeta_5$, reduced sums $\Sigma_5^0(n)$, phase-shift reductions, coupled rounding bounds, and Binet-type identities for $\varphi$ and $\varphi + 2$. |
| `Papers/arxiv_2607_00825/Ostrowski.lean` | Section 2 | Signed convergent differences, Ostrowski representations, nearest-integer distance and rounding formulas, and specializations to $\varphi$ and $\varphi + 2$. |
| `Papers/arxiv_2607_00825/SmallWeights.lean` | Sections 3–4 | Exact $\mathbb{Z}[\varphi]$ norm-squared arithmetic, analytic candidate pruning, kernel-verified small-weight bounds and equality characterizations ($1 \le n < 58$ and $1 \le k < 13$), and sharp asymptotic cutoff $n \ge 58$. |
| `Papers/arxiv_2607_00825/LucasIntervals.lean` | Section 3 | Witness sums of weights $L_m$ and $2 L_m$, phase-shift reduction from $\Sigma_5(n)$ to $\Sigma_5^0(n)$, Ostrowski uniqueness, and asymptotic bounds and equality characterizations on $[L_m, 2 L_{m + 1})$ ($m \ge 7$) and $[2 L_m, L_{m + 3})$ ($m \ge 6$). |
| `Papers/arxiv_2607_00825/MultiplesOfFive.lean` | Section 4 | Witness sum of weight $5 F_m$, upper bound and reduction for $n = 5 k$, Ostrowski uniqueness on $[L_{m - 1}, L_m)$ ($m \ge 7$), and extremal norm characterization at weight $5 F_m$ ($m \ge 5$) and on $[5 F_m, 5 F_{m + 1})$ ($m \ge 7$). |
| `Papers/arxiv_2607_00825/MainTheorems.lean` | Abstract, Sections 1, 3–4 | Main theorems for $\sigma_5(n)$, vanishing-sum criterion $0 \in \Sigma_5(n) \iff 5 \mid n$, full minimal-sum orbit characterizations $\mathcal{M}$, $\mathcal{M}'$, $\mathcal{M}'' \cup \overline{\mathcal{M}''}$, congruence-class monotonicity, jump characterization, and Table 1 benchmarks. |
| `Papers/arxiv_2607_00825.lean` | All | Top-level paper umbrella re-exporting all modules above. |

See `## Formalization Notes` for two minor formalization notes on `arXiv:2607.00825v2`.
