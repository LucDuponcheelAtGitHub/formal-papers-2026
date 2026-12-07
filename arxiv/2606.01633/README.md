# On a Problem on a Generalization of Euler's Totient Function (`arXiv:2606.01633`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell, *On a problem on a generalization of Euler's totient
function* (`arXiv:2606.01633`, staged source `PhiSolutionV167.tex`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a problem on a generalization of Euler's totient function*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01633 (`arXiv:2606.01633v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For each integer $s \ge 0$ and $n \ge 1$, define the generalized Euler totient sum
$$\varphi_s(n) = \sum_{\substack{1 \le a \le n \\ \gcd(a, n) = 1}} a^s$$
(`ArithmeticFunction.coprimePowSum`, with $\varphi_0 = \varphi$) and the power-divisibility set
$$\mathcal{D}_s = \{k \ge s : \forall n \ge 1,\ \varphi_s(n) \mid \varphi_k(n)\}$$
(`Papers.arxiv_2606_01633.totientDivisibilitySet`). Büyükaşık, Göral, and Sertbaş (*Publ. Math.
Debrecen* **105(1–2)** (2024), 67–89) proved that $\mathcal{D}_s$ is finite for every $s \ge 0$,
established $\{1, 3, 15\} \subseteq \mathcal{D}_1$, and conjectured that $\mathcal{D}_1 = \{1, 3,
15\}$.

Every definition, intermediate equation, lemma, and theorem in the paper is formalized
unconditionally under standard Lean axioms, with zero imported megatheorems and zero open-conjecture
hypotheses:

1. **Stirling–Bernoulli triangular reduction (Section 2, Lemma 1)**: For odd $k > 1$, the weighted
   Bernoulli odd-power sums
   $$C_k(v) = \frac{2}{k + 1} \sum_{j = 0}^{(k - 1)/2} \binom{k + 1}{2j} B_{2j} (1 - 2j)^v$$
   satisfy $C_{N - 1}(2s) = \frac{2}{N} (D^{2s} F_N)(1)$, where $N = k + 1$, $D = x \frac{d}{dx}$,
   and $F_N(x) = x^{1 - N}(B_N(x) - B_N)$. Expanding $D^{2s} F_N$ via Comtet's Stirling second-kind
   operator formula and the Leibniz rule yields a unitriangular integer recurrence showing that if
   $C_k(v) \in \mathbb{Z}$ for all $v \ge 1$, then $2 \frac{k!}{h!} B_h \in \mathbb{Z}$ for every
   even $h \in [2, k - 1]$ (`two_mul_factorial_div_bernoulli_mem_int_range`).
2. **Dirichlet primes-in-arithmetic-progressions reduction (Section 2, first half of Theorem 1)**:
   For $k \in \mathcal{D}_1$ with $k > 1$, evaluating $\varphi_1(3) = 3 \mid 1 + 2^k = \varphi_k(3)$
   forces $k$ to be odd. Combining Singh's Möbius–Bernoulli identity for $\varphi_k(n)$ with Euler's
   totient product on squarefree products of $v$ distinct primes $p_i \equiv 1 \pmod L$ (constructed
   via Dirichlet's theorem on primes in arithmetic progressions) proves $C_k(v) \in \mathbb{Z}$ for
   all $v \ge 1$ (`bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one`).
3. **Von Staudt–Clausen residue bounds and Fermat-tower elimination (Section 2, second half of
   Theorem 1)**: Applying the von Staudt–Clausen theorem to $2 \frac{k!}{h!} B_h \in \mathbb{Z}$
   produces a multiple of every odd prime $p$ with $(p - 1) \mid h$ inside $\{h + 1, \dots, k\}$,
   yielding the strict residue inequality $k \bmod p < k \bmod (p - 1)$ for all odd primes $p \le k$
   (`mod_lt_mod_sub_one_of_factorial_bernoulli_int`). Ruling out odd prime divisors of $k + 1$,
   checking $p = 3$, and applying cyclotomic divisibility reduces $k$ to $2^{2^\lambda} - 1$
   ($\lambda \ge 1$). Periodic modular arithmetic at $p = 7$ ($\lambda$ odd), $p = 11$ ($4 \mid
   \lambda$), and $p = 29$ ($\lambda \equiv 2 \pmod 4$, $\lambda \ge 6$) eliminates all
   $\lambda \ge 3$, proving $\mathcal{D}_1 \subseteq \{1, 3, 15\}$
   (`totientDivisibilitySet_one_subset`).
4. **Reverse inclusion and full equality (Section 2, concluding corollary)**: We also prove the
   Büyükaşık–Göral–Sertbaş inclusion $\{1, 3, 15\} \subseteq \mathcal{D}_1$ unconditionally for all
   $n \ge 1$ (`subset_totientDivisibilitySet_one`), giving the complete characterization
   $\mathcal{D}_1 = \{1, 3, 15\}$ (`totientDivisibilitySet_one_eq`).

## Section-to-Module Mapping

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Eq. `(1)`–`(2)`: $\varphi_k(n)$, Apostol's $\varphi_1(n)$ and $\varphi_2(n)$ formulas, $\mathcal{D}_s$ | `Papers/arxiv_2606_01633/MainTheorem.lean` | `ArithmeticFunction.coprimePowSum`, `two_mul_coprimePowSum_one_eq`, `coprimePowSum_one_eq_rat`, `coprimePowSum_two_eq_rat`, `totientDivisibilitySet`, `totientDivisibilitySet_zero_eq` |
| Section 2, Eq. `(3)`–`(18)` & Lemma 1: $C_k(v)$, $B_N(x)$, Stirling expansion of $D^m$, $F_N(x)$, $T_{N, s}$, unitriangular recurrence | `Papers/arxiv_2606_01633/TriangularBernoulli.lean` | `bernoulliOddSum`, `aeval_bernoulli_eq_sum`, `stirlingSecond_eq_sum_alternating`, `eulerDeriv`, `iterate_eulerDeriv_eq_sum_stirlingSecond`, `scaledBernoulliRatio`, `shiftedBernoulliLaurent`, `bernoulliOddSum_two_mul_eq_eulerDeriv`, `exists_int_scaledBernoulliRatio_eq_bernoulliOddSum_sub_sum`, `two_mul_factorial_div_bernoulli_mem_int_range` |
| Section 2, Eq. `(19)`–`(26)`: $n = 3$ parity, Faulhaber & Singh formulas, squarefree Euler-product quotient, Dirichlet primes-in-AP integrality of $C_k(v)$ | `Papers/arxiv_2606_01633/MainTheorem.lean` | `odd_of_mem_totientDivisibilitySet_one`, `sum_Icc_pow_eq_bernoulli`, `coprimePowSum_eq_sum_divisors_moebius`, `moebiusPrimeFactorSum`, `coprimePowSum_eq_sum_bernoulli_moebiusPrimeFactorSum`, `coprimePowSum_odd_eq_sum_even_bernoulli`, `prod_primeFactors_one_sub_pow_of_squarefree`, `coprimePowSum_div_coprimePowSum_one_of_squarefree`, `exists_squarefree_card_primeFactors_eq_and_mod_eq_one`, `bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one` |
| Section 2, Eq. `(27)`–`(36)`: von Staudt–Clausen prime-interval divisibility, $k \bmod p < k \bmod (p - 1)$, cyclotomic Fermat reduction, $p = 7, 11, 29$ elimination | `Papers/arxiv_2606_01633/FermatElimination.lean` | `exists_mem_Icc_prime_dvd_of_factorial_bernoulli_int`, `mod_lt_mod_sub_one_of_factorial_bernoulli_int`, `exists_pow_two_eq_add_one`, `pow_two_pow_add_one_dvd`, `exists_fermat_tower_eq`, `fermat_tower_mod_six_and_seven_of_odd`, `fermat_tower_mod_ten_and_eleven_of_dvd_four`, `fermat_tower_mod_twentyeight_and_twentynine_of_mod_four_eq_two`, `eq_three_or_eq_fifteen_of_factorial_bernoulli_int` |
| Section 2, Theorem 1 & concluding corollary: $\mathcal{D}_1 \subseteq \{1, 3, 15\}$, $\{1, 3, 15\} \subseteq \mathcal{D}_1$, and $\mathcal{D}_1 = \{1, 3, 15\}$ | `Papers/arxiv_2606_01633/MainTheorem.lean`, `Papers/arxiv_2606_01633.lean` | `totientDivisibilitySet_one_subset`, `three_mem_totientDivisibilitySet_one`, `fifteen_mem_totientDivisibilitySet_one`, `subset_totientDivisibilitySet_one`, `totientDivisibilitySet_one_eq` |
