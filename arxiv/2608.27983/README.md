# On the Number of $2$-Dice Games with Prime Power Dice-Size

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Daniel Seress**, *"On the number of $2$-dice games with prime power dice-size"*, `arXiv:2608.27983v1` (`math.CO`, 2026).

## Source & Attribution

- **Title**: On the number of $2$-dice games with prime power dice-size
- **Author(s)**: Daniel Seress
- **Copyright**: Copyright © 2026 Daniel Seress (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2608.27983 (`arXiv:2608.27983v1`, `arXiv math.CO`, published 2026-08-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed as-is and provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2608_27983.lean` and `Papers/arxiv_2608_27983/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted and translated into Lean 4 from the source preprint. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Every definition, theorem, lemma, special case, and combinatorial identity in `arXiv:2608.27983v1` is formalized completely and unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproven conjecture assumptions:

1. **Dice, $n$-dice games, and sum distributions**: Dice are modeled as finite multisets of positive integer face labels (`Combinatorics.Die`), and $n$-dice games of dice-size $m$ as $n$-tuples of $m$-element dice (`Combinatorics.DiceGame n m`). Sum-standardness (`Combinatorics.DiceGame.IsSumStandard`) is defined combinatorially via equality of the $m^n$-outcome multiset of sums (`Combinatorics.DiceGame.sumMultiset`, equivalently equality of all rational sum probabilities `Combinatorics.DiceGame.sumProb` for $m \ge 1$) and proved equivalent to the generating-polynomial product equation $\prod_{i} f_i(X) = (\sum_{j=1}^m X^j)^n$.
2. **Gallian–Rusin characterization (Theorem 1 in [GR])**: Proved unconditionally under standard Lean axioms for all dice-sizes $m \ge 1$ (`Combinatorics.exists_isSolution_poly_iff` and `Combinatorics.exists_isSolution_poly_divByMonic_iff`), characterizing generating polynomials $P(X) \in \mathbb{Z}[X]$ of dice appearing in sum-standard $n$-dice games of dice-size $m$ by nonnegative integer coefficients, monicity, $P(1) = m$, and every complex root of $P(X)/X$ being an $m$-th root of unity.
3. **Prime-power $2$-dice games, exact combinatorial formula, and sharp bounds**: For every prime $p$ and exponent $k \in \mathbb{N}$, sum-standard $2$-dice games of dice-size $p^k$ are placed in explicit bijection with balanced ternary exponent tuples $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ satisfying $\sum_{j} u(j) = k$ (`Combinatorics.sumStandardPrimePowTwoGameEquiv`), yielding prime-independence of $S(2, p^k)$ (`Combinatorics.nonstandardSolutionCount_two_prime_pow_indep`), the exact combinatorial sum
   $$S(2, p^k) = \sum_{l=1}^{\lfloor k/2 \rfloor} \binom{2l}{l}\binom{k}{2l} = \sum_{l=1}^{\lfloor k/2 \rfloor} \frac{k!}{l!^2 (k - 2l)!},$$
   the small-exponent values $S(2, p) = 0$, $S(2, p^2) = 2$, and $S(2, p^3) = 6$, the even-index binomial sum identity $\sum_{l=0}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} = \frac{3^k + (-1)^k}{2}$, and the strict two-sided bounds for $k \ge 4$:
   $$\frac{3^k + (-1)^k - 2}{2k} < S(2, p^k) < \frac{3^k + (-1)^k - 2}{4}.$$

## Module Mapping

| Module | Source Coverage (`arXiv:2608.27983v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_27983/Defs.lean` | Definitions 0.0.1–0.0.2, $S(n, m)$, generating polynomials, and cyclotomic equations (lines 33–68) | `Combinatorics.Die`, `Combinatorics.DiceGame`, `Combinatorics.DiceGame.sumMultiset`, `Combinatorics.DiceGame.IsSumStandard`, `Combinatorics.Die.poly`, `Combinatorics.Die.shiftedPoly`, `Combinatorics.Die.IsSolution`, `Combinatorics.nonstandardSolutionCount`, `Combinatorics.nonstandardSolutionCount_two_eq_ncard_games` |
| `Papers/arxiv_2608_27983/GallianRusin.lean` | Theorem 0.0.3 (Gallian–Rusin Theorem 1) and prime-power cyclotomic properties (lines 65–78) | `Combinatorics.coeff_cyclotomic_prime_pow_nonneg`, `Combinatorics.eval_one_cyclotomic_prime_pow_pos`, `Combinatorics.eq_of_prod_cyclotomic_pow_eq`, `Combinatorics.exists_prod_cyclotomic_of_roots_pow_eq_one`, `Combinatorics.exists_isSolution_poly_iff`, `Combinatorics.exists_isSolution_poly_divByMonic_iff` |
| `Papers/arxiv_2608_27983/BinomialBounds.lean` | Trinomial identities, balanced ternary enumeration, Lemma 0.0.5, congruences, and upper/lower bound steps (lines 92–128) | `Combinatorics.primePowGameFormula`, `Combinatorics.choose_mul_choose_sub_eq`, `Combinatorics.card_nonstandard_balancedTernary`, `Combinatorics.sum_choose_even_mul_two_pow_rat`, `Combinatorics.three_pow_add_neg_one_pow_modEq_four`, `Combinatorics.half_three_pow_add_neg_one_pow_modEq_two`, `Combinatorics.primePowGameFormula_lt_upper_rat`, `Combinatorics.lower_lt_primePowGameFormula_rat` |
| `Papers/arxiv_2608_27983/PrimePower.lean` | Theorem 0.0.4, small-exponent values $k \in \{1, 2, 3\}$, prime-power bijection, exact combinatorial formula, sharpness, and Sicherman dice benchmark (lines 79–97, 114, 125) | `Combinatorics.sumStandardPrimePowTwoGameEquiv`, `Combinatorics.nonstandardPrimePowTwoGameEquiv`, `Combinatorics.nonstandardSolutionCount_two_prime_pow_eq_sum`, `Combinatorics.nonstandardSolutionCount_two_prime_pow_indep`, `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_rat`, `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_real`, `Combinatorics.nonstandardSolutionCount_two_prime`, `Combinatorics.nonstandardSolutionCount_two_prime_sq`, `Combinatorics.nonstandardSolutionCount_two_prime_cube`, `Combinatorics.isSumStandard_sicherman` |
| `Papers/arxiv_2608_27983.lean` | Top-level paper umbrella | Re-exports `Defs`, `BinomialBounds`, `GallianRusin`, and `PrimePower` |
