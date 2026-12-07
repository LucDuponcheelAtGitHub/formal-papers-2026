# A Short Proof of a Theorem of Pan and Zhang (`arXiv:2609.37508`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Short Proof of a Theorem of Pan and Zhang*
- **Author(s)**: Xiangyu Wang
- **Source**: https://arxiv.org/abs/2609.37508
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Author**: Xiangyu Wang
- **Source**: [arXiv:2609.37508v2](https://arxiv.org/abs/2609.37508) (`main.tex`, submitted `2026-10-12`, updated `2026-10-14`, source license `CC0-1.0`)
- **Formalization**: Google DeepMind, licensed under `Apache-2.0`
- **Lean umbrella module**: `Papers.arxiv_2609_37508` (`Papers/arxiv_2609_37508.lean`)

## Scope

This formalization covers all definitions, preliminary estimates, moment bounds, and the main theorem of the paper (`main.tex`), proved completely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms.

## Section-to-Module Mapping

| Source location | Mathematical content | Lean module & main declarations |
|:--- |:--- |:--- |
| Section 1, Section 2–3 notation | Sums of two squares $\mathcal{S}$, counting function, multiplicative order $s(d) = \mathrm{ord}_d(2)$, $N_T$, $A(T)$, representation count $r(n)$, $B(x)$, and multiplicity $\nu(m)$ | [`Defs.lean`](Papers/arxiv_2609_37508/Defs.lean): `Papers.arxiv_2609_37508.IsSumTwoSquares`, `Papers.arxiv_2609_37508.sumTwoSquaresSet`, `Papers.arxiv_2609_37508.sumTwoSquaresCount`, `Papers.arxiv_2609_37508.ordTwo`, `Papers.arxiv_2609_37508.ordTwoBound`, `Papers.arxiv_2609_37508.ordTwoSmallFinset`, `Papers.arxiv_2609_37508.ordTwoSmallSum`, `Papers.arxiv_2609_37508.panZhangRepFinset`, `Papers.arxiv_2609_37508.panZhangRepCount`, `Papers.arxiv_2609_37508.panZhangImageSet`, `Papers.arxiv_2609_37508.panZhangCount`, `Papers.arxiv_2609_37508.expDiffCount` |
| Section 2, Lemma 2.2 | $\sigma_1(n)/n \ll \log\log(3n)$, $A(T) \ll \log T$ ($T \ge 2$), and convergence of $\sum_{d\text{ odd}} \frac{1}{d\,s(d)^{1-\varepsilon}}$ ($0 < \varepsilon < 1$) | [`MultiplicativeOrderSum.lean`](Papers/arxiv_2609_37508/MultiplicativeOrderSum.lean): `Papers.arxiv_2609_37508.sigma_one_div_le_const_mul_log_log`, `Papers.arxiv_2609_37508.ordTwoSmallSum_le_const_mul_log`, `Papers.arxiv_2609_37508.summable_inv_mul_ordTwo_rpow`, `Papers.arxiv_2609_37508.summable_ite_odd_inv_mul_ordTwo_rpow` |
| Section 3 (Landau's bounds) | Landau's upper and lower order bounds $\#\{1 \le n \le x : n \in \mathcal{S}\} \asymp x / \sqrt{\log x}$ and mod-$4$ prime estimates | [`TwoSquaresOrder.lean`](Papers/arxiv_2609_37508/TwoSquaresOrder.lean): `Papers.arxiv_2609_37508.exists_sub_le_sum_inv_primesMod_four`, `Papers.arxiv_2609_37508.exists_card_primes_mod_four_one_ge`, `Papers.arxiv_2609_37508.sumTwoSquaresCount_le`, `Papers.arxiv_2609_37508.card_filter_range_isSumTwoSquares_le`, `Papers.arxiv_2609_37508.le_sumTwoSquaresCount` |
| Section 2, Lemma 2.1 | Shifted two-square correlation sieve bound and odd-divisor corollary | [`CorrelationSieve.lean`](Papers/arxiv_2609_37508/CorrelationSieve.lean): `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le`, `Papers.arxiv_2609_37508.prod_one_add_inv_le_sum_odd_divisors`, `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le_sum_odd_divisors` |
| Section 3 | First-moment lower bound $\sum_{n \le x} r(n) \gg x$, divisor bound on $\nu(m)$, off-diagonal order sum, and second-moment upper bound $\sum_{n \le x} r(n)^2 \ll x$ | [`SecondMoment.lean`](Papers/arxiv_2609_37508/SecondMoment.lean): `Papers.arxiv_2609_37508.firstMoment_panZhangRepCount_ge`, `Papers.arxiv_2609_37508.expDiffCount_le_card_divisors_filter`, `Papers.arxiv_2609_37508.sum_expDiffCount_dvd_le`, `Papers.arxiv_2609_37508.sum_offDiag_ordTwo_sum_le`, `Papers.arxiv_2609_37508.secondMoment_panZhangRepCount_le` |
| Section 1 (Theorem 1.1), Section 3 | Cauchy--Schwarz lower bound $B(x) \gg x$, strictly positive lower asymptotic density of $\{a^2 + b^2 + 2^{c^2} : a, b, c \ge 0\}$, and concrete witnesses | [`MainTheorem.lean`](Papers/arxiv_2609_37508/MainTheorem.lean): `Papers.arxiv_2609_37508.panZhangCount_ge`, `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_panZhangImageSet`, `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_sq_add_sq_add_two_pow_sq`, `Papers.arxiv_2609_37508.pos_lowerAsymptoticDensity_pos_sq_add_sq_add_two_pow_sq`, `Papers.arxiv_2609_37508.one_mem_panZhangImageSet`, `Papers.arxiv_2609_37508.three_mem_panZhangImageSet`, `Papers.arxiv_2609_37508.panZhangRepCount_three`, `Papers.arxiv_2609_37508.not_mem_panZhangImageSet_eight` |

## Formalization Notes

There are no mathematical divergences from the source paper: Theorem 1.1, Lemma 2.1, Lemma 2.2, and all supporting analytic bounds (including Landau's two-squares order estimates, the shifted correlation sieve bound, the multiplicative-order reciprocal sum, and the first and second moment bounds) are formalized directly and proved unconditionally under standard Lean axioms.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2609_37508
```
