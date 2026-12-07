# Exceptional Sets for Compositions Involving Euler's Function, the Sum-of-Divisors Function and Dedekind's Function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Aimin Guo, *Exceptional sets for compositions involving Euler's function, the sum-of-divisors function and Dedekind's function*, `arXiv:2608.19972` (staged preprint `arXiv:2608.19972v2`).

## Source & Attribution

- **Title**: *Exceptional sets for compositions involving Euler's function, the sum-of-divisors function and Dedekind's function*
- **Author**: Aimin Guo (School of Mathematics and Statistics, Anhui Normal University)
- **Source**: [https://arxiv.org/abs/2608.19972](https://arxiv.org/abs/2608.19972) (`arXiv:2608.19972v2`, 2026)
- **Copyright**: Copyright © 2026 Aimin Guo, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)). Provided without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the `CC BY 4.0` legal code.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv-2608.19972.lean` and `Papers/arxiv-2608.19972/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the original author.

## Scope & Foundations

All definitions, auxiliary lemmas, main theorems, and corollaries in the compiled preprint (`main.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic assumptions. In particular, all cited analytic and sieve inputs—Littlewood's positive-sign Mertens product, Mertens' third theorem, the Pollack–Pomerance prime-avoidance sieve, the unconditional Siegel–Walfisz theorem with absolute exponential saving rate, the Dixit–Bhattacharjee non-divisibility bounds for $\psi(n)$ and $\sigma(n)$, and the De Koninck–Luca / Guo–Liu–Peng–Yang uniform small-prime-power divisibility bounds—are proved from first principles under standard Lean axioms.

Let $\varphi$ denote Euler's totient (`Nat.totient`), $\psi$ Dedekind's arithmetic function (`ArithmeticFunction.dedekindPsi`), $\sigma$ the sum-of-divisors function (`ArithmeticFunction.sigma 1`), and $\log_k x$ the $k$-fold iterated natural logarithm (`Papers.arxiv_2608_19972.iterLog k x`).

## Main Formalized Results

1. **Fixed-threshold exceptional sets (Theorem 1.1)**:
   For every fixed $c > 0$,
   $$\#\{1 \le n \le x : \varphi(\psi(n)) \ge c n\} = O_c\!\left(\frac{x}{(\log_3 x)^2}\right) = o(x),$$
   $$\#\{1 \le n \le x : \varphi(\sigma(n)) \ge c n\} = O_c\!\left(\frac{x}{(\log_3 x)^2}\right) = o(x)$$
   (`Papers.arxiv_2608_19972.fixed_threshold_exceptional_sets`, `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isBigO`, `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isBigO`, `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isLittleO`, `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isLittleO`), accompanied by Soundararajan's counterexample $39270 < \varphi(\psi(39270))$ (`Papers.arxiv_2608_19972.soundararajan_counterexample`).

2. **Variable-threshold exceptional sets (Theorem 1.2)**:
   For positive non-decreasing functions $g, h : (0, \infty) \to (0, \infty)$ satisfying $g(x) = o(\log_3 x)$ and $h(x) = o(\log_3 x)$,
   $$|G_g(x)| = O\!\left(\frac{(1 + g(x)^2)\,x}{(\log_3 x)^2}\right) = o(x), \qquad |H_h(x)| = O\!\left(\frac{(1 + h(x)^2)\,x}{(\log_3 x)^2}\right) = o(x)$$
   (`Papers.arxiv_2608_19972.variable_threshold_exceptional_sets`, `Papers.arxiv_2608_19972.card_varPhiPsiSet_isBigO`, `Papers.arxiv_2608_19972.card_varPhiPsiSet_isLittleO`, `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isBigO`, `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isLittleO`), instantiated on the unbounded slow scale $t \mapsto \sqrt{\log_3(\max(t, e^{e^e}))}$ (`Papers.arxiv_2608_19972.sampleSlowScale`).

3. **Lower-tail Dedekind compositions and higher iterates (Theorem 1.3 and Corollary 1.1)**:
   For every fixed $c > 0$, there exists $z_c > 0$ depending only on $c$ such that
   $$\#\{1 \le n \le x : \psi(\psi(n)) \le c n\} = O_c\!\left(x \left(\frac{\log_2 x}{\log x}\right)^{1/z_c}\right) = o(x),$$
   $$\#\{1 \le n \le x : \psi(\sigma(n)) \le c n\} = O_c\!\left(x \left(\frac{\log_2 x}{\log x}\right)^{1/z_c}\right) = o(x)$$
   (`Papers.arxiv_2608_19972.smallPsi_exceptional_sets`), whence for every fixed $k \ge 2$ and $c > 0$,
   $$\#\{1 \le n \le x : \psi^{(k)}(n) \le c n\} = o(x)$$
   (`Papers.arxiv_2608_19972.card_smallIterPsiSet_isLittleO`).

## Section-to-Module Mapping

| Preprint section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (definitions, Euler-product inequalities, Soundararajan's counterexample) | `Papers/arxiv_2608_19972/Defs.lean` | `Papers.arxiv_2608_19972.iterLog`, `Papers.arxiv_2608_19972.fixedPhiPsiSet`, `Papers.arxiv_2608_19972.fixedPhiSigmaSet`, `Papers.arxiv_2608_19972.varPhiPsiSet`, `Papers.arxiv_2608_19972.varPhiSigmaSet`, `Papers.arxiv_2608_19972.smallPsiPsiSet`, `Papers.arxiv_2608_19972.smallPsiSigmaSet`, `Papers.arxiv_2608_19972.smallIterPsiSet`, `Papers.arxiv_2608_19972.nonDivPsiCount`, `Papers.arxiv_2608_19972.nonDivSigmaCount`, `Papers.arxiv_2608_19972.totient_le_mul_prod_prime_lt`, `Papers.arxiv_2608_19972.mul_prod_prime_le_dedekindPsi`, `Papers.arxiv_2608_19972.soundararajan_counterexample` |
| Section 2 (Lemmas 2.4–2.6) & Section 5 ($S_p(x)$) | `Papers/arxiv_2608_19972/SmallPrimeDivisibility.lean` | `Papers.arxiv_2608_19972.dvd_totient_of_prime_dvd_of_dvd_sub_one`, `Papers.arxiv_2608_19972.dvd_dedekindPsi_of_prime_dvd_of_dvd_add_one`, `Papers.arxiv_2608_19972.dvd_sigma_one_of_prime_dvd_of_not_sq_dvd`, `Papers.arxiv_2608_19972.exists_const_card_filter_not_dvd_dedekindPsi_le`, `Papers.arxiv_2608_19972.exists_const_card_filter_not_dvd_sigma_one_le`, `Papers.arxiv_2608_19972.exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le`, `Papers.arxiv_2608_19972.exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le` |
| Section 2 (Lemmas 2.1–2.7) | `Papers/arxiv_2608_19972/Preliminaries.lean` | `Papers.arxiv_2608_19972.sieve1_log_prod_one_add_inv`, `Papers.arxiv_2608_19972.sieve1_log_lt_prod_one_add_inv`, `Papers.arxiv_2608_19972.exists_prod_prime_lt_one_sub_inv_lt_inv_log`, `Papers.arxiv_2608_19972.sieve_lemma`, `Papers.arxiv_2608_19972.siegel_walfisz_pi`, `Papers.arxiv_2608_19972.nonDivPsiCount_bound`, `Papers.arxiv_2608_19972.nonDivSigmaCount_bound`, `Papers.arxiv_2608_19972.div_lemma`, `Papers.arxiv_2608_19972.div_lemma1`, `Papers.arxiv_2608_19972.second_moment_dedekindPsi_le`, `Papers.arxiv_2608_19972.second_moment_sigma_one_le` |
| Section 3 (Proof of Theorem 1.1) | `Papers/arxiv_2608_19972/FixedThreshold.lean` | `Papers.arxiv_2608_19972.fixed_threshold_exceptional_sets`, `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isBigO`, `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isBigO`, `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isLittleO`, `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isLittleO` |
| Section 4 (Proof of Theorem 1.2) | `Papers/arxiv_2608_19972/VariableThreshold.lean` | `Papers.arxiv_2608_19972.variable_threshold_exceptional_sets`, `Papers.arxiv_2608_19972.card_varPhiPsiSet_isBigO`, `Papers.arxiv_2608_19972.card_varPhiPsiSet_isLittleO`, `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isBigO`, `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isLittleO`, `Papers.arxiv_2608_19972.sampleSlowScale` |
| Section 5 (Proof of Theorem 1.3 and Corollary 1.1) | `Papers/arxiv_2608_19972/DedekindIterations.lean` | `Papers.arxiv_2608_19972.smallPsi_exceptional_sets`, `Papers.arxiv_2608_19972.card_smallPsiPsiSet_isBigO`, `Papers.arxiv_2608_19972.card_smallPsiSigmaSet_isBigO`, `Papers.arxiv_2608_19972.card_smallPsiPsiSet_isLittleO`, `Papers.arxiv_2608_19972.card_smallPsiSigmaSet_isLittleO`, `Papers.arxiv_2608_19972.card_smallIterPsiSet_isLittleO` |
| Umbrella export | `Papers/arxiv-2608.19972.lean` | Re-exports all six modules above |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_19972'
```
