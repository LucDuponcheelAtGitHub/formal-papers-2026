# Coprime Pairs with Equal Sum of Divisors, Assuming Smooth Shifted Primes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Shisheng Li, Zhong Zhuang
* **Source**: `arXiv:2610.15674v1` (`erdos824.tex`, dated 11 October 2026)
* **Umbrella module**: `Papers.arxiv_2610_15674` (`Papers/arxiv_2610_15674.lean`)

## Source & Attribution

- **Title**: *Coprime pairs with equal sum of divisors, assuming smooth shifted primes*
- **Author(s)**: Shisheng Li, Zhong Zhuang
- **Copyright**: Copyright © 2026 Shisheng Li, Zhong Zhuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15674 (`arXiv:2610.15674`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Conditional Hypotheses

All theorems in this directory and its supporting `PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimes` module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero `megatheorem` axioms.

Let $\sigma(n) = \sigma_1(n)$ denote the sum of positive divisors of $n$, and let
$$h(x) = \#\{(a, b) : 1 \le a < b < x,\ \gcd(a, b) = 1,\ \sigma(a) = \sigma(b)\}$$
(`Nat.equalSigmaCoprimeCountReal x`, with squarefree counterpart $h^{\mathrm{sf}}(x)$ given by `Nat.squarefreeEqualSigmaCoprimeCountReal x`). Erdős Problem #824 (`Nat.ErdosProblem824`) asks whether $h(x) > x^{2 - \varepsilon}$ for every fixed $\varepsilon > 0$ and all sufficiently large $x$.

* **Unconditional reduction theorems**:
  * **Theorem 1.3**: Assuming Hypothesis $\mathrm{A}^+$ (`Papers.arxiv_2610_15674.HypothesisAPlus`: for every $0 < \delta < 1/4$ and $\eta > 0$, at least $y^{1 - \eta}$ primes $p \le 5y$ have $P^+(p + 1) \le y^\delta$ for all sufficiently large $y$), `Papers.arxiv_2610_15674.main_theorem_of_hypothesisAPlus` proves that for every $\varepsilon > 0$ and all sufficiently large $x$, both the squarefree count $h^{\mathrm{sf}}(x)$ and the unrestricted count $h(x)$ exceed $x^{2 - \varepsilon}$ (formalizing both the lower bound of Section 4, `Papers.arxiv_2610_15674.erdos824_of_smoothSuccessorWeak`, and the squarefree strengthening proved in Section 3).
  * **Pollack–Pomerance fixed-$\theta$ reduction (Section 1)**: `Papers.arxiv_2610_15674.pollack_pomerance_reduction` and `Papers.arxiv_2610_15674.pollack_pomerance_reduction_of_div_log_rpow` prove that if $\theta > 1$ admits $y^{\theta - o(1)}$ (in particular $c y^\theta / (\log y)^C$) primes $p \le y^\theta$ with $P^+(p + 1) \le y$, then $h^{\mathrm{sf}}(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$ eventually for every $\varepsilon > 0$.
* **Unverified external preprint claims kept as `Prop` hypotheses**:
  * As noted in Sections 1 and 5 of `arXiv:2610.15674v1`, Theorem 1.1 and Theorem 1.4 depend on the unrefereed preprint *Weighted dilation graphs, smooth shifted primes and totient fibers* (`[WD]`), whose analytic transference and shift-cancellation estimates (Sections 3–5 of `[WD]`) are not proved in `arXiv:2610.15674v1`. Those smooth shifted prime bounds are therefore represented strictly as `Prop` hypotheses (`Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim` and `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`, alongside Erdős's general conjectures `Nat.SmoothShiftedPrimesConjectureFor` and `Nat.SmoothShiftedPrimesUpToConjectureFor`).
  * All algebraic, modular-sieve, and Type II determinant-parametrization identities verified in Section 2, together with the implication `WeightedDilationSuccessorClaim → HypothesisAPlus` in Theorem 1.4 and Corollary 1.5 ($\lim_{x \to \infty} \log h(x) / \log x = 2$ under `WeightedDilationSuccessorClaim`), are proved under standard Lean axioms.

## Section-to-Module Mapping

| Source section (`erdos824.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| General smooth shifted primes & Erdős #824 | `PaperLib/NumberTheory/SmoothNumbers/ShiftedPrimes.lean` | `Nat.smoothShiftedPrimesUpTo`, `Nat.smoothShiftedPrimesIoc`, `Nat.SmoothShiftedPrimesConjectureFor`, `Nat.SmoothShiftedPrimesUpToConjectureFor`, `Nat.exists_card_smoothShiftedPrimesIoc_two_five_ge_of_one_lt`, `Nat.equalSigmaCoprimeCountReal`, `Nat.squarefreeEqualSigmaCoprimeCountReal`, `Nat.ErdosProblem824`, `Nat.erdosProblem824_iff_tendsto_log_div_log` |
| Section 1 (Theorem 1.1, Definition 1.2, Theorem 1.4), Section 3 (Remark 3.1), & Section 4 | `Papers/arxiv_2610_15674/Defs.lean` | `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`, `Papers.arxiv_2610_15674.HypothesisAPlus`, `Papers.arxiv_2610_15674.SmoothSuccessorHypWeak`, `Papers.arxiv_2610_15674.hypothesisAPlus_iff_smoothSuccessorHypWeak`, `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`, `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim.hypothesisAPlus`, `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal`, `Papers.arxiv_2610_15674.erdosProblem824_iff_equalSigmaCoprimeCountIccReal` |
| Section 2 | `Papers/arxiv_2610_15674/SignChange.lean` | `Papers.arxiv_2610_15674.primeFactors_add_one_le_iff_of_eq_two_mul_sub_one`, `Papers.arxiv_2610_15674.sieveResidueSignEquiv`, `Papers.arxiv_2610_15674.sieveUnitResidueSignEquiv`, `Papers.arxiv_2610_15674.card_Icc_coprime_two_mul_sub_one_eq_add_one`, `Papers.arxiv_2610_15674.typeII_det_parametrization_sub_one`, `Papers.arxiv_2610_15674.typeII_det_reconstruction_sub_one`, `Papers.arxiv_2610_15674.typeII_factorizations_sub_one_iff`, `Papers.arxiv_2610_15674.typeIISignFlipEquiv` |
| Section 3.1–3.3 (Equations (3.2)–(3.3)) | `Papers/arxiv_2610_15674/FamilyBounds.lean` | `Papers.arxiv_2610_15674.primeProductFamily`, `Papers.arxiv_2610_15674.card_primeProductFamily_of_primes`, `Papers.arxiv_2610_15674.div_pow_le_choose`, `Papers.arxiv_2610_15674.sigma_one_mem_smoothUpToReal_of_mem_primeProductFamily`, `Papers.arxiv_2610_15674.card_smoothUpToReal_le_one_add_log_div_log_two_rpow`, `Papers.arxiv_2610_15674.div_le_card_equalSigmaOrderedPairs`, `Papers.arxiv_2610_15674.card_manySharedPrimePairs_le_sq_mul`, `Papers.arxiv_2610_15674.goodOrderedPairs` |
| Section 3.4 | `Papers/arxiv_2610_15674/GcdRemoval.lean` | `Papers.arxiv_2610_15674.canonicalCoprimeReduction`, `Papers.arxiv_2610_15674.sigma_one_div_gcd_eq_of_squarefree`, `Papers.arxiv_2610_15674.cast_gcd_le_rpow_of_mem_goodOrderedPairs`, `Papers.arxiv_2610_15674.div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal`, `Papers.arxiv_2610_15674.choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal` |
| Section 1 (Theorem 1.3, Corollary 1.5, fixed-$\theta$ reduction), Section 3 (Equation (3.1)), & Section 4 | `Papers/arxiv_2610_15674/MainTheorem.lean` | `Papers.arxiv_2610_15674.reductionStepCount`, `Papers.arxiv_2610_15674.tendsto_reductionStepCount_div`, `Papers.arxiv_2610_15674.main_theorem_of_hypothesisAPlus`, `Papers.arxiv_2610_15674.erdosProblem824_of_hypothesisAPlus`, `Papers.arxiv_2610_15674.erdos824_of_smoothSuccessorWeak`, `Papers.arxiv_2610_15674.tendsto_log_equalSigmaCoprimeCountReal_div_log_of_weightedDilationSuccessorClaim`, `Papers.arxiv_2610_15674.pollack_pomerance_reduction_of_div_log_rpow` |

## Related formalizations

- **daizisheng/erdos-824 (Lean 4 formalization by Shisheng Li and Zhong Zhuang)** ([https://github.com/daizisheng/erdos-824](https://github.com/daizisheng/erdos-824)) — Authors' original Lean 4 (Mathlib) formalization of Theorem 1.3 accompanying arXiv:2610.15674 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
