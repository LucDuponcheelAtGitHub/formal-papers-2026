# A Proof of a Conjecture on Permutation Pentanomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Krishna Mallick, Mohit Pal
- **Source**: `arXiv:2608.09754v1` (`PPent.tex`)
- **Lean Umbrella**: `Papers.arxiv_2608_09754` (`Papers/arxiv_2608_09754.lean`)

## Source & Attribution

- **Title**: *A proof of a conjecture on permutation pentanomials*
- **Author(s)**: Krishna Mallick, Mohit Pal
- **Copyright**: Copyright © 2026 Krishna Mallick, Mohit Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09754 (`arXiv:2608.09754`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of `arXiv:2608.09754v1` in Lean 4 using only
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no `sorry`, custom
axioms, or omitted sections or results.

Let $m, k$ be positive integers and $q = 2^m$. Mallick and Pal resolve a conjecture of Zhang,
Zheng, Wang, Peng, and Li (*Finite Fields Appl.* **110** (2026), 102743) by proving that the
characteristic-two pentanomials

$$f_1(X) = X^{2^k + 1} + X^{2^k q^2 + 1} + X^{q + 2^k} + X^{q^2 + 2^k} + X^{2^k q + 1},$$

$$f_2(X) = X^{2^k + 1} + X^{(2^k + 1) q} + X^{q + 2^k} + X^{q^2 + 2^k} + X^{2^k q^2 + q},$$

and the companion pentanomial

$$f_3(X) = X^{2^k + 1} + X^{2^k + q} + X^{2^k + q^2} + X^{q 2^k + q^2} + X^{q^2 2^k + q^2}$$

are permutation polynomials over $\mathbb{F}_{q^3}$ if and only if $\gcd(2^k + 1, q - 1) = 1$, as
specializations ($i = 0, 1, 2$) of the trace-polynomial family

$$f(X) = (X + \mathrm{Tr}(X))^{2^k + q^i} + \mathrm{Tr}(X)^{2^k + q^i}.$$

All main characterizations are proved in three complementary forms:
1. Over any finite field `F` satisfying `Nat.card F = (2 ^ m) ^ 3` (`0 < m`, `0 < k`), using
   `Polynomial.IsPermutation` from `PaperLib.FieldTheory.Finite.PermutationPolynomial`.
2. Over any relative cubic extension `L / K` of finite fields with `Nat.card K = 2 ^ m` and
   `Module.finrank K L = 3`.
3. Over `GaloisField 2 (3 * m)`, accompanied by positive (`m = 2, k = 2`) and negative
   (`m = 2, k = 1`) concrete witnesses on `GaloisField 2 6` ($\mathbb{F}_{64}$).

## Section-to-Module Mapping

| Paper Section | Source Items | Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 1: Introduction | Conjecture 1.1 | `Papers/arxiv_2608_09754/Pentanomials.lean` | `Papers.arxiv_2608_09754.pentanomialF1`, `Papers.arxiv_2608_09754.pentanomialF2_eq_conjecture`, `Papers.arxiv_2608_09754.zhang_et_al_conjecture` |
| Section 2: Preliminaries | Section 2, Lemma 2.1 | `Papers/arxiv_2608_09754/Preliminaries.lean` | `Papers.arxiv_2608_09754.gcd_two_pow_add_one_two_pow_sub_one`, `Papers.arxiv_2608_09754.coprime_two_pow_add_one_two_pow_sub_one_iff`, `Papers.arxiv_2608_09754.algebraMap_cubicTrace_eq`, `Papers.arxiv_2608_09754.traceKernel`, `Papers.arxiv_2608_09754.finrank_traceKernel`, `Papers.arxiv_2608_09754.natCard_traceKernel`, `Papers.arxiv_2608_09754.traceCoset`, `Papers.arxiv_2608_09754.trace_eq_of_mem_traceCoset`, `Papers.arxiv_2608_09754.natCard_traceCoset`, `Papers.arxiv_2608_09754.disjoint_traceCoset`, `Papers.arxiv_2608_09754.iUnion_traceCoset` |
| Section 3: Proof of the Conjecture | Section 3, Theorem 3.1, Eqs. (3.1)–(3.6), Theorem 3.2, Eqs. (3.8)–(3.9), Theorem 3.3 | `Papers/arxiv_2608_09754/Pentanomials.lean` | `Papers.arxiv_2608_09754.add_pow_mul_ne_zero_of_mem_traceKernel`, `Papers.arxiv_2608_09754.eq_of_add_pow_mul_eq_of_mem_traceKernel`, `Papers.arxiv_2608_09754.add_pow_ne_algebraMap_of_mem_traceKernel`, `Papers.arxiv_2608_09754.isPermutation_pentanomialF1_iff`, `Papers.arxiv_2608_09754.pentanomialF2`, `Papers.arxiv_2608_09754.isPermutation_pentanomialF2_iff`, `Papers.arxiv_2608_09754.pentanomialF3`, `Papers.arxiv_2608_09754.isPermutation_pentanomialF3_iff` |
| Section 4: Concluding Remarks | Section 4 | `Papers/arxiv_2608_09754/Pentanomials.lean` | `Papers.arxiv_2608_09754.tracePentanomial`, `Papers.arxiv_2608_09754.eval_tracePentanomial_cubic`, `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_iff`, `Papers.arxiv_2608_09754.isPermutation_tracePentanomial_of_mem_iff` |
