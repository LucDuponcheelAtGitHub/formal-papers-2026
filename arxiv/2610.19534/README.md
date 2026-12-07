# On a Problem on Partitions into Distinct Primes (`arXiv:2610.19534`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a problem on partitions into distinct primes*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2026 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.19534 (`arXiv:2610.19534v1`); DOI: https://doi.org/10.1007/s40993-026-00795-2; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical results of `arXiv:2610.19534`, which resolves Problem F19
from R. K. Guy's *Unsolved Problems in Number Theory* (posed by Riddell, Taylor, and Guy) by proving
that the difference $L(n) - K(n)$ between the maximum number of parts $L(n)$ in a partition of $n$
into distinct primes and the number of parts $K(n)$ in the unique maximum-product partition $P_n$ of
$n$ into distinct primes is unbounded.

- **Proof foundations**: Every definition, intermediate lemma, and theorem in `Defs.lean`,
  `ProductMinimal.lean`, `GapInequality.lean`, and `MainTheorem.lean` — including Sierpiński's
  1948 theorem on isolated primes with prescribed bilateral prime gaps (proved via Dirichlet's
  theorem on primes in arithmetic progressions in
  `PaperLib.NumberTheory.BoundedPrimeGaps.IsolatedPrimes`) and Vinogradov's 1937 three-primes
  asymptotic lower bound (proved via the Hardy–Littlewood circle method, Siegel–Walfisz, and
  Vaughan's identity in `PaperLib.NumberTheory.Goldbach.Vinogradov` and its supporting modules) —
  is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Finite computational benchmarks**: Table 1 (`H = 6` up to `q = 787`) and Table 3 (`t = 3` up to
  `d = 117`) are verified with exact `↔` classifications (`mem_tableOnePrimes_iff`,
  `odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries`). For Example 2 and Table 2
  (`A = {3, 5, 19}`), product-minimality of `{3, 5, 19}` and of `{3, 5, 19} ∪ {q}` is proved for
  all ten listed primes `q ∈ tableTwoPrimes` (`3,323,497` through `10,894,189`,
  `mem_tableTwoPrimes_props`), while the exhaustive computational search over the ~726,000 primes
  `27 < q < 10,894,189` certifying absence of smaller or intermediate primes — as well as finite
  evaluation of the remaining illustrative entries of the $9 \times 9$ array in Equation (40)
  beyond $q_1(1) = 5$, $q_6(1) = 211$, and row $H = 6$ — is omitted as a large finite computation.

## Formalization Notes

- **Unconditional proofs under standard Lean axioms**: All six lemmas (Lemmas 1–6), Theorem 1
  (`infinite_admitsDistinctPrimePartition_sub_ge` / `infinite_admitsDistinctPrimePartition_int_sub_ge`),
  and Equation (1) (`forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge`, answering Guy's
  problem §F19) are proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. In particular,
  neither Sierpiński's 1948 lemma (Lemma 1) nor Vinogradov's 1937 three-primes lower bound
  (Equation (20), used in Lemma 4) is assumed as an explicit hypothesis or axiom: both are proved
  in the companion `PaperLib` modules (`PaperLib.NumberTheory.BoundedPrimeGaps.IsolatedPrimes` and
  `PaperLib.NumberTheory.Goldbach.Vinogradov`).
- **Finite computational illustrations**: As noted above, Tables 1 and 3 are verified completely,
  and all ten primes listed in Table 2 are proved to satisfy the product-minimality property, while
  exhaustively excluding intermediate primes below `10,894,189` and evaluating the remaining entries
  of Equation (40) are omitted as large finite computations.

## Module Structure & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2610_19534` and are exported by
`Papers/arxiv_2610_19534.lean`:

| Module | Source Coverage (`PartitionPrimesV117.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section 1 & Section 2 setup: `P_n`, `S_n`, `K(n)`, `L(n)`, `h(n)`, $K(n) \le L(n)$, $s(A) \le v(A)$, product-minimal prime sets, $\mathcal{B}_x, \sigma_x, T_x$ | `distinctPrimePartitions`, `AdmitsDistinctPrimePartition`, `maxProdPrimeSet`, `maxCardPrimeSet`, `maxProdPartCount`, `maxPartCount`, `maxProdPartCount_le_maxPartCount`, `setSum_le_setProd`, `IsProductMinimal`, `minProdPrimeSet`, `primeSumLE`, `primeProdLE` |
| `ProductMinimal.lean` | Lemmas 1–3 and Examples 1–3 (Tables 1–3) | `exists_prime_gt_unique_in_Icc`, `mem_tableOnePrimes_iff`, `sq_le_two_pow_succ`, `exists_prime_gt_union_singleton_isProductMinimal`, `isProductMinimal_three_five_nineteen`, `tableTwoPrimes`, `mem_tableTwoPrimes_props`, `exists_odd_gt_card_minProdPrimeSet_eq`, `odd_card_minProdPrimeSet_eq_three_iff_mem_tableThreeEntries`, `least_odd_card_minProdPrimeSet_eq_three` |
| `GapInequality.lean` | Lemmas 5–6 and intended-domain non-vacuity witnesses | `two_div_exp_three_le_factorial_div_exp`, `setProd_div_setProd_ge_of_gap`, `admits_and_maxProdPrimeSet_eq_primesLE_sdiff`, `witness_maxProdPrimeSet_primeSumLE_1327_sub_two` |
| `MainTheorem.lean` | Lemma 4, Theorem 1, Equation (1), and Section 3 sequences $q_H(n), q_A(n), d_t(n), A_t(n)$ | `exists_threshold_odd_sum_of_three_distinct_primes`, `infinite_admitsDistinctPrimePartition_sub_ge`, `infinite_admitsDistinctPrimePartition_int_sub_ge`, `forall_pos_exists_maxPartCount_sub_maxProdPartCount_ge`, `isolatedPrimeSeq`, `appendProductMinimalSeq`, `oddProductMinimalSumSeq`, `oddProductMinimalSetSeq` |
