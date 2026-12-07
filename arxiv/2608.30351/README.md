# An Optimal Separation Between Certificate Complexity and Approximate Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaspars Balodis, *"An Optimal Separation Between Certificate Complexity
and Approximate Degree"* (`arXiv:2608.30351`), verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Optimal Separation Between Certificate Complexity and Approximate Degree*
- **Author(s)**: Kaspars Balodis
- **Copyright**: Copyright © 2026 Kaspars Balodis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30351 (`arXiv:2608.30351v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization constructs a family of total Boolean functions $G_n : \{0, 1\}^{N_n} \to \{0, 1\}$
(for every power of two $n = 2^\ell \ge 32$, with $N_n = \Theta(n^3 \log^2 n) = \widetilde{\Theta}(n^3)$)
achieving the optimal quartic separation (up to polylogarithmic factors) between certificate
complexity $\mathrm{C}(G_n)$ and $1/3$-approximate degree $\widetilde{\deg}(G_n)$:

- $\mathrm{C}(G_n) \ge \frac{n(n - 1)}{2} = \Omega(n^2)$,
- $\frac{\sqrt{n}}{4} \le \widetilde{\deg}(G_n) \le 270000 \sqrt{n} (\log_2 n)^7 = \widetilde{\Theta}(\sqrt{n})$,
- $\widetilde{\deg}(G_n)^4 \le C_2 (\log_2(\widetilde{\deg}(G_n)) + 2)^{28} \cdot \mathrm{C}(G_n)$, i.e.
  $\mathrm{C}(G_n) = \widetilde{\Omega}(\widetilde{\deg}(G_n)^4)$,

matching the universal quartic upper bound $\mathrm{C}(g) \le 36 \cdot \widetilde{\deg}(g)^4$
obtained from Nisan's bound $\mathrm{C}(g) \le \mathrm{bs}(g)^2$ and the Nisan–Szegedy bound
$\mathrm{bs}(g) \le 6 \cdot \widetilde{\deg}(g)^2$.

Every theorem, lemma, proposition, corollary, and remark in the paper—including the probabilistic
surviving-pairs lemma (Appendix A), the black-box verifiable-puzzle cheat-sheet totalization
(Appendix B), Chebyshev zero-tests, binomial error reduction, bounded-$\mathrm{AND}$ composition,
and the universal conversion $\mathrm{C}_0(g) \le \mathrm{UC}_1(g)^2$—is proved from scratch on top
of the canonical query-complexity definitions (`Cslib.BooleanFunction`,
`Cslib.QueryComplexity.certificateComplexity`, `Cslib.QueryComplexity.certificateComplexityFor`,
`Cslib.QueryComplexity.approxDegree`, `Cslib.BitString.lowDegree`, `Cslib.DecisionTree`) and
existing bounds (`Cslib.QueryComplexity.certificateComplexity_le_blockSensitivity_sq`,
`Cslib.QueryComplexity.blockSensitivity_le_six_mul_approxDegree_sq`,
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`) from `Cslib` and `CslibFrontier`.

## Module Structure

- `Papers/arxiv_2608_30351.lean`: Root umbrella exporting all submodules.
- `Papers/arxiv_2608_30351/Defs.lean`: Partial Boolean functions, $\Sigma$-certificate complexity,
  co-certificate complexity, unambiguous $1$-certificate complexity $\mathrm{UC}_1$ with the
  quadratic bound $\mathrm{C}_0(g) \le \mathrm{UC}_1(g)^2$, the universal quartic ceiling
  $\mathrm{C}(g) \le 36 \cdot \widetilde{\deg}(g)^4$, and construction parameters
  $(n, M_0, M, L)$.
- `Papers/arxiv_2608_30351/ApproxDegree.lean`: Univariate Chebyshev zero-test (`zeroTestPoly`),
  counting zero-test composition, symmetric bounds for $\mathrm{AND}_m$ and $\mathrm{OR}_m$,
  binomial majority error reduction (`ampPoly`), Chebyshev derivative growth estimates, and
  bounded/exact $\mathrm{AND}$ composition.
- `Papers/arxiv_2608_30351/Totalization.lean`: Verifiable-puzzle cheat-sheet totalization
  (`totalize`) and proofs of the $\mathrm{C}_0$, $\mathrm{UC}_1$, and $\widetilde{\deg}$ bounds.
- `Papers/arxiv_2608_30351/Sparsity.lean`: Probabilistic proof of the surviving-pairs lemma
  via the multiplicative Chernoff inequality and finite union bound.
- `Papers/arxiv_2608_30351/BinarySearch.lean`: Lower-bound binary-search membership on arbitrary
  encoded row lists, its explicit $O(\log^2 n)$-depth decision tree, cardinality bound
  $|S_A| \le M$, exactness on sorted lists, and sorted padded list construction.
- `Papers/arxiv_2608_30351/BaseFunction.lean`: Matrix inputs, canonical $0$-certificate
  descriptors, validity conditions $(K)$ and $(R)$, partial function $f$, soundness and
  completeness, certificate complexity bounds, descriptor-dependent persistence, diagonal hard
  input $z$ with quadratic co-certificate lower bounds, and inclusion into the unstructured
  partial function $f'$.
- `Papers/arxiv_2608_30351/Certifier.lean`: Degree and range bounds for the residual deficiency
  count $W(A, x)$, single zero-test $0$-verifier $\varphi_0$, exact-conjunction $1$-verifier
  $\varphi_1$, and the packaged base-function theorem.
- `Papers/arxiv_2608_30351/MainTheorem.lean`: Explicit non-asymptotic bounds, the main quartic
  separation theorem, puzzle bookkeeping for $\mathrm{UC}_1(G_n)$, and a concrete non-vacuity
  witness at $n = 32$.

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2608_30351`.

| Paper item (`quartic-separation.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eq. (1) (`eq:ceiling`), quartic ceiling | `ceiling_certificateComplexity_le` |
| Theorem 1.1 (`thm:main`) | `main_optimal_separation`, `optimal_separation_explicit` |
| Lemma 2.1 (`lem:zerotest`) | `zeroTestPoly`, `exists_zeroTestPoly` |
| Corollary 2.2 (`cor:counting`) | `counting_zeroTest_approx`, `approxDegree_eq_zero_of_lowDegree_count` |
| Lemma 2.3 (`lem:and`) | `approxDegree_or_lower`, `approxDegree_or_upper`, `approxDegree_and_lower`, `approxDegree_and_upper` |
| Lemma 2.4 (`lem:robust`) | `error_reduction`, `approxDegree_and_bounded`, `approxDegree_and_exact` |
| Lemma 2.5 (`lem:totalization`) | `totalize`, `totalize_certificateComplexityFor_false_ge`, `totalize_unambiguousOneCertificateComplexity_le`, `totalize_approxDegree_le`, `verifiable_puzzle_totalization` |
| Theorem 3.1 (`thm:base`) | `base_function_theorem` |
| Lemma 3.2 (`lem:sparsity`) | `exists_surviving_pairs_maps` |
| Definition 3.3 (`def:canon`) | `descLen`, `decodeZeroDesc`, `encodeZeroDesc` |
| Proposition 3.4 (`prop:membership`) | `bsearchTree`, `bsearchTree_depth_le`, `bsearchTree_computes`, `memList_mem_lowDegree`, `exists_eq_of_memList_eq_true`, `card_acceptedSet_le`, `memList_eq_true_iff_of_monotone` |
| Definition 3.5 (`def:valid`) | `killColCond`, `residualDeficiency`, `isValidZeroDesc` |
| Remark 3.6 (`rem:Z`) | `not_rowsMatch_of_nonMatchingWitness` |
| Definition 3.7 (`def:f`) | `basePartialFn`, `witnessPred` |
| Lemma 3.8 (`lem:A`) | `not_cleanMatchingPair_of_validZeroDesc`, `basePartialFn_eq_some_iff` |
| Lemma 3.9 (`lem:certificates`) | `basePartialFn_certificateComplexity_bounds` |
| Proposition 3.10 (`prop:persistence`) | `persistentCoords`, `card_persistentCoords_le`, `witnessPred_persistent` |
| Lemma 3.11 (`lem:B`) | `diagonalInput`, `diagonalInput_mem_star`, `diagonalInput_coCertOne_ge`, `diagonalInput_coCertZero_ge` |
| Remark 3.12 (`rem:holeE`) | `unstructuredPartialFn`, `basePartialFn_zero_subset_unstructured` |
| Lemma 4.1 (`lem:certifier`) | `approxDegree_witnessPred_true_le`, `witnessPred_approxDegree_le` |
| Proposition 4.2 (`prop:Wdeg`) | `residualDeficiency_mem_lowDegree` |
| Proposition 4.3 (`prop:Wbound`) | `residualDeficiency_le_paramL` |
| Proposition 4.4 (`prop:zerotest`) | `approxDegree_witnessPred_false_le` |
| Remark 5.1 (`rem:puzzle`) | `two_mul_certificateComplexityFor_false_le_unambiguousOne`, `certificateComplexityFor_false_le_unambiguousOneCertificateComplexity_sq`, `puzzle_bookkeeping` |
| Non-vacuity witness ($n = 32$) | `separation_witness_32` |
