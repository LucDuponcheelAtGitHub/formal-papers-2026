# Eulerian triangle is totally positive of order 3 (`arXiv:2608.29224`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianxi Mao, *Eulerian triangle is totally positive of order 3* (`arXiv:2608.29224`).

## Source & Attribution

- **Title**: *Eulerian triangle is totally positive of order 3*
- **Author(s)**: Jianxi Mao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.29224 (`arXiv:2608.29224v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every numbered lemma, proposition, theorem, corollary, and Appendix A local-coefficient identity in `Eulerian_TP_3.tex` is formally proved in Lean 4 inside `namespace Papers.arxiv_2608_29224`, with one minor source discrepancy documented in [Formalization Notes](#formalization-notes): Lemma 4.3 omits the base-case hypothesis that $P_0(x)$ is real-rooted. We provide both a concrete counterexample disproving the literal statement and the sharply repaired statement (which holds automatically for $B_0(x) = 1$ in Theorem 4.1), so Theorem 1.1, Theorem 4.1, and Corollary 4.2 hold verbatim as stated.

Remark 1.2 (`Eulerian_TP_3.tex:161–165`) is an unproved computational remark concerning order 4 and is not claimed as a theorem in the paper.

## Module Map

### Paper Modules (`Papers/arxiv_2608_29224/`)
- `Papers.arxiv_2608_29224` (`Papers/arxiv_2608_29224.lean`): Top-level export umbrella.
- `Papers.arxiv_2608_29224.Defs`: Eulerian triangle and polynomials (`eulerianEntry`, `eulerianTriangle`, `eulerianPoly`), coefficient matrices and minors (`coeffMatrix`, `coeffMinor`), Section 2.1 lower-triangular Fekete criteria (`lemma_2_1_structural_zero`, `lemma_2_2_zero_cut`, `lemma_2_3_delete`, `lemma_2_4_fekete`, `theorem_2_5_structural_fekete`, `theorem_2_5_structural_fekete_nat`), Lemma 3.3 Toeplitz multiplication and Cauchy–Binet formula (`lemma_3_3_toeplitz_mul`, `lemma_3_3_toeplitz_cauchy_binet`, `coeffMinor_mul_eq_sum_fin`), and dual Jacobi–Trudi strict positivity (`det_toeplitz_rect_three_pos`).
- `Papers.arxiv_2608_29224.OrderTwo`: Newton's inequalities (`newton_inequality_cleared`, `newton_inequality_ratio`), Fisk's iterated root-deletion recurrence (`lemma_2_6_root_deletion`), negative real-rootedness and positive factorization of Eulerian polynomials (`lemma_3_1_eulerianPoly_isNonposRealRooted`, `lemma_3_1_eulerianPoly_roots_neg`, `lemma_3_1_eulerianPoly_factorization`), and order-2 total positivity (`proposition_3_2_eulerianTriangle_tp2`).
- `Papers.arxiv_2608_29224.LocalCoefficients`: First-summand expansion (`coeffMinor_first_summand_eq`, `coeffMinor_first_summand_nonneg`), general weighted local coefficients (`localPhi`), all 16 closed-form Table 1 / Appendix A entries (`eulerianPhi_*`), all 16 Section 4 table entries (`uniformPhi_*`), nonnegativity (`localPhi_nonneg`), Cauchy–Binet grouping (`coeffMinor_second_summand_eq`), and strict positivity (`coeffMinor_second_summand_pos`).
- `Papers.arxiv_2608_29224.EulerianTP3`: Root-deletion representations of $A_{n+1}$ and $A_{n+2}$ (`eulerianPoly_succ_eq_rootDeletion`, `eulerianPoly_succ_succ_eq_rootDeletion`), three-row minor split (`eulerianPoly_coeffMinor_eq_three_split`, `eulerianPoly_coeffMinor_split`), contiguous $3 \times 3$ strict positivity (`eulerianTriangle_contiguous_three_pos`), and Main Theorem 1.1 (`theorem_1_1_eulerianTriangle_tp3`).
- `Papers.arxiv_2608_29224.UniformExtensions`: Counterexample and sharp repair for Lemma 4.3 (`lemma_4_3_counterexample_without_base_splits`, `lemma_4_3_liu_wang_repaired`, `lemma_4_3_repaired_nonvacuous`), Uniform Theorem 4.1 (`theorem_4_1_uniform_tp3`), and Corollary 4.2 for the type-$B$, $m$-Stirling, and $r$-colored Eulerian triangles (`corollary_4_2_typeB_tp3`, `corollary_4_2_stirling_tp3`, `corollary_4_2_colored_tp3`, `corollary_4_2_eulerian_type_tp3`).

### Paper-Independent Library Additions (`PaperLib/`)
- `PaperLib.Analysis.TotalPositivity.LowerTriangularFekete`: Admissible minors, structural zero, zero-cut block factorization, three-term column-deletion Plücker identity, Fekete's lemma, and the lower-triangular Fekete criterion for finite and infinite matrices.
- `PaperLib.Analysis.Interlacing.DifferentialRecurrence`: Liu–Wang differential-recurrence real-rootedness and interlacing theorem, counterexample without the base-case splitting hypothesis, positive-root factorization, and Fisk's iterated root-deletion recurrence.
- `PaperLib.Combinatorics.StirlingPermutation.Generalized`: Generalized $m$-Stirling permutations, block-insertion bijection, descent statistics, and $m$-Stirling Eulerian numbers and polynomials.
- `PaperLib.Combinatorics.SignedPermutation.ColoredEulerian`: $r$-colored permutations, Steingrímsson descents, $r$-colored Eulerian numbers and polynomials, and the type-$B$ descent bridge to `SignedPerm`.

## Claim-by-Claim Coverage

| Paper Claim | Source Location | Lean Declaration (`Papers.arxiv_2608_29224.*`) |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `Eulerian_TP_3.tex:146–149` | `theorem_1_1_eulerianTriangle_tp3` |
| Lemma 2.1 (`lem:structural-zero`) | `Eulerian_TP_3.tex:190–196` | `lemma_2_1_structural_zero` |
| Lemma 2.2 (`lem:zero-cut`) | `Eulerian_TP_3.tex:203–213` | `lemma_2_2_zero_cut` |
| Lemma 2.3 (`delete`) | `Eulerian_TP_3.tex:225–239` | `lemma_2_3_delete` |
| Lemma 2.4 (`lem:fekete`) | `Eulerian_TP_3.tex:246–253` | `lemma_2_4_fekete` |
| Theorem 2.5 (`thm:structural-fekete`) | `Eulerian_TP_3.tex:267–275` | `theorem_2_5_structural_fekete`, `theorem_2_5_structural_fekete_nat` |
| Newton's inequalities (eq. (2.1)) | `Eulerian_TP_3.tex:408–414` | `newton_inequality_cleared`, `newton_inequality_ratio` |
| Lemma 2.6 (`lem:root-deletion`) | `Eulerian_TP_3.tex:440–445` | `lemma_2_6_root_deletion`, `lemma_2_6_j0`, `lemma_2_6_j1` |
| Lemma 3.1 (`lem:simple-negative-roots`) | `Eulerian_TP_3.tex:531–535` | `lemma_3_1_eulerianPoly_isNonposRealRooted`, `lemma_3_1_eulerianPoly_roots_neg`, `lemma_3_1_eulerianPoly_factorization` |
| Proposition 3.2 (`tp2`) | `Eulerian_TP_3.tex:545–548` | `proposition_3_2_eulerianTriangle_tp2` |
| Lemma 3.3 (`eq:toeplitz-cauchy-binet`) | `Eulerian_TP_3.tex:616–630` | `lemma_3_3_toeplitz_mul`, `lemma_3_3_toeplitz_cauchy_binet`, `coeffMinor_mul_eq_sum_fin` |
| Table 1 & Appendix A ($\Phi_U(L)$) | `Eulerian_TP_3.tex:846–907, 1235–1532` | `eulerianPhi_*`, `localPhi_*`, `coeffMinor_second_summand_eq` |
| Theorem 4.1 (`thm:uniform`) | `Eulerian_TP_3.tex:970–996` | `theorem_4_1_uniform_tp3` |
| Corollary 4.2 & Applications (i)–(iii) | `Eulerian_TP_3.tex:1002–1017` | `corollary_4_2_typeB_tp3`, `corollary_4_2_stirling_tp3`, `corollary_4_2_colored_tp3`, `corollary_4_2_eulerian_type_tp3` |
| Lemma 4.3 (`LWRZ`, repaired + counterexample) | `Eulerian_TP_3.tex:1020–1034` | `lemma_4_3_counterexample_without_base_splits`, `lemma_4_3_liu_wang_repaired`, `lemma_4_3_repaired_nonvacuous` |
| Section 4 Table ($\Phi_U(L)$) | `Eulerian_TP_3.tex:1171–1188` | `uniformPhi_*`, `localPhi_nonneg` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the missing base-case real-rootedness hypothesis in Lemma 4.3 (`Eulerian_TP_3.tex:1020–1034`).

Source: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, `arXiv:2608.29224` (`Eulerian_TP_3.tex`).

### 1. Missing Base-Case Real-Rootedness Hypothesis in Lemma 4.3

- **Location:** Lemma 4.3 (`\label{LWRZ}`, `Eulerian_TP_3.tex:1020–1034`, `arXiv:2608.29224`), citing Liu and Wang (2007), Proposition 3.5.
- **Discrepancy:** The stated hypotheses require only that $\{P_n(x)\}_{n \ge 0}$ is a sequence of polynomials with nonnegative coefficients satisfying $\deg P_n = \deg P_{n-1} + 1$ and the differential recurrence
  $$P_n(x) = (a_n x + b_n) P_{n-1}(x) + x(c_n x + d_n) P_{n-1}'(x)$$
  with $a_n, b_n \in \mathbb{R}$, $c_n \le 0$, and $d_n \ge 0$. The base-case assumption that $P_0(x)$ is real-rooted (which is present in Liu and Wang's Proposition 3.5 via the convention $\deg P_0 \le 1$ or explicit real-rootedness of $P_0$) is omitted.
- **Counterexample:** Take $P_n(x) = x^n (x^2 + 1)$ for all $n \ge 0$, with $a_n = 1$ and $b_n = c_n = d_n = 0$ for all $n \ge 1$. Then every $P_n$ has nonnegative coefficients, $\deg P_n = n + 2 = \deg P_{n-1} + 1$, and $P_n(x) = x P_{n-1}(x)$ satisfies the recurrence with $c_n \le 0$ and $d_n \ge 0$, yet $x^2 + 1 \mid P_n(x)$ so no $P_n(x)$ splits over $\mathbb{R}$.
  - **Formalized disproof (standard Lean axioms):** `Papers.arxiv_2608_29224.lemma_4_3_counterexample_without_base_splits` (backed by `Polynomial.exists_differentialRecurrence_not_splits_without_base` in `PaperLib.Analysis.Interlacing.DifferentialRecurrence`).
- **Sharp Repair:** Add the base-case hypothesis that $P_0(x)$ splits over $\mathbb{R}$ (`(hP0 : (P 0).Splits)`). Under this minimal additional assumption, every $P_n(x)$ has only nonpositive real roots (and in particular splits over $\mathbb{R}$).
  - **Formalized repaired lemma:** `Papers.arxiv_2608_29224.lemma_4_3_liu_wang_repaired` (with non-vacuity witness `Papers.arxiv_2608_29224.lemma_4_3_repaired_nonvacuous`).
- **Downstream Impact:** None. In the application inside Theorem 4.1 (`Eulerian_TP_3.tex:985, 1057`), $B_0(x) = 1$ trivially splits over $\mathbb{R}$, so Theorem 4.1 and Corollary 4.2 hold verbatim as stated.
