# Further Refinements of Euler-Mahonian Statistics for Multipermutations (`arXiv:2601.20201v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaimei Huang, Yongzhou Wen, and Sherry H. F. Yan, *"Further refinements of
Euler-Mahonian statistics for multipermutations"*, in `namespace Papers.arxiv_2601_20201` (entry
point: `Papers/arxiv_2601_20201.lean`).

## Formalization Notes

This document records two minor typographical/algebraic discrepancies identified in
`den1.31.tex` (`arXiv:2601.20201v1`, *"Further refinements of
Euler-Mahonian statistics for multipermutations"* by Kaimei Huang, Yongzhou Wen, and Sherry H. F.
Yan). Both issues are locally repairable without affecting any theorem statement or proof structure
in the paper; in each case, the formalization provides both a machine-checked counterexample to the
literal displayed formula under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and the amended definition/identity used to prove all downstream results unconditionally.

---

### 1. Descent Index Range `[n - 1]` vs. `[m - 1]` in $g\mathrm{Des}_\ell(w)$

- **Source location**: `den1.31.tex`, Section 1, line 232
  (`arXiv:2601.20201v1`).
- **Note**: For a multipermutation $w = \alpha_1 \alpha_2 \dots \alpha_m \in \mathfrak{S}_M$
  on the multiset $M = \{1^{k_1}, 2^{k_2}, \dots, n^{k_n}\}$ of total length $m = \sum_{i=1}^n k_i$,
  line 232 displays the $g$-gap $\ell$-level descent set as
  $$g\mathrm{Des}_\ell(w) = \{i \in [n - 1] \mid \alpha_i \ge \alpha_{i+1} + g,\
  \alpha_{i+1} \ge \ell\},$$
  using $[n - 1]$ (where $n$ is the maximum letter value) instead of $[m - 1]$ (where $m$ is the
  word length, matching $\mathrm{Des}(w)$ on line 212 and the paper's own worked example
  $w = 4121155325$ on line 242, where $n = 5$, $m = 10$, and $2\mathrm{Des}_3(w) = \{7\}$).
- **Counterexamples**: Truncating the index range at $[n - 1]$
  (`Papers.arxiv_2601_20201.gDesSetTruncated` in `Papers/arxiv_2601_20201/Defs.lean`) fails both
  the specialization $1\mathrm{des}_1(w) = \mathrm{des}(w)$ (`den1.31.tex:251`) and
  equidistribution with $\mathrm{exc}$:
  1. On $w = [1, 2, 3, 3, 2] \in \mathfrak{S}_{\{1, 2^2, 3^2\}}$ ($n = 3$, $m = 5$), the truncated
     descent set has cardinality $0$ whereas $\mathrm{des}(w) = 1$
     (`Papers.arxiv_2601_20201.card_gDesSetTruncated_ne_des_witness`).
  2. On $M = \{1, 2^2, 3^2\}$ ($n = 3$, $m = 5$), the truncated statistic is not equidistributed
     with $\mathrm{exc}$: the sum of truncated $1\mathrm{des}_1(w)$ over $\mathfrak{S}_M$ is
     $24$, whereas $\sum_{w \in \mathfrak{S}_M} \mathrm{exc}(w) = \sum_{w \in \mathfrak{S}_M}
     \mathrm{des}(w) = 48$, and
     `Papers.arxiv_2601_20201.sum_gDesSetTruncated_ne_sum_exc_witness` separates the univariate
     generating polynomials $\sum_{w \in \mathfrak{S}_M} X^{|1\mathrm{Des}_1^{\mathrm{trunc}}(w)|}$
     and $\sum_{w \in \mathfrak{S}_M} X^{\mathrm{exc}(w)}$ at their constant ($X^0$) coefficients.
- **Repair and downstream proofs**: Indexing over $i \in [m - 1]$
  (`Papers.arxiv_2601_20201.gDesSet`, `gDes`, `gMaj` in `Papers/arxiv_2601_20201/Defs.lean`)
  recovers the classical descent and major index at $(g, \ell) = (1, 1)$ (`gDes_one_one`,
  `gMaj_one_one`), matches all worked examples and Table 1 (`example_word_4121155325`,
  `table1_verification`), and validates Theorems 1.5, 1.7, 1.8, 2.2, and Conjecture 1.6.

---

### 2. Multiplicity Factor `(k - 1)` vs. `k` in Equation `(2.8)` (Proof of Theorem 1.8)

- **Source location**: `den1.31.tex`, Section 2, Proof of Theorem 1.8,
  displayed Equation `(2.8)`, lines 684 and 687 (`arXiv:2601.20201v1`).
- **Note**: For a uniform multiset $M = \{1^k, 2^k, \dots, n^k\}$ with $n \ge g + \ell$,
  line 676 notes that $\kappa = \delta_\ell + \gamma_g = (g + \ell - 2)k = (r - 1)k$ (where
  $r = g + \ell - 1$). However, lines 684 and 687 in displayed Equation `(2.8)` substitute
  $t + (g + \ell - 2)(k - 1)$ and $t + (r - 1)(k - 1)$ into the partition diagonal bounds instead
  of $t + (g + \ell - 2)k$ and $t + (r - 1)k$.
- **Counterexamples**: On $M = \{1^2, 2^2, 3^2\}$ ($n = 3$, $k = 2$, $g = 2$, $\ell = 1$, $r = 2$,
  $t = 1$), the fiber generating polynomial
  $\sum_{w \in \mathfrak{S}_M,\, g\mathrm{des}_\ell(w) = 1} q^{g\mathrm{maj}_\ell(w)}$ evaluates
  to $48$ at $q = 1$, whereas the $(k - 1)$-scaled right-hand side of Equation `(2.8)` evaluates to
  $54$. Formalized in `Papers.arxiv_2601_20201.regular_proof_k_sub_one_threshold_counterexample`
  and `Papers.arxiv_2601_20201.regular_proof_r_sub_one_threshold_counterexample`
  (`Papers/arxiv_2601_20201/UniformMaj.lean`).
- **Repair and downstream proofs**: Retaining $\kappa = (g + \ell - 2)k = (r - 1)k$ yields the exact
  fiberwise generating polynomial identities
  `Papers.arxiv_2601_20201.sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum` and
  `Papers.arxiv_2601_20201.sum_pow_rMaj_filter_rDes_const_eq`
  (`Papers/arxiv_2601_20201/UniformMaj.lean`) and completes the induction for Theorem 1.8
  (`bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj`, `isREulerMahonian_gDes_gMaj_const`,
  `sum_pow_gDes_gMaj_const_eq`).

## Source & Attribution

- **Title**: *Further refinements of Euler-Mahonian statistics for multipermutations*
- **Author(s)**: Kaimei Huang, Yongzhou Wen, Sherry H. F. Yan
- **Copyright**: Copyright © 2026 Kaimei Huang, Yongzhou Wen, Sherry H. F. Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20201 (`arXiv:2601.20201v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled definition, remark, lemma, theorem, conjecture, worked example, and 30-row table in
`den1.31.tex` (`arXiv:2601.20201v1`) is formalized in
`namespace Papers.arxiv_2601_20201`. Two minor typographical/algebraic discrepancies in the
source text are amended in the formalization and documented with machine-checked counterexamples in
[Formalization Notes](#formalization-notes):

1. **Index set `[n - 1]` vs. `[m - 1]` in $g\mathrm{Des}_\ell(w)$ (`den1.31.tex:232`)**: Repaired by
   indexing over `[m - 1]` (`gDesSet` in `Defs.lean`), with counterexamples
   `card_gDesSetTruncated_ne_des_witness` and `sum_gDesSetTruncated_ne_sum_exc_witness` for the
   truncated definition `gDesSetTruncated`.
2. **Multiplicity factor `(k - 1)` vs. `k` in Equation `(2.8)` (`den1.31.tex:684,687`)**: Repaired by
   retaining $\kappa = (g + \ell - 2)k = (r - 1)k$ (`sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum` in
   `UniformMaj.lean`), with counterexamples `regular_proof_k_sub_one_threshold_counterexample` and
   `regular_proof_r_sub_one_threshold_counterexample`.

## Correspondence with `den1.31.tex` (`arXiv:2601.20201v1`)

| Source item | Location (`den1.31.tex`) | Lean declaration(s) in `Papers.arxiv_2601_20201` | Module |
|:--- |:--- |:--- |:--- |
| Multisets & $\mathfrak{S}_M$, $\mathfrak{S}_n$ | Sec. 1, L206–210 | `multSum`, `sortedWord`, `multiPerms`, `permWords`, `permToWord`, `permEquivPermWords` | `Defs.lean` |
| Classical $\mathrm{Des}, \mathrm{des}, \mathrm{maj}, \mathrm{inv}, \mathrm{imv}$ | Sec. 1, L211–227 | `desSet`, `des`, `maj`, `invSet`, `inv`, `imvSet`, `imv` | `Defs.lean` |
| $(g, \ell)$-gap $\mathrm{Des}, \mathrm{Inv}, \mathrm{des}, \mathrm{maj}$ | Sec. 1, L229–249 | `gDesSet`, `gInvSet`, `gDes`, `gMaj`, `example_word_4121155325` | `Defs.lean` |
| Specializations $r\mathrm{des}, r\mathrm{maj}, \mathrm{des}_r, \mathrm{maj}_r$ | Sec. 1, L246–253 | `rDes`, `rMaj`, `desLevel`, `majLevel`, `gDes_one_one`, `gMaj_one_one` | `Defs.lean` |
| Definition 1.1 ($r$-Euler-Mahonian) | Sec. 1, L254–265 | `IsREulerMahonian`, `IsMahonian`, `bivGenPoly`, `uniGenPoly` | `Preliminaries.lean` |
| Permutation $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ (Eq. (1.2)) | Sec. 1, L261–265 | `isREulerMahonian_gDes_gMaj_permWords`, `sum_pow_gDes_gMaj_perm_eq` | `UniformMaj.lean` |
| Classical $\mathrm{Excp}, \mathrm{exc}, \mathrm{den}$ (Eq. (1.3)) | Sec. 1, L268–306 | `excpFinSet`, `excpSet`, `nexcpSet`, `exc`, `excWord`, `nexcWord`, `den` | `Defs.lean` |
| Definition 1.2 ($g\mathrm{den}_\ell$) & Eq. (1.6) | Sec. 1, L307–359 | `gExcpFinSet`, `gExcpSet`, `gNexcpSet`, `gExcWord`, `gNexcWord`, `denGapCount`, `gDen`, `example_word_4231156125` | `Defs.lean` |
| Definition 1.3 ($g\mathrm{exc}_\ell$) & Remark 1.4 | Sec. 1, L360–382 | `gExc`, `rDen`, `rExc`, `denLevel`, `excLevel`, `gDen_eq_of_mem_permWords`, `gDen_permToWord` | `Defs.lean`, `Equidistribution.lean` |
| Theorem 1.5 (Liu) | Sec. 1, L403–421 | `isREulerMahonian_gExc_gDen_permWords`, `sum_pow_rDes_rMaj_eq_gExc_gDen_perm`, `sum_pow_exc_den_eq_des_maj_perm` | `Equidistribution.lean` |
| Conjecture 1.6 (proved) | Sec. 1, L426–436 | `bivGenPoly_desLevel_majLevel_eq_excLevel_denLevel`, `isREulerMahonian_rExc_rDen`, `sum_pow_rDes_rMaj_eq_rExc_rDen` | `Equidistribution.lean` |
| Theorem 1.7 | Sec. 1, L440–446 | `bivGenPoly_gDes_gMaj_eq_gExc_gDen`, `sum_pow_gDes_gMaj_eq_gExc_gDen`, `bivGenPoly_des_maj_eq_exc_den` | `Equidistribution.lean` |
| Table 1 & $M = \{1, 2^2, 3^2\}$ polynomial | Sec. 1, L447–518 | `table1Entries`, `table1Entries_nodup`, `table1Entries_toFinset_eq_multiPerms`, `table1_verification`, `example_bivGenPoly_desLevel2_1_22_32` | `UniformMaj.lean` |
| Theorem 1.8 | Sec. 1, L523–530 | `bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj`, `isREulerMahonian_gDes_gMaj_const`, `isREulerMahonian_gExc_gDen_const` | `UniformMaj.lean`, `Equidistribution.lean` |
| Remark 1.9 (non-uniform failure of $2$-Euler-Mahonianity) | Sec. 1, L531–543 | `remark_1_9_bivGenPoly_rDes2_eq`, `remark_1_9_bivGenPoly_ne` | `UniformMaj.lean` |
| Theorem 2.1 | Sec. 2, L581–591 | `phiDenSnocEquiv`, `phiDenEquiv`, `gDen_phiDenEquiv`, `partDiagCond_phiDenEquiv` | `DenBijection.lean` |
| Theorem 2.2 | Sec. 2, L594–603 | `phiMajSnocEquiv`, `phiMajEquiv`, `gMaj_phiMajEquiv`, `partDiagCond_phiMajEquiv` | `MajBijection.lean` |
| Theorem 2.3 (Mahonianity of $g\mathrm{den}_h$, Eq. (2.7)) | Sec. 2, L609–636 | `sum_pow_gDen_eq_sum_pow_inv`, `sum_pow_gDen_eq_qMultinom`, `isMahonian_gDen`, `isMahonian_maj` | `Equidistribution.lean` |
| Fiberwise recurrences & Eq. `(2.8)` repair | Sec. 2, L637–694 | `sum_pow_gDen_filter_gExc_eq`, `sum_pow_gMaj_filter_gDes_eq`, `sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum` | `DenBijection.lean`, `MajBijection.lean`, `UniformMaj.lean` |
| Definition 2.4 ($g\mathrm{den}_h$-labeling) & map $\phi_{n,g,h}$ | Sec. 2.1, L702–1082 | `gDenLabel`, `gDenLabelTuple_injective`, `example_gDenLabel_5121264732165`, `denPhi`, `example_denPhi_case2_c7`, `example_denPhi_case3_c11` | `DenForward.lean` |
| Lemma 2.5 (Facts 1–2, Claims 1–3) | Sec. 2.1, L1089–1237 | `gExcpSet_denPhi`, `gDen_denPhi` | `DenForwardExcp.lean`, `DenForwardStats.lean` |
| Lemma 2.6 | Sec. 2.1, L1240–1280 | `gExc_denPhi` | `DenForwardStats.lean` |
| Inverse map $\psi_{n,g,h}$ & Lemma 2.7 | Sec. 2.1, L1281–1609 | `denPsi`, `example_denPsi_case1_figure3`, `example_denPsi_case2_figure4`, `denPsiWord_denPhi`, `denPsi_denPhi` | `DenInverse.lean`, `DenBijection.lean` |
| Map $\Phi^{\mathrm{den}}_{g,h}$ & Lemmas 2.8, 2.9, 2.10 | Sec. 2.2, L1619–1916 | `phiDen`, `example_phiDen_3224143121`, `phiDenY_succ_le`, `gDen_phiDenWord_succ`, `partDiagCond_phiDen_snoc` | `DenSteps.lean`, `DenBijection.lean` |
| $g\mathrm{maj}_\ell$-labeling, $\Phi^{\mathrm{maj}}_{g,\ell}$, & Lemmas 2.12–2.15 | Sec. 2.3, L1921–2107 | `gMajLabel`, `example_gMajLabeling_312117248656625`, `phiMaj`, `example_phiMaj_4151652413`, `phiMajY_succ_le`, `gMaj_phiMajWord_succ`, `partDiagCond_phiMaj_snoc` | `MajLabeling.lean`, `MajSteps.lean`, `MajBijection.lean` |
| Intended-domain non-vacuity witnesses | — | `nonuniform_witness_1_7`, `uniform_witness_1_8` | `Equidistribution.lean` |

## Module Structure

- `Papers/arxiv_2601_20201/Defs.lean`: Multisets, multipermutations, classical and $(g, \ell)$-gap
  descent/major/inversion/excedance/Denert statistics, permutation bridges, and Note 1 witnesses.
- `Papers/arxiv_2601_20201/Preliminaries.lean`: Univariate and bivariate generating polynomials,
  $r$-Euler-Mahonianity, bounded partitions $\mathcal{P}(a, m)$, diagonal bounds, and MacMahon's
  $q$-multinomial theorem.
- `Papers/arxiv_2601_20201/DenForward.lean`, `DenForwardExcp.lean`, `DenForwardStats.lean`:
  $g\mathrm{den}_h$-labeling, single-step insertion $\phi_{n,g,h}$, and transitions of
  $g\mathrm{Excp}_h$, $g\mathrm{den}_h$, and $g\mathrm{exc}_\ell$.
- `Papers/arxiv_2601_20201/DenInverse.lean`, `DenSteps.lean`, `DenBijection.lean`: Inverse removal
  map $\psi_{n,g,h}$, iterated bijection $\Phi^{\mathrm{den}}_{g,h}$, and fiberwise Denert
  generating polynomial recurrence.
- `Papers/arxiv_2601_20201/MajLabeling.lean`, `MajSteps.lean`, `MajBijection.lean`:
  $g\mathrm{maj}_\ell$-labeling, unstarred insertion $\varphi_{n,g,\ell}$, iterated bijection
  $\Phi^{\mathrm{maj}}_{g,\ell}$, and fiberwise major-index recurrence.
- `Papers/arxiv_2601_20201/UniformMaj.lean`: Uniform-multiset equidistribution (Theorem 1.8),
  Equation `(2.8)` repair and Note 2 counterexamples, Table 1 verification, and Remark 1.9.
- `Papers/arxiv_2601_20201/Equidistribution.lean`: Main theorems (Theorems 1.5, 1.7, 2.3, Conjecture
  1.6, classical specializations) and joint non-vacuity witnesses.
