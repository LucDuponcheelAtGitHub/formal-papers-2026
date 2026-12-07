# `arxiv-2607.27037` — SNT-Rank: Kronecker Products and Euclidean Distance Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, under standard Lean axioms) formalization of:

> Bharat Pratap Chauhan, Projesh Nath Choudhury, *SNT-Rank: Kronecker Products and Euclidean Distance Matrices*, `arXiv:2607.27037` (`SNT-rank-v4.tex`, 2026).

All declarations reside in `namespace Papers.arxiv_2607_27037` and are built on canonical `Matrix` (`Matrix.rank`, `Matrix.kronecker`, `Matrix.hadamard`, `Matrix.submatrix`, `Matrix.fromBlocks`, `Matrix.diagonal`, `Equiv.Perm.permMatrix`), `Real.logb`, `Nat.clog`, `Nat.choose`, and `IsAntichain.sperner` primitives.

## Formalization Notes

Source verified against `SNT-rank-v4.tex` (`arXiv:2607.27037v1`).

---

### Note 1: Nonzero Matrix Hypothesis in Remark 3.5

1. **Source location and verbatim quote (`SNT-rank-v4.tex`, Section 3, Remark 3.5, lines 905–912)**:
   > A closer inspection of the proof of Theorem 3.4 reveals the following reformulation: Let $A_{1} \in \mathcal{S}_{n_1}^{+}$ and $A_{2} \in \mathcal{S}_{n_2}^{+}$, where at least one of them has rank $1$. Then, the SNT-rank of the Kronecker product satisfies
   > $$\operatorname{st}_{+}(A_1 \otimes A_2) = \max\{\operatorname{st}_{+}(A_1), \operatorname{st}_{+}(A_2)\}.$$

2. **Mathematical explanation**:
   - By Theorem 3.4, whenever $A_1 \in \mathcal{S}_{n_1}^{+}$ and $A_2 \in \mathcal{S}_{n_2}^{+}$ have $\operatorname{rk}(A_1) = 1$ or $\operatorname{rk}(A_2) = 1$, one has $\operatorname{st}_{+}(A_1 \otimes A_2) = \operatorname{st}_{+}(A_1)\operatorname{st}_{+}(A_2)$.
   - When $\operatorname{rk}(A_1) = 1$ (so $\operatorname{st}_{+}(A_1) = 1$) and $A_2 = 0$ (so $\operatorname{st}_{+}(A_2) = 0$), the product $\operatorname{st}_{+}(A_1)\operatorname{st}_{+}(A_2) = 1 \cdot 0 = 0$ equals $\operatorname{st}_{+}(A_1 \otimes 0) = \operatorname{st}_{+}(0) = 0$, whereas $\max\{\operatorname{st}_{+}(A_1), \operatorname{st}_{+}(A_2)\} = \max\{1, 0\} = 1 \neq 0$.
   - The reformulation $\operatorname{st}_{+}(A_1 \otimes A_2) = \max\{\operatorname{st}_{+}(A_1), \operatorname{st}_{+}(A_2)\}$ holds whenever both $A_1 \neq 0$ and $A_2 \neq 0$ (so that $\operatorname{st}_{+}(A_i) \ge 1$ for $i = 1, 2$, making $1 \cdot m = \max\{1, m\}$ for every $m \ge 1$).

3. **Compiling Lean counterexample (`Papers/arxiv_2607_27037/Kronecker.lean`)**:
   - `Papers.arxiv_2607_27037.remark_3_5_counterexample`: verifies for $A_1 = \begin{pmatrix} 1 \end{pmatrix} \in \mathcal{S}_1^{+}$ and $A_2 = \begin{pmatrix} 0 \end{pmatrix} \in \mathcal{S}_1^{+}$ that $\operatorname{rk}(A_1) = 1$, yet $\operatorname{st}_{+}(A_1 \otimes A_2) = 0 \neq 1 = \max\{\operatorname{st}_{+}(A_1), \operatorname{st}_{+}(A_2)\}$.

4. **Amended theorem (`Papers/arxiv_2607_27037/Kronecker.lean`)**:
   - `Papers.arxiv_2607_27037.sntRank_kronecker_eq_max_of_rank_eq_one`: proves $\operatorname{st}_{+}(A_1 \otimes A_2) = \max\{\operatorname{st}_{+}(A_1), \operatorname{st}_{+}(A_2)\}$ under the exact hypotheses $A_1 \in \mathcal{S}_{n_1}^{+}$, $A_2 \in \mathcal{S}_{n_2}^{+}$, $A_1 \neq 0$, $A_2 \neq 0$, and $\operatorname{rk}(A_1) = 1 \lor \operatorname{rk}(A_2) = 1$.

## Source & Attribution

- **Title**: *SNT-Rank: Kronecker Products and Euclidean Distance Matrices*
- **Author(s)**: Bharat Pratap Chauhan, Projesh Nath Choudhury
- **Copyright**: Copyright © 2026 Bharat Pratap Chauhan, Projesh Nath Choudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27037v1 (`arXiv:2607.27037v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, remark, and explicit matrix example in `SNT-rank-v4.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Remark 3.5 (`SNT-rank-v4.tex`, lines 905–912) requires both matrices `A₁` and `A₂` to be nonzero when reformulating `st_+(A₁) st_+(A₂)` as `max {st_+(A₁), st_+(A₂)}`; see `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_27037.lean` | Public re-export umbrella for all seven leaf modules. |
| `Basic.lean` | Entrywise nonnegative and symmetric nonnegative predicates (`Matrix.IsEntrywiseNonneg`, `IsSymmNonneg`), exact NM-, SNT-, and CP-factorizations and ranks (`nonnegRank`, `sntRank`, `cpRank`), Proposition 2.1, Proposition 2.2 (subadditivity, principal submatrices, direct-sum additivity), and Proposition 2.14 (permutation and positive diagonal congruence invariance). |
| `SmallRank.lean` | Rank-1 and rank-2 nonnegative/symmetric factorizations, Proposition 2.3 (`rk(A) = 2 → st_+(A) = 2`), Definition 2.4 & Proposition 2.5 (pairwise independent entries lower bound), Proposition 2.7, Corollary 2.8 (`n ≤ 3 → rk(A) = st_+(A)`), Proposition 2.10 (realizing every `1 ≤ k ≤ n`), Proposition 2.11 (`rk(A) ≤ st_+(A Aᵀ) ≤ rk_+(A)`), Lemma 2.15, and Proposition 2.17. |
| `Kronecker.lean` | Submultiplicativity and lower rank bound under Kronecker products (`Theorem 1.2`), `n₁, n₂ ≤ 3` multiplicativity (`Theorem 1.2`), Remark 3.2, rank-1 multiplicativity (`Theorem 3.4`), Remark 3.5 (`max` reformulation and zero-matrix counterexample), Hadamard submultiplicativity (`Proposition 3.6`), rank-1 nonnegative-rank Kronecker multiplicativity (`Theorem 1.3`), Cohen–Rothblum `min(m, n) ≤ 3` equality (`Lemma 3.8`), and `mᵢ ≤ 3 ∨ nᵢ ≤ 3` Kronecker multiplicativity (`Theorem 1.4`) settling the Vandaele–Gillis–Glineur–Tuyttens conjecture in small dimensions. |
| `EuclideanDistance.lean` | Euclidean distance matrix `edmMatrix` (Eq. (1.1)), doubling recurrence `st_+(A(1,...,2n)) ≤ st_+(A(1,...,n)) + 2` (Eq. (4.3)), `2 ⌈log_2 n⌉` upper bound (`Theorem 1.1`), monotone integer EDM bound (`Corollary 4.2`), harmonic EDM bound (`Corollary 4.3`), and rational EDM bound (`Corollary 4.4`). |
| `EuclideanDistanceBounds.lean` | Anti-diagonal block bound (`Lemma 4.5`), geometric scaling recurrence (`Theorem 4.6`), Beasley–Laffey Sperner lower bound (`Proposition 4.7`), ordinary rank `3` of Euclidean distance matrices with at least three distinct nodes, Bukovšek–Šmigoc linear upper bound `st_+(A(1,...,n)) ≤ (n + 1) / 2 + 2` (Eq. (1.2)), and the `4 × 4` base matrix `B` of Example 4.8. |
| `BlockRank.lean` | Block-diagonal additivity of ordinary rank (`rank_fromBlocks_diag`) and nonnegative rank (`nonnegRank_fromBlocks_diag`), `4 × 4` rank-3 SN-trifactorization support extraction, and the combinatorial lower bound `5 ≤ rk_+(A(x_1, ..., x_n))` for `n ≥ 6` distinct nodes (`six_le_nonnegRank_edm_of_injective`). |
| `Examples.lean` | Complete formal verifications of Examples 2.6, 2.9, 2.12, Remark 2.13, Examples 2.16, 2.18, 3.1, 3.3, 3.7, and the `n × n` direct-sum family `B ⊕ I_{n-4}` of Example 4.8. |

## Source Correspondence Table

| Source item (`SNT-rank-v4.tex`) | Lean declaration(s) (`Papers.arxiv_2607_27037.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, basic definitions (`lines 99–126`) | `Matrix.IsEntrywiseNonneg`, `IsSymmNonneg`, `IsNMFactorization`, `HasNMFactorization`, `nonnegRank`, `IsSNTrifactorization`, `HasSNTrifactorization`, `sntRank`, `IsCPFactorization`, `HasCPFactorization`, `IsCompletelyPositive`, `cpRank`, `sntRank_zero` | Core cones, factorizations, and rank functions (`cpRank` valued in `ℕ∞`). |
| Section 1, Eq. (1.1) (`lines 130–133`) | `edmMatrix`, `edmMatrix_def`, `edmMatrix_apply`, `isSymmNonneg_edmMatrix` | Euclidean distance matrix `((x_i - x_j)^2)_{i,j}` on arbitrary index types. |
| Section 1 & Section 4, Theorem 1.1 (`lines 141–145, 1022–1114`) | `sntRank_edm_nat_two_mul_le`, `sntRank_edm_nat_le_clog`, `sntRank_edm_nat_le` | Doubling recurrence `st_+(A(1,...,2n)) ≤ st_+(A(1,...,n)) + 2` (Eq. (4.3)) and `st_+(A(1,...,n)) ≤ 2 ⌈log_2 n⌉`. |
| Section 1 & Section 3, Theorem 1.2 (`lines 160–175, 776–801`) | `rank_mul_rank_le_sntRank_kronecker`, `sntRank_kronecker_le`, `sntRank_kronecker_bounds`, `sntRank_kronecker_eq_of_card_le_three` | `rk(A₁) rk(A₂) ≤ st_+(A₁ ⊗ A₂) ≤ st_+(A₁) st_+(A₂)` and equality for `n₁, n₂ ≤ 3`. |
| Section 1 & Section 3, Theorem 1.3 (`lines 187–194, 962–976`) | `nonnegRank_kronecker_le`, `nonnegRank_kronecker_eq_of_rank_eq_one` | `rk_+(A₁ ⊗ A₂) = rk_+(A₁) rk_+(A₂)` when `rk(A₁) = 1` or `rk(A₂) = 1`. |
| Section 1 & Section 3, Theorem 1.4 (`lines 204–212, 995–1006`) | `nonnegRank_kronecker_eq_of_card_le_three`, `nonnegRank_rank_le_nonnegRank_self_kronecker_of_card_le_three` | Kronecker multiplicativity for `mᵢ ≤ 3 ∨ nᵢ ≤ 3` and partial resolution of the Vandaele–Gillis–Glineur–Tuyttens conjecture. |
| Section 2, Proposition 2.1 (`lines 222–240`) | `rank_le_sntRank`, `sntRank_le_card`, `nonnegRank_le_sntRank`, `sntRank_le_cpRank` | `rk(A) ≤ st_+(A) ≤ n` and `rk_+(A) ≤ st_+(A) ≤ cp(A)`. |
| Section 2, Proposition 2.2 (`lines 243–269`) | `sntRank_add_le`, `sntRank_submatrix_le`, `sntRank_fromBlocks_eq`, `nonnegRank_fromBlocks_diag` | Subadditivity, principal-submatrix monotonicity, and direct-sum additivity. |
| Section 2, Proposition 2.3 (`lines 271–275`) | `exists_nonneg_factorization_fin_two_of_rank_eq_two`, `sntRank_eq_two_of_rank_eq_two` | Rank-2 cone factorization and `rk(A) = 2 → st_+(A) = 2`. |
| Section 2, Definition 2.4 & Proposition 2.5 (`lines 278–292`) | `AreIndependentEntries`, `PairwiseIndependentEntries`, `le_nonnegRank_of_pairwiseIndependentEntries` | Cohen–Rothblum combinatorial lower bound via `q` pairwise independent entries. |
| Section 2, Example 2.6 (`lines 299–335`) | `example26A1`, `example26A2`, `example26A1_rank`, `example26A1_nonnegRank_and_sntRank`, `example26A2_rank_and_nonnegRank`, `example26A2_not_posSemidef_and_cpRank`, `example26A2_sntRank`, `example_2_6` | `8 × 8` family `A₁ ⊕ A₂` with `rk = 6 < rk_+ = 7 < st_+ = 8 < cp = ∞`. |
| Section 2, Proposition 2.7 (`lines 342–364`) | `rank_eq_iff_sntRank_eq_of_le_two`, `rank_eq_three_of_sntRank_eq_three` | Equivalence of `rk = k` and `st_+ = k` for `k ∈ {1, 2}`, and `st_+(A) = 3 → rk(A) = 3`. |
| Section 2, Corollary 2.8 (`lines 370–376`) | `rank_eq_sntRank_of_card_le_three` | Equality `rk(A) = st_+(A)` for all `A ∈ 𝒮_n^+` with `n ≤ 3`. |
| Section 2, Example 2.9 (`lines 378–413`) | `six_le_nonnegRank_edm_of_injective`, `example29A`, `example29A_rank`, `example29A_sntRank_le_five`, `example29A_five_le_nonnegRank`, `example_2_9` | `6 × 6` linear EDM with `rk(A) = 3` and `rk_+(A) = st_+(A) = 5`. |
| Section 2, Proposition 2.10 (`lines 440–462`) | `exists_isSymmNonneg_sntRank_eq` | Construction of `A ∈ 𝒮_n^+` with `st_+(A) = k` for every `1 ≤ k ≤ n`. |
| Section 2, Proposition 2.11 (`lines 471–508`) | `rank_le_sntRank_mul_transpose`, `sntRank_mul_transpose_le_nonnegRank` | `rk(A) ≤ st_+(A Aᵀ) ≤ rk_+(A)` for `A ∈ ℝ_+^{m × n}`. |
| Section 2, Example 2.12 & Remark 2.13 (`lines 512–573`) | `example211M`, `example211A`, `example_2_11`, `remark_after_example_2_11` | Parametric `5 × 5` Gram matrix `M = A Aᵀ` with `st_+(M) = 3` and `st_+(A₂^2) = 3`. |
| Section 2, Proposition 2.14 (`lines 581–605`) | `sntRank_reindex`, `sntRank_conj_perm`, `sntRank_conj_diagonal_pos` | Invariance under permutation congruence `P A Pᵀ` and positive diagonal congruence `D A Dᵀ`. |
| Section 2, Lemma 2.15 & Example 2.16 (`lines 614–663`) | `sntRank_mul_mul_transpose_le`, `example_2_14` | Congruence bound `st_+(X A Xᵀ) ≤ st_+(A)` and strict-inequality witness for `A = I₂`. |
| Section 2, Proposition 2.17 & Example 2.18 (`lines 676–754`) | `sntRank_mul_mul_transpose_eq_of_rank_eq_one`, `sntRank_mul_mul_transpose_eq_iff_of_rank_eq_two`, `example216A`, `example216X`, `example_2_16` | Rank-1 and rank-2 congruence preservation criteria and rank-3 counterexample. |
| Section 3, Example 3.1, Remark 3.2, Example 3.3 (`lines 806–867`) | `example31A1`, `example31A2`, `example_3_1`, `sntRank_kronecker_eq_of_sntRank_eq_rank`, `example_3_3` | Kronecker multiplicativity when `st_+(Aᵢ) = rk(Aᵢ)` and explicit `9 × 9` and `15 × 15` examples. |
| Section 3, Theorem 3.4 & Remark 3.5 (`lines 873–912`) | `sntRank_kronecker_eq_of_rank_eq_one`, `sntRank_kronecker_eq_max_of_rank_eq_one`, `remark_3_5_counterexample` | Multiplicativity when one factor has rank 1, plus repaired `max` reformulation for nonzero factors (`## Formalization Notes`). |
| Section 3, Proposition 3.6 & Example 3.7 (`lines 923–955`) | `sntRank_hadamard_le`, `example35A1`, `example35A2`, `example_3_5` | Submultiplicativity under Hadamard product and strict-inequality family for all `n ≥ 2`. |
| Section 3, Lemma 3.8 (`lines 982–989`) | `nonnegRank_eq_rank_of_card_le_three` | Cohen–Rothblum equality `rk_+(A) = rk(A)` when `m ≤ 3` or `n ≤ 3`. |
| Section 4, Definition 4.1, Eq. (1.2), & Table 1 (`lines 1017–1019, 1120–1148`) | `edmMatrix_submatrix`, `sntRank_edmMatrix_submatrix_le`, `rank_edm_of_injective_eq_three`, `sntRank_edm_nat_half_le`, `sntRank_edm_nat_le_clog` | Submatrix notation, rank-`3` identity, Bukovšek–Šmigoc linear bound, and Table 1 bounds for `A(1, ..., n)`. |
| Section 4, Corollary 4.2 (`lines 1157–1190`) | `sntRank_edm_int_le_clog`, `sntRank_edm_int_le` | `st_+(A(x₁, ..., xₙ)) ≤ 2 ⌈log_2(xₙ - x₁ + 1)⌉` for monotone integers. |
| Section 4, Corollary 4.3 (`lines 1197–1228`) | `sntRank_edm_harmonic_le_clog`, `sntRank_edm_harmonic_le` | `st_+(A(1, 1/2, ..., 1/n)) ≤ 2 ⌈log_2 n⌉` via diagonal congruence. |
| Section 4, Corollary 4.4 (`lines 1233–1273`) | `sntRank_edm_rat_le_clog`, `sntRank_edm_rat_le` | Rational EDM bound via denominator `lcm` scaling and sorting permutation. |
| Section 4, Lemma 4.5 (`lines 1279–1311`) | `sntRank_offDiag_abs_sub_le_four` | `st_+([[0, X], [Xᵀ, 0]]) ≤ 4` for `X = (|xᵢ| - yⱼ)` when `min_p |x_p| ≥ max_q y_q`. |
| Section 4, Theorem 4.6 & Eq. (4.4) (`lines 1313–1388`) | `sntRank_edm_append_smul_le` | `st_+(A(x₁,...,xₙ, r x₁,...,r xₙ)) ≤ st_+(A(x₁,...,xₙ)) + 4` when `min_p r x_p^2 ≥ max_q x_q^2`. |
| Section 4, Proposition 4.7 (`lines 1391–1427`) | `beasleyLaffey_le_nonnegRank`, `le_sntRank_of_diag_eq_zero_of_offDiag_pos`, `nonnegRank_eq_four_of_fin_four_zero_diag`, `sntRank_eq_four_of_fin_four_zero_diag` | Sperner lower bound on hollow positive-off-diagonal matrices and `rk_+(A) = st_+(A) = 4` for `n = 4`. |
| Section 4, Example 4.8 (`lines 1429–1438`) | `example_4_8_rank_and_sntRank`, `example48B`, `example_4_8` | Parametric `4 × 4` hollow matrix `B` and direct sums `B ⊕ I_{n-4}` with `rk = n - 1 < n = st_+`. |
