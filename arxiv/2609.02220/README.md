# Recurrences for Permutations with Long Increasing Subsequences (`arXiv:2609.02220v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2609.02220v1** (*Recurrences for permutations with long increasing subsequences* by Manuel Kauers and Chen Wang, submitted 2026-09-02, updated 2026-09-03). Every theorem, lemma, corollary, and mathematical identity in the compiled source (`main.tex`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s; no custom axioms or unproven conjecture hypotheses are used.

## Formalization Notes

The notes below record four minor boundary and typographical discrepancies observed while formalizing **arXiv:2609.02220v1** (*Recurrences for permutations with long increasing subsequences*, Manuel Kauers and Chen Wang, submitted 2026-09-02, updated 2026-09-03, `main.tex`). None of these boundary points affect the main qualitative conclusions of the paper (bivariate D-finiteness on the closed sector $n/2 \le k \le n$ or the order-4 recurrence of Conjecture 17 for $b_{2n, n}$). Each item below cites the compiled source location, states the discrepancy under the paper's standing convention $a_{n,k} = 0$ for $k < 1$ or $k > n$ (`main.tex:44`), points to a compiling Lean counterexample, and links to the sharp amended theorem.

---

### 1. Strict Inequality $n < 2k$ Along the Boundary Ray $n = 2k$ for Eq. (1)

- **Source location**: Theorem 1, Eq. (1) (`main.tex:78-88`), Section 2 higher-order recurrence (`main.tex:159-170, 196-198`), and Proof of Eq. (1) (`main.tex:425-457`), `arXiv:2609.02220v1`.
- **Note**: Theorem 1 states that the recurrence
  $$a_{n+1, k} + n^2 a_{n-1, k} = a_{n, k+1} + (2n - 1) a_{n, k} + a_{n, k-1}$$
  (indexed over $n \ge 1$ so that $a_{n-1,k}$ is defined) is valid in the region $n/2 \le k$. As the paper's own proof in Section 3 (`main.tex:426`) reflects by assuming $1 \le m < k$ (where $m = n - k$, i.e., $n < 2k$), Eq. (1) shifts $n \mapsto n + 1$ and $k \mapsto k - 1$ simultaneously, which steps outside the long-first-row sector when $n = 2k$. Consequently:
  - Along the boundary ray $n = 2k$ ($k \ge 1$), Eq. (1) does not hold: for $(n, k) = (2, 1)$, the left-hand side is $a_{3,1} + 2^2 a_{1,1} = 1 + 4 = 5$ while the right-hand side is $a_{2,2} + 3 a_{2,1} + a_{2,0} = 1 + 3 + 0 = 4$; for $(n, k) = (4, 2)$, the left-hand side is $a_{5,2} + 16 a_{3,2} = 41 + 64 = 105$ while the right-hand side is $a_{4,3} + 7 a_{4,2} + a_{4,1} = 9 + 91 + 1 = 101$.
  - Similarly, the experimental recurrence in Section 2 (`main.tex:159-170, 196-198`), which involves non-negative shifts $n, n + 1, n + 2, n + 3$, holds via left-ideal reduction for $n + 3 \le 2k$, whereas at $(n, k) = (0, 1)$ (where $0/2 \le 1$ but $0 + 3 > 2$) its residual is $-12$.
- **Why the main D-finiteness theorem is unaffected**: Every entry $a_{n,k}$ in the closed region $n \le 2k$ is still reached by the holonomic extension $\tilde{a}_{n,k}$ (`Papers.arxiv_2609_02220.PermLIS.aTilde`), because Eq. (1) at $(n - 1, k)$ determines $a_{n,k}$ whenever $n - 1 < 2k$ (which includes $n = 2k$ for $k \ge 1$), while Eq. (2) holds on $n = 2k$ for all $k \ge 1$. Thus $\tilde{a}_{n,k} = a_{n,k}$ holds on the entire closed region $n \le 2k$ (`Papers.arxiv_2609_02220.PermLIS.aTilde_eq_lisCount`).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec1_counterexample_two_one` (`Papers/arxiv_2609_02220/Recurrences.lean`)
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec1_counterexample_four_two` (`Papers/arxiv_2609_02220/Recurrences.lean`)
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_expRec_counterexample_zero_one` (`Papers/arxiv_2609_02220/Recurrences.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec1_eq` (`Papers/arxiv_2609_02220/Recurrences.lean`): proves Eq. (1) for all $n \ge 1$ and $(n : \mathbb{Z}) < 2k$.
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_expRec_eq` (`Papers/arxiv_2609_02220/Recurrences.lean`): proves the Section 2 recurrence for all $(n : \mathbb{Z}) + 3 \le 2k$.

---

### 2. Origin $(n, k) = (0, 0)$ in Eq. (2) under $a_{0,0} = 0$

- **Source location**: Convention $a_{n,k} = 0$ when $k < 1$ (`main.tex:44`) and Theorem 1, Eq. (2) (`main.tex:84-87`), `arXiv:2609.02220v1`.
- **Note**: Under the convention $a_{0,0} = 0$ stated at `main.tex:44`, evaluating
  $$(n + 1)^2 (a_{n,k} + a_{n,k+1}) = (n - k + 1) a_{n+1, k} + (n + k + 1) a_{n+1, k+1}$$
  at $(n, k) = (0, 0)$ (which satisfies $0/2 \le 0$) gives $1^2 (a_{0,0} + a_{0,1}) = 0$ on the left-hand side and $1 \cdot a_{1,0} + 1 \cdot a_{1,1} = 1$ on the right-hand side. (If one instead sets $a_{0,0} = 1$ for the empty permutation, Eq. (2) holds at $(0, 0)$ as well, though Eq. (1) at $(1, 1)$ requires $a_{1,0} = 0$.) For every other pair $(n, k)$ with $n \le 2k$ and $(n, k) \ne (0, 0)$, Eq. (2) holds as stated.
- **Lean counterexample**:
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec2_counterexample_zero_zero` (`Papers/arxiv_2609_02220/Recurrences.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec2_eq` (`Papers/arxiv_2609_02220/Recurrences.lean`): proves Eq. (2) for all $n \ge 1$ and $(n : \mathbb{Z}) \le 2k$.
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_rec2_zero_of_pos` (`Papers/arxiv_2609_02220/Recurrences.lean`): proves Eq. (2) at $n = 0$ for all $k \ge 1$.

---

### 3. Constant Term $n = 0$ in Gessel's Determinantal Formula Eq. (3)

- **Source location**: Section 2, definition of $u_k(n)$ (`main.tex:139`) and Eq. (3) (`main.tex:143-145`), `arXiv:2609.02220v1`.
- **Note**: Section 2 defines $u_k(n) := a_{n,1} + \dots + a_{n,k}$ and states
  $$\sum_{n \ge 0} u_k(n) \frac{x^n}{(n!)^2} = \det\bigl(x^{(i-j)/2} I_{i-j}(2\sqrt{x})\bigr)_{i,j = 1, \dots, k}.$$
  Because $a_{0,i} = 0$ for every $i \ge 1$, one has $u_k(0) = 0$, so the constant term ($n = 0$) of the left-hand sum is $0$. On the right-hand side, the $k \times k$ matrix reduces modulo $x$ to the upper unitriangular matrix with $1$s on the diagonal ($I_0(0) = 1$) and $0$s strictly below the diagonal ($s = i - j > 0$, where $x^{s/2} I_s(2\sqrt{x}) = O(x^s)$), whose determinant has constant term $1$ (including for $k = 0$, where the empty matrix has determinant $1$). In Gessel's original formulation (*J. Combin. Theory Ser. A* **53** (1990), Section 7), the $n = 0$ coefficient counts the empty permutation $\emptyset \in S_0$, which has $\mathrm{LIS}(\emptyset) = 0 \le k$, giving `lisLeCount 0 k = 1`. For every $n \ge 1$, $u_k(n)$ coincides with `# {σ ∈ S_n | LIS(σ) ≤ k}`.
- **Lean counterexample**:
  - `Papers.arxiv_2609_02220.PermLIS.coeff_zero_det_gesselMatrix_ne_uCount` (`Papers/arxiv_2609_02220/GesselDeterminant.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2609_02220.PermLIS.det_gesselMatrix_eq_mk_lisLeCount` and `Papers.arxiv_2609_02220.PermLIS.hasSum_det_besselI_of_pos` (`Papers/arxiv_2609_02220/GesselDeterminant.lean`): prove the exact identity for `Papers.arxiv_2609_02220.PermLIS.lisLeCount n k` for all $n \ge 0$.
  - `Papers.arxiv_2609_02220.PermLIS.det_gesselMatrix_eq_one_add_mk_uCount` and `Papers.arxiv_2609_02220.PermLIS.det_besselI_eq_one_add_tsum_uCount_of_pos` (`Papers/arxiv_2609_02220/GesselDeterminant.lean`): prove $\det(\dots) = 1 + \sum_{n \ge 0} u_k(n) \frac{x^n}{(n!)^2}$.

---

### 4. Typographical Misprint in the Introductory OEIS A047874 Table (`a_{7,6}`)

- **Source location**: Section 1, displayed table of $(a_{n,k})_{1 \le k \le n \le 7}$ (`main.tex:53`), `arXiv:2609.02220v1`.
- **Note**: Row $n = 7$ of the illustrative table prints `1, 428, 2332, 1821, 421, 31, 1` (summing to $5035 = 7! - 5$). The sixth entry $a_{7,6}$ is $6^2 = 36$ rather than `31` (matching OEIS A047874 and the paper's formula $a_{n+1, n} = n^2$ at `main.tex:456`, with $1 + 428 + 2332 + 1821 + 421 + 36 + 1 = 5040 = 7!$).
- **Lean verification**:
  - `Papers.arxiv_2609_02220.PermLIS.lisCount_seven_six` (`Papers/arxiv_2609_02220/Basic.lean`): proves `lisCount 7 6 = 36`.

## Source & Attribution

- **Title**: *Recurrences for permutations with long increasing subsequences*
- **Authors / Creators**: Manuel Kauers and Chen Wang (Institute for Algebra, Johannes Kepler University Linz, Austria)
- **Source**: `arXiv:2609.02220v1` (submitted 2026-09-02, updated 2026-09-03), <https://arxiv.org/abs/2609.02220v1>
- **Copyright**: Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2609.02220.lean` and `Papers/arxiv_2609_02220/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization modified and adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or licensors.

## Scope & Overview

For $n \ge 0$ and $k \in \mathbb{Z}$, let $a_{n,k}$ denote the number of permutations $\sigma \in S_n$ whose longest increasing subsequence has length $\mathrm{LIS}(\sigma) = k$, with the paper's convention $a_{n,k} = 0$ for $k < 1$ or $k > n$ (OEIS A047874). Kauers and Wang establish two bivariate recurrences for $a_{n,k}$ in the long-first-row sector using the Robinson–Schensted correspondence, Murnaghan–Nakayama rim-hook operators on the partition inner-product space $P_m$, and symmetric-group character orthogonality. From these two recurrences they deduce that $a_{n,k}$ is bivariate D-finite on $n/2 \le k \le n$ and prove Conjecture 17 of Kauers and Koutschan (2023) that the diagonal cumulative sequence $b_{2n,n} = \#\{\sigma \in S_{2n} \mid \mathrm{LIS}(\sigma) \ge n\}$ (OEIS A269021) satisfies an order-4 polynomial recurrence and is D-finite.

### Scope Notes

- **All mathematical statements formalized under standard Lean axioms**: Theorem 1 (Eq. (1) and Eq. (2)), bivariate D-finiteness of $a_{n,k}$ on $n/2 \le k \le n$ (including univariate `PowerSeries.IsDFinite ℚ` of every column and row of the holonomic extension $\tilde{a}_{n,k}$), Conjecture 17 for $b_{2n,n}$, Gessel's Bessel determinantal identity (Eq. (3)) in both formal power series and real analytic form, the left-ideal reduction of the Section 2 experimental recurrence on $k \ge (n+3)/2$, and all representation-theoretic lemmas in Section 3 (Eq. (4), Eq. (5), Lemmas 1–4) are proved from first principles on `Mathlib`, `TauCeti`, and `PaperLib`.
- **Section 2 computational commentary and open guesses**: The prose in Section 2 (`main.tex:154-157`) describing how $u_k(n)$ was computed up to $N = 300, K = 200$ (and modulo $2^{30} + 3$ up to $N = K = 1200$) via multi-prime Gaussian elimination and Chinese remainder reconstruction is empirical implementation background rather than a formal theorem. Likewise, the experimental guesses explicitly left open by the authors in Section 2 (validity of the guessed recurrence on $n/3 < k < n/2$ and D-finiteness on $k \ge n/r$ for $r \ge 3$) are not claimed as proved results in the source paper.
- **Boundary refinements (`## Formalization Notes`)**: Formal verification pinpoints sharp boundary conditions for Eq. (1) ($n < 2k$, with $n \ge 1$ indexing $a_{n-1,k}$, rather than $n \le 2k$), Eq. (2) ($(n, k) \ne (0, 0)$ under $a_{0,0} = 0$), and Eq. (3) (constant term $1$ at $n = 0$ when $u_k(0) = 0$), as well as a misprint `31` for $a_{7,6} = 36$ in the introductory table. Bivariate D-finiteness on the full closed sector $n/2 \le k \le n$ holds unaltered because the holonomic extension $\tilde{a}_{n,k}$ satisfies $\tilde{a}_{n,k} = a_{n,k}$ for all $n \le 2k$. See `## Formalization Notes` for details and compiling counterexamples.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Setup: $\mathrm{LIS}(\sigma)$, $a_{n,k}$, $b_{n,k}$, OEIS table (`main.tex:40-55, 108`) | `Papers/arxiv_2609_02220/Basic.lean` | `Papers.arxiv_2609_02220.PermLIS.lis`, `Papers.arxiv_2609_02220.PermLIS.lis_eq_rowLen_rsk`, `Papers.arxiv_2609_02220.PermLIS.lisCount`, `Papers.arxiv_2609_02220.PermLIS.lisRawCount`, `Papers.arxiv_2609_02220.PermLIS.lisGeCount`, `Papers.arxiv_2609_02220.PermLIS.lisLeCount`, `Papers.arxiv_2609_02220.PermLIS.uCount`, `Papers.arxiv_2609_02220.PermLIS.lisCount_diag`, `Papers.arxiv_2609_02220.PermLIS.lisCount_subdiag`, `Papers.arxiv_2609_02220.PermLIS.lisCount_seven_six` |
| §1 Theorem 1 (Eq. (1), Eq. (2)) | `Papers/arxiv_2609_02220/Recurrences.lean` | `Papers.arxiv_2609_02220.PermLIS.rec1Residual`, `Papers.arxiv_2609_02220.PermLIS.lisCount_rec1_eq`, `Papers.arxiv_2609_02220.PermLIS.rec2Residual`, `Papers.arxiv_2609_02220.PermLIS.lisCount_rec2_eq`, `Papers.arxiv_2609_02220.PermLIS.lisCount_rec2_zero_of_pos` |
| §1 Bivariate D-finiteness on $n/2 \le k \le n$ (`main.tex:60-103`) | `Papers/arxiv_2609_02220/BivariateDFinite.lean` | `Papers.arxiv_2609_02220.PermLIS.aTilde`, `Papers.arxiv_2609_02220.PermLIS.aTilde_eq_lisCount`, `Papers.arxiv_2609_02220.PermLIS.IsBivariateDFinite`, `Papers.arxiv_2609_02220.PermLIS.IsBivariateDFinite.isDFinite_col`, `Papers.arxiv_2609_02220.PermLIS.IsBivariateDFinite.isDFinite_row`, `Papers.arxiv_2609_02220.PermLIS.IsBivariateDFiniteOn`, `Papers.arxiv_2609_02220.PermLIS.aTilde_pureN_rec`, `Papers.arxiv_2609_02220.PermLIS.aTilde_pureK_rec`, `Papers.arxiv_2609_02220.PermLIS.lisCount_isBivariateDFiniteOn_sector`, `Papers.arxiv_2609_02220.PermLIS.lisCount_isBivariateDFiniteOn_halfPlane` |
| §1 Proof of Conjecture 17 for $b_{2n,n}$ (`main.tex:105-122`) | `Papers/arxiv_2609_02220/DFiniteness.lean` | `Papers.arxiv_2609_02220.PermLIS.bTilde`, `Papers.arxiv_2609_02220.PermLIS.bTilde_sub_succ`, `Papers.arxiv_2609_02220.PermLIS.bTilde_eq_lisGeCount`, `Papers.arxiv_2609_02220.PermLIS.conjecture17Poly`, `Papers.arxiv_2609_02220.PermLIS.conjecture17Poly_last_ne_zero`, `Papers.arxiv_2609_02220.PermLIS.lisGeCount_diag_conjecture17`, `Papers.arxiv_2609_02220.PermLIS.isDFinite_lisGeCount_diag` |
| §2 Gessel's determinantal formula (Eq. (3), `main.tex:136-151`) | `Papers/arxiv_2609_02220/GesselDeterminant.lean` | `Papers.arxiv_2609_02220.PermLIS.besselEntry`, `Papers.arxiv_2609_02220.PermLIS.gesselMatrix`, `Papers.arxiv_2609_02220.PermLIS.coeff_det_gesselMatrix`, `Papers.arxiv_2609_02220.PermLIS.det_gesselMatrix_eq_mk_lisLeCount`, `Papers.arxiv_2609_02220.PermLIS.det_gesselMatrix_eq_one_add_mk_uCount`, `Papers.arxiv_2609_02220.PermLIS.besselEntryReal_evalAt_of_pos`, `Papers.arxiv_2609_02220.PermLIS.hasSum_det_gesselRealMatrix`, `Papers.arxiv_2609_02220.PermLIS.hasSum_det_besselI_of_pos`, `Papers.arxiv_2609_02220.PermLIS.det_besselI_eq_one_add_tsum_uCount_of_pos` |
| §2 Left-ideal reduction of the experimental recurrence (`main.tex:159-170, 196-198`) | `Papers/arxiv_2609_02220/Recurrences.lean` | `Papers.arxiv_2609_02220.PermLIS.expRecResidual`, `Papers.arxiv_2609_02220.PermLIS.expRecResidual_eq_linear_comb`, `Papers.arxiv_2609_02220.PermLIS.lisCount_expRec_eq` |
| §3 RSK sum, $P_m$, $D_s$, $U_s$, $R_N$, $W_{l,m}$ (Eq. (4), Eq. (5), `main.tex:213-269`) | `Papers/arxiv_2609_02220/Basic.lean` | `Papers.arxiv_2609_02220.PermLIS.consFirstRow`, `Papers.arxiv_2609_02220.PermLIS.partitionFirstRowEquiv`, `Papers.arxiv_2609_02220.PermLIS.lisCount_eq_sum_standardCount_sq`, `Papers.arxiv_2609_02220.PermLIS.lisCount_eq_sum_consFirstRow_sq`, `Papers.arxiv_2609_02220.PermLIS.PartitionSpace`, `Papers.arxiv_2609_02220.PermLIS.rimAddOp`, `Papers.arxiv_2609_02220.PermLIS.rimRemOp`, `Papers.arxiv_2609_02220.PermLIS.rimRemoval`, `Papers.arxiv_2609_02220.PermLIS.inner_rimRemOp_eq_inner_rimAddOp`, `Papers.arxiv_2609_02220.PermLIS.regElem`, `Papers.arxiv_2609_02220.PermLIS.longRowElem`, `Papers.arxiv_2609_02220.PermLIS.lisCount_eq_norm_sq_longRowElem` |
| §3 Lemmas 1–4 (`main.tex:257-422`) | `Papers/arxiv_2609_02220/RimHookOperators.lean` | `Papers.arxiv_2609_02220.PermLIS.rimRemOp_one_regElem`, `Papers.arxiv_2609_02220.PermLIS.rimAddOp_one_regElem`, `Papers.arxiv_2609_02220.PermLIS.norm_sq_eq_inv_factorial_sum_spechtChar`, `Papers.arxiv_2609_02220.PermLIS.norm_sq_rimRemOp_eq_inv_factorial_sum_spechtChar`, `Papers.arxiv_2609_02220.PermLIS.sum_norm_sq_rimRemoval_eq`, `Papers.arxiv_2609_02220.PermLIS.rimRemOp_regElem_eq_zero`, `Papers.arxiv_2609_02220.PermLIS.rimRemoval_longRowElem_eq_neg`, `Papers.arxiv_2609_02220.PermLIS.rimRemoval_one_longRowElem`, `Papers.arxiv_2609_02220.PermLIS.rimAddOp_one_longRowElem` |

## Verification

From the repository root, build and verify the umbrella target with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_02220'
```
