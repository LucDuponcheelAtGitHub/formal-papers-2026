# Non-Archimedean Brauer Oval (of Cassini) Theorem and Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-Archimedean Brauer Oval (of Cassini) Theorem and Applications*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04228 (`arXiv:2601.04228v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of K. Mahesh Krishna's paper
*Non-Archimedean Brauer Oval (of Cassini) Theorem and Applications* (`arXiv:2601.04228`), verified
solely under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external megatheorems.

Over an arbitrary non-Archimedean valued field modeled by Mathlib's `[NormedField K]
[IsUltrametricDist K]`, the paper establishes a non-Archimedean analogue of Brauer's 1947 ovals of
Cassini eigenvalue localization theorem, shows that the union of non-Archimedean Brauer ovals
refines the Nica–Sprague (2023) non-Archimedean Gershgorin disk union, proves that the
non-Archimedean Brauer oval inclusion is equivalent to the Li–Li (2025) non-Archimedean Ostrowski
nonsingularity theorem, derives upper and reciprocal lower zero-localization bounds for monic
polynomials via the Frobenius companion matrix and normalized reciprocal polynomial, and proves via
an explicit $4 \times 4$ matrix that the theorem does not extend to triples of rows or columns. All
classical Archimedean background results in Section 1 and concrete $p$-adic (`ℚ_[p]`) strict
refinement examples are formalized as well.

## Structure

- `Papers/arxiv_2601_04228.lean`: Umbrella module publicly re-exporting all leaf modules.
- `Papers/arxiv_2601_04228/Defs.lean`: Eigenvalue spectrum `matrixSpectrum`, column Gershgorin
  disks and Brauer ovals, full row/column $\ell_1$ sums and $\ell_\infty$ maxima, non-Archimedean
  off-diagonal maxima `offDiagRowMax` ($h_j(A)$) and `offDiagColMax` ($v_k(A)$), non-Archimedean
  disks and Brauer ovals, three-row/three-column regions, Frobenius companion matrix
  `frobeniusCompanion`, and normalized reciprocal polynomial `normalizedReciprocalPoly`.
- `Papers/arxiv_2601_04228/ClassicalBackground.lean`: Classical Section 1 theorems (Theorems
  1.1–1.15) over general normed fields `[NormedField K]` (including `ℂ`): Gershgorin's disk
  theorem, Frobenius eigenvalue and determinant bounds, Bell–Lagrange–Montel–Cauchy upper and lower
  bounds for polynomial zeros, Levy–Desplanques nonsingularity, Brauer's oval theorem, Ostrowski's
  nonsingularity theorem, and row/column equivalences.
- `Papers/arxiv_2601_04228/BrauerOval.lean`: Section 2 main results (Theorems 2.1–2.8): the
  Non-Archimedean Brauer Oval (of Cassini) Theorem, four non-Archimedean Brauer zero-localization
  theorems for monic polynomials, subset inclusion inside Nica–Sprague disk unions, and row/column
  equivalences with the Li–Li nonsingularity theorem.
- `Papers/arxiv_2601_04228/NonArchimedeanGershgorin.lean`: Non-Archimedean Section 1 results
  (Theorems 1.16–1.25) plus the companion-free direct ultrametric proof of Eq. (3) (the
  Nica–Sprague upper bound): Nica–Sprague disk and nonsingularity theorems and equivalences,
  non-Archimedean Frobenius eigenvalue and determinant bounds, Nica–Sprague upper and lower
  polynomial bounds, and the Li–Li nonsingularity theorem.
- `Papers/arxiv_2601_04228/Counterexamples.lean`: The $4 \times 4$ three-row/three-column
  non-extension counterexample, shared-carrier $n = 1$ boundary disproofs, and concrete $p$-adic
  (`ℚ_[p]`) strict-improvement witnesses for matrices and polynomials.

## Main Results

### Section 1: Classical and Non-Archimedean Background (`BRAUER.tex:92-544`)

| Source Item | Lean Declaration(s) |
|---|---|
| Theorem 1.1 (Gershgorin disk theorem) | `Papers.arxiv_2601_04228.gershgorin_disk_theorem` |
| Theorem 1.2 (Frobenius bounds) | `Papers.arxiv_2601_04228.frobenius_eigenvalue_bound`, `Papers.arxiv_2601_04228.frobenius_det_bound` |
| Theorem 1.3 & Eq. (1) (Bell row, Lagrange bound, and Montel upper bound) | `Papers.arxiv_2601_04228.bell_poly_row_bound`, `Papers.arxiv_2601_04228.lagrange_poly_upper_bound`, `Papers.arxiv_2601_04228.montel_poly_upper_bound` |
| Theorem 1.4 & Eq. (2) (Bell column, Bell bound, and Cauchy upper bound) | `Papers.arxiv_2601_04228.bell_poly_col_bound`, `Papers.arxiv_2601_04228.bell_poly_upper_bound`, `Papers.arxiv_2601_04228.cauchy_poly_upper_bound` |
| Theorem 1.5 (Reciprocal row / Lagrange & Montel lower bounds) | `Papers.arxiv_2601_04228.bell_poly_inv_row_bound`, `Papers.arxiv_2601_04228.lagrange_and_montel_poly_lower_bounds` |
| Theorem 1.6 (Reciprocal column / Bell & Cauchy lower bounds) | `Papers.arxiv_2601_04228.bell_poly_inv_col_bound`, `Papers.arxiv_2601_04228.bell_and_cauchy_poly_lower_bounds` |
| Theorem 1.7 (Levy–Desplanques nonsingularity) | `Papers.arxiv_2601_04228.levyDesplanques_nonsingularity` |
| Theorem 1.8 (Row Gershgorin $\leftrightarrow$ Levy–Desplanques) | `Papers.arxiv_2601_04228.gershgorin_row_iff_levyDesplanques_row` |
| Theorem 1.9 (Column Gershgorin $\leftrightarrow$ Levy–Desplanques) | `Papers.arxiv_2601_04228.gershgorin_col_iff_levyDesplanques_col` |
| Theorem 1.10 (Brauer oval theorem) | `Papers.arxiv_2601_04228.brauer_oval_theorem`, `Papers.arxiv_2601_04228.brauer_oval_theorem_fin` |
| Theorem 1.11 (Classical Brauer row polynomial zero bound) | `Papers.arxiv_2601_04228.brauer_poly_row_bound` |
| Theorem 1.12 (Classical Brauer column polynomial zero bound) | `Papers.arxiv_2601_04228.brauer_poly_col_bound` |
| Theorem 1.13 (Ostrowski nonsingularity) | `Papers.arxiv_2601_04228.ostrowski_nonsingularity_theorem`, `Papers.arxiv_2601_04228.ostrowski_nonsingularity_theorem_fin` |
| Theorem 1.14 (Row Brauer $\leftrightarrow$ Ostrowski) | `Papers.arxiv_2601_04228.brauer_row_iff_ostrowski_row` |
| Theorem 1.15 (Column Brauer $\leftrightarrow$ Ostrowski) | `Papers.arxiv_2601_04228.brauer_col_iff_ostrowski_col` |
| Theorem 1.16 (Nica–Sprague disk theorem) | `Papers.arxiv_2601_04228.nicaSprague_disk_theorem` |
| Theorem 1.17 (Nica–Sprague nonsingularity) | `Papers.arxiv_2601_04228.nicaSprague_nonsingularity` |
| Theorem 1.18 (Row Nica–Sprague disk $\leftrightarrow$ nonsingularity) | `Papers.arxiv_2601_04228.nicaSprague_row_iff_nonsingularity` |
| Theorem 1.19 (Column Nica–Sprague disk $\leftrightarrow$ nonsingularity) | `Papers.arxiv_2601_04228.nicaSprague_col_iff_nonsingularity` |
| Theorem 1.20 (Non-Archimedean Frobenius bounds) | `Papers.arxiv_2601_04228.nonArch_frobenius_eigenvalue_bound`, `Papers.arxiv_2601_04228.nonArch_frobenius_det_bound` |
| Theorem 1.21 (Nica–Sprague row & upper zero bounds) | `Papers.arxiv_2601_04228.nicaSprague_poly_row_bound`, `Papers.arxiv_2601_04228.nicaSprague_poly_upper_bound` |
| Theorem 1.22 & Eq. (3) (Nica–Sprague column & upper zero bounds) | `Papers.arxiv_2601_04228.nicaSprague_poly_col_bound`, `Papers.arxiv_2601_04228.nicaSprague_poly_upper_bound` |
| Theorem 1.23 (Nica–Sprague reciprocal row & lower zero bounds) | `Papers.arxiv_2601_04228.nicaSprague_poly_inv_row_bound`, `Papers.arxiv_2601_04228.nicaSprague_poly_lower_bound` |
| Theorem 1.24 (Nica–Sprague reciprocal column & lower zero bounds) | `Papers.arxiv_2601_04228.nicaSprague_poly_inv_col_bound`, `Papers.arxiv_2601_04228.nicaSprague_poly_lower_bound` |
| Direct proof of Eq. (3) (Nica–Sprague upper bound, `BRAUER.tex:513-530`) | `Papers.arxiv_2601_04228.nicaSprague_poly_upper_bound_direct` |
| Theorem 1.25 (Li–Li nonsingularity) | `Papers.arxiv_2601_04228.liLi_nonsingularity_theorem`, `Papers.arxiv_2601_04228.liLi_nonsingularity_theorem_fin` |

### Section 2: Non-Archimedean Brauer Oval Theorem and Applications (`BRAUER.tex:550-797`)

| Source Item | Lean Declaration(s) |
|---|---|
| Theorem 2.1 (Non-Archimedean Brauer Oval Theorem) | `Papers.arxiv_2601_04228.nonArch_brauer_oval_theorem`, `Papers.arxiv_2601_04228.nonArch_brauer_oval_theorem_fin` |
| Theorem 2.2 (Row Brauer polynomial zero bound) | `Papers.arxiv_2601_04228.nonArch_brauer_poly_row_bound` |
| Theorem 2.3 (Column Brauer polynomial zero bound) | `Papers.arxiv_2601_04228.nonArch_brauer_poly_col_bound` |
| Theorem 2.4 (Reciprocal row Brauer polynomial zero bound) | `Papers.arxiv_2601_04228.nonArch_brauer_poly_inv_row_bound` |
| Theorem 2.5 (Reciprocal column Brauer polynomial zero bound) | `Papers.arxiv_2601_04228.nonArch_brauer_poly_inv_col_bound` |
| Three-row/three-column non-extension (`BRAUER.tex:690-703`) | `Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeRowRegion_counterexample`, `Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeColRegion_counterexample` |
| Theorem 2.6 (Refinement of Nica–Sprague disk union) | `Papers.arxiv_2601_04228.nonArch_brauer_subset_nicaSprague` |
| Theorem 2.7 (Row Brauer $\leftrightarrow$ Li–Li) | `Papers.arxiv_2601_04228.nonArch_brauer_row_iff_liLi_row` |
| Theorem 2.8 (Column Brauer $\leftrightarrow$ Li–Li) | `Papers.arxiv_2601_04228.nonArch_brauer_col_iff_liLi_col` |
| Concrete $p$-adic (`ℚ_[p]`) strict refinement & Li–Li witnesses | `Papers.arxiv_2601_04228.padic_nonArchRowOval_ssubset_nonArchRowDisk`, `Papers.arxiv_2601_04228.padic_liLi_unit_not_nicaSprague_diagDom`, `Papers.arxiv_2601_04228.padic_brauer_poly_strict_refinement` |

## Formalization Notes

### Matrix Order Hypothesis ($n \ge 2$) in Pairwise Oval and Nonsingularity Theorems

In `BRAUER.tex:281-290` (Theorem 1.10), `BRAUER.tex:322-332` (Theorem 1.13),
`BRAUER.tex:532-543` (Theorem 1.25), and `BRAUER.tex:553-563` (Theorem 2.1), the pairwise index
condition $j \neq k$ implicitly assumes matrix order $n \ge 2$ (used explicitly in the proof on
`BRAUER.tex:573`: "Now choose $1 \le k \le n$ with $k \neq j$"). At $n = 1$, there are no distinct
pairs $(j, k)$, so the union of Brauer ovals is empty while every $1 \times 1$ matrix has a
nonempty spectrum, and the $1 \times 1$ zero matrix vacuously satisfies $\forall j \neq k$ while
failing to be invertible.

`Counterexamples.lean` records the shared-carrier $n = 1$ negated universal disproofs
`Papers.arxiv_2601_04228.not_forall_nat_brauer_oval_inclusion`,
`Papers.arxiv_2601_04228.not_forall_nat_ostrowski_nonsingularity`,
`Papers.arxiv_2601_04228.not_forall_nat_nonArch_brauer_oval_inclusion`, and
`Papers.arxiv_2601_04228.not_forall_nat_liLi_nonsingularity`, paired with the sharp `[Nontrivial
ι]` / `2 ≤ n` theorems in `ClassicalBackground.lean`, `BrauerOval.lean`, and
`NonArchimedeanGershgorin.lean`. By contrast, the equivalence theorems (`BRAUER.tex:334, 348, 742,
783`) hold unconditionally for every $n \in \mathbb{N}$ (at $n = 1$, both sides of the equivalence
are false).

### Three-Row Region Value (`{1}` vs. `{0}`) in the $4 \times 4$ Non-Extension Example

In `BRAUER.tex:690-703`, for the $4 \times 4$ matrix $A = \mathrm{diag}(\begin{pmatrix} 1 & 1 \\ 1
& 1 \end{pmatrix}, 1, 1)$ (`Papers.arxiv_2601_04228.threeRowCounterexampleMatrix`), every
diagonal entry equals $1$ and $h_1(A) = h_2(A) = 1$, $h_3(A) = h_4(A) = 0$. Consequently, for every
triple of distinct indices $(j, k, l)$, the product $h_j(A) h_k(A) h_l(A)$ vanishes and the
defining inequality is $|z - 1|^3 \le 0$, so the union of three-row regions equals $\{1\}$ rather
than the right-hand side `= {0}` printed on `BRAUER.tex:702`.

`Counterexamples.lean` proves both the exact identity
`Papers.arxiv_2601_04228.iUnion_nonArchThreeRowRegion_counterexample_eq_singleton_one` and the
disproof of `{0}` in
`Papers.arxiv_2601_04228.iUnion_nonArchThreeRowRegion_counterexample_ne_singleton_zero`, and
verifies that since $0 \in \sigma(A) = \{0, 1, 2\}$ and $0 \notin \{1\}$, the paper's mathematical
conclusion $\sigma(A) \not\subseteq \bigcup_{j,k,l\text{ distinct}} R_{j,k,l}(A)$ holds over every
normed field (`Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeRowRegion_counterexample`
and `Papers.arxiv_2601_04228.not_matrixSpectrum_subset_threeColRegion_counterexample`).

### Minor Typographical Conventions in the Source Preprint

- `BRAUER.tex:236` (Theorem 1.6, Cauchy lower bound): writes $|a_1|, \dots, |a_{n-1}|$ for the
  polynomial coefficients $|c_1|, \dots, |c_{n-1}|$; formalized with `p.coeff j` in
  `Papers.arxiv_2601_04228.bell_and_cauchy_poly_lower_bounds`.
- `BRAUER.tex:466` (Theorem 1.22): writes $|c_o|$ for $|c_0|$; formalized with `‖p.coeff 0‖` in
  `Papers.arxiv_2601_04228.nicaSprague_poly_col_bound`.
- `BRAUER.tex:610-612` (proof of Theorem 2.1): writes $a_{k,p}$ in place of $a_{k,q}$ inside
  $\max_{1 \le q \le n,\, q \neq k}$; the statement of Theorem 2.1 is unaffected.
- `BRAUER.tex:726, 738` (proof of Theorem 2.6): writes $v_l(A)$ in place of $h_l(A)$ on the right
  of the first inclusion's proof; the theorem statement (`BRAUER.tex:706-714`) states both row
  ($h_j$) and column ($v_j$) inclusions accurately and is formalized as stated in
  `Papers.arxiv_2601_04228.nonArch_brauer_subset_nicaSprague`.
