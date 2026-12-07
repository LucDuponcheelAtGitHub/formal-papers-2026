# Atoms in the Semigroup of Non-Negative Integer Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Atoms in the Semigroup of Non-Negative Integer Matrices* (`arXiv:2606.14914`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source audited: `Atoms_in_Matrix_Semigroups.tex` (`arXiv:2606.14914`, dated `2026-06-12`).

Four compiled statement or formula discrepancies were observed during formalization; each has a compiling Lean counterexample inside `Papers.arxiv_2606_14914` and a sharp amended theorem proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Boundary Case `n = 0` in the Ponomarenko Atom Family (Sections 1 & 5)

- **Source location**: Section 1 (`Atoms_in_Matrix_Semigroups.tex:140`) and Section 5 (`Atoms_in_Matrix_Semigroups.tex:396`) (`arXiv:2606.14914`).
- **Source claim**: The matrices $\begin{pmatrix} 2^n + 1 & 2^n - 1 \\ 2^n - 1 & 2^n + 1 \end{pmatrix}$ are atoms in $M_2(\mathbb{N}_0)^\bullet$ for all $n \in \mathbb{N}_0$.
- **Note**: At $n = 0$, the matrix is $\begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$, whose adjacent entries satisfy $\gcd(2, 0) = 2 \neq 1$, so it does not belong to $\mathcal{B}^*$. Consequently Theorem 5.1 does not apply, and the matrix factors nontrivially in $M_2(\mathbb{N}_0)^\bullet$ as
  $$\begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$$
  into two non-units. (Under the index convention $n \ge 1$, the entries $2^n + 1$ and $2^n - 1$ are odd and differ by $2$, hence coprime, and every matrix in the family is an atom.)
- **Lean counterexample**: `Papers.arxiv_2606_14914.erratum_ponomarenko_zero_not_irreducible` in `Papers/arxiv_2606_14914/Bisymmetric.lean` proves that `bisymM2 (2 ^ 0 + 1) (2 ^ 0 - 1) _` equals `mk2 2 0 0 1 _ * mk2 1 0 0 2 _`, lies outside `bisymStarSet`, and is not irreducible.
- **Formalized statement**: `Papers.arxiv_2606_14914.ponomarenko_mem_bisymStarSet` and `Papers.arxiv_2606_14914.ponomarenko_atom` prove membership in `bisymStarSet` and irreducibility in `M2NatNz` for all $n \ge 1$.

---

### 2. Omitted Non-Unit Hypothesis in Determinant Exclusion (Section 4, Lemma 4.2)

- **Source location**: Section 4, Lemma 4.2 (`Atoms_in_Matrix_Semigroups.tex:270-291`) (`arXiv:2606.14914`).
- **Source claim**: If $X \in M_2(\mathbb{N}_0)^\bullet$ is doubly-balanced and has relatively prime adjacent entries, then $|\det(X)| \notin \{1, 2, 4\}$.
- **Note**: Both units $I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfy the stated hypotheses: neither row nor column dominates the other (so both are doubly-balanced) and $\gcd(1 \cdot 1, 0 \cdot 0) = 1$ (so both have relatively prime adjacent entries), yet $|\det(I)| = |\det(J)| = 1 \in \{1, 2, 4\}$. The proof implicitly assumes no entry is zero (equivalently, that $X$ is not a unit, since `isUnit_of_doublyBalanced_relPrime_has_zero` shows $I$ and $J$ are the only doubly-balanced matrices with relatively prime adjacent entries that have a zero entry).
- **Lean counterexample**: `Papers.arxiv_2606_14914.erratum_det124_units` in `Papers/arxiv_2606_14914/DeterminantAtoms.lean` proves `DoublyBalanced`, `RelPrimeAdjacent`, and `absDet = 1` for both `1` and `exchangeMatrix`.
- **Formalized statement**: `Papers.arxiv_2606_14914.lem_det_not_1_2_4` adds `¬IsUnit X` and proves `absDet X ≠ 1 ∧ absDet X ≠ 2 ∧ absDet X ≠ 4`. (Note that Theorems 4.3 and 4.4 remain true as stated because their determinant hypotheses automatically exclude units.)

---

### 3. Omitted Minimum-Entry Lower Bound for Units (Section 7, Theorem 7.1)

- **Source location**: Section 1 (`Atoms_in_Matrix_Semigroups.tex:120`) and Section 7, Theorem 7.1 (`Atoms_in_Matrix_Semigroups.tex:508-510`) (`arXiv:2606.14914`).
- **Source claim**: Let $X = \begin{pmatrix} x & y \\ y & x \end{pmatrix} \in \mathcal{B}^*$ with $\min\{x, y\} \le 4000$. If $X$ and its associate $\begin{pmatrix} y & x \\ x & y \end{pmatrix}$ do not appear in the factorable list, then $X$ is an atom.
- **Note**: When $\min\{x, y\} = 0$, the condition $X \in \mathcal{B}^*$ ($\gcd(x, y) = 1$) gives the two units $I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Both have $\min\{x, y\} = 0 \le 4000$, neither appears in the search loop (`FOR AC in 1 to x-1`) or non-atom tables, and neither is an atom (both are units).
- **Lean counterexample**: `Papers.arxiv_2606_14914.erratum_algorithm_min_zero_units` in `Papers/arxiv_2606_14914/FactorSearch.lean` verifies `bisymM2 1 0 = 1`, `bisymM2 0 1 = exchangeMatrix`, membership in `bisymStarSet`, `min = 0`, empty `bisymSearchList`, `IsUnit`, and `¬Irreducible`.
- **Formalized statement**: `Papers.arxiv_2606_14914.thm_algorithm` and `Papers.arxiv_2606_14914.appendix_classification_bisymStar` include `1 ≤ min (X.1 0 0) (X.1 0 1)` (equivalently `¬IsUnit X`).

---

### 4. Sign Typo in Section 7 Factor-Search Pseudocode

- **Source location**: Section 7 (`Atoms_in_Matrix_Semigroups.tex:500`) (`arXiv:2606.14914`).
- **Source claim**: The pseudocode loop computes `DEFINE y=a*d-b*c` after setting `AC + BD = x`, `c = AC/a`, `d = BD/b`.
- **Note**: Matrix multiplication $\begin{pmatrix} a & b \\ b & a \end{pmatrix} \begin{pmatrix} c & d \\ d & c \end{pmatrix} = \begin{pmatrix} ac + bd & ad + bc \\ bc + ad & bd + ac \end{pmatrix}$ yields $y = ad + bc$, as stated in `Atoms_in_Matrix_Semigroups.tex:480` (and as reflected in Tables 1 and 2 of Appendix A). With $y = ad - bc$, at $x = 4$, every positive solution to $ac + bd = 4$ satisfies $ad - bc < 4$, so the condition `x < y` is never met and the non-atom $\begin{pmatrix} 4 & 5 \\ 5 & 4 \end{pmatrix} = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix} \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ is missed.
- **Lean counterexample**: `Papers.arxiv_2606_14914.erratum_algorithm_pseudocode_sign` in `Papers/arxiv_2606_14914/FactorSearch.lean` proves `bisymM2 4 5 ∈ bisymStarSet`, `bisymM2 4 5 = bisymM2 1 2 * bisymM2 2 1`, `¬Irreducible (bisymM2 4 5)`, and `(a : ℤ) * d - (b : ℤ) * c < 4` for all `a, b, c, d ≥ 1` with `a * c + b * d = 4`.
- **Amended definition and theorem**: `hasBisymFactorization` and `bisymSearchList` use `a * d + b * c`, and `thm_algorithm` proves soundness and completeness for all $x \ge 1$.

## Source & Attribution

- **Title**: *Atoms in the Semigroup of Non-Negative Integer Matrices*
- **Author(s)**: Lindsay Dever, Eva G. Goedhart, Gregory S. Heilbrunn, Tony W. H. Wong
- **Copyright**: Copyright © 2026 Lindsay Dever, Eva G. Goedhart, Gregory S. Heilbrunn, Tony W. H. Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14914 (`arXiv:2606.14914v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all definitions, theorems, propositions, lemmas, corollaries, and examples from Sections 1–7 and Appendix A of `Atoms_in_Matrix_Semigroups.tex` (`arXiv:2606.14914`), including:
  - the monoid `M2NatNz` ($M_2(\mathbb{N}_0)^\bullet$), cancellativity, units ($I, J$), associates, `RelPrimeAdjacent`, `IsDivisorClosed`, $\mathcal{B}$, $\mathcal{B}^*$, and `DoublyBalanced`;
  - Baeth et al. atom classes (parts 1–4), atomicity of $M_2(\mathbb{N}_0)^\bullet$, balanced-factor properties, positivity of nontrivial factors, and the atomic bookends theorem;
  - minimum-entry determinant lower bounds and determinant-based atom criteria ($p, 2p, 4p, 16, 32$);
  - divisor-closedness of $\mathcal{B}^*$ and an unconditional proof of irreducibility for the Ponomarenko family ($n \ge 1$);
  - general and bisymmetric upper bounds on factorable matrices (with explicit sharpness witnesses) and the resulting infinite classes of atoms;
  - exact soundness and completeness of the Section 7 bisymmetric factor-search algorithm for all $x \ge 1$, together with a formal kernel verification of all Appendix A tables for $1 \le \min(x, y) \le 42$.
- **External data note**: The external Mendeley dataset cited for $43 \le \min(x, y) \le 4000$ is not included in the arXiv LaTeX source; the factor-search algorithm (`thm_algorithm`) is proved sound and complete for every $x \ge 1$, and all factorizations and atom classifications printed in the paper (`1 ≤ min(x, y) ≤ 42`) are verified formally in Lean.

## Source-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Eq. (1), $T$, $\mathcal{B}$, $\mathcal{B}^*$) | `Basic.lean` | `intDet`, `m2NatNz`, `M2NatNz`, `absDet`, `IsCancelMul`, `isUnit_m2NatNz_iff`, `IsAssociate`, `RelPrimeAdjacent`, `IsDivisorClosed`, `bisymSubmonoid`, `bisymStarSet`, `consecutiveSubmonoid`, `example_eq1factor`, `not_isDivisorClosed_bisymSubmonoid`, `example_bisymStar_not_mul_closed`, `not_irreducible_bisymM2_5_4`, `DoublyBalanced` |
| Sec. 1 (Theorem 1.1 (1)–(3)), Sec. 3 (Proposition 3.1, Proposition 3.2, Lemma 3.3, Corollary 3.4) | `Preliminary.lean` | `theoremBaethAtoms_part1`, `theoremBaethAtoms_part2`, `theoremBaethAtoms_part3`, `prop_baeth_atoms`, `doublyBalanced_relPrime_of_irreducible_pos`, `prop_balanced`, `lemma_no_zeroes`, `cor_bookends` |
| Sec. 1 (Theorem 1.1 (4)), Sec. 2 (atomicity), Sec. 4 (Lemma 4.1, Lemma 4.2, Theorem 4.3, Theorem 4.4) | `DeterminantAtoms.lean` | `theoremBaethAtoms_part4`, `entrySum`, `exists_atomic_factorization`, `minEntry`, `lem_det_min`, `erratum_det124_units`, `lem_det_not_1_2_4`, `thm_absdet_p_2p_4p`, `thm_absdet_16_32` |
| Sec. 5 (Theorem 5.1, Ponomarenko family) | `Bisymmetric.lean` | `thm_bisym_factors`, `isDivisorClosed_bisymStarSet`, `irreducible_in_bisymStarSet_iff`, `erratum_ponomarenko_zero_not_irreducible`, `ponomarenko_mem_bisymStarSet`, `ponomarenko_atom` |
| Sec. 6 (Theorem 6.1, Corollary 6.2, Theorem 6.3, Corollary 6.4) | `UpperBounds.lean` | `thm_wxyz_upper_bound`, `cor_upper_bound_atoms`, `thm_upper_bound_bisym`, `thm_upper_bound_bisym_sharp`, `exists_sharp_upper_bound_bisym`, `cor_bound_bisym` |
| Sec. 7 (Theorem 7.1) & App. A (Table 1, Table 2) | `FactorSearch.lean` | `hasBisymFactorization`, `hasBisymFactorizationHalf`, `bisymSearchList`, `thm_algorithm`, `bisymM2_1_2_3_irreducible`, `bisymM2_6_irreducible`, `erratum_algorithm_min_zero_units`, `erratum_algorithm_pseudocode_sign`, `nonAtomsTable1`, `nonAtomsTable2`, `table1_factorizations`, `appendix_classification_bisymM2`, `appendix_classification_bisymStar` |
