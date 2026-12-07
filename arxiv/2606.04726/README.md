# On Centrally Essential Subrings of Formal Triangular Matrix Rings (`arXiv:2606.04726v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Remark 1.1 (off-diagonal containment hypothesis `hoff`)

- **Source location**: Oleg Lyubimtsev and Askar Tuganbaev, *"On Centrally Essential Subrings of Formal Triangular Matrix Rings"*, `arXiv:2606.04726v1`, Section 1, p. 2 (`LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex`, line 71).
- **Note**: Remark 1.1 states that if $K$ is a centrally essential subring of $T(R, M)$, then $Z(M) = \{m \in M \mid \begin{pmatrix} a & m \\ 0 & b \end{pmatrix} \in Z(K)\} \neq 0$, and its proof evaluates central essentiality on the strictly upper-triangular matrix $\begin{pmatrix} 0 & m \\ 0 & 0 \end{pmatrix} \in K$ for a nonzero $m \in M$. Without an assumption that $K$ contains these off-diagonal matrices, the statement does not hold in general (for example, the diagonal subring $K = \mathrm{diag}(\mathbb{Z}) \le T(\mathbb{Z}, \mathbb{Z})$ is commutative and hence centrally essential, yet $Z(M) = 0$).
- **Adjusted formulation (`Papers/arxiv_2606_04726/TriangularMatrix.lean`)**: `exists_mem_centralModuleProjection_ne_zero` includes the explicit hypothesis `hoff : ∀ m : M, ⟨0, m, 0⟩ ∈ K`, matching the matrix used in the paper's argument.

### 2. Theorem 1.2 (subring containment hypotheses `hoff`, `hdiag`, and central symmetry `[IsCenterCentral R M]`)

- **Source location**: `arXiv:2606.04726v1`, Section 1, p. 2, and Section 2 (2.2), pp. 3–5.
- **Note**: Theorem 1.2 states that a unital subring $K$ of $T(R, M)$ is centrally essential if and only if $K = K(R, M, I)$ for the associated ideal $I$ and conditions (1) and (2) hold. Two additional hypotheses are required for the equivalence:
  - **Off-diagonal and diagonal containment (`hoff`, `hdiag`)**: For a general unital subring $K \le T(R, M)$, central essentiality alone does not force $K$ to have the form $K(R, M, I)$ unless $K$ contains all strictly upper-triangular matrices $\begin{pmatrix} 0 & m \\ 0 & 0 \end{pmatrix}$ (`hoff`) and all equal-diagonal matrices $\begin{pmatrix} r & 0 \\ 0 & r \end{pmatrix}$ (`hdiag`). Without these hypotheses, $K = \mathrm{diag}(\mathbb{Z}) \le T(\mathbb{Z}, \mathbb{Z})$ and $\mathbb{Z} \ltimes \mathbb{Q} \le T(\mathbb{Q}, \mathbb{Q})$ are centrally essential unital subrings that are not of the form $K(R, M, I)$.
  - **Central symmetry (`[IsCenterCentral R M]`)**: The equivalence requires that elements of the center $Z(R)$ act symmetrically on $M$, i.e., $zm = mz$ for all $z \in Z(R)$ and $m \in M$. Without `[IsCenterCentral R M]`, taking $R = \mathbb{F}_2[x, y]/(x^2, xy, y^2)$ with $M = R$ twisted by the involution $x \leftrightarrow y$ and $I = 0$ refutes the characterization.
- **Adjusted formulation (`Papers/arxiv_2606_04726/TriangularMatrix.lean`)**: `isCentrallyEssential_triangularIdealSubring_iff` assumes `[IsCenterCentral R M]`, and `isCentrallyEssential_subring_upperTriangular2_iff` assumes `hoff`, `hdiag`, and `[IsCenterCentral R M]`.

### 3. Corollary 1.3 (central symmetry `[IsCentralScalar R M]`)

- **Source location**: `arXiv:2606.04726v1`, Section 1, p. 2.
- **Note**: Over a commutative ring $R$, the center $Z(R)$ equals $R$, so the central-symmetry convention $zm = mz$ ($z \in Z(R)$) of Theorem 1.2 specializes to `[IsCentralScalar R M]` ($rm = mr$ for all $r \in R$, $m \in M$). Without `[IsCentralScalar R M]`, the same twisted trivial extension over $R = \mathbb{F}_2[x, y]/(x^2, xy, y^2)$ satisfies $\mathrm{Ann}_0 M = 0 \le_e 0$ and $\mathrm{Ann}_M 0 = M \le_e M$, yet $K(R, M, 0)$ is not centrally essential.
- **Adjusted formulation (`Papers/arxiv_2606_04726/Corollaries.lean`)**: `isCentrallyEssential_triangularIdealSubring_commRing_iff` assumes `[IsCentralScalar R M]`.

### 4. Corollary 1.4 (`I = 0` boundary case and `[IsCentralScalar R M]`)

- **Source location**: `arXiv:2606.04726v1`, Section 1, p. 2 (`LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex`, line 102).
- **Note**: Corollary 1.4 states that for a commutative domain $R$, the subring $K = K(R, M, I)$ of $T(R, M)$ is centrally essential if and only if $\mathrm{Ann}_I M \neq 0$ and $\mathrm{Ann}_M I \le_e M$.
  - **Boundary case `I = 0`**: When $I = 0$ (the trivial extension $K(R, M, 0) \cong R \ltimes M$ of Corollary 1.6), we have $\mathrm{Ann}_0 M = 0$, so the strict condition $\mathrm{Ann}_I M \neq 0$ fails; however, for any symmetric $R$-bimodule $M$ (in particular, $R = \mathbb{Z}$, $M = \mathbb{Z}$, $I = 0$), the subring $K(\mathbb{Z}, \mathbb{Z}, 0) \cong \mathbb{Z} \ltimes \mathbb{Z}$ is commutative and hence centrally essential, while $\mathrm{Ann}_{\mathbb{Z}}(0) = \mathbb{Z} \le_e \mathbb{Z}$.
  - **Central symmetry (`[IsCentralScalar R M]`)**: As in Corollary 1.3, symmetric $R$-action on $M$ is needed (for example, $R = \mathbb{Z}[i]$ with $I = (3)$ and $M = \mathbb{Z}[i]/(3)$ twisted by complex conjugation has $I \neq 0$, $\mathrm{Ann}_I M = I \neq 0$, and $\mathrm{Ann}_M I = M \le_e M$, yet $K(R, M, I)$ is not centrally essential).
- **Formalized counterexample & adjusted formulation (`Papers/arxiv_2606_04726/Corollaries.lean`)**:
  - For $I \neq \perp$, `isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot` proves the exact stated equivalence `IsCentrallyEssential (triangularIdealSubring R M I) ↔ annIdealMod M I ≠ ⊥ ∧ IsEssential (annModIdeal M I)`.
  - Across all two-sided ideals $I$ (including $I = \perp$), `isCentrallyEssential_triangularIdealSubring_domain_iff` proves the sharp equivalence
    $$\mathrm{IsCentrallyEssential}(K(R, M, I)) \iff (I = 0 \lor \mathrm{Ann}_I M \neq 0) \land \mathrm{Ann}_M I \le_e M.$$
  - `erratum_corollary14_counterexample` proves `IsCentrallyEssential (triangularIdealSubring ℤ ℤ ⊥) ∧ annIdealMod ℤ (⊥ : TwoSidedIdeal ℤ) = ⊥` on the commutative domain `ℤ` and symmetric bimodule `ℤ`, providing a counterexample to the literal necessity of $\mathrm{Ann}_I M \neq 0$ when $I = 0$.

### 5. Corollary 1.5 (proved unconditionally without `[IsCentralScalar R M]`)

- **Source location**: `arXiv:2606.04726v1`, Section 1, p. 2.
- **Formalization note (`Papers/arxiv_2606_04726/Corollaries.lean`)**: Unlike Corollaries 1.3 and 1.4, `commRing_triangularIdealSubring_of_field` does **not** assume `[IsCentralScalar R M]`: central essentiality of $K(R, M, I)$ over a field $R$ with nontrivial $M$ already forces $I = 0$ (otherwise $K = T(R, M)$ is not centrally essential) and directly forces $rm = mr$ for all $r \in R$ and $m \in M$, making $K$ commutative unconditionally.

### 6. Corollary 1.6 (central symmetry `[IsCenterCentral R M]`)

- **Source location**: `arXiv:2606.04726v1`, Section 1, p. 3.
- **Note**: Corollary 1.6 specializes Theorem 1.2 at $I = 0$ to characterize when the trivial extension $\Lambda = R \ltimes M$ is centrally essential. As in Theorem 1.2, the equivalence requires central symmetry `[IsCenterCentral R M]`; without it, $R = \mathbb{F}_2[x, y]/(x^2, xy, y^2)$ with $M = R$ twisted by $x \leftrightarrow y$ refutes the stated equivalence.
- **Adjusted formulation (`Papers/arxiv_2606_04726/Corollaries.lean`)**: `isCentrallyEssential_trivSqZeroExt_iff` explicitly assumes `[IsCenterCentral R M]`.

### 7. Lemma 2.1 (central symmetry `[IsCenterCentral R M]`)

- **Source location**: `arXiv:2606_04726v1`, Section 2, p. 3.
- **Note**: Lemma 2.1 describes the center $Z(K)$ of $K = K(R, M, I)$. In the proof, passing from $am' + mb' = a'm + m'b$ (with $a, b \in Z(R)$) to $(a - b)m' = a'm - mb'$ implicitly uses $m'b = bm'$ for central elements $b \in Z(R)$. Without `[IsCenterCentral R M]`, the description of $Z(K)$ fails (for instance, on $R = \mathbb{Z} \times \mathbb{Z}$ with a bimodule action twisting the two factors).
- **Adjusted formulation (`Papers/arxiv_2606_04726/TriangularMatrix.lean`)**: `mem_center_triangularIdealSubring_iff` explicitly assumes `[IsCenterCentral R M]`.

### 8. Remark 4.4 (standing nontriviality `[Nontrivial R]`)

- **Source location**: `arXiv:2606.04726v1`, Section 4, p. 8.
- **Formalization note (`Papers/arxiv_2606_04726/Examples.lean`)**: `isCentrallyEssential_cifc_triangular` assumes only the paper's standing nonzero-identity hypothesis `[Nontrivial R]` (Section 1, p. 1), without needing an extra `I ≠ ⊤` restriction (when $I = \top$, centrality of $I$ makes $R$ commutative and $R/I = 0$, so $K(R, R/I, I)$ is nontrivial commutative and hence centrally essential; when $I \neq \top$, $R/I$ is nontrivial and Theorem 1.2 applies).

### 9. Example 4.8 (nilpotent-socle and Artinian uniserial local rings)

- **Source location**: `arXiv:2606.04726v1`, Section 4, pp. 8–9.
- **Formalization note (`Papers/arxiv_2606_04726/Examples.lean`)**: Both the general nilpotent-ideal characterization `isCentrallyEssential_uniserial_artinian_local` (assuming $J^n = 0$, $J^{n-1} \neq 0$, and $J^{n-1} \le L$ for all nonzero ideals $L$) and the literal Artinian uniserial theorem `isCentrallyEssential_of_isArtinianRing_uniserial` (assuming `[CommRing R]`, `[IsArtinianRing R]`, ideal comparability `∀ A B : Ideal R, A ≤ B ∨ B ≤ A`, and nontrivial Jacobson radical `Ring.jacobson R`) are formalized, alongside the concrete $\mathbb{Z}_{p^k}$ specialization (`isCentrallyEssential_example48ZModSubring`, `not_commRing_example48ZModSubring`, `card_example48ZModSubring_two_three`).

## Source & Attribution

- **Title**: *On Centrally Essential Subrings of Formal Triangular Matrix Rings*
- **Author(s)**: Oleg Lyubimtsev, Askar Tuganbaev
- **Copyright**: Copyright © 2026 Oleg Lyubimtsev, Askar Tuganbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04726 (`arXiv:2606.04726v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Oleg Lyubimtsev and Askar Tuganbaev, *"On Centrally Essential Subrings of Formal Triangular Matrix Rings"* (`arXiv:2606.04726v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, remarks, lemmas, theorems, corollaries, and examples in `arXiv:2606.04726v1` are formalized inside `namespace Papers.arxiv_2606_04726` across six Lean 4 submodules:

- **Section 1 & Section 2 (`Basic.lean`, `TriangularMatrix.lean`, `Corollaries.lean`)**: centrally essential rings (`IsCentrallyEssential`), essential submodules (`IsEssential`), formal triangular matrix rings `T(R, S, M)` and `T(R, M)` (`FormalTriangularMatrix`, `UpperTriangular2`), non-central-essentiality of `T(R, M)` for nontrivial bimodules (`not_isCentrallyEssential_upperTriangular2`), ideal-determined subrings `K(R, M, I)` (`triangularIdealSubring`), Remark 1.1 (`centralModuleProjection`, `exists_mem_centralModuleProjection_ne_zero`), Lemma 2.1 (`mem_center_triangularIdealSubring_iff`), Theorem 1.2 (`isCentrallyEssential_triangularIdealSubring_iff`, `isCentrallyEssential_subring_upperTriangular2_iff`), and Corollaries 1.3–1.6 (`isCentrallyEssential_triangularIdealSubring_commRing_iff`, `isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot`, `isCentrallyEssential_triangularIdealSubring_domain_iff`, `commRing_triangularIdealSubring_of_field`, `isCentrallyEssential_trivSqZeroExt_iff`).
- **Section 1 & Section 3 (`MatrixSubring.lean`)**: the `3 × 3` matrix subrings `H_{(s,t)}(R)` (`hSubring`), Lemma 3.1 (`mem_center_hSubring_iff`), Lemma 3.2 (`isCentrallyEssential_of_hSubring`), Lemma 3.3 (`exists_center_mul_mem_center_hSubring_cases`), Lemma 3.4 (`exists_center_mul_mem_center_pair`, `exists_center_mul_mem_center_nonZeroDivisors`), and Theorem 1.7 (`isCentrallyEssential_hSubring_iff`).
- **Section 4 (`Examples.lean`, `FreeAlgebraExample.lean`)**: Remark 4.1 (`isCentrallyEssential_of_central_ideal_nonZeroDivisor`), Remark 4.2 including a self-contained proof of Markov–Tuganbaev (2019, Proposition 2.8) (`commRing_of_isSemiprimeRing_of_isCentrallyEssential`, `commRing_iff_exists_central_ideal_nonZeroDivisor`, `commRing_iff_exists_ne_bot_central_ideal_of_isDomain`), Example 4.3 (`example43Subring`, `not_commRing_example43Subring`, `isCentrallyEssential_example43Subring`), Remark 4.4 (`isCentrallyEssential_cifc_triangular`), Example 4.5 (`example45Ring`, `example45Ideal`, `not_isCentrallyEssential_example45Ring`, `isCentrallyEssential_example45Triangular`), Remark 4.6 (`not_isField_example45Quotient`), Example 4.7 (`example47Subring`, `not_isCentrallyEssential_example47Subring`), and Example 4.8 (`isCentrallyEssential_uniserial_artinian_local`, `isCentrallyEssential_of_isArtinianRing_uniserial`, `example48ZModSubring`, `isCentrallyEssential_example48ZModSubring`, `not_commRing_example48ZModSubring`, `card_example48ZModSubring_two_three`).

See `## Formalization Notes` for the explicit hypotheses and boundary refinements across Remark 1.1, Theorem 1.2, Corollaries 1.3–1.6, Lemma 2.1, Remark 4.4, and Example 4.8.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (definitions) | `Papers/arxiv_2606_04726/Basic.lean` | `IsCentrallyEssential`, `IsEssential`, `FormalTriangularMatrix`, `UpperTriangular2`, `not_isCentrallyEssential_upperTriangular2`, `triangularIdealSubring`, `diagonalSubring`, `trivSqZeroExtEquivDiagonalSubring`, `idealCenterSubmodule`, `centerSubmodule`, `annIdealMod`, `annModIdeal`, `centralizerSubmodule`, `centralAnnSubmodule`, `annRingTwoSidedIdeal`, `annIdealCenter` |
| Section 1 & Section 2 (Remark 1.1, Lemma 2.1, Theorem 1.2) | `Papers/arxiv_2606_04726/TriangularMatrix.lean` | `IsCenterCentral`, `centralModuleProjection`, `exists_mem_centralModuleProjection_ne_zero`, `mem_center_triangularIdealSubring_iff`, `isCentrallyEssential_triangularIdealSubring_iff`, `isCentrallyEssential_subring_upperTriangular2_iff` |
| Section 1 (Corollaries 1.3–1.6) | `Papers/arxiv_2606_04726/Corollaries.lean` | `isCentrallyEssential_triangularIdealSubring_commRing_iff`, `isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot`, `isCentrallyEssential_triangularIdealSubring_domain_iff`, `erratum_corollary14_counterexample`, `commRing_triangularIdealSubring_of_field`, `isCentrallyEssential_trivSqZeroExt_iff` |
| Section 1 & Section 3 (Lemma 3.1–3.4, Theorem 1.7) | `Papers/arxiv_2606_04726/MatrixSubring.lean` | `hSubring`, `mkHMatrix`, `mem_center_hSubring_iff`, `isCentrallyEssential_of_hSubring`, `exists_center_mul_mem_center_hSubring_cases`, `exists_center_mul_mem_center_pair`, `exists_center_mul_mem_center_nonZeroDivisors`, `isCentrallyEssential_hSubring_iff` |
| Section 4 (Remarks 4.1–4.2, 4.4; Examples 4.3, 4.7–4.8) | `Papers/arxiv_2606_04726/Examples.lean` | `isCentrallyEssential_of_central_ideal_nonZeroDivisor`, `commRing_of_isSemiprimeRing_of_isCentrallyEssential`, `commRing_iff_exists_central_ideal_nonZeroDivisor`, `commRing_iff_exists_ne_bot_central_ideal_of_isDomain`, `example43Subring`, `not_commRing_example43Subring`, `isCentrallyEssential_example43Subring`, `isCentrallyEssential_cifc_triangular`, `example47Subring`, `not_isCentrallyEssential_example47Subring`, `isCentrallyEssential_uniserial_artinian_local`, `isCentrallyEssential_of_isArtinianRing_uniserial`, `example48ZModSubring`, `isCentrallyEssential_example48ZModSubring`, `not_commRing_example48ZModSubring`, `card_example48ZModSubring_two_three` |
| Section 4 (Example 4.5, Remark 4.6) | `Papers/arxiv_2606_04726/FreeAlgebraExample.lean` | `example45EvalZero`, `example45ZeroIdeal`, `example45CubeIdeal`, `example45Ring`, `example45QuotProj`, `example45X`, `example45Y`, `example45Ideal`, `not_isCentrallyEssential_example45Ring`, `isCentrallyEssential_example45Triangular`, `not_isField_example45Quotient` |
