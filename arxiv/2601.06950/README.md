# Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras (`arXiv:2601.06950v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all definitions, examples, lemmas, theorems, and corollaries in Oksana Bezushchak, *"Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras"* (`arXiv:2601.06950v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of Oksana Bezushchak, *"Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras"* (`arXiv:2601.06950v1`, `normalized_rank.tex`).

### 1. Omitted $\operatorname{char} \mathbb{F} \neq 2$ hypothesis in Lemma 1

- **Source location**: `normalized_rank.tex`, Lemma 1 (, lines 273–276) and proof (lines 291–293):
  > *Let $\varphi \colon M_n(\mathbb{F}) \to M_m(\mathbb{F})$ be a linear mapping that preserves the normalized rank and maps the identity matrix $I_n$ to the identity matrix $I_m$. Then $\varphi$ is a Jordan homomorphism.*
- **Issue**: Neither Lemma 1 nor Section 2 states $\operatorname{char} \mathbb{F} \neq 2$ (whereas Theorem 1 explicitly assumes $\operatorname{char} \mathbb{F} \neq 2$), and the proof appeals to Brešar–Šemrl's idempotent-preserver characterization, which requires $\operatorname{char} \mathbb{F} \neq 2$. Over $\mathbb{F}_2$, the conclusion fails.
- **Counterexample**: Let $\mathbb{F} = \mathbb{F}_2$ (`ZMod 2`), $n = 2$, $m = 4$, and define $\varphi \colon M_2(\mathbb{F}_2) \to M_4(\mathbb{F}_2)$ by $\varphi\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr) = \begin{pmatrix} a & 0 & c & 0 \\ 0 & a & c & b \\ 0 & b & d & b \\ c & c & 0 & d \end{pmatrix}$. Then $\varphi$ is $\mathbb{F}_2$-linear, $\varphi(I_2) = I_4$, and $r(\varphi(M)) = 2 r(M)$ for all $M \in M_2(\mathbb{F}_2)$ (so $\overline{r}(\varphi(M)) = \overline{r}(M)$), yet for $E_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ we have $E_{12}^2 = 0$ while $(\varphi(E_{12})^2)_{3,4} = 1 \neq 0$, so $\varphi$ is not a Jordan homomorphism.
- **Formalized counterexample and repair**:
  - Counterexample: `Papers.arxiv_2601_06950.lemma1_erratum_counterexample` in [`Papers/arxiv_2601_06950/RankPreservers.lean`](Papers/arxiv_2601_06950/RankPreservers.lean).
  - Amended statement: `Papers.arxiv_2601_06950.lemma1_matrix_rankPreserving_isJordanHom` in [`Papers/arxiv_2601_06950/RankPreservers.lean`](Papers/arxiv_2601_06950/RankPreservers.lean) (under the sharp hypothesis $\operatorname{char} \mathbb{F} \neq 2$, `[NeZero (2 : F)]`).

### 2. Omitted unitality hypothesis in Corollary 2

- **Source location**: `normalized_rank.tex`, Corollary 2 (, lines 233–236):
  > *If the Steinitz number $\mathbf{st}(A)$ is locally finite, then every normalized rank-preserving linear mapping $A \to A$ is either a homomorphism or an antihomomorphism.*
- **Issue**: Without assuming that $\varphi \colon A \to A$ is unital ($\varphi(1_A) = 1_A$), the conclusion is false. By Theorem 1, a normalized rank-preserving linear map $\varphi \colon A \to A$ with locally finite Steinitz number has the form $\varphi(a) = X \psi(a) Y$ for invertible elements $X, Y \in A^\times$ and a unital homomorphism or antihomomorphism $\psi$. When $X Y \neq 1_A$, $\varphi$ need not preserve $1_A$ or multiplication.
- **Counterexample**: Let $\mathbb{F} = \mathbb{Q}$ and $A = M_2(\mathbb{Q})$, which is a unital locally matrix $\mathbb{Q}$-algebra with locally finite Steinitz number $\mathbf{st}(A) = 2$. Consider the $\mathbb{Q}$-linear map $\varphi \colon A \to A$ defined by $\varphi(a) = -a$. Since $-I_2$ is invertible, $\overline{r}(-a) = \overline{r}(a)$ for all $a \in A$, so $\varphi$ preserves normalized rank. However, $\varphi(1_A \cdot 1_A) = -1_A \neq 1_A = (-1_A)(-1_A) = \varphi(1_A)\varphi(1_A)$, so $\varphi$ is neither a homomorphism nor an antihomomorphism.
- **Formalized counterexample and repair**:
  - Counterexample: `Papers.arxiv_2601_06950.corollary2_erratum_counterexample` in [`Papers/arxiv_2601_06950/SelfMaps.lean`](Papers/arxiv_2601_06950/SelfMaps.lean).
  - General amended statement: `Papers.arxiv_2601_06950.corollary2_locallyFinite_general` in [`Papers/arxiv_2601_06950/SelfMaps.lean`](Papers/arxiv_2601_06950/SelfMaps.lean) (proving $\varphi(a) = X \psi(a) Y$ for units $X, Y \in A^\times$ and a unital homomorphism or antihomomorphism $\psi$).
  - Unital specialization: `Papers.arxiv_2601_06950.corollary2_locallyFinite_unital` in [`Papers/arxiv_2601_06950/SelfMaps.lean`](Papers/arxiv_2601_06950/SelfMaps.lean) (showing that if additionally $\varphi(1_A) = 1_A$, then $\varphi$ is either a homomorphism or an antihomomorphism).

## Source & Attribution

- **Title**: *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras*
- **Author(s)**: Oksana Bezushchak
- **Copyright**: Copyright © 2026 Oksana Bezushchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06950 (`arXiv:2601.06950v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (including sharp precision repairs to Lemma 1 and Corollary 2 documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, examples, lemmas, theorems, and corollaries compiled in `normalized_rank.tex` (`arXiv:2601.06950v1`) are formalized and proved under standard Lean axioms:

- **Section 1 (Definitions, Steinitz numbers, and Examples 1–2)**:
  - Unital locally matrix algebras `Algebra.IsLocallyMatrix`, matrix degree sets `Algebra.matrixDegreeSet`, supernatural Steinitz numbers `Algebra.steinitzNumber`, normalized rank `Algebra.normalizedRank`, and normalized determinant `Algebra.normalizedDet` over `ℝ` or `ℂ` (`[RCLike F]`).
  - Example 1 (`example1_infiniteTensorProduct_isLocallyMatrix`, `example1_infiniteTensorProduct_steinitzNumber`): infinite tensor products $\bigotimes_{i \in I} M_{n_i}(\mathbb{F})$ and their Steinitz numbers $\prod_{i \in I} n_i$.
  - Example 2 (`example2_cliffordAlgebra_isLocallyMatrix`, `example2_cliffordAlgebra_steinitzNumber`, `example2_cliffordAlgebra_witness`): Clifford algebras $\mathrm{Cl}(V, Q)$ of nondegenerate quadratic forms on infinite-dimensional spaces over algebraically closed fields of characteristic $\neq 2$, with Steinitz number $2^\infty$.
- **Section 2 (Normalized rank-preserving mappings)**:
  - Lemma 1 (`lemma1_matrix_rankPreserving_isJordanHom`, `lemma1_erratum_counterexample`): unital normalized rank-preserving linear maps $M_n(\mathbb{F}) \to M_m(\mathbb{F})$ over fields of characteristic $\neq 2$ are Jordan homomorphisms (together with a characteristic-$2$ counterexample over $\mathbb{F}_2$; see `## Formalization Notes`).
  - Theorem 1 (`theorem1_normalizedRankPreserving`): over any field $\mathbb{F}$ of characteristic $\neq 2$, every normalized rank-preserving linear map $\varphi \colon A \to B$ factors as $\varphi(a) = X(\varphi_1(a) + \varphi_2(a))Y$ for orthogonal idempotents $e_1 + e_2 = 1_B$, a unital homomorphism $\varphi_1 \colon A \to e_1 B e_1$, a unital antihomomorphism $\varphi_2 \colon A \to e_2 B e_2$, and units $X, Y \in B^\times$.
  - Corollary 1 (`corollary1_surjective_normalizedRankPreserving`): surjective normalized rank-preserving linear maps have the form $X \psi(a) Y$ for an isomorphism or anti-isomorphism $\psi \colon A \to B$.
  - Corollary 2 (`corollary2_locallyFinite_general`, `corollary2_locallyFinite_unital`, `corollary2_erratum_counterexample`, `corollary2_locallyFinite_infiniteDim_witness`, `corollary2_not_locallyFinite_countable`, `corollary2_not_locallyFinite_countable_witness`): when $\mathbf{st}(A)$ is locally finite, normalized rank-preserving linear maps $A \to A$ have the form $X \psi(a) Y$ (and are homomorphisms or antihomomorphisms when $\varphi(1_A) = 1_A$; see `## Formalization Notes`), whereas when $\mathbf{st}(A)$ is not locally finite and $\dim_{\mathbb{F}} A = \aleph_0$, there exists a unital normalized rank-preserving linear map $A \to A$ that is neither a homomorphism nor an antihomomorphism.
- **Section 3 (Normalized determinant-preserving mappings)**:
  - Lemma 2 (`lemma2_matrix_rank_eq_sup_deg_det`): $r(a) = \max \{ \deg \det(t a + b) \mid b \in M_n(\mathbb{F}) \}$.
  - Lemma 3 (`lemma3_normalizedRank_le_of_preservesNormalizedDet`): over $\mathbb{R}$ or $\mathbb{C}$, normalized determinant-preserving linear maps satisfy $\overline{r}(a) \le \overline{r}(\varphi(a))$.
  - Corollary 3 (`corollary3_bijective_of_surjective_normalizedDetPreserving`): surjective normalized determinant-preserving linear maps are bijections.
  - Theorem 2 (`theorem2_surjective_normalizedDetPreserving`): over $\mathbb{R}$ or $\mathbb{C}$, every surjective normalized determinant-preserving linear map $\varphi \colon A \to B$ has the form $X \psi(a) Y$ where $\psi$ is an isomorphism or anti-isomorphism and $\overline{\det}(X Y) = 1$.

## Module Map

- [`Papers/arxiv_2601_06950.lean`](Papers/arxiv_2601_06950/): Umbrella module re-exporting the paper formalization.
- [`Papers/arxiv_2601_06950/Basic.lean`](Papers/arxiv_2601_06950/Basic.lean): Section 1 predicates (`IsJordanHom`, `IsAntiHom`, `PreservesNormalizedRank`, `PreservesNormalizedDet`, `IsLocallyFiniteSteinitz`) and Examples 1–2 (including `example2_cliffordAlgebra_witness`).
- [`Papers/arxiv_2601_06950/RankPreservers.lean`](Papers/arxiv_2601_06950/RankPreservers.lean): Section 2 structural results (`lemma1_matrix_rankPreserving_isJordanHom`, `lemma1_erratum_counterexample`, `theorem1_normalizedRankPreserving`, `remark_unital_hom_or_antihom_preserves_normalizedRank`, `corollary1_surjective_normalizedRankPreserving`).
- [`Papers/arxiv_2601_06950/SelfMaps.lean`](Papers/arxiv_2601_06950/SelfMaps.lean): Section 2 Corollary 2 dichotomy for normalized rank-preserving self-maps (`corollary2_locallyFinite_general`, `corollary2_locallyFinite_unital`, `corollary2_erratum_counterexample`, `corollary2_not_locallyFinite_countable`, `corollary2_locallyFinite_infiniteDim_witness`, and `corollary2_not_locallyFinite_countable_witness`).
- [`Papers/arxiv_2601_06950/DeterminantPreservers.lean`](Papers/arxiv_2601_06950/DeterminantPreservers.lean): Section 3 results (`lemma2_matrix_rank_eq_sup_deg_det`, `lemma3_normalizedRank_le_of_preservesNormalizedDet`, `corollary3_bijective_of_surjective_normalizedDetPreserving`, `theorem2_surjective_normalizedDetPreserving`, and `theorem2_infiniteDim_witness`).
- Reusable prerequisites in `PaperLib/`:
  - [`PaperLib/LinearAlgebra/Matrix/PolynomialRank.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/PolynomialRank.lean): Polynomial-determinant degree characterization of matrix rank (`Matrix.rank_eq_sSup_natDegree_det_X_smul_add`) and norm-equality degree invariance (`Polynomial.natDegree_eq_of_norm_eval_eq`).
  - [`PaperLib/RingTheory/JordanMatrix/IdempotentMap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MatrixRing/JordanMatrix/IdempotentMap.lean): Brešar–Šemrl theorem (`Matrix.isJordanRingHom_of_maps_idempotents`).
  - [`PaperLib/RingTheory/JordanMatrix/CentralSplitting.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MatrixRing/JordanMatrix/CentralSplitting.lean): Jacobson–Rickart central splitting theorem (`Matrix.exists_central_splitting_of_isJordanRingHom`).
  - [`PaperLib/RingTheory/SimpleRing/LocallyMatrix.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/SimpleRing/LocallyMatrix.lean): Locally matrix algebras, Kronecker conjugation of matrix embeddings, Steinitz numbers, simplicity, centralizer factorization, and corner scaling.
  - [`PaperLib/RingTheory/SimpleRing/LocallyMatrixInvariants.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/SimpleRing/LocallyMatrixInvariants.lean): Normalized rank (`Algebra.normalizedRank`) and normalized determinant (`Algebra.normalizedDet`).
  - [`PaperLib/RingTheory/SimpleRing/GlimmClassification.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/SimpleRing/GlimmClassification.lean): Glimm's classification of countable-rank locally matrix algebras by Steinitz numbers (`Algebra.isLocallyMatrix_algEquiv_of_countable_rank`) and existence of anti-automorphisms (`Algebra.IsLocallyMatrix.exists_antiAlgEquiv_of_countable_rank`).
  - [`PaperLib/RingTheory/TensorProduct/InfiniteTensorAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/TensorProduct/InfiniteTensorAlgebra.lean): Direct-limit infinite tensor products of algebras (`InfiniteTensorAlgebra`).
  - [`PaperLib/LinearAlgebra/CliffordAlgebra/InfiniteLocallyMatrix.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/CliffordAlgebra/InfiniteLocallyMatrix.lean): Locally matrix structure of Clifford algebras of nondegenerate quadratic forms in infinite dimension (`CliffordAlgebra.exists_matrixSubalgebra_of_finset`).
