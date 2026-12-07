# Transposed Novikov-Poisson Algebras (`arXiv:2602.12519v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`, 2026), inside `namespace Papers.arxiv_2602_12519` and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`, 2026-02-13), four minor mathematical discrepancies and three editorial typographical slips were identified. All four mathematical discrepancies admit clean repairs preserving the authors' proof arguments, and each discrepancy is accompanied by a machine-checked counterexample or obstruction theorem in `namespace Papers.arxiv_2602_12519`.

---

### 1. Missing Dimension Hypothesis $\dim A \ge 2$ in Lemma 3.13 (`arXiv:2602.12519v1`, Section 3.2, lines 1423–1439)

- **Source statement**: Lemma 3.13 states that if $(A, \circ)$ is a finite-dimensional Novikov algebra over a field of characteristic not $2$ satisfying $\mathrm{Ann}_A(A) \neq 0$ and $A \circ A \neq A$, then $(A, \circ)$ admits non-trivial $\frac{1}{2}$-derivations.
- **Issue**: In the case $A \circ A = 0$ (considered explicitly at line 1428) with $\dim A = 1$, we have $\mathrm{Ann}_A(A) = A \neq 0$ and $A \circ A = \{0\} \neq A$, yet *every* linear endomorphism $\varphi : A \to A$ of a $1$-dimensional vector space is a scalar multiple of $\mathrm{id}_A$ and is therefore a *trivial* $\frac{1}{2}$-derivation by Definition 3.1. (Notice that the subsequent Theorem 3.14 and Corollary 3.15 already include $\dim A \ge 2$.)
- **Formalized counterexample & repair**:
  - `oneDimZeroNovikov_counterexample` ([`SolvableExamples.lean`](Papers/arxiv_2602_12519/SolvableExamples.lean)): verifies on the $1$-dimensional zero-multiplication complex Novikov algebra `OneDimZeroNovikov` that $\mathrm{Ann}_A(A) \neq \bot$ and $A \circ A \neq \top$, while every $\frac{1}{2}$-derivation is trivial.
  - `exists_isNontrivialHalfDerivation_of_annihilator_ne_bot` ([`HalfDerivationsSolvable.lean`](Papers/arxiv_2602_12519/HalfDerivationsSolvable.lean)): proves Lemma 3.13 with the natural hypothesis `2 ≤ Module.finrank k A`.
  - `exists_isNontrivialHalfDerivation_of_square_nontrivial` ([`HalfDerivationsSolvable.lean`](Papers/arxiv_2602_12519/HalfDerivationsSolvable.lean)): proves that whenever $A \circ A \neq 0$ in addition to $\mathrm{Ann}_A(A) \neq 0$ and $A \circ A \neq A$, the bound $\dim A \ge 2$ holds automatically.

---

### 2. Non-Trivial Transposed Novikov-Poisson Family on Example 3.18 (`arXiv:2602.12519v1`, Section 3.2, lines 1495–1501)

- **Source statement**: Example 3.18 considers the $3$-dimensional complex transitive (solvable) Novikov algebra $(A, \circ)$ with basis $\{e_1, e_2, e_3\}$ and nonzero products
  $$e_2 \circ e_2 = e_1, \qquad e_3 \circ e_1 = e_1, \qquad e_3 \circ e_2 = \tfrac{1}{2} e_2,$$
  which satisfies $\mathrm{Ann}_A(A) = 0$, and asserts (line 1500) that every transposed Novikov-Poisson structure $(A, \cdot, \circ)$ on $(A, \circ)$ is trivial.
- **Issue**: Defining a commutative associative product $\cdot$ by $e_2 \cdot e_2 = c e_1$ ($c \in \mathbb{C}$) and $e_i \cdot e_j = 0$ for $(i, j) \neq (2, 2)$ satisfies both $(x \cdot y) \circ z = x \cdot (y \circ z)$ (both sides vanish since $e_1 \circ z = 0$ and $e_1 \cdot w = 0$) and $2 z \cdot (x \circ y) = (z \cdot x) \circ y + x \circ (z \cdot y)$: the only potentially nonzero triples have $\{z, x\} = \{2\}$ or $\{z, y\} = \{2\}$, where at $(z, x, y) = (e_2, e_3, e_2)$ both sides equal $c e_1$ because $2 e_2 \cdot (\frac{1}{2} e_2) = c e_1 = e_3 \circ (c e_1)$. Thus $(A, \cdot, \circ)$ is a non-trivial transposed Novikov-Poisson algebra for every $c \neq 0$.
- **Formalized classification & genuine witness**:
  - `isTransposedNovikovPoisson_halfWeight_iff` and `halfWeightDot_one_nontrivial` ([`SolvableExamples.lean`](Papers/arxiv_2602_12519/SolvableExamples.lean)): classify all transposed Novikov-Poisson structures on `HalfWeightTransitiveNovikov` as the $1$-parameter family $e_2 \cdot e_2 = c e_1$ ($c \in \mathbb{C}$) and confirm non-triviality at $c = 1$.
  - `RigidTransitiveNovikov`, `rigidTransitive_halfDerivation_trivial`, and `rigidTransitive_dot_eq_zero` ([`SolvableExamples.lean`](Papers/arxiv_2602_12519/SolvableExamples.lean)): exhibit a genuine $3$-dimensional right-nilpotent (hence solvable) complex Novikov algebra with $\mathrm{Ann}_A(A) = 0$ ($e_3 \circ e_1 = -e_1$, $e_3 \circ e_2 = -e_2$) on which every $\frac{1}{2}$-derivation is scalar and every transposed Novikov-Poisson structure satisfies $\cdot = 0$, fulfilling the mathematical purpose of Example 3.18.

---

### 3. Inconsistent Annihilator Hypotheses in Lemma 3.19 and Theorem 3.20 (`arXiv:2602.12519v1`, Section 3.2, lines 1506–1560)

- **Source statement**: Lemma 3.19 and Theorem 3.20 assume that $(A, \circ)$ is a Novikov algebra with $A \circ A \neq 0$, $\mathrm{Ann}_A(A) = 0$, and $\mathrm{Ann}_A(A \circ A) \setminus \mathrm{Ann}_{\mathrm{L}}(A) \neq \emptyset$ (choosing $w \in \mathrm{Ann}_A(A \circ A)$ with $w \notin \mathrm{Ann}_{\mathrm{L}}(A)$), and construct the $\frac{1}{2}$-derivation $\varphi(x) = w \circ x$ and product $x \cdot y = (w \circ x) \circ y$.
- **Issue**: In *any* left Novikov algebra, if $w \in \mathrm{Ann}_A(A \circ A)$, then for all $x, y \in A$, left-symmetry on $(w, y, x)$ gives $(w \circ y) \circ x - w \circ (y \circ x) = (y \circ w) \circ x - y \circ (w \circ x)$; combining $w \in \mathrm{Ann}_A(A \circ A)$ with right-commutativity $(y \circ w) \circ x = (y \circ x) \circ w = 0$ and $(w \circ y) \circ x = (w \circ x) \circ y$ yields $y \circ (w \circ x) = -((w \circ x) \circ y)$, and multiplying on the right or left by any $u \in A$ shows $(w \circ x) \circ y \in \mathrm{Ann}_A(A)$. Under $\mathrm{Ann}_A(A) = 0$, this forces $(w \circ x) \circ y = 0$ and hence $y \circ (w \circ x) = 0$ for all $y \in A$, i.e. $w \circ x \in \mathrm{Ann}_A(A) = \{0\}$ for all $x \in A$, so $w \in \mathrm{Ann}_{\mathrm{L}}(A)$. Consequently $\mathrm{Ann}_A(A \circ A) \subseteq \mathrm{Ann}_{\mathrm{L}}(A)$ whenever $\mathrm{Ann}_A(A) = 0$ (and in Theorem 3.20 one would also have $x \cdot y = (w \circ x) \circ y \in \mathrm{Ann}_A(A) = \{0\}$).
- **Formalized obstruction, repair & witness**:
  - `annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot` and `not_exists_mem_annihilator_square_notMem_leftAnnihilator_of_annihilator_eq_bot` ([`HalfDerivationsSolvable.lean`](Papers/arxiv_2602_12519/HalfDerivationsSolvable.lean)): prove $\mathrm{Ann}_A(A \circ A) \subseteq \mathrm{Ann}_{\mathrm{L}}(A)$ whenever $\mathrm{Ann}_A(A) = 0$.
  - `exists_isNontrivialHalfDerivation_of_mem_annihilator_square` and `exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square` ([`HalfDerivationsSolvable.lean`](Papers/arxiv_2602_12519/HalfDerivationsSolvable.lean)): drop the unused $\mathrm{Ann}_A(A) = 0$ assumption (requiring $\exists x, w \circ x \notin \mathrm{Ann}_A(A)$ in Theorem 3.20 so $\cdot$ is nonzero), preserving the authors' exact formulas $\varphi(x) = w \circ x$ and $x \cdot y = (w \circ x) \circ y$ verbatim.
  - `fourDimSquareAnnihilator_witness` ([`SolvableExamples.lean`](Papers/arxiv_2602_12519/SolvableExamples.lean)): verifies all amended hypotheses jointly on an explicit $4$-dimensional solvable complex Novikov algebra `FourDimSquareAnnihilatorNovikov`.

---

### 4. Nonzero Restriction Condition on Simple Summands in Corollary 4.9 (`arXiv:2602.12519v1`, Section 4.1, lines 1657–1668)

- **Source statement**: Corollary 4.9 states that for a non-trivial transposed Novikov-Poisson algebra $(A, \cdot, \circ)$ over $\mathbb{C}$, $(A, \circ)$ is a direct sum of simple Novikov ideals if and only if $(A, \cdot, \circ)$ is a direct sum of simple transposed Novikov-Poisson ideals.
- **Issue**: The reverse direction $(\Leftarrow)$ holds unconditionally by Theorem 4.8 (`directSum_simple_ideals_of_tnp`), and for any direct-sum decomposition $A = \bigoplus_i A_i$ into simple Novikov ideals, each $A_i$ is automatically a transposed Novikov-Poisson ideal with no proper nonzero sub-ideals (`isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict`). However, Definition 4.1 requires a simple transposed Novikov-Poisson algebra to be *non-trivial* ($\cdot \neq 0$ and $\circ \neq 0$). On $A = \mathbb{C} \times \mathbb{C}$ with $(x_1, x_2) \circ (y_1, y_2) = (x_1 y_1, x_2 y_2)$ and $(x_1, x_2) \cdot (y_1, y_2) = (x_1 y_1, 0)$, $(A, \cdot, \circ)$ is a non-trivial transposed Novikov-Poisson algebra and $(A, \circ) = (\mathbb{C} \times \{0\}) \oplus (\{0\} \times \mathbb{C})$ is the direct sum of two simple Novikov ideals, yet $\cdot$ vanishes identically on $\{0\} \times \mathbb{C}$, and $(A, \cdot, \circ)$ admits no direct-sum decomposition into simple transposed Novikov-Poisson ideals.
- **Formalized counterexample & repair**:
  - `prodFirstDot_counterexample` ([`SimpleAlgebras.lean`](Papers/arxiv_2602_12519/SimpleAlgebras.lean)): proves the $\mathbb{C} \times \mathbb{C}$ counterexample to the unrefined forward implication.
  - `directSum_simple_ideals_of_tnp`, `directSum_isInternal_simple_ideals_iff`, and `directSum_simple_ideals_iff` ([`SimpleAlgebras.lean`](Papers/arxiv_2602_12519/SimpleAlgebras.lean)): prove $(\Leftarrow)$ unconditionally and prove the exact biconditional with the condition $\cdot|_{A_i} \neq 0$ on each simple Novikov summand.

---

### 5. Minor Editorial / Typographical Notes (`arXiv:2602.12519v1`)

- **Proposition 2.23 proof (lines 961, 976)**: Line 961 writes $(b_1 \otimes a_2) \circ ((a_1 \otimes b_2) \circ (c_1 \otimes c_2))$ for $(b_1 \otimes b_2) \circ ((a_1 \otimes a_2) \circ (c_1 \otimes c_2))$, and line 976 writes $\circ$ in place of $\otimes$ in one middle factor; both are harmless display typos during expansion.
- **Corollary 2.29 statement (line 1185)**: Writes $(A, \cdot_p, \circ_q)$ in the tuple notation for $(A, \cdot_p, \circ_{q,r})$, whose defining formula $x \circ_{q,r} y = q \cdot (x \circ y) + r \cdot x \cdot y$ is given immediately afterwards on the same line.
- **Corollary 4.14 statement (line 1839)**: Writes Eq. (56) (Xu's finite-dimensional prime-characteristic family) where Eq. (57) (Osborn's infinite-dimensional characteristic-zero family from Theorem 4.13) is intended by context ("over an algebraically closed field $\mathbb{F}$ of characteristic $0$").

## Source & Attribution

- **Title**: *Transposed Novikov-Poisson algebras*
- **Author(s)**: Jiarou Jin, Yanyong Hong
- **Formalized Version**: `arXiv:2602.12519v1` (2026-02-13)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.12519 (`arXiv:2602.12519`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Cited External Pillars Proved from First Principles**:
  - **Balinsky–Novikov (1985)** Laurent affinization criterion (`isLieBracket_laurentNovikovBracket_iff`).
  - **Hong–Bai–Guo (2023)** tensor-product Lie bracket of left and right Novikov algebras (`isLieBracket_tensorLieBracket`).
  - **Bai–Meng (2001)** classification of 2-dimensional Novikov algebras over algebraically closed fields (`Dim2CanonicalTNP.exists_equiv_of_isAlgClosed`).
  - **Shestakov–Zhang (2020)** equivalence between solvability, nilpotency of $A \circ A$, and right nilpotency for left Novikov algebras (`isRightNilpotent_iff_isNilpotent_squareSubalgebra`, `isNilpotent_squareSubalgebra_iff_isSolvable`, `isRightNilpotent_iff_isSolvable`).
  - **Zel'manov (1987)** one-dimensionality of finite-dimensional simple Novikov algebras over algebraically closed fields of characteristic zero (`finrank_eq_one_of_isSimple_leftNovikovAlgebra`).
  - **Xu (1996, 2001) & Osborn (1994)** simplicity of prime-characteristic finite-dimensional Novikov algebras and infinite-dimensional characteristic-zero Novikov algebras (`OsbornGroupNovikov.isSimple`, `OsbornPolyNovikov.isSimple`).
- **Mathematical Discrepancies & Repairs**: Four minor mathematical discrepancies in `arXiv:2602.12519v1` (Lemma 3.13, Example 3.18, Lemma 3.19 / Theorem 3.20, and Corollary 4.9) are accompanied by machine-checked counterexamples and amended theorems; see `## Formalization Notes`.

## Canonical Shared Carriers

Every algebra and linear-operator notion is stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `LeftNovikovRing`, `LeftNovikovAlgebra`, `RightNovikovRing`, `RightNovikovAlgebra` (`PaperLib.Algebra.NonAssoc.Novikov`)
- `LinearMap.IsLeftSymmetric`, `LinearMap.IsAssociative`, `LinearMap.commBracket`, `LinearMap.BilinAlg` (`PaperLib.Algebra.NonAssoc.LeftSymmetric`)
- `LinearMap.IsLieBracket` (`PaperLib.Geometry.Lie.ComplexProduct`)
- `LinearMap.IsTransposedPoissonBracket` (`PaperLib.Algebra.TransposedPoisson.Basic`)
- `NonAssocRing.IsCentroidMap`, `NonAssocRing.IsDeltaDerivation` (`PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic`)
- `NonAssocAlgebra.IsTwoSidedIdealSubmodule`, `NonAssocAlgebra.IsSimple` (`PaperLib.Algebra.TwoDimAlgebra.Basic`)
- `NonAssocAlgebra.annihilator`, `NonAssocAlgebra.squareSubmodule`, `NonAssocAlgebra.IsPerfect`, `NonAssocAlgebra.IsNilpotent`, `NonAssocAlgebra.IsRightNilpotent`, `NonAssocAlgebra.IsSolvable` (`PaperLib.Algebra.EvolutionAlgebra.Basic`)
- `LaurentPolynomial`, `LaurentPolynomial.derivative` (`Mathlib` / `TauCeti.Algebra.Polynomial.Laurent.Derivative`)

## Module Overview & Source Correspondence

| Module | Lines | Paper Sections & Main Results (`arXiv:2602.12519v1`) |
| --- | ---: | --- |
| [`Defs.lean`](Papers/arxiv_2602_12519/Defs.lean) | 997 | Core definitions: `IsTransposedNovikovPoisson`, `IsTrivialTransposedNovikovPoisson`, `TransposedNovikovPoissonEquiv`, `IsTransposedPoissonPair`, `IsRightDiffNovikovPoisson`, `IsDiffNovikovPoisson`, `IsNovikovPoisson`, `IsBilinCentroid`, `laurentDot`, `laurentNovikovBracket`, `tensorBilin`, `tensorCirc`, `leftKantorProduct`, `rescaleBilin`, `deformCirc`, `IsHalfDerivation`, `IsHomNovikov`, `annihilatorSubmodule`, `IsSimpleTransposedNovikovPoisson`, `IsTransposedQuasiIdeal` |
| [`TransposedPoissonBridge.lean`](Papers/arxiv_2602_12519/TransposedPoissonBridge.lean) | 794 | Section 1 Theorem 1.1 (`isLieBracket_laurentNovikovBracket_iff`); Section 2.1 Theorem 2.1 (`IsTransposedNovikovPoisson.isTransposedPoissonPair_commBracket`, `IsTransposedNovikovPoisson.isTransposedPoissonPair_derivationNovikovBracket`), Remark 2.2 (`exists_isNovikovPoisson_not_isTransposedPoissonPair_derivationNovikovBracket`), Theorem 2.3 (`isTransposedPoissonPair_laurent_iff`), Example 2.4 (`isTransposedNovikovPoisson_dimOneDot`), Remark 2.6, Proposition 2.7, Example 2.8, Proposition 2.9 (`isTransposedPoissonPair_tensor`), Remark 2.10; Section 2.2.1–2.2.2 Remark 2.12, Proposition 2.13 (`isTransposedNovikovPoisson_centroidNovikovMul`), Corollary 2.14, Example 2.15, Proposition 2.17 (`IsTransposedNovikovPoisson.novikovPoisson_tfae`), Corollary 2.18, Example 2.19 |
| [`DimTwo.lean`](Papers/arxiv_2602_12519/DimTwo.lean) | 941 | Section 2.2.3 Proposition 2.20 (`dot_circ_right_comm`, `circ_circ_dot_comm`, `circ_circ_dot_sub`, `circ_circ_dot_symm`), Proposition 2.21 (`Dim2CanonicalTNP`, `Dim2CanonicalTNP.isTransposedNovikovPoisson`, `Dim2CanonicalTNP.exists_equiv_of_isAlgClosed`, `Dim2CanonicalTNP.exists_equiv_complex`), Remark 2.22 (`isTransposedPoissonPair_laurent_dim2N3`, `exists_nontrivial_transposedPoisson_laurent_dim2N3_complex`) |
| [`Constructions.lean`](Papers/arxiv_2602_12519/Constructions.lean) | 778 | Section 2.2.4 Proposition 2.23 (`IsTransposedNovikovPoisson.tensor`); Section 2.2.5 Lemma 2.24 (`isLeftNovikovBilin_deformCirc`), Remark 2.25, Theorem 2.26 (`sumScale`, `IsTransposedNovikovPoisson.globalDeform`, `deformCirc`, `rescale_deformCirc`, `smul_deformCirc`, `smul_add_smul`, `rescale_add_smul`), Proposition 2.27 (`isLeftNovikovBilin_leftKantorProduct_dot_circ`, `isCommAssocBilin_leftKantorProduct_circ_dot`), Theorem 2.28 (`IsTransposedNovikovPoisson.leftKantorProduct`), Corollary 2.29 (`IsTransposedNovikovPoisson.tripleDeform` and all 8 pure/mixed `(R, A)` rescaling-deformation combinations) |
| [`HalfDerivationsSolvable.lean`](Papers/arxiv_2602_12519/HalfDerivationsSolvable.lean) | 1,498 | Section 3.1 Remark 3.2, Lemma 3.3 (`isHalfDerivation_leftMul`, `isHalfDerivation_rightMul`), Example 3.4 (`laurent_isHalfDerivation_iff`, `isTransposedNovikovPoisson_laurent_iff`), Theorem 3.5 (`eq_zero_of_only_trivial_halfDerivations`), Lemma 3.6 (`IsHalfDerivation.mul_apply_eq`, `IsHalfDerivation.commutator_mul_apply`), Proposition 3.8 (`isHomNovikov_leftMul`); Section 3.2 Remark 3.10 (`isRightNilpotent_iff_isSolvable`), Lemma 3.11 (`isTwoSidedIdealSubmodule_annihilator`), Lemma 3.12 (`exists_isNontrivialHalfDerivation_of_decomposable`), Lemma 3.13 (`exists_isNontrivialHalfDerivation_of_annihilator_ne_bot`), Theorem 3.14 (`exists_nontrivial_transposedNovikovPoisson_of_annihilator_ne_bot`), Corollary 3.15 (`exists_nontrivial_transposedNovikovPoisson_of_isSolvable`), Lemma 3.19 & Theorem 3.20 (`annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot`, `exists_isNontrivialHalfDerivation_of_mem_annihilator_square`, `exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square`) |
| [`SolvableExamples.lean`](Papers/arxiv_2602_12519/SolvableExamples.lean) | 1,151 | Section 3.2 concrete coordinate models & formalization notes witnesses: Lemma 3.13 1D counterexample (`OneDimZeroNovikov`, `oneDimZeroNovikov_counterexample`), Example 3.16 (`SolvableDisjointNovikov`), Example 3.17 (`NonSolvableIdempotentNovikov`), Example 3.18 (`HalfWeightTransitiveNovikov`, `isTransposedNovikovPoisson_halfWeight_iff`, `RigidTransitiveNovikov`, `rigidTransitive_dot_eq_zero`), Lemma 3.19 / Theorem 3.20 4D witness (`FourDimSquareAnnihilatorNovikov`, `fourDimSquareAnnihilator_witness`) |
| [`SimpleAlgebras.lean`](Papers/arxiv_2602_12519/SimpleAlgebras.lean) | 1,300 | Section 4.1 Lemma 4.2 (`not_isSimple_of_bilinSquareSubmodule_ne_top`), Proposition 4.3 (`bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson`), Lemmas 4.5–4.7, Theorem 4.8 (`isSimpleBilin_of_isSimpleTransposedNovikovPoisson`, `isSimple_of_isSimpleTransposedNovikovPoisson`), Corollary 4.9 (`directSum_simple_ideals_of_tnp`, `directSum_isInternal_simple_ideals_iff`, `directSum_isInternal_exists_simple_ideals_iff`, `directSum_simple_ideals_iff`, `prodFirstDot_counterexample`), Corollary 4.10 (`finrank_eq_one_of_isSimple_leftNovikovAlgebra`, `finrank_eq_one_of_isSimpleTransposedNovikovPoisson`); Section 4.2 abstract Theorem 4.11 & Corollary 4.12 (`isTrivialHalfDerivation_of_isSimple_leftNovikovAlgebra`, `dot_eq_zero_of_isSimple_leftNovikovAlgebra`) |
| [`OsbornAlgebras.lean`](Papers/arxiv_2602_12519/OsbornAlgebras.lean) | 1,497 | Section 4.2 concrete simple families: Xu's prime-power Novikov algebras Eq. (56) (`xuSimpleNovikovMul`, `isTrivialHalfDerivation_xuSimpleNovikovMul`, `dot_eq_zero_xuSimpleNovikovMul`) and Osborn's infinite-dimensional characteristic-zero simple Novikov algebras Eq. (57) (`OsbornGroupNovikov`, `OsbornPolyNovikov`, `.isSimple`, `isTrivialHalfDerivation_osbornGroupNovikov`, `isTrivialHalfDerivation_osbornPolyNovikov`, Theorem 4.13 & Corollary 4.14) |
