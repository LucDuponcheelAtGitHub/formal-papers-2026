# Pre-Lie Structures for Semisimple Lie Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xerxes D. Arsiwalla and Fernando Olivie Méndez Méndez, *Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`, `math.RA`, 2026-03-11).

## Formalization Notes

The following discrepancies were identified in `csa1.tex` (`arXiv:2603.11218v1`) during formalization. Each entry includes a compiling Lean 4 counterexample or witness on genuine carriers (in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) or [`Sl2Structures.lean`](Papers/arxiv_2603_11218/Sl2Structures.lean)) and a sharp amended theorem or carrier clarification.

### 1. Sign in the Akivis–Jacobi Identity (Section 2, Eq. (4), lines 126–129)

- **Source statement**: Eq. (4) states
  $$[x_1, [x_2, x_3]] + [x_2, [x_3, x_1]] + [x_3, [x_1, x_2]] = \sum_{\sigma \in S_3} \operatorname{sgn}(\sigma) (x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)}),$$
  where $[x, y] := x \cdot y - y \cdot x$ and $(x, y, z) := (x \cdot y) \cdot z - x \cdot (y \cdot z)$.
- **Note**: Expanding the right-hand side yields
  $$(x_1, x_2, x_3) + (x_2, x_3, x_1) + (x_3, x_1, x_2) - (x_2, x_1, x_3) - (x_1, x_3, x_2) - (x_3, x_2, x_1) = [[x_1, x_2], x_3] + [[x_2, x_3], x_1] + [[x_3, x_1], x_2],$$
  which is the negative of $[x_1, [x_2, x_3]] + [x_2, [x_3, x_1]] + [x_3, [x_1, x_2]]$. (Definition 3.3 on lines 375–377 writes the corrected left-hand side $J(x_1, x_2, x_3) = \sum_{\sigma \in A_3} [[x_{\sigma(1)}, x_{\sigma(2)}], x_{\sigma(3)}]$.)
- **Counterexample**: `Papers.arxiv_2603_11218.errata1_eq4_sign_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) on `Fin 3 → ℝ` equipped with `nonLieAdmissibleTriadMul`.
- **Formalized statement**: `Papers.arxiv_2603_11218.akivis_jacobi_identity` in [`AntiFlexible.lean`](Papers/arxiv_2603_11218/AntiFlexible.lean).

### 2. Commutative and Anticommutative Algebras (Section 2, Proposition 2.3, lines 199–212)

- **Source statement**: Proposition 2.3 states over an arbitrary field $\mathbb{F}$ that if $(\mathcal{A}, \cdot)$ is either commutative or anticommutative, then $(\mathcal{A}, \cdot)$ cannot satisfy $(x_1, x_2, x_3) = (x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$ for an LSA, RSA, or AFA.
- **Note**:
  1. Even in characteristic $\neq 2$, any associative commutative or anticommutative algebra (such as $(\mathbb{C}, \cdot)$ or any algebra with zero multiplication) satisfies $(x_1, x_2, x_3) = 0$ identically, and therefore satisfies Eq. (1) for an LSA, RSA, and AFA.
  2. Over a field of characteristic $2$, $x = -x$, so $(x, y, z) = -(z, y, x)$ is identical to the anti-flexibility condition $(x, y, z) = (z, y, x)$ and does not force $(x, y, z) = 0$. Indeed, the 3-dimensional dihedral quandle algebra of Example 4.1 over $\mathbb{F}_2$ is commutative and non-associative, yet is an AFA.
- **Counterexamples**: `Papers.arxiv_2603_11218.errata2a_commutative_assoc_algebra` (on `ℂ` with `LinearMap.mul ℂ ℂ`) and `Papers.arxiv_2603_11218.errata2b_char_two_dihedral_quandle` (on `Fin 3 → ZMod 2` with `dihedralQuandleMul`) in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean).
- **Amended theorems**: `Papers.arxiv_2603_11218.isAssociative_of_comm_or_anticomm_of_isAntiFlexible`, `isAssociative_of_comm_or_anticomm_of_isLeftSymmetric`, and `isAssociative_of_comm_or_anticomm_of_isRightSymmetric` in [`AntiFlexible.lean`](Papers/arxiv_2603_11218/AntiFlexible.lean), which establish associativity (`IsAssociative`, i.e., vanishing associators) for both commutative and anticommutative AFAs, LSAs, and RSAs under the sharp hypothesis that the underlying module is $2$-torsion-free (`∀ u : U, u + u = 0 → u = 0`, without requiring commutativity in the anticommutative case).

### 3. Omitted Pre-Algebraic Compatibility in Operator Equivalences (Section 2, Proposition 2.4, lines 218–243)

- **Source statement**: Proposition 2.4 states for a Lie algebra $\mathfrak{g}$ equipped with a bilinear product $(x, y) \mapsto x \cdot y$ that (1) $x \cdot y$ defines an AFA structure on $\mathfrak{g}$, (2) $[L_x, R_y] = [L_y, R_x]$ for all $x, y \in \mathfrak{g}$, and (3) $[S_x, S_y] = \operatorname{ad}_{[x, y]}$ for all $x, y \in \mathfrak{g}$ are equivalent.
- **Note**: Condition (2) does not imply the commutator compatibility $x \cdot y - y \cdot x = [x, y]_{\mathfrak{g}}$ required by Definition 2.2 for an AFA structure, and the implication $(3) \Rightarrow (1)$ requires $2$-torsion-freeness (since $[S_x, S_y] - \operatorname{ad}_{[x, y]} = 2([L_x, R_y] - [L_y, R_x])$). For example, equipping $\mathfrak{sl}(2, \mathbb{C})$ with the zero product $x \cdot y = 0$ satisfies condition (2) trivially while failing $x \cdot y - y \cdot x = [x, y]$.
- **Counterexample**: `Papers.arxiv_2603_11218.errata3_prop24_without_compatibility` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` with `mul = 0`.
- **Amended theorems**: `Papers.arxiv_2603_11218.isAntiFlexible_iff_lie_leftMul_rightMul_comm` and `Papers.arxiv_2603_11218.isAntiFlexibleStructure_iff_symmMul_bracket` in [`AntiFlexible.lean`](Papers/arxiv_2603_11218/AntiFlexible.lean).

### 4. Swapped Structure Constants in Example 3.1 (Section 3, Example 3.1, lines 599–603)

- **Source statement**: For the 3-dimensional solvable Lie algebra $[e_1, e_2] = e_2$, $[e_3, e_1] = e_3$ (so $c_{122} = 1$, $c_{212} = -1$, $c_{313} = 1$, $c_{133} = -1$), Example 3.1 writes
  $$d(2, 1, 2) = \delta, \quad d(1, 2, 2) = \pm i \delta, \quad d(3, 1, 3) = \delta, \quad d(1, 3, 3) = \pm i \delta, \qquad \delta = \frac{1 \pm i}{2}.$$
- **Note**: On line 600, with $d(2, 1, 2) = (1 + i)/2$ and $d(1, 2, 2) = i(1 + i)/2 = (-1 + i)/2$, Eq. (13) gives $d(1, 2, 2) - d(2, 1, 2) = -1 = -c_{122}$, yielding $[e_1, e_2] = -e_2$ instead of $[e_1, e_2] = e_2$ (only the indices $(1, 2, 2) \leftrightarrow (2, 1, 2)$ were transposed on line 600, whereas line 601's $d(3, 1, 3) = \delta$, $d(1, 3, 3) = \pm i \delta$ already satisfies $d(3, 1, 3) - d(1, 3, 3) = 1 = c_{313}$, yielding $[e_3, e_1] = e_3$).
- **Counterexample**: `Papers.arxiv_2603_11218.errata4_ex31_swapped_constants` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) on `Fin 3 → ℂ` with `ex31PrintedMul`.
- **Formalized statement**: `Papers.arxiv_2603_11218.ex31RepairedMul_isAntiFlexible_and_brackets` in [`StructureConstants.lean`](Papers/arxiv_2603_11218/StructureConstants.lean) (using $d(1, 2, 2) = \delta$, $d(2, 1, 2) = i\delta$, $d(3, 1, 3) = \delta$, $d(1, 3, 3) = i\delta$ with $\delta = (1 + i)/2$).

### 5. Parameter Specialization in Example 3.3 (Section 3, Example 3.3, lines 650–652)

- **Source statement**: For the 3-dimensional solvable Lie algebra $[e_1, e_2] = e_1$, Example 3.3 states the Class IV solution
  $$d(1, 1, 1) = 1, \quad d(2, 2, 1) = 1, \quad d(1, 2, 1) = \frac{1}{2}, \quad d(1, 2, 1) = -\frac{1}{2}$$
  (where the second $d(1, 2, 1)$ is a typographical duplicate for $d(2, 1, 1) = -1/2$).
- **Note**: For the parametric family $d(1, 1, 1) = a$, $d(2, 2, 1) = b$, $d(1, 2, 1) = 1/2$, $d(2, 1, 1) = -1/2$, the anti-flexible condition $(e_1, e_2, e_2) = (e_2, e_2, e_1)$ holds if and only if $ab = 1/4$. At $a = b = 1$, $(e_1, e_2, e_2) = -\tfrac{3}{4} e_1 \neq \tfrac{3}{4} e_1 = (e_2, e_2, e_1)$, so the product is not anti-flexible.
- **Counterexample**: `Papers.arxiv_2603_11218.errata5_ex33_not_antiflexible` in [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) on `Fin 3 → ℂ` with `ex33FamilyMul 1 1`.
- **Amended theorems**: `Papers.arxiv_2603_11218.isAntiFlexible_ex33FamilyMul_iff` and `Papers.arxiv_2603_11218.ex33RepairedMul_isAntiFlexible_and_bracket` in [`StructureConstants.lean`](Papers/arxiv_2603_11218/StructureConstants.lean) (characterizing $ab = 1/4$ and exhibiting the concrete solution $a = b = 1/2$).

### 6. Complexification vs. Real $\mathfrak{su}(2)$ in Example 5.2 (Section 5.1, lines 809–818)

- **Source statement**: Example 5.2 applies the Pauli change of basis from $\mathfrak{sl}(2, \mathbb{C})$ to $\mathfrak{su}(2)$ with $[X_i, X_j] = 2 \varepsilon_{ijk} X_k$ and states that $\mathfrak{su}(2)$ admits the transformed AFA with $X_1 \cdot X_1 = i X_3$, $X_2 \cdot X_2 = i X_3$, $X_3 \cdot X_3 = 2 i X_3$, etc.
- **Note**: While the Pauli generators $X_1, X_2, X_3$ belong to the genuine real Lie algebra $\mathfrak{su}(2)$ (traceless skew-Hermitian $2 \times 2$ complex matrices, `suTwo` in [`Sl2Structures.lean`](Papers/arxiv_2603_11218/Sl2Structures.lean)) and span it over $\mathbb{R}$, the complex coefficients $i$ take products such as $X_1 \cdot X_1 = i X_3$ outside real $\mathfrak{su}(2)$ (`not_mem_suTwo_sl2AfaMul_pauliX1_pauliX1`). Hence Example 5.2 defines a $\mathbb{C}$-linear AFA structure on the complexification $\mathfrak{sl}(2, \mathbb{C}) = \mathfrak{su}(2) \otimes_{\mathbb{R}} \mathbb{C}$ in the $\mathfrak{su}(2)$ Pauli basis, whereas the real products of Examples 5.3 and 5.4 are realized directly on both genuine `suTwo` and the isomorphic real Lie algebra `LieAlgebra.Orthogonal.so (Fin 3) ℝ` in [`Universality.lean`](Papers/arxiv_2603_11218/Universality.lean).

## Source & Attribution

- **Title**: *Pre-Lie Structures for Semisimple Lie Algebras*
- **Author(s)**: Xerxes D. Arsiwalla, Fernando Olivie Méndez Méndez
- **Copyright**: Copyright © 2026 Xerxes D. Arsiwalla, Fernando Olivie Méndez Méndez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11218 (`arXiv:2603.11218v1`); arXiv `math.RA` (2026-03-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, propositions, examples, and theorems in Sections 2–5 of `csa1.tex` (`arXiv:2603.11218v1`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_11218`. Section 6 of the source contains only qualitative concluding remarks and open directions for future work. Discrepancies identified during formalization (sign in Eq. (4), hypotheses of Propositions 2.3 and 2.4, swapped indices in Example 3.1, parameter specialization in Example 3.3, and the complexification carrier of Example 5.2) are documented with compiling counterexamples/witnesses on genuine carriers and sharp amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`AntiFlexible.lean`](Papers/arxiv_2603_11218/AntiFlexible.lean) | Section 2 (Defs. 2.1–2.2, Props. 2.1–2.4, Cor. 2.1, Rem. 2.1, Eqs. (1)–(10), Exs. 2.1–2.2) | `IsAntiFlexible`, `IsSubgroupAssociative`, `akivis_jacobi_identity`, `IsAntiFlexible.isLieAdmissible`, `satisfiesAssociatorPerm_flip`, `isAntiFlexible_of_isLeftSymmetric_of_isRightSymmetric`, `isAssociative_of_comm_or_anticomm_of_isAntiFlexible`, `isAntiFlexible_iff_lie_leftMul_rightMul_comm`, `isAntiFlexibleStructure_iff_symmMul_bracket`, `isAntiFlexibleStructure_of_lsa_of_rightMul_antiRep`, `leftAlgCurvature_eq_neg_rightAlgCurvature`, `ex21Mul`, `ex22Mul` |
| [`StructureConstants.lean`](Papers/arxiv_2603_11218/StructureConstants.lean) | Section 3 (Defs. 3.1–3.3, Eqs. (13)–(35), Classes I–IV, Exs. 3.1–3.3) | `structConstMul`, `isPreAlgebraicStructure_structConstMul_iff`, `l0Norm`, `basisProjectionOrder`, `akivisAlgebraCommutatorAkivisBilinAlg`, `isAntiFlexible_iff_basis_eqs`, `structConst_afa_eq`, `classI_assoc_solution`, `classII_quadratic_iff`, `classIII_associator_formula`, `classIV_equation_iff`, `ex31RepairedMul`, `ex32Mul`, `ex33FamilyMul`, `isAntiFlexible_ex33FamilyMul_iff` |
| [`CyclicAndSymmetric.lean`](Papers/arxiv_2603_11218/CyclicAndSymmetric.lean) | Section 4 (Defs. 4.1–4.2, Exs. 4.1–4.2) | `IsA3Associative`, `IsA3Associative.isLieAdmissible`, `IsA3Associative.algCurvature_cyclicSum_eq_zero`, `IsA3Associative.rightAlgCurvature_cyclicSum_eq_zero`, `dihedralQuandleMul`, `dihedralQuandleMul_basis_eq_dihedral3`, `dihedralQuandleMul_basis_quandle`, `IsS3Associative`, `isS3Associative_iff_isLieAdmissible`, `s3FamilyMul`, `exclusively_s3Associative_s3FamilyMul` |
| [`Sl2Structures.lean`](Papers/arxiv_2603_11218/Sl2Structures.lean) | Section 5.1 (Exs. 5.1–5.2) | `sl2AfaMul`, `sl2Grade`, `sl2AfaMul_graded`, `isAntiFlexibleStructure_sl2AfaMul`, `admitsAntiFlexibleStructure_sl2`, `not_lsa_and_not_rsa_sl2AfaMul`, `sl2PauliX1`, `sl2PauliX2`, `sl2PauliX3`, `sl2Pauli_brackets`, `sl2AfaMul_pauli_products`, `sl2PauliBasis`, `basisProjectionOrder_sl2PauliBasis`, `suTwo`, `suTwoBasis`, `not_mem_suTwo_sl2AfaMul_pauliX1_pauliX1` |
| [`Sl2Nonexistence.lean`](Papers/arxiv_2603_11218/Sl2Nonexistence.lean) | Section 5.1 (Ex. 5.1 non-existence) | `not_admitsLeftSymmetricStructure_sl2`, `not_admitsRightSymmetricStructure_sl2` |
| [`Universality.lean`](Papers/arxiv_2603_11218/Universality.lean) | Section 5.2 (Exs. 5.3–5.4, Theorem 5.1) | `crossProduct_basis_products`, `isA3Associative_crossProduct`, `soThreeCrossProductLieEquiv`, `soThreeA3Mul`, `admitsA3AssociativeStructure_soThree`, `soThreeS3FamilyLieEquiv`, `soThreeS3Mul`, `soThreeS3Mul_exclusively_s3`, `admitsS3AssociativeStructure_soThree`, `suTwoEquivSoThree`, `suTwoCrossProductLieEquiv`, `suTwoA3Mul`, `admitsA3AssociativeStructure_suTwo`, `suTwoS3FamilyLieEquiv`, `suTwoS3Mul`, `suTwoS3Mul_exclusively_s3`, `admitsS3AssociativeStructure_suTwo`, `IsPreAlgebraicStructure.isS3Associative`, `halfBracketMul`, `admitsS3AssociativeStructure_of_invertible_two`, `hamelTriangularMul`, `admitsS3AssociativeStructure_of_field` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2603_11218/ErrataWitnesses.lean) | Formalization notes counterexamples | `errata1_eq4_sign_counterexample`, `errata2a_commutative_assoc_algebra`, `errata2b_char_two_dihedral_quandle`, `errata3_prop24_without_compatibility`, `errata4_ex31_swapped_constants`, `errata5_ex33_not_antiflexible` |
