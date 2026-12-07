# The Quaternionic Systems of Imprimitivity for the Reflection Groups of Rank Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shayne Waldron, *"The quaternionic systems of imprimitivity for the reflection groups of rank two"* (`arXiv:2601.17075v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The quaternionic systems of imprimitivity for the reflection groups of rank two*
- **Author(s)**: Shayne Waldron
- **Copyright**: Copyright © 2026 Shayne Waldron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.17075v1 (`arXiv:2601.17075v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers all compiled definitions, observations, propositions, lemmas, theorems, corollaries, examples, and classification tables in Sections 1–6 of `systems-imprimitivity.tex` (`arXiv:2601.17075v1`, lines 1–2466):

1. **General theory of rank-two systems of imprimitivity** over $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}$ (`Defs.lean`, `OrthogonalSystems.lean`, `ReflectionSystems.lean`, `GeneralCriteria.lean`):
   - Systems of imprimitivity as $G$-invariant unordered pairs of complementary 1-dimensional right $K$-submodules of $K^2$ (`Submodule Kᵐᵒᵖ (Fin 2 → K)`), orthogonality for irreducible unitary groups, and the $(1, q)$ parameterization (Proposition 2.1, Lemma 2.1).
   - Reflection systems, monomial imprimitive reflection groups $\mathcal{G}(\mathcal{L}, \mathcal{H})$, and the simplified imprimitivity criterion (Example 3.1, Lemma 3.1).
   - General division-ring obstruction (Lemma 6.1): any rank-two matrix group containing a reflection of order $\ge 3$ admits at most one system of imprimitivity.
2. **Real reflection groups** (`RealReflectionGroups.lean`):
   - Complete classification of real, complex, and quaternionic systems of imprimitivity for the dihedral reflection groups $D_n$ ($n \ge 3$), including $D_4 = G(2,1,2) \cong_{\mathbb{C}} G(4,4,2)$ (Theorem 3.1, Table 1).
3. **Complex reflection groups** (`ComplexImprimitive.lean`, `ComplexPrimitiveDefs.lean`, `ComplexPrimitiveLemma.lean`, `ComplexPrimitive.lean`):
   - Complete classification of complex and quaternionic systems of imprimitivity for the imprimitive complex reflection groups $G(n, p, 2)$ (Theorem 4.1, Examples 4.1–4.2).
   - Complete classification for all 19 primitive complex reflection groups $G_4, \dots, G_{22}$ (Lemma 4.1, Examples 4.3–4.4, Theorem 4.2, Table 3), proving that $G_{12}, G_{13}, G_{22}$ are quaternionic-conjugate to $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$, $G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$, and $G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$ with infinitely many quaternionic systems, while the other 16 groups have none.
4. **Quaternionic imprimitive reflection groups** (`QuaternionicPolyhedralDefs.lean`, `QuaternionicPolyhedral.lean`, `QuaternionicDicyclicDefs.lean`, `QuaternionicDicyclic.lean`):
   - Complete classification for the binary dicyclic families $G(n, a, b, r)$, $G_{\mathcal{D}_n}(\mathcal{D}_n, \mathcal{D}_n)$, and $G_{\mathcal{D}_n}(\mathcal{D}_n, \mathcal{D}_{n/2})$ (Theorem 5.1), including the parameter bijection with Taylor's classification, the cardinality formula $|\Lambda_n^*| = \tau(2n^2)/2$, and the complex conjugacy $G(n, 1, n, 1) \cong_{\mathbb{H}} G(2n, n, 2)$.
   - Complete classification for all 15 binary polyhedral reflection groups over $\mathcal{T}, \mathcal{O}, \mathcal{I}$ (Theorem 5.2, Table 2), including the conjugacy $G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1) \cong_{\mathbb{H}} G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$.
5. **Concluding classification, mutually unbiased bases, and discrepancy verifications** (`ClassificationSummary.lean`, `SourceErrata.lean`):
   - Necessity of $H \in \{1, C_2\}$ and exact cardinality spectrum $\{1, 2, 3, 5, \infty\}$ (Corollary 6.1), uniqueness of $D_4 = G(2,1,2)$ and $G(4,2,2)$ over $\mathbb{R}$ and $\mathbb{C}$, the 5 mutually unbiased orthonormal bases spanning the systems of $K = G(2,1,1,2)$, and injectivity analysis of the Final Example map $G(n,a,b,r) \mapsto G(2n/a, 2n/(ar), 2)$.
   - Compiling counterexamples and exact order verifications for four minor typographical discrepancies in the source preprint (documented in [Formalization Notes](#formalization-notes)).

## Canonical Carriers Reused

All definitions and theorems are stated on standard `Mathlib`, `TauCeti`, and `PaperLib` carriers, with all paper declarations isolated inside `namespace Papers.arxiv_2601_17075`:

- `ℍ[ℝ]` (`Quaternion ℝ`), `unitary ℍ[ℝ]`, `Matrix (Fin 2) (Fin 2) K`, `(Matrix (Fin 2) (Fin 2) K)ˣ`, `Submodule Kᵐᵒᵖ (Fin 2 → K)`.
- `TauCeti.Algebra.Quaternion.ComplexSubfield` (`Quaternion.ofComplex`).
- `PaperLib.Algebra.Quaternion.BinaryPolyhedral` (`Quaternion.binaryTetrahedralSubgroup`, `Quaternion.binaryOctahedralSubgroup`, `Quaternion.binaryIcosahedralSubgroup`, `Quaternion.binaryDihedralUnitaryRotation`, and their cardinality theorems).
- `PaperLib.GroupTheory.ComplexReflectionGroup.Monomial` (`imprimitiveGroupG`), `PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection` (`dihedralG212`, `primRootComplex`), and `PaperLib.GroupTheory.ComplexReflectionGroup.RankTwoPrimitive` (`groupG4`–`groupG22`).

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1 (Defs, Obs. 1–2) | `Defs.lean` | `quatInner`, `IsImprimitivitySystem`, `IsIrreducible`, `AreConjugate`, `IsFiniteOrderReflection`, `IsImprimitivitySystem.anti`, `isImprimitivitySystem_sup_centralScalarSubgroup_iff`, `isImprimitivitySystem_smul_generators_iff`, `isImprimitivitySystem_closure_iff` |
| Sec. 1 (Obs. 3), Sec. 2 (Eq. (2.1)) | `OrthogonalSystems.lean` | `orthSystem`, `orthBasisMat`, `orthBasisUnit`, `isOrthogonalSystem_of_isIrreducible_unitary_real`, `isOrthogonalSystem_of_isIrreducible_unitary_complex`, `isOrthogonalSystem_of_isIrreducible_unitary_quat` |
| Sec. 3 (Eqs. (3.5)–(3.7)), Sec. 4 (Eq. (4.1)) | `ReflectionSystems.lean` | `IsReflectionSystem`, `imprimitiveReflGroup`, `complexImprimitiveGroup`, `swapRefl`, `diagRefl` |
| Sec. 2 (Prop. 2.1, Lem. 2.1), Sec. 3 (Ex. 3.1, Lem. 3.1), Sec. 6 (Lem. 6.1) | `GeneralCriteria.lean` | `doublecountinprop_real`, `doublecountinprop_complex`, `doublecountinprop_quat`, `isImprimitivitySystem_orthSystem_iff_abcdq`, `isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff`, `insightlemma` |
| Sec. 3 (Thm. 3.1, Table 1, Eq. (3.4)) | `RealReflectionGroups.lean` | `dihedralGroupReal`, `realreflectsystems_real`, `realreflectsystems_complex`, `realreflectsystems_quat`, `areConjugate_G212_G442` |
| Sec. 4 (Thm. 4.1, Exs. 4.1–4.2) | `ComplexImprimitive.lean` | `imprimiitivecomplexsys_complex`, `imprimiitivecomplexsys_quat`, `g442_conj_basisOne`, `g442_conj_symBasisI`, `zjBasisUnit` |
| Sec. 3 (Table 2), Sec. 5 (polyhedral inclusion lattice) | `QuaternionicPolyhedralDefs.lean` | `waldronT`, `waldronO`, `waldronI`, `grpT_*`, `grpO_*`, `grpI_*`, inclusion lattice theorems |
| Sec. 5 (Thm. 5.2, conjugacy example, quaternionic systems table) | `QuaternionicPolyhedral.lean` | `isImprimitivitySystem_grp*_iff` (all 15 groups), `natCard_reflSysL12T`, `natCard_reflSysL14O`, `areConjugate_grpO_L14_1_grpT_L12_C2` |
| Sec. 5 (Eqs. (5.1)–(5.7)) | `QuaternionicDicyclicDefs.lean` | `dicyclicGen`, `omegaIndexSet`, `lambdaIndexSet`, `lambdaStarIndexSet`, `two_mul_card_lambdaStarIndexSet`, `quatDicyclicGroup` |
| Sec. 5 (Thm. 5.1, Taylor bijection, complex conjugacy), Sec. 6 (MUB & Final Ex.) | `QuaternionicDicyclic.lean` | `quatDicyclicGroup_systems_iff`, `quatDicyclicFullGroup_systems_iff`, `quatDicyclicHalfGroup_systems_iff`, `areConjugate_quatDicyclicGroup_n1n1_complexImprimitiveGroup`, `existsUnique_taylorIndexSet_of_mem_lambdaIndexSet`, `complexImprimitiveGroup_le_quatDicyclicGroup_chain` |
| Sec. 4 (Eq. (4.4), Fig. 1) | `ComplexPrimitiveDefs.lean` | `groupG4C`–`groupG22C`, `groupG4Q`–`groupG22Q`, equivalence with `PaperLib` carriers, Fig. 1 inclusion lattice |
| Sec. 4 (Lem. 4.1) | `ComplexPrimitiveLemma.lean` | `lemma_G4_sys`, `lemma_G8_sys`, `lemma_G12_sys`, `lemma_G16_sys`, `lemma_G22_sys`, `no_complex_imprimitivitySystem_groupG4C`–`no_complex_imprimitivitySystem_groupG22C` |
| Sec. 4 (Exs. 4.3–4.4, Thm. 4.2, Table 3) | `ComplexPrimitive.lean` | `areConjugate_groupG12Q_grpT_L12_1`, `areConjugate_groupG13Q_grpO_L18_1`, `areConjugate_groupG22Q_grpI_L30_1`, `theorem_complexprimitivesys`, `example_collineationsystems` |
| Sec. 6 (Cor. 6.1, real/complex uniqueness, MUB & Final Ex.) | `ClassificationSummary.lean` | `quatDicyclicGroup_card_spectrum`, `corollary_refsordertwocor`, `example_multisetsrealcomplex`, `mubBasisVec_mutually_unbiased`, `example_KMUBexample`, `dicyclic_to_complex_map_inj_fixed_n`, `dicyclic_to_complex_map_not_inj_varying_n` |
| Sec. 1 (L495), Sec. 5 (L1932, L2109–2114), Sec. 6 (L2260) | `SourceErrata.lean` | `erratum_G2121_infinite_systems`, `erratum_octGen1_not_mem_waldronI`, `erratum_icosGen3Typo_not_mem_waldronI`, `erratum_re_icosGen3Typo_jkDiag`, `natCard_grpO_OO`, `natCard_grpO_OO_ne_4068` |

## Formalization Notes

Four minor typographical discrepancies in the compiled LaTeX source `systems-imprimitivity.tex` (lines 1–2466, `arXiv:2601.17075v1`) were identified and resolved using the paper's own consistent tables and theorems. Each item below is localized to the exact compiled source line, verified by a compiling Lean 4 counterexample in `Papers/arxiv_2601_17075/SourceErrata.lean`, and paired with the consistent repaired statement proved in the formalization. None of these minor typos affects the main classification theorems of the paper.

### 1. Introduction (line 495): `$G(2,1,2,1)$` printed in place of `$G(2,1,1,2)$`

- **Compiled source (`systems-imprimitivity.tex`, line 495, `arXiv:2601.17075v1`)**:
  > *"An imprimitive quaternionic reflection group has either one, two, three, five (one case $G(2,1,2,1)$) systems of imprimitivity, or infinitely many..."*
- **Discrepancy**: The parameters $(1, 2, 1) \in \Lambda_2$ define the group $G(2, 1, 2, 1)$, which by the Section 5 complex-conjugacy example is quaternionic-conjugate to the complex reflection group $G(4, 2, 2)$ and therefore admits **infinitely many** quaternionic systems of imprimitivity (every `(1, αk)` with $\alpha \in (-1, 1]$). The unique imprimitive quaternionic reflection group with exactly five systems of imprimitivity is $G(2, 1, 1, 2)$, as correctly stated in Theorem 5.1, the Section 5 quaternionic systems table, and the Section 6 MUB example.
- **Lean counterexample & repaired statements**:
  - `erratum_G2121_infinite_systems` (`SourceErrata.lean`): proves $(1, 2, 1) \in \Lambda_2$, `Set.Infinite {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 2 1) S}`, and `Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = 5`.
  - `quatDicyclicGroup_card_spectrum` (`ClassificationSummary.lean`): proves that among all non-complex dicyclic groups $[n, a, b, r] \in \Lambda_n^*$, the system count equals $5$ if and only if $(n, a, b, r) = (2, 1, 1, 2)$.

### 2. Section 5 (line 1932): `$(1 + i)/\sqrt{2}$` printed in place of `$i$` in the displayed presentation of `$\mathcal{I}$`

- **Compiled source (`systems-imprimitivity.tex`, line 1932, `arXiv:2601.17075v1`)**:
  > `$\mathcal{I} := \langle \frac{1+i}{\sqrt{2}}, \frac{1+i+j+k}{2}, \frac{\tau+\sigma i-j}{2} \rangle, \quad \tau = \frac{1+\sqrt{5}}{2},\ \sigma = 1 - \tau.$`
- **Discrepancy**: Table 2 (line 897) gives the generating set $\{1, i, \frac{1+i+j+k}{2}, \frac{\tau+\sigma i-j}{2}\}$ for the binary icosahedral group $\mathcal{I}$ of order 120. Every element of $\mathcal{I} = \langle i, \frac{1+i+j+k}{2}, \frac{\tau+\sigma i-j}{2} \rangle$ has all four quaternion coordinates in $\mathbb{Q}(\sqrt{5})$, whereas $\Re((1+i)/\sqrt{2}) = \sqrt{2}/2 \notin \mathbb{Q}(\sqrt{5})$. Hence $(1+i)/\sqrt{2} \notin \mathcal{I}$, and the line 1932 generating set defines a different (strictly larger) subgroup of $S^3$.
- **Lean counterexample & repaired definition**:
  - `erratum_octGen1_not_mem_waldronI` (`SourceErrata.lean`): proves `octGen1 ∉ waldronI` and `Subgroup.closure {octGen1, hurwitzGen, icosGen1} ≠ waldronI`.
  - `waldronI` and `natCard_waldronI` (`= 120`) in `QuaternionicPolyhedralDefs.lean` formalize the Table 2 presentation of $\mathcal{I}$.

### 3. Section 5 (lines 2109–2114, proof of Theorem 5.2, case `$K = \mathcal{I}$`): typo in `$\beta$` and omitted `$\sqrt{2}$` factor in `$\Re(\beta q)$`

- **Compiled source (`systems-imprimitivity.tex`, lines 2109–2114, `arXiv:2601.17075v1`)**:
  > *"The $\mathcal{L}$ for $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$ is obtained from that for $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$ by adding $\beta = \frac{1 + \sigma j + \tau k}{2}$, so we must have $q = \alpha \frac{j-k}{\sqrt{2}}$, but this choice does not satisfy (i), i.e., $\Re(\beta q) = \Re(\frac{1 + \sigma j + \tau k}{2} \alpha \frac{j - k}{\sqrt{2}}) = \alpha \frac{\tau - \sigma}{2} \ne 0$..."*
- **Discrepancies**:
  1. Table 2 (lines 901–902) defines the fourth generator of $L_{20}^{\mathcal{I}}$ as $\beta = \frac{i + \sigma j + \tau k}{2} \in \mathcal{I}$ (`icosGen2`), not $\beta_{\mathrm{typo}} = \frac{1 + \sigma j + \tau k}{2}$ (`icosGen3Typo`). Although $\beta_{\mathrm{typo}}$ has unit norm, the product $\beta_{\mathrm{typo}} \cdot \frac{\tau + \sigma i - j}{2}$ has real part $1/4$ and therefore has infinite order (its $k$-th power has real part $c_k / 2^{k+1}$ with $c_k$ odd for all $k \ge 1$), so $\beta_{\mathrm{typo}} \notin \mathcal{I}$.
  2. For both $\beta_{\mathrm{typo}} = \frac{1 + \sigma j + \tau k}{2}$ and the Table 2 element $\beta = \frac{i + \sigma j + \tau k}{2}$, the real part is $\Re(\beta \cdot \alpha \frac{j-k}{\sqrt{2}}) = \alpha \frac{\tau - \sigma}{2\sqrt{2}}$, whereas line 2113 omits the factor $\sqrt{2}$ from the denominator. Since $\tau - \sigma = \sqrt{5} \ne 0$, the expression is still nonzero for $\alpha \ne 0$, so the proof conclusion for $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$ remains valid.
- **Lean counterexamples & repaired verification**:
  - `erratum_icosGen3Typo_mul_icosGen1_infinite_order` and `erratum_icosGen3Typo_not_mem_waldronI` (`SourceErrata.lean`): prove that `icosGen3Typo * icosGen1` has infinite order and hence `icosGen3Typo ∉ waldronI`.
  - `erratum_re_icosGen3Typo_jkDiag` (`SourceErrata.lean`): proves the exact value $\alpha(\tau - \sigma)/(2\sqrt{2})$ for both `icosGen3Typo` and `icosGen2`, and that it differs from $\alpha(\tau - \sigma)/2$ whenever $\alpha \ne 0$.
  - `isImprimitivitySystem_grpI_L20_1_iff` (`QuaternionicPolyhedral.lean`): proves the complete classification for $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$ using the Table 2 generator `icosGen2`.

### 4. Section 6, Waldron–Taylor comparison table (line 2260): `$|G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})|$` printed as `4068` instead of `4608`

- **Compiled source (`systems-imprimitivity.tex`, line 2260, `arXiv:2601.17075v1`)**:
  > The Section 6 Waldron–Taylor comparison table lists `|G| = 4068` in the row for $G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})$, whereas Table 2 (line 890) lists `4608`.
- **Discrepancy**: $G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})$ consists of all diagonal and anti-diagonal $2 \times 2$ matrices with entries in $\mathcal{O}$ ($|\mathcal{O}| = 48$), so its order is $2 \cdot 48^2 = 4608 \ne 4068$.
- **Lean verification**:
  - `natCard_grpO_OO` (`Nat.card grpO_OO = 4608`) and `natCard_grpO_OO_ne_4068` (`SourceErrata.lean`).

### Precision Note (Section 6, Final Example, line 2435)

Line 2435 concludes with the tentative remark *"It appears that the map $G(n,a,b,r) \mapsto G(\frac{2n}{a}, \frac{2n}{ar}, 2)$ is one-to-one."* Because this is phrased as an open observation rather than a proved claim, it is recorded here as a precision note rather than a discrepancy:

- For any **fixed** $n \ge 1$, the map $(a, b, r) \in \Lambda_n \mapsto (2n/a, 2n/(ar))$ is indeed injective (`dicyclic_to_complex_map_inj_fixed_n` in `ClassificationSummary.lean`).
- Across **varying** $n$, the map is not injective: $G(6, 1, 3, 2)$ (which has 3 systems of imprimitivity) and $G(12, 2, 3, 2)$ (which has 1 system of imprimitivity) are distinct quaternionic reflection groups that both map to $G(12, 6, 2)$ (`dicyclic_to_complex_map_not_inj_varying_n` in `ClassificationSummary.lean`).
