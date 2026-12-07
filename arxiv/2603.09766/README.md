# Foundations and Classification of Invariant Subalgebras of Grassmann Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mithat Konuralp Demir (mentor: Zahra Nazemian), *Foundations and Classification of Invariant Subalgebras of Grassmann Algebra*, `arXiv:2603.09766v1` (2026). All definitions, propositions, lemmas, corollaries, theorems, and examples across Sections 1–5 are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_09766`.

## Formalization Notes

Source: Mithat Konuralp Demir (Mentor: Zahra Nazemian), *Foundations and Classification of Invariant Subalgebras of Grassmann Algebra*, `arXiv:2603.09766v1` (2026).

### 1. Lower Summation Bound in `A_{odd}` and the `ℤ_2`-Grading Decomposition (Section 2.1)

- **Compiled location**: `sec2_exteriorAlgebra.tex`, Section 2.1, Definition (lines 19–24) and display (lines 28–29).
- **Source statement**: The definition defines
  $$A_{\mathrm{odd}} = \bigoplus_{i=1}^{\lceil n/2 \rceil} A_{2i+1}$$
  and line 29 asserts the $\mathbb{Z}_2$-grading decomposition $A = A_{\mathrm{even}} \oplus A_{\mathrm{odd}}$.
- **Note**: Starting the summation index at $i = 1$ omits the degree-$1$ component $A_1 = V$ (and extends past $n$ when $n$ is odd), so $A_{\mathrm{even}} \oplus A_{\mathrm{odd}}$ misses every nonzero vector in $V$ whenever $\dim(V) \ge 1$.
- **Counterexample**: Over any field $\kk$ (in particular the algebraically closed characteristic-zero field `AlgebraicClosure ℚ`), on $\bigwedge^*(\kk^1)$, the basis generator $e_0 = \iota(e_0) \in A_1$ is nonzero yet does not lie in $A_{\mathrm{even}} \sqcup \bigoplus_{i \ge 1} A_{2i+1}$, so $A_{\mathrm{even}} \sqcup A_{\mathrm{odd}}^{\mathrm{lit}} \ne \top$.
- **Formalized counterexample and repair**:
  - Counterexample: `Papers.arxiv_2603_09766.paperLiteralOdd_misses_grade_one` (for arbitrary `[Field K]`, instantiated at `AlgebraicClosure ℚ` in `algClosed_charZero_errata_and_classification_witness`) in `Papers/arxiv-2603.09766/Errata.lean`.
  - Amended definition and decomposition: `Papers.arxiv_2603_09766.exteriorOdd` ($\bigsqcup_{i \ge 0} A_{2i+1}$) and `exteriorEven_isCompl_exteriorOdd` in `Papers/arxiv-2603.09766/Preliminaries.lean`.

### 2. Unital Scalar Summand and `+2`-Closure in Theorem 5.30(b) (Section 5.2)

- **Compiled location**: `sec5_properties.tex`, Section 5.2, Theorem at lines 350–367.
- **Source statement**: Part (b) states that a nonzero $\mathrm{Aut}$-invariant subalgebra $B \subseteq A$ has the form
  $$B = \bigoplus_{k \in S} A_k \oplus \bigoplus_{k \ge 0} A_{i+2k}$$
  for some odd $j$, $S \in P_j = \{S \subseteq \{j, \dots, n\} \mid j \in S\}$, and even $0 < i \le j + 1$ satisfying $\{s + i \mid s \in S,\, s + i \le n\} \subseteq S$.
- **Note**:
  1. For a unital subalgebra $B \subseteq A$ (which includes $A_0 = \mathbb{k} \cdot 1$), $A_0$ is omitted from the direct sum in part (b) (unlike part (a), where $\mathbb{k} \oplus \cdots$ is written explicitly).
  2. When $i \ge 4$, the side condition $\{s + i \mid s \in S,\, s + i \le n\} \subseteq S$ does not enforce $+2$-step closure $\{s + 2 \mid s \in S,\, s + 2 \le n\} \subseteq S$. However, for any $\mathrm{Aut}$-invariant subalgebra $B$ over $\mathrm{char}(\mathbb{k}) = 0$, $A_s \subseteq B$ forces $A_{s+2} \subseteq B$ whenever $1 \le s$ and $s + 2 \le n$ (using automorphisms $e_0 \mapsto e_0 + e_k \wedge e_{k+1} \wedge e_{k+2}$), so every odd degree $j + 2k \le n$ above the minimal odd degree $j$ must lie in $B$.
- **Counterexample**: Over any characteristic-zero field $\kk$ (in particular the algebraically closed characteristic-zero field `AlgebraicClosure ℚ`), take $V = \kk^6$ ($n = 6$), $j = 3$, $S = \{3\} \in P_3$, and $i = 4$ (so $0 < 4 \le 3 + 1$ is even and $\{s + 4 \mid s \in \{3\},\, s + 4 \le 6\} = \emptyset \subseteq \{3\}$ holds vacuously). Let $\sigma \in \mathrm{Aut}_{\kk}(\bigwedge^* \kk^6)$ be the cubic shift sending $e_0 \mapsto e_0 + e_3 \wedge e_4 \wedge e_5$ and fixing $e_1, \dots, e_5$. For $w = e_0 \wedge e_1 \wedge e_2 \in A_3$,
  $$\sigma(w) = e_0 \wedge e_1 \wedge e_2 + e_3 \wedge e_4 \wedge e_5 \wedge e_1 \wedge e_2$$
  has a nonzero degree-$5$ component, so $\sigma(w)$ lies outside both the literal subspace $A_3 \oplus A_4 \oplus A_6$ and its unital subalgebra completion $A_0 \oplus A_3 \oplus A_4 \oplus A_6$.
- **Formalized counterexample and repair**:
  - Side-condition verification and counterexamples: `Papers.arxiv_2603_09766.paperLiteralCandidateB6_side_condition`, `paperLiteralCandidateB6_not_aut_invariant`, `paperLiteralCandidateB6UnitalSubalgebra_not_invariant`, and `algClosed_charZero_errata_and_classification_witness` in `Papers/arxiv-2603.09766/Errata.lean`.
  - Sharp characterization and proof: `Papers.arxiv_2603_09766.IsMixedTypeInvariantSubalgebra` (including `exteriorGrade K V 0` and full $+2$-step odd closure `⨆ k, exteriorGrade K V (j + 2*k)`) and `classification_invariant_subalgebras` in `Papers/arxiv-2603.09766/InvariantSubalgebras.lean`.

### Minor Notational and Typographical Notes

The following minor typographical slips in `arXiv:2603.09766v1` are disambiguated directly in the formalization without affecting the mathematical statements:

- `sec2_exteriorAlgebra.tex:33`: writes $A = \bigoplus_{i=1}^n \bigwedge^i A_i$ instead of $\bigoplus_{i=0}^n A_i$ (`exteriorAlgebra_isConnectedGraded`).
- `sec2_exteriorAlgebra.tex:66-67`: writes an ordered $k$-multi-index first as $(i_1, i_2, \dots, i_n)$ with $1 \le i_1 < \dots < i_k \le n$.
- `sec2_exteriorAlgebra.tex:101`: omits the $i = 0$ summand $\binom{n}{0} = 1$ in $\sum_{i=1}^n \binom{n}{i} = 2^n$ (`exteriorAlgebra_finrank`).
- `sec2_exteriorAlgebra.tex:272, 277`: writes $z = (y_1, y_2, y_3)$ and $x_3 y_2 y z_1$ in Example 2.23 (`r3_trivector_wedge_det`).
- `sec3_formalConstruction.tex:241`: writes $E(V) = T(V)/\langle v \otimes v \rangle$ when describing Method 2 with anti-commutator relations $\langle v \otimes w + w \otimes v \rangle$ (`tensorAntiCommTwoSidedIdeal`).
- `sec4_Determinant.tex:62, 67`: writes the Leibniz product as $\prod_{i=0}^n a_{i,\sigma(j)}$ rather than $\prod_{i=1}^n a_{i,\sigma(i)}$ (`det_eq_leibniz`).
- `sec4_Determinant.tex:130`: writes $\left|\mathrm{Hom}(\bigwedge^n V, \mathbb{k})\right| = 1$ (meaning dimension $1$, i.e., a unique normalized map sending $e_1 \wedge \dots \wedge e_n$ to $1$) (`det_unique_of_map_basis_eq_one`).
- `sec5_properties.tex:153, 200, 292`: writes $g(\tau_2)^{-1}$ for $g(\tau_1)^{-1}$, lowercase $a_{\mathrm{odd}}$ for $A_{\mathrm{odd}}$, and $\bigoplus A_n$ where $A_n$ overlaps $A_{\mathrm{even}}$ when $n$ is even (`center_exteriorAlgebra_eq`).

## Source & Attribution

- **Title**: *Foundations and Classification of Invariant Subalgebras of Grassmann Algebra*
- **Author(s)**: Mithat Konuralp Demir (Mentor: Zahra Nazemian)
- **Copyright**: Copyright © 2026 Mithat Konuralp Demir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09766 (`arXiv:2603.09766v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms, reusing canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`ExteriorAlgebra R M`, `⋀[R]^k M`, `TensorAlgebra R M`, `FreeAlgebra R ι`, `MvPolynomial ι R`, `AlternatingMap`, `Matrix.det`, `GradedAlgebra`, `TauCeti.Graded.extendByZero`, `TauCeti.ExteriorAlgebra.integerGrading`, `CliffordAlgebra.evenOdd`, `ExteriorAlgebra.algebraMapInv`, `ExteriorAlgebra.augIdeal`, `TauCeti.BimoduleDerivation`, `TauCeti.BimoduleDerivation.innerDerivation`, `Subalgebra K A`, `SemidirectProduct`).
- In Section 5.2, the paper states Theorem 5.30 (classification of `Aut`-invariant subalgebras, citing Demir and Nazemian, *Aut-stable subspaces of Grassmann algebras*, 2025) without proof. Here `classification_invariant_subalgebras` (`InvariantSubalgebras.lean`) proves both directions unconditionally under standard Lean axioms.
- Two mathematical statement discrepancies in `arXiv:2603.09766v1`—regarding the lower summation index in $A_{\mathrm{odd}}$ (`sec2_exteriorAlgebra.tex:22,29`) and the missing unital scalar summand and $+2$-closure in Theorem 5.30(b) (`sec5_properties.tex:350-367`)—are documented in `## Formalization Notes`, verified via explicit counterexamples in `Papers/arxiv-2603.09766/Errata.lean`, and repaired cleanly in `Preliminaries.lean` and `InvariantSubalgebras.lean`.
- Geometric illustrations (`images/1_vector.png`, `images/2_plane.png`, `images/3_parallelepiped.png`) and TikZ workflow/commutative diagrams visualize constructions whose algebraic content (bivector/trivector expansions in $\mathbb{R}^3$, universal property, and split short exact sequence) is formalized directly. Section 5.1's bibliographic remark referencing Djoković (1978) for the finer decomposition $\Gamma = N_1 \rtimes A_0$ is an expository citation rather than a stated result of the paper; inner derivations, their nilpotency, and the abelian commuting family of exponential automorphisms $\exp(D_a) = 1 + D_a \in N$ are formalized.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.09766.lean` | Umbrella export | Re-exports all seven modules below |
| `Papers/arxiv-2603.09766/Preliminaries.lean` | Section 1 (`rmk:altanti`, `grading`), Section 2.1 | `IsAlternatingBilin`, `IsAntiCommBilin`, `isAlternatingBilin_iff_isAntiCommBilin`, `char_two_isAntiCommBilin_iff_comm`, `char_two_antiComm_not_alternating`, `IsGroupGraded`, `IsNonnegZGraded`, `IsConnectedGraded`, `isConnectedGraded_extendByZero`, `exteriorGrade`, `exteriorAlgebra_isConnectedGraded`, `exteriorEven`, `exteriorOdd`, `exteriorEven_isCompl_exteriorOdd`, `exteriorAlgebra_map_smul_of_mem_exteriorGrade` |
| `Papers/arxiv-2603.09766/WedgeBasis.lean` | Section 2.2 (`prop:nil`, `prop:basis`, `prop:parity`, `prop:multinil`), Section 2.3 (`wedgedet`) | `iotaMulti_eq_zero_of_not_linearIndependent`, `iotaMulti_eq_zero_of_smul_eq`, `exteriorGradeBasis`, `exteriorGrade_finrank`, `exteriorAlgebra_finrank`, `exteriorGrade_finrank_four_example`, `iotaMulti_comp_perm`, `iotaMulti_swap_factors`, `graded_mul_comm`, `basis_exteriorAlgebra_mul_of_not_disjoint`, `exteriorGrade_eq_zero_of_finrank_lt`, `mul_eq_zero_of_finrank_lt_add`, `multivectorCodim`, `r3_bivector_wedge_expansion`, `r3_trivector_wedge_det`, `r3_trivector_wedge_det_eq_matrix_det` |
| `Papers/arxiv-2603.09766/FormalConstruction.lean` | Section 3.1–3.2 | `commutatorTwoSidedIdeal`, `freeAlgebraQuotCommEquiv`, `mvPolynomial_comm_example`, `mvPolynomial_isConnectedGraded`, `mvPolynomial_defining_properties`, `finiteSupportSubspace`, `freeVectorSpaceEquiv`, `tensorBilinSubmodule`, `tensorQuot_mk_bilin`, `tensorQuotEquiv`, `tensorSqTwoSidedIdeal`, `tensorQuotSqEquiv`, `tensorQuotSq_antiComm`, `char_two_quotSq_comm`, `tensorAntiCommTwoSidedIdeal`, `tensorQuotAntiComm_antiComm`, `tensorAntiCommTwoSidedIdeal_eq_tensorSqTwoSidedIdeal`, `tensorQuotAntiCommEquiv`, `tensorAntiCommTwoSidedIdeal_lt_tensorSqTwoSidedIdeal_zmod_two` |
| `Papers/arxiv-2603.09766/Determinant.lean` | Section 4.1–4.2 (`cor:detprop`, `detunique`) | `IsAlternatingLinearMap`, `IsAntiCommLinearMap`, `exteriorAlgebra_universal_property`, `exteriorAlgebra_universal_property_antiComm`, `matrixMinor`, `matrixCofactor`, `laplaceRowExpansion`, `laplaceColExpansion`, `det_eq_leibniz`, `det_eq_laplaceRowExpansion`, `det_eq_laplaceColExpansion`, `leibniz_eq_laplaceRowExpansion`, `det_is_alternating_multilinear`, `alternatingMap_eq_smul_basis_det`, `det_unique_of_map_basis_eq_one`, `iotaMulti_eq_det_smul_basis`, `IsNormalizedOrientedVolume`, `normalizedOrientedVolume_eq_det` |
| `Papers/arxiv-2603.09766/Automorphisms.lean` | Section 5.1 (`local`, `lem:dernil`) | `algebraMapInv_eq_zero_of_mem_exteriorGrade`, `exteriorMaximalIdeal`, `exteriorMaximalIdeal_restrictScalars_eq_augIdeal`, `exteriorAlgebra_isLocalRing`, `exteriorMaximalIdeal_unique`, `exteriorIdealFiltration`, `aut_stabilizes_idealFiltration`, `inducedFiltrationQuotientEquiv`, `gradeEquivFiltrationQuotient`, `gradeOneProj`, `glToAut`, `autToGL`, `higherOrderAutSubgroup`, `aut_short_exact_sequence`, `aut_unique_decomposition`, `autEquivSemidirectProduct`, `threeCycleBasisAut`, `threeCycleBasisAut_apply_ι_cases`, `innerDerivation_comp_innerDerivation_eq_zero`, `innerDerivation_mul_innerDerivation_eq_zero`, `expInnerDerivation`, `expInnerDerivation_mem_higherOrderAutSubgroup` |
| `Papers/arxiv-2603.09766/InvariantSubalgebras.lean` | Section 5.2 (`lem:comminv`, `lem:commeven`, `cor:eveninv`, Theorem 5.30) | `IsAutInvariantSubalgebra`, `commutatorSubalgebra`, `commutatorSubalgebra_invariant`, `commutatorSubalgebra_nontrivial`, `exteriorEven_comm_all`, `commutatorSubalgebra_eq_exteriorEven`, `exteriorEven_invariant`, `exteriorEven_nontrivial`, `center_invariant`, `center_exteriorAlgebra_eq`, `center_exteriorAlgebra_eq_exteriorEven_of_even`, `filtrationSubalgebra`, `filtrationSubalgebra_invariant`, `IsEvenTypeInvariantSubalgebra`, `IsMixedTypeInvariantSubalgebra`, `mem_decompose_of_isAutInvariantSubalgebra`, `exteriorGrade_le_of_mem_invariant`, `exteriorGrade_succ_le_of_odd_le`, `exteriorGrade_add_two_le_of_le`, `classification_invariant_subalgebras` |
| `Papers/arxiv-2603.09766/Errata.lean` | `sec2_exteriorAlgebra.tex:22,29`, `sec5_properties.tex:350-367` | `paperLiteralOddSubmodule`, `paperLiteralOdd_misses_grade_one`, `paperLiteralCandidateB6`, `paperLiteralCandidateB6Unital`, `paperLiteralCandidateB6UnitalSubalgebra`, `cubicShiftAut6`, `paperLiteralCandidateB6_side_condition`, `paperLiteralCandidateB6_not_aut_invariant`, `paperLiteralCandidateB6UnitalSubalgebra_not_invariant`, `algClosed_charZero_errata_and_classification_witness` |
