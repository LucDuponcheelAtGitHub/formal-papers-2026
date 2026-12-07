# Radicals in Primitive Axial Algebras (`arXiv:2602.11984v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Mamontov, Sergey Shpectorov, and Victor Zhelyabin,
*"Radicals in primitive axial algebras"* (`arXiv:2602.11984v1`).

## Formalization Notes

### Source Notes & Discrepancies (`arXiv:2602.11984v1`)

All formalizable definitions, lemmas, propositions, theorems, and corollaries in
`Radical.tex` (`arXiv:2602.11984v1`) are formalized under standard
Lean axioms. Below we document the zero-form boundary discrepancy in Corollary 7.2 and the
explicit non-triviality guards making Section 2's standing non-zero algebra convention explicit.

### 1. Zero Frobenius form in Section 7, Corollary 7.2 (`Radical.tex`, lines 610--613)

- **Source statement**:
  > *Suppose that either $0 \notin \mathcal{F}$ or $0 \in \mathcal{F}$ but $0 \notin 0 \ast 0$. If an
  > axial algebra $A$ admits a Frobenius form then $A/A^\perp$ is a simple algebra.*
- **Note**: In Section 2 (`Radical.tex`, lines 107 and 236--239), the paper explicitly allows
  the identically zero bilinear form $B = 0$ as a Frobenius form (so that every primitive axial
  algebra admits a Frobenius form). When $B = 0$, the Frobenius radical is $A^\perp = A$, and the
  quotient $A / A^\perp = A / A = \{0\}$ is the zero algebra. Under the standard definition of a
  simple algebra requiring non-zero multiplication (`NonAssocAlgebra.IsSimple`), the zero algebra
  $\{0\}$ is not simple.
- **Counterexample**:
  - `Papers.arxiv_2602_11984.not_forall_isSimple_quotient_frobeniusRadical` (in
    `Papers/arxiv_2602_11984/CorollariesAndMain.lean`) provides a counterexample to the literal unguarded universal
    statement of Corollary 7.2 under all standing hypotheses.
  - `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_frobeniusRadical_zero` and
    `Papers.arxiv_2602_11984.Ryba2D.not_isSimple_quotient_top` (in
    `Papers/arxiv_2602_11984/QuotientAndExamples.lean`) exhibit the concrete counterexample on the
    simple non-associative primitive $\{1, -1\}$-axial algebra `Ryba2D` over `ℚ` (where
    $0 \notin \{1, -1\}$, with `Ryba2D.not_mul_assoc` verifying non-associativity) equipped with
    the zero Frobenius form $B = 0$, for which $A^\perp = \top$ and $A / A^\perp$ has trivial
    multiplication and is not simple.
- **Formalization**:
  - `Papers.arxiv_2602_11984.isSimple_quotient_frobeniusRadical` (in
    `Papers/arxiv_2602_11984/CorollariesAndMain.lean`) proves that $A / A^\perp$ is a simple
    $K$-algebra whenever $0 \notin \mathcal{F}$ or $0 \notin 0 \ast 0$ and the Frobenius form $B$ is
    non-zero ($B \neq 0$, equivalently $A^\perp \neq A$).
  - `Papers.arxiv_2602_11984.subsingleton_or_isSimple_quotient_frobeniusRadical` (in
    `Papers/arxiv_2602_11984/CorollariesAndMain.lean`) establishes the unconditional dichotomy:
    without assuming $B \neq 0$, the quotient $A / A^\perp$ is either subsingleton (when $B = 0$) or
    a simple $K$-algebra (when $B \neq 0$).

### 2. Standing non-zero algebra guards in Section 2 (`Radical.tex`, lines 306--313)

- **Context**: In Lean, `AxialAlgebra.IsAxialAlgebra K F ∅` and
  `AxialAlgebra.IsPrimitiveAxialAlgebra K F ∅` hold vacuously on the zero algebra $\{0\}$ (since
  `NonUnitalAlgebra.adjoin K ∅ = ⊤` when `Subsingleton A`), whereas `Radical.tex` Section 2
  tacitly assumes all axial algebras under consideration are non-zero.
- **Formalization**:
  - **Lemma 2.12** (`Radical.tex`, lines 306--310):
    `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff` and
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff` (in
    `Papers/arxiv_2602_11984/RadicalsAndBlocks.lean`) include `[Nontrivial J]` ($|J| \ge 2$)
    together with `[∀ j, Nontrivial (A j)]` (each summand algebra $A_j$ is non-zero), alongside
    the minimal-hypothesis companions `isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial` and
    `isPrimitiveAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial` requiring only two distinct
    non-trivial summands.
  - **Unitality remark** (`Radical.tex`, lines 312--313):
    `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_exists_left_id` (in
    `Papers/arxiv_2602_11984/RadicalsAndBlocks.lean`) includes `[Nontrivial A]` alongside
    `IsEmpty (A ≃ₙₐ[K] K)`, excluding the zero algebra $\{0\}$ (which is not isomorphic to $K$
    and admits $0$ as a multiplicative identity for any fusion law $\mathcal{F}$ via $X = \emptyset$).

## Source & Attribution

- **Title**: *Radicals in primitive axial algebras*
- **Author(s)**: Andrey Mamontov, Sergey Shpectorov, Victor Zhelyabin
- **Copyright**: Copyright © 2026 Andrey Mamontov, Sergey Shpectorov, Victor Zhelyabin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11984 (`arXiv:2602.11984v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside the namespace `Papers.arxiv_2602_11984` on top of the reusable non-associative
and axial algebra carriers in `PaperLib.Algebra.NonAssociative`:

1. **Main Radical Inclusion Theorem (`Theorem 1.1` & `Section 7`)**:
   For any primitive $\mathcal{F}$-axial algebra $(A, X)$ over a field $K$ equipped with a
   Frobenius bilinear form $B$ (including $B = 0$),
   $$R(A) \subseteq J(A) \subseteq A^\perp,$$
   where $R(A)$ is the axial radical (the largest two-sided ideal disjoint from $X$), $J(A)$ is the
   Jacobson radical (the intersection of all maximal two-sided ideals), and $A^\perp$ is the radical
   of $B$ (`axialRadical_le_jacobsonRadical_and_le_frobeniusRadicalIdeal`). When all generating axes
   are non-singular ($B(a, a) \neq 0$ for all $a \in X$), all three radicals coincide
   (`axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal`).
2. **Axial Algebras, Frobenius Radical, Direct Sums, and Blocks (`Sections 2--4`)**:
   Eigenspace component invariance in ideals (`eigenProj_mem_ideal`), orthogonality of distinct
   eigenspaces (`eigenspace_orthogonal_of_ne`), characterization $a \in A^\perp \iff B(a, a) = 0$
   for primitive axes, coincidence $R(A) = A^\perp$ under axis non-singularity, support of
   primitive axes in orthogonal direct sums (`exists_coord_of_isPrimitiveAxis_orthogonalSum`),
   necessary and sufficient fusion-law conditions $0 \in \mathcal{F}$ and $0 \in 0 \star 0$ for
   non-trivial orthogonal direct sums and unitality, generator blocks $I_a$, indecomposability
   criterion $A = I_a$, domination and equivalence relations, projection digraphs,
   non-orthogonality graphs, and $R(A) \subseteq J(A)$ (`axialRadical_le_jacobsonRadical`).
3. **Ideal Complements and Semisimplicity under Non-Degenerate Frobenius Forms (`Sections 5--6`)**:
   When $A^\perp = 0$, every two-sided ideal $U$ splits as a direct summand $A = U \oplus A_2$
   where $U = \langle X \cap U \rangle_{\mathrm{alg}}$ and
   $A_2 = \langle X \setminus U \rangle_{\mathrm{alg}}$ (`ideal_complement_decomposition`),
   axis domination is symmetric (`axisDominates_symm_of_frobeniusRadical_eq_bot`),
   $A = \bigoplus_{c \in C} I_c$ is an internal direct sum of simple primitive $\mathcal{F}$-axial
   block ideals (`semisimple_of_frobeniusRadical_eq_bot`), and $J(A) = 0$
   (`jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot`).
4. **Quotients by $A^\perp$, Jordan-Type Algebras, and Majorana Algebras (`Section 7`)**:
   Semisimplicity of $A / A^\perp$ (`semisimple_quotient_frobeniusRadical`), simplicity of
   $A / A^\perp$ when $0 \notin \mathcal{F}$ or $0 \notin 0 \star 0$ and $B \neq 0$
   (`isSimple_quotient_frobeniusRadical`), unconditional dichotomy
   `Subsingleton (A ⧸ A^\perp) ∨ IsSimple K (A ⧸ A^\perp)`
   (`subsingleton_or_isSimple_quotient_frobeniusRadical`), explicit zero-form refutation on `Ryba2D`
   (`not_forall_isSimple_quotient_frobeniusRadical`,
   `Ryba2D.not_isSimple_quotient_frobeniusRadical_zero`, `Ryba2D.not_isSimple_quotient_top`; see
   `## Formalization Notes`), coincidence $R(A) = J(A) = A^\perp$ and semisimplicity of $A / A^\perp$ for
   primitive axial algebras of Jordan type $\eta$ (`jordanFusionLaw_radicals_eq_and_semisimple`), and
   semisimplicity of every Majorana algebra as a direct sum of simple Majorana block ideals
   (`isMajoranaAlgebra_semisimple`).
5. **Hull-Kernel Topology and Non-Annihilation Graph (`Sections 8--9`)**:
   Perfection of axial algebras ($A^2 = A$), semisimplicity when $J(A) = 0$ and of $A / J(A)$
   (`semisimple_quotient_jacobsonRadical`), discreteness of the hull-kernel topology on maximal
   two-sided ideals (`discreteTopology_maximalIdeal`), the non-annihilation graph $\Delta$ on $X$
   (`nonAnnihilationGraph`), and the Section 9 equivalences and component containment theorems
   (`exists_nonzero_frobeniusForm_iff_exists_block_nonzero_frobeniusForm`,
   `axialRadical_eq_jacobsonRadical_iff_disjoint`,
   `isIndecomposable_iff_isSimple_of_frobeniusRadical_eq_bot`,
   `isIndecomposable_iff_isSimple_of_isMajoranaAlgebra`,
   `nonAnnihilationGraph_not_adj_of_isInternal`,
   `exists_mem_of_reachable_nonAnnihilationGraph`,
   `exists_mem_of_connectedComponent_nonAnnihilationGraph`).

## Module Map

- `Papers/arxiv_2602_11984/QuotientAndExamples.lean`: ideal-subalgebra axis and Miyamoto
  inheritance, quotient axial algebras $A / I$ with induced Frobenius forms, and the 2-dimensional
  non-associative $\{1, -1\}$-axial benchmark algebra `Ryba2D` over `ℚ`.
- `Papers/arxiv_2602_11984/RadicalsAndBlocks.lean`: Sections 2--4 (`R(A)`, `A^\perp`, orthogonal
  direct sums and unitality criteria, generator blocks $I_a$, axis domination and equivalence,
  projection digraphs, non-orthogonality graphs, and `R(A) \subseteq J(A)`).
- `Papers/arxiv_2602_11984/IdealComplementSemisimplicity.lean`: Sections 5--6 (magma closure,
  ideal complement splitting, symmetry of domination, semisimplicity under $A^\perp = 0$, and
  $J(A) = 0$).
- `Papers/arxiv_2602_11984/HullKernelTopology.lean`: Section 8 (perfection, semisimplicity under
  $J(A) = 0$ and modulo $J(A)$, and discreteness of the hull-kernel topology).
- `Papers/arxiv_2602_11984/CorollariesAndMain.lean`: Theorem 1.1, Section 7 corollaries, Section 9
  non-annihilation graph and structural equivalences, and intended-domain witnesses (`Ryba2D` and
  `AxialAlgebra.Matsuo3C`).
- `## Formalization Notes`: boundary-case analysis for Corollary 7.2 when $B = 0$ and explicit
  non-triviality guards for Section 2's standing non-zero algebra convention.

## Scope & Open Questions

- All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 1--9 of
  `arXiv:2602.11984v1` are formalized under standard Lean axioms (with the zero-form boundary case
  of Corollary 7.2 refuted and repaired as documented in `## Formalization Notes`).
- Section 9 of the source paper concludes with five open questions (concerning whether
  $R(A) = J(A)$ in general, whether every axial block is indecomposable, whether dominance can be
  non-symmetric, whether summands of the finest direct-sum decomposition correspond to connected
  components of $\Delta$, and whether $\Delta$ is connected for every simple Majorana algebra);
  these are explicitly stated as open problems in the source paper rather than theorems.
