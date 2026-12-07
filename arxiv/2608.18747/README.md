# Characteristic Adjacency Matrix Associated with a Hypergraph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Alain Bretto** and **Alain Faisant**, *"Characteristic adjacency matrix associated with a hypergraph"* (`arXiv:2608.18747`).

## Formalization Notes

The notes below record statement clarifications encountered while formalizing Alain Bretto and Alain Faisant, *"Characteristic adjacency matrix associated with a hypergraph"*, `arXiv:2608.18747` (`articleJLAAA2026.tex`). Each note cites the compiled LaTeX location, describes the mathematical point concisely, and links both the compiling Lean counterexample on genuine hypergraph or matrix carriers and the corresponding sharpened theorem(s).

---

### 1. Row and Column Counts of $\pm i$ Entries (Section 4, Proposition 4.1(iii), lines 362–363)

- **Source statement (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 362–363)**: For a row or column $(x, e)$ of $A_H$, the number of $1$s is $|e| - 1$ and "the number of $i$ on the row $(x, e)$ (resp. on the column $(x, e)$) is $d_H(x) - 1$."
- **Clarification**: Consistent with the shorthand $\pm i$ introduced in Section 3, Remark 2 (lines 299–304), $d_H(x) - 1$ counts off-diagonal entries in the vertex star equal to $+i$ or $-i$ combined. Counting $+i$ entries alone gives $|\{a \in H(x) : e < a\}|$, which vanishes whenever $e$ is the largest hyperedge incident to $x$.
- **Lean counterexample & sharpened statements** ([`Defs.lean`](Papers/arxiv_2608_18747/Defs.lean)):
  - Counterexample to the literal $+i$-only count on the well-formed simple hypergraph of Figure 1: `exists_row_count_pos_I_ne_degree_sub_one`.
  - Exact separate counts of $+i$ and $-i$: `ncard_row_eq_I`, `ncard_row_eq_neg_I`, `ncard_col_eq_I`, `ncard_col_eq_neg_I`.
  - Combined count $d_H(x) - 1$ of $\pm i$ entries: `ncard_row_eq_I_or_neg_I`, `ncard_col_eq_I_or_neg_I`.

---

### 2. Basis-Order Correspondence in the Dual Matrix Rule (Section 4, Proposition 4.2, lines 406–414)

- **Source statement (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 406–414)**: Starting from $A_H$ in basis $VE$, replacing $\pm i \mapsto 1$, upper-triangular $1 \mapsto +i$, and lower-triangular $1 \mapsto -i$ yields the matrix of $\mathfrak{A}_{H^*}$ in basis $V^*E^*$.
- **Clarification**: Under transpose duality $V^* = E$ and $E^* = V$, the reverse-lexicographic order on $V^*E^*$ (ordering first by dual edge $x \in V$, then by dual vertex $e \in E$) corresponds to the *lexicographic* order $VE^l$ on $H$, rather than $VE^{rl}$. Accordingly, the entrywise substitution transforms the lexicographically ordered matrix $A_H^l$ (`adjMatrixLex H`) into the reverse-lexicographically ordered dual matrix $A_{H^*}$ (`adjMatrixRevLex H.dual`, matching the worked matrix on lines 446–453), and transforms $A_H$ (`adjMatrixRevLex H`) into $A_{H^*}^l$ (`adjMatrixLex H.dual`).
- **Lean counterexample & sharpened statements** ([`Defs.lean`](Papers/arxiv_2608_18747/Defs.lean)):
  - Counterexample showing `dualMatrixTransform (adjMatrixRevLex figureOneHypergraph)` differs from `adjMatrixRevLex figureOneHypergraph.dual`: `dualMatrixTransform_adjMatrixRevLex_ne_dual_revLex_figureOne`.
  - Exact duality transformations: `dualMatrixTransform_adjMatrixLex` ($VE^l \to V^*E^*$) and `dualMatrixTransform_adjMatrixRevLex` ($VE^{rl} \to (V^*E^*)^l$).

---

### 3. Edge-Order Sensitivity in Similarity and Isomorphism Characterizations (Section 4, Remark 3, lines 379–388; Section 5, Theorem 5.1, lines 858–864; Section 6, Corollary 6.2, lines 1089–1096)

- **Source statements (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 379–388, 858–864, 1089–1096)**: Remark 3 notes that re-ordering $V$ and $E$ conjugates $\mathfrak{A}_H$ to a similar matrix; Theorem 5.1 and Corollary 6.2 state that two hypergraphs $H$ and $H'$ are isomorphic if and only if $\mathfrak{A}_H$ and $\mathfrak{A}_{H'}$ are intertwined by a flag-bijective linear isomorphism (equivalently, $G_H \simeq G_{H'}$).
- **Clarification**: Changing the vertex order on $V$ or passing between $VE^{rl}$ and $VE^l$ for a fixed edge order permutes the flag basis and preserves similarity (`exists_perm_adjMatrixRevLex_of_linearOrder_verts`, `exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex`). However, the signs of the $\pm i$ entries depend on the relative linear order of incident hyperedges at each vertex: permuting $E$ can reverse arc orientations around a cycle in $G_H$ and alter the characteristic polynomial of $A_H$ (and for $H = H'$, an arbitrary bijection of $E$ without a compatible permutation of $V$ need not be a hypergraph automorphism). Specifically:
  1. The reconstruction implication $(ii) \Rightarrow (i)$ holds unconditionally for arbitrary fixed edge orders on $E$ and $E'$.
  2. For fixed linear orders on $E$ and $E'$, $(ii)$ is equivalent to the existence of a *star-order-preserving* hypergraph isomorphism (`HypergraphIso.IsStarOrderPreserving`, which holds in particular when the edge bijection is order-preserving).
  3. Unordered hypergraph isomorphism $H \simeq H'$ is equivalent to the existence of a linear order on $E'$ for which $\mathfrak{A}_H$ and $\mathfrak{A}_{H'}$ admit a flag-bijective intertwiner (equivalently, $G_H \simeq G_{H'}$).
- **Lean counterexample & sharpened statements** ([`Isomorphism.lean`](Papers/arxiv_2608_18747/Isomorphism.lean)):
  - Counterexample on the $2$-uniform, $2$-regular simple linear $4$-cycle `cycleFourHypergraph`, where swapping two hyperedge indices changes $\mathrm{tr}(A_H^8)$ from $544$ to $576$, precluding matrix similarity over $\mathbb{C}$, basis-bijective intertwining, and mixed-graph isomorphism: `trace_pow_eight_adjMatrix_cycleFour_ne`, `not_exists_unit_conj_cycleFour_adjMatrix_fin8`, `cycleFour_fixed_order_counterexample`.
  - Unconditional reconstruction $(ii) \Rightarrow (i)$: `nonempty_hypergraphIso_of_isBasisIntertwiner`, `nonempty_hypergraphIso_of_mixedGraphIso`.
  - Fixed-order equivalence: `exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso`, `nonempty_mixedGraphIso_iff_exists_starOrderPreserving_iso`.
  - Existential-order equivalence: `nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner`, `nonempty_hypergraphIso_iff_exists_linearOrder_mixedGraphIso`.

---

### 4. One-Uniform Quadratic Forms and Loop Zero Eigenvalues (Section 4, Remark 5, lines 524–526; Remark 6, lines 562–564)

- **Source statements (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 524–526 and 562–564)**: Remark 5 states that if $|\varepsilon(e)| = 1$ for all $e$, then $\langle \mathfrak{A}_H(\xi) \mid \xi \rangle = 0$ for all $\xi$. Remark 6 states that if a loop exists, then $\lambda = 0 \in \mathrm{Spec}(\mathfrak{A}_H)$.
- **Clarification**:
  1. When $|\varepsilon(e)| = 1$ for all $e \in E$ (`H.IsUniform 1`), if $\varepsilon$ is injective on $E$ (no parallel loops), every vertex has degree at most $1$, so $A_H = 0$ and $\langle \mathfrak{A}_H(\xi) \mid \xi \rangle = 0$ for all $\xi$. When parallel loops on the same vertex are permitted (as allowed by $\varepsilon : E \to \mathcal{P}(V)$ in Section 2), $\langle \mathfrak{A}_H(\xi) \mid \xi \rangle = 0$ for all $\xi$ holds if and only if $d_H(x) \le 1$ for every $x \in V$.
  2. An *isolated* loop ($|\varepsilon(e)| = 1$ at a vertex $x$ of degree $d_H(x) = 1$) gives a zero row/column of $A_H$, so its basis vector lies in $\ker(\mathfrak{A}_H)$ and $0 \in \mathrm{Spec}(\mathfrak{A}_H)$. If a loop is incident to a vertex of degree $\ge 2$, $0$ need not be an eigenvalue of $\mathfrak{A}_H$.
- **Lean counterexamples & sharpened statements** ([`UniformBounds.lean`](Papers/arxiv_2608_18747/UniformBounds.lean)):
  - Counterexamples: `exists_inner_adjEndo_self_ne_zero_twoLoopsHypergraph` (well-formed $1$-uniform `twoLoopsHypergraph`) and `zero_notMem_spectrum_adjEndo_twoLoopsWithEdgeHypergraph` (well-formed linear hypergraph `twoLoopsWithEdgeHypergraph` with pairwise distinct hyperedges $\{0\}$, $\{1\}$, $\{0, 1\}$ and invertible $\mathfrak{A}_H$).
  - Sharpened statements: `forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one`, `inner_adjEndo_self_eq_zero_of_isUniform_one_of_injOn`, and `zero_mem_spectrum_adjEndo_of_isolated_loop`.

---

### 5. Linearity in the $2$-Section Degree Bound for $k$-Uniform Hypergraphs (Section 4, Corollary 4.5, lines 629–639)

- **Source statement (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 629–639)**: For a $k$-uniform hypergraph $H$ with $k \ge 2$, $k - 1 \le \lambda_{\max}(H) \le \Delta(H) + k - 2 \le \Delta([H]_2)$, using $\Delta([H]_2) = (k - 1)\Delta(H)$ on line 637.
- **Clarification**: In a $k$-uniform hypergraph, distinct hyperedges containing $x$ contribute disjoint `(k - 1)`-element neighbor sets in $[H]_2$ when $H$ is *linear* (`IsLinear H`), giving $\Delta([H]_2) = (k - 1)\Delta(H)$ and the full chain $k - 1 \le \lambda_{\max}(H) \le \Delta(H) + k - 2 \le \Delta([H]_2)$. Without linearity, hyperedges sharing two or more vertices overlap in $[H]_2$, so $\Delta([H]_2)$ can be strictly smaller than both $\Delta(H) + k - 2$ and $\lambda_{\max}(H)$, while $k - 1 \le \lambda_{\max}(H) \le \Delta(H) + k - 2 \le (k - 1)\Delta(H)$ holds unconditionally.
- **Lean counterexample & sharpened statements** ([`UniformBounds.lean`](Papers/arxiv_2608_18747/UniformBounds.lean)):
  - Counterexample on the well-formed simple $3$-uniform hypergraph `uniformThreeCounterexample` ($4$ vertices, hyperedges $\{0, 1, 2\}$, $\{0, 1, 3\}$, $\{0, 2, 3\}$), where $\Delta(H) = 3$, $\Delta([H]_2) = 3$, $\Delta(H) + 3 - 2 = 4$, and $\lambda_{\max}(H) \ge 46 / 15 > 3 = \Delta([H]_2)$: `maxDegreeTwoSection_lt_maxDegree_add_three_sub_two_uniformThreeCounterexample`, `maxDegreeTwoSection_lt_lambdaMax_uniformThreeCounterexample`.
  - Unconditional $k$-uniform chain and linear $k$-uniform $[H]_2$ chain: `lambdaMax_bounds_of_isUniform`, `maxDegreeTwoSection_eq_of_isUniform_of_isLinear`, `lambdaMax_bounds_of_isUniform_of_isLinear`.

---

### 6. Odd-Dimension Boundary Case $n = 1$ and Looplessness in Inertia Bounds (Section 4.2, Lemma 4.6(v), line 672; Proposition 4.7(i)–(ii), lines 696–713)

- **Source statements (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 672, 687, 696–713)**:
  1. Lemma 4.6(v) states that if $n$ is odd then $\nu_1(N_n) \ge \sqrt{n}$, and Proposition 4.7(i) deduces $\lambda_{\max}(H) \ge \sqrt{\Delta(H)}$ when $\Delta(H)$ is odd.
  2. Proposition 4.7(ii) states $|\mathrm{Spec}^+(A_H)| \ge \lceil \Delta(H) / 2 \rceil$ and $|\mathrm{Spec}^-(A_H)| \ge \lfloor \Delta(H) / 2 \rfloor$.
- **Clarification**:
  1. In the proof of Lemma 4.6(v) on line 687, writing $n = 2t + 1$ and dividing $(2t + 1)(2t) \le 2t\,\nu_1^2$ by $2t$ requires $t \ge 1$ ($n \ge 3$); at $n = 1$, $N_1 = (0)$ has $\nu_1 = 0 < 1 = \sqrt{1}$. Consequently, for odd $\Delta(H)$, $\lambda_{\max}(H) \ge \sqrt{\Delta(H)}$ holds unconditionally when $\Delta(H) \ge 3$, and holds for all odd $\Delta(H)$ (including $\Delta(H) = 1$) when $H$ is loopless (`IsLoopless H`).
  2. In the proof of Proposition 4.7(ii) on line 696, Cauchy interlacing with $N_s$ ($s = \Delta(H)$) gives $\lambda_{\lceil s / 2 \rceil} \ge \nu_{\lceil s / 2 \rceil}(N_s) \ge 0$, where $\nu_{t + 1}(N_{2t + 1}) = 0$ for odd $s = 2t + 1$. Thus for arbitrary hypergraphs (allowing loops), $A_H$ has at least $\lceil \Delta(H) / 2 \rceil$ nonnegative and nonpositive eigenvalues and at least $\lfloor \Delta(H) / 2 \rfloor$ strictly positive and strictly negative eigenvalues. When $H$ is loopless (`IsLoopless H`), adjoining a second flag on an incident hyperedge to $N_{2t + 1}$ produces a $(2t + 2) \times (2t + 2)$ principal submatrix of determinant $(-1)^{t + 1}$, proving that $A_H$ has at least $\lceil \Delta(H) / 2 \rceil$ *strictly* positive eigenvalues (and at least $\lceil \Delta(H) / 2 \rceil \ge \lfloor \Delta(H) / 2 \rfloor$ strictly negative eigenvalues).
- **Lean counterexamples & sharpened statements** ([`Interlacing.lean`](Papers/arxiv_2608_18747/Interlacing.lean)):
  - Counterexamples: `tournamentEigenvalues₀_one_lt_sqrt_one` ($n = 1$), `lambdaMax_lt_sqrt_maxDegree_singleLoopHypergraph` (well-formed `singleLoopHypergraph` with $\Delta(H) = 1$ and $\lambda_{\max}(H) = 0 < 1$), and `ncard_pos_charEigenvalues₀_lt_threeLoopsHypergraph` (well-formed `threeLoopsHypergraph` with $\Delta(H) = 3$ and $|\{\lambda_i > 0\}| = 1 < 2 = \lceil 3 / 2 \rceil$).
  - Sharpened statements: `sqrt_le_tournamentEigenvalues₀_zero_of_odd`, `sqrt_maxDegree_le_lambdaMax_of_odd_of_three_le`, `sqrt_maxDegree_le_lambdaMax_of_odd_of_isLoopless`, `le_ncard_nonneg_charEigenvalues₀`, `div_two_maxDegree_le_ncard_pos_charEigenvalues₀`, `div_two_maxDegree_le_ncard_neg_charEigenvalues₀`, and `inertia_bounds_charEigenvalues₀_of_isLoopless`.

---

### 7. Off-Diagonal Modulus Dominance for Hermitian Matrices (Section 6.2, Remark 8, lines 1277–1279)

- **Source statement (`arXiv:2608.18747`, `articleJLAAA2026.tex`, lines 1277–1279)**: Following the proof of Proposition 6.6(i), Remark 8 summarizes diagonal dominance by writing that if a Hermitian matrix $A = (a_{i,j})$ satisfies $a_{i,i} \ge 0$ and $\forall i,\; |\sum_j a_{i,j}| \le a_{i,i}$, then $A$ is positive semidefinite.
- **Clarification**: As used in the proof of Proposition 6.6(i) itself (line 1272), Hermitian diagonal dominance requires the sum of the moduli of the off-diagonal entries to be bounded by the diagonal entry: $\sum_{j \neq i} |a_{i,j}| \le \mathrm{Re}(a_{i,i})$. Placing the absolute value outside the row sum allows off-diagonal cancellations that do not preserve positive semidefiniteness.
- **Lean counterexample & sharpened statements** ([`AssociatedGraphs.lean`](Papers/arxiv_2608_18747/AssociatedGraphs.lean)):
  - Counterexample on the real symmetric $4 \times 4$ matrix `remarkSevenCounterexample` (with $a_{i,i} = 1$, $|\sum_j a_{i,j}| = 1 \le a_{i,i}$, $|\sum_{j \neq i} a_{i,j}| = 0 \le a_{i,i}$, and $v^* A v = -4 < 0$ for $v = (1, -1, 1, -1)$): `not_posSemidef_of_abs_row_sum_le_diag`.
  - Hermitian diagonal dominance and positive semidefiniteness of $\mathcal{L}_H$: `posSemidef_of_isHermitian_of_offDiag_sum_le_re`, `posSemidef_laplacianMatrix`.

## Source & Attribution

- **Title**: *Characteristic adjacency matrix associated with a hypergraph*
- **Author(s)**: Alain Bretto, Alain Faisant
- **Copyright**: Copyright © 2026 Alain Bretto, Alain Faisant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18747 (`arXiv:2608.18747v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All definitions, propositions, lemmas, theorems, corollaries, applications, and mathematical remarks of `arXiv:2608.18747` (`articleJLAAA2026.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no conditional conjecture assumptions.

For an edge-indexed finite hypergraph $H = (V; E, \varepsilon)$ modeled on `MultiHypergraph V E` with flag set $VE = \{(x, e) \in V \times E : x \in \varepsilon(e)\}$ (`H.flags`) and a linear order on $E$, the characteristic adjacency matrix $A_H \in M_{VE}(\mathbb{C})$ (`adjMatrix H`) has entries:
- $1$ when $x \neq x'$ and $e = e'$ (flags sharing a hyperedge),
- $+i$ when $x = x'$ and $e < e'$,
- $-i$ when $x = x'$ and $e > e'$,
- $0$ otherwise.

This matrix represents a symmetric endomorphism $\mathfrak{A}_H$ (`adjEndo H`) on the complex Euclidean flag space $\mathbb{C}^{VE}$ (`EuclideanSpace ℂ H.flags`) and coincides with the $\alpha$-Hermitian adjacency matrix (at $\alpha = i$) of the associated mixed graph $G_H$ (`associatedMixedGraph H`). Where statements in the preprint depend on tacit hypotheses such as linearity, looplessness, star-order compatibility, or off-diagonal modulus dominance, both the exact sharpened theorems and concrete counterexamples on well-formed hypergraphs and Hermitian matrices are proved (documented in `## Formalization Notes`).

## Module Architecture & Source Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2608_18747` and are exported by [`Papers/arxiv-2608.18747.lean`](Papers/arxiv_2608_18747/):

| Source section (`articleJLAAA2026.tex`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (lines 202–235) | Flag-incidence reconstruction, empty hyperedges, isolated vertices, well-formedness, degrees, rank, transpose duality, simple/linear hypergraphs | [`Defs.lean`](Papers/arxiv_2608_18747/Defs.lean) | `IsEmptyEdge`, `IsIsolatedVert`, `hypergraphOfIncidence`, `flags_hypergraphOfIncidence`, `hypergraphOfIncidence_flags`, `IsWellFormed`, `maxDegree`, `minDegree`, `rank`, `edgeDegree`, `IsLoopless`, `IsSimple`, `IsLinear` |
| Section 3 (lines 239–350) | Flag orders $VE^{rl}$ and $VE^l$, endomorphism $\mathfrak{A}_H$, Gaussian-integer lift and complex matrix $A_H$, Figure 1 benchmark | [`Defs.lean`](Papers/arxiv_2608_18747/Defs.lean) | `FlagRevLex`, `FlagLex`, `associatedMixedGraph`, `adjMatrix`, `adjMatrixGaussian`, `adjEndo`, `row_sum_adjMatrix_flagBasis`, `adjMatrixRevLex`, `adjMatrixLex`, `figureOneHypergraph` |
| Section 4, Prop. 4.1 (lines 356–377), Rem. 3 (lines 379–401), Prop. 4.2 (lines 406–458) | Hermiticity, orthonormal diagonalizability, maximal principal $1$-blocks ($M_{|e|}$) and $i$-blocks ($N_{d(x)}$), row/column entry counts, vertex-order similarity, transpose-duality matrix transformation | [`Defs.lean`](Papers/arxiv_2608_18747/Defs.lean) | `isHermitian_adjMatrix`, `exists_orthonormal_eigenbasis_adjMatrix`, `submatrix_adjMatrixRevLex_edgeFiber`, `eq_edgeFiber_of_forall_adjMatrix_eq_one`, `ncard_row_eq_one`, `ncard_row_eq_I_or_neg_I`, `submatrix_adjMatrixLex_vertFiber`, `eq_vertFiber_of_forall_adjMatrix_I_block`, `exists_perm_adjMatrixLex_eq_submatrix_adjMatrixRevLex`, `dualMatrixTransform_adjMatrixLex` |
| Section 4, Rem. 4 (lines 461–463), Prop. 4.3 (lines 465–557), Cor. 4.4 (lines 583–610) | Algebraic real spectrum, orthogonal eigenspaces, Rayleigh variational bounds, $\lambda_{\min} \le -1 < 1 \le \lambda_{\max}$, rank/degree bounds, first two spectral moments, parity identity, trace and partial subhypergraph interlacing | [`SpectralBounds.lean`](Papers/arxiv_2608_18747/SpectralBounds.lean) | `charEigenvalues₀`, `lambdaMax`, `lambdaMin`, `hermitianRayleigh`, `exists_int_charpoly_adjEndo`, `im_eq_zero_and_isAlgebraic_of_mem_spectrum_adjEndo`, `lambdaMin_eq_sInf_unit_sphere`, `lambdaMax_eq_sSup_unit_sphere`, `lambdaMin_le_neg_one_and_one_le_lambdaMax`, `prop_firstProperties_iv`, `sum_charEigenvalues₀`, `sum_sq_charEigenvalues₀`, `even_sum_degree_add_card_inc`, `lambdaMin_and_lambdaMax_traceSubhypergraph`, `lambdaMin_and_lambdaMax_partialSubhypergraph` |
| Section 4, Rem. 5 (lines 524–526), Rem. 6 (lines 562–564), Cor. 4.5 (lines 629–639) | $k$-uniform and linear $2$-section degree bounds, $1$-uniform quadratic form characterization, isolated-loop zero eigenvalues, and non-linear/loop counterexamples | [`UniformBounds.lean`](Papers/arxiv_2608_18747/UniformBounds.lean) | `lambdaMax_bounds_of_isUniform`, `maxDegreeTwoSection_eq_of_isUniform_of_isLinear`, `lambdaMax_bounds_of_isUniform_of_isLinear`, `uniformThreeCounterexample`, `forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one`, `inner_adjEndo_self_eq_zero_of_isUniform_one_of_injOn`, `zero_mem_spectrum_adjEndo_of_isolated_loop`, `twoLoopsWithEdgeHypergraph` |
| Section 4.2, Applications 1–2, Lemma 4.6 (lines 666–690), Prop. 4.7 (lines 692–715) | Principal-submatrix Cauchy interlacing, exact spectrum of $M_r$, rank interlacing, tournament matrix $N_n$ spectrum/determinant/inertia, $\sqrt{\Delta(H) - 1}$ and $\sqrt{\Delta(H)}$ lower bounds, non-strict and loopless strict inertia bounds | [`Interlacing.lean`](Papers/arxiv_2608_18747/Interlacing.lean) | `eigenvalues₀_submatrix_adjMatrix_le`, `charEigenvalues₀_le_eigenvalues₀_submatrix_adjMatrix`, `onesBlockEigenvalues₀_zero`, `onesBlockEigenvalues₀_of_pos`, `charEigenvalues₀_rank_zero_interlacing`, `tournamentEigenvalues₀_rev`, `det_tournamentHermitian_two_mul`, `sqrt_le_tournamentEigenvalues₀_zero_of_odd`, `sqrt_maxDegree_sub_one_le_lambdaMax`, `sqrt_maxDegree_le_lambdaMax_of_odd_of_isLoopless`, `inertia_bounds_charEigenvalues₀_of_isLoopless` |
| Section 5, Thm. 5.1 (lines 722–864) & Section 6, Cor. 6.2 (lines 1089–1100) | Hypergraph isomorphisms, basis-bijective endomorphism intertwiners, associated mixed-graph isomorphisms, unconditional reconstruction, star-order-preserving fixed-order equivalence, existential-order equivalence, and $C_4$ counterexample | [`Isomorphism.lean`](Papers/arxiv_2608_18747/Isomorphism.lean) | `HypergraphIso`, `IsBasisIntertwiner`, `exists_isBasisIntertwiner_iff_nonempty_mixedGraphIso`, `nonempty_hypergraphIso_of_isBasisIntertwiner`, `exists_isBasisIntertwiner_iff_exists_starOrderPreserving_iso`, `nonempty_hypergraphIso_iff_exists_linearOrder_isBasisIntertwiner`, `nonempty_hypergraphIso_iff_exists_linearOrder_mixedGraphIso`, `cycleFour_fixed_order_counterexample` |
| Section 6, Props. 6.1, 6.3, 6.4, 6.5, 6.6 & Rems. 7–9 (lines 994–1289) | Associated simple graph $\Gamma_H$, dual isomorphism $\Gamma_H \simeq \Gamma_{H^*}$, quotients $\Gamma_H / \mathcal{R} \simeq L(H)$ and $\Gamma_H / \mathcal{R}' \simeq [H]_2$, decomposition $B_H = B'_H + B''_H$, positive-semidefinite Laplacian $\mathcal{L}_H = \mathcal{D} - \mathfrak{A}_H$, and Fano-plane joint benchmark | [`AssociatedGraphs.lean`](Papers/arxiv_2608_18747/AssociatedGraphs.lean) | `associatedGraph`, `associatedGraphDualIso`, `isSimple_and_isLinear_and_two_le_minDegree_dual`, `quotientGraphEdgeRelIsoLineGraph`, `quotientGraphVertRelIsoTwoSection`, `associatedGraphAdjMatrix_eq_add`, `mulVec_one_absImagPartAdjMatrix_of_isRegular`, `mulVec_one_realPartAdjMatrix_of_isUniform`, `posSemidef_laplacianMatrix`, `sum_laplacianEigenvalues₀`, `associatedGraphLaplacian`, `fanoHypergraph_joint_benchmark` |

## Formalization Notes & Statement Clarifications

Detailed notes on edge-order dependence, linearity in $2$-section degree bounds, loop boundary cases in odd-degree spectral and inertia bounds, and off-diagonal modulus dominance for Hermitian matrices — together with references to their formalized counterexamples and sharpened statements — are recorded in `## Formalization Notes`.
