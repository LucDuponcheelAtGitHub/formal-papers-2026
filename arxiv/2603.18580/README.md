# Furtherness in Finite Topological Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six minor statement discrepancies and boundary guards observed in the
compiled LaTeX source (`Paper_2.2.tex`, `arXiv:2603.18580v1`), together with compiling
Lean 4 counterexamples, inconsistency proofs, and amended statements in
[`Papers.arxiv_2603_18580.Errata`](Papers/arxiv_2603_18580/Errata.lean).

### 1. Distinctness constraints in the beat-point characterization (Section 2.1, Remark 2.24, lines 484–489)

- **Source statement**: Remark 2.24 states that $x \in X$ is a down beat point if there exists
  exactly one $y \in X$ such that $\Psi(x, y) = 0$ and there does not exist any $z \in X$ such
  that $\Psi(x, z) = 0$ and $\Psi(z, y) = 0$ (and dually for up beat points).
- **Note**: The distinctness conditions $y \ne x$ and $z \notin \{x, y\}$ are omitted.
  Without $z \notin \{x, y\}$, taking $z = x$ yields $\Psi(x, x) = 0$ and $\Psi(x, y) = 0$
  whenever $\Psi(x, y) = 0$, so the literal condition holds for no point of any finite space
  (including the down beat point $1$ in the two-point Sierpiński space). Even if
  $z \notin \{x, y\}$ is supplied, omitting $y \ne x$ allows $y = x$ as a unique witness in any
  discrete space of size at least $2$, where no point is a beat point.
- **Counterexamples**: [`remark39_sierpinski_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L136-L143) on
  `Sierpinski`, [`remark39_bool_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L149-L154) on discrete `Bool`,
  and [`remark224_nonT0_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L175-L274) on `example1Topology` and a
  four-point non-$T_0$ space (showing both directions fail without `[T0Space X]`, even with
  $y \ne x$ and $z \notin \{x, y\}$ restored).
- **Amended formalization**: [`isDownBeatPoint_iff_furtherness`](Papers/arxiv_2603_18580/PreorderAndProduct.lean) and
  [`isUpBeatPoint_iff_furtherness`](Papers/arxiv_2603_18580/PreorderAndProduct.lean) restore the missing constraints
  $y \ne x$ and $z \ne x \land z \ne y$, under the standard finite $T_0$ hypothesis (`[T0Space X]`)
  required for beat points in Barmak's framework.

### 2. Connectedness of the symmetrized topology for nontrivial indiscrete spaces (Section 3.1, lines 623–624)

- **Source statement**: Following Remark 3.3, the text remarks that $(X, \overline{\mathcal{T}})$
  is always disconnected when $|X| > 1$, where $\overline{\mathcal{T}}$ is the smallest topology
  containing $\mathcal{T}$ and $\mathcal{T}^{\mathrm{op}}$.
- **Note**: When $X$ carries the indiscrete topology with $|X| > 1$,
  $\mathcal{T} = \mathcal{T}^{\mathrm{op}} = \overline{\mathcal{T}}$ is indiscrete and therefore
  connected.
- **Counterexample**: [`symmTopology_indiscrete_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L286-L293) on `Fin 2`
  with the indiscrete topology `⊤`.
- **Amended formalization**: [`not_connectedSpace_symm_of_not_indiscrete`](Papers/arxiv_2603_18580/InducedTopologyAndMatrix.lean)
  (and [`connectedSpace_symm_iff_indiscrete`](Papers/arxiv_2603_18580/InducedTopologyAndMatrix.lean)) require that $X$ not
  carry the indiscrete topology (which holds in particular whenever $X$ is $T_0$ and $|X| > 1$).

### 3. Subspace monotonicity of the radius without openness of $Y$ (Section 4.1, line 917)

- **Source statement**: The text states that if $X$ is a finite space and $A \subseteq Y \subseteq X$,
  then $\mathrm{rad}_X(A) \le \mathrm{rad}_Y(A)$.
- **Note**: Although $\partial_Y(A) \subseteq \partial_X(A)$ holds for every subspace $Y$,
  furtherness measured in the subspace topology of $Y$ can be strictly smaller than furtherness in
  $X$ because intermediate open sets in $X$ can collapse upon intersection with $Y$.
- **Counterexample**: On `subspaceCounterexampleTopology` on `Fin 3` (a finite $T_0$ space with
  open sets $\emptyset, \{0\}, \{2\}, \{0, 2\}, \{0, 1, 2\}$), taking $A = \{0\}$ and
  $Y = \{0, 1\}$ gives $\mathrm{rad}_X(\{0\}) = 2$ and $\mathrm{rad}_Y(\{0\}) = 1$:
  [`t0Space_subspaceCounterexample`](Papers/arxiv_2603_18580/Errata.lean#L358-L375),
  [`radius_subspaceCounterexample_singleton`](Papers/arxiv_2603_18580/Errata.lean#L435-L450),
  [`radius_subtype_subspaceCounterexample_singleton`](Papers/arxiv_2603_18580/Errata.lean#L454-L512), and
  [`not_radius_le_radius_subtype_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L518-L524).
- **Amended formalization**: [`radius_le_radius_subtype_of_isOpen`](Papers/arxiv_2603_18580/CenterAndRadius.lean) proves
  $\mathrm{rad}_X(A) \le \mathrm{rad}_Y(A)$ under the additional hypothesis `IsOpen Y`.

### 4. Quasi-center and quasi-radius example (Section 4.3, Example 4.17, lines 1060–1063)

- **Source statement**: On $X = \{a, b, c, d\}$, Example 4.17 lists
  $\mathcal{T} = \{\emptyset, X, \{a\}, \{c\}, \{a, b\}, \{c, d\}, \{a, b, c\}, \{a, c, d\}\}$ and
  claims that for $A = \{a, b\}$, $\mathrm{QCent}_X(A) = \{a\}$ and $\mathrm{Qrad}_X(A) = 2$.
- **Note**: First, the listed collection $\mathcal{T}$ omits $\{a, c\} = \{a\} \cup \{c\}$
  and therefore is not closed under binary unions. Second, in the topology generated by
  $\mathcal{T}$ (which includes $\{a, c\}$), $\Psi(a, \{c, d\}) = \min(1, 2) = 1$ and
  $\Psi(b, \{c, d\}) = \min(1, 2) = 1$, so $\mathrm{QCent}_X(\{a, b\}) = \{a, b\}$ and
  $\mathrm{Qrad}_X(\{a, b\}) = 1$.
- **Verification**: [`not_closed_union_quasiExampleListedFamily`](Papers/arxiv_2603_18580/Errata.lean#L552-L572),
  [`not_isTopology_quasiExampleListedFamily`](Papers/arxiv_2603_18580/Errata.lean#L575-L593),
  [`quasiExampleTopology_eq_generateFrom`](Papers/arxiv_2603_18580/Errata.lean#L628-L658),
  [`quasiExample_quasiCenter_eq`](Papers/arxiv_2603_18580/Errata.lean#L777-L792), and
  [`quasiExample_quasiRadius_eq`](Papers/arxiv_2603_18580/Errata.lean#L795-L800).

### 5. Equal-radius shadow vanishing in unions of separated subsets (Section 4.2, Theorems 4.12(ii) and 4.13(ii), lines 974 and 1000)

- **Source statement**: For nonclopen separated subsets $A$ and $B$ of a finite space $X$ with
  $\mathrm{rad}_X(A) = \mathrm{rad}_X(B)$, Theorem 4.12(ii) (line 974) assumes
  $(\mathrm{Cent}_X(A) \setminus \tilde{A}) \cup (\mathrm{Cent}_X(B) \setminus \tilde{B}) \neq \emptyset$
  to conclude $\mathrm{Cent}_X(A \cup B) = (\mathrm{Cent}_X(A) \setminus \tilde{A}) \cup (\mathrm{Cent}_X(B) \setminus \tilde{B})$
  and $\mathrm{rad}_X(A \cup B) = \mathrm{rad}_X(A) = \mathrm{rad}_X(B)$, whereas Theorem 4.13(ii)
  (line 1000), phrased in analogy with the metric-space case, assumes
  $(\mathrm{Cent}_X(A) \setminus \tilde{A}) \cup (\mathrm{Cent}_X(B) \setminus \tilde{B}) = \emptyset$
  and concludes $\mathrm{rad}_X(A \cup B) < \mathrm{rad}_X(A) = \mathrm{rad}_X(B)$.
- **Note**: Unlike in general metric spaces, in every finite topological space $X$ the
  inequality $\mathrm{rad}_X(A) \le \mathrm{rad}_X(B)$ for separated subsets $A, B \subseteq X$
  forces $\tilde{A} = \emptyset$. When $\mathrm{rad}_X(A) > 0$, every
  $a \in \mathrm{Cent}_X(A)$ lies in $\mathrm{int}(A)$, and for each $y \in \partial_X(B)$
  either $U_y \cap U_a \neq \emptyset$ (forcing $y \in \partial_X(A)$ and
  $\Psi(a, y) \ge \mathrm{rad}_X(A)$) or $U_y \cap U_a = \emptyset$ (giving
  $\Psi(a, y) = |U_{[y]}| \ge |U_{[y]} \setminus U_{[b]}| = \Psi(b, y) \ge \mathrm{rad}_X(B)$
  for any $b \in \mathrm{Cent}_X(B)$ in the $T_0$ quotient). Consequently, when
  $\mathrm{rad}_X(A) = \mathrm{rad}_X(B)$, both $\tilde{A} = \emptyset$ and
  $\tilde{B} = \emptyset$, so
  $(\mathrm{Cent}_X(A) \setminus \tilde{A}) \cup (\mathrm{Cent}_X(B) \setminus \tilde{B}) = \mathrm{Cent}_X(A) \cup \mathrm{Cent}_X(B)$
  is always nonempty. The hypotheses of Theorem 4.13(ii) are therefore mutually inconsistent on
  every finite topological space, making Theorem 4.13(ii) vacuously true.
- **Verification**: [`centerShadow_eq_empty_of_radius_le`](Papers/arxiv_2603_18580/CenterAndRadius.lean) proves
  $\tilde{A} = \emptyset$ whenever $A, B$ are separated with $\mathrm{rad}_X(A) \le \mathrm{rad}_X(B)$,
  and [`not_exists_thm226_ii_witness`](Papers/arxiv_2603_18580/Errata.lean#L830-L840) proves that no finite topological space admits
  a witness to the hypotheses of Theorem 4.13(ii).
- **Strengthened formalization**: [`radius_union_eq_of_radius_eq'`](Papers/arxiv_2603_18580/CenterAndRadius.lean) and
  [`center_union_eq_union_of_radius_eq`](Papers/arxiv_2603_18580/CenterAndRadius.lean) prove the equal-radius conclusions
  $\mathrm{rad}_X(A \cup B) = \mathrm{rad}_X(A)$ and
  $\mathrm{Cent}_X(A \cup B) = \mathrm{Cent}_X(A) \cup \mathrm{Cent}_X(B)$ unconditionally without
  the redundant nonemptiness assumption, alongside the literal statements
  [`radius_union_eq_of_radius_eq`](Papers/arxiv_2603_18580/CenterAndRadius.lean),
  [`center_union_eq_of_radius_eq`](Papers/arxiv_2603_18580/CenterAndRadius.lean), and
  [`radius_union_lt_of_radius_eq`](Papers/arxiv_2603_18580/CenterAndRadius.lean).

### 6. Positivity guard in the largest-ball characterization (Section 4.3, Theorem 4.18, lines 1084–1086)

- **Source statement**: For a nonempty proper subset $A$ of a finite space $X$, Theorem 4.18 states
  that the largest forward open balls of $X$ entirely contained in $A$ are those whose centers
  belong to $\mathrm{QCent}_X(A)$ and whose radius equals $\mathrm{Qrad}_X(A)$.
- **Note**: In the paper (Section 3, line 563), forward open balls $B^+(x, n)$ are indexed by
  positive integers ($n \in \mathbb{N} = \mathbb{Z}_{\ge 1}$, i.e. $0 < n$). In the formalization,
  when $\mathrm{Qrad}_X(A) = 0$ (which happens whenever $A^\circ = \emptyset$), the degenerate
  radius-$0$ ball $\{y \in X \mid \Psi(x, y) < 0\} = \emptyset$ is vacuously contained in $A$
  for every $x \in X$, including $x \notin A$.
- **Witness**: [`largest_forwardBall_zero_counterexample`](Papers/arxiv_2603_18580/Errata.lean#L852-L876) on
  `Sierpinski` with $A = \{1\}$ shows $\mathrm{Qrad}_X(A) = 0$ and $0 \notin \mathrm{QCent}_X(A)$
  while $\{y \mid \Psi(0, y) < \mathrm{Qrad}_X(A)\} \subseteq A$.
- **Amended formalization**: [`largest_forwardBall_subset_iff`](Papers/arxiv_2603_18580/CenterAndRadius.lean#L1417-L1447)
  includes the positive-radius guard `0 < n` on ball containment and `0 < quasiRadius A` on the
  converse characterization `... ↔ x ∈ quasiCenter A`.

## Source & Attribution

- **Title**: *Furtherness in finite topological spaces*
- **Author(s)**: Akhilesh Badra, Hemant Kumar Singh (spelled *Hemant kumar Singh* in `\author` and *HEMANT KUMAR SINGH* in `\address` of `Paper_2.2.tex`)
- **Copyright**: Copyright © 2026 Akhilesh Badra, Hemant Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18580 (`arXiv:2603.18580v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and benchmark examples in `Paper_2.2.tex` (`arXiv:2603.18580v1`). All proofs are verified in Lean 4 (`v4.36.0`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no conditional open conjectures, and no external axiomatized pillars.

Minor statement discrepancies and boundary guards present in the compiled source preprint (and their compiling Lean counterexamples and amended statements) are recorded in `## Formalization Notes` and [`Papers.arxiv_2603_18580.Errata`](Papers/arxiv_2603_18580/Errata.lean).

## Module Structure & Source Correspondence

- [`Papers/arxiv_2603_18580/Furtherness.lean`](Papers/arxiv_2603_18580/Furtherness.lean): Section 2 (excluding Subsections 2.1–2.2):
  - Finite maximal nested sequences of open sets around a point (`NestedOpenSeq`), existence and open-superset interpolation (`exists_nestedOpenSeq`, `exists_nestedOpenSeq_eq_of_isOpen`), and step decomposition (`NestedOpenSeq.step_eq_union`, Lemma 2.10).
  - $\mathbb{N}$-valued and $\mathbb{R}$-valued furtherness (`furthernessNat`, `furtherness`), self-vanishing, cardinality upper bounds, $T_0$ separation (`t0Space_iff_furtherness_eq_zero_iff`, Theorem 2.6), minimal open set characterization (`nhdsKer_singleton_eq_setOf_furtherness_eq_zero`, Theorem 2.8), and open singleton criterion.
  - Attainment and uniqueness of $U_k = U_x \cup U_y$ (`exists_nestedOpenSeq_eq_nhdsKer_pair`, Theorem 2.11; `nestedOpenSeq_eq_nhdsKer_pair_of_mem`, Corollary 2.12), directed triangle inequality (`furthernessNat_triangle`, Theorem 2.13), quasi-pseudometric and $T_0$-quasi-metric structures (`isQuasiPseudometric_furtherness`, `isT0QuasiMetric_furtherness`, Remark 2.14).
  - Finite $T_0$ cardinality formula $\Psi(x, y) = |U_y \setminus U_x|$ (`furthernessNat_eq_ncard_sdiff_of_t0`, Corollary 2.17), discrete/indiscrete evaluations (Example 2.7), and explicit three- and four-point spaces (`Example1`, `Example2`).
- [`Papers/arxiv_2603_18580/PreorderAndProduct.lean`](Papers/arxiv_2603_18580/PreorderAndProduct.lean): Subsections 2.1 and 2.2:
  - Specialization preorder characterization (`specializes_iff_furthernessNat_eq_zero`), continuity criterion (`continuous_iff_furtherness_eq_zero`, Proposition 2.18), homotopy and contractibility criteria (`homotopic_of_furtherness_eq_zero`, Proposition 2.19; `contractibleSpace_of_exists_furtherness_eq_zero`, Proposition 2.20).
  - $T_0$ separation quotient $X / {\sim}$, homotopy equivalence (`separationQuotientHomotopyEquiv`, Proposition 2.21), preservation of furtherness (`furthernessNat_separationQuotient`, Theorem 2.22), and quotient minimal-open-set formula (`furthernessNat_eq_ncard_sdiff_separationQuotient`, Corollary 2.23).
  - Down/up beat points and minimal finite spaces (`IsDownBeatPoint`, `IsUpBeatPoint`, `IsMinimalFiniteSpace`, `exists_nonDiscrete_isMinimalFiniteSpace`), repaired furtherness characterizations (`isDownBeatPoint_iff_furtherness`, `isUpBeatPoint_iff_furtherness`), and the rigidity proposition (`continuousMap_eq_id_of_isMinimalFiniteSpace`, Proposition 2.25).
  - Furtherness-preserving maps (`IsFurthernessPreserving`), binary product formulas (`furthernessNat_prod_of_t0`, Theorem 2.27; `furthernessNat_prod`, Theorem 2.29), quotient product homeomorphisms (`separationQuotientProdHomeomorph`, `separationQuotientPiHomeomorph`), finite indexed product formula (`furthernessNat_pi`, Corollary 2.30), and the Sierpiński product benchmark (Example 2.28).
- [`Papers/arxiv_2603_18580/InducedTopologyAndMatrix.lean`](Papers/arxiv_2603_18580/InducedTopologyAndMatrix.lean): Section 3:
  - Forward and backward open balls (`forwardBall`, `backwardBall`), basis and topology generation theorems (`generateFrom_forwardBalls_eq`, Theorem 3.1; `generateFrom_backwardBalls_eq_opposite`, Theorem 3.2) for the underlying and opposite topologies (`oppositeTopology`).
  - Symmetrized furtherness (`symmFurtherness`), pseudometric and join-topology generation (`isPseudometric_symmFurtherness`, `generateFrom_symmBalls_eq_inf`), repaired disconnectedness theorem (`not_connectedSpace_symm_of_not_indiscrete`), and $T_0$ metric / discreteness results (`isMetricDist_symmFurtherness`, `symmTopology_eq_bot_of_t0`).
  - Furtherness matrix (`furthernessMatrix`, `furthernessRealMatrix`, `furthernessMatrixOfEquiv`), indiscrete/discrete/open-singleton/kernel/closure characterizations, row-order monotonicity (`furthernessNat_eq_zero_iff_row_le`, Theorem 3.6), $T_0$ row/column injectivity criteria (`t0Space_iff_rows_injective`, Theorem 3.7; `t0Space_iff_cols_injective`, Theorem 3.8), extremal elements (`isGreatest_iff_row_eq_zero`, `isLeast_iff_col_eq_zero`, Theorem 3.9), contractibility from a zero row or column (`contractibleSpace_of_zero_row_or_col`, Theorem 3.10), row-zero upper bounds (`furthernessNat_le_ncard_row_zeros`, Theorem 3.11; `furthernessNat_le_sup_row_zeros`, Corollary 3.12), and explicit matrices for `Example1` and `Example2`.
- [`Papers/arxiv_2603_18580/CenterAndRadius.lean`](Papers/arxiv_2603_18580/CenterAndRadius.lean): Section 4:
  - $\mathbb{N}_\infty$-valued set furtherness (`furthernessPointSet`, `furthernessSetSet`), closure invariance (`furthernessPointSet_closure`, Theorem 4.2), invariance under equal minimal open sets (Remark 4.3), and non-separability at zero furtherness (`not_exists_disjoint_isOpen_of_furthernessSetSet_eq_zero`, Theorem 4.4).
  - Center and radius of subsets (`center`, `radius`), nonemptiness, clopen characterization (`radius_eq_top_iff_isClopen`), interior/boundary criteria (`center_eq_self_and_radius_eq_zero_of_interior_eq_empty`, Theorem 4.7; `center_subset_interior_and_radius_pos`, Theorem 4.8; `interior_eq_empty_iff_radius_eq_zero`; `radius_pos_of_isOpen`, Corollary 4.9), monotonicity under `interior`, `closure`, and open subspaces (`radius_le_radius_interior`, `radius_le_radius_closure`, Theorem 4.11; `radius_le_radius_subtype_of_isOpen`), and concrete examples (`Example1.center_pair`, `Example2.center_pair`, `Example2.not_isClosed_center_pair`).
  - Center and radius of binary and finite unions of separated nonclopen subsets (`IsSeparatedSets`, `centerShadow`, `shadowFin`, `maxIndex`; Theorems 4.12, 4.13, and 4.14, plus `centerShadow_eq_empty_of_radius_le`, `radius_union_eq_of_radius_eq'`, and `center_union_eq_union_of_radius_eq` showing that the equal-radius shadow vanishes and Theorem 4.13(ii) is vacuously satisfied).
  - Quasi-center and quasi-radius (`quasiCenter`, `quasiRadius`) and characterization of largest forward open balls contained in a nonempty proper subset (`largest_forwardBall_subset_iff`, Theorem 4.18).
- [`Papers/arxiv_2603_18580/Errata.lean`](Papers/arxiv_2603_18580/Errata.lean): Compiling Lean counterexamples, inconsistency proofs, and links to amended statements for the six compiled-source discrepancies and boundary guards listed in `## Formalization Notes`.
