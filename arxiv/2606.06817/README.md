# $C_4$-Face-Magic Labeling on a $4 \times 4$ Klein Bottle Grid Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.06817v1` (`arXiv:2606.06817`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor typographical or statement discrepancies in the compiled LaTeX
source `C_4_face_magic_labelings_on_a_4x4_Klein_bottle_grid_graph.TEX` of Timothy Myers and
Stephen J. Curran, *"$C_4$-face-magic labeling on a $4 \times 4$ Klein bottle grid graph"*,
`arXiv:2606.06817v1` (`arXiv:2606.06817`), together with the corresponding Lean counterexamples and
amended theorems in `namespace Papers.arxiv_2606_06817`.

---

### 1. Index Variable in Definition 7, Equation (6)

- **Source location**: `arXiv:2606.06817v1`, Section 2, Definition 7, Equation (6).
- **Note**: The second set presentation of $\mathit{KBLS}(4)$ writes
  $$\{ E^i H^j N^k V^\ell : 0 \le i \le 3,\; i, j, \ell \in \{0, 1\} \},$$
  repeating $i$ in place of $k$ in the binary-exponent condition. Under $i \in \{0, 1\}$, every
  element $E^i H^j N^k V^\ell$ maps column $0$ into column $i \in \{0, 1\}$ for every
  $k \in \mathbb{N}$, omitting $E^2 \in \mathit{KBLS}(4)$ (which sends $(0, 0)$ to $(2, 0)$).
- **Lean witness & amended statement** (`Symmetries.lean`):
  - Counterexample to literal index bound: `symE_sq_not_mem_kbls4_literal_rhs`.
  - Repaired presentation ($0 \le i \le 3$ and $j, k, \ell \in \{0, 1\}$): `kbls4_eq_ehnv_set`
    (alongside the first presentation `kbls4_eq_env_set`).

---

### 2. Trivial-Composition Case in Lemma 15

- **Source location**: `arXiv:2606.06817v1`, Section 2, Lemma 15 (compare its proof in Section 2).
- **Note**: The prose statement asserts that no sequence of elementary vertical cycle
  operations $\widehat{V}_k$ ($k \in \{2, 3, 4\}$) is induced by any symmetry in
  $\mathit{KBLS}(4)$, without excluding sequences whose composite action is the identity. Because
  each $\widehat{V}_k$ is an involution, the non-empty sequence $(\widehat{V}_2, \widehat{V}_2)$
  acts as the identity on any properly symmetrized $C_4$-face-magic labeling and coincides with the
  identity symmetry $I \in \mathit{KBLS}(4)$. As proved in the source proof of Lemma 15, any
  agreement $\varphi(X) = \psi(X)$ between a vertical-cycle sequence $\varphi$ and a symmetry
  $\psi \in \mathit{KBLS}(4)$ on a properly symmetrized $C_4$-face-magic labeling $X$ forces
  $\psi = I$ (and hence $\varphi(X) = X$).
- **Lean witness & amended statement** (`Symmetries.lean`):
  - Non-empty identity-sequence witness on `exampleHorizontallyBalanced`:
    `exists_nonempty_vertCycleSeq_eq_kbls4_id`.
  - Sharp intersection theorems: `vertCycleSeq_eq_labelAct_imp_eq_one` and
    `vertCycleCombo_eq_labelAct_iff`.

---

### 3. Cell Entry in Proposition 20 / Figure 20

- **Source location**: `arXiv:2606.06817v1`, Section 3, Proposition 20 and Figure 20 (first grid).
- **Note**: In the first displayed $4 \times 4$ grid for $a_1 = 13$ ($a_2 = 14$), the entry
  in the second row from the top and fourth column (1-based vertex $(4, 3)$, 0-based `(3, 2)`) is
  printed as `11` rather than `13`. Since `11` already appears at 1-based $(1, 4)$ (0-based
  `(0, 3)`) and $4 + 11 = 15 \ne 17$, the literally printed array is neither a bijection onto
  $\{1, \dots, 16\}$ (hence not $C_4$-face-magic) nor horizontally pairwise balanced. Replacing
  that entry by `13` matches Theorem 24 / Figure 27 for $(d_1, d_2) = (4, 1)$.
- **Lean witness & amended statement** (`HorizontalStandard.lean`):
  - Literal array disproof: `fig20LiteralGrid1` and `not_isC4FaceMagicK44_fig20LiteralGrid1`.
  - Repaired grid and classification: `stdHorizA1Eq13_1` and `isStandard_edgeSumA1_eq_thirteen_iff`.

---

### 4. Cell Entries in Proposition 22 / Figure 22

- **Source location**: `arXiv:2606.06817v1`, Section 3, Proposition 22 and Figure 22 (second and
  third grids).
- **Note**: In both the second ($a_2 = 20$) and third ($a_2 = 24$) displayed grids for
  $a_1 = 16$, the bottom-right entry (1-based vertex $(4, 1)$, 0-based `(3, 0)`) is printed as `15`
  rather than `14`. Since `15` already appears at 1-based $(1, 2)$ (0-based `(0, 1)`) and
  $3 + 15 = 18 \ne 17$, neither literally printed array is injective (hence neither is
  $C_4$-face-magic) or horizontally pairwise balanced. Replacing that bottom-right entry by `14`
  matches Theorem 24 / Figure 27 for $(d_1, d_2) = (1, 4)$ and $(d_1, d_2) = (1, 8)$.
- **Lean witness & amended statement** (`HorizontalStandard.lean`):
  - Literal array disproofs: `fig22LiteralGrid2`, `fig22LiteralGrid3`,
    `not_isC4FaceMagicK44_fig22LiteralGrid2`, and `not_isC4FaceMagicK44_fig22LiteralGrid3`.
  - Repaired grids and classification: `stdHorizA1Eq16_2`, `stdHorizA1Eq16_3`, and
    `isStandard_edgeSumA1_eq_sixteen_iff`.

---

### 5. Cell Entry in Definition 25 / Figure 31

- **Source location**: `arXiv:2606.06817v1`, Section 3, Definition 25 and Figure 31 (first grid).
- **Note**: Definition 25 defines the four pseudo-standard labelings by applying
  $\widehat{V}_3$ and $\widehat{V}_4$ to the third labeling in each of Figures 23–26. In Figure 31's
  first displayed grid ($a_2 = 18$), the entry in the second row from the top and third column
  (1-based vertex $(3, 3)$, 0-based `(2, 2)`) is printed as `1` rather than `10` (dropping the
  trailing zero when reversing column 3 `[9, 8, 10, 7]` of Figure 23's third grid). Because `1`
  already appears at 1-based $(1, 1)$ (0-based `(0, 0)`) and $1 + 7 = 8 \ne 17$, the literally
  printed array is neither $C_4$-face-magic nor vertically pairwise balanced, whereas
  $(\widehat{V}_3 \circ \widehat{V}_4)(\text{Fig.\ 23, grid 3})$ has `10` at `(2, 2)` and matches
  Theorem 26 / Figure 32 for $(d_1, d_2) = (1, 8)$.
- **Lean witness & amended statement** (`VerticalStandard.lean`):
  - Literal array disproof: `fig31LiteralGrid1`, `fig31LiteralGrid1_apply_two_two`, and
    `not_isC4FaceMagicK44_fig31LiteralGrid1`.
  - Amended Definition 25 construction and Theorem 26 equivalence: `pseudoStdA2Eq18`,
    `pseudoStdA2Eq18_apply_two_two`, and `isFundamentallyOrPseudoStandard_iff_schemeTwo`.

## Source & Attribution

- **Title**: *C4-face-magic labeling on a 4x4 Klein bottle grid graph*
- **Author(s)**: Timothy Myers, Stephen J. Curran
- **Copyright**: Copyright © 2026 Timothy Myers, Stephen J. Curran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06817 (`arXiv:2606.06817v1` / `arXiv:2606.06817`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, lemmas, propositions, and theorems in the
Abstract and Sections 1–3 of `arXiv:2606.06817v1` under standard Lean axioms, using no external
megatheorem axioms and no conditional hypotheses. Section 4 consists solely of concluding remarks
and two open problems (`Problem 1` and `Problem 2`) for general even $n \times n$ and $m \times n$
Klein bottle grid graphs, and Section 5 contains acknowledgements. All declarations live in
`namespace Papers.arxiv_2606_06817`.

### Indexing Conventions

- **Grid coordinates (`Fin m × Fin n`)**: 0-indexed `(i, j)` corresponds to the paper's 1-indexed
  vertex `(i + 1, j + 1)`, with `i` indexing columns left-to-right and `j` indexing rows
  bottom-to-top (`j.rev` corresponds to $n + 1 - j$; in checkerboard figures, rows from top to
  bottom correspond to `j = 3, 2, 1, 0`).
- **Vertex labels (`ℕ`)**: 1-indexed integers in `Set.Icc 1 (m * n)` (`1` through `16` on
  $\mathcal{K}_{4,4}$, with $C_4$-face-magic constant `34` and pairwise balance sum `17`).

## Module Overview & Source Mapping

| Module | Source Coverage (`arXiv:2606.06817v1`) | Principal Declarations |
|:--- |:--- |:--- |
| `GridSurface.lean` | Section 1; Section 2, Def. 1, Lemma 2, Def. 3, Examples 4–5 | `kleinGridSimpleGraph`, `kleinGridGraph44`, `kleinGridSurfaceModel` (closed, $\chi = 0$, nonorientable, genus $2$ for all $m, n \ge 2$), `kleinGridEmbedding44`, `IsCnFaceMagicLabeling`, `IsC4FaceMagicK44`, `c4FaceMagic_value_eq_two_mul_add_two` ($S = 2mn + 2$), `IsC4FaceMagicK44.eq_thirtyFour`, `IsVerticallyPairwiseBalanced`, `IsHorizontallyPairwiseBalanced`, `exampleVerticallyBalanced`, `exampleHorizontallyBalanced` |
| `KleinBottleTopology.lean` | Section 2, topological Klein bottle & surface homeomorphisms (Defs. 6–7, Ex. 8) | `KleinBottleTop`, `kleinBottleTopHomeomorph` (`KleinBottleTop ≃ₜ TauCeti.KleinBottle`), `kleinGridLocus`, `tauCetiKleinGridLocus`, `kleinGridVertexEmbed`, `tauCetiKleinGridVertexEmbed`, `permE`, `permH`, `permN`, `permV`, `homeoE`, `homeoH`, `homeoN`, `homeoV`, `tauCetiHomeoE`, `tauCetiHomeoH`, `tauCetiHomeoN`, `tauCetiHomeoV` |
| `Symmetries.lean` | Section 2, Defs. 6, 7, 10, 12, 13; Exs. 8, 11, 17; Props. 9, 14, 16; Lemma 15 | `symE`, `symH`, `symN`, `symV`, `kbls4`, `forall_mem_kbls4`, `natCard_kbls4` ($32$), `kbls4_eq_env_set`, `kbls4_eq_ehnv_set`, `IsKleinBottleHomeoIso` (on `TauCeti.KleinBottle`), `isKleinBottleHomeoIso_iff_kleinBottleTop`, `isKleinBottleHomeoIso_iff_mem_kbls4`, `IsKleinBottleLabelingEquiv`, `IsProperlySymmetrized`, `existsUnique_properlySymmetrized_equiv`, `IsStandardLabeling`, `elemVertCycle`, `vertCycleCombo`, `IsVerticalCycleEquiv`, `edgeSumA1`, `edgeSumA2`, `edgeSumA3`, `same_col_edge_sum`, `vertCycleSeq_eq_labelAct_imp_eq_one`, `existsUnique_standardLabeling_vertCycleEquiv` |
| `HorizontalStandard.lean` | Section 3, Props. 18–22 (Figs. 16, 20–22), Theorem 24 (Fig. 27) | `edgeSumA1_mem_permissible`, `permissible_edgeSumA1_and_edgeSumA2`, `stdHorizA1Eq9_1`..`stdHorizA1Eq16_3`, `isStandard_edgeSumA1_eq_nine_iff`, `isStandard_edgeSumA1_eq_thirteen_iff`, `isStandard_edgeSumA1_eq_fifteen_iff`, `isStandard_edgeSumA1_eq_sixteen_iff`, `schemeOneLabeling`, `isStandard_horizontallyBalanced_iff_schemeOne`, `isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced`, `natCard_standard_horizontallyBalanced` ($12$) |
| `VerticalStandard.lean` | Section 3, Prop. 23 (Figs. 23–26), Def. 25 (Fig. 31), Theorem 26 (Fig. 32) | `isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen`, `stdVertA2Eq18_1`..`stdVertA2Eq25_3`, `stdVertList`, `isStandard_edgeSumA1_eq_seventeen_iff`, `natCard_standard_verticallyBalanced` ($12$), `IsFundamentallyStandard`, `IsPseudoStandard`, `schemeTwoLabeling`, `isFundamentallyOrPseudoStandard_iff_schemeTwo`, `schemeTwoLabeling_vertCycleEquiv_iff` |
| `Classification.lean` | Abstract; Section 3, Theorem 27 | `not_horizontally_and_vertically_pairwiseBalanced`, `isStandard_horizontally_or_vertically_balanced`, `natCard_standard_c4FaceMagicK44` ($24$), `natCard_properlySymmetrized_c4FaceMagicK44` ($192$), `KleinBottleMagicQuotient`, `natCard_kleinBottleMagicQuotient` ($192$), `natCard_c4FaceMagicK44` ($6144$), `c4FaceMagicK44_canonical_classification` |
