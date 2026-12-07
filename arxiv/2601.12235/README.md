# Formalization of "An alternative construction of the $G_2(2)$-graph"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An alternative construction of the $G_2(2)$-graph*
- **Author(s)**: Koichi Inoue
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.12235v1 (`arXiv:2601.12235v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Koichi Inoue's preprint *"An alternative construction of the $G_2(2)$-graph"* (`arXiv:2601.12235v1`, `G2_2_graph_Construction.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external classification or literature axioms.

In particular:
- Every cited strongly regular graph, two-graph, and unitary geometry prerequisite in Sections 2 and 4 is proved directly on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `SimpleGraph.IsSRGWith`, `TauCeti.UniformHypergraph.IsTwoGraph`, `SimpleGraph.seidelSwitch`, `SimpleGraph.seidelMatrix`, `Finset.IsBIBD`, `LinearMap.IsSymm`, and `Projectivization`).
- Lemma 4.4 (`Aut Γ' ≃ G₂(2)`), which the source preprint deduces by appealing to Spence's 1995 classification tables of regular two-graphs on 36 vertices, is proved constructively under standard Lean axioms via an explicit $\mathbb{F}_2$-linear isomorphism between $\mathbb{F}_4 \times \mathbb{F}_4^3$ and the split octonion algebra `TauCeti.Octonion (ZMod 2)`, together with a full computation of the $72$ nontrivial idempotents (`36` complementary pairs), the `12096`-element automorphism group `RingAut (TauCeti.Octonion (ZMod 2))`, its rank-3 action on `g2TwoGraph`, and an explicit graph isomorphism `(switchedGraph h H₀)ᶜ ≃g g2TwoGraph`.
- Four mathematical/typographical discrepancies in compiled lines of `G2_2_graph_Construction.tex` (Lemma 4.2 omitted `x ≠ u`, and Lemma 4.3 Equations `(1)`, `(5)`, `(6)`) are documented with compiling Lean counterexample theorems and repaired proofs in [Formalization Notes](#formalization-notes).

## Module Architecture

Root umbrella module: `Papers/arxiv_2601_12235.lean` (`Papers.arxiv_2601_12235`).

| Module | Mathematical Content |
| :--- | :--- |
| `Preliminaries.lean` | Section 2: `IsProperSRGWith`, Lemma 2.1 (`compl` + `ℤ`-cast guards), matrix equations `(*)`/`(**)` and converse, `switchingDiag` and Seidel switching conjugation (Lemma 2.2), `IsRegularTwoGraph` and Lemma 2.3. |
| `UnitarySpace.lean` | Finite field `F4 := GaloisField 2 2`, Frobenius `σF4`, `(Fin 3 → F4, stdHermForm)`, orthonormal bases for arbitrary 3D nondegenerate Hermitian spaces `(V, h)`, trace alternating binary form `altForm`/`altFormZ2` (dimension `6`, nondegeneracy), and `36`-element `UnitaryVertex h`. |
| `HyperovalPartition.lean` | Non-isotropic (`12`) and isotropic (`9`) projective points in `PG(2, F4)`, self-polar triangles, hyperovals `IsHyperovalInNonIso`, hyperoval partitions `IsNonIsoHyperovalPartition`, `18 + 18` partition `(partW, partWtilde)`, existence, and normal forms. |
| `UnitarySymplecticGraph.lean` | Section 4 Definition: `unitarySymplecticGraph h` (`Γ`) on `UnitaryVertex h` and direct proof that `Γ` is a proper `srg(36, 15, 6, 6)`. |
| `SwitchedGraph.lean` | Section 4 Definition: `switchedGraph h H₀` (`Γ'`), three-type edge characterizations for `Γ'` and `Γ'ᶜ`, isometric transport to `stdSwitchedGraph`, and explicit hyperoval-preserving automorphisms. |
| `SwitchedGraphSRG.lean` | Lemma 4.2 (`9 + 12 = 21` neighbor decomposition, `21`-regularity, L144 counterexample), Lemma 4.3 (`srg(36, 21, 12, 12)`, Eq. `(5)`/`(6)` counterexamples), and Theorem 4.5 (`srg(36, 14, 4, 6)` + three-type edge description). |
| `OctonionIdempotents.lean` | Split octonions `TauCeti.Octonion (ZMod 2)`, `72` nontrivial idempotents, `36` complementary pairs `IdempotentPair`, bijection `equivOrthogonalVecPairs`, and the `G₂(2)`-graph `g2TwoGraph`. |
| `OctonionAutomorphisms.lean` | Action of `RingAut (TauCeti.Octonion (ZMod 2))` on `g2TwoGraph`, faithfulness (`ringAutToGraphAut_injective`), generators (`swapVW`, `upperShear`, `lowerShear`, `gl3ToOctAut`), and vertex transitivity. |
| `G2TwoGraph.lean` | Rank-3 action of `RingAut (TauCeti.Octonion (ZMod 2))` on `g2TwoGraph`, direct proof of `srg(36, 14, 4, 6)`, and lower bound `12096 ≤ Nat.card (RingAut (TauCeti.Octonion (ZMod 2)))`. |
| `OctonionGroupOrder.lean` | Stabilizer classification (`GL(3, 2) ⋊ C₂` of order `336`), exact order `Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) = 12096`, `Nat.card (SimpleGraph.Aut g2TwoGraph) ≤ 12096`, and `ringAutMulEquivGraphAut`. |
| `OctonionUnitaryBridge.lean` | Explicit `ZMod 2`-linear isomorphism `ψEquiv : F4 × (Fin 3 → F4) ≃ₗ[ZMod 2] TauCeti.Octonion (ZMod 2)`, vertex bijection `stdVertexToIdempPairEquiv`, generator lifts, and `switchedGraphComplIsoG2 : (switchedGraph h H₀)ᶜ ≃g g2TwoGraph`. |
| `AutomorphismGroup.lean` | Switching-class and regular two-graph bridge, Lemma 4.4 (`switchedGraph_autMulEquiv` and order `12096`), degree-36 rank-3 permutation action, and joint non-vacuity witness `std_construction_nonvacuity_witness`. |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2601_12235`.

| Source Item (`G2_2_graph_Construction.tex`) | Lean Declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| §2 Strongly regular graph `(n, k, λ, μ)` (L79–81) | `IsProperSRGWith`, `IsProperSRGWith.iso_iff` | Faithful (`G.IsSRGWith n k ℓ μ ∧ G ≠ ⊤ ∧ G ≠ ⊥`); witnessed by `isProperSRGWith_cycleGraph_five`. |
| §2 Lemma 2.1 (`lem:2.1`, L83–85) | `IsProperSRGWith.compl`, `IsProperSRGWith.compl_param_int_eq` | Proves complement parameters `(n, n-k-1, n-(2k-μ)-2, n-(2k-ℓ))` plus exact `ℤ`-cast inequalities guarding `ℕ` subtraction. |
| §2 Eq. `(*)` & `(**)` + converse (L87–91) | `IsProperSRGWith.adjMatrix_sq_eq`, `adjMatrix_mul_allOnes`, `allOnes_mul_adjMatrix`, `isProperSRGWith_iff_adjMatrix_eq` | Proved over any characteristic-zero ring `R`. |
| §2 Seidel matrix & Lemma 2.2 (`lem:2.2`, L93–107) | `switchingDiag`, `seidelMatrix_seidelSwitch_paper`, `two_smul_adjMatrix_eq` | Conjugation `D * S * D` with `-1` on `Y` and `+1` outside `Y`. |
| §2 Two-graphs & Lemma 2.3 (`lem:2.3`, L109–113) | `IsRegularTwoGraph`, `toTwoGraph_eq_iff_isSeidelSwitchingEquiv_paper`, `isRegularTwoGraph_of_isProperSRGWith` | Reuses `TauCeti.UniformHypergraph.IsTwoGraph`, `Finset.IsBIBD`, and `SimpleGraph.toTwoGraph_eq_iff_isSeidelSwitchingEquiv`. |
| §3 $G_2(2)$-graph & $S_6(2)$-space (L115–119) | `g2TwoGraph`, `isProperSRGWith_g2TwoGraph`, `ringAut_rank_three`, `ringAutMulEquivGraphAut`, `natCard_ringAut_octonion`, `switchedGraph_compl_aut_rank_three` | Constructed on `TauCeti.Octonion (ZMod 2)` with order `12096` and rank-3 action on `36` vertices. |
| §4 `(V, h)`, `s(x, y) := h(x, y) + h(y, x)`, `V₁`, `(W, W̃)` (L123–133) | `altForm`, `altFormZ2`, `altFormZ2_isAlt`, `altFormZ2_nondegenerate`, `finrank_ZMod2_restrictScalars`, `UnitaryVertex`, `card_unitaryVertex`, `IsNonIsoHyperovalPartition`, `exists_isNonIsoHyperovalPartition`, `partW`, `partWtilde` | Holds for arbitrary 3D nondegenerate `σF4`-Hermitian spaces `(V, h)` and hyperoval partitions `(H₀, H₁)`, with canonical model `(Fin 3 → F4, stdHermForm)`. |
| §4 Definition: `Γ` is `srg(36, 15, 6, 6)` and `Γ'` (L135–137) | `unitarySymplecticGraph`, `isProperSRGWith_unitarySymplecticGraph`, `switchedGraph`, `unitarySymplecticGraph_isSeidelSwitchingEquiv_switchedGraph` | Direct proof of `srg(36, 15, 6, 6)` and switching equivalence. |
| §4 Lemma 4.2 (`lem:4.2`, L139–146) | `switchedGraph_neighborSet_partW_decomp`, `switchedGraph_neighborSet_partWtilde_decomp`, `isRegularOfDegree_switchedGraph`, `erratum_lem42_omit_ne_counterexample` | Exact `9 + 12 = 21` regularity with `x ≠ u` repair; see [Formalization Notes](#formalization-notes) §1. |
| §4 Lemma 4.3 (`lem:4.3`, L148–181) | `unitarySymplecticGraph_seidelMatrix_sq`, `switchedGraph_seidelMatrix_sq`, `isProperSRGWith_switchedGraph`, `erratum_eq5_seidel_sq_counterexample`, `erratum_eq6_seidelSwitch_sq_counterexample` | Proves `srg(36, 21, 12, 12)` via repaired Seidel identities over `ℤ`; see [Formalization Notes](#formalization-notes) §§2–4. |
| §4 Lemma 4.4 (`lem:4.4`, L183–188) | `switchedGraph_autMulEquiv`, `natCard_switchedGraph_aut`, `unitarySymplecticGraph_toTwoGraph_eq_switchedGraph`, `isRegularTwoGraph_switchedGraph` | Proved constructively without external classification tables: `Aut Γ' ≃* RingAut (TauCeti.Octonion (ZMod 2))` of order `12096`. |
| §4 Theorem 4.5 (`thm:4.5`, L190–197) | `isProperSRGWith_switchedGraph_compl`, `switchedGraph_compl_thm45`, `switchedGraphComplIsoG2`, `std_construction_nonvacuity_witness` | Proves `Γ'ᶜ` is `srg(36, 14, 4, 6)`, characterizes all three edge types, and proves `Γ'ᶜ ≃g g2TwoGraph`. |

## Formalization Notes

Source evaluated: Koichi Inoue, *"An alternative construction of the $G_2(2)$-graph"* (`arXiv:2601.12235v1`, `G2_2_graph_Construction.tex`, `Last modified: 2026/01/04`, `arXiv` submission `2026-01-18`).

Each item below records a discrepancy found in the compiled LaTeX source, together with a Lean 4 counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) where applicable, and the repaired result proved in `Papers/arxiv_2601_12235/`.

---

### 1. Lemma 4.2 (`lem:4.2`, `G2_2_graph_Construction.tex:144`): Omitted `x ≠ u` Condition in Neighbor Set

- **Compiled source statement (`G2_2_graph_Construction.tex:143-146`)**:
  For $u \in W$, the proof states that $\Gamma'(u)$ is the disjoint union of $\{x \in W \mid h(x, u) = 0, 1\}$ and $\{x \in \tilde{W} \mid h(x, u) = \omega, \bar{\omega}\}$, *"each consisting of $9$ vectors and $12$ vectors, respectively, and so $|\Gamma'(u)| = 9 + 12 = 21$"*.
- **Discrepancy**:
  Because every vector $u \in W \subseteq V_1$ satisfies $h(u, u) = 1$, the set $\{x \in W \mid h(x, u) \in \{0, 1\}\}$ always contains $u$ itself, which is not a neighbor of $u$ in the simple graph $\Gamma'$. Consequently, $|\{x \in W \mid h(x, u) \in \{0, 1\}\}| = 10 \neq 9$. Excluding $u$ gives the true neighbor subset $\{x \in W \mid x \neq u \text{ and } h(x, u) \in \{0, 1\}\}$ of cardinality $9$ (and similarly $\{x \in \tilde{W} \mid x \neq u \text{ and } h(x, u) \in \{0, 1\}\}$ for $u \in \tilde{W}$).
- **Lean 4 counterexample**:
  `Papers.arxiv_2601_12235.erratum_lem42_omit_ne_counterexample` (`SwitchedGraphSRG.lean`) proves on the standard $3$-dimensional $\mathbb{F}_4$-Hermitian space `(Fin 3 → F4, stdHermForm)` at $u_1 = (1, 0, 0) \in W$ (`u₁Std`) that
  `({x ∈ partW | h x u₁ = 0 ∨ h x u₁ = 1}).ncard = 10` and `≠ 9`.
- **Repaired formalization**:
  `Papers.arxiv_2601_12235.switchedGraph_neighborSet_partW_decomp`, `switchedGraph_neighborSet_partWtilde_decomp`, and `isRegularOfDegree_switchedGraph` (`SwitchedGraphSRG.lean`) include the condition `x ≠ u` and prove the exact $9 + 12 = 21$ decomposition and $21$-regularity of $\Gamma'$.

---

### 2. Lemma 4.3, Equation `(1)` (`lem:4.3`, `G2_2_graph_Construction.tex:153`): Typographical Symbol `B` for `S`

- **Compiled source statement (`G2_2_graph_Construction.tex:152-153`)**:
  *"Then $S = J - I - 2A$, so $2A = J - I - B$ (1)"*.
- **Discrepancy**:
  `B` is a typographical misprint for the Seidel matrix `S` defined on the preceding line; Equation `(3)` on line 157 uses the intended identity $2A = J - I - S$.
- **Lean 4 treatment**:
  `Papers.arxiv_2601_12235.two_smul_adjMatrix_eq` (`Preliminaries.lean`) proves `(2 : R) • G.adjMatrix R = allOnes V R - 1 - G.seidelMatrix R`, which is used directly in the proof of Lemma 4.3 (`isProperSRGWith_switchedGraph` in `SwitchedGraphSRG.lean`).

---

### 3. Lemma 4.3, Equation `(5)` (`lem:4.3`, `G2_2_graph_Construction.tex:161`): Sign Error in $S^2 = 35I + 2S$

- **Compiled source statement (`G2_2_graph_Construction.tex:157-161`)**:
  From $(J - I - S)^2 = 36I + 24J$ and $SJ = JS = 5J$, line 161 claims $S^2 = 35I + 2S$.
- **Discrepancy**:
  Expanding $(J - I - S)^2 = J^2 + I + S^2 - 2J - SJ - JS + 2S$ with $J^2 = 36J$ and $SJ = JS = 5J$ gives $24J + I + 2S + S^2 = 36I + 24J$, which yields $S^2 = 35I - 2S$, not $35I + 2S$. Line 171 Equation `(7)` then states the true identity $S'^2 = 35I - 2S'$ (matching $S'^2 = D S^2 D$ with $S^2 = 35I - 2S$, rather than following literally from $(5)$ and $(6)$).
- **Lean 4 counterexample**:
  `Papers.arxiv_2601_12235.erratum_eq5_seidel_sq_counterexample` (`SwitchedGraphSRG.lean`) proves over $\mathbb{Z}$ on the standard model `(Fin 3 → F4, stdHermForm)` that
  `(unitarySymplecticGraph stdHermForm).seidelMatrix ℤ ^ 2 ≠ (35 : ℤ) • 1 + (2 : ℤ) • (unitarySymplecticGraph stdHermForm).seidelMatrix ℤ`.
- **Repaired formalization**:
  `Papers.arxiv_2601_12235.unitarySymplecticGraph_seidelMatrix_sq` (`SwitchedGraphSRG.lean`) proves the true identity $S^2 = 35I - 2S$ for every $3$-dimensional nondegenerate $\mathbb{F}_4$-Hermitian space.

---

### 4. Lemma 4.3, Equation `(6)` (`lem:4.3`, `G2_2_graph_Construction.tex:169`): Missing Exponent `$2$` in $S'^2 = DSD$

- **Compiled source statement (`G2_2_graph_Construction.tex:162-169`)**:
  With $S' := DSD$ and $D^2 = I$, line 169 claims $S'^2 = DSD$.
- **Discrepancy**:
  Squaring $S' = DSD$ using $D^2 = I$ yields $S'^2 = (DSD)(DSD) = D S^2 D$, not $DSD = S'$. (With $S^2 = 35I - 2S$, $S'^2 = D(35I - 2S)D = 35I - 2S'$, matching line 171 Equation `(7)`.)
- **Lean 4 counterexample**:
  `Papers.arxiv_2601_12235.erratum_eq6_seidelSwitch_sq_counterexample` (`SwitchedGraphSRG.lean`) proves over $\mathbb{Z}$ on the standard model `(Fin 3 → F4, stdHermForm)` that `stdSwitchedGraph.seidelMatrix ℤ ^ 2 ≠ D * S * D`.
- **Repaired formalization**:
  `Papers.arxiv_2601_12235.switchedGraph_seidelMatrix_sq` (`SwitchedGraphSRG.lean`) derives $S'^2 = 35I - 2S'$ cleanly from $S'^2 = D S^2 D$ and $S^2 = 35I - 2S$, completing the proof of Lemma 4.3 (`isProperSRGWith_switchedGraph`).
