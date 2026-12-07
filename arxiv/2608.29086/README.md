# Formalization of `arXiv:2608.29086`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Naoto Morikawa, *"A novel mathematical model of protein interactions (2): The mathematics behind the model"* (`arXiv:2608.29086`, dated 2026-08-29; staged source metadata carries no `vN` version suffix), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing the compiled source `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`, publication date 2026-08-29 per `SOURCE_LICENSE.txt`; staged metadata carries no `vN` version suffix). Each item includes a compiling Lean 4 counterexample on the paper's actual objects (satisfying all standing assumptions) and, where applicable, the corresponding amended statement.

### 1. Lemma `INT_RAT_Obj` (Section 3.1.3, `manu2_Morikawa_2026.tex:846–848`)

- **Source statement**: $\mathrm{INT}(\mathbf{Mol}) \subset \mathrm{RAT}(\mathbf{Mol}) \subset \mathrm{Obj}(\mathbf{Mol})$.
- **Note**: The canonical hexagonal tiling $A$ belongs to $\mathrm{INT}(\mathbf{Mol})$ since $A \to_M A$ (`hexTilingA_isIntMol`). However, every integral closure $\lambda \in \mathrm{Cl}(m)$ is required to lie in $\mathrm{INT}(\mathbf{Mol}) \cap \mathrm{MOL}(M_0)$, i.e., a single molecule, whose extended region $|\lambda|$ is finite. Any $P \in \mathrm{Part}(\lambda, A)$ would satisfy $|M_0| = |A| \subseteq |\lambda|$, which is impossible because $M_0$ contains infinitely many triangles. Thus $\mathrm{Cl}(A) = \emptyset$ and $A \notin \mathrm{RAT}(\mathbf{Mol})$.
- **Lean counterexample**: `hexTilingA_isIntMol`, `hexTilingA_not_isRatMol`, and `erratum_INT_RAT_Obj_literal` in [`MoleculeErrata.lean`](Papers/arxiv_2608_29086/MoleculeErrata.lean).
- **Formalized statement**: Restricting to single integral molecules, $\mathrm{INT}(\mathbf{Mol}) \cap \mathrm{MOL}(M_0) \subseteq \mathrm{RAT}(\mathbf{Mol})$, proved as `intSingleMol_subset_ratMol` in [`MoleculeCategory.lean`](Papers/arxiv_2608_29086/MoleculeCategory.lean).

### 2. Claim `RAT_Obj` (Claim 2, Section 3.1.3, `manu2_Morikawa_2026.tex:855–857`)

- **Source statement**: $\mathrm{RAT}(\mathbf{Mol}) = \mathrm{Obj}(\mathbf{Mol})$ (explicitly noted as unproved by the author).
- **Note**: Because $A \in \mathrm{Obj}(\mathbf{Mol})$ has infinite extended region $|M_0|$, $A \notin \mathrm{RAT}(\mathbf{Mol})$, settling the literal statement negatively. The finite single-molecule variant (`Claim2_FiniteSingleMol`) remains open.
- **Lean counterexample**: `erratum_claim2_literal` in [`MoleculeErrata.lean`](Papers/arxiv_2608_29086/MoleculeErrata.lean).

### 3. Minimal integral closures, `Spec(m)`, and Unlabeled Lemma 4 (Section 3.1.3, `manu2_Morikawa_2026.tex:868–900, 916, 997`)

- **Source statement**: Defining $\lambda \in \mathrm{Cl}(m)$ to be minimal if $|\lambda'| \subseteq |\lambda| \implies \lambda' = \lambda$ for all $\lambda' \in \mathrm{Cl}(m)$ (`IsMinimalClosureLiteral` / `SpecLiteral`), Section 3.1.3 (Unlabeled Lemma 4 at L893, Monochromatic spectrum at L916, and Rational defining systems at L997) presupposes that every $m \in \mathrm{RAT}(\mathbf{Mol})$ has a nonempty finite spectrum $\mathrm{Spec}(m) = \{\lambda_1, \ldots, \lambda_k\}$ with $k \in \mathbf{N}$ (where $0 \notin \mathbf{N}$ per L145), so that every $\kappa \in \mathrm{Cl}(m)$ decomposes as $\kappa = \lambda_i + b$ with $\lambda_i \in \mathrm{Spec}(m)$ and $b \in \mathrm{INT}(\mathbf{Mol})$.
- **Note**: Two distinct single integral molecules can share the exact same extended region. On the hole-free $7$-hexagon, $42$-triangle flower centered at $(0, 0)$, the single integral molecule `flowerMol1` and its $180^\circ$ central inversion `flowerMol2 := RigidMotion.neg.onMol flowerMol1` satisfy `flowerMol2 ≠ flowerMol1` and `flowerMol2.1.extendedRegion = flowerMol1.1.extendedRegion`. For $m = \{\text{flowerMol1}\} \in \mathrm{RAT}(\mathbf{Mol})$, both lie in $\mathrm{Cl}(m)$ with minimal region, so no element of $\mathrm{Cl}(m)$ satisfies literal trajectory-equality minimality: `SpecLiteral m = ∅`. This refutes the $k \in \mathbf{N}$ ($k \ge 1$) nonemptiness presupposition of Section 3.1.3 (leaving Unlabeled Lemma 4's literal hypothesis $k \in \mathbf{N}$ unsatisfied on `m` and leaving no element of `SpecLiteral m` to decompose `flowerMol1 ∈ Cl(m)`).
- **Lean counterexample**: `flowerMol1`, `flowerMol2`, `flowerMol2_ne_flowerMol1`, `flowerMol2_extendedRegion`, `erratum_specLiteral_empty`, `erratum_lemma4_literal`, and `erratum_lemma4_literal_not_forall` in [`MoleculeErrata.lean`](Papers/arxiv_2608_29086/MoleculeErrata.lean).
- **Formalized statement**: Replacing trajectory-equality minimality by region-minimality ($|\lambda'| \subseteq |\lambda| \implies |\lambda'| = |\lambda|$, formalized as `IsMinimalClosure` and `Spec`), every $m \in \mathrm{RAT}(\mathbf{Mol})$ has `(Spec m).Nonempty` (`spec_nonempty_of_isRatMol`), and every $\kappa \in \mathrm{Cl}(m)$ admits $\varphi \in \mathrm{Spec}(m)$ and $b \in \mathrm{INT}(\mathbf{Mol})$ with `molArrow ⟨insert φ b.toSet⟩ ⟨{κ}⟩` and $|\kappa| = |\varphi| \cup |b|$ (`exists_spec_add_int_of_mem_cl`), both proved in [`MoleculeCategory.lean`](Papers/arxiv_2608_29086/MoleculeCategory.lean).

### 4. Claim `claim3` (Claim 3, Section 3.2.7.1, `manu2_Morikawa_2026.tex:2087–2089`)

- **Source statement**: Regular flows on $H_0$ are affine (explicitly noted as unproved by the author).
- **Note**: Every tangent cone $\mathrm{Cone}\ A$ with finite nonempty generator set $A \subset \mathbb{Z}^3$ has an integer surface height `heightZ` bounded below on $\mathrm{Ver}(H_0)$ (`heightZ_bddBelow`). By contrast, the regular flow `horizNormalFlow` on $H_0$ whose normal edges are all horizontal mesh edges forces `heightZ C ⟨n, 0⟩ = heightZ C ⟨0, 0⟩ - n` for all $n \in \mathbb{N}$, which is unbounded below. Hence `horizNormalFlow` is regular on $H_0$ but not affine.
- **Lean counterexample**: `horizNormalFlow`, `horizNormalFlow_isRegular`, and `not_claim3` in [`ConeComplex.lean`](Papers/arxiv_2608_29086/ConeComplex.lean).

### 5. Proposition `prop_defeq`, Parts (1), (2), and (3) (Section 3.2.8, `manu2_Morikawa_2026.tex:2324–2343`)

Proposition `prop_defeq` is stated for any $M \subset H_0$, any open covering $V = \{S_i \subset M \mid i \in I\}$, and any consistent local affine flow family $\mathrm{CAF} = \{\Psi(\mathrm{Cone}\ A_i, S_i)\}$ with collective flow $\Psi_0 = \sum_{i \in I} \Psi(\mathrm{Cone}\ A_i, S_i)$, without assuming boundary-normality of $\Psi_0$ (which holds automatically when $\Psi_0 = \{L\}$ comes from a loop $L$ as in Steps 1–4) or vertex-connectedness of each covering patch $S_i$.

#### 5a. Part (1) (`manu2_Morikawa_2026.tex:2339`)

- **Source statement**: $\mathrm{HOLE}(\Psi_0)$ contains no singular region if the determining equation $\sum_{i \in I} \Psi(\mathrm{Cone}\ A_i, S_i) = \Psi_{\mathrm{Cone}\ \bigcup_{i \in I} A_i}|_M$ holds.
- **Note**: Without assuming `Ψ₀.IsBoundaryNormal`, an affine flow on $M$ need not make the boundary edges of a bounded hole normal, so its restriction to a hole need not yield a loop decomposition. On `penroseSubmesh` covered by the finite $3$-patch vertex-connected covering `penroseCover`, setting `A i := zeroCone` (`gens = {(0, 0, 0)}`) produces a closed, consistent family satisfying the full-index determining equation (`∀ i, i ∈ s`), while `penroseHole ∈ holesOf penroseSubmesh` is singular (`penroseHole_isSingular`).
- **Lean counterexample**: `penroseCover`, `zeroCone`, and `erratum_prop_defeq_part1_no_bd` in [`PropDefeqErrata.lean`](Papers/arxiv_2608_29086/PropDefeqErrata.lean).
- **Formalized statement**: Adding `(hbd : (collectiveAffineFlow V A).IsBoundaryNormal)`, no bounded hole of $M$ is singular, proved as `proposition_defeq_part1` (and full-index `proposition_defeq_part1_univ`, plus loop/molecule specializations `isRegularLoop_of_determiningEq` and `isMolecule_of_determiningEq`) in [`SingularityAnalysis.lean`](Papers/arxiv_2608_29086/SingularityAnalysis.lean).

#### 5b. Part (2) (`manu2_Morikawa_2026.tex:2340`)

- **Source statement**: $\mathrm{HOLE}(\Psi_0)$ contains a singular region whenever $\prod_{i \in I} (\mathrm{Cone}\ A_i, S_i)$ is closed and the determining equation $\sum_{i \in I} \Psi(\mathrm{Cone}\ A_i, S_i) = \Psi_{\mathrm{Cone}\ \bigcup_{i \in I} A_i}|_M$ does not hold.
- **Note**: Adding a generator to one local cone $A_0$ that is inactive on $S_0$ leaves $(\mathrm{Cone}\ A_0, S_0)$ unchanged—preserving closedness of $\prod_i (\mathrm{Cone}\ A_i, S_i)$ and the collective flow $\Psi_0$—yet can become active on another patch $S_1$, altering $\Psi_{\mathrm{Cone}\ \bigcup_i A_i}|_M$ on $S_1$ and falsifying the determining equation even when $M$ is hole-free ($\mathrm{HOLE}(M) = \emptyset$) and $\Psi_0$ is affine and boundary-normal. Concretely, on `twoHexSubmesh = hexAround (0, 0) ∪ hexAround (2, 1)` with the $3$-patch covering `twoHexCover`, taking `A 0 := insert (1, -1, -2) twoHexBaseCone` and `A 1 = A 2 := twoHexBaseCone` produces a closed cone product and boundary-normal affine flow whose union cone changes the normal edge at `(2, 1)–(3, 1)`, while `holesOf twoHexSubmesh = ∅`.
- **Lean counterexample**: `twoHexSubmesh`, `twoHexCover`, `twoHexCones`, and `erratum_prop_defeq_part2` in [`FlowExamplesAndErrata.lean`](Papers/arxiv_2608_29086/FlowExamplesAndErrata.lean).

#### 5c. Part (3) (`manu2_Morikawa_2026.tex:2341`)

- **Source statement**: $\mathrm{HOLE}(\Psi_0)$ contains a singular region whenever one cannot choose flow-preserving local cones $\prod_{i \in I} (\mathrm{Cone}\ A_{1i}, S_i)$ to be closed.
- **Note**: Literal Part (3) fails in two independent ways without additional hypotheses:
  1. *Without `IsBoundaryNormal`*: On the $18$-triangle annulus `ring18Submesh` around the non-singular hexagon hole `hexAround ⟨0, 0⟩`, covered by the finite $6$-patch vertex-connected covering `ring18Cover`, the regular non-boundary-normal collective affine flow `ring18Flow` (obtained from `horizNormalFlow` by a $2$-triangle normal-edge swap) has monodromy $-3$ around `hexAround ⟨0, 0⟩` and admits no flow-preserving closed cone lift, while its only hole `hexAround ⟨0, 0⟩` is loop-decomposable by `hexLoop ⟨0, 0⟩`.
  2. *Without `IsVertexConnected (V.S i)` (even with `IsBoundaryNormal` and `holesOf M = ∅`)*: Definition `def_covering` only requires each patch $S_i$ to be hole-free, allowing disconnected patches. On the $18$-triangle hole-free U-shaped submesh `uShapeSubmesh`, covered by the $5$-patch covering `uShapeCover` whose patch `0` is the disconnected $2$-triangle submesh `{⟨0, 0, true⟩, ⟨2, 0, false⟩}`, the boundary-normal regular collective affine flow `uShapeFlow` admits no flow-preserving closed cone lift (chaining height differences across patches `1`–`4` forces `heightZ (A' 0) ⟨2, 1⟩ = heightZ (A' 0) ⟨1, 1⟩ + 1`, violating `heightZ_sub_le`), while `holesOf uShapeSubmesh = ∅`.
- **Lean counterexamples**: `erratum_prop_defeq_part3_no_bd` and `erratum_prop_defeq_part3_no_conn` in [`PropDefeqErrata.lean`](Papers/arxiv_2608_29086/PropDefeqErrata.lean).
- **Formalized statement**: Adding `(hconn : ∀ i : V.I, IsVertexConnected (V.S i))` and `(hbd : (collectiveAffineFlow V A).IsBoundaryNormal)`, nonexistence of a flow-preserving closed cone lift implies the existence of a singular bounded hole, proved as `proposition_defeq_part3` in [`SingularityAnalysis.lean`](Papers/arxiv_2608_29086/SingularityAnalysis.lean).

## Source & Attribution

- **Title**: *A novel mathematical model of protein interactions (2): The mathematics behind the model*
- **Author(s)**: Naoto Morikawa
- **Copyright**: Copyright © 2026 Naoto Morikawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29086 (`arXiv:2608.29086v1`, publication date 2026-08-29 per `SOURCE_LICENSE.txt`, no `vN` suffix recorded); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2608_29086` and re-exported through [`Papers/arxiv_2608_29086.lean`](Papers/arxiv_2608_29086/).
- **Unproved claims & formalization notes**:
  - The paper's explicitly unproved Claim 1 (`Claim1_IntDefiningSystemUnique`) and finite single-molecule Claim 2 (`Claim2_FiniteSingleMol`) are formalized as `Prop` predicates in [`MoleculeCategory.lean`](Papers/arxiv_2608_29086/MoleculeCategory.lean).
  - Literal Claim 2 (`Claim2_RatEqObj`), literal Claim 3 (`Claim3_RegularFlowsOnH0AreAffine`), literal Lemma `INT_RAT_Obj`, literal trajectory-equality minimality (`SpecLiteral`) in Section 3.1.3, and literal Parts (1), (2), and (3) of Proposition `prop_defeq` admit concrete counterexamples on the paper's objects; compiling counterexamples and amended theorems are recorded in `## Formalization Notes`.
  - In Section 3.2.8, repaired Parts (1) and (3) of Proposition `prop_defeq` are proved for boundary-normal collective affine flows (and vertex-connected covering patches in Part (3)), with compiling counterexamples in [`PropDefeqErrata.lean`](Papers/arxiv_2608_29086/PropDefeqErrata.lean) establishing the necessity of each amended hypothesis.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2, 3.1.1, 3.2.2, 3.2.4 | Flat equilateral mesh $M_0 = H_0 \subset \mathbb{R}^3$, slant triangles $\mathrm{Tri}(\mathbb{R}^3)$, submeshes, regions, boundaries, interiors, dual graph, $6$-triangle hexagons, hexagonal tiling $A$ | [`Mesh.lean`](Papers/arxiv_2608_29086/Mesh.lean) |
| Section 2, 3.2.2 | Dual-graph components, bounded holes `HOLE(S)`, hole-freeness, hole filling `fillHoles`, finiteness of filled submeshes, hole-freeness of vertex stars | [`Holes.lean`](Papers/arxiv_2608_29086/Holes.lean) |
| Section 2, 3.2.1, 3.2.2 | Flows, trajectories, finite closed loops, loop decompositions (`isLoopDecomposable_iff_exists_flow`), molecules, interaction criterion (`lemma_INT_and_LD`), Remark $\mathrm{REG}(M_0) \not\subset |\mathrm{LOOP}|(M_0)$ (`exists_molecules_no_loop_union`), singularities, canonical hexagon loop `hexLoop` | [`Flow.lean`](Papers/arxiv_2608_29086/Flow.lean) |
| Section 3.2.2 | Open coverings (`def_covering`), canonical vertex-star cover `vertexStarCover`, consistent flow families, collective flows (`lem_colletiveflows`), local-to-global regularity (`cor_colletiveflows`) | [`Covering.lean`](Papers/arxiv_2608_29086/Covering.lean) |
| Section 3.1 | Categories $\mathbf{Mol}$, $\mathbf{Loop}$, $\mathbf{Reg}$, Lemma `categories`, integral molecules, unique supports, rigid motions `RM(Obj(Mol))`, partitions, integral closures, rational molecules, amended Lemma `INT_RAT_Obj`, region-minimal spectra (`Spec`, `spec_nonempty_of_isRatMol`), amended Lemma 4 (`exists_spec_add_int_of_mem_cl`), monochromatic spectra, rational defining systems (`def_shape1`–`def_shape4`) | [`MoleculeCategory.lean`](Papers/arxiv_2608_29086/MoleculeCategory.lean) |
| Section 3.1.3 | Counterexamples to literal Lemma `INT_RAT_Obj`, literal Claim 2, and literal `SpecLiteral` minimality in Section 3.1.3 via two $42$-triangle $7$-hexagon flower molecules | [`MoleculeErrata.lean`](Papers/arxiv_2608_29086/MoleculeErrata.lean) |
| Section 3.2.3–3.2.4 | Chains and cochains $C_k(M), C^k(M)$ ($k = 0, 1, 2$), tangent spaces $T(abc)$, tangent bundle $T(M)$, sections $\Gamma(M)$, edge-continuous sections, Lemma A ($\beta_\sigma$), Example `OAB`, consistent vector fields, Lemma B ($\Psi_\beta$) | [`DifferentialStructure.lean`](Papers/arxiv_2608_29086/DifferentialStructure.lean) |
| Section 3.2.5, 3.2.7.1 | Tangent cones `Cone A`, surface maps $v_{\partial\mathrm{Cone}\ A}$, piecewise-linear heights `heightZ`, Lemmas C, C3, D, E and corollaries, shift invariance, local affineness on singletons, edge-diamonds, and hexagons (`example_hex`) | [`TangentCone.lean`](Papers/arxiv_2608_29086/TangentCone.lean) |
| Section 3.2.6 | Cochain complex $C^\ast(M)$ ($d^0, d^1$, $d^1 \circ d^0 = 0$), Example, Lemma `lem_b_closed`, first cohomology module $H^1(M)$, discrete Green's theorem, $H^1(K) = 0$ for all hole-free submeshes $K$, Proposition $H^1(H_0) = 0$ | [`Cohomology.lean`](Papers/arxiv_2608_29086/Cohomology.lean) |
| Section 3.2.6–3.2.7 | Lemma `lem_b_exact`, restricted cones `CONE(M)`, affine and collective affine flows, Proposition F, Proposition G, disproof of Claim 3 (`not_claim3`), cone complex $\prod^\ast \mathrm{CONE}(\bigcap^\ast S_i)$, Lemma H and converse disproof | [`ConeComplex.lean`](Papers/arxiv_2608_29086/ConeComplex.lean) |
| Section 3.2.8 | Loop-to-flow reduction, holes submesh, determining equation, amended Proposition `prop_defeq` Parts (1) and (3), exactness vs. closed cone-product lifts | [`SingularityAnalysis.lean`](Papers/arxiv_2608_29086/SingularityAnalysis.lean) |
| Section 3.2.8 | Counterexample to Proposition `prop_defeq` Part (2) on a hole-free two-hexagon submesh, and Example Q (the $12$-triangle Penrose stairs loop with monodromy $-6$, nonzero cohomology class, and no closed cone lift) | [`FlowExamplesAndErrata.lean`](Papers/arxiv_2608_29086/FlowExamplesAndErrata.lean) |
| Section 3.2.8 | Counterexamples to literal Proposition `prop_defeq` Part (1) without `IsBoundaryNormal` and Part (3) without `IsBoundaryNormal` or `IsVertexConnected` | [`PropDefeqErrata.lean`](Papers/arxiv_2608_29086/PropDefeqErrata.lean) |
