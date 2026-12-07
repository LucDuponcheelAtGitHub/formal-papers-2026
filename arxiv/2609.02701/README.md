# Circuit Decompositions for Triangulations of Surfaces (`arXiv:2609.02701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Jens Harlander and Maizie Quatrone, *Circuit Decompositions for Triangulations of
Surfaces* (`arXiv:2609.02701`).

## Formalization Notes

This document records discrepancies encountered while formalizing Jens Harlander and Maizie
Quatrone, *Circuit Decompositions for Triangulations of Surfaces* (`arXiv:2609.02701`,
`main.tex`, dated September 2026 in `main.tex` and `2026-09-02` in
`SOURCE_LICENSE.txt`). None of these items affect the main theorems
(Theorems 1–6 and Corollaries 1–2), all of which hold unconditionally as formalized.

---

### 1. Converse Direction of Lemma 4 (`main.tex` lines 249–265)

### Statement in the source
Lemma 4 (`main.tex`, lines 249–265) states:
> Let $S$ be a $3$-divisible oriented surface and let $p \in P(S, v_0)$ be a closed path based at
> $v_0$. Then $p$ is labelable if and only if $\theta(p) \equiv 0 \pmod 3$.

Here Definition 4 (closed path labeling, `main.tex` lines 191–195) defines a labeling of
$p$ as a single-valued function $\lambda \colon E(N(p)) \to \mathbb{Z}_3$ on the edges of the
closed star neighborhood $N(p) = \bigcup_{v \in p} \mathrm{st}(v)$ satisfying the local labeling
condition at every vertex $v$ on $p$.

### Note
The forward direction ($\text{labelable} \implies \theta(p) \equiv 0 \pmod 3$) holds
unconditionally (`IsPathLabeling.closedWalkAngleMod3_eq_zero`). However, the literal converse fails
whenever $N(p)$ contains a closed loop $q$ whose angle sum $\theta(q) \not\equiv 0 \pmod 3$—for
instance, when $p$ visits every vertex of an obstructed surface $S$ (so $N(p) = S$) while
$\theta(p) \equiv 0 \pmod 3$. In the source proof (`main.tex` lines 262–265), extending the labels
from the edges of $p$ to each star $\mathrm{st}(v_i)$ along $p$ produces a consistent labeling on
each individual star, but two vertices $v_i, v_j$ of $p$ joined by an edge $e \in E(N(p))$ not
traversed by $p$ can assign incompatible values to $e$.

### Compiling counterexample
In `Papers/arxiv-2609.02701/Witnesses.lean`, `torus12` is a $12$-vertex, $24$-triangle closed
oriented combinatorial torus triangulation satisfying all hypotheses of Lemma 4:
- `isTorusTriangulation_torus12` ($\chi = 0$, orientable, closed surface triangulation),
- `isDivisibleInDim_torus12` (vertex degrees are $3, 6, 9$, all divisible by $3$),
- `isCombOrientation_torus12Orient` (valid combinatorial orientation).

The explicit $12$-edge Hamiltonian closed walk `torus12HamiltonianLoop : ClosedEdgePath torus12 0`
visits all $12$ vertices (`mem_support_torus12HamiltonianLoop`) and satisfies:
- `closedWalkAngle_torus12HamiltonianLoop`: $\theta(p) = 36$,
- `closedWalkAngleMod3_torus12HamiltonianLoop`: $\theta(p) \equiv 0 \pmod 3$,
- `not_exists_isPathLabeling_torus12HamiltonianLoop`:
  `¬ ∃ lam : Sym2 (Fin 12) → ZMod 3, IsPathLabeling torus12 torus12Orient torus12HamiltonianLoop lam`
  (because `torus12` contains the $3$-edge loop `torus12ObstructedLoop` with
  $\theta = 10 \equiv 1 \pmod 3$, obstructing any single-valued labeling on $N(p) = \mathrm{torus12}$).

### Repair and impact on Theorem 5
- **Amended local characterization**: Defining a local *strip labeling* along the cyclic step
  sequence of $p$ (`IsStripLabeling` in `Papers/arxiv-2609.02701/Cohomology.lean`), where each step
  $i \in \mathrm{Fin}\, p.\mathrm{length}$ carries its own star labeling at vertex $v_i$ agreeing
  with step $i + 1$ on the traversed edge $e_i$, restores the exact equivalence
  `exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`: `p` admits a strip labeling if and only
  if $\theta(p) \equiv 0 \pmod 3$.
- **Theorem 5 unaffected**: In `Papers/arxiv-2609.02701/Cohomology.lean`, Theorem 5
  (`thetaHom_eq_one_iff_exists_isSurfaceLabeling` and
  `thetaHom_eq_one_iff_exists_twoCircuitDecomposition`) is proved directly by parallel transport of
  edge labels from a base edge along spanning walks, using $\theta \equiv 0 \pmod 3$ on all closed
  walks to show path independence.

---

### 2. Integer vs. Modular Additivity of $\theta(pp')$ (`main.tex` line 98 vs. line 135)

### Statement in the source
In `main.tex` line 98, the unreduced angle sum is written as
$\theta(pp') = \theta(p) + \theta(p')$ for $p, p' \in P(S, v_0)$.

### Note
At the basepoint $v_0$, concatenating $p$ (ending with $e_m = [u, v_0]$ and starting with
$e_1 = [v_0, w]$) with $p'$ (starting with $e'_1 = [v_0, w']$ and ending with $e'_n = [u', v_0]$)
replaces the two basepoint angles $\theta(e_m e_1) + \theta(e'_n e'_1)$ by
$\theta(e_m e'_1) + \theta(e'_n e_1)$. These two sums agree modulo $\mathrm{val}_2(v_0)$, but as
natural numbers they can differ by $\pm \mathrm{val}_2(v_0)$. In the proof of Theorem 2
(`main.tex` line 135), only the congruence $\theta(pp') \equiv \theta(p) + \theta(p') \pmod 3$
is used.

### Compiling counterexample
In `Papers/arxiv-2609.02701/Witnesses.lean`, on the $3$-divisible oriented torus `torus12` with
basepoint `0`, taking `p = torus12ObstructedLoop` ($0 \to 2 \to 7 \to 0$) and
`p' = torus12ObstructedLoop.reverse` ($0 \to 7 \to 2 \to 0$) yields:
- `closedWalkAngle_append_ne_add_torus12`:
  `closedWalkAngle torus12 torus12Orient (torus12ObstructedLoop.append torus12ObstructedLoop.reverse) ≠ closedWalkAngle torus12 torus12Orient torus12ObstructedLoop + closedWalkAngle torus12 torus12Orient torus12ObstructedLoop.reverse`
  (the two sides differ by $\mathrm{val}_2(0) = 6$, while agreeing modulo $\mathrm{val}_2(0)$ and
  modulo $3$).

### Formalization
`Papers/arxiv-2609.02701/HomotopyAngle.lean` proves exact additivity modulo $\mathrm{val}_2(v_0)$
(`closedWalkAngle_append_mod_valency`) and exact additivity in $\mathbb{Z}/3\mathbb{Z}$ under
$3$-divisibility (`closedWalkAngleMod3_append`), matching `main.tex` line 135.

---

### 3. Sign Convention Between Angle Definition and Lemma 4 (`main.tex` lines 97, 130, 147, 254)

### Note
In `main.tex` line 97, the angle $\theta([u, v][v, w])$ is defined
as counting link edges clockwise from $w$ to $u$ (consistent with the right-hand triangle rerouting
formula on line 122 under clockwise vertex orientations from line 130). However, Definition 2
(`main.tex` line 147) lists consecutive star edges $e_0, \dots, e_l$ in the vertex orientation
direction with increasing labels $\lambda(e_i) \equiv i \pmod 3$. If the same clockwise orientation
is used for both, then counting clockwise from $w$ to $u$ gives
$\lambda([u, v]) - \lambda([v, w]) \equiv \theta([u, v][v, w]) \pmod 3$, i.e.
$\lambda(e_{i+1}) \equiv \lambda(e_i) - \theta(e_i e_{i+1}) \pmod 3$, rather than the plus sign
written in Lemma 4 (`main.tex` line 254):
$\lambda(e_{i+1}) \equiv \lambda(e_i) + \theta(e_i e_{i+1}) \pmod 3$.

### Resolution
`Papers/arxiv-2609.02701/Defs.lean` defines `orientedEdgeAngle K o u v w` as the number of link
steps from $u$ to $w$ in the vertex orientation direction (`orientedEdgeAngle_eq_of_isOrientedLinkEnum`),
so that both Definition 2 and the plus-sign step identity of Lemma 4 (`main.tex` line 254) hold
verbatim, while both-sided triangle rerouting remains invariant modulo $3$
(`orientedEdgeAngleMod3_triangle_reroute`, with the $(\mathrm{val}(v) - 1) - 1 - 1$ case on one
side and $+1 + 1 + 1$ on the opposite side). Because reversing the angle direction negates $\theta$
in $\mathbb{Z}/3\mathbb{Z}$, the vanishing condition $\theta = 0$ and all theorem statements are
unaffected.

---

### Minor Typographical Note

- **Universal coefficient theorem codomain (`main.tex` line 246)**: `main.tex` line 246 writes
  $H^1(K, \mathbb{Z}_3) \to \mathrm{Hom}(K, \mathbb{Z}_3)$ for
  $H^1(K, \mathbb{Z}_3) \to \mathrm{Hom}(H_1(K), \mathbb{Z}_3)$. This is formalized on the actual
  singular homology and cohomology groups via the bijective Kronecker map
  `singularKroneckerEquivOne` in `Papers/arxiv-2609.02701/Cohomology.lean`.

## Source & Attribution

- **Source paper**: Jens Harlander, Maizie Quatrone, *Circuit Decomposition for Triangulations of
  Surfaces* (LaTeX title: *Circuit Decompositions for Triangulations of Surfaces*),
  `arXiv:2609.02701v1` (submitted September 2026; date `2026-09-02` in
  `SOURCE_LICENSE.txt`),
  <https://arxiv.org/abs/2609.02701v1>.
- **Copyright**: Original paper copyright (c) 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided without
  warranties as specified in the CC BY 4.0 legal code.
- **Modifications / Adaptation**: Adapted (AI-generated Lean 4 formalization) translating and
  formalizing the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs
  into Lean 4 inside `namespace Papers.arxiv_2609_02701`. No endorsement by the original authors
  is implied.

## Scope

- **Coverage**: Every compiled definition, proposition, lemma, theorem, and corollary in
  `main.tex` (plus the Figure 1 non-Euler torus example, the
  non-orientable unique weak-labeling remark, and concrete intended-domain witnesses for spheres,
  tori, and projective planes) is formalized on canonical `AbstractSimplicialComplex`,
  `IsClosedSurfaceTriangulation`, `IsSphereTriangulation`, `IsProjectivePlaneTriangulation`,
  `IsTorusTriangulation`, `SimpleGraph.RelFundamentalGroup`, `IsDoubleCover`, ordered simplicial
  homology, and singular cohomology carriers.
- **Formalization notes**: Three minor discrepancies in `main.tex`—most
  notably the converse direction of Lemma 4, which admits a compiling counterexample on a
  $3$-divisible oriented torus (`torus12HamiltonianLoop`) and is amended via local strip
  labelings (`IsStripLabeling`)—are documented in [Formalization Notes](#formalization-notes). Theorem 5 and all main
  results hold unconditionally as stated.

## Module Structure

- `Papers/arxiv-2609.02701.lean` — Top-level export module re-exporting all 8 submodules.
- `Papers/arxiv-2609.02701/Defs.lean` — Definition 1 (`CyclicVertexSeq`, `IsKCircuit`,
  `IsKCircuitDecomposition`, `IsEulerKCircuit`), `valency`, `IsDivisibleInDim`, Proposition 1,
  combinatorial orientations (`IsCombOrientation`, `IsOrientedLinkEnum`), and interior angles
  (`orientedEdgeAngle`, `orientedEdgeAngleMod3`).
- `Papers/arxiv-2609.02701/HomotopyAngle.lean` — Combinatorial fundamental group `combPi1`,
  edge-path homotopy `EdgePathHomotopic`, closed-path angle sums (`closedWalkAngle`,
  `closedWalkAngleMod3`), Theorem 2 (`thetaHom`), and abelianization factorization
  (`thetaAbelianizationHom`).
- `Papers/arxiv-2609.02701/Labelings.lean` — Definitions 2, 3, and 4 (`IsSurfaceLabeling`,
  `IsWeakSurfaceLabeling`, `IsPathLabeling`, `IsWeakPathLabeling`), Theorem 3, Lemma 1,
  non-orientable weak-labeling uniqueness, Lemma 2, Lemma 3, and Theorem 4.
- `Papers/arxiv-2609.02701/DoubleCover.lean` — Orientable double cover `orientableDoubleCover`,
  deck involution `sheetSwapAut`, topological double-cover verification
  (`isDoubleCover_projRealizationMap`), Lemma 5 (`deckWeakLabelingMulAction`), weak-labeling
  descent (`exists_isWeakEdgeLabeling_iff_orientableDoubleCover`), and double cover of projective
  planes (`isSphereTriangulation_and_divisible_orientableDoubleCover`).
- `Papers/arxiv-2609.02701/SphereSimpleConn.lean` — Combinatorial simple connectivity of every
  combinatorial $2$-sphere triangulation via corner-split generation from `sphereTetrahedron`,
  proving `subsingleton_combPi1_of_isSphereTriangulation`,
  `subsingleton_abelianization_combPi1_of_isSphereTriangulation`, and
  `thetaHom_eq_one_of_isSphereTriangulation`.
- `Papers/arxiv-2609.02701/Witnesses.lean` — Non-degenerate concrete surface triangulations
  (`sphereTetrahedron`, Figure 1 torus `torusFig1`, obstructed $12$-vertex torus `torus12` with
  `torus12ObstructedLoop` and `torus12HamiltonianLoop`, and $11$-vertex $3$-divisible projective
  plane `rp2Div3`).
- `Papers/arxiv-2609.02701/Cohomology.lean` — Lemma 4 (`IsPathLabeling.closedWalkAngleMod3_eq_zero`,
  `IsStripLabeling`, `exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`), Theorem 5,
  simplicial $H_1$ and singular cohomology class `thetaCohomologyClass` in
  $H^1(\lvert S\rvert; \mathbb{Z}_3)$, Theorem 6, and Theorem 1.
- `Papers/arxiv-2609.02701/Corollaries.lean` — Corollary 1 ($3$-divisible $2$-spheres), Corollary 2
  ($3$-divisible projective planes), and witness corollaries on `rp2Div3` and `torus12`.

## Fidelity Table

All declarations below reside in `namespace Papers.arxiv_2609_02701`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`main.tex:39-41`) | `CyclicVertexSeq`, `IsKCircuit`, `IsKCircuitDecomposition`, `IsEulerKCircuit` | `K : AbstractSimplicialComplex ι`, `k : ℕ`, cyclic vertex sequence `c : CyclicVertexSeq ι`; `IsKCircuit` requires dimension `≥ k` via `(k + 1)`-vertex simplices; all implicit typeclass args inferable. | Cyclic sequence whose length-`(k+1)` cyclic windows are distinct `k`-simplices of `K`; decomposition partitions `k`-simplices uniquely across circuits; Euler `k`-circuit is a singleton decomposition. | Canonical `AbstractSimplicialComplex ι`, `Finset ι`, `CyclicVertexSeq.window`. | Guarded modular indexing (`Fin c.len`, `c.len > 0`); verified on `sphereTetrahedronEulerCircuit` and `torusFig1`. | FAITHFUL |
| Figure 1 remark (`main.tex:45-52`) | `torusFig1`, `isTorusTriangulation_torusFig1`, `isKCircuitDecomposition_torusFig1`, `not_exists_isEulerKCircuit_torusFig1` | Concrete 9-vertex triangulation of the torus (`Fin 9`) with all vertex degrees `6`; zero extra hypotheses. | Admits a 3-circuit decomposition into three length-6 circuits, yet admits no Euler 2-circuit. | Canonical `IsTorusTriangulation`, `IsDivisibleInDim`, `IsKCircuitDecomposition`, `IsEulerKCircuit`. | Explicit 18-triangle torus verified with `eulerChar = 0`, orientability, and exhaustive nonexistence of Euler 2-circuits. | FAITHFUL |
| Valency & Proposition 1 (`main.tex:57-65`) | `valency`, `IsDivisibleInDim`, `IsKCircuitDecomposition.isDivisibleInDim_succ` | `K : AbstractSimplicialComplex ι`, `hfin : K.faces.Finite`, `k : ℕ`, `C : Set (CyclicVertexSeq ι)`, `hC : IsKCircuitDecomposition K k C` (finiteness holds automatically on every closed surface triangulation). | `IsDivisibleInDim K (k + 1) k`: `(k + 1) ∣ valency K k v` for every vertex `v`. | Canonical `AbstractSimplicialComplex`, `Set.ncard` on finite simplex set `Set.Finite`. | `Set.ncard` totalization guarded by `hfin : K.faces.Finite`; checked on `sphereTetrahedron`, `torusFig1`, `torus12`, `rp2Div3`. | FAITHFUL |
| Theorem 1 (`main.tex:74-77, 332`) | `orientedModel`, `exists_twoCircuitDecomposition_iff_theta_bar_eq_zero`, `exists_twoCircuitDecomposition_iff_thetaCohomologyClass_bar_eq_zero` | `K : AbstractSimplicialComplex ι`, `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2` (plus `[LinearOrder ι]` with `ι : Type` for the singular cohomology form via ordered simplicial chains). | `(∃ C, IsKCircuitDecomposition K 2 C)` iff `thetaHom` on `orientedModel K` is trivial iff `thetaCohomologyClass` in $H^1(\lvert\bar K\rvert; \mathbb{Z}_3)$ vanishes. | Canonical `IsClosedSurfaceTriangulation`, `orientableDoubleCover`, `thetaHom`, `thetaCohomologyClass`, `TopCat.singularCohomology`. | Jointly witnessed on both orientable (`torusFig1`, `torus12`) and non-orientable (`rp2Div3`) 3-divisible surfaces. | FAITHFUL |
| Section 2: $\pi_1$, orientations & angles (`main.tex:81-98`) | `ClosedEdgePath`, `combPi1`, `EdgePathHomotopic`, `IsCombOrientation`, `IsOrientedLinkEnum`, `orientedEdgeAngle`, `orientedEdgeAngleMod3`, `closedWalkAngle`, `closedWalkAngleMod3`, `closedWalkAngle_append_mod_valency`, `closedWalkAngle_append_ne_add_torus12` | Closed surface triangulation `hK`, combinatorial orientation `ho`, incident edges in `K.oneSkeleton`. | Comb. fundamental group as quotient of closed edge walks by canceling pairs and triangle rerouting (`edgePathHomotopic_iff_relHomotopic`); link-step angle in forward orientation direction; angle sum additive modulo `valency K 2 v₀` (and modulo `3` under 3-divisibility). | Canonical `SimpleGraph.Walk`, `SimpleGraph.RelFundamentalGroup`, `AbstractSimplicialComplex.oneSkeleton`, `ZMod 3`. | Counterexample `closedWalkAngle_append_ne_add_torus12` disproves integer additivity at `main.tex:98` (holding modulo `val₂(v₀)`); resolves sign convention between `main.tex:97/147` and `main.tex:254`; see `## Formalization Notes`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 2 (`main.tex:99-137`) | `thetaHom`, `thetaHom_mk`, `thetaHom_eq_one_iff` | `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2`, `ho : IsCombOrientation K o`, basepoint `v₀ : ι`. | Well-defined group homomorphism `thetaHom : combPi1 K v₀ →* Multiplicative (ZMod 3)` mapping `[p]` to `closedWalkAngleMod3 K o p`. | Canonical `SimpleGraph.RelFundamentalGroup`, `MonoidHom`, `Multiplicative (ZMod 3)`. | Verifies both canceling-pair invariance and both-sided triangle-rerouting invariance; witnessed nontrivial by `thetaHom_torus12_ne_one`. | FAITHFUL |
| Section 2: $H_1$ factorization (`main.tex:139-140`) | `thetaAbelianizationHom`, `thetaAbelianizationHom_of`, `thetaAbelianizationHom_eq_one_iff` | Same hypotheses `hK`, `hdiv`, `ho`, `v₀` as Theorem 2. | Unique factorization `Abelianization (combPi1 K v₀) →* Multiplicative (ZMod 3)` vanishing on the commutator subgroup. | Canonical `Abelianization`, `Abelianization.lift`. | Universal property proved (`eq_thetaAbelianizationHom_of_comp_of`); bridged to ordered simplicial $H_1$ in `Cohomology.lean`. | FAITHFUL |
| Definition 2 (`main.tex:144-148`) | `IsSurfaceLabeling`, `isSurfaceLabeling_def`, `isSurfaceLabeling_iff` | `K : AbstractSimplicialComplex ι`, `o : ι → ι → ι → Bool`, `lam : Sym2 ι → ZMod 3`. | At every vertex `v`, for every oriented link enumeration `c : Fin m → ι`, `∃ a, ∀ i, lam s(v, c i) = a + i`. | Canonical `Sym2 ι`, `ZMod 3`, `IsOrientedLinkEnum`. | Matches source cyclic-shift condition modulo 3; proved equivalent to existence of one oriented enumeration (`isSurfaceLabeling_of_exists_enum`). | FAITHFUL |
| Definition 3 (`main.tex:152-156`) | `IsWeakSurfaceLabeling`, `isWeakSurfaceLabeling_def`, `isWeakSurfaceLabeling_iff` | `K : AbstractSimplicialComplex ι`, `lam : Sym2 ι → ZMod 3`. | Takes values in `{0, 1}` on every edge of `K`, and at every vertex `v` every link cycle enumeration satisfies `lam s(v, c i) = 0 ↔ ∃ r, i.val % 3 = r % 3` (shift-aligned `0, 1, 1` pattern). | Canonical `Sym2 ι`, `ZMod 3`, `IsLinkCycleEnum`. | Orientation-independent; bridged to Section 5 `IsWeakEdgeLabeling` via `isWeakEdgeLabeling_iff_isWeakSurfaceLabeling`. | FAITHFUL |
| Theorem 3 & bijection remark (`main.tex:162-178`) | `promoteWeakLabeling`, `IsWeakSurfaceLabeling.exists_isSurfaceLabeling`, `surfaceLabelingEquivWeakSurfaceLabeling` | `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2`, `ho : IsCombOrientation K o`, plus `hlam : IsWeakSurfaceLabeling K lam` for promotion. | Every weak surface labeling promotes uniquely to a surface labeling, yielding an explicit bijection between surface labelings and weak surface labelings (restricted to edges). | Canonical `IsSurfaceLabeling`, `IsWeakSurfaceLabeling`, `Equiv`. | Follows the exact star-promotion and shared-edge contradiction argument (Figure 4). | FAITHFUL |
| Lemma 1 & non-orientable remark (`main.tex:179-187`) | `ncard_isSurfaceLabeling_eq_three`, `ncard_isWeakSurfaceLabeling_eq_three`, `isWeakSurfaceLabeling_unique_of_not_isCombinatoriallyOrientable` | `hK`, `hdiv`, `ho` (or `hnon : ¬ K.IsCombinatoriallyOrientable` for the remark), and existence of a labeling/weak labeling. | Exactly `3` distinct surface labelings (and `3` weak labelings) on an oriented labelable surface; at most `1` (unique) weak labeling on a non-orientable weakly labelable surface. | Canonical `Set.ncard`, `IsSurfaceLabeling`, `IsWeakSurfaceLabeling`, `IsCombinatoriallyOrientable`. | Uses connectivity of `K.oneSkeleton` and orientation-reversing closed walk for non-orientable uniqueness; non-vacuous on `rp2Div3` and `torusFig1`. | FAITHFUL |
| Definition 4 (`main.tex:191-195`) | `IsPathLabeling`, `IsWeakPathLabeling` | `K`, `o` (for strong), walk `p : K.oneSkeleton.Walk u v`, `lam : Sym2 ι → ZMod 3`. | Labeling (resp. weak labeling) condition holds at every vertex `w ∈ p.support`. | Canonical `SimpleGraph.Walk.support`, `IsOrientedLinkEnum`, `IsLinkCycleEnum`. | Directly models edge labelings on $N(p) = \bigcup_{v \in p} \mathrm{st}(v)$. | FAITHFUL |
| Lemma 2 (`main.tex:197-203`) | `exists_isWeakSurfaceLabeling_iff_forall_closedWalk`, `exists_isSurfaceLabeling_iff_forall_closedWalk` | `hK : K.IsClosedSurfaceTriangulation`, `v₀ : ι` (plus `ho` for oriented version). | `K` admits a weak (resp. strong) surface labeling iff every closed walk based at `v₀` admits a weak (resp. strong) path labeling. | Canonical `ClosedEdgePath`, `exists_closedWalk_covering_all_vertices`. | Constructs a closed walk visiting every vertex using finiteness and connectivity of `K.oneSkeleton`. | FAITHFUL |
| Lemma 3 (`main.tex:205-225`) | `ShiftOrReverse`, `existsUnique_twoCircuit_of_isWeakSurfaceLabeling` | `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2`, `hlam : IsWeakSurfaceLabeling K lam`, triangle `σ ∈ K` with `σ.card = 3`. | Exists a `2`-circuit `c` containing `σ` with `lam s(v_i, v_{i+1}) ≠ 0` for all `i`, unique up to cyclic shift and reversal (`ShiftOrReverse`). | Canonical `IsKCircuit`, `IsWeakSurfaceLabeling`, `ShiftOrReverse`. | Proves exact triangle-gallery closure and reversal uniqueness matching `main.tex` lines 209–225. | FAITHFUL |
| Theorem 4 (`main.tex:231-241`) | `exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling` | `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2`. | `(∃ C, IsKCircuitDecomposition K 2 C) ↔ (∃ lam, IsWeakSurfaceLabeling K lam)`. | Canonical `IsKCircuitDecomposition`, `IsWeakSurfaceLabeling`. | Forward builds `lam` from `[v_i, v_{i+1}]` vs `[v_i, v_{i+2}]` edges; converse partitions triangles via Lemma 3. | FAITHFUL |
| Lemma 4 (`main.tex:249-265`) | `IsPathLabeling.closedWalkAngleMod3_eq_zero`, `IsStripLabeling`, `exists_isStripLabeling_iff_closedWalkAngleMod3_eq_zero`, `closedWalkAngleMod3_torus12HamiltonianLoop`, `not_exists_isPathLabeling_torus12HamiltonianLoop` | `hK`, `hdiv`, `ho`, `p : ClosedEdgePath K v₀`. | Forward: `IsPathLabeling K o p lam → closedWalkAngleMod3 K o p = 0`. Repaired converse: `(∃ L, IsStripLabeling K o p L) ↔ closedWalkAngleMod3 K o p = 0`. Counterexample disproves literal `IsPathLabeling` converse on `torus12`. | Canonical `IsPathLabeling`, `IsStripLabeling`, `closedWalkAngleMod3`. | Literal converse disproved on genuine 3-divisible torus `torus12` via Hamiltonian walk `torus12HamiltonianLoop`; see `## Formalization Notes`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 5 & UCT class (`main.tex:246, 267-275`) | `thetaHom_eq_one_iff_exists_isSurfaceLabeling`, `thetaHom_eq_one_iff_exists_twoCircuitDecomposition`, `thetaSimplicialH1Hom`, `thetaCohomologyClass`, `thetaCohomologyClass_eq_zero_iff_exists_twoCircuitDecomposition` | `hK : K.IsClosedSurfaceTriangulation`, `hdiv : IsDivisibleInDim K 3 2`, `ho : IsCombOrientation K o`, `v₀ : ι` (plus `[LinearOrder ι]`, `ι : Type` for singular cohomology). | `thetaHom = 1 ↔ (∃ lam, IsSurfaceLabeling K o lam) ↔ (∃ C, IsKCircuitDecomposition K 2 C)` and `thetaCohomologyClass = 0 ↔ (∃ C, IsKCircuitDecomposition K 2 C)`. | Canonical `orderedSimplicialHomologyIsoSingularHomology`, `TopCat.singularKronecker_bijective_of_projective_homology_lt`, `TopCat.singularCohomology`. | Proved directly by parallel transport without relying on the broken converse of Lemma 4; non-vanishing witnessed by `thetaCohomologyClass_torus12_ne_zero`. | FAITHFUL |
| Corollary 1 (`main.tex:279-284`) | `exists_twoCircuitDecomposition_of_isSphereTriangulation`, `exists_isWeakSurfaceLabeling_of_isSphereTriangulation`, `thetaCohomologyClass_eq_zero_of_isSphereTriangulation` | `hS : K.IsSphereTriangulation`, `hdiv : IsDivisibleInDim K 3 2` (plus `ho`, `v₀`, `[LinearOrder ι]` for cohomology vanishing). | Every 3-divisible combinatorial 2-sphere admits a 2-circuit decomposition (and weak labeling, with `thetaCohomologyClass = 0`). | Canonical `IsSphereTriangulation`, `IsGeneratedByCornerSplits`, `sphereTetrahedron`. | Combinatorial simple connectivity of arbitrary 2-spheres proved from `IsGeneratedByCornerSplits`; witnessed on `sphereTetrahedron`. | FAITHFUL |
| Lemma 5 (`main.tex:290-300`) | `orientableDoubleCover`, `sheetSwapAut`, `isDoubleCover_projRealizationMap`, `IsWeakEdgeLabeling.comp_simplicialAut`, `IsWeakEdgeLabeling.comp_sheetSwapAut`, `deckWeakLabelingMulAction` | Closed surface triangulation `hK`, deck automorphism `d` (in particular `sheetSwapAut K` generating $\mathbb{Z}_2$). | Pulling back a weak labeling along a deck transformation yields a weak labeling, giving a $\mathbb{Z}_2$-action (`MulAction (Multiplicative (ZMod 2))`) on weak labelings of `orientableDoubleCover K`. | Canonical `IsDoubleCover`, `SimplicialEquiv`, `MulAction`. | Also proves topological double-cover property `isDoubleCover_projRealizationMap` and $\chi(\tilde K) = 2\chi(K)$. | FAITHFUL |
| Theorem 6 (`main.tex:302-313`) | `exists_isWeakEdgeLabeling_iff_orientableDoubleCover`, `exists_twoCircuitDecomposition_iff_orientableDoubleCover` | `hK : K.IsClosedSurfaceTriangulation`, `hnon : ¬ K.IsCombinatoriallyOrientable`, `hdiv : IsDivisibleInDim K 3 2`. | `K` admits a 2-circuit decomposition iff `orientableDoubleCover K` admits a 2-circuit decomposition. | Canonical `orientableDoubleCover`, `IsKCircuitDecomposition`, `IsWeakSurfaceLabeling`. | Uses parity fixed point of $\mathbb{Z}_2$ acting on the 3 weak labelings of `orientableDoubleCover K` (Lemma 1 + Lemma 5) and descends along stars. | FAITHFUL |
| Corollary 2 (`main.tex:325-330`) | `exists_twoCircuitDecomposition_of_isProjectivePlaneTriangulation`, `exists_isWeakSurfaceLabeling_of_isProjectivePlaneTriangulation`, `exists_twoCircuitDecomposition_rp2Div3` | `hP : K.IsProjectivePlaneTriangulation`, `hdiv : IsDivisibleInDim K 3 2`. | Every 3-divisible combinatorial projective plane admits a 2-circuit decomposition. | Canonical `IsProjectivePlaneTriangulation`, `IsSphereTriangulation`, `orientableDoubleCover`. | Combines `isSphereTriangulation_and_divisible_orientableDoubleCover`, Corollary 1, and Theorem 6; jointly witnessed on 11-vertex `rp2Div3`. | FAITHFUL |
