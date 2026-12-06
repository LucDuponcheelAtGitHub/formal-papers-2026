module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Orientation.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Cellular Loop Homology, Orientation Freedom, and Spanning-Tree Cycle Bases for Frame Graphs

This module formalizes the cellular 1-homology of structural frame multigraphs in Lean with
standard axioms, following Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D
Frames. Part 2: Homology of loops* (`arXiv:2603.12093`).

Given an arbitrary multigraph `G : Graph V E` equipped with a bar orientation `o : G.Orientation`
and a coefficient ring `R` (specializing to `R = ℤ` for the free abelian node and bar chain groups
$C_0, C_1$ and extending cleanly to `R = ℝ` and tensor products for 4D stress/wrench duality), we
develop:

1. **Node and bar chain groups and the cellular boundary operator**: `nodeChainGroup G R`,
   `edgeChainGroup G R`, `integralNodeChains G`, `integralEdgeChains G`, and the `R`-linear
   boundary operator `frameBoundary o R : (G.edgeSet →₀ R) →ₗ[R] (G.vertexSet →₀ R)` sending each
   oriented bar `e` to `head(e) - tail(e)`, together with vertex-wise evaluation, conservation of
   total vertex weight, subgraph naturality, and oriented walk chains `walkChain`.
2. **Loop cycle spaces and orientation freedom**: the cycle submodule
   `loopCycleSubmodule o R := LinearMap.ker (frameBoundary o R)` (`integralLoopCycles o` over `ℤ`),
   freeness over `ℤ` and arbitrary rings, and the canonical sign-flipping equivalences
   `reorientChainEquiv o₁ o₂ R` and `reorientCycleEquiv o₁ o₂ R` proving that bar orientations may
   be chosen freely without changing boundary equilibrium or the isomorphism class of the cycle
   space.
3. **Forest acyclicity, spanning forests/trees, chords, and the fundamental loop basis**:
   injectivity of `frameBoundary` on forests over any ring (and exact characterization
   `loopCycleSubmodule o R = ⊥ ↔ G.IsForest` over nontrivial rings), bijectivity of non-tree chord
   restriction `chordRestrict`, the fundamental cycle basis `fundamentalLoopBasis` and
   `fundamentalLoop`, its uniqueness characterization by chord coordinates, unimodularity of
   integral fundamental loop coefficients in `{-1, 0, 1}`, tree-bar superposition formulas, and
   scalar-extension compatibility `R ⊗[ℤ] loopCycleSubmodule o ℤ ≃ₗ[R] loopCycleSubmodule o R`.
4. **Balanced node chains and static determinacy of trees**: exact characterization
   `LinearMap.range (frameBoundary o R) = zeroSumNodeChains G R` on connected multigraphs, and the
   canonical `R`-linear isomorphism `frameBoundaryTreeEquiv` between bar chains on a tree and
   zero-sum node chains (`existsUnique_frameBoundary_eq_of_isTree`).
5. **Tree-bar and cycle-rank counting rules**: `E(T).ncard = V(G).ncard - 1` for spanning trees,
   `Nat.card {e : G.edgeSet // e.1 ∉ E(T)} = G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard`
   (`natCard_chordEdge_eq_cyclomaticNumber`, with non-truncation guards), and
   `Module.finrank R (loopCycleSubmodule o R)` formulas for general multigraphs and
   `Graph.ofSimpleGraph H`.

Cut-face sign conventions and concrete 3D frame benchmarks are developed in the companion module
`Papers.arxiv_2603_12093.CutsAndBenchmark`.

## Main declarations

* `Papers.arxiv_2603_12093.nodeChainGroup`, `Papers.arxiv_2603_12093.edgeChainGroup`,
  `Papers.arxiv_2603_12093.integralNodeChains`, `Papers.arxiv_2603_12093.integralEdgeChains`
* `Papers.arxiv_2603_12093.frameBoundary`, `Papers.arxiv_2603_12093.stepChain`,
  `Papers.arxiv_2603_12093.walkChain`
* `Papers.arxiv_2603_12093.loopCycleSubmodule`, `Papers.arxiv_2603_12093.integralLoopCycles`,
  `Papers.arxiv_2603_12093.reorientChainEquiv`, `Papers.arxiv_2603_12093.reorientCycleEquiv`
* `Papers.arxiv_2603_12093.frameBoundary_injective_of_isForest`,
  `Papers.arxiv_2603_12093.loopCycleSubmodule_eq_bot_iff_isForest`
* `Papers.arxiv_2603_12093.chordEdgeSet`, `Papers.arxiv_2603_12093.chordRestrict`,
  `Papers.arxiv_2603_12093.chordCycleEquiv`, `Papers.arxiv_2603_12093.fundamentalLoop`,
  `Papers.arxiv_2603_12093.fundamentalLoopBasis`,
  `Papers.arxiv_2603_12093.loopCycleBaseChangeEquiv`
* `Papers.arxiv_2603_12093.nodeAugmentation`, `Papers.arxiv_2603_12093.zeroSumNodeChains`,
  `Papers.arxiv_2603_12093.range_frameBoundary_eq_zeroSumNodeChains_of_connected`,
  `Papers.arxiv_2603_12093.frameBoundaryTreeEquiv`,
  `Papers.arxiv_2603_12093.existsUnique_frameBoundary_eq_of_isTree`

## Source correspondence

Source file: `main.tex`:

* §2 (lines 74–100, Eqs. (1)–(2)): `nodeChainGroup`, `integralNodeChains`, `edgeChainGroup`,
  `integralEdgeChains`, `edgeChain_add_sub_right_comm`, `frameBoundary`, `frameBoundary_single`,
  `sum_frameBoundary_eq_zero`.
* §2 (lines 74, 101–103): `loopCycleSubmodule`, `integralLoopCycles`, `walkChain`,
  `reorientChainEquiv`, `frameBoundary_reorientChainEquiv`, `reorientCycleEquiv`.
* §2 (lines 103–107) and §2.1 (lines 134–141): `frameBoundary_injective_of_isForest`,
  `chordRestrict`, `chordCycleEquiv`, `fundamentalLoop`, `fundamentalLoop_mem_iff_unique`,
  `fundamentalLoopBasis`, `cycle_apply_eq_sum_chords`, `fundamentalLoop_coeff_mem_neg_one_zero_one`,
  `finrank_loopCycleSubmodule_eq_of_connected`.
* §2.2 (lines 158–161): `zeroSumNodeChains`,
  `range_frameBoundary_eq_zeroSumNodeChains_of_connected`, `frameBoundaryTreeEquiv`,
  `existsUnique_frameBoundary_eq_of_isTree`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph TensorProduct

namespace Papers.arxiv_2603_12093

/-! ### 1. Node and Bar Chain Groups and the Cellular Boundary Operator -/

section ChainsAndBoundary

variable {V E : Type*}

/-- Finitely supported node chains on a frame multigraph `G` with coefficients in `R`. -/
abbrev nodeChainGroup (G : Graph V E) (R : Type*) [Zero R] : Type _ := G.vertexSet →₀ R

/-- The free abelian group $C_0$ of integer linear combinations of the nodes of `G`. -/
abbrev integralNodeChains (G : Graph V E) : Type _ := nodeChainGroup G ℤ

/-- Finitely supported bar (edge) chains on a frame multigraph `G` with coefficients in `R`. -/
abbrev edgeChainGroup (G : Graph V E) (R : Type*) [Zero R] : Type _ := G.edgeSet →₀ R

/-- The free abelian group $C_1$ of integer linear combinations of the oriented bars of `G`. -/
abbrev integralEdgeChains (G : Graph V E) : Type _ := edgeChainGroup G ℤ

/-- The basis generator in `nodeChainGroup G R` corresponding to a single node `v ∈ V(G)`. -/
noncomputable def nodeGenerator {G : Graph V E} (R : Type*) [Zero R] [One R]
    (v : G.vertexSet) : nodeChainGroup G R := Finsupp.single v 1

/-- Unfolding identity for `nodeGenerator`. -/
@[simp, grind =]
theorem nodeGenerator_def {G : Graph V E} (R : Type*) [Zero R] [One R] (v : G.vertexSet) :
    nodeGenerator R v = Finsupp.single v (1 : R) := by rw [nodeGenerator]

/-- The basis generator in `edgeChainGroup G R` corresponding to a single bar `e ∈ E(G)`. -/
noncomputable def edgeGenerator {G : Graph V E} (R : Type*) [Zero R] [One R]
    (e : G.edgeSet) : edgeChainGroup G R := Finsupp.single e 1

/-- Unfolding identity for `edgeGenerator`. -/
@[simp, grind =]
theorem edgeGenerator_def {G : Graph V E} (R : Type*) [Zero R] [One R] (e : G.edgeSet) :
    edgeGenerator R e = Finsupp.single e (1 : R) := by rw [edgeGenerator]

/-- Addition in the node chain group is commutative, independent of vertex listing order. -/
theorem nodeChain_add_comm {G : Graph V E} {R : Type*} [AddCommMonoid R]
    (x y : nodeChainGroup G R) : x + y = y + x := add_comm x y

/-- Addition and subtraction in the bar chain group commute across terms (`a + b - d = a - d + b`),
even when component bars do not share endpoints. -/
theorem edgeChain_add_sub_right_comm {G : Graph V E} {R : Type*} [AddCommGroup R]
    (a b d : edgeChainGroup G R) : a + b - d = a - d + b := by abel

/-- Reordering `a + b - d - f + b + c` collects repeated traversals into `a + 2 • b + c - d - f`. -/
theorem edgeChain_walk_reordering {G : Graph V E} {R : Type*} [AddCommGroup R]
    (a b c d f : edgeChainGroup G R) :
    a + b - d - f + b + c = a + 2 • b + c - d - f := by rw [two_nsmul]; abel

/-- The cellular 1-boundary `R`-linear operator `∂ : C₁(G; R) →ₗ[R] C₀(G; R)` associated with an
orientation `o : G.Orientation`, sending each bar `e` to `head(e) - tail(e)`. -/
noncomputable def frameBoundary {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    (G.edgeSet →₀ R) →ₗ[R] (G.vertexSet →₀ R) :=
  Finsupp.linearCombination R
    (fun e : G.edgeSet ↦ Finsupp.single (o.head e) (1 : R) - Finsupp.single (o.tail e) (1 : R))

/-- Unfolding characterization of `frameBoundary`. -/
theorem frameBoundary_def {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    frameBoundary o R = Finsupp.linearCombination R (fun e : G.edgeSet ↦
      Finsupp.single (o.head e) (1 : R) - Finsupp.single (o.tail e) (1 : R)) := by
  rw [frameBoundary]

/-- Action of `frameBoundary` on a scaled bar generator `Finsupp.single e c`. -/
@[simp, grind =]
theorem frameBoundary_single {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (e : G.edgeSet) (c : R) :
    frameBoundary o R (Finsupp.single e c) =
      Finsupp.single (o.head e) c - Finsupp.single (o.tail e) c := by
  simp [frameBoundary, smul_sub]

/-- Action of `frameBoundary` on a unit bar generator `Finsupp.single e 1`. -/
theorem frameBoundary_single_one {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (e : G.edgeSet) :
    frameBoundary o R (Finsupp.single e 1) =
      Finsupp.single (o.head e) 1 - Finsupp.single (o.tail e) 1 :=
  frameBoundary_single o R e 1

/-- A self-loop bar (`o.tail e = o.head e`) has zero cellular boundary. -/
theorem frameBoundary_eq_zero_of_isLoop {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {e : G.edgeSet} (hloop : o.tail e = o.head e) (c : R) :
    frameBoundary o R (Finsupp.single e c) = 0 := by rw [frameBoundary_single, hloop, sub_self]

/-- Over a nontrivial ring `R`, a unit bar generator has zero boundary iff the bar is a loop. -/
theorem frameBoundary_single_one_eq_zero_iff {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] [Nontrivial R] (e : G.edgeSet) :
    frameBoundary o R (Finsupp.single e 1) = 0 ↔ o.tail e = o.head e := by
  rw [frameBoundary_single_one, sub_eq_zero,
    Finsupp.single_left_inj (one_ne_zero : (1 : R) ≠ 0), eq_comm]

/-- Vertex-wise evaluation of `frameBoundary` as a `Finsupp.sum` over the support of `c`. -/
theorem frameBoundary_apply_sum {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ R) (v : G.vertexSet) :
    frameBoundary o R c v =
      c.sum (fun e r ↦ (Finsupp.single (o.head e) r - Finsupp.single (o.tail e) r) v) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, h₁, h₂, ← Finsupp.sum_add_index']
    · intro e; simp
    · intro e r₁ r₂; simp [Finsupp.single_add, sub_add_sub_comm]
  | single e r => simp [frameBoundary_single]

/-- Vertex-wise evaluation of `frameBoundary`: net incoming minus outgoing bar weights at `v`. -/
theorem frameBoundary_apply {G : Graph V E} [DecidableEq G.vertexSet] (o : G.Orientation)
    (R : Type*) [Ring R] (c : G.edgeSet →₀ R) (v : G.vertexSet) :
    frameBoundary o R c v =
      ∑ e ∈ c.support with o.head e = v, c e - ∑ e ∈ c.support with o.tail e = v, c e := by
  rw [frameBoundary_apply_sum, Finsupp.sum]
  simp [Finsupp.sub_apply, Finset.sum_sub_distrib, Finsupp.single_apply, Finset.sum_filter]

/-- Conservation of total vertex weight: the sum of all node coefficients of `frameBoundary` is
zero. -/
@[simp]
theorem sum_frameBoundary_eq_zero {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ R) : (frameBoundary o R c).sum (fun _ r ↦ r) = 0 := by
  classical
  let aug : (G.vertexSet →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun _ ↦ (1 : R))
  suffices h : aug (frameBoundary o R c) = 0 by simpa [aug, Finsupp.linearCombination_apply] using h
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single e r => simp [aug, frameBoundary_single]

/-- Reversing the orientation of every bar negates `frameBoundary`. -/
@[simp]
theorem frameBoundary_reverse {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    frameBoundary o.reverse R = -frameBoundary o R := by
  apply Finsupp.lhom_ext; intro e r; simp [frameBoundary_single, neg_sub]

/-- Pushing an edge chain forward from a subgraph `H ≤ G` commutes with `frameBoundary`. -/
theorem frameBoundary_mapDomain_inclusion {G H : Graph V E} (o : G.Orientation) (hHG : H ≤ G)
    (R : Type*) [Ring R] (c : H.edgeSet →₀ R) :
    frameBoundary o R (Finsupp.mapDomain (Set.inclusion hHG.edgeSet_mono) c) =
      Finsupp.mapDomain (Set.inclusion hHG.vertexSet_mono)
        (frameBoundary (o.restrict hHG) R c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [Finsupp.mapDomain_add, map_add, h₁, h₂]
  | single e r =>
    have hhead : Set.inclusion hHG.vertexSet_mono ((o.restrict hHG).head e) =
        o.head (Set.inclusion hHG.edgeSet_mono e) := Subtype.ext (o.coe_restrict_head hHG e)
    have htail : Set.inclusion hHG.vertexSet_mono ((o.restrict hHG).tail e) =
        o.tail (Set.inclusion hHG.edgeSet_mono e) := Subtype.ext (o.coe_restrict_tail hHG e)
    simp [Finsupp.mapDomain_single, Finsupp.mapDomain_sub, frameBoundary_single, hhead, htail]

/-- Casting integer bar-chain coefficients into any ring `R` commutes with `frameBoundary`. -/
theorem frameBoundary_mapRange_intCast {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ ℤ) :
    frameBoundary o R (c.mapRange (Int.cast : ℤ → R) Int.cast_zero) =
      (frameBoundary o ℤ c).mapRange (Int.cast : ℤ → R) Int.cast_zero := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [Finsupp.mapRange_add (fun x y ↦ Int.cast_add x y), map_add, h₁, h₂,
      map_add, Finsupp.mapRange_add (fun x y ↦ Int.cast_add x y)]
  | single e n =>
    ext v; simp [frameBoundary_single, Finsupp.mapRange_single, Finsupp.single_apply, Int.cast_sub]

end ChainsAndBoundary

/-! ### 2. Oriented Walk Chains and Telescoping Boundaries -/

section WalkChains

variable {V E : Type*}

/-- Signed single-bar chain for traversing a link `h : G.IsLink e x y` from `x` to `y` relative to
`o`: `+single e 1` if `o` directs `e` from `x` to `y`, and `-single e 1` otherwise. -/
noncomputable def stepChain {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {e : E} {x y : V} (h : G.IsLink e x y) : G.edgeSet →₀ R := by
  classical
  exact if (o.tail ⟨e, h.edge_mem⟩).1 = x ∧ (o.head ⟨e, h.edge_mem⟩).1 = y then
    Finsupp.single ⟨e, h.edge_mem⟩ 1 else -Finsupp.single ⟨e, h.edge_mem⟩ 1

/-- Positive single-bar evaluation of `stepChain` when `o` directs `e` from `x` to `y`. -/
theorem stepChain_of_tail_eq_and_head_eq {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {e : E} {x y : V} (h : G.IsLink e x y)
    (ht : (o.tail ⟨e, h.edge_mem⟩).1 = x) (hh : (o.head ⟨e, h.edge_mem⟩).1 = y) :
    stepChain o R h = Finsupp.single ⟨e, h.edge_mem⟩ 1 := by
  classical
  unfold stepChain; simp [ht, hh]

/-- Negative single-bar evaluation of `stepChain` when `o` does not direct `e` from `x` to `y`. -/
theorem stepChain_of_not_tail_eq_and_head_eq {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] {e : E} {x y : V} (h : G.IsLink e x y)
    (hnot : ¬ ((o.tail ⟨e, h.edge_mem⟩).1 = x ∧ (o.head ⟨e, h.edge_mem⟩).1 = y)) :
    stepChain o R h = -Finsupp.single ⟨e, h.edge_mem⟩ 1 := by
  classical
  unfold stepChain; simp [hnot]

/-- The boundary of `stepChain o R h` for `h : G.IsLink e x y` is `single y 1 - single x 1`. -/
@[simp]
theorem frameBoundary_stepChain {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {e : E} {x y : V} (h : G.IsLink e x y) :
    frameBoundary o R (stepChain o R h) =
      Finsupp.single ⟨y, h.right_mem⟩ 1 - Finsupp.single ⟨x, h.left_mem⟩ 1 := by
  classical
  let e' : G.edgeSet := ⟨e, h.edge_mem⟩
  unfold stepChain; split_ifs with hdir
  · have htail : o.tail e' = ⟨x, h.left_mem⟩ := Subtype.ext hdir.1
    have hhead : o.head e' = ⟨y, h.right_mem⟩ := Subtype.ext hdir.2
    simp [e', htail, hhead]
  · obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := (o.isLink e').eq_and_eq_or_eq_and_eq h
    · exact (hdir ⟨hx, hy⟩).elim
    · have htail : o.tail e' = ⟨y, h.right_mem⟩ := Subtype.ext hx
      have hhead : o.head e' = ⟨x, h.left_mem⟩ := Subtype.ext hy
      simp [e', htail, hhead, neg_sub]

/-- Every edge in the support of `stepChain o R h` equals `⟨e, h.edge_mem⟩`. -/
theorem mem_support_stepChain_imp {G : Graph V E} {o : G.Orientation} {R : Type*} [Ring R]
    {e : E} {x y : V} {h : G.IsLink e x y} {f : G.edgeSet}
    (hf : f ∈ (stepChain o R h).support) : f = ⟨e, h.edge_mem⟩ := by
  classical
  unfold stepChain at hf; split_ifs at hf <;>
  · rw [Finsupp.mem_support_iff] at hf; by_contra hne; simp [Finsupp.single_eq_of_ne hne] at hf

/-- Evaluation of `stepChain o R h` at its own bar gives `1` or `-1`. -/
theorem stepChain_apply_self_eq_one_or_neg_one {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] {e : E} {x y : V} (h : G.IsLink e x y) :
    stepChain o R h ⟨e, h.edge_mem⟩ = 1 ∨ stepChain o R h ⟨e, h.edge_mem⟩ = -1 := by
  classical
  unfold stepChain; split_ifs
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- Evaluation of `stepChain o R h` at any distinct bar vanishes. -/
theorem stepChain_apply_of_ne {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {e : E} {x y : V} (h : G.IsLink e x y) {f : G.edgeSet} (hf : f.1 ≠ e) :
    stepChain o R h f = 0 := by
  have hne : f ≠ ⟨e, h.edge_mem⟩ := fun heq ↦ hf (congrArg Subtype.val heq)
  classical
  unfold stepChain; split_ifs <;> simp [Finsupp.single_eq_of_ne hne]

/-- Signed 1-chain in `G.edgeSet →₀ R` accumulated by traversing a multigraph walk `p`. -/
noncomputable def walkChain {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    ∀ {x y : V}, G.Walk x y → (G.edgeSet →₀ R)
  | _, _, .nil => 0
  | _, _, .cons _ h p => stepChain o R h + walkChain o R p

@[simp]
theorem walkChain_nil {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] (x : V) :
    walkChain o R (Graph.Walk.nil : G.Walk x x) = 0 := by simp [walkChain]

@[simp]
theorem walkChain_cons {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {x y z : V} (e : E) (h : G.IsLink e x y) (p : G.Walk y z) :
    walkChain o R (.cons e h p) = stepChain o R h + walkChain o R p := by simp [walkChain]

/-- Concatenating two walks adds their signed bar chains. -/
@[simp]
theorem walkChain_append {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    walkChain o R (p.append q) = walkChain o R p + walkChain o R q := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih, add_assoc]

/-- Telescoping boundary formula: for `p : G.Walk x y` with `x, y ∈ V(G)`, the boundary of
`walkChain o R p` is `single y 1 - single x 1`. -/
theorem frameBoundary_walkChain {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {x y : V} (p : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    frameBoundary o R (walkChain o R p) =
      Finsupp.single ⟨y, hy⟩ 1 - Finsupp.single ⟨x, hx⟩ 1 := by
  induction p with
  | @nil u => simp
  | @cons u v w e h p ih =>
    rw [walkChain_cons, map_add, frameBoundary_stepChain, ih h.right_mem hy]
    have hu : (⟨u, h.left_mem⟩ : G.vertexSet) = ⟨u, hx⟩ := rfl
    rw [hu]; abel

/-- Every closed walk `p : G.Walk x x` has zero cellular boundary. -/
@[simp]
theorem frameBoundary_walkChain_closed {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {x : V} (p : G.Walk x x) : frameBoundary o R (walkChain o R p) = 0 := by
  cases p with
  | nil => simp
  | cons e h p => rw [frameBoundary_walkChain o R (.cons e h p) h.left_mem h.left_mem, sub_self]

/-- Every bar in the support of `walkChain o R p` is traversed in `p.edges`. -/
theorem mem_edges_of_mem_support_walkChain {G : Graph V E} {o : G.Orientation} {R : Type*} [Ring R]
    {x y : V} {p : G.Walk x y} {f : G.edgeSet} (hf : f ∈ (walkChain o R p).support) :
    f.1 ∈ p.edges := by
  classical
  induction p with
  | nil => simp at hf
  | cons e h p ih =>
    rw [walkChain_cons] at hf
    rcases Finset.mem_union.mp (Finsupp.support_add hf) with hstep | hrest
    · simp [mem_support_stepChain_imp hstep]
    · simp [ih hrest]

/-- If a bar `f` does not appear in `p.edges`, its coefficient in `walkChain o R p` is `0`. -/
theorem walkChain_apply_eq_zero_of_notMem_edges {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] {x y : V} (p : G.Walk x y) {f : G.edgeSet} (hf : f.1 ∉ p.edges) :
    walkChain o R p f = 0 := by
  by_contra hne; exact hf (mem_edges_of_mem_support_walkChain (Finsupp.mem_support_iff.mpr hne))

/-- Along a trail (`p.IsTrail`), every bar coefficient of `walkChain o ℤ p` lies in `{-1, 0, 1}`. -/
theorem walkChain_coeff_mem_of_isTrail {G : Graph V E} (o : G.Orientation) {x y : V}
    {p : G.Walk x y} (hp : p.IsTrail) (f : G.edgeSet) :
    walkChain o ℤ p f ∈ ({-1, 0, 1} : Set ℤ) := by
  induction p with
  | nil => simp
  | cons e h p ih =>
    obtain ⟨hp', henot⟩ := (Graph.Walk.isTrail_cons e h p).mp hp
    rw [walkChain_cons, Finsupp.add_apply]
    by_cases hfe : f.1 = e
    · have hf_eq : f = ⟨e, h.edge_mem⟩ := Subtype.ext hfe
      rw [walkChain_apply_eq_zero_of_notMem_edges o ℤ p (hfe ▸ henot), add_zero, hf_eq]
      rcases stepChain_apply_self_eq_one_or_neg_one o ℤ h with h1 | hm1
      · simp [h1]
      · simp [hm1]
    · rw [stepChain_apply_of_ne o ℤ h hfe, zero_add]; exact ih hp'

end WalkChains

/-! ### 3. Loop Cycle Submodule and Orientation Freedom -/

section CyclesAndOrientationFreedom

variable {V E : Type*}

/-- The submodule of 1-cycles (structural loops) `ker ∂ ⊆ C₁(G; R)`. -/
noncomputable def loopCycleSubmodule {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    Submodule R (G.edgeSet →₀ R) := LinearMap.ker (frameBoundary o R)

/-- The free abelian group `ker(∂ : C₁ → C₀)` of integral structural loops. -/
noncomputable abbrev integralLoopCycles {G : Graph V E} (o : G.Orientation) :
    Submodule ℤ (G.edgeSet →₀ ℤ) := loopCycleSubmodule o ℤ

/-- Unfolding characterization of `loopCycleSubmodule`. -/
theorem loopCycleSubmodule_def {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    loopCycleSubmodule o R = LinearMap.ker (frameBoundary o R) := by rw [loopCycleSubmodule]

/-- Membership in `loopCycleSubmodule o R` holds iff `frameBoundary o R c = 0`. -/
@[simp, grind =]
theorem mem_loopCycleSubmodule_iff {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ R) : c ∈ loopCycleSubmodule o R ↔ frameBoundary o R c = 0 := by
  rw [loopCycleSubmodule, LinearMap.mem_ker]

/-- Every closed walk defines a cycle in `loopCycleSubmodule o R`. -/
theorem walkChain_mem_loopCycleSubmodule {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {x : V} (p : G.Walk x x) : walkChain o R p ∈ loopCycleSubmodule o R := by
  rw [mem_loopCycleSubmodule_iff]; exact frameBoundary_walkChain_closed o R p

/-- Relative bar-orientation sign between `o₁, o₂ : G.Orientation` on bar `e`. -/
noncomputable def reorientSign {G : Graph V E} (o₁ o₂ : G.Orientation) (e : G.edgeSet) : ℤˣ := by
  classical
  exact if o₁.tail e = o₂.tail e ∧ o₁.head e = o₂.head e then 1 else -1

@[simp]
theorem reorientSign_refl {G : Graph V E} (o : G.Orientation) (e : G.edgeSet) :
    reorientSign o o e = 1 := by simp [reorientSign]

theorem reorientSign_symm {G : Graph V E} (o₁ o₂ : G.Orientation) (e : G.edgeSet) :
    reorientSign o₂ o₁ e = reorientSign o₁ o₂ e := by
  classical
  simp only [reorientSign]; congr 1
  exact propext ⟨fun ⟨ht, hh⟩ ↦ ⟨ht.symm, hh.symm⟩, fun ⟨ht, hh⟩ ↦ ⟨ht.symm, hh.symm⟩⟩

/-- Multiplicative cocycle law for relative orientation signs across `o₁, o₂, o₃`. -/
@[simp]
theorem reorientSign_mul {G : Graph V E} (o₁ o₂ o₃ : G.Orientation) (e : G.edgeSet) :
    reorientSign o₁ o₂ e * reorientSign o₂ o₃ e = reorientSign o₁ o₃ e := by
  classical
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht12, hh12⟩ | ⟨ht12, hh12⟩
  · have h12 : reorientSign o₁ o₂ e = 1 := by simp [reorientSign, ht12, hh12]
    have h23 : reorientSign o₂ o₃ e = reorientSign o₁ o₃ e := by simp [reorientSign, ht12, hh12]
    rw [h12, one_mul, h23]
  · rcases o₂.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₃ e with ⟨ht23, hh23⟩ | ⟨ht23, hh23⟩
    · have h23 : reorientSign o₂ o₃ e = 1 := by simp [reorientSign, ht23, hh23]
      have h12 : reorientSign o₁ o₂ e = reorientSign o₁ o₃ e := by simp [reorientSign, ht23, hh23]
      rw [h23, mul_one, h12]
    · by_cases hloop : o₁.tail e = o₁.head e
      · have h2 : o₂.tail e = o₂.head e := by rw [← hh12, ← ht12, hloop]
        have h12 : o₁.tail e = o₂.tail e ∧ o₁.head e = o₂.head e :=
          ⟨ht12.trans h2.symm, hh12.trans h2⟩
        have h23 : o₂.tail e = o₃.tail e ∧ o₂.head e = o₃.head e :=
          ⟨h2.trans hh23, h2.symm.trans ht23⟩
        have h13 : o₁.tail e = o₃.tail e ∧ o₁.head e = o₃.head e :=
          ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩
        have s12 : reorientSign o₁ o₂ e = 1 := by simp [reorientSign, h12.1, h12.2]
        have s23 : reorientSign o₂ o₃ e = 1 := by simp [reorientSign, h23.1, h23.2]
        have s13 : reorientSign o₁ o₃ e = 1 := by simp [reorientSign, h13.1, h13.2]
        rw [s12, s23, s13, mul_one]
      · have hn12 : ¬ (o₁.tail e = o₂.tail e ∧ o₁.head e = o₂.head e) := by
          rintro ⟨h, _⟩; exact hloop (h.trans hh12.symm)
        have hn23 : ¬ (o₂.tail e = o₃.tail e ∧ o₂.head e = o₃.head e) := by
          rintro ⟨h, _⟩; exact hloop (ht12.trans (hh23.trans (h.symm.trans hh12.symm)))
        have h13 : o₁.tail e = o₃.tail e ∧ o₁.head e = o₃.head e :=
          ⟨ht12.trans hh23, hh12.trans ht23⟩
        have s12 : reorientSign o₁ o₂ e = -1 := by simp [reorientSign, hn12]
        have s23 : reorientSign o₂ o₃ e = -1 := by simp [reorientSign, hn23]
        have s13 : reorientSign o₁ o₃ e = 1 := by simp [reorientSign, h13.1, h13.2]
        rw [s12, s23, s13]; decide

private noncomputable def reorientChainMap {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*)
    [Ring R] : (G.edgeSet →₀ R) →ₗ[R] (G.edgeSet →₀ R) :=
  Finsupp.linearCombination R
    (fun e : G.edgeSet ↦ (reorientSign o₁ o₂ e : ℤ) • Finsupp.single e (1 : R))

private theorem reorientChainMap_single {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*)
    [Ring R] (e : G.edgeSet) (r : R) :
    reorientChainMap o₁ o₂ R (Finsupp.single e r) =
      (reorientSign o₁ o₂ e : ℤ) • Finsupp.single e r := by
  rcases Int.units_eq_one_or (reorientSign o₁ o₂ e) with h | h <;> simp [reorientChainMap, h]

private theorem reorientChainMap_comp {G : Graph V E} (o₁ o₂ o₃ : G.Orientation) (R : Type*)
    [Ring R] :
    (reorientChainMap o₂ o₃ R).comp (reorientChainMap o₁ o₂ R) = reorientChainMap o₁ o₃ R := by
  apply Finsupp.lhom_ext; intro e r
  rw [LinearMap.comp_apply, reorientChainMap_single, map_zsmul, reorientChainMap_single, smul_smul]
  have hmul : ((reorientSign o₁ o₂ e : ℤ) * (reorientSign o₂ o₃ e : ℤ)) =
      ((reorientSign o₁ o₃ e : ℤˣ) : ℤ) := by rw [← Units.val_mul, reorientSign_mul]
  rw [hmul, reorientChainMap_single]

/-- **Orientation freedom on bar chains**: canonical `R`-linear automorphism flipping bar signs
where `o₁` and `o₂` differ. -/
noncomputable def reorientChainEquiv {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*)
    [Ring R] : (G.edgeSet →₀ R) ≃ₗ[R] (G.edgeSet →₀ R) :=
  LinearEquiv.ofLinearMap (reorientChainMap o₁ o₂ R) (reorientChainMap o₂ o₁ R)
    (by
      rw [reorientChainMap_comp]; apply Finsupp.lhom_ext; intro e r
      simp [reorientChainMap_single])
    (by
      rw [reorientChainMap_comp]; apply Finsupp.lhom_ext; intro e r
      simp [reorientChainMap_single])

/-- Action of `reorientChainEquiv` on a single bar chain `Finsupp.single e r`. -/
@[simp, grind =]
theorem reorientChainEquiv_single {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*) [Ring R]
    (e : G.edgeSet) (r : R) :
    reorientChainEquiv o₁ o₂ R (Finsupp.single e r) =
      (reorientSign o₁ o₂ e : ℤ) • Finsupp.single e r :=
  reorientChainMap_single o₁ o₂ R e r

/-- Pointwise evaluation of `reorientChainEquiv` on bar `e`. -/
@[simp]
theorem reorientChainEquiv_apply {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ R) (e : G.edgeSet) :
    reorientChainEquiv o₁ o₂ R c e = (reorientSign o₁ o₂ e : ℤ) • c e := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
  | single f r =>
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hfe)]

@[simp]
theorem reorientChainEquiv_refl {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    reorientChainEquiv o o R = LinearEquiv.refl R (G.edgeSet →₀ R) := by ext c e; simp

@[simp]
theorem reorientChainEquiv_symm {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*) [Ring R] :
    (reorientChainEquiv o₁ o₂ R).symm = reorientChainEquiv o₂ o₁ R := by
  apply LinearEquiv.toLinearMap_injective; rfl

@[simp]
theorem reorientChainEquiv_trans {G : Graph V E} (o₁ o₂ o₃ : G.Orientation) (R : Type*) [Ring R] :
    (reorientChainEquiv o₁ o₂ R).trans (reorientChainEquiv o₂ o₃ R) =
      reorientChainEquiv o₁ o₃ R := by
  apply LinearEquiv.toLinearMap_injective; exact reorientChainMap_comp o₁ o₂ o₃ R

/-- **Exact boundary commutation under reorientation**: `frameBoundary` is invariant under
simultaneously reorienting bars and applying `reorientChainEquiv`. -/
@[simp]
theorem frameBoundary_reorientChainEquiv {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*)
    [Ring R] (c : G.edgeSet →₀ R) :
    frameBoundary o₂ R (reorientChainEquiv o₁ o₂ R c) = frameBoundary o₁ R c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single e r =>
    rw [reorientChainEquiv_single]; unfold reorientSign; split_ifs with hsame
    · simp [frameBoundary_single, hsame.1, hsame.2]
    · rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with h | ⟨ht, hh⟩
      · exact (hsame h).elim
      · simp [frameBoundary_single, ht, hh, neg_sub]

/-- **Orientation freedom on cycle spaces**: canonical isomorphism between cycle submodules for
any two bar orientations `o₁, o₂ : G.Orientation`. -/
noncomputable def reorientCycleEquiv {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*)
    [Ring R] : loopCycleSubmodule o₁ R ≃ₗ[R] loopCycleSubmodule o₂ R where
  toFun z := ⟨reorientChainEquiv o₁ o₂ R z.1, by
    rw [mem_loopCycleSubmodule_iff, frameBoundary_reorientChainEquiv]
    exact mem_loopCycleSubmodule_iff o₁ R z.1 |>.mp z.2⟩
  map_add' z₁ z₂ := Subtype.ext (map_add _ z₁.1 z₂.1)
  map_smul' r z := Subtype.ext (map_smul _ r z.1)
  invFun z := ⟨reorientChainEquiv o₂ o₁ R z.1, by
    rw [mem_loopCycleSubmodule_iff, frameBoundary_reorientChainEquiv]
    exact mem_loopCycleSubmodule_iff o₂ R z.1 |>.mp z.2⟩
  left_inv z := Subtype.ext ((reorientChainEquiv o₁ o₂ R).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((reorientChainEquiv o₁ o₂ R).apply_symm_apply z.1)

@[simp]
theorem coe_reorientCycleEquiv {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*) [Ring R]
    (z : loopCycleSubmodule o₁ R) :
    (reorientCycleEquiv o₁ o₂ R z : G.edgeSet →₀ R) = reorientChainEquiv o₁ o₂ R z.1 := by
  simp [reorientCycleEquiv]

@[simp]
theorem reorientCycleEquiv_refl {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] :
    reorientCycleEquiv o o R = LinearEquiv.refl R (loopCycleSubmodule o R) := by ext z e; simp

@[simp]
theorem reorientCycleEquiv_symm {G : Graph V E} (o₁ o₂ : G.Orientation) (R : Type*) [Ring R] :
    (reorientCycleEquiv o₁ o₂ R).symm = reorientCycleEquiv o₂ o₁ R := by
  ext z e; simp [reorientCycleEquiv]

@[simp]
theorem reorientCycleEquiv_trans {G : Graph V E} (o₁ o₂ o₃ : G.Orientation) (R : Type*) [Ring R] :
    (reorientCycleEquiv o₁ o₂ R).trans (reorientCycleEquiv o₂ o₃ R) =
      reorientCycleEquiv o₁ o₃ R := by
  ext z e
  change (reorientChainEquiv o₁ o₂ R).trans (reorientChainEquiv o₂ o₃ R) z.1 e =
    reorientChainEquiv o₁ o₃ R z.1 e
  rw [reorientChainEquiv_trans]

end CyclesAndOrientationFreedom

/-! ### 4. Forest Acyclicity, Spanning Forests, Chords, and Fundamental Cycle Basis -/

section FundamentalCycleBasis

variable {V E : Type*}

/-- On any forest `G.IsForest`, `frameBoundary o R` is injective: a forest supports no nonzero
1-cycles. -/
theorem frameBoundary_injective_of_isForest {G : Graph V E} (hG : G.IsForest) (o : G.Orientation)
    (R : Type*) [Ring R] : Function.Injective (frameBoundary o R) := by
  classical
  rw [injective_iff_map_eq_zero]; intro c hc; ext e
  let D : Graph V E := G.deleteEdges {e.1}
  have hsep : ¬ D.Reachable (o.tail e).1 (o.head e).1 :=
    (o.isLink e).isBridge_iff_not_reachable_deleteEdges.mp (hG.isBridge e.2)
  have hmemD : (o.tail e).1 ∈ V(D) := (o.tail e).2
  let p : G.vertexSet → R := fun v ↦ if D.Reachable (o.tail e).1 v.1 then 1 else 0
  let cut : (G.vertexSet →₀ R) →ₗ[R] R := Finsupp.linearCombination R p
  have hcol (f : G.edgeSet) : p (o.head f) - p (o.tail f) = if f = e then -1 else 0 := by
    by_cases hfe : f = e
    · subst hfe; simp [p, hsep, hmemD]
    · have hne_val : f.1 ≠ e.1 := fun hval ↦ hfe (Subtype.ext hval)
      have hlinkD : D.IsLink f.1 (o.tail f).1 (o.head f).1 := by simp [D, o.isLink f, hne_val]
      have hreach : D.Reachable (o.tail e).1 (o.head f).1 ↔
          D.Reachable (o.tail e).1 (o.tail f).1 :=
        ⟨fun hr ↦ hr.trans hlinkD.symm.reachable, fun hr ↦ hr.trans hlinkD.reachable⟩
      simp [p, hreach, hfe]
  have hcut : cut.comp (frameBoundary o R) = -Finsupp.lapply e := by
    apply Finsupp.lhom_ext; intro f r
    rw [LinearMap.comp_apply, frameBoundary_single, map_sub, LinearMap.neg_apply,
      Finsupp.lapply_apply]
    simp only [cut, Finsupp.linearCombination_single, ← smul_sub, hcol]
    by_cases h : f = e
    · subst h; simp
    · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
  simpa [hc] using (congrArg (fun l : (G.edgeSet →₀ R) →ₗ[R] R ↦ l c) hcut).symm

/-- On any forest `G.IsForest`, the cycle submodule `loopCycleSubmodule o R` is trivial (`⊥`). -/
@[simp]
theorem loopCycleSubmodule_eq_bot_of_isForest {G : Graph V E} (hG : G.IsForest)
    (o : G.Orientation) (R : Type*) [Ring R] : loopCycleSubmodule o R = ⊥ :=
  LinearMap.ker_eq_bot.mpr (frameBoundary_injective_of_isForest hG o R)

/-- Over any nontrivial ring `R`, `loopCycleSubmodule o R = ⊥` iff `G` is a forest. -/
theorem loopCycleSubmodule_eq_bot_iff_isForest {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] [Nontrivial R] : loopCycleSubmodule o R = ⊥ ↔ G.IsForest := by
  refine ⟨fun hbot ↦ Graph.isForest_def.mpr fun u w hw ↦ ?_,
    fun hF ↦ loopCycleSubmodule_eq_bot_of_isForest hF o R⟩
  cases w with
  | nil => exact hw.ne_nil rfl
  | cons e h p =>
    obtain ⟨_, hep⟩ := (Graph.Walk.cons_isCycle_iff e h p).mp hw
    let z : G.edgeSet →₀ R := walkChain o R (.cons e h p)
    have hz_zero : z = 0 :=
      (Submodule.eq_bot_iff _).mp hbot z (walkChain_mem_loopCycleSubmodule o R _)
    have hp_zero : walkChain o R p ⟨e, h.edge_mem⟩ = 0 :=
      walkChain_apply_eq_zero_of_notMem_edges o R p hep
    have hval : z ⟨e, h.edge_mem⟩ = stepChain o R h ⟨e, h.edge_mem⟩ := by simp [z, hp_zero]
    rw [hz_zero, Finsupp.zero_apply] at hval
    rcases stepChain_apply_self_eq_one_or_neg_one o R h with h1 | hm1
    · exact one_ne_zero (hval.trans h1).symm
    · exact neg_ne_zero.mpr one_ne_zero (hval.trans hm1).symm

/-- If a cycle `c ∈ loopCycleSubmodule o R` vanishes outside a forest subgraph `F ≤ G`, `c = 0`. -/
theorem eq_zero_of_mem_loopCycleSubmodule_of_forall_notMem_forest {G F : Graph V E}
    (o : G.Orientation) (hFG : F ≤ G) (hF : F.IsForest) {R : Type*} [Ring R]
    {c : G.edgeSet →₀ R} (hc : c ∈ loopCycleSubmodule o R)
    (hchord : ∀ e : G.edgeSet, e.1 ∉ E(F) → c e = 0) : c = 0 := by
  classical
  let cF : F.edgeSet →₀ R :=
    Finsupp.comapDomain (Set.inclusion hFG.edgeSet_mono) c
      (Set.inclusion_injective hFG.edgeSet_mono).injOn
  have hpush : Finsupp.mapDomain (Set.inclusion hFG.edgeSet_mono) cF = c := by
    ext e; by_cases heF : e.1 ∈ E(F)
    · have he_eq : Set.inclusion hFG.edgeSet_mono ⟨e.1, heF⟩ = e := Subtype.ext rfl
      rw [← he_eq, Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective hFG.edgeSet_mono)]
      simp [cF]
    · have hnot : e ∉ Set.range (Set.inclusion hFG.edgeSet_mono) := by
        rintro ⟨f, rfl⟩; exact heF f.2
      rw [Finsupp.mapDomain_of_notMem_range cF _ hnot, hchord e heF]
  have hbd : Finsupp.mapDomain (Set.inclusion hFG.vertexSet_mono)
      (frameBoundary (o.restrict hFG) R cF) = 0 := by
    rw [← frameBoundary_mapDomain_inclusion o hFG R cF, hpush]
    exact mem_loopCycleSubmodule_iff o R c |>.mp hc
  have hbdF : frameBoundary (o.restrict hFG) R cF = 0 :=
    (Finsupp.mapDomain_injective (Set.inclusion_injective hFG.vertexSet_mono))
      (hbd.trans Finsupp.mapDomain_zero.symm)
  have hcF : cF = 0 :=
    frameBoundary_injective_of_isForest hF (o.restrict hFG) R (hbdF.trans (map_zero _).symm)
  rw [← hpush, hcF, Finsupp.mapDomain_zero]

/-- The set of non-tree chord bars of `G` relative to a subgraph `T`. -/
def chordEdgeSet (G T : Graph V E) : Set G.edgeSet := {e : G.edgeSet | e.1 ∉ E(T)}

/-- Unfolding membership in `chordEdgeSet G T`. -/
@[simp, grind =]
theorem mem_chordEdgeSet_iff {G T : Graph V E} (e : G.edgeSet) :
    e ∈ chordEdgeSet G T ↔ e.1 ∉ E(T) := Iff.rfl

/-- `R`-linear restriction map evaluating a cycle on its non-tree chords `{e // e.1 ∉ E(T)}`. -/
noncomputable def chordRestrict {G : Graph V E} (o : G.Orientation) (T : Graph V E)
    (R : Type*) [Ring R] :
    loopCycleSubmodule o R →ₗ[R] ({e : G.edgeSet // e.1 ∉ E(T)} →₀ R) :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp (loopCycleSubmodule o R).subtype

/-- Pointwise evaluation of `chordRestrict` on a non-tree chord `e`. -/
@[simp, grind =]
theorem chordRestrict_apply {G : Graph V E} (o : G.Orientation) (T : Graph V E)
    (R : Type*) [Ring R] (z : loopCycleSubmodule o R) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    chordRestrict o T R z e = z.1 e.1 := by simp [chordRestrict, Finsupp.lcomapDomain]

/-- For any spanning forest `hT : T.IsSpanningForest G`, chord restriction is injective. -/
theorem chordRestrict_injective {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] :
    Function.Injective (chordRestrict o T R) := by
  rw [injective_iff_map_eq_zero]; intro z hz; apply Subtype.ext
  refine eq_zero_of_mem_loopCycleSubmodule_of_forall_notMem_forest o hT.le hT.isForest z.2 ?_
  intro e heT; simpa using congrArg (fun f ↦ f ⟨e, heT⟩) hz

private theorem exists_cycle_with_unit_chord_and_path {G : Graph V E} (o : G.Orientation)
    {T : Graph V E} (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    ∃ (q : T.Walk (o.head e.1).1 (o.tail e.1).1)
      (hz : (Finsupp.single e.1 (1 : R) + walkChain o R (q.mapLe hT.le)) ∈ loopCycleSubmodule o R),
      q.IsPath ∧
      chordRestrict o T R ⟨Finsupp.single e.1 (1 : R) + walkChain o R (q.mapLe hT.le), hz⟩ =
        Finsupp.single e 1 := by
  obtain ⟨q, hq⟩ := (hT.reachable_iff.mpr (o.isLink e.1).symm.reachable).exists_isPath
  have hz : (Finsupp.single e.1 (1 : R) + walkChain o R (q.mapLe hT.le)) ∈
      loopCycleSubmodule o R := by
    rw [mem_loopCycleSubmodule_iff, map_add, frameBoundary_single_one,
      frameBoundary_walkChain o R _ (o.head e.1).2 (o.tail e.1).2]; abel
  refine ⟨q, hz, hq, ?_⟩; ext f
  have hwalk0 : walkChain o R (q.mapLe hT.le) f.1 = 0 := by
    refine walkChain_apply_eq_zero_of_notMem_edges o R (q.mapLe hT.le) fun hmem ↦ ?_
    rw [Graph.Walk.edges_mapLe_eq_edges] at hmem; exact f.2 (q.edges_subset_edgeSet hmem)
  simp only [chordRestrict_apply, Finsupp.add_apply, hwalk0, add_zero]
  by_cases hfe : f = e
  · subst hfe; simp
  · have hval : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
    simp [Finsupp.single_eq_of_ne hfe, Finsupp.single_eq_of_ne hval]

/-- For any spanning forest `hT : T.IsSpanningForest G`, chord restriction is surjective. -/
theorem chordRestrict_surjective {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] :
    Function.Surjective (chordRestrict o T R) := by
  classical
  intro w; induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨z₁, rfl⟩ := h₁; obtain ⟨z₂, rfl⟩ := h₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
  | single e r =>
    obtain ⟨q, hz, _, hcoord⟩ := exists_cycle_with_unit_chord_and_path o hT R e
    exact ⟨r • ⟨_, hz⟩, by rw [map_smul, hcoord, Finsupp.smul_single', mul_one]⟩

/-- Chord restriction is bijective for every spanning forest `hT : T.IsSpanningForest G`. -/
theorem chordRestrict_bijective {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] :
    Function.Bijective (chordRestrict o T R) :=
  ⟨chordRestrict_injective o hT R, chordRestrict_surjective o hT R⟩

/-- Linear isomorphism identifying `loopCycleSubmodule o R` with finitely supported chord
assignments `{e : G.edgeSet // e.1 ∉ E(T)} →₀ R`. -/
noncomputable def chordCycleEquiv {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] :
    loopCycleSubmodule o R ≃ₗ[R] ({e : G.edgeSet // e.1 ∉ E(T)} →₀ R) :=
  LinearEquiv.ofBijective (chordRestrict o T R) (chordRestrict_bijective o hT R)

@[simp]
theorem chordCycleEquiv_apply {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (z : loopCycleSubmodule o R)
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    chordCycleEquiv o hT R z e = z.1 e.1 := chordRestrict_apply o T R z e

@[simp]
theorem chordCycleEquiv_symm_apply_chord {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (w : {e : G.edgeSet // e.1 ∉ E(T)} →₀ R) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    ((chordCycleEquiv o hT R).symm w).1 e.1 = w e := by
  rw [← chordCycleEquiv_apply o hT R, LinearEquiv.apply_symm_apply]

/-- The fundamental basis loop associated with a non-tree chord `e ∉ E(T)`. -/
noncomputable def fundamentalLoop {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) : loopCycleSubmodule o R :=
  (chordCycleEquiv o hT R).symm (Finsupp.single e 1)

/-- `chordRestrict` sends `fundamentalLoop o hT R e` to `Finsupp.single e 1`. -/
@[simp]
theorem chordRestrict_fundamentalLoop {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    chordRestrict o T R (fundamentalLoop o hT R e) = Finsupp.single e 1 :=
  (chordCycleEquiv o hT R).apply_symm_apply (Finsupp.single e 1)

/-- A fundamental loop has unit coefficient `1` at its defining non-tree chord `e`. -/
@[simp, grind =]
theorem fundamentalLoop_apply_self {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (fundamentalLoop o hT R e).1 e.1 = 1 := by simp [fundamentalLoop]

/-- A fundamental loop vanishes at every other non-tree chord `f ≠ e`. -/
@[simp, grind =]
theorem fundamentalLoop_apply_chord_of_ne {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    {e f : {e : G.edgeSet // e.1 ∉ E(T)}} (hfe : f ≠ e) :
    (fundamentalLoop o hT R e).1 f.1 = 0 := by
  rw [fundamentalLoop, chordCycleEquiv_symm_apply_chord, Finsupp.single_eq_of_ne hfe]

/-- Coordinate evaluation of `fundamentalLoop o hT R e` on any chord `f`. -/
theorem fundamentalLoop_apply_chord {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e f : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (fundamentalLoop o hT R e).1 f.1 = Finsupp.single e (1 : R) f :=
  chordCycleEquiv_symm_apply_chord o hT R (Finsupp.single e 1) f

/-- Every bar in the support of `fundamentalLoop o hT R e` is either `e` or a bar of `T`. -/
theorem fundamentalLoop_support_subset {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) {b : G.edgeSet}
    (hb : b ∈ (fundamentalLoop o hT R e).1.support) : b = e.1 ∨ b.1 ∈ E(T) := by
  by_cases hbT : b.1 ∈ E(T)
  · exact Or.inr hbT
  · refine Or.inl (by_contra fun hbe ↦ ?_)
    have hne : (⟨b, hbT⟩ : {e : G.edgeSet // e.1 ∉ E(T)}) ≠ e :=
      fun heq ↦ hbe (congrArg Subtype.val heq)
    exact (Finsupp.mem_support_iff.mp hb) (fundamentalLoop_apply_chord_of_ne o hT R hne)

/-- **Uniqueness characterization of fundamental loops**: `c = (fundamentalLoop o hT R e).1` iff
`c` is a cycle with `c e.1 = 1` and `c f.1 = 0` for all chords `f ≠ e`. -/
theorem fundamentalLoop_mem_iff_unique {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (c : G.edgeSet →₀ R) :
    c = (fundamentalLoop o hT R e).1 ↔
      c ∈ loopCycleSubmodule o R ∧ c e.1 = 1 ∧
        ∀ f : {e : G.edgeSet // e.1 ∉ E(T)}, f ≠ e → c f.1 = 0 := by
  constructor
  · rintro rfl
    exact ⟨(fundamentalLoop o hT R e).2, fundamentalLoop_apply_self o hT R e,
      fun f hfe ↦ fundamentalLoop_apply_chord_of_ne o hT R hfe⟩
  · rintro ⟨hc, he, hother⟩
    have heq : (⟨c, hc⟩ : loopCycleSubmodule o R) = fundamentalLoop o hT R e := by
      apply chordRestrict_injective o hT R; ext f
      rw [chordRestrict_apply, chordRestrict_fundamentalLoop]
      by_cases hfe : f = e
      · subst hfe; simp [he]
      · simp [hother f hfe, Finsupp.single_eq_of_ne hfe]
    exact congrArg Subtype.val heq

/-- Subtype uniqueness characterization of `fundamentalLoop` inside `loopCycleSubmodule o R`. -/
theorem fundamentalLoop_eq_iff {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (z : loopCycleSubmodule o R) :
    z = fundamentalLoop o hT R e ↔
      z.1 e.1 = 1 ∧ ∀ f : {e : G.edgeSet // e.1 ∉ E(T)}, f ≠ e → z.1 f.1 = 0 := by
  rw [Subtype.ext_iff, fundamentalLoop_mem_iff_unique]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨z.2, h1, h2⟩⟩

/-- **Unimodularity of integral fundamental loops**: every bar coefficient of
`fundamentalLoop o hT ℤ e` lies in `{-1, 0, 1}`. -/
theorem fundamentalLoop_coeff_mem_neg_one_zero_one {G : Graph V E} (o : G.Orientation)
    {T : Graph V E} (hT : T.IsSpanningForest G)
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (b : G.edgeSet) :
    (fundamentalLoop o hT ℤ e).1 b ∈ ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨q, hz, hq, hcoord⟩ := exists_cycle_with_unit_chord_and_path o hT ℤ e
  have heq : (⟨Finsupp.single e.1 1 + walkChain o ℤ (q.mapLe hT.le), hz⟩ :
      loopCycleSubmodule o ℤ) = fundamentalLoop o hT ℤ e :=
    chordRestrict_injective o hT ℤ (hcoord.trans (chordRestrict_fundamentalLoop o hT ℤ e).symm)
  rw [← congrArg Subtype.val heq, Finsupp.add_apply]
  by_cases hbe : b = e.1
  · subst hbe
    have hwalk0 : walkChain o ℤ (q.mapLe hT.le) e.1 = 0 := by
      refine walkChain_apply_eq_zero_of_notMem_edges o ℤ (q.mapLe hT.le) fun hmem ↦ ?_
      rw [Graph.Walk.edges_mapLe_eq_edges] at hmem; exact e.2 (q.edges_subset_edgeSet hmem)
    simp [hwalk0]
  · rw [Finsupp.single_eq_of_ne hbe, zero_add]
    have htrail : (q.mapLe hT.le).IsTrail := by
      rw [Graph.Walk.isTrail_def (q.mapLe hT.le), Graph.Walk.edges_mapLe_eq_edges]
      exact (Graph.Walk.isTrail_def q).mp hq.isTrail
    exact walkChain_coeff_mem_of_isTrail o htrail b

/-- **Fundamental cycle basis**: the fundamental loops indexed by `{e // e.1 ∉ E(T)}` form an
`R`-module basis of `loopCycleSubmodule o R`. -/
noncomputable def fundamentalLoopBasis {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] :
    Module.Basis {e : G.edgeSet // e.1 ∉ E(T)} R (loopCycleSubmodule o R) :=
  Module.Basis.ofRepr (chordCycleEquiv o hT R)

/-- Evaluating `fundamentalLoopBasis` at chord `e` gives `fundamentalLoop o hT R e`. -/
@[simp]
theorem fundamentalLoopBasis_apply {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    fundamentalLoopBasis o hT R e = fundamentalLoop o hT R e := by
  simp [fundamentalLoopBasis, fundamentalLoop]

/-- The coordinate of a cycle `z` in `fundamentalLoopBasis` at chord `e` is `z.1 e.1`. -/
@[simp]
theorem fundamentalLoopBasis_repr_apply {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (z : loopCycleSubmodule o R) (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (fundamentalLoopBasis o hT R).repr z e = z.1 e.1 := by simp [fundamentalLoopBasis]

/-- Every cycle space `loopCycleSubmodule o R` is a free `R`-module via Zorn spanning forests. -/
instance instModuleFreeLoopCycleSubmodule {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] : Module.Free R (loopCycleSubmodule o R) :=
  Module.Free.of_basis (fundamentalLoopBasis o G.exists_isSpanningForest.choose_spec R)

/-- Explicit `Module.Free ℤ` witness for the integral loop group `ker ∂`. -/
theorem instModuleFreeIntegralLoopCycles {G : Graph V E} (o : G.Orientation) :
    Module.Free ℤ (loopCycleSubmodule o ℤ) := inferInstance

/-- Expansion of any cycle `z` over its finitely supported chord coordinates. -/
theorem fundamentalLoop_finsuppSum_eq {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (z : loopCycleSubmodule o R) :
    (chordRestrict o T R z).sum (fun e r ↦ r • fundamentalLoop o hT R e) = z := by
  have hrepr : chordRestrict o T R z = (fundamentalLoopBasis o hT R).repr z := by ext e; simp
  rw [hrepr]
  simpa [Finsupp.linearCombination_apply] using
    (fundamentalLoopBasis o hT R).linearCombination_repr z

/-- Finite-chord basis expansion of any cycle `z` into fundamental loops. -/
@[simp]
theorem sum_fundamentalLoop_eq {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    [Fintype {e : G.edgeSet // e.1 ∉ E(T)}] (z : loopCycleSubmodule o R) :
    ∑ e : {e : G.edgeSet // e.1 ∉ E(T)}, z.1 e.1 • fundamentalLoop o hT R e = z := by
  simpa [fundamentalLoopBasis_apply, fundamentalLoopBasis_repr_apply] using
    (fundamentalLoopBasis o hT R).sum_repr z

/-- **Tree-bar superposition formula**: for any bar `b : G.edgeSet`, `z.1 b` is the sum over
chords `e` of `z.1 e.1 * (fundamentalLoop o hT R e).1 b`. -/
theorem cycle_apply_eq_sum_chords {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    [Fintype {e : G.edgeSet // e.1 ∉ E(T)}] (z : loopCycleSubmodule o R) (b : G.edgeSet) :
    z.1 b = ∑ e : {e : G.edgeSet // e.1 ∉ E(T)}, z.1 e.1 * (fundamentalLoop o hT R e).1 b := by
  let evalB : loopCycleSubmodule o R →ₗ[R] R :=
    (Finsupp.lapply b).comp (loopCycleSubmodule o R).subtype
  change evalB z = _; conv_lhs => rw [← sum_fundamentalLoop_eq o hT R z]
  rw [map_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_; simp [evalB, smul_eq_mul]

/-- Casting an integral cycle into any ring `R` yields a cycle in `loopCycleSubmodule o R`. -/
theorem mapRange_intCast_mem_loopCycleSubmodule {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] (z : loopCycleSubmodule o ℤ) :
    z.1.mapRange (Int.cast : ℤ → R) Int.cast_zero ∈ loopCycleSubmodule o R := by
  rw [mem_loopCycleSubmodule_iff, frameBoundary_mapRange_intCast,
    mem_loopCycleSubmodule_iff o ℤ z.1 |>.mp z.2]; simp

/-- Casting the integral fundamental loop into `R` gives `(fundamentalLoop o hT R e).1`. -/
@[simp]
theorem fundamentalLoop_mapRange_intCast {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R] (e : {e : G.edgeSet // e.1 ∉ E(T)}) :
    (fundamentalLoop o hT ℤ e).1.mapRange (Int.cast : ℤ → R) Int.cast_zero =
      (fundamentalLoop o hT R e).1 := by
  rw [fundamentalLoop_mem_iff_unique]
  refine ⟨mapRange_intCast_mem_loopCycleSubmodule o R (fundamentalLoop o hT ℤ e), ?_, ?_⟩
  · simp [fundamentalLoop_apply_self]
  · intro f hfe; simp [fundamentalLoop_apply_chord_of_ne o hT ℤ hfe]

/-- **Base-change compatibility of fundamental loops**: `(fundamentalLoop o hT R e).1 b` equals the
cast of `(fundamentalLoop o hT ℤ e).1 b`. -/
theorem fundamentalLoop_apply_eq_intCast {G : Graph V E} (o : G.Orientation) {T : Graph V E}
    (hT : T.IsSpanningForest G) (R : Type*) [Ring R]
    (e : {e : G.edgeSet // e.1 ∉ E(T)}) (b : G.edgeSet) :
    (fundamentalLoop o hT R e).1 b = ((fundamentalLoop o hT ℤ e).1 b : R) := by
  rw [← fundamentalLoop_mapRange_intCast o hT R e, Finsupp.mapRange_apply]

/-- Canonical scalar-extension `R`-linear isomorphism `R ⊗[ℤ] loopCycleSubmodule o ℤ ≃ₗ[R]
loopCycleSubmodule o R`. -/
noncomputable def loopCycleBaseChangeEquiv {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] : R ⊗[ℤ] loopCycleSubmodule o ℤ ≃ₗ[R] loopCycleSubmodule o R :=
  let hT := G.exists_isSpanningForest.choose_spec
  ((fundamentalLoopBasis o hT ℤ).baseChange R).repr.trans (chordCycleEquiv o hT R).symm

/-- On pure tensors `r ⊗ₜ z`, `loopCycleBaseChangeEquiv` acts bar-wise by `r * (z.1 b : R)`. -/
@[simp]
theorem loopCycleBaseChangeEquiv_tmul_apply {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] (r : R) (z : loopCycleSubmodule o ℤ) (b : G.edgeSet) :
    (loopCycleBaseChangeEquiv o R (r ⊗ₜ[ℤ] z)).1 b = r * (z.1 b : R) := by
  let hT := G.exists_isSpanningForest.choose_spec
  let rhs : loopCycleSubmodule o R :=
    r • ⟨z.1.mapRange (Int.cast : ℤ → R) Int.cast_zero,
      mapRange_intCast_mem_loopCycleSubmodule o R z⟩
  suffices h : loopCycleBaseChangeEquiv o R (r ⊗ₜ[ℤ] z) = rhs by rw [h]; simp [rhs]
  apply chordRestrict_injective o hT R; ext f
  have hcoord : chordCycleEquiv o hT R (loopCycleBaseChangeEquiv o R (r ⊗ₜ[ℤ] z)) =
      ((fundamentalLoopBasis o hT ℤ).baseChange R).repr (r ⊗ₜ[ℤ] z) :=
    (chordCycleEquiv o hT R).apply_symm_apply _
  rw [chordRestrict_apply, ← chordCycleEquiv_apply o hT R, hcoord,
    Module.Basis.baseChange_repr_tmul]
  simp only [fundamentalLoopBasis_repr_apply, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul,
    chordRestrict_apply, rhs, SetLike.val_smul, Finsupp.mapRange_apply]
  exact Int.cast_commute (z.1 f.1) r

end FundamentalCycleBasis

/-! ### 5. Balanced Node Chains, Connected Boundary Range, and Static Determinacy of Trees -/

section BalancedNodeChains

variable {V E : Type*}

/-- The augmentation `R`-linear form `ε : C₀(G; R) →ₗ[R] R` summing all node coefficients. -/
noncomputable def nodeAugmentation (G : Graph V E) (R : Type*) [Semiring R] :
    (G.vertexSet →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ ↦ (1 : R))

/-- Unfolding characterization of `nodeAugmentation`. -/
theorem nodeAugmentation_def (G : Graph V E) (R : Type*) [Semiring R] :
    nodeAugmentation G R = Finsupp.linearCombination R (fun _ ↦ (1 : R)) := by
  rw [nodeAugmentation]

/-- `nodeAugmentation G R` evaluates a node chain to the sum of its vertex coefficients. -/
@[simp, grind =]
theorem nodeAugmentation_apply {G : Graph V E} (R : Type*) [Semiring R] (d : G.vertexSet →₀ R) :
    nodeAugmentation G R d = d.sum (fun _ r ↦ r) := by
  simp [nodeAugmentation, Finsupp.linearCombination_apply]

theorem nodeAugmentation_single {G : Graph V E} (R : Type*) [Semiring R] (v : G.vertexSet)
    (r : R) : nodeAugmentation G R (Finsupp.single v r) = r := by
  simp [nodeAugmentation]

/-- Composing `nodeAugmentation` with `frameBoundary` vanishes identically (`ε ∘ ∂ = 0`). -/
@[simp]
theorem nodeAugmentation_comp_frameBoundary {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] : (nodeAugmentation G R).comp (frameBoundary o R) = 0 := by
  apply Finsupp.lhom_ext; intro e r
  simp [frameBoundary_single, nodeAugmentation]

/-- Submodule of balanced (zero-sum) node chains `ker(ε : C₀(G; R) →ₗ[R] R)`. -/
noncomputable def zeroSumNodeChains (G : Graph V E) (R : Type*) [Ring R] :
    Submodule R (G.vertexSet →₀ R) :=
  LinearMap.ker (nodeAugmentation G R)

/-- Unfolding characterization of `zeroSumNodeChains`. -/
theorem zeroSumNodeChains_def (G : Graph V E) (R : Type*) [Ring R] :
    zeroSumNodeChains G R = LinearMap.ker (nodeAugmentation G R) := by rw [zeroSumNodeChains]

/-- Membership in `zeroSumNodeChains G R` holds iff the node coefficients sum to zero. -/
@[simp, grind =]
theorem mem_zeroSumNodeChains_iff {G : Graph V E} (R : Type*) [Ring R] (d : G.vertexSet →₀ R) :
    d ∈ zeroSumNodeChains G R ↔ d.sum (fun _ r ↦ r) = 0 := by
  rw [zeroSumNodeChains, LinearMap.mem_ker, nodeAugmentation_apply]

/-- On every multigraph `G`, `LinearMap.range (frameBoundary o R)` is contained in
`zeroSumNodeChains G R`. -/
theorem range_frameBoundary_le_zeroSumNodeChains {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] : LinearMap.range (frameBoundary o R) ≤ zeroSumNodeChains G R := by
  rintro d ⟨c, rfl⟩
  simp

/-- **Exact cellular boundary range on connected multigraphs**: when `G.Connected`, the image of
`frameBoundary o R` is precisely the submodule of balanced (zero-sum) node chains
`zeroSumNodeChains G R` (without finiteness assumptions). -/
theorem range_frameBoundary_eq_zeroSumNodeChains_of_connected {G : Graph V E} (hG : G.Connected)
    (o : G.Orientation) (R : Type*) [Ring R] :
    LinearMap.range (frameBoundary o R) = zeroSumNodeChains G R := by
  classical
  refine le_antisymm (range_frameBoundary_le_zeroSumNodeChains o R) ?_
  obtain ⟨v₀, hv₀⟩ := hG.nonempty
  let u₀ : G.vertexSet := ⟨v₀, hv₀⟩
  let p : ∀ v : G.vertexSet, G.Walk v₀ v.1 := fun v ↦ (hG.reachable hv₀ v.2).exists_isPath.choose
  let ψ : (G.vertexSet →₀ R) →ₗ[R] (G.edgeSet →₀ R) :=
    Finsupp.linearCombination R (fun v ↦ walkChain o R (p v))
  have hcomp : (frameBoundary o R).comp ψ =
      LinearMap.id - (Finsupp.lsingle u₀).comp (nodeAugmentation G R) := by
    apply Finsupp.lhom_ext; intro v r
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
      frameBoundary_walkChain o R (p v) hv₀ v.2, smul_sub, Finsupp.smul_single',
      Finsupp.smul_single', mul_one]
    simp [u₀]
  intro d hd
  have hd0 : nodeAugmentation G R d = 0 := by
    rwa [nodeAugmentation_apply, ← mem_zeroSumNodeChains_iff]
  refine ⟨ψ d, ?_⟩
  have heval := congrArg (fun l : (G.vertexSet →₀ R) →ₗ[R] (G.vertexSet →₀ R) ↦ l d) hcomp
  simpa [hd0] using heval

/-- Elementwise characterization of `LinearMap.range (frameBoundary o R)` on a connected
multigraph: `d ∈ range (frameBoundary o R) ↔ d.sum (fun _ r ↦ r) = 0`. -/
theorem mem_range_frameBoundary_iff_sum_eq_zero {G : Graph V E} (hG : G.Connected)
    (o : G.Orientation) (R : Type*) [Ring R] (d : G.vertexSet →₀ R) :
    d ∈ LinearMap.range (frameBoundary o R) ↔ d.sum (fun _ r ↦ r) = 0 := by
  rw [range_frameBoundary_eq_zeroSumNodeChains_of_connected hG o R, mem_zeroSumNodeChains_iff]

/-- `frameBoundary` corestricted to balanced node chains `zeroSumNodeChains G R`. -/
noncomputable def frameBoundaryToZeroSum {G : Graph V E} (o : G.Orientation) (R : Type*)
    [Ring R] : (G.edgeSet →₀ R) →ₗ[R] zeroSumNodeChains G R :=
  (frameBoundary o R).codRestrict (zeroSumNodeChains G R) fun c ↦ by simp

@[simp]
theorem coe_frameBoundaryToZeroSum {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : G.edgeSet →₀ R) :
    (frameBoundaryToZeroSum o R c : G.vertexSet →₀ R) = frameBoundary o R c := by
  simp [frameBoundaryToZeroSum]

/-- On any connected multigraph `G.Connected`, `frameBoundaryToZeroSum o R` is surjective. -/
theorem frameBoundaryToZeroSum_surjective_of_connected {G : Graph V E} (hG : G.Connected)
    (o : G.Orientation) (R : Type*) [Ring R] :
    Function.Surjective (frameBoundaryToZeroSum o R) := by
  rintro ⟨d, hd⟩
  obtain ⟨c, hc⟩ :=
    (range_frameBoundary_eq_zeroSumNodeChains_of_connected hG o R).ge hd
  exact ⟨c, Subtype.ext hc⟩

/-- On any tree `hG : G.IsTree`, `frameBoundaryToZeroSum o R` is bijective. -/
theorem frameBoundaryToZeroSum_bijective_of_isTree {G : Graph V E} (hG : G.IsTree)
    (o : G.Orientation) (R : Type*) [Ring R] :
    Function.Bijective (frameBoundaryToZeroSum o R) := by
  refine ⟨fun c₁ c₂ h ↦ frameBoundary_injective_of_isForest hG.isForest o R ?_,
    frameBoundaryToZeroSum_surjective_of_connected hG.connected o R⟩
  simpa using congrArg Subtype.val h

/-- **Static determinacy of trees**: on any tree `hG : G.IsTree`, `frameBoundary` induces a
canonical `R`-linear isomorphism from bar chains onto balanced node chains
`zeroSumNodeChains G R`. -/
noncomputable def frameBoundaryTreeEquiv {G : Graph V E} (hG : G.IsTree) (o : G.Orientation)
    (R : Type*) [Ring R] : (G.edgeSet →₀ R) ≃ₗ[R] zeroSumNodeChains G R :=
  LinearEquiv.ofBijective (frameBoundaryToZeroSum o R)
    (frameBoundaryToZeroSum_bijective_of_isTree hG o R)

@[simp]
theorem coe_frameBoundaryTreeEquiv {G : Graph V E} (hG : G.IsTree) (o : G.Orientation)
    (R : Type*) [Ring R] (c : G.edgeSet →₀ R) :
    (frameBoundaryTreeEquiv hG o R c : G.vertexSet →₀ R) = frameBoundary o R c := by
  simp [frameBoundaryTreeEquiv]

@[simp]
theorem frameBoundary_frameBoundaryTreeEquiv_symm {G : Graph V E} (hG : G.IsTree)
    (o : G.Orientation) (R : Type*) [Ring R] (d : zeroSumNodeChains G R) :
    frameBoundary o R ((frameBoundaryTreeEquiv hG o R).symm d) = d.1 := by
  rw [← coe_frameBoundaryTreeEquiv hG o R, LinearEquiv.apply_symm_apply]

/-- **Unique equilibrium bar chain on a tree**: on any tree `hG : G.IsTree`, every balanced node
chain `d` (`d.sum (fun _ r ↦ r) = 0`) is the boundary of a unique bar chain `c`. -/
theorem existsUnique_frameBoundary_eq_of_isTree {G : Graph V E} (hG : G.IsTree)
    (o : G.Orientation) (R : Type*) [Ring R] {d : G.vertexSet →₀ R}
    (hd : d.sum (fun _ r ↦ r) = 0) :
    ∃! c : G.edgeSet →₀ R, frameBoundary o R c = d := by
  let d' : zeroSumNodeChains G R := ⟨d, (mem_zeroSumNodeChains_iff R d).mpr hd⟩
  refine ⟨(frameBoundaryTreeEquiv hG o R).symm d',
    frameBoundary_frameBoundaryTreeEquiv_symm hG o R d', fun c hc ↦ ?_⟩
  apply (frameBoundaryTreeEquiv hG o R).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext hc

end BalancedNodeChains

/-! ### 6. Tree-Bar and Cycle-Rank Counting Rules -/

section CountingRules

variable {V E : Type*}

/-- Canonical bijection between `{e : G.edgeSet // e.1 ∉ E(T)}` and `↥(E(G) \ E(T))`. -/
def chordEdgeEquivSdiff (G T : Graph V E) :
    {e : G.edgeSet // e.1 ∉ E(T)} ≃ ↥(E(G) \ E(T)) where
  toFun e := ⟨e.1.1, e.1.2, e.2⟩
  invFun e := ⟨⟨e.1, e.2.1⟩, e.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Nat.card {e : G.edgeSet // e.1 ∉ E(T)}` equals `(E(G) \ E(T)).ncard`. -/
theorem natCard_chordEdge_eq_ncard_sdiff (G T : Graph V E) :
    Nat.card {e : G.edgeSet // e.1 ∉ E(T)} = (E(G) \ E(T)).ncard := by
  rw [Set.ncard_def]; exact Nat.card_congr (chordEdgeEquivSdiff G T)

/-- For finite `V(G)`, any spanning tree `T` satisfies `E(T).ncard + 1 = V(G).ncard`. -/
theorem IsSpanningTree_ncard_edgeSet_add_one {G T : Graph V E} [Finite V(G)]
    (hT : T.IsSpanningTree G) : E(T).ncard + 1 = V(G).ncard := by
  have h := hT.isSpanningForest.ncard_edgeSet_add_componentCount
  rwa [Graph.componentCount_eq_one_iff.mpr hT.connected] at h

/-- Every finite-vertex multigraph admitting a spanning tree has `1 ≤ V(G).ncard`. -/
theorem one_le_ncard_vertexSet_of_isSpanningTree {G T : Graph V E} [Finite V(G)]
    (hT : T.IsSpanningTree G) : 1 ≤ V(G).ncard := by
  have h := IsSpanningTree_ncard_edgeSet_add_one hT; omega

/-- **Tree-bar counting rule (`v - 1` bars)**: `E(T).ncard = V(G).ncard - 1` without truncation. -/
theorem IsSpanningTree_ncard_edgeSet_eq_sub_one {G T : Graph V E} [Finite V(G)]
    (hT : T.IsSpanningTree G) : E(T).ncard = V(G).ncard - 1 := by
  have h := IsSpanningTree_ncard_edgeSet_add_one hT; omega

/-- For finite `G` and spanning forest `hT`, chord count equals `G.cyclomaticNumber`. -/
theorem natCard_chordEdge_eq_cyclomaticNumber {G T : Graph V E} [Finite V(G)] [Finite E(G)]
    (hT : T.IsSpanningForest G) :
    Nat.card {e : G.edgeSet // e.1 ∉ E(T)} = G.cyclomaticNumber := by
  rw [natCard_chordEdge_eq_ncard_sdiff, hT.ncard_sdiff_edgeSet_eq_cyclomaticNumber]

/-- Every finite connected multigraph satisfies `V(G).ncard ≤ E(G).ncard + 1`. -/
theorem ncard_vertexSet_le_ncard_edgeSet_add_one {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) : V(G).ncard ≤ E(G).ncard + 1 := by
  have h := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rwa [Graph.componentCount_eq_one_iff.mpr hG] at h

/-- Additive cyclomatic formula: `G.cyclomaticNumber + V(G).ncard = E(G).ncard + 1`. -/
theorem cyclomaticNumber_add_ncard_vertexSet_of_connected {G : Graph V E} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) : G.cyclomaticNumber + V(G).ncard = E(G).ncard + 1 := by
  have h := G.ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.componentCount_eq_one_iff.mpr hG] at h; omega

/-- Subtractive cyclomatic formula (`e - v + 1`) for a finite connected multigraph. -/
theorem cyclomaticNumber_eq_of_connected {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) : G.cyclomaticNumber = E(G).ncard + 1 - V(G).ncard := by
  have h := cyclomaticNumber_add_ncard_vertexSet_of_connected hG; omega

/-- Additive chord-counting formula for a spanning tree `hT : T.IsSpanningTree G`. -/
theorem natCard_chordEdge_add_ncard_vertexSet {G T : Graph V E} [Finite V(G)] [Finite E(G)]
    (hT : T.IsSpanningTree G) :
    Nat.card {e : G.edgeSet // e.1 ∉ E(T)} + V(G).ncard = E(G).ncard + 1 := by
  rw [natCard_chordEdge_eq_cyclomaticNumber hT.isSpanningForest]
  exact cyclomaticNumber_add_ncard_vertexSet_of_connected hT.connected

/-- **Non-tree bar count (`e - v + 1`)**: number of bars outside a spanning tree `T`. -/
theorem natCard_chordEdge_eq_of_isSpanningTree {G T : Graph V E} [Finite V(G)] [Finite E(G)]
    (hT : T.IsSpanningTree G) :
    Nat.card {e : G.edgeSet // e.1 ∉ E(T)} = E(G).ncard + 1 - V(G).ncard := by
  have h := natCard_chordEdge_add_ncard_vertexSet hT; omega

/-- Under `[StrongRankCondition R]`, `finrank` of `loopCycleSubmodule o R` is
`G.cyclomaticNumber`. -/
theorem finrank_loopCycleSubmodule_eq_cyclomaticNumber {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule o R) = G.cyclomaticNumber := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  rw [Module.finrank_eq_nat_card_basis (fundamentalLoopBasis o hT R),
    natCard_chordEdge_eq_cyclomaticNumber hT]

/-- Additive rank identity on a finite multigraph. -/
theorem finrank_loopCycleSubmodule_add_ncard_vertexSet {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule o R) + V(G).ncard = E(G).ncard + G.componentCount := by
  rw [finrank_loopCycleSubmodule_eq_cyclomaticNumber o R, add_comm,
    G.ncard_vertexSet_add_cyclomaticNumber]

/-- Additive cycle-rank formula on a finite connected multigraph. -/
theorem finrank_loopCycleSubmodule_add_ncard_vertexSet_of_connected {G : Graph V E} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) (o : G.Orientation) (R : Type*) [Ring R]
    [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule o R) + V(G).ncard = E(G).ncard + 1 := by
  rw [finrank_loopCycleSubmodule_eq_cyclomaticNumber o R]
  exact cyclomaticNumber_add_ncard_vertexSet_of_connected hG

/-- **Cycle-basis counting rule (`e - v + 1` independent loops)** on a connected multigraph. -/
theorem finrank_loopCycleSubmodule_eq_of_connected {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule o R) = E(G).ncard + 1 - V(G).ncard := by
  rw [finrank_loopCycleSubmodule_eq_cyclomaticNumber o R]
  exact cyclomaticNumber_eq_of_connected hG

/-- Specialization of `finrank_loopCycleSubmodule_eq_of_connected` to `integralLoopCycles o`. -/
theorem finrank_integralLoopCycles_eq_of_connected {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (o : G.Orientation) :
    Module.finrank ℤ (integralLoopCycles o) = E(G).ncard + 1 - V(G).ncard :=
  finrank_loopCycleSubmodule_eq_of_connected hG o ℤ

/-- Specialization of the cycle-rank formula to `Graph.ofSimpleGraph H`. -/
theorem finrank_loopCycleSubmodule_ofSimpleGraph {H : SimpleGraph V} [Fintype V]
    [DecidableRel H.Adj] (hH : (Graph.ofSimpleGraph H).Connected)
    (o : (Graph.ofSimpleGraph H).Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (loopCycleSubmodule o R) = H.edgeFinset.card + 1 - Fintype.card V := by
  have hV : Finite V(Graph.ofSimpleGraph H) := by rw [Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hE : Finite E(Graph.ofSimpleGraph H) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite H.edgeSet
  rw [@finrank_loopCycleSubmodule_eq_of_connected _ _ _ hV hE hH o R _]
  have hcardV : V(Graph.ofSimpleGraph H).ncard = Fintype.card V := by
    simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcardE : E(Graph.ofSimpleGraph H).ncard = H.edgeFinset.card := by
    rw [Graph.edgeSet_ofSimpleGraph, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcardV, hcardE]

end CountingRules

end Papers.arxiv_2603_12093
