module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node-Weighted Triangles: Core Definitions and Matrix Multiplication Assumptions

Core mathematical definitions for the formalization of Shyan Akmal and Nick Fischer,
*Node-Weighted Triangles: Faster and Simpler* (`arXiv:2605.08588`).

## Main definitions

* `HasTargetTriangle`, `HasZeroTriangle`: existence of a triangle whose node weights sum to a
  target `t` (resp. `0`) in a vertex-weighted `SimpleGraph`.
* `HasTriangle`: existence of an unweighted triangle in a `SimpleGraph`.
* `IsMinNodeWeightedTriangle`, `IsMinTriangleWeight`: minimum node-weight sum over all triangles
  of a vertex-weighted graph.
* `TripartiteGraph`, `TripartiteGraph.HasTriangle`, `TripartiteGraph.HasTargetTriangle`,
  `TripartiteGraph.filterYZ`: tripartite graph carrier and Lemma 1 edge-filtering construction.
* `IsMMMonotone`: Assumption 2 (`assumption:monotone`), asserting that `MM(n) / n^2` is
  nondecreasing in `n ≥ 1`.
* `HasMMExponentBound`, `mmExponent`: matrix multiplication exponent `ω ≥ 2` convention (Remark in
  Section 1).
* `zeroTriangleFinset`, `zeroTriangleCount`: finite set and count of unordered zero-weight
  triangles in a finite vertex-weighted graph.
* `HasZeroWeightSubgraph`: existence of a zero-weight copy of a fixed `k`-vertex pattern graph `H`.
-/

public section

namespace Papers.arxiv_2605_08588

open Finset

/-! ### Graph Triangle Predicates -/

/-- A simple graph `G` has an unweighted triangle `(x, y, z)`. Because `G` is loopless, mutual
adjacency automatically implies `x`, `y`, `z` are pairwise distinct. -/
@[expose] def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

/-- A vertex-weighted simple graph `(G, wt)` has a triangle whose node weights sum to `t`. -/
@[expose] def HasTargetTriangle {V W : Type*} [AddCommMonoid W]
    (G : SimpleGraph V) (wt : V → W) (t : W) : Prop :=
  ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ wt x + wt y + wt z = t

/-- The `Node-Weighted Triangle` (`NWT`) decision problem: whether `(G, wt)` contains a triangle
whose node weights sum to zero. -/
@[expose] def HasZeroTriangle {V W : Type*} [AddCommMonoid W]
    (G : SimpleGraph V) (wt : V → W) : Prop :=
  HasTargetTriangle G wt 0

theorem hasZeroTriangle_iff {V W : Type*} [AddCommMonoid W]
    (G : SimpleGraph V) (wt : V → W) :
    HasZeroTriangle G wt ↔
      ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ wt x + wt y + wt z = 0 :=
  Iff.rfl

theorem hasTriangle_of_hasTargetTriangle {V W : Type*} [AddCommMonoid W]
    {G : SimpleGraph V} {wt : V → W} {t : W} (h : HasTargetTriangle G wt t) :
    HasTriangle G :=
  let ⟨x, y, z, hxy, hyz, hxz, _⟩ := h
  ⟨x, y, z, hxy, hyz, hxz⟩

theorem hasZeroTriangle_zero_weight_iff {V W : Type*} [AddCommMonoid W]
    (G : SimpleGraph V) :
    HasZeroTriangle G (fun _ : V => (0 : W)) ↔ HasTriangle G := by
  constructor
  · exact hasTriangle_of_hasTargetTriangle
  · rintro ⟨x, y, z, hxy, hyz, hxz⟩
    exact ⟨x, y, z, hxy, hyz, hxz, by simp⟩

/-- A triple `(x, y, z)` is a minimum node-weighted triangle in `(G, wt)` if it is a triangle and
its node-weight sum is at most that of every triangle in `G`. -/
@[expose] def IsMinNodeWeightedTriangle {V W : Type*} [AddCommMonoid W] [Preorder W]
    (G : SimpleGraph V) (wt : V → W) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
      wt x + wt y + wt z ≤ wt a + wt b + wt c

/-- Value characterization of `Minimum Node-Weighted Triangle`: `m` is the minimum node-weight sum
over all triangles of `(G, wt)`. -/
@[expose] def IsMinTriangleWeight {V W : Type*} [AddCommMonoid W] [Preorder W]
    (G : SimpleGraph V) (wt : V → W) (m : W) : Prop :=
  HasTargetTriangle G wt m ∧
    ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → m ≤ wt a + wt b + wt c

theorem isMinTriangleWeight_unique {V W : Type*} [AddCommMonoid W] [PartialOrder W]
    {G : SimpleGraph V} {wt : V → W} {m₁ m₂ : W}
    (h₁ : IsMinTriangleWeight G wt m₁) (h₂ : IsMinTriangleWeight G wt m₂) :
    m₁ = m₂ := by
  obtain ⟨⟨x₁, y₁, z₁, ha₁, hb₁, hc₁, hw₁⟩, hle₁⟩ := h₁
  obtain ⟨⟨x₂, y₂, z₂, ha₂, hb₂, hc₂, hw₂⟩, hle₂⟩ := h₂
  exact le_antisymm (hw₂ ▸ hle₁ x₂ y₂ z₂ ha₂ hb₂ hc₂) (hw₁ ▸ hle₂ x₁ y₁ z₁ ha₁ hb₁ hc₁)

theorem exists_isMinTriangleWeight_of_hasTriangle {V W : Type*} [Finite V]
    [AddCommMonoid W] [LinearOrder W] {G : SimpleGraph V} {wt : V → W}
    (h : HasTriangle G) : ∃ m : W, IsMinTriangleWeight G wt m := by
  classical
  have := Fintype.ofFinite V
  let S : Finset W :=
    ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p : V × V × V =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2).image
        (fun p => wt p.1 + wt p.2.1 + wt p.2.2)
  have hS : S.Nonempty := by
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h
    exact ⟨wt x + wt y + wt z, Finset.mem_image.mpr ⟨(x, y, z),
      Finset.mem_filter.mpr ⟨by simp, hxy, hyz, hxz⟩, rfl⟩⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · obtain ⟨⟨x, y, z⟩, hmem, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    obtain ⟨_, hxy, hyz, hxz⟩ := Finset.mem_filter.mp hmem
    exact ⟨x, y, z, hxy, hyz, hxz, hEq⟩
  · intro a b c hab hbc hac
    exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨(a, b, c),
      Finset.mem_filter.mpr ⟨by simp, hab, hbc, hac⟩, rfl⟩)

/-! ### Tripartite Graphs for Lemma 1 -/

/-- A tripartite graph with vertex parts `X`, `Y`, `Z` and inter-part adjacency relations. -/
@[ext]
structure TripartiteGraph (X Y Z : Type*) where
  /-- Edges between parts `X` and `Y`. -/
  edgesXY : Set (X × Y)
  /-- Edges between parts `Y` and `Z`. -/
  edgesYZ : Set (Y × Z)
  /-- Edges between parts `X` and `Z`. -/
  edgesXZ : Set (X × Z)

/-- Adjacency between parts `X` and `Y` in a tripartite graph. -/
@[expose] def TripartiteGraph.adjXY {X Y Z : Type*} (H : TripartiteGraph X Y Z)
    (x : X) (y : Y) : Prop := (x, y) ∈ H.edgesXY

/-- Adjacency between parts `Y` and `Z` in a tripartite graph. -/
@[expose] def TripartiteGraph.adjYZ {X Y Z : Type*} (H : TripartiteGraph X Y Z)
    (y : Y) (z : Z) : Prop := (y, z) ∈ H.edgesYZ

/-- Adjacency between parts `X` and `Z` in a tripartite graph. -/
@[expose] def TripartiteGraph.adjXZ {X Y Z : Type*} (H : TripartiteGraph X Y Z)
    (x : X) (z : Z) : Prop := (x, z) ∈ H.edgesXZ

/-- Existence of an unweighted triangle `(x, y, z) ∈ X × Y × Z` in a tripartite graph `H`. -/
@[expose] def TripartiteGraph.HasTriangle {X Y Z : Type*} (H : TripartiteGraph X Y Z) : Prop :=
  ∃ (x : X) (y : Y) (z : Z), H.adjXY x y ∧ H.adjYZ y z ∧ H.adjXZ x z

/-- Existence of a triangle `(x, y, z) ∈ X × Y × Z` whose node weights sum to `t`. -/
@[expose] def TripartiteGraph.HasTargetTriangle {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W) (t : W) : Prop :=
  ∃ (x : X) (y : Y) (z : Z), H.adjXY x y ∧ H.adjYZ y z ∧ H.adjXZ x z ∧
    wtX x + wtY y + wtZ z = t

/-- Existence of a zero-weight triangle in a node-weighted tripartite graph. -/
@[expose] def TripartiteGraph.HasZeroTriangle {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W) : Prop :=
  H.HasTargetTriangle wtX wtY wtZ 0

/-- Induced tripartite graph on three vertex subsets `X, Y, Z ⊆ V` of a simple graph `G`. -/
@[expose] def inducedTripartite {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V) :
    TripartiteGraph X Y Z where
  edgesXY := { p | G.Adj p.1.1 p.2.1 }
  edgesYZ := { p | G.Adj p.1.1 p.2.1 }
  edgesXZ := { p | G.Adj p.1.1 p.2.1 }

/-- Filtered tripartite graph of Lemma 1 (`lem:one-weight-fix`): keeps `(y, z) ∈ Y × Z` only when
`w + wtY y + wtZ z = t`. -/
@[expose] def TripartiteGraph.filterYZ {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (w : W) (wtY : Y → W) (wtZ : Z → W) (t : W) :
    TripartiteGraph X Y Z where
  edgesXY := H.edgesXY
  edgesYZ := { p | H.adjYZ p.1 p.2 ∧ w + wtY p.1 + wtZ p.2 = t }
  edgesXZ := H.edgesXZ

theorem TripartiteGraph.filterYZ_adjXY {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (w : W) (wtY : Y → W) (wtZ : Z → W) (t : W) (x : X) (y : Y) :
    (H.filterYZ w wtY wtZ t).adjXY x y ↔ H.adjXY x y := by rfl

theorem TripartiteGraph.filterYZ_adjYZ {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (w : W) (wtY : Y → W) (wtZ : Z → W) (t : W) (y : Y) (z : Z) :
    (H.filterYZ w wtY wtZ t).adjYZ y z ↔ H.adjYZ y z ∧ w + wtY y + wtZ z = t := by rfl

theorem TripartiteGraph.filterYZ_adjXZ {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (w : W) (wtY : Y → W) (wtZ : Z → W) (t : W) (x : X) (z : Z) :
    (H.filterYZ w wtY wtZ t).adjXZ x z ↔ H.adjXZ x z := by rfl

/-- Number of ordered triangles `(x, y, z) ∈ X × Y × Z` in a finite tripartite graph. -/
@[expose] noncomputable def TripartiteGraph.triangleCount {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (H : TripartiteGraph X Y Z) : ℕ :=
  let _ := Classical.decPred fun p : X × Y × Z =>
    H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2
  ((Finset.univ : Finset (X × Y × Z)).filter fun p =>
    H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2).card

theorem TripartiteGraph.triangleCount_eq_card {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (H : TripartiteGraph X Y Z)
    [DecidablePred fun p : X × Y × Z =>
      H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2] :
    H.triangleCount = ((Finset.univ : Finset (X × Y × Z)).filter fun p =>
      H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2).card := by
  unfold TripartiteGraph.triangleCount
  exact congrArg Finset.card (Finset.filter_congr_decidable
    (Finset.univ : Finset (X × Y × Z))
    (fun p => H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2) _)

/-- Number of ordered target-`t` triangles `(x, y, z) ∈ X × Y × Z` in a finite tripartite graph. -/
@[expose] noncomputable def TripartiteGraph.targetTriangleCount {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W) (t : W) : ℕ :=
  let _ := Classical.decPred fun p : X × Y × Z =>
    H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2 ∧
      wtX p.1 + wtY p.2.1 + wtZ p.2.2 = t
  ((Finset.univ : Finset (X × Y × Z)).filter fun p =>
    H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2 ∧
      wtX p.1 + wtY p.2.1 + wtZ p.2.2 = t).card

theorem TripartiteGraph.targetTriangleCount_eq_card {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W) (t : W)
    [DecidablePred fun p : X × Y × Z =>
      H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2 ∧
        wtX p.1 + wtY p.2.1 + wtZ p.2.2 = t] :
    H.targetTriangleCount wtX wtY wtZ t = ((Finset.univ : Finset (X × Y × Z)).filter fun p =>
      H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2 ∧
        wtX p.1 + wtY p.2.1 + wtZ p.2.2 = t).card := by
  unfold TripartiteGraph.targetTriangleCount
  exact congrArg Finset.card (Finset.filter_congr_decidable
    (Finset.univ : Finset (X × Y × Z))
    (fun p => H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2 ∧
      wtX p.1 + wtY p.2.1 + wtZ p.2.2 = t) _)

/-! ### Unordered Zero-Weight Triangles (Counting) and Subgraph Patterns -/

/-- The finite set of unordered triangles (`3`-cliques `s : Finset V`) of `G` whose node weights
sum to `t`. -/
@[expose] noncomputable def targetTriangleFinset {V W : Type*} [Fintype V]
    [AddCommMonoid W] (G : SimpleGraph V) (wt : V → W) (t : W) : Finset (Finset V) :=
  let _ := Classical.decPred fun s : Finset V => G.IsNClique 3 s ∧ ∑ v ∈ s, wt v = t
  Finset.univ.filter fun s : Finset V => G.IsNClique 3 s ∧ ∑ v ∈ s, wt v = t

theorem mem_targetTriangleFinset {V W : Type*} [Fintype V]
    [AddCommMonoid W] {G : SimpleGraph V} {wt : V → W} {t : W} {s : Finset V} :
    s ∈ targetTriangleFinset G wt t ↔ G.IsNClique 3 s ∧ ∑ v ∈ s, wt v = t := by
  unfold targetTriangleFinset
  simp

/-- The finite set of unordered zero-weight triangles in `(G, wt)`. -/
noncomputable abbrev zeroTriangleFinset {V W : Type*} [Fintype V]
    [AddCommMonoid W] (G : SimpleGraph V) (wt : V → W) : Finset (Finset V) :=
  targetTriangleFinset G wt 0

theorem mem_zeroTriangleFinset {V W : Type*} [Fintype V]
    [AddCommMonoid W] {G : SimpleGraph V} {wt : V → W} {s : Finset V} :
    s ∈ zeroTriangleFinset G wt ↔ G.IsNClique 3 s ∧ ∑ v ∈ s, wt v = 0 :=
  mem_targetTriangleFinset

/-- The number of unordered zero-weight triangles in `(G, wt)` (Section 4, "Counting Weighted
Triangles"). -/
@[expose] noncomputable def zeroTriangleCount {V W : Type*} [Fintype V]
    [AddCommMonoid W] (G : SimpleGraph V) (wt : V → W) : ℕ :=
  (zeroTriangleFinset G wt).card

theorem zeroTriangleCount_eq_card {V W : Type*} [Fintype V]
    [AddCommMonoid W] (G : SimpleGraph V) (wt : V → W) :
    zeroTriangleCount G wt = (zeroTriangleFinset G wt).card := rfl

/-- Existence of a copy of a fixed `k`-vertex pattern graph `H` in `G` (an injective graph
homomorphism `f : H →g G`, i.e., a subgraph isomorphic to `H`) whose vertex weights sum to `t`. -/
@[expose] def HasTargetWeightSubgraph {V W : Type*} [AddCommMonoid W] {k : ℕ}
    (G : SimpleGraph V) (wt : V → W) (H : SimpleGraph (Fin k)) (t : W) : Prop :=
  ∃ f : Fin k ↪ V, (∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v)) ∧
    ∑ i : Fin k, wt (f i) = t

/-- Existence of a zero-weight copy of a fixed `k`-vertex pattern graph `H` in `(G, wt)`
(Section 4, "Larger Subgraph Patterns"). -/
@[expose] def HasZeroWeightSubgraph {V W : Type*} [AddCommMonoid W] {k : ℕ}
    (G : SimpleGraph V) (wt : V → W) (H : SimpleGraph (Fin k)) : Prop :=
  HasTargetWeightSubgraph G wt H 0

/-! ### Assumption 2 (`assumption:monotone`) and Matrix Multiplication Exponent -/

/-- **Assumption 2** (`assumption:monotone`, `main.tex:384-388`):
`MM(n) / n^2` is nondecreasing in `n` (for `n ≥ 1`). -/
@[expose] def IsMMMonotone (MM : ℕ → ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → (MM a : ℝ) / (a : ℝ) ^ 2 ≤ (MM b : ℝ) / (b : ℝ) ^ 2

/-- Exact natural-number characterization of `IsMMMonotone`: `MM a * b^2 ≤ MM b * a^2` for all
`1 ≤ a ≤ b`. -/
theorem isMMMonotone_iff_nat {MM : ℕ → ℕ} :
    IsMMMonotone MM ↔ ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → MM a * b ^ 2 ≤ MM b * a ^ 2 := by
  constructor
  · intro h a b ha hab
    have hR := h ha hab
    have ha_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab)
      positivity
    rw [div_le_div_iff₀ ha_pos hb_pos] at hR
    exact_mod_cast hR
  · intro h a b ha hab
    have ha_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab)
      positivity
    rw [div_le_div_iff₀ ha_pos hb_pos]
    exact_mod_cast h ha hab

/-- Key inequality used in the proof of Theorem 1 (`main.tex:463-464`):
under `IsMMMonotone MM`, `(n / f) * MM(f) ≤ f * (MM(n) / n)` for `1 ≤ f ≤ n`. -/
theorem IsMMMonotone.div_mul_le {MM : ℕ → ℕ} (hMM : IsMMMonotone MM)
    {f n : ℕ} (hf : 1 ≤ f) (hfn : f ≤ n) :
    ((n : ℝ) / (f : ℝ)) * (MM f : ℝ) ≤ (f : ℝ) * ((MM n : ℝ) / (n : ℝ)) := by
  have hnat : MM f * n ^ 2 ≤ MM n * f ^ 2 := isMMMonotone_iff_nat.mp hMM hf hfn
  have hR : (MM f : ℝ) * (n : ℝ) ^ 2 ≤ (MM n : ℝ) * (f : ℝ) ^ 2 := by exact_mod_cast hnat
  have hf_pos : (0 : ℝ) < f := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := hf.trans hfn
    positivity
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hf_pos hn_pos]
  nlinarith

/-- Integer floor form of `IsMMMonotone.div_mul_le`:
for `1 ≤ f ≤ n`, `(n / f) * MM(f) * n ≤ f * MM(n)`. -/
theorem IsMMMonotone.natDiv_mul_le {MM : ℕ → ℕ} (hMM : IsMMMonotone MM)
    {f n : ℕ} (hf : 1 ≤ f) (hfn : f ≤ n) :
    (n / f) * MM f * n ≤ f * MM n := by
  have hnat : MM f * n ^ 2 ≤ MM n * f ^ 2 := isMMMonotone_iff_nat.mp hMM hf hfn
  have hdiv : (n / f) * f ≤ n := Nat.div_mul_le_self n f
  have h1 : (n / f) * MM f * n * f ≤ f * MM n * f := by
    calc (n / f) * MM f * n * f = ((n / f) * f) * (MM f * n) := by ring
      _ ≤ n * (MM f * n) := Nat.mul_le_mul_right _ hdiv
      _ = MM f * n ^ 2 := by ring
      _ ≤ MM n * f ^ 2 := hnat
      _ = f * MM n * f := by ring
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-- Under `IsMMMonotone MM` and `1 ≤ MM 1`, we automatically have `n^2 ≤ MM n` for all `n ≥ 1`. -/
theorem IsMMMonotone.sq_le {MM : ℕ → ℕ} (hMM : IsMMMonotone MM)
    (h1 : 1 ≤ MM 1) {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ MM n := by
  have h := isMMMonotone_iff_nat.mp hMM le_rfl hn
  nlinarith

/-- Under `IsMMMonotone MM`, `MM` itself is nondecreasing on `n ≥ 1`. -/
theorem IsMMMonotone.mono {MM : ℕ → ℕ} (hMM : IsMMMonotone MM)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : MM a ≤ MM b := by
  have h := isMMMonotone_iff_nat.mp hMM ha hab
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have ha2 : 0 < a ^ 2 := by positivity
  nlinarith

/-- Verification of Footnote 1 (`main.tex:387`): every runtime of the form
`n^α * (log n + 1)^β` with `α ≥ 2`, `β ≥ 0` has `(runtime n) / n^2` nondecreasing for `n ≥ 1`. -/
theorem rpow_mul_log_div_sq_mono {α β : ℝ} (hα : 2 ≤ α) (hβ : 0 ≤ β)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) ^ α * (Real.log (a : ℝ) + 1) ^ β) / (a : ℝ) ^ 2 ≤
      ((b : ℝ) ^ α * (Real.log (b : ℝ) + 1) ^ β) / (b : ℝ) ^ 2 := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by
    have : 1 ≤ b := ha.trans hab
    positivity
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog_a : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1
  have hlog_le : Real.log (a : ℝ) + 1 ≤ Real.log (b : ℝ) + 1 := by
    linarith [Real.log_le_log ha_pos habR]
  have hrpow_a : (a : ℝ) ^ α / (a : ℝ) ^ 2 = (a : ℝ) ^ (α - 2) := by
    rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_sub ha_pos]; norm_num
  have hrpow_b : (b : ℝ) ^ α / (b : ℝ) ^ 2 = (b : ℝ) ^ (α - 2) := by
    rw [← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_sub hb_pos]; norm_num
  rw [mul_div_right_comm, mul_div_right_comm, hrpow_a, hrpow_b]
  exact mul_le_mul
    (Real.rpow_le_rpow ha_pos.le habR (by linarith))
    (Real.rpow_le_rpow (by linarith) hlog_le hβ)
    (by positivity)
    (by positivity)

/-- Counterexample for Footnote 1 (`main.tex:387`): the source text writes `α, β ≥ 0`, whereas
`α ≥ 2` is necessary for `n^α (log n + 1)^β / n^2` to be nondecreasing on `n ≥ 1`. For any
`α < 2` and `β = 0` (in particular `α = 1, β = 0`), the value strictly decreases from `a = 1`
to `b = 2`. -/
theorem rpow_mul_log_div_sq_not_mono_of_lt_two {α : ℝ} (hα : α < 2) :
    ((2 : ℕ) : ℝ) ^ α * (Real.log ((2 : ℕ) : ℝ) + 1) ^ (0 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 <
      ((1 : ℕ) : ℝ) ^ α * (Real.log ((1 : ℕ) : ℝ) + 1) ^ (0 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 := by
  simp only [Nat.cast_ofNat, Real.rpow_zero, mul_one, Nat.cast_one, Real.one_rpow, one_pow,
    div_one]
  have hlt : (2 : ℝ) ^ α < (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  linarith

/-- Polynomial-exponent upper bound on matrix multiplication time (Remark in Section 1,
`main.tex:355-363`, and Section 4 "Sparse Graphs", `main.tex:535`): `MM(n) = O(n^ω)` for `ω ≥ 2`. -/
@[expose] def HasMMExponentBound (MM : ℕ → ℕ) (ω : ℝ) : Prop :=
  2 ≤ ω ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (MM n : ℝ) ≤ C * (n : ℝ) ^ ω

/-- The matrix multiplication exponent `ω` (Remark, `main.tex:356-360`): infimum of all `τ ≥ 2`
such that `MM(n) = O(n^τ)`. -/
@[expose] noncomputable def mmExponent (MM : ℕ → ℕ) : ℝ :=
  sInf {τ : ℝ | HasMMExponentBound MM τ}

theorem hasMMExponentBound_of_gt_mmExponent {MM : ℕ → ℕ}
    (hnonempty : {τ : ℝ | HasMMExponentBound MM τ}.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    HasMMExponentBound MM (mmExponent MM + ε) := by
  have hbdd : BddBelow {τ : ℝ | HasMMExponentBound MM τ} := ⟨2, fun _ h => h.1⟩
  have hlt : mmExponent MM < mmExponent MM + ε := by linarith
  obtain ⟨τ, hτ, hτ_lt⟩ := (csInf_lt_iff hbdd hnonempty).mp hlt
  obtain ⟨h2τ, C, hC, hbound⟩ := hτ
  refine ⟨by linarith, C, hC, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (MM n : ℝ) ≤ C * (n : ℝ) ^ τ := hbound n hn
    _ ≤ C * (n : ℝ) ^ (mmExponent MM + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hτ_lt.le) hC.le

end Papers.arxiv_2605_08588
