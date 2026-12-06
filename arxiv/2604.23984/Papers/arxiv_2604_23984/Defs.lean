module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Koshkarov, Nadia Tahiri,
   "Polynomial-time completion of phylogenetic tree sets", arXiv:2604.23984,
   https://arxiv.org/abs/2604.23984. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Phylogenetic Tree Set Completion

This module formalizes the foundational objects from Section 2 (`submission.tex:151-178`) of
Koshkarov and Tahiri, *Polynomial-time completion of phylogenetic tree sets*
(`arXiv:2604.23984`): rooted weighted leaf-labeled phylogenetic trees (`PhyloTree`), node
positions and DFS edge orderings, path distances (`distPos`, `leafDist`, Definition 5),
overlapping phylogenetic tree sets (`OverlappingTreeSet`, Definition 1), distinct-leaf subtrees
(`IsDistinctLeafSubtree`, Definition 2), maximal completion subtrees (`IsMCS`, Definition 3),
and subtree restriction / completed trees (`restrict`, `IsCompletedTree`, Definition 4).

## Main definitions

* `Papers.arxiv_2604_23984.PhyloTree`: rooted weighted leaf-labeled phylogenetic tree.
* `Papers.arxiv_2604_23984.PhyloTree.distPos`, `PhyloTree.leafDist`: pairwise path distances
  between nodes and leaves (Definition 5).
* `Papers.arxiv_2604_23984.OverlappingTreeSet`: overlapping set of rooted binary phylogenetic
  trees with strictly positive branch lengths and `|CL(𝒯)| ≥ 2` (Definition 1 and standing
  assumption).
* `Papers.arxiv_2604_23984.IsDistinctLeafSubtree`: rooted clade subtree of a source tree whose
  leaves are all missing from the target tree (Definition 2).
* `Papers.arxiv_2604_23984.IsMCS`: maximal completion subtree at frequency threshold `p` relative
  to uncovered set `U` (Definition 3).
* `Papers.arxiv_2604_23984.PhyloTree.restrict`, `IsCompletedTree`: induced subtree restriction
  and completed phylogenetic tree (Definition 4).

## Main results

* `Papers.arxiv_2604_23984.PhyloTree.IsBinary.nodeCount_eq`, `edgeCount_eq`: exact node count
  `2m - 1` and edge count `2m - 2` for rooted binary trees on `m` leaves.
* `Papers.arxiv_2604_23984.PhyloTree.distPos_symm`, `distPos_nonneg`, `leafDist_pos_of_ne`:
  metric properties of phylogenetic tree path distances.
-/

public section

namespace Papers.arxiv_2604_23984

/-! ### Rooted Weighted Leaf-Labeled Phylogenetic Trees -/

/-- A rooted weighted leaf-labeled phylogenetic tree (possibly multifurcating).
Each child edge carries a real branch length. -/
inductive PhyloTree (α : Type*) where
  | leaf (label : α) : PhyloTree α
  | node (children : List (ℝ × PhyloTree α)) : PhyloTree α

/-- A node address in a rooted tree, represented as the path of child indices from the root. -/
abbrev TreePos := List ℕ

namespace PhyloTree

variable {α : Type*}

/-- Helper bound for well-founded recursion on `PhyloTree.node`. -/
private theorem sizeOf_snd_lt_node {cs : List (ℝ × PhyloTree α)} {p : ℝ × PhyloTree α}
    (hp : p ∈ cs) : sizeOf p.2 < sizeOf (PhyloTree.node cs) := by
  have h1 : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2 < sizeOf p := by
    rcases p with ⟨w, t⟩
    simp only [Prod.mk.sizeOf_spec]
    omega
  simp only [PhyloTree.node.sizeOf_spec]
  omega

mutual
/-- List of all leaf labels in DFS left-to-right order. -/
@[expose] def leafList : PhyloTree α → List α
  | .leaf a => [a]
  | .node cs => leafListAux cs

/-- Helper collecting leaf lists over a list of weighted child subtrees. -/
@[expose] def leafListAux : List (ℝ × PhyloTree α) → List α
  | [] => []
  | (_, t) :: rest => leafList t ++ leafListAux rest
end

/-- The finite set of taxa (leaves) `L(T)` of a phylogenetic tree. -/
@[expose] def leaves [DecidableEq α] (T : PhyloTree α) : Finset α :=
  T.leafList.toFinset

/-- Every leaf label occurs at most once in `T`. -/
@[expose] def UniqueLeaves (T : PhyloTree α) : Prop :=
  T.leafList.Nodup

/-- All branch lengths in `T` are strictly positive. -/
@[expose] def HasPosBranches : PhyloTree α → Prop
  | .leaf _ => True
  | .node cs => ∀ p : ℝ × PhyloTree α, p ∈ cs → 0 < p.1 ∧ HasPosBranches p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node ‹_›

/-- All branch lengths in `T` are nonnegative. -/
@[expose] def HasNonnegBranches : PhyloTree α → Prop
  | .leaf _ => True
  | .node cs => ∀ p : ℝ × PhyloTree α, p ∈ cs → 0 ≤ p.1 ∧ HasNonnegBranches p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node ‹_›

/-- Every internal node has exactly two children (rooted binary phylogenetic tree). -/
@[expose] def IsBinary : PhyloTree α → Prop
  | .leaf _ => True
  | .node cs => cs.length = 2 ∧ ∀ p : ℝ × PhyloTree α, p ∈ cs → IsBinary p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node ‹_›

/-- Every internal node has at most two children (no multifurcations). -/
@[expose] def AtMostBinary : PhyloTree α → Prop
  | .leaf _ => True
  | .node cs => cs.length ≤ 2 ∧ ∀ p : ℝ × PhyloTree α, p ∈ cs → AtMostBinary p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node ‹_›

/-- Every internal node has at least two children (no unary or childless internal nodes). -/
@[expose] def IsProper : PhyloTree α → Prop
  | .leaf _ => True
  | .node cs => 2 ≤ cs.length ∧ ∀ p : ℝ × PhyloTree α, p ∈ cs → IsProper p.2
termination_by T => sizeOf T
decreasing_by exact sizeOf_snd_lt_node ‹_›

mutual
/-- Total number of nodes `|V(T)|` in `T`. -/
@[expose] def nodeCount : PhyloTree α → ℕ
  | .leaf _ => 1
  | .node cs => 1 + nodeCountAux cs

/-- Sum of node counts over a list of weighted children. -/
@[expose] def nodeCountAux : List (ℝ × PhyloTree α) → ℕ
  | [] => 0
  | (_, t) :: rest => nodeCount t + nodeCountAux rest
end

/-- Total number of edges `|E(T)|` in `T`. -/
@[expose] def edgeCount (T : PhyloTree α) : ℕ :=
  T.nodeCount - 1

/-- Every leaf trivially has strictly positive branch lengths. -/
theorem hasPosBranches_leaf (a : α) : (PhyloTree.leaf a).HasPosBranches := by
  rw [HasPosBranches]; trivial

/-- Characterization of `HasPosBranches` on an internal node. -/
theorem hasPosBranches_node_iff (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).HasPosBranches ↔ ∀ p ∈ cs, 0 < p.1 ∧ p.2.HasPosBranches := by
  rw [HasPosBranches]

/-- Every leaf trivially has nonnegative branch lengths. -/
theorem hasNonnegBranches_leaf (a : α) : (PhyloTree.leaf a).HasNonnegBranches := by
  rw [HasNonnegBranches]; trivial

/-- Characterization of `HasNonnegBranches` on an internal node. -/
theorem hasNonnegBranches_node_iff (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).HasNonnegBranches ↔ ∀ p ∈ cs, 0 ≤ p.1 ∧ p.2.HasNonnegBranches := by
  rw [HasNonnegBranches]

/-- Every leaf is trivially binary. -/
theorem isBinary_leaf (a : α) : (PhyloTree.leaf a).IsBinary := by
  rw [IsBinary]; trivial

/-- Characterization of `IsBinary` on an internal node. -/
theorem isBinary_node_iff (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).IsBinary ↔ cs.length = 2 ∧ ∀ p ∈ cs, p.2.IsBinary := by
  rw [IsBinary]

/-- Every leaf is trivially at-most-binary. -/
theorem atMostBinary_leaf (a : α) : (PhyloTree.leaf a).AtMostBinary := by
  rw [AtMostBinary]; trivial

/-- Characterization of `AtMostBinary` on an internal node. -/
theorem atMostBinary_node_iff (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).AtMostBinary ↔ cs.length ≤ 2 ∧ ∀ p ∈ cs, p.2.AtMostBinary := by
  rw [AtMostBinary]

/-- Every leaf is trivially proper. -/
theorem isProper_leaf (a : α) : (PhyloTree.leaf a).IsProper := by
  rw [IsProper]; trivial

/-- Characterization of `IsProper` on an internal node. -/
theorem isProper_node_iff (cs : List (ℝ × PhyloTree α)) :
    (PhyloTree.node cs).IsProper ↔ 2 ≤ cs.length ∧ ∀ p ∈ cs, p.2.IsProper := by
  rw [IsProper]

/-- Strictly positive branch lengths imply nonnegative branch lengths. -/
theorem HasPosBranches.hasNonnegBranches {T : PhyloTree α} (h : T.HasPosBranches) :
    T.HasNonnegBranches := by
  match T with
  | .leaf _ => simp [HasNonnegBranches]
  | .node cs =>
    rw [HasNonnegBranches]
    rw [HasPosBranches] at h
    intro p hp
    exact ⟨le_of_lt (h p hp).1, (h p hp).2.hasNonnegBranches⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-- Every rooted binary tree is proper (every internal node has at least 2 children). -/
theorem IsBinary.isProper {T : PhyloTree α} (h : T.IsBinary) : T.IsProper := by
  match T with
  | .leaf _ => simp [IsProper]
  | .node cs =>
    rw [IsProper]
    rw [IsBinary] at h
    exact ⟨by omega, fun p hp => (h.2 p hp).isProper⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-- Every rooted binary tree has at most two children per internal node. -/
theorem IsBinary.atMostBinary {T : PhyloTree α} (h : T.IsBinary) : T.AtMostBinary := by
  match T with
  | .leaf _ => simp [AtMostBinary]
  | .node cs =>
    rw [AtMostBinary]
    rw [IsBinary] at h
    exact ⟨by omega, fun p hp => (h.2 p hp).atMostBinary⟩
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hp

/-- Every tree has at least one node. -/
theorem one_le_nodeCount (T : PhyloTree α) : 1 ≤ T.nodeCount := by
  cases T <;> simp [nodeCount]

/-- `edgeCount T + 1 = nodeCount T`. -/
theorem edgeCount_add_one (T : PhyloTree α) : T.edgeCount + 1 = T.nodeCount := by
  have h := one_le_nodeCount T
  unfold edgeCount
  omega

/-- Membership in `leafListAux`. -/
theorem mem_leafListAux_iff {cs : List (ℝ × PhyloTree α)} {a : α} :
    a ∈ leafListAux cs ↔ ∃ p ∈ cs, a ∈ p.2.leafList := by
  induction cs with
  | nil => simp [leafListAux]
  | cons p rest ih =>
    rcases p with ⟨w, t⟩
    simp [leafListAux, ih]

/-- Membership in `leaves` of an internal node. -/
theorem mem_leaves_node_iff [DecidableEq α] {cs : List (ℝ × PhyloTree α)} {a : α} :
    a ∈ (PhyloTree.node cs).leaves ↔ ∃ p ∈ cs, a ∈ p.2.leaves := by
  simp [leaves, leafList, mem_leafListAux_iff]

/-- Every proper tree has at least one leaf. -/
theorem IsProper.leafList_nonempty {T : PhyloTree α} (h : T.IsProper) : T.leafList ≠ [] := by
  match T with
  | .leaf a => simp [leafList]
  | .node [] => simp [IsProper] at h
  | .node ((w, t) :: rest) =>
    rw [IsProper] at h
    have ht := (h.2 (w, t) List.mem_cons_self).leafList_nonempty
    simp [leafList, leafListAux, ht]
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node (p := (w, t)) List.mem_cons_self

/-- Every proper tree has nonempty leaf set. -/
theorem IsProper.leaves_nonempty [DecidableEq α] {T : PhyloTree α} (h : T.IsProper) :
    T.leaves.Nonempty := by
  have hne := h.leafList_nonempty
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil T.leafList hne
  exact ⟨a, List.mem_toFinset.mpr ha⟩

/-- A rooted binary tree on `m` leaves has `2m - 1` nodes
(`nodeCount + 1 = 2 * leafList.length`). -/
theorem IsBinary.nodeCount_add_one_eq {T : PhyloTree α} (h : T.IsBinary) :
    T.nodeCount + 1 = 2 * T.leafList.length := by
  match T with
  | .leaf a => simp [nodeCount, leafList]
  | .node [] => simp [IsBinary] at h
  | .node [_] => simp [IsBinary] at h
  | .node [(w₁, t₁), (w₂, t₂)] =>
    rw [IsBinary] at h
    have h1 := (h.2 (w₁, t₁) (by simp)).nodeCount_add_one_eq
    have h2 := (h.2 (w₂, t₂) (by simp)).nodeCount_add_one_eq
    dsimp only at h1 h2
    simp only [nodeCount, nodeCountAux, leafList, leafListAux, List.length_append,
      List.append_nil, add_zero]
    omega
  | .node (_ :: _ :: _ :: _) => simp [IsBinary] at h
termination_by sizeOf T
decreasing_by
  · exact sizeOf_snd_lt_node (p := (w₁, t₁)) (by simp)
  · exact sizeOf_snd_lt_node (p := (w₂, t₂)) (by simp)

/-- A rooted binary tree with unique leaves has `nodeCount = 2 * leaves.card - 1`. -/
theorem IsBinary.nodeCount_eq [DecidableEq α] {T : PhyloTree α}
    (hb : T.IsBinary) (hu : T.UniqueLeaves) :
    T.nodeCount = 2 * T.leaves.card - 1 := by
  have h1 := hb.nodeCount_add_one_eq
  have h2 : T.leaves.card = T.leafList.length := List.toFinset_card_of_nodup hu
  omega

/-- A rooted binary tree with unique leaves has `edgeCount = 2 * leaves.card - 2`. -/
theorem IsBinary.edgeCount_eq [DecidableEq α] {T : PhyloTree α}
    (hb : T.IsBinary) (hu : T.UniqueLeaves) :
    T.edgeCount = 2 * T.leaves.card - 2 := by
  have h1 := hb.nodeCount_eq hu
  have h2 := edgeCount_add_one T
  omega

/-- Number of internal nodes in a rooted binary tree is at most `leaves.card - 1`. -/
theorem IsBinary.internalCount_le [DecidableEq α] {T : PhyloTree α}
    (hb : T.IsBinary) (hu : T.UniqueLeaves) :
    T.nodeCount - T.leaves.card ≤ T.leaves.card - 1 := by
  have h1 := hb.nodeCount_eq hu
  omega

/-! ### Positions, DFS Edges, Subtrees, and Distances (Definition 5) -/

/-- Retrieve the rooted subtree at node position `p`, if `p` is valid in `T`. -/
@[expose] def subtreeAt : PhyloTree α → TreePos → Option (PhyloTree α)
  | T, [] => some T
  | .leaf _, _ :: _ => none
  | .node cs, k :: rest =>
    match cs[k]? with
    | none => none
    | some (_, child) => subtreeAt child rest

/-- Length of the incoming branch to node position `p` (`0` for the root or invalid positions). -/
@[expose] def edgeLen : PhyloTree α → TreePos → ℝ
  | _, [] => 0
  | .leaf _, _ :: _ => 0
  | .node cs, [k] =>
    match cs[k]? with
    | none => 0
    | some (w, _) => w
  | .node cs, k :: j :: rest =>
    match cs[k]? with
    | none => 0
    | some (_, child) => edgeLen child (j :: rest)

/-- Distance from the root `[]` to position `p` along the unique downward path. -/
@[expose] def rootDistPos : PhyloTree α → TreePos → ℝ
  | _, [] => 0
  | .leaf _, _ :: _ => 0
  | .node cs, k :: rest =>
    match cs[k]? with
    | none => 0
    | some (w, child) => w + rootDistPos child rest

mutual
/-- All valid node positions in DFS pre-order. -/
@[expose] def dfsPositions : PhyloTree α → List TreePos
  | .leaf _ => [[]]
  | .node cs => [] :: dfsPositionsAux 0 cs

/-- Helper collecting DFS positions of child subtrees starting at index `idx`. -/
@[expose] def dfsPositionsAux (idx : ℕ) : List (ℝ × PhyloTree α) → List TreePos
  | [] => []
  | (_, t) :: rest =>
    (dfsPositions t).map (idx :: ·) ++ dfsPositionsAux (idx + 1) rest
end

/-- All valid non-root node positions (identifying the edges `E(T)`) in DFS order. -/
@[expose] def dfsEdges (T : PhyloTree α) : List TreePos :=
  T.dfsPositions.tail

mutual
/-- Unique DFS position of a leaf label `a` in `T`, if present. -/
@[expose] def leafPos [DecidableEq α] (a : α) : PhyloTree α → Option TreePos
  | .leaf b => if b = a then some [] else none
  | .node cs => leafPosAux a 0 cs

/-- Helper searching for leaf `a` among child subtrees starting at index `idx`. -/
@[expose] def leafPosAux [DecidableEq α] (a : α) (idx : ℕ) :
    List (ℝ × PhyloTree α) → Option TreePos
  | [] => none
  | (_, t) :: rest =>
    match leafPos a t with
    | some p => some (idx :: p)
    | none => leafPosAux a (idx + 1) rest
end

/-- Longest common prefix of two node positions (their lowest common ancestor position). -/
@[expose] def commonPrefix : TreePos → TreePos → TreePos
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

/-- Distance between two node positions `p` and `q` in `T` (Definition 5, `submission.tex:176-178`).
Equals the sum of branch lengths along the unique path between `p` and `q`. -/
@[expose] def distPos (T : PhyloTree α) (p q : TreePos) : ℝ :=
  T.rootDistPos p + T.rootDistPos q - 2 * T.rootDistPos (commonPrefix p q)

/-- Pairwise distance `d^(T)(a, b)` between two leaves `a, b ∈ L(T)` (Definition 5). -/
@[expose] def leafDist [DecidableEq α] (T : PhyloTree α) (a b : α) : ℝ :=
  match T.leafPos a, T.leafPos b with
  | some p, some q => T.distPos p q
  | _, _ => 0

/-- `commonPrefix` is symmetric. -/
theorem commonPrefix_comm (p q : TreePos) : commonPrefix p q = commonPrefix q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      simp only [commonPrefix]
      by_cases h : a = b
      · subst h; simp [ih]
      · have h' : b ≠ a := Ne.symm h
        simp [h, h']

/-- `commonPrefix p p = p`. -/
@[simp] theorem commonPrefix_self (p : TreePos) : commonPrefix p p = p := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [commonPrefix, ih]

/-- `commonPrefix p q` is a prefix of `p`. -/
theorem commonPrefix_prefix_left (p q : TreePos) : commonPrefix p q <+: p := by
  induction p generalizing q with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases q with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix]
      split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

/-- `commonPrefix p q` is a prefix of `q`. -/
theorem commonPrefix_prefix_right (p q : TreePos) : commonPrefix p q <+: q := by
  rw [commonPrefix_comm]
  exact commonPrefix_prefix_left q p

/-- If `p <+: q` and `q` is valid in `T`, then `rootDistPos T p ≤ rootDistPos T q` under
nonnegative branches. -/
theorem rootDistPos_mono_of_prefix {T : PhyloTree α} (hnn : T.HasNonnegBranches)
    {p q : TreePos} (hpre : p <+: q) (hq : (T.subtreeAt q).isSome) :
    T.rootDistPos p ≤ T.rootDistPos q := by
  match T, p, q with
  | _, [], [] => simp [rootDistPos]
  | .leaf _, [], _ :: _ => simp [subtreeAt] at hq
  | .node cs, [], k :: rest =>
    rw [HasNonnegBranches] at hnn
    simp only [subtreeAt] at hq
    cases hget : cs[k]? with
    | none => simp [hget] at hq
    | some pair =>
      rcases pair with ⟨w, child⟩
      simp only [hget] at hq
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      have hw : 0 ≤ w := (hnn (w, child) hmem).1
      have hc : child.HasNonnegBranches := (hnn (w, child) hmem).2
      have hsub := rootDistPos_mono_of_prefix hc (List.nil_prefix (l := rest)) hq
      simp only [rootDistPos, hget] at hsub ⊢
      linarith
  | .leaf _, _ :: _, [] =>
    rcases hpre with ⟨t, ht⟩
    cases ht
  | .leaf _, _ :: _, _ :: _ => simp [subtreeAt] at hq
  | .node _, _ :: _, [] =>
    rcases hpre with ⟨t, ht⟩
    cases ht
  | .node cs, a :: as, b :: bs =>
    have hab : a = b := (List.cons_prefix_cons.mp hpre).1
    have hpre' : as <+: bs := (List.cons_prefix_cons.mp hpre).2
    subst hab
    rw [HasNonnegBranches] at hnn
    simp only [subtreeAt] at hq
    cases hget : cs[a]? with
    | none => simp [hget] at hq
    | some pair =>
      rcases pair with ⟨w, child⟩
      simp only [hget] at hq
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      have hc : child.HasNonnegBranches := (hnn (w, child) hmem).2
      have hsub := rootDistPos_mono_of_prefix hc hpre' hq
      simp only [rootDistPos, hget]
      linarith
termination_by sizeOf T
decreasing_by
  · exact sizeOf_snd_lt_node hmem
  · exact sizeOf_snd_lt_node hmem

/-- Strict monotonicity of `rootDistPos` along strict prefixes under strictly positive branches. -/
theorem rootDistPos_lt_of_strict_prefix {T : PhyloTree α} (hpos : T.HasPosBranches)
    {p q : TreePos} (hpre : p <+: q) (hne : p ≠ q) (hq : (T.subtreeAt q).isSome) :
    T.rootDistPos p < T.rootDistPos q := by
  match T, p, q with
  | _, [], [] => exact absurd rfl hne
  | .leaf _, [], _ :: _ => simp [subtreeAt] at hq
  | .node cs, [], k :: rest =>
    rw [HasPosBranches] at hpos
    simp only [subtreeAt] at hq
    cases hget : cs[k]? with
    | none => simp [hget] at hq
    | some pair =>
      rcases pair with ⟨w, child⟩
      simp only [hget] at hq
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      have hw : 0 < w := (hpos (w, child) hmem).1
      have hc : child.HasPosBranches := (hpos (w, child) hmem).2
      have hsub := rootDistPos_mono_of_prefix hc.hasNonnegBranches (List.nil_prefix (l := rest)) hq
      simp only [rootDistPos, hget] at hsub ⊢
      linarith
  | .leaf _, _ :: _, [] =>
    rcases hpre with ⟨t, ht⟩
    cases ht
  | .leaf _, _ :: _, _ :: _ => simp [subtreeAt] at hq
  | .node _, _ :: _, [] =>
    rcases hpre with ⟨t, ht⟩
    cases ht
  | .node cs, a :: as, b :: bs =>
    have hab : a = b := (List.cons_prefix_cons.mp hpre).1
    have hpre' : as <+: bs := (List.cons_prefix_cons.mp hpre).2
    subst hab
    have hne' : as ≠ bs := fun h => hne (congrArg (a :: ·) h)
    rw [HasPosBranches] at hpos
    simp only [subtreeAt] at hq
    cases hget : cs[a]? with
    | none => simp [hget] at hq
    | some pair =>
      rcases pair with ⟨w, child⟩
      simp only [hget] at hq
      have hmem : (w, child) ∈ cs := List.mem_of_getElem? hget
      have hc : child.HasPosBranches := (hpos (w, child) hmem).2
      have hsub := rootDistPos_lt_of_strict_prefix hc hpre' hne' hq
      simp only [rootDistPos, hget]
      linarith
termination_by sizeOf T
decreasing_by exact sizeOf_snd_lt_node hmem

/-- Node distance is symmetric. -/
theorem distPos_symm (T : PhyloTree α) (p q : TreePos) : T.distPos p q = T.distPos q p := by
  unfold distPos
  rw [commonPrefix_comm]
  ring

/-- Distance from a node to itself is zero. -/
@[simp] theorem distPos_self (T : PhyloTree α) (p : TreePos) : T.distPos p p = 0 := by
  unfold distPos
  simp [commonPrefix_self]
  ring

/-- Distance from the root to `p` equals `rootDistPos T p`. -/
@[simp] theorem distPos_nil_left (T : PhyloTree α) (p : TreePos) :
    T.distPos [] p = T.rootDistPos p := by
  unfold distPos
  simp [commonPrefix, rootDistPos]

/-- Distance between valid positions is nonnegative under nonnegative branches. -/
theorem distPos_nonneg {T : PhyloTree α} (hnn : T.HasNonnegBranches)
    {p q : TreePos} (hp : (T.subtreeAt p).isSome) (hq : (T.subtreeAt q).isSome) :
    0 ≤ T.distPos p q := by
  unfold distPos
  have h1 := rootDistPos_mono_of_prefix hnn (commonPrefix_prefix_left p q) hp
  have h2 := rootDistPos_mono_of_prefix hnn (commonPrefix_prefix_right p q) hq
  linarith

/-- Distance between distinct valid positions is strictly positive under positive branches. -/
theorem distPos_pos_of_ne {T : PhyloTree α} (hpos : T.HasPosBranches)
    {p q : TreePos} (hp : (T.subtreeAt p).isSome) (hq : (T.subtreeAt q).isSome)
    (hne : p ≠ q) : 0 < T.distPos p q := by
  unfold distPos
  have hnn := hpos.hasNonnegBranches
  by_cases h1 : commonPrefix p q = p
  · have h2 : commonPrefix p q ≠ q := fun heq => hne (h1.symm.trans heq)
    have hlt := rootDistPos_lt_of_strict_prefix hpos (commonPrefix_prefix_right p q) h2 hq
    rw [h1] at hlt ⊢
    linarith
  · have hlt := rootDistPos_lt_of_strict_prefix hpos (commonPrefix_prefix_left p q) h1 hp
    have hle := rootDistPos_mono_of_prefix hnn (commonPrefix_prefix_right p q) hq
    linarith

mutual
/-- The number of DFS positions equals `nodeCount`. -/
theorem dfsPositions_length (T : PhyloTree α) : T.dfsPositions.length = T.nodeCount := by
  match T with
  | .leaf _ => simp [dfsPositions, nodeCount]
  | .node cs =>
    simp only [dfsPositions, nodeCount, List.length_cons, dfsPositionsAux_length]
    omega

/-- Auxiliary length lemma for `dfsPositionsAux`. -/
private theorem dfsPositionsAux_length (idx : ℕ) (cs : List (ℝ × PhyloTree α)) :
    (dfsPositionsAux idx cs).length = nodeCountAux cs := by
  match cs with
  | [] => simp [dfsPositionsAux, nodeCountAux]
  | (_, t) :: rest =>
    simp [dfsPositionsAux, nodeCountAux, dfsPositions_length t,
      dfsPositionsAux_length (idx + 1) rest]
end

/-- The number of DFS edges equals `edgeCount`. -/
theorem dfsEdges_length (T : PhyloTree α) : T.dfsEdges.length = T.edgeCount := by
  simp [dfsEdges, edgeCount, dfsPositions_length]

mutual
/-- `leafPos a T` succeeds iff `a ∈ T.leafList`. -/
theorem leafPos_isSome_iff [DecidableEq α] (a : α) (T : PhyloTree α) :
    (T.leafPos a).isSome ↔ a ∈ T.leafList := by
  match T with
  | .leaf b =>
    by_cases h : b = a
    · subst h; simp [leafPos, leafList]
    · simp [leafPos, leafList, h, Ne.symm h]
  | .node cs =>
    simpa [leafPos, leafList] using leafPosAux_isSome_iff a 0 cs

/-- Auxiliary lemma for `leafPosAux`. -/
private theorem leafPosAux_isSome_iff [DecidableEq α] (a : α) (idx : ℕ)
    (cs : List (ℝ × PhyloTree α)) :
    (leafPosAux a idx cs).isSome ↔ a ∈ leafListAux cs := by
  match cs with
  | [] => simp [leafPosAux, leafListAux]
  | (_, t) :: rest =>
    simp only [leafPosAux, leafListAux, List.mem_append]
    cases hlp : leafPos a t with
    | some pos =>
      have ha : a ∈ t.leafList := (leafPos_isSome_iff a t).mp (by simp [hlp])
      simp [ha]
    | none =>
      have hna : a ∉ t.leafList := fun ha => by
        have := (leafPos_isSome_iff a t).mpr ha
        simp [hlp] at this
      simp [hna, leafPosAux_isSome_iff a (idx + 1) rest]
end

mutual
/-- Whenever `T.leafPos a = some p`, we have `T.subtreeAt p = some (.leaf a)`. -/
theorem subtreeAt_leafPos [DecidableEq α] {a : α} {T : PhyloTree α} {p : TreePos}
    (h : T.leafPos a = some p) : T.subtreeAt p = some (.leaf a) := by
  match T with
  | .leaf b =>
    simp only [leafPos] at h
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Option.some.injEq] at h
      subst hba
      subst h
      rfl
    · simp [hba] at h
  | .node cs =>
    obtain ⟨k, q, rfl, w, t, hget, hsub⟩ := subtreeAt_leafPosAux 0 cs h
    simp [subtreeAt, hget, hsub]

/-- Auxiliary lemma for `subtreeAt_leafPos`. -/
private theorem subtreeAt_leafPosAux [DecidableEq α] {a : α} (idx : ℕ)
    (cs : List (ℝ × PhyloTree α)) {p : TreePos} (hp : leafPosAux a idx cs = some p) :
    ∃ k q, p = (idx + k) :: q ∧
      ∃ w t, cs[k]? = some (w, t) ∧ t.subtreeAt q = some (.leaf a) := by
  match cs with
  | [] => simp [leafPosAux] at hp
  | (w, t) :: rest =>
    simp only [leafPosAux] at hp
    cases hlp : leafPos a t with
    | some q =>
      rw [hlp] at hp
      injection hp with hp'
      exact ⟨0, q, by simpa using hp'.symm, w, t, by simp, subtreeAt_leafPos hlp⟩
    | none =>
      rw [hlp] at hp
      obtain ⟨k, q, hp', w', t', hget, hsub⟩ := subtreeAt_leafPosAux (idx + 1) rest hp
      refine ⟨k + 1, q, ?_, w', t', by simpa using hget, hsub⟩
      rw [hp']
      congr 1
      omega
end

/-- `leafDist` is symmetric. -/
theorem leafDist_symm [DecidableEq α] (T : PhyloTree α) (a b : α) :
    T.leafDist a b = T.leafDist b a := by
  unfold leafDist
  cases T.leafPos a <;> cases T.leafPos b <;> simp [distPos_symm]

/-- `leafDist T a a = 0`. -/
@[simp] theorem leafDist_self [DecidableEq α] (T : PhyloTree α) (a : α) :
    T.leafDist a a = 0 := by
  unfold leafDist
  cases T.leafPos a <;> simp

/-- `leafDist` is nonnegative under nonnegative branches. -/
theorem leafDist_nonneg [DecidableEq α] {T : PhyloTree α} (hnn : T.HasNonnegBranches) (a b : α) :
    0 ≤ T.leafDist a b := by
  unfold leafDist
  cases h1 : T.leafPos a with
  | none => exact le_rfl
  | some p =>
    cases h2 : T.leafPos b with
    | none => exact le_rfl
    | some q =>
      exact distPos_nonneg hnn (by simp [subtreeAt_leafPos h1]) (by simp [subtreeAt_leafPos h2])

/-- `leafDist` between distinct leaves of `T` is strictly positive under positive branches. -/
theorem leafDist_pos_of_ne [DecidableEq α] {T : PhyloTree α} (hpos : T.HasPosBranches)
    {a b : α} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hne : a ≠ b) :
    0 < T.leafDist a b := by
  have ha' : (T.leafPos a).isSome := (leafPos_isSome_iff a T).mpr (List.mem_toFinset.mp ha)
  have hb' : (T.leafPos b).isSome := (leafPos_isSome_iff b T).mpr (List.mem_toFinset.mp hb)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ha'
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hb'
  have hpq : p ≠ q := by
    intro heq
    subst heq
    have h1 := subtreeAt_leafPos hp
    have h2 := subtreeAt_leafPos hq
    rw [h1] at h2
    injection h2 with h3
    injection h3 with h4
    exact hne h4
  unfold leafDist
  rw [hp, hq]
  exact distPos_pos_of_ne hpos (by simp [subtreeAt_leafPos hp]) (by simp [subtreeAt_leafPos hq]) hpq

/-! ### Clades and Induced Subtree Restriction (Definition 4) -/

mutual
/-- The finite set of all clades (leaf sets of rooted subtrees) of `T`. -/
@[expose] def clades [DecidableEq α] : PhyloTree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node cs => insert (PhyloTree.node cs).leaves (cladesAux cs)

/-- Helper collecting clades over child subtrees. -/
@[expose] def cladesAux [DecidableEq α] : List (ℝ × PhyloTree α) → Finset (Finset α)
  | [] => ∅
  | (_, t) :: rest => clades t ∪ cladesAux rest
end

/-- Non-trivial internal clades (splits) of `T`: proper clades with at least 2 leaves. -/
@[expose] def internalClades [DecidableEq α] (T : PhyloTree α) : Finset (Finset α) :=
  T.clades.filter fun C => 2 ≤ C.card ∧ C ≠ T.leaves

mutual
/-- Restrict `T` to leaf subset `A`, suppressing unary internal nodes by summing branch lengths.
Returns `some (extraLen, T')` if `T` contains at least one leaf in `A`. -/
@[expose] def restrictAux [DecidableEq α] (A : Finset α) :
    PhyloTree α → Option (ℝ × PhyloTree α)
  | .leaf a => if a ∈ A then some (0, .leaf a) else none
  | .node cs =>
    let kept := restrictList A cs
    match kept with
    | [] => none
    | [(w, t)] => some (w, t)
    | _ => some (0, .node kept)

/-- Helper restricting a list of weighted children to `A`. -/
@[expose] def restrictList [DecidableEq α] (A : Finset α) :
    List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α)
  | [] => []
  | (w, t) :: rest =>
    match restrictAux A t with
    | none => restrictList A rest
    | some (extra, t') => (w + extra, t') :: restrictList A rest
end

/-- The induced rooted subtree `T|_A` obtained by restricting `T` to taxa in `A`. -/
@[expose] def restrict [DecidableEq α] (T : PhyloTree α) (A : Finset α) : Option (PhyloTree α) :=
  (restrictAux A T).map Prod.snd

mutual
/-- Restricting a proper tree `S` to any superset `A ⊇ S.leaves` returns `some (0, S)`. -/
theorem IsProper.restrictAux_of_subset [DecidableEq α] {S : PhyloTree α} {A : Finset α}
    (hS : S.IsProper) (hsub : S.leaves ⊆ A) : S.restrictAux A = some (0, S) := by
  match S with
  | .leaf a =>
    have ha : a ∈ A := hsub (by simp [leaves, leafList])
    simp [restrictAux, ha]
  | .node cs =>
    rw [IsProper] at hS
    have hcs : restrictList A cs = cs :=
      restrictList_of_subset hS.2 (fun p hp => Finset.Subset.trans
        (fun x hx => mem_leaves_node_iff.mpr ⟨p, hp, hx⟩) hsub)
    simp only [restrictAux, hcs]
    rcases cs with _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩
    · simp at hS
    · simp at hS
    · rfl

/-- Auxiliary lemma for `restrictList` on subsets containing all child leaves. -/
private theorem restrictList_of_subset [DecidableEq α] {A : Finset α}
    {cs : List (ℝ × PhyloTree α)}
    (hl : ∀ p ∈ cs, p.2.IsProper) (hls : ∀ p ∈ cs, p.2.leaves ⊆ A) :
    restrictList A cs = cs := by
  match cs with
  | [] => rfl
  | (w, t) :: rest =>
    have ht := IsProper.restrictAux_of_subset (hl (w, t) (by simp)) (hls (w, t) (by simp))
    have hrest := restrictList_of_subset (cs := rest)
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => hls q (List.mem_cons_of_mem _ hq))
    simp [restrictList, ht, hrest]
end

/-- Restricting a proper tree to its own leaf set yields itself. -/
theorem IsProper.restrict_self [DecidableEq α] {T : PhyloTree α} (h : T.IsProper) :
    T.restrict T.leaves = some T := by
  simp [restrict, h.restrictAux_of_subset Finset.Subset.rfl]

mutual
/-- Rooted leaf-labeled tree isomorphism (structural equality up to permuting sibling lists). -/
inductive Isomorphic : PhyloTree α → PhyloTree α → Prop where
  | leaf (a : α) : Isomorphic (.leaf a) (.leaf a)
  | nodePerm {cs₁ cs₂ : List (ℝ × PhyloTree α)} :
      List.Perm cs₁ cs₂ → Isomorphic (.node cs₁) (.node cs₂)
  | nodeCongr {cs₁ cs₂ : List (ℝ × PhyloTree α)} :
      IsomorphicList cs₁ cs₂ → Isomorphic (.node cs₁) (.node cs₂)
  | trans {T₁ T₂ T₃ : PhyloTree α} :
      Isomorphic T₁ T₂ → Isomorphic T₂ T₃ → Isomorphic T₁ T₃

/-- Pointwise isomorphism on weighted child lists. -/
inductive IsomorphicList : List (ℝ × PhyloTree α) → List (ℝ × PhyloTree α) → Prop where
  | nil : IsomorphicList [] []
  | cons {w : ℝ} {t₁ t₂ : PhyloTree α} {r₁ r₂ : List (ℝ × PhyloTree α)} :
      Isomorphic t₁ t₂ → IsomorphicList r₁ r₂ → IsomorphicList ((w, t₁) :: r₁) ((w, t₂) :: r₂)
end

/-- `Isomorphic` is reflexive. -/
theorem Isomorphic.refl (T : PhyloTree α) : Isomorphic T T := by
  cases T with
  | leaf a => exact .leaf a
  | node cs => exact .nodePerm (List.Perm.refl cs)

end PhyloTree

/-! ### Overlapping Phylogenetic Tree Sets & Completion Subtrees (Definitions 1–4) -/

variable {α : Type*}

/-- Union of leaf sets `L(𝒯) = ⋃_{T ∈ 𝒯} L(T)` of a list of trees. -/
@[expose] def leafUnion [DecidableEq α] (trees : List (PhyloTree α)) : Finset α :=
  trees.foldr (fun T acc => T.leaves ∪ acc) ∅

/-- Intersection of leaf sets `CL(𝒯) = ⋂_{T ∈ 𝒯} L(T)` of a nonempty list of trees
(Definition 1, `submission.tex:155-158`). -/
@[expose] def commonLeaves [DecidableEq α] : List (PhyloTree α) → Finset α
  | [] => ∅
  | [T] => T.leaves
  | T :: rest => T.leaves ∩ commonLeaves rest

/-- Common leaves `CL(T_i, 𝒯') = L(T_i) ∩ ⋂_{T ∈ 𝒯'} L(T)` between `T_i` and source subset `𝒯'`
(Definition 1, `submission.tex:157`). -/
@[expose] def commonLeavesWith [DecidableEq α]
    (T : PhyloTree α) (sources : List (PhyloTree α)) : Finset α :=
  sources.foldr (fun S acc => S.leaves ∩ acc) T.leaves

/-- Membership in `leafUnion`. -/
theorem mem_leafUnion_iff [DecidableEq α] {trees : List (PhyloTree α)} {a : α} :
    a ∈ leafUnion trees ↔ ∃ T ∈ trees, a ∈ T.leaves := by
  induction trees with
  | nil => simp [leafUnion]
  | cons T rest ih =>
    simp only [leafUnion, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

/-- Membership in `commonLeaves` for a nonempty list of trees. -/
theorem mem_commonLeaves_iff [DecidableEq α] {trees : List (PhyloTree α)} (hne : trees ≠ [])
    {a : α} : a ∈ commonLeaves trees ↔ ∀ T ∈ trees, a ∈ T.leaves := by
  match trees with
  | [] => exact absurd rfl hne
  | [T] => simp [commonLeaves]
  | T :: T' :: rest =>
    have hne' : T' :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [commonLeaves, Finset.mem_inter, List.mem_cons, forall_eq_or_imp]
    rw [mem_commonLeaves_iff hne']
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Membership in `commonLeavesWith`. -/
theorem mem_commonLeavesWith_iff [DecidableEq α] {T : PhyloTree α}
    {sources : List (PhyloTree α)} {a : α} :
    a ∈ commonLeavesWith T sources ↔ a ∈ T.leaves ∧ ∀ S ∈ sources, a ∈ S.leaves := by
  induction sources with
  | nil => simp [commonLeavesWith]
  | cons S rest ih =>
    simp only [commonLeavesWith, List.foldr_cons, Finset.mem_inter, List.mem_cons,
      forall_eq_or_imp]
    change a ∈ S.leaves ∧ a ∈ commonLeavesWith T rest ↔ _
    rw [ih]
    tauto

/-- An overlapping phylogenetic tree set `𝒯 = {T₁, ..., Tₙ}` satisfying the standing assumptions
of Section 2 (`submission.tex:155-160`): all trees are rooted binary with unique leaf labels and
strictly positive branch lengths, and `|CL(𝒯)| ≥ 2`. -/
structure OverlappingTreeSet (α : Type*) [DecidableEq α] where
  /-- The collection of input rooted binary phylogenetic trees `T₁, ..., Tₙ`. -/
  trees : List (PhyloTree α)
  /-- The tree set is nonempty (`n ≥ 1`). -/
  nonempty : trees ≠ []
  /-- Every input tree is rooted binary. -/
  all_binary : ∀ T ∈ trees, T.IsBinary
  /-- Every input tree has unique leaf labels. -/
  all_unique : ∀ T ∈ trees, T.UniqueLeaves
  /-- Every input tree has strictly positive branch lengths. -/
  all_pos : ∀ T ∈ trees, T.HasPosBranches
  /-- Standing assumption (`submission.tex:160`): at least two leaves are common to all trees. -/
  commonLeaves_ge_two : 2 ≤ (commonLeaves trees).card

namespace OverlappingTreeSet

variable {α : Type*} [DecidableEq α]

/-- Number of trees `n = |𝒯|`. -/
@[expose] def size (𝒯 : OverlappingTreeSet α) : ℕ := 𝒯.trees.length

/-- Full taxon union `L(𝒯)`. -/
@[expose] def taxa (𝒯 : OverlappingTreeSet α) : Finset α := leafUnion 𝒯.trees

/-- Common leaves `CL(𝒯)` across all trees in `𝒯`. -/
@[expose] def CL (𝒯 : OverlappingTreeSet α) : Finset α := commonLeaves 𝒯.trees

/-- Target tree `T_i` at index `i`. -/
@[expose] def target (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : PhyloTree α :=
  𝒯.trees[i]

/-- Source tree indices `{1, ..., n} \ {i}`. -/
@[expose] def sourceIndices (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) :
    List (Fin 𝒯.trees.length) :=
  (List.finRange 𝒯.trees.length).filter (· ≠ i)

/-- Source trees `𝒯 \ {T_i}` as a list. -/
@[expose] def sources (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : List (PhyloTree α) :=
  (𝒯.sourceIndices i).map fun j => 𝒯.trees[j]

/-- Missing taxa `L^⊎(T_i) = L(𝒯) \ L(T_i)` for target tree `T_i`. -/
@[expose] def missingTaxa (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) : Finset α :=
  𝒯.taxa \ (𝒯.target i).leaves

/-- Common leaves `CL(𝒯)` is nonempty (Definition 1). -/
theorem CL_nonempty (𝒯 : OverlappingTreeSet α) : 𝒯.CL.Nonempty := by
  apply Finset.card_pos.mp
  change 0 < (commonLeaves 𝒯.trees).card
  have := 𝒯.commonLeaves_ge_two
  omega

/-- Every common leaf belongs to `CL(T_i, 𝒯')` for any sublist `𝒯'` of trees in `𝒯`. -/
theorem CL_subset_commonLeavesWith (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length)
    {sub : List (PhyloTree α)} (hsub : ∀ S ∈ sub, S ∈ 𝒯.trees) :
    𝒯.CL ⊆ commonLeavesWith (𝒯.target i) sub := by
  intro a ha
  rw [CL, mem_commonLeaves_iff 𝒯.nonempty] at ha
  rw [mem_commonLeavesWith_iff]
  exact ⟨ha _ (List.getElem_mem i.isLt), fun S hS => ha S (hsub S hS)⟩

/-- `|CL(T_i, 𝒯')| ≥ 2` for any subset `𝒯'` of source trees. -/
theorem two_le_card_commonLeavesWith (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length)
    {sub : List (PhyloTree α)} (hsub : ∀ S ∈ sub, S ∈ 𝒯.trees) :
    2 ≤ (commonLeavesWith (𝒯.target i) sub).card :=
  le_trans 𝒯.commonLeaves_ge_two (Finset.card_le_card (𝒯.CL_subset_commonLeavesWith i hsub))

end OverlappingTreeSet

/-- A distinct-leaf subtree for target tree `T_i` (Definition 2, `submission.tex:162-164`):
a rooted clade subtree `S` at position `p` of a source tree `T_j` (`j ≠ i`) whose leaf set lies
entirely inside `L^⊎(T_i) = L(𝒯) \ L(T_i)`. -/
@[expose] def IsDistinctLeafSubtree [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i j : Fin 𝒯.trees.length)
    (p : TreePos) (S : PhyloTree α) : Prop :=
  j ≠ i ∧ (𝒯.trees[j]).subtreeAt p = some S ∧ S.leaves ⊆ 𝒯.missingTaxa i

/-- The attachment node position `att(S)` of a non-root subtree at position `p`
(`submission.tex:170`): the parent node `p.dropLast` of `r_S = p`. -/
@[expose] def attPos (p : TreePos) : TreePos :=
  p.dropLast

/-- Every distinct-leaf subtree is a proper subtree (never rooted at `[]`), because every source
tree contains at least two common leaves in `L(T_i)`. -/
theorem IsDistinctLeafSubtree.pos_ne_nil [DecidableEq α]
    {𝒯 : OverlappingTreeSet α} {i j : Fin 𝒯.trees.length} {p : TreePos} {S : PhyloTree α}
    (h : IsDistinctLeafSubtree 𝒯 i j p S) : p ≠ [] := by
  intro hnil
  subst hnil
  rcases h with ⟨_, hsub, hleaf⟩
  simp only [PhyloTree.subtreeAt, Option.some.injEq] at hsub
  subst hsub
  obtain ⟨c, hc⟩ := 𝒯.CL_nonempty
  have hc_all := (mem_commonLeaves_iff 𝒯.nonempty).mp hc
  have hc_j : c ∈ (𝒯.trees[j]).leaves := hc_all _ (List.getElem_mem j.isLt)
  have hc_i : c ∈ (𝒯.target i).leaves := hc_all _ (List.getElem_mem i.isLt)
  have hc_miss := hleaf hc_j
  exact (Finset.mem_sdiff.mp hc_miss).2 hc_i

/-- Number of source trees `T_j ∈ 𝒯 \ {T_i}` containing a clade subtree with leaf set `A`. -/
@[expose] def cladeSupportCount [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (A : Finset α) : ℕ :=
  ((𝒯.sourceIndices i).filter fun j => A ∈ (𝒯.trees[j]).clades).length

/-- Maximal completion subtree (MCS) at frequency threshold `p` relative to uncovered set `U`
(Definition 3, `submission.tex:166-168`). -/
@[expose] def IsMCS [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length)
    (p : ℝ) (U : Finset α) (j : Fin 𝒯.trees.length) (pos : TreePos) (S : PhyloTree α) : Prop :=
  IsDistinctLeafSubtree 𝒯 i j pos S ∧
  S.leaves ⊆ U ∧
  p * (𝒯.sourceIndices i).length ≤ (cladeSupportCount 𝒯 i S.leaves : ℝ) ∧
  ∀ j' pos' S',
    IsDistinctLeafSubtree 𝒯 i j' pos' S' →
    S'.leaves ⊆ U →
    p * (𝒯.sourceIndices i).length ≤ (cladeSupportCount 𝒯 i S'.leaves : ℝ) →
    S'.leaves.card ≤ S.leaves.card

/-- Completed tree predicate (Definition 4, `submission.tex:172-174`): a rooted phylogenetic tree
with `L(T_i^⊎) = L(𝒯)` whose restriction to `L(T_i)` is isomorphic to `T_i`. -/
@[expose] def IsCompletedTree [DecidableEq α]
    (𝒯 : OverlappingTreeSet α) (i : Fin 𝒯.trees.length) (T_comp : PhyloTree α) : Prop :=
  T_comp.UniqueLeaves ∧
  T_comp.HasNonnegBranches ∧
  T_comp.leaves = 𝒯.taxa ∧
  ∃ T', T_comp.restrict (𝒯.target i).leaves = some T' ∧ PhyloTree.Isomorphic T' (𝒯.target i)

end Papers.arxiv_2604_23984
