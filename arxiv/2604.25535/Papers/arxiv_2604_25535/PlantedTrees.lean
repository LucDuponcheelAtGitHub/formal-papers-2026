module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2604_25535.Algorithms

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Planted Labeled Trees and Polynomial Algorithm Tree Expansions

Finite planted labeled trees $\overline{\mathcal{T}}^k_i$, non-backtracking (NBT) trees
$\mathcal{T}^k_i$, path-self-avoiding trees $\widecheck{\mathcal{T}}^k_i$, backtracking trees
$\mathcal{B}^k_i$, edge multiplicities $\phi(T)_{jl}$, merged quotient graphs
$\boldsymbol{G}(T_1, \ldots, T_b)$, support graphs $\mathcal{K}$ and $\mathcal{K}_i$, and exact
tree-expansion identities for $\check{x}^k$ and $\check{z}^k$.

## Main declarations

- `Papers.arxiv_2604_25535.SubtreeShape`, `PlantedShape`, `PlantedTree`: finite unmarked planted
  tree shapes and vertex-labeled planted trees with edge-distinct labels
  $\ell(u) \neq \ell(\pi(u))$.
- `Papers.arxiv_2604_25535.barTrees`, `nbtTrees`, `checkTrees`, `backtrackingTrees`:
  planted tree families $\overline{\mathcal{T}}^k_i$, $\mathcal{T}^k_i$,
  $\widecheck{\mathcal{T}}^k_i$, and $\mathcal{B}^k_i$.
- `Papers.arxiv_2604_25535.treeWeightW`, `treeGamma`, `treeCx`, `edgeMult`, `tupleEdgeMult`,
  `mergedVertices`, `mergedEdges`, `supportEdges`, `supportSection`: tree weights $W(T)$,
  $\Gamma(T)$, $\check{x}(T)$, edge multiplicity $\phi(T)_{jl}$, merged graph
  $\boldsymbol{G}(T_1, \ldots, T_b)$, and variance support sets $\mathcal{K}, \mathcal{K}_i$.
- `Papers.arxiv_2604_25535.cxIter_eq_sum_checkTrees`, `czIter_eq_sum_nbtTrees`: exact tree
  expansions of $\check{x}^k_i$ and $\check{z}^k_i$ (`arxiv.tex`, lines 1715--1720).
- `Papers.arxiv_2604_25535.HasBacktrackingPath3`, `HasBacktrackingStar`,
  `exists_edgeMult_ge_three_of_backtracking`: backtracking path/star structures and edge
  multiplicity $\ge 3$ (`arxiv.tex`, lines 1848--1864, 1877--1880).

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3:
  - Planted tree formalism and expansions (`arxiv.tex`, lines 1673--1770).
  - Backtracking path/star structures (`arxiv.tex`, lines 1848--1864, 1877--1880).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open Matrix
open scoped BigOperators

/-! ### Unmarked planted tree shapes -/

/-- Unmarked ordered subtree shape rooted at the unique child $u_1$ of the planted root $\circ$,
with maximum branching factor `d` and height bound `h` (corresponding to planted-tree depth bound
`h + 1`). At height `0` (maximal depth in the planted tree), a leaf carries an attributed
pruned-child count `c : Fin (d + 1)`. -/
inductive SubtreeShape (d : ℕ) : ℕ → Type
  | leaf (c : Fin (d + 1)) : SubtreeShape d 0
  | node {h : ℕ} (m : Fin (d + 1)) (children : Fin m.1 → SubtreeShape d h) :
      SubtreeShape d (h + 1)

instance instDecidableEqSubtreeShape (d : ℕ) : ∀ h : ℕ, DecidableEq (SubtreeShape d h)
  | 0 =>
      Equiv.decidableEq
        { toFun := fun | .leaf c => c
          invFun := .leaf
          left_inv := fun | .leaf _ => rfl
          right_inv := fun _ ↦ rfl }
  | h + 1 =>
      have := instDecidableEqSubtreeShape d h
      let e : SubtreeShape d (h + 1) ≃ (Σ m : Fin (d + 1), Fin m.1 → SubtreeShape d h) :=
        { toFun := fun | .node m ch => ⟨m, ch⟩
          invFun := fun ⟨m, ch⟩ ↦ .node m ch
          left_inv := fun | .node _ _ => rfl
          right_inv := fun | ⟨_, _⟩ => rfl }
      Equiv.decidableEq e

noncomputable instance instFintypeSubtreeShape (d : ℕ) : ∀ h : ℕ, Fintype (SubtreeShape d h)
  | 0 =>
      Fintype.ofEquiv (Fin (d + 1))
        { toFun := .leaf
          invFun := fun | .leaf c => c
          left_inv := fun _ ↦ rfl
          right_inv := fun | .leaf _ => rfl }
  | h + 1 =>
      have := instDecidableEqSubtreeShape d h
      have := instFintypeSubtreeShape d h
      Fintype.ofEquiv (Σ m : Fin (d + 1), Fin m.1 → SubtreeShape d h)
        { toFun := fun p ↦ .node p.1 p.2
          invFun := fun | .node m ch => ⟨m, ch⟩
          left_inv := fun | ⟨_, _⟩ => rfl
          right_inv := fun | .node _ _ => rfl }

/-- Non-root vertices of the planted tree associated with `S : SubtreeShape d h`. -/
@[expose]
def SubtreeShape.NonRoot {d h : ℕ} : SubtreeShape d h → Type
  | .leaf _ => Unit
  | .node m ch => Option (Σ a : Fin m.1, (ch a).NonRoot)

instance instDecidableEqSubtreeNonRoot {d h : ℕ} :
    ∀ (S : SubtreeShape d h), DecidableEq S.NonRoot
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node m ch =>
      have : ∀ a : Fin m.1, DecidableEq (ch a).NonRoot := fun a ↦
        instDecidableEqSubtreeNonRoot (ch a)
      inferInstanceAs (DecidableEq (Option (Σ a : Fin m.1, (ch a).NonRoot)))

noncomputable instance instFintypeSubtreeNonRoot {d h : ℕ} :
    ∀ (S : SubtreeShape d h), Fintype S.NonRoot
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node m ch =>
      have : ∀ a : Fin m.1, DecidableEq (ch a).NonRoot := fun a ↦
        instDecidableEqSubtreeNonRoot (ch a)
      have : ∀ a : Fin m.1, Fintype (ch a).NonRoot := fun a ↦
        instFintypeSubtreeNonRoot (ch a)
      inferInstanceAs (Fintype (Option (Σ a : Fin m.1, (ch a).NonRoot)))

/-- Unmarked planted tree shape of maximum degree `d` and depth bound `k` (`Empty` when `k = 0`,
since every planted tree has root $\circ$ and its unique child at depth `1`). -/
abbrev PlantedShape (d : ℕ) : ℕ → Type
  | 0 => Empty
  | h + 1 => SubtreeShape d h

/-- Non-root vertices $V(T) \setminus \{\circ\}$ (indexing directed edges $(u \to \pi(u))$). -/
abbrev PlantedShape.NonRoot {d : ℕ} : ∀ {k : ℕ}, PlantedShape d k → Type
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.NonRoot S

instance instDecidableEqPlantedShape (d : ℕ) : ∀ k : ℕ, DecidableEq (PlantedShape d k)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | h + 1 => instDecidableEqSubtreeShape d h

noncomputable instance instFintypePlantedShape (d : ℕ) : ∀ k : ℕ, Fintype (PlantedShape d k)
  | 0 => inferInstanceAs (Fintype Empty)
  | h + 1 => instFintypeSubtreeShape d h

instance instDecidableEqPlantedNonRoot {d : ℕ} :
    ∀ {k : ℕ} (S : PlantedShape d k), DecidableEq S.NonRoot
  | 0, s => s.elim
  | _ + 1, S => instDecidableEqSubtreeNonRoot S

noncomputable instance instFintypePlantedNonRoot {d : ℕ} :
    ∀ {k : ℕ} (S : PlantedShape d k), Fintype S.NonRoot
  | 0, s => s.elim
  | _ + 1, S => instFintypeSubtreeNonRoot S

/-- Full vertex set $V(T) = \{\circ\} \sqcup (V(T) \setminus \{\circ\})$, with `none` representing
the planted root $\circ$. -/
abbrev PlantedShape.Vertex {d k : ℕ} (S : PlantedShape d k) : Type :=
  Option S.NonRoot

/-- Unique child $u_1$ of the planted root $\circ$ for `S : SubtreeShape d h`. -/
@[expose]
def SubtreeShape.rootChild {d h : ℕ} : ∀ (S : SubtreeShape d h), S.NonRoot
  | .leaf _ => ()
  | .node _ _ => none

/-- Embedding of vertices of the `a`-th sub-planted-tree into `SubtreeShape.node m ch`, mapping
the sub-planted-tree's root `none` to `some none` ($u_1$). -/
@[expose]
def embedBranchVertex {d h : ℕ} {m : Fin (d + 1)} {ch : Fin m.1 → SubtreeShape d h}
    (a : Fin m.1) : Option (ch a).NonRoot → Option (SubtreeShape.node m ch).NonRoot
  | none => some none
  | some v => some (some ⟨a, v⟩)

/-- Parent map $\pi : V(T) \setminus \{\circ\} \to V(T)$ on `SubtreeShape`. -/
@[expose]
def SubtreeShape.parent {d h : ℕ} :
    ∀ (S : SubtreeShape d h), S.NonRoot → Option S.NonRoot
  | .leaf _ => fun _ ↦ none
  | .node _ ch => fun
      | none => none
      | some ⟨a, u⟩ => embedBranchVertex a ((ch a).parent u)

/-- Parent map $\pi : V(T) \setminus \{\circ\} \to V(T)$ oriented towards the root $\circ$. -/
@[expose]
def PlantedShape.parent {d : ℕ} : ∀ {k : ℕ} (S : PlantedShape d k), S.NonRoot → S.Vertex
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.parent S

/-- Distance $|v|$ of a vertex $v \in V(T)$ from the planted root $\circ$ on `SubtreeShape`. -/
@[expose]
def SubtreeShape.depth {d h : ℕ} :
    ∀ (S : SubtreeShape d h), Option S.NonRoot → ℕ
  | .leaf _ => fun
      | none => 0
      | some _ => 1
  | .node _ ch => fun
      | none => 0
      | some none => 1
      | some (some ⟨a, u⟩) => (ch a).depth (some u) + 1

/-- Distance $|v|$ of a vertex $v \in V(T)$ from the planted root $\circ$. -/
@[expose]
def PlantedShape.depth {d : ℕ} : ∀ {k : ℕ} (S : PlantedShape d k), S.Vertex → ℕ
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.depth S

/-- Child count $c(u) \in \{0, \ldots, d\}$ on `SubtreeShape`. -/
@[expose]
def SubtreeShape.childCount {d h : ℕ} : ∀ (S : SubtreeShape d h), S.NonRoot → ℕ
  | .leaf c => fun _ ↦ c.1
  | .node m ch => fun
      | none => m.1
      | some ⟨a, u⟩ => (ch a).childCount u

/-- Child count $c(u) \in \{0, \ldots, d\}$ of a non-root vertex $u \in V(T) \setminus \{\circ\}$
(`arxiv.tex`, lines 1685--1690). -/
@[expose]
def PlantedShape.childCount {d : ℕ} : ∀ {k : ℕ} (S : PlantedShape d k), S.NonRoot → ℕ
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.childCount S

/-- Boolean leaf predicate $u \in L(T)$ on `SubtreeShape`. -/
@[expose]
def SubtreeShape.isLeaf {d h : ℕ} : ∀ (S : SubtreeShape d h), S.NonRoot → Bool
  | .leaf _ => fun _ ↦ true
  | .node m ch => fun
      | none => decide (m.1 = 0)
      | some ⟨a, u⟩ => (ch a).isLeaf u

/-- Boolean leaf predicate $u \in L(T)$ on non-root vertices ($\circ \notin L(T)$). -/
@[expose]
def PlantedShape.isLeaf {d : ℕ} : ∀ {k : ℕ} (S : PlantedShape d k), S.NonRoot → Bool
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.isLeaf S

/-- Root-to-vertex path $\circ = v_1 \leftarrow v_2 \leftarrow \cdots \leftarrow v_m = v$ on
`SubtreeShape`. -/
@[expose]
def SubtreeShape.pathTo {d h : ℕ} :
    ∀ (S : SubtreeShape d h), Option S.NonRoot → List (Option S.NonRoot)
  | .leaf _ => fun
      | none => [none]
      | some () => [none, some ()]
  | .node _ ch => fun
      | none => [none]
      | some none => [none, some none]
      | some (some ⟨a, u⟩) =>
          none :: ((ch a).pathTo (some u)).map (embedBranchVertex a)

/-- Root-to-vertex path $\circ = v_1 \leftarrow v_2 \leftarrow \cdots \leftarrow v_m = v$. -/
@[expose]
def PlantedShape.pathTo {d : ℕ} : ∀ {k : ℕ} (S : PlantedShape d k), S.Vertex → List S.Vertex
  | 0, s => s.elim
  | _ + 1, S => SubtreeShape.pathTo S

theorem SubtreeShape.rootChild_leaf {d : ℕ} (c : Fin (d + 1)) :
    (SubtreeShape.leaf c).rootChild = () := rfl
theorem SubtreeShape.rootChild_node {d h : ℕ} (m : Fin (d + 1))
    (ch : Fin m.1 → SubtreeShape d h) : (SubtreeShape.node m ch).rootChild = none := rfl
theorem embedBranchVertex_none {d h : ℕ} {m : Fin (d + 1)} {ch : Fin m.1 → SubtreeShape d h}
    (a : Fin m.1) : embedBranchVertex a (none : Option (ch a).NonRoot) = some none := rfl
theorem embedBranchVertex_some {d h : ℕ} {m : Fin (d + 1)} {ch : Fin m.1 → SubtreeShape d h}
    (a : Fin m.1) (v : (ch a).NonRoot) :
    embedBranchVertex a (some v) = some (some ⟨a, v⟩) := rfl
theorem SubtreeShape.parent_leaf {d : ℕ} (c : Fin (d + 1)) (u : (SubtreeShape.leaf c).NonRoot) :
    (SubtreeShape.leaf c).parent u = none := rfl
theorem SubtreeShape.parent_node_none {d h : ℕ} (m : Fin (d + 1))
    (ch : Fin m.1 → SubtreeShape d h) :
    (SubtreeShape.node m ch).parent none = none := by simp [SubtreeShape.parent]
theorem SubtreeShape.parent_node_some {d h : ℕ} (m : Fin (d + 1))
    (ch : Fin m.1 → SubtreeShape d h) (a : Fin m.1) (u : (ch a).NonRoot) :
    (SubtreeShape.node m ch).parent (some ⟨a, u⟩) =
      embedBranchVertex a ((ch a).parent u) := by simp [SubtreeShape.parent]
theorem PlantedShape.parent_succ {d h : ℕ} (S : SubtreeShape d h) (u : S.NonRoot) :
    PlantedShape.parent (k := h + 1) S u = S.parent u := rfl
theorem PlantedShape.childCount_succ {d h : ℕ} (S : SubtreeShape d h) (u : S.NonRoot) :
    PlantedShape.childCount (k := h + 1) S u = S.childCount u := rfl
theorem PlantedShape.pathTo_succ {d h : ℕ} (S : SubtreeShape d h) (v : Option S.NonRoot) :
    PlantedShape.pathTo (k := h + 1) S v = S.pathTo v := rfl

private lemma subtree_depth_none {d h : ℕ} : ∀ (S : SubtreeShape d h), S.depth none = 0
  | .leaf _ => by simp [SubtreeShape.depth]
  | .node _ _ => by simp [SubtreeShape.depth]

theorem depth_embedBranchVertex {d h : ℕ} {m : Fin (d + 1)}
    {ch : Fin m.1 → SubtreeShape d h} (a : Fin m.1) (v : Option (ch a).NonRoot) :
    (SubtreeShape.node m ch).depth (embedBranchVertex a v) = (ch a).depth v + 1 := by
  cases v with
  | none => simp [SubtreeShape.depth, embedBranchVertex, subtree_depth_none]
  | some _ => simp [SubtreeShape.depth, embedBranchVertex]

private lemma subtree_depth_parent_succ {d h : ℕ} :
    ∀ (S : SubtreeShape d h) (u : S.NonRoot),
      S.depth (S.parent u) + 1 = S.depth (some u)
  | .leaf _ => fun _ ↦ by simp [SubtreeShape.parent, SubtreeShape.depth]
  | .node m ch => fun
      | none => by simp [SubtreeShape.parent, SubtreeShape.depth]
      | some ⟨a, u⟩ => by
          simp only [SubtreeShape.parent, SubtreeShape.depth, depth_embedBranchVertex]
          exact congrArg (· + 1) (subtree_depth_parent_succ (ch a) u)

theorem PlantedShape.depth_parent_succ {d : ℕ} :
    ∀ {k : ℕ} (S : PlantedShape d k) (u : S.NonRoot),
      S.depth (S.parent u) + 1 = S.depth (some u)
  | 0, s => s.elim
  | _ + 1, S => subtree_depth_parent_succ S

private lemma subtree_childCount_le {d h : ℕ} :
    ∀ (S : SubtreeShape d h) (u : S.NonRoot), S.childCount u ≤ d
  | .leaf c => fun _ ↦ by simpa [SubtreeShape.childCount] using Nat.lt_succ_iff.mp c.2
  | .node m ch => fun
      | none => by simpa [SubtreeShape.childCount] using Nat.lt_succ_iff.mp m.2
      | some ⟨a, u⟩ => by simpa [SubtreeShape.childCount] using subtree_childCount_le (ch a) u

theorem PlantedShape.childCount_le {d : ℕ} :
    ∀ {k : ℕ} (S : PlantedShape d k) (u : S.NonRoot), S.childCount u ≤ d
  | 0, s => s.elim
  | _ + 1, S => subtree_childCount_le S

private lemma pathTo_some_shape {d h : ℕ} :
    ∀ (S : SubtreeShape d h) (u : S.NonRoot),
      ∃ tail : List (Option S.NonRoot),
        S.pathTo (some u) = none :: some S.rootChild :: tail ∧
          some u ∈ some S.rootChild :: tail
  | .leaf _ => fun () ↦ by
      refine ⟨[], ?_, List.mem_singleton_self _⟩
      simp [SubtreeShape.pathTo, SubtreeShape.rootChild]
  | .node _ ch => fun
      | none => by
          refine ⟨[], ?_, List.mem_singleton_self _⟩
          simp [SubtreeShape.pathTo, SubtreeShape.rootChild]
      | some ⟨a, u⟩ => by
          obtain ⟨tail, hpath, hmem⟩ := pathTo_some_shape (ch a) u
          refine ⟨(some (ch a).rootChild :: tail).map (embedBranchVertex a), ?_, ?_⟩
          · simp [SubtreeShape.pathTo, SubtreeShape.rootChild, hpath, embedBranchVertex]
          · exact List.mem_cons_of_mem _
              (by simpa [SubtreeShape.rootChild, embedBranchVertex] using
                List.mem_map_of_mem (f := embedBranchVertex a) hmem)

private lemma subtree_mem_pathTo_self {d h : ℕ} :
    ∀ (S : SubtreeShape d h) (v : Option S.NonRoot), v ∈ S.pathTo v
  | .leaf _ => fun
      | none => by simp [SubtreeShape.pathTo]
      | some () => by simp [SubtreeShape.pathTo]
  | .node m ch => fun
      | none => by simp [SubtreeShape.pathTo]
      | some u => by
          obtain ⟨_, hpath, hmem⟩ := pathTo_some_shape (.node m ch) u
          rw [hpath]
          exact List.mem_cons_of_mem none hmem

theorem PlantedShape.mem_pathTo_self {d : ℕ} :
    ∀ {k : ℕ} (S : PlantedShape d k) (v : S.Vertex), v ∈ S.pathTo v
  | 0, s => s.elim
  | _ + 1, S => subtree_mem_pathTo_self S

/-! ### Labeled planted trees $\overline{\mathcal{T}}^k_i$, $\mathcal{T}^k_i$, and
$\widecheck{\mathcal{T}}^k_i$ -/

/-- A planted `[n]`-labeled tree of maximum degree `d` and depth at most `k`, with distinct
endpoint labels $\ell(u) \neq \ell(\pi(u))$ along every directed edge $(u \to \pi(u))$. -/
structure PlantedTree (d k n : ℕ) where
  /-- Underlying unmarked planted tree shape of depth at most `k`. -/
  shape : PlantedShape d k
  /-- Vertex labeling assigning a spin site in `Fin n` to each tree vertex. -/
  label : shape.Vertex → Fin n
  edge_ne : ∀ u : shape.NonRoot, label (some u) ≠ label (shape.parent u)

theorem plantedTree_eq_of_shape_eq {d k n : ℕ} {T₁ T₂ : PlantedTree d k n}
    (hS : T₁.shape = T₂.shape) (hℓ : HEq T₁.label T₂.label) : T₁ = T₂ := by
  rcases T₁ with ⟨S₁, ℓ₁, _⟩; rcases T₂ with ⟨S₂, ℓ₂, _⟩
  dsimp at hS hℓ; subst hS; cases eq_of_heq hℓ; rfl

theorem plantedTree_eq_of_label_eq {d k n : ℕ} {S : PlantedShape d k}
    {ℓ₁ ℓ₂ : S.Vertex → Fin n}
    {hne₁ : ∀ u : S.NonRoot, ℓ₁ (some u) ≠ ℓ₁ (S.parent u)}
    {hne₂ : ∀ u : S.NonRoot, ℓ₂ (some u) ≠ ℓ₂ (S.parent u)} (hℓ : ℓ₁ = ℓ₂) :
    (⟨S, ℓ₁, hne₁⟩ : PlantedTree d k n) = ⟨S, ℓ₂, hne₂⟩ :=
  plantedTree_eq_of_shape_eq rfl (heq_of_eq hℓ)

/-- Equivalence between `PlantedTree d k n` and dependent sigma pairs over `PlantedShape d k`. -/
def plantedTreeEquivSigma (d k n : ℕ) :
    PlantedTree d k n ≃
      Σ S : PlantedShape d k,
        { ℓ : S.Vertex → Fin n // ∀ u : S.NonRoot, ℓ (some u) ≠ ℓ (S.parent u) } where
  toFun T := ⟨T.shape, ⟨T.label, T.edge_ne⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv | ⟨_, _, _⟩ => rfl
  right_inv | ⟨_, ⟨_, _⟩⟩ => rfl

noncomputable instance instDecidableEqPlantedTree (d k n : ℕ) :
    DecidableEq (PlantedTree d k n) :=
  Equiv.decidableEq (plantedTreeEquivSigma d k n)

noncomputable instance instFintypePlantedTree (d k n : ℕ) : Fintype (PlantedTree d k n) := by
  classical exact Fintype.ofEquiv _ (plantedTreeEquivSigma d k n).symm

/-- Root label $\ell(\circ) \in [n]$ of a planted labeled tree. -/
@[expose]
def PlantedTree.rootLabel {d k n : ℕ} (T : PlantedTree d k n) : Fin n := T.label none

theorem PlantedTree.rootLabel_def {d k n : ℕ} (T : PlantedTree d k n) :
    T.rootLabel = T.label none := rfl

/-- Label $\ell(u_1) \in [n]$ of the unique child of the root in `PlantedTree d (h + 1) n`. -/
@[expose]
def PlantedTree.childLabel {d h n : ℕ} (T : PlantedTree d (h + 1) n) : Fin n :=
  T.label (some T.shape.rootChild)

theorem PlantedTree.childLabel_def {d h n : ℕ} (T : PlantedTree d (h + 1) n) :
    T.childLabel = T.label (some T.shape.rootChild) := rfl

theorem PlantedTree.childLabel_ne_rootLabel {d h n : ℕ} (T : PlantedTree d (h + 1) n) :
    T.childLabel ≠ T.rootLabel := by
  rcases T with ⟨S, _, hne⟩
  cases S with
  | leaf _ =>
      simpa [PlantedTree.childLabel, PlantedTree.rootLabel, PlantedShape.parent,
        SubtreeShape.rootChild, SubtreeShape.parent] using hne ()
  | node _ _ =>
      simpa [PlantedTree.childLabel, PlantedTree.rootLabel, PlantedShape.parent,
        SubtreeShape.rootChild, SubtreeShape.parent] using hne none

/-- Set $\overline{\mathcal{T}}^k_i$ of planted labeled trees of max degree `d`, depth at most `k`,
and root label $\ell(\circ) = i$ (`arxiv.tex`, lines 1691--1706). -/
noncomputable def barTrees (d k n : ℕ) (i : Fin n) : Finset (PlantedTree d k n) :=
  Finset.univ.filter fun T ↦ T.rootLabel = i

@[simp]
theorem mem_barTrees {d k n : ℕ} {i : Fin n} {T : PlantedTree d k n} :
    T ∈ barTrees d k n i ↔ T.rootLabel = i := by simp [barTrees]

/-- Non-backtracking condition on a sequence of labels: adjacent labels are distinct and every
consecutive triple $(x, y, z)$ is pairwise distinct (`arxiv.tex`, lines 1699--1700). -/
def ListNoBacktrack {α : Type*} : List α → Prop
  | x :: y :: z :: rest => x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ListNoBacktrack (y :: z :: rest)
  | [x, y] => x ≠ y
  | _ => True

private lemma nodup_imp_listNoBacktrack {α : Type*} :
    ∀ {L : List α}, L.Nodup → ListNoBacktrack L
  | [], _ => trivial
  | [_], _ => trivial
  | [x, y], h => fun hxy ↦ (List.nodup_cons.mp h).1 (by simp [hxy])
  | x :: y :: z :: rest, h => by
      obtain ⟨hx, hyz⟩ := List.nodup_cons.mp h
      obtain ⟨hy, _⟩ := List.nodup_cons.mp hyz
      exact ⟨fun hxy ↦ hx (by simp [hxy]), fun hyz0 ↦ hy (by simp [hyz0]),
        fun hxz ↦ hx (by simp [hxz]), nodup_imp_listNoBacktrack hyz⟩

/-- A planted labeled tree is a non-backtracking tree (NBT) if along every root-to-node path,
consecutive triples of labels are pairwise distinct (`arxiv.tex`, lines 1696--1706). -/
def IsNBTTree {d k n : ℕ} (T : PlantedTree d k n) : Prop :=
  ∀ u : T.shape.NonRoot, ListNoBacktrack ((T.shape.pathTo (some u)).map T.label)

theorem isNBTTree_iff {d k n : ℕ} (T : PlantedTree d k n) :
    IsNBTTree T ↔
      ∀ u : T.shape.NonRoot, ListNoBacktrack ((T.shape.pathTo (some u)).map T.label) :=
  by rfl

/-- A planted labeled tree belongs to $\widecheck{\mathcal{T}}^k$ if no root-to-node path contains
two identical labels (`arxiv.tex`, lines 1692--1695). -/
def IsCheckTree {d k n : ℕ} (T : PlantedTree d k n) : Prop :=
  ∀ u : T.shape.NonRoot, ((T.shape.pathTo (some u)).map T.label).Nodup

theorem isCheckTree_iff {d k n : ℕ} (T : PlantedTree d k n) :
    IsCheckTree T ↔ ∀ u : T.shape.NonRoot, ((T.shape.pathTo (some u)).map T.label).Nodup :=
  by rfl

theorem IsCheckTree.isNBTTree {d k n : ℕ} {T : PlantedTree d k n} (hT : IsCheckTree T) :
    IsNBTTree T := fun u ↦ nodup_imp_listNoBacktrack (hT u)

/-- Set $\mathcal{T}^k_i \subseteq \overline{\mathcal{T}}^k_i$ of non-backtracking planted labeled
trees rooted at `i` (`arxiv.tex`, lines 1701--1706). -/
noncomputable def nbtTrees (d k n : ℕ) (i : Fin n) : Finset (PlantedTree d k n) := by
  classical exact (barTrees d k n i).filter IsNBTTree

/-- Set $\widecheck{\mathcal{T}}^k_i \subseteq \mathcal{T}^k_i$ of path-self-avoiding planted
labeled trees rooted at `i` (`arxiv.tex`, lines 1692--1706). -/
noncomputable def checkTrees (d k n : ℕ) (i : Fin n) : Finset (PlantedTree d k n) := by
  classical exact (barTrees d k n i).filter IsCheckTree

@[simp]
theorem mem_nbtTrees {d k n : ℕ} {i : Fin n} {T : PlantedTree d k n} :
    T ∈ nbtTrees d k n i ↔ T.rootLabel = i ∧ IsNBTTree T := by classical simp [nbtTrees]

@[simp]
theorem mem_checkTrees {d k n : ℕ} {i : Fin n} {T : PlantedTree d k n} :
    T ∈ checkTrees d k n i ↔ T.rootLabel = i ∧ IsCheckTree T := by classical simp [checkTrees]

/-- Inclusion $\widecheck{\mathcal{T}}^k_i \subseteq \mathcal{T}^k_i$ (`arxiv.tex`, line 1705). -/
theorem checkTrees_subset_nbtTrees (d k n : ℕ) (i : Fin n) :
    checkTrees d k n i ⊆ nbtTrees d k n i := by
  intro T hT
  rw [mem_checkTrees] at hT
  exact mem_nbtTrees.mpr ⟨hT.1, hT.2.isNBTTree⟩

theorem nbtTrees_subset_barTrees (d k n : ℕ) (i : Fin n) :
    nbtTrees d k n i ⊆ barTrees d k n i := by
  classical
  exact Finset.filter_subset _ _

/-! ### Tree weights $W(T)$, $\Gamma(T)$, $\check{x}(T)$, multiplicities $\phi(T)_{jl}$, and
merged graph $\boldsymbol{G}(T_1, \ldots, T_b)$ -/

/-- Edge-product matrix weight $W(T) = \prod_{(u \to v) \in E(T)} W_{\ell(u) \ell(v)}$
(`arxiv.tex`, line 1710). -/
noncomputable def treeWeightW {d k n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : PlantedTree d k n) : ℝ :=
  ∏ u : T.shape.NonRoot, W (T.label (some u)) (T.label (T.shape.parent u))

theorem treeWeightW_def {d k n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : PlantedTree d k n) :
    treeWeightW W T =
      ∏ u : T.shape.NonRoot, W (T.label (some u)) (T.label (T.shape.parent u)) := by rfl

/-- Polynomial coefficient product $\Gamma(T) = \prod_{(u \to v) \in E(T)} \alpha_{c(u)}$
(`arxiv.tex`, line 1711). -/
noncomputable def treeGamma {d k n : ℕ} (f : Polynomial ℝ) (T : PlantedTree d k n) : ℝ :=
  ∏ u : T.shape.NonRoot, f.coeff (T.shape.childCount u)

theorem treeGamma_def {d k n : ℕ} (f : Polynomial ℝ) (T : PlantedTree d k n) :
    treeGamma f T = ∏ u : T.shape.NonRoot, f.coeff (T.shape.childCount u) := by rfl

/-- Leaf initialization product $\check{x}(T) = \prod_{v \in L(T)} (x^0_{\ell(v)})^{c(v)}$
(`arxiv.tex`, line 1712; specialized at `x₀ = 0` since $\check{x}^0 = 0$). -/
noncomputable def treeCx {d k n : ℕ} (x₀ : Fin n → ℝ) (T : PlantedTree d k n) : ℝ :=
  ∏ u ∈ Finset.univ.filter (fun u : T.shape.NonRoot ↦ T.shape.isLeaf u = true),
    (x₀ (T.label (some u))) ^ (T.shape.childCount u)

theorem treeCx_def {d k n : ℕ} (x₀ : Fin n → ℝ) (T : PlantedTree d k n) :
    treeCx x₀ T =
      ∏ u ∈ Finset.univ.filter (fun u : T.shape.NonRoot ↦ T.shape.isLeaf u = true),
        (x₀ (T.label (some u))) ^ (T.shape.childCount u) := by rfl

/-- Undirected edge multiplicity
$\phi(T)_{jl} = |\{(u \to v) \in E(T) : \{\ell(u), \ell(v)\} = \{j, l\}\}|$
(`arxiv.tex`, lines 1758--1762). -/
noncomputable def edgeMult {d k n : ℕ} (T : PlantedTree d k n) (j l : Fin n) : ℕ :=
  (Finset.univ.filter fun u : T.shape.NonRoot ↦
    s(T.label (some u), T.label (T.shape.parent u)) = s(j, l)).card

theorem edgeMult_def {d k n : ℕ} (T : PlantedTree d k n) (j l : Fin n) :
    edgeMult T j l =
      (Finset.univ.filter fun u : T.shape.NonRoot ↦
        s(T.label (some u), T.label (T.shape.parent u)) = s(j, l)).card := by rfl

theorem edgeMult_comm {d k n : ℕ} (T : PlantedTree d k n) (j l : Fin n) :
    edgeMult T j l = edgeMult T l j := by
  rw [edgeMult_def T j l, edgeMult_def T l j]
  simp only [Sym2.eq_swap]

theorem edgeMult_self {d k n : ℕ} (T : PlantedTree d k n) (j : Fin n) :
    edgeMult T j j = 0 := by
  rw [edgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ heq
  have hmem : T.label (some u) ∈ (s(j, j) : Sym2 (Fin n)) := heq ▸ Sym2.mem_mk_left _ _
  have hmem' : T.label (T.shape.parent u) ∈ (s(j, j) : Sym2 (Fin n)) :=
    heq ▸ Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff, or_self] at hmem hmem'
  exact T.edge_ne u (hmem.trans hmem'.symm)

/-- Total edge multiplicity $\sum_{m=1}^b \phi(T_m)_{jl}$ across a `b`-tuple of trees. -/
noncomputable def tupleEdgeMult {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n)
    (j l : Fin n) : ℕ :=
  ∑ m : Fin b, edgeMult (Ts m) j l

theorem tupleEdgeMult_def {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) (j l : Fin n) :
    tupleEdgeMult Ts j l = ∑ m : Fin b, edgeMult (Ts m) j l := by rfl

theorem tupleEdgeMult_comm {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) (j l : Fin n) :
    tupleEdgeMult Ts j l = tupleEdgeMult Ts l j :=
  Finset.sum_congr rfl fun m _ ↦ edgeMult_comm (Ts m) j l

/-- Vertex set $V(\boldsymbol{G}(T_1, \ldots, T_b)) \subseteq [n]$ of the merged quotient graph
obtained by identifying vertices with equal labels (`arxiv.tex`, lines 1749--1756). -/
noncomputable def mergedVertices {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) :
    Finset (Fin n) :=
  Finset.univ.biUnion fun m : Fin b ↦ Finset.univ.image (Ts m).label

@[simp]
theorem mem_mergedVertices {d k n b : ℕ} {Ts : Fin b → PlantedTree d k n} {i : Fin n} :
    i ∈ mergedVertices Ts ↔ ∃ m : Fin b, ∃ v : (Ts m).shape.Vertex, (Ts m).label v = i := by
  simp [mergedVertices]

/-- Unweighted undirected edge set $E(\boldsymbol{G}(T_1, \ldots, T_b))$ of unordered pairs
$\{j, l\}$ with $\sum_{m=1}^b \phi(T_m)_{jl} > 0$ (`arxiv.tex`, lines 1749--1756, 1838). -/
noncomputable def mergedEdges {d k n b : ℕ} (Ts : Fin b → PlantedTree d k n) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e : Sym2 (Fin n) ↦
    0 < Sym2.lift ⟨tupleEdgeMult Ts, tupleEdgeMult_comm Ts⟩ e

@[simp]
theorem mem_mergedEdges {d k n b : ℕ} {Ts : Fin b → PlantedTree d k n} {e : Sym2 (Fin n)} :
    e ∈ mergedEdges Ts ↔
      0 < Sym2.lift ⟨tupleEdgeMult Ts, tupleEdgeMult_comm Ts⟩ e := by
  simp [mergedEdges]

/-- Variance-profile support edge set $\mathcal{K} = \{\{i, j\} \subset [n] : s_{ij} > 0\}$
(`arxiv.tex`, line 1765). -/
noncomputable def supportEdges {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (Fin n) ↦
    ¬ e.IsDiag ∧ ∃ j l : Fin n, e = s(j, l) ∧ 0 < S j l

@[simp]
theorem mem_supportEdges {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {e : Sym2 (Fin n)} :
    e ∈ supportEdges S ↔ ¬ e.IsDiag ∧ ∃ j l : Fin n, e = s(j, l) ∧ 0 < S j l := by
  classical
  simp [supportEdges]

/-- Variance-profile support section $\mathcal{K}_i = \{j \in [n] : s_{ij} > 0\}$
(`arxiv.tex`, line 1769). -/
noncomputable def supportSection {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ 0 < S i j

@[simp]
theorem mem_supportSection {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    j ∈ supportSection S i ↔ 0 < S i j := by
  classical
  simp [supportSection]

/-! ### Branch constructors/destructors and recursive factorization -/

/-- Construct a depth-`1` planted labeled tree with root `i`, unique child `r ≠ i`, and maximal
leaf count `c : Fin (d + 1)`. -/
@[expose]
def leafPlantedTree {d n : ℕ} (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    PlantedTree d 1 n where
  shape := SubtreeShape.leaf c
  label
    | none => i
    | some () => r
  edge_ne | () => by simpa [PlantedShape.parent, SubtreeShape.parent] using hr

@[simp]
theorem leafPlantedTree_shape {d n : ℕ} (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    (leafPlantedTree i r hr c).shape = SubtreeShape.leaf c := rfl

@[simp]
theorem leafPlantedTree_rootLabel {d n : ℕ} (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    (leafPlantedTree i r hr c).rootLabel = i := rfl

@[simp]
theorem leafPlantedTree_childLabel {d n : ℕ} (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    (leafPlantedTree i r hr c).childLabel = r := rfl

/-- Construct a depth-`(h + 2)` planted labeled tree with root `i`, root-child `r ≠ i` of arity
`m : Fin (d + 1)`, and sub-planted-trees `Ts : Fin m.1 → PlantedTree d (h + 1) n` all rooted at
`r`. -/
@[expose]
def consPlantedTree {d h n : ℕ} (i r : Fin n) (hr : r ≠ i) (m : Fin (d + 1))
    (Ts : Fin m.1 → PlantedTree d (h + 1) n) (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    PlantedTree d (h + 2) n where
  shape := SubtreeShape.node m (fun a ↦ (Ts a).shape)
  label
    | none => i
    | some none => r
    | some (some ⟨a, u⟩) => (Ts a).label (some u)
  edge_ne
    | none => by simpa [PlantedShape.parent, SubtreeShape.parent] using hr
    | some ⟨a, u⟩ => by
        have h0 := (Ts a).edge_ne u
        cases hp : (Ts a).shape.parent u with
        | none =>
            rw [hp] at h0; simp only [PlantedShape.parent] at hp
            simpa [PlantedShape.parent, SubtreeShape.parent, embedBranchVertex, hp,
              PlantedTree.rootLabel, (hroot a).symm] using h0
        | some w =>
            rw [hp] at h0; simp only [PlantedShape.parent] at hp
            simpa [PlantedShape.parent, SubtreeShape.parent, embedBranchVertex, hp] using h0

/-- Root-child arity of `SubtreeShape d (h + 1)`. -/
abbrev SubtreeShape.arity {d h : ℕ} : SubtreeShape d (h + 1) → Fin (d + 1)
  | .node m _ => m

/-- Arity $m = c(u_1) \in \{0, \ldots, d\}$ of the root's child in `PlantedTree d (h + 2) n`. -/
abbrev PlantedTree.rootArity {d h n : ℕ} (T : PlantedTree d (h + 2) n) : Fin (d + 1) :=
  T.shape.arity

/-- Helper extracting the `a`-th branch on `SubtreeShape d (h + 1)`. -/
@[expose]
def subtreeBranch {d h n : ℕ} :
    (S : SubtreeShape d (h + 1)) → (ℓ : Option S.NonRoot → Fin n) →
    (∀ u : S.NonRoot, ℓ (some u) ≠ ℓ (S.parent u)) →
    Fin S.arity.1 → PlantedTree d (h + 1) n
  | .node _ ch, ℓ, hne => fun a ↦
    { shape := ch a
      label := fun v ↦ ℓ (embedBranchVertex a v)
      edge_ne := fun u ↦ by
        have h0 := hne (some ⟨a, u⟩)
        cases hp : (ch a).parent u <;>
          simpa [PlantedShape.parent, SubtreeShape.parent, embedBranchVertex, hp] using h0 }

/-- Extract the `a`-th sub-planted-tree (rooted at `T.childLabel`) of `T : PlantedTree d (h + 2) n`.
-/
@[expose]
def PlantedTree.branch {d h n : ℕ} (T : PlantedTree d (h + 2) n) :
    Fin T.rootArity.1 → PlantedTree d (h + 1) n :=
  subtreeBranch T.shape T.label T.edge_ne

@[simp]
theorem PlantedTree.branch_label_apply {d h n : ℕ} (m : Fin (d + 1))
    (ch : Fin m.1 → SubtreeShape d h)
    (ℓ : PlantedShape.Vertex (k := h + 2) (SubtreeShape.node m ch) → Fin n)
    (hne : ∀ u, ℓ (some u) ≠ ℓ (PlantedShape.parent (k := h + 2) (SubtreeShape.node m ch) u))
    (a : Fin m.1) (v : Option (ch a).NonRoot) :
    (({ shape := SubtreeShape.node m ch, label := ℓ, edge_ne := hne } :
      PlantedTree d (h + 2) n).branch a).label v = ℓ (embedBranchVertex a v) := rfl

@[simp]
private lemma branch_mk_label {d h n : ℕ} (m : Fin (d + 1)) (ch : Fin m.1 → SubtreeShape d h)
    (ℓ : PlantedShape.Vertex (k := h + 2) (SubtreeShape.node m ch) → Fin n)
    (hne : ∀ u, ℓ (some u) ≠ ℓ (PlantedShape.parent (k := h + 2) (SubtreeShape.node m ch) u))
    (a : Fin m.1) :
    (({ shape := SubtreeShape.node m ch, label := ℓ, edge_ne := hne } :
      PlantedTree d (h + 2) n).branch a).label =
      fun v ↦ ℓ (embedBranchVertex a v) := rfl

@[simp]
theorem PlantedTree.branch_rootLabel {d h n : ℕ} (T : PlantedTree d (h + 2) n)
    (a : Fin T.rootArity.1) :
    (T.branch a).rootLabel = T.childLabel := by
  rcases T with ⟨⟨_, _⟩, _, _⟩
  rfl

theorem consPlantedTree_eta {d h n : ℕ} (T : PlantedTree d (h + 2) n) :
    consPlantedTree T.rootLabel T.childLabel T.childLabel_ne_rootLabel T.rootArity
      T.branch (PlantedTree.branch_rootLabel T) = T := by
  rcases T with ⟨⟨_, _⟩, _, _⟩
  refine plantedTree_eq_of_label_eq (funext fun v ↦ ?_)
  rcases v with _ | _ | ⟨_, _⟩ <;> rfl

@[simp]
theorem consPlantedTree_rootLabel {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    (consPlantedTree i r hr m Ts hroot).rootLabel = i := rfl

@[simp]
theorem consPlantedTree_childLabel {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    (consPlantedTree i r hr m Ts hroot).childLabel = r := by
  simp [consPlantedTree, PlantedTree.childLabel, SubtreeShape.rootChild]

@[simp]
theorem consPlantedTree_rootArity {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    (consPlantedTree i r hr m Ts hroot).rootArity = m := rfl

@[simp]
theorem consPlantedTree_branch {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a : Fin m.1) :
    (consPlantedTree i r hr m Ts hroot).branch a = Ts a := by
  refine plantedTree_eq_of_label_eq (funext fun v ↦ ?_)
  cases v with
  | none => exact (hroot a).symm
  | some _ => rfl

private lemma consPlantedTree_branch_cast {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r)
    (a : Fin (consPlantedTree i r hr m Ts hroot).rootArity.1) :
    (consPlantedTree i r hr m Ts hroot).branch a = Ts a :=
  consPlantedTree_branch i r hr m Ts hroot a

theorem treeWeightW_leafPlantedTree {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    treeWeightW W (leafPlantedTree i r hr c) = W r i := by
  rw [treeWeightW]
  have h1 : ∀ u : (leafPlantedTree i r hr c).shape.NonRoot,
      W ((leafPlantedTree i r hr c).label (some u))
        ((leafPlantedTree i r hr c).label ((leafPlantedTree i r hr c).shape.parent u)) = W r i := by
    intro u; cases u; simp [leafPlantedTree, PlantedShape.parent, SubtreeShape.parent]
  simp_rw [h1]; change ∏ _u : Unit, W r i = W r i; simp

theorem treeGamma_leafPlantedTree {d n : ℕ} (f : Polynomial ℝ)
    (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    treeGamma f (leafPlantedTree i r hr c) = f.coeff c.1 := by
  rw [treeGamma]
  have h1 : ∀ u : (leafPlantedTree i r hr c).shape.NonRoot,
      f.coeff ((leafPlantedTree i r hr c).shape.childCount u) = f.coeff c.1 := by
    intro u; cases u; simp [leafPlantedTree, PlantedShape.childCount, SubtreeShape.childCount]
  simp_rw [h1]; change ∏ _u : Unit, f.coeff c.1 = f.coeff c.1; simp

theorem treeCx_zero_leafPlantedTree {d n : ℕ}
    (i r : Fin n) (hr : r ≠ i) (c : Fin (d + 1)) :
    treeCx 0 (leafPlantedTree i r hr c) = if c.1 = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos c.1 with hc | hc
  · simp only [hc, ↓reduceIte, treeCx, Pi.zero_apply]
    refine Finset.prod_eq_one fun u _ ↦ ?_
    cases u; simp [leafPlantedTree, PlantedShape.childCount, SubtreeShape.childCount, hc]
  · simp only [hc.ne', ↓reduceIte, treeCx, Pi.zero_apply]
    let u₀ : (leafPlantedTree i r hr c).shape.NonRoot := ()
    refine Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀,
        by simp [u₀, leafPlantedTree, PlantedShape.isLeaf, SubtreeShape.isLeaf]⟩)
      (by simp [u₀, leafPlantedTree, PlantedShape.childCount, SubtreeShape.childCount, hc.ne'])

private lemma prod_option_sigma {α : Type*} [CommMonoid α] {m : ℕ} {β : Fin m → Type*}
    [∀ a, Fintype (β a)] (g : Option (Σ a : Fin m, β a) → α) :
    (∏ x : Option (Σ a : Fin m, β a), g x) =
      g none * ∏ a : Fin m, ∏ b : β a, g (some ⟨a, b⟩) := by
  classical
  rw [Fintype.prod_option, Fintype.prod_sigma]

private lemma consPlantedTree_label_embed {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a : Fin m.1)
    (v : Option (Ts a).shape.NonRoot) :
    (consPlantedTree i r hr m Ts hroot).label (embedBranchVertex a v) = (Ts a).label v := by
  cases v with
  | none => exact (hroot a).symm
  | some _ => rfl

@[simp]
theorem treeWeightW_consPlantedTree {d h n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (i r : Fin n) (hr : r ≠ i) (m : Fin (d + 1))
    (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    treeWeightW W (consPlantedTree i r hr m Ts hroot) =
      W r i * ∏ a : Fin m.1, treeWeightW W (Ts a) := by
  rw [treeWeightW]
  change (∏ x : Option (Σ a : Fin m.1, (Ts a).shape.NonRoot),
      W ((consPlantedTree i r hr m Ts hroot).label (some x))
        ((consPlantedTree i r hr m Ts hroot).label
          ((SubtreeShape.node m fun a ↦ (Ts a).shape).parent x))) =
    W r i * ∏ a : Fin m.1, treeWeightW W (Ts a)
  rw [prod_option_sigma]
  congr 1
  · rw [SubtreeShape.parent_node_none]; rfl
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [treeWeightW]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [SubtreeShape.parent, consPlantedTree_label_embed]; rfl

theorem treeWeightW_branch_decomp {d h n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (T : PlantedTree d (h + 2) n) :
    treeWeightW W T =
      W T.childLabel T.rootLabel * ∏ a : Fin T.rootArity.1, treeWeightW W (T.branch a) := by
  conv_lhs => rw [← consPlantedTree_eta T]
  exact treeWeightW_consPlantedTree W T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)

@[simp]
theorem treeGamma_consPlantedTree {d h n : ℕ} (f : Polynomial ℝ)
    (i r : Fin n) (hr : r ≠ i) (m : Fin (d + 1))
    (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    treeGamma f (consPlantedTree i r hr m Ts hroot) =
      f.coeff m.1 * ∏ a : Fin m.1, treeGamma f (Ts a) := by
  rw [treeGamma]
  change (∏ x : Option (Σ a : Fin m.1, (Ts a).shape.NonRoot),
      f.coeff ((SubtreeShape.node m fun a ↦ (Ts a).shape).childCount x)) =
    f.coeff m.1 * ∏ a : Fin m.1, treeGamma f (Ts a)
  rw [prod_option_sigma]
  simp [SubtreeShape.childCount, PlantedShape.childCount, treeGamma]

theorem treeGamma_branch_decomp {d h n : ℕ} (f : Polynomial ℝ)
    (T : PlantedTree d (h + 2) n) :
    treeGamma f T =
      f.coeff T.rootArity.1 * ∏ a : Fin T.rootArity.1, treeGamma f (T.branch a) := by
  conv_lhs => rw [← consPlantedTree_eta T]
  exact treeGamma_consPlantedTree f T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)

@[simp]
theorem treeCx_zero_consPlantedTree {d h n : ℕ}
    (i r : Fin n) (hr : r ≠ i) (m : Fin (d + 1))
    (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    treeCx 0 (consPlantedTree i r hr m Ts hroot) =
      ∏ a : Fin m.1, treeCx 0 (Ts a) := by
  classical
  have hlhs : treeCx 0 (consPlantedTree i r hr m Ts hroot) =
      ∏ u ∈ Finset.univ.filter (fun u : Option (Σ a : Fin m.1, (Ts a).shape.NonRoot) ↦
          (SubtreeShape.node m fun a ↦ (Ts a).shape).isLeaf u = true),
        (0 : ℝ) ^ (SubtreeShape.node m fun a ↦ (Ts a).shape).childCount u := by
    rw [treeCx]; convert rfl
    · rfl
    all_goals cases ‹_ ≍ _›; rfl
  have hrhs : (∏ a : Fin m.1, treeCx 0 (Ts a)) =
      ∏ a : Fin m.1,
        ∏ u ∈ Finset.univ.filter (fun u : (Ts a).shape.NonRoot ↦ (Ts a).shape.isLeaf u = true),
          (0 : ℝ) ^ (Ts a).shape.childCount u := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [treeCx]; convert rfl
  rw [hlhs, hrhs]
  by_cases hm : m.1 = 0
  · symm; rw [Finset.prod_eq_one fun a _ ↦ absurd a.2 (by omega)]; symm
    refine Finset.prod_eq_one fun u _ ↦ ?_
    rcases u with _ | ⟨a, _⟩
    · simp [SubtreeShape.childCount, hm]
    · exact absurd a.2 (by omega)
  · have hmap :
        Finset.univ.filter (fun u : Option (Σ a : Fin m.1, (Ts a).shape.NonRoot) ↦
            (SubtreeShape.node m fun a ↦ (Ts a).shape).isLeaf u = true) =
          ((Finset.univ : Finset (Σ a : Fin m.1, (Ts a).shape.NonRoot)).filter
            (fun p ↦ (Ts p.1).shape.isLeaf p.2 = true)).map ⟨some, Option.some_injective _⟩ := by
      ext u; rcases u with _ | ⟨a, v⟩
      · simp [SubtreeShape.isLeaf, hm]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SubtreeShape.isLeaf]
        constructor
        · intro hv
          exact Finset.mem_map.mpr
            ⟨⟨a, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        · intro hv; obtain ⟨⟨a', v'⟩, hmem, heq⟩ := Finset.mem_map.mp hv
          cases Option.some.inj heq; exact (Finset.mem_filter.mp hmem).2
    rw [hmap, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, SubtreeShape.childCount]
    have hsigma :
        (Finset.univ : Finset (Σ a : Fin m.1, (Ts a).shape.NonRoot)).filter
            (fun p ↦ (Ts p.1).shape.isLeaf p.2 = true) =
          Finset.univ.sigma (fun a : Fin m.1 ↦
            Finset.univ.filter fun u : (Ts a).shape.NonRoot ↦ (Ts a).shape.isLeaf u = true) := by
      ext ⟨a, u⟩; simp
    rw [hsigma, Finset.prod_sigma]; rfl

theorem treeCx_zero_branch_decomp {d h n : ℕ} (T : PlantedTree d (h + 2) n) :
    treeCx 0 T = ∏ a : Fin T.rootArity.1, treeCx 0 (T.branch a) := by
  conv_lhs => rw [← consPlantedTree_eta T]
  exact treeCx_zero_consPlantedTree T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)

/-! ### Exact tree expansions of $\check{x}^k$ and $\check{z}^k$ (`arxiv.tex`, lines 1715--1720)
-/

/-- Subset of `checkTrees d k n i` whose vertex labels all avoid the cavity set `A`. -/
noncomputable def checkTreesAvoiding (d k n : ℕ) (A : Finset (Fin n)) (i : Fin n) :
    Finset (PlantedTree d k n) := by
  classical
  exact (checkTrees d k n i).filter fun T ↦ ∀ v : T.shape.Vertex, T.label v ∉ A

@[simp]
theorem checkTreesAvoiding_empty (d k n : ℕ) (i : Fin n) :
    checkTreesAvoiding d k n ∅ i = checkTrees d k n i := by
  classical
  ext T; simp [checkTreesAvoiding]

/-- Subset of `nbtTrees d (k + 1) n i` whose root-child label avoids `j`. -/
noncomputable def nbtTreesAvoiding (d k n : ℕ) (j i : Fin n) :
    Finset (PlantedTree d (k + 1) n) := by
  classical
  exact (nbtTrees d (k + 1) n i).filter fun T ↦ T.childLabel ≠ j

@[simp]
theorem mem_nbtTreesAvoiding {d k n : ℕ} {j i : Fin n} {T : PlantedTree d (k + 1) n} :
    T ∈ nbtTreesAvoiding d k n j i ↔ T.rootLabel = i ∧ IsNBTTree T ∧ T.childLabel ≠ j := by
  classical
  simp [nbtTreesAvoiding, and_assoc]

private lemma consPlantedTree_map_pathTo {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) (a : Fin m.1) (u : (Ts a).shape.NonRoot) :
    (((consPlantedTree i r hr m Ts hroot).shape.pathTo (some (some ⟨a, u⟩))).map
      (consPlantedTree i r hr m Ts hroot).label) =
      i :: ((Ts a).shape.pathTo (some u)).map (Ts a).label := by
  let ℓ : Option (SubtreeShape.node m fun a ↦ (Ts a).shape).NonRoot → Fin n :=
    (consPlantedTree i r hr m Ts hroot).label
  change List.map ℓ ((SubtreeShape.node m fun a ↦ (Ts a).shape).pathTo (some (some ⟨a, u⟩))) =
    i :: List.map (Ts a).label (SubtreeShape.pathTo (Ts a).shape (some u))
  simp only [SubtreeShape.pathTo, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun v _ ↦ consPlantedTree_label_embed i r hr m Ts hroot a v

private lemma isCheckTree_consPlantedTree_iff {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    IsCheckTree (consPlantedTree i r hr m Ts hroot) ↔
      ∀ a : Fin m.1, IsCheckTree (Ts a) ∧ ∀ v : (Ts a).shape.Vertex, (Ts a).label v ≠ i := by
  constructor
  · intro hT a
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · have hu := hT (some ⟨a, u⟩)
      rw [consPlantedTree_map_pathTo] at hu; exact (List.nodup_cons.mp hu).2
    · cases v with
      | none => change (Ts a).rootLabel ≠ i; rw [hroot a]; exact hr
      | some u =>
          have hu := hT (some ⟨a, u⟩)
          rw [consPlantedTree_map_pathTo] at hu
          exact fun heq ↦ (List.nodup_cons.mp hu).1
            (heq ▸ List.mem_map_of_mem (PlantedShape.mem_pathTo_self (Ts a).shape (some u)))
  · rintro hbranches x
    rcases x with _ | ⟨a, u⟩
    · dsimp only [consPlantedTree, PlantedShape.pathTo]
      simp [SubtreeShape.pathTo, hr.symm]
    · rw [consPlantedTree_map_pathTo, List.nodup_cons]
      refine ⟨?_, (hbranches a).1 u⟩
      rw [List.mem_map]; rintro ⟨w, _, hw⟩; exact (hbranches a).2 w hw

private lemma isCheckTree_branch_iff {d h n : ℕ} (T : PlantedTree d (h + 2) n) :
    IsCheckTree T ↔
      ∀ a : Fin T.rootArity.1,
        IsCheckTree (T.branch a) ∧
          ∀ v : (T.branch a).shape.Vertex, (T.branch a).label v ≠ T.rootLabel := by
  conv_lhs => rw [← consPlantedTree_eta T]
  exact isCheckTree_consPlantedTree_iff T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)

private lemma isNBTTree_consPlantedTree_iff {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (Ts : Fin m.1 → PlantedTree d (h + 1) n)
    (hroot : ∀ a : Fin m.1, (Ts a).rootLabel = r) :
    IsNBTTree (consPlantedTree i r hr m Ts hroot) ↔
      ∀ a : Fin m.1, (Ts a).childLabel ≠ i ∧ IsNBTTree (Ts a) := by
  have hshape : ∀ (a : Fin m.1) (u : (Ts a).shape.NonRoot),
      ∃ tail : List (Fin n),
        ((Ts a).shape.pathTo (some u)).map (Ts a).label = r :: (Ts a).childLabel :: tail := by
    intro a u
    obtain ⟨tail, hpath, _⟩ := pathTo_some_shape (Ts a).shape u
    have hr0 : (Ts a).label none = r := hroot a
    exact ⟨tail.map (Ts a).label, by simp [PlantedShape.pathTo, hpath, hr0, PlantedTree.childLabel]⟩
  constructor
  · intro hT a
    refine ⟨?_, fun u ↦ ?_⟩
    · have hu := hT (some ⟨a, (Ts a).shape.rootChild⟩)
      obtain ⟨tail, hp⟩ := hshape a (Ts a).shape.rootChild
      rw [consPlantedTree_map_pathTo, hp] at hu; exact hu.2.2.1.symm
    · have hu := hT (some ⟨a, u⟩)
      obtain ⟨tail, hp⟩ := hshape a u
      rw [consPlantedTree_map_pathTo, hp] at hu; rw [hp]; exact hu.2.2.2
  · rintro hbranches x
    rcases x with _ | ⟨a, u⟩
    · dsimp only [consPlantedTree, PlantedShape.pathTo]
      simpa [SubtreeShape.pathTo, ListNoBacktrack] using hr.symm
    · obtain ⟨hch, hnbt⟩ := hbranches a
      have hu := hnbt u
      obtain ⟨tail, hp⟩ := hshape a u
      rw [consPlantedTree_map_pathTo, hp]; rw [hp] at hu
      exact ⟨hr.symm, (hroot a) ▸ (Ts a).childLabel_ne_rootLabel.symm, hch.symm, hu⟩

theorem isNBTTree_branch_iff {d h n : ℕ} (T : PlantedTree d (h + 2) n) :
    IsNBTTree T ↔
      ∀ a : Fin T.rootArity.1,
        (T.branch a).childLabel ≠ T.rootLabel ∧ IsNBTTree (T.branch a) := by
  conv_lhs => rw [← consPlantedTree_eta T]
  exact isNBTTree_consPlantedTree_iff T.rootLabel T.childLabel T.childLabel_ne_rootLabel
    T.rootArity T.branch (PlantedTree.branch_rootLabel T)

private lemma poly_eval_eq_sum_fin {d : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d) (x : ℝ) :
    f.eval x = ∑ m : Fin (d + 1), f.coeff m.1 * x ^ m.1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), ← Fin.sum_univ_eq_sum_range]

theorem sum_depth_one_bijection {d n : ℕ} (i : Fin n)
    (P : Fin n → Prop) [DecidablePred P] (Φ : PlantedTree d 1 n → ℝ) :
    ∑ T ∈ (barTrees d 1 n i).filter (fun T ↦ P T.childLabel), Φ T =
      ∑ r ∈ (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ P r).attach,
        ∑ c : Fin (d + 1),
          Φ (leafPlantedTree i r.1 (Finset.mem_filter.mp r.2).2.1 c) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun T hT ↦
    ⟨⟨T.childLabel, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        (mem_barTrees.mp (Finset.mem_filter.mp hT).1) ▸ T.childLabel_ne_rootLabel,
        (Finset.mem_filter.mp hT).2⟩⟩,
      SubtreeShape.casesOn (motive := fun h _ ↦ h = 0 → Fin (d + 1)) T.shape
        (fun c _ ↦ c) (fun _ _ hh ↦ nomatch hh) rfl⟩)
    (fun _ _ ↦ by simp) ?_ ?_ ?_
  · intro T₁ hT₁ T₂ hT₂ heq
    have hi₁ : T₁.rootLabel = i := mem_barTrees.mp (Finset.mem_filter.mp hT₁).1
    have hi₂ : T₂.rootLabel = i := mem_barTrees.mp (Finset.mem_filter.mp hT₂).1
    rcases T₁ with ⟨S₁, ℓ₁, hne₁⟩; rcases T₂ with ⟨S₂, ℓ₂, hne₂⟩
    cases S₁ with
    | leaf c₁ =>
        cases S₂ with
        | leaf c₂ =>
            simp only [Sigma.mk.inj_iff, Subtype.mk.injEq] at heq
            obtain ⟨hr_eq, hc_eq⟩ := heq; cases eq_of_heq hc_eq
            refine plantedTree_eq_of_label_eq (funext fun v ↦ ?_)
            rcases v with _ | u
            · exact hi₁.trans hi₂.symm
            · cases u; simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hr_eq
  · rintro ⟨⟨r, hr_mem⟩, c⟩ _
    have hr := (Finset.mem_filter.mp hr_mem).2
    refine ⟨leafPlantedTree i r hr.1 c, Finset.mem_filter.mpr ⟨mem_barTrees.mpr rfl,
      by simpa [leafPlantedTree, PlantedTree.childLabel, SubtreeShape.rootChild] using hr.2⟩, ?_⟩
    ext <;> simp [leafPlantedTree, PlantedTree.childLabel, SubtreeShape.rootChild]
  · intro T hT
    have hi : T.rootLabel = i := mem_barTrees.mp (Finset.mem_filter.mp hT).1
    rcases T with ⟨S, ℓ, hne⟩
    cases S with
    | leaf c =>
        congr 1; refine plantedTree_eq_of_label_eq (funext fun v ↦ ?_)
        rcases v with _ | u
        · exact hi
        · cases u; simp [PlantedTree.childLabel, SubtreeShape.rootChild]

theorem sum_consPlantedTree_fiber {d h n : ℕ} (i r : Fin n) (hr : r ≠ i)
    (m : Fin (d + 1)) (S : Finset (PlantedTree d (h + 1) n))
    (hS : ∀ U ∈ S, U.rootLabel = r) (Φ : PlantedTree d (h + 2) n → ℝ) :
    ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦
        T.childLabel = r ∧ T.rootArity = m ∧ ∀ a : Fin T.rootArity.1, T.branch a ∈ S), Φ T =
      ∑ Ts : (Fin m.1 → {U : PlantedTree d (h + 1) n // U ∈ S}),
        Φ (consPlantedTree i r hr m (fun a ↦ (Ts a).1) (fun a ↦ hS (Ts a).1 (Ts a).2)) := by
  let Fset := (barTrees d (h + 2) n i).filter (fun T ↦
    T.childLabel = r ∧ T.rootArity = m ∧ ∀ a : Fin T.rootArity.1, T.branch a ∈ S)
  let Dom := Fin m.1 → ↥S
  let Cod := ↥Fset
  let e : Dom ≃ Cod :=
    { toFun := fun Ts ↦
        ⟨consPlantedTree i r hr m (fun a ↦ (Ts a).1) (fun a ↦ hS (Ts a).1 (Ts a).2), by
          refine Finset.mem_filter.mpr
            ⟨mem_barTrees.mpr rfl, consPlantedTree_childLabel _ _ _ _ _ _, rfl, fun a ↦ ?_⟩
          rw [consPlantedTree_branch_cast]; exact (Ts a).2⟩
      invFun := fun T a ↦ by
        have hmem := Finset.mem_filter.mp T.2
        exact ⟨T.1.branch (a.cast (congrArg Fin.val hmem.2.2.1).symm), hmem.2.2.2 _⟩
      left_inv := fun Ts ↦ funext fun a ↦ Subtype.ext
        (consPlantedTree_branch i r hr m (fun b ↦ (Ts b).1) (fun b ↦ hS (Ts b).1 (Ts b).2) a)
      right_inv := fun ⟨T, hT⟩ ↦ by
        apply Subtype.ext
        have hmem := Finset.mem_filter.mp hT
        have hi : T.rootLabel = i := mem_barTrees.mp hmem.1
        have hr_eq : T.childLabel = r := hmem.2.1
        have hm_eq : T.rootArity = m := hmem.2.2.1
        rcases T with ⟨S₀, ℓ, hne⟩
        cases S₀ with
        | node m' ch =>
            change m' = m at hm_eq; subst hm_eq
            have hr_eq' : ℓ (some none) = r := by
              simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hr_eq
            have hi' : ℓ none = i := hi
            subst hi'; subst hr_eq'
            exact consPlantedTree_eta ⟨SubtreeShape.node m' ch, ℓ, hne⟩ }
  change ∑ T ∈ Fset, Φ T = ∑ Ts : Dom, _
  rw [← Finset.sum_coe_sort Fset]
  exact (Fintype.sum_equiv e _ (fun T : Cod ↦ Φ T.1) (fun _ ↦ rfl)).symm

private lemma sum_barTrees_partition {d h n : ℕ} (i : Fin n)
    (P : Fin n → Prop) [DecidablePred P]
    (B : Fin n → Finset (PlantedTree d (h + 1) n))
    (Φ : PlantedTree d (h + 2) n → ℝ) :
    ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦
        P T.childLabel ∧ ∀ a : Fin T.rootArity.1, T.branch a ∈ B T.childLabel), Φ T =
      ∑ r ∈ (Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ P r)).attach,
        ∑ m : Fin (d + 1),
          ∑ T ∈ (barTrees d (h + 2) n i).filter (fun T ↦
              T.childLabel = r.1 ∧ T.rootArity = m ∧
                ∀ a : Fin T.rootArity.1, T.branch a ∈ B r.1), Φ T := by
  classical
  let Rset := (Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ P r)).attach
  let fiber (r : {x : Fin n // x ∈ Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ P r)})
      (m : Fin (d + 1)) :=
    (barTrees d (h + 2) n i).filter (fun T ↦
      T.childLabel = r.1 ∧ T.rootArity = m ∧ ∀ a : Fin T.rootArity.1, T.branch a ∈ B r.1)
  symm; rw [Finset.sum_comm]
  have hstep1 : ∀ m : Fin (d + 1),
      (∑ r ∈ Rset, ∑ T ∈ fiber r m, Φ T) = ∑ T ∈ Rset.biUnion (fun r ↦ fiber r m), Φ T :=
    fun m ↦ (Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun T h₁ h₂ ↦
      hne (Subtype.ext ((Finset.mem_filter.mp h₁).2.1.symm.trans
        (Finset.mem_filter.mp h₂).2.1))).symm
  rw [Finset.sum_congr rfl fun m _ ↦ hstep1 m, ← Finset.sum_biUnion (by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun T h₁ h₂ ↦ hne ?_
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_biUnion.mp h₂
    exact (Finset.mem_filter.mp hr₁).2.2.1.symm.trans (Finset.mem_filter.mp hr₂).2.2.1)]
  congr 1; ext T
  simp only [Rset, fiber, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_attach, Finset.mem_filter, Subtype.exists]
  exact ⟨fun ⟨m, r, ⟨_, hPr⟩, hroot, hch_eq, _, hbr⟩ ↦
    ⟨hroot, hch_eq.symm ▸ hPr, fun a ↦ hch_eq ▸ hbr a⟩,
    fun ⟨hroot, hch, hbr⟩ ↦
      ⟨T.rootArity, T.childLabel,
        ⟨(mem_barTrees.mp hroot) ▸ T.childLabel_ne_rootLabel, hch⟩, hroot, rfl, rfl, hbr⟩⟩

/-- Tree expansion of $\check{x}^k_{(A), i}$ for an arbitrary cavity set `A` (`arxiv.tex`,
line 1719). -/
theorem cxIter_eq_sum_checkTreesAvoiding {d k n : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (A : Finset (Fin n)) (i : Fin n) :
    cxIter f W k A i =
      ∑ T ∈ checkTreesAvoiding d k n A i, treeWeightW W T * treeGamma f T * treeCx 0 T := by
  classical
  induction k generalizing A i with
  | zero =>
      have hemp : checkTreesAvoiding d 0 n A i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; exact fun T _ ↦ T.shape.elim
      simp [hemp]
  | succ k ih =>
      by_cases hi : i ∈ A
      · have hemp : checkTreesAvoiding d (k + 1) n A i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro T hT
          have hmem := Finset.mem_filter.mp hT
          have hroot : T.label none = i := (mem_checkTrees.mp hmem.1).1
          exact hmem.2 none (hroot.symm ▸ hi)
        simp [hi, hemp]
      · cases k with
        | zero =>
            rw [cxIter_succ_of_notMem f W 0 hi]
            have hset : checkTreesAvoiding d 1 n A i =
                (barTrees d 1 n i).filter (fun T ↦ T.childLabel ∉ insert i A) := by
              ext T
              simp only [checkTreesAvoiding, Finset.mem_filter, mem_checkTrees, mem_barTrees]
              rcases T with ⟨S, ℓ, hne⟩
              cases S with
              | leaf c =>
                  refine ⟨fun ⟨⟨hroot, _⟩, hav⟩ ↦ ⟨hroot, ?_⟩,
                    fun ⟨hroot, hch⟩ ↦ ⟨⟨hroot, fun u ↦ ?_⟩, fun v ↦ ?_⟩⟩
                  · rw [Finset.mem_insert, not_or]
                    have hne0 : ℓ (some ()) ≠ i := by
                      rw [← hroot]
                      simpa [PlantedTree.rootLabel, PlantedShape.parent,
                        SubtreeShape.parent] using hne ()
                    exact ⟨by simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hne0,
                      by simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hav (some ())⟩
                  · cases u
                    change List.Nodup [ℓ none, ℓ (some ())]
                    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
                      not_false_eq_true, List.nodup_nil, and_self, and_true]
                    exact fun h ↦ hne ()
                      (by simpa [PlantedShape.parent, SubtreeShape.parent] using h.symm)
                  · rcases v with _ | u
                    · exact fun hA ↦ hi (hroot ▸ hA)
                    · cases u; intro hA
                      refine hch (Finset.mem_insert_of_mem ?_)
                      simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hA
            let Φ₁ : PlantedTree d 1 n → ℝ :=
              fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T
            have hset_sum :
                ∑ T ∈ checkTreesAvoiding d 1 n A i, Φ₁ T =
                  ∑ r ∈ (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ∉ insert i A).attach,
                    ∑ c : Fin (d + 1),
                      Φ₁ (leafPlantedTree i r.1 (Finset.mem_filter.mp r.2).2.1 c) := by
              rw [hset]; exact sum_depth_one_bijection i (· ∉ insert i A) Φ₁
            refine Eq.trans ?_ hset_sum.symm
            have hfilt :
                (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ∉ insert i A) =
                  Finset.univ.filter (· ∉ insert i A) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              tauto
            rw [← Finset.sum_attach (Finset.univ.filter (· ∉ insert i A))]
            refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hfilt.symm ▸ r.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _)
              (fun r₁ _ r₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun r _ ↦ ⟨⟨r.1, hfilt ▸ r.2⟩, Finset.mem_attach _ _, rfl⟩) fun r _ ↦ ?_
            simp only [Φ₁, cxIter_zero, ← Polynomial.coeff_zero_eq_eval_zero]
            rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
            · rw [treeWeightW_leafPlantedTree, treeGamma_leafPlantedTree,
                treeCx_zero_leafPlantedTree, hW.apply r.1 i]; simp
            · intro c _ hc0
              have hc0' : c.1 ≠ 0 := fun h0 ↦ hc0 (Fin.ext h0)
              simp [treeCx_zero_leafPlantedTree, hc0']
            · exact fun habs ↦ absurd (Finset.mem_univ _) habs
        | succ h =>
            rw [cxIter_succ_of_notMem f W (h + 1) hi]
            have hset : checkTreesAvoiding d (h + 2) n A i =
                (barTrees d (h + 2) n i).filter (fun T ↦
                  T.childLabel ∉ insert i A ∧
                    ∀ a : Fin T.rootArity.1,
                      T.branch a ∈ checkTreesAvoiding d (h + 1) n (insert i A) T.childLabel) := by
              ext T
              simp only [checkTreesAvoiding, Finset.mem_filter, mem_checkTrees, mem_barTrees]
              refine ⟨fun ⟨⟨hroot, hchk⟩, hav⟩ ↦ ⟨hroot, ?_, fun a ↦ ?_⟩,
                fun ⟨hroot, hch, hbr⟩ ↦ ⟨⟨hroot, ?_⟩, ?_⟩⟩
              · rw [Finset.mem_insert, not_or]
                exact ⟨hroot ▸ T.childLabel_ne_rootLabel, hav (some T.shape.rootChild)⟩
              · have hiff := (isCheckTree_branch_iff T).mp hchk a
                refine ⟨⟨PlantedTree.branch_rootLabel T a, hiff.1⟩, fun v ↦ ?_⟩
                rw [Finset.mem_insert, not_or]
                refine ⟨hroot ▸ hiff.2 v, ?_⟩
                rcases T with ⟨S, ℓ, hne⟩
                cases S with
                | node m ch => exact hav (embedBranchVertex a v)
              · rw [isCheckTree_branch_iff]
                intro a
                obtain ⟨⟨_, hchk_a⟩, hav_a⟩ := hbr a
                exact ⟨hchk_a, fun v heq ↦ hav_a v (by simp [heq, hroot])⟩
              · rcases T with ⟨S, ℓ, hne⟩
                cases S with
                | node m ch =>
                    intro v; rcases v with _ | u
                    · exact fun hA ↦ hi (hroot ▸ hA)
                    · rcases u with _ | ⟨a, u⟩
                      · intro hA; refine hch (Finset.mem_insert_of_mem ?_)
                        simpa [PlantedTree.childLabel, SubtreeShape.rootChild] using hA
                      · intro hA; refine (hbr a).2 (some u) (Finset.mem_insert_of_mem ?_)
                        simpa [branch_mk_label, embedBranchVertex] using hA
            have hpart := sum_barTrees_partition i (· ∉ insert i A)
              (checkTreesAvoiding d (h + 1) n (insert i A))
              (fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T)
            rw [← hset] at hpart
            refine Eq.trans ?_ hpart.symm
            have hfilt :
                (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ∉ insert i A) =
                  Finset.univ.filter (· ∉ insert i A) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              tauto
            rw [← Finset.sum_attach (Finset.univ.filter (· ∉ insert i A))]
            refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hfilt.symm ▸ r.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _)
              (fun r₁ _ r₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun r _ ↦ ⟨⟨r.1, hfilt ▸ r.2⟩, Finset.mem_attach _ _, rfl⟩) fun r _ ↦ ?_
            have hr_ne : r.1 ≠ i := by
              rintro heq; exact (Finset.mem_filter.mp r.2).2 (by simp [heq])
            rw [poly_eval_eq_sum_fin hf, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hfib := sum_consPlantedTree_fiber i r.1 hr_ne m
              (checkTreesAvoiding d (h + 1) n (insert i A) r.1)
              (fun U hU ↦ (mem_checkTrees.mp (Finset.mem_filter.mp hU).1).1)
              (fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T)
            refine Eq.trans ?_ hfib.symm
            simp only [treeWeightW_consPlantedTree, treeGamma_consPlantedTree,
              treeCx_zero_consPlantedTree]
            rw [ih (insert i A) r.1]
            have hprod :
                (∑ U ∈ checkTreesAvoiding d (h + 1) n (insert i A) r.1,
                    treeWeightW W U * treeGamma f U * treeCx 0 U) ^ m.1 =
                  ∑ Ts : (Fin m.1 → {U // U ∈ checkTreesAvoiding d (h + 1) n (insert i A) r.1}),
                    ∏ a : Fin m.1,
                      (treeWeightW W (Ts a).1 * treeGamma f (Ts a).1 * treeCx 0 (Ts a).1) := by
              rw [← Finset.sum_coe_sort (checkTreesAvoiding d (h + 1) n (insert i A) r.1)]
              calc (∑ U : {U // U ∈ checkTreesAvoiding d (h + 1) n (insert i A) r.1},
                      treeWeightW W U.1 * treeGamma f U.1 * treeCx 0 U.1) ^ m.1
                  = ∏ _a : Fin m.1,
                      ∑ U : {U // U ∈ checkTreesAvoiding d (h + 1) n (insert i A) r.1},
                        treeWeightW W U.1 * treeGamma f U.1 * treeCx 0 U.1 := by simp
                _ = _ := Fintype.prod_sum _
            rw [hprod, hW.apply i r.1, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Ts _ ↦ ?_
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring

/-- **Tree expansion of $\check{x}^k_i$** (`arxiv.tex`, line 1719):
$\check{x}^k_i = \sum_{T \in \widecheck{\mathcal{T}}^k_i} W(T) \Gamma(T) \check{x}(T)$. -/
theorem cxIter_eq_sum_checkTrees {d k n : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (i : Fin n) :
    cxIter f W k ∅ i =
      ∑ T ∈ checkTrees d k n i, treeWeightW W T * treeGamma f T * treeCx 0 T := by
  simpa using cxIter_eq_sum_checkTreesAvoiding hf hW ∅ i

/-- Tree expansion of the non-backtracking message iterate $\check{z}^{k+1}_{(j), i}$. -/
theorem czCavityIter_eq_sum_nbtTreesAvoiding {d k n : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hdiag : ∀ r : Fin n, W r r = 0)
    (j i : Fin n) :
    czCavityIter f W (k + 1) j i =
      ∑ T ∈ nbtTreesAvoiding d k n j i, treeWeightW W T * treeGamma f T * treeCx 0 T := by
  classical
  induction k generalizing j i with
  | zero =>
      rw [czCavityIter_succ]
      have hsum :
          ∑ r ∈ Finset.univ.filter (· ≠ j), W i r * f.eval (czCavityIter f W 0 i r) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j), W i r * f.eval 0 := by
        simp only [czCavityIter_zero]; symm
        refine Finset.sum_subset
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.2⟩) ?_
        intro r hr hnot
        have hri : r = i := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne, (Finset.mem_filter.mp hr).2⟩)
        simp [hri, hdiag i]
      have hset : nbtTreesAvoiding d 0 n j i =
          (barTrees d 1 n i).filter (fun T ↦ T.childLabel ≠ j) := by
        ext T
        simp only [nbtTreesAvoiding, Finset.mem_filter, mem_nbtTrees, mem_barTrees]
        rcases T with ⟨S, ℓ, hne⟩
        cases S with
        | leaf c =>
            refine ⟨fun ⟨⟨hroot, _⟩, hch⟩ ↦ ⟨hroot, hch⟩,
              fun ⟨hroot, hch⟩ ↦ ⟨⟨hroot, fun u ↦ ?_⟩, hch⟩⟩
            cases u
            change ListNoBacktrack [ℓ none, ℓ (some ())]
            exact fun h ↦ hne ()
              (by simpa [PlantedShape.parent, SubtreeShape.parent] using h.symm)
      let Φ₁ : PlantedTree d 1 n → ℝ :=
        fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T
      have hset_sum :
          ∑ T ∈ nbtTreesAvoiding d 0 n j i, Φ₁ T =
            ∑ r ∈ (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ≠ j).attach,
              ∑ c : Fin (d + 1),
                Φ₁ (leafPlantedTree i r.1 (Finset.mem_filter.mp r.2).2.1 c) := by
        rw [hset]; exact sum_depth_one_bijection i (· ≠ j) Φ₁
      refine Eq.trans hsum (Eq.trans ?_ hset_sum.symm)
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Φ₁, ← Polynomial.coeff_zero_eq_eval_zero]
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
      · rw [treeWeightW_leafPlantedTree, treeGamma_leafPlantedTree,
          treeCx_zero_leafPlantedTree, hW.apply r.1 i]; simp
      · intro c _ hc0
        have hc0' : c.1 ≠ 0 := fun h0 ↦ hc0 (Fin.ext h0)
        simp [treeCx_zero_leafPlantedTree, hc0']
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  | succ h ih =>
      rw [czCavityIter_succ]
      have hsum :
          ∑ r ∈ Finset.univ.filter (· ≠ j), W i r * f.eval (czCavityIter f W (h + 1) i r) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j),
              W i r * f.eval (czCavityIter f W (h + 1) i r) := by
        symm
        refine Finset.sum_subset
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.2⟩) ?_
        intro r hr hnot
        have hri : r = i := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne, (Finset.mem_filter.mp hr).2⟩)
        simp [hri, hdiag i]
      have hset : nbtTreesAvoiding d (h + 1) n j i =
          (barTrees d (h + 2) n i).filter (fun T ↦
            T.childLabel ≠ j ∧
              ∀ a : Fin T.rootArity.1,
                T.branch a ∈ nbtTreesAvoiding d h n i T.childLabel) := by
        ext T
        simp only [nbtTreesAvoiding, Finset.mem_filter, mem_nbtTrees, mem_barTrees]
        refine ⟨fun ⟨⟨hroot, hnbt⟩, hch⟩ ↦ ⟨hroot, hch, fun a ↦ ?_⟩,
          fun ⟨hroot, hch, hbr⟩ ↦ ⟨⟨hroot, ?_⟩, hch⟩⟩
        · have hiff := (isNBTTree_branch_iff T).mp hnbt a
          exact ⟨⟨PlantedTree.branch_rootLabel T a, hiff.2⟩, hroot ▸ hiff.1⟩
        · rw [isNBTTree_branch_iff]
          intro a
          obtain ⟨⟨_, hnbt_a⟩, hch_a⟩ := hbr a
          exact ⟨hroot.symm ▸ hch_a, hnbt_a⟩
      have hpart := sum_barTrees_partition i (· ≠ j) (nbtTreesAvoiding d h n i)
        (fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T)
      rw [← hset] at hpart
      refine Eq.trans hsum (Eq.trans ?_ hpart.symm)
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_ne : r.1 ≠ i := (Finset.mem_filter.mp r.2).2.1
      rw [poly_eval_eq_sum_fin hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfib := sum_consPlantedTree_fiber i r.1 hr_ne m (nbtTreesAvoiding d h n i r.1)
        (fun U hU ↦ (mem_nbtTrees.mp (Finset.mem_filter.mp hU).1).1)
        (fun T ↦ treeWeightW W T * treeGamma f T * treeCx 0 T)
      refine Eq.trans ?_ hfib.symm
      simp only [treeWeightW_consPlantedTree, treeGamma_consPlantedTree,
        treeCx_zero_consPlantedTree]
      rw [ih i r.1]
      have hprod :
          (∑ U ∈ nbtTreesAvoiding d h n i r.1,
              treeWeightW W U * treeGamma f U * treeCx 0 U) ^ m.1 =
            ∑ Ts : (Fin m.1 → {U // U ∈ nbtTreesAvoiding d h n i r.1}),
              ∏ a : Fin m.1,
                (treeWeightW W (Ts a).1 * treeGamma f (Ts a).1 * treeCx 0 (Ts a).1) := by
        rw [← Finset.sum_coe_sort (nbtTreesAvoiding d h n i r.1)]
        calc (∑ U : {U // U ∈ nbtTreesAvoiding d h n i r.1},
                treeWeightW W U.1 * treeGamma f U.1 * treeCx 0 U.1) ^ m.1
            = ∏ _a : Fin m.1,
                ∑ U : {U // U ∈ nbtTreesAvoiding d h n i r.1},
                  treeWeightW W U.1 * treeGamma f U.1 * treeCx 0 U.1 := by simp
          _ = _ := Fintype.prod_sum _
      rw [hprod, hW.apply i r.1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Ts _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring

/-- **Tree expansion of $\check{z}^k_i$** (`arxiv.tex`, line 1717):
$\check{z}^k_i = \sum_{T \in \mathcal{T}^k_i} W(T) \Gamma(T) \check{x}(T)$. -/
theorem czIter_eq_sum_nbtTrees {d k n : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ d)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hdiag : ∀ r : Fin n, W r r = 0)
    (i : Fin n) :
    czIter f W k i =
      ∑ T ∈ nbtTrees d k n i, treeWeightW W T * treeGamma f T * treeCx 0 T := by
  classical
  cases k with
  | zero =>
      have hemp : nbtTrees d 0 n i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T _
        exact T.shape.elim
      simp [hemp]
  | succ k =>
      have heq_iter : czIter f W (k + 1) i = czCavityIter f W (k + 1) i i := by
        rw [czIter_succ, czCavityIter_succ]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        have hri : r = i := by
          by_contra hne
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
        simp [hri, hdiag i]
      have heq_trees : nbtTrees d (k + 1) n i = nbtTreesAvoiding d k n i i := by
        ext T
        simp only [nbtTreesAvoiding, Finset.mem_filter, mem_nbtTrees]
        exact ⟨fun ⟨hroot, hnbt⟩ ↦ ⟨⟨hroot, hnbt⟩, hroot ▸ T.childLabel_ne_rootLabel⟩,
          fun ⟨h, _⟩ ↦ h⟩
      rw [heq_iter, heq_trees]
      exact czCavityIter_eq_sum_nbtTreesAvoiding hf hW hdiag i i

end Papers.arxiv_2604_25535
