module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeavittPathAlgebra.Examples
public import PaperLib.RepresentationTheory.LinearGroup.TransvectionBireflection.Basic
public import PaperLib.RingTheory.SimpleRing.PurelyInfinite
public import Mathlib.Data.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Shared Carriers and Definitions for `arXiv:2607.10351v1`

This module provides the shared paper-level types, canonical `TauCeti` / `PaperLib` carrier
aliases, and core definitions used across the formalization of Huynh Viet Khanh and Vo Hoang Thanh,
*Matrix generators for the unit groups of $L_K(1,d)$* (`arXiv:2607.10351v1`).

## Main declarations

* `Papers.arxiv_2607_10351.Word`, `Papers.arxiv_2607_10351.CantorSpace`: finite words
  `List (Fin d)` and infinite path space `ℕ → Fin d`.
* `Papers.arxiv_2607_10351.cylinder`, `Papers.arxiv_2607_10351.prependWord`: aliases for
  `PiNat.wordCylinder` and `PiNat.prependWord` (`TauCeti.Topology.Instances.CantorSpace`).
* `Papers.arxiv_2607_10351.realWord`, `Papers.arxiv_2607_10351.ghostWord`: real path
  monomials $\alpha$ and ghost path monomials $\alpha^*$ in `TauCeti.leavittAlgebra R d`.
* `Papers.arxiv_2607_10351.IsLeafSet`, `Papers.arxiv_2607_10351.IsFullRootedSubtree`,
  `Papers.arxiv_2607_10351.IsSimpleExpansionLeafSet`,
  `Papers.arxiv_2607_10351.OrderedLeafSet`: $d$-ary leaf sets via cylinder partitions, leaves
  of finite full rooted subtrees, simple expansions, and ordered leaf sets.
* `Papers.arxiv_2607_10351.diagonalSubgroup`, `Papers.arxiv_2607_10351.IsGERing`: aliases
  for `TauCeti.diagonalTorus` and `Ring.IsGERing`.

## Source correspondence

* Sections 2, 3, 4, and 7 of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### Words, Cantor space, cylinders, and path monomials -/

/-- Finite words `List (Fin d)` in the $d$-petal rose quiver $R_d$. -/
abbrev Word (d : ℕ) : Type := List (Fin d)

/-- The infinite path space $\{0, \dots, d-1\}^{\mathbb{N}}$ of the $d$-petal rose $R_d$. -/
abbrev CantorSpace (d : ℕ) : Type := ℕ → Fin d

/-- The cylinder set $Z(\alpha) = \{\alpha \xi : \xi \in \{0, \dots, d-1\}^{\mathbb{N}}\}$,
backed by `PiNat.wordCylinder`. -/
abbrev cylinder {d : ℕ} (u : Word d) : Set (CantorSpace d) :=
  PiNat.wordCylinder u

@[simp]
theorem mem_cylinder_iff {d : ℕ} {u : Word d} {ξ : CantorSpace d} :
    ξ ∈ cylinder u ↔ ∀ k : Fin u.length, ξ k.val = u[k.val] :=
  ⟨fun h k ↦ PiNat.mem_wordCylinder_iff.mp h k.val k.isLt,
    fun h ↦ PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ h ⟨i, hi⟩⟩

/-- Prepending a finite word `u` to an infinite tail `η : CantorSpace d`, backed by
`PiNat.prependWord`. -/
abbrev prependWord {d : ℕ} (u : Word d) (η : CantorSpace d) : CantorSpace d :=
  PiNat.prependWord u η

@[simp]
theorem prependWord_apply_lt {d : ℕ} (u : Word d) (η : CantorSpace d) {n : ℕ}
    (hn : n < u.length) : prependWord u η n = u[n] :=
  PiNat.prependWord_apply_of_lt hn

@[simp]
theorem prependWord_apply_ge {d : ℕ} (u : Word d) (η : CantorSpace d) {n : ℕ}
    (hn : u.length ≤ n) : prependWord u η n = η (n - u.length) :=
  PiNat.prependWord_apply_of_le hn

theorem prependWord_mem_cylinder {d : ℕ} (u : Word d) (η : CantorSpace d) :
    prependWord u η ∈ cylinder u :=
  PiNat.prependWord_mem_wordCylinder u η

/-- Dropping a prefix of length `u.length` from an infinite sequence `ξ : CantorSpace d`. -/
def dropWord {d : ℕ} (u : Word d) (ξ : CantorSpace d) : CantorSpace d :=
  fun k ↦ ξ (u.length + k)

theorem dropWord_def {d : ℕ} (u : Word d) (ξ : CantorSpace d) :
    dropWord u ξ = fun k ↦ ξ (u.length + k) := by
  funext k
  rw [dropWord]

@[simp]
theorem dropWord_apply {d : ℕ} (u : Word d) (ξ : CantorSpace d) (k : ℕ) :
    dropWord u ξ k = ξ (u.length + k) := by
  rw [dropWord]

/-- Two words are prefix-incomparable if neither is a prefix of the other. -/
def PrefixIncomparable {d : ℕ} (u v : Word d) : Prop :=
  ¬ (u <+: v) ∧ ¬ (v <+: u)

theorem prefixIncomparable_def {d : ℕ} (u v : Word d) :
    PrefixIncomparable u v = (¬ (u <+: v) ∧ ¬ (v <+: u)) := by
  rw [PrefixIncomparable]

@[simp]
theorem prefixIncomparable_iff {d : ℕ} {u v : Word d} :
    PrefixIncomparable u v ↔ ¬ (u <+: v) ∧ ¬ (v <+: u) :=
  Iff.rfl

/-- The real path element $\alpha = a_{i_1} \cdots a_{i_r} \in L_R(1, d)$. -/
noncomputable def realWord (R : Type*) [CommRing R] (d : ℕ) (u : Word d) :
    leavittAlgebra R d :=
  (u.map fun i ↦ ghostArrow R (RoseQuiver.petal i)).prod

/-- The ghost path element $\alpha^* = a_{i_r}^* \cdots a_{i_1}^* \in L_R(1, d)$. -/
noncomputable def ghostWord (R : Type*) [CommRing R] (d : ℕ) (u : Word d) :
    leavittAlgebra R d :=
  (u.reverse.map fun i ↦ realArrow R (RoseQuiver.petal i)).prod

theorem realWord_def (R : Type*) [CommRing R] (d : ℕ) (u : Word d) :
    realWord R d u = (u.map fun i ↦ ghostArrow R (RoseQuiver.petal i)).prod := by
  rw [realWord]

theorem ghostWord_def (R : Type*) [CommRing R] (d : ℕ) (u : Word d) :
    ghostWord R d u = (u.reverse.map fun i ↦ realArrow R (RoseQuiver.petal i)).prod := by
  rw [ghostWord]

/-! ### Leaf sets, full rooted subtrees, simple expansions, and ordered leaf sets -/

/-- A finite subset $C \subseteq \{0, \dots, d-1\}^*$ is a *$d$-ary leaf set* if its cylinder sets
$Z(\gamma)$ ($\gamma \in C$) partition the infinite path space $\{0, \dots, d-1\}^{\mathbb{N}}$. -/
def IsLeafSet (d : ℕ) (C : Finset (Word d)) : Prop :=
  ∀ ξ : CantorSpace d, ∃! u ∈ C, ξ ∈ cylinder u

theorem isLeafSet_def (d : ℕ) (C : Finset (Word d)) :
    IsLeafSet d C = ∀ ξ : CantorSpace d, ∃! u ∈ C, ξ ∈ cylinder u := by
  rw [IsLeafSet]

@[simp]
theorem isLeafSet_iff {d : ℕ} {C : Finset (Word d)} :
    IsLeafSet d C ↔ ∀ ξ : CantorSpace d, ∃! u ∈ C, ξ ∈ cylinder u :=
  Iff.rfl

/-- Simple expansion of a leaf $\gamma \in C$ into its $d$ children $\gamma a_0, \dots,
\gamma a_{d-1}$. -/
def simpleExpand {d : ℕ} (C : Finset (Word d)) (γ : Word d) : Finset (Word d) :=
  C.erase γ ∪ Finset.univ.image fun i : Fin d ↦ γ ++ [i]

theorem simpleExpand_def {d : ℕ} (C : Finset (Word d)) (γ : Word d) :
    simpleExpand C γ = C.erase γ ∪ Finset.univ.image fun i : Fin d ↦ γ ++ [i] := by
  rw [simpleExpand]

/-- A finite subset $S \subseteq \{0, \dots, d-1\}^*$ is a *full rooted subtree* of the $d$-ary
tree if it contains the root `[]`, is closed under predecessors, and every vertex of $S$ has
either all $d$ children in $S$ or no children in $S$. -/
def IsFullRootedSubtree (d : ℕ) (S : Finset (Word d)) : Prop :=
  [] ∈ S ∧
    (∀ (u : Word d) (i : Fin d), u ++ [i] ∈ S → u ∈ S) ∧
    (∀ u ∈ S, (∀ i : Fin d, u ++ [i] ∈ S) ∨ (∀ i : Fin d, u ++ [i] ∉ S))

theorem isFullRootedSubtree_def (d : ℕ) (S : Finset (Word d)) :
    IsFullRootedSubtree d S =
      ([] ∈ S ∧
        (∀ (u : Word d) (i : Fin d), u ++ [i] ∈ S → u ∈ S) ∧
        (∀ u ∈ S, (∀ i : Fin d, u ++ [i] ∈ S) ∨ (∀ i : Fin d, u ++ [i] ∉ S))) := by
  rw [IsFullRootedSubtree]

/-- The set of leaves of a finite subtree $S$ of the $d$-ary tree, consisting of vertices of $S$
with no children in $S$. -/
def subtreeLeaves (d : ℕ) (S : Finset (Word d)) : Finset (Word d) :=
  S.filter fun u ↦ ∀ i : Fin d, u ++ [i] ∉ S

theorem subtreeLeaves_def (d : ℕ) (S : Finset (Word d)) :
    subtreeLeaves d S = S.filter fun u ↦ ∀ i : Fin d, u ++ [i] ∉ S := by
  rw [subtreeLeaves]

@[simp]
theorem mem_subtreeLeaves_iff {d : ℕ} {S : Finset (Word d)} {u : Word d} :
    u ∈ subtreeLeaves d S ↔ u ∈ S ∧ ∀ i : Fin d, u ++ [i] ∉ S := by
  rw [subtreeLeaves, Finset.mem_filter]

/-- Inductive characterization of finite $d$-ary leaf sets as finite subsets of
$\{0, \dots, d-1\}^*$ obtained from `{[]}` by finitely many simple expansions. -/
inductive IsSimpleExpansionLeafSet (d : ℕ) : Finset (Word d) → Prop
  /-- The singleton root `{[]}` is a simple-expansion leaf set. -/
  | root : IsSimpleExpansionLeafSet d {[]}
  /-- Expanding a leaf `γ ∈ C` into its `d` children preserves `IsSimpleExpansionLeafSet`. -/
  | expand {C : Finset (Word d)} (hC : IsSimpleExpansionLeafSet d C) {γ : Word d} (hγ : γ ∈ C) :
      IsSimpleExpansionLeafSet d (simpleExpand C γ)

/-- An *ordered $d$-ary leaf set* of cardinality $n$ is an injective tuple
$C = (\gamma_0, \dots, \gamma_{n-1})$ whose image is a $d$-ary leaf set. -/
structure OrderedLeafSet (d n : ℕ) : Type where
  /-- The underlying injective family of words. -/
  word : Fin n → Word d
  /-- Injectivity of the enumeration. -/
  injective : Function.Injective word
  /-- The image forms a $d$-ary leaf set. -/
  isLeafSet : IsLeafSet d (Finset.univ.image word)

/-! ### Canonical diagonal torus and GE-ring aliases -/

/-- The subgroup $D_n(R) \le \GL_n(R)$ of invertible diagonal matrices, backed by
`TauCeti.diagonalTorus`. -/
abbrev diagonalSubgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (GL (Fin n) R) :=
  TauCeti.diagonalTorus R n

/-- A unital ring $R$ is a *$\mathrm{GE}$-ring* if $\GL_n(R) = \langle E_n(R), D_n(R) \rangle$
for every $n \ge 2$, backed by `Ring.IsGERing`. -/
abbrev IsGERing := Ring.IsGERing

end Papers.arxiv_2607_10351

end
