module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Metric

/-!
# Kernel Dependency Graphs, Classical/Constructive Partition, and Axiom Depth

Formalizes the kernel-level dependency graph, classical/constructive partition, shortest-chain
axiom distance, depth-bucket stratification, and choice-conditioned axiom depth of Section 1,
Section 2, Section 3, and Appendix C.2 of Rodrigo Mendoza-Smith, *Geometric Measurements of the
Axiom of Choice in Neural Proof Embeddings* (`arXiv:2606.28572v1`).

## Main declarations

- `Papers.arxiv_2606_28572.KernelAxiom`: Lean 4's three kernel-tracked foundational axioms
  (`propext`, `quotSound`, `choice`).
- `Papers.arxiv_2606_28572.DependsOn`, `Papers.arxiv_2606_28572.isClassical`,
  `Papers.arxiv_2606_28572.isConstructive`,
  `Papers.arxiv_2606_28572.card_isClassical_add_card_isConstructive`: transitive axiom
  dependence and exact classical/constructive partition of declarations.
- `Papers.arxiv_2606_28572.isAcyclic_of_rank_lt`: topological acyclicity of dependency graphs
  in which declarations invoke only strictly earlier declarations.
- `Papers.arxiv_2606_28572.axiomEDist`, `Papers.arxiv_2606_28572.axiomDist`,
  `Papers.arxiv_2606_28572.exists_isPath_length_eq_axiomDist`,
  `Papers.arxiv_2606_28572.exists_adj_axiomDist_succ`: extended and finite shortest-chain
  distance to a foundational axiom, shortest simple-path realization, and Bellman–Ford predecessor
  step.
- `Papers.arxiv_2606_28572.DepthBucket`, `Papers.arxiv_2606_28572.DepthBucket.classify`,
  `Papers.arxiv_2606_28572.DepthBucket.exists_mem_of_two_le`: stratification of classical proofs
  at depth `≥ 2` into disjoint depth buckets.
- `Papers.arxiv_2606_28572.constructiveSubdigraph`,
  `Papers.arxiv_2606_28572.conditionalAxiomEDist`,
  `Papers.arxiv_2606_28572.conditionalAxiomDist`,
  `Papers.arxiv_2606_28572.conditionalAxiomEDist_eq_axiomEDist`: choice-conditioned induced
  subdigraph and conditional axiom distance for `propext` and `Quot.sound`.

## Source correspondence

- Section 1: `KernelAxiom`, `DependsOn`, `isClassical`, `isConstructive`,
  `isAcyclic_of_rank_lt`, `axiomEDist`, `axiomDist`, `exists_isPath_length_eq_axiomDist`,
  `exists_adj_axiomDist_succ`.
- Section 2: `DepthBucket`, `DepthBucket.classify`,
  `DepthBucket.exists_mem_of_two_le`.
- Section 3 & Appendix C.2: `constructiveSubdigraph`,
  `conditionalAxiomEDist`, `conditionalAxiomDist`, `axiomEDist_le_conditionalAxiomEDist`,
  `conditionalAxiomEDist_eq_axiomEDist`, `conditionalAxiomDist_eq_axiomDist`.

## Formalization Notes

None.
-/

public section

open Finset Relation

namespace Papers.arxiv_2606_28572

/-! ### Foundational Kernel Axioms -/

/-- The three foundational axioms tracked by the Lean 4 type-checking kernel: propositional
extensionality (`propext`), quotient soundness (`Quot.sound`), and the axiom of choice
(`Classical.choice`). -/
inductive KernelAxiom
  | propext
  | quotSound
  | choice
  deriving DecidableEq, Repr

instance : Fintype KernelAxiom where
  elems := {.propext, .quotSound, .choice}
  complete a := by cases a <;> simp

/-- Lean's kernel tracks exactly three foundational axioms. -/
@[simp]
theorem card_kernelAxiom : Fintype.card KernelAxiom = 3 := by rfl

/-! ### Transitive Dependence, Classical/Constructive Partition, and Acyclicity -/

section PartitionAndDistance

variable {V : Type*}

/-- Transitive dependence in a kernel dependency digraph `D`: declaration `u` transitively depends
on vertex `a` if `a` is reachable from `u` along directed invocation edges `D.Adj`. -/
def DependsOn (D : Digraph V) (u a : V) : Prop :=
  ReflTransGen D.Adj u a

/-- Unfolding lemma for `DependsOn`. -/
lemma dependsOn_def (D : Digraph V) (u a : V) :
    DependsOn D u a = ReflTransGen D.Adj u a := by rfl

/-- Characterization of `DependsOn` via reflexive-transitive reachability. -/
@[simp, grind =]
theorem dependsOn_iff {D : Digraph V} {u a : V} :
    DependsOn D u a ↔ ReflTransGen D.Adj u a := Iff.rfl

/-- Every vertex transitively depends on itself. -/
theorem dependsOn_self (D : Digraph V) (a : V) : DependsOn D a a :=
  ReflTransGen.refl

/-- One-step dependency prepending: if `u` invokes `v` and `v` depends on `a`, then `u` depends on
`a`. -/
theorem DependsOn.head {D : Digraph V} {u v a : V} (huv : D.Adj u v) (hva : DependsOn D v a) :
    DependsOn D u a :=
  ReflTransGen.head huv hva

/-- Transitivity of `DependsOn`. -/
theorem DependsOn.trans {D : Digraph V} {u v w : V} (huv : DependsOn D u v)
    (hvw : DependsOn D v w) : DependsOn D u w :=
  ReflTransGen.trans huv hvw

/-- A declaration `u` is *classical* with respect to `choiceVertex` if `u` transitively depends on
`choiceVertex` in `D`. -/
def isClassical (D : Digraph V) (choiceVertex u : V) : Prop :=
  DependsOn D u choiceVertex

/-- Unfolding lemma for `isClassical`. -/
lemma isClassical_def (D : Digraph V) (choiceVertex u : V) :
    isClassical D choiceVertex u = DependsOn D u choiceVertex := by rfl

/-- Characterization of `isClassical`. -/
@[simp, grind =]
theorem isClassical_iff {D : Digraph V} {choiceVertex u : V} :
    isClassical D choiceVertex u ↔ DependsOn D u choiceVertex := Iff.rfl

/-- A declaration `u` is *constructive* with respect to `choiceVertex` if `u` does not transitively
depend on `choiceVertex` in `D`. -/
def isConstructive (D : Digraph V) (choiceVertex u : V) : Prop :=
  ¬ DependsOn D u choiceVertex

/-- Unfolding lemma for `isConstructive`. -/
lemma isConstructive_def (D : Digraph V) (choiceVertex u : V) :
    isConstructive D choiceVertex u = ¬ DependsOn D u choiceVertex := by rfl

/-- Characterization of `isConstructive`. -/
@[simp, grind =]
theorem isConstructive_iff {D : Digraph V} {choiceVertex u : V} :
    isConstructive D choiceVertex u ↔ ¬ DependsOn D u choiceVertex := Iff.rfl

/-- Every declaration is either classical or constructive. -/
theorem isClassical_or_isConstructive (D : Digraph V) (choiceVertex u : V) :
    isClassical D choiceVertex u ∨ isConstructive D choiceVertex u :=
  em (DependsOn D u choiceVertex)

/-- No declaration is simultaneously classical and constructive. -/
theorem not_isClassical_and_isConstructive (D : Digraph V) (choiceVertex u : V) :
    ¬ (isClassical D choiceVertex u ∧ isConstructive D choiceVertex u) :=
  fun ⟨hc, hnc⟩ ↦ hnc hc

/-- On a finite declaration set `V`, the classical and constructive counts sum to `Fintype.card V`.
-/
theorem card_isClassical_add_card_isConstructive [Fintype V] (D : Digraph V) (choiceVertex : V)
    [DecidablePred (isClassical D choiceVertex)] [DecidablePred (isConstructive D choiceVertex)] :
    (Finset.univ.filter (isClassical D choiceVertex)).card +
      (Finset.univ.filter (isConstructive D choiceVertex)).card = Fintype.card V := by
  have hcongr : Finset.univ.filter (isConstructive D choiceVertex) =
      Finset.univ.filter (fun u ↦ ¬ isClassical D choiceVertex u) := by
    ext u
    simp [isConstructive_iff, isClassical_iff]
  rw [hcongr]
  exact Finset.card_filter_add_card_filter_not _

private theorem rank_lt_of_transGen {α : Type*} [Preorder α] {D : Digraph V} (rank : V → α)
    (hrank : ∀ {u v}, D.Adj u v → rank v < rank u) {u v : V} (huv : TransGen D.Adj u v) :
    rank v < rank u := by
  induction huv with
  | single hadj => exact hrank hadj
  | tail _ hadj ih => exact (hrank hadj).trans ih

/-- **Topological acyclicity of dependency graphs**: if declarations are ordered by a preorder
`rank : V → α` so that each invocation edge `D.Adj u v` targets a strictly earlier declaration
`rank v < rank u`, then `D` is acyclic (`D.IsAcyclic`). -/
theorem isAcyclic_of_rank_lt {α : Type*} [Preorder α] {D : Digraph V} (rank : V → α)
    (hrank : ∀ {u v}, D.Adj u v → rank v < rank u) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  exact lt_irrefl (rank v) (rank_lt_of_transGen rank hrank hvv)

/-! ### Shortest-Chain Axiom Distance -/

/-- Extended shortest dependency-chain distance from declaration `u` to target axiom `a` in `D`,
taking the value `⊤` when `u` does not transitively depend on `a`. -/
noncomputable def axiomEDist (D : Digraph V) (a u : V) : ℕ∞ :=
  D.edist u a

/-- Unfolding lemma for `axiomEDist`. -/
lemma axiomEDist_def (D : Digraph V) (a u : V) :
    axiomEDist D a u = D.edist u a := by rfl

/-- Evaluation of `axiomEDist` in terms of `Digraph.edist`. -/
@[simp, grind =]
theorem axiomEDist_apply (D : Digraph V) (a u : V) :
    axiomEDist D a u = D.edist u a := by rfl

/-- Finite shortest dependency-chain distance from declaration `u` to target axiom `a` in `D`
(totalized to `0` when `a` is not reachable from `u`). -/
noncomputable def axiomDist (D : Digraph V) (a u : V) : ℕ :=
  D.dist u a

/-- Unfolding lemma for `axiomDist`. -/
lemma axiomDist_def (D : Digraph V) (a u : V) :
    axiomDist D a u = D.dist u a := by rfl

/-- Evaluation of `axiomDist` in terms of `Digraph.dist`. -/
@[simp, grind =]
theorem axiomDist_apply (D : Digraph V) (a u : V) :
    axiomDist D a u = D.dist u a := by rfl

/-- The distance from an axiom `a` to itself is `0`. -/
theorem axiomDist_self (D : Digraph V) (a : V) : axiomDist D a a = 0 := by
  rw [axiomDist_apply, Digraph.dist_self]

/-- `axiomEDist D a u ≠ ⊤` if and only if `u` transitively depends on `a`. -/
theorem axiomEDist_ne_top_iff {D : Digraph V} {a u : V} :
    axiomEDist D a u ≠ ⊤ ↔ DependsOn D u a := by
  rw [axiomEDist_apply, dependsOn_iff]
  exact Digraph.edist_ne_top_iff_reflTransGen

/-- `axiomEDist D a u = ⊤` if and only if `u` does not transitively depend on `a`. -/
theorem axiomEDist_eq_top_iff {D : Digraph V} {a u : V} :
    axiomEDist D a u = ⊤ ↔ ¬ DependsOn D u a := by
  rw [axiomEDist_apply, dependsOn_iff]
  exact Digraph.edist_eq_top_iff_not_reflTransGen

/-- Whenever `u` transitively depends on `a`, `(axiomDist D a u : ℕ∞) = axiomEDist D a u`. -/
theorem natCast_axiomDist_eq_axiomEDist {D : Digraph V} {a u : V} (h : DependsOn D u a) :
    (axiomDist D a u : ℕ∞) = axiomEDist D a u := by
  rw [axiomDist_apply, axiomEDist_apply, Digraph.dist_def]
  exact ENat.natCast_toNat (axiomEDist_ne_top_iff.mpr h)

/-- When `u` transitively depends on `a`, `axiomDist D a u = 0` if and only if `u = a`. -/
theorem axiomDist_eq_zero_iff {D : Digraph V} {a u : V} (h : DependsOn D u a) :
    axiomDist D a u = 0 ↔ u = a := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), natCast_axiomDist_eq_axiomEDist h, axiomEDist_apply,
    Digraph.edist_eq_zero_iff]

/-- Every declaration `u ≠ a` that transitively depends on `a` has positive distance `0 <
axiomDist D a u`. -/
theorem axiomDist_pos_of_ne {D : Digraph V} {a u : V} (h : DependsOn D u a) (hne : u ≠ a) :
    0 < axiomDist D a u :=
  Nat.pos_of_ne_zero ((axiomDist_eq_zero_iff h).not.mpr hne)

/-- Whenever `u` transitively depends on `a`, there exists a simple directed dependency path from
`u` to `a` of length `axiomDist D a u`. -/
theorem exists_isPath_length_eq_axiomDist {D : Digraph V} {a u : V} (h : DependsOn D u a) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u a, p.IsPath ∧ p.length = axiomDist D a u :=
  Digraph.exists_isPath_length_eq_of_edist_eq_coe (natCast_axiomDist_eq_axiomEDist h).symm

/-- Triangle bound along a dependency edge: if `D.Adj u v` and `v` depends on `a`, then
`axiomDist D a u ≤ axiomDist D a v + 1`. -/
theorem axiomDist_le_add_of_adj {D : Digraph V} {a u v : V} (huv : D.Adj u v)
    (hva : DependsOn D v a) : axiomDist D a u ≤ axiomDist D a v + 1 := by
  have hua : DependsOn D u a := hva.head huv
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
    natCast_axiomDist_eq_axiomEDist hua, natCast_axiomDist_eq_axiomEDist hva,
    axiomEDist_apply, axiomEDist_apply, add_comm (D.edist v a) 1]
  exact (D.edist_triangle u v a).trans
    (add_le_add_left (Digraph.edist_le_of_adj huv) (D.edist v a))

/-- **Bellman–Ford predecessor step**: if `u` transitively depends on `a` with `u ≠ a`, then there
is a direct dependency `D.Adj u v` such that `v` depends on `a` and
`axiomDist D a u = axiomDist D a v + 1`. -/
theorem exists_adj_axiomDist_succ {D : Digraph V} {a u : V} (hua : DependsOn D u a) (hne : u ≠ a) :
    ∃ v, D.Adj u v ∧ DependsOn D v a ∧ axiomDist D a u = axiomDist D a v + 1 := by
  have hed : D.reverse.edist a u = (axiomDist D a u : ℕ∞) := by
    rw [Digraph.edist_reverse, ← axiomEDist_apply, natCast_axiomDist_eq_axiomEDist hua]
  obtain ⟨p, -, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hed
  cases p with
  | nil => exact absurd rfl hne.symm
  | @cons x _ q e =>
    have huv : D.Adj u x := (Digraph.reverse_adj D x u).mp e.down
    have hq_rev : ReflTransGen D.reverse.Adj a x :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
    have hxa : DependsOn D x a := dependsOn_iff.mpr (Digraph.reflTransGen_reverse_iff.mp hq_rev)
    have hq_le : (axiomDist D a x : ℕ∞) ≤ TauCeti.ArrowWalk.length q := by
      rw [natCast_axiomDist_eq_axiomEDist hxa, axiomEDist_apply, ← Digraph.edist_reverse]
      exact Digraph.edist_le_length q
    have hq_le' : axiomDist D a x ≤ TauCeti.ArrowWalk.length q := Nat.cast_le.mp hq_le
    have hlen : axiomDist D a u = TauCeti.ArrowWalk.length q + 1 := hp.symm
    have hstep := axiomDist_le_add_of_adj huv hxa
    exact ⟨x, huv, hxa, by omega⟩

/-- Characterization of direct dependency distance `axiomDist D a u = 1`. -/
theorem axiomDist_eq_one_iff {D : Digraph V} {a u : V} (h : DependsOn D u a) :
    axiomDist D a u = 1 ↔ D.Adj u a ∧ u ≠ a := by
  rw [← Nat.cast_inj (R := ℕ∞), natCast_axiomDist_eq_axiomEDist h, axiomEDist_apply,
    Nat.cast_one, Digraph.edist_eq_one_iff]

/-- In an acyclic dependency graph, `axiomDist D a u = 1` if and only if `D.Adj u a`. -/
theorem IsAcyclic.axiomDist_eq_one_iff_adj {D : Digraph V} (hD : D.IsAcyclic) {a u : V}
    (h : DependsOn D u a) : axiomDist D a u = 1 ↔ D.Adj u a :=
  (axiomDist_eq_one_iff h).trans ⟨And.left, fun hadj ↦ ⟨hadj, hD.isLoopless.ne_of_adj hadj⟩⟩

end PartitionAndDistance

/-! ### Depth-Bucket Stratification -/

/-- Distance buckets from `Classical.choice` used in the depth-stratified analyses (`2`, `3`, `4`,
`5–6`, `7–8`, and `9+`). -/
inductive DepthBucket
  | depth2
  | depth3
  | depth4
  | depth5_6
  | depth7_8
  | depth9Plus
  deriving DecidableEq, Repr

namespace DepthBucket

instance : Fintype DepthBucket where
  elems := {.depth2, .depth3, .depth4, .depth5_6, .depth7_8, .depth9Plus}
  complete b := by cases b <;> simp

/-- Membership predicate specifying which integer depths `d : ℕ` belong to bucket `b`. -/
def mem (b : DepthBucket) (d : ℕ) : Prop :=
  match b with
  | .depth2 => d = 2
  | .depth3 => d = 3
  | .depth4 => d = 4
  | .depth5_6 => d = 5 ∨ d = 6
  | .depth7_8 => d = 7 ∨ d = 8
  | .depth9Plus => 9 ≤ d

/-- Definitional unfolding of `DepthBucket.mem`. -/
lemma mem_def (b : DepthBucket) (d : ℕ) :
    b.mem d =
      match b with
      | .depth2 => d = 2
      | .depth3 => d = 3
      | .depth4 => d = 4
      | .depth5_6 => d = 5 ∨ d = 6
      | .depth7_8 => d = 7 ∨ d = 8
      | .depth9Plus => 9 ≤ d := by rfl

/-- Assigns a depth `d : ℕ` to its `DepthBucket` when `2 ≤ d`, or `none` for `d < 2`. -/
def classify (d : ℕ) : Option DepthBucket :=
  if d = 2 then some .depth2
  else if d = 3 then some .depth3
  else if d = 4 then some .depth4
  else if d = 5 ∨ d = 6 then some .depth5_6
  else if d = 7 ∨ d = 8 then some .depth7_8
  else if 9 ≤ d then some .depth9Plus
  else none

/-- Characterization of `DepthBucket.classify d = some b`. -/
@[simp]
theorem classify_eq_some_iff {d : ℕ} {b : DepthBucket} :
    classify d = some b ↔ b.mem d := by
  rw [classify, mem_def]
  cases b <;> split_ifs <;> simp_all <;> omega

/-- Distinct depth buckets are disjoint sets of natural numbers. -/
theorem pairwise_disjoint : Pairwise fun b₁ b₂ : DepthBucket ↦ ∀ d, ¬ (b₁.mem d ∧ b₂.mem d) := by
  intro b₁ b₂ hne d ⟨h₁, h₂⟩
  exact hne (Option.some.inj ((classify_eq_some_iff.mpr h₁).symm.trans
    (classify_eq_some_iff.mpr h₂)))

/-- Every depth `2 ≤ d` belongs to a unique `DepthBucket`. -/
theorem exists_mem_of_two_le {d : ℕ} (hd : 2 ≤ d) : ∃! b : DepthBucket, b.mem d := by
  have hne : classify d ≠ none := by
    rw [classify]
    split_ifs <;> simp
    omega
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨b, classify_eq_some_iff.mp hb, fun b' hb' ↦ ?_⟩
  by_contra hne'
  exact pairwise_disjoint (Ne.symm hne') d ⟨classify_eq_some_iff.mp hb, hb'⟩

end DepthBucket

/-! ### Conditional Axiom Depth on Constructive Proofs -/

section ConditionalAxiomDepth

variable {V : Type*}

/-- The induced subdigraph on declarations that do not transitively depend on `choiceVertex`
(`choice`-unreached declarations). -/
def constructiveSubdigraph (D : Digraph V) (choiceVertex : V) :
    Digraph {u : V // isConstructive D choiceVertex u} :=
  D.induce {u : V | isConstructive D choiceVertex u}

/-- Unfolding lemma for `constructiveSubdigraph`. -/
lemma constructiveSubdigraph_def (D : Digraph V) (choiceVertex : V) :
    constructiveSubdigraph D choiceVertex =
      D.induce {u : V | isConstructive D choiceVertex u} := by rfl

/-- Adjacency in `constructiveSubdigraph D choiceVertex` coincides with adjacency in `D`. -/
@[simp, grind =]
theorem constructiveSubdigraph_adj {D : Digraph V} {choiceVertex : V}
    {u v : {w : V // isConstructive D choiceVertex w}} :
    (constructiveSubdigraph D choiceVertex).Adj u v ↔ D.Adj u.1 v.1 := by
  rw [constructiveSubdigraph_def, Digraph.induce_adj]

/-- Acyclicity of `D` is inherited by the choice-unreached induced subdigraph
`constructiveSubdigraph D choiceVertex`. -/
theorem isAcyclic_constructiveSubdigraph {D : Digraph V} (hD : D.IsAcyclic) (choiceVertex : V) :
    (constructiveSubdigraph D choiceVertex).IsAcyclic :=
  hD.induce {u : V | isConstructive D choiceVertex u}

/-- Extended shortest dependency-chain distance from a constructive declaration `u` to a
constructive axiom `targetAxiom` along paths restricted to `choice`-unreached declarations. -/
noncomputable def conditionalAxiomEDist (D : Digraph V) (choiceVertex targetAxiom : V)
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) : ℕ∞ :=
  (constructiveSubdigraph D choiceVertex).edist u ⟨targetAxiom, htarget⟩

/-- Unfolding lemma for `conditionalAxiomEDist`. -/
lemma conditionalAxiomEDist_def (D : Digraph V) (choiceVertex targetAxiom : V)
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) :
    conditionalAxiomEDist D choiceVertex targetAxiom u htarget =
      (constructiveSubdigraph D choiceVertex).edist u ⟨targetAxiom, htarget⟩ := by rfl

/-- Finite shortest dependency-chain distance from a constructive declaration `u` to a constructive
axiom `targetAxiom` along paths restricted to `choice`-unreached declarations. -/
noncomputable def conditionalAxiomDist (D : Digraph V) (choiceVertex targetAxiom : V)
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) : ℕ :=
  (constructiveSubdigraph D choiceVertex).dist u ⟨targetAxiom, htarget⟩

/-- Unfolding lemma for `conditionalAxiomDist`. -/
lemma conditionalAxiomDist_def (D : Digraph V) (choiceVertex targetAxiom : V)
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) :
    conditionalAxiomDist D choiceVertex targetAxiom u htarget =
      (constructiveSubdigraph D choiceVertex).dist u ⟨targetAxiom, htarget⟩ := by rfl

/-- Unconditioned extended axiom distance is bounded above by the choice-conditioned extended axiom
distance. -/
theorem axiomEDist_le_conditionalAxiomEDist {D : Digraph V} {choiceVertex targetAxiom : V}
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) :
    axiomEDist D targetAxiom u.1 ≤ conditionalAxiomEDist D choiceVertex targetAxiom u htarget := by
  let ι : (constructiveSubdigraph D choiceVertex).Hom D :=
    { toFun := Subtype.val
      map_rel' := fun hadj ↦ (constructiveSubdigraph_adj).mp hadj }
  exact Digraph.Hom.edist_le ι u ⟨targetAxiom, htarget⟩

private lemma constructive_of_walk {D : Digraph V} {choiceVertex x y : V}
    (hx : isConstructive D choiceVertex x) (p : TauCeti.ArrowWalk D.AdjHom x y) :
    isConstructive D choiceVertex y := by
  have hxy : DependsOn D x y :=
    dependsOn_iff.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
  exact fun hyc ↦ hx (hxy.trans hyc)

private lemma exists_liftWalk_constructive {D : Digraph V} {choiceVertex : V}
    {x y : V} (hx : isConstructive D choiceVertex x) (p : TauCeti.ArrowWalk D.AdjHom x y) :
    ∃ hy : isConstructive D choiceVertex y,
      ∃ q : TauCeti.ArrowWalk (constructiveSubdigraph D choiceVertex).AdjHom ⟨x, hx⟩ ⟨y, hy⟩,
        q.length = p.length := by
  induction p with
  | nil =>
    refine ⟨hx, @Quiver.Path.nil {v : V // isConstructive D choiceVertex v}
      ⟨(constructiveSubdigraph D choiceVertex).AdjHom⟩ ⟨x, hx⟩, rfl⟩
  | @cons y z p e ih =>
    have hp : ReflTransGen D.Adj x y := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    have hy : isConstructive D choiceVertex y := fun hyc ↦
      hx ((dependsOn_iff.mpr hp).trans hyc)
    have hadj : D.Adj y z := e.down
    have hz : isConstructive D choiceVertex z := fun hzc ↦ hy (hzc.head hadj)
    obtain ⟨hy', q, hlen⟩ := ih
    have heq : hy' = hy := rfl
    subst heq
    exact ⟨hz, TauCeti.ArrowWalk.cons q ⟨constructiveSubdigraph_adj.mpr hadj⟩,
      by simp [TauCeti.ArrowWalk.length, hlen]⟩

/-- **Exact preservation of axiom distance under `choice`-conditioning**: because the constructive
subset is downward closed under dependency edges (a constructive proof cannot invoke a classical
lemma), every dependency path starting at a constructive declaration stays entirely inside
`constructiveSubdigraph`, so conditional and unconditioned distances agree identically. -/
theorem conditionalAxiomEDist_eq_axiomEDist {D : Digraph V} {choiceVertex targetAxiom : V}
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) :
    conditionalAxiomEDist D choiceVertex targetAxiom u htarget =
      axiomEDist D targetAxiom u.1 := by
  refine le_antisymm ?_ (axiomEDist_le_conditionalAxiomEDist u htarget)
  by_cases htop : axiomEDist D targetAxiom u.1 = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk' : D.edist u.1 targetAxiom = k := by
      rw [← axiomEDist_apply]
      exact hk.symm
    obtain ⟨p, -, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hk'
    obtain ⟨ht', q, hlen⟩ := exists_liftWalk_constructive u.2 p
    have hle : conditionalAxiomEDist D choiceVertex targetAxiom u htarget ≤ (q.length : ℕ∞) := by
      rw [conditionalAxiomEDist_def]
      exact Digraph.edist_le_length q
    rw [axiomEDist_apply, hk']
    rw [← hp, ← hlen]
    exact hle

/-- Finite distance preservation under `choice`-conditioning for constructive declarations. -/
theorem conditionalAxiomDist_eq_axiomDist {D : Digraph V} {choiceVertex targetAxiom : V}
    (u : {v : V // isConstructive D choiceVertex v})
    (htarget : isConstructive D choiceVertex targetAxiom) :
    conditionalAxiomDist D choiceVertex targetAxiom u htarget =
      axiomDist D targetAxiom u.1 := by
  have he := conditionalAxiomEDist_eq_axiomEDist u htarget
  rw [conditionalAxiomDist_def, Digraph.dist_def, ← conditionalAxiomEDist_def, he,
    axiomDist_apply, Digraph.dist_def, axiomEDist_apply]

end ConditionalAxiomDepth

/-! ### Non-Vacuity Witness: A Stratified Acyclic Kernel Dependency Graph -/

section Witness

private def witnessAdj (u v : Fin 6) : Prop :=
  (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 5 ∧ v = 4)

private def witnessDigraph : Digraph (Fin 6) where
  Adj := witnessAdj

private lemma witnessDigraph_isAcyclic : witnessDigraph.IsAcyclic := by
  refine isAcyclic_of_rank_lt (fun v : Fin 6 ↦ (v : ℕ)) ?_
  intro u v huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma not_witnessDependsOn_of_four_le {u : Fin 6} (hu : 4 ≤ (u : ℕ)) :
    ¬ DependsOn witnessDigraph u 0 := by
  intro h
  rw [dependsOn_iff] at h
  have hmem : ∀ a b : Fin 6, ReflTransGen witnessAdj a b → 4 ≤ (a : ℕ) → 4 ≤ (b : ℕ) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha4
      have hb4 := ih ha4
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have h0 := hmem u 0 h hu
  omega

/-- Concrete non-vacuity witness: a 6-vertex acyclic dependency digraph partitioned into
constructive vertices `{4, 5}` (`propext` at `4` and a depth-1 constructive lemma at `5`) and
classical vertices `{0, 1, 2, 3}` anchored at `choice` (`0`), where vertex `3` lies in
`DepthBucket.depth3` and conditioning preserves constructive `propext`-distance `= 1`. -/
theorem exists_stratified_acyclic_dependency_graph :
    ∃ (D : Digraph (Fin 6))
      (choiceVertex propextVertex classicalShallow constructiveLeaf : Fin 6)
      (hp : isConstructive D choiceVertex propextVertex)
      (hc : isConstructive D choiceVertex constructiveLeaf),
      D.IsAcyclic ∧
      isClassical D choiceVertex classicalShallow ∧
      DepthBucket.classify (axiomDist D choiceVertex classicalShallow) = some .depth3 ∧
      conditionalAxiomDist D choiceVertex propextVertex ⟨constructiveLeaf, hc⟩ hp = 1 := by
  have hp : isConstructive witnessDigraph 0 4 :=
    isConstructive_iff.mpr (not_witnessDependsOn_of_four_le (by decide))
  have hc : isConstructive witnessDigraph 0 5 :=
    isConstructive_iff.mpr (not_witnessDependsOn_of_four_le (by decide))
  refine ⟨witnessDigraph, 0, 4, 3, 5, hp, hc, witnessDigraph_isAcyclic, ?_, ?_, ?_⟩
  · rw [isClassical_iff, dependsOn_iff]
    exact Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Relation.ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)))
  · let h30_walk : TauCeti.ArrowWalk witnessDigraph.AdjHom 3 0 :=
      TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil 3) ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        ⟨Or.inl ⟨rfl, rfl⟩⟩
    have hed_le : witnessDigraph.edist 3 0 ≤ 3 :=
      (Digraph.edist_le_length h30_walk).trans_eq rfl
    have hed_ge : (3 : ℕ∞) ≤ witnessDigraph.edist 3 0 := by
      by_contra hnot
      have hlt : witnessDigraph.edist 3 0 < 3 := lt_of_not_ge hnot
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
      have hlt3 : k < 3 := by
        rw [← hk] at hlt
        exact Nat.cast_lt.mp hlt
      obtain ⟨p, -, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hk.symm
      cases p with
      | @cons v₁ _ p₁ e₁ =>
        rcases e₁.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          try exact absurd h2 (by decide)
        subst h1
        cases p₁ with
        | @cons v₂ _ p₂ e₂ =>
          rcases e₂.down with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
            try exact absurd h2' (by decide)
          subst h1'
          cases p₂ with
          | @cons v₃ _ p₃ e₃ =>
            simp only [TauCeti.ArrowWalk.length, Quiver.Path.length] at hp_len
            omega
    have hed_eq : witnessDigraph.edist 3 0 = 3 := le_antisymm hed_le hed_ge
    have hdist : axiomDist witnessDigraph 0 3 = 3 := by
      rw [axiomDist_apply, Digraph.dist_def, hed_eq]
      rfl
    rw [hdist]
    rfl
  · rw [conditionalAxiomDist_eq_axiomDist]
    have hdep54 : DependsOn witnessDigraph 5 4 :=
      dependsOn_iff.mpr (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    exact (IsAcyclic.axiomDist_eq_one_iff_adj witnessDigraph_isAcyclic hdep54).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

end Witness

end Papers.arxiv_2606_28572
