module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.TransitiveReduction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Cover

/-!
# Core Definitions for Time Structure in Infinite Extensive Games

Shared definitions and foundational APIs for the formalization of Shravan Luckraz,
"Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`), expressed over canonical
`Digraph`, `Relation.ReflTransGen`, `Relation.TransGen`, `CovBy`, and `Quotient` carriers.

## Main declarations

- `Reachable`, `StrictReach`: reflexive-transitive and positive-step directed walk reachability on
  a `Digraph`.
- `IsTransitiveReduction`, `IsDigraphTransitiveReduction`: minimal generating relations and
  minimal reachability-preserving subdigraphs.
- `IsIntervalFinite`: interval-finiteness predicate on a partial order.
- `SymGen`, `symRel`, `symSetoid`, `SymQuot`, `SymQuot.le`, `SymQuot.strictRel`,
  `SymQuot.preorder`, `SymQuot.partialOrder`, `SymQuot.IsAcyclic`, `SymQuot.toDigraph`: symmetric
  generator (cycles of length one and two), induced equivalence relation, quotient type, quotient
  reachability order, quotient digraph, and quotient acyclicity.
- `IsStrongTimeStructure`, `IsWeakTimeStructure`, `IsSCCWeakTimeStructure`: strict, class-strict,
  and SCC-strict real-valued time labelings.
- `ExtensiveGame`, `ExtensiveGame.infoSet`, `ExtensiveGame.infoPlayer`,
  `ExtensiveGame.infoDigraph`, `ExtensiveGame.immediateInfoDigraph`,
  `ExtensiveGame.playerPrefixExp`, `ExtensiveGame.PerfectRecall`: discrete extensive-form games
  over finite action histories and their informational digraphs.

## Source correspondence

- `newtreeinfinite.tex` (`arXiv:2606.26582v3`, compiled before
  `\end{document}`):
  - Section 2 (`Model and notation`): `Reachable`, `IsTransitiveReduction`, `IsIntervalFinite`,
    and `ExtensiveGame.infoDigraph`.
  - Section 3: `SymGen`, `symRel`, `symSetoid`, `SymQuot`,
    `SymQuot.le`, `SymQuot.strictRel`, `SymQuot.preorder`, `SymQuot.partialOrder`.
  - Section 4: `IsStrongTimeStructure`, `IsWeakTimeStructure`.
  - Section 9 & Appendix (`\label{sec:continuum_time}`, `thm:polish`): `IsSCCWeakTimeStructure`.
  - Appendix: `ExtensiveGame.PerfectRecall`.

## Source notes

None in the core definitions of this file; see `Papers/arxiv_2606_26582/README.md`
(`## Formalization Notes`) for discrepancies in downstream statements.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation

section DigraphReachability

/-- Directed walk reachability $u R_D v$ in a digraph $D$: reflexive-transitive closure of
`D.Adj`. -/
abbrev Reachable {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  Digraph.Reachable D u v

variable {V : Type*}

/-- Definitional expansion of `Reachable`. -/
lemma reachable_def (D : Digraph V) :
    Reachable D = ReflTransGen D.Adj :=
  funext fun u ↦ funext fun v ↦ Digraph.reachable_def D u v

/-- Characterization of `Reachable D u v` as `Relation.ReflTransGen D.Adj u v`. -/
@[grind =]
lemma reachable_iff {D : Digraph V} {u v : V} :
    Reachable D u v ↔ ReflTransGen D.Adj u v :=
  Digraph.reachable_iff

/-- Every vertex reaches itself via the zero-step walk. -/
lemma reachable_refl (D : Digraph V) (u : V) : Reachable D u u :=
  Digraph.reachable_refl D u

/-- Transitivity of directed walk reachability. -/
lemma Reachable.trans {D : Digraph V} {u v w : V}
    (huv : Reachable D u v) (hvw : Reachable D v w) : Reachable D u w :=
  Digraph.Reachable.trans huv hvw

/-- A single directed edge yields reachability. -/
lemma Reachable.single {D : Digraph V} {u v : V} (huv : D.Adj u v) : Reachable D u v :=
  Digraph.Reachable.single huv

/-- Positive-length directed walk reachability in a digraph $D$. -/
abbrev StrictReach {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  Digraph.StrictReach D u v

/-- Definitional expansion of `StrictReach`. -/
lemma strictReach_def (D : Digraph V) :
    StrictReach D = TransGen D.Adj :=
  funext fun u ↦ funext fun v ↦ Digraph.strictReach_def D u v

/-- Characterization of `StrictReach D u v` as `Relation.TransGen D.Adj u v`. -/
@[grind =]
lemma strictReach_iff {D : Digraph V} {u v : V} :
    StrictReach D u v ↔ TransGen D.Adj u v :=
  Digraph.strictReach_iff

/-- A single directed edge yields positive-length reachability. -/
lemma StrictReach.single {D : Digraph V} {u v : V} (huv : D.Adj u v) : StrictReach D u v :=
  Digraph.StrictReach.single huv

/-- Transitivity of positive-length reachability. -/
lemma StrictReach.trans {D : Digraph V} {u v w : V}
    (huv : StrictReach D u v) (hvw : StrictReach D v w) : StrictReach D u w :=
  Digraph.StrictReach.trans huv hvw

/-- Positive-length reachability implies reflexive-transitive reachability. -/
lemma StrictReach.toReachable {D : Digraph V} {u v : V} (h : StrictReach D u v) :
    Reachable D u v :=
  Digraph.StrictReach.toReachable h

end DigraphReachability

section TransitiveReductionDefs

/-- A relation $F$ on $X$ is a transitive reduction of a target relation $r$ if the positive
transitive closure of $F$ equals $r$ and $F$ is minimal with this property. -/
abbrev IsTransitiveReduction {X : Type*} (r F : X → X → Prop) : Prop :=
  Order.IsTransitiveReduction r F

variable {X : Type*}

/-- Definitional expansion of `IsTransitiveReduction`. -/
lemma isTransitiveReduction_def (r F : X → X → Prop) :
    IsTransitiveReduction r F =
      (TransGen F = r ∧ ∀ F' : X → X → Prop, F' ≤ F → TransGen F' = r → F' = F) :=
  Order.isTransitiveReduction_def r F

/-- Characterization of `IsTransitiveReduction`. -/
@[grind =]
lemma isTransitiveReduction_iff {r F : X → X → Prop} :
    IsTransitiveReduction r F ↔
      TransGen F = r ∧ ∀ F' : X → X → Prop, F' ≤ F → TransGen F' = r → F' = F :=
  Order.isTransitiveReduction_iff

/-- A subdigraph $H \le D$ is a digraph transitive reduction of $D$ if $H$ preserves the
reachability relation of $D$ and no proper subdigraph of $H$ does so. -/
abbrev IsDigraphTransitiveReduction {X : Type*} (D H : Digraph X) : Prop :=
  Digraph.IsDigraphTransitiveReduction D H

/-- Definitional expansion of `IsDigraphTransitiveReduction`. -/
lemma isDigraphTransitiveReduction_def (D H : Digraph X) :
    IsDigraphTransitiveReduction D H =
      (H ≤ D ∧ (∀ u v : X, Reachable H u v ↔ Reachable D u v) ∧
        ∀ H' : Digraph X, H' ≤ H → (∀ u v : X, Reachable H' u v ↔ Reachable D u v) → H' = H) :=
  Digraph.isDigraphTransitiveReduction_def D H

/-- Characterization of `IsDigraphTransitiveReduction`. -/
@[grind =]
lemma isDigraphTransitiveReduction_iff {D H : Digraph X} :
    IsDigraphTransitiveReduction D H ↔
      H ≤ D ∧ (∀ u v : X, Reachable H u v ↔ Reachable D u v) ∧
        ∀ H' : Digraph X, H' ≤ H → (∀ u v : X, Reachable H' u v ↔ Reachable D u v) → H' = H :=
  Digraph.isDigraphTransitiveReduction_iff

/-- A partial order $(X, \le)$ is interval-finite if every closed interval $[x, y]$ with
$x < y$ is finite. -/
abbrev IsIntervalFinite (X : Type*) [PartialOrder X] : Prop :=
  Order.IsIntervalFinite X

/-- Definitional expansion of `IsIntervalFinite`. -/
lemma isIntervalFinite_def (X : Type*) [PartialOrder X] :
    IsIntervalFinite X = ∀ x y : X, x < y → (Set.Icc x y).Finite :=
  Order.isIntervalFinite_def X

/-- Characterization of `IsIntervalFinite`. -/
@[grind =]
lemma isIntervalFinite_iff (X : Type*) [PartialOrder X] :
    IsIntervalFinite X ↔ ∀ x y : X, x < y → (Set.Icc x y).Finite :=
  Order.isIntervalFinite_iff X

/-- Every finite partial order is interval-finite. -/
lemma isIntervalFinite_of_finite (X : Type*) [PartialOrder X] [Finite X] :
    IsIntervalFinite X :=
  Order.isIntervalFinite_of_finite X

end TransitiveReductionDefs

section SymmetricQuotient

variable {V : Type*}

/-- The symmetric generator relation $S \subseteq V \times V$ collecting self-loops ($u = v$) and
symmetric two-cycles ($D.\mathrm{Adj}\ u\ v \land D.\mathrm{Adj}\ v\ u$). -/
def SymGen (D : Digraph V) (u v : V) : Prop :=
  u = v ∨ (D.Adj u v ∧ D.Adj v u)

/-- Definitional expansion of `SymGen`. -/
lemma symGen_def (D : Digraph V) :
    SymGen D = fun u v ↦ u = v ∨ (D.Adj u v ∧ D.Adj v u) := by
  unfold SymGen
  rfl

/-- Characterization of `SymGen D u v`. -/
@[simp, grind =]
lemma symGen_iff {D : Digraph V} {u v : V} :
    SymGen D u v ↔ u = v ∨ (D.Adj u v ∧ D.Adj v u) := by
  unfold SymGen
  rfl

/-- `SymGen D` is reflexive. -/
lemma symGen_refl (D : Digraph V) (u : V) : SymGen D u u :=
  Or.inl rfl

/-- `SymGen D` is symmetric. -/
lemma symGen_symm {D : Digraph V} {u v : V} (h : SymGen D u v) : SymGen D v u := by
  rcases h with rfl | ⟨huv, hvu⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hvu, huv⟩

/-- Each step of `SymGen D` yields directed reachability in both directions. -/
lemma symGen_le_reachable {D : Digraph V} {u v : V} (h : SymGen D u v) :
    Reachable D u v ∧ Reachable D v u := by
  rcases h with rfl | ⟨huv, hvu⟩
  · exact ⟨reachable_refl D u, reachable_refl D u⟩
  · exact ⟨Reachable.single huv, Reachable.single hvu⟩

/-- The equivalence relation $\sim_S$ generated by cycles of length one and two. -/
def symRel (D : Digraph V) (u v : V) : Prop :=
  EqvGen (SymGen D) u v

/-- Definitional expansion of `symRel`. -/
lemma symRel_def (D : Digraph V) : symRel D = EqvGen (SymGen D) := by
  unfold symRel
  rfl

/-- Characterization of `symRel D u v`. -/
@[simp, grind =]
lemma symRel_iff {D : Digraph V} {u v : V} :
    symRel D u v ↔ EqvGen (SymGen D) u v := by
  unfold symRel
  rfl

/-- `symRel D` is an equivalence relation on `V`. -/
lemma symRel_equivalence (D : Digraph V) : Equivalence (symRel D) := by
  unfold symRel
  exact EqvGen.is_equivalence _

/-- Reflexivity of `symRel D`. -/
lemma symRel_refl (D : Digraph V) (u : V) : symRel D u u :=
  EqvGen.refl u

/-- Symmetry of `symRel D`. -/
lemma symRel_symm {D : Digraph V} {u v : V} (h : symRel D u v) : symRel D v u :=
  EqvGen.symm u v h

/-- Transitivity of `symRel D`. -/
lemma symRel_trans {D : Digraph V} {u v w : V}
    (huv : symRel D u v) (hvw : symRel D v w) : symRel D u w :=
  EqvGen.trans u v w huv hvw

/-- A symmetric pair of directed edges places its endpoints in the same `symRel`-class. -/
lemma symRel_of_adj_symm {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : D.Adj v u) : symRel D u v :=
  EqvGen.rel u v (Or.inr ⟨huv, hvu⟩)

/-- Equivalent vertices under `symRel D` are mutually reachable in $D$. -/
lemma symRel_reachable {D : Digraph V} {u v : V} (h : symRel D u v) :
    Reachable D u v ∧ Reachable D v u := by
  rw [symRel_iff] at h
  induction h with
  | rel _ _ hxy => exact symGen_le_reachable hxy
  | refl x => exact ⟨reachable_refl D x, reachable_refl D x⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩

/-- The setoid associated with $\sim_S$ on $V$. -/
def symSetoid (D : Digraph V) : Setoid V where
  r := symRel D
  iseqv := symRel_equivalence D

/-- Characterization of equivalence in `symSetoid D`. -/
@[simp]
lemma symSetoid_r_iff {D : Digraph V} {u v : V} :
    (symSetoid D).r u v ↔ symRel D u v := by
  unfold symSetoid
  rfl

/-- The quotient set $X = V / \sim_S$ of symmetric-equivalence classes of vertices. -/
def SymQuot (D : Digraph V) : Type _ :=
  Quotient (symSetoid D)

namespace SymQuot

/-- Quotient projection mapping a vertex $u \in V$ to its $\sim_S$-class. -/
def mk (D : Digraph V) (u : V) : SymQuot D :=
  Quotient.mk (symSetoid D) u

/-- Soundness of the quotient projection `SymQuot.mk`. -/
lemma sound {D : Digraph V} {u v : V} (h : symRel D u v) :
    mk D u = mk D v := by
  unfold mk
  exact Quotient.sound h

/-- Exact equality characterization for `SymQuot.mk`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {D : Digraph V} {u v : V} :
    mk D u = mk D v ↔ symRel D u v := by
  unfold mk
  exact Quotient.eq (r := symSetoid D)

/-- Induction principle on `SymQuot D`. -/
lemma ind {D : Digraph V} {motive : SymQuot D → Prop}
    (h : ∀ u : V, motive (mk D u)) (x : SymQuot D) : motive x := by
  unfold SymQuot at x
  exact Quotient.ind h x

/-- Every class in `SymQuot D` has a representative vertex in $V$. -/
lemma exists_rep {D : Digraph V} (x : SymQuot D) : ∃ u : V, mk D u = x := by
  induction x using SymQuot.ind with
  | h u => exact ⟨u, rfl⟩

/-- Surjectivity of `SymQuot.mk`. -/
lemma mk_surjective (D : Digraph V) : Surjective (mk D) :=
  exists_rep

/-- Lifting a $\sim_S$-invariant function $V \to \beta$ to `SymQuot D`. -/
def lift {D : Digraph V} {β : Type*} (f : V → β)
    (hf : ∀ u v : V, symRel D u v → f u = f v) : SymQuot D → β :=
  Quotient.lift f hf

/-- Evaluation of `SymQuot.lift` on a class representative. -/
@[simp, grind =]
lemma lift_mk {D : Digraph V} {β : Type*} (f : V → β)
    (hf : ∀ u v : V, symRel D u v → f u = f v) (u : V) :
    lift f hf (mk D u) = f u := by
  unfold lift mk
  rfl

private lemma reachable_congr {D : Digraph V} {u u' v v' : V}
    (hu : symRel D u u') (hv : symRel D v v') :
    Reachable D u v ↔ Reachable D u' v' := by
  have h1 := symRel_reachable hu
  have h2 := symRel_reachable hv
  exact ⟨fun huv ↦ h1.2.trans (huv.trans h2.1), fun huv' ↦ h1.1.trans (huv'.trans h2.2)⟩

/-- Induced reachability relation $x \preceq y$ on `SymQuot D`: there exist representatives
$u \in x$ and $v \in y$ with $u R_D v$. -/
def le (D : Digraph V) (x y : SymQuot D) : Prop :=
  Quotient.lift₂ (Reachable D)
    (fun _ _ _ _ hu hv ↦ propext (reachable_congr hu hv)) x y

/-- Characterization of `SymQuot.le` on class representatives. -/
@[simp, grind =]
lemma le_mk_iff {D : Digraph V} {u v : V} :
    le D (mk D u) (mk D v) ↔ Reachable D u v := by
  unfold le mk
  rfl

/-- Representative-existence characterization of `SymQuot.le`. -/
lemma le_iff_exists_rep {D : Digraph V} {x y : SymQuot D} :
    le D x y ↔ ∃ u v : V, mk D u = x ∧ mk D v = y ∧ Reachable D u v := by
  induction x using SymQuot.ind with
  | h u =>
    induction y using SymQuot.ind with
    | h v =>
      rw [le_mk_iff]
      refine ⟨fun huv ↦ ⟨u, v, rfl, rfl, huv⟩, ?_⟩
      rintro ⟨u', v', hu', hv', huv'⟩
      have hu : symRel D u' u := mk_eq_mk_iff.mp hu'
      have hv : symRel D v' v := mk_eq_mk_iff.mp hv'
      exact (reachable_congr hu hv).mp huv'

/-- Reflexivity of `SymQuot.le`. -/
@[simp]
lemma le_refl (D : Digraph V) (x : SymQuot D) : le D x x := by
  induction x using SymQuot.ind with
  | h u => exact le_mk_iff.mpr (reachable_refl D u)

/-- Transitivity of `SymQuot.le`. -/
lemma le_trans {D : Digraph V} {x y z : SymQuot D}
    (hxy : le D x y) (hyz : le D y z) : le D x z := by
  induction x using SymQuot.ind with
  | h u =>
    induction y using SymQuot.ind with
    | h v =>
      induction z using SymQuot.ind with
      | h w =>
        rw [le_mk_iff] at hxy hyz ⊢
        exact Reachable.trans hxy hyz

/-- Adjacency in $D$ induces `SymQuot.le` on quotient classes. -/
lemma le_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    le D (mk D u) (mk D v) :=
  le_mk_iff.mpr (Reachable.single h)

/-- The strict quotient relation $x \prec y$ defined by $x \preceq y \land x \ne y$. -/
def strictRel (D : Digraph V) (x y : SymQuot D) : Prop :=
  le D x y ∧ x ≠ y

/-- Definitional expansion of `SymQuot.strictRel`. -/
lemma strictRel_def (D : Digraph V) :
    strictRel D = fun x y ↦ le D x y ∧ x ≠ y := by
  unfold strictRel
  rfl

/-- Characterization of `SymQuot.strictRel`. -/
@[simp, grind =]
lemma strictRel_iff {D : Digraph V} {x y : SymQuot D} :
    strictRel D x y ↔ le D x y ∧ x ≠ y := by
  unfold strictRel
  rfl

/-- Characterization of `SymQuot.strictRel` on class representatives. -/
lemma strictRel_mk_iff {D : Digraph V} {u v : V} :
    strictRel D (mk D u) (mk D v) ↔ Reachable D u v ∧ ¬ symRel D u v := by
  simp [strictRel_iff]

/-- An edge joining distinct classes induces `SymQuot.strictRel`. -/
lemma strictRel_of_adj {D : Digraph V} {u v : V}
    (hne : mk D u ≠ mk D v) (h : D.Adj u v) :
    strictRel D (mk D u) (mk D v) :=
  ⟨le_of_adj h, hne⟩

/-- Quotient digraph on `SymQuot D` with adjacency given by `SymQuot.strictRel D`. -/
def toDigraph (D : Digraph V) : Digraph (SymQuot D) where
  Adj := strictRel D

/-- Adjacency characterization for `SymQuot.toDigraph`. -/
@[simp, grind =]
lemma toDigraph_adj {D : Digraph V} {x y : SymQuot D} :
    (toDigraph D).Adj x y ↔ strictRel D x y := by
  unfold toDigraph
  rfl

/-- The quotient `SymQuot D` is acyclic when no class reaches itself by a nonempty chain of
`SymQuot.strictRel D` steps. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ x : SymQuot D, ¬ TransGen (strictRel D) x x

/-- Definitional expansion of `SymQuot.IsAcyclic`. -/
lemma isAcyclic_def (D : Digraph V) :
    IsAcyclic D = ∀ x : SymQuot D, ¬ TransGen (strictRel D) x x := by
  unfold IsAcyclic
  rfl

/-- Characterization of `SymQuot.IsAcyclic` via `Digraph.IsAcyclic` of `SymQuot.toDigraph`. -/
@[simp, grind =]
lemma isAcyclic_iff {D : Digraph V} :
    IsAcyclic D ↔ (toDigraph D).IsAcyclic := by
  unfold IsAcyclic
  rw [Digraph.isAcyclic_iff]
  have h : (toDigraph D).Adj = strictRel D :=
    funext fun _ ↦ funext fun _ ↦ propext toDigraph_adj
  rw [h]

private lemma le_of_reflTransGen_strictRel {D : Digraph V} {x y : SymQuot D}
    (h : ReflTransGen (strictRel D) x y) : le D x y := by
  induction h with
  | refl => exact le_refl D _
  | tail _ hyz ih => exact le_trans ih hyz.1

/-- `SymQuot.IsAcyclic D` holds if and only if `SymQuot.le D` is antisymmetric. -/
theorem isAcyclic_iff_antisymm {D : Digraph V} :
    IsAcyclic D ↔ ∀ x y : SymQuot D, le D x y → le D y x → x = y := by
  constructor
  · intro h x y hxy hyx
    by_contra hne
    exact h x (TransGen.head ⟨hxy, hne⟩ (TransGen.single ⟨hyx, Ne.symm hne⟩))
  · intro hanti x hxx
    obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hxx
    exact hxy.2 (hanti x y hxy.1 (le_of_reflTransGen_strictRel hyx))

/-- Induced reachability `SymQuot.le D` defines a `Preorder` on `SymQuot D`. Note that
`Preorder.lt` (`x ≤ y ∧ ¬ y ≤ x`) can strictly differ from `SymQuot.strictRel`
(`SymQuot.le D x y ∧ x ≠ y`) when `SymQuot.le D` is not antisymmetric. -/
@[instance_reducible]
def preorder (D : Digraph V) : Preorder (SymQuot D) where
  le := le D
  le_refl := le_refl D
  le_trans _ _ _ := le_trans

/-- Definitional characterization of `(SymQuot.preorder D).le`. -/
@[simp, grind =]
lemma preorder_le_iff {D : Digraph V} {x y : SymQuot D} :
    (preorder D).le x y ↔ le D x y :=
  Iff.rfl

/-- Characterization of `(SymQuot.preorder D).lt`. -/
@[simp]
lemma preorder_lt_iff {D : Digraph V} {x y : SymQuot D} :
    (preorder D).lt x y ↔ le D x y ∧ ¬ le D y x :=
  (preorder D).lt_iff_le_not_ge x y

/-- The strict order of `SymQuot.preorder D` always implies `SymQuot.strictRel D`. -/
lemma strictRel_of_preorder_lt {D : Digraph V} {x y : SymQuot D}
    (h : (preorder D).lt x y) : strictRel D x y := by
  rw [preorder_lt_iff] at h
  rw [strictRel_iff]
  refine ⟨h.1, fun heq ↦ h.2 ?_⟩
  subst heq
  exact le_refl D x

/-- When `SymQuot.IsAcyclic D` holds, `(SymQuot.preorder D).lt` coincides with
`SymQuot.strictRel D`. -/
theorem preorder_lt_iff_strictRel_of_isAcyclic {D : Digraph V}
    (h : IsAcyclic D) {x y : SymQuot D} :
    (preorder D).lt x y ↔ strictRel D x y := by
  refine ⟨strictRel_of_preorder_lt, fun hxy ↦ ?_⟩
  rw [strictRel_iff] at hxy
  rw [preorder_lt_iff]
  exact ⟨hxy.1, fun hyx ↦ hxy.2 ((isAcyclic_iff_antisymm.mp h) x y hxy.1 hyx)⟩

/-- When `SymQuot.IsAcyclic D` holds, `SymQuot.le D` and `SymQuot.strictRel D` form a
`PartialOrder` on `SymQuot D`. -/
@[instance_reducible]
def partialOrder (D : Digraph V) (h : IsAcyclic D) :
    PartialOrder (SymQuot D) where
  le := le D
  lt := strictRel D
  le_refl := le_refl D
  le_trans _ _ _ := le_trans
  le_antisymm := isAcyclic_iff_antisymm.mp h
  lt_iff_le_not_ge a b := by
    rw [strictRel_iff]
    refine ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, fun hba ↦ hne ?_⟩, fun ⟨hab, hnba⟩ ↦ ⟨hab, fun heq ↦ ?_⟩⟩
    · exact isAcyclic_iff_antisymm.mp h a b hab hba
    · exact hnba (heq ▸ le_refl D a)

/-- Characterization of `≤` in `SymQuot.partialOrder`. -/
lemma partialOrder_le (D : Digraph V) (h : IsAcyclic D) (x y : SymQuot D) :
    @LE.le (SymQuot D) (partialOrder D h).toLE x y ↔ le D x y :=
  Iff.rfl

/-- Characterization of `<` in `SymQuot.partialOrder`. -/
@[simp]
lemma partialOrder_lt (D : Digraph V) (h : IsAcyclic D) (x y : SymQuot D) :
    @LT.lt (SymQuot D) (partialOrder D h).toLT x y ↔ strictRel D x y :=
  Iff.rfl

end SymQuot

end SymmetricQuotient

section TimeStructures

variable {V : Type*}

/-- A strong time structure on a digraph $D$ is a real-valued labeling $f : V \to \mathbb{R}$
strictly increasing along every directed edge of $D$. -/
def IsStrongTimeStructure (D : Digraph V) (f : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → f u < f v

/-- Definitional expansion of `IsStrongTimeStructure`. -/
lemma isStrongTimeStructure_def (D : Digraph V) (f : V → ℝ) :
    IsStrongTimeStructure D f = ∀ ⦃u v : V⦄, D.Adj u v → f u < f v := by
  unfold IsStrongTimeStructure
  rfl

/-- Characterization of `IsStrongTimeStructure`. -/
@[simp, grind =]
lemma isStrongTimeStructure_iff {D : Digraph V} {f : V → ℝ} :
    IsStrongTimeStructure D f ↔ ∀ ⦃u v : V⦄, D.Adj u v → f u < f v := by
  unfold IsStrongTimeStructure
  rfl

/-- A weak time structure on a digraph $D$ is a real-valued labeling $f : V \to \mathbb{R}$
nondecreasing along all edges and strictly increasing along every edge joining distinct
$\sim_S$-classes. -/
def IsWeakTimeStructure (D : Digraph V) (f : V → ℝ) : Prop :=
  (∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
    ∀ ⦃u v : V⦄, SymQuot.mk D u ≠ SymQuot.mk D v → D.Adj u v → f u < f v

/-- Definitional expansion of `IsWeakTimeStructure`. -/
lemma isWeakTimeStructure_def (D : Digraph V) (f : V → ℝ) :
    IsWeakTimeStructure D f =
      ((∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
        ∀ ⦃u v : V⦄, SymQuot.mk D u ≠ SymQuot.mk D v → D.Adj u v → f u < f v) := by
  unfold IsWeakTimeStructure
  rfl

/-- Characterization of `IsWeakTimeStructure`. -/
@[simp, grind =]
lemma isWeakTimeStructure_iff {D : Digraph V} {f : V → ℝ} :
    IsWeakTimeStructure D f ↔
      (∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
        ∀ ⦃u v : V⦄, SymQuot.mk D u ≠ SymQuot.mk D v → D.Adj u v → f u < f v := by
  unfold IsWeakTimeStructure
  rfl

/-- Every strong time structure is a weak time structure. -/
lemma isWeakTimeStructure_of_isStrongTimeStructure {D : Digraph V} {f : V → ℝ}
    (hf : IsStrongTimeStructure D f) : IsWeakTimeStructure D f :=
  ⟨fun _ _ h ↦ (hf h).le, fun _ _ _ h ↦ hf h⟩

/-- Any weak time structure is constant on each $\sim_S$-equivalence class. -/
lemma IsWeakTimeStructure.eq_of_symRel {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) {u v : V} (h : symRel D u v) : f u = f v := by
  rw [symRel_iff] at h
  induction h with
  | rel _ _ hxy =>
    rcases hxy with rfl | ⟨huv, hvu⟩
    · rfl
    · exact le_antisymm (hf.1 huv) (hf.1 hvu)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A weak time structure relative to strongly connected components: nondecreasing along all
edges and strictly increasing along edges between distinct SCCs. -/
def IsSCCWeakTimeStructure (D : Digraph V) (f : V → ℝ) : Prop :=
  (∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
    ∀ ⦃u v : V⦄, D.toSCC u ≠ D.toSCC v → D.Adj u v → f u < f v

/-- Definitional expansion of `IsSCCWeakTimeStructure`. -/
lemma isSCCWeakTimeStructure_def (D : Digraph V) (f : V → ℝ) :
    IsSCCWeakTimeStructure D f =
      ((∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
        ∀ ⦃u v : V⦄, D.toSCC u ≠ D.toSCC v → D.Adj u v → f u < f v) := by
  unfold IsSCCWeakTimeStructure
  rfl

/-- Characterization of `IsSCCWeakTimeStructure`. -/
@[simp, grind =]
lemma isSCCWeakTimeStructure_iff {D : Digraph V} {f : V → ℝ} :
    IsSCCWeakTimeStructure D f ↔
      (∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) ∧
        ∀ ⦃u v : V⦄, D.toSCC u ≠ D.toSCC v → D.Adj u v → f u < f v := by
  unfold IsSCCWeakTimeStructure
  rfl

/-- Every strong time structure is an SCC-weak time structure. -/
lemma isSCCWeakTimeStructure_of_isStrongTimeStructure {D : Digraph V} {f : V → ℝ}
    (hf : IsStrongTimeStructure D f) : IsSCCWeakTimeStructure D f :=
  ⟨fun _ _ h ↦ (hf h).le, fun _ _ _ h ↦ hf h⟩

end TimeStructures

section ExtensiveGames

/-- A discrete extensive-form game with action alphabet `A`, player set `P`, and information set
index type `ι`, represented by a prefix-closed set of decision histories in `List A`, a player
assignment (with `none` representing chance), and a Kuhn partition of decision histories into
nonempty information sets. -/
structure ExtensiveGame (A P ι : Type*) where
  /-- Predicate picking out valid decision histories in `List A`. -/
  isDecision : List A → Prop
  /-- Every nonempty prefix of a decision history is a decision history. -/
  prefix_closed : ∀ h₁ h₂ : List A, isDecision h₂ → h₁ <+: h₂ → isDecision h₁
  /-- Player (or chance `none`) moving at each decision history. -/
  playerOf : List A → Option P
  /-- Information set assignment on decision histories. -/
  infoOf : List A → ι
  /-- Each information set index corresponds to a nonempty decision set. -/
  info_nonempty : ∀ i : ι, ∃ h : List A, isDecision h ∧ infoOf h = i
  /-- All histories in the same information set belong to the same player. -/
  same_player : ∀ h₁ h₂ : List A, isDecision h₁ → isDecision h₂ →
    infoOf h₁ = infoOf h₂ → playerOf h₁ = playerOf h₂

/-- The information set carrier $I_i = \{h \in \mathcal{H}^D \mid \mathrm{infoOf}\ h = i\}$. -/
def ExtensiveGame.infoSet {A P ι : Type*} (G : ExtensiveGame A P ι) (i : ι) : Set (List A) :=
  {h | G.isDecision h ∧ G.infoOf h = i}

/-- Characterization of membership in `ExtensiveGame.infoSet`. -/
@[simp, grind =]
lemma ExtensiveGame.mem_infoSet_iff {A P ι : Type*} {G : ExtensiveGame A P ι}
    {i : ι} {h : List A} :
    h ∈ G.infoSet i ↔ G.isDecision h ∧ G.infoOf h = i := by
  unfold ExtensiveGame.infoSet
  rfl

/-- The player (or chance `none`) assigned to information set `i` of `G`. -/
noncomputable def ExtensiveGame.infoPlayer {A P ι : Type*}
    (G : ExtensiveGame A P ι) (i : ι) : Option P :=
  G.playerOf (G.info_nonempty i).choose

/-- Every history in information set `i` is assigned to `G.infoPlayer i`. -/
theorem ExtensiveGame.playerOf_eq_infoPlayer {A P ι : Type*}
    (G : ExtensiveGame A P ι) (i : ι) :
    ∀ h ∈ G.infoSet i, G.playerOf h = G.infoPlayer i := by
  intro h hh
  rw [ExtensiveGame.mem_infoSet_iff] at hh
  obtain ⟨hdec, hinfo⟩ := (G.info_nonempty i).choose_spec
  exact G.same_player h (G.info_nonempty i).choose hh.1 hdec (hh.2.trans hinfo.symm)

/-- The informational digraph on `ι` determined by proper-prefix precedence of histories:
$(i, j) \in E$ iff there exist $h_1 \in I_i$ and $h_2 \in I_j$ with $h_1$ a proper prefix of
$h_2$. -/
def ExtensiveGame.infoDigraph {A P ι : Type*} (G : ExtensiveGame A P ι) : Digraph ι where
  Adj i j := ∃ h₁ h₂ : List A, h₁ ∈ G.infoSet i ∧ h₂ ∈ G.infoSet j ∧
    h₁ <+: h₂ ∧ h₁ ≠ h₂

/-- Adjacency characterization for `ExtensiveGame.infoDigraph`. -/
@[simp, grind =]
lemma ExtensiveGame.infoDigraph_adj {A P ι : Type*} (G : ExtensiveGame A P ι) (i j : ι) :
    G.infoDigraph.Adj i j ↔
      ∃ h₁ h₂ : List A, h₁ ∈ G.infoSet i ∧ h₂ ∈ G.infoSet j ∧ h₁ <+: h₂ ∧ h₁ ≠ h₂ := by
  unfold ExtensiveGame.infoDigraph
  rfl

/-- The immediate-step informational digraph on `ι`, with an arc $(i, j)$ whenever a decision
history $h \in I_i$ has a one-action extension $h \mathbin{+\!\!+} [a] \in I_j$. -/
def ExtensiveGame.immediateInfoDigraph {A P ι : Type*} (G : ExtensiveGame A P ι) : Digraph ι where
  Adj i j := ∃ h : List A, ∃ a : A, h ∈ G.infoSet i ∧ (h ++ [a]) ∈ G.infoSet j

/-- Adjacency characterization for `ExtensiveGame.immediateInfoDigraph`. -/
@[simp, grind =]
lemma ExtensiveGame.immediateInfoDigraph_adj {A P ι : Type*}
    (G : ExtensiveGame A P ι) (i j : ι) :
    G.immediateInfoDigraph.Adj i j ↔
      ∃ h : List A, ∃ a : A, h ∈ G.infoSet i ∧ (h ++ [a]) ∈ G.infoSet j := by
  unfold ExtensiveGame.immediateInfoDigraph
  rfl

/-- Auxiliary recursive helper computing player `p`'s experience along reversed histories. -/
def ExtensiveGame.playerPrefixExpAux {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) (p : P) : List A → List (ι × A)
  | [] => []
  | a :: r =>
    let prev := G.playerPrefixExpAux p r
    match G.playerOf r.reverse with
    | some q => if q = p then (G.infoOf r.reverse, a) :: prev else prev
    | none => prev

/-- Experience sequence of player `p` along a forward history `h`, collecting `(infoSet, action)`
pairs at all proper prefixes of `h` where player `p` moves. -/
def ExtensiveGame.playerPrefixExp {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) (p : P) (h : List A) : List (ι × A) :=
  G.playerPrefixExpAux p h.reverse

/-- Empty history has empty player experience. -/
@[simp]
lemma ExtensiveGame.playerPrefixExp_nil {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) (p : P) :
    G.playerPrefixExp p [] = [] := by
  unfold ExtensiveGame.playerPrefixExp ExtensiveGame.playerPrefixExpAux
  rfl

/-- Step formula for `ExtensiveGame.playerPrefixExp` when appending an action `[a]` to `h`. -/
@[simp]
lemma ExtensiveGame.playerPrefixExp_append_singleton {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) (p : P) (h : List A) (a : A) :
    G.playerPrefixExp p (h ++ [a]) =
      match G.playerOf h with
      | some q => if q = p then (G.infoOf h, a) :: G.playerPrefixExp p h
          else G.playerPrefixExp p h
      | none => G.playerPrefixExp p h := by
  conv_lhs =>
    unfold ExtensiveGame.playerPrefixExp
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    unfold ExtensiveGame.playerPrefixExpAux
    rw [List.reverse_reverse]
  unfold ExtensiveGame.playerPrefixExp
  rfl

/-- An extensive-form game satisfies perfect recall if for every player `p` and every pair of
decision histories `h₁, h₂` belonging to the same information set of player `p`, player `p`'s
prior experience sequences coincide at `h₁` and `h₂`. -/
def ExtensiveGame.PerfectRecall {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) : Prop :=
  ∀ (p : P) (h₁ h₂ : List A),
    G.isDecision h₁ → G.isDecision h₂ →
    G.playerOf h₁ = some p → G.infoOf h₁ = G.infoOf h₂ →
    G.playerPrefixExp p h₁ = G.playerPrefixExp p h₂

/-- Characterization of `ExtensiveGame.PerfectRecall`. -/
@[simp, grind =]
lemma ExtensiveGame.perfectRecall_iff {A P ι : Type*} [DecidableEq P]
    {G : ExtensiveGame A P ι} :
    G.PerfectRecall ↔
      ∀ (p : P) (h₁ h₂ : List A),
        G.isDecision h₁ → G.isDecision h₂ →
        G.playerOf h₁ = some p → G.infoOf h₁ = G.infoOf h₂ →
        G.playerPrefixExp p h₁ = G.playerPrefixExp p h₂ := by
  unfold ExtensiveGame.PerfectRecall
  rfl

end ExtensiveGames

end Papers.arxiv_2606_26582
