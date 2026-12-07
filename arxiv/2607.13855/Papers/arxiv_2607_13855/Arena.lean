module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

/-!
# Atomic Trees, Atomic Arenas, and Arena Nodes

Formalization of finite-set-branching atomic trees (`AtomicTree`), atomic arenas (`AtomicArena`),
descending tree paths (`ValidPath`), and arena nodes (`ArenaNode`) with Proponent/Opponent polarity,
following Section 3 of Waddington, Gheorghiu, and Pym (*Inferentialist
Game Semantics*, `arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Main declarations

- **Atomic trees**: `AtomicTree`, `AtomicTree.mk`, `AtomicTree.leaf`, `AtomicTree.label`,
  `AtomicTree.children`, `AtomicTree.depth`, `AtomicTree.ext`, `AtomicTree.mk_inj`,
  `AtomicTree.depth_lt_of_mem_children`, `AtomicTree.inductionOn`.
- **Atomic arenas**: `AtomicArena`, `AtomicArena.Extends`, `AtomicArena.extends_def`,
  `AtomicArena.extends_iff`, `AtomicArena.Extends.refl`, `AtomicArena.Extends.trans`.
- **Arena nodes**: `ValidPath`, `ArenaNode`, `ArenaNode.ext`, `ArenaNode.inArena`,
  `ArenaNode.subtree`, `ArenaNode.label`, `ArenaNode.depth`, `ArenaNode.isRoot`,
  `ArenaNode.isPNode`, `ArenaNode.isONode`, `ArenaNode.mkRoot`, `ArenaNode.mkChild`,
  `ArenaNode.IsChild`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Atomic Trees -/

private inductive RawTree (At : Type u) : Type u where
  | mk (label : At) (children : List (RawTree At)) : RawTree At

private def RawTree.label {At : Type u} : RawTree At → At
  | .mk a _ => a

private def RawTree.depth {At : Type u} : RawTree At → ℕ
  | .mk _ l => l.foldr (fun x m ↦ max (x.depth + 1) m) 0

private lemma RawTree.depth_mk_nil {At : Type u} (a : At) : (RawTree.mk a []).depth = 0 := by
  rw [RawTree.depth]; rfl

private lemma RawTree.depth_mk_cons {At : Type u} (a : At) (y : RawTree At)
    (t : List (RawTree At)) :
    (RawTree.mk a (y :: t)).depth = max (y.depth + 1) (RawTree.mk a t).depth := by
  conv_lhs => rw [RawTree.depth]
  conv_rhs => rw [RawTree.depth]
  rfl

private lemma RawTree.depth_lt_of_mem {At : Type u} {a : At} {x : RawTree At}
    {l : List (RawTree At)} (hx : x ∈ l) : x.depth < (RawTree.mk a l).depth := by
  induction l with
  | nil => cases hx
  | cons y t ih =>
      rw [RawTree.depth_mk_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih ht) (Nat.le_max_right _ _)

private lemma RawTree.induction {At : Type u} {motive : RawTree At → Prop}
    (h : ∀ (a : At) (l : List (RawTree At)), (∀ x ∈ l, motive x) → motive (.mk a l))
    (t : RawTree At) : motive t := by
  have aux : ∀ n (t : RawTree At), t.depth = n → motive t := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rintro ⟨a, l⟩ ht
        exact h a l fun x hx ↦ ih x.depth (ht ▸ RawTree.depth_lt_of_mem hx) x rfl
  exact aux t.depth t rfl

private def RawTree.Equiv {At : Type u} : RawTree At → RawTree At → Prop
  | .mk a₁ l₁, .mk a₂ l₂ =>
      a₁ = a₂ ∧ (∀ x ∈ l₁, ∃ y ∈ l₂, RawTree.Equiv x y) ∧
        (∀ y ∈ l₂, ∃ x : { x : RawTree At // x ∈ l₁ }, RawTree.Equiv x.1 y)
termination_by t₁ _ => t₁.depth
decreasing_by
  · exact RawTree.depth_lt_of_mem ‹_›
  · exact RawTree.depth_lt_of_mem x.2

private lemma RawTree.equiv_mk_iff {At : Type u} {a₁ a₂ : At} {l₁ l₂ : List (RawTree At)} :
    RawTree.Equiv (.mk a₁ l₁) (.mk a₂ l₂) ↔
      a₁ = a₂ ∧ (∀ x ∈ l₁, ∃ y ∈ l₂, RawTree.Equiv x y) ∧
        (∀ y ∈ l₂, ∃ x ∈ l₁, RawTree.Equiv x y) := by
  rw [RawTree.Equiv]; simp only [Subtype.exists, exists_prop]

private lemma RawTree.Equiv.refl {At : Type u} (t : RawTree At) : RawTree.Equiv t t := by
  induction t using RawTree.induction with
  | h a l ih =>
      rw [RawTree.equiv_mk_iff]
      exact ⟨rfl, fun x hx ↦ ⟨x, hx, ih x hx⟩, fun x hx ↦ ⟨x, hx, ih x hx⟩⟩

private lemma RawTree.Equiv.symm {At : Type u} {t₁ t₂ : RawTree At}
    (h : RawTree.Equiv t₁ t₂) : RawTree.Equiv t₂ t₁ := by
  induction t₁ using RawTree.induction generalizing t₂ with
  | h a₁ l₁ ih =>
      rcases t₂ with ⟨a₂, l₂⟩
      rw [RawTree.equiv_mk_iff] at h ⊢
      exact ⟨h.1.symm,
        fun y hy ↦ by rcases h.2.2 y hy with ⟨x, hx, hxy⟩; exact ⟨x, hx, ih x hx hxy⟩,
        fun x hx ↦ by rcases h.2.1 x hx with ⟨y, hy, hxy⟩; exact ⟨y, hy, ih x hx hxy⟩⟩

private lemma RawTree.Equiv.trans {At : Type u} {t₁ t₂ t₃ : RawTree At}
    (h₁₂ : RawTree.Equiv t₁ t₂) (h₂₃ : RawTree.Equiv t₂ t₃) : RawTree.Equiv t₁ t₃ := by
  induction t₁ using RawTree.induction generalizing t₂ t₃ with
  | h a₁ l₁ ih =>
      rcases t₂ with ⟨a₂, l₂⟩; rcases t₃ with ⟨a₃, l₃⟩
      rw [RawTree.equiv_mk_iff] at h₁₂ h₂₃ ⊢
      exact ⟨h₁₂.1.trans h₂₃.1,
        fun x hx ↦ by
          rcases h₁₂.2.1 x hx with ⟨y, hy, hxy⟩
          rcases h₂₃.2.1 y hy with ⟨z, hz, hyz⟩
          exact ⟨z, hz, ih x hx hxy hyz⟩,
        fun z hz ↦ by
          rcases h₂₃.2.2 z hz with ⟨y, hy, hyz⟩
          rcases h₁₂.2.2 y hy with ⟨x, hx, hxy⟩
          exact ⟨x, hx, ih x hx hxy hyz⟩⟩

private lemma RawTree.Equiv.depth_eq {At : Type u} {t₁ t₂ : RawTree At}
    (h : RawTree.Equiv t₁ t₂) : t₁.depth = t₂.depth := by
  have hle : ∀ {x y : RawTree At}, RawTree.Equiv x y → x.depth ≤ y.depth := by
    intro x
    induction x using RawTree.induction with
    | h a₁ l₁ ih =>
        rintro ⟨a₂, l₂⟩ hxy
        rw [RawTree.equiv_mk_iff] at hxy
        have hstep : ∀ l : List (RawTree At),
            (∀ z ∈ l, z.depth < (RawTree.mk a₂ l₂).depth) →
            (RawTree.mk a₁ l).depth ≤ (RawTree.mk a₂ l₂).depth := by
          intro l hl
          induction l with
          | nil => rw [RawTree.depth_mk_nil]; exact Nat.zero_le _
          | cons b t iht =>
              rw [RawTree.depth_mk_cons]
              exact max_le (hl b List.mem_cons_self)
                (iht fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
        refine hstep l₁ fun z hz ↦ ?_
        rcases hxy.2.1 z hz with ⟨w, hw, hzw⟩
        exact lt_of_le_of_lt (ih z hz hzw) (RawTree.depth_lt_of_mem hw)
  exact le_antisymm (hle h) (hle (RawTree.Equiv.symm h))

private def rawTreeSetoid (At : Type u) : Setoid (RawTree At) where
  r := RawTree.Equiv
  iseqv := ⟨RawTree.Equiv.refl, RawTree.Equiv.symm, RawTree.Equiv.trans⟩

/-- Finite-set-branching rooted tree whose vertices are labelled by atoms in `At`. -/
def AtomicTree (At : Type u) : Type u := Quotient (rawTreeSetoid At)

private def mkTreeQuot {At : Type u} (t : RawTree At) : AtomicTree At :=
  Quotient.mk (rawTreeSetoid At) t

private noncomputable def outTreeQuot {At : Type u} (T : AtomicTree At) : RawTree At :=
  Quotient.out T

private lemma mkTreeQuot_outTreeQuot {At : Type u} (T : AtomicTree At) :
    mkTreeQuot (outTreeQuot T) = T :=
  Quotient.out_eq T

private noncomputable def multisetOut {α : Type u} (m : Multiset α) : List α :=
  @Quotient.out (List α) (List.isSetoid α) m

private lemma mem_multisetOut_iff {α : Type u} {s : Finset α} {a : α} :
    a ∈ multisetOut s.1 ↔ a ∈ s := by
  have hq : (multisetOut s.1 : Multiset α) = s.1 := by
    rw [← Multiset.quot_mk_to_coe]
    exact @Quotient.out_eq (List α) (List.isSetoid α) s.1
  rw [← Multiset.mem_coe, hq]; rfl

private noncomputable def rawChildren {At : Type u} : RawTree At → Finset (AtomicTree At)
  | .mk _ l => @List.toFinset _ (Classical.decEq _) (l.map mkTreeQuot)

private lemma mem_rawChildren_iff {At : Type u} {a : At} {l : List (RawTree At)}
    {U : AtomicTree At} :
    U ∈ rawChildren (.mk a l) ↔ ∃ x ∈ l, mkTreeQuot x = U := by
  rw [rawChildren, @List.mem_toFinset _ (Classical.decEq _), List.mem_map]

private lemma rawChildren_congr {At : Type u} {t₁ t₂ : RawTree At}
    (h : RawTree.Equiv t₁ t₂) : rawChildren t₁ = rawChildren t₂ := by
  rcases t₁ with ⟨a₁, l₁⟩; rcases t₂ with ⟨a₂, l₂⟩
  rw [RawTree.equiv_mk_iff] at h
  ext U; simp only [mem_rawChildren_iff]
  exact ⟨fun ⟨x, hx, hU⟩ ↦ by
      rcases h.2.1 x hx with ⟨y, hy, hxy⟩; exact ⟨y, hy, (Quotient.sound hxy).symm.trans hU⟩,
    fun ⟨y, hy, hU⟩ ↦ by
      rcases h.2.2 y hy with ⟨x, hx, hxy⟩; exact ⟨x, hx, (Quotient.sound hxy).trans hU⟩⟩

namespace AtomicTree

/-- Constructs the atomic tree with root label `label` and immediate subtrees `children`. -/
noncomputable def mk {At : Type u} (label : At) (children : Finset (AtomicTree At)) :
    AtomicTree At :=
  mkTreeQuot (.mk label ((multisetOut children.1).map outTreeQuot))

/-- Constructs the leaf atomic tree with root label `label` and no children. -/
noncomputable def leaf {At : Type u} (label : At) : AtomicTree At := mk label ∅

/-- Definitional equation for `AtomicTree.leaf`. -/
theorem leaf_def {At : Type u} : leaf (At := At) = fun a ↦ mk a ∅ := by rfl

/-- The atom labelling the root of an atomic tree. -/
def label {At : Type u} : AtomicTree At → At :=
  Quotient.lift RawTree.label fun t₁ t₂ h ↦ by
    cases t₁
    cases t₂
    exact (RawTree.equiv_mk_iff.mp h).1

/-- The finite set of immediate subtrees of an atomic tree. -/
noncomputable def children {At : Type u} : AtomicTree At → Finset (AtomicTree At) :=
  Quotient.lift rawChildren fun _ _ h ↦ rawChildren_congr h

/-- The depth of an atomic tree (zero for leaves, one plus the maximum child depth otherwise). -/
def depth {At : Type u} : AtomicTree At → ℕ :=
  Quotient.lift RawTree.depth fun _ _ h ↦ RawTree.Equiv.depth_eq h

/-- The root label of `AtomicTree.mk a cs` is `a`. -/
@[simp] theorem label_mk {At : Type u} (a : At) (cs : Finset (AtomicTree At)) :
    (mk a cs).label = a := by rfl

/-- The immediate subtrees of `AtomicTree.mk a cs` are `cs`. -/
@[simp] theorem children_mk {At : Type u} (a : At) (cs : Finset (AtomicTree At)) :
    (mk a cs).children = cs := by
  ext U
  change U ∈ rawChildren (.mk a ((multisetOut cs.1).map outTreeQuot)) ↔ U ∈ cs
  rw [mem_rawChildren_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨V, hV, rfl⟩
    rw [mkTreeQuot_outTreeQuot]; exact mem_multisetOut_iff.mp hV
  · intro hU
    exact ⟨outTreeQuot U, List.mem_map.mpr ⟨U, mem_multisetOut_iff.mpr hU, rfl⟩,
      mkTreeQuot_outTreeQuot U⟩

/-- Reconstructing an atomic tree from its label and children yields the original tree. -/
@[simp] theorem mk_label_children {At : Type u} (T : AtomicTree At) :
    mk T.label T.children = T := by
  change mkTreeQuot (.mk T.label ((multisetOut T.children.1).map outTreeQuot)) = T
  induction T using Quotient.inductionOn with
  | h t =>
      rcases t with ⟨a, l⟩
      apply Quotient.sound
      change RawTree.Equiv (.mk a ((multisetOut (rawChildren (.mk a l)).1).map outTreeQuot))
        (.mk a l)
      rw [RawTree.equiv_mk_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨U, hU, rfl⟩
        rcases mem_rawChildren_iff.mp (mem_multisetOut_iff.mp hU) with ⟨y, hy, rfl⟩
        have heq : RawTree.Equiv (outTreeQuot (mkTreeQuot y)) y :=
          Quotient.exact (mkTreeQuot_outTreeQuot (mkTreeQuot y))
        exact ⟨y, hy, heq⟩
      · intro y hy
        let U : AtomicTree At := mkTreeQuot y
        have hU : U ∈ rawChildren (.mk a l) := mem_rawChildren_iff.mpr ⟨y, hy, rfl⟩
        have heq : RawTree.Equiv (outTreeQuot U) y :=
          Quotient.exact (mkTreeQuot_outTreeQuot U)
        exact ⟨outTreeQuot U, List.mem_map.mpr ⟨U, mem_multisetOut_iff.mpr hU, rfl⟩, heq⟩

/-- Extensionality for atomic trees: equality is determined by label and children. -/
@[ext] theorem ext {At : Type u} {T₁ T₂ : AtomicTree At}
    (hl : T₁.label = T₂.label) (hc : T₁.children = T₂.children) : T₁ = T₂ := by
  rw [← mk_label_children T₁, ← mk_label_children T₂, hl, hc]

/-- Injectivity characterization of `AtomicTree.mk`. -/
@[simp] theorem mk_inj {At : Type u} {a₁ a₂ : At} {c₁ c₂ : Finset (AtomicTree At)} :
    mk a₁ c₁ = mk a₂ c₂ ↔ a₁ = a₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg label h, by simpa using congrArg children h⟩,
    fun ⟨ha, hc⟩ ↦ ha ▸ hc ▸ rfl⟩

/-- The root label of `AtomicTree.leaf a` is `a`. -/
@[simp] theorem label_leaf {At : Type u} (a : At) : (leaf a).label = a := by
  rw [leaf_def]; exact label_mk a ∅

/-- A leaf atomic tree has no children. -/
@[simp] theorem children_leaf {At : Type u} (a : At) : (leaf a).children = ∅ := by
  rw [leaf_def]; exact children_mk a ∅

/-- `AtomicTree.leaf` is injective. -/
theorem leaf_injective {At : Type u} : Function.Injective (leaf (At := At)) := fun _ _ h ↦ by
  rw [leaf_def] at h; exact (mk_inj.mp h).1

/-- Equality of leaf atomic trees is equality of their labels. -/
@[simp] theorem leaf_inj {At : Type u} {a₁ a₂ : At} : leaf a₁ = leaf a₂ ↔ a₁ = a₂ :=
  leaf_injective.eq_iff

/-- Every immediate subtree of `T` has strictly smaller depth than `T`. -/
theorem depth_lt_of_mem_children {At : Type u} {T U : AtomicTree At} (hU : U ∈ T.children) :
    U.depth < T.depth := by
  induction T using Quotient.inductionOn with
  | h t =>
      rcases t with ⟨a, l⟩
      change U ∈ rawChildren (.mk a l) at hU
      rcases mem_rawChildren_iff.mp hU with ⟨x, hx, rfl⟩
      exact RawTree.depth_lt_of_mem hx

/-- An atomic tree with no children has depth zero. -/
@[simp] theorem depth_mk_empty {At : Type u} (a : At) : (mk a ∅).depth = 0 := by
  change (RawTree.mk a ((multisetOut (∅ : Finset (AtomicTree At)).1).map outTreeQuot)).depth = 0
  have hnil : multisetOut (∅ : Finset (AtomicTree At)).1 = [] := by
    apply (Multiset.coe_eq_zero _).mp
    rw [← Multiset.quot_mk_to_coe]
    exact @Quotient.out_eq (List (AtomicTree At)) (List.isSetoid (AtomicTree At))
      (∅ : Finset (AtomicTree At)).1
  rw [hnil, List.map_nil, RawTree.depth_mk_nil]

/-- Every leaf atomic tree has depth zero. -/
@[simp] theorem depth_leaf {At : Type u} (a : At) : (leaf a).depth = 0 := by
  rw [leaf_def]; exact depth_mk_empty a

/-- Well-founded structural induction principle for `AtomicTree At`. -/
theorem inductionOn {At : Type u} {motive : AtomicTree At → Prop} (T : AtomicTree At)
    (mk : ∀ (a : At) (cs : Finset (AtomicTree At)),
      (∀ U ∈ cs, motive U) → motive (AtomicTree.mk a cs)) : motive T := by
  have aux : ∀ n (T : AtomicTree At), T.depth = n → motive T := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro T hT
        rw [← mk_label_children T]
        exact mk T.label T.children fun U hU ↦
          ih U.depth (hT ▸ depth_lt_of_mem_children hU) U rfl
  exact aux T.depth T rfl

end AtomicTree

/-! ### Atomic Arenas -/

/-- An atomic arena is a forest (set) of atomic trees over `At`. -/
abbrev AtomicArena (At : Type u) : Type u := Set (AtomicTree At)

namespace AtomicArena

/-- Arena extension: `B` extends `A` when every atomic tree of `A` belongs to `B`. -/
def Extends {At : Type u} (B A : AtomicArena At) : Prop := A ⊆ B

/-- Definitional equation for `AtomicArena.Extends`. -/
theorem extends_def {At : Type u} : Extends (At := At) = fun B A ↦ A ⊆ B := by rfl

/-- Characterization of `AtomicArena.Extends` as set inclusion. -/
@[simp] theorem extends_iff {At : Type u} {B A : AtomicArena At} : B.Extends A ↔ A ⊆ B := by
  exact Iff.rfl

/-- Arena extension is reflexive. -/
theorem Extends.refl {At : Type u} (A : AtomicArena At) : A.Extends A := Set.Subset.refl A

/-- Arena extension is transitive. -/
theorem Extends.trans {At : Type u} {A B C : AtomicArena At}
    (h₁ : C.Extends B) (h₂ : B.Extends A) : C.Extends A := Set.Subset.trans h₂ h₁

end AtomicArena

/-! ### Nodes of an Arena -/

/-- A list of atomic trees forms a valid descending path from `T` when each step moves to an
immediate child. -/
def ValidPath {At : Type u} : AtomicTree At → List (AtomicTree At) → Prop
  | _, [] => True
  | T, U :: rest => U ∈ T.children ∧ ValidPath U rest

/-- The empty path is valid from any root tree. -/
@[simp] theorem validPath_nil {At : Type u} (T : AtomicTree At) : ValidPath T [] := by trivial

/-- Cons characterization of `ValidPath`. -/
@[simp] theorem validPath_cons {At : Type u} (T U : AtomicTree At) (rest : List (AtomicTree At)) :
    ValidPath T (U :: rest) ↔ U ∈ T.children ∧ ValidPath U rest := by exact Iff.rfl

/-- Appending a single tree `U` preserves path validity iff `U` is a child of the endpoint. -/
theorem validPath_append_singleton_iff {At : Type u} {T U : AtomicTree At}
    {p : List (AtomicTree At)} :
    ValidPath T (p ++ [U]) ↔ ValidPath T p ∧ U ∈ (p.getLastD T).children := by
  induction p generalizing T with
  | nil => simp
  | cons W rest ih =>
      simp only [List.cons_append, validPath_cons, List.getLastD_cons, ih]; tauto

/-- A node (vertex occurrence) inside an atomic tree, specified by its root tree and descending
path of subtrees. -/
structure ArenaNode (At : Type u) : Type u where
  /-- The root atomic tree containing this node. -/
  root : AtomicTree At
  /-- The sequence of immediate subtrees descending from `root` to this node. -/
  path : List (AtomicTree At)
  /-- Proof that `path` descends along child edges from `root`. -/
  valid : ValidPath root path

namespace ArenaNode

/-- Extensionality for `ArenaNode`: equality is determined by `root` and `path`. -/
@[ext] theorem ext {At : Type u} {v₁ v₂ : ArenaNode At}
    (hr : v₁.root = v₂.root) (hp : v₁.path = v₂.path) : v₁ = v₂ := by
  rcases v₁ with ⟨r₁, p₁, h₁⟩
  rcases v₂ with ⟨r₂, p₂, h₂⟩
  cases hr
  cases hp
  rfl

/-- A node belongs to arena `A` when its root tree lies in `A`. -/
def inArena {At : Type u} (A : AtomicArena At) (v : ArenaNode At) : Prop := v.root ∈ A

/-- Characterization of `ArenaNode.inArena`. -/
@[simp] theorem inArena_iff {At : Type u} {A : AtomicArena At} {v : ArenaNode At} :
    v.inArena A ↔ v.root ∈ A := by exact Iff.rfl

/-- The subtree rooted at node `v`. -/
def subtree {At : Type u} (v : ArenaNode At) : AtomicTree At := v.path.getLastD v.root

/-- Formula for `ArenaNode.subtree`. -/
theorem subtree_eq {At : Type u} (v : ArenaNode At) : v.subtree = v.path.getLastD v.root := by rfl

/-- The atom labelling node `v`. -/
def label {At : Type u} (v : ArenaNode At) : At := v.subtree.label

/-- Formula for `ArenaNode.label`. -/
theorem label_eq {At : Type u} (v : ArenaNode At) : v.label = v.subtree.label := by rfl

/-- The depth of node `v` from its root tree. -/
def depth {At : Type u} (v : ArenaNode At) : ℕ := v.path.length

/-- Formula for `ArenaNode.depth`. -/
theorem depth_eq {At : Type u} (v : ArenaNode At) : v.depth = v.path.length := by rfl

/-- Predicate stating that `v` is a root node. -/
def isRoot {At : Type u} (v : ArenaNode At) : Prop := v.path = []

/-- Characterization of `ArenaNode.isRoot`. -/
theorem isRoot_iff {At : Type u} {v : ArenaNode At} : v.isRoot ↔ v.path = [] := by exact Iff.rfl

/-- Predicate stating that `v` is a Proponent node (even depth). -/
def isPNode {At : Type u} (v : ArenaNode At) : Prop := Even v.depth

/-- Characterization of `ArenaNode.isPNode`. -/
theorem isPNode_iff {At : Type u} {v : ArenaNode At} : v.isPNode ↔ Even v.depth := by
  exact Iff.rfl

/-- Predicate stating that `v` is an Opponent node (odd depth). -/
def isONode {At : Type u} (v : ArenaNode At) : Prop := Odd v.depth

/-- Characterization of `ArenaNode.isONode`. -/
theorem isONode_iff {At : Type u} {v : ArenaNode At} : v.isONode ↔ Odd v.depth := by
  exact Iff.rfl

/-- A node is a P-node iff it is not an O-node. -/
theorem isPNode_iff_not_isONode {At : Type u} (v : ArenaNode At) : v.isPNode ↔ ¬ v.isONode :=
  Nat.not_odd_iff_even.symm

/-- A node is an O-node iff it is not a P-node. -/
theorem isONode_iff_not_isPNode {At : Type u} (v : ArenaNode At) : v.isONode ↔ ¬ v.isPNode :=
  Nat.not_even_iff_odd.symm

/-- The root node of an atomic tree `T`. -/
def mkRoot {At : Type u} (T : AtomicTree At) : ArenaNode At := ⟨T, [], validPath_nil T⟩

/-- The root tree of `mkRoot T` is `T`. -/
@[simp] theorem root_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).root = T := by rfl

/-- The path of `mkRoot T` is empty. -/
@[simp] theorem path_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).path = [] := by rfl

/-- The subtree at `mkRoot T` is `T`. -/
@[simp] theorem subtree_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).subtree = T := by rfl

/-- The label at `mkRoot T` is `T.label`. -/
@[simp] theorem label_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).label = T.label := by
  rfl

/-- The depth of `mkRoot T` is zero. -/
@[simp] theorem depth_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).depth = 0 := by rfl

/-- `mkRoot T` is a root node. -/
@[simp] theorem isRoot_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).isRoot := by
  rw [isRoot_iff, path_mkRoot]

/-- Every root node is a P-node. -/
@[simp] theorem isPNode_mkRoot {At : Type u} (T : AtomicTree At) : (mkRoot T).isPNode := by
  rw [isPNode_iff, depth_mkRoot]; exact (⟨0, rfl⟩ : Even 0)

/-- Every root node equals `mkRoot v.root`. -/
theorem eq_mkRoot_of_isRoot {At : Type u} {v : ArenaNode At} (hv : v.isRoot) :
    v = mkRoot v.root := ext rfl hv

/-- Extends node `v` by one step to its immediate child `U ∈ v.subtree.children`. -/
def mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : ArenaNode At :=
  ⟨v.root, v.path ++ [U], validPath_append_singleton_iff.mpr ⟨v.valid, hU⟩⟩

/-- The root tree of `v.mkChild U hU` is `v.root`. -/
@[simp] theorem root_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : (v.mkChild U hU).root = v.root := by rfl

/-- The path of `v.mkChild U hU` is `v.path ++ [U]`. -/
@[simp] theorem path_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : (v.mkChild U hU).path = v.path ++ [U] := by rfl

private lemma getLastD_append_singleton {α : Type u} (l : List α) (d x : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih => simpa only [List.cons_append, List.getLastD_cons] using ih a

/-- The subtree at `v.mkChild U hU` is `U`. -/
@[simp] theorem subtree_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : (v.mkChild U hU).subtree = U :=
  getLastD_append_singleton v.path v.root U

/-- The label at `v.mkChild U hU` is `U.label`. -/
@[simp] theorem label_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : (v.mkChild U hU).label = U.label := by
  rw [label_eq, subtree_mkChild]

/-- The depth of `v.mkChild U hU` is `v.depth + 1`. -/
@[simp] theorem depth_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : (v.mkChild U hU).depth = v.depth + 1 := by
  rw [depth_eq, path_mkChild, List.length_append, List.length_singleton, depth_eq]

/-- Immediate child relation between arena nodes. -/
def IsChild {At : Type u} (parent child : ArenaNode At) : Prop :=
  ∃ U, child.root = parent.root ∧ child.path = parent.path ++ [U]

/-- Characterization of `ArenaNode.IsChild`. -/
theorem isChild_iff {At : Type u} {parent child : ArenaNode At} :
    parent.IsChild child ↔ ∃ U, child.root = parent.root ∧ child.path = parent.path ++ [U] := by
  exact Iff.rfl

/-- `v.mkChild U hU` is an immediate child of `v`. -/
theorem isChild_mkChild {At : Type u} (v : ArenaNode At) (U : AtomicTree At)
    (hU : U ∈ v.subtree.children) : v.IsChild (v.mkChild U hU) := ⟨U, rfl, rfl⟩

/-- `child` is an immediate child of `parent` iff `child = parent.mkChild U hU` for some `U`. -/
theorem isChild_iff_exists_mkChild {At : Type u} {parent child : ArenaNode At} :
    parent.IsChild child ↔ ∃ (U : AtomicTree At) (hU : U ∈ parent.subtree.children),
      child = parent.mkChild U hU := by
  constructor
  · rintro ⟨U, hr, hp⟩
    have hval : ValidPath parent.root (parent.path ++ [U]) := hr ▸ hp ▸ child.valid
    exact ⟨U, (validPath_append_singleton_iff.mp hval).2, ext hr hp⟩
  · rintro ⟨U, hU, rfl⟩; exact isChild_mkChild parent U hU

/-- The depth of a child node is one greater than its parent's depth. -/
theorem IsChild.depth_eq {At : Type u} {parent child : ArenaNode At} (h : parent.IsChild child) :
    child.depth = parent.depth + 1 := by
  rcases isChild_iff_exists_mkChild.mp h with ⟨U, hU, rfl⟩; exact depth_mkChild parent U hU

/-- A child node belongs to `A` iff its parent belongs to `A`. -/
theorem IsChild.inArena_iff {At : Type u} {A : AtomicArena At} {parent child : ArenaNode At}
    (h : parent.IsChild child) : child.inArena A ↔ parent.inArena A := by
  rcases h with ⟨_, hr, _⟩; simp [hr]

/-- The child of a P-node is an O-node. -/
theorem IsChild.isONode_of_isPNode {At : Type u} {parent child : ArenaNode At}
    (h : parent.IsChild child) (hp : parent.isPNode) : child.isONode := by
  rw [isONode_iff, h.depth_eq]; exact Even.add_one hp

/-- The child of an O-node is a P-node. -/
theorem IsChild.isPNode_of_isONode {At : Type u} {parent child : ArenaNode At}
    (h : parent.IsChild child) (ho : parent.isONode) : child.isPNode := by
  rw [isPNode_iff, h.depth_eq]; exact Odd.add_one ho

/-- The subtree of a child node is an immediate child of its parent's subtree. -/
theorem IsChild.subtree_mem_children {At : Type u} {parent child : ArenaNode At}
    (h : parent.IsChild child) : child.subtree ∈ parent.subtree.children := by
  rcases isChild_iff_exists_mkChild.mp h with ⟨U, hU, rfl⟩; simpa using hU

/-- The subtree depth of a child node is strictly smaller than that of its parent. -/
theorem IsChild.subtree_depth_lt {At : Type u} {parent child : ArenaNode At}
    (h : parent.IsChild child) : child.subtree.depth < parent.subtree.depth :=
  AtomicTree.depth_lt_of_mem_children h.subtree_mem_children

end ArenaNode

end Papers.arxiv_2607_13855
