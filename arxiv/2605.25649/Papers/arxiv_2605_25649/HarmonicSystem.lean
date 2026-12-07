module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Nurowski, "What if we decompose a
   simple tone? The Chinese remainder theorem and structured Levi graphs in music",
   arXiv:2605.25649v1, https://arxiv.org/abs/2605.25649v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Harmonic Systems, Structured Levi Graphs, Tonnetz Graphs, and Affine Note Isomorphisms

This module formalizes Definitions 1--4 (`\label{sec:isomorphisms}`) and the general cyclic
harmonic framework (`\label{sec:intro}`) of Paweł Nurowski's *"What if we decompose a simple
tone? The Chinese remainder theorem and structured Levi graphs in music"* (`arXiv:2605.25649`).

## Main declarations

- `Papers.«arxiv-2605.25649».HarmonicSystem`: pair `(t, s)` in `ZMod n` with generator `q = t + s`,
  major triads `M_r = {r, r + t, r + q}`, minor triads `m_r = {r, r + s, r + q}`, and chord map
  `chordMap : ZMod n ⊕ ZMod n → Finset (ZMod n)`.
- `Papers.«arxiv-2605.25649».HarmonicSystem.IsValid`, `HarmonicSystem.IsNondegenerate`:
  injectivity into 3-element subsets of `ZMod n` and coprimality `IsUnit q`.
- `Papers.«arxiv-2605.25649».HarmonicSystem.leviGraph`, `leviGraphEquivConfiguration`:
  the structured Levi graph (adjacency via `|μ(P) ∩ μ(L)| = 2`) and its canonical isomorphism
  with `Configuration.leviGraph`.
- `Papers.«arxiv-2605.25649».HarmonicSystem.tonnetzGraph`: the 3-regular Tonnetz graph
  (`M_r ↔ m_r, m_{r+t}, m_{r-s}`).
- `Papers.«arxiv-2605.25649».NoteAffineMap`: affine pitch-class bijection `x ↦ a * x + b` with
  `a : (ZMod n)ˣ`.
- `Papers.«arxiv-2605.25649».IsSidePreserving`, `IsSideReversing`, `AreAffineEquivalent`,
  `leviGraphIsoOfChordMap`: bipartite orientation and note-induced graph isomorphisms.

## Source correspondence

- `\label{sec:intro}` and `\label{sec:isomorphisms}` (Definitions 1--4): all declarations.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2605_25649

section HarmonicSystemDef

/-- A generalized harmonic system `(t, s)` in `n`-TET (`ZMod n`), with generating interval
`q = t + s`. -/
@[ext]
structure HarmonicSystem (n : ℕ) where
  /-- Major third step `t`. -/
  t : ZMod n
  /-- Minor third step `s`. -/
  s : ZMod n
  deriving DecidableEq

namespace HarmonicSystem

variable {n : ℕ} (S : HarmonicSystem n)

/-- The generating interval `q = t + s` of the harmonic system `(t, s)`. -/
def q : ZMod n := S.t + S.s

/-- Definitional unfolding of `S.q` as `S.t + S.s`. -/
lemma q_def : S.q = S.t + S.s := rfl

/-- The major triad `M_r = {r, r + t, r + q}` rooted at `r : ZMod n`. -/
def majorChord (r : ZMod n) : Finset (ZMod n) :=
  {r, r + S.t, r + S.q}

/-- Definitional unfolding of `S.majorChord r`. -/
lemma majorChord_def (r : ZMod n) : S.majorChord r = {r, r + S.t, r + S.q} := rfl

/-- The minor triad `m_r = {r, r + s, r + q}` rooted at `r : ZMod n`. -/
def minorChord (r : ZMod n) : Finset (ZMod n) :=
  {r, r + S.s, r + S.q}

/-- Definitional unfolding of `S.minorChord r`. -/
lemma minorChord_def (r : ZMod n) : S.minorChord r = {r, r + S.s, r + S.q} := rfl

/-- The structured vertex-to-chord assignment `μ : ZMod n ⊕ ZMod n → Finset (ZMod n)`. -/
def chordMap : ZMod n ⊕ ZMod n → Finset (ZMod n) :=
  Sum.elim S.majorChord S.minorChord

/-- Definitional unfolding of `S.chordMap` as `Sum.elim S.majorChord S.minorChord`. -/
lemma chordMap_def : S.chordMap = Sum.elim S.majorChord S.minorChord := rfl

@[simp]
lemma chordMap_inl (r : ZMod n) : S.chordMap (Sum.inl r) = S.majorChord r :=
  rfl

@[simp]
lemma chordMap_inr (r : ZMod n) : S.chordMap (Sum.inr r) = S.minorChord r :=
  rfl

/-- A harmonic system is *valid* (structured over 3-element subsets) if `t ≠ 0`, `s ≠ 0`, every
chord has cardinality `3`, and `chordMap` is injective across all `2 * n` vertices. -/
def IsValid : Prop :=
  S.t ≠ 0 ∧ S.s ≠ 0 ∧ (∀ v : ZMod n ⊕ ZMod n, (S.chordMap v).card = 3) ∧
    Function.Injective S.chordMap

/-- A harmonic system is *non-degenerate* if its generator `q = t + s` is a unit in `ZMod n`
(equivalently `gcd(q, n) = 1` for `n > 0`). -/
def IsNondegenerate : Prop :=
  IsUnit S.q

instance [NeZero n] : DecidablePred (fun S : HarmonicSystem n ↦ S.IsValid) := by
  intro S
  unfold IsValid
  infer_instance

instance [NeZero n] : DecidablePred (fun S : HarmonicSystem n ↦ S.IsNondegenerate) := by
  intro S
  unfold IsNondegenerate
  exact inferInstanceAs (Decidable (IsUnit S.q))

end HarmonicSystem

end HarmonicSystemDef

section StructuredGraphs

/-- Point vertex wrapper for major chords of `S : HarmonicSystem n`, equipping
`Configuration.leviGraph` with incidence via 2-note chord overlap. -/
@[ext]
structure MajorVertex {n : ℕ} (S : HarmonicSystem n) where
  /-- Root pitch class in `ZMod n`. -/
  root : ZMod n
  deriving DecidableEq

/-- Line vertex wrapper for minor chords of `S : HarmonicSystem n`. -/
@[ext]
structure MinorVertex {n : ℕ} (S : HarmonicSystem n) where
  /-- Root pitch class in `ZMod n`. -/
  root : ZMod n
  deriving DecidableEq

instance {n : ℕ} (S : HarmonicSystem n) : Membership (MajorVertex S) (MinorVertex S) where
  mem l p := #(S.majorChord p.root ∩ S.minorChord l.root) = 2

instance {n : ℕ} (S : HarmonicSystem n) :
    ∀ p : MajorVertex S, ∀ l : MinorVertex S, Decidable (p ∈ l) :=
  fun _ _ ↦ Nat.decEq _ 2

namespace HarmonicSystem

variable {n : ℕ} (S : HarmonicSystem n)

/-- **Definition 1 & 3 (Structured Levi Graph).** Bipartite graph on `ZMod n ⊕ ZMod n` in which
major chord `Sum.inl r` and minor chord `Sum.inr j` are adjacent iff they share exactly two pitch
classes (`|M_r ∩ m_j| = 2`). -/
def leviGraph : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | Sum.inl r, Sum.inr j => #(S.majorChord r ∩ S.minorChord j) = 2
    | Sum.inr j, Sum.inl r => #(S.majorChord r ∩ S.minorChord j) = 2
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

@[simp]
lemma leviGraph_adj_inl_inr (r j : ZMod n) :
    S.leviGraph.Adj (Sum.inl r) (Sum.inr j) ↔ #(S.majorChord r ∩ S.minorChord j) = 2 :=
  Iff.rfl

@[simp]
lemma leviGraph_adj_inr_inl (j r : ZMod n) :
    S.leviGraph.Adj (Sum.inr j) (Sum.inl r) ↔ #(S.majorChord r ∩ S.minorChord j) = 2 :=
  Iff.rfl

@[simp]
lemma not_leviGraph_adj_inl_inl (r₁ r₂ : ZMod n) :
    ¬ S.leviGraph.Adj (Sum.inl r₁) (Sum.inl r₂) :=
  id

@[simp]
lemma not_leviGraph_adj_inr_inr (j₁ j₂ : ZMod n) :
    ¬ S.leviGraph.Adj (Sum.inr j₁) (Sum.inr j₂) :=
  id

instance : DecidableRel S.leviGraph.Adj
  | Sum.inl _, Sum.inr _ => Nat.decEq _ 2
  | Sum.inr _, Sum.inl _ => Nat.decEq _ 2
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Canonical isomorphism between `S.leviGraph` and `Configuration.leviGraph`. -/
def leviGraphEquivConfiguration :
    S.leviGraph ≃g Configuration.leviGraph (MajorVertex S) (MinorVertex S) where
  toFun
    | Sum.inl r => Sum.inl ⟨r⟩
    | Sum.inr j => Sum.inr ⟨j⟩
  invFun
    | Sum.inl p => Sum.inl p.root
    | Sum.inr l => Sum.inr l.root
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [Membership.mem]

/-- `S.leviGraph` is bipartite for every harmonic system `S`. -/
theorem isBipartite_leviGraph : S.leviGraph.IsBipartite :=
  (Configuration.isBipartite_leviGraph (MajorVertex S) (MinorVertex S)).of_hom
    S.leviGraphEquivConfiguration.toHom

/-- **Tonnetz Graph** of `S = (t, s)`: the bipartite graph on `ZMod n ⊕ ZMod n` with edges
`M_r ↔ m_r, m_{r + t}, m_{r - s}` (and reciprocally `m_j ↔ M_j, M_{j - t}, M_{j + s}`). -/
def tonnetzGraph : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | Sum.inl r, Sum.inr j => j = r ∨ j = r + S.t ∨ j = r - S.s
    | Sum.inr j, Sum.inl r => j = r ∨ j = r + S.t ∨ j = r - S.s
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

@[simp]
lemma tonnetzGraph_adj_inl_inr (r j : ZMod n) :
    S.tonnetzGraph.Adj (Sum.inl r) (Sum.inr j) ↔ j = r ∨ j = r + S.t ∨ j = r - S.s :=
  Iff.rfl

@[simp]
lemma tonnetzGraph_adj_inr_inl (j r : ZMod n) :
    S.tonnetzGraph.Adj (Sum.inr j) (Sum.inl r) ↔ j = r ∨ j = r + S.t ∨ j = r - S.s :=
  Iff.rfl

@[simp]
lemma not_tonnetzGraph_adj_inl_inl (r₁ r₂ : ZMod n) :
    ¬ S.tonnetzGraph.Adj (Sum.inl r₁) (Sum.inl r₂) :=
  id

@[simp]
lemma not_tonnetzGraph_adj_inr_inr (j₁ j₂ : ZMod n) :
    ¬ S.tonnetzGraph.Adj (Sum.inr j₁) (Sum.inr j₂) :=
  id

instance : DecidableRel S.tonnetzGraph.Adj
  | Sum.inl r, Sum.inr j =>
    let _ : DecidableEq (ZMod n) := ZMod.decidableEq n
    inferInstanceAs (Decidable (j = r ∨ j = r + S.t ∨ j = r - S.s))
  | Sum.inr j, Sum.inl r =>
    let _ : DecidableEq (ZMod n) := ZMod.decidableEq n
    inferInstanceAs (Decidable (j = r ∨ j = r + S.t ∨ j = r - S.s))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- `S.tonnetzGraph` is bipartite for every harmonic system `S`. -/
theorem isBipartite_tonnetzGraph : S.tonnetzGraph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  intro u v huv
  cases u <;> cases v <;> simp_all

end HarmonicSystem

end StructuredGraphs

section OrientationAndAffineMaps

/-- A map on `V₁ ⊕ W₁ → V₂ ⊕ W₂` is *side-preserving* (orientation-preserving) if it maps
`Sum.inl` to `Sum.inl` and `Sum.inr` to `Sum.inr`. -/
def IsSidePreserving {V₁ W₁ V₂ W₂ : Type*} (φ : V₁ ⊕ W₁ → V₂ ⊕ W₂) : Prop :=
  (∀ v, (φ (Sum.inl v)).isLeft) ∧ (∀ w, (φ (Sum.inr w)).isRight)

/-- A map on `V₁ ⊕ W₁ → V₂ ⊕ W₂` is *side-reversing* (orientation-reversing) if it maps
`Sum.inl` to `Sum.inr` and `Sum.inr` to `Sum.inl`. -/
def IsSideReversing {V₁ W₁ V₂ W₂ : Type*} (φ : V₁ ⊕ W₁ → V₂ ⊕ W₂) : Prop :=
  (∀ v, (φ (Sum.inl v)).isRight) ∧ (∀ w, (φ (Sum.inr w)).isLeft)

/-- Composition of two side-preserving maps is side-preserving. -/
lemma isSidePreserving_comp {V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    {φ : V₁ ⊕ W₁ → V₂ ⊕ W₂} {ψ : V₂ ⊕ W₂ → V₃ ⊕ W₃}
    (hφ : IsSidePreserving φ) (hψ : IsSidePreserving ψ) : IsSidePreserving (ψ ∘ φ) := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · cases h : φ (Sum.inl v) with
    | inl v' => simp [h, hψ.1 v']
    | inr w' => have := hφ.1 v; simp [h] at this
  · cases h : φ (Sum.inr w) with
    | inl v' => have := hφ.2 w; simp [h] at this
    | inr w' => simp [h, hψ.2 w']

/-- Composition of a side-reversing map followed by a side-preserving map is side-reversing. -/
lemma isSideReversing_comp_preserving {V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    {φ : V₁ ⊕ W₁ → V₂ ⊕ W₂} {ψ : V₂ ⊕ W₂ → V₃ ⊕ W₃}
    (hφ : IsSideReversing φ) (hψ : IsSidePreserving ψ) : IsSideReversing (ψ ∘ φ) := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · cases h : φ (Sum.inl v) with
    | inl v' => have := hφ.1 v; simp [h] at this
    | inr w' => simp [h, hψ.2 w']
  · cases h : φ (Sum.inr w) with
    | inl v' => simp [h, hψ.1 v']
    | inr w' => have := hφ.2 w; simp [h] at this

/-- Composition of a side-preserving map followed by a side-reversing map is side-reversing. -/
lemma isSidePreserving_comp_reversing {V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    {φ : V₁ ⊕ W₁ → V₂ ⊕ W₂} {ψ : V₂ ⊕ W₂ → V₃ ⊕ W₃}
    (hφ : IsSidePreserving φ) (hψ : IsSideReversing ψ) : IsSideReversing (ψ ∘ φ) := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · cases h : φ (Sum.inl v) with
    | inl v' => simp [h, hψ.1 v']
    | inr w' => have := hφ.1 v; simp [h] at this
  · cases h : φ (Sum.inr w) with
    | inl v' => have := hφ.2 w; simp [h] at this
    | inr w' => simp [h, hψ.2 w']

/-- Composition of two side-reversing maps is side-preserving. -/
lemma isSideReversing_comp_reversing {V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    {φ : V₁ ⊕ W₁ → V₂ ⊕ W₂} {ψ : V₂ ⊕ W₂ → V₃ ⊕ W₃}
    (hφ : IsSideReversing φ) (hψ : IsSideReversing ψ) : IsSidePreserving (ψ ∘ φ) := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · cases h : φ (Sum.inl v) with
    | inl v' => have := hφ.1 v; simp [h] at this
    | inr w' => simp [h, hψ.2 w']
  · cases h : φ (Sum.inr w) with
    | inl v' => simp [h, hψ.1 v']
    | inr w' => have := hφ.2 w; simp [h] at this

/-- An affine bijection `f(x) = a * x + b` on `ZMod n` with `a : (ZMod n)ˣ`. -/
@[ext]
structure NoteAffineMap (n : ℕ) where
  /-- Linear multiplier `a ∈ (ZMod n)ˣ`. -/
  a : (ZMod n)ˣ
  /-- Constant shift `b ∈ ZMod n`. -/
  b : ZMod n
  deriving DecidableEq

namespace NoteAffineMap

variable {n : ℕ}

instance : CoeFun (NoteAffineMap n) (fun _ ↦ ZMod n → ZMod n) where
  coe f x := (f.a : ZMod n) * x + f.b

@[simp]
lemma apply_eq (f : NoteAffineMap n) (x : ZMod n) : f x = (f.a : ZMod n) * x + f.b :=
  rfl

/-- The underlying permutation `Equiv.Perm (ZMod n)` of an affine note map. -/
def toPerm (f : NoteAffineMap n) : Equiv.Perm (ZMod n) where
  toFun x := (f.a : ZMod n) * x + f.b
  invFun y := ((f.a⁻¹ : (ZMod n)ˣ) : ZMod n) * (y - f.b)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]

@[simp]
lemma toPerm_apply (f : NoteAffineMap n) (x : ZMod n) : f.toPerm x = f x :=
  rfl

/-- An affine note map `f : NoteAffineMap n` is injective. -/
lemma injective (f : NoteAffineMap n) : Function.Injective f :=
  f.toPerm.injective

/-- The identity affine map `x ↦ x`. -/
def id (n : ℕ) : NoteAffineMap n := ⟨1, 0⟩

@[simp]
lemma id_apply (x : ZMod n) : NoteAffineMap.id n x = x := by
  simp [id]

/-- Composition of two affine note maps `g ∘ f`. -/
def comp (g f : NoteAffineMap n) : NoteAffineMap n :=
  ⟨g.a * f.a, (g.a : ZMod n) * f.b + g.b⟩

@[simp]
lemma comp_apply (g f : NoteAffineMap n) (x : ZMod n) : g.comp f x = g (f x) := by
  simp [comp, mul_add, mul_assoc, add_assoc]

/-- Inverse affine note map `f⁻¹`. -/
def symm (f : NoteAffineMap n) : NoteAffineMap n :=
  ⟨f.a⁻¹, -(((f.a⁻¹ : (ZMod n)ˣ) : ZMod n) * f.b)⟩

@[simp]
lemma symm_apply (f : NoteAffineMap n) (x : ZMod n) :
    f.symm x = ((f.a⁻¹ : (ZMod n)ˣ) : ZMod n) * (x - f.b) := by
  simp [symm, sub_eq_add_neg, mul_add]

/-- Left inverse identity `f.symm (f x) = x`. -/
lemma symm_apply_apply (f : NoteAffineMap n) (x : ZMod n) : f.symm (f x) = x := by
  rw [symm_apply]
  exact f.toPerm.left_inv x

/-- Right inverse identity `f (f.symm x) = x`. -/
lemma apply_symm_apply (f : NoteAffineMap n) (x : ZMod n) : f (f.symm x) = x := by
  rw [symm_apply]
  exact f.toPerm.right_inv x

end NoteAffineMap

section NoteInducedIso

variable {n : ℕ}

/-- A pitch-class affine map `f` and vertex bijection `φ` induce a chord-preserving map from
`S₁` to `S₂` if `(S₁.chordMap v).image f = S₂.chordMap (φ v)` for every vertex `v`. -/
def IsChordMapInduced (S₁ S₂ : HarmonicSystem n) (f : NoteAffineMap n)
    (φ : Equiv.Perm (ZMod n ⊕ ZMod n)) : Prop :=
  ∀ v : ZMod n ⊕ ZMod n, (S₁.chordMap v).image f = S₂.chordMap (φ v)

/-- A chord-preserving affine map `f` together with a side-preserving or side-reversing vertex
bijection `φ` induces a graph isomorphism `S₁.leviGraph ≃g S₂.leviGraph`. -/
def leviGraphIsoOfChordMap {S₁ S₂ : HarmonicSystem n}
    {f : NoteAffineMap n} {φ : Equiv.Perm (ZMod n ⊕ ZMod n)}
    (hchord : IsChordMapInduced S₁ S₂ f φ)
    (hside : IsSidePreserving φ ∨ IsSideReversing φ) :
    S₁.leviGraph ≃g S₂.leviGraph where
  toEquiv := φ
  map_rel_iff' {u v} := by
    have hinter (a b : ZMod n ⊕ ZMod n) :
        #(S₂.chordMap (φ a) ∩ S₂.chordMap (φ b)) = #(S₁.chordMap a ∩ S₁.chordMap b) := by
      rw [← hchord a, ← hchord b, ← Finset.image_inter (S₁.chordMap a) (S₁.chordMap b) f.injective,
        Finset.card_image_of_injective _ f.injective]
    rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · cases u with
      | inl r =>
        obtain ⟨r', hr'⟩ := Sum.isLeft_iff.mp (hL r)
        cases v with
        | inl r₂ =>
          obtain ⟨r₂', hr₂'⟩ := Sum.isLeft_iff.mp (hL r₂)
          simp [hr', hr₂']
        | inr j =>
          obtain ⟨j', hj'⟩ := Sum.isRight_iff.mp (hR j)
          have h := hinter (Sum.inl r) (Sum.inr j)
          simp only [hr', hj', HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
            HarmonicSystem.leviGraph_adj_inl_inr] at h ⊢
          exact iff_of_eq (congrArg (· = 2) h)
      | inr j =>
        obtain ⟨j', hj'⟩ := Sum.isRight_iff.mp (hR j)
        cases v with
        | inl r =>
          obtain ⟨r', hr'⟩ := Sum.isLeft_iff.mp (hL r)
          have h := hinter (Sum.inl r) (Sum.inr j)
          simp only [hr', hj', HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
            HarmonicSystem.leviGraph_adj_inr_inl] at h ⊢
          exact iff_of_eq (congrArg (· = 2) h)
        | inr j₂ =>
          obtain ⟨j₂', hj₂'⟩ := Sum.isRight_iff.mp (hR j₂)
          simp [hj', hj₂']
    · cases u with
      | inl r =>
        obtain ⟨r', hr'⟩ := Sum.isRight_iff.mp (hL r)
        cases v with
        | inl r₂ =>
          obtain ⟨r₂', hr₂'⟩ := Sum.isRight_iff.mp (hL r₂)
          simp [hr', hr₂']
        | inr j =>
          obtain ⟨j', hj'⟩ := Sum.isLeft_iff.mp (hR j)
          have h := hinter (Sum.inl r) (Sum.inr j)
          simp only [hr', hj', HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
            Finset.inter_comm, HarmonicSystem.leviGraph_adj_inl_inr,
            HarmonicSystem.leviGraph_adj_inr_inl] at h ⊢
          exact iff_of_eq (congrArg (· = 2) h)
      | inr j =>
        obtain ⟨j', hj'⟩ := Sum.isLeft_iff.mp (hR j)
        cases v with
        | inl r =>
          obtain ⟨r', hr'⟩ := Sum.isRight_iff.mp (hL r)
          have h := hinter (Sum.inl r) (Sum.inr j)
          simp only [hr', hj', HarmonicSystem.chordMap_inl, HarmonicSystem.chordMap_inr,
            Finset.inter_comm, HarmonicSystem.leviGraph_adj_inr_inl,
            HarmonicSystem.leviGraph_adj_inl_inr] at h ⊢
          exact iff_of_eq (congrArg (· = 2) h)
        | inr j₂ =>
          obtain ⟨j₂', hj₂'⟩ := Sum.isLeft_iff.mp (hR j₂)
          simp [hj', hj₂']

/-- Two harmonic systems `S₁` and `S₂` are *affine note-equivalent* if there exist an affine note
bijection `f` and a side-preserving or side-reversing vertex bijection `φ` inducing `chordMap`
from `S₁` to `S₂`. -/
def AreAffineEquivalent (S₁ S₂ : HarmonicSystem n) : Prop :=
  ∃ (f : NoteAffineMap n) (φ : Equiv.Perm (ZMod n ⊕ ZMod n)),
    IsChordMapInduced S₁ S₂ f φ ∧ (IsSidePreserving φ ∨ IsSideReversing φ)

/-- Orientation-preserving affine note-equivalence between `S₁` and `S₂`. -/
def AreAffinePreservingEquivalent (S₁ S₂ : HarmonicSystem n) : Prop :=
  ∃ (f : NoteAffineMap n) (φ : Equiv.Perm (ZMod n ⊕ ZMod n)),
    IsChordMapInduced S₁ S₂ f φ ∧ IsSidePreserving φ

/-- Orientation-reversing affine note-equivalence between `S₁` and `S₂`. -/
def AreAffineReversingEquivalent (S₁ S₂ : HarmonicSystem n) : Prop :=
  ∃ (f : NoteAffineMap n) (φ : Equiv.Perm (ZMod n ⊕ ZMod n)),
    IsChordMapInduced S₁ S₂ f φ ∧ IsSideReversing φ

/-- Reflexivity of affine note-equivalence `AreAffineEquivalent`. -/
theorem areAffineEquivalent_refl (S : HarmonicSystem n) : AreAffineEquivalent S S :=
  ⟨NoteAffineMap.id n, Equiv.refl _, fun v ↦ by simp, Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Symmetry of affine note-equivalence `AreAffineEquivalent`. -/
theorem areAffineEquivalent_symm {S₁ S₂ : HarmonicSystem n}
    (h : AreAffineEquivalent S₁ S₂) : AreAffineEquivalent S₂ S₁ := by
  obtain ⟨f, φ, hchord, hside⟩ := h
  refine ⟨f.symm, φ.symm, ?_, ?_⟩
  · intro v
    have hv := hchord (φ.symm v)
    simp only [Equiv.apply_symm_apply] at hv
    rw [← hv, Finset.image_image]
    have hcongr : Finset.image (f.symm ∘ f) (S₁.chordMap (φ.symm v)) =
        Finset.image id (S₁.chordMap (φ.symm v)) :=
      Finset.image_congr fun x _ ↦ f.symm_apply_apply x
    simpa [Function.comp] using hcongr.trans (Finset.image_id)
  · rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · left
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · cases h : φ.symm (Sum.inl v) with
        | inl _ => rfl
        | inr w' =>
          have hw := hR w'
          have h1 : φ (Sum.inr w') = Sum.inl v := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hw
      · cases h : φ.symm (Sum.inr w) with
        | inl v' =>
          have hv := hL v'
          have h1 : φ (Sum.inl v') = Sum.inr w := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hv
        | inr _ => rfl
    · right
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · cases h : φ.symm (Sum.inl v) with
        | inl v' =>
          have hv := hL v'
          have h1 : φ (Sum.inl v') = Sum.inl v := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hv
        | inr _ => rfl
      · cases h : φ.symm (Sum.inr w) with
        | inl _ => rfl
        | inr w' =>
          have hw := hR w'
          have h1 : φ (Sum.inr w') = Sum.inr w := by rw [← h, Equiv.apply_symm_apply]
          simp [h1] at hw

/-- Transitivity of affine note-equivalence `AreAffineEquivalent`. -/
theorem areAffineEquivalent_trans {S₁ S₂ S₃ : HarmonicSystem n}
    (h₁₂ : AreAffineEquivalent S₁ S₂) (h₂₃ : AreAffineEquivalent S₂ S₃) :
    AreAffineEquivalent S₁ S₃ := by
  obtain ⟨f₁, φ₁, hc₁, hs₁⟩ := h₁₂
  obtain ⟨f₂, φ₂, hc₂, hs₂⟩ := h₂₃
  refine ⟨f₂.comp f₁, φ₁.trans φ₂, ?_, ?_⟩
  · intro v
    rw [Equiv.trans_apply, ← hc₂ (φ₁ v), ← hc₁ v, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    simp
  · rw [Equiv.coe_trans]
    rcases hs₁ with hs₁ | hs₁ <;> rcases hs₂ with hs₂ | hs₂
    · exact Or.inl (isSidePreserving_comp hs₁ hs₂)
    · exact Or.inr (isSidePreserving_comp_reversing hs₁ hs₂)
    · exact Or.inr (isSideReversing_comp_preserving hs₁ hs₂)
    · exact Or.inl (isSideReversing_comp_reversing hs₁ hs₂)

end NoteInducedIso

end OrientationAndAffineMaps

section TonnetzSymmetryAndWalkCount

/-- Side-preserving vertex permutation `Sum.map σM σm` on `ZMod n ⊕ ZMod n`. -/
def presPerm {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n ⊕ ZMod n) :=
  Equiv.sumCongr σM σm

/-- Side-reversing vertex permutation swapping `Sum.inl` and `Sum.inr` on `ZMod n ⊕ ZMod n`. -/
def revPerm {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n ⊕ ZMod n) where
  toFun
    | Sum.inl r => Sum.inr (σM r)
    | Sum.inr j => Sum.inl (σm j)
  invFun
    | Sum.inl r => Sum.inr (σm.symm r)
    | Sum.inr j => Sum.inl (σM.symm j)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp]
lemma presPerm_inl {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) (r : ZMod n) :
    presPerm σM σm (Sum.inl r) = Sum.inl (σM r) :=
  rfl

@[simp]
lemma presPerm_inr {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) (j : ZMod n) :
    presPerm σM σm (Sum.inr j) = Sum.inr (σm j) :=
  rfl

@[simp]
lemma revPerm_inl {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) (r : ZMod n) :
    revPerm σM σm (Sum.inl r) = Sum.inr (σM r) :=
  rfl

@[simp]
lemma revPerm_inr {n : ℕ} (σM σm : Equiv.Perm (ZMod n)) (j : ZMod n) :
    revPerm σM σm (Sum.inr j) = Sum.inl (σm j) :=
  rfl

/-- Translation by `k : ZMod n` is an orientation-preserving automorphism of `S.tonnetzGraph`. -/
def shiftTonnetz {n : ℕ} (S : HarmonicSystem n) (k : ZMod n) :
    S.tonnetzGraph ≃g S.tonnetzGraph where
  toEquiv := presPerm (Equiv.addRight k) (Equiv.addRight k)
  map_rel_iff' {u v} := by
    have hiff : ∀ r j : ZMod n,
        (j + k = r + k ∨ j + k = r + k + S.t ∨ j + k = r + k - S.s) ↔
        (j = r ∨ j = r + S.t ∨ j = r - S.s) := by
      intro r j
      constructor <;> rintro (h | h | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    cases u with
    | inl r => cases v with | inl _ => simp | inr j => exact hiff r j
    | inr j => cases v with | inl r => exact hiff r j | inr _ => simp

@[simp]
lemma shiftTonnetz_inl {n : ℕ} (S : HarmonicSystem n) (k r : ZMod n) :
    shiftTonnetz S k (Sum.inl r) = Sum.inl (r + k) :=
  rfl

@[simp]
lemma shiftTonnetz_inr {n : ℕ} (S : HarmonicSystem n) (k j : ZMod n) :
    shiftTonnetz S k (Sum.inr j) = Sum.inr (j + k) :=
  rfl

/-- Negation flip `Sum.inl r ↔ Sum.inr (-r)` is an orientation-reversing automorphism of
`S.tonnetzGraph` for every harmonic system `S`. -/
def negFlipTonnetz {n : ℕ} (S : HarmonicSystem n) :
    S.tonnetzGraph ≃g S.tonnetzGraph where
  toEquiv := revPerm (Equiv.neg (ZMod n)) (Equiv.neg (ZMod n))
  map_rel_iff' {u v} := by
    have hiff : ∀ r j : ZMod n,
        (-r = -j ∨ -r = -j + S.t ∨ -r = -j - S.s) ↔
        (j = r ∨ j = r + S.t ∨ j = r - S.s) := by
      intro r j
      constructor <;> rintro (h | h | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    cases u with
    | inl r => cases v with | inl _ => simp | inr j => exact hiff r j
    | inr j => cases v with | inl r => exact hiff r j | inr _ => simp

@[simp]
lemma negFlipTonnetz_inl {n : ℕ} (S : HarmonicSystem n) (r : ZMod n) :
    negFlipTonnetz S (Sum.inl r) = Sum.inr (-r) :=
  rfl

@[simp]
lemma negFlipTonnetz_inr {n : ℕ} (S : HarmonicSystem n) (j : ZMod n) :
    negFlipTonnetz S (Sum.inr j) = Sum.inl (-j) :=
  rfl

/-- Vertex transitivity of `S.tonnetzGraph`: any isomorphism
`ψ : S₁.tonnetzGraph ≃g S₂.tonnetzGraph` can be adjusted on the target so that `Sum.inl 0` maps
to `Sum.inl 0`. -/
theorem exists_tonnetzIso_map_zero {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (h : Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph)) :
    ∃ ψ : S₁.tonnetzGraph ≃g S₂.tonnetzGraph, ψ (Sum.inl 0) = Sum.inl 0 := by
  obtain ⟨ψ⟩ := h
  cases h0 : ψ (Sum.inl 0) with
  | inl k =>
    refine ⟨ψ.trans (shiftTonnetz S₂ (-k)), ?_⟩
    simp [h0]
  | inr k =>
    refine ⟨(ψ.trans (negFlipTonnetz S₂)).trans (shiftTonnetz S₂ k), ?_⟩
    simp [h0]

/-- Explicit 3-element Tonnetz neighbor Finset `{m_r, m_{r+t}, m_{r-s}}` /
`{M_j, M_{j-t}, M_{j+s}}`. -/
def tonnetzNbrs {n : ℕ} (S : HarmonicSystem n) :
    ZMod n ⊕ ZMod n → Finset (ZMod n ⊕ ZMod n)
  | Sum.inl r => {Sum.inr r, Sum.inr (r + S.t), Sum.inr (r - S.s)}
  | Sum.inr j => {Sum.inl j, Sum.inl (j - S.t), Sum.inl (j + S.s)}

/-- Evaluates `tonnetzNbrs S` at a major chord vertex `Sum.inl r`. -/
lemma tonnetzNbrs_inl {n : ℕ} (S : HarmonicSystem n) (r : ZMod n) :
    tonnetzNbrs S (Sum.inl r) = {Sum.inr r, Sum.inr (r + S.t), Sum.inr (r - S.s)} :=
  rfl

/-- Evaluates `tonnetzNbrs S` at a minor chord vertex `Sum.inr j`. -/
lemma tonnetzNbrs_inr {n : ℕ} (S : HarmonicSystem n) (j : ZMod n) :
    tonnetzNbrs S (Sum.inr j) = {Sum.inl j, Sum.inl (j - S.t), Sum.inl (j + S.s)} :=
  rfl

/-- `S.tonnetzGraph.neighborFinset u` coincides with `tonnetzNbrs S u`. -/
lemma tonnetzNbrs_eq_neighborFinset {n : ℕ} [NeZero n] (S : HarmonicSystem n)
    (u : ZMod n ⊕ ZMod n) :
    S.tonnetzGraph.neighborFinset u = tonnetzNbrs S u := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases u with
  | inl r =>
    cases v with
    | inl _ => simp [tonnetzNbrs]
    | inr j => simp [tonnetzNbrs]
  | inr j =>
    cases v with
    | inl r =>
      simp only [HarmonicSystem.tonnetzGraph_adj_inr_inl, tonnetzNbrs,
        Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
      constructor <;> rintro (h | h | h)
      · left; exact h.symm
      · right; left; linear_combination -h
      · right; right; linear_combination -h
      · left; exact h.symm
      · right; left; linear_combination -h
      · right; right; linear_combination -h
    | inr _ => simp [tonnetzNbrs]

/-- Number of walks of exact length `k` from `u` to `v` in a finite graph `G`. -/
def walkCountGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w ∈ G.neighborFinset u, walkCountGraph G k w v

/-- Graph isomorphisms preserve exact-length walk counts between corresponding vertices. -/
lemma walkCountGraph_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (ψ : G₁ ≃g G₂) (k : ℕ) (u v : V₁) :
    walkCountGraph G₂ k (ψ u) (ψ v) = walkCountGraph G₁ k u v := by
  induction k generalizing u with
  | zero => simp [walkCountGraph, ψ.injective.eq_iff]
  | succ k ih =>
    simp only [walkCountGraph]
    have hmap : G₂.neighborFinset (ψ u) = (G₁.neighborFinset u).map ψ.toEquiv.toEmbedding := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hy
        refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
        have := ψ.symm.map_rel_iff.mpr hy
        simpa using this
      · rintro ⟨x, hx, rfl⟩
        exact ψ.map_rel_iff.mpr hx
    rw [hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ ih x

/-- `walkCountGraph G k u v` is positive iff there exists a `G.Walk u v` of length `k`. -/
lemma walkCountGraph_pos_iff_nonempty_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ k u v, 0 < walkCountGraph G k u v ↔ ∃ w : G.Walk u v, w.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v
    by_cases h : u = v
    · subst h
      simp only [walkCountGraph, ↓reduceIte, Nat.zero_lt_one, true_iff]
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · simp only [walkCountGraph, h, ↓reduceIte, lt_self_iff_false, false_iff, not_exists]
      intro w hw
      exact h (SimpleGraph.Walk.eq_of_length_eq_zero hw)
  | succ k ih =>
    intro u v
    simp only [walkCountGraph, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
    constructor
    · rintro ⟨w, hwmem, hpos⟩
      obtain ⟨p, hp⟩ := (ih w v).mp hpos
      exact ⟨SimpleGraph.Walk.cons ((SimpleGraph.mem_neighborFinset G u w).mp hwmem) p,
        by simp [hp]⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ u' v' hadj p =>
        refine ⟨u', (SimpleGraph.mem_neighborFinset G u u').mpr hadj, (ih u' v).mpr ⟨p, ?_⟩⟩
        simp only [SimpleGraph.Walk.length_cons, Nat.succ.injEq] at hw
        exact hw

/-- Computable 3-element Tonnetz neighbor list for fast kernel evaluation when `{r, r+t, r-s}` has
three distinct elements. -/
def tonnetzList3 {n : ℕ} (S : HarmonicSystem n) : ZMod n ⊕ ZMod n → List (ZMod n ⊕ ZMod n)
  | Sum.inl r => [Sum.inr r, Sum.inr (r + S.t), Sum.inr (r - S.s)]
  | Sum.inr j => [Sum.inl j, Sum.inl (j - S.t), Sum.inl (j + S.s)]

/-- Fast recursive walk count on `tonnetzList3 S`. -/
def walkCountList3 {n : ℕ} (S : HarmonicSystem n) :
    ℕ → ZMod n ⊕ ZMod n → ZMod n ⊕ ZMod n → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => match tonnetzList3 S u with
    | [w1, w2, w3] => walkCountList3 S k w1 v + walkCountList3 S k w2 v + walkCountList3 S k w3 v
    | _ => 0

/-- When `t`, `-s`, and `0` are pairwise distinct, `walkCountGraph S.tonnetzGraph` agrees with
the fast list recursion `walkCountList3 S`. -/
lemma walkCountList3_eq_walkCountGraph {n : ℕ} [NeZero n] (S : HarmonicSystem n)
    (h1 : S.t ≠ 0) (h2 : -S.s ≠ 0) (h3 : S.t ≠ -S.s) :
    ∀ k u v, walkCountGraph S.tonnetzGraph k u v = walkCountList3 S k u v := by
  have hsum : ∀ u (f : ZMod n ⊕ ZMod n → ℕ),
      ∑ w ∈ S.tonnetzGraph.neighborFinset u, f w =
        match tonnetzList3 S u with
        | [w1, w2, w3] => f w1 + f w2 + f w3
        | _ => 0 := by
    intro u f
    rw [tonnetzNbrs_eq_neighborFinset]
    cases u with
    | inl r =>
      have ha : Sum.inr r ∉ ({Sum.inr (r + S.t), Sum.inr (r - S.s)} :
          Finset (ZMod n ⊕ ZMod n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, not_or]
        exact ⟨fun he ↦ h1 (by linear_combination -he),
          fun he ↦ h2 (by linear_combination -he)⟩
      have hb : Sum.inr (r + S.t) ∉ ({Sum.inr (r - S.s)} : Finset (ZMod n ⊕ ZMod n)) := by
        simp only [Finset.mem_singleton, Sum.inr.injEq]
        intro he; exact h3 (by linear_combination he)
      simp only [tonnetzNbrs, tonnetzList3]
      rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
      ring
    | inr j =>
      have ha : Sum.inl j ∉ ({Sum.inl (j - S.t), Sum.inl (j + S.s)} :
          Finset (ZMod n ⊕ ZMod n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, not_or]
        exact ⟨fun he ↦ h1 (by linear_combination he),
          fun he ↦ h2 (by linear_combination he)⟩
      have hb : Sum.inl (j - S.t) ∉ ({Sum.inl (j + S.s)} : Finset (ZMod n ⊕ ZMod n)) := by
        simp only [Finset.mem_singleton, Sum.inl.injEq]
        intro he; exact h3 (by linear_combination -he)
      simp only [tonnetzNbrs, tonnetzList3]
      rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
      ring
  intro k
  induction k with
  | zero => intro u v; rfl
  | succ k ih =>
    intro u v
    simp only [walkCountGraph, walkCountList3]
    rw [hsum u (fun w ↦ walkCountGraph S.tonnetzGraph k w v)]
    cases u <;> simp [tonnetzList3, ih]

/-- Orientation-preserving linear witness check `f(x) = a*x`, `M_r ↦ M_{a*r + cM}`,
`m_j ↦ m_{a*j + cm}` preserving both `chordMap` and `tonnetzGraph`. -/
def isPresWitness {n : ℕ} (S₁ S₂ : HarmonicSystem n) (a cM cm : ZMod n) : Bool :=
  ({0, a * S₁.t, a * S₁.q} : Finset (ZMod n)) == {cM, cM + S₂.t, cM + S₂.q} &&
  ({0, a * S₁.s, a * S₁.q} : Finset (ZMod n)) == {cm, cm + S₂.s, cm + S₂.q} &&
  ({0, a * S₁.t, -(a * S₁.s)} : Finset (ZMod n)) == {cM - cm, cM - cm + S₂.t, cM - cm - S₂.s}

/-- Orientation-reversing linear witness check `f(x) = a*x`, `M_r ↦ m_{a*r + cM}`,
`m_j ↦ M_{a*j + cm}` preserving both `chordMap` and `tonnetzGraph`. -/
def isRevWitness {n : ℕ} (S₁ S₂ : HarmonicSystem n) (a cM cm : ZMod n) : Bool :=
  ({0, a * S₁.t, a * S₁.q} : Finset (ZMod n)) == {cM, cM + S₂.s, cM + S₂.q} &&
  ({0, a * S₁.s, a * S₁.q} : Finset (ZMod n)) == {cm, cm + S₂.t, cm + S₂.q} &&
  ({0, a * S₁.t, -(a * S₁.s)} : Finset (ZMod n)) == {cM - cm, cM - cm - S₂.t, cM - cm + S₂.s}

private lemma triad_shift_mul {n : ℕ} (k x₁ x₂ y₁ y₂ y₃ : ZMod n)
    (h0 : ({0, x₁, x₂} : Finset (ZMod n)) = {y₁, y₂, y₃}) :
    ({k, k + x₁, k + x₂} : Finset (ZMod n)) = {k + y₁, k + y₂, k + y₃} := by
  have h1 : ({k, k + x₁, k + x₂} : Finset (ZMod n)) =
      Finset.image (fun z ↦ k + z) {0, x₁, x₂} := by
    simp [Finset.image_insert, Finset.image_singleton]
  have h2 : ({k + y₁, k + y₂, k + y₃} : Finset (ZMod n)) =
      Finset.image (fun z ↦ k + z) {y₁, y₂, y₃} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [h1, h0, h2]

private lemma witness_edge_step {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    x = 0 ↔ (u : ZMod n) * x = 0 := by
  constructor <;> intro h
  · rw [h, mul_zero]
  · have h' := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h
    simpa [← mul_assoc] using h'

/-- A valid `isPresWitness` check certifies both `AreAffinePreservingEquivalent S₁ S₂` and
an isomorphism of `tonnetzGraph`s. -/
theorem equiv_of_presWitness {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (u : (ZMod n)ˣ) {cM cm : ZMod n}
    (hw : isPresWitness S₁ S₂ (u : ZMod n) cM cm = true) :
    AreAffinePreservingEquivalent S₁ S₂ ∧ Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph) := by
  simp only [isPresWitness, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hM0, hm0⟩, hedge⟩ := hw
  let a : ZMod n := (u : ZMod n)
  let σM : Equiv.Perm (ZMod n) := (NoteAffineMap.mk u cM).toPerm
  let σm : Equiv.Perm (ZMod n) := (NoteAffineMap.mk u cm).toPerm
  let φ := presPerm σM σm
  have hc : IsChordMapInduced S₁ S₂ ⟨u, 0⟩ φ := by
    intro v
    cases v with
    | inl r =>
      have hs := triad_shift_mul (a * r) (a * S₁.t) (a * S₁.q) cM (cM + S₂.t) (cM + S₂.q) hM0
      change Finset.image (fun x ↦ a * x + 0) {r, r + S₁.t, r + S₁.q} =
        {a * r + cM, (a * r + cM) + S₂.t, (a * r + cM) + S₂.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp only [add_zero, mul_add]
      simpa only [add_assoc] using hs
    | inr j =>
      have hs := triad_shift_mul (a * j) (a * S₁.s) (a * S₁.q) cm (cm + S₂.s) (cm + S₂.q) hm0
      change Finset.image (fun x ↦ a * x + 0) {j, j + S₁.s, j + S₁.q} =
        {a * j + cm, (a * j + cm) + S₂.s, (a * j + cm) + S₂.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp only [add_zero, mul_add]
      simpa only [add_assoc] using hs
  have hadj : ∀ r j : ZMod n,
      (a * j + cm = a * r + cM ∨ a * j + cm = (a * r + cM) + S₂.t ∨
        a * j + cm = (a * r + cM) - S₂.s) ↔
      (j = r ∨ j = r + S₁.t ∨ j = r - S₁.s) := by
    intro r j
    have hinj : Function.Injective (fun z : ZMod n ↦ a * z) := by
      intro x y hxy
      have h := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hxy
      simpa [a, ← mul_assoc] using h
    have hset : a * (j - r) ∈ ({0, a * S₁.t, -(a * S₁.s)} : Finset (ZMod n)) ↔
        a * (j - r) ∈ ({cM - cm, cM - cm + S₂.t, cM - cm - S₂.s} : Finset (ZMod n)) := by
      rw [hedge]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hset
    have hL : (j = r ∨ j = r + S₁.t ∨ j = r - S₁.s) ↔
        (a * (j - r) = 0 ∨ a * (j - r) = a * S₁.t ∨ a * (j - r) = -(a * S₁.s)) := by
      have e1 : j = r ↔ a * (j - r) = 0 := by
        rw [sub_eq_zero.symm]; exact witness_edge_step u (j - r)
      have e2 : j = r + S₁.t ↔ a * (j - r) = a * S₁.t := by
        rw [← hinj.eq_iff]; constructor <;> intro h <;> linear_combination h
      have e3 : j = r - S₁.s ↔ a * (j - r) = -(a * S₁.s) := by
        rw [← hinj.eq_iff]; constructor <;> intro h <;> linear_combination h
      exact or_congr e1 (or_congr e2 e3)
    have hR : (a * j + cm = a * r + cM ∨ a * j + cm = (a * r + cM) + S₂.t ∨
        a * j + cm = (a * r + cM) - S₂.s) ↔
        (a * (j - r) = cM - cm ∨ a * (j - r) = cM - cm + S₂.t ∨
          a * (j - r) = cM - cm - S₂.s) := by
      constructor <;> rintro (h | h | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    exact hR.trans (hset.symm.trans hL.symm)
  refine ⟨⟨⟨u, 0⟩, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨{ toEquiv := φ, map_rel_iff' := ?_ }⟩⟩
  intro x y
  cases x with
  | inl r => cases y with | inl _ => simp [φ] | inr j => exact hadj r j
  | inr j => cases y with | inl r => exact hadj r j | inr _ => simp [φ]

/-- A valid `isRevWitness` check certifies both `AreAffineReversingEquivalent S₁ S₂` and
an isomorphism of `tonnetzGraph`s. -/
theorem equiv_of_revWitness {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (u : (ZMod n)ˣ) {cM cm : ZMod n}
    (hw : isRevWitness S₁ S₂ (u : ZMod n) cM cm = true) :
    AreAffineReversingEquivalent S₁ S₂ ∧ Nonempty (S₁.tonnetzGraph ≃g S₂.tonnetzGraph) := by
  simp only [isRevWitness, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hM0, hm0⟩, hedge⟩ := hw
  let a : ZMod n := (u : ZMod n)
  let σM : Equiv.Perm (ZMod n) := (NoteAffineMap.mk u cM).toPerm
  let σm : Equiv.Perm (ZMod n) := (NoteAffineMap.mk u cm).toPerm
  let φ := revPerm σM σm
  have hc : IsChordMapInduced S₁ S₂ ⟨u, 0⟩ φ := by
    intro v
    cases v with
    | inl r =>
      have hs := triad_shift_mul (a * r) (a * S₁.t) (a * S₁.q) cM (cM + S₂.s) (cM + S₂.q) hM0
      change Finset.image (fun x ↦ a * x + 0) {r, r + S₁.t, r + S₁.q} =
        {a * r + cM, (a * r + cM) + S₂.s, (a * r + cM) + S₂.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp only [add_zero, mul_add]
      simpa only [add_assoc] using hs
    | inr j =>
      have hs := triad_shift_mul (a * j) (a * S₁.s) (a * S₁.q) cm (cm + S₂.t) (cm + S₂.q) hm0
      change Finset.image (fun x ↦ a * x + 0) {j, j + S₁.s, j + S₁.q} =
        {a * j + cm, (a * j + cm) + S₂.t, (a * j + cm) + S₂.q}
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp only [add_zero, mul_add]
      simpa only [add_assoc] using hs
  have hadj : ∀ r j : ZMod n,
      (a * r + cM = a * j + cm ∨ a * r + cM = (a * j + cm) + S₂.t ∨
        a * r + cM = (a * j + cm) - S₂.s) ↔
      (j = r ∨ j = r + S₁.t ∨ j = r - S₁.s) := by
    intro r j
    have hinj : Function.Injective (fun z : ZMod n ↦ a * z) := by
      intro x y hxy
      have h := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hxy
      simpa [a, ← mul_assoc] using h
    have hset : a * (j - r) ∈ ({0, a * S₁.t, -(a * S₁.s)} : Finset (ZMod n)) ↔
        a * (j - r) ∈ ({cM - cm, cM - cm - S₂.t, cM - cm + S₂.s} : Finset (ZMod n)) := by
      rw [hedge]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hset
    have hL : (j = r ∨ j = r + S₁.t ∨ j = r - S₁.s) ↔
        (a * (j - r) = 0 ∨ a * (j - r) = a * S₁.t ∨ a * (j - r) = -(a * S₁.s)) := by
      have e1 : j = r ↔ a * (j - r) = 0 := by
        rw [sub_eq_zero.symm]; exact witness_edge_step u (j - r)
      have e2 : j = r + S₁.t ↔ a * (j - r) = a * S₁.t := by
        rw [← hinj.eq_iff]; constructor <;> intro h <;> linear_combination h
      have e3 : j = r - S₁.s ↔ a * (j - r) = -(a * S₁.s) := by
        rw [← hinj.eq_iff]; constructor <;> intro h <;> linear_combination h
      exact or_congr e1 (or_congr e2 e3)
    have hR : (a * r + cM = a * j + cm ∨ a * r + cM = (a * j + cm) + S₂.t ∨
        a * r + cM = (a * j + cm) - S₂.s) ↔
        (a * (j - r) = cM - cm ∨ a * (j - r) = cM - cm - S₂.t ∨
          a * (j - r) = cM - cm + S₂.s) := by
      constructor <;> rintro (h | h | h)
      · left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
      · left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
    exact hR.trans (hset.symm.trans hL.symm)
  refine ⟨⟨⟨u, 0⟩, φ, hc, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨{ toEquiv := φ, map_rel_iff' := ?_ }⟩⟩
  intro x y
  cases x with
  | inl r => cases y with | inl _ => simp [φ] | inr j => exact hadj r j
  | inr j => cases y with | inl r => exact hadj r j | inr _ => simp [φ]

/-- A valid `isPresWitness` record induces an explicit `IsChordMapInduced` witness via
`f(x) = u * x` and `presPerm`. -/
theorem chord_of_presWitness {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (u : (ZMod n)ˣ) {cM cm : ZMod n}
    (hw : isPresWitness S₁ S₂ (u : ZMod n) cM cm = true) :
    IsChordMapInduced S₁ S₂ ⟨u, 0⟩
      (presPerm (NoteAffineMap.mk u cM).toPerm (NoteAffineMap.mk u cm).toPerm) := by
  simp only [isPresWitness, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hM0, hm0⟩, _⟩ := hw
  intro v
  cases v with
  | inl r =>
    have hs := triad_shift_mul ((u : ZMod n) * r) ((u : ZMod n) * S₁.t)
      ((u : ZMod n) * S₁.q) cM (cM + S₂.t) (cM + S₂.q) hM0
    change Finset.image (fun x ↦ (u : ZMod n) * x + 0) {r, r + S₁.t, r + S₁.q} =
      {(u : ZMod n) * r + cM, ((u : ZMod n) * r + cM) + S₂.t,
        ((u : ZMod n) * r + cM) + S₂.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add]
    simpa only [add_assoc] using hs
  | inr j =>
    have hs := triad_shift_mul ((u : ZMod n) * j) ((u : ZMod n) * S₁.s)
      ((u : ZMod n) * S₁.q) cm (cm + S₂.s) (cm + S₂.q) hm0
    change Finset.image (fun x ↦ (u : ZMod n) * x + 0) {j, j + S₁.s, j + S₁.q} =
      {(u : ZMod n) * j + cm, ((u : ZMod n) * j + cm) + S₂.s,
        ((u : ZMod n) * j + cm) + S₂.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add]
    simpa only [add_assoc] using hs

/-- A valid `isRevWitness` record induces an explicit `IsChordMapInduced` witness via
`f(x) = u * x` and `revPerm`. -/
theorem chord_of_revWitness {n : ℕ} {S₁ S₂ : HarmonicSystem n}
    (u : (ZMod n)ˣ) {cM cm : ZMod n}
    (hw : isRevWitness S₁ S₂ (u : ZMod n) cM cm = true) :
    IsChordMapInduced S₁ S₂ ⟨u, 0⟩
      (revPerm (NoteAffineMap.mk u cM).toPerm (NoteAffineMap.mk u cm).toPerm) := by
  simp only [isRevWitness, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hM0, hm0⟩, _⟩ := hw
  intro v
  cases v with
  | inl r =>
    have hs := triad_shift_mul ((u : ZMod n) * r) ((u : ZMod n) * S₁.t)
      ((u : ZMod n) * S₁.q) cM (cM + S₂.s) (cM + S₂.q) hM0
    change Finset.image (fun x ↦ (u : ZMod n) * x + 0) {r, r + S₁.t, r + S₁.q} =
      {(u : ZMod n) * r + cM, ((u : ZMod n) * r + cM) + S₂.s,
        ((u : ZMod n) * r + cM) + S₂.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add]
    simpa only [add_assoc] using hs
  | inr j =>
    have hs := triad_shift_mul ((u : ZMod n) * j) ((u : ZMod n) * S₁.s)
      ((u : ZMod n) * S₁.q) cm (cm + S₂.t) (cm + S₂.q) hm0
    change Finset.image (fun x ↦ (u : ZMod n) * x + 0) {j, j + S₁.s, j + S₁.q} =
      {(u : ZMod n) * j + cm, ((u : ZMod n) * j + cm) + S₂.t,
        ((u : ZMod n) * j + cm) + S₂.q}
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    simp only [add_zero, mul_add]
    simpa only [add_assoc] using hs

end TonnetzSymmetryAndWalkCount

end Papers.arxiv_2605_25649
