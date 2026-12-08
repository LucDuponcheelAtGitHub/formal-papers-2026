module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.DirectedCliqueWidth

/-!
# Monadic Second-Order Logic (`MSO₁`) on Digraphs

This module formalizes monadic second-order logic with vertex-set quantification (`MSO₁`) over
directed graphs `Digraph V` under standard Lean axioms, together with binary formula encodings and
explicit `MSO₁` sentences for proper `k`-colorability:

1. **Syntax and semantics**: `PaperLib.GraphMSO.Formula m n` with `m` free first-order (vertex)
   variables in `Fin m` and `n` free monadic second-order (vertex-set) variables in `Fin n`,
   atomic predicates `eq`, `adj`, and `mem`, Boolean connectives, existential/universal vertex and
   set quantifiers, `PaperLib.GraphMSO.Sentence`, `PaperLib.GraphMSO.Formula.size`, and
   `PaperLib.GraphMSO.Formula.Realize` on `Digraph V`.
2. **Isomorphism invariance**: `PaperLib.GraphMSO.Formula.realize_digraphIso_iff` and
   `PaperLib.GraphMSO.Sentence.realize_digraphIso_iff`.
3. **Binary encoding of formulas and sentences**: injective Gödel/prefix bit-list encodings
   `PaperLib.GraphMSO.encFormula` and `PaperLib.GraphMSO.encSentence`.
4. **Definability of `k`-coloring**: explicit `MSO₁` sentences
   `PaperLib.GraphMSO.digraphColorable k` (proper `k`-coloring of a digraph) and
   `PaperLib.GraphMSO.mixedEncodedColorable k` (proper `k`-coloring of a mixed graph encoded via
   symmetric edges `D(x,y) ∧ D(y,x)` and strict arcs `D(x,y) ∧ ¬ D(y,x)`), with semantic
   equivalence theorems and linear/quadratic formula-size bounds in `k`.

## Main definitions

* `PaperLib.GraphMSO.Formula`, `PaperLib.GraphMSO.Sentence`: `MSO₁` formulas and sentences.
* `PaperLib.GraphMSO.Formula.Realize`, `PaperLib.GraphMSO.Sentence.Realize`: satisfaction on
  `Digraph V`.
* `PaperLib.GraphMSO.Formula.size`: syntactic size of an `MSO₁` formula.
* `PaperLib.GraphMSO.encFormula`, `PaperLib.GraphMSO.encSentence`: injective binary encodings.
* `PaperLib.GraphMSO.digraphColorable`, `PaperLib.GraphMSO.mixedEncodedColorable`: `MSO₁` sentences
  expressing `k`-coloring and mixed-graph `k`-coloring on encoded digraphs.

## Main results

* `PaperLib.GraphMSO.Sentence.realize_digraphIso_iff`: `MSO₁` truth is invariant under
  `PaperLib.Digraph.DigraphIso`.
* `PaperLib.GraphMSO.realize_digraphColorable_iff`: `(digraphColorable k).Realize D` holds iff
  `∃ c : V → Fin k, ∀ u v, D.Adj u v → c u ≠ c v`.
* `PaperLib.GraphMSO.realize_mixedEncodedColorable_iff`: `(mixedEncodedColorable k).Realize D`
  holds iff `∃ c : V → Fin k`, symmetric arcs get distinct colors and one-way arcs strictly
  increase color.

## References

* B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretical Approach*, Encyclopedia of Mathematics and its Applications, vol. 138,
  Cambridge University Press, 2012, ISBN `978-0-521-89833-1`.
* L. Libkin, *Elements of Finite Model Theory*, Springer, 2004,
  `doi:10.1007/978-3-662-07003-1`.
-/

public section

namespace PaperLib.GraphMSO

open PaperLib.Digraph Turing.MultiTapeTM

/-- Formulas of monadic second-order logic (`MSO₁`) over directed graphs, with `m` free vertex
variables (`Fin m`) and `n` free vertex-set variables (`Fin n`). Quantifiers bind `Fin.last`. -/
inductive Formula : ℕ → ℕ → Type
  | eq {m n : ℕ} (x y : Fin m) : Formula m n
  | adj {m n : ℕ} (x y : Fin m) : Formula m n
  | mem {m n : ℕ} (x : Fin m) (X : Fin n) : Formula m n
  | falsum {m n : ℕ} : Formula m n
  | imp {m n : ℕ} (φ ψ : Formula m n) : Formula m n
  | ex {m n : ℕ} (φ : Formula (m + 1) n) : Formula m n
  | exSet {m n : ℕ} (φ : Formula m (n + 1)) : Formula m n
  deriving DecidableEq

/-- An `MSO₁` sentence is a formula with zero free vertex and set variables. -/
abbrev Sentence : Type := Formula 0 0

namespace Formula

/-- Syntactic size (number of AST nodes) of an `MSO₁` formula. -/
@[expose] def size : {m n : ℕ} → Formula m n → ℕ
  | _, _, .eq _ _ => 1
  | _, _, .adj _ _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .falsum => 1
  | _, _, .imp φ ψ => 1 + φ.size + ψ.size
  | _, _, .ex φ => 1 + φ.size
  | _, _, .exSet φ => 1 + φ.size

/-- Satisfaction of an `MSO₁` formula in a digraph `D : Digraph V` under vertex assignment
`v : Fin m → V` and vertex-set assignment `S : Fin n → Set V`. -/
def Realize {V : Type*} (D : Digraph V) :
    {m n : ℕ} → Formula m n → (Fin m → V) → (Fin n → Set V) → Prop
  | _, _, .eq x y, v, _ => v x = v y
  | _, _, .adj x y, v, _ => D.Adj (v x) (v y)
  | _, _, .mem x X, v, S => v x ∈ S X
  | _, _, .falsum, _, _ => False
  | _, _, .imp φ ψ, v, S => Realize D φ v S → Realize D ψ v S
  | _, _, .ex φ, v, S => ∃ x : V, Realize D φ (Fin.snoc v x) S
  | _, _, .exSet φ, v, S => ∃ A : Set V, Realize D φ v (Fin.snoc S A)

@[simp]
theorem realize_eq {V : Type*} (D : Digraph V) {m n : ℕ} (x y : Fin m)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.eq x y) v S ↔ v x = v y := by rfl

@[simp]
theorem realize_adj {V : Type*} (D : Digraph V) {m n : ℕ} (x y : Fin m)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.adj x y) v S ↔ D.Adj (v x) (v y) := by rfl

@[simp]
theorem realize_mem {V : Type*} (D : Digraph V) {m n : ℕ} (x : Fin m) (X : Fin n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.mem x X) v S ↔ v x ∈ S X := by rfl

@[simp]
theorem realize_falsum {V : Type*} (D : Digraph V) {m n : ℕ}
    (v : Fin m → V) (S : Fin n → Set V) :
    ¬ Realize D .falsum v S := by intro h; exact h

@[simp]
theorem realize_imp {V : Type*} (D : Digraph V) {m n : ℕ} (φ ψ : Formula m n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.imp φ ψ) v S ↔ (Realize D φ v S → Realize D ψ v S) := by rfl

theorem realize_ex {V : Type*} (D : Digraph V) {m n : ℕ} (φ : Formula (m + 1) n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.ex φ) v S ↔ ∃ x : V, Realize D φ (Fin.snoc v x) S := by rfl

theorem realize_exSet {V : Type*} (D : Digraph V) {m n : ℕ} (φ : Formula m (n + 1))
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (.exSet φ) v S ↔ ∃ A : Set V, Realize D φ v (Fin.snoc S A) := by rfl

/-- Logical negation `¬ φ`. -/
@[expose] def not {m n : ℕ} (φ : Formula m n) : Formula m n := .imp φ .falsum

/-- Truth `⊤`. -/
@[expose] def verum {m n : ℕ} : Formula m n := not .falsum

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def and {m n : ℕ} (φ ψ : Formula m n) : Formula m n := not (.imp φ (not ψ))

/-- Disjunction `φ ∨ ψ`. -/
@[expose] def or {m n : ℕ} (φ ψ : Formula m n) : Formula m n := .imp (not φ) ψ

/-- Universal vertex quantification `∀ x, φ`. -/
@[expose] def all {m n : ℕ} (φ : Formula (m + 1) n) : Formula m n := not (.ex (not φ))

/-- Universal vertex-set quantification `∀ X, φ`. -/
@[expose] def allSet {m n : ℕ} (φ : Formula m (n + 1)) : Formula m n := not (.exSet (not φ))

/-- Iterated existential quantification over `k` vertex sets. -/
@[expose] def exSetMany : {m : ℕ} → (k : ℕ) → Formula m k → Formula m 0
  | _, 0, φ => φ
  | _, k + 1, φ => exSetMany k (.exSet φ)

/-- Finite conjunction over a list of formulas. -/
@[expose] def conjList {m n : ℕ} : List (Formula m n) → Formula m n
  | [] => verum
  | φ :: rest => and φ (conjList rest)

/-- Finite disjunction over a list of formulas. -/
@[expose] def disjList {m n : ℕ} : List (Formula m n) → Formula m n
  | [] => .falsum
  | φ :: rest => or φ (disjList rest)

@[simp]
theorem realize_not {V : Type*} (D : Digraph V) {m n : ℕ} (φ : Formula m n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (not φ) v S ↔ ¬ Realize D φ v S := by rfl

@[simp]
theorem realize_verum {V : Type*} (D : Digraph V) {m n : ℕ}
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D verum v S := by intro h; exact h

@[simp]
theorem realize_and {V : Type*} (D : Digraph V) {m n : ℕ} (φ ψ : Formula m n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (and φ ψ) v S ↔ Realize D φ v S ∧ Realize D ψ v S := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp]
theorem realize_or {V : Type*} (D : Digraph V) {m n : ℕ} (φ ψ : Formula m n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (or φ ψ) v S ↔ Realize D φ v S ∨ Realize D ψ v S := by
  simp only [or, realize_imp, realize_not]
  tauto

theorem realize_all {V : Type*} (D : Digraph V) {m n : ℕ} (φ : Formula (m + 1) n)
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (all φ) v S ↔ ∀ x : V, Realize D φ (Fin.snoc v x) S := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

theorem realize_allSet {V : Type*} (D : Digraph V) {m n : ℕ} (φ : Formula m (n + 1))
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (allSet φ) v S ↔ ∀ A : Set V, Realize D φ v (Fin.snoc S A) := by
  simp only [allSet, realize_not, realize_exSet, not_exists, not_not]

theorem realize_conjList {V : Type*} (D : Digraph V) {m n : ℕ} (L : List (Formula m n))
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (conjList L) v S ↔ ∀ φ ∈ L, Realize D φ v S := by
  induction L with
  | nil => simp [conjList]
  | cons φ rest ih => simp [conjList, ih]

theorem realize_disjList {V : Type*} (D : Digraph V) {m n : ℕ} (L : List (Formula m n))
    (v : Fin m → V) (S : Fin n → Set V) :
    Realize D (disjList L) v S ↔ ∃ φ ∈ L, Realize D φ v S := by
  induction L with
  | nil => simp [disjList]
  | cons φ rest ih => simp [disjList, ih]

/-- Semantics of `exSetMany k φ` as existential quantification over `Fin k → Set V`. -/
theorem realize_exSetMany {V : Type*} (D : Digraph V) {m k : ℕ} (φ : Formula m k)
    (v : Fin m → V) (S : Fin 0 → Set V) :
    Realize D (exSetMany k φ) v S ↔ ∃ T : Fin k → Set V, Realize D φ v T := by
  suffices ∀ (j : ℕ) {r : ℕ} (ψ : Formula m r) (hjr : r = j) (S₀ : Fin 0 → Set V),
      Realize D (hjr ▸ ψ |> exSetMany j) v S₀ ↔ ∃ T : Fin j → Set V, Realize D ψ v (hjr ▸ T) by
    simpa using this k φ rfl S
  intro j
  induction j with
  | zero =>
    intro r ψ hjr S₀
    subst hjr
    exact ⟨fun h ↦ ⟨S₀, h⟩, fun ⟨T, hT⟩ ↦ Subsingleton.elim T S₀ ▸ hT⟩
  | succ j ih =>
    intro r ψ hjr S₀
    subst hjr
    simp only [exSetMany]
    rw [ih (.exSet ψ) rfl S₀]
    constructor
    · rintro ⟨T₀, h⟩
      rw [realize_exSet] at h
      obtain ⟨A, hA⟩ := h
      exact ⟨Fin.snoc T₀ A, hA⟩
    · rintro ⟨T, hT⟩
      refine ⟨Fin.init T, ?_⟩
      rw [realize_exSet]
      refine ⟨T (Fin.last j), ?_⟩
      simpa only [Fin.snoc_init_self] using hT

/-- Isomorphism invariance of `Formula.Realize`. -/
theorem realize_digraphIso_iff {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (iso : DigraphIso D₁ D₂) :
    ∀ {m n : ℕ} (φ : Formula m n) (v : Fin m → V) (S : Fin n → Set V),
      Realize D₂ φ (iso.toEquiv ∘ v) (fun i ↦ iso.toEquiv '' S i) ↔ Realize D₁ φ v S
  | _, _, .eq x y, v, _ => iso.toEquiv.injective.eq_iff
  | _, _, .adj x y, v, _ => iso.map_adj_iff
  | _, _, .mem x X, v, S => by simp [Realize]
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .imp φ ψ, v, S =>
      imp_congr (realize_digraphIso_iff iso φ v S) (realize_digraphIso_iff iso ψ v S)
  | m, _, .ex φ, v, S => by
      simp only [realize_ex]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨iso.toEquiv.symm w, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨iso.toEquiv x, ?_⟩⟩
      · have hsnoc : Fin.snoc (α := fun _ ↦ W) (iso.toEquiv ∘ v) w =
            iso.toEquiv ∘ Fin.snoc (α := fun _ ↦ V) v (iso.toEquiv.symm w) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        rw [hsnoc] at hw
        exact (realize_digraphIso_iff iso φ _ S).mp hw
      · have hsnoc : Fin.snoc (α := fun _ ↦ W) (iso.toEquiv ∘ v) (iso.toEquiv x) =
            iso.toEquiv ∘ Fin.snoc (α := fun _ ↦ V) v x := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        rw [hsnoc]
        exact (realize_digraphIso_iff iso φ _ S).mpr hx
  | _, n, .exSet φ, v, S => by
      simp only [realize_exSet]
      refine ⟨fun ⟨B, hB⟩ ↦ ⟨iso.toEquiv ⁻¹' B, ?_⟩, fun ⟨A, hA⟩ ↦ ⟨iso.toEquiv '' A, ?_⟩⟩
      · have hsnoc : Fin.snoc (α := fun _ ↦ Set W) (fun i ↦ iso.toEquiv '' S i) B =
            fun i ↦ iso.toEquiv '' Fin.snoc (α := fun _ ↦ Set V) S (iso.toEquiv ⁻¹' B) i := by
          ext i w
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [iso.toEquiv.image_preimage]
          · simp
        rw [hsnoc] at hB
        exact (realize_digraphIso_iff iso φ v _).mp hB
      · have hsnoc : Fin.snoc (α := fun _ ↦ Set W) (fun i ↦ iso.toEquiv '' S i) (iso.toEquiv '' A) =
            fun i ↦ iso.toEquiv '' Fin.snoc (α := fun _ ↦ Set V) S A i := by
          ext i w
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        rw [hsnoc]
        exact (realize_digraphIso_iff iso φ v _).mpr hA

end Formula

namespace Sentence

/-- Satisfaction of an `MSO₁` sentence in a digraph `D`. -/
@[expose]
def Realize {V : Type*} (D : Digraph V) (φ : Sentence) : Prop :=
  Formula.Realize D φ Fin.elim0 Fin.elim0

/-- Digraph isomorphisms preserve `Sentence.Realize`. -/
theorem realize_digraphIso_iff {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (iso : DigraphIso D₁ D₂) (φ : Sentence) :
    Realize D₂ φ ↔ Realize D₁ φ := by
  unfold Realize
  have hv : (iso.toEquiv ∘ (Fin.elim0 : Fin 0 → V)) = Fin.elim0 := funext fun i ↦ i.elim0
  have hS : (fun i : Fin 0 ↦ iso.toEquiv '' (Fin.elim0 : Fin 0 → Set V) i) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  simpa only [hv, hS] using Formula.realize_digraphIso_iff iso φ Fin.elim0 Fin.elim0

end Sentence

/-! ### Prefix-free Polish-notation encoding of `MSO₁` formulas and sentences -/

section Encoding

/-- Serializes `Formula m n` as a prefix Polish list of `(tag, a, b)` triples in `ℕ × ℕ × ℕ`. -/
@[expose] def encodeTokens : {m n : ℕ} → Formula m n → List (ℕ × ℕ × ℕ)
  | _, _, .eq x y => [(0, x.1, y.1)]
  | _, _, .adj x y => [(1, x.1, y.1)]
  | _, _, .mem x X => [(2, x.1, X.1)]
  | _, _, .falsum => [(3, 0, 0)]
  | _, _, .imp φ ψ => (4, 0, 0) :: (encodeTokens φ ++ encodeTokens ψ)
  | _, _, .ex φ => (5, 0, 0) :: encodeTokens φ
  | _, _, .exSet φ => (6, 0, 0) :: encodeTokens φ

private theorem encodeTokens_append_inj :
    ∀ {m n : ℕ} (φ₁ φ₂ : Formula m n) (rest₁ rest₂ : List (ℕ × ℕ × ℕ)),
      encodeTokens φ₁ ++ rest₁ = encodeTokens φ₂ ++ rest₂ → φ₁ = φ₂ ∧ rest₁ = rest₂
  | _, _, .eq x₁ y₁, .eq x₂ y₂, r₁, r₂, h => by
      simp only [encodeTokens, List.singleton_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [Fin.ext h.1.2.1, Fin.ext h.1.2.2], h.2⟩
  | _, _, .adj x₁ y₁, .adj x₂ y₂, r₁, r₂, h => by
      simp only [encodeTokens, List.singleton_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [Fin.ext h.1.2.1, Fin.ext h.1.2.2], h.2⟩
  | _, _, .mem x₁ X₁, .mem x₂ X₂, r₁, r₂, h => by
      simp only [encodeTokens, List.singleton_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [Fin.ext h.1.2.1, Fin.ext h.1.2.2], h.2⟩
  | _, _, .falsum, .falsum, r₁, r₂, h => by
      simp only [encodeTokens, List.singleton_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
  | _, _, .imp φ₁ ψ₁, .imp φ₂ ψ₂, r₁, r₂, h => by
      simp only [encodeTokens, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := encodeTokens_append_inj φ₁ φ₂ _ _ h.2
      obtain ⟨rfl, rfl⟩ := encodeTokens_append_inj ψ₁ ψ₂ _ _ h'
      exact ⟨rfl, rfl⟩
  | _, _, .ex φ₁, .ex φ₂, r₁, r₂, h => by
      simp only [encodeTokens, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := encodeTokens_append_inj φ₁ φ₂ _ _ h.2
      exact ⟨rfl, rfl⟩
  | _, _, .exSet φ₁, .exSet φ₂, r₁, r₂, h => by
      simp only [encodeTokens, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := encodeTokens_append_inj φ₁ φ₂ _ _ h.2
      exact ⟨rfl, rfl⟩
  | _, _, .eq _ _, .adj _ _, _, _, h
  | _, _, .eq _ _, .mem _ _, _, _, h
  | _, _, .eq _ _, .falsum, _, _, h
  | _, _, .eq _ _, .imp _ _, _, _, h
  | _, _, .eq _ _, .ex _, _, _, h
  | _, _, .eq _ _, .exSet _, _, _, h
  | _, _, .adj _ _, .eq _ _, _, _, h
  | _, _, .adj _ _, .mem _ _, _, _, h
  | _, _, .adj _ _, .falsum, _, _, h
  | _, _, .adj _ _, .imp _ _, _, _, h
  | _, _, .adj _ _, .ex _, _, _, h
  | _, _, .adj _ _, .exSet _, _, _, h
  | _, _, .mem _ _, .eq _ _, _, _, h
  | _, _, .mem _ _, .adj _ _, _, _, h
  | _, _, .mem _ _, .falsum, _, _, h
  | _, _, .mem _ _, .imp _ _, _, _, h
  | _, _, .mem _ _, .ex _, _, _, h
  | _, _, .mem _ _, .exSet _, _, _, h
  | _, _, .falsum, .eq _ _, _, _, h
  | _, _, .falsum, .adj _ _, _, _, h
  | _, _, .falsum, .mem _ _, _, _, h
  | _, _, .falsum, .imp _ _, _, _, h
  | _, _, .falsum, .ex _, _, _, h
  | _, _, .falsum, .exSet _, _, _, h
  | _, _, .imp _ _, .eq _ _, _, _, h
  | _, _, .imp _ _, .adj _ _, _, _, h
  | _, _, .imp _ _, .mem _ _, _, _, h
  | _, _, .imp _ _, .falsum, _, _, h
  | _, _, .imp _ _, .ex _, _, _, h
  | _, _, .imp _ _, .exSet _, _, _, h
  | _, _, .ex _, .eq _ _, _, _, h
  | _, _, .ex _, .adj _ _, _, _, h
  | _, _, .ex _, .mem _ _, _, _, h
  | _, _, .ex _, .falsum, _, _, h
  | _, _, .ex _, .imp _ _, _, _, h
  | _, _, .ex _, .exSet _, _, _, h
  | _, _, .exSet _, .eq _ _, _, _, h
  | _, _, .exSet _, .adj _ _, _, _, h
  | _, _, .exSet _, .mem _ _, _, _, h
  | _, _, .exSet _, .falsum, _, _, h
  | _, _, .exSet _, .imp _ _, _, _, h
  | _, _, .exSet _, .ex _, _, _, h => by
      simp [encodeTokens] at h

/-- `encodeTokens` is injective for every fixed context `(m, n)`. -/
theorem encodeTokens_injective (m n : ℕ) :
    Function.Injective (encodeTokens (m := m) (n := n)) :=
  fun φ₁ φ₂ h ↦ (encodeTokens_append_inj φ₁ φ₂ [] [] (by simpa using h)).1

/-- Length of `encodeTokens φ` equals `φ.size`. -/
@[simp]
theorem length_encodeTokens {m n : ℕ} (φ : Formula m n) :
    (encodeTokens φ).length = φ.size := by
  induction φ with
  | eq | adj | mem | falsum => rfl
  | imp φ ψ ihφ ihψ =>
      simp only [encodeTokens, Formula.size, List.length_cons, List.length_append, ihφ, ihψ]
      omega
  | ex φ ih | exSet φ ih =>
      simp only [encodeTokens, Formula.size, List.length_cons, ih]
      omega

/-- Canonical binary encoding of `Formula m n` via framed token lists. -/
def encFormula (m n : ℕ) : Formula m n ↪ List Bool :=
  Function.Embedding.trans ⟨encodeTokens (m := m) (n := n), encodeTokens_injective m n⟩
    (encList (encPair encNat (encPair encNat encNat)))

/-- Canonical binary encoding of `Sentence`. -/
abbrev encSentence : Sentence ↪ List Bool := encFormula 0 0

@[simp]
theorem encFormula_apply {m n : ℕ} (φ : Formula m n) :
    encFormula m n φ = encList (encPair encNat (encPair encNat encNat)) (encodeTokens φ) := by
  simp [encFormula]

end Encoding

/-! ### Explicit `MSO₁` sentences for proper `k`-colorings -/

section ColoringSentences

/-- `MSO₁` formula `partition(X₀, …, X_{k-1})` asserting that every vertex belongs to exactly one
set among `X₀, …, X_{k-1}`. -/
@[expose] def partitionMatrix (k : ℕ) : Formula 0 k :=
  Formula.and
    (Formula.all (Formula.disjList ((List.finRange k).map fun i ↦ Formula.mem 0 i)))
    (Formula.all (Formula.conjList ((List.finRange k).flatMap fun i ↦
      ((List.finRange k).filter (· ≠ i)).map fun j ↦
        Formula.not (Formula.and (Formula.mem 0 i) (Formula.mem 0 j)))))

/-- `MSO₁` sentence expressing existence of a proper `k`-coloring of a digraph `D` (adjacent
vertices receive distinct colors). -/
@[expose] def digraphColorable (k : ℕ) : Sentence :=
  Formula.exSetMany k <|
    Formula.and (partitionMatrix k) <|
      Formula.all (Formula.all
        (Formula.imp (Formula.adj 0 1)
          (Formula.conjList ((List.finRange k).map fun i ↦
            Formula.not (Formula.and (Formula.mem 0 i) (Formula.mem 1 i))))))

/-- `MSO₁` sentence expressing existence of a proper mixed `k`-coloring on the directed encoding
`D(G)` where undirected edges are opposite arc pairs `D(x, y) ∧ D(y, x)` and directed arcs are
one-way arcs `D(x, y) ∧ ¬ D(y, x)`. -/
@[expose] def mixedEncodedColorable (k : ℕ) : Sentence :=
  Formula.exSetMany k <|
    Formula.and (partitionMatrix k) <|
      Formula.and
        -- Check undirected edges: D(x, y) ∧ D(y, x) → ¬ ⋁_i (x ∈ X_i ∧ y ∈ X_i)
        (Formula.all (Formula.all
          (Formula.imp (Formula.and (Formula.adj 0 1) (Formula.adj 1 0))
            (Formula.conjList ((List.finRange k).map fun i ↦
              Formula.not (Formula.and (Formula.mem 0 i) (Formula.mem 1 i)))))))
        -- Check directed arcs: D(x, y) ∧ ¬ D(y, x) → ¬ ⋁_{i ≥ j} (x ∈ X_i ∧ y ∈ X_j)
        (Formula.all (Formula.all
          (Formula.imp (Formula.and (Formula.adj 0 1) (Formula.not (Formula.adj 1 0)))
            (Formula.conjList ((List.finRange k).flatMap fun i ↦
              ((List.finRange k).filter (fun j ↦ j ≤ i)).map fun j ↦
                Formula.not (Formula.and (Formula.mem 0 i) (Formula.mem 1 j)))))))

private theorem realize_partitionMatrix_iff {V : Type*} (D : Digraph V) {k : ℕ}
    (T : Fin k → Set V) :
    Formula.Realize D (partitionMatrix k) Fin.elim0 T ↔
      (∀ x : V, ∃ i : Fin k, x ∈ T i) ∧
        ∀ (x : V) (i j : Fin k), i ≠ j → x ∈ T i → x ∉ T j := by
  simp only [partitionMatrix, Formula.realize_and, Formula.realize_all, Formula.realize_disjList,
    Formula.realize_conjList]
  have hsnoc0 : ∀ (x : V), Fin.snoc (α := fun _ ↦ V) (Fin.elim0 : Fin 0 → V) x 0 = x :=
    fun _ ↦ by simp [Fin.snoc]
  constructor
  · rintro ⟨hcov, hdisj⟩
    refine ⟨fun x ↦ ?_, fun x i j hij hxi hxj ↦ ?_⟩
    · obtain ⟨φ, hφ, hmem⟩ := hcov x
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      exact ⟨i, by simpa [hsnoc0] using hmem⟩
    · have hφ : Formula.not (Formula.and (Formula.mem (0 : Fin 1) i) (Formula.mem (0 : Fin 1) j)) ∈
          (List.finRange k).flatMap (fun a ↦
            ((List.finRange k).filter (· ≠ a)).map fun b ↦
              Formula.not (Formula.and (Formula.mem (0 : Fin 1) a) (Formula.mem (0 : Fin 1) b)))
                := by
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
        exact List.mem_filter.mpr ⟨List.mem_finRange j, bne_iff_ne.mpr hij.symm⟩
      have h := hdisj x _ hφ
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem, hsnoc0] at h
      exact h ⟨hxi, hxj⟩
  · rintro ⟨hcov, hdisj⟩
    refine ⟨fun x ↦ ?_, fun x φ hφ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hcov x
      exact ⟨Formula.mem 0 i, List.mem_map_of_mem (List.mem_finRange i),
        by simpa [hsnoc0] using hi⟩
    · obtain ⟨i, _, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ'
      have hij : j ≠ i := bne_iff_ne.mp (List.mem_filter.mp hj).2
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem, hsnoc0]
      exact fun ⟨hxi, hxj⟩ ↦ hdisj x i j hij.symm hxi hxj

/-- `(digraphColorable k).Realize D` holds if and only if `D` admits a vertex `k`-coloring
assigning distinct colors in `Fin k` to the endpoints of every arc. -/
theorem realize_digraphColorable_iff {V : Type*} (D : Digraph V) (k : ℕ) :
    (digraphColorable k).Realize D ↔ ∃ c : V → Fin k, ∀ u v : V, D.Adj u v → c u ≠ c v := by
  classical
  unfold Sentence.Realize digraphColorable
  rw [Formula.realize_exSetMany]
  have hsnoc2 : ∀ (u v : V),
      Fin.snoc (α := fun _ ↦ V) (Fin.snoc (α := fun _ ↦ V) (Fin.elim0 : Fin 0 → V) u) v 0 = u ∧
      Fin.snoc (α := fun _ ↦ V) (Fin.snoc (α := fun _ ↦ V) (Fin.elim0 : Fin 0 → V) u) v 1 = v :=
    fun _ _ ↦ ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
  constructor
  · rintro ⟨T, hbody⟩
    rw [Formula.realize_and] at hbody
    obtain ⟨hpart, hadj⟩ := hbody
    obtain ⟨hcov, _⟩ := (realize_partitionMatrix_iff D T).mp hpart
    choose c hc using hcov
    refine ⟨c, fun u v huv hc_eq ↦ ?_⟩
    simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_adj,
      Formula.realize_conjList] at hadj
    have h := hadj u v (by simpa [(hsnoc2 u v).1, (hsnoc2 u v).2] using huv) _
      (List.mem_map_of_mem (List.mem_finRange (c u)))
    simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
      (hsnoc2 u v).1, (hsnoc2 u v).2] at h
    exact h ⟨hc u, hc_eq ▸ hc v⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ {x : V | c x = i}, ?_⟩
    rw [Formula.realize_and, realize_partitionMatrix_iff]
    refine ⟨⟨fun x ↦ ⟨c x, rfl⟩, fun x i j hij hxi hxj ↦ hij (hxi.symm.trans hxj)⟩, ?_⟩
    simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_adj,
      Formula.realize_conjList]
    intro u v huv φ hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
    simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
      (hsnoc2 u v).1, (hsnoc2 u v).2, Set.mem_ofPred_eq]
    rintro ⟨rfl, hcv⟩
    exact hc u v (by simpa [(hsnoc2 u v).1, (hsnoc2 u v).2] using huv) hcv.symm

/-- `(mixedEncodedColorable k).Realize D` holds if and only if `V` admits a `Fin k`-coloring where
bidirected arcs get distinct colors and one-way arcs strictly increase color. -/
theorem realize_mixedEncodedColorable_iff {V : Type*} (D : Digraph V) (k : ℕ) :
    (mixedEncodedColorable k).Realize D ↔
      ∃ c : V → Fin k,
        (∀ u v : V, D.Adj u v ∧ D.Adj v u → c u ≠ c v) ∧
        (∀ u v : V, D.Adj u v ∧ ¬ D.Adj v u → c u < c v) := by
  classical
  unfold Sentence.Realize mixedEncodedColorable
  rw [Formula.realize_exSetMany]
  have hsnoc2 : ∀ (u v : V),
      Fin.snoc (α := fun _ ↦ V) (Fin.snoc (α := fun _ ↦ V) (Fin.elim0 : Fin 0 → V) u) v 0 = u ∧
      Fin.snoc (α := fun _ ↦ V) (Fin.snoc (α := fun _ ↦ V) (Fin.elim0 : Fin 0 → V) u) v 1 = v :=
    fun _ _ ↦ ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
  constructor
  · rintro ⟨T, hbody⟩
    rw [Formula.realize_and, Formula.realize_and, realize_partitionMatrix_iff] at hbody
    obtain ⟨⟨hcov, _⟩, hedges, harcs⟩ := hbody
    choose c hc using hcov
    refine ⟨c, fun u v ⟨huv, hvu⟩ hc_eq ↦ ?_, fun u v ⟨huv, hnvu⟩ ↦ ?_⟩
    · simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_and,
        Formula.realize_adj, Formula.realize_conjList] at hedges
      have h := hedges u v (by simpa [(hsnoc2 u v).1, (hsnoc2 u v).2] using ⟨huv, hvu⟩) _
        (List.mem_map_of_mem (List.mem_finRange (c u)))
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
        (hsnoc2 u v).1, (hsnoc2 u v).2] at h
      exact h ⟨hc u, hc_eq ▸ hc v⟩
    · by_contra hnotlt
      have hge : c v ≤ c u := le_of_not_gt hnotlt
      simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_and,
        Formula.realize_not, Formula.realize_adj, Formula.realize_conjList] at harcs
      have hφ : Formula.not
            (Formula.and (Formula.mem (0 : Fin 2) (c u)) (Formula.mem (1 : Fin 2) (c v))) ∈
          (List.finRange k).flatMap (fun i ↦
            ((List.finRange k).filter (fun j ↦ j ≤ i)).map fun j ↦
              Formula.not (Formula.and (Formula.mem (0 : Fin 2) i)
                (Formula.mem (1 : Fin 2) j))) :=
        List.mem_flatMap.mpr ⟨c u, List.mem_finRange _,
          List.mem_map.mpr ⟨c v, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hge⟩,
            rfl⟩⟩
      have h := harcs u v (by simpa [(hsnoc2 u v).1, (hsnoc2 u v).2] using ⟨huv, hnvu⟩) _ hφ
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
        (hsnoc2 u v).1, (hsnoc2 u v).2] at h
      exact h ⟨hc u, hc v⟩
  · rintro ⟨c, hedges, harcs⟩
    refine ⟨fun i ↦ {x : V | c x = i}, ?_⟩
    rw [Formula.realize_and, Formula.realize_and, realize_partitionMatrix_iff]
    refine ⟨⟨fun x ↦ ⟨c x, rfl⟩, fun x i j hij hxi hxj ↦ hij (hxi.symm.trans hxj)⟩, ?_, ?_⟩
    · simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_and,
        Formula.realize_adj, Formula.realize_conjList, (hsnoc2 _ _).1, (hsnoc2 _ _).2]
      intro u v ⟨huv, hvu⟩ φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
        (hsnoc2 u v).1, (hsnoc2 u v).2, Set.mem_ofPred_eq]
      rintro ⟨rfl, hcv⟩
      exact hedges u v ⟨huv, hvu⟩ hcv.symm
    · simp only [Formula.realize_all, Formula.realize_imp, Formula.realize_and,
        Formula.realize_not, Formula.realize_adj, Formula.realize_conjList,
        (hsnoc2 _ _).1, (hsnoc2 _ _).2]
      intro u v ⟨huv, hnvu⟩ φ hφ
      obtain ⟨i, _, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ'
      have hji : j ≤ i := of_decide_eq_true (List.mem_filter.mp hj).2
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
        (hsnoc2 u v).1, (hsnoc2 u v).2, Set.mem_ofPred_eq]
      rintro ⟨rfl, rfl⟩
      exact absurd (harcs u v ⟨huv, hnvu⟩) (not_lt_of_ge hji)

end ColoringSentences

end PaperLib.GraphMSO
