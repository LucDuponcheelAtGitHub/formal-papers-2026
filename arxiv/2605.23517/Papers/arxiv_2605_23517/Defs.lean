module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
public import CslibFrontier.Computability.PCP.Encoded.Basic
public import PaperLib.FieldTheory.IntermediateField.BoundedDegreeTower
public import PaperLib.InformationTheory.Coding.MidpointCode
public import PaperLib.LinearAlgebra.Matrix.BoundedKernelBasis

import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Core Definitions for Probabilistically Checkable Proofs for $\exists\mathbb{R}$

This module defines the complexity-theoretic and algebraic carriers for Jack Stade's
*Probabilistically checkable proofs for the Existential Theory of the Reals* (`arXiv:2605.23517`),
built directly on `Cslib.Complexity.ETR`, `Cslib.Complexity.PromiseProblem`,
`Cslib.PCP.ConstraintGraph`, `Cslib.PCP.Encoded.Graph`, and `PaperLib`:

* The complexity class `ExistsR` ($\exists\mathbb{R}$), decision hardness `ExistsRHard`,
  completeness `ExistsRComplete`, and promise-problem hardness `PromiseExistsRHard`.
* The compact real interval alphabet `RealBox := {x : ℝ // inRealBox x}`, tuple constraint liftings
  `liftConstraintSet` ($\mathcal{C}_A^k$), and conjunction closures `conjClosure`
  ($\mathcal{P}(\mathcal{C})$).
* Executable and semantic instances of `ETR-INV`, `MAX-ETR-INV`, and `Gap-MAX-ETR-INV`$_s^c$.
* Executable and semantic instances of `ETR-C(q)`, `MAX-ETR-C(q)`, and `Gap-MAX-ETR-C(q)`$_s^c$.
* Continuous assignment testers `AssignmentTester` with error-correcting encodings and
  bounded-degree algebraic unsatisfiability values `unsatValRestricted` and `unsatValDeg`
  ($\mathrm{UNSAT}_d$) over $\mathcal{A}(d)$.

All declarations reside in `namespace Papers.arxiv_2605_23517` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Cslib.PCP Turing.MultiTapeTM PaperLib

/-! ### Classical Counting Helpers (Free of `Decidable` Binders) -/

/-- Number of elements of `L : List α` satisfying predicate `P : α → Prop`. -/
noncomputable def countList {α : Type*} (P : α → Prop) (L : List α) : ℕ :=
  L.countP (fun x ↦ @decide (P x) (Classical.propDecidable (P x)))

@[simp]
theorem countList_nil {α : Type*} (P : α → Prop) : countList P ([] : List α) = 0 := by
  simp [countList]

theorem countList_eq_countP {α : Type*} (P : α → Prop) [DecidablePred P] (L : List α) :
    countList P L = L.countP (fun x ↦ decide (P x)) := by
  unfold countList
  congr 1
  ext x
  by_cases hx : P x <;> simp [hx]

theorem countList_cons_of_pos {α : Type*} {P : α → Prop} {a : α} (ha : P a) (L : List α) :
    countList P (a :: L) = countList P L + 1 := by
  classical
  rw [countList_eq_countP, countList_eq_countP, List.countP_cons_of_pos]
  exact decide_eq_true ha

theorem countList_cons_of_neg {α : Type*} {P : α → Prop} {a : α} (ha : ¬ P a) (L : List α) :
    countList P (a :: L) = countList P L := by
  classical
  rw [countList_eq_countP, countList_eq_countP, List.countP_cons_of_neg]
  simp [ha]

theorem countList_append {α : Type*} (P : α → Prop) (L₁ L₂ : List α) :
    countList P (L₁ ++ L₂) = countList P L₁ + countList P L₂ := by
  unfold countList
  exact List.countP_append

theorem countList_le_length {α : Type*} (P : α → Prop) (L : List α) :
    countList P L ≤ L.length :=
  List.countP_le_length

theorem countList_eq_length_iff {α : Type*} {P : α → Prop} {L : List α} :
    countList P L = L.length ↔ ∀ x ∈ L, P x := by
  unfold countList
  rw [List.countP_eq_length]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact @of_decide_eq_true (P x) (Classical.propDecidable (P x)) (h x hx)
  · exact @decide_eq_true (P x) (Classical.propDecidable (P x)) (h x hx)

theorem countList_mono {α : Type*} {P Q : α → Prop} (h : ∀ x, P x → Q x) (L : List α) :
    countList P L ≤ countList Q L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : P a
    · rw [countList_cons_of_pos ha, countList_cons_of_pos (h a ha)]
      omega
    · rw [countList_cons_of_neg ha]
      by_cases hqa : Q a
      · rw [countList_cons_of_pos hqa]
        omega
      · rw [countList_cons_of_neg hqa]
        exact ih

/-- Number of indices `i : Fin n` satisfying predicate `P : Fin n → Prop`. -/
noncomputable def countFin {n : ℕ} (P : Fin n → Prop) : ℕ :=
  @Finset.card (Fin n) (@Finset.filter (Fin n) P (Classical.decPred P) Finset.univ)

theorem countFin_eq_card_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    countFin P = (Finset.univ.filter P).card := by
  unfold countFin
  congr 1
  exact Finset.filter_congr_decidable Finset.univ P (Classical.decPred P)

theorem countFin_le {n : ℕ} (P : Fin n → Prop) : countFin P ≤ n := by
  classical
  rw [countFin_eq_card_filter]
  simpa using Finset.card_le_univ (Finset.univ.filter P)

theorem countFin_eq_self_iff {n : ℕ} {P : Fin n → Prop} :
    countFin P = n ↔ ∀ i : Fin n, P i := by
  classical
  rw [countFin_eq_card_filter]
  have hcard : n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have huniv : Finset.univ.filter P = Finset.univ :=
      Finset.eq_univ_of_card _ (h.trans hcard)
    have hi : i ∈ Finset.univ.filter P := huniv.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · have huniv : Finset.univ.filter P = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ h i
    simp [huniv]

theorem countFin_mono {n : ℕ} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    countFin P ≤ countFin Q := by
  classical
  rw [countFin_eq_card_filter, countFin_eq_card_filter]
  exact Finset.card_le_card (fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi)

theorem countFin_add_not {n : ℕ} (P : Fin n → Prop) :
    countFin P + countFin (fun i ↦ ¬ P i) = n := by
  classical
  rw [countFin_eq_card_filter, countFin_eq_card_filter]
  simpa using Finset.card_filter_add_card_filter_not P (s := Finset.univ)

/-! ### The Complexity Class $\exists\mathbb{R}$ and Promise Reductions -/

/-- The complexity class $\exists\mathbb{R}$: decision problems polynomial-time many-one reducible
to `Cslib.Complexity.ETR`. -/
@[expose]
def ExistsR {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Cslib.Complexity.PolyTimeReducible enc encBits A Cslib.Complexity.ETR}

/-- A decision problem `B` (with encoding `encB`) is $\exists\mathbb{R}$-hard when every problem in
`ExistsR` polynomial-time many-one reduces to `B`. -/
@[expose]
def ExistsRHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeHard (@ExistsR) encB B

/-- A decision problem `B` is $\exists\mathbb{R}$-complete when `B ∈ ExistsR encB` and
`ExistsRHard encB B`. -/
@[expose]
def ExistsRComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeComplete (@ExistsR) encB B

/-- A promise problem `Y` (with encoding `encB`) is $\exists\mathbb{R}$-hard when every decision
problem in `ExistsR` reduces to `Y` via `PromiseProblem.PolyTimeReducible`. -/
@[expose]
def PromiseExistsRHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y ↦ PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y)
    (@ExistsR) Y

/-- `Cslib.Complexity.ETR` belongs to `ExistsR encBits`. -/
theorem ETR_mem_ExistsR : Cslib.Complexity.ETR ∈ ExistsR encBits :=
  Cslib.Complexity.PolyTimeReducible.refl encBits Cslib.Complexity.ETR

/-- A decision problem is $\exists\mathbb{R}$-hard if and only if `ETR` reduces to it in polynomial
time. -/
theorem existsRHard_iff_polyTimeReducible_ETR {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    ExistsRHard encB B ↔
      Cslib.Complexity.PolyTimeReducible encBits encB Cslib.Complexity.ETR B :=
  ⟨fun h ↦ h encBits Cslib.Complexity.ETR ETR_mem_ExistsR,
    fun h _ _ _ hA ↦ hA.trans h⟩

/-- `Cslib.Complexity.ETR` is $\exists\mathbb{R}$-complete. -/
theorem ETR_existsRComplete : ExistsRComplete encBits Cslib.Complexity.ETR :=
  ⟨ETR_mem_ExistsR, existsRHard_iff_polyTimeReducible_ETR.mpr (.refl encBits _)⟩

/-- $\exists\mathbb{R}$-hardness of decision problems transfers along polynomial-time reductions. -/
theorem ExistsRHard.trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β}
    (hA : ExistsRHard encA A) (hAB : Cslib.Complexity.PolyTimeReducible encA encB A B) :
    ExistsRHard encB B :=
  existsRHard_iff_polyTimeReducible_ETR.mpr
    ((existsRHard_iff_polyTimeReducible_ETR.mp hA).trans hAB)

/-- A promise problem is $\exists\mathbb{R}$-hard if and only if `PromiseProblem.ofSet ETR` reduces
to it in polynomial time. -/
theorem promiseExistsRHard_iff_polyTimeReducible_ETR {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} :
    PromiseExistsRHard encB Y ↔
      PromiseProblem.PolyTimeReducible encBits encB
        (PromiseProblem.ofSet Cslib.Complexity.ETR) Y :=
  ⟨fun h ↦ h encBits Cslib.Complexity.ETR ETR_mem_ExistsR,
    fun h _ _ _ hA ↦ (PromiseProblem.polyTimeReducible_ofSet_iff.mpr hA).trans h⟩

/-- $\exists\mathbb{R}$-hardness of promise problems transfers along polynomial-time promise
reductions. -/
theorem PromiseExistsRHard.trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : PromiseExistsRHard encA X) (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) :
    PromiseExistsRHard encB Y :=
  promiseExistsRHard_iff_polyTimeReducible_ETR.mpr
    ((promiseExistsRHard_iff_polyTimeReducible_ETR.mp hX).trans hXY)

/-- Enlarging the promise preserves `PromiseExistsRHard`. -/
theorem PromiseExistsRHard.mono {β : Type} {encB : β ↪ List Bool}
    {Y Y' : PromiseProblem β} (hY : PromiseExistsRHard encB Y)
    (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PromiseExistsRHard encB Y' :=
  hY.trans (.of_subset hyes hno)

/-- On `PromiseProblem.ofSet B`, `PromiseExistsRHard` coincides with `ExistsRHard`. -/
theorem promiseExistsRHard_ofSet_iff {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    PromiseExistsRHard encB (PromiseProblem.ofSet B) ↔ ExistsRHard encB B := by
  rw [promiseExistsRHard_iff_polyTimeReducible_ETR, existsRHard_iff_polyTimeReducible_ETR,
    PromiseProblem.polyTimeReducible_ofSet_iff]

/-- Closedness of `ExistsR` under polynomial-time reductions. -/
theorem mem_ExistsR_of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hAB : Cslib.Complexity.PolyTimeReducible encA encB A B) (hB : B ∈ ExistsR encB) :
    A ∈ ExistsR encA :=
  hAB.trans hB

/-- If a `PromiseExistsRHard` promise problem lies in `PromiseNP`, then `ExistsR enc ⊆ NP enc` for
every instance encoding `enc`. -/
theorem PromiseExistsRHard.ExistsR_subset_NP_of_mem_PromiseNP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : PromiseExistsRHard encB Y) (hNP : Y ∈ PromiseNP encB)
    {α : Type} (enc : α ↪ List Bool) : ExistsR enc ⊆ NP enc :=
  fun _ hA ↦ ofSet_mem_PromiseNP.1 ((hY enc _ hA).mem_PromiseNP hNP)

/-- If a `PromiseExistsRHard` promise problem lies in `PromiseP`, then `ExistsR enc ⊆ P enc` for
every instance encoding `enc`. -/
theorem PromiseExistsRHard.ExistsR_subset_P_of_mem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : PromiseExistsRHard encB Y) (hP : Y ∈ PromiseP encB)
    {α : Type} (enc : α ↪ List Bool) : ExistsR enc ⊆ P enc :=
  fun _ hA ↦ ofSet_mem_PromiseP.1 ((hY enc _ hA).mem_PromiseP hP)

/-! ### The Compact Interval Alphabet $[1/2, 2]$ and Constraint Liftings -/

/-- Predicate `x ∈ [1/2, 2]` for real variables in `ETR-INV` and `ETR-C(q)`. -/
@[expose]
def inRealBox (x : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ x ∧ x ≤ 2

/-- The compact real interval alphabet $\Sigma = [1/2, 2]$. -/
abbrev RealBox : Type :=
  {x : ℝ // inRealBox x}

/-- Canonical element `1 ∈ [1/2, 2]`. -/
@[expose]
def oneRealBox : RealBox :=
  ⟨1, by norm_num [inRealBox]⟩

instance instInhabitedRealBox : Inhabited RealBox :=
  ⟨oneRealBox⟩

theorem RealBox.pos (x : RealBox) : 0 < x.1 := by
  linarith [x.2.1]

theorem RealBox.ne_zero (x : RealBox) : x.1 ≠ 0 :=
  ne_of_gt x.pos

/-- Concatenation of two `m`-tuples over `A` into a `2m`-tuple over `A`. -/
@[expose]
def concatTuple {A : Type*} {m : ℕ} (x y : Fin m → A) (i : Fin (2 * m)) : A :=
  if h : i.1 < m then x ⟨i.1, h⟩ else y ⟨i.1 - m, by omega⟩

/-- Tuple lifting $\mathcal{C}_A^k$ of an `ℓ`-ary constraint set `C` on `A` to `k`-tuples on
`A` (`main.tex`, Section 1.2). -/
@[expose]
def liftConstraintSet {A : Type*} {ℓ : ℕ} (C : Set ((Fin ℓ → A) → Prop)) (k : ℕ) :
    Set ((Fin k → A) → Prop) :=
  {R | ∃ c ∈ C, ∃ idx : Fin ℓ → Fin k, ∀ x : Fin k → A, R x ↔ c (fun j ↦ x (idx j))}

/-- Arbitrary conjunction closure $\mathcal{P}(\mathcal{C})$ of a constraint set `C` on `Ω`
(`main.tex`, Section 1.2). -/
@[expose]
def conjClosure {Ω : Type*} (C : Set (Ω → Prop)) : Set (Ω → Prop) :=
  {R | ∃ S ⊆ C, ∀ ω : Ω, R ω ↔ ∀ c ∈ S, c ω}

/-- Finite conjunction closure $\mathcal{P}_{\mathrm{fin}}(\mathcal{C})$ of a constraint set `C` on
`Ω`. -/
@[expose]
def finConjClosure {Ω : Type*} (C : Set (Ω → Prop)) : Set (Ω → Prop) :=
  {R | ∃ L : List (Ω → Prop), (∀ c ∈ L, c ∈ C) ∧ ∀ ω : Ω, R ω ↔ ∀ c ∈ L, c ω}

theorem finConjClosure_subset_conjClosure {Ω : Type*} (C : Set (Ω → Prop)) :
    finConjClosure C ⊆ conjClosure C := by
  rintro R ⟨L, hLC, hR⟩
  exact ⟨{c | c ∈ L}, fun c hc ↦ hLC c hc, hR⟩

/-- Binary equality and trivial constraint set $\{x = y, A^2\}$ on `A × A`. -/
@[expose]
def eqAndTrivConstraints (A : Type*) : Set (A → A → Prop) :=
  {(fun x y ↦ x = y), (fun _ _ ↦ True)}

/-- Predicate asserting that every edge constraint of `G : ConstraintGraph V E A` belongs to `C`. -/
@[expose]
def GraphHasConstraintsIn {V E A : Type*} (G : ConstraintGraph V E A)
    (C : Set (A → A → Prop)) : Prop :=
  ∀ e : E, G.rel e ∈ C

/-- Predicate asserting that every edge constraint of a tuple-alphabet constraint graph
`G : ConstraintGraph V E (Fin m → A)` belongs to `C : Set ((Fin (2 * m) → A) → Prop)`. -/
@[expose]
def TupleGraphHasConstraintsIn {V E A : Type*} {m : ℕ}
    (G : ConstraintGraph V E (Fin m → A)) (C : Set ((Fin (2 * m) → A) → Prop)) : Prop :=
  ∀ e : E, (fun z : Fin (2 * m) → A ↦
    G.rel e (fun i ↦ z ⟨i.1, by omega⟩) (fun i ↦ z ⟨m + i.1, by omega⟩)) ∈ C

/-! ### `ETR-INV`, `MAX-ETR-INV`, and `Gap-MAX-ETR-INV` -/

/-- Atomic constraint of `ETR-INV` (`main.tex` L178, L645, L1180): `x = 1` (`eqOne x`),
`x · y = 1` (`mulOne x y`), or `x + y = z` (`addEq x y z`), over variable indices in `ℕ`. -/
inductive ETRInvConstraint : Type
  | eqOne (x : ℕ)
  | addEq (x y z : ℕ)
  | mulOne (x y : ℕ)
  deriving DecidableEq, Repr

/-- Variable-bound check for `ETRInvConstraint`. -/
@[expose]
def ETRInvConstraint.WellFormed (vars : ℕ) : ETRInvConstraint → Prop
  | .eqOne x => x < vars
  | .addEq x y z => x < vars ∧ y < vars ∧ z < vars
  | .mulOne x y => x < vars ∧ y < vars

/-- Executable variable-bound check for `ETRInvConstraint`. -/
@[expose]
def ETRInvConstraint.isWellFormed (vars : ℕ) : ETRInvConstraint → Bool
  | .eqOne x => decide (x < vars)
  | .addEq x y z => decide (x < vars ∧ y < vars ∧ z < vars)
  | .mulOne x y => decide (x < vars ∧ y < vars)

@[simp]
theorem ETRInvConstraint.isWellFormed_eq_true {vars : ℕ} {c : ETRInvConstraint} :
    c.isWellFormed vars = true ↔ c.WellFormed vars := by
  cases c <;> simp [isWellFormed, WellFormed]

/-- Real semantics of an `ETRInvConstraint` under an assignment `σ : ℕ → ℝ`. -/
@[expose]
def ETRInvConstraint.SatisfiedBy (σ : ℕ → ℝ) : ETRInvConstraint → Prop
  | .eqOne x => σ x = 1
  | .addEq x y z => σ x + σ y = σ z
  | .mulOne x y => σ x * σ y = 1

/-- Encoding of an `ETRInvConstraint` as a tuple: 2-bit tag + `(x, y, z)`. -/
@[expose]
def ETRInvConstraint.toTuple : ETRInvConstraint → (Bool × Bool) × (ℕ × (ℕ × ℕ))
  | .eqOne x => ((false, false), (x, (0, 0)))
  | .addEq x y z => ((false, true), (x, (y, z)))
  | .mulOne x y => ((true, false), (x, (y, 0)))

theorem ETRInvConstraint.toTuple_injective : Function.Injective ETRInvConstraint.toTuple := by
  rintro (⟨x₁⟩ | ⟨x₁, y₁, z₁⟩ | ⟨x₁, y₁⟩) (⟨x₂⟩ | ⟨x₂, y₂, z₂⟩ | ⟨x₂, y₂⟩) h <;>
    simp_all [toTuple]

/-- Polynomial-time binary encoding of `ETRInvConstraint`. -/
def encETRInvConstraint : ETRInvConstraint ↪ List Bool :=
  ⟨fun c ↦ encPair (encPair encBool encBool)
      (encPair encUnary (encPair encUnary encUnary)) c.toTuple,
    fun _ _ h ↦ ETRInvConstraint.toTuple_injective
      ((encPair (encPair encBool encBool)
        (encPair encUnary (encPair encUnary encUnary))).injective h)⟩

/-- An instance of `ETR-INV`: a declared number of variables `vars` (ranging over $[1/2, 2]$) and a
finite list of `ETR-INV` constraints. -/
@[ext]
structure ETRInvInstance : Type where
  /-- Number of variables. -/
  vars : ℕ
  /-- List of `ETR-INV` atomic constraints. -/
  constraints : List ETRInvConstraint
  deriving DecidableEq, Repr

/-- Well-formedness of an `ETRInvInstance`: all constraint variables are `< inst.vars`. -/
@[expose]
def ETRInvInstance.WellFormed (inst : ETRInvInstance) : Prop :=
  ∀ c ∈ inst.constraints, c.WellFormed inst.vars

/-- Executable well-formedness check for `ETRInvInstance`. -/
@[expose]
def ETRInvInstance.isWellFormed (inst : ETRInvInstance) : Bool :=
  inst.constraints.all (ETRInvConstraint.isWellFormed inst.vars)

@[simp]
theorem ETRInvInstance.isWellFormed_eq_true (inst : ETRInvInstance) :
    inst.isWellFormed = true ↔ inst.WellFormed := by
  simp [ETRInvInstance.isWellFormed, ETRInvInstance.WellFormed]

/-- Polynomial-time binary encoding of `ETRInvInstance`. -/
def encETRInvInstance : ETRInvInstance ↪ List Bool :=
  ⟨fun inst ↦ encPair encUnary (encList encETRInvConstraint) (inst.vars, inst.constraints),
    fun _ _ h ↦ by
      have hp := (encPair encUnary (encList encETRInvConstraint)).injective h
      exact ETRInvInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- An assignment `σ : ℕ → ℝ` is valid for `ETR-INV` / `ETR-C(q)` when every coordinate lies in
$[1/2, 2]$. -/
@[expose]
def IsBoxAssignment (σ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, inRealBox (σ v)

/-- `IsBoxAssignment` is always inhabited by the constant-`1` assignment. -/
theorem isBoxAssignment_const_one : IsBoxAssignment (fun _ ↦ (1 : ℝ)) :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Satisfiability of an `ETRInvInstance` by a real assignment in $[1/2, 2]$. -/
@[expose]
def ETRInvInstance.Satisfiable (inst : ETRInvInstance) : Prop :=
  ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ ∀ c ∈ inst.constraints, c.SatisfiedBy σ

/-- Fraction of constraints of `inst` satisfied by `σ : ℕ → ℝ` (`1` when `constraints = []`). -/
@[expose]
noncomputable def ETRInvInstance.satFrac (inst : ETRInvInstance) (σ : ℕ → ℝ) : ℝ :=
  if inst.constraints.isEmpty then 1
  else (countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints : ℝ) /
    (inst.constraints.length : ℝ)

theorem ETRInvInstance.satFrac_nonneg (inst : ETRInvInstance) (σ : ℕ → ℝ) :
    0 ≤ inst.satFrac σ := by
  unfold satFrac
  split_ifs
  · norm_num
  · positivity

theorem ETRInvInstance.satFrac_le_one (inst : ETRInvInstance) (σ : ℕ → ℝ) :
    inst.satFrac σ ≤ 1 := by
  unfold satFrac
  split_ifs
  · norm_num
  · exact div_le_one_of_le₀ (by exact_mod_cast countList_le_length _ _) (Nat.cast_nonneg _)

theorem ETRInvInstance.satFrac_eq_one_iff (inst : ETRInvInstance) (σ : ℕ → ℝ) :
    inst.satFrac σ = 1 ↔ ∀ c ∈ inst.constraints, c.SatisfiedBy σ := by
  unfold satFrac
  split_ifs with hemp
  · simp only [List.isEmpty_iff] at hemp
    simp [hemp]
  · simp only [List.isEmpty_iff] at hemp
    have hpos : (0 : ℝ) < inst.constraints.length := by
      exact_mod_cast List.length_pos_of_ne_nil hemp
    rw [div_eq_one_iff_eq hpos.ne', Nat.cast_inj, countList_eq_length_iff]

/-- Maximum satisfied fraction `OPT(inst)` of an `ETRInvInstance` over all box assignments
`σ : ℕ → [1/2, 2]`. Because `countList` takes finitely many integer values in `0 … length`, this
maximum is always attained. -/
noncomputable def ETRInvInstance.optSat (inst : ETRInvInstance) : ℝ :=
  sSup {inst.satFrac σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}

theorem ETRInvInstance.finite_satFrac_set (inst : ETRInvInstance) :
    {inst.satFrac σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}.Finite := by
  by_cases hemp : inst.constraints.isEmpty
  · refine (Set.finite_singleton (1 : ℝ)).subset ?_
    rintro _ ⟨σ, -, rfl⟩
    simp [satFrac, hemp]
  · refine (Set.finite_range fun k : Fin (inst.constraints.length + 1) ↦
        (k : ℝ) / inst.constraints.length).subset ?_
    rintro _ ⟨σ, -, rfl⟩
    simp only [satFrac, hemp, Bool.false_eq_true, ↓reduceIte, Set.mem_range]
    exact ⟨⟨countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints,
      Nat.lt_succ_of_le (countList_le_length _ _)⟩, rfl⟩

theorem ETRInvInstance.nonempty_satFrac_set (inst : ETRInvInstance) :
    {inst.satFrac σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}.Nonempty :=
  ⟨inst.satFrac (fun _ ↦ 1), fun _ ↦ 1, isBoxAssignment_const_one, rfl⟩

/-- The maximum `optSat` of an `ETRInvInstance` is attained by some box assignment. -/
theorem ETRInvInstance.exists_satFrac_eq_optSat (inst : ETRInvInstance) :
    ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ inst.satFrac σ = inst.optSat := by
  obtain ⟨σ, hσ, hmax⟩ := inst.nonempty_satFrac_set.csSup_mem inst.finite_satFrac_set
  exact ⟨σ, hσ, hmax⟩

theorem ETRInvInstance.le_optSat_of_isBoxAssignment (inst : ETRInvInstance) {σ : ℕ → ℝ}
    (hσ : IsBoxAssignment σ) : inst.satFrac σ ≤ inst.optSat :=
  le_csSup inst.finite_satFrac_set.bddAbove ⟨σ, hσ, rfl⟩

theorem ETRInvInstance.optSat_le_iff (inst : ETRInvInstance) {r : ℝ} :
    inst.optSat ≤ r ↔ ∀ σ : ℕ → ℝ, IsBoxAssignment σ → inst.satFrac σ ≤ r := by
  refine ⟨fun h σ hσ ↦ (inst.le_optSat_of_isBoxAssignment hσ).trans h, fun h ↦ ?_⟩
  obtain ⟨σ, hσ, heq⟩ := inst.exists_satFrac_eq_optSat
  exact heq ▸ h σ hσ

theorem ETRInvInstance.optSat_nonneg (inst : ETRInvInstance) : 0 ≤ inst.optSat :=
  (inst.satFrac_nonneg (fun _ ↦ 1)).trans
    (inst.le_optSat_of_isBoxAssignment isBoxAssignment_const_one)

theorem ETRInvInstance.optSat_le_one (inst : ETRInvInstance) : inst.optSat ≤ 1 :=
  inst.optSat_le_iff.mpr fun σ _ ↦ inst.satFrac_le_one σ

theorem ETRInvInstance.optSat_eq_one_iff (inst : ETRInvInstance) :
    inst.optSat = 1 ↔ inst.Satisfiable := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, hsat⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, heq⟩ := inst.exists_satFrac_eq_optSat
    exact ⟨σ, hσ, (inst.satFrac_eq_one_iff σ).mp (heq.trans h)⟩
  · refine le_antisymm inst.optSat_le_one ?_
    rw [← (inst.satFrac_eq_one_iff σ).mpr hsat]
    exact inst.le_optSat_of_isBoxAssignment hσ

/-- Minimum unsatisfied fraction `UNSAT(inst) = 1 - OPT(inst)` of an `ETRInvInstance`. -/
@[expose]
noncomputable def ETRInvInstance.unsatVal (inst : ETRInvInstance) : ℝ :=
  1 - inst.optSat

theorem ETRInvInstance.unsatVal_eq_zero_iff (inst : ETRInvInstance) :
    inst.unsatVal = 0 ↔ inst.Satisfiable := by
  rw [unsatVal, sub_eq_zero, eq_comm, optSat_eq_one_iff]

/-- The decision problem `ETR-INV`: well-formed satisfiable instances of `ETRInvInstance`. -/
@[expose]
def ETRInv : Set ETRInvInstance :=
  {inst | inst.WellFormed ∧ inst.Satisfiable}

/-- The promise problem `Gap-MAX-ETR-INV`$_s^c$ (`s` soundness, `c` completeness): distinguish
well-formed `ETR-INV` instances with `optSat ≥ c` from those with `optSat ≤ s` (`s < c`). -/
@[expose]
noncomputable def GapMaxETRInv (s c : ℝ) : PromiseProblem ETRInvInstance :=
  (PromiseProblem.gapMax ETRInvInstance.optSat (fun _ ↦ c) (fun _ ↦ s)).restrict
    {inst | inst.WellFormed}

theorem mem_yes_GapMaxETRInv {s c : ℝ} {inst : ETRInvInstance} :
    inst ∈ (GapMaxETRInv s c).yes ↔ c ≤ inst.optSat ∧ inst.WellFormed :=
  Iff.rfl

theorem mem_no_GapMaxETRInv_of_lt {s c : ℝ} (hsc : s < c) {inst : ETRInvInstance} :
    inst ∈ (GapMaxETRInv s c).no ↔ inst.optSat ≤ s ∧ inst.WellFormed := by
  simp [GapMaxETRInv, hsc]

/-! ### `ETR-C(q)`, `MAX-ETR-C(q)`, and `Gap-MAX-ETR-C(q)` -/

/-- The seven atomic constraint opcodes of $\mathcal{C}(q)$ (`main.tex`, Section 3.1 & Section 3.2):
`x = y`, `(1 + q) x = y`, `x + y = z`, `x + y = z + w`, `x y = z`, `x y = z w`, and `True`. -/
inductive CqOp : Type
  | eqxy
  | scaleOneAdd
  | add3
  | add4
  | mul3
  | mul4
  | triv
  deriving DecidableEq, Repr

/-- Tag code `0 … 6` for `CqOp`. -/
@[expose]
def CqOp.toNat : CqOp → ℕ
  | .eqxy => 0
  | .scaleOneAdd => 1
  | .add3 => 2
  | .add4 => 3
  | .mul3 => 4
  | .mul4 => 5
  | .triv => 6

theorem CqOp.toNat_injective : Function.Injective CqOp.toNat := by
  rintro (_ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _) h <;> simp_all [toNat]

/-- Polynomial-time unary tag encoding of `CqOp`. -/
def encCqOp : CqOp ↪ List Bool :=
  ⟨fun op ↦ encUnary op.toNat, fun _ _ h ↦ CqOp.toNat_injective (encUnary.injective h)⟩

/-- An applied atomic constraint from $\mathcal{C}(q)$ on variable indices `x, y, z, w : ℕ`. -/
@[ext]
structure CqAtom : Type where
  /-- Atomic constraint opcode. -/
  op : CqOp
  /-- First variable index. -/
  x : ℕ
  /-- Second variable index. -/
  y : ℕ
  /-- Third variable index. -/
  z : ℕ
  /-- Fourth variable index. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Variable-bound check `x, y, z, w < vars` for `CqAtom`. -/
@[expose]
def CqAtom.WellFormed (vars : ℕ) (a : CqAtom) : Prop :=
  a.x < vars ∧ a.y < vars ∧ a.z < vars ∧ a.w < vars

/-- Executable variable-bound check for `CqAtom`. -/
@[expose]
def CqAtom.isWellFormed (vars : ℕ) (a : CqAtom) : Bool :=
  decide (a.x < vars ∧ a.y < vars ∧ a.z < vars ∧ a.w < vars)

@[simp]
theorem CqAtom.isWellFormed_eq_true {vars : ℕ} {a : CqAtom} :
    a.isWellFormed vars = true ↔ a.WellFormed vars := by
  simp [CqAtom.isWellFormed, CqAtom.WellFormed]

/-- Real semantics of `a : CqAtom` at parameter `q : ℝ` under `σ : ℕ → ℝ`. -/
@[expose]
def CqAtom.SatisfiedBy (q : ℝ) (σ : ℕ → ℝ) (a : CqAtom) : Prop :=
  match a.op with
  | .eqxy => σ a.x = σ a.y
  | .scaleOneAdd => (1 + q) * σ a.x = σ a.y
  | .add3 => σ a.x + σ a.y = σ a.z
  | .add4 => σ a.x + σ a.y = σ a.z + σ a.w
  | .mul3 => σ a.x * σ a.y = σ a.z
  | .mul4 => σ a.x * σ a.y = σ a.z * σ a.w
  | .triv => True

/-- Canonical semantic constraint set $\mathcal{C}(q)$ on `Fin 4 → RealBox` (`main.tex`, L394). -/
@[expose]
def constraintSetCq (q : ℝ) : Set ((Fin 4 → RealBox) → Prop) :=
  {R | ∃ op : CqOp, ∀ v : Fin 4 → RealBox,
    R v ↔ (CqAtom.mk op 0 1 2 3).SatisfiedBy q
      (fun i ↦ if h : i < 4 then (v ⟨i, h⟩).1 else 1)}

/-- Polynomial-time binary encoding of `CqAtom`. -/
def encCqAtom : CqAtom ↪ List Bool :=
  ⟨fun a ↦ encPair encCqOp
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (a.op, (a.x, (a.y, (a.z, a.w)))),
    fun _ _ h ↦ by
      have hp := (encPair encCqOp
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))).injective h
      exact CqAtom.ext (congrArg Prod.fst hp) (congrArg (fun p ↦ p.2.1) hp)
        (congrArg (fun p ↦ p.2.2.1) hp) (congrArg (fun p ↦ p.2.2.2.1) hp)
        (congrArg (fun p ↦ p.2.2.2.2) hp)⟩

/-- An instance of `ETR-C(q)`: variable count `vars` and list of `CqAtom` constraints. -/
@[ext]
structure ETRCqInstance : Type where
  /-- Number of variables. -/
  vars : ℕ
  /-- List of `CqAtom` constraints. -/
  constraints : List CqAtom
  deriving DecidableEq, Repr

/-- Well-formedness of an `ETRCqInstance`. -/
@[expose]
def ETRCqInstance.WellFormed (inst : ETRCqInstance) : Prop :=
  ∀ a ∈ inst.constraints, a.WellFormed inst.vars

/-- Executable well-formedness check for `ETRCqInstance`. -/
@[expose]
def ETRCqInstance.isWellFormed (inst : ETRCqInstance) : Bool :=
  inst.constraints.all (CqAtom.isWellFormed inst.vars)

@[simp]
theorem ETRCqInstance.isWellFormed_eq_true (inst : ETRCqInstance) :
    inst.isWellFormed = true ↔ inst.WellFormed := by
  simp [ETRCqInstance.isWellFormed, ETRCqInstance.WellFormed]

/-- Polynomial-time binary encoding of `ETRCqInstance`. -/
def encETRCqInstance : ETRCqInstance ↪ List Bool :=
  ⟨fun inst ↦ encPair encUnary (encList encCqAtom) (inst.vars, inst.constraints),
    fun _ _ h ↦ by
      have hp := (encPair encUnary (encList encCqAtom)).injective h
      exact ETRCqInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Satisfiability of an `ETRCqInstance` at parameter `q : ℝ` by `σ : ℕ → [1/2, 2]`. -/
@[expose]
def ETRCqInstance.Satisfiable (q : ℝ) (inst : ETRCqInstance) : Prop :=
  ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ ∀ a ∈ inst.constraints, a.SatisfiedBy q σ

/-- Fraction of constraints of `inst` satisfied at parameter `q` by `σ : ℕ → ℝ`. -/
@[expose]
noncomputable def ETRCqInstance.satFrac (q : ℝ) (inst : ETRCqInstance) (σ : ℕ → ℝ) : ℝ :=
  if inst.constraints.isEmpty then 1
  else (countList (CqAtom.SatisfiedBy q σ) inst.constraints : ℝ) /
    (inst.constraints.length : ℝ)

theorem ETRCqInstance.satFrac_nonneg (q : ℝ) (inst : ETRCqInstance) (σ : ℕ → ℝ) :
    0 ≤ inst.satFrac q σ := by
  unfold satFrac
  split_ifs
  · norm_num
  · positivity

theorem ETRCqInstance.satFrac_le_one (q : ℝ) (inst : ETRCqInstance) (σ : ℕ → ℝ) :
    inst.satFrac q σ ≤ 1 := by
  unfold satFrac
  split_ifs
  · norm_num
  · exact div_le_one_of_le₀ (by exact_mod_cast countList_le_length _ _) (Nat.cast_nonneg _)

theorem ETRCqInstance.satFrac_eq_one_iff (q : ℝ) (inst : ETRCqInstance) (σ : ℕ → ℝ) :
    inst.satFrac q σ = 1 ↔ ∀ a ∈ inst.constraints, a.SatisfiedBy q σ := by
  unfold satFrac
  split_ifs with hemp
  · simp only [List.isEmpty_iff] at hemp
    simp [hemp]
  · simp only [List.isEmpty_iff] at hemp
    have hpos : (0 : ℝ) < inst.constraints.length := by
      exact_mod_cast List.length_pos_of_ne_nil hemp
    rw [div_eq_one_iff_eq hpos.ne', Nat.cast_inj, countList_eq_length_iff]

/-- Maximum satisfied fraction `OPT_q(inst)` over all box assignments `σ : ℕ → [1/2, 2]`. -/
noncomputable def ETRCqInstance.optSat (q : ℝ) (inst : ETRCqInstance) : ℝ :=
  sSup {inst.satFrac q σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}

theorem ETRCqInstance.finite_satFrac_set (q : ℝ) (inst : ETRCqInstance) :
    {inst.satFrac q σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}.Finite := by
  by_cases hemp : inst.constraints.isEmpty
  · refine (Set.finite_singleton (1 : ℝ)).subset ?_
    rintro _ ⟨σ, -, rfl⟩
    simp [satFrac, hemp]
  · refine (Set.finite_range fun k : Fin (inst.constraints.length + 1) ↦
        (k : ℝ) / inst.constraints.length).subset ?_
    rintro _ ⟨σ, -, rfl⟩
    simp only [satFrac, hemp, Bool.false_eq_true, ↓reduceIte, Set.mem_range]
    exact ⟨⟨countList (CqAtom.SatisfiedBy q σ) inst.constraints,
      Nat.lt_succ_of_le (countList_le_length _ _)⟩, rfl⟩

theorem ETRCqInstance.nonempty_satFrac_set (q : ℝ) (inst : ETRCqInstance) :
    {inst.satFrac q σ | (σ : ℕ → ℝ) (_ : IsBoxAssignment σ)}.Nonempty :=
  ⟨inst.satFrac q (fun _ ↦ 1), fun _ ↦ 1, isBoxAssignment_const_one, rfl⟩

/-- The maximum `optSat q` of an `ETRCqInstance` is attained by some box assignment. -/
theorem ETRCqInstance.exists_satFrac_eq_optSat (q : ℝ) (inst : ETRCqInstance) :
    ∃ σ : ℕ → ℝ, IsBoxAssignment σ ∧ inst.satFrac q σ = inst.optSat q := by
  obtain ⟨σ, hσ, hmax⟩ := (inst.nonempty_satFrac_set q).csSup_mem (inst.finite_satFrac_set q)
  exact ⟨σ, hσ, hmax⟩

theorem ETRCqInstance.le_optSat_of_isBoxAssignment (q : ℝ) (inst : ETRCqInstance) {σ : ℕ → ℝ}
    (hσ : IsBoxAssignment σ) : inst.satFrac q σ ≤ inst.optSat q :=
  le_csSup (inst.finite_satFrac_set q).bddAbove ⟨σ, hσ, rfl⟩

theorem ETRCqInstance.optSat_le_iff (q : ℝ) (inst : ETRCqInstance) {r : ℝ} :
    inst.optSat q ≤ r ↔ ∀ σ : ℕ → ℝ, IsBoxAssignment σ → inst.satFrac q σ ≤ r := by
  refine ⟨fun h σ hσ ↦ (inst.le_optSat_of_isBoxAssignment q hσ).trans h, fun h ↦ ?_⟩
  obtain ⟨σ, hσ, heq⟩ := inst.exists_satFrac_eq_optSat q
  exact heq ▸ h σ hσ

theorem ETRCqInstance.optSat_nonneg (q : ℝ) (inst : ETRCqInstance) : 0 ≤ inst.optSat q :=
  (inst.satFrac_nonneg q (fun _ ↦ 1)).trans
    (inst.le_optSat_of_isBoxAssignment q isBoxAssignment_const_one)

theorem ETRCqInstance.optSat_le_one (q : ℝ) (inst : ETRCqInstance) : inst.optSat q ≤ 1 :=
  (inst.optSat_le_iff q).mpr fun σ _ ↦ inst.satFrac_le_one q σ

theorem ETRCqInstance.optSat_eq_one_iff (q : ℝ) (inst : ETRCqInstance) :
    inst.optSat q = 1 ↔ inst.Satisfiable q := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, hsat⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, heq⟩ := inst.exists_satFrac_eq_optSat q
    exact ⟨σ, hσ, (inst.satFrac_eq_one_iff q σ).mp (heq.trans h)⟩
  · refine le_antisymm (inst.optSat_le_one q) ?_
    rw [← (inst.satFrac_eq_one_iff q σ).mpr hsat]
    exact inst.le_optSat_of_isBoxAssignment q hσ

/-- Minimum unsatisfied fraction `UNSAT_q(inst) = 1 - OPT_q(inst)`. -/
@[expose]
noncomputable def ETRCqInstance.unsatVal (q : ℝ) (inst : ETRCqInstance) : ℝ :=
  1 - inst.optSat q

theorem ETRCqInstance.unsatVal_eq_zero_iff (q : ℝ) (inst : ETRCqInstance) :
    inst.unsatVal q = 0 ↔ inst.Satisfiable q := by
  rw [unsatVal, sub_eq_zero, eq_comm, optSat_eq_one_iff]

/-- The decision problem `ETR-C(q)` for parameter `q : ℝ`. -/
@[expose]
def ETRCq (q : ℝ) : Set ETRCqInstance :=
  {inst | inst.WellFormed ∧ inst.Satisfiable q}

/-- The promise problem `Gap-MAX-ETR-C(q)`$_s^c$ (`s` soundness, `c` completeness). -/
@[expose]
noncomputable def GapMaxETRCq (q s c : ℝ) : PromiseProblem ETRCqInstance :=
  (PromiseProblem.gapMax (ETRCqInstance.optSat q) (fun _ ↦ c) (fun _ ↦ s)).restrict
    {inst | inst.WellFormed}

theorem mem_yes_GapMaxETRCq {q s c : ℝ} {inst : ETRCqInstance} :
    inst ∈ (GapMaxETRCq q s c).yes ↔ c ≤ inst.optSat q ∧ inst.WellFormed :=
  Iff.rfl

theorem mem_no_GapMaxETRCq_of_lt {q s c : ℝ} (hsc : s < c) {inst : ETRCqInstance} :
    inst ∈ (GapMaxETRCq q s c).no ↔ inst.optSat q ≤ s ∧ inst.WellFormed := by
  simp [GapMaxETRCq, hsc]

/-! ### Polynomial-Time Encoding Lemmas -/

section PolyTimeEncodings

variable {Input : Type} {input : Input ↪ List Bool}

theorem isPolyTime_ETRInvConstraint_toTuple :
    ComputableInPolyTime ETRInvConstraint.toTuple encETRInvConstraint
      (encPair (encPair encBool encBool) (encPair encUnary (encPair encUnary encUnary))) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_ETRInvConstraint_eqOne {x : Input → ℕ}
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun w ↦ ETRInvConstraint.eqOne (x w))
      input encETRInvConstraint :=
  (((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const false)).prod
    (hx.prod ((ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.const 0)))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_ETRInvConstraint_addEq {x y z : Input → ℕ}
    (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary) :
    ComputableInPolyTime (fun w ↦ ETRInvConstraint.addEq (x w) (y w) (z w))
      input encETRInvConstraint :=
  (((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const true)).prod
    (hx.prod (hy.prod hz))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_ETRInvConstraint_mulOne {x y : Input → ℕ}
    (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun w ↦ ETRInvConstraint.mulOne (x w) (y w))
      input encETRInvConstraint :=
  (((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const false)).prod
    (hx.prod (hy.prod (ComputableInPolyTime.const 0)))).of_enc_eq fun _ ↦ rfl

private theorem isPolyTime_ETRInvInstance_toPair :
    ComputableInPolyTime (fun inst : ETRInvInstance ↦ (inst.vars, inst.constraints))
      encETRInvInstance (encPair encUnary (encList encETRInvConstraint)) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_ETRInvInstance_vars {f : Input → ETRInvInstance}
    (hf : ComputableInPolyTime f input encETRInvInstance) :
    ComputableInPolyTime (fun w ↦ (f w).vars) input encUnary :=
  isPolyTime_ETRInvInstance_toPair.fst'.comp hf

@[fun_prop]
theorem isPolyTime_ETRInvInstance_constraints {f : Input → ETRInvInstance}
    (hf : ComputableInPolyTime f input encETRInvInstance) :
    ComputableInPolyTime (fun w ↦ (f w).constraints) input (encList encETRInvConstraint) :=
  isPolyTime_ETRInvInstance_toPair.snd'.comp hf

@[fun_prop]
theorem isPolyTime_ETRInvInstance_mk {vars : Input → ℕ}
    {constraints : Input → List ETRInvConstraint}
    (hvars : ComputableInPolyTime vars input encUnary)
    (hcs : ComputableInPolyTime constraints input (encList encETRInvConstraint)) :
    ComputableInPolyTime (fun w ↦ ETRInvInstance.mk (vars w) (constraints w))
      input encETRInvInstance :=
  (hvars.prod hcs).of_enc_eq fun _ ↦ rfl

theorem isPolyTime_CqOp_toNat :
    ComputableInPolyTime CqOp.toNat encCqOp encUnary :=
  .of_eq fun _ ↦ rfl

private theorem isPolyTime_CqAtom_toTuple :
    ComputableInPolyTime (fun a : CqAtom ↦ (a.op, a.x, a.y, a.z, a.w))
      encCqAtom
      (encPair encCqOp (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_CqAtom_op {f : Input → CqAtom}
    (hf : ComputableInPolyTime f input encCqAtom) :
    ComputableInPolyTime (fun w ↦ (f w).op) input encCqOp :=
  isPolyTime_CqAtom_toTuple.fst'.comp hf

@[fun_prop]
theorem isPolyTime_CqAtom_x {f : Input → CqAtom}
    (hf : ComputableInPolyTime f input encCqAtom) :
    ComputableInPolyTime (fun w ↦ (f w).x) input encUnary :=
  isPolyTime_CqAtom_toTuple.snd'.fst'.comp hf

@[fun_prop]
theorem isPolyTime_CqAtom_y {f : Input → CqAtom}
    (hf : ComputableInPolyTime f input encCqAtom) :
    ComputableInPolyTime (fun w ↦ (f w).y) input encUnary :=
  isPolyTime_CqAtom_toTuple.snd'.snd'.fst'.comp hf

@[fun_prop]
theorem isPolyTime_CqAtom_z {f : Input → CqAtom}
    (hf : ComputableInPolyTime f input encCqAtom) :
    ComputableInPolyTime (fun w ↦ (f w).z) input encUnary :=
  isPolyTime_CqAtom_toTuple.snd'.snd'.snd'.fst'.comp hf

@[fun_prop]
theorem isPolyTime_CqAtom_w {f : Input → CqAtom}
    (hf : ComputableInPolyTime f input encCqAtom) :
    ComputableInPolyTime (fun w ↦ (f w).w) input encUnary :=
  isPolyTime_CqAtom_toTuple.snd'.snd'.snd'.snd'.comp hf

@[fun_prop]
theorem isPolyTime_CqAtom_mk {op : Input → CqOp} {x y z w : Input → ℕ}
    (hop : ComputableInPolyTime op input encCqOp)
    (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary)
    (hz : ComputableInPolyTime z input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun u ↦ CqAtom.mk (op u) (x u) (y u) (z u) (w u))
      input encCqAtom :=
  (hop.prod (hx.prod (hy.prod (hz.prod hw)))).of_enc_eq fun _ ↦ rfl

private theorem isPolyTime_ETRCqInstance_toPair :
    ComputableInPolyTime (fun inst : ETRCqInstance ↦ (inst.vars, inst.constraints))
      encETRCqInstance (encPair encUnary (encList encCqAtom)) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_ETRCqInstance_vars {f : Input → ETRCqInstance}
    (hf : ComputableInPolyTime f input encETRCqInstance) :
    ComputableInPolyTime (fun w ↦ (f w).vars) input encUnary :=
  isPolyTime_ETRCqInstance_toPair.fst'.comp hf

@[fun_prop]
theorem isPolyTime_ETRCqInstance_constraints {f : Input → ETRCqInstance}
    (hf : ComputableInPolyTime f input encETRCqInstance) :
    ComputableInPolyTime (fun w ↦ (f w).constraints) input (encList encCqAtom) :=
  isPolyTime_ETRCqInstance_toPair.snd'.comp hf

@[fun_prop]
theorem isPolyTime_ETRCqInstance_mk {vars : Input → ℕ}
    {constraints : Input → List CqAtom}
    (hvars : ComputableInPolyTime vars input encUnary)
    (hcs : ComputableInPolyTime constraints input (encList encCqAtom)) :
    ComputableInPolyTime (fun w ↦ ETRCqInstance.mk (vars w) (constraints w))
      input encETRCqInstance :=
  (hvars.prod hcs).of_enc_eq fun _ ↦ rfl

end PolyTimeEncodings

/-! ### Continuous Assignment Testers (`main.tex`, Section 3) -/

/-- Relative Hamming distance count `#{i : Fin k | u i ≠ v i}` between two `k`-tuples. -/
noncomputable def tupleDiffCount {Γ : Type*} {k : ℕ} (u v : Fin k → Γ) : ℕ :=
  countFin (fun i ↦ u i ≠ v i)

theorem tupleDiffCount_eq_card_filter {Γ : Type*} [DecidableEq Γ] {k : ℕ} (u v : Fin k → Γ) :
    tupleDiffCount u v = (Finset.univ.filter fun i : Fin k ↦ u i ≠ v i).card :=
  countFin_eq_card_filter _

@[simp]
theorem tupleDiffCount_self {Γ : Type*} {k : ℕ} (u : Fin k → Γ) :
    tupleDiffCount u u = 0 := by
  classical
  simp [tupleDiffCount_eq_card_filter]

theorem tupleDiffCount_comm {Γ : Type*} {k : ℕ} (u v : Fin k → Γ) :
    tupleDiffCount u v = tupleDiffCount v u := by
  classical
  simp only [tupleDiffCount_eq_card_filter, ne_comm]

theorem tupleDiffCount_triangle {Γ : Type*} {k : ℕ} (u v w : Fin k → Γ) :
    tupleDiffCount u w ≤ tupleDiffCount u v + tupleDiffCount v w := by
  classical
  simp only [tupleDiffCount_eq_card_filter]
  refine (Finset.card_le_card (s := Finset.univ.filter fun i ↦ u i ≠ w i)
    (t := (Finset.univ.filter fun i ↦ u i ≠ v i) ∪ (Finset.univ.filter fun i ↦ v i ≠ w i)) ?_).trans
    (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (h.1.trans h.2)

/-- Concatenation `(u, v, aux)` of `u, v : Fin k → Γ` and `aux : Fin m → Γ` into
`Fin (2 * k + m) → Γ`. -/
@[expose]
def concatThree {Γ : Type*} {k m : ℕ} (u v : Fin k → Γ) (aux : Fin m → Γ)
    (idx : Fin (2 * k + m)) : Γ :=
  if h1 : idx.1 < k then u ⟨idx.1, h1⟩
  else if h2 : idx.1 < 2 * k then v ⟨idx.1 - k, by omega⟩
  else aux ⟨idx.1 - 2 * k, by omega⟩

/-- An **assignment tester** (`main.tex`, Section 3, L329–351) for a binary constraint family
`evalC : CIdx → A → A → Prop` over input alphabet `A` with output alphabet `Γ`:
* blow-up `k ≥ 1`, auxiliary count `m`, randomness `R ≥ 1`, query arity `ℓ ≥ 1`, error threshold
  `ζ > 0`, and code relative distance `δ > 0`;
* error-correcting map `encode : A → (Fin k → Γ)` of relative Hamming distance at least `δ`;
* output constraint set `D : Set ((Fin ℓ → Γ) → Prop)`;
* query indices `query : CIdx → Fin R → Fin ℓ → Fin (2 * k + m)` and local test predicate
  `testRel : CIdx → Fin R → (Fin ℓ → Γ) → Prop` taking values in `D`;
* completeness (100% pass for valid `(encode x, encode y, aux)`) and soundness (`≥ 1 - ζ` pass
  implies `< δ / 2`-closeness to `(encode x, encode y)` for some valid pair `(x, y)`). -/
structure AssignmentTester (A Γ CIdx : Type*) {ℓ : ℕ} (evalC : CIdx → A → A → Prop)
    (D : Set ((Fin ℓ → Γ) → Prop)) where
  /-- Codeword length `k ≥ 1`. -/
  k : ℕ
  /-- Positivity of codeword length. -/
  hk : 1 ≤ k
  /-- Number of auxiliary variables per edge test. -/
  m : ℕ
  /-- Number of local constraints (random coin outcomes) per edge test. -/
  R : ℕ
  /-- Positivity of `R`. -/
  hR : 1 ≤ R
  /-- Positivity of query arity `ℓ`. -/
  hℓ : 1 ≤ ℓ
  /-- Soundness violation threshold `ζ > 0`. -/
  ζ : ℝ
  /-- Positivity of `ζ`. -/
  hζ : 0 < ζ
  /-- Relative minimum distance `δ > 0` of `encode`. -/
  δ : ℝ
  /-- Positivity of `δ`. -/
  hδ : 0 < δ
  /-- Error-correcting encoding `A → Γ^k`. -/
  encode : A → (Fin k → Γ)
  /-- Pairwise relative distance `≥ δ` between distinct codewords. -/
  dist_encode : ∀ x y : A, x ≠ y → δ * (k : ℝ) ≤ (tupleDiffCount (encode x) (encode y) : ℝ)
  /-- Query index map for constraint `c` and coin `r`. -/
  query : CIdx → Fin R → Fin ℓ → Fin (2 * k + m)
  /-- Local `ℓ`-ary accepting set tested on constraint `c` and coin `r`. -/
  testSet : CIdx → Fin R → Set (Fin ℓ → Γ)
  /-- Every local test predicate belongs to the target constraint family `D`. -/
  testSet_mem : ∀ (c : CIdx) (r : Fin R), (fun v ↦ v ∈ testSet c r) ∈ D
  /-- Completeness: every satisfying pair `(x, y)` admits auxiliary values passing all `R` tests. -/
  complete : ∀ (c : CIdx) (x y : A), evalC c x y →
    ∃ aux : Fin m → Γ, ∀ r : Fin R,
      (fun j ↦ concatThree (encode x) (encode y) aux (query c r j)) ∈ testSet c r
  /-- Soundness: any `(α, β, γ)` passing at least `(1 - ζ) R` tests is `< δ / 2`-close to
  `(encode x, encode y)` for some pair `(x, y)` satisfying `evalC c x y`. -/
  sound : ∀ (c : CIdx) (α β : Fin k → Γ) (γ : Fin m → Γ),
    (1 - ζ) * (R : ℝ) ≤
      (countFin (fun r : Fin R ↦
        (fun j ↦ concatThree α β γ (query c r j)) ∈ testSet c r) : ℝ) →
    ∃ x y : A, evalC c x y ∧
      (tupleDiffCount α (encode x) : ℝ) < (δ / 2) * (k : ℝ) ∧
      (tupleDiffCount β (encode y) : ℝ) < (δ / 2) * (k : ℝ)

/-- An assignment tester `T` is **subset-decoding** on `(S, W)` (`S ⊆ A`, `W ⊆ Γ`) when every
tuple `b ∈ W^k` strictly within relative distance `δ / 2` of `T.encode x` forces `x ∈ S`
(used for $\mathrm{UNSAT}_d$ soundness over $\mathcal{A}(d)$ in Section 9). -/
@[expose]
def AssignmentTester.SubsetDecoding {A Γ CIdx : Type*} {ℓ : ℕ} {evalC : CIdx → A → A → Prop}
    {D : Set ((Fin ℓ → Γ) → Prop)} (T : AssignmentTester A Γ CIdx evalC D)
    (S : Set A) (W : Set Γ) : Prop :=
  ∀ (b : Fin T.k → Γ) (x : A), (∀ i : Fin T.k, b i ∈ W) →
    (tupleDiffCount b (T.encode x) : ℝ) < (T.δ / 2) * (T.k : ℝ) → x ∈ S

/-! ### Bounded-Degree Algebraic Solutions (`main.tex`, Section 9) -/

/-- The subfield $\mathcal{A}(d) \subseteq \mathbb{R}$ generated over $\mathbb{Q}$ by real roots of
nonzero integer (equivalently rational) polynomials of degree at most `d` (`main.tex`, L1103). -/
noncomputable abbrev algebraicSubfield (d : ℕ) : _root_.IntermediateField ℚ ℝ :=
  PaperLib.IntermediateField.boundedDegreeSubfield ℚ ℝ d

/-- `RealBox` elements lying in $\mathcal{A}(d) = \mathrm{algebraicSubfield}\,d$. -/
@[expose]
def RealBoxAlg (d : ℕ) : Set RealBox :=
  {x : RealBox | x.1 ∈ algebraicSubfield d}

theorem oneRealBox_mem_RealBoxAlg (d : ℕ) : oneRealBox ∈ RealBoxAlg d :=
  (algebraicSubfield d).one_mem

theorem RealBoxAlg_nonempty (d : ℕ) : (RealBoxAlg d).Nonempty :=
  ⟨oneRealBox, oneRealBox_mem_RealBoxAlg d⟩

/-- Restricted unsatisfiability value `UNSAT_S(G)` of a constraint graph `G : ConstraintGraph V E α`
over assignments taking values in a subset `S ⊆ α` (`main.tex`, L1105). -/
noncomputable def unsatValRestricted {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) (S : Set α) : ℝ :=
  sInf {G.unsatFrac σ | (σ : V → α) (_ : ∀ v : V, σ v ∈ S)}

theorem exists_unsatFrac_eq_unsatValRestricted {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) {S : Set α} (hS : S.Nonempty) :
    ∃ σ : V → α, (∀ v : V, σ v ∈ S) ∧ G.unsatFrac σ = unsatValRestricted G S := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hne : {G.unsatFrac σ | (σ : V → α) (_ : ∀ v : V, σ v ∈ S)}.Nonempty :=
    ⟨G.unsatFrac (fun _ ↦ s₀), fun _ ↦ s₀, fun _ ↦ hs₀, rfl⟩
  have hfin : {G.unsatFrac σ | (σ : V → α) (_ : ∀ v : V, σ v ∈ S)}.Finite :=
    G.finite_range_unsatFrac.subset (by rintro _ ⟨σ, -, rfl⟩; exact ⟨σ, rfl⟩)
  obtain ⟨σ, hσ, heq⟩ := hne.csInf_mem hfin
  exact ⟨σ, hσ, heq⟩

theorem unsatValRestricted_le {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) {S : Set α} {σ : V → α} (hσ : ∀ v : V, σ v ∈ S) :
    unsatValRestricted G S ≤ G.unsatFrac σ := by
  refine csInf_le ⟨0, ?_⟩ ⟨σ, hσ, rfl⟩
  rintro _ ⟨τ, -, rfl⟩
  exact G.unsatFrac_nonneg τ

theorem unsatVal_le_unsatValRestricted {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) {S : Set α} (hS : S.Nonempty) :
    G.unsatVal ≤ unsatValRestricted G S := by
  obtain ⟨σ, -, heq⟩ := exists_unsatFrac_eq_unsatValRestricted G hS
  exact heq ▸ G.unsatVal_le σ

theorem unsatValRestricted_nonneg {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) {S : Set α} (hS : S.Nonempty) :
    0 ≤ unsatValRestricted G S := by
  obtain ⟨σ, -, heq⟩ := exists_unsatFrac_eq_unsatValRestricted G hS
  exact heq ▸ G.unsatFrac_nonneg σ

theorem unsatValRestricted_le_one {V E α : Type*} [Fintype E]
    (G : ConstraintGraph V E α) {S : Set α} (hS : S.Nonempty) :
    unsatValRestricted G S ≤ 1 := by
  obtain ⟨s₀, hs₀⟩ := hS
  exact (unsatValRestricted_le G (σ := fun _ ↦ s₀) (fun _ ↦ hs₀)).trans (G.unsatFrac_le_one _)

/-- Restricted unsatisfiability value `UNSAT_d(inst)` of an `ETR-INV` instance over $[1/2, 2] \cap
\mathcal{A}(d)$ (`main.tex`, Section 9). -/
noncomputable def ETRInvInstance.unsatValDeg (d : ℕ) (inst : ETRInvInstance) : ℝ :=
  sInf {1 - inst.satFrac σ |
    (σ : ℕ → ℝ) (_ : IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d)}

theorem ETRInvInstance.exists_unsatValDeg (d : ℕ) (inst : ETRInvInstance) :
    ∃ σ : ℕ → ℝ, (IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d) ∧
      1 - inst.satFrac σ = inst.unsatValDeg d := by
  let A := {1 - inst.satFrac σ |
    (σ : ℕ → ℝ) (_ : IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d)}
  have hne : A.Nonempty := ⟨1 - inst.satFrac (fun _ ↦ 1), fun _ ↦ 1,
    ⟨isBoxAssignment_const_one, fun _ ↦ (algebraicSubfield d).one_mem⟩, rfl⟩
  have hfin : A.Finite := by
    refine (inst.finite_satFrac_set.image (fun x ↦ 1 - x)).subset ?_
    rintro _ ⟨σ, ⟨hbox, -⟩, rfl⟩
    exact ⟨inst.satFrac σ, ⟨σ, hbox, rfl⟩, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := hne.csInf_mem hfin
  exact ⟨σ, hσ, heq⟩

theorem ETRInvInstance.unsatValDeg_le (d : ℕ) (inst : ETRInvInstance) {σ : ℕ → ℝ}
    (hbox : IsBoxAssignment σ) (halg : ∀ v : ℕ, σ v ∈ algebraicSubfield d) :
    inst.unsatValDeg d ≤ 1 - inst.satFrac σ := by
  refine csInf_le ⟨0, ?_⟩ ⟨σ, ⟨hbox, halg⟩, rfl⟩
  rintro _ ⟨τ, -, rfl⟩
  linarith [inst.satFrac_le_one τ]

/-- Restricted unsatisfiability value `UNSAT_d(inst)` of an `ETR-C(q)` instance over $[1/2, 2] \cap
\mathcal{A}(d)$ (`main.tex`, Section 9). -/
noncomputable def ETRCqInstance.unsatValDeg (d : ℕ) (q : ℝ) (inst : ETRCqInstance) : ℝ :=
  sInf {1 - inst.satFrac q σ |
    (σ : ℕ → ℝ) (_ : IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d)}

theorem ETRCqInstance.exists_unsatValDeg (d : ℕ) (q : ℝ) (inst : ETRCqInstance) :
    ∃ σ : ℕ → ℝ, (IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d) ∧
      1 - inst.satFrac q σ = inst.unsatValDeg d q := by
  let A := {1 - inst.satFrac q σ |
    (σ : ℕ → ℝ) (_ : IsBoxAssignment σ ∧ ∀ v : ℕ, σ v ∈ algebraicSubfield d)}
  have hne : A.Nonempty := ⟨1 - inst.satFrac q (fun _ ↦ 1), fun _ ↦ 1,
    ⟨isBoxAssignment_const_one, fun _ ↦ (algebraicSubfield d).one_mem⟩, rfl⟩
  have hfin : A.Finite := by
    refine ((inst.finite_satFrac_set q).image (fun x ↦ 1 - x)).subset ?_
    rintro _ ⟨σ, ⟨hbox, -⟩, rfl⟩
    exact ⟨inst.satFrac q σ, ⟨σ, hbox, rfl⟩, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := hne.csInf_mem hfin
  exact ⟨σ, hσ, heq⟩

theorem ETRCqInstance.unsatValDeg_le (d : ℕ) (q : ℝ) (inst : ETRCqInstance) {σ : ℕ → ℝ}
    (hbox : IsBoxAssignment σ) (halg : ∀ v : ℕ, σ v ∈ algebraicSubfield d) :
    inst.unsatValDeg d q ≤ 1 - inst.satFrac q σ := by
  refine csInf_le ⟨0, ?_⟩ ⟨σ, ⟨hbox, halg⟩, rfl⟩
  rintro _ ⟨τ, -, rfl⟩
  linarith [inst.satFrac_le_one q τ]

/-! ### Semantic Constructor and Characterization Lemmas -/

theorem inRealBox_iff {x : ℝ} : inRealBox x ↔ (1 / 2 : ℝ) ≤ x ∧ x ≤ 2 := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_eqxy (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .eqxy x y z w).SatisfiedBy q σ ↔ σ x = σ y := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_scaleOneAdd (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .scaleOneAdd x y z w).SatisfiedBy q σ ↔ (1 + q) * σ x = σ y := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_add3 (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .add3 x y z w).SatisfiedBy q σ ↔ σ x + σ y = σ z := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_add4 (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .add4 x y z w).SatisfiedBy q σ ↔ σ x + σ y = σ z + σ w := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_mul3 (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .mul3 x y z w).SatisfiedBy q σ ↔ σ x * σ y = σ z := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_mul4 (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .mul4 x y z w).SatisfiedBy q σ ↔ σ x * σ y = σ z * σ w := Iff.rfl

@[simp]
theorem CqAtom.satisfiedBy_triv (q : ℝ) (σ : ℕ → ℝ) (x y z w : ℕ) :
    (CqAtom.mk .triv x y z w).SatisfiedBy q σ ↔ True := Iff.rfl

theorem CqAtom.wellFormed_iff {n : ℕ} {a : CqAtom} :
    a.WellFormed n ↔ a.x < n ∧ a.y < n ∧ a.z < n ∧ a.w < n := Iff.rfl

theorem CqAtom.isWellFormed_eq_decide (n : ℕ) (a : CqAtom) :
    a.isWellFormed n =
      (decide (a.x < n) && (decide (a.y < n) && (decide (a.z < n) && decide (a.w < n)))) := rfl

theorem ETRCqInstance.isWellFormed_eq_all (inst : ETRCqInstance) :
    inst.isWellFormed = inst.constraints.all (CqAtom.isWellFormed inst.vars) := rfl

@[simp]
theorem ETRInvConstraint.satisfiedBy_eqOne (σ : ℕ → ℝ) (x : ℕ) :
    (ETRInvConstraint.eqOne x).SatisfiedBy σ ↔ σ x = 1 := Iff.rfl

@[simp]
theorem ETRInvConstraint.satisfiedBy_addEq (σ : ℕ → ℝ) (x y z : ℕ) :
    (ETRInvConstraint.addEq x y z).SatisfiedBy σ ↔ σ x + σ y = σ z := Iff.rfl

@[simp]
theorem ETRInvConstraint.satisfiedBy_mulOne (σ : ℕ → ℝ) (x y : ℕ) :
    (ETRInvConstraint.mulOne x y).SatisfiedBy σ ↔ σ x * σ y = 1 := Iff.rfl

@[simp]
theorem ETRInvConstraint.wellFormed_eqOne (n x : ℕ) :
    (ETRInvConstraint.eqOne x).WellFormed n ↔ x < n := Iff.rfl

theorem ETRInvConstraint.wellFormed_addEq (n x y z : ℕ) :
    (ETRInvConstraint.addEq x y z).WellFormed n ↔ x < n ∧ y < n ∧ z < n := Iff.rfl

theorem ETRInvConstraint.wellFormed_mulOne (n x y : ℕ) :
    (ETRInvConstraint.mulOne x y).WellFormed n ↔ x < n ∧ y < n := Iff.rfl

@[simp]
theorem ETRInvConstraint.isWellFormed_eqOne (n x : ℕ) :
    (ETRInvConstraint.eqOne x).isWellFormed n = decide (x < n) := rfl

@[simp]
theorem ETRInvConstraint.isWellFormed_addEq (n x y z : ℕ) :
    (ETRInvConstraint.addEq x y z).isWellFormed n =
      (decide (x < n) && decide (y < n) && decide (z < n)) := by
  simp [ETRInvConstraint.isWellFormed, Bool.and_assoc]

@[simp]
theorem ETRInvConstraint.isWellFormed_mulOne (n x y : ℕ) :
    (ETRInvConstraint.mulOne x y).isWellFormed n = (decide (x < n) && decide (y < n)) := rfl

@[simp]
theorem ETRInvConstraint.toTuple_eqOne (x : ℕ) :
    (ETRInvConstraint.eqOne x).toTuple = ((false, false), (x, (0, 0))) := rfl

@[simp]
theorem ETRInvConstraint.toTuple_addEq (x y z : ℕ) :
    (ETRInvConstraint.addEq x y z).toTuple = ((false, true), (x, (y, z))) := rfl

@[simp]
theorem ETRInvConstraint.toTuple_mulOne (x y : ℕ) :
    (ETRInvConstraint.mulOne x y).toTuple = ((true, false), (x, (y, 0))) := rfl

theorem ETRInvInstance.optSat_eq_one_sub_unsatVal (inst : ETRInvInstance) :
    inst.optSat = 1 - inst.unsatVal := by
  simp [ETRInvInstance.unsatVal]

theorem ETRInvInstance.one_sub_optSat (inst : ETRInvInstance) :
    1 - inst.optSat = inst.unsatVal := rfl

theorem ETRCqInstance.optSat_eq_one_sub_unsatVal (q : ℝ) (inst : ETRCqInstance) :
    inst.optSat q = 1 - inst.unsatVal q := by
  simp [ETRCqInstance.unsatVal]

theorem ETRCqInstance.one_sub_optSat (q : ℝ) (inst : ETRCqInstance) :
    1 - inst.optSat q = inst.unsatVal q := rfl

theorem ETRInvInstance.satFrac_of_nil {inst : ETRInvInstance} (h : inst.constraints = [])
    (σ : ℕ → ℝ) : inst.satFrac σ = 1 := by
  simp [ETRInvInstance.satFrac, h]

theorem ETRInvInstance.satFrac_of_ne_nil {inst : ETRInvInstance} (h : inst.constraints ≠ [])
    (σ : ℕ → ℝ) :
    inst.satFrac σ =
      (countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints : ℝ) /
        (inst.constraints.length : ℝ) := by
  have hf : inst.constraints.isEmpty = false :=
    Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp h)
  simp [ETRInvInstance.satFrac, hf]

theorem ETRCqInstance.satFrac_of_nil {inst : ETRCqInstance} (h : inst.constraints = [])
    (q : ℝ) (σ : ℕ → ℝ) : inst.satFrac q σ = 1 := by
  simp [ETRCqInstance.satFrac, h]

theorem ETRCqInstance.satFrac_of_ne_nil {inst : ETRCqInstance} (h : inst.constraints ≠ [])
    (q : ℝ) (σ : ℕ → ℝ) :
    inst.satFrac q σ =
      (countList (CqAtom.SatisfiedBy q σ) inst.constraints : ℝ) /
        (inst.constraints.length : ℝ) := by
  have hf : inst.constraints.isEmpty = false :=
    Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp h)
  simp [ETRCqInstance.satFrac, hf]

theorem mem_ETRInv_iff {inst : ETRInvInstance} :
    inst ∈ ETRInv ↔ inst.WellFormed ∧ inst.Satisfiable := Iff.rfl

theorem mem_ETRCq_iff {q : ℝ} {inst : ETRCqInstance} :
    inst ∈ ETRCq q ↔ inst.WellFormed ∧ inst.Satisfiable q := Iff.rfl

theorem concatThree_of_lt_left {Γ : Type*} {k m : ℕ} (u v : Fin k → Γ) (aux : Fin m → Γ)
    {idx : Fin (2 * k + m)} (h : idx.1 < k) :
    concatThree u v aux idx = u ⟨idx.1, h⟩ := by
  simp [concatThree, h]

theorem concatThree_of_lt_mid {Γ : Type*} {k m : ℕ} (u v : Fin k → Γ) (aux : Fin m → Γ)
    {idx : Fin (2 * k + m)} (h1 : ¬ idx.1 < k) (h2 : idx.1 < 2 * k) :
    concatThree u v aux idx = v ⟨idx.1 - k, by omega⟩ := by
  simp [concatThree, h1, h2]

theorem concatThree_of_ge {Γ : Type*} {k m : ℕ} (u v : Fin k → Γ) (aux : Fin m → Γ)
    {idx : Fin (2 * k + m)} (h : 2 * k ≤ idx.1) :
    concatThree u v aux idx = aux ⟨idx.1 - 2 * k, by omega⟩ := by
  have h1 : ¬ idx.1 < k := by omega
  have h2 : ¬ idx.1 < 2 * k := by omega
  simp [concatThree, h1, h2]

theorem CqAtom.satisfiedBy_iff (q : ℝ) (σ : ℕ → ℝ) (a : CqAtom) :
    a.SatisfiedBy q σ ↔
      match a.op with
      | .eqxy => σ a.x = σ a.y
      | .scaleOneAdd => (1 + q) * σ a.x = σ a.y
      | .add3 => σ a.x + σ a.y = σ a.z
      | .add4 => σ a.x + σ a.y = σ a.z + σ a.w
      | .mul3 => σ a.x * σ a.y = σ a.z
      | .mul4 => σ a.x * σ a.y = σ a.z * σ a.w
      | .triv => True := Iff.rfl

theorem ETRInvConstraint.satisfiedBy_iff (σ : ℕ → ℝ) (c : ETRInvConstraint) :
    c.SatisfiedBy σ ↔
      match c with
      | .eqOne x => σ x = 1
      | .addEq x y z => σ x + σ y = σ z
      | .mulOne x y => σ x * σ y = 1 := Iff.rfl

theorem ETRInvConstraint.wellFormed_iff (n : ℕ) (c : ETRInvConstraint) :
    c.WellFormed n ↔
      match c with
      | .eqOne x => x < n
      | .addEq x y z => x < n ∧ y < n ∧ z < n
      | .mulOne x y => x < n ∧ y < n := Iff.rfl

theorem ETRInvConstraint.isWellFormed_eq_match (n : ℕ) (c : ETRInvConstraint) :
    c.isWellFormed n =
      match c with
      | .eqOne x => decide (x < n)
      | .addEq x y z => decide (x < n) && decide (y < n) && decide (z < n)
      | .mulOne x y => decide (x < n) && decide (y < n) := by
  cases c <;> simp [ETRInvConstraint.isWellFormed, Bool.and_assoc]

theorem ETRInvConstraint.toTuple_eq_match (c : ETRInvConstraint) :
    c.toTuple =
      match c with
      | .eqOne x => ((false, false), (x, (0, 0)))
      | .addEq x y z => ((false, true), (x, (y, z)))
      | .mulOne x y => ((true, false), (x, (y, 0))) := rfl

theorem ETRInvInstance.unsatVal_eq_one_sub (inst : ETRInvInstance) :
    inst.unsatVal = 1 - inst.optSat := rfl

theorem ETRCqInstance.unsatVal_eq_one_sub (q : ℝ) (inst : ETRCqInstance) :
    inst.unsatVal q = 1 - inst.optSat q := rfl

theorem ETRInvInstance.satFrac_eq_ite (inst : ETRInvInstance) (σ : ℕ → ℝ) :
    inst.satFrac σ =
      if inst.constraints.isEmpty then 1
      else (countList (ETRInvConstraint.SatisfiedBy σ) inst.constraints : ℝ) /
        (inst.constraints.length : ℝ) := rfl

theorem ETRCqInstance.satFrac_eq_ite (inst : ETRCqInstance) (q : ℝ) (σ : ℕ → ℝ) :
    inst.satFrac q σ =
      if inst.constraints.isEmpty then 1
      else (countList (CqAtom.SatisfiedBy q σ) inst.constraints : ℝ) /
        (inst.constraints.length : ℝ) := rfl

theorem concatThree_eq_dite {Γ : Type*} {k m : ℕ} (u v : Fin k → Γ) (aux : Fin m → Γ)
    (idx : Fin (2 * k + m)) :
    concatThree u v aux idx =
      if h1 : idx.1 < k then u ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * k then v ⟨idx.1 - k, by omega⟩
      else aux ⟨idx.1 - 2 * k, by omega⟩ := rfl

end Papers.arxiv_2605_23517
